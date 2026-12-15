"""Restricted declarative rule interpreter. No eval/exec, imports or I/O.

Domain-specific conditions live entirely in the rule pack. Only numeric
expressions, local containers and bounded control flow are supported here.
"""
from __future__ import annotations

import ast
import copy
import math
import operator
from functools import lru_cache


class RuleError(ValueError):
    pass


_BIN = {ast.Add: operator.add, ast.Sub: operator.sub, ast.Mult: operator.mul,
        ast.Div: operator.truediv, ast.FloorDiv: operator.floordiv,
        ast.Mod: operator.mod, ast.BitOr: operator.or_, ast.LShift: operator.lshift}
_CMP = {ast.Eq: operator.eq, ast.NotEq: operator.ne, ast.Lt: operator.lt,
        ast.LtE: operator.le, ast.Gt: operator.gt, ast.GtE: operator.ge,
        ast.In: lambda a, b: a in b, ast.NotIn: lambda a, b: a not in b}
_SAFE = {ast.Expression, ast.Constant, ast.Name, ast.Load, ast.BinOp,
         ast.UnaryOp, ast.USub, ast.UAdd, ast.Not, ast.BoolOp, ast.And, ast.Or,
         ast.Compare, ast.IfExp, ast.Call, ast.keyword, ast.Attribute,
         ast.Subscript, ast.Dict, ast.Tuple, ast.List, ast.Set, ast.Lambda, ast.arguments,
         ast.arg, *_BIN, *_CMP}
_FUNCTIONS = {"float": float, "int": int, "str": str, "bool": bool,
              "round": round, "min": min, "max": max, "sorted": sorted,
              "_clip": lambda x, low=0.0, high=1.0: max(low, min(high, x)),
              "attr_bit": lambda code: 1 << (int(code) - 1) if int(code) > 0 else 0}


@lru_cache(maxsize=4096)
def parse_expression(source):
    if not isinstance(source, str) or len(source) > 12000:
        raise RuleError("判定式の形式または長さが不正です")
    tree = ast.parse(source, mode="eval")
    nodes = list(ast.walk(tree))
    if len(nodes) > 1000:
        raise RuleError("判定式が複雑すぎます")
    for n in nodes:
        if type(n) not in _SAFE:
            raise RuleError("未対応の判定式: " + type(n).__name__)
        if isinstance(n, ast.Attribute) and n.attr not in {"get", "items"}:
            raise RuleError("許可されていない属性参照")
        if isinstance(n, ast.Name) and n.id.startswith("__"):
            raise RuleError("許可されていない名前")
        if isinstance(n, ast.Call):
            if not isinstance(n.func, (ast.Name, ast.Attribute)):
                raise RuleError("許可されていない呼び出し")
            if any(k.arg is None for k in n.keywords):
                raise RuleError("引数展開は使用できません")
    return tree.body


def validate_programs(programs, symbols=()):
    if not isinstance(programs, dict) or not programs:
        raise RuleError("分類プログラムがありません")

    def local_names(steps):
        names = set()
        for s in steps:
            if s.get("op") in {"assign", "for"}:
                target = ast.parse(s["target"], mode="eval").body
                names.update(n.id for n in ast.walk(target) if isinstance(n, ast.Name))
            names.update(local_names(s.get("then", [])))
            names.update(local_names(s.get("else", [])))
            names.update(local_names(s.get("body", [])))
        return names

    def expression(source, allowed):
        tree = parse_expression(source)
        lambdas = {a.arg for n in ast.walk(tree) if isinstance(n, ast.Lambda) for a in n.args.args}
        unknown = {n.id for n in ast.walk(tree) if isinstance(n, ast.Name)} - allowed - lambdas
        if unknown:
            raise RuleError("未定義の判定変数: " + ", ".join(sorted(unknown)))

    def walk(steps, allowed, depth=0):
        if not isinstance(steps, list) or len(steps) > 1000 or depth > 30:
            raise RuleError("判定手順が複雑すぎます")
        for s in steps:
            if not isinstance(s, dict):
                raise RuleError("判定手順はオブジェクトで指定してください")
            op = s.get("op")
            if op in {"assign", "return", "if"}:
                expression(s["value"] if op != "if" else s["condition"], allowed)
            elif op == "for":
                expression(s["iter"], allowed)
            elif op != "break":
                raise RuleError("未対応の判定手順: " + str(op))
            if op in {"if", "for"}:
                walk(s.get("then", s.get("body", [])), allowed, depth + 1)
                if op == "if":
                    walk(s.get("else", []), allowed, depth + 1)
            if op == "assign":
                target = ast.parse(s["target"], mode="eval").body
                if not isinstance(target, (ast.Name, ast.Subscript, ast.Tuple, ast.List)):
                    raise RuleError("代入先が不正です")
                parse_expression(s["target"])
    for program in programs.values():
        if not isinstance(program, dict) or not isinstance(program.get("args"), list):
            raise RuleError("分類プログラムの引数が不正です")
        allowed = (set(_FUNCTIONS) | set(symbols) | set(programs) |
                   {"_rule_section", "get_active_rule_pack", "param"} |
                   set(program["args"]) | local_names(program.get("steps", [])))
        walk(program.get("steps"), allowed)


class _Return(Exception):
    def __init__(self, value):
        self.value = value


class _Break(Exception):
    pass


class RuleEngine:
    def __init__(self, pack):
        self.pack = pack
        self.remaining = 100000
        self.depth = 0
        self.symbols = copy.deepcopy(pack.get("symbols", {}))
        self.sections = {}
        self.public_pack = None

    def section(self, key):
        if key not in self.sections:
            self.sections[key] = copy.deepcopy(self.pack.get(key, {}))
        return self.sections[key]

    def public(self):
        if self.public_pack is None:
            self.public_pack = {k: copy.deepcopy(v) for k, v in self.pack.items()
                                if k != "programs"}
        return self.public_pack

    def tick(self):
        self.remaining -= 1
        if self.remaining < 0:
            raise RuleError("分類処理の実行上限を超えました")

    def expression(self, source, env):
        return self.node(parse_expression(source), env)

    def node(self, n, env):
        self.tick()
        if isinstance(n, ast.Constant):
            return n.value
        if isinstance(n, ast.Name):
            if n.id not in env:
                raise RuleError("未定義の判定変数: " + n.id)
            return env[n.id]
        if isinstance(n, ast.BinOp):
            a, b = self.node(n.left, env), self.node(n.right, env)
            if isinstance(n.op, ast.LShift) and not 0 <= b <= 32:
                raise RuleError("ビット幅が不正です")
            # Arithmetic only; disallow creating enormous string/list objects.
            if not isinstance(a, (int, float)) or not isinstance(b, (int, float)):
                raise RuleError("演算には数値を指定してください")
            v = _BIN[type(n.op)](a, b)
            if isinstance(v, float) and not math.isfinite(v):
                raise RuleError("判定結果が有限数ではありません")
            if abs(v) > 1e15:
                raise RuleError("判定式の数値が大きすぎます")
            return v
        if isinstance(n, ast.UnaryOp):
            v = self.node(n.operand, env)
            return {ast.Not: operator.not_, ast.USub: operator.neg, ast.UAdd: operator.pos}[type(n.op)](v)
        if isinstance(n, ast.BoolOp):
            v = None
            for item in n.values:
                v = self.node(item, env)
                if (isinstance(n.op, ast.And) and not v) or (isinstance(n.op, ast.Or) and v):
                    break
            return v
        if isinstance(n, ast.Compare):
            a = self.node(n.left, env)
            for op, item in zip(n.ops, n.comparators):
                b = self.node(item, env)
                if not _CMP[type(op)](a, b):
                    return False
                a = b
            return True
        if isinstance(n, ast.IfExp):
            return self.node(n.body if self.node(n.test, env) else n.orelse, env)
        if isinstance(n, (ast.Tuple, ast.List, ast.Set)):
            values = [self.node(x, env) for x in n.elts]
            if isinstance(n, ast.Set):
                return set(values)
            return tuple(values) if isinstance(n, ast.Tuple) else values
        if isinstance(n, ast.Dict):
            return {self.node(k, env): self.node(v, env) for k, v in zip(n.keys, n.values)}
        if isinstance(n, ast.Subscript):
            return self.node(n.value, env)[self.node(n.slice, env)]
        if isinstance(n, ast.Attribute):
            obj = self.node(n.value, env)
            if not isinstance(obj, dict):
                raise RuleError("メソッドは辞書のget/itemsのみ使用できます")
            return getattr(obj, n.attr)
        if isinstance(n, ast.Lambda):
            names = [a.arg for a in n.args.args]
            return lambda *values: self.node(n.body, dict(env, **dict(zip(names, values))))
        if isinstance(n, ast.Call):
            fn = self.node(n.func, env)
            if not callable(fn):
                raise RuleError("呼び出し先が不正です")
            return fn(*[self.node(a, env) for a in n.args],
                      **{k.arg: self.node(k.value, env) for k in n.keywords})
        raise RuleError("未対応の判定式")

    def assign(self, target, value, env):
        n = parse_expression(target)
        def put(t, v):
            if isinstance(t, ast.Name):
                if t.id in _FUNCTIONS or t.id.startswith("_"):
                    raise RuleError("予約名には代入できません")
                env[t.id] = v
            elif isinstance(t, ast.Subscript):
                obj = self.node(t.value, env)
                if not isinstance(obj, dict):
                    raise RuleError("代入先はローカル辞書で指定してください")
                obj[self.node(t.slice, env)] = v
            elif isinstance(t, (ast.Tuple, ast.List)):
                if len(t.elts) != len(v):
                    raise RuleError("代入する要素数が一致しません")
                for child, item in zip(t.elts, v):
                    put(child, item)
            else:
                raise RuleError("代入先が不正です")
        put(n, value)

    def steps(self, steps, env):
        for s in steps:
            self.tick()
            op = s["op"]
            if op == "assign":
                self.assign(s["target"], self.expression(s["value"], env), env)
            elif op == "return":
                raise _Return(self.expression(s["value"], env))
            elif op == "break":
                raise _Break()
            elif op == "if":
                self.steps(s.get("then", []) if self.expression(s["condition"], env) else s.get("else", []), env)
            elif op == "for":
                for value in self.expression(s["iter"], env):
                    self.tick()
                    self.assign(s["target"], value, env)
                    try:
                        self.steps(s["body"], env)
                    except _Break:
                        break

    def run(self, name, *args):
        self.depth += 1
        if self.depth > 20:
            raise RuleError("分類プログラムの呼び出しが深すぎます")
        program = self.pack["programs"][name]
        if len(args) != len(program["args"]):
            raise RuleError("分類プログラムの引数が一致しません")
        # Every call receives fresh containers. JSON cannot mutate the pack,
        # measured features, user settings, or another worker's state.
        env = dict(_FUNCTIONS)
        env.update(self.symbols)
        local_args = copy.deepcopy(args) if self.depth == 1 else args
        env.update(dict(zip(program["args"], local_args)))
        env["_rule_section"] = self.section
        env["get_active_rule_pack"] = self.public
        env["param"] = lambda key: self.pack["_effective_parameters"][key]
        for key in self.pack["programs"]:
            env[key] = lambda *values, _name=key: self.run(_name, *values)
        try:
            self.steps(program["steps"], env)
        except _Return as result:
            return result.value
        finally:
            self.depth -= 1
        return None
