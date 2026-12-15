from __future__ import annotations

import copy
import hashlib
import json
import math
import re
from pathlib import Path
from typing import Any

from rule_engine import RuleEngine, RuleError, validate_programs

FEATURE_SCHEMA_VERSION = 6
RULE_PACK_FORMAT = "bms_filter_attribute_rule_pack"
RULE_PACK_FORMAT_VERSION = 2
_USER_PARAMETERS: dict[str, float] = {}


def _builtin_pack() -> dict[str, Any]:
    path = Path(__file__).resolve().parent / "resources" / "default_attribute_rules.json"
    return json.loads(path.read_text(encoding="utf-8"))


def _deep_merge(base, incoming):
    result = copy.deepcopy(base)
    for key, value in incoming.items():
        if isinstance(value, dict) and isinstance(result.get(key), dict):
            result[key] = _deep_merge(result[key], value)
        else:
            result[key] = copy.deepcopy(value)
    return result


def _canonical_hash(pack):
    public = {k: v for k, v in pack.items() if not str(k).startswith("_")}
    public["effective_parameters"] = pack.get("_effective_parameters", {})
    payload = json.dumps(public, ensure_ascii=False, sort_keys=True, separators=(",", ":"))
    return hashlib.sha256(payload.encode("utf-8")).hexdigest()


def normalize_rule_pack(raw, source=None):
    if not isinstance(raw, dict) or raw.get("format") != RULE_PACK_FORMAT:
        raise ValueError("解析ルールパックの形式が不正です")
    version = int(raw.get("format_version") or 0)
    if version == 1:
        # Legacy numeric packs are adapted using the bundled JSON programs.
        # No attribute-specific classification branches remain in Python.
        merged = _deep_merge(_builtin_pack(), raw)
        merged["format_version"] = 2
        merged["_legacy_format"] = True
    elif version == 2:
        merged = copy.deepcopy(raw)
    else:
        raise ValueError("対応していない解析ルールパック形式です")
    pack_id = str(merged.get("pack_id") or "")
    if not re.fullmatch(r"[A-Za-z0-9._-]+", pack_id):
        raise ValueError("解析ルールパックのpack_idが不正です")
    if int(merged.get("feature_schema_version") or 0) != FEATURE_SCHEMA_VERSION:
        raise ValueError("特徴量形式が一致しません。先にツール本体を更新してください")
    validate_programs(merged.get("programs"), merged.get("symbols", {}))
    for name in ("_attr_scores", "_matches_primary_rule", "classify_attr",
                 "classify_composite_mask", "classify_subcategory", "classify_practice_priority"):
        if name not in merged["programs"]:
            raise ValueError("分類プログラムがありません: " + name)
    parameters = {}
    for name, spec in merged.get("parameters", {}).items():
        value = float(_USER_PARAMETERS.get(name, spec["default"]))
        if not math.isfinite(value) or not float(spec["min"]) <= value <= float(spec["max"]):
            raise ValueError("実質BPM設定が範囲外です: " + name)
        parameters[name] = value
    # Parameter relationships are also defined in JSON, not in the interpreter.
    merged["_effective_parameters"] = parameters
    engine = RuleEngine(merged)
    for expression in merged.get("parameter_constraints", []):
        if not engine.expression(expression, {"param": lambda k: parameters[k]}):
            raise ValueError("境界は 低速乱打上限 ≦ 腕/指境界 ＜ 乱打/ディレイ境界 の順で指定してください")
    for binding in merged.get("parameter_bindings", []):
        path = binding["path"]
        if not isinstance(path, list) or not path or any(not isinstance(k, str) or k.startswith("_") for k in path):
            raise ValueError("境界設定の適用先が不正です")
        target = merged
        for part in path[:-1]:
            target = target[part]
        target[path[-1]] = engine.expression(binding["value"], {"param": lambda k: parameters[k], "min": min, "max": max})
    # Validate all expressions once at load time, rather than silently falling
    # back to stale results on a malformed downloaded pack.
    merged["_source"] = str(source) if source else str(raw.get("_source") or "builtin")
    merged["_hash"] = _canonical_hash(merged)
    return merged


def load_rule_pack_file(path):
    return normalize_rule_pack(json.loads(path.read_text(encoding="utf-8-sig")), path)


def load_rule_pack_directory(pack_dir):
    paths = sorted(pack_dir.glob("*.json")) if pack_dir.exists() else []
    if not paths:
        return normalize_rule_pack(_builtin_pack()), ["同梱の内蔵ルールを使用しています"]
    if len(paths) != 1:
        raise ValueError("解析ルールパックは同時に1つだけ使用できます")
    return load_rule_pack_file(paths[0]), []


_ACTIVE_RULE_PACK = normalize_rule_pack(_builtin_pack())


def get_active_rule_pack():
    return _ACTIVE_RULE_PACK


def get_active_rule_pack_info():
    pack = _ACTIVE_RULE_PACK
    return {"pack_id": str(pack.get("pack_id") or ""), "name": str(pack.get("name") or ""),
            "version": str(pack.get("pack_version") or ""),
            "feature_schema_version": int(pack.get("feature_schema_version") or 0),
            "hash": str(pack.get("_hash") or ""), "source": str(pack.get("_source") or ""),
            "parameters": dict(pack.get("_effective_parameters", {}))}


def set_active_rule_pack(pack):
    global _ACTIVE_RULE_PACK
    _ACTIVE_RULE_PACK = normalize_rule_pack(pack)
    return _ACTIVE_RULE_PACK


def set_user_parameters(values):
    """Atomically validate/apply overrides; on error keep the previous state."""
    global _USER_PARAMETERS, _ACTIVE_RULE_PACK
    previous = _USER_PARAMETERS
    candidate = {str(k): float(v) for k, v in dict(values).items()}
    _USER_PARAMETERS = candidate
    try:
        updated = normalize_rule_pack(_ACTIVE_RULE_PACK)
    except Exception:
        _USER_PARAMETERS = previous
        raise
    _ACTIVE_RULE_PACK = updated
    return updated


def reload_active_rule_pack(pack_dir):
    global _ACTIVE_RULE_PACK
    pack, messages = load_rule_pack_directory(pack_dir)
    _ACTIVE_RULE_PACK = pack
    return pack, messages


def evaluate_rule_program(name, *args):
    # Capture the pack pointer once so a worker sees a consistent definition.
    return RuleEngine(_ACTIVE_RULE_PACK).run(name, *args)


def write_builtin_rule_pack(path):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(_builtin_pack(), ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
