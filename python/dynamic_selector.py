from __future__ import annotations

import json
import math
import re
import shutil
import socket
import sqlite3
import statistics
import threading
import time
import urllib.parse
import urllib.request
import os
import uuid
from collections import Counter
from dataclasses import dataclass, replace
from contextlib import closing
from datetime import datetime
from http import HTTPStatus
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from typing import Any, Iterable

from attr_core import ATTR_CODE_UNDECIDED, ATTR_CODES, ATTR_LABELS, _attr_scores
from core import (
    APP_VERSION, EnvironmentPaths, TableInfo, ToolError, SONGDATA_ACCESS_LOCK,
    SQLITE_BUSY_TIMEOUT_SECONDS, configure_sqlite_connection,
    serialized_songdata_access, load_difficulty_scale_registry, match_difficulty_scale, resolve_difficulty_level,
)

DYNAMIC_FOLDER_NAME = "動的検索"
LEGACY_DYNAMIC_FOLDER_NAMES = ("[oraja-constellator] 動的検索",)
NEXT_ROOT_FOLDER_NAMES = {"easy": "NEXT-EASY", "hard": "NEXT-HARD"}
DYNAMIC_FOLDER_LEAF_NAME = "検索結果 1"
DYNAMIC_RANDOM_FOLDER_NAME = "ランダムコース"
DYNAMIC_RANDOM_COURSE_NAME = "RANDOM 4"
DYNAMIC_RANDOM_COURSE_STAGES = 4
# 「他属性 最大許容度」は詳細傾向ではなく、4つの主属性だけを比較する。
# 乱打の中速/高速/3-3/4-2/5-1などは同じ「乱打」内の詳細であり、互いを他属性扱いしない。
MAJOR_ATTR_SCORE_COLUMNS: dict[int, str] = {
    ATTR_CODES["16分乱打"]: "ca.randa_score",
    ATTR_CODES["腕ガチ"]: "ca.ude_score",
    ATTR_CODES["指ガチ微縦連"]: "ca.yubi_score",
    ATTR_CODES["ディレイ"]: "ca.delay_score",
}
# 難易度表管理ツールは8765から連番で空きポートを探すため、その帯域から十分離す。
DEFAULT_PORT = 18765
PORT_SCAN_COUNT = 20
DEBUG_LOG_MAX_BYTES = 5 * 1024 * 1024
_DEBUG_LOG_LOCK = threading.Lock()


def _debug_log_path() -> Path:
    return Path(__file__).resolve().parent.parent / "logs" / "dynamic_search_debug.log"


def _append_debug_log(event: str, payload: dict[str, Any]) -> bool:
    """動的検索の診断ログをJSON Linesで保存する。

    診断そのものの失敗を隠さないため、各行に実行プロセスの情報を付け、
    JSON化できない値は文字列化してでも記録する。ログ失敗は本処理を止めない。
    """
    path = _debug_log_path()
    try:
        path.parent.mkdir(parents=True, exist_ok=True)
        entry = {
            "timestamp": datetime.now().astimezone().isoformat(timespec="seconds"),
            "event": str(event),
            "app_version": APP_VERSION,
            "pid": os.getpid(),
            "thread": threading.current_thread().name,
            "app_root": str(Path(__file__).resolve().parent.parent),
            **payload,
        }
        line = json.dumps(
            entry, ensure_ascii=False, separators=(",", ":"), default=str
        ) + "\n"
        with _DEBUG_LOG_LOCK:
            if path.exists() and path.stat().st_size >= DEBUG_LOG_MAX_BYTES:
                backup = path.with_suffix(path.suffix + ".1")
                try:
                    if backup.exists():
                        backup.unlink()
                    path.replace(backup)
                except OSError:
                    pass
            with path.open("a", encoding="utf-8") as fh:
                fh.write(line)
                fh.flush()
        return True
    except Exception as exc:
        # 本ログが書けない場合でも、可能なら隣のfallbackへ理由だけ残す。
        try:
            fallback = path.with_name("dynamic_search_debug_fallback.log")
            fallback.parent.mkdir(parents=True, exist_ok=True)
            with fallback.open("a", encoding="utf-8") as fh:
                fh.write(
                    f"{datetime.now().astimezone().isoformat(timespec='seconds')} "
                    f"event={event} version={APP_VERSION} pid={os.getpid()} "
                    f"log_error={type(exc).__name__}: {exc}\n"
                )
                fh.flush()
        except Exception:
            pass
        return False


def _diagnose_dynamic_projection(env: EnvironmentPaths) -> dict[str, Any]:
    """beatorajaのCommandBar相当SQLを再現し、件数が増える段階を診断する。"""
    result: dict[str, Any] = {"dynamic_sql": dynamic_folder_sql()}
    if env.score_db is None or not Path(env.score_db).exists():
        result["error"] = "score.db が見つかりません"
        return result
    try:
        with closing(_connect(env.song_db, timeout=20)) as con:
            con.execute("ATTACH DATABASE ? AS scoredb", (str(env.score_db),))
            if env.scorelog_db is not None and Path(env.scorelog_db).exists():
                con.execute("ATTACH DATABASE ? AS scorelogdb", (str(env.scorelog_db),))
            # CommandBarはsong列だけSELECT DISTINCTするため、path/sha/mode/favoriteで行単位を再現できる。
            rows = [dict(row) for row in con.execute(
                "SELECT DISTINCT lower(song.sha256) AS sha256, song.path, song.mode, song.favorite "
                "FROM song LEFT OUTER JOIN scoredb.score AS score "
                "ON lower(song.sha256)=lower(score.sha256) WHERE " + dynamic_folder_sql()
            ).fetchall()]
            hashes = [str(row.get("sha256") or "") for row in rows if row.get("sha256")]
            unique_hashes = sorted(set(hashes))
            hash_counts = Counter(hashes)
            duplicate_hashes = {h: n for h, n in hash_counts.items() if n > 1}
            mode_counts = Counter(str(int(row.get("mode") or 0)) for row in rows)
            invisible_rows = sum(1 for row in rows if int(row.get("favorite") or 0) & 12)
            result.update({
                "commandbar_distinct_rows": len(rows),
                "commandbar_unique_sha256": len(unique_hashes),
                "duplicate_path_extra_rows": len(rows) - len(unique_hashes),
                "duplicate_sha256_count": len(duplicate_hashes),
                "duplicate_sha256_top": [
                    {"sha256": h, "rows": n}
                    for h, n in sorted(duplicate_hashes.items(), key=lambda item: (-item[1], item[0]))[:20]
                ],
                "mode_counts": dict(sorted(mode_counts.items())),
                "invisible_flag_rows": invisible_rows,
            })
            if unique_hashes:
                placeholders = ",".join("?" for _ in unique_hashes)
                membership_rows = con.execute(
                    f"SELECT lower(sha256) AS sha256, COUNT(*) AS n "
                    f"FROM bmscf_v2_table_membership WHERE lower(sha256) IN ({placeholders}) "
                    "GROUP BY lower(sha256)",
                    unique_hashes,
                ).fetchall()
                membership_counts = {str(row[0]): int(row[1]) for row in membership_rows}
                result.update({
                    "membership_rows_total": sum(membership_counts.values()),
                    "membership_multi_sha256_count": sum(1 for n in membership_counts.values() if n > 1),
                    "membership_max_per_sha256": max(membership_counts.values(), default=0),
                })
                score_rows = con.execute(
                    f"SELECT lower(sha256) AS sha256, COUNT(*) AS n "
                    f"FROM scoredb.score WHERE lower(sha256) IN ({placeholders}) "
                    "GROUP BY lower(sha256)",
                    unique_hashes,
                ).fetchall()
                score_counts = {str(row[0]): int(row[1]) for row in score_rows}
                result.update({
                    "score_rows_total": sum(score_counts.values()),
                    "score_sha256_with_rows": len(score_counts),
                    "score_multi_sha256_count": sum(1 for n in score_counts.values() if n > 1),
                    "score_max_rows_per_sha256": max(score_counts.values(), default=0),
                    "score_row_histogram": dict(sorted(Counter(score_counts.values()).items())),
                })
                # scorelog は1譜面に複数の更新履歴を持てる。SONG COUNTの水増し量との一致を直接確認する。
                if env.scorelog_db is not None and Path(env.scorelog_db).exists():
                    scorelog_rows = con.execute(
                        f"SELECT lower(sha256) AS sha256, COUNT(*) AS n "
                        f"FROM scorelogdb.scorelog WHERE lower(sha256) IN ({placeholders}) "
                        "GROUP BY lower(sha256)",
                        unique_hashes,
                    ).fetchall()
                    scorelog_counts = {str(row[0]): int(row[1]) for row in scorelog_rows}
                    scorelog_update = con.execute(
                        f"SELECT "
                        "SUM(CASE WHEN clear>oldclear THEN 1 ELSE 0 END) AS clear_updates, "
                        "SUM(CASE WHEN score>oldscore THEN 1 ELSE 0 END) AS score_updates, "
                        "SUM(CASE WHEN combo>oldcombo THEN 1 ELSE 0 END) AS combo_updates, "
                        "SUM(CASE WHEN minbp<oldminbp THEN 1 ELSE 0 END) AS bp_updates "
                        f"FROM scorelogdb.scorelog WHERE lower(sha256) IN ({placeholders})",
                        unique_hashes,
                    ).fetchone()
                    clear_updates, score_updates, combo_updates, bp_updates = [int(v or 0) for v in scorelog_update]
                    result.update({
                        "scorelog_rows_total": sum(scorelog_counts.values()),
                        "scorelog_sha256_with_rows": len(scorelog_counts),
                        "scorelog_multi_sha256_count": sum(1 for n in scorelog_counts.values() if n > 1),
                        "scorelog_max_rows_per_sha256": max(scorelog_counts.values(), default=0),
                        "scorelog_row_histogram": dict(sorted(Counter(scorelog_counts.values()).items())),
                        "scorelog_duplicate_extra_rows": sum(max(0, n - 1) for n in scorelog_counts.values()),
                        "scorelog_clear_update_rows": clear_updates,
                        "scorelog_score_update_rows": score_updates,
                        "scorelog_combo_update_rows": combo_updates,
                        "scorelog_bp_update_rows": bp_updates,
                        "scorelog_top": [
                            {"sha256": h, "rows": n}
                            for h, n in sorted(scorelog_counts.items(), key=lambda item: (-item[1], item[0]))[:20]
                            if n > 1
                        ],
                    })
                else:
                    result["scorelog_error"] = "scorelog.db が見つかりません"
    except Exception as exc:
        result["error"] = f"{type(exc).__name__}: {exc}"
    return result

CLEAR_LABELS = {
    0: "NO PLAY",
    1: "FAILED",
    2: "ASSIST EASY",
    3: "LIGHT ASSIST EASY",
    4: "EASY",
    5: "NORMAL",
    6: "HARD",
    7: "EX HARD",
    8: "FULL COMBO",
    9: "PERFECT",
    10: "MAX",
}

LAMP_OPTIONS: list[dict[str, Any]] = [
    {"value": "any", "label": "指定なし", "mode": "any", "threshold": None},
    {"value": "unplayed", "label": "未プレイ", "mode": "unplayed", "threshold": None},
    {"value": "exact_failed", "label": "現在FAILED", "mode": "exact", "threshold": 1},
    {"value": "exact_assist", "label": "現在ASSIST EASY", "mode": "exact", "threshold": 2},
    {"value": "exact_light_assist", "label": "現在LIGHT ASSIST EASY", "mode": "exact", "threshold": 3},
    {"value": "exact_easy", "label": "現在EASY", "mode": "exact", "threshold": 4},
    {"value": "exact_normal", "label": "現在NORMAL", "mode": "exact", "threshold": 5},
    {"value": "exact_hard", "label": "現在HARD", "mode": "exact", "threshold": 6},
    {"value": "exact_exhard", "label": "現在EXH", "mode": "exact", "threshold": 7},
    {"value": "exact_fc", "label": "現在FULL COMBO", "mode": "exact", "threshold": 8},
    {"value": "exact_perfect", "label": "現在PERFECT", "mode": "exact", "threshold": 9},
    {"value": "exact_max", "label": "現在MAX", "mode": "exact", "threshold": 10},
    {"value": "below_easy", "label": "未EASY", "mode": "below", "threshold": 4},
    {"value": "below_hard", "label": "未HARD", "mode": "below", "threshold": 6},
    {"value": "below_exhard", "label": "未EXH", "mode": "below", "threshold": 7},
    {"value": "below_fc", "label": "未FC", "mode": "below", "threshold": 8},
]
_LAMP_BY_VALUE = {item["value"]: item for item in LAMP_OPTIONS}

SORT_KEYS = {"level", "effective_bpm", "trend", "density", "minbp", "last_play", "title"}


def _parse_sort(payload: dict[str, Any], condition: "SearchCondition") -> tuple[str, bool]:
    sort_key = str(payload.get("sort_key") or "level").strip()
    if sort_key not in SORT_KEYS:
        raise DynamicSelectorError("並び順が不正です")
    if sort_key == "trend" and not condition.attr_enabled:
        raise DynamicSelectorError("傾向の強さ順を使う場合は譜面傾向を指定してください")
    raw_desc = payload.get("sort_desc", False)
    if isinstance(raw_desc, str):
        sort_desc = raw_desc.strip().lower() in {"1", "true", "yes", "on", "desc"}
    else:
        sort_desc = bool(raw_desc)
    return sort_key, sort_desc


class DynamicSelectorError(ToolError):
    pass


@dataclass(frozen=True)
class SearchCondition:
    table_id: str
    level_min_order: int
    level_max_order: int
    attr_enabled: bool = False
    attr_code: int = ATTR_CODE_UNDECIDED
    include_secondary: bool = True
    bpm_min: float | None = None
    bpm_max: float | None = None
    lamp_value: str = "any"
    density_mode: str = "any"
    density_percent: float | None = None
    last_play_days_min: int | None = None
    other_attr_max: float | None = None
    randa_speed: str = "any"
    randa_shape: str = "any"
    randa_shape_min: float | None = None

    @classmethod
    def from_payload(cls, payload: dict[str, Any]) -> "SearchCondition":
        def optional_float(value: Any) -> float | None:
            if value in (None, ""):
                return None
            number = float(value)
            if number < 0 or number > 1000:
                raise DynamicSelectorError("BPMは0～1000の範囲で指定してください")
            return number

        table_id = str(payload.get("table_id") or "").strip()
        if not table_id:
            raise DynamicSelectorError("難易度表を選択してください")
        try:
            low = int(payload.get("level_min_order"))
            high = int(payload.get("level_max_order"))
        except (TypeError, ValueError) as exc:
            raise DynamicSelectorError("レベル範囲が不正です") from exc
        if low > high:
            low, high = high, low
        attr_enabled = bool(payload.get("attr_enabled", False))
        try:
            attr_code = int(payload.get("attr_code", ATTR_CODE_UNDECIDED))
        except (TypeError, ValueError) as exc:
            raise DynamicSelectorError("譜面傾向が不正です") from exc
        valid_codes = {ATTR_CODE_UNDECIDED, *ATTR_CODES.values()}
        if attr_code not in valid_codes:
            raise DynamicSelectorError("譜面傾向が不正です")
        bpm_min = optional_float(payload.get("bpm_min"))
        bpm_max = optional_float(payload.get("bpm_max"))
        if bpm_min is not None and bpm_max is not None and bpm_min > bpm_max:
            bpm_min, bpm_max = bpm_max, bpm_min
        lamp_value = str(payload.get("lamp_value") or "any")
        if lamp_value not in _LAMP_BY_VALUE:
            raise DynamicSelectorError("ランプ条件が不正です")
        density_mode = str(payload.get("density_mode") or "any")
        if density_mode not in {"any", "top", "bottom"}:
            raise DynamicSelectorError("平均密度順位の条件が不正です")
        density_percent: float | None = None
        if density_mode != "any":
            raw_density_percent = payload.get("density_percent")
            if raw_density_percent in (None, ""):
                raise DynamicSelectorError("平均密度順位の割合を指定してください")
            try:
                density_percent = float(raw_density_percent)
            except (TypeError, ValueError) as exc:
                raise DynamicSelectorError("平均密度順位の割合が不正です") from exc
            if density_percent <= 0 or density_percent > 100:
                raise DynamicSelectorError("平均密度順位は0より大きく100以下で指定してください")

        last_play_days_min: int | None = None
        raw_last_play = payload.get("last_play_days_min")
        if raw_last_play not in (None, ""):
            try:
                last_play_days_min = int(raw_last_play)
            except (TypeError, ValueError) as exc:
                raise DynamicSelectorError("最終プレイからの日数が不正です") from exc
            if last_play_days_min < 0 or last_play_days_min > 36500:
                raise DynamicSelectorError("最終プレイからの日数は0～36500日で指定してください")

        other_attr_max: float | None = None
        raw_other_attr = payload.get("other_attr_max")
        if raw_other_attr not in (None, ""):
            if not attr_enabled:
                raise DynamicSelectorError("他属性の最大許容度を使う場合は譜面傾向を指定してください")
            try:
                other_attr_max = float(raw_other_attr) / 100.0
            except (TypeError, ValueError) as exc:
                raise DynamicSelectorError("他属性の最大許容度が不正です") from exc
            if other_attr_max < 0 or other_attr_max > 1:
                raise DynamicSelectorError("他属性の最大許容度は0～100%で指定してください")

        randa_speed = str(payload.get("randa_speed") or "any").strip().lower()
        if randa_speed not in {"any", "mid", "high"}:
            raise DynamicSelectorError("乱打速度帯が不正です")
        randa_shape = str(payload.get("randa_shape") or "any").strip().lower()
        if randa_shape not in {"any", "33", "42", "51"}:
            raise DynamicSelectorError("乱打細分類が不正です")
        randa_shape_min: float | None = None
        raw_shape_min = payload.get("randa_shape_min")
        if raw_shape_min not in (None, ""):
            try:
                randa_shape_min = float(raw_shape_min) / 100.0
            except (TypeError, ValueError) as exc:
                raise DynamicSelectorError("乱打細分類の最低出現率が不正です") from exc
            if randa_shape_min < 0 or randa_shape_min > 1:
                raise DynamicSelectorError("乱打細分類の最低出現率は0～100%で指定してください")
        randa_code = ATTR_CODES["16分乱打"]
        if (randa_speed != "any" or randa_shape != "any" or randa_shape_min is not None) and not (attr_enabled and attr_code == randa_code):
            raise DynamicSelectorError("乱打細分類を使う場合は譜面傾向を16分乱打にしてください")
        if randa_shape == "any":
            randa_shape_min = None
        return cls(
            table_id=table_id,
            level_min_order=low,
            level_max_order=high,
            attr_enabled=attr_enabled,
            attr_code=attr_code,
            include_secondary=bool(payload.get("include_secondary", True)),
            bpm_min=bpm_min,
            bpm_max=bpm_max,
            lamp_value=lamp_value,
            density_mode=density_mode,
            density_percent=density_percent,
            last_play_days_min=last_play_days_min,
            other_attr_max=other_attr_max,
            randa_speed=randa_speed,
            randa_shape=randa_shape,
            randa_shape_min=randa_shape_min,
        )

    def to_payload(self) -> dict[str, Any]:
        return {
            "table_id": self.table_id,
            "level_min_order": self.level_min_order,
            "level_max_order": self.level_max_order,
            "attr_enabled": self.attr_enabled,
            "attr_code": self.attr_code,
            "include_secondary": self.include_secondary,
            "bpm_min": self.bpm_min,
            "bpm_max": self.bpm_max,
            "lamp_value": self.lamp_value,
            "density_mode": self.density_mode,
            "density_percent": self.density_percent,
            "last_play_days_min": self.last_play_days_min,
            "other_attr_max": None if self.other_attr_max is None else round(self.other_attr_max * 100.0, 4),
            "randa_speed": self.randa_speed,
            "randa_shape": self.randa_shape,
            "randa_shape_min": None if self.randa_shape_min is None else round(self.randa_shape_min * 100.0, 4),
        }


def _connect(path: Path, *, timeout: int = SQLITE_BUSY_TIMEOUT_SECONDS) -> sqlite3.Connection:
    timeout = max(int(timeout), SQLITE_BUSY_TIMEOUT_SECONDS)
    con = sqlite3.connect(str(path), timeout=timeout)
    configure_sqlite_connection(con, timeout_seconds=timeout)
    con.row_factory = sqlite3.Row
    return con


def _ensure_songdata_schema(con: sqlite3.Connection) -> None:
    con.executescript(
        """
        CREATE TABLE IF NOT EXISTS bmscf_chart_analysis (
            sha256 TEXT PRIMARY KEY,
            error TEXT NOT NULL DEFAULT '',
            attr INTEGER,
            attr2 INTEGER,
            grid_bpm REAL,
            attr_conf REAL
        );

        CREATE TABLE IF NOT EXISTS bmscf_v2_table_catalog (
            table_id TEXT PRIMARY KEY,
            table_name TEXT NOT NULL,
            table_tag TEXT NOT NULL DEFAULT '',
            source_url TEXT NOT NULL DEFAULT '',
            level_count INTEGER NOT NULL DEFAULT 0,
            chart_count INTEGER NOT NULL DEFAULT 0,
            synced_at INTEGER NOT NULL DEFAULT 0
        );

        CREATE TABLE IF NOT EXISTS bmscf_v2_level_catalog (
            table_id TEXT NOT NULL,
            level_order INTEGER NOT NULL,
            level_text TEXT NOT NULL,
            level_number REAL,
            chart_count INTEGER NOT NULL DEFAULT 0,
            PRIMARY KEY (table_id, level_order)
        );
        CREATE INDEX IF NOT EXISTS idx_bmscf_v2_level_text
            ON bmscf_v2_level_catalog(table_id, level_text);

        CREATE TABLE IF NOT EXISTS bmscf_v2_table_membership (
            sha256 TEXT NOT NULL,
            table_id TEXT NOT NULL,
            level_order INTEGER NOT NULL,
            level_text TEXT NOT NULL,
            level_number REAL,
            PRIMARY KEY (sha256, table_id, level_order)
        );
        CREATE INDEX IF NOT EXISTS idx_bmscf_v2_membership_filter
            ON bmscf_v2_table_membership(table_id, level_order, sha256);
        CREATE INDEX IF NOT EXISTS idx_bmscf_v2_membership_sha
            ON bmscf_v2_table_membership(sha256, table_id);

        CREATE TABLE IF NOT EXISTS bmscf_v2_filter_state (
            slot_id INTEGER PRIMARY KEY,
            active INTEGER NOT NULL DEFAULT 0,
            table_id TEXT NOT NULL DEFAULT '',
            level_min_order INTEGER NOT NULL DEFAULT 0,
            level_max_order INTEGER NOT NULL DEFAULT 0,
            attr_enabled INTEGER NOT NULL DEFAULT 0,
            attr_code INTEGER NOT NULL DEFAULT 0,
            include_secondary INTEGER NOT NULL DEFAULT 1,
            bpm_min REAL,
            bpm_max REAL,
            lamp_mode TEXT NOT NULL DEFAULT 'any',
            lamp_threshold INTEGER,
            density_mode TEXT NOT NULL DEFAULT 'any',
            density_percent REAL,
            density_threshold REAL,
            last_play_days_min INTEGER,
            other_attr_max REAL,
            updated_at INTEGER NOT NULL DEFAULT 0
        );

        CREATE TABLE IF NOT EXISTS bmscf_v2_current_selection (
            sha256 TEXT PRIMARY KEY,
            path TEXT NOT NULL DEFAULT ''
        );

        CREATE TABLE IF NOT EXISTS bmscf_v2_slot_selection (
            slot_id INTEGER NOT NULL,
            sha256 TEXT NOT NULL,
            path TEXT NOT NULL DEFAULT '',
            PRIMARY KEY (slot_id, sha256)
        );
        CREATE INDEX IF NOT EXISTS idx_bmscf_v2_slot_selection_path
            ON bmscf_v2_slot_selection(slot_id, path);

        CREATE TABLE IF NOT EXISTS bmscf_v2_next_config (
            config_id INTEGER PRIMARY KEY CHECK(config_id=1),
            recent_days INTEGER NOT NULL DEFAULT 14,
            max_sources INTEGER NOT NULL DEFAULT 24,
            candidates_per_source INTEGER NOT NULL DEFAULT 8,
            selection_policy TEXT NOT NULL DEFAULT 'fill',
            updated_at INTEGER NOT NULL DEFAULT 0,
            defaults_version INTEGER NOT NULL DEFAULT 34
        );
        INSERT OR IGNORE INTO bmscf_v2_next_config(
            config_id, recent_days, max_sources, candidates_per_source, updated_at
        ) VALUES (1, 14, 24, 8, 0);

        CREATE TABLE IF NOT EXISTS bmscf_v2_next_exclusion (
            kind TEXT NOT NULL,
            sha256 TEXT NOT NULL,
            PRIMARY KEY (kind, sha256)
        );

        CREATE TABLE IF NOT EXISTS bmscf_v2_next_source (
            kind TEXT NOT NULL,
            source_sha256 TEXT NOT NULL,
            source_path TEXT NOT NULL DEFAULT '',
            source_date INTEGER NOT NULL DEFAULT 0,
            table_id TEXT NOT NULL DEFAULT '',
            level_order INTEGER NOT NULL DEFAULT 0,
            level_text TEXT NOT NULL DEFAULT '',
            attr_label TEXT NOT NULL DEFAULT '',
            title TEXT NOT NULL DEFAULT '',
            subtitle TEXT NOT NULL DEFAULT '',
            folder_name TEXT NOT NULL DEFAULT '',
            sort_order INTEGER NOT NULL DEFAULT 0,
            excluded INTEGER NOT NULL DEFAULT 0,
            trend_group TEXT NOT NULL DEFAULT '',
            PRIMARY KEY (kind, source_sha256)
        );

        CREATE TABLE IF NOT EXISTS bmscf_v2_next_selection (
            kind TEXT NOT NULL,
            source_sha256 TEXT NOT NULL,
            target_sha256 TEXT NOT NULL,
            path TEXT NOT NULL DEFAULT '',
            similarity REAL NOT NULL DEFAULT 0,
            rank_order INTEGER NOT NULL DEFAULT 0,
            PRIMARY KEY (kind, source_sha256, target_sha256)
        );
        CREATE INDEX IF NOT EXISTS idx_bmscf_v2_next_selection_path
            ON bmscf_v2_next_selection(kind, source_sha256, path);

        CREATE TABLE IF NOT EXISTS bmscf_v2_next_feature_stats (
            family TEXT NOT NULL,
            feature TEXT NOT NULL,
            median REAL NOT NULL DEFAULT 0,
            iqr REAL NOT NULL DEFAULT 1,
            sample_count INTEGER NOT NULL DEFAULT 0,
            updated_at INTEGER NOT NULL DEFAULT 0,
            PRIMARY KEY (family, feature)
        );

        CREATE TABLE IF NOT EXISTS bmscf_v2_next_reclog (
            log_id INTEGER PRIMARY KEY AUTOINCREMENT,
            kind TEXT NOT NULL,
            source_sha256 TEXT NOT NULL,
            target_sha256 TEXT NOT NULL,
            mode TEXT NOT NULL DEFAULT '',
            shown_at INTEGER NOT NULL DEFAULT 0,
            feedback INTEGER NOT NULL DEFAULT 0
        );
        CREATE INDEX IF NOT EXISTS idx_bmscf_v2_next_reclog_target
            ON bmscf_v2_next_reclog(target_sha256, shown_at);
        """
    )
    selection_columns = {str(row[1]) for row in con.execute("PRAGMA table_info(bmscf_v2_current_selection)")}
    if "path" not in selection_columns:
        con.execute("ALTER TABLE bmscf_v2_current_selection ADD COLUMN path TEXT NOT NULL DEFAULT ''")
    con.execute("CREATE INDEX IF NOT EXISTS idx_bmscf_v2_current_selection_path ON bmscf_v2_current_selection(path)")

    analysis_columns = {str(row[1]) for row in con.execute("PRAGMA table_info(bmscf_chart_analysis)")}
    for column_name, column_type in (
        ("error", "TEXT NOT NULL DEFAULT ''"),
        ("attr", "INTEGER"),
        ("attr2", "INTEGER"),
        ("attr_sub", "INTEGER"),
        ("composite_mask", "INTEGER"),
        ("grid_bpm", "REAL"),
        ("attr_conf", "REAL"),
        ("avg_density", "REAL"),
        ("avg_chord", "REAL"),
        ("chord_ge3", "REAL"),
        ("micro_rate", "REAL"),
        ("subgrid_rate", "REAL"),
        ("randa_33_rate", "REAL"),
        ("randa_42_rate", "REAL"),
        ("randa_51_rate", "REAL"),
        ("stair_rate", "REAL"),
        ("ude_score", "REAL"),
        ("yubi_score", "REAL"),
        ("randa_score", "REAL"),
        ("delay_score", "REAL"),
        ("d10", "REAL"),
    ):
        if column_name not in analysis_columns:
            con.execute(f"ALTER TABLE bmscf_chart_analysis ADD COLUMN {column_name} {column_type}")

    next_config_columns = {str(row[1]) for row in con.execute("PRAGMA table_info(bmscf_v2_next_config)")}
    if "algorithm" not in next_config_columns:
        con.execute("ALTER TABLE bmscf_v2_next_config ADD COLUMN algorithm TEXT NOT NULL DEFAULT 'v2'")
        con.execute("UPDATE bmscf_v2_next_config SET candidates_per_source=MIN(candidates_per_source,30)")
    if "selection_policy" not in next_config_columns:
        con.execute("ALTER TABLE bmscf_v2_next_config ADD COLUMN selection_policy TEXT NOT NULL DEFAULT 'fill'")
    if "defaults_version" not in next_config_columns:
        con.execute("ALTER TABLE bmscf_v2_next_config ADD COLUMN defaults_version INTEGER NOT NULL DEFAULT 0")
    defaults_row = con.execute(
        "SELECT max_sources,candidates_per_source,COALESCE(defaults_version,0) FROM bmscf_v2_next_config WHERE config_id=1"
    ).fetchone()
    if defaults_row and int(defaults_row[2] or 0) < 29:
        old_sources = int(defaults_row[0] or 12)
        old_candidates = int(defaults_row[1] or 12)
        # 既定値は十分な起点数を確保しつつ、既存のユーザー設定は尊重する。
        new_sources = 24 if old_sources <= 12 else old_sources
        new_candidates = 8 if old_candidates >= 8 else old_candidates
        con.execute(
            "UPDATE bmscf_v2_next_config SET max_sources=?,candidates_per_source=?,defaults_version=29 WHERE config_id=1",
            (new_sources, new_candidates),
        )
    con.execute("UPDATE bmscf_v2_next_config SET algorithm='v2' WHERE COALESCE(algorithm,'')='' ")
    con.execute("UPDATE bmscf_v2_next_config SET selection_policy='fill' WHERE COALESCE(selection_policy,'') NOT IN ('fill','quality')")

    next_source_columns = {str(row[1]) for row in con.execute("PRAGMA table_info(bmscf_v2_next_source)")}
    for column_name, column_type in (
        ("difficulty_value", "REAL"),
        ("mastery", "REAL"),
        ("source_weight", "REAL"),
        ("support_count", "INTEGER NOT NULL DEFAULT 1"),
        ("warmup_flag", "INTEGER NOT NULL DEFAULT 0"),
        ("excluded", "INTEGER NOT NULL DEFAULT 0"),
        ("trend_group", "TEXT NOT NULL DEFAULT ''"),
        ("reason_json", "TEXT NOT NULL DEFAULT '{}'"),
    ):
        if column_name not in next_source_columns:
            con.execute(f"ALTER TABLE bmscf_v2_next_source ADD COLUMN {column_name} {column_type}")

    next_selection_columns = {str(row[1]) for row in con.execute("PRAGMA table_info(bmscf_v2_next_selection)")}
    for column_name, column_type in (
        ("mode", "TEXT NOT NULL DEFAULT 'reproduce'"),
        ("score", "REAL NOT NULL DEFAULT 0"),
        ("reason_json", "TEXT NOT NULL DEFAULT '{}'"),
        ("target_table_id", "TEXT NOT NULL DEFAULT ''"),
        ("target_level_text", "TEXT NOT NULL DEFAULT ''"),
        ("target_title", "TEXT NOT NULL DEFAULT ''"),
        ("target_subtitle", "TEXT NOT NULL DEFAULT ''"),
    ):
        if column_name not in next_selection_columns:
            con.execute(f"ALTER TABLE bmscf_v2_next_selection ADD COLUMN {column_name} {column_type}")

    filter_columns = {str(row[1]) for row in con.execute("PRAGMA table_info(bmscf_v2_filter_state)")}
    for column_name, column_type in (
        ("slot_name", "TEXT NOT NULL DEFAULT ''"),
        ("sort_order", "INTEGER NOT NULL DEFAULT 0"),
        ("random_course_enabled", "INTEGER NOT NULL DEFAULT 1"),
        ("density_mode", "TEXT NOT NULL DEFAULT 'any'"),
        ("density_percent", "REAL"),
        ("density_threshold", "REAL"),
        ("last_play_days_min", "INTEGER"),
        ("other_attr_max", "REAL"),
        ("randa_speed", "TEXT NOT NULL DEFAULT 'any'"),
        ("randa_shape", "TEXT NOT NULL DEFAULT 'any'"),
        ("randa_shape_min", "REAL"),
    ):
        if column_name not in filter_columns:
            con.execute(f"ALTER TABLE bmscf_v2_filter_state ADD COLUMN {column_name} {column_type}")
    con.execute(
        """
        INSERT OR IGNORE INTO bmscf_v2_filter_state(
            slot_id, active, table_id, level_min_order, level_max_order,
            attr_enabled, attr_code, include_secondary, lamp_mode, updated_at,
            slot_name, sort_order, random_course_enabled, randa_speed, randa_shape
        ) VALUES (1, 0, '', 0, 0, 0, 0, 1, 'any', 0, ?, 0, 1, 'any', 'any')
        """,
        (DYNAMIC_FOLDER_LEAF_NAME,),
    )
    con.execute(
        "UPDATE bmscf_v2_filter_state SET slot_name=? WHERE slot_id=1 AND COALESCE(slot_name,'')=''",
        (DYNAMIC_FOLDER_LEAF_NAME,),
    )
    # 旧形式の単一確定集合がある場合は、初回だけ検索スロット1へ移行する。
    slot_selection_count = int(con.execute("SELECT COUNT(*) FROM bmscf_v2_slot_selection").fetchone()[0])
    if slot_selection_count == 0:
        con.execute(
            "INSERT OR IGNORE INTO bmscf_v2_slot_selection(slot_id, sha256, path) "
            "SELECT 1, lower(sha256), path FROM bmscf_v2_current_selection "
            "WHERE COALESCE(sha256,'')<>'' AND COALESCE(path,'')<>''"
        )


def _ensure_note_schema(note_db: Path) -> None:
    note_db.parent.mkdir(parents=True, exist_ok=True)
    with closing(_connect(note_db)) as con:
        configure_sqlite_connection(con, tool_owned=True)
        con.execute(
            """
            CREATE TABLE IF NOT EXISTS chart_note (
                sha256 TEXT PRIMARY KEY,
                memo TEXT NOT NULL DEFAULT '',
                updated_at INTEGER NOT NULL DEFAULT 0
            )
            """
        )
        con.commit()


@serialized_songdata_access
def ensure_dynamic_schema(song_db: Path, note_db: Path) -> None:
    if not song_db.exists():
        raise DynamicSelectorError(f"songdata.dbが見つかりません: {song_db}")
    with closing(_connect(song_db)) as con:
        _ensure_songdata_schema(con)
        con.commit()
    _ensure_note_schema(note_db)


def _parse_level_number(level_text: str) -> float | None:
    matches = re.findall(r"-?\d+(?:\.\d+)?", str(level_text))
    if not matches:
        return None
    try:
        return float(matches[-1])
    except ValueError:
        return None


def _ordered_levels(table: TableInfo) -> list[tuple[int, str, float | None, Any]]:
    raw: list[tuple[int, str, float | None, Any]] = []
    for original_index, (level_text, level) in enumerate(table.levels.items()):
        raw.append((original_index, level_text, _parse_level_number(level_text), level))
    if raw and all(item[2] is not None for item in raw):
        raw.sort(key=lambda item: (float(item[2]), item[0], item[1].casefold()))
    return [(order, text, number, level) for order, (_idx, text, number, level) in enumerate(raw)]


def _refresh_attribute_scores(con: sqlite3.Connection) -> int:
    """既存解析特徴量から動的検索用の0～1属性スコアを再計算する。"""
    rows = con.execute(
        "SELECT sha256, grid_bpm, avg_chord, chord_ge3, micro_rate, subgrid_rate "
        "FROM bmscf_chart_analysis WHERE COALESCE(error,'')=''"
    ).fetchall()
    updates: list[tuple[float, float, float, float, str]] = []
    for row in rows:
        try:
            scores = _attr_scores({
                "grid_bpm": float(row["grid_bpm"] or 0.0),
                "avg_chord": float(row["avg_chord"] or 0.0),
                "chord_ge3": float(row["chord_ge3"] or 0.0),
                "micro_rate": float(row["micro_rate"] or 0.0),
                "subgrid_rate": float(row["subgrid_rate"] or 0.0),
            })
        except Exception:
            scores = {}
        updates.append((
            min(1.0, max(0.0, float(scores.get(ATTR_CODES["腕ガチ"], 0.0) or 0.0))),
            min(1.0, max(0.0, float(scores.get(ATTR_CODES["指ガチ微縦連"], 0.0) or 0.0))),
            min(1.0, max(0.0, float(scores.get(ATTR_CODES["16分乱打"], 0.0) or 0.0))),
            min(1.0, max(0.0, float(scores.get(ATTR_CODES["ディレイ"], 0.0) or 0.0))),
            str(row["sha256"] or ""),
        ))
    if updates:
        con.executemany(
            "UPDATE bmscf_chart_analysis SET ude_score=?, yubi_score=?, randa_score=?, delay_score=? WHERE sha256=?",
            updates,
        )
    return len(updates)


@serialized_songdata_access
def sync_dynamic_membership(song_db: Path, tables: Iterable[TableInfo]) -> dict[str, int]:
    """難易度表所属をv2用の単純な表へ同期する。解析結果は既存表をそのまま利用する。"""
    if not song_db.exists():
        raise DynamicSelectorError(f"songdata.dbが見つかりません: {song_db}")
    usable_tables = [table for table in tables if not table.error and table.levels]
    with closing(_connect(song_db, timeout=30)) as con:
        _ensure_songdata_schema(con)
        con.commit()
        sha_by_md5: dict[str, str] = {}
        known_sha: set[str] = set()
        for row in con.execute("SELECT lower(sha256) AS sha256, lower(md5) AS md5 FROM song"):
            sha = str(row["sha256"] or "").strip()
            md5 = str(row["md5"] or "").strip()
            if sha:
                known_sha.add(sha)
                if md5:
                    sha_by_md5[md5] = sha

        catalog_rows: list[tuple[Any, ...]] = []
        level_rows: list[tuple[Any, ...]] = []
        membership_rows: set[tuple[Any, ...]] = set()
        now = int(time.time())
        missing_hash = 0
        for table in usable_tables:
            table_chart_sha: set[str] = set()
            ordered = _ordered_levels(table)
            for level_order, level_text, level_number, level in ordered:
                level_sha: set[str] = set()
                for chart in level.charts.values():
                    normalized = chart.normalized()
                    sha = normalized.sha256
                    if sha and sha not in known_sha:
                        sha = ""
                    if not sha and normalized.md5:
                        sha = sha_by_md5.get(normalized.md5, "")
                    if not sha:
                        missing_hash += 1
                        continue
                    level_sha.add(sha)
                    table_chart_sha.add(sha)
                    membership_rows.add((sha, table.table_id, level_order, level_text, level_number))
                level_rows.append((table.table_id, level_order, level_text, level_number, len(level_sha)))
            catalog_rows.append((
                table.table_id,
                table.name,
                table.tag,
                table.url,
                len(ordered),
                len(table_chart_sha),
                now,
            ))

        score_count = _refresh_attribute_scores(con)
        con.commit()
        con.execute("BEGIN IMMEDIATE")
        con.execute("CREATE TEMP TABLE bmscf_v2_table_stage AS SELECT * FROM bmscf_v2_table_catalog WHERE 0")
        con.executemany("INSERT INTO bmscf_v2_table_stage VALUES (?,?,?,?,?,?,?)", catalog_rows)
        con.execute("DELETE FROM bmscf_v2_table_catalog")
        con.execute("INSERT INTO bmscf_v2_table_catalog SELECT * FROM bmscf_v2_table_stage")

        con.execute("CREATE TEMP TABLE bmscf_v2_level_stage AS SELECT * FROM bmscf_v2_level_catalog WHERE 0")
        con.executemany("INSERT INTO bmscf_v2_level_stage VALUES (?,?,?,?,?)", level_rows)
        con.execute("DELETE FROM bmscf_v2_level_catalog")
        con.execute("INSERT INTO bmscf_v2_level_catalog SELECT * FROM bmscf_v2_level_stage")

        con.execute("CREATE TEMP TABLE bmscf_v2_membership_stage AS SELECT * FROM bmscf_v2_table_membership WHERE 0")
        con.executemany(
            "INSERT OR IGNORE INTO bmscf_v2_membership_stage VALUES (?,?,?,?,?)",
            sorted(membership_rows),
        )
        con.execute("DELETE FROM bmscf_v2_table_membership")
        con.execute("INSERT INTO bmscf_v2_table_membership SELECT * FROM bmscf_v2_membership_stage")

        valid_ids = {row[0] for row in catalog_rows}
        # 使用表が消えた／無効化されたスロットは、別表へ勝手に読み替えず無効化する。
        # 確定集合も消して、古い検索結果が名前付きフォルダーへ残らないようにする。
        active_slot_rows = con.execute(
            "SELECT slot_id, table_id FROM bmscf_v2_filter_state WHERE active=1 AND table_id<>''"
        ).fetchall()
        invalid_slots = [
            int(row[0]) for row in active_slot_rows if str(row[1] or "") not in valid_ids
        ]
        for slot_id in invalid_slots:
            con.execute(
                "UPDATE bmscf_v2_filter_state SET active=0, updated_at=? WHERE slot_id=?",
                (now, slot_id),
            )
            con.execute("DELETE FROM bmscf_v2_slot_selection WHERE slot_id=?", (slot_id,))
            if slot_id == 1:
                con.execute("DELETE FROM bmscf_v2_current_selection")
        con.commit()

    return {
        "table_count": len(catalog_rows),
        "level_count": len(level_rows),
        "membership_count": len(membership_rows),
        "missing_hash_count": missing_hash,
        "attribute_score_count": score_count,
    }


def _lamp_state(condition: SearchCondition) -> tuple[str, int | None]:
    item = _LAMP_BY_VALUE[condition.lamp_value]
    return str(item["mode"]), item["threshold"]


@serialized_songdata_access
def apply_search_condition(
    song_db: Path,
    condition: SearchCondition,
    *,
    slot_id: int = 1,
    density_threshold: float | None = None,
    selected_entries: Iterable[tuple[str, str]] = (),
) -> int:
    """指定スロットへ検索条件と基礎候補集合を反映する。

    難易度・属性・BPM・密度・乱打細分類は反映時に代表path集合へ確定する。
    ランプと最終プレイ日はfilter_stateへ保存し、beatoraja側で開くたび再判定する。
    """
    slot_id = int(slot_id)
    if slot_id <= 0:
        raise DynamicSelectorError("検索スロットが不正です")
    lamp_mode, threshold = _lamp_state(condition)
    entry_map: dict[str, str] = {}
    for raw_sha, raw_path in selected_entries:
        sha = str(raw_sha or "").strip().lower()
        path = str(raw_path or "")
        if sha and path:
            entry_map.setdefault(sha, path)
    entries = sorted(entry_map.items())
    with closing(_connect(song_db)) as con:
        valid = con.execute(
            "SELECT 1 FROM bmscf_v2_table_catalog WHERE table_id=?",
            (condition.table_id,),
        ).fetchone()
        if not valid:
            raise DynamicSelectorError("選択した難易度表は同期されていません")
        slot = con.execute(
            "SELECT 1 FROM bmscf_v2_filter_state WHERE slot_id=?", (slot_id,)
        ).fetchone()
        if not slot:
            raise DynamicSelectorError("検索スロットが見つかりません")
        con.execute("BEGIN IMMEDIATE")
        con.execute(
            """
            UPDATE bmscf_v2_filter_state SET
                active=1,
                table_id=?, level_min_order=?, level_max_order=?,
                attr_enabled=?, attr_code=?, include_secondary=?,
                bpm_min=?, bpm_max=?, lamp_mode=?, lamp_threshold=?,
                density_mode=?, density_percent=?, density_threshold=?,
                last_play_days_min=?, other_attr_max=?,
                randa_speed=?, randa_shape=?, randa_shape_min=?, updated_at=?
            WHERE slot_id=?
            """,
            (
                condition.table_id,
                condition.level_min_order,
                condition.level_max_order,
                1 if condition.attr_enabled else 0,
                condition.attr_code,
                1 if condition.include_secondary else 0,
                condition.bpm_min,
                condition.bpm_max,
                lamp_mode,
                threshold,
                condition.density_mode,
                condition.density_percent,
                density_threshold,
                condition.last_play_days_min,
                condition.other_attr_max,
                condition.randa_speed,
                condition.randa_shape,
                condition.randa_shape_min,
                int(time.time()),
                slot_id,
            ),
        )
        con.execute("DELETE FROM bmscf_v2_slot_selection WHERE slot_id=?", (slot_id,))
        if entries:
            con.executemany(
                "INSERT OR REPLACE INTO bmscf_v2_slot_selection(slot_id, sha256, path) VALUES (?, ?, ?)",
                [(slot_id, sha, path) for sha, path in entries],
            )
        # 旧単一スロット表はスロット1だけ互換用に同期しておく。
        if slot_id == 1:
            con.execute("DELETE FROM bmscf_v2_current_selection")
            if entries:
                con.executemany(
                    "INSERT OR REPLACE INTO bmscf_v2_current_selection(sha256, path) VALUES (?, ?)",
                    entries,
                )
        con.commit()
    return len(entries)


def _condition_from_state_row(row: sqlite3.Row | dict[str, Any]) -> SearchCondition | None:
    if not row or not int(row["active"] or 0) or not str(row["table_id"] or ""):
        return None
    lamp_value = "any"
    mode = str(row["lamp_mode"] or "any")
    threshold = row["lamp_threshold"]
    for item in LAMP_OPTIONS:
        if item["mode"] == mode and item["threshold"] == threshold:
            lamp_value = str(item["value"])
            break
    keys = set(row.keys()) if hasattr(row, "keys") else set(row)
    return SearchCondition(
        table_id=str(row["table_id"]),
        level_min_order=int(row["level_min_order"]),
        level_max_order=int(row["level_max_order"]),
        attr_enabled=bool(row["attr_enabled"]),
        attr_code=int(row["attr_code"] or 0),
        include_secondary=bool(row["include_secondary"]),
        bpm_min=float(row["bpm_min"]) if row["bpm_min"] is not None else None,
        bpm_max=float(row["bpm_max"]) if row["bpm_max"] is not None else None,
        lamp_value=lamp_value,
        density_mode=str(row["density_mode"] or "any"),
        density_percent=float(row["density_percent"]) if row["density_percent"] is not None else None,
        last_play_days_min=int(row["last_play_days_min"]) if row["last_play_days_min"] is not None else None,
        other_attr_max=float(row["other_attr_max"]) if row["other_attr_max"] is not None else None,
        randa_speed=str(row["randa_speed"] or "any") if "randa_speed" in keys else "any",
        randa_shape=str(row["randa_shape"] or "any") if "randa_shape" in keys else "any",
        randa_shape_min=float(row["randa_shape_min"]) if "randa_shape_min" in keys and row["randa_shape_min"] is not None else None,
    )


@serialized_songdata_access
def load_applied_condition(song_db: Path, slot_id: int = 1) -> SearchCondition | None:
    with closing(_connect(song_db)) as con:
        row = con.execute(
            "SELECT * FROM bmscf_v2_filter_state WHERE slot_id=?", (int(slot_id),)
        ).fetchone()
    return _condition_from_state_row(row) if row else None


def _normalize_slot_name(value: Any) -> str:
    name = str(value or "").strip()
    name = re.sub(r"[\r\n\t]+", " ", name)
    name = re.sub(r"\s{2,}", " ", name)
    if not name:
        raise DynamicSelectorError("フォルダー名を入力してください")
    if len(name) > 80:
        raise DynamicSelectorError("フォルダー名は80文字以内にしてください")
    reserved = {DYNAMIC_RANDOM_FOLDER_NAME, *NEXT_ROOT_FOLDER_NAMES.values(), "NEXT EASY", "NEXT HARD"}
    if name in reserved:
        raise DynamicSelectorError(f"『{name}』は専用フォルダー名のため使用できません")
    return name


def _next_slot_name(con: sqlite3.Connection) -> str:
    existing = {
        str(row["slot_name"] or "").casefold()
        for row in con.execute(
            """
            SELECT fs.* FROM bmscf_v2_filter_state fs
            WHERE NOT (
                fs.slot_id=1 AND fs.active=0 AND COALESCE(fs.table_id,'')=''
                AND COALESCE(fs.slot_name,'')=?
                AND NOT EXISTS(SELECT 1 FROM bmscf_v2_slot_selection ss WHERE ss.slot_id=fs.slot_id)
            )
            """,
            (DYNAMIC_FOLDER_LEAF_NAME,),
        )
    }
    index = 1
    while True:
        name = f"検索結果 {index}"
        if name.casefold() not in existing:
            return name
        index += 1


def _assert_unique_slot_name(con: sqlite3.Connection, name: str, *, exclude_slot_id: int | None = None) -> None:
    params: list[Any] = [name, DYNAMIC_FOLDER_LEAF_NAME]
    exclude_sql = ""
    if exclude_slot_id is not None:
        exclude_sql = " AND fs.slot_id<>?"
        params.append(int(exclude_slot_id))
    row = con.execute(
        """
        SELECT 1 FROM bmscf_v2_filter_state fs
        WHERE lower(fs.slot_name)=lower(?)
          AND NOT (
              fs.slot_id=1 AND fs.active=0 AND COALESCE(fs.table_id,'')=''
              AND COALESCE(fs.slot_name,'')=?
              AND NOT EXISTS(SELECT 1 FROM bmscf_v2_slot_selection ss WHERE ss.slot_id=fs.slot_id)
          )
        """ + exclude_sql + " LIMIT 1",
        params,
    ).fetchone()
    if row:
        raise DynamicSelectorError("同じ名前の検索フォルダーが既にあります")


def _is_placeholder_slot(row: sqlite3.Row | dict[str, Any], materialized_count: int = 0) -> bool:
    """旧単一スロット互換の空行は、利用者の「保存した検索」として表示しない。"""
    try:
        slot_id = int(row["slot_id"] or 0)
        active = bool(row["active"])
        table_id = str(row["table_id"] or "")
        name = str(row["slot_name"] or "")
    except Exception:
        return False
    return (
        slot_id == 1
        and not active
        and not table_id
        and int(materialized_count or 0) == 0
        and name in {"", DYNAMIC_FOLDER_LEAF_NAME}
    )


@serialized_songdata_access
def list_search_slots(song_db: Path) -> list[dict[str, Any]]:
    with closing(_connect(song_db)) as con:
        rows = con.execute(
            "SELECT * FROM bmscf_v2_filter_state ORDER BY sort_order, slot_id"
        ).fetchall()
        counts = {
            int(row[0]): int(row[1])
            for row in con.execute(
                "SELECT slot_id, COUNT(*) FROM bmscf_v2_slot_selection GROUP BY slot_id"
            )
        }
    result: list[dict[str, Any]] = []
    for row in rows:
        slot_id = int(row["slot_id"])
        materialized_count = counts.get(slot_id, 0)
        if _is_placeholder_slot(row, materialized_count):
            continue
        condition = _condition_from_state_row(row)
        result.append({
            "slot_id": slot_id,
            "name": str(row["slot_name"] or f"検索結果 {row['slot_id']}"),
            "sort_order": int(row["sort_order"] or 0),
            "random_course_enabled": bool(row["random_course_enabled"]),
            "active": bool(row["active"]),
            "materialized_count": materialized_count,
            "condition": condition.to_payload() if condition else None,
        })
    return result


@serialized_songdata_access
def create_search_slot(
    song_db: Path, *, name: str | None = None, clone_slot_id: int | None = None,
    random_course_enabled: bool = True,
) -> dict[str, Any]:
    with closing(_connect(song_db)) as con:
        con.execute("BEGIN IMMEDIATE")
        max_order = int(con.execute("SELECT COALESCE(MAX(sort_order),-1) FROM bmscf_v2_filter_state").fetchone()[0])
        slot_name = _normalize_slot_name(name) if name is not None else _next_slot_name(con)
        _assert_unique_slot_name(con, slot_name)
        new_id = int(con.execute("SELECT COALESCE(MAX(slot_id),0)+1 FROM bmscf_v2_filter_state").fetchone()[0])
        clone = None
        if clone_slot_id is not None:
            clone = con.execute("SELECT * FROM bmscf_v2_filter_state WHERE slot_id=?", (int(clone_slot_id),)).fetchone()
            if not clone:
                raise DynamicSelectorError("複製元の検索スロットが見つかりません")
        if clone:
            columns = [
                "active", "table_id", "level_min_order", "level_max_order", "attr_enabled", "attr_code",
                "include_secondary", "bpm_min", "bpm_max", "lamp_mode", "lamp_threshold", "density_mode",
                "density_percent", "density_threshold", "last_play_days_min", "other_attr_max", "updated_at",
                "random_course_enabled", "randa_speed", "randa_shape", "randa_shape_min",
            ]
            values = [clone[col] for col in columns]
            con.execute(
                f"INSERT INTO bmscf_v2_filter_state(slot_id,slot_name,sort_order,{','.join(columns)}) "
                f"VALUES (?,?,?,{','.join('?' for _ in columns)})",
                [new_id, slot_name, max_order + 1, *values],
            )
            con.execute(
                "INSERT INTO bmscf_v2_slot_selection(slot_id,sha256,path) "
                "SELECT ?,sha256,path FROM bmscf_v2_slot_selection WHERE slot_id=?",
                (new_id, int(clone_slot_id)),
            )
        else:
            con.execute(
                """
                INSERT INTO bmscf_v2_filter_state(
                    slot_id,slot_name,sort_order,random_course_enabled,active,table_id,
                    level_min_order,level_max_order,attr_enabled,attr_code,include_secondary,
                    lamp_mode,density_mode,randa_speed,randa_shape,updated_at
                ) VALUES (?,?,?,?,0,'',0,0,0,0,1,'any','any','any','any',?)
                """,
                (new_id, slot_name, max_order + 1, 1 if random_course_enabled else 0, int(time.time())),
            )
        con.commit()
    return next(slot for slot in list_search_slots(song_db) if slot["slot_id"] == new_id)


@serialized_songdata_access
def update_search_slot(
    song_db: Path,
    slot_id: int,
    *,
    name: str | None = None,
    random_course_enabled: bool | None = None,
) -> dict[str, Any]:
    slot_id = int(slot_id)
    with closing(_connect(song_db)) as con:
        row = con.execute("SELECT * FROM bmscf_v2_filter_state WHERE slot_id=?", (slot_id,)).fetchone()
        if not row:
            raise DynamicSelectorError("検索スロットが見つかりません")
        updates: list[str] = []
        params: list[Any] = []
        if name is not None:
            normalized = _normalize_slot_name(name)
            _assert_unique_slot_name(con, normalized, exclude_slot_id=slot_id)
            updates.append("slot_name=?")
            params.append(normalized)
        if random_course_enabled is not None:
            updates.append("random_course_enabled=?")
            params.append(1 if random_course_enabled else 0)
        if updates:
            params.append(slot_id)
            con.execute(f"UPDATE bmscf_v2_filter_state SET {', '.join(updates)} WHERE slot_id=?", params)
            con.commit()
    return next(slot for slot in list_search_slots(song_db) if slot["slot_id"] == slot_id)


@serialized_songdata_access
def delete_search_slot(song_db: Path, slot_id: int) -> None:
    slot_id = int(slot_id)
    with closing(_connect(song_db)) as con:
        row = con.execute("SELECT * FROM bmscf_v2_filter_state WHERE slot_id=?", (slot_id,)).fetchone()
        if not row:
            raise DynamicSelectorError("検索スロットが見つかりません")
        con.execute("BEGIN IMMEDIATE")
        con.execute("DELETE FROM bmscf_v2_slot_selection WHERE slot_id=?", (slot_id,))
        if slot_id == 1:
            con.execute("DELETE FROM bmscf_v2_current_selection")
        total = int(con.execute("SELECT COUNT(*) FROM bmscf_v2_filter_state").fetchone()[0])
        if total <= 1:
            # DB互換用の空スロット1だけ残す。UIでは保存済み検索として表示しない。
            con.execute("DELETE FROM bmscf_v2_filter_state WHERE slot_id=?", (slot_id,))
            con.execute(
                """
                INSERT OR REPLACE INTO bmscf_v2_filter_state(
                    slot_id,active,table_id,level_min_order,level_max_order,attr_enabled,attr_code,
                    include_secondary,lamp_mode,updated_at,slot_name,sort_order,random_course_enabled,
                    density_mode,randa_speed,randa_shape
                ) VALUES (1,0,'',0,0,0,0,1,'any',0,?,0,1,'any','any','any')
                """,
                (DYNAMIC_FOLDER_LEAF_NAME,),
            )
        else:
            con.execute("DELETE FROM bmscf_v2_filter_state WHERE slot_id=?", (slot_id,))
            rows = con.execute(
                "SELECT slot_id FROM bmscf_v2_filter_state ORDER BY sort_order, slot_id"
            ).fetchall()
            for order, item in enumerate(rows):
                con.execute(
                    "UPDATE bmscf_v2_filter_state SET sort_order=? WHERE slot_id=?",
                    (order, int(item[0])),
                )
        con.commit()


@serialized_songdata_access
def move_search_slot(song_db: Path, slot_id: int, direction: int) -> list[dict[str, Any]]:
    slot_id = int(slot_id)
    direction = -1 if int(direction) < 0 else 1
    with closing(_connect(song_db)) as con:
        ids = [int(row[0]) for row in con.execute("SELECT slot_id FROM bmscf_v2_filter_state ORDER BY sort_order,slot_id")]
        if slot_id not in ids:
            raise DynamicSelectorError("検索スロットが見つかりません")
        index = ids.index(slot_id)
        target = index + direction
        if 0 <= target < len(ids):
            ids[index], ids[target] = ids[target], ids[index]
            con.execute("BEGIN IMMEDIATE")
            for order, sid in enumerate(ids):
                con.execute("UPDATE bmscf_v2_filter_state SET sort_order=? WHERE slot_id=?", (order, sid))
            con.commit()
    return list_search_slots(song_db)



@serialized_songdata_access
def reorder_search_slots(song_db: Path, slot_ids: Iterable[int]) -> list[dict[str, Any]]:
    """保存済み検索を、UIから渡された一覧順へまとめて並べ替える。"""
    requested = [int(value) for value in slot_ids]
    if len(requested) != len(set(requested)):
        raise DynamicSelectorError("検索フォルダーの並び順に重複があります")
    with closing(_connect(song_db)) as con:
        rows = con.execute(
            "SELECT * FROM bmscf_v2_filter_state ORDER BY sort_order,slot_id"
        ).fetchall()
        counts = {
            int(row[0]): int(row[1])
            for row in con.execute(
                "SELECT slot_id,COUNT(*) FROM bmscf_v2_slot_selection GROUP BY slot_id"
            )
        }
        visible_ids = [
            int(row["slot_id"]) for row in rows
            if not _is_placeholder_slot(row, counts.get(int(row["slot_id"]), 0))
        ]
        if set(requested) != set(visible_ids) or len(requested) != len(visible_ids):
            raise DynamicSelectorError("検索フォルダー一覧が更新されています。画面を再読み込みしてください")
        hidden_ids = [int(row["slot_id"]) for row in rows if int(row["slot_id"]) not in set(visible_ids)]
        con.execute("BEGIN IMMEDIATE")
        for order, sid in enumerate([*requested, *hidden_ids]):
            con.execute("UPDATE bmscf_v2_filter_state SET sort_order=? WHERE slot_id=?", (order, sid))
        con.commit()
    return list_search_slots(song_db)


NEXT_KINDS: dict[str, dict[str, Any]] = {
    # EASYはEASYそのものに加え、FAILED等からNORMAL CLEARへ飛んだ更新も「EASY帯突破」とみなす。
    # HARDはHARD以上へ初めて到達した更新を扱う（EX HARD等への飛び級も含む）。
    "easy": {"label": "NEXT EASY", "source_clear": 4, "source_max_clear": 5, "candidate_max_clear": 1},
    "hard": {"label": "NEXT HARD", "source_clear": 6, "source_max_clear": 99, "candidate_max_clear": 5},
}


def _next_kind(value: Any) -> str:
    kind = str(value or "").strip().lower()
    if kind not in NEXT_KINDS:
        raise DynamicSelectorError("NEXT種別が不正です")
    return kind


def _display_level(table_tag: str, table_name: str, level_text: str) -> str:
    text = str(level_text or "").strip()
    tag = str(table_tag or "").strip()
    if tag and re.fullmatch(r"-?\d+(?:\.\d+)?[+?-]?", text) and not text.startswith(tag):
        return f"{tag}{text}"
    return text or str(table_name or "").strip() or "レベル不明"


def _analysis_trend_label(row: sqlite3.Row | dict[str, Any]) -> str:
    try:
        attr = int(row["attr"] or 0)
    except Exception:
        attr = 0
    if attr == ATTR_CODES["16分乱打"]:
        try:
            bpm = float(row["grid_bpm"] or 0.0)
        except Exception:
            bpm = 0.0
        base = "高速乱打" if bpm >= 195.0 else "中速乱打"
        shapes = [
            ("3-3", float(row["randa_33_rate"] or 0.0)),
            ("4-2系", float(row["randa_42_rate"] or 0.0)),
            ("5-1系", float(row["randa_51_rate"] or 0.0)),
        ]
        shape, strength = max(shapes, key=lambda item: item[1])
        # 細分類が十分目立つ場合だけフォルダー名にも出す。
        return f"{base}{shape}" if strength >= 0.12 else base
    if attr == ATTR_CODES["指ガチ微縦連"]:
        return "指ガチ"
    return ATTR_LABELS.get(attr, "判定保留")


def _next_folder_name(level_label: str, attr_label: str, title: str, subtitle: str = "") -> str:
    song = str(title or "無題").strip()
    sub = str(subtitle or "").strip()
    if sub:
        song = f"{song} [{sub}]"
    raw = f"{level_label}・{attr_label}・{song}"
    raw = re.sub(r"[\r\n\t]+", " ", raw)
    raw = re.sub(r"\s{2,}", " ", raw).strip()
    return raw[:78] if len(raw) > 78 else raw


def _next_config_from_row(row: sqlite3.Row | None) -> dict[str, Any]:
    if not row:
        return {
            "recent_days": 14, "max_sources": 24, "candidates_per_source": 8,
            "algorithm": "v2", "selection_policy": "fill",
        }
    keys = set(row.keys())
    policy = str(row["selection_policy"] or "fill") if "selection_policy" in keys else "fill"
    if policy not in {"fill", "quality"}:
        policy = "fill"
    return {
        "recent_days": int(row["recent_days"] or 14),
        "max_sources": int(row["max_sources"] or 24),
        "candidates_per_source": int(row["candidates_per_source"] or 8),
        "algorithm": str(row["algorithm"] or "v2") if "algorithm" in keys else "v2",
        "selection_policy": policy,
    }


def _read_next_config(con: sqlite3.Connection) -> dict[str, Any]:
    return _next_config_from_row(con.execute(
        "SELECT recent_days,max_sources,candidates_per_source,algorithm,selection_policy "
        "FROM bmscf_v2_next_config WHERE config_id=1"
    ).fetchone())


def _validate_next_config(
    recent_days: Any, max_sources: Any, candidates_per_source: Any, selection_policy: Any = "fill"
) -> dict[str, Any]:
    try:
        days = int(recent_days)
        sources = int(max_sources)
        candidates = int(candidates_per_source)
    except (TypeError, ValueError) as exc:
        raise DynamicSelectorError("NEXT設定の数値が不正です") from exc
    if days < 1 or days > 365:
        raise DynamicSelectorError("NEXTの対象期間は1～365日で指定してください")
    if sources < 1 or sources > 50:
        raise DynamicSelectorError("NEXTの起点数は1～50件で指定してください")
    if candidates < 1 or candidates > 30:
        raise DynamicSelectorError("NEXTの推薦上限は1～30件で指定してください")
    policy = str(selection_policy or "fill").strip().lower()
    if policy not in {"fill", "quality"}:
        raise DynamicSelectorError("NEXTの推薦モードが不正です")
    return {
        "recent_days": days, "max_sources": sources, "candidates_per_source": candidates,
        "selection_policy": policy,
    }


def _percentile_value(values: list[float], q: float) -> float:
    if not values:
        return 0.0
    ordered = sorted(float(x) for x in values)
    if len(ordered) == 1:
        return ordered[0]
    pos = max(0.0, min(1.0, float(q))) * (len(ordered) - 1)
    lo = int(math.floor(pos))
    hi = int(math.ceil(pos))
    if lo == hi:
        return ordered[lo]
    frac = pos - lo
    return ordered[lo] * (1.0 - frac) + ordered[hi] * frac


def _clip(value: float, low: float = 0.0, high: float = 1.0) -> float:
    return max(float(low), min(float(high), float(value)))


def _gaussian(value: float, mean: float, sigma: float) -> float:
    sigma = max(1e-6, float(sigma))
    return math.exp(-((float(value) - float(mean)) ** 2) / (2.0 * sigma * sigma))


def _next_family(row: dict[str, Any]) -> str:
    attr = int(row.get("attr") or 0)
    if attr == ATTR_CODES["腕ガチ"]:
        return "arm"
    if attr == ATTR_CODES["指ガチ微縦連"]:
        return "finger"
    if attr == ATTR_CODES["16分乱打"]:
        return "randa_high" if float(row.get("grid_bpm") or 0.0) >= 195.0 else "randa_mid"
    if attr == ATTR_CODES["ディレイ"]:
        return "delay"
    return "other"


def _next_stat_family(row: dict[str, Any]) -> str:
    family = _next_family(row)
    return "randa" if family.startswith("randa_") else family


def _next_trend_group(row: dict[str, Any]) -> str:
    family = _next_family(row)
    return {
        "arm": "腕ガチ",
        "finger": "指ガチ",
        "randa_mid": "中速乱打",
        "randa_high": "高速乱打",
        "delay": "ディレイ",
    }.get(family, "その他")


def _dominant_randa_shape(row: dict[str, Any]) -> tuple[str, float]:
    values = [
        ("33", float(row.get("randa_33_rate") or 0.0)),
        ("42", float(row.get("randa_42_rate") or 0.0)),
        ("51", float(row.get("randa_51_rate") or 0.0)),
    ]
    return max(values, key=lambda item: item[1])


def _next_axis_map(con: sqlite3.Connection) -> dict[tuple[str, int], dict[str, Any]]:
    """既存の難易度換算レジストリを、同期済み難易度表のlevel_orderへ展開する。"""
    try:
        registry = load_difficulty_scale_registry()
    except Exception:
        return {}
    levels_by_table: dict[str, list[sqlite3.Row]] = {}
    for row in con.execute(
        "SELECT table_id,level_order,level_text FROM bmscf_v2_level_catalog ORDER BY table_id,level_order"
    ):
        levels_by_table.setdefault(str(row["table_id"]), []).append(row)
    result: dict[tuple[str, int], dict[str, Any]] = {}
    for row in con.execute(
        "SELECT table_id,table_name,table_tag,source_url FROM bmscf_v2_table_catalog"
    ):
        table_id = str(row["table_id"])
        levels = levels_by_table.get(table_id, [])
        table = TableInfo(
            table_id=table_id,
            url=str(row["source_url"] or ""),
            name=str(row["table_name"] or ""),
            tag=str(row["table_tag"] or ""),
            levels={str(level["level_text"]): None for level in levels},
        )
        entry = match_difficulty_scale(table, registry)
        if entry is None:
            continue
        for level in levels:
            mapping = resolve_difficulty_level(entry, str(level["level_text"]), registry)
            if not mapping:
                continue
            lo = float(mapping.get("axis_min") or 0.0)
            hi = float(mapping.get("axis_max") or lo)
            result[(table_id, int(level["level_order"]))] = {
                "axis_min": lo,
                "axis_max": hi,
                "axis_center": (lo + hi) / 2.0,
                "confidence": str(mapping.get("confidence") or "unknown"),
                "registry_table_id": str(entry.get("id") or ""),
            }
    return result


_NEXT_FEATURES = (
    "grid_bpm", "avg_density", "avg_chord", "chord_ge3", "micro_rate", "subgrid_rate",
    "d10", "randa_33_rate", "randa_42_rate", "randa_51_rate",
)


def _build_next_feature_stats(con: sqlite3.Connection, *, persist: bool = True) -> dict[str, dict[str, tuple[float, float, int]]]:
    rows = [dict(row) for row in con.execute(
        "SELECT attr,grid_bpm,avg_density,avg_chord,chord_ge3,micro_rate,subgrid_rate,d10,"
        "randa_33_rate,randa_42_rate,randa_51_rate FROM bmscf_chart_analysis "
        "WHERE COALESCE(error,'')='' AND COALESCE(attr,0)<>0"
    )]
    buckets: dict[str, dict[str, list[float]]] = {"all": {key: [] for key in _NEXT_FEATURES}}
    for row in rows:
        family = _next_stat_family(row)
        buckets.setdefault(family, {key: [] for key in _NEXT_FEATURES})
        for key in _NEXT_FEATURES:
            value = row.get(key)
            if value is None:
                continue
            try:
                number = float(value)
            except (TypeError, ValueError):
                continue
            if not math.isfinite(number):
                continue
            buckets["all"][key].append(number)
            buckets[family][key].append(number)
    stats: dict[str, dict[str, tuple[float, float, int]]] = {}
    for family, feature_map in buckets.items():
        stats[family] = {}
        for key, values in feature_map.items():
            if not values:
                stats[family][key] = (0.0, 1.0, 0)
                continue
            med = float(statistics.median(values))
            q1 = _percentile_value(values, 0.25)
            q3 = _percentile_value(values, 0.75)
            iqr = max(1e-6, q3 - q1)
            stats[family][key] = (med, iqr, len(values))
    # 少数ファミリーは全体統計へフォールバック。
    global_stats = stats.get("all", {})
    for family, feature_map in list(stats.items()):
        if family == "all":
            continue
        for key in _NEXT_FEATURES:
            med, iqr, count = feature_map.get(key, (0.0, 1.0, 0))
            if count < 30:
                feature_map[key] = global_stats.get(key, (med, iqr, count))
    if persist:
        now = int(time.time())
        con.execute("DELETE FROM bmscf_v2_next_feature_stats")
        stat_rows: list[tuple[Any, ...]] = []
        for family, feature_map in stats.items():
            for key, (med, iqr, count) in feature_map.items():
                stat_rows.append((family, key, float(med), float(iqr), int(count), now))
        if stat_rows:
            con.executemany(
                "INSERT INTO bmscf_v2_next_feature_stats(family,feature,median,iqr,sample_count,updated_at) VALUES (?,?,?,?,?,?)",
                stat_rows,
            )
    return stats


def _stat_value(
    stats: dict[str, dict[str, tuple[float, float, int]]],
    family: str,
    key: str,
) -> tuple[float, float]:
    med, iqr, _count = stats.get(family, {}).get(key, stats.get("all", {}).get(key, (0.0, 1.0, 0)))
    return float(med), max(1e-6, float(iqr))


def _z_value(
    row: dict[str, Any],
    key: str,
    stats: dict[str, dict[str, tuple[float, float, int]]],
    family: str | None = None,
) -> float:
    fam = family or _next_stat_family(row)
    med, iqr = _stat_value(stats, fam, key)
    try:
        raw = float(row.get(key) or 0.0)
    except Exception:
        raw = 0.0
    return max(-2.5, min(2.5, (raw - med) / iqr))


def _difficulty_proxy(
    row: dict[str, Any],
    stats: dict[str, dict[str, tuple[float, float, int]]],
) -> float:
    family = _next_family(row)
    stat_family = _next_stat_family(row)
    z = lambda key: _z_value(row, key, stats, stat_family)
    if family.startswith("randa_"):
        return 0.50 * z("d10") + 0.30 * z("grid_bpm") + 0.20 * z("avg_density")
    if family == "arm":
        return 0.50 * z("avg_density") + 0.30 * z("chord_ge3") + 0.20 * z("d10")
    if family == "finger":
        return 0.40 * z("micro_rate") + 0.40 * z("avg_density") + 0.20 * z("grid_bpm")
    if family == "delay":
        return 0.40 * z("subgrid_rate") + 0.30 * z("grid_bpm") + 0.30 * z("avg_density")
    return 0.60 * z("avg_density") + 0.40 * z("d10")


def _load_next_universe(
    con: sqlite3.Connection,
    enabled_table_ids: Iterable[str],
    axis_map: dict[tuple[str, int], dict[str, Any]],
    stats: dict[str, dict[str, tuple[float, float, int]]],
) -> list[dict[str, Any]]:
    ids = [str(x) for x in enabled_table_ids if str(x)]
    if not ids:
        return []
    placeholders = ",".join("?" for _ in ids)
    rows = [dict(row) for row in con.execute(
        "WITH score_agg AS ("
        "SELECT lower(sha256) AS sha256,MAX(COALESCE(clear,0)) AS clear,"
        "MIN(CASE WHEN minbp IS NOT NULL AND minbp<2000000000 THEN minbp END) AS minbp,"
        "SUM(COALESCE(playcount,0)) AS playcount,MAX(COALESCE(date,0)) AS last_play,MAX((COALESCE(epg,0)+COALESCE(lpg,0))*2 + COALESCE(egr,0)+COALESCE(lgr,0)) AS score "
        "FROM scoredb.score GROUP BY lower(sha256)) "
        "SELECT lower(song.sha256) AS sha256,MIN(song.path) AS path,MAX(song.title) AS title,"
        "MAX(song.subtitle) AS subtitle,MAX(song.folder) AS song_folder,MAX(COALESCE(song.notes,0)) AS notes,"
        "tm.table_id,tm.level_order,tm.level_text,tc.table_name,tc.table_tag,"
        "ca.attr,ca.attr2,ca.grid_bpm,ca.avg_density,ca.avg_chord,ca.chord_ge3,ca.micro_rate,ca.subgrid_rate,ca.d10,"
        "ca.randa_33_rate,ca.randa_42_rate,ca.randa_51_rate,ca.ude_score,ca.yubi_score,ca.randa_score,ca.delay_score,"
        "COALESCE(sc.clear,0) AS clear,sc.minbp,COALESCE(sc.playcount,0) AS playcount,COALESCE(sc.last_play,0) AS last_play,COALESCE(sc.score,0) AS score "
        "FROM song JOIN bmscf_v2_table_membership AS tm ON tm.sha256=lower(song.sha256) "
        "JOIN bmscf_v2_table_catalog AS tc ON tc.table_id=tm.table_id "
        "LEFT JOIN bmscf_chart_analysis AS ca ON ca.sha256=lower(song.sha256) "
        "LEFT JOIN score_agg AS sc ON sc.sha256=lower(song.sha256) "
        f"WHERE tm.table_id IN ({placeholders}) AND COALESCE(song.path,'')<>'' "
        "AND COALESCE(ca.error,'')='' AND COALESCE(ca.attr,0)<>0 "
        "GROUP BY lower(song.sha256),tm.table_id,tm.level_order,tm.level_text,tc.table_name,tc.table_tag,"
        "ca.attr,ca.attr2,ca.grid_bpm,ca.avg_density,ca.avg_chord,ca.chord_ge3,ca.micro_rate,ca.subgrid_rate,ca.d10,"
        "ca.randa_33_rate,ca.randa_42_rate,ca.randa_51_rate,ca.ude_score,ca.yubi_score,ca.randa_score,ca.delay_score,"
        "sc.clear,sc.minbp,sc.playcount,sc.last_play,sc.score",
        ids,
    ).fetchall()]
    grouped: dict[tuple[str, int, str], list[dict[str, Any]]] = {}
    for row in rows:
        row["family"] = _next_family(row)
        row["stat_family"] = _next_stat_family(row)
        row["difficulty_proxy"] = _difficulty_proxy(row, stats)
        grouped.setdefault((str(row["table_id"]), int(row["level_order"]), str(row["stat_family"])), []).append(row)
    for group_rows in grouped.values():
        ordered = sorted(group_rows, key=lambda x: (float(x["difficulty_proxy"]), str(x["sha256"])))
        denom = max(1, len(ordered) - 1)
        for index, row in enumerate(ordered):
            percentile = index / denom if len(ordered) > 1 else 0.5
            row["difficulty_percentile"] = percentile
            axis = axis_map.get((str(row["table_id"]), int(row["level_order"])))
            if axis:
                row["difficulty_mapped"] = True
                row["difficulty_base"] = float(axis["axis_center"])
                # 同一レベル内の易～難を±0.35へ展開する。
                row["difficulty_value"] = float(axis["axis_center"]) + (percentile - 0.5) * 0.70
            else:
                row["difficulty_mapped"] = False
                row["difficulty_base"] = float(row["level_order"])
                row["difficulty_value"] = float(row["level_order"]) + (percentile - 0.5) * 0.70
    return rows


def _discover_next_sources_with_connection(
    con: sqlite3.Connection,
    enabled_table_ids: Iterable[str],
    recent_days: int,
    *,
    axis_map: dict[tuple[str, int], dict[str, Any]] | None = None,
    stats: dict[str, dict[str, tuple[float, float, int]]] | None = None,
) -> list[dict[str, Any]]:
    ordered_ids = [str(x) for x in enabled_table_ids if str(x)]
    if not ordered_ids:
        return []
    priority = {table_id: index for index, table_id in enumerate(ordered_ids)}
    placeholders = ",".join("?" for _ in ordered_ids)
    cutoff = int(time.time()) - int(recent_days) * 86400
    axis_map = axis_map if axis_map is not None else _next_axis_map(con)
    stats = stats if stats is not None else _build_next_feature_stats(con, persist=False)
    result: list[dict[str, Any]] = []
    for kind, spec in NEXT_KINDS.items():
        target_clear = int(spec["source_clear"])
        max_source_clear = int(spec.get("source_max_clear", target_clear))
        sql = (
            "WITH ranked_update AS ("
            "SELECT lower(sha256) AS sha256,COALESCE(date,0) AS source_date,COALESCE(oldclear,0) AS oldclear,"
            "CASE WHEN minbp IS NULL OR minbp>=2000000000 THEN NULL ELSE minbp END AS update_minbp,"
            "COALESCE(score,0) AS update_score,"
            "ROW_NUMBER() OVER (PARTITION BY lower(sha256) ORDER BY COALESCE(date,0) DESC,rowid DESC) AS rn "
            "FROM scorelogdb.scorelog WHERE clear>=? AND clear<=? AND oldclear<? AND COALESCE(date,0)>=?), "
            "recent_update AS (SELECT * FROM ranked_update WHERE rn=1), "
            "score_agg AS ("
            "SELECT lower(sha256) AS sha256,MAX(COALESCE(clear,0)) AS clear,"
            "MIN(CASE WHEN minbp IS NOT NULL AND minbp<2000000000 THEN minbp END) AS minbp,"
            "SUM(COALESCE(playcount,0)) AS playcount,MAX((COALESCE(epg,0)+COALESCE(lpg,0))*2 + COALESCE(egr,0)+COALESCE(lgr,0)) AS score "
            "FROM scoredb.score GROUP BY lower(sha256)) "
            "SELECT ru.sha256,ru.source_date,ru.oldclear,ru.update_minbp,ru.update_score,MIN(song.path) AS source_path,"
            "MAX(song.title) AS title,MAX(song.subtitle) AS subtitle,MAX(COALESCE(song.notes,0)) AS notes,"
            "tm.table_id,tm.level_order,tm.level_text,tc.table_name,tc.table_tag,"
            "ca.attr,ca.attr2,ca.grid_bpm,ca.avg_density,ca.avg_chord,ca.chord_ge3,ca.micro_rate,ca.subgrid_rate,ca.d10,"
            "ca.randa_33_rate,ca.randa_42_rate,ca.randa_51_rate,ca.ude_score,ca.yubi_score,ca.randa_score,ca.delay_score,"
            "COALESCE(sc.playcount,0) AS playcount,sc.minbp,COALESCE(sc.score,0) AS current_score "
            "FROM recent_update AS ru JOIN score_agg AS sc ON sc.sha256=ru.sha256 AND sc.clear>=? "
            "JOIN song ON lower(song.sha256)=ru.sha256 "
            "JOIN bmscf_v2_table_membership AS tm ON tm.sha256=ru.sha256 "
            "JOIN bmscf_v2_table_catalog AS tc ON tc.table_id=tm.table_id "
            "LEFT JOIN bmscf_chart_analysis AS ca ON ca.sha256=ru.sha256 "
            f"WHERE tm.table_id IN ({placeholders}) AND COALESCE(ca.error,'')='' AND COALESCE(ca.attr,0)<>0 "
            "GROUP BY ru.sha256,ru.source_date,ru.oldclear,ru.update_minbp,ru.update_score,tm.table_id,tm.level_order,tm.level_text,"
            "tc.table_name,tc.table_tag,ca.attr,ca.attr2,ca.grid_bpm,ca.avg_density,ca.avg_chord,ca.chord_ge3,"
            "ca.micro_rate,ca.subgrid_rate,ca.d10,ca.randa_33_rate,ca.randa_42_rate,ca.randa_51_rate,"
            "ca.ude_score,ca.yubi_score,ca.randa_score,ca.delay_score,sc.playcount,sc.minbp,sc.score"
        )
        rows = [dict(row) for row in con.execute(
            sql, [target_clear, max_source_clear, target_clear, cutoff, target_clear, *ordered_ids]
        ).fetchall()]
        by_sha: dict[str, dict[str, Any]] = {}
        for row in rows:
            sha = str(row.get("sha256") or "")
            if not sha:
                continue
            row["family"] = _next_family(row)
            row["stat_family"] = _next_stat_family(row)
            row["difficulty_proxy"] = _difficulty_proxy(row, stats)
            axis = axis_map.get((str(row.get("table_id") or ""), int(row.get("level_order") or 0)))
            if axis:
                row["difficulty_mapped"] = True
                row["difficulty_base"] = float(axis["axis_center"])
            else:
                row["difficulty_mapped"] = False
                row["difficulty_base"] = float(row.get("level_order") or 0)
            # 起点自体の層内百分位はuniverse側で後から上書きする。
            row["difficulty_value"] = float(row["difficulty_base"])
            old = by_sha.get(sha)
            mapped_rank = 0 if row["difficulty_mapped"] else 1
            key = (mapped_rank, priority.get(str(row.get("table_id") or ""), 10**6), int(row.get("level_order") or 0))
            if old is None or key < old["_membership_key"]:
                level_label = _display_level(
                    str(row.get("table_tag") or ""), str(row.get("table_name") or ""), str(row.get("level_text") or "")
                )
                trend_label = _analysis_trend_label(row)
                row["kind"] = kind
                row["level_label"] = level_label
                row["attr_label"] = trend_label
                row["trend_group"] = _next_trend_group(row)
                row["folder_name"] = _next_folder_name(
                    level_label, trend_label, str(row.get("title") or ""), str(row.get("subtitle") or "")
                )
                row["_membership_key"] = key
                by_sha[sha] = row
        result.extend(by_sha.values())
    result.sort(key=lambda row: (0 if row["kind"] == "easy" else 1, -int(row.get("source_date") or 0), str(row.get("title") or "").casefold()))
    for row in result:
        row.pop("_membership_key", None)
    return result


def _source_mastery(source: dict[str, Any], kind: str) -> float:
    notes = max(0, int(source.get("notes") or 0))
    minbp = source.get("update_minbp")
    if minbp is None:
        minbp = source.get("minbp")
    base_bp = 0.06 if kind == "easy" else 0.025
    if notes > 0 and minbp is not None:
        try:
            bp_rate = max(0.0, float(minbp) / notes)
            bp_quality = 1.0 - _clip(bp_rate / base_bp, 0.0, 2.0) / 2.0
        except Exception:
            bp_rate = None
            bp_quality = 0.5
    else:
        bp_rate = None
        bp_quality = 0.5
    try:
        score_rate = float(source.get("update_score") or 0.0) / (2.0 * notes) if notes > 0 else 0.0
    except Exception:
        score_rate = 0.0
    score_quality = _clip((score_rate - 0.70) / 0.20)
    attempts = max(0, int(source.get("playcount") or 0))
    firstish = 1.0 if 0 < attempts <= 2 else 0.0
    struggle = _clip(attempts / 8.0)
    jump = _clip((int(NEXT_KINDS[kind]["source_clear"]) - int(source.get("oldclear") or 0) - 1) / 3.0)
    mastery = _clip(0.15 + 0.35 * bp_quality + 0.15 * score_quality + 0.15 * firstish + 0.10 * jump - 0.20 * struggle)
    source["bp_rate"] = bp_rate
    source["score_rate"] = score_rate
    source["mastery"] = mastery
    return mastery


def _compute_frontier(universe: list[dict[str, Any]], kind: str) -> float | None:
    target = int(NEXT_KINDS[kind]["source_clear"])
    by_sha: dict[str, list[dict[str, Any]]] = {}
    for row in universe:
        if not row.get("difficulty_mapped"):
            continue
        by_sha.setdefault(str(row.get("sha256") or ""), []).append(row)
    bins: dict[int, list[bool]] = {}
    for sha, rows in by_sha.items():
        if not sha:
            continue
        playcount = max(int(row.get("playcount") or 0) for row in rows)
        if playcount <= 0:
            continue
        clear = max(int(row.get("clear") or 0) for row in rows)
        difficulty = statistics.median(float(row.get("difficulty_value") or 0.0) for row in rows)
        bins.setdefault(int(round(difficulty)), []).append(clear >= target)
    valid = [float(level) for level, values in bins.items() if len(values) >= 5 and sum(values) / len(values) >= 0.5]
    return max(valid) if valid else None


def _feature_weights(family: str) -> dict[str, float]:
    if family == "arm":
        return {"grid_bpm": .20, "avg_chord": .25, "chord_ge3": .20, "micro_rate": .10, "subgrid_rate": .10, "d10": .15}
    if family == "finger":
        return {"grid_bpm": .20, "avg_chord": .15, "chord_ge3": .10, "micro_rate": .30, "subgrid_rate": .10, "d10": .15}
    if family == "delay":
        return {"grid_bpm": .25, "avg_chord": .15, "chord_ge3": .05, "micro_rate": .05, "subgrid_rate": .35, "d10": .15}
    return {"grid_bpm": .25, "avg_chord": .10, "chord_ge3": .10, "micro_rate": .05, "subgrid_rate": .10, "d10": .15}


def _feature_similarity(
    source: dict[str, Any],
    candidate: dict[str, Any],
    stats: dict[str, dict[str, tuple[float, float, int]]],
    *,
    common_only: bool = False,
    skip_feature: str | None = None,
) -> float:
    family = _next_stat_family(source)
    if common_only:
        weights = {"grid_bpm": .40, "d10": .35, "avg_chord": .25}
    else:
        weights = _feature_weights(_next_family(source))
    distance = 0.0
    for key, weight in weights.items():
        if key == skip_feature:
            continue
        distance += weight * abs(_z_value(source, key, stats, family) - _z_value(candidate, key, stats, family))
    if not common_only and _next_family(source).startswith("randa_"):
        shape_distance = sum(
            abs(_z_value(source, key, stats, "randa") - _z_value(candidate, key, stats, "randa"))
            for key in ("randa_33_rate", "randa_42_rate", "randa_51_rate")
        ) / 3.0
        distance += 0.25 * shape_distance
    return math.exp(-max(0.0, distance))


def _difficulty_delta(source: dict[str, Any], candidate: dict[str, Any]) -> float | None:
    if bool(source.get("difficulty_mapped")) and bool(candidate.get("difficulty_mapped")):
        return float(candidate.get("difficulty_value") or 0.0) - float(source.get("difficulty_value") or 0.0)
    if str(source.get("table_id") or "") == str(candidate.get("table_id") or ""):
        return float(candidate.get("difficulty_value") or 0.0) - float(source.get("difficulty_value") or 0.0)
    return None


def _novelty_summary(con: sqlite3.Connection) -> dict[str, tuple[int, int]]:
    cutoff = int(time.time()) - 21 * 86400
    result: dict[str, tuple[int, int]] = {}
    for row in con.execute(
        "SELECT target_sha256,COUNT(*) AS n,MAX(shown_at) AS latest FROM bmscf_v2_next_reclog WHERE shown_at>=? GROUP BY target_sha256",
        (cutoff,),
    ):
        result[str(row[0]).lower()] = (int(row[1]), int(row[2] or 0))
    return result


def _candidate_novelty(candidate: dict[str, Any], novelty: dict[str, tuple[int, int]]) -> tuple[float, bool]:
    sha = str(candidate.get("sha256") or "").lower()
    count, latest = novelty.get(sha, (0, 0))
    last_play = int(candidate.get("last_play") or 0)
    cooldown = count >= 4 and latest > 0 and last_play <= latest
    return 0.85 ** count, cooldown


def _adjacent_edge(source: dict[str, Any], candidate: dict[str, Any]) -> tuple[str, float] | None:
    sf = _next_family(source)
    cf = _next_family(candidate)
    sa = int(source.get("attr") or 0)
    ca = int(candidate.get("attr") or 0)
    ca2 = int(candidate.get("attr2") or 0)
    if sf == "arm" and cf == "finger" and (ca2 == sa or float(candidate.get("ude_score") or 0.0) >= 0.35):
        return "腕→指", _clip(float(candidate.get("ude_score") or 0.0) / 0.5)
    if sf == "finger" and cf == "arm" and (ca2 == sa or float(candidate.get("yubi_score") or 0.0) >= 0.35):
        return "指→腕", _clip(float(candidate.get("yubi_score") or 0.0) / 0.5)
    if sf == "finger" and cf == "randa_mid" and (ca2 == sa or float(candidate.get("yubi_score") or 0.0) >= 0.35):
        return "指→中速乱打", _clip(float(candidate.get("yubi_score") or 0.0) / 0.5)
    if sf == "randa_mid" and cf == "finger" and (ca2 == ATTR_CODES["16分乱打"] or float(candidate.get("randa_score") or 0.0) >= 0.35):
        return "中速乱打→指", _clip(float(candidate.get("randa_score") or 0.0) / 0.5)
    if sf == "randa_mid" and cf == "randa_high":
        src_shape, _ = _dominant_randa_shape(source)
        shape_key = {"33": "randa_33_rate", "42": "randa_42_rate", "51": "randa_51_rate"}[src_shape]
        bridge = 1.0 - min(1.0, abs(float(candidate.get(shape_key) or 0.0) - float(source.get(shape_key) or 0.0)) / 0.35)
        return "中速→高速乱打", max(0.25, bridge)
    if sf == "randa_high" and cf == "delay" and (
        ca2 == ATTR_CODES["16分乱打"] or float(candidate.get("randa_score") or 0.0) >= 0.35 or 0.12 <= float(candidate.get("subgrid_rate") or 0.0) <= 0.35
    ):
        return "高速乱打→ディレイ", max(0.25, _clip(float(candidate.get("randa_score") or 0.0) / 0.5))
    if sf == "delay" and cf == "randa_high" and (ca2 == ATTR_CODES["ディレイ"] or float(candidate.get("delay_score") or 0.0) >= 0.35):
        return "ディレイ→高速乱打", max(0.25, _clip(float(candidate.get("delay_score") or 0.0) / 0.5))
    if sf.startswith("randa_") and cf == sf:
        source_shape, _ = _dominant_randa_shape(source)
        cand_shape, cand_strength = _dominant_randa_shape(candidate)
        allowed = {("33", "42"), ("42", "33"), ("42", "51"), ("51", "42")}
        if (source_shape, cand_shape) in allowed and cand_strength >= 0.12:
            return f"{source_shape}→{cand_shape}", _clip(cand_strength / 0.35)
    return None


NEXT_QUALITY_FLOORS: dict[str, float] = {
    # 「品質優先」は件数を埋めるための下位候補を切るための初期値。
    # source_weight / 鮮度 / 新規性とは分離し、譜面そのものの適合度だけを見る。
    "reproduce": 0.18,
    "expand": 0.16,
    "adjacent": 0.12,
}


def _proposal_passes_quality(item: dict[str, Any]) -> bool:
    mode = str(item.get("mode") or "")
    floor = NEXT_QUALITY_FLOORS.get(mode)
    if floor is None:
        return False
    return float(item.get("quality_score") or 0.0) >= floor


def _feedback_summary(con: sqlite3.Connection) -> dict[str, Any]:
    """明示評価をNEXT順位の弱い個人補正へ変換する。客観的な品質判定には混ぜない。"""
    cutoff = int(time.time()) - 180 * 86400
    rows = con.execute(
        "SELECT log_id,kind,source_sha256,target_sha256,mode,feedback,shown_at "
        "FROM bmscf_v2_next_reclog WHERE shown_at>=? ORDER BY log_id DESC",
        (cutoff,),
    ).fetchall()
    seen: set[tuple[str, str, str]] = set()
    target_values: dict[tuple[str, str], list[int]] = {}
    mode_values: dict[tuple[str, str], list[int]] = {}
    for row in rows:
        key = (
            str(row["kind"]),
            str(row["source_sha256"] or "").lower(),
            str(row["target_sha256"] or "").lower(),
        )
        if key in seen:
            continue
        # 1つの起点→候補について最新の明示状態だけを採用する。
        # feedback=0 は「評価なし/解除」なので、それ以前の👍👎を復活させない。
        seen.add(key)
        raw_feedback = int(row["feedback"] or 0)
        if raw_feedback == 0:
            continue
        value = 1 if raw_feedback > 0 else -1
        target = str(row["target_sha256"] or "").lower()
        kind = str(row["kind"] or "")
        if target:
            target_values.setdefault((kind, target), []).append(value)
        mode_values.setdefault((kind, str(row["mode"] or "")), []).append(value)
    return {"targets": target_values, "modes": mode_values}


def _feedback_factor(kind: str, mode: str, target_sha: str, summary: dict[str, Any]) -> float:
    """👍/👎は順位だけを弱く補正し、difficulty/quality_scoreは変更しない。"""
    factor = 1.0
    values = (summary.get("targets") or {}).get((str(kind), str(target_sha).lower())) or []
    if values:
        avg = sum(values) / len(values)
        factor *= 1.0 + (0.08 * avg if avg >= 0 else 0.18 * avg)
    mode_values = (summary.get("modes") or {}).get((str(kind), str(mode))) or []
    if len(mode_values) >= 3:
        avg = sum(mode_values) / len(mode_values)
        confidence = min(1.0, len(mode_values) / 8.0)
        factor *= 1.0 + 0.06 * avg * confidence
    return max(0.70, min(1.15, factor))


def _recommendation_proposals(
    source: dict[str, Any],
    universe: list[dict[str, Any]],
    stats: dict[str, dict[str, tuple[float, float, int]]],
    novelty: dict[str, tuple[int, int]],
    feedback_summary: dict[str, Any],
) -> dict[str, list[dict[str, Any]]]:
    kind = _next_kind(source.get("kind"))
    max_clear = int(NEXT_KINDS[kind]["candidate_max_clear"])
    source_sha = str(source.get("sha256") or "").lower()
    source_attr = int(source.get("attr") or 0)
    source_weight = float(source.get("source_weight") or 1.0)
    result: dict[str, dict[str, dict[str, Any]]] = {"reproduce": {}, "expand": {}, "adjacent": {}}
    for candidate in universe:
        target_sha = str(candidate.get("sha256") or "").lower()
        if not target_sha or target_sha == source_sha or int(candidate.get("clear") or 0) > max_clear:
            continue
        delta_d = _difficulty_delta(source, candidate)
        if delta_d is None or delta_d < -2.0 or delta_d > 2.5:
            continue
        novelty_factor, cooldown = _candidate_novelty(candidate, novelty)
        if cooldown:
            continue
        cand_attr = int(candidate.get("attr") or 0)
        cand_attr2 = int(candidate.get("attr2") or 0)
        attr_matches = cand_attr == source_attr or cand_attr2 == source_attr
        similarity = _feature_similarity(source, candidate, stats)
        attr_penalty = 0.85 if cand_attr != source_attr and cand_attr2 == source_attr else 1.0
        support_bonus = 1.0 + min(0.15, 0.05 * max(0, int(source.get("support_count") or 1) - 1))

        if attr_matches and abs(delta_d) <= 0.8 and similarity >= 0.45:
            quality_score = similarity * attr_penalty * _gaussian(delta_d, 0.0, 0.45)
            feedback_factor = _feedback_factor(kind, "reproduce", target_sha, feedback_summary)
            score = quality_score * source_weight * novelty_factor * support_bonus * feedback_factor
            reason = {
                "mode": "reproduce", "mode_label": "再現", "similarity": round(similarity, 3),
                "difficulty_delta": round(delta_d, 2), "summary": "ほぼ同条件",
                "feedback_factor": round(feedback_factor, 3),
            }
            proposal = {**candidate, "mode": "reproduce", "score": score, "quality_score": quality_score, "similarity": similarity, "reason": reason}
            old = result["reproduce"].get(target_sha)
            if old is None or score > float(old.get("score") or 0.0):
                result["reproduce"][target_sha] = proposal

        if attr_matches and -0.4 <= delta_d <= 1.6:
            axes: list[tuple[str, str, float, float, float]] = []
            # (key,label,delta_z,raw_before,raw_after)
            if delta_d >= 0.20:
                axes.append(("difficulty", "難度", delta_d / 0.8, float(source.get("difficulty_value") or 0.0), float(candidate.get("difficulty_value") or 0.0)))
            for key, label in (("grid_bpm", "BPM"), ("d10", "密度")):
                _med, iqr = _stat_value(stats, _next_stat_family(source), key)
                dz = (float(candidate.get(key) or 0.0) - float(source.get(key) or 0.0)) / iqr
                if dz >= 0.30:
                    axes.append((key, label, dz, float(source.get(key) or 0.0), float(candidate.get(key) or 0.0)))
            sf = _next_family(source)
            specific: tuple[str, str] | None = None
            if sf == "arm": specific = ("chord_ge3", "同時押し")
            elif sf == "finger": specific = ("micro_rate", "微縦連")
            elif sf == "delay": specific = ("subgrid_rate", "ズレ")
            elif sf.startswith("randa_"):
                shape, _strength = _dominant_randa_shape(source)
                specific = ({"33": "randa_33_rate", "42": "randa_42_rate", "51": "randa_51_rate"}[shape], shape)
            if specific:
                key, label = specific
                _med, iqr = _stat_value(stats, _next_stat_family(source), key)
                dz = (float(candidate.get(key) or 0.0) - float(source.get(key) or 0.0)) / iqr
                if dz >= 0.30:
                    axes.append((key, label, dz, float(source.get(key) or 0.0), float(candidate.get(key) or 0.0)))
            best_axis: tuple[float, float, str, str, float, float, float] | None = None
            for key, label, dz, before, after in axes:
                if dz > 1.8:
                    continue
                if key == "difficulty":
                    axis_fit = _gaussian(delta_d, 0.65, 0.45)
                    rest_similarity = similarity
                    difficulty_fit = 1.0
                else:
                    axis_fit = _gaussian(dz, 0.80 if float(source.get("mastery") or 0.5) <= 0.65 else 1.0, 0.40)
                    rest_similarity = _feature_similarity(source, candidate, stats, skip_feature=key)
                    difficulty_fit = _gaussian(delta_d, 0.0, 0.50)
                intrinsic_quality = axis_fit * rest_similarity * difficulty_fit * attr_penalty
                feedback_factor = _feedback_factor(kind, "expand", target_sha, feedback_summary)
                axis_score = intrinsic_quality * source_weight * novelty_factor * support_bonus * feedback_factor
                if best_axis is None or axis_score > best_axis[0]:
                    best_axis = (axis_score, intrinsic_quality, key, label, dz, before, after)
            if best_axis is not None:
                score, quality_score, key, label, dz, before, after = best_axis
                reason = {
                    "mode": "expand", "mode_label": f"拡張[{label}]", "axis": key, "axis_label": label,
                    "difficulty_delta": round(delta_d, 2), "delta_z": round(dz, 2),
                    "before": round(before, 3), "after": round(after, 3),
                    "summary": f"{label}を1軸だけ少し上げる",
                    "feedback_factor": round(_feedback_factor(kind, "expand", target_sha, feedback_summary), 3),
                }
                proposal = {**candidate, "mode": "expand", "score": score, "quality_score": quality_score, "similarity": similarity, "reason": reason}
                old = result["expand"].get(target_sha)
                if old is None or score > float(old.get("score") or 0.0):
                    result["expand"][target_sha] = proposal

        edge = _adjacent_edge(source, candidate)
        if edge and -1.5 <= delta_d <= 0.6:
            edge_name, bridge = edge
            common_similarity = _feature_similarity(source, candidate, stats, common_only=True)
            quality_score = bridge * common_similarity * _gaussian(delta_d, -0.35, 0.55)
            feedback_factor = _feedback_factor(kind, "adjacent", target_sha, feedback_summary)
            score = quality_score * source_weight * novelty_factor * support_bonus * feedback_factor
            reason = {
                "mode": "adjacent", "mode_label": f"隣接[{edge_name}]", "edge": edge_name,
                "bridge": round(bridge, 3), "difficulty_delta": round(delta_d, 2),
                "summary": f"{edge_name}の橋渡し",
                "feedback_factor": round(feedback_factor, 3),
            }
            proposal = {**candidate, "mode": "adjacent", "score": score, "quality_score": quality_score, "similarity": common_similarity, "reason": reason}
            old = result["adjacent"].get(target_sha)
            if old is None or score > float(old.get("score") or 0.0):
                result["adjacent"][target_sha] = proposal

    return {
        mode: sorted(items.values(), key=lambda row: (-float(row.get("score") or 0.0), str(row.get("title") or "").casefold()))[:120]
        for mode, items in result.items()
    }


def _mode_quotas(total: int, mastery: float) -> dict[str, int]:
    total = max(1, int(total))
    if mastery < 0.35:
        weights = {"reproduce": 7, "expand": 3, "adjacent": 2}
    elif mastery > 0.65:
        weights = {"reproduce": 3, "expand": 5, "adjacent": 4}
    else:
        weights = {"reproduce": 5, "expand": 4, "adjacent": 3}
    weight_sum = sum(weights.values())
    raw = {key: total * value / weight_sum for key, value in weights.items()}
    quota = {key: int(math.floor(value)) for key, value in raw.items()}
    minimum = 2 if total >= 6 else 1
    for key in quota:
        quota[key] = max(minimum, quota[key])
    while sum(quota.values()) > total:
        key = max(quota, key=lambda k: (quota[k] - minimum, quota[k]))
        if quota[key] <= minimum:
            break
        quota[key] -= 1
    while sum(quota.values()) < total:
        key = max(raw, key=lambda k: raw[k] - quota[k])
        quota[key] += 1
    return quota


def _collapse_next_sources(sources: list[dict[str, Any]]) -> list[dict[str, Any]]:
    grouped: dict[tuple[str, str, int], list[dict[str, Any]]] = {}
    for row in sources:
        difficulty = float(row.get("difficulty_base") or row.get("level_order") or 0.0)
        key = (str(row.get("kind")), _next_family(row), int(round(difficulty)))
        grouped.setdefault(key, []).append(row)
    result: list[dict[str, Any]] = []
    for rows in grouped.values():
        rows.sort(key=lambda x: (-int(x.get("source_date") or 0), str(x.get("title") or "").casefold()))
        primary = dict(rows[0])
        primary["support_count"] = len(rows)
        primary["support_titles"] = [str(x.get("title") or "") for x in rows[1:4]]
        result.append(primary)
    result.sort(key=lambda row: (0 if row["kind"] == "easy" else 1, -int(row.get("source_date") or 0)))
    return result


def _assemble_next_kind(
    kind: str,
    sources: list[dict[str, Any]],
    proposals_by_source: dict[str, dict[str, list[dict[str, Any]]]],
    per_source_cap: int,
    selection_policy: str = "fill",
) -> dict[str, list[dict[str, Any]]]:
    if not sources:
        return {}
    # ユーザーが指定した「推薦上限 / 起点」をそのまま尊重する。
    # 推薦上限はユーザー設定をそのまま尊重し、内部の全体件数予算では縮小しない。
    effective_n = max(1, min(30, int(per_source_cap)))
    quality_mode = str(selection_policy or "fill") == "quality"

    def eligible_rows(rows: list[dict[str, Any]]) -> list[dict[str, Any]]:
        if not quality_mode:
            return rows
        return [row for row in rows if _proposal_passes_quality(row)]
    quotas = {str(source["sha256"]): _mode_quotas(effective_n, float(source.get("mastery") or 0.5)) for source in sources}
    accepted: dict[str, list[dict[str, Any]]] = {str(source["sha256"]): [] for source in sources}
    counts: dict[str, Counter] = {str(source["sha256"]): Counter() for source in sources}
    used_targets: set[str] = set()
    used_song_folders: dict[str, set[str]] = {str(source["sha256"]): set() for source in sources}
    all_proposals: list[tuple[float, str, str, dict[str, Any]]] = []
    for source in sources:
        sha = str(source["sha256"])
        for mode, rows in proposals_by_source.get(sha, {}).items():
            for item in eligible_rows(rows):
                all_proposals.append((float(item.get("score") or 0.0), sha, mode, item))
    all_proposals.sort(key=lambda item: (-item[0], item[1], item[2]))
    for _score, source_sha, mode, item in all_proposals:
        target_sha = str(item.get("sha256") or "").lower()
        if target_sha in used_targets:
            continue
        if len(accepted[source_sha]) >= effective_n or counts[source_sha][mode] >= quotas[source_sha][mode]:
            continue
        folder_key = str(item.get("song_folder") or "")
        if folder_key and folder_key in used_song_folders[source_sha]:
            continue
        accepted[source_sha].append(item)
        counts[source_sha][mode] += 1
        used_targets.add(target_sha)
        if folder_key:
            used_song_folders[source_sha].add(folder_key)
    # 第1段階では全起点横断の重複を避けるが、これを絶対条件にはしない。
    # 起点数が多いと、似た成功同士で同じ有力候補を奪い合い、後半の起点が0件になるため。
    # まず未使用候補の「再現」で補い、それでも枠が余る場合は他起点との重複を許可する。
    for source in sources:
        source_sha = str(source["sha256"])
        if len(accepted[source_sha]) >= effective_n:
            continue
        for item in eligible_rows(proposals_by_source.get(source_sha, {}).get("reproduce", [])):
            target_sha = str(item.get("sha256") or "").lower()
            if target_sha in used_targets:
                continue
            folder_key = str(item.get("song_folder") or "")
            if folder_key and folder_key in used_song_folders[source_sha]:
                continue
            accepted[source_sha].append(item)
            used_targets.add(target_sha)
            if folder_key:
                used_song_folders[source_sha].add(folder_key)
            if len(accepted[source_sha]) >= effective_n:
                break

    # ソフト重複許可パス。各起点内では同じSHA/同一曲を重複させないが、
    # 別起点で既に推薦済みの譜面は許可する。proposal段階を通過した候補だけなので、
    # 無関係な譜面で件数を水増しすることにはならない。
    mode_order_fill = {"reproduce": 0, "expand": 1, "adjacent": 2}
    for source in sources:
        source_sha = str(source["sha256"])
        if len(accepted[source_sha]) >= effective_n:
            continue
        local_targets = {str(row.get("sha256") or "").lower() for row in accepted[source_sha]}
        refill: list[dict[str, Any]] = []
        for mode, rows in proposals_by_source.get(source_sha, {}).items():
            for item in eligible_rows(rows):
                refill.append(item)
        refill.sort(key=lambda row: (
            mode_order_fill.get(str(row.get("mode") or ""), 9),
            -float(row.get("score") or 0.0),
            str(row.get("title") or "").casefold(),
        ))
        for item in refill:
            target_sha = str(item.get("sha256") or "").lower()
            if not target_sha or target_sha in local_targets:
                continue
            folder_key = str(item.get("song_folder") or "")
            if folder_key and folder_key in used_song_folders[source_sha]:
                continue
            accepted[source_sha].append(item)
            local_targets.add(target_sha)
            if folder_key:
                used_song_folders[source_sha].add(folder_key)
            if len(accepted[source_sha]) >= effective_n:
                break
    mode_order = {"reproduce": 0, "expand": 1, "adjacent": 2}
    for rows in accepted.values():
        rows.sort(key=lambda row: (mode_order.get(str(row.get("mode")), 9), -float(row.get("score") or 0.0)))
    return accepted


@serialized_songdata_access
def refresh_next_recommendations(
    env: EnvironmentPaths,
    enabled_table_ids: Iterable[str],
    *,
    recent_days: int | None = None,
    max_sources: int | None = None,
    candidates_per_source: int | None = None,
    selection_policy: str | None = None,
) -> dict[str, Any]:
    if env.score_db is None or not Path(env.score_db).exists():
        raise DynamicSelectorError("NEXT生成にはscore.dbが必要です")
    if env.scorelog_db is None or not Path(env.scorelog_db).exists():
        raise DynamicSelectorError("NEXT生成にはscorelog.dbが必要です")
    ordered_ids = [str(x) for x in enabled_table_ids if str(x)]
    with closing(_connect(env.song_db, timeout=30)) as con:
        _ensure_songdata_schema(con)
        con.commit()
        current = _read_next_config(con)
        config = _validate_next_config(
            current["recent_days"] if recent_days is None else recent_days,
            current["max_sources"] if max_sources is None else max_sources,
            current["candidates_per_source"] if candidates_per_source is None else candidates_per_source,
            current.get("selection_policy", "fill") if selection_policy is None else selection_policy,
        )
        con.execute("ATTACH DATABASE ? AS scoredb", (str(env.score_db),))
        con.execute("ATTACH DATABASE ? AS scorelogdb", (str(env.scorelog_db),))
        axis_map = _next_axis_map(con)
        stats = _build_next_feature_stats(con)
        universe = _load_next_universe(con, ordered_ids, axis_map, stats)
        universe_by_sha: dict[str, list[dict[str, Any]]] = {}
        for row in universe:
            universe_by_sha.setdefault(str(row.get("sha256") or ""), []).append(row)
        discovered = _discover_next_sources_with_connection(
            con, ordered_ids, config["recent_days"], axis_map=axis_map, stats=stats
        )
        # universeで求めた層内百分位を起点にも移植する。
        for source in discovered:
            memberships = universe_by_sha.get(str(source.get("sha256") or ""), [])
            matching = [
                row for row in memberships
                if str(row.get("table_id")) == str(source.get("table_id")) and int(row.get("level_order") or 0) == int(source.get("level_order") or 0)
            ]
            if matching:
                source["difficulty_percentile"] = float(matching[0].get("difficulty_percentile") or 0.5)
                source["difficulty_value"] = float(matching[0].get("difficulty_value") or source.get("difficulty_base") or 0.0)
            _source_mastery(source, str(source["kind"]))
        exclusions = {
            (str(row[0]), str(row[1]).lower())
            for row in con.execute("SELECT kind,sha256 FROM bmscf_v2_next_exclusion")
        }
        # 除外済み起点はNEXT本体の枠・重複排除へ影響させない。
        # ただし推薦内容と理由を管理画面で確認できるよう、別系統で生成・保存する。
        active_discovered = [
            row for row in discovered
            if (str(row["kind"]), str(row["sha256"]).lower()) not in exclusions
        ]
        excluded_discovered = [
            dict(row) for row in discovered
            if (str(row["kind"]), str(row["sha256"]).lower()) in exclusions
        ]
        # NEXTは「この曲のNEXTを埋める」という使い方を優先し、
        # 同傾向・近難度の成功でも起点を統合しない。各クリア更新を独立フォルダーにする。
        active_sources_all = [dict(row) for row in active_discovered]
        for source in [*active_sources_all, *excluded_discovered]:
            source["support_count"] = 1
            source["support_titles"] = []
        active_sources_all.sort(
            key=lambda row: (0 if str(row.get("kind")) == "easy" else 1, -int(row.get("source_date") or 0), str(row.get("title") or "").casefold())
        )
        frontiers = {kind: _compute_frontier(universe, kind) for kind in NEXT_KINDS}
        now = int(time.time())
        for source in [*active_sources_all, *excluded_discovered]:
            kind = str(source["kind"])
            frontier = frontiers.get(kind)
            low_level = frontier is not None and bool(source.get("difficulty_mapped")) and float(source.get("difficulty_value") or 0.0) <= float(frontier) - 2.0
            shallow = int(source.get("playcount") or 0) <= 2 and float(source.get("mastery") or 0.0) >= 0.75
            warmup = bool(low_level and shallow)
            source["warmup_flag"] = warmup
            freshness = 0.5 ** (max(0.0, (now - int(source.get("source_date") or now)) / 86400.0) / 14.0)
            information = 0.7 + 0.3 * min(1.0, int(source.get("playcount") or 0) / 3.0)
            source["source_weight"] = freshness * (0.3 if warmup else 1.0) * information
        novelty = _novelty_summary(con)
        feedback_summary = _feedback_summary(con)
        source_rows: list[tuple[Any, ...]] = []
        selection_rows: list[tuple[Any, ...]] = []
        stats_out: dict[str, Any] = {"frontier": frontiers, "algorithm": "v2", "mapped_levels": len(axis_map)}

        def append_source_rows(kind: str, kind_sources: list[dict[str, Any]], accepted: dict[str, list[dict[str, Any]]], proposals_by_source_for_reason: dict[str, dict[str, list[dict[str, Any]]]], *, excluded_flag: bool) -> None:
            order = 0
            seen_names: dict[str, int] = {}
            for source in kind_sources:
                source_sha = str(source["sha256"]).lower()
                recommendations = accepted.get(source_sha, [])
                name = str(source["folder_name"])
                key = name.casefold()
                seen_names[key] = seen_names.get(key, 0) + 1
                if seen_names[key] > 1:
                    suffix = f" ({seen_names[key]})"
                    name = name[: max(1, 78 - len(suffix))] + suffix
                proposal_modes = proposals_by_source_for_reason.get(source_sha, {}) if 'proposals_by_source_for_reason' in locals() else {}
                proposal_count = len({
                    str(item.get("sha256") or "").lower()
                    for rows in proposal_modes.values() for item in rows
                    if str(item.get("sha256") or "")
                })
                quality_proposal_count = len({
                    str(item.get("sha256") or "").lower()
                    for rows in proposal_modes.values() for item in rows
                    if str(item.get("sha256") or "") and _proposal_passes_quality(item)
                })
                zero_reason = ""
                if not recommendations:
                    if proposal_count == 0:
                        zero_reason = "no_valid_candidate"
                    elif config.get("selection_policy") == "quality" and quality_proposal_count == 0:
                        zero_reason = "below_quality_floor"
                source_reason = {
                    "mastery": round(float(source.get("mastery") or 0.0), 3),
                    "proposal_count": proposal_count,
                    "quality_proposal_count": quality_proposal_count,
                    "zero_reason": zero_reason,
                    "bp_rate": None if source.get("bp_rate") is None else round(float(source["bp_rate"]), 4),
                    "score_rate": round(float(source.get("score_rate") or 0.0), 4),
                    "playcount": int(source.get("playcount") or 0),
                    "support_count": int(source.get("support_count") or 1),
                    "support_titles": source.get("support_titles") or [],
                    "warmup_flag": bool(source.get("warmup_flag")),
                    "difficulty_value": round(float(source.get("difficulty_value") or 0.0), 2),
                    "frontier": frontiers.get(kind),
                    "excluded": bool(excluded_flag),
                }
                source_rows.append((
                    kind, source_sha, str(source.get("source_path") or ""), int(source.get("source_date") or 0),
                    str(source.get("table_id") or ""), int(source.get("level_order") or 0), str(source.get("level_label") or ""),
                    str(source.get("attr_label") or ""), str(source.get("title") or ""), str(source.get("subtitle") or ""),
                    name, order, float(source.get("difficulty_value") or 0.0), float(source.get("mastery") or 0.0),
                    float(source.get("source_weight") or 0.0), int(source.get("support_count") or 1), 1 if source.get("warmup_flag") else 0,
                    1 if excluded_flag else 0, str(source.get("trend_group") or _next_trend_group(source)),
                    json.dumps(source_reason, ensure_ascii=False, separators=(",", ":")),
                ))
                order += 1
                for rank, item in enumerate(recommendations):
                    reason = dict(item.get("reason") or {})
                    reason.update({
                        "target_level": _display_level(str(item.get("table_tag") or ""), str(item.get("table_name") or ""), str(item.get("level_text") or "")),
                        "target_table": str(item.get("table_name") or ""),
                        "target_difficulty": round(float(item.get("difficulty_value") or 0.0), 2),
                    })
                    selection_rows.append((
                        kind, source_sha, str(item.get("sha256") or "").lower(), str(item.get("path") or ""),
                        float(item.get("similarity") or 0.0), rank, str(item.get("mode") or "reproduce"),
                        float(item.get("score") or 0.0), json.dumps(reason, ensure_ascii=False, separators=(",", ":")),
                        str(item.get("table_id") or ""), str(item.get("level_text") or ""), str(item.get("title") or ""), str(item.get("subtitle") or ""),
                    ))

        for kind in NEXT_KINDS:
            active_sources = [row for row in active_sources_all if str(row["kind"]) == kind][: config["max_sources"]]
            excluded_sources = [row for row in excluded_discovered if str(row["kind"]) == kind]

            active_proposals: dict[str, dict[str, list[dict[str, Any]]]] = {}
            for source in active_sources:
                active_proposals[str(source["sha256"])] = _recommendation_proposals(source, universe, stats, novelty, feedback_summary)
            active_accepted = _assemble_next_kind(
                kind, active_sources, active_proposals, config["candidates_per_source"], config["selection_policy"]
            )
            append_source_rows(kind, active_sources, active_accepted, active_proposals, excluded_flag=False)

            # 除外済みは表示確認専用。使用中起点の推薦枠を奪わないよう独立して組み立てる。
            excluded_proposals: dict[str, dict[str, list[dict[str, Any]]]] = {}
            for source in excluded_sources:
                excluded_proposals[str(source["sha256"])] = _recommendation_proposals(source, universe, stats, novelty, feedback_summary)
            excluded_accepted = _assemble_next_kind(
                kind, excluded_sources, excluded_proposals, config["candidates_per_source"], config["selection_policy"]
            )
            append_source_rows(kind, excluded_sources, excluded_accepted, excluded_proposals, excluded_flag=True)
        # 特徴量統計の更新を先に確定し、その後NEXT本体を原子的に入れ替える。
        con.commit()
        con.execute("BEGIN IMMEDIATE")
        con.execute(
            "UPDATE bmscf_v2_next_config SET recent_days=?,max_sources=?,candidates_per_source=?,selection_policy=?,updated_at=?,algorithm='v2' WHERE config_id=1",
            (config["recent_days"], config["max_sources"], config["candidates_per_source"], config["selection_policy"], now),
        )
        # 使用中は毎回作り直す。除外済みは期間外へ出ても管理画面で理由を確認できるよう保持する。
        active_keys = [(row[0], row[1]) for row in source_rows if int(row[17]) == 0]
        current_excluded_keys = [(row[0], row[1]) for row in source_rows if int(row[17]) == 1]
        con.execute(
            "DELETE FROM bmscf_v2_next_selection WHERE EXISTS (SELECT 1 FROM bmscf_v2_next_source AS s "
            "WHERE s.kind=bmscf_v2_next_selection.kind AND s.source_sha256=bmscf_v2_next_selection.source_sha256 AND s.excluded=0)"
        )
        con.execute("DELETE FROM bmscf_v2_next_source WHERE excluded=0")
        # 今回も対象期間内にある除外済み起点だけは推薦を再計算して差し替える。
        for kind_key, sha_key in current_excluded_keys:
            con.execute("DELETE FROM bmscf_v2_next_selection WHERE kind=? AND source_sha256=?", (kind_key, sha_key))
            con.execute("DELETE FROM bmscf_v2_next_source WHERE kind=? AND source_sha256=?", (kind_key, sha_key))
        # 除外解除済みなのに期間外で再発見されなかった古い行を掃除する。
        stale_rows = con.execute(
            "SELECT kind,source_sha256 FROM bmscf_v2_next_source AS s WHERE s.excluded=1 "
            "AND NOT EXISTS (SELECT 1 FROM bmscf_v2_next_exclusion AS e WHERE e.kind=s.kind AND e.sha256=s.source_sha256)"
        ).fetchall()
        for stale in stale_rows:
            con.execute("DELETE FROM bmscf_v2_next_selection WHERE kind=? AND source_sha256=?", (str(stale[0]), str(stale[1])))
            con.execute("DELETE FROM bmscf_v2_next_source WHERE kind=? AND source_sha256=?", (str(stale[0]), str(stale[1])))
        if source_rows:
            con.executemany(
                "INSERT OR REPLACE INTO bmscf_v2_next_source(kind,source_sha256,source_path,source_date,table_id,level_order,level_text,attr_label,title,subtitle,folder_name,sort_order,difficulty_value,mastery,source_weight,support_count,warmup_flag,excluded,trend_group,reason_json) "
                "VALUES (?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?)",
                source_rows,
            )
        if selection_rows:
            con.executemany(
                "INSERT INTO bmscf_v2_next_selection(kind,source_sha256,target_sha256,path,similarity,rank_order,mode,score,reason_json,target_table_id,target_level_text,target_title,target_subtitle) "
                "VALUES (?,?,?,?,?,?,?,?,?,?,?,?,?)",
                selection_rows,
            )
        # 同じ生成結果を短時間の再起動だけで過剰カウントしない。
        log_cutoff = now - 12 * 3600
        active_key_set = set(active_keys)
        for row in selection_rows:
            kind, source_sha, target_sha, _path, _sim, _rank, mode = row[:7]
            if (kind, source_sha) not in active_key_set:
                continue
            exists = con.execute(
                "SELECT 1 FROM bmscf_v2_next_reclog WHERE kind=? AND source_sha256=? AND target_sha256=? AND mode=? AND shown_at>=? LIMIT 1",
                (kind, source_sha, target_sha, mode, log_cutoff),
            ).fetchone()
            if not exists:
                # 同じ起点→候補を再提示した場合は、前回の明示評価を引き継ぐ。
                # これにより再生成だけで👍/👎表示と学習状態が消えない。
                previous = con.execute(
                    "SELECT feedback FROM bmscf_v2_next_reclog "
                    "WHERE kind=? AND source_sha256=? AND target_sha256=? "
                    "ORDER BY shown_at DESC,log_id DESC LIMIT 1",
                    (kind, source_sha, target_sha),
                ).fetchone()
                inherited_feedback = int(previous[0] or 0) if previous else 0
                con.execute(
                    "INSERT INTO bmscf_v2_next_reclog(kind,source_sha256,target_sha256,mode,shown_at,feedback) VALUES (?,?,?,?,?,?)",
                    (kind, source_sha, target_sha, mode, now, inherited_feedback),
                )
        con.commit()
    active_source_rows = [row for row in source_rows if int(row[17]) == 0]
    active_keys_out = {(row[0], row[1]) for row in active_source_rows}
    active_selection_rows = [row for row in selection_rows if (row[0], row[1]) in active_keys_out]
    counts = Counter(row[0] for row in active_source_rows)
    recommendation_counts = Counter(row[0] for row in active_selection_rows)
    mode_counts = Counter(row[6] for row in active_selection_rows)
    return {
        "config": {**config, "algorithm": "v2"},
        "source_count": len(active_source_rows),
        "recommendation_count": len(active_selection_rows),
        "excluded_source_count": len(source_rows) - len(active_source_rows),
        "easy_sources": counts.get("easy", 0),
        "hard_sources": counts.get("hard", 0),
        "easy_recommendations": recommendation_counts.get("easy", 0),
        "hard_recommendations": recommendation_counts.get("hard", 0),
        "mode_counts": dict(mode_counts),
        **stats_out,
    }


@serialized_songdata_access
def set_next_source_excluded(song_db: Path, kind: str, sha256: str, excluded: bool) -> None:
    kind = _next_kind(kind)
    sha = str(sha256 or "").strip().lower()
    if not re.fullmatch(r"[0-9a-f]{64}", sha):
        raise DynamicSelectorError("NEXT起点のSHA-256が不正です")
    with closing(_connect(song_db)) as con:
        if excluded:
            con.execute("INSERT OR IGNORE INTO bmscf_v2_next_exclusion(kind,sha256) VALUES (?,?)", (kind, sha))
        else:
            con.execute("DELETE FROM bmscf_v2_next_exclusion WHERE kind=? AND sha256=?", (kind, sha))
        con.commit()


@serialized_songdata_access
def set_next_sources_excluded(song_db: Path, items: Iterable[dict[str, Any]], excluded: bool) -> int:
    normalized: list[tuple[str, str]] = []
    seen: set[tuple[str, str]] = set()
    for item in items:
        if not isinstance(item, dict):
            raise DynamicSelectorError("NEXT一括操作の形式が不正です")
        kind = _next_kind(item.get("kind"))
        sha = str(item.get("sha256") or "").strip().lower()
        if not re.fullmatch(r"[0-9a-f]{64}", sha):
            raise DynamicSelectorError("NEXT起点のSHA-256が不正です")
        key = (kind, sha)
        if key not in seen:
            seen.add(key)
            normalized.append(key)
    if not normalized:
        raise DynamicSelectorError("NEXT起点を1件以上選択してください")
    with closing(_connect(song_db)) as con:
        if excluded:
            con.executemany(
                "INSERT OR IGNORE INTO bmscf_v2_next_exclusion(kind,sha256) VALUES (?,?)", normalized
            )
        else:
            con.executemany(
                "DELETE FROM bmscf_v2_next_exclusion WHERE kind=? AND sha256=?", normalized
            )
        con.commit()
    return len(normalized)


def set_next_feedback(song_db: Path, kind: str, source_sha256: str, target_sha256: str, feedback: int) -> None:
    kind = _next_kind(kind)
    source_sha = str(source_sha256 or "").strip().lower()
    target_sha = str(target_sha256 or "").strip().lower()
    if not re.fullmatch(r"[0-9a-f]{64}", source_sha) or not re.fullmatch(r"[0-9a-f]{64}", target_sha):
        raise DynamicSelectorError("NEXTフィードバックのSHA-256が不正です")
    value = int(feedback)
    if value not in (-1, 0, 1):
        raise DynamicSelectorError("NEXTフィードバックが不正です")
    with closing(_connect(song_db)) as con:
        row = con.execute(
            "SELECT log_id FROM bmscf_v2_next_reclog WHERE kind=? AND source_sha256=? AND target_sha256=? ORDER BY shown_at DESC,log_id DESC LIMIT 1",
            (kind, source_sha, target_sha),
        ).fetchone()
        if row:
            con.execute("UPDATE bmscf_v2_next_reclog SET feedback=? WHERE log_id=?", (value, int(row[0])))
        else:
            selection = con.execute(
                "SELECT mode FROM bmscf_v2_next_selection WHERE kind=? AND source_sha256=? AND target_sha256=?",
                (kind, source_sha, target_sha),
            ).fetchone()
            if not selection:
                raise DynamicSelectorError("NEXT推薦が見つかりません")
            con.execute(
                "INSERT INTO bmscf_v2_next_reclog(kind,source_sha256,target_sha256,mode,shown_at,feedback) VALUES (?,?,?,?,?,?)",
                (kind, source_sha, target_sha, str(selection[0] or ""), int(time.time()), value),
            )
        con.commit()


def _next_source_status_with_connection(
    con: sqlite3.Connection,
    env: EnvironmentPaths,
    enabled_table_ids: Iterable[str],
) -> dict[str, Any]:
    config = _read_next_config(con)
    if env.score_db is None or env.scorelog_db is None or not Path(env.score_db).exists() or not Path(env.scorelog_db).exists():
        return {"config": config, "available": False, "sources": [], "generated": []}
    con.execute("ATTACH DATABASE ? AS scoredb", (str(env.score_db),))
    con.execute("ATTACH DATABASE ? AS scorelogdb", (str(env.scorelog_db),))
    axis_map = _next_axis_map(con)
    stats = _build_next_feature_stats(con, persist=False)
    discovered = _discover_next_sources_with_connection(
        con, enabled_table_ids, config["recent_days"], axis_map=axis_map, stats=stats
    )
    exclusions = {
        (str(row[0]), str(row[1]).lower())
        for row in con.execute("SELECT kind,sha256 FROM bmscf_v2_next_exclusion")
    }
    generated_counts = {
        (str(row[0]), str(row[1]).lower()): int(row[2])
        for row in con.execute(
            "SELECT kind,source_sha256,COUNT(*) FROM bmscf_v2_next_selection GROUP BY kind,source_sha256"
        )
    }
    for row in discovered:
        key = (str(row["kind"]), str(row["sha256"]).lower())
        row["excluded"] = key in exclusions
        row["recommendation_count"] = generated_counts.get(key, 0)
        row["date_text"] = datetime.fromtimestamp(int(row.get("source_date") or 0)).strftime("%m/%d %H:%M") if int(row.get("source_date") or 0) > 0 else ""
        for key_name in (
            "avg_density", "avg_chord", "chord_ge3", "micro_rate", "subgrid_rate", "d10",
            "randa_33_rate", "randa_42_rate", "randa_51_rate", "attr2", "ude_score", "yubi_score", "randa_score", "delay_score",
        ):
            row.pop(key_name, None)
    generated = [dict(row) for row in con.execute(
        "SELECT kind,source_sha256,source_date,level_text,attr_label,title,subtitle,folder_name,sort_order,"
        "difficulty_value,mastery,source_weight,support_count,warmup_flag,excluded,trend_group,reason_json "
        "FROM bmscf_v2_next_source ORDER BY CASE kind WHEN 'easy' THEN 0 ELSE 1 END,excluded,sort_order"
    )]
    rec_rows = [dict(row) for row in con.execute(
        "SELECT ns.kind,ns.source_sha256,ns.target_sha256,ns.mode,ns.score,ns.similarity,ns.rank_order,ns.reason_json,"
        "ns.target_table_id,ns.target_level_text,ns.target_title,ns.target_subtitle,"
        "COALESCE((SELECT rl.feedback FROM bmscf_v2_next_reclog AS rl WHERE rl.kind=ns.kind "
        "AND rl.source_sha256=ns.source_sha256 AND rl.target_sha256=ns.target_sha256 "
        "ORDER BY rl.shown_at DESC,rl.log_id DESC LIMIT 1),0) AS feedback "
        "FROM bmscf_v2_next_selection AS ns "
        "ORDER BY CASE ns.kind WHEN 'easy' THEN 0 ELSE 1 END,ns.source_sha256,ns.rank_order"
    )]
    recs_by_source: dict[tuple[str, str], list[dict[str, Any]]] = {}
    for rec in rec_rows:
        try:
            reason = json.loads(str(rec.get("reason_json") or "{}"))
        except Exception:
            reason = {}
        rec["reason"] = reason
        rec.pop("reason_json", None)
        recs_by_source.setdefault((str(rec["kind"]), str(rec["source_sha256"]).lower()), []).append(rec)
    for row in generated:
        key = (str(row["kind"]), str(row["source_sha256"]).lower())
        row["recommendation_count"] = generated_counts.get(key, 0)
        row["excluded"] = bool(row.get("excluded"))
        try:
            row["source_reason"] = json.loads(str(row.get("reason_json") or "{}"))
        except Exception:
            row["source_reason"] = {}
        row.pop("reason_json", None)
        row["recommendations"] = recs_by_source.get(key, [])
    return {
        "config": config, "available": True, "sources": discovered, "generated": generated,
        "algorithm": "v2", "mapped_level_count": len(axis_map),
    }


@serialized_songdata_access
def next_status(env: EnvironmentPaths, enabled_table_ids: Iterable[str]) -> dict[str, Any]:
    with closing(_connect(env.song_db, timeout=20)) as con:
        _ensure_songdata_schema(con)
        con.commit()
        return _next_source_status_with_connection(con, env, enabled_table_ids)


NEXT_MODE_LABELS = {
    "reproduce": "再現",
    "expand": "拡張",
    "adjacent": "隣接",
}


def next_folder_sql(kind: str, source_sha256: str, mode: str | None = None) -> str:
    kind = _next_kind(kind)
    sha = str(source_sha256 or "").strip().lower()
    if not re.fullmatch(r"[0-9a-f]{64}", sha):
        raise ValueError("invalid NEXT source sha256")
    mode_clause = ""
    if mode is not None:
        mode_key = str(mode).strip().lower()
        if mode_key not in NEXT_MODE_LABELS:
            raise ValueError("invalid NEXT recommendation mode")
        mode_clause = f" AND ns.mode='{mode_key}'"
    max_clear = int(NEXT_KINDS[kind]["candidate_max_clear"])
    return (
        "EXISTS (SELECT 1 FROM bmscf_v2_next_selection AS ns "
        f"WHERE ns.kind='{kind}' AND ns.source_sha256='{sha}' AND ns.path=song.path{mode_clause}) "
        "AND COALESCE((SELECT MAX(COALESCE(next_lamp.clear,0)) FROM scoredb.score AS next_lamp "
        f"WHERE lower(next_lamp.sha256)=lower(song.sha256)),0)<={max_clear} "
        "GROUP BY song.path"
    )


def _random_course(name: str, sql: str) -> dict[str, Any]:
    return {
        "name": name,
        "stage": [
            {"title": f"STAGE {index + 1}", "sql": sql if index == 0 else ""}
            for index in range(DYNAMIC_RANDOM_COURSE_STAGES)
        ],
        "rconstraint": ["DISTINCT"],
    }


def _next_folder_groups(song_db: Path) -> list[dict[str, Any]]:
    """beatoraja側のNEXTを「起点 → 推薦理由」で整理する。

    EASY/HARD直下には起点フォルダーを並べ、その中を再現・拡張・隣接に分ける。
    起点全体のRANDOM 4は起点直下に残し、各理由が4件以上あれば理由別RANDOM 4も
    同じ起点直下へ置く。推薦0件の起点・理由は表示しない。
    """
    with closing(_connect(song_db)) as con:
        rows = con.execute(
            "SELECT s.kind,s.source_sha256,s.folder_name,s.sort_order,"
            "COUNT(ns.target_sha256) AS recommendation_count,"
            "SUM(CASE WHEN ns.mode='reproduce' THEN 1 ELSE 0 END) AS reproduce_count,"
            "SUM(CASE WHEN ns.mode='expand' THEN 1 ELSE 0 END) AS expand_count,"
            "SUM(CASE WHEN ns.mode='adjacent' THEN 1 ELSE 0 END) AS adjacent_count "
            "FROM bmscf_v2_next_source AS s "
            "LEFT JOIN bmscf_v2_next_selection AS ns ON ns.kind=s.kind AND ns.source_sha256=s.source_sha256 "
            "WHERE s.excluded=0 "
            "GROUP BY s.kind,s.source_sha256,s.folder_name,s.sort_order "
            "HAVING COUNT(ns.target_sha256)>0 "
            "ORDER BY CASE s.kind WHEN 'easy' THEN 0 ELSE 1 END,s.sort_order"
        ).fetchall()
    groups: list[dict[str, Any]] = []
    count_columns = {
        "reproduce": "reproduce_count",
        "expand": "expand_count",
        "adjacent": "adjacent_count",
    }
    for kind, spec in NEXT_KINDS.items():
        kind_rows = [row for row in rows if str(row["kind"]) == kind]
        if not kind_rows:
            continue
        source_folders: list[dict[str, Any]] = []
        for row in kind_rows:
            sha = str(row["source_sha256"])
            folder_name = str(row["folder_name"])
            reason_folders: list[dict[str, Any]] = []
            courses: list[dict[str, Any]] = []

            all_sql = next_folder_sql(kind, sha)
            if int(row["recommendation_count"] or 0) >= DYNAMIC_RANDOM_COURSE_STAGES:
                courses.append(_random_course("全推薦 RANDOM 4", all_sql))

            for mode, label in NEXT_MODE_LABELS.items():
                count = int(row[count_columns[mode]] or 0)
                if count <= 0:
                    continue
                mode_sql = next_folder_sql(kind, sha, mode)
                reason_folders.append({"name": label, "sql": mode_sql})
                if count >= DYNAMIC_RANDOM_COURSE_STAGES:
                    courses.append(_random_course(f"{label} RANDOM 4", mode_sql))

            source_node: dict[str, Any] = {"name": folder_name, "folder": reason_folders}
            if courses:
                source_node["rcourse"] = courses
            source_folders.append(source_node)

        groups.append({"name": NEXT_ROOT_FOLDER_NAMES[kind], "folder": source_folders})
    return groups

def dynamic_folder_sql(slot_id: int = 1) -> str:
    """指定スロット用のbeatoraja固定SQL。"""
    sid = int(slot_id)
    if sid <= 0:
        raise ValueError("slot_id must be positive")
    return (
        "EXISTS (SELECT 1 FROM bmscf_v2_slot_selection AS cs "
        f"WHERE cs.slot_id={sid} AND cs.path=song.path) "
        "AND EXISTS (SELECT 1 FROM bmscf_v2_filter_state AS fs "
        f"WHERE fs.slot_id={sid} AND fs.active=1 "
        "AND (fs.lamp_mode='any' "
        "OR (fs.lamp_mode='unplayed' AND NOT EXISTS ("
        "SELECT 1 FROM scoredb.score AS live_unplayed "
        "WHERE lower(live_unplayed.sha256)=lower(song.sha256) "
        "AND COALESCE(live_unplayed.playcount,0)>0)) "
        "OR (fs.lamp_mode='below' AND COALESCE(("
        "SELECT MAX(COALESCE(live_lamp.clear,0)) FROM scoredb.score AS live_lamp "
        "WHERE lower(live_lamp.sha256)=lower(song.sha256)),0)<COALESCE(fs.lamp_threshold,99)) "
        "OR (fs.lamp_mode='exact' AND COALESCE(("
        "SELECT MAX(COALESCE(live_exact.clear,0)) FROM scoredb.score AS live_exact "
        "WHERE lower(live_exact.sha256)=lower(song.sha256)),0)=COALESCE(fs.lamp_threshold,-1))) "
        "AND (fs.last_play_days_min IS NULL OR EXISTS ("
        "SELECT 1 FROM scoredb.score AS live_last "
        "WHERE lower(live_last.sha256)=lower(song.sha256) "
        "GROUP BY lower(live_last.sha256) "
        "HAVING SUM(COALESCE(live_last.playcount,0))>0 "
        "AND (MAX(COALESCE(live_last.date,0))<=0 OR "
        "CAST(MAX(0, CAST(strftime('%s','now') AS INTEGER)-MAX(COALESCE(live_last.date,0))) / 86400 AS INTEGER)>=fs.last_play_days_min)))) "
        "GROUP BY song.path"
    )


def install_dynamic_folder(default_json: Path, song_db: Path) -> Path | None:
    """現在の検索スロット構成をfolder/default.jsonへ書き出す。

    構成変更はbeatoraja起動中には読み直されないため、追加・削除・名前変更・並べ替えは
    次回beatoraja起動時に反映される。検索条件の再反映だけなら再起動不要。
    """
    default_json.parent.mkdir(parents=True, exist_ok=True)
    if default_json.exists():
        try:
            data = json.loads(default_json.read_text(encoding="utf-8-sig"))
        except Exception as exc:
            raise DynamicSelectorError(f"folder/default.jsonを読み込めません: {exc}") from exc
        if not isinstance(data, list):
            raise DynamicSelectorError("folder/default.jsonのルートが配列ではありません")
    else:
        data = []
    slots = list_search_slots(song_db)
    result_folders = [
        {"name": slot["name"], "sql": dynamic_folder_sql(int(slot["slot_id"]))}
        for slot in slots
    ]
    courses = []
    for slot in slots:
        if not slot.get("random_course_enabled", True):
            continue
        sid = int(slot["slot_id"])
        sql = dynamic_folder_sql(sid)
        courses.append({
            "name": f"{slot['name']} RANDOM 4",
            "stage": [
                {"title": f"STAGE {index + 1}", "sql": sql if index == 0 else ""}
                for index in range(DYNAMIC_RANDOM_COURSE_STAGES)
            ],
            "rconstraint": ["DISTINCT"],
        })
    if courses:
        result_folders.append({"name": DYNAMIC_RANDOM_FOLDER_NAME, "rcourse": courses})

    # 動的検索とNEXTは用途が異なるため、default.json直下で独立した兄弟フォルダーにする。
    # 旧版ではNEXT EASY/HARDが「[oraja-constellator] 動的検索」の内側に入っていた。
    dynamic_root = {"name": DYNAMIC_FOLDER_NAME, "folder": result_folders}
    next_roots = _next_folder_groups(song_db)
    managed_root_names = {DYNAMIC_FOLDER_NAME, *LEGACY_DYNAMIC_FOLDER_NAMES, *NEXT_ROOT_FOLDER_NAMES.values()}

    # 保存済み検索が0件なら空の「動的検索」ルートは作らない。
    desired_roots = ([dynamic_root] if result_folders else []) + next_roots
    new_data = [
        item for item in data
        if not (isinstance(item, dict) and str(item.get("name") or "") in managed_root_names)
    ]
    # 対象難易度表など既存項目の後ろに、動的検索 → NEXT-EASY → NEXT-HARD の順で置く。
    new_data.extend(desired_roots)
    if data == new_data:
        return None
    backup: Path | None = None
    if default_json.exists():
        backup = default_json.with_name(default_json.name + ".oraja_constellator_backup")
        if not backup.exists():
            shutil.copy2(default_json, backup)
    temp = default_json.with_suffix(default_json.suffix + ".tmp")
    temp.write_text(json.dumps(new_data, ensure_ascii=False, indent=2), encoding="utf-8")
    temp.replace(default_json)
    return backup


def _score_cte(score_db: Path | None) -> tuple[str, bool]:
    if score_db and score_db.exists():
        return (
            "score_agg AS ("
            "SELECT lower(sha256) AS sha256, MAX(COALESCE(clear,0)) AS clear, "
            "MIN(CASE WHEN minbp IS NOT NULL AND minbp<2000000000 THEN minbp END) AS minbp, "
            "SUM(COALESCE(playcount,0)) AS playcount, MAX(COALESCE(date,0)) AS last_play "
            "FROM scoredb.score GROUP BY lower(sha256))",
            True,
        )
    return (
        "score_agg AS (SELECT '' AS sha256, 0 AS clear, NULL AS minbp, 0 AS playcount, 0 AS last_play WHERE 0)",
        False,
    )


def _without_analysis_filters(condition: SearchCondition) -> SearchCondition:
    """Keep basic search usable when no chart has been analyzed yet."""
    return replace(
        condition,
        attr_enabled=False,
        attr_code=ATTR_CODE_UNDECIDED,
        bpm_min=None,
        bpm_max=None,
        density_mode="any",
        density_percent=None,
        other_attr_max=None,
        randa_speed="any",
        randa_shape="any",
        randa_shape_min=None,
    )


def _has_usable_analysis(con: sqlite3.Connection) -> bool:
    try:
        row = con.execute(
            "SELECT 1 FROM bmscf_chart_analysis WHERE COALESCE(error,'')='' LIMIT 1"
        ).fetchone()
        return row is not None
    except sqlite3.Error:
        return False


def _condition_where(
    condition: SearchCondition,
    *,
    include_live_score_filters: bool = True,
) -> tuple[str, list[Any]]:
    clauses = [
        "tm.table_id=?",
        "tm.level_order BETWEEN ? AND ?",
    ]
    params: list[Any] = [condition.table_id, condition.level_min_order, condition.level_max_order]
    if condition.attr_enabled:
        if condition.include_secondary:
            clauses.append("(ca.attr=? OR ca.attr2=?)")
            params.extend([condition.attr_code, condition.attr_code])
        else:
            clauses.append("ca.attr=?")
            params.append(condition.attr_code)
        clauses.append("COALESCE(ca.error,'')='' ")
        if condition.other_attr_max is not None:
            # 詳細傾向はここへ入れない。選択中の主属性を丸ごと除外し、
            # 残る3つの主属性スコアだけを「他属性」として評価する。
            other_columns = [
                column for code, column in MAJOR_ATTR_SCORE_COLUMNS.items()
                if code != condition.attr_code
            ]
            if other_columns:
                clauses.append("MAX(" + ",".join(f"COALESCE({column},0)" for column in other_columns) + ")<=?")
                params.append(float(condition.other_attr_max))
        if condition.attr_code == ATTR_CODES["16分乱打"]:
            if condition.randa_speed == "mid":
                clauses.append("ca.grid_bpm<195")
            elif condition.randa_speed == "high":
                clauses.append("ca.grid_bpm>=195")
            shape_columns = {
                "33": "ca.randa_33_rate",
                "42": "ca.randa_42_rate",
                "51": "ca.randa_51_rate",
            }
            shape_column = shape_columns.get(condition.randa_shape)
            if shape_column:
                if condition.randa_shape_min is None:
                    clauses.append(f"COALESCE({shape_column},0)>0")
                else:
                    clauses.append(f"COALESCE({shape_column},0)>=?")
                    params.append(float(condition.randa_shape_min))
    if condition.bpm_min is not None:
        clauses.append("ca.grid_bpm>=?")
        params.append(condition.bpm_min)
    if condition.bpm_max is not None:
        clauses.append("ca.grid_bpm<=?")
        params.append(condition.bpm_max)
    if include_live_score_filters:
        lamp_mode, threshold = _lamp_state(condition)
        if lamp_mode == "unplayed":
            clauses.append("COALESCE(sc.playcount,0)=0")
        elif lamp_mode == "below":
            clauses.append("COALESCE(sc.clear,0)<?")
            params.append(int(threshold or 0))
        elif lamp_mode == "exact":
            clauses.append("COALESCE(sc.clear,0)=?")
            params.append(int(threshold or 0))
        if condition.last_play_days_min is not None:
            clauses.append("COALESCE(sc.playcount,0)>0")
            clauses.append(
                "(COALESCE(sc.last_play,0)<=0 OR "
                "CAST(MAX(0, CAST(strftime('%s','now') AS INTEGER)-sc.last_play) / 86400 AS INTEGER)>=?)"
            )
            params.append(int(condition.last_play_days_min))
    return " AND ".join(clauses), params


def _resolve_density_threshold(
    con: sqlite3.Connection,
    score_cte: str,
    where_sql: str,
    params: list[Any],
    condition: SearchCondition,
) -> float | None:
    """現在の非密度条件に一致する候補内で平均密度の境界値を求める。"""
    if condition.density_mode == "any" or condition.density_percent is None:
        return None
    direction = "DESC" if condition.density_mode == "top" else "ASC"
    density_sql = (
        f"WITH {score_cte} "
        "SELECT ca.avg_density "
        "FROM song "
        "JOIN bmscf_v2_table_membership AS tm ON tm.sha256=lower(song.sha256) "
        "LEFT JOIN bmscf_chart_analysis AS ca ON ca.sha256=lower(song.sha256) "
        "LEFT JOIN score_agg AS sc ON sc.sha256=lower(song.sha256) "
        f"WHERE {where_sql} AND ca.avg_density IS NOT NULL AND COALESCE(ca.error,'')='' "
        "GROUP BY lower(song.sha256) "
        f"ORDER BY ca.avg_density {direction}"
    )
    values = [float(row[0]) for row in con.execute(density_sql, params).fetchall() if row[0] is not None]
    if not values:
        return None
    take = max(1, int(math.ceil(len(values) * float(condition.density_percent) / 100.0)))
    return values[min(take, len(values)) - 1]


def _with_density_clause(
    where_sql: str,
    params: list[Any],
    condition: SearchCondition,
    threshold: float | None,
) -> tuple[str, list[Any]]:
    if condition.density_mode == "any":
        return where_sql, list(params)
    if threshold is None:
        return f"({where_sql}) AND 0", list(params)
    op = ">=" if condition.density_mode == "top" else "<="
    return f"({where_sql}) AND ca.avg_density IS NOT NULL AND ca.avg_density {op} ?", [*params, threshold]


@serialized_songdata_access
def resolve_candidate_entries(
    env: EnvironmentPaths,
    condition: SearchCondition,
    *,
    density_threshold: float | None = None,
) -> list[tuple[str, str]]:
    """反映用の基礎候補を(sha256, 代表path)集合として確定する。

    表示上限や並び順には影響されない。ランプと最終プレイ日はここでは除外し、
    beatoraja側で開き直すたび再判定するため、現在の検索件数より基礎集合が多いことがある。
    代表pathの選択はツール側で完了させる。
    """
    # ランプ/最終プレイ日はプレイ直後にも変化するため、確定集合には含めない。
    # beatoraja側SQLでフォルダーを開くたびに再判定する。
    score_cte, attach_score = _score_cte(env.score_db)
    with closing(_connect(env.song_db, timeout=20)) as con:
        effective_condition = condition if _has_usable_analysis(con) else _without_analysis_filters(condition)
        where_sql, params = _condition_where(
            effective_condition, include_live_score_filters=False
        )
        if attach_score:
            con.execute("ATTACH DATABASE ? AS scoredb", (str(env.score_db),))
        threshold = density_threshold
        if effective_condition.density_mode != "any" and threshold is None:
            threshold = _resolve_density_threshold(
                con, score_cte, where_sql, params, effective_condition
            )
        filtered_where_sql, filtered_params = _with_density_clause(
            where_sql, params, effective_condition, threshold
        )
        sql = (
            f"WITH {score_cte} "
            "SELECT lower(song.sha256) AS sha256, MIN(song.path) AS path "
            "FROM song "
            "JOIN bmscf_v2_table_membership AS tm ON tm.sha256=lower(song.sha256) "
            "LEFT JOIN bmscf_chart_analysis AS ca ON ca.sha256=lower(song.sha256) "
            "LEFT JOIN score_agg AS sc ON sc.sha256=lower(song.sha256) "
            f"WHERE {filtered_where_sql} AND COALESCE(song.sha256,'')<>'' AND COALESCE(song.path,'')<>'' "
            "GROUP BY lower(song.sha256) "
            "ORDER BY lower(song.sha256)"
        )
        return [
            (str(row[0]).lower(), str(row[1]))
            for row in con.execute(sql, filtered_params).fetchall()
            if row[0] and row[1]
        ]


def _trend_score_for_row(row: dict[str, Any], condition: SearchCondition) -> float:
    if condition.attr_code == ATTR_CODES["16分乱打"] and condition.randa_shape != "any":
        key = {"33": "randa_33_rate", "42": "randa_42_rate", "51": "randa_51_rate"}.get(condition.randa_shape)
        if key:
            return min(1.0, max(0.0, float(row.get(key) or 0.0)))
    attr_code = condition.attr_code
    try:
        scores = _attr_scores({
            "grid_bpm": float(row.get("grid_bpm") or 0.0),
            "avg_chord": float(row.get("avg_chord") or 0.0),
            "chord_ge3": float(row.get("chord_ge3") or 0.0),
            "micro_rate": float(row.get("micro_rate") or 0.0),
            "subgrid_rate": float(row.get("subgrid_rate") or 0.0),
        })
        return min(1.0, max(0.0, float(scores.get(attr_code, 0.0) or 0.0)))
    except Exception:
        return 0.0


def _sort_candidate_rows(
    rows: list[dict[str, Any]],
    condition: SearchCondition,
    sort_key: str,
    sort_desc: bool,
) -> list[dict[str, Any]]:
    # NULL/未解析値は昇順・降順どちらでも末尾へ送る。
    def value(row: dict[str, Any]) -> Any:
        if sort_key == "level":
            return int(row.get("level_order") or 0)
        if sort_key == "effective_bpm":
            raw = row.get("grid_bpm")
            return None if raw is None else float(raw)
        if sort_key == "trend":
            return _trend_score_for_row(row, condition)
        if sort_key == "density":
            raw = row.get("avg_density")
            return None if raw is None else float(raw)
        if sort_key == "minbp":
            raw = row.get("minbp")
            return None if raw is None else int(raw)
        if sort_key == "last_play":
            raw = int(row.get("last_play") or 0)
            return None if raw <= 0 else raw
        return (str(row.get("title") or "").casefold(), str(row.get("subtitle") or "").casefold())

    present: list[tuple[Any, dict[str, Any]]] = []
    missing: list[dict[str, Any]] = []
    for row in rows:
        v = value(row)
        if v is None:
            missing.append(row)
        else:
            present.append((v, row))
    if sort_key == "title":
        present.sort(key=lambda pair: pair[0], reverse=sort_desc)
    else:
        # 同値時は曲名昇順を維持し、主キーだけ昇順/降順を反転する。
        present.sort(key=lambda pair: (
            str(pair[1].get("title") or "").casefold(),
            str(pair[1].get("subtitle") or "").casefold(),
        ))
        present.sort(key=lambda pair: pair[0], reverse=sort_desc)
    return [row for _v, row in present] + missing


@serialized_songdata_access
def query_candidates(
    env: EnvironmentPaths,
    condition: SearchCondition,
    note_db: Path,
    *,
    limit: int = 250,
    sort_key: str = "level",
    sort_desc: bool = False,
) -> dict[str, Any]:
    limit = max(1, min(int(limit), 1000))
    score_cte, attach_score = _score_cte(env.score_db)
    with closing(_connect(env.song_db, timeout=20)) as con:
        analysis_available = _has_usable_analysis(con)
        effective_condition = condition if analysis_available else _without_analysis_filters(condition)
        if not analysis_available and sort_key in {"effective_bpm", "trend", "density"}:
            sort_key, sort_desc = "level", False
        where_sql, params = _condition_where(effective_condition)
        if attach_score:
            con.execute("ATTACH DATABASE ? AS scoredb", (str(env.score_db),))
        density_threshold = _resolve_density_threshold(
            con, score_cte, where_sql, params, effective_condition
        )
        filtered_where_sql, filtered_params = _with_density_clause(
            where_sql, params, effective_condition, density_threshold
        )
        count_sql = (
            f"WITH {score_cte} "
            "SELECT COUNT(DISTINCT lower(song.sha256)) "
            "FROM song "
            "JOIN bmscf_v2_table_membership AS tm ON tm.sha256=lower(song.sha256) "
            "LEFT JOIN bmscf_chart_analysis AS ca ON ca.sha256=lower(song.sha256) "
            "LEFT JOIN score_agg AS sc ON sc.sha256=lower(song.sha256) "
            f"WHERE {filtered_where_sql}"
        )
        total = int(con.execute(count_sql, filtered_params).fetchone()[0])
        list_sql = (
            f"WITH {score_cte} "
            "SELECT lower(song.sha256) AS sha256, song.title, song.subtitle, song.artist, "
            "song.minbpm, song.maxbpm, song.notes, song.path, "
            "tm.level_text, tm.level_order, "
            "CASE WHEN ca.sha256 IS NOT NULL AND COALESCE(ca.error,'')='' THEN 1 ELSE 0 END AS analysis_available, "
            "ca.attr, ca.attr2, ca.grid_bpm, ca.attr_conf, ca.avg_density, "
            "ca.avg_chord, ca.chord_ge3, ca.micro_rate, ca.subgrid_rate, "
            "ca.randa_33_rate, ca.randa_42_rate, ca.randa_51_rate, "
            "COALESCE(sc.clear,0) AS clear, sc.minbp, COALESCE(sc.playcount,0) AS playcount, "
            "COALESCE(sc.last_play,0) AS last_play "
            "FROM song "
            "JOIN bmscf_v2_table_membership AS tm ON tm.sha256=lower(song.sha256) "
            "LEFT JOIN bmscf_chart_analysis AS ca ON ca.sha256=lower(song.sha256) "
            "LEFT JOIN score_agg AS sc ON sc.sha256=lower(song.sha256) "
            f"WHERE {filtered_where_sql} "
            "GROUP BY lower(song.sha256), tm.level_order, tm.level_text "
            "ORDER BY tm.level_order, lower(song.title), lower(song.subtitle)"
        )
        all_rows = [dict(row) for row in con.execute(list_sql, filtered_params).fetchall()]
        rows = _sort_candidate_rows(all_rows, effective_condition, sort_key, sort_desc)[:limit]
        membership_map: dict[str, list[dict[str, Any]]] = {}
        result_hashes = [str(row.get("sha256") or "") for row in rows if row.get("sha256")]
        if result_hashes:
            placeholders = ",".join("?" for _ in result_hashes)
            membership_sql = (
                "SELECT tm.sha256, tm.table_id, tc.table_name, tc.table_tag, "
                "tm.level_text, tm.level_order "
                "FROM bmscf_v2_table_membership AS tm "
                "JOIN bmscf_v2_table_catalog AS tc ON tc.table_id=tm.table_id "
                f"WHERE tm.sha256 IN ({placeholders}) "
                "ORDER BY lower(tc.table_name), tm.level_order"
            )
            for membership in con.execute(membership_sql, result_hashes):
                item = dict(membership)
                level_text = str(item.get("level_text") or "").strip()
                table_tag = str(item.get("table_tag") or "").strip()
                if table_tag and re.fullmatch(r"-?\d+(?:\.\d+)?[+?-]?", level_text) and not level_text.startswith(table_tag):
                    display_level = f"{table_tag}{level_text}"
                else:
                    display_level = level_text or str(item.get("table_name") or "")
                item["display_level"] = display_level
                membership_map.setdefault(str(item.get("sha256") or ""), []).append(item)

    notes: dict[str, str] = {}
    _ensure_note_schema(note_db)
    hashes = [str(row["sha256"]) for row in rows if row.get("sha256")]
    if hashes:
        placeholders = ",".join("?" for _ in hashes)
        with closing(_connect(note_db)) as note_con:
            for row in note_con.execute(
                f"SELECT sha256, memo FROM chart_note WHERE sha256 IN ({placeholders})",
                hashes,
            ):
                notes[str(row["sha256"])] = str(row["memo"] or "")

    for row in rows:
        row_analysis_available = bool(row.get("analysis_available"))
        code1 = int(row.get("attr") or 0)
        code2 = int(row.get("attr2") or 0)
        grid_for_label = float(row.get("grid_bpm") or 0.0)
        def display_attr_label(code: int) -> str:
            if code == ATTR_CODES["16分乱打"] and grid_for_label > 0:
                return "高速乱打" if grid_for_label >= 195.0 else "中速乱打"
            return ATTR_LABELS.get(code, "判定保留" if code == 0 else "")
        row["attr_label"] = display_attr_label(code1) if row_analysis_available else ""
        row["attr2_label"] = display_attr_label(code2) if row_analysis_available and code2 else ""
        row["clear_label"] = CLEAR_LABELS.get(int(row.get("clear") or 0), str(row.get("clear") or 0))
        try:
            raw_scores = _attr_scores({
                "grid_bpm": float(row.get("grid_bpm") or 0.0),
                "avg_chord": float(row.get("avg_chord") or 0.0),
                "chord_ge3": float(row.get("chord_ge3") or 0.0),
                "micro_rate": float(row.get("micro_rate") or 0.0),
                "subgrid_rate": float(row.get("subgrid_rate") or 0.0),
            }) if row_analysis_available else {}
        except Exception:
            raw_scores = {}
        ude_score = float(raw_scores.get(ATTR_CODES["腕ガチ"], 0.0) or 0.0)
        yubi_score = float(raw_scores.get(ATTR_CODES["指ガチ微縦連"], 0.0) or 0.0)
        randa_score = float(raw_scores.get(ATTR_CODES["16分乱打"], 0.0) or 0.0)
        delay_score = float(raw_scores.get(ATTR_CODES["ディレイ"], 0.0) or 0.0)
        grid_bpm = float(row.get("grid_bpm") or 0.0)
        # 中速/高速は既存境界195を中心に20 BPM幅で滑らかに分配する。
        high_weight = min(1.0, max(0.0, (grid_bpm - 185.0) / 20.0)) if grid_bpm > 0 else 0.0
        mid_weight = 1.0 - high_weight
        shape33 = min(1.0, max(0.0, float(row.get("randa_33_rate") or 0.0)))
        shape42 = min(1.0, max(0.0, float(row.get("randa_42_rate") or 0.0)))
        shape51 = min(1.0, max(0.0, float(row.get("randa_51_rate") or 0.0)))
        row["trend_scores"] = {
            "ude": round(min(1.0, max(0.0, ude_score)), 4),
            "yubi": round(min(1.0, max(0.0, yubi_score)), 4),
            # 乱打細分類は主属性スコアではなく、実際の隣接行配置率を表示する。
            # 3-2等の疎い組合せは解析段階で0として扱われる。
            "mid_33": round(shape33 * mid_weight, 4),
            "mid_42": round(shape42 * mid_weight, 4),
            "mid_51": round(shape51 * mid_weight, 4),
            "high_33": round(shape33 * high_weight, 4),
            "high_42": round(shape42 * high_weight, 4),
            "high_51": round(shape51 * high_weight, 4),
            # 旧UI/将来互換用に乱打総合値も残す。
            "mid_randa": round(min(1.0, max(0.0, randa_score * mid_weight)), 4),
            "high_randa": round(min(1.0, max(0.0, randa_score * high_weight)), 4),
            "delay": round(min(1.0, max(0.0, delay_score)), 4),
        } if row_analysis_available else None
        last_play = int(row.get("last_play") or 0)
        row["last_play_days"] = int(max(0, int(time.time()) - last_play) // 86400) if last_play > 0 else None
        memberships = membership_map.get(str(row.get("sha256") or ""), [])
        row["memberships"] = memberships
        seen_levels: set[str] = set()
        membership_labels: list[str] = []
        for membership in memberships:
            label = str(membership.get("display_level") or "").strip()
            if label and label not in seen_levels:
                seen_levels.add(label)
                membership_labels.append(label)
        row["membership_text"] = ", ".join(membership_labels) if membership_labels else str(row.get("level_text") or "")
        row["memo"] = notes.get(str(row.get("sha256") or ""), "")
    return {
        "total": total,
        "shown": len(rows),
        "items": rows,
        "condition": effective_condition.to_payload(),
        "analysis_available": analysis_available,
        "density_threshold": density_threshold,
        "sort_key": sort_key,
        "sort_desc": sort_desc,
    }


@serialized_songdata_access
def selector_options(song_db: Path, enabled_table_ids: Iterable[str] | None = None) -> dict[str, Any]:
    enabled_ids = {str(x) for x in (enabled_table_ids or []) if str(x)}
    with closing(_connect(song_db)) as con:
        tables = []
        catalog_sql = (
            "SELECT table_id, table_name, table_tag, level_count, chart_count "
            "FROM bmscf_v2_table_catalog"
        )
        catalog_params: list[Any] = []
        if enabled_ids:
            placeholders = ",".join("?" for _ in enabled_ids)
            catalog_sql += f" WHERE table_id IN ({placeholders})"
            catalog_params.extend(sorted(enabled_ids))
        elif enabled_table_ids is not None:
            catalog_sql += " WHERE 0"
        catalog_sql += " ORDER BY lower(table_name)"
        for row in con.execute(catalog_sql, catalog_params):
            table = dict(row)
            table["levels"] = [
                dict(level)
                for level in con.execute(
                    "SELECT level_order, level_text, level_number, chart_count "
                    "FROM bmscf_v2_level_catalog WHERE table_id=? ORDER BY level_order",
                    (row["table_id"],),
                )
            ]
            tables.append(table)
        analysis_count = 0
        try:
            analysis_count = int(con.execute(
                "SELECT COUNT(*) FROM bmscf_chart_analysis WHERE COALESCE(error,'')=''"
            ).fetchone()[0])
        except sqlite3.Error:
            pass
    slots = list_search_slots(song_db)
    if enabled_table_ids is not None:
        for slot in slots:
            condition = slot.get("condition")
            if condition and condition.get("table_id") not in enabled_ids:
                slot["condition"] = None
                slot["active"] = False
    attrs = [{"value": code, "label": label} for code, label in sorted(ATTR_LABELS.items())]
    first_condition = slots[0].get("condition") if slots else None
    return {
        "tables": tables,
        "attributes": attrs,
        "lamps": [{"value": item["value"], "label": item["label"]} for item in LAMP_OPTIONS],
        "slots": slots,
        "applied": first_condition,  # 旧UIとの互換性のため残す
        "analysis_count": analysis_count,
        "folder_name": DYNAMIC_FOLDER_NAME,
        "leaf_name": slots[0]["name"] if slots else DYNAMIC_FOLDER_LEAF_NAME,
        "random_folder_name": DYNAMIC_RANDOM_FOLDER_NAME,
    }


def get_chart_note(note_db: Path, sha256: str) -> dict[str, Any]:
    _ensure_note_schema(note_db)
    with closing(_connect(note_db)) as con:
        row = con.execute("SELECT memo, updated_at FROM chart_note WHERE sha256=?", (sha256.lower(),)).fetchone()
    return {
        "sha256": sha256.lower(),
        "memo": str(row["memo"] or "") if row else "",
        "updated_at": int(row["updated_at"] or 0) if row else 0,
    }


def save_chart_note(note_db: Path, sha256: str, memo: str) -> dict[str, Any]:
    sha = sha256.strip().lower()
    if not re.fullmatch(r"[0-9a-f]{64}", sha):
        raise DynamicSelectorError("SHA-256が不正です")
    text = str(memo or "")
    if len(text) > 10000:
        raise DynamicSelectorError("メモは10000文字以内にしてください")
    _ensure_note_schema(note_db)
    now = int(time.time())
    with closing(_connect(note_db)) as con:
        if text.strip():
            con.execute(
                "INSERT INTO chart_note(sha256,memo,updated_at) VALUES (?,?,?) "
                "ON CONFLICT(sha256) DO UPDATE SET memo=excluded.memo, updated_at=excluded.updated_at",
                (sha, text, now),
            )
        else:
            con.execute("DELETE FROM chart_note WHERE sha256=?", (sha,))
        con.commit()
    return {"sha256": sha, "memo": text, "updated_at": now}


def _local_ipv4() -> str:
    candidates: list[str] = []
    sock = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
    try:
        sock.connect(("8.8.8.8", 80))
        candidates.append(str(sock.getsockname()[0]))
    except OSError:
        pass
    finally:
        sock.close()
    try:
        for info in socket.getaddrinfo(socket.gethostname(), None, socket.AF_INET, socket.SOCK_STREAM):
            candidates.append(str(info[4][0]))
    except OSError:
        pass
    for address in candidates:
        if address and not address.startswith("127.") and not address.startswith("169.254."):
            return address
    return "127.0.0.1"


def _probe_dynamic_selector_server(port: int, timeout: float = 0.35) -> dict[str, Any] | None:
    """指定ポートに既存のoraja-constellator動的検索サーバーがいるか確認する。

    旧版が残ったまま次ポートへ黙って退避すると、ブックマークやスマホが旧UIへ
    接続し続けてバージョン不一致に気付きにくい。識別できた場合だけ情報を返し、
    他アプリによるポート占有は従来どおりポートスキャンへ任せる。
    """
    try:
        req = urllib.request.Request(
            f"http://127.0.0.1:{int(port)}/api/status",
            headers={"User-Agent": f"oraja-constellator/{APP_VERSION} version-probe"},
        )
        with urllib.request.urlopen(req, timeout=timeout) as response:
            payload = json.loads(response.read(65536).decode("utf-8"))
        if not isinstance(payload, dict):
            return None
        if str(payload.get("folder_name") or "") != DYNAMIC_FOLDER_NAME:
            return None
        if not payload.get("app_version"):
            return None
        return payload
    except Exception:
        return None


def probe_dynamic_selector_server(
    start_port: int = DEFAULT_PORT,
    *,
    port_count: int = PORT_SCAN_COUNT,
    timeout: float = 0.35,
) -> dict[str, Any] | None:
    """実行中のoraja-constellator動的検索サーバーをローカルPC上で探す。"""
    for port in range(int(start_port), int(start_port) + max(1, int(port_count))):
        info = _probe_dynamic_selector_server(port, timeout=timeout)
        if info is not None:
            return info
    return None


def request_dynamic_selector_stop(port: int, timeout: float = 2.0) -> dict[str, Any]:
    """ローカルPC上の動的検索サーバーへ安全な停止要求を送る。"""
    req = urllib.request.Request(
        f"http://127.0.0.1:{int(port)}/api/control/stop",
        data=b"{}",
        method="POST",
        headers={
            "Content-Type": "application/json; charset=utf-8",
            "User-Agent": f"oraja-constellator/{APP_VERSION} local-control",
        },
    )
    try:
        with urllib.request.urlopen(req, timeout=timeout) as response:
            payload = json.loads(response.read(65536).decode("utf-8"))
    except Exception as exc:
        raise DynamicSelectorError(f"動的検索サーバーへ停止要求を送れませんでした: {exc}") from exc
    if not isinstance(payload, dict) or not payload.get("ok"):
        raise DynamicSelectorError("動的検索サーバーから正常な停止応答を受け取れませんでした")
    return payload


HTML_APP = r'''<!doctype html>
<html lang="ja"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1, viewport-fit=cover">
<title>oraja-constellator 動的検索</title>
<style>
:root{color-scheme:dark;--bg:#0c1020;--card:#171d34;--card2:#202844;--text:#f4f6ff;--muted:#aab2d0;--accent:#8ca7ff;--ok:#7ee2aa;--warn:#ffd37e;--danger:#ff8c9e;--line:#303a60}
*{box-sizing:border-box}body{margin:0;background:linear-gradient(180deg,#090d1a,#11172c 45%,#0a0e1b);color:var(--text);font-family:-apple-system,BlinkMacSystemFont,"Segoe UI","Noto Sans JP",sans-serif;min-height:100vh}header{position:sticky;top:0;z-index:5;padding:13px 15px;background:rgba(9,13,26,.94);border-bottom:1px solid var(--line);backdrop-filter:blur(12px)}header h1{font-size:18px;margin:0}header p{font-size:11px;color:var(--muted);margin:4px 0 0}.ui-version{font-size:10px;color:#8fa1d7;margin-left:6px}
main{max-width:1480px;margin:auto;padding:9px 10px 92px}.card{background:rgba(23,29,52,.97);border:1px solid var(--line);border-radius:13px;padding:10px;margin-bottom:8px;box-shadow:0 10px 26px rgba(0,0,0,.2)}.card-title{display:flex;justify-content:space-between;align-items:baseline;gap:8px;margin-bottom:10px}.card-title strong{font-size:14px}.muted{color:var(--muted)}.small{font-size:10px}.grid{display:grid;grid-template-columns:repeat(2,minmax(0,1fr));gap:7px}.wide{grid-column:1/-1}label{display:block;color:var(--muted);font-size:11px;margin-bottom:4px}select,input,textarea,button{font:inherit}select,input[type=number],input[type=text],textarea{width:100%;background:var(--card2);color:var(--text);border:1px solid #44517d;border-radius:8px;padding:8px;outline:none}textarea{min-height:130px}.range{display:grid;grid-template-columns:1fr 25px 1fr;align-items:center;gap:4px}.range span{text-align:center;color:var(--muted)}.check{display:flex;align-items:center;gap:8px;min-height:42px}.check input{width:19px;height:19px}.actions{display:flex;gap:7px;flex-wrap:wrap}.actions button,button.primary,button.apply{border:0;border-radius:10px;padding:10px 13px;font-weight:700;background:#344267;color:var(--text)}button.primary{background:var(--accent);color:#0b1020}button.apply{background:var(--ok);color:#07150d}button.danger{background:#5a2934;color:#ffdce3}button:disabled{opacity:.45}.slot-main{display:grid;grid-template-columns:minmax(0,1fr) minmax(180px,.65fr);gap:8px}.slot-buttons{margin-top:8px}.restart-note{font-size:10px;color:var(--warn);margin-top:7px;min-height:14px}.saved-slots{display:grid;gap:6px;margin-top:7px}.saved-slot{display:grid;grid-template-columns:28px minmax(0,1fr) auto;gap:7px;align-items:center;background:var(--card2);border:1px solid #354064;border-radius:9px;padding:7px}.saved-slot.editing{border-color:var(--accent);box-shadow:0 0 0 1px rgba(140,167,255,.2) inset}.saved-slot.dragging{opacity:.45}.saved-slot.drag-over{border-color:var(--ok)}.saved-slot-handle{cursor:grab;user-select:none;text-align:center;color:#7f8db8;font-size:18px;line-height:32px}.saved-slot-handle:active{cursor:grabbing}.saved-slot-name{font-size:12px;font-weight:760;word-break:break-word}.saved-slot-meta{font-size:9.5px;color:var(--muted);margin-top:2px}.saved-slot-actions{display:flex;gap:4px;align-items:center}.saved-slot-actions button{border:0;border-radius:7px;background:#344267;color:var(--text);padding:6px 7px;font-size:10px;font-weight:700}.saved-slot-actions button.icon{min-width:28px;padding:6px 5px}.saved-slot-actions button.danger{background:#5a2934}.edit-box{border:1px solid #4a5b8f;border-radius:10px;padding:8px;background:#121a31;margin-top:7px}.mode-pill{display:inline-block;border-radius:999px;padding:2px 7px;font-size:9px;font-weight:800;background:#2c3657;color:#cfd8ff}.mode-pill.edit{background:#3a533f;color:#caffd4}.summary{display:flex;align-items:baseline;gap:7px}.count{font-size:29px;font-weight:800}#message{min-height:20px;margin-top:8px;font-size:12px;color:var(--muted)}#message.ok{color:var(--ok)}#message.error{color:var(--danger)}.ok{color:var(--ok)!important}.error{color:var(--danger)!important}
.randa-box{border:1px solid #39456f;background:#131a31;border-radius:11px;padding:10px}.randa-box.disabled{opacity:.45}.randa-grid{display:grid;grid-template-columns:1fr 1fr 1fr;gap:8px}.results{display:grid;gap:6px}.chart{position:relative;overflow:hidden;background:var(--card2);border:1px solid #354064;border-radius:11px;padding:9px 10px 8px 15px;min-height:82px}.lamp-strip{position:absolute;left:0;top:0;bottom:0;width:5px;background:#596275}.lamp-0{background:#4f586a}.lamp-1{background:#7c8290}.lamp-2{background:#d84cff}.lamp-3{background:#ff69c9}.lamp-4{background:#45d96b}.lamp-5{background:#4d9cff}.lamp-6{background:#ff4149}.lamp-7{background:#ffd632}.lamp-8{background:linear-gradient(180deg,#ff4d4d 0 18%,#ffcf33 18% 38%,#5be37a 38% 58%,#4d9cff 58% 78%,#c77dff 78% 100%)}.lamp-9{background:#f6f7ff}.lamp-10{background:linear-gradient(180deg,#fff,#7ee2ff)}.chart-head{display:flex;align-items:flex-start;gap:7px}.chart-title{font-size:15px;line-height:1.25;font-weight:780;word-break:break-word;flex:1;min-width:0}.memo-btn{position:relative;flex:0 0 30px;width:30px;height:30px;padding:0;border:1px solid #52618f;border-radius:8px;background:transparent;color:var(--muted);display:grid;place-items:center}.memo-btn svg{width:16px;height:16px;fill:none;stroke:currentColor;stroke-width:2;stroke-linecap:round;stroke-linejoin:round}.memo-btn.has-memo{color:var(--warn)}.chart-sub{display:flex;flex-wrap:wrap;gap:0 7px;color:var(--muted);font-size:11.5px;margin-top:1px}.chart-meta-item{white-space:nowrap}.chart-meta-memberships{color:#d5dbf2;font-weight:650}.chart-bottom{display:flex;align-items:flex-end;justify-content:space-between;gap:10px;margin-top:5px}.trend-block{min-width:174px}.trend-caption{font-size:10px;color:#cfd6f4;white-space:nowrap;overflow:hidden;text-overflow:ellipsis;margin-bottom:2px}.trend-gauges{display:flex;align-items:flex-end;gap:1px;height:31px}.trend-gauge{width:15px;display:grid;grid-template-rows:22px 9px;justify-items:center;align-items:end}.trend-gauge.randa-detail{width:12px}.trend-track{width:9px;height:22px;border-radius:3px;background:#2a3354;display:flex;align-items:flex-end;overflow:hidden}.trend-gauge.randa-detail .trend-track{width:7px}.trend-fill{width:100%;min-height:1px;background:#8ca7ff}.trend-gauge.is-primary .trend-fill{background:#b8c8ff}.trend-gauge.is-secondary .trend-fill{background:#8097e8}.trend-label{font-size:7px;line-height:9px;color:var(--muted)}.trend-sep{width:1px;height:25px;background:#3a456d;margin:0 2px 2px}.chart-stats{display:flex;flex-wrap:wrap;justify-content:flex-end;gap:2px 7px;color:#c3cae4;font-size:10px;text-align:right}.chart-stat{white-space:nowrap}.chart-stat::before{content:'·';margin-right:5px;color:#657092}.chart-stat:first-child::before{display:none}.sort-controls{display:grid;grid-template-columns:1fr minmax(115px,.45fr);gap:8px}
.tabs{display:flex;gap:6px;position:sticky;top:65px;z-index:4;background:rgba(12,16,32,.94);padding:5px 0 8px;margin-bottom:2px}.tab-btn{flex:1;border:1px solid var(--line);background:#1b2340;color:var(--muted);border-radius:9px;padding:8px;font-weight:750}.tab-btn.active{background:var(--accent);color:#0b1020;border-color:transparent}.hidden{display:none!important}.compact-card .card-title{margin-bottom:7px}.compact-grid{gap:6px}.compact-grid.three{grid-template-columns:repeat(3,minmax(0,1fr))}.compact-details{border-top:1px solid #303a60;margin-top:7px;padding-top:6px}.compact-details summary{cursor:pointer;color:#dce2fa;font-size:11px;font-weight:700;list-style:none}.compact-details summary::-webkit-details-marker{display:none}.compact-details summary::before{content:'＋';color:var(--accent);margin-right:6px}.compact-details[open] summary::before{content:'－'}.details-body{margin-top:7px}.search-actions{margin-top:8px}.result-summary{display:grid;grid-template-columns:auto minmax(220px,.7fr);align-items:center;gap:7px}.result-summary #hint{grid-column:1/-1}.sort-inline{display:grid;grid-template-columns:1fr minmax(110px,.45fr);gap:6px}.next-help{font-size:11px;margin:0 0 8px;line-height:1.45}.next-list{display:grid;gap:6px}.next-source{display:grid;grid-template-columns:auto minmax(0,1fr) auto;gap:7px;align-items:center;background:var(--card2);border:1px solid #354064;border-radius:9px;padding:8px}.next-source-title{font-size:12px;font-weight:750;line-height:1.3;word-break:break-word}.next-source-meta{font-size:10px;color:var(--muted);margin-top:2px}.next-source button{border:0;border-radius:8px;padding:7px 9px;background:#344267;color:var(--text);font-size:10px;font-weight:700}.next-source.excluded{opacity:.82}.next-source-check{width:17px;height:17px;margin:0}.next-bulk{display:flex;flex-wrap:wrap;gap:5px;margin:0 0 7px}.next-bulk button{padding:6px 8px;font-size:10px}.next-subheading{font-size:10px;font-weight:800;color:#d9e1ff;margin:7px 0 2px;padding-top:5px;border-top:1px solid #303a60}.next-source.excluded button{background:#3d5d4a;color:#dfffea}.next-recs{grid-column:1/-1;border-top:1px solid #354064;padding-top:6px}.next-recs summary{cursor:pointer;font-size:10px;color:#cfd6f4}.next-rec{padding:7px 0;border-bottom:1px solid #2d3759}.next-rec:last-child{border-bottom:0}.next-rec-title{font-size:11px;font-weight:700}.next-rec-meta{font-size:9.5px;color:var(--muted);margin-top:2px}.next-mode{display:inline-block;border-radius:999px;padding:2px 6px;background:#344267;color:#e8edff;margin-right:5px}.next-mode.expand{background:#4a4430;color:#fff0b5}.next-mode.adjacent{background:#334d47;color:#c9ffe7}.next-feedback{display:inline-flex;gap:4px;margin-left:6px}.next-feedback button{padding:3px 6px;font-size:9px;background:#2c3657}.next-feedback button.active{outline:1px solid var(--accent);background:#4a5d91}.next-badge{display:inline-block;margin-left:5px;padding:1px 5px;border-radius:999px;background:#59482f;color:#ffe1a3;font-size:9px}.empty-state{padding:9px;color:var(--muted);font-size:11px;text-align:center;border:1px dashed #3a456d;border-radius:9px}
.search-workspace,.next-columns{display:block}.search-results-pane{min-width:0}.next-column{min-width:0}.search-count-block{display:flex;align-items:baseline;gap:7px;margin-top:9px;padding-top:8px;border-top:1px solid #303a60}.search-count-block .count{font-size:27px}.search-count-note{margin-top:2px}.result-tools{display:grid;gap:6px}.next-excluded-heading{display:flex;justify-content:space-between;align-items:baseline;gap:8px;margin:11px 1px 7px}.next-excluded-heading strong{font-size:14px}.apply-guide{margin-top:8px;padding:8px 9px;border:1px solid #3d4b78;border-radius:9px;background:#121a31;font-size:10.5px;line-height:1.5;color:#dbe3ff}.apply-guide strong{display:block;font-size:11px;margin-bottom:2px;color:#f1f4ff}.apply-guide .apply-guide-state{color:var(--ok);font-weight:750}.apply-guide.new .apply-guide-state{color:var(--warn)}
@media(min-width:1000px){body.search-layout-active{overflow:hidden}.search-workspace{display:grid;grid-template-columns:minmax(0,.92fr) minmax(0,1.08fr);gap:10px;align-items:stretch;height:var(--search-workspace-height,calc(100dvh - 170px));max-height:none;min-height:260px;overflow:hidden}.search-controls,.search-results-pane{min-width:0;min-height:0;height:100%;overflow-y:auto;overscroll-behavior:contain;scrollbar-gutter:stable;scroll-padding-top:8px}.search-controls{padding:1px 4px 1px 1px}.search-results-pane{padding:1px 4px 1px 1px}.search-controls>.card:first-child,.search-results-pane>.card:first-child{margin-top:0}.search-controls>.card:last-child,.search-results-pane>.card:last-child{margin-bottom:0}.next-columns{display:grid;grid-template-columns:repeat(2,minmax(0,1fr));gap:10px;align-items:start}.next-columns>.card{margin-bottom:8px}}
@media(min-width:1000px) and (max-width:1199px){.search-controls .grid,.search-controls .slot-main,.search-controls .randa-grid,.search-controls .compact-grid.three{grid-template-columns:1fr}.search-controls .wide{grid-column:auto}}
@media(min-width:1200px){.search-workspace{grid-template-columns:minmax(360px,.82fr) minmax(520px,1.18fr)}}
footer{position:fixed;bottom:0;left:0;right:0;padding:9px 12px calc(9px + env(safe-area-inset-bottom));background:rgba(9,13,26,.96);border-top:1px solid var(--line);display:flex;gap:8px;z-index:6}footer button{flex:1;min-height:47px}dialog{width:min(92vw,600px);border:1px solid var(--line);border-radius:15px;background:var(--card);color:var(--text);padding:15px}dialog::backdrop{background:rgba(0,0,0,.72)}
@media(max-width:620px){.grid,.slot-main,.randa-grid,.compact-grid.three{grid-template-columns:1fr}.wide{grid-column:auto}.card{border-radius:13px}.chart-title{font-size:14px}.chart-bottom{gap:5px}.trend-block{min-width:164px}.chart-stats{font-size:9.5px;max-width:42%}.slot-buttons button{flex:1}.randa-grid{gap:7px}.saved-slot{grid-template-columns:24px minmax(0,1fr)}.saved-slot-actions{grid-column:2;justify-content:flex-start;flex-wrap:wrap}}
</style></head><body>
<header><h1>oraja-constellator <span class="ui-version">v__APP_VERSION__</span></h1><p>新規検索を基本に、必要な検索だけフォルダーとして保存・編集できます</p></header>
<main>
<nav class="tabs"><button id="tabSearch" class="tab-btn active">検索</button><button id="tabNext" class="tab-btn">NEXT</button></nav>
<div id="searchPanel" class="tab-panel">
<div id="searchWorkspace" class="search-workspace"><div id="searchControls" class="search-controls">
<section class="card compact-card"><div class="card-title"><strong>保存した検索結果</strong><span id="savedSlotCount" class="muted small"></span></div>
<div id="editSlotBox" class="edit-box hidden"><div class="slot-main"><div><label for="slotName">編集中のフォルダー名</label><input id="slotName" type="text" maxlength="80"></div><div class="check"><input id="slotRandom" type="checkbox" checked><span>RANDOM 4を作る</span></div></div></div>
<div class="muted small">≡をドラッグして並べ替え。タッチ操作では▲▼も使えます。</div><div id="savedSlots" class="saved-slots"></div>
<div class="restart-note" id="restartNote"></div></section>

<section class="card compact-card"><div class="card-title"><strong id="searchModeTitle">検索条件</strong><span id="searchModePill" class="mode-pill">NEW</span></div>
<div class="grid compact-grid">
<div class="wide"><label for="table">難易度表</label><select id="table"></select></div>
<div class="wide"><label>レベル範囲</label><div class="range"><select id="levelMin"></select><span>～</span><select id="levelMax"></select></div></div>
<div><label for="attr">譜面傾向</label><select id="attr"><option value="none">指定なし</option></select></div><div class="check"><input id="secondary" type="checkbox" checked><span>第二属性も対象</span></div>
<div class="wide"><label>grid BPM</label><div class="range"><input id="bpmMin" type="number" placeholder="下限なし"><span>～</span><input id="bpmMax" type="number" placeholder="上限なし"></div></div>
</div>
<details class="compact-details"><summary>プレイ状況</summary><div class="details-body grid compact-grid"><div><label for="lamp">ランプ</label><select id="lamp"></select></div><div><label for="lastPlayDays">最終プレイから（n日以上）</label><input id="lastPlayDays" type="number" min="0" max="36500" step="1" placeholder="指定なし"></div></div></details>
<details class="compact-details"><summary>詳細条件・乱打細分類</summary><div class="details-body grid compact-grid">
<div class="wide randa-box" id="randaBox"><div class="randa-grid"><div><label for="randaSpeed">乱打速度帯</label><select id="randaSpeed"><option value="any">指定なし</option><option value="mid">中速乱打 (&lt;195)</option><option value="high">高速乱打 (≥195)</option></select></div><div><label for="randaShape">配置形状</label><select id="randaShape"><option value="any">指定なし</option><option value="33">3-3</option><option value="42">4-2系</option><option value="51">5-1系</option></select></div><div><label for="randaShapeMin">最低出現率（%）</label><input id="randaShapeMin" type="number" min="0" max="100" step="1" placeholder="指定なし"></div></div></div>
<div><label for="otherAttrMax">他の主属性 最大許容度（%）</label><input id="otherAttrMax" type="number" min="0" max="100" step="1" placeholder="指定なし"><div class="muted small" style="margin-top:4px">腕ガチ / 指ガチ / 乱打 / ディレイの4属性単位。中速・高速・3-3等の乱打詳細は同じ乱打として扱います。</div></div>
<div><label for="densityMode">平均密度順位</label><select id="densityMode"><option value="any">指定なし</option><option value="top">上位</option><option value="bottom">下位</option></select></div><div><label for="densityPercent">割合（%）</label><input id="densityPercent" type="number" min="0.1" max="100" step="0.1" value="25"></div>
</div></details>
<div class="actions search-actions"><button id="reset">条件を初期化</button><button id="search" class="primary">候補を検索</button></div><div id="applyGuide" class="apply-guide new"><strong>beatorajaへの反映</strong><div id="applyGuideText">下の「この検索結果をフォルダーとして保存」で追加します。新しいフォルダーを表示するにはbeatorajaを再起動してください。</div></div><div class="search-count-block"><span class="count" id="count">—</span><span>譜面</span><span class="muted" id="shown"></span></div><div class="muted small search-count-note" id="hint"></div><div id="message"></div></section>
</div><div id="searchResultsPane" class="search-results-pane">
<section class="card compact-card result-tools"><div class="card-title"><strong>検索結果</strong><span class="muted small">結果だけスクロール</span></div><div class="sort-inline"><select id="sortKey"><option value="level">難易度表レベル</option><option value="effective_bpm">実質BPM</option><option value="trend">指定傾向の強さ</option><option value="density">平均密度</option><option value="minbp">BP</option><option value="last_play">最終プレイ</option><option value="title">曲名</option></select><select id="sortDir"><option value="asc">昇順</option><option value="desc">降順</option></select></div></section>
<section class="results" id="results"></section>
</div></div>
</div>

<div id="nextPanel" class="tab-panel hidden">
<section class="card compact-card"><div class="card-title"><strong>NEXT設定</strong><span class="muted small">更新後はbeatoraja再起動</span></div>
<p class="muted next-help">最近の成功から「再現・1軸拡張・隣接技能」の3方向を推薦します。既存の難度換算を使い、使用中の難易度表を横断して探します。</p>
<div class="grid compact-grid three"><div><label for="nextDays">最近何日</label><input id="nextDays" type="number" min="1" max="365" value="14"></div><div><label for="nextMaxSources">起点数 / 種別</label><input id="nextMaxSources" type="number" min="1" max="50" value="24"></div><div><label for="nextCandidates">推薦上限 / 起点</label><input id="nextCandidates" type="number" min="1" max="30" value="8"></div></div>
<div class="grid compact-grid" style="margin-top:7px"><div><label for="nextSelectionPolicy">推薦モード</label><select id="nextSelectionPolicy"><option value="fill">候補を広く表示</option><option value="quality">品質を優先</option></select><div class="muted small" style="margin-top:4px">候補を広く表示：条件内から上限まで広めに表示 / 品質を優先：適合度が一定以上の候補だけ表示</div></div></div>
<div class="grid compact-grid" style="margin-top:7px"><div><label for="nextSourceSort">起点の並び</label><select id="nextSourceSort"><option value="recent">更新が新しい順</option><option value="level_asc">レベル低→高</option><option value="level_desc">レベル高→低</option></select></div></div>
<div class="actions" style="margin-top:9px"><button id="nextRefresh" class="primary">NEXTを更新</button></div><div id="nextMessage" class="small muted"></div></section>
<div class="next-columns">
<section class="card compact-card next-column"><div class="card-title"><strong>NEXT EASY</strong><span class="muted small">EASY / NORMAL CLEARへの初到達も対象</span></div><div class="next-bulk"><button id="nextEasyAll">表示中を全選択</button><button id="nextEasyExclude">選択したものを外す</button></div><div id="nextEasySources" class="next-list"></div></section>
<section class="card compact-card next-column"><div class="card-title"><strong>NEXT HARD</strong><span class="muted small">HARD以上への初到達 / 候補: NORMAL CLEAR以下</span></div><div class="next-bulk"><button id="nextHardAll">表示中を全選択</button><button id="nextHardExclude">選択したものを外す</button></div><div id="nextHardSources" class="next-list"></div></section>
</div>
<div class="next-excluded-heading"><strong>NEXTから外したもの</strong><span class="muted small">推薦内容と理由は保持</span></div>
<div class="next-columns">
<section class="card compact-card next-column"><div class="card-title"><strong>除外済み EASY</strong><span class="muted small">NEXT EASYから外した起点</span></div><div class="next-bulk"><button id="nextExcludedEasyAll">表示中を全選択</button><button id="nextExcludedEasyRestore">選択したものを戻す</button></div><div id="nextExcludedEasySources" class="next-list"></div></section>
<section class="card compact-card next-column"><div class="card-title"><strong>除外済み HARD</strong><span class="muted small">NEXT HARDから外した起点</span></div><div class="next-bulk"><button id="nextExcludedHardAll">表示中を全選択</button><button id="nextExcludedHardRestore">選択したものを戻す</button></div><div id="nextExcludedHardSources" class="next-list"></div></section>
</div>
</div>
</main>
<footer id="searchFooter"><button id="saveSearch" class="apply">この検索結果をフォルダーとして保存</button><button id="finishEdit" class="primary hidden">保存して終了</button></footer>
<dialog id="saveSearchDialog"><h2>検索結果を保存</h2><div><label for="saveSearchName">フォルダー名</label><input id="saveSearchName" type="text" maxlength="80"></div><div class="check"><input id="saveSearchRandom" type="checkbox" checked><span>RANDOM 4を作る</span></div><div class="actions" style="margin-top:10px"><button id="saveSearchCancel">キャンセル</button><button id="saveSearchConfirm" class="primary">保存</button></div></dialog>
<dialog id="memoDialog"><h2 id="memoTitle">メモ</h2><textarea id="memoText"></textarea><div class="actions" style="margin-top:10px"><button id="memoCancel">キャンセル</button><button id="memoSave" class="primary">保存</button></div></dialog>
<script>
const $=id=>document.getElementById(id);let options=null,slots=[],editingSlotId=null,lastResult=null,memoSha='',timer=null,nextState=null,dragSlotId=null;const nextSelectedActive=new Set(),nextSelectedExcluded=new Set();
async function api(path,method='GET',body=null){const res=await fetch(path,{method,headers:{'Content-Type':'application/json'},body:body?JSON.stringify(body):null});const data=await res.json().catch(()=>({error:'応答を読み取れません'}));if(!res.ok)throw new Error(data.error||'処理に失敗しました');return data}
function msg(text,kind=''){const el=$('message');el.textContent=text;el.className=kind}
function nextMsg(text,kind=''){const el=$('nextMessage');el.textContent=text;el.className='small '+(kind||'muted')}
function layoutSearchWorkspace(resetTop=false){const workspace=$('searchWorkspace');if(!workspace)return;const desktop=window.innerWidth>=1000&&!$('searchPanel').classList.contains('hidden');document.body.classList.toggle('search-layout-active',desktop);if(!desktop){workspace.style.removeProperty('--search-workspace-height');workspace.style.removeProperty('height');return}if(resetTop)window.scrollTo(0,0);const footer=$('searchFooter');const footerHeight=footer&&!footer.classList.contains('hidden')?footer.getBoundingClientRect().height:0;const top=Math.max(0,workspace.getBoundingClientRect().top);const available=Math.max(260,window.innerHeight-top-footerHeight-8);workspace.style.setProperty('--search-workspace-height',available+'px');workspace.style.height=available+'px';if(resetTop){$('searchControls').scrollTop=0;$('searchResultsPane').scrollTop=0}}
function setTab(name){const isNext=name==='next';$('searchPanel').classList.toggle('hidden',isNext);$('nextPanel').classList.toggle('hidden',!isNext);$('searchFooter').classList.toggle('hidden',isNext);$('tabSearch').classList.toggle('active',!isNext);$('tabNext').classList.toggle('active',isNext);layoutSearchWorkspace(!isNext);if(isNext)loadNext()}
function nextReasonText(rec){const r=rec.reason||{};if(r.mode==='expand'){const label=r.axis_label||'負荷';let delta='';if(r.axis==='grid_bpm')delta=`BPM ${Math.round(Number(r.before||0))}→${Math.round(Number(r.after||0))}`;else if(r.axis==='difficulty')delta=`難度 ${Number(r.before||0).toFixed(1)}→${Number(r.after||0).toFixed(1)}`;else if(['chord_ge3','micro_rate','subgrid_rate','randa_33_rate','randa_42_rate','randa_51_rate'].includes(r.axis))delta=`${label} ${Math.round(Number(r.before||0)*100)}→${Math.round(Number(r.after||0)*100)}%`;else delta=`${label} ${Number(r.before||0).toFixed(1)}→${Number(r.after||0).toFixed(1)}`;return delta}if(r.mode==='adjacent')return (r.edge||'隣接技能')+'の橋渡し';return 'ほぼ同条件'}
async function sendNextFeedback(kind,sourceSha,targetSha,value){try{const data=await api('/api/next','POST',{action:'feedback',kind,source_sha256:sourceSha,target_sha256:targetSha,feedback:value});renderNext(data);nextMsg(value>0?'「合う」と記録しました。次回NEXT更新から順位へ弱く反映します。':value<0?'「ずれてる」と記録しました。次回NEXT更新から順位へ弱く反映します。':'評価を解除しました。','ok')}catch(e){nextMsg(e.message,'error')}}
function nextRecommendationNode(rec,kind,sourceSha){const div=document.createElement('div');div.className='next-rec';const title=document.createElement('div');title.className='next-rec-title';title.textContent=(rec.reason?.target_level?rec.reason.target_level+'・':'')+(rec.target_title||'無題')+(rec.target_subtitle?' ['+rec.target_subtitle+']':'');div.appendChild(title);const meta=document.createElement('div');meta.className='next-rec-meta';const badge=document.createElement('span');badge.className='next-mode '+(rec.mode||'');badge.textContent=rec.reason?.mode_label||rec.mode||'再現';meta.appendChild(badge);meta.appendChild(document.createTextNode(nextReasonText(rec)));const fb=document.createElement('span');fb.className='next-feedback';for(const [v,t] of [[1,'👍'],[-1,'👎']]){const b=document.createElement('button');b.textContent=t;if(Number(rec.feedback||0)===v)b.classList.add('active');b.onclick=()=>sendNextFeedback(kind,sourceSha,rec.target_sha256,Number(rec.feedback||0)===v?0:v);fb.appendChild(b)}meta.appendChild(fb);div.appendChild(meta);return div}
function nextKey(item){return String(item.kind||'')+':'+String(item.sha256||item.source_sha256||'').toLowerCase()}
function nextSourceNode(item,generated,excludedList=false){const div=document.createElement('div');const excluded=!!item.excluded||excludedList;div.className='next-source'+(excluded?' excluded':'');const key=nextKey(item);const selectedSet=excludedList?nextSelectedExcluded:nextSelectedActive;const check=document.createElement('input');check.type='checkbox';check.className='next-source-check';check.checked=selectedSet.has(key);check.onchange=()=>{if(check.checked)selectedSet.add(key);else selectedSet.delete(key)};div.appendChild(check);const body=document.createElement('div');const title=document.createElement('div');title.className='next-source-title';title.textContent=item.folder_name||((item.level_label||item.level_text||'')+'・'+(item.attr_label||'')+'・'+(item.title||''));if(generated?.warmup_flag){const b=document.createElement('span');b.className='next-badge';b.textContent='アップ候補';title.appendChild(b)}body.appendChild(title);const meta=document.createElement('div');meta.className='next-source-meta';let extra='';if(generated){const m=Number(generated.mastery||0);extra=` / 余裕度 ${m>.65?'高':m<.35?'低':'中'}`;if(Number(generated.support_count||1)>1)extra+=` / 他${Number(generated.support_count)-1}譜面も根拠`}let dateText=item.date_text||'';if(!dateText&&Number(item.source_date||0)>0){const d=new Date(Number(item.source_date)*1000);dateText=`${String(d.getMonth()+1).padStart(2,'0')}/${String(d.getDate()).padStart(2,'0')} ${String(d.getHours()).padStart(2,'0')}:${String(d.getMinutes()).padStart(2,'0')}`}const recCount=Number(item.recommendation_count??generated?.recommendation_count??0);meta.textContent=dateText+' / 推薦 '+recCount+'件'+extra;if(recCount===0&&generated?.source_reason?.zero_reason==='no_valid_candidate')meta.textContent+=' / 条件を満たす候補なし';else if(recCount===0&&generated?.source_reason?.zero_reason==='below_quality_floor')meta.textContent+=' / 品質基準を満たす候補なし';body.appendChild(meta);div.appendChild(body);const btn=document.createElement('button');btn.textContent=excluded?'戻す':'NEXTから外す';btn.onclick=()=>toggleNextSource({...item,sha256:item.sha256||item.source_sha256},!excluded);div.appendChild(btn);if(generated?.recommendations?.length){const details=document.createElement('details');details.className='next-recs';const summary=document.createElement('summary');summary.textContent='推薦内容と理由を見る';details.appendChild(summary);for(const rec of generated.recommendations)details.appendChild(nextRecommendationNode(rec,item.kind,generated.source_sha256));div.appendChild(details)}return div}
function sortNextSources(items){const mode=$('nextSourceSort')?.value||'recent';const rows=[...items];const recentCmp=(a,b)=>Number(b.source_date||0)-Number(a.source_date||0)||String(a.title||'').localeCompare(String(b.title||''),'ja');if(mode==='recent')return rows.sort(recentCmp);const direction=mode==='level_desc'?-1:1;return rows.sort((a,b)=>{const av=Number(a.difficulty_value),bv=Number(b.difficulty_value),aok=Number.isFinite(av),bok=Number.isFinite(bv);if(aok&&bok&&Math.abs(av-bv)>1e-9)return direction*(av-bv);if(aok!==bok)return aok?-1:1;return recentCmp(a,b)})}
function generatedMap(data){return new Map((data.generated||[]).map(x=>[x.kind+':'+String(x.source_sha256||'').toLowerCase(),x]))}
function appendNextTrendGroups(root,items,excludedList=false){const trendOrder=['腕ガチ','指ガチ','中速乱打','高速乱打','ディレイ','その他'];const groups=new Map();for(const item of items){const trend=String(item.trend_group||item.attr_label||'その他');if(!groups.has(trend))groups.set(trend,[]);groups.get(trend).push(item)}const ordered=[...trendOrder.filter(x=>groups.has(x)),...[...groups.keys()].filter(x=>!trendOrder.includes(x)).sort((a,b)=>a.localeCompare(b,'ja'))];for(const trend of ordered){const h=document.createElement('div');h.className='next-subheading';h.textContent=trend;root.appendChild(h);for(const item of sortNextSources(groups.get(trend)||[]))root.appendChild(nextSourceNode(item,item,excludedList))}}
function renderNext(data){nextState=data;const cfg=data.config||{};$('nextDays').value=cfg.recent_days??14;$('nextMaxSources').value=cfg.max_sources??24;$('nextCandidates').value=Math.min(30,cfg.candidates_per_source??8);$('nextSelectionPolicy').value=cfg.selection_policy||'fill';for(const [kind,id] of [['easy','nextEasySources'],['hard','nextHardSources']]){const root=$(id);root.innerHTML='';const items=(data.generated||[]).filter(x=>x.kind===kind&&!x.excluded&&Number(x.recommendation_count||0)>0).map(x=>({...x,sha256:x.source_sha256,date_text:''}));if(!items.length){const e=document.createElement('div');e.className='empty-state';e.textContent=data.available===false?'score.db / scorelog.db を確認してください':'表示できるNEXT推薦はありません';root.appendChild(e)}else appendNextTrendGroups(root,items,false)}for(const [kind,id] of [['easy','nextExcludedEasySources'],['hard','nextExcludedHardSources']]){const root=$(id);root.innerHTML='';const rows=(data.generated||[]).filter(x=>x.excluded&&x.kind===kind).map(x=>({...x,sha256:x.source_sha256,date_text:'',excluded:true}));if(!rows.length){const e=document.createElement('div');e.className='empty-state';e.textContent=kind==='easy'?'NEXT EASYから外した起点はありません':'NEXT HARDから外した起点はありません';root.appendChild(e)}else appendNextTrendGroups(root,rows,true)}}
async function loadNext(){try{nextMsg('NEXT情報を読み込み中…');const data=await api('/api/next');renderNext(data);const mode=(data.config?.selection_policy||'fill')==='quality'?'品質を優先':'候補を広く表示';nextMsg(`NEXT v2：${mode} / 再現・拡張・隣接技能。除外済みは下の別リストで管理できます。`)}catch(e){nextMsg(e.message,'error')}}
async function refreshNext(){try{$('nextRefresh').disabled=true;nextMsg('NEXT v2を生成中…');const data=await api('/api/next','POST',{action:'refresh',recent_days:Number($('nextDays').value),max_sources:Number($('nextMaxSources').value),candidates_per_source:Number($('nextCandidates').value),selection_policy:$('nextSelectionPolicy').value});renderNext(data);const st=data.stats||{};const mc=st.mode_counts||{};nextMsg(`更新：EASY ${st.easy_sources||0}起点 / HARD ${st.hard_sources||0}起点 / 再現${mc.reproduce||0}・拡張${mc.expand||0}・隣接${mc.adjacent||0}。再起動後にフォルダー構成へ反映。`,'ok')}catch(e){nextMsg(e.message,'error')}finally{$('nextRefresh').disabled=false}}
async function toggleNextSource(item,excluded){try{nextMsg('NEXT起点を更新中…');const data=await api('/api/next','POST',{action:'exclude',kind:item.kind,sha256:item.sha256||item.source_sha256,excluded});nextSelectedActive.clear();nextSelectedExcluded.clear();renderNext(data);nextMsg(excluded?'NEXT起点から外しました。推薦内容は除外済み一覧に残ります。':'NEXT起点へ戻しました。beatoraja再起動後に反映されます。','ok')}catch(e){nextMsg(e.message,'error')}}
function visibleNextItems(kind,excluded){if(!nextState)return[];if(excluded)return(nextState.generated||[]).filter(x=>x.excluded&&(!kind||x.kind===kind)).map(x=>({kind:x.kind,sha256:x.source_sha256}));return(nextState.generated||[]).filter(x=>x.kind===kind&&!x.excluded&&Number(x.recommendation_count||0)>0).map(x=>({kind:x.kind,sha256:x.source_sha256}))}
function selectAllNext(kind,excluded){const set=excluded?nextSelectedExcluded:nextSelectedActive;for(const item of visibleNextItems(kind,excluded))set.add(nextKey(item));renderNext(nextState)}
async function bulkNextExcluded(excluded,kind=null){const set=excluded?nextSelectedActive:nextSelectedExcluded;const items=[];for(const key of set){const pos=key.indexOf(':');const k=key.slice(0,pos),sha=key.slice(pos+1);if(kind&&k!==kind)continue;items.push({kind:k,sha256:sha})}if(!items.length){nextMsg('対象を選択してください。','error');return}try{nextMsg(excluded?'選択した起点をまとめて外しています…':'選択した起点をまとめて戻しています…');const data=await api('/api/next','POST',{action:'exclude_many',items,excluded});nextSelectedActive.clear();nextSelectedExcluded.clear();renderNext(data);nextMsg(excluded?`${items.length}件をNEXTから外しました。`:`${items.length}件をNEXTへ戻しました。`,'ok')}catch(e){nextMsg(e.message,'error')}}
function fillSelect(el,items,valueKey,labelKey){el.innerHTML='';for(const item of items){const o=document.createElement('option');o.value=item[valueKey];o.textContent=item[labelKey];el.appendChild(o)}}
function editingSlot(){return slots.find(s=>Number(s.slot_id)===Number(editingSlotId))||null}
function slotConditionSummary(s){const c=s?.condition;if(!c)return `未反映 / ${Number(s?.materialized_count||0).toLocaleString()}譜面`;const table=options?.tables?.find(t=>t.table_id===c.table_id);const levels=table?.levels||[];const levelText=order=>levels.find(x=>Number(x.level_order)===Number(order))?.level_text??String(order);let text=`${table?.table_name||'難易度表'} / ${levelText(c.level_min_order)}～${levelText(c.level_max_order)}`;if(c.attr_enabled){const a=options?.attributes?.find(x=>Number(x.value)===Number(c.attr_code));text+=` / ${a?.label||'傾向指定'}`}text+=` / ${Number(s.materialized_count||0).toLocaleString()}譜面`;return text}
function renderSavedSlots(){const root=$('savedSlots');root.innerHTML='';$('savedSlotCount').textContent=`(${slots.length})`;if(!slots.length){const e=document.createElement('div');e.className='empty-state';e.textContent='保存した検索結果はありません';root.appendChild(e);syncSearchModeUI();return}for(const s of slots){const row=document.createElement('div');row.className='saved-slot'+(Number(s.slot_id)===Number(editingSlotId)?' editing':'');row.dataset.slotId=String(s.slot_id);const handle=document.createElement('div');handle.className='saved-slot-handle';handle.textContent='≡';handle.title='ドラッグして並べ替え';handle.draggable=true;handle.ondragstart=e=>{dragSlotId=Number(s.slot_id);row.classList.add('dragging');e.dataTransfer.effectAllowed='move';e.dataTransfer.setData('text/plain',String(s.slot_id))};handle.ondragend=()=>{dragSlotId=null;for(const el of root.querySelectorAll('.saved-slot'))el.classList.remove('dragging','drag-over')};row.ondragover=e=>{if(dragSlotId==null||dragSlotId===Number(s.slot_id))return;e.preventDefault();row.classList.add('drag-over')};row.ondragleave=()=>row.classList.remove('drag-over');row.ondrop=e=>{e.preventDefault();row.classList.remove('drag-over');if(dragSlotId==null||dragSlotId===Number(s.slot_id))return;const ids=slots.map(x=>Number(x.slot_id));const from=ids.indexOf(Number(dragSlotId));let to=ids.indexOf(Number(s.slot_id));if(from<0||to<0)return;const [moved]=ids.splice(from,1);if(e.clientY>row.getBoundingClientRect().top+row.getBoundingClientRect().height/2)to+=from<to?0:1;else if(from<to)to-=1;to=Math.max(0,Math.min(ids.length,to));ids.splice(to,0,moved);reorderSavedSlots(ids)};row.appendChild(handle);const body=document.createElement('div');const name=document.createElement('div');name.className='saved-slot-name';name.textContent=s.name;body.appendChild(name);const meta=document.createElement('div');meta.className='saved-slot-meta';meta.textContent=slotConditionSummary(s)+(s.random_course_enabled?' / RANDOM 4':'');body.appendChild(meta);row.appendChild(body);const actions=document.createElement('div');actions.className='saved-slot-actions';const edit=document.createElement('button');edit.textContent=Number(s.slot_id)===Number(editingSlotId)?'編集中':'編集';edit.onclick=()=>beginEditSlot(s.slot_id);actions.appendChild(edit);const copy=document.createElement('button');copy.textContent='複製';copy.onclick=()=>duplicateSavedSlot(s.slot_id);actions.appendChild(copy);const up=document.createElement('button');up.className='icon';up.textContent='▲';up.title='上へ';up.disabled=slots[0]===s;up.onclick=()=>moveSavedSlot(s.slot_id,-1);actions.appendChild(up);const down=document.createElement('button');down.className='icon';down.textContent='▼';down.title='下へ';down.disabled=slots[slots.length-1]===s;down.onclick=()=>moveSavedSlot(s.slot_id,1);actions.appendChild(down);const del=document.createElement('button');del.className='danger';del.textContent='削除';del.onclick=()=>deleteSavedSlot(s.slot_id);actions.appendChild(del);row.appendChild(actions);root.appendChild(row)}syncSearchModeUI()}
function syncSearchModeUI(){const s=editingSlot();const editing=!!s;$('searchModeTitle').textContent=editing?`検索条件：${s.name}`:'検索条件';$('searchModePill').textContent=editing?'EDIT':'NEW';$('searchModePill').className='mode-pill'+(editing?' edit':'');$('editSlotBox').classList.toggle('hidden',!editing);$('saveSearch').classList.toggle('hidden',editing);$('finishEdit').classList.toggle('hidden',!editing);$('reset').textContent=editing?'保存済み条件へ戻す':'条件を初期化';$('applyGuide').classList.toggle('new',!editing);if(editing){$('slotName').value=s.name;$('slotRandom').checked=!!s.random_course_enabled;$('applyGuideText').innerHTML='保存後フォルダーを開き直すと内容が更新されます。<br>(名前・並び・RANDOM 4の変更だけはbeatoraja再起動が必要です)'}else{$('applyGuideText').textContent='下の「この検索結果をフォルダーとして保存」で追加します。新しいフォルダーを表示するにはbeatorajaを再起動してください。'}requestAnimationFrame(()=>layoutSearchWorkspace(false))}
function startNewSearch(reset=true){editingSlotId=null;if(reset)setCondition(defaultCondition());renderSavedSlots();if(reset)search()}
function beginEditSlot(slotId){const s=slots.find(x=>Number(x.slot_id)===Number(slotId));if(!s)return;editingSlotId=Number(s.slot_id);setCondition(s.condition||defaultCondition());renderSavedSlots();search();msg(`「${s.name}」を編集中です。`,'ok')}
function selectedTable(){return options.tables.find(x=>x.table_id===$('table').value)}
function fillLevels(prefer=null){const table=selectedTable();const levels=table?table.levels:[];fillSelect($('levelMin'),levels,'level_order','level_text');fillSelect($('levelMax'),levels,'level_order','level_text');if(levels.length){$('levelMin').value=prefer?.level_min_order??levels[0].level_order;$('levelMax').value=prefer?.level_max_order??levels[levels.length-1].level_order}}
function defaultCondition(){const table=options.tables[0];const levels=table?.levels||[];return{table_id:table?.table_id||'',level_min_order:levels[0]?.level_order??0,level_max_order:levels[levels.length-1]?.level_order??0,attr_enabled:false,attr_code:0,include_secondary:true,bpm_min:null,bpm_max:null,lamp_value:'any',density_mode:'any',density_percent:null,last_play_days_min:null,other_attr_max:null,randa_speed:'any',randa_shape:'any',randa_shape_min:null}}
function readCondition(){const analysisReady=hasAnalysis(),attr=analysisReady?$('attr').value:'none',densityMode=analysisReady?$('densityMode').value:'any';return{slot_id:editingSlotId,table_id:$('table').value,level_min_order:Number($('levelMin').value),level_max_order:Number($('levelMax').value),attr_enabled:attr!=='none',attr_code:attr==='none'?0:Number(attr),include_secondary:$('secondary').checked,bpm_min:!analysisReady||$('bpmMin').value===''?null:Number($('bpmMin').value),bpm_max:!analysisReady||$('bpmMax').value===''?null:Number($('bpmMax').value),lamp_value:$('lamp').value,density_mode:densityMode,density_percent:densityMode==='any'?null:Number($('densityPercent').value),last_play_days_min:$('lastPlayDays').value===''?null:Number($('lastPlayDays').value),other_attr_max:!analysisReady||$('otherAttrMax').value===''?null:Number($('otherAttrMax').value),randa_speed:analysisReady?$('randaSpeed').value:'any',randa_shape:analysisReady?$('randaShape').value:'any',randa_shape_min:!analysisReady||$('randaShape').value==='any'||$('randaShapeMin').value===''?null:Number($('randaShapeMin').value),sort_key:$('sortKey').value,sort_desc:$('sortDir').value==='desc'}}
function setCondition(c){c=c||defaultCondition();if(!c.table_id&&options.tables[0])c.table_id=options.tables[0].table_id;$('table').value=c.table_id;fillLevels(c);$('attr').value=c.attr_enabled?String(c.attr_code):'none';$('secondary').checked=!!c.include_secondary;$('otherAttrMax').value=c.other_attr_max??'';$('bpmMin').value=c.bpm_min??'';$('bpmMax').value=c.bpm_max??'';$('lamp').value=c.lamp_value||'any';$('densityMode').value=c.density_mode||'any';$('densityPercent').value=c.density_percent??25;$('lastPlayDays').value=c.last_play_days_min??'';$('randaSpeed').value=c.randa_speed||'any';$('randaShape').value=c.randa_shape||'any';$('randaShapeMin').value=c.randa_shape_min??'';toggleDensity();updateSortAvailability()}
function toggleDensity(){$('densityPercent').disabled=$('densityMode').value==='any'}
const sortDirections={level:['低い→高い','高い→低い'],effective_bpm:['低い→高い','高い→低い'],trend:['弱い→強い','強い→弱い'],density:['低い→高い','高い→低い'],minbp:['少ない→多い','多い→少ない'],last_play:['古い→新しい','新しい→古い'],title:['A→Z','Z→A']};
function updateSortDirectionLabels(){const labels=sortDirections[$('sortKey').value]||['昇順','降順'],cur=$('sortDir').value||'asc';$('sortDir').innerHTML=`<option value="asc">${labels[0]}</option><option value="desc">${labels[1]}</option>`;$('sortDir').value=cur}
function hasAnalysis(){return Number(options?.analysis_count||0)>0}
function updateSortAvailability(){const analysisReady=hasAnalysis();if(!analysisReady){$('attr').value='none';$('bpmMin').value='';$('bpmMax').value='';$('densityMode').value='any';$('otherAttrMax').value='';$('randaSpeed').value='any';$('randaShape').value='any';$('randaShapeMin').value=''}const noAttr=!analysisReady||$('attr').value==='none',isRanda=analysisReady&&$('attr').value==='1';$('attr').disabled=!analysisReady;$('secondary').disabled=!analysisReady;for(const id of ['bpmMin','bpmMax','densityMode'])$(id).disabled=!analysisReady;$('densityPercent').disabled=!analysisReady||$('densityMode').value==='any';for(const key of ['effective_bpm','trend','density']){const option=[...$('sortKey').options].find(o=>o.value===key);if(option)option.disabled=!analysisReady||(key==='trend'&&noAttr)}if(!analysisReady&&['effective_bpm','trend','density'].includes($('sortKey').value))$('sortKey').value='level';if(noAttr&&$('sortKey').value==='trend')$('sortKey').value='level';$('otherAttrMax').disabled=noAttr;if(noAttr)$('otherAttrMax').value='';$('randaBox').classList.toggle('disabled',!isRanda);for(const id of ['randaSpeed','randaShape'])$(id).disabled=!isRanda;$('randaShapeMin').disabled=!isRanda||$('randaShape').value==='any';if(!isRanda){$('randaSpeed').value='any';$('randaShape').value='any';$('randaShapeMin').value=''}updateSortDirectionLabels()}
function chartNode(item){
  const analyzed=!!item.analysis_available;
  const div=document.createElement('article');div.className='chart';div.title='ランプ: '+(item.clear_label||'NO PLAY');
  const lamp=document.createElement('span');lamp.className='lamp-strip lamp-'+Number(item.clear||0);lamp.setAttribute('aria-label','ランプ '+(item.clear_label||'NO PLAY'));div.appendChild(lamp);
  const head=document.createElement('div');head.className='chart-head';
  const title=document.createElement('div');title.className='chart-title';title.textContent=(item.title||'無題')+(item.subtitle?' ['+item.subtitle+']':'');head.appendChild(title);
  const memo=document.createElement('button');memo.className='memo-btn'+(item.memo?' has-memo':'');memo.setAttribute('aria-label',item.memo?'メモを編集':'メモを書く');memo.title=item.memo?'メモを編集':'メモを書く';memo.innerHTML='<svg viewBox="0 0 24 24" aria-hidden="true"><path d="M4 20h4l11-11a2.8 2.8 0 0 0-4-4L4 16v4Z"></path><path d="m13.5 6.5 4 4"></path></svg>';memo.onclick=()=>openMemo(item);head.appendChild(memo);div.appendChild(head);
  const sub=document.createElement('div');sub.className='chart-sub';
  const membership=item.membership_text||item.level_text||'所属不明';
  const minBpm=Number(item.minbpm||0),maxBpm=Number(item.maxbpm||0);
  const displayBpm=minBpm>0&&maxBpm>0?(minBpm===maxBpm?String(maxBpm):(String(minBpm)+'-'+String(maxBpm))):(maxBpm>0?String(maxBpm):(minBpm>0?String(minBpm):'—'));
  const bpmText='BPM '+displayBpm+(analyzed&&item.grid_bpm!=null?'('+Number(item.grid_bpm).toFixed(1)+')':'');
  const addMeta=(text,cls='')=>{const span=document.createElement('span');span.className='chart-meta-item'+(cls?(' '+cls):'');span.textContent=text;sub.appendChild(span)};
  addMeta(membership,'chart-meta-memberships');addMeta(bpmText);if(item.artist)addMeta(item.artist);div.appendChild(sub);
  const bottom=document.createElement('div');bottom.className='chart-bottom';
  if(analyzed){
    const trend=document.createElement('div');trend.className='trend-block';
    const caption=document.createElement('div');caption.className='trend-caption';caption.textContent=item.attr_label+(item.attr2_label?' / 第2: '+item.attr2_label:'');trend.appendChild(caption);
    const gauges=document.createElement('div');gauges.className='trend-gauges';const scores=item.trend_scores||{};const randaHigh=Number(item.grid_bpm||0)>=195;
    const addGauge=(key,label,code,opt={})=>{const primaryMatch=Number(item.attr||0)===code&&(code!==1||randaHigh===!!opt.high);const secondaryMatch=Number(item.attr2||0)===code&&(code!==1||randaHigh===!!opt.high);const g=document.createElement('div');g.className='trend-gauge'+(opt.detail?' randa-detail':'')+(primaryMatch?' is-primary':'')+(secondaryMatch?' is-secondary':'');const track=document.createElement('div');track.className='trend-track';const fill=document.createElement('div');fill.className='trend-fill';const score=Math.max(0,Math.min(1,Number(scores[key]||0)));fill.style.height=Math.max(1,Math.round(score*22))+'px';track.title=label+' '+Math.round(score*100)+'%';track.appendChild(fill);g.appendChild(track);const lab=document.createElement('span');lab.className='trend-label';lab.textContent=label;g.appendChild(lab);gauges.appendChild(g)};
    const sep=()=>{const e=document.createElement('span');e.className='trend-sep';gauges.appendChild(e)};
    addGauge('ude','腕',2);addGauge('yubi','指',3);sep();addGauge('mid_randa','中',1,{high:false});addGauge('mid_33','33',1,{detail:true,high:false});addGauge('mid_42','42',1,{detail:true,high:false});addGauge('mid_51','51',1,{detail:true,high:false});sep();addGauge('high_randa','高',1,{high:true});addGauge('high_33','33',1,{detail:true,high:true});addGauge('high_42','42',1,{detail:true,high:true});addGauge('high_51','51',1,{detail:true,high:true});sep();addGauge('delay','遅',4);
    trend.appendChild(gauges);bottom.appendChild(trend);
  }
  const stats=document.createElement('div');stats.className='chart-stats';
  const statTexts=[];if(analyzed)statTexts.push(item.avg_density!=null?('密 '+Number(item.avg_density).toFixed(2)):'密 —');statTexts.push(item.minbp!=null?('BP '+item.minbp):'BP —','PLAY '+Number(item.playcount||0),item.last_play_days!=null?('最終 '+item.last_play_days+'日前'):'最終 —');
  for(const text of statTexts){const st=document.createElement('span');st.className='chart-stat';st.textContent=text;stats.appendChild(st)}
  bottom.appendChild(stats);div.appendChild(bottom);return div
}
function render(data){lastResult=data;$('count').textContent=Number(data.total||0).toLocaleString();$('shown').textContent=data.total>data.shown?'（先頭'+data.shown+'件を表示）':'';$('hint').textContent=data.total?'':'条件に一致する譜面はありません。';const root=$('results');root.innerHTML='';for(const item of data.items)root.appendChild(chartNode(item))}
async function search(){if(!options?.tables?.length)return;const condition=readCondition();msg('検索中…');$('search').disabled=true;try{const data=await api('/api/search','POST',condition);render(data);msg(data.analysis_available?'候補を更新しました':'解析前のため、解析データを使わず候補を更新しました','ok')}catch(e){msg(e.message,'error')}finally{$('search').disabled=false}}
function schedule(){clearTimeout(timer);timer=setTimeout(()=>search(),320)}
async function mutateSlot(body){try{const data=await api('/api/slot','POST',body);slots=data.slots||slots;if(editingSlotId!=null&&!slots.some(s=>Number(s.slot_id)===Number(editingSlotId)))editingSlotId=null;renderSavedSlots();$('restartNote').textContent='フォルダー構成を変更しました。beatoraja再起動後に名前・並び・RANDOM 4へ反映されます。';return data}catch(e){msg(e.message,'error');return null}}
async function saveAndFinishEdit(){const s=editingSlot();if(!s)return;const name=$('slotName').value.trim();if(!name){msg('フォルダー名を入力してください','error');return}clearTimeout(timer);timer=null;const randomEnabled=$('slotRandom').checked;const structureChanged=name!==s.name||randomEnabled!==!!s.random_course_enabled;const condition=readCondition();$('finishEdit').disabled=true;try{await api('/api/apply','POST',{...condition,slot_id:s.slot_id});const data=await api('/api/slot','POST',{action:'update',slot_id:s.slot_id,name,random_course_enabled:randomEnabled});slots=data.slots||slots;editingSlotId=null;setCondition(defaultCondition());renderSavedSlots();await search();$('restartNote').textContent=structureChanged?'名前・RANDOM 4の変更はbeatoraja再起動後に反映されます。':'';msg(`「${name}」を保存しました。`,'ok')}catch(e){msg(e.message,'error')}finally{$('finishEdit').disabled=false}}
function suggestedSlotName(){const used=new Set(slots.map(s=>String(s.name||'').toLowerCase()));let n=1;while(used.has(`検索結果 ${n}`.toLowerCase()))n++;return `検索結果 ${n}`}
function openSaveSearchDialog(){$('saveSearchName').value=suggestedSlotName();$('saveSearchRandom').checked=true;$('saveSearchDialog').showModal();setTimeout(()=>$('saveSearchName').select(),0)}
async function confirmSaveSearch(){const name=$('saveSearchName').value.trim();if(!name){msg('フォルダー名を入力してください','error');return}const condition=readCondition();$('saveSearchConfirm').disabled=true;let createdId=null;try{const created=await api('/api/slot','POST',{action:'create',name,random_course_enabled:$('saveSearchRandom').checked});slots=created.slots||slots;createdId=Number(created.slot?.slot_id);renderSavedSlots();const applied=await api('/api/apply','POST',{...condition,slot_id:createdId});const slot=slots.find(s=>Number(s.slot_id)===createdId);if(slot){slot.condition=applied.condition;slot.active=true;slot.materialized_count=applied.materialized_count}renderSavedSlots();$('saveSearchDialog').close();$('restartNote').textContent='検索フォルダーへ現在の検索結果を保存しました。新しいフォルダーを表示するにはbeatorajaを再起動してください。';msg(`「${name}」を保存しました。`,'ok')}catch(e){if(createdId!=null){try{const cleanup=await api('/api/slot','POST',{action:'delete',slot_id:createdId});slots=cleanup.slots||slots;renderSavedSlots()}catch(_){}}msg(e.message,'error')}finally{$('saveSearchConfirm').disabled=false}}
async function duplicateSavedSlot(slotId){const s=slots.find(x=>Number(x.slot_id)===Number(slotId));if(!s)return;const name=prompt('複製後のフォルダー名',s.name+' コピー');if(name===null)return;const data=await mutateSlot({action:'create',clone_slot_id:s.slot_id,name,random_course_enabled:s.random_course_enabled});if(data)msg(`「${s.name}」を複製しました`,'ok')}
async function deleteSavedSlot(slotId){const s=slots.find(x=>Number(x.slot_id)===Number(slotId));if(!s||!confirm(`「${s.name}」を削除しますか？`))return;const wasEditing=Number(editingSlotId)===Number(slotId);const data=await mutateSlot({action:'delete',slot_id:s.slot_id});if(data){if(wasEditing)startNewSearch(true);msg('検索フォルダーを削除しました','ok')}}
async function reorderSavedSlots(ids){const data=await mutateSlot({action:'reorder',slot_ids:ids});if(data)msg('保存フォルダーの並び順を変更しました','ok')}
async function moveSavedSlot(slotId,direction){const ids=slots.map(s=>Number(s.slot_id));const index=ids.indexOf(Number(slotId)),target=index+Number(direction);if(index<0||target<0||target>=ids.length)return;[ids[index],ids[target]]=[ids[target],ids[index]];await reorderSavedSlots(ids)}
function openMemo(item){memoSha=item.sha256;$('memoTitle').textContent=(item.title||'無題')+(item.subtitle?' ['+item.subtitle+']':'');$('memoText').value=item.memo||'';$('memoDialog').showModal()}
async function saveMemo(){try{const data=await api('/api/note','POST',{sha256:memoSha,memo:$('memoText').value});if(lastResult){const item=lastResult.items.find(x=>x.sha256===memoSha);if(item)item.memo=data.memo;render(lastResult)}$('memoDialog').close();msg('メモを保存しました','ok')}catch(e){msg(e.message,'error')}}
async function init(){try{options=await api('/api/options');slots=options.slots||[];fillSelect($('table'),options.tables,'table_id','table_name');for(const a of options.attributes){const o=document.createElement('option');o.value=a.value;o.textContent=a.label;$('attr').appendChild(o)}fillSelect($('lamp'),options.lamps,'value','label');editingSlotId=null;renderSavedSlots();setCondition(defaultCondition());await search()}catch(e){msg(e.message,'error')}}
$('tabSearch').onclick=()=>setTab('search');$('tabNext').onclick=()=>setTab('next');$('nextRefresh').onclick=refreshNext;const savedNextSort=localStorage.getItem('orajaNextSourceSort');if(savedNextSort&&[...$('nextSourceSort').options].some(o=>o.value===savedNextSort))$('nextSourceSort').value=savedNextSort;$('nextSourceSort').onchange=()=>{localStorage.setItem('orajaNextSourceSort',$('nextSourceSort').value);if(nextState)renderNext(nextState)};$('nextEasyAll').onclick=()=>selectAllNext('easy',false);$('nextHardAll').onclick=()=>selectAllNext('hard',false);$('nextExcludedEasyAll').onclick=()=>selectAllNext('easy',true);$('nextExcludedHardAll').onclick=()=>selectAllNext('hard',true);$('nextEasyExclude').onclick=()=>bulkNextExcluded(true,'easy');$('nextHardExclude').onclick=()=>bulkNextExcluded(true,'hard');$('nextExcludedEasyRestore').onclick=()=>bulkNextExcluded(false,'easy');$('nextExcludedHardRestore').onclick=()=>bulkNextExcluded(false,'hard');
$('saveSearch').onclick=openSaveSearchDialog;$('finishEdit').onclick=saveAndFinishEdit;$('saveSearchCancel').onclick=()=>$('saveSearchDialog').close();$('saveSearchConfirm').onclick=confirmSaveSearch;
$('table').addEventListener('change',()=>{fillLevels();schedule()});$('densityMode').addEventListener('change',()=>{toggleDensity();schedule()});$('attr').addEventListener('change',()=>{updateSortAvailability();schedule()});$('randaShape').addEventListener('change',()=>{updateSortAvailability();schedule()});$('sortKey').addEventListener('change',()=>{updateSortDirectionLabels();schedule()});$('sortDir').addEventListener('change',()=>schedule());for(const id of ['levelMin','levelMax','secondary','bpmMin','bpmMax','lamp','densityPercent','lastPlayDays','otherAttrMax','randaSpeed','randaShapeMin'])$(id).addEventListener('change',()=>schedule());$('search').onclick=()=>search();$('reset').onclick=()=>{const s=editingSlot();setCondition(s?.condition||defaultCondition());search()};$('memoCancel').onclick=()=>$('memoDialog').close();$('memoSave').onclick=saveMemo;window.addEventListener('resize',()=>layoutSearchWorkspace(false));window.addEventListener('orientationchange',()=>setTimeout(()=>layoutSearchWorkspace(true),80));init().then(()=>requestAnimationFrame(()=>layoutSearchWorkspace(true)));
</script></body></html>'''

class DynamicSelectorService:
    def __init__(
        self,
        env: EnvironmentPaths,
        tables: Iterable[TableInfo],
        note_db: Path,
        *,
        enabled_table_ids: Iterable[str] | None = None,
        host: str = "0.0.0.0",
        port: int = DEFAULT_PORT,
        run_mode: str = "embedded",
    ) -> None:
        self.env = env
        self.tables = list(tables)
        self.enabled_table_ids = {str(x) for x in (enabled_table_ids or []) if str(x)}
        self.note_db = note_db
        self.host = host
        self.port = int(port)
        self.run_mode = str(run_mode or "embedded")
        self.server: ThreadingHTTPServer | None = None
        self.thread: threading.Thread | None = None
        self.sync_stats: dict[str, int] = {}
        self.next_stats: dict[str, Any] = {}
        self.folder_backup: Path | None = None

    @property
    def running(self) -> bool:
        return self.server is not None and self.thread is not None and self.thread.is_alive()

    def set_enabled_table_ids(self, table_ids: Iterable[str]) -> None:
        self.enabled_table_ids = {str(x) for x in table_ids if str(x)}

    def enabled_table_id_order(self) -> list[str]:
        return [table.table_id for table in self.tables if table.table_id in self.enabled_table_ids]

    def refresh_folder_structure(self) -> None:
        backup = install_dynamic_folder(self.env.default_json, self.env.song_db)
        if backup is not None:
            self.folder_backup = backup

    @property
    def local_url(self) -> str:
        return f"http://127.0.0.1:{self.port}/"

    @property
    def lan_url(self) -> str:
        return f"http://{_local_ipv4()}:{self.port}/"

    def start(self) -> dict[str, Any]:
        if self.running:
            return self.info()
        ensure_dynamic_schema(self.env.song_db, self.note_db)
        self.sync_stats = sync_dynamic_membership(self.env.song_db, self.tables)
        # NEXTは前回セッションのクリア更新から次回用メニューを作るため、起動時にも更新する。
        # score/scorelogが未設定でも動的検索本体は使えるよう、NEXTだけ失敗を分離する。
        try:
            self.next_stats = refresh_next_recommendations(
                self.env, self.enabled_table_id_order()
            )
        except Exception as exc:
            self.next_stats = {"error": f"{type(exc).__name__}: {exc}"}
        self.folder_backup = install_dynamic_folder(self.env.default_json, self.env.song_db)
        service = self

        class Handler(BaseHTTPRequestHandler):
            server_version = f"oraja-constellator/{APP_VERSION}"

            def log_message(self, _format: str, *_args: Any) -> None:
                return

            def _json(self, payload: dict[str, Any], status: int = 200) -> None:
                raw = json.dumps(payload, ensure_ascii=False).encode("utf-8")
                self.send_response(status)
                self.send_header("Content-Type", "application/json; charset=utf-8")
                self.send_header("Content-Length", str(len(raw)))
                self.send_header("Cache-Control", "no-store, no-cache, must-revalidate, max-age=0")
                self.send_header("Pragma", "no-cache")
                self.send_header("Expires", "0")
                self.end_headers()
                self.wfile.write(raw)

            def _read_json(self) -> dict[str, Any]:
                try:
                    length = min(int(self.headers.get("Content-Length", "0") or 0), 65536)
                except ValueError:
                    length = 0
                raw = self.rfile.read(length)
                value = json.loads(raw.decode("utf-8") or "{}")
                if not isinstance(value, dict):
                    raise DynamicSelectorError("JSONオブジェクトを送信してください")
                return value

            def _error(self, exc: Exception, status: int = 400) -> None:
                self._json({"error": str(exc)}, status)

            def do_GET(self) -> None:  # noqa: N802
                parsed = urllib.parse.urlparse(self.path)
                if parsed.path in {"/", "/index.html"}:
                    raw = HTML_APP.replace("__APP_VERSION__", APP_VERSION).encode("utf-8")
                    self.send_response(HTTPStatus.OK)
                    self.send_header("Content-Type", "text/html; charset=utf-8")
                    self.send_header("Content-Length", str(len(raw)))
                    self.send_header("Cache-Control", "no-store, no-cache, must-revalidate, max-age=0")
                    self.send_header("Pragma", "no-cache")
                    self.send_header("Expires", "0")
                    self.end_headers()
                    self.wfile.write(raw)
                    return
                try:
                    if parsed.path == "/api/options":
                        self._json(selector_options(service.env.song_db, service.enabled_table_ids))
                    elif parsed.path == "/api/next":
                        self._json(next_status(service.env, service.enabled_table_id_order()))
                    elif parsed.path == "/api/status":
                        self._json(service.info())
                    else:
                        self._error(DynamicSelectorError("ページが見つかりません"), 404)
                except Exception as exc:
                    self._error(exc, 500)

            def do_POST(self) -> None:  # noqa: N802
                parsed = urllib.parse.urlparse(self.path)
                request_id: str | None = None
                try:
                    if parsed.path == "/api/control/stop":
                        client = self.client_address[0] if self.client_address else ""
                        if client not in {"127.0.0.1", "::1"}:
                            raise DynamicSelectorError("停止操作はサーバーを実行しているPCからのみ行えます")
                        self._read_json()
                        self._json({"ok": True, "stopping": True, "pid": os.getpid(), "port": service.port})
                        threading.Thread(
                            target=service.stop,
                            name="oraja-constellator-stop",
                            daemon=True,
                        ).start()
                        return
                    if parsed.path == "/api/apply":
                        request_id = uuid.uuid4().hex[:12]
                        _append_debug_log("apply_request", {
                            "request_id": request_id,
                            "port": service.port,
                            "client": self.client_address[0] if self.client_address else "",
                        })
                    payload = self._read_json()
                    if parsed.path == "/api/search":
                        condition = SearchCondition.from_payload(payload)
                        if condition.table_id not in service.enabled_table_ids:
                            raise DynamicSelectorError("この難易度表は現在使用状態ではありません")
                        sort_key, sort_desc = _parse_sort(payload, condition)
                        search_result = query_candidates(
                            service.env, condition, service.note_db,
                            sort_key=sort_key, sort_desc=sort_desc,
                        )
                        _append_debug_log("search", {
                            "port": service.port,
                            "condition": condition.to_payload(),
                            "sort_key": sort_key,
                            "sort_desc": sort_desc,
                            "tool_total": int(search_result.get("total", 0)),
                            "returned": len(search_result.get("items", [])),
                        })
                        self._json(search_result)
                    elif parsed.path == "/api/apply":
                        condition = SearchCondition.from_payload(payload)
                        try:
                            slot_id = int(payload.get("slot_id") or 1)
                        except (TypeError, ValueError) as exc:
                            raise DynamicSelectorError("検索スロットが不正です") from exc
                        _append_debug_log("apply_condition_parsed", {
                            "request_id": request_id,
                            "port": service.port,
                            "slot_id": slot_id,
                            "condition": condition.to_payload(),
                        })
                        if condition.table_id not in service.enabled_table_ids:
                            raise DynamicSelectorError("この難易度表は現在使用状態ではありません")
                        # 反映前に同じ条件で検索できることを確認する。並び順はbeatoraja側の抽出条件には影響させない。
                        result = query_candidates(service.env, condition, service.note_db, limit=1)
                        # With no usable analysis rows, query_candidates removes
                        # analysis-only filters so the saved folder matches the
                        # basic search the user actually saw.
                        condition = SearchCondition.from_payload(result["condition"])
                        _append_debug_log("apply_search_checked", {
                            "request_id": request_id,
                            "port": service.port,
                            "tool_total": int(result.get("total", 0)),
                            "density_threshold": result.get("density_threshold"),
                        })
                        selected_entries = resolve_candidate_entries(
                            service.env,
                            condition,
                            density_threshold=result.get("density_threshold"),
                        )
                        materialized_count = apply_search_condition(
                            service.env.song_db,
                            condition,
                            slot_id=slot_id,
                            density_threshold=result.get("density_threshold"),
                            selected_entries=selected_entries,
                        )
                        _append_debug_log("apply_state_written", {
                            "request_id": request_id,
                            "port": service.port,
                            "song_db": str(service.env.song_db),
                            "slot_id": slot_id,
                            "materialized_count": materialized_count,
                        })
                        # 反映成功はここで確定。SONG COUNT診断は重い可能性があるため
                        # HTTP応答とは分離し、診断失敗や長時間化で反映ボタンを失敗扱いにしない。
                        _append_debug_log("apply_done", {
                            "request_id": request_id,
                            "port": service.port,
                            "slot_id": slot_id,
                            "condition": condition.to_payload(),
                            "density_threshold": result.get("density_threshold"),
                            "tool_total": int(result.get("total", 0)),
                            "materialized_count": materialized_count,
                        })

                        self._json({
                            "ok": True,
                            "total": result["total"],
                            "slot_id": slot_id,
                            "condition": condition.to_payload(),
                            "materialized_count": materialized_count,
                            "debug_request_id": request_id,
                            "app_version": APP_VERSION,
                        })
                    elif parsed.path == "/api/slot":
                        action = str(payload.get("action") or "").strip().lower()
                        if action == "create":
                            clone_id = payload.get("clone_slot_id")
                            slot = create_search_slot(
                                service.env.song_db,
                                name=payload.get("name"),
                                clone_slot_id=int(clone_id) if clone_id not in (None, "") else None,
                                random_course_enabled=bool(payload.get("random_course_enabled", True)),
                            )
                            service.refresh_folder_structure()
                            self._json({"ok": True, "slot": slot, "slots": list_search_slots(service.env.song_db), "restart_required": True})
                        elif action == "update":
                            sid = int(payload.get("slot_id"))
                            random_value = payload.get("random_course_enabled")
                            slot = update_search_slot(
                                service.env.song_db, sid,
                                name=payload.get("name") if "name" in payload else None,
                                random_course_enabled=(bool(random_value) if "random_course_enabled" in payload else None),
                            )
                            service.refresh_folder_structure()
                            self._json({"ok": True, "slot": slot, "slots": list_search_slots(service.env.song_db), "restart_required": True})
                        elif action == "delete":
                            delete_search_slot(service.env.song_db, int(payload.get("slot_id")))
                            service.refresh_folder_structure()
                            self._json({"ok": True, "slots": list_search_slots(service.env.song_db), "restart_required": True})
                        elif action == "move":
                            slots = move_search_slot(
                                service.env.song_db, int(payload.get("slot_id")), int(payload.get("direction") or 1)
                            )
                            service.refresh_folder_structure()
                            self._json({"ok": True, "slots": slots, "restart_required": True})
                        elif action == "reorder":
                            slots = reorder_search_slots(
                                service.env.song_db, payload.get("slot_ids") or []
                            )
                            service.refresh_folder_structure()
                            self._json({"ok": True, "slots": slots, "restart_required": True})
                        else:
                            raise DynamicSelectorError("検索スロット操作が不正です")
                    elif parsed.path == "/api/next":
                        action = str(payload.get("action") or "refresh").strip().lower()
                        if action == "refresh":
                            service.next_stats = refresh_next_recommendations(
                                service.env,
                                service.enabled_table_id_order(),
                                recent_days=payload.get("recent_days"),
                                max_sources=payload.get("max_sources"),
                                candidates_per_source=payload.get("candidates_per_source"),
                                selection_policy=payload.get("selection_policy"),
                            )
                            service.refresh_folder_structure()
                            status = next_status(service.env, service.enabled_table_id_order())
                            status.update({"ok": True, "restart_required": True, "stats": service.next_stats})
                            self._json(status)
                        elif action == "exclude":
                            set_next_source_excluded(
                                service.env.song_db,
                                str(payload.get("kind") or ""),
                                str(payload.get("sha256") or ""),
                                bool(payload.get("excluded", True)),
                            )
                            service.next_stats = refresh_next_recommendations(
                                service.env, service.enabled_table_id_order()
                            )
                            service.refresh_folder_structure()
                            status = next_status(service.env, service.enabled_table_id_order())
                            status.update({"ok": True, "restart_required": True, "stats": service.next_stats})
                            self._json(status)
                        elif action == "exclude_many":
                            changed = set_next_sources_excluded(
                                service.env.song_db,
                                payload.get("items") or [],
                                bool(payload.get("excluded", True)),
                            )
                            service.next_stats = refresh_next_recommendations(
                                service.env, service.enabled_table_id_order()
                            )
                            service.refresh_folder_structure()
                            status = next_status(service.env, service.enabled_table_id_order())
                            status.update({"ok": True, "restart_required": True, "changed": changed, "stats": service.next_stats})
                            self._json(status)
                        elif action == "feedback":
                            set_next_feedback(
                                service.env.song_db,
                                str(payload.get("kind") or ""),
                                str(payload.get("source_sha256") or ""),
                                str(payload.get("target_sha256") or ""),
                                int(payload.get("feedback") or 0),
                            )
                            status = next_status(service.env, service.enabled_table_id_order())
                            status.update({"ok": True, "restart_required": False})
                            self._json(status)
                        else:
                            raise DynamicSelectorError("NEXT操作が不正です")
                    elif parsed.path == "/api/note":
                        self._json(save_chart_note(
                            service.note_db,
                            str(payload.get("sha256") or ""),
                            str(payload.get("memo") or ""),
                        ))
                    else:
                        self._error(DynamicSelectorError("APIが見つかりません"), 404)
                except DynamicSelectorError as exc:
                    if parsed.path == "/api/apply":
                        _append_debug_log("apply_error", {
                            "request_id": request_id or "unassigned",
                            "port": service.port,
                            "error_type": type(exc).__name__,
                            "error": str(exc),
                        })
                    self._error(exc, 400)
                except sqlite3.Error as exc:
                    if parsed.path == "/api/apply":
                        _append_debug_log("apply_error", {
                            "request_id": request_id or "unassigned",
                            "port": service.port,
                            "error_type": type(exc).__name__,
                            "error": str(exc),
                        })
                    self._error(DynamicSelectorError(f"DB操作に失敗しました: {exc}"), 503)
                except Exception as exc:
                    if parsed.path == "/api/apply":
                        _append_debug_log("apply_error", {
                            "request_id": request_id or "unassigned",
                            "port": service.port,
                            "error_type": type(exc).__name__,
                            "error": str(exc),
                        })
                    self._error(exc, 500)

        requested_port = int(self.port)
        last_error: OSError | None = None
        self.server = None
        for candidate_port in range(requested_port, requested_port + PORT_SCAN_COUNT):
            try:
                self.server = ThreadingHTTPServer((self.host, candidate_port), Handler)
                self.port = int(self.server.server_address[1])
                break
            except OSError as exc:
                existing = _probe_dynamic_selector_server(candidate_port)
                if existing is not None:
                    existing_version = str(existing.get("app_version") or "不明")
                    existing_pid = existing.get("pid")
                    pid_text = f" / PID {existing_pid}" if existing_pid not in (None, "") else ""
                    raise DynamicSelectorError(
                        f"ポート{candidate_port}でoraja-constellator v{existing_version}{pid_text} の動的検索パネルが既に起動しています。\n"
                        "旧版へ接続し続けるのを防ぐため、別ポートへの自動退避は行いません。\n"
                        "先に既存のoraja-constellatorを終了してから、動的検索パネルを開始し直してください。"
                    ) from exc
                last_error = exc
        if self.server is None:
            raise DynamicSelectorError(
                f"動的検索パネルを開始できません。"
                f"ポート{requested_port}～{requested_port + PORT_SCAN_COUNT - 1}が使用中の可能性があります。\n"
                f"{last_error or ''}"
            ) from last_error
        self.thread = threading.Thread(
            target=self.server.serve_forever,
            name="oraja-constellator-mobile",
            daemon=True,
        )
        self.thread.start()
        _append_debug_log("server_start", {
            "port": self.port,
            "host": self.host,
            "local_url": self.local_url,
            "lan_url": self.lan_url,
            "song_db": str(self.env.song_db),
            "score_db": str(self.env.score_db) if self.env.score_db else "",
        })
        return self.info()

    def stop(self) -> None:
        server = self.server
        thread = self.thread
        self.server = None
        self.thread = None
        if server is not None:
            server.shutdown()
            server.server_close()
        if thread is not None and thread.is_alive():
            thread.join(timeout=2)

    def info(self) -> dict[str, Any]:
        return {
            "running": self.running,
            "local_url": self.local_url,
            "lan_url": self.lan_url,
            "folder_name": DYNAMIC_FOLDER_NAME,
            "leaf_name": DYNAMIC_FOLDER_LEAF_NAME,
            "random_folder_name": DYNAMIC_RANDOM_FOLDER_NAME,
            "slot_count": len(list_search_slots(self.env.song_db)) if self.env.song_db.exists() else 0,
            "sync": dict(self.sync_stats),
            "next": dict(self.next_stats),
            "folder_backup": str(self.folder_backup) if self.folder_backup else "",
            "debug_log": str(_debug_log_path()),
            "app_version": APP_VERSION,
            "pid": os.getpid(),
            "port": self.port,
            "run_mode": self.run_mode,
        }
