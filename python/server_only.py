from __future__ import annotations

import datetime as _dt
import signal
import sys
import time
import traceback
from pathlib import Path

PYTHON_DIR = Path(__file__).resolve().parent
APP_DIR = PYTHON_DIR.parent
DATA_DIR = APP_DIR / "data"
CACHE_DIR = DATA_DIR / "table_cache"
SETTINGS_PATH = DATA_DIR / "settings.json"
NOTE_DB = DATA_DIR / "dynamic_selector.db"
SONGDATA_BACKUP_DIR = DATA_DIR / "backups" / "songdata"
LOG_DIR = APP_DIR / "logs"
LOG_PATH = LOG_DIR / "server_only.log"

if str(PYTHON_DIR) not in sys.path:
    sys.path.insert(0, str(PYTHON_DIR))

from core import (  # noqa: E402
    APP_VERSION,
    ToolError,
    detect_environment,
    ensure_initial_songdata_backup,
    initialize_simple_selection,
    load_settings,
    load_tables,
    save_settings,
)
from dynamic_selector import (  # noqa: E402
    DEFAULT_PORT,
    DynamicSelectorError,
    DynamicSelectorService,
    probe_dynamic_selector_server,
)
from attribute_rule_pack import reload_active_rule_pack, set_user_parameters


def _log(message: str) -> None:
    LOG_DIR.mkdir(parents=True, exist_ok=True)
    stamp = _dt.datetime.now().astimezone().isoformat(timespec="seconds")
    with LOG_PATH.open("a", encoding="utf-8") as handle:
        handle.write(f"{stamp} {message.rstrip()}\n")


def _load_service() -> DynamicSelectorService:
    settings = load_settings(SETTINGS_PATH)
    reload_active_rule_pack(APP_DIR / "analysis_packs")
    set_user_parameters(settings.classification_boundaries)
    root = str(settings.rian_root or "").strip()
    if not root:
        raise ToolError(
            "beatoraja本体フォルダーが未設定です。先にGUIで環境を設定してください。"
        )

    env = detect_environment(
        Path(root), settings.player_name if settings.player_name_explicit else None
    )
    tables = load_tables(env, settings.app_tables, CACHE_DIR, fetch_missing=False)
    usable = [table for table in tables if not table.error and table.levels]
    if not usable:
        raise ToolError(
            "利用できる難易度表がありません。先にGUIで難易度表を読み込んでください。"
        )

    if initialize_simple_selection(settings, tables):
        save_settings(SETTINGS_PATH, settings)

    selected = set(settings.simple_selected_table_ids)
    active_ids = [table.table_id for table in usable if table.table_id in selected]
    if not active_ids:
        raise ToolError(
            "対象難易度表が1件も使用状態になっていません。"
            "GUIの常設フォルダーで使用する難易度表を1件以上ONにしてください。"
        )

    ensure_initial_songdata_backup(env.song_db, SONGDATA_BACKUP_DIR)
    return DynamicSelectorService(
        env,
        usable,
        NOTE_DB,
        enabled_table_ids=active_ids,
        port=DEFAULT_PORT,
        run_mode="server_only",
    )


def main() -> int:
    existing = probe_dynamic_selector_server()
    if existing is not None:
        _log(
            "server-only start skipped: already running "
            f"v{existing.get('app_version')} pid={existing.get('pid')} port={existing.get('port')}"
        )
        return 0

    service: DynamicSelectorService | None = None
    stopping = False

    def request_stop(_signum: int, _frame: object) -> None:
        nonlocal stopping
        if stopping:
            return
        stopping = True
        if service is not None:
            try:
                service.stop()
            except Exception:
                _log("stop error:\n" + traceback.format_exc())

    try:
        signal.signal(signal.SIGINT, request_stop)
        signal.signal(signal.SIGTERM, request_stop)
    except Exception:
        pass

    try:
        service = _load_service()
        info = service.start()
        _log(
            f"server-only started v{APP_VERSION} pid={info.get('pid')} "
            f"port={info.get('port')} local={info.get('local_url')} lan={info.get('lan_url')}"
        )
        while service.running:
            time.sleep(0.5)
        _log("server-only stopped")
        return 0
    except (ToolError, DynamicSelectorError) as exc:
        _log(f"server-only start failed: {type(exc).__name__}: {exc}")
        return 1
    except KeyboardInterrupt:
        if service is not None:
            service.stop()
        _log("server-only stopped by keyboard interrupt")
        return 130
    except BaseException:
        _log("server-only unexpected error:\n" + traceback.format_exc())
        return 1
    finally:
        if service is not None and service.running:
            try:
                service.stop()
            except Exception:
                _log("final stop error:\n" + traceback.format_exc())


if __name__ == "__main__":
    raise SystemExit(main())
