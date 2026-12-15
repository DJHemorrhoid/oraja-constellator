from __future__ import annotations

import datetime as _dt
import sys
import traceback
from pathlib import Path

PYTHON_DIR = Path(__file__).resolve().parent
APP_DIR = PYTHON_DIR.parent
LOG_DIR = APP_DIR / "logs"
LOG_PATH = LOG_DIR / "startup_error.log"

if str(PYTHON_DIR) not in sys.path:
    sys.path.insert(0, str(PYTHON_DIR))


def _record_failure(text: str) -> None:
    LOG_DIR.mkdir(parents=True, exist_ok=True)
    with LOG_PATH.open("a", encoding="utf-8") as handle:
        handle.write("\n" + "=" * 72 + "\n")
        handle.write(_dt.datetime.now().isoformat(timespec="seconds") + "\n")
        handle.write(text.rstrip() + "\n")


def _show_failure(text: str) -> None:
    print(text, file=sys.stderr)
    try:
        import tkinter as tk
        from tkinter import messagebox

        root = tk.Tk()
        root.withdraw()
        messagebox.showerror(
            "oraja-constellator",
            "起動中にエラーが発生しました。\n\n"
            + text.splitlines()[-1]
            + f"\n\nログ: {LOG_PATH}",
            parent=root,
        )
        root.destroy()
    except Exception:
        pass


def _ensure_server_only_launcher() -> None:
    """旧版からの上書き更新でもサーバー専用ランチャーを補う。"""
    target = APP_DIR / "start_server_only.bat"
    if target.exists():
        return
    lines = [
        "@echo off",
        "setlocal EnableExtensions",
        'pushd "%~dp0"',
        "if errorlevel 1 goto directory_error",
        'set "PYTHONUTF8=1"',
        "where pyw.exe >nul 2>&1",
        "if not errorlevel 1 goto run_with_pyw",
        "where pythonw.exe >nul 2>&1",
        "if not errorlevel 1 goto run_with_pythonw",
        "where py.exe >nul 2>&1",
        "if not errorlevel 1 goto run_with_py",
        "where python.exe >nul 2>&1",
        "if not errorlevel 1 goto run_with_python",
        "echo ERROR: Python 3 was not found.",
        'set "RC=1"',
        "goto done",
        ":run_with_pyw",
        'start "" pyw.exe -3 "python\\server_only.py"',
        'set "RC=%ERRORLEVEL%"',
        "goto done",
        ":run_with_pythonw",
        'start "" pythonw.exe "python\\server_only.py"',
        'set "RC=%ERRORLEVEL%"',
        "goto done",
        ":run_with_py",
        'start "oraja-constellator server" /min py.exe -3 "python\\server_only.py"',
        'set "RC=%ERRORLEVEL%"',
        "goto done",
        ":run_with_python",
        'start "oraja-constellator server" /min python.exe "python\\server_only.py"',
        'set "RC=%ERRORLEVEL%"',
        "goto done",
        ":done",
        'if not "%RC%"=="0" (',
        "  echo.",
        "  echo Server startup failed. Check logs\\server_only.log.",
        "  pause",
        ")",
        "popd",
        "exit /b %RC%",
        ":directory_error",
        "echo ERROR: Cannot open the tool directory.",
        "pause",
        "exit /b 1",
    ]
    try:
        target.write_bytes(("\r\n".join(lines) + "\r\n").encode("utf-8"))
    except OSError:
        pass


def main() -> int:
    try:
        if sys.platform == "win32":
            import ctypes
            ctypes.windll.kernel32.FreeConsole()
            # Manager may start this file with its own Python interpreter.
            try:
                import tkinter
                import sqlite3
                compatible = sys.version_info >= (3, 11)
            except ImportError:
                compatible = False
            if not compatible:
                import subprocess
                return subprocess.call(["wscript.exe", str(PYTHON_DIR / "start_gui.vbs")], cwd=APP_DIR)
        _ensure_server_only_launcher()
        import oraja_constellator

        return int(oraja_constellator.main())
    except KeyboardInterrupt:
        return 130
    except BaseException:
        text = traceback.format_exc()
        _record_failure(text)
        _show_failure(text)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
