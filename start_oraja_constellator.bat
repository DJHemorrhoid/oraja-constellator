@echo off
start "" "%SystemRoot%\System32\wscript.exe" "%~dp0python\start_gui.vbs"
exit /b %errorlevel%
