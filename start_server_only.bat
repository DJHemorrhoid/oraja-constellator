@echo off
setlocal EnableExtensions
pushd "%~dp0"
if errorlevel 1 goto directory_error
set "PYTHONUTF8=1"
where pyw.exe >nul 2>&1
if not errorlevel 1 goto run_with_pyw
where pythonw.exe >nul 2>&1
if not errorlevel 1 goto run_with_pythonw
where py.exe >nul 2>&1
if not errorlevel 1 goto run_with_py
where python.exe >nul 2>&1
if not errorlevel 1 goto run_with_python
echo ERROR: Python 3 was not found.
set "RC=1"
goto done
:run_with_pyw
start "" pyw.exe -3 "python\server_only.py"
set "RC=%ERRORLEVEL%"
goto done
:run_with_pythonw
start "" pythonw.exe "python\server_only.py"
set "RC=%ERRORLEVEL%"
goto done
:run_with_py
start "oraja-constellator server" /min py.exe -3 "python\server_only.py"
set "RC=%ERRORLEVEL%"
goto done
:run_with_python
start "oraja-constellator server" /min python.exe "python\server_only.py"
set "RC=%ERRORLEVEL%"
goto done
:done
if not "%RC%"=="0" (
  echo.
  echo Server startup failed. Check logs\server_only.log.
  pause
)
popd
exit /b %RC%
:directory_error
echo ERROR: Cannot open the tool directory.
pause
exit /b 1
