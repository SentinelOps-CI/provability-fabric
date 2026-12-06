@echo off
setlocal EnableExtensions DisableDelayedExpansion
REM Install selected native development components, not a deployed platform.
set "MODE=%INSTALL_MODE%"
if not defined MODE set "MODE=full"
if not "%~1"=="" set "MODE=%~1"
if not "%~2"=="" goto invalid
if "%MODE%"=="--minimal" set "MODE=minimal"
if "%MODE%"=="--standard" set "MODE=standard"
if "%MODE%"=="--full" set "MODE=full"
if not "%MODE%"=="minimal" if not "%MODE%"=="standard" if not "%MODE%"=="full" goto invalid

where go.exe >nul 2>&1 || goto missing_go
if not "%MODE%"=="minimal" (
    where cargo.exe >nul 2>&1 || goto missing_cargo
)
if "%MODE%"=="full" (
    where python.exe >nul 2>&1 || goto missing_python
)
for %%R in ("%~dp0..") do set "ROOT=%%~fR"
set "WORK=%TEMP%\pf-install-%RANDOM%-%RANDOM%-%RANDOM%"
mkdir "%WORK%" || exit /b 1
pushd "%ROOT%" || goto fail_before_push
echo Installing native development components (%MODE%)...

REM Fresh staging prevents a stale executable satisfying a failed build.
call :build "%ROOT%\core\cli\pf" pf.exe
if errorlevel 1 goto fail
if not exist bundles mkdir bundles
if not exist bundles goto fail
echo PASS: CLI build

if exist "cmd\specdoc\main.go" (
    call :build "%ROOT%\cmd\specdoc" specdoc.exe
    if errorlevel 1 goto fail
    echo PASS: SpecDoc build
) else (
    echo SKIP: optional SpecDoc source absent
)
if not "%MODE%"=="minimal" (
    cargo.exe build --workspace
    if errorlevel 1 goto fail
    echo PASS: Rust workspace build
)
if "%MODE%"=="full" (
    for %%F in (tests\integration\requirements.txt tests\proof-fuzz\requirements.txt tools\compliance\requirements.txt tools\insure\requirements.txt tools\proofbot\requirements.txt) do (
        if exist "%%F" (
            python.exe -m pip install -r "%%F"
            if errorlevel 1 goto fail
        )
    )
    if exist "console\package.json" (
        where node.exe >nul 2>&1
        if errorlevel 1 (
            echo SKIP: optional console dependencies - Node.js absent
        ) else (
            where npm >nul 2>&1 || goto fail
            pushd console || goto fail
            call npm install --no-audit --no-fund
            if errorlevel 1 (
                popd
                goto fail
            )
            popd
            echo PASS: console dependencies
        )
    ) else (
        echo SKIP: optional console source absent
    )
)
call scripts\test-new-user.bat --minimal
if errorlevel 1 goto fail
if not "%MODE%"=="minimal" (
    where lake.exe >nul 2>&1
    if errorlevel 1 (
        echo SKIP: optional Lean toolchain absent
    ) else (
        pushd spec-templates\v1\proofs || goto fail
        lake.exe build
        if errorlevel 1 (
            popd
            goto fail
        )
        popd
        echo PASS: Lean template build
    )
) else (
    echo SKIP: Lean and Rust outside minimal installation scope
)
popd
rmdir /s /q "%WORK%"
if exist "%WORK%" (
    echo FAIL: temporary workspace cleanup failed. 1>&2
    exit /b 1
)
echo PASS: selected native development installation steps (%MODE%); not full platform qualification.
echo See docs\guides\reuse-and-extend.md and CONTRIBUTING.md for scoped tests.
exit /b 0

:build
pushd "%~1" || exit /b 1
go.exe build -o "%WORK%\%~2" .
if errorlevel 1 (
    popd
    exit /b 1
)
if not exist "%WORK%\%~2" (
    popd
    exit /b 1
)
for %%F in ("%WORK%\%~2") do if %%~zF EQU 0 (
    popd
    exit /b 1
)
move /y "%WORK%\%~2" "%~1\%~2" >nul
if errorlevel 1 (
    popd
    exit /b 1
)
popd
exit /b 0

:invalid
echo FAIL: invalid mode or arguments. 1>&2
exit /b 1
:missing_go
echo FAIL: Go 1.23+ required. 1>&2
exit /b 1
:missing_cargo
echo FAIL: Rust/cargo required for standard/full. 1>&2
exit /b 1
:missing_python
echo FAIL: Python required for full dependency install. 1>&2
exit /b 1
:fail
popd
:fail_before_push
rmdir /s /q "%WORK%"
echo FAIL: native development installation failed. 1>&2
exit /b 1
