@echo off
setlocal EnableExtensions DisableDelayedExpansion
REM Native Windows CLI smoke only. Rust subset has a separate CI gate; Lean uses WSL.
set "MODE=%TEST_MODE%"
if not defined MODE set "MODE=full"
if not "%~1"=="" set "MODE=%~1"
if not "%~2"=="" goto invalid
if "%MODE%"=="--minimal" set "MODE=minimal"
if "%MODE%"=="--standard" set "MODE=standard"
if "%MODE%"=="--full" set "MODE=full"
if not "%MODE%"=="minimal" if not "%MODE%"=="standard" if not "%MODE%"=="full" goto invalid

for %%R in ("%~dp0..") do set "ROOT=%%~fR"
set "PF=%ROOT%\core\cli\pf\pf.exe"
if not exist "%PF%" (
    echo FAIL: CLI binary missing. 1>&2
    exit /b 1
)
REM Only clean a directory successfully created by this invocation.
set "WORK=%TEMP%\pf-onboarding-%RANDOM%-%RANDOM%-%RANDOM%"
mkdir "%WORK%" || exit /b 1
set "PUSHED="
echo Checking native Windows CLI smoke...
xcopy "%ROOT%\spec-templates\v1" "%WORK%\spec-templates\v1\" /E /I /Q /Y >nul
if errorlevel 1 goto fail
pushd "%WORK%" || goto fail
set "PUSHED=1"
"%PF%" --help
if errorlevel 1 goto fail
"%PF%" init test-new-user-agent
if errorlevel 1 goto fail
set "BUNDLE=bundles\test-new-user-agent"
for %%F in (spec.yaml spec.md proofs\Spec.lean proofs\lakefile.lean) do (
    if not exist "%BUNDLE%\%%F" goto fail
    for %%G in ("%BUNDLE%\%%F") do if %%~zG EQU 0 goto fail
)
"%PF%" bundle pack "%BUNDLE%" -o "%WORK%\bundle.tar.gz"
if errorlevel 1 goto fail
if not exist "%WORK%\bundle.tar.gz" goto fail
for %%G in ("%WORK%\bundle.tar.gz") do if %%~zG EQU 0 goto fail
tar.exe -tzf "%WORK%\bundle.tar.gz" > "%WORK%\archive-members.txt"
if errorlevel 1 goto fail
REM bsdtar may display a Windows backslash with an additional escape.
REM Accept only the exact expected members, with the supported display separators.
powershell.exe -NoProfile -NonInteractive -Command "$ErrorActionPreference = 'Stop'; $members = @(Get-Content -LiteralPath (Join-Path $env:WORK 'archive-members.txt')); foreach ($name in @('spec.yaml','spec.md','proofs/Spec.lean','proofs/lakefile.lean')) { $win = $name.Replace('/', [string][char]92); $escaped = $win.Replace([string][char]92, ([string][char]92 + [string][char]92)); if (($members -cnotcontains $name) -and ($members -cnotcontains $win) -and ($members -cnotcontains $escaped)) { Write-Error ('Missing archive member: ' + $name); exit 1 } }; exit 0"
if errorlevel 1 (
    echo Archive members:
    type "%WORK%\archive-members.txt"
    goto fail
)
if not "%MODE%"=="minimal" (
    if exist "%ROOT%\cmd\specdoc\specdoc.exe" (
        echo INFO: optional SpecDoc binary present - not executed
    ) else (
        echo SKIP: optional SpecDoc binary absent
    )
)
popd
set "PUSHED="
rmdir /s /q "%WORK%"
if exist "%WORK%" (
    echo FAIL: temporary workspace cleanup failed. 1>&2
    exit /b 1
)
echo SKIP: Lean and Rust checks outside native CLI smoke scope.
echo PASS: required native Windows CLI smoke checks (%MODE%); not full platform qualification.
exit /b 0

:invalid
echo FAIL: invalid mode or arguments. 1>&2
exit /b 1

:fail
echo FAIL: native Windows CLI smoke failed. 1>&2
if defined PUSHED popd
rmdir /s /q "%WORK%"
exit /b 1
