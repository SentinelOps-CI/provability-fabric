# Compatibility entry point for disposable local development material.
[CmdletBinding()]
param([string]$OutputDirectory = (Join-Path $PSScriptRoot "certs"))
$ErrorActionPreference = "Stop"
& (Join-Path $PSScriptRoot "generate-certs.ps1") -OutputDirectory $OutputDirectory
