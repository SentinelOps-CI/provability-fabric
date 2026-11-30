# Generate disposable local development TLS material; never use for deployment.
[CmdletBinding()]
param(
    [string]$OutputDirectory = (Join-Path $PSScriptRoot "certs")
)
$ErrorActionPreference = "Stop"
$openssl = Get-Command openssl -ErrorAction Stop
$cert = Join-Path $OutputDirectory "tls.crt"
$key = Join-Path $OutputDirectory "tls.key"
if ((Test-Path -LiteralPath $cert) -or (Test-Path -LiteralPath $key)) {
    throw "Refusing to overwrite an existing certificate or private key."
}
New-Item -ItemType Directory -Path $OutputDirectory -Force | Out-Null
& $openssl.Source req -x509 -newkey rsa:2048 -nodes -days 2 `
    -subj "/CN=localhost" `
    -addext "subjectAltName=DNS:localhost,IP:127.0.0.1" `
    -addext "extendedKeyUsage=serverAuth" `
    -keyout $key -out $cert
if ($LASTEXITCODE -ne 0) {
    throw "OpenSSL certificate generation failed. Inspect the output directory before retrying."
}
# On Windows use a user-controlled directory with restricted ACLs.
Write-Host "Generated disposable TLS material. Keep the private key local."
