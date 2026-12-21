[CmdletBinding()]
param()
$ErrorActionPreference = 'Stop'
$venv = Join-Path (Split-Path -Parent $PSScriptRoot) '.venv\Scripts\python.exe'
if (!(Test-Path -LiteralPath $venv -PathType Leaf)) { throw 'Run scripts\setup.ps1 first.' }
$options = @()
& $venv -I -B -X utf8 (Join-Path $PSScriptRoot 'portable.py') doctor @options
if ($LASTEXITCODE) { throw 'doctor failed. See the diagnostic above.' }
