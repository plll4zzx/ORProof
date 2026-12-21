[CmdletBinding()]
param([switch]$Full)
$ErrorActionPreference = 'Stop'
$venv = Join-Path (Split-Path -Parent $PSScriptRoot) '.venv\Scripts\python.exe'
if (!(Test-Path -LiteralPath $venv -PathType Leaf)) { throw 'Run scripts\setup.ps1 first.' }
$options = @()
if ($Full) { $options += '--full' }
& $venv -I -B -X utf8 (Join-Path $PSScriptRoot 'portable.py') verify @options
if ($LASTEXITCODE) { throw 'verify failed. See the diagnostic above.' }
