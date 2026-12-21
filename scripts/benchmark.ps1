[CmdletBinding()]
param([string]$P0033)
$ErrorActionPreference = 'Stop'
$venv = Join-Path (Split-Path -Parent $PSScriptRoot) '.venv\Scripts\python.exe'
if (!(Test-Path -LiteralPath $venv -PathType Leaf)) { throw 'Run scripts\setup.ps1 first.' }
$options = @()
if ($P0033) { $options += @('--p0033', $P0033) }
& $venv -I -B -X utf8 (Join-Path $PSScriptRoot 'portable.py') benchmark @options
if ($LASTEXITCODE) { throw 'benchmark failed. See the diagnostic above.' }
