[CmdletBinding()]
param(
    [string]$Python,
    [string]$LeanArchive,
    [string]$P0033,
    [string]$Wheelhouse
)
$ErrorActionPreference = 'Stop'
$root = Split-Path -Parent $PSScriptRoot
$venv = Join-Path $root '.venv\Scripts\python.exe'
if (!(Test-Path -LiteralPath $venv -PathType Leaf)) {
    $launcherArgs = @()
    if (!$Python) {
        if (Get-Command py.exe -ErrorAction SilentlyContinue) {
            $Python = 'py.exe'
            $launcherArgs = @('-3')
            if ((& py.exe -0p | Out-String) -match '3\.11') { $launcherArgs = @('-3.11') }
        } else {
            $Python = 'python.exe'
        }
    }
    & $Python @launcherArgs -I -c "import sys,struct; sys.exit(0 if sys.version_info >= (3,9) and struct.calcsize('P')==8 else 1)"
    if ($LASTEXITCODE) { throw 'Install 64-bit Python 3.11 or pass -Python with its full path.' }
    & $Python @launcherArgs -I -m venv (Join-Path $root '.venv')
    if ($LASTEXITCODE) { throw 'Could not create .venv' }
}
$options = @()
if ($LeanArchive) { $options += @('--lean-archive', $LeanArchive) }
if ($P0033) { $options += @('--p0033', $P0033) }
if ($Wheelhouse) { $options += @('--wheelhouse', $Wheelhouse) }
& $venv -I -B -X utf8 (Join-Path $PSScriptRoot 'portable.py') setup @options
if ($LASTEXITCODE) { throw 'Setup failed. See the diagnostic above.' }
