# Compile the original BMS modules under VerifiedBMS to avoid collisions.
param([string]$OutputRoot,[string]$Lean)

$ErrorActionPreference = 'Stop'
$source = Join-Path $PSScriptRoot 'bms'
$cache = if ($OutputRoot) { $OutputRoot } else { Join-Path $PSScriptRoot '.lake/build/lib/lean' }
$build = Join-Path $cache 'VerifiedBMS'
if (-not $Lean) { $Lean = (Get-Command lean -CommandType Application -ErrorAction Stop).Source }
$options = @('-Dbackward.split=false','-Dbackward.isDefEq.respectTransparency=false',
             '-Dbackward.isDefEq.respectTransparency.types=false')
$original = $env:LEAN_PATH
$done = [Collections.Generic.HashSet[string]]::new()
function Invoke-SourceModule([string]$name) {
    if ($done.Contains($name)) { return }
    $src = [IO.File]::ReadAllText((Join-Path $source "$name.lean"))
    $imports = [regex]'(?m)^import (?!Std\b)([a-zA-Z]+)(?=\r?$)'
    foreach ($m in $imports.Matches($src)) { Invoke-SourceModule $m.Groups[1].Value }
    $dst = Join-Path $build "$name.lean"
    [IO.File]::WriteAllText($dst,$imports.Replace($src,'import VerifiedBMS.$1'))
    & $Lean @options -j4 -DwarningAsError=true -R $cache -o (Join-Path $build "$name.olean") $dst
    if ($LASTEXITCODE -ne 0) { throw "BMS proof failed in $name ($LASTEXITCODE)" }
    [void]$done.Add($name)
}
try {
    [void][IO.Directory]::CreateDirectory($build)
    $env:LEAN_PATH = $cache
    Invoke-SourceModule 'Theorem'
    Write-Output "Checked $($done.Count) BMS source modules."
} finally {
    $env:LEAN_PATH = $original
}
