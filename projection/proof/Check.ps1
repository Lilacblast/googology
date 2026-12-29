param([string]$Lean,[int]$CompareColumns,[switch]$Ordinal)

$ErrorActionPreference = 'Stop'
if (-not $Lean) {
    $Lean = (Get-Command lean -CommandType Application -ErrorAction Stop).Source
}
& $Lean --version
if ($LASTEXITCODE -ne 0) { throw "Cannot execute $Lean (exit $LASTEXITCODE)" }

# Build all local imports from source in a fresh directory.
$cache = Join-Path $PSScriptRoot ('.lean-check-' + [Guid]::NewGuid().ToString('N'))
$previous = $env:LEAN_PATH
$directory = New-Item -ItemType Directory -Path $cache
try {
    $env:LEAN_PATH = if ($previous) { $cache + [IO.Path]::PathSeparator + $previous } else { $cache }
    $modules = @('Gap', 'PathOrder', 'Fields', 'Reading', 'Ranks', 'Diagonal', 'Standard', 'OrderProof', 'Universe',
                 'Visibility', 'Correspondence', 'Substitution', 'Template', 'Copies', 'Selection',
                 'Expansion', 'Cut', 'Iteration', 'Commutation', 'InitialSegments', 'SurfaceOrder',
                 'Displayed', 'Converter', 'OutputOrder', 'Siblings')
    $checks = @('Calibration', 'Reachable', 'Tower', 'CheckOutput')
    if ($Ordinal) {
        & (Join-Path $PSScriptRoot 'CheckBMS.ps1') -OutputRoot $cache -Lean $Lean
        $modules += @('BoardColumns', 'BoardAncestors', 'BoardCopy', 'BoardSteps', 'BoardDomain', 'Recognition')
        $checks += 'OrderType'
    }
    foreach ($name in ($modules + $checks)) {
        $file = Join-Path $PSScriptRoot "$name.lean"
        $options = @('-DwarningAsError=true', '-R', $PSScriptRoot)
        if ($name -in $modules) {
            $options += @('-o', (Join-Path $cache "$name.olean"))
        }
        & $Lean @options $file
        if ($LASTEXITCODE -ne 0) { throw "$name.lean failed (exit $LASTEXITCODE)" }
        Write-Output "Checked $name.lean"
    }
    if ($PSBoundParameters.ContainsKey('CompareColumns')) {
        $test = Join-Path $PSScriptRoot '../translator/check-translation.mjs'
        & node $test $CompareColumns printed $Lean
        if ($LASTEXITCODE -ne 0) { throw "Printed formula check failed (exit $LASTEXITCODE)" }
    }
} finally {
    $env:LEAN_PATH = $previous
    foreach ($build in $directory.GetDirectories('VerifiedBMS')) {
        foreach ($file in $build.GetFiles()) {
            Remove-Item -LiteralPath $file.FullName -Force
        }
        Remove-Item -LiteralPath $build.FullName
    }
    foreach ($file in $directory.GetFiles()) {
        Remove-Item -LiteralPath $file.FullName -Force
    }
    Remove-Item -LiteralPath $directory.FullName
}
