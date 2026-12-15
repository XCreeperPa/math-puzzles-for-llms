param(
    [ValidateRange(1,6)][int]$Jobs=6,
    [string]$Mathlib="$HOME/.elan/mathlib4-stable",
    [switch]$Regenerate
)
$ErrorActionPreference='Stop'
$project=(Resolve-Path "$PSScriptRoot/../../problem1").Path
$work=Join-Path ([IO.Path]::GetTempPath()) ("seven-short-"+[guid]::NewGuid().ToString('N'))
New-Item -ItemType Directory -Path $work | Out-Null
Write-Host "Output $work"
function Invoke-SamplePython {
    python -B @args
    if ($LASTEXITCODE -ne 0) { throw "Sample failed ($LASTEXITCODE)" }
}
& {
    $env:PYTHONUTF8='1'
    $env:LEANBIN="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean.exe"
    $env:CERTROOT="$project/Seven/Cert"
    $env:LEAN_PATH=(@($work,"$project/.lake/build/lib/lean","$Mathlib/.lake/build/lib/lean")+
        @(Get-ChildItem "$Mathlib/.lake/packages" -Directory | ForEach-Object { $_.FullName+'/.lake/build/lib/lean' })) -join ';'
    if (!(Test-Path "$project/.lake/build/lib/lean/Seven/KernelCore.olean")) {throw 'Build Seven.KernelCore first'}
    Push-Location $work
    try {
        foreach ($name in 'RowInput.lean','batch.py','bench.py','stream.py') {
            Copy-Item "$PSScriptRoot/$name" .
        }
        Invoke-SamplePython -c "import zipfile,sys;zipfile.ZipFile(sys.argv[1]).extractall('.', ['measure.py','decode.py'])" "$PSScriptRoot/../SevenRound2.zip"
        if (!$Regenerate) {Expand-Archive -LiteralPath "$PSScriptRoot/Samples.zip" -DestinationPath $work}
        Invoke-SamplePython measure.py RowInput
        foreach ($level in 0,1) {
            if ($Regenerate) {Invoke-SamplePython bench.py $level}
            Invoke-SamplePython measure.py "CutTrial$level"
        }
        Invoke-SamplePython batch.py $Jobs
    } finally {Pop-Location}
}
