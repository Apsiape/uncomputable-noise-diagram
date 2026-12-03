$ErrorActionPreference = 'Stop'
# Run the programs of this directory whose output the written arguments use, one foreground Node
# process at a time: the structural decoding (which also writes results/annotated.txt and
# results/coordinates.json), the loop and field forms, and the literal values of Table L.
$opts = @('--max-old-space-size=3072','--max-semi-space-size=8')
function Invoke-Step([string]$Name,[string]$Log) {
    $lines = & node @opts "$PSScriptRoot/$Name"
    if ($LASTEXITCODE -ne 0) { throw "$Name exit status $LASTEXITCODE" }
    $lines | Set-Content -Encoding utf8 "$PSScriptRoot/results/$Log"
    $lines
}
Invoke-Step 'audit.mjs' 'audit.txt'
Invoke-Step 'forms.mjs' 'forms.txt'
Invoke-Step 'literals.mjs' 'literals.txt'
