param([string]$Supplement)
# Run the programs of this directory whose output the written arguments use, one Node process at a
# time. Each output is written by tee.mjs under results/. A failing program stops the script and
# names its output file.
$ErrorActionPreference='Stop'
if($Supplement){$env:PROOF_SUPPLEMENT=(Resolve-Path -LiteralPath $Supplement).Path}
Push-Location -LiteralPath $PSScriptRoot
try {
  function Step([string]$log,[string[]]$arguments) {
    & node --max-old-space-size=3072 --max-semi-space-size=8 tee.mjs "results/$log" @arguments | Out-Null
    if ($LASTEXITCODE -ne 0) { throw "See results/$log. Exit status $LASTEXITCODE`: $arguments" }
  }
  Step 'certificate.txt' @('audit.mjs','--core')
  & node kernel-listing.mjs | Out-Null
  if ($LASTEXITCODE -ne 0) { throw 'kernel listing extraction failed' }
  Step 'tuple-literals.txt' @('tuple-literals.mjs')
  Step 'receiver-lowering.txt' @('receiver-check.mjs')
} finally { Pop-Location }
