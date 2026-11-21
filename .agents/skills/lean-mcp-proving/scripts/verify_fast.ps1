$ErrorActionPreference = "Stop"
Set-Location "c:\Four Color Theorem"

Write-Host "=== [1/3] Checking for 'sorry' across FourColorTheorem, Spec, SanityChecks, and Solution ===" -ForegroundColor Cyan
$sorries = Select-String -Path "Spec.lean", "Solution.lean", "SanityChecks.lean", "FourColorTheorem.lean", "FiveColorTheorem.lean", "FiveColorTheorem\*.lean", "FourColorTheorem\Math\*.lean", "FourColorTheorem\Math\Batch\*.lean", "FourColorTheorem\Math\Soundness\*.lean", "FourColorTheorem\Math\CheckerSoundness\*.lean", "FourColorTheorem\Math\Topology\*.lean", "FourColorTheorem\Math\KernelSoundness\*.lean", "FourColorTheorem\Math\Unavoidability\*.lean", "FourColorTheorem\RealPlane\*.lean" -Pattern "\bsorry\b" |
    Where-Object { $_.Line -notmatch "^\s*--" }

if ($sorries) {
    Write-Host "ERROR: Found 'sorry' occurrences:" -ForegroundColor Red
    $sorries | ForEach-Object { Write-Host "  $($_.Path):$($_.LineNumber): $($_.Line.Trim())" -ForegroundColor Red }
    exit 1
}
Write-Host "  0 sorry found." -ForegroundColor Green

Write-Host "=== [2/3] Building Core Math & Soundness Targets ===" -ForegroundColor Cyan
lake build `
    FourColorTheorem.Math.Soundness.ExtendSoundness `
    FourColorTheorem.Math.Soundness.Representation `
    FourColorTheorem.Math.Soundness.DReduce `
    FourColorTheorem.Math.Soundness.CReduce `
    FourColorTheorem.Math.Soundness.ContractSoundness `
    FourColorTheorem.Math.Soundness.StructuralVerification `
    FourColorTheorem.Math.CheckerSoundness.MatchingExtraction `
    FourColorTheorem.Math.CheckerSoundness.BuildSMDataSoundness `
    FourColorTheorem.Math.CheckerSoundness.InitialLiveProof `
    FourColorTheorem.Math.CheckerSoundness.IterationElimination `
    FourColorTheorem.Math.Topology.SubtypeSurgery `
    FourColorTheorem.Math.Topology.K5Obstruction `
    FourColorTheorem.Math.Topology.PlanarKempe `
    FourColorTheorem.Math.Topology.MinimalCounterexamplePrimal `
    FourColorTheorem.Math.Topology.CubicGirth5 `
    FourColorTheorem.Math.Topology.JordanCycleSeparation `
    FourColorTheorem.Math.Topology.ShortCircuits `
    FourColorTheorem.Math.Topology.Birkhoff5Ring `
    FourColorTheorem.Math.DischargingBase `
    FourColorTheorem.Math.Discharging `
    FourColorTheorem.Math.Topology.CartwheelFaithfulness `
    FourColorTheorem.Math.Topology.DiskExcision `
    FourColorTheorem.Math.Topology.ContractedColoring `
    FourColorTheorem.Math.Unavoidability.CheckIsoSoundness `
    FourColorTheorem.Math.Unavoidability.FreeCompletionProjection `
    FourColorTheorem.Math.Unavoidability `
    FourColorTheorem.Math.MasterCertificate `
    FourColorTheorem.Math.MainTheorem `
    FourColorTheorem.Math.SpecBridge `
    FourColorTheorem.RealPlane.DedekindReal `
    FourColorTheorem.RealPlane.RectConnectivity `
    FourColorTheorem.RealPlane.FiniteDiscretize `
    FourColorTheorem.RealPlane.GridToHypermap `
    FourColorTheorem.RealPlane.CompactnessInfinite `
    Spec `
    Challenge `
    SanityChecks `
    Solution

if ($LASTEXITCODE -ne 0) {
    Write-Host "ERROR: Targeted lake build failed." -ForegroundColor Red
    exit $LASTEXITCODE
}

Write-Host "=== [3/3] Auditing Axiom Footprint of Math.four_color_theorem, Solution.four_color_theorem & Solution.four_color_real_plane ===" -ForegroundColor Cyan
lake env lean ".agents\skills\lean-mcp-proving\scripts\AxiomCheck.lean"
if ($LASTEXITCODE -ne 0) {
    Write-Host "ERROR: Axiom audit failed." -ForegroundColor Red
    exit $LASTEXITCODE
}
Write-Host "=== Fast Verification Passed! ===" -ForegroundColor Green
