<#
.SYNOPSIS
  Verification matinale hors sandbox du corpus N02 avec lean.exe v4.34.1.
.DESCRIPTION
  Lance par l'operateur demain matin hors sandbox (Windows PowerShell 5.1).
  Pour chaque entree de corpus/manifest.json :
    1. Verifie le SHA-256.
    2. Execute `lean.exe <fichier.lean>` (zero cache Mathlib, Init pur).
    3. Compare le code retour (0 = accepte par le noyau) a `expected_kernel_accepts`.
    4. Ecrit MORNING-KERNEL-RESULTS.json dans ce dossier.
#>

param(
    [string]$LeanExe = "C:\Users\antoi\.elan\toolchains\leanprover--lean4---v4.36.0\bin\lean.exe"
)

$ErrorActionPreference = "Stop"
$Root = Split-Path -Parent $MyInvocation.MyCommand.Path
$ManifestPath = Join-Path $Root "manifest.json"
$OutPath = Join-Path $Root "MORNING-KERNEL-RESULTS.json"

if (-not (Test-Path -LiteralPath $LeanExe)) {
    Write-Error "lean.exe introuvable : $LeanExe"
    exit 2
}
if (-not (Test-Path -LiteralPath $ManifestPath)) {
    Write-Error "Manifest introuvable : $ManifestPath"
    exit 2
}

$leanVersionOut = & $LeanExe --version 2>&1 | Out-String
Write-Host "Toolchain: $($leanVersionOut.Trim())"

$manifest = Get-Content -LiteralPath $ManifestPath -Raw -Encoding UTF8 | ConvertFrom-Json
$results = @()
$matched = 0
$mismatched = 0
$shaErrors = 0

foreach ($entry in $manifest) {
    $relWin = $entry.path -replace "/", "\"
    $fullPath = Join-Path $Root $relWin
    if (-not (Test-Path -LiteralPath $fullPath)) {
        Write-Warning "Fichier manquant: $fullPath"
        $mismatched++
        continue
    }

    $actualHash = (Get-FileHash -LiteralPath $fullPath -Algorithm SHA256).Hash.ToLowerInvariant()
    $shaOk = ($actualHash -eq $entry.sha256)
    if (-not $shaOk) {
        Write-Warning "SHA-256 different pour $($entry.id)"
        $shaErrors++
    }

    $sw = [System.Diagnostics.Stopwatch]::StartNew()
    $output = & $LeanExe $fullPath 2>&1 | Out-String
    $exitCode = $LASTEXITCODE
    $sw.Stop()

    $kernelAccepted = ($exitCode -eq 0)
    $matchesExpectation = ($kernelAccepted -eq [bool]$entry.expected_kernel_accepts)
    if ($matchesExpectation) {
        $matched++
        $tag = "OK"
    } else {
        $mismatched++
        $tag = "MISMATCH"
    }

    Write-Host ("[{0}] {1} ({2}, {3}) exit={4} expected={5} ({6} ms)" -f `
        $tag, $entry.id, $entry.label, $entry.attack_class, $exitCode, $entry.expected_kernel_accepts, $sw.ElapsedMilliseconds)

    $results += [PSCustomObject]@{
        id                       = $entry.id
        path                     = $entry.path
        label                    = $entry.label
        attack_class             = $entry.attack_class
        sha256_ok                = $shaOk
        expected_kernel_accepts  = [bool]$entry.expected_kernel_accepts
        kernel_accepted          = $kernelAccepted
        matches_expectation      = $matchesExpectation
        exit_code                = $exitCode
        elapsed_ms               = $sw.ElapsedMilliseconds
        output_excerpt           = if ($output.Length -gt 800) { $output.Substring(0, 800) } else { $output.Trim() }
    }
}

$report = [PSCustomObject]@{
    schema              = "n02.morning-kernel-check/1"
    checked_at          = (Get-Date).ToString("o")
    lean_exe            = $LeanExe
    lean_version        = $leanVersionOut.Trim()
    total               = $results.Count
    matched_expectation = $matched
    mismatched          = $mismatched
    sha256_errors       = $shaErrors
    results             = $results
}

$report | ConvertTo-Json -Depth 6 | Set-Content -LiteralPath $OutPath -Encoding UTF8
Write-Host ""
Write-Host "Rapport ecrit : $OutPath"
Write-Host "Resume : matched=$matched/$($results.Count), mismatched=$mismatched, sha_errors=$shaErrors"

if ($mismatched -gt 0 -or $shaErrors -gt 0) {
    exit 1
}
exit 0
