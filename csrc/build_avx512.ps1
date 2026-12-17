# Build zero-dep zero-FMA C++20/AVX-512 DLL via VS 2022 BuildTools.
# Usage: pwsh -NoLogo -NoProfile -NonInteractive -File csrc/build_avx512.ps1
$ErrorActionPreference = 'Stop'
$RepoRoot = Split-Path -Parent $PSScriptRoot
$OutDir = Join-Path $RepoRoot 'artifacts\build'
New-Item -ItemType Directory -Force -Path $OutDir | Out-Null

$Vcvars = 'C:\Program Files (x86)\Microsoft Visual Studio\2022\BuildTools\VC\Auxiliary\Build\vcvars64.bat'
if (-not (Test-Path $Vcvars)) {
    throw "VS 2022 BuildTools vcvars64.bat not found at $Vcvars"
}

$Src = Join-Path $RepoRoot 'csrc\statcert_avx512.cpp'
$Dll = Join-Path $OutDir 'statcert_avx512.dll'
$Obj = Join-Path $OutDir 'statcert_avx512.obj'
$Lib = Join-Path $OutDir 'statcert_avx512.lib'

$Cmd = "`"$Vcvars`" >nul && cl /nologo /O2 /arch:AVX512 /fp:precise /std:c++20 /EHsc /MT /LD /W3 `"$Src`" /Fo:`"$Obj`" /Fe:`"$Dll`" /link /IMPLIB:`"$Lib`""
cmd /c $Cmd
if ($LASTEXITCODE -ne 0) {
    throw "MSVC build failed with exit code $LASTEXITCODE"
}
Write-Output "Built $Dll"
