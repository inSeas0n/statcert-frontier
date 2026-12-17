<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/hero-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="assets/hero-light.svg">
    <img alt="StatCert v1.0.0: Proof-Carrying Study-Design Types, Blind-Holdout Linearity, Anytime-Valid Ville/e-LOND & Source-Exclusion Claim Certifier" src="assets/hero-light.svg" width="100%">
  </picture>
</p>

<p align="center">
  <a href="lean/VerifyAxioms.lean"><img src="https://img.shields.io/badge/Lean_4.37.0-71_Theorems_%C2%B7_0_Mathlib-1a73e8?style=flat-square" alt="Lean 4.37.0"></a>
  <a href="formalization.yaml"><img src="https://img.shields.io/badge/Kernels-5%2F5_Paranoid_%2B_Palomar-188038?style=flat-square" alt="5-Kernel Audit"></a>
  <a href="https://doi.org/10.5281/zenodo.25323449"><img src="https://zenodo.org/badge/DOI/10.5281/zenodo.25323449.svg" alt="Zenodo DOI"></a>
  <a href="https://github.com/inSeas0n/statcert-frontier/actions/workflows/ci.yml"><img src="https://img.shields.io/github/actions/workflow/status/inSeas0n/statcert-frontier/ci.yml?branch=main&style=flat-square&label=CI" alt="CI"></a>
  <a href="LICENSE"><img src="https://img.shields.io/badge/License-MIT_%2F_CC0--1.0_%2F_CC--BY--4.0-5f6368?style=flat-square" alt="Licenses"></a>
  <a href="llms.txt"><img src="https://img.shields.io/badge/Agent_Index-llms.txt-7472fe?style=flat-square" alt="Agent Index"></a>
</p>

<!-- fleet:constellation:start -->
> **[@inSeas0n Research Constellation](https://github.com/inSeas0n)** · [Pillar III · Formal Verification & Silicon](https://jordanendres.com/systems) · Related: [`probcert-frontier`](https://github.com/inSeas0n/probcert-frontier) · [`sqlcert-frontier`](https://github.com/inSeas0n/sqlcert-frontier) · [`typeconfguard-frontier`](https://github.com/inSeas0n/typeconfguard-frontier) · [`costcert-frontier`](https://github.com/inSeas0n/costcert-frontier) · [Agent Index](llms.txt) · [All Repos](https://github.com/inSeas0n/inSeas0n/blob/main/docs/CATALOG.md)
<!-- fleet:constellation:end -->

# StatCert (`v1.0.0`): Proof-Carrying Study-Design Types & Source-Exclusion Certifier

**Author:** Jordan D. Endres (`Independent Researcher`, ORCID [0009-0007-1081-324X](https://orcid.org/0009-0007-1081-324X), [jordanendres.com](https://jordanendres.com)) · **DOI:** [10.5281/zenodo.25323449](https://doi.org/10.5281/zenodo.25323449) · **Preprint:** [Preprint PDF (`v1.0.0`)](https://github.com/inSeas0n/statcert-frontier/releases/download/v1.0.0/statcert-frontier-v1.0.0.pdf) ([LaTeX Source](paper/main.tex), [CC-BY-4.0](LICENSE-DOCS-CC-BY-4.0))

> **Affiliation Disclaimer:** This work is independent research by Jordan D. Endres and is not affiliated with, endorsed by, sponsored by, or officially connected to Google LLC, Google DeepMind, Alphabet Inc., or Springer Nature / Nature Portfolio. Preprints are self-published independent technical reports; any references to Gemini or Google products denote third-party tools used or evaluated, and all trademarks belong to their respective owners.

## Five Formal Laws (`ST1`–`ST5`, Strictly `0 B` GPU)

`StatCert v1.0.0` certifies empirical study pipelines, clinical Phase II designs, and AI evaluation harnesses with **3-way bit-exact parity** across **Pure-`Init` Lean `4.37.0`**, **Z3 + SymPy `Rational`**, and **zero-FMA `C++20/AVX-512`**:

1. **`ST1` Blind-Holdout & Epistemic Tiers:** Enforces single-shot `HoldoutToken` (`uses <= 1`, `trainTaint = false`) and monotonic `EpistemicTier`; blocks double-peek (`BUG1`/`ATK-01`) and taint (`ATK-02`).
2. **`ST2` Anytime-Valid Ville & Exact Simon:** Proves finite-space Ville (`P(W_tau >= 1/alpha) <= alpha`), wealth closure, and exact Simon (1989) Type-I/power; refutes 2-look FWER (`39/400 = 0.0975`, `BUG2a`/`ATK-03`) and running-max wealth (`BUG2b`/`ATK-04`).
3. **`ST3` e-LOND & Cluster-ID DEFF:** Proves weighted e-Bonferroni/e-LOND (`sum(gamma_i) <= 1 => FWER <= alpha`), `dedupClusterIds_nodup`, and Kish `DEFF = 1 + (m-1)*rho`; blocks over-budget (`ATK-05`) and quadruplicated clusters (`DEFF = 4.0`, `BUG3`/`ATK-06`).
4. **`ST4` Subgroups & Thin Support:** Enforces `w_cand = w_base`, per-stratum non-regression, `NaN`/`Inf` isolation (`ATK-07`), and `n < 5` null display (`ATK-10`); rejects Simpson shift (`0.50 -> 0.70`, `BUG4a`/`ATK-08`) and masked regression (`ATK-09`).
5. **`ST5` Datamarked Provenance (`arXiv:2612.00409`):** Enforces explicit datamark boundaries and grounded citations; holds **`0/20` verdict flips** on SciFact packets vs. **`20/20` naive flips** (`BUG4b`/`ATK-11`).

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/bench-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="assets/bench-light.svg">
    <img alt="StatCert v1.0.0 Sealed CPU Benchmarks and Cohort Verification" src="assets/bench-light.svg" width="100%">
  </picture>
</p>

## Verified Release Metrics (`v1.0.0`, `0 B` GPU)

| Gate | Verified Outcome | Source |
| :--- | :--- | :--- |
| **Lean `4.37.0` Tower** | **71 pos / 60 pub theorems** (`42` zero-axiom, `17` `[propext]`, `1` `[propext, Quot.sound]`; `0` Mathlib/`Classical.choice`/`sorryAx`/`native_decide`/`bv_decide`/`grind`) | [VerifyAxioms.lean](lean/VerifyAxioms.lean) |
| **5-Kernel + Palomar** | **5/5 kernels** (`con-leche`, `con-ron`, `lean-kernel-challenge`, `leanchecker-paranoid`, `nanoda_bin`), `palomar_ready=true`, `26` Challenge | [formalization.yaml](formalization.yaml) |
| **Neg & Z3+SymPy** | **10/10** Lean neg controls (`rc=1`) · **17/17** Z3 (`0` `z3.unknown`) + **10/10** SymPy `Rational` Simon | [verify_statcert_z3.py](proofs/symbolic/verify_statcert_z3.py) |
| **3-Way Parity** | **24/24** Lean↔Py · **21/21** Lean↔C++20 · **3/3** Simon exact · **`0.0`-ULP**, 3-way SHA-256 lock | [golden_vectors.json](artifacts/golden_vectors.json) |
| **Cohort A (Studies)** | **24/24** protocols (**10/10** Simon 1989 Table 1) · **0/20** ST5 datamarked flips vs **20/20** naive | [phase1_report.json](artifacts/phase1_report.json) |
| **Zen 5 Bootstrap** | **5k (256 cl):** **`0.765 ms`** (`798.1x` Py, `1.42x` Sc) · **50k (51.2M):** **`25.56 ms`** (`2,002.91 M`/s, `1.52x`, `0.0`-ULP) | [statcert_avx512.cpp](csrc/statcert_avx512.cpp) |
| **Zen 5 Ville/e-LOND** | **128×4,096 (524k):** **`0.0965 ms`** AVX-512F (**`395.5x`** Py `38.161 ms`, **`11.11x`** Sc `1.072 ms`, `0.0`-ULP) | [statcert_avx512.cpp](csrc/statcert_avx512.cpp) |
| **Channel-1 Audit** | Read-only (`?mode=ro&immutable=1`, `0` writes): `63` EV rows (`60` res, Brier `0.141`) + **15/15** manifests | [phase1_report.json](artifacts/phase1_report.json) |
| **Red-Team Matrix** | **12/12** attacks (`ATK-01..12`, `BUG1`–`BUG4b` + SHA-256 tamper) blocked fail-closed | [run_all_cohorts.py](bench/run_all_cohorts.py) |

## Quickstart & Sequential Verification (`0 B` GPU, `concurrency = 1`)

```bash
export CUDA_VISIBLE_DEVICES=-1
sha256sum -c SHA256SUMS.txt
uv sync --extra dev
uv run --no-sync statcert verify-golden
uv run --no-sync statcert simon-table
lake -d lean build
(cd lean && lake env lean -D warningAsError=true -D warn.sorry=true VerifyAxioms.lean)
(cd lean && lake env lean -D warningAsError=true -D warn.sorry=true --run EmitGoldenVectors.lean)
uv run --no-sync python proofs/symbolic/verify_statcert_z3.py
uv run --no-sync pytest -v && uv run --no-sync ruff check && uv run --no-sync ty check
```

## Licensing & AI Assistance

- **AI Assistance:** Assisted by **Gemini 4 Neon xHigh**; all theorems, certificates, native kernels, and numerical artifacts are machine-checked via Lean `4.37.0`, 5 proof kernels, Z3, SymPy, and `pytest`.
- **Hybrid Licensing:** Code under **[MIT](LICENSE)**; Lean proofs, golden vectors, and sealed artifacts under **[CC0-1.0](LICENSE-DATA-CC0)**; technical report (`paper/`) under **[CC-BY-4.0](LICENSE-DOCS-CC-BY-4.0)**. Manifest: [SHA256SUMS.txt](SHA256SUMS.txt) · Metadata: [CITATION.cff](CITATION.cff), [codemeta.json](codemeta.json).
