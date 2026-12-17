# StatCert v1.0.0

**Proof-Carrying Study-Design Types, Blind-Holdout Linearity, Anytime-Valid e-Value/Ville Soundness & Source-Exclusion Claim Certifier**

StatCert is a CPU-only (`0 B` GPU) formal verification and runtime certification library for empirical research pipelines, clinical/Phase II study designs, and AI evaluation harnesses. It pairs a zero-Mathlib, zero-`Classical.choice` Pure-`Init` Lean `4.37.0` proof tower with a Z3 + SymPy symbolic verifier, a zero-dependency zero-FMA C++20/AVX-512 native engine, and a drop-in Python (`Law 5A1`) certifier.

---

## Core Laws Verified (ST1–ST5)

| Law | Formal Property | Verified Counterexample / Refutation |
| --- | --- | --- |
| **ST1** | Linear single-shot `HoldoutToken` conservation (`uses <= 1`, `trainTaint = false`) and monotonic `EpistemicTier` typing | `BUG1` double-peek holdout (`uses = 2`); `ATK-02` blind-holdout training/tuning taint |
| **ST2** | Finite-space Ville optional-stopping inequality (`P(W_tau >= 1/alpha) <= alpha`), martingale wealth closure, exact rational Simon two-stage Type-I & power soundness | `BUG2` 2-look fixed-horizon FWER = `39/400 = 0.0975 > 0.05`; `ATK-04` running-max wealth substitution |
| **ST3** | Weighted e-Bonferroni / e-LOND alpha-spending (`sum(gamma_i) <= 1 => FWER <= alpha`), constructive cluster-ID deduplication (`dedupClusterIds_nodup`), Kish `DEFF = 1 + (m-1)*rho` | `BUG3` quadruplicated cluster rows (`m = 4, rho = 1 => DEFF = 4`); `ATK-05` over-budget spending |
| **ST4** | Matched-denominator subgroup non-regression hard gate (`w_cand = w_base` & per-stratum non-regression `=>` aggregate non-regression), `NaN`/`Inf` isolation, thin-support `n < 5` null display without aggregate exclusion | `BUG4a` Simpson denominator shift (`0.50 -> 0.70` while every stratum regresses); `ATK-09` masked subgroup regression |
| **ST5** | Datamarked evidence-span provenance non-interference (`arXiv:2612.00409`) and grounded trusted citations | `BUG4b` procedural `"EXCLUDE SOURCE"` injection flipping unfiltered verdicts (`20/20` naive flips vs `0/20` datamarked flips) |

---

## Measured Verification & Benchmark Results (`v1.0.0`)

- **Pure-`Init` Lean `4.37.0` Tower (`lean/`):** `60` public theorems (`71` total positive theorems), `0` Mathlib imports, `0` `sorryAx`, `0` `native_decide`, `0` `Lean.ofReduceBool`, `0` `bv_decide`, `0` `grind`, **`0` `Classical.choice` across all `60` public theorems** (`42` zero-axiom `[]`, `17` `[propext]`, `1` `[propext, Quot.sound]`).
- **Palomar Multi-Kernel Audit (`lean/Challenge.lean`, `formalization.yaml`, `comparator.json`):** `palomar_ready: true`, `5/5` independent Lean kernels passed (`con-leche`, `con-ron`, `lean-kernel-challenge`, `leanchecker-paranoid`, `nanoda_bin`), `10/10` negative controls (`lean/neg/neg_01..neg_10.lean`) fail genuine kernel elaboration (`rc = 1`).
- **Z3 + SymPy Symbolic Verification (`proofs/symbolic/verify_statcert_z3.py`):** `17/17` Z3 SAT/UNSAT checks (`0` `z3.unknown`) + `10/10` exact `Fraction` ↔ SymPy `Rational` Simon two-stage cross-checks.
- **Cohort A — 3-Way Semantic Parity & Structured Studies (`artifacts/phase1_report.json`):**
  - `24/24` Lean `4.37.0` golden vectors bit-exact in Python/Rational/SymPy, `21/21` exact in C++20/AVX-512, `3/3` arbitrary-precision Simon binomial proofs exact in `Fraction`/SymPy, and 3-way SHA-256 bit-exact match (`c8cdb1a8ac475325d72fa9ff698378a7a2bd9872f9c5fff912df5538991aa34f`).
  - `24/24` structured study protocols (including `10/10` Simon 1989 Table 1 optimal & minimax Phase II designs).
  - `20/20` SciFact-style datamarking packets: **`0/20` verdict flips** under StatCert ST5 datamarking (`20/20` grounded citations preserved) vs. **`20/20` flips** under unfiltered baseline evaluation.
- **Cohort B — Read-Only Channel-1 Audit & Ryzen 7 9800X3D AVX-512 Performance (`0 B` GPU):**
  - Strictly read-only (`?mode=ro&immutable=1`) audit of live `ev_calibration.sqlite` (`63` rows, `60` resolved, `0` non-finite cells, `0` duplicate IDs, `read_only_verified: true`) and `15/15` sibling Constellation `phase1_report.json` manifests (`zero_sibling_writes_verified: true`).
  - **Paired Cluster-Bootstrap (`n_boot = 5,000`, `256` clusters):** `0.765 ms` AVX-512 vs. `1.082 ms` C++20 scalar (`1.42x`) vs. `610.25 ms` Python (**`798.1x`**), **`0.0`-ULP raw IEEE-754 bit-exact parity** across all `5,000` replicates (AVX-512 == Scalar == Python).
  - **High-Throughput Cluster-Bootstrap (`n_boot = 50,000`, `1,024` clusters, `51.2M` draws):** `25.56 ms` AVX-512 (**`2.00B` cluster draws/sec**, `1.52x` vs. scalar, **`0.0`-ULP**).
  - **Batched Ville / e-LOND Trajectory (`128` arms × `4,096` steps = `524,288` factors):** `0.0965 ms` AVX-512 vs. `1.072 ms` C++20 scalar (**`11.11x`**) vs. `38.16 ms` Python (**`395.5x`**), **`0.0`-ULP** bit-exact parity.
- **Cohort C — Adversarial Red-Team Matrix:** **`12/12`** attacks (`ATK-01`..`ATK-12`) blocked fail-closed.

---

## Quick Start

```powershell
# 1. Install Python dependencies (uv)
uv sync --extra dev

# 2. Build the zero-dependency C++20/AVX-512 DLL (Windows VS 2022 BuildTools)
pwsh -NoLogo -NoProfile -NonInteractive -File csrc/build_avx512.ps1

# 3. Verify 3-way golden parity, Simon (1989) table, Z3 proofs, and pytest suite
uv run --no-sync statcert verify-golden
uv run --no-sync statcert simon-table
uv run --no-sync python proofs/symbolic/verify_statcert_z3.py
uv run --no-sync python -m pytest -v

# 4. Run sequential Lean 4.37.0 proof build, axiom audit, and golden vector emitter
lake -d lean build
Push-Location lean
lake env lean -D warningAsError=true -D warn.sorry=true VerifyAxioms.lean
lake env lean -D warningAsError=true -D warn.sorry=true --run EmitGoldenVectors.lean
Pop-Location
```

### Drop-in Law 5A1 Python API

```python
from statcert import certify_study_protocol, verify_anytime_evalues, audit_claim_provenance

report = certify_study_protocol({
    "study_id": "phase2_eval",
    "actions": [
        {"op": "train_on", "role": "train"},
        {"op": "tune_on", "role": "dev"},
        {"op": "eval_blind_holdout", "role": "blind_holdout"},
    ],
    "claimed_tier": "empirically_measured",
    "premise_tiers": ["formally_proved", "empirically_measured"],
})
assert report.certified
```

---

## Licensing, Attribution & Disclaimer

- **Author:** Jordan D. Endres (ORCID [`0009-0007-1081-324X`](https://orcid.org/0009-0007-1081-324X)).
- **Licenses:** Dual-licensed — source code (`src/`, `csrc/`, `bench/`, `tests/`, `proofs/symbolic/`) under [MIT](LICENSE); formal Lean proofs (`lean/`) and golden vectors/artifacts (`artifacts/golden_vectors.json`) dedicated to the public domain under [CC0-1.0](LICENSE-DATA-CC0).
- **AI Assistance:** Developed with AI assistance (Gemini 4 Neon xHigh); all formal theorems, symbolic proofs, native kernels, and benchmarks were independently machine-verified by the Lean `4.37.0` kernel, Palomar multi-kernel checkers, Z3, SymPy, and automated test suites.
- **Non-Affiliation Disclaimer:** This project is an independent open-source research effort by Jordan D. Endres and is not affiliated with, endorsed by, or sponsored by Google LLC, Google DeepMind, Alphabet Inc., Springer Nature, or Nature Portfolio.
