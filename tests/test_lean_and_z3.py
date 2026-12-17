"""Tests for Z3/SymPy symbolic proofs and Lean 4.37.0 certificate elaboration."""

from __future__ import annotations

import importlib.util
import shutil
import subprocess
import sys
from pathlib import Path

from statcert import (
    ActionOp,
    EpistemicTier,
    ProtocolAction,
    SplitRole,
    StudyProtocol,
    emit_study_certificate_lean,
)

REPO_ROOT = Path(__file__).resolve().parents[1]


def test_z3_and_sympy_symbolic_verifier_zero_unknown() -> None:
    script = REPO_ROOT / "proofs" / "symbolic" / "verify_statcert_z3.py"
    spec = importlib.util.spec_from_file_location("verify_statcert_z3", script)
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = mod
    spec.loader.exec_module(mod)

    report = mod.run_all_symbolic_checks()
    assert report["all_passed"] is True
    assert report["z3_total"] == 17
    assert report["z3_passed"] == 17
    for c in report["z3_checks"]:
        assert c["passed"] is True, f"Z3 check failed: {c['name']}"
        assert c["actual"] != "unknown", f"Z3 returned unknown on {c['name']}"

    assert report["simon_total"] == 10
    assert report["simon_passed"] == 10
    assert all(r["passed"] for r in report["simon_checks"])


def test_emitted_lean_certificate_elaborates_when_lake_available(tmp_path: Path) -> None:
    if shutil.which("lake") is None:
        return
    proto = StudyProtocol(
        study_id="emitted_cert_smoke",
        actions=(
            ProtocolAction(ActionOp.TRAIN_ON, SplitRole.TRAIN),
            ProtocolAction(ActionOp.TUNE_ON, SplitRole.DEV),
            ProtocolAction(ActionOp.EVAL_BLIND_HOLDOUT, SplitRole.BLIND_HOLDOUT),
        ),
        claimed_tier=EpistemicTier.CONDITIONAL,
        premise_tiers=(EpistemicTier.FORMALLY_PROVED, EpistemicTier.CONDITIONAL),
    )
    out_lean = tmp_path / "EmittedCertSmoke.lean"
    out_lean.write_text(emit_study_certificate_lean(proto), encoding="utf-8", newline="\n")
    proc = subprocess.run(
        [
            "lake",
            "-d",
            str(REPO_ROOT / "lean"),
            "env",
            "lean",
            "-D",
            "warningAsError=true",
            "-D",
            "warn.sorry=true",
            str(out_lean),
        ],
        capture_output=True,
        text=True,
        check=False,
    )
    assert proc.returncode == 0, f"Lean elaboration failed:\n{proc.stdout}\n{proc.stderr}"
    assert "sorryAx" not in proc.stdout
    assert "Classical.choice" not in proc.stdout
