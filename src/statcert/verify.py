"""3-way semantic-fidelity verifier across Lean 4.37.0, Python/Z3/SymPy, and C++20/AVX-512."""

from __future__ import annotations

import hashlib
import json
from dataclasses import dataclass
from pathlib import Path
from typing import Any

from statcert.cluster_subgroup import (
    check_st3_golden,
    check_st4_golden,
    check_st4_thin_support_golden,
)
from statcert.ir import SchemaIntegrityViolation, reject_unknown_keys
from statcert.native_bridge import (
    audit_subgroup_and_clusters_native,
    golden_check_st1_native,
    golden_check_st2_two_look_native,
    golden_check_st2_ville_native,
    golden_check_st3_native,
    golden_check_st4_native,
    golden_check_st5_native,
    native_lib_available,
    sha256_canonical_native,
)
from statcert.source_exclusion import check_st5_golden
from statcert.typechecker import check_st1_golden
from statcert.ville_simon import (
    check_st2_simon_golden,
    check_st2_two_look_golden,
    check_st2_ville_golden,
)

_TOP_LEVEL_KEYS: frozenset[str] = frozenset(
    {"schema_version", "lean_toolchain", "vector_count", "vectors"}
)
_VECTOR_KEYS: frozenset[str] = frozenset({"id", "category", "law", "input", "expected"})


@dataclass(frozen=True)
class GoldenVerificationReport:
    total_vectors: int
    lean_python_matches: int
    lean_cpp_matches: int
    cpp_checked_vectors: int
    simon_exact_rational_matches: int
    sha256_expected: str
    sha256_python: str
    sha256_cpp: str | None
    sha256_all_match: bool
    mismatches: tuple[str, ...]
    all_passed: bool

    def to_dict(self) -> dict[str, Any]:
        return {
            "total_vectors": self.total_vectors,
            "lean_python_matches": self.lean_python_matches,
            "lean_cpp_matches": self.lean_cpp_matches,
            "cpp_checked_vectors": self.cpp_checked_vectors,
            "simon_exact_rational_matches": self.simon_exact_rational_matches,
            "sha256_expected": self.sha256_expected,
            "sha256_python": self.sha256_python,
            "sha256_cpp": self.sha256_cpp,
            "sha256_all_match": self.sha256_all_match,
            "mismatches": list(self.mismatches),
            "all_passed": self.all_passed,
        }


def default_golden_path() -> Path:
    return Path(__file__).resolve().parents[2] / "artifacts" / "golden_vectors.json"


def verify_golden_vectors(
    golden_path: Path | None = None,
    *,
    sha256_path: Path | None = None,
    require_native: bool = True,
    lib_path: Path | None = None,
    raise_on_failure: bool = True,
) -> GoldenVerificationReport:
    """Verify 3-way semantic parity + canonical SHA-256 digest of Lean ``golden_vectors.json``.

    Fail-closed on unknown schema keys, SHA-256 mismatch, or any semantic drift (ATK-12).
    """
    gpath = default_golden_path() if golden_path is None else golden_path
    spath = (
        gpath.with_suffix(gpath.suffix + ".sha256")
        if sha256_path is None
        else sha256_path
    )
    if not gpath.is_file():
        raise SchemaIntegrityViolation(
            code="ATK-12", law="SCHEMA", message=f"Golden vectors file not found: {gpath.name}"
        )
    if not spath.is_file():
        raise SchemaIntegrityViolation(
            code="ATK-12", law="SCHEMA", message=f"Golden SHA-256 sidecar not found: {spath.name}"
        )

    raw_bytes = gpath.read_bytes()
    expected_sha = spath.read_text(encoding="utf-8").strip().split()[0].lower()
    py_sha = hashlib.sha256(raw_bytes).hexdigest().lower()

    use_cpp = native_lib_available(lib_path)
    if require_native and not use_cpp:
        raise SchemaIntegrityViolation(
            code="ATK-12",
            law="NATIVE",
            message="Native C++20/AVX-512 library is required for 3-way verification but unavailable.",
        )
    cpp_sha = sha256_canonical_native(raw_bytes, lib_path).lower() if use_cpp else None
    sha_ok = (py_sha == expected_sha) and (cpp_sha is None or cpp_sha == expected_sha)
    if not sha_ok and raise_on_failure:
        raise SchemaIntegrityViolation(
            code="ATK-12",
            law="CRYPTO",
            message=(
                f"SHA-256 tamper detected on {gpath.name}: "
                f"expected={expected_sha}, python={py_sha}, cpp={cpp_sha}."
            ),
            details={"expected": expected_sha, "python": py_sha, "cpp": cpp_sha},
        )

    parsed = json.loads(raw_bytes.decode("utf-8"))
    reject_unknown_keys(parsed, _TOP_LEVEL_KEYS, "golden_vectors.json")
    vectors = parsed.get("vectors")
    if not isinstance(vectors, list) or len(vectors) != int(parsed["vector_count"]):
        raise SchemaIntegrityViolation(
            code="ATK-12",
            law="SCHEMA",
            message="golden_vectors.json vector_count does not match len(vectors).",
        )

    py_matches = 0
    cpp_matches = 0
    cpp_checked = 0
    simon_matches = 0
    mismatches: list[str] = []

    for vec in vectors:
        reject_unknown_keys(vec, _VECTOR_KEYS, "golden_vector")
        vid = str(vec["id"])
        cat = str(vec["category"])
        inp = vec["input"]
        exp = vec["expected"]

        # 1. Python / Exact-Rational / SymPy parity
        if cat == "st1_study_design":
            py_got = check_st1_golden(inp)
        elif cat == "st2_ville_trajectory":
            py_got = check_st2_ville_golden(inp)
        elif cat == "st2_two_look_fwer":
            py_got = check_st2_two_look_golden(inp)
        elif cat == "st2_simon_two_stage":
            py_got = check_st2_simon_golden(inp)
        elif cat == "st3_elond_cluster":
            py_got = check_st3_golden(inp)
        elif cat == "st4_subgroup_denominator":
            py_got = check_st4_golden(inp)
        elif cat == "st4_thin_support":
            py_got = check_st4_thin_support_golden(inp)
        elif cat == "st5_source_exclusion":
            py_got = check_st5_golden(inp)
        else:
            raise SchemaIntegrityViolation(
                code="ATK-12", law="SCHEMA", message=f"Unknown golden category: {cat!r}"
            )

        if py_got == exp:
            py_matches += 1
            if cat == "st2_simon_two_stage":
                simon_matches += 1
        else:
            mismatches.append(f"{vid} [python]: expected={exp} got={py_got}")

        # 2. C++20 / AVX-512 native parity
        if use_cpp:
            if cat == "st1_study_design":
                cpp_checked += 1
                cpp_got = golden_check_st1_native(inp, lib_path)
                if cpp_got == exp:
                    cpp_matches += 1
                else:
                    mismatches.append(f"{vid} [cpp]: expected={exp} got={cpp_got}")
            elif cat == "st2_ville_trajectory":
                cpp_checked += 1
                cpp_got = golden_check_st2_ville_native(inp, lib_path)
                if cpp_got == exp:
                    cpp_matches += 1
                else:
                    mismatches.append(f"{vid} [cpp]: expected={exp} got={cpp_got}")
            elif cat == "st2_two_look_fwer":
                cpp_checked += 1
                cpp_got = golden_check_st2_two_look_native(inp, lib_path)
                if cpp_got == exp:
                    cpp_matches += 1
                else:
                    mismatches.append(f"{vid} [cpp]: expected={exp} got={cpp_got}")
            elif cat == "st3_elond_cluster":
                cpp_checked += 1
                cpp_got = golden_check_st3_native(inp, lib_path)
                if cpp_got == exp:
                    cpp_matches += 1
                else:
                    mismatches.append(f"{vid} [cpp]: expected={exp} got={cpp_got}")
            elif cat == "st4_subgroup_denominator":
                cpp_checked += 1
                cpp_got = golden_check_st4_native(inp, lib_path)
                if cpp_got == exp:
                    cpp_matches += 1
                else:
                    mismatches.append(f"{vid} [cpp]: expected={exp} got={cpp_got}")
            elif cat == "st4_thin_support":
                cpp_checked += 1
                rows = inp["strata_counts"]
                counts = [int(r["n"]) for r in rows]
                ones = [1.0] * len(counts)
                res_nat = audit_subgroup_and_clusters_native(
                    ones, ones, ones, ones, counts, [1], lib_path=lib_path
                )
                expected_thin = sum(1 for x in exp["display_nulls"] if x)
                if res_nat["thin_support_count"] == expected_thin:
                    cpp_matches += 1
                else:
                    mismatches.append(
                        f"{vid} [cpp]: expected thin={expected_thin} got={res_nat['thin_support_count']}"
                    )
            elif cat == "st5_source_exclusion":
                cpp_checked += 1
                cpp_got = golden_check_st5_native(inp, lib_path)
                if cpp_got == exp:
                    cpp_matches += 1
                else:
                    mismatches.append(f"{vid} [cpp]: expected={exp} got={cpp_got}")

    all_passed = sha_ok and len(mismatches) == 0 and py_matches == len(vectors)
    if use_cpp:
        all_passed = all_passed and (cpp_matches == cpp_checked)

    if raise_on_failure and not all_passed:
        raise SchemaIntegrityViolation(
            code="ATK-12",
            law="PARITY",
            message=f"Golden vector 3-way verification failed with {len(mismatches)} mismatch(es).",
            details={"mismatches": mismatches},
        )

    return GoldenVerificationReport(
        total_vectors=len(vectors),
        lean_python_matches=py_matches,
        lean_cpp_matches=cpp_matches,
        cpp_checked_vectors=cpp_checked,
        simon_exact_rational_matches=simon_matches,
        sha256_expected=expected_sha,
        sha256_python=py_sha,
        sha256_cpp=cpp_sha,
        sha256_all_match=sha_ok,
        mismatches=tuple(mismatches),
        all_passed=all_passed,
    )
