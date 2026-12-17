"""Cohort B Channel-1 strictly read-only auditor for EV calibration SQLite & Constellation manifests.

Isolation invariants:
- Opens EVERY SQLite database strictly read-only with URI ``?mode=ro&immutable=1``.
- Verifies file ``(st_mtime_ns, st_size)`` before and after every audit (0 bytes written).
- NEVER writes into sibling repositories or host telemetry directories.
- Emits sanitized basenames / repo names only (zero hardcoded local paths).
"""

from __future__ import annotations

import hashlib
import json
import math
import os
import sqlite3
from dataclasses import dataclass
from pathlib import Path
from typing import Any

from statcert.ville_simon import grid_bet_e_process


@dataclass(frozen=True)
class DomainCalibrationSummary:
    domain: str
    total_rows: int
    resolved_rows: int
    unresolved_rows: int
    thin_support: bool
    displayed_win_rate: float | None
    raw_win_rate: float | None
    mean_predicted_p: float
    brier_score: float | None
    e_value_final_vs_half: float | None


@dataclass(frozen=True)
class EvCalibrationAuditReport:
    db_name: str
    exists: bool
    read_only_verified: bool
    total_rows: int
    resolved_rows: int
    unresolved_rows: int
    unique_prediction_ids: int
    duplicate_prediction_ids: int
    non_finite_cells: int
    domains: tuple[DomainCalibrationSummary, ...]
    thin_support_domains: tuple[str, ...]
    overall_brier_score: float | None
    overall_win_rate: float | None
    all_checks_passed: bool

    def to_dict(self) -> dict[str, Any]:
        return {
            "db_name": self.db_name,
            "exists": self.exists,
            "read_only_verified": self.read_only_verified,
            "total_rows": self.total_rows,
            "resolved_rows": self.resolved_rows,
            "unresolved_rows": self.unresolved_rows,
            "unique_prediction_ids": self.unique_prediction_ids,
            "duplicate_prediction_ids": self.duplicate_prediction_ids,
            "non_finite_cells": self.non_finite_cells,
            "thin_support_domains": list(self.thin_support_domains),
            "overall_brier_score": self.overall_brier_score,
            "overall_win_rate": self.overall_win_rate,
            "all_checks_passed": self.all_checks_passed,
            "domains": [
                {
                    "domain": d.domain,
                    "total_rows": d.total_rows,
                    "resolved_rows": d.resolved_rows,
                    "unresolved_rows": d.unresolved_rows,
                    "thin_support": d.thin_support,
                    "displayed_win_rate": d.displayed_win_rate,
                    "mean_predicted_p": d.mean_predicted_p,
                    "brier_score": d.brier_score,
                    "e_value_final_vs_half": d.e_value_final_vs_half,
                }
                for d in self.domains
            ],
        }


@dataclass(frozen=True)
class ManifestAuditEntry:
    repo_name: str
    manifest_name: str
    byte_size: int
    sha256: str
    valid_json: bool
    non_finite_values: int
    top_level_keys: int
    read_only_verified: bool


@dataclass(frozen=True)
class ConstellationManifestAuditReport:
    manifest_count: int
    valid_json_count: int
    total_non_finite_values: int
    zero_sibling_writes_verified: bool
    entries: tuple[ManifestAuditEntry, ...]

    def to_dict(self) -> dict[str, Any]:
        return {
            "manifest_count": self.manifest_count,
            "valid_json_count": self.valid_json_count,
            "total_non_finite_values": self.total_non_finite_values,
            "zero_sibling_writes_verified": self.zero_sibling_writes_verified,
            "entries": [
                {
                    "repo_name": e.repo_name,
                    "manifest_name": e.manifest_name,
                    "byte_size": e.byte_size,
                    "sha256": e.sha256,
                    "valid_json": e.valid_json,
                    "non_finite_values": e.non_finite_values,
                    "top_level_keys": e.top_level_keys,
                    "read_only_verified": e.read_only_verified,
                }
                for e in self.entries
            ],
        }


def default_ev_calibration_db() -> Path:
    """Resolve EV calibration SQLite location portably via env var or LOCALAPPDATA."""
    env_path = os.environ.get("STATCERT_EV_CALIBRATION_DB")
    if env_path:
        return Path(env_path)
    local_app = os.environ.get("LOCALAPPDATA", "")
    if local_app:
        return Path(local_app) / "connectome" / "ev_calibration.sqlite"
    return Path.home() / ".local" / "share" / "connectome" / "ev_calibration.sqlite"


def default_constellation_root() -> Path:
    """Resolve Constellation parent directory portably via env var or repo parent."""
    env_root = os.environ.get("STATCERT_CONSTELLATION_ROOT")
    if env_root:
        return Path(env_root)
    return Path(__file__).resolve().parents[3]


def _sqlite_ro_uri(path: Path) -> str:
    resolved = path.resolve().as_posix()
    if not resolved.startswith("/"):
        return f"file:///{resolved}?mode=ro&immutable=1"
    return f"file://{resolved}?mode=ro&immutable=1"


def audit_ev_calibration_db(db_path: Path | None = None) -> EvCalibrationAuditReport:
    """Audit ``ev_calibration.sqlite`` strictly read-only with ``?mode=ro&immutable=1``."""
    target = default_ev_calibration_db() if db_path is None else db_path
    if not target.is_file():
        return EvCalibrationAuditReport(
            db_name=target.name,
            exists=False,
            read_only_verified=True,
            total_rows=0,
            resolved_rows=0,
            unresolved_rows=0,
            unique_prediction_ids=0,
            duplicate_prediction_ids=0,
            non_finite_cells=0,
            domains=(),
            thin_support_domains=(),
            overall_brier_score=None,
            overall_win_rate=None,
            all_checks_passed=False,
        )

    st_before = target.stat()
    uri = _sqlite_ro_uri(target)
    conn = sqlite3.connect(uri, uri=True)
    try:
        cur = conn.execute(
            "SELECT prediction_id, domain, predicted_p, predicted_ev, predicted_voi, "
            "bottleneck_cost, shrinkage_mult, realized_outcome, realized_value "
            "FROM ev_predictions ORDER BY prediction_id"
        )
        rows = cur.fetchall()
    finally:
        conn.close()

    st_after = target.stat()
    ro_verified = (st_before.st_mtime_ns == st_after.st_mtime_ns) and (
        st_before.st_size == st_after.st_size
    )

    seen_ids: set[str] = set()
    dup_ids = 0
    non_finite = 0
    by_domain: dict[str, list[tuple[float, float | None]]] = {}
    all_brier: list[float] = []
    all_outcomes: list[float] = []

    for row in rows:
        pid = str(row[0])
        if pid in seen_ids:
            dup_ids += 1
        seen_ids.add(pid)

        dom = str(row[1])
        pred_p = float(row[2]) if row[2] is not None else float("nan")
        for col_val in row[2:7]:
            if col_val is not None and not math.isfinite(float(col_val)):
                non_finite += 1
        realized_out = row[7]
        realized_val = row[8]
        if realized_out is not None and not math.isfinite(float(realized_out)):
            non_finite += 1
        if realized_val is not None and not math.isfinite(float(realized_val)):
            non_finite += 1

        out_f = None if realized_out is None else float(realized_out)
        by_domain.setdefault(dom, []).append((pred_p, out_f))
        if out_f is not None and math.isfinite(pred_p) and math.isfinite(out_f):
            all_brier.append((pred_p - out_f) ** 2)
            all_outcomes.append(out_f)

    domain_summaries: list[DomainCalibrationSummary] = []
    thin_domains: list[str] = []
    for dom in sorted(by_domain):
        entries = by_domain[dom]
        tot = len(entries)
        res_pairs = [(p, o) for p, o in entries if o is not None]
        res_cnt = len(res_pairs)
        unres_cnt = tot - res_cnt
        thin = res_cnt < 5
        if thin:
            thin_domains.append(dom)
        mean_p = sum(p for p, _ in entries if math.isfinite(p)) / max(1, tot)
        if res_cnt > 0:
            raw_wr = sum(o for _, o in res_pairs) / res_cnt
            brier = sum((p - o) ** 2 for p, o in res_pairs) / res_cnt
            bin_outcomes = [1 if o >= 0.5 else 0 for _, o in res_pairs]
            factors = grid_bet_e_process(bin_outcomes, null_p=0.50)
            w_final = 1.0
            for f in factors:
                w_final *= f
        else:
            raw_wr = None
            brier = None
            w_final = None
        domain_summaries.append(
            DomainCalibrationSummary(
                domain=dom,
                total_rows=tot,
                resolved_rows=res_cnt,
                unresolved_rows=unres_cnt,
                thin_support=thin,
                displayed_win_rate=None if thin else raw_wr,
                raw_win_rate=raw_wr,
                mean_predicted_p=round(mean_p, 6),
                brier_score=None if brier is None else round(brier, 6),
                e_value_final_vs_half=None if w_final is None else round(w_final, 6),
            )
        )

    total_rows = len(rows)
    resolved_rows = len(all_outcomes)
    unresolved_rows = total_rows - resolved_rows
    overall_brier = (sum(all_brier) / len(all_brier)) if all_brier else None
    overall_wr = (sum(all_outcomes) / len(all_outcomes)) if all_outcomes else None
    passed = ro_verified and non_finite == 0 and dup_ids == 0 and total_rows > 0

    return EvCalibrationAuditReport(
        db_name=target.name,
        exists=True,
        read_only_verified=ro_verified,
        total_rows=total_rows,
        resolved_rows=resolved_rows,
        unresolved_rows=unresolved_rows,
        unique_prediction_ids=len(seen_ids),
        duplicate_prediction_ids=dup_ids,
        non_finite_cells=non_finite,
        domains=tuple(domain_summaries),
        thin_support_domains=tuple(thin_domains),
        overall_brier_score=None if overall_brier is None else round(overall_brier, 6),
        overall_win_rate=None if overall_wr is None else round(overall_wr, 6),
        all_checks_passed=passed,
    )


def _count_non_finite_json(obj: Any) -> int:
    if isinstance(obj, float):
        return 0 if math.isfinite(obj) else 1
    if isinstance(obj, dict):
        return sum(_count_non_finite_json(v) for v in obj.values())
    if isinstance(obj, list):
        return sum(_count_non_finite_json(v) for v in obj)
    return 0


def audit_constellation_manifests(
    root: Path | None = None,
    *,
    exclude_repos: frozenset[str] = frozenset({"statcert-frontier", "probloopcert-frontier"}),
) -> ConstellationManifestAuditReport:
    """Strictly read-only audit of sibling Constellation ``artifacts/phase1_report.json`` manifests."""
    base = default_constellation_root() if root is None else root
    entries: list[ManifestAuditEntry] = []
    if base.is_dir():
        for child in sorted(base.iterdir(), key=lambda p: p.name):
            if not child.is_dir():
                continue
            if not child.name.endswith("-frontier") or child.name in exclude_repos:
                continue
            manifest_path = child / "artifacts" / "phase1_report.json"
            if not manifest_path.is_file():
                continue
            st_before = manifest_path.stat()
            raw_bytes = manifest_path.read_bytes()
            digest = hashlib.sha256(raw_bytes).hexdigest()
            try:
                parsed = json.loads(raw_bytes.decode("utf-8"))
                valid_json = isinstance(parsed, dict)
                nf_count = _count_non_finite_json(parsed)
                top_keys = len(parsed) if isinstance(parsed, dict) else 0
            except (UnicodeDecodeError, json.JSONDecodeError):
                valid_json = False
                nf_count = 0
                top_keys = 0
            st_after = manifest_path.stat()
            ro_ok = (st_before.st_mtime_ns == st_after.st_mtime_ns) and (
                st_before.st_size == st_after.st_size
            )
            entries.append(
                ManifestAuditEntry(
                    repo_name=child.name,
                    manifest_name="artifacts/phase1_report.json",
                    byte_size=len(raw_bytes),
                    sha256=digest,
                    valid_json=valid_json,
                    non_finite_values=nf_count,
                    top_level_keys=top_keys,
                    read_only_verified=ro_ok,
                )
            )

    return ConstellationManifestAuditReport(
        manifest_count=len(entries),
        valid_json_count=sum(1 for e in entries if e.valid_json),
        total_non_finite_values=sum(e.non_finite_values for e in entries),
        zero_sibling_writes_verified=all(e.read_only_verified for e in entries),
        entries=tuple(entries),
    )
