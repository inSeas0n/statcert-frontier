"""Tests for Cohort B Channel-1 strictly read-only SQLite & Constellation manifest auditing."""

from __future__ import annotations

import json
import sqlite3
from pathlib import Path

from statcert import audit_constellation_manifests, audit_ev_calibration_db


def _create_fixture_ev_db(db_path: Path) -> None:
    conn = sqlite3.connect(str(db_path))
    try:
        conn.execute(
            """
            CREATE TABLE ev_predictions (
                prediction_id TEXT PRIMARY KEY,
                created_utc TEXT NOT NULL,
                domain TEXT NOT NULL,
                candidate_id TEXT NOT NULL,
                regime TEXT NOT NULL,
                predicted_p REAL NOT NULL,
                predicted_ev REAL NOT NULL,
                predicted_voi REAL,
                bottleneck_cost REAL,
                shrinkage_mult REAL,
                resolved_utc TEXT,
                realized_outcome REAL,
                realized_value REAL,
                metadata_json TEXT
            )
            """
        )
        rows = [
            ("p1", "2026-12-01", "main_dom", "c1", "budget", 0.8, 1.0, 0.2, 0.1, 1.0, "2026-12-02", 1.0, 1.0, "{}"),
            ("p2", "2026-12-01", "main_dom", "c2", "budget", 0.7, 0.9, 0.2, 0.1, 1.0, "2026-12-02", 1.0, 1.0, "{}"),
            ("p3", "2026-12-01", "main_dom", "c3", "budget", 0.6, 0.8, 0.2, 0.1, 1.0, "2026-12-02", 1.0, 1.0, "{}"),
            ("p4", "2026-12-01", "main_dom", "c4", "budget", 0.8, 1.1, 0.2, 0.1, 1.0, "2026-12-02", 1.0, 1.0, "{}"),
            ("p5", "2026-12-01", "main_dom", "c5", "budget", 0.7, 0.7, 0.2, 0.1, 1.0, "2026-12-02", 0.0, 0.0, "{}"),
            ("p6", "2026-12-01", "rare_dom", "c6", "budget", 0.7, 0.7, 0.2, 0.1, 1.0, "2026-12-02", 1.0, 1.0, "{}"),
            ("p7", "2026-12-01", "rare_dom", "c7", "budget", 0.7, 0.7, 0.2, 0.1, 1.0, "2026-12-02", 1.0, 1.0, "{}"),
            ("p8", "2026-12-01", "rare_dom", "c8", "budget", 0.7, 0.7, 0.2, 0.1, 1.0, None, None, None, "{}"),
        ]
        conn.executemany(
            "INSERT INTO ev_predictions VALUES (?,?,?,?,?,?,?,?,?,?,?,?,?,?)",
            rows,
        )
        conn.commit()
    finally:
        conn.close()


def test_ev_calibration_audit_readonly_and_thin_support_fixture(tmp_path: Path) -> None:
    db_path = tmp_path / "ev_calibration.sqlite"
    _create_fixture_ev_db(db_path)

    rep = audit_ev_calibration_db(db_path)
    assert rep.exists is True
    assert rep.read_only_verified is True
    assert rep.all_checks_passed is True
    assert rep.total_rows == 8
    assert rep.resolved_rows == 7
    assert rep.unresolved_rows == 1
    assert rep.non_finite_cells == 0
    assert rep.duplicate_prediction_ids == 0
    assert rep.thin_support_domains == ("rare_dom",)
    by_dom = {d.domain: d for d in rep.domains}
    assert by_dom["main_dom"].displayed_win_rate is not None
    assert by_dom["rare_dom"].thin_support is True
    assert by_dom["rare_dom"].displayed_win_rate is None
    assert by_dom["rare_dom"].raw_win_rate == 1.0


def test_constellation_manifest_audit_readonly_fixture(tmp_path: Path) -> None:
    for idx in range(12):
        art = tmp_path / f"demo{idx:02d}-frontier" / "artifacts"
        art.mkdir(parents=True)
        (art / "phase1_report.json").write_text(
            json.dumps({"repo": f"demo{idx:02d}-frontier", "passed": True, "score": 1.0}),
            encoding="utf-8",
        )
    # Excluded self repo
    self_art = tmp_path / "statcert-frontier" / "artifacts"
    self_art.mkdir(parents=True)
    (self_art / "phase1_report.json").write_text(json.dumps({"self": True}), encoding="utf-8")

    rep = audit_constellation_manifests(tmp_path)
    assert rep.manifest_count == 12
    assert rep.valid_json_count == 12
    assert rep.total_non_finite_values == 0
    assert rep.zero_sibling_writes_verified is True
    assert all(e.repo_name != "statcert-frontier" for e in rep.entries)


def test_missing_ev_db_returns_clean_report(tmp_path: Path) -> None:
    rep = audit_ev_calibration_db(tmp_path / "does_not_exist.sqlite")
    assert rep.exists is False
    assert rep.read_only_verified is True
    assert rep.all_checks_passed is False
