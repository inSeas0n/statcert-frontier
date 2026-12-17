"""StatCert v1.0.0 command-line interface."""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path

from statcert.channel1_audit import audit_constellation_manifests, audit_ev_calibration_db
from statcert.ir import StatCertViolation, StudyProtocol
from statcert.lean_emitter import emit_study_certificate_lean
from statcert.shim import audit_eval_manifest, certify_study_protocol
from statcert.verify import verify_golden_vectors
from statcert.ville_simon import SIMON_1989_TABLE, verify_simon_design


def _build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        prog="statcert",
        description="StatCert v1.0.0: Proof-Carrying Study-Design & Statistical Soundness Certifier.",
    )
    sub = parser.add_subparsers(dest="command", required=True)

    p_gv = sub.add_parser("verify-golden", help="Run 3-way Lean/Python/C++ golden verification.")
    p_gv.add_argument("--golden", type=Path, default=None, help="Path to golden_vectors.json.")
    p_gv.add_argument("--no-native", action="store_true", help="Skip native DLL check.")

    p_cert = sub.add_parser("certify", help="Certify a JSON StudyProtocol under ST1-ST5.")
    p_cert.add_argument("protocol_json", type=Path, help="Path to StudyProtocol JSON file.")
    p_cert.add_argument("--emit-lean", type=Path, default=None, help="Optional output .lean file.")

    p_man = sub.add_parser("audit-manifest", help="Audit a JSON EvalManifest under Law 5A1.")
    p_man.add_argument("manifest_json", type=Path, help="Path to EvalManifest JSON file.")
    p_man.add_argument("--no-native", action="store_true", help="Force Python bootstrap fallback.")

    p_ch1 = sub.add_parser("audit-channel1", help="Read-only Channel-1 EV DB & Constellation audit.")
    p_ch1.add_argument("--db", type=Path, default=None, help="Path to ev_calibration.sqlite.")
    p_ch1.add_argument("--constellation-root", type=Path, default=None, help="Constellation root.")

    sub.add_parser("simon-table", help="Verify canonical Simon (1989) two-stage table exactly.")
    return parser


def main(argv: list[str] | None = None) -> int:
    parser = _build_parser()
    args = parser.parse_args(argv)
    try:
        if args.command == "verify-golden":
            rep = verify_golden_vectors(
                golden_path=args.golden,
                require_native=not args.no_native,
                raise_on_failure=True,
            )
            print(json.dumps(rep.to_dict(), indent=2))
            return 0

        if args.command == "certify":
            raw = json.loads(args.protocol_json.read_text(encoding="utf-8"))
            proto = StudyProtocol.from_dict(raw)
            rep = certify_study_protocol(proto, raise_on_violation=True)
            if args.emit_lean is not None:
                lean_src = emit_study_certificate_lean(proto)
                args.emit_lean.write_text(lean_src, encoding="utf-8", newline="\n")
            print(json.dumps(rep.to_dict(), indent=2))
            return 0

        if args.command == "audit-manifest":
            raw = json.loads(args.manifest_json.read_text(encoding="utf-8"))
            rep = audit_eval_manifest(
                raw, use_native=not args.no_native, raise_on_violation=True
            )
            print(json.dumps(rep.to_dict(), indent=2))
            return 0

        if args.command == "audit-channel1":
            ev_rep = audit_ev_calibration_db(args.db)
            con_rep = audit_constellation_manifests(args.constellation_root)
            print(
                json.dumps(
                    {
                        "ev_calibration": ev_rep.to_dict(),
                        "constellation_manifests": con_rep.to_dict(),
                    },
                    indent=2,
                )
            )
            return 0 if ev_rep.read_only_verified and con_rep.zero_sibling_writes_verified else 1

        if args.command == "simon-table":
            rows = []
            all_ok = True
            for d in SIMON_1989_TABLE:
                r = verify_simon_design(d, cross_check_sympy=True, raise_on_violation=False)
                all_ok = all_ok and r.certified
                rows.append(
                    {
                        "name": d.name,
                        "kind": d.design_kind,
                        "n1": d.n1,
                        "r1": d.r1,
                        "n2": d.n2,
                        "r": d.r,
                        "type1": round(float(r.type1_exact), 6),
                        "power": round(float(r.power_exact), 6),
                        "sympy_parity_ok": r.sympy_parity_ok,
                        "certified": r.certified,
                    }
                )
            print(json.dumps({"all_passed": all_ok, "count": len(rows), "designs": rows}, indent=2))
            return 0 if all_ok else 1
    except StatCertViolation as exc:
        print(
            json.dumps(
                {"certified": False, "code": exc.code, "law": exc.law, "message": exc.message},
                indent=2,
            ),
            file=sys.stderr,
        )
        return 2
    return 1


if __name__ == "__main__":
    raise SystemExit(main())
