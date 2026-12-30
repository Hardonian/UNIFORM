"""Command-line interface for standalone ``uniform-cert`` verification."""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path

from .verifier import verify_certificate_file


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        prog="uniform-cert",
        description="Standalone pure-Python exact verifier for uniform-cert-v1 certificates.",
    )
    sub = parser.add_subparsers(dest="command", required=True)
    verify_cmd = sub.add_parser("verify", help="Verify one or more uniform-cert-v1 JSON files.")
    verify_cmd.add_argument(
        "files", nargs="+", type=Path, help="Certificate JSON file(s) to verify."
    )
    verify_cmd.add_argument(
        "--json", dest="json_output", action="store_true", help="Emit JSON output."
    )
    verify_cmd.add_argument(
        "--require-signature",
        action="store_true",
        help="Fail unless a valid Ed25519 signature block is present.",
    )
    return parser


def main(argv: list[str] | None = None) -> int:
    parser = build_parser()
    args = parser.parse_args(argv)
    if args.command == "verify":
        results = [
            verify_certificate_file(path, require_signature=args.require_signature)
            for path in args.files
        ]
        all_ok = all(r.ok for r in results)
        if args.json_output:
            payload = {
                "schema": "uniform.cert_verify.v1",
                "status": "PASS" if all_ok else "FAIL",
                "ok": all_ok,
                "count": len(results),
                "results": [r.to_dict() for r in results],
            }
            print(json.dumps(payload, indent=2, sort_keys=True))
        else:
            for path, res in zip(args.files, results, strict=True):
                if res.ok:
                    print(
                        f"PASS {path} [{res.certificate_id}] "
                        f"kind={res.certificate_kind} family={res.game_family} "
                        f"regret={res.computed_max_regret} eps={res.declared_epsilon}"
                    )
                else:
                    print(f"FAIL {path} [{res.certificate_id}]:", file=sys.stderr)
                    for err in res.errors:
                        print(f"  - {err}", file=sys.stderr)
        return 0 if all_ok else 1
    return 2


if __name__ == "__main__":
    raise SystemExit(main())
