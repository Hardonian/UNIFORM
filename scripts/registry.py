"""Refresh the certificate inventory and proposed benchmark slots."""

import hashlib
import json
from pathlib import Path


def generate(root: Path) -> None:
    records = []
    for folder in ("benchmarks/certs", "certificates"):
        paths = root / folder
        for path in sorted([*paths.glob("*.cert.json"), *paths.glob("*.receipt.json")]):
            data = path.read_bytes()
            doc = json.loads(data)
            prov = doc["provenance"]
            records.append(
                {
                    "path": path.relative_to(root).as_posix(),
                    "id": doc["certificate_id"],
                    "sha256": hashlib.sha256(data).hexdigest(),
                    "tier": prov["verification_status"],
                    "theorems": prov["lean_theorems"],
                }
            )
    base = json.loads((root / "benchmarks/manifest.json").read_text("utf8"))["entries"]
    entries = [{"id": e["id"], "tier": e["lean_status"], "difficulty": "reference"} for e in base]
    for i in range(len(entries), 100):
        entries.append(
            {
                "id": f"proposed-{i + 1:03d}",
                "tier": "PROPOSED",
                "difficulty": ["introductory", "intermediate", "advanced"][i % 3],
            }
        )
    for name, value in [
        ("certificates/registry.json", records),
        ("benchmarks/UNIFORM-Bench-100.json", entries),
    ]:
        (root / name).write_text(json.dumps(value, indent=2) + "\n", encoding="utf8", newline="\n")


if __name__ == "__main__":
    generate(Path(__file__).resolve().parents[1])
