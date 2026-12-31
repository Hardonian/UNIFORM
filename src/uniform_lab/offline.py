"""Deterministic tar containing the standalone Python verifier."""

import hashlib
import io
import tarfile
from pathlib import Path
from typing import Any

from tools.uniform_cert.signing import sign_certificate_ed25519
from tools.uniform_cert.v2 import encode


def bundle(root: Path, output: Path, key: Path | None = None) -> dict[str, Any]:
    files = {
        path.relative_to(root).as_posix(): path.read_bytes()
        for pattern in (
            "tools/__init__.py",
            "tools/uniform_cert/*.py",
            "certificates/*.cert.json",
            "schemas/*.schema.json",
        )
        for path in root.glob(pattern)
    }
    if not any(p.endswith(".cert.json") for p in files):
        raise FileNotFoundError("no certificates")
    files["verify.py"] = b"""import hashlib, pathlib, subprocess, sys
for row in pathlib.Path('SHA256SUMS').read_text().splitlines():
    digest,name=row.split('  ',1)
    if hashlib.sha256(pathlib.Path(name).read_bytes()).hexdigest()!=digest:
        raise SystemExit('checksum mismatch '+name)
raise SystemExit(subprocess.call([sys.executable,'-m','tools.uniform_cert','verify',
    *map(str,sorted(pathlib.Path('certificates').glob('*.cert.json')))]))
"""
    sums = "".join(
        f"{hashlib.sha256(data).hexdigest()}  {name}\n" for name, data in sorted(files.items())
    )
    files["SHA256SUMS"] = sums.encode()
    if key:
        files["manifest.json"] = encode(
            sign_certificate_ed25519({"SHA256SUMS": sums}, key.read_bytes())
        )
    with tarfile.open(output, "w") as archive:
        for name, data in sorted(files.items()):
            info = tarfile.TarInfo(name)
            info.size = len(data)
            archive.addfile(info, io.BytesIO(data))
    return {"path": str(output), "signed": bool(key), "files": len(files)}
