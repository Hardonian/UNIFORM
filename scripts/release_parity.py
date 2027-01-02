"""Check reviewed receipts in Python, Rust and Lean, then audit their theorem links."""

import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT), str(ROOT.joinpath("src"))]

from tools.uniform_cert import verify_certificate_file  # noqa: E402
from uniform_lab.native import verify  # noqa: E402


def find_lake() -> str:
    """Resolve the ``lake`` executable from ``PATH`` or ``$ELAN_HOME/bin``."""
    direct = shutil.which("lake")
    if direct:
        return direct
    elan_home = Path(os.environ.get("ELAN_HOME", Path.home() / ".elan"))
    for name in ("lake.exe", "lake"):
        candidate = elan_home / "bin" / name
        if candidate.is_file():
            return str(candidate)
    return "lake"


def main() -> None:
    lean = ROOT.joinpath("lean")
    lake = find_lake()
    paths = sorted(ROOT.joinpath("certificates").glob("*.cert.json"))
    if len(paths) != 7:
        raise ValueError("expected seven release certificates")
    subprocess.run([lake, "build", "Uniform", "uniform-verify"], cwd=lean, check=True)
    subprocess.run(
        [
            "cargo",
            "build",
            "--locked",
            "--manifest-path",
            "rust-scanner/Cargo.toml",
            "--bin",
            "uniform_cert_rs",
        ],
        cwd=ROOT,
        check=True,
    )
    exe = lean.joinpath(
        ".lake", "build", "bin", "uniform-verify.exe" if os.name == "nt" else "uniform-verify"
    )
    names = set()
    with tempfile.TemporaryDirectory() as directory:
        bad = Path(directory).joinpath("tampered.json")
        payload = json.loads(paths[0].read_text("utf8"))
        payload["max_unilateral_regret"]["num"] = "1"
        bad.write_text(json.dumps(payload), encoding="utf8", newline="\n")
        for path in [*paths, bad]:
            code = subprocess.run([str(exe), str(path)], cwd=lean).returncode
            results = [
                verify_certificate_file(path).ok,
                verify(path, native=False)["ok"],
                code == 0,
            ]
            if code not in (0, 1) or results != [path != bad] * 3:
                raise ValueError((path, results, code))
            print(path.name, results)
            if path != bad:
                names.update(json.loads(path.read_text("utf8"))["provenance"]["lean_theorems"])
    if not names or any(not re.fullmatch(r"Uniform[.][\w.]+", x) for x in names):
        raise ValueError("invalid theorem names")
    source = "import Uniform\n" + "".join(f"#print axioms {x}\n" for x in sorted(names))
    run = subprocess.run(
        [lake, "env", "lean", "--stdin"],
        cwd=lean,
        input=source,
        encoding="utf8",
        capture_output=True,
    )
    groups = re.findall(r"depends on axioms: \[([^\]]*)\]", run.stdout)
    if (
        run.returncode
        or len(groups) + run.stdout.count("does not depend on any axioms") != len(names)
        or any(
            set(re.split(r",\s*", g)) - {"propext", "Quot.sound", "Classical.choice"}
            for g in groups
        )
    ):
        raise ValueError(run.stdout + run.stderr)
    print("kernel links", len(names))


if __name__ == "__main__":
    main()
