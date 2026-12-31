"""Preview synchronized version edits. Regenerate scorecard and checksums after applying."""

import argparse
import difflib
import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def plan(tag: str, root: Path = ROOT) -> dict[str, str]:
    release = tag.removeprefix("v")
    if not re.fullmatch(r"\d+\.\d+\.\d+(?:-rc\d+)?", release):
        raise ValueError("expected X.Y.Z or X.Y.Z-rcN")
    pep = release.replace("-rc", "rc")

    def read(name: str) -> str:
        return (root / name).read_text(encoding="utf-8")

    zenodo = json.loads(read(".zenodo.json"))
    zenodo["version"] = release
    changes = {
        "VERSION": release + "\n",
        ".zenodo.json": json.dumps(zenodo, indent=2, ensure_ascii=False) + "\n",
    }
    for name, pattern, replacement in [
        ("pyproject.toml", r'^version = ".*?"', f'version = "{pep}"'),
        ("src/uniform_lab/__init__.py", r'^__version__ = ".*?"', f'__version__ = "{pep}"'),
        (
            "scripts/build_cert_bundle.py",
            r'^RELEASE_VERSION = ".*?"',
            f'RELEASE_VERSION = "{release}"',
        ),
        ("CITATION.cff", r"^version: .*", f'version: "{release}"'),
        ("uv.lock", r'(?<=name = "uniform-lab"\n)version = ".*?"', f'version = "{pep}"'),
        ("README.md", r"(?<=Release Notes \(\x60)v[\d.rc-]+", f"v{release}"),
    ]:
        updated, n = re.subn(pattern, replacement, read(name), flags=re.MULTILINE)
        if n != 1:
            raise ValueError(f"expected one release field in {name}, found {n}")
        changes[name] = updated
    changes["README.md"] = re.sub(
        r"\x60[\d.rc-]+\x60 is the API-stabilization release candidate",
        f"\x60{pep}\x60 is the API-stabilization release candidate",
        changes["README.md"],
    )
    return changes


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("version")
    parser.add_argument("--apply", action="store_true")
    args = parser.parse_args()
    for name, after in plan(args.version).items():
        path = ROOT / name
        before = path.read_text(encoding="utf-8") if path.exists() else ""
        if args.apply and before != after:
            path.write_text(after, encoding="utf-8", newline="\n")
        else:
            print(
                "".join(
                    difflib.unified_diff(
                        before.splitlines(True),
                        after.splitlines(True),
                        fromfile="a/" + name,
                        tofile="b/" + name,
                    )
                ),
                end="",
            )
