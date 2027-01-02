"""Build a static local manual from canonical sources and pinned WASM bindings."""

import shutil
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def main() -> None:
    out = ROOT.joinpath("scratch", "manual-source")
    out.mkdir(parents=True, exist_ok=True)
    for name in (
        "FIVE_MINUTES.md",
        "JOURNAL_REPLICATION.md",
        "API_STABILITY.md",
        "WAVE2.md",
        "replay.md",
        "replay.js",
        "THEOREMS.md",
    ):
        path = ROOT.joinpath(name) if name == "THEOREMS.md" else ROOT.joinpath("docs", name)
        source = path.read_text("utf8").replace(
            "[proof guide](docs/THEOREM_GUIDE.md)", "proof guide in docs/THEOREM_GUIDE.md"
        )
        out.joinpath("index.md" if name == "FIVE_MINUTES.md" else name).write_text(
            source, encoding="utf8", newline="\n"
        )
    shutil.copyfile(
        ROOT.joinpath("certificates", "two_player_absorbing_witness.cert.json"),
        out.joinpath("example.json"),
    )
    subprocess.run(
        [
            "cargo",
            "build",
            "--locked",
            "--manifest-path",
            "rust-scanner/Cargo.toml",
            "--target",
            "wasm32-unknown-unknown",
            "--lib",
            "--features",
            "wasm",
        ],
        cwd=ROOT,
        check=True,
    )
    subprocess.run(
        [
            "wasm-bindgen",
            "--target",
            "web",
            "--out-dir",
            str(out),
            "rust-scanner/target/wasm32-unknown-unknown/debug/uniform_scan.wasm",
        ],
        cwd=ROOT,
        check=True,
    )
    subprocess.run([sys.executable, "-m", "mkdocs", "build", "--strict"], cwd=ROOT, check=True)


if __name__ == "__main__":
    main()
