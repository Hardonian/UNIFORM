import json
import subprocess
from pathlib import Path

import pytest


@pytest.fixture(scope="session")
def rust_binary():
    import shutil

    if not shutil.which("cargo"):
        pytest.skip("Cargo is unavailable")
    proc = subprocess.run(
        [
            "cargo",
            "build",
            "--manifest-path",
            "rust-scanner/Cargo.toml",
            "--bin",
            "uniform_cert_rs",
            "--message-format=json",
        ],
        check=True,
        text=True,
        capture_output=True,
    )
    return next(
        Path(o["executable"])
        for line in proc.stdout.splitlines()
        if (o := json.loads(line)).get("executable")
    )
