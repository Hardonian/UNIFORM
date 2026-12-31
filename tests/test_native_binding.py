from pathlib import Path

import pytest

from uniform_lab.native import verify


def test_native_parity():
    pytest.importorskip("uniform_rs")
    for path in Path("certificates").glob("*.cert.json"):
        assert verify(path) == verify(path, native=False)
