"""Phase 11 receipts cannot substitute another audited theorem for the claimed result."""

import json
import shutil
from pathlib import Path

import pytest

from scripts.build_cert_bundle import REPO_ROOT, verify_theorem_receipts


def test_phase11_receipt_substitution(tmp_path: Path) -> None:
    folder = tmp_path / "certificates"
    folder.mkdir()
    for path in (REPO_ROOT / "certificates").glob("*.receipt.json"):
        shutil.copy(path, folder)
    shutil.copy(REPO_ROOT / "THEOREMS.md", tmp_path)
    assert verify_theorem_receipts(tmp_path) == 3
    dag = folder / "phase11_dag.receipt.json"
    doc = json.loads(dag.read_bytes())
    doc["provenance"]["lean_theorems"] = ["Uniform.Phase11.Frontier.cycleReceipt"]
    dag.write_bytes(json.dumps(doc).encode())
    with pytest.raises(ValueError, match="Invalid theorem receipt"):
        verify_theorem_receipts(tmp_path)
    dag.unlink()
    with pytest.raises(ValueError, match="missing Phase 11 receipt"):
        verify_theorem_receipts(tmp_path)
