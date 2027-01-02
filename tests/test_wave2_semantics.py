import json
import re
import subprocess
from pathlib import Path

import pytest

from scripts.release_parity import find_lake
from uniform_lab.lean_exporter import export_semantic


@pytest.mark.lean
def test_semantics():
    codes = []
    for stem in ("cyclic_3p_period3_witness", "p5_sturm_solan_vieille_exact"):
        cert = json.loads(Path(f"certificates/{stem}.cert.json").read_text("utf8"))
        codes.append(export_semantic(cert))
        with pytest.raises(ValueError):
            export_semantic(cert | {"extra": 1})
    if not Path("lean/.lake/build/lib/lean/Uniform/Cert/QuotientField.olean").exists():
        pytest.skip("build Uniform first")
    code = "import Uniform.Audit.Interface\nimport Uniform.Cert.QuotientField\n" + "\n".join(
        x.split("\n", 1)[1] for x in codes
    )
    result = subprocess.run(
        [find_lake(), "env", "lean", "-DwarningAsError=true", "-DautoImplicit=false", "--stdin"],
        cwd="lean",
        input=code,
        encoding="utf8",
        capture_output=True,
        timeout=300,
    )
    assert result.returncode == 0, result.stdout + result.stderr
    groups = re.findall(r"depends on axioms: \[([^\]]*)\]", result.stdout)
    assert len(groups) == 5
    assert all(
        set(re.split(r",\s*", g)) <= {"propext", "Classical.choice", "Quot.sound"} for g in groups
    )
