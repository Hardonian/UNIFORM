import json
from pathlib import Path

from uniform_lab.cert_ops import export_certificate_latex


def test_multistate_payoffs_and_edges():
    cert = json.loads(
        Path("benchmarks/certs/p4_two_state_non_absorbing_discounted.cert.json").read_text()
    )
    cert["game_definition"]["state_actions"]["s0"][0][0] = "x&_#"
    tex = export_certificate_latex(cert)
    assert tex.count(r"\begin{tabular}{lcc}") == 2
    assert r"x\&\_\#" in tex
    assert tex.count(r"\path[->]") == 4
    assert tex.count("loop above") == 2
    assert r"1 & 0,0 & $\frac{1}{2}$" in tex
    assert r"4 & 0,0 & $\frac{2}{3}$" in tex
