import pytest
from tools.uniform_cert.v2 import check_links, digest, promote, encode
from uniform_lab.offline import bundle
from uniform_lab.workbench import ROOT


def test_link_and_promotion():
    doc = {"status": "PROPOSED", "claims": [{"theorem": "T"}]}
    with pytest.raises(ValueError):
        promote(doc, "LEAN_VERIFIED", "skip")
    doc = promote(promote(doc, "ORACLE_VERIFIED", "oracle"), "LEAN_VERIFIED", "kernel")
    with pytest.raises(ValueError):
        check_links(doc, {"ok": True, "theorems": []})
    check_links(doc, {"ok": True, "theorems": ["T"]})
    assert digest(doc) == digest(dict(reversed(doc.items())))


def test_cbor():
    cbor = pytest.importorskip("cbor2")
    assert cbor.loads(encode({"x": 1}, binary=True)) == {"x": 1}


def test_reproducible_offline(tmp_path):
    a, b = tmp_path / "a", tmp_path / "b"
    for p in (a, b):
        assert not bundle(ROOT, p)["signed"]
    assert a.read_bytes() == b.read_bytes()
