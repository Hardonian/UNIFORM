import pytest

from tools.uniform_cert.v2 import check_links, digest, encode, promote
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


def test_signed_archive(tmp_path):
    import json
    import tarfile

    from tools.uniform_cert.signing import verify_certificate_signature

    pytest.importorskip("cryptography")
    key = tmp_path / "key"
    key.write_bytes(bytes(range(32)))
    dest = tmp_path / "archive.tar"
    assert bundle(ROOT, dest, key)["signed"]
    with tarfile.open(dest) as archive:
        signed = json.load(archive.extractfile("manifest.json"))
        assert verify_certificate_signature(signed)
        assert signed["SHA256SUMS"].encode() == archive.extractfile("SHA256SUMS").read()


def test_statement_change():
    from tools.uniform_cert.v2 import changes, check_statements

    doc = {"certificate_id": "abc", "claims": [{"theorem": "T", "statement_sha256": "a" * 64}]}
    check_statements(doc, {"T": "a" * 64})
    with pytest.raises(ValueError):
        check_statements(doc, {"T": "b" * 64})
    assert set(changes(doc, {**doc, "claims": []})) == {"claims"}
