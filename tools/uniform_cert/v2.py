"""Additive claim records. Serialization or lifecycle labels never imply replay."""

import hashlib
import importlib
import json
from typing import Any

TIERS = ("PROPOSED", "ORACLE_VERIFIED", "LEAN_VERIFIED")


def encode(doc: dict[str, Any], *, binary: bool = False) -> bytes:
    from .numbers import reject_floats

    reject_floats(doc)
    raw = json.dumps(doc, sort_keys=True, separators=(",", ":"), allow_nan=False).encode()
    if binary:
        try:
            return bytes(importlib.import_module("cbor2").dumps(doc, canonical=True))
        except ImportError as exc:
            raise RuntimeError("install cbor2 for canonical CBOR") from exc
    return raw


def digest(doc: dict[str, Any], *, binary: bool = False) -> str:
    return hashlib.sha256(encode(doc, binary=binary)).hexdigest()


def promote(doc: dict[str, Any], target: str, evidence: str) -> dict[str, Any]:
    previous = doc["status"]
    if not evidence.strip() or TIERS.index(target) != TIERS.index(previous) + 1:
        raise ValueError("promotion requires adjacent tiers and an evidence reference")
    event = {"previous": previous, "current": target, "evidence": evidence}
    return {**doc, "status": target, "history": [*doc.get("history", []), event]}


def check_links(doc: dict[str, Any], audit: dict[str, Any]) -> None:
    provenance = doc.get("provenance", {})
    if doc.get("status", provenance.get("verification_status")) != "LEAN_VERIFIED":
        return
    names = provenance.get("lean_theorems") or [claim["theorem"] for claim in doc.get("claims", [])]
    if not audit["ok"] or not names or set(names) - set(audit["theorems"]):
        raise ValueError(f"unclean audit or missing links: {set(names) - set(audit['theorems'])}")


def check_statements(doc: dict[str, Any], hashes: dict[str, str]) -> None:
    """Compare each claim with a trusted canonical Lean type digest."""
    for claim in doc["claims"]:
        name = claim["theorem"]
        if name not in hashes or hashes[name] != claim["statement_sha256"]:
            raise ValueError(f"missing or changed statement for {name}")


def changes(before: dict[str, Any], after: dict[str, Any]) -> dict[str, Any]:
    if before["certificate_id"] != after["certificate_id"]:
        raise ValueError("different certificate identities")
    return {
        k: {"before": before.get(k), "after": after.get(k)}
        for k in sorted(before.keys() | after.keys())
        if before.get(k) != after.get(k)
    }
