"""Optional Ed25519 detached signing and verification for ``uniform-cert-v1`` certificates.

Uses ``cryptography`` lazily when invoked so the core verifier stays 100% Python stdlib.
"""

from __future__ import annotations

import base64
import hashlib
import importlib
import json
from collections.abc import Mapping
from typing import Any


class SignatureError(ValueError):
    """Raised when Ed25519 signing or verification fails."""


def canonical_signing_bytes(certificate: Mapping[str, Any]) -> bytes:
    """Serialize certificate payload (excluding ``signature``) deterministically."""
    payload = {k: v for k, v in certificate.items() if k != "signature"}
    text = json.dumps(payload, sort_keys=True, separators=(",", ":"), ensure_ascii=True)
    return text.encode("utf-8")


def payload_sha256(certificate: Mapping[str, Any]) -> str:
    return hashlib.sha256(canonical_signing_bytes(certificate)).hexdigest()


def _import_ed25519() -> Any:
    try:
        return importlib.import_module("cryptography.hazmat.primitives.asymmetric.ed25519")
    except ImportError as exc:
        raise SignatureError(
            "Ed25519 signing/verification requires optional dependency 'cryptography'"
        ) from exc


def sign_certificate_ed25519(
    certificate: Mapping[str, Any],
    private_key_raw: bytes,
    *,
    key_id: str | None = None,
) -> dict[str, Any]:
    """Return a copy of ``certificate`` with an attached Ed25519 ``signature`` block."""
    ed25519 = _import_ed25519()
    if len(private_key_raw) != 32:
        raise SignatureError("Ed25519 raw private key must be exactly 32 bytes")
    priv = ed25519.Ed25519PrivateKey.from_private_bytes(private_key_raw)
    pub_raw = priv.public_key().public_bytes_raw()
    msg = canonical_signing_bytes(certificate)
    sig = priv.sign(msg)
    sig_block: dict[str, Any] = {
        "algorithm": "Ed25519",
        "public_key_b64": base64.b64encode(pub_raw).decode("ascii"),
        "signature_b64": base64.b64encode(sig).decode("ascii"),
        "payload_sha256": hashlib.sha256(msg).hexdigest(),
    }
    if key_id is not None:
        sig_block["key_id"] = key_id
    out = dict(certificate)
    out["signature"] = sig_block
    return out


def verify_certificate_signature(certificate: Mapping[str, Any]) -> bool:
    """Verify the attached Ed25519 ``signature`` block if present.

    Raises :class:`SignatureError` if the signature block is malformed, mismatched, or invalid.
    Returns True if valid, or False if no signature block is attached.
    """
    sig_block = certificate.get("signature")
    if sig_block is None:
        return False
    if not isinstance(sig_block, Mapping):
        raise SignatureError("signature block must be an object")
    if sig_block.get("algorithm") != "Ed25519":
        raise SignatureError(f"unsupported signature algorithm: {sig_block.get('algorithm')!r}")
    msg = canonical_signing_bytes(certificate)
    digest = hashlib.sha256(msg).hexdigest()
    if sig_block.get("payload_sha256") != digest:
        raise SignatureError("signature payload_sha256 mismatch")
    ed25519 = _import_ed25519()
    try:
        pub_raw = base64.b64decode(str(sig_block["public_key_b64"]), validate=True)
        sig_raw = base64.b64decode(str(sig_block["signature_b64"]), validate=True)
        pub = ed25519.Ed25519PublicKey.from_public_bytes(pub_raw)
        pub.verify(sig_raw, msg)
    except Exception as exc:
        raise SignatureError(f"Ed25519 signature verification failed: {exc}") from exc
    return True
