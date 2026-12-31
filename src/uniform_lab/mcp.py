"""Line-delimited MCP over stdio. No client-supplied commands or output paths."""

from __future__ import annotations

import json
import sys
from pathlib import Path
from typing import Any, BinaryIO, TextIO

from tools.uniform_cert import verify_certificate
from tools.uniform_cert.strict import unique
from tools.uniform_cert.verifier import MAX_CERT_BYTES, _check_json_depth
from tools.uniform_interop.witnesses import export

from . import __version__
from .workbench import ROOT, diff

DOC = {
    "oneOf": [
        {"type": "object"},
        {"type": "string", "description": "Repository-relative certificate path"},
    ]
}
TOOLS: dict[str, tuple[str, dict[str, Any]]] = {
    "verify_certificate": (
        "Verify an inline certificate or a bundled receipt",
        {"certificate": DOC},
    ),
    "list_benchmarks": ("List the checked-in benchmark manifest", {}),
    "run_float_audit": ("Audit trusted arithmetic sources", {}),
    "run_trust_audit": ("Check release claims against live certificate replay", {}),
    "export_farkas_sturm": (
        "Return a verified auxiliary certificate",
        {"kind": {"type": "string", "enum": ["farkas", "sturm"]}, "data": {"type": "object"}},
    ),
    "diff_certificates": ("Return exact deltas B minus A", {"a": DOC, "b": DOC}),
}


def reject(token: str) -> None:
    raise ValueError(f"non-integer JSON number {token}")


def decode(raw: bytes) -> dict[str, Any]:
    if len(raw) > MAX_CERT_BYTES:
        raise ValueError("message too large")
    doc = json.loads(
        raw.decode("utf-8"), object_pairs_hook=unique, parse_constant=reject, parse_float=reject
    )
    if not isinstance(doc, dict):
        raise ValueError("expected JSON object")
    _check_json_depth(doc, max_depth=36)
    return doc


def document(value: Any) -> dict[str, Any]:
    if isinstance(value, dict):
        return value
    if not isinstance(value, str) or "\\" in value or ":" in value:
        raise ValueError("invalid certificate path")
    relative = Path(value)
    if relative.is_absolute() or ".." in relative.parts or not relative.name.endswith(".cert.json"):
        raise ValueError("invalid certificate path")
    allowed = {ROOT / "benchmarks/certs", ROOT / "certificates"}
    if (ROOT / relative).parent not in allowed:
        raise ValueError("certificate outside bundled directories")
    path = (ROOT / relative).resolve(strict=True)
    if path.parent not in allowed or not path.is_file():
        raise ValueError("certificate outside bundled directories")
    with path.open("rb") as handle:
        return decode(handle.read(MAX_CERT_BYTES + 1))


def call(name: str, args: dict[str, Any]) -> dict[str, Any]:
    if name not in TOOLS or not isinstance(args, dict) or args.keys() != TOOLS[name][1].keys():
        raise ValueError("unknown tool or invalid arguments")
    if name == "verify_certificate":
        return verify_certificate(document(args["certificate"])).to_dict()
    if name == "list_benchmarks":
        with (ROOT / "benchmarks/manifest.json").open("rb") as handle:
            return decode(handle.read(MAX_CERT_BYTES + 1))
    if name == "diff_certificates":
        return diff(document(args["a"]), document(args["b"]))
    if name == "export_farkas_sturm":
        if not isinstance(args["data"], dict):
            raise ValueError("expected object")
        return export(args["kind"], args["data"])
    if not (ROOT / "scripts/check_trust_boundary.py").is_file():
        raise ValueError("requires a checkout")
    if str(ROOT) not in sys.path:
        sys.path.insert(0, str(ROOT))
    if name == "run_float_audit":
        from scripts.check_no_float_in_exact import audit

        return audit()
    from scripts.check_trust_boundary import audit as trust

    return trust()


def error(request_id: Any, code: int, message: str) -> dict[str, Any]:
    return {"jsonrpc": "2.0", "id": request_id, "error": {"code": code, "message": message}}


def respond(req: dict[str, Any]) -> dict[str, Any] | None:
    ident = req.get("id")
    method = req.get("method")
    params = req.get("params", {})
    if (
        req.get("jsonrpc") != "2.0"
        or not isinstance(method, str)
        or type(ident) not in (str, int, type(None))
    ):
        return error(None, -32600, "Invalid request")
    if "id" not in req:
        return None
    if not isinstance(params, dict):
        return error(ident, -32602, "Invalid parameters")
    result: dict[str, Any]
    if method == "initialize":
        version = params.get("protocolVersion")
        result = {
            "protocolVersion": version
            if version in ("2024-11-05", "2025-03-26", "2025-06-18", "2025-11-25")
            else "2025-06-18",
            "capabilities": {"tools": {"listChanged": False}},
            "serverInfo": {"name": "uniform", "version": __version__},
        }
    elif method == "ping":
        result = {}
    elif method == "tools/list":
        result = {
            "tools": [
                {
                    "name": name,
                    "description": description,
                    "annotations": {"readOnlyHint": True, "openWorldHint": False},
                    "inputSchema": {
                        "type": "object",
                        "properties": props,
                        "required": list(props),
                        "additionalProperties": False,
                    },
                }
                for name, (description, props) in TOOLS.items()
            ]
        }
    elif method == "tools/call":
        name = params.get("name")
        if not isinstance(name, str) or name not in TOOLS:
            return error(ident, -32602, "Unknown tool")
        try:
            data = call(name, params.get("arguments", {}))
            result = {
                "content": [{"type": "text", "text": json.dumps(data, sort_keys=True)}],
                "structuredContent": data,
                "isError": False,
            }
        except (
            ValueError,
            KeyError,
            TypeError,
            ArithmeticError,
            IndexError,
            RecursionError,
            AttributeError,
        ) as exc:
            result = {"isError": True, "content": [{"type": "text", "text": str(exc)}]}
        except (ImportError, OSError, RuntimeError):
            result = {
                "isError": True,
                "content": [{"type": "text", "text": "Repository resource unavailable"}],
            }
    else:
        return error(ident, -32601, "Method not found")
    return {"jsonrpc": "2.0", "id": ident, "result": result}


def serve(reader: BinaryIO, writer: TextIO) -> int:
    while line := reader.readline(MAX_CERT_BYTES + 2):
        try:
            if len(line.rstrip(b"\r\n")) > MAX_CERT_BYTES:
                while line and not line.endswith(b"\n"):
                    line = reader.readline(MAX_CERT_BYTES + 2)
                raise ValueError("message too large")
            response = respond(decode(line.rstrip(b"\r\n")))
        except (ValueError, RecursionError):
            response = error(None, -32700, "Invalid or oversized JSON")
        if response is not None:
            writer.write(json.dumps(response, sort_keys=True, separators=(",", ":")) + "\n")
            writer.flush()
    return 0
