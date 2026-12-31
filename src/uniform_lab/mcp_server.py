"""Zero-dependency stdio JSON-RPC 2.0 Model Context Protocol (MCP) server for UNIFORM Lab."""

from __future__ import annotations

import json
import sys
from collections.abc import Mapping
from pathlib import Path
from typing import Any, TextIO

from . import __version__
from .cert_ops import (
    diff_certificates,
    doctor_fix_suggestions,
    export_certificate_latex,
    run_benchmark_suite,
    sturm_isolate_summary,
    verify_cert_document,
    verify_cert_paths,
)
from .io import dump_json, load_json
from .quitting import QuittingGame, normalize_profile, periodic_regret_certificate
from .server import _doctor_diagnostics

MCP_PROTOCOL_VERSION = "2024-11-05"


class _UnknownToolError(Exception):
    """Raised when tools/call names a tool not registered in TOOLS_SPEC."""

TOOLS_SPEC: list[dict[str, Any]] = [
    {
        "name": "verify_certificate",
        "description": (
            "Verify a uniform-cert-v1 JSON certificate with exact zero-float arithmetic "
            "(either by file path or inline certificate JSON object)."
        ),
        "inputSchema": {
            "type": "object",
            "properties": {
                "path": {"type": "string", "description": "Path to a uniform-cert-v1 JSON file."},
                "certificate": {
                    "type": "object",
                    "description": "Inline uniform-cert-v1 certificate JSON object.",
                },
            },
            "additionalProperties": False,
        },
    },
    {
        "name": "diff_certificates",
        "description": (
            "Compute an exact rational, Sturm-interval, and provenance diff between two "
            "uniform-cert-v1 certificate files."
        ),
        "inputSchema": {
            "type": "object",
            "required": ["left_path", "right_path"],
            "properties": {
                "left_path": {"type": "string"},
                "right_path": {"type": "string"},
            },
            "additionalProperties": False,
        },
    },
    {
        "name": "sturm_isolate_roots",
        "description": (
            "Exact zero-float Sturm root-isolation certification for a rational polynomial "
            "p(x) = sum_k c_k x^k on an open rational interval (lo, hi)."
        ),
        "inputSchema": {
            "type": "object",
            "required": ["poly_coeffs", "lo", "hi"],
            "properties": {
                "poly_coeffs": {
                    "type": "array",
                    "items": {"type": ["string", "integer"]},
                    "description": (
                        "Low-to-high exact rational coefficients, e.g. ['-1', '-1', '1']."
                    ),
                },
                "lo": {"type": ["string", "integer"]},
                "hi": {"type": ["string", "integer"]},
            },
            "additionalProperties": False,
        },
    },
    {
        "name": "periodic_regret",
        "description": (
            "Compute an exact rational periodic regret certificate for a finite quitting game "
            "and bounded-period profile."
        ),
        "inputSchema": {
            "type": "object",
            "required": ["game", "profile"],
            "properties": {
                "game": {"type": "object"},
                "profile": {"type": "array"},
            },
            "additionalProperties": False,
        },
    },
    {
        "name": "run_benchmarks",
        "description": "Run the repository exact-certificate benchmark suite.",
        "inputSchema": {
            "type": "object",
            "properties": {
                "generate": {
                    "type": "boolean",
                    "default": False,
                    "description": "Regenerate benchmark fixtures before verifying.",
                },
            },
            "additionalProperties": False,
        },
    },
    {
        "name": "export_latex",
        "description": (
            "Export a uniform-cert-v1 certificate as a publication-ready LaTeX table "
            "with exact rational fractions."
        ),
        "inputSchema": {
            "type": "object",
            "properties": {
                "path": {"type": "string"},
                "certificate": {"type": "object"},
            },
            "additionalProperties": False,
        },
    },
    {
        "name": "doctor_diagnostics",
        "description": (
            "Inspect local Python, Rust/Cargo, Lean 4/Lake, Z3, cvc5, and schema availability "
            "with actionable fix commands."
        ),
        "inputSchema": {
            "type": "object",
            "properties": {},
            "additionalProperties": False,
        },
    },
]


def _jsonrpc_result(req_id: Any, result: Any) -> dict[str, Any]:
    return {"jsonrpc": "2.0", "id": req_id, "result": result}


def _jsonrpc_error(req_id: Any, code: int, message: str) -> dict[str, Any]:
    return {"jsonrpc": "2.0", "id": req_id, "error": {"code": code, "message": message}}


def _dispatch_tool(name: str, arguments: Mapping[str, Any]) -> Any:
    if name == "verify_certificate":
        path = arguments.get("path")
        cert = arguments.get("certificate")
        if path is not None and cert is not None:
            raise ValueError("Provide either 'path' or 'certificate', not both")
        if path is not None:
            return verify_cert_paths([str(path)])[0]
        if isinstance(cert, Mapping):
            return verify_cert_document(cert)
        raise ValueError("Either 'path' or 'certificate' must be provided")

    if name == "diff_certificates":
        return diff_certificates(str(arguments["left_path"]), str(arguments["right_path"]))

    if name == "sturm_isolate_roots":
        raw_coeffs = arguments.get("poly_coeffs")
        if not isinstance(raw_coeffs, list):
            raise ValueError("'poly_coeffs' must be a list of exact rational strings or integers")
        return sturm_isolate_summary(raw_coeffs, arguments["lo"], arguments["hi"])

    if name == "periodic_regret":
        game = QuittingGame.from_dict(arguments["game"])
        profile = normalize_profile(game, arguments["profile"])
        return periodic_regret_certificate(game, profile).to_dict()

    if name == "run_benchmarks":
        generate = bool(arguments.get("generate", False))
        return run_benchmark_suite(generate=generate)

    if name == "export_latex":
        path = arguments.get("path")
        cert = arguments.get("certificate")
        if path is not None:
            loaded = load_json(Path(str(path)))
            if not isinstance(loaded, Mapping):
                raise ValueError("certificate file must contain a JSON object")
            return {"latex": export_certificate_latex(loaded)}
        if isinstance(cert, Mapping):
            return {"latex": export_certificate_latex(cert)}
        raise ValueError("Either 'path' or 'certificate' must be provided")

    if name == "doctor_diagnostics":
        diag = _doctor_diagnostics()
        return {"diagnostics": diag, "fixes": doctor_fix_suggestions(diag)}

    raise _UnknownToolError(f"Unknown tool: {name}")


def handle_mcp_message(msg: Any) -> dict[str, Any] | None:
    """Process a single decoded JSON-RPC 2.0 MCP message and return a response or None."""
    if not isinstance(msg, Mapping):
        return _jsonrpc_error(None, -32600, "Invalid Request: expected JSON object")

    req_id = msg.get("id")
    method = msg.get("method")
    if msg.get("jsonrpc") != "2.0" or not isinstance(method, str):
        return _jsonrpc_error(req_id, -32600, "Invalid Request: missing jsonrpc 2.0 or method")

    # Notifications (no id) require no response.
    if method.startswith("notifications/"):
        return None

    params = msg.get("params") or {}
    if not isinstance(params, Mapping):
        return _jsonrpc_error(req_id, -32602, "Invalid params: expected JSON object")

    if method == "initialize":
        return _jsonrpc_result(
            req_id,
            {
                "protocolVersion": MCP_PROTOCOL_VERSION,
                "capabilities": {"tools": {"listChanged": False}},
                "serverInfo": {"name": "uniform-lab", "version": __version__},
            },
        )

    if method == "ping":
        return _jsonrpc_result(req_id, {})

    if method == "tools/list":
        return _jsonrpc_result(req_id, {"tools": TOOLS_SPEC})

    if method == "tools/call":
        tool_name = params.get("name")
        arguments = params.get("arguments") or {}
        if not isinstance(tool_name, str) or not isinstance(arguments, Mapping):
            return _jsonrpc_error(req_id, -32602, "Invalid tools/call parameters")
        try:
            payload = _dispatch_tool(tool_name, arguments)
            return _jsonrpc_result(
                req_id,
                {
                    "content": [{"type": "text", "text": dump_json(payload).rstrip()}],
                    "structuredContent": payload,
                    "isError": False,
                },
            )
        except _UnknownToolError as exc:
            return _jsonrpc_error(req_id, -32601, str(exc))
        except (OSError, TypeError, ValueError, KeyError, OverflowError) as exc:
            return _jsonrpc_result(
                req_id,
                {
                    "content": [{"type": "text", "text": f"Error: {exc}"}],
                    "isError": True,
                },
            )

    return _jsonrpc_error(req_id, -32601, f"Method not found: {method}")


def serve_mcp_stdio(
    stdin: TextIO | None = None,
    stdout: TextIO | None = None,
) -> int:
    """Run the newline-delimited JSON-RPC 2.0 MCP server on stdio until EOF."""
    in_stream = stdin if stdin is not None else sys.stdin
    out_stream = stdout if stdout is not None else sys.stdout
    for raw_line in in_stream:
        line = raw_line.strip()
        if not line:
            continue
        try:
            msg = json.loads(line)
        except json.JSONDecodeError as exc:
            resp: dict[str, Any] | None = _jsonrpc_error(None, -32700, f"Parse error: {exc}")
        else:
            resp = handle_mcp_message(msg)
        if resp is not None:
            out_stream.write(json.dumps(resp, ensure_ascii=True) + "\n")
            out_stream.flush()
    return 0
