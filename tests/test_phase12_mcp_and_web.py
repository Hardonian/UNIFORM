"""Phase 12.4 tests: stdio MCP server and upgraded web workbench API endpoints."""

from __future__ import annotations

import io
import json
import threading
import urllib.error
import urllib.request
from pathlib import Path
from typing import Any

from uniform_lab.mcp_server import handle_mcp_message, serve_mcp_stdio
from uniform_lab.server import WorkbenchHTTPServer, WorkbenchRequestHandler

ROOT = Path(__file__).resolve().parents[1]
CERT_A = ROOT / "certificates" / "solan_vieille_4p_quitting.cert.json"
CERT_B = ROOT / "certificates" / "p5_sturm_3p_irrational.cert.json"


def _http_request(
    url: str,
    *,
    method: str = "GET",
    body: bytes | None = None,
    content_type: str | None = "application/json",
) -> tuple[int, dict[str, str], dict[str, Any]]:
    headers: dict[str, str] = {}
    if body is not None and content_type is not None:
        headers["Content-Type"] = content_type
    req = urllib.request.Request(url, data=body, headers=headers, method=method)
    try:
        with urllib.request.urlopen(req, timeout=90) as resp:
            raw = resp.read().decode("utf-8")
            return resp.status, dict(resp.headers.items()), json.loads(raw)
    except urllib.error.HTTPError as exc:
        raw = exc.read().decode("utf-8")
        return exc.code, dict(exc.headers.items()), json.loads(raw)


def test_mcp_protocol_and_all_seven_tools() -> None:
    init_resp = handle_mcp_message({"jsonrpc": "2.0", "id": 1, "method": "initialize"})
    assert init_resp is not None
    assert init_resp["result"]["serverInfo"]["name"] == "uniform-lab"

    assert handle_mcp_message({"jsonrpc": "2.0", "method": "notifications/initialized"}) is None

    ping_resp = handle_mcp_message({"jsonrpc": "2.0", "id": 2, "method": "ping"})
    assert ping_resp == {"jsonrpc": "2.0", "id": 2, "result": {}}

    list_resp = handle_mcp_message({"jsonrpc": "2.0", "id": 3, "method": "tools/list"})
    assert list_resp is not None
    tool_names = {t["name"] for t in list_resp["result"]["tools"]}
    assert tool_names == {
        "verify_certificate",
        "diff_certificates",
        "sturm_isolate_roots",
        "periodic_regret",
        "run_benchmarks",
        "export_latex",
        "doctor_diagnostics",
    }

    # 1. verify_certificate (by path)
    r1 = handle_mcp_message(
        {
            "jsonrpc": "2.0",
            "id": 10,
            "method": "tools/call",
            "params": {"name": "verify_certificate", "arguments": {"path": str(CERT_B)}},
        }
    )
    assert r1 is not None and r1["result"]["isError"] is False
    assert r1["result"]["structuredContent"]["ok"] is True

    # 2. diff_certificates
    r2 = handle_mcp_message(
        {
            "jsonrpc": "2.0",
            "id": 11,
            "method": "tools/call",
            "params": {
                "name": "diff_certificates",
                "arguments": {"left_path": str(CERT_A), "right_path": str(CERT_B)},
            },
        }
    )
    assert r2 is not None and r2["result"]["isError"] is False
    assert r2["result"]["structuredContent"]["identical"] is False

    # 3. sturm_isolate_roots (golden ratio poly x^2 - x - 1 on [1, 2])
    r3 = handle_mcp_message(
        {
            "jsonrpc": "2.0",
            "id": 12,
            "method": "tools/call",
            "params": {
                "name": "sturm_isolate_roots",
                "arguments": {"poly_coeffs": ["-1", "-1", "1"], "lo": "1", "hi": "2"},
            },
        }
    )
    assert r3 is not None and r3["result"]["isError"] is False
    sturm_data = r3["result"]["structuredContent"]
    assert sturm_data["unique_root_certified"] is True
    assert sturm_data["root_count"] == 1

    # 4. periodic_regret
    r4 = handle_mcp_message(
        {
            "jsonrpc": "2.0",
            "id": 13,
            "method": "tools/call",
            "params": {
                "name": "periodic_regret",
                "arguments": {
                    "game": {
                        "schema": "uniform.quitting-game/v1",
                        "players": 2,
                        "continuation": [0, 0],
                        "payoffs": {"1": [1, 0], "2": [0, 1], "3": [2, 2]},
                    },
                    "profile": [["1", "1"]],
                },
            },
        }
    )
    assert r4 is not None and r4["result"]["isError"] is False
    assert r4["result"]["structuredContent"]["maximum_regret"] == "0"

    # 5. run_benchmarks
    r5 = handle_mcp_message(
        {
            "jsonrpc": "2.0",
            "id": 14,
            "method": "tools/call",
            "params": {"name": "run_benchmarks", "arguments": {"generate": False}},
        }
    )
    assert r5 is not None and r5["result"]["isError"] is False
    assert r5["result"]["structuredContent"]["ok"] is True
    assert r5["result"]["structuredContent"]["passed"] == 15

    # 6. export_latex
    r6 = handle_mcp_message(
        {
            "jsonrpc": "2.0",
            "id": 15,
            "method": "tools/call",
            "params": {"name": "export_latex", "arguments": {"path": str(CERT_B)}},
        }
    )
    assert r6 is not None and r6["result"]["isError"] is False
    assert r"\begin{table}" in r6["result"]["structuredContent"]["latex"]

    # 7. doctor_diagnostics
    r7 = handle_mcp_message(
        {
            "jsonrpc": "2.0",
            "id": 16,
            "method": "tools/call",
            "params": {"name": "doctor_diagnostics", "arguments": {}},
        }
    )
    assert r7 is not None and r7["result"]["isError"] is False
    assert r7["result"]["structuredContent"]["diagnostics"]["status"] == "ready"

    # Unknown tool & method return standard JSON-RPC errors
    err_tool = handle_mcp_message(
        {
            "jsonrpc": "2.0",
            "id": 17,
            "method": "tools/call",
            "params": {"name": "nonexistent_tool", "arguments": {}},
        }
    )
    assert err_tool is not None and err_tool["error"]["code"] == -32601

    err_method = handle_mcp_message({"jsonrpc": "2.0", "id": 18, "method": "no/such/method"})
    assert err_method is not None and err_method["error"]["code"] == -32601


def test_mcp_stdio_roundtrip() -> None:
    lines = [
        json.dumps({"jsonrpc": "2.0", "id": 1, "method": "ping"}),
        json.dumps({"jsonrpc": "2.0", "method": "notifications/initialized"}),
        "{bad json",
    ]
    in_buf = io.StringIO("\n".join(lines) + "\n")
    out_buf = io.StringIO()
    assert serve_mcp_stdio(stdin=in_buf, stdout=out_buf) == 0
    responses = [json.loads(line) for line in out_buf.getvalue().splitlines() if line.strip()]
    assert len(responses) == 2
    assert responses[0] == {"jsonrpc": "2.0", "id": 1, "result": {}}
    assert responses[1]["error"]["code"] == -32700


def test_web_workbench_new_api_endpoints_and_depth_guard() -> None:
    httpd = WorkbenchHTTPServer(("127.0.0.1", 0), WorkbenchRequestHandler)
    port = int(httpd.server_address[1])
    thread = threading.Thread(target=httpd.serve_forever, daemon=True)
    thread.start()
    base = f"http://127.0.0.1:{port}"
    try:
        # GET /api/benchmarks
        status, headers, data = _http_request(f"{base}/api/benchmarks")
        assert status == 200
        assert data["ok"] is True
        assert data["passed"] == 15
        assert headers.get("X-Content-Type-Options") == "nosniff"
        assert "default-src 'self'" in (headers.get("Content-Security-Policy") or "")

        # POST /api/cert/verify (valid)
        cert_bytes = CERT_A.read_bytes()
        status, _, vdata = _http_request(f"{base}/api/cert/verify", method="POST", body=cert_bytes)
        assert status == 200
        assert vdata["ok"] is True

        # POST /api/cert/verify (float tamper must fail verification)
        cert_obj = json.loads(cert_bytes.decode("utf-8"))
        cert_obj["epsilon"] = 0.0
        status, _, fdata = _http_request(
            f"{base}/api/cert/verify",
            method="POST",
            body=json.dumps(cert_obj).encode("utf-8"),
        )
        assert status == 200
        assert fdata["ok"] is False

        # POST /api/cert/latex
        status, _, ldata = _http_request(f"{base}/api/cert/latex", method="POST", body=cert_bytes)
        assert status == 200
        assert r"\begin{table}" in ldata["latex"]

        # POST /api/sturm/isolate
        status, _, sdata = _http_request(
            f"{base}/api/sturm/isolate",
            method="POST",
            body=json.dumps({"poly_coeffs": ["-2", "0", "1"], "lo": "1", "hi": "2"}).encode(
                "utf-8"
            ),
        )
        assert status == 200
        assert sdata["unique_root_certified"] is True

        # POST /api/export-lean
        status, _, lean_data = _http_request(
            f"{base}/api/export-lean",
            method="POST",
            body=json.dumps(
                {
                    "game": {
                        "schema": "uniform.quitting-game/v1",
                        "players": 2,
                        "continuation": [0, 0],
                        "payoffs": {"1": [1, 0], "2": [0, 1], "3": [2, 2]},
                    },
                    "profile": [["1", "1"]],
                    "game_name": "WebDemo",
                }
            ).encode("utf-8"),
        )
        assert status == 200
        assert "theorem" in lean_data["lean"]

        # Excessive JSON nesting depth (>32) must be rejected with HTTP 400
        nested: Any = {"leaf": 1}
        for _ in range(40):
            nested = {"nest": nested}
        status, _, err_data = _http_request(
            f"{base}/api/validate-game",
            method="POST",
            body=json.dumps(nested).encode("utf-8"),
        )
        assert status == 400
        assert "depth" in err_data["error"].lower()
    finally:
        httpd.shutdown()
        httpd.server_close()
        thread.join(timeout=5)
