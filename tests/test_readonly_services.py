import io
import json
import subprocess
import sys
import threading
from http.client import HTTPConnection

from uniform_lab import mcp as readonly_mcp
from uniform_lab.server import WorkbenchHTTPServer, WorkbenchRequestHandler

CERT = "certificates/two_player_absorbing_witness.cert.json"


def request(i, method, **params):
    return (
        json.dumps({"id": i, "jsonrpc": "2.0", "method": method, "params": params}).encode() + b"\n"
    )


def test_stdio_contract():
    calls = [
        ("verify_certificate", {"certificate": CERT}),
        ("list_benchmarks", {}),
        ("run_float_audit", {}),
        ("run_trust_audit", {}),
        (
            "export_farkas_sturm",
            {"kind": "sturm", "data": {"poly_coeffs": [-2, 0, 1], "interval": [1, 2]}},
        ),
        ("diff_certificates", {"a": CERT, "b": CERT}),
    ]
    data = (
        request(1, "initialize", protocolVersion="2025-06-18")
        + b'{"jsonrpc":"2.0","method":"notifications/initialized"}\n'
        + request(2, "tools/list")
    )
    for i, (name, args) in enumerate(calls, 3):
        data += request(i, "tools/call", name=name, arguments=args)
    for i, path in enumerate(
        ["../" + CERT, "README.md", "C:\\outside.cert.json", "/tmp/x.cert.json"], 9
    ):
        data += request(i, "tools/call", name="verify_certificate", arguments={"certificate": path})
    data += request(13, "tools/call", name="exec", arguments={})
    data += b"x" * 2_000_001 + b"\n" + request(14, "ping")
    proc = subprocess.run(
        [sys.executable, "-m", "uniform_lab", "mcp-serve", "--jsonl"],
        input=data,
        capture_output=True,
        timeout=120,
        check=True,
    )
    replies = [json.loads(line) for line in proc.stdout.splitlines()]
    assert len(replies) == 15
    assert replies[0]["result"]["capabilities"]["tools"]
    tools = replies[1]["result"]["tools"]
    assert {x["name"] for x in tools} == {k for k, _ in calls}
    assert all(
        x["annotations"]["readOnlyHint"] and not x["inputSchema"]["additionalProperties"]
        for x in tools
    )
    results = [row["result"]["structuredContent"] for row in replies[2:8]]
    assert results[0]["ok"] and len(results[1]["entries"]) == 15 and results[2]["ok"]
    assert results[3]["benchmarks_passed"] == 15
    assert results[4]["schema_version"] == "uniform-cert-v1" and not results[5]["changes"]
    assert all(row["result"]["isError"] for row in replies[8:12])
    assert replies[12]["error"]["code"] == -32602
    assert replies[13]["error"]["code"] == -32700 and replies[14]["id"] == 14


def test_stdio_contract_inprocess():
    buf = (
        request(1, "initialize", protocolVersion="2024-11-05")
        + b'{"jsonrpc":"2.0","method":"notifications/initialized"}\n'
        + request(2, "tools/list")
        + request(3, "tools/call", name="verify_certificate", arguments={"certificate": CERT})
        + request(4, "tools/call", name="list_benchmarks", arguments={})
        + request(5, "tools/call", name="diff_certificates", arguments={"a": CERT, "b": CERT})
        + request(
            6,
            "tools/call",
            name="export_farkas_sturm",
            arguments={"kind": "sturm", "data": {"poly_coeffs": [-2, 0, 1], "interval": [1, 2]}},
        )
        + request(7, "tools/call", name="run_float_audit", arguments={})
        + request(8, "tools/call", name="run_trust_audit", arguments={})
        + request(9, "tools/call", name="verify_certificate", arguments={"certificate": "../x"})
        + request(10, "unknown/method")
        + b'{"jsonrpc":"2.0","id":11,"method":"ping","params":"bad"}\n'
        + b'{"jsonrpc":"1.0","id":12,"method":"ping"}\n'
        + b"not-json\n"
        + request(13, "ping")
    )
    out = io.StringIO()
    assert readonly_mcp.serve(io.BytesIO(buf), out) == 0
    replies = [json.loads(line) for line in out.getvalue().splitlines()]
    assert len(replies) == 14
    assert replies[0]["result"]["protocolVersion"] == "2024-11-05"
    assert replies[2]["result"]["structuredContent"]["ok"] is True
    assert len(replies[3]["result"]["structuredContent"]["entries"]) == 15
    assert replies[4]["result"]["structuredContent"]["changes"] == []
    assert replies[5]["result"]["structuredContent"]["schema_version"] == "uniform-cert-v1"
    assert replies[6]["result"]["structuredContent"]["ok"] is True
    assert replies[7]["result"]["structuredContent"]["benchmarks_passed"] == 15
    assert replies[8]["result"]["isError"] is True
    assert replies[9]["error"]["code"] == -32601
    assert replies[10]["error"]["code"] == -32602
    assert replies[11]["error"]["code"] == -32600
    assert replies[12]["error"]["code"] == -32700
    assert replies[13] == {"id": 13, "jsonrpc": "2.0", "result": {}}


def test_http_limits():
    server = WorkbenchHTTPServer(("127.0.0.1", 0), WorkbenchRequestHandler)
    thread = threading.Thread(target=server.serve_forever, daemon=True)
    thread.start()
    try:
        assert 0 < WorkbenchRequestHandler.timeout <= 10
        for path in (
            "/../README.md",
            "/%2e%2e%2fREADME.md",
            "/..%5CREADME.md",
            "/C:/Windows",
            "/app.js/..",
        ):
            conn = HTTPConnection(*server.server_address, timeout=5)
            conn.request("GET", path)
            response = conn.getresponse()
            assert (
                response.status == 404
                and "default-src 'self'" in response.headers["Content-Security-Policy"]
            )
            assert response.headers["X-Frame-Options"] == "DENY"
            conn.close()
        for payload, headers, status in [
            (b"{}", {"Content-Length": "2000001"}, 413),
            (b"{}", {"Origin": "https://example.org"}, 403),
            (b'{"x":1,"x":2}', {}, 400),
            (b'{"x":NaN}', {}, 400),
            (b'{"players":1000000}', {}, 400),
            (b"{}".ljust(2_000_000), {}, 400),
        ]:
            conn = HTTPConnection(*server.server_address, timeout=5)
            conn.request(
                "POST",
                "/api/validate-game",
                payload,
                {"Content-Type": "application/json", **headers},
            )
            response = conn.getresponse()
            assert response.status == status
            assert response.headers["X-Content-Type-Options"] == "nosniff"
            conn.close()
    finally:
        server.shutdown()
        server.server_close()
        thread.join()


def test_phase12_mcp_rejects_unscoped_reads_and_writes():
    from uniform_lab.mcp_server import handle_mcp_message

    for tool, arguments in [
        ("verify_certificate", {"path": "README.md"}),
        ("export_latex", {"path": "../outside.cert.json"}),
        ("run_benchmarks", {"generate": True}),
    ]:
        reply = handle_mcp_message(
            {
                "jsonrpc": "2.0",
                "id": 1,
                "method": "tools/call",
                "params": {"name": tool, "arguments": arguments},
            }
        )
        assert reply is not None and reply["result"]["isError"] is True
