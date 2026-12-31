"""Local HTTP server and bounded REST API for the UNIFORM research workbench."""

from __future__ import annotations

import json
import mimetypes
import platform
import shutil
import sys
import webbrowser
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from importlib.util import find_spec
from pathlib import Path
from typing import Any
from urllib.parse import unquote

from tools.uniform_cert.strict import unique
from tools.uniform_cert.verifier import _check_json_depth

from .cert_ops import (
    export_certificate_latex,
    run_benchmark_suite,
    sturm_isolate_summary,
    verify_cert_document,
)
from .io import dump_json
from .lean_exporter import export_lean_certificate
from .quitting import QuittingGame, normalize_profile, periodic_regret_certificate
from .rational import parse_rational
from .resources import example_names, load_example, schema_names

WEB_DIR = Path(__file__).parent / "web"
MAX_REQUEST_BYTES = 2_000_000
MAX_CERT_REQUEST_BYTES = 1_048_576
MAX_GRID_PROFILES = 100_000
REQUEST_ERRORS = (KeyError, IndexError, TypeError, ValueError, OverflowError)


def _doctor_diagnostics() -> dict[str, Any]:
    return {
        "platform": platform.platform(),
        "python": sys.version.split()[0],
        "rust_cargo": shutil.which("cargo") is not None,
        "lake": (
            shutil.which("lake") is not None
            or (Path.home() / ".elan/bin/lake.exe").exists()
            or (Path.home() / ".elan/bin/lake").exists()
        ),
        "z3_binding": find_spec("z3") is not None,
        "cvc5_binding": find_spec("cvc5") is not None,
        "schemas_available": len(schema_names()),
        "status": "ready",
    }


class WorkbenchHTTPServer(ThreadingHTTPServer):
    daemon_threads = True
    allow_reuse_address = True


class WorkbenchRequestHandler(BaseHTTPRequestHandler):
    timeout = 10

    def end_headers(self) -> None:
        self._send_security_headers()
        super().end_headers()

    def log_message(self, format: str, *args: Any) -> None:
        # Keep server quiet unless error
        if args and str(args[0]).startswith(("4", "5")):
            super().log_message(format, *args)

    def _send_json(self, data: Any, status: int = 200) -> None:
        body = dump_json(data).encode("utf-8")
        self.send_response(status)
        self.send_header("Content-Type", "application/json; charset=utf-8")
        self.send_header("Content-Length", str(len(body)))
        self.end_headers()
        self.wfile.write(body)

    def _send_security_headers(self) -> None:
        self.send_header("X-Content-Type-Options", "nosniff")
        self.send_header("X-Frame-Options", "DENY")
        self.send_header("Referrer-Policy", "no-referrer")
        self.send_header("Cache-Control", "no-store")
        self.send_header(
            "Content-Security-Policy",
            "default-src 'self'; script-src 'self' 'wasm-unsafe-eval'; style-src 'self'; "
            "img-src 'self' data:; connect-src 'self'; frame-ancestors 'none'; "
            "base-uri 'none'; object-src 'none'; form-action 'none'",
        )

    def do_OPTIONS(self) -> None:
        self.send_response(405)
        self.send_header("Allow", "GET, POST")
        self.end_headers()

    def do_GET(self) -> None:
        path = self.path.split("?")[0]
        if path == "/api/doctor":
            self._send_json(_doctor_diagnostics())
            return
        if path == "/api/examples":
            found = {Path(name).stem: load_example(name) for name in example_names()}
            self._send_json(found)
            return
        if path == "/api/benchmarks":
            try:
                self._send_json(run_benchmark_suite(generate=False))
            except Exception as e:
                self._send_json({"error": str(e)}, status=500)
            return
        if path.startswith("/api/"):
            self._send_json({"error": "Unknown API endpoint"}, status=404)
            return

        web_root = WEB_DIR.resolve()
        resource = unquote(path)
        if resource not in {
            "/",
            "/index.html",
            "/style.css",
            "/app.js",
            "/studio.js",
            "/uniform_scan.js",
            "/uniform_scan_bg.wasm",
        }:
            self._send_json({"error": "Unknown asset"}, 404)
            return
        try:
            target = (web_root / (resource[1:] or "index.html")).resolve(strict=True)
            if not target.is_relative_to(web_root) or not target.is_file():
                raise ValueError("outside web root")
        except (OSError, ValueError, RuntimeError):
            self._send_json({"error": "Unknown asset"}, 404)
            return

        content_type, _ = mimetypes.guess_type(str(target))
        if content_type is None:
            content_type = "application/octet-stream"

        content = target.read_bytes()
        self.send_response(200)
        self.send_header("Content-Type", f"{content_type}; charset=utf-8")
        self.send_header("Content-Length", str(len(content)))
        self.end_headers()
        self.wfile.write(content)

    def do_POST(self) -> None:
        # POST routes evaluate in memory only. Refuse cross-origin browser submissions.
        origin = self.headers.get("Origin")
        if (origin and origin != f"http://{self.headers.get('Host')}") or self.headers.get(
            "Sec-Fetch-Site"
        ) == "cross-site":
            self._send_json({"error": "Cross-origin request"}, 403)
            return
        if (
            self.headers.get_all("Transfer-Encoding")
            or len(self.headers.get_all("Content-Length", [])) > 1
        ):
            self._send_json({"error": "Ambiguous body framing"}, 400)
            return
        raw_length = self.headers.get("Content-Length")
        if raw_length is None:
            self._send_json({"error": "Content-Length is required"}, status=411)
            return
        try:
            if not raw_length.isascii() or not raw_length.isdigit():
                raise ValueError("invalid length")
            content_length = int(raw_length)
        except ValueError:
            self._send_json({"error": "Invalid Content-Length"}, status=400)
            return
        path = self.path.split("?")[0]
        limit = (
            MAX_CERT_REQUEST_BYTES
            if path.startswith(("/api/cert/", "/api/sturm/", "/api/export-lean"))
            else MAX_REQUEST_BYTES
        )
        if content_length < 0 or content_length > limit:
            self._send_json({"error": f"Request body exceeds the {limit}-byte limit"}, status=413)
            return
        content_type = self.headers.get_content_type()
        if content_type != "application/json":
            self._send_json({"error": "Content-Type must be application/json"}, status=415)
            return

        class InexactNumber(ValueError):
            pass

        try:

            def reject(value: str) -> None:
                raise InexactNumber("expected exact integer or fraction string")

            body = self.rfile.read(content_length)
            if len(body) != content_length:
                raise ValueError("short body")
            payload = json.loads(
                body.decode("utf-8"),
                object_pairs_hook=unique,
                parse_constant=reject,
                parse_float=reject,
            )
            _check_json_depth(payload)
        except InexactNumber as exc:
            # A rejected certificate is a verification result, never a successful proof.
            if path == "/api/cert/verify":
                self._send_json({"ok": False, "status": "FAIL", "errors": [str(exc)]})
            else:
                self._send_json({"error": str(exc)}, 400)
            return
        except TimeoutError:
            self._send_json({"error": "Request timeout"}, 408)
            return
        except (ValueError, RecursionError) as e:
            self._send_json({"error": f"Invalid JSON: {e}"}, status=400)
            return
        if not isinstance(payload, dict):
            self._send_json({"error": "JSON request body must be an object"}, status=400)
            return
        if path in ("/api/studio/curve", "/api/studio/geometry"):
            from .studio import curve, geometry

            try:
                if path.endswith("geometry"):
                    self._send_json(geometry(int(payload["level"])))
                    return
                stream = curve(payload)
            except REQUEST_ERRORS as exc:
                self._send_json({"error": str(exc)}, 400)
                return
            self.send_response(200)
            self.send_header("Content-Type", "text/event-stream")
            self.send_header("Connection", "close")
            self.close_connection = True
            self.end_headers()
            try:
                for point in stream:
                    self.wfile.write(("data: " + json.dumps(point) + "\n\n").encode())
                    self.wfile.flush()
            except (BrokenPipeError, ConnectionResetError):
                return
            return
        if path == "/api/cert/verify":
            try:
                raw_cert = payload.get("certificate", payload)
                if not isinstance(raw_cert, dict):
                    raise ValueError("certificate must be a JSON object")
                self._send_json(verify_cert_document(raw_cert))
            except REQUEST_ERRORS as e:
                self._send_json({"error": str(e)}, status=400)
            return

        if path == "/api/cert/latex":
            try:
                raw_cert = payload.get("certificate", payload)
                if not isinstance(raw_cert, dict):
                    raise ValueError("certificate must be a JSON object")
                self._send_json({"latex": export_certificate_latex(raw_cert)})
            except REQUEST_ERRORS as e:
                self._send_json({"error": str(e)}, status=400)
            return

        if path == "/api/sturm/isolate":
            try:
                raw_coeffs = payload.get("poly_coeffs")
                if not isinstance(raw_coeffs, list) or len(raw_coeffs) > 65:
                    raise ValueError("expected at most 65 exact rational coefficients")
                self._send_json(sturm_isolate_summary(raw_coeffs, payload["lo"], payload["hi"]))
            except REQUEST_ERRORS as e:
                self._send_json({"error": str(e)}, status=400)
            return

        game_data = payload.get("game", payload)
        players = game_data.get("players") if isinstance(game_data, dict) else None
        if type(players) is not int or not 1 <= players <= 10:
            self._send_json({"error": "Expected 1 to 10 players"}, 400)
            return
        if path in {"/api/eliminate", "/api/bivariate-prune"} and players > 4:
            self._send_json({"error": "Symbolic work limit"}, 400)
            return
        if path == "/api/validate-game":
            try:
                game = QuittingGame.from_dict(payload)
                self._send_json(
                    {
                        "valid": True,
                        "players": game.players,
                        "absorbing_outcomes": len(game.payoffs),
                        "pure_instant_equilibria": list(game.pure_instant_equilibria()),
                    }
                )
            except REQUEST_ERRORS as e:
                self._send_json({"valid": False, "error": str(e)}, status=400)
            return

        if path in {"/api/periodic", "/api/export-lean"}:
            phases = payload.get("profile")
            if not isinstance(phases, list) or not 1 <= len(phases) <= 8:
                self._send_json({"error": "Expected 1 to 8 phases"}, 400)
                return
        if path == "/api/periodic":
            try:
                game = QuittingGame.from_dict(payload["game"])
                profile = normalize_profile(game, payload["profile"])
                cert = periodic_regret_certificate(game, profile)
                self._send_json(cert.to_dict())
            except REQUEST_ERRORS as e:
                self._send_json({"error": str(e)}, status=400)
            return

        if path == "/api/eliminate":
            try:
                raw_game = payload.get("game", payload)
                game = QuittingGame.from_dict(raw_game)
                from .elimination import eliminate_quitting_game

                elim_result = eliminate_quitting_game(game)
                self._send_json(elim_result.to_dict())
            except REQUEST_ERRORS as e:
                self._send_json({"error": str(e)}, status=400)
            return

        if path == "/api/screen":
            try:
                raw_game = payload.get("game", payload)
                game = QuittingGame.from_dict(raw_game)
                denominator = int(payload.get("denominator", 2))
                period = int(payload.get("period", 2))
                max_profiles = payload.get("max_profiles", 200)
                if not 1 <= denominator <= 20:
                    raise ValueError("denominator must be between 1 and 20")
                if not 1 <= period <= 8:
                    raise ValueError("period must be between 1 and 8")
                if (
                    isinstance(max_profiles, bool)
                    or not isinstance(max_profiles, int)
                    or not 1 <= max_profiles <= MAX_GRID_PROFILES
                ):
                    raise ValueError(
                        f"max_profiles must be an integer from 1 to {MAX_GRID_PROFILES}"
                    )
                from .grid import periodic_grid_search

                grid_result = periodic_grid_search(
                    game, denominator, period, max_profiles=max_profiles
                )
                self._send_json(grid_result.to_dict())
            except REQUEST_ERRORS as e:
                self._send_json({"error": str(e)}, status=400)
            return

        if path == "/api/bivariate-prune":
            try:
                raw_game = payload.get("game", payload)
                game = QuittingGame.from_dict(raw_game)
                from .bivariate import BivariateBox, RationalInterval, prune_quitting_game

                d_lo = parse_rational(payload.get("domain_lo", "1/100"), field="domain_lo")
                d_hi = parse_rational(payload.get("domain_hi", "99/100"), field="domain_hi")
                min_w = parse_rational(payload.get("min_width", "1/256"), field="min_width")
                max_evals = int(payload.get("max_evaluations", 200))
                if not 1 <= max_evals <= 10000 or min_w <= 0:
                    raise ValueError("invalid search limits")
                domain = BivariateBox(RationalInterval(d_lo, d_hi), RationalInterval(d_lo, d_hi))
                biv_cert = prune_quitting_game(
                    game, domain=domain, max_evaluations=max_evals, min_width=min_w
                )
                self._send_json(biv_cert.to_dict())
            except REQUEST_ERRORS as e:
                self._send_json({"error": str(e)}, status=400)
            return

        if path == "/api/export-lean":
            try:
                game = QuittingGame.from_dict(payload["game"])
                profile = normalize_profile(game, payload["profile"])
                cert = periodic_regret_certificate(game, profile)
                module_name = payload.get("module_name")
                game_name = payload.get("game_name")
                code = export_lean_certificate(
                    game,
                    cert,
                    module_name=str(module_name) if module_name is not None else None,
                    game_name=str(game_name) if game_name is not None else "WorkbenchGame",
                )
                self._send_json({"lean": code})
            except REQUEST_ERRORS as e:
                self._send_json({"error": str(e)}, status=400)
            return

        self._send_json({"error": "Unknown API endpoint"}, status=404)


def start_server(host: str = "127.0.0.1", port: int = 8080, open_browser: bool = False) -> None:
    """Start the UNIFORM Lab workbench web server."""
    if not 0 <= port <= 65_535:
        raise ValueError("port must be between 0 and 65535")
    server_address = (host, port)
    httpd = WorkbenchHTTPServer(server_address, WorkbenchRequestHandler)
    actual_port = int(httpd.server_address[1])
    url = f"http://{host}:{actual_port}/"
    print(f"UNIFORM Lab research workbench running at {url}")
    if host not in {"127.0.0.1", "localhost", "::1"}:
        print("WARNING: this unauthenticated research API is exposed beyond the loopback host.")
    print("Press Ctrl+C to terminate.")

    if open_browser:
        webbrowser.open(url)

    try:
        httpd.serve_forever()
    except KeyboardInterrupt:
        print("\nWorkbench server gracefully stopped.")
    finally:
        httpd.server_close()
