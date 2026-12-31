"""Run after python scripts/build_manual.py."""

import json
import threading
from functools import partial
from http.server import SimpleHTTPRequestHandler, ThreadingHTTPServer

from playwright.sync_api import expect, sync_playwright


def test_manual_replay():
    handler = partial(SimpleHTTPRequestHandler, directory="scratch/manual-site")
    with ThreadingHTTPServer(("127.0.0.1", 0), handler) as http:
        threading.Thread(target=http.serve_forever, daemon=True).start()
        try:
            with sync_playwright() as pw:
                browser = pw.chromium.launch()
                page = browser.new_page()
                errors = []
                page.on("pageerror", lambda exc: errors.append(str(exc)))
                page.goto(f"http://127.0.0.1:{http.server_port}/replay.html")
                page.locator("#example").click()
                expect(page.locator("#verify")).to_be_enabled(timeout=4000)
                page.locator("#verify").click()
                expect(page.locator("#report")).to_contain_text('"ok": true')
                assert json.loads(page.locator("#report").inner_text())["ok"]
                assert not errors
                browser.close()
        finally:
            http.shutdown()
