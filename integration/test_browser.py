"""Ephemeral headless integration test against the actual workbench server."""

import json
import os
import shutil
import threading
from pathlib import Path

import pytest
from playwright.sync_api import expect, sync_playwright

from uniform_lab import server


@pytest.mark.parametrize("wasm", [False, True])
def test_workbench(tmp_path, monkeypatch, wasm):
    root = tmp_path / "web"
    shutil.copytree(server.WEB_DIR, root)
    monkeypatch.setattr(server, "WEB_DIR", root)
    for name in ("uniform_scan.js", "uniform_scan_bg.wasm"):
        (root / name).unlink(missing_ok=True)
        if wasm:
            shutil.copyfile(Path(os.getenv("UNIFORM_WASM_DIR", "pkg")) / name, root / name)
    with server.WorkbenchHTTPServer(("127.0.0.1", 0), server.WorkbenchRequestHandler) as http:
        threading.Thread(target=http.serve_forever, daemon=True).start()
        try:
            with sync_playwright() as playwright:
                browser = playwright.chromium.launch(executable_path=shutil.which("chromium"))
                page = browser.new_page()
                errors = []
                page.on("pageerror", lambda exc: errors.append(str(exc)))
                page.add_init_script(path=os.getenv("UNIFORM_AXE", "package/axe.min.js"))
                page.goto(f"http://127.0.0.1:{http.server_port}/")
                page.keyboard.press("Control+k")
                expect(page.get_by_role("dialog")).to_be_visible()
                expect(page.locator("#theme-toggle")).to_be_focused()
                for theme in (False, True):
                    if theme:
                        page.keyboard.press("Enter")
                    expect(page.locator("#theme-toggle")).to_have_attribute(
                        "aria-pressed", str(theme).lower()
                    )
                    check_accessibility(page, ["#commands"])
                page.keyboard.press("Escape")
                page.locator("#nav-btn-studio").click()
                expect(page.locator("#geometry-text")).to_contain_text("leaves")
                page.locator("#policy-table input[type=text]").first.fill("7/3")
                page.locator("#solve-curve").click()
                expect(page.locator("#job-output")).to_have_text("41 / 41 exact points")
                page.locator("#plot-step").press("End")
                expect(page.locator("#plot-value")).to_contain_text("vλ = 7/3")
                node = page.locator("#policy-graph circle").first
                rect = node.bounding_box()
                page.mouse.move(rect["x"] + 12, rect["y"] + 12)
                page.mouse.down()
                page.mouse.move(rect["x"] + 42, rect["y"] + 17, steps=5)
                page.mouse.up()
                assert node.get_attribute("cx") != "68"
                page.locator("#geometry-mode").select_option(index=1)
                expect(page.locator("#geometry-plot circle")).to_have_count(4)
                page.locator("#gallery-choice").select_option(label="Minmax gap")
                page.locator("#gallery-param").press("Home")
                for _ in range(9):
                    page.locator("#gallery-param").press("ArrowRight")
                expect(page.locator("#gallery-answer")).to_contain_text("3/4")
                check_accessibility(page, ["#view-studio"])
                page.locator("#nav-btn-stochastic").click()
                page.locator("#edges").fill("[[1],[0,2],[2]]")
                expect(page.locator("#components")).to_contain_text("C0 {0, 1} → C2")
                expect(page.locator("#components")).to_contain_text("C2 {2} absorbing")
                expect(page.locator("#component-map path[marker-end]")).to_have_count(1)
                check_accessibility(page, ["#edges", "#components", "#component-map"])
                page.keyboard.press("Control+k")
                page.locator("#snapshot").click()
                assert "#workspace=" in page.url
                page.reload()
                expect(page.locator("#edges")).to_be_visible()
                expect(page.locator("#edges")).to_have_value("[[1],[0,2],[2]]")
                page.locator("#nav-btn-cert").click()
                expect(page.locator("#replay-engine")).to_have_text(
                    "Local Rust WASM" if wasm else "Exact Python server"
                )
                if wasm:
                    page.route("**/api/cert/verify", lambda route: route.abort())
                raw = Path("certificates/two_player_absorbing_witness.cert.json").read_text()
                editor = page.locator("#cert-json-input")
                editor.fill(raw)
                page.locator("#btn-verify-cert").click()
                output = page.locator("#cert-verify-output")
                expect(output).to_contain_text('"ok": true')
                page.locator("#tamper").click()
                expect(output).to_contain_text('"ok": false')
                assert json.loads(editor.input_value()) == json.loads(raw)
                check_accessibility(
                    page, ["#cert-json-input", "#replay-engine", "#tamper", "#cert-verify-output"]
                )
                assert not errors
                browser.close()
        finally:
            http.shutdown()


def check_accessibility(page, selectors):
    # Audit the active panel after its opacity animation finishes.
    page.evaluate("""() => Promise.all(document.getAnimations()
        .filter(a => a.animationName === 'fadeIn').map(a => a.finished))""")
    findings = page.evaluate(
        """async include => (await axe.run({include},{
        runOnly:{type:"tag",values:["wcag2a","wcag2aa","wcag21aa"]}
    })).violations.map(v=>[v.id,v.nodes.map(n=>n.target)])""",
        selectors,
    )
    assert findings == []
