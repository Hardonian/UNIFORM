# Replicating the UNIFORM artifact

Record the output of git rev-parse HEAD, git status --short and uniform doctor
--json with your OS, CPU and run times. Use a clean checkout. Install uv, Cargo
with Clippy, and elan. Keep lean/lean-toolchain unchanged. In lean/ run
lake exe cache get and lake build Uniform UniformTest. Return to the repository root.

    uv sync --frozen --extra dev --extra solvers
    uv run uniform repro --full --json
    uv run python scripts/check_lean_axioms.py --json > audit.json
    uv run python scripts/check_trust_boundary.py --axiom-json audit.json
    uv run python scripts/generate_theorems.py --audit audit.json --check
    uv run python scripts/build_cert_bundle.py --check
    uv run python scripts/run_benchmarks.py --json
    cargo bench --manifest-path rust-scanner/Cargo.toml --no-run

Keep stdout, stderr and each exit code. Use UTF-8 when redirecting JSON.
Require successful exits and inspect skipped tests separately. The release
manifest is benchmarks/manifest.json. UNIFORM-Bench-100.json includes unproved
slots and must never count toward release coverage. Regenerate inventories
with python scripts/registry.py and compare the working tree.

## Independent offline replay

    uv run uniform bundle-offline --output receipts.tar
    mkdir replay
    tar -xf receipts.tar -C replay
    cd replay
    python -S verify.py

Use a trusted archive. This command checks file integrity and runs the standalone
v1 oracle. It does not rerun Lean. For a signed manifest pass --key PATH to
bundle-offline with a raw 32-byte Ed25519 key and cryptography installed.
Before executing extracted code, independently authenticate the public key,
check the signature with tools.uniform_cert.signing.verify_certificate_signature
and compare the signed SHA256SUMS field to the extracted file. A key inside
the archive cannot establish author identity.

## Optional tools

For semantic proof checks on Linux x86-64 use a clean checkout.

    docker build -f Dockerfile.proofcheck -t uniform-proof .
    docker run --rm --network none uniform-proof

On 64-bit Windows the launcher bounds memory and descendants with a Job
Object and stages solver files for an AppContainer without network capabilities.
Linux uses seccomp. macOS uses sandbox-exec and samples process group
resident memory every 100 ms while the solver runs. A transient spike can
escape sampling if Darwin refuses the address-space limit. Run the loopback probe with
`pytest -q tests/test_confinement.py`. Use the offline container for independent
proof replay. Build the Rust binding inside an
activated virtual environment.

    cargo build --manifest-path rust-scanner/Cargo.toml --bin uniform_cert_rs
    maturin develop -m uniform-rs/Cargo.toml
    pytest -q tests/test_native_binding.py

For browser replay install the wasm32-unknown-unknown target and wasm-bindgen
CLI 0.2.126. From the checkout root run

    cargo build --manifest-path rust-scanner/Cargo.toml --target wasm32-unknown-unknown --features wasm --lib
    wasm-bindgen --target web --out-dir src/uniform_lab/web rust-scanner/target/wasm32-unknown-unknown/debug/uniform_scan.wasm

Without the module the workbench replays on the local server. Snapshot links
store editor contents verbatim in the URL fragment. Share only public data.

## Scope of the analysis helpers

* `uniform_lab.analysis_tools.minimize_game` removes states, actions,
  transition support and payoff entries while the failure predicate holds.
  The result is locally minimal under those edits.
* `polynomial_sweep` in the same module returns rational thresholds and
  isolating intervals for irrational roots. Use `sweep` for affine inequalities.
* `uniform_lab.prism.read_model(path)` and `model.write(path)` round-trip
  a single finite variable, labelled equality guards, rational branches and
  named transition rewards. An SMG needs one owner per state. Use
  `import_model` for the annotated joint-action projection from `export_model`.
  Its single controller chooses the entire joint action.
* `uniform export-latex benchmarks/certs/p4_two_state_non_absorbing_discounted.cert.json`
  produces payoff matrices and a TikZ diagram keyed to exact transition rows.
  Include TikZ in the parent document.
* uniform interop gambit FILE.nfg --propose requires pygambit. The two-player
  receipt lists exact regrets for each player. It is separate from a v1 witness.
  For EFG, edit the parsed tree, call `export_efg` and reparse the result.
  Keep behavioral probabilities with the replay input for `replay_efg`.
* uniform autopilot GAME.json captures build and audit evidence. Its artifacts
  stay proposed and must pass human review under AGENT_PROOF_CONTRACT.md.
