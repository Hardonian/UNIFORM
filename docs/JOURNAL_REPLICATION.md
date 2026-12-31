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

Windows Job Objects bound memory and descendants but do not deny network access.
Use a disconnected VM for untrusted jobs. Build the Rust binding inside an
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

* uniform_lab.analysis_tools.minimize reduces nonzero payoff rows under a
  failure predicate. It preserves the transition kernel and action menus.
* uniform_lab.analysis_tools.sweep solves one affine inequality in a rational
  parameter. Nonlinear thresholds need an independent derivation.
* uniform_lab.prism imports its canonical explicit-state export. One controller
  chooses joint actions. Do not interpret that encoding as independent players
  in a general concurrent model.
* uniform interop gambit FILE.nfg --propose requires pygambit. The two-player
  receipt lists exact regrets for each player. It is separate from a v1 witness.
  EFG export preserves source trees only while their strategic form agrees.
* uniform autopilot GAME.json captures build and audit evidence. Its artifacts
  stay proposed and must pass human review under AGENT_PROOF_CONTRACT.md.
