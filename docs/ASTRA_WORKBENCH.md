# UNIFORM command reference

Install the wheel or use an editable install. Run repository commands from the root of a trusted checkout. The wheel includes the certificate and interop libraries. Benchmark replay, Lean source scanning, release audits and bundle construction also need repository data and scripts.

## Command contract

Append `--json` or `--jsonl` to receive a `uniform.cli.v1` object with `command`, `ok`, `exit_code`, `result` and `error`. JSONL emits one line per invocation. The stdio server always uses one MCP JSON-RPC object per line. New commands use exit 0 for success, 1 for a rejected claim or failed check, and 2 for invocation or input errors. Legacy commands retain their original exit codes.

| Command | Behavior |
| --- | --- |
| `uniform doctor` | Inspect binaries, bindings, repository pin and local elan installation without downloading tools. |
| `uniform cert verify FILE ...` | Check exact certificates. Add `--require-signature` to require Ed25519 in Python. Add `--rust` to require independent Rust acceptance too. |
| `uniform diff A B` | Show rational leaf deltas B minus A by JSON pointer. A missing leaf has a null delta. This operation does not verify either claim. |
| `uniform interop gambit FILE` | Import rational NFG or the supported minimal EFG subset. |
| `uniform interop openspiel FILE` | Import a JSON MarkovGameSpec with comma-separated joint action keys, integer or fraction-string probabilities and rewards. Converting an unnormalized discount needs `--convert-gamma`. |
| `uniform bench run` | Verify the benchmark manifest and check cited declarations in source. |
| `uniform repro` | Run benchmark checks and replay all top-level certificates. Add `--full` to run the build and test gates. The `--skip-lean`, `--skip-rust` and `--skip-pytest` options select that same runner with explicit omissions. |
| `uniform lean audit` | Scan source for forbidden tokens. Use `--kernel` for an axiom audit in a built checkout. |
| `uniform bundle build` | Verify certificates and write the checksum list and scorecard under `dist/cert-bundle` or `--output-dir DIR`. This draft marks the kernel gate as unrun. |
| `uniform mcp-serve` | Serve read-only tools. Supply inline objects or paths immediately inside `certificates/` or `benchmarks/certs/`. |
| `uniform serve` | Run the workbench on loopback by default. POST operations compute in memory. |

Build the native verifier with `cargo build --manifest-path rust-scanner/Cargo.toml --bin uniform_cert_rs`. Its `verify FILE --json` mode checks v1 and its `chain FILE` mode takes canonical rational objects in `poly_coeffs`, `interval` and an optional `max_width`. The floating-point candidate scanner is separate.

Both verifiers cap documents at 2,000,000 bytes and 32 containers. Rust fails closed on signed documents. It supports a shared algebraic root, up to 512 sign refinements, 128 players or states, 16 periodic phases and 65,536 profiles or policies per enumeration. The Rust parser limits unquoted JSON integer tokens to 19 digits. Exact rational numerators and denominators use decimal strings. Generic nonexistence receipts validate metadata and threshold consistency. Only the auxiliary formats below carry replayable proof data for their stated mathematical claims.

## Auxiliary proofs

Use integers or rational strings. With `uniform export-farkas INPUT`, supply inequalities in the form A x ≤ b.

```json
{"matrix":[["1/2",1],[-1,-2]],"bounds":["1/3",-1]}
```

Include `"multipliers":[2,1]` to check a supplied combination. Otherwise the exporter uses bounded Fourier–Motzkin elimination. For mixed dominance, supply `{"dominance":{"target":[0,0],"alternatives":[[2,-1],[-1,2]]}}`. Each entry refers to one opponent action profile. The inequalities rule out a belief for which the target is a best response. Add `--lean` to emit a rational linarith theorem to stdout.

For `uniform export-sturm INPUT`, list coefficients in ascending degree and supply a strict isolating interval.

```json
{"poly_coeffs":[-2,0,1],"interval":[1,2]}
```

By default each exporter prints a v1 certificate. The schema has no dedicated auxiliary proof kind. These receipts use its one-player normal-form metadata envelope with `nonexistence_claim.excluded_class` set to `farkas` or `sturm`. The game hash covers `metadata.proof`. The positive threshold records the contradiction margin or the interval width. The Sturm checker recomputes the full chain and verifies exactly one root. These receipts certify only the stated auxiliary claim and carry oracle provenance.

## Release checks

Run `python scripts/check_no_float_in_exact.py` and `python scripts/check_trust_boundary.py`. The latter accepts `--axiom-json FILE` to compare fresh kernel evidence with the published counts. Without it, the kernel counts come from the scorecard. Preview version synchronization with `python scripts/bump_version.py v2.0.0-rc4`. The separate `--apply` flag writes version fields. Regenerate the bundle only after release metadata and benchmark receipts agree.
