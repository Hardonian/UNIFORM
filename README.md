# UNIFORM Lab

**Can a player profit by deviating?** Replay an exact equilibrium certificate,
inspect the deviation class it covers, and follow its provenance to the Lean
theorem. UNIFORM connects solver experiments on finite stochastic games to
reproducible rational and real-algebraic checks.

[**Audit PASS**](docs/RELEASE_SCORECARD.json) ·
[**149 audited modules · 6,815 kernel theorems · 2,990 definitions**](THEOREMS.md) ·
**3 standard axioms · 0 custom axioms** ·
[**7 solver certificates**](certificates/registry.json) ·
[**3 theorem receipts**](docs/PHASE11_FRONTIER.md) ·
[**15/15 verified benchmarks (12 LEAN_VERIFIED, 3 ORACLE_VERIFIED)**](benchmarks/manifest.json)

## 60-second onboarding

From a source checkout with Python 3.11+ and uv, replay a witness locally.
The first install may take longer.

```sh
uv sync --frozen --extra dev
uv run uniform doctor
uv run uniform cert verify certificates/two_player_absorbing_witness.cert.json --json
```

Look for zero regret. To investigate a new game, build Lean as described in
[Journal replication](docs/JOURNAL_REPLICATION.md), then run

```sh
uv run uniform init demo
uv run uniform verify-pipeline demo/game.json
uv run uniform repro --full --json
```

The demo searches the configured grid. Read the regret report alongside the
Lean receipt. Its guarantee covers **same-period unilateral deviations**.
The full replication takes longer than the quick replay.

For client-side verification, follow the [WASM build and offline replay
instructions](docs/JOURNAL_REPLICATION.md#independent-offline-replay).
Without WASM the workbench uses the local server. The offline archive runs
the Python oracle without Lean.

## Interoperability matrix

| Research task | Interface | Scope |
| --- | --- | --- |
| Inspect a formal result | [Lean 4.36.0](lean/Uniform.lean) | Absorbing and quitting games, pathwise results, zero-sum uniform values and certificate soundness |
| Replay a witness | [Python oracle](tools/uniform_cert/) | Exact `Fraction` arithmetic and Sturm isolation for algebraic roots |
| Cross-check or embed | [Rust scanner](rust-scanner/) and [uniform_rs](uniform-rs/) | Independent Rust checks, Python binding and optional browser WASM build |
| Exchange games | [Gambit](tools/uniform_interop/gambit_adapter.py) | Rational NFG, restricted perfect-information EFG and optional live `pygambit` proposals |
| Compare discounted returns | [OpenSpiel](tools/uniform_interop/openspiel_adapter.py) | Divide normalized returns by λ to recover the unnormalized sum when γ = 1 − λ |
| Export a finite model | [PRISM/Storm](src/uniform_lab/prism.py) | Explicit subset with rational branches. The joint-action projection uses one controller |
| Audit a learned policy | [PettingZoo and Gymnasium](tools/uniform_interop/training.py) | Supply finite observations and policy weights. Replay the rationalized profile |
| Search for LP witnesses | [HiGHS](src/uniform_lab/lp_worker.py) | Numerical proposals require exact LP checks |
| Transfer a witness | [Isabelle/HOL and Rocq](tools/uniform_interop/provers.py) | Witness exports carry data without a foreign kernel verdict |
| Automate and observe | [MCP server](docs/ASTRA_WORKBENCH.md) and [OpenTelemetry](tools/uniform_interop/training.py) | Read-only tools via `uniform mcp-serve` and optional training callbacks |
| Inspect games interactively | [Jupyter](src/uniform_lab/stochastic.py) | Notebook display via `_repr_html_` |

## Accuracy and zero trust

Start with the claim attached to the artifact. **PROPOSED** records a candidate.
**ORACLE_VERIFIED** records successful computational replay. **LEAN_VERIFIED**
tracks formal provenance. The three theorem receipts identify propositions
without solver inputs. Only the 15 manifest entries count toward release
coverage. The larger benchmark inventory includes proposed slots.

* The [statement lock](scripts/check_statement_lock.py) pins 37 theorem and
  19 definition signatures. The [axiom audit](scripts/check_lean_axioms.py)
  covers public and private declarations and permits only `propext`,
  `Classical.choice` and `Quot.sound`.
* Compare Python, Rust and Lean on shared exact witnesses. Three-way parity
  applies to the checked examples. The [float audit](scripts/check_no_float_in_exact.py)
  checks the exact Python and Rust source boundary, including Python ASTs.
* Verify the 20 [SHA-256 entries](SHA256SUMS). For signed offline bundles,
  check the Ed25519 signature against an independently trusted key.
  The [proof-check container](Dockerfile.proofcheck) supports isolated
  offline proof replay after setup, and the 5-job
  [multi-layer release gate](.github/workflows/uniform-release-gate.yml)
  enforces Lean 4.36.0 kernel/axiom/lock checks, `uniform-rs` PyO3 wheel builds,
  real Z3/CVC5 SMT coverage, and three-way parity on every PR.

To build and verify the optional native Rust/PyO3 extension locally:

```sh
uvx maturin build --release -m uniform-rs/Cargo.toml -o dist-rs
uv pip install --force-reinstall dist-rs/*.whl
uv run --no-sync pytest -q tests/test_native_binding.py
```

After building `Uniform UniformTest` in `lean/`, run these checks from the
repository root. Save JSON as UTF-8. The last command compares the live audit,
release metadata, benchmark replay and certificate inventory.

```sh
uv run python scripts/check_statement_lock.py
uv run python scripts/check_lean_axioms.py --json > audit.json
uv run python scripts/check_no_float_in_exact.py
uv run python scripts/build_cert_bundle.py --check
uv run python scripts/check_trust_boundary.py --axiom-json audit.json
```

## Quick links

`2.0.0` is the API-stabilization release candidate.
[Release Notes (`v2.0.0`)](docs/PHASE12_RELEASE_NOTES.md) · [Changelog](CHANGELOG.md)

[Five minutes to a certificate](docs/FIVE_MINUTES.md) ·
[Journal replication](docs/JOURNAL_REPLICATION.md) ·
[API stability](docs/API_STABILITY.md) ·
[Theorem index](THEOREMS.md) ·
[Open frontier and precise hypotheses](docs/PHASE11_FRONTIER.md) ·
[Certificate registry](certificates/registry.json) ·
[Citation](CITATION.cff) · [Apache 2.0](LICENSE)

The full bounded semialgebraic ramification theorem in #4 is proved in
`Uniform.Phase12.semialg_branch_analyticRamified`, and the #7–#10 Phase 12
follow-ups (observation-dependent strategies and multi-step behavioral history
filtering, multistate empirical `L¹` shadowing and mean-field equilibrium
convergence, measurable continuous-time Poisson path laws and finite-horizon
Bochner-integral uniform equilibrium transfer, and exact V-polytope halfspace
clipping plus behavioral promise realization in quitting games) are formally
verified in `lean/Uniform/Phase12/`. The unrestricted general-sum existence
theorems in #1, #2 and #5 remain documented post-GA boundaries, advanced with
concrete `K`-block product private correlation devices with exact fiber
factorization (`#1`), discounted minmax individual rationality, zero-exit
conditional exit-lottery extraction, and bias-potential punishment (`#2`), and
zero-target non-exit plus `k`-step on-path exit block insertion (`#5`). See
[docs/PHASE11_FRONTIER.md](docs/PHASE11_FRONTIER.md) for the exact hypotheses
and remaining post-GA targets of each result.
