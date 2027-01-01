# UNIFORM Lab

**Can a player profit by deviating?** Replay an exact equilibrium certificate,
inspect the deviation class it covers, and follow its provenance to the Lean
theorem. UNIFORM connects solver experiments on finite stochastic games to
reproducible rational and real-algebraic checks.

[**Audit PASS**](docs/RELEASE_SCORECARD.json) ·
[**149 audited modules · 6,260 kernel theorems · 2,829 definitions**](THEOREMS.md) ·
**3 standard axioms · 0 custom axioms** ·
[**7 solver certificates**](certificates/registry.json) ·
[**3 theorem receipts**](docs/PHASE11_FRONTIER.md) ·
[**11/11 LEAN_VERIFIED benchmarks**](benchmarks/manifest.json)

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
without solver inputs. Only the 11 manifest entries count toward release
coverage. The larger benchmark inventory includes proposed slots.

* The [statement lock](scripts/check_statement_lock.py) pins 37 theorem and
  19 definition signatures. The [axiom audit](scripts/check_lean_axioms.py)
  covers public and private declarations and permits only `propext`,
  `Classical.choice` and `Quot.sound`.
* Compare Python, Rust and Lean on shared exact witnesses. Three-way parity
  applies to the checked examples. The [float audit](scripts/check_no_float_in_exact.py)
  checks the exact Python and Rust source boundary, including Python ASTs.
* Verify the 16 [SHA-256 entries](SHA256SUMS). For signed offline bundles,
  check the Ed25519 signature against an independently trusted key.
  The [proof-check container](Dockerfile.proofcheck) supports isolated
  offline proof replay after setup.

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

`2.0.0rc4` is the API-stabilization release candidate.
[Release Notes (`v2.0.0-rc4`)](docs/PHASE12_RELEASE_NOTES.md) · [Changelog](CHANGELOG.md)

[Five minutes to a certificate](docs/FIVE_MINUTES.md) ·
[Journal replication](docs/JOURNAL_REPLICATION.md) ·
[API stability](docs/API_STABILITY.md) ·
[Theorem index](THEOREMS.md) ·
[Open frontier and precise hypotheses](docs/PHASE11_FRONTIER.md) ·
[Certificate registry](certificates/registry.json) ·
[Citation](CITATION.cff) · [Apache 2.0](LICENSE)

The general constructions in #1, #2, #4 and #5 remain open. Items #7–#10
have initial lemmas for filtering, population sensitivity, uniformization and
self-generating payoff sets. See the frontier notes for the assumptions of each result.
