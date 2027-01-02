# Exact solvers and experiments

## Interactive replay

From the checkout, run `uv pip install textual` in the development environment.
Run `uniform shell examples/one_player_zero.json` and press R to repeat the bounded
grid search. The shell evaluates up to 32 profiles in each of four shards.
Its audit counts come from the release scorecard. A proposal stays proposed.

In the web workbench, open **Policy laboratory**. Select a joint action for
each state, enter the rewards and the probability of switching to the other
state, then evaluate the policy. The HTTP stream sends 41 exact points.
At zero the plot uses the limiting stationary rewards, retaining distinct
values for two absorbing states. Each curve belongs to the selected policy.
The geometry panel projects a four-player APS section onto the last three
coordinates. An UNKNOWN box can still contain a root.

## Rust interface

Build with `cargo build --locked --manifest-path rust-scanner/Cargo.toml`.
The optional binding uses `maturin develop -m uniform-rs/Cargo.toml`.
Python selects the installed binding when available. Use `native=False`
to replay through the executable.

```python
from uniform_lab.exact_engine import exact
print(exact({"op":"lp", "a":[["2"]], "b":["3"], "c":["1"]}))
print(exact({"op":"nash", "a":[["1","0"],["0","1"]],
             "b":[["0","1"],["1","0"]]}))
```

LPs maximize c·x with Ax ≤ b and x ≥ 0. Infeasibility returns y ≥ 0 with
yA ≥ 0 and yb < 0. Use `pns` for small support enumeration or `ce` for row-major
joint probabilities. `aps_step` takes a quitting game and successor families.
The `clip` operation takes vertices and rows [normal…, bound].

```python
from uniform_lab.exact_engine import exact
print(exact({"op":"shapley", "method":"policy",
    "rewards":[[["0"]],[["1"]]],
    "transitions":[[["0","1"]],[["0","1"]]],
    "lambdas":["1/2","1/4","1/8"],"steps":8}))
```

The discount is the weight on current rewards. Each state's transition rows
follow row-major joint action order. Use `value` for value iteration.
Check the residual and its bound before interpreting the last iterate.
The three-point trend is a proposal for symbolic analysis. It proves no limit.

## Symbolic and interop APIs

* Install SymPy to call `uniform_lab.elimination.triangular` or `puiseux`.
  Supply sparse MultivariatePolynomial objects. The curve variables are λ and v.
  Only rational leading coefficients and nonnegative exponents are followed.
  A nonempty residual records the truncation error.
* `uniform_lab.bivariate.prune_nd` returns JSON data. Call `verify_exclusion`
  with the original system and box to replay every exclusion.
* `uniform_lab.lean_exporter.export_semantic` accepts the reviewed cyclic
  period-three and exact Solan–Vieille Sturm receipts. Check the resulting
  text with `lake env lean --stdin` inside lean/.
* `tools.uniform_interop.training.export_policy` accepts the environment,
  ordered observations and a distribution callback. Inspect the snapped profile
  before applying `audit`. The sufficient uniform test requires harmonic values
  and superharmonic deviations. UNKNOWN is inconclusive.
* `tools.uniform_interop.linear.solve` accepts a nonnegative LP with optional
  integer column indices. Install highspy for a confined HiGHS proposal.
  External output never establishes optimality. The exact search checks it.
* `tools.uniform_interop.provers.write` writes UniformWitness.thy or a .v file.
  Supply a companion witness for v2 claims with no numerical payload.

## Build this manual

Install mkdocs-material, the Rust wasm32-unknown-unknown target and
wasm-bindgen-cli 0.2.126. Run `python scripts/build_manual.py` at the project
root and serve the result with `python -m http.server --directory scratch/manual-site`.
Open the local replay page to inspect a certificate without sending it to a server.
