# Five minutes to an exact regret certificate

From the source checkout, use Python 3.11 or later and uv.

    uv sync --frozen --extra dev
    uv run uniform doctor --fix
    uv run uniform init demo
    uv run uniform validate-game demo/game.json
    uv run uniform cert verify certificates/two_player_absorbing_witness.cert.json --json
    uv run uniform diff-game demo/game.json demo/game.json --jsonl

The doctor prints hints without changing the system. The certificate replay should
report zero regret. Comparing identical games yields no changed values.
Use integer or fraction strings such as "1/3" in the editor.

## After building Lean

With the pinned toolchain and dependencies built, run

    uv run uniform verify-pipeline demo/game.json

The grid in demo/uniform.toml sets the period and denominator. The search keeps
one candidate. Inspect regret.json, receipt.lean.txt and lean.log under the
reported .uniform-cache directory. Only same-period unilateral deviations are
covered. A zero bound here says nothing about deviations outside that class.
Lean reads the receipt from standard input. No proof file is installed.

For longer solver campaigns add --resume and --jsonl to solve-campaign or
stochastic-solve-campaign. Cached rational SAT proposals undergo fresh exact
checking. Each solver emits one record followed by a campaign summary.
