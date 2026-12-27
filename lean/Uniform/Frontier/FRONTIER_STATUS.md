# Phase 6 · Subgame perfection in finite quitting games

**All three obligations closed.** Promoted to the root library · Lean 4.36.0 · 61 source files · 386 named lemmas and theorems · zero placeholders.

After [the isolated snapshot](https://github.com/Hardonian/UNIFORM/commit/e9a09865846fb2412bfc5a3f554452be2649213b), the modules moved to [Uniform/CardozoSPE](../CardozoSPE/). The root imports [the entry module](../CardozoQuittingSPE2026.lean). The examples gate checks the promoted proof names and rejects proof escapes throughout Frontier.

## Results

The proofs follow [Marcos Cardozo, *Subgame perfect equilibria in finite quitting games*, v1](https://arxiv.org/pdf/2612.27767v1). The formal statements in [Model](../CardozoSPE/Model.lean) require common thresholds across histories and states for long Cesàro averages and small discount weights.

| Original obligation | Verified result |
|---|---|
| Line 35 · Unanimous solo preference | [`solo_preference`](../CardozoSPE/Long.lean#L120) gives periodic existence for every finite player set. [`open_harmful_solo`](../CardozoQuittingSPE2026.lean#L26) preserves the residual interface. |
| Line 42 · At most four players | [`at_most_four`](../CardozoSPE/Mixed.lean#L148) covers arbitrary continuation payoffs. [`open_mixed_three_four`](../CardozoQuittingSPE2026.lean#L30) preserves the opposing-preference interface. |
| Line 52 · Five-player exclusion | [`five_behavioral`](../CardozoSPE/Exclusion.lean#L90) excludes every behavioral profile for the concrete game at ε = 1 / (6 × 10³⁰). [`open_five_exclusion`](../CardozoQuittingSPE2026.lean#L34) supplies the existential form. |

The original stationary counterexample remains refuted by [`not_five_player_stationary`](../CardozoSPE/Stationary.lean#L66). The contingent version [`contingent_five`](../CardozoSPE/Exclusion.lean#L97) combines the history-dependent initial schedule from [`five_pure_initial`](../CardozoSPE/Five.lean#L61) with the uniform behavioral exclusion.

## Proof map

1. **Uniform delivery.** [`cum_live`](../CardozoSPE/Live.lean#L33) follows the unique nonabsorbed history. [`Cycle.spe`](../CardozoSPE/Cycle.lean#L101) controls all phases and deviations, including histories with zero probability. The estimates handle both evaluation conventions.
2. **All exits harmful.** [`long_lists`](../CardozoSPE/Long.lean#L96) applies Appendix A's degree argument to the clipped response map. Repetition and rival hazard estimates give [`periodic_of_harmful_lists`](../CardozoSPE/Repetition.lean#L223). This proves the missing branch of the solo-preference theorem.
3. **Some harmless exit.** [`periodic_two_rates`](../CardozoSPE/Rates.lean#L122) covers the two-rate alternative. [`BoundedFloors.sequence`](../CardozoSPE/Floors.lean#L217) and [`FloorPoint.regret`](../CardozoSPE/Floors.lean#L112) handle §4.2 with the game's payoff bound. A strict limiting gain gives the cyclic signs and positive weights. [`Signs.triple`](../CardozoSPE/Mixed.lean#L35) returns all coordinates to the starting payoff after the three backward moves. [`Triple.periodic`](../CardozoSPE/Blocks.lean#L218) subdivides the moves and repeats the blocks.
4. **Behavioral exclusion.** [`period_of_uniform_tail`](../CardozoSPE/Period.lean#L81) reduces arbitrary profiles to finite periods with controlled slack. The proof checks each exit column and interpolates independent mixed choices. [`peak_bound`](../CardozoSPE/Peak.lean#L158) bounds player 0's rate. [`corner`](../CardozoSPE/Corner.lean#L42) propagates the low-payoff estimates backward. [`participation`](../CardozoSPE/Exclusion.lean#L62) bounds player 3's participation by 7% from every cut. [`participation_impossible`](../CardozoSPE/Obstruction.lean#L87) gives the final contradiction.

## Verification

[Exact declaration-by-declaration axiom output and gate transcripts](PHASE6_AUDIT.md) cover every named lemma and theorem, including the original 35. The axiom sets are subsets of `{propext, Classical.choice, Quot.sound}`. There are 384 with all three, one with only `propext` and `Quot.sound`, and one with only `propext`.

| Check | Result |
|---|---|
| Independent `lake env lean` calls on the Frontier sources | 61/61 succeeded without warnings |
| Forbidden tokens, including the entry module | 0 matches, ripgrep exit 1 |
| `lake build Uniform.CardozoQuittingSPE2026` | Build completed successfully (5355 jobs). |
| `lake build` | Build completed successfully (5406 jobs). |
| `bash scripts/check_examples_gates.sh` | PASS: 475 audited theorems satisfy #print axioms <= {propext, Classical.choice, Quot.sound} |

## Dependency DAG

Rows are in dependency order. The middle column lists direct imports within Phase 6. The right column counts named lemmas and theorems in the file.

| Source | Phase 6 imports | Count |
|---|---|---:|
| [Model](../CardozoSPE/Model.lean) | — | 1 |
| [Stationary](../CardozoSPE/Stationary.lean) | Model | 4 |
| [Pure](../CardozoSPE/Pure.lean) | Stationary | 9 |
| [Threat](../CardozoSPE/Threat.lean) | Pure | 6 |
| [Five](../CardozoSPE/Five.lean) | Threat | 4 |
| [Mixer](../CardozoSPE/Mixer.lean) | Pure | 5 |
| [Two](../CardozoSPE/Two.lean) | Mixer | 2 |
| [Live](../CardozoSPE/Live.lean) | Mixer | 6 |
| [Reductions](../CardozoSPE/Reductions.lean) | Two | 4 |
| [Collision](../CardozoSPE/Collision.lean) | Live | 10 |
| [Delivery](../CardozoSPE/Delivery.lean) | Live | 4 |
| [Cycle](../CardozoSPE/Cycle.lean) | Delivery | 3 |
| [Rival](../CardozoSPE/Rival.lean) | Cycle, Collision, Reductions | 5 |
| [Repetition](../CardozoSPE/Repetition.lean) | Rival | 8 |
| [Terminal](../CardozoSPE/Terminal.lean) | Repetition | 10 |
| [FivePath](../CardozoSPE/FivePath.lean) | Terminal, Five | 5 |
| [Floors](../CardozoSPE/Floors.lean) | Repetition | 9 |
| [Index](../CardozoSPE/Index.lean) | Floors | 3 |
| [Loss](../CardozoSPE/Loss.lean) | Terminal | 5 |
| [Blocks](../CardozoSPE/Blocks.lean) | Floors | 7 |
| [Descent](../CardozoSPE/Descent.lean) | Index | 10 |
| [Lone](../CardozoSPE/Lone.lean) | FivePath, Loss | 6 |
| [Price](../CardozoSPE/Price.lean) | Descent | 8 |
| [Tails](../CardozoSPE/Tails.lean) | Floors, Lone | 8 |
| [Field](../CardozoSPE/Field.lean) | Price | 14 |
| [Margin](../CardozoSPE/Margin.lean) | Field | 8 |
| [Returns](../CardozoSPE/Returns.lean) | Tails | 5 |
| [Segment](../CardozoSPE/Segment.lean) | Margin | 3 |
| [Long](../CardozoSPE/Long.lean) | Segment | 6 |
| [Period](../CardozoSPE/Period.lean) | Returns | 4 |
| [Expansion](../CardozoSPE/Expansion.lean) | Long | 5 |
| [Rates](../CardozoSPE/Rates.lean) | Expansion | 8 |
| [Scaled](../CardozoSPE/Scaled.lean) | Rates | 5 |
| [Forecast](../CardozoSPE/Forecast.lean) | Period, Rates | 4 |
| [Limit](../CardozoSPE/Limit.lean) | Scaled | 1 |
| [Signs](../CardozoSPE/Signs.lean) | Limit | 5 |
| [Balance](../CardozoSPE/Balance.lean) | Signs, Blocks | 5 |
| [Equations](../CardozoSPE/Equations.lean) | Forecast | 5 |
| [Mixed](../CardozoSPE/Mixed.lean) | Balance | 4 |
| [Circuit](../CardozoSPE/Circuit.lean) | Equations | 7 |
| [Columns](../CardozoSPE/Columns.lean) | Circuit | 7 |
| [Accounts](../CardozoSPE/Accounts.lean) | Columns | 12 |
| [Premiums](../CardozoSPE/Premiums.lean) | Accounts | 5 |
| [Obstruction](../CardozoSPE/Obstruction.lean) | Premiums | 4 |
| [Surplus](../CardozoSPE/Surplus.lean) | Obstruction | 7 |
| [Barrier](../CardozoSPE/Barrier.lean) | Surplus | 10 |
| [Control](../CardozoSPE/Control.lean) | Barrier | 12 |
| [Link](../CardozoSPE/Link.lean) | Control | 9 |
| [Peak](../CardozoSPE/Peak.lean) | Link | 12 |
| [Charge](../CardozoSPE/Charge.lean) | Peak | 13 |
| [Motion](../CardozoSPE/Motion.lean) | Charge | 8 |
| [Zone](../CardozoSPE/Zone.lean) | Motion | 6 |
| [Ledger](../CardozoSPE/Ledger.lean) | Zone | 7 |
| [Propagation](../CardozoSPE/Propagation.lean) | Ledger | 3 |
| [Corner](../CardozoSPE/Corner.lean) | Propagation | 3 |
| [Marks](../CardozoSPE/Marks.lean) | Corner | 5 |
| [Offset](../CardozoSPE/Offset.lean) | Marks | 8 |
| [Combine](../CardozoSPE/Combine.lean) | Offset | 6 |
| [Group](../CardozoSPE/Group.lean) | Combine | 5 |
| [Exclusion](../CardozoSPE/Exclusion.lean) | Group | 10 |
| [CardozoQuittingSPE2026](../CardozoQuittingSPE2026.lean) | Mixed, Exclusion | 3 |
