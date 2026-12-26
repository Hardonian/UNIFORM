# Phase 6 · Subgame perfection in finite quitting games

2026-12-26 · Lean 4.36.0 · **35 CLOSED (0-sorry), 3 OPEN (sorry)**

The [snapshot at f53f46b](https://github.com/Hardonian/UNIFORM/blob/f53f46b8028ee8de4c4c321b71a3e62ee0f85055/lean/Uniform/Frontier/FRONTIER_STATUS.md) preserves the original 573-result DAG and audit. [Promotion 671e7f0](https://github.com/Hardonian/UNIFORM/commit/671e7f057c2725dae87318b005c4f30396935332) moved 572 results into [Cardozo](../Cardozo/) and [CardozoAbsorbing2026](../CardozoAbsorbing2026.lean). All 572 passed a fresh `#print axioms` audit after promotion. The original subgame deviation equivalence remains in Frontier. The default target imports no Frontier module.

## What the targets mean

[Model](CardozoSPE/Model.lean) retains the three original propositions. The repository requires common thresholds across histories and states for both long Cesàro averages and small discount weights. [Cardozo §2](https://arxiv.org/pdf/2612.27767v1#page=2) uses undiscounted exit or perpetual payoffs. No general equivalence between these conventions is assumed here.

* **At most four players** · [Statement](CardozoSPE/Model.lean#L92). Closed for at most two players, including the empty type. For three or four players, `four_iff_residual` reduces the goal to the two existence problems below.
* **Solo preference** · [Statement](CardozoSPE/Model.lean#L113). A harmless solo exit pays each rival at least their own solo payoff. If the quitter also weakly prefers that exit to perpetual play, a sufficiently small positive quit probability gives a period-one profile. The collision bound and the stationary deviation bound are uniform over all behavioral deviations. `solo_iff_residual` isolates the remaining case.
* **Five players** · [Original statement](CardozoSPE/Model.lean#L102) **refuted**. Its pure profile is stationary and must deliver with zero error for every horizon and discount. Shifting a deviator's history back to the initial node preserves the entire stream against stationary opponents. Consequently this same profile works in every subgame. See [the negation](CardozoSPE/Stationary.lean#L66).
* **Contingent five-player variant** · [Five](CardozoSPE/Five.lean) encodes [Appendix C.2](https://arxiv.org/pdf/2612.27767v1#page=18) at d = 1/200 and λ = 1. In the [page 10 plan](https://arxiv.org/pdf/2612.27767v1#page=10), player 0 quits first. After unanimous waiting, players 3 and 4 quit. The first-stage payoff can favor waiting, but every later deviation payoff is bounded by the prescribed payoff. The initial average regret is at most 2B/n for stage bound B, and the Abel bridge gives discounted delivery. The same pure schedule works at every accuracy. In the threatened row player 4 gains 4 by waiting. This establishes failure for that plan alone.

## Open problems

[Residual](CardozoSPE/Reductions.lean#L22) requires at least three players, no pure Nash row of the simultaneous game with continuation paid on all-wait, some player strictly preferring a solo exit, and a harmed rival for every player who weakly prefers a solo exit. A harmed rival receives less than their own solo payoff.

| OPEN (sorry) | Exact remaining obligation |
|---|---|
| [open_harmful_solo](CardozoQuittingSPE2026.lean#L34) · line 35 | Prove [SoloResidual](CardozoSPE/Reductions.lean#L45) for every finite player type. Under Residual and unanimous weak solo preference, construct periodic profiles at every positive tolerance and control deviations across unbounded repetitions. |
| [open_mixed_three_four](CardozoQuittingSPE2026.lean#L41) · line 42 | Prove [MixedResidual](CardozoSPE/Reductions.lean#L50) under Residual, cardinality at most four and some player strictly preferring continuation. The remaining three- and four-player cases require periodic existence with uniform subgame bounds. |
| [open_five_exclusion](CardozoQuittingSPE2026.lean#L49) · line 52 | Find one positive tolerance excluding **every** behavioral profile, including nonperiodic ones, for `fiveGame`. Only the [contingent statement](CardozoSPE/Five.lean#L70) follows from such an exclusion. |

The three placeholders are confined to the entry module. Each `#guard_msgs` test expects one declaration warning for its placeholder. Removing the test and supplying a proof closes that node. No proved declaration depends on an open node.

## Closed proof DAG

Module order follows imports. The table records direct references to named Phase 6 lemmas in the proof source. A dash means no local theorem prerequisite. All rows are **CLOSED (0-sorry)**.

| Source | Result | Local prerequisites |
|---|---|---|
| [Model:49](CardozoSPE/Model.lean#L49) | `subgameDelivers_iff_update` | — |
| [Stationary:20](CardozoSPE/Stationary.lean#L20) | `subgameDelivers_of_period_one` | `subgameDelivers_iff_update` |
| [Stationary:50](CardozoSPE/Stationary.lean#L50) | `periodic_of_pure_initial` | `subgameDelivers_of_period_one` |
| [Stationary:66](CardozoSPE/Stationary.lean#L66) | `not_five_player_stationary` | `periodic_of_pure_initial` |
| [Stationary:72](CardozoSPE/Stationary.lean#L72) | `periodic_of_live_average` | `subgameDelivers_of_period_one` |
| [Pure:29](CardozoSPE/Pure.lean#L29) | `stage_receipt` | — |
| [Pure:37](CardozoSPE/Pure.lean#L37) | `exit_receipt` | — |
| [Pure:47](CardozoSPE/Pure.lean#L47) | `pure_stream` | `stage_receipt`, `exit_receipt` |
| [Pure:63](CardozoSPE/Pure.lean#L63) | `periodic_of_pure_row` | `stage_receipt`, `exit_receipt`, `pure_stream`, `periodic_of_live_average` |
| [Pure:86](CardozoSPE/Pure.lean#L86) | `update_wait` | — |
| [Pure:91](CardozoSPE/Pure.lean#L91) | `solo_receipt` | — |
| [Pure:95](CardozoSPE/Pure.lean#L95) | `periodic_of_wait` | `periodic_of_pure_row`, `update_wait`, `solo_receipt` |
| [Pure:106](CardozoSPE/Pure.lean#L106) | `periodic_of_solo` | `periodic_of_pure_row`, `solo_receipt` |
| [Pure:126](CardozoSPE/Pure.lean#L126) | `periodic_of_card_le_one` | `periodic_of_wait`, `periodic_of_solo` |
| [Mixer:24](CardozoSPE/Mixer.lean#L24) | `periodic_of_exit_cap` | `periodic_of_live_average` |
| [Mixer:71](CardozoSPE/Mixer.lean#L71) | `exit_wait` | — |
| [Mixer:76](CardozoSPE/Mixer.lean#L76) | `exit_quit` | — |
| [Mixer:82](CardozoSPE/Mixer.lean#L82) | `small_collision` | — |
| [Mixer:100](CardozoSPE/Mixer.lean#L100) | `periodic_of_harmless` | `periodic_of_exit_cap`, `exit_wait`, `exit_quit`, `small_collision`, `stage_receipt`, `exit_receipt`, `update_wait`, `solo_receipt` |
| [Two:23](CardozoSPE/Two.lean#L23) | `periodic_of_backed_solo` | `periodic_of_exit_cap`, `exit_wait`, `exit_quit`, `exit_receipt`, `update_wait` |
| [Two:124](CardozoSPE/Two.lean#L124) | `periodic_of_card_le_two` | `periodic_of_harmless`, `periodic_of_pure_row`, `solo_receipt`, `periodic_of_wait`, `periodic_of_solo`, `periodic_of_backed_solo` |
| [Reductions:29](CardozoSPE/Reductions.lean#L29) | `periodic_or_residual` | `periodic_of_harmless`, `periodic_of_pure_row`, `periodic_of_wait`, `periodic_of_card_le_two` |
| [Reductions:54](CardozoSPE/Reductions.lean#L54) | `solo_iff_residual` | `periodic_or_residual` |
| [Reductions:60](CardozoSPE/Reductions.lean#L60) | `four_iff_residual` | `periodic_or_residual` |
| [Reductions:72](CardozoSPE/Reductions.lean#L72) | `atMostFour_of_card_le_two` | `periodic_of_card_le_two` |
| [Threat:31](CardozoSPE/Threat.lean#L31) | `scheduled_cond` | — |
| [Threat:44](CardozoSPE/Threat.lean#L44) | `scheduled_exit` | `stage_receipt` |
| [Threat:64](CardozoSPE/Threat.lean#L64) | `scheduled_deviation_le` | `stage_receipt`, `scheduled_cond` |
| [Threat:90](CardozoSPE/Threat.lean#L90) | `dominance_of_threat` | `scheduled_cond`, `scheduled_exit`, `scheduled_deviation_le` |
| [Threat:121](CardozoSPE/Threat.lean#L121) | `initial_regret_le` | — |
| [Threat:143](CardozoSPE/Threat.lean#L143) | `pure_initial_of_tail` | `scheduled_exit`, `initial_regret_le` |
| [Five:55](CardozoSPE/Five.lean#L55) | `five_initial_dominance` | `dominance_of_threat` |
| [Five:61](CardozoSPE/Five.lean#L61) | `five_pure_initial` | `five_initial_dominance`, `pure_initial_of_tail` |
| [Five:65](CardozoSPE/Five.lean#L65) | `five_threat_gain` | — |
| [Five:75](CardozoSPE/Five.lean#L75) | `contingent_five_of_exclusion` | `five_pure_initial` |

## Verification transcript

`lake build Uniform.Frontier.CardozoQuittingSPE2026` and each `lake env lean <file>` ran from `lean/`. All nine invocations exited successfully without emitted warnings or errors. The placeholder diagnostics are checked as described above.

```text
✔ [5154/5159] Built Uniform.Frontier.CardozoSPE.Threat (10s)
✔ [5156/5159] Built Uniform.Frontier.CardozoSPE.Five (11s)
✔ [5158/5159] Built Uniform.Frontier.CardozoQuittingSPE2026 (11s)
Build completed successfully (5159 jobs).
.\Uniform\Frontier\CardozoSPE\Five.lean exit=0 diagnostics=0
.\Uniform\Frontier\CardozoQuittingSPE2026.lean exit=0 diagnostics=0
.\Uniform\Frontier\CardozoSPE\Model.lean exit=0 diagnostics=0
.\Uniform\Frontier\CardozoSPE\Mixer.lean exit=0 diagnostics=0
.\Uniform\Frontier\CardozoSPE\Pure.lean exit=0 diagnostics=0
.\Uniform\Frontier\CardozoSPE\Reductions.lean exit=0 diagnostics=0
.\Uniform\Frontier\CardozoSPE\Stationary.lean exit=0 diagnostics=0
.\Uniform\Frontier\CardozoSPE\Threat.lean exit=0 diagnostics=0
.\Uniform\Frontier\CardozoSPE\Two.lean exit=0 diagnostics=0
```

The full Frontier scan found zero instances of `admit|axiom|native_decide|ofReduceBool|unsafe` in Lean sources. Including `sorry|sorryAx` in the scan of `CardozoSPE/` also gave zero matches.

### Axiom audit

A standalone Lean module imported the entry module with `import all` and ran `#print axioms` for each named lemma and theorem. **35/35 closed results passed** the allowlist. Only the three open declarations contain `sorryAx`. The output below folds line breaks and omits the common namespace `Uniform.Frontier.CardozoQuittingSPE2026`.

```text
open_harmful_solo  [propext, sorryAx, Classical.choice, Quot.sound]
open_mixed_three_four  [propext, sorryAx, Classical.choice, Quot.sound]
open_five_exclusion  [propext, sorryAx, Classical.choice, Quot.sound]
five_initial_dominance  [propext, Classical.choice, Quot.sound]
five_pure_initial  [propext, Classical.choice, Quot.sound]
five_threat_gain  [propext, Classical.choice, Quot.sound]
contingent_five_of_exclusion  [propext, Classical.choice, Quot.sound]
periodic_of_exit_cap  [propext, Classical.choice, Quot.sound]
exit_wait  [propext, Classical.choice, Quot.sound]
exit_quit  [propext, Classical.choice, Quot.sound]
small_collision  [propext, Classical.choice, Quot.sound]
periodic_of_harmless  [propext, Classical.choice, Quot.sound]
subgameDelivers_iff_update  [propext, Classical.choice, Quot.sound]
stage_receipt  [propext, Classical.choice, Quot.sound]
exit_receipt  [propext, Classical.choice, Quot.sound]
pure_stream  [propext, Classical.choice, Quot.sound]
periodic_of_pure_row  [propext, Classical.choice, Quot.sound]
update_wait  [propext, Quot.sound]
solo_receipt  [propext, Classical.choice, Quot.sound]
periodic_of_wait  [propext, Classical.choice, Quot.sound]
periodic_of_solo  [propext, Classical.choice, Quot.sound]
periodic_of_card_le_one  [propext, Classical.choice, Quot.sound]
periodic_or_residual  [propext, Classical.choice, Quot.sound]
solo_iff_residual  [propext, Classical.choice, Quot.sound]
four_iff_residual  [propext, Classical.choice, Quot.sound]
atMostFour_of_card_le_two  [propext, Classical.choice, Quot.sound]
subgameDelivers_of_period_one  [propext, Classical.choice, Quot.sound]
periodic_of_pure_initial  [propext, Classical.choice, Quot.sound]
not_five_player_stationary  [propext, Classical.choice, Quot.sound]
periodic_of_live_average  [propext, Classical.choice, Quot.sound]
scheduled_cond  [propext, Classical.choice, Quot.sound]
scheduled_exit  [propext, Classical.choice, Quot.sound]
scheduled_deviation_le  [propext, Classical.choice, Quot.sound]
dominance_of_threat  [propext, Classical.choice, Quot.sound]
initial_regret_le  [propext, Classical.choice, Quot.sound]
pure_initial_of_tail  [propext, Classical.choice, Quot.sound]
periodic_of_backed_solo  [propext, Classical.choice, Quot.sound]
periodic_of_card_le_two  [propext, Classical.choice, Quot.sound]
```

### Default build and examples

Both commands exited 0. Gate output is excerpted to show the four checks and both promoted declarations.

```text
$ cd lean && lake build
Build completed successfully (5284 jobs).
$ cd .. && bash scripts/check_examples_gates.sh
=== Gate 1: Forbidden proof-escape scan in Uniform/ (excl. Frontier/), Uniform/Examples/, and UniformTest/ ===
PASS: zero sorry/admit/native_decide/ofReduceBool in Uniform/ (excl. Frontier/), Uniform/Examples/, and UniformTest/
=== Gate 2: Uniform/Frontier/ isolation from root library and default build ===
PASS: Uniform/Frontier/ is unimported by root library and default build target
=== Gate 3: Frontier stub marker & single-file sorry allowance ===
PASS: sorry stub confined strictly to UNPROVED CardozoQuittingSPE2026.lean
=== Gate 4: Compile UniformTest/ExamplesAudit.lean and audit #print axioms ===
'Uniform.CardozoAbsorbing2026.exists_uniform_equilibrium_absorbing_finite' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.CardozoAbsorbing2026.exists_uniform_equilibrium_quitting_finite' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
PASS: 89 audited theorems satisfy #print axioms <= {propext, Classical.choice, Quot.sound}
ALL EXAMPLES GATES PASSED
```
