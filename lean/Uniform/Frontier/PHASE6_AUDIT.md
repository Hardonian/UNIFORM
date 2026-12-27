# Phase 6 verification transcript

Isolated Frontier snapshot · Lean 4.36.0. [Proof map](FRONTIER_STATUS.md)

## Axiom audit

The following is the exact output of `#print axioms` for all 386 named lemmas and theorems, in source order within each file. Exit code 0.

```text
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.unit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.joint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.survive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.paid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.before' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.waited' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.wait_floor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.bound_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.covers_of_gap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.tiny' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.low_degree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.opponents_wait' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Signs.balance' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.bary_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.prepend_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.prepend_gain' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.bary_gain' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.reserve_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.reserve_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.union_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.payout' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.high_good' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.high_back' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.high_all' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.no_high' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.low_cut' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.zero_rate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Block.append' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Block.repeat_spe' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.small_block' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.prepend_twice' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.admissible_half' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.solo_block' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Triple.periodic' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.fee_cap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.fee_nn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.bank_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.bill_sum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.bill_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.bill_nn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.bill_cap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.bill_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.rate_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.toll' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.beta' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.upper_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.ceiling_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.periodic_lower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.lower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.atCut' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.stop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.wait' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.budget' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.premium' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.hazard_wait_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.hazard_forced' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.hazard_split' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.rival_le_hazard' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.mass_solo' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.expect_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.solo_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.forced_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.waiting_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.prescribed_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.pure_columns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.cast_columns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.affine_wait' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.affine_mass' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.affine_coord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.combine_columns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.all_columns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.marked_potential' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.first_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.compare_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.compare_three' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.compare_four' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.combine' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.mass_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.mass_floor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.rival_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.rival_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.prob_wait' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.nonneg_delta' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.quit_wait' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.wait_error' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.predecessor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.zero_lower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.ordinary_lower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.two_lower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.to_start' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.wrap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.corner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.cycle_live' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Cycle.averages' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Cycle.spe' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.spe_of_averages' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.periodic_budget' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.update_comparison' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.cumulative_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Descent.region_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Descent.component_data' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Descent.on_boundary' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Descent.root_inside' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Descent.component_deg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Descent.edge' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Descent.min_idle' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Descent.change_region' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Descent.lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Descent.impossible' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.survival' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.affine' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.evaluate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.evaluate_wait' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.evaluate_quit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.track_wrap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.initial_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.below' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.inf_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.participation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.impossible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.no_period' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.five_finite' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.five_behavioral' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.contingent_five' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.gain_self' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.zero_hazard' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.excess_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.expansion_on' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.expansion' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.clip_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.row_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.row_continuous' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.project_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.project_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.mass_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.next_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.response_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.field_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.field_degree' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.field_root' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.mass_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.advance_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.score_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.five_initial_dominance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.five_pure_initial' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.five_threat_gain' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.contingent_five_of_exclusion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.terminal_exit' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.terminal_wait' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.DateEq.pure_switch' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.five_row_switch' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.five_mixes_on_every_tail' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.rate_le_hazard' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.rate_le_rival' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.rival_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.floor_fixed_point' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.receipt_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.FloorPoint.regret' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.stationary_of_receipts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.stationary_or_bounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.BoundedFloors.sequence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.table_rat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.table_real' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.change_rate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.interpolate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.start_group' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.pre_mark' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.group_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.track_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.track_cap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.degree_tube' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.index_constant' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.index_idle' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.expense_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.ledger_start' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.ledger_zone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.expense_next' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.room_next' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.ledger_first' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.ledger_third' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.stationary_or_weights' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.m_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.m_nn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.q_ge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.joint_m' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.paid_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.paid_four' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.zero_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.premium_cap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.link' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.cum_live' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.rate_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.rate_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.split_row' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.split_advance' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.liveRow_update' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Alone.rows' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.alone_advance' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.alone_join' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.alone_constant' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.lone_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.no_single_controller' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.descent_drop' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.no_price' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.long_lists' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.harmful_lists' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.solo_residual' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.solo_preference' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.terminal_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.DateEq.action' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.waitLoss_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.deviation_for_loss' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.DateEq.loss' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.margin_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.margin_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.margin_attain' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.field_idle' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.field_strict' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.root_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.root_positive' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.root_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.first_upper' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.support' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.marked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.wait_four_charge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.marked_rate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.bary_returns' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Signs.triple' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.mixed_residual' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.at_most_four' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.periodic_of_exit_cap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.exit_wait' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.exit_quit' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.small_collision' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.periodic_of_harmless' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.subgameDelivers_iff_update' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.product_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.lower_move' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.lower_move'' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.upper_move' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.loss_four' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.rise_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.change_three' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.change_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.two_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.cover_three' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.wait_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.participation_impossible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.offset_upper' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.collision_charge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.debit_floor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.debit_bill' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.debit_nn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.unmarked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.adjusted_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.four_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.stop_close' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.high_forces_three' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.high_collision' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.high_four' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.high_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.high_pressure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.high_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.high_fraction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.high_input' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.high_third_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.high_fourth_input' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.peak_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.PeriodTest.cycle' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.return_charge' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.period_of_uniform_tail' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.five_exclusion_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.cover_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.four_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.cover_four' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.one_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.cover_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.box_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.output_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.advance_lip' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.output_lip' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Passes.nearby' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.totals_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.totals_extend' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.price_of_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.ledger_extra' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.ledger_total' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.ledger_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.stage_receipt' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.exit_receipt' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.pure_stream' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.periodic_of_pure_row' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.update_wait' depends on axioms: [propext, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.solo_receipt' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.periodic_of_wait' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.periodic_of_solo' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.periodic_of_card_le_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.waiting_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.stop_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.received_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.pass_small' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.received_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.lone_hazard' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.two_rates_row' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.periodic_two_rates' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.periodic_or_residual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.solo_iff_residual' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.four_iff_residual' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.atMostFour_of_card_le_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.returning_cuts' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.advance_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.cyclic_values' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.return_error' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.advance_difference' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.comparisons_of_lists' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.periodic_of_harmful_lists' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.solo_of_harmful_lists' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.available_self' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.available_bdd' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.best_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.best_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.simultaneous_return' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Comparison.gains' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Comparison.drift' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Comparison.rival_exit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Comparison.cycle' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.periodic_of_comparisons' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.payment_error' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Sample.error' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Sample.rest_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Sample.small_regret' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.samples' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.segment_row' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.segment_price' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.solo_segment' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.harmless_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.harms' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Weights.compensates' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.three_signs' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Signs.sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.subgameDelivers_of_period_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.periodic_of_pure_initial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.not_five_player_stationary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.periodic_of_live_average' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.small_of_gap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.small_rate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.wait_actual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.small_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.common_wait' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.good_wait' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.good_small' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.uniformTail_of_spe' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.UniformTail.date' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.tailAverage_shift' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.UniformTail.shift' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.RowsConverge.avg' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.RowsConverge.closed' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.shifted_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.recurrent_rivals' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.live_mean_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.continuation_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.truncated_variation' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.truncated_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.terminal_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.stage_truncated' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.path_average_tendsto' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.waitPath_length' depends on axioms: [propext]
'Uniform.Frontier.CardozoQuittingSPE2026.dateEq_of_spe' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.terminal_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.scheduled_cond' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.scheduled_exit' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.scheduled_deviation_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.dominance_of_threat' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.initial_regret_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.pure_initial_of_tail' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.periodic_of_backed_solo' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.periodic_of_card_le_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.zone_rates' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.zone_four' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.zone_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.zone_low' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.zone_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.Counterexample.Circuit.zone_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.open_harmful_solo' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.open_mixed_three_four' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoQuittingSPE2026.open_five_exclusion' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Source and build checks

```text
$ rg -n "\b(sorry|sorryAx|admit|axiom|native_decide|ofReduceBool|unsafe)\b" lean/Uniform/Frontier/ --glob '*.lean'
No matches (exit 1)
$ cd lean
$ lake build Uniform.Frontier.CardozoQuittingSPE2026
Build completed successfully (5355 jobs).
$ lake build
Build completed successfully (5284 jobs).
```

## Independent checks on the isolated snapshot

Each command ran from `lean/` and produced no warnings. The bracketed number is the process exit code.

```text
[0] lake env lean Uniform/Frontier/CardozoQuittingSPE2026.lean
[0] lake env lean Uniform/Frontier/CardozoSPE/Accounts.lean
[0] lake env lean Uniform/Frontier/CardozoSPE/Balance.lean
[0] lake env lean Uniform/Frontier/CardozoSPE/Barrier.lean
[0] lake env lean Uniform/Frontier/CardozoSPE/Blocks.lean
[0] lake env lean Uniform/Frontier/CardozoSPE/Charge.lean
[0] lake env lean Uniform/Frontier/CardozoSPE/Circuit.lean
[0] lake env lean Uniform/Frontier/CardozoSPE/Collision.lean
[0] lake env lean Uniform/Frontier/CardozoSPE/Columns.lean
[0] lake env lean Uniform/Frontier/CardozoSPE/Combine.lean
[0] lake env lean Uniform/Frontier/CardozoSPE/Control.lean
[0] lake env lean Uniform/Frontier/CardozoSPE/Corner.lean
[0] lake env lean Uniform/Frontier/CardozoSPE/Cycle.lean
[0] lake env lean Uniform/Frontier/CardozoSPE/Delivery.lean
[0] lake env lean Uniform/Frontier/CardozoSPE/Descent.lean
[0] lake env lean Uniform/Frontier/CardozoSPE/Equations.lean
[0] lake env lean Uniform/Frontier/CardozoSPE/Exclusion.lean
[0] lake env lean Uniform/Frontier/CardozoSPE/Expansion.lean
[0] lake env lean Uniform/Frontier/CardozoSPE/Field.lean
[0] lake env lean Uniform/Frontier/CardozoSPE/Five.lean
[0] lake env lean Uniform/Frontier/CardozoSPE/FivePath.lean
[0] lake env lean Uniform/Frontier/CardozoSPE/Floors.lean
[0] lake env lean Uniform/Frontier/CardozoSPE/Forecast.lean
[0] lake env lean Uniform/Frontier/CardozoSPE/Group.lean
[0] lake env lean Uniform/Frontier/CardozoSPE/Index.lean
[0] lake env lean Uniform/Frontier/CardozoSPE/Ledger.lean
[0] lake env lean Uniform/Frontier/CardozoSPE/Limit.lean
[0] lake env lean Uniform/Frontier/CardozoSPE/Link.lean
[0] lake env lean Uniform/Frontier/CardozoSPE/Live.lean
[0] lake env lean Uniform/Frontier/CardozoSPE/Lone.lean
[0] lake env lean Uniform/Frontier/CardozoSPE/Long.lean
[0] lake env lean Uniform/Frontier/CardozoSPE/Loss.lean
[0] lake env lean Uniform/Frontier/CardozoSPE/Margin.lean
[0] lake env lean Uniform/Frontier/CardozoSPE/Marks.lean
[0] lake env lean Uniform/Frontier/CardozoSPE/Mixed.lean
[0] lake env lean Uniform/Frontier/CardozoSPE/Mixer.lean
[0] lake env lean Uniform/Frontier/CardozoSPE/Model.lean
[0] lake env lean Uniform/Frontier/CardozoSPE/Motion.lean
[0] lake env lean Uniform/Frontier/CardozoSPE/Obstruction.lean
[0] lake env lean Uniform/Frontier/CardozoSPE/Offset.lean
[0] lake env lean Uniform/Frontier/CardozoSPE/Peak.lean
[0] lake env lean Uniform/Frontier/CardozoSPE/Period.lean
[0] lake env lean Uniform/Frontier/CardozoSPE/Premiums.lean
[0] lake env lean Uniform/Frontier/CardozoSPE/Price.lean
[0] lake env lean Uniform/Frontier/CardozoSPE/Propagation.lean
[0] lake env lean Uniform/Frontier/CardozoSPE/Pure.lean
[0] lake env lean Uniform/Frontier/CardozoSPE/Rates.lean
[0] lake env lean Uniform/Frontier/CardozoSPE/Reductions.lean
[0] lake env lean Uniform/Frontier/CardozoSPE/Repetition.lean
[0] lake env lean Uniform/Frontier/CardozoSPE/Returns.lean
[0] lake env lean Uniform/Frontier/CardozoSPE/Rival.lean
[0] lake env lean Uniform/Frontier/CardozoSPE/Scaled.lean
[0] lake env lean Uniform/Frontier/CardozoSPE/Segment.lean
[0] lake env lean Uniform/Frontier/CardozoSPE/Signs.lean
[0] lake env lean Uniform/Frontier/CardozoSPE/Stationary.lean
[0] lake env lean Uniform/Frontier/CardozoSPE/Surplus.lean
[0] lake env lean Uniform/Frontier/CardozoSPE/Tails.lean
[0] lake env lean Uniform/Frontier/CardozoSPE/Terminal.lean
[0] lake env lean Uniform/Frontier/CardozoSPE/Threat.lean
[0] lake env lean Uniform/Frontier/CardozoSPE/Two.lean
[0] lake env lean Uniform/Frontier/CardozoSPE/Zone.lean
```

## Examples gate

```text
$ bash scripts/check_examples_gates.sh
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
'Uniform.Examples.FearonPreventiveWar.isSPE_iff_update' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Examples.FearonPreventiveWar.peacefulProfile_phase_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Examples.FearonPreventiveWar.stage_war0' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Examples.FearonPreventiveWar.stage_war1' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Examples.FearonPreventiveWar.subgamePayoff_sum_le_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Examples.FearonPreventiveWar.subgamePayoff_eq_one_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Examples.FearonPreventiveWar.subgamePayoff_attackDecliner_peace0' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Examples.FearonPreventiveWar.subgamePayoff_attackRiser_peace1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Examples.FearonPreventiveWar.decliner_peace1_ceiling_of_SPE' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Examples.FearonPreventiveWar.no_peaceful_SPE' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Examples.FearonPreventiveWar.witness_warPayoff_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Examples.FearonPreventiveWar.witness_peace_pareto_dominates_war' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Examples.FearonPreventiveWar.witness_threshold_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Examples.FearonPreventiveWar.witness_no_peaceful_SPE_of_lt_four_sevenths' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Examples.FearonPreventiveWar.witness_fearon_paradox' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Examples.SchellingEscalation.isDiscountedNash_iff_update' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Examples.SchellingEscalation.periodTwoTest_phase_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Examples.SchellingEscalation.escalationProfile_stream_crisis' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Examples.SchellingEscalation.escalationProfile_discounted_crisis' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Examples.SchellingEscalation.bellmanTable_defender_superharmonic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Examples.SchellingEscalation.bellmanTable_challenger_superharmonic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Examples.SchellingEscalation.testProfile_stream_crisis' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Examples.SchellingEscalation.testProfile_discounted_crisis' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Examples.SchellingEscalation.escalation_equilibrium_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Examples.SchellingEscalation.witness_deterrence_threshold_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Examples.SchellingEscalation.witness_defender_credible_against_test_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Examples.SchellingEscalation.witness_schelling_credibility_window' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Examples.Blotto3Front.blottoPayoff_antisymm' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Examples.Blotto3Front.majorityPayoff_antisymm' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Examples.Blotto3Front.counterAlloc_beats' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Examples.Blotto3Front.no_pure_nash_equilibrium' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Examples.Blotto3Front.expect_blottoEqDist' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Examples.Blotto3Front.blottoPayoff_against_eq_le_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Examples.Blotto3Front.majorityPayoff_against_eq_le_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Examples.Blotto3Front.support_payoff_against_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Examples.Blotto3Front.blottoMixedGame_eq_value' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Examples.Blotto3Front.blottoMixedGame_update_le_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Examples.Blotto3Front.blottoMixedGame_isNash' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Examples.Blotto3Front.blottoRepeatedProfile_phase_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Examples.Blotto3Front.blottoRepeatedGame_delivers_average' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Examples.Blotto3Front.blottoRepeatedGame_isUniformEquilibriumPayoff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Examples.RubinsteinSanctions.isDiscountedNash_iff_update' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Examples.RubinsteinSanctions.rubinstein_unique_spe_split' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Examples.RubinsteinSanctions.outside_option_binds_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Examples.RubinsteinSanctions.witness_binding_threshold_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Examples.RubinsteinSanctions.stationaryBargainProfile_phase_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Examples.RubinsteinSanctions.nonBinding_bellman_superharmonic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Examples.RubinsteinSanctions.binding_bellman_superharmonic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Examples.RubinsteinSanctions.witness_nonBinding_isNash' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Examples.RubinsteinSanctions.witness_binding_isNash' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Examples.RubinsteinSanctions.witness_rubinstein_sanctions' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Examples.AllianceDeterrence.isSPE_iff_update' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Examples.AllianceDeterrence.stationaryAllianceProfile_phase_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Examples.AllianceDeterrence.natoProfile_subgamePayoff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Examples.AllianceDeterrence.ally_abandon_subgamePayoff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Examples.AllianceDeterrence.natoValue_bellman_superharmonic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Examples.AllianceDeterrence.nato_credible_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Examples.AllianceDeterrence.collapseProfile_subgamePayoff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Examples.AllianceDeterrence.collapseValue_bellman_superharmonic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Examples.AllianceDeterrence.cheapTalkCollapseProfile_isSPE' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Examples.AllianceDeterrence.witness_nato_threshold_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Examples.AllianceDeterrence.witness_alliance_deterrence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Examples.TariffWarMonitoring.isDiscountedNash_iff_update' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Examples.TariffWarMonitoring.grimTriggerProfile_phase_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Examples.TariffWarMonitoring.grimTrigger_discounted_coop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Examples.TariffWarMonitoring.oneShotDefect_discounted_coop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Examples.TariffWarMonitoring.coopBellmanTable_superharmonic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Examples.TariffWarMonitoring.grimTrigger_equilibrium_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Examples.TariffWarMonitoring.witness_patience_threshold_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Examples.TariffWarMonitoring.witness_beta_threshold_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Examples.TariffWarMonitoring.witness_tariff_monitoring' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Examples.BlottoAsymmetric.expect_strongEqDist' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Examples.BlottoAsymmetric.expect_weakEqDist' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Examples.BlottoAsymmetric.weak_cap_le_seven_sixths' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Examples.BlottoAsymmetric.strong_guarantee_ge_seven_sixths' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Examples.BlottoAsymmetric.blottoAsymMixedGame_update_le_value' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Examples.BlottoAsymmetric.blottoAsymMixedGame_eq_value' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Examples.BlottoAsymmetric.blottoAsymMixedGame_isNash' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Examples.BlottoAsymmetric.no_pure_nash_equilibrium' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Examples.BlottoAsymmetric.blottoAsymRepeatedProfile_phase_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Examples.BlottoAsymmetric.blottoAsymRepeatedGame_delivers_average' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Examples.BlottoAsymmetric.blottoAsymRepeatedGame_isUniformEquilibriumPayoff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'UniformTest.ExamplesAudit.mixed_row_timing_pin' depends on axioms: [propext, Classical.choice, Quot.sound]
'UniformTest.ExamplesAudit.mixed_row_timing_pin_one_third' depends on axioms: [propext, Classical.choice, Quot.sound]
'UniformTest.ExamplesAudit.schelling_mixed_row_timing_pin' depends on axioms: [propext, Classical.choice, Quot.sound]
'UniformTest.ExamplesAudit.alliance_mixed_row_timing_pin' depends on axioms: [propext, Classical.choice, Quot.sound]
'UniformTest.ExamplesAudit.alliance_mixed_row_timing_pin_one_third' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
PASS: 89 audited theorems satisfy #print axioms <= {propext, Classical.choice, Quot.sound}
ALL EXAMPLES GATES PASSED
```
