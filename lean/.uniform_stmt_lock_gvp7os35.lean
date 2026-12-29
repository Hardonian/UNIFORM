import Lean
import Uniform

open Lean

private def renderCanonical (e : Expr) : MetaM String := do
  withOptions (fun o =>
    let o := o.setBool `pp.universes true
    let o := o.setBool `pp.explicit true
    let o := o.setBool `pp.fullNames true
    o.setBool `pp.proofs false) do
    let fmt ← Meta.ppExpr e
    return fmt.pretty 1000000

private def renderReadable (e : Expr) : MetaM String := do
  withOptions (fun o =>
    let o := o.setBool `pp.universes false
    o.setBool `pp.explicit false) do
    let fmt ← Meta.ppExpr e
    return fmt.pretty 1000000

#eval show MetaM Unit from do
  let env ← getEnv
  let thms : List Name := [`Uniform.CardozoAbsorbing2026.quittingGame_isAbsorbingGame, `Uniform.CardozoAbsorbing2026.exists_limiting_minmax, `Uniform.CardozoAbsorbing2026.local_label_degree_comparison, `Uniform.CardozoAbsorbing2026.exists_strict_floor_of_priceMinimum, `Uniform.CardozoAbsorbing2026.safeProductProposition_of_floor_selection, `Uniform.CardozoAbsorbing2026.exists_safeProductProposition_of_not_vanishingTreeError, `Uniform.CardozoAbsorbing2026.exists_uniform_equilibrium_absorbing_finite, `Uniform.CardozoAbsorbing2026.exists_uniform_equilibrium_quitting_finite, `Uniform.Cardozo.exists_uniform_equilibrium_absorbing_card_le_one, `Uniform.Cardozo.exists_uniform_equilibrium_quitting_card_le_two, `Uniform.Cardozo.solanVieille2002_isAbsorbingGame, `Uniform.Cardozo.solanVieille2002_delivers_discounted_of_gt_regret, `Uniform.CardozoQuittingSPE2026.subgameDelivers_iff_update, `Uniform.CardozoQuittingSPE2026.subgameDelivers_of_period_one, `Uniform.CardozoQuittingSPE2026.periodic_of_pure_initial, `Uniform.CardozoQuittingSPE2026.not_five_player_stationary, `Uniform.CardozoQuittingSPE2026.five_initial_dominance, `Uniform.CardozoQuittingSPE2026.five_pure_initial, `Uniform.CardozoQuittingSPE2026.five_threat_gain, `Uniform.CardozoQuittingSPE2026.solo_residual, `Uniform.CardozoQuittingSPE2026.solo_preference, `Uniform.CardozoQuittingSPE2026.mixed_residual, `Uniform.CardozoQuittingSPE2026.at_most_four, `Uniform.CardozoQuittingSPE2026.five_finite, `Uniform.CardozoQuittingSPE2026.five_behavioral, `Uniform.CardozoQuittingSPE2026.contingent_five, `Uniform.CardozoQuittingSPE2026.open_harmful_solo, `Uniform.CardozoQuittingSPE2026.open_mixed_three_four, `Uniform.CardozoQuittingSPE2026.open_five_exclusion, `Uniform.MathEconLib991.SolanVieille2002.rawPayoff_abs_le_four, `Uniform.MathEconLib991.SolanVieille2002.rawPayoff_attains_four, `Uniform.MathEconLib991.SolanVieille2002.rescaledPayoff_abs_le_one, `Uniform.MathEconLib991.SolanVieille2002.solanVieille2002RegretMax, `Uniform.MathEconLib991.SolanVieille2002.solanVieille2002RegretMaxRescaled, `Uniform.MathEconLib991.SolanVieille2002.solanVieille2002RescaledRegretScale, `Uniform.MathEconLib991.SolanVieille2002.solanVieille2002Scaled_stream_scale, `Uniform.MathEconLib991.SolanVieille2002.onePlayerMDP_two_step_survival_product]
  let defs : List Name := [`Uniform.MathEconLib991.Game.Delivers, `Uniform.MathEconLib991.Game.IsUniformEquilibriumPayoff, `Uniform.CardozoAbsorbing2026.IsAbsorbingState, `Uniform.CardozoAbsorbing2026.IsAbsorbingGame, `Uniform.CardozoQuittingSPE2026.IsPeriodicProfile, `Uniform.CardozoQuittingSPE2026.SubgameDelivers, `Uniform.CardozoQuittingSPE2026.IsUndiscountedSubgamePerfectEpsEq, `Uniform.CardozoQuittingSPE2026.HasPureInitialEquilibrium, `Uniform.CardozoQuittingSPE2026.CardozoQuittingSPEAtMostFourStmt, `Uniform.CardozoQuittingSPE2026.CardozoQuittingSPEFivePlayerCounterexampleStmt, `Uniform.CardozoQuittingSPE2026.CardozoQuittingSPESoloQuitPreferenceStmt, `Uniform.CardozoQuittingSPE2026.ContingentFiveStmt, `Uniform.CardozoQuittingSPE2026.SoloResidual, `Uniform.CardozoQuittingSPE2026.MixedResidual, `Uniform.CardozoQuittingSPE2026.fiveGame, `Uniform.MathEconLib991.SolanVieille2002.solanVieilleQuittingGame, `Uniform.MathEconLib991.SolanVieille2002.rawPayoffNat, `Uniform.MathEconLib991.SolanVieille2002.phase0, `Uniform.MathEconLib991.SolanVieille2002.phase1]
  for name in thms do
    match env.find? name with
    | none =>
      let j := Json.mkObj [("kind", "theorem"), ("name", name.toString), ("missing", true)]
      IO.println s!"LOCK_ENTRY_JSON:{j.compress}"
    | some info =>
      let tyCanon ← renderCanonical info.type
      let tyRead ← renderReadable info.type
      let lparams := info.levelParams.map (fun p => Json.str p.toString)
      let j := Json.mkObj [
        ("kind", "theorem"),
        ("name", name.toString),
        ("level_params", Json.arr lparams.toArray),
        ("canonical_type", tyCanon),
        ("readable_type", tyRead)
      ]
      IO.println s!"LOCK_ENTRY_JSON:{j.compress}"
  for name in defs do
    match env.find? name with
    | none =>
      let j := Json.mkObj [("kind", "definition"), ("name", name.toString), ("missing", true)]
      IO.println s!"LOCK_ENTRY_JSON:{j.compress}"
    | some info =>
      let tyCanon ← renderCanonical info.type
      let valCanon ← match info.value? with
        | some v => renderCanonical v
        | none => pure "<inductive_or_opaque>"
      let lparams := info.levelParams.map (fun p => Json.str p.toString)
      let j := Json.mkObj [
        ("kind", "definition"),
        ("name", name.toString),
        ("level_params", Json.arr lparams.toArray),
        ("canonical_type", tyCanon),
        ("canonical_value", valCanon)
      ]
      IO.println s!"LOCK_ENTRY_JSON:{j.compress}"
