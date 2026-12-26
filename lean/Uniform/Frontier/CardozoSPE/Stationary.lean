/-
Copyright (c) 2026 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UNIFORM Contributors
-/
module

public import Uniform.Frontier.CardozoSPE.Model

/-! # Stationary delivery at arbitrary histories -/

@[expose] public noncomputable section

open Uniform.MathEconLib991 Uniform.Cardozo Uniform.CardozoAbsorbing2026

namespace Uniform.Frontier.CardozoQuittingSPE2026

/-- A period-one profile ignores every prefix. The same is true of its opponents
when one player deviates, even if that player's strategy uses the entire history. -/
theorem subgameDelivers_of_period_one {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
    {A : S → I → Type} [∀ s i, Fintype (A s i)]
    {G : Game A} {σ : Profile A} (hp : IsPeriodicProfile 1 σ)
    {E : (ℕ → ℝ) → ℝ} {v : S → I → ℝ} {ε : ℝ} (hd : G.Delivers E v ε σ) :
    SubgameDelivers G E (fun _ => v) ε σ := by
  rw [subgameDelivers_iff_update]
  intro h s i
  have hs : shiftProfile h.length σ = σ := by
    funext j k u
    exact hp.2 j _ _ u (by omega)
  have hdev (ρ : Strategy A i) :
      subgameStream G h s (Function.update σ i ρ) i =
        G.stream s (Function.update σ i (fun k u => ρ (k ++ h) u)) i := by
    funext t
    have ht := stage_update_shiftProfile_eq G σ i ρ (h₀ := h) rfl t [] s
    rw [hs, List.nil_append] at ht
    exact ht
  have hbase := hdev (σ i)
  have he : (fun k u => σ i (k ++ h) u) = σ i := by
    funext k u
    exact hp.2 i _ _ u (by omega)
  rw [he, Function.update_eq_self] at hbase
  rw [hbase]
  obtain ⟨hb, hu⟩ := (G.delivers_iff E v ε σ).mp hd s i
  exact ⟨hb, fun ρ => by rw [hdev]; exact hu _⟩

variable {I : Type} [Fintype I] [DecidableEq I] {Q : QuittingGame I}

/-- The exact stationary initial condition in the original specification already
gives a period-one equilibrium at every tolerance. -/
theorem periodic_of_pure_initial (h : HasPureInitialEquilibrium Q) {ε : ℝ} (he : 0 ≤ ε) :
    ∃ σ, IsPeriodicProfile 1 σ ∧ IsUndiscountedSubgamePerfectEpsEq Q.toStochasticGame ε σ := by
  obtain ⟨a, v, ha, hd⟩ := h
  let σ : Profile (@quittingAction I) := fun i _ s =>
    match s with
    | none => (FinDist.pure (a i) : FinDist Bool)
    | some _ => (FinDist.pure () : FinDist Unit)
  have hp : IsPeriodicProfile 1 σ := ⟨by decide, fun _ _ _ _ _ => rfl⟩
  refine ⟨σ, hp, fun _ => v, 1, 1 / 2, by decide, by norm_num, by norm_num, ?_, ?_⟩
  · exact fun n hn => subgameDelivers_of_period_one hp
      (Game.Delivers.mono_eps Q.toStochasticGame he (ha n hn))
  · exact fun l hl hl' => subgameDelivers_of_period_one hp
      (Game.Delivers.mono_eps Q.toStochasticGame he (hd l hl (by linarith)))

/-- The stationary requirement rules out the proposed counterexample, for any
number of players. The threat in §5 of the paper changes actions after date one. -/
theorem not_five_player_stationary : ¬ CardozoQuittingSPEFivePlayerCounterexampleStmt := by
  rintro ⟨Q, ε, he, h, hn⟩
  obtain ⟨σ, _, hs⟩ := periodic_of_pure_initial h he.le
  exact hn ⟨σ, hs⟩

/-- A single stationary Cesàro certificate suffices for both evaluation families. -/
theorem periodic_of_live_average {ε : ℝ} (he : 0 < ε)
    {σ : Profile (@quittingAction I)} (hp : IsPeriodicProfile 1 σ)
    {w : I → ℝ} {N : ℕ} (hN : 1 ≤ N)
    (ha : ∀ n ≥ N, LiveDeliversAverage Q.toStochasticGame none w (ε / 2) σ n) :
    IsUndiscountedSubgamePerfectEpsEq Q.toStochasticGame ε σ := by
  have hd := fun n hn => delivers_average_of_live (quittingGame_isAbsorbingGame Q)
    (half_pos he).le (hN.trans hn) (ha n hn)
  obtain ⟨hl, hlt, hdisc⟩ := Q.toStochasticGame.delivers_average_to_discounted σ hN
    (half_pos he) hd
  refine ⟨fun _ => extendPayoff Q.toStochasticGame none w, N, _, hN, hl, hlt, ?_, ?_⟩
  · exact fun n hn => subgameDelivers_of_period_one hp
      (Game.Delivers.mono_eps Q.toStochasticGame (half_le_self he.le) (hd n hn))
  · rw [show 2 * (ε / 2) = ε by ring] at hdisc
    exact fun l hl₁ hl₂ => subgameDelivers_of_period_one hp (hdisc l hl₁ hl₂)

end Uniform.Frontier.CardozoQuittingSPE2026
