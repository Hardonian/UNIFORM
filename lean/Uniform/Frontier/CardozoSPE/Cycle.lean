/-
Copyright (c) 2026 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UNIFORM Contributors
-/
module

public import Uniform.Frontier.CardozoSPE.Delivery

/-! # Periodic play from phase-by-phase inequalities -/

@[expose] public noncomputable section

open Uniform.MathEconLib991 Uniform.Cardozo Uniform.CardozoAbsorbing2026

namespace Uniform.Frontier.CardozoQuittingSPE2026

variable {I : Type} [Fintype I] [DecidableEq I] {Q : QuittingGame I}

open Filter

/-- A bounded lower value and a slightly higher upper value for each deviator.
The positive hazard need only occur once per period, possibly at different dates. -/
structure Cycle (Q : QuittingGame I) (ε : ℝ) (p : ℕ) (x : ℕ → QuitRow I)
    (v : ℕ → I → ℝ) : Prop where
  pos : 0 < p
  repeatRow : ∀ t, x t = x (t % p)
  bounded : ∀ t i, |v t i| ≤ Q.toStochasticGame.payoffBound
  lower : ∀ t i, v t i ≤ advance Q (x t) i (v (t + 1) i)
  upper : ∀ i, ∃ u : ℕ → ℝ, (∀ t, v t i ≤ u t ∧ u t ≤ v t i + ε / 4) ∧
    ∀ t b, advance Q (soloRow (x t) i b) i (u (t + 1)) ≤ u t
  exit : ∀ i, ∃ k < p, ∀ b, 0 < hazard Q.toStochasticGame none (soloRow (x k) i b)

def cycleProfile (x : ℕ → QuitRow I) : Profile (@quittingAction I) :=
  fun i h s => stationaryProfile none (x h.length) i h s

omit [DecidableEq I] in
lemma cycle_live (x : ℕ → QuitRow I) (h : History (@quittingAction I)) :
    liveRow (cycleProfile x) h = x h.length := by
  funext i
  exact stationaryProfile_live none (x h.length) i h

variable {ε : ℝ} {p : ℕ} {x : ℕ → QuitRow I} {v : ℕ → I → ℝ}

theorem Cycle.averages (H : Cycle Q ε p x v) (he : 0 < ε) (i : I) :
    ∀ᶠ n : ℕ in atTop, ∀ h : History (@quittingAction I),
      |average (subgameStream Q.toStochasticGame h none (cycleProfile x) i) n -
        v h.length i| ≤ ε / 2 ∧ ∀ τ : Strategy (@quittingAction I) i,
        average (subgameStream Q.toStochasticGame h none
          (Function.update (cycleProfile x) i τ) i) n ≤
        average (subgameStream Q.toStochasticGame h none (cycleProfile x) i) n + ε / 2 := by
  let G := Q.toStochasticGame
  let σ := cycleProfile x
  obtain ⟨u, hu, hstep⟩ := H.upper i
  obtain ⟨k, hk, hex⟩ := H.exit i
  let r := min (hazard G none (soloRow (x k) i false)) (hazard G none (soloRow (x k) i true))
  have hr : 0 < r := lt_min (hex false) (hex true)
  obtain ⟨C, M, hC, hcost⟩ := periodic_budget hk hr
    (add_nonneg G.payoffBound_nonneg G.payoffBound_nonneg)
  have bounds (τ : Strategy (@quittingAction I) i) :=
    cumulative_bounds Q (Function.update σ i τ) i (fun t => v t i) u C
      (fun t => (hC t).1) (by
        intro h
        refine le_trans (add_le_add (add_le_add le_rfl (H.bounded h.length i)) le_rfl)
          (hcost h.length _
          (hazard_nonneg ..) ?_)
        intro ht
        apply (update_comparison Q σ i h τ (u := u h.length) (w := u (h.length + 1))
          (by rw [show liveRow σ h = _ from cycle_live x h]; exact hstep _) ?_).2
        rw [show liveRow σ h = _ from cycle_live x h, H.repeatRow h.length, ht]
        intro b
        change Bool at b
        cases b
        · exact min_le_left ..
        · exact min_le_right ..) (by
        intro h
        apply (update_comparison Q σ i h τ (r := 0) (by
          rw [show liveRow σ h = _ from cycle_live x h]
          exact hstep _) (fun _ => hazard_nonneg ..)).1) (fun t => (hu t).1)
  obtain ⟨N, hN, hlim⟩ := exists_nat_threshold_of_const_div M (show 0 < ε / 8 by positivity)
  filter_upwards [eventually_ge_atTop N] with n hn h
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hN.trans_le hn
  have small : C h.length ≤ ε / 8 * n :=
    (hC _).2.trans ((div_le_iff₀ hn').mp (hlim n hn))
  have up (τ : Strategy (@quittingAction I) i) :
      average (subgameStream G h none (Function.update σ i τ) i) n ≤ v h.length i + 3 * ε / 8 := by
    apply (div_le_iff₀ hn').mpr
    exact (bounds τ n h).2.trans (by
      linarith only [small, mul_le_mul_of_nonneg_left (hu h.length).2 hn'.le])
  have base := bounds (σ i) n h
  have baseUp := up (σ i)
  rw [Function.update_eq_self] at base baseUp
  have lo : v h.length i - ε / 8 ≤ average (subgameStream G h none σ i) n := by
    apply (le_div_iff₀ hn').mpr
    refine le_trans (by linarith only [small]) (base.1 ?_)
    intro a
    rw [show liveRow σ a = _ from cycle_live x a]
    exact H.lower _ i
  exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, fun τ => (up τ).trans (by linarith)⟩

theorem Cycle.spe (H : Cycle Q ε p x v) (he : 0 < ε) :
    IsPeriodicProfile p (cycleProfile x) ∧
      IsUndiscountedSubgamePerfectEpsEq Q.toStochasticGame ε (cycleProfile x) := by
  refine ⟨⟨H.pos, ?_⟩, ?_⟩
  · intro i h k s heq
    unfold cycleProfile
    rw [H.repeatRow h.length, heq, ← H.repeatRow k.length]
    rfl
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((eventually_all.mpr (H.averages he)).and (eventually_ge_atTop 1))
  let G := Q.toStochasticGame
  apply spe_of_averages (v := fun h => extendPayoff G none (v h.length)) he (hN N le_rfl).2
  intro n hn
  rw [subgameDelivers_iff_update]
  intro h s i
  by_cases hs : s = none
  · subst s
    simpa only [extendPayoff, ↓reduceIte] using (hN n hn).1 i h
  · have ha (ρ : Profile (@quittingAction I)) :
        average (subgameStream G h s ρ i) n = absorbingPayoff G s i := by
      change cumStage G ρ i n h s / (n : ℝ) = _
      rw [cumStage_eq_absorbingPayoff_of_ne (quittingGame_isAbsorbingGame Q) _ _ _ _ hs]
      exact mul_div_cancel_left₀ _ (by exact_mod_cast Nat.ne_of_gt (hN n hn).2)
    change |average (subgameStream G h s _ i) n - _| ≤ _ ∧ _
    simp only [ha, extendPayoff, hs, ↓reduceIte, sub_self, abs_zero]
    refine ⟨by positivity, fun τ => ?_⟩
    erw [ha, ha]
    linarith

end Uniform.Frontier.CardozoQuittingSPE2026

