/-
Copyright (c) 2026 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UNIFORM Contributors
-/
module

public import Uniform.Frontier.CardozoSPE.Cycle
public import Uniform.Frontier.CardozoSPE.Collision
public import Uniform.Frontier.CardozoSPE.Reductions

/-! # Harmed rivals and the cost of waiting -/

@[expose] public noncomputable section

open Uniform.MathEconLib991 Uniform.Cardozo Uniform.CardozoAbsorbing2026

namespace Uniform.Frontier.CardozoQuittingSPE2026

variable {I : Type} [Fintype I] [DecidableEq I] {Q : QuittingGame I}

/-- Cardozo §3, (2) and (3), in original payoff units. -/
structure Comparison (Q : QuittingGame I) (θ α : ℝ) (p : ℕ) (x : ℕ → QuitRow I)
    (v : ℕ → I → ℝ) : Prop where
  pos : 0 < p
  rows : ∀ t, x t = x (t % p)
  values : ∀ t, v t = v (t % p)
  exits : ∃ k < p, 0 < hazard Q.toStochasticGame none (x k)
  bound : ∀ t i, |v t i| ≤ Q.toStochasticGame.payoffBound
  step : ∀ t i, v t i = advance Q (x t) i (v (t + 1) i)
  quit : ∀ t i, 0 < quitRate (x t) i →
    advance Q (soloRow (x t) i false) i (v (t + 1) i) ≤
    advance Q (soloRow (x t) i true) i (v (t + 1) i) - θ * quitRate (x t) i + α
  wait : ∀ t i, quitRate (x t) i < 1 →
    advance Q (soloRow (x t) i true) i (v (t + 1) i) - θ * quitRate (x t) i ≤
    advance Q (soloRow (x t) i false) i (v (t + 1) i) + α

variable {θ α L : ℝ} {p : ℕ} {x : ℕ → QuitRow I} {v : ℕ → I → ℝ}

lemma Comparison.gains (H : Comparison Q θ α p x v) (ht : 0 < θ) (ha : 0 < α)
    (t : ℕ) (i : I) :
    advance Q (soloRow (x t) i false) i (v (t + 1) i) ≤ v t i + α * quitRate (x t) i ∧
    advance Q (soloRow (x t) i true) i (v (t + 1) i) ≤ v t i + θ + α := by
  have hp := rate_mem (x t) i
  have he := H.step t i
  rw [split_advance Q _ i] at he
  constructor
  · rcases hp.1.eq_or_lt with hz | hz
    · rw [← hz] at he ⊢
      linarith
    have h := (H.quit t i hz).trans
      (by exact add_le_add (sub_le_self _ (mul_nonneg ht.le hp.1)) le_rfl)
    linarith only [he, mul_le_mul_of_nonneg_left h hp.1]
  · rcases hp.2.eq_or_lt with hz | hz
    · rw [hz] at he
      linarith
    have h := H.wait t i hz
    have hb := mul_le_of_le_one_right ht.le hp.2
    have hw : advance Q (soloRow (x t) i true) i (v (t + 1) i) ≤
        advance Q (soloRow (x t) i false) i (v (t + 1) i) + (θ + α) := by linarith
    linarith only [he, mul_le_mul_of_nonneg_left hw (sub_nonneg.mpr hp.2),
      mul_nonneg hp.1 (add_pos ht ha).le]

/-- Two coordinates suffice in the distance to the singleton column. -/
def gap (Q : QuittingGame I) (v : ℕ → I → ℝ) (j i : I) (t : ℕ) : ℝ :=
  max |v t j - soloValue Q j j| |v t i - soloValue Q j i|

lemma Comparison.drift (H : Comparison Q θ α p x v) (ht : 0 < θ) (htL : θ ≤ L)
    (hL : 2 * Q.toStochasticGame.payoffBound ≤ L) (ha : 0 < α) (hal : α * L ≤ θ ^ 2)
    (j i : I) (hurt : 8 * θ ≤ soloValue Q i i - soloValue Q j i) (t : ℕ) :
    θ ^ 2 / L * quitRate (x t) j ≤
      (1 - rivalRate Q (x t) j) * gap Q v j i (t + 1) - gap Q v j i t +
      3 * L * rivalRate Q (x t) j := by
  let h := quitRate (x t) j
  let m := rivalRate Q (x t) j
  let D := (1 - m) * gap Q v j i (t + 1)
  have hpos := ht.trans_le htL
  have hm : 0 ≤ m := hazard_nonneg ..
  have hO : 0 ≤ 1 - m := sub_nonneg.mpr (hazard_le_one ..)
  have hp : 0 ≤ h ∧ h ≤ 1 := rate_mem (x t) j
  have hD : 0 ≤ D := mul_nonneg hO ((abs_nonneg _).trans (le_max_left ..))
  have hg : gap Q v j i t ≤ (1 - h) * D + L * m := by
    apply max_le
    · rw [H.step t j]
      exact prescribed_gap Q _ j j _ (le_max_left ..) hL
    · rw [H.step t i]
      exact prescribed_gap Q _ j i _ (le_max_right ..) hL
  have hown : θ * h ≤ α + (D + 2 * L * m) := by
    rcases hp.1.eq_or_lt with hz | hz
    · rw [← hz, mul_zero]; positivity
    have hw := (abs_le.mp (waiting_gap Q (x t) j j (v (t + 1) j))).1
    have hq := (abs_le.mp (forced_gap Q (x t) j j (v (t + 1) j))).2
    have hd : |v (t + 1) j - soloValue Q j j| ≤ gap Q v j i (t + 1) := le_max_left ..
    unfold D h m at *
    linarith only [H.quit t j hz, hw, hq, mul_le_mul_of_nonneg_left hd hO,
      mul_le_mul_of_nonneg_right hL hm]
  have hrate : rivalRate Q (x t) i ≤ h + m := by
    refine (rival_le_hazard Q (x t) i).trans ?_
    rw [hazard_split Q _ j]
    change (1 - h) * m + h ≤ h + m
    nlinarith [hp.1]
  have hother : 8 * θ ≤ L * h + θ + α + (D + 2 * L * m) := by
    have hq := (abs_le.mp ((forced_gap Q (x t) i i (v (t + 1) i)).trans
      (mul_le_mul hL hrate (hazard_nonneg ..) hpos.le))).1
    have hv : v t i - soloValue Q j i ≤ gap Q v j i t :=
      (le_abs_self _).trans (le_max_right ..)
    linarith only [hurt, hq, hv, (H.gains ht ha t i).2, hg, mul_nonneg hp.1 hD]
  have haθ : α ≤ θ := by nlinarith
  have low : θ ^ 2 / L ≤ D + 2 * L * m := by
    rw [div_le_iff₀ hpos]
    have hn : 0 ≤ D + 2 * L * m := by positivity
    linarith only [mul_le_mul_of_nonneg_left hother ht.le,
      mul_le_mul_of_nonneg_left hown hpos.le, mul_le_mul_of_nonneg_right htL hn,
      hal, mul_le_mul_of_nonneg_left haθ ht.le, sq_nonneg θ]
  change θ ^ 2 / L * h ≤ D - gap Q v j i t + 3 * L * m
  linarith only [hg, mul_le_mul_of_nonneg_right low hp.1,
    mul_le_of_le_one_right (mul_nonneg hpos.le hm) hp.2]

/-- If opponents never quit, the distance is nondecreasing and strictly
increases somewhere. This contradicts periodicity even off the equilibrium path. -/
lemma Comparison.rival_exit (H : Comparison Q θ α p x v) (j i : I) {δ : ℝ}
    (hd : 0 < δ) (hD : ∀ t, δ * quitRate (x t) j ≤
      (1 - rivalRate Q (x t) j) * gap Q v j i (t + 1) - gap Q v j i t +
      3 * L * rivalRate Q (x t) j) :
    ∃ k < p, ∀ b, 0 < hazard Q.toStochasticGame none (soloRow (x k) j b) := by
  by_cases he : ∃ k < p, 0 < rivalRate Q (x k) j
  · obtain ⟨k, hk, hm⟩ := he
    refine ⟨k, hk, fun b => ?_⟩
    change Bool at b
    cases b
    · exact hm
    · erw [hazard_forced]; exact zero_lt_one
  push Not at he
  have hz (t : ℕ) : rivalRate Q (x t) j = 0 := by
    rw [H.rows t]
    exact le_antisymm (he _ (Nat.mod_lt _ H.pos)) (hazard_nonneg ..)
  simp only [hz, sub_zero, one_mul, mul_zero, add_zero] at hD
  have hm : Monotone (gap Q v j i) := monotone_nat_of_le_succ fun t =>
    sub_nonneg.mp ((mul_nonneg hd.le (rate_mem _ _).1).trans (hD t))
  obtain ⟨k, hk, hx⟩ := H.exits
  rw [hazard_split Q _ j, hz, mul_zero, zero_add] at hx
  have heq : gap Q v j i p = gap Q v j i 0 := by
    unfold gap
    rw [H.values p, Nat.mod_self]
  exfalso
  linarith [hm (Nat.zero_le k), hm (show k + 1 ≤ p from hk), hD k, mul_pos hd hx]

/-- The telescoping allowance is a Bellman upper bound for every deviation.
There is no limit exchange over strategies or initial histories. -/
theorem Comparison.cycle (H : Comparison Q θ α p x v) (ht : 0 < θ) (htL : θ ≤ L)
    (hL : 2 * Q.toStochasticGame.payoffBound ≤ L) (ha : 0 < α) (hal : α * L ≤ θ ^ 2)
    (hsmall : α ≤ θ / (3 * L) * (θ ^ 2 / L)) {ε : ℝ} (he : 3 * θ ≤ ε / 4)
    (hurt : ∀ j, ∃ i, 8 * θ ≤ soloValue Q i i - soloValue Q j i) :
    Cycle Q ε p x v := by
  have hpos := ht.trans_le htL
  refine ⟨H.pos, H.rows, H.bound, fun t i => (H.step t i).le, fun j => ?_, fun j => ?_⟩
  · obtain ⟨i, hi⟩ := hurt j
    let c := θ / (3 * L)
    let f := fun t => c * (3 * L - gap Q v j i t)
    have hc : 0 < c := by unfold c; positivity
    have hc' : c * (3 * L) = θ := div_mul_cancel₀ _ (by positivity)
    have hf (t) : 0 ≤ f t ∧ f t ≤ θ := by
      have hb (k) : |v t k - soloValue Q j k| ≤ L :=
        (abs_sub _ _).trans (by linarith [H.bound t k, solo_bound Q j k])
      have hu : gap Q v j i t ≤ L := max_le (hb j) (hb i)
      have hl : 0 ≤ gap Q v j i t := (abs_nonneg _).trans (le_max_left ..)
      unfold f
      exact ⟨mul_nonneg hc.le (by linarith), (mul_le_mul_of_nonneg_left
        (sub_le_self _ hl) hc.le).trans hc'.le⟩
    have hat : α ≤ θ := by nlinarith
    refine ⟨fun t => v t j + 2 * θ + f t, fun t => by
      dsimp only; constructor <;> linarith [hf t], fun t b => ?_⟩
    have hd := H.drift ht htL hL ha hal j i hi t
    have hg := H.gains ht ha t j
    change Bool at b
    cases b
    · have hm : 0 ≤ rivalRate Q (x t) j := hazard_nonneg ..
      have cost : α * quitRate (x t) j + (1 - rivalRate Q (x t) j) * f (t + 1) ≤ f t := by
        unfold f
        change α ≤ c * _ at hsmall
        linarith only [mul_le_mul_of_nonneg_right hsmall (rate_mem (x t) j).1,
          mul_le_mul_of_nonneg_left hd hc.le]
      unfold advance at hg ⊢
      unfold rivalRate at cost hm
      linarith only [hg.1, cost, mul_nonneg ht.le hm]
    · unfold advance at hg ⊢
      rw [hazard_forced] at hg ⊢
      linarith only [hg.2, (hf t).1, hat]
  · obtain ⟨i, hi⟩ := hurt j
    exact H.rival_exit j i (by positivity : 0 < θ ^ 2 / L) (H.drift ht htL hL ha hal j i hi)

/-- The finite-dimensional repetition problem of §3, Lemma 2. -/
def HasComparisons (Q : QuittingGame I) : Prop :=
  ∀ θ : ℝ, 0 < θ → θ ≤ 1 → ∀ α : ℝ, 0 < α → α ≤ 1 →
    ∃ p x v, Comparison Q θ α p x v

theorem periodic_of_comparisons (H : HasComparisons Q)
    (hh : ∀ j, ∃ i, Q.payoff (singleQuitAct j) i < Q.payoff (singleQuitAct i) i) :
    PeriodicExistence Q := by
  intro ε he
  let L := 2 * Q.toStochasticGame.payoffBound + 1
  have hl : 1 ≤ L := by unfold L; linarith [Q.toStochasticGame.payoffBound_nonneg]
  have hl' : 0 < L := by linarith
  have hu : ∀ᶠ θ : ℝ in nhdsWithin 0 (Set.Ioi 0), ∀ j,
      ∃ i, 8 * θ ≤ soloValue Q i i - soloValue Q j i := by
    refine Filter.eventually_all.mpr fun j => ?_
    obtain ⟨i, hi⟩ := hh j
    have hp : 0 < (soloValue Q i i - soloValue Q j i) / 8 := by
      refine div_pos (sub_pos.mpr ?_) (by norm_num)
      unfold soloValue
      exact_mod_cast hi
    filter_upwards [Ioo_mem_nhdsGT hp] with θ hθ
    exact ⟨i, by linarith [hθ.2]⟩
  obtain ⟨θ, ht, ht', hθ⟩ := (hu.and (Filter.eventually_mem_set.mpr
    (Ioo_mem_nhdsGT (show 0 < min 1 (ε / 12) by positivity)))).exists
  obtain ⟨ht1, hte⟩ := lt_min_iff.mp hθ
  let α := min 1 (min (θ ^ 2 / L) (θ / (3 * L) * (θ ^ 2 / L)))
  have ha : 0 < α := by unfold α; positivity
  have hs := min_le_right 1 (min (θ ^ 2 / L) (θ / (3 * L) * (θ ^ 2 / L)))
  obtain ⟨p, x, v, h⟩ := H θ ht' ht1.le α ha (min_le_left ..)
  exact ⟨p, _, (h.cycle ht' (ht1.le.trans hl) (by unfold L; linarith) ha
    ((le_div_iff₀ hl').mp (hs.trans (min_le_left ..))) (hs.trans (min_le_right ..))
    (by linarith : 3 * θ ≤ ε / 4) ht).spe he⟩

end Uniform.Frontier.CardozoQuittingSPE2026

