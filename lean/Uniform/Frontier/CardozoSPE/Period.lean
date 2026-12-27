/-
Copyright (c) 2026 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UNIFORM Contributors
-/
module

public import Uniform.Frontier.CardozoSPE.Returns

/-! # From unrestricted subgame delivery to finite periodic inequalities -/

@[expose] public noncomputable section

open Uniform.MathEconLib991 Uniform.Cardozo Uniform.CardozoAbsorbing2026

namespace Uniform.Frontier.CardozoQuittingSPE2026

variable {I : Type} [Fintype I] [DecidableEq I] {Q : QuittingGame I}

/-- Finite system. Only indices 0 through p are used. The upper label at
the last cut may exceed that at the first, since wrapping then only helps. -/
structure PeriodTest (Q : QuittingGame I) (δ : ℝ) (p : ℕ) (x : ℕ → QuitRow I)
    (v u : ℕ → I → ℝ) : Prop where
  pos : 0 < p
  closeV : v p = v 0
  closeU : ∀ i, u 0 i ≤ u p i
  bound : ∀ t < p, ∀ i, |v t i| ≤ Q.toStochasticGame.payoffBound
  slack : ∀ t < p, ∀ i, v t i ≤ u t i ∧ u t i ≤ v t i + δ
  step : ∀ t < p, ∀ i, v t i = advance Q (x t) i (v (t + 1) i)
  cap : ∀ t < p, ∀ i b, advance Q (soloRow (x t) i b) i (u (t + 1) i) ≤ u t i
  exit : ∀ i, ∃ t < p, 0 < rivalRate Q (x t) i

lemma PeriodTest.cycle {δ : ℝ} {p : ℕ} {x : ℕ → QuitRow I} {v u : ℕ → I → ℝ}
    (h : PeriodTest Q δ p x v u) :
    Cycle Q (4 * δ) p (fun t => x (t % p)) (fun t => v (t % p)) := by
  have hp := h.pos
  have hv (t : ℕ) : v ((t + 1) % p) = v (t % p + 1) := by
    rw [← Nat.mod_add_mod]
    have := Nat.mod_lt t hp
    by_cases hs : t % p + 1 < p
    · rw [Nat.mod_eq_of_lt hs]
    · rw [show t % p + 1 = p by omega, Nat.mod_self, h.closeV]
  refine ⟨hp, fun _ => by simp, fun t => h.bound _ (Nat.mod_lt t hp),
    fun t i => ?_, fun i => ?_, fun i => ?_⟩
  · rw [hv]; exact (h.step _ (Nat.mod_lt t hp) i).le
  · refine ⟨fun t => u (t % p) i, fun t => ?_, fun t b => ?_⟩
    · rw [show 4 * δ / 4 = δ by ring]
      exact h.slack _ (Nat.mod_lt t hp) i
    · have hu : u ((t + 1) % p) i ≤ u (t % p + 1) i := by
        rw [← Nat.mod_add_mod]
        have := Nat.mod_lt t hp
        by_cases hs : t % p + 1 < p
        · rw [Nat.mod_eq_of_lt hs]
        · rw [show t % p + 1 = p by omega, Nat.mod_self]
          exact h.closeU i
      refine le_trans ?_ (h.cap _ (Nat.mod_lt t hp) i b)
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr (hazard_le_one ..)))
  · obtain ⟨t, ht, hm⟩ := h.exit i
    refine ⟨t, ht, ?_⟩
    rw [Nat.mod_eq_of_lt ht]
    intro b
    change Bool at b
    cases b
    · exact hm
    · erw [hazard_forced]; exact zero_lt_one

/-- Spread a return mismatch over the first unit of cumulative opposing
hazard. No division by an individual date's hazard is needed. -/
lemma return_charge {η m s : ℝ} (he : 0 ≤ η) (hm : 0 ≤ m) (hs : 0 ≤ s) :
    (1 - m) * (η * (2 + min 1 (s + m))) ≤ η * (2 + min 1 s) := by
  have hh : 0 ≤ min 1 (s + m) := by positivity
  have h : min 1 (s + m) ≤ min 1 s + m := by
    rcases le_total 1 s with hl | hl
    · rw [min_eq_left hl]
      exact (min_le_left ..).trans (by linarith)
    · rw [min_eq_right hl]
      exact min_le_right ..
  linarith only [mul_le_mul_of_nonneg_left h he, mul_nonneg hm he,
    mul_nonneg (mul_nonneg hm he) hh]

theorem period_of_uniform_tail {x : ℕ → QuitRow (Fin 5)} {ε : ℝ} {N : ℕ}
    (H : UniformTail fiveGame ε N x) (he : ε < 1 / 201) (hpε : 0 < ε) :
    ∃ p y v u, PeriodTest fiveGame (6 * ε) p y v u := by
  obtain ⟨a, b, hab, h⟩ := simultaneous_return H he hpε
  let p := b - a
  have hp : 0 < p := by omega
  have hab' : a + p = b := by omega
  let G := fiveGame.toStochasticGame
  let y (t : ℕ) := x (a + t)
  let m (i : Fin 5) (k) := rivalRate fiveGame (x k) i
  let r (i) (n) := ∑ k ∈ Finset.range n, m i k
  let s (i) (t : ℕ) := r i (a + t) - r i a
  have hzero (i) : s i 0 = 0 := by simp [s]
  have hlast (i) : 1 ≤ s i p := by
    unfold s
    rw [hab']
    exact le_sub_iff_add_le'.mpr (h i).1
  have hsucc (i t) : s i (t + 1) = s i t + rivalRate fiveGame (y t) i := by
    unfold s r
    rw [← Nat.add_assoc, Finset.sum_range_succ]
    unfold y m
    ring
  have hnon (i t) : 0 ≤ s i t := by
    induction t with
    | zero => exact (hzero i).ge
    | succ t ih => rw [hsucc]; exact add_nonneg ih (hazard_nonneg ..)
  obtain ⟨v, hv, hb, step⟩ := cyclic_values fiveGame y hp
  have hs (t) (ht : t < p) (i) : v t i = advance fiveGame (y t) i (v (t + 1) i) := by
    rw [step t i, Nat.mod_eq_of_lt ht]
  have hclose : v p = v 0 := by rw [hv p, Nat.mod_self]
  have err (i : Fin 5) : ∀ t ≤ p, |v t i - terminal fiveGame x i (a + t)| ≤ 2 * ε := by
    let q (n) := ∑ k ∈ Finset.range n, hazard G none (y k)
    have hq (n) : q (n + 1) = q n + hazard G none (y n) := Finset.sum_range_succ ..
    have hle (n) : s i n ≤ q n := by
      induction n with
      | zero => simp [hzero, q]
      | succ n ih => rw [hsucc, hq]; exact add_le_add ih (rival_le_hazard ..)
    refine return_error (fun t => |v t i - terminal fiveGame x i (a + t)|) q
      (fun _ => abs_nonneg _) (fun t => by
        rw [hq]
        exact le_add_of_nonneg_right (hazard_nonneg ..)) ?_
        (by simpa [q] using (hlast i).trans (hle p)) ?_
    · intro t ht
      rw [hs _ ht, terminal_step, advance_difference, ← Nat.add_assoc, hq, add_sub_cancel_left]
    · rw [hclose, hab', Nat.add_zero]
      exact (abs_sub_le _ (terminal fiveGame x i a) _).trans (add_le_add le_rfl (h i).2.1)
  let c (t i) := ε * (2 + min 1 (s i t))
  let u (t i) := best fiveGame x (a + t) i + c t i
  refine ⟨p, y, v, u, hp, hclose, fun i => ?_, fun t _ => hb t,
    fun t ht i => ?_, hs, fun t _ i d => ?_, fun i => ?_⟩
  · unfold u c
    rw [Nat.add_zero, hab', hzero, min_eq_left (hlast i), min_eq_right (by norm_num : (0:ℝ) ≤ 1)]
    linarith [(abs_le.mp (h i).2.2).2]
  · have hmin : 0 ≤ min 1 (s i t) := le_min zero_le_one (hnon i t)
    have hr := best_bounds H.date (a + t) i
    have hE := abs_le.mp (err i t ht.le)
    unfold u c
    constructor <;> linarith [mul_nonneg hpε.le hmin,
      mul_le_of_le_one_right hpε.le (min_le_left 1 (s i t))]
  · have hcharge : (1 - rivalRate fiveGame (y t) i) * c (t + 1) i ≤ c t i := by
      unfold c
      rw [hsucc]
      exact return_charge hpε.le (hazard_nonneg ..) (hnon i t)
    have hle : rivalRate fiveGame (y t) i ≤ hazard G none (soloRow (y t) i d) := by
      change Bool at d
      cases d
      · exact le_rfl
      · unfold G; erw [hazard_forced]; exact hazard_le_one ..
    have hc : 0 ≤ c (t + 1) i := mul_nonneg hpε.le
      (add_nonneg (by norm_num) (le_min zero_le_one (hnon ..)))
    have hbest := best_step fiveGame x (a + t) i d
    unfold u
    rw [← Nat.add_assoc]
    unfold advance at hbest ⊢
    unfold G at hle
    unfold y at *
    linarith only [hbest, hcharge, mul_le_mul_of_nonneg_right hle hc]
  · by_contra! hn
    have hz (n) (hn' : n ≤ p) : s i n ≤ 0 := by
      induction n with
      | zero => rw [hzero]
      | succ n ih => rw [hsucc]; exact add_nonpos (ih (by omega)) (hn n hn')
    linarith [hz p le_rfl, hlast i]

/-- The remaining Appendix C obstruction can be posed entirely on finite
periods. Neither direction assumes that an equilibrium starts out periodic. -/
def FiveFinite : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ¬ ∃ p x v u, PeriodTest fiveGame δ p x v u

theorem five_exclusion_iff :
    (∃ ε : ℝ, 0 < ε ∧ ¬ ∃ σ,
      IsUndiscountedSubgamePerfectEpsEq fiveGame.toStochasticGame ε σ) ↔ FiveFinite := by
  constructor
  · rintro ⟨ε, he, h⟩
    refine ⟨ε / 4, by positivity, ?_⟩
    rintro ⟨p, x, v, u, ht⟩
    have hc := ht.cycle
    rw [show 4 * (ε / 4) = ε by ring] at hc
    exact h ⟨_, (hc.spe he).2⟩
  · rintro ⟨δ, hd, h⟩
    let ε := min (1 / 402) (δ / 6)
    have he : 0 < ε := by unfold ε; positivity
    have hε : ε < 1 / 201 := (min_le_left ..).trans_lt (by norm_num)
    refine ⟨ε, he, ?_⟩
    rintro ⟨σ, hs⟩
    obtain ⟨N, H⟩ := uniformTail_of_spe hs
    obtain ⟨p, x, v, u, ht⟩ := period_of_uniform_tail H hε he
    apply h
    refine ⟨p, x, v, u, ht.pos, ht.closeV, ht.closeU, ht.bound, ?_, ht.step, ht.cap, ht.exit⟩
    intro t htp i
    obtain ⟨hl, hu⟩ := ht.slack t htp i
    exact ⟨hl, hu.trans (add_le_add le_rfl (by linarith [show ε ≤ δ / 6 from min_le_right ..]))⟩

end Uniform.Frontier.CardozoQuittingSPE2026
