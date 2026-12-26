/-
Copyright (c) 2026 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UNIFORM Contributors
-/
module

public import Uniform.Frontier.CardozoSPE.Floors

/-! # Backward solo blocks and subdivision -/

@[expose] public noncomputable section

open Uniform.MathEconLib991 Uniform.Cardozo Uniform.CardozoAbsorbing2026

namespace Uniform.Frontier.CardozoQuittingSPE2026

variable {I : Type} [Fintype I] [DecidableEq I] {Q : QuittingGame I}

/-- A finite block with boundary values u and v, protecting the players in S
against indefinite waiting. The upper bound is on the gain from stopping,
not an error charged at every date. -/
def Block (Q : QuittingGame I) (ε : ℝ) (S : Set I) (u v : I → ℝ) : Prop :=
  ∃ (n : ℕ) (x : ℕ → QuitRow I) (w : ℕ → I → ℝ), 0 < n ∧ w 0 = u ∧ w n = v ∧
    (∀ t < n, ∀ i, |w t i| ≤ Q.toStochasticGame.payoffBound ∧
      w t i = advance Q (x t) i (w (t + 1) i) ∧
      ∀ b, advance Q (soloRow (x t) i b) i (w (t + 1) i + ε / 4) ≤ w t i + ε / 4) ∧
    ∀ i ∈ S, ∃ k < n, ∀ b, 0 < hazard Q.toStochasticGame none (soloRow (x k) i b)

variable {ε : ℝ} {S T : Set I} {u v w : I → ℝ}

theorem Block.append (h : Block Q ε S u v) (g : Block Q ε T v w) :
    Block Q ε (S ∪ T) u w := by
  obtain ⟨n, x, f, hn, h0, h1, ha, he⟩ := h
  obtain ⟨m, y, r, hm, g0, g1, ga, ge⟩ := g
  let z t := if t < n then x t else y (t - n)
  let a t := if t < n then f t else r (t - n)
  have left (t) (ht : t ≤ n) : a t = f t := by
    rcases ht.eq_or_lt with rfl | ht
    · simp [a, h1, g0]
    · exact ite_eq_left ht
  refine ⟨n + m, z, a, by omega, (left 0 (by omega)).trans h0, by simp [a, g1], ?_, ?_⟩
  · intro t ht i
    by_cases htn : t < n
    · rw [left t htn.le, left _ htn, show z t = x t from ite_eq_left htn]
      exact ha t htn i
    · simp only [z, a, ite_eq_right htn, ite_eq_right (show ¬t + 1 < n by omega),
        show t + 1 - n = t - n + 1 by omega]
      exact ga (t - n) (by omega) i
  · intro i hi
    rcases hi with hi | hi
    · obtain ⟨k, hk, hb⟩ := he i hi
      exact ⟨k, by omega, by rw [show z k = x k from ite_eq_left hk]; exact hb⟩
    · obtain ⟨k, hk, hb⟩ := ge i hi
      exact ⟨n + k, by omega, by simp [z, hb]⟩

theorem Block.repeat_spe (h : Block Q ε S u u) (hall : ∀ i, i ∈ S) (he : 0 < ε) :
    ∃ p σ, IsPeriodicProfile p σ ∧ IsUndiscountedSubgamePerfectEpsEq Q.toStochasticGame ε σ := by
  obtain ⟨p, x, v, hp, h0, h1, ha, hx⟩ := h
  have step (t : ℕ) : v ((t + 1) % p) = v (t % p + 1) := by
    rw [← Nat.mod_add_mod]
    have := Nat.mod_lt t hp
    by_cases hs : t % p + 1 < p
    · rw [Nat.mod_eq_of_lt hs]
    · rw [show t % p + 1 = p by omega, Nat.mod_self, h0, h1]
  have hc : Cycle Q ε p (fun t => x (t % p)) (fun t => v (t % p)) := by
    refine ⟨hp, fun t => by simp, fun t i => (ha _ (Nat.mod_lt t hp) i).1,
      fun t i => ?_, fun i => ?_, fun i => ?_⟩
    · rw [step]
      exact (ha _ (Nat.mod_lt t hp) i).2.1.le
    · refine ⟨fun t => v (t % p) i + ε / 4, fun _ =>
        ⟨le_add_of_nonneg_right (by positivity), le_rfl⟩, fun t b => ?_⟩
      dsimp only
      rw [step]
      exact (ha _ (Nat.mod_lt t hp) i).2.2 b
    · obtain ⟨k, hk, hb⟩ := hx i (hall i)
      exact ⟨k, hk, by rw [Nat.mod_eq_of_lt hk]; exact hb⟩
  exact ⟨p, _, hc.spe he⟩

/-- Prepending u units of mass to a denominator z. -/
def prepend (Q : QuittingGame I) (j : I) (u z : ℝ) (v : I → ℝ) (i : I) : ℝ :=
  (z * v i + u * soloValue Q j i) / (z + u)

def Admissible (Q : QuittingGame I) (v : I → ℝ) : Prop :=
  ∀ i, soloValue Q i i ≤ v i ∧ |v i| ≤ Q.toStochasticGame.payoffBound

lemma small_block (j : I) {a z : ℝ} (ha : 0 < a) (hz : 0 < z)
    (hw : Admissible Q (prepend Q j a z v))
    (hj : v j = soloValue Q j j) (he : 0 < ε)
    (hs : 2 * Q.toStochasticGame.payoffBound * a ≤ ε / 4 * z) :
    Block Q ε {i | i ≠ j} (prepend Q j a z v) v := by
  let p := a / (z + a)
  have hp : 0 < p := by unfold p; positivity
  have hp1 : p ≤ 1 := (div_le_one (by positivity : 0 < z + a)).mpr (by linarith)
  let y := pureQuittingRow (fun _ : I => false)
  let x := rareSwitch y j true p ⟨hp.le, hp1⟩
  have hq : hazard Q.toStochasticGame none x = p := by
    erw [hazard, expect_rareSwitch, soloRow_pureQuittingRow, update_wait,
      productD_pureQuittingRow, productD_pureQuittingRow, FinDist.expect_pure,
      FinDist.expect_pure, exit_wait, exit_quit Q ⟨j, by simp [singleQuitAct]⟩]
    ring
  have hw' (i) (hi : i ≠ j) : soloRow x i false = x := by
    erw [soloRow_rareSwitch y hi.symm, soloRow_pureQuittingRow, update_wait]
    rfl
  have eq (i) : prepend Q j a z v i = advance Q x i (v i) := by
    erw [advance, hq, expectedExitReward, expect_rareSwitch, soloRow_pureQuittingRow,
      update_wait, productD_pureQuittingRow, productD_pureQuittingRow, FinDist.expect_pure,
      FinDist.expect_pure, exit_receipt, exit_receipt, exit_wait,
      exit_quit Q ⟨j, by simp [singleQuitAct]⟩, solo_receipt]
    unfold prepend soloValue p
    field_simp
    ring
  refine ⟨1, fun _ => x, fun t => if t = 0 then prepend Q j a z v else v,
    by decide, rfl, rfl, ?_, ?_⟩
  · intro t ht i
    have : t = 0 := by omega
    subst t
    refine ⟨(hw i).2, eq i, ?_⟩
    intro b
    change Bool at b
    cases b
    · by_cases hi : i = j
      · subst i
        have heq : soloRow x j false = y := by
          unfold x rareSwitch soloRow
          erw [Function.update_idem]
          change soloRow y j false = _
          erw [soloRow_pureQuittingRow, update_wait]
          rfl
        change advance Q (soloRow x j false) j (v j + ε / 4) ≤ prepend Q j a z v j + ε / 4
        erw [heq, advance, expectedExitReward, hazard, productD_pureQuittingRow,
          FinDist.expect_pure, FinDist.expect_pure, exit_receipt, exit_wait, hj]
        linarith [(hw j).1]
      · change advance Q (soloRow x i false) i (v i + ε / 4) ≤ prepend Q j a z v i + ε / 4
        rw [hw' i hi, eq, advance, advance, hq]
        nlinarith
    · have low := (abs_le.mp (forced_gap Q x i i (v i + ε / 4))).2
      have hm := rival_le_hazard Q x i
      rw [hq] at hm
      have hb := Q.toStochasticGame.payoffBound_nonneg
      have hsmall : 2 * Q.toStochasticGame.payoffBound * p ≤ ε / 4 := by
        unfold p
        rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < z + a)]
        nlinarith
      change advance Q (soloRow x i true) i (v i + ε / 4) ≤ prepend Q j a z v i + ε / 4
      linarith [mul_le_mul_of_nonneg_left hm hb, (hw i).1]
  · intro i hi
    refine ⟨0, by decide, fun b => ?_⟩
    change Bool at b
    cases b
    · erw [hw' i hi, hq]; exact hp
    · erw [hazard_forced]; exact zero_lt_one

lemma prepend_twice (Q : QuittingGame I) (j : I) {a b z : ℝ}
    (ha : 0 < a) (hz : 0 < z) (v : I → ℝ) :
    prepend Q j b (z + a) (prepend Q j a z v) = prepend Q j (a + b) z v := by
  funext i
  unfold prepend
  rw [mul_div_cancel₀ _ (add_pos hz ha).ne', add_assoc z a b]
  congr 1
  ring

lemma admissible_half (j : I) {a z : ℝ} (ha : 0 < a) (hz : 0 < z)
    (hv : Admissible Q v) (hw : Admissible Q (prepend Q j a z v)) :
    Admissible Q (prepend Q j (a / 2) z v) := by
  intro i
  obtain ⟨h1, h2⟩ := hv i
  obtain ⟨h3, h4⟩ := hw i
  rw [prepend, le_div_iff₀ (by positivity)] at h3
  have hb := abs_le.mp h4
  rw [prepend, le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)] at hb
  rw [prepend, le_div_iff₀ (by positivity), abs_le, le_div_iff₀ (by positivity),
    div_le_iff₀ (by positivity)]
  exact ⟨by linarith [mul_le_mul_of_nonneg_left h1 hz.le],
    by linarith [mul_le_mul_of_nonneg_left (abs_le.mp h2).1 hz.le],
    by linarith [mul_le_mul_of_nonneg_left (abs_le.mp h2).2 hz.le]⟩

/-- Repeated bisection preserves the exact boundary values. It reduces
collision losses without increasing the incentive to wait. -/
theorem solo_block (j : I) {a z : ℝ} (ha : 0 < a) (hz : 0 < z)
    (hv : Admissible Q v) (hw : Admissible Q (prepend Q j a z v))
    (hj : v j = soloValue Q j j) (he : 0 < ε) :
    Block Q ε {i | i ≠ j} (prepend Q j a z v) v := by
  let B := Q.toStochasticGame.payoffBound
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (2 * B * a / (ε / 4 * z)) (by norm_num : (1:ℝ) < 2)
  have hs := ((div_lt_iff₀ (by positivity)).mp hn).le
  clear hn
  induction n generalizing v a z with
  | zero =>
    rw [pow_zero, one_mul] at hs
    exact small_block j ha hz hw hj he hs
  | succ n ih =>
    have hp : 0 < a / 2 := by positivity
    have hmid := admissible_half j ha hz hv hw
    have hs' : 2 * B * (a / 2) ≤ 2 ^ n * (ε / 4 * z) := by
      rw [pow_succ] at hs
      linarith
    have hleft := ih hp hz hv hmid hj hs'
    have heq := prepend_twice (b := a / 2) Q j hp hz v
    rw [add_halves] at heq
    have hj' : prepend Q j (a / 2) z v j = soloValue Q j j := by
      rw [prepend, hj, div_eq_iff (by positivity)]; ring
    have hright := ih hp (add_pos hz hp) hmid (heq.symm ▸ hw) hj'
      (hs'.trans (by gcongr; linarith))
    rw [heq] at hright
    simpa only [Set.union_self] using hright.append hleft

/-- The three moves in backward order. This also covers extra players
provided their intermediate values are individually rational. -/
def Triple (Q : QuittingGame I) : Prop :=
  ∃ (j k l : I) (a b c z : ℝ) (v : I → ℝ), j ≠ k ∧ 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < z ∧
    Admissible Q v ∧ v j = soloValue Q j j ∧
    let w := prepend Q j a z v
    Admissible Q w ∧ w k = soloValue Q k k ∧
    let r := prepend Q k b (z + a) w
    Admissible Q r ∧ r l = soloValue Q l l ∧ prepend Q l c (z + a + b) r = v

theorem Triple.periodic (h : Triple Q) : PeriodicExistence Q := by
  intro ε he
  obtain ⟨j, k, l, a, b, c, z, v, hne, ha, hb, hc, hz, hv, hj, hw, hk, hr, hl, hloop⟩ := h
  have first := solo_block j ha hz hv hw hj he
  have second := solo_block k hb (add_pos hz ha) hw hr hk he
  have third := solo_block l hc (add_pos (add_pos hz ha) hb) hr (hloop.symm ▸ hv) hl he
  rw [hloop] at third
  refine (third.append (second.append first)).repeat_spe (fun i => ?_) he
  by_cases hij : i = j
  · subst i; exact .inr (.inl hne)
  · exact .inr (.inr hij)

end Uniform.Frontier.CardozoQuittingSPE2026

