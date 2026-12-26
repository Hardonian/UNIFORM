/-
Copyright (c) 2026 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UNIFORM Contributors
-/
module

public import Uniform.Cardozo.CubeDegree
public import Uniform.Frontier.CardozoSPE.Rival

/-! # Returning blocks and periodic continuation values -/

@[expose] public noncomputable section

open Uniform.MathEconLib991 Uniform.Cardozo Uniform.CardozoAbsorbing2026

namespace Uniform.Frontier.CardozoQuittingSPE2026

variable {I : Type} [Fintype I] [DecidableEq I] {Q : QuittingGame I}

omit [Fintype I] [DecidableEq I] in
/-- A bounded list with a large total hazard has two nearby cuts separated
by at least one unit of hazard. Mark the first crossings of the even levels. -/
lemma returning_cuts [Finite I] {B η : ℝ} (he : 0 < η) :
    ∃ M : ℝ, 0 < M ∧ ∀ (N : ℕ) (s : ℕ → ℝ) (v : ℕ → I → ℝ),
    s 0 = 0 → M ≤ s N → (∀ t, s t ≤ s (t + 1) ∧ s (t + 1) ≤ s t + 1) →
    (∀ t ≤ N, ∀ i, |v t i| ≤ B) →
    ∃ a b, a < b ∧ b ≤ N ∧ s a + 1 ≤ s b ∧ ∀ i, |v a i - v b i| ≤ η := by
  classical
  let := Fintype.ofFinite I
  let K := Set.Icc (fun _ : I => -B) (fun _ => B)
  obtain ⟨T, -, hfin, hcover⟩ := (show IsCompact K from isCompact_Icc).finite_cover_balls
    (half_pos he)
  let := hfin.fintype
  let n := Fintype.card T + 1
  refine ⟨2 * (n : ℝ), by unfold n; positivity, ?_⟩
  intro N s v hz hN hs hv
  have hmono := monotone_nat_of_le_succ (fun t => (hs t).1)
  have cuts (j : Fin n) : ∃ a ≤ N, 2 * (j.val : ℝ) ≤ s a ∧ s a ≤ 2 * (j.val : ℝ) + 1 := by
    have hj : 2 * (j.val : ℝ) ≤ s N :=
      le_trans (by gcongr; exact j.isLt.le) hN
    have hex : ∃ a, 2 * (j.val : ℝ) ≤ s a := ⟨N, hj⟩
    refine ⟨Nat.find hex, Nat.find_min' hex hj, Nat.find_spec hex, ?_⟩
    cases ha : Nat.find hex with
    | zero => rw [hz]; positivity
    | succ a =>
      have hlt := Nat.find_min hex (show a < Nat.find hex by omega)
      linarith [(hs a).2]
  choose k hk hlo hhi using cuts
  have covers (j : Fin n) : ∃ c : T, dist (v (k j)) c.val < η / 2 := by
    have hv' : v (k j) ∈ K := ⟨fun i => (abs_le.mp (hv _ (hk j) i)).1,
      fun i => (abs_le.mp (hv _ (hk j) i)).2⟩
    obtain ⟨c, hc⟩ := Set.mem_iUnion.mp (hcover hv')
    obtain ⟨hc, hd⟩ := Set.mem_iUnion.mp hc
    exact ⟨⟨c, hc⟩, Metric.mem_ball.mp hd⟩
  choose f hf using covers
  obtain ⟨j, l, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by rw [Fintype.card_fin]; omega)
  wlog hjl : j < l generalizing j l
  · exact this l j hne.symm heq.symm (lt_of_le_of_ne (le_of_not_gt hjl) hne.symm)
  have hj : (j.val : ℝ) + 1 ≤ l.val := by exact_mod_cast hjl
  have hsep : s (k j) + 1 ≤ s (k l) := by linarith [hhi j, hlo l]
  refine ⟨k j, k l, lt_of_not_ge (fun h => by linarith [hmono h]), hk l, hsep, fun i => ?_⟩
  have hu := hf j
  rw [heq] at hu
  rw [← Real.dist_eq]
  exact (dist_le_pi_dist _ _ i).trans (by
    linarith [dist_triangle_right (v (k j)) (v (k l)) (f l).val, hf l])

lemma advance_bound (Q : QuittingGame I) (x : QuitRow I) (i : I) {v : ℝ}
    (hv : |v| ≤ Q.toStochasticGame.payoffBound) :
    |advance Q x i v| ≤ Q.toStochasticGame.payoffBound := by
  unfold advance
  refine (abs_add_le _ _).trans ?_
  have hh := sub_nonneg.mpr (hazard_le_one Q.toStochasticGame none x)
  rw [abs_mul,
    abs_of_nonneg hh]
  linarith [abs_expectedExitReward_le_hazard_mul_payoffBound Q.toStochasticGame none x i,
    mul_le_mul_of_nonneg_left hv hh]

/-- Solve the phase equations simultaneously on a finite cube. -/
theorem cyclic_values (Q : QuittingGame I) (x : ℕ → QuitRow I) {p : ℕ} (hp : 0 < p) :
    ∃ v : ℕ → I → ℝ, (∀ t, v t = v (t % p)) ∧
      (∀ t i, |v t i| ≤ Q.toStochasticGame.payoffBound) ∧
      ∀ t i, v t i = advance Q (x (t % p)) i (v (t + 1) i) := by
  let B := Q.toStochasticGame.payoffBound
  have hB := Q.toStochasticGame.payoffBound_nonneg
  let idx (t : ℕ) : Fin p := ⟨t % p, Nat.mod_lt _ hp⟩
  let read (z : Fin p × I → ℝ) (t : ℕ) (i : I) :=
    max (-B) (min B (2 * (B + 1) * z (idx t, i) - (B + 1)))
  have hb (z t i) : |read z t i| ≤ B := abs_le.mpr
    ⟨le_max_left .., max_le (by unfold B; linarith) (min_le_left ..)⟩
  let F (z : Fin p × I → ℝ) (k : Fin p × I) :=
    (advance Q (x k.1.val) k.2 (read z (k.1.val + 1) k.2) + (B + 1)) / (2 * (B + 1))
  have hc : Continuous F := by
    refine continuous_pi fun k => ?_
    unfold F advance read
    fun_prop
  have hp' : 0 < 2 * (B + 1) := by unfold B; positivity
  obtain ⟨z, hz⟩ := finite_fixedPoint F hc (by
    intro z k
    have h := abs_le.mp (advance_bound Q (x k.1.val) k.2 (hb z (k.1.val + 1) k.2))
    change -B ≤ _ ∧ _ ≤ B at h
    exact ⟨div_nonneg (by linarith) hp'.le, (div_le_iff₀ hp').mpr (by linarith)⟩)
  have per (t) : read z t = read z (t % p) := by simp [read, idx]
  refine ⟨read z, per, hb z, fun t i => ?_⟩
  have hi := congrFun hz (idx t, i)
  change z (idx t, i) =
    (advance Q (x (t % p)) i (read z (t % p + 1) i) + (B + 1)) / (2 * (B + 1)) at hi
  have hr : read z (t % p + 1) = read z (t + 1) := by
    rw [per (t % p + 1), Nat.mod_add_mod, ← per]
  rw [hr] at hi
  have ha := abs_le.mp (advance_bound Q (x (t % p)) i (hb z (t + 1) i))
  conv_lhs => unfold read
  rw [hi, mul_div_cancel₀ _ hp'.ne', add_sub_cancel_right, min_eq_right ha.2, max_eq_right ha.1]

/-- Contraction over a block. Individual dates may have zero hazard.
Writing d for the discrepancy, d(t+1) - d(t) is at least q(t) d(0). -/
lemma return_error {p : ℕ} {η : ℝ} (d s : ℕ → ℝ)
    (hd : ∀ t, 0 ≤ d t) (hs : ∀ t, s t ≤ s (t + 1))
    (ht : ∀ t < p, d t = (1 - (s (t + 1) - s t)) * d (t + 1))
    (hm : s 0 + 1 ≤ s p) (he : d p ≤ d 0 + η) :
    ∀ t ≤ p, d t ≤ 2 * η := by
  have mono : MonotoneOn d (Set.Iic p) := by
    intro a _ b hb hab
    change b ≤ p at hb
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ b _ ih =>
      refine (ih (by omega)).trans ?_
      linarith [ht b hb, mul_nonneg (sub_nonneg.mpr (hs b)) (hd (b + 1))]
  have growth (t) (hle : t ≤ p) : (s t - s 0) * d 0 ≤ d t - d 0 := by
    induction t with
    | zero => simp
    | succ t ih =>
      have hh := mono (Set.mem_Iic.mpr (Nat.zero_le p)) (Set.mem_Iic.mpr hle) (Nat.zero_le _)
      linarith [ih (by omega), ht t hle, mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr (hs t))]
  intro t hle
  exact (mono hle (Set.mem_Iic.mpr le_rfl) hle).trans (by
    linarith [growth p le_rfl, mul_le_mul_of_nonneg_right hm (hd 0)])

/-- Precisely the finite-list obligation of Lemma 1, without normalization.
No infinite strategies, phase equations or deviation estimates are assumed. -/
def LongLists (Q : QuittingGame I) : Prop :=
  ∀ θ : ℝ, 0 < θ → θ ≤ 1 → ∀ η : ℝ, 0 < η → η ≤ 1 → ∀ M : ℝ, 0 < M →
  ∃ (N : ℕ) (x : ℕ → QuitRow I) (v : ℕ → I → ℝ),
    M ≤ ∑ t ∈ Finset.range N, hazard Q.toStochasticGame none (x t) ∧
    (∀ t ≤ N, ∀ i, |v t i| ≤ Q.toStochasticGame.payoffBound) ∧
    ∀ t < N, ∀ i, v t i = advance Q (x t) i (v (t + 1) i) ∧
      (0 < quitRate (x t) i → advance Q (soloRow (x t) i false) i (v (t + 1) i) ≤
        advance Q (soloRow (x t) i true) i (v (t + 1) i) - θ * quitRate (x t) i + η) ∧
      (quitRate (x t) i < 1 → advance Q (soloRow (x t) i true) i (v (t + 1) i) -
        θ * quitRate (x t) i ≤ advance Q (soloRow (x t) i false) i (v (t + 1) i) + η)

lemma advance_difference (Q : QuittingGame I) (x : QuitRow I) (i : I) (u v : ℝ) :
    |advance Q x i u - advance Q x i v| = (1 - hazard Q.toStochasticGame none x) * |u - v| := by
  unfold advance
  rw [add_sub_add_left_eq_sub, ← mul_sub, abs_mul,
    abs_of_nonneg (sub_nonneg.mpr (hazard_le_one ..))]

theorem comparisons_of_lists (H : LongLists Q) : HasComparisons Q := by
  intro θ hθ ht α ha ha1
  let η := α / 3
  have he : 0 < η := by unfold η; positivity
  obtain ⟨M, hm, cut⟩ := returning_cuts (I := I) (B := Q.toStochasticGame.payoffBound) he
  obtain ⟨N, x, v, hN, hv, step⟩ := H θ hθ ht η he (by unfold η; linarith) M hm
  let q (t) := hazard Q.toStochasticGame none (x t)
  let s (n) := ∑ t ∈ Finset.range n, q t
  have hs (t) : s (t + 1) = s t + q t := Finset.sum_range_succ ..
  have inc (t) : s t ≤ s (t + 1) ∧ s (t + 1) ≤ s t + 1 := by
    rw [hs]
    exact ⟨le_add_of_nonneg_right (hazard_nonneg ..), add_le_add le_rfl (hazard_le_one ..)⟩
  obtain ⟨a, b, hab, hb, hsum, hnear⟩ := cut N s v (by simp [s]) hN inc hv
  let p := b - a
  have hp : 0 < p := by omega
  have hpa : a + p = b := by omega
  obtain ⟨w, hw, hwB, hwstep⟩ := cyclic_values Q (fun t => x (a + t)) hp
  have herr (i : I) : ∀ t ≤ p, |w t i - v (a + t) i| ≤ 2 * η := by
    refine return_error (fun t => |w t i - v (a + t) i|) (fun t => s (a + t))
      (fun _ => abs_nonneg _) (fun t => (inc (a + t)).1) ?_ (by simpa [hpa] using hsum) ?_
    · intro t ht'
      rw [hwstep t i, Nat.mod_eq_of_lt ht', (step (a + t) (by omega) i).1, advance_difference,
        ← Nat.add_assoc, hs, add_sub_cancel_left]
    · simp only [hpa, Nat.add_zero, hw p, Nat.mod_self]
      exact (abs_sub_le _ (v a i) _).trans (add_le_add le_rfl (hnear i))
  have hex : ∃ k < p, 0 < q (a + k) := by
    by_contra! hn
    have aux (k) (hk : k ≤ p) : s (a + k) ≤ s a := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [← Nat.add_assoc, hs]
        linarith [hn k hk, ih (by omega)]
    have := aux p le_rfl
    rw [hpa] at this
    linarith
  obtain ⟨k, hk, hq⟩ := hex
  refine ⟨p, fun t => x (a + t % p), w, hp, fun t => by simp, hw,
    ⟨k, hk, by simpa only [Nat.mod_eq_of_lt hk] using hq⟩, hwB, hwstep, ?_, ?_⟩
  all_goals
    intro t i h
    let r := t % p
    have hr : r < p := Nat.mod_lt _ hp
    have hv' : w (t + 1) = w (r + 1) := by
      rw [hw (t + 1), hw (r + 1)]
      simp [r]
    have hd := herr i (r + 1) hr
    rw [← Nat.add_assoc] at hd
    have hwait := advance_difference Q (soloRow (x (a + r)) i false) i
      (w (r + 1) i) (v (a + r + 1) i)
    have hh := abs_le.mp (hwait.le.trans ((mul_le_of_le_one_left (abs_nonneg _)
      (sub_le_self _ (hazard_nonneg ..))).trans hd))
    have hquit : advance Q (soloRow (x (a + r)) i true) i (w (r + 1) i) =
        advance Q (soloRow (x (a + r)) i true) i (v (a + r + 1) i) := by
      rw [advance, advance, hazard_forced, sub_self, zero_mul, zero_mul]
    have hl := (step (a + r) (by omega) i).2
    erw [hv', hquit]
    have heq : α = 3 * η := by unfold η; ring
    first | linarith only [hh.2, hl.1 h, heq] | linarith only [hh.1, hl.2 h, heq]

def HarmfulLists (I : Type) [Fintype I] [DecidableEq I] : Prop :=
  ∀ Q : QuittingGame I, Residual Q → (∀ j, ¬ Harmless Q j) → LongLists Q

theorem periodic_of_harmful_lists (h : HarmfulLists I) (hr : Residual Q)
    (hh : ∀ j, ¬ Harmless Q j) : PeriodicExistence Q := by
  apply periodic_of_comparisons (comparisons_of_lists (h Q hr hh))
  intro j
  by_contra! hn
  exact hh j hn

theorem solo_of_harmful_lists (h : HarmfulLists I) : SoloResidual I := by
  intro Q hr hs
  apply periodic_of_harmful_lists h hr
  intro j hj
  obtain ⟨i, hi⟩ := hr.hurts j (hs j)
  exact hi.not_ge (hj i)

end Uniform.Frontier.CardozoQuittingSPE2026

