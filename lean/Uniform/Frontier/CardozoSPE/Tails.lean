/-
Copyright (c) 2026 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UNIFORM Contributors
-/
module

public import Uniform.Cardozo.LimitingGraph
public import Uniform.Frontier.CardozoSPE.Floors
public import Uniform.Frontier.CardozoSPE.Lone

/-! # Limits of shifted profiles and recurrent opposing exits -/

@[expose] public noncomputable section

open Uniform.MathEconLib991 Uniform.Cardozo Uniform.CardozoAbsorbing2026

namespace Uniform.Frontier.CardozoQuittingSPE2026

variable {I : Type} [Fintype I] [DecidableEq I] {Q : QuittingGame I}

open Filter

variable {x : ℕ → QuitRow I} {ε : ℝ}

def tailAverage (Q : QuittingGame I) (x : ℕ → QuitRow I) (i : I) (t n : ℕ) : ℝ :=
  average (fun k => truncated Q x i (k + 1) t) n

def UniformTail (Q : QuittingGame I) (ε : ℝ) (N : ℕ) (x : ℕ → QuitRow I) : Prop :=
  ∀ n ≥ N, ∀ t i (y : ℕ → QuitRow I), (∀ k j, j ≠ i → y k j = x k j) →
    tailAverage Q y i t n ≤ tailAverage Q x i t n + ε

lemma uniformTail_of_spe {σ : Profile (@quittingAction I)}
    (h : IsUndiscountedSubgamePerfectEpsEq Q.toStochasticGame ε σ) :
    ∃ N, UniformTail Q ε N (pathRows σ) := by
  obtain ⟨v, N, l, _, _, _, ha, _⟩ := h
  refine ⟨N, ?_⟩
  intro n hn t i y hy
  let τ := cycleProfile y i
  have hr : pathRows (Function.update σ i τ) = y := by
    funext k j
    by_cases hj : j = i
    · subst j
      unfold pathRows liveRow τ
      rw [Function.update_self]
      change liveRow (cycleProfile y) (waitPath I k) i = _
      rw [cycle_live, waitPath_length]
    · rw [hy k j hj]
      unfold pathRows liveRow
      rw [Function.update_of_ne hj]
  have hd := ((subgameDelivers_iff_update ..).mp (ha n hn) (waitPath I t) none i).2 τ
  unfold tailAverage average
  unfold average at hd
  simp only [stage_truncated, hr] at hd
  exact hd

lemma UniformTail.date {N : ℕ} (h : UniformTail Q ε N x) : DateEq Q ε x := by
  have ht (y : ℕ → QuitRow I) i t :
      Tendsto (fun n => tailAverage Q y i t n) atTop (nhds (terminal Q y i t)) := by
    have hh := ((truncated_tendsto Q y i t).comp (tendsto_add_atTop_nat 1)).cesaro
    simpa only [tailAverage, average, div_eq_inv_mul, Function.comp_def] using hh
  intro t i y hy
  apply le_of_tendsto_of_tendsto (ht y i t) ((ht x i t).add_const ε)
  exact (eventually_ge_atTop N).mono fun n hn => h n hn t i y hy

lemma tailAverage_shift (Q : QuittingGame I) {x y : ℕ → QuitRow I} (a : ℕ)
    (h : ∀ k, x (a + k) = y k) (i : I) (t n : ℕ) :
    tailAverage Q x i (a + t) n = tailAverage Q y i t n := by
  have ht (k) : truncated Q x i k (a + t) = truncated Q y i k t := by
    induction k generalizing t with
    | zero => rfl
    | succ k ih => rw [truncated, truncated, h, Nat.add_assoc, ih]
  unfold tailAverage average
  simp_rw [ht]

lemma UniformTail.shift {N : ℕ} (h : UniformTail Q ε N x) (a : ℕ) :
    UniformTail Q ε N (fun k => x (a + k)) := by
  intro n hn t i y hy
  let z k := if k < a then x k else y (k - a)
  have hd := h n hn (a + t) i z (by
    intro k j hj
    unfold z
    split
    · rfl
    next hk => simp only [hy _ _ hj, Nat.add_sub_of_le (le_of_not_gt hk)])
  rw [tailAverage_shift Q a (y := y) (by intro k; simp [z]),
    tailAverage_shift Q a (x := x) (fun _ => rfl)] at hd
  exact hd

def RowsConverge (z : ℕ → ℕ → QuitRow I) (x : ℕ → QuitRow I) : Prop :=
  ∀ t i b, Tendsto (fun n => (z n t i).pmf b) atTop (nhds ((x t i).pmf b))

lemma RowsConverge.avg {z : ℕ → ℕ → QuitRow I} (h : RowsConverge z x)
    (Q : QuittingGame I) (i : I) (t m : ℕ) :
    Tendsto (fun n => tailAverage Q (z n) i t m) atTop (nhds (tailAverage Q x i t m)) := by
  have ht (k) : Tendsto (fun n => truncated Q (z n) i k t) atTop
      (nhds (truncated Q x i k t)) := by
    induction k generalizing t with
    | zero => exact tendsto_const_nhds
    | succ k ih =>
      simp only [truncated, advance]
      exact (tendsto_productD_expect_of_pmf (h t) _).add
        ((tendsto_const_nhds.sub (tendsto_productD_expect_of_pmf (h t) _)).mul (ih _))
  unfold tailAverage average
  apply Tendsto.div_const
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [Finset.sum_range_succ]
    exact ih.add (ht _)

lemma RowsConverge.closed {z : ℕ → ℕ → QuitRow I} (h : RowsConverge z x)
    {N : ℕ} (hz : ∀ n, UniformTail Q ε N (z n)) : UniformTail Q ε N x := by
  intro m hm t i y hy
  let w (n k : ℕ) := Function.update (z n k) i (y k i)
  have hw : RowsConverge w y := by
    intro k j b
    by_cases hj : j = i
    · subst j
      simp only [w, Function.update_self]
      exact tendsto_const_nhds
    · simp only [w, Function.update_of_ne hj, hy k j hj]
      exact h k j b
  exact le_of_tendsto_of_tendsto' (hw.avg Q i t m) ((h.avg Q i t m).add_const ε)
    fun n => hz n m hm t i (w n) (fun k j hj => Function.update_of_ne hj _ _)

omit [Fintype I] [DecidableEq I] in
/-- Extract a subsequence converging simultaneously at every future date. -/
lemma shifted_limit [Finite I] (x : ℕ → QuitRow I) :
    ∃ y φ, StrictMono φ ∧ RowsConverge (fun n t => x (φ n + t)) y := by
  let := Fintype.ofFinite I
  let z (n t : ℕ) := quitRate (x (n + t))
  let K := Set.Icc (fun (_ : ℕ) (_ : I) => (0:ℝ)) (fun _ _ => 1)
  have hc : IsCompact K := isCompact_Icc
  have hz (n) : z n ∈ K := ⟨fun _ _ => (rate_mem _ _).1, fun _ _ => (rate_mem _ _).2⟩
  obtain ⟨u, hu, φ, hφ, ht⟩ := hc.tendsto_subseq hz
  let y t := quittingMixedRow (u t) (fun i => ⟨hu.1 t i, hu.2 t i⟩)
  refine ⟨y, φ, hφ, fun t i b => ?_⟩
  have hr : Tendsto (fun n => quitRate (x (φ n + t)) i) atTop (nhds (u t i)) :=
    tendsto_pi_nhds.mp (tendsto_pi_nhds.mp ht t) i
  change Bool at b
  cases b
  · have hpair (a : QuitRow I) : (a i).pmf false = 1 - quitRate a i := by
      linarith [rate_pair a i]
    simp_rw [hpair]
    exact tendsto_const_nhds.sub hr
  · exact hr

/-- If a player's opponents became arbitrarily quiet on all sufficiently
late dates, a shifted limit would have that player as its sole controller. -/
theorem recurrent_rivals {x : ℕ → QuitRow (Fin 5)} {N : ℕ}
    (H : UniformTail fiveGame ε N x) (he : ε < 1 / 201) (j : Fin 5) :
    Tendsto (fun n => ∑ t ∈ Finset.range n, rivalRate fiveGame (x t) j) atTop atTop := by
  have hn : ∀ t, 0 ≤ rivalRate fiveGame (x t) j := fun _ => hazard_nonneg ..
  apply (not_summable_iff_tendsto_nat_atTop_of_nonneg hn).mp
  intro hs
  obtain ⟨y, φ, hφ, hy⟩ := shifted_limit x
  have hd := (hy.closed (fun n => H.shift (φ n))).date
  obtain ⟨t, _, ht⟩ := no_single_controller hd he j 0
  apply ht
  intro i hi
  have hl := hs.tendsto_atTop_zero.comp
    (show Tendsto (fun n => φ n + t) atTop atTop from
      tendsto_atTop_mono (fun n => Nat.le_add_right _ _) hφ.tendsto_atTop)
  have hz : quitRate (y t) i = 0 := tendsto_nhds_unique (hy t i true)
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl
      (fun n => (rate_mem (x (φ n + t)) i).1) (fun n => rate_le_rival fiveGame _ hi))
  ext b
  change Bool at b
  cases b
  · change (y t i).pmf false = (if (false : quittingAction none i) = false then 1 else 0)
    rw [ite_eq_left rfl]
    linarith [rate_pair (y t) i]
  · change (y t i).pmf true = (if (false : quittingAction none i) = true then 1 else 0)
    erw [ite_eq_right (by decide : (false : quittingAction none i) ≠ true)]
    exact hz

end Uniform.Frontier.CardozoQuittingSPE2026

