/-
Copyright (c) 2026 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UNIFORM Contributors
-/
module

public import Uniform.MathEconLib991Core
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-!
# Discounted minmax contraction operator `w_γ`

A finite-state, finite-action discounted stochastic-game minmax operator

`T_γ w s = (min_y max_d (γ * r s d y + ∑ s', P s d y s' * w s')) / (1 + γ)`

with contraction factor `1 / (1 + γ) < 1` in the sup metric on `S → ℝ`, existence and
uniqueness of the fixed point by Mathlib's Banach fixed-point theorem, and a uniform
`B`-ball preservation estimate when `|r| ≤ B`.
-/

@[expose] public noncomputable section

open Finset

namespace Uniform.MathEconLib991

universe u v w

/-- A finite two-action-role discounted minmax problem: current state `S`, deviator
action `D`, opponent action `Y`, reward `reward`, and finite-state transition kernel
`prob`. -/
structure MinmaxGame (S : Type u) (D : Type v) (Y : Type w)
    [Fintype S] [Fintype D] [Fintype Y] where
  /-- Stage reward `r_i(s, d, y)`. -/
  reward : S → D → Y → ℝ
  /-- Transition probabilities `P(s, d, y, s')`. -/
  prob : S → D → Y → S → ℝ
  /-- Nonnegativity of transition probabilities. -/
  prob_nonneg : ∀ s d y s', 0 ≤ prob s d y s'
  /-- Rows sum to one. -/
  prob_sum_one : ∀ s d y, ∑ s', prob s d y s' = 1

namespace MinmaxGame

variable {S : Type u} {D : Type v} {Y : Type w}
variable [Fintype S] [Fintype D] [Fintype Y]

/-- A finite sum-of-absolute-rewards payoff bound, analogous to `Game.payoffBound`. -/
def payoffBound (G : MinmaxGame S D Y) : ℝ :=
  ∑ s, ∑ d, ∑ y, |G.reward s d y|

lemma payoffBound_nonneg (G : MinmaxGame S D Y) : 0 ≤ G.payoffBound := by
  unfold payoffBound
  exact Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun d _ =>
    Finset.sum_nonneg fun y _ => abs_nonneg _

lemma abs_reward_le_payoffBound (G : MinmaxGame S D Y) (s : S) (d : D) (y : Y) :
    |G.reward s d y| ≤ G.payoffBound := by
  unfold payoffBound
  have hnonneg1 : ∀ s' ∈ (Finset.univ : Finset S),
      0 ≤ ∑ d', ∑ y', |G.reward s' d' y'| := by
    intro s' _
    exact Finset.sum_nonneg fun d' _ => Finset.sum_nonneg fun y' _ => abs_nonneg _
  have hnonneg2 : ∀ d' ∈ (Finset.univ : Finset D),
      0 ≤ ∑ y', |G.reward s d' y'| := by
    intro d' _
    exact Finset.sum_nonneg fun y' _ => abs_nonneg _
  have h1 := Finset.single_le_sum (f := fun s' => ∑ d', ∑ y', |G.reward s' d' y'|)
    hnonneg1 (Finset.mem_univ s)
  have h2 := Finset.single_le_sum (f := fun d' => ∑ y', |G.reward s d' y'|)
    hnonneg2 (Finset.mem_univ d)
  have h3 := Finset.single_le_sum (f := fun y' => |G.reward s d y'|)
    (fun y' _ => abs_nonneg _) (Finset.mem_univ y)
  linarith

/-- The linear transition expectation `∑ s', P(s,d,y,s') * w s'`. -/
def transExpect (G : MinmaxGame S D Y) (s : S) (d : D) (y : Y) (w : S → ℝ) : ℝ :=
  ∑ s', G.prob s d y s' * w s'

/-- The minmax value operator before discounting by `1 + γ`. -/
def minmaxValue (G : MinmaxGame S D Y) [Nonempty D] [Nonempty Y]
    (γ : ℝ) (w : S → ℝ) (s : S) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun y =>
    Finset.univ.sup' Finset.univ_nonempty (fun d =>
      γ * G.reward s d y + G.transExpect s d y w))

/-- The discounted minmax contraction operator `T_γ`. -/
def Tgamma (G : MinmaxGame S D Y) [Nonempty D] [Nonempty Y]
    (γ : ℝ) (w : S → ℝ) (s : S) : ℝ :=
  G.minmaxValue γ w s / (1 + γ)

lemma abs_transExpect_sub_le (G : MinmaxGame S D Y) (s : S) (d : D) (y : Y)
    (w w' : S → ℝ) {δ : ℝ}
    (hδ : ∀ s', |w s' - w' s'| ≤ δ) :
    |G.transExpect s d y w - G.transExpect s d y w'| ≤ δ := by
  unfold transExpect
  rw [← Finset.sum_sub_distrib]
  have hterm : ∀ s', |G.prob s d y s' * w s' - G.prob s d y s' * w' s'| ≤
      G.prob s d y s' * δ := by
    intro s'
    have hfac : G.prob s d y s' * w s' - G.prob s d y s' * w' s' =
        G.prob s d y s' * (w s' - w' s') := by ring
    rw [hfac, abs_mul, abs_of_nonneg (G.prob_nonneg s d y s')]
    exact mul_le_mul_of_nonneg_left (hδ s') (G.prob_nonneg s d y s')
  calc |∑ s', (G.prob s d y s' * w s' - G.prob s d y s' * w' s')|
      ≤ ∑ s', |G.prob s d y s' * w s' - G.prob s d y s' * w' s'| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ s', G.prob s d y s' * δ := Finset.sum_le_sum fun s' _ => hterm s'
    _ = (∑ s', G.prob s d y s') * δ := by rw [Finset.sum_mul]
    _ = δ := by rw [G.prob_sum_one s d y, one_mul]

lemma abs_transExpect_le (G : MinmaxGame S D Y) (s : S) (d : D) (y : Y)
    (w : S → ℝ) {B : ℝ} (hw : ∀ s', |w s'| ≤ B) :
    |G.transExpect s d y w| ≤ B := by
  unfold transExpect
  calc |∑ s', G.prob s d y s' * w s'|
      ≤ ∑ s', |G.prob s d y s' * w s'| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ s', G.prob s d y s' * B := by
        refine Finset.sum_le_sum fun s' _ => ?_
        rw [abs_mul, abs_of_nonneg (G.prob_nonneg s d y s')]
        exact mul_le_mul_of_nonneg_left (hw s') (G.prob_nonneg s d y s')
    _ = (∑ s', G.prob s d y s') * B := by rw [Finset.sum_mul]
    _ = B := by rw [G.prob_sum_one s d y, one_mul]

lemma abs_sup_sub_sup_le {α : Type*} [Fintype α] [Nonempty α] (f g : α → ℝ) :
    |(Finset.univ.sup' Finset.univ_nonempty f) -
        (Finset.univ.sup' Finset.univ_nonempty g)| ≤
      Finset.univ.sup' Finset.univ_nonempty (fun a => |f a - g a|) := by
  let δ : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun a => |f a - g a|)
  have hdiff : ∀ a, f a - g a ≤ δ := by
    intro a
    exact le_trans (le_abs_self _) (Finset.le_sup' (s := Finset.univ)
      (f := fun a => |f a - g a|) (Finset.mem_univ a))
  have hfg : Finset.univ.sup' Finset.univ_nonempty f ≤
      Finset.univ.sup' Finset.univ_nonempty g + δ := by
    refine Finset.sup'_le Finset.univ_nonempty (f := f) fun a _ => ?_
    have hg : g a ≤ Finset.univ.sup' Finset.univ_nonempty g :=
      Finset.le_sup' (s := Finset.univ) (f := g) (Finset.mem_univ a)
    linarith [hdiff a]
  have hgf : Finset.univ.sup' Finset.univ_nonempty g ≤
      Finset.univ.sup' Finset.univ_nonempty f + δ := by
    refine Finset.sup'_le Finset.univ_nonempty (f := g) fun a _ => ?_
    have hf : f a ≤ Finset.univ.sup' Finset.univ_nonempty f :=
      Finset.le_sup' (s := Finset.univ) (f := f) (Finset.mem_univ a)
    have hdiff' : g a - f a ≤ δ := by
      have hle : g a - f a ≤ |g a - f a| := le_abs_self _
      have heq : |g a - f a| = |f a - g a| := abs_sub_comm (g a) (f a)
      have hb : |f a - g a| ≤ δ := Finset.le_sup' (s := Finset.univ)
        (f := fun a => |f a - g a|) (Finset.mem_univ a)
      linarith
    linarith [hdiff' , hf]
  rw [abs_le]
  constructor <;> linarith

lemma abs_inf_sub_inf_le {α : Type*} [Fintype α] [Nonempty α] (f g : α → ℝ) :
    |(Finset.univ.inf' Finset.univ_nonempty f) -
        (Finset.univ.inf' Finset.univ_nonempty g)| ≤
      Finset.univ.sup' Finset.univ_nonempty (fun a => |f a - g a|) := by
  let δ : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun a => |f a - g a|)
  have hbound : ∀ a, |f a - g a| ≤ δ := fun a =>
    Finset.le_sup' (s := Finset.univ) (f := fun a => |f a - g a|) (Finset.mem_univ a)
  have hfg_le : ∀ a, f a - g a ≤ δ := fun a => le_trans (le_abs_self _) (hbound a)
  have hgf_le : ∀ a, g a - f a ≤ δ := fun a => by
    have h1 : g a - f a ≤ |g a - f a| := le_abs_self _
    have h2 : |g a - f a| = |f a - g a| := abs_sub_comm _ _
    linarith [hbound a]
  have h1 : (Finset.univ.inf' Finset.univ_nonempty g) - δ ≤
      Finset.univ.inf' Finset.univ_nonempty f := by
    refine Finset.le_inf' Finset.univ_nonempty (f := f) fun a _ => ?_
    have hg : Finset.univ.inf' Finset.univ_nonempty g ≤ g a :=
      Finset.inf'_le (s := Finset.univ) (f := g) (Finset.mem_univ a)
    linarith [hgf_le a]
  have h2 : (Finset.univ.inf' Finset.univ_nonempty f) - δ ≤
      Finset.univ.inf' Finset.univ_nonempty g := by
    refine Finset.le_inf' Finset.univ_nonempty (f := g) fun a _ => ?_
    have hf : Finset.univ.inf' Finset.univ_nonempty f ≤ f a :=
      Finset.inf'_le (s := Finset.univ) (f := f) (Finset.mem_univ a)
    linarith [hfg_le a]
  rw [abs_le]
  constructor <;> linarith

lemma abs_sup_le_of_forall {α : Type*} [Fintype α] [Nonempty α] {f : α → ℝ} {B : ℝ}
    (h : ∀ a, |f a| ≤ B) :
    |Finset.univ.sup' Finset.univ_nonempty f| ≤ B := by
  rw [abs_le]
  constructor
  · let a : α := Classical.arbitrary α
    have hf : -B ≤ f a := (abs_le.mp (h a)).1
    have hsup : f a ≤ Finset.univ.sup' Finset.univ_nonempty f :=
      Finset.le_sup' (s := Finset.univ) (f := f) (Finset.mem_univ a)
    linarith
  · refine Finset.sup'_le Finset.univ_nonempty (f := f) fun a _ => ?_
    exact (abs_le.mp (h a)).2

lemma abs_inf_le_of_forall {α : Type*} [Fintype α] [Nonempty α] {f : α → ℝ} {B : ℝ}
    (h : ∀ a, |f a| ≤ B) :
    |Finset.univ.inf' Finset.univ_nonempty f| ≤ B := by
  rw [abs_le]
  constructor
  · refine Finset.le_inf' Finset.univ_nonempty (f := f) fun a _ => ?_
    exact (abs_le.mp (h a)).1
  · let a : α := Classical.arbitrary α
    have hf : f a ≤ B := (abs_le.mp (h a)).2
    have hinf : Finset.univ.inf' Finset.univ_nonempty f ≤ f a :=
      Finset.inf'_le (s := Finset.univ) (f := f) (Finset.mem_univ a)
    linarith

lemma abs_minmaxValue_sub_le (G : MinmaxGame S D Y) [Nonempty D] [Nonempty Y]
    (γ : ℝ) (w w' : S → ℝ) (s : S) {δ : ℝ}
    (hδ : ∀ s', |w s' - w' s'| ≤ δ) :
    |G.minmaxValue γ w s - G.minmaxValue γ w' s| ≤ δ := by
  unfold minmaxValue
  have hsupdiff : ∀ y, |(Finset.univ.sup' Finset.univ_nonempty (fun d =>
        γ * G.reward s d y + G.transExpect s d y w)) -
      (Finset.univ.sup' Finset.univ_nonempty (fun d =>
        γ * G.reward s d y + G.transExpect s d y w'))| ≤ δ := by
    intro y
    have h := abs_sup_sub_sup_le
      (f := fun d => γ * G.reward s d y + G.transExpect s d y w)
      (g := fun d => γ * G.reward s d y + G.transExpect s d y w')
    refine le_trans h ?_
    refine Finset.sup'_le Finset.univ_nonempty (f := fun d => |(γ * G.reward s d y +
      G.transExpect s d y w) - (γ * G.reward s d y + G.transExpect s d y w')|) fun d _ => ?_
    have hsub : (γ * G.reward s d y + G.transExpect s d y w) -
        (γ * G.reward s d y + G.transExpect s d y w') =
        G.transExpect s d y w - G.transExpect s d y w' := by ring
    rw [hsub]
    exact G.abs_transExpect_sub_le s d y w w' hδ
  have h := abs_inf_sub_inf_le
    (f := fun y => Finset.univ.sup' Finset.univ_nonempty (fun d =>
      γ * G.reward s d y + G.transExpect s d y w))
    (g := fun y => Finset.univ.sup' Finset.univ_nonempty (fun d =>
      γ * G.reward s d y + G.transExpect s d y w'))
  refine le_trans h ?_
  refine Finset.sup'_le Finset.univ_nonempty
    (f := fun y => |(Finset.univ.sup' Finset.univ_nonempty (fun d =>
      γ * G.reward s d y + G.transExpect s d y w)) -
      (Finset.univ.sup' Finset.univ_nonempty (fun d =>
        γ * G.reward s d y + G.transExpect s d y w'))|) fun y _ => ?_
  exact hsupdiff y

lemma abs_Tgamma_le (G : MinmaxGame S D Y) [Nonempty D] [Nonempty Y] {γ : ℝ}
    (hγ : 0 < γ) (w : S → ℝ) {B : ℝ}
    (hr : ∀ s d y, |G.reward s d y| ≤ B) (hw : ∀ s, |w s| ≤ B) :
    ∀ s, |G.Tgamma γ w s| ≤ B := by
  intro s
  have hγnn : 0 ≤ γ := le_of_lt hγ
  have hpos : 0 < 1 + γ := by linarith
  have hterm : ∀ y d, |γ * G.reward s d y + G.transExpect s d y w| ≤ (1 + γ) * B := by
    intro y d
    have htr := G.abs_transExpect_le s d y w hw
    have hrew := abs_mul γ (G.reward s d y)
    calc |γ * G.reward s d y + G.transExpect s d y w|
        ≤ |γ * G.reward s d y| + |G.transExpect s d y w| := abs_add_le _ _
      _ = γ * |G.reward s d y| + |G.transExpect s d y w| := by
        rw [hrew, abs_of_nonneg hγnn]
      _ ≤ γ * B + B := by
        linarith [mul_le_mul_of_nonneg_left (hr s d y) hγnn, htr]
      _ = (1 + γ) * B := by ring
  have hinner : ∀ y, |Finset.univ.sup' Finset.univ_nonempty (fun d =>
      γ * G.reward s d y + G.transExpect s d y w)| ≤ (1 + γ) * B := by
    intro y
    exact abs_sup_le_of_forall (f := fun d =>
      γ * G.reward s d y + G.transExpect s d y w) (hterm y)
  have hminmax : |G.minmaxValue γ w s| ≤ (1 + γ) * B := by
    rw [show G.minmaxValue γ w s = Finset.univ.inf' Finset.univ_nonempty (fun y =>
      Finset.univ.sup' Finset.univ_nonempty (fun d =>
        γ * G.reward s d y + G.transExpect s d y w)) by rfl]
    exact abs_inf_le_of_forall hinner
  unfold Tgamma
  rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  linarith

lemma dist_Tgamma_le_mul_dist (G : MinmaxGame S D Y) [Nonempty D] [Nonempty Y]
    {γ : ℝ} (hγ : 0 < γ) (w w' : S → ℝ) :
    dist (G.Tgamma γ w) (G.Tgamma γ w') ≤ (1 / (1 + γ)) * dist w w' := by
  have hcoef : 0 ≤ 1 / (1 + γ) := by positivity
  rw [dist_pi_le_iff (mul_nonneg hcoef dist_nonneg)]
  intro s
  rw [Real.dist_eq]
  have hcoord : ∀ s', |w s' - w' s'| ≤ dist w w' := by
    intro s'
    have h := (dist_pi_le_iff dist_nonneg (f := w) (g := w')).mp le_rfl s'
    simpa [Real.dist_eq] using h
  have hmin := G.abs_minmaxValue_sub_le γ w w' s hcoord
  have hpos : 0 < 1 + γ := by linarith
  unfold Tgamma
  rw [div_sub_div_same, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  calc |G.minmaxValue γ w s - G.minmaxValue γ w' s| ≤ dist w w' := hmin
    _ = (1 / (1 + γ)) * dist w w' * (1 + γ) := by
      field_simp

lemma contractingWith (G : MinmaxGame S D Y) [Nonempty D] [Nonempty Y]
    {γ : ℝ} (hγ : 0 < γ) :
    ContractingWith (let K : NNReal := ⟨1 / (1 + γ), by positivity⟩; K) (G.Tgamma γ) := by
  have hpos : 0 < 1 + γ := by linarith
  have hKnonneg : 0 ≤ 1 / (1 + γ) := by positivity
  let K : NNReal := ⟨1 / (1 + γ), hKnonneg⟩
  have hKcoef : (K : ℝ) = 1 / (1 + γ) := rfl
  have hK' : (K : ℝ) < (1 : ℝ) := by
    rw [hKcoef]
    change 1 / (1 + γ) < (1 : ℝ)
    rw [div_lt_one hpos]
    linarith
  have hK : K < 1 := NNReal.coe_lt_coe.mp hK'
  change ContractingWith K (G.Tgamma γ)
  refine ⟨hK, ?_⟩
  apply LipschitzWith.of_dist_le_mul
  intro w w'
  have := G.dist_Tgamma_le_mul_dist hγ w w'
  simpa [hKcoef] using this

lemma exists_unique_fixedPoint (G : MinmaxGame S D Y) [Nonempty D] [Nonempty Y]
    {γ : ℝ} (hγ : 0 < γ) :
    ∃! w : S → ℝ, G.Tgamma γ w = w := by
  have hc := G.contractingWith hγ
  obtain ⟨w, hw, -, -⟩ := hc.exists_fixedPoint (0 : S → ℝ) (edist_ne_top _ _)
  refine ⟨w, hw, ?_⟩
  intro v hv
  have hdist := G.dist_Tgamma_le_mul_dist hγ v w
  rw [hv, hw] at hdist
  have hcoef : (1 / (1 + γ)) < 1 := by
    have hpos : 0 < 1 + γ := by linarith
    rw [div_lt_one hpos]; linarith
  have hnonneg : 0 ≤ dist v w := dist_nonneg
  have : dist v w = 0 := by nlinarith
  exact dist_eq_zero.mp this

/-- The unique fixed point `w_γ` of the discounted minmax operator. -/
def wGamma (G : MinmaxGame S D Y) [Nonempty D] [Nonempty Y] {γ : ℝ} (hγ : 0 < γ) :
    S → ℝ :=
  Classical.choose (G.exists_unique_fixedPoint hγ)

lemma wGamma_fixed (G : MinmaxGame S D Y) [Nonempty D] [Nonempty Y] {γ : ℝ}
    (hγ : 0 < γ) : G.Tgamma γ (G.wGamma hγ) = G.wGamma hγ :=
  (Classical.choose_spec (G.exists_unique_fixedPoint hγ)).1

lemma abs_wGamma_le (G : MinmaxGame S D Y) [Nonempty D] [Nonempty Y] {γ : ℝ}
    (hγ : 0 < γ) {B : ℝ} (hB : 0 ≤ B)
    (hr : ∀ s d y, |G.reward s d y| ≤ B) :
    ∀ s, |G.wGamma hγ s| ≤ B := by
  let Sset : Set (S → ℝ) := {w | ∀ s, |w s| ≤ B}
  have hclosed : IsClosed Sset := by
    have hpre : ∀ s, IsClosed {w : S → ℝ | |w s| ≤ B} := by
      intro s
      exact isClosed_le (continuous_abs.comp (continuous_apply s)) continuous_const
    have : Sset = ⋂ s, {w : S → ℝ | |w s| ≤ B} := by
      ext w; simp [Sset]
    rw [this]
    exact isClosed_iInter hpre
  have hcomplete : IsComplete Sset := hclosed.isComplete
  have hmaps : Set.MapsTo (G.Tgamma γ) Sset Sset := by
    intro w hw
    exact G.abs_Tgamma_le hγ w hr hw
  have hKcoef : 0 ≤ 1 / (1 + γ) := by positivity
  let K : NNReal := ⟨1 / (1 + γ), hKcoef⟩
  have hKcoef' : (K : ℝ) = 1 / (1 + γ) := rfl
  have hrestrict_contract : ContractingWith K
      (Set.MapsTo.restrict (G.Tgamma γ) Sset Sset hmaps) := by
    refine ⟨(G.contractingWith hγ).1, ?_⟩
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have hdist := G.dist_Tgamma_le_mul_dist hγ x.1 y.1
    have hsub : dist x y = dist x.1 y.1 := Subtype.dist_eq _ _
    change dist (G.Tgamma γ x.1) (G.Tgamma γ y.1) ≤ (K : ℝ) * dist x y
    rw [hsub]
    simpa [hKcoef', one_div] using hdist
  have h0mem : (fun _ : S => (0 : ℝ)) ∈ Sset := by
    intro s; simp [hB]
  obtain ⟨w, hwmem, hwfix, -, -⟩ := hrestrict_contract.exists_fixedPoint' hcomplete hmaps
    (x := (⟨fun _ : S => (0 : ℝ), h0mem⟩ : Sset)) (hxs := h0mem) (hx := edist_ne_top _ _)
  have hwfixT : G.Tgamma γ w = w := hwfix
  have hw_eq : w = G.wGamma hγ := by
    have hspec := (Classical.choose_spec (G.exists_unique_fixedPoint hγ)).2
    exact hspec w hwfixT
  intro s
  have := hwmem s
  rwa [hw_eq] at this

end MinmaxGame

end Uniform.MathEconLib991
