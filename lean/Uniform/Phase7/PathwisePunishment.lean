/-
Copyright (c) 2026 Marcos Cardozo, UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcos Cardozo, UNIFORM Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Uniform.Cardozo.GeneralNPlayer
public import Uniform.Phase7.Draws
public import Uniform.Phase7.TreeIdentification

/-!
# Phase 7 Pathwise Accounting, Adaptive-Odds Punishment, and Finite-Tree Execution

Implements the pathwise `liminf` / `limsup` accounting engine on `Draws.Ω A`, adaptive-odds
punishment (`Lemma 1`), and finite-tree absorption play (`Form 1`) for finite `n`-player absorbing
games:

1. **Product-Law Calculus, Payoff Scaling, & Stochastic-Game Embedding**:
   Connects `AbsGame A` to `Uniform.MathEconLib991.Game` (`AbsGame.toStochasticGame`) and proves
   positive payoff scaling invariance (`scale`, `normalize`, `unscale_attains`).
2. **Direct Pathwise `RealBound` & Deterministic `Monitor`**:
   Tracks finite-horizon expected totals (`sums`) and expected realized Cesàro lower limits
   (`tail`) simultaneously (`real_step`, `RealBound.crude`, `attains_of_bounds`,
   `RealControls.sums`).
3. **Pathwise Adaptive-Odds Punishment (`Adaptive`, `Policy`, `Sanction`)**:
   Bounds surviving positive-balance visits almost surely (`ae_visits`, `ae_survival`) and combines
   dominated convergence of stopped receipts (`expected_upper_via_survival`) with prefix totals to
   establish `Policy.against` and `sanctions`.
4. **Finite-Tree Pathwise Execution (`tree_lower`, `tree_upper`, `tree_estimates`, `absorbs`)**:
   Combines backward-induction deviator identification (`Uniform.Phase7.Tree.pure_identify`) with
   `Sanction` leaf punishments to prove pathwise `Attains` and finite-horizon absorption bounds.

Modification Notice (Apache License 2.0, Section 4(b)):
Adapted from `Direct/{Potential,Monitoring,RealBound,Survival,ReceiptLimit,Punishment,Sanctions,
TreePlay,Scaling,Public}.lean` in Marcos Cardozo's `mhcardozo/absorbing-games-lean` (commit
`a24927e68daff38252fcc16ad356d080651eff94`, Apache-2.0), modified by UNIFORM Contributors for
Lean 4.36.0 (`module`, `autoImplicit = false`), Mathlib v4.36.0, and integration with
`Uniform.MathEconLib991.Game` and `Uniform.Cardozo`. See `NOTICE`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false
set_option linter.style.openClassical false

@[expose] public section

namespace Uniform.Phase7

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped Classical ENNReal
open Uniform.MathEconLib991 Uniform.Cardozo Uniform.CardozoAbsorbing2026

/-! ## 1. Product-Law Expectation Calculus -/

section ProductCalculus

variable {I : Type} [Fintype I] {A : I → Type} [∀ i, Fintype (A i)]

theorem productMean_eq_expect (x : ProductLaw A) (f : Action A → ℝ) :
    productMean x f = (FinDist.productD x).expect f :=
  rfl

theorem finDist_zero_support {α : Type} [Fintype α] (p : FinDist α) {f : α → ℝ}
    (hf : ∀ a, 0 ≤ f a) (h0 : p.expect f = 0) {a : α} (ha : 0 < p.pmf a) :
    f a = 0 := by
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun b _ =>
    mul_nonneg (p.nonneg b) (hf b)).mp h0 a (Finset.mem_univ a)
  exact (mul_eq_zero.mp hall).resolve_left ha.ne'

theorem productD_pos_iff (x : ProductLaw A) (a : Action A) :
    0 < (FinDist.productD x).pmf a ↔ ∀ j : I, 0 < (x j).pmf (a j) := by
  unfold FinDist.productD
  dsimp only
  constructor
  · intro hp j
    by_contra hj
    have hz : (x j).pmf (a j) = 0 := le_antisymm (not_lt.mp hj) ((x j).nonneg (a j))
    rw [Finset.prod_eq_zero (Finset.mem_univ j) hz] at hp
    exact lt_irrefl 0 hp
  · intro hall
    exact Finset.prod_pos fun j _ => hall j

theorem pos_soloMove (x : ProductLaw A) (j : I) (d : A j) {a : Action A}
    (ha : 0 < (FinDist.productD (soloMove x j d)).pmf a) :
    a j = d := by
  have hj := (productD_pos_iff (soloMove x j d) a).mp ha j
  unfold soloMove at hj
  simp only [Function.update_self, FinDist.pure] at hj
  by_contra hne
  simp [Ne.symm hne] at hj

theorem productMean_congr_support (x : ProductLaw A) {f g : Action A → ℝ}
    (h : ∀ a, 0 < (FinDist.productD x).pmf a → f a = g a) :
    productMean x f = productMean x g := by
  unfold productMean
  refine Finset.sum_congr rfl fun a _ => ?_
  have hnn : 0 ≤ ∏ i : I, (x i).pmf (a i) := (FinDist.productD x).nonneg a
  rcases hnn.eq_or_lt with hz | hpos
  · rw [← hz, zero_mul, zero_mul]
  · rw [h a hpos]

theorem productMean_mono_support (x : ProductLaw A) {f g : Action A → ℝ}
    (h : ∀ a, 0 < (FinDist.productD x).pmf a → f a ≤ g a) :
    productMean x f ≤ productMean x g := by
  unfold productMean
  refine Finset.sum_le_sum fun a _ => ?_
  have hnn : 0 ≤ ∏ i : I, (x i).pmf (a i) := (FinDist.productD x).nonneg a
  rcases hnn.eq_or_lt with hz | hpos
  · rw [← hz, zero_mul, zero_mul]
  · exact mul_le_mul_of_nonneg_left (h a hpos) hnn

theorem productMean_mono (x : ProductLaw A) {f g : Action A → ℝ}
    (h : ∀ a, f a ≤ g a) :
    productMean x f ≤ productMean x g :=
  (FinDist.productD x).expect_mono h

theorem productMean_const (x : ProductLaw A) (c : ℝ) :
    productMean x (fun _ => c) = c :=
  (FinDist.productD x).expect_const c

theorem productMean_add (x : ProductLaw A) (f g : Action A → ℝ) :
    productMean x (fun a => f a + g a) = productMean x f + productMean x g :=
  (FinDist.productD x).expect_add f g

theorem productMean_sub (x : ProductLaw A) (f g : Action A → ℝ) :
    productMean x (fun a => f a - g a) = productMean x f - productMean x g := by
  simp only [sub_eq_add_neg, productMean_add]
  congr 1
  unfold productMean
  simp [mul_neg, Finset.sum_neg_distrib]

theorem productMean_mul_const (x : ProductLaw A) (c : ℝ) (f : Action A → ℝ) :
    productMean x (fun a => c * f a) = c * productMean x f :=
  (FinDist.productD x).expect_mul_const c f

theorem productMean_update (x : ProductLaw A) (i : I) (d : FinDist (A i)) (f : Action A → ℝ) :
    productMean (Function.update x i d) f =
      d.expect (fun a => productMean (soloMove x i a) f) := by
  rw [productMean_eq_expect, FinDist.expect_productD_update]
  rfl

theorem productMean_cond (x : ProductLaw A) (i : I) (f : Action A → ℝ) :
    productMean x f = (x i).expect (fun a => productMean (soloMove x i a) f) := by
  have h := productMean_update x i (x i) f
  rwa [Function.update_eq_self] at h

theorem on_player (x : ProductLaw A) (j : I) (f : A j → ℝ) :
    productMean x (fun a => f (a j)) = (x j).expect f := by
  rw [productMean_cond x j]
  refine FinDist.expect_congr _ fun b => ?_
  refine (productMean_congr_support (soloMove x j b) fun a ha => ?_).trans
    (productMean_const _ (f b))
  exact congrArg f (pos_soloMove x j b ha)

theorem factor_draw (x : ProductLaw A) (J : Finset I) (f : ∀ j, A j → ℝ) :
    productMean x (fun a => ∏ j ∈ J, f j (a j)) = ∏ j ∈ J, (x j).expect (f j) := by
  let g : ∀ j, A j → ℝ := fun j d => if j ∈ J then f j d else 1
  calc productMean x (fun a => ∏ j ∈ J, f j (a j))
      = ∑ a : Action A, ∏ j : I, ((x j).pmf (a j) * g j (a j)) := by
          unfold productMean
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.prod_mul_distrib]
          have heq : (∏ j : I, g j (a j)) = ∏ j ∈ J, f j (a j) := by
            simpa only [Finset.univ_inter] using
              Finset.prod_ite_mem Finset.univ J (fun j => f j (a j))
          rw [heq]
    _ = ∏ j : I, (x j).expect (g j) := by
          rw [← Fintype.piFinset_univ]
          exact (Finset.prod_univ_sum (fun _ => Finset.univ)
            (fun j d => (x j).pmf d * g j d)).symm
    _ = ∏ j : I, if j ∈ J then (x j).expect (f j) else 1 := by
          refine Finset.prod_congr rfl fun j _ => ?_
          by_cases hj : j ∈ J
          · simp [g, hj, FinDist.expect]
          · simpa [g, hj] using (x j).expect_const (1 : ℝ)
    _ = ∏ j ∈ J, (x j).expect (f j) := by
          rw [Finset.prod_ite_mem, Finset.univ_inter]

end ProductCalculus

/-! ## 2. Deterministic Public-History Monitor (`Monitor`) and Unilateral Deviation -/

/-- A profile `τ` is a unilateral behavioral deviation by player `i` from `σ` if all other
players `j ≠ i` retain their strategy `σ j`. -/
def AbsDeviation {I : Type} {A : I → Type} [∀ i, Fintype (A i)]
    (σ τ : AbsProfile A) (i : I) : Prop :=
  ∀ j : I, j ≠ i → τ j = σ j

theorem absDeviation_after {I : Type} {A : I → Type} [∀ i, Fintype (A i)]
    {σ τ : AbsProfile A} {i : I} (h : AbsDeviation σ τ i) (a : Action A) :
    AbsDeviation (absAfter σ a) (absAfter τ a) i :=
  fun j hj => by unfold absAfter; rw [h j hj]

theorem soloMove_absDeviation {I : Type} {A : I → Type} [∀ i, Fintype (A i)]
    {σ τ : AbsProfile A} {i : I} (h : AbsDeviation σ τ i) (d : A i) :
    soloMove (absRow τ) i d = soloMove (absRow σ) i d := by
  funext j
  by_cases hj : j = i
  · subst hj; simp [soloMove]
  · simp [soloMove, absRow, Function.update_of_ne hj, h j hj]

/-- Deterministic public-state monitor prescribing a `ProductLaw A` at each state `q : Q` and
either advancing to a new state `.inl t` or handing off permanently to `.inr σ`. -/
structure Monitor {I : Type} (A : I → Type) [∀ i, Fintype (A i)] (Q : Type) where
  /-- Current-date product mixed action prescribed at state `q`. -/
  prescribe : Q → ProductLaw A
  /-- Transition on observing realized action `a`: next state `Q` or continuation `AbsProfile A`. -/
  advance : Q → Action A → Q ⊕ AbsProfile A

namespace Monitor

variable {I : Type} {A : I → Type} [∀ i, Fintype (A i)] {Q : Type}

/-- Evaluate monitor `D` along a chronological action list. -/
noncomputable def read (D : Monitor A Q) (i : I) : Q → List (Action A) → FinDist (A i)
  | q, [] => D.prescribe q i
  | q, a :: h =>
    match D.advance q a with
    | .inl t => read D i t h
    | .inr σ => σ i h.reverse

/-- Realize monitor `D` from initial state `q` as a reverse-chronological `AbsProfile A`. -/
noncomputable def use (D : Monitor A Q) (q : Q) : AbsProfile A :=
  fun i h => D.read i q h.reverse

theorem start (D : Monitor A Q) (q : Q) :
    absRow (D.use q) = D.prescribe q := by
  funext i
  simp [absRow, use, read]

theorem more (D : Monitor A Q) {q t : Q} {a : Action A} (e : D.advance q a = .inl t) :
    absAfter (D.use q) a = D.use t := by
  funext i h
  simp [absAfter, use, read, e]

theorem stop (D : Monitor A Q) {q : Q} {τ : AbsProfile A} {a : Action A}
    (e : D.advance q a = .inr τ) :
    absAfter (D.use q) a = τ := by
  funext i h
  simp [absAfter, use, read, e, List.reverse_reverse]

end Monitor

/-! ## 3. Adaptive Piecewise-Exponential Potential (`Adaptive`) -/

namespace Adaptive

/-- Adaptive discount odds `u(s) = α * min(1, exp(β s))`. -/
noncomputable def odds (α β s : ℝ) : ℝ :=
  α * min 1 (Real.exp (β * s))

/-- Primitive potential `V(s) = (α / β) * (exp(β s) if s ≤ 0 else 1 + β s)`. -/
noncomputable def V (α β s : ℝ) : ℝ :=
  (α / β) * (if s ≤ 0 then Real.exp (β * s) else 1 + β * s)

theorem init (α β : ℝ) : V α β 0 = α / β := by
  simp [V]

theorem odds_pos {α : ℝ} (pa : 0 < α) (β s : ℝ) : 0 < odds α β s :=
  mul_pos pa (lt_min one_pos (Real.exp_pos _))

theorem odds_le {α : ℝ} (pa : 0 < α) (β s : ℝ) : odds α β s ≤ α :=
  mul_le_of_le_one_right pa.le (min_le_left _ _)

theorem V_pos {α β : ℝ} (pa : 0 < α) (pb : 0 < β) (s : ℝ) : 0 < V α β s := by
  unfold V
  split_ifs with h
  · exact mul_pos (div_pos pa pb) (Real.exp_pos _)
  · have hs : 0 < s := lt_of_not_ge h
    positivity

theorem linear_lb {α β : ℝ} (pa : 0 < α) (pb : 0 < β) (s : ℝ) :
    α / β + α * s ≤ V α β s := by
  have heq : α / β + α * s = (α / β) * (1 + β * s) := by field_simp [pb.ne']
  rw [heq, V]
  apply mul_le_mul_of_nonneg_left _ (div_pos pa pb).le
  split_ifs
  · linarith only [Real.add_one_le_exp (β * s)]
  · exact le_rfl

theorem exp_ub {α β : ℝ} (pa : 0 < α) (pb : 0 < β) (s : ℝ) :
    V α β s ≤ (α / β) * Real.exp (β * s) := by
  unfold V
  apply mul_le_mul_of_nonneg_left _ (div_pos pa pb).le
  split_ifs
  · exact le_rfl
  · linarith only [Real.add_one_le_exp (β * s)]

theorem remainder {β l : ℝ} (pb : 0 < β) (small : β ≤ 1) (step : |l| ≤ 2) :
    Real.exp (β * l) ≤ 1 + β * l + 2 * Real.exp 2 * β ^ 2 := by
  let t := β * l / 2
  have ht : |t| ≤ β := by
    unfold t
    rw [abs_div, abs_mul, abs_of_pos pb, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [mul_le_mul_of_nonneg_left step pb.le]
  have a := Real.abs_exp_sub_one_sub_id_le (ht.trans small)
  have sq : t ^ 2 ≤ β ^ 2 := sq_le_sq.mpr (ht.trans (le_abs_self _))
  have b : (Real.exp t) ^ 2 ≤ (1 + t + t ^ 2) ^ 2 :=
    pow_le_pow_left₀ (Real.exp_pos _).le (by linarith only [(abs_le.mp a).2]) _
  have z : Real.exp (β * l) = Real.exp t ^ 2 := by
    rw [pow_two, ← Real.exp_add, show t + t = β * l by unfold t; ring]
  rw [z, show β * l = t + t by unfold t; ring]
  have h1 : t ≤ 1 := (le_abs_self _).trans (ht.trans small)
  have h2 : t ^ 2 ≤ 1 := sq.trans (by nlinarith)
  linarith only [b, mul_le_mul_of_nonneg_right h1 (sq_nonneg t),
    mul_le_mul_of_nonneg_right h2 (sq_nonneg t), sq,
    mul_le_mul_of_nonneg_right (Real.add_one_le_exp 2) (sq_nonneg β)]

theorem increment {α β l : ℝ} (pa : 0 < α) (pb : 0 < β) (small : β ≤ 1)
    (step : |l| ≤ 2) (s : ℝ) :
    V α β (s + l) - V α β s ≤ odds α β s * l + 2 * Real.exp 2 * β * odds α β s := by
  rcases le_or_gt s 0 with neg | pos
  · have lim := exp_ub pa pb (s + l)
    rw [mul_add, Real.exp_add] at lim
    have h : Real.exp (β * s) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos pb.le neg)
    have b := mul_le_mul_of_nonneg_left (remainder pb small step)
      (mul_nonneg (div_pos pa pb).le (Real.exp_pos (β * s)).le)
    have e : V α β s = (α / β) * Real.exp (β * s) := by rw [V, ite_eq_left neg]
    rw [odds, min_eq_right h, e]
    field_simp [pb.ne'] at lim b ⊢
    linarith only [lim, mul_le_mul_of_nonneg_left b (mul_pos pa (Real.exp_pos (s * β))).le]
  · have h : 1 ≤ Real.exp (β * s) := Real.one_le_exp_iff.mpr (mul_pos pb pos).le
    rw [odds, min_eq_left h, mul_one, V, V, ite_eq_right pos.not_ge]
    split_ifs with n
    · have low : |s + l| ≤ 2 :=
        abs_le.mpr ⟨by linarith only [(abs_le.mp step).1, pos], by linarith⟩
      have t := remainder pb small low
      field_simp [pb.ne']
      linarith only [t]
    · field_simp [pb.ne']
      nlinarith only [mul_nonneg (Real.exp_pos 2).le (sq_nonneg β)]

end Adaptive

/-! ## 4. `AbsGame` Operators, Scaling, `toStochasticGame`, and `RealBound` -/

namespace AbsGame

section Operators

variable {I : Type} [Fintype I] {A : I → Type} [∀ i, Fintype (A i)]
variable (G : AbsGame A)

/-- Payoff normalization predicate (`|g|, |r| ≤ 1 / 2`). -/
structure Normalized : Prop where
  /-- Live payoffs bounded by `1 / 2`. -/
  live : ∀ (a : Action A) (i : I), |G.g a i| ≤ 1 / 2
  /-- Absorbing payoffs bounded by `1 / 2`. -/
  stop : ∀ (a : Action A) (i : I), |G.r a i| ≤ 1 / 2

theorem payoff_half (norm : G.Normalized) (i : I) (σ : AbsProfile A)
    (ω : Draws.Ω A) (n : ℕ) :
    |G.payoff i σ ω n| ≤ 1 / 2 := by
  induction n generalizing σ ω with
  | zero => rw [payoff]; exact norm.live _ _
  | succ n ih =>
    rw [payoff]
    split
    · exact ih _ _
    · exact norm.stop _ _

/-- Expected live stage payoff under product mix `x`. -/
noncomputable def live (x : ProductLaw A) (i : I) : ℝ :=
  productMean x (fun a => G.g a i)

/-- Hazard-weighted absorbing payoff under product mix `x`. -/
noncomputable def paid (x : ProductLaw A) (i : I) : ℝ :=
  productMean x (fun a => G.p a * G.r a i)

/-- One-step absorption probability under product mix `x`. -/
noncomputable def q (x : ProductLaw A) : ℝ :=
  productMean x G.p

/-- Absorbing score `E_x[p(a) * (r_i(a) - v)]`. -/
noncomputable def score (x : ProductLaw A) (i : I) (v : ℝ) : ℝ :=
  productMean x (fun a => G.p a * (G.r a i - v))

theorem q_nonneg (x : ProductLaw A) : 0 ≤ G.q x :=
  Finset.sum_nonneg fun a _ =>
    mul_nonneg ((FinDist.productD x).nonneg a) (G.prob a).1

theorem score_eq (x : ProductLaw A) (i : I) (v : ℝ) :
    G.score x i v = G.paid x i - G.q x * v := by
  unfold score paid q
  have hfn : (fun a => G.p a * (G.r a i - v)) =
      fun a => G.p a * G.r a i - v * G.p a := by funext a; ring
  rw [hfn, productMean_sub, productMean_mul_const, mul_comm]

theorem live_bound (x : ProductLaw A) (i : I) (norm : G.Normalized) :
    |G.live x i| ≤ 1 / 2 :=
  (FinDist.productD x).abs_expect_le fun a => norm.live a i

/-- One-step signed continuation operator `E_{σ[]}[p(a) (z r_i(a)) + (1 - p(a)) w(a)]`. -/
noncomputable def combine (σ : AbsProfile A) (i : I) (z : ℝ) (w : Action A → ℝ) : ℝ :=
  productMean (absRow σ) (fun a => G.p a * (z * G.r a i) + (1 - G.p a) * w a)

/-- Cumulative expected payoff over the first `n` dates (`0, …, n - 1`). -/
noncomputable def total (σ : AbsProfile A) (i : I) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, G.stage i σ k

theorem total_succ (σ : AbsProfile A) (i : I) (n : ℕ) :
    G.total σ i (n + 1) =
      productMean (absRow σ) (fun a =>
        G.g a i + (n : ℝ) * (G.p a * G.r a i) +
          (1 - G.p a) * G.total (absAfter σ a) i n) := by
  unfold total
  rw [Finset.sum_range_succ']
  simp only [stage]
  unfold productMean absRow
  have hswap : (∑ k ∈ Finset.range n, ∑ a : Action A,
      (∏ j : I, (σ j []).pmf (a j)) *
        ((1 - G.p a) * G.stage i (absAfter σ a) k + G.p a * G.r a i)) =
      ∑ a : Action A, (∏ j : I, (σ j []).pmf (a j)) *
        ((n : ℝ) * (G.p a * G.r a i) +
          (1 - G.p a) * ∑ k ∈ Finset.range n, G.stage i (absAfter σ a) k) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  rw [hswap, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => by dsimp only; ring

/-- Truncated expected post-absorption receipt accumulated strictly before date `n`. -/
noncomputable def byDate (f : Action A → ℝ) : AbsProfile A → ℕ → ℝ
  | _, 0 => 0
  | σ, n + 1 =>
    productMean (absRow σ) (fun a => G.p a * f a + (1 - G.p a) * byDate f (absAfter σ a) n)

/-! ### Payoff Scaling (`scale`, `normalize`, `unscale_attains`) -/

/-- Rescale payoffs by `c : ℝ` while keeping actions and absorption probabilities unchanged. -/
def scale (c : ℝ) : AbsGame A where
  g a i := c * G.g a i
  p := G.p
  r a i := c * G.r a i
  prob := G.prob

theorem normalize : ∃ c : ℝ, 0 < c ∧ (G.scale c).Normalized := by
  have hnn : 0 ≤ G.budget := G.budget_nonneg
  let c : ℝ := 1 / (2 * (G.budget + 1))
  have pc : 0 < c := by unfold c; positivity
  have hsmall {v : ℝ} (hv : |v| ≤ G.budget) : |c * v| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_pos pc]
    unfold c
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [hv]
  refine ⟨c, pc, ⟨fun a i => hsmall ?_, fun a i => hsmall ?_⟩⟩
  · exact (le_add_of_nonneg_right (abs_nonneg _)).trans (G.budget_bound a i)
  · exact (le_add_of_nonneg_left (abs_nonneg _)).trans (G.budget_bound a i)

theorem scale_payoff (c : ℝ) (i : I) (ρ : AbsProfile A) (ω : Draws.Ω A) (n : ℕ) :
    (G.scale c).payoff i ρ ω n = c * G.payoff i ρ ω n := by
  induction n generalizing ρ ω with
  | zero => rfl
  | succ n ih =>
    rw [payoff, payoff, show (G.scale c).draw ρ ω = G.draw ρ ω from rfl]
    split
    · exact ih _ _
    · rfl

theorem scale_average (c : ℝ) (i : I) (ρ : AbsProfile A) (ω : Draws.Ω A) (T : ℕ) :
    (G.scale c).average i ρ ω T = c * G.average i ρ ω T := by
  simp only [average, G.scale_payoff, ← Finset.mul_sum, mul_div_assoc]

theorem scale_expected (c : ℝ) (i : I) (ρ : AbsProfile A) (T : ℕ) :
    (G.scale c).expected i ρ T = c * G.expected i ρ T := by
  simp only [expected, G.scale_average, integral_const_mul]

theorem scale_limits {c : ℝ} (pc : 0 < c) (i : I) (ρ : AbsProfile A) (ω : Draws.Ω A) :
    liminf ((G.scale c).average i ρ ω) atTop = c * liminf (G.average i ρ ω) atTop ∧
    limsup ((G.scale c).average i ρ ω) atTop = c * limsup (G.average i ρ ω) atTop := by
  let e := OrderIso.mulLeft₀ c pc
  have heq : (G.scale c).average i ρ ω = fun t => e (G.average i ρ ω t) :=
    funext fun t => G.scale_average c i ρ ω t
  obtain ⟨lo, hi⟩ := Cesaro.bounds (G.payoff_bound i ρ ω)
  have haux : IsBoundedUnder (· ≥ ·) atTop ((G.scale c).average i ρ ω) ∧
      IsBoundedUnder (· ≤ ·) atTop ((G.scale c).average i ρ ω) :=
    Cesaro.bounds ((G.scale c).payoff_bound i ρ ω)
  have hlo_eq : IsBoundedUnder (· ≥ ·) atTop (G.average i ρ ω) := lo
  have hhi_eq : IsBoundedUnder (· ≤ ·) atTop (G.average i ρ ω) := hi
  rw [heq] at haux ⊢
  exact ⟨(e.liminf_apply (u := G.average i ρ ω) hlo_eq hhi_eq.isCoboundedUnder_ge
      haux.1 haux.2.isCoboundedUnder_ge).symm,
    (e.limsup_apply (u := G.average i ρ ω) hhi_eq hlo_eq.isCoboundedUnder_le
      haux.2 haux.1.isCoboundedUnder_le).symm⟩

theorem scale_lower {c : ℝ} (pc : 0 < c) (i : I) (ρ : AbsProfile A) :
    (G.scale c).lower i ρ = c * G.lower i ρ := by
  unfold lower
  simp_rw [fun ω => (G.scale_limits pc i ρ ω).1, integral_const_mul]

theorem scale_upper {c : ℝ} (pc : 0 < c) (i : I) (ρ : AbsProfile A) :
    (G.scale c).upper i ρ = c * G.upper i ρ := by
  unfold upper
  simp_rw [fun ω => (G.scale_limits pc i ρ ω).2, integral_const_mul]

theorem unscale_attains {c : ℝ} (pc : 0 < c) {w : I → ℝ} {ε δ : ℝ} (htiny : δ ≤ c * ε)
    {ρ : AbsProfile A} (h : (G.scale c).Attains w δ ρ) :
    G.Attains (fun i => w i / c) ε ρ := by
  obtain ⟨T₀, hT₀, hok⟩ := h
  refine ⟨T₀, hT₀, fun i τ T hT => ?_⟩
  have a := hok i τ T hT
  rw [G.scale_expected, G.scale_expected, G.scale_lower pc, G.scale_upper pc] at a
  have heq := mul_div_cancel₀ (w i) pc.ne'
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    apply le_of_mul_le_mul_left _ pc <;> linarith only [a, htiny, heq]

/-! ### Canonical Embedding into `Uniform.MathEconLib991.Game` -/

/-- State-independent action family over `Draws.AbsState A`. -/
abbrev StochActions (A : I → Type) : Draws.AbsState A → I → Type :=
  fun _ => A

instance instNonemptyStochActions [∀ i, Nonempty (A i)]
    (s : Draws.AbsState A) (i : I) : Nonempty (StochActions A s i) :=
  inferInstanceAs (Nonempty (A i))

/-- Embed `G : AbsGame A` as a finite stochastic game in `Uniform.MathEconLib991.Game` with
unique live state `none : Draws.AbsState A` and absorbing states `some d`. -/
noncomputable def toStochasticGame : Game (StochActions A) where
  stageGame
    | none => ⟨fun i a => G.g a i⟩
    | some d => ⟨fun i _ => G.r d i⟩
  transition
    | none, a => G.transition a
    | some d, _ => FinDist.pure (some d)

theorem isAbsorbingGame_toStochasticGame :
    IsAbsorbingGame G.toStochasticGame (none : Draws.AbsState A) where
  absorbing_of_ne s hs _ := by
    cases s with
    | none => exact absurd rfl hs
    | some _ => rfl
  payoff_const_of_ne s hs _ _ _ := by
    cases s with
    | none => exact absurd rfl hs
    | some _ => rfl

@[simp]
theorem toStochasticGame_stayProb (a : Action A) :
    stayProb G.toStochasticGame none a = 1 - G.p a :=
  rfl

@[simp]
theorem toStochasticGame_exitProb (a : Action A) :
    exitProb G.toStochasticGame none a = G.p a := by
  simp [exitProb, stayProb, toStochasticGame, transition]

@[simp]
theorem toStochasticGame_absorbingPayoff [∀ i, Nonempty (A i)] (d : Action A) (i : I) :
    absorbingPayoff G.toStochasticGame (some d) i = G.r d i :=
  rfl

@[simp]
theorem toStochasticGame_exitReward [∀ i, Nonempty (A i)] (i : I) (a : Action A) :
    exitReward G.toStochasticGame none i a = G.p a * G.r a i := by
  unfold exitReward
  rw [Finset.sum_eq_single (some a)]
  · simp [toStochasticGame, transition, absorbingPayoff]
  · intro s hs hne
    cases s with
    | none => exact absurd (Finset.notMem_erase none Finset.univ) (fun h => h hs)
    | some b =>
      have hba : b ≠ a := fun h => hne (congrArg some h)
      simp [toStochasticGame, transition, hba]
  · intro hnot
    exact absurd (Finset.mem_erase.mpr ⟨by simp, Finset.mem_univ (some a)⟩) hnot

@[simp]
theorem toStochasticGame_liveMean (x : ProductLaw A) (i : I) :
    liveMean G.toStochasticGame none x i = G.live x i :=
  rfl

@[simp]
theorem toStochasticGame_hazard (x : ProductLaw A) :
    hazard G.toStochasticGame none x = G.q x := by
  unfold hazard q productMean FinDist.expect
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [G.toStochasticGame_exitProb]
  rfl

@[simp]
theorem toStochasticGame_soloLiveMean (x : ProductLaw A) (i : I) (d : A i) :
    soloLiveMean G.toStochasticGame none x i d = G.live (soloMove x i d) i := by
  unfold soloLiveMean liveMean soloRow live productMean soloMove
  congr 1

@[simp]
theorem toStochasticGame_soloScore [∀ i, Nonempty (A i)]
    (x : ProductLaw A) (i : I) (d : A i) (z : ℝ) :
    soloScore G.toStochasticGame none x i d z = G.score (soloMove x i d) i z := by
  unfold soloScore score productMean FinDist.expect FinDist.productD
  have hrow : soloRow (A := StochActions A) (s₀ := none) x i d = soloMove x i d := by
    unfold soloRow soloMove
    congr 2
  rw [hrow]
  refine Finset.sum_congr rfl fun a _ => ?_
  dsimp only
  rw [G.toStochasticGame_exitReward, G.toStochasticGame_exitProb]
  ring

theorem scale_hasUpperMinmax [∀ i, Nonempty (A i)] {c : ℝ} (pc : 0 < c) {i : I} {ℓi : ℝ}
    (h : HasUpperMinmax G.toStochasticGame none i ℓi) :
    HasUpperMinmax (G.scale c).toStochasticGame none i (c * ℓi) := by
  intro η hη
  obtain ⟨u₀, hu₀, hup⟩ := h (η / c) (div_pos hη pc)
  refine ⟨u₀, hu₀, fun u hu0 hule => ?_⟩
  obtain ⟨x, hx⟩ := hup u hu0 hule
  refine ⟨x, fun d => ?_⟩
  have hxd := hx d
  rw [G.toStochasticGame_soloScore, G.toStochasticGame_soloLiveMean] at hxd
  rw [(G.scale c).toStochasticGame_soloScore, (G.scale c).toStochasticGame_soloLiveMean]
  have hsc : (G.scale c).score (soloMove x i d) i (c * ℓi + η / 2) =
      c * G.score (soloMove x i d) i (ℓi + (η / c) / 2) := by
    unfold score scale productMean
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    field_simp [pc.ne']
  have hlv : (G.scale c).live (soloMove x i d) i = c * G.live (soloMove x i d) i := by
    unfold live scale productMean
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => by ring
  rw [hsc, hlv]
  have hmul := mul_le_mul_of_nonneg_left hxd pc.le
  have h1 : c * (u * (G.live (soloMove x i d) i - (ℓi + η / c / 2))) =
      u * (c * G.live (soloMove x i d) i - (c * ℓi + η / 2)) := by
    field_simp [pc.ne']
  have h2 : c * (-(η / c / 4) * u) = -(η / 4) * u := by
    field_simp [pc.ne']
  linarith

theorem scale_hasLowerMinmax [∀ i, Nonempty (A i)] {c : ℝ} (pc : 0 < c) {i : I} {ℓi : ℝ}
    (h : HasLowerMinmax G.toStochasticGame none i ℓi) :
    HasLowerMinmax (G.scale c).toStochasticGame none i (c * ℓi) := by
  intro z hz
  obtain ⟨u₀, hu₀, hlo⟩ := h (z / c) ((div_lt_iff₀ pc).mpr (by linarith))
  refine ⟨u₀, hu₀, fun u hu0 hule x => ?_⟩
  obtain ⟨d, hd⟩ := hlo u hu0 hule x
  refine ⟨d, ?_⟩
  rw [G.toStochasticGame_soloScore, G.toStochasticGame_soloLiveMean] at hd
  rw [(G.scale c).toStochasticGame_soloScore, (G.scale c).toStochasticGame_soloLiveMean]
  have hsc : (G.scale c).score (soloMove x i d) i z =
      c * G.score (soloMove x i d) i (z / c) := by
    unfold score scale productMean
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => by field_simp [pc.ne']
  have hlv : (G.scale c).live (soloMove x i d) i = c * G.live (soloMove x i d) i := by
    unfold live scale productMean
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => by ring
  rw [hsc, hlv]
  have hmul := mul_le_mul_of_nonneg_left hd pc.le
  have h1 : c * (u * (G.live (soloMove x i d) i - z / c)) =
      u * (c * G.live (soloMove x i d) i - z) := by
    field_simp [pc.ne']
  linarith

/-- Upper and lower limiting discounted minmax pair on `G.toStochasticGame` at `none`. -/
def HasMinmaxPair [∀ i, Nonempty (A i)] (ℓ : I → ℝ) : Prop :=
  ∀ i : I, HasUpperMinmax G.toStochasticGame none i (ℓ i) ∧
    HasLowerMinmax G.toStochasticGame none i (ℓ i)

theorem hasMinmaxPair_of_hasLimitingMinmax [∀ i, Nonempty (A i)] {ℓ : I → ℝ}
    (hl : HasLimitingMinmax G.toStochasticGame none ℓ) :
    G.HasMinmaxPair ℓ :=
  fun i => (hl i).2

theorem scale_hasMinmaxPair [∀ i, Nonempty (A i)] {c : ℝ} (pc : 0 < c) {ℓ : I → ℝ}
    (hl : G.HasMinmaxPair ℓ) :
    (G.scale c).HasMinmaxPair (fun i => c * ℓ i) :=
  fun i => ⟨G.scale_hasUpperMinmax pc (hl i).1, G.scale_hasLowerMinmax pc (hl i).2⟩

theorem minmax_abs_le_half [∀ i, Nonempty (A i)] (norm : G.Normalized)
    {ℓ : I → ℝ} (hl : G.HasMinmaxPair ℓ) (i : I) :
    |ℓ i| ≤ 1 / 2 := by
  rw [abs_le]
  constructor
  · apply le_of_forall_pos_lt_add
    intro δ hδ
    obtain ⟨u₀, hu₀, hup⟩ := (hl i).1 δ hδ
    obtain ⟨x, hx⟩ := hup u₀ hu₀ le_rfl
    let d : A i := Classical.arbitrary (A i)
    let y := soloMove x i d
    have hxd := hx d
    rw [G.toStochasticGame_soloScore, G.toStochasticGame_soloLiveMean, G.score_eq] at hxd
    have hpaid : -(1 / 2) * G.q y ≤ G.paid y i := by
      unfold paid q productMean
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ => ?_
      have hr := (abs_le.mp (norm.stop a i)).1
      have hp := (G.prob a).1
      have hm : 0 ≤ ∏ j : I, (y j).pmf (a j) := (FinDist.productD y).nonneg a
      have hmp : 0 ≤ (∏ j : I, (y j).pmf (a j)) * G.p a := mul_nonneg hm hp
      dsimp only
      nlinarith
    have hlv : -(1 / 2) ≤ G.live y i := (abs_le.mp (G.live_bound y i norm)).1
    have hqu : 0 < G.q y + u₀ := add_pos_of_nonneg_of_pos (G.q_nonneg y) hu₀
    have hcomb : (G.q y + u₀) * (-(1 / 2)) < (G.q y + u₀) * (ℓ i + δ / 2) := by
      nlinarith [mul_pos hδ hu₀]
    have hle : -(1 / 2) < ℓ i + δ / 2 := lt_of_mul_lt_mul_left hcomb hqu.le
    linarith
  · apply le_of_forall_pos_le_add
    intro δ hδ
    obtain ⟨u₀, hu₀, hlo⟩ := (hl i).2 (ℓ i - δ) (by linarith)
    let x0 : ProductLaw A := fun j => FinDist.pure (Classical.arbitrary (A j))
    obtain ⟨d, hd⟩ := hlo u₀ hu₀.le le_rfl x0
    let y := soloMove x0 i d
    rw [G.toStochasticGame_soloScore, G.toStochasticGame_soloLiveMean, G.score_eq] at hd
    have hpaid : G.paid y i ≤ (1 / 2) * G.q y := by
      unfold paid q productMean
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ => ?_
      have hr := (abs_le.mp (norm.stop a i)).2
      have hp := (G.prob a).1
      have hm : 0 ≤ ∏ j : I, (y j).pmf (a j) := (FinDist.productD y).nonneg a
      have hmp : 0 ≤ (∏ j : I, (y j).pmf (a j)) * G.p a := mul_nonneg hm hp
      dsimp only
      nlinarith
    have hlv : G.live y i ≤ 1 / 2 := (abs_le.mp (G.live_bound y i norm)).2
    have hqu : 0 < G.q y + u₀ := add_pos_of_nonneg_of_pos (G.q_nonneg y) hu₀
    have hcomb : (G.q y + u₀) * (ℓ i - δ) ≤ (1 / 2) * (G.q y + u₀) := by nlinarith
    have hle : ℓ i - δ ≤ 1 / 2 := le_of_mul_le_mul_left (by linarith) hqu
    linarith

/-! ### Direct Pathwise `RealBound` & `RealControls.sums` -/

/-- Simultaneous finite-horizon total bound and expected realized Cesàro `liminf` bound. -/
structure RealBound (σ : AbsProfile A) (i : I) (z v C : ℝ) : Prop where
  /-- Finite-horizon expected total comparison for all `n : ℕ`. -/
  sums : ∀ n : ℕ, (n : ℝ) * v - C ≤ z * G.total σ i n
  /-- Expected pathwise Cesàro `liminf` comparison on `Draws.Ω A`. -/
  tail : v ≤ G.tailExpect i z σ

theorem RealBound.enlarge {G : AbsGame A} {σ : AbsProfile A} {i : I} {z v C C' : ℝ}
    (g : G.RealBound σ i z v C) (h : C ≤ C') :
    G.RealBound σ i z v C' :=
  ⟨fun n => (sub_le_sub_left h _).trans (g.sums n), g.tail⟩

theorem RealBound.lower {G : AbsGame A} {σ : AbsProfile A} {i : I} {z v u C : ℝ}
    (g : G.RealBound σ i z v C) (h : u ≤ v) :
    G.RealBound σ i z u C :=
  ⟨fun n => (sub_le_sub_right (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n)) C).trans
      (g.sums n),
    h.trans g.tail⟩

theorem real_step (norm : G.Normalized) {σ : AbsProfile A} {i : I} {z v C : ℝ}
    (hz : |z| = 1) (pC : 0 ≤ C) (small : v ≤ 1 / 2) (w : Action A → ℝ)
    (hle : v ≤ G.combine σ i z w)
    (nextG : ∀ a, 0 < (FinDist.productD (absRow σ)).pmf a →
      G.RealBound (absAfter σ a) i z (w a) C) :
    G.RealBound σ i z v (C + 1) := by
  refine ⟨?_, ?_⟩
  · rintro (_ | n)
    · simp only [total, Finset.range_zero, Finset.sum_empty, Nat.cast_zero, zero_mul, mul_zero]
      linarith
    · have pn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
      rw [G.total_succ, ← productMean_mul_const, Nat.cast_succ]
      have haux : ((n : ℝ) + 1) * v - (C + 1) ≤ (n : ℝ) * G.combine σ i z w - C - 1 / 2 := by
        linarith only [small, mul_le_mul_of_nonneg_left hle pn]
      refine haux.trans ?_
      unfold combine
      rw [← productMean_mul_const, ← productMean_const (absRow σ) C,
        ← productMean_const (absRow σ) (1 / 2), ← productMean_sub, ← productMean_sub]
      refine productMean_mono_support (absRow σ) fun a ha => ?_
      have hrew : |z * G.g a i| ≤ 1 / 2 := by rw [abs_mul, hz, one_mul]; exact norm.live a i
      have hb := mul_le_mul_of_nonneg_left ((nextG a ha).sums n) (sub_nonneg.mpr (G.prob a).2)
      have hlin : (n : ℝ) * (G.p a * (z * G.r a i) + (1 - G.p a) * w a) - C - 1 / 2 ≤
          z * (G.g a i + (n : ℝ) * (G.p a * G.r a i) +
            (1 - G.p a) * G.total (absAfter σ a) i n) := by
        have hb' : (1 - G.p a) * ((n : ℝ) * w a - C) ≤
            (1 - G.p a) * (z * G.total (absAfter σ a) i n) := hb
        have heq : (1 - G.p a) * (z * G.total (absAfter σ a) i n) =
            z * ((1 - G.p a) * G.total (absAfter σ a) i n) := by ring
        rw [heq] at hb'
        linarith only [hb', (abs_le.mp hrew).1, mul_nonneg (G.prob a).1 pC]
      exact hlin
  · refine hle.trans (le_trans ?_ (G.tailExpect_step i hz σ))
    unfold combine
    refine productMean_mono_support (absRow σ) fun a ha => ?_
    have ht := mul_le_mul_of_nonneg_left (nextG a ha).tail (sub_nonneg.mpr (G.prob a).2)
    linarith

theorem RealBound.crude (norm : G.Normalized) {σ : AbsProfile A} {i : I} {z v C : ℝ}
    (hz : |z| = 1) (pC : 0 ≤ C) (low : v ≤ -(1 / 2)) :
    G.RealBound σ i z v C := by
  constructor
  · intro n
    have heach (t : ℕ) : |G.stage i σ t| ≤ 1 / 2 := by
      rw [← G.stage_mean]
      refine abs_integral_le_integral_abs.trans ?_
      simpa using integral_mono (G.payoff_integrable i σ t).abs
        (integrable_const (1 / 2 : ℝ)) fun ω => G.payoff_half norm i σ ω t
    have h : |z * G.total σ i n| ≤ (n : ℝ) * (1 / 2) := by
      rw [abs_mul, hz, one_mul]
      unfold total
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using
        Finset.sum_le_sum (s := Finset.range n) fun t _ => heach t
    linarith only [pC, (abs_le.mp h).1, mul_le_mul_of_nonneg_left low (Nat.cast_nonneg n)]
  · have hbd (ω : Draws.Ω A) : v ≤ G.tailValue i z σ ω := by
      refine low.trans (abs_le.mp (Cesaro.lower_bound ?_)).1
      intro n
      rw [abs_mul, hz, one_mul]
      exact G.payoff_half norm i σ ω n
    unfold tailExpect
    simpa using integral_mono (integrable_const v) (G.tail_integrable i hz σ) hbd

theorem attains_of_bounds {σ : AbsProfile A} {w : I → ℝ} {ε C : ℝ} (he : 0 < ε)
    (lo : ∀ i : I, G.RealBound σ i 1 (w i - ε / 2) C)
    (hi : ∀ (i : I) (τ : AbsProfile A), AbsDeviation σ τ i →
      G.RealBound τ i (-1) (-(w i + ε / 2)) C) :
    G.Attains w ε σ := by
  have hp : 0 < ε / 2 := half_pos he
  have ht : Tendsto (fun n : ℕ => C / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((ht.eventually (ge_mem_nhds hp)).and (eventually_gt_atTop (0 : ℕ)))
  refine ⟨N, (hN N le_rfl).2, fun i τ n hn => ?_⟩
  let ρ := Function.update σ i τ
  have hd : AbsDeviation σ ρ i := fun j hj => Function.update_of_ne hj _ _
  have pn : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (hN n hn).2
  have hsm := (div_le_iff₀ pn).mp (hN n hn).1
  have hu := hi i ρ hd
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [G.finite_formula, le_div_iff₀ pn]
    have hs := (lo i).sums n
    unfold total at hs
    linarith only [hsm, hs]
  · change G.expected i ρ n ≤ w i + ε
    rw [G.finite_formula, div_le_iff₀ pn]
    have hs := hu.sums n
    unfold total at hs
    linarith only [hsm, hs]
  · rw [G.lower_eq_tailExpect]
    exact le_trans (by linarith only [he]) (lo i).tail
  · change G.upper i ρ ≤ w i + ε
    have ht' := hu.tail
    rw [G.neg_tailExpect] at ht'
    linarith only [he, ht']

/-- Local invariant relation controlling finite-horizon expected totals while monitoring is live. -/
def RealControls (i : I) (z C M : ℝ) (R : AbsProfile A → ℝ → ℝ → Prop) : Prop :=
  ∀ σ v b, R σ v b → |v| ≤ M ∧ 0 ≤ b ∧
    ∃ u d k : Action A → ℝ,
      v ≤ G.combine σ i z u ∧ 0 ≤ productMean (absRow σ) d ∧
      ∀ a, 0 < (FinDist.productD (absRow σ)).pmf a →
        |d a| ≤ M ∧ 0 ≤ k a ∧ v + d a + k a ≤ z * G.g a i + b ∧
        (G.RealBound (absAfter σ a) i z (u a) C ∨ R (absAfter σ a) (u a) (k a))

theorem RealControls.sums {i : I} {z C M : ℝ} {R : AbsProfile A → ℝ → ℝ → Prop}
    (h : G.RealControls i z C M R) (pC : 0 ≤ C)
    {σ : AbsProfile A} {v b : ℝ} (live : R σ v b) (n : ℕ) :
    (n : ℝ) * v - (C + b) ≤ z * G.total σ i n := by
  induction n generalizing σ v b with
  | zero =>
    simp only [total, Finset.range_zero, Finset.sum_empty, Nat.cast_zero, zero_mul, mul_zero]
    linarith only [pC, (h _ _ _ live).2.1]
  | succ n ih =>
    obtain ⟨-, _, u, d, k, step, shock, hs⟩ := h _ _ _ live
    rw [G.total_succ, ← productMean_mul_const, Nat.cast_succ]
    have haux : ((n : ℝ) + 1) * v - (C + b) ≤
        (n : ℝ) * G.combine σ i z u + productMean (absRow σ) d + (v - C - b) := by
      linarith only [shock, mul_le_mul_of_nonneg_left step (Nat.cast_nonneg n)]
    refine haux.trans ?_
    unfold combine
    rw [← productMean_mul_const, ← productMean_const (absRow σ) (v - C - b),
      ← productMean_add, ← productMean_add]
    refine productMean_mono_support (absRow σ) fun a ha => ?_
    obtain ⟨-, pk, now, fut⟩ := hs a ha
    have fut' : (n : ℝ) * u a - (C + k a) ≤ z * G.total (absAfter σ a) i n := by
      rcases fut with hstop | hcont
      · exact (hstop.enlarge (le_add_of_nonneg_right pk)).sums n
      · exact ih hcont
    have hb := mul_le_mul_of_nonneg_left fut' (sub_nonneg.mpr (G.prob a).2)
    have heq : (1 - G.p a) * (z * G.total (absAfter σ a) i n) =
        z * ((1 - G.p a) * G.total (absAfter σ a) i n) := by ring
    rw [heq] at hb
    linarith only [now, hb, mul_nonneg (G.prob a).1 (add_nonneg pC pk)]

/-! ## 5. Pathwise Adaptive-Odds Punishment (`Policy`, `Sanction`, `sanctions`) -/

/-- Adaptive-odds opponent policy holding player `i` below `z` with safety margin `η`. -/
structure Policy (i : I) (z η : ℝ) where
  /-- Maximum discount odds `α > 0`. -/
  α : ℝ
  /-- Exponential rate `β ∈ (0, 1]`. -/
  β : ℝ
  /-- Positivity of `α`. -/
  pos : 0 < α
  /-- Positivity of `β`. -/
  rate : 0 < β
  /-- Upper cap `β ≤ 1`. -/
  cap : β ≤ 1
  /-- Quadratic remainder slack `2 exp(2) β < η / 8`. -/
  small : 2 * Real.exp 2 * β < η / 8
  /-- Initial potential slack `α / β < η / 2`. -/
  initial : α / β < η / 2
  /-- Prescribed opponent mix as a function of running balance `s : ℝ`. -/
  mix : ℝ → ProductLaw A
  /-- Minmax margin at adaptive odds `Adaptive.odds α β s` against every pure reply `d : A i`. -/
  margin : ∀ (s : ℝ) (d : A i),
    let y := soloMove (mix s) i d
    let u := Adaptive.odds α β s
    G.score y i z + u * (G.live y i - z) ≤ -(η / 4) * u

theorem make_policy [∀ i, Nonempty (A i)] {i : I} {ℓi η : ℝ}
    (hup : HasUpperMinmax G.toStochasticGame none i ℓi) (ph : 0 < η) :
    Nonempty (G.Policy i (ℓi + η / 2) η) := by
  let β : ℝ := η / (32 * Real.exp 2)
  have pb : 0 < β := by unfold β; positivity
  obtain ⟨u₀, hu₀, hmin⟩ := hup η ph
  let α : ℝ := min u₀ (β * (η / 4))
  have pa : 0 < α := lt_min hu₀ (by positivity)
  have hcap_or : min β 1 ≤ 1 := min_le_right _ _
  let β' : ℝ := min β 1
  have pb' : 0 < β' := lt_min pb zero_lt_one
  let α' : ℝ := min u₀ (β' * (η / 4))
  have pa' : 0 < α' := lt_min hu₀ (by positivity)
  choose mix hmix using fun s : ℝ =>
    hmin (Adaptive.odds α' β' s) (Adaptive.odds_pos pa' β' s)
      ((Adaptive.odds_le pa' β' s).trans (min_le_left _ _))
  refine ⟨⟨α', β', pa', pb', hcap_or, ?_, ?_, mix, fun s d => ?_⟩⟩
  · have hle : β' ≤ β := min_le_left _ _
    have hlt : 2 * Real.exp 2 * β < η / 8 := by
      unfold β
      have hexp : (0 : ℝ) < Real.exp 2 := Real.exp_pos 2
      field_simp [hexp.ne']
      linarith
    nlinarith [Real.exp_pos 2]
  · rw [div_lt_iff₀ pb']
    refine lt_of_le_of_lt (min_le_right _ _) ?_
    nlinarith [mul_pos pb' ph]
  · have hd := hmix s d
    rwa [G.toStochasticGame_soloScore, G.toStochasticGame_soloLiveMean] at hd

namespace Policy

variable {G} {i : I} {z η : ℝ} (P : G.Policy i z η)

/-- Public-history monitor implementing `P`. -/
noncomputable def machine : Monitor A ℝ where
  prescribe s := P.mix s
  advance s a := .inl (s + (G.g a i - z))

theorem more (s : ℝ) (a : Action A) :
    absAfter (P.machine.use s) a = P.machine.use (s + (G.g a i - z)) :=
  Monitor.more _ rfl

theorem stage_drift (norm : G.Normalized) (bz : |z| ≤ 1) (s : ℝ)
    {τ : AbsProfile A} (dev : AbsDeviation (P.machine.use s) τ i) :
    productMean (absRow τ) (fun a =>
      G.p a * (G.r a i - z) +
        (Adaptive.V P.α P.β (s + (G.g a i - z)) - Adaptive.V P.α P.β s)) ≤
      -(η / 8) * Adaptive.odds P.α P.β s := by
  let u := Adaptive.odds P.α P.β s
  have pu : 0 < u := Adaptive.odds_pos P.pos _ _
  rw [productMean_cond (absRow τ) i]
  refine (absRow τ i).expect_le_const fun d => ?_
  rw [soloMove_absDeviation dev d, P.machine.start s]
  let y := soloMove (P.mix s) i d
  have hinc (a : Action A) :
      Adaptive.V P.α P.β (s + (G.g a i - z)) - Adaptive.V P.α P.β s ≤
        u * (G.g a i - z) + 2 * Real.exp 2 * P.β * u :=
    Adaptive.increment P.pos P.rate P.cap
      ((abs_sub _ _).trans ((add_le_add (norm.live a i) bz).trans (by norm_num))) s
  rw [productMean_add]
  change G.score y i z + productMean y (fun a =>
      Adaptive.V P.α P.β (s + (G.g a i - z)) - Adaptive.V P.α P.β s) ≤ _
  refine (add_le_add_right (productMean_mono y hinc) _).trans ?_
  rw [productMean_add, productMean_const, productMean_mul_const, productMean_sub,
    productMean_const]
  have hm := P.margin s d
  dsimp only [y, u] at hm ⊢
  change G.score y i z + (u * (G.live y i - z) + 2 * Real.exp 2 * P.β * u) ≤ -(η / 8) * u
  linarith only [hm, mul_le_mul_of_nonneg_right P.small.le pu.le]

/-- Expected stopped excess receipt plus frozen potential and accumulated odds. -/
noncomputable def stopped (s : ℝ) (τ : AbsProfile A) : ℕ → ℝ
  | 0 => Adaptive.V P.α P.β s
  | n + 1 =>
    productMean (absRow τ) (fun a =>
      let t := s + (G.g a i - z)
      G.p a * (G.r a i - z + Adaptive.V P.α P.β t) +
        (1 - G.p a) * stopped t (absAfter τ a) n +
        (η / 8) * Adaptive.odds P.α P.β s)

theorem stopped_bound (norm : G.Normalized) (bz : |z| ≤ 1)
    (n : ℕ) (s : ℝ) {τ : AbsProfile A} (dev : AbsDeviation (P.machine.use s) τ i) :
    P.stopped s τ n ≤ Adaptive.V P.α P.β s := by
  induction n generalizing s τ with
  | zero => rw [stopped]
  | succ n ih =>
    let f := fun a : Action A =>
      G.p a * (G.r a i - z) +
        (Adaptive.V P.α P.β (s + (G.g a i - z)) - Adaptive.V P.α P.β s)
    have he := P.stage_drift norm bz s dev
    rw [stopped]
    refine le_trans (b := productMean (absRow τ) (fun a =>
      f a + (Adaptive.V P.α P.β s + (η / 8) * Adaptive.odds P.α P.β s))) ?_ ?_
    · refine productMean_mono (absRow τ) fun a => ?_
      have hd : AbsDeviation (P.machine.use (s + (G.g a i - z))) (absAfter τ a) i := by
        rw [← P.more s a]
        exact absDeviation_after dev a
      have hle := mul_le_mul_of_nonneg_left (ih _ hd) (sub_nonneg.mpr (G.prob a).2)
      dsimp only [f]
      linarith only [hle]
    · rw [productMean_add, productMean_const]
      linarith only [he]

theorem receipt_le (ph : 0 ≤ η) (n : ℕ) (s : ℝ) (τ : AbsProfile A) :
    G.byDate (fun a => G.r a i - z) τ n ≤ P.stopped s τ n := by
  induction n generalizing s τ with
  | zero =>
    rw [byDate, stopped]
    exact (Adaptive.V_pos P.pos P.rate s).le
  | succ n ih =>
    rw [byDate, stopped]
    refine productMean_mono (absRow τ) fun a => ?_
    have pv := (Adaptive.V_pos P.pos P.rate (s + (G.g a i - z))).le
    have pu := (Adaptive.odds_pos P.pos P.β s).le
    have hmul := mul_le_mul_of_nonneg_left (ih (s + (G.g a i - z)) (absAfter τ a))
      (sub_nonneg.mpr (G.prob a).2)
    have hnn : 0 ≤ (η / 8) * Adaptive.odds P.α P.β s := by positivity
    dsimp only
    linarith only [mul_nonneg (G.prob a).1 pv, hnn, hmul]

/-- Multiplier converting accumulated odds into positive-balance visit counts. -/
noncomputable def multiplier : ℝ :=
  2 / ((η / 8) * P.α)

theorem live_count (ph : 0 < η) (s l : ℝ) (hl : l ≤ 2) :
    max 2 (s + l) ≤ max 2 s + P.multiplier * ((η / 8) * Adaptive.odds P.α P.β s) := by
  rcases le_or_gt 0 s with hs | hs
  · have he : 1 ≤ Real.exp (P.β * s) := Real.one_le_exp_iff.mpr (mul_nonneg P.rate.le hs)
    have pa := P.pos
    rw [Adaptive.odds, min_eq_left he, mul_one, multiplier,
      div_mul_cancel₀ _ (by positivity)]
    exact max_le (by linarith [le_max_left (2 : ℝ) s]) (by linarith [le_max_right (2 : ℝ) s])
  · have pa := P.pos
    have hb : 0 ≤ P.multiplier := by unfold multiplier; positivity
    exact (max_le (le_max_left _ _) ((show s + l ≤ 2 by linarith).trans (le_max_left _ _))).trans
      (le_add_of_nonneg_right
        (mul_nonneg hb (mul_nonneg (by positivity) (Adaptive.odds_pos pa _ _).le)))

theorem prefix_total (norm : G.Normalized) (bz : |z| ≤ 1) (ph : 0 < η)
    (n : ℕ) (s : ℝ) {τ : AbsProfile A} (dev : AbsDeviation (P.machine.use s) τ i) :
    G.total τ i n ≤ (n : ℝ) * (z + Adaptive.V P.α P.β s) +
      (max 2 s - s) + P.multiplier * (2 + P.stopped s τ n) := by
  have pa := P.pos
  have cm : 0 ≤ P.multiplier := by unfold multiplier; positivity
  induction n generalizing s τ with
  | zero =>
    simp only [total, Finset.range_zero, Finset.sum_empty, Nat.cast_zero, zero_mul,
      zero_add, stopped]
    exact add_nonneg (sub_nonneg.mpr (le_max_right _ _))
      (mul_nonneg cm (add_nonneg (by norm_num) (Adaptive.V_pos pa P.rate s).le))
  | succ n ih =>
    let f := fun a : Action A =>
      G.p a * (G.r a i - z) +
        (Adaptive.V P.α P.β (s + (G.g a i - z)) - Adaptive.V P.α P.β s)
    have he : productMean (absRow τ) f ≤ 0 := (P.stage_drift norm bz s dev).trans
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Adaptive.odds_pos pa _ _).le)
    rw [G.total_succ, Nat.cast_succ, stopped]
    refine le_trans ?_
      (add_le_of_nonpos_left (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) he))
    let B := ((n : ℝ) + 1) * (z + Adaptive.V P.α P.β s) + (max 2 s - s)
    change productMean (absRow τ) _ ≤
      (n : ℝ) * productMean (absRow τ) f +
        (B + P.multiplier * (2 + productMean (absRow τ) _))
    rw [← productMean_mul_const, ← productMean_const (absRow τ) B,
      ← productMean_const (absRow τ) 2, ← productMean_add,
      ← productMean_mul_const, ← productMean_add, ← productMean_add]
    refine productMean_mono (absRow τ) fun d => ?_
    have hd : AbsDeviation (P.machine.use (s + (G.g d i - z))) (absAfter τ d) i := by
      rw [← P.more s d]
      exact absDeviation_after dev d
    let t := s + (G.g d i - z)
    have hw := Adaptive.V_pos pa P.rate t
    have hlow : 0 ≤ 2 + (G.r d i - z) + Adaptive.V P.α P.β t := by
      linarith only [hw, (abs_le.mp bz).2, (abs_le.mp (norm.stop d i)).1]
    have hcnt := P.live_count ph s (G.g d i - z)
      (by linarith only [(abs_le.mp bz).1, (abs_le.mp (norm.live d i)).2])
    dsimp only [f, B]
    linarith only [mul_le_mul_of_nonneg_left (ih _ hd) (sub_nonneg.mpr (G.prob d).2),
      hcnt, Adaptive.V_pos pa P.rate s,
      mul_nonneg (G.prob d).1 (sub_nonneg.mpr (le_max_right 2 t)),
      mul_nonneg (G.prob d).1 (mul_nonneg cm hlow),
      mul_nonneg (G.prob d).1 (mul_nonneg (Nat.cast_nonneg n) hw.le)]

/-- Total startup debt constant for `Policy.against`. -/
noncomputable def cost : ℝ :=
  2 + P.multiplier * (2 + Adaptive.V P.α P.β 0)

/-! ### Pathwise Occupation Counts & Dominated Convergence (`ae_survival`, `paidBy`) -/

/-- Number of live dates before `n` beginning with a nonnegative balance `s ≥ 0`. -/
noncomputable def visits (_P : G.Policy i z η) : ℕ → ℝ → AbsProfile A → Draws.Ω A → ℝ
  | 0, _, _, _ => 0
  | n + 1, s, τ, ω =>
    let d := G.draw τ ω
    (if 0 ≤ s then 1 else 0) +
      if d.2 = none then visits _P n (s + (G.g d.1 i - z)) (absAfter τ d.1) (Draws.shift ω)
      else 0

/-- Event of remaining unabsorbed through the first `n` dates on `Draws.Ω A`. -/
def alive (_P : G.Policy i z η) : ℕ → AbsProfile A → Draws.Ω A → Prop
  | 0, _, _ => True
  | n + 1, τ, ω =>
    (G.draw τ ω).2 = none ∧
      alive _P n (absAfter τ (G.draw τ ω).1) (Draws.shift ω)

theorem visits_bounds (n : ℕ) (s : ℝ) (τ : AbsProfile A) (ω : Draws.Ω A) :
    P.visits n s τ ω ∈ Set.Icc (0 : ℝ) (n : ℝ) := by
  induction n generalizing s τ ω with
  | zero => simp [visits]
  | succ n ih =>
    let a := (G.draw τ ω).1
    obtain ⟨lo, hi⟩ := ih (s + (G.g a i - z)) (absAfter τ a) (Draws.shift ω)
    rw [visits, Nat.cast_succ]
    dsimp only [a] at lo hi ⊢
    split_ifs <;> constructor <;> linarith

theorem visits_mono (s : ℝ) (τ : AbsProfile A) :
    Monotone (fun n => P.visits n s τ) := by
  refine monotone_nat_of_le_succ fun n ω => ?_
  induction n generalizing s τ ω with
  | zero => exact (P.visits_bounds 1 s τ ω).1
  | succ n ih =>
    rw [visits, visits]
    apply add_le_add le_rfl
    split_ifs
    · exact ih _ _ _
    · exact le_rfl

private noncomputable def visitProbe (n : ℕ) (s : ℝ) (τ : AbsProfile A)
    (a : Action A) (t : Draws.AbsState A) (ω : Draws.Ω A) : ℝ :=
  (if 0 ≤ s then 1 else 0) +
    if t = none then P.visits n (s + (G.g a i - z)) (absAfter τ a) ω else 0

theorem visits_meas (n : ℕ) (s : ℝ) (τ : AbsProfile A) :
    Measurable (P.visits n s τ) := by
  induction n generalizing s τ with
  | zero => simp only [visits]; exact measurable_const
  | succ n ih =>
    simp only [visits]
    refine G.draw_measurable τ (P.visitProbe n s τ) fun a t => ?_
    unfold visitProbe
    by_cases h : t = none
    · simp only [h, ↓reduceIte]
      exact measurable_const.add (ih _ _)
    · simp only [h, ↓reduceIte]
      exact measurable_const

theorem visits_int (n : ℕ) (s : ℝ) (τ : AbsProfile A) :
    Integrable (P.visits n s τ) (Draws.probability A) :=
  Integrable.of_bound (P.visits_meas n s τ).aestronglyMeasurable (n : ℝ)
    (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (P.visits_bounds n s τ ω).1]
      exact (P.visits_bounds n s τ ω).2)

theorem visits_est (norm : G.Normalized) (bz : |z| ≤ 1) (ph : 0 < η)
    (n : ℕ) (s : ℝ) (τ : AbsProfile A) :
    ((η / 8) * P.α) * (∫ ω, P.visits n s τ ω ∂Draws.probability A) ≤
      2 + P.stopped s τ n := by
  induction n generalizing s τ with
  | zero =>
    simp only [visits, integral_zero, mul_zero, stopped]
    linarith only [Adaptive.V_pos P.pos P.rate s]
  | succ n ih =>
    have heq := G.draw_integral τ (P.visitProbe n s τ)
      (by
        rintro a (_ | _)
        · unfold visitProbe; simp only [↓reduceIte]
          exact measurable_const.add (P.visits_meas _ _ _)
        · unfold visitProbe; simp only [reduceCtorEq, ↓reduceIte]
          exact measurable_const)
      (B := 1 + (n : ℝ))
      (by
        intro a t ω
        obtain ⟨lo, hi⟩ := P.visits_bounds n (s + (G.g a i - z)) (absAfter τ a) ω
        unfold visitProbe
        split_ifs <;> rw [abs_le] <;> constructor <;> linarith)
    let J : ℝ := if 0 ≤ s then 1 else 0
    have hstep : (∫ ω, P.visits (n + 1) s τ ω ∂Draws.probability A) =
        productMean (absRow τ) (fun a =>
          J + (1 - G.p a) *
            ∫ ω, P.visits n (s + (G.g a i - z)) (absAfter τ a) ω ∂Draws.probability A) := by
      refine heq.trans ?_
      unfold productMean absRow
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [visitProbe, ↓reduceIte, reduceCtorEq, add_zero]
      rw [integral_add (integrable_const _) (P.visits_int _ _ _)]
      simp only [integral_const, probReal_univ, one_smul]
      change (∏ j : I, (τ j []).pmf (a j)) * ((1 - G.p a) * (J + _) + G.p a * J) = _
      ring
    have hfee : (η / 8) * P.α * J ≤ (η / 8) * Adaptive.odds P.α P.β s := by
      unfold J
      split_ifs with hs
      · rw [Adaptive.odds, min_eq_left (Real.one_le_exp_iff.mpr (mul_nonneg P.rate.le hs)),
          mul_one, mul_one]
      · rw [mul_zero]
        exact mul_nonneg (by positivity) (Adaptive.odds_pos P.pos _ _).le
    rw [hstep, stopped, ← productMean_mul_const, ← productMean_const (absRow τ) 2,
      ← productMean_add]
    refine productMean_mono (absRow τ) fun a => ?_
    let t := s + (G.g a i - z)
    have hlow : 0 ≤ 2 + (G.r a i - z) + Adaptive.V P.α P.β t := by
      linarith only [Adaptive.V_pos P.pos P.rate t, (abs_le.mp bz).2,
        (abs_le.mp (norm.stop a i)).1]
    dsimp only
    linarith only [hfee, mul_nonneg (G.prob a).1 hlow,
      mul_le_mul_of_nonneg_left (ih t (absAfter τ a)) (sub_nonneg.mpr (G.prob a).2)]

theorem ae_visits (norm : G.Normalized) (bz : |z| ≤ 1) (ph : 0 < η)
    {τ : AbsProfile A} (dev : AbsDeviation (P.machine.use 0) τ i) :
    ∀ᵐ ω ∂Draws.probability A, ∃ b : ℝ, ∀ n, P.visits n 0 τ ω ≤ b := by
  apply ae_bounded (C := (2 + Adaptive.V P.α P.β 0) / ((η / 8) * P.α))
    (fun n => P.visits_meas n 0 τ) (fun n => P.visits_int n 0 τ)
    (fun n ω => (P.visits_bounds n 0 τ ω).1) (P.visits_mono 0 τ)
  intro n
  have pa := P.pos
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact (P.visits_est norm bz ph n 0 τ).trans
    (add_le_add_right (P.stopped_bound norm bz n 0 dev) 2)

theorem live_excess (norm : G.Normalized) (bz : |z| ≤ 1) (n : ℕ)
    (s : ℝ) (τ : AbsProfile A) (ω : Draws.Ω A) (h : P.alive n τ ω) :
    s + (∑ k ∈ Finset.range n, G.payoff i τ ω k) - (n : ℝ) * z ≤
      max 2 s + 2 * P.visits n s τ ω := by
  induction n generalizing s τ ω with
  | zero => simp [visits]
  | succ n ih =>
    rw [alive] at h
    let a := (G.draw τ ω).1
    have hi := ih (s + (G.g a i - z)) (absAfter τ a) (Draws.shift ω) h.2
    have heq (k : ℕ) : G.payoff i τ ω (k + 1) =
        G.payoff i (absAfter τ a) (Draws.shift ω) k := by
      rw [payoff, h.1]
    rw [Finset.sum_range_succ', visits, Nat.cast_succ]
    simp only [heq]
    simp only [payoff, h.1, ↓reduceIte]
    have hb : G.g a i - z ≤ 2 := by
      linarith only [(abs_le.mp (norm.live a i)).2, (abs_le.mp bz).1]
    have hlo := le_max_left (2 : ℝ) s
    have hup := le_max_right (2 : ℝ) s
    split_ifs <;> rw [max_def] at hi <;> split_ifs at hi <;> dsimp only [a] at * <;> linarith

/-- Almost surely on perpetual survival, player `i`'s realized `limsup` average is at most `z`. -/
theorem ae_survival (norm : G.Normalized) (bz : |z| ≤ 1) (ph : 0 < η)
    {τ : AbsProfile A} (dev : AbsDeviation (P.machine.use 0) τ i) :
    ∀ᵐ ω ∂Draws.probability A, (∀ n, P.alive n τ ω) →
      limsup (G.average i τ ω) atTop ≤ z := by
  filter_upwards [P.ae_visits norm bz ph dev] with ω hv h
  obtain ⟨b, hb⟩ := hv
  have hu := G.payoff_bound i τ ω
  change limsup (Cesaro.avg (G.payoff i τ ω)) atTop ≤ z
  apply neg_le_neg_iff.mp
  rw [← Cesaro.neg_upper hu]
  apply Cesaro.of_debt (b := 2 + 2 * b) (fun t => (abs_neg _).trans_le (hu t))
  exact Eventually.of_forall fun n => by
    rw [Finset.sum_neg_distrib]
    have h' := P.live_excess norm bz n 0 τ ω (h n)
    rw [max_eq_left (by norm_num : (0 : ℝ) ≤ 2)] at h'
    linarith only [hb n, h']

/-- Realized excess absorbing payoff `r_i - z` if absorption occurred strictly before date `n`. -/
noncomputable def paidBy (_P : G.Policy i z η) : ℕ → AbsProfile A → Draws.Ω A → ℝ
  | 0, _, _ => 0
  | n + 1, τ, ω =>
    let d := G.draw τ ω
    if d.2 = none then paidBy _P n (absAfter τ d.1) (Draws.shift ω)
    else G.r d.1 i - z

theorem paid_meas (n : ℕ) (τ : AbsProfile A) :
    Measurable (P.paidBy n τ) := by
  induction n generalizing τ with
  | zero => simp only [paidBy]; exact measurable_const
  | succ n ih =>
    refine G.draw_measurable τ (fun a t ω =>
      if t = none then P.paidBy n (absAfter τ a) ω else G.r a i - z) ?_
    rintro a (_ | _)
    · simp only [↓reduceIte]; exact ih _
    · simp only [reduceCtorEq, ↓reduceIte]; exact measurable_const

theorem paid_bd (norm : G.Normalized) (bz : |z| ≤ 1) (n : ℕ)
    (τ : AbsProfile A) (ω : Draws.Ω A) :
    |P.paidBy n τ ω| ≤ 2 := by
  induction n generalizing τ ω with
  | zero => simp [paidBy]
  | succ n ih =>
    rw [paidBy]
    split_ifs
    · exact ih _ _
    · exact (abs_sub _ _).trans ((add_le_add (norm.stop _ i) bz).trans (by norm_num))

theorem paid_mean (norm : G.Normalized) (bz : |z| ≤ 1) (n : ℕ) (τ : AbsProfile A) :
    (∫ ω, P.paidBy n τ ω ∂Draws.probability A) =
      G.byDate (fun a => G.r a i - z) τ n := by
  induction n generalizing τ with
  | zero => simp [paidBy, byDate]
  | succ n ih =>
    have heq := G.draw_integral τ
      (fun a t ω => if t = none then P.paidBy n (absAfter τ a) ω else G.r a i - z)
      (by
        rintro a (_ | _)
        · simp only [↓reduceIte]; exact P.paid_meas _ _
        · simp only [reduceCtorEq, ↓reduceIte]; exact measurable_const)
      (B := 2)
      (by
        intro a t ω
        split_ifs
        · exact P.paid_bd norm bz _ _ _
        · exact (abs_sub _ _).trans ((add_le_add (norm.stop a i) bz).trans (by norm_num)))
    refine heq.trans ?_
    unfold byDate productMean absRow
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [↓reduceIte, reduceCtorEq, ih, integral_const, probReal_univ, one_smul]
    ring

theorem frozen {n : ℕ} {τ : AbsProfile A} {ω : Draws.Ω A} (h : ¬ P.alive n τ ω) :
    ∀ m ≥ n, P.paidBy m τ ω = P.paidBy n τ ω ∧
      G.payoff i τ ω m = z + P.paidBy n τ ω := by
  induction n generalizing τ ω with
  | zero => exact (h trivial).elim
  | succ n ih =>
    rintro (_ | m) hm
    · omega
    · rw [alive] at h
      rw [paidBy, paidBy, payoff]
      obtain he | ⟨d, he⟩ : (G.draw τ ω).2 = none ∨ ∃ d, (G.draw τ ω).2 = some d := by
        cases (G.draw τ ω).2 with
        | none => exact Or.inl rfl
        | some d => exact Or.inr ⟨d, rfl⟩
      · simp only [he, true_and] at h
        simp only [he, ↓reduceIte]
        exact ih h m (by omega)
      · simp [he]

noncomputable def terminal (_P : G.Policy i z η) (τ : AbsProfile A) (ω : Draws.Ω A) : ℝ :=
  if h : ∃ n, ¬ _P.alive n τ ω then _P.paidBy h.choose τ ω else 0

theorem paid_limit (τ : AbsProfile A) (ω : Draws.Ω A) :
    Tendsto (fun n => P.paidBy n τ ω) atTop (𝓝 (P.terminal τ ω)) := by
  unfold terminal
  split_ifs with h
  · exact tendsto_const_nhds.congr' ((eventually_ge_atTop h.choose).mono
      fun m hm => (P.frozen h.choose_spec m hm).1.symm)
  · push Not at h
    have hzero (n : ℕ) (ρ : AbsProfile A) (v : Draws.Ω A) (hl : P.alive n ρ v) :
        P.paidBy n ρ v = 0 := by
      induction n generalizing ρ v with
      | zero => rfl
      | succ n ih =>
        rw [alive] at hl
        rw [paidBy]
        rw [ite_eq_left hl.1]
        exact ih _ _ hl.2
    exact tendsto_const_nhds.congr' (Eventually.of_forall fun n => (hzero n τ ω (h n)).symm)

theorem expected_upper_via_survival (norm : G.Normalized) (bz : |z| ≤ 1) (ph : 0 < η)
    {τ : AbsProfile A} (dev : AbsDeviation (P.machine.use 0) τ i) :
    G.upper i τ ≤ z + η / 2 := by
  have hbd := fun n => Eventually.of_forall (f := ae (Draws.probability A)) fun ω =>
    (Real.norm_eq_abs _).trans_le (P.paid_bd norm bz n τ ω)
  have hm := fun n => (P.paid_meas n τ).aestronglyMeasurable (μ := Draws.probability A)
  have hlim := Eventually.of_forall (f := ae (Draws.probability A)) (P.paid_limit τ)
  have hint : Integrable (P.terminal τ) (Draws.probability A) :=
    Integrable.of_bound (aestronglyMeasurable_of_tendsto_ae atTop hm hlim) 2
      (Eventually.of_forall fun ω => le_of_tendsto (P.paid_limit τ ω).norm
        (Eventually.of_forall fun n => (Real.norm_eq_abs _).trans_le (P.paid_bd norm bz n τ ω)))
  have hcv := tendsto_integral_of_dominated_convergence (fun _ => (2 : ℝ)) hm
    (integrable_const _) hbd hlim
  have hval : (∫ ω, P.terminal τ ω ∂Draws.probability A) ≤ η / 2 := by
    apply le_of_tendsto hcv
    refine Eventually.of_forall fun n => ?_
    rw [P.paid_mean norm bz]
    refine (P.receipt_le ph.le n 0 τ).trans ((P.stopped_bound norm bz n 0 dev).trans ?_)
    rw [Adaptive.init]
    exact P.initial.le
  unfold upper
  calc (∫ ω, limsup (G.average i τ ω) atTop ∂Draws.probability A)
      ≤ ∫ ω, z + P.terminal τ ω ∂Draws.probability A := by
          apply integral_mono_ae (G.integrable_all i τ).2.2 ((integrable_const _).add hint)
          filter_upwards [P.ae_survival norm bz ph dev] with ω hgood
          simp only [Pi.add_apply]
          unfold terminal
          split_ifs with h
          · have hu := G.payoff_bound i τ ω
            change limsup (Cesaro.avg (G.payoff i τ ω)) atTop ≤ _
            apply neg_le_neg_iff.mp
            rw [← Cesaro.neg_upper hu]
            have hc (j : ℕ) : G.payoff i τ ω (h.choose + j) = z + P.paidBy h.choose τ ω :=
              (P.frozen h.choose_spec _ (by omega)).2
            apply Cesaro.of_debt
              (b := (h.choose : ℝ) * (-(z + P.paidBy h.choose τ ω)) -
                ∑ k ∈ Finset.range h.choose, -G.payoff i τ ω k)
              (fun t => (abs_neg _).trans_le (hu t))
            filter_upwards [eventually_ge_atTop h.choose] with m hm'
            obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm'
            rw [Finset.sum_range_add, Nat.cast_add]
            simp only [hc, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            exact le_of_eq (by ring)
          · push Not at h
            rw [add_zero]
            exact hgood h
    _ ≤ z + η / 2 := by
          rw [integral_add (integrable_const _) hint, integral_const, probReal_univ, one_smul]
          exact add_le_add_right hval z

theorem against (norm : G.Normalized) (bz : |z| ≤ 1) (ph : 0 < η)
    {τ : AbsProfile A} (dev : AbsDeviation (P.machine.use 0) τ i) :
    G.RealBound τ i (-1) (-(z + η / 2)) P.cost := by
  refine ⟨fun n => ?_, ?_⟩
  · have ht := P.prefix_total norm bz ph n 0 dev
    have cm : 0 ≤ P.multiplier := by have := P.pos; unfold multiplier; positivity
    have he := mul_le_mul_of_nonneg_left (P.stopped_bound norm bz n 0 dev) cm
    rw [max_eq_left (by norm_num : (0 : ℝ) ≤ 2)] at ht
    have hm : Adaptive.V P.α P.β 0 ≤ η / 2 := by rw [Adaptive.init]; exact P.initial.le
    unfold cost
    linarith only [he, ht, mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg n)]
  · rw [G.neg_tailExpect]
    exact neg_le_neg (P.expected_upper_via_survival norm bz ph dev)

end Policy

/-- Uniform sanction family holding every unilateral deviator `i` to `ℓ i + η` in both finite
totals and expected pathwise `limsup`. -/
structure Sanction (ℓ : I → ℝ) (η : ℝ) where
  /-- Punishment profile assigned to each target player `i`. -/
  σ : I → AbsProfile A
  /-- Uniform finite-horizon startup slack `C ≥ 0`. -/
  C : ℝ
  /-- Nonnegativity of `C`. -/
  nonneg : 0 ≤ C
  /-- Pathwise `RealBound` against every unilateral deviation from `σ i`. -/
  shield : ∀ (i : I) (τ : AbsProfile A),
    AbsDeviation (σ i) τ i → G.RealBound τ i (-1) (-(ℓ i + η)) C

theorem sanctions [∀ i, Nonempty (A i)] (norm : G.Normalized) {ℓ : I → ℝ}
    (hl : G.HasMinmaxPair ℓ) {ρ : ℝ} (p : 0 < ρ) :
    Nonempty (G.Sanction ℓ ρ) := by
  let η : ℝ := min ρ (1 / 2)
  have ph : 0 < η := lt_min p (by norm_num)
  have sh : η ≤ 1 / 2 := min_le_right _ _
  have htiny : η ≤ ρ := min_le_left _ _
  let P := fun i : I => Classical.choice (G.make_policy (hl i).1 ph)
  let σ := fun i : I => (P i).machine.use 0
  let costs : Finset ℝ := insert (0 : ℝ) (Finset.univ.image fun i : I => (P i).cost)
  let C : ℝ := costs.max' ⟨0, Finset.mem_insert_self _ _⟩
  have pc : 0 ≤ C := Finset.le_max' costs 0 (Finset.mem_insert_self _ _)
  refine ⟨⟨σ, C, pc, fun i τ dev => ?_⟩⟩
  have hbound : |ℓ i| ≤ 1 / 2 := G.minmax_abs_le_half norm hl i
  have hbz : |ℓ i + η / 2| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith only [sh, ph, abs_le.mp hbound]
  refine (((P i).against norm hbz ph dev).lower (u := -(ℓ i + ρ)) ?_).enlarge ?_
  · linarith only [htiny]
  · exact Finset.le_max' costs _
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)))

/-! ## 6. Finite-Tree Pathwise Execution & Public-Play Survival Probabilities -/

/-- Project a stochastic-game `Profile` on `StochActions A` to the live `AbsProfile A`. -/
noncomputable def projAbs (σ : Profile (StochActions A)) : AbsProfile A :=
  fun i h => σ i (h.map fun a => ⟨none, a⟩) none

/-- Lift an `AbsProfile A` to a state-independent `Profile (StochActions A)`. -/
noncomputable def liftAbs (ρ : AbsProfile A) : Profile (StochActions A) :=
  fun i h _ => ρ i (h.map Sigma.snd)

theorem projAbs_liftAbs (ρ : AbsProfile A) :
    projAbs (liftAbs ρ) = ρ := by
  funext i h
  simp [projAbs, liftAbs, Function.comp_def]

theorem rootRow_eq_absRow (σ : Profile (StochActions A)) :
    Tree.rootRow (A := StochActions A) none σ = absRow (projAbs σ) :=
  rfl

theorem projAbs_nextProfile (σ : Profile (StochActions A)) (a : Action A) :
    projAbs (Tree.nextProfile (A := StochActions A) none σ a) = absAfter (projAbs σ) a := by
  funext i h
  simp [projAbs, Tree.nextProfile, absAfter, List.map_append]

theorem rootRow_liftAbs (ρ : AbsProfile A) :
    Tree.rootRow (A := StochActions A) none (liftAbs ρ) = absRow ρ :=
  rfl

theorem nextProfile_liftAbs (ρ : AbsProfile A) (a : Action A) :
    Tree.nextProfile (A := StochActions A) none (liftAbs ρ) a = liftAbs (absAfter ρ a) := by
  funext i h s
  simp [Tree.nextProfile, liftAbs, absAfter, List.map_append]

/-- Translate an inductive `Tree (StochActions A) none` to a public `Trial A`. -/
def toTrial : Tree (StochActions A) none → Trial A
  | .leaf => .leaf
  | .node x f => .node x fun a => toTrial (f a)

theorem toTrial_evaluate [∀ i, Nonempty (A i)] (ℓ : I → ℝ) :
    ∀ T : Tree (StochActions A) none,
      evaluateTrial G.p G.r ℓ (toTrial T) = T.evaluate G.toStochasticGame none ℓ
  | .leaf => rfl
  | .node x f => by
    simp only [toTrial, evaluateTrial, Tree.evaluate]
    refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) ?_)
    · unfold productMean FinDist.expect FinDist.productD
      refine Finset.sum_congr rfl fun a _ => ?_
      dsimp only
      rw [G.toStochasticGame_exitReward, G.toStochasticGame_stayProb, toTrial_evaluate ℓ (f a)]
    · dsimp only
      congr 1; funext d
      unfold productMean FinDist.expect FinDist.productD
      have hrow' : soloMove x i d = soloRow (A := StochActions A) (s₀ := none) x i d := by
        unfold soloMove soloRow; congr 2
      rw [hrow']
      refine Finset.sum_congr rfl fun a _ => ?_
      dsimp only
      rw [G.toStochasticGame_exitReward, G.toStochasticGame_stayProb, toTrial_evaluate ℓ (f a)]
    · unfold productMean FinDist.expect FinDist.productD
      refine Finset.sum_congr rfl fun a _ => ?_
      dsimp only
      rw [G.toStochasticGame_stayProb, toTrial_evaluate ℓ (f a)]

theorem valid_tree_evaluate [∀ i, Nonempty (A i)] (norm : G.Normalized) {ℓ : I → ℝ}
    (hℓ : ∀ i, |ℓ i| ≤ 1 / 2) :
    ∀ T : Tree (StochActions A) none,
      (∀ i, |(T.evaluate G.toStochasticGame none ℓ).1 i| ≤ 1 / 2) ∧
      (∀ i, |(T.evaluate G.toStochasticGame none ℓ).2.1 i| ≤ 1 / 2) ∧
      (T.evaluate G.toStochasticGame none ℓ).2.2 ∈ Set.Icc (0 : ℝ) 1
  | .leaf => ⟨hℓ, hℓ, zero_le_one, le_rfl⟩
  | .node x f => by
    have ih := fun a => valid_tree_evaluate norm hℓ (f a)
    refine ⟨fun i => ?_, fun i => ?_, ?_, ?_⟩
    · refine (FinDist.productD x).abs_expect_le fun a => ?_
      rw [G.toStochasticGame_exitReward, G.toStochasticGame_stayProb]
      have hp := G.prob a
      have hr := norm.stop a i
      have hu := (ih a).1 i
      calc |G.p a * G.r a i + (1 - G.p a) * (f a |>.evaluate G.toStochasticGame none ℓ).1 i|
          ≤ |G.p a * G.r a i| +
              |(1 - G.p a) * (f a |>.evaluate G.toStochasticGame none ℓ).1 i| := abs_add_le _ _
        _ = G.p a * |G.r a i| +
              (1 - G.p a) * |(f a |>.evaluate G.toStochasticGame none ℓ).1 i| := by
            rw [abs_mul, abs_of_nonneg hp.1, abs_mul, abs_of_nonneg (sub_nonneg.mpr hp.2)]
        _ ≤ G.p a * (1 / 2) + (1 - G.p a) * (1 / 2) :=
            add_le_add (mul_le_mul_of_nonneg_left hr hp.1)
              (mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hp.2))
        _ = 1 / 2 := by ring
    · have hbd : ∀ d : A i,
          |(FinDist.productD (soloRow x i d)).expect (fun a =>
            exitReward G.toStochasticGame none i a +
              stayProb G.toStochasticGame none a *
                (f a |>.evaluate G.toStochasticGame none ℓ).2.1 i)| ≤ 1 / 2 := by
        intro d
        refine (FinDist.productD (soloRow x i d)).abs_expect_le fun a => ?_
        rw [G.toStochasticGame_exitReward, G.toStochasticGame_stayProb]
        have hp := G.prob a
        have hr := norm.stop a i
        have hz := (ih a).2.1 i
        calc |G.p a * G.r a i + (1 - G.p a) * (f a |>.evaluate G.toStochasticGame none ℓ).2.1 i|
            ≤ |G.p a * G.r a i| +
                |(1 - G.p a) * (f a |>.evaluate G.toStochasticGame none ℓ).2.1 i| :=
              abs_add_le _ _
          _ = G.p a * |G.r a i| +
                (1 - G.p a) * |(f a |>.evaluate G.toStochasticGame none ℓ).2.1 i| := by
              rw [abs_mul, abs_of_nonneg hp.1, abs_mul, abs_of_nonneg (sub_nonneg.mpr hp.2)]
          _ ≤ G.p a * (1 / 2) + (1 - G.p a) * (1 / 2) :=
              add_le_add (mul_le_mul_of_nonneg_left hr hp.1)
                (mul_le_mul_of_nonneg_left hz (sub_nonneg.mpr hp.2))
          _ = 1 / 2 := by ring
      rw [abs_le]
      refine ⟨?_, Finset.sup'_le Finset.univ_nonempty _ fun d _ => (abs_le.mp (hbd d)).2⟩
      let d0 : A i := Classical.arbitrary (A i)
      exact (abs_le.mp (hbd d0)).1.trans (Finset.le_sup'
        (f := fun d : A i => (FinDist.productD (soloRow x i d)).expect fun a =>
          exitReward G.toStochasticGame none i a +
            stayProb G.toStochasticGame none a *
              (f a |>.evaluate G.toStochasticGame none ℓ).2.1 i)
        (Finset.mem_univ d0))
    · refine Finset.sum_nonneg fun a _ =>
        mul_nonneg ((FinDist.productD x).nonneg a)
          (mul_nonneg (sub_nonneg.mpr (G.prob a).2) ((ih a).2.2).1)
    · refine (FinDist.productD x).expect_le_const fun a => ?_
      dsimp only
      rw [G.toStochasticGame_stayProb]
      have hp := G.prob a
      have hb := (ih a).2.2
      nlinarith [hb.1, hb.2]

theorem tree_lower [∀ i, Nonempty (A i)] (norm : G.Normalized) {ℓ : I → ℝ}
    (hl : G.HasMinmaxPair ℓ) {η : ℝ}
    (U : G.Sanction ℓ η) (i : I) (T : Tree (StochActions A) none) (B : T.Ends → I) :
    G.RealBound (projAbs (T.run none (fun j => liftAbs (U.σ j)) B)) i 1
      ((T.evaluate G.toStochasticGame none ℓ).1 i -
        2 * (T.evaluate G.toStochasticGame none ℓ).2.2)
      ((T.depth : ℝ)) := by
  have hvalid := G.valid_tree_evaluate norm (G.minmax_abs_le_half norm hl)
  induction T with
  | leaf =>
    apply RealBound.crude G norm (by norm_num) (Nat.cast_nonneg _)
    change ℓ i - 2 * 1 ≤ -(1 / 2)
    linarith only [(abs_le.mp (G.minmax_abs_le_half norm hl i)).2]
  | node x f ih =>
    let t := fun a => (f a).evaluate G.toStochasticGame none ℓ
    let w := fun a => (t a).1 i - 2 * (t a).2.2
    have hsmall : ((Tree.node x f).evaluate G.toStochasticGame none ℓ).1 i -
        2 * ((Tree.node x f).evaluate G.toStochasticGame none ℓ).2.2 ≤ 1 / 2 :=
      (sub_le_self _ (mul_nonneg (by norm_num) (hvalid (.node x f)).2.2.1)).trans
        (abs_le.mp ((hvalid (.node x f)).1 i)).2
    rw [Tree.depth, Nat.cast_succ]
    refine G.real_step norm (by norm_num) (Nat.cast_nonneg _) hsmall w ?_ ?_
    · have hrow : absRow (projAbs ((Tree.node x f).run none (fun j => liftAbs (U.σ j)) B)) = x := by
        rw [← rootRow_eq_absRow, Tree.run_rootRow]
      unfold combine
      rw [hrow]
      change (FinDist.productD x).expect _ - 2 * (FinDist.productD x).expect _ ≤
        productMean x _
      rw [productMean_eq_expect, ← FinDist.expect_mul_const]
      unfold FinDist.expect
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun a _ => ?_
      dsimp only [w, t]
      rw [G.toStochasticGame_exitReward, G.toStochasticGame_stayProb]
      exact le_of_eq (by ring)
    · intro a _
      rw [← projAbs_nextProfile, Tree.run_nextProfile]
      exact (ih a _).enlarge (by
        exact_mod_cast Finset.le_sup (f := fun b => (f b).depth) (Finset.mem_univ a))

theorem tree_upper [∀ i, Nonempty (A i)] (norm : G.Normalized) {ℓ : I → ℝ}
    (hl : G.HasMinmaxPair ℓ) {η : ℝ} (ph : 0 ≤ η)
    (U : G.Sanction ℓ η) (i : I) (T : Tree (StochActions A) none) (B : T.Ends → I)
    {τ : AbsProfile A}
    (dev : AbsDeviation (projAbs (T.run none (fun j => liftAbs (U.σ j)) B)) τ i) :
    G.RealBound τ i (-1)
      (-((T.evaluate G.toStochasticGame none ℓ).2.1 i + η +
        2 * T.leafLoss G.toStochasticGame none B (liftAbs τ) i))
      (U.C + (T.depth : ℝ)) := by
  have hvalid := G.valid_tree_evaluate norm (G.minmax_abs_le_half norm hl)
  induction T generalizing τ with
  | leaf =>
    rw [Tree.depth, Nat.cast_zero, add_zero]
    have hloss : (Tree.leaf : Tree (StochActions A) none).leafLoss
        G.toStochasticGame none B (liftAbs τ) i =
        if B () ≠ i then 1 else 0 := by
      unfold Tree.leafLoss
      rw [Tree.sum_ends_leaf]
      rfl
    rw [hloss]
    by_cases hgood : B () = i
    · rw [ite_eq_right (not_not.mpr hgood), mul_zero, add_zero]
      have hdev' : AbsDeviation (U.σ i) τ i := by
        intro j hj
        have := dev j hj
        simpa only [Tree.run, hgood, projAbs_liftAbs] using this
      exact U.shield i τ hdev'
    · rw [ite_eq_left hgood]
      apply RealBound.crude G norm (by norm_num) U.nonneg
      change -(ℓ i + η + 2 * 1) ≤ -(1 / 2)
      linarith only [ph, (abs_le.mp (G.minmax_abs_le_half norm hl i)).1]
  | node x f ih =>
    let t := fun a => (f a).evaluate G.toStochasticGame none ℓ
    let e := fun a => (f a).leafLoss G.toStochasticGame none (fun l => B ⟨a, l⟩)
      (liftAbs (absAfter τ a)) i
    let w := fun a => -((t a).2.1 i + η + 2 * e a)
    have hsmall : -(((Tree.node x f).evaluate G.toStochasticGame none ℓ).2.1 i + η +
        2 * (Tree.node x f).leafLoss G.toStochasticGame none B (liftAbs τ) i) ≤ 1 / 2 := by
      linarith only [ph, (abs_le.mp ((hvalid (.node x f)).2.1 i)).1,
        mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
          (Tree.leafLoss_nonneg G.toStochasticGame none (.node x f) B (liftAbs τ) i)]
    rw [Tree.depth, Nat.cast_succ, ← add_assoc]
    refine G.real_step norm (by norm_num) (add_nonneg U.nonneg (Nat.cast_nonneg _))
      hsmall w ?_ ?_
    · have hrow_run : absRow (projAbs ((Tree.node x f).run none
          (fun j => liftAbs (U.σ j)) B)) = x := by
        rw [← rootRow_eq_absRow, Tree.run_rootRow]
      have hbest : productMean (absRow τ) (fun a =>
          G.p a * G.r a i + (1 - G.p a) * (t a).2.1 i) ≤
          ((Tree.node x f).evaluate G.toStochasticGame none ℓ).2.1 i := by
        rw [productMean_cond (absRow τ) i]
        refine (absRow τ i).expect_le_const fun d => ?_
        rw [soloMove_absDeviation dev d, hrow_run]
        have hle := Finset.le_sup'
          (f := fun d' : A i => (FinDist.productD (soloRow x i d')).expect fun a =>
            exitReward G.toStochasticGame none i a +
              stayProb G.toStochasticGame none a * (t a).2.1 i)
          (Finset.mem_univ d)
        refine le_trans ?_ hle
        have hrow_eq : soloMove x i d = soloRow (A := StochActions A) (s₀ := none) x i d := by
          unfold soloMove soloRow; congr 2
        unfold productMean FinDist.expect FinDist.productD
        rw [← hrow_eq]
        refine Finset.sum_le_sum fun a _ => ?_
        dsimp only
        rw [G.toStochasticGame_exitReward, G.toStochasticGame_stayProb]
      have hll : (Tree.node x f).leafLoss G.toStochasticGame none B (liftAbs τ) i =
          productMean (absRow τ) (fun a => (1 - G.p a) * e a) := by
        rw [Tree.leafLoss_node, rootRow_liftAbs, productMean_eq_expect]
        refine FinDist.expect_congr _ fun a => ?_
        rw [G.toStochasticGame_stayProb, nextProfile_liftAbs]
      rw [hll]
      refine le_trans (neg_le_neg (add_le_add_left (add_le_add_left hbest η) _)) ?_
      unfold combine
      rw [← productMean_const (absRow τ) η, ← productMean_mul_const,
        ← productMean_add, ← productMean_add, ← neg_one_mul, ← productMean_mul_const]
      refine productMean_mono (absRow τ) fun a => ?_
      dsimp only [w, e]
      linarith only [mul_nonneg ph (G.prob a).1]
    · intro a _
      have hd : AbsDeviation (projAbs ((f a).run none (fun j => liftAbs (U.σ j))
          (fun l => B ⟨a, l⟩))) (absAfter τ a) i := by
        have h1 := absDeviation_after dev a
        rwa [← projAbs_nextProfile, Tree.run_nextProfile] at h1
      exact (ih a _ hd).enlarge (by
        gcongr
        exact_mod_cast Finset.le_sup (f := fun b => (f b).depth) (Finset.mem_univ a))

/-- Combine `Tree.pure_identify` with `tree_lower` and `tree_upper` on `AbsGame A`. -/
theorem tree_estimates [Nonempty I] [∀ i, Nonempty (A i)] (norm : G.Normalized) {ℓ : I → ℝ}
    (hl : G.HasMinmaxPair ℓ) {η : ℝ} (ph : 0 ≤ η)
    (U : G.Sanction ℓ η) (T : Tree (StochActions A) none) :
    ∃ B : T.Ends → I, ∀ i : I,
      let σ := projAbs (T.run none (fun j => liftAbs (U.σ j)) B)
      let ev := T.evaluate G.toStochasticGame none ℓ
      G.RealBound σ i 1 (ev.1 i - 2 * ev.2.2) (2 * (T.depth : ℝ)) ∧
      ∀ τ : AbsProfile A, AbsDeviation σ τ i →
        G.RealBound τ i (-1)
          (-(ev.2.1 i + η + 4 * Real.sqrt (Detection.rate I * ev.2.2)))
          (2 * (T.depth : ℝ) + U.C) := by
  obtain ⟨B, hB⟩ := Tree.pure_identify G.toStochasticGame none ℓ T (fun j => liftAbs (U.σ j))
  refine ⟨B, fun i => ⟨(G.tree_lower norm hl U i T B).enlarge ?_, fun τ dev => ?_⟩⟩
  · linarith only [Nat.cast_nonneg (α := ℝ) T.depth]
  · have hdev_lift : ∀ j : I, j ≠ i →
        (Function.update (T.run none (fun k => liftAbs (U.σ k)) B) i (liftAbs τ i)) j =
          (T.run none (fun k => liftAbs (U.σ k)) B) j :=
      fun j hj => Function.update_of_ne hj _ _
    have hreach_eq : ∀ l : T.Ends,
        T.reach G.toStochasticGame none (liftAbs τ) l =
          T.reach G.toStochasticGame none
            (Function.update (T.run none (fun k => liftAbs (U.σ k)) B) i (liftAbs τ i)) l := by
      -- Both profiles agree identically on live histories `(none, a)` because `dev`
      -- holds on `projAbs`.
      have hgen : ∀ (T' : Tree (StochActions A) none)
          (σ₁ σ₂ : Profile (StochActions A)),
          projAbs σ₁ = projAbs σ₂ →
          ∀ l : T'.Ends, T'.reach G.toStochasticGame none σ₁ l =
            T'.reach G.toStochasticGame none σ₂ l := by
        intro T'
        induction T' with
        | leaf => intros; rfl
        | node x f ih =>
          rintro σ₁ σ₂ hproj ⟨a, l⟩
          have hr : Tree.rootRow none σ₁ = Tree.rootRow none σ₂ := by
            rw [rootRow_eq_absRow, rootRow_eq_absRow, hproj]
          simp only [Tree.reach, hr]
          rw [ih a (Tree.nextProfile none σ₁ a) (Tree.nextProfile none σ₂ a)
            (by rw [projAbs_nextProfile, projAbs_nextProfile, hproj]) l]
      apply hgen
      funext j h
      rw [congrFun (congrFun (projAbs_liftAbs τ) j) h]
      rcases eq_or_ne j i with rfl | hj
      · simp only [projAbs, Function.update_self]
        exact (congrFun (congrFun (projAbs_liftAbs τ) j) h).symm
      · simp only [projAbs, Function.update_of_ne hj]
        exact congrFun (dev j hj) h
    have hloss_le : T.leafLoss G.toStochasticGame none B (liftAbs τ) i ≤
        2 * Real.sqrt (Detection.rate I * (T.evaluate G.toStochasticGame none ℓ).2.2) := by
      have hloss_eq : T.leafLoss G.toStochasticGame none B (liftAbs τ) i =
          T.leafLoss G.toStochasticGame none B
            (Function.update (T.run none (fun k => liftAbs (U.σ k)) B) i (liftAbs τ i)) i := by
        unfold Tree.leafLoss
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [hreach_eq l]
      rw [hloss_eq]
      exact hB i _ hdev_lift
    refine ((G.tree_upper norm hl ph U i T B dev).enlarge
      (C' := 2 * (T.depth : ℝ) + U.C) ?_).lower ?_
    · linarith only [Nat.cast_nonneg (α := ℝ) T.depth]
    · linarith only [hloss_le]

/-! ### Public-Play Event Probabilities & Survival Law -/

/-- Real-valued probability of measurable public-play event `E ⊆ Play A` under `ρ`. -/
noncomputable def probPlay (ρ : AbsProfile A) (E : Set (Play A)) : ℝ :=
  (G.distribution (readPlan ρ)).real E

theorem probPlay_eq (ρ : AbsProfile A) {E : Set (Play A)} (h : MeasurableSet E) :
    G.probPlay ρ E =
      ∫ ω, E.indicator (fun _ => (1 : ℝ)) (G.record ρ ω) ∂Draws.probability A := by
  unfold probPlay
  rw [← integral_indicator_one h]
  unfold distribution
  rw [internal_read]
  exact integral_map (G.record_measurable ρ).aemeasurable
    ((measurable_const.indicator h).aestronglyMeasurable)

theorem probPlay_unit (ρ : AbsProfile A) (E : Set (Play A)) :
    0 ≤ G.probPlay ρ E ∧ G.probPlay ρ E ≤ 1 :=
  ⟨measureReal_nonneg, (measureReal_mono (Set.subset_univ E)).trans_eq probReal_univ⟩

theorem probPlay_univ (ρ : AbsProfile A) :
    G.probPlay ρ Set.univ = 1 :=
  probReal_univ

theorem probPlay_step (ρ : AbsProfile A) {E : Set (Play A)} (h : MeasurableSet E)
    (F : Action A → Set (Play A)) (hf : ∀ a, MeasurableSet (F a))
    (he : ∀ a t y, startPlay a t y ∈ E ↔ t = none ∧ y ∈ F a) :
    G.probPlay ρ E =
      productMean (absRow ρ) (fun a => (1 - G.p a) * G.probPlay (absAfter ρ a) (F a)) := by
  let χ := E.indicator (fun _ => (1 : ℝ))
  let f := fun a t ω => χ (startPlay a t (G.record (absAfter ρ a) ω))
  have hm (a : Action A) (t : Draws.AbsState A) : Measurable (f a t) :=
    (measurable_const.indicator h).comp
      ((startPlay_measurable _ _).comp (G.record_measurable _))
  have hb (a : Action A) (t : Draws.AbsState A) (ω : Draws.Ω A) : |f a t ω| ≤ 1 := by
    unfold f χ
    rw [Set.indicator_apply]
    split_ifs <;> norm_num
  rw [G.probPlay_eq ρ h]
  have heq (ω : Draws.Ω A) :
      χ (G.record ρ ω) = f (G.draw ρ ω).1 (G.draw ρ ω).2 (Draws.shift ω) := by
    rw [G.record_start]
  change (∫ ω, χ (G.record ρ ω) ∂Draws.probability A) = _
  simp_rw [heq]
  rw [G.draw_integral ρ f hm hb]
  unfold productMean absRow
  refine Finset.sum_congr rfl fun a _ => ?_
  dsimp only
  have hlive (ω : Draws.Ω A) :
      f a none ω = (F a).indicator (fun _ => (1 : ℝ)) (G.record (absAfter ρ a) ω) := by
    simp [f, χ, Set.indicator_apply, he]
  have hstop (ω : Draws.Ω A) : f a (some a) ω = 0 := by
    simp [f, χ, Set.indicator_apply, he]
  rw [G.probPlay_eq (absAfter ρ a) (hf a)]
  simp only [hlive, hstop, integral_zero, mul_zero, add_zero]

theorem survives_measurable (n : ℕ) : MeasurableSet (Survives A n) := by
  unfold Survives
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
    (show Measurable (fun y : Play A => (y k).stopped) from
      (show Measurable (@Record.stopped I A) from fun _ _ => trivial).comp
        (measurable_pi_apply k)) (measurableSet_singleton false)

theorem startPlay_mem_survives (a : Action A) (t : Draws.AbsState A) (y : Play A) (n : ℕ) :
    startPlay a t y ∈ Survives A (n + 1) ↔ t = none ∧ y ∈ Survives A n := by
  change (∀ k < n + 1, (startPlay a t y k).stopped = false) ↔ _
  cases t with
  | some _ =>
    constructor
    · intro hp; have e := hp 0 (Nat.zero_lt_succ n); simp [startPlay] at e
    · simp
  | none =>
    constructor
    · intro hp; exact ⟨rfl, fun k hk => hp (k + 1) (Nat.succ_lt_succ hk)⟩
    · rintro ⟨_, hp⟩ (_ | k) hk
      · rfl
      · exact hp k (Nat.lt_of_succ_lt_succ hk)

theorem survival_law (ρ : AbsProfile A) (n : ℕ) :
    G.probPlay ρ (Survives A n) =
      Tree.survival G.toStochasticGame none (liftAbs ρ) n := by
  induction n generalizing ρ with
  | zero =>
    have h0 : Survives A 0 = Set.univ := by ext; simp [Survives]
    rw [h0, G.probPlay_univ, Tree.survival]
  | succ n ih =>
    rw [G.probPlay_step ρ (survives_measurable _) (fun _ => Survives A n)
      (fun _ => survives_measurable _) (fun a t y => startPlay_mem_survives a t y n),
      Tree.survival, rootRow_liftAbs, productMean_eq_expect]
    refine FinDist.expect_congr _ fun a => ?_
    rw [G.toStochasticGame_stayProb, nextProfile_liftAbs, ih]

theorem survival_scale (c : ℝ) (ρ : AbsProfile A) (n : ℕ) :
    Tree.survival (G.scale c).toStochasticGame none (liftAbs ρ) n =
      Tree.survival G.toStochasticGame none (liftAbs ρ) n := by
  induction n generalizing ρ with
  | zero => rfl
  | succ n ih =>
    simp only [Tree.survival, rootRow_liftAbs, toStochasticGame_stayProb, nextProfile_liftAbs]
    refine FinDist.expect_congr _ fun a => ?_
    rw [ih (absAfter ρ a)]
    rfl

/-- Given a sequence of trees converging to `(w, w, 0)`, extract a profile achieving `w` within
`ε` that absorbs by some finite horizon `n > 0` with probability at least `1 - ε`. -/
theorem absorbs_of_tree_seq [Nonempty I] [∀ i, Nonempty (A i)] (norm : G.Normalized)
    {ℓ w : I → ℝ} (hl : G.HasMinmaxPair ℓ)
    (Tseq : ℕ → Tree (StochActions A) none)
    (htend : Tendsto (fun k => (Tseq k).evaluate G.toStochasticGame none ℓ)
      atTop (𝓝 (w, w, (0 : ℝ))))
    {ε : ℝ} (he : 0 < ε) :
    ∃ ρ : AbsProfile A, G.Attains w ε ρ ∧
      ∃ n : ℕ, 0 < n ∧ Tree.survival G.toStochasticGame none (liftAbs ρ) n ≤ ε := by
  let v := fun k => (Tseq k).evaluate G.toStochasticGame none ℓ
  have hp : Tendsto (fun k => (v k).2.2) atTop (𝓝 0) :=
    (continuous_snd.comp continuous_snd).continuousAt.tendsto.comp htend
  have hall : ∀ᶠ k in atTop, ∀ i : I,
      w i - ε / 2 ≤ (v k).1 i - 2 * (v k).2.2 ∧
      (v k).2.1 i + 4 * Real.sqrt (Detection.rate I * (v k).2.2) ≤ w i + ε / 4 := by
    refine eventually_all.mpr fun i => ?_
    have hu : Tendsto (fun k => (v k).1 i) atTop (𝓝 (w i)) :=
      tendsto_pi_nhds.mp (continuous_fst.continuousAt.tendsto.comp htend) i
    have hz : Tendsto (fun k => (v k).2.1 i) atTop (𝓝 (w i)) :=
      tendsto_pi_nhds.mp ((continuous_fst.comp continuous_snd).continuousAt.tendsto.comp htend) i
    have h1 := (hu.sub (hp.const_mul (2 : ℝ))).eventually
      (le_mem_nhds (by linarith : w i - ε / 2 < w i - 2 * 0))
    have h2 := (hz.add (((hp.const_mul (Detection.rate I)).sqrt).const_mul 4)).eventually
      (ge_mem_nhds (by simp; linarith : w i + 4 * Real.sqrt (Detection.rate I * 0) < w i + ε / 4))
    exact h1.and h2
  obtain ⟨k, htiny, hgood⟩ := ((hp.eventually (ge_mem_nhds he)).and hall).exists
  let T := Tseq k
  have hph : 0 < ε / 4 := by positivity
  obtain ⟨U⟩ := G.sanctions norm hl hph
  obtain ⟨B, hB⟩ := G.tree_estimates norm hl hph.le U T
  let ρ := projAbs (T.run none (fun j => liftAbs (U.σ j)) B)
  refine ⟨ρ, G.attains_of_bounds (C := 2 * (T.depth : ℝ) + U.C) he ?_ ?_,
    T.depth + 1, Nat.succ_pos _, ?_⟩
  · exact fun i => (((hB i).1).enlarge (le_add_of_nonneg_right U.nonneg)).lower (hgood i).1
  · intro i τ dev
    exact (((hB i).2 τ dev).lower (by linarith only [(hgood i).2]))
  · have hreach_eq : (∑ l : T.Ends, T.reach G.toStochasticGame none (liftAbs ρ) l) =
        ∑ l : T.Ends, T.reach G.toStochasticGame none
          (T.run none (fun j => liftAbs (U.σ j)) B) l := by
      have hgen : ∀ (T' : Tree (StochActions A) none)
          (σ₁ σ₂ : Profile (StochActions A)),
          projAbs σ₁ = projAbs σ₂ →
          ∀ l : T'.Ends, T'.reach G.toStochasticGame none σ₁ l =
            T'.reach G.toStochasticGame none σ₂ l := by
        intro T'
        induction T' with
        | leaf => intros; rfl
        | node x f ih =>
          rintro σ₁ σ₂ hproj ⟨a, l⟩
          have hr : Tree.rootRow none σ₁ = Tree.rootRow none σ₂ := by
            rw [rootRow_eq_absRow, rootRow_eq_absRow, hproj]
          simp only [Tree.reach, hr]
          rw [ih a (Tree.nextProfile none σ₁ a) (Tree.nextProfile none σ₂ a)
            (by rw [projAbs_nextProfile, projAbs_nextProfile, hproj]) l]
      refine Finset.sum_congr rfl fun l _ => hgen T _ _ (projAbs_liftAbs _) l
    refine (Tree.survival_le_sum_reach G.toStochasticGame none T (liftAbs ρ)
      (Nat.le_succ _)).trans ?_
    rw [hreach_eq, Tree.realized G.toStochasticGame none _ T B ℓ]
    exact htiny

end Operators

end AbsGame

end Uniform.Phase7
