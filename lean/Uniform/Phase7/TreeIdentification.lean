/-
Copyright (c) 2026 Marcos Cardozo, UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcos Cardozo, UNIFORM Contributors
-/
module

public import Uniform.Cardozo.AbsorbingModel
public import Uniform.Cardozo.GeneralNPlayer
public import Uniform.MathEconLib991Detection

/-!
# Phase 7.2 — Arbitrary-Depth Finite-Tree Deviator Identification (`Tree.Pure`)

Closes the one-step `Tree.weighted` scope boundary in `Uniform.MathEconLib991Detection`
additively (without modifying frozen `MathEconLib991` signatures) via two complementary
arbitrary-depth finite-tree deviator-identification layers:

1. **`WeightedTree` (Arbitrary-Depth Weighted Supermartingale Detection)**:
   Generalizes `OneStepTree` from `Uniform.MathEconLib991Detection` to arbitrary finite
   inductive decision trees with player/Nature owners and marked/unmarked leaves, proving
   the Alon–Gunby–He–Shmaya–Solan (2024) `√((N - 1) * p)` bound against arbitrary
   history-dependent behavioral deviations (`WeightedTree.detection_bound`) and exact
   compatibility with `OneStepTree` (`WeightedTree.ofOneStep`).
2. **`Detection.Data` & `Tree.Pure` (Backward-Induction Contingent Pure-Plan Reduction)**:
   Proves the sharp `(1 - 1 / |I|) * b` cross-product deviator-identification bound
   (`Detection.Data.identify_finite`) and defines inductive contingent public action trees
   (`Tree`) over `Uniform.MathEconLib991.Game`, finite contingent pure plans (`Tree.Pure`),
   backward-induction dominance (`Tree.pure_best`), and full behavioral-deviation
   identification (`Tree.pure_identify`).

Modification Notice (Apache License 2.0, Section 4(b)):
Portions of Sections 2 and 3 are adapted from `Direct/Identification.lean`, `Direct/Leaves.lean`,
and `Direct/PurePlans.lean` in `mhcardozo/absorbing-games-lean` (commit
`a24927e68daff38252fcc16ad356d080651eff94`, Apache-2.0), modified by UNIFORM Contributors for
Lean 4.36.0 (`module`, `autoImplicit = false`), Mathlib v4.36.0, and direct integration with
`Uniform.MathEconLib991.Game` and `Uniform.Cardozo`. See `NOTICE`.
-/

@[expose] public noncomputable section

open Finset Uniform.MathEconLib991 Uniform.Cardozo Uniform.CardozoAbsorbing2026

namespace Uniform.Phase7

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

/-! ## 1. Arbitrary-Depth Weighted Supermartingale Decision Trees (`WeightedTree`) -/

/-- Arbitrary-depth finite decision tree with player/Nature node owners (`none` = Nature),
baseline finite branch distributions, and Boolean leaf markings. -/
inductive WeightedTree (N : ℕ) (A : Type) [Fintype A] where
  /-- Terminal leaf marked (`true`) or unmarked (`false`). -/
  | leaf (marked : Bool) : WeightedTree N A
  /-- Internal decision node with owner (`none` = Nature), baseline distribution, and children. -/
  | node (owner : Option (Fin N)) (trans : FinDist A)
      (children : A → WeightedTree N A) : WeightedTree N A

namespace WeightedTree

variable {N : ℕ} {A : Type} [Fintype A]

/-- History-dependent behavioral deviation strategy on an arbitrary-depth `WeightedTree`,
mapping the chronological list of earlier branch actions to a finite distribution on `A`. -/
abbrev DevStrategy (A : Type) [Fintype A] := List A → FinDist A

/-- Shift a behavioral deviation strategy after observing action `a` at the root. -/
def shiftDev (dev : DevStrategy A) (a : A) : DevStrategy A :=
  fun h => dev (a :: h)

/-- Baseline probability `p` of reaching a marked leaf under `trans` at every node. -/
def baselineMarkProb : WeightedTree N A → ℝ
  | .leaf marked => if marked then 1 else 0
  | .node _ tr children => tr.expect fun a => (children a).baselineMarkProb

/-- Baseline mark probability is nonnegative at every tree. -/
theorem baselineMarkProb_nonneg : ∀ T : WeightedTree N A, 0 ≤ T.baselineMarkProb
  | .leaf marked => by
    unfold baselineMarkProb
    cases marked <;> norm_num
  | .node _ tr children =>
    Finset.sum_nonneg fun a _ =>
      mul_nonneg (tr.nonneg a) (baselineMarkProb_nonneg (children a))

/-- Baseline mark probability is at most `1` at every tree. -/
theorem baselineMarkProb_le_one : ∀ T : WeightedTree N A, T.baselineMarkProb ≤ 1
  | .leaf marked => by
    unfold baselineMarkProb
    cases marked <;> norm_num
  | .node _ tr children =>
    tr.expect_le_const fun a => baselineMarkProb_le_one (children a)

/-- Edge likelihood factor `π(child) / π(parent)`, with convention `1` when `π(parent) = 0`. -/
def edgeFactor (parentProb childProb : ℝ) : ℝ :=
  if parentProb = 0 then 1 else childProb / parentProb

lemma edgeFactor_nonneg {p c : ℝ} (hp : 0 ≤ p) (hc : 0 ≤ c) : 0 ≤ edgeFactor p c := by
  unfold edgeFactor
  split_ifs with h0
  · norm_num
  · exact div_nonneg hc (le_of_lt (lt_of_le_of_ne hp (Ne.symm h0)))

/-- Update the likelihood-factor weight vector across one edge owned by `owner`. -/
def stepLambda (owner : Option (Fin N)) (parentProb childProb : ℝ)
    (lam : Fin N → ℝ) : Fin N → ℝ :=
  match owner with
  | none => lam
  | some k => fun j => if j = k then lam j * edgeFactor parentProb childProb else lam j

lemma stepLambda_nonneg (owner : Option (Fin N)) {p c : ℝ} (hp : 0 ≤ p) (hc : 0 ≤ c)
    {lam : Fin N → ℝ} (hlam : ∀ j, 0 ≤ lam j) :
    ∀ j, 0 ≤ stepLambda owner p c lam j := by
  intro j
  cases owner with
  | none => exact hlam j
  | some k =>
    dsimp only [stepLambda]
    split_ifs
    · exact mul_nonneg (hlam j) (edgeFactor_nonneg hp hc)
    · exact hlam j

/-- Update the first zero-probability draw owner across an edge `(owner, pmfVal)`. -/
def stepZeroBlame (hN : 0 < N) (zeroBlame : Option (Fin N)) (owner : Option (Fin N))
    (pmfVal : ℝ) : Option (Fin N) :=
  match zeroBlame with
  | some k => some k
  | none =>
    if pmfVal = 0 then
      match owner with
      | some k => some k
      | none => some ⟨0, hN⟩
    else none

/-- Resolve the blamed player at a leaf from `(zeroBlame, lam)`. -/
def resolveBlame (hN : 0 < N) (zeroBlame : Option (Fin N)) (lam : Fin N → ℝ) : Fin N :=
  match zeroBlame with
  | some k => k
  | none => OneStepTree.blameLeaf hN lam

/-- One-step action distribution under a unilateral deviation `dev` by player `i` at the root. -/
def nextDist (owner : Option (Fin N)) (tr : FinDist A) (i : Fin N)
    (devRoot : FinDist A) : FinDist A :=
  match owner with
  | some k => if k = i then devRoot else tr
  | none => tr

/-- Expected probability of reaching a marked leaf and blaming a player other than `i`,
tracking accumulated weights `lam` and first zero-probability draw `zeroBlame`. -/
def expectedGoodAux (hN : 0 < N) (i : Fin N) :
    WeightedTree N A → DevStrategy A → Option (Fin N) → (Fin N → ℝ) → ℝ
  | .leaf marked, _, zeroBlame, lam =>
    if marked then (if resolveBlame hN zeroBlame lam ≠ i then 1 else 0) else 0
  | .node owner tr children, dev, zeroBlame, lam =>
    let p := (WeightedTree.node owner tr children).baselineMarkProb
    (nextDist owner tr i (dev [])).expect fun a =>
      let c := (children a).baselineMarkProb
      expectedGoodAux hN i (children a) (shiftDev dev a)
        (stepZeroBlame hN zeroBlame owner (tr.pmf a))
        (stepLambda owner p c lam)

/-- Expected probability of reaching a marked leaf blamed on a player `≠ i` from the root. -/
def expectedGood (T : WeightedTree N A) (hN : 0 < N) (i : Fin N) (dev : DevStrategy A) : ℝ :=
  expectedGoodAux hN i T dev none (OneStepTree.rootLambda N)

lemma expectedGoodAux_nonneg (hN : 0 < N) (i : Fin N) :
    ∀ (T : WeightedTree N A) (dev : DevStrategy A) (zb : Option (Fin N)) (lam : Fin N → ℝ),
      0 ≤ expectedGoodAux hN i T dev zb lam
  | .leaf marked, _, zb, lam => by
    unfold expectedGoodAux
    split_ifs <;> norm_num
  | .node owner tr children, dev, zb, lam => by
    unfold expectedGoodAux
    exact Finset.sum_nonneg fun a _ =>
      mul_nonneg ((nextDist owner tr i (dev [])).nonneg a)
        (expectedGoodAux_nonneg hN i (children a) _ _ _)

/-- Once `zeroBlame = some i`, player `i` is blamed at every descendant leaf, so
`expectedGoodAux` vanishes identically. -/
lemma expectedGoodAux_eq_zero_of_zeroBlame_self (hN : 0 < N) (i : Fin N) :
    ∀ (T : WeightedTree N A) (dev : DevStrategy A) (lam : Fin N → ℝ),
      expectedGoodAux hN i T dev (some i) lam = 0
  | .leaf marked, _, _ => by
    simp [expectedGoodAux, resolveBlame]
  | .node owner tr children, dev, lam => by
    unfold expectedGoodAux
    have hcongr : ∀ a : A,
        expectedGoodAux hN i (children a) (shiftDev dev a)
          (stepZeroBlame hN (some i) owner (tr.pmf a))
          (stepLambda owner (WeightedTree.node owner tr children).baselineMarkProb
            (children a).baselineMarkProb lam) = 0 := fun a =>
      expectedGoodAux_eq_zero_of_zeroBlame_self hN i (children a) (shiftDev dev a) _
    rw [FinDist.expect_congr _ hcongr, FinDist.expect_const]

/-- If `T.baselineMarkProb = 0` and no zero-probability draw has occurred yet (`zb = none`),
then `expectedGoodAux` vanishes identically for every behavioral deviation `dev`. -/
lemma expectedGoodAux_eq_zero_of_prob_zero (hN : 0 < N) (i : Fin N) :
    ∀ (T : WeightedTree N A) (dev : DevStrategy A) (lam : Fin N → ℝ),
      T.baselineMarkProb = 0 →
      expectedGoodAux hN i T dev none lam = 0
  | .leaf marked, _, _, hp0 => by
    cases marked with
    | false => simp [expectedGoodAux]
    | true => simp [baselineMarkProb] at hp0
  | .node owner tr children, dev, lam, hp0 => by
    unfold expectedGoodAux
    have hsum0 : ∑ a : A, tr.pmf a * (children a).baselineMarkProb = 0 := hp0
    have hall0 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
      mul_nonneg (tr.nonneg a) (baselineMarkProb_nonneg (children a))).mp hsum0
    unfold FinDist.expect
    refine Finset.sum_eq_zero fun a _ => ?_
    dsimp only
    by_cases hnd0 : (nextDist owner tr i (dev [])).pmf a = 0
    · rw [hnd0, zero_mul]
    · by_cases htr0 : tr.pmf a = 0
      · have howner : owner = some i := by
          cases owner with
          | none => exact absurd htr0 hnd0
          | some k =>
            dsimp only [nextDist] at hnd0
            by_cases hki : k = i
            · exact congrArg some hki
            · simp [hki, htr0] at hnd0
        have hzb : stepZeroBlame hN none owner (tr.pmf a) = some i := by
          simp [stepZeroBlame, htr0, howner]
        rw [hzb, expectedGoodAux_eq_zero_of_zeroBlame_self, mul_zero]
      · have hchild0 : (children a).baselineMarkProb = 0 :=
          (mul_eq_zero.mp (hall0 a (Finset.mem_univ a))).resolve_left htr0
        have hzb : stepZeroBlame hN none owner (tr.pmf a) = none := by
          simp [stepZeroBlame, htr0]
        rw [hzb, expectedGoodAux_eq_zero_of_prob_zero hN i (children a) _ _ hchild0, mul_zero]

/-- Core weighted supermartingale dominance for arbitrary-depth `WeightedTree`:
for any `c > 0` and incoming weights `lam` (`∀ j, 0 ≤ lam j`, `0 < lam i`),
`2 * c * expectedGoodAux hN i T dev none lam ≤ potential i c T.baselineMarkProb lam`. -/
theorem two_mul_expectedGoodAux_le_potential (hN : 0 < N) (i : Fin N) {c : ℝ} (hc : 0 < c) :
    ∀ (T : WeightedTree N A) (dev : DevStrategy A) (lam : Fin N → ℝ),
      (∀ j, 0 ≤ lam j) → 0 < lam i →
      2 * c * expectedGoodAux hN i T dev none lam ≤
        OneStepTree.potential i c T.baselineMarkProb lam
  | .leaf marked, _, lam, hlam_nn, hlam_i => by
    cases marked with
    | false =>
      simp only [expectedGoodAux, Bool.false_eq_true, ↓reduceIte, mul_zero,
        baselineMarkProb, OneStepTree.potential, zero_add]
      exact Finset.sum_nonneg fun j _ => hlam_nn j
    | true =>
      simp only [expectedGoodAux, ↓reduceIte, baselineMarkProb, OneStepTree.potential,
        one_ne_zero, mul_one]
      split_ifs with hbl
      · rw [mul_one]
        let k := resolveBlame hN none lam
        have hki : k ≠ i := hbl
        have hk_ge : lam i ≤ lam k := OneStepTree.blameLeaf_spec hN lam i
        have hk_mem : k ∈ Finset.univ.erase i :=
          Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩
        have hsum_ge : lam k ≤ ∑ j ∈ Finset.univ.erase i, lam j :=
          Finset.single_le_sum (fun j _ => hlam_nn j) hk_mem
        have hamgm := OneStepTree.two_mul_le_sq_div_add (c := c) hlam_i
        linarith
      · rw [mul_zero]
        exact add_nonneg (div_nonneg (sq_nonneg c) (le_of_lt hlam_i))
          (Finset.sum_nonneg fun j _ => hlam_nn j)
  | .node owner tr children, dev, lam, hlam_nn, hlam_i => by
    let p := (WeightedTree.node owner tr children).baselineMarkProb
    by_cases hp0 : p = 0
    · have h0 := expectedGoodAux_eq_zero_of_prob_zero hN i
        (.node owner tr children) dev lam hp0
      rw [h0, mul_zero]
      unfold OneStepTree.potential
      rw [show (WeightedTree.node owner tr children).baselineMarkProb = p from rfl, hp0]
      simp only [↓reduceIte, zero_add]
      exact Finset.sum_nonneg fun j _ => hlam_nn j
    · have hp_pos : 0 < p :=
        lt_of_le_of_ne (baselineMarkProb_nonneg (.node owner tr children)) (Ne.symm hp0)
      unfold expectedGoodAux
      rw [← FinDist.expect_mul_const]
      let d := nextDist owner tr i (dev [])
      have hbranch : ∀ a : A,
          d.pmf a * (2 * c * expectedGoodAux hN i (children a) (shiftDev dev a)
            (stepZeroBlame hN none owner (tr.pmf a))
            (stepLambda owner p (children a).baselineMarkProb lam)) ≤
          d.pmf a * OneStepTree.potential i c (children a).baselineMarkProb
            (stepLambda owner p (children a).baselineMarkProb lam) := by
        intro a
        by_cases hda0 : d.pmf a = 0
        · rw [hda0, zero_mul, zero_mul]
        have hda_pos : 0 < d.pmf a := lt_of_le_of_ne (d.nonneg a) (Ne.symm hda0)
        refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hda_pos)
        let ca := (children a).baselineMarkProb
        let lam' := stepLambda owner p ca lam
        have hca_nn : 0 ≤ ca := baselineMarkProb_nonneg (children a)
        have hlam'_nn : ∀ j, 0 ≤ lam' j :=
          stepLambda_nonneg owner (le_of_lt hp_pos) hca_nn hlam_nn
        have hpot_nn : 0 ≤ OneStepTree.potential i c ca lam' := by
          unfold OneStepTree.potential
          split_ifs with hca0
          · exact add_nonneg le_rfl (Finset.sum_nonneg fun j _ => hlam'_nn j)
          · have hca_pos : 0 < ca := lt_of_le_of_ne hca_nn (Ne.symm hca0)
            have hlam'_i_pos : 0 < lam' i := by
              cases owner with
              | none => exact hlam_i
              | some k =>
                dsimp only [lam', stepLambda]
                split_ifs
                · unfold edgeFactor
                  rw [ite_eq_right hp0]
                  exact mul_pos hlam_i (div_pos hca_pos hp_pos)
                · exact hlam_i
            exact add_nonneg (div_nonneg (mul_nonneg (sq_nonneg c) hca_nn) (le_of_lt hlam'_i_pos))
              (Finset.sum_nonneg fun j _ => hlam'_nn j)
        by_cases htr0 : tr.pmf a = 0
        · have howner : owner = some i := by
            cases owner with
            | none => exact absurd htr0 hda0
            | some k =>
              dsimp only [d, nextDist] at hda0
              by_cases hki : k = i
              · exact congrArg some hki
              · simp [hki, htr0] at hda0
          have hzb : stepZeroBlame hN none owner (tr.pmf a) = some i := by
            simp [stepZeroBlame, htr0, howner]
          rw [hzb, expectedGoodAux_eq_zero_of_zeroBlame_self, mul_zero]
          exact hpot_nn
        · have hzb : stepZeroBlame hN none owner (tr.pmf a) = none := by
            simp [stepZeroBlame, htr0]
          rw [hzb]
          by_cases hca0 : ca = 0
          · rw [expectedGoodAux_eq_zero_of_prob_zero hN i (children a) _ _ hca0, mul_zero]
            exact hpot_nn
          · have hca_pos : 0 < ca := lt_of_le_of_ne hca_nn (Ne.symm hca0)
            have hlam'_i_pos : 0 < lam' i := by
              cases owner with
              | none => exact hlam_i
              | some k =>
                dsimp only [lam', stepLambda]
                split_ifs
                · unfold edgeFactor
                  rw [ite_eq_right hp0]
                  exact mul_pos hlam_i (div_pos hca_pos hp_pos)
                · exact hlam_i
            exact two_mul_expectedGoodAux_le_potential hN i hc (children a) (shiftDev dev a)
              lam' hlam'_nn hlam'_i_pos
      have hstep1 : d.expect (fun a => 2 * c * expectedGoodAux hN i (children a) (shiftDev dev a)
            (stepZeroBlame hN none owner (tr.pmf a))
            (stepLambda owner p (children a).baselineMarkProb lam)) ≤
          d.expect (fun a => OneStepTree.potential i c (children a).baselineMarkProb
            (stepLambda owner p (children a).baselineMarkProb lam)) :=
        Finset.sum_le_sum fun a _ => hbranch a
      refine le_trans hstep1 ?_
      change d.expect _ ≤ OneStepTree.potential i c p lam
      have hparent : OneStepTree.potential i c p lam =
          c ^ 2 * p / lam i + ∑ j ∈ Finset.univ.erase i, lam j := by
        unfold OneStepTree.potential
        rw [ite_eq_right hp0]
      rw [hparent]
      cases hown : owner with
      | none =>
        have hd : d = tr := by simp [d, nextDist, hown]
        rw [hd]
        have hpt : ∀ a : A,
            OneStepTree.potential i c (children a).baselineMarkProb
              (stepLambda none p (children a).baselineMarkProb lam) =
            (c ^ 2 / lam i) * (children a).baselineMarkProb +
              ∑ j ∈ Finset.univ.erase i, lam j := by
          intro a
          unfold OneStepTree.potential stepLambda
          by_cases hca : (children a).baselineMarkProb = 0
          · simp [hca]
          · simp only [hca, ↓reduceIte]; ring
        rw [FinDist.expect_congr _ hpt, FinDist.expect_add, FinDist.expect_mul_const,
          FinDist.expect_const]
        have hp_def : tr.expect (fun a => (children a).baselineMarkProb) = p := by
          simp [p, baselineMarkProb]
        rw [hp_def]
        linarith [show (c ^ 2 / lam i) * p = c ^ 2 * p / lam i by ring]
      | some k =>
        by_cases hki : k = i
        · subst hki
          refine d.expect_le_const fun a => ?_
          unfold OneStepTree.potential
          have hsum_eq : ∑ j ∈ Finset.univ.erase k,
              stepLambda (some k) p (children a).baselineMarkProb lam j =
              ∑ j ∈ Finset.univ.erase k, lam j :=
            Finset.sum_congr rfl fun j hj => by
              simp [stepLambda, Finset.ne_of_mem_erase hj]
          rw [hsum_eq]
          by_cases hca0 : (children a).baselineMarkProb = 0
          · simp only [hca0, ↓reduceIte, zero_add]
            have hnn : 0 ≤ c ^ 2 * p / lam k :=
              div_nonneg (mul_nonneg (sq_nonneg c) (le_of_lt hp_pos)) (le_of_lt hlam_i)
            linarith
          · simp only [hca0, ↓reduceIte]
            have hli : stepLambda (some k) p (children a).baselineMarkProb lam k =
                lam k * ((children a).baselineMarkProb / p) := by
              simp [stepLambda, edgeFactor, hp0]
            rw [hli]
            have heq : c ^ 2 * (children a).baselineMarkProb /
                (lam k * ((children a).baselineMarkProb / p)) = c ^ 2 * p / lam k := by
              have hlk : lam k ≠ 0 := ne_of_gt hlam_i
              field_simp [hlk, hp0, hca0]
            rw [heq]
        · have hd : d = tr := by simp [d, nextDist, hown, hki]
          rw [hd]
          have hk_mem : k ∈ Finset.univ.erase i :=
            Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩
          have hpt : ∀ a : A,
              OneStepTree.potential i c (children a).baselineMarkProb
                (stepLambda (some k) p (children a).baselineMarkProb lam) =
              (c ^ 2 / lam i + lam k / p) * (children a).baselineMarkProb +
                ∑ j ∈ (Finset.univ.erase i).erase k, lam j := by
            intro a
            unfold OneStepTree.potential
            have hli : stepLambda (some k) p (children a).baselineMarkProb lam i = lam i := by
              simp [stepLambda, Ne.symm hki]
            rw [hli]
            have hsum_split : ∑ j ∈ Finset.univ.erase i,
                stepLambda (some k) p (children a).baselineMarkProb lam j =
                lam k * ((children a).baselineMarkProb / p) +
                  ∑ j ∈ (Finset.univ.erase i).erase k, lam j := by
              rw [← Finset.add_sum_erase (Finset.univ.erase i) _ hk_mem]
              congr 1
              · simp [stepLambda, edgeFactor, hp0]
              · refine Finset.sum_congr rfl fun j hj => ?_
                simp [stepLambda, (Finset.mem_erase.mp hj).1]
            rw [hsum_split]
            by_cases hca0 : (children a).baselineMarkProb = 0
            · simp [hca0]
            · simp only [hca0, ↓reduceIte]; ring
          rw [FinDist.expect_congr _ hpt, FinDist.expect_add, FinDist.expect_mul_const,
            FinDist.expect_const]
          have hp_def : tr.expect (fun a => (children a).baselineMarkProb) = p := by
            simp [p, baselineMarkProb]
          rw [hp_def]
          have hsum_lam : lam k + ∑ j ∈ (Finset.univ.erase i).erase k, lam j =
              ∑ j ∈ Finset.univ.erase i, lam j :=
            Finset.add_sum_erase (Finset.univ.erase i) lam hk_mem
          have hmul_p : (c ^ 2 / lam i + lam k / p) * p = c ^ 2 * p / lam i + lam k := by
            field_simp [hp0, ne_of_gt hlam_i]
          linarith

/-- **Arbitrary-Depth Alon–Gunby–He–Shmaya–Solan (2024) Weighted Supermartingale Bound:**
Closes the one-step scope boundary of `Uniform.MathEconLib991Detection` for arbitrary finite
decision trees `T : WeightedTree N A` and arbitrary history-dependent behavioral deviations
`dev : DevStrategy A`. -/
theorem detection_bound (T : WeightedTree N A) (hN : 0 < N) (i : Fin N)
    (dev : DevStrategy A) :
    T.expectedGood hN i dev ≤ Real.sqrt (((N : ℝ) - 1) * T.baselineMarkProb) := by
  by_cases hN1 : N = 1
  · subst hN1
    have hzero : ∀ (T' : WeightedTree 1 A) (d : DevStrategy A) (zb : Option (Fin 1))
        (lam : Fin 1 → ℝ), expectedGoodAux hN i T' d zb lam = 0 := by
      intro T'
      induction T' with
      | leaf marked =>
        intro d zb lam
        have hbl : resolveBlame hN zb lam = i := Subsingleton.elim _ _
        unfold expectedGoodAux
        simp [hbl]
      | node owner tr children ih =>
        intro d zb lam
        unfold expectedGoodAux
        rw [FinDist.expect_congr _ fun a => ih a _ _ _, FinDist.expect_const]
    unfold expectedGood
    rw [hzero]
    have hsub : ((1 : ℕ) : ℝ) - 1 = 0 := by norm_num
    rw [hsub, zero_mul, Real.sqrt_zero]
  · have hN2 : 2 ≤ N := by omega
    by_cases hp0 : T.baselineMarkProb = 0
    · unfold expectedGood
      rw [expectedGoodAux_eq_zero_of_prob_zero hN i T dev _ hp0, hp0, mul_zero, Real.sqrt_zero]
    · have hp : 0 < T.baselineMarkProb :=
        lt_of_le_of_ne (baselineMarkProb_nonneg T) (Ne.symm hp0)
      have hm : 0 < (N : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
        linarith
      refine OneStepTree.prob_bound_of_quadratic hp hm fun c hc => ?_
      have hsup := two_mul_expectedGoodAux_le_potential hN i hc T dev (OneStepTree.rootLambda N)
        (fun _ => zero_le_one) zero_lt_one
      have hpot : OneStepTree.potential i c T.baselineMarkProb (OneStepTree.rootLambda N) =
          c ^ 2 * T.baselineMarkProb + ((N : ℝ) - 1) := by
        unfold OneStepTree.potential
        rw [ite_eq_right hp0]
        have hli : OneStepTree.rootLambda N i = 1 := rfl
        rw [hli, div_one]
        have hsum : ∑ j ∈ Finset.univ.erase i, OneStepTree.rootLambda N j = (N : ℝ) - 1 :=
          OneStepTree.sum_erase_one i hN
        rw [hsum]
      rw [hpot] at hsup
      exact hsup

/-- Canonical embedding of a `OneStepTree N A` from `Uniform.MathEconLib991Detection` into an
arbitrary-depth `WeightedTree N A`. -/
def ofOneStep (T : OneStepTree N A) : WeightedTree N A :=
  .node T.owner T.trans fun a => .leaf (T.marked a)

/-- `ofOneStep` preserves `baselineMarkProb` identically. -/
theorem ofOneStep_baselineMarkProb (T : OneStepTree N A) :
    (ofOneStep T).baselineMarkProb = T.baselineMarkProb := by
  unfold ofOneStep baselineMarkProb OneStepTree.baselineMarkProb OneStepTree.markIndicator
  rfl

/-- `ofOneStep` agrees identically with `OneStepTree.goodIndicator` expectation for any one-step
deviation distribution `devRoot : FinDist A`. -/
theorem ofOneStep_expectedGood (T : OneStepTree N A) (hN : 0 < N) (i : Fin N)
    (devRoot : FinDist A) :
    (ofOneStep T).expectedGood hN i (fun _ => devRoot) =
      (T.nextDist i devRoot).expect (fun a => T.goodIndicator hN i a) := by
  unfold ofOneStep expectedGood expectedGoodAux
  change (T.nextDist i devRoot).expect _ = _
  refine FinDist.expect_congr _ fun a => ?_
  dsimp only [expectedGoodAux, baselineMarkProb]
  have hmi : (if T.marked a = true then (1 : ℝ) else 0) = T.markIndicator a := rfl
  have hp : (T.trans.expect fun b => if T.marked b = true then (1 : ℝ) else 0) =
      T.baselineMarkProb := rfl
  rw [hp, hmi]
  have hlam : stepLambda T.owner T.baselineMarkProb (T.markIndicator a)
      (OneStepTree.rootLambda N) = T.leafLambda a := rfl
  rw [hlam]
  by_cases hm : T.marked a = true
  · simp only [hm, ↓reduceIte, OneStepTree.goodIndicator]
    have hbl : resolveBlame hN (stepZeroBlame hN none T.owner (T.trans.pmf a)) (T.leafLambda a) =
        T.blameAtLeaf hN a := by
      unfold stepZeroBlame resolveBlame OneStepTree.blameAtLeaf
      by_cases hpz : T.trans.pmf a = 0
      · simp only [hpz, ↓reduceIte]
        cases T.owner <;> rfl
      · simp [hpz]
    rw [hbl]
  · simp [hm, OneStepTree.goodIndicator]

end WeightedTree

/-! ## 2. Alon–Gunby–He–Shmaya–Solan `(1 - 1/|I|) * b` Finite-Leaf Identification (`Detection`) -/

namespace Detection

/-- Sharp multi-player Cauchy–Schwarz rate `1 - 1 / |I|` from Alon–Gunby–He–Shmaya–Solan (2024)
and Cardozo (2026, §2): vanishes when `|I| = 1` and strictly improves `1` to `(n - 1) / n`. -/
def rate (I : Type) [Fintype I] : ℝ :=
  1 - 1 / (Fintype.card I : ℝ)

/-- `rate I` is nonnegative whenever `I` is nonempty. -/
theorem rate_nonneg (I : Type) [Fintype I] [Nonempty I] : 0 ≤ rate I := by
  have h1 : (1 : ℝ) ≤ (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos (α := I)
  exact sub_nonneg.mpr (div_le_one_of_le₀ h1 (by positivity))

/-- `rate I ≤ 1` for every finite player type `I`. -/
theorem rate_le_one (I : Type) [Fintype I] : rate I ≤ 1 := by
  unfold rate
  have hnn : 0 ≤ 1 / (Fintype.card I : ℝ) := div_nonneg zero_le_one (Nat.cast_nonneg _)
  linarith

section CrossBound

variable {I J : Type} [Fintype I] [Fintype J]

/-- Off-diagonal cross-player weight sum `∑_{i(j) ≠ i(k)} w_j w_k`. -/
def cross [DecidableEq I] (i : J → I) (w : J → ℝ) : ℝ :=
  ∑ j : J, ∑ k : J, if i j ≠ i k then w j * w k else 0

/-- Total weight grouped by player `r : I`. -/
def group [DecidableEq I] (i : J → I) (w : J → ℝ) (r : I) : ℝ :=
  ∑ j : J, if i j = r then w j else 0

lemma group_sum [DecidableEq I] (i : J → I) (w : J → ℝ) :
    (∑ r : I, group i w r) = ∑ j : J, w j := by
  unfold group
  rw [Finset.sum_comm]
  simp

lemma cross_eq [DecidableEq I] (i : J → I) (w : J → ℝ) :
    cross i w = (∑ j : J, w j) ^ 2 - ∑ r : I, (group i w r) ^ 2 := by
  have hdiag : (∑ r : I, (group i w r) ^ 2) =
      ∑ j : J, ∑ k : J, if i j = i k then w j * w k else 0 := by
    simp only [group, sq, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [ite_mul, mul_ite, eq_comm]
  rw [hdiag, sq, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
  unfold cross
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => by by_cases h : i j = i k <;> simp [h]

/-- Cauchy–Schwarz bound `cross i w ≤ (1 - 1 / |I|) * (∑ w_j)^2`. -/
theorem cross_bound [DecidableEq I] [Nonempty I] (i : J → I) (w : J → ℝ) :
    cross i w ≤ rate I * (∑ j : J, w j) ^ 2 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : I => (1 : ℝ)) (group i w)
  simp only [one_mul, group_sum, one_pow, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one] at hcs
  have hpos : (0 : ℝ) < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos (α := I)
  rw [cross_eq, rate, sub_mul, one_mul, one_div, ← div_eq_inv_mul]
  exact sub_le_sub_left ((div_le_iff₀ hpos).mpr (by rw [mul_comm]; exact hcs)) _

/-- Weight missed when blaming player `r : I`. -/
def miss [DecidableEq I] (i : J → I) (w : J → ℝ) (r : I) : ℝ :=
  ∑ j : J, if r ≠ i j then w j else 0

lemma miss_eq [DecidableEq I] (i : J → I) (w : J → ℝ) (r : I) :
    miss i w r = (∑ j : J, w j) - group i w r := by
  unfold miss group
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : i j = r
  · simp [h]
  · simp [h, Ne.symm h]

lemma miss_sq [DecidableEq I] (i : J → I) (w : J → ℝ) (hnn : ∀ j, 0 ≤ w j) {r : I}
    (hbest : ∀ k : I, group i w k ≤ group i w r) :
    (miss i w r) ^ 2 ≤ cross i w := by
  have hgp : ∀ k : I, 0 ≤ group i w k := fun k =>
    Finset.sum_nonneg fun j _ => by
      split_ifs
      · exact hnn j
      · exact le_rfl
  have hmiss_nn : 0 ≤ miss i w r :=
    Finset.sum_nonneg fun j _ => by
      split_ifs
      · exact hnn j
      · exact le_rfl
  have h1 : (∑ k : I, (group i w k) ^ 2) ≤ (∑ j : J, w j) * group i w r := by
    rw [← group_sum i w, Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_left (hbest k) (hgp k)
  rw [miss_eq, cross_eq]
  rw [miss_eq] at hmiss_nn
  nlinarith [hgp r]

end CrossBound

/-- Abstract finite-leaf deviator-identification problem over deviation scenarios `S`, players `I`,
and public leaves `L`, carrying the algebraic product identity
`prob j l * prob k l = base l * both j k l` whenever `name j ≠ name k`. -/
structure Data (S I L : Type) [Fintype L] where
  /-- Deviating player associated with scenario `s : S`. -/
  name : S → I
  /-- Baseline compliance probability of reaching leaf `l : L`. -/
  base : L → ℝ
  /-- Single-deviator probability of reaching leaf `l` under scenario `s`. -/
  prob : S → L → ℝ
  /-- Simultaneous two-deviator probability of reaching leaf `l`. -/
  both : S → S → L → ℝ
  /-- Baseline leaf probabilities are nonnegative. -/
  base_nn : ∀ l, 0 ≤ base l
  /-- Single-deviator leaf probabilities are nonnegative. -/
  nn : ∀ j l, 0 ≤ prob j l
  /-- Joint two-deviator leaf probabilities are nonnegative. -/
  joint_nn : ∀ j k l, 0 ≤ both j k l
  /-- Joint two-deviator leaf probabilities sum to at most `1`. -/
  total : ∀ j k, (∑ l : L, both j k l) ≤ 1
  /-- Independent unilateral product identity at every leaf (including null leaves). -/
  pair : ∀ j k, name j ≠ name k → ∀ l, prob j l * prob k l = base l * both j k l

namespace Data

variable {S I L J : Type} [Fintype I] [Nonempty I] [Fintype L] [Fintype J]
variable (D : Data S I L)

/-- Misidentified leaf probability under deterministic blame `b : L → I` in scenario `s`. -/
def loss [DecidableEq I] (b : L → I) (s : S) : ℝ :=
  ∑ l : L, if b l ≠ D.name s then D.prob s l else 0

/-- Randomized error benchmark `√((1 - 1 / |I|) * ∑_l base(l))`. -/
def err : ℝ :=
  Real.sqrt (rate I * ∑ l : L, D.base l)

/-- Prior-weighted Bayes blame bound: for any nonnegative weights `w : J → ℝ` over a finite
family `f : J → S`, some deterministic blame `b : L → I` achieves `≤ D.err * ∑ w_j`. -/
theorem prior [DecidableEq I] (f : J → S) {w : J → ℝ} (hw : ∀ j, 0 ≤ w j) :
    ∃ b : L → I, (∑ j : J, w j * D.loss b (f j)) ≤ D.err * ∑ j : J, w j := by
  let wt : L → J → ℝ := fun l j => w j * D.prob (f j) l
  let co : L → ℝ := fun l =>
    ∑ j : J, ∑ k : J,
      if D.name (f j) ≠ D.name (f k) then w j * w k * D.both (f j) (f k) l else 0
  have hco_nn : ∀ l : L, 0 ≤ co l := fun l =>
    Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => by
      split_ifs
      · exact mul_nonneg (mul_nonneg (hw j) (hw k)) (D.joint_nn _ _ l)
      · exact le_rfl
  have hco_tot : (∑ l : L, co l) ≤ rate I * (∑ j : J, w j) ^ 2 := by
    refine le_trans ?_ (cross_bound (D.name ∘ f) w)
    dsimp only [co, cross, Function.comp_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun k _ => ?_
    by_cases hne : D.name (f j) ≠ D.name (f k)
    · rw [ite_eq_left hne]
      refine le_trans (Finset.sum_le_sum fun l _ => le_of_eq (ite_eq_left hne)) ?_
      rw [← Finset.mul_sum]
      exact mul_le_of_le_one_right (mul_nonneg (hw j) (hw k)) (D.total _ _)
    · rw [ite_eq_right hne, Finset.sum_eq_zero fun l _ => ite_eq_right hne]
  have hco_id : ∀ l : L, cross (D.name ∘ f) (wt l) = D.base l * co l := by
    intro l
    dsimp only [cross, co, wt, Function.comp_apply]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs with hne
    · have he := D.pair _ _ hne l
      linear_combination (w j * w k) * he
    · rw [mul_zero]
  have hpick : ∀ l : L, ∃ r : I, ∀ k : I,
      group (D.name ∘ f) (wt l) k ≤ group (D.name ∘ f) (wt l) r := by
    intro l
    obtain ⟨r, _, hr⟩ :=
      Finset.exists_max_image Finset.univ (group (D.name ∘ f) (wt l)) Finset.univ_nonempty
    exact ⟨r, fun k => hr k (Finset.mem_univ k)⟩
  choose b hb using hpick
  refine ⟨b, ?_⟩
  have hloss_sum : (∑ j : J, w j * D.loss b (f j)) =
      ∑ l : L, miss (D.name ∘ f) (wt l) (b l) := by
    simp only [loss, miss, wt, Function.comp_apply, Finset.mul_sum, mul_ite, mul_zero]
    rw [Finset.sum_comm]
  rw [hloss_sum]
  calc ∑ l : L, miss (D.name ∘ f) (wt l) (b l)
      ≤ ∑ l : L, Real.sqrt (D.base l) * Real.sqrt (co l) := by
        refine Finset.sum_le_sum fun l _ => ?_
        have hsq := miss_sq (D.name ∘ f) (wt l)
          (fun j => mul_nonneg (hw j) (D.nn _ _)) (hb l)
        rw [hco_id l] at hsq
        rw [← Real.sqrt_mul (D.base_nn l)]
        exact Real.le_sqrt_of_sq_le hsq
    _ ≤ Real.sqrt (∑ l : L, D.base l) * Real.sqrt (∑ l : L, co l) :=
        Real.sum_sqrt_mul_sqrt_le Finset.univ D.base_nn hco_nn
    _ ≤ Real.sqrt (∑ l : L, D.base l) * Real.sqrt (rate I * (∑ j : J, w j) ^ 2) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hco_tot) (Real.sqrt_nonneg _)
    _ = D.err * ∑ j : J, w j := by
        rw [Real.sqrt_mul (rate_nonneg I), Real.sqrt_sq (Finset.sum_nonneg fun j _ => hw j)]
        unfold err
        rw [Real.sqrt_mul (rate_nonneg I)]
        ring

/-- Minimax existence of a leaf-wise randomized blame `δ : L → I → ℝ` (`0 ≤ δ l i`,
`∑_i δ l i = 1`) achieving expected misidentification `≤ D.err` across any finite family
`f : J → S`, proved via geometric Hahn–Banach separation. -/
theorem finite_randomized (f : J → S) :
    ∃ δ : L → I → ℝ,
      (∀ l i, 0 ≤ δ l i) ∧ (∀ l, ∑ i : I, δ l i = 1) ∧
      ∀ j : J, ∑ l : L, (1 - δ l (D.name (f j))) * D.prob (f j) l ≤ D.err := by
  classical
  let RandBlame : Set (L → I → ℝ) :=
    {δ | (∀ l i, 0 ≤ δ l i) ∧ (∀ l, ∑ i : I, δ l i = 1)}
  let errMap : (L → I → ℝ) → J → ℝ := fun δ j =>
    ∑ l : L, (1 - δ l (D.name (f j))) * D.prob (f j) l
  have hRand_comp : IsCompact RandBlame := by
    let Box : Set (L → I → ℝ) :=
      Set.univ.pi fun _ => Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1
    have hBox : IsCompact Box :=
      isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
    have hSub : RandBlame ⊆ Box := fun δ hδ l _ i _ =>
      ⟨hδ.1 l i, by
        have hle := Finset.single_le_sum (fun r _ => hδ.1 l r) (Finset.mem_univ i)
        linarith [hδ.2 l]⟩
    have hClosed : IsClosed RandBlame := by
      have h1 : IsClosed {δ : L → I → ℝ | ∀ l i, 0 ≤ δ l i} := by
        have heq : {δ : L → I → ℝ | ∀ l i, 0 ≤ δ l i} =
            ⋂ l : L, ⋂ i : I, {δ | 0 ≤ δ l i} := by ext δ; simp
        rw [heq]
        exact isClosed_iInter fun l => isClosed_iInter fun i =>
          isClosed_le continuous_const ((continuous_apply i).comp (continuous_apply l))
      have h2 : IsClosed {δ : L → I → ℝ | ∀ l, ∑ i : I, δ l i = 1} := by
        have heq : {δ : L → I → ℝ | ∀ l, ∑ i : I, δ l i = 1} =
            ⋂ l : L, {δ | ∑ i : I, δ l i = 1} := by ext δ; simp
        rw [heq]
        exact isClosed_iInter fun l => isClosed_eq
          (continuous_finsetSum Finset.univ fun i _ =>
            (continuous_apply i).comp (continuous_apply l))
          continuous_const
      exact h1.inter h2
    exact hBox.of_isClosed_subset hClosed hSub
  have hRand_conv : Convex ℝ RandBlame := by
    intro δ₁ h₁ δ₂ h₂ a b ha hb hab
    refine ⟨fun l i => add_nonneg (mul_nonneg ha (h₁.1 l i)) (mul_nonneg hb (h₂.1 l i)),
      fun l => ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h₁.2 l, h₂.2 l]
    linarith
  have herr_cont : Continuous errMap := by
    refine continuous_pi fun j =>
      continuous_finsetSum Finset.univ fun l _ => ?_
    have h0 : Continuous fun δ : L → I → ℝ => δ l (D.name (f j)) :=
      (continuous_apply (D.name (f j))).comp (continuous_apply l)
    exact (continuous_const.sub h0).mul continuous_const
  let K : Set (J → ℝ) := errMap '' RandBlame
  let Q : Set (J → ℝ) := {v : J → ℝ | ∀ j : J, v j ≤ D.err}
  have hK_comp : IsCompact K := hRand_comp.image herr_cont
  have hK_conv : Convex ℝ K := by
    rintro _ ⟨δ₁, h₁, rfl⟩ _ ⟨δ₂, h₂, rfl⟩ a b ha hb hab
    refine ⟨a • δ₁ + b • δ₂, hRand_conv h₁ h₂ ha hb hab, ?_⟩
    ext j
    dsimp only [errMap]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    have h1 : 1 - (a * δ₁ l (D.name (f j)) + b * δ₂ l (D.name (f j))) =
        a * (1 - δ₁ l (D.name (f j))) + b * (1 - δ₂ l (D.name (f j))) := by
      linear_combination -hab
    rw [h1]; ring
  have hQ_conv : Convex ℝ Q := by
    intro v₁ h₁ v₂ h₂ a b ha hb hab j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc a * v₁ j + b * v₂ j
        ≤ a * D.err + b * D.err :=
          add_le_add (mul_le_mul_of_nonneg_left (h₁ j) ha) (mul_le_mul_of_nonneg_left (h₂ j) hb)
      _ = (a + b) * D.err := by ring
      _ = D.err := by rw [hab, one_mul]
  have hQ_closed : IsClosed Q := by
    have heq : Q = ⋂ j : J, {v : J → ℝ | v j ≤ D.err} := by ext v; simp [Q]
    rw [heq]
    exact isClosed_iInter fun j => isClosed_le (continuous_apply j) continuous_const
  have hnot_disj : ¬ Disjoint K Q := by
    intro hDisj
    obtain ⟨φ, u, v, hφu, huv, hφv⟩ :=
      geometric_hahn_banach_compact_closed hK_conv hK_comp hQ_conv hQ_closed hDisj
    let w : J → ℝ := fun j => -φ (Pi.single j 1)
    have hφ_eq : ∀ y : J → ℝ, φ y = -∑ j : J, w j * y j := by
      intro y
      have hy : y = ∑ j : J, y j • Pi.single j (1 : ℝ) := by
        ext j'; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hy]
      rw [map_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, smul_eq_mul]
      dsimp only [w]; ring
    have hw_nn : ∀ j : J, 0 ≤ w j := by
      intro j
      by_contra hneg
      have hlt : w j < 0 := not_le.mp hneg
      let base : J → ℝ := fun _ => D.err
      have hfv_base : v < φ base := hφv base (fun _ => le_rfl)
      let r : ℝ := (φ base - v + 1) / (-w j)
      have hr_pos : 0 < r := div_pos (by linarith) (by linarith)
      let y : J → ℝ := base - r • Pi.single j 1
      have hyQ : y ∈ Q := by
        intro j'
        dsimp only [y, base]
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
        split_ifs <;> linarith
      have hfv_y := hφv y hyQ
      have hfy : φ y = φ base + r * w j := by
        dsimp only [y]
        rw [map_sub, map_smul, smul_eq_mul]
        dsimp only [w]; ring
      have hcalc : r * w j = -(φ base - v + 1) := by
        dsimp only [r]
        have hne : -w j ≠ 0 := by linarith
        have := div_mul_cancel₀ (φ base - v + 1) hne
        linarith
      linarith
    obtain ⟨b, hb⟩ := D.prior f hw_nn
    let δb : L → I → ℝ := fun l i => if b l = i then 1 else 0
    have hδb_mem : δb ∈ RandBlame := by
      refine ⟨fun l i => by dsimp only [δb]; split_ifs <;> norm_num, fun l => ?_⟩
      dsimp only [δb]
      rw [Finset.sum_eq_single (b l)]
      · simp
      · intro i _ hi; simp [Ne.symm hi]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    have herr_eq : ∀ j : J, errMap δb j = D.loss b (f j) := by
      intro j
      dsimp only [errMap, loss, δb]
      refine Finset.sum_congr rfl fun l _ => ?_
      by_cases hbl : b l = D.name (f j) <;> simp [hbl]
    have h1 := hφu (errMap δb) ⟨δb, hδb_mem, rfl⟩
    have h2 := hφv (fun _ => D.err) (fun _ => le_rfl)
    rw [hφ_eq] at h1 h2
    simp_rw [herr_eq] at h1
    have hsum_err : (∑ j : J, w j * D.err) = D.err * ∑ j : J, w j := by
      rw [← Finset.sum_mul, mul_comm]
    rw [hsum_err] at h2
    linarith
  rw [Set.not_disjoint_iff] at hnot_disj
  obtain ⟨_, ⟨δ, hδ_mem, rfl⟩, hδ_le⟩ := hnot_disj
  exact ⟨δ, hδ_mem.1, hδ_mem.2, hδ_le⟩

/-- **Sharp Finite-Scenario Deviator Identification (`identify_finite`):**
For any finite family `f : J → S` of deviation scenarios, factor-2 derandomization yields a
deterministic blame assignment `b : L → I` with misidentification at most
`2 * √((1 - 1 / |I|) * ∑_l base(l))`. -/
theorem identify_finite [DecidableEq I] (f : J → S) :
    ∃ b : L → I, ∀ j : J,
      D.loss b (f j) ≤ 2 * Real.sqrt (rate I * ∑ l : L, D.base l) := by
  obtain ⟨δ, hδ_nn, hδ_sum, hδ_le⟩ := D.finite_randomized f
  let b : L → I := fun l =>
    (Finset.exists_max_image Finset.univ (δ l) Finset.univ_nonempty).choose
  have hb_max : ∀ l i, δ l i ≤ δ l (b l) := fun l i =>
    (Finset.exists_max_image Finset.univ (δ l) Finset.univ_nonempty).choose_spec.2
      i (Finset.mem_univ i)
  refine ⟨b, fun j => ?_⟩
  have hround : ∀ l : L,
      (if b l ≠ D.name (f j) then D.prob (f j) l else 0) ≤
        2 * ((1 - δ l (D.name (f j))) * D.prob (f j) l) := by
    intro l
    split_ifs with hne
    · have hpair : δ l (D.name (f j)) + δ l (b l) ≤ 1 := by
        have hsub : ({D.name (f j), b l} : Finset I) ⊆ Finset.univ := Finset.subset_univ _
        have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub fun r _ _ => hδ_nn l r
        rw [Finset.sum_pair (Ne.symm hne), hδ_sum l] at hsum
        exact hsum
      have hhalf : δ l (D.name (f j)) ≤ 1 / 2 := by linarith [hb_max l (D.name (f j))]
      nlinarith [D.nn (f j) l]
    · have hle1 : δ l (D.name (f j)) ≤ 1 := by
        have := Finset.single_le_sum (fun r _ => hδ_nn l r) (Finset.mem_univ (D.name (f j)))
        linarith [hδ_sum l]
      nlinarith [D.nn (f j) l]
  calc D.loss b (f j)
      ≤ ∑ l : L, 2 * ((1 - δ l (D.name (f j))) * D.prob (f j) l) :=
        Finset.sum_le_sum fun l _ => hround l
    _ = 2 * ∑ l : L, (1 - δ l (D.name (f j))) * D.prob (f j) l := by rw [← Finset.mul_sum]
    _ ≤ 2 * D.err := mul_le_mul_of_nonneg_left (hδ_le j) (by norm_num)
    _ = 2 * Real.sqrt (rate I * ∑ l : L, D.base l) := rfl

end Data

end Detection

/-! ## 3. Inductive Contingent Public Trees & Backward Induction (`Tree.Pure`) -/

/-- Arbitrary-depth finite contingent public strategy tree at live state `s₀` of a stochastic
game `Game A`: every surviving joint action `a : JointAction A s₀` branches to its own subtree
(including zero-probability off-path branches). -/
inductive Tree {I S : Type} [Fintype I] (A : S → I → Type) [∀ s i, Fintype (A s i)] (s₀ : S) where
  /-- Terminal live leaf (where continuation/punishment resumes). -/
  | leaf : Tree A s₀
  /-- Live stage prescribing mixed row `x` and branching on the realized joint action `a`. -/
  | node (x : MixedRow A s₀) (children : JointAction A s₀ → Tree A s₀) : Tree A s₀

namespace Tree

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]

/-- Type of live leaves (`Ends`) of a contingent public tree `T`. -/
def Ends {s₀ : S} : Tree A s₀ → Type
  | .leaf => Unit
  | .node _ f => Σ a : JointAction A s₀, Ends (f a)

/-- `T.Ends` is finite for every finite contingent public tree `T`. -/
instance instFintypeEnds {s₀ : S} : (T : Tree A s₀) → Fintype T.Ends
  | .leaf => inferInstanceAs (Fintype Unit)
  | .node _ f =>
    letI : ∀ a, Fintype (Ends (f a)) := fun a => instFintypeEnds (f a)
    inferInstanceAs (Fintype (Σ a : JointAction A s₀, Ends (f a)))

/-- Maximum depth of a contingent public tree `T`. -/
def depth {s₀ : S} : Tree A s₀ → ℕ
  | .leaf => 0
  | .node _ f => (Finset.univ.sup fun a => depth (f a)) + 1

lemma shallower {s₀ : S} (x : MixedRow A s₀) (f : JointAction A s₀ → Tree A s₀)
    (a : JointAction A s₀) :
    (f a).depth + 1 ≤ (Tree.node x f).depth := by
  rw [depth]
  exact Nat.add_le_add_right (Finset.le_sup (f := fun b => depth (f b)) (Finset.mem_univ a)) 1

/-- Cardozo's finite-tree evaluation triple `(U, Z, b)`:
* `U : I → ℝ` is each player's expected payoff under compliance (assigning `ℓ` to live leaves),
* `Z : I → ℝ` is each player's unilateral dynamic-programming best-response value,
* `b : ℝ` is the compliance survival probability of reaching a live leaf. -/
def evaluate [∀ s i, Nonempty (A s i)] (G : Game A) (s₀ : S) (ℓ : I → ℝ) :
    Tree A s₀ → (I → ℝ) × (I → ℝ) × ℝ
  | .leaf => (ℓ, ℓ, 1)
  | .node x f =>
    let t := fun a => evaluate G s₀ ℓ (f a)
    (fun i => (FinDist.productD x).expect fun a =>
        exitReward G s₀ i a + stayProb G s₀ a * (t a).1 i,
     fun i => Finset.univ.sup' Finset.univ_nonempty fun d : A s₀ i =>
        (FinDist.productD (soloRow x i d)).expect fun a =>
          exitReward G s₀ i a + stayProb G s₀ a * (t a).2.1 i,
     (FinDist.productD x).expect fun a => stayProb G s₀ a * (t a).2.2)

/-- Convert a fixed-depth `d` history-indexed row map `row : History A → MixedRow A s₀` from
`Uniform.Cardozo` into an inductive `Tree A s₀`. -/
def ofRow {s₀ : S} (row : History A → MixedRow A s₀) : ℕ → History A → Tree A s₀
  | 0, _ => .leaf
  | k + 1, h => .node (row h) fun a => ofRow row k (⟨s₀, a⟩ :: h)

/-- `Tree.ofRow` reproduces `(treePayoff, treeBestResp, treeStayProb)` identically. -/
theorem ofRow_evaluate [∀ s i, Nonempty (A s i)]
    (G : Game A) (s₀ : S) (row : History A → MixedRow A s₀) (ℓ : I → ℝ) :
    ∀ (k : ℕ) (h : History A),
      (ofRow row k h).evaluate G s₀ ℓ =
        (fun i => treePayoff G s₀ row ℓ i k h,
         fun i => treeBestResp G s₀ row ℓ i k h,
         treeStayProb G s₀ row k h)
  | 0, h => by
    refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) ?_)
    · simp [ofRow, evaluate, treePayoff, treeAbsPayoff, treeStayProb]
    · simp [ofRow, evaluate, treeBestResp]
    · simp [ofRow, evaluate, treeStayProb]
  | k + 1, h => by
    have ih := fun a => ofRow_evaluate G s₀ row ℓ k (⟨s₀, a⟩ :: h)
    refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) ?_)
    · simp only [ofRow, evaluate, ih]
      exact (treePayoff_succ G s₀ row ℓ i k h).symm
    · simp only [ofRow, evaluate, ih, treeBestResp]
    · simp only [ofRow, evaluate, ih, treeStayProb]

/-- Depth of `Tree.ofRow row k h` is at most `k`. -/
theorem ofRow_depth_le {s₀ : S} (row : History A → MixedRow A s₀) :
    ∀ (k : ℕ) (h : History A), (ofRow row k h).depth ≤ k
  | 0, _ => le_rfl
  | k + 1, h => by
    rw [ofRow, depth]
    refine Nat.add_le_add_right ?_ 1
    exact Finset.sup_le fun a _ => ofRow_depth_le row k (⟨s₀, a⟩ :: h)

/-- Initial live-state mixed row played by a profile `σ` on the empty history at `s₀`. -/
def rootRow (s₀ : S) (σ : Profile A) : MixedRow A s₀ :=
  fun i => σ i [] s₀

/-- Continuation behavioral profile after an initial stage `(s₀, a)` (appending `⟨s₀, a⟩` as the
oldest stage of UNIFORM's newest-first `History A`). -/
def nextProfile (s₀ : S) (σ : Profile A) (a : JointAction A s₀) : Profile A :=
  fun i h s => σ i (h ++ [⟨s₀, a⟩]) s

/-- Prepend a live-state mixed row `x` at empty history `[]` and dispatch to `κ a` according to
the oldest completed stage when that stage occurred at `s₀`. -/
def prependLive [∀ s i, Nonempty (A s i)] (s₀ : S) (x : MixedRow A s₀)
    (κ : JointAction A s₀ → Profile A) : Profile A :=
  fun i h s =>
    match h.reverse with
    | [] =>
      if hs : s = s₀ then hs ▸ x i
      else by classical exact FinDist.pure (Classical.arbitrary (A s i))
    | ⟨s₁, a₁⟩ :: rest =>
      if hs₁ : s₁ = s₀ then
        κ (hs₁ ▸ a₁) i rest.reverse s
      else by classical exact FinDist.pure (Classical.arbitrary (A s i))

@[simp]
lemma rootRow_prependLive [∀ s i, Nonempty (A s i)] (s₀ : S) (x : MixedRow A s₀)
    (κ : JointAction A s₀ → Profile A) :
    rootRow s₀ (prependLive s₀ x κ) = x := by
  funext i
  simp [rootRow, prependLive]

@[simp]
lemma nextProfile_prependLive [∀ s i, Nonempty (A s i)] (s₀ : S) (x : MixedRow A s₀)
    (κ : JointAction A s₀ → Profile A) (a : JointAction A s₀) :
    nextProfile s₀ (prependLive s₀ x κ) a = κ a := by
  funext i h s
  simp [nextProfile, prependLive]

/-- Execute a contingent public tree `T : Tree A s₀`, handing off at each live leaf `l : T.Ends`
to the punishment/continuation profile `U (b l)` assigned by `b : T.Ends → I`. -/
def run [∀ s i, Nonempty (A s i)] (s₀ : S) (U : I → Profile A) :
    (T : Tree A s₀) → (T.Ends → I) → Profile A
  | .leaf, b => U (b ())
  | .node x f, b => prependLive s₀ x fun a => run s₀ U (f a) (fun l => b ⟨a, l⟩)

@[simp]
lemma run_rootRow [∀ s i, Nonempty (A s i)] (s₀ : S) (U : I → Profile A)
    (x : MixedRow A s₀) (f : JointAction A s₀ → Tree A s₀)
    (b : (Tree.node x f).Ends → I) :
    rootRow s₀ ((Tree.node x f).run s₀ U b) = x :=
  rootRow_prependLive s₀ x _

@[simp]
lemma run_nextProfile [∀ s i, Nonempty (A s i)] (s₀ : S) (U : I → Profile A)
    (x : MixedRow A s₀) (f : JointAction A s₀ → Tree A s₀)
    (b : (Tree.node x f).Ends → I) (a : JointAction A s₀) :
    nextProfile s₀ ((Tree.node x f).run s₀ U b) a = (f a).run s₀ U (fun l => b ⟨a, l⟩) :=
  nextProfile_prependLive s₀ x _ a

/-- Probability of reaching live leaf `l : T.Ends` without absorbing under profile `σ`. -/
def reach (G : Game A) (s₀ : S) : (T : Tree A s₀) → Profile A → T.Ends → ℝ
  | .leaf, _, _ => 1
  | .node _ f, σ, ⟨a, l⟩ =>
    (FinDist.productD (rootRow s₀ σ)).pmf a * stayProb G s₀ a *
      reach G s₀ (f a) (nextProfile s₀ σ a) l

/-- Misidentified live-leaf mass for player `i` under leaf blame assignment `b : T.Ends → I`. -/
def leafLoss (G : Game A) (s₀ : S) (T : Tree A s₀) (b : T.Ends → I)
    (σ : Profile A) (i : I) : ℝ :=
  ∑ l : T.Ends, if b l ≠ i then T.reach G s₀ σ l else 0

lemma reach_nonneg (G : Game A) (s₀ : S) :
    ∀ (T : Tree A s₀) (σ : Profile A) (l : T.Ends), 0 ≤ T.reach G s₀ σ l
  | .leaf, _, _ => zero_le_one
  | .node _ f, σ, ⟨a, l⟩ =>
    mul_nonneg (mul_nonneg ((FinDist.productD (rootRow s₀ σ)).nonneg a) (stayProb_nonneg G s₀ a))
      (reach_nonneg G s₀ (f a) (nextProfile s₀ σ a) l)

lemma leafLoss_nonneg (G : Game A) (s₀ : S) (T : Tree A s₀) (b : T.Ends → I)
    (σ : Profile A) (i : I) :
    0 ≤ T.leafLoss G s₀ b σ i :=
  Finset.sum_nonneg fun l _ => by
    split_ifs
    · exact reach_nonneg G s₀ T σ l
    · exact le_rfl

lemma sum_ends_leaf {s₀ : S} (g : (Tree.leaf : Tree A s₀).Ends → ℝ) :
    (∑ l, g l) = g () :=
  Finset.sum_eq_single () (fun u _ hu => by cases u; exact (hu rfl).elim)
    (fun h => (h (Finset.mem_univ ())).elim)

lemma sum_ends_node {s₀ : S} (x : MixedRow A s₀) (f : JointAction A s₀ → Tree A s₀)
    (g : (Tree.node x f).Ends → ℝ) :
    (∑ l, g l) = ∑ a : JointAction A s₀, ∑ l : (f a).Ends, g ⟨a, l⟩ :=
  Fintype.sum_sigma fun l : Σ a, (f a).Ends => g l

lemma sum_reach_node (G : Game A) (s₀ : S) (x : MixedRow A s₀)
    (f : JointAction A s₀ → Tree A s₀) (σ : Profile A) :
    (∑ l, (Tree.node x f).reach G s₀ σ l) =
      (FinDist.productD (rootRow s₀ σ)).expect fun a =>
        stayProb G s₀ a * ∑ l, (f a).reach G s₀ (nextProfile s₀ σ a) l := by
  rw [sum_ends_node]
  unfold FinDist.expect
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [reach, ← Finset.mul_sum, mul_assoc]

lemma leafLoss_node (G : Game A) (s₀ : S) (x : MixedRow A s₀)
    (f : JointAction A s₀ → Tree A s₀) (b : (Tree.node x f).Ends → I)
    (σ : Profile A) (i : I) :
    (Tree.node x f).leafLoss G s₀ b σ i =
      (FinDist.productD (rootRow s₀ σ)).expect fun a =>
        stayProb G s₀ a * (f a).leafLoss G s₀ (fun l => b ⟨a, l⟩) (nextProfile s₀ σ a) i := by
  unfold leafLoss
  rw [sum_ends_node]
  unfold FinDist.expect
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [reach, Finset.mul_sum, mul_assoc, mul_ite, mul_zero]

lemma sum_reach_le_one (G : Game A) (s₀ : S) :
    ∀ (T : Tree A s₀) (σ : Profile A), (∑ l, T.reach G s₀ σ l) ≤ 1
  | .leaf, _ => by rw [sum_ends_leaf]; exact le_rfl
  | .node x f, σ => by
    rw [sum_reach_node]
    refine (FinDist.productD (rootRow s₀ σ)).expect_le_const fun a => ?_
    have h1 := stayProb_le_one G s₀ a
    have h2 := sum_reach_le_one G s₀ (f a) (nextProfile s₀ σ a)
    have hnn : 0 ≤ ∑ l, (f a).reach G s₀ (nextProfile s₀ σ a) l :=
      Finset.sum_nonneg fun l _ => reach_nonneg G s₀ (f a) _ l
    nlinarith [stayProb_nonneg G s₀ a]

/-- Under compliance `T.run s₀ U b`, the total reach mass across live leaves equals the tree
evaluation survival probability `(T.evaluate G s₀ ℓ).2.2` independently of `U` and `b`. -/
theorem realized [∀ s i, Nonempty (A s i)] (G : Game A) (s₀ : S) (U : I → Profile A) :
    ∀ (T : Tree A s₀) (b : T.Ends → I) (ℓ : I → ℝ),
      (∑ l, T.reach G s₀ (T.run s₀ U b) l) = (T.evaluate G s₀ ℓ).2.2
  | .leaf, _, _ => by rw [sum_ends_leaf]; rfl
  | .node x f, b, ℓ => by
    rw [sum_reach_node, run_rootRow, evaluate]
    refine FinDist.expect_congr _ fun a => ?_
    rw [run_nextProfile, realized G s₀ U (f a) (fun l => b ⟨a, l⟩) ℓ]

lemma nextProfile_update (s₀ : S) (σ : Profile A) (a : JointAction A s₀)
    (i : I) (τ : Strategy A i) :
    nextProfile s₀ (Function.update σ i τ) a =
      Function.update (nextProfile s₀ σ a) i (fun h s => τ (h ++ [⟨s₀, a⟩]) s) := by
  funext j h s
  by_cases hj : j = i
  · subst hj; simp [nextProfile]
  · simp [nextProfile, hj]

lemma rootRow_update_congr (s₀ : S) {σ σ' : Profile A} (h : rootRow s₀ σ = rootRow s₀ σ')
    (i : I) (τ : Strategy A i) :
    rootRow s₀ (Function.update σ i τ) = rootRow s₀ (Function.update σ' i τ) := by
  funext j
  by_cases hj : j = i
  · subst hj; simp [rootRow]
  · simpa only [rootRow, Function.update_of_ne hj] using congrFun h j

/-- Leaf reach probability under a unilateral deviation `τ` does not depend on which leaf
punishments `(U, b)` vs. `(V, c)` are attached at `T.Ends`. -/
theorem same_leaf [∀ s i, Nonempty (A s i)] (G : Game A) (s₀ : S) :
    ∀ (T : Tree A s₀) (U V : I → Profile A) (b c : T.Ends → I)
      (i : I) (τ : Strategy A i) (l : T.Ends),
      T.reach G s₀ (Function.update (T.run s₀ U b) i τ) l =
      T.reach G s₀ (Function.update (T.run s₀ V c) i τ) l
  | .leaf, _, _, _, _, _, _, _ => rfl
  | .node x f, U, V, b, c, i, τ, ⟨a, l⟩ => by
    have hrow := rootRow_update_congr s₀
      ((run_rootRow s₀ U x f b).trans (run_rootRow s₀ V x f c).symm) i τ
    simp only [reach, hrow, nextProfile_update, run_nextProfile]
    rw [same_leaf G s₀ (f a) U V (fun l' => b ⟨a, l'⟩) (fun l' => c ⟨a, l'⟩) i _ l]

lemma pair_step_pmf (s₀ : S) (σ : Profile A) {i j : I} (hne : i ≠ j)
    (τ : Strategy A i) (ρ : Strategy A j) (a : JointAction A s₀) :
    (FinDist.productD (rootRow s₀ (Function.update σ i τ))).pmf a *
      (FinDist.productD (rootRow s₀ (Function.update σ j ρ))).pmf a =
    (FinDist.productD (rootRow s₀ σ)).pmf a *
      (FinDist.productD (rootRow s₀ (Function.update (Function.update σ i τ) j ρ))).pmf a := by
  unfold FinDist.productD rootRow
  dsimp only
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  by_cases hkj : k = j
  · subst hkj; simp [Ne.symm hne]
  · simp only [Function.update_of_ne hkj, mul_comm]

/-- Independent product identity across arbitrary-depth contingent public trees `T : Tree A s₀`:
`reach(σ[i ↦ τ]) * reach(σ[j ↦ ρ]) = reach(σ) * reach(σ[i ↦ τ, j ↦ ρ])` for `i ≠ j`. -/
theorem pair_leaf (G : Game A) (s₀ : S) :
    ∀ (T : Tree A s₀) (σ : Profile A) {i j : I}, i ≠ j →
      ∀ (τ : Strategy A i) (ρ : Strategy A j) (l : T.Ends),
        T.reach G s₀ (Function.update σ i τ) l * T.reach G s₀ (Function.update σ j ρ) l =
        T.reach G s₀ σ l * T.reach G s₀ (Function.update (Function.update σ i τ) j ρ) l
  | .leaf, _, _, _, _, _, _, _ => by simp [reach]
  | .node x f, σ, i, j, hne, τ, ρ, ⟨a, l⟩ => by
    simp only [reach, nextProfile_update]
    have hstep := pair_step_pmf s₀ σ hne τ ρ a
    have htail := pair_leaf G s₀ (f a) (nextProfile s₀ σ a) hne
      (fun h s => τ (h ++ [⟨s₀, a⟩]) s) (fun h s => ρ (h ++ [⟨s₀, a⟩]) s) l
    have halg : ∀ b c d e u v p q z : ℝ, b * c = d * e → u * v = p * q →
        b * z * u * (c * z * v) = d * z * p * (e * z * q) := by
      intro b c d e u v p q z h1 h2
      linear_combination (z ^ 2 * u * v) * h1 + (d * e * z ^ 2) * h2
    exact halg _ _ _ _ _ _ _ _ _ hstep htail

/-- Unilateral behavioral deviation scenario `(i, τ)`. -/
abbrev Scenario (A : S → I → Type) [∀ s i, Fintype (A s i)] :=
  Σ i : I, Strategy A i

/-- Package any contingent public tree `T : Tree A s₀` and baseline profile `σ` as an instance
of `Detection.Data`. -/
def detectionData (G : Game A) (s₀ : S) (T : Tree A s₀) (σ : Profile A) :
    Detection.Data (Scenario A) I T.Ends where
  name sc := sc.1
  base := T.reach G s₀ σ
  prob sc := T.reach G s₀ (Function.update σ sc.1 sc.2)
  both s₁ s₂ := T.reach G s₀ (Function.update (Function.update σ s₁.1 s₁.2) s₂.1 s₂.2)
  base_nn := T.reach_nonneg G s₀ σ
  nn _ := T.reach_nonneg G s₀ _
  joint_nn _ _ := T.reach_nonneg G s₀ _
  total _ _ := T.sum_reach_le_one G s₀ _
  pair s₁ s₂ hne := T.pair_leaf G s₀ σ hne s₁.2 s₂.2

/-- Finite type of pure contingent plans for player `i` over an arbitrary-depth public tree
`T : Tree A s₀`. -/
def Pure {s₀ : S} (i : I) : Tree A s₀ → Type
  | .leaf => Unit
  | .node _ f => A s₀ i × (∀ a : JointAction A s₀, Pure i (f a))

/-- `T.Pure i` is a finite type (`Fintype`) for every finite contingent tree `T : Tree A s₀`. -/
noncomputable instance instFintypePure {s₀ : S} (i : I) :
    (T : Tree A s₀) → Fintype (T.Pure i)
  | .leaf => inferInstanceAs (Fintype Unit)
  | .node _ f => by
    classical
    letI : ∀ a, Fintype (Pure i (f a)) := fun a => instFintypePure i (f a)
    exact inferInstanceAs (Fintype (A s₀ i × (∀ a : JointAction A s₀, Pure i (f a))))

/-- Realize a pure contingent plan `p : T.Pure i` as a behavioral `Strategy A i` in UNIFORM's
`Uniform.MathEconLib991.Game` model. -/
def usePure [∀ s i, Nonempty (A s i)] (s₀ : S) (i : I) :
    (T : Tree A s₀) → T.Pure i → Strategy A i
  | .leaf, _ => fun _ s => by classical exact FinDist.pure (Classical.arbitrary (A s i))
  | .node _ f, ⟨d, k⟩ => fun h s => by
    classical
    exact match h.reverse with
      | [] =>
        if hs : s = s₀ then hs ▸ FinDist.pure d
        else FinDist.pure (Classical.arbitrary (A s i))
      | ⟨s₁, a₁⟩ :: rest =>
        if hs₁ : s₁ = s₀ then
          usePure s₀ i (f (hs₁ ▸ a₁)) (k (hs₁ ▸ a₁)) rest.reverse s
        else FinDist.pure (Classical.arbitrary (A s i))

/-- **Backward-Induction Pure-Plan Dominance (`Tree.pure_best`):**
For every contingent public tree `T : Tree A s₀`, leaf assignment `b : T.Ends → I`, baseline
profile `σ`, and arbitrary history-dependent behavioral strategy `τ : Strategy A i`, there
exists a pure contingent plan `p : T.Pure i` whose misidentified leaf mass `leafLoss` is at
least that of `τ`. -/
theorem pure_best [∀ s i, Nonempty (A s i)] (G : Game A) (s₀ : S) (i : I) :
    ∀ (T : Tree A s₀) (σ : Profile A) (b : T.Ends → I) (τ : Strategy A i),
      ∃ p : T.Pure i,
        T.leafLoss G s₀ b (Function.update σ i τ) i ≤
          T.leafLoss G s₀ b (Function.update σ i (T.usePure s₀ i p)) i
  | .leaf, σ, b, τ => by
    refine ⟨(), ?_⟩
    simp [leafLoss, sum_ends_leaf, reach]
  | .node x f, σ, b, τ => by
    classical
    choose k hk using fun a : JointAction A s₀ =>
      pure_best G s₀ i (f a) (nextProfile s₀ σ a) (fun l => b ⟨a, l⟩)
        (fun h s => τ (h ++ [⟨s₀, a⟩]) s)
    let v : JointAction A s₀ → ℝ := fun a =>
      stayProb G s₀ a *
        (f a).leafLoss G s₀ (fun l => b ⟨a, l⟩)
          (Function.update (nextProfile s₀ σ a) i ((f a).usePure s₀ i (k a))) i
    obtain ⟨d, _, hd⟩ := Finset.exists_max_image Finset.univ
      (fun d : A s₀ i => (FinDist.productD (soloRow (rootRow s₀ σ) i d)).expect v)
      Finset.univ_nonempty
    let p : (Tree.node x f).Pure i := (d, k)
    let ρ : Strategy A i := (Tree.node x f).usePure s₀ i p
    have hshift_eq : ∀ a : JointAction A s₀,
        (fun h s => ρ (h ++ [⟨s₀, a⟩]) s) = (f a).usePure s₀ i (k a) := by
      intro a
      funext h s
      simp [ρ, p, usePure]
    have hrow_up : ∀ t : Strategy A i,
        rootRow s₀ (Function.update σ i t) = Function.update (rootRow s₀ σ) i (t [] s₀) := by
      intro t
      funext j
      by_cases hj : j = i
      · subst hj; simp [rootRow]
      · simp [rootRow, hj]
    refine ⟨p, ?_⟩
    rw [leafLoss_node, leafLoss_node]
    have hstep1 :
        (FinDist.productD (rootRow s₀ (Function.update σ i τ))).expect
          (fun a => stayProb G s₀ a *
            (f a).leafLoss G s₀ (fun l => b ⟨a, l⟩)
              (nextProfile s₀ (Function.update σ i τ) a) i) ≤
        (FinDist.productD (rootRow s₀ (Function.update σ i τ))).expect v := by
      refine FinDist.expect_mono _ fun a => ?_
      rw [nextProfile_update]
      exact mul_le_mul_of_nonneg_left (hk a) (stayProb_nonneg G s₀ a)
    refine le_trans hstep1 ?_
    rw [hrow_up τ, hrow_up ρ, FinDist.expect_productD_update]
    have hstep2 :
        (τ [] s₀).expect (fun d' =>
          (FinDist.productD (Function.update (rootRow s₀ σ) i (FinDist.pure d'))).expect v) ≤
        (FinDist.productD (soloRow (rootRow s₀ σ) i d)).expect v := by
      refine (τ [] s₀).expect_le_const fun d' => ?_
      have heq : Function.update (rootRow s₀ σ) i (FinDist.pure d') =
          soloRow (rootRow s₀ σ) i d' := by
        unfold soloRow
        congr 2
      rw [heq]
      exact hd d' (Finset.mem_univ d')
    refine le_trans hstep2 ?_
    have hinit : Function.update (rootRow s₀ σ) i (ρ [] s₀) = soloRow (rootRow s₀ σ) i d := by
      unfold soloRow
      congr 1
      simp only [ρ, p, usePure, List.reverse_nil, ↓reduceDIte]
    rw [hinit]
    refine FinDist.expect_mono _ fun a => ?_
    rw [nextProfile_update, hshift_eq a]

/-- **Full Finite-Tree Deviator Identification (`Tree.pure_identify`):**
For any finite contingent public tree `T : Tree A s₀` and leaf punishment profiles
`U : I → Profile A`, reducing behavioral deviations to `T.Pure` via `Tree.pure_best` and
applying `Detection.Data.identify_finite` yields a deterministic leaf blame `b : T.Ends → I`
bounding misidentified leaf mass by `2 * √((1 - 1 / |I|) * (T.evaluate G s₀ ℓ).2.2)` across
ALL players `i : I` and ALL arbitrary history-dependent behavioral deviations `τ`. -/
theorem pure_identify [Nonempty I] [∀ s i, Nonempty (A s i)]
    (G : Game A) (s₀ : S) (ℓ : I → ℝ) (T : Tree A s₀) (U : I → Profile A) :
    ∃ b : T.Ends → I, ∀ (i : I) (τ : Profile A),
      (∀ j : I, j ≠ i → τ j = (T.run s₀ U b) j) →
      T.leafLoss G s₀ b τ i ≤
        2 * Real.sqrt (Detection.rate I * (T.evaluate G s₀ ℓ).2.2) := by
  let c : T.Ends → I := fun _ => Classical.arbitrary I
  let σ := T.run s₀ U c
  let f : (Σ j : I, T.Pure j) → Scenario A := fun p => ⟨p.1, T.usePure s₀ p.1 p.2⟩
  obtain ⟨b, hb⟩ := (T.detectionData G s₀ σ).identify_finite f
  refine ⟨b, fun i τ hdev => ?_⟩
  have hupd : Function.update (T.run s₀ U b) i (τ i) = τ := by
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · rw [Function.update_of_ne hj, hdev j hj]
  obtain ⟨p, hp⟩ := T.pure_best G s₀ i (T.run s₀ U b) b (τ i)
  rw [hupd] at hp
  have heq : T.leafLoss G s₀ b (Function.update (T.run s₀ U b) i (T.usePure s₀ i p)) i =
      (T.detectionData G s₀ σ).loss b (f ⟨i, p⟩) := by
    unfold leafLoss Detection.Data.loss
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [T.same_leaf G s₀ U U b c i (T.usePure s₀ i p) l]
    by_cases hbi : b l = i <;> simp [detectionData, σ, hbi, f]
  rw [← T.realized G s₀ U c ℓ]
  exact le_trans hp (le_trans (le_of_eq heq) (hb ⟨i, p⟩))

/-- `n`-step survival probability of staying in live state `s₀` under behavioral profile `σ`. -/
def survival (G : Game A) (s₀ : S) : Profile A → ℕ → ℝ
  | _, 0 => 1
  | σ, n + 1 =>
    (FinDist.productD (rootRow s₀ σ)).expect fun a =>
      stayProb G s₀ a * survival G s₀ (nextProfile s₀ σ a) n

lemma survival_mem_Icc (G : Game A) (s₀ : S) :
    ∀ (σ : Profile A) (n : ℕ), survival G s₀ σ n ∈ Set.Icc (0 : ℝ) 1
  | _, 0 => ⟨zero_le_one, le_rfl⟩
  | σ, n + 1 => by
    unfold survival
    refine ⟨Finset.sum_nonneg fun a _ =>
        mul_nonneg ((FinDist.productD (rootRow s₀ σ)).nonneg a)
          (mul_nonneg (stayProb_nonneg G s₀ a) (survival_mem_Icc G s₀ _ n).1),
      (FinDist.productD (rootRow s₀ σ)).expect_le_const fun a => ?_⟩
    have h1 := stayProb_le_one G s₀ a
    have h2 := (survival_mem_Icc G s₀ (nextProfile s₀ σ a) n).2
    have hnn := (survival_mem_Icc G s₀ (nextProfile s₀ σ a) n).1
    nlinarith [stayProb_nonneg G s₀ a]

/-- At any horizon `n ≥ T.depth`, `n`-step survival is bounded above by the tree's total
live-leaf reach mass `∑ l, T.reach G s₀ σ l`. -/
theorem survival_le_sum_reach (G : Game A) (s₀ : S) :
    ∀ (T : Tree A s₀) (σ : Profile A) {n : ℕ}, T.depth ≤ n →
      survival G s₀ σ n ≤ ∑ l, T.reach G s₀ σ l
  | .leaf, σ, n, _ => by
    rw [sum_ends_leaf]
    exact (survival_mem_Icc G s₀ σ n).2
  | .node x f, σ, 0, h => by simp [depth] at h
  | .node x f, σ, n + 1, h => by
    rw [survival, sum_reach_node]
    refine FinDist.expect_mono _ fun a =>
      mul_le_mul_of_nonneg_left
        (survival_le_sum_reach G s₀ (f a) (nextProfile s₀ σ a)
          (Nat.le_of_succ_le_succ (le_trans (shallower x f a) h)))
        (stayProb_nonneg G s₀ a)

end Tree

end Uniform.Phase7
