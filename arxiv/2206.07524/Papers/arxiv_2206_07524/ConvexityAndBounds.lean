module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sajal Chakroborty, "Solving Fuzzy Quadratic
   Programming Problems with a Proposed Algorithm", arXiv:2206.07524 (v2),
   https://arxiv.org/abs/2206.07524. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2206_07524.Defs

import Mathlib.Algebra.Order.Star.Real

/-!
# Convexity and Parametric Bounds for Fuzzy Quadratic Programming

This module formalizes the $\alpha$-cut interval arithmetic of triangular fuzzy numbers, the
fuzzy convexity and strict fuzzy convexity of the quadratic objective on the nonnegative orthant,
the convexity and closedness of the parametric $\alpha$-cut feasible regions, local-to-global
optimality and uniqueness for the parametric subproblems, and the lower/upper bounding and
modal coincidence theorems for fuzzy quadratic programming (FQP).

## Main declarations

- `Papers.arxiv_2206_07524.TriangularFuzzyNum.alphaLower_le_alphaUpper`,
  `Papers.arxiv_2206_07524.TriangularFuzzyNum.alphaLower_mono`,
  `Papers.arxiv_2206_07524.TriangularFuzzyNum.alphaUpper_anti`: ordering and monotonicity of
  triangular fuzzy number $\alpha$-cut endpoints on `[0, 1]`.
- `Papers.arxiv_2206_07524.TriangularFuzzyNum.levelSet_add`,
  `Papers.arxiv_2206_07524.TriangularFuzzyNum.levelSet_smul_of_nonneg`,
  `Papers.arxiv_2206_07524.TriangularFuzzyNum.levelSet_smul_of_nonpos`,
  `Papers.arxiv_2206_07524.TriangularFuzzyNum.levelSet_mul`,
  `Papers.arxiv_2206_07524.TriangularFuzzyNum.apply_of_lt`,
  `Papers.arxiv_2206_07524.TriangularFuzzyNum.triMembership_literal_typo_lt_zero`: closed-form
  $\alpha$-cut arithmetic, piecewise-linear membership evaluation, and Definition 2.6 literal
  numerator counterexample.
- `Papers.arxiv_2206_07524.FuzzyQP.lower_obj_eq_lowerObj`,
  `Papers.arxiv_2206_07524.FuzzyQP.upper_obj_eq_upperObj`: identification of the $\alpha$-cut
  endpoints of the fuzzy quadratic objective with `lowerObj` and `upperObj` on the nonnegative
  orthant.
- `Papers.arxiv_2206_07524.posSemidef_add_smul_of_posSemidef`,
  `Papers.arxiv_2206_07524.posDef_add_smul_of_posDef`,
  `Papers.arxiv_2206_07524.FuzzyQP.lowerQuad_posSemidef_of_vertices`,
  `Papers.arxiv_2206_07524.FuzzyQP.upperQuad_posSemidef_of_vertices`,
  `Papers.arxiv_2206_07524.FuzzyQP.lowerQuad_posDef_of_vertices`,
  `Papers.arxiv_2206_07524.FuzzyQP.upperQuad_posDef_of_vertices`,
  `Papers.arxiv_2206_07524.FuzzyQP.forall_lowerQuad_upperQuad_posSemidef_iff_vertices`,
  `Papers.arxiv_2206_07524.FuzzyQP.forall_lowerQuad_upperQuad_posDef_iff_vertices`: preservation and
  equivalence of positive (semi)definiteness between vertex matrices and $\alpha$-cuts.
- `Papers.arxiv_2206_07524.FuzzyQP.isFuzzyConvexOn_obj`,
  `Papers.arxiv_2206_07524.FuzzyQP.isStrictFuzzyConvexOn_obj`,
  `Papers.arxiv_2206_07524.FuzzyQP.isFuzzyConvexOn_obj_of_vertices`,
  `Papers.arxiv_2206_07524.FuzzyQP.isStrictFuzzyConvexOn_obj_of_vertices`: fuzzy convexity and
  strict fuzzy convexity of `FuzzyQP.obj` on `nonnegOrthant ι`.
- `Papers.arxiv_2206_07524.FuzzyOptProblem.isFuzzyGlobalOpt_of_isFuzzyLocalOpt`,
  `Papers.arxiv_2206_07524.FuzzyOptProblem.eq_of_isFuzzyGlobalOpt_of_strict`,
  `Papers.arxiv_2206_07524.FuzzyQP.isFuzzyGlobalOpt_toFuzzyOptProblem_of_isFuzzyLocalOpt`,
  `Papers.arxiv_2206_07524.FuzzyQP.eq_of_isFuzzyGlobalOpt_toFuzzyOptProblem_of_strict`,
  `Papers.arxiv_2206_07524.FuzzyQP.exists_strictFuzzyConvex_fuzzyOpt_witness_fin2`,
  `Papers.arxiv_2206_07524.IsNonnegQPPrimalOpt`,
  `Papers.arxiv_2206_07524.FuzzyQP.IsQPPrimalOptLower`,
  `Papers.arxiv_2206_07524.FuzzyQP.IsQPPrimalOptUpper`,
  `Papers.arxiv_2206_07524.FuzzyQP.isQPPrimalOpt_lower_of_isLocalMinOn`,
  `Papers.arxiv_2206_07524.FuzzyQP.eq_of_isQPPrimalOpt_lower_of_posDef`: fuzzy and parametric QP
  local-implies-global optimality, uniqueness, and convexity/closedness of feasible sets.
- `Papers.arxiv_2206_07524.FuzzyQP.lowerObj_le_upperObj`,
  `Papers.arxiv_2206_07524.FuzzyQP.lowerObj_mono_alpha`,
  `Papers.arxiv_2206_07524.FuzzyQP.upperObj_anti_alpha`,
  `Papers.arxiv_2206_07524.FuzzyQP.lowerObj_one_eq_upperObj_one`,
  `Papers.arxiv_2206_07524.FuzzyQP.lowerFeasibleSet_one_eq_upperFeasibleSet_one`,
  `Papers.arxiv_2206_07524.FuzzyQP.isQPPrimalOpt_lower_one_iff_upper_one`,
  `Papers.arxiv_2206_07524.FuzzyQP.upperFeasibleSet_subset_lowerFeasibleSet_of_rhs_eq`,
  `Papers.arxiv_2206_07524.FuzzyQP.lowerObj_opt_le_upperObj_opt_of_subset`,
  `Papers.arxiv_2206_07524.FuzzyQP.exists_lowerObj_opt_gt_upperObj_opt`: parametric objective
  bounding, monotonicity in $\alpha$, Step-6 modal coincidence at $\alpha = 1$, optimal value
  ordering under feasible set inclusion, and counterexample without set inclusion.

## Source correspondence

All anchors refer to `SajalFQP.tex` (`arXiv:2206.07524v2`):

- Section 2, Definition 2.6 (lines 97–115): `TriangularFuzzyNum.alphaLower_le_alphaUpper`,
  `TriangularFuzzyNum.alphaLower_mono`, `TriangularFuzzyNum.alphaUpper_anti`,
  `TriangularFuzzyNum.levelSet_add`, `TriangularFuzzyNum.levelSet_smul_of_nonneg`,
  `TriangularFuzzyNum.levelSet_smul_of_nonpos`, `TriangularFuzzyNum.levelSet_mul`,
  `TriangularFuzzyNum.apply_of_lt`, and `TriangularFuzzyNum.triMembership_literal_typo_lt_zero`.
- Section 3, Proposition 3.1 (lines 157–174): `FuzzyQP.lower_obj_eq_lowerObj`,
  `FuzzyQP.upper_obj_eq_upperObj`, `posSemidef_add_smul_of_posSemidef`,
  `posDef_add_smul_of_posDef`, `FuzzyQP.lowerQuad_posSemidef_of_vertices`,
  `FuzzyQP.upperQuad_posSemidef_of_vertices`, `FuzzyQP.lowerQuad_posDef_of_vertices`,
  `FuzzyQP.upperQuad_posDef_of_vertices`,
  `FuzzyQP.forall_lowerQuad_upperQuad_posSemidef_iff_vertices`,
  `FuzzyQP.forall_lowerQuad_upperQuad_posDef_iff_vertices`, `FuzzyQP.isFuzzyConvexOn_obj`,
  `FuzzyQP.isStrictFuzzyConvexOn_obj`, `FuzzyQP.isFuzzyConvexOn_obj_of_vertices`, and
  `FuzzyQP.isStrictFuzzyConvexOn_obj_of_vertices`.
- Section 3, convex fuzzy programming remarks (lines 175–176): closedness and convexity of
  `FuzzyQP.lowerFeasibleSet`, `FuzzyQP.upperFeasibleSet`, and `FuzzyQP.alphaFeasibleSet`,
  `FuzzyOptProblem.isFuzzyGlobalOpt_of_isFuzzyLocalOpt`,
  `FuzzyOptProblem.eq_of_isFuzzyGlobalOpt_of_strict`,
  `FuzzyQP.isFuzzyGlobalOpt_toFuzzyOptProblem_of_isFuzzyLocalOpt`,
  `FuzzyQP.eq_of_isFuzzyGlobalOpt_toFuzzyOptProblem_of_strict`,
  `FuzzyQP.exists_strictFuzzyConvex_fuzzyOpt_witness_fin2`,
  `FuzzyQP.isQPPrimalOpt_lower_of_isLocalMinOn`,
  `FuzzyQP.isQPPrimalOpt_upper_of_isLocalMinOn`, `FuzzyQP.eq_of_isQPPrimalOpt_lower_of_posDef`,
  and `FuzzyQP.eq_of_isQPPrimalOpt_upper_of_posDef`.
- Section 4, Steps 1–3 (Equations (5), (6), and (7), lines 183–208) and Step-6 (line 229):
  `FuzzyQP.lowerObj_le_upperObj`, `FuzzyQP.lowerObj_mono_alpha`, `FuzzyQP.upperObj_anti_alpha`,
  `FuzzyQP.lowerObj_one_eq_upperObj_one`, `FuzzyQP.lowerFeasibleSet_one_eq_upperFeasibleSet_one`,
  `FuzzyQP.isQPPrimalOpt_lower_one_iff_upper_one`,
  `FuzzyQP.upperFeasibleSet_subset_lowerFeasibleSet_of_rhs_eq`,
  `FuzzyQP.lowerObj_opt_le_upperObj_opt_of_subset`, and
  `FuzzyQP.exists_lowerObj_opt_gt_upperObj_opt`.
-/

public section

namespace Papers.arxiv_2206_07524

open PaperLib Filter Matrix Set
open scoped Matrix Topology BigOperators

/-! ### Section 2: Triangular Fuzzy Number $\alpha$-Cut and Interval Arithmetic -/

namespace TriangularFuzzyNum

/-- For every `α ∈ Set.Icc 0 1`, the lower `α`-cut bound of a triangular fuzzy number does not
exceed the upper `α`-cut bound. -/
theorem alphaLower_le_alphaUpper (t : TriangularFuzzyNum) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    t.alphaLower α ≤ t.alphaUpper α := by
  rw [alphaLower_def, alphaUpper_def]
  nlinarith [t.lower_le_modal, t.modal_le_upper, hα.1, hα.2]

/-- The lower `α`-cut endpoint `t.alphaLower` is monotone on `Set.Icc 0 1`. -/
theorem alphaLower_mono (t : TriangularFuzzyNum) : MonotoneOn t.alphaLower (Set.Icc (0 : ℝ) 1) := by
  intro α _ β _ hαβ
  rw [alphaLower_def, alphaLower_def]
  nlinarith [t.lower_le_modal]

/-- The upper `α`-cut endpoint `t.alphaUpper` is antitone on `Set.Icc 0 1`. -/
theorem alphaUpper_anti (t : TriangularFuzzyNum) : AntitoneOn t.alphaUpper (Set.Icc (0 : ℝ) 1) := by
  intro α _ β _ hαβ
  rw [alphaUpper_def, alphaUpper_def]
  nlinarith [t.modal_le_upper]

/-- Interval addition formula for `α`-level sets of triangular fuzzy numbers. -/
theorem levelSet_add (s t : TriangularFuzzyNum) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (s.toFuzzyNumber + t.toFuzzyNumber).levelSet α =
      Set.Icc (s.alphaLower α + t.alphaLower α) (s.alphaUpper α + t.alphaUpper α) := by
  rw [FuzzyNumber.levelSet_eq_Icc _ hα.2, FuzzyNumber.lower_add _ _ hα,
    FuzzyNumber.upper_add _ _ hα, s.lower_toFuzzyNumber hα, t.lower_toFuzzyNumber hα,
    s.upper_toFuzzyNumber hα, t.upper_toFuzzyNumber hα]

/-- Nonnegative scalar multiplication formula for `α`-level sets of triangular fuzzy numbers. -/
theorem levelSet_smul_of_nonneg {k : ℝ} (hk : 0 ≤ k) (t : TriangularFuzzyNum) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (k • t.toFuzzyNumber).levelSet α = Set.Icc (k * t.alphaLower α) (k * t.alphaUpper α) := by
  rw [FuzzyNumber.levelSet_eq_Icc _ hα.2, FuzzyNumber.lower_smul_of_nonneg hk _ hα,
    FuzzyNumber.upper_smul_of_nonneg hk _ hα, t.lower_toFuzzyNumber hα, t.upper_toFuzzyNumber hα]

/-- Nonpositive scalar multiplication formula for `α`-level sets of triangular fuzzy numbers. -/
theorem levelSet_smul_of_nonpos {k : ℝ} (hk : k ≤ 0) (t : TriangularFuzzyNum) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (k • t.toFuzzyNumber).levelSet α = Set.Icc (k * t.alphaUpper α) (k * t.alphaLower α) := by
  rw [FuzzyNumber.levelSet_eq_Icc _ hα.2, FuzzyNumber.lower_smul_of_nonpos hk _ hα,
    FuzzyNumber.upper_smul_of_nonpos hk _ hα, t.lower_toFuzzyNumber hα, t.upper_toFuzzyNumber hα]

/-- Interval multiplication formula for `α`-level sets of triangular fuzzy numbers via the four
corner products. -/
theorem levelSet_mul (s t : TriangularFuzzyNum) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (s.toFuzzyNumber * t.toFuzzyNumber).levelSet α =
      Set.Icc
        (min (min (s.alphaLower α * t.alphaLower α) (s.alphaLower α * t.alphaUpper α))
          (min (s.alphaUpper α * t.alphaLower α) (s.alphaUpper α * t.alphaUpper α)))
        (max (max (s.alphaLower α * t.alphaLower α) (s.alphaLower α * t.alphaUpper α))
          (max (s.alphaUpper α * t.alphaLower α) (s.alphaUpper α * t.alphaUpper α))) := by
  rw [FuzzyNumber.levelSet_eq_Icc _ hα.2, FuzzyNumber.lower_mul _ _ hα,
    FuzzyNumber.upper_mul _ _ hα, s.lower_toFuzzyNumber hα, t.lower_toFuzzyNumber hα,
    s.upper_toFuzzyNumber hα, t.upper_toFuzzyNumber hα]

/-- When `a₁ < a₂ < a₃`, the membership function of `t.toFuzzyNumber` coincides pointwise with
`FuzzySet.triangularMembership`. -/
theorem apply_of_lt (t : TriangularFuzzyNum) (h₁ : t.lowerVertex < t.modalVertex)
    (h₂ : t.modalVertex < t.upperVertex) (x : ℝ) :
    t.toFuzzyNumber x =
      FuzzySet.triangularMembership t.lowerVertex t.modalVertex t.upperVertex x := by
  rw [t.toFuzzyNumber_def]
  exact FuzzyNumber.triangular_apply_of_lt h₁ h₂ x

/-- The literal numerator `x - a₂` printed on `[a₁, a₂]` in Definition 2.6 (`SajalFQP.tex:101`)
yields `-1 < 0` at `x = a₁` and `0 ≠ 1` at `x = a₂` whenever `a₁ < a₂`, whereas the standard
numerator `x - a₁` matches `TriangularFuzzyNum.toFuzzyNumber` (`apply_of_lt`) and its
$\alpha$-cut lower bound `a₁ + α (a₂ - a₁)` (`SajalFQP.tex:108`). -/
theorem triMembership_literal_typo_lt_zero {a₁ a₂ : ℝ} (h : a₁ < a₂) :
    (a₁ - a₂) / (a₂ - a₁) = -1 ∧ (a₂ - a₂) / (a₂ - a₁) = 0 := by
  have hne : a₂ - a₁ ≠ 0 := sub_ne_zero.mpr h.ne'
  refine ⟨?_, ?_⟩
  · rw [show a₁ - a₂ = -(a₂ - a₁) by ring, neg_div, div_self hne]
  · simp

end TriangularFuzzyNum

/-! ### Section 3: Matrix Convex Combinations and Fuzzy Objective Endpoint Identities -/

section MatrixConvexity

variable {ι : Type*}

/-- Any convex combination `(1 - α) • A + α • B` (`α ∈ [0, 1]`) of positive semidefinite matrices
is positive semidefinite. -/
theorem posSemidef_add_smul_of_posSemidef {A B : Matrix ι ι ℝ} (hA : A.PosSemidef)
    (hB : B.PosSemidef) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    ((1 - α) • A + α • B).PosSemidef :=
  (hA.smul (sub_nonneg.mpr hα.2)).add (hB.smul hα.1)

/-- Any convex combination `(1 - α) • A + α • B` (`α ∈ [0, 1]`) of positive definite matrices is
positive definite. -/
theorem posDef_add_smul_of_posDef {A B : Matrix ι ι ℝ} (hA : A.PosDef)
    (hB : B.PosDef) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    ((1 - α) • A + α • B).PosDef := by
  rcases eq_or_lt_of_le hα.1 with rfl | hα0
  · norm_num; exact hA
  · rcases eq_or_lt_of_le hα.2 with rfl | hα1
    · norm_num; exact hB
    · exact (hA.smul (sub_pos.mpr hα1)).add (hB.smul hα0)

end MatrixConvexity

private lemma lower_finset_sum {κ : Type*} (s : Finset κ) (f : κ → FuzzyNumber) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (∑ i ∈ s, f i).lower α = ∑ i ∈ s, (f i).lower α := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hα]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, FuzzyNumber.lower_add _ _ hα, ih]

private lemma upper_finset_sum {κ : Type*} (s : Finset κ) (f : κ → FuzzyNumber) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (∑ i ∈ s, f i).upper α = ∑ i ∈ s, (f i).upper α := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hα]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, FuzzyNumber.upper_add _ _ hα, ih]

namespace FuzzyQP

section VertexDecompositions

variable {ι κ : Type*} (P : FuzzyQP ι κ)

private lemma lowerQuad_eq_combo (α : ℝ) :
    P.lowerQuad α =
      (1 - α) • (Matrix.of fun i j ↦ (P.quad i j).lowerVertex) +
        α • (Matrix.of fun i j ↦ (P.quad i j).modalVertex) := by
  ext i j
  simp only [lowerQuad_apply, TriangularFuzzyNum.alphaLower_def, Matrix.add_apply,
    Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  ring

private lemma upperQuad_eq_combo (α : ℝ) :
    P.upperQuad α =
      (1 - α) • (Matrix.of fun i j ↦ (P.quad i j).upperVertex) +
        α • (Matrix.of fun i j ↦ (P.quad i j).modalVertex) := by
  ext i j
  simp only [upperQuad_apply, TriangularFuzzyNum.alphaUpper_def, Matrix.add_apply,
    Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  ring

/-- If the lower-vertex matrix `Q¹` and modal-vertex matrix `Q²` are positive semidefinite, then
`P.lowerQuad α` is positive semidefinite for every `α ∈ Set.Icc 0 1`. -/
theorem lowerQuad_posSemidef_of_vertices
    (h0 : (Matrix.of fun i j ↦ (P.quad i j).lowerVertex).PosSemidef)
    (h1 : (Matrix.of fun i j ↦ (P.quad i j).modalVertex).PosSemidef)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) : (P.lowerQuad α).PosSemidef := by
  rw [P.lowerQuad_eq_combo α]
  exact posSemidef_add_smul_of_posSemidef h0 h1 hα

/-- If the upper-vertex matrix `Q³` and modal-vertex matrix `Q²` are positive semidefinite, then
`P.upperQuad α` is positive semidefinite for every `α ∈ Set.Icc 0 1`. -/
theorem upperQuad_posSemidef_of_vertices
    (h0 : (Matrix.of fun i j ↦ (P.quad i j).upperVertex).PosSemidef)
    (h1 : (Matrix.of fun i j ↦ (P.quad i j).modalVertex).PosSemidef)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) : (P.upperQuad α).PosSemidef := by
  rw [P.upperQuad_eq_combo α]
  exact posSemidef_add_smul_of_posSemidef h0 h1 hα

/-- If the lower-vertex matrix `Q¹` and modal-vertex matrix `Q²` are positive definite, then
`P.lowerQuad α` is positive definite for every `α ∈ Set.Icc 0 1`. -/
theorem lowerQuad_posDef_of_vertices
    (h0 : (Matrix.of fun i j ↦ (P.quad i j).lowerVertex).PosDef)
    (h1 : (Matrix.of fun i j ↦ (P.quad i j).modalVertex).PosDef)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) : (P.lowerQuad α).PosDef := by
  rw [P.lowerQuad_eq_combo α]
  exact posDef_add_smul_of_posDef h0 h1 hα

/-- If the upper-vertex matrix `Q³` and modal-vertex matrix `Q²` are positive definite, then
`P.upperQuad α` is positive definite for every `α ∈ Set.Icc 0 1`. -/
theorem upperQuad_posDef_of_vertices
    (h0 : (Matrix.of fun i j ↦ (P.quad i j).upperVertex).PosDef)
    (h1 : (Matrix.of fun i j ↦ (P.quad i j).modalVertex).PosDef)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) : (P.upperQuad α).PosDef := by
  rw [P.upperQuad_eq_combo α]
  exact posDef_add_smul_of_posDef h0 h1 hα

private lemma lowerQuad_zero_eq :
    P.lowerQuad 0 = Matrix.of fun i j ↦ (P.quad i j).lowerVertex := by
  ext i j; simp

private lemma lowerQuad_one_eq :
    P.lowerQuad 1 = Matrix.of fun i j ↦ (P.quad i j).modalVertex := by
  ext i j; simp

private lemma upperQuad_zero_eq :
    P.upperQuad 0 = Matrix.of fun i j ↦ (P.quad i j).upperVertex := by
  ext i j; simp

/-- Levelwise positive semidefiniteness of `P.lowerQuad α` and `P.upperQuad α` for all
`α ∈ [0, 1]` is equivalent to positive semidefiniteness of the three vertex matrices
`Q¹`, `Q²`, and `Q³`. -/
theorem forall_lowerQuad_upperQuad_posSemidef_iff_vertices :
    (∀ α ∈ Set.Icc (0 : ℝ) 1, (P.lowerQuad α).PosSemidef ∧ (P.upperQuad α).PosSemidef) ↔
      (Matrix.of fun i j ↦ (P.quad i j).lowerVertex).PosSemidef ∧
        (Matrix.of fun i j ↦ (P.quad i j).modalVertex).PosSemidef ∧
        (Matrix.of fun i j ↦ (P.quad i j).upperVertex).PosSemidef := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · rw [← P.lowerQuad_zero_eq]
      exact (h 0 ⟨le_rfl, zero_le_one⟩).1
    · rw [← P.lowerQuad_one_eq]
      exact (h 1 ⟨zero_le_one, le_rfl⟩).1
    · rw [← P.upperQuad_zero_eq]
      exact (h 0 ⟨le_rfl, zero_le_one⟩).2
  · rintro ⟨h1, h2, h3⟩ α hα
    exact ⟨P.lowerQuad_posSemidef_of_vertices h1 h2 hα,
      P.upperQuad_posSemidef_of_vertices h3 h2 hα⟩

/-- Levelwise positive definiteness of `P.lowerQuad α` and `P.upperQuad α` for all
`α ∈ [0, 1]` is equivalent to positive definiteness of the three vertex matrices
`Q¹`, `Q²`, and `Q³`. -/
theorem forall_lowerQuad_upperQuad_posDef_iff_vertices :
    (∀ α ∈ Set.Icc (0 : ℝ) 1, (P.lowerQuad α).PosDef ∧ (P.upperQuad α).PosDef) ↔
      (Matrix.of fun i j ↦ (P.quad i j).lowerVertex).PosDef ∧
        (Matrix.of fun i j ↦ (P.quad i j).modalVertex).PosDef ∧
        (Matrix.of fun i j ↦ (P.quad i j).upperVertex).PosDef := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · rw [← P.lowerQuad_zero_eq]
      exact (h 0 ⟨le_rfl, zero_le_one⟩).1
    · rw [← P.lowerQuad_one_eq]
      exact (h 1 ⟨zero_le_one, le_rfl⟩).1
    · rw [← P.upperQuad_zero_eq]
      exact (h 0 ⟨le_rfl, zero_le_one⟩).2
  · rintro ⟨h1, h2, h3⟩ α hα
    exact ⟨P.lowerQuad_posDef_of_vertices h1 h2 hα,
      P.upperQuad_posDef_of_vertices h3 h2 hα⟩

end VertexDecompositions

section ObjectiveEndpointsAndConvexity

variable {ι κ : Type*} [Fintype ι] (P : FuzzyQP ι κ)

/-- For `x ∈ nonnegOrthant ι` and `α ∈ Set.Icc 0 1`, the lower `α`-cut endpoint of `P.obj x`
equals `P.lowerObj α x`. -/
theorem lower_obj_eq_lowerObj {x : ι → ℝ} (hx : x ∈ nonnegOrthant ι) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) : (P.obj x).lower α = P.lowerObj α x := by
  rw [obj_def, FuzzyNumber.lower_add _ _ hα, lower_finset_sum Finset.univ _ hα,
    FuzzyNumber.lower_smul_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) _ hα,
    lower_finset_sum Finset.univ _ hα, lowerObj_def, Optimization.qpObj_def]
  congr 1
  · simp only [dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [FuzzyNumber.lower_smul_of_nonneg (hx j) _ hα, TriangularFuzzyNum.lower_toFuzzyNumber _ hα,
      lowerCost_def, mul_comm]
  · congr 1
    simp only [dotProduct, mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [lower_finset_sum Finset.univ _ hα]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [FuzzyNumber.lower_smul_of_nonneg (mul_nonneg (hx i) (hx j)) _ hα,
      TriangularFuzzyNum.lower_toFuzzyNumber _ hα, lowerQuad_apply]
    ring

/-- For `x ∈ nonnegOrthant ι` and `α ∈ Set.Icc 0 1`, the upper `α`-cut endpoint of `P.obj x`
equals `P.upperObj α x`. -/
theorem upper_obj_eq_upperObj {x : ι → ℝ} (hx : x ∈ nonnegOrthant ι) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) : (P.obj x).upper α = P.upperObj α x := by
  rw [obj_def, FuzzyNumber.upper_add _ _ hα, upper_finset_sum Finset.univ _ hα,
    FuzzyNumber.upper_smul_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) _ hα,
    upper_finset_sum Finset.univ _ hα, upperObj_def, Optimization.qpObj_def]
  congr 1
  · simp only [dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [FuzzyNumber.upper_smul_of_nonneg (hx j) _ hα, TriangularFuzzyNum.upper_toFuzzyNumber _ hα,
      upperCost_def, mul_comm]
  · congr 1
    simp only [dotProduct, mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [upper_finset_sum Finset.univ _ hα]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [FuzzyNumber.upper_smul_of_nonneg (mul_nonneg (hx i) (hx j)) _ hα,
      TriangularFuzzyNum.upper_toFuzzyNumber _ hα, upperQuad_apply]
    ring

end ObjectiveEndpointsAndConvexity

end FuzzyQP

/-! ### Convexity and Closedness of Nonnegative QP Feasible Sets and Optimality -/

section NonnegQPOptimality

variable {ι κ : Type*} [Fintype ι]

/-- The nonnegative orthant `nonnegOrthant ι` is closed in `ι → ℝ`. -/
theorem isClosed_nonnegOrthant (ι : Type*) : IsClosed (nonnegOrthant ι) := by
  have heq : nonnegOrthant ι = ⋂ j : ι, {x : ι → ℝ | 0 ≤ x j} := by ext x; simp
  rw [heq]
  exact isClosed_iInter fun j ↦ isClosed_le continuous_const (continuous_apply j)

/-- The nonnegative orthant `nonnegOrthant ι` is convex in `ι → ℝ`. -/
theorem convex_nonnegOrthant (ι : Type*) : Convex ℝ (nonnegOrthant ι) := by
  intro x hx y hy a b ha hb _ j
  exact add_nonneg (mul_nonneg ha (hx j)) (mul_nonneg hb (hy j))

private lemma nonnegQPFeasibleSet_eq_inter (A : Matrix κ ι ℝ) (b : κ → ℝ) :
    nonnegQPFeasibleSet A b = Optimization.qpFeasibleSet A b ∩ nonnegOrthant ι := by
  ext x
  simp

/-- The nonnegative QP feasible set `nonnegQPFeasibleSet A b` is closed. -/
theorem isClosed_nonnegQPFeasibleSet (A : Matrix κ ι ℝ) (b : κ → ℝ) :
    IsClosed (nonnegQPFeasibleSet A b) := by
  rw [nonnegQPFeasibleSet_eq_inter]
  exact (Optimization.isClosed_qpFeasibleSet A b).inter (isClosed_nonnegOrthant ι)

/-- The nonnegative QP feasible set `nonnegQPFeasibleSet A b` is convex. -/
theorem convex_nonnegQPFeasibleSet (A : Matrix κ ι ℝ) (b : κ → ℝ) :
    Convex ℝ (nonnegQPFeasibleSet A b) := by
  rw [nonnegQPFeasibleSet_eq_inter]
  exact (Optimization.convex_qpFeasibleSet A b).inter (convex_nonnegOrthant ι)

/-- Global primal optimality predicate for a nonnegative quadratic program:
`x ∈ nonnegQPFeasibleSet A b` and `qpObj H g x ≤ qpObj H g y` for all
`y ∈ nonnegQPFeasibleSet A b`. -/
@[expose] def IsNonnegQPPrimalOpt (H : Matrix ι ι ℝ) (g : ι → ℝ) (A : Matrix κ ι ℝ) (b : κ → ℝ)
    (x : ι → ℝ) : Prop :=
  x ∈ nonnegQPFeasibleSet A b ∧
    ∀ y ∈ nonnegQPFeasibleSet A b, Optimization.qpObj H g x ≤ Optimization.qpObj H g y

lemma isNonnegQPPrimalOpt_def (H : Matrix ι ι ℝ) (g : ι → ℝ) (A : Matrix κ ι ℝ) (b : κ → ℝ)
    (x : ι → ℝ) :
    IsNonnegQPPrimalOpt H g A b x =
      (x ∈ nonnegQPFeasibleSet A b ∧
        ∀ y ∈ nonnegQPFeasibleSet A b, Optimization.qpObj H g x ≤ Optimization.qpObj H g y) :=
  rfl

@[simp, grind =]
lemma isNonnegQPPrimalOpt_iff {H : Matrix ι ι ℝ} {g : ι → ℝ} {A : Matrix κ ι ℝ} {b : κ → ℝ}
    {x : ι → ℝ} :
    IsNonnegQPPrimalOpt H g A b x ↔
      x ∈ nonnegQPFeasibleSet A b ∧
        ∀ y ∈ nonnegQPFeasibleSet A b, Optimization.qpObj H g x ≤ Optimization.qpObj H g y :=
  Iff.rfl

/-- For a positive semidefinite Hessian `H`, every local minimizer of `Optimization.qpObj H g` on
`nonnegQPFeasibleSet A b` is globally primal optimal. -/
theorem isNonnegQPPrimalOpt_of_isLocalMinOn {H : Matrix ι ι ℝ} (hH : H.PosSemidef) {g : ι → ℝ}
    {A : Matrix κ ι ℝ} {b : κ → ℝ} {x : ι → ℝ} (hx : x ∈ nonnegQPFeasibleSet A b)
    (hloc : IsLocalMinOn (Optimization.qpObj H g) (nonnegQPFeasibleSet A b) x) :
    IsNonnegQPPrimalOpt H g A b x := by
  refine ⟨hx, fun y hy ↦ ?_⟩
  let γ : ℝ → (ι → ℝ) := fun t ↦ (1 - t) • x + t • y
  have hcont : Continuous γ :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hγ0 : γ 0 = x := by simp [γ]
  have hmem_nhds : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT zero_lt_one
  have hγ_feas : ∀ᶠ t in 𝓝[>] (0 : ℝ), γ t ∈ nonnegQPFeasibleSet A b := by
    filter_upwards [hmem_nhds] with t ht
    exact convex_nonnegQPFeasibleSet A b hx hy (sub_nonneg.mpr ht.2.le) ht.1.le
      (sub_add_cancel 1 t)
  have htend : Tendsto γ (𝓝[>] (0 : ℝ)) (𝓝[nonnegQPFeasibleSet A b] x) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨hγ0 ▸ (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds), hγ_feas⟩
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      t ∈ Set.Ioo (0 : ℝ) 1 ∧ Optimization.qpObj H g x ≤ Optimization.qpObj H g (γ t) :=
    Filter.Eventually.and hmem_nhds (htend.eventually hloc)
  obtain ⟨t, ht, hle⟩ := hev.exists
  have hconv := (Optimization.convexOn_qpObj_of_posSemidef hH g).2 (Set.mem_univ x) (Set.mem_univ y)
    (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
  simp only [smul_eq_mul] at hconv
  have hmul : t * Optimization.qpObj H g x ≤ t * Optimization.qpObj H g y := by
    have : Optimization.qpObj H g x ≤
        (1 - t) * Optimization.qpObj H g x + t * Optimization.qpObj H g y :=
      hle.trans hconv
    linarith
  exact le_of_mul_le_mul_left hmul ht.1

/-- For a positive definite Hessian `H`, the global primal optimal solution of a nonnegative QP is
unique. -/
theorem eq_of_isNonnegQPPrimalOpt_of_posDef {H : Matrix ι ι ℝ} (hH : H.PosDef) {g : ι → ℝ}
    {A : Matrix κ ι ℝ} {b : κ → ℝ} {x y : ι → ℝ}
    (hx : IsNonnegQPPrimalOpt H g A b x) (hy : IsNonnegQPPrimalOpt H g A b y) : x = y := by
  by_contra hne
  have hm : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y ∈ nonnegQPFeasibleSet A b :=
    convex_nonnegQPFeasibleSet A b hx.1 hy.1 (by norm_num) (by norm_num) (by norm_num)
  have hlt : Optimization.qpObj H g ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) <
      (1 / 2 : ℝ) * Optimization.qpObj H g x + (1 / 2 : ℝ) * Optimization.qpObj H g y := by
    simpa [smul_eq_mul] using
      (Optimization.strictConvexOn_qpObj_of_posDef hH g).2 (Set.mem_univ x) (Set.mem_univ y) hne
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hxy : Optimization.qpObj H g x = Optimization.qpObj H g y :=
    le_antisymm (hx.2 y hy.1) (hy.2 x hx.1)
  linarith [hx.2 _ hm]

end NonnegQPOptimality

section FuzzyOptResults

/-- Restriction of fuzzy convexity to a convex subset. -/
theorem IsFuzzyConvexOn.mono {E : Type*} [AddCommMonoid E] [Module ℝ E] {Ω Ω' : Set E}
    {f : E → FuzzyNumber} (hf : IsFuzzyConvexOn Ω f) (hsub : Ω' ⊆ Ω) (hconv : Convex ℝ Ω') :
    IsFuzzyConvexOn Ω' f :=
  ⟨hconv, fun x hx y hy a ha ↦ hf.2 x (hsub hx) y (hsub hy) a ha⟩

/-- Restriction of strict fuzzy convexity to a convex subset. -/
theorem IsStrictFuzzyConvexOn.mono {E : Type*} [AddCommMonoid E] [Module ℝ E] {Ω Ω' : Set E}
    {f : E → FuzzyNumber} (hf : IsStrictFuzzyConvexOn Ω f) (hsub : Ω' ⊆ Ω) (hconv : Convex ℝ Ω') :
    IsStrictFuzzyConvexOn Ω' f :=
  ⟨hconv, fun x hx y hy hxy a ha ↦ hf.2 x (hsub hx) y (hsub hy) hxy a ha⟩

/-- For a convex fuzzy optimization problem (`SajalFQP.tex:175`), every local optimal solution is
a global optimal solution. -/
theorem FuzzyOptProblem.isFuzzyGlobalOpt_of_isFuzzyLocalOpt
    {E : Type*} [AddCommMonoid E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E]
    [ContinuousSMul ℝ E] {prob : FuzzyOptProblem E}
    (hconv : IsFuzzyConvexOn prob.feasibleSet prob.obj)
    {x : E} (hloc : IsFuzzyLocalOpt prob x) :
    IsFuzzyGlobalOpt prob x := by
  rcases hloc with ⟨hx, hloc_ev⟩
  refine ⟨hx, fun y hy α hα ↦ ?_⟩
  let γ : ℝ → E := fun t ↦ t • y + (1 - t) • x
  have hcont : Continuous γ :=
    (continuous_id.smul continuous_const).add
      ((continuous_const.sub continuous_id).smul continuous_const)
  have hγ0 : γ 0 = x := by simp [γ]
  have hmem_nhds : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT zero_lt_one
  have hγ_feas : ∀ᶠ t in 𝓝[>] (0 : ℝ), γ t ∈ prob.feasibleSet := by
    filter_upwards [hmem_nhds] with t ht
    exact hconv.1 hy hx ht.1.le (sub_nonneg.mpr ht.2.le) (add_sub_cancel t 1)
  have htend : Tendsto γ (𝓝[>] (0 : ℝ)) (𝓝[prob.feasibleSet] x) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨hγ0 ▸ (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds), hγ_feas⟩
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      t ∈ Set.Ioo (0 : ℝ) 1 ∧ FuzzyNumberLe (prob.obj x) (prob.obj (γ t)) :=
    Filter.Eventually.and hmem_nhds (htend.eventually hloc_ev)
  obtain ⟨t, ht, hle⟩ := hev.exists
  have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
  have hle_α := hle α hα
  have hconv_α := hconv.2 y hy x hx t ht_mem α hα
  have hlow_rhs : (t • prob.obj y + (1 - t) • prob.obj x).lower α =
      t * (prob.obj y).lower α + (1 - t) * (prob.obj x).lower α := by
    rw [FuzzyNumber.lower_add _ _ hα, FuzzyNumber.lower_smul_of_nonneg ht.1.le _ hα,
      FuzzyNumber.lower_smul_of_nonneg (sub_nonneg.mpr ht.2.le) _ hα]
  have hupp_rhs : (t • prob.obj y + (1 - t) • prob.obj x).upper α =
      t * (prob.obj y).upper α + (1 - t) * (prob.obj x).upper α := by
    rw [FuzzyNumber.upper_add _ _ hα, FuzzyNumber.upper_smul_of_nonneg ht.1.le _ hα,
      FuzzyNumber.upper_smul_of_nonneg (sub_nonneg.mpr ht.2.le) _ hα]
  constructor
  · have hmul : t * (prob.obj x).lower α ≤ t * (prob.obj y).lower α := by
      have : (prob.obj x).lower α ≤
          t * (prob.obj y).lower α + (1 - t) * (prob.obj x).lower α := by
        linarith [hle_α.1, hconv_α.1]
      linarith
    exact le_of_mul_le_mul_left hmul ht.1
  · have hmul : t * (prob.obj x).upper α ≤ t * (prob.obj y).upper α := by
      have : (prob.obj x).upper α ≤
          t * (prob.obj y).upper α + (1 - t) * (prob.obj x).upper α := by
        linarith [hle_α.2, hconv_α.2]
      linarith
    exact le_of_mul_le_mul_left hmul ht.1

/-- For a strictly convex fuzzy optimization problem (`SajalFQP.tex:176`), the global optimal
solution is unique. -/
theorem FuzzyOptProblem.eq_of_isFuzzyGlobalOpt_of_strict
    {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {prob : FuzzyOptProblem E} (hstrict : IsStrictFuzzyConvexOn prob.feasibleSet prob.obj)
    {x y : E} (hx : IsFuzzyGlobalOpt prob x) (hy : IsFuzzyGlobalOpt prob y) : x = y := by
  by_contra hne
  let m : E := (1 / 2 : ℝ) • x + (1 - (1 / 2 : ℝ)) • y
  have hm : m ∈ prob.feasibleSet :=
    hstrict.1 hx.1 hy.1 (by norm_num) (by norm_num) (by norm_num)
  have hlt := hstrict.2 x hx.1 y hy.1 hne (1 / 2 : ℝ) (by norm_num) 1 (by norm_num)
  have hxm := hx.2 m hm 1 (by norm_num)
  have hxy := hx.2 y hy.1 1 (by norm_num)
  have hyx := hy.2 x hx.1 1 (by norm_num)
  have h1 : ((1 / 2 : ℝ) • prob.obj x + (1 - (1 / 2 : ℝ)) • prob.obj y).lower 1 =
      (1 / 2 : ℝ) * (prob.obj x).lower 1 + (1 / 2 : ℝ) * (prob.obj y).lower 1 := by
    rw [FuzzyNumber.lower_add _ _ (by norm_num),
      FuzzyNumber.lower_smul_of_nonneg (by norm_num) _ (by norm_num),
      FuzzyNumber.lower_smul_of_nonneg (by norm_num) _ (by norm_num)]
    ring
  dsimp only [m] at hxm
  linarith [hlt.1, hxm.1, hxy.1, hyx.1]

end FuzzyOptResults

namespace FuzzyQP

section ConvexityAndParametricOptimality

variable {ι κ : Type*} [Fintype ι] (P : FuzzyQP ι κ)

/-- Proposition 3.1: if `P.lowerQuad α` and `P.upperQuad α` are positive semidefinite for all
`α ∈ Set.Icc 0 1`, then `P.obj` is a convex fuzzy mapping on `nonnegOrthant ι`. -/
theorem isFuzzyConvexOn_obj
    (hL : ∀ α ∈ Set.Icc (0 : ℝ) 1, (P.lowerQuad α).PosSemidef)
    (hU : ∀ α ∈ Set.Icc (0 : ℝ) 1, (P.upperQuad α).PosSemidef) :
    IsFuzzyConvexOn (nonnegOrthant ι) P.obj := by
  refine ⟨convex_nonnegOrthant ι, fun x hx y hy a ha α hα ↦ ?_⟩
  have hz : a • x + (1 - a) • y ∈ nonnegOrthant ι :=
    convex_nonnegOrthant ι hx hy ha.1 (sub_nonneg.mpr ha.2) (add_sub_cancel a 1)
  constructor
  · rw [P.lower_obj_eq_lowerObj hz hα, FuzzyNumber.lower_add _ _ hα,
      FuzzyNumber.lower_smul_of_nonneg ha.1 _ hα,
      FuzzyNumber.lower_smul_of_nonneg (sub_nonneg.mpr ha.2) _ hα,
      P.lower_obj_eq_lowerObj hx hα, P.lower_obj_eq_lowerObj hy hα, lowerObj_def, lowerObj_def,
      lowerObj_def]
    simpa [smul_eq_mul] using
      (Optimization.convexOn_qpObj_of_posSemidef (hL α hα) (P.lowerCost α)).2
        (Set.mem_univ x) (Set.mem_univ y) ha.1 (sub_nonneg.mpr ha.2) (add_sub_cancel a 1)
  · rw [P.upper_obj_eq_upperObj hz hα, FuzzyNumber.upper_add _ _ hα,
      FuzzyNumber.upper_smul_of_nonneg ha.1 _ hα,
      FuzzyNumber.upper_smul_of_nonneg (sub_nonneg.mpr ha.2) _ hα,
      P.upper_obj_eq_upperObj hx hα, P.upper_obj_eq_upperObj hy hα, upperObj_def, upperObj_def,
      upperObj_def]
    simpa [smul_eq_mul] using
      (Optimization.convexOn_qpObj_of_posSemidef (hU α hα) (P.upperCost α)).2
        (Set.mem_univ x) (Set.mem_univ y) ha.1 (sub_nonneg.mpr ha.2) (add_sub_cancel a 1)

/-- Strict version of Proposition 3.1: if `P.lowerQuad α` and `P.upperQuad α` are positive
definite for all `α ∈ Set.Icc 0 1`, then `P.obj` is strictly fuzzy convex on `nonnegOrthant ι`. -/
theorem isStrictFuzzyConvexOn_obj
    (hL : ∀ α ∈ Set.Icc (0 : ℝ) 1, (P.lowerQuad α).PosDef)
    (hU : ∀ α ∈ Set.Icc (0 : ℝ) 1, (P.upperQuad α).PosDef) :
    IsStrictFuzzyConvexOn (nonnegOrthant ι) P.obj := by
  refine ⟨convex_nonnegOrthant ι, fun x hx y hy hxy a ha α hα ↦ ?_⟩
  have ha0 : 0 ≤ a := ha.1.le
  have ha1 : 0 ≤ 1 - a := sub_nonneg.mpr ha.2.le
  have hz : a • x + (1 - a) • y ∈ nonnegOrthant ι :=
    convex_nonnegOrthant ι hx hy ha0 ha1 (add_sub_cancel a 1)
  constructor
  · rw [P.lower_obj_eq_lowerObj hz hα, FuzzyNumber.lower_add _ _ hα,
      FuzzyNumber.lower_smul_of_nonneg ha0 _ hα,
      FuzzyNumber.lower_smul_of_nonneg ha1 _ hα,
      P.lower_obj_eq_lowerObj hx hα, P.lower_obj_eq_lowerObj hy hα, lowerObj_def, lowerObj_def,
      lowerObj_def]
    simpa [smul_eq_mul] using
      (Optimization.strictConvexOn_qpObj_of_posDef (hL α hα) (P.lowerCost α)).2
        (Set.mem_univ x) (Set.mem_univ y) hxy ha.1 (sub_pos.mpr ha.2) (add_sub_cancel a 1)
  · rw [P.upper_obj_eq_upperObj hz hα, FuzzyNumber.upper_add _ _ hα,
      FuzzyNumber.upper_smul_of_nonneg ha0 _ hα,
      FuzzyNumber.upper_smul_of_nonneg ha1 _ hα,
      P.upper_obj_eq_upperObj hx hα, P.upper_obj_eq_upperObj hy hα, upperObj_def, upperObj_def,
      upperObj_def]
    simpa [smul_eq_mul] using
      (Optimization.strictConvexOn_qpObj_of_posDef (hU α hα) (P.upperCost α)).2
        (Set.mem_univ x) (Set.mem_univ y) hxy ha.1 (sub_pos.mpr ha.2) (add_sub_cancel a 1)

/-- Proposition 3.1 (`SajalFQP.tex:157–159`) from vertex definiteness: if the three vertex
matrices `Q¹`, `Q²`, and `Q³` are positive semidefinite, then `P.obj` is a convex fuzzy mapping
on `nonnegOrthant ι`. -/
theorem isFuzzyConvexOn_obj_of_vertices
    (h1 : (Matrix.of fun i j ↦ (P.quad i j).lowerVertex).PosSemidef)
    (h2 : (Matrix.of fun i j ↦ (P.quad i j).modalVertex).PosSemidef)
    (h3 : (Matrix.of fun i j ↦ (P.quad i j).upperVertex).PosSemidef) :
    IsFuzzyConvexOn (nonnegOrthant ι) P.obj :=
  P.isFuzzyConvexOn_obj
    (fun _ hα ↦ P.lowerQuad_posSemidef_of_vertices h1 h2 hα)
    (fun _ hα ↦ P.upperQuad_posSemidef_of_vertices h3 h2 hα)

/-- Strict Proposition 3.1 (`SajalFQP.tex:157–159, 176`) from vertex definiteness: if the three
vertex matrices `Q¹`, `Q²`, and `Q³` are positive definite, then `P.obj` is strictly fuzzy convex
on `nonnegOrthant ι`. -/
theorem isStrictFuzzyConvexOn_obj_of_vertices
    (h1 : (Matrix.of fun i j ↦ (P.quad i j).lowerVertex).PosDef)
    (h2 : (Matrix.of fun i j ↦ (P.quad i j).modalVertex).PosDef)
    (h3 : (Matrix.of fun i j ↦ (P.quad i j).upperVertex).PosDef) :
    IsStrictFuzzyConvexOn (nonnegOrthant ι) P.obj :=
  P.isStrictFuzzyConvexOn_obj
    (fun _ hα ↦ P.lowerQuad_posDef_of_vertices h1 h2 hα)
    (fun _ hα ↦ P.upperQuad_posDef_of_vertices h3 h2 hα)

/-- The lower-bound parametric feasible set `P.lowerFeasibleSet α` is closed. -/
theorem isClosed_lowerFeasibleSet (α : ℝ) : IsClosed (P.lowerFeasibleSet α) :=
  isClosed_nonnegQPFeasibleSet (P.lowerMat α) (P.lowerRhs α)

/-- The lower-bound parametric feasible set `P.lowerFeasibleSet α` is convex. -/
theorem convex_lowerFeasibleSet (α : ℝ) : Convex ℝ (P.lowerFeasibleSet α) :=
  convex_nonnegQPFeasibleSet (P.lowerMat α) (P.lowerRhs α)

/-- The upper-bound parametric feasible set `P.upperFeasibleSet α` is closed. -/
theorem isClosed_upperFeasibleSet (α : ℝ) : IsClosed (P.upperFeasibleSet α) :=
  isClosed_nonnegQPFeasibleSet (P.upperMat α) (P.upperRhs α)

/-- The upper-bound parametric feasible set `P.upperFeasibleSet α` is convex. -/
theorem convex_upperFeasibleSet (α : ℝ) : Convex ℝ (P.upperFeasibleSet α) :=
  convex_nonnegQPFeasibleSet (P.upperMat α) (P.upperRhs α)

/-- The combined `α`-cut feasible set `P.alphaFeasibleSet α` is closed. -/
theorem isClosed_alphaFeasibleSet (α : ℝ) : IsClosed (P.alphaFeasibleSet α) :=
  (P.isClosed_lowerFeasibleSet α).inter (P.isClosed_upperFeasibleSet α)

/-- The combined `α`-cut feasible set `P.alphaFeasibleSet α` is convex. -/
theorem convex_alphaFeasibleSet (α : ℝ) : Convex ℝ (P.alphaFeasibleSet α) :=
  (P.convex_lowerFeasibleSet α).inter (P.convex_upperFeasibleSet α)

/-- Global primal optimality predicate for the lower `α`-cut parametric QP (Eq. (6)). -/
@[expose] def IsQPPrimalOptLower (α : ℝ) (x : ι → ℝ) : Prop :=
  IsNonnegQPPrimalOpt (P.lowerQuad α) (P.lowerCost α) (P.lowerMat α) (P.lowerRhs α) x

lemma isQPPrimalOptLower_def (α : ℝ) (x : ι → ℝ) :
    P.IsQPPrimalOptLower α x =
      (x ∈ P.lowerFeasibleSet α ∧
        ∀ y ∈ P.lowerFeasibleSet α, P.lowerObj α x ≤ P.lowerObj α y) :=
  rfl

@[simp, grind =]
lemma isQPPrimalOptLower_iff {α : ℝ} {x : ι → ℝ} :
    P.IsQPPrimalOptLower α x ↔
      x ∈ P.lowerFeasibleSet α ∧
        ∀ y ∈ P.lowerFeasibleSet α, P.lowerObj α x ≤ P.lowerObj α y :=
  Iff.rfl

/-- Global primal optimality predicate for the upper `α`-cut parametric QP (Eq. (7)). -/
@[expose] def IsQPPrimalOptUpper (α : ℝ) (x : ι → ℝ) : Prop :=
  IsNonnegQPPrimalOpt (P.upperQuad α) (P.upperCost α) (P.upperMat α) (P.upperRhs α) x

lemma isQPPrimalOptUpper_def (α : ℝ) (x : ι → ℝ) :
    P.IsQPPrimalOptUpper α x =
      (x ∈ P.upperFeasibleSet α ∧
        ∀ y ∈ P.upperFeasibleSet α, P.upperObj α x ≤ P.upperObj α y) :=
  rfl

@[simp, grind =]
lemma isQPPrimalOptUpper_iff {α : ℝ} {x : ι → ℝ} :
    P.IsQPPrimalOptUpper α x ↔
      x ∈ P.upperFeasibleSet α ∧
        ∀ y ∈ P.upperFeasibleSet α, P.upperObj α x ≤ P.upperObj α y :=
  Iff.rfl

/-- Local-implies-global optimality for the lower `α`-cut parametric QP when `P.lowerQuad α` is
positive semidefinite. -/
theorem isQPPrimalOpt_lower_of_isLocalMinOn {α : ℝ} (hQ : (P.lowerQuad α).PosSemidef) {x : ι → ℝ}
    (hx : x ∈ P.lowerFeasibleSet α)
    (hloc : IsLocalMinOn (P.lowerObj α) (P.lowerFeasibleSet α) x) :
    P.IsQPPrimalOptLower α x :=
  isNonnegQPPrimalOpt_of_isLocalMinOn hQ hx hloc

/-- Local-implies-global optimality for the upper `α`-cut parametric QP when `P.upperQuad α` is
positive semidefinite. -/
theorem isQPPrimalOpt_upper_of_isLocalMinOn {α : ℝ} (hQ : (P.upperQuad α).PosSemidef) {x : ι → ℝ}
    (hx : x ∈ P.upperFeasibleSet α)
    (hloc : IsLocalMinOn (P.upperObj α) (P.upperFeasibleSet α) x) :
    P.IsQPPrimalOptUpper α x :=
  isNonnegQPPrimalOpt_of_isLocalMinOn hQ hx hloc

/-- Uniqueness of the global primal optimal solution for the lower `α`-cut parametric QP when
`P.lowerQuad α` is positive definite. -/
theorem eq_of_isQPPrimalOpt_lower_of_posDef {α : ℝ} (hQ : (P.lowerQuad α).PosDef) {x y : ι → ℝ}
    (hx : P.IsQPPrimalOptLower α x) (hy : P.IsQPPrimalOptLower α y) : x = y :=
  eq_of_isNonnegQPPrimalOpt_of_posDef hQ hx hy

/-- Uniqueness of the global primal optimal solution for the upper `α`-cut parametric QP when
`P.upperQuad α` is positive definite. -/
theorem eq_of_isQPPrimalOpt_upper_of_posDef {α : ℝ} (hQ : (P.upperQuad α).PosDef) {x y : ι → ℝ}
    (hx : P.IsQPPrimalOptUpper α x) (hy : P.IsQPPrimalOptUpper α y) : x = y :=
  eq_of_isNonnegQPPrimalOpt_of_posDef hQ hx hy

/-- Fuzzy local-to-global optimality for `P.toFuzzyOptProblem α` (`SajalFQP.tex:175`): when
`P.lowerQuad β` and `P.upperQuad β` are positive semidefinite for all `β ∈ [0, 1]`, any fuzzy
local optimal solution of `P.toFuzzyOptProblem α` is a fuzzy global optimal solution. -/
theorem isFuzzyGlobalOpt_toFuzzyOptProblem_of_isFuzzyLocalOpt
    (hL : ∀ β ∈ Set.Icc (0 : ℝ) 1, (P.lowerQuad β).PosSemidef)
    (hU : ∀ β ∈ Set.Icc (0 : ℝ) 1, (P.upperQuad β).PosSemidef)
    {α : ℝ} {x : ι → ℝ} (hloc : IsFuzzyLocalOpt (P.toFuzzyOptProblem α) x) :
    IsFuzzyGlobalOpt (P.toFuzzyOptProblem α) x := by
  have hsub : P.alphaFeasibleSet α ⊆ nonnegOrthant ι := fun _ hy ↦ hy.1.2
  have hconv : IsFuzzyConvexOn (P.toFuzzyOptProblem α).feasibleSet (P.toFuzzyOptProblem α).obj :=
    (P.isFuzzyConvexOn_obj hL hU).mono hsub (P.convex_alphaFeasibleSet α)
  exact FuzzyOptProblem.isFuzzyGlobalOpt_of_isFuzzyLocalOpt hconv hloc

/-- Uniqueness of the fuzzy global optimal solution of `P.toFuzzyOptProblem α` (`SajalFQP.tex:176`)
when `P.lowerQuad β` and `P.upperQuad β` are positive definite for all `β ∈ [0, 1]`. -/
theorem eq_of_isFuzzyGlobalOpt_toFuzzyOptProblem_of_strict
    (hL : ∀ β ∈ Set.Icc (0 : ℝ) 1, (P.lowerQuad β).PosDef)
    (hU : ∀ β ∈ Set.Icc (0 : ℝ) 1, (P.upperQuad β).PosDef)
    {α : ℝ} {x y : ι → ℝ}
    (hx : IsFuzzyGlobalOpt (P.toFuzzyOptProblem α) x)
    (hy : IsFuzzyGlobalOpt (P.toFuzzyOptProblem α) y) : x = y := by
  have hsub : P.alphaFeasibleSet α ⊆ nonnegOrthant ι := fun _ hz ↦ hz.1.2
  have hstrict :
      IsStrictFuzzyConvexOn (P.toFuzzyOptProblem α).feasibleSet (P.toFuzzyOptProblem α).obj :=
    (P.isStrictFuzzyConvexOn_obj hL hU).mono hsub (P.convex_alphaFeasibleSet α)
  exact FuzzyOptProblem.eq_of_isFuzzyGlobalOpt_of_strict hstrict hx hy

/-- Non-vacuity witness for Proposition 3.1 and fuzzy global optimality (`SajalFQP.tex:157–176`):
there exists a nontrivial two-variable `FuzzyQP` with strictly positive definite vertex matrices
`Q¹`, `Q²`, `Q³` and a nonzero point `x* = (1/4, 1/4)` that is simultaneously a fuzzy local and
unique global optimal solution of `P.toFuzzyOptProblem 0`. -/
theorem exists_strictFuzzyConvex_fuzzyOpt_witness_fin2 :
    ∃ (P : FuzzyQP (Fin 2) (Fin 2)) (xStar : Fin 2 → ℝ),
      xStar ≠ 0 ∧
        (Matrix.of fun i j ↦ (P.quad i j).lowerVertex).PosDef ∧
        (Matrix.of fun i j ↦ (P.quad i j).modalVertex).PosDef ∧
        (Matrix.of fun i j ↦ (P.quad i j).upperVertex).PosDef ∧
        IsStrictFuzzyConvexOn (nonnegOrthant (Fin 2)) P.obj ∧
        IsFuzzyLocalOpt (P.toFuzzyOptProblem 0) xStar ∧
        IsFuzzyGlobalOpt (P.toFuzzyOptProblem 0) xStar := by
  let qDiag : TriangularFuzzyNum := ⟨2, 3, 4, by norm_num, by norm_num⟩
  let z0 : TriangularFuzzyNum := ⟨0, 0, 0, le_rfl, le_rfl⟩
  let c0 : TriangularFuzzyNum := ⟨-2, -2, -2, le_rfl, le_rfl⟩
  let o1 : TriangularFuzzyNum := ⟨1, 1, 1, le_rfl, le_rfl⟩
  let b : TriangularFuzzyNum := ⟨1 / 4, 1 / 4, 1 / 4, le_rfl, le_rfl⟩
  let P : FuzzyQP (Fin 2) (Fin 2) :=
    { cost := ![c0, c0]
      quad := ![![qDiag, z0], ![z0, qDiag]]
      mat := ![![o1, z0], ![z0, o1]]
      rhs := ![b, b] }
  let xStar : Fin 2 → ℝ := ![1 / 4, 1 / 4]
  have h1 : (Matrix.of fun i j ↦ (P.quad i j).lowerVertex).PosDef := by
    rw [show (Matrix.of fun i j ↦ (P.quad i j).lowerVertex) =
        (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) by
      ext i j; fin_cases i <;> fin_cases j <;> simp [P, qDiag, z0]]
    exact Matrix.PosDef.one.smul (by norm_num)
  have h2 : (Matrix.of fun i j ↦ (P.quad i j).modalVertex).PosDef := by
    rw [show (Matrix.of fun i j ↦ (P.quad i j).modalVertex) =
        (3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) by
      ext i j; fin_cases i <;> fin_cases j <;> simp [P, qDiag, z0]]
    exact Matrix.PosDef.one.smul (by norm_num)
  have h3 : (Matrix.of fun i j ↦ (P.quad i j).upperVertex).PosDef := by
    rw [show (Matrix.of fun i j ↦ (P.quad i j).upperVertex) =
        (4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) by
      ext i j; fin_cases i <;> fin_cases j <;> simp [P, qDiag, z0]]
    exact Matrix.PosDef.one.smul (by norm_num)
  have hstrict : IsStrictFuzzyConvexOn (nonnegOrthant (Fin 2)) P.obj :=
    P.isStrictFuzzyConvexOn_obj_of_vertices h1 h2 h3
  have hx_feas : xStar ∈ (P.toFuzzyOptProblem 0).feasibleSet := by
    simp only [toFuzzyOptProblem_feasibleSet, mem_alphaFeasibleSet_iff,
      mem_lowerFeasibleSet_iff, mem_upperFeasibleSet_iff, isNonnegQPFeasible_iff]
    refine ⟨⟨fun i ↦ ?_, fun j ↦ ?_⟩, ⟨fun i ↦ ?_, fun j ↦ ?_⟩⟩
    · fin_cases i <;>
        simp [P, xStar, o1, z0, b, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · fin_cases j <;> simp [xStar]
    · fin_cases i <;>
        simp [P, xStar, o1, z0, b, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · fin_cases j <;> simp [xStar]
  have hglob : IsFuzzyGlobalOpt (P.toFuzzyOptProblem 0) xStar := by
    refine ⟨hx_feas, fun y hy β hβ ↦ ?_⟩
    have hy_nn : y ∈ nonnegOrthant (Fin 2) := hy.1.2
    have hx_nn : xStar ∈ nonnegOrthant (Fin 2) := hx_feas.1.2
    have hy0_le : y 0 ≤ 1 / 4 := by
      have := hy.1.1 0
      simpa [P, o1, z0, b, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
    have hy1_le : y 1 ≤ 1 / 4 := by
      have := hy.1.1 1
      simpa [P, o1, z0, b, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
    have hy0_nn : 0 ≤ y 0 := hy_nn 0
    have hy1_nn : 0 ≤ y 1 := hy_nn 1
    simp only [toFuzzyOptProblem_obj]
    rw [P.lower_obj_eq_lowerObj hx_nn hβ, P.lower_obj_eq_lowerObj hy_nn hβ,
      P.upper_obj_eq_upperObj hx_nn hβ, P.upper_obj_eq_upperObj hy_nn hβ]
    have hqL : P.lowerQuad β = !![2 + β, 0; 0, 2 + β] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [P, qDiag, z0, TriangularFuzzyNum.alphaLower_def] <;> ring
    have hqU : P.upperQuad β = !![4 - β, 0; 0, 4 - β] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [P, qDiag, z0, TriangularFuzzyNum.alphaUpper_def] <;> ring
    have hcL : P.lowerCost β = ![-2, -2] := by
      ext j; fin_cases j <;> simp [P, c0]
    have hcU : P.upperCost β = ![-2, -2] := by
      ext j; fin_cases j <;> simp [P, c0]
    have hquad_ge : ∀ (k t : ℝ), k ≤ 4 → t ≤ 1 / 4 → 0 ≤ t →
        -(2 * (1 / 4)) + 2⁻¹ * ((1 / 4) * (k * (1 / 4))) ≤ -(2 * t) + 2⁻¹ * (t * (k * t)) := by
      intro k t hk4 ht4 ht0
      have hkt : k * (1 / 4 + t) ≤ 4 * (1 / 2) := by
        nlinarith
      have hnonneg : 0 ≤ (1 / 4 - t) * (2 - 2⁻¹ * (k * (1 / 4 + t))) :=
        mul_nonneg (by linarith) (by linarith)
      have hdiff : -(2 * t) + 2⁻¹ * (t * (k * t)) -
          (-(2 * (1 / 4)) + 2⁻¹ * ((1 / 4) * (k * (1 / 4)))) =
          (1 / 4 - t) * (2 - 2⁻¹ * (k * (1 / 4 + t))) := by ring
      linarith
    constructor
    · simp [lowerObj_def, Optimization.qpObj_def, hqL, hcL, dotProduct, Matrix.mulVec,
        Fin.sum_univ_two, xStar]
      have h0 := hquad_ge (2 + β) (y 0) (by linarith [hβ.2]) hy0_le hy0_nn
      have h1 := hquad_ge (2 + β) (y 1) (by linarith [hβ.2]) hy1_le hy1_nn
      norm_num at h0 h1 ⊢
      linarith
    · simp [upperObj_def, Optimization.qpObj_def, hqU, hcU, dotProduct, Matrix.mulVec,
        Fin.sum_univ_two, xStar]
      have h0 := hquad_ge (4 - β) (y 0) (by linarith [hβ.1]) hy0_le hy0_nn
      have h1 := hquad_ge (4 - β) (y 1) (by linarith [hβ.1]) hy1_le hy1_nn
      norm_num at h0 h1 ⊢
      linarith
  have hloc : IsFuzzyLocalOpt (P.toFuzzyOptProblem 0) xStar :=
    ⟨hx_feas, eventually_nhdsWithin_of_forall fun y hy ↦ hglob.2 y hy⟩
  have hne : xStar ≠ 0 := by
    intro h0
    have hval := congr_fun h0 0
    simp [xStar] at hval
  exact ⟨P, xStar, hne, h1, h2, h3, hstrict, hloc, hglob⟩

end ConvexityAndParametricOptimality

/-! ### Section 4: Parametric QP Bounding, Monotonicity in $\alpha$, and Modal Coincidence -/

section BoundsAndCoincidence

variable {ι κ : Type*} (P : FuzzyQP ι κ)

private lemma lowerCost_one_eq_upperCost_one : P.lowerCost 1 = P.upperCost 1 := by
  ext j; simp

private lemma lowerQuad_one_eq_upperQuad_one : P.lowerQuad 1 = P.upperQuad 1 := by
  ext i j; simp

private lemma lowerMat_one_eq_upperMat_one : P.lowerMat 1 = P.upperMat 1 := by
  ext i j; simp

private lemma lowerRhs_one_eq_upperRhs_one : P.lowerRhs 1 = P.upperRhs 1 := by
  ext i; simp

section WithFintype

variable [Fintype ι]

/-- Step-6 modal coincidence of feasible sets at `α = 1`: `S_L(1) = S_U(1)`. -/
theorem lowerFeasibleSet_one_eq_upperFeasibleSet_one :
    P.lowerFeasibleSet 1 = P.upperFeasibleSet 1 := by
  rw [lowerFeasibleSet_def, upperFeasibleSet_def, P.lowerMat_one_eq_upperMat_one,
    P.lowerRhs_one_eq_upperRhs_one]

/-- When the lower and upper `α`-cut right-hand sides satisfy `P.upperRhs α i ≤ P.lowerRhs α i`
for all `i`, the upper-cut feasible set is contained in the lower-cut feasible set:
`S_U(α) ⊆ S_L(α)`. -/
theorem upperFeasibleSet_subset_lowerFeasibleSet_of_rhs_le {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hb : ∀ i, P.upperRhs α i ≤ P.lowerRhs α i) :
    P.upperFeasibleSet α ⊆ P.lowerFeasibleSet α := by
  intro x hx
  rcases P.mem_upperFeasibleSet_iff.mp hx with ⟨hAx, hx_nn⟩
  refine P.mem_lowerFeasibleSet_iff.mpr ⟨fun i ↦ ?_, hx_nn⟩
  have hmat : (P.lowerMat α *ᵥ x) i ≤ (P.upperMat α *ᵥ x) i := by
    simp only [mulVec, dotProduct]
    refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right ?_ (hx_nn j)
    rw [lowerMat_apply, upperMat_apply]
    exact (P.mat i j).alphaLower_le_alphaUpper hα
  exact hmat.trans ((hAx i).trans (hb i))

/-- When the lower and upper `α`-cut right-hand sides coincide (`P.lowerRhs α = P.upperRhs α`),
the upper-cut feasible set is contained in the lower-cut feasible set: `S_U(α) ⊆ S_L(α)`. -/
theorem upperFeasibleSet_subset_lowerFeasibleSet_of_rhs_eq {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hb : P.lowerRhs α = P.upperRhs α) :
    P.upperFeasibleSet α ⊆ P.lowerFeasibleSet α :=
  P.upperFeasibleSet_subset_lowerFeasibleSet_of_rhs_le hα fun i ↦ by rw [hb]

/-- Pointwise objective bounding for `α ∈ Set.Icc 0 1` and `x ∈ nonnegOrthant ι`:
`z_α^L(x) ≤ z_α^U(x)`. -/
theorem lowerObj_le_upperObj {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) {x : ι → ℝ}
    (hx : x ∈ nonnegOrthant ι) : P.lowerObj α x ≤ P.upperObj α x := by
  rw [← P.lower_obj_eq_lowerObj hx hα, ← P.upper_obj_eq_upperObj hx hα]
  exact (P.obj x).lower_le_upper hα.2

/-- Monotonicity of the lower `α`-cut objective in `α` for `0 ≤ α₁ ≤ α₂ ≤ 1` and
`x ∈ nonnegOrthant ι`: `z_{α₁}^L(x) ≤ z_{α₂}^L(x)`. -/
theorem lowerObj_mono_alpha {x : ι → ℝ} (hx : x ∈ nonnegOrthant ι) {α₁ α₂ : ℝ} (hα₁ : 0 ≤ α₁)
    (hα₁₂ : α₁ ≤ α₂) (hα₂ : α₂ ≤ 1) : P.lowerObj α₁ x ≤ P.lowerObj α₂ x := by
  have hα₁_mem : α₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨hα₁, hα₁₂.trans hα₂⟩
  have hα₂_mem : α₂ ∈ Set.Icc (0 : ℝ) 1 := ⟨hα₁.trans hα₁₂, hα₂⟩
  rw [← P.lower_obj_eq_lowerObj hx hα₁_mem, ← P.lower_obj_eq_lowerObj hx hα₂_mem]
  exact (P.obj x).lower_le_lower_of_le hα₁₂ hα₂

/-- Antitonicity of the upper `α`-cut objective in `α` for `0 ≤ α₁ ≤ α₂ ≤ 1` and
`x ∈ nonnegOrthant ι`: `z_{α₂}^U(x) ≤ z_{α₁}^U(x)`. -/
theorem upperObj_anti_alpha {x : ι → ℝ} (hx : x ∈ nonnegOrthant ι) {α₁ α₂ : ℝ} (hα₁ : 0 ≤ α₁)
    (hα₁₂ : α₁ ≤ α₂) (hα₂ : α₂ ≤ 1) : P.upperObj α₂ x ≤ P.upperObj α₁ x := by
  have hα₁_mem : α₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨hα₁, hα₁₂.trans hα₂⟩
  have hα₂_mem : α₂ ∈ Set.Icc (0 : ℝ) 1 := ⟨hα₁.trans hα₁₂, hα₂⟩
  rw [← P.upper_obj_eq_upperObj hx hα₂_mem, ← P.upper_obj_eq_upperObj hx hα₁_mem]
  exact (P.obj x).upper_le_upper_of_le hα₁₂ hα₂

/-- Combined nested objective inequality chain `z_{α₁}^L(x) ≤ z_{α₂}^L(x) ≤ z_{α₂}^U(x) ≤
z_{α₁}^U(x)` for `0 ≤ α₁ ≤ α₂ ≤ 1` and `x ∈ nonnegOrthant ι`. -/
theorem lowerObj_le_lowerObj_le_upperObj_le_upperObj {x : ι → ℝ} (hx : x ∈ nonnegOrthant ι)
    {α₁ α₂ : ℝ} (hα₁ : 0 ≤ α₁) (hα₁₂ : α₁ ≤ α₂) (hα₂ : α₂ ≤ 1) :
    P.lowerObj α₁ x ≤ P.lowerObj α₂ x ∧
      P.lowerObj α₂ x ≤ P.upperObj α₂ x ∧
      P.upperObj α₂ x ≤ P.upperObj α₁ x :=
  ⟨P.lowerObj_mono_alpha hx hα₁ hα₁₂ hα₂,
    P.lowerObj_le_upperObj ⟨hα₁.trans hα₁₂, hα₂⟩ hx,
    P.upperObj_anti_alpha hx hα₁ hα₁₂ hα₂⟩

/-- Step-6 modal coincidence of objectives at `α = 1`: `z_1^L(x) = z_1^U(x)`. -/
theorem lowerObj_one_eq_upperObj_one (x : ι → ℝ) : P.lowerObj 1 x = P.upperObj 1 x := by
  rw [lowerObj_def, upperObj_def, P.lowerQuad_one_eq_upperQuad_one,
    P.lowerCost_one_eq_upperCost_one]

/-- Step-6 modal coincidence of primal optimality at `α = 1`: `x` is optimal for the lower-bound
QP at `α = 1` if and only if it is optimal for the upper-bound QP at `α = 1`. -/
theorem isQPPrimalOpt_lower_one_iff_upper_one (x : ι → ℝ) :
    P.IsQPPrimalOptLower 1 x ↔ P.IsQPPrimalOptUpper 1 x := by
  rw [isQPPrimalOptLower_def, isQPPrimalOptUpper_def,
    P.lowerFeasibleSet_one_eq_upperFeasibleSet_one]
  refine and_congr_right fun _ ↦ forall₂_congr fun y _ ↦ ?_
  rw [P.lowerObj_one_eq_upperObj_one x, P.lowerObj_one_eq_upperObj_one y]

/-- Optimal objective value bounding: whenever `P.upperFeasibleSet α ⊆ P.lowerFeasibleSet α`,
any optimal solution `xL` of the lower `α`-cut QP and any optimal solution `xU` of the upper
`α`-cut QP satisfy `P.lowerObj α xL ≤ P.upperObj α xU`. -/
theorem lowerObj_opt_le_upperObj_opt_of_subset {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hsub : P.upperFeasibleSet α ⊆ P.lowerFeasibleSet α) {xL xU : ι → ℝ}
    (hxL : P.IsQPPrimalOptLower α xL) (hxU : P.IsQPPrimalOptUpper α xU) :
    P.lowerObj α xL ≤ P.upperObj α xU := by
  have hxU_low : xU ∈ P.lowerFeasibleSet α := hsub hxU.1
  have hxU_nn : xU ∈ nonnegOrthant ι := (P.mem_lowerFeasibleSet_iff.mp hxU_low).2
  exact (hxL.2 xU hxU_low).trans (P.lowerObj_le_upperObj hα hxU_nn)

end WithFintype

/-- Without `P.upperFeasibleSet α ⊆ P.lowerFeasibleSet α`, the optimal value of Eq. (6)
(`SajalFQP.tex:193–199`) can strictly exceed that of Eq. (7) (`SajalFQP.tex:202–208`) even when
all vertex matrices `Q¹`, `Q²`, `Q³` are positive definite and both feasible sets are nonempty. -/
theorem exists_lowerObj_opt_gt_upperObj_opt :
    ∃ (P : FuzzyQP (Fin 1) (Fin 1)) (xL xU : Fin 1 → ℝ),
      (Matrix.of fun i j ↦ (P.quad i j).lowerVertex).PosDef ∧
      (Matrix.of fun i j ↦ (P.quad i j).modalVertex).PosDef ∧
      (Matrix.of fun i j ↦ (P.quad i j).upperVertex).PosDef ∧
      P.IsQPPrimalOptLower 0 xL ∧
      P.IsQPPrimalOptUpper 0 xU ∧
      P.upperObj 0 xU < P.lowerObj 0 xL := by
  let c : TriangularFuzzyNum := ⟨-1, -1, -1, le_rfl, le_rfl⟩
  let q : TriangularFuzzyNum := ⟨2, 2, 2, le_rfl, le_rfl⟩
  let a : TriangularFuzzyNum := ⟨1, 1, 1, le_rfl, le_rfl⟩
  let b : TriangularFuzzyNum := ⟨0, 1, 2, by norm_num, by norm_num⟩
  let P : FuzzyQP (Fin 1) (Fin 1) :=
    { cost := ![c]
      quad := ![![q]]
      mat := ![![a]]
      rhs := ![b] }
  let xL : Fin 1 → ℝ := ![0]
  let xU : Fin 1 → ℝ := ![1 / 2]
  have h1 : (Matrix.of fun i j ↦ (P.quad i j).lowerVertex).PosDef := by
    rw [show (Matrix.of fun i j ↦ (P.quad i j).lowerVertex) =
        (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) by
      ext i j; fin_cases i; fin_cases j; simp [P, q]]
    exact Matrix.PosDef.one.smul (by norm_num)
  have h2 : (Matrix.of fun i j ↦ (P.quad i j).modalVertex).PosDef := by
    simpa [P, q] using h1
  have h3 : (Matrix.of fun i j ↦ (P.quad i j).upperVertex).PosDef := by
    simpa [P, q] using h1
  have hxL : P.IsQPPrimalOptLower 0 xL := by
    rw [P.isQPPrimalOptLower_iff]
    refine ⟨⟨fun i ↦ ?_, fun j ↦ ?_⟩, fun y hy ↦ ?_⟩
    · fin_cases i; simp [P, a, b, xL, Matrix.mulVec, dotProduct]
    · fin_cases j; simp [xL]
    · have hy0 : y 0 ≤ 0 := by
        simpa [P, a, b, Matrix.mulVec, dotProduct] using hy.1 0
      have hy0_nn : 0 ≤ y 0 := hy.2 0
      have hy_eq : y 0 = 0 := le_antisymm hy0 hy0_nn
      simp [lowerObj_def, Optimization.qpObj_def, P, c, q, xL, dotProduct, Matrix.mulVec, hy_eq]
  have hxU : P.IsQPPrimalOptUpper 0 xU := by
    rw [P.isQPPrimalOptUpper_iff]
    refine ⟨⟨fun i ↦ ?_, fun j ↦ ?_⟩, fun y hy ↦ ?_⟩
    · fin_cases i; simp [P, a, b, xU, Matrix.mulVec, dotProduct]; norm_num
    · fin_cases j; simp [xU]
    · simp only [upperObj_def, Optimization.qpObj_def, dotProduct, Matrix.mulVec,
        Fin.sum_univ_one, Fin.isValue, P.upperCost_apply, P.upperQuad_apply, P, c, q,
        TriangularFuzzyNum.alphaUpper_zero, Matrix.cons_val_zero, xU]
      nlinarith [sq_nonneg (y 0 - 1 / 2)]
  have hlt : P.upperObj 0 xU < P.lowerObj 0 xL := by
    simp only [upperObj_def, lowerObj_def, Optimization.qpObj_def, dotProduct, Matrix.mulVec,
      Fin.sum_univ_one, Fin.isValue, P.upperCost_apply, P.upperQuad_apply, P.lowerCost_apply,
      P.lowerQuad_apply, P, c, q, TriangularFuzzyNum.alphaUpper_zero,
      TriangularFuzzyNum.alphaLower_zero, Matrix.cons_val_zero, xU, xL]
    norm_num
  exact ⟨P, xL, xU, h1, h2, h3, hxL, hxU, hlt⟩

end BoundsAndCoincidence

end FuzzyQP

end Papers.arxiv_2206_07524
