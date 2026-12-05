/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Frommer, Daniel B. Szyld, "On the
   Convergence of Randomized and Greedy Relaxation Schemes for Solving Nonsingular Linear
   Systems of Equations", arXiv:2209.03757, https://arxiv.org/abs/2209.03757, DOI:
   https://doi.org/10.1007/s11075-022-01431-7. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.HMatrixSplitting
public import Papers.arxiv_2209_03757.WeightedL1Relaxation

/-!
# H-Matrix Characterizations, Jacobi Contraction, and Preconditioned-Residual Relaxation

Formalization of Section 4 (`lines 867–952`) of Andreas Frommer and Daniel B. Szyld, *On the
Convergence of Randomized and Greedy Relaxation Schemes for Solving Nonsingular Linear Systems of
Equations* (`arXiv:2209.03757`), covering M-matrices, constructive generalized diagonal-dominance
witnesses, Jacobi weighted `ℓ¹` contraction, and unrelaxed Gauss–Seidel and Gauss–Southwell
convergence in `‖·‖_{1,w}` (companion modules `HMatrixRightJacobi` and `HMatrixRelaxedRGS` cover
the remainder of Section 4).

## Main declarations

* `Papers.arxiv_2209_03757.isNonsingularMMatrix_iff_isZMatrix_and_unit_inv_nonneg`,
  `Papers.arxiv_2209_03757.vectors_for_H_row`, `Papers.arxiv_2209_03757.vectors_for_H_col`:
  M-matrix characterization and witnesses `⟨A⟩⁻¹ *ᵥ 1` and `1 ᵥ* ⟨A⟩⁻¹`.
* `Papers.arxiv_2209_03757.weightedL1ColSum_entrywiseAbs`,
  `Papers.arxiv_2209_03757.weightedL1OpNorm_entrywiseAbs`,
  `Papers.arxiv_2209_03757.weightedL1OpNorm_rightJacobiIter_lt_one_of_hMatrix`,
  `Papers.arxiv_2209_03757.weightedL1OpNorm_rightJacobiIter_witness_lt_one_of_hMatrix`,
  `Papers.arxiv_2209_03757.weightedL1OpNorm_jacobiIter_lt_one_of_hMatrix_diagNorm`,
  `Papers.arxiv_2209_03757.weightedL1OpNorm_jacobiIter_witness_lt_one_of_hMatrix_diagNorm`,
  `Papers.arxiv_2209_03757.erratum_jacobi_absolute_conv_counterexample`: Jacobi `ℓ¹` contraction
  and left-Jacobi counterexample under `u ᵥ* ⟨A⟩ > 0`.
* `Papers.arxiv_2209_03757.precondResidual_jacobiIter_eq`,
  `Papers.arxiv_2209_03757.weightedL1VecNorm_precondResidual_jacobi_eq`,
  `Papers.arxiv_2209_03757.weightedL1VecNorm_precondResidual_jacobi_diagMul_eq`,
  `Papers.arxiv_2209_03757.isWeightedPrecondGreedy_jacobi_iff_isWeightedResidualGreedy`,
  `Papers.arxiv_2209_03757.gsHConv_colSum_lt_one`,
  `Papers.arxiv_2209_03757.condExp_randRelaxIter_jacobi_weightedL1_vecResidual_le`,
  `Papers.arxiv_2209_03757.integral_randRelaxIter_jacobi_weightedL1_vecResidual_le`,
  `integral_randRelaxIter_randChoiceMeasure_jacobi_weightedL1_vecResidual_le`,
  `Papers.arxiv_2209_03757.gsHConv_rand_rate_bounds`,
  `Papers.arxiv_2209_03757.weightedL1VecNorm_vecResidual_jacobi_le_of_isWeightedPrecondGreedy`,
  `Papers.arxiv_2209_03757.weightedL1VecNorm_vecResidual_jacobi_greedyPrecondSeq_le`,
  `Papers.arxiv_2209_03757.gsHConv_greedy_rate_bounds`,
  `Papers.arxiv_2209_03757.erratum_gs_h_conv_counterexample`: unrelaxed Gauss–Seidel and
  Gauss–Southwell in `‖·‖_{1,w}` and weight-scaling counterexample.

## Source correspondence

Section 4 (`lines 867–952`) of `randomized_greedy_rev.tex`
(`arXiv:2209.03757`):
* `\ref{H_M:def}` (`870`): `isNonsingularMMatrix_iff_isZMatrix_and_unit_inv_nonneg`,
  `Matrix.comparisonMatrix`, `Matrix.IsHMatrix`, `Matrix.IsNonsingularMMatrix.isHMatrix`.
* `\ref{vectors_for_H:lem}` (`889`): `vectors_for_H_row`, `vectors_for_H_col`,
  `Matrix.isHMatrix_iff_exists_pos_generalizedRowDiagDom`,
  `Matrix.isHMatrix_iff_exists_pos_generalizedColDiagDom`.
* `\ref{Jacobi_absolute_conv:cor}` (`907`): `weightedL1OpNorm_rightJacobiIter_lt_one_of_hMatrix`,
  `weightedL1OpNorm_jacobiIter_lt_one_of_hMatrix_diagNorm`.
* `\ref{GS_H_conv:thm}`, `\eqref{rhoj_def:eq}` (`916–952`): `gsHConv_colSum_lt_one`,
  `weightedL1VecNorm_precondResidual_jacobi_eq`,
  `isWeightedPrecondGreedy_jacobi_iff_isWeightedResidualGreedy`,
  `condExp_randRelaxIter_jacobi_weightedL1_vecResidual_le`,
  `integral_randRelaxIter_jacobi_weightedL1_vecResidual_le`, `gsHConv_rand_rate_bounds`,
  `weightedL1VecNorm_vecResidual_jacobi_le_of_isWeightedPrecondGreedy`,
  `gsHConv_greedy_rate_bounds`.

## Formalization notes

* **Discrepancy in `\ref{Jacobi_absolute_conv:cor}` (`randomized_greedy_rev.tex:907–911`,
  `arXiv:2209.03757`)**: `u > 0`, `u ᵥ* ⟨A⟩ > 0` does not ensure `‖|D⁻¹ B|‖_{1,u} < 1`
  (`![![1, 1], ![3, 10]]` gives `13 / 2 > 1` for `u = 1 ᵥ* ⟨A⟩⁻¹`, and `> 3` for all such `u'`);
  verified in `Papers.arxiv_2209_03757.erratum_jacobi_absolute_conv_counterexample` and repaired
  using `rightJacobiIter A` or `v_i = ‖a_{ii}‖ u_i`.
* **Discrepancy in `\ref{GS_H_conv:thm}` (`randomized_greedy_rev.tex:916–950`,
  `arXiv:2209.03757`)**: `u ᵥ* ⟨A⟩ > 0` with `w_j = u_j / |a_{jj}|` (rather than `w ᵥ* ⟨A⟩ > 0`
  with `u_j = |a_{jj}| w_j`) fails (i)–(iii) on `![![1, 1], ![3, 10]]` with `u = ![4, 1]`; verified
  in `Papers.arxiv_2209_03757.erratum_gs_h_conv_counterexample` and repaired in
  `Papers.arxiv_2209_03757.gsHConv_colSum_lt_one` and subsequent bounds.
-/

public section

namespace Papers.arxiv_2209_03757

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped Matrix NNReal ENNReal Topology

/-! ### 1. M-matrices, H-matrices, and constructive diagonal-dominance witnesses -/

section DefAndVectorsForH

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Equivalence between `Matrix.IsNonsingularMMatrix` and the inverse-nonnegativity M-matrix
definition: a real square matrix is a nonsingular M-matrix iff it is an invertible Z-matrix
with entrywise nonnegative inverse. -/
theorem isNonsingularMMatrix_iff_isZMatrix_and_unit_inv_nonneg (A : Matrix ι ι ℝ) :
    A.IsNonsingularMMatrix ↔ A.IsZMatrix ∧ IsUnit A ∧ A⁻¹.IsEntrywiseNonneg :=
  Matrix.isNonsingularMMatrix_iff_isZMatrix_and_isUnit_and_inv_nonneg

/-- Constructive generalized row diagonal dominance witness `v = ⟨A⟩⁻¹ *ᵥ 1` for an H-matrix. -/
theorem vectors_for_H_row {R : Type*} [SeminormedAddCommGroup R] {A : Matrix ι ι R}
    (hA : A.IsHMatrix) :
    let v : ι → ℝ := A.comparisonMatrix⁻¹ *ᵥ fun _ ↦ 1
    (∀ i, 0 < v i) ∧ A.comparisonMatrix *ᵥ v = (fun _ ↦ 1) ∧
      ∀ i, ∑ j ∈ Finset.univ.erase i, ‖A i j‖ * v j < ‖A i i‖ * v i := by
  intro v; obtain ⟨hv_pos, hMv⟩ := hA.comparisonMatrix_inv_mulVec_one_pos
  refine ⟨hv_pos, hMv, fun i ↦ ?_⟩
  have h1 : (A.comparisonMatrix *ᵥ v) i = 1 := by rw [hMv]
  rw [mulVec, dotProduct, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
    comparisonMatrix_apply_self, show ∑ j ∈ Finset.univ.erase i, A.comparisonMatrix i j * v j =
      -∑ j ∈ Finset.univ.erase i, ‖A i j‖ * v j from by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j hj ↦ by
          rw [comparisonMatrix_apply_ne A (Finset.ne_of_mem_erase hj).symm, neg_mul]] at h1
  linarith

/-- Constructive generalized column diagonal dominance witness `u = 1 ᵥ* ⟨A⟩⁻¹` for an H-matrix.
-/
theorem vectors_for_H_col {R : Type*} [SeminormedAddCommGroup R] {A : Matrix ι ι R}
    (hA : A.IsHMatrix) :
    let u : ι → ℝ := (fun _ ↦ 1) ᵥ* A.comparisonMatrix⁻¹
    (∀ j, 0 < u j) ∧ u ᵥ* A.comparisonMatrix = (fun _ ↦ 1) ∧
      ∀ j, ∑ i ∈ Finset.univ.erase j, u i * ‖A i j‖ < u j * ‖A j j‖ := by
  intro u; obtain ⟨hu_pos, huM⟩ := hA.vecMul_one_comparisonMatrix_inv_pos
  refine ⟨hu_pos, huM, fun j ↦ ?_⟩
  have h1 : (u ᵥ* A.comparisonMatrix) j = 1 := by rw [huM]
  rw [vecMul, dotProduct, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
    comparisonMatrix_apply_self, show ∑ i ∈ Finset.univ.erase j, u i * A.comparisonMatrix i j =
      -∑ i ∈ Finset.univ.erase j, u i * ‖A i j‖ from by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i hi ↦ by
          rw [comparisonMatrix_apply_ne A (Finset.ne_of_mem_erase hi), mul_neg]] at h1
  linarith

end DefAndVectorsForH

/-! ### 2. Jacobi weighted `ℓ¹` contraction and left-Jacobi counterexample -/

section JacobiAbsoluteConv

/-- Taking entrywise moduli leaves every `u`-weighted `ℓ¹` column sum unchanged. -/
theorem weightedL1ColSum_entrywiseAbs {ι E : Type*} [Fintype ι] [SeminormedAddCommGroup E]
    (u : ι → ℝ) (A : Matrix ι ι E) (j : ι) :
    weightedL1ColSum u A.entrywiseAbs j = weightedL1ColSum u A j := by
  simp [weightedL1ColSum_def, entrywiseAbs_apply]

/-- Taking entrywise moduli leaves the `u`-weighted `ℓ¹` operator norm unchanged. -/
theorem weightedL1OpNorm_entrywiseAbs {ι E : Type*} [Fintype ι] [SeminormedAddCommGroup E]
    (u : ι → ℝ) (A : Matrix ι ι E) :
    weightedL1OpNorm u A.entrywiseAbs = weightedL1OpNorm u A := by
  simp only [weightedL1OpNorm_def, weightedL1ColSum_entrywiseAbs]

section Contraction

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [NormedDivisionRing K] {A : Matrix ι ι K}

/-- Repaired Jacobi `ℓ¹`-contraction for H-matrices (right-scaled form): for any `u > 0` with
`∀ j, 0 < (u ᵥ* A.comparisonMatrix) j`, both `rightJacobiIter A` and
`(rightJacobiIter A).entrywiseAbs` have `u`-weighted `ℓ¹` operator norm strictly less than `1`. -/
theorem weightedL1OpNorm_rightJacobiIter_lt_one_of_hMatrix (hA : A.IsHMatrix)
    {u : ι → ℝ} (hu : ∀ i, 0 < u i) (hpos : ∀ j, 0 < (u ᵥ* A.comparisonMatrix) j) :
    weightedL1OpNorm u (rightJacobiIter A) < 1 ∧
      weightedL1OpNorm u (rightJacobiIter A).entrywiseAbs < 1 :=
  have hlt := hA.weightedL1OpNorm_rightJacobiIter_lt_one_of_vecMul_pos hu hpos
  ⟨hlt, (weightedL1OpNorm_entrywiseAbs u (rightJacobiIter A)).symm ▸ hlt⟩

/-- Constructive witness specialization of `weightedL1OpNorm_rightJacobiIter_lt_one_of_hMatrix`
with `u = 1 ᵥ* ⟨A⟩⁻¹`. -/
theorem weightedL1OpNorm_rightJacobiIter_witness_lt_one_of_hMatrix (hA : A.IsHMatrix) :
    let u : ι → ℝ := (fun _ ↦ 1) ᵥ* A.comparisonMatrix⁻¹
    (∀ i, 0 < u i) ∧ weightedL1OpNorm u (rightJacobiIter A) < 1 ∧
      weightedL1OpNorm u (rightJacobiIter A).entrywiseAbs < 1 :=
  let ⟨hu_pos, hu_eq, _⟩ := vectors_for_H_col hA
  ⟨hu_pos, weightedL1OpNorm_rightJacobiIter_lt_one_of_hMatrix hA hu_pos
    fun j ↦ by rw [hu_eq]; exact zero_lt_one⟩

/-- Repaired Jacobi `ℓ¹`-contraction for H-matrices (left Jacobi form): for `u > 0` with
`∀ j, 0 < (u ᵥ* A.comparisonMatrix) j` and `v i = ‖A i i‖ * u i`, both `A.jacobiIter` and
`A.jacobiIter.entrywiseAbs` have `v`-weighted `ℓ¹` operator norm strictly less than `1`. -/
theorem weightedL1OpNorm_jacobiIter_lt_one_of_hMatrix_diagNorm (hA : A.IsHMatrix)
    {u : ι → ℝ} (hu : ∀ i, 0 < u i) (hpos : ∀ j, 0 < (u ᵥ* A.comparisonMatrix) j) :
    let v : ι → ℝ := fun i ↦ ‖A i i‖ * u i
    weightedL1OpNorm v A.jacobiIter < 1 ∧ weightedL1OpNorm v A.jacobiIter.entrywiseAbs < 1 :=
  have hlt := hA.weightedL1OpNorm_jacobiIter_lt_one_of_vecMul_pos hu hpos
  ⟨hlt, (weightedL1OpNorm_entrywiseAbs _ A.jacobiIter).symm ▸ hlt⟩

/-- Constructive witness specialization of `weightedL1OpNorm_jacobiIter_lt_one_of_hMatrix_diagNorm`
with `u = 1 ᵥ* ⟨A⟩⁻¹`. -/
theorem weightedL1OpNorm_jacobiIter_witness_lt_one_of_hMatrix_diagNorm (hA : A.IsHMatrix) :
    let u : ι → ℝ := (fun _ ↦ 1) ᵥ* A.comparisonMatrix⁻¹
    let v : ι → ℝ := fun i ↦ ‖A i i‖ * u i
    (∀ i, 0 < v i) ∧ weightedL1OpNorm v A.jacobiIter < 1 ∧
      weightedL1OpNorm v A.jacobiIter.entrywiseAbs < 1 :=
  let ⟨hu_pos, hu_eq, _⟩ := vectors_for_H_col hA
  ⟨fun i ↦ mul_pos (hA.norm_diag_pos i) (hu_pos i),
    weightedL1OpNorm_jacobiIter_lt_one_of_hMatrix_diagNorm hA hu_pos
      fun j ↦ by rw [hu_eq]; exact zero_lt_one⟩

end Contraction

private lemma finTwo_eq_zero_or_one (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp

private lemma finTwo_example_isHMatrix :
    (Matrix.of ![![(1 : ℝ), 1], ![3, 10]]).IsHMatrix := by
  rw [isHMatrix_finTwo_iff]; norm_num

private lemma finTwo_example_witness_vecMul :
    (fun _ ↦ (1 : ℝ)) ᵥ* (Matrix.of ![![(1 : ℝ), 1], ![3, 10]]).comparisonMatrix⁻¹ =
      ![13 / 7, 2 / 7] := by
  rw [show (Matrix.of ![![(1 : ℝ), 1], ![3, 10]]).comparisonMatrix⁻¹ =
      Matrix.of ![![10 / 7, 1 / 7], ![3 / 7, 1 / 7]] from Matrix.inv_eq_right_inv <| by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two,
      comparisonMatrix_apply_self, comparisonMatrix_apply_ne] <;> norm_num]
  ext j; fin_cases j <;> simp [vecMul, dotProduct, Fin.sum_univ_two] <;> norm_num

private lemma finTwo_example_jacobiIter_colSum_ge_three {u' : Fin 2 → ℝ} (hu' : ∀ i, 0 < u' i)
    (hpos : ∀ j, 0 < (u' ᵥ* (Matrix.of ![![(1 : ℝ), 1], ![3, 10]]).comparisonMatrix) j) :
    3 < weightedL1ColSum u' (Matrix.of ![![(1 : ℝ), 1], ![3, 10]]).jacobiIter 1 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![3, 10]]
  have h0 := hpos 0
  rw [vecMul, dotProduct, Fin.sum_univ_two, comparisonMatrix_apply_self,
    comparisonMatrix_apply_ne A (by decide : (1 : Fin 2) ≠ 0),
    show ‖A 0 0‖ = 1 by simp [A], show ‖A 1 0‖ = 3 by simp [A]] at h0
  have hcol : weightedL1ColSum u' A.jacobiIter 1 = u' 0 / u' 1 := by
    rw [weightedL1ColSum_def, Fin.sum_univ_two, jacobiIter_apply_ne A (by decide),
      jacobiIter_apply_self]; simp [A, div_eq_inv_mul]
  rw [hcol, lt_div_iff₀ (hu' 1)]; linarith

/-- Counterexample showing that left-diagonal-dominance weights `u > 0`, `u ᵥ* ⟨A⟩ > 0` do not
control `weightedL1OpNorm u A.jacobiIter`: for `A = Matrix.of ![![1, 1], ![3, 10]]`, `A` is an
H-matrix and the constructive witness `u = 1 ᵥ* ⟨A⟩⁻¹` satisfies `u > 0` and `u ᵥ* ⟨A⟩ > 0`, yet
`weightedL1OpNorm u A.jacobiIter = 13 / 2 > 1`; moreover every `u' > 0` with `u' ᵥ* ⟨A⟩ > 0`
satisfies `3 < weightedL1OpNorm u' A.jacobiIter`. -/
theorem erratum_jacobi_absolute_conv_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![3, 10]]
    let u : Fin 2 → ℝ := (fun _ ↦ 1) ᵥ* A.comparisonMatrix⁻¹
    A.IsHMatrix ∧ (∀ i, 0 < u i) ∧ (∀ j, 0 < (u ᵥ* A.comparisonMatrix) j) ∧
      weightedL1OpNorm u A.jacobiIter = 13 / 2 ∧
      weightedL1OpNorm u A.jacobiIter.entrywiseAbs = 13 / 2 ∧
      1 < weightedL1OpNorm u A.jacobiIter ∧
      1 < weightedL1OpNorm u A.jacobiIter.entrywiseAbs ∧
      ∀ u' : Fin 2 → ℝ, (∀ i, 0 < u' i) → (∀ j, 0 < (u' ᵥ* A.comparisonMatrix) j) →
        3 < weightedL1OpNorm u' A.jacobiIter ∧
        3 < weightedL1OpNorm u' A.jacobiIter.entrywiseAbs := by
  intro A u
  have hA : A.IsHMatrix := finTwo_example_isHMatrix
  have hu_eq : u = ![13 / 7, 2 / 7] := finTwo_example_witness_vecMul
  have hcol0 : weightedL1ColSum u A.jacobiIter 0 = 3 / 65 := by
    rw [weightedL1ColSum_def, Fin.sum_univ_two, hu_eq, jacobiIter_apply_self,
      jacobiIter_apply_ne A (by decide : (1 : Fin 2) ≠ 0)]; simp [A]; norm_num
  have hcol1 : weightedL1ColSum u A.jacobiIter 1 = 13 / 2 := by
    rw [weightedL1ColSum_def, Fin.sum_univ_two, hu_eq, jacobiIter_apply_self,
      jacobiIter_apply_ne A (by decide : (0 : Fin 2) ≠ 1)]; simp [A]
  have hop : weightedL1OpNorm u A.jacobiIter = 13 / 2 := le_antisymm
    ((weightedL1OpNorm_le_iff _ _).mpr ⟨by norm_num, fun j ↦ by
      rcases finTwo_eq_zero_or_one j with rfl | rfl <;> [linarith [hcol0]; exact hcol1.le]⟩)
    (hcol1 ▸ weightedL1ColSum_le_weightedL1OpNorm u A.jacobiIter 1)
  have hop_abs : weightedL1OpNorm u A.jacobiIter.entrywiseAbs = 13 / 2 :=
    (weightedL1OpNorm_entrywiseAbs u A.jacobiIter).trans hop
  exact ⟨hA, fun i ↦ by rw [hu_eq]; fin_cases i <;> norm_num,
    fun j ↦ by rw [hA.vecMul_one_comparisonMatrix_inv_pos.2]; exact zero_lt_one,
    hop, hop_abs, by rw [hop]; norm_num, by rw [hop_abs]; norm_num, fun u' hu' hpos' ↦
      have hlt := (finTwo_example_jacobiIter_colSum_ge_three hu' hpos').trans_le
        (weightedL1ColSum_le_weightedL1OpNorm u' A.jacobiIter 1)
      ⟨hlt, (weightedL1OpNorm_entrywiseAbs u' A.jacobiIter).symm ▸ hlt⟩⟩

end JacobiAbsoluteConv

/-! ### 3. Unrelaxed Gauss–Seidel and Gauss–Southwell in `‖·‖_{1,w}` (`lines 916–952`) -/

section GSHConv

private lemma diagPart_inv_eq_diagonal {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
    {A : Matrix ι ι K} (hd : ∀ i, A i i ≠ 0) : A.diagPart⁻¹ = diagonal (fun i ↦ (A i i)⁻¹) :=
  Matrix.inv_eq_right_inv <| by
    rw [diagPart_def, diagonal_mul_diagonal]
    ext i j; rcases eq_or_ne i j with rfl | hij <;> [simp [hd]; simp [hij]]

private lemma splittingIterMatrix_jacobi {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
    {A : Matrix ι ι K} (hd : ∀ i, A i i ≠ 0) :
    splittingIterMatrix A.diagPart (A.diagPart - A) = A.jacobiIter := by
  rw [splittingIterMatrix_def, diagPart_def, ← jacobiDiag_def, ← jacobiOffDiag_def,
    jacobiIter_eq_inv_jacobiDiag_mul_jacobiOffDiag hd]

/-- Preconditioned residual identity for the Jacobi splitting:
`precondResidual A.jacobiIter (A.diagPart⁻¹ *ᵥ b) x = A.diagPart⁻¹ *ᵥ vecResidual A b x`. -/
theorem precondResidual_jacobiIter_eq {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
    {A : Matrix ι ι K} (hd : ∀ i, A i i ≠ 0) (b x : ι → K) :
    precondResidual A.jacobiIter (A.diagPart⁻¹ *ᵥ b) x = A.diagPart⁻¹ *ᵥ vecResidual A b x := by
  rw [← splittingIterMatrix_jacobi hd]
  exact precondResidual_eq_inv_mulVec_vecResidual (isMatrixSplitting_jacobi hd) b x

section JacobiNormBridges

variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [NormedField 𝕜] {A : Matrix ι ι 𝕜}

/-- Weight transformation between the `u`-weighted `ℓ¹` norm of the Jacobi preconditioned residual
`r̂ = D⁻¹ r` and the `w`-weighted `ℓ¹` norm of the original residual `r = b - A x` with
`w i = u i / ‖A i i‖`. -/
theorem weightedL1VecNorm_precondResidual_jacobi_eq (hd : ∀ i, A i i ≠ 0) (u : ι → ℝ)
    (b x : ι → 𝕜) :
    weightedL1VecNorm u (precondResidual A.jacobiIter (A.diagPart⁻¹ *ᵥ b) x) =
      weightedL1VecNorm (fun i ↦ u i / ‖A i i‖) (vecResidual A b x) := by
  rw [precondResidual_jacobiIter_eq hd, diagPart_inv_eq_diagonal hd,
    weightedL1VecNorm_inv_diagonal_mulVec]

/-- Dual diagonal-scaled form of `weightedL1VecNorm_precondResidual_jacobi_eq` with
`u i = ‖A i i‖ * w i`. -/
theorem weightedL1VecNorm_precondResidual_jacobi_diagMul_eq (hd : ∀ i, A i i ≠ 0) (w : ι → ℝ)
    (b x : ι → 𝕜) :
    weightedL1VecNorm (fun i ↦ ‖A i i‖ * w i)
        (precondResidual A.jacobiIter (A.diagPart⁻¹ *ᵥ b) x) =
      weightedL1VecNorm w (vecResidual A b x) := by
  rw [weightedL1VecNorm_precondResidual_jacobi_eq hd]
  exact congrArg (fun f ↦ weightedL1VecNorm f (vecResidual A b x))
    (funext fun i ↦ mul_div_cancel_left₀ _ (norm_ne_zero_iff.mpr (hd i)))

/-- Greedy pick rule equivalence for the Jacobi splitting: the preconditioned greedy pick with
weights `β` coincides with the original-residual greedy pick with weights `fun i ↦ β i / ‖A i i‖`.
-/
theorem isWeightedPrecondGreedy_jacobi_iff_isWeightedResidualGreedy (hd : ∀ i, A i i ≠ 0)
    (b : ι → 𝕜) (β : ι → ℝ) (idx : ℕ → ι) (x : ℕ → ι → 𝕜) :
    IsWeightedPrecondGreedy A.jacobiIter (A.diagPart⁻¹ *ᵥ b) β idx x ↔
      IsWeightedResidualGreedy A b (fun i ↦ β i / ‖A i i‖) idx x := by
  rw [isWeightedPrecondGreedy_def, isWeightedResidualGreedy_def]
  have hnorm : ∀ k l, β l * ‖precondResidual A.jacobiIter (A.diagPart⁻¹ *ᵥ b) (x k) l‖ =
      (β l / ‖A l l‖) * ‖vecResidual A b (x k) l‖ := fun k l ↦ by
    rw [precondResidual_jacobiIter_eq hd, diagPart_inv_eq_diagonal hd, mulVec_diagonal,
      norm_mul, norm_inv, div_eq_mul_inv, mul_assoc]
  exact forall_congr' fun k ↦ forall_congr' fun j ↦ by rw [hnorm k j, hnorm k (idx k)]

/-- Weighted column-sum contraction for `A.jacobiIter`: if `w > 0` satisfies `w ᵥ* ⟨A⟩ > 0`,
then for `u i = ‖A i i‖ * w i`, every weighted column sum `weightedL1ColSum u A.jacobiIter j` is
strictly less than `1`, and `weightedL1OpNorm u A.jacobiIter < 1`. -/
theorem gsHConv_colSum_lt_one (hA : A.IsHMatrix) {w : ι → ℝ} (hw : ∀ i, 0 < w i)
    (hw_pos : ∀ j, 0 < (w ᵥ* A.comparisonMatrix) j) :
    let u : ι → ℝ := fun i ↦ ‖A i i‖ * w i
    (∀ i, 0 < u i) ∧ (∀ j, weightedL1ColSum u A.jacobiIter j < 1) ∧
      weightedL1OpNorm u A.jacobiIter < 1 :=
  ⟨fun i ↦ mul_pos (hA.norm_diag_pos i) (hw i),
    (vecMul_comparisonMatrix_pos_iff_weightedL1ColSum_diag_norm_jacobiIter_lt_one
      hA.diag_ne_zero hw).mp hw_pos,
    hA.weightedL1OpNorm_jacobiIter_lt_one_of_vecMul_pos hw hw_pos⟩

end JacobiNormBridges

section TheoremsGSHConv

variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [NormedField 𝕜] {A : Matrix ι ι 𝕜}

/-- Conditional expectation contraction for unrelaxed randomized Gauss–Seidel in `‖r^k‖_{1,w}`
when `w > 0` and `w ᵥ* ⟨A⟩ > 0`. -/
theorem condExp_randRelaxIter_jacobi_weightedL1_vecResidual_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace ι] [MeasurableSingletonClass ι] {P : Measure Ω} (hA : A.IsHMatrix)
    {w : ι → ℝ} (hw : ∀ i, 0 < w i) (b x₀ : ι → 𝕜) {p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i)
    (hp1 : ∑ i, p i = 1) {ξ : ℕ → Ω → ι} (hξ : ∀ n, Measurable (ξ n)) (hIndep : iIndepFun ξ P)
    (hLaw : ∀ n, P.map (ξ n) = (probVecPMF p hp0 hp1).toMeasure) (k : ℕ) :
    let u : ι → ℝ := fun i ↦ ‖A i i‖ * w i
    let γ : ι → ℝ := fun j ↦ (1 - weightedL1ColSum u A.jacobiIter j)⁻¹
    let α : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun j ↦ p j / γ j)
    P[fun s ↦ weightedL1VecNorm w
        (vecResidual A b (randRelaxIter A.jacobiIter (A.diagPart⁻¹ *ᵥ b) ξ x₀ (k + 1) s)) |
        relaxPrefixFiltration ξ k] ≤ᵐ[P]
      fun s ↦ (1 - α) * weightedL1VecNorm w
        (vecResidual A b (randRelaxIter A.jacobiIter (A.diagPart⁻¹ *ᵥ b) ξ x₀ k s)) := by
  intro u γ α
  have hcond := condExp_randRelaxIter_weightedL1_le (fun i ↦ mul_pos (hA.norm_diag_pos i) (hw i))
    A.jacobiIter (A.diagPart⁻¹ *ᵥ b) x₀ hp0 hp1 hξ hIndep hLaw k
  simp_rw [weightedL1VecNorm_precondResidual_jacobi_diagMul_eq hA.diag_ne_zero w b] at hcond
  exact hcond

/-- Unconditional expectation convergence bound for unrelaxed randomized Gauss–Seidel in
`‖r^k‖_{1,w}` under `w > 0` and `w ᵥ* ⟨A⟩ > 0`. -/
theorem integral_randRelaxIter_jacobi_weightedL1_vecResidual_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace ι] [MeasurableSingletonClass ι] {P : Measure Ω} (hA : A.IsHMatrix)
    {w : ι → ℝ} (hw : ∀ i, 0 < w i) (hw_pos : ∀ j, 0 < (w ᵥ* A.comparisonMatrix) j)
    (b x₀ : ι → 𝕜) {p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) {ξ : ℕ → Ω → ι}
    (hξ : ∀ n, Measurable (ξ n)) (hIndep : iIndepFun ξ P)
    (hLaw : ∀ n, P.map (ξ n) = (probVecPMF p hp0 hp1).toMeasure) (k : ℕ) :
    let u : ι → ℝ := fun i ↦ ‖A i i‖ * w i
    let γ : ι → ℝ := fun j ↦ (1 - weightedL1ColSum u A.jacobiIter j)⁻¹
    let α : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun j ↦ p j / γ j)
    ∫ s, weightedL1VecNorm w
        (vecResidual A b (randRelaxIter A.jacobiIter (A.diagPart⁻¹ *ᵥ b) ξ x₀ k s)) ∂P ≤
      (1 - α) ^ k * weightedL1VecNorm w (vecResidual A b x₀) := by
  obtain ⟨hu, _, hop⟩ := gsHConv_colSum_lt_one hA hw hw_pos
  simpa only [weightedL1VecNorm_precondResidual_jacobi_diagMul_eq hA.diag_ne_zero w b] using
    integral_randRelaxIter_weightedL1_le hu hop (A.diagPart⁻¹ *ᵥ b) x₀ hp0 hp1 hξ hIndep hLaw k

/-- Canonical `randChoiceMeasure` specialization of
`integral_randRelaxIter_jacobi_weightedL1_vecResidual_le`. -/
theorem integral_randRelaxIter_randChoiceMeasure_jacobi_weightedL1_vecResidual_le
    [MeasurableSpace ι] [MeasurableSingletonClass ι] (hA : A.IsHMatrix) {w : ι → ℝ}
    (hw : ∀ i, 0 < w i) (hw_pos : ∀ j, 0 < (w ᵥ* A.comparisonMatrix) j) (b x₀ : ι → 𝕜)
    {p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) (k : ℕ) :
    let u : ι → ℝ := fun i ↦ ‖A i i‖ * w i
    let γ : ι → ℝ := fun j ↦ (1 - weightedL1ColSum u A.jacobiIter j)⁻¹
    let α : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun j ↦ p j / γ j)
    let ξ : ℕ → (ℕ → ι) → ι := fun n s ↦ s n
    ∫ s, weightedL1VecNorm w
        (vecResidual A b (randRelaxIter A.jacobiIter (A.diagPart⁻¹ *ᵥ b) ξ x₀ k s))
        ∂(randChoiceMeasure p hp0 hp1) ≤
      (1 - α) ^ k * weightedL1VecNorm w (vecResidual A b x₀) :=
  integral_randRelaxIter_jacobi_weightedL1_vecResidual_le hA hw hw_pos b x₀ hp0 hp1
    measurable_pi_apply (iIndepFun_randChoiceMeasure p hp0 hp1)
    (map_eval_randChoiceMeasure p hp0 hp1) k

/-- Rate-parameter positivity, upper bound, and optimal probability attainment for unrelaxed
randomized Gauss–Seidel when `w > 0` and `w ᵥ* ⟨A⟩ > 0`. -/
theorem gsHConv_rand_rate_bounds (hA : A.IsHMatrix) {w : ι → ℝ} (hw : ∀ i, 0 < w i)
    (hw_pos : ∀ j, 0 < (w ᵥ* A.comparisonMatrix) j) :
    let u : ι → ℝ := fun i ↦ ‖A i i‖ * w i
    let γ : ι → ℝ := fun j ↦ (1 - weightedL1ColSum u A.jacobiIter j)⁻¹
    let αOpt : ℝ := (∑ l, γ l)⁻¹
    let pOpt : ι → ℝ := fun i ↦ γ i / ∑ l, γ l
    (∀ {p : ι → ℝ}, (∀ i, 0 < p i) →
      0 < Finset.univ.inf' Finset.univ_nonempty (fun j ↦ p j / γ j)) ∧
    (∀ {p : ι → ℝ}, ∑ i, p i = 1 →
      Finset.univ.inf' Finset.univ_nonempty (fun j ↦ p j / γ j) ≤ αOpt) ∧
    (∀ i, 0 < pOpt i) ∧ ∑ i, pOpt i = 1 ∧
      Finset.univ.inf' Finset.univ_nonempty (fun j ↦ pOpt j / γ j) = αOpt :=
  let hop := (gsHConv_colSum_lt_one hA hw hw_pos).2.2
  let ⟨hopt_pos, hopt_sum, hopt_eq⟩ := weightedL1RandAlpha_opt_eq hop
  ⟨fun hp ↦ weightedL1RandAlpha_pos hop hp, fun hp1 ↦ weightedL1RandAlpha_le_opt hop hp1,
    hopt_pos, hopt_sum, hopt_eq⟩

/-- Deterministic convergence bound for unrelaxed Gauss–Southwell in `‖r^k‖_{1,w}` under
`w > 0` and `w ᵥ* ⟨A⟩ > 0` for any preconditioned-greedy Jacobi relaxation sequence. -/
theorem weightedL1VecNorm_vecResidual_jacobi_le_of_isWeightedPrecondGreedy (hA : A.IsHMatrix)
    {w : ι → ℝ} (hw : ∀ i, 0 < w i) (hw_pos : ∀ j, 0 < (w ᵥ* A.comparisonMatrix) j) (b : ι → 𝕜)
    {β : ι → ℝ} (hβ : ∀ i, 0 < β i) {idx : ℕ → ι} {x : ℕ → ι → 𝕜}
    (hseq : IsRelaxSeq A.jacobiIter (A.diagPart⁻¹ *ᵥ b) idx x)
    (hgr : IsWeightedPrecondGreedy A.jacobiIter (A.diagPart⁻¹ *ᵥ b) β idx x) (k : ℕ) :
    let u : ι → ℝ := fun i ↦ ‖A i i‖ * w i
    let γ : ι → ℝ := fun j ↦ (1 - weightedL1ColSum u A.jacobiIter j)⁻¹
    let π : ι → ℝ := fun j ↦ (u j / β j) / ∑ l, (u l / β l)
    let αGr : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun j ↦ π j / γ j)
    weightedL1VecNorm w (vecResidual A b (x k)) ≤
      (1 - αGr) ^ k * weightedL1VecNorm w (vecResidual A b (x 0)) := by
  obtain ⟨hu, _, hop⟩ := gsHConv_colSum_lt_one hA hw hw_pos
  simpa only [weightedL1VecNorm_precondResidual_jacobi_diagMul_eq hA.diag_ne_zero w b] using
    weightedL1VecNorm_precondResidual_le_of_isWeightedPrecondGreedy hu hop
      (A.diagPart⁻¹ *ᵥ b) hβ hseq hgr k

/-- Canonical `greedyPrecondSeq` instantiation of
`weightedL1VecNorm_vecResidual_jacobi_le_of_isWeightedPrecondGreedy`. -/
theorem weightedL1VecNorm_vecResidual_jacobi_greedyPrecondSeq_le (hA : A.IsHMatrix)
    {w : ι → ℝ} (hw : ∀ i, 0 < w i) (hw_pos : ∀ j, 0 < (w ᵥ* A.comparisonMatrix) j) (b : ι → 𝕜)
    {β : ι → ℝ} (hβ : ∀ i, 0 < β i) (x₀ : ι → 𝕜) (k : ℕ) :
    let u : ι → ℝ := fun i ↦ ‖A i i‖ * w i
    let γ : ι → ℝ := fun j ↦ (1 - weightedL1ColSum u A.jacobiIter j)⁻¹
    let π : ι → ℝ := fun j ↦ (u j / β j) / ∑ l, (u l / β l)
    let αGr : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun j ↦ π j / γ j)
    weightedL1VecNorm w
        (vecResidual A b (greedyPrecondSeq A.jacobiIter (A.diagPart⁻¹ *ᵥ b) β x₀ k)) ≤
      (1 - αGr) ^ k * weightedL1VecNorm w (vecResidual A b x₀) :=
  let hcan := isWeightedPrecondGreedy_greedyPrecondSeq A.jacobiIter (A.diagPart⁻¹ *ᵥ b) β x₀
  by simpa only [greedyPrecondSeq_zero] using
    weightedL1VecNorm_vecResidual_jacobi_le_of_isWeightedPrecondGreedy hA hw hw_pos b hβ
      hcan.1 hcan.2 k

/-- Rate-parameter positivity, upper bound, and optimal weight attainment `βOpt j = u j / γ j` for
unrelaxed preconditioned-greedy Gauss–Southwell when `w > 0` and `w ᵥ* ⟨A⟩ > 0`. -/
theorem gsHConv_greedy_rate_bounds (hA : A.IsHMatrix) {w : ι → ℝ} (hw : ∀ i, 0 < w i)
    (hw_pos : ∀ j, 0 < (w ᵥ* A.comparisonMatrix) j) :
    let u : ι → ℝ := fun i ↦ ‖A i i‖ * w i
    let γ : ι → ℝ := fun j ↦ (1 - weightedL1ColSum u A.jacobiIter j)⁻¹
    let αOpt : ℝ := (∑ l, γ l)⁻¹
    let βOpt : ι → ℝ := fun j ↦ u j / γ j
    let πOpt : ι → ℝ := fun j ↦ (u j / βOpt j) / ∑ l, (u l / βOpt l)
    (∀ {β : ι → ℝ}, (∀ i, 0 < β i) →
      let π : ι → ℝ := fun j ↦ (u j / β j) / ∑ l, (u l / β l)
      0 < Finset.univ.inf' Finset.univ_nonempty (fun j ↦ π j / γ j) ∧
        Finset.univ.inf' Finset.univ_nonempty (fun j ↦ π j / γ j) ≤ αOpt) ∧
    (∀ j, 0 < βOpt j) ∧
      Finset.univ.inf' Finset.univ_nonempty (fun j ↦ πOpt j / γ j) = αOpt :=
  let ⟨hu, _, hop⟩ := gsHConv_colSum_lt_one hA hw hw_pos
  let ⟨hopt_pos, hopt_eq⟩ := weightedL1GreedyAlpha_opt_eq hu hop
  ⟨fun hβ ↦ ⟨weightedL1GreedyAlpha_pos hu hop hβ, weightedL1GreedyAlpha_le_opt hu hop hβ⟩,
    hopt_pos, hopt_eq⟩

end TheoremsGSHConv

private lemma finTwo_example_jacobiIter_colSum_u41 :
    weightedL1ColSum ![4, 1] (Matrix.of ![![(1 : ℝ), 1], ![3, 10]]).jacobiIter 0 = 3 / 40 ∧
      weightedL1ColSum ![4, 1] (Matrix.of ![![(1 : ℝ), 1], ![3, 10]]).jacobiIter 1 = 4 :=
  ⟨by rw [weightedL1ColSum_def, Fin.sum_univ_two, jacobiIter_apply_self,
        jacobiIter_apply_ne _ (by decide : (1 : Fin 2) ≠ 0)]; simp; norm_num,
   by rw [weightedL1ColSum_def, Fin.sum_univ_two, jacobiIter_apply_self,
        jacobiIter_apply_ne _ (by decide : (0 : Fin 2) ≠ 1)]; simp⟩

/-- Counterexample showing that `u ᵥ* ⟨A⟩ > 0` with `w_j = u_j / ‖A j j‖` does not guarantee
convergence of unrelaxed Gauss–Seidel or Gauss–Southwell in `‖·‖_{1,w}`: on
`A = Matrix.of ![![1, 1], ![3, 10]]` with `u = ![4, 1]`, `b = ![0, 10]`, `x₀ = ![0, 0]`,
`p = ![1 / 2, 1 / 2]`, and `β = ![1, 1]`, we have `ρ_1 = 4 > 1`, `α = -3 / 2 < 0`,
`𝔼[‖r^1‖_{1,w}] = 5 / 2 > 1 = ‖r^0‖_{1,w}`, and for Gauss–Southwell `αGr = -3 / 5 < 0` with
`(1 - αGr) ^ 1 * ‖r^0‖_{1,w} = 8 / 5 < 4 = ‖r^1‖_{1,w}`. -/
theorem erratum_gs_h_conv_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![3, 10]]
    let u : Fin 2 → ℝ := ![4, 1]
    let u₀ : Fin 2 → ℝ := (fun _ ↦ 1) ᵥ* A.comparisonMatrix⁻¹
    let w : Fin 2 → ℝ := fun j ↦ u j / ‖A j j‖
    let b : Fin 2 → ℝ := ![0, 10]
    let x₀ : Fin 2 → ℝ := ![0, 0]
    let p : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let β : Fin 2 → ℝ := ![1, 1]
    let γ : Fin 2 → ℝ := fun j ↦ (1 - weightedL1ColSum u A.jacobiIter j)⁻¹
    let α : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun j ↦ p j / γ j)
    let π : Fin 2 → ℝ := fun j ↦ (u j / β j) / ∑ l, (u l / β l)
    let αGr : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun j ↦ π j / γ j)
    A.IsHMatrix ∧ (∀ i, 0 < u i) ∧ (∀ j, 0 < (u ᵥ* A.comparisonMatrix) j) ∧
      (∀ i, 0 < u₀ i) ∧ (∀ j, 0 < (u₀ ᵥ* A.comparisonMatrix) j) ∧
      weightedL1ColSum u A.jacobiIter 1 = 4 ∧ 1 < weightedL1ColSum u A.jacobiIter 1 ∧
      weightedL1ColSum u₀ A.jacobiIter 1 = 13 / 2 ∧ 1 < weightedL1ColSum u₀ A.jacobiIter 1 ∧
      (∀ i, 0 < p i) ∧ ∑ i, p i = 1 ∧ α = -3 / 2 ∧ α < 0 ∧
      weightedL1VecNorm w (vecResidual A b x₀) = 1 ∧
      (∀ (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1),
        ∫ s, weightedL1VecNorm w
            (vecResidual A b
              (randRelaxIter A.jacobiIter (A.diagPart⁻¹ *ᵥ b) (fun n t ↦ t n) x₀ 1 s))
            ∂(randChoiceMeasure p hp0 hp1) = 5 / 2 ∧
          weightedL1VecNorm w (vecResidual A b x₀) <
            ∫ s, weightedL1VecNorm w
              (vecResidual A b
                (randRelaxIter A.jacobiIter (A.diagPart⁻¹ *ᵥ b) (fun n t ↦ t n) x₀ 1 s))
              ∂(randChoiceMeasure p hp0 hp1)) ∧
      (∀ i, 0 < β i) ∧
      weightedL1VecNorm w
          (vecResidual A b (greedyPrecondSeq A.jacobiIter (A.diagPart⁻¹ *ᵥ b) β x₀ 1)) = 4 ∧
      weightedL1VecNorm w (vecResidual A b x₀) <
        weightedL1VecNorm w
          (vecResidual A b (greedyPrecondSeq A.jacobiIter (A.diagPart⁻¹ *ᵥ b) β x₀ 1)) ∧
      αGr = -3 / 5 ∧ αGr < 0 ∧
      (1 - αGr) ^ 1 * weightedL1VecNorm w (vecResidual A b x₀) = 8 / 5 ∧
      (1 - αGr) ^ 1 * weightedL1VecNorm w (vecResidual A b x₀) <
        weightedL1VecNorm w
          (vecResidual A b (greedyPrecondSeq A.jacobiIter (A.diagPart⁻¹ *ᵥ b) β x₀ 1)) := by
  intro A u u₀ w b x₀ p β γ α π αGr
  have hA : A.IsHMatrix := finTwo_example_isHMatrix
  have hu₀_eq : u₀ = ![13 / 7, 2 / 7] := finTwo_example_witness_vecMul
  obtain ⟨hρ0, hρ1⟩ := finTwo_example_jacobiIter_colSum_u41
  have hρ₀1 : weightedL1ColSum u₀ A.jacobiIter 1 = 13 / 2 := by
    rw [weightedL1ColSum_def, Fin.sum_univ_two, hu₀_eq, jacobiIter_apply_self,
      jacobiIter_apply_ne A (by decide : (0 : Fin 2) ≠ 1)]; simp [A]
  have h0 : p 0 / γ 0 = 37 / 80 := by dsimp [p, γ, A, u]; rw [hρ0]; norm_num
  have h1 : p 1 / γ 1 = -3 / 2 := by dsimp [p, γ, A, u]; rw [hρ1]; norm_num
  have hα_eq : α = -3 / 2 := le_antisymm
    ((Finset.inf'_le _ (Finset.mem_univ (1 : Fin 2))).trans_eq h1)
    (Finset.le_inf' Finset.univ_nonempty _ fun j _ ↦ by
      rcases finTwo_eq_zero_or_one j with rfl | rfl <;> [linarith [h0]; exact h1.symm.le])
  have hπ_sum : ∑ l : Fin 2, (u l / β l) = 5 := by
    rw [Fin.sum_univ_two]; simp [u, β]; norm_num
  have hπ0 : π 0 / γ 0 = 37 / 50 := by
    dsimp [π, γ]; rw [hπ_sum]; dsimp [A, u, β]; rw [hρ0]; norm_num
  have hπ1 : π 1 / γ 1 = -3 / 5 := by
    dsimp [π, γ]; rw [hπ_sum]; dsimp [A, u, β]; rw [hρ1]; norm_num
  have hαGr_eq : αGr = -3 / 5 := le_antisymm
    ((Finset.inf'_le _ (Finset.mem_univ (1 : Fin 2))).trans_eq hπ1)
    (Finset.le_inf' Finset.univ_nonempty _ fun j _ ↦ by
      rcases finTwo_eq_zero_or_one j with rfl | rfl <;> [linarith [hπ0]; exact hπ1.symm.le])
  have hw_eq : w = ![4, 1 / 10] := by ext j; fin_cases j <;> simp [w, u, A]
  have hx0 : x₀ = 0 := by ext i; fin_cases i <;> rfl
  have hr0_val : weightedL1VecNorm w (vecResidual A b x₀) = 1 := by
    rw [weightedL1VecNorm_def, Fin.sum_univ_two, hw_eq, hx0]; simp [b]
  have hc_eq : A.diagPart⁻¹ *ᵥ b = ![0, 1] := by
    rw [diagPart_inv_eq_diagonal hA.diag_ne_zero]
    ext i; fin_cases i <;> simp [mulVec_diagonal, A, b]
  have hstep0 : relaxStep A.jacobiIter (A.diagPart⁻¹ *ᵥ b) 0 x₀ = ![0, 0] := by
    rw [hc_eq, hx0]; ext i; fin_cases i <;> simp [relaxStep_apply_self, relaxStep_apply_ne]
  have hstep1 : relaxStep A.jacobiIter (A.diagPart⁻¹ *ᵥ b) 1 x₀ = ![0, 1] := by
    rw [hc_eq, hx0]; ext i; fin_cases i <;> simp [relaxStep_apply_self, relaxStep_apply_ne]
  have hnorm_s1 : weightedL1VecNorm w
      (vecResidual A b (relaxStep A.jacobiIter (A.diagPart⁻¹ *ᵥ b) 1 x₀)) = 4 := by
    rw [hstep1, weightedL1VecNorm_def, Fin.sum_univ_two, hw_eq]
    simp [A, b, mulVec, dotProduct, Fin.sum_univ_two]
  have hgr_norm : weightedL1VecNorm w
      (vecResidual A b (greedyPrecondSeq A.jacobiIter (A.diagPart⁻¹ *ᵥ b) β x₀ 1)) = 4 := by
    have hcan := isWeightedPrecondGreedy_greedyPrecondSeq A.jacobiIter (A.diagPart⁻¹ *ᵥ b) β x₀
    have hseq := (isRelaxSeq_def _ _ _ _).mp hcan.1 0
    have hpick := (isWeightedPrecondGreedy_def _ _ _ _ _).mp hcan.2 0 1
    rw [greedyPrecondSeq_zero] at hseq hpick
    rw [show precondResidual A.jacobiIter (A.diagPart⁻¹ *ᵥ b) x₀ = ![0, 1] from by
      rw [precondResidual_def, hx0, mulVec_zero, sub_zero, hc_eq]] at hpick
    rcases finTwo_eq_zero_or_one (greedyPrecondStep A.jacobiIter (A.diagPart⁻¹ *ᵥ b) β x₀) with
      h0' | h1'
    · rw [h0'] at hpick; exact absurd hpick (by simp [β])
    · rw [hseq, h1']; exact hnorm_s1
  have hgr_bound : (1 - αGr) ^ 1 * weightedL1VecNorm w (vecResidual A b x₀) = 8 / 5 := by
    rw [hαGr_eq, hr0_val]; norm_num
  refine ⟨hA, fun i ↦ by fin_cases i <;> norm_num [u],
    fun j ↦ by fin_cases j <;> simp [vecMul, dotProduct, Fin.sum_univ_two, A, u] <;> norm_num,
    fun i ↦ by rw [hu₀_eq]; fin_cases i <;> norm_num,
    fun j ↦ by rw [hA.vecMul_one_comparisonMatrix_inv_pos.2]; exact zero_lt_one,
    hρ1, by rw [hρ1]; norm_num, hρ₀1, by rw [hρ₀1]; norm_num,
    fun i ↦ by fin_cases i <;> norm_num [p], by simp [Fin.sum_univ_two, p]; norm_num,
    hα_eq, by rw [hα_eq]; norm_num, hr0_val, fun hp0 hp1 ↦ ?_,
    fun i ↦ by fin_cases i <;> norm_num [β], hgr_norm, by rw [hr0_val, hgr_norm]; norm_num,
    hαGr_eq, by rw [hαGr_eq]; norm_num, hgr_bound, by rw [hgr_bound, hgr_norm]; norm_num⟩
  rw [integral_randRelaxIter_one_randChoiceMeasure _ _ _ hp0 hp1
    (fun y ↦ weightedL1VecNorm w (vecResidual A b y)), Fin.sum_univ_two,
    show weightedL1VecNorm w (vecResidual A b (relaxStep A.jacobiIter (A.diagPart⁻¹ *ᵥ b) 0 x₀)) =
      1 from hstep0 ▸ hr0_val, hnorm_s1]
  have hval : p 0 * 1 + p 1 * 4 = 5 / 2 := by simp [p]; norm_num
  exact ⟨hval, by rw [hval, hr0_val]; norm_num⟩

end GSHConv

end Papers.arxiv_2209_03757
