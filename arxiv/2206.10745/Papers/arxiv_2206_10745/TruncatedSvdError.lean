module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Thomas O'Leary-Roseberry, Peng Chen,
Umberto Villa, and Omar Ghattas, "Derivative-Informed Neural Operator: An Efficient Framework
for High-Dimensional Parametric Derivative Learning", arXiv:2206.10745 (v2),
https://arxiv.org/abs/2206.10745. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.NumericalAnalysis.LinearAlgebra.Splitting
public import PaperLib.Probability.Concentration.HansonWright.Basic
public import PaperLib.Statistics.HighDimensional.MatrixRegression

import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius
import TauCeti.Analysis.Matrix.SingularValues

/-!
# Truncated SVD Jacobian Error Decomposition and Matrix Subsampling Expectations

Matrix-level linear-algebraic and probabilistic foundations for truncated singular value
decomposition (SVD) derivative learning in `arXiv:2206.10745v2` (*Derivative-Informed Neural
Operator: An Efficient Framework for High-Dimensional Parametric Derivative Learning*):

1. **Frobenius orthogonal decomposition and isometric reduction identities**:
   trace formulas `frobenius_norm_sq_eq_trace_transpose_mul` and
   `frobenius_norm_sq_eq_trace_mul_transpose`, one-sided Pythagorean decompositions
   `frobenius_norm_sq_orth_decomp_right` and `frobenius_norm_sq_orth_decomp_left`,
   isometric projector reductions `frobenius_norm_sq_mul_proj_right`,
   `frobenius_norm_sq_proj_mul_left`, and `frobenius_norm_sq_proj_mul_proj`,
   the four-way two-sided decomposition `frobenius_norm_sq_four_way_decomp` with independent
   left and right column dimensions, and Euclidean vector orthogonal decompositions
   `euclid_norm_sq_orth_decomp` and `euclid_norm_sq_sub_orth_decomp`.
2. **Truncated and reduced SVD**:
   singular-value tail vanishing `singularValue_eq_zero_of_le_min` and Frobenius energy
   identity `sum_singularValue_sq_eq_frobenius_norm_sq` (building on `Matrix.singularValue`
   and `Matrix.frobenius_norm_sq_eq_sum_sq`), the rank-`r` truncated SVD predicate
   `IsTruncatedSVD` and unconditional existence `exists_isTruncatedSVD`, structural
   projector identities, the exact Frobenius tail error
   `IsTruncatedSVD.frobenius_norm_sq_tail`, and the exact reduced-SVD reconstruction and
   left/right nullspace characterizations
   `IsTruncatedSVD.eq_mul_sigma_mul_transpose_of_tail_zero`,
   `IsTruncatedSVD.ker_mulVecLin_eq_range_compl_right`, and
   `IsTruncatedSVD.ker_mulVecLin_transpose_eq_range_compl_left`.
3. **Jacobian error decomposition via truncated SVD**:
   the exact four-term identity `IsTruncatedSVD.frobenius_norm_sq_sub_eq`, the sharp
   factor-of-`2` squared Frobenius bound `IsTruncatedSVD.frobenius_norm_sq_sub_le`, the
   unsquared root-sum Frobenius bound `IsTruncatedSVD.frobenius_norm_sub_le`, exact
   reduced-SVD equality `IsTruncatedSVD.frobenius_norm_sq_sub_eq_of_tail_zero` when the
   truncated singular values vanish, and the explicit `Fin 2` counterexample
   `exists_isTruncatedSVD_unscaled_bound_false_fin2` (`J = diag(2, 1)`, `J_f = diag(2, -1)`,
   `r = 1`).
4. **Submatrix truncated SVD error expectations**:
   column subsampling `subsampleCols`, compressed core `subsampledSigma`,
   diagonal/off-diagonal Frobenius splitting `frobenius_norm_sq_eq_diagPart_add_offDiagPart`
   (building on `Matrix.diagPart` and `Matrix.offDiagPart`), the uniform `k`-subset probability
   measure `uniformSubsetMeasure` (`isProbabilityMeasure_uniformSubsetMeasure`), and
   the exact expectations under independent (`integral_subsampledSigma_sub_sq_indep`,
   `sum_subsampledSigma_sub_sq_indep`) and shared
   (`integral_subsampledSigma_sub_sq_shared`, `sum_subsampledSigma_sub_sq_shared`)
   uniform `k`-subset sampling.

## Main declarations

* `frobenius_norm_sq_orth_decomp_right`, `frobenius_norm_sq_orth_decomp_left`,
  `frobenius_norm_sq_mul_proj_right`, `frobenius_norm_sq_proj_mul_left`,
  `frobenius_norm_sq_proj_mul_proj`, `frobenius_norm_sq_four_way_decomp`,
  `euclid_norm_sq_orth_decomp`, `euclid_norm_sq_sub_orth_decomp`.
* `singularValue_eq_zero_of_le_min`, `sum_singularValue_sq_eq_frobenius_norm_sq`,
  `IsTruncatedSVD`, `exists_isTruncatedSVD`,
  `IsTruncatedSVD.frobenius_norm_sq_tail`,
  `IsTruncatedSVD.eq_mul_sigma_mul_transpose_of_tail_zero`,
  `IsTruncatedSVD.ker_mulVecLin_eq_range_compl_right`,
  `IsTruncatedSVD.ker_mulVecLin_transpose_eq_range_compl_left`.
* `IsTruncatedSVD.frobenius_norm_sq_sub_eq`,
  `IsTruncatedSVD.frobenius_norm_sq_sub_le`,
  `IsTruncatedSVD.frobenius_norm_sub_le`,
  `IsTruncatedSVD.frobenius_norm_sq_sub_eq_of_tail_zero`,
  `truncatedSvdCounterexampleJ`, `truncatedSvdCounterexampleJf`,
  `truncatedSvdCounterexampleVec`, `truncatedSvdCounterexampleSigma`,
  `exists_isTruncatedSVD_unscaled_bound_false_fin2`.
* `subsampleCols`, `subsampledSigma`, `subsampledSigma_sub_eq_submatrix`,
  `frobenius_norm_sq_eq_diagPart_add_offDiagPart`, `uniformSubsetMeasure`,
  `isProbabilityMeasure_uniformSubsetMeasure`, `sum_subsampledSigma_sub_sq_indep`,
  `integral_subsampledSigma_sub_sq_indep`, `sum_subsampledSigma_sub_sq_shared`,
  `integral_subsampledSigma_sub_sq_shared`.

## Source correspondence

Source: `jcp_dino_rev2.tex` (`arXiv:2206.10745v2`).

* Section 2.2 Eqs. (6a)–(6c) (`\label{eq:qSVD}`): `IsTruncatedSVD`,
  `exists_isTruncatedSVD`, `IsTruncatedSVD.frobenius_norm_sq_tail`,
  `IsTruncatedSVD.eq_mul_sigma_mul_transpose_of_tail_zero`,
  `IsTruncatedSVD.ker_mulVecLin_transpose_eq_range_compl_left`,
  `IsTruncatedSVD.ker_mulVecLin_eq_range_compl_right`.
* Section 2.2 Proposition 1 (`\label{prop:decompose_h1_seminorm}`) and Appendix C
  (`\label{section:proof_of_h1_seminorm}`, `\label{orth_decomp_identity}`,
  `\label{orth_reduction_identity}`, `\label{eq:jac_error_decomposition}`,
  `\label{eq:j_decomp_identities}`):
  `frobenius_norm_sq_orth_decomp_right`, `frobenius_norm_sq_mul_proj_right`,
  `frobenius_norm_sq_four_way_decomp`, `IsTruncatedSVD.orth_mul_orth`,
  `IsTruncatedSVD.orth_mul_proj_zero`, `IsTruncatedSVD.proj_mul_orth_zero`,
  `IsTruncatedSVD.frobenius_norm_sq_sub_eq`,
  `IsTruncatedSVD.frobenius_norm_sq_sub_le`,
  `IsTruncatedSVD.frobenius_norm_sub_le`,
  `IsTruncatedSVD.frobenius_norm_sq_sub_eq_of_tail_zero`,
  `exists_isTruncatedSVD_unscaled_bound_false_fin2`.
* Section 2.2 Proposition 2 (`\label{prop:submatrix_svd_convergence}`, Eq. 8 and Eq. 9
  `\label{eq:dependent_samples}`) and Appendix D (`\label{section:proof_of_subsampled_svd}`):
  `subsampleCols`, `subsampledSigma`, `uniformSubsetMeasure`,
  `integral_subsampledSigma_sub_sq_indep`, `sum_subsampledSigma_sub_sq_indep`,
  `integral_subsampledSigma_sub_sq_shared`, `sum_subsampledSigma_sub_sq_shared`.
-/

public section

noncomputable section

namespace Papers.arxiv_2206_10745

open Matrix MeasureTheory
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.Frobenius

/-! ### 1. Frobenius Orthogonal Decomposition and Isometric Reduction Identities -/

section FrobeniusIdentities

variable {m n r r_Q r_M : Type*}

/-- The squared Frobenius norm of a real matrix `A` equals `tr(Aᵀ * A)`. -/
theorem frobenius_norm_sq_eq_trace_transpose_mul [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    ‖A‖ ^ 2 = (Aᵀ * A).trace := by
  rw [frobenius_norm_sq_eq_sum_sq, Finset.sum_comm]; simp [Matrix.trace, Matrix.mul_apply, sq]

/-- The squared Frobenius norm of a real matrix `A` equals `tr(A * Aᵀ)`. -/
theorem frobenius_norm_sq_eq_trace_mul_transpose [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    ‖A‖ ^ 2 = (A * Aᵀ).trace := by
  rw [frobenius_norm_sq_eq_sum_sq]; simp [Matrix.trace, Matrix.mul_apply, sq]

private lemma frobenius_norm_transpose_sq_aux [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    ‖Aᵀ‖ ^ 2 = ‖A‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_trace_transpose_mul, transpose_transpose,
    frobenius_norm_sq_eq_trace_mul_transpose]

private lemma frobenius_real_inner_eq_trace_aux [Fintype m] [Fintype n] (X Y : Matrix m n ℝ) :
    ⟪X, Y⟫_ℝ = (Xᵀ * Y).trace := by
  rw [frobenius_real_inner_eq_sum_mul, Finset.sum_comm]; simp [Matrix.trace, Matrix.mul_apply]

/-- Right isometric Frobenius squared-norm reduction: if `Qᵀ * Q = 1`, then
`‖A * (Q * Qᵀ)‖_F^2 = ‖A * Q‖_F^2`. -/
theorem frobenius_norm_sq_mul_proj_right [Fintype m] [Fintype n] [Fintype r] [DecidableEq r]
    (A : Matrix m n ℝ) {Q : Matrix n r ℝ} (hQ : Qᵀ * Q = 1) :
    ‖A * (Q * Qᵀ)‖ ^ 2 = ‖A * Q‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_trace_mul_transpose, frobenius_norm_sq_eq_trace_mul_transpose]
  have h : A * (Q * Qᵀ) * (A * (Q * Qᵀ))ᵀ = A * Q * (A * Q)ᵀ := by
    simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Qᵀ Q, hQ, Matrix.one_mul]
  rw [h]

/-- Right isometric Frobenius norm reduction: if `Qᵀ * Q = 1`, then
`‖A * (Q * Qᵀ)‖_F = ‖A * Q‖_F`. -/
theorem frobenius_norm_mul_proj_right [Fintype m] [Fintype n] [Fintype r] [DecidableEq r]
    (A : Matrix m n ℝ) {Q : Matrix n r ℝ} (hQ : Qᵀ * Q = 1) :
    ‖A * (Q * Qᵀ)‖ = ‖A * Q‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (frobenius_norm_sq_mul_proj_right A hQ)

/-- Left isometric Frobenius squared-norm reduction: if `Pᵀ * P = 1`, then
`‖(P * Pᵀ) * A‖_F^2 = ‖Pᵀ * A‖_F^2`. -/
theorem frobenius_norm_sq_proj_mul_left [Fintype m] [Fintype n] [Fintype r] [DecidableEq r]
    {P : Matrix m r ℝ} (hP : Pᵀ * P = 1) (A : Matrix m n ℝ) :
    ‖(P * Pᵀ) * A‖ ^ 2 = ‖Pᵀ * A‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_trace_transpose_mul, frobenius_norm_sq_eq_trace_transpose_mul]
  have h : ((P * Pᵀ) * A)ᵀ * ((P * Pᵀ) * A) = (Pᵀ * A)ᵀ * (Pᵀ * A) := by
    simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Pᵀ P, hP, Matrix.one_mul]
  rw [h]

/-- Left isometric Frobenius norm reduction: if `Pᵀ * P = 1`, then
`‖(P * Pᵀ) * A‖_F = ‖Pᵀ * A‖_F`. -/
theorem frobenius_norm_proj_mul_left [Fintype m] [Fintype n] [Fintype r] [DecidableEq r]
    {P : Matrix m r ℝ} (hP : Pᵀ * P = 1) (A : Matrix m n ℝ) :
    ‖(P * Pᵀ) * A‖ = ‖Pᵀ * A‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (frobenius_norm_sq_proj_mul_left hP A)

/-- Two-sided isometric Frobenius squared-norm reduction: if `Pᵀ * P = 1` and `Qᵀ * Q = 1`, then
`‖(P * Pᵀ) * A * (Q * Qᵀ)‖_F^2 = ‖Pᵀ * A * Q‖_F^2`. -/
theorem frobenius_norm_sq_proj_mul_proj [Fintype m] [Fintype n] [Fintype r_Q] [Fintype r_M]
    [DecidableEq r_Q] [DecidableEq r_M] {P : Matrix m r_Q ℝ} (hP : Pᵀ * P = 1)
    (A : Matrix m n ℝ) {Q : Matrix n r_M ℝ} (hQ : Qᵀ * Q = 1) :
    ‖(P * Pᵀ) * A * (Q * Qᵀ)‖ ^ 2 = ‖Pᵀ * A * Q‖ ^ 2 := by
  rw [frobenius_norm_sq_mul_proj_right _ hQ, Matrix.mul_assoc (P * Pᵀ) A Q,
    frobenius_norm_sq_proj_mul_left hP (A * Q), ← Matrix.mul_assoc Pᵀ A Q]

/-- Two-sided isometric Frobenius norm reduction: if `Pᵀ * P = 1` and `Qᵀ * Q = 1`, then
`‖(P * Pᵀ) * A * (Q * Qᵀ)‖_F = ‖Pᵀ * A * Q‖_F`. -/
theorem frobenius_norm_proj_mul_proj [Fintype m] [Fintype n] [Fintype r_Q] [Fintype r_M]
    [DecidableEq r_Q] [DecidableEq r_M] {P : Matrix m r_Q ℝ} (hP : Pᵀ * P = 1)
    (A : Matrix m n ℝ) {Q : Matrix n r_M ℝ} (hQ : Qᵀ * Q = 1) :
    ‖(P * Pᵀ) * A * (Q * Qᵀ)‖ = ‖Pᵀ * A * Q‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (frobenius_norm_sq_proj_mul_proj hP A hQ)

/-- Right Pythagorean decomposition for the Frobenius norm: if `Qᵀ * Q = 1`, then
`‖A‖_F^2 = ‖A * (1 - Q * Qᵀ)‖_F^2 + ‖A * (Q * Qᵀ)‖_F^2`. -/
theorem frobenius_norm_sq_orth_decomp_right [Fintype m] [Fintype n] [DecidableEq n]
    [Fintype r] [DecidableEq r] (A : Matrix m n ℝ) {Q : Matrix n r ℝ} (hQ : Qᵀ * Q = 1) :
    ‖A‖ ^ 2 = ‖A * (1 - Q * Qᵀ)‖ ^ 2 + ‖A * (Q * Qᵀ)‖ ^ 2 := by
  have hsplit : A = A * (1 - Q * Qᵀ) + A * (Q * Qᵀ) := by
    rw [← Matrix.mul_add, sub_add_cancel, Matrix.mul_one]
  have dinner : ⟪A * (1 - Q * Qᵀ), A * (Q * Qᵀ)⟫_ℝ = 0 := by
    rw [frobenius_real_inner_eq_trace_aux, trace_mul_comm]
    have hsymm : (1 - Q * Qᵀ)ᵀ = 1 - Q * Qᵀ := by
      rw [transpose_sub, transpose_one, transpose_mul, transpose_transpose]
    have hprod : (Q * Qᵀ) * (1 - Q * Qᵀ) = 0 := by
      rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, Matrix.mul_assoc Q Qᵀ Q, hQ,
        Matrix.mul_one, sub_self]
    have hzero : A * (Q * Qᵀ) * (A * (1 - Q * Qᵀ))ᵀ = 0 := by
      rw [transpose_mul, hsymm, ← Matrix.mul_assoc (A * (Q * Qᵀ)) (1 - Q * Qᵀ) Aᵀ,
        Matrix.mul_assoc A (Q * Qᵀ) (1 - Q * Qᵀ), hprod, Matrix.mul_zero, Matrix.zero_mul]
    rw [hzero, trace_zero]
  conv_lhs => rw [hsplit]
  rw [norm_add_sq_real, dinner]; ring

/-- Left Pythagorean decomposition for the Frobenius norm: if `Pᵀ * P = 1`, then
`‖A‖_F^2 = ‖(1 - P * Pᵀ) * A‖_F^2 + ‖(P * Pᵀ) * A‖_F^2`. -/
theorem frobenius_norm_sq_orth_decomp_left [Fintype m] [DecidableEq m] [Fintype n]
    [Fintype r] [DecidableEq r] {P : Matrix m r ℝ} (hP : Pᵀ * P = 1) (A : Matrix m n ℝ) :
    ‖A‖ ^ 2 = ‖(1 - P * Pᵀ) * A‖ ^ 2 + ‖(P * Pᵀ) * A‖ ^ 2 := by
  rw [← frobenius_norm_transpose_sq_aux A, frobenius_norm_sq_orth_decomp_right Aᵀ hP,
    ← frobenius_norm_transpose_sq_aux ((1 - P * Pᵀ) * A),
    ← frobenius_norm_transpose_sq_aux ((P * Pᵀ) * A)]
  have h1 : ((1 - P * Pᵀ) * A)ᵀ = Aᵀ * (1 - P * Pᵀ) := by
    rw [transpose_mul, transpose_sub, transpose_one, transpose_mul, transpose_transpose]
  have h2 : ((P * Pᵀ) * A)ᵀ = Aᵀ * (P * Pᵀ) := by
    rw [transpose_mul, transpose_mul, transpose_transpose]
  rw [h1, h2]

/-- Four-way two-sided Frobenius Pythagorean decomposition with independent column index types
`r_Q` and `r_M`: if `Pᵀ * P = 1` and `Qᵀ * Q = 1`, then `‖E‖_F^2` splits into the compressed core
`‖Pᵀ * E * Q‖_F^2` plus the three orthogonal-complement terms. -/
theorem frobenius_norm_sq_four_way_decomp [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    [Fintype r_Q] [DecidableEq r_Q] [Fintype r_M] [DecidableEq r_M]
    {P : Matrix m r_Q ℝ} (hP : Pᵀ * P = 1) (E : Matrix m n ℝ)
    {Q : Matrix n r_M ℝ} (hQ : Qᵀ * Q = 1) :
    ‖E‖ ^ 2 = ‖Pᵀ * E * Q‖ ^ 2 + ‖(1 - P * Pᵀ) * E * (1 - Q * Qᵀ)‖ ^ 2 +
        ‖(1 - P * Pᵀ) * E * Q‖ ^ 2 + ‖Pᵀ * E * (1 - Q * Qᵀ)‖ ^ 2 := by
  rw [frobenius_norm_sq_orth_decomp_left hP E,
    frobenius_norm_sq_orth_decomp_right ((1 - P * Pᵀ) * E) hQ,
    frobenius_norm_sq_mul_proj_right ((1 - P * Pᵀ) * E) hQ,
    frobenius_norm_sq_proj_mul_left hP E, frobenius_norm_sq_orth_decomp_right (Pᵀ * E) hQ,
    frobenius_norm_sq_mul_proj_right (Pᵀ * E) hQ]
  ring

/-- Euclidean vector Pythagorean identity along an orthonormal-column matrix `Φ` (`Φᵀ * Φ = 1`):
`‖v‖_2^2 = ∑ᵢ (Φᵀ v)ᵢ^2 + ∑ⱼ ((I - Φ Φᵀ) v)ⱼ^2`. -/
theorem euclid_norm_sq_orth_decomp {d_Q r_Q : ℕ} {Φ : Matrix (Fin d_Q) (Fin r_Q) ℝ}
    (hΦ : Φᵀ * Φ = 1) (v : EuclideanSpace ℝ (Fin d_Q)) :
    ‖v‖ ^ 2 = (∑ i : Fin r_Q, (Φᵀ.mulVec v.ofLp i) ^ 2) +
        ∑ j : Fin d_Q, ((1 - Φ * Φᵀ).mulVec v.ofLp j) ^ 2 := by
  let V : Matrix (Fin d_Q) Unit ℝ := Matrix.of fun j _ ↦ v.ofLp j
  have hcol_norm : ∀ {d : ℕ} (u : Fin d → ℝ),
      ‖(Matrix.of fun i (_ : Unit) ↦ u i)‖ ^ 2 = ∑ i : Fin d, (u i) ^ 2 := fun u ↦ by
    rw [frobenius_norm_sq_eq_sum_sq]; simp
  have hmul_col : ∀ {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) (u : Fin b → ℝ),
      M * Matrix.of (fun j (_ : Unit) ↦ u j) = Matrix.of fun i (_ : Unit) ↦ M.mulVec u i := by
    intro a b M u; ext i ⟨⟩; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  have hv_sq : ‖v‖ ^ 2 = ‖V‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, hcol_norm]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Real.norm_eq_abs, sq_abs]
  rw [hv_sq, frobenius_norm_sq_orth_decomp_left hΦ V, frobenius_norm_sq_proj_mul_left hΦ V,
    hmul_col, hmul_col, hcol_norm, hcol_norm, add_comm]

/-- Shifted Euclidean vector Pythagorean identity along `Φ` (`Φᵀ * Φ = 1`): for any
`v : EuclideanSpace ℝ (Fin d_Q)` and reduced vector `c : EuclideanSpace ℝ (Fin r_Q)`,
`‖v - Φ c‖_2^2 = ‖Φᵀ v - c‖_2^2 + ‖(I - Φ Φᵀ) v‖_2^2`. -/
theorem euclid_norm_sq_sub_orth_decomp {d_Q r_Q : ℕ} {Φ : Matrix (Fin d_Q) (Fin r_Q) ℝ}
    (hΦ : Φᵀ * Φ = 1) (v : EuclideanSpace ℝ (Fin d_Q)) (c : EuclideanSpace ℝ (Fin r_Q)) :
    ‖v - (WithLp.equiv 2 (Fin d_Q → ℝ)).symm (Φ.mulVec c.ofLp)‖ ^ 2 =
      ‖(WithLp.equiv 2 (Fin r_Q → ℝ)).symm (Φᵀ.mulVec v.ofLp) - c‖ ^ 2 +
        ‖(WithLp.equiv 2 (Fin d_Q → ℝ)).symm ((1 - Φ * Φᵀ).mulVec v.ofLp)‖ ^ 2 := by
  let w := v - (WithLp.equiv 2 (Fin d_Q → ℝ)).symm (Φ.mulVec c.ofLp)
  have hw_ofLp : w.ofLp = v.ofLp - Φ.mulVec c.ofLp := rfl
  rw [show v - (WithLp.equiv 2 (Fin d_Q → ℝ)).symm (Φ.mulVec c.ofLp) = w from rfl,
    euclid_norm_sq_orth_decomp hΦ w, hw_ofLp]
  have hproj : Φᵀ.mulVec (v.ofLp - Φ.mulVec c.ofLp) = Φᵀ.mulVec v.ofLp - c.ofLp := by
    rw [mulVec_sub, mulVec_mulVec, hΦ, one_mulVec]
  have hcompl : (1 - Φ * Φᵀ).mulVec (v.ofLp - Φ.mulVec c.ofLp) =
      (1 - Φ * Φᵀ).mulVec v.ofLp := by
    have h0 : (1 - Φ * Φᵀ) * Φ = 0 := by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hΦ, Matrix.mul_one, sub_self]
    rw [mulVec_sub, mulVec_mulVec, h0, zero_mulVec, sub_zero]
  rw [hproj, hcompl, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    change (Φᵀ.mulVec v.ofLp i - c.ofLp i) ^ 2 = ‖Φᵀ.mulVec v.ofLp i - c.ofLp i‖ ^ 2
    rw [Real.norm_eq_abs, sq_abs]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    change ((1 - Φ * Φᵀ).mulVec v.ofLp j) ^ 2 = ‖(1 - Φ * Φᵀ).mulVec v.ofLp j‖ ^ 2
    rw [Real.norm_eq_abs, sq_abs]

end FrobeniusIdentities

/-! ### 2. Truncated and Reduced Singular Value Decomposition -/

section TruncatedSVD

/-- The singular values of `J : Matrix (Fin d_Q) (Fin d_M) ℝ` vanish from `min d_Q d_M` onward. -/
theorem singularValue_eq_zero_of_le_min {d_Q d_M : ℕ} (J : Matrix (Fin d_Q) (Fin d_M) ℝ)
    {i : ℕ} (hi : min d_Q d_M ≤ i) : J.singularValue i = 0 := by
  rw [singularValue_def]
  rcases min_cases d_Q d_M with ⟨hmin, _⟩ | ⟨hmin, _⟩
  · rw [hmin] at hi
    exact J.toEuclideanLin.singularValues_of_finrank_le_right
      (by simpa [finrank_euclideanSpace_fin] using hi)
  · rw [hmin] at hi
    exact J.toEuclideanLin.singularValues_of_finrank_le
      (by simpa [finrank_euclideanSpace_fin] using hi)

/-- The sum of the squares of the first `min d_Q d_M` singular values of `J` equals `‖J‖_F^2`. -/
theorem sum_singularValue_sq_eq_frobenius_norm_sq {d_Q d_M : ℕ}
    (J : Matrix (Fin d_Q) (Fin d_M) ℝ) :
    (∑ i ∈ Finset.range (min d_Q d_M), J.singularValue i ^ 2) = ‖J‖ ^ 2 := by
  let bM := EuclideanSpace.basisFun (Fin d_M) ℝ
  let bQ := EuclideanSpace.basisFun (Fin d_Q) ℝ
  have htoMat : J.toEuclideanLin.toMatrix bM.toBasis bQ.toBasis = J := by
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.toMatrix_toLin]
  have hnorm : ‖J‖ = TauCeti.UnitarilyInvariantSeminorm.frobenius ℝ
      (EuclideanSpace ℝ (Fin d_M)) (EuclideanSpace ℝ (Fin d_Q)) J.toEuclideanLin := by
    rw [← LinearMap.frobenius_norm_toMatrix J.toEuclideanLin bM bQ, htoMat]
  rw [hnorm, LinearMap.sq_frobenius_apply_eq_sum_sq_singularValues]
  have hsum_dM : (∑ i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d_M))),
      J.toEuclideanLin.singularValues i ^ 2) = ∑ i ∈ Finset.range d_M, J.singularValue i ^ 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ J.toEuclideanLin.singularValues i ^ 2),
      finrank_euclideanSpace_fin]; rfl
  rw [hsum_dM]
  refine Finset.sum_subset (Finset.range_mono (min_le_right d_Q d_M)) fun i _ hi ↦ ?_
  rw [Finset.mem_range, not_lt] at hi
  rw [singularValue_eq_zero_of_le_min J hi, sq, mul_zero]

/-- `IsTruncatedSVD J U_r S_r V_r` states that `(U_r, S_r, V_r)` is a rank-`r` truncated singular
value decomposition of `J : Matrix (Fin d_Q) (Fin d_M) ℝ` (`r ≤ min d_Q d_M`), with orthonormal
left and right singular columns (`U_rᵀ * U_r = 1`, `V_rᵀ * V_r = 1`), diagonal singular-value
core `S_r = diag(σ_0, …, σ_{r-1})`, and intertwining relations `J * V_r = U_r * S_r` and
`Jᵀ * U_r = V_r * S_r`. -/
def IsTruncatedSVD {d_Q d_M r : ℕ} (J : Matrix (Fin d_Q) (Fin d_M) ℝ)
    (U_r : Matrix (Fin d_Q) (Fin r) ℝ) (S_r : Matrix (Fin r) (Fin r) ℝ)
    (V_r : Matrix (Fin d_M) (Fin r) ℝ) : Prop :=
  r ≤ min d_Q d_M ∧ U_rᵀ * U_r = 1 ∧ V_rᵀ * V_r = 1 ∧
    S_r = Matrix.diagonal (fun i : Fin r ↦ J.singularValue i) ∧
    J * V_r = U_r * S_r ∧ Jᵀ * U_r = V_r * S_r

/-- Definitional unfolding of `IsTruncatedSVD`. -/
theorem isTruncatedSVD_def {d_Q d_M r : ℕ} (J : Matrix (Fin d_Q) (Fin d_M) ℝ)
    (U_r : Matrix (Fin d_Q) (Fin r) ℝ) (S_r : Matrix (Fin r) (Fin r) ℝ)
    (V_r : Matrix (Fin d_M) (Fin r) ℝ) :
    IsTruncatedSVD J U_r S_r V_r ↔
      r ≤ min d_Q d_M ∧ U_rᵀ * U_r = 1 ∧ V_rᵀ * V_r = 1 ∧
        S_r = Matrix.diagonal (fun i : Fin r ↦ J.singularValue i) ∧
        J * V_r = U_r * S_r ∧ Jᵀ * U_r = V_r * S_r := by rfl

@[simp, grind =]
theorem isTruncatedSVD_iff {d_Q d_M r : ℕ} {J : Matrix (Fin d_Q) (Fin d_M) ℝ}
    {U_r : Matrix (Fin d_Q) (Fin r) ℝ} {S_r : Matrix (Fin r) (Fin r) ℝ}
    {V_r : Matrix (Fin d_M) (Fin r) ℝ} :
    IsTruncatedSVD J U_r S_r V_r ↔
      r ≤ min d_Q d_M ∧ U_rᵀ * U_r = 1 ∧ V_rᵀ * V_r = 1 ∧
        S_r = Matrix.diagonal (fun i : Fin r ↦ J.singularValue i) ∧
        J * V_r = U_r * S_r ∧ Jᵀ * U_r = V_r * S_r := by rfl

section Projections

variable {d_Q d_M r : ℕ} {J : Matrix (Fin d_Q) (Fin d_M) ℝ} {U_r : Matrix (Fin d_Q) (Fin r) ℝ}
  {S_r : Matrix (Fin r) (Fin r) ℝ} {V_r : Matrix (Fin d_M) (Fin r) ℝ}

/-- Rank bound `r ≤ min d_Q d_M` of a truncated SVD. -/
theorem IsTruncatedSVD.rank_le (h : IsTruncatedSVD J U_r S_r V_r) : r ≤ min d_Q d_M := h.1

/-- Left column orthonormality `U_rᵀ * U_r = 1` of a truncated SVD. -/
theorem IsTruncatedSVD.left_orth (h : IsTruncatedSVD J U_r S_r V_r) : U_rᵀ * U_r = 1 := h.2.1

/-- Right column orthonormality `V_rᵀ * V_r = 1` of a truncated SVD. -/
theorem IsTruncatedSVD.right_orth (h : IsTruncatedSVD J U_r S_r V_r) : V_rᵀ * V_r = 1 := h.2.2.1

/-- Diagonal singular-value formula `S_r = diag(σ_0(J), …, σ_{r-1}(J))` of a truncated SVD. -/
theorem IsTruncatedSVD.sigma_eq (h : IsTruncatedSVD J U_r S_r V_r) :
    S_r = Matrix.diagonal (fun i : Fin r ↦ J.singularValue i) := h.2.2.2.1

/-- Right intertwining relation `J * V_r = U_r * S_r` of a truncated SVD. -/
theorem IsTruncatedSVD.mul_right (h : IsTruncatedSVD J U_r S_r V_r) : J * V_r = U_r * S_r :=
  h.2.2.2.2.1

/-- Left adjoint intertwining relation `Jᵀ * U_r = V_r * S_r` of a truncated SVD. -/
theorem IsTruncatedSVD.transpose_mul_left (h : IsTruncatedSVD J U_r S_r V_r) :
    Jᵀ * U_r = V_r * S_r := h.2.2.2.2.2

/-- Symmetry of the diagonal core `S_r` in a truncated SVD. -/
theorem IsTruncatedSVD.sigma_transpose (h : IsTruncatedSVD J U_r S_r V_r) : S_rᵀ = S_r := by
  rw [h.sigma_eq, diagonal_transpose]

/-- Left action `U_rᵀ * J = S_r * V_rᵀ` in a truncated SVD. -/
theorem IsTruncatedSVD.left_transpose_mul (h : IsTruncatedSVD J U_r S_r V_r) :
    U_rᵀ * J = S_r * V_rᵀ := by
  have ht := congrArg transpose h.transpose_mul_left
  rwa [transpose_mul, transpose_transpose, transpose_mul, h.sigma_transpose] at ht

/-- Transposing a rank-`r` truncated SVD of `J` yields a rank-`r` truncated SVD of `Jᵀ` with left
and right singular factors swapped. -/
theorem IsTruncatedSVD.transpose (h : IsTruncatedSVD J U_r S_r V_r) :
    IsTruncatedSVD Jᵀ V_r S_r U_r := by
  refine ⟨Nat.min_comm d_Q d_M ▸ h.rank_le, h.right_orth, h.left_orth, ?_, h.transpose_mul_left,
    by simpa only [transpose_transpose] using h.mul_right⟩
  rw [h.sigma_eq]; congr 1; ext i; exact (singularValue_transpose J i).symm

end Projections

/-- Existence of a rank-`r` truncated SVD for every `J : Matrix (Fin d_Q) (Fin d_M) ℝ` and
`r ≤ min d_Q d_M`. -/
theorem exists_isTruncatedSVD {d_Q d_M r : ℕ} (J : Matrix (Fin d_Q) (Fin d_M) ℝ)
    (hr : r ≤ min d_Q d_M) :
    ∃ (U_r : Matrix (Fin d_Q) (Fin r) ℝ) (S_r : Matrix (Fin r) (Fin r) ℝ)
      (V_r : Matrix (Fin d_M) (Fin r) ℝ), IsTruncatedSVD J U_r S_r V_r := by
  let A := J.toEuclideanLin
  obtain ⟨v, w, hv, hw, hA⟩ := A.exists_orthonormal_eq_sum_singularValues_smul_rankOne
  have hp : r ≤ min (Module.finrank ℝ (EuclideanSpace ℝ (Fin d_M)))
      (Module.finrank ℝ (EuclideanSpace ℝ (Fin d_Q))) := by
    simpa only [finrank_euclideanSpace_fin, Nat.min_comm d_M d_Q] using hr
  let emb : Fin r → Fin (min (Module.finrank ℝ (EuclideanSpace ℝ (Fin d_M)))
      (Module.finrank ℝ (EuclideanSpace ℝ (Fin d_Q)))) := Fin.castLE hp
  let U_r : Matrix (Fin d_Q) (Fin r) ℝ := Matrix.of fun i j ↦ (w (emb j)).ofLp i
  let S_r : Matrix (Fin r) (Fin r) ℝ := Matrix.diagonal fun j : Fin r ↦ J.singularValue j
  let V_r : Matrix (Fin d_M) (Fin r) ℝ := Matrix.of fun i j ↦ (v (emb j)).ofLp i
  have horth_sub : ∀ {d : ℕ} {u : Fin (min (Module.finrank ℝ (EuclideanSpace ℝ (Fin d_M)))
        (Module.finrank ℝ (EuclideanSpace ℝ (Fin d_Q)))) → EuclideanSpace ℝ (Fin d)},
      Orthonormal ℝ u → (Matrix.of fun i j ↦ (u (emb j)).ofLp i)ᵀ *
        (Matrix.of fun i j ↦ (u (emb j)).ofLp i) = 1 := by
    intro d u hu; ext j₁ j₂
    have hinner : ((Matrix.of fun i j ↦ (u (emb j)).ofLp i)ᵀ *
        (Matrix.of fun i j ↦ (u (emb j)).ofLp i)) j₁ j₂ = ⟪u (emb j₁), u (emb j₂)⟫_ℝ := by
      simp only [Matrix.mul_apply, transpose_apply, of_apply, PiLp.inner_apply,
        RCLike.inner_apply, conj_trivial]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [hinner, orthonormal_iff_ite.mp hu, Matrix.one_apply]
    by_cases h : j₁ = j₂
    · subst h; simp
    · have hemb : emb j₁ ≠ emb j₂ := (Fin.castLE_injective hp).ne h; simp [h, hemb]
  refine ⟨U_r, S_r, V_r, hr, horth_sub hw, horth_sub hv, rfl, ?_, ?_⟩
  · ext i j
    have hcol : (J * V_r) i j = (A (v (emb j))).ofLp i := by
      simp [A, V_r, Matrix.mul_apply, Matrix.mulVec, dotProduct]
    have hAv : A (v (emb j)) = J.singularValue j • w (emb j) := by
      conv_lhs => rw [hA]
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
        InnerProductSpace.rankOne_apply, orthonormal_iff_ite.mp hv, ite_smul, one_smul, zero_smul,
        smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; rfl
    rw [hcol, hAv]; simp [U_r, S_r, Matrix.mul_diagonal, mul_comm]
  · ext l j
    have hsingle : ∀ i : Fin d_Q, (A (EuclideanSpace.single l 1)).ofLp i = J i l := fun i ↦ by
      change (J *ᵥ Pi.single l 1) i = J i l
      simp only [Matrix.mulVec, dotProduct]
      rw [Finset.sum_eq_single l (fun x _ hxl ↦ by simp [Pi.single_eq_of_ne hxl]) (by simp)]; simp
    have hcol : (Jᵀ * U_r) l j = ⟪A (EuclideanSpace.single l 1), w (emb j)⟫_ℝ := by
      simp only [U_r, Matrix.mul_apply, transpose_apply, of_apply, PiLp.inner_apply,
        RCLike.inner_apply, conj_trivial, hsingle]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    have hAw : ⟪A (EuclideanSpace.single l 1), w (emb j)⟫_ℝ =
        J.singularValue j * (v (emb j)).ofLp l := by
      conv_lhs => rw [hA]
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
        InnerProductSpace.rankOne_apply, sum_inner, real_inner_smul_left,
        orthonormal_iff_ite.mp hw, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte, EuclideanSpace.inner_single_right, one_mul]; rfl
    rw [hcol, hAw]; simp [V_r, S_r, Matrix.mul_diagonal, mul_comm]

section TailAndNullspaces

variable {d_Q d_M r : ℕ} {J : Matrix (Fin d_Q) (Fin d_M) ℝ} {U_r : Matrix (Fin d_Q) (Fin r) ℝ}
  {S_r : Matrix (Fin r) (Fin r) ℝ} {V_r : Matrix (Fin d_M) (Fin r) ℝ}

/-- Compressed two-sided projection of `J` equals `S_r`: `U_rᵀ * J * V_r = S_r`. -/
theorem IsTruncatedSVD.left_transpose_mul_right_eq_sigma (h : IsTruncatedSVD J U_r S_r V_r) :
    U_rᵀ * J * V_r = S_r := by
  rw [Matrix.mul_assoc, h.mul_right, ← Matrix.mul_assoc, h.left_orth, Matrix.one_mul]

/-- `(I - U_r U_rᵀ) J V_r = 0` for a truncated SVD `(U_r, S_r, V_r)` of `J`. -/
theorem IsTruncatedSVD.orth_mul_right_zero (h : IsTruncatedSVD J U_r S_r V_r) :
    (1 - U_r * U_rᵀ) * J * V_r = 0 := by
  rw [Matrix.mul_assoc, h.mul_right, Matrix.sub_mul, Matrix.one_mul,
    Matrix.mul_assoc U_r U_rᵀ (U_r * S_r), ← Matrix.mul_assoc U_rᵀ U_r S_r, h.left_orth,
    Matrix.one_mul, sub_self]

/-- `(I - U_r U_rᵀ) J (V_r V_rᵀ) = 0` for a truncated SVD `(U_r, S_r, V_r)` of `J`. -/
theorem IsTruncatedSVD.orth_mul_proj_zero (h : IsTruncatedSVD J U_r S_r V_r) :
    (1 - U_r * U_rᵀ) * J * (V_r * V_rᵀ) = 0 := by
  rw [← Matrix.mul_assoc ((1 - U_r * U_rᵀ) * J) V_r V_rᵀ, h.orth_mul_right_zero, Matrix.zero_mul]

/-- `U_rᵀ J (I - V_r V_rᵀ) = 0` for a truncated SVD `(U_r, S_r, V_r)` of `J`. -/
theorem IsTruncatedSVD.left_transpose_mul_orth_zero (h : IsTruncatedSVD J U_r S_r V_r) :
    U_rᵀ * J * (1 - V_r * V_rᵀ) = 0 := by
  rw [h.left_transpose_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc S_r V_rᵀ (V_r * V_rᵀ),
    ← Matrix.mul_assoc V_rᵀ V_r V_rᵀ, h.right_orth, Matrix.one_mul, sub_self]

/-- `(U_r U_rᵀ) J (I - V_r V_rᵀ) = 0` for a truncated SVD `(U_r, S_r, V_r)` of `J`. -/
theorem IsTruncatedSVD.proj_mul_orth_zero (h : IsTruncatedSVD J U_r S_r V_r) :
    (U_r * U_rᵀ) * J * (1 - V_r * V_rᵀ) = 0 := by
  rw [Matrix.mul_assoc U_r U_rᵀ J, Matrix.mul_assoc U_r (U_rᵀ * J) (1 - V_r * V_rᵀ),
    h.left_transpose_mul_orth_zero, Matrix.mul_zero]

/-- `(I - U_r U_rᵀ) J (I - V_r V_rᵀ) = J - U_r S_r V_rᵀ` for a truncated SVD `(U_r, S_r, V_r)`
of `J`. -/
theorem IsTruncatedSVD.orth_mul_orth (h : IsTruncatedSVD J U_r S_r V_r) :
    (1 - U_r * U_rᵀ) * J * (1 - V_r * V_rᵀ) = J - U_r * S_r * V_rᵀ := by
  rw [Matrix.mul_sub, Matrix.mul_one, h.orth_mul_proj_zero, sub_zero,
    Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc U_r U_rᵀ J, h.left_transpose_mul,
    ← Matrix.mul_assoc U_r S_r V_rᵀ]

/-- Exact squared Frobenius tail error for a rank-`r` truncated SVD:
`‖J - U_r * S_r * V_rᵀ‖_F^2 = ∑_{i = r}^{min(d_Q, d_M) - 1} σ_i(J)^2`. -/
theorem IsTruncatedSVD.frobenius_norm_sq_tail (h : IsTruncatedSVD J U_r S_r V_r) :
    ‖J - U_r * S_r * V_rᵀ‖ ^ 2 = ∑ i ∈ Finset.Ico r (min d_Q d_M), J.singularValue i ^ 2 := by
  have hdecomp := frobenius_norm_sq_four_way_decomp h.left_orth J h.right_orth
  rw [h.left_transpose_mul_right_eq_sigma, h.orth_mul_orth, h.orth_mul_right_zero,
    h.left_transpose_mul_orth_zero, norm_zero, norm_zero] at hdecomp
  have hsigma : ‖S_r‖ ^ 2 = ∑ i ∈ Finset.range r, J.singularValue i ^ 2 := by
    rw [h.sigma_eq, frobenius_norm_sq_eq_sum_sq, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [Matrix.diagonal, hj.symm]) (by simp)]; simp
  have htotal := sum_singularValue_sq_eq_frobenius_norm_sq J
  have hsplit := Finset.sum_range_add_sum_Ico (fun i ↦ J.singularValue i ^ 2) h.rank_le
  linarith [show (0 : ℝ) ^ 2 = 0 by ring]

/-- When all trailing singular values `σ_i(J)` for `r ≤ i < min d_Q d_M` vanish, the truncated SVD
is an exact reduced SVD: `J = U_r * S_r * V_rᵀ`. -/
theorem IsTruncatedSVD.eq_mul_sigma_mul_transpose_of_tail_zero (h : IsTruncatedSVD J U_r S_r V_r)
    (htail : ∀ i ∈ Finset.Ico r (min d_Q d_M), J.singularValue i = 0) :
    J = U_r * S_r * V_rᵀ := by
  have hsq : ‖J - U_r * S_r * V_rᵀ‖ ^ 2 = 0 := by
    rw [h.frobenius_norm_sq_tail]
    exact Finset.sum_eq_zero fun i hi ↦ by rw [htail i hi, sq, mul_zero]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))

/-- Right-nullspace vector characterization for an exact reduced SVD (`σ_i = 0` for `i ≥ r` and
`σ_i > 0` for `i < r`): `J *ᵥ x = 0 ↔ V_rᵀ *ᵥ x = 0`. -/
theorem IsTruncatedSVD.mulVec_eq_zero_iff (h : IsTruncatedSVD J U_r S_r V_r)
    (htail : ∀ i ∈ Finset.Ico r (min d_Q d_M), J.singularValue i = 0)
    (hpos : ∀ i : Fin r, 0 < J.singularValue i) (x : Fin d_M → ℝ) :
    J.mulVec x = 0 ↔ V_rᵀ.mulVec x = 0 := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ by
    rw [h.eq_mul_sigma_mul_transpose_of_tail_zero htail, ← mulVec_mulVec, hx, mulVec_zero]⟩
  have hUx : (S_r * V_rᵀ).mulVec x = 0 := by
    rw [← h.left_transpose_mul, ← mulVec_mulVec, hx, mulVec_zero]
  rw [← mulVec_mulVec, h.sigma_eq] at hUx
  ext i
  have hi := congrFun hUx i
  simp only [mulVec_diagonal, Pi.zero_apply, mul_eq_zero] at hi
  exact hi.resolve_left (hpos i).ne'

/-- Right-nullspace subspace identity for an exact reduced SVD:
`ker(J) = range(I_{d_M} - V_r V_rᵀ)`. -/
theorem IsTruncatedSVD.ker_mulVecLin_eq_range_compl_right (h : IsTruncatedSVD J U_r S_r V_r)
    (htail : ∀ i ∈ Finset.Ico r (min d_Q d_M), J.singularValue i = 0)
    (hpos : ∀ i : Fin r, 0 < J.singularValue i) :
    LinearMap.ker (Matrix.mulVecLin J) = LinearMap.range (Matrix.mulVecLin (1 - V_r * V_rᵀ)) := by
  ext x
  simp only [LinearMap.mem_ker, LinearMap.mem_range, Matrix.mulVecLin_apply,
    h.mulVec_eq_zero_iff htail hpos]
  refine ⟨fun hx ↦ ⟨x, by rw [sub_mulVec, one_mulVec, ← mulVec_mulVec, hx, mulVec_zero, sub_zero]⟩,
    ?_⟩
  rintro ⟨z, rfl⟩
  have h0 : V_rᵀ * (1 - V_r * V_rᵀ) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, h.right_orth, Matrix.one_mul, sub_self]
  rw [mulVec_mulVec, h0, zero_mulVec]

/-- Left-nullspace vector characterization for an exact reduced SVD (`σ_i = 0` for `i ≥ r` and
`σ_i > 0` for `i < r`): `Jᵀ *ᵥ y = 0 ↔ U_rᵀ *ᵥ y = 0`. -/
theorem IsTruncatedSVD.transpose_mulVec_eq_zero_iff (h : IsTruncatedSVD J U_r S_r V_r)
    (htail : ∀ i ∈ Finset.Ico r (min d_Q d_M), J.singularValue i = 0)
    (hpos : ∀ i : Fin r, 0 < J.singularValue i) (y : Fin d_Q → ℝ) :
    Jᵀ.mulVec y = 0 ↔ U_rᵀ.mulVec y = 0 := by
  refine h.transpose.mulVec_eq_zero_iff (fun i hi ↦ ?_)
    (fun i ↦ by simpa only [singularValue_transpose] using hpos i) y
  rw [singularValue_transpose]; exact htail i (by simpa only [Nat.min_comm d_M d_Q] using hi)

/-- Left-nullspace subspace identity for an exact reduced SVD:
`ker(Jᵀ) = range(I_{d_Q} - U_r U_rᵀ)`. -/
theorem IsTruncatedSVD.ker_mulVecLin_transpose_eq_range_compl_left
    (h : IsTruncatedSVD J U_r S_r V_r)
    (htail : ∀ i ∈ Finset.Ico r (min d_Q d_M), J.singularValue i = 0)
    (hpos : ∀ i : Fin r, 0 < J.singularValue i) :
    LinearMap.ker (Matrix.mulVecLin Jᵀ) = LinearMap.range (Matrix.mulVecLin (1 - U_r * U_rᵀ)) := by
  refine h.transpose.ker_mulVecLin_eq_range_compl_right (fun i hi ↦ ?_)
    (fun i ↦ by simpa only [singularValue_transpose] using hpos i)
  rw [singularValue_transpose]; exact htail i (by simpa only [Nat.min_comm d_M d_Q] using hi)

end TailAndNullspaces

end TruncatedSVD

/-! ### 3. Matrix-Level Truncated SVD Error Decomposition and `Fin 2` Counterexample -/

section ErrorDecomposition

section GeneralBounds

variable {d_Q d_M r : ℕ} {J : Matrix (Fin d_Q) (Fin d_M) ℝ} {U_r : Matrix (Fin d_Q) (Fin r) ℝ}
  {S_r : Matrix (Fin r) (Fin r) ℝ} {V_r : Matrix (Fin d_M) (Fin r) ℝ}

/-- Exact four-term Frobenius error identity for `J - J_f` along a rank-`r` truncated SVD
`(U_r, S_r, V_r)` of `J`. -/
theorem IsTruncatedSVD.frobenius_norm_sq_sub_eq (hSVD : IsTruncatedSVD J U_r S_r V_r)
    (J_f : Matrix (Fin d_Q) (Fin d_M) ℝ) :
    ‖J - J_f‖ ^ 2 = ‖S_r - U_rᵀ * J_f * V_r‖ ^ 2 +
        ‖(J - U_r * S_r * V_rᵀ) - (1 - U_r * U_rᵀ) * J_f * (1 - V_r * V_rᵀ)‖ ^ 2 +
        ‖(1 - U_r * U_rᵀ) * J_f * V_r‖ ^ 2 + ‖U_rᵀ * J_f * (1 - V_r * V_rᵀ)‖ ^ 2 := by
  rw [frobenius_norm_sq_four_way_decomp hSVD.left_orth (J - J_f) hSVD.right_orth]
  have h1 : U_rᵀ * (J - J_f) * V_r = S_r - U_rᵀ * J_f * V_r := by
    rw [Matrix.mul_sub U_rᵀ J J_f, Matrix.sub_mul _ _ V_r, hSVD.left_transpose_mul_right_eq_sigma]
  have h2 : (1 - U_r * U_rᵀ) * (J - J_f) * (1 - V_r * V_rᵀ) =
      (J - U_r * S_r * V_rᵀ) - (1 - U_r * U_rᵀ) * J_f * (1 - V_r * V_rᵀ) := by
    rw [Matrix.mul_sub (1 - U_r * U_rᵀ) J J_f, Matrix.sub_mul _ _ (1 - V_r * V_rᵀ),
      hSVD.orth_mul_orth]
  have h3 : (1 - U_r * U_rᵀ) * (J - J_f) * V_r = -((1 - U_r * U_rᵀ) * J_f * V_r) := by
    rw [Matrix.mul_sub (1 - U_r * U_rᵀ) J J_f, Matrix.sub_mul _ _ V_r,
      hSVD.orth_mul_right_zero, zero_sub]
  have h4 : U_rᵀ * (J - J_f) * (1 - V_r * V_rᵀ) = -(U_rᵀ * J_f * (1 - V_r * V_rᵀ)) := by
    rw [Matrix.mul_sub U_rᵀ J J_f, Matrix.sub_mul _ _ (1 - V_r * V_rᵀ),
      hSVD.left_transpose_mul_orth_zero, zero_sub]
  rw [h1, h2, h3, h4, norm_neg, norm_neg]

/-- Sharp squared Frobenius error bound for `J - J_f` along a rank-`r` truncated SVD of `J`, with
factor `2` on the singular-value tail sum and the doubly complementary `J_f` term. -/
theorem IsTruncatedSVD.frobenius_norm_sq_sub_le (hSVD : IsTruncatedSVD J U_r S_r V_r)
    (J_f : Matrix (Fin d_Q) (Fin d_M) ℝ) :
    ‖J - J_f‖ ^ 2 ≤ ‖S_r - U_rᵀ * J_f * V_r‖ ^ 2 +
        2 * (∑ i ∈ Finset.Ico r (min d_Q d_M), J.singularValue i ^ 2) +
        2 * ‖(1 - U_r * U_rᵀ) * J_f * (1 - V_r * V_rᵀ)‖ ^ 2 +
        ‖(1 - U_r * U_rᵀ) * J_f * V_r‖ ^ 2 + ‖U_rᵀ * J_f * (1 - V_r * V_rᵀ)‖ ^ 2 := by
  rw [hSVD.frobenius_norm_sq_sub_eq J_f, ← hSVD.frobenius_norm_sq_tail]
  set A := J - U_r * S_r * V_rᵀ
  set B := (1 - U_r * U_rᵀ) * J_f * (1 - V_r * V_rᵀ)
  have hsq : ‖A - B‖ ^ 2 ≤ (‖A‖ + ‖B‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le A B) 2
  nlinarith [sq_nonneg (‖A‖ - ‖B‖)]

/-- Unsquared Frobenius triangle bound for `‖J - J_f‖_F` along a rank-`r` truncated SVD of `J`. -/
theorem IsTruncatedSVD.frobenius_norm_sub_le (hSVD : IsTruncatedSVD J U_r S_r V_r)
    (J_f : Matrix (Fin d_Q) (Fin d_M) ℝ) :
    ‖J - J_f‖ ≤ ‖S_r - U_rᵀ * J_f * V_r‖ +
        √(∑ i ∈ Finset.Ico r (min d_Q d_M), J.singularValue i ^ 2) +
        ‖(1 - U_r * U_rᵀ) * J_f * (1 - V_r * V_rᵀ)‖ +
        ‖(1 - U_r * U_rᵀ) * J_f * V_r‖ + ‖U_rᵀ * J_f * (1 - V_r * V_rᵀ)‖ := by
  set a := ‖S_r - U_rᵀ * J_f * V_r‖
  set s := √(∑ i ∈ Finset.Ico r (min d_Q d_M), J.singularValue i ^ 2)
  set b := ‖(1 - U_r * U_rᵀ) * J_f * (1 - V_r * V_rᵀ)‖
  set c := ‖(1 - U_r * U_rᵀ) * J_f * V_r‖
  set d := ‖U_rᵀ * J_f * (1 - V_r * V_rᵀ)‖
  have ha : 0 ≤ a := norm_nonneg _
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hb : 0 ≤ b := norm_nonneg _
  have hc : 0 ≤ c := norm_nonneg _
  have hd : 0 ≤ d := norm_nonneg _
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [hSVD.frobenius_norm_sq_sub_eq J_f]
  have htail_norm : ‖J - U_r * S_r * V_rᵀ‖ = s := by
    rw [← Real.sqrt_sq (norm_nonneg (J - U_r * S_r * V_rᵀ)), hSVD.frobenius_norm_sq_tail]
  have hmid : ‖(J - U_r * S_r * V_rᵀ) - (1 - U_r * U_rᵀ) * J_f * (1 - V_r * V_rᵀ)‖ ≤ s + b := by
    rw [← htail_norm]; exact norm_sub_le _ _
  have hmid_sq : ‖(J - U_r * S_r * V_rᵀ) - (1 - U_r * U_rᵀ) * J_f * (1 - V_r * V_rᵀ)‖ ^ 2 ≤
      (s + b) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hmid 2
  nlinarith

/-- In the exact reduced-SVD regime (`σ_i(J) = 0` for all `r ≤ i < min d_Q d_M`), `‖J - J_f‖_F^2`
equals the unscaled sum of squared Frobenius terms without factors of `2`. -/
theorem IsTruncatedSVD.frobenius_norm_sq_sub_eq_of_tail_zero (hSVD : IsTruncatedSVD J U_r S_r V_r)
    (htail : ∀ i ∈ Finset.Ico r (min d_Q d_M), J.singularValue i = 0)
    (J_f : Matrix (Fin d_Q) (Fin d_M) ℝ) :
    ‖J - J_f‖ ^ 2 = ‖S_r - U_rᵀ * J_f * V_r‖ ^ 2 +
        (∑ i ∈ Finset.Ico r (min d_Q d_M), J.singularValue i ^ 2) +
        ‖(1 - U_r * U_rᵀ) * J_f * (1 - V_r * V_rᵀ)‖ ^ 2 +
        ‖(1 - U_r * U_rᵀ) * J_f * V_r‖ ^ 2 + ‖U_rᵀ * J_f * (1 - V_r * V_rᵀ)‖ ^ 2 := by
  rw [hSVD.frobenius_norm_sq_sub_eq J_f, ← hSVD.frobenius_norm_sq_tail,
    sub_eq_zero.mpr (hSVD.eq_mul_sigma_mul_transpose_of_tail_zero htail), zero_sub, norm_neg,
    norm_zero]
  ring

end GeneralBounds

/-- Target Jacobian witness `J = diag(2, 1)` on `Fin 2` for the rank-`1` truncated SVD
counterexample. -/
def truncatedSvdCounterexampleJ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]

/-- Definitional unfolding of `truncatedSvdCounterexampleJ`. -/
theorem truncatedSvdCounterexampleJ_def : truncatedSvdCounterexampleJ = Matrix.diagonal ![2, 1] :=
  by rfl

@[simp, grind =]
theorem truncatedSvdCounterexampleJ_apply (i j : Fin 2) :
    truncatedSvdCounterexampleJ i j = Matrix.diagonal ![(2 : ℝ), 1] i j := by rfl

/-- Surrogate Jacobian witness `J_f = diag(2, -1)` on `Fin 2` for the rank-`1` truncated SVD
counterexample. -/
def truncatedSvdCounterexampleJf : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, -1]

/-- Definitional unfolding of `truncatedSvdCounterexampleJf`. -/
theorem truncatedSvdCounterexampleJf_def :
    truncatedSvdCounterexampleJf = Matrix.diagonal ![2, -1] := by rfl

@[simp, grind =]
theorem truncatedSvdCounterexampleJf_apply (i j : Fin 2) :
    truncatedSvdCounterexampleJf i j = Matrix.diagonal ![(2 : ℝ), -1] i j := by rfl

/-- Dominant singular vector column `[1, 0]ᵀ : Matrix (Fin 2) (Fin 1) ℝ` for
`truncatedSvdCounterexampleJ`. -/
def truncatedSvdCounterexampleVec : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if i = 0 then 1 else 0

/-- Definitional unfolding of `truncatedSvdCounterexampleVec`. -/
theorem truncatedSvdCounterexampleVec_def :
    truncatedSvdCounterexampleVec = Matrix.of fun i _ ↦ if i = 0 then 1 else 0 := by rfl

@[simp, grind =]
theorem truncatedSvdCounterexampleVec_apply (i : Fin 2) (j : Fin 1) :
    truncatedSvdCounterexampleVec i j = if i = 0 then 1 else 0 := by rfl

/-- Rank-`1` singular-value core `diag(2) : Matrix (Fin 1) (Fin 1) ℝ` for
`truncatedSvdCounterexampleJ`. -/
def truncatedSvdCounterexampleSigma : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal ![2]

/-- Definitional unfolding of `truncatedSvdCounterexampleSigma`. -/
theorem truncatedSvdCounterexampleSigma_def :
    truncatedSvdCounterexampleSigma = Matrix.diagonal ![2] := by rfl

@[simp, grind =]
theorem truncatedSvdCounterexampleSigma_apply (i j : Fin 1) :
    truncatedSvdCounterexampleSigma i j = Matrix.diagonal ![(2 : ℝ)] i j := by rfl

private lemma singularValue_truncatedSvdCounterexampleJ_fin (i : Fin 2) :
    truncatedSvdCounterexampleJ.singularValue i = ![(2 : ℝ), 1] i := by
  rw [singularValue_def]
  exact Matrix.singularValues_toEuclideanLin_of_unitary_mul_diagonal_mul_unitary
    (𝕜 := ℝ) truncatedSvdCounterexampleJ ![(2 : ℝ), 1] (fun k ↦ by fin_cases k <;> norm_num)
    (fun k₁ k₂ hk ↦ by fin_cases k₁ <;> fin_cases k₂ <;> simp_all) 1 1
    (by simp [truncatedSvdCounterexampleJ_def]) i

/-- First singular value `σ_0(diag(2, 1)) = 2`. -/
theorem singularValue_truncatedSvdCounterexampleJ_zero :
    truncatedSvdCounterexampleJ.singularValue 0 = 2 :=
  singularValue_truncatedSvdCounterexampleJ_fin 0

/-- Second singular value `σ_1(diag(2, 1)) = 1`. -/
theorem singularValue_truncatedSvdCounterexampleJ_one :
    truncatedSvdCounterexampleJ.singularValue 1 = 1 :=
  singularValue_truncatedSvdCounterexampleJ_fin 1

/-- `(truncatedSvdCounterexampleVec, truncatedSvdCounterexampleSigma,
truncatedSvdCounterexampleVec)` is a valid rank-`1` truncated SVD of
`truncatedSvdCounterexampleJ`. -/
theorem isTruncatedSVD_truncatedSvdCounterexample :
    IsTruncatedSVD truncatedSvdCounterexampleJ truncatedSvdCounterexampleVec
      truncatedSvdCounterexampleSigma truncatedSvdCounterexampleVec := by
  have horth : truncatedSvdCounterexampleVecᵀ * truncatedSvdCounterexampleVec = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]
  have hmul : truncatedSvdCounterexampleJ * truncatedSvdCounterexampleVec =
      truncatedSvdCounterexampleVec * truncatedSvdCounterexampleSigma := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.diagonal]
  have hJT : truncatedSvdCounterexampleJᵀ = truncatedSvdCounterexampleJ := by
    rw [truncatedSvdCounterexampleJ_def, diagonal_transpose]
  refine ⟨by decide, horth, horth, ?_, hmul, by rw [hJT]; exact hmul⟩
  ext i j; fin_cases i; fin_cases j; simp [singularValue_truncatedSvdCounterexampleJ_zero]

/-- On the `Fin 2` counterexample witness (`J = diag(2, 1)`, `J_f = diag(2, -1)`),
`‖J - J_f‖_F^2 = 4`. -/
theorem frobenius_norm_sq_sub_truncatedSvdCounterexample :
    ‖truncatedSvdCounterexampleJ - truncatedSvdCounterexampleJf‖ ^ 2 = 4 := by
  rw [frobenius_norm_sq_eq_sum_sq]; simp [Fin.sum_univ_two, Matrix.diagonal]; norm_num

/-- Explicit `Fin 2` counterexample (`d_Q = 2, d_M = 2, r = 1`, `J = diag(2, 1)`,
`J_f = diag(2, -1)`) showing that the unscaled squared Frobenius bound fails (`4 > 2`), while the
repaired factor-of-`2` bound `IsTruncatedSVD.frobenius_norm_sq_sub_le` holds with equality
(`4 = 0 + 2 * 1 + 2 * 1 + 0 + 0`). -/
theorem exists_isTruncatedSVD_unscaled_bound_false_fin2 :
    ∃ (J J_f : Matrix (Fin 2) (Fin 2) ℝ) (U_1 : Matrix (Fin 2) (Fin 1) ℝ)
      (S_1 : Matrix (Fin 1) (Fin 1) ℝ) (V_1 : Matrix (Fin 2) (Fin 1) ℝ),
      J = Matrix.diagonal ![2, 1] ∧ J_f = Matrix.diagonal ![2, -1] ∧
      IsTruncatedSVD J U_1 S_1 V_1 ∧ J.singularValue 0 = 2 ∧ J.singularValue 1 = 1 ∧
      ‖J - J_f‖ ^ 2 = 4 ∧
      ‖S_1 - U_1ᵀ * J_f * V_1‖ ^ 2 +
        (∑ i ∈ Finset.Ico 1 (min 2 2), J.singularValue i ^ 2) +
        ‖(1 - U_1 * U_1ᵀ) * J_f * (1 - V_1 * V_1ᵀ)‖ ^ 2 +
        ‖(1 - U_1 * U_1ᵀ) * J_f * V_1‖ ^ 2 + ‖U_1ᵀ * J_f * (1 - V_1 * V_1ᵀ)‖ ^ 2 = 2 ∧
      ¬ (‖J - J_f‖ ^ 2 ≤ ‖S_1 - U_1ᵀ * J_f * V_1‖ ^ 2 +
          (∑ i ∈ Finset.Ico 1 (min 2 2), J.singularValue i ^ 2) +
          ‖(1 - U_1 * U_1ᵀ) * J_f * (1 - V_1 * V_1ᵀ)‖ ^ 2 +
          ‖(1 - U_1 * U_1ᵀ) * J_f * V_1‖ ^ 2 + ‖U_1ᵀ * J_f * (1 - V_1 * V_1ᵀ)‖ ^ 2) ∧
      ‖J - J_f‖ ^ 2 = ‖S_1 - U_1ᵀ * J_f * V_1‖ ^ 2 +
          2 * (∑ i ∈ Finset.Ico 1 (min 2 2), J.singularValue i ^ 2) +
          2 * ‖(1 - U_1 * U_1ᵀ) * J_f * (1 - V_1 * V_1ᵀ)‖ ^ 2 +
          ‖(1 - U_1 * U_1ᵀ) * J_f * V_1‖ ^ 2 + ‖U_1ᵀ * J_f * (1 - V_1 * V_1ᵀ)‖ ^ 2 := by
  let J := truncatedSvdCounterexampleJ
  let J_f := truncatedSvdCounterexampleJf
  let U_1 := truncatedSvdCounterexampleVec
  let S_1 := truncatedSvdCounterexampleSigma
  have ht1 : ‖S_1 - U_1ᵀ * J_f * U_1‖ ^ 2 = 0 := by
    rw [frobenius_norm_sq_eq_sum_sq]; simp [S_1, U_1, J_f, Matrix.mul_apply, Matrix.diagonal]
  have ht2 : (∑ i ∈ Finset.Ico 1 (min 2 2), J.singularValue i ^ 2) = 1 := by
    have hIco : Finset.Ico 1 (min 2 2) = {1} := by decide
    rw [hIco, Finset.sum_singleton, singularValue_truncatedSvdCounterexampleJ_one]; norm_num
  have ht3 : ‖(1 - U_1 * U_1ᵀ) * J_f * (1 - U_1 * U_1ᵀ)‖ ^ 2 = 1 := by
    rw [frobenius_norm_sq_eq_sum_sq]
    simp [U_1, J_f, Fin.sum_univ_two, Matrix.mul_apply, Matrix.diagonal, Matrix.one_apply]
  have ht4 : ‖(1 - U_1 * U_1ᵀ) * J_f * U_1‖ ^ 2 = 0 := by
    rw [frobenius_norm_sq_eq_sum_sq]
    simp [U_1, J_f, Matrix.mul_apply, Matrix.diagonal, Matrix.one_apply]
  have ht5 : ‖U_1ᵀ * J_f * (1 - U_1 * U_1ᵀ)‖ ^ 2 = 0 := by
    rw [frobenius_norm_sq_eq_sum_sq]
    simp [U_1, J_f, Fin.sum_univ_two, Matrix.mul_apply, Matrix.diagonal, Matrix.one_apply]
  have hlhs : ‖J - J_f‖ ^ 2 = 4 := frobenius_norm_sq_sub_truncatedSvdCounterexample
  exact ⟨J, J_f, U_1, S_1, U_1, truncatedSvdCounterexampleJ_def, truncatedSvdCounterexampleJf_def,
    isTruncatedSVD_truncatedSvdCounterexample, singularValue_truncatedSvdCounterexampleJ_zero,
    singularValue_truncatedSvdCounterexampleJ_one, hlhs, by linarith, by linarith, by linarith⟩

end ErrorDecomposition

/-! ### 4. Submatrix Truncated SVD Error Expectations -/

section Subsampling

/-- Subsamples the `k` columns of `M : Matrix (Fin d) (Fin r) ℝ` indexed in increasing order by
`S : {S : Finset (Fin r) // S.card = k}`. -/
def subsampleCols {d r k : ℕ} (M : Matrix (Fin d) (Fin r) ℝ)
    (S : {S : Finset (Fin r) // S.card = k}) : Matrix (Fin d) (Fin k) ℝ :=
  M.submatrix id (S.1.orderEmbOfFin S.2)

/-- Definitional unfolding of `subsampleCols`. -/
theorem subsampleCols_def {d r k : ℕ} (M : Matrix (Fin d) (Fin r) ℝ)
    (S : {S : Finset (Fin r) // S.card = k}) :
    subsampleCols M S = M.submatrix id (S.1.orderEmbOfFin S.2) := by rfl

@[simp, grind =]
theorem subsampleCols_apply {d r k : ℕ} (M : Matrix (Fin d) (Fin r) ℝ)
    (S : {S : Finset (Fin r) // S.card = k}) (i : Fin d) (j : Fin k) :
    subsampleCols M S i j = M i (S.1.orderEmbOfFin S.2 j) := by rfl

/-- The subsampled singular-value block
`Σ_{[k̂], [k̃]} = U_{[k̂]}ᵀ * U_r * S_r * V_rᵀ * V_{[k̃]}`. -/
def subsampledSigma {d_Q d_M r k : ℕ} (U_r : Matrix (Fin d_Q) (Fin r) ℝ)
    (S_r : Matrix (Fin r) (Fin r) ℝ) (V_r : Matrix (Fin d_M) (Fin r) ℝ)
    (S T : {S : Finset (Fin r) // S.card = k}) : Matrix (Fin k) (Fin k) ℝ :=
  (subsampleCols U_r S)ᵀ * U_r * S_r * V_rᵀ * (subsampleCols V_r T)

/-- Definitional unfolding of `subsampledSigma`. -/
theorem subsampledSigma_def {d_Q d_M r k : ℕ} (U_r : Matrix (Fin d_Q) (Fin r) ℝ)
    (S_r : Matrix (Fin r) (Fin r) ℝ) (V_r : Matrix (Fin d_M) (Fin r) ℝ)
    (S T : {S : Finset (Fin r) // S.card = k}) :
    subsampledSigma U_r S_r V_r S T =
      (subsampleCols U_r S)ᵀ * U_r * S_r * V_rᵀ * (subsampleCols V_r T) := by rfl

/-- Two-sided compression by subsampled singular columns extracts the `(S, T)` submatrix of
`U_rᵀ * A * V_r`. -/
theorem transpose_subsampleCols_mul_subsampleCols {d_Q d_M r k : ℕ}
    (U_r : Matrix (Fin d_Q) (Fin r) ℝ) (A : Matrix (Fin d_Q) (Fin d_M) ℝ)
    (V_r : Matrix (Fin d_M) (Fin r) ℝ) (S T : {S : Finset (Fin r) // S.card = k}) :
    (subsampleCols U_r S)ᵀ * A * (subsampleCols V_r T) =
      (U_rᵀ * A * V_r).submatrix (S.1.orderEmbOfFin S.2) (T.1.orderEmbOfFin T.2) := by
  ext a b
  simp only [Matrix.mul_apply, transpose_apply, subsampleCols_apply, submatrix_apply,
    Finset.sum_mul]

/-- When `U_rᵀ * U_r = 1` and `V_rᵀ * V_r = 1`, `subsampledSigma U_r S_r V_r S T` is the `(S, T)`
submatrix of `S_r`. -/
theorem subsampledSigma_eq_submatrix {d_Q d_M r k : ℕ}
    {U_r : Matrix (Fin d_Q) (Fin r) ℝ} {S_r : Matrix (Fin r) (Fin r) ℝ}
    {V_r : Matrix (Fin d_M) (Fin r) ℝ} (hU : U_rᵀ * U_r = 1) (hV : V_rᵀ * V_r = 1)
    (S T : {S : Finset (Fin r) // S.card = k}) :
    subsampledSigma U_r S_r V_r S T =
      S_r.submatrix (S.1.orderEmbOfFin S.2) (T.1.orderEmbOfFin T.2) := by
  have hmid : (subsampleCols U_r S)ᵀ * U_r * S_r * V_rᵀ * (subsampleCols V_r T) =
      (subsampleCols U_r S)ᵀ * (U_r * S_r * V_rᵀ) * (subsampleCols V_r T) := by
    simp only [Matrix.mul_assoc]
  rw [subsampledSigma_def, hmid, transpose_subsampleCols_mul_subsampleCols]
  have hcore : U_rᵀ * (U_r * S_r * V_rᵀ) * V_r = S_r := by
    calc U_rᵀ * (U_r * S_r * V_rᵀ) * V_r
        = (U_rᵀ * U_r) * S_r * (V_rᵀ * V_r) := by simp only [Matrix.mul_assoc]
      _ = S_r := by rw [hU, hV, Matrix.one_mul, Matrix.mul_one]
  rw [hcore]

/-- Submatrix identity for the subsampled truncated SVD residual: when `U_rᵀ * U_r = 1` and
`V_rᵀ * V_r = 1`, `Σ_{[k̂], [k̃]} - U_{[k̂]}ᵀ J_f V_{[k̃]}` equals the `(S, T)` submatrix of
`S_r - U_rᵀ J_f V_r`. -/
theorem subsampledSigma_sub_eq_submatrix {d_Q d_M r k : ℕ}
    {U_r : Matrix (Fin d_Q) (Fin r) ℝ} {S_r : Matrix (Fin r) (Fin r) ℝ}
    {V_r : Matrix (Fin d_M) (Fin r) ℝ} (hU : U_rᵀ * U_r = 1) (hV : V_rᵀ * V_r = 1)
    (J_f : Matrix (Fin d_Q) (Fin d_M) ℝ) (S T : {S : Finset (Fin r) // S.card = k}) :
    subsampledSigma U_r S_r V_r S T - (subsampleCols U_r S)ᵀ * J_f * (subsampleCols V_r T) =
      (S_r - U_rᵀ * J_f * V_r).submatrix (S.1.orderEmbOfFin S.2) (T.1.orderEmbOfFin T.2) := by
  rw [subsampledSigma_eq_submatrix hU hV, transpose_subsampleCols_mul_subsampleCols]; rfl

/-- Under `IsTruncatedSVD J U_r S_r V_r`, `subsampledSigma U_r S_r V_r S T` coincides directly
with `(subsampleCols U_r S)ᵀ * J * (subsampleCols V_r T)`. -/
theorem IsTruncatedSVD.subsampledSigma_eq {d_Q d_M r k : ℕ}
    {J : Matrix (Fin d_Q) (Fin d_M) ℝ} {U_r : Matrix (Fin d_Q) (Fin r) ℝ}
    {S_r : Matrix (Fin r) (Fin r) ℝ} {V_r : Matrix (Fin d_M) (Fin r) ℝ}
    (hSVD : IsTruncatedSVD J U_r S_r V_r) (S T : {S : Finset (Fin r) // S.card = k}) :
    subsampledSigma U_r S_r V_r S T = (subsampleCols U_r S)ᵀ * J * (subsampleCols V_r T) := by
  rw [subsampledSigma_eq_submatrix hSVD.left_orth hSVD.right_orth,
    transpose_subsampleCols_mul_subsampleCols, hSVD.left_transpose_mul_right_eq_sigma]

/-- Algebraic relation `M.offDiagPart = M - M.diagPart` between `Matrix.offDiagPart` and
`Matrix.diagPart`. -/
theorem offDiagPart_eq_sub_diagPart {n : Type*} [DecidableEq n] (M : Matrix n n ℝ) :
    M.offDiagPart = M - M.diagPart := by
  ext i j; by_cases h : i = j <;> simp [h]

/-- Orthogonal splitting of the squared Frobenius norm into diagonal and off-diagonal parts:
`‖M‖_F^2 = ‖M.diagPart‖_F^2 + ‖M.offDiagPart‖_F^2`. -/
theorem frobenius_norm_sq_eq_diagPart_add_offDiagPart {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) : ‖M‖ ^ 2 = ‖M.diagPart‖ ^ 2 + ‖M.offDiagPart‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum_sq M, frobenius_norm_sq_eq_sum_sq M.diagPart,
    frobenius_norm_sq_eq_sum_sq M.offDiagPart, ← sum_diag_sq_add_sum_offDiagPart_sq M]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj.symm]) (by simp)]; simp

/-- Uniform probability measure on `{S : Finset (Fin r) // S.card = k}` of `k`-element subsets of
`Fin r`. -/
def uniformSubsetMeasure (r k : ℕ) : Measure {S : Finset (Fin r) // S.card = k} :=
  (Fintype.card {S : Finset (Fin r) // S.card = k} : ℝ≥0∞)⁻¹ • Measure.count

/-- Definitional unfolding of `uniformSubsetMeasure`. -/
theorem uniformSubsetMeasure_def (r k : ℕ) :
    uniformSubsetMeasure r k =
      (Fintype.card {S : Finset (Fin r) // S.card = k} : ℝ≥0∞)⁻¹ • Measure.count := by rfl

private lemma card_subtype_card_eq_choose (r k : ℕ) :
    Fintype.card {S : Finset (Fin r) // S.card = k} = r.choose k := by
  rw [Fintype.card_congr
    (Equiv.subtypeEquivRight fun S : Finset (Fin r) ↦ Finset.mem_powersetCard_univ.symm),
    Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Whenever `k ≤ r`, `uniformSubsetMeasure r k` is a probability measure. -/
theorem isProbabilityMeasure_uniformSubsetMeasure {r k : ℕ} (hk : k ≤ r) :
    IsProbabilityMeasure (uniformSubsetMeasure r k) := by
  constructor
  rw [uniformSubsetMeasure_def, smul_apply, smul_eq_mul, Measure.count_univ,
    ENat.card_eq_coe_fintype_card, ENat.toENNReal_coe]
  have hpos : 0 < Fintype.card {S : Finset (Fin r) // S.card = k} :=
    card_subtype_card_eq_choose r k ▸ Nat.choose_pos hk
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hpos.ne') (ENNReal.natCast_ne_top _)

private lemma integral_uniformSubsetMeasure {r k : ℕ}
    (g : {S : Finset (Fin r) // S.card = k} → ℝ) :
    ∫ S, g S ∂(uniformSubsetMeasure r k) =
      (∑ S : {S : Finset (Fin r) // S.card = k}, g S) /
        (Fintype.card {S : Finset (Fin r) // S.card = k} : ℝ) := by
  have hfin : IsFiniteMeasure (Measure.count : Measure {S : Finset (Fin r) // S.card = k}) :=
    ⟨by simp [Measure.count_univ]⟩
  rw [uniformSubsetMeasure_def, integral_smul_measure,
    integral_fintype Integrable.of_finite, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    smul_eq_mul, inv_mul_eq_div]
  congr 1; refine Finset.sum_congr rfl fun S _ ↦ ?_; simp [Measure.real]

private lemma frobenius_norm_sq_submatrix_orderEmbOfFin {r k : ℕ} (M : Matrix (Fin r) (Fin r) ℝ)
    (S T : {S : Finset (Fin r) // S.card = k}) :
    ‖M.submatrix (S.1.orderEmbOfFin S.2) (T.1.orderEmbOfFin T.2)‖ ^ 2 =
      ∑ i ∈ S.1, ∑ j ∈ T.1, M i j ^ 2 := by
  have hmap : ∀ (U : {S : Finset (Fin r) // S.card = k}),
      (Finset.univ : Finset (Fin k)).map (U.1.orderEmbOfFin U.2).toEmbedding = U.1 := fun U ↦ by
    ext x; simp
  rw [frobenius_norm_sq_eq_sum_sq]; simp only [submatrix_apply]
  have hS : (∑ a : Fin k, ∑ b : Fin k, M (S.1.orderEmbOfFin S.2 a) (T.1.orderEmbOfFin T.2 b) ^ 2) =
      ∑ i ∈ (Finset.univ : Finset (Fin k)).map (S.1.orderEmbOfFin S.2).toEmbedding,
        ∑ b : Fin k, M i (T.1.orderEmbOfFin T.2 b) ^ 2 :=
    (Finset.sum_map Finset.univ (S.1.orderEmbOfFin S.2).toEmbedding
      (fun i ↦ ∑ b : Fin k, M i (T.1.orderEmbOfFin T.2 b) ^ 2)).symm
  rw [hS, hmap S]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hT : (∑ b : Fin k, M i (T.1.orderEmbOfFin T.2 b) ^ 2) =
      ∑ j ∈ (Finset.univ : Finset (Fin k)).map (T.1.orderEmbOfFin T.2).toEmbedding, M i j ^ 2 :=
    (Finset.sum_map Finset.univ (T.1.orderEmbOfFin T.2).toEmbedding (fun j ↦ M i j ^ 2)).symm
  rw [hT, hmap T]

private def permSubtypeCard {r k : ℕ} (σ : Equiv.Perm (Fin r)) :
    {S : Finset (Fin r) // S.card = k} ≃ {S : Finset (Fin r) // S.card = k} where
  toFun S := ⟨S.1.map σ.toEmbedding, by rw [Finset.card_map, S.2]⟩
  invFun S := ⟨S.1.map σ.symm.toEmbedding, by rw [Finset.card_map, S.2]⟩
  left_inv S := Subtype.ext (by ext x; simp)
  right_inv S := Subtype.ext (by ext x; simp)

private lemma mem_permSubtypeCard_iff {r k : ℕ} (σ : Equiv.Perm (Fin r))
    (S : {S : Finset (Fin r) // S.card = k}) (x : Fin r) :
    σ x ∈ (permSubtypeCard σ S).1 ↔ x ∈ S.1 := by simp [permSubtypeCard]

private lemma sum_indicator_mem_eq {r k : ℕ} (hr : 0 < r) (i : Fin r) :
    (∑ S : {S : Finset (Fin r) // S.card = k}, if i ∈ S.1 then (1 : ℝ) else 0) =
      ((k : ℝ) / (r : ℝ)) * (Fintype.card {S : Finset (Fin r) // S.card = k} : ℝ) := by
  let c : Fin r → ℝ := fun x ↦
    ∑ S : {S : Finset (Fin r) // S.card = k}, if x ∈ S.1 then (1 : ℝ) else 0
  have hconst : ∀ x : Fin r, c x = c i := fun x ↦ by
    refine Fintype.sum_equiv (permSubtypeCard (Equiv.swap x i)) _ _ fun S ↦ ?_
    have hmem := mem_permSubtypeCard_iff (Equiv.swap x i) S x
    rw [Equiv.swap_apply_left] at hmem; simp only [hmem]
  have hsum : (∑ x : Fin r, c x) =
      (Fintype.card {S : Finset (Fin r) // S.card = k} : ℝ) * (k : ℝ) := by
    dsimp [c]; rw [Finset.sum_comm]
    have hcard : ∀ S : {S : Finset (Fin r) // S.card = k},
        (∑ x : Fin r, if x ∈ S.1 then (1 : ℝ) else 0) = (k : ℝ) := fun S ↦ by
      rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, S.2]
    simp_rw [hcard, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hr_sum : (∑ x : Fin r, c x) = (r : ℝ) * c i := by
    simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  change c i = _; apply mul_left_cancel₀ hr_ne; rw [← hr_sum, hsum]; field_simp [hr_ne]

private lemma sum_indicator_mem_pair_eq {r k : ℕ} (hr : 1 < r) {i j : Fin r} (hij : i ≠ j) :
    (∑ S : {S : Finset (Fin r) // S.card = k}, if i ∈ S.1 ∧ j ∈ S.1 then (1 : ℝ) else 0) =
      (((k : ℝ) * ((k : ℝ) - 1)) / ((r : ℝ) * ((r : ℝ) - 1))) *
        (Fintype.card {S : Finset (Fin r) // S.card = k} : ℝ) := by
  let c : Fin r → Fin r → ℝ := fun x y ↦
    ∑ S : {S : Finset (Fin r) // S.card = k}, if x ∈ S.1 ∧ y ∈ S.1 then (1 : ℝ) else 0
  have hconst : ∀ x y : Fin r, x ≠ y → c x y = c i j := fun x y hxy ↦ by
    let τ₁ : Equiv.Perm (Fin r) := Equiv.swap x i
    have hτ₁x : τ₁ x = i := Equiv.swap_apply_left x i
    have hτ₁y_ne : τ₁ y ≠ i := fun h ↦ hxy (τ₁.injective (hτ₁x.trans h.symm))
    let σ : Equiv.Perm (Fin r) := τ₁.trans (Equiv.swap (τ₁ y) j)
    have hσx : σ x = i := by simp [σ, hτ₁x, Equiv.swap_apply_of_ne_of_ne hτ₁y_ne.symm hij]
    have hσy : σ y = j := Equiv.swap_apply_left (τ₁ y) j
    refine Fintype.sum_equiv (permSubtypeCard σ) _ _ fun S ↦ ?_
    have hmem_x : i ∈ (permSubtypeCard σ S).1 ↔ x ∈ S.1 := hσx ▸ mem_permSubtypeCard_iff σ S x
    have hmem_y : j ∈ (permSubtypeCard σ S).1 ↔ y ∈ S.1 := hσy ▸ mem_permSubtypeCard_iff σ S y
    simp only [hmem_x, hmem_y]
  have hsum : (∑ x : Fin r, ∑ y ∈ Finset.univ.erase x, c x y) =
      (Fintype.card {S : Finset (Fin r) // S.card = k} : ℝ) * ((k : ℝ) * ((k : ℝ) - 1)) := by
    have hswap : (∑ x : Fin r, ∑ y ∈ Finset.univ.erase x, c x y) =
        ∑ S : {S : Finset (Fin r) // S.card = k},
          ∑ x : Fin r, ∑ y ∈ Finset.univ.erase x, if x ∈ S.1 ∧ y ∈ S.1 then (1 : ℝ) else 0 :=
      (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm
    rw [hswap]
    have hS : ∀ S : {S : Finset (Fin r) // S.card = k},
        (∑ x : Fin r, ∑ y ∈ Finset.univ.erase x, if x ∈ S.1 ∧ y ∈ S.1 then (1 : ℝ) else 0) =
          (k : ℝ) * ((k : ℝ) - 1) := fun S ↦ by
      have hinner : ∀ x : Fin r,
          (∑ y ∈ Finset.univ.erase x, if x ∈ S.1 ∧ y ∈ S.1 then (1 : ℝ) else 0) =
            if x ∈ S.1 then ((k : ℝ) - 1) else 0 := fun x ↦ by
        by_cases hx : x ∈ S.1
        · simp only [hx, true_and, ↓reduceIte, Finset.sum_boole]
          have hfilt : (Finset.univ.erase x).filter (· ∈ S.1) = S.1.erase x := by
            ext y; simp [and_comm]
          rw [hfilt, Finset.card_erase_of_mem hx, S.2,
            Nat.cast_sub (S.2 ▸ Finset.one_le_card.mpr ⟨x, hx⟩), Nat.cast_one]
        · simp only [hx, false_and, ↓reduceIte, Finset.sum_const_zero]
      simp_rw [hinner, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, S.2, nsmul_eq_mul]
    simp_rw [hS, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hpairs : (∑ x : Fin r, ∑ y ∈ Finset.univ.erase x, c x y) =
      ((r : ℝ) * ((r : ℝ) - 1)) * c i j := by
    have hrow : ∀ x : Fin r,
        (∑ y ∈ Finset.univ.erase x, c x y) = ((r : ℝ) - 1) * c i j := fun x ↦ by
      rw [Finset.sum_congr rfl fun y hy ↦ hconst x y (Finset.ne_of_mem_erase hy).symm,
        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
    simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
  have hr1 : (1 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hr_ne : (r : ℝ) ≠ 0 := by linarith
  have hr1_ne : (r : ℝ) - 1 ≠ 0 := by linarith
  have hden_ne : (r : ℝ) * ((r : ℝ) - 1) ≠ 0 := mul_ne_zero hr_ne hr1_ne
  change c i j = _; apply mul_left_cancel₀ hden_ne; rw [← hpairs, hsum]; field_simp [hr_ne, hr1_ne]

private lemma sum_finset_eq_sum_univ_ite {α : Type*} [Fintype α] [DecidableEq α]
    (s : Finset α) (f : α → ℝ) :
    (∑ i ∈ s, f i) = ∑ i : α, (if i ∈ s then (1 : ℝ) else 0) * f i := by
  have h1 : (∑ i ∈ s, f i) = ∑ i ∈ Finset.univ ∩ s, f i := by rw [Finset.univ_inter]
  rw [h1, ← Finset.sum_ite_mem]
  exact Finset.sum_congr rfl fun i _ ↦ by by_cases hi : i ∈ s <;> simp [hi]

/-- Finite-sum expectation identity for independent `k`-subset column subsampling of `U_r` and
`V_r` (`0 < r`, `k ≤ r`). -/
theorem sum_subsampledSigma_sub_sq_indep {d_Q d_M r k : ℕ}
    {U_r : Matrix (Fin d_Q) (Fin r) ℝ} {S_r : Matrix (Fin r) (Fin r) ℝ}
    {V_r : Matrix (Fin d_M) (Fin r) ℝ} (hU : U_rᵀ * U_r = 1) (hV : V_rᵀ * V_r = 1)
    (hr : 0 < r) (hk : k ≤ r) (J_f : Matrix (Fin d_Q) (Fin d_M) ℝ) :
    (∑ S : {S : Finset (Fin r) // S.card = k}, ∑ T : {S : Finset (Fin r) // S.card = k},
        ‖subsampledSigma U_r S_r V_r S T -
          (subsampleCols U_r S)ᵀ * J_f * (subsampleCols V_r T)‖ ^ 2) /
      ((Fintype.card {S : Finset (Fin r) // S.card = k} : ℝ) ^ 2) =
    ((k : ℝ) ^ 2 / (r : ℝ) ^ 2) * ‖S_r - U_rᵀ * J_f * V_r‖ ^ 2 := by
  let M : Matrix (Fin r) (Fin r) ℝ := S_r - U_rᵀ * J_f * V_r
  let N : ℝ := (Fintype.card {S : Finset (Fin r) // S.card = k} : ℝ)
  have hN_ne : N ≠ 0 := by
    change (Fintype.card {S : Finset (Fin r) // S.card = k} : ℝ) ≠ 0
    rw [card_subtype_card_eq_choose]; exact Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne'
  have hterm : ∀ S T : {S : Finset (Fin r) // S.card = k},
      ‖subsampledSigma U_r S_r V_r S T -
          (subsampleCols U_r S)ᵀ * J_f * (subsampleCols V_r T)‖ ^ 2 =
        ∑ i : Fin r, ∑ j : Fin r,
          (if i ∈ S.1 then (1 : ℝ) else 0) * (if j ∈ T.1 then (1 : ℝ) else 0) * M i j ^ 2 := by
    intro S T
    rw [subsampledSigma_sub_eq_submatrix hU hV J_f S T,
      frobenius_norm_sq_submatrix_orderEmbOfFin M S T, sum_finset_eq_sum_univ_ite S.1]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sum_finset_eq_sum_univ_ite T.1, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hlhs :
      (∑ S : {S : Finset (Fin r) // S.card = k}, ∑ T : {S : Finset (Fin r) // S.card = k},
          ‖subsampledSigma U_r S_r V_r S T -
            (subsampleCols U_r S)ᵀ * J_f * (subsampleCols V_r T)‖ ^ 2) =
      ∑ i : Fin r, ∑ j : Fin r, ∑ S : {S : Finset (Fin r) // S.card = k},
        ∑ T : {S : Finset (Fin r) // S.card = k},
          (if i ∈ S.1 then (1 : ℝ) else 0) * (if j ∈ T.1 then (1 : ℝ) else 0) * M i j ^ 2 :=
    (Finset.sum_congr rfl fun S _ ↦ Finset.sum_congr rfl fun T _ ↦ hterm S T).trans <|
      (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans <|
      Finset.sum_comm.trans <|
      (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans <|
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [hlhs]
  have hinner : ∀ i j : Fin r,
      (∑ S : {S : Finset (Fin r) // S.card = k}, ∑ T : {S : Finset (Fin r) // S.card = k},
          (if i ∈ S.1 then (1 : ℝ) else 0) * (if j ∈ T.1 then (1 : ℝ) else 0) * M i j ^ 2) =
        ((k : ℝ) ^ 2 / (r : ℝ) ^ 2) * N ^ 2 * M i j ^ 2 := fun i j ↦ by
    have hfactor :
        (∑ S : {S : Finset (Fin r) // S.card = k}, ∑ T : {S : Finset (Fin r) // S.card = k},
            (if i ∈ S.1 then (1 : ℝ) else 0) * (if j ∈ T.1 then (1 : ℝ) else 0) * M i j ^ 2) =
          (∑ S : {S : Finset (Fin r) // S.card = k}, if i ∈ S.1 then (1 : ℝ) else 0) *
            (∑ T : {S : Finset (Fin r) // S.card = k}, if j ∈ T.1 then (1 : ℝ) else 0) *
            M i j ^ 2 := by
      rw [Finset.sum_mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun S _ ↦ by rw [Finset.sum_mul]
    rw [hfactor, sum_indicator_mem_eq hr i, sum_indicator_mem_eq hr j]; dsimp [N]; ring
  simp_rw [hinner, ← Finset.mul_sum, ← frobenius_norm_sq_eq_sum_sq M]
  change (((k : ℝ) ^ 2 / (r : ℝ) ^ 2 * N ^ 2) * ‖M‖ ^ 2) / N ^ 2 =
    ((k : ℝ) ^ 2 / (r : ℝ) ^ 2) * ‖M‖ ^ 2
  field_simp [hN_ne]

/-- Bochner-integral expectation identity for independent `k`-subset column subsampling of `U_r`
and `V_r` (`0 < r`, `k ≤ r`) under `(uniformSubsetMeasure r k).prod (uniformSubsetMeasure r k)`. -/
theorem integral_subsampledSigma_sub_sq_indep {d_Q d_M r k : ℕ}
    {U_r : Matrix (Fin d_Q) (Fin r) ℝ} {S_r : Matrix (Fin r) (Fin r) ℝ}
    {V_r : Matrix (Fin d_M) (Fin r) ℝ} (hU : U_rᵀ * U_r = 1) (hV : V_rᵀ * V_r = 1)
    (hr : 0 < r) (hk : k ≤ r) (J_f : Matrix (Fin d_Q) (Fin d_M) ℝ) :
    ∫ p, ‖subsampledSigma U_r S_r V_r p.1 p.2 -
          (subsampleCols U_r p.1)ᵀ * J_f * (subsampleCols V_r p.2)‖ ^ 2
      ∂((uniformSubsetMeasure r k).prod (uniformSubsetMeasure r k)) =
    ((k : ℝ) ^ 2 / (r : ℝ) ^ 2) * ‖S_r - U_rᵀ * J_f * V_r‖ ^ 2 := by
  have hprob : IsProbabilityMeasure (uniformSubsetMeasure r k) :=
    isProbabilityMeasure_uniformSubsetMeasure hk
  rw [integral_prod _ Integrable.of_finite]
  simp_rw [integral_uniformSubsetMeasure, ← Finset.sum_div, div_div, ← sq]
  exact sum_subsampledSigma_sub_sq_indep hU hV hr hk J_f

/-- Finite-sum expectation identity for shared/dependent `k`-subset column subsampling of `U_r`
and `V_r` (`1 < r`, `k ≤ r`), splitting into diagonal weight `k / r` and off-diagonal weight
`k (k - 1) / (r (r - 1))`. -/
theorem sum_subsampledSigma_sub_sq_shared {d_Q d_M r k : ℕ}
    {U_r : Matrix (Fin d_Q) (Fin r) ℝ} {S_r : Matrix (Fin r) (Fin r) ℝ}
    {V_r : Matrix (Fin d_M) (Fin r) ℝ} (hU : U_rᵀ * U_r = 1) (hV : V_rᵀ * V_r = 1)
    (hr : 1 < r) (hk : k ≤ r) (J_f : Matrix (Fin d_Q) (Fin d_M) ℝ) :
    (∑ S : {S : Finset (Fin r) // S.card = k},
        ‖subsampledSigma U_r S_r V_r S S -
          (subsampleCols U_r S)ᵀ * J_f * (subsampleCols V_r S)‖ ^ 2) /
      (Fintype.card {S : Finset (Fin r) // S.card = k} : ℝ) =
    ((k : ℝ) / (r : ℝ)) * ‖(S_r - U_rᵀ * J_f * V_r).diagPart‖ ^ 2 +
      (((k : ℝ) * ((k : ℝ) - 1)) / ((r : ℝ) * ((r : ℝ) - 1))) *
        ‖(S_r - U_rᵀ * J_f * V_r).offDiagPart‖ ^ 2 := by
  let M : Matrix (Fin r) (Fin r) ℝ := S_r - U_rᵀ * J_f * V_r
  let N : ℝ := (Fintype.card {S : Finset (Fin r) // S.card = k} : ℝ)
  have hN_ne : N ≠ 0 := by
    change (Fintype.card {S : Finset (Fin r) // S.card = k} : ℝ) ≠ 0
    rw [card_subtype_card_eq_choose]; exact Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne'
  have hterm : ∀ S : {S : Finset (Fin r) // S.card = k},
      ‖subsampledSigma U_r S_r V_r S S -
          (subsampleCols U_r S)ᵀ * J_f * (subsampleCols V_r S)‖ ^ 2 =
        (∑ i : Fin r, (if i ∈ S.1 then (1 : ℝ) else 0) * M i i ^ 2) +
          ∑ i : Fin r, ∑ j ∈ Finset.univ.erase i,
            (if i ∈ S.1 ∧ j ∈ S.1 then (1 : ℝ) else 0) * M i j ^ 2 := fun S ↦ by
    rw [subsampledSigma_sub_eq_submatrix hU hV J_f S S,
      frobenius_norm_sq_submatrix_orderEmbOfFin M S S]
    have hsplit_S : (∑ i ∈ S.1, ∑ j ∈ S.1, M i j ^ 2) =
        (∑ i ∈ S.1, M i i ^ 2) + ∑ i ∈ S.1, ∑ j ∈ S.1.erase i, M i j ^ 2 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i hi ↦ (Finset.add_sum_erase S.1 (fun j ↦ M i j ^ 2) hi).symm
    rw [hsplit_S]; congr 1
    · exact sum_finset_eq_sum_univ_ite S.1 (fun i ↦ M i i ^ 2)
    · rw [sum_finset_eq_sum_univ_ite S.1]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : i ∈ S.1
      · simp only [hi, ↓reduceIte, one_mul, true_and]
        have hsub : S.1.erase i ⊆ Finset.univ.erase i :=
          Finset.erase_subset_erase i (Finset.subset_univ S.1)
        have hzero : ∀ j ∈ Finset.univ.erase i, j ∉ S.1.erase i →
            (if j ∈ S.1 then (1 : ℝ) else 0) * M i j ^ 2 = 0 := fun j hj hnot ↦ by
          have hjS : j ∉ S.1 := fun h ↦ hnot (Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hj, h⟩)
          simp [hjS]
        rw [← Finset.sum_subset hsub hzero]
        exact Finset.sum_congr rfl fun j hj ↦ by simp [Finset.mem_of_mem_erase hj]
      · simp only [hi, ↓reduceIte, zero_mul, false_and, Finset.sum_const_zero]
  simp_rw [hterm, Finset.sum_add_distrib]
  have hdiag_sum :
      (∑ S : {S : Finset (Fin r) // S.card = k},
        ∑ i : Fin r, (if i ∈ S.1 then (1 : ℝ) else 0) * M i i ^ 2) =
        ((k : ℝ) / (r : ℝ)) * N * ‖M.diagPart‖ ^ 2 := by
    rw [Finset.sum_comm]
    have hi_eq : ∀ i : Fin r, (∑ S : {S : Finset (Fin r) // S.card = k},
        (if i ∈ S.1 then (1 : ℝ) else 0) * M i i ^ 2) = ((k : ℝ) / (r : ℝ)) * N * M i i ^ 2 :=
      fun i ↦ by rw [← Finset.sum_mul, sum_indicator_mem_eq (by omega : 0 < r) i]
    simp_rw [hi_eq, ← Finset.mul_sum]; congr 1
    rw [frobenius_norm_sq_eq_sum_sq M.diagPart]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj.symm]) (by simp)]; simp
  have hoff_sum :
      (∑ S : {S : Finset (Fin r) // S.card = k},
        ∑ i : Fin r, ∑ j ∈ Finset.univ.erase i,
          (if i ∈ S.1 ∧ j ∈ S.1 then (1 : ℝ) else 0) * M i j ^ 2) =
        (((k : ℝ) * ((k : ℝ) - 1)) / ((r : ℝ) * ((r : ℝ) - 1))) * N * ‖M.offDiagPart‖ ^ 2 := by
    rw [Finset.sum_comm, show (∑ i : Fin r, ∑ S : {S : Finset (Fin r) // S.card = k},
        ∑ j ∈ Finset.univ.erase i, (if i ∈ S.1 ∧ j ∈ S.1 then (1 : ℝ) else 0) * M i j ^ 2) =
      ∑ i : Fin r, ∑ j ∈ Finset.univ.erase i, ∑ S : {S : Finset (Fin r) // S.card = k},
        (if i ∈ S.1 ∧ j ∈ S.1 then (1 : ℝ) else 0) * M i j ^ 2 from
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm]
    have hij_eq : ∀ i : Fin r, ∀ j ∈ Finset.univ.erase i,
        (∑ S : {S : Finset (Fin r) // S.card = k},
          (if i ∈ S.1 ∧ j ∈ S.1 then (1 : ℝ) else 0) * M i j ^ 2) =
          (((k : ℝ) * ((k : ℝ) - 1)) / ((r : ℝ) * ((r : ℝ) - 1))) * N * M i j ^ 2 :=
      fun i j hj ↦ by
        rw [← Finset.sum_mul, sum_indicator_mem_pair_eq hr (Finset.ne_of_mem_erase hj).symm]
    have hrow : ∀ i : Fin r,
        (∑ j ∈ Finset.univ.erase i, ∑ S : {S : Finset (Fin r) // S.card = k},
          (if i ∈ S.1 ∧ j ∈ S.1 then (1 : ℝ) else 0) * M i j ^ 2) =
          (((k : ℝ) * ((k : ℝ) - 1)) / ((r : ℝ) * ((r : ℝ) - 1))) * N *
            ∑ j ∈ Finset.univ.erase i, M i j ^ 2 := fun i ↦ by
      rw [Finset.sum_congr rfl (hij_eq i), ← Finset.mul_sum]
    simp_rw [hrow, ← Finset.mul_sum]; congr 1
    rw [frobenius_norm_sq_eq_sum_sq M.offDiagPart]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ M.offDiagPart i j ^ 2) (Finset.mem_univ i)]
    simp only [offDiagPart_apply_diag, sq, mul_zero, zero_add]
    exact Finset.sum_congr rfl fun j hj ↦ by
      rw [offDiagPart_apply_of_ne M (Finset.ne_of_mem_erase hj).symm]
  rw [hdiag_sum, hoff_sum]
  change (((k : ℝ) / (r : ℝ) * N * ‖M.diagPart‖ ^ 2) +
      (((k : ℝ) * ((k : ℝ) - 1)) / ((r : ℝ) * ((r : ℝ) - 1)) * N * ‖M.offDiagPart‖ ^ 2)) / N =
    ((k : ℝ) / (r : ℝ)) * ‖M.diagPart‖ ^ 2 +
      (((k : ℝ) * ((k : ℝ) - 1)) / ((r : ℝ) * ((r : ℝ) - 1))) * ‖M.offDiagPart‖ ^ 2
  field_simp [hN_ne]

/-- Bochner-integral expectation identity for shared/dependent `k`-subset column subsampling of
`U_r` and `V_r` (`1 < r`, `k ≤ r`) under `uniformSubsetMeasure r k`. -/
theorem integral_subsampledSigma_sub_sq_shared {d_Q d_M r k : ℕ}
    {U_r : Matrix (Fin d_Q) (Fin r) ℝ} {S_r : Matrix (Fin r) (Fin r) ℝ}
    {V_r : Matrix (Fin d_M) (Fin r) ℝ} (hU : U_rᵀ * U_r = 1) (hV : V_rᵀ * V_r = 1)
    (hr : 1 < r) (hk : k ≤ r) (J_f : Matrix (Fin d_Q) (Fin d_M) ℝ) :
    ∫ S, ‖subsampledSigma U_r S_r V_r S S -
          (subsampleCols U_r S)ᵀ * J_f * (subsampleCols V_r S)‖ ^ 2
      ∂(uniformSubsetMeasure r k) =
    ((k : ℝ) / (r : ℝ)) * ‖(S_r - U_rᵀ * J_f * V_r).diagPart‖ ^ 2 +
      (((k : ℝ) * ((k : ℝ) - 1)) / ((r : ℝ) * ((r : ℝ) - 1))) *
        ‖(S_r - U_rᵀ * J_f * V_r).offDiagPart‖ ^ 2 := by
  rw [integral_uniformSubsetMeasure]
  exact sum_subsampledSigma_sub_sq_shared hU hV hr hk J_f

end Subsampling

end Papers.arxiv_2206_10745
