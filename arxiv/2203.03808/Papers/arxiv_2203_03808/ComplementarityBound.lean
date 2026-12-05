module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jelena Diakonikolas, Chenghui Li, Swati
   Padmanabhan, Chaobing Song, "A Fast Scale-Invariant Algorithm for Non-negative Least Squares
   with Non-negative Data", arXiv:2203.03808, https://arxiv.org/abs/2203.03808. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Complementarity.ErrorBound
public import Papers.arxiv_2203_03808.Objective

/-!
# Complementarity Reformulation, Natural-Residual Error Bounds, and Proximal Post-Processing

Deterministic linear complementarity reformulation, natural-map and natural-residual geometry,
Mangasarian–Ren global error bounds, and proximal-gradient post-processing bounds for Non-Negative
Least Squares with Non-Negative Data (NNLS+) over `EuclideanSpace ℝ (Fin n)` and
`Matrix (Fin m) (Fin n) ℝ`, formalized under standard Lean axioms:

1. **Preconditioned LCP data, orthant projection, natural map, and natural residual**:
   `nnlsLCPMatrix`, `nnlsLCPVec`, `nnlsQuadLCPVec`, `projNonneg` (with variational and metric
   projection characterizations onto `nonnegOrthantSet n`), `naturalMap` (with coordinatewise
   $\min$ formula and bridge to `Complementarity.natResidualVec`), and `naturalResidual` (bridged
   to `Complementarity.diagWeightedNorm`, evaluated at `0`, and shown strictly positive at `0`
   when `n > 0`).
2. **Complementarity equivalence and literal scaling counterexample**: KKT characterization
   `isScaledNNLSOpt_iff_kkt`, scaled LCP equivalence `isScaledNNLSOpt_iff_isLCPSolution` and
   `mem_lcpSolutionSet_nnls_iff`, general quadratic LCP equivalence
   `quadNNLSObj_min_iff_isLCPSolution`, zero-residual optimality equivalences
   `naturalMap_eq_zero_iff_isScaledNNLSOpt` and `naturalResidual_eq_zero_iff_isScaledNNLSOpt`, and
   the `4 × 4` non-degenerate counterexample `not_isScaledNNLSOpt_iff_literal_lambdaInv_lcp`.
3. **Mangasarian–Ren global error bound and sharp modulus range `0 < μ ≤ 1`**:
   `IsNNLSPlusMatrix.isR0Matrix_nnlsLCPMatrix`, `IsNNLSPlusMatrix.isQMatrix_nnlsLCPMatrix`,
   `IsNNLSErrorBoundConst`, `exists_isNNLSErrorBoundConst`, canonical modulus `nnlsErrorModulus`
   with `isNNLSErrorBoundConst_nnlsErrorModulus`, sharp upper bound
   `IsNNLSErrorBoundConst.le_one`, and tightness on the identity matrix
   `isNNLSErrorBoundConst_one`.
4. **Optimality-gap control of the natural residual and proximal post-processing**:
   `naturalResidual_sq_le_two_mul_scaledObj_sub`, `naturalResidual_le_sqrt_two_mul_scaledObj_sub`,
   `naturalResidual_zero_sq_le_two_mul_abs_scaledObj`, post-processed proximal step `proxStep`,
   variational inequality `inner_scaledGrad_add_proxStep_nonneg`, quadratic model optimality
   `proxModel_proxStep_le`, post-processed optimality-gap bound `scaledObj_proxStep_sub_le`, and a
   non-diagonal `4 × 4` domain witness `finFour_nonDiag_complementarity_witness`.

## Main declarations

- LCP data, projection, natural map, and natural residual: `nnlsLCPMatrix`,
  `lambdaDiag_mul_nnlsLCPMatrix`, `nnlsLCPMatrix_eq_inv_lambdaDiag_mul`,
  `IsNNLSPlusMatrix.nnlsLCPMatrix_nonneg`, `IsNNLSPlusMatrix.nnlsLCPMatrix_diag_eq_one`,
  `nnlsLCPVec`, `nnlsQuadLCPVec`, `projNonneg`, `projNonneg_mem_nonnegOrthantSet`,
  `inner_sub_projNonneg_nonpos`, `norm_sub_projNonneg_le`, `eq_projNonneg_iff_inner`,
  `eq_projNonneg_iff_norm_le`, `naturalMap`, `naturalMap_apply`,
  `naturalMap_ofLp_eq_natResidualVec`, `naturalResidual`, `naturalResidual_eq_diagWeightedNorm`,
  `naturalResidual_zero`, `naturalResidual_zero_pos`.
- Complementarity equivalences and counterexample: `isScaledNNLSOpt_iff_kkt`,
  `isScaledNNLSOpt_iff_isLCPSolution`, `mem_lcpSolutionSet_nnls_iff`,
  `quadNNLSObj_min_iff_isLCPSolution`, `naturalMap_eq_zero_iff_isScaledNNLSOpt`,
  `naturalResidual_eq_zero_iff_isScaledNNLSOpt`, `not_isScaledNNLSOpt_iff_literal_lambdaInv_lcp`.
- Error-bound modulus (`0 < μ ≤ 1`): `IsNNLSPlusMatrix.isR0Matrix_nnlsLCPMatrix`,
  `IsNNLSPlusMatrix.isQMatrix_nnlsLCPMatrix`, `IsNNLSErrorBoundConst`,
  `exists_isNNLSErrorBoundConst`, `nnlsErrorModulus`, `isNNLSErrorBoundConst_nnlsErrorModulus`,
  `IsNNLSErrorBoundConst.le_one`, `nnlsErrorModulus_pos`, `nnlsErrorModulus_le_one`,
  `isNNLSErrorBoundConst_one`.
- Residual-to-gap and proximal post-processing bounds:
  `naturalResidual_sq_le_two_mul_scaledObj_sub`, `naturalResidual_le_sqrt_two_mul_scaledObj_sub`,
  `naturalResidual_zero_sq_le_two_mul_abs_scaledObj`, `proxStep`, `proxStep_eq_projNonneg`,
  `proxStep_mem_nonnegOrthantSet`, `inner_scaledGrad_add_proxStep_nonneg`, `proxModel_proxStep_le`,
  `scaledObj_proxStep_sub_le`, `finFour_nonDiag_complementarity_witness`.

## Source correspondence

- `analysis.tex`: , ,
  , , .
- `appendices.tex`: , ,
  , , and the post-processed proximal-gradient
  optimality-gap derivation in lines 448–462.

## Formalization Notes

- In `analysis.tex` (, line 312 of
  `arXiv:2203.03808v1`), the side condition for the linear complementarity matrix is printed as
  `Λ⁻¹ M = Aᵀ A` (which defines `M = Λ Aᵀ A`), whereas the proof in
  `appendices.tex` (, lines 401–404) identifies
  `M x + q` with `Λ⁻¹ ∇f(x) = Λ⁻¹ (Aᵀ A x - 1)`, which requires `M = Λ⁻¹ Aᵀ A` (equivalently
  `Λ M = Aᵀ A`). Whenever `Λ` has non-unit diagonal entries, the literal relation `Λ⁻¹ M = Aᵀ A`
  alters the scaling between `M x` and `q = -Λ⁻¹ 1`:
  `not_isScaledNNLSOpt_iff_literal_lambdaInv_lcp` constructs a non-degenerate `4 × 4` nonnegative
  matrix (`A = 2 I_4`) for which the unique scaled NNLS+ minimizer `(1/4, 1/4, 1/4, 1/4)` does not
  solve `LCP(Λ Aᵀ A, -Λ⁻¹ 1)` while `(1/64, 1/64, 1/64, 1/64)` solves `LCP(Λ Aᵀ A, -Λ⁻¹ 1)` and is
  not a scaled NNLS+ minimizer. `nnlsLCPMatrix` uses the intended preconditioned Gram matrix
  `M = Λ⁻¹ Aᵀ A`, for which `isScaledNNLSOpt_iff_isLCPSolution` establishes the exact equivalence.
-/

@[expose] public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2203_03808

/-! ### Preconditioned LCP data, projection, natural map, and natural residual -/

section LCPDataAndNaturalResidual

private lemma transpose_mul_self_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (i j : Fin n) :
    (Aᵀ * A) i j = ⟪colVec A i, colVec A j⟫_ℝ := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, colVec_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma inner_toEuclideanLin_eq_inner_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    ⟪A.toEuclideanLin x, y⟫_ℝ = ⟪x, Aᵀ.toEuclideanLin y⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma transpose_toEuclideanLin_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (j : Fin n) :
    (Aᵀ.toEuclideanLin y) j = ⟪colVec A j, y⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, Matrix.transpose_apply, colVec_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Preconditioned Gram matrix `M = Λ⁻¹ Aᵀ A` with entries
`M_{i,j} = ‖A_{:i}‖_2^{-2} ⟪A_{:i}, A_{:j}⟫_ℝ` for the NNLS+ linear complementarity problem. -/
noncomputable def nnlsLCPMatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ (colNormSq A i)⁻¹ * ⟪colVec A i, colVec A j⟫_ℝ

lemma nnlsLCPMatrix_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    nnlsLCPMatrix A = Matrix.of fun i j ↦ (colNormSq A i)⁻¹ * ⟪colVec A i, colVec A j⟫_ℝ := rfl

@[simp, grind =]
lemma nnlsLCPMatrix_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (i j : Fin n) :
    nnlsLCPMatrix A i j = (colNormSq A i)⁻¹ * ⟪colVec A i, colVec A j⟫_ℝ := rfl

/-- Under `IsNNLSPlusMatrix A`, left-multiplying `nnlsLCPMatrix A` by `lambdaDiag A` recovers
`Aᵀ * A`. -/
theorem lambdaDiag_mul_nnlsLCPMatrix {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : IsNNLSPlusMatrix A) :
    lambdaDiag A * nnlsLCPMatrix A = Aᵀ * A := by
  ext i j
  rw [lambdaDiag_def, Matrix.diagonal_mul, nnlsLCPMatrix_apply, transpose_mul_self_apply,
    mul_inv_cancel_left₀ (hA.colNormSq_pos i).ne']

/-- Under `IsNNLSPlusMatrix A`, the inverse of `lambdaDiag A` is the diagonal matrix of reciprocal
squared column norms. -/
theorem IsNNLSPlusMatrix.inv_lambdaDiag {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : IsNNLSPlusMatrix A) :
    (lambdaDiag A)⁻¹ = Matrix.diagonal fun i ↦ (colNormSq A i)⁻¹ := by
  rw [lambdaDiag_def]
  refine Matrix.inv_eq_left_inv ?_
  rw [Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one using 2
  ext i
  exact inv_mul_cancel₀ (hA.colNormSq_pos i).ne'

/-- Under `IsNNLSPlusMatrix A`, `nnlsLCPMatrix A` equals `(lambdaDiag A)⁻¹ * (Aᵀ * A)`. -/
theorem nnlsLCPMatrix_eq_inv_lambdaDiag_mul {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : IsNNLSPlusMatrix A) :
    nnlsLCPMatrix A = (lambdaDiag A)⁻¹ * (Aᵀ * A) := by
  ext i j
  rw [hA.inv_lambdaDiag, Matrix.diagonal_mul, nnlsLCPMatrix_apply, transpose_mul_self_apply]

/-- If `A` has entrywise nonnegative entries, then `nnlsLCPMatrix A` is entrywise nonnegative. -/
theorem nnlsLCPMatrix_nonneg {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : ∀ k l, 0 ≤ A k l) (i j : Fin n) :
    0 ≤ nnlsLCPMatrix A i j := by
  rw [nnlsLCPMatrix_apply]
  refine mul_nonneg (inv_nonneg.mpr (colNormSq_nonneg A i)) ?_
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, colVec_apply]
  exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hA k j) (hA k i)

/-- Under `IsNNLSPlusMatrix A`, every entry of `nnlsLCPMatrix A` is nonnegative. -/
theorem IsNNLSPlusMatrix.nnlsLCPMatrix_nonneg {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : IsNNLSPlusMatrix A) (i j : Fin n) :
    0 ≤ nnlsLCPMatrix A i j :=
  Papers.arxiv_2203_03808.nnlsLCPMatrix_nonneg hA.nonneg i j

/-- Under `IsNNLSPlusMatrix A`, every diagonal entry of `nnlsLCPMatrix A` equals `1`. -/
theorem IsNNLSPlusMatrix.nnlsLCPMatrix_diag_eq_one {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : IsNNLSPlusMatrix A) (i : Fin n) :
    nnlsLCPMatrix A i i = 1 := by
  rw [nnlsLCPMatrix_apply, real_inner_self_eq_norm_sq, ← colNormSq_def]
  exact inv_mul_cancel₀ (hA.colNormSq_pos i).ne'

/-- Under `IsNNLSPlusMatrix A`, every diagonal entry of `nnlsLCPMatrix A` is strictly positive. -/
theorem IsNNLSPlusMatrix.nnlsLCPMatrix_diag_pos {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : IsNNLSPlusMatrix A) (i : Fin n) :
    0 < nnlsLCPMatrix A i i := by
  rw [hA.nnlsLCPMatrix_diag_eq_one i]
  exact one_pos

/-- Preconditioned linear complementarity vector `q = -Λ⁻¹ 1` with coordinates
`q_i = -‖A_{:i}‖_2^{-2}` for the scaled NNLS+ problem. -/
noncomputable def nnlsLCPVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : Fin n → ℝ :=
  fun i ↦ -(colNormSq A i)⁻¹

lemma nnlsLCPVec_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    nnlsLCPVec A = fun i ↦ -(colNormSq A i)⁻¹ := rfl

@[simp, grind =]
lemma nnlsLCPVec_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin n) :
    nnlsLCPVec A i = -(colNormSq A i)⁻¹ := rfl

/-- Preconditioned linear complementarity vector `q_c = -Λ⁻¹ c` with coordinates
`(q_c)_i = -‖A_{:i}‖_2^{-2} c_i` for the unscaled quadratic NNLS objective `quadNNLSObj A c`. -/
noncomputable def nnlsQuadLCPVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin n)) : Fin n → ℝ :=
  fun i ↦ -(colNormSq A i)⁻¹ * c i

lemma nnlsQuadLCPVec_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin n)) :
    nnlsQuadLCPVec A c = fun i ↦ -(colNormSq A i)⁻¹ * c i := rfl

@[simp, grind =]
lemma nnlsQuadLCPVec_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    nnlsQuadLCPVec A c i = -(colNormSq A i)⁻¹ * c i := rfl

/-- Specializing `nnlsQuadLCPVec A` to `onesVec n` recovers `nnlsLCPVec A`. -/
@[simp]
theorem nnlsQuadLCPVec_onesVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    nnlsQuadLCPVec A (onesVec n) = nnlsLCPVec A := by
  ext i
  simp [nnlsQuadLCPVec_apply, nnlsLCPVec_apply]

private lemma single_apply {n : ℕ} (j k : Fin n) (c : ℝ) :
    (EuclideanSpace.single j c).ofLp k = if k = j then c else 0 := by
  simp [EuclideanSpace.single]

private lemma nnlsLCPMatrix_mulVec_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    (nnlsLCPMatrix A *ᵥ x.ofLp) j = (colNormSq A j)⁻¹ * ⟪colVec A j, A.toEuclideanLin x⟫_ℝ := by
  rw [Matrix.mulVec, dotProduct, toEuclideanLin_eq_sum_smul_colVec, inner_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [nnlsLCPMatrix_apply, real_inner_smul_right]
  ring

private lemma nnlsLCPMatrix_mulVec_add_nnlsLCPVec_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    (nnlsLCPMatrix A *ᵥ x.ofLp + nnlsLCPVec A) j =
      (colNormSq A j)⁻¹ * scaledGrad A x j := by
  rw [Pi.add_apply, nnlsLCPMatrix_mulVec_apply, nnlsLCPVec_apply, scaledGrad_apply]
  ring

private lemma nnlsLCPMatrix_mulVec_add_nnlsQuadLCPVec_apply {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (c x : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    (nnlsLCPMatrix A *ᵥ x.ofLp + nnlsQuadLCPVec A c) j =
      (colNormSq A j)⁻¹ * (⟪colVec A j, A.toEuclideanLin x⟫_ℝ - c j) := by
  rw [Pi.add_apply, nnlsLCPMatrix_mulVec_apply, nnlsQuadLCPVec_apply]
  ring

/-- Euclidean projection `Π_{ℝ_+^n}(x) = (max(0, x_1), ..., max(0, x_n))` onto the nonnegative
orthant `nonnegOrthantSet n`. -/
noncomputable def projNonneg {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun j ↦ max 0 (x j))

lemma projNonneg_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    projNonneg x = WithLp.toLp 2 (fun j ↦ max 0 (x j)) := rfl

@[simp, grind =]
lemma projNonneg_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    projNonneg x j = max 0 (x j) := rfl

/-- `projNonneg x` always belongs to `nonnegOrthantSet n`. -/
theorem projNonneg_mem_nonnegOrthantSet {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    projNonneg x ∈ nonnegOrthantSet n :=
  fun j ↦ le_max_left 0 (x j)

/-- Fixed-point characterization `projNonneg x = x ↔ x ∈ nonnegOrthantSet n`. -/
@[simp]
theorem projNonneg_eq_self_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    projNonneg x = x ↔ x ∈ nonnegOrthantSet n := by
  rw [mem_nonnegOrthantSet_iff]
  refine ⟨fun h j ↦ by rw [← h]; exact le_max_left 0 (x j), fun hx ↦ ?_⟩
  ext j
  exact max_eq_right (hx j)

private lemma coord_sub_max_zero_mul_nonpos {a b : ℝ} (hb : 0 ≤ b) :
    (a - max 0 a) * (b - max 0 a) ≤ 0 := by
  rcases le_total 0 a with ha | ha
  · rw [max_eq_right ha, sub_self, zero_mul]
  · rw [max_eq_left ha, sub_zero, sub_zero]
    exact mul_nonpos_of_nonpos_of_nonneg ha hb

/-- First-order variational inequality for Euclidean projection onto `nonnegOrthantSet n`:
`⟪x - projNonneg x, u - projNonneg x⟫_ℝ ≤ 0` for every `u ∈ nonnegOrthantSet n`. -/
theorem inner_sub_projNonneg_nonpos {n : ℕ} (x : EuclideanSpace ℝ (Fin n))
    {u : EuclideanSpace ℝ (Fin n)} (hu : u ∈ nonnegOrthantSet n) :
    ⟪x - projNonneg x, u - projNonneg x⟫_ℝ ≤ 0 := by
  rw [PiLp.inner_apply]
  refine Finset.sum_nonpos fun j _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, WithLp.ofLp_sub, Pi.sub_apply, projNonneg_apply]
  rw [mul_comm]
  exact coord_sub_max_zero_mul_nonpos (hu j)

/-- Metric projection optimality of `projNonneg x`: for every `u ∈ nonnegOrthantSet n`,
`‖x - projNonneg x‖ ≤ ‖x - u‖`. -/
theorem norm_sub_projNonneg_le {n : ℕ} (x : EuclideanSpace ℝ (Fin n))
    {u : EuclideanSpace ℝ (Fin n)} (hu : u ∈ nonnegOrthantSet n) :
    ‖x - projNonneg x‖ ≤ ‖x - u‖ := by
  have hdecomp : x - u = (x - projNonneg x) - (u - projNonneg x) := by abel
  have hexp := norm_sub_sq_real (x - projNonneg x) (u - projNonneg x)
  rw [← hdecomp] at hexp
  have hsq : ‖x - projNonneg x‖ ^ 2 ≤ ‖x - u‖ ^ 2 := by
    linarith [inner_sub_projNonneg_nonpos x hu, sq_nonneg ‖u - projNonneg x‖]
  exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le
    ((Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (norm_nonneg _)))

/-- Variational characterization of `projNonneg x` on `nonnegOrthantSet n`. -/
theorem eq_projNonneg_iff_inner {n : ℕ} {x p : EuclideanSpace ℝ (Fin n)} :
    p = projNonneg x ↔
      p ∈ nonnegOrthantSet n ∧ ∀ u ∈ nonnegOrthantSet n, ⟪x - p, u - p⟫_ℝ ≤ 0 := by
  refine ⟨fun hp ↦ ?_, fun ⟨hp_mem, hp_vi⟩ ↦ ?_⟩
  · subst hp
    exact ⟨projNonneg_mem_nonnegOrthantSet x, fun _ hu ↦ inner_sub_projNonneg_nonpos x hu⟩
  · have h1 := hp_vi (projNonneg x) (projNonneg_mem_nonnegOrthantSet x)
    have h2 := inner_sub_projNonneg_nonpos x hp_mem
    have hsum : ‖p - projNonneg x‖ ^ 2 ≤ 0 := by
      rw [← real_inner_self_eq_norm_sq]
      have hid : ⟪p - projNonneg x, p - projNonneg x⟫_ℝ =
          ⟪x - p, projNonneg x - p⟫_ℝ + ⟪x - projNonneg x, p - projNonneg x⟫_ℝ := by
        simp only [inner_sub_left, inner_sub_right]
        ring
      linarith
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm hsum (sq_nonneg _))))

/-- Unique Euclidean metric-projection characterization of `projNonneg x` on
`nonnegOrthantSet n`. -/
theorem eq_projNonneg_iff_norm_le {n : ℕ} {x p : EuclideanSpace ℝ (Fin n)} :
    p = projNonneg x ↔
      p ∈ nonnegOrthantSet n ∧ ∀ u ∈ nonnegOrthantSet n, ‖x - p‖ ≤ ‖x - u‖ := by
  refine ⟨fun hp ↦ ?_, fun ⟨hp_mem, hp_min⟩ ↦ ?_⟩
  · subst hp
    exact ⟨projNonneg_mem_nonnegOrthantSet x, fun _ hu ↦ norm_sub_projNonneg_le x hu⟩
  · have hle : ‖x - p‖ ^ 2 ≤ ‖x - projNonneg x‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hp_min (projNonneg x) (projNonneg_mem_nonnegOrthantSet x)) 2
    have hdecomp : x - p = (x - projNonneg x) - (p - projNonneg x) := by abel
    rw [hdecomp, norm_sub_sq_real] at hle
    have hvi := inner_sub_projNonneg_nonpos x hp_mem
    have hsq0 : ‖p - projNonneg x‖ ^ 2 ≤ 0 := by linarith
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm hsq0 (sq_nonneg _))))

/-- Preconditioned natural map
`R(x) = x - Π_{ℝ_+^n}(x - Λ⁻¹ ∇f(x))` for the scaled NNLS+ problem. -/
noncomputable def naturalMap {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  x - projNonneg (x - WithLp.toLp 2 (fun j ↦ (colNormSq A j)⁻¹ * scaledGrad A x j))

lemma naturalMap_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    naturalMap A x =
      x - projNonneg (x - WithLp.toLp 2 (fun j ↦ (colNormSq A j)⁻¹ * scaledGrad A x j)) := rfl

/-- Coordinatewise $\min$ formula `(naturalMap A x) j = min (x j) ((colNormSq A j)⁻¹ * ∇_j f(x))`.
-/
@[simp, grind =]
theorem naturalMap_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    (naturalMap A x) j = min (x j) ((colNormSq A j)⁻¹ * scaledGrad A x j) := by
  rw [naturalMap_def, WithLp.ofLp_sub, Pi.sub_apply, projNonneg_apply, WithLp.ofLp_sub,
    Pi.sub_apply]
  change x j - max 0 (x j - (colNormSq A j)⁻¹ * scaledGrad A x j) =
    min (x j) ((colNormSq A j)⁻¹ * scaledGrad A x j)
  rcases le_total (x j) ((colNormSq A j)⁻¹ * scaledGrad A x j) with hle | hge
  · rw [min_eq_left hle, max_eq_left (sub_nonpos.mpr hle), sub_zero]
  · rw [min_eq_right hge, max_eq_right (sub_nonneg.mpr hge), sub_sub_cancel]

/-- Bridge identifying `(naturalMap A x).ofLp` with the linear complementarity natural residual
vector `Complementarity.natResidualVec` for `(nnlsLCPMatrix A, nnlsLCPVec A)`. -/
theorem naturalMap_ofLp_eq_natResidualVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (naturalMap A x).ofLp =
      Complementarity.natResidualVec (fun v ↦ nnlsLCPMatrix A *ᵥ v + nnlsLCPVec A) x.ofLp := by
  ext j
  rw [naturalMap_apply, Complementarity.natResidualVec_apply,
    nnlsLCPMatrix_mulVec_add_nnlsLCPVec_apply]

/-- At the origin `0`, `(naturalMap A 0) j = -(colNormSq A j)⁻¹`. -/
theorem naturalMap_zero_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) :
    (naturalMap A 0) j = -(colNormSq A j)⁻¹ := by
  rw [naturalMap_apply, scaledGrad_apply, map_zero, inner_zero_right, zero_sub, mul_neg_one]
  change min (0 : ℝ) (-(colNormSq A j)⁻¹) = -(colNormSq A j)⁻¹
  exact min_eq_right (neg_nonpos.mpr (inv_nonneg.mpr (colNormSq_nonneg A j)))

private noncomputable def lambdaEmbed {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun j ↦ Real.sqrt (colNormSq A j) * u j)

private lemma norm_lambdaEmbed {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin n)) :
    ‖lambdaEmbed A u‖ = lambdaNorm A u := by
  have hsq : ‖lambdaEmbed A u‖ ^ 2 = lambdaNormSq A u := by
    rw [PiLp.norm_sq_eq_of_L2, lambdaNormSq_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs]
    change (Real.sqrt (colNormSq A j) * u j) ^ 2 = colNormSq A j * (u j) ^ 2
    rw [mul_pow, Real.sq_sqrt (colNormSq_nonneg A j)]
  rw [lambdaNorm_def, ← hsq, Real.sqrt_sq (norm_nonneg _)]

private lemma lambdaEmbed_add {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) :
    lambdaEmbed A (u + v) = lambdaEmbed A u + lambdaEmbed A v := by
  ext j
  simp [lambdaEmbed, mul_add]

private lemma lambdaEmbed_sub {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) :
    lambdaEmbed A (u - v) = lambdaEmbed A u - lambdaEmbed A v := by
  ext j
  simp [lambdaEmbed, mul_sub]

private lemma inner_lambdaEmbed {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪lambdaEmbed A u, lambdaEmbed A v⟫_ℝ = ∑ j, colNormSq A j * u j * v j := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial]
  change (Real.sqrt (colNormSq A j) * v j) * (Real.sqrt (colNormSq A j) * u j) =
    colNormSq A j * u j * v j
  calc (Real.sqrt (colNormSq A j) * v j) * (Real.sqrt (colNormSq A j) * u j)
      = (Real.sqrt (colNormSq A j)) ^ 2 * u j * v j := by ring
    _ = colNormSq A j * u j * v j := by rw [Real.sq_sqrt (colNormSq_nonneg A j)]

private lemma continuous_lambdaNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Continuous (lambdaNorm A) := by
  have hfun : lambdaNorm A = fun u ↦ ‖lambdaEmbed A u‖ := funext fun u ↦ (norm_lambdaEmbed A u).symm
  rw [hfun]
  refine Continuous.norm ?_
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦
    continuous_const.mul (PiLp.continuous_apply 2 _ j))

/-- Bridge identifying `lambdaNorm A x` with
`Complementarity.diagWeightedNorm (colNormSq A) x.ofLp`. -/
theorem lambdaNorm_eq_diagWeightedNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    lambdaNorm A x = Complementarity.diagWeightedNorm (colNormSq A) x.ofLp := by
  rw [lambdaNorm_def, lambdaNormSq_def, Complementarity.diagWeightedNorm_def]

/-- Triangle inequality for the `Λ`-seminorm `lambdaNorm A`. -/
theorem lambdaNorm_add_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) :
    lambdaNorm A (u + v) ≤ lambdaNorm A u + lambdaNorm A v := by
  rw [← norm_lambdaEmbed, ← norm_lambdaEmbed, ← norm_lambdaEmbed, lambdaEmbed_add]
  exact norm_add_le _ _

/-- Reverse triangle inequality `lambdaNorm A u - lambdaNorm A v ≤ lambdaNorm A (u - v)`. -/
theorem sub_le_lambdaNorm_sub {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) :
    lambdaNorm A u - lambdaNorm A v ≤ lambdaNorm A (u - v) := by
  rw [← norm_lambdaEmbed, ← norm_lambdaEmbed, ← norm_lambdaEmbed, lambdaEmbed_sub]
  exact norm_sub_norm_le _ _

/-- Under `IsNNLSPlusMatrix A`, `lambdaNorm A x = 0` if and only if `x = 0`. -/
theorem IsNNLSPlusMatrix.lambdaNorm_eq_zero_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : IsNNLSPlusMatrix A) {x : EuclideanSpace ℝ (Fin n)} :
    lambdaNorm A x = 0 ↔ x = 0 := by
  rw [lambdaNorm_eq_diagWeightedNorm,
    Complementarity.diagWeightedNorm_eq_zero_iff (fun j ↦ hA.colNormSq_pos j)]
  exact ⟨fun h ↦ WithLp.ofLp_injective 2 h, fun h ↦ congrArg (WithLp.ofLp) h⟩

/-- Natural residual `r(x) = ‖R(x)‖_Λ` measuring optimality of `x` in the `Λ`-weighted norm. -/
noncomputable def naturalResidual {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  lambdaNorm A (naturalMap A x)

lemma naturalResidual_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    naturalResidual A x = lambdaNorm A (naturalMap A x) := rfl

/-- Nonnegativity of `naturalResidual A x`. -/
theorem naturalResidual_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ naturalResidual A x :=
  lambdaNorm_nonneg A (naturalMap A x)

/-- Squaring `naturalResidual A x` yields `lambdaNormSq A (naturalMap A x)`. -/
theorem sq_naturalResidual {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (naturalResidual A x) ^ 2 = lambdaNormSq A (naturalMap A x) :=
  sq_lambdaNorm A (naturalMap A x)

/-- Bridge identifying `naturalResidual A x` with the `colNormSq A`-weighted norm of
`Complementarity.natResidualVec` for `(nnlsLCPMatrix A, nnlsLCPVec A)`. -/
theorem naturalResidual_eq_diagWeightedNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    naturalResidual A x =
      Complementarity.diagWeightedNorm (colNormSq A)
        (Complementarity.natResidualVec (fun v ↦ nnlsLCPMatrix A *ᵥ v + nnlsLCPVec A) x.ofLp) := by
  rw [naturalResidual_def, lambdaNorm_eq_diagWeightedNorm, naturalMap_ofLp_eq_natResidualVec]

/-- Closed-form value of the natural residual at the origin:
`naturalResidual A 0 = √(∑ j, (colNormSq A j)⁻¹)`. -/
theorem naturalResidual_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    naturalResidual A 0 = Real.sqrt (∑ j, (colNormSq A j)⁻¹) := by
  rw [naturalResidual_def, lambdaNorm_def, lambdaNormSq_def]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [naturalMap_zero_apply]
  by_cases h0 : colNormSq A j = 0
  · simp [h0]
  · field_simp [h0]

/-- When `n > 0` (`[NeZero n]`) and `IsNNLSPlusMatrix A`, `0 < naturalResidual A 0`. -/
theorem naturalResidual_zero_pos {m n : ℕ} [NeZero n] {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : IsNNLSPlusMatrix A) :
    0 < naturalResidual A 0 := by
  rw [naturalResidual_zero]
  exact Real.sqrt_pos.mpr
    (Finset.sum_pos (fun j _ ↦ inv_pos.mpr (hA.colNormSq_pos j)) Finset.univ_nonempty)

end LCPDataAndNaturalResidual

/-! ### Complementarity equivalence and literal scaling counterexample -/

section LCPConnectionAndCounterexample

/-- Karush–Kuhn–Tucker complementarity characterization of `IsScaledNNLSOpt A x`: primal
nonnegativity `x ∈ nonnegOrthantSet n`, dual nonnegativity `∀ j, 0 ≤ scaledGrad A x j`, and
orthogonality `⟪scaledGrad A x, x⟫_ℝ = 0`. -/
theorem isScaledNNLSOpt_iff_kkt {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {x : EuclideanSpace ℝ (Fin n)} :
    IsScaledNNLSOpt A x ↔
      x ∈ nonnegOrthantSet n ∧ (∀ j, 0 ≤ scaledGrad A x j) ∧ ⟪scaledGrad A x, x⟫_ℝ = 0 := by
  refine ⟨fun hx ↦ ⟨hx.1, hx.scaledGrad_nonneg, ?_⟩, fun ⟨hx_nn, hgrad_nn, horth⟩ ↦ ?_⟩
  · rw [real_inner_comm]
    exact hx.inner_scaledGrad_eq_zero
  · rw [isScaledNNLSOpt_iff,
      scaledObj_min_iff_inner_scaledGrad_nonneg A (convex_nonnegOrthantSet n) hx_nn]
    refine ⟨hx_nn, fun u hu ↦ ?_⟩
    rw [inner_sub_right, horth, sub_zero, PiLp.inner_apply]
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hu j) (hgrad_nn j)

/-- Equivalence between scaled NNLS+ optimality `IsScaledNNLSOpt A x` and the preconditioned
linear complementarity problem `Complementarity.IsLCPSolution (nnlsLCPMatrix A) (nnlsLCPVec A)`
under `IsNNLSPlusMatrix A`. -/
theorem isScaledNNLSOpt_iff_isLCPSolution {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : IsNNLSPlusMatrix A) {x : EuclideanSpace ℝ (Fin n)} :
    IsScaledNNLSOpt A x ↔
      Complementarity.IsLCPSolution (nnlsLCPMatrix A) (nnlsLCPVec A) x.ofLp := by
  rw [isScaledNNLSOpt_iff_kkt, Complementarity.isLCPSolution_iff, mem_nonnegOrthantSet_iff]
  have hpos : ∀ j, 0 < (colNormSq A j)⁻¹ := fun j ↦ inv_pos.mpr (hA.colNormSq_pos j)
  refine and_congr_right fun hx_nn ↦
    ⟨fun ⟨hgrad, horth⟩ ↦ ⟨fun j ↦ ?_, fun j ↦ ?_⟩, fun ⟨hw, hcomp⟩ ↦ ⟨fun j ↦ ?_, ?_⟩⟩
  · rw [nnlsLCPMatrix_mulVec_add_nnlsLCPVec_apply]
    exact mul_nonneg (hpos j).le (hgrad j)
  · rw [nnlsLCPMatrix_mulVec_add_nnlsLCPVec_apply]
    have hsum : ∑ k : Fin n, x k * scaledGrad A x k = 0 := by
      simpa [PiLp.inner_apply] using horth
    have hxj : x j * scaledGrad A x j = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
        mul_nonneg (hx_nn k) (hgrad k)).mp hsum j (Finset.mem_univ j)
    calc x j * ((colNormSq A j)⁻¹ * scaledGrad A x j)
        = (colNormSq A j)⁻¹ * (x j * scaledGrad A x j) := by ring
      _ = 0 := by rw [hxj, mul_zero]
  · have hj := hw j
    rwa [nnlsLCPMatrix_mulVec_add_nnlsLCPVec_apply, mul_nonneg_iff_of_pos_left (hpos j)] at hj
  · rw [PiLp.inner_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial]
    have hj := hcomp j
    rw [nnlsLCPMatrix_mulVec_add_nnlsLCPVec_apply] at hj
    rcases mul_eq_zero.mp hj with hxj | hgj
    · rw [hxj, zero_mul]
    · rw [(mul_eq_zero.mp hgj).resolve_left (hpos j).ne', mul_zero]

/-- Set-membership form of `isScaledNNLSOpt_iff_isLCPSolution` for
`Complementarity.lcpSolutionSet`. -/
theorem mem_lcpSolutionSet_nnls_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : IsNNLSPlusMatrix A) {x : EuclideanSpace ℝ (Fin n)} :
    x.ofLp ∈ Complementarity.lcpSolutionSet (nnlsLCPMatrix A) (nnlsLCPVec A) ↔
      IsScaledNNLSOpt A x := by
  rw [Complementarity.mem_lcpSolutionSet_iff, isScaledNNLSOpt_iff_isLCPSolution hA]

private lemma quadNNLSObj_sub_quadNNLSObj {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (c x u : EuclideanSpace ℝ (Fin n)) :
    quadNNLSObj A c u - quadNNLSObj A c x =
      ⟪Aᵀ.toEuclideanLin (A.toEuclideanLin x) - c, u - x⟫_ℝ +
        (1 / 2 : ℝ) * ‖A.toEuclideanLin (u - x)‖ ^ 2 := by
  have hu : A.toEuclideanLin u = A.toEuclideanLin x + A.toEuclideanLin (u - x) := by
    rw [← map_add, add_sub_cancel]
  have hinner : ⟪A.toEuclideanLin x, A.toEuclideanLin (u - x)⟫_ℝ =
      ⟪Aᵀ.toEuclideanLin (A.toEuclideanLin x), u - x⟫_ℝ := by
    rw [real_inner_comm, inner_toEuclideanLin_eq_inner_transpose, real_inner_comm]
  rw [quadNNLSObj_def, quadNNLSObj_def, hu, norm_add_sq_real, hinner, inner_sub_left,
    inner_sub_right c]
  ring

private lemma quadNNLSObj_min_iff_inner_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin n)) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ nonnegOrthantSet n) :
    (∀ u ∈ nonnegOrthantSet n, quadNNLSObj A c x ≤ quadNNLSObj A c u) ↔
      ∀ u ∈ nonnegOrthantSet n,
        0 ≤ ⟪Aᵀ.toEuclideanLin (A.toEuclideanLin x) - c, u - x⟫_ℝ := by
  let g : EuclideanSpace ℝ (Fin n) := Aᵀ.toEuclideanLin (A.toEuclideanLin x) - c
  refine ⟨fun hmin u hu ↦ ?_, fun hfo u hu ↦ ?_⟩
  · by_contra hlt
    push Not at hlt
    let s : ℝ := ⟪g, u - x⟫_ℝ
    let L : ℝ := ‖A.toEuclideanLin (u - x)‖ ^ 2
    let t : ℝ := min (1 / 2) (-s / (L + 1))
    have hL_pos : 0 < L + 1 := by dsimp [L]; positivity
    have ht_pos : 0 < t := lt_min (by norm_num) (div_pos (neg_pos.mpr hlt) hL_pos)
    have ht_le : t ≤ 1 / 2 := min_le_left _ _
    let z : EuclideanSpace ℝ (Fin n) := (1 - t) • x + t • u
    have hz_mem : z ∈ nonnegOrthantSet n :=
      convex_nonnegOrthantSet n hx hu (by linarith) ht_pos.le (by ring)
    have hz_sub : z - x = t • (u - x) := by dsimp only [z]; module
    have hexp := quadNNLSObj_sub_quadNNLSObj A c x z
    rw [hz_sub, real_inner_smul_right, map_smul, norm_smul, Real.norm_of_nonneg ht_pos.le,
      mul_pow] at hexp
    have htL : t * (L + 1) ≤ -s := (le_div_iff₀ hL_pos).mp (min_le_right _ _)
    have hL_nn : 0 ≤ L := sq_nonneg _
    have hmin_z : quadNNLSObj A c x ≤ quadNNLSObj A c z := hmin z hz_mem
    nlinarith
  · have hnn : 0 ≤ (1 / 2 : ℝ) * ‖A.toEuclideanLin (u - x)‖ ^ 2 := by positivity
    linarith [quadNNLSObj_sub_quadNNLSObj A c x u, hfo u hu]

/-- Equivalence between minimizing the unscaled quadratic objective `quadNNLSObj A c` over
`nonnegOrthantSet n` and solving the preconditioned linear complementarity problem
`Complementarity.IsLCPSolution (nnlsLCPMatrix A) (nnlsQuadLCPVec A c)` under `IsNNLSPlusMatrix A`.
-/
theorem quadNNLSObj_min_iff_isLCPSolution {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : IsNNLSPlusMatrix A) (c : EuclideanSpace ℝ (Fin n))
    {x : EuclideanSpace ℝ (Fin n)} :
    (x ∈ nonnegOrthantSet n ∧
      ∀ u ∈ nonnegOrthantSet n, quadNNLSObj A c x ≤ quadNNLSObj A c u) ↔
    Complementarity.IsLCPSolution (nnlsLCPMatrix A) (nnlsQuadLCPVec A c) x.ofLp := by
  let g : EuclideanSpace ℝ (Fin n) := Aᵀ.toEuclideanLin (A.toEuclideanLin x) - c
  have hg_apply (j : Fin n) : g j = ⟪colVec A j, A.toEuclideanLin x⟫_ℝ - c j := by
    rw [WithLp.ofLp_sub, Pi.sub_apply, transpose_toEuclideanLin_apply]
  have hpos : ∀ j, 0 < (colNormSq A j)⁻¹ := fun j ↦ inv_pos.mpr (hA.colNormSq_pos j)
  rw [Complementarity.isLCPSolution_iff]
  refine ⟨fun ⟨hx_nn, hmin⟩ ↦ ?_, fun ⟨hx_nn, hw, hcomp⟩ ↦ ?_⟩
  · have hfo := (quadNNLSObj_min_iff_inner_nonneg A c hx_nn).mp hmin
    have hg_nn (j : Fin n) : 0 ≤ g j := by
      let u : EuclideanSpace ℝ (Fin n) := x + EuclideanSpace.single j (1 : ℝ)
      have hu : u ∈ nonnegOrthantSet n := fun k ↦ by
        simp only [u, WithLp.ofLp_add, Pi.add_apply, single_apply]
        split_ifs <;> linarith [hx_nn k]
      have hfo_u := hfo u hu
      have hsub_u : u - x = EuclideanSpace.single j (1 : ℝ) := add_sub_cancel_left x _
      rw [hsub_u, EuclideanSpace.inner_single_right] at hfo_u
      simp only [conj_trivial, one_mul] at hfo_u
      exact hfo_u
    have horth : ⟪g, x⟫_ℝ = 0 := by
      have h0 := hfo 0 (zero_mem_nonnegOrthantSet n)
      rw [zero_sub, inner_neg_right] at h0
      have h2x : (2 : ℝ) • x ∈ nonnegOrthantSet n := fun k ↦ by
        simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
        linarith [hx_nn k]
      have h2 := hfo ((2 : ℝ) • x) h2x
      rw [show (2 : ℝ) • x - x = x by module] at h2
      linarith
    have hsum : ∑ k : Fin n, x k * g k = 0 := by simpa [PiLp.inner_apply] using horth
    refine ⟨hx_nn, fun j ↦ ?_, fun j ↦ ?_⟩
    · rw [nnlsLCPMatrix_mulVec_add_nnlsQuadLCPVec_apply, ← hg_apply]
      exact mul_nonneg (hpos j).le (hg_nn j)
    · rw [nnlsLCPMatrix_mulVec_add_nnlsQuadLCPVec_apply, ← hg_apply]
      have hxj : x j * g j = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
          mul_nonneg (hx_nn k) (hg_nn k)).mp hsum j (Finset.mem_univ j)
      calc x j * ((colNormSq A j)⁻¹ * g j)
          = (colNormSq A j)⁻¹ * (x j * g j) := by ring
        _ = 0 := by rw [hxj, mul_zero]
  · have hx_mem : x ∈ nonnegOrthantSet n := hx_nn
    refine ⟨hx_mem, (quadNNLSObj_min_iff_inner_nonneg A c hx_mem).mpr fun u hu ↦ ?_⟩
    have hg_nn (j : Fin n) : 0 ≤ g j := by
      have hj := hw j
      rwa [nnlsLCPMatrix_mulVec_add_nnlsQuadLCPVec_apply, ← hg_apply,
        mul_nonneg_iff_of_pos_left (hpos j)] at hj
    have horth : ⟪g, x⟫_ℝ = 0 := by
      rw [PiLp.inner_apply]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp only [RCLike.inner_apply, conj_trivial]
      have hj := hcomp j
      rw [nnlsLCPMatrix_mulVec_add_nnlsQuadLCPVec_apply, ← hg_apply] at hj
      rcases mul_eq_zero.mp hj with hxj | hgj
      · rw [hxj, zero_mul]
      · rw [(mul_eq_zero.mp hgj).resolve_left (hpos j).ne', mul_zero]
    change 0 ≤ ⟪g, u - x⟫_ℝ
    rw [inner_sub_right, horth, sub_zero, PiLp.inner_apply]
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hu j) (hg_nn j)

/-- Under `IsNNLSPlusMatrix A`, `naturalMap A x = 0` if and only if `IsScaledNNLSOpt A x`. -/
theorem naturalMap_eq_zero_iff_isScaledNNLSOpt {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : IsNNLSPlusMatrix A) {x : EuclideanSpace ℝ (Fin n)} :
    naturalMap A x = 0 ↔ IsScaledNNLSOpt A x := by
  have hofLp : naturalMap A x = 0 ↔ (naturalMap A x).ofLp = 0 :=
    ⟨fun h ↦ congrArg WithLp.ofLp h, fun h ↦ WithLp.ofLp_injective 2 h⟩
  rw [hofLp, naturalMap_ofLp_eq_natResidualVec,
    Complementarity.natResidualVec_eq_zero_iff_isNCPSolution, ← Complementarity.isLCPSolution_def,
    ← isScaledNNLSOpt_iff_isLCPSolution hA]

/-- Under `IsNNLSPlusMatrix A`, `naturalResidual A x = 0` if and only if `IsScaledNNLSOpt A x`. -/
theorem naturalResidual_eq_zero_iff_isScaledNNLSOpt {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : IsNNLSPlusMatrix A) {x : EuclideanSpace ℝ (Fin n)} :
    naturalResidual A x = 0 ↔ IsScaledNNLSOpt A x := by
  rw [naturalResidual_def, hA.lambdaNorm_eq_zero_iff, naturalMap_eq_zero_iff_isScaledNNLSOpt hA]

/-- On `Fin 4`, the non-degenerate nonnegative matrix `A = 2 I_4` has `Λ = 4 I_4` and
`Aᵀ A = 4 I_4`, so `M_lit = Λ Aᵀ A = 16 I_4` satisfies the literal relation `Λ⁻¹ M_lit = Aᵀ A`
while `LCP(M_lit, -Λ⁻¹ 1)` has unique solution `(1/64, 1/64, 1/64, 1/64)` rather than the unique
scaled NNLS+ minimizer `(1/4, 1/4, 1/4, 1/4)`. -/
theorem not_isScaledNNLSOpt_iff_literal_lambdaInv_lcp :
    let A : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j ↦ if i = j then (2 : ℝ) else 0
    let M_lit : Matrix (Fin 4) (Fin 4) ℝ := lambdaDiag A * (Aᵀ * A)
    IsNondegenerateNNMatrix A ∧
      (lambdaDiag A)⁻¹ * M_lit = Aᵀ * A ∧
      IsScaledNNLSOpt A (WithLp.toLp 2 fun _ ↦ (1 / 4 : ℝ)) ∧
      ¬ Complementarity.IsLCPSolution M_lit (nnlsLCPVec A) (fun _ ↦ (1 / 4 : ℝ)) ∧
      Complementarity.IsLCPSolution M_lit (nnlsLCPVec A) (fun _ ↦ (1 / 64 : ℝ)) ∧
      ¬ IsScaledNNLSOpt A (WithLp.toLp 2 fun _ ↦ (1 / 64 : ℝ)) := by
  let A : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j ↦ if i = j then (2 : ℝ) else 0
  let M_lit : Matrix (Fin 4) (Fin 4) ℝ := lambdaDiag A * (Aᵀ * A)
  have hA_nd : IsNondegenerateNNMatrix A := by
    refine ⟨fun i j ↦ ?_, fun i ↦ ⟨i, by simp [A]⟩, fun j ↦ ⟨j, by simp [A]⟩⟩
    dsimp [A]; split_ifs <;> norm_num
  have hA : IsNNLSPlusMatrix A := hA_nd.isNNLSPlusMatrix
  have hcol (j : Fin 4) : colNormSq A j = 4 := by
    rw [colNormSq_eq_sum, Finset.sum_eq_single j]
    · simp [A]; norm_num
    · intro i _ hij; simp [A, hij]
    · intro hj; exact False.elim (hj (Finset.mem_univ j))
  have hlam : lambdaDiag A = Matrix.diagonal fun _ : Fin 4 ↦ (4 : ℝ) := by
    rw [lambdaDiag_def]; congr 1; funext j; exact hcol j
  have hAtA : Aᵀ * A = Matrix.diagonal fun _ : Fin 4 ↦ (4 : ℝ) := by
    ext i j
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · by_cases hij : i = j
      · subst hij; simp [A]; norm_num
      · simp [A, hij]
    · intro k _ hki; simp [A, hki]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  have hinv_mul : (lambdaDiag A)⁻¹ * M_lit = Aᵀ * A := by
    dsimp only [M_lit]
    rw [← Matrix.mul_assoc, hA.inv_lambdaDiag, hlam, Matrix.diagonal_mul_diagonal]
    have h1 : (Matrix.diagonal fun i : Fin 4 ↦ (colNormSq A i)⁻¹ * 4) = 1 := by
      convert Matrix.diagonal_one using 2
      ext i; rw [hcol i]; norm_num
    rw [h1, Matrix.one_mul]
  have hM_lit : M_lit = Matrix.diagonal fun _ : Fin 4 ↦ (16 : ℝ) := by
    dsimp only [M_lit]
    rw [hlam, hAtA, Matrix.diagonal_mul_diagonal]
    congr 1; funext _; norm_num
  have hgrad (x : EuclideanSpace ℝ (Fin 4)) (j : Fin 4) :
      scaledGrad A x j = 4 * x j - 1 := by
    have hAx (i : Fin 4) : (A.toEuclideanLin x) i = 2 * x i := by
      simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
      rw [Finset.sum_eq_single i]
      · simp [A]
      · intro k _ hki; simp [A, Ne.symm hki]
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
    rw [scaledGrad_apply, PiLp.inner_apply, Finset.sum_eq_single j]
    · simp only [RCLike.inner_apply, conj_trivial, colVec_apply, hAx j, A, ↓reduceIte,
        Matrix.of_apply]
      ring
    · intro i _ hij; simp [colVec_apply, A, hij]
    · intro hj; exact False.elim (hj (Finset.mem_univ j))
  have hopt_quarter : IsScaledNNLSOpt A (WithLp.toLp 2 fun _ ↦ (1 / 4 : ℝ)) := by
    rw [isScaledNNLSOpt_iff_kkt]
    refine ⟨fun _ ↦ by norm_num, fun j ↦ by rw [hgrad]; norm_num, ?_⟩
    rw [PiLp.inner_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial, hgrad]; norm_num
  have hnot_lcp_quarter :
      ¬ Complementarity.IsLCPSolution M_lit (nnlsLCPVec A) (fun _ ↦ (1 / 4 : ℝ)) := by
    intro hsol
    have h0 := (Complementarity.isLCPSolution_iff.mp hsol).2.2 0
    rw [hM_lit] at h0
    simp only [Pi.add_apply, Matrix.mulVec_diagonal, nnlsLCPVec_apply, hcol 0] at h0
    norm_num at h0
  have hlcp_64 :
      Complementarity.IsLCPSolution M_lit (nnlsLCPVec A) (fun _ ↦ (1 / 64 : ℝ)) := by
    rw [Complementarity.isLCPSolution_iff, hM_lit]
    refine ⟨fun _ ↦ by norm_num, fun i ↦ ?_, fun i ↦ ?_⟩
    · simp only [Pi.add_apply, Matrix.mulVec_diagonal, nnlsLCPVec_apply, hcol i]; norm_num
    · simp only [Pi.add_apply, Matrix.mulVec_diagonal, nnlsLCPVec_apply, hcol i]; norm_num
  have hnot_opt_64 : ¬ IsScaledNNLSOpt A (WithLp.toLp 2 fun _ ↦ (1 / 64 : ℝ)) := by
    intro hopt
    have h0 := hopt.scaledGrad_nonneg 0
    rw [hgrad] at h0; norm_num at h0
  exact ⟨hA_nd, hinv_mul, hopt_quarter, hnot_lcp_quarter, hlcp_64, hnot_opt_64⟩

end LCPConnectionAndCounterexample

/-! ### Mangasarian–Ren global error bound and sharp modulus range `0 < μ ≤ 1` -/

section ErrorBoundModulus

/-- Under `IsNNLSPlusMatrix A`, `nnlsLCPMatrix A` is an `R₀`-matrix: the homogeneous linear
complementarity problem `LCP(nnlsLCPMatrix A, 0)` has `0` as its unique solution. -/
theorem IsNNLSPlusMatrix.isR0Matrix_nnlsLCPMatrix {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : IsNNLSPlusMatrix A) :
    (nnlsLCPMatrix A).IsR0Matrix :=
  Matrix.isR0Matrix_of_nonneg_of_diag_pos hA.nnlsLCPMatrix_nonneg hA.nnlsLCPMatrix_diag_pos

/-- Under `IsNNLSPlusMatrix A`, `nnlsLCPMatrix A` is a `Q`-matrix: `LCP(nnlsLCPMatrix A, q)` admits
a solution for every `q : Fin n → ℝ`. -/
theorem IsNNLSPlusMatrix.isQMatrix_nnlsLCPMatrix {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : IsNNLSPlusMatrix A) :
    (nnlsLCPMatrix A).IsQMatrix :=
  (Matrix.isQMatrix_iff_diag_pos_of_nonneg hA.nnlsLCPMatrix_nonneg).mpr hA.nnlsLCPMatrix_diag_pos

/-- Global `Λ`-weighted natural-residual error-bound predicate for the scaled NNLS+ problem: `μ > 0`
and at every `x ∈ ℝ^n`, a `lambdaNorm A`-closest optimal solution `xStar` exists and every such
closest optimal solution satisfies `μ * ‖x - xStar‖_Λ ≤ r(x)`. -/
def IsNNLSErrorBoundConst {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (μ : ℝ) : Prop :=
  0 < μ ∧ ∀ x : EuclideanSpace ℝ (Fin n),
    (∃ xStar, IsScaledNNLSOpt A xStar ∧
      ∀ z, IsScaledNNLSOpt A z → lambdaNorm A (x - xStar) ≤ lambdaNorm A (x - z)) ∧
    ∀ xStar, IsScaledNNLSOpt A xStar →
      (∀ z, IsScaledNNLSOpt A z → lambdaNorm A (x - xStar) ≤ lambdaNorm A (x - z)) →
        μ * lambdaNorm A (x - xStar) ≤ naturalResidual A x

lemma isNNLSErrorBoundConst_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (μ : ℝ) :
    IsNNLSErrorBoundConst A μ =
      (0 < μ ∧ ∀ x : EuclideanSpace ℝ (Fin n),
        (∃ xStar, IsScaledNNLSOpt A xStar ∧
          ∀ z, IsScaledNNLSOpt A z → lambdaNorm A (x - xStar) ≤ lambdaNorm A (x - z)) ∧
        ∀ xStar, IsScaledNNLSOpt A xStar →
          (∀ z, IsScaledNNLSOpt A z → lambdaNorm A (x - xStar) ≤ lambdaNorm A (x - z)) →
            μ * lambdaNorm A (x - xStar) ≤ naturalResidual A x) := rfl

@[simp, grind =]
lemma isNNLSErrorBoundConst_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {μ : ℝ} :
    IsNNLSErrorBoundConst A μ ↔
      0 < μ ∧ ∀ x : EuclideanSpace ℝ (Fin n),
        (∃ xStar, IsScaledNNLSOpt A xStar ∧
          ∀ z, IsScaledNNLSOpt A z → lambdaNorm A (x - xStar) ≤ lambdaNorm A (x - z)) ∧
        ∀ xStar, IsScaledNNLSOpt A xStar →
          (∀ z, IsScaledNNLSOpt A z → lambdaNorm A (x - xStar) ≤ lambdaNorm A (x - z)) →
            μ * lambdaNorm A (x - xStar) ≤ naturalResidual A x := Iff.rfl

/-- Positivity of any valid NNLS+ error-bound constant `μ`. -/
theorem IsNNLSErrorBoundConst.pos {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {μ : ℝ}
    (hμ : IsNNLSErrorBoundConst A μ) : 0 < μ :=
  hμ.1

/-- Existence of a `lambdaNorm A`-closest optimal solution to any `x` under
`IsNNLSErrorBoundConst A μ`. -/
theorem IsNNLSErrorBoundConst.exists_closest {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {μ : ℝ}
    (hμ : IsNNLSErrorBoundConst A μ) (x : EuclideanSpace ℝ (Fin n)) :
    ∃ xStar, IsScaledNNLSOpt A xStar ∧
      ∀ z, IsScaledNNLSOpt A z → lambdaNorm A (x - xStar) ≤ lambdaNorm A (x - z) :=
  (hμ.2 x).1

/-- Error bound `μ * lambdaNorm A (x - xStar) ≤ naturalResidual A x` for any `lambdaNorm A`-closest
optimal solution `xStar`. -/
theorem IsNNLSErrorBoundConst.bound {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {μ : ℝ}
    (hμ : IsNNLSErrorBoundConst A μ) {x xStar : EuclideanSpace ℝ (Fin n)}
    (hxStar : IsScaledNNLSOpt A xStar)
    (hmin : ∀ z, IsScaledNNLSOpt A z → lambdaNorm A (x - xStar) ≤ lambdaNorm A (x - z)) :
    μ * lambdaNorm A (x - xStar) ≤ naturalResidual A x :=
  (hμ.2 x).2 xStar hxStar hmin

/-- Every `x` admits an optimal solution `xStar` satisfying
`μ * lambdaNorm A (x - xStar) ≤ naturalResidual A x` and
`lambdaNormSq A (x - xStar) ≤ (naturalResidual A x) ^ 2 / μ ^ 2`. -/
theorem IsNNLSErrorBoundConst.exists_isScaledNNLSOpt_bound {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {μ : ℝ} (hμ : IsNNLSErrorBoundConst A μ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∃ xStar, IsScaledNNLSOpt A xStar ∧
      μ * lambdaNorm A (x - xStar) ≤ naturalResidual A x ∧
      lambdaNormSq A (x - xStar) ≤ (naturalResidual A x) ^ 2 / μ ^ 2 := by
  obtain ⟨xStar, hxStar, hmin⟩ := hμ.exists_closest x
  have hb := hμ.bound hxStar hmin
  have hsq : μ ^ 2 * lambdaNormSq A (x - xStar) ≤ (naturalResidual A x) ^ 2 := by
    have hpow := pow_le_pow_left₀ (mul_nonneg hμ.pos.le (lambdaNorm_nonneg A _)) hb 2
    rwa [mul_pow, sq_lambdaNorm] at hpow
  refine ⟨xStar, hxStar, hb, (le_div_iff₀ (sq_pos_of_pos hμ.pos)).mpr ?_⟩
  linarith

/-- Every NNLS+ matrix `A` admits a global `Λ`-weighted natural-residual error-bound constant
`μ > 0`. -/
theorem exists_isNNLSErrorBoundConst {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : IsNNLSPlusMatrix A) :
    ∃ μ, IsNNLSErrorBoundConst A μ := by
  obtain ⟨μ, hμ_pos, hμ⟩ :=
    Complementarity.exists_mangasarian_ren_diagWeighted_of_nonneg_of_diag_pos
      (d := colNormSq A) (fun j ↦ hA.colNormSq_pos j)
      hA.nnlsLCPMatrix_nonneg hA.nnlsLCPMatrix_diag_pos (nnlsLCPVec A)
  refine ⟨μ, hμ_pos, fun x ↦ ⟨?_, ?_⟩⟩
  · obtain ⟨vStar, hvStar_mem, hvStar_min⟩ := (hμ x.ofLp).1
    refine ⟨WithLp.toLp 2 vStar, (mem_lcpSolutionSet_nnls_iff hA).mp hvStar_mem, fun z hz ↦ ?_⟩
    simpa only [lambdaNorm_eq_diagWeightedNorm, WithLp.ofLp_sub] using
      hvStar_min z.ofLp ((mem_lcpSolutionSet_nnls_iff hA).mpr hz)
  · intro xStar hxStar hmin
    rw [naturalResidual_eq_diagWeightedNorm, lambdaNorm_eq_diagWeightedNorm]
    refine (hμ x.ofLp).2 xStar.ofLp ((mem_lcpSolutionSet_nnls_iff hA).mpr hxStar) fun w hw ↦ ?_
    have hz : IsScaledNNLSOpt A (WithLp.toLp 2 w) := (mem_lcpSolutionSet_nnls_iff hA).mp hw
    simpa only [lambdaNorm_eq_diagWeightedNorm, WithLp.ofLp_sub] using hmin (WithLp.toLp 2 w) hz

/-- Canonical global `Λ`-weighted natural-residual error-bound modulus of `A`, equal to `0` if no
error-bound constant exists. -/
noncomputable def nnlsErrorModulus {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  @dite ℝ (∃ μ, IsNNLSErrorBoundConst A μ) (Classical.propDecidable _)
    (fun h ↦ Classical.choose h) (fun _ ↦ 0)

lemma nnlsErrorModulus_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    nnlsErrorModulus A =
      @dite ℝ (∃ μ, IsNNLSErrorBoundConst A μ) (Classical.propDecidable _)
        (fun h ↦ Classical.choose h) (fun _ ↦ 0) := rfl

/-- Under `IsNNLSPlusMatrix A`, `nnlsErrorModulus A` satisfies `IsNNLSErrorBoundConst`. -/
theorem isNNLSErrorBoundConst_nnlsErrorModulus {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : IsNNLSPlusMatrix A) :
    IsNNLSErrorBoundConst A (nnlsErrorModulus A) := by
  classical
  rw [nnlsErrorModulus_def]
  split_ifs with hex
  · exact Classical.choose_spec hex
  · exact False.elim (hex (exists_isNNLSErrorBoundConst hA))

/-- Under `IsNNLSPlusMatrix A`, `0 < nnlsErrorModulus A`. -/
theorem nnlsErrorModulus_pos {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : IsNNLSPlusMatrix A) :
    0 < nnlsErrorModulus A :=
  (isNNLSErrorBoundConst_nnlsErrorModulus hA).pos

private lemma isCompact_setOf_isScaledNNLSOpt {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : IsNNLSPlusMatrix A) :
    IsCompact {z : EuclideanSpace ℝ (Fin n) | IsScaledNNLSOpt A z} := by
  obtain ⟨z₀, hz₀⟩ := exists_isScaledNNLSOpt hA
  have hcont : Continuous (scaledObj A) :=
    continuous_iff_continuousAt.mpr fun x ↦ (hasGradientAt_scaledObj A x).continuousAt
  have heq : {z : EuclideanSpace ℝ (Fin n) | IsScaledNNLSOpt A z} =
      optBox A ∩ {z | scaledObj A z ≤ scaledObj A z₀} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
    refine ⟨fun hz ↦ ⟨hz.mem_optBox hA, hz.2 z₀ hz₀.1⟩, fun ⟨hzBox, hle⟩ ↦ ?_⟩
    exact ⟨optBox_subset_nonnegOrthantSet A hzBox, fun x hx ↦ hle.trans (hz₀.2 x hx)⟩
  rw [heq]
  exact (isCompact_optBox A).of_isClosed_subset
    ((isClosed_optBox A).inter (isClosed_le hcont continuous_const)) Set.inter_subset_left

/-- Sharp upper bound `μ ≤ 1` on any global NNLS+ error-bound constant when `n > 0` (`[NeZero n]`)
and `IsNNLSPlusMatrix A`. -/
theorem IsNNLSErrorBoundConst.le_one {m n : ℕ} [NeZero n] {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : IsNNLSPlusMatrix A) {μ : ℝ} (hμ : IsNNLSErrorBoundConst A μ) :
    μ ≤ 1 := by
  by_contra hgt
  push Not at hgt
  obtain ⟨xStar, hxStar, hxStar_max⟩ :=
    (isCompact_setOf_isScaledNNLSOpt hA).exists_isMaxOn (exists_isScaledNNLSOpt hA)
      (continuous_lambdaNorm A).continuousOn
  have hxStar_ne : xStar ≠ 0 := fun h0 ↦ by
    have hneg := hxStar.scaledObj_neg hA
    rw [h0, scaledObj_zero] at hneg
    exact lt_irrefl 0 hneg
  have hnorm_pos : 0 < lambdaNorm A xStar :=
    lt_of_le_of_ne (lambdaNorm_nonneg A xStar)
      (Ne.symm (hA.lambdaNorm_eq_zero_iff.not.mpr hxStar_ne))
  let t : ℝ := 2 / (μ - 1)
  have ht_pos : 0 < t := div_pos zero_lt_two (sub_pos.mpr hgt)
  have h1t_pos : 0 < 1 + t := by linarith
  let x : EuclideanSpace ℝ (Fin n) := (1 + t) • xStar
  have hx_sub : x - xStar = t • xStar := by dsimp only [x]; module
  have hx_dist : lambdaNorm A (x - xStar) = t * lambdaNorm A xStar := by
    rw [hx_sub, lambdaNorm_smul, abs_of_pos ht_pos]
  have hx_norm : lambdaNorm A x = (1 + t) * lambdaNorm A xStar := by
    dsimp only [x]; rw [lambdaNorm_smul, abs_of_pos h1t_pos]
  have hclosest : ∀ z, IsScaledNNLSOpt A z → lambdaNorm A (x - xStar) ≤ lambdaNorm A (x - z) := by
    intro z hz
    have hz_le : lambdaNorm A z ≤ lambdaNorm A xStar := hxStar_max hz
    have hrev := sub_le_lambdaNorm_sub A x z
    rw [hx_norm] at hrev
    rw [hx_dist]
    linarith
  have hlower : μ * (t * lambdaNorm A xStar) ≤ naturalResidual A x := by
    rw [← hx_dist]
    exact hμ.bound hxStar hclosest
  have hres_le : naturalResidual A x ≤ lambdaNorm A x := by
    have hsq : lambdaNormSq A (naturalMap A x) ≤ lambdaNormSq A x := by
      rw [lambdaNormSq_def, lambdaNormSq_def]
      refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (colNormSq_nonneg A j)
      have hxj_nn : 0 ≤ x j := by
        simp only [x, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
        exact mul_nonneg h1t_pos.le (hxStar.1 j)
      have hcol_ge : 1 ≤ ⟪colVec A j, A.toEuclideanLin xStar⟫_ℝ := by
        have hgj := hxStar.scaledGrad_nonneg j; rw [scaledGrad_apply] at hgj; linarith
      have hgrad_nn : 0 ≤ (colNormSq A j)⁻¹ * scaledGrad A x j := by
        refine mul_nonneg (inv_nonneg.mpr (colNormSq_nonneg A j)) ?_
        rw [scaledGrad_apply]; dsimp only [x]; rw [map_smul, real_inner_smul_right]; nlinarith
      exact pow_le_pow_left₀ (by rw [naturalMap_apply]; exact le_min hxj_nn hgrad_nn)
        (by rw [naturalMap_apply]; exact min_le_left _ _) 2
    rw [naturalResidual_def, lambdaNorm_def, lambdaNorm_def]
    exact Real.sqrt_le_sqrt hsq
  rw [hx_norm] at hres_le
  have hmt_le : μ * t ≤ 1 + t := le_of_mul_le_mul_right
    (by linarith : (μ * t) * lambdaNorm A xStar ≤ (1 + t) * lambdaNorm A xStar) hnorm_pos
  have htwo : (μ - 1) * t = 2 := mul_div_cancel₀ 2 (sub_pos.mpr hgt).ne'
  linarith

/-- For `n > 0` (`[NeZero n]`) and `IsNNLSPlusMatrix A`, `nnlsErrorModulus A ≤ 1`. -/
theorem nnlsErrorModulus_le_one {m n : ℕ} [NeZero n] {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : IsNNLSPlusMatrix A) :
    nnlsErrorModulus A ≤ 1 :=
  (isNNLSErrorBoundConst_nnlsErrorModulus hA).le_one hA

/-- Tightness of `IsNNLSErrorBoundConst.le_one`: the `n × n` identity matrix `(1 : Matrix _ _ ℝ)`
satisfies `IsNNLSPlusMatrix` and achieves the global error-bound modulus `μ = 1`. -/
theorem isNNLSErrorBoundConst_one (n : ℕ) :
    IsNNLSPlusMatrix (1 : Matrix (Fin n) (Fin n) ℝ) ∧
      IsNNLSErrorBoundConst (1 : Matrix (Fin n) (Fin n) ℝ) 1 := by
  let I : Matrix (Fin n) (Fin n) ℝ := 1
  have hI : IsNNLSPlusMatrix I := by
    refine ⟨fun i j ↦ ?_, fun j ↦ ⟨j, by simp [I]⟩⟩
    by_cases hij : i = j <;> simp [I, hij]
  have hcol (j : Fin n) : colNormSq I j = 1 := by
    rw [colNormSq_eq_sum, Finset.sum_eq_single j]
    · simp [I]
    · intro i _ hij; simp [I, hij]
    · intro hj; exact False.elim (hj (Finset.mem_univ j))
  have hgrad (x : EuclideanSpace ℝ (Fin n)) (j : Fin n) : scaledGrad I x j = x j - 1 := by
    rw [scaledGrad_apply, PiLp.inner_apply, Finset.sum_eq_single j]
    · simp [I]
    · intro i _ hij; simp [colVec_apply, I, hij]
    · intro hj; exact False.elim (hj (Finset.mem_univ j))
  have hopt_iff (z : EuclideanSpace ℝ (Fin n)) : IsScaledNNLSOpt I z ↔ z = onesVec n := by
    rw [isScaledNNLSOpt_iff_kkt]
    refine ⟨fun ⟨hz_nn, hz_grad, hz_orth⟩ ↦ ?_, fun hz ↦ ?_⟩
    · have hsum : ∑ j : Fin n, z j * scaledGrad I z j = 0 := by
        simpa [PiLp.inner_apply] using hz_orth
      ext j
      have hzj_ge : 1 ≤ z j := by have hgj := hz_grad j; rw [hgrad] at hgj; linarith
      have hmul0 : z j * scaledGrad I z j = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
          mul_nonneg (hz_nn k) (hz_grad k)).mp hsum j (Finset.mem_univ j)
      rw [hgrad] at hmul0
      have hzj_pos : 0 < z j := by linarith
      have hsub0 : z j - 1 = 0 := (mul_eq_zero.mp hmul0).resolve_left hzj_pos.ne'
      simp only [onesVec_apply]; linarith
    · subst hz
      refine ⟨fun _ ↦ zero_le_one, fun j ↦ by rw [hgrad]; simp, ?_⟩
      rw [PiLp.inner_apply]
      exact Finset.sum_eq_zero fun j _ ↦ by
        simp only [RCLike.inner_apply, conj_trivial, hgrad, onesVec_apply, sub_self, mul_zero]
  have hmap (x : EuclideanSpace ℝ (Fin n)) : naturalMap I x = x - onesVec n := by
    ext j
    rw [naturalMap_apply, hcol, inv_one, one_mul, hgrad, WithLp.ofLp_sub, Pi.sub_apply,
      onesVec_apply]
    exact min_eq_right (by linarith)
  refine ⟨hI, one_pos, fun x ↦ ⟨⟨onesVec n, (hopt_iff _).mpr rfl, fun z hz ↦ ?_⟩, ?_⟩⟩
  · rw [(hopt_iff z).mp hz]
  · intro xStar hxStar _
    rw [(hopt_iff xStar).mp hxStar, one_mul, naturalResidual_def, hmap]

end ErrorBoundModulus

/-! ### Optimality-gap control of the natural residual and proximal post-processing -/

section ResidualToGapAndProxStep

/-- Squared natural-residual bound in terms of the scaled NNLS+ optimality gap: for any
`IsNNLSPlusMatrix A`, optimal solution `xStar`, and feasible vector `x ∈ nonnegOrthantSet n`,
`(naturalResidual A x) ^ 2 ≤ 2 * n * (scaledObj A x - scaledObj A xStar)`. -/
theorem naturalResidual_sq_le_two_mul_scaledObj_sub {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : IsNNLSPlusMatrix A) {xStar x : EuclideanSpace ℝ (Fin n)}
    (hxStar : IsScaledNNLSOpt A xStar) (hx : x ∈ nonnegOrthantSet n) :
    (naturalResidual A x) ^ 2 ≤ 2 * (n : ℝ) * (scaledObj A x - scaledObj A xStar) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [sq_naturalResidual, lambdaNormSq_def]; simp
  · have : NeZero n := ⟨hn.ne'⟩
    let rVec : EuclideanSpace ℝ (Fin n) := naturalMap A x
    obtain ⟨jStar, -, hjStar_max⟩ := Finset.exists_max_image Finset.univ
      (fun j : Fin n ↦ colNormSq A j * (rVec j) ^ 2) Finset.univ_nonempty
    have hsum_le : lambdaNormSq A rVec ≤ (n : ℝ) * (colNormSq A jStar * (rVec jStar) ^ 2) := by
      rw [lambdaNormSq_def]
      calc ∑ j : Fin n, colNormSq A j * (rVec j) ^ 2
          ≤ ∑ _ : Fin n, colNormSq A jStar * (rVec jStar) ^ 2 :=
            Finset.sum_le_sum fun j _ ↦ hjStar_max j (Finset.mem_univ j)
        _ = (n : ℝ) * (colNormSq A jStar * (rVec jStar) ^ 2) := by simp
    let xHat : EuclideanSpace ℝ (Fin n) := x - EuclideanSpace.single jStar (rVec jStar)
    have hxHat_mem : xHat ∈ nonnegOrthantSet n := fun j ↦ by
      simp only [xHat, WithLp.ofLp_sub, Pi.sub_apply, single_apply]
      split_ifs with hj
      · subst hj; dsimp only [rVec]; rw [naturalMap_apply]; exact sub_nonneg.mpr (min_le_left _ _)
      · rw [sub_zero]; exact hx j
    have hdiff : xHat - x = EuclideanSpace.single jStar (-rVec jStar) := by
      ext j
      simp only [xHat, WithLp.ofLp_sub, Pi.sub_apply, single_apply]
      split_ifs <;> ring
    have hexp := scaledObj_sub_scaledObj A x xHat
    rw [hdiff, EuclideanSpace.inner_single_right, toEuclideanLin_single, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs, ← colNormSq_def] at hexp
    have hgrad_mul : colNormSq A jStar * (rVec jStar) ^ 2 ≤
        scaledGrad A x jStar * rVec jStar := by
      have hcol_pos : 0 < colNormSq A jStar := hA.colNormSq_pos jStar
      have hr_eq : rVec jStar = min (x jStar) ((colNormSq A jStar)⁻¹ * scaledGrad A x jStar) :=
        naturalMap_apply A x jStar
      rcases le_total (x jStar) ((colNormSq A jStar)⁻¹ * scaledGrad A x jStar) with hle | hge
      · have hr_val : rVec jStar = x jStar := hr_eq.trans (min_eq_left hle)
        have hr_nn : 0 ≤ rVec jStar := hr_val ▸ hx jStar
        have h1 : colNormSq A jStar * rVec jStar ≤ scaledGrad A x jStar := by
          have hmul := mul_le_mul_of_nonneg_left (hr_val ▸ hle) hcol_pos.le
          rwa [mul_inv_cancel_left₀ hcol_pos.ne'] at hmul
        calc colNormSq A jStar * (rVec jStar) ^ 2
            = (colNormSq A jStar * rVec jStar) * rVec jStar := by ring
          _ ≤ scaledGrad A x jStar * rVec jStar := mul_le_mul_of_nonneg_right h1 hr_nn
      · have hr_val : rVec jStar = (colNormSq A jStar)⁻¹ * scaledGrad A x jStar :=
          hr_eq.trans (min_eq_right hge)
        have hg_eq : scaledGrad A x jStar = colNormSq A jStar * rVec jStar := by
          rw [hr_val, mul_inv_cancel_left₀ hcol_pos.ne']
        rw [hg_eq]
        exact le_of_eq (by ring)
    have hstep_le : colNormSq A jStar * (rVec jStar) ^ 2 ≤
        2 * (scaledObj A x - scaledObj A xHat) := by
      simp only [conj_trivial] at hexp; nlinarith
    have hopt_le : scaledObj A xStar ≤ scaledObj A xHat := hxStar.2 xHat hxHat_mem
    have hcoord_le : colNormSq A jStar * (rVec jStar) ^ 2 ≤
        2 * (scaledObj A x - scaledObj A xStar) := by linarith
    rw [sq_naturalResidual]
    exact hsum_le.trans (by
      calc (n : ℝ) * (colNormSq A jStar * (rVec jStar) ^ 2)
          ≤ (n : ℝ) * (2 * (scaledObj A x - scaledObj A xStar)) :=
            mul_le_mul_of_nonneg_left hcoord_le (Nat.cast_nonneg n)
        _ = 2 * (n : ℝ) * (scaledObj A x - scaledObj A xStar) := by ring)

/-- Square-root bound `naturalResidual A x ≤ √(2 * n * (scaledObj A x - scaledObj A xStar))` for any
`IsNNLSPlusMatrix A`, optimal solution `xStar`, and feasible vector `x ∈ nonnegOrthantSet n`. -/
theorem naturalResidual_le_sqrt_two_mul_scaledObj_sub {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : IsNNLSPlusMatrix A) {xStar x : EuclideanSpace ℝ (Fin n)}
    (hxStar : IsScaledNNLSOpt A xStar) (hx : x ∈ nonnegOrthantSet n) :
    naturalResidual A x ≤ Real.sqrt (2 * (n : ℝ) * (scaledObj A x - scaledObj A xStar)) := by
  have h := Real.sqrt_le_sqrt (naturalResidual_sq_le_two_mul_scaledObj_sub hA hxStar hx)
  rwa [Real.sqrt_sq (naturalResidual_nonneg A x)] at h

/-- Initial squared natural-residual bound `(naturalResidual A 0) ^ 2 ≤ 2 * n * |scaledObj A xStar|`
under `IsNNLSPlusMatrix A` and `IsScaledNNLSOpt A xStar`. -/
theorem naturalResidual_zero_sq_le_two_mul_abs_scaledObj {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : IsNNLSPlusMatrix A) {xStar : EuclideanSpace ℝ (Fin n)}
    (hxStar : IsScaledNNLSOpt A xStar) :
    (naturalResidual A 0) ^ 2 ≤ 2 * (n : ℝ) * |scaledObj A xStar| := by
  have h := naturalResidual_sq_le_two_mul_scaledObj_sub hA hxStar (zero_mem_nonnegOrthantSet n)
  have hnonpos : scaledObj A xStar ≤ 0 := by
    simpa only [scaledObj_zero] using hxStar.2 0 (zero_mem_nonnegOrthantSet n)
  rwa [scaledObj_zero, zero_sub, ← abs_of_nonpos hnonpos] at h

/-- Square-root form `naturalResidual A 0 ≤ √(2 * n * |scaledObj A xStar|)`. -/
theorem naturalResidual_zero_le_sqrt_two_mul_abs_scaledObj {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : IsNNLSPlusMatrix A)
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : IsScaledNNLSOpt A xStar) :
    naturalResidual A 0 ≤ Real.sqrt (2 * (n : ℝ) * |scaledObj A xStar|) := by
  have h := Real.sqrt_le_sqrt (naturalResidual_zero_sq_le_two_mul_abs_scaledObj hA hxStar)
  rwa [Real.sqrt_sq (naturalResidual_nonneg A 0)] at h

/-- Post-processed `Λ`-preconditioned proximal-gradient iterate `x̄ = x - R(x)`. -/
noncomputable def proxStep {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  x - naturalMap A x

lemma proxStep_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    proxStep A x = x - naturalMap A x := rfl

/-- `proxStep A x` equals the orthant projection `Π_{ℝ_+^n}(x - Λ⁻¹ ∇f(x))`. -/
theorem proxStep_eq_projNonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    proxStep A x =
      projNonneg (x - WithLp.toLp 2 (fun j ↦ (colNormSq A j)⁻¹ * scaledGrad A x j)) := by
  rw [proxStep_def, naturalMap_def, sub_sub_cancel]

/-- Coordinate formula `(proxStep A x) j = max 0 (x j - (colNormSq A j)⁻¹ * scaledGrad A x j)`. -/
@[simp, grind =]
theorem proxStep_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    (proxStep A x) j = max 0 (x j - (colNormSq A j)⁻¹ * scaledGrad A x j) := by
  rw [proxStep_eq_projNonneg, projNonneg_apply]
  rfl

/-- `proxStep A x` belongs to `nonnegOrthantSet n` for every `x ∈ ℝ^n` (even if `x` itself is not
in `nonnegOrthantSet n`). -/
theorem proxStep_mem_nonnegOrthantSet {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    proxStep A x ∈ nonnegOrthantSet n := by
  rw [proxStep_eq_projNonneg]
  exact projNonneg_mem_nonnegOrthantSet _

/-- First-order variational inequality for `proxStep A x`: under `IsNNLSPlusMatrix A`, for every
`u ∈ nonnegOrthantSet n`, the sum of `⟪scaledGrad A x, u - proxStep A x⟫_ℝ` and the `Λ`-weighted
inner product of `proxStep A x - x` with `u - proxStep A x` is nonnegative. -/
theorem inner_scaledGrad_add_proxStep_nonneg {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : IsNNLSPlusMatrix A) (x : EuclideanSpace ℝ (Fin n))
    {u : EuclideanSpace ℝ (Fin n)} (hu : u ∈ nonnegOrthantSet n) :
    0 ≤ ⟪scaledGrad A x, u - proxStep A x⟫_ℝ +
      ∑ j, colNormSq A j * (proxStep A x j - x j) * (u j - proxStep A x j) := by
  rw [PiLp.inner_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_nonneg fun j _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, WithLp.ofLp_sub, Pi.sub_apply]
  let a : ℝ := x j - (colNormSq A j)⁻¹ * scaledGrad A x j
  have hp : proxStep A x j = max 0 a := proxStep_apply A x j
  have hcoord := coord_sub_max_zero_mul_nonpos (a := a) (b := u j) (hu j)
  have hmul : 0 ≤ -colNormSq A j * ((a - max 0 a) * (u j - max 0 a)) :=
    mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (colNormSq_nonneg A j)) hcoord
  have hid : -colNormSq A j * ((a - max 0 a) * (u j - max 0 a)) =
      (u j - proxStep A x j) * scaledGrad A x j +
        colNormSq A j * (proxStep A x j - x j) * (u j - proxStep A x j) := by
    rw [← hp]
    dsimp only [a]
    have hcol_ne := (hA.colNormSq_pos j).ne'
    calc -colNormSq A j *
          ((x j - (colNormSq A j)⁻¹ * scaledGrad A x j - proxStep A x j) *
            (u j - proxStep A x j))
        = (colNormSq A j * (colNormSq A j)⁻¹ * scaledGrad A x j +
            colNormSq A j * (proxStep A x j - x j)) * (u j - proxStep A x j) := by ring
      _ = (u j - proxStep A x j) * scaledGrad A x j +
            colNormSq A j * (proxStep A x j - x j) * (u j - proxStep A x j) := by
          rw [mul_inv_cancel₀ hcol_ne, one_mul]; ring
  rwa [hid] at hmul

/-- Proximal quadratic-model optimality: under `IsNNLSPlusMatrix A`, `proxStep A x` minimizes
`u ↦ ⟪scaledGrad A x, u - x⟫_ℝ + (1 / 2) * lambdaNormSq A (u - x)` over `nonnegOrthantSet n`. -/
theorem proxModel_proxStep_le {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : IsNNLSPlusMatrix A) (x : EuclideanSpace ℝ (Fin n))
    {u : EuclideanSpace ℝ (Fin n)} (hu : u ∈ nonnegOrthantSet n) :
    ⟪scaledGrad A x, proxStep A x - x⟫_ℝ + (1 / 2 : ℝ) * lambdaNormSq A (proxStep A x - x) ≤
      ⟪scaledGrad A x, u - x⟫_ℝ + (1 / 2 : ℝ) * lambdaNormSq A (u - x) := by
  have hvi := inner_scaledGrad_add_proxStep_nonneg hA x hu
  have hnn : 0 ≤ (1 / 2 : ℝ) * lambdaNormSq A (u - proxStep A x) :=
    mul_nonneg (by norm_num) (lambdaNormSq_nonneg A _)
  have hdiff_grad : ⟪scaledGrad A x, u - x⟫_ℝ - ⟪scaledGrad A x, proxStep A x - x⟫_ℝ =
      ⟪scaledGrad A x, u - proxStep A x⟫_ℝ := by
    rw [← inner_sub_right]; congr 1; abel
  have hdiff_quad :
      (1 / 2 : ℝ) * lambdaNormSq A (u - x) - (1 / 2 : ℝ) * lambdaNormSq A (proxStep A x - x) =
        (∑ j, colNormSq A j * (proxStep A x j - x j) * (u j - proxStep A x j)) +
          (1 / 2 : ℝ) * lambdaNormSq A (u - proxStep A x) := by
    simp only [lambdaNormSq_def, WithLp.ofLp_sub, Pi.sub_apply, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  linarith

/-- Post-processed optimality-gap bound in terms of the squared natural residual: for any
`IsNNLSPlusMatrix A`, error-bound constant `IsNNLSErrorBoundConst A μ`, scaled NNLS+ optimum
`xStar`, and arbitrary point `x ∈ ℝ^n`, `scaledObj A (proxStep A x) - scaledObj A xStar` is at
most `((n - 1) + (n + 1) / μ) * (naturalResidual A x) ^ 2`. -/
theorem scaledObj_proxStep_sub_le {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : IsNNLSPlusMatrix A) {μ : ℝ} (hμ : IsNNLSErrorBoundConst A μ)
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : IsScaledNNLSOpt A xStar)
    (x : EuclideanSpace ℝ (Fin n)) :
    scaledObj A (proxStep A x) - scaledObj A xStar ≤
      (((n : ℝ) - 1) + ((n : ℝ) + 1) / μ) * (naturalResidual A x) ^ 2 := by
  obtain ⟨xStar₀, hxStar₀, hbound₀, -⟩ := hμ.exists_isScaledNNLSOpt_bound x
  have hval_eq : scaledObj A xStar₀ = scaledObj A xStar :=
    le_antisymm (hxStar₀.2 xStar hxStar.1) (hxStar.2 xStar₀ hxStar₀.1)
  rw [← hval_eq]
  let xBar : EuclideanSpace ℝ (Fin n) := proxStep A x
  let r : EuclideanSpace ℝ (Fin n) := naturalMap A x
  have hx_sub_xBar : x - xBar = r := by dsimp only [xBar, r]; rw [proxStep_def, sub_sub_cancel]
  have hconv : scaledObj A xBar - scaledObj A xStar₀ ≤
      -⟪scaledGrad A xBar, xStar₀ - xBar⟫_ℝ := by
    have hexp := scaledObj_sub_scaledObj A xBar xStar₀
    have hnn : 0 ≤ (1 / 2 : ℝ) * ‖A.toEuclideanLin (xStar₀ - xBar)‖ ^ 2 := by positivity
    linarith
  have hvi := inner_scaledGrad_add_proxStep_nonneg hA x hxStar₀.1
  change 0 ≤ ⟪scaledGrad A x, xStar₀ - xBar⟫_ℝ +
    ∑ j, colNormSq A j * (xBar j - x j) * (xStar₀ j - xBar j) at hvi
  have hgrad_diff :
      scaledGrad A x - scaledGrad A xBar = Aᵀ.toEuclideanLin (A.toEuclideanLin r) := by
    rw [scaledGrad_def, scaledGrad_def, sub_sub_sub_cancel_right, ← map_sub, ← map_sub,
      hx_sub_xBar]
  have hstep1 : scaledObj A xBar - scaledObj A xStar₀ ≤
      ⟪Aᵀ.toEuclideanLin (A.toEuclideanLin r), xStar₀ - xBar⟫_ℝ +
        ∑ j, colNormSq A j * (xBar j - x j) * (xStar₀ j - xBar j) := by
    have hsub : ⟪scaledGrad A x, xStar₀ - xBar⟫_ℝ - ⟪scaledGrad A xBar, xStar₀ - xBar⟫_ℝ =
        ⟪Aᵀ.toEuclideanLin (A.toEuclideanLin r), xStar₀ - xBar⟫_ℝ := by
      rw [← inner_sub_left, hgrad_diff]
    linarith
  have hxStar₀_sub : xStar₀ - xBar = r + (xStar₀ - x) := by rw [← hx_sub_xBar]; abel
  have hAtA_decomp : ⟪Aᵀ.toEuclideanLin (A.toEuclideanLin r), xStar₀ - xBar⟫_ℝ =
      ‖A.toEuclideanLin r‖ ^ 2 + ⟪A.toEuclideanLin r, A.toEuclideanLin (xStar₀ - x)⟫_ℝ := by
    have h1 : ⟪Aᵀ.toEuclideanLin (A.toEuclideanLin r), r⟫_ℝ = ‖A.toEuclideanLin r‖ ^ 2 := by
      rw [real_inner_comm, ← inner_toEuclideanLin_eq_inner_transpose, real_inner_self_eq_norm_sq]
    have h2 : ⟪Aᵀ.toEuclideanLin (A.toEuclideanLin r), xStar₀ - x⟫_ℝ =
        ⟪A.toEuclideanLin r, A.toEuclideanLin (xStar₀ - x)⟫_ℝ := by
      rw [real_inner_comm, ← inner_toEuclideanLin_eq_inner_transpose, real_inner_comm]
    rw [hxStar₀_sub, inner_add_right, h1, h2]
  have hlam_decomp :
      (∑ j, colNormSq A j * (xBar j - x j) * (xStar₀ j - xBar j)) =
        -lambdaNormSq A r + ∑ j, colNormSq A j * r j * (x j - xStar₀ j) := by
    have hcoord (j : Fin n) :
        xBar j - x j = -r j ∧ xStar₀ j - xBar j = r j + (xStar₀ j - x j) := by
      have h1 : x j - xBar j = r j :=
        congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v j) hx_sub_xBar
      exact ⟨by linarith, by linarith⟩
    rw [lambdaNormSq_def, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [(hcoord j).1, (hcoord j).2]; ring
  have hterm1 : ‖A.toEuclideanLin r‖ ^ 2 - lambdaNormSq A r ≤
      ((n : ℝ) - 1) * (naturalResidual A x) ^ 2 :=
    calc ‖A.toEuclideanLin r‖ ^ 2 - lambdaNormSq A r
        ≤ (n : ℝ) * lambdaNormSq A r - lambdaNormSq A r :=
          sub_le_sub_right (norm_toEuclideanLin_sq_le_mul_lambdaNormSq A r) _
      _ = ((n : ℝ) - 1) * (naturalResidual A x) ^ 2 := by
          rw [← sq_naturalResidual A x]; ring
  have hterm2 : ⟪A.toEuclideanLin r, A.toEuclideanLin (xStar₀ - x)⟫_ℝ ≤
      (n : ℝ) * (naturalResidual A x * lambdaNorm A (x - xStar₀)) := by
    have hcs := real_inner_le_norm (A.toEuclideanLin r) (A.toEuclideanLin (xStar₀ - x))
    have hb1 := norm_toEuclideanLin_le_sqrt_mul_lambdaNorm A r
    have hb2 := norm_toEuclideanLin_le_sqrt_mul_lambdaNorm A (xStar₀ - x)
    have hneg_norm : lambdaNorm A (xStar₀ - x) = lambdaNorm A (x - xStar₀) := by
      rw [← lambdaNorm_neg, neg_sub]
    rw [hneg_norm] at hb2
    have hprod : ‖A.toEuclideanLin r‖ * ‖A.toEuclideanLin (xStar₀ - x)‖ ≤
        (Real.sqrt n * lambdaNorm A r) * (Real.sqrt n * lambdaNorm A (x - xStar₀)) :=
      mul_le_mul hb1 hb2 (norm_nonneg _)
        (mul_nonneg (Real.sqrt_nonneg _) (lambdaNorm_nonneg A r))
    have hrhs : (Real.sqrt n * lambdaNorm A r) * (Real.sqrt n * lambdaNorm A (x - xStar₀)) =
        (n : ℝ) * (naturalResidual A x * lambdaNorm A (x - xStar₀)) := by
      change (Real.sqrt n * naturalResidual A x) * (Real.sqrt n * lambdaNorm A (x - xStar₀)) = _
      calc (Real.sqrt n * naturalResidual A x) * (Real.sqrt n * lambdaNorm A (x - xStar₀))
          = (Real.sqrt n) ^ 2 * (naturalResidual A x * lambdaNorm A (x - xStar₀)) := by ring
        _ = (n : ℝ) * (naturalResidual A x * lambdaNorm A (x - xStar₀)) := by
            rw [Real.sq_sqrt (Nat.cast_nonneg n)]
    exact hcs.trans (hprod.trans_eq hrhs)
  have hterm3 : (∑ j, colNormSq A j * r j * (x j - xStar₀ j)) ≤
      naturalResidual A x * lambdaNorm A (x - xStar₀) := by
    have hemb : (∑ j, colNormSq A j * r j * (x j - xStar₀ j)) =
        ⟪lambdaEmbed A r, lambdaEmbed A (x - xStar₀)⟫_ℝ :=
      (inner_lambdaEmbed A r (x - xStar₀)).symm
    rw [hemb]
    exact (real_inner_le_norm _ _).trans_eq (by rw [norm_lambdaEmbed, norm_lambdaEmbed]; rfl)
  have hdist_div : lambdaNorm A (x - xStar₀) ≤ naturalResidual A x / μ :=
    (le_div_iff₀' hμ.pos).mpr hbound₀
  have hcross : ((n : ℝ) + 1) * (naturalResidual A x * lambdaNorm A (x - xStar₀)) ≤
      (((n : ℝ) + 1) / μ) * (naturalResidual A x) ^ 2 := by
    have hcoeff_nn : 0 ≤ ((n : ℝ) + 1) * naturalResidual A x :=
      mul_nonneg (by positivity) (naturalResidual_nonneg A x)
    calc ((n : ℝ) + 1) * (naturalResidual A x * lambdaNorm A (x - xStar₀))
        = (((n : ℝ) + 1) * naturalResidual A x) * lambdaNorm A (x - xStar₀) := by ring
      _ ≤ (((n : ℝ) + 1) * naturalResidual A x) * (naturalResidual A x / μ) :=
          mul_le_mul_of_nonneg_left hdist_div hcoeff_nn
      _ = (((n : ℝ) + 1) / μ) * (naturalResidual A x) ^ 2 := by ring
  calc scaledObj A xBar - scaledObj A xStar₀
      ≤ ‖A.toEuclideanLin r‖ ^ 2 + ⟪A.toEuclideanLin r, A.toEuclideanLin (xStar₀ - x)⟫_ℝ +
          (-lambdaNormSq A r + ∑ j, colNormSq A j * r j * (x j - xStar₀ j)) := by
        rwa [hAtA_decomp, hlam_decomp] at hstep1
    _ = (‖A.toEuclideanLin r‖ ^ 2 - lambdaNormSq A r) +
          ⟪A.toEuclideanLin r, A.toEuclideanLin (xStar₀ - x)⟫_ℝ +
          ∑ j, colNormSq A j * r j * (x j - xStar₀ j) := by ring
    _ ≤ ((n : ℝ) - 1) * (naturalResidual A x) ^ 2 +
          (n : ℝ) * (naturalResidual A x * lambdaNorm A (x - xStar₀)) +
          naturalResidual A x * lambdaNorm A (x - xStar₀) :=
        add_le_add (add_le_add hterm1 hterm2) hterm3
    _ = ((n : ℝ) - 1) * (naturalResidual A x) ^ 2 +
          ((n : ℝ) + 1) * (naturalResidual A x * lambdaNorm A (x - xStar₀)) := by ring
    _ ≤ ((n : ℝ) - 1) * (naturalResidual A x) ^ 2 +
          (((n : ℝ) + 1) / μ) * (naturalResidual A x) ^ 2 := add_le_add le_rfl hcross
    _ = (((n : ℝ) - 1) + ((n : ℝ) + 1) / μ) * (naturalResidual A x) ^ 2 := by ring

end ResidualToGapAndProxStep

/-! ### Non-vacuity witness on a non-diagonal `4 × 4` NNLS+ matrix -/

section Witness

/-- Concrete non-vacuity witness on `EuclideanSpace ℝ (Fin 4)` (`n = 4 ≥ 4`) with the non-diagonal
strictly positive matrix `A_{i,j} = 2` on the diagonal and `1` off the diagonal, verifying
`IsNondegenerateNNMatrix`, LCP equivalence at `xStar = (1/25, 1/25, 1/25, 1/25)`,
`0 < nnlsErrorModulus A ≤ 1`, `naturalResidual A 0 = √(4 / 7)`, and the proximal post-processing
bound at `x = 0`. -/
theorem finFour_nonDiag_complementarity_witness :
    let A : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j ↦ if i = j then 2 else 1
    let xStar : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 (fun _ ↦ (1 / 25 : ℝ))
    IsNondegenerateNNMatrix A ∧
      A 0 1 ≠ 0 ∧
      IsScaledNNLSOpt A xStar ∧
      Complementarity.IsLCPSolution (nnlsLCPMatrix A) (nnlsLCPVec A) xStar.ofLp ∧
      0 < nnlsErrorModulus A ∧
      nnlsErrorModulus A ≤ 1 ∧
      naturalResidual A xStar = 0 ∧
      naturalResidual A 0 = Real.sqrt (4 / 7) ∧
      scaledObj A (proxStep A 0) - scaledObj A xStar ≤
        (3 + 5 / nnlsErrorModulus A) * (naturalResidual A 0) ^ 2 := by
  let A : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j ↦ if i = j then 2 else 1
  let xStar : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 (fun _ ↦ (1 / 25 : ℝ))
  have hA_nd : IsNondegenerateNNMatrix A := by
    refine ⟨fun i j ↦ ?_, fun i ↦ ⟨i, by simp [A]⟩, fun j ↦ ⟨j, by simp [A]⟩⟩
    dsimp [A]; split_ifs <;> norm_num
  have hA : IsNNLSPlusMatrix A := hA_nd.isNNLSPlusMatrix
  have hoff : A 0 1 ≠ 0 := by norm_num [A]
  have hcol (j : Fin 4) : colNormSq A j = 7 := by
    rw [colNormSq_eq_sum]
    fin_cases j <;> simp [Fin.sum_univ_four, A] <;> norm_num
  have hx_opt : IsScaledNNLSOpt A xStar := by
    rw [isScaledNNLSOpt_iff_kkt]
    have hgrad0 : ∀ j : Fin 4, scaledGrad A xStar j = 0 := fun j ↦ by
      rw [scaledGrad_apply, PiLp.inner_apply]
      fin_cases j <;>
        simp [Fin.sum_univ_four, A, xStar, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct] <;>
        norm_num
    refine ⟨fun _ ↦ by simp [xStar], fun j ↦ by rw [hgrad0 j], ?_⟩
    rw [PiLp.inner_apply]
    exact Finset.sum_eq_zero fun j _ ↦ by
      simp only [RCLike.inner_apply, conj_trivial, hgrad0, mul_zero]
  have hlcp : Complementarity.IsLCPSolution (nnlsLCPMatrix A) (nnlsLCPVec A) xStar.ofLp :=
    (isScaledNNLSOpt_iff_isLCPSolution hA).mp hx_opt
  have hres0 : naturalResidual A 0 = Real.sqrt (4 / 7) := by
    rw [naturalResidual_zero]
    congr 1
    simp [hcol]; norm_num
  have hprox :=
    scaledObj_proxStep_sub_le hA (isNNLSErrorBoundConst_nnlsErrorModulus hA) hx_opt 0
  have hprox' : scaledObj A (proxStep A 0) - scaledObj A xStar ≤
      (3 + 5 / nnlsErrorModulus A) * (naturalResidual A 0) ^ 2 := by
    convert hprox using 2
    push_cast
    ring
  exact ⟨hA_nd, hoff, hx_opt, hlcp, nnlsErrorModulus_pos hA, nnlsErrorModulus_le_one hA,
    (naturalResidual_eq_zero_iff_isScaledNNLSOpt hA).mpr hx_opt, hres0, hprox'⟩

end Witness

end Papers.arxiv_2203_03808
