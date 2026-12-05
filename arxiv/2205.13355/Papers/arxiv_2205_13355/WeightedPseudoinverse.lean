module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erin Carson, Ieva Daužickaitė, "Single-Pass
   Nyström Approximation in Mixed Precision", arXiv:2205.13355 (v3),
   https://arxiv.org/abs/2205.13355, DOI: https://doi.org/10.1137/22m154079x. Original paper
   copyright (c) 2022–2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_13355.PinvConditioning

import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.SingularValues
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung

/-!
# Weighted Pseudoinverses, Deterministic Bounds, and Top-Eigenvector Subspaces

Formalization of the algebraic identities, right-factor / QR transformation, positive semidefinite
square-root factorization, deterministic condition-number and singular-value gap-ratio bounds, and
Meier–Nakatsukasa top-eigenvector subspace bounds for the weighted pseudoinverse
$X_A^{\dagger} = A X (X^T A X)^{\dagger}$ from Section 2.2 of Erin Carson and Ieva Daužickaitė,
*Single-Pass Nyström Approximation in Mixed Precision* (`arXiv:2205.13355v3`,
`main_arxiv.tex`).

## Main declarations

- **Weighted pseudoinverse algebra & square-root factorization**: `weightedPinv`,
  `weightedPinv_one`, `weightedPinv_mul_transpose_mul_eq_psdNystromApprox`,
  `weightedPinv_eq_mul_inv`, `weightedPinv_eq_mul_transpose_of_mul_eq`,
  `weightedPinv_eq_sqrt_mul_pinv`, `measurable_weightedPinv`, `measurable_l2_opNorm_weightedPinv`.
- **Deterministic & top-eigenvector subspace bounds**: `weightedPinvGapRatio`,
  `l2_opNorm_cfcSqrt`, `rank_cfcSqrt`, `singularValues_pos_of_mul_sqrt_pos`,
  `l2_opNorm_weightedPinv_le_sqrt_opNorm_div`, `l2_opNorm_weightedPinv_le_sqrt_cond_mul_gapRatio`,
  `sortedEigenmatrix`, `topEigenvectors`, `diag_lower_le_of_sortedEigenmatrix`,
  `smul_topEigenvectors_mul_transpose_le`,
  `sqrt_singularValues_mul_singularValues_topEigenvectors_le`,
  `posDef_transpose_mul_self_of_topEigenvectors`,
  `l2_opNorm_inv_transpose_mul_self_le_of_topEigenvectors`,
  `l2_opNorm_weightedPinv_le_of_topEigenvectors`.

## Source correspondence

- `main_arxiv.tex` (`arXiv:2205.13355v3`), Section 2.2:
  - Weighted pseudoinverse eq. (2.11), deterministic spectral norm and inverse Gram bounds
    eqs. (2.14)–(2.15), and leading-eigenspace subspace bound: `weightedPinv`,
    `weightedPinv_eq_sqrt_mul_pinv`, `l2_opNorm_weightedPinv_le_sqrt_opNorm_div`,
    `l2_opNorm_weightedPinv_le_sqrt_cond_mul_gapRatio`,
    `sqrt_singularValues_mul_singularValues_topEigenvectors_le`,
    `l2_opNorm_inv_transpose_mul_self_le_of_topEigenvectors`,
    `l2_opNorm_weightedPinv_le_of_topEigenvectors`.
  - QR scaling identity $A Q (Q^T A Q)^{-1} = A G (G^T A G)^{-1} R^T$:
    `weightedPinv_eq_mul_transpose_of_mul_eq`.
-/

public section

namespace Papers.arxiv_2205_13355

open Matrix MeasureTheory
open scoped MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace

/-! ### 1. Weighted Pseudoinverse Algebra, QR Scaling, and Square-Root Factorization -/

section WeightedPinv

private lemma transpose_mul_pinv_self_mul_transpose {k n : Type*} [Fintype k] [Fintype n]
    (M : Matrix k n ℝ) : Mᵀ * (M * Mᵀ).pinv = M.pinv := by
  have hdual : (M * Mᵀ).pinv = M.pinvᵀ * M.pinv := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using pinv_self_mul_conjTranspose M
  have hsymm : Mᵀ * M.pinvᵀ = M.pinv * M := by
    rw [← transpose_mul, ← conjTranspose_eq_transpose_of_trivial, (isHermitian_pinv_mul M).eq]
  rw [hdual, ← Matrix.mul_assoc, hsymm, pinv_mul_self_mul_pinv]

/-- The **weighted pseudoinverse** `X_A^† = A * X * (Xᵀ * A * X).pinv` of a sketch matrix
`X : Matrix n k ℝ` with respect to `A : Matrix n n ℝ`. -/
noncomputable def weightedPinv {n k : Type*} [Fintype n] [Fintype k]
    (A : Matrix n n ℝ) (X : Matrix n k ℝ) : Matrix n k ℝ :=
  A * X * (Xᵀ * A * X).pinv

/-- Definitional expansion of `weightedPinv`. -/
theorem weightedPinv_def {n k : Type*} [Fintype n] [Fintype k]
    (A : Matrix n n ℝ) (X : Matrix n k ℝ) :
    weightedPinv A X = A * X * (Xᵀ * A * X).pinv := by rfl

@[simp, grind =]
theorem weightedPinv_zero_left {n k : Type*} [Fintype n] [Fintype k] (X : Matrix n k ℝ) :
    weightedPinv (0 : Matrix n n ℝ) X = 0 := by simp [weightedPinv_def]

@[simp, grind =]
theorem weightedPinv_zero_right {n k : Type*} [Fintype n] [Fintype k] (A : Matrix n n ℝ) :
    weightedPinv A (0 : Matrix n k ℝ) = 0 := by simp [weightedPinv_def]

/-- For the identity weight `1 : Matrix n n ℝ`, `weightedPinv (1 : Matrix n n ℝ) X = X.pinvᵀ`. -/
@[simp, grind =]
theorem weightedPinv_one {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k]
    (X : Matrix n k ℝ) : weightedPinv (1 : Matrix n n ℝ) X = X.pinvᵀ := by
  rw [weightedPinv_def, Matrix.one_mul, Matrix.mul_one]
  have h := transpose_mul_pinv_self_mul_transpose Xᵀ
  have hp : Xᵀ.pinv = X.pinvᵀ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using pinv_conjTranspose X
  simpa only [transpose_transpose, hp] using h

/-- Exact bridge `weightedPinv A X * (A * X)ᵀ = psdNystromApprox A X` connecting the weighted
pseudoinverse to the single-pass Nyström approximation. -/
theorem weightedPinv_mul_transpose_mul_eq_psdNystromApprox {n k : Type*} [Fintype n] [Fintype k]
    (A : Matrix n n ℝ) (X : Matrix n k ℝ) :
    weightedPinv A X * (A * X)ᵀ = psdNystromApprox A X := by
  rw [weightedPinv_def, psdNystromApprox_def]

/-- When `Xᵀ * A * X` is nonsingular, `weightedPinv A X = A * X * (Xᵀ * A * X)⁻¹`. -/
theorem weightedPinv_eq_mul_inv {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    {A : Matrix n n ℝ} {X : Matrix n k ℝ} (h : IsUnit (Xᵀ * A * X)) :
    weightedPinv A X = A * X * (Xᵀ * A * X)⁻¹ := by
  rw [weightedPinv_def, IsUnit.pinv_eq_inv h]

/-- **Right-factor / QR transformation of `weightedPinv`**: if `G = Q * R` with `IsUnit R`
and `IsUnit (Gᵀ * A * G)`, then `weightedPinv A Q = weightedPinv A G * Rᵀ`. -/
theorem weightedPinv_eq_mul_transpose_of_mul_eq {n k : Type*} [Fintype n] [Fintype k]
    [DecidableEq k] {A : Matrix n n ℝ} {G Q : Matrix n k ℝ} {R : Matrix k k ℝ}
    (hG : G = Q * R) (hR : IsUnit R) (hGAG : IsUnit (Gᵀ * A * G)) :
    weightedPinv A Q = weightedPinv A G * Rᵀ := by
  have hdetR : IsUnit R.det := (isUnit_iff_isUnit_det R).mp hR
  have hdetGAG : IsUnit (Gᵀ * A * G).det := (isUnit_iff_isUnit_det _).mp hGAG
  have hRinv : IsUnit R⁻¹ := isUnit_nonsing_inv_iff.mpr hR
  have hRt_inv : IsUnit (R⁻¹)ᵀ := (isUnit_transpose (A := R⁻¹)).mpr hRinv
  have hQ_eq : Q = G * R⁻¹ := by
    rw [hG, Matrix.mul_assoc, mul_nonsing_inv R hdetR, Matrix.mul_one]
  have hQAQ_eq : Qᵀ * A * Q = (R⁻¹)ᵀ * (Gᵀ * A * G) * R⁻¹ := by
    rw [hQ_eq, transpose_mul]; simp only [Matrix.mul_assoc]
  have hQAQ_unit : IsUnit (Qᵀ * A * Q) := hQAQ_eq ▸ (hRt_inv.mul hGAG).mul hRinv
  have hQAQ_inv : (Qᵀ * A * Q)⁻¹ = R * (Gᵀ * A * G)⁻¹ * Rᵀ := by
    refine inv_eq_right_inv ?_
    have hRR : (R⁻¹)ᵀ * Rᵀ = 1 := by
      rw [← transpose_mul, mul_nonsing_inv R hdetR, transpose_one]
    calc (Qᵀ * A * Q) * (R * (Gᵀ * A * G)⁻¹ * Rᵀ)
        = (R⁻¹)ᵀ * (Gᵀ * A * G) * (R⁻¹ * R) * (Gᵀ * A * G)⁻¹ * Rᵀ := by
            rw [hQAQ_eq]; simp only [Matrix.mul_assoc]
      _ = (R⁻¹)ᵀ * ((Gᵀ * A * G) * (Gᵀ * A * G)⁻¹) * Rᵀ := by
            rw [nonsing_inv_mul R hdetR, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (R⁻¹)ᵀ * Rᵀ := by rw [mul_nonsing_inv _ hdetGAG, Matrix.mul_one]
      _ = 1 := hRR
  rw [weightedPinv_eq_mul_inv hQAQ_unit, weightedPinv_eq_mul_inv hGAG, hQAQ_inv, hQ_eq]
  calc A * (G * R⁻¹) * (R * (Gᵀ * A * G)⁻¹ * Rᵀ)
      = A * G * (R⁻¹ * R) * (Gᵀ * A * G)⁻¹ * Rᵀ := by simp only [Matrix.mul_assoc]
    _ = A * G * (Gᵀ * A * G)⁻¹ * Rᵀ := by rw [nonsing_inv_mul R hdetR, Matrix.mul_one]

/-- **Square-root factorization of `weightedPinv`**: for symmetric positive semidefinite
`A`, `weightedPinv A X = CFC.sqrt A * (Xᵀ * CFC.sqrt A).pinv`. -/
theorem weightedPinv_eq_sqrt_mul_pinv {n k : Type*} [Fintype n] [Fintype k]
    {A : Matrix n n ℝ} (hA : A.PosSemidef) (X : Matrix n k ℝ)
    [NonUnitalContinuousFunctionalCalculus ℝ (Matrix n n ℝ) IsSelfAdjoint] :
    weightedPinv A X = CFC.sqrt A * (Xᵀ * CFC.sqrt A).pinv := by
  let S : Matrix n n ℝ := CFC.sqrt A
  let M : Matrix k n ℝ := Xᵀ * S
  have hSt : Sᵀ = S := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq
  have hSS : S * S = A := CFC.sqrt_mul_sqrt_self A hA.nonneg
  have hMt : Mᵀ = S * X := by simp [M, transpose_mul, hSt]
  have hAX : A * X = S * Mᵀ := by rw [hMt, ← Matrix.mul_assoc, hSS]
  have hXAX : Xᵀ * A * X = M * Mᵀ := by rw [hMt, ← hSS]; simp only [M, Matrix.mul_assoc]
  rw [weightedPinv_def, hAX, hXAX, Matrix.mul_assoc, transpose_mul_pinv_self_mul_transpose]

/-- Borel measurability of `X ↦ weightedPinv A X` on `Matrix (Fin n) (Fin k) ℝ`. -/
@[fun_prop]
theorem measurable_weightedPinv {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Measurable fun X : Matrix (Fin n) (Fin k) ℝ ↦ weightedPinv A X := by
  rw [show (fun X : Matrix (Fin n) (Fin k) ℝ ↦ weightedPinv A X) =
      fun X ↦ (A * X) * (Xᵀ * A * X).pinv from funext (weightedPinv_def A)]
  have hAX : Measurable fun X : Matrix (Fin n) (Fin k) ℝ ↦ A * X :=
    (continuous_const.matrix_mul continuous_id).measurable
  have hXtAX : Measurable fun X : Matrix (Fin n) (Fin k) ℝ ↦ Xᵀ * A * X :=
    ((continuous_id.matrix_transpose.matrix_mul continuous_const).matrix_mul
      continuous_id).measurable
  exact TauCeti.measurable_matrix_mul.comp (hAX.prodMk (measurable_pinv.comp hXtAX))

/-- Borel measurability of `X ↦ ‖weightedPinv A X‖` on `Matrix (Fin n) (Fin k) ℝ`. -/
@[fun_prop]
theorem measurable_l2_opNorm_weightedPinv {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Measurable fun X : Matrix (Fin n) (Fin k) ℝ ↦ ‖weightedPinv A X‖ := by
  let L : Matrix (Fin n) (Fin k) ℝ →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
    (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap).toLinearMap
  have hcont : Continuous fun M : Matrix (Fin n) (Fin k) ℝ ↦ ‖M‖ := by
    rw [show (fun M : Matrix (Fin n) (Fin k) ℝ ↦ ‖M‖) = fun M ↦ ‖L M‖ from rfl]
    exact continuous_norm.comp (LinearMap.continuous_of_finiteDimensional L)
  exact hcont.measurable.comp (measurable_weightedPinv A)

end WeightedPinv

/-! ### 2. Deterministic and Top-Eigenvector Subspace Bounds -/

section DeterministicBounds

/-- The **weighted pseudoinverse singular-value gap ratio**
`√(σ_{r-1}(A)) / σ_{r-1}(Xᵀ * CFC.sqrt A)`. -/
noncomputable def weightedPinvGapRatio {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k]
    (A : Matrix n n ℝ) (X : Matrix n k ℝ) (r : ℕ) : ℝ :=
  Real.sqrt ((toEuclideanLin A).singularValues (r - 1)) /
    (toEuclideanLin (Xᵀ * CFC.sqrt A)).singularValues (r - 1)

/-- Definitional expansion of `weightedPinvGapRatio`. -/
theorem weightedPinvGapRatio_def {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k]
    (A : Matrix n n ℝ) (X : Matrix n k ℝ) (r : ℕ) :
    weightedPinvGapRatio A X r =
      Real.sqrt ((toEuclideanLin A).singularValues (r - 1)) /
        (toEuclideanLin (Xᵀ * CFC.sqrt A)).singularValues (r - 1) := by rfl

@[simp, grind =]
theorem weightedPinvGapRatio_zero_left {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k]
    (X : Matrix n k ℝ) (r : ℕ) :
    weightedPinvGapRatio (0 : Matrix n n ℝ) X r = 0 := by
  simp [weightedPinvGapRatio_def]

@[simp, grind =]
theorem weightedPinvGapRatio_zero_right {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k]
    (A : Matrix n n ℝ) (r : ℕ) :
    weightedPinvGapRatio A (0 : Matrix n k ℝ) r = 0 := by
  simp [weightedPinvGapRatio_def]

/-- Nonnegativity `0 ≤ weightedPinvGapRatio A X r`. -/
theorem weightedPinvGapRatio_nonneg {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k]
    (A : Matrix n n ℝ) (X : Matrix n k ℝ) (r : ℕ) :
    0 ≤ weightedPinvGapRatio A X r :=
  div_nonneg (Real.sqrt_nonneg _) ((toEuclideanLin (Xᵀ * CFC.sqrt A)).singularValues_nonneg _)

/-- For symmetric positive semidefinite `A`, `‖CFC.sqrt A‖ = Real.sqrt ‖A‖`. -/
theorem l2_opNorm_cfcSqrt {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.PosSemidef) : ‖CFC.sqrt A‖ = Real.sqrt ‖A‖ := by
  have hS : (CFC.sqrt A)ᴴ = CFC.sqrt A :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq
  have hsq : ‖CFC.sqrt A‖ ^ 2 = ‖A‖ := by
    rw [sq, ← l2_opNorm_conjTranspose_mul_self (CFC.sqrt A), hS, CFC.sqrt_mul_sqrt_self A hA.nonneg]
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

/-- For symmetric positive semidefinite `A`, `(CFC.sqrt A).rank = A.rank`. -/
theorem rank_cfcSqrt {n : Type*} [Fintype n] {A : Matrix n n ℝ} (hA : A.PosSemidef)
    [NonUnitalContinuousFunctionalCalculus ℝ (Matrix n n ℝ) IsSelfAdjoint] :
    (CFC.sqrt A).rank = A.rank := by
  have hS : (CFC.sqrt A)ᴴ = CFC.sqrt A :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq
  rw [← rank_conjTranspose_mul_self (CFC.sqrt A), hS, CFC.sqrt_mul_sqrt_self A hA.nonneg]

/-- If `1 ≤ Fintype.card K` and `0 < (toEuclideanLin (Xᵀ * CFC.sqrt A)).singularValues (card K - 1)`
for PSD `A`, then `0 < (toEuclideanLin A).singularValues (Fintype.card K - 1)`. -/
theorem singularValues_pos_of_mul_sqrt_pos {n K : Type*} [Fintype n] [DecidableEq n]
    [Fintype K] {A : Matrix n n ℝ} (hA : A.PosSemidef) {X : Matrix n K ℝ}
    (hk : 1 ≤ Fintype.card K)
    (hσ : 0 < (toEuclideanLin (Xᵀ * CFC.sqrt A)).singularValues (Fintype.card K - 1)) :
    0 < (toEuclideanLin A).singularValues (Fintype.card K - 1) := by
  have hM_gt : ¬ (Xᵀ * CFC.sqrt A).rank ≤ Fintype.card K - 1 := by
    rw [rank_eq_finrank_range_toEuclideanLin,
      ← LinearMap.singularValues_eq_zero_iff_le_finrank_range]
    exact hσ.ne'
  have hA_ge : Fintype.card K ≤ A.rank := by
    have h1 : Fintype.card K ≤ (Xᵀ * CFC.sqrt A).rank := by omega
    exact h1.trans ((rank_mul_le_right Xᵀ (CFC.sqrt A)).trans_eq (rank_cfcSqrt hA))
  have hσ_ne : (toEuclideanLin A).singularValues (Fintype.card K - 1) ≠ 0 := by
    rw [ne_eq, LinearMap.singularValues_eq_zero_iff_le_finrank_range,
      ← rank_eq_finrank_range_toEuclideanLin]
    omega
  exact lt_of_le_of_ne ((toEuclideanLin A).singularValues_nonneg _) hσ_ne.symm

/-- **Deterministic spectral bound on `weightedPinv` via `√‖A‖`**: for PSD `A`,
`1 ≤ Fintype.card K`, and `0 < σ_{card K - 1}(Xᵀ * CFC.sqrt A)`,
`‖weightedPinv A X‖ ≤ √‖A‖ / σ_{card K - 1}(Xᵀ * CFC.sqrt A)`. -/
theorem l2_opNorm_weightedPinv_le_sqrt_opNorm_div {n K : Type*} [Fintype n]
    [DecidableEq n] [Fintype K] [DecidableEq K] {A : Matrix n n ℝ} (hA : A.PosSemidef)
    {X : Matrix n K ℝ} (hk : 1 ≤ Fintype.card K)
    (hσ : 0 < (toEuclideanLin (Xᵀ * CFC.sqrt A)).singularValues (Fintype.card K - 1)) :
    ‖weightedPinv A X‖ ≤
      Real.sqrt ‖A‖ / (toEuclideanLin (Xᵀ * CFC.sqrt A)).singularValues (Fintype.card K - 1) := by
  rw [weightedPinv_eq_sqrt_mul_pinv hA X]
  refine (l2_opNorm_mul (CFC.sqrt A) (Xᵀ * CFC.sqrt A).pinv).trans_eq ?_
  rw [l2_opNorm_cfcSqrt hA, l2_opNorm_pinv_of_pos_singularValues hk hσ, div_eq_mul_inv]

/-- **Deterministic condition-number and gap-ratio bound on `weightedPinv`**: for PSD `A`,
`1 ≤ Fintype.card K`, and `0 < σ_{card K - 1}(Xᵀ * CFC.sqrt A)`,
`‖weightedPinv A X‖ ≤
  √(l2PinvCondNumber (A.truncatedSVD (card K))) * weightedPinvGapRatio A X (card K)`. -/
theorem l2_opNorm_weightedPinv_le_sqrt_cond_mul_gapRatio {n K : Type*} [Fintype n]
    [DecidableEq n] [Fintype K] [DecidableEq K] {A : Matrix n n ℝ} (hA : A.PosSemidef)
    {X : Matrix n K ℝ} (hk : 1 ≤ Fintype.card K)
    (hσ : 0 < (toEuclideanLin (Xᵀ * CFC.sqrt A)).singularValues (Fintype.card K - 1)) :
    ‖weightedPinv A X‖ ≤
      Real.sqrt (l2PinvCondNumber (A.truncatedSVD (Fintype.card K))) *
        weightedPinvGapRatio A X (Fintype.card K) := by
  have hσA : 0 < (toEuclideanLin A).singularValues (Fintype.card K - 1) :=
    singularValues_pos_of_mul_sqrt_pos hA hk hσ
  refine (l2_opNorm_weightedPinv_le_sqrt_opNorm_div hA hk hσ).trans_eq ?_
  rw [l2PinvCondNumber_truncatedSVD hk hσA, weightedPinvGapRatio_def,
    Real.sqrt_div (norm_nonneg A)]
  field_simp [(Real.sqrt_pos.mpr hσA).ne', hσ.ne']

end DeterministicBounds

section SubspaceAndTopEigenvectors

private theorem smul_gram_le_transpose_mul_mul {n K m : Type*} [Fintype n] [Fintype K]
    {A : Matrix n n ℝ} {W₁ : Matrix n K ℝ} {lam : ℝ} (hW : lam • (W₁ * W₁ᵀ) ≤ A)
    (X : Matrix n m ℝ) :
    lam • ((W₁ᵀ * X)ᵀ * (W₁ᵀ * X)) ≤ Xᵀ * A * X := by
  rw [Matrix.le_iff] at hW ⊢
  have heq : Xᵀ * A * X - lam • ((W₁ᵀ * X)ᵀ * (W₁ᵀ * X)) =
      Xᴴ * (A - lam • (W₁ * W₁ᵀ)) * X := by
    rw [conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_transpose,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
    simp only [Matrix.mul_assoc]
  exact heq ▸ hW.conjTranspose_mul_mul_same X

private lemma norm_toEuclideanLin_sq_eq_dotProduct {p m : Type*} [Fintype p] [Fintype m]
    [DecidableEq m] (B : Matrix p m ℝ) (x : EuclideanSpace ℝ m) :
    ‖toEuclideanLin B x‖ ^ 2 = dotProduct x.ofLp ((Bᵀ * B) *ᵥ x.ofLp) := by
  classical
  rw [← real_inner_self_eq_norm_sq, ← LinearMap.adjoint_inner_left,
    ← toEuclideanLin_conjTranspose_eq_adjoint, conjTranspose_eq_transpose_of_trivial,
    toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  simp only [toLpLin_apply, dotProduct_comm]

private theorem sqrt_mul_singularValues_transpose_mul_le {n K m : Type*} [Fintype n]
    [DecidableEq n] [Fintype K] [Fintype m] [DecidableEq m] {A : Matrix n n ℝ}
    {W₁ : Matrix n K ℝ} {lam : ℝ} (hlam : 0 ≤ lam) (hW : lam • (W₁ * W₁ᵀ) ≤ A)
    (X : Matrix n m ℝ) (r : ℕ) :
    Real.sqrt lam * (toEuclideanLin (W₁ᵀ * X)).singularValues r ≤
      (toEuclideanLin (Xᵀ * CFC.sqrt A)).singularValues r := by
  rcases hlam.eq_or_lt with rfl | hlam_pos
  · rw [Real.sqrt_zero, zero_mul]
    exact (toEuclideanLin (Xᵀ * CFC.sqrt A)).singularValues_nonneg r
  · have hWW_psd : (lam • (W₁ * W₁ᵀ)).PosSemidef := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using
        (posSemidef_self_mul_conjTranspose W₁).smul hlam_pos.le
    have hA : A.PosSemidef :=
      Matrix.nonneg_iff_posSemidef.mp ((Matrix.nonneg_iff_posSemidef.mpr hWW_psd).trans hW)
    have hSt : (CFC.sqrt A)ᵀ = CFC.sqrt A := by
      rw [← conjTranspose_eq_transpose_of_trivial]
      exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq
    have hadj : (toEuclideanLin (Xᵀ * CFC.sqrt A)).singularValues r =
        (toEuclideanLin (CFC.sqrt A * X)).singularValues r := by
      have htr : Xᵀ * CFC.sqrt A = (CFC.sqrt A * X)ᴴ := by
        rw [conjTranspose_eq_transpose_of_trivial, transpose_mul, hSt]
      rw [htr, toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.singularValues_adjoint]
    rw [hadj]
    have hgram_loew := Matrix.le_iff.mp (smul_gram_le_transpose_mul_mul hW X)
    have hSX_gram : (CFC.sqrt A * X)ᵀ * (CFC.sqrt A * X) = Xᵀ * A * X := by
      rw [transpose_mul, hSt, Matrix.mul_assoc, ← Matrix.mul_assoc (CFC.sqrt A) (CFC.sqrt A) X,
        CFC.sqrt_mul_sqrt_self A hA.nonneg, ← Matrix.mul_assoc]
    have hpt : ∀ x : EuclideanSpace ℝ m,
        ‖toEuclideanLin (W₁ᵀ * X) x‖ ≤
          (Real.sqrt lam)⁻¹ * ‖toEuclideanLin (CFC.sqrt A * X) x‖ := fun x ↦ by
      classical
      have hnn := hgram_loew.dotProduct_mulVec_nonneg x.ofLp
      rw [star_trivial, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
        sub_nonneg, ← norm_toEuclideanLin_sq_eq_dotProduct, ← hSX_gram,
        ← norm_toEuclideanLin_sq_eq_dotProduct] at hnn
      have hsq : ‖toEuclideanLin (W₁ᵀ * X) x‖ ^ 2 ≤
          ((Real.sqrt lam)⁻¹ * ‖toEuclideanLin (CFC.sqrt A * X) x‖) ^ 2 := by
        rw [mul_pow, inv_pow, Real.sq_sqrt hlam_pos.le]
        exact (le_inv_mul_iff₀ hlam_pos).mpr hnn
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
    have hsv := LinearMap.singularValues_le_mul_of_norm_apply_le hpt r
    exact (le_inv_mul_iff₀ (Real.sqrt_pos.mpr hlam_pos)).mp hsv

/-- Orthogonal eigenvector matrix `W` of a symmetric positive semidefinite matrix
`A : Matrix (Fin n) (Fin n) ℝ` ordered by nonincreasing eigenvalues (`A = W * Λ * Wᵀ`). -/
noncomputable def sortedEigenmatrix {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) : Matrix (Fin n) (Fin n) ℝ :=
  let π : Fin n ≃ Fin n := (finCongr (Fintype.card_fin n)).symm.trans
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n))))
  (hA.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ).submatrix id π

/-- Definitional expansion of `sortedEigenmatrix`. -/
theorem sortedEigenmatrix_def {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) :
    sortedEigenmatrix hA =
      let π : Fin n ≃ Fin n := (finCongr (Fintype.card_fin n)).symm.trans
        (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n))))
      (hA.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ).submatrix id π := by rfl

/-- Column orthonormality `(sortedEigenmatrix hA)ᵀ * sortedEigenmatrix hA = 1`. -/
@[simp, grind =]
theorem transpose_sortedEigenmatrix_mul_self {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) : (sortedEigenmatrix hA)ᵀ * sortedEigenmatrix hA = 1 := by
  let U₀ : Matrix (Fin n) (Fin n) ℝ := hA.isHermitian.eigenvectorUnitary
  have hU₀ : U₀ᵀ * U₀ = 1 := by
    simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      (mem_unitaryGroup_iff'.mp hA.isHermitian.eigenvectorUnitary.property)
  let π : Fin n ≃ Fin n := (finCongr (Fintype.card_fin n)).symm.trans
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n))))
  rw [sortedEigenmatrix_def, show (U₀.submatrix id π)ᵀ * U₀.submatrix id π =
      (U₀ᵀ * U₀).submatrix π π by ext i j; simp [Matrix.mul_apply], hU₀]
  ext i j; simp [Matrix.one_apply, π.injective.eq_iff]

/-- Row orthonormality `sortedEigenmatrix hA * (sortedEigenmatrix hA)ᵀ = 1`. -/
@[simp, grind =]
theorem sortedEigenmatrix_mul_transpose_self {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) : sortedEigenmatrix hA * (sortedEigenmatrix hA)ᵀ = 1 :=
  _root_.mul_eq_one_comm.mp (transpose_sortedEigenmatrix_mul_self hA)

/-- Spectral decomposition `A = W * diagonal σ * Wᵀ` (decreasing singular values). -/
theorem sortedEigenmatrix_spec {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) :
    A = sortedEigenmatrix hA *
      diagonal (fun i : Fin n ↦ (toEuclideanLin A).singularValues i) *
      (sortedEigenmatrix hA)ᵀ := by
  let U₀ : Matrix (Fin n) (Fin n) ℝ := hA.isHermitian.eigenvectorUnitary
  let π : Fin n ≃ Fin n := (finCongr (Fintype.card_fin n)).symm.trans
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n))))
  have hd_eq (i : Fin n) :
      (toEuclideanLin A).singularValues i = hA.isHermitian.eigenvalues (π i) := by
    have hi : (i : ℕ) < Fintype.card (Fin n) := by rw [Fintype.card_fin]; exact i.isLt
    rw [singularValues_eq_eigenvalues₀ hA i hi]
    simp only [π, Equiv.trans_apply, IsHermitian.eigenvalues_apply_equivOfCardEq]; rfl
  have hspec : A = U₀ * diagonal hA.isHermitian.eigenvalues * U₀ᵀ := by
    simpa only [U₀, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, Function.id_comp] using
      hA.isHermitian.spectral_theorem
  rw [sortedEigenmatrix_def]
  conv_lhs => rw [hspec]
  ext a b
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [mul_diagonal, transpose_apply, submatrix_apply, id_eq, hd_eq]
  exact (Equiv.sum_comp π fun j ↦ U₀ a j * hA.isHermitian.eigenvalues j * U₀ b j).symm

/-- The `n × k` matrix `W₁` consisting of the first `k` orthonormal eigenvectors of a symmetric
positive semidefinite matrix `A : Matrix (Fin n) (Fin n) ℝ` in nonincreasing eigenvalue order. -/
noncomputable def topEigenvectors {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (hkn : k ≤ n) : Matrix (Fin n) (Fin k) ℝ :=
  (sortedEigenmatrix hA).submatrix id (Fin.castLE hkn)

/-- Definitional expansion of `topEigenvectors`. -/
theorem topEigenvectors_def {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (hkn : k ≤ n) :
    topEigenvectors hA hkn = (sortedEigenmatrix hA).submatrix id (Fin.castLE hkn) := by rfl

private lemma submatrix_sortedEigenmatrix_transpose_mul {n k l : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) (f : Fin k → Fin n) (g : Fin l → Fin n) :
    ((sortedEigenmatrix hA).submatrix id f)ᵀ * ((sortedEigenmatrix hA).submatrix id g) =
      ((sortedEigenmatrix hA)ᵀ * sortedEigenmatrix hA).submatrix f g := by
  ext i j; rw [Matrix.mul_apply, submatrix_apply, Matrix.mul_apply]; rfl

/-- Column orthonormality `(topEigenvectors hA hkn)ᵀ * topEigenvectors hA hkn = 1`. -/
@[simp, grind =]
theorem transpose_topEigenvectors_mul_self {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (hkn : k ≤ n) :
    (topEigenvectors hA hkn)ᵀ * topEigenvectors hA hkn = 1 := by
  rw [topEigenvectors_def, submatrix_sortedEigenmatrix_transpose_mul,
    transpose_sortedEigenmatrix_mul_self hA]
  ext i j
  rw [submatrix_apply, Matrix.one_apply, Matrix.one_apply]
  simp [(Fin.castLE_injective hkn).eq_iff]

/-- Loewner lower bound `W * diagonal d_low * Wᵀ ≤ A` from an entrywise eigenvalue minorant
`d_low` along `sortedEigenmatrix hA`. -/
theorem diag_lower_le_of_sortedEigenmatrix {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) (d_low : Fin n → ℝ)
    (hle : ∀ idx : Fin n, d_low idx ≤ (toEuclideanLin A).singularValues idx) :
    sortedEigenmatrix hA * diagonal d_low * (sortedEigenmatrix hA)ᵀ ≤ A := by
  rw [Matrix.le_iff]
  have hdiff : A - sortedEigenmatrix hA * diagonal d_low * (sortedEigenmatrix hA)ᵀ =
      sortedEigenmatrix hA *
        diagonal (fun idx : Fin n ↦ (toEuclideanLin A).singularValues idx - d_low idx) *
        (sortedEigenmatrix hA)ᴴ := by
    conv_lhs => enter [1]; rw [sortedEigenmatrix_spec hA]
    rw [conjTranspose_eq_transpose_of_trivial, ← Matrix.sub_mul, ← Matrix.mul_sub, ← diagonal_sub]
  rw [hdiff]
  exact (PosSemidef.diagonal fun idx ↦ sub_nonneg.mpr (hle idx)).mul_mul_conjTranspose_same
    (sortedEigenmatrix hA)

/-- Loewner lower bound `σ_{k-1}(A) • (W₁ * W₁ᵀ) ≤ A` for `1 ≤ k ≤ n`. -/
theorem smul_topEigenvectors_mul_transpose_le {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) {hkn : k ≤ n} (hk : 1 ≤ k) :
    ((toEuclideanLin A).singularValues (k - 1)) •
      (topEigenvectors hA hkn * (topEigenvectors hA hkn)ᵀ) ≤ A := by
  let W := sortedEigenmatrix hA
  let d_low : Fin n → ℝ := fun idx ↦
    if (idx : ℕ) < k then (toEuclideanLin A).singularValues (k - 1) else 0
  have hproj : ((toEuclideanLin A).singularValues (k - 1)) •
      (topEigenvectors hA hkn * (topEigenvectors hA hkn)ᵀ) = W * diagonal d_low * Wᵀ := by
    rw [topEigenvectors_def]
    ext a b
    have hlhs : (((toEuclideanLin A).singularValues (k - 1)) •
        (W.submatrix id (Fin.castLE hkn) * (W.submatrix id (Fin.castLE hkn))ᵀ)) a b =
        ∑ x : Fin k, (toEuclideanLin A).singularValues (k - 1) *
          (W a (Fin.castLE hkn x) * W b (Fin.castLE hkn x)) := by
      rw [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Finset.mul_sum]; rfl
    have hsplit : (W * diagonal d_low * Wᵀ) a b =
        ∑ x ∈ Finset.univ.filter (fun x : Fin n ↦ (x : ℕ) < k),
          (toEuclideanLin A).singularValues (k - 1) * (W a x * W b x) := by
      have hm : (W * diagonal d_low * Wᵀ) a b = ∑ x : Fin n, d_low x * (W a x * W b x) := by
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [mul_diagonal, transpose_apply]; ring
      rw [hm, Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      dsimp only [d_low]; split_ifs <;> ring
    rw [hlhs, hsplit]
    exact Finset.sum_bij (fun r _ ↦ Fin.castLE hkn r)
      (fun r _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.isLt⟩)
      (fun _ _ _ _ h ↦ Fin.castLE_injective hkn h)
      (fun x hx ↦ ⟨⟨x.1, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hproj]
  refine diag_lower_le_of_sortedEigenmatrix hA d_low fun idx ↦ ?_
  dsimp only [d_low]; split_ifs with hlt
  · exact (toEuclideanLin A).singularValues_antitone (by omega)
  · exact (toEuclideanLin A).singularValues_nonneg _

/-- **Top-eigenvector singular-value lower bound (Meier–Nakatsukasa)**: for `1 ≤ k`, `k ≤ n`,
and positive semidefinite `A : Matrix (Fin n) (Fin n) ℝ`,
`√(σ_{k-1}(A)) * σ_{k-1}((topEigenvectors hA hkn)ᵀ * X) ≤ σ_{k-1}(Xᵀ * CFC.sqrt A)`. -/
theorem sqrt_singularValues_mul_singularValues_topEigenvectors_le {n k : ℕ} {m : Type*}
    [Fintype m] [DecidableEq m] (hk : 1 ≤ k) (hkn : k ≤ n) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (X : Matrix (Fin n) m ℝ) :
    Real.sqrt ((toEuclideanLin A).singularValues (k - 1)) *
        (toEuclideanLin ((topEigenvectors hA hkn)ᵀ * X)).singularValues (k - 1) ≤
      (toEuclideanLin (Xᵀ * CFC.sqrt A)).singularValues (k - 1) :=
  sqrt_mul_singularValues_transpose_mul_le ((toEuclideanLin A).singularValues_nonneg _)
    (smul_topEigenvectors_mul_transpose_le hA hk) X (k - 1)

private lemma gram_sqrt_eq_transpose_mul_self {n k : Type*} [Fintype n]
    {A : Matrix n n ℝ} (hA : A.PosSemidef) (X : Matrix n k ℝ)
    [NonUnitalContinuousFunctionalCalculus ℝ (Matrix n n ℝ) IsSelfAdjoint] :
    Xᵀ * A * X = (Xᵀ * CFC.sqrt A) * (Xᵀ * CFC.sqrt A)ᵀ := by
  have hSt : (CFC.sqrt A)ᵀ = CFC.sqrt A := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq
  calc Xᵀ * A * X = Xᵀ * (CFC.sqrt A * CFC.sqrt A) * X := by
        rw [CFC.sqrt_mul_sqrt_self A hA.nonneg]
    _ = (Xᵀ * CFC.sqrt A) * (Xᵀ * CFC.sqrt A)ᵀ := by
        rw [transpose_mul, transpose_transpose, hSt]; simp only [Matrix.mul_assoc]

private lemma singularValues_sqrt_pos_of_topEigenvectors {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) {X : Matrix (Fin n) (Fin k) ℝ}
    (hσA : 0 < (toEuclideanLin A).singularValues (k - 1))
    (hσW : 0 < (toEuclideanLin ((topEigenvectors hA hkn)ᵀ * X)).singularValues (k - 1)) :
    0 < Real.sqrt ((toEuclideanLin A).singularValues (k - 1)) *
        (toEuclideanLin ((topEigenvectors hA hkn)ᵀ * X)).singularValues (k - 1) ∧
      Real.sqrt ((toEuclideanLin A).singularValues (k - 1)) *
          (toEuclideanLin ((topEigenvectors hA hkn)ᵀ * X)).singularValues (k - 1) ≤
        (toEuclideanLin (Xᵀ * CFC.sqrt A)).singularValues (Fintype.card (Fin k) - 1) := by
  rw [Fintype.card_fin]
  exact ⟨mul_pos (Real.sqrt_pos.mpr hσA) hσW,
    sqrt_singularValues_mul_singularValues_topEigenvectors_le hk hkn hA X⟩

/-- Positive definiteness of `Xᵀ * A * X` whenever `0 < σ_{k-1}(A)` and `0 < σ_{k-1}(W₁ᵀ * X)`. -/
theorem posDef_transpose_mul_self_of_topEigenvectors {n k : ℕ} (hk : 1 ≤ k)
    (hkn : k ≤ n) {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef)
    {X : Matrix (Fin n) (Fin k) ℝ} (hσA : 0 < (toEuclideanLin A).singularValues (k - 1))
    (hσW : 0 < (toEuclideanLin ((topEigenvectors hA hkn)ᵀ * X)).singularValues (k - 1)) :
    (Xᵀ * A * X).PosDef := by
  obtain ⟨hp, hle⟩ := singularValues_sqrt_pos_of_topEigenvectors hk hkn hA hσA hσW
  rw [gram_sqrt_eq_transpose_mul_self hA X]
  exact posDef_self_mul_transpose_of_pos_singularValues (by simp [hk]) (lt_of_lt_of_le hp hle)

/-- Spectral norm bound on `(Xᵀ * A * X)⁻¹` via `σ_{k-1}(A)` and `σ_{k-1}(W₁ᵀ * X)`. -/
theorem l2_opNorm_inv_transpose_mul_self_le_of_topEigenvectors {n k : ℕ} (hk : 1 ≤ k)
    (hkn : k ≤ n) {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef)
    {X : Matrix (Fin n) (Fin k) ℝ} (hσA : 0 < (toEuclideanLin A).singularValues (k - 1))
    (hσW : 0 < (toEuclideanLin ((topEigenvectors hA hkn)ᵀ * X)).singularValues (k - 1)) :
    ‖(Xᵀ * A * X)⁻¹‖ ≤
      ((toEuclideanLin A).singularValues (k - 1) *
        (toEuclideanLin ((topEigenvectors hA hkn)ᵀ * X)).singularValues (k - 1) ^ 2)⁻¹ := by
  obtain ⟨hp, hle⟩ := singularValues_sqrt_pos_of_topEigenvectors hk hkn hA hσA hσW
  have hM := lt_of_lt_of_le hp hle
  rw [gram_sqrt_eq_transpose_mul_self hA X,
    l2_opNorm_inv_self_mul_transpose_of_pos_singularValues (by simp [hk]) hM, Fintype.card_fin]
  rw [Fintype.card_fin] at hle
  have hinv := pow_le_pow_left₀ (inv_nonneg.mpr (lt_of_lt_of_le hp hle).le) (inv_anti₀ hp hle) 2
  refine hinv.trans_eq ?_
  rw [inv_pow, mul_pow, Real.sq_sqrt hσA.le]

/-- **Deterministic Meier–Nakatsukasa weighted pseudoinverse bound**: for `1 ≤ k ≤ n`, PSD `A`
with `0 < σ_{k-1}(A)`, and `0 < σ_{k-1}(W₁ᵀ * X)`,
`‖weightedPinv A X‖ ≤ √(l2PinvCondNumber (A.truncatedSVD k)) / σ_{k-1}(W₁ᵀ * X)`. -/
theorem l2_opNorm_weightedPinv_le_of_topEigenvectors {n k : ℕ} (hk : 1 ≤ k)
    (hkn : k ≤ n) {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef)
    {X : Matrix (Fin n) (Fin k) ℝ} (hσA : 0 < (toEuclideanLin A).singularValues (k - 1))
    (hσW : 0 < (toEuclideanLin ((topEigenvectors hA hkn)ᵀ * X)).singularValues (k - 1)) :
    ‖weightedPinv A X‖ ≤
      Real.sqrt (l2PinvCondNumber (A.truncatedSVD k)) /
        (toEuclideanLin ((topEigenvectors hA hkn)ᵀ * X)).singularValues (k - 1) := by
  obtain ⟨hp, hle⟩ := singularValues_sqrt_pos_of_topEigenvectors hk hkn hA hσA hσW
  have hM := lt_of_lt_of_le hp hle
  rw [Fintype.card_fin] at hle
  calc ‖weightedPinv A X‖
      ≤ Real.sqrt (l2PinvCondNumber (A.truncatedSVD (Fintype.card (Fin k)))) *
          weightedPinvGapRatio A X (Fintype.card (Fin k)) :=
          l2_opNorm_weightedPinv_le_sqrt_cond_mul_gapRatio hA (by simp [hk]) hM
    _ = Real.sqrt (l2PinvCondNumber (A.truncatedSVD k)) *
          (Real.sqrt ((toEuclideanLin A).singularValues (k - 1)) /
            (toEuclideanLin (Xᵀ * CFC.sqrt A)).singularValues (k - 1)) := by
          rw [Fintype.card_fin, weightedPinvGapRatio_def]
    _ ≤ Real.sqrt (l2PinvCondNumber (A.truncatedSVD k)) *
          (Real.sqrt ((toEuclideanLin A).singularValues (k - 1)) /
            (Real.sqrt ((toEuclideanLin A).singularValues (k - 1)) *
              (toEuclideanLin ((topEigenvectors hA hkn)ᵀ * X)).singularValues (k - 1))) := by
          gcongr
    _ = Real.sqrt (l2PinvCondNumber (A.truncatedSVD k)) /
          (toEuclideanLin ((topEigenvectors hA hkn)ᵀ * X)).singularValues (k - 1) := by
          field_simp [(Real.sqrt_pos.mpr hσA).ne', hσW.ne']

end SubspaceAndTopEigenvectors

end Papers.arxiv_2205_13355
