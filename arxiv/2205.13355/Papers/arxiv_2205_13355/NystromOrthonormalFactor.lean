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

public import Papers.arxiv_2205_13355.NystromPerturbation

import PaperLib.Probability.RandomMatrix.GaussianSketchBounds
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Measurable
import TauCeti.Analysis.Matrix.SingularValues

/-!
# QR / Orthonormal-Factor Weighted Pseudoinverse Bounds and Canonical Polar Factors

Formalization of the QR / orthonormal-factor weighted pseudoinverse and inverse core Gram scaling
bounds, deterministic unshifted QR Nyström perturbation bounds, and the canonical Borel-measurable
polar orthonormal factor `orthonormalFactor` (with exact column orthonormality, polar
factorization, Nyström sketch invariance, and almost sure Gaussian nonsingularity) accompanying
Section 2 of Erin Carson and Ieva Daužickaitė, *Single-Pass Nyström Approximation in Mixed
Precision* (`arXiv:2205.13355v3`, `main_arxiv.tex`).

## Main declarations

- **QR / orthonormal-factor scaling & deterministic error bounds**: `l2_opNorm_right_factor_eq`,
  `isUnit_right_factor_of_posDef_transpose_mul_self`, `posDef_transpose_mul_self_of_mul_eq`,
  `isUnit_right_factor_of_topEigenvectors`, `posDef_transpose_mul_self_qr_of_topEigenvectors`,
  `l2_opNorm_weightedPinv_qr_le`, `l2_opNorm_inv_transpose_mul_self_qr_le`,
  `l2_opNorm_sub_add_nystromFirstOrderPerturb_qr_le`,
  `l2_opNorm_sub_perturbedPsdNystromApprox_qr_le`.
- **Canonical measurable polar orthonormal factor**: `orthonormalFactor`,
  `transpose_orthonormalFactor_mul_self`, `orthonormalFactor_mul_sqrt`,
  `posDef_transpose_mul_self_sketch_of_topEigenvectors`,
  `orthonormalFactor_mul_sqrt_of_topEigenvectors`, `psdNystromApprox_orthonormalFactor_eq`,
  `psdNystromError_orthonormalFactor_eq`, `ae_posDef_transpose_mul_self_stdGaussianMatrix`,
  `exists_mul_eq_of_orthonormalFactor_ae`, `ae_psdNystromApprox_orthonormalFactor_eq`,
  `ae_psdNystromError_orthonormalFactor_eq`, `measurable_orthonormalFactor`,
  `integral_l2_opNorm_psdNystromError_orthonormalFactor_eq`,
  `integral_l2_opNorm_psdNystromError_orthonormalFactor_le_inf`,
  `integral_l2_opNorm_psdNystromError_orthonormalFactor_le_eigenvalues₀`.
-/

public section

namespace Papers.arxiv_2205_13355

open Matrix MeasureTheory
open scoped MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace

/-! ### 1. QR / Orthonormal-Factor Weighted Pseudoinverse & Perturbation Bounds -/

section QROrthonormalFactorBounds

/-- For `G = Q * R` with `Qᵀ * Q = 1`, `‖R‖ = ‖G‖` and `‖Rᵀ‖ = ‖G‖`. -/
theorem l2_opNorm_right_factor_eq {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    {G Q : Matrix n k ℝ} {R : Matrix k k ℝ} (hG : G = Q * R) (hQ : Qᵀ * Q = 1) :
    ‖R‖ = ‖G‖ ∧ ‖Rᵀ‖ = ‖G‖ := by
  have hgram : Gᴴ * G = Rᴴ * R := by
    rw [conjTranspose_eq_transpose_of_trivial, conjTranspose_eq_transpose_of_trivial, hG,
      transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Qᵀ Q R, hQ, Matrix.one_mul]
  have hsq : ‖R‖ ^ 2 = ‖G‖ ^ 2 := by
    rw [sq, sq, ← l2_opNorm_conjTranspose_mul_self R, ← hgram, l2_opNorm_conjTranspose_mul_self G]
  have hR_eq : ‖R‖ = ‖G‖ := (sq_eq_sq₀ (norm_nonneg R) (norm_nonneg G)).mp hsq
  have hRt_eq : ‖Rᵀ‖ = ‖R‖ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using l2_opNorm_conjTranspose R
  exact ⟨hR_eq, hRt_eq.trans hR_eq⟩

/-- If `G = Q * R` and `(Gᵀ * A * G).PosDef`, then `IsUnit R`. -/
theorem isUnit_right_factor_of_posDef_transpose_mul_self {n k : Type*} [Fintype n] [Fintype k]
    [DecidableEq k] {A : Matrix n n ℝ} {G Q : Matrix n k ℝ} {R : Matrix k k ℝ}
    (hG : G = Q * R) (hGAG : (Gᵀ * A * G).PosDef) : IsUnit R := by
  have hdet_eq : (Gᵀ * A * G).det = R.det * (Qᵀ * A * Q).det * R.det := by
    rw [show Gᵀ * A * G = Rᵀ * (Qᵀ * A * Q) * R by
      rw [hG, transpose_mul]; simp only [Matrix.mul_assoc], det_mul, det_mul, det_transpose]
  have hGAG_det : IsUnit (Gᵀ * A * G).det := (isUnit_iff_isUnit_det _).mp hGAG.isUnit
  exact (isUnit_iff_isUnit_det R).mpr <| Ne.isUnit fun h0 ↦ by
    rw [h0, zero_mul, zero_mul] at hdet_eq; exact hGAG_det.ne_zero hdet_eq

/-- If `G = Q * R` and `(Gᵀ * A * G).PosDef`, then `(Qᵀ * A * Q).PosDef`. -/
theorem posDef_transpose_mul_self_of_mul_eq {n k : Type*} [Fintype n] [Fintype k]
    {A : Matrix n n ℝ} {G Q : Matrix n k ℝ} {R : Matrix k k ℝ}
    (hG : G = Q * R) (hGAG : (Gᵀ * A * G).PosDef) : (Qᵀ * A * Q).PosDef := by
  classical
  have hR : IsUnit R := isUnit_right_factor_of_posDef_transpose_mul_self hG hGAG
  have hdetR : IsUnit R.det := (isUnit_iff_isUnit_det R).mp hR
  have hQ_eq : Q = G * R⁻¹ := by rw [hG, Matrix.mul_assoc, mul_nonsing_inv R hdetR, Matrix.mul_one]
  rw [show Qᵀ * A * Q = (R⁻¹)ᴴ * (Gᵀ * A * G) * R⁻¹ by
    rw [conjTranspose_eq_transpose_of_trivial, hQ_eq, transpose_mul]; simp only [Matrix.mul_assoc]]
  exact hGAG.conjTranspose_mul_mul_same
    (mulVec_injective_iff_isUnit.mpr (isUnit_nonsing_inv_iff.mpr hR))

/-- Nonsingularity of `R` in `G = Q * R` when `0 < σ_{k-1}(A)` and `0 < σ_{k-1}(W₁ᵀ * G)`. -/
theorem isUnit_right_factor_of_topEigenvectors {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef)
    (hσA : 0 < (toEuclideanLin A).singularValues (k - 1))
    {G Q : Matrix (Fin n) (Fin k) ℝ} {R : Matrix (Fin k) (Fin k) ℝ} (hG : G = Q * R)
    (hσW : 0 < (toEuclideanLin ((topEigenvectors hA hkn)ᵀ * G)).singularValues (k - 1)) :
    IsUnit R :=
  isUnit_right_factor_of_posDef_transpose_mul_self hG
    (posDef_transpose_mul_self_of_topEigenvectors hk hkn hA hσA hσW)

/-- Positive definiteness of `Qᵀ * A * Q` for `G = Q * R` when `0 < σ_{k-1}(A)` and
`0 < σ_{k-1}(W₁ᵀ * G)`. -/
theorem posDef_transpose_mul_self_qr_of_topEigenvectors {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef)
    (hσA : 0 < (toEuclideanLin A).singularValues (k - 1))
    {G Q : Matrix (Fin n) (Fin k) ℝ} {R : Matrix (Fin k) (Fin k) ℝ} (hG : G = Q * R)
    (hσW : 0 < (toEuclideanLin ((topEigenvectors hA hkn)ᵀ * G)).singularValues (k - 1)) :
    (Qᵀ * A * Q).PosDef :=
  posDef_transpose_mul_self_of_mul_eq hG
    (posDef_transpose_mul_self_of_topEigenvectors hk hkn hA hσA hσW)

/-- **QR-factorized weighted pseudoinverse bound**: for `1 ≤ k ≤ n`, PSD `A` with `0 < σ_{k-1}(A)`,
and `G = Q * R` with `Qᵀ * Q = 1` and `0 < σ_{k-1}(W₁ᵀ * G)`,
`‖weightedPinv A Q‖ ≤ √(l2PinvCondNumber (A.truncatedSVD k)) * ‖G‖ / σ_{k-1}(W₁ᵀ * G)`. -/
theorem l2_opNorm_weightedPinv_qr_le {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef)
    (hσA : 0 < (toEuclideanLin A).singularValues (k - 1))
    {G Q : Matrix (Fin n) (Fin k) ℝ} {R : Matrix (Fin k) (Fin k) ℝ}
    (hG : G = Q * R) (hQ : Qᵀ * Q = 1)
    (hσW : 0 < (toEuclideanLin ((topEigenvectors hA hkn)ᵀ * G)).singularValues (k - 1)) :
    ‖weightedPinv A Q‖ ≤ Real.sqrt (l2PinvCondNumber (A.truncatedSVD k)) * ‖G‖ /
      (toEuclideanLin ((topEigenvectors hA hkn)ᵀ * G)).singularValues (k - 1) := by
  have hGAG := posDef_transpose_mul_self_of_topEigenvectors hk hkn hA hσA hσW
  have hR := isUnit_right_factor_of_posDef_transpose_mul_self hG hGAG
  rw [weightedPinv_eq_mul_transpose_of_mul_eq hG hR hGAG.isUnit]
  calc ‖weightedPinv A G * Rᵀ‖ ≤ ‖weightedPinv A G‖ * ‖G‖ := by
        simpa only [(l2_opNorm_right_factor_eq hG hQ).2] using
          l2_opNorm_mul (weightedPinv A G) Rᵀ
    _ ≤ (Real.sqrt (l2PinvCondNumber (A.truncatedSVD k)) /
          (toEuclideanLin ((topEigenvectors hA hkn)ᵀ * G)).singularValues (k - 1)) * ‖G‖ :=
        mul_le_mul_of_nonneg_right
          (l2_opNorm_weightedPinv_le_of_topEigenvectors hk hkn hA hσA hσW) (norm_nonneg G)
    _ = _ := div_mul_eq_mul_div _ _ _

/-- **QR-factorized inverse core Gram norm bound**:
`‖(Qᵀ * A * Q)⁻¹‖ ≤ ‖G‖ ^ 2 / (σ_{k-1}(A) * σ_{k-1}(W₁ᵀ * G) ^ 2)`. -/
theorem l2_opNorm_inv_transpose_mul_self_qr_le {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef)
    (hσA : 0 < (toEuclideanLin A).singularValues (k - 1))
    {G Q : Matrix (Fin n) (Fin k) ℝ} {R : Matrix (Fin k) (Fin k) ℝ}
    (hG : G = Q * R) (hQ : Qᵀ * Q = 1)
    (hσW : 0 < (toEuclideanLin ((topEigenvectors hA hkn)ᵀ * G)).singularValues (k - 1)) :
    ‖(Qᵀ * A * Q)⁻¹‖ ≤ ‖G‖ ^ 2 / ((toEuclideanLin A).singularValues (k - 1) *
      (toEuclideanLin ((topEigenvectors hA hkn)ᵀ * G)).singularValues (k - 1) ^ 2) := by
  have hGAG := posDef_transpose_mul_self_of_topEigenvectors hk hkn hA hσA hσW
  have hdetR :=
    (isUnit_iff_isUnit_det R).mp (isUnit_right_factor_of_posDef_transpose_mul_self hG hGAG)
  have hdetGAG : IsUnit (Gᵀ * A * G).det := (isUnit_iff_isUnit_det _).mp hGAG.isUnit
  have hQ_eq : Q = G * R⁻¹ := by rw [hG, Matrix.mul_assoc, mul_nonsing_inv R hdetR, Matrix.mul_one]
  have hQAQ_inv : (Qᵀ * A * Q)⁻¹ = R * (Gᵀ * A * G)⁻¹ * Rᵀ := inv_eq_right_inv <| by
    calc (Qᵀ * A * Q) * (R * (Gᵀ * A * G)⁻¹ * Rᵀ)
        = (R⁻¹)ᵀ * (Gᵀ * A * G) * (R⁻¹ * R) * (Gᵀ * A * G)⁻¹ * Rᵀ := by
            rw [hQ_eq, transpose_mul]; simp only [Matrix.mul_assoc]
      _ = (R⁻¹)ᵀ * ((Gᵀ * A * G) * (Gᵀ * A * G)⁻¹) * Rᵀ := by
            rw [nonsing_inv_mul R hdetR, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by
            rw [mul_nonsing_inv _ hdetGAG, Matrix.mul_one, ← transpose_mul,
              mul_nonsing_inv R hdetR, transpose_one]
  obtain ⟨hR_norm, hRt_norm⟩ := l2_opNorm_right_factor_eq hG hQ
  rw [hQAQ_inv]
  calc ‖R * (Gᵀ * A * G)⁻¹ * Rᵀ‖ ≤ ‖(Gᵀ * A * G)⁻¹‖ * ‖G‖ ^ 2 := by
        refine ((l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right
          (l2_opNorm_mul R _) (norm_nonneg _))).trans_eq ?_
        rw [hR_norm, hRt_norm]; ring
    _ ≤ ((toEuclideanLin A).singularValues (k - 1) *
          (toEuclideanLin ((topEigenvectors hA hkn)ᵀ * G)).singularValues (k - 1) ^ 2)⁻¹ *
          ‖G‖ ^ 2 :=
        mul_le_mul_of_nonneg_right
          (l2_opNorm_inv_transpose_mul_self_le_of_topEigenvectors hk hkn hA hσA hσW) (sq_nonneg _)
    _ = _ := inv_mul_eq_div _ _

/-- **Deterministic first-order QR Nyström total-error bound** for any `Δ` satisfying
`‖Δ‖ ≤ nystromFinPrecEstimate c n u_p A`. -/
theorem l2_opNorm_sub_add_nystromFirstOrderPerturb_qr_le {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef)
    (hσA : 0 < (toEuclideanLin A).singularValues (k - 1))
    {G Q : Matrix (Fin n) (Fin k) ℝ} {R : Matrix (Fin k) (Fin k) ℝ}
    (hG : G = Q * R) (hQ : Qᵀ * Q = 1)
    (hσW : 0 < (toEuclideanLin ((topEigenvectors hA hkn)ᵀ * G)).singularValues (k - 1))
    {c u_p : ℝ} {Δ : Matrix (Fin n) (Fin k) ℝ} (hΔ : ‖Δ‖ ≤ nystromFinPrecEstimate c n u_p A) :
    ‖A - (psdNystromApprox A Q + nystromFirstOrderPerturb A Q Δ)‖ ≤
      ‖psdNystromError A Q‖ +
        nystromFinPrecEstimate c n u_p A *
          (Real.sqrt (l2PinvCondNumber (A.truncatedSVD k)) * ‖G‖ /
            (toEuclideanLin ((topEigenvectors hA hkn)ᵀ * G)).singularValues (k - 1)) *
          (2 + Real.sqrt (l2PinvCondNumber (A.truncatedSVD k)) * ‖G‖ /
            (toEuclideanLin ((topEigenvectors hA hkn)ᵀ * G)).singularValues (k - 1)) := by
  let W := weightedPinv A Q
  let B := Real.sqrt (l2PinvCondNumber (A.truncatedSVD k)) * ‖G‖ /
    (toEuclideanLin ((topEigenvectors hA hkn)ᵀ * G)).singularValues (k - 1)
  have hW_le : ‖W‖ ≤ B := l2_opNorm_weightedPinv_qr_le hk hkn hA hσA hG hQ hσW
  have hpoly : 2 * ‖W‖ + ‖W‖ ^ 2 ≤ B * (2 + B) := by
    linarith [pow_le_pow_left₀ (norm_nonneg W) hW_le 2, show 2 * B + B ^ 2 = B * (2 + B) by ring]
  have hprod : (2 * ‖W‖ + ‖W‖ ^ 2) * ‖Δ‖ ≤ nystromFinPrecEstimate c n u_p A * B * (2 + B) :=
    (mul_le_mul hpoly hΔ (norm_nonneg Δ) (le_trans (by positivity) hpoly)).trans_eq (by ring)
  exact (l2_opNorm_sub_add_nystromFirstOrderPerturb_le A hQ Δ).trans (add_le_add le_rfl hprod)

/-- **Deterministic nonlinear QR Nyström total-error bound** under
`‖Δ‖ ≤ nystromFinPrecEstimate c n u_p A` and `‖(Qᵀ * A * Q)⁻¹‖ * ‖Δ‖ ≤ 1 / 2`. -/
theorem l2_opNorm_sub_perturbedPsdNystromApprox_qr_le {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef)
    (hσA : 0 < (toEuclideanLin A).singularValues (k - 1))
    {G Q : Matrix (Fin n) (Fin k) ℝ} {R : Matrix (Fin k) (Fin k) ℝ}
    (hG : G = Q * R) (hQ : Qᵀ * Q = 1)
    (hσW : 0 < (toEuclideanLin ((topEigenvectors hA hkn)ᵀ * G)).singularValues (k - 1))
    {c u_p : ℝ} {Δ : Matrix (Fin n) (Fin k) ℝ} (hΔ : ‖Δ‖ ≤ nystromFinPrecEstimate c n u_p A)
    (hΔ_half : ‖(Qᵀ * A * Q)⁻¹‖ * ‖Δ‖ ≤ 1 / 2) :
    ‖A - perturbedPsdNystromApprox A Q Δ‖ ≤
      ‖psdNystromError A Q‖ +
        nystromFinPrecEstimate c n u_p A *
          (1 + 4 * (Real.sqrt (l2PinvCondNumber (A.truncatedSVD k)) * ‖G‖ /
              (toEuclideanLin ((topEigenvectors hA hkn)ᵀ * G)).singularValues (k - 1)) +
            2 * (Real.sqrt (l2PinvCondNumber (A.truncatedSVD k)) * ‖G‖ /
              (toEuclideanLin ((topEigenvectors hA hkn)ᵀ * G)).singularValues (k - 1)) ^ 2) := by
  let W := weightedPinv A Q
  let B := Real.sqrt (l2PinvCondNumber (A.truncatedSVD k)) * ‖G‖ /
    (toEuclideanLin ((topEigenvectors hA hkn)ᵀ * G)).singularValues (k - 1)
  have hQAQ_pd := posDef_transpose_mul_self_qr_of_topEigenvectors hk hkn hA hσA hG hσW
  have hW_le : ‖W‖ ≤ B := l2_opNorm_weightedPinv_qr_le hk hkn hA hσA hG hQ hσW
  have hpoly : 1 + 4 * ‖W‖ + 2 * ‖W‖ ^ 2 ≤ 1 + 4 * B + 2 * B ^ 2 := by
    linarith [pow_le_pow_left₀ (norm_nonneg W) hW_le 2]
  have hprod : (1 + 4 * ‖W‖ + 2 * ‖W‖ ^ 2) * ‖Δ‖ ≤
      nystromFinPrecEstimate c n u_p A * (1 + 4 * B + 2 * B ^ 2) :=
    (mul_le_mul hpoly hΔ (norm_nonneg Δ) (le_trans (by positivity) hpoly)).trans_eq (mul_comm _ _)
  exact (l2_opNorm_sub_perturbedPsdNystromApprox_le_of_half hA.isHermitian.isSymm hQAQ_pd hQ
    hΔ_half).trans (add_le_add le_rfl hprod)
end QROrthonormalFactorBounds

/-! ### 2. Canonical Borel-Measurable Polar Orthonormal Factor -/

section CanonicalOrthonormalFactor

/-- Canonical Borel-measurable **polar orthonormal factor** of `G : Matrix (Fin n) (Fin k) ℝ`
(`k ≤ n`), equal to `G * (CFC.sqrt (Gᵀ * G)).pinv` when `(Gᵀ * G).PosDef` and to the leading
`n × k` coordinate embedding otherwise. -/
noncomputable def orthonormalFactor {n k : ℕ} (hkn : k ≤ n) (G : Matrix (Fin n) (Fin k) ℝ) :
    Matrix (Fin n) (Fin k) ℝ :=
  @ite _ ((Gᵀ * G).PosDef) (Classical.propDecidable _)
    (G * (CFC.sqrt (Gᵀ * G)).pinv)
    ((1 : Matrix (Fin n) (Fin n) ℝ).submatrix id (Fin.castLE hkn))

/-- Definitional expansion of `orthonormalFactor`. -/
theorem orthonormalFactor_def {n k : ℕ} (hkn : k ≤ n) (G : Matrix (Fin n) (Fin k) ℝ) :
    orthonormalFactor hkn G =
      @ite _ ((Gᵀ * G).PosDef) (Classical.propDecidable _)
        (G * (CFC.sqrt (Gᵀ * G)).pinv)
        ((1 : Matrix (Fin n) (Fin n) ℝ).submatrix id (Fin.castLE hkn)) := by rfl

private lemma isUnit_cfcSqrt_of_posDef {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ} (hM : M.PosDef) :
    IsUnit (CFC.sqrt M) := by
  have hsq : CFC.sqrt M * CFC.sqrt M = M := CFC.sqrt_mul_sqrt_self M hM.posSemidef.nonneg
  have hM_det : IsUnit M.det := (isUnit_iff_isUnit_det M).mp hM.isUnit
  refine (isUnit_iff_isUnit_det _).mpr <| Ne.isUnit fun h0 ↦ ?_
  have hd : M.det = (CFC.sqrt M).det * (CFC.sqrt M).det := by
    conv_lhs => rw [← hsq]
    exact det_mul _ _
  rw [h0, zero_mul] at hd; exact hM_det.ne_zero hd

/-- Unconditional column orthonormality
`(orthonormalFactor hkn G)ᵀ * orthonormalFactor hkn G = 1`. -/
@[simp, grind =]
theorem transpose_orthonormalFactor_mul_self {n k : ℕ} (hkn : k ≤ n)
    (G : Matrix (Fin n) (Fin k) ℝ) :
    (orthonormalFactor hkn G)ᵀ * orthonormalFactor hkn G = 1 := by
  rw [orthonormalFactor_def]; split_ifs with hpd
  · let S : Matrix (Fin k) (Fin k) ℝ := CFC.sqrt (Gᵀ * G)
    have hS_unit : IsUnit S := isUnit_cfcSqrt_of_posDef hpd
    have hdetS : IsUnit S.det := (isUnit_iff_isUnit_det S).mp hS_unit
    have hSt : Sᵀ = S := by
      rw [← conjTranspose_eq_transpose_of_trivial]
      exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Gᵀ * G))).isHermitian.eq
    have hSS : S * S = Gᵀ * G := CFC.sqrt_mul_sqrt_self (Gᵀ * G) hpd.posSemidef.nonneg
    change (G * S.pinv)ᵀ * (G * S.pinv) = 1
    rw [IsUnit.pinv_eq_inv hS_unit, transpose_mul, transpose_nonsing_inv, hSt]
    calc (S⁻¹ * Gᵀ) * (G * S⁻¹) = S⁻¹ * (Gᵀ * G) * S⁻¹ := by simp only [Matrix.mul_assoc]
      _ = (S⁻¹ * S) * (S * S⁻¹) := by rw [← hSS]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [nonsing_inv_mul S hdetS, mul_nonsing_inv S hdetS, Matrix.mul_one]
  · ext i j; simp [Matrix.mul_apply, Matrix.one_apply, (Fin.castLE_injective hkn).eq_iff]

/-- When `(Gᵀ * G).PosDef`, `orthonormalFactor hkn G * CFC.sqrt (Gᵀ * G) = G` and
`IsUnit (CFC.sqrt (Gᵀ * G))`. -/
theorem orthonormalFactor_mul_sqrt {n k : ℕ} (hkn : k ≤ n) {G : Matrix (Fin n) (Fin k) ℝ}
    (hpd : (Gᵀ * G).PosDef) :
    orthonormalFactor hkn G * CFC.sqrt (Gᵀ * G) = G ∧ IsUnit (CFC.sqrt (Gᵀ * G)) := by
  let S : Matrix (Fin k) (Fin k) ℝ := CFC.sqrt (Gᵀ * G)
  have hS_unit : IsUnit S := isUnit_cfcSqrt_of_posDef hpd
  have hdetS : IsUnit S.det := (isUnit_iff_isUnit_det S).mp hS_unit
  refine ⟨?_, hS_unit⟩
  rw [orthonormalFactor_def]; split_ifs
  rw [IsUnit.pinv_eq_inv hS_unit, Matrix.mul_assoc, nonsing_inv_mul S hdetS, Matrix.mul_one]

/-- Positive definiteness of `Gᵀ * G` whenever `1 ≤ k ≤ n` and `0 < σ_{k-1}(W₁ᵀ * G)`. -/
theorem posDef_transpose_mul_self_sketch_of_topEigenvectors {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) {G : Matrix (Fin n) (Fin k) ℝ}
    (hσW : 0 < (toEuclideanLin ((topEigenvectors hA hkn)ᵀ * G)).singularValues (k - 1)) :
    (Gᵀ * G).PosDef := by
  let M : Matrix (Fin k) (Fin k) ℝ := (topEigenvectors hA hkn)ᵀ * G
  have hMM : (M * Mᵀ).PosDef :=
    posDef_self_mul_transpose_of_pos_singularValues (by simp [hk]) (by simpa [M] using hσW)
  have hM_unit : IsUnit M := (isUnit_iff_isUnit_det M).mpr <| Ne.isUnit fun h0 ↦ by
    have hd : (M * Mᵀ).det = 0 := by rw [det_mul, h0, zero_mul]
    exact ((isUnit_iff_isUnit_det _).mp hMM.isUnit).ne_zero hd
  have hG_inj : Function.Injective G.mulVec := fun x y hxy ↦
    (mulVec_injective_iff_isUnit.mpr hM_unit)
      (by dsimp only [M]; rw [← mulVec_mulVec, ← mulVec_mulVec, hxy])
  simpa only [conjTranspose_eq_transpose_of_trivial] using PosDef.conjTranspose_mul_self G hG_inj

/-- Polar factorization `orthonormalFactor hkn G * CFC.sqrt (Gᵀ * G) = G` when
`0 < σ_{k-1}(W₁ᵀ * G)`. -/
theorem orthonormalFactor_mul_sqrt_of_topEigenvectors {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) {G : Matrix (Fin n) (Fin k) ℝ}
    (hσW : 0 < (toEuclideanLin ((topEigenvectors hA hkn)ᵀ * G)).singularValues (k - 1)) :
    orthonormalFactor hkn G * CFC.sqrt (Gᵀ * G) = G ∧ IsUnit (CFC.sqrt (Gᵀ * G)) :=
  orthonormalFactor_mul_sqrt hkn (posDef_transpose_mul_self_sketch_of_topEigenvectors hk hkn hA hσW)

/-- Invariance `psdNystromApprox A (orthonormalFactor hkn G) = psdNystromApprox A G` when
`0 < σ_{k-1}(W₁ᵀ * G)`. -/
theorem psdNystromApprox_orthonormalFactor_eq {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) {G : Matrix (Fin n) (Fin k) ℝ}
    (hσW : 0 < (toEuclideanLin ((topEigenvectors hA hkn)ᵀ * G)).singularValues (k - 1)) :
    psdNystromApprox A (orthonormalFactor hkn G) = psdNystromApprox A G := by
  obtain ⟨hmul, hunit⟩ := orthonormalFactor_mul_sqrt_of_topEigenvectors hk hkn hA hσW
  conv_rhs => rw [← hmul]
  exact (psdNystromApprox_mul_of_isUnit hA (orthonormalFactor hkn G) hunit).symm

/-- Invariance `psdNystromError A (orthonormalFactor hkn G) = psdNystromError A G` when
`0 < σ_{k-1}(W₁ᵀ * G)`. -/
theorem psdNystromError_orthonormalFactor_eq {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) {G : Matrix (Fin n) (Fin k) ℝ}
    (hσW : 0 < (toEuclideanLin ((topEigenvectors hA hkn)ᵀ * G)).singularValues (k - 1)) :
    psdNystromError A (orthonormalFactor hkn G) = psdNystromError A G := by
  rw [psdNystromError_def, psdNystromError_def,
    psdNystromApprox_orthonormalFactor_eq hk hkn hA hσW]

/-- Almost sure positive definiteness of `Gᵀ * G` under `stdGaussianMatrix n k` when `k ≤ n`. -/
theorem ae_posDef_transpose_mul_self_stdGaussianMatrix {n k : ℕ} (hkn : k ≤ n) :
    ∀ᵐ G ∂(TauCeti.Probability.stdGaussianMatrix n k), (Gᵀ * G).PosDef := by
  have hmp_tr : MeasurePreserving
      (Matrix.transpose : Matrix (Fin n) (Fin k) ℝ → Matrix (Fin k) (Fin n) ℝ)
      (TauCeti.Probability.stdGaussianMatrix n k) (TauCeti.Probability.stdGaussianMatrix k n) :=
    ⟨continuous_id.matrix_transpose.measurable,
      TauCeti.Probability.map_transpose_stdGaussianMatrix n k⟩
  filter_upwards [hmp_tr.quasiMeasurePreserving.tendsto_ae
    (TauCeti.Probability.ae_posDef_mul_transpose_stdGaussianMatrix hkn)] with G hG
  have hG' : (Gᵀ * (Gᵀ)ᵀ).PosDef := hG
  simpa only [transpose_transpose] using hG'

/-- Almost surely under `stdGaussianMatrix n k` (`k ≤ n`), `G` factors as
`orthonormalFactor hkn G * R` for a nonsingular `R : Matrix (Fin k) (Fin k) ℝ`. -/
theorem exists_mul_eq_of_orthonormalFactor_ae {n k : ℕ} (hkn : k ≤ n) :
    ∀ᵐ G ∂(TauCeti.Probability.stdGaussianMatrix n k),
      ∃ R : Matrix (Fin k) (Fin k) ℝ, IsUnit R ∧ G = orthonormalFactor hkn G * R := by
  filter_upwards [ae_posDef_transpose_mul_self_stdGaussianMatrix hkn] with G hpd
  obtain ⟨hmul, hunit⟩ := orthonormalFactor_mul_sqrt hkn hpd
  exact ⟨CFC.sqrt (Gᵀ * G), hunit, hmul.symm⟩

/-- Almost-sure Nyström approximation invariance
`psdNystromApprox A (orthonormalFactor hkn G) = psdNystromApprox A G` under
`stdGaussianMatrix n k` when `k ≤ n` and `A.PosSemidef`. -/
theorem ae_psdNystromApprox_orthonormalFactor_eq {n k : ℕ} (hkn : k ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) :
    ∀ᵐ G ∂(TauCeti.Probability.stdGaussianMatrix n k),
      psdNystromApprox A (orthonormalFactor hkn G) = psdNystromApprox A G := by
  filter_upwards [exists_mul_eq_of_orthonormalFactor_ae hkn] with G ⟨R, hR, hGR⟩
  conv_rhs => rw [hGR]
  exact (psdNystromApprox_mul_of_isUnit hA (orthonormalFactor hkn G) hR).symm

/-- Almost-sure Nyström error invariance
`psdNystromError A (orthonormalFactor hkn G) = psdNystromError A G` under
`stdGaussianMatrix n k` when `k ≤ n` and `A.PosSemidef`. -/
theorem ae_psdNystromError_orthonormalFactor_eq {n k : ℕ} (hkn : k ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) :
    ∀ᵐ G ∂(TauCeti.Probability.stdGaussianMatrix n k),
      psdNystromError A (orthonormalFactor hkn G) = psdNystromError A G := by
  filter_upwards [ae_psdNystromApprox_orthonormalFactor_eq hkn hA] with G hG
  rw [psdNystromError_def, psdNystromError_def, hG]

/-- Borel measurability of `orthonormalFactor hkn`. -/
@[fun_prop] theorem measurable_orthonormalFactor {n k : ℕ} (hkn : k ≤ n) :
    Measurable (orthonormalFactor hkn) := by
  classical
  rw [show orthonormalFactor hkn = fun G : Matrix (Fin n) (Fin k) ℝ ↦
      if (Gᵀ * G).PosDef then G * (CFC.sqrt (Gᵀ * G)).pinv
      else (1 : Matrix (Fin n) (Fin n) ℝ).submatrix id (Fin.castLE hkn) from
    funext (orthonormalFactor_def hkn)]
  have hgram : Measurable fun G : Matrix (Fin n) (Fin k) ℝ ↦ Gᵀ * G :=
    (continuous_id.matrix_transpose.matrix_mul continuous_id).measurable
  exact Measurable.ite (TauCeti.measurableSet_setOfPred_posDef.preimage hgram)
    (TauCeti.measurable_matrix_mul.comp
      (measurable_id.prodMk (measurable_pinv.comp (CFC.measurable_sqrt.comp hgram))))
    measurable_const

/-- **Expected Gaussian Nyström error invariance for `orthonormalFactor`**: for `k ≤ n` and
positive semidefinite `A`, `𝔼[‖psdNystromError A (orthonormalFactor hkn G)‖] =
𝔼[‖psdNystromError A G‖]`. -/
theorem integral_l2_opNorm_psdNystromError_orthonormalFactor_eq {n k : ℕ} (hkn : k ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) :
    ∫ G : Matrix (Fin n) (Fin k) ℝ, ‖psdNystromError A (orthonormalFactor hkn G)‖
        ∂(TauCeti.Probability.stdGaussianMatrix n k) =
      ∫ G : Matrix (Fin n) (Fin k) ℝ, ‖psdNystromError A G‖
        ∂(TauCeti.Probability.stdGaussianMatrix n k) :=
  integral_l2_opNorm_psdNystromError_qr_eq hkn hA
    ((exists_mul_eq_of_orthonormalFactor_ae hkn).mono fun _ ⟨R, _, hGR⟩ ↦ ⟨R, hGR⟩)

/-- **Frangella–Tropp–Udell expected error bound (eq. (2.4)) for
Algorithm 2.1's orthonormal QR factor `orthonormalFactor`**: for `4 ≤ k ≤ n` and positive
semidefinite `A`, `𝔼[‖psdNystromError A (orthonormalFactor hkn G)‖]` satisfies the exact
`min_{2 ≤ p ≤ k - 2}` spectral bound. -/
theorem integral_l2_opNorm_psdNystromError_orthonormalFactor_le_inf {n k : ℕ} (hk : 4 ≤ k)
    (hkn : k ≤ n) {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) :
    ∫ G : Matrix (Fin n) (Fin k) ℝ, ‖psdNystromError A (orthonormalFactor hkn G)‖
        ∂(TauCeti.Probability.stdGaussianMatrix n k) ≤
      (Finset.Icc 2 (k - 2)).inf' (Finset.nonempty_Icc.mpr (by omega)) fun p ↦
        (1 + 2 * ((k - p : ℕ) : ℝ) / ((p : ℝ) - 1)) * (toEuclideanLin A).singularValues (k - p) +
          (2 * Real.exp 1 ^ 2 * (k : ℝ) / ((p : ℝ) ^ 2 - 1)) *
            ∑ j ∈ Finset.Ico (k - p) n, (toEuclideanLin A).singularValues j :=
  integral_l2_opNorm_psdNystromError_qr_le_inf hk hA (measurable_orthonormalFactor hkn)
    ((exists_mul_eq_of_orthonormalFactor_ae hkn).mono fun _ ⟨R, _, hGR⟩ ↦ ⟨R, hGR⟩)

/-- **Frangella–Tropp–Udell expected error bound on `orthonormalFactor` in terms of
`eigenvalues₀`**: for `2 ≤ p ≤ k ≤ n`, positive semidefinite `A`, and
`k - p < Fintype.card (Fin n)`, `𝔼[‖psdNystromError A (orthonormalFactor hkn G)‖]` is bounded by
the `p`-oversampled FTU formula in `hA.isHermitian.eigenvalues₀`. -/
theorem integral_l2_opNorm_psdNystromError_orthonormalFactor_le_eigenvalues₀ {n k p : ℕ}
    (hp : 2 ≤ p) (hpk : p ≤ k) (hkn : k ≤ n) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (hqp : k - p < Fintype.card (Fin n)) :
    ∫ G : Matrix (Fin n) (Fin k) ℝ, ‖psdNystromError A (orthonormalFactor hkn G)‖
        ∂(TauCeti.Probability.stdGaussianMatrix n k) ≤
      (1 + 2 * ((k - p : ℕ) : ℝ) / ((p : ℝ) - 1)) * hA.isHermitian.eigenvalues₀ ⟨k - p, hqp⟩ +
        (2 * Real.exp 1 ^ 2 * (k : ℝ) / ((p : ℝ) ^ 2 - 1)) *
          ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card (Fin n)) ↦ k - p ≤ (i : ℕ)),
            hA.isHermitian.eigenvalues₀ i := by
  rw [integral_l2_opNorm_psdNystromError_orthonormalFactor_eq hkn hA]
  exact integral_l2_opNorm_psdNystromError_stdGaussianMatrix_le_eigenvalues₀ hp hpk hA hqp

end CanonicalOrthonormalFactor

end Papers.arxiv_2205_13355
