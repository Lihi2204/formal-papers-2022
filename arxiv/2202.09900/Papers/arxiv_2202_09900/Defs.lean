module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shalosh B. Ekhad, Doron Zeilberger, "A
   Linear Time, and Constant Space, Algorithm to Compute the Mixed Moments of the Multivariate
   Normal Distributions", arXiv:2202.09900, https://arxiv.org/abs/2202.09900. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Moments.Isserlis
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Distributions.Gaussian.Density
public import TauCeti.Probability.Distributions.Gaussian.Moments

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Definitions, Rescaling, Change of Variables, and Symbolic Moments for `arXiv:2202.09900`

Core definitions and elementary identities from Ekhad and Zeilberger (arXiv:2202.09900):
multivariate normal probability density function and mixed moments, variance rescaling to unit
diagonal, change of variables `C = B * Bᵀ` to the standard normal, 1D Gaussian moments, and the
polynomial/semiring-valued symbolic mixed moment `symMixedMoment` via Isserlis pair partitions.

## Main declarations

- `Papers.arxiv_2202_09900.paperMultivariateNormalPDF`: explicit multivariate normal density
  `exp (-xᵀ C⁻¹ x / 2) / √((2π)^k det C)`.
- `Papers.arxiv_2202_09900.paperMultivariateNormalPDF_eq_multivariateGaussianPDFReal`:
  identification with `TauCeti.Probability.multivariateGaussianPDFReal 0 C` for `C.PosDef`.
- `Papers.arxiv_2202_09900.mixedMoment`: mixed moment
  `M_C(m) = ∫ x, ∏ i, x i ^ m i ∂(multivariateGaussian 0 C)`.
- `Papers.arxiv_2202_09900.mixedMoment_eq_integral_density`: density integral formula for
  `mixedMoment C m` when `C.PosDef`.
- `Papers.arxiv_2202_09900.rescaleCovMatrix`: correlation rescaling `C i j / (√(C i i) √(C j j))`
  and moment scaling theorem `mixedMoment_eq_prod_sqrt_mul_rescaleCovMatrix`.
- `Papers.arxiv_2202_09900.mixedMoment_eq_integral_stdGaussian_of_eq_mul_transpose`: change of
  variables `C = B * Bᵀ` to `stdGaussian`.
- `Papers.arxiv_2202_09900.integral_pow_mul_exp_neg_half_sq_odd` and
  `Papers.arxiv_2202_09900.integral_pow_mul_exp_neg_half_sq_even`: 1D Gaussian moments.
- `Papers.arxiv_2202_09900.symMixedMoment`: semiring-valued symbolic mixed moment via pair
  partitions (`Finpartition.IsPairing`), coinciding with `mixedMoment C m` when `C.PosSemidef`.

## Source correspondence

- `main.tex`: lines 71–94 (density, rescaling, mixed moments,
  change of variables, 1D Gaussian moments) and lines 48–50, 95–116, 170–183 (symbolic moments).

## Formalization Notes

None.
-/

@[expose] public section

open Finset MeasureTheory Matrix ProbabilityTheory
open scoped BigOperators Nat Real RealInnerProductSpace

namespace Papers.arxiv_2202_09900

/-! ### 1. Multivariate Normal Density and Mixed Moments -/

/-- The paper's explicit formula for the centered `k`-variate normal probability density function
`f_C(x) = exp (-1/2 xᵀ C⁻¹ x) / √((2π)^k det C)`. -/
noncomputable def paperMultivariateNormalPDF {k : ℕ} (C : Matrix (Fin k) (Fin k) ℝ)
    (x : EuclideanSpace ℝ (Fin k)) : ℝ :=
  Real.exp (-(x.ofLp ⬝ᵥ C⁻¹.mulVec x.ofLp) / 2) / Real.sqrt ((2 * Real.pi) ^ k * C.det)

theorem paperMultivariateNormalPDF_def {k : ℕ} (C : Matrix (Fin k) (Fin k) ℝ)
    (x : EuclideanSpace ℝ (Fin k)) :
    paperMultivariateNormalPDF C x =
      Real.exp (-(x.ofLp ⬝ᵥ C⁻¹.mulVec x.ofLp) / 2) /
        Real.sqrt ((2 * Real.pi) ^ k * C.det) := rfl

/-- When `C` is positive definite, `paperMultivariateNormalPDF C` agrees everywhere with
`TauCeti.Probability.multivariateGaussianPDFReal 0 C`. -/
theorem paperMultivariateNormalPDF_eq_multivariateGaussianPDFReal {k : ℕ}
    {C : Matrix (Fin k) (Fin k) ℝ} (hC : C.PosDef) (x : EuclideanSpace ℝ (Fin k)) :
    paperMultivariateNormalPDF C x = TauCeti.Probability.multivariateGaussianPDFReal 0 C x := by
  have hdet : 0 < C.det := hC.det_pos
  have hpi : 0 < (2 * Real.pi) ^ k := pow_pos (by positivity) k
  rw [paperMultivariateNormalPDF_def, TauCeti.Probability.multivariateGaussianPDFReal_def]
  have hnorm1 : (2 * Real.pi) ^ (-(Fintype.card (Fin k) : ℝ) / 2) =
      (Real.sqrt ((2 * Real.pi) ^ k))⁻¹ := by
    rw [Fintype.card_fin, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      ← Real.rpow_neg (by positivity)]
    congr 1; ring
  have hnorm2 : C.det ^ (-(1 : ℝ) / 2) = (Real.sqrt C.det)⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hdet.le]
    congr 1; ring
  have hsqrt : Real.sqrt ((2 * Real.pi) ^ k * C.det) =
      Real.sqrt ((2 * Real.pi) ^ k) * Real.sqrt C.det :=
    Real.sqrt_mul hpi.le C.det
  have hquad : ⟪x - 0, C⁻¹.toEuclideanLin (x - 0)⟫ = x.ofLp ⬝ᵥ C⁻¹.mulVec x.ofLp := by
    simp only [sub_zero, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      Matrix.toLpLin_apply]
    exact dotProduct_comm (C⁻¹ *ᵥ x.ofLp) x.ofLp
  dsimp only
  rw [hnorm1, hnorm2, hsqrt, hquad, div_eq_mul_inv, mul_inv, neg_div]
  ring

/-- The mixed moment `M_C(m_1, ..., m_k)` of the centered `k`-variate normal distribution
`multivariateGaussian 0 C`. -/
noncomputable def mixedMoment {k : ℕ} (C : Matrix (Fin k) (Fin k) ℝ) (m : Fin k → ℕ) : ℝ :=
  ∫ x : EuclideanSpace ℝ (Fin k), (∏ i : Fin k, x i ^ m i) ∂(multivariateGaussian 0 C)

theorem mixedMoment_def {k : ℕ} (C : Matrix (Fin k) (Fin k) ℝ) (m : Fin k → ℕ) :
    mixedMoment C m =
      ∫ x : EuclideanSpace ℝ (Fin k), (∏ i : Fin k, x i ^ m i) ∂(multivariateGaussian 0 C) :=
  rfl

@[simp]
theorem mixedMoment_zero {k : ℕ} (C : Matrix (Fin k) (Fin k) ℝ) :
    mixedMoment C 0 = 1 := by
  simp [mixedMoment_def]

/-- When `C` is positive definite, `mixedMoment C m` equals the Lebesgue integral of the monomial
against `paperMultivariateNormalPDF C`. -/
theorem mixedMoment_eq_integral_density {k : ℕ} {C : Matrix (Fin k) (Fin k) ℝ}
    (hC : C.PosDef) (m : Fin k → ℕ) :
    mixedMoment C m =
      ∫ x : EuclideanSpace ℝ (Fin k),
        (∏ i : Fin k, x i ^ m i) * paperMultivariateNormalPDF C x := by
  rw [mixedMoment_def, TauCeti.Probability.multivariateGaussian_eq_withDensity hC 0,
    integral_withDensity_eq_integral_toReal_smul
      (TauCeti.Probability.measurable_multivariateGaussianPDF 0 C)
      (ae_of_all _ fun x ↦ TauCeti.Probability.multivariateGaussianPDF_lt_top 0 C x)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [TauCeti.Probability.toReal_multivariateGaussianPDF,
    paperMultivariateNormalPDF_eq_multivariateGaussianPDFReal hC x, smul_eq_mul, mul_comm]

/-! ### 2. Rescaling Variances to Unit Diagonal -/

/-- Rescale a covariance matrix `C` by its diagonal standard deviations so all diagonal entries
become `1` (whenever `0 < C i i`). -/
noncomputable def rescaleCovMatrix {k : ℕ} (C : Matrix (Fin k) (Fin k) ℝ) :
    Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j ↦ C i j / (Real.sqrt (C i i) * Real.sqrt (C j j))

theorem rescaleCovMatrix_apply {k : ℕ} (C : Matrix (Fin k) (Fin k) ℝ) (i j : Fin k) :
    rescaleCovMatrix C i j = C i j / (Real.sqrt (C i i) * Real.sqrt (C j j)) := rfl

@[simp]
theorem rescaleCovMatrix_diag {k : ℕ} {C : Matrix (Fin k) (Fin k) ℝ}
    (hdiag : ∀ i : Fin k, 0 < C i i) (i : Fin k) :
    rescaleCovMatrix C i i = 1 := by
  rw [rescaleCovMatrix_apply, Real.mul_self_sqrt (hdiag i).le, div_self (hdiag i).ne']

/-- Rescaling preserves positive semidefiniteness. -/
theorem rescaleCovMatrix_posSemidef {k : ℕ} {C : Matrix (Fin k) (Fin k) ℝ}
    (hC : C.PosSemidef) : (rescaleCovMatrix C).PosSemidef := by
  let D : Matrix (Fin k) (Fin k) ℝ := Matrix.diagonal fun i ↦ (Real.sqrt (C i i))⁻¹
  have hD : rescaleCovMatrix C = D * C * Dᴴ := by
    ext i j
    simp [D, rescaleCovMatrix_apply, div_eq_mul_inv, mul_assoc, mul_comm]
  rw [hD]
  exact hC.mul_mul_conjTranspose_same D

/-- Rescaling preserves positive definiteness. -/
theorem rescaleCovMatrix_posDef {k : ℕ} {C : Matrix (Fin k) (Fin k) ℝ}
    (hC : C.PosDef) : (rescaleCovMatrix C).PosDef := by
  let D : Matrix (Fin k) (Fin k) ℝ := Matrix.diagonal fun i ↦ (Real.sqrt (C i i))⁻¹
  have hD : rescaleCovMatrix C = D * C * Dᴴ := by
    ext i j
    simp [D, rescaleCovMatrix_apply, div_eq_mul_inv, mul_assoc, mul_comm]
  have hD_inj : Function.Injective (fun v ↦ v ᵥ* D) := by
    intro v w hvw
    ext i
    have hi := congrFun hvw i
    have hdiag_i : 0 < C i i := hC.diag_pos
    have hpos : (Real.sqrt (C i i))⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_ne_zero'.mpr hdiag_i)
    simpa [D, Matrix.vecMul_diagonal, hpos] using hi
  rw [hD]
  exact hC.mul_mul_conjTranspose_same hD_inj

private lemma adjoint_toEuclideanCLM {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) :
    ContinuousLinearMap.adjoint (Matrix.toEuclideanCLM (𝕜 := ℝ) M) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) Mᵀ := by
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_right ℝ
  intro v
  rw [ContinuousLinearMap.adjoint_inner_left]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    Matrix.toEuclideanCLM_apply_apply]
  change (M *ᵥ v.ofLp) ⬝ᵥ u.ofLp = v.ofLp ⬝ᵥ (Mᵀ *ᵥ u.ofLp)
  rw [dotProduct_comm (M *ᵥ v.ofLp) u.ofLp, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose]
  exact dotProduct_comm _ _

/-- Rescaling moments to unit-diagonal covariance:
`M_C(m) = (∏ i, (√(C_{ii}))^{m_i}) * M_{\tilde{C}}(m)`. -/
theorem mixedMoment_eq_prod_sqrt_mul_rescaleCovMatrix {k : ℕ} {C : Matrix (Fin k) (Fin k) ℝ}
    (hC : C.PosSemidef) (hdiag : ∀ i : Fin k, 0 < C i i) (m : Fin k → ℕ) :
    mixedMoment C m = (∏ i : Fin k, Real.sqrt (C i i) ^ m i) *
      mixedMoment (rescaleCovMatrix C) m := by
  let D : Matrix (Fin k) (Fin k) ℝ := Matrix.diagonal fun i ↦ Real.sqrt (C i i)
  let L : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) D
  have hmap : (multivariateGaussian 0 (rescaleCovMatrix C)).map L = multivariateGaussian 0 C := by
    apply IsGaussian.ext
    · simp only [id_eq, integral_id_multivariateGaussian]
      rw [ContinuousLinearMap.integral_id_map IsGaussian.integrable_id,
        integral_id_multivariateGaussian, map_zero]
    · ext u v
      rw [covarianceBilin_map IsGaussian.memLp_two_id,
        covarianceBilin_multivariateGaussian (rescaleCovMatrix_posSemidef hC),
        covarianceBilin_multivariateGaussian hC]
      have hD_prod : D * rescaleCovMatrix C * D = C := by
        ext i j
        have hi : Real.sqrt (C i i) ≠ 0 := Real.sqrt_ne_zero'.mpr (hdiag i)
        have hj : Real.sqrt (C j j) ≠ 0 := Real.sqrt_ne_zero'.mpr (hdiag j)
        simp only [D, rescaleCovMatrix_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
        field_simp [hi, hj]
      have hLadj : L.adjoint = Matrix.toEuclideanCLM (𝕜 := ℝ) D := by
        simpa [L, D, Matrix.diagonal_transpose] using adjoint_toEuclideanCLM D
      have hLu : (L.adjoint u).ofLp = D.mulVec u.ofLp := by
        rw [hLadj, Matrix.toEuclideanCLM_apply]
        exact Matrix.ofLp_toLpLin (p := 2) (q := 2) D u
      have hLv : (L.adjoint v).ofLp = D.mulVec v.ofLp := by
        rw [hLadj, Matrix.toEuclideanCLM_apply]
        exact Matrix.ofLp_toLpLin (p := 2) (q := 2) D v
      rw [hLu, hLv]
      have hDT : Dᵀ = D := Matrix.diagonal_transpose _
      calc D *ᵥ u.ofLp ⬝ᵥ (rescaleCovMatrix C) *ᵥ (D *ᵥ v.ofLp)
          = D *ᵥ u.ofLp ⬝ᵥ ((rescaleCovMatrix C * D) *ᵥ v.ofLp) := by
            rw [Matrix.mulVec_mulVec]
        _ = (u.ofLp ᵥ* Dᵀ) ⬝ᵥ ((rescaleCovMatrix C * D) *ᵥ v.ofLp) := by
            rw [← Matrix.vecMul_transpose]
        _ = u.ofLp ⬝ᵥ (D * (rescaleCovMatrix C * D)) *ᵥ v.ofLp := by
            rw [hDT, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
        _ = u.ofLp ⬝ᵥ C *ᵥ v.ofLp := by
            rw [← Matrix.mul_assoc, hD_prod]
  rw [mixedMoment_def, ← hmap, integral_map (by fun_prop) (by fun_prop), mixedMoment_def,
    ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  have hLx (i : Fin k) : (L x) i = Real.sqrt (C i i) * x i := by
    rw [Matrix.toEuclideanCLM_apply_apply]
    simp [D, Matrix.diagonal_apply]
  simp_rw [hLx, mul_pow, Finset.prod_mul_distrib]

/-! ### 3. Change of Variables `C = B * Bᵀ` and 1D Gaussian Moments -/

/-- Change of variables `C = B * Bᵀ`: `M_C(m)` equals the integral of
`∏ i, (∑ j, B_{ij} x_j)^{m_i}` against the standard multivariate Gaussian `stdGaussian`. -/
theorem mixedMoment_eq_integral_stdGaussian_of_eq_mul_transpose {k : ℕ}
    {C B : Matrix (Fin k) (Fin k) ℝ} (hCB : C = B * Bᵀ) (m : Fin k → ℕ) :
    mixedMoment C m =
      ∫ x : EuclideanSpace ℝ (Fin k),
        (∏ i : Fin k, (∑ j : Fin k, B i j * x j) ^ m i)
          ∂(stdGaussian (EuclideanSpace ℝ (Fin k))) := by
  let L : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) B
  have hC : C.PosSemidef := by
    rw [hCB]
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.PosSemidef.one (n := Fin k) (R := ℝ)).mul_mul_conjTranspose_same B
  have hmap : (stdGaussian (EuclideanSpace ℝ (Fin k))).map L = multivariateGaussian 0 C := by
    apply IsGaussian.ext
    · simp only [id_eq, integral_id_multivariateGaussian]
      rw [ContinuousLinearMap.integral_id_map IsGaussian.integrable_id, integral_id_stdGaussian,
        map_zero]
    · ext u v
      rw [covarianceBilin_map IsGaussian.memLp_two_id, covarianceBilin_stdGaussian,
        covarianceBilin_multivariateGaussian hC]
      have hadj : L.adjoint = Matrix.toEuclideanCLM (𝕜 := ℝ) Bᵀ := adjoint_toEuclideanCLM B
      simp only [innerSL_apply_apply ℝ, hadj]
      have hLu : (Matrix.toEuclideanCLM (𝕜 := ℝ) Bᵀ u).ofLp = Bᵀ.mulVec u.ofLp := by
        rw [Matrix.toEuclideanCLM_apply]
        exact Matrix.ofLp_toLpLin (p := 2) (q := 2) Bᵀ u
      have hLv : (Matrix.toEuclideanCLM (𝕜 := ℝ) Bᵀ v).ofLp = Bᵀ.mulVec v.ofLp := by
        rw [Matrix.toEuclideanCLM_apply]
        exact Matrix.ofLp_toLpLin (p := 2) (q := 2) Bᵀ v
      change ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) Bᵀ u, Matrix.toEuclideanCLM (𝕜 := ℝ) Bᵀ v⟫ =
        u.ofLp ⬝ᵥ C.mulVec v.ofLp
      rw [PiLp.inner_apply]
      simp_rw [RCLike.inner_apply, conj_trivial]
      rw [hLu, hLv]
      calc ∑ x, (Bᵀ *ᵥ v.ofLp) x * (Bᵀ *ᵥ u.ofLp) x
          = (Bᵀ *ᵥ v.ofLp) ⬝ᵥ (Bᵀ *ᵥ u.ofLp) := rfl
        _ = (Bᵀ *ᵥ u.ofLp) ⬝ᵥ (Bᵀ *ᵥ v.ofLp) := dotProduct_comm _ _
        _ = (u.ofLp ᵥ* B) ⬝ᵥ (Bᵀ *ᵥ v.ofLp) := by rw [← Matrix.vecMul_transpose,
            Matrix.transpose_transpose]
        _ = u.ofLp ⬝ᵥ C *ᵥ v.ofLp := by
            rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, ← hCB]
  rw [mixedMoment_def, ← hmap, integral_map (by fun_prop) (by fun_prop)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  have hLx (i : Fin k) : (L x) i = ∑ j : Fin k, B i j * x j :=
    Matrix.toEuclideanCLM_apply_apply B x i
  simp_rw [hLx]

/-- Integral representation against `(2π)^{-k/2} exp(-‖x‖^2 / 2)` for `C = B * Bᵀ`. -/
theorem mixedMoment_eq_integral_exp_neg_half_normSq {k : ℕ}
    {C B : Matrix (Fin k) (Fin k) ℝ} (hCB : C = B * Bᵀ) (m : Fin k → ℕ) :
    mixedMoment C m =
      (2 * Real.pi) ^ (-(k : ℝ) / 2) *
        ∫ x : EuclideanSpace ℝ (Fin k),
          (∏ i : Fin k, (∑ j : Fin k, B i j * x j) ^ m i) * Real.exp (-‖x‖ ^ 2 / 2) := by
  rw [mixedMoment_eq_integral_stdGaussian_of_eq_mul_transpose hCB m,
    TauCeti.Probability.stdGaussian_eq_withDensity,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [Fintype.card_fin, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  ring

/-- Odd 1D Gaussian moment integral `∫ x^r exp(-x^2/2) dx = 0`. -/
theorem integral_pow_mul_exp_neg_half_sq_odd {r : ℕ} (hr : Odd r) :
    ∫ x : ℝ, x ^ r * Real.exp (-x ^ 2 / 2) = 0 := by
  obtain ⟨n, rfl⟩ := hr
  have h : ∫ x : ℝ, x ^ (2 * n + 1) ∂(gaussianReal 0 1) = 0 := by
    simpa [centralMoment] using
      TauCeti.Probability.centralMoment_id_two_mul_add_one_gaussianReal 0 1 n
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero] at h
  have hrew : ∫ x : ℝ, gaussianPDFReal 0 1 x • x ^ (2 * n + 1) =
      (Real.sqrt (2 * Real.pi))⁻¹ * ∫ x : ℝ, x ^ (2 * n + 1) * Real.exp (-x ^ 2 / 2) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one, div_eq_mul_inv, smul_eq_mul]
    ring
  rw [hrew] at h
  have hpi : (Real.sqrt (2 * Real.pi))⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_ne_zero'.mpr (by positivity))
  exact (mul_eq_zero.mp h).resolve_left hpi

private lemma even_doubleFactorial_eq_factorial_div (n : ℕ) :
    ((2 * n - 1 : ℕ)‼ : ℝ) = ((2 * n)! : ℝ) / (2 ^ n * (n ! : ℝ)) := by
  induction n with
  | zero => simp [Nat.doubleFactorial]
  | succ n ih =>
    rcases n with _ | m
    · simp [Nat.doubleFactorial]
    · have h1 : 2 * (m + 1 + 1) - 1 = (2 * (m + 1) - 1) + 2 := by omega
      have h2 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
      have hsucc : ((2 * (m + 1 + 1) - 1 : ℕ)‼ : ℝ) =
          ((2 * m + 3 : ℕ) : ℝ) * ((2 * (m + 1) - 1 : ℕ)‼ : ℝ) := by
        rw [h1, h2, Nat.doubleFactorial_add_two]
        push_cast; ring
      have hfac : ((2 * (m + 1 + 1))! : ℝ) =
          (2 * (m : ℝ) + 4) * (2 * (m : ℝ) + 3) * ((2 * (m + 1))! : ℝ) := by
        rw [show 2 * (m + 1 + 1) = (2 * m + 3) + 1 by ring, Nat.factorial_succ,
          show 2 * m + 3 = (2 * m + 2) + 1 by ring, Nat.factorial_succ,
          show 2 * m + 2 = 2 * (m + 1) by ring]
        push_cast; ring
      rw [hsucc, ih, hfac, Nat.factorial_succ (m + 1), pow_succ]
      push_cast
      have hne : ((m + 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      field_simp [hne]
      ring

/-- Even 1D Gaussian moment integral
`∫ x^r exp(-x^2/2) dx = √(2π) * r! / (2^{r/2} (r/2)!)`. -/
theorem integral_pow_mul_exp_neg_half_sq_even {r : ℕ} (hr : Even r) :
    ∫ x : ℝ, x ^ r * Real.exp (-x ^ 2 / 2) =
      Real.sqrt (2 * Real.pi) * ((r ! : ℝ) / (2 ^ (r / 2) * ((r / 2)! : ℝ))) := by
  obtain ⟨n, rfl⟩ := even_iff_exists_two_mul.mp hr
  have h : ∫ x : ℝ, x ^ (2 * n) ∂(gaussianReal 0 1) = ((2 * n - 1 : ℕ)‼ : ℝ) := by
    simpa using TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal 0 1 n
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero] at h
  have hrew : ∫ x : ℝ, gaussianPDFReal 0 1 x • x ^ (2 * n) =
      (Real.sqrt (2 * Real.pi))⁻¹ * ∫ x : ℝ, x ^ (2 * n) * Real.exp (-x ^ 2 / 2) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one, div_eq_mul_inv, smul_eq_mul]
    ring
  rw [hrew] at h
  have hpi : Real.sqrt (2 * Real.pi) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
  have heq : ∫ x : ℝ, x ^ (2 * n) * Real.exp (-x ^ 2 / 2) =
      Real.sqrt (2 * Real.pi) * ((2 * n - 1 : ℕ)‼ : ℝ) := by
    calc ∫ x : ℝ, x ^ (2 * n) * Real.exp (-x ^ 2 / 2)
        = Real.sqrt (2 * Real.pi) * ((Real.sqrt (2 * Real.pi))⁻¹ *
            ∫ x : ℝ, x ^ (2 * n) * Real.exp (-x ^ 2 / 2)) := by
          rw [← mul_assoc, mul_inv_cancel₀ hpi, one_mul]
      _ = Real.sqrt (2 * Real.pi) * ((2 * n - 1 : ℕ)‼ : ℝ) := by rw [h]
  rw [heq, even_doubleFactorial_eq_factorial_div n, Nat.mul_div_right n two_pos]

/-- Standard 1D normal moment `∫ x^r dN(0,1)`. -/
theorem integral_pow_gaussianReal_zero_one (r : ℕ) :
    ∫ x : ℝ, x ^ r ∂(gaussianReal 0 1) = if Even r then ((r - 1)‼ : ℝ) else 0 := by
  rcases Nat.even_or_odd r with hr | hr
  · obtain ⟨n, rfl⟩ := even_iff_exists_two_mul.mp hr
    simp only [even_two_mul, ↓reduceIte]
    simpa using TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal 0 1 n
  · obtain ⟨n, rfl⟩ := hr
    simp only [Nat.not_even_two_mul_add_one, ↓reduceIte]
    simpa [centralMoment] using
      TauCeti.Probability.centralMoment_id_two_mul_add_one_gaussianReal 0 1 n

/-! ### 4. Symbolic Mixed Moments via Isserlis Pair Partitions -/

/-- Canonical index type `(i, j)` for the `∑ i, m i` factors of the monomial `x^m`. -/
abbrev MomIdx {k : ℕ} (m : Fin k → ℕ) := Σ i : Fin k, Fin (m i)

private lemma momIdxRank_injective {k : ℕ} {m : Fin k → ℕ} :
    Function.Injective (fun p : MomIdx m ↦ (toLex (p.1, (p.2 : ℕ)) : Fin k ×ₗ ℕ)) := by
  rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
  have h' : (i₁, (j₁ : ℕ)) = (i₂, (j₂ : ℕ)) := ofLex_inj.mpr h
  obtain ⟨rfl, hj⟩ := Prod.ext_iff.mp h'
  exact Sigma.ext rfl (heq_of_eq (Fin.ext hj))

/-- Block covariance weight `C (min B).1 (max B).1` for a nonempty block `B` of `MomIdx m`. -/
def blockCovWeight {R : Type*} [CommSemiring R] {k : ℕ} (C : Matrix (Fin k) (Fin k) R)
    {m : Fin k → ℕ} (B : Finset (MomIdx m)) : R :=
  let S : Finset (Fin k ×ₗ ℕ) := B.image fun p ↦ toLex (p.1, (p.2 : ℕ))
  if h : S.Nonempty then C (ofLex (S.min' h)).1 (ofLex (S.max' h)).1 else 1

theorem blockCovWeight_def {R : Type*} [CommSemiring R] {k : ℕ} (C : Matrix (Fin k) (Fin k) R)
    {m : Fin k → ℕ} (B : Finset (MomIdx m)) :
    blockCovWeight C B =
      if h : (B.image fun p ↦ toLex (p.1, (p.2 : ℕ))).Nonempty then
        C (ofLex ((B.image fun p ↦ toLex (p.1, (p.2 : ℕ))).min' h)).1
          (ofLex ((B.image fun p ↦ toLex (p.1, (p.2 : ℕ))).max' h)).1
      else 1 :=
  rfl

theorem blockCovWeight_pair {R : Type*} [CommSemiring R] {k : ℕ} {C : Matrix (Fin k) (Fin k) R}
    (hCsym : C.IsSymm) {m : Fin k → ℕ} {u v : MomIdx m} (huv : u ≠ v) :
    blockCovWeight C ({u, v} : Finset (MomIdx m)) = C u.1 v.1 := by
  rw [blockCovWeight_def]
  set rk : MomIdx m → Fin k ×ₗ ℕ := fun p ↦ toLex (p.1, (p.2 : ℕ))
  have hS : (({u, v} : Finset (MomIdx m)).image rk) = {rk u, rk v} := by simp
  have hne : ({rk u, rk v} : Finset (Fin k ×ₗ ℕ)).Nonempty := ⟨rk u, mem_insert_self _ _⟩
  simp_rw [hS]
  rw [dite_eq_left_of_eq_true (eq_true hne)]
  rcases lt_trichotomy (rk u) (rk v) with hlt | heq | hgt
  · rw [Finset.min'_insert _ _ (Finset.singleton_nonempty _), Finset.min'_singleton,
      min_eq_left hlt.le, Finset.max'_insert _ _ (Finset.singleton_nonempty _),
      Finset.max'_singleton, max_eq_right hlt.le]
    rfl
  · exact (huv (momIdxRank_injective heq)).elim
  · rw [Finset.min'_insert _ _ (Finset.singleton_nonempty _), Finset.min'_singleton,
      min_eq_right hgt.le, Finset.max'_insert _ _ (Finset.singleton_nonempty _),
      Finset.max'_singleton, max_eq_left hgt.le]
    exact hCsym.apply u.1 v.1

/-- Symbolic mixed moment `M_C^{sym}(m)` over any commutative semiring `R`, defined as the sum
over all pair partitions `P` of `MomIdx m` of `∏ B ∈ P.parts, blockCovWeight C B`. -/
def symMixedMoment {R : Type*} [CommSemiring R] {k : ℕ}
    (C : Matrix (Fin k) (Fin k) R) (m : Fin k → ℕ) : R :=
  ∑ P ∈ Finset.univ.filter (fun P : Finpartition (Finset.univ : Finset (MomIdx m)) ↦ P.IsPairing),
    ∏ B ∈ P.parts, blockCovWeight C B

theorem symMixedMoment_def {R : Type*} [CommSemiring R] {k : ℕ}
    (C : Matrix (Fin k) (Fin k) R) (m : Fin k → ℕ) :
    symMixedMoment C m =
      ∑ P ∈ Finset.univ.filter
          (fun P : Finpartition (Finset.univ : Finset (MomIdx m)) ↦ P.IsPairing),
        ∏ B ∈ P.parts, blockCovWeight C B := rfl

theorem map_blockCovWeight {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    {k : ℕ} (C : Matrix (Fin k) (Fin k) R) {m : Fin k → ℕ} (B : Finset (MomIdx m)) :
    f (blockCovWeight C B) = blockCovWeight (C.map f) B := by
  by_cases hB : (B.image fun p ↦ toLex (p.1, (p.2 : ℕ))).Nonempty
  · simp [blockCovWeight_def, hB]
  · simp [blockCovWeight_def, hB]

/-- `symMixedMoment` commutes with semiring homomorphisms. -/
theorem map_symMixedMoment {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    {k : ℕ} (C : Matrix (Fin k) (Fin k) R) (m : Fin k → ℕ) :
    f (symMixedMoment C m) = symMixedMoment (C.map f) m := by
  simp only [symMixedMoment_def, map_sum, map_prod]
  refine Finset.sum_congr rfl fun P _ ↦ Finset.prod_congr rfl fun B _ ↦ ?_
  exact map_blockCovWeight f C B

/-- Odd total order `∑ i, m i` yields zero symbolic mixed moment. -/
theorem symMixedMoment_eq_zero_of_odd {R : Type*} [CommSemiring R] {k : ℕ}
    (C : Matrix (Fin k) (Fin k) R) {m : Fin k → ℕ} (hm : Odd (∑ i : Fin k, m i)) :
    symMixedMoment C m = 0 := by
  have hcard : Odd (Finset.univ : Finset (MomIdx m)).card := by
    simpa [Fintype.card_sigma, Fintype.card_fin] using hm
  rw [symMixedMoment_def, Finset.filter_eq_empty_iff.mpr fun P _ ↦
    Finpartition.not_isPairing_of_not_even (Nat.not_even_iff_odd.mpr hcard), Finset.sum_empty]

@[simp]
theorem symMixedMoment_zero {R : Type*} [CommSemiring R] {k : ℕ}
    (C : Matrix (Fin k) (Fin k) R) : symMixedMoment C 0 = 1 := by
  have hemp : (Finset.univ : Finset (MomIdx (0 : Fin k → ℕ))) = ∅ := by
    ext ⟨i, j⟩; exact Fin.elim0 j
  have hparts (P : Finpartition (Finset.univ : Finset (MomIdx (0 : Fin k → ℕ)))) :
      P.parts = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro B hB
    have hsub : B ⊆ ∅ := hemp ▸ P.le hB
    exact P.ne_bot hB (Finset.subset_empty.mp hsub)
  have hsub : Subsingleton (Finpartition (Finset.univ : Finset (MomIdx (0 : Fin k → ℕ)))) :=
    ⟨fun P Q ↦ by ext B; rw [hparts P, hparts Q]⟩
  let p₀ : Finpartition (Finset.univ : Finset (MomIdx (0 : Fin k → ℕ))) :=
    { parts := ∅
      supIndep := by simp
      sup_parts := hemp.symm
      bot_notMem := by simp }
  have hpair : p₀.IsPairing := by
    rw [Finpartition.isPairing_iff]
    intro B hB
    rw [hparts] at hB
    simp at hB
  rw [symMixedMoment_def, Finset.sum_eq_single p₀
    (fun P _ hne ↦ (hne (hsub.elim P p₀)).elim)
    (fun h ↦ (h (Finset.mem_filter.mpr ⟨Finset.mem_univ p₀, hpair⟩)).elim),
    hparts p₀, Finset.prod_empty]

/-- For any positive-semidefinite real covariance matrix `C`, the analytic mixed moment
`mixedMoment C m` coincides with `symMixedMoment C m`. -/
theorem mixedMoment_eq_symMixedMoment {k : ℕ} {C : Matrix (Fin k) (Fin k) ℝ}
    (hC : C.PosSemidef) (m : Fin k → ℕ) :
    mixedMoment C m = symMixedMoment C m := by
  have hprod : (fun x : EuclideanSpace ℝ (Fin k) ↦ ∏ i : Fin k, x i ^ m i) =
      fun x ↦ ∏ u ∈ (Finset.univ : Finset (MomIdx m)), x u.1 := by
    ext x
    rw [Fintype.prod_sigma (fun p : MomIdx m ↦ x p.1)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp
  rw [mixedMoment_def, hprod, integral_prod_eval_multivariateGaussian_zero hC Finset.univ Sigma.fst,
    symMixedMoment_def]
  refine Finset.sum_congr rfl fun P hP ↦ Finset.prod_congr rfl fun B hB ↦ ?_
  have hcard : B.card = 2 := Finpartition.isPairing_iff.mp (Finset.mem_filter.mp hP).2 B hB
  obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hcard
  have hCsym : C.IsSymm := hC.isHermitian
  rw [pairBlockWeight_pair huv (hCsym.apply u.1 v.1).symm, blockCovWeight_pair hCsym huv]

end Papers.arxiv_2202_09900
