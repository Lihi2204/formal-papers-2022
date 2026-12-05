module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jirong Yi, Qiaosheng Zhang, Zhen Chen, Qiao Liu,
Wei Shao, "Mutual Information Learned Classifiers: an Information-theoretic Viewpoint of Training
Deep Learning Classification Systems", arXiv:2209.10058 (v1), https://arxiv.org/abs/2209.10058.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Quadratic-Form Expectations of Multivariate Gaussian Vectors (Lemma 7)

This module formalizes Appendix G, Lemma 7 (`\label{Lem:QuadraticFormExpectation}`) and the
multivariate Gaussian PDF integration identities used in the binary Gaussian classification data
model of Jirong Yi, Qiaosheng Zhang, Zhen Chen, Qiao Liu, and Wei Shao,
*"Mutual Information Learned Classifiers: an Information-theoretic Viewpoint of Training Deep
Learning Classification Systems"* (`arXiv:2209.10058v1`).

## Main declarations

- `Papers.«arxiv-2209.10058».integral_inner_toEuclideanLin_sub_eq_trace_mul_covMatrix_add`:
  shifted quadratic-form expectation identity for any square-integrable probability measure.
- `Papers.«arxiv-2209.10058».integral_inner_toEuclideanLin_multivariateGaussian`,
  `Papers.«arxiv-2209.10058».integral_inner_sub_toEuclideanLin_multivariateGaussian`,
  `Papers.«arxiv-2209.10058».integral_inner_add_toEuclideanLin_multivariateGaussian`:
  Lemma 7 for general `A : Matrix ι ι ℝ` and positive semidefinite `S`.
- `Papers.«arxiv-2209.10058».integral_inner_inv_toEuclideanLin_multivariateGaussian`,
  `Papers.«arxiv-2209.10058».integral_inner_sub_inv_toEuclideanLin_multivariateGaussian`,
  `Papers.«arxiv-2209.10058».integral_inner_add_inv_toEuclideanLin_multivariateGaussian`:
  specializations to `A = S⁻¹` for `S.PosDef`.
- `Papers.«arxiv-2209.10058».exists_counterexample_quadraticFormExpectation_literal`:
  non-degenerate positive-definite (`A = 2 • 1`, `S = 1`, `μ = e₀`) counterexample to the literal
  displays in Lemma 7 lines 928 and 930.
- `Papers.«arxiv-2209.10058».multivariateGaussianPDFReal_eq_inv_sqrt`,
  `Papers.«arxiv-2209.10058».integral_multivariateGaussianPDFReal_mul`,
  `Papers.«arxiv-2209.10058».integrable_multivariateGaussianPDFReal_mul_iff`,
  `Papers.«arxiv-2209.10058».integrable_multivariateGaussianPDFReal`,
  `Papers.«arxiv-2209.10058».integral_multivariateGaussianPDFReal`: Lebesgue-integral bridges for
  `TauCeti.Probability.multivariateGaussianPDFReal`.

## Source correspondence

In `main_AAAI2023_V2.tex`:
- Appendix G Lemma 7 (`\label{Lem:QuadraticFormExpectation}`,
  `\eqref{Eq:QuadraticFormExpectation}`, lines 923–954):
  `integral_inner_toEuclideanLin_multivariateGaussian`,
  `integral_inner_sub_toEuclideanLin_multivariateGaussian`,
  `integral_inner_add_toEuclideanLin_multivariateGaussian`,
  `integral_inner_inv_toEuclideanLin_multivariateGaussian`,
  `integral_inner_sub_inv_toEuclideanLin_multivariateGaussian`,
  `integral_inner_add_inv_toEuclideanLin_multivariateGaussian`,
  `exists_counterexample_quadraticFormExpectation_literal`.
-/

public section

noncomputable section

namespace Papers.arxiv_2209_10058

open InformationTheory MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal MatrixOrder RealInnerProductSpace

/-! ### 1. Lemma 7: Expectation of Quadratic Forms of a Gaussian Random Vector -/

section QuadraticFormExpectation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **General shifted quadratic-form expectation identity** for `A : Matrix ι ι ℝ`. -/
theorem integral_inner_toEuclideanLin_sub_eq_trace_mul_covMatrix_add
    {P : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure P] (hP : MemLp id 2 P)
    (A : Matrix ι ι ℝ) (c : EuclideanSpace ℝ ι) :
    ∫ x, ⟪x - c, A.toEuclideanLin (x - c)⟫ ∂P =
      (A * TauCeti.covMatrix P).trace +
        ⟪(∫ y, y ∂P) - c, A.toEuclideanLin ((∫ y, y ∂P) - c)⟫ := by
  set m := ∫ y, y ∂P
  have hsub_int : Integrable (fun x : EuclideanSpace ℝ ι ↦ x - m) P :=
    (hP.sub (memLp_const m)).integrable one_le_two
  have hquad : Integrable (fun x : EuclideanSpace ℝ ι ↦ ⟪x - m, A.toEuclideanLin (x - m)⟫) P :=
    integrable_inner_toEuclideanLin_sub_of_memLp_two hP A m
  have hlin₁ : Integrable (fun x : EuclideanSpace ℝ ι ↦ ⟪x - m, A.toEuclideanLin (m - c)⟫) P :=
    hsub_int.inner_const (A.toEuclideanLin (m - c))
  have hadj (x : EuclideanSpace ℝ ι) :
      ⟪m - c, A.toEuclideanLin (x - m)⟫ = ⟪A.transpose.toEuclideanLin (m - c), x - m⟫ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial A,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]
  have hlin₂ : Integrable (fun x : EuclideanSpace ℝ ι ↦ ⟪m - c, A.toEuclideanLin (x - m)⟫) P := by
    simp_rw [hadj]; exact hsub_int.const_inner (A.transpose.toEuclideanLin (m - c))
  have h0 : ∫ x, x - m ∂P = 0 := by
    rw [integral_sub (f := fun x ↦ x) (hP.integrable one_le_two) (integrable_const m),
      integral_const, probReal_univ, one_smul, sub_self]
  have hmean₁ : ∫ x, ⟪x - m, A.toEuclideanLin (m - c)⟫ ∂P = 0 := by
    have heq : (fun x : EuclideanSpace ℝ ι ↦ ⟪x - m, A.toEuclideanLin (m - c)⟫) =
        fun x ↦ ⟪A.toEuclideanLin (m - c), x - m⟫ := funext fun _ ↦ real_inner_comm _ _
    rw [heq, integral_inner hsub_int, h0, inner_zero_right]
  have hmean₂ : ∫ x, ⟪m - c, A.toEuclideanLin (x - m)⟫ ∂P = 0 := by
    simp_rw [hadj]; rw [integral_inner hsub_int, h0, inner_zero_right]
  have hcov : ∫ x, ⟪x - m, A.toEuclideanLin (x - m)⟫ ∂P = (A * TauCeti.covMatrix P).trace := by
    have heq : (fun x : EuclideanSpace ℝ ι ↦ ⟪x - m, A.toEuclideanLin (x - m)⟫) =
        fun x ↦ ⟪A.toEuclideanLin (x - m), x - m⟫ := funext fun _ ↦ real_inner_comm _ _
    rw [heq]; exact TauCeti.integral_inner_toEuclideanLin_sub_integral_eq_trace_mul_covMatrix P hP A
  have hpt (x : EuclideanSpace ℝ ι) : ⟪x - c, A.toEuclideanLin (x - c)⟫ =
      ((⟪x - m, A.toEuclideanLin (x - m)⟫ + ⟪x - m, A.toEuclideanLin (m - c)⟫) +
        ⟪m - c, A.toEuclideanLin (x - m)⟫) + ⟪m - c, A.toEuclideanLin (m - c)⟫ := by
    have hx : x - c = (x - m) + (m - c) := by abel
    rw [hx, map_add, inner_add_left, inner_add_right, inner_add_right]; ring
  rw [integral_congr_ae (.of_forall hpt),
    integral_add (f := fun x ↦ (⟪x - m, A.toEuclideanLin (x - m)⟫ +
      ⟪x - m, A.toEuclideanLin (m - c)⟫) + ⟪m - c, A.toEuclideanLin (x - m)⟫)
      ((hquad.add hlin₁).add hlin₂) (integrable_const _),
    integral_add (f := fun x ↦ ⟪x - m, A.toEuclideanLin (x - m)⟫ +
      ⟪x - m, A.toEuclideanLin (m - c)⟫) (hquad.add hlin₁) hlin₂,
    integral_add hquad hlin₁, hcov, hmean₁, hmean₂, add_zero, add_zero,
    integral_const, probReal_univ, one_smul]

/-- Under `multivariateGaussian μ S`, any linear functional `x ↦ ⟪x, v⟫` has mean `⟪μ, v⟫`. -/
theorem integral_inner_const_multivariateGaussian (μ : EuclideanSpace ℝ ι)
    (S : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) :
    ∫ x, ⟪x, v⟫ ∂(multivariateGaussian μ S) = ⟪μ, v⟫ := by
  have hint : Integrable (fun x : EuclideanSpace ℝ ι ↦ x) (multivariateGaussian μ S) :=
    (IsGaussian.memLp_two_id (μ := multivariateGaussian μ S)).integrable one_le_two
  have heq : (fun x : EuclideanSpace ℝ ι ↦ ⟪x, v⟫) = fun x ↦ ⟪v, x⟫ :=
    funext fun _ ↦ real_inner_comm _ _
  rw [heq, integral_inner hint, integral_id_multivariateGaussian, real_inner_comm]

/-- **Lemma 7, Equation (1) (`\ref{Lem:QuadraticFormExpectation}`, line 948)**. -/
theorem integral_inner_toEuclideanLin_multivariateGaussian (μ : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (A : Matrix ι ι ℝ) :
    ∫ x, ⟪x, A.toEuclideanLin x⟫ ∂(multivariateGaussian μ S) =
      (A * S).trace + ⟪μ, A.toEuclideanLin μ⟫ := by
  simpa only [sub_zero, integral_id_multivariateGaussian, covMatrix_multivariateGaussian μ hS] using
    integral_inner_toEuclideanLin_sub_eq_trace_mul_covMatrix_add
      (P := multivariateGaussian μ S) IsGaussian.memLp_two_id A 0

/-- **Lemma 7, Equation (2) (`\ref{Lem:QuadraticFormExpectation}`, line 929)**. -/
theorem integral_inner_sub_toEuclideanLin_multivariateGaussian (μ : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (A : Matrix ι ι ℝ) :
    ∫ x, ⟪x - μ, A.toEuclideanLin (x - μ)⟫ ∂(multivariateGaussian μ S) = (A * S).trace := by
  simpa only [integral_id_multivariateGaussian, covMatrix_multivariateGaussian μ hS, sub_self,
    map_zero, inner_zero_right, add_zero] using
    integral_inner_toEuclideanLin_sub_eq_trace_mul_covMatrix_add
      (P := multivariateGaussian μ S) IsGaussian.memLp_two_id A μ

/-- **Lemma 7, Equation (3) (`\ref{Lem:QuadraticFormExpectation}`, line 930 corrected)**. -/
theorem integral_inner_add_toEuclideanLin_multivariateGaussian (μ : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (A : Matrix ι ι ℝ) :
    ∫ x, ⟪x + μ, A.toEuclideanLin (x + μ)⟫ ∂(multivariateGaussian μ S) =
      (A * S).trace + 4 * ⟪μ, A.toEuclideanLin μ⟫ := by
  have h := integral_inner_toEuclideanLin_sub_eq_trace_mul_covMatrix_add
    (P := multivariateGaussian μ S) IsGaussian.memLp_two_id A (-μ)
  have h2 : ⟪μ + μ, A.toEuclideanLin (μ + μ)⟫ = 4 * ⟪μ, A.toEuclideanLin μ⟫ := by
    rw [map_add, inner_add_left, inner_add_right]; ring
  simpa only [sub_neg_eq_add, integral_id_multivariateGaussian,
    covMatrix_multivariateGaussian μ hS, h2] using h

/-- **Lemma 7 specialized to `A = S⁻¹`, Equation (1)** (Theorem 5, line 1038). -/
theorem integral_inner_inv_toEuclideanLin_multivariateGaussian {n : ℕ}
    (μ : EuclideanSpace ℝ (Fin n)) {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    ∫ x, ⟪x, S⁻¹.toEuclideanLin x⟫ ∂(multivariateGaussian μ S) =
      (n : ℝ) + ⟪μ, S⁻¹.toEuclideanLin μ⟫ := by
  have hinv : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S (isUnit_iff_ne_zero.mpr hS.det_pos.ne')
  rw [integral_inner_toEuclideanLin_multivariateGaussian μ hS.posSemidef S⁻¹, hinv,
    Matrix.trace_one, Fintype.card_fin]

/-- **Lemma 7 specialized to `A = S⁻¹`, Equation (2)** (Theorem 5, line 1108). -/
theorem integral_inner_sub_inv_toEuclideanLin_multivariateGaussian {n : ℕ}
    (μ : EuclideanSpace ℝ (Fin n)) {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    ∫ x, ⟪x - μ, S⁻¹.toEuclideanLin (x - μ)⟫ ∂(multivariateGaussian μ S) = (n : ℝ) := by
  have hinv : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S (isUnit_iff_ne_zero.mpr hS.det_pos.ne')
  rw [integral_inner_sub_toEuclideanLin_multivariateGaussian μ hS.posSemidef S⁻¹, hinv,
    Matrix.trace_one, Fintype.card_fin]

/-- **Lemma 7 specialized to `A = S⁻¹`, Equation (3)** (Theorem 5, line 1114). -/
theorem integral_inner_add_inv_toEuclideanLin_multivariateGaussian {n : ℕ}
    (μ : EuclideanSpace ℝ (Fin n)) {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    ∫ x, ⟪x + μ, S⁻¹.toEuclideanLin (x + μ)⟫ ∂(multivariateGaussian μ S) =
      (n : ℝ) + 4 * ⟪μ, S⁻¹.toEuclideanLin μ⟫ := by
  have hinv : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S (isUnit_iff_ne_zero.mpr hS.det_pos.ne')
  rw [integral_inner_add_toEuclideanLin_multivariateGaussian μ hS.posSemidef S⁻¹, hinv,
    Matrix.trace_one, Fintype.card_fin]

/-- **Counterexample to the literal displays in Lemma 7 lines 928 and 930** with non-degenerate
positive definite `A = 2 • 1`, `S = 1`, and nonzero mean `μ = e₀`. -/
theorem exists_counterexample_quadraticFormExpectation_literal :
    ∃ (μ : EuclideanSpace ℝ (Fin 1)) (S A : Matrix (Fin 1) (Fin 1) ℝ),
      S.PosDef ∧ A.PosDef ∧ μ ≠ 0 ∧
      ∫ x, ⟪x, A.toEuclideanLin x⟫ ∂(multivariateGaussian μ S) ≠
        (A * S).trace + ⟪μ, S⁻¹.toEuclideanLin μ⟫ ∧
      ∫ x, ⟪x + μ, A.toEuclideanLin (x + μ)⟫ ∂(multivariateGaussian μ S) ≠
        (A * S).trace + 4 * ⟪μ, S.toEuclideanLin μ⟫ := by
  let μ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  let A : Matrix (Fin 1) (Fin 1) ℝ := (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
  have hμ : ⟪μ, μ⟫ = 1 := by simp [μ]
  have hμ_ne : μ ≠ 0 := by
    intro h0; rw [h0, inner_zero_left] at hμ; norm_num at hμ
  have hA_pd : A.PosDef := Matrix.PosDef.smul Matrix.PosDef.one (by norm_num : (0 : ℝ) < 2)
  have h1 : (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin μ = μ := by ext i; simp
  have hA : A.toEuclideanLin μ = (2 : ℝ) • μ := by ext i; simp [A]
  refine ⟨μ, 1, A, Matrix.PosDef.one, hA_pd, hμ_ne, ?_, ?_⟩
  · rw [integral_inner_toEuclideanLin_multivariateGaussian μ Matrix.PosDef.one.posSemidef A,
      inv_one, h1, hA, inner_smul_right, hμ]
    linarith
  · rw [integral_inner_add_toEuclideanLin_multivariateGaussian μ Matrix.PosDef.one.posSemidef A,
      h1, hA, inner_smul_right, hμ]
    linarith

end QuadraticFormExpectation

/-! ### 2. Multivariate Gaussian PDF Integration Bridges -/

section MultivariateGaussianPDF

/-- In `EuclideanSpace ℝ (Fin n)`, `multivariateGaussianPDFReal μ S x` with `S.PosDef` equals
`(√((2π)^n * det S))⁻¹ * exp(-⟪x - μ, S⁻¹(x - μ)⟫ / 2)`. -/
theorem multivariateGaussianPDFReal_eq_inv_sqrt {n : ℕ} (μ : EuclideanSpace ℝ (Fin n))
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) (x : EuclideanSpace ℝ (Fin n)) :
    multivariateGaussianPDFReal μ S x =
      (Real.sqrt ((2 * Real.pi) ^ n * S.det))⁻¹ *
        Real.exp (-⟪x - μ, S⁻¹.toEuclideanLin (x - μ)⟫ / 2) := by
  have hdet : 0 < S.det := hS.det_pos
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hrpow1 : (2 * Real.pi) ^ (-(n : ℝ) / 2) = (Real.sqrt ((2 * Real.pi) ^ n))⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (2 * Real.pi) n,
      ← Real.rpow_mul h2pi.le, ← Real.rpow_neg h2pi.le]; congr 1; ring
  have hrpow2 : S.det ^ (-(1 : ℝ) / 2) = (Real.sqrt S.det)⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hdet.le]; congr 1; ring
  rw [multivariateGaussianPDFReal_def]; dsimp only
  rw [Fintype.card_fin, Real.sqrt_mul (by positivity), mul_inv, hrpow1, hrpow2]

/-- Integration against `multivariateGaussianPDFReal μ S` coincides with expectation under
`multivariateGaussian μ S` whenever `S.PosDef`. -/
theorem integral_multivariateGaussianPDFReal_mul {n : ℕ} (μ : EuclideanSpace ℝ (Fin n))
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    ∫ x, multivariateGaussianPDFReal μ S x * f x =
      ∫ x, f x ∂(multivariateGaussian μ S) := by
  rw [multivariateGaussian_eq_withDensity hS μ,
    integral_withDensity_eq_integral_toReal_smul (measurable_multivariateGaussianPDF μ S)
      (ae_of_all _ (multivariateGaussianPDF_lt_top μ S)) f]
  simp only [toReal_multivariateGaussianPDF, smul_eq_mul]

/-- Integrability of `x ↦ multivariateGaussianPDFReal μ S x * f x` under Lebesgue measure is
equivalent to integrability of `f` under `multivariateGaussian μ S` when `S.PosDef`. -/
theorem integrable_multivariateGaussianPDFReal_mul_iff {n : ℕ} (μ : EuclideanSpace ℝ (Fin n))
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    Integrable (fun x ↦ multivariateGaussianPDFReal μ S x * f x) volume ↔
      Integrable f (multivariateGaussian μ S) := by
  rw [multivariateGaussian_eq_withDensity hS μ,
    integrable_withDensity_iff (measurable_multivariateGaussianPDF μ S)
      (ae_of_all _ (multivariateGaussianPDF_lt_top μ S))]
  simp only [toReal_multivariateGaussianPDF]
  simp_rw [mul_comm (multivariateGaussianPDFReal μ S _)]

/-- When `S.PosDef`, `multivariateGaussianPDFReal μ S` is integrable over
`EuclideanSpace ℝ (Fin n)`. -/
theorem integrable_multivariateGaussianPDFReal {n : ℕ} (μ : EuclideanSpace ℝ (Fin n))
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    Integrable (multivariateGaussianPDFReal μ S) volume := by
  simpa only [mul_one] using
    (integrable_multivariateGaussianPDFReal_mul_iff μ hS (fun _ ↦ (1 : ℝ))).mpr
      (integrable_const (1 : ℝ))

/-- When `S.PosDef`, `multivariateGaussianPDFReal μ S` integrates to `1`. -/
theorem integral_multivariateGaussianPDFReal {n : ℕ} (μ : EuclideanSpace ℝ (Fin n))
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    ∫ x, multivariateGaussianPDFReal μ S x = 1 := by
  simpa only [mul_one, integral_const, probReal_univ, smul_eq_mul] using
    integral_multivariateGaussianPDFReal_mul μ hS (fun _ ↦ (1 : ℝ))

end MultivariateGaussianPDF

end Papers.arxiv_2209_10058

end
