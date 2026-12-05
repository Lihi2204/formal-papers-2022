module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniil Klyuev, Sanjay Raman,
   "Multiplication Kernels for the Analytic Langlands Program in Genus Zero", arXiv:2212.06932,
   https://arxiv.org/abs/2212.06932. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Distributions.Gaussian.Real
import Papers.arxiv_2212_06932.ParametricDiff
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Gaussian Integration and Wick's Theorem

This module formalizes Section 3.2 (Lemmas `lem:gaussian` and `lem:wick`) of
Daniil Klyuev and Sanjay Raman, *Multiplication Kernels for the Analytic Langlands Program
in Genus Zero* (`arXiv:2212.06932`), proved entirely under standard Lean axioms.

## Main results

* `normGaussianVol`, `lemGaussian_integral`, and `lemGaussian_integral_normGaussianVol`:
  the normalized Lebesgue measure `(2π)^(-n/2) d^n u` and Lemma 3.1 (`lem:gaussian`),
  evaluating `∫ exp (-(1/2) ⟪u, A u⟫) d^n u = (det A)^(-1/2)` for positive-definite `A`.
* `integral_sq_mul_exp_neg_half_sq`, `integral_pow_four_mul_exp_neg_half_sq`,
  `integral_coord_mul_stdGaussian`, `integral_coord_four_stdGaussian`,
  `stdGaussian_quadForm_integral`, and `stdGaussian_quadForm_mul_integral`:
  second and fourth Gaussian moments and standard-Gaussian Wick contractions for arbitrary
  real matrices `M, N`.
* `gaussian_quadForm_integral`, `gaussian_quadForm_mul_integral`, and
  `gaussian_quadForm_mul_integral_of_isSymm`:
  general quadratic-form Wick identities for a positive-definite real symmetric matrix `A`
  and arbitrary real matrices `S, T`, together with the symmetric specialization used in
  Lemma `LemGaudinOnA`.
* `lemWick_part1`, `lemWick_general_part2`, `lemWick_part2_of_mul_isSymm_right`,
  `lemWick_part2_of_mul_isSymm_left`, and `lemWick_part2_of_isSymm_commute`:
  Lemma 3.2 (`lem:wick`) in full generality and under the sharp repaired symmetry condition
  `(A * C).IsSymm` or `(A * B).IsSymm`.
* `lemWick_symm_counterexample`: concrete `2 × 2` counterexample showing that merely assuming
  `B.IsSymm` and `C.IsSymm` does not suffice for the second identity of Lemma 3.2.
-/

namespace Papers.arxiv_2212_06932

open MeasureTheory Filter ProbabilityTheory
open scoped InnerProductSpace Matrix MatrixOrder NNReal

public section

/-! ### Part 1: Normalized Gaussian Lebesgue measure and Lemma 3.1 (`lem:gaussian`) -/

/-- The normalized Lebesgue measure `(2π)^(-n/2) d^n u` on `EuclideanSpace ℝ (Fin n)` so that
`u ↦ exp (-(1/2) * ‖u‖²)` integrates to `1`. -/
noncomputable def normGaussianVol (n : ℕ) : Measure (EuclideanSpace ℝ (Fin n)) :=
  ENNReal.ofReal ((2 * Real.pi) ^ (-(n : ℝ) / 2)) •
    (volume : Measure (EuclideanSpace ℝ (Fin n)))

/-- Unapplied definitional equation for `normGaussianVol`. -/
theorem normGaussianVol_def (n : ℕ) :
    normGaussianVol n =
      ENNReal.ofReal ((2 * Real.pi) ^ (-(n : ℝ) / 2)) •
        (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
  rfl

/-- Integration against `normGaussianVol n` scales the Lebesgue integral by `(2π)^(-n/2)`. -/
@[simp]
theorem integral_normGaussianVol {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : EuclideanSpace ℝ (Fin n) → E) :
    ∫ u, f u ∂normGaussianVol n = (2 * Real.pi) ^ (-(n : ℝ) / 2) • ∫ u, f u := by
  rw [normGaussianVol_def, integral_smul_measure]
  have hpos : 0 ≤ (2 * Real.pi) ^ (-(n : ℝ) / 2) := by positivity
  rw [ENNReal.toReal_ofReal hpos]

/-- Gaussian integration (`lem:gaussian`), explicit Lebesgue prefactor form: for a real symmetric
positive-definite matrix `A`, `(2π)^(-n/2) ∫ exp (-(1/2) ⟪u, A u⟫) du = (det A)^(-1/2)`. -/
theorem lemGaussian_integral {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    (2 * Real.pi) ^ (-(n : ℝ) / 2) *
      ∫ u : EuclideanSpace ℝ (Fin n),
        Real.exp (-(1 / 2 : ℝ) * ⟪u, A.toEuclideanLin u⟫_ℝ) =
      A.det ^ (-(1 / 2 : ℝ)) := by
  rw [integral_exp_neg_half_quadForm hA, ← mul_assoc]
  have h2pi : 0 < 2 * Real.pi := by positivity
  rw [← Real.rpow_add h2pi]
  have hz : -(n : ℝ) / 2 + (n : ℝ) / 2 = 0 := by ring
  rw [hz, Real.rpow_zero, one_mul]

/-- Gaussian integration (`lem:gaussian`), normalized-measure form: for a real symmetric
positive-definite matrix `A`, `∫ exp (-(1/2) ⟪u, A u⟫) ∂normGaussianVol n = (det A)^(-1/2)`. -/
theorem lemGaussian_integral_normGaussianVol {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) :
    ∫ u : EuclideanSpace ℝ (Fin n),
      Real.exp (-(1 / 2 : ℝ) * ⟪u, A.toEuclideanLin u⟫_ℝ) ∂normGaussianVol n =
      A.det ^ (-(1 / 2 : ℝ)) := by
  rw [integral_normGaussianVol, smul_eq_mul, lemGaussian_integral hA]

/-! ### Part 2: 1D Gaussian moments and standard-Gaussian Wick contractions -/

private theorem integral_pow_one_gaussianReal_zero_one :
    ∫ x : ℝ, x ∂gaussianReal 0 1 = 0 := by
  simp

private theorem integral_pow_two_gaussianReal_zero_one :
    ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1 = 1 := by
  simpa using TauCeti.Probability.integral_sq_gaussianReal 0 1

private theorem integral_pow_three_gaussianReal_zero_one :
    ∫ x : ℝ, x ^ 3 ∂gaussianReal 0 1 = 0 := by
  have hsym : (gaussianReal 0 1).map (fun x : ℝ ↦ -x) = gaussianReal 0 1 := by
    simpa using gaussianReal_map_neg (μ := 0) (v := 1)
  have hneg : (∫ x : ℝ, x ^ 3 ∂gaussianReal 0 1) = -(∫ x : ℝ, x ^ 3 ∂gaussianReal 0 1) := by
    calc
      ∫ x : ℝ, x ^ 3 ∂gaussianReal 0 1
          = ∫ x : ℝ, x ^ 3 ∂(gaussianReal 0 1).map (fun x : ℝ ↦ -x) := by rw [hsym]
      _ = ∫ x : ℝ, (-x) ^ 3 ∂gaussianReal 0 1 := by
            rw [integral_map (by fun_prop) (by fun_prop)]
      _ = ∫ x : ℝ, -(x ^ 3) ∂gaussianReal 0 1 := by
            congr 1; ext x; ring
      _ = -(∫ x : ℝ, x ^ 3 ∂gaussianReal 0 1) := integral_neg _
  linarith

private theorem integral_pow_four_gaussianReal_zero_one :
    ∫ x : ℝ, x ^ 4 ∂gaussianReal 0 1 = 3 := by
  simpa using TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 1

private theorem gaussianPDFReal_zero_one_eq (x : ℝ) :
    gaussianPDFReal 0 1 x = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by
  rw [gaussianPDFReal_def]
  simp only [NNReal.coe_one, mul_one, sub_zero]
  congr 2
  ring

/-- Second moment of the 1D standard Gaussian density:
`∫ x, x² exp (-x² / 2) dx = √(2π)`. -/
theorem integral_sq_mul_exp_neg_half_sq :
    ∫ x : ℝ, x ^ 2 * Real.exp (-(1 / 2 : ℝ) * x ^ 2) = Real.sqrt (2 * Real.pi) := by
  have h := integral_pow_two_gaussianReal_zero_one
  rw [integral_gaussianReal_eq_integral_smul (one_ne_zero : (1 : ℝ≥0) ≠ 0)] at h
  have hrw : (fun x : ℝ ↦ gaussianPDFReal 0 1 x • x ^ 2) =
      fun x : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ * (x ^ 2 * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) := by
    ext x
    rw [smul_eq_mul, gaussianPDFReal_zero_one_eq]
    ring
  rw [hrw, integral_const_mul] at h
  have hsqrt : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hmul := congrArg (Real.sqrt (2 * Real.pi) * ·) h
  rw [← mul_assoc, mul_inv_cancel₀ hsqrt, one_mul, mul_one] at hmul
  exact hmul

/-- Fourth moment of the 1D standard Gaussian density:
`∫ x, x⁴ exp (-x² / 2) dx = 3 √(2π)`. -/
theorem integral_pow_four_mul_exp_neg_half_sq :
    ∫ x : ℝ, x ^ 4 * Real.exp (-(1 / 2 : ℝ) * x ^ 2) = 3 * Real.sqrt (2 * Real.pi) := by
  have h := integral_pow_four_gaussianReal_zero_one
  rw [integral_gaussianReal_eq_integral_smul (one_ne_zero : (1 : ℝ≥0) ≠ 0)] at h
  have hrw : (fun x : ℝ ↦ gaussianPDFReal 0 1 x • x ^ 4) =
      fun x : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ * (x ^ 4 * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) := by
    ext x
    rw [smul_eq_mul, gaussianPDFReal_zero_one_eq]
    ring
  rw [hrw, integral_const_mul] at h
  have hsqrt : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hmul := congrArg (Real.sqrt (2 * Real.pi) * ·) h
  rw [← mul_assoc, mul_inv_cancel₀ hsqrt, one_mul] at hmul
  linarith

private theorem integral_stdGaussian_eq_mul_integral_volume {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    ∫ z : EuclideanSpace ℝ (Fin n), f z ∂stdGaussian (EuclideanSpace ℝ (Fin n)) =
      (2 * Real.pi) ^ (-(n : ℝ) / 2) *
        ∫ z : EuclideanSpace ℝ (Fin n), f z * Real.exp (-(1 / 2 : ℝ) * ‖z‖ ^ 2) := by
  rw [TauCeti.Probability.stdGaussian_eq_withDensity]
  have hmeas : Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦
      ENNReal.ofReal ((2 * Real.pi) ^ (-(Fintype.card (Fin n) : ℝ) / 2) *
        Real.exp (-‖x‖ ^ 2 / 2))) := by
    fun_prop
  have hlt : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      ENNReal.ofReal ((2 * Real.pi) ^ (-(Fintype.card (Fin n) : ℝ) / 2) *
        Real.exp (-‖x‖ ^ 2 / 2)) < ⊤ :=
    Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  rw [integral_withDensity_eq_integral_toReal_smul hmeas hlt]
  have hrw : (fun x : EuclideanSpace ℝ (Fin n) ↦
      (ENNReal.ofReal ((2 * Real.pi) ^ (-(Fintype.card (Fin n) : ℝ) / 2) *
        Real.exp (-‖x‖ ^ 2 / 2))).toReal • f x) =
      fun x ↦ (2 * Real.pi) ^ (-(n : ℝ) / 2) *
        (f x * Real.exp (-(1 / 2 : ℝ) * ‖x‖ ^ 2)) := by
    ext x
    have hnn : 0 ≤ (2 * Real.pi) ^ (-(Fintype.card (Fin n) : ℝ) / 2) *
        Real.exp (-‖x‖ ^ 2 / 2) := by positivity
    rw [ENNReal.toReal_ofReal hnn, smul_eq_mul, Fintype.card_fin]
    have hexp : -‖x‖ ^ 2 / 2 = -(1 / 2 : ℝ) * ‖x‖ ^ 2 := by ring
    rw [hexp]
    ring
  rw [hrw, integral_const_mul]

private theorem integrable_of_norm_pow_bound_stdGaussian {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Continuous f)
    {C : ℝ} {N : ℕ} (hbound : ∀ z, |f z| ≤ C * ‖z‖ ^ N) :
    Integrable f (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
  rw [TauCeti.Probability.stdGaussian_eq_withDensity]
  have hmeas : Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦
      ENNReal.ofReal ((2 * Real.pi) ^ (-(Fintype.card (Fin n) : ℝ) / 2) *
        Real.exp (-‖x‖ ^ 2 / 2))) := by
    fun_prop
  have hlt : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      ENNReal.ofReal ((2 * Real.pi) ^ (-(Fintype.card (Fin n) : ℝ) / 2) *
        Real.exp (-‖x‖ ^ 2 / 2)) < ⊤ :=
    Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  rw [integrable_withDensity_iff hmeas hlt]
  set c : ℝ := (2 * Real.pi) ^ (-(n : ℝ) / 2)
  have hc_pos : 0 < c := by positivity
  have hdom : Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦
      (c * |C|) * (‖z‖ ^ N * Real.exp (-(1 / 2 : ℝ) * ‖z‖ ^ 2))) volume :=
    (integrable_norm_pow_mul_exp_neg_sq N (by norm_num : (0 : ℝ) < 1 / 2)).const_mul (c * |C|)
  refine hdom.mono' ?_ (Filter.Eventually.of_forall fun z ↦ ?_)
  · have hrw : (fun z : EuclideanSpace ℝ (Fin n) ↦
        f z * (ENNReal.ofReal ((2 * Real.pi) ^ (-(Fintype.card (Fin n) : ℝ) / 2) *
          Real.exp (-‖z‖ ^ 2 / 2))).toReal) =
        fun z ↦ f z * (c * Real.exp (-(1 / 2 : ℝ) * ‖z‖ ^ 2)) := by
      ext z
      have hnn : 0 ≤ (2 * Real.pi) ^ (-(Fintype.card (Fin n) : ℝ) / 2) *
          Real.exp (-‖z‖ ^ 2 / 2) := by positivity
      rw [ENNReal.toReal_ofReal hnn, Fintype.card_fin]
      have hexp : -‖z‖ ^ 2 / 2 = -(1 / 2 : ℝ) * ‖z‖ ^ 2 := by ring
      rw [hexp]
    rw [hrw]
    exact (hf.mul (by fun_prop)).aestronglyMeasurable
  · have hnn : 0 ≤ (2 * Real.pi) ^ (-(Fintype.card (Fin n) : ℝ) / 2) *
        Real.exp (-‖z‖ ^ 2 / 2) := by positivity
    rw [ENNReal.toReal_ofReal hnn, Fintype.card_fin, Real.norm_eq_abs, abs_mul]
    have hexp : -‖z‖ ^ 2 / 2 = -(1 / 2 : ℝ) * ‖z‖ ^ 2 := by ring
    rw [hexp, abs_of_nonneg (by positivity : 0 ≤ c * Real.exp (-(1 / 2 : ℝ) * ‖z‖ ^ 2))]
    have hC_le : |f z| ≤ |C| * ‖z‖ ^ N :=
      (hbound z).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (pow_nonneg (norm_nonneg z) N))
    calc
      |f z| * (c * Real.exp (-(1 / 2 : ℝ) * ‖z‖ ^ 2))
          ≤ (|C| * ‖z‖ ^ N) * (c * Real.exp (-(1 / 2 : ℝ) * ‖z‖ ^ 2)) :=
            mul_le_mul_of_nonneg_right hC_le (by positivity)
      _ = (c * |C|) * (‖z‖ ^ N * Real.exp (-(1 / 2 : ℝ) * ‖z‖ ^ 2)) := by ring

private theorem integrable_coord_mul_stdGaussian {n : ℕ} (i j : Fin n) :
    Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦ z i * z j)
      (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
  refine integrable_of_norm_pow_bound_stdGaussian (C := 1) (N := 2)
    (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous)) fun z ↦ ?_
  have hi : |z i| ≤ ‖z‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z i
  have hj : |z j| ≤ ‖z‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z j
  rw [abs_mul, one_mul, sq]
  exact mul_le_mul hi hj (abs_nonneg _) (norm_nonneg _)

private theorem integrable_coord_four_stdGaussian {n : ℕ} (i j k l : Fin n) :
    Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦ z i * z j * z k * z l)
      (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
  refine integrable_of_norm_pow_bound_stdGaussian (C := 1) (N := 4)
    (((((EuclideanSpace.proj (𝕜 := ℝ) i).continuous).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous)).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous)).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) l).continuous)) fun z ↦ ?_
  have hi : |z i| ≤ ‖z‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z i
  have hj : |z j| ≤ ‖z‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z j
  have hk : |z k| ≤ ‖z‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z k
  have hl : |z l| ≤ ‖z‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z l
  have h1 : |z i * z j| ≤ ‖z‖ ^ 2 := by
    rw [abs_mul, sq]
    exact mul_le_mul hi hj (abs_nonneg _) (norm_nonneg _)
  have h2 : |z k * z l| ≤ ‖z‖ ^ 2 := by
    rw [abs_mul, sq]
    exact mul_le_mul hk hl (abs_nonneg _) (norm_nonneg _)
  have h4 : |z i * z j * z k * z l| = |z i * z j| * |z k * z l| := by
    rw [mul_assoc (z i * z j), abs_mul]
  rw [h4, one_mul]
  calc
    |z i * z j| * |z k * z l| ≤ ‖z‖ ^ 2 * ‖z‖ ^ 2 :=
      mul_le_mul h1 h2 (abs_nonneg _) (sq_nonneg _)
    _ = ‖z‖ ^ 4 := by ring

private theorem integral_stdGaussian_eq_integral_pi {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Continuous f) :
    ∫ z : EuclideanSpace ℝ (Fin n), f z ∂stdGaussian (EuclideanSpace ℝ (Fin n)) =
      ∫ x : Fin n → ℝ, f (WithLp.toLp 2 x) ∂Measure.pi (fun _ : Fin n ↦ gaussianReal 0 1) := by
  rw [← ProbabilityTheory.map_pi_eq_stdGaussian (ι := Fin n)]
  have hcont : Continuous (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) :=
    (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toContinuousLinearEquiv.continuous
  exact integral_map hcont.measurable.aemeasurable hf.aestronglyMeasurable

private theorem prod_pow_ite_eq {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    ∏ m : Fin n, x m ^ (if m = i then (1 : ℕ) else 0) = x i := by
  rw [Finset.prod_eq_single i]
  · simp
  · intro m _ hm
    simp [hm]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

private theorem integral_pow_gaussianReal_zero_one_case (d : ℕ) :
    (d = 0 → ∫ t : ℝ, t ^ d ∂gaussianReal 0 1 = 1) ∧
    (d = 1 → ∫ t : ℝ, t ^ d ∂gaussianReal 0 1 = 0) ∧
    (d = 2 → ∫ t : ℝ, t ^ d ∂gaussianReal 0 1 = 1) ∧
    (d = 3 → ∫ t : ℝ, t ^ d ∂gaussianReal 0 1 = 0) ∧
    (d = 4 → ∫ t : ℝ, t ^ d ∂gaussianReal 0 1 = 3) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro rfl; simp
  · rintro rfl; simp
  · rintro rfl; exact integral_pow_two_gaussianReal_zero_one
  · rintro rfl; exact integral_pow_three_gaussianReal_zero_one
  · rintro rfl; exact integral_pow_four_gaussianReal_zero_one

/-- Second coordinate moment under the standard multivariate Gaussian distribution:
`∫ z, z_i z_j dγ = δ_{ij}`. -/
theorem integral_coord_mul_stdGaussian {n : ℕ} (i j : Fin n) :
    ∫ z : EuclideanSpace ℝ (Fin n), z i * z j ∂stdGaussian (EuclideanSpace ℝ (Fin n)) =
      if i = j then 1 else 0 := by
  have hcont : Continuous (fun z : EuclideanSpace ℝ (Fin n) ↦ z i * z j) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous)
  rw [integral_stdGaussian_eq_integral_pi hcont]
  let e : Fin n → ℕ := fun m ↦ (if m = i then 1 else 0) + (if m = j then 1 else 0)
  have hprod : (fun x : Fin n → ℝ ↦ (WithLp.toLp 2 x) i * (WithLp.toLp 2 x) j) =
      fun x : Fin n → ℝ ↦ ∏ m : Fin n, x m ^ e m := by
    ext x
    simp only [e, pow_add, Finset.prod_mul_distrib, prod_pow_ite_eq]
  rw [hprod, MeasureTheory.integral_fintype_prod_eq_prod (f := fun m (t : ℝ) ↦ t ^ e m)]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    refine Finset.prod_eq_one fun m _ ↦ ?_
    by_cases hmi : m = i
    · subst hmi
      have he : e m = 2 := by simp [e]
      exact (integral_pow_gaussianReal_zero_one_case (e m)).2.2.1 he
    · have he : e m = 0 := by simp [e, hmi]
      exact (integral_pow_gaussianReal_zero_one_case (e m)).1 he
  · simp only [hij, ↓reduceIte]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    have he : e i = 1 := by simp [e, hij]
    exact (integral_pow_gaussianReal_zero_one_case (e i)).2.1 he

/-- Fourth coordinate moment (Isserlis / Wick formula) under the standard multivariate Gaussian
distribution: `∫ z, z_i z_j z_k z_l dγ = δ_{ij} δ_{kl} + δ_{ik} δ_{jl} + δ_{il} δ_{jk}`. -/
theorem integral_coord_four_stdGaussian {n : ℕ} (i j k l : Fin n) :
    ∫ z : EuclideanSpace ℝ (Fin n), z i * z j * z k * z l
        ∂stdGaussian (EuclideanSpace ℝ (Fin n)) =
      (if i = j ∧ k = l then (1 : ℝ) else 0) +
      (if i = k ∧ j = l then (1 : ℝ) else 0) +
      (if i = l ∧ j = k then (1 : ℝ) else 0) := by
  have hcont : Continuous (fun z : EuclideanSpace ℝ (Fin n) ↦ z i * z j * z k * z l) :=
    (((((EuclideanSpace.proj (𝕜 := ℝ) i).continuous).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous)).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous)).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) l).continuous))
  rw [integral_stdGaussian_eq_integral_pi hcont]
  let e : Fin n → ℕ := fun m ↦
    (if m = i then 1 else 0) + (if m = j then 1 else 0) +
    (if m = k then 1 else 0) + (if m = l then 1 else 0)
  have hprod : (fun x : Fin n → ℝ ↦
      (WithLp.toLp 2 x) i * (WithLp.toLp 2 x) j * (WithLp.toLp 2 x) k * (WithLp.toLp 2 x) l) =
      fun x : Fin n → ℝ ↦ ∏ m : Fin n, x m ^ e m := by
    ext x
    simp only [e, pow_add, Finset.prod_mul_distrib, prod_pow_ite_eq]
  rw [hprod, MeasureTheory.integral_fintype_prod_eq_prod (f := fun m (t : ℝ) ↦ t ^ e m)]
  have hzero : ∀ m : Fin n, e m = 1 →
      ∏ r : Fin n, ∫ t : ℝ, t ^ e r ∂gaussianReal 0 1 = 0 := fun m hm ↦
    Finset.prod_eq_zero (Finset.mem_univ m)
      ((integral_pow_gaussianReal_zero_one_case (e m)).2.1 hm)
  have hone : (∀ m : Fin n, e m = 0 ∨ e m = 2) →
      ∏ r : Fin n, ∫ t : ℝ, t ^ e r ∂gaussianReal 0 1 = 1 := fun hall ↦ by
    refine Finset.prod_eq_one fun r _ ↦ ?_
    rcases hall r with h0 | h2
    · exact (integral_pow_gaussianReal_zero_one_case (e r)).1 h0
    · exact (integral_pow_gaussianReal_zero_one_case (e r)).2.2.1 h2
  by_cases hij : i = j
  · subst hij
    by_cases hkl : k = l
    · subst hkl
      by_cases hik : i = k
      · subst hik
        have h3 : ∏ r : Fin n, ∫ t : ℝ, t ^ e r ∂gaussianReal 0 1 = 3 := by
          rw [Finset.prod_eq_single i]
          · have he : e i = 4 := by simp [e]
            exact (integral_pow_gaussianReal_zero_one_case (e i)).2.2.2.2 he
          · intro r _ hr
            have he : e r = 0 := by simp [e, hr]
            exact (integral_pow_gaussianReal_zero_one_case (e r)).1 he
          · intro hi; exact False.elim (hi (Finset.mem_univ i))
        rw [h3]
        norm_num
      · have h1 : ∏ r : Fin n, ∫ t : ℝ, t ^ e r ∂gaussianReal 0 1 = 1 := by
          refine hone fun r ↦ ?_
          by_cases hri : r = i
          · subst hri; right; simp [e, hik]
          · by_cases hrk : r = k
            · subst hrk; right; simp [e, Ne.symm hik]
            · left; simp [e, hri, hrk]
        rw [h1]
        simp [hik]
    · by_cases hki : k = i
      · subst hki
        have hli : l ≠ k := Ne.symm hkl
        have h0 : ∏ r : Fin n, ∫ t : ℝ, t ^ e r ∂gaussianReal 0 1 = 0 :=
          hzero l (by simp [e, hli])
        rw [h0]
        simp [hkl]
      · have h0 : ∏ r : Fin n, ∫ t : ℝ, t ^ e r ∂gaussianReal 0 1 = 0 :=
          hzero k (by simp [e, hki, hkl])
        rw [h0]
        simp [hkl, Ne.symm hki]
  · by_cases hik : i = k
    · subst hik
      by_cases hjl : j = l
      · subst hjl
        have h1 : ∏ r : Fin n, ∫ t : ℝ, t ^ e r ∂gaussianReal 0 1 = 1 := by
          refine hone fun r ↦ ?_
          by_cases hri : r = i
          · subst hri; right; simp [e, hij]
          · by_cases hrj : r = j
            · subst hrj; right; simp [e, Ne.symm hij]
            · left; simp [e, hri, hrj]
        rw [h1]
        simp [hij]
      · by_cases hli : l = i
        · subst hli
          have h0 : ∏ r : Fin n, ∫ t : ℝ, t ^ e r ∂gaussianReal 0 1 = 0 :=
            hzero j (by simp [e, Ne.symm hij])
          rw [h0]
          simp [hij, hjl]
        · have h0 : ∏ r : Fin n, ∫ t : ℝ, t ^ e r ∂gaussianReal 0 1 = 0 :=
            hzero l (by simp [e, hli, Ne.symm hjl])
          rw [h0]
          simp [hij, hjl, Ne.symm hli]
    · by_cases hil : i = l
      · subst hil
        by_cases hjk : j = k
        · subst hjk
          have h1 : ∏ r : Fin n, ∫ t : ℝ, t ^ e r ∂gaussianReal 0 1 = 1 := by
            refine hone fun r ↦ ?_
            by_cases hri : r = i
            · subst hri; right; simp [e, hij]
            · by_cases hrj : r = j
              · subst hrj; right; simp [e, Ne.symm hij]
              · left; simp [e, hri, hrj]
          rw [h1]
          simp [hij]
        · have h0 : ∏ r : Fin n, ∫ t : ℝ, t ^ e r ∂gaussianReal 0 1 = 0 :=
            hzero j (by simp [e, Ne.symm hij, hjk])
          rw [h0]
          simp [hij, hik, hjk]
      · have h0 : ∏ r : Fin n, ∫ t : ℝ, t ^ e r ∂gaussianReal 0 1 = 0 :=
          hzero i (by simp [e, hij, hik, hil])
        rw [h0]
        simp [hij, hik, hil]

private theorem inner_toEuclideanLin_eq_sum {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin n)) :
    ⟪u, M.toEuclideanLin u⟫_ℝ = ∑ i : Fin n, ∑ j : Fin n, M i j * (u i * u j) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    Matrix.mulVec, WithLp.ofLp_toLp, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private theorem continuous_quadForm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    Continuous (fun u : EuclideanSpace ℝ (Fin n) ↦ ⟪u, M.toEuclideanLin u⟫_ℝ) := by
  have hlin : Continuous (fun u : EuclideanSpace ℝ (Fin n) ↦ M.toEuclideanLin u) := by
    have heq : (fun u : EuclideanSpace ℝ (Fin n) ↦ M.toEuclideanLin u) =
        fun u ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) M u := by
      ext u i
      rw [Matrix.toEuclideanCLM_apply]
    rw [heq]
    exact (Matrix.toEuclideanCLM (𝕜 := ℝ) M).continuous
  exact continuous_id.inner hlin

private theorem integrable_finset_sum_aux {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simpa [Finset.sum_insert ha, Pi.add_def] using h1.add h2

private theorem integral_finset_sum_aux {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have hs : ∀ i ∈ s, Integrable (f i) μ := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have h2 := integrable_finset_sum_aux s hs
    simp_rw [Finset.sum_insert ha]
    rw [integral_add h1 h2, ih hs]

private theorem integrable_quadForm_stdGaussian {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦ ⟪z, M.toEuclideanLin z⟫_ℝ)
      (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
  have heq : (fun z : EuclideanSpace ℝ (Fin n) ↦ ⟪z, M.toEuclideanLin z⟫_ℝ) =
      fun z ↦ ∑ i : Fin n, ∑ j : Fin n, M i j * (z i * z j) := by
    ext z; exact inner_toEuclideanLin_eq_sum M z
  rw [heq]
  refine integrable_finset_sum_aux Finset.univ fun i _ ↦
    integrable_finset_sum_aux Finset.univ fun j _ ↦ ?_
  exact (integrable_coord_mul_stdGaussian i j).const_mul (M i j)

private theorem integrable_quadForm_mul_stdGaussian {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℝ) :
    Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦
        ⟪z, M.toEuclideanLin z⟫_ℝ * ⟪z, N.toEuclideanLin z⟫_ℝ)
      (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
  have heq : (fun z : EuclideanSpace ℝ (Fin n) ↦
      ⟪z, M.toEuclideanLin z⟫_ℝ * ⟪z, N.toEuclideanLin z⟫_ℝ) =
      fun z ↦ ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        (M i j * N k l) * (z i * z j * z k * z l) := by
    ext z
    rw [inner_toEuclideanLin_eq_sum M z, inner_toEuclideanLin_eq_sum N z]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  rw [heq]
  refine integrable_finset_sum_aux Finset.univ fun i _ ↦
    integrable_finset_sum_aux Finset.univ fun j _ ↦
      integrable_finset_sum_aux Finset.univ fun k _ ↦
        integrable_finset_sum_aux Finset.univ fun l _ ↦ ?_
  exact (integrable_coord_four_stdGaussian i j k l).const_mul (M i j * N k l)

/-- Expectation of a quadratic form under the standard multivariate Gaussian distribution
equals the trace of the matrix (for any real matrix `M`, without symmetry assumptions). -/
theorem integral_quadForm_stdGaussian {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    ∫ z : EuclideanSpace ℝ (Fin n), ⟪z, M.toEuclideanLin z⟫_ℝ
        ∂stdGaussian (EuclideanSpace ℝ (Fin n)) =
      M.trace := by
  have heq : (fun z : EuclideanSpace ℝ (Fin n) ↦ ⟪z, M.toEuclideanLin z⟫_ℝ) =
      fun z ↦ ∑ i : Fin n, ∑ j : Fin n, M i j * (z i * z j) := by
    ext z; exact inner_toEuclideanLin_eq_sum M z
  rw [heq, integral_finset_sum_aux]
  · simp_rw [integral_finset_sum_aux _ fun j _ ↦ (integrable_coord_mul_stdGaussian _ j).const_mul _,
      integral_const_mul, integral_coord_mul_stdGaussian]
    simp [Matrix.trace, Matrix.diag]
  · intro i _
    exact integrable_finset_sum_aux Finset.univ fun j _ ↦
      (integrable_coord_mul_stdGaussian i j).const_mul (M i j)

/-- Expectation of the product of two quadratic forms under the standard multivariate Gaussian
distribution (for any real matrices `M, N`, without symmetry assumptions):
`E[⟪z, M z⟫ ⟪z, N z⟫] = Tr(M) Tr(N) + Tr(M N) + Tr(M Nᵀ)`. -/
theorem integral_quadForm_mul_stdGaussian {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℝ) :
    ∫ z : EuclideanSpace ℝ (Fin n),
        ⟪z, M.toEuclideanLin z⟫_ℝ * ⟪z, N.toEuclideanLin z⟫_ℝ
        ∂stdGaussian (EuclideanSpace ℝ (Fin n)) =
      M.trace * N.trace + (M * N).trace + (M * Nᵀ).trace := by
  have heq : (fun z : EuclideanSpace ℝ (Fin n) ↦
      ⟪z, M.toEuclideanLin z⟫_ℝ * ⟪z, N.toEuclideanLin z⟫_ℝ) =
      fun z ↦ ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        (M i j * N k l) * (z i * z j * z k * z l) := by
    ext z
    rw [inner_toEuclideanLin_eq_sum M z, inner_toEuclideanLin_eq_sum N z]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  rw [heq]
  have hint : ∀ i j k l : Fin n,
      Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦
        (M i j * N k l) * (z i * z j * z k * z l)) (stdGaussian (EuclideanSpace ℝ (Fin n))) :=
    fun i j k l ↦ (integrable_coord_four_stdGaussian i j k l).const_mul (M i j * N k l)
  rw [integral_finset_sum_aux _ fun i _ ↦ integrable_finset_sum_aux _ fun j _ ↦
      integrable_finset_sum_aux _ fun k _ ↦ integrable_finset_sum_aux _ fun l _ ↦ hint i j k l]
  simp_rw [integral_finset_sum_aux _ fun j _ ↦ integrable_finset_sum_aux _ fun k _ ↦
      integrable_finset_sum_aux _ fun l _ ↦ hint _ j k l,
    integral_finset_sum_aux _ fun k _ ↦ integrable_finset_sum_aux _ fun l _ ↦ hint _ _ k l,
    integral_finset_sum_aux _ fun l _ ↦ hint _ _ _ l,
    integral_const_mul, integral_coord_four_stdGaussian]
  have hsplit : ∀ i j k l : Fin n,
      M i j * N k l *
        ((if i = j ∧ k = l then (1 : ℝ) else 0) +
          (if i = k ∧ j = l then (1 : ℝ) else 0) +
          (if i = l ∧ j = k then (1 : ℝ) else 0)) =
      (M i j * N k l * if i = j ∧ k = l then (1 : ℝ) else 0) +
      (M i j * N k l * if i = l ∧ j = k then (1 : ℝ) else 0) +
      (M i j * N k l * if i = k ∧ j = l then (1 : ℝ) else 0) := by
    intro i j k l; ring
  simp_rw [hsplit, Finset.sum_add_distrib]
  have h1 : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
      M i j * N k l * if i = j ∧ k = l then (1 : ℝ) else 0) = M.trace * N.trace := by
    have hinner : ∀ i j : Fin n,
        (∑ k : Fin n, ∑ l : Fin n, M i j * N k l * if i = j ∧ k = l then (1 : ℝ) else 0) =
          if i = j then M i i * N.trace else 0 := by
      intro i j
      by_cases hij : i = j
      · subst hij
        simp only [true_and, ite_true, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
          Finset.mem_univ, Matrix.trace, Matrix.diag, Finset.mul_sum]
      · simp [hij]
    simp_rw [hinner]
    simp [Matrix.trace, Matrix.diag, Finset.sum_mul]
  have h2 : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
      M i j * N k l * if i = l ∧ j = k then (1 : ℝ) else 0) = (M * N).trace := by
    have hinner : ∀ i j : Fin n,
        (∑ k : Fin n, ∑ l : Fin n, M i j * N k l * if i = l ∧ j = k then (1 : ℝ) else 0) =
          M i j * N j i := by
      intro i j
      rw [Finset.sum_eq_single j]
      · rw [Finset.sum_eq_single i]
        · simp
        · intro l _ hli; simp [Ne.symm hli]
        · intro hi; exact False.elim (hi (Finset.mem_univ i))
      · intro k _ hkj
        refine Finset.sum_eq_zero fun l _ ↦ ?_
        simp [Ne.symm hkj]
      · intro hj; exact False.elim (hj (Finset.mem_univ j))
    simp_rw [hinner]
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  have h3 : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
      M i j * N k l * if i = k ∧ j = l then (1 : ℝ) else 0) = (M * Nᵀ).trace := by
    have hinner : ∀ i j : Fin n,
        (∑ k : Fin n, ∑ l : Fin n, M i j * N k l * if i = k ∧ j = l then (1 : ℝ) else 0) =
          M i j * N i j := by
      intro i j
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j]
        · simp
        · intro l _ hlj; simp [Ne.symm hlj]
        · intro hj; exact False.elim (hj (Finset.mem_univ j))
      · intro k _ hki
        refine Finset.sum_eq_zero fun l _ ↦ ?_
        simp [Ne.symm hki]
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
    simp_rw [hinner]
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  rw [h1, h2, h3]

/-- Standard Gaussian integral of a single quadratic form (Lebesgue prefactor form):
`(2π)^(-n/2) ∫ ⟪z, M z⟫ exp (-(1/2) ‖z‖²) dz = Tr(M)` for any real matrix `M`. -/
theorem stdGaussian_quadForm_integral {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    (2 * Real.pi) ^ (-(n : ℝ) / 2) *
      ∫ z : EuclideanSpace ℝ (Fin n),
        ⟪z, M.toEuclideanLin z⟫_ℝ * Real.exp (-(1 / 2 : ℝ) * ‖z‖ ^ 2) =
      M.trace := by
  rw [← integral_stdGaussian_eq_mul_integral_volume]
  exact integral_quadForm_stdGaussian M

/-- Standard Gaussian integral of a product of two quadratic forms (Lebesgue prefactor form):
`(2π)^(-n/2) ∫ ⟪z, M z⟫ ⟪z, N z⟫ exp (-(1/2) ‖z‖²) dz = Tr(M) Tr(N) + Tr(M N) + Tr(M Nᵀ)`
for any real matrices `M, N`. -/
theorem stdGaussian_quadForm_mul_integral {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℝ) :
    (2 * Real.pi) ^ (-(n : ℝ) / 2) *
      ∫ z : EuclideanSpace ℝ (Fin n),
        ⟪z, M.toEuclideanLin z⟫_ℝ * ⟪z, N.toEuclideanLin z⟫_ℝ *
          Real.exp (-(1 / 2 : ℝ) * ‖z‖ ^ 2) =
      M.trace * N.trace + (M * N).trace + (M * Nᵀ).trace := by
  rw [← integral_stdGaussian_eq_mul_integral_volume]
  exact integral_quadForm_mul_stdGaussian M N

/-! ### Part 3: General Wick's theorem for a positive-definite quadratic form `A` -/

private theorem multivariateGaussianPDFReal_inv_eq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (u : EuclideanSpace ℝ (Fin n)) :
    TauCeti.Probability.multivariateGaussianPDFReal 0 A⁻¹ u =
      ((2 * Real.pi) ^ (-(n : ℝ) / 2) * A.det ^ ((1 : ℝ) / 2)) *
        Real.exp (-(1 / 2 : ℝ) * ⟪u, A.toEuclideanLin u⟫_ℝ) := by
  have hdet_pos : 0 < A.det := hA.det_pos
  have hinv_inv : (A⁻¹)⁻¹ = A := Matrix.nonsing_inv_nonsing_inv A hdet_pos.ne'.isUnit
  have hdet_inv : (A⁻¹).det = A.det⁻¹ := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  have hdet_rpow : (A⁻¹).det ^ (-(1 : ℝ) / 2) = A.det ^ ((1 : ℝ) / 2) := by
    rw [hdet_inv, Real.inv_rpow hdet_pos.le, ← Real.rpow_neg hdet_pos.le]
    congr 1; ring
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
  simp only [Fintype.card_fin, sub_zero, hinv_inv, hdet_rpow]
  congr 2
  ring

private theorem mul_integral_exp_neg_half_quadForm_eq_integral_stdGaussian
    {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Continuous f) :
    (2 * Real.pi) ^ (-(n : ℝ) / 2) *
      ∫ u : EuclideanSpace ℝ (Fin n),
        f u * Real.exp (-(1 / 2 : ℝ) * ⟪u, A.toEuclideanLin u⟫_ℝ) =
      (∫ z : EuclideanSpace ℝ (Fin n),
        f (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt A⁻¹) z)
          ∂stdGaussian (EuclideanSpace ℝ (Fin n))) *
        A.det ^ (-(1 / 2 : ℝ)) := by
  have hS : A⁻¹.PosDef := Matrix.posDef_inv_iff.mpr hA
  have hdet_pos : 0 < A.det := hA.det_pos
  have hprob_eq :
      ∫ u : EuclideanSpace ℝ (Fin n), f u ∂multivariateGaussian 0 A⁻¹ =
        ∫ z : EuclideanSpace ℝ (Fin n),
          f (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt A⁻¹) z)
            ∂stdGaussian (EuclideanSpace ℝ (Fin n)) := by
    rw [TauCeti.Probability.multivariateGaussian_zero_eq_map_stdGaussian_sqrt A⁻¹]
    exact integral_map
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt A⁻¹)).continuous.measurable.aemeasurable
      hf.aestronglyMeasurable
  have hdens_eq :
      ∫ u : EuclideanSpace ℝ (Fin n), f u ∂multivariateGaussian 0 A⁻¹ =
        A.det ^ ((1 : ℝ) / 2) * ((2 * Real.pi) ^ (-(n : ℝ) / 2) *
          ∫ u : EuclideanSpace ℝ (Fin n),
            f u * Real.exp (-(1 / 2 : ℝ) * ⟪u, A.toEuclideanLin u⟫_ℝ)) := by
    rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hS 0]
    rw [integral_withDensity_eq_integral_toReal_smul
      (TauCeti.Probability.measurable_multivariateGaussianPDF 0 A⁻¹)
      (Filter.Eventually.of_forall fun u ↦
        TauCeti.Probability.multivariateGaussianPDF_lt_top 0 A⁻¹ u)]
    have hrw : (fun u : EuclideanSpace ℝ (Fin n) ↦
        (TauCeti.Probability.multivariateGaussianPDF 0 A⁻¹ u).toReal • f u) =
        fun u ↦ (A.det ^ ((1 : ℝ) / 2) * (2 * Real.pi) ^ (-(n : ℝ) / 2)) *
          (f u * Real.exp (-(1 / 2 : ℝ) * ⟪u, A.toEuclideanLin u⟫_ℝ)) := by
      ext u
      rw [TauCeti.Probability.toReal_multivariateGaussianPDF, smul_eq_mul,
        multivariateGaussianPDFReal_inv_eq hA u]
      ring
    rw [hrw, integral_const_mul, mul_assoc]
  have hcomb : A.det ^ ((1 : ℝ) / 2) * ((2 * Real.pi) ^ (-(n : ℝ) / 2) *
      ∫ u : EuclideanSpace ℝ (Fin n),
        f u * Real.exp (-(1 / 2 : ℝ) * ⟪u, A.toEuclideanLin u⟫_ℝ)) =
      ∫ z : EuclideanSpace ℝ (Fin n),
        f (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt A⁻¹) z)
          ∂stdGaussian (EuclideanSpace ℝ (Fin n)) :=
    hdens_eq.symm.trans hprob_eq
  have hcancel : A.det ^ (-(1 / 2 : ℝ)) * A.det ^ ((1 : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add hdet_pos]
    have hz : -(1 / 2 : ℝ) + (1 : ℝ) / 2 = 0 := by ring
    rw [hz, Real.rpow_zero]
  have hmul := congrArg (A.det ^ (-(1 / 2 : ℝ)) * ·) hcomb
  rw [← mul_assoc, hcancel, one_mul, mul_comm (A.det ^ (-(1 / 2 : ℝ)))] at hmul
  exact hmul

private theorem integrable_mul_exp_neg_half_quadForm_of_stdGaussian
    {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Continuous f)
    (hint : Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦
        f (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt A⁻¹) z))
      (stdGaussian (EuclideanSpace ℝ (Fin n)))) :
    Integrable (fun u : EuclideanSpace ℝ (Fin n) ↦
        f u * Real.exp (-(1 / 2 : ℝ) * ⟪u, A.toEuclideanLin u⟫_ℝ)) volume := by
  have hS : A⁻¹.PosDef := Matrix.posDef_inv_iff.mpr hA
  have hdet_pos : 0 < A.det := hA.det_pos
  have hmg : Integrable f (multivariateGaussian 0 A⁻¹) := by
    rw [TauCeti.Probability.multivariateGaussian_zero_eq_map_stdGaussian_sqrt A⁻¹]
    exact (integrable_map_measure hf.aestronglyMeasurable
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt A⁻¹)).continuous.measurable.aemeasurable).mpr hint
  rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hS 0,
    integrable_withDensity_iff
      (TauCeti.Probability.measurable_multivariateGaussianPDF 0 A⁻¹)
      (Filter.Eventually.of_forall fun u ↦
        TauCeti.Probability.multivariateGaussianPDF_lt_top 0 A⁻¹ u)] at hmg
  set c : ℝ := (2 * Real.pi) ^ (-(n : ℝ) / 2) * A.det ^ ((1 : ℝ) / 2)
  have hc_pos : 0 < c := by positivity
  have hscaled := hmg.const_mul c⁻¹
  refine hscaled.congr (Filter.Eventually.of_forall fun u ↦ ?_)
  dsimp only
  rw [TauCeti.Probability.toReal_multivariateGaussianPDF,
    multivariateGaussianPDFReal_inv_eq hA u]
  have hc_ne : c ≠ 0 := hc_pos.ne'
  calc
    c⁻¹ * (f u * (c * Real.exp (-(1 / 2 : ℝ) * ⟪u, A.toEuclideanLin u⟫_ℝ)))
        = (c⁻¹ * c) * (f u * Real.exp (-(1 / 2 : ℝ) * ⟪u, A.toEuclideanLin u⟫_ℝ)) := by ring
    _ = f u * Real.exp (-(1 / 2 : ℝ) * ⟪u, A.toEuclideanLin u⟫_ℝ) := by
          rw [inv_mul_cancel₀ hc_ne, one_mul]

/-- Integrability of the Gaussian exponential `u ↦ exp (-(1/2) ⟪u, A u⟫)` for positive-definite
`A`. -/
theorem integrable_exp_neg_half_quadForm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    Integrable (fun u : EuclideanSpace ℝ (Fin n) ↦
        Real.exp (-(1 / 2 : ℝ) * ⟪u, A.toEuclideanLin u⟫_ℝ)) volume := by
  have h := integrable_mul_exp_neg_half_quadForm_of_stdGaussian hA (f := fun _ ↦ (1 : ℝ))
    continuous_const (integrable_const (1 : ℝ))
  simpa using h

/-- Integrability of a quadratic form weighted by the Gaussian exponential
`u ↦ ⟪u, S u⟫ exp (-(1/2) ⟪u, A u⟫)` for positive-definite `A` and arbitrary `S`. -/
theorem integrable_quadForm_mul_exp_neg_half_quadForm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (S : Matrix (Fin n) (Fin n) ℝ) :
    Integrable (fun u : EuclideanSpace ℝ (Fin n) ↦
        ⟪u, S.toEuclideanLin u⟫_ℝ * Real.exp (-(1 / 2 : ℝ) * ⟪u, A.toEuclideanLin u⟫_ℝ))
      volume := by
  refine integrable_mul_exp_neg_half_quadForm_of_stdGaussian hA (continuous_quadForm S) ?_
  have hrw : (fun z : EuclideanSpace ℝ (Fin n) ↦
      ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt A⁻¹) z,
        S.toEuclideanLin (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt A⁻¹) z)⟫_ℝ) =
      fun z ↦ ⟪z, (CFC.sqrt A⁻¹ * S * CFC.sqrt A⁻¹).toEuclideanLin z⟫_ℝ := by
    ext z
    exact Matrix.inner_toEuclideanCLM_sqrt_toEuclideanLin A⁻¹ S z
  rw [hrw]
  exact integrable_quadForm_stdGaussian _

/-- Integrability of a product of two quadratic forms weighted by the Gaussian exponential
`u ↦ ⟪u, S u⟫ ⟪u, T u⟫ exp (-(1/2) ⟪u, A u⟫)` for positive-definite `A` and arbitrary `S, T`. -/
theorem integrable_quadForm_mul_quadForm_mul_exp_neg_half_quadForm {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) (S T : Matrix (Fin n) (Fin n) ℝ) :
    Integrable (fun u : EuclideanSpace ℝ (Fin n) ↦
        ⟪u, S.toEuclideanLin u⟫_ℝ * ⟪u, T.toEuclideanLin u⟫_ℝ *
          Real.exp (-(1 / 2 : ℝ) * ⟪u, A.toEuclideanLin u⟫_ℝ)) volume := by
  refine integrable_mul_exp_neg_half_quadForm_of_stdGaussian hA
    ((continuous_quadForm S).mul (continuous_quadForm T)) ?_
  have hrw : (fun z : EuclideanSpace ℝ (Fin n) ↦
      ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt A⁻¹) z,
        S.toEuclideanLin (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt A⁻¹) z)⟫_ℝ *
      ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt A⁻¹) z,
        T.toEuclideanLin (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt A⁻¹) z)⟫_ℝ) =
      fun z ↦ ⟪z, (CFC.sqrt A⁻¹ * S * CFC.sqrt A⁻¹).toEuclideanLin z⟫_ℝ *
        ⟪z, (CFC.sqrt A⁻¹ * T * CFC.sqrt A⁻¹).toEuclideanLin z⟫_ℝ := by
    ext z
    rw [Matrix.inner_toEuclideanCLM_sqrt_toEuclideanLin A⁻¹ S z,
      Matrix.inner_toEuclideanCLM_sqrt_toEuclideanLin A⁻¹ T z]
  rw [hrw]
  exact integrable_quadForm_mul_stdGaussian _ _

/-- General first-order Wick identity for a positive-definite real symmetric matrix `A` and an
arbitrary real matrix `S` (no symmetry assumed on `S`):
`(2π)^(-n/2) ∫ ⟪u, S u⟫ exp (-(1/2) ⟪u, A u⟫) du = Tr(S A⁻¹) (det A)^(-1/2)`. -/
theorem gaussian_quadForm_integral {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (S : Matrix (Fin n) (Fin n) ℝ) :
    (2 * Real.pi) ^ (-(n : ℝ) / 2) *
      ∫ u : EuclideanSpace ℝ (Fin n),
        ⟪u, S.toEuclideanLin u⟫_ℝ * Real.exp (-(1 / 2 : ℝ) * ⟪u, A.toEuclideanLin u⟫_ℝ) =
      (S * A⁻¹).trace * A.det ^ (-(1 / 2 : ℝ)) := by
  have hS : A⁻¹.PosSemidef := (Matrix.posDef_inv_iff.mpr hA).posSemidef
  rw [mul_integral_exp_neg_half_quadForm_eq_integral_stdGaussian hA (continuous_quadForm S)]
  have hrw : (fun z : EuclideanSpace ℝ (Fin n) ↦
      ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt A⁻¹) z,
        S.toEuclideanLin (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt A⁻¹) z)⟫_ℝ) =
      fun z ↦ ⟪z, (CFC.sqrt A⁻¹ * S * CFC.sqrt A⁻¹).toEuclideanLin z⟫_ℝ := by
    ext z
    exact Matrix.inner_toEuclideanCLM_sqrt_toEuclideanLin A⁻¹ S z
  rw [hrw, integral_quadForm_stdGaussian, hS.trace_sqrt_mul_mul_sqrt S]

/-- Normalized-measure version of `gaussian_quadForm_integral`. -/
theorem gaussian_quadForm_integral_normGaussianVol {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (S : Matrix (Fin n) (Fin n) ℝ) :
    ∫ u : EuclideanSpace ℝ (Fin n),
        ⟪u, S.toEuclideanLin u⟫_ℝ * Real.exp (-(1 / 2 : ℝ) * ⟪u, A.toEuclideanLin u⟫_ℝ)
        ∂normGaussianVol n =
      (S * A⁻¹).trace * A.det ^ (-(1 / 2 : ℝ)) := by
  rw [integral_normGaussianVol, smul_eq_mul, gaussian_quadForm_integral hA S]

/-- General second-order Wick identity for a positive-definite real symmetric matrix `A` and
arbitrary real matrices `S, T` (no symmetry assumed on `S` or `T`):
`(2π)^(-n/2) ∫ ⟪u, S u⟫ ⟪u, T u⟫ exp (-(1/2) ⟪u, A u⟫) du =
  (Tr(S A⁻¹) Tr(T A⁻¹) + Tr(S A⁻¹ T A⁻¹) + Tr(S A⁻¹ Tᵀ A⁻¹)) (det A)^(-1/2)`. -/
theorem gaussian_quadForm_mul_integral {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (S T : Matrix (Fin n) (Fin n) ℝ) :
    (2 * Real.pi) ^ (-(n : ℝ) / 2) *
      ∫ u : EuclideanSpace ℝ (Fin n),
        ⟪u, S.toEuclideanLin u⟫_ℝ * ⟪u, T.toEuclideanLin u⟫_ℝ *
          Real.exp (-(1 / 2 : ℝ) * ⟪u, A.toEuclideanLin u⟫_ℝ) =
      ((S * A⁻¹).trace * (T * A⁻¹).trace +
        (S * A⁻¹ * T * A⁻¹).trace +
        (S * A⁻¹ * Tᵀ * A⁻¹).trace) * A.det ^ (-(1 / 2 : ℝ)) := by
  have hS : A⁻¹.PosSemidef := (Matrix.posDef_inv_iff.mpr hA).posSemidef
  let R : Matrix (Fin n) (Fin n) ℝ := CFC.sqrt A⁻¹
  have hR_sq : R * R = A⁻¹ := CFC.sqrt_mul_sqrt_self A⁻¹ hS.nonneg
  have hR_symm : Rᵀ = R := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg A⁻¹)).isHermitian.eq
  rw [mul_integral_exp_neg_half_quadForm_eq_integral_stdGaussian hA
    (f := fun u : EuclideanSpace ℝ (Fin n) ↦
      ⟪u, S.toEuclideanLin u⟫_ℝ * ⟪u, T.toEuclideanLin u⟫_ℝ)
    ((continuous_quadForm S).mul (continuous_quadForm T))]
  have hrw : (fun z : EuclideanSpace ℝ (Fin n) ↦
      ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) R z,
        S.toEuclideanLin (Matrix.toEuclideanCLM (𝕜 := ℝ) R z)⟫_ℝ *
      ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) R z,
        T.toEuclideanLin (Matrix.toEuclideanCLM (𝕜 := ℝ) R z)⟫_ℝ) =
      fun z ↦ ⟪z, (R * S * R).toEuclideanLin z⟫_ℝ * ⟪z, (R * T * R).toEuclideanLin z⟫_ℝ := by
    ext z
    rw [Matrix.inner_toEuclideanCLM_sqrt_toEuclideanLin A⁻¹ S z,
      Matrix.inner_toEuclideanCLM_sqrt_toEuclideanLin A⁻¹ T z]
  change (∫ z : EuclideanSpace ℝ (Fin n),
      ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) R z,
        S.toEuclideanLin (Matrix.toEuclideanCLM (𝕜 := ℝ) R z)⟫_ℝ *
      ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) R z,
        T.toEuclideanLin (Matrix.toEuclideanCLM (𝕜 := ℝ) R z)⟫_ℝ
      ∂stdGaussian (EuclideanSpace ℝ (Fin n))) * A.det ^ (-(1 / 2 : ℝ)) = _
  rw [hrw, integral_quadForm_mul_stdGaussian]
  congr 1
  have htrS : (R * S * R).trace = (S * A⁻¹).trace := hS.trace_sqrt_mul_mul_sqrt S
  have htrT : (R * T * R).trace = (T * A⁻¹).trace := hS.trace_sqrt_mul_mul_sqrt T
  have htr_prod : ∀ X Y : Matrix (Fin n) (Fin n) ℝ,
      ((R * X * R) * (R * Y * R)).trace = (X * A⁻¹ * Y * A⁻¹).trace := by
    intro X Y
    have hreassoc : (R * X * R) * (R * Y * R) = R * (X * (R * R) * Y) * R := by
      simp only [Matrix.mul_assoc]
    rw [hreassoc, hR_sq]
    simpa [Matrix.mul_assoc] using hS.trace_sqrt_mul_mul_sqrt (X * A⁻¹ * Y)
  have hT_trans : (R * T * R)ᵀ = R * Tᵀ * R := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hR_symm, Matrix.mul_assoc]
  rw [htrS, htrT, htr_prod S T, hT_trans, htr_prod S Tᵀ]

/-- Normalized-measure version of `gaussian_quadForm_mul_integral`. -/
theorem gaussian_quadForm_mul_integral_normGaussianVol {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (S T : Matrix (Fin n) (Fin n) ℝ) :
    ∫ u : EuclideanSpace ℝ (Fin n),
        ⟪u, S.toEuclideanLin u⟫_ℝ * ⟪u, T.toEuclideanLin u⟫_ℝ *
          Real.exp (-(1 / 2 : ℝ) * ⟪u, A.toEuclideanLin u⟫_ℝ) ∂normGaussianVol n =
      ((S * A⁻¹).trace * (T * A⁻¹).trace +
        (S * A⁻¹ * T * A⁻¹).trace +
        (S * A⁻¹ * Tᵀ * A⁻¹).trace) * A.det ^ (-(1 / 2 : ℝ)) := by
  rw [integral_normGaussianVol, smul_eq_mul, gaussian_quadForm_mul_integral hA S T]

/-- Symmetric second-order Wick identity (used in `LemGaudinOnA`): when `T` is symmetric,
`(2π)^(-n/2) ∫ ⟪u, S u⟫ ⟪u, T u⟫ exp (-(1/2) ⟪u, A u⟫) du =
  (Tr(S A⁻¹) Tr(T A⁻¹) + 2 Tr(S A⁻¹ T A⁻¹)) (det A)^(-1/2)`. -/
theorem gaussian_quadForm_mul_integral_of_isSymm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (S : Matrix (Fin n) (Fin n) ℝ) {T : Matrix (Fin n) (Fin n) ℝ}
    (hT : T.IsSymm) :
    (2 * Real.pi) ^ (-(n : ℝ) / 2) *
      ∫ u : EuclideanSpace ℝ (Fin n),
        ⟪u, S.toEuclideanLin u⟫_ℝ * ⟪u, T.toEuclideanLin u⟫_ℝ *
          Real.exp (-(1 / 2 : ℝ) * ⟪u, A.toEuclideanLin u⟫_ℝ) =
      ((S * A⁻¹).trace * (T * A⁻¹).trace + 2 * (S * A⁻¹ * T * A⁻¹).trace) *
        A.det ^ (-(1 / 2 : ℝ)) := by
  rw [gaussian_quadForm_mul_integral hA S T, hT.eq]
  ring

/-- Normalized-measure version of `gaussian_quadForm_mul_integral_of_isSymm`. -/
theorem gaussian_quadForm_mul_integral_of_isSymm_normGaussianVol {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) (S : Matrix (Fin n) (Fin n) ℝ)
    {T : Matrix (Fin n) (Fin n) ℝ} (hT : T.IsSymm) :
    ∫ u : EuclideanSpace ℝ (Fin n),
        ⟪u, S.toEuclideanLin u⟫_ℝ * ⟪u, T.toEuclideanLin u⟫_ℝ *
          Real.exp (-(1 / 2 : ℝ) * ⟪u, A.toEuclideanLin u⟫_ℝ) ∂normGaussianVol n =
      ((S * A⁻¹).trace * (T * A⁻¹).trace + 2 * (S * A⁻¹ * T * A⁻¹).trace) *
        A.det ^ (-(1 / 2 : ℝ)) := by
  rw [integral_normGaussianVol, smul_eq_mul, gaussian_quadForm_mul_integral_of_isSymm hA S hT]

/-- Left-symmetric variant of `gaussian_quadForm_mul_integral_of_isSymm`: the factor `2` also
holds whenever `S` is symmetric (with `T` arbitrary). -/
theorem gaussian_quadForm_mul_integral_of_isSymm_left {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.IsSymm)
    (T : Matrix (Fin n) (Fin n) ℝ) :
    (2 * Real.pi) ^ (-(n : ℝ) / 2) *
      ∫ u : EuclideanSpace ℝ (Fin n),
        ⟪u, S.toEuclideanLin u⟫_ℝ * ⟪u, T.toEuclideanLin u⟫_ℝ *
          Real.exp (-(1 / 2 : ℝ) * ⟪u, A.toEuclideanLin u⟫_ℝ) =
      ((S * A⁻¹).trace * (T * A⁻¹).trace + 2 * (S * A⁻¹ * T * A⁻¹).trace) *
        A.det ^ (-(1 / 2 : ℝ)) := by
  have hAinv_symm : (A⁻¹)ᵀ = A⁻¹ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.posDef_inv_iff.mpr hA).isHermitian.eq
  have htr : (S * A⁻¹ * Tᵀ * A⁻¹).trace = (S * A⁻¹ * T * A⁻¹).trace := by
    calc
      (S * A⁻¹ * Tᵀ * A⁻¹).trace
          = ((S * A⁻¹ * Tᵀ * A⁻¹)ᵀ).trace := (Matrix.trace_transpose _).symm
      _ = (A⁻¹ * T * A⁻¹ * S).trace := by
            simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hAinv_symm, hS.eq,
              Matrix.mul_assoc]
      _ = (S * A⁻¹ * T * A⁻¹).trace := by
            simpa [Matrix.mul_assoc] using Matrix.trace_mul_comm (A⁻¹ * T * A⁻¹) S
  rw [gaussian_quadForm_mul_integral hA S T, htr]
  ring

/-! ### Part 4: Lemma 3.2 (`lem:wick`), sharp repair, and erratum counterexample -/

private theorem inner_toEuclideanLin_mul_eq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (B : Matrix (Fin n) (Fin n) ℝ) (u : EuclideanSpace ℝ (Fin n)) :
    ⟪B.toEuclideanLin u, A.toEuclideanLin u⟫_ℝ = ⟪u, (A * B).toEuclideanLin u⟫_ℝ := by
  have h1 : ⟪B.toEuclideanLin u, A.toEuclideanLin u⟫_ℝ =
      ⟪A.toEuclideanLin u, B.toEuclideanLin u⟫_ℝ := real_inner_comm _ _
  rw [h1]
  have h2 : ⟪A.toEuclideanLin u, B.toEuclideanLin u⟫_ℝ =
      ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) A u, B.toEuclideanLin u⟫_ℝ := by
    rw [Matrix.toEuclideanCLM_apply]
  rw [h2, ← ContinuousLinearMap.adjoint_inner_right, Matrix.adjoint_toEuclideanCLM,
    Matrix.conjTranspose_eq_transpose_of_trivial, hA.eq, Matrix.toEuclideanCLM_apply]
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]

/-- Lemma 3.2 (`lem:wick`), first identity (holds for all `B`, without symmetry assumptions):
`(2π)^(-n/2) ∫ ⟪B u, A u⟫ exp (-(1/2) ⟪u, A u⟫) du = Tr(B) (det A)^(-1/2)`. -/
theorem lemWick_part1 {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (B : Matrix (Fin n) (Fin n) ℝ) :
    (2 * Real.pi) ^ (-(n : ℝ) / 2) *
      ∫ u : EuclideanSpace ℝ (Fin n),
        ⟪B.toEuclideanLin u, A.toEuclideanLin u⟫_ℝ *
          Real.exp (-(1 / 2 : ℝ) * ⟪u, A.toEuclideanLin u⟫_ℝ) =
      B.trace * A.det ^ (-(1 / 2 : ℝ)) := by
  have hA_symm : A.IsSymm := Matrix.isHermitian_iff_isSymm.mp hA.isHermitian
  have hA_inv : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hA.det_pos.ne'.isUnit
  have hrw : (fun u : EuclideanSpace ℝ (Fin n) ↦
      ⟪B.toEuclideanLin u, A.toEuclideanLin u⟫_ℝ *
        Real.exp (-(1 / 2 : ℝ) * ⟪u, A.toEuclideanLin u⟫_ℝ)) =
      fun u ↦ ⟪u, (A * B).toEuclideanLin u⟫_ℝ *
        Real.exp (-(1 / 2 : ℝ) * ⟪u, A.toEuclideanLin u⟫_ℝ) := by
    ext u
    rw [inner_toEuclideanLin_mul_eq hA_symm B u]
  rw [hrw, gaussian_quadForm_integral hA (A * B)]
  have htr : (A * B * A⁻¹).trace = B.trace := by
    rw [Matrix.trace_mul_cycle, hA_inv, Matrix.one_mul]
  rw [htr]

/-- Normalized-measure version of `lemWick_part1`. -/
theorem lemWick_part1_normGaussianVol {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (B : Matrix (Fin n) (Fin n) ℝ) :
    ∫ u : EuclideanSpace ℝ (Fin n),
        ⟪B.toEuclideanLin u, A.toEuclideanLin u⟫_ℝ *
          Real.exp (-(1 / 2 : ℝ) * ⟪u, A.toEuclideanLin u⟫_ℝ) ∂normGaussianVol n =
      B.trace * A.det ^ (-(1 / 2 : ℝ)) := by
  rw [integral_normGaussianVol, smul_eq_mul, lemWick_part1 hA B]

/-- Lemma 3.2 (`lem:wick`), exact general second identity (for any real matrices `B, C`):
`(2π)^(-n/2) ∫ ⟪B u, A u⟫ ⟪C u, A u⟫ exp (-(1/2) ⟪u, A u⟫) du =
  (Tr(B) Tr(C) + Tr(B C) + Tr(A B A⁻¹ Cᵀ)) (det A)^(-1/2)`. -/
theorem lemWick_general_part2 {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (B C : Matrix (Fin n) (Fin n) ℝ) :
    (2 * Real.pi) ^ (-(n : ℝ) / 2) *
      ∫ u : EuclideanSpace ℝ (Fin n),
        ⟪B.toEuclideanLin u, A.toEuclideanLin u⟫_ℝ *
        ⟪C.toEuclideanLin u, A.toEuclideanLin u⟫_ℝ *
          Real.exp (-(1 / 2 : ℝ) * ⟪u, A.toEuclideanLin u⟫_ℝ) =
      (B.trace * C.trace + (B * C).trace + (A * B * A⁻¹ * Cᵀ).trace) *
        A.det ^ (-(1 / 2 : ℝ)) := by
  have hA_symm : A.IsSymm := Matrix.isHermitian_iff_isSymm.mp hA.isHermitian
  have hA_inv : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hA.det_pos.ne'.isUnit
  have hmul_inv : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hA.det_pos.ne'.isUnit
  have hrw : (fun u : EuclideanSpace ℝ (Fin n) ↦
      ⟪B.toEuclideanLin u, A.toEuclideanLin u⟫_ℝ *
      ⟪C.toEuclideanLin u, A.toEuclideanLin u⟫_ℝ *
        Real.exp (-(1 / 2 : ℝ) * ⟪u, A.toEuclideanLin u⟫_ℝ)) =
      fun u ↦ ⟪u, (A * B).toEuclideanLin u⟫_ℝ * ⟪u, (A * C).toEuclideanLin u⟫_ℝ *
        Real.exp (-(1 / 2 : ℝ) * ⟪u, A.toEuclideanLin u⟫_ℝ) := by
    ext u
    rw [inner_toEuclideanLin_mul_eq hA_symm B u, inner_toEuclideanLin_mul_eq hA_symm C u]
  rw [hrw, gaussian_quadForm_mul_integral hA (A * B) (A * C)]
  congr 1
  have htrB : (A * B * A⁻¹).trace = B.trace := by
    rw [Matrix.trace_mul_cycle, hA_inv, Matrix.one_mul]
  have htrC : (A * C * A⁻¹).trace = C.trace := by
    rw [Matrix.trace_mul_cycle, hA_inv, Matrix.one_mul]
  have htrBC : (A * B * A⁻¹ * (A * C) * A⁻¹).trace = (B * C).trace := by
    have hsimp : A * B * A⁻¹ * (A * C) * A⁻¹ = A * (B * C) * A⁻¹ := by
      calc
        A * B * A⁻¹ * (A * C) * A⁻¹
            = A * B * (A⁻¹ * A) * C * A⁻¹ := by simp only [Matrix.mul_assoc]
        _ = A * (B * C) * A⁻¹ := by rw [hA_inv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [hsimp, Matrix.trace_mul_cycle, hA_inv, Matrix.one_mul]
  have htr_cross : (A * B * A⁻¹ * (A * C)ᵀ * A⁻¹).trace = (A * B * A⁻¹ * Cᵀ).trace := by
    rw [Matrix.transpose_mul, hA_symm.eq]
    have hsimp : A * B * A⁻¹ * (Cᵀ * A) * A⁻¹ = A * B * A⁻¹ * Cᵀ := by
      calc
        A * B * A⁻¹ * (Cᵀ * A) * A⁻¹
            = A * B * A⁻¹ * Cᵀ * (A * A⁻¹) := by simp only [Matrix.mul_assoc]
        _ = A * B * A⁻¹ * Cᵀ := by rw [hmul_inv, Matrix.mul_one]
    rw [hsimp]
  rw [htrB, htrC, htrBC, htr_cross]

/-- Normalized-measure version of `lemWick_general_part2`. -/
theorem lemWick_general_part2_normGaussianVol {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (B C : Matrix (Fin n) (Fin n) ℝ) :
    ∫ u : EuclideanSpace ℝ (Fin n),
        ⟪B.toEuclideanLin u, A.toEuclideanLin u⟫_ℝ *
        ⟪C.toEuclideanLin u, A.toEuclideanLin u⟫_ℝ *
          Real.exp (-(1 / 2 : ℝ) * ⟪u, A.toEuclideanLin u⟫_ℝ) ∂normGaussianVol n =
      (B.trace * C.trace + (B * C).trace + (A * B * A⁻¹ * Cᵀ).trace) *
        A.det ^ (-(1 / 2 : ℝ)) := by
  rw [integral_normGaussianVol, smul_eq_mul, lemWick_general_part2 hA B C]

/-- Lemma 3.2 (`lem:wick`), sharp repaired second identity (right-self-adjoint condition):
when `(A * C).IsSymm` (equivalently `Cᵀ * A = A * C`),
`(2π)^(-n/2) ∫ ⟪B u, A u⟫ ⟪C u, A u⟫ exp (-(1/2) ⟪u, A u⟫) du =
  (Tr(B) Tr(C) + 2 Tr(B C)) (det A)^(-1/2)`. -/
theorem lemWick_part2_of_mul_isSymm_right {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (B : Matrix (Fin n) (Fin n) ℝ) {C : Matrix (Fin n) (Fin n) ℝ} (hAC : (A * C).IsSymm) :
    (2 * Real.pi) ^ (-(n : ℝ) / 2) *
      ∫ u : EuclideanSpace ℝ (Fin n),
        ⟪B.toEuclideanLin u, A.toEuclideanLin u⟫_ℝ *
        ⟪C.toEuclideanLin u, A.toEuclideanLin u⟫_ℝ *
          Real.exp (-(1 / 2 : ℝ) * ⟪u, A.toEuclideanLin u⟫_ℝ) =
      (B.trace * C.trace + 2 * (B * C).trace) * A.det ^ (-(1 / 2 : ℝ)) := by
  have hA_symm : A.IsSymm := Matrix.isHermitian_iff_isSymm.mp hA.isHermitian
  have hA_inv : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hA.det_pos.ne'.isUnit
  have hmul_inv : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hA.det_pos.ne'.isUnit
  have hC_rel : Cᵀ * A = A * C := by
    have h := hAC.eq
    rwa [Matrix.transpose_mul, hA_symm.eq] at h
  have htr : (A * B * A⁻¹ * Cᵀ).trace = (B * C).trace := by
    have h1 : A⁻¹ * Cᵀ = C * A⁻¹ := by
      calc
        A⁻¹ * Cᵀ = A⁻¹ * Cᵀ * (A * A⁻¹) := by rw [hmul_inv, Matrix.mul_one]
        _ = A⁻¹ * (Cᵀ * A) * A⁻¹ := by simp only [Matrix.mul_assoc]
        _ = A⁻¹ * (A * C) * A⁻¹ := by rw [hC_rel]
        _ = (A⁻¹ * A) * C * A⁻¹ := by simp only [Matrix.mul_assoc]
        _ = C * A⁻¹ := by rw [hA_inv, Matrix.one_mul]
    calc
      (A * B * A⁻¹ * Cᵀ).trace
          = (A * B * (A⁻¹ * Cᵀ)).trace := by simp only [Matrix.mul_assoc]
      _ = (A * B * (C * A⁻¹)).trace := by rw [h1]
      _ = (A * (B * C) * A⁻¹).trace := by simp only [Matrix.mul_assoc]
      _ = (A⁻¹ * A * (B * C)).trace := by rw [Matrix.trace_mul_cycle]
      _ = (B * C).trace := by rw [hA_inv, Matrix.one_mul]
  rw [lemWick_general_part2 hA B C, htr]
  ring

/-- Normalized-measure version of `lemWick_part2_of_mul_isSymm_right`. -/
theorem lemWick_part2_of_mul_isSymm_normGaussianVol {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (B : Matrix (Fin n) (Fin n) ℝ) {C : Matrix (Fin n) (Fin n) ℝ}
    (hAC : (A * C).IsSymm) :
    ∫ u : EuclideanSpace ℝ (Fin n),
        ⟪B.toEuclideanLin u, A.toEuclideanLin u⟫_ℝ *
        ⟪C.toEuclideanLin u, A.toEuclideanLin u⟫_ℝ *
          Real.exp (-(1 / 2 : ℝ) * ⟪u, A.toEuclideanLin u⟫_ℝ) ∂normGaussianVol n =
      (B.trace * C.trace + 2 * (B * C).trace) * A.det ^ (-(1 / 2 : ℝ)) := by
  rw [integral_normGaussianVol, smul_eq_mul, lemWick_part2_of_mul_isSymm_right hA B hAC]

/-- Lemma 3.2 (`lem:wick`), left-self-adjoint repair: the same formula holds when `(A * B).IsSymm`
(equivalently `Bᵀ * A = A * B`), with `C` arbitrary. -/
theorem lemWick_part2_of_mul_isSymm_left {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {B : Matrix (Fin n) (Fin n) ℝ} (hAB : (A * B).IsSymm) (C : Matrix (Fin n) (Fin n) ℝ) :
    (2 * Real.pi) ^ (-(n : ℝ) / 2) *
      ∫ u : EuclideanSpace ℝ (Fin n),
        ⟪B.toEuclideanLin u, A.toEuclideanLin u⟫_ℝ *
        ⟪C.toEuclideanLin u, A.toEuclideanLin u⟫_ℝ *
          Real.exp (-(1 / 2 : ℝ) * ⟪u, A.toEuclideanLin u⟫_ℝ) =
      (B.trace * C.trace + 2 * (B * C).trace) * A.det ^ (-(1 / 2 : ℝ)) := by
  have hcomm : (fun u : EuclideanSpace ℝ (Fin n) ↦
      ⟪B.toEuclideanLin u, A.toEuclideanLin u⟫_ℝ *
      ⟪C.toEuclideanLin u, A.toEuclideanLin u⟫_ℝ *
        Real.exp (-(1 / 2 : ℝ) * ⟪u, A.toEuclideanLin u⟫_ℝ)) =
      fun u ↦ ⟪C.toEuclideanLin u, A.toEuclideanLin u⟫_ℝ *
        ⟪B.toEuclideanLin u, A.toEuclideanLin u⟫_ℝ *
          Real.exp (-(1 / 2 : ℝ) * ⟪u, A.toEuclideanLin u⟫_ℝ) := by
    ext u; ring
  rw [hcomm, lemWick_part2_of_mul_isSymm_right hA C hAB, Matrix.trace_mul_comm C B]
  ring

/-- Lemma 3.2 (`lem:wick`), symmetric commuting specialization: if `B` is symmetric and commutes
with `A`, then `(A * B).IsSymm` holds and hence the second identity of Lemma 3.2 holds for any
`C`. -/
theorem lemWick_part2_of_isSymm_commute {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.IsSymm) (hAB : A * B = B * A)
    (C : Matrix (Fin n) (Fin n) ℝ) :
    (2 * Real.pi) ^ (-(n : ℝ) / 2) *
      ∫ u : EuclideanSpace ℝ (Fin n),
        ⟪B.toEuclideanLin u, A.toEuclideanLin u⟫_ℝ *
        ⟪C.toEuclideanLin u, A.toEuclideanLin u⟫_ℝ *
          Real.exp (-(1 / 2 : ℝ) * ⟪u, A.toEuclideanLin u⟫_ℝ) =
      (B.trace * C.trace + 2 * (B * C).trace) * A.det ^ (-(1 / 2 : ℝ)) := by
  have hA_symm : A.IsSymm := Matrix.isHermitian_iff_isSymm.mp hA.isHermitian
  have hAB_symm : (A * B).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, hA_symm.eq, hB.eq, hAB]
  exact lemWick_part2_of_mul_isSymm_left hA hAB_symm C

/-- Counterexample showing that the hypothesis `B.IsSymm ∧ C.IsSymm` stated in Lemma 3.2
(`lem:wick`) is insufficient for the second identity: for `A = diag(2, 1)` and
`B = C = !![0, 1; 1, 0]`, the true normalized integral is `(9 / 2) * (det A)^(-1/2)`, whereas
`(Tr(B) Tr(C) + 2 Tr(B C)) * (det A)^(-1/2) = 4 * (det A)^(-1/2)`. -/
theorem lemWick_symm_counterexample :
    ∃ (A B C : Matrix (Fin 2) (Fin 2) ℝ),
      A.PosDef ∧ B.IsSymm ∧ C.IsSymm ∧
        (2 * Real.pi) ^ (-(2 : ℝ) / 2) *
          ∫ u : EuclideanSpace ℝ (Fin 2),
            ⟪B.toEuclideanLin u, A.toEuclideanLin u⟫_ℝ *
            ⟪C.toEuclideanLin u, A.toEuclideanLin u⟫_ℝ *
            Real.exp (-(1 / 2 : ℝ) * ⟪u, A.toEuclideanLin u⟫_ℝ) ≠
          (B.trace * C.trace + 2 * (B * C).trace) * A.det ^ (-(1 / 2 : ℝ)) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![(2 : ℝ), 0; 0, 1]
  let B : Matrix (Fin 2) (Fin 2) ℝ := !![(0 : ℝ), 1; 1, 0]
  have hA_pos : A.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun v hv ↦ ?_
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [A]
    · have hdot : star v ⬝ᵥ A.mulVec v = 2 * v 0 ^ 2 + v 1 ^ 2 := by
        simp [A, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
        ring
      rw [hdot]
      by_cases h0 : v 0 = 0
      · have h1 : v 1 ≠ 0 := by
          intro h1
          apply hv
          ext i
          fin_cases i
          · exact h0
          · exact h1
        have hsq : 0 < v 1 ^ 2 := sq_pos_of_ne_zero h1
        nlinarith
      · have hsq : 0 < v 0 ^ 2 := sq_pos_of_ne_zero h0
        nlinarith [sq_nonneg (v 1)]
  have hB_symm : B.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [B]
  have hA_inv : A⁻¹ = !![(1 / 2 : ℝ), 0; 0, 1] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [A, Matrix.mul_apply, Fin.sum_univ_two]
  have htrB : B.trace = 0 := by
    norm_num [B, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  have htrBB : (B * B).trace = 2 := by
    norm_num [B, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
  have htr_cross : (A * B * A⁻¹ * Bᵀ).trace = 5 / 2 := by
    rw [hA_inv, hB_symm.eq]
    norm_num [A, B, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
  have hdet_pos : 0 < A.det ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hA_pos.det_pos _
  refine ⟨A, B, B, hA_pos, hB_symm, hB_symm, ?_⟩
  have hwick := lemWick_general_part2 hA_pos B B
  simp only [Nat.cast_ofNat] at hwick
  rw [hwick, htrB, htrBB, htr_cross]
  intro heq
  nlinarith

end

end Papers.arxiv_2212_06932
