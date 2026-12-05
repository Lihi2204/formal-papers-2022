module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meng Mei, Tao Yu, Yuan Jiang, "Asymptotic
   Uncertainty of False Discovery Proportion", arXiv:2207.00926,
   https://arxiv.org/abs/2207.00926. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2207_00926.Setup
public import Papers.arxiv_2207_00926.HermiteDerivatives
public import Papers.arxiv_2207_00926.Moments
public import Papers.arxiv_2207_00926.GaussianSpectral

import PaperLib.Probability.Concentration.GaussianHolder
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Analysis.SpecialFunctions.Hermite.Orthogonality
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.Pi

/-!
# Multivariate Gaussian Covariance-Perturbation Expansion (`d ≤ 4`)

This module establishes the fourth-order Taylor perturbation expansion of centered
rejection-indicator products under small covariance perturbations `perturbMat A 1 = 1 + A`
(`d ≤ 4`, symmetric `A` with `A a a = 0` and row sums `≤ 3 / 4`):

1. **Product density bridge (`stdFactor`, `gaussKern`)**: identifies the multivariate Gaussian
   expectation of `∏ a, centeredInd t (m a) (z a)` with the scaled Lebesgue integral of
   `gaussKern A z 1` and evaluates standard-normal polynomial moments via `Fin.prod` Fubini.
2. **Smoothness and iterated derivatives along `perturbMat A r = 1 + r • A`**: proves positivity and
   smoothness on `(-6 / 5, 6 / 5)`, the inverse-matrix derivative formula, logarithmic-derivative
   functions `psiLog A z k r`, and explicit formulas for `iteratedDeriv m (gaussKern A z)`
   (`m ≤ 4`).
3. **Uniform fourth-order remainder bound (`gaussian_centeredInd_prod_taylor_bound`)**: bounds the
   Lagrange remainder at `r ∈ (0, 1)` uniformly by `C * ∑ a, ∑ b, A a b ^ 4` for a universal
   constant `C` independent of `(d ≤ 4, t, m, A)`.

## Main declarations

- `Papers.arxiv_2207_00926.stdFactor`, `Papers.arxiv_2207_00926.gaussKern`.
- `Papers.arxiv_2207_00926.tracePow`, `Papers.arxiv_2207_00926.quadPow`,
  `Papers.arxiv_2207_00926.psiLog`, `Papers.arxiv_2207_00926.kernDerivPoly`.
- `Papers.arxiv_2207_00926.integral_prod_centeredInd_std_mul_monomial`.
- `Papers.arxiv_2207_00926.gaussian_centeredInd_prod_taylor_bound`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology Matrix

namespace Papers.arxiv_2207_00926

/-! ### Standard Gaussian Product Bridge and Lebesgue Majorant Integrability -/

section ProductGaussianBridge

variable {d : ℕ}

/-- Unnormalized standard normal Gaussian kernel `exp (- (z ⬝ᵥ z) / 2)` on `Fin d → ℝ`. -/
def stdFactor (d : ℕ) (z : Fin d → ℝ) : ℝ :=
  Real.exp (-(z ⬝ᵥ z) / 2)

/-- Definitional equality for `stdFactor`. -/
theorem stdFactor_def (d : ℕ) (z : Fin d → ℝ) :
    stdFactor d z = Real.exp (-(z ⬝ᵥ z) / 2) :=
  rfl

/-- Factorization of `stdFactor d z` as a product of 1D factors. -/
theorem stdFactor_eq_prod (d : ℕ) (z : Fin d → ℝ) :
    stdFactor d z = ∏ a : Fin d, Real.exp (-(z a ^ 2 / 2)) := by
  rw [stdFactor_def, ← Real.exp_sum]
  congr 1
  simp only [dotProduct, ← sq, ← Finset.sum_neg_distrib, Finset.sum_div]
  exact Finset.sum_congr rfl fun a _ => by ring

/-- Normalization of `(2 * π) ^ (-d / 2) * stdFactor d z` as a product of `phiPdf`. -/
theorem scaled_stdFactor_eq_prod_phiPdf (d : ℕ) (z : Fin d → ℝ) :
    (2 * Real.pi) ^ (-(d : ℝ) / 2) * stdFactor d z = ∏ a : Fin d, phiPdf (z a) := by
  have hπ : (0 : ℝ) < 2 * Real.pi := by positivity
  have hconst : (Real.sqrt (2 * Real.pi))⁻¹ ^ d = (2 * Real.pi) ^ (-(d : ℝ) / 2) := by
    rw [inv_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hπ.le,
      ← Real.rpow_neg hπ.le]
    congr 1; ring
  simp_rw [phiPdf_eq, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, hconst, ← stdFactor_eq_prod]

/-- Unnormalized perturbed kernel `((1 + r • A).det)^(-1/2) * exp(-zᵀ (1 + r • A)⁻¹ z / 2)`. -/
def gaussKern (A : Matrix (Fin d) (Fin d) ℝ) (z : Fin d → ℝ) (r : ℝ) : ℝ :=
  ((perturbMat A r).det) ^ (-(1 : ℝ) / 2) *
    Real.exp (-(z ⬝ᵥ ((perturbMat A r)⁻¹ *ᵥ z)) / 2)

/-- Definitional equality for `gaussKern`. -/
theorem gaussKern_def (A : Matrix (Fin d) (Fin d) ℝ) (z : Fin d → ℝ) (r : ℝ) :
    gaussKern A z r =
      ((perturbMat A r).det) ^ (-(1 : ℝ) / 2) *
        Real.exp (-(z ⬝ᵥ ((perturbMat A r)⁻¹ *ᵥ z)) / 2) :=
  rfl

/-- At `r = 0`, `gaussKern A z 0 = stdFactor d z`. -/
@[simp]
theorem gaussKern_zero (A : Matrix (Fin d) (Fin d) ℝ) (z : Fin d → ℝ) :
    gaussKern A z 0 = stdFactor d z := by
  simp [gaussKern_def, stdFactor_def]

/-- `gaussKern A z r` is always nonnegative when `0 ≤ (perturbMat A r).det`. -/
theorem gaussKern_nonneg {A : Matrix (Fin d) (Fin d) ℝ} {r : ℝ}
    (hdet : 0 ≤ (perturbMat A r).det) (z : Fin d → ℝ) :
    0 ≤ gaussKern A z r :=
  mul_nonneg (Real.rpow_nonneg hdet _) (Real.exp_pos _).le

/-- Bridge from `multivariateGaussian 0 (perturbMat A 1)` to Lebesgue integration of
`gaussKern A z 1` on `Fin d → ℝ`. -/
theorem integral_multivariateGaussian_zero_eq_pi {A : Matrix (Fin d) (Fin d) ℝ}
    (hS : (perturbMat A 1).PosDef) (g : (Fin d → ℝ) → ℝ) :
    ∫ z : EuclideanSpace ℝ (Fin d), g (z : Fin d → ℝ) ∂multivariateGaussian 0 (perturbMat A 1) =
      (2 * Real.pi) ^ (-(d : ℝ) / 2) * ∫ z : Fin d → ℝ, g z * gaussKern A z 1 := by
  let S := perturbMat A 1
  have hdens : multivariateGaussian 0 S =
      volume.withDensity (TauCeti.Probability.multivariateGaussianPDF 0 S) :=
    TauCeti.Probability.multivariateGaussian_eq_withDensity hS 0
  have he_mp : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin d → ℝ))
      (volume : Measure (Fin d → ℝ)) (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    PiLp.volume_preserving_toLp (Fin d)
  have hpdf_eq : ∀ z : Fin d → ℝ,
      TauCeti.Probability.multivariateGaussianPDFReal (0 : EuclideanSpace ℝ (Fin d)) S
          (WithLp.toLp 2 z) =
        (2 * Real.pi) ^ (-(d : ℝ) / 2) * gaussKern A z 1 := fun z => by
    rw [TauCeti.Probability.multivariateGaussianPDFReal_def, Fintype.card_fin, gaussKern_def]
    dsimp only
    rw [sub_zero]
    have hquad : inner ℝ (WithLp.toLp 2 z) (S⁻¹.toEuclideanLin (WithLp.toLp 2 z)) =
        z ⬝ᵥ (S⁻¹ *ᵥ z) := by
      rw [PiLp.inner_apply]
      simp only [RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
        dotProduct]
      exact Finset.sum_congr rfl fun a _ => mul_comm _ _
    rw [hquad, mul_assoc]
  calc ∫ w : EuclideanSpace ℝ (Fin d), g (w : Fin d → ℝ) ∂multivariateGaussian 0 S
      = ∫ w : EuclideanSpace ℝ (Fin d), g (w : Fin d → ℝ)
          ∂(volume.withDensity (TauCeti.Probability.multivariateGaussianPDF 0 S)) := by
          rw [hdens]
    _ = ∫ w : EuclideanSpace ℝ (Fin d),
          TauCeti.Probability.multivariateGaussianPDFReal 0 S w * g (w : Fin d → ℝ) ∂volume := by
          simp only [TauCeti.Probability.multivariateGaussianPDF_def]
          rw [TauCeti.Probability.integral_withDensity_ofReal
            (TauCeti.Probability.measurable_multivariateGaussianPDFReal 0 S).aemeasurable
            (ae_of_all _ fun w =>
              TauCeti.Probability.multivariateGaussianPDFReal_nonneg 0 S w)
            (fun w => g (w : Fin d → ℝ))]
          simp [smul_eq_mul]
    _ = ∫ z : Fin d → ℝ,
          TauCeti.Probability.multivariateGaussianPDFReal 0 S (WithLp.toLp 2 z) * g z ∂volume := by
          rw [← he_mp.integral_comp' (g := fun w : EuclideanSpace ℝ (Fin d) =>
            TauCeti.Probability.multivariateGaussianPDFReal 0 S w * g (w : Fin d → ℝ))]
          rfl
    _ = ∫ z : Fin d → ℝ, (2 * Real.pi) ^ (-(d : ℝ) / 2) * (g z * gaussKern A z 1) := by
          refine integral_congr_ae (ae_of_all _ fun z => ?_)
          dsimp only
          rw [hpdf_eq z]
          ring
    _ = (2 * Real.pi) ^ (-(d : ℝ) / 2) * ∫ z : Fin d → ℝ, g z * gaussKern A z 1 :=
          integral_const_mul _ _

/-- Product monomial evaluation against `(∏ a, centeredInd t (m a) (z a)) * stdFactor d z`. -/
theorem integral_prod_centeredInd_std_mul_monomial (d : ℕ) (t : ℝ) (m : Fin d → ℝ)
    (e : Fin d → ℕ) :
    (2 * Real.pi) ^ (-(d : ℝ) / 2) *
        ∫ z : Fin d → ℝ,
          (∏ a : Fin d, centeredInd t (m a) (z a)) * (∏ a : Fin d, z a ^ e a) *
            stdFactor d z =
      ∏ a : Fin d, ∫ x : ℝ, centeredInd t (m a) x * x ^ e a ∂gaussianReal 0 1 := by
  have hintegrand : (fun z : Fin d → ℝ =>
      (2 * Real.pi) ^ (-(d : ℝ) / 2) *
        ((∏ a : Fin d, centeredInd t (m a) (z a)) * (∏ a : Fin d, z a ^ e a) *
          stdFactor d z)) =
      fun z : Fin d → ℝ => ∏ a : Fin d, (centeredInd t (m a) (z a) * z a ^ e a) *
        phiPdf (z a) := by
    ext z
    calc (2 * Real.pi) ^ (-(d : ℝ) / 2) *
          ((∏ a : Fin d, centeredInd t (m a) (z a)) * (∏ a : Fin d, z a ^ e a) *
            stdFactor d z)
        = (∏ a : Fin d, centeredInd t (m a) (z a) * z a ^ e a) *
            ((2 * Real.pi) ^ (-(d : ℝ) / 2) * stdFactor d z) := by
          rw [Finset.prod_mul_distrib]; ring
      _ = (∏ a : Fin d, centeredInd t (m a) (z a) * z a ^ e a) *
            ∏ a : Fin d, phiPdf (z a) := by
          rw [scaled_stdFactor_eq_prod_phiPdf]
      _ = ∏ a : Fin d, (centeredInd t (m a) (z a) * z a ^ e a) * phiPdf (z a) := by
          rw [← Finset.prod_mul_distrib]
  have h1d : ∀ a : Fin d,
      ∫ x : ℝ, (centeredInd t (m a) x * x ^ e a) * phiPdf x =
        ∫ x : ℝ, centeredInd t (m a) x * x ^ e a ∂gaussianReal 0 1 := fun a => by
    rw [ProbabilityTheory.integral_gaussianReal_eq_integral_smul one_ne_zero]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    rw [smul_eq_mul, ← phiPdf_def, mul_comm]
  rw [← integral_const_mul, hintegrand, volume_pi,
    MeasureTheory.integral_fin_nat_prod_eq_prod
      (fun a x => (centeredInd t (m a) x * x ^ e a) * phiPdf x)]
  exact Finset.prod_congr rfl fun a _ => h1d a

/-- Integrability of `z ↦ (∏ a, centeredInd t (m a) (z a)) * (∏ a, z a ^ e a) * stdFactor d z`.
-/
theorem integrable_prod_centeredInd_std_mul_monomial (d : ℕ) (t : ℝ) (m : Fin d → ℝ)
    (e : Fin d → ℕ) :
    Integrable (fun z : Fin d → ℝ =>
      (∏ a : Fin d, centeredInd t (m a) (z a)) * (∏ a : Fin d, z a ^ e a) * stdFactor d z) := by
  have heq : (fun z : Fin d → ℝ =>
      (∏ a : Fin d, centeredInd t (m a) (z a)) * (∏ a : Fin d, z a ^ e a) * stdFactor d z) =
      fun z : Fin d → ℝ =>
        ∏ a : Fin d, (centeredInd t (m a) (z a) * z a ^ e a) * Real.exp (-(z a ^ 2 / 2)) := by
    ext z
    rw [stdFactor_eq_prod, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  have h1d : ∀ a : Fin d,
      Integrable (fun x : ℝ => (centeredInd t (m a) x * x ^ e a) * Real.exp (-(x ^ 2 / 2))) :=
    fun a => by
      have hint_exp : Integrable (fun x : ℝ => x ^ e a * Real.exp (-(x ^ 2 / 2))) := by
        simpa [Polynomial.aeval_X_pow] using
          TauCeti.integrable_aeval_mul_gaussian (Polynomial.X ^ e a)
      have hmeas : Measurable (fun x : ℝ =>
          (centeredInd t (m a) x * x ^ e a) * Real.exp (-(x ^ 2 / 2))) :=
        ((measurable_centeredInd t (m a)).mul (by fun_prop)).mul (by fun_prop)
      refine (hint_exp.abs.const_mul 3).mono' hmeas.aestronglyMeasurable
        (ae_of_all _ fun x => ?_)
      have hb : |centeredInd t (m a) x| ≤ 3 := by
        have h1 : |if |zQuantile t| < |x + m a| then (1 : ℝ) else 0| ≤ 1 := by
          split_ifs <;> norm_num
        have h2 : |xiFun t (m a)| ≤ 2 := by
          rw [xiFun_def]
          have c1 := cdf_nonneg (gaussianReal 0 1) (zQuantile t + m a)
          have c2 := cdf_le_one (gaussianReal 0 1) (zQuantile t + m a)
          have c3 := cdf_nonneg (gaussianReal 0 1) (zQuantile t - m a)
          have c4 := cdf_le_one (gaussianReal 0 1) (zQuantile t - m a)
          rw [abs_le]
          constructor <;> linarith [phiCdf_def (zQuantile t + m a), phiCdf_def (zQuantile t - m a)]
        rw [centeredInd_def]
        exact (abs_sub _ _).trans (by linarith)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      calc |centeredInd t (m a) x| * |x ^ e a| * Real.exp (-(x ^ 2 / 2))
          ≤ 3 * |x ^ e a| * Real.exp (-(x ^ 2 / 2)) := by gcongr
        _ = 3 * |x ^ e a * Real.exp (-(x ^ 2 / 2))| := by
            rw [abs_mul, abs_of_pos (Real.exp_pos _), mul_assoc]
  rw [heq, volume_pi]
  exact MeasureTheory.Integrable.fin_nat_prod h1d

/-- One-dimensional Lebesgue integrability of `(1 + x ^ 2) ^ 4 * exp (-(2 / 7) * x ^ 2)`. -/
private lemma integrable_majorant_1d :
    Integrable (fun x : ℝ => (1 + x ^ 2) ^ 4 * Real.exp (-(2 / 7 : ℝ) * x ^ 2)) := by
  have hexp : Integrable (fun x : ℝ => Real.exp (-(1 / 7 : ℝ) * x ^ 2)) := by
    simpa [neg_mul] using integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 7)
  have hpoly : ∀ x : ℝ, (1 + x ^ 2) ^ 4 * Real.exp (-(1 / 7 : ℝ) * x ^ 2) ≤ 2500000 := fun x => by
    have h4 := Real.pow_div_factorial_le_exp (x := (1 / 7 : ℝ) * x ^ 2) (by positivity) 4
    have hm : ((1 / 7 : ℝ) * x ^ 2) ^ 4 * Real.exp (-(1 / 7 : ℝ) * x ^ 2) ≤ 24 := by
      rw [show -(1 / 7 : ℝ) * x ^ 2 = -((1 / 7 : ℝ) * x ^ 2) by ring, Real.exp_neg,
        ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      have h24 : ((4 : ℕ).factorial : ℝ) = 24 := by norm_num [Nat.factorial]
      rw [h24] at h4
      have := mul_le_mul_of_nonneg_right h4 (by norm_num : (0 : ℝ) ≤ 24)
      linarith
    have hx8 : x ^ 8 * Real.exp (-(1 / 7 : ℝ) * x ^ 2) ≤ 24 * 7 ^ 4 := by
      calc x ^ 8 * Real.exp (-(1 / 7 : ℝ) * x ^ 2)
          = 7 ^ 4 * (((1 / 7 : ℝ) * x ^ 2) ^ 4 * Real.exp (-(1 / 7 : ℝ) * x ^ 2)) := by ring
        _ ≤ 7 ^ 4 * 24 := by gcongr
        _ = 24 * 7 ^ 4 := by ring
    have hpow : (1 + x ^ 2) ^ 4 ≤ 16 * (1 + x ^ 8) := by
      have hx2 : (1 + x ^ 2) ^ 2 ≤ 2 * (1 + x ^ 4) := by nlinarith [sq_nonneg (x ^ 2 - 1)]
      have hx4 : (1 + x ^ 4) ^ 2 ≤ 2 * (1 + x ^ 8) := by nlinarith [sq_nonneg (x ^ 4 - 1)]
      have h8_nn : 0 ≤ 1 + x ^ 8 := by positivity
      calc (1 + x ^ 2) ^ 4 = ((1 + x ^ 2) ^ 2) ^ 2 := by ring
        _ ≤ (2 * (1 + x ^ 4)) ^ 2 := by gcongr
        _ = 4 * (1 + x ^ 4) ^ 2 := by ring
        _ ≤ 4 * (2 * (1 + x ^ 8)) := by gcongr
        _ = 8 * (1 + x ^ 8) := by ring
        _ ≤ 16 * (1 + x ^ 8) := by linarith
    have he1 : Real.exp (-(1 / 7 : ℝ) * x ^ 2) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      nlinarith [sq_nonneg x]
    calc (1 + x ^ 2) ^ 4 * Real.exp (-(1 / 7 : ℝ) * x ^ 2)
        ≤ 16 * (1 + x ^ 8) * Real.exp (-(1 / 7 : ℝ) * x ^ 2) := by gcongr
      _ = 16 * Real.exp (-(1 / 7 : ℝ) * x ^ 2) +
            16 * (x ^ 8 * Real.exp (-(1 / 7 : ℝ) * x ^ 2)) := by ring
      _ ≤ 16 * 1 + 16 * (24 * 7 ^ 4) := by gcongr
      _ ≤ 2500000 := by norm_num
  refine (hexp.const_mul 2500000).mono' (by fun_prop) (ae_of_all _ fun x => ?_)
  have hnn : 0 ≤ (1 + x ^ 2) ^ 4 * Real.exp (-(2 / 7 : ℝ) * x ^ 2) := by positivity
  rw [Real.norm_of_nonneg hnn,
    show -(2 / 7 : ℝ) * x ^ 2 = -(1 / 7 : ℝ) * x ^ 2 + -(1 / 7 : ℝ) * x ^ 2 by ring,
    Real.exp_add, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hpoly x) (Real.exp_pos _).le

/-- Universal 1D majorant integral constant
`max 1 (∫ x, (1 + x ^ 2) ^ 4 * exp (-(2 / 7) * x ^ 2))`. -/
def majConst1d : ℝ :=
  max 1 (∫ x : ℝ, (1 + x ^ 2) ^ 4 * Real.exp (-(2 / 7 : ℝ) * x ^ 2))

/-- Definitional equality for `majConst1d`. -/
theorem majConst1d_def :
    majConst1d = max 1 (∫ x : ℝ, (1 + x ^ 2) ^ 4 * Real.exp (-(2 / 7 : ℝ) * x ^ 2)) :=
  rfl

/-- `1 ≤ majConst1d`. -/
theorem majConst1d_ge_one : 1 ≤ majConst1d :=
  le_max_left _ _

/-- Pointwise polynomial product inequality `1 + ∑ i, u i ≤ ∏ i, (1 + u i)` for `u ≥ 0`. -/
private lemma one_add_sum_le_prod_one_add {ι : Type*} (s : Finset ι) {u : ι → ℝ}
    (hu : ∀ i ∈ s, 0 ≤ u i) :
    1 + ∑ i ∈ s, u i ≤ ∏ i ∈ s, (1 + u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    have hus : ∀ i ∈ s, 0 ≤ u i := fun i hi => hu i (Finset.mem_insert_of_mem hi)
    have hua : 0 ≤ u a := hu a (Finset.mem_insert_self a s)
    have hs_nn : 0 ≤ ∑ i ∈ s, u i := Finset.sum_nonneg hus
    rw [Finset.sum_insert has, Finset.prod_insert has]
    calc 1 + (u a + ∑ i ∈ s, u i)
        ≤ (1 + u a) * (1 + ∑ i ∈ s, u i) := by nlinarith [mul_nonneg hua hs_nn]
      _ ≤ (1 + u a) * ∏ i ∈ s, (1 + u i) :=
          mul_le_mul_of_nonneg_left (ih hus) (by linarith)

/-- `d`-dimensional majorant integrability and bound `majConst1d ^ 4` for `d ≤ 4`. -/
private lemma integrable_majorant_nd (hd : d ≤ 4) :
    Integrable (fun z : Fin d → ℝ => (1 + z ⬝ᵥ z) ^ 4 * Real.exp (-(2 / 7 : ℝ) * (z ⬝ᵥ z))) ∧
      ∫ z : Fin d → ℝ, (1 + z ⬝ᵥ z) ^ 4 * Real.exp (-(2 / 7 : ℝ) * (z ⬝ᵥ z)) ≤ majConst1d ^ 4 := by
  let B : (Fin d → ℝ) → ℝ := fun z =>
    ∏ a : Fin d, ((1 + z a ^ 2) ^ 4 * Real.exp (-(2 / 7 : ℝ) * z a ^ 2))
  have hB_int : Integrable B := by
    rw [volume_pi]
    exact MeasureTheory.Integrable.fin_nat_prod fun _ => integrable_majorant_1d
  have hle : ∀ z : Fin d → ℝ,
      (1 + z ⬝ᵥ z) ^ 4 * Real.exp (-(2 / 7 : ℝ) * (z ⬝ᵥ z)) ≤ B z := fun z => by
    have hzz : z ⬝ᵥ z = ∑ a : Fin d, z a ^ 2 := by
      simp only [dotProduct]; exact Finset.sum_congr rfl fun a _ => (sq (z a)).symm
    have h1p : 1 + z ⬝ᵥ z ≤ ∏ a : Fin d, (1 + z a ^ 2) := by
      rw [hzz]
      exact one_add_sum_le_prod_one_add Finset.univ fun _ _ => sq_nonneg _
    have hexp : Real.exp (-(2 / 7 : ℝ) * (z ⬝ᵥ z)) =
        ∏ a : Fin d, Real.exp (-(2 / 7 : ℝ) * z a ^ 2) := by
      rw [hzz, Finset.mul_sum, Real.exp_sum]
    have hBz : B z = (∏ a : Fin d, (1 + z a ^ 2)) ^ 4 *
        Real.exp (-(2 / 7 : ℝ) * (z ⬝ᵥ z)) := by
      dsimp only [B]
      rw [Finset.prod_mul_distrib, ← hexp, Finset.prod_pow]
    rw [hBz]
    have hpow4 : (1 + z ⬝ᵥ z) ^ 4 ≤ (∏ a : Fin d, (1 + z a ^ 2)) ^ 4 :=
      pow_le_pow_left₀ (by
        rw [hzz]; exact add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => sq_nonneg _)) h1p 4
    exact mul_le_mul_of_nonneg_right hpow4 (Real.exp_pos _).le
  have hmain_int : Integrable (fun z : Fin d → ℝ =>
      (1 + z ⬝ᵥ z) ^ 4 * Real.exp (-(2 / 7 : ℝ) * (z ⬝ᵥ z))) := by
    refine hB_int.mono' (by fun_prop) (ae_of_all _ fun z => ?_)
    have hnn : 0 ≤ (1 + z ⬝ᵥ z) ^ 4 * Real.exp (-(2 / 7 : ℝ) * (z ⬝ᵥ z)) := by
      have hzz : 0 ≤ z ⬝ᵥ z := by
        simp only [dotProduct]; exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
      positivity
    rw [Real.norm_of_nonneg hnn]
    exact hle z
  have hB_eval : ∫ z : Fin d → ℝ, B z ≤ majConst1d ^ 4 := by
    have hprod : ∫ z : Fin d → ℝ, B z =
        (∫ x : ℝ, (1 + x ^ 2) ^ 4 * Real.exp (-(2 / 7 : ℝ) * x ^ 2)) ^ d := by
      have hvol : (volume : Measure (Fin d → ℝ)) = Measure.pi (fun _ => volume) := volume_pi
      change ∫ z : Fin d → ℝ,
          ∏ a : Fin d, ((fun (_ : Fin d) (x : ℝ) =>
            (1 + x ^ 2) ^ 4 * Real.exp (-(2 / 7 : ℝ) * x ^ 2)) a (z a)) =
        _
      rw [hvol, MeasureTheory.integral_fin_nat_prod_eq_prod
        (fun (_ : Fin d) (x : ℝ) => (1 + x ^ 2) ^ 4 * Real.exp (-(2 / 7 : ℝ) * x ^ 2)),
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hprod]
    have hnn_int : 0 ≤ ∫ x : ℝ, (1 + x ^ 2) ^ 4 * Real.exp (-(2 / 7 : ℝ) * x ^ 2) :=
      integral_nonneg fun _ => by positivity
    calc (∫ x : ℝ, (1 + x ^ 2) ^ 4 * Real.exp (-(2 / 7 : ℝ) * x ^ 2)) ^ d
        ≤ majConst1d ^ d := pow_le_pow_left₀ hnn_int (majConst1d_def ▸ le_max_right _ _) d
      _ ≤ majConst1d ^ 4 := pow_le_pow_right₀ majConst1d_ge_one hd
  exact ⟨hmain_int, (integral_mono hmain_int hB_int hle).trans hB_eval⟩

end ProductGaussianBridge

/-! ### Smoothness and Derivatives along `perturbMat A r` -/

section PerturbMatCalculus

variable {d : ℕ}

/-- `perturbMat A r` remains positive definite on the open interval `Ioo (-6 / 5) (6 / 5)`
when `A.IsHermitian` and `∀ a, ∑ b, |A a b| ≤ 3 / 4`. -/
theorem perturbMat_posDef_open {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian)
    (hrow : ∀ a, ∑ b, |A a b| ≤ 3 / 4) {r : ℝ} (hr : r ∈ Set.Ioo (-6 / 5 : ℝ) (6 / 5)) :
    (perturbMat A r).PosDef := by
  have hr_abs : |r| < 6 / 5 := abs_lt.mpr ⟨by linarith [hr.1], hr.2⟩
  have hrow_r : ∀ a, ∑ b, |(r • A) a b| ≤ 9 / 10 := fun a => by
    calc ∑ b, |(r • A) a b| = |r| * ∑ b, |A a b| := by
          simp_rw [Matrix.smul_apply, smul_eq_mul, abs_mul, ← Finset.mul_sum]
      _ ≤ (6 / 5 : ℝ) * (3 / 4 : ℝ) :=
          mul_le_mul hr_abs.le (hrow a) (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)
      _ = 9 / 10 := by norm_num
  have hrow_nr : ∀ a, ∑ b, |((-r) • A) a b| ≤ 9 / 10 := fun a => by
    simpa [neg_smul, abs_neg] using hrow_r a
  have hpos := Matrix.posSemidef_smul_one_sub_of_rowSum_le
    (Matrix.IsHermitian.smul hA (isSelfAdjoint_iff.mpr (star_trivial (-r)))) hrow_nr
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (perturbMat_isHermitian hA r) fun v hv => ?_
  have hv_ne : ∃ a, v a ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hv (funext hall)
  obtain ⟨a₀, ha₀⟩ := hv_ne
  have hvv : 0 < v ⬝ᵥ v := by
    rw [dotProduct]
    exact Finset.sum_pos' (fun a _ => mul_self_nonneg (v a))
      ⟨a₀, Finset.mem_univ a₀, mul_self_pos.mpr ha₀⟩
  have hstar : star v = v := funext fun _ => star_trivial _
  have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpos).2 v
  rw [hstar] at hq
  simp only [neg_smul] at hq
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
    Matrix.neg_mulVec, dotProduct_neg, smul_eq_mul, sub_nonneg] at hq
  rw [hstar, perturbMat_def, Matrix.add_mulVec, dotProduct_add, Matrix.one_mulVec]
  linarith

private lemma det_perturbMat_pos {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian)
    (hrow : ∀ a, ∑ b, |A a b| ≤ 3 / 4) {r : ℝ} (hr : r ∈ Set.Ioo (-6 / 5 : ℝ) (6 / 5)) :
    (0 : ℝ) < (perturbMat A r).det :=
  Matrix.PosDef.det_pos (perturbMat_posDef_open hA hrow hr)

/-- Smoothness (`ContDiff ℝ ⊤`) of `r ↦ (M r).det` whenever every entry `r ↦ M r a b` is smooth.
-/
private lemma contDiff_matrix_det {M : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hM : ∀ a b : Fin d, ContDiff ℝ ⊤ (fun r => M r a b)) :
    ContDiff ℝ ⊤ (fun r => (M r).det) := by
  have heq : (fun r => (M r).det) =
      fun r => ∑ σ : Equiv.Perm (Fin d), (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin d, M r (σ i) i := by
    ext r
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp [Units.smul_def, zsmul_eq_mul]
  rw [heq]
  refine ContDiff.sum fun σ _ => contDiff_const.mul ?_
  have hprod : ∀ s : Finset (Fin d),
      ContDiff ℝ ⊤ (fun r => ∏ i ∈ s, M r (σ i) i) := fun s => by
    classical
    induction s using Finset.induction_on with
    | empty => simpa using contDiff_const
    | insert a s has ih =>
      simp_rw [Finset.prod_insert has]
      exact (hM (σ a) a).mul ih
  exact hprod Finset.univ

/-- Smoothness (`ContDiff ℝ ⊤`) of `r ↦ (perturbMat A r).det`. -/
private lemma contDiff_det_perturbMat (A : Matrix (Fin d) (Fin d) ℝ) :
    ContDiff ℝ ⊤ (fun r => (perturbMat A r).det) := by
  refine contDiff_matrix_det fun u v => ?_
  simp_rw [perturbMat_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  exact contDiff_const.add (contDiff_id.mul contDiff_const)

/-- Smoothness (`ContDiff ℝ ⊤`) of `r ↦ (perturbMat A r).adjugate a b`. -/
private lemma contDiff_adjugate_perturbMat (A : Matrix (Fin d) (Fin d) ℝ) (a b : Fin d) :
    ContDiff ℝ ⊤ (fun r => (perturbMat A r).adjugate a b) := by
  have hS : ∀ u v : Fin d, ContDiff ℝ ⊤ (fun r => perturbMat A r u v) := fun u v => by
    simp_rw [perturbMat_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact contDiff_const.add (contDiff_id.mul contDiff_const)
  have hadj : (fun r => (perturbMat A r).adjugate a b) =
      fun r => ((perturbMat A r).updateRow b (Pi.single a 1)).det := by
    ext r; exact Matrix.adjugate_apply _ a b
  rw [hadj]
  refine contDiff_matrix_det fun u v => ?_
  by_cases hu : u = b
  · subst hu; simp only [Matrix.updateRow_self]; exact contDiff_const
  · simp_rw [Matrix.updateRow_apply, ite_eq_right (fun h => absurd h hu)]; exact hS u v

/-- Smoothness (`ContDiffAt ℝ ⊤`) of every entry `r ↦ (perturbMat A r)⁻¹ a b` on
`Ioo (-6 / 5) (6 / 5)`. -/
private lemma contDiffAt_perturbMat_inv {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian)
    (hrow : ∀ a, ∑ b, |A a b| ≤ 3 / 4) {r : ℝ} (hr : r ∈ Set.Ioo (-6 / 5 : ℝ) (6 / 5))
    (a b : Fin d) :
    ContDiffAt ℝ ⊤ (fun x => (perturbMat A x)⁻¹ a b) r := by
  have heq : (fun x => (perturbMat A x)⁻¹ a b) =
      fun x => ((perturbMat A x).det)⁻¹ * (perturbMat A x).adjugate a b := by
    ext x
    rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv, smul_eq_mul]
  rw [heq]
  have hdet_ne : (perturbMat A r).det ≠ 0 := ne_of_gt (det_perturbMat_pos hA hrow hr)
  exact ((contDiff_det_perturbMat A).contDiffAt.inv hdet_ne).mul
    (contDiff_adjugate_perturbMat A a b).contDiffAt

section MatrixDetDeriv
open scoped Matrix.Norms.Operator

/-- Scalar derivative of `r ↦ (perturbMat A r).det` on `Ioo (-6 / 5) (6 / 5)`. -/
private lemma hasDerivAt_det_perturbMat {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian)
    (hrow : ∀ a, ∑ b, |A a b| ≤ 3 / 4) {r : ℝ} (hr : r ∈ Set.Ioo (-6 / 5 : ℝ) (6 / 5)) :
    HasDerivAt (fun x => (perturbMat A x).det)
      ((perturbMat A r).det * ((perturbMat A r)⁻¹ * A).trace) r := by
  have hdet_pos := det_perturbMat_pos hA hrow hr
  have hunit : IsUnit (perturbMat A r).det := IsUnit.mk0 _ (ne_of_gt hdet_pos)
  have hline := ((hasDerivAt_id r).smul_const A).const_add (1 : Matrix (Fin d) (Fin d) ℝ)
  have hdet := (Matrix.differentiable_det (1 + r • A)).hasFDerivAt.comp_hasDerivAt r hline
  have heq : Matrix.det ∘ (fun x : ℝ => (1 : Matrix (Fin d) (Fin d) ℝ) + id x • A) =
      fun x => (perturbMat A x).det := by
    ext x; simp [perturbMat_def]
  rw [heq] at hdet
  refine hdet.congr_deriv ?_
  rw [one_smul, ← perturbMat_def A r]
  exact Matrix.fderiv_det_apply hunit A

end MatrixDetDeriv

/-- Entrywise derivative of `r ↦ (perturbMat A r)⁻¹`:
`d/dr (K(r)) = - (K(r) * A * K(r))`. -/
private lemma hasDerivAt_perturbMat_inv {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian)
    (hrow : ∀ a, ∑ b, |A a b| ≤ 3 / 4) {r : ℝ} (hr : r ∈ Set.Ioo (-6 / 5 : ℝ) (6 / 5))
    (a b : Fin d) :
    HasDerivAt (fun x => (perturbMat A x)⁻¹ a b)
      (-(((perturbMat A r)⁻¹ * A * (perturbMat A r)⁻¹) a b)) r := by
  have hdiff : ∀ u v : Fin d, DifferentiableAt ℝ (fun x => (perturbMat A x)⁻¹ u v) r := fun u v =>
    (contDiffAt_perturbMat_inv hA hrow hr u v).differentiableAt (by simp)
  let D : Matrix (Fin d) (Fin d) ℝ :=
    Matrix.of fun u v => deriv (fun x => (perturbMat A x)⁻¹ u v) r
  have hS_deriv : ∀ u v : Fin d, HasDerivAt (fun x => perturbMat A x u v) (A u v) r := fun u v => by
    simp_rw [perturbMat_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    simpa using ((hasDerivAt_id r).mul_const (A u v)).const_add
      ((1 : Matrix (Fin d) (Fin d) ℝ) u v)
  have hprod_deriv : ∀ u v : Fin d,
      HasDerivAt (fun x => ((perturbMat A x)⁻¹ * perturbMat A x) u v)
        ((D * perturbMat A r + (perturbMat A r)⁻¹ * A) u v) r := fun u v => by
    have hsum : HasDerivAt (fun x => ∑ c : Fin d, (perturbMat A x)⁻¹ u c * perturbMat A x c v)
        (∑ c : Fin d, (D u c * perturbMat A r c v + (perturbMat A r)⁻¹ u c * A c v)) r :=
      HasDerivAt.fun_sum fun c _ => (hdiff u c).hasDerivAt.mul (hS_deriv c v)
    refine hsum.congr_deriv ?_
    simp only [Matrix.add_apply, Matrix.mul_apply, Finset.sum_add_distrib, D, Matrix.of_apply]
  have hzero : ∀ u v : Fin d, (D * perturbMat A r + (perturbMat A r)⁻¹ * A) u v = 0 := fun u v => by
    have hev : (fun x => ((perturbMat A x)⁻¹ * perturbMat A x) u v) =ᶠ[𝓝 r]
        fun _ => (1 : Matrix (Fin d) (Fin d) ℝ) u v := by
      filter_upwards [isOpen_Ioo.mem_nhds hr] with x hx
      have hunit : IsUnit (perturbMat A x).det :=
        IsUnit.mk0 _ (ne_of_gt (det_perturbMat_pos hA hrow hx))
      rw [Matrix.nonsing_inv_mul _ hunit]
    have hd0 := (hasDerivAt_const r ((1 : Matrix (Fin d) (Fin d) ℝ) u v)).congr_of_eventuallyEq hev
    exact (hprod_deriv u v).unique hd0
  have hmat : D * perturbMat A r = -((perturbMat A r)⁻¹ * A) := by
    ext u v
    exact eq_neg_of_add_eq_zero_left (hzero u v)
  have hunit_r : IsUnit (perturbMat A r).det :=
    IsUnit.mk0 _ (ne_of_gt (det_perturbMat_pos hA hrow hr))
  have hD_eq : D = -((perturbMat A r)⁻¹ * A * (perturbMat A r)⁻¹) := by
    calc D = D * 1 := (Matrix.mul_one D).symm
      _ = D * (perturbMat A r * (perturbMat A r)⁻¹) := by
          rw [Matrix.mul_nonsing_inv _ hunit_r]
      _ = (D * perturbMat A r) * (perturbMat A r)⁻¹ := (Matrix.mul_assoc _ _ _).symm
      _ = (-((perturbMat A r)⁻¹ * A)) * (perturbMat A r)⁻¹ := by rw [hmat]
      _ = -((perturbMat A r)⁻¹ * A * (perturbMat A r)⁻¹) := Matrix.neg_mul _ _
  have hab := (hdiff a b).hasDerivAt
  have hDe : D a b = -(((perturbMat A r)⁻¹ * A * (perturbMat A r)⁻¹) a b) := by
    simpa [D] using congrFun (congrFun hD_eq a) b
  rwa [show deriv (fun x => (perturbMat A x)⁻¹ a b) r = D a b from rfl, hDe] at hab

/-- Trace of the `k`-th power `((perturbMat A r)⁻¹ * A) ^ k`. -/
def tracePow (A : Matrix (Fin d) (Fin d) ℝ) (k : ℕ) (r : ℝ) : ℝ :=
  (((perturbMat A r)⁻¹ * A) ^ k).trace

/-- Quadratic form `z ⬝ᵥ ((((perturbMat A r)⁻¹ * A) ^ k * (perturbMat A r)⁻¹) *ᵥ z)`. -/
def quadPow (A : Matrix (Fin d) (Fin d) ℝ) (z : Fin d → ℝ) (k : ℕ) (r : ℝ) : ℝ :=
  z ⬝ᵥ ((((perturbMat A r)⁻¹ * A) ^ k * (perturbMat A r)⁻¹) *ᵥ z)

/-- `k`-th logarithmic derivative coefficient of `gaussKern A z r`:
`ψ_k(r) = (1 / 2) * ((-1)^(k-1) k! quadPow k r + (-1)^k (k-1)! tracePow k r)`. -/
def psiLog (A : Matrix (Fin d) (Fin d) ℝ) (z : Fin d → ℝ) (k : ℕ) (r : ℝ) : ℝ :=
  (1 / 2 : ℝ) *
    ((-1 : ℝ) ^ (k - 1) * (k.factorial : ℝ) * quadPow A z k r +
      (-1 : ℝ) ^ k * ((k - 1).factorial : ℝ) * tracePow A k r)

/-- Unfolding lemma for `tracePow`. -/
theorem tracePow_def (A : Matrix (Fin d) (Fin d) ℝ) (k : ℕ) (r : ℝ) :
    tracePow A k r = (((perturbMat A r)⁻¹ * A) ^ k).trace :=
  rfl

/-- Unfolding lemma for `quadPow`. -/
theorem quadPow_def (A : Matrix (Fin d) (Fin d) ℝ) (z : Fin d → ℝ) (k : ℕ) (r : ℝ) :
    quadPow A z k r = z ⬝ᵥ ((((perturbMat A r)⁻¹ * A) ^ k * (perturbMat A r)⁻¹) *ᵥ z) :=
  rfl

/-- Unfolding lemma for `psiLog`. -/
theorem psiLog_def (A : Matrix (Fin d) (Fin d) ℝ) (z : Fin d → ℝ) (k : ℕ) (r : ℝ) :
    psiLog A z k r =
      (1 / 2 : ℝ) *
        ((-1 : ℝ) ^ (k - 1) * (k.factorial : ℝ) * quadPow A z k r +
          (-1 : ℝ) ^ k * ((k - 1).factorial : ℝ) * tracePow A k r) :=
  rfl

/-- Evaluation of `psiLog A z 1 0` when `∀ a, A a a = 0`. -/
theorem psiLog_one_zero {A : Matrix (Fin d) (Fin d) ℝ} (hdiag : ∀ a, A a a = 0)
    (z : Fin d → ℝ) :
    psiLog A z 1 0 = (1 / 2 : ℝ) * (z ⬝ᵥ (A *ᵥ z)) := by
  have htr : A.trace = 0 := by simp [Matrix.trace, hdiag]
  simp [psiLog_def, quadPow_def, tracePow_def, htr]

/-- Evaluation of `psiLog A z 2 0`. -/
theorem psiLog_two_zero (A : Matrix (Fin d) (Fin d) ℝ) (z : Fin d → ℝ) :
    psiLog A z 2 0 = (1 / 2 : ℝ) * (A ^ 2).trace - z ⬝ᵥ (A ^ 2 *ᵥ z) := by
  simp [psiLog_def, quadPow_def, tracePow_def, Nat.factorial]
  ring

/-- Evaluation of `psiLog A z 3 0`. -/
theorem psiLog_three_zero (A : Matrix (Fin d) (Fin d) ℝ) (z : Fin d → ℝ) :
    psiLog A z 3 0 = 3 * (z ⬝ᵥ (A ^ 3 *ᵥ z)) - (A ^ 3).trace := by
  simp [psiLog_def, quadPow_def, tracePow_def, show Nat.factorial 3 = 6 by decide,
    show Nat.factorial 2 = 2 by decide]
  ring

private lemma hasDerivAt_matrix_mul_entry {X Y : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {X' Y' : Matrix (Fin d) (Fin d) ℝ} {r : ℝ}
    (hX : ∀ a b, HasDerivAt (fun x => X x a b) (X' a b) r)
    (hY : ∀ a b, HasDerivAt (fun x => Y x a b) (Y' a b) r) (a b : Fin d) :
    HasDerivAt (fun x => (X x * Y x) a b) ((X' * Y r + X r * Y') a b) r := by
  have hsum : HasDerivAt (fun x => ∑ c : Fin d, X x a c * Y x c b)
      (∑ c : Fin d, (X' a c * Y r c b + X r a c * Y' c b)) r :=
    HasDerivAt.fun_sum fun c _ => (hX a c).mul (hY c b)
  refine hsum.congr_deriv ?_
  simp [Matrix.add_apply, Matrix.mul_apply, Finset.sum_add_distrib]

private lemma hasDerivAt_M_pow {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian)
    (hrow : ∀ a, ∑ b, |A a b| ≤ 3 / 4) {r : ℝ} (hr : r ∈ Set.Ioo (-6 / 5 : ℝ) (6 / 5))
    (k : ℕ) (a b : Fin d) :
    HasDerivAt (fun x => (((perturbMat A x)⁻¹ * A) ^ k) a b)
      (-(k : ℝ) * (((perturbMat A r)⁻¹ * A) ^ (k + 1)) a b) r := by
  let M : ℝ → Matrix (Fin d) (Fin d) ℝ := fun x => (perturbMat A x)⁻¹ * A
  have hM1 : ∀ u v, HasDerivAt (fun x => M x u v) (-((M r ^ 2) u v)) r := fun u v => by
    have hc : HasDerivAt (fun x => ∑ c, (perturbMat A x)⁻¹ u c * A c v)
        (∑ c, -(((perturbMat A r)⁻¹ * A * (perturbMat A r)⁻¹) u c) * A c v) r :=
      HasDerivAt.fun_sum fun c _ => (hasDerivAt_perturbMat_inv hA hrow hr u c).mul_const (A c v)
    refine hc.congr_deriv ?_
    have hpow2 : (M r ^ 2) u v =
        ∑ c, ((perturbMat A r)⁻¹ * A * (perturbMat A r)⁻¹) u c * A c v := by
      have hmat : M r ^ 2 = ((perturbMat A r)⁻¹ * A * (perturbMat A r)⁻¹) * A := by
        simp [M, pow_two, Matrix.mul_assoc]
      rw [hmat, Matrix.mul_apply]
    rw [hpow2, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    ring
  induction k generalizing a b with
  | zero =>
    simpa using (hasDerivAt_const r ((1 : Matrix (Fin d) (Fin d) ℝ) a b) :
      HasDerivAt (fun x => (((perturbMat A x)⁻¹ * A) ^ 0) a b) 0 r)
  | succ m ih =>
    have hpow : (fun x => (((perturbMat A x)⁻¹ * A) ^ (m + 1)) a b) =
        fun x => ((M x) ^ m * M x) a b := by
      ext x; rw [pow_succ]
    rw [hpow]
    have hstep := hasDerivAt_matrix_mul_entry (X := fun x => M x ^ m) (Y := M)
      (X' := (-(m : ℝ)) • (M r ^ (m + 1))) (Y' := -(M r ^ 2))
      (fun u v => by simpa [Matrix.smul_apply, smul_eq_mul] using ih u v) hM1 a b
    refine hstep.congr_deriv ?_
    have halg : (-(m : ℝ)) • (M r ^ (m + 1)) * M r + (M r ^ m) * (-(M r ^ 2)) =
        (-((m + 1 : ℕ) : ℝ)) • (M r ^ (m + 1 + 1)) := by
      rw [Matrix.smul_mul, ← pow_succ (M r) (m + 1), Matrix.mul_neg, ← pow_add (M r) m 2]
      ext i j
      simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
      push_cast; ring
    simpa [M, Matrix.smul_apply, smul_eq_mul] using congrFun (congrFun halg a) b

private lemma hasDerivAt_tracePow {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian)
    (hrow : ∀ a, ∑ b, |A a b| ≤ 3 / 4) {r : ℝ} (hr : r ∈ Set.Ioo (-6 / 5 : ℝ) (6 / 5))
    (k : ℕ) :
    HasDerivAt (tracePow A k) (-(k : ℝ) * tracePow A (k + 1) r) r := by
  have hsum : HasDerivAt (fun x => ∑ a : Fin d, (((perturbMat A x)⁻¹ * A) ^ k) a a)
      (∑ a : Fin d, -(k : ℝ) * (((perturbMat A r)⁻¹ * A) ^ (k + 1)) a a) r :=
    HasDerivAt.fun_sum fun a _ => hasDerivAt_M_pow hA hrow hr k a a
  refine hsum.congr_deriv ?_
  simp only [tracePow_def, Matrix.trace, Matrix.diag_apply, ← Finset.mul_sum]

private lemma hasDerivAt_quadPow {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian)
    (hrow : ∀ a, ∑ b, |A a b| ≤ 3 / 4) {r : ℝ} (hr : r ∈ Set.Ioo (-6 / 5 : ℝ) (6 / 5))
    (z : Fin d → ℝ) (k : ℕ) :
    HasDerivAt (quadPow A z k) (-((k + 1 : ℝ) * quadPow A z (k + 1) r)) r := by
  let M : ℝ → Matrix (Fin d) (Fin d) ℝ := fun x => (perturbMat A x)⁻¹ * A
  have hMK : ∀ a b,
      HasDerivAt (fun x => (M x ^ k * (perturbMat A x)⁻¹) a b)
        (-((k + 1 : ℝ) * (M r ^ (k + 1) * (perturbMat A r)⁻¹) a b)) r := fun a b => by
    have hstep := hasDerivAt_matrix_mul_entry (X := fun x => M x ^ k)
      (Y := fun x => (perturbMat A x)⁻¹)
      (X' := (-(k : ℝ)) • (M r ^ (k + 1)))
      (Y' := -((perturbMat A r)⁻¹ * A * (perturbMat A r)⁻¹))
      (fun u v => by simpa [Matrix.smul_apply, smul_eq_mul] using hasDerivAt_M_pow hA hrow hr k u v)
      (hasDerivAt_perturbMat_inv hA hrow hr) a b
    refine hstep.congr_deriv ?_
    have halg : (-(k : ℝ)) • (M r ^ (k + 1)) * (perturbMat A r)⁻¹ +
          M r ^ k * (-((perturbMat A r)⁻¹ * A * (perturbMat A r)⁻¹)) =
        (-(k + 1 : ℝ)) • (M r ^ (k + 1) * (perturbMat A r)⁻¹) := by
      rw [Matrix.smul_mul, Matrix.mul_neg,
        show (perturbMat A r)⁻¹ * A * (perturbMat A r)⁻¹ = M r * (perturbMat A r)⁻¹ from rfl,
        ← Matrix.mul_assoc (M r ^ k) (M r) (perturbMat A r)⁻¹, ← pow_succ (M r) k]
      ext i j
      simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    have hpt := congrFun (congrFun halg a) b
    simp only [Matrix.smul_apply, smul_eq_mul] at hpt
    linarith
  have hsum : HasDerivAt
      (fun x => ∑ a : Fin d, z a * ∑ b : Fin d, (M x ^ k * (perturbMat A x)⁻¹) a b * z b)
      (∑ a : Fin d, z a * ∑ b : Fin d,
        (-((k + 1 : ℝ) * (M r ^ (k + 1) * (perturbMat A r)⁻¹) a b)) * z b) r :=
    HasDerivAt.fun_sum fun a _ =>
      (HasDerivAt.fun_sum fun b _ => (hMK a b).mul_const (z b)).const_mul (z a)
  have hq : quadPow A z k = fun x =>
      ∑ a : Fin d, z a * ∑ b : Fin d, (M x ^ k * (perturbMat A x)⁻¹) a b * z b := by
    ext x
    simp [quadPow_def, dotProduct, Matrix.mulVec, M]
  rw [hq]
  refine hsum.congr_deriv ?_
  have h1 : ∀ a : Fin d,
      (∑ b : Fin d, -((k + 1 : ℝ) * (M r ^ (k + 1) * (perturbMat A r)⁻¹) a b) * z b) =
        -((k + 1 : ℝ) * ∑ b : Fin d, (M r ^ (k + 1) * (perturbMat A r)⁻¹) a b * z b) := fun a => by
    rw [← neg_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => by ring
  simp_rw [h1]
  have h2 : ∑ a : Fin d,
      z a * -((k + 1 : ℝ) * ∑ b : Fin d, (M r ^ (k + 1) * (perturbMat A r)⁻¹) a b * z b) =
      -((k + 1 : ℝ) * ∑ a : Fin d,
        z a * ∑ b : Fin d, (M r ^ (k + 1) * (perturbMat A r)⁻¹) a b * z b) := by
    rw [← neg_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => by ring
  rw [h2, quadPow_def]
  simp only [dotProduct, Matrix.mulVec, M]

private lemma hasDerivAt_psiLog {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian)
    (hrow : ∀ a, ∑ b, |A a b| ≤ 3 / 4) {r : ℝ} (hr : r ∈ Set.Ioo (-6 / 5 : ℝ) (6 / 5))
    (z : Fin d → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    HasDerivAt (psiLog A z k) (psiLog A z (k + 1) r) r := by
  have hq := (hasDerivAt_quadPow hA hrow hr z k).const_mul ((-1 : ℝ) ^ (k - 1) * (k.factorial : ℝ))
  have ht := (hasDerivAt_tracePow hA hrow hr k).const_mul ((-1 : ℝ) ^ k * ((k - 1).factorial : ℝ))
  have hadd := (hq.add ht).const_mul (1 / 2 : ℝ)
  refine hadd.congr_deriv ?_
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp only [psiLog_def, Nat.add_sub_cancel, pow_succ, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one]
  ring

private lemma hasDerivAt_gaussKern {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian)
    (hrow : ∀ a, ∑ b, |A a b| ≤ 3 / 4) {r : ℝ} (hr : r ∈ Set.Ioo (-6 / 5 : ℝ) (6 / 5))
    (z : Fin d → ℝ) :
    HasDerivAt (gaussKern A z) (gaussKern A z r * psiLog A z 1 r) r := by
  have hdet_pos : 0 < (perturbMat A r).det := det_perturbMat_pos hA hrow hr
  have hdet_d := (hasDerivAt_det_perturbMat hA hrow hr).rpow_const (p := -(1 : ℝ) / 2)
    (Or.inl (ne_of_gt hdet_pos))
  have hdet_simp :
      ((perturbMat A r).det * ((perturbMat A r)⁻¹ * A).trace) * (-(1 : ℝ) / 2) *
          (perturbMat A r).det ^ (-(1 : ℝ) / 2 - 1) =
        (perturbMat A r).det ^ (-(1 : ℝ) / 2) * (-(1 / 2 : ℝ) * tracePow A 1 r) := by
    have hrp : (perturbMat A r).det * (perturbMat A r).det ^ (-(1 : ℝ) / 2 - 1) =
        (perturbMat A r).det ^ (-(1 : ℝ) / 2) := by
      conv_lhs =>
        lhs
        rw [← Real.rpow_one (perturbMat A r).det]
      rw [← Real.rpow_add hdet_pos]
      congr 1
      ring
    rw [tracePow_def, pow_one]
    linear_combination (-(1 / 2 : ℝ) * ((perturbMat A r)⁻¹ * A).trace) * hrp
  have hdet_d' := hdet_d.congr_deriv hdet_simp
  have hq0 := ((hasDerivAt_quadPow hA hrow hr z 0).neg.div_const 2).exp
  have hq0' : HasDerivAt (fun x => Real.exp (-(quadPow A z 0 x) / 2))
      (Real.exp (-(quadPow A z 0 r) / 2) * (quadPow A z 1 r / 2)) r := by
    refine hq0.congr_deriv ?_
    change Real.exp ((-quadPow A z 0) r / 2) *
        (- -((↑(0 : ℕ) + 1) * quadPow A z (0 + 1) r) / 2) =
      Real.exp (-(quadPow A z 0 r) / 2) * (quadPow A z 1 r / 2)
    simp only [Pi.neg_apply, Nat.cast_zero, zero_add, one_mul, neg_neg]
  have hmul := hdet_d'.mul hq0'
  have hmul_eq : (fun y => (perturbMat A y).det ^ (-(1 : ℝ) / 2)) *
      (fun x => Real.exp (-(quadPow A z 0 x) / 2)) = gaussKern A z := by
    ext x
    simp [gaussKern_def, quadPow_def]
  rw [hmul_eq] at hmul
  refine hmul.congr_deriv ?_
  simp only [gaussKern_def, quadPow_def, pow_zero, psiLog_def, Nat.sub_self,
    pow_one, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, one_mul]
  ring

/-- Polynomial multiplier `kernDerivPoly A z m r` such that
`iteratedDeriv m (gaussKern A z) r = gaussKern A z r * kernDerivPoly A z m r` (`m ≤ 4`). -/
def kernDerivPoly (A : Matrix (Fin d) (Fin d) ℝ) (z : Fin d → ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, r => psiLog A z 1 r
  | 2, r => psiLog A z 1 r ^ 2 + psiLog A z 2 r
  | 3, r => psiLog A z 1 r ^ 3 + 3 * psiLog A z 1 r * psiLog A z 2 r + psiLog A z 3 r
  | _, r => psiLog A z 1 r ^ 4 + 6 * psiLog A z 1 r ^ 2 * psiLog A z 2 r +
      3 * psiLog A z 2 r ^ 2 + 4 * psiLog A z 1 r * psiLog A z 3 r + psiLog A z 4 r

private lemma hasDerivAt_kernProd {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian)
    (hrow : ∀ a, ∑ b, |A a b| ≤ 3 / 4) {r : ℝ} (hr : r ∈ Set.Ioo (-6 / 5 : ℝ) (6 / 5))
    (z : Fin d → ℝ) {m : ℕ} (hm : m ≤ 3) :
    HasDerivAt (fun x => gaussKern A z x * kernDerivPoly A z m x)
      (gaussKern A z r * kernDerivPoly A z (m + 1) r) r := by
  have hF := hasDerivAt_gaussKern hA hrow hr z
  have hp1 := hasDerivAt_psiLog hA hrow hr z (k := 1) le_rfl
  have hp2 := hasDerivAt_psiLog hA hrow hr z (k := 2) (by decide)
  have hp3 := hasDerivAt_psiLog hA hrow hr z (k := 3) (by decide)
  match m with
  | 0 =>
    simpa [kernDerivPoly] using hF
  | 1 =>
    refine (hF.mul hp1).congr_deriv ?_
    simp [kernDerivPoly]; ring
  | 2 =>
    have hp12 : HasDerivAt (fun x => psiLog A z 1 x ^ 2)
        (2 * psiLog A z 1 r * psiLog A z 2 r) r := by
      refine (hp1.fun_pow' 2).congr_deriv ?_
      simp [Finset.sum_range_succ]; ring
    have hpoly : HasDerivAt (fun x => psiLog A z 1 x ^ 2 + psiLog A z 2 x)
        (2 * psiLog A z 1 r * psiLog A z 2 r + psiLog A z 3 r) r :=
      hp12.add hp2
    refine (hF.mul hpoly).congr_deriv ?_
    simp [kernDerivPoly]; ring
  | 3 =>
    have hp13 : HasDerivAt (fun x => psiLog A z 1 x ^ 3)
        (3 * psiLog A z 1 r ^ 2 * psiLog A z 2 r) r := by
      refine (hp1.fun_pow' 3).congr_deriv ?_
      simp [Finset.sum_range_succ]; ring
    have hmid : HasDerivAt (fun x => 3 * psiLog A z 1 x * psiLog A z 2 x)
        (3 * psiLog A z 2 r ^ 2 + 3 * psiLog A z 1 r * psiLog A z 3 r) r :=
      ((hp1.const_mul 3).mul hp2).congr_deriv (by ring)
    have hpoly : HasDerivAt
        (fun x => psiLog A z 1 x ^ 3 + 3 * psiLog A z 1 x * psiLog A z 2 x + psiLog A z 3 x)
        (3 * psiLog A z 1 r ^ 2 * psiLog A z 2 r + 3 * psiLog A z 2 r ^ 2 +
          3 * psiLog A z 1 r * psiLog A z 3 r + psiLog A z 4 r) r :=
      ((hp13.add hmid).add hp3).congr_deriv (by ring)
    refine (hF.mul hpoly).congr_deriv ?_
    simp [kernDerivPoly]; ring
  | k + 4 => omega

private lemma iteratedDeriv_gaussKern_eq {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian)
    (hrow : ∀ a, ∑ b, |A a b| ≤ 3 / 4) (z : Fin d → ℝ) {m : ℕ} (hm : m ≤ 4) {r : ℝ}
    (hr : r ∈ Set.Ioo (-6 / 5 : ℝ) (6 / 5)) :
    iteratedDeriv m (gaussKern A z) r = gaussKern A z r * kernDerivPoly A z m r := by
  induction m generalizing r with
  | zero => simp [iteratedDeriv_zero, kernDerivPoly]
  | succ k ih =>
    have hnhds : Set.Ioo (-6 / 5 : ℝ) (6 / 5) ∈ 𝓝 r := isOpen_Ioo.mem_nhds hr
    have hev : iteratedDeriv k (gaussKern A z) =ᶠ[𝓝 r]
        fun x => gaussKern A z x * kernDerivPoly A z k x := by
      filter_upwards [hnhds] with x hx
      exact ih (Nat.le_of_succ_le hm) hx
    rw [iteratedDeriv_succ, hev.deriv_eq]
    exact (hasDerivAt_kernProd hA hrow hr z (Nat.le_of_succ_le_succ hm)).deriv

private lemma contDiffAt_gaussKern {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian)
    (hrow : ∀ a, ∑ b, |A a b| ≤ 3 / 4) (z : Fin d → ℝ) {r : ℝ}
    (hr : r ∈ Set.Ioo (-6 / 5 : ℝ) (6 / 5)) :
    ContDiffAt ℝ ⊤ (gaussKern A z) r := by
  have hdet_pos : 0 < (perturbMat A r).det := det_perturbMat_pos hA hrow hr
  have hdet_cd : ContDiffAt ℝ ⊤ (fun x => (perturbMat A x).det) r :=
    (contDiff_det_perturbMat A).contDiffAt
  have hrpow : ContDiffAt ℝ ⊤ (fun x => (perturbMat A x).det ^ (-(1 : ℝ) / 2)) r :=
    hdet_cd.rpow_const_of_ne (ne_of_gt hdet_pos)
  have hquad_cd : ContDiffAt ℝ ⊤ (fun x => z ⬝ᵥ ((perturbMat A x)⁻¹ *ᵥ z)) r := by
    have hsum : ContDiffAt ℝ ⊤ (fun x => ∑ a : Fin d, z a * ∑ b : Fin d,
        (perturbMat A x)⁻¹ a b * z b) r :=
      ContDiffAt.sum fun a _ =>
        contDiffAt_const.mul (ContDiffAt.sum fun b _ =>
          (contDiffAt_perturbMat_inv hA hrow hr a b).mul contDiffAt_const)
    simpa [dotProduct, Matrix.mulVec] using hsum
  have hexp : ContDiffAt ℝ ⊤ (fun x => Real.exp (-(z ⬝ᵥ ((perturbMat A x)⁻¹ *ᵥ z)) / 2)) r :=
    ((hquad_cd.neg).div_const 2).exp
  exact hrpow.mul hexp

end PerturbMatCalculus

/-! ### Uniform Fourth-Order Remainder Bound -/

section FourthOrderBound

variable {d : ℕ}

private lemma abs_psiLog_le (hd : d ≤ 4) {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian)
    (hrow : ∀ a, ∑ b, |A a b| ≤ 3 / 4) {r : ℝ} (hr : r ∈ Set.Icc (-1 : ℝ) 1)
    (z : Fin d → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    |psiLog A z k r| ≤
      (1 / 2 : ℝ) * (4 * (k.factorial : ℝ) + 2 * ((k - 1).factorial : ℝ)) *
        (4 * Real.sqrt (frobSq A)) ^ k * (1 + z ⬝ᵥ z) := by
  have hq := abs_quad_inv_perturbMat_mul_pow_le hA hrow hr hk z
  have ht := abs_trace_inv_perturbMat_mul_pow_le hA hrow hr hk
  have hd_sq : Real.sqrt d ≤ 2 := by
    calc Real.sqrt d ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by exact_mod_cast hd)
      _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hzz : 0 ≤ z ⬝ᵥ z := by
    simp only [dotProduct]; exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hu_nn : 0 ≤ (4 * Real.sqrt (frobSq A)) ^ k := by positivity
  have hq1 : |quadPow A z k r| ≤ 4 * (4 * Real.sqrt (frobSq A)) ^ k * (1 + z ⬝ᵥ z) :=
    hq.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have ht1 : |tracePow A k r| ≤ 2 * (4 * Real.sqrt (frobSq A)) ^ k * (1 + z ⬝ᵥ z) := by
    calc |tracePow A k r| ≤ Real.sqrt d * (4 * Real.sqrt (frobSq A)) ^ k := ht
      _ ≤ 2 * (4 * Real.sqrt (frobSq A)) ^ k := mul_le_mul_of_nonneg_right hd_sq hu_nn
      _ ≤ 2 * (4 * Real.sqrt (frobSq A)) ^ k * (1 + z ⬝ᵥ z) :=
          le_mul_of_one_le_right (by positivity) (by linarith)
  rw [psiLog_def, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have htri := abs_add_le
    ((-1 : ℝ) ^ (k - 1) * (k.factorial : ℝ) * quadPow A z k r)
    ((-1 : ℝ) ^ k * ((k - 1).factorial : ℝ) * tracePow A k r)
  have ha1 : |(-1 : ℝ) ^ (k - 1) * (k.factorial : ℝ) * quadPow A z k r| =
      (k.factorial : ℝ) * |quadPow A z k r| := by
    rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (Nat.cast_nonneg _)]
  have ha2 : |(-1 : ℝ) ^ k * ((k - 1).factorial : ℝ) * tracePow A k r| =
      ((k - 1).factorial : ℝ) * |tracePow A k r| := by
    rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (Nat.cast_nonneg _)]
  rw [ha1, ha2] at htri
  have hcomb : (k.factorial : ℝ) * |quadPow A z k r| +
      ((k - 1).factorial : ℝ) * |tracePow A k r| ≤
      (4 * (k.factorial : ℝ) + 2 * ((k - 1).factorial : ℝ)) *
        (4 * Real.sqrt (frobSq A)) ^ k * (1 + z ⬝ᵥ z) := by
    have := add_le_add
      (mul_le_mul_of_nonneg_left hq1 (Nat.cast_nonneg k.factorial))
      (mul_le_mul_of_nonneg_left ht1 (Nat.cast_nonneg (k - 1).factorial))
    linarith
  calc (1 / 2 : ℝ) * |(-1 : ℝ) ^ (k - 1) * (k.factorial : ℝ) * quadPow A z k r +
        (-1 : ℝ) ^ k * ((k - 1).factorial : ℝ) * tracePow A k r|
      ≤ (1 / 2 : ℝ) * ((4 * (k.factorial : ℝ) + 2 * ((k - 1).factorial : ℝ)) *
          (4 * Real.sqrt (frobSq A)) ^ k * (1 + z ⬝ᵥ z)) :=
        mul_le_mul_of_nonneg_left (htri.trans hcomb) (by norm_num)
    _ = (1 / 2 : ℝ) * (4 * (k.factorial : ℝ) + 2 * ((k - 1).factorial : ℝ)) *
          (4 * Real.sqrt (frobSq A)) ^ k * (1 + z ⬝ᵥ z) := by ring

private lemma abs_iteratedDeriv_four_gaussKern_le (hd : d ≤ 4) {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) (hrow : ∀ a, ∑ b, |A a b| ≤ 3 / 4) {r : ℝ}
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (z : Fin d → ℝ) :
    |iteratedDeriv 4 (gaussKern A z) r| ≤
      24 * 10 ^ 8 * (∑ a, ∑ b, A a b ^ 4) *
        (1 + z ⬝ᵥ z) ^ 4 * Real.exp (-(2 / 7 : ℝ) * (z ⬝ᵥ z)) := by
  have hr_open : r ∈ Set.Ioo (-6 / 5 : ℝ) (6 / 5) := ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hr_cc : r ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hr.1], hr.2⟩
  rw [iteratedDeriv_gaussKern_eq hA hrow z (by decide) hr_open]
  have hdet := det_perturbMat_ge hd hA hrow hr_cc
  have hdet_pos : 0 < (perturbMat A r).det := by linarith
  have hdet_inv : (perturbMat A r).det ^ (-(1 : ℝ) / 2) ≤ 16 := by
    have hsqrt : (1 / 16 : ℝ) ≤ Real.sqrt (perturbMat A r).det := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 16)]
      exact Real.sqrt_le_sqrt (by norm_num at *; linarith)
    rw [show -(1 : ℝ) / 2 = -(1 / 2 : ℝ) by ring, Real.rpow_neg hdet_pos.le,
      ← Real.sqrt_eq_rpow]
    exact (inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 16) hsqrt).trans (by norm_num)
  have hquad_low := inv_perturbMat_quad_ge hA hrow hr_cc z
  have hexp_le : Real.exp (-(z ⬝ᵥ ((perturbMat A r)⁻¹ *ᵥ z)) / 2) ≤
      Real.exp (-(2 / 7 : ℝ) * (z ⬝ᵥ z)) := by
    rw [Real.exp_le_exp]
    linarith
  have hF_le : |gaussKern A z r| ≤ 16 * Real.exp (-(2 / 7 : ℝ) * (z ⬝ᵥ z)) := by
    rw [abs_of_nonneg (gaussKern_nonneg hdet_pos.le z), gaussKern_def]
    exact mul_le_mul hdet_inv hexp_le (Real.exp_pos _).le (by norm_num)
  set u : ℝ := Real.sqrt (frobSq A)
  set w : ℝ := 1 + z ⬝ᵥ z
  have hu_nn : 0 ≤ u := Real.sqrt_nonneg _
  have hw_ge1 : 1 ≤ w := by
    have hzz : 0 ≤ z ⬝ᵥ z := by
      simp only [dotProduct]; exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    linarith
  have hw_nn : 0 ≤ w := by linarith
  have hp1 : |psiLog A z 1 r| ≤ 12 * u * w := by
    have h := abs_psiLog_le hd hA hrow hr_cc z (k := 1) le_rfl
    norm_num [Nat.factorial] at h
    exact h.trans_eq (by ring)
  have hp2 : |psiLog A z 2 r| ≤ 80 * u ^ 2 * w := by
    have h := abs_psiLog_le hd hA hrow hr_cc z (k := 2) (by decide)
    norm_num [Nat.factorial] at h
    exact h.trans_eq (by ring)
  have hp3 : |psiLog A z 3 r| ≤ 896 * u ^ 3 * w := by
    have h := abs_psiLog_le hd hA hrow hr_cc z (k := 3) (by decide)
    norm_num [Nat.factorial] at h
    exact h.trans_eq (by ring)
  have hp4 : |psiLog A z 4 r| ≤ 13824 * u ^ 4 * w := by
    have h := abs_psiLog_le hd hA hrow hr_cc z (k := 4) (by decide)
    norm_num [Nat.factorial] at h
    exact h.trans_eq (by ring)
  have hw2 : w ^ 2 ≤ w ^ 4 := by
    calc w ^ 2 = w ^ 2 * 1 := (mul_one _).symm
      _ ≤ w ^ 2 * w ^ 2 := mul_le_mul_of_nonneg_left (one_le_pow₀ hw_ge1) (sq_nonneg _)
      _ = w ^ 4 := by ring
  have hw3 : w ^ 3 ≤ w ^ 4 := by
    calc w ^ 3 = w ^ 3 * 1 := (mul_one _).symm
      _ ≤ w ^ 3 * w := mul_le_mul_of_nonneg_left hw_ge1 (pow_nonneg hw_nn 3)
      _ = w ^ 4 := by ring
  have hw1 : w ≤ w ^ 4 := by
    calc w = w * 1 := (mul_one w).symm
      _ ≤ w * w ^ 3 := mul_le_mul_of_nonneg_left (one_le_pow₀ hw_ge1) hw_nn
      _ = w ^ 4 := by ring
  have hpoly : |kernDerivPoly A z 4 r| ≤ 10 ^ 6 * u ^ 4 * w ^ 4 := by
    simp only [kernDerivPoly]
    have t1 : |psiLog A z 1 r ^ 4| ≤ (12 * u * w) ^ 4 := by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) hp1 4
    have t2 : |6 * psiLog A z 1 r ^ 2 * psiLog A z 2 r| ≤
        6 * (12 * u * w) ^ 2 * (80 * u ^ 2 * w) := by
      rw [abs_mul, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
      gcongr
    have t3 : |3 * psiLog A z 2 r ^ 2| ≤ 3 * (80 * u ^ 2 * w) ^ 2 := by
      rw [abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      gcongr
    have t4 : |4 * psiLog A z 1 r * psiLog A z 3 r| ≤
        4 * (12 * u * w) * (896 * u ^ 3 * w) := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      gcongr
    have htri := abs_add_le
      (psiLog A z 1 r ^ 4 + 6 * psiLog A z 1 r ^ 2 * psiLog A z 2 r +
        3 * psiLog A z 2 r ^ 2 + 4 * psiLog A z 1 r * psiLog A z 3 r)
      (psiLog A z 4 r)
    have htri2 := abs_add_le
      (psiLog A z 1 r ^ 4 + 6 * psiLog A z 1 r ^ 2 * psiLog A z 2 r + 3 * psiLog A z 2 r ^ 2)
      (4 * psiLog A z 1 r * psiLog A z 3 r)
    have htri3 := abs_add_le
      (psiLog A z 1 r ^ 4 + 6 * psiLog A z 1 r ^ 2 * psiLog A z 2 r)
      (3 * psiLog A z 2 r ^ 2)
    have htri4 := abs_add_le
      (psiLog A z 1 r ^ 4)
      (6 * psiLog A z 1 r ^ 2 * psiLog A z 2 r)
    have hw_pow :
        6 * (12 * u * w) ^ 2 * (80 * u ^ 2 * w) = 69120 * u ^ 4 * w ^ 3 ∧
        3 * (80 * u ^ 2 * w) ^ 2 = 19200 * u ^ 4 * w ^ 2 ∧
        4 * (12 * u * w) * (896 * u ^ 3 * w) = 43008 * u ^ 4 * w ^ 2 ∧
        (12 * u * w) ^ 4 = 20736 * u ^ 4 * w ^ 4 := by
      constructor <;> [ring; constructor <;> [ring; constructor <;> ring]]
    have hbound1 : (12 * u * w) ^ 4 + 6 * (12 * u * w) ^ 2 * (80 * u ^ 2 * w) +
        3 * (80 * u ^ 2 * w) ^ 2 + 4 * (12 * u * w) * (896 * u ^ 3 * w) +
        13824 * u ^ 4 * w ≤ 10 ^ 6 * u ^ 4 * w ^ 4 := by
      rw [hw_pow.1, hw_pow.2.1, hw_pow.2.2.1, hw_pow.2.2.2]
      have huw : 0 ≤ u ^ 4 * w ^ 4 := by positivity
      have a1 : 69120 * u ^ 4 * w ^ 3 ≤ 69120 * (u ^ 4 * w ^ 4) := by
        rw [mul_assoc]; gcongr
      have a2 : 19200 * u ^ 4 * w ^ 2 ≤ 19200 * (u ^ 4 * w ^ 4) := by
        rw [mul_assoc]; gcongr
      have a3 : 43008 * u ^ 4 * w ^ 2 ≤ 43008 * (u ^ 4 * w ^ 4) := by
        rw [mul_assoc]; gcongr
      have a4 : 13824 * u ^ 4 * w ≤ 13824 * (u ^ 4 * w ^ 4) := by
        rw [mul_assoc]; gcongr
      calc 20736 * u ^ 4 * w ^ 4 + 69120 * u ^ 4 * w ^ 3 + 19200 * u ^ 4 * w ^ 2 +
            43008 * u ^ 4 * w ^ 2 + 13824 * u ^ 4 * w
          ≤ 20736 * (u ^ 4 * w ^ 4) + 69120 * (u ^ 4 * w ^ 4) + 19200 * (u ^ 4 * w ^ 4) +
              43008 * (u ^ 4 * w ^ 4) + 13824 * (u ^ 4 * w ^ 4) := by
            nlinarith
        _ = 165888 * (u ^ 4 * w ^ 4) := by ring
        _ ≤ 10 ^ 6 * (u ^ 4 * w ^ 4) := mul_le_mul_of_nonneg_right (by norm_num) huw
        _ = 10 ^ 6 * u ^ 4 * w ^ 4 := by ring
    linarith
  have hu4 : u ^ 4 ≤ 16 * ∑ a, ∑ b, A a b ^ 4 := by
    have hsq : u ^ 4 = frobSq A ^ 2 := by
      calc u ^ 4 = (u ^ 2) ^ 2 := by ring
        _ = (frobSq A) ^ 2 := by rw [Real.sq_sqrt (frobSq_nonneg A)]
    rw [hsq]
    exact frobSq_sq_le_sum_pow_four hd A
  rw [abs_mul]
  calc |gaussKern A z r| * |kernDerivPoly A z 4 r|
      ≤ (16 * Real.exp (-(2 / 7 : ℝ) * (z ⬝ᵥ z))) * (10 ^ 6 * u ^ 4 * w ^ 4) :=
        mul_le_mul hF_le hpoly (abs_nonneg _) (by positivity)
    _ ≤ (16 * Real.exp (-(2 / 7 : ℝ) * (z ⬝ᵥ z))) *
          (10 ^ 6 * (16 * ∑ a, ∑ b, A a b ^ 4) * w ^ 4) := by gcongr
    _ = 256 * 10 ^ 6 * (∑ a, ∑ b, A a b ^ 4) * w ^ 4 *
          Real.exp (-(2 / 7 : ℝ) * (z ⬝ᵥ z)) := by ring
    _ ≤ 24 * 10 ^ 8 * (∑ a, ∑ b, A a b ^ 4) * w ^ 4 *
          Real.exp (-(2 / 7 : ℝ) * (z ⬝ᵥ z)) := by
        have hrest : 0 ≤ (∑ a : Fin d, ∑ b : Fin d, A a b ^ 4) * w ^ 4 *
            Real.exp (-(2 / 7 : ℝ) * (z ⬝ᵥ z)) :=
          mul_nonneg (mul_nonneg (Finset.sum_nonneg fun _ _ =>
            Finset.sum_nonneg fun _ _ => by positivity) (by positivity))
            (Real.exp_pos _).le
        have hc : (256 : ℝ) * 10 ^ 6 ≤ 24 * 10 ^ 8 := by norm_num
        nlinarith

private lemma measurable_stdFactor (d : ℕ) : Measurable (stdFactor d) := by
  unfold stdFactor
  simp_rw [dotProduct]
  fun_prop

private lemma measurable_quadPow (A : Matrix (Fin d) (Fin d) ℝ) (k : ℕ) (r : ℝ) :
    Measurable (fun z : Fin d → ℝ => quadPow A z k r) := by
  unfold quadPow
  simp_rw [dotProduct, Matrix.mulVec]
  fun_prop

private lemma measurable_psiLog (A : Matrix (Fin d) (Fin d) ℝ) (k : ℕ) (r : ℝ) :
    Measurable (fun z : Fin d → ℝ => psiLog A z k r) := by
  unfold psiLog
  exact Measurable.const_mul
    ((Measurable.const_mul (measurable_quadPow A k r) _).add measurable_const) _

private lemma measurable_kernDerivPoly (A : Matrix (Fin d) (Fin d) ℝ) (m : ℕ) (r : ℝ) :
    Measurable (fun z : Fin d → ℝ => kernDerivPoly A z m r) := by
  have _h1 := measurable_psiLog A 1 r
  have _h2 := measurable_psiLog A 2 r
  have _h3 := measurable_psiLog A 3 r
  have _h4 := measurable_psiLog A 4 r
  rcases m with _ | _ | _ | _ | _ <;> simp only [kernDerivPoly] <;> fun_prop

private lemma measurable_gaussKern (A : Matrix (Fin d) (Fin d) ℝ) (r : ℝ) :
    Measurable (fun z : Fin d → ℝ => gaussKern A z r) := by
  unfold gaussKern
  simp_rw [dotProduct, Matrix.mulVec]
  fun_prop

/-- Universal constant bounding the fourth-order Taylor perturbation remainder in
`gaussian_centeredInd_prod_taylor_bound`. -/
def gaussPerturbConst : ℝ :=
  10 ^ 8 * majConst1d ^ 4

/-- Definitional equality for `gaussPerturbConst`. -/
theorem gaussPerturbConst_def :
    gaussPerturbConst = 10 ^ 8 * majConst1d ^ 4 :=
  rfl

/-- `gaussPerturbConst` is strictly positive. -/
theorem gaussPerturbConst_pos : 0 < gaussPerturbConst := by
  have hm : 0 < majConst1d := lt_of_lt_of_le zero_lt_one majConst1d_ge_one
  rw [gaussPerturbConst_def]
  positivity

/-- Uniform fourth-order Taylor expansion of the centered-indicator product expectation under a
small symmetric covariance perturbation `perturbMat A 1 = 1 + A` (`d ≤ 4`, row sums `≤ 3 / 4`):
the error against the cubic Taylor density integral is at most
`gaussPerturbConst * ∑ a, ∑ b, A a b ^ 4`. -/
theorem gaussian_centeredInd_prod_taylor_bound {d : ℕ} (hd : d ≤ 4) {t : ℝ}
    (ht : t ∈ Set.Ioo 0 1) (m : Fin d → ℝ) {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) (hrow : ∀ a, ∑ b, |A a b| ≤ 3 / 4) :
    |∫ z : EuclideanSpace ℝ (Fin d), (∏ a, centeredInd t (m a) (z a))
          ∂multivariateGaussian 0 (perturbMat A 1) -
        (2 * Real.pi) ^ (-(d : ℝ) / 2) *
          ∫ z : Fin d → ℝ, (∏ a, centeredInd t (m a) (z a)) * stdFactor d z *
            (kernDerivPoly A z 0 0 + kernDerivPoly A z 1 0 +
              (1 / 2 : ℝ) * kernDerivPoly A z 2 0 +
              (1 / 6 : ℝ) * kernDerivPoly A z 3 0)| ≤
      gaussPerturbConst * ∑ a : Fin d, ∑ b : Fin d, A a b ^ 4 := by
  have hS_pd : (perturbMat A 1).PosDef :=
    perturbMat_posDef hA hrow ⟨by norm_num, by norm_num⟩
  let g : (Fin d → ℝ) → ℝ := fun z => ∏ a : Fin d, centeredInd t (m a) (z a)
  have hg_meas : Measurable g :=
    Finset.measurable_prod Finset.univ fun a _ =>
      (measurable_centeredInd t (m a)).comp (measurable_pi_apply a)
  have hg_abs : ∀ z, |g z| ≤ 1 := fun z => by
    calc |g z| = ∏ a : Fin d, |centeredInd t (m a) (z a)| := Finset.abs_prod _ _
      _ ≤ ∏ _a : Fin d, (1 : ℝ) := Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
            fun a _ => abs_centeredInd_le_one ht (m a) (z a)
      _ = 1 := by simp
  have hbridge : ∫ z : EuclideanSpace ℝ (Fin d), (∏ a, centeredInd t (m a) (z a))
        ∂multivariateGaussian 0 (perturbMat A 1) =
      (2 * Real.pi) ^ (-(d : ℝ) / 2) * ∫ z : Fin d → ℝ, g z * gaussKern A z 1 :=
    integral_multivariateGaussian_zero_eq_pi hS_pd g
  rw [hbridge]
  let P : (Fin d → ℝ) → ℝ := fun z =>
    stdFactor d z * (kernDerivPoly A z 0 0 + kernDerivPoly A z 1 0 +
      (1 / 2 : ℝ) * kernDerivPoly A z 2 0 + (1 / 6 : ℝ) * kernDerivPoly A z 3 0)
  have hP_meas : Measurable P := by
    have _h0 := measurable_kernDerivPoly A 0 0
    have _h1 := measurable_kernDerivPoly A 1 0
    have _h2 := measurable_kernDerivPoly A 2 0
    have _h3 := measurable_kernDerivPoly A 3 0
    have _hs := measurable_stdFactor d
    dsimp only [P]
    fun_prop
  have hP_eq : ∀ z : Fin d → ℝ,
      P z = taylorWithinEval (gaussKern A z) 3 (uIcc (0 : ℝ) 1) 0 1 := fun z => by
    rw [taylor_within_apply]
    have hu : UniqueDiffOn ℝ (uIcc (0 : ℝ) 1) := uniqueDiffOn_uIcc (by norm_num)
    have h0_mem : (0 : ℝ) ∈ uIcc (0 : ℝ) 1 := left_mem_uIcc
    have hcd0 : ContDiffAt ℝ 4 (gaussKern A z) 0 :=
      (contDiffAt_gaussKern hA hrow z (by norm_num)).of_le (by simp)
    have hev : ∀ k ≤ 3, iteratedDerivWithin k (gaussKern A z) (uIcc (0 : ℝ) 1) 0 =
        gaussKern A z 0 * kernDerivPoly A z k 0 := fun k hk => by
      rw [iteratedDerivWithin_eq_iteratedDeriv hu
          (hcd0.of_le (by exact_mod_cast hk.trans (by decide : (3 : ℕ) ≤ 4))) h0_mem,
        iteratedDeriv_gaussKern_eq hA hrow z (hk.trans (by decide)) (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      sub_zero, one_pow, Nat.factorial_zero, Nat.factorial_one,
      show Nat.factorial 2 = 2 by decide, show Nat.factorial 3 = 6 by decide,
      Nat.cast_one, Nat.cast_ofNat, inv_one, one_mul, mul_one, smul_eq_mul,
      hev 0 (by decide), hev 1 (by decide), hev 2 (by decide), hev 3 le_rfl, gaussKern_zero]
    dsimp [P]
    ring
  have hpt : ∀ z : Fin d → ℝ,
      |gaussKern A z 1 - P z| ≤ 10 ^ 8 * (∑ a, ∑ b, A a b ^ 4) *
        ((1 + z ⬝ᵥ z) ^ 4 * Real.exp (-(2 / 7 : ℝ) * (z ⬝ᵥ z))) := fun z => by
    have hcd : ContDiffOn ℝ 4 (gaussKern A z) (uIcc (0 : ℝ) 1) := fun x hx => by
      have hx' : x ∈ Set.Icc (0 : ℝ) 1 := by simpa [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hx
      have hxo : x ∈ Set.Ioo (-6 / 5 : ℝ) (6 / 5) := ⟨by linarith [hx'.1], by linarith [hx'.2]⟩
      exact (contDiffAt_gaussKern hA hrow z hxo).of_le (by simp) |>.contDiffWithinAt
    obtain ⟨x', hx'_Ioo, hx'_eq⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
      (f := gaussKern A z) (x := 1) (x₀ := 0) (n := 3) (by norm_num) hcd
    have hx'_Icc : x' ∈ Set.Icc (0 : ℝ) 1 := by
      have hu := uIoo_subset_uIcc_self hx'_Ioo
      simpa [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hu
    rw [hP_eq z, hx'_eq]
    simp only [sub_zero, one_pow, mul_one, show (3 + 1 : ℕ) = 4 by rfl,
      show Nat.factorial 4 = 24 by decide, Nat.cast_ofNat]
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 24)]
    have hrem := abs_iteratedDeriv_four_gaussKern_le hd hA hrow hx'_Icc z
    calc |iteratedDeriv 4 (gaussKern A z) x'| / 24
        ≤ (24 * 10 ^ 8 * (∑ a, ∑ b, A a b ^ 4) *
            (1 + z ⬝ᵥ z) ^ 4 * Real.exp (-(2 / 7 : ℝ) * (z ⬝ᵥ z))) / 24 := by gcongr
      _ = 10 ^ 8 * (∑ a, ∑ b, A a b ^ 4) *
            ((1 + z ⬝ᵥ z) ^ 4 * Real.exp (-(2 / 7 : ℝ) * (z ⬝ᵥ z))) := by ring
  obtain ⟨hB_int, hB_le⟩ := integrable_majorant_nd hd
  have hint1 : Integrable (fun z : Fin d → ℝ => g z * gaussKern A z 1) := by
    have hK_le : ∀ z : Fin d → ℝ,
        |g z * gaussKern A z 1| ≤
          16 * ((1 + z ⬝ᵥ z) ^ 4 * Real.exp (-(2 / 7 : ℝ) * (z ⬝ᵥ z))) := fun z => by
      have hdet := det_perturbMat_ge hd hA hrow (r := 1) ⟨by norm_num, by norm_num⟩
      have hdet_pos : 0 < (perturbMat A 1).det := by linarith
      have hdet_inv : (perturbMat A 1).det ^ (-(1 : ℝ) / 2) ≤ 16 := by
        have hsqrt : (1 / 16 : ℝ) ≤ Real.sqrt (perturbMat A 1).det := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 16)]
          exact Real.sqrt_le_sqrt (by norm_num at *; linarith)
        rw [show -(1 : ℝ) / 2 = -(1 / 2 : ℝ) by ring, Real.rpow_neg hdet_pos.le,
          ← Real.sqrt_eq_rpow]
        exact (inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 16) hsqrt).trans (by norm_num)
      have hexp : Real.exp (-(z ⬝ᵥ ((perturbMat A 1)⁻¹ *ᵥ z)) / 2) ≤
          Real.exp (-(2 / 7 : ℝ) * (z ⬝ᵥ z)) := by
        rw [Real.exp_le_exp]
        linarith [inv_perturbMat_quad_ge hA hrow (r := 1) ⟨by norm_num, by norm_num⟩ z]
      have hzz_ge1 : 1 ≤ (1 + z ⬝ᵥ z) ^ 4 := by
        have hzz : 0 ≤ z ⬝ᵥ z := by
          simp only [dotProduct]; exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
        exact one_le_pow₀ (by linarith)
      rw [abs_mul, abs_of_nonneg (gaussKern_nonneg hdet_pos.le z), gaussKern_def]
      calc |g z| * ((perturbMat A 1).det ^ (-(1 : ℝ) / 2) *
            Real.exp (-(z ⬝ᵥ ((perturbMat A 1)⁻¹ *ᵥ z)) / 2))
          ≤ 1 * (16 * Real.exp (-(2 / 7 : ℝ) * (z ⬝ᵥ z))) :=
            mul_le_mul (hg_abs z) (mul_le_mul hdet_inv hexp (Real.exp_pos _).le (by norm_num))
              (gaussKern_nonneg hdet_pos.le z) zero_le_one
        _ = 16 * (1 * Real.exp (-(2 / 7 : ℝ) * (z ⬝ᵥ z))) := by ring
        _ ≤ 16 * ((1 + z ⬝ᵥ z) ^ 4 * Real.exp (-(2 / 7 : ℝ) * (z ⬝ᵥ z))) := by gcongr
    refine (hB_int.const_mul 16).mono'
      (hg_meas.mul (measurable_gaussKern A 1)).aestronglyMeasurable
      (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs]
    exact hK_le z
  have hP_diff_int : Integrable (fun z : Fin d → ℝ => g z * (gaussKern A z 1 - P z)) := by
    refine (hB_int.const_mul (10 ^ 8 * ∑ a, ∑ b, A a b ^ 4)).mono'
      (hg_meas.mul ((measurable_gaussKern A 1).sub hP_meas)).aestronglyMeasurable
      (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    calc |g z| * |gaussKern A z 1 - P z|
        ≤ 1 * (10 ^ 8 * (∑ a, ∑ b, A a b ^ 4) *
            ((1 + z ⬝ᵥ z) ^ 4 * Real.exp (-(2 / 7 : ℝ) * (z ⬝ᵥ z)))) :=
          mul_le_mul (hg_abs z) (hpt z) (abs_nonneg _) zero_le_one
      _ = (10 ^ 8 * ∑ a, ∑ b, A a b ^ 4) *
            ((1 + z ⬝ᵥ z) ^ 4 * Real.exp (-(2 / 7 : ℝ) * (z ⬝ᵥ z))) := by ring
  have hint2 : Integrable (fun z : Fin d → ℝ => g z * P z) := by
    have heq : (fun z : Fin d → ℝ => g z * P z) =
        fun z => g z * gaussKern A z 1 - g z * (gaussKern A z 1 - P z) := by
      ext z; ring
    rw [heq]
    exact hint1.sub hP_diff_int
  have hpi_le : (2 * Real.pi) ^ (-(d : ℝ) / 2) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.two_le_pi])
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg d)) (by norm_num))
  have hP_rew : (2 * Real.pi) ^ (-(d : ℝ) / 2) *
      ∫ z : Fin d → ℝ, (∏ a, centeredInd t (m a) (z a)) * stdFactor d z *
        (kernDerivPoly A z 0 0 + kernDerivPoly A z 1 0 +
          (1 / 2 : ℝ) * kernDerivPoly A z 2 0 +
          (1 / 6 : ℝ) * kernDerivPoly A z 3 0) =
      (2 * Real.pi) ^ (-(d : ℝ) / 2) * ∫ z : Fin d → ℝ, g z * P z := by
    congr 2; ext z; dsimp [g, P]; ring
  have hpi_pos : (0 : ℝ) < (2 * Real.pi) ^ (-(d : ℝ) / 2) := by positivity
  rw [hP_rew, ← mul_sub, abs_mul, abs_of_pos hpi_pos, ← integral_sub hint1 hint2]
  have hint_abs : |∫ z : Fin d → ℝ, (g z * gaussKern A z 1 - g z * P z)| ≤
      gaussPerturbConst * ∑ a : Fin d, ∑ b : Fin d, A a b ^ 4 := by
    have hsub_int : Integrable (fun z : Fin d → ℝ => |g z * gaussKern A z 1 - g z * P z|) := by
      have heq : (fun z : Fin d → ℝ => |g z * gaussKern A z 1 - g z * P z|) =
          fun z => |g z * (gaussKern A z 1 - P z)| := by
        ext z; congr 1; ring
      rw [heq]
      exact hP_diff_int.abs
    calc |∫ z : Fin d → ℝ, (g z * gaussKern A z 1 - g z * P z)|
        ≤ ∫ z : Fin d → ℝ, |g z * gaussKern A z 1 - g z * P z| := abs_integral_le_integral_abs
      _ ≤ ∫ z : Fin d → ℝ, (10 ^ 8 * ∑ a, ∑ b, A a b ^ 4) *
            ((1 + z ⬝ᵥ z) ^ 4 * Real.exp (-(2 / 7 : ℝ) * (z ⬝ᵥ z))) := by
          refine integral_mono hsub_int (hB_int.const_mul _) fun z => ?_
          rw [show g z * gaussKern A z 1 - g z * P z = g z * (gaussKern A z 1 - P z) by ring,
            abs_mul]
          calc |g z| * |gaussKern A z 1 - P z|
              ≤ 1 * (10 ^ 8 * (∑ a, ∑ b, A a b ^ 4) *
                  ((1 + z ⬝ᵥ z) ^ 4 * Real.exp (-(2 / 7 : ℝ) * (z ⬝ᵥ z)))) :=
                mul_le_mul (hg_abs z) (hpt z) (abs_nonneg _) zero_le_one
            _ = (10 ^ 8 * ∑ a, ∑ b, A a b ^ 4) *
                  ((1 + z ⬝ᵥ z) ^ 4 * Real.exp (-(2 / 7 : ℝ) * (z ⬝ᵥ z))) := by ring
      _ = (10 ^ 8 * ∑ a, ∑ b, A a b ^ 4) *
            ∫ z : Fin d → ℝ, (1 + z ⬝ᵥ z) ^ 4 * Real.exp (-(2 / 7 : ℝ) * (z ⬝ᵥ z)) :=
          integral_const_mul _ _
      _ ≤ (10 ^ 8 * ∑ a, ∑ b, A a b ^ 4) * majConst1d ^ 4 :=
          mul_le_mul_of_nonneg_left hB_le (by
            exact mul_nonneg (by positivity)
              (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity))
      _ = gaussPerturbConst * ∑ a, ∑ b, A a b ^ 4 := by rw [gaussPerturbConst_def]; ring
  calc (2 * Real.pi) ^ (-(d : ℝ) / 2) * |∫ z : Fin d → ℝ, (g z * gaussKern A z 1 - g z * P z)|
      ≤ 1 * (gaussPerturbConst * ∑ a, ∑ b, A a b ^ 4) :=
        mul_le_mul hpi_le hint_abs (abs_nonneg _) zero_le_one
    _ = gaussPerturbConst * ∑ a, ∑ b, A a b ^ 4 := one_mul _

end FourthOrderBound

end Papers.arxiv_2207_00926

end
