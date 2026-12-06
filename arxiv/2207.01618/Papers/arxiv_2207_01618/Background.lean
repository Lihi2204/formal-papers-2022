module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ludo Dekker, Kerim Đelić, Maarten van Dijk,
   Sven Holtrop, Noah Keuper, Lizanne van der Laan, Tess van Leeuwen, Caspar Meijs, Hanneke
   Schroten, Lisanne van Wijk, "Interpolating Location Data with Brownian Motion",
   arXiv:2207.01618 (v1), https://arxiv.org/abs/2207.01618v1. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.BrownianMotion.Bridge
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Distributions.Gaussian.Density

import PaperLib.Statistics.Bayesian.NormalInverseGamma
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import TauCeti.Probability.BrownianMotion.Filtered
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Moments.Covariance

/-!
# Gaussian Background, Brownian Motion Scale Invariance, and 1D Brownian Bridge Increments

This module formalizes the mathematical background from Appendix A and
the one-dimensional Brownian motion and Brownian bridge derivations from Section 3 of
`arXiv:2207.01618v1` (*Interpolating Location Data with Brownian Motion*):

1. **Sums and differences of independent normal random variables**:
   independent addition and subtraction of 1D Gaussian laws `ProbabilityTheory.gaussianReal`.
2. **Isotropic bivariate normal probability density function**:
   `isotropicBivariateNormalPDF μ σ z = (2π σ²)⁻¹ exp (-‖z - μ‖² / (2σ²))` on
   `EuclideanSpace ℝ (Fin 2)`, its identification with
   `TauCeti.Probability.multivariateGaussianPDFReal μ (σ² • 1)`, its factorization into a product of
   one-dimensional Gaussian densities `ProbabilityTheory.gaussianPDFReal`, and its Radon–Nikodym
   density representation of `ProbabilityTheory.multivariateGaussian μ (σ² • 1)`.
3. **Joint distribution of two independent normal random variables**:
   both the general diagonal-covariance bivariate Gaussian law for independent
   `X ∼ N(μ₁, v₁)` and `Y ∼ N(μ₂, v₂)` and the equal-variance isotropic specialization
   `N₂(μ, σ² I₂)` with its product-density proof.
4. **Standard Brownian motion and scale invariance** (Definition A.4, Section 3.1):
   verification of the five defining properties of standard Brownian motion for
   `ProbabilityTheory.IsBrownianReal` and Brownian scale invariance `t ↦ √c * W (c⁻¹ * t)`.
5. **One-dimensional standard Brownian bridge and increment stationarity**
   (Section 3.2 and Proposition A.5):
   orthogonal decomposition `X_t = ((T - t) / T) W_t - (t / T) (W_T - W_t)` of
   `ProbabilityTheory.brownianBridge T W`, marginal law `N(0, t(T - t) / T)`, and stationary
   increment distribution `X_t - X_s ∼ X_{t - s}` for `0 ≤ s ≤ t ≤ T`.

## Main declarations

* `Papers.arxiv_2207_01618.hasLaw_add_indep_gaussianReal`,
  `Papers.arxiv_2207_01618.hasLaw_sub_indep_gaussianReal`.
* `Papers.arxiv_2207_01618.isotropicBivariateNormalPDF`,
  `Papers.arxiv_2207_01618.isotropicBivariateNormalPDF_eq_multivariateGaussianPDFReal`,
  `Papers.arxiv_2207_01618.isotropicBivariateNormalPDF_eq_mul_gaussianPDFReal`,
  `Papers.arxiv_2207_01618.multivariateGaussian_smul_one_eq_withDensity`.
* `Papers.arxiv_2207_01618.bivariateNormalPDF_product_eq_isotropic`,
  `Papers.arxiv_2207_01618.hasLaw_pair_indep_gaussianReal_diagonal`,
  `Papers.arxiv_2207_01618.hasLaw_pair_indep_gaussianReal_isotropic`.
* `Papers.arxiv_2207_01618.brownian_eval_zero_ae`,
  `Papers.arxiv_2207_01618.brownian_sub_identDistrib`,
  `Papers.arxiv_2207_01618.brownian_hasIndepIncrements`,
  `Papers.arxiv_2207_01618.brownian_hasLaw_eval`,
  `Papers.arxiv_2207_01618.brownian_ae_continuous`,
  `Papers.arxiv_2207_01618.rescaledBrownian`,
  `Papers.arxiv_2207_01618.hasLaw_rescaledBrownian_sub`,
  `Papers.arxiv_2207_01618.isBrownianReal_rescaledBrownian`.
* `Papers.arxiv_2207_01618.brownianBridge1D_chord_decomp`,
  `Papers.arxiv_2207_01618.hasLaw_brownianBridge1D_left_term`,
  `Papers.arxiv_2207_01618.hasLaw_brownianBridge1D_right_term`,
  `Papers.arxiv_2207_01618.indepFun_brownianBridge1D_terms`,
  `Papers.arxiv_2207_01618.brownianBridge1D_variance_sum`,
  `Papers.arxiv_2207_01618.hasLaw_brownianBridge1D_eval`,
  `Papers.arxiv_2207_01618.hasLaw_brownianBridge1D_sub`,
  `Papers.arxiv_2207_01618.identDistrib_brownianBridge1D_sub`.

## Source correspondence

* `cbs_project.tex` (`arXiv:2207.01618v1`):
  * Proposition A.1 (`cbs_project.tex:699–705`): `hasLaw_add_indep_gaussianReal`,
    `hasLaw_sub_indep_gaussianReal`.
  * Definition A.2 (`cbs_project.tex:707–712`): `isotropicBivariateNormalPDF`,
    `isotropicBivariateNormalPDF_def`,
    `isotropicBivariateNormalPDF_eq_multivariateGaussianPDFReal`,
    `isotropicBivariateNormalPDF_eq_mul_gaussianPDFReal`,
    `multivariateGaussian_smul_one_eq_withDensity`.
  * Proposition A.3 (`cbs_project.tex:714–734`): `bivariateNormalPDF_product_eq_isotropic`,
    `hasLaw_pair_indep_gaussianReal_diagonal`, `hasLaw_pair_indep_gaussianReal_isotropic`.
  * Definition A.4 (`cbs_project.tex:737–746`) & Section 3.1 (`cbs_project.tex:226–236`):
    `brownian_eval_zero_ae`, `brownian_sub_identDistrib`, `brownian_hasIndepIncrements`,
    `brownian_hasLaw_eval`, `brownian_ae_continuous`, `rescaledBrownian`,
    `hasLaw_rescaledBrownian_sub`, `isBrownianReal_rescaledBrownian`.
  * Section 3.2 (`cbs_project.tex:241–258`) & Proposition A.5 (`cbs_project.tex:748–766`):
    `brownianBridge1D_chord_decomp`, `hasLaw_brownianBridge1D_left_term`,
    `hasLaw_brownianBridge1D_right_term`, `indepFun_brownianBridge1D_terms`,
    `brownianBridge1D_variance_sum`, `hasLaw_brownianBridge1D_eval`,
    `hasLaw_brownianBridge1D_sub`, `identDistrib_brownianBridge1D_sub`.

## Formalization Notes

* Definition A.2 requires `σ ≠ 0` for non-degenerate Lebesgue density formulas.
* Proposition A.3 (`cbs_project.tex:714–734`) writes `N₂(μ, σ² I₂)` with a vector `σ² = (σ₁², σ₂²)`
  in the statement and a scalar `σ²` in its proof; both the general diagonal covariance
  (`hasLaw_pair_indep_gaussianReal_diagonal`) and the equal-variance isotropic specialization
  (`hasLaw_pair_indep_gaussianReal_isotropic`) are formalized here.
* Proposition A.5 (`cbs_project.tex:748–766`) assumes `0 < T` (standing Section 3.2 horizon).
-/

public section

noncomputable section

namespace Papers.arxiv_2207_01618

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace Topology

/-! ### 1. Sums and Differences of Independent Normals -/

section SumNormals

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **Sum of two independent normal random variables**:
if `X` and `Y` are independent under `P` with `X ∼ N(μ₁, v₁)` and `Y ∼ N(μ₂, v₂)`, then
`X + Y ∼ N(μ₁ + μ₂, v₁ + v₂)`. -/
theorem hasLaw_add_indep_gaussianReal {X Y : Ω → ℝ} {μ₁ μ₂ : ℝ} {v₁ v₂ : ℝ≥0}
    (hXY : IndepFun X Y P) (hX : HasLaw X (gaussianReal μ₁ v₁) P)
    (hY : HasLaw Y (gaussianReal μ₂ v₂) P) :
    HasLaw (X + Y) (gaussianReal (μ₁ + μ₂) (v₁ + v₂)) P :=
  ⟨hX.aemeasurable.add hY.aemeasurable, gaussianReal_add_gaussianReal_of_indepFun hXY hX hY⟩

/-- **Difference of two independent normal random variables** (Proposition A.1,
`cbs_project.tex:699–705`, used in Section 3.2 for `X_t = ((T - t) / T) W_t - (t / T) (W_T - W_t)`):
if `X` and `Y` are independent under `P` with `X ∼ N(μ₁, v₁)` and `Y ∼ N(μ₂, v₂)`, then
`X - Y ∼ N(μ₁ - μ₂, v₁ + v₂)`. -/
theorem hasLaw_sub_indep_gaussianReal {X Y : Ω → ℝ} {μ₁ μ₂ : ℝ} {v₁ v₂ : ℝ≥0}
    (hXY : IndepFun X Y P) (hX : HasLaw X (gaussianReal μ₁ v₁) P)
    (hY : HasLaw Y (gaussianReal μ₂ v₂) P) :
    HasLaw (X - Y) (gaussianReal (μ₁ - μ₂) (v₁ + v₂)) P := by
  have hY_neg : HasLaw (-Y) (gaussianReal (-μ₂) v₂) P := gaussianReal_neg hY
  have hXY_neg : IndepFun X (-Y) P := hXY.comp measurable_id measurable_neg
  have h := hasLaw_add_indep_gaussianReal hXY_neg hX hY_neg
  rwa [sub_eq_add_neg, sub_eq_add_neg]

end SumNormals

/-! ### 2. Isotropic Bivariate Normal Probability Density Function -/

section BivariatePDF

/-- **Probability density function of an isotropic bivariate normal random vector**: for mean `μ
: EuclideanSpace ℝ (Fin 2)` and standard deviation parameter
`σ : ℝ`,
`f(z) = (2π σ²)⁻¹ exp (-‖z - μ‖² / (2σ²))`. -/
def isotropicBivariateNormalPDF (μ : EuclideanSpace ℝ (Fin 2)) (σ : ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (2 * Real.pi * σ ^ 2)⁻¹ * Real.exp (-‖z - μ‖ ^ 2 / (2 * σ ^ 2))

/-- Definitional unfolding of `isotropicBivariateNormalPDF`. -/
theorem isotropicBivariateNormalPDF_def (μ : EuclideanSpace ℝ (Fin 2)) (σ : ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) :
    isotropicBivariateNormalPDF μ σ z =
      (2 * Real.pi * σ ^ 2)⁻¹ * Real.exp (-‖z - μ‖ ^ 2 / (2 * σ ^ 2)) := by
  rfl

/-- `isotropicBivariateNormalPDF μ σ z` is everywhere nonnegative. -/
theorem isotropicBivariateNormalPDF_nonneg (μ : EuclideanSpace ℝ (Fin 2)) (σ : ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ isotropicBivariateNormalPDF μ σ z := by
  rw [isotropicBivariateNormalPDF_def]
  positivity

/-- For `σ ≠ 0`, `isotropicBivariateNormalPDF μ σ z` is strictly positive everywhere. -/
theorem isotropicBivariateNormalPDF_pos (μ : EuclideanSpace ℝ (Fin 2)) {σ : ℝ} (hσ : σ ≠ 0)
    (z : EuclideanSpace ℝ (Fin 2)) :
    0 < isotropicBivariateNormalPDF μ σ z := by
  rw [isotropicBivariateNormalPDF_def]
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  positivity

/-- For `σ ≠ 0`, `isotropicBivariateNormalPDF μ σ` coincides with the canonical multivariate
Gaussian density `TauCeti.Probability.multivariateGaussianPDFReal μ (σ² • 1)` on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem isotropicBivariateNormalPDF_eq_multivariateGaussianPDFReal
    (μ : EuclideanSpace ℝ (Fin 2)) {σ : ℝ} (hσ : σ ≠ 0) (z : EuclideanSpace ℝ (Fin 2)) :
    isotropicBivariateNormalPDF μ σ z =
      multivariateGaussianPDFReal μ (σ ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) z := by
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  rw [multivariateGaussianPDFReal_smul_one μ hσ2 z, isotropicBivariateNormalPDF_def]
  have hcard : (Fintype.card (Fin 2) : ℝ) = 2 := by simp
  rw [hcard, show -(2 : ℝ) / 2 = -1 by ring, Real.rpow_neg_one]

/-- Euclidean norm-squared of the difference of two vectors in `EuclideanSpace ℝ (Fin 2)`. -/
theorem norm_sub_sq_fin_two (z μ : EuclideanSpace ℝ (Fin 2)) :
    ‖z - μ‖ ^ 2 = (z 0 - μ 0) ^ 2 + (z 1 - μ 1) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp

/-- **Product factorization of the isotropic bivariate normal density**: for `σ ≠ 0`,
`isotropicBivariateNormalPDF μ σ z`
equals the product of the marginal one-dimensional Gaussian densities
`gaussianPDFReal (μ 0) ⟨σ², _⟩ (z 0)` and `gaussianPDFReal (μ 1) ⟨σ², _⟩ (z 1)`. -/
theorem isotropicBivariateNormalPDF_eq_mul_gaussianPDFReal
    (μ : EuclideanSpace ℝ (Fin 2)) {σ : ℝ} (hσ : σ ≠ 0) (z : EuclideanSpace ℝ (Fin 2)) :
    isotropicBivariateNormalPDF μ σ z =
      gaussianPDFReal (μ 0) ⟨σ ^ 2, sq_nonneg σ⟩ (z 0) *
        gaussianPDFReal (μ 1) ⟨σ ^ 2, sq_nonneg σ⟩ (z 1) := by
  have hpos : 0 < 2 * Real.pi * σ ^ 2 := by
    have := sq_pos_of_ne_zero hσ
    positivity
  simp only [gaussianPDFReal, isotropicBivariateNormalPDF_def]
  have hsqrt : (√(2 * Real.pi * σ ^ 2))⁻¹ * (√(2 * Real.pi * σ ^ 2))⁻¹ =
      (2 * Real.pi * σ ^ 2)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hpos.le]
  calc
    (2 * Real.pi * σ ^ 2)⁻¹ * Real.exp (-‖z - μ‖ ^ 2 / (2 * σ ^ 2))
      = ((√(2 * Real.pi * σ ^ 2))⁻¹ * (√(2 * Real.pi * σ ^ 2))⁻¹) *
          Real.exp (-(z 0 - μ 0) ^ 2 / (2 * σ ^ 2) + -(z 1 - μ 1) ^ 2 / (2 * σ ^ 2)) := by
        rw [hsqrt, norm_sub_sq_fin_two]
        congr 2
        ring
    _ = (√(2 * Real.pi * σ ^ 2))⁻¹ * Real.exp (-(z 0 - μ 0) ^ 2 / (2 * σ ^ 2)) *
          ((√(2 * Real.pi * σ ^ 2))⁻¹ * Real.exp (-(z 1 - μ 1) ^ 2 / (2 * σ ^ 2))) := by
        rw [Real.exp_add]
        ring

/-- For `σ ≠ 0`, the isotropic bivariate Gaussian measure
`multivariateGaussian μ (σ² • 1)` on `EuclideanSpace ℝ (Fin 2)` has Radon–Nikodym density
`isotropicBivariateNormalPDF μ σ` with respect to Lebesgue measure. -/
theorem multivariateGaussian_smul_one_eq_withDensity
    (μ : EuclideanSpace ℝ (Fin 2)) {σ : ℝ} (hσ : σ ≠ 0) :
    multivariateGaussian μ (σ ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
      volume.withDensity (fun z ↦ ENNReal.ofReal (isotropicBivariateNormalPDF μ σ z)) := by
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  have hPD : (σ ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef := Matrix.PosDef.one.smul hσ2
  rw [multivariateGaussian_eq_withDensity hPD μ, multivariateGaussianPDF_def]
  congr 1
  ext z
  rw [isotropicBivariateNormalPDF_eq_multivariateGaussianPDFReal μ hσ z]

end BivariatePDF

/-! ### 3. Joint Distribution of Two Independent Normals -/

section JointNormals

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **Joint density proof of Proposition A.3** (`cbs_project.tex:730–733`):
the product of two one-dimensional normal densities with means `μ₁, μ₂` and common variance `σ²`
(`σ ≠ 0`) equals the isotropic bivariate normal density at `(x, y)` with mean `(μ₁, μ₂)`. -/
theorem bivariateNormalPDF_product_eq_isotropic (μ₁ μ₂ : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (x y : ℝ) :
    gaussianPDFReal μ₁ ⟨σ ^ 2, sq_nonneg σ⟩ x * gaussianPDFReal μ₂ ⟨σ ^ 2, sq_nonneg σ⟩ y =
      isotropicBivariateNormalPDF (WithLp.toLp 2 ![μ₁, μ₂]) σ (WithLp.toLp 2 ![x, y]) := by
  simpa using (isotropicBivariateNormalPDF_eq_mul_gaussianPDFReal
    (WithLp.toLp 2 ![μ₁, μ₂]) hσ (WithLp.toLp 2 ![x, y])).symm

/-- **Distribution of two independent marginal normal random variables (general variances)**: if
`X` and `Y` are independent under `P` with
`X ∼ N(μ₁, v₁)` and `Y ∼ N(μ₂, v₂)`, then `(X, Y)` in `EuclideanSpace ℝ (Fin 2)` has bivariate
normal distribution `multivariateGaussian ![μ₁, μ₂] (diagonal ![v₁, v₂])`. -/
theorem hasLaw_pair_indep_gaussianReal_diagonal {X Y : Ω → ℝ} {μ₁ μ₂ : ℝ} {v₁ v₂ : ℝ≥0}
    (hXY : IndepFun X Y P) (hX : HasLaw X (gaussianReal μ₁ v₁) P)
    (hY : HasLaw Y (gaussianReal μ₂ v₂) P) :
    HasLaw (fun ω ↦ WithLp.toLp 2 ![X ω, Y ω])
      (multivariateGaussian (WithLp.toLp 2 ![μ₁, μ₂])
        (Matrix.diagonal ![(v₁ : ℝ), (v₂ : ℝ)])) P := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let μVec : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![μ₁, μ₂]
  let L : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![Real.sqrt v₁, Real.sqrt v₂]
  have hLcov : L * 1 * L.transpose = Matrix.diagonal ![(v₁ : ℝ), (v₂ : ℝ)] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [L, Matrix.mul_apply, ← sq]
  have haff := map_affine_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin 2)) Matrix.PosSemidef.one L μVec
  rw [hLcov, map_zero, zero_add] at haff
  have hstd : multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) 1 =
      ((gaussianReal 0 1).prod (gaussianReal 0 1)).map
        (fun p : ℝ × ℝ ↦ WithLp.toLp 2 ![p.1, p.2]) := by
    rw [multivariateGaussian_one_eq_map_pi]
    simp only [PiLp.zero_apply]
    let e := MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ ℝ)
    have hmp := (measurePreserving_piFinTwo (fun _ : Fin 2 ↦ gaussianReal 0 1)).map_eq
    have hpi : Measure.pi (fun _ : Fin 2 ↦ gaussianReal 0 1) =
        ((gaussianReal 0 1).prod (gaussianReal 0 1)).map e.symm := by
      rw [← hmp, Measure.map_map e.symm.measurable e.measurable,
        MeasurableEquiv.symm_comp_self, Measure.map_id]
    rw [hpi, Measure.map_map (by fun_prop) e.symm.measurable]
    refine congrArg (fun f ↦ ((gaussianReal 0 1).prod (gaussianReal 0 1)).map f) ?_
    ext p i
    fin_cases i <;> rfl
  have h1 : ((gaussianReal 0 1).map (Real.sqrt v₁ * ·)).map (· + μ₁) = gaussianReal μ₁ v₁ := by
    rw [gaussianReal_map_const_mul, mul_zero, gaussianReal_map_add_const, zero_add]
    congr 1
    apply NNReal.eq
    simp [Real.sq_sqrt v₁.coe_nonneg]
  have h2 : ((gaussianReal 0 1).map (Real.sqrt v₂ * ·)).map (· + μ₂) = gaussianReal μ₂ v₂ := by
    rw [gaussianReal_map_const_mul, mul_zero, gaussianReal_map_add_const, zero_add]
    congr 1
    apply NNReal.eq
    simp [Real.sq_sqrt v₂.coe_nonneg]
  have hprod_eq : (gaussianReal μ₁ v₁).prod (gaussianReal μ₂ v₂) =
      ((gaussianReal 0 1).prod (gaussianReal 0 1)).map
        (Prod.map (fun x : ℝ ↦ Real.sqrt v₁ * x + μ₁) (fun y : ℝ ↦ Real.sqrt v₂ * y + μ₂)) := by
    rw [← h1, ← h2, Measure.map_map (by fun_prop) (by fun_prop),
      Measure.map_map (by fun_prop) (by fun_prop),
      Measure.map_prod_map _ _ (by fun_prop) (by fun_prop)]
    rfl
  have htarget : multivariateGaussian μVec (Matrix.diagonal ![(v₁ : ℝ), (v₂ : ℝ)]) =
      ((gaussianReal μ₁ v₁).prod (gaussianReal μ₂ v₂)).map
        (fun p : ℝ × ℝ ↦ WithLp.toLp 2 ![p.1, p.2]) := by
    rw [← haff, hstd, hprod_eq,
      Measure.map_map (by fun_prop) (by fun_prop),
      Measure.map_map (by fun_prop) (by fun_prop)]
    refine congrArg (fun f ↦ ((gaussianReal 0 1).prod (gaussianReal 0 1)).map f) ?_
    ext p i
    fin_cases i <;>
      simp [Function.comp_apply, μVec, L, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hprod : HasLaw (fun ω ↦ (X ω, Y ω))
      ((gaussianReal μ₁ v₁).prod (gaussianReal μ₂ v₂)) P :=
    (indepFun_iff_hasLaw_prodMk_prod hX hY).mp hXY
  have hmeas : Measurable (fun p : ℝ × ℝ ↦ WithLp.toLp 2 ![p.1, p.2]) := by
    have htoLp : Measurable (WithLp.toLp 2 : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2)) :=
      (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable
    refine htoLp.comp (measurable_pi_iff.mpr fun i ↦ ?_)
    fin_cases i
    · exact measurable_fst
    · exact measurable_snd
  rw [htarget]
  exact ⟨hmeas.comp_aemeasurable hprod.aemeasurable,
    (AEMeasurable.map_map_of_aemeasurable hmeas.aemeasurable hprod.aemeasurable).symm.trans
      (congrArg (Measure.map _ ) hprod.map_eq)⟩

/-- **Distribution of two independent marginal normal random variables (equal variances)**
(Proposition A.3, `cbs_project.tex:714–727`, Section 3.2 `cbs_project.tex:262`): if `X` and `Y`
are independent under `P` with `X ∼ N(μ₁, σ²)` and `Y ∼ N(μ₂, σ²)`, then `(X, Y)` in
`EuclideanSpace ℝ (Fin 2)` has isotropic bivariate normal distribution `N₂((μ₁, μ₂), σ² I₂)`. -/
theorem hasLaw_pair_indep_gaussianReal_isotropic {X Y : Ω → ℝ} {μ₁ μ₂ σ : ℝ}
    (hXY : IndepFun X Y P) (hX : HasLaw X (gaussianReal μ₁ ⟨σ ^ 2, sq_nonneg σ⟩) P)
    (hY : HasLaw Y (gaussianReal μ₂ ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    HasLaw (fun ω ↦ WithLp.toLp 2 ![X ω, Y ω])
      (multivariateGaussian (WithLp.toLp 2 ![μ₁, μ₂])
        (σ ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ))) P := by
  have h := hasLaw_pair_indep_gaussianReal_diagonal hXY hX hY
  have hmat : Matrix.diagonal ![((⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) : ℝ),
      ((⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) : ℝ)] = σ ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rwa [← hmat]

end JointNormals

/-! ### 4. Standard Brownian Motion & Scale Invariance (Definition A.4, Sec 3.1) -/

section BrownianMotion

variable {Ω : Type*}

/-- **Scale-invariant rescaled Brownian motion** (Section 3.1, lines 232–236):
for scale parameter `c : ℝ≥0` (representing `ε²` in `ε W_{ε⁻² t}`),
`rescaledBrownian c W t ω = √c * W (c⁻¹ * t) ω`. -/
def rescaledBrownian (c : ℝ≥0) (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  Real.sqrt (c : ℝ) * W (c⁻¹ * t) ω

/-- Definitional unfolding of `rescaledBrownian`. -/
theorem rescaledBrownian_def (c : ℝ≥0) (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    rescaledBrownian c W t ω = Real.sqrt (c : ℝ) * W (c⁻¹ * t) ω := by
  rfl

variable [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

/-- **Property 1 of Definition A.4**: a standard Brownian motion
starts at `0` almost surely (`P(W₀ = 0) = 1`). -/
theorem brownian_eval_zero_ae (hW : IsPreBrownianReal W P) :
    ∀ᵐ ω ∂P, W 0 ω = 0 :=
  hW.eval_zero_ae_eq_zero

/-- **Property 2 of Definition A.4** (`cbs_project.tex:741`, Section 3.1 `cbs_project.tex:228`):
for `s ≤ t`, the increment `W_t - W_s` is distributed identically to `W_{t - s}`. -/
theorem brownian_sub_identDistrib (hW : IsPreBrownianReal W P) {s t : ℝ≥0} (hst : s ≤ t) :
    IdentDistrib (fun ω ↦ W t ω - W s ω) (W (t - s)) P P := by
  have hsub : HasLaw (fun ω ↦ W t ω - W s ω) (gaussianReal 0 (t - s)) P := by
    have h : HasLaw (fun ω ↦ W t ω - W s ω) (gaussianReal 0 (nndist (t : ℝ) (s : ℝ))) P :=
      hW.hasLaw_sub t s
    have hdist : nndist (t : ℝ) (s : ℝ) = t - s := by
      ext
      simp [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst)),
        NNReal.coe_sub hst]
    rwa [hdist] at h
  have hts : HasLaw (W (t - s)) (gaussianReal 0 (t - s)) P := hW.hasLaw_eval (t - s)
  exact ⟨hsub.aemeasurable, hts.aemeasurable, hsub.map_eq.trans hts.map_eq.symm⟩

/-- **Property 3 of Definition A.4**: a standard Brownian motion has
independent increments (`ProbabilityTheory.HasIndepIncrements`). -/
theorem brownian_hasIndepIncrements (hW : IsPreBrownianReal W P) :
    HasIndepIncrements W P :=
  hW.hasIndepIncrements

/-- **Property 4 of Definition A.4** (`cbs_project.tex:743`, Section 3.1 `cbs_project.tex:228`):
for every `t : ℝ≥0`, `W_t ∼ N(0, t)`. -/
theorem brownian_hasLaw_eval (hW : IsPreBrownianReal W P) (t : ℝ≥0) :
    HasLaw (W t) (gaussianReal 0 t) P :=
  hW.hasLaw_eval t

/-- **Property 5 of Definition A.4**: a standard Brownian motion
`IsBrownianReal W P` has almost surely continuous sample paths `t ↦ W_t(ω)`. -/
theorem brownian_ae_continuous (hW : IsBrownianReal W P) :
    ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω) :=
  hW.cont

/-- **Brownian scale invariance for increments** (Section 3.1, line 234):
for `c ≠ 0` and `s ≤ t`, `rescaledBrownian c W t - rescaledBrownian c W s ∼ N(0, t - s)`. -/
theorem hasLaw_rescaledBrownian_sub (hW : IsPreBrownianReal W P) {c : ℝ≥0} (hc : c ≠ 0)
    {s t : ℝ≥0} (hst : s ≤ t) :
    HasLaw (fun ω ↦ rescaledBrownian c W t ω - rescaledBrownian c W s ω)
      (gaussianReal 0 (t - s)) P := by
  have hsmul : IsPreBrownianReal (rescaledBrownian c W) P := by
    have h := hW.smul (inv_ne_zero hc)
    refine h.congr fun u ↦ .of_forall fun ω ↦ ?_
    simp [rescaledBrownian_def]
  have h : HasLaw (fun ω ↦ rescaledBrownian c W t ω - rescaledBrownian c W s ω)
      (gaussianReal 0 (nndist (t : ℝ) (s : ℝ))) P :=
    hsmul.hasLaw_sub t s
  have hdist : nndist (t : ℝ) (s : ℝ) = t - s := by
    ext
    simp [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst)),
      NNReal.coe_sub hst]
  rwa [hdist] at h

/-- **Brownian scale invariance** (Section 3.1, line 236): for `c ≠ 0`,
`rescaledBrownian c W` is again a standard Brownian motion (`IsBrownianReal`). -/
theorem isBrownianReal_rescaledBrownian (hW : IsBrownianReal W P) {c : ℝ≥0} (hc : c ≠ 0) :
    IsBrownianReal (rescaledBrownian c W) P := by
  have h := hW.smul (inv_ne_zero hc)
  refine ⟨h.toIsPreBrownianReal.congr fun u ↦ .of_forall fun ω ↦ ?_, ?_⟩
  · simp [rescaledBrownian_def]
  · filter_upwards [h.cont] with ω hcont
    simpa [rescaledBrownian_def] using hcont

end BrownianMotion

/-! ### 5. 1D Brownian Bridge Increment Stationarity -/

section BrownianBridge1D

variable {Ω : Type*}

/-- **Independent-increment chord decomposition of the 1D Brownian bridge**
(Section 3.2, line 248): for `0 < T` and `t ≤ T`,
`X_t = ((T - t) / T) W_t - (t / T) (W_T - W_t)`. -/
theorem brownianBridge1D_chord_decomp {T t : ℝ≥0} (hT : 0 < T) (ht : t ≤ T)
    (W : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    brownianBridge T W t ω =
      (((T : ℝ) - (t : ℝ)) / (T : ℝ)) * W t ω -
        ((t : ℝ) / (T : ℝ)) * (W T ω - W t ω) := by
  have hT_ne : (T : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hT).ne'
  rw [brownianBridge_of_le hT ht]
  field_simp [hT_ne]
  ring

/-- **Variance addition identity for the 1D Brownian bridge** (Section 3.2, line 256):
for `T ≠ 0`, `t(T - t)² / T² + t²(T - t) / T² = t(T - t) / T`. -/
theorem brownianBridge1D_variance_sum {T t : ℝ} (hT : T ≠ 0) :
    t * (T - t) ^ 2 / T ^ 2 + t ^ 2 * (T - t) / T ^ 2 = t * (T - t) / T := by
  field_simp [hT]
  ring

variable [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

/-- **Marginal law of the first chord term** (Section 3.2, line 252):
for `0 ≤ t ≤ T`, `((T - t) / T) W_t ∼ N(0, t(T - t)² / T²)`. -/
theorem hasLaw_brownianBridge1D_left_term (hW : IsPreBrownianReal W P) (T t : ℝ≥0) :
    HasLaw (fun ω ↦ (((T : ℝ) - (t : ℝ)) / (T : ℝ)) * W t ω)
      (gaussianReal 0
        ⟨(t : ℝ) * ((T : ℝ) - (t : ℝ)) ^ 2 / (T : ℝ) ^ 2, by positivity⟩) P := by
  have h := gaussianReal_const_mul (hW.hasLaw_eval t) (((T : ℝ) - (t : ℝ)) / (T : ℝ))
  rw [mul_zero] at h
  have hv : NNReal.mk ((((T : ℝ) - (t : ℝ)) / (T : ℝ)) ^ 2)
      (sq_nonneg (((T : ℝ) - (t : ℝ)) / (T : ℝ))) * t =
      ⟨(t : ℝ) * ((T : ℝ) - (t : ℝ)) ^ 2 / (T : ℝ) ^ 2, by positivity⟩ := by
    apply NNReal.eq
    change (((T : ℝ) - (t : ℝ)) / (T : ℝ)) ^ 2 * (t : ℝ) =
      (t : ℝ) * ((T : ℝ) - (t : ℝ)) ^ 2 / (T : ℝ) ^ 2
    ring
  rwa [hv] at h

/-- **Marginal law of the second chord term** (Section 3.2, line 252):
for `t ≤ T`, `(t / T) (W_T - W_t) ∼ N(0, t²(T - t) / T²)`. -/
theorem hasLaw_brownianBridge1D_right_term (hW : IsPreBrownianReal W P) {T t : ℝ≥0}
    (ht : t ≤ T) :
    HasLaw (fun ω ↦ ((t : ℝ) / (T : ℝ)) * (W T ω - W t ω))
      (gaussianReal 0
        ⟨(t : ℝ) ^ 2 * ((T : ℝ) - (t : ℝ)) / (T : ℝ) ^ 2,
          div_nonneg (mul_nonneg (sq_nonneg _)
            (sub_nonneg.mpr (NNReal.coe_le_coe.mpr ht))) (sq_nonneg _)⟩) P := by
  have hsub : HasLaw (fun ω ↦ W T ω - W t ω) (gaussianReal 0 (T - t)) P := by
    have h : HasLaw (fun ω ↦ W T ω - W t ω) (gaussianReal 0 (nndist (T : ℝ) (t : ℝ))) P :=
      hW.hasLaw_sub T t
    have hdist : nndist (T : ℝ) (t : ℝ) = T - t := by
      ext
      simp [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr ht)),
        NNReal.coe_sub ht]
    rwa [hdist] at h
  have h := gaussianReal_const_mul hsub ((t : ℝ) / (T : ℝ))
  rw [mul_zero] at h
  have hv : NNReal.mk (((t : ℝ) / (T : ℝ)) ^ 2) (sq_nonneg ((t : ℝ) / (T : ℝ))) * (T - t) =
      ⟨(t : ℝ) ^ 2 * ((T : ℝ) - (t : ℝ)) / (T : ℝ) ^ 2,
        div_nonneg (mul_nonneg (sq_nonneg _)
          (sub_nonneg.mpr (NNReal.coe_le_coe.mpr ht))) (sq_nonneg _)⟩ := by
    apply NNReal.eq
    change ((t : ℝ) / (T : ℝ)) ^ 2 * ((T - t : ℝ≥0) : ℝ) =
      (t : ℝ) ^ 2 * ((T : ℝ) - (t : ℝ)) / (T : ℝ) ^ 2
    rw [NNReal.coe_sub ht]
    ring
  rwa [hv] at h

/-- **Independence of the two chord terms** (Section 3.2, line 254):
for `t ≤ T`, `((T - t) / T) W_t` and `(t / T) (W_T - W_t)` are independent under `P`. -/
theorem indepFun_brownianBridge1D_terms (hW : IsPreBrownianReal W P) {T t : ℝ≥0} (ht : t ≤ T) :
    IndepFun (fun ω ↦ (((T : ℝ) - (t : ℝ)) / (T : ℝ)) * W t ω)
      (fun ω ↦ ((t : ℝ) / (T : ℝ)) * (W T ω - W t ω)) P := by
  have hind : IndepFun (fun ω ↦ W t ω - W 0 ω) (fun ω ↦ W T ω - W t ω) P :=
    hW.hasIndepIncrements.indepFun_sub_sub (zero_le (a := t)) ht
  have hae : (fun ω ↦ W t ω - W 0 ω) =ᵐ[P] W t := by
    filter_upwards [hW.eval_zero_ae_eq_zero] with ω h0
    simp [h0]
  have hind' : IndepFun (W t) (fun ω ↦ W T ω - W t ω) P :=
    hind.congr hae EventuallyEq.rfl
  exact hind'.comp (measurable_const_mul _) (measurable_const_mul _)

/-- **Marginal normal distribution of the 1D standard Brownian bridge**
(Section 3.2, line 256): for `0 < T` and `t ≤ T`,
`X_t ∼ N(0, t(T - t) / T)`. -/
theorem hasLaw_brownianBridge1D_eval (hW : IsPreBrownianReal W P) {T t : ℝ≥0}
    (hT : 0 < T) (ht : t ≤ T) :
    HasLaw (brownianBridge T W t)
      (gaussianReal 0
        ⟨(t : ℝ) * ((T : ℝ) - (t : ℝ)) / (T : ℝ),
          div_nonneg (mul_nonneg t.coe_nonneg
            (sub_nonneg.mpr (NNReal.coe_le_coe.mpr ht))) T.coe_nonneg⟩) P := by
  have h := hasLaw_brownianBridge_of_le hW hT ht
  have hT_ne : (T : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hT).ne'
  have hv : (⟨(t : ℝ) * (1 - (t : ℝ) / (T : ℝ)),
      mul_nonneg t.coe_nonneg (sub_nonneg.mpr ((div_le_one (NNReal.coe_pos.mpr hT)).mpr
        (NNReal.coe_le_coe.mpr ht)))⟩ : ℝ≥0) =
      ⟨(t : ℝ) * ((T : ℝ) - (t : ℝ)) / (T : ℝ),
        div_nonneg (mul_nonneg t.coe_nonneg
          (sub_nonneg.mpr (NNReal.coe_le_coe.mpr ht))) T.coe_nonneg⟩ := by
    apply NNReal.eq
    change (t : ℝ) * (1 - (t : ℝ) / (T : ℝ)) = (t : ℝ) * ((T : ℝ) - (t : ℝ)) / (T : ℝ)
    field_simp [hT_ne]
  rwa [hv] at h

/-- **Gaussian law of an increment of a 1D standard Brownian bridge**
(Proposition A.5, `cbs_project.tex:748–766`): for `0 < T` and `s ≤ t ≤ T`,
`X_t - X_s ∼ N(0, (t - s)(T - (t - s)) / T)`. -/
theorem hasLaw_brownianBridge1D_sub (hW : IsPreBrownianReal W P) {T s t : ℝ≥0}
    (hT : 0 < T) (hst : s ≤ t) (ht : t ≤ T) :
    HasLaw (fun ω ↦ brownianBridge T W t ω - brownianBridge T W s ω)
      (gaussianReal 0
        ⟨((t - s : ℝ≥0) : ℝ) * ((T : ℝ) - ((t - s : ℝ≥0) : ℝ)) / (T : ℝ),
          div_nonneg (mul_nonneg (t - s).coe_nonneg
            (sub_nonneg.mpr (NNReal.coe_le_coe.mpr (tsub_le_self.trans ht))))
            T.coe_nonneg⟩) P := by
  have := hW.isGaussianProcess.isProbabilityMeasure
  have hs : s ≤ T := hst.trans ht
  have hT_ne : (T : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hT).ne'
  have hgauss : HasGaussianLaw (fun ω ↦ brownianBridge T W t ω - brownianBridge T W s ω) P :=
    (isGaussianProcess_brownianBridge hW T).hasGaussianLaw_fun_sub
  have hLp (u : ℝ≥0) : MemLp (brownianBridge T W u) 2 P :=
    memLp_brownianBridge hW T u (by simp)
  have hint (u : ℝ≥0) : Integrable (brownianBridge T W u) P :=
    ((isGaussianProcess_brownianBridge hW T).hasGaussianLaw_eval u).integrable
  have hmean : P[fun ω ↦ brownianBridge T W t ω - brownianBridge T W s ω] = 0 := by
    rw [integral_sub (hint t) (hint s),
      integral_brownianBridge hW T t, integral_brownianBridge hW T s, sub_self]
  have hvar : Var[fun ω ↦ brownianBridge T W t ω - brownianBridge T W s ω; P] =
      ((t - s : ℝ≥0) : ℝ) * ((T : ℝ) - ((t - s : ℝ≥0) : ℝ)) / (T : ℝ) := by
    rw [← covariance_self hgauss.aemeasurable,
      covariance_fun_sub_left (Z := fun ω ↦ brownianBridge T W t ω - brownianBridge T W s ω)
        (hLp t) (hLp s) ((hLp t).sub (hLp s)),
      covariance_fun_sub_right (hLp t) (hLp t) (hLp s),
      covariance_fun_sub_right (hLp s) (hLp t) (hLp s),
      covariance_brownianBridge_of_le hW hT ht ht,
      covariance_brownianBridge_of_le hW hT ht hs,
      covariance_brownianBridge_of_le hW hT hs ht,
      covariance_brownianBridge_of_le hW hT hs hs,
      min_self, min_self, min_eq_right (NNReal.coe_le_coe.mpr hst),
      min_eq_left (NNReal.coe_le_coe.mpr hst), NNReal.coe_sub hst]
    field_simp [hT_ne]
    ring
  refine ⟨hgauss.aemeasurable, ?_⟩
  rw [hgauss.map_eq_gaussianReal, hmean, hvar]
  congr 1
  apply Subtype.ext
  exact Real.coe_toNNReal _ (div_nonneg (mul_nonneg (t - s).coe_nonneg
    (sub_nonneg.mpr (NNReal.coe_le_coe.mpr (tsub_le_self.trans ht)))) T.coe_nonneg)

/-- **Proposition A.5: Increment stationarity of a 1D standard Brownian bridge**
(`cbs_project.tex:748–766`): for `0 < T` and `0 ≤ s ≤ t ≤ T`,
`X_t - X_s` has the same distribution as `X_{t - s}`. -/
theorem identDistrib_brownianBridge1D_sub (hW : IsPreBrownianReal W P) {T s t : ℝ≥0}
    (hT : 0 < T) (hst : s ≤ t) (ht : t ≤ T) :
    IdentDistrib (fun ω ↦ brownianBridge T W t ω - brownianBridge T W s ω)
      (brownianBridge T W (t - s)) P P := by
  have h1 := hasLaw_brownianBridge1D_sub hW hT hst ht
  have hts : t - s ≤ T := tsub_le_self.trans ht
  have h2 := hasLaw_brownianBridge1D_eval hW hT hts
  exact ⟨h1.aemeasurable, h2.aemeasurable, h1.map_eq.trans h2.map_eq.symm⟩

end BrownianBridge1D

end Papers.arxiv_2207_01618

end
