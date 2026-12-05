module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingyang Cai, Stef van Buuren, Gerko Vink,
   "Joint distribution properties of Fully Conditional Specification under the normal linear
   model with normal inverse-gamma priors", arXiv:2208.12930 (v1),
   https://arxiv.org/abs/2208.12930, DOI: https://doi.org/10.1038/s41598-023-27786-y. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.SchurComplement
public import PaperLib.Statistics.Bayesian.NormalInverseWishartExt
public import TauCeti.Probability.Distributions.Gaussian.Conditional.Basic

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic

/-!
# Compatibility, Non-Informative Margins, and Block Reparameterization in FCS

Formalizes Section 2 (*Background*: Joint Modeling, Fully Conditional Specification,
Compatibility, and Non-Informative Margins) and the Section 3 block partition and Schur
reparameterization of $(\mu, \Sigma)$ into conditional normal linear regression parameters
$\theta_j = (\alpha_j, \beta_j, \sigma_j)$ and marginal multivariate normal parameters
$\theta_{-j} = (\mu_{-j}, \Sigma_{-j})$ for any variable index $j \in \{0, \dots, q\}$ (with
$p = q + 1$).

## Main declarations

* `Papers.«arxiv-2208.12930».jointModelingPredictive`: Bayesian joint-modeling posterior predictive
  imputation distribution $\int p(Y^{\mathrm{mis}} \mid Y^{\mathrm{obs}}, \theta)\,
  p(\mathrm{d}\theta \mid Y^{\mathrm{obs}})$ (Section 2.1).
* `Papers.«arxiv-2208.12930».fcsSingleVariableStepKernel`: two-stage FCS single-variable update
  drawing $\theta_j^t$ from its conditional posterior and $Y_j^{\mathrm{mis}(t)}$ from the
  univariate imputation model (Section 2.2).
* `Papers.«arxiv-2208.12930».AreCompatibleConditionals`: Liu et al. (2014) compatibility of a
  family of conditional models with a joint parametric family via surjective parameter maps
  $t_j : \Theta \to \Theta_j$ (Section 2.3).
* `Papers.«arxiv-2208.12930».incompatible_quadraticNormalConditionals`: proof that the classical
  normal conditionals with squared terms $Y_1 \mid Y_2 \sim \mathcal{N}(Y_2^2, 1)$ and
  $Y_2 \mid Y_1 \sim \mathcal{N}(Y_1^2, 1)$ admit no compatible joint probability measure
  (Section 2.3).
* `Papers.«arxiv-2208.12930».HasNonInformativeMargins`,
  `Papers.«arxiv-2208.12930».not_hasNonInformativeMargins_sameParam`,
  `Papers.«arxiv-2208.12930».posterior_factorizes_of_hasNonInformativeMargins`: Hughes et al.
  (2014) non-informative margins condition $\pi(\theta_j, \theta_{-j}) = \pi(\theta_j)
  \pi(\theta_{-j})$, impossibility when both models share the same parameter via the identity map
  under a non-Dirac prior, and exact finite-sample posterior factorization (Section 2.4).
* `Papers.«arxiv-2208.12930».JointParam`, `Papers.«arxiv-2208.12930».RegressionParam`,
  `Papers.«arxiv-2208.12930».MarginalParam`, `Papers.«arxiv-2208.12930».thetaJ`,
  `Papers.«arxiv-2208.12930».thetaNegJ`, `Papers.«arxiv-2208.12930».blockReparam`,
  `Papers.«arxiv-2208.12930».blockReparamInv`: Section 3 variable-wise Schur block partition and
  bijection on the positive-definite cone, plus surjectivity of $t_j$ and multivariate normal
  compatibility `compatible_normalLinearConditionals`.
-/

public section

noncomputable section

namespace Papers.arxiv_2208_12930

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Matrix MatrixOrder RealInnerProductSpace

section JointModelingAndFCS

/-- **Joint modeling posterior predictive distribution** (Section 2.1, unnumbered display, L52–54):
given posterior parameter measure `posterior` representing $p(\mathrm{d}\theta \mid
Y^{\mathrm{obs}})$ and complete-data conditional imputation kernel `imputationKernel` representing
$p(Y^{\mathrm{mis}} \mid Y^{\mathrm{obs}}, \theta)$, the posterior predictive law of
$Y^{\mathrm{mis}}$ given $Y^{\mathrm{obs}}$ is the mixture `imputationKernel y_obs ∘ₘ posterior`.
-/
def jointModelingPredictive {Θ Yobs Ymis : Type*} [MeasurableSpace Θ] [MeasurableSpace Ymis]
    (imputationKernel : Yobs → Kernel Θ Ymis) (posterior : Yobs → Measure Θ)
    (y_obs : Yobs) : Measure Ymis :=
  (imputationKernel y_obs) ∘ₘ (posterior y_obs)

theorem jointModelingPredictive_def {Θ Yobs Ymis : Type*} [MeasurableSpace Θ]
    [MeasurableSpace Ymis] (imputationKernel : Yobs → Kernel Θ Ymis)
    (posterior : Yobs → Measure Θ) (y_obs : Yobs) :
    jointModelingPredictive imputationKernel posterior y_obs =
      (imputationKernel y_obs) ∘ₘ (posterior y_obs) := by
  unfold jointModelingPredictive
  rfl

@[simp]
theorem jointModelingPredictive_apply {Θ Yobs Ymis : Type*} [MeasurableSpace Θ]
    [MeasurableSpace Ymis] (imputationKernel : Yobs → Kernel Θ Ymis)
    (posterior : Yobs → Measure Θ) (y_obs : Yobs) {s : Set Ymis} (hs : MeasurableSet s) :
    jointModelingPredictive imputationKernel posterior y_obs s =
      ∫⁻ θ, imputationKernel y_obs θ s ∂(posterior y_obs) := by
  rw [jointModelingPredictive_def, Measure.bind_apply hs (Kernel.measurable _).aemeasurable]

/-- When the parameter posterior is a probability measure and the conditional data model is a
Markov kernel, `jointModelingPredictive` is a probability measure. -/
theorem isProbabilityMeasure_jointModelingPredictive {Θ Yobs Ymis : Type*} [MeasurableSpace Θ]
    [MeasurableSpace Ymis] (imputationKernel : Yobs → Kernel Θ Ymis)
    (posterior : Yobs → Measure Θ) (y_obs : Yobs)
    [IsMarkovKernel (imputationKernel y_obs)] [IsProbabilityMeasure (posterior y_obs)] :
    IsProbabilityMeasure (jointModelingPredictive imputationKernel posterior y_obs) := by
  rw [jointModelingPredictive_def]
  infer_instance

/-- **Two-stage FCS single-variable update kernel** (Section 2.2, unnumbered display, L59–62):
given current values of all other variables $Y_{-j}^{t-1} \in S_{-j}$ (with observed component
$Y_j^{\mathrm{obs}}$ fixed), FCS first draws $\theta_j^t \sim \kappa_{\mathrm{param}}(Y_{-j}^{t-1})$
and then imputes $Y_j^{\mathrm{mis}(t)} \sim \kappa_{\mathrm{imp}}(Y_{-j}^{t-1}, \theta_j^t)$. -/
def fcsSingleVariableStepKernel {S_neg Θ_j Y_mis_j : Type*}
    [MeasurableSpace S_neg] [MeasurableSpace Θ_j] [MeasurableSpace Y_mis_j]
    (paramPosteriorKernel : Kernel S_neg Θ_j)
    (imputeKernel : Kernel (S_neg × Θ_j) Y_mis_j) :
    Kernel S_neg Y_mis_j :=
  imputeKernel ∘ₖ (Kernel.id ×ₖ paramPosteriorKernel)

theorem fcsSingleVariableStepKernel_def {S_neg Θ_j Y_mis_j : Type*}
    [MeasurableSpace S_neg] [MeasurableSpace Θ_j] [MeasurableSpace Y_mis_j]
    (paramPosteriorKernel : Kernel S_neg Θ_j)
    (imputeKernel : Kernel (S_neg × Θ_j) Y_mis_j) :
    fcsSingleVariableStepKernel paramPosteriorKernel imputeKernel =
      imputeKernel ∘ₖ (Kernel.id ×ₖ paramPosteriorKernel) := by
  unfold fcsSingleVariableStepKernel
  rfl

instance instIsMarkovKernelFcsSingleVariableStep {S_neg Θ_j Y_mis_j : Type*}
    [MeasurableSpace S_neg] [MeasurableSpace Θ_j] [MeasurableSpace Y_mis_j]
    (paramPosteriorKernel : Kernel S_neg Θ_j)
    (imputeKernel : Kernel (S_neg × Θ_j) Y_mis_j)
    [IsMarkovKernel paramPosteriorKernel] [IsMarkovKernel imputeKernel] :
    IsMarkovKernel (fcsSingleVariableStepKernel paramPosteriorKernel imputeKernel) := by
  rw [fcsSingleVariableStepKernel_def]
  infer_instance

theorem fcsSingleVariableStepKernel_apply {S_neg Θ_j Y_mis_j : Type*}
    [MeasurableSpace S_neg] [MeasurableSpace Θ_j] [MeasurableSpace Y_mis_j]
    (paramPosteriorKernel : Kernel S_neg Θ_j) [IsSFiniteKernel paramPosteriorKernel]
    (imputeKernel : Kernel (S_neg × Θ_j) Y_mis_j) (y_neg : S_neg)
    {A : Set Y_mis_j} (hA : MeasurableSet A) :
    fcsSingleVariableStepKernel paramPosteriorKernel imputeKernel y_neg A =
      ∫⁻ θ_j, imputeKernel (y_neg, θ_j) A ∂(paramPosteriorKernel y_neg) := by
  rw [fcsSingleVariableStepKernel_def, Kernel.comp_apply' _ _ _ hA,
    Kernel.lintegral_id_prod (Kernel.measurable_coe _ hA)]

end JointModelingAndFCS

section CompatibilityAndNonInformativeMargins

/-- Projection extracting coordinate `j` of a vector `y : EuclideanSpace ℝ (Fin (q + 1))`. -/
def coordJ {q : ℕ} (j : Fin (q + 1)) (y : EuclideanSpace ℝ (Fin (q + 1))) : ℝ :=
  y j

theorem coordJ_apply {q : ℕ} (j : Fin (q + 1)) (y : EuclideanSpace ℝ (Fin (q + 1))) :
    coordJ j y = y j := by
  unfold coordJ
  rfl

/-- Projection extracting the remaining $q$ coordinates $Y_{-j} = (Y_0, \dots, Y_{j-1}, Y_{j+1},
\dots, Y_q)$ of `y : EuclideanSpace ℝ (Fin (q + 1))` in order via `j.succAbove`. -/
def coordsNegJ {q : ℕ} (j : Fin (q + 1)) (y : EuclideanSpace ℝ (Fin (q + 1))) :
    EuclideanSpace ℝ (Fin q) :=
  WithLp.toLp 2 (fun k : Fin q ↦ y (j.succAbove k))

theorem coordsNegJ_def {q : ℕ} (j : Fin (q + 1)) (y : EuclideanSpace ℝ (Fin (q + 1))) :
    coordsNegJ j y = WithLp.toLp 2 (fun k : Fin q ↦ y (j.succAbove k)) := by
  unfold coordsNegJ
  rfl

@[simp]
theorem coordsNegJ_apply {q : ℕ} (j : Fin (q + 1)) (y : EuclideanSpace ℝ (Fin (q + 1)))
    (k : Fin q) :
    coordsNegJ j y k = y (j.succAbove k) := by
  unfold coordsNegJ
  rfl

@[fun_prop]
theorem measurable_coordJ {q : ℕ} (j : Fin (q + 1)) :
    Measurable (coordJ j) := by
  unfold coordJ
  exact (measurable_pi_apply j).comp (WithLp.measurable_ofLp 2 _)

@[fun_prop]
theorem measurable_coordsNegJ {q : ℕ} (j : Fin (q + 1)) :
    Measurable (coordsNegJ j) := by
  unfold coordsNegJ
  refine (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun k ↦ ?_)
  exact (measurable_pi_apply (j.succAbove k)).comp (WithLp.measurable_ofLp 2 _)

/-- **Compatibility of conditional models** (Liu et al., 2014; Section 2.3, L68–72):
a family of conditional Markov kernels `condFamily j θ_j : Kernel (EuclideanSpace ℝ (Fin q)) ℝ`
indexed by $\theta_j \in \Theta_j$ for $j \in \mathrm{Fin}\,(q + 1)$ is **compatible** if there
exist a joint parameter space $\Theta$, a family of joint probability laws `jointModel θ` on
$\mathbb{R}^{q+1}$, and surjective parameter projections $t_j : \Theta \to \Theta_j$ such that for
every $\theta \in \Theta$ and every $j$, the regular conditional distribution of $Y_j$ given
$Y_{-j}$ under `jointModel θ` agrees almost everywhere with `condFamily j (t j θ)`. -/
def AreCompatibleConditionals.{u} {q : ℕ} {Θ_j : Fin (q + 1) → Type u}
    (condFamily : ∀ j : Fin (q + 1), Θ_j j → Kernel (EuclideanSpace ℝ (Fin q)) ℝ) : Prop :=
  ∃ (Θ : Type u) (jointModel : Θ → Measure (EuclideanSpace ℝ (Fin (q + 1))))
    (hprob : ∀ θ : Θ, IsProbabilityMeasure (jointModel θ))
    (t : ∀ j : Fin (q + 1), Θ → Θ_j j),
    (∀ j : Fin (q + 1), Function.Surjective (t j)) ∧
    (∀ (j : Fin (q + 1)) (θ : Θ),
      have := hprob θ
      condDistrib (coordJ j) (coordsNegJ j) (jointModel θ) =ᵐ[(jointModel θ).map (coordsNegJ j)]
        condFamily j (t j θ))

theorem areCompatibleConditionals_iff.{u} {q : ℕ} {Θ_j : Fin (q + 1) → Type u}
    (condFamily : ∀ j : Fin (q + 1), Θ_j j → Kernel (EuclideanSpace ℝ (Fin q)) ℝ) :
    AreCompatibleConditionals condFamily ↔
      ∃ (Θ : Type u) (jointModel : Θ → Measure (EuclideanSpace ℝ (Fin (q + 1))))
        (hprob : ∀ θ : Θ, IsProbabilityMeasure (jointModel θ))
        (t : ∀ j : Fin (q + 1), Θ → Θ_j j),
        (∀ j : Fin (q + 1), Function.Surjective (t j)) ∧
        (∀ (j : Fin (q + 1)) (θ : Θ),
          have := hprob θ
          condDistrib (coordJ j) (coordsNegJ j) (jointModel θ) =ᵐ[(jointModel θ).map (coordsNegJ j)]
            condFamily j (t j θ)) := by
  unfold AreCompatibleConditionals
  rfl

/-- Conditional Gaussian kernel $y \mapsto \mathcal{N}(y^2, 1)$ used in the classical quadratic
incompatibility example (Liu et al., 2014; Bartlett et al., 2015; Section 2.3, L77). -/
def quadraticNormalKernel : Kernel ℝ ℝ where
  toFun y := gaussianReal (y ^ 2) 1
  measurable' := by
    have hm : Measurable fun y : ℝ ↦ (y ^ 2, (1 : ℝ≥0)) :=
      (measurable_id.pow_const 2).prodMk measurable_const
    exact measurable_gaussianReal.comp hm

@[simp]
theorem quadraticNormalKernel_apply (y : ℝ) :
    quadraticNormalKernel y = gaussianReal (y ^ 2) 1 := by
  unfold quadraticNormalKernel
  rfl

instance instIsMarkovKernelQuadraticNormalKernel : IsMarkovKernel quadraticNormalKernel where
  isProbabilityMeasure y := by
    rw [quadraticNormalKernel_apply]
    infer_instance

private lemma quadraticCrossProduct_ne {x₀ x₁ y₀ y₁ : ℝ}
    (hx₀ : x₀ ∈ Set.Ioo (0 : ℝ) 1) (hx₁ : x₁ ∈ Set.Ioo (3 : ℝ) 4)
    (hy₀ : y₀ ∈ Set.Ioo (0 : ℝ) 1) (hy₁ : y₁ ∈ Set.Ioo (1 : ℝ) 2) :
    gaussianPDFReal (x₀ ^ 2) 1 y₀ * gaussianPDFReal (x₁ ^ 2) 1 y₁ *
        (gaussianPDFReal (y₀ ^ 2) 1 x₁ * gaussianPDFReal (y₁ ^ 2) 1 x₀) ≠
      gaussianPDFReal (x₀ ^ 2) 1 y₁ * gaussianPDFReal (x₁ ^ 2) 1 y₀ *
        (gaussianPDFReal (y₀ ^ 2) 1 x₀ * gaussianPDFReal (y₁ ^ 2) 1 x₁) := by
  intro hcross
  simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one] at hcross
  have hexp_eq :
      Real.exp (-(y₀ - x₀ ^ 2) ^ 2 / 2) * Real.exp (-(y₁ - x₁ ^ 2) ^ 2 / 2) *
          (Real.exp (-(x₁ - y₀ ^ 2) ^ 2 / 2) * Real.exp (-(x₀ - y₁ ^ 2) ^ 2 / 2)) =
        Real.exp (-(y₁ - x₀ ^ 2) ^ 2 / 2) * Real.exp (-(y₀ - x₁ ^ 2) ^ 2 / 2) *
          (Real.exp (-(x₀ - y₀ ^ 2) ^ 2 / 2) * Real.exp (-(x₁ - y₁ ^ 2) ^ 2 / 2)) := by
    have hc4 : 0 < ((√(2 * Real.pi))⁻¹) ^ 4 := by positivity
    refine mul_left_cancel₀ hc4.ne' ?_
    linear_combination hcross
  simp only [← Real.exp_add] at hexp_eq
  have harg := Real.exp_injective hexp_eq
  have hfactor : 2 * (x₁ - x₀) * (y₁ - y₀) * ((x₀ + x₁) - (y₀ + y₁)) = 0 := by
    linear_combination 2 * harg
  have hx_diff : 0 < x₁ - x₀ := by linarith [hx₀.2, hx₁.1]
  have hy_diff : 0 < y₁ - y₀ := by linarith [hy₀.2, hy₁.1]
  have hsum_pos : 0 < (x₀ + x₁) - (y₀ + y₁) := by linarith [hx₀.1, hx₁.1, hy₀.2, hy₁.2]
  have hprod_pos : 0 < 2 * (x₁ - x₀) * (y₁ - y₀) * ((x₀ + x₁) - (y₀ + y₁)) := by positivity
  exact hprod_pos.ne' hfactor

private lemma measurable_quadraticGaussianPDF :
    Measurable fun p : ℝ × ℝ ↦ gaussianPDF (p.1 ^ 2) (1 : ℝ≥0) p.2 := by
  have hreal : Measurable fun p : ℝ × ℝ ↦ gaussianPDFReal (p.1 ^ 2) (1 : ℝ≥0) p.2 := by
    simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one]
    have hexp : Measurable fun p : ℝ × ℝ ↦
        Real.exp (-(p.2 - p.1 ^ 2) ^ 2 / 2) :=
      Real.measurable_exp.comp
        (((measurable_snd.sub (measurable_fst.pow_const 2)).pow_const 2).neg.div_const 2)
    exact measurable_const.mul hexp
  have heq : (fun p : ℝ × ℝ ↦ gaussianPDF (p.1 ^ 2) (1 : ℝ≥0) p.2) =
      fun p ↦ ENNReal.ofReal (gaussianPDFReal (p.1 ^ 2) (1 : ℝ≥0) p.2) :=
    funext fun p ↦ congr_fun (gaussianPDF_def (p.1 ^ 2) (1 : ℝ≥0)) p.2
  rw [heq]
  exact hreal.ennreal_ofReal

private def quadraticMarginalDensity (μ : Measure ℝ) (x : ℝ) : ℝ≥0∞ :=
  ∫⁻ y, gaussianPDF (y ^ 2) (1 : ℝ≥0) x ∂μ

private lemma measurable_quadraticMarginalDensity (μ : Measure ℝ) [SFinite μ] :
    Measurable (quadraticMarginalDensity μ) :=
  (measurable_quadraticGaussianPDF.comp measurable_swap).lintegral_prod_right'

private lemma quadraticMarginalDensity_pos (μ : Measure ℝ) [IsProbabilityMeasure μ] (x : ℝ) :
    0 < quadraticMarginalDensity μ x := by
  refine (lintegral_pos_iff_support
    (measurable_quadraticGaussianPDF.comp (measurable_id.prodMk measurable_const))).mpr ?_
  have h1ne : (1 : ℝ≥0) ≠ 0 := one_ne_zero
  have hsupp : Function.support
      ((fun p : ℝ × ℝ ↦ gaussianPDF (p.1 ^ 2) (1 : ℝ≥0) p.2) ∘ fun a : ℝ ↦ (id a, x)) =
      Set.univ := by
    ext y
    have hpos : gaussianPDF (y ^ 2) (1 : ℝ≥0) x ≠ 0 := (gaussianPDF_pos (y ^ 2) h1ne x).ne'
    simp [hpos]
  rw [hsupp, measure_univ]
  exact one_pos

private lemma quadraticKernel_comp_withDensity (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    quadraticNormalKernel ∘ₘ μ = volume.withDensity (quadraticMarginalDensity μ) := by
  have h1ne : (1 : ℝ≥0) ≠ 0 := one_ne_zero
  ext A hA
  rw [Measure.bind_apply hA (Kernel.measurable _).aemeasurable, withDensity_apply _ hA]
  have hker : ∀ y : ℝ, quadraticNormalKernel y A = ∫⁻ x in A, gaussianPDF (y ^ 2) (1 : ℝ≥0) x :=
    fun y ↦ by rw [quadraticNormalKernel_apply, gaussianReal_apply _ h1ne A]
  simp_rw [hker, ← lintegral_indicator hA]
  have hunc : Measurable
      (Function.uncurry fun y x : ℝ ↦ A.indicator (gaussianPDF (y ^ 2) (1 : ℝ≥0)) x) :=
    measurable_quadraticGaussianPDF.indicator (hA.preimage measurable_snd)
  rw [lintegral_lintegral_swap hunc.aemeasurable]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : x ∈ A <;> simp [hx, quadraticMarginalDensity]

private lemma compProd_quadraticKernel_eq_withDensity {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {M : ℝ → ℝ≥0∞} (hM : Measurable M) (hμ : μ = volume.withDensity M) :
    μ ⊗ₘ quadraticNormalKernel =
      (volume.prod volume).withDensity
        (fun p : ℝ × ℝ ↦ M p.1 * gaussianPDF (p.1 ^ 2) (1 : ℝ≥0) p.2) := by
  have h1ne : (1 : ℝ≥0) ≠ 0 := one_ne_zero
  ext A hA
  rw [Measure.compProd_apply hA, hμ, withDensity_apply _ hA, ← lintegral_indicator hA]
  have hker : ∀ x : ℝ, quadraticNormalKernel x (Prod.mk x ⁻¹' A) =
      ∫⁻ y, A.indicator (fun p : ℝ × ℝ ↦ gaussianPDF (p.1 ^ 2) (1 : ℝ≥0) p.2) (x, y) :=
    fun x ↦ by
      rw [quadraticNormalKernel_apply, gaussianReal_apply _ h1ne,
        ← lintegral_indicator (measurable_prodMk_left hA)]
      refine lintegral_congr fun y ↦ ?_
      by_cases hxy : (x, y) ∈ A <;> simp [hxy]
  simp_rw [hker]
  have hg_meas : Measurable fun x : ℝ ↦
      ∫⁻ y, A.indicator (fun p : ℝ × ℝ ↦ gaussianPDF (p.1 ^ 2) (1 : ℝ≥0) p.2) (x, y) :=
    (measurable_quadraticGaussianPDF.indicator hA).lintegral_prod_right'
  rw [lintegral_withDensity_eq_lintegral_mul₀ hM.aemeasurable hg_meas.aemeasurable]
  have hprod_meas : Measurable
      (A.indicator fun p : ℝ × ℝ ↦ M p.1 * gaussianPDF (p.1 ^ 2) (1 : ℝ≥0) p.2) :=
    ((hM.comp measurable_fst).mul measurable_quadraticGaussianPDF).indicator hA
  rw [lintegral_prod _ hprod_meas.aemeasurable]
  refine lintegral_congr fun x ↦ ?_
  have hslice_meas : Measurable fun y : ℝ ↦
      A.indicator (fun p : ℝ × ℝ ↦ gaussianPDF (p.1 ^ 2) (1 : ℝ≥0) p.2) (x, y) :=
    (measurable_quadraticGaussianPDF.indicator hA).comp measurable_prodMk_left
  simp only [Pi.mul_apply, ← lintegral_const_mul _ hslice_meas]
  refine lintegral_congr fun y ↦ ?_
  by_cases hxy : (x, y) ∈ A <;> simp [hxy]

/-- **Incompatibility of normal conditional models with squared terms** (Section 2.3, L77):
there is **no** bivariate probability measure $P$ on $\mathbb{R}^2$ whose regular conditional
distributions satisfy both $Y_1 \mid Y_2 \sim \mathcal{N}(Y_2^2, 1)$ and
$Y_2 \mid Y_1 \sim \mathcal{N}(Y_1^2, 1)$. -/
theorem incompatible_quadraticNormalConditionals :
    ¬ ∃ (P : Measure (ℝ × ℝ)) (_ : IsProbabilityMeasure P),
      (condDistrib Prod.fst Prod.snd P =ᵐ[P.map Prod.snd] quadraticNormalKernel) ∧
      (condDistrib Prod.snd Prod.fst P =ᵐ[P.map Prod.fst] quadraticNormalKernel) := by
  rintro ⟨P, hP, hc₁₂, hc₂₁⟩
  have hswap_21 : P.map Prod.swap = (P.map Prod.snd) ⊗ₘ quadraticNormalKernel := by
    have h := (condDistrib_ae_eq_iff_measure_eq_compProd measurable_snd.aemeasurable
      measurable_fst.aemeasurable quadraticNormalKernel).mp hc₁₂
    have hfun : (fun x : ℝ × ℝ ↦ (x.2, x.1)) = Prod.swap := rfl
    rwa [hfun] at h
  have h12 : P = (P.map Prod.fst) ⊗ₘ quadraticNormalKernel := by
    have h := (condDistrib_ae_eq_iff_measure_eq_compProd measurable_fst.aemeasurable
      measurable_snd.aemeasurable quadraticNormalKernel).mp hc₂₁
    have hfun : (fun x : ℝ × ℝ ↦ (x.1, x.2)) = id := funext fun ⟨_, _⟩ ↦ rfl
    rwa [hfun, Measure.map_id] at h
  have hP1 : IsProbabilityMeasure (P.map Prod.fst) :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr hP
  have hP2 : IsProbabilityMeasure (P.map Prod.snd) :=
    (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mpr hP
  obtain ⟨K, hK_eq⟩ : ∃ f : ℝ → ℝ → ℝ≥0∞, f = fun m x ↦ gaussianPDF (m ^ 2) (1 : ℝ≥0) x := ⟨_, rfl⟩
  have hK_meas : Measurable (Function.uncurry K) := by
    rw [hK_eq]
    exact measurable_quadraticGaussianPDF
  obtain ⟨M₁, hM₁_eq⟩ : ∃ f, f = quadraticMarginalDensity (P.map Prod.snd) := ⟨_, rfl⟩
  obtain ⟨M₂, hM₂_eq⟩ : ∃ f, f = quadraticMarginalDensity (P.map Prod.fst) := ⟨_, rfl⟩
  have hM₁_meas : Measurable M₁ := hM₁_eq ▸ measurable_quadraticMarginalDensity _
  have hM₂_meas : Measurable M₂ := hM₂_eq ▸ measurable_quadraticMarginalDensity _
  have hm1_wd : P.map Prod.fst = volume.withDensity M₁ := by
    have hm1 : P.map Prod.fst = quadraticNormalKernel ∘ₘ (P.map Prod.snd) := by
      calc P.map Prod.fst
          = (P.map Prod.swap).snd := by
            rw [Measure.snd, Measure.map_map measurable_snd measurable_swap]; rfl
        _ = ((P.map Prod.snd) ⊗ₘ quadraticNormalKernel).snd := by rw [hswap_21]
        _ = quadraticNormalKernel ∘ₘ (P.map Prod.snd) :=
            Measure.snd_compProd (P.map Prod.snd) quadraticNormalKernel
    rw [hm1, hM₁_eq, quadraticKernel_comp_withDensity]
  have hm2_wd : P.map Prod.snd = volume.withDensity M₂ := by
    have hm2 : P.map Prod.snd = quadraticNormalKernel ∘ₘ (P.map Prod.fst) := by
      calc P.map Prod.snd = P.snd := rfl
        _ = ((P.map Prod.fst) ⊗ₘ quadraticNormalKernel).snd := by nth_rw 1 [h12]
        _ = quadraticNormalKernel ∘ₘ (P.map Prod.fst) :=
            Measure.snd_compProd (P.map Prod.fst) quadraticNormalKernel
    rw [hm2, hM₂_eq, quadraticKernel_comp_withDensity]
  have hwd1_prob : IsProbabilityMeasure (volume.withDensity M₁) := hm1_wd ▸ hP1
  have hwd2_prob : IsProbabilityMeasure (volume.withDensity M₂) := hm2_wd ▸ hP2
  have hP_wd1 : P = (volume.prod volume).withDensity (fun p : ℝ × ℝ ↦ M₁ p.1 * K p.1 p.2) := by
    have h := compProd_quadraticKernel_eq_withDensity hM₁_meas hm1_wd
    rw [hK_eq]; rwa [h12]
  have hP_wd2 : P = (volume.prod volume).withDensity (fun p : ℝ × ℝ ↦ M₂ p.2 * K p.2 p.1) := by
    have hswap_wd := compProd_quadraticKernel_eq_withDensity hM₂_meas hm2_wd
    have hP_from_swap : P = (P.map Prod.swap).map Prod.swap := by
      rw [Measure.map_map measurable_swap measurable_swap]; simp
    rw [hP_from_swap, hswap_21, hswap_wd]
    ext A hA
    have hmeas_ind : Measurable
        (A.indicator fun p : ℝ × ℝ ↦ M₂ p.2 * K p.2 p.1) := by
      rw [hK_eq]
      exact ((hM₂_meas.comp measurable_snd).mul
        (measurable_quadraticGaussianPDF.comp measurable_swap)).indicator hA
    rw [Measure.map_apply measurable_swap hA, withDensity_apply _ (measurable_swap hA),
      withDensity_apply _ hA, ← lintegral_indicator (measurable_swap hA), ← lintegral_indicator hA]
    nth_rw 2 [← Measure.prod_swap]
    rw [lintegral_map hmeas_ind measurable_swap]
    refine lintegral_congr fun p ↦ ?_
    rw [hK_eq]
    by_cases hp : p.swap ∈ A
    · have hp' : p ∈ Prod.swap ⁻¹' A := hp
      rw [Set.indicator_of_mem hp', Set.indicator_of_mem hp]; rfl
    · have hp' : p ∉ Prod.swap ⁻¹' A := hp
      rw [Set.indicator_of_notMem hp', Set.indicator_of_notMem hp]
  have hM₁_lt_top : ∀ᵐ x ∂volume, M₁ x < ⊤ :=
    ae_lt_top hM₁_meas (isFiniteMeasure_withDensity_iff.mp inferInstance)
  have hM₂_lt_top : ∀ᵐ y ∂volume, M₂ y < ⊤ :=
    ae_lt_top hM₂_meas (isFiniteMeasure_withDensity_iff.mp inferInstance)
  have hae_prod : (fun p : ℝ × ℝ ↦ M₁ p.1 * K p.1 p.2) =ᵐ[volume.prod volume]
      (fun p : ℝ × ℝ ↦ M₂ p.2 * K p.2 p.1) := by
    have hK12 : Measurable fun p : ℝ × ℝ ↦ K p.1 p.2 := hK_meas
    have hK21 : Measurable fun p : ℝ × ℝ ↦ K p.2 p.1 := hK_meas.comp measurable_swap
    have hrn1 : P.rnDeriv (volume.prod volume) =ᵐ[volume.prod volume]
        (fun p : ℝ × ℝ ↦ M₁ p.1 * K p.1 p.2) := by
      rw [hP_wd1]
      exact Measure.rnDeriv_withDensity _ ((hM₁_meas.comp measurable_fst).mul hK12)
    have hrn2 : P.rnDeriv (volume.prod volume) =ᵐ[volume.prod volume]
        (fun p : ℝ × ℝ ↦ M₂ p.2 * K p.2 p.1) := by
      rw [hP_wd2]
      exact Measure.rnDeriv_withDensity _ ((hM₂_meas.comp measurable_snd).mul hK21)
    exact hrn1.symm.trans hrn2
  have hae_x := Measure.ae_ae_of_ae_prod hae_prod
  have hex_x : ∀ a b : ℝ, a < b → ∃ x ∈ Set.Ioo a b, M₁ x < ⊤ ∧
      (∀ᵐ y ∂volume, M₁ x * K x y = M₂ y * K y x) := by
    intro a b hab
    have hvol : (0 : ℝ≥0∞) < volume (Set.Ioo a b) := by
      rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
    let S_good := {x : ℝ | M₁ x < ⊤ ∧ ∀ᵐ y ∂volume, M₁ x * K x y = M₂ y * K y x}
    have hsub : Set.Ioo a b \ S_good ⊆
        {x : ℝ | ¬ (M₁ x < ⊤ ∧ ∀ᵐ y ∂volume, M₁ x * K x y = M₂ y * K y x)} := fun _ hx ↦ hx.2
    have hnull : volume (Set.Ioo a b \ S_good) = 0 :=
      measure_mono_null hsub (ae_iff.mp (hM₁_lt_top.and hae_x))
    have hpos_inter : volume (Set.Ioo a b ∩ S_good) ≠ 0 := by
      have h := measure_sdiff_null (s := Set.Ioo a b) hnull
      rw [Set.sdiff_sdiff_right_self] at h
      rw [h]
      exact hvol.ne'
    rcases MeasureTheory.nonempty_of_measure_ne_zero hpos_inter with ⟨x, hxI, hxp⟩
    exact ⟨x, hxI, hxp.1, hxp.2⟩
  rcases hex_x 0 1 zero_lt_one with ⟨x₀, hx₀_Ioo, hx₀_fin, hx₀_ae⟩
  rcases hex_x 3 4 (by norm_num) with ⟨x₁, hx₁_Ioo, hx₁_fin, hx₁_ae⟩
  have hy_all := hM₂_lt_top.and (hx₀_ae.and hx₁_ae)
  have hex_y : ∀ a b : ℝ, a < b → ∃ y ∈ Set.Ioo a b, M₂ y < ⊤ ∧
      M₁ x₀ * K x₀ y = M₂ y * K y x₀ ∧ M₁ x₁ * K x₁ y = M₂ y * K y x₁ := by
    intro a b hab
    have hvol : (0 : ℝ≥0∞) < volume (Set.Ioo a b) := by
      rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
    let T_good :=
      {y : ℝ | M₂ y < ⊤ ∧ M₁ x₀ * K x₀ y = M₂ y * K y x₀ ∧ M₁ x₁ * K x₁ y = M₂ y * K y x₁}
    have hsub : Set.Ioo a b \ T_good ⊆
        {y : ℝ | ¬ (M₂ y < ⊤ ∧ M₁ x₀ * K x₀ y = M₂ y * K y x₀ ∧ M₁ x₁ * K x₁ y = M₂ y * K y x₁)} :=
      fun _ hy ↦ hy.2
    have hnull : volume (Set.Ioo a b \ T_good) = 0 :=
      measure_mono_null hsub (ae_iff.mp hy_all)
    have hpos_inter : volume (Set.Ioo a b ∩ T_good) ≠ 0 := by
      have h := measure_sdiff_null (s := Set.Ioo a b) hnull
      rw [Set.sdiff_sdiff_right_self] at h
      rw [h]
      exact hvol.ne'
    rcases MeasureTheory.nonempty_of_measure_ne_zero hpos_inter with ⟨y, hyI, hyp⟩
    exact ⟨y, hyI, hyp⟩
  rcases hex_y 0 1 zero_lt_one with ⟨y₀, hy₀_Ioo, hy₀_fin, heq00, heq10⟩
  rcases hex_y 1 2 (by norm_num) with ⟨y₁, hy₁_Ioo, hy₁_fin, heq01, heq11⟩
  rw [hK_eq] at heq00 heq10 heq01 heq11
  have hr00 := congr_arg ENNReal.toReal heq00
  have hr10 := congr_arg ENNReal.toReal heq10
  have hr01 := congr_arg ENNReal.toReal heq01
  have hr11 := congr_arg ENNReal.toReal heq11
  simp only [ENNReal.toReal_mul, toReal_gaussianPDF] at hr00 hr10 hr01 hr11
  have hm10_pos : 0 < (M₁ x₀).toReal :=
    ENNReal.toReal_pos (hM₁_eq ▸ quadraticMarginalDensity_pos _ x₀).ne' hx₀_fin.ne
  have hm11_pos : 0 < (M₁ x₁).toReal :=
    ENNReal.toReal_pos (hM₁_eq ▸ quadraticMarginalDensity_pos _ x₁).ne' hx₁_fin.ne
  have hm20_pos : 0 < (M₂ y₀).toReal :=
    ENNReal.toReal_pos (hM₂_eq ▸ quadraticMarginalDensity_pos _ y₀).ne' hy₀_fin.ne
  have hm21_pos : 0 < (M₂ y₁).toReal :=
    ENNReal.toReal_pos (hM₂_eq ▸ quadraticMarginalDensity_pos _ y₁).ne' hy₁_fin.ne
  refine quadraticCrossProduct_ne hx₀_Ioo hx₁_Ioo hy₀_Ioo hy₁_Ioo ?_
  have hprod_eq :
      ((M₁ x₀).toReal * gaussianPDFReal (x₀ ^ 2) 1 y₀) *
        ((M₁ x₁).toReal * gaussianPDFReal (x₁ ^ 2) 1 y₁) *
        ((M₂ y₀).toReal * gaussianPDFReal (y₀ ^ 2) 1 x₁) *
        ((M₂ y₁).toReal * gaussianPDFReal (y₁ ^ 2) 1 x₀) =
      ((M₂ y₀).toReal * gaussianPDFReal (y₀ ^ 2) 1 x₀) *
        ((M₂ y₁).toReal * gaussianPDFReal (y₁ ^ 2) 1 x₁) *
        ((M₁ x₁).toReal * gaussianPDFReal (x₁ ^ 2) 1 y₀) *
        ((M₁ x₀).toReal * gaussianPDFReal (x₀ ^ 2) 1 y₁) := by
    rw [hr00, hr11, ← hr10, ← hr01]
  have hc_pos : 0 < (M₁ x₀).toReal * (M₁ x₁).toReal * (M₂ y₀).toReal * (M₂ y₁).toReal := by
    positivity
  refine mul_left_cancel₀ hc_pos.ne' ?_
  linear_combination hprod_eq

/-- **Non-informative margins condition** (Hughes et al., 2014; Section 2.4, L81–83):
given a prior measure `prior` on a joint parameter space $\Theta$ and parameter projections
$t_j : \Theta \to \Theta_j$ (for the conditional model $p(Y_j \mid Y_{-j}, \theta_j)$) and
$t_{-j} : \Theta \to \Theta_{-j}$ (for the marginal model $p(Y_{-j} \mid \theta_{-j})$),
non-informative margins holds at variable $j$ if the joint pushforward prior of
$(\theta_j, \theta_{-j})$ equals the product of its marginal priors
$\pi(\theta_j, \theta_{-j}) = \pi(\theta_j)\,\pi(\theta_{-j})$. -/
def HasNonInformativeMargins {Θ Θ_j Θ_neg : Type*}
    [MeasurableSpace Θ] [MeasurableSpace Θ_j] [MeasurableSpace Θ_neg]
    (prior : Measure Θ) (t_j : Θ → Θ_j) (t_neg : Θ → Θ_neg) : Prop :=
  prior.map (fun θ ↦ (t_j θ, t_neg θ)) = (prior.map t_j).prod (prior.map t_neg)

theorem hasNonInformativeMargins_iff {Θ Θ_j Θ_neg : Type*}
    [MeasurableSpace Θ] [MeasurableSpace Θ_j] [MeasurableSpace Θ_neg]
    (prior : Measure Θ) (t_j : Θ → Θ_j) (t_neg : Θ → Θ_neg) :
    HasNonInformativeMargins prior t_j t_neg ↔
      prior.map (fun θ ↦ (t_j θ, t_neg θ)) = (prior.map t_j).prod (prior.map t_neg) := by
  unfold HasNonInformativeMargins
  rfl

/-- Under a probability prior `prior` with measurable parameter maps `t_j` and `t_neg`,
`HasNonInformativeMargins prior t_j t_neg` is equivalent to stochastic independence `IndepFun t_j
t_neg prior`. -/
theorem hasNonInformativeMargins_iff_indepFun {Θ Θ_j Θ_neg : Type*}
    [MeasurableSpace Θ] [MeasurableSpace Θ_j] [MeasurableSpace Θ_neg]
    (prior : Measure Θ) [IsProbabilityMeasure prior]
    {t_j : Θ → Θ_j} {t_neg : Θ → Θ_neg} (hj : Measurable t_j) (hneg : Measurable t_neg) :
    HasNonInformativeMargins prior t_j t_neg ↔ IndepFun t_j t_neg prior := by
  rw [hasNonInformativeMargins_iff]
  exact (indepFun_iff_map_prod_eq_prod_map_map hj.aemeasurable hneg.aemeasurable).symm

/-- **Failure of non-informative margins under a shared parameter** (Section 2.4, L82):
if the conditional model $p(Y_j \mid Y_{-j}, \theta)$ and marginal model $p(Y_{-j} \mid \theta)$
share the exact same parameter via $t_j = t_{-j} = \mathrm{id}_\Theta$, then
`HasNonInformativeMargins` fails whenever `prior` separates at least one measurable event
($0 < \pi(A) < 1$). -/
theorem not_hasNonInformativeMargins_sameParam {Θ : Type*} [MeasurableSpace Θ]
    (prior : Measure Θ) [IsProbabilityMeasure prior]
    {A : Set Θ} (hA : MeasurableSet A) (hA0 : prior A ≠ 0) (hA1 : prior A ≠ 1) :
    ¬ HasNonInformativeMargins prior id id := by
  rw [hasNonInformativeMargins_iff_indepFun prior measurable_id measurable_id]
  intro hind
  have heq := hind.measure_inter_preimage_eq_mul A A hA hA
  simp only [preimage_id, inter_self] at heq
  have hreal := congr_arg ENNReal.toReal heq
  rw [ENNReal.toReal_mul] at hreal
  have hpos : 0 < (prior A).toReal :=
    ENNReal.toReal_pos hA0 (prob_le_one.trans_lt ENNReal.one_lt_top).ne
  have hone : (prior A).toReal = 1 :=
    mul_left_cancel₀ hpos.ne' (by linarith)
  exact hA1 ((ENNReal.toReal_eq_one_iff (prior A)).mp hone)

/-- **Finite-sample posterior factorization under non-informative margins** (Hughes et al., 2014;
Section 2.4, L45, L81–82): if the prior satisfies `HasNonInformativeMargins prior t_j t_neg` and
the complete-data likelihood factorizes as $L(\theta) = L_j(t_j(\theta)) \, L_{-j}(t_{-j}(\theta))$,
then the unnormalized posterior measure
`(prior.withDensity (fun θ ↦ L_j (t_j θ) * L_neg (t_neg θ)))` mapped to $(\theta_j, \theta_{-j})$
factorizes as the product of the separate conditional and marginal unnormalized posteriors. -/
theorem posterior_factorizes_of_hasNonInformativeMargins {Θ Θ_j Θ_neg : Type*}
    [MeasurableSpace Θ] [MeasurableSpace Θ_j] [MeasurableSpace Θ_neg]
    (prior : Measure Θ) [IsProbabilityMeasure prior]
    {t_j : Θ → Θ_j} {t_neg : Θ → Θ_neg} (hj : Measurable t_j) (hneg : Measurable t_neg)
    (hNI : HasNonInformativeMargins prior t_j t_neg)
    {L_j : Θ_j → ℝ≥0∞} {L_neg : Θ_neg → ℝ≥0∞}
    (hLj : Measurable L_j) (hLneg : Measurable L_neg) :
    (prior.withDensity (fun θ ↦ L_j (t_j θ) * L_neg (t_neg θ))).map
        (fun θ ↦ (t_j θ, t_neg θ)) =
      ((prior.map t_j).withDensity L_j).prod ((prior.map t_neg).withDensity L_neg) := by
  have : IsProbabilityMeasure (prior.map t_neg) :=
    (Measure.isProbabilityMeasure_map_iff hneg.aemeasurable).mpr inferInstance
  let pair : Θ → Θ_j × Θ_neg := fun θ ↦ (t_j θ, t_neg θ)
  let G : Θ_j × Θ_neg → ℝ≥0∞ := fun p ↦ L_j p.1 * L_neg p.2
  have hpair : Measurable pair := hj.prodMk hneg
  have hG : Measurable G := (hLj.comp measurable_fst).mul (hLneg.comp measurable_snd)
  have hcomp := Measure.map_withDensity_comp (μ := prior) hpair hG
  have hNI' : prior.map pair = (prior.map t_j).prod (prior.map t_neg) := hNI
  change (prior.withDensity (G ∘ pair)).map pair = _
  rw [hcomp, hNI', ← prod_withDensity hLj hLneg]

end CompatibilityAndNonInformativeMargins

section BlockReparameterization

open TauCeti TauCeti.Probability

/-- Joint multivariate normal parameter space $\Theta = \mathbb{R}^{q+1} \times
\mathbb{S}^{q+1}(\mathbb{R})$ for $(\mu, \Sigma)$ (Section 3, L87–95). -/
abbrev JointParam (q : ℕ) :=
  EuclideanSpace ℝ (Fin (q + 1)) × selfAdjoint.submodule ℝ (Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ)

/-- Conditional normal linear regression parameter space $\Theta_j = \mathbb{R} \times \mathbb{R}^q
\times \mathbb{R}$ for $\theta_j = (\alpha_j, \beta_j, \sigma_j)$, where $\alpha_j$ is the
intercept, $\beta_j$ is the vector of $q$ slope coefficients, and $\sigma_j$ is the conditional
residual variance (Section 3, Eq. 4, L116–121). -/
abbrev RegressionParam (q : ℕ) :=
  ℝ × EuclideanSpace ℝ (Fin q) × ℝ

/-- Marginal multivariate normal parameter space $\Theta_{-j} = \mathbb{R}^q \times
\mathbb{S}^q(\mathbb{R})$ for $\theta_{-j} = (\mu_{-j}, \Sigma_{-j})$ (Section 3, Eq. 4,
L116–121). -/
abbrev MarginalParam (q : ℕ) :=
  EuclideanSpace ℝ (Fin q) × selfAdjoint.submodule ℝ (Matrix (Fin q) (Fin q) ℝ)

/-- Diagonal entry $\omega_j = \Sigma_{jj}$ of a $(q+1)\times(q+1)$ matrix at variable $j$
(Section 3, L104–108). -/
def blockOmega {q : ℕ} (j : Fin (q + 1)) (S : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) : ℝ :=
  S j j

theorem blockOmega_apply {q : ℕ} (j : Fin (q + 1)) (S : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) :
    blockOmega j S = S j j := by
  unfold blockOmega
  rfl

/-- Cross-covariance column vector $\xi_j \in \mathbb{R}^q$ between $Y_{-j}$ and $Y_j$, with
components $(\xi_j)_k = \Sigma_{j.\mathrm{succAbove}(k),\, j}$ (Section 3, L104–108). -/
def blockXi {q : ℕ} (j : Fin (q + 1)) (S : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) :
    EuclideanSpace ℝ (Fin q) :=
  WithLp.toLp 2 (fun k : Fin q ↦ S (j.succAbove k) j)

theorem blockXi_def {q : ℕ} (j : Fin (q + 1)) (S : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) :
    blockXi j S = WithLp.toLp 2 (fun k : Fin q ↦ S (j.succAbove k) j) := by
  unfold blockXi
  rfl

@[simp]
theorem blockXi_apply {q : ℕ} (j : Fin (q + 1)) (S : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ)
    (k : Fin q) :
    blockXi j S k = S (j.succAbove k) j := by
  unfold blockXi
  rfl

/-- Principal $q \times q$ submatrix $\Sigma_{-j}$ obtained by deleting row and column $j$ via
`j.succAbove` (Section 3, L104–108). -/
def blockSubmatrix {q : ℕ} (j : Fin (q + 1)) (S : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) :
    Matrix (Fin q) (Fin q) ℝ :=
  S.submatrix j.succAbove j.succAbove

theorem blockSubmatrix_def {q : ℕ} (j : Fin (q + 1))
    (S : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) :
    blockSubmatrix j S = S.submatrix j.succAbove j.succAbove := by
  unfold blockSubmatrix
  rfl

@[simp]
theorem blockSubmatrix_apply {q : ℕ} (j : Fin (q + 1))
    (S : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) (k l : Fin q) :
    blockSubmatrix j S k l = S (j.succAbove k) (j.succAbove l) := by
  unfold blockSubmatrix
  rfl

/-- Symmetric principal $q \times q$ submatrix $\Sigma_{-j} \in \mathbb{S}^q(\mathbb{R})$ of a
symmetric matrix $S \in \mathbb{S}^{q+1}(\mathbb{R})$. -/
def blockSymmSubmatrix {q : ℕ} (j : Fin (q + 1))
    (S : selfAdjoint.submodule ℝ (Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ)) :
    selfAdjoint.submodule ℝ (Matrix (Fin q) (Fin q) ℝ) :=
  ⟨blockSubmatrix j (S : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ), by
    rw [blockSubmatrix_def]
    exact (selfAdjoint.isHermitian_coe S).submatrix j.succAbove⟩

@[simp]
theorem coe_blockSymmSubmatrix {q : ℕ} (j : Fin (q + 1))
    (S : selfAdjoint.submodule ℝ (Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ)) :
    ((blockSymmSubmatrix j S : selfAdjoint.submodule ℝ (Matrix (Fin q) (Fin q) ℝ)) :
      Matrix (Fin q) (Fin q) ℝ) =
      blockSubmatrix j (S : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) := by
  unfold blockSymmSubmatrix
  rfl

/-- If $S$ is positive definite, its principal submatrix `blockSubmatrix j S` is positive definite.
-/
theorem posDef_blockSubmatrix {q : ℕ} (j : Fin (q + 1))
    {S : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ} (hS : S.PosDef) :
    (blockSubmatrix j S).PosDef := by
  rw [blockSubmatrix_def]
  exact hS.submatrix (Fin.succAbove_right_injective)

/-- Regression slope vector $\beta_j = \Sigma_{-j}^{-1} \xi_j$ (equivalently
$\beta_j^T = \xi_j^T \Sigma_{-j}^{-1}$ by symmetry of $\Sigma_{-j}$; Section 3, L116). -/
def regressionSlope {q : ℕ} (j : Fin (q + 1))
    (S : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) : EuclideanSpace ℝ (Fin q) :=
  (blockSubmatrix j S)⁻¹.toEuclideanLin (blockXi j S)

theorem regressionSlope_def {q : ℕ} (j : Fin (q + 1))
    (S : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) :
    regressionSlope j S = (blockSubmatrix j S)⁻¹.toEuclideanLin (blockXi j S) := by
  unfold regressionSlope
  rfl

/-- Regression intercept $\alpha_j = \mu_j - \langle \beta_j, \mu_{-j} \rangle =
\mu_j - \xi_j^T \Sigma_{-j}^{-1} \mu_{-j}$ (Section 3, L116). -/
def regressionIntercept {q : ℕ} (j : Fin (q + 1))
    (μ : EuclideanSpace ℝ (Fin (q + 1))) (S : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) : ℝ :=
  coordJ j μ - ⟪regressionSlope j S, coordsNegJ j μ⟫

theorem regressionIntercept_def {q : ℕ} (j : Fin (q + 1))
    (μ : EuclideanSpace ℝ (Fin (q + 1))) (S : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) :
    regressionIntercept j μ S = coordJ j μ - ⟪regressionSlope j S, coordsNegJ j μ⟫ := by
  unfold regressionIntercept
  rfl

/-- Conditional residual variance (Schur complement) $\sigma_j = \omega_j - \xi_j^T \Sigma_{-j}^{-1}
\xi_j$ (Section 3, L116; also applied to scale matrix $\Lambda$ as $\lambda_j = \Lambda_j -
\psi_j^T \Lambda_{-j}^{-1} \psi_j$ on L140). -/
def schurScalar {q : ℕ} (j : Fin (q + 1))
    (S : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) : ℝ :=
  blockOmega j S - ⟪blockXi j S, (blockSubmatrix j S)⁻¹.toEuclideanLin (blockXi j S)⟫

theorem schurScalar_def {q : ℕ} (j : Fin (q + 1))
    (S : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) :
    schurScalar j S =
      blockOmega j S - ⟪blockXi j S, (blockSubmatrix j S)⁻¹.toEuclideanLin (blockXi j S)⟫ := by
  unfold schurScalar
  rfl

/-- Conditional regression parameter map $t_j : \Theta \to \Theta_j$ sending
$\theta = (\mu, \Sigma)$ to $\theta_j = (\alpha_j, \beta_j, \sigma_j)$ (Section 3, Eq. 4, L119). -/
def thetaJ {q : ℕ} (j : Fin (q + 1)) (θ : JointParam q) : RegressionParam q :=
  (regressionIntercept j θ.1 (θ.2 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ),
    regressionSlope j (θ.2 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ),
    schurScalar j (θ.2 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ))

theorem thetaJ_def {q : ℕ} (j : Fin (q + 1)) (θ : JointParam q) :
    thetaJ j θ =
      (regressionIntercept j θ.1 (θ.2 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ),
        regressionSlope j (θ.2 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ),
        schurScalar j (θ.2 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ)) := by
  unfold thetaJ
  rfl

/-- Marginal parameter map $t_{-j} : \Theta \to \Theta_{-j}$ sending $\theta = (\mu, \Sigma)$ to
$\theta_{-j} = (\mu_{-j}, \Sigma_{-j})$ (Section 3, Eq. 4, L120). -/
def thetaNegJ {q : ℕ} (j : Fin (q + 1)) (θ : JointParam q) : MarginalParam q :=
  (coordsNegJ j θ.1, blockSymmSubmatrix j θ.2)

theorem thetaNegJ_def {q : ℕ} (j : Fin (q + 1)) (θ : JointParam q) :
    thetaNegJ j θ = (coordsNegJ j θ.1, blockSymmSubmatrix j θ.2) := by
  unfold thetaNegJ
  rfl

/-- Combined forward reparameterization $\Phi_j : \Theta \to \Theta_j \times \Theta_{-j}$ sending
$\theta = (\mu, \Sigma)$ to $(\theta_j, \theta_{-j})$ (Section 3, Eq. 4–5). -/
def blockReparam {q : ℕ} (j : Fin (q + 1)) (θ : JointParam q) :
    RegressionParam q × MarginalParam q :=
  (thetaJ j θ, thetaNegJ j θ)

theorem blockReparam_def {q : ℕ} (j : Fin (q + 1)) (θ : JointParam q) :
    blockReparam j θ = (thetaJ j θ, thetaNegJ j θ) := by
  unfold blockReparam
  rfl

/-- Canonical index equivalence `(Fin 1 ⊕ Fin q) ≃ Fin (q + 1)` placing variable `j` in the
`Sum.inl 0` slot and the remaining $q$ variables in the `Sum.inr` block via `j.succAbove`. -/
def splitIndexEquiv {q : ℕ} (j : Fin (q + 1)) : (Fin 1 ⊕ Fin q) ≃ Fin (q + 1) where
  toFun := Sum.elim (fun _ ↦ j) j.succAbove
  invFun i := (finSuccEquiv' j i).elim (Sum.inl 0) Sum.inr
  left_inv x := by
    rcases x with u | k
    · rw [Subsingleton.elim u 0]
      simp [finSuccEquiv'_at]
    · simp [finSuccEquiv'_succAbove]
  right_inv i := by
    dsimp only
    cases h : finSuccEquiv' j i with
    | none => simp [Option.elim, ((finSuccEquiv'_eq_none).mp h).symm]
    | some k => simp [Option.elim, ((finSuccEquiv'_eq_some).mp h).symm]

@[simp]
theorem splitIndexEquiv_inl {q : ℕ} (j : Fin (q + 1)) (u : Fin 1) :
    splitIndexEquiv j (Sum.inl u) = j := by
  unfold splitIndexEquiv
  rfl

@[simp]
theorem splitIndexEquiv_inr {q : ℕ} (j : Fin (q + 1)) (k : Fin q) :
    splitIndexEquiv j (Sum.inr k) = j.succAbove k := by
  unfold splitIndexEquiv
  rfl

/-- Reconstructs a vector $y \in \mathbb{R}^{q+1}$ from its $j$-th coordinate $y_j \in \mathbb{R}$
and complementary vector $y_{-j} \in \mathbb{R}^q$ via `splitIndexEquiv j`. -/
def insertCoordJ {q : ℕ} (j : Fin (q + 1)) (y_j : ℝ) (y_neg : EuclideanSpace ℝ (Fin q)) :
    EuclideanSpace ℝ (Fin (q + 1)) :=
  WithLp.toLp 2 (fun i ↦ Sum.elim (fun _ : Fin 1 ↦ y_j) (fun k : Fin q ↦ y_neg k)
    ((splitIndexEquiv j).symm i))

@[simp]
theorem coordJ_insertCoordJ {q : ℕ} (j : Fin (q + 1)) (y_j : ℝ)
    (y_neg : EuclideanSpace ℝ (Fin q)) :
    coordJ j (insertCoordJ j y_j y_neg) = y_j := by
  unfold coordJ insertCoordJ
  have h0 : (splitIndexEquiv j).symm j = Sum.inl 0 :=
    (splitIndexEquiv j).symm_apply_eq.mpr (splitIndexEquiv_inl j 0).symm
  simp [h0]

@[simp]
theorem coordsNegJ_insertCoordJ {q : ℕ} (j : Fin (q + 1)) (y_j : ℝ)
    (y_neg : EuclideanSpace ℝ (Fin q)) :
    coordsNegJ j (insertCoordJ j y_j y_neg) = y_neg := by
  ext k
  unfold coordsNegJ insertCoordJ
  have hk : (splitIndexEquiv j).symm (j.succAbove k) = Sum.inr k :=
    (splitIndexEquiv j).symm_apply_eq.mpr (splitIndexEquiv_inr j k).symm
  simp [hk]

@[simp]
theorem insertCoordJ_coordJ_coordsNegJ {q : ℕ} (j : Fin (q + 1))
    (y : EuclideanSpace ℝ (Fin (q + 1))) :
    insertCoordJ j (coordJ j y) (coordsNegJ j y) = y := by
  ext i
  unfold insertCoordJ coordJ coordsNegJ
  cases h : (splitIndexEquiv j).symm i with
  | inl u =>
    have hi : j = i := by
      have := congr_arg (splitIndexEquiv j) h
      simpa using this.symm
    rcases hi with rfl
    simp [h]
  | inr k =>
    have hi : j.succAbove k = i := by
      have := congr_arg (splitIndexEquiv j) h
      simpa using this.symm
    rcases hi with rfl
    simp [h]

/-- Reconstructs a symmetric $(q+1)\times(q+1)$ matrix from its $(j,j)$ entry $\omega_j$, its
cross-covariance vector $\xi_j \in \mathbb{R}^q$, and its complementary symmetric $q\times q$
submatrix $S_{-j}$ via block assembly along `splitIndexEquiv j`. -/
def assembleSymmMatrix {q : ℕ} (j : Fin (q + 1)) (ω : ℝ) (ξ : EuclideanSpace ℝ (Fin q))
    (S_neg : selfAdjoint.submodule ℝ (Matrix (Fin q) (Fin q) ℝ)) :
    selfAdjoint.submodule ℝ (Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) :=
  let B : Matrix (Fin 1 ⊕ Fin q) (Fin 1 ⊕ Fin q) ℝ :=
    Matrix.fromBlocks
      (Matrix.of fun _ _ : Fin 1 ↦ ω)
      (Matrix.of fun (_ : Fin 1) (l : Fin q) ↦ ξ l)
      (Matrix.of fun (k : Fin q) (_ : Fin 1) ↦ ξ k)
      (S_neg : Matrix (Fin q) (Fin q) ℝ)
  ⟨B.submatrix (splitIndexEquiv j).symm (splitIndexEquiv j).symm, by
    have hB : B.IsHermitian := by
      ext (u | k) (v | l)
      · simp [B]
      · simp [B]
      · simp [B]
      · simp only [Matrix.conjTranspose_apply, B, Matrix.fromBlocks_apply₂₂, star_trivial]
        have hsym := selfAdjoint.isHermitian_coe S_neg
        exact (congr_fun (congr_fun hsym l) k).symm
    exact hB.submatrix (splitIndexEquiv j).symm⟩

@[simp]
theorem blockOmega_assembleSymmMatrix {q : ℕ} (j : Fin (q + 1)) (ω : ℝ)
    (ξ : EuclideanSpace ℝ (Fin q))
    (S_neg : selfAdjoint.submodule ℝ (Matrix (Fin q) (Fin q) ℝ)) :
    blockOmega j (assembleSymmMatrix j ω ξ S_neg : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) = ω := by
  unfold blockOmega assembleSymmMatrix
  have h0 : (splitIndexEquiv j).symm j = Sum.inl 0 :=
    (splitIndexEquiv j).symm_apply_eq.mpr (splitIndexEquiv_inl j 0).symm
  simp [h0]

@[simp]
theorem blockXi_assembleSymmMatrix {q : ℕ} (j : Fin (q + 1)) (ω : ℝ)
    (ξ : EuclideanSpace ℝ (Fin q))
    (S_neg : selfAdjoint.submodule ℝ (Matrix (Fin q) (Fin q) ℝ)) :
    blockXi j (assembleSymmMatrix j ω ξ S_neg : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) = ξ := by
  ext k
  unfold blockXi assembleSymmMatrix
  have h0 : (splitIndexEquiv j).symm j = Sum.inl 0 :=
    (splitIndexEquiv j).symm_apply_eq.mpr (splitIndexEquiv_inl j 0).symm
  have hk : (splitIndexEquiv j).symm (j.succAbove k) = Sum.inr k :=
    (splitIndexEquiv j).symm_apply_eq.mpr (splitIndexEquiv_inr j k).symm
  simp [h0, hk]

@[simp]
theorem blockSymmSubmatrix_assembleSymmMatrix {q : ℕ} (j : Fin (q + 1)) (ω : ℝ)
    (ξ : EuclideanSpace ℝ (Fin q))
    (S_neg : selfAdjoint.submodule ℝ (Matrix (Fin q) (Fin q) ℝ)) :
    blockSymmSubmatrix j (assembleSymmMatrix j ω ξ S_neg) = S_neg := by
  ext k l
  unfold blockSymmSubmatrix blockSubmatrix assembleSymmMatrix
  have hk : (splitIndexEquiv j).symm (j.succAbove k) = Sum.inr k :=
    (splitIndexEquiv j).symm_apply_eq.mpr (splitIndexEquiv_inr j k).symm
  have hl : (splitIndexEquiv j).symm (j.succAbove l) = Sum.inr l :=
    (splitIndexEquiv j).symm_apply_eq.mpr (splitIndexEquiv_inr j l).symm
  simp [hk, hl]

@[simp]
theorem assembleSymmMatrix_blocks {q : ℕ} (j : Fin (q + 1))
    (S : selfAdjoint.submodule ℝ (Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ)) :
    assembleSymmMatrix j (blockOmega j (S : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ))
      (blockXi j (S : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ))
      (blockSymmSubmatrix j S) = S := by
  ext r c
  have hsym := selfAdjoint.isHermitian_coe S
  unfold assembleSymmMatrix blockOmega blockXi blockSymmSubmatrix blockSubmatrix
  simp only [Matrix.submatrix_apply]
  cases hr : (splitIndexEquiv j).symm r with
  | inl u =>
    have hr_eq : j = r := by
      have := congr_arg (splitIndexEquiv j) hr; simpa using this.symm
    rcases hr_eq with rfl
    cases hc : (splitIndexEquiv j).symm c with
    | inl v =>
      have hc_eq : j = c := by
        have := congr_arg (splitIndexEquiv j) hc; simpa using this.symm
      rcases hc_eq with rfl; rfl
    | inr l =>
      have hc_eq : j.succAbove l = c := by
        have := congr_arg (splitIndexEquiv j) hc; simpa using this.symm
      rcases hc_eq with rfl
      simp only [Matrix.fromBlocks_apply₁₂, Matrix.of_apply]
      exact (congr_fun (congr_fun hsym (j.succAbove l)) j).symm
  | inr k =>
    have hr_eq : j.succAbove k = r := by
      have := congr_arg (splitIndexEquiv j) hr; simpa using this.symm
    rcases hr_eq with rfl
    cases hc : (splitIndexEquiv j).symm c with
    | inl v =>
      have hc_eq : j = c := by
        have := congr_arg (splitIndexEquiv j) hc; simpa using this.symm
      rcases hc_eq with rfl; rfl
    | inr l =>
      have hc_eq : j.succAbove l = c := by
        have := congr_arg (splitIndexEquiv j) hc; simpa using this.symm
      rcases hc_eq with rfl; rfl

/-- Inverse block reparameterization $\Phi_j^{-1} : \Theta_j \times \Theta_{-j} \to \Theta$
reconstructing $\mu_j = \alpha_j + \langle \beta_j, \mu_{-j} \rangle$, $\xi_j = \Sigma_{-j}
\beta_j$, and $\omega_j = \sigma_j + \beta_j^T \Sigma_{-j} \beta_j$ (Section 3, L116–128). -/
def blockReparamInv {q : ℕ} (j : Fin (q + 1))
    (p : RegressionParam q × MarginalParam q) : JointParam q :=
  let α := p.1.1
  let β := p.1.2.1
  let σ := p.1.2.2
  let μ_neg := p.2.1
  let S_neg := p.2.2
  let S_mat : Matrix (Fin q) (Fin q) ℝ := S_neg
  let ξ := S_mat.toEuclideanLin β
  let ω := σ + ⟪β, ξ⟫
  let μ_j := α + ⟪β, μ_neg⟫
  (insertCoordJ j μ_j μ_neg, assembleSymmMatrix j ω ξ S_neg)

theorem blockReparamInv_def {q : ℕ} (j : Fin (q + 1))
    (p : RegressionParam q × MarginalParam q) :
    blockReparamInv j p =
      (insertCoordJ j (p.1.1 + ⟪p.1.2.1, p.2.1⟫) p.2.1,
        assembleSymmMatrix j
          (p.1.2.2 + ⟪p.1.2.1, (p.2.2 : Matrix (Fin q) (Fin q) ℝ).toEuclideanLin p.1.2.1⟫)
          ((p.2.2 : Matrix (Fin q) (Fin q) ℝ).toEuclideanLin p.1.2.1) p.2.2) := by
  unfold blockReparamInv
  rfl

/-- Converting a symmetric matrix $S$ along `splitIndexEquiv j` exhibits it as `Matrix.fromBlocks`
with top-left $1 \times 1$ block $[\omega_j]$, top-right row $\xi_j^T$, bottom-left column $\xi_j$,
and bottom-right $q \times q$ block $S_{-j}$. -/
theorem submatrix_splitIndexEquiv_eq_fromBlocks {q : ℕ} (j : Fin (q + 1))
    (S : selfAdjoint.submodule ℝ (Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ)) :
    (S : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ).submatrix
        (splitIndexEquiv j) (splitIndexEquiv j) =
      Matrix.fromBlocks
        (Matrix.of fun _ _ : Fin 1 ↦ blockOmega j (S : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ))
        (Matrix.of fun (_ : Fin 1) (l : Fin q) ↦
          blockXi j (S : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) l)
        (Matrix.of fun (k : Fin q) (_ : Fin 1) ↦
          blockXi j (S : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) k)
        (blockSubmatrix j (S : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ)) := by
  ext (u | k) (v | l)
  · simp [blockOmega_apply]
  · simp only [Matrix.submatrix_apply, splitIndexEquiv_inl, splitIndexEquiv_inr,
      Matrix.fromBlocks_apply₁₂, Matrix.of_apply, blockXi_apply]
    exact congr_fun (congr_fun (selfAdjoint.isHermitian_coe S) (j.succAbove l)) j
  · simp [blockXi_apply]
  · simp [blockSubmatrix_apply]

/-- **Positive-definite characterization under Schur block reparameterization**:
a symmetric matrix $S \in \mathbb{S}^{q+1}(\mathbb{R})$ is positive definite if and only if its
principal submatrix $S_{-j}$ is positive definite and its Schur complement $\sigma_j = \omega_j -
\xi_j^T S_{-j}^{-1} \xi_j$ is strictly positive. -/
theorem posDef_iff_blockSubmatrix_and_schurScalar_pos {q : ℕ} (j : Fin (q + 1))
    (S : selfAdjoint.submodule ℝ (Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ)) :
    (S : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ).PosDef ↔
      (blockSubmatrix j (S : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ)).PosDef ∧
      0 < schurScalar j (S : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) := by
  let S_mat : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ := S
  let S_split := S_mat.submatrix (splitIndexEquiv j) (splitIndexEquiv j)
  have hiff_split : S_mat.PosDef ↔ S_split.PosDef :=
    ⟨fun h ↦ h.submatrix (splitIndexEquiv j).injective,
      fun h ↦ by
        have hback := h.submatrix (splitIndexEquiv j).symm.injective
        convert hback using 1
        ext r c
        simp [S_split]⟩
  rw [hiff_split]
  have hS₂₂_eq : S_split.submatrix Sum.inr Sum.inr = blockSubmatrix j S_mat := by
    ext k l; simp [S_split]
  have hcond_cov : ∀ (h₂₂ : (blockSubmatrix j S_mat).PosDef),
      S_split.gaussianCondCov 0 0 = schurScalar j S_mat := fun h₂₂ ↦ by
    have hcov := Matrix.gaussianCondCov_of_posDef (S := S_split) (by rwa [hS₂₂_eq])
    have h00 := congr_fun (congr_fun hcov 0) 0
    simp only [Matrix.sub_apply, Matrix.submatrix_apply, splitIndexEquiv_inl, splitIndexEquiv_inr,
      Matrix.mul_apply, hS₂₂_eq, S_split] at h00
    rw [h00, schurScalar_def, blockOmega_apply, EuclideanSpace.inner_eq_star_dotProduct]
    congr 1
    simp only [star_trivial, dotProduct, Matrix.toLpLin_apply, Matrix.mulVec, blockXi_apply]
    have hinv_sym : (blockSubmatrix j S_mat)⁻¹.IsSymm := h₂₂.inv.isHermitian
    have hinner : ∀ k : Fin q,
        ∑ l : Fin q, (blockSubmatrix j S_mat)⁻¹ k l * S_mat (j.succAbove l) j =
          ∑ l : Fin q, S_mat j (j.succAbove l) * (blockSubmatrix j S_mat)⁻¹ l k := fun k ↦
      Finset.sum_congr rfl fun l _ ↦ by
        have hl : S_mat j (j.succAbove l) = S_mat (j.succAbove l) j :=
          congr_fun (congr_fun (selfAdjoint.isHermitian_coe S) (j.succAbove l)) j
        have hinv_kl : (blockSubmatrix j S_mat)⁻¹ l k = (blockSubmatrix j S_mat)⁻¹ k l :=
          congr_fun (congr_fun hinv_sym k) l
        rw [hl, mul_comm, hinv_kl]
    simp_rw [hinner]
  constructor
  · intro hsp
    have h₂₂ : (blockSubmatrix j S_mat).PosDef := by
      rw [← hS₂₂_eq]
      exact hsp.submatrix Sum.inr_injective
    have hgc : S_split.gaussianCondCov.PosDef := hsp.gaussianCondCov
    have h00_pos : 0 < S_split.gaussianCondCov 0 0 := hgc.diag_pos (i := (0 : Fin 1))
    rw [hcond_cov h₂₂] at h00_pos
    exact ⟨h₂₂, h00_pos⟩
  · rintro ⟨h₂₂, hschur⟩
    let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ blockOmega j S_mat
    let B : Matrix (Fin 1) (Fin q) ℝ := Matrix.of fun _ l ↦ blockXi j S_mat l
    have hfb : S_split = Matrix.fromBlocks A B Bᴴ (blockSubmatrix j S_mat) := by
      have hsub := submatrix_splitIndexEquiv_eq_fromBlocks j S
      change S_mat.submatrix (splitIndexEquiv j) (splitIndexEquiv j) = _
      rw [hsub]
      ext (u | k) (v | l) <;> simp [A, B, S_mat]
    let _ : Invertible (blockSubmatrix j S_mat) := h₂₂.isUnit.invertible
    have hmat_eq : A - B * (blockSubmatrix j S_mat)⁻¹ * Bᴴ =
        (schurScalar j S_mat) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext u v
      rw [Subsingleton.elim u 0, Subsingleton.elim v 0, ← hcond_cov h₂₂]
      have hcov := Matrix.gaussianCondCov_of_posDef (S := S_split) (by rwa [hS₂₂_eq])
      have h00 := congr_fun (congr_fun hcov 0) 0
      rw [h00]
      simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
        Matrix.sub_apply, Matrix.submatrix_apply, splitIndexEquiv_inl,
        hS₂₂_eq, S_split, A, B, Matrix.of_apply]
      congr 1
      simp only [Matrix.mul_apply, Matrix.submatrix_apply, splitIndexEquiv_inl, splitIndexEquiv_inr,
        Matrix.conjTranspose_apply, star_trivial, Matrix.of_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      congr 1
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have hl : S_mat j (j.succAbove l) = S_mat (j.succAbove l) j :=
        congr_fun (congr_fun (selfAdjoint.isHermitian_coe S) (j.succAbove l)) j
      rw [hl, blockXi_apply]
    have hschur_pd : (A - B * (blockSubmatrix j S_mat)⁻¹ * Bᴴ).PosDef := by
      rw [hmat_eq]; exact Matrix.PosDef.one.smul hschur
    have hsemi : (Matrix.fromBlocks A B Bᴴ (blockSubmatrix j S_mat)).PosSemidef :=
      (Matrix.PosDef.fromBlocks₂₂ A B h₂₂).mpr hschur_pd.posSemidef
    let _ : Invertible (A - B * ⅟(blockSubmatrix j S_mat) * Bᴴ) := by
      simpa only [Matrix.invOf_eq_nonsing_inv] using hschur_pd.isUnit.invertible
    let _ : Invertible (Matrix.fromBlocks A B Bᴴ (blockSubmatrix j S_mat)) :=
      Matrix.fromBlocks₂₂Invertible A B Bᴴ (blockSubmatrix j S_mat)
    have hunit : IsUnit (Matrix.fromBlocks A B Bᴴ (blockSubmatrix j S_mat)) :=
      isUnit_of_invertible _
    rw [hfb]
    exact hsemi.posDef_iff_isUnit.mpr hunit

private lemma toEuclideanLin_mul_apply {n k : Type*} [Fintype n] [Fintype k]
    [DecidableEq n] [DecidableEq k]
    (A : Matrix n n ℝ) (B : Matrix n k ℝ) (v : EuclideanSpace ℝ k) :
    (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) := by
  ext i
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply, Finset.mul_sum,
    Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

private lemma toEuclideanLin_one_apply {n : Type*} [Fintype n] [DecidableEq n]
    (v : EuclideanSpace ℝ n) :
    (1 : Matrix n n ℝ).toEuclideanLin v = v := by
  ext i
  simp

/-- Left-inverse property `blockReparamInv j (blockReparam j θ) = θ` on matrices whose principal
submatrix $S_{-j}$ is invertible (in particular, on the positive-definite cone). -/
theorem blockReparamInv_blockReparam {q : ℕ} (j : Fin (q + 1)) (θ : JointParam q)
    (hS : (blockSubmatrix j (θ.2 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ)).PosDef) :
    blockReparamInv j (blockReparam j θ) = θ := by
  rcases θ with ⟨μ, S⟩
  let S_mat : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ := S
  let D := blockSubmatrix j S_mat
  have hD_inv : D * D⁻¹ = 1 := Matrix.mul_nonsing_inv D hS.det_pos.ne'.isUnit
  have hξ : D.toEuclideanLin (regressionSlope j S_mat) = blockXi j S_mat := by
    rw [regressionSlope_def, ← toEuclideanLin_mul_apply, hD_inv, toEuclideanLin_one_apply]
  have hω : schurScalar j S_mat + ⟪regressionSlope j S_mat, D.toEuclideanLin
      (regressionSlope j S_mat)⟫ = blockOmega j S_mat := by
    rw [hξ, schurScalar_def, real_inner_comm]
    unfold regressionSlope
    ring
  have hμ : regressionIntercept j μ S_mat + ⟪regressionSlope j S_mat, coordsNegJ j μ⟫ =
      coordJ j μ := by
    rw [regressionIntercept_def]
    ring
  rw [blockReparam_def, thetaJ_def, thetaNegJ_def, blockReparamInv_def]
  dsimp only [coe_blockSymmSubmatrix]
  change (insertCoordJ j (regressionIntercept j μ S_mat +
        ⟪regressionSlope j S_mat, coordsNegJ j μ⟫) (coordsNegJ j μ),
      assembleSymmMatrix j (schurScalar j S_mat +
        ⟪regressionSlope j S_mat, D.toEuclideanLin (regressionSlope j S_mat)⟫)
        (D.toEuclideanLin (regressionSlope j S_mat)) (blockSymmSubmatrix j S)) = (μ, S)
  rw [hμ, hω, hξ, insertCoordJ_coordJ_coordsNegJ, assembleSymmMatrix_blocks]

/-- Right-inverse property `blockReparam j (blockReparamInv j p) = p` whenever the marginal
covariance $S_{-j}$ is positive definite. -/
theorem blockReparam_blockReparamInv {q : ℕ} (j : Fin (q + 1))
    (p : RegressionParam q × MarginalParam q)
    (hS_neg : (p.2.2 : Matrix (Fin q) (Fin q) ℝ).PosDef) :
    blockReparam j (blockReparamInv j p) = p := by
  rcases p with ⟨⟨α, β, σ⟩, ⟨μ_neg, S_neg⟩⟩
  let D : Matrix (Fin q) (Fin q) ℝ := S_neg
  have hD_inv : D⁻¹ * D = 1 := Matrix.nonsing_inv_mul D hS_neg.det_pos.ne'.isUnit
  rw [blockReparamInv_def, blockReparam_def, thetaJ_def, thetaNegJ_def]
  dsimp only
  have hsub : blockSubmatrix j
      (assembleSymmMatrix j (σ + ⟪β, D.toEuclideanLin β⟫) (D.toEuclideanLin β) S_neg :
        Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) = D :=
    congr_arg Subtype.val
      (blockSymmSubmatrix_assembleSymmMatrix j (σ + ⟪β, D.toEuclideanLin β⟫)
        (D.toEuclideanLin β) S_neg)
  have hslope : regressionSlope j
      (assembleSymmMatrix j (σ + ⟪β, D.toEuclideanLin β⟫) (D.toEuclideanLin β) S_neg :
        Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) = β := by
    rw [regressionSlope_def, hsub, blockXi_assembleSymmMatrix, ← toEuclideanLin_mul_apply,
      hD_inv, toEuclideanLin_one_apply]
  have hschur : schurScalar j
      (assembleSymmMatrix j (σ + ⟪β, D.toEuclideanLin β⟫) (D.toEuclideanLin β) S_neg :
        Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) = σ := by
    rw [schurScalar_def, blockOmega_assembleSymmMatrix, blockXi_assembleSymmMatrix, hsub,
      ← toEuclideanLin_mul_apply, hD_inv, toEuclideanLin_one_apply]
    simp [real_inner_comm]
  have hint : regressionIntercept j (insertCoordJ j (α + ⟪β, μ_neg⟫) μ_neg)
      (assembleSymmMatrix j (σ + ⟪β, D.toEuclideanLin β⟫) (D.toEuclideanLin β) S_neg :
        Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) = α := by
    rw [regressionIntercept_def, coordJ_insertCoordJ, coordsNegJ_insertCoordJ, hslope]
    ring
  rw [hint, hslope, hschur, coordsNegJ_insertCoordJ, blockSymmSubmatrix_assembleSymmMatrix]

/-- `blockReparamInv j` maps $(\theta_j, \theta_{-j})$ with $\sigma_j > 0$ and $\Sigma_{-j} \succ 0$
into the positive-definite cone $\Sigma \succ 0$. -/
theorem posDef_blockReparamInv {q : ℕ} (j : Fin (q + 1))
    (p : RegressionParam q × MarginalParam q)
    (hσ : 0 < p.1.2.2) (hS_neg : (p.2.2 : Matrix (Fin q) (Fin q) ℝ).PosDef) :
    ((blockReparamInv j p).2 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ).PosDef := by
  rw [posDef_iff_blockSubmatrix_and_schurScalar_pos j]
  have hrt := blockReparam_blockReparamInv j p hS_neg
  have h1 : schurScalar j ((blockReparamInv j p).2 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) =
      p.1.2.2 := by
    have := congr_arg (fun z ↦ z.1.2.2) hrt
    simpa [blockReparam_def, thetaJ_def] using this
  have h2 : blockSubmatrix j ((blockReparamInv j p).2 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) =
      (p.2.2 : Matrix (Fin q) (Fin q) ℝ) := by
    have := congr_arg (fun z ↦ (z.2.2 : Matrix (Fin q) (Fin q) ℝ)) hrt
    simpa [blockReparam_def, thetaNegJ_def, coe_blockSymmSubmatrix] using this
  rw [h1, h2]
  exact ⟨hS_neg, hσ⟩

/-- Positive-definite joint multivariate normal parameter space $\Theta_{++} = \mathbb{R}^{q+1}
\times \mathbb{S}^{q+1}_{++}$ used for normal linear model compatibility
(Section 2.3, L73–77; Section 3, L116–121). -/
abbrev PosDefJointParam (q : ℕ) :=
  EuclideanSpace ℝ (Fin (q + 1)) ×
    {S : selfAdjoint.submodule ℝ (Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) //
      (S : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ).PosDef}

/-- Positive-variance conditional normal linear regression parameter space
$\Theta_{j,+} = \mathbb{R} \times \mathbb{R}^q \times
\{ \sigma_j \in \mathbb{R} \mid \sigma_j > 0\}$. -/
abbrev PosVarRegressionParam (q : ℕ) :=
  ℝ × EuclideanSpace ℝ (Fin q) × {σ : ℝ // 0 < σ}

/-- Univariate normal linear regression Markov kernel $y_{-j} \mapsto
\mathcal{N}(\alpha_j + \langle \beta_j, y_{-j} \rangle, \sigma_j)$ (Section 2.3, L74–76; Section 3,
L116; note Eq. 4 parameterizes the conditional residual variance directly by $\sigma_j > 0$). -/
def normalLinearRegressionKernel {q : ℕ} (θ_j : PosVarRegressionParam q) :
    Kernel (EuclideanSpace ℝ (Fin q)) ℝ where
  toFun y_neg :=
    gaussianReal (θ_j.1 + ⟪θ_j.2.1, y_neg⟫) ⟨θ_j.2.2.1, θ_j.2.2.2.le⟩
  measurable' := by
    have hm : Measurable fun y_neg : EuclideanSpace ℝ (Fin q) ↦
        (θ_j.1 + ⟪θ_j.2.1, y_neg⟫, (⟨θ_j.2.2.1, θ_j.2.2.2.le⟩ : ℝ≥0)) := by
      refine (measurable_const.add ?_).prodMk measurable_const
      exact (continuous_const.inner continuous_id).measurable
    exact measurable_gaussianReal.comp hm

@[simp]
theorem normalLinearRegressionKernel_apply {q : ℕ} (θ_j : PosVarRegressionParam q)
    (y_neg : EuclideanSpace ℝ (Fin q)) :
    normalLinearRegressionKernel θ_j y_neg =
      gaussianReal (θ_j.1 + ⟪θ_j.2.1, y_neg⟫) ⟨θ_j.2.2.1, θ_j.2.2.2.le⟩ := by
  unfold normalLinearRegressionKernel
  rfl

instance instIsMarkovKernelNormalLinearRegression {q : ℕ} (θ_j : PosVarRegressionParam q) :
    IsMarkovKernel (normalLinearRegressionKernel θ_j) where
  isProbabilityMeasure y_neg := by
    rw [normalLinearRegressionKernel_apply]
    exact ProbabilityTheory.instIsProbabilityMeasureGaussianReal _ _

/-- Surjective parameter map $t_j : \Theta_{++} \to \Theta_{j,+}$ sending $(\mu, \Sigma)$ to its
conditional normal linear regression parameters $(\alpha_j, \beta_j, \sigma_j)$ (Section 2.3, L77;
Section 3, Eq. 4). -/
def posDefThetaJ {q : ℕ} (j : Fin (q + 1)) (θ : PosDefJointParam q) : PosVarRegressionParam q :=
  (regressionIntercept j θ.1 (θ.2.1 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ),
    regressionSlope j (θ.2.1 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ),
    ⟨schurScalar j (θ.2.1 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ),
      ((posDef_iff_blockSubmatrix_and_schurScalar_pos j θ.2.1).mp θ.2.2).2⟩)

/-- Every `posDefThetaJ j` is surjective onto `PosVarRegressionParam q`, witnessed by pairing any
$(\alpha_j, \beta_j, \sigma_j)$ with the standard marginal parameters $(0, I_q)$. -/
theorem surjective_posDefThetaJ {q : ℕ} (j : Fin (q + 1)) :
    Function.Surjective (posDefThetaJ (q := q) j) := by
  intro ⟨α, β, ⟨σ, hσ⟩⟩
  let I_q : selfAdjoint.submodule ℝ (Matrix (Fin q) (Fin q) ℝ) :=
    ⟨1, Matrix.isHermitian_iff_isSelfAdjoint.mp Matrix.isHermitian_one⟩
  have hI_pos : (I_q : Matrix (Fin q) (Fin q) ℝ).PosDef := Matrix.PosDef.one
  let p : RegressionParam q × MarginalParam q := ((α, β, σ), (0, I_q))
  let θ_raw := blockReparamInv j p
  have hpos : (θ_raw.2 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ).PosDef :=
    posDef_blockReparamInv j p hσ hI_pos
  refine ⟨(θ_raw.1, ⟨θ_raw.2, hpos⟩), ?_⟩
  have hrt := blockReparam_blockReparamInv j p hI_pos
  have h1 := congr_arg Prod.fst hrt
  simp only [blockReparam_def, thetaJ_def, p] at h1
  rcases Prod.mk.inj h1 with ⟨hα, hβσ⟩
  rcases Prod.mk.inj hβσ with ⟨hβ, hσ_eq⟩
  unfold posDefThetaJ
  dsimp only
  refine Prod.ext hα (Prod.ext hβ ?_)
  exact Subtype.ext hσ_eq

private lemma multivariateGaussian_fin_one_eq_gaussianReal (m : EuclideanSpace ℝ (Fin 1))
    {S : Matrix (Fin 1) (Fin 1) ℝ} (hS : 0 < S 0 0) :
    (multivariateGaussian m S).map (fun u : EuclideanSpace ℝ (Fin 1) ↦ u 0) =
      gaussianReal (m 0) ⟨S 0 0, hS.le⟩ := by
  let s := √(S 0 0)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hS
  have hs_sq : s ^ 2 = S 0 0 := Real.sq_sqrt hS.le
  have hS_eq : S = s ^ 2 • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simp [hs_sq]
  have hgauss : multivariateGaussian m S =
      (multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)).map (fun z ↦ m + s • z) := by
    have := (map_add_smul_multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1))
      Matrix.PosDef.one.posSemidef m s).symm
    simpa [hS_eq] using this
  have hmap_pi : (multivariateGaussian m S).map (fun u : EuclideanSpace ℝ (Fin 1) ↦ u 0) =
      ((Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1).map (fun f : Fin 1 → ℝ ↦ f 0)).map
        (fun z : ℝ ↦ m 0 + s * z) := by
    have haff_meas : Measurable fun z : ℝ ↦ m 0 + s * z :=
      measurable_const.add (measurable_const.mul measurable_id)
    have hcomp1 : (Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1).map
          (fun f : Fin 1 → ℝ ↦ m 0 + s * f 0) =
        ((Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1).map (fun f : Fin 1 → ℝ ↦ f 0)).map
          (fun z : ℝ ↦ m 0 + s * z) :=
      (Measure.map_map haff_meas (measurable_pi_apply 0)).symm
    have hshift_meas : Measurable fun z : EuclideanSpace ℝ (Fin 1) ↦ m + s • z :=
      measurable_const.add (measurable_id.const_smul s)
    have heval_meas : Measurable fun u : EuclideanSpace ℝ (Fin 1) ↦ u 0 :=
      (measurable_pi_apply 0).comp (WithLp.measurable_ofLp 2 _)
    rw [← hcomp1, hgauss, multivariateGaussian_one_eq_map_pi,
      Measure.map_map heval_meas hshift_meas,
      Measure.map_map (heval_meas.comp hshift_meas) (WithLp.measurable_toLp 2 _)]
    congr 1
  rw [hmap_pi]
  have heval : (Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1).map (fun f : Fin 1 → ℝ ↦ f 0) =
      gaussianReal 0 1 := by
    simpa using (MeasureTheory.measurePreserving_eval (fun _ : Fin 1 ↦ gaussianReal 0 1) 0).map_eq
  rw [heval, gaussianReal_map_const_add_const_mul]
  congr 1
  · ring
  · exact Subtype.ext (by simp [hs_sq])

/-- **Compatibility of normal linear regression models with the multivariate normal distribution**
(Section 2.3, L73–77; Section 3, L85, L116–121): the family of $p = q + 1$ normal linear conditional
models $Y_j \mid Y_{-j} \sim \mathcal{N}(\alpha_j + \langle \beta_j, Y_{-j} \rangle, \sigma_j)$ is
compatible in the sense of Liu et al. (2014) (`AreCompatibleConditionals`), witnessed by the
positive-definite multivariate normal family $\mathcal{N}(\mu, \Sigma)$ and the surjective Schur
parameter maps `posDefThetaJ j`. -/
theorem compatible_normalLinearConditionals (q : ℕ) :
    AreCompatibleConditionals (q := q) (fun _ ↦ normalLinearRegressionKernel) := by
  rw [areCompatibleConditionals_iff]
  refine ⟨PosDefJointParam q,
    fun θ ↦ multivariateGaussian θ.1 (θ.2.1 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ),
    fun θ ↦ inferInstance,
    posDefThetaJ,
    surjective_posDefThetaJ,
    ?_⟩
  intro j θ
  let μ := θ.1
  let S := θ.2.1
  let S_mat : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ := S
  have hS : S_mat.PosDef := θ.2.2
  let X_split : EuclideanSpace ℝ (Fin (q + 1)) → EuclideanSpace ℝ (Fin 1 ⊕ Fin q) :=
    fun y ↦ WithLp.toLp 2 (fun idx ↦ y (splitIndexEquiv j idx))
  have hX_split_meas : Measurable X_split := by
    refine (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun idx ↦ ?_)
    exact (measurable_pi_apply (splitIndexEquiv j idx)).comp (WithLp.measurable_ofLp 2 _)
  let μ_split : EuclideanSpace ℝ (Fin 1 ⊕ Fin q) :=
    WithLp.toLp 2 (fun idx ↦ μ (splitIndexEquiv j idx))
  let S_split : Matrix (Fin 1 ⊕ Fin q) (Fin 1 ⊕ Fin q) ℝ :=
    S_mat.submatrix (splitIndexEquiv j) (splitIndexEquiv j)
  have hS_split : S_split.PosDef := hS.submatrix (splitIndexEquiv j).injective
  have hX_split_map : (multivariateGaussian μ S_mat).map X_split =
      multivariateGaussian μ_split S_split :=
    map_comp_multivariateGaussian μ hS.posSemidef (splitIndexEquiv j)
  have hcomp_split := EuclideanSpace.map_snd_fst_multivariateGaussian μ_split hS_split.posSemidef
  have hmap_pair : (multivariateGaussian μ S_mat).map (fun y ↦ (coordsNegJ j y, coordJ j y)) =
      ((multivariateGaussian μ S_mat).map (coordsNegJ j)) ⊗ₘ
        normalLinearRegressionKernel (posDefThetaJ j θ) := by
    let eval0 : EuclideanSpace ℝ (Fin 1) → ℝ := fun u ↦ u 0
    have heval0 : Measurable eval0 := (measurable_pi_apply 0).comp (WithLp.measurable_ofLp 2 _)
    let proj0 : EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin 1) →
        EuclideanSpace ℝ (Fin q) × ℝ := fun p ↦ (p.1, eval0 p.2)
    have hproj0 : Measurable proj0 := measurable_fst.prodMk (heval0.comp measurable_snd)
    let swapBlk : EuclideanSpace ℝ (Fin 1 ⊕ Fin q) →
        EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin 1) :=
      fun x ↦ ((EuclideanSpace.sumEquivProd x).2, (EuclideanSpace.sumEquivProd x).1)
    have hswapBlk : Measurable swapBlk := by fun_prop
    have hpair_eq : (fun y ↦ (coordsNegJ j y, coordJ j y)) = proj0 ∘ (swapBlk ∘ X_split) := by
      funext y; rfl
    have hmarg_eq : (multivariateGaussian μ S_mat).map (coordsNegJ j) =
        multivariateGaussian (EuclideanSpace.sumEquivProd μ_split).2
          (S_split.submatrix Sum.inr Sum.inr) := by
      have h1 : coordsNegJ j = (fun x ↦ (EuclideanSpace.sumEquivProd x).2) ∘ X_split := by
        funext y; ext k; rfl
      rw [h1, ← Measure.map_map (by fun_prop) hX_split_meas, hX_split_map]
      have hfst := congr_arg Measure.fst hcomp_split
      rw [Measure.fst_compProd] at hfst
      rw [Measure.fst, Measure.map_map measurable_fst hswapBlk] at hfst
      exact hfst
    have hmap_comp : (multivariateGaussian μ S_mat).map (proj0 ∘ (swapBlk ∘ X_split)) =
        (((multivariateGaussian μ S_mat).map X_split).map swapBlk).map proj0 := by
      rw [Measure.map_map hswapBlk hX_split_meas,
        Measure.map_map hproj0 (hswapBlk.comp hX_split_meas)]
    rw [hpair_eq, hmap_comp, hX_split_map, hcomp_split, hmarg_eq]
    ext A hA
    rw [Measure.map_apply hproj0 hA, Measure.compProd_apply (hproj0 hA), Measure.compProd_apply hA]
    refine lintegral_congr fun y_neg ↦ ?_
    have hpre : Prod.mk y_neg ⁻¹' (proj0 ⁻¹' A) = eval0 ⁻¹' (Prod.mk y_neg ⁻¹' A) := rfl
    rw [hpre, ← Measure.map_apply heval0 (measurable_prodMk_left hA),
      EuclideanSpace.gaussianCondKernel_apply]
    have hS₂₂ : (S_split.submatrix Sum.inr Sum.inr).PosDef :=
      hS_split.submatrix Sum.inr_injective
    have hgc_pos : 0 < S_split.gaussianCondCov 0 0 :=
      hS_split.gaussianCondCov.diag_pos (i := (0 : Fin 1))
    rw [multivariateGaussian_fin_one_eq_gaussianReal _ hgc_pos,
      normalLinearRegressionKernel_apply]
    have hmean : (μ_split.gaussianCondMean S_split y_neg) 0 =
        (posDefThetaJ j θ).1 + ⟪(posDefThetaJ j θ).2.1, y_neg⟫ := by
      rw [EuclideanSpace.gaussianCondMean_of_posDef μ_split hS₂₂ y_neg]
      simp only [posDefThetaJ, regressionIntercept_def, coordJ_apply, regressionSlope_def]
      have hm1 : (EuclideanSpace.sumEquivProd μ_split).1 0 = μ j := by
        simp [μ_split]
      have hm2 : (EuclideanSpace.sumEquivProd μ_split).2 = coordsNegJ j μ := by
        ext k; simp [μ_split]
      have hS₂₂_eq : S_split.submatrix Sum.inr Sum.inr = blockSubmatrix j S_mat := by
        ext k l; simp [S_split]
      have hlin : ((S_split.submatrix Sum.inl Sum.inr *
            (S_split.submatrix Sum.inr Sum.inr)⁻¹).toEuclideanLin
            (y_neg - (EuclideanSpace.sumEquivProd μ_split).2)) 0 =
          ⟪(blockSubmatrix j S_mat)⁻¹.toEuclideanLin (blockXi j S_mat),
            y_neg - coordsNegJ j μ⟫ := by
        rw [hm2, hS₂₂_eq, EuclideanSpace.inner_eq_star_dotProduct]
        simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, star_trivial,
          Matrix.mul_apply, Matrix.submatrix_apply, splitIndexEquiv_inl, splitIndexEquiv_inr,
          blockXi_apply, S_split]
        have hinv_sym : (blockSubmatrix j S_mat)⁻¹.IsSymm := hS₂₂.inv.isHermitian
        have hinner : ∀ k : Fin q,
            ∑ l : Fin q, (blockSubmatrix j S_mat)⁻¹ k l * S_mat (j.succAbove l) j =
              ∑ l : Fin q, S_mat j (j.succAbove l) * (blockSubmatrix j S_mat)⁻¹ l k := fun k ↦
          Finset.sum_congr rfl fun l _ ↦ by
            have hl : S_mat j (j.succAbove l) = S_mat (j.succAbove l) j :=
              congr_fun (congr_fun (selfAdjoint.isHermitian_coe S) (j.succAbove l)) j
            have hinv_kl : (blockSubmatrix j S_mat)⁻¹ l k = (blockSubmatrix j S_mat)⁻¹ k l :=
              congr_fun (congr_fun hinv_sym k) l
            rw [hl, mul_comm, hinv_kl]
        simp_rw [hinner]
        exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
      change (EuclideanSpace.sumEquivProd μ_split).1 0 +
          ((S_split.submatrix Sum.inl Sum.inr *
            (S_split.submatrix Sum.inr Sum.inr)⁻¹).toEuclideanLin
            (y_neg - (EuclideanSpace.sumEquivProd μ_split).2)) 0 = _
      rw [hm1, hlin, inner_sub_right]
      ring
    have hvar : S_split.gaussianCondCov 0 0 = (posDefThetaJ j θ).2.2.1 := by
      rw [Matrix.gaussianCondCov_of_posDef hS₂₂]
      simp only [posDefThetaJ, schurScalar_def, blockOmega_apply, Matrix.sub_apply,
        Matrix.submatrix_apply, splitIndexEquiv_inl, splitIndexEquiv_inr, Matrix.mul_apply, S_split]
      congr 1
      have hS₂₂_eq : S_split.submatrix Sum.inr Sum.inr = blockSubmatrix j S_mat := by
        ext k l; simp [S_split]
      rw [hS₂₂_eq, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, dotProduct, Matrix.toLpLin_apply, Matrix.mulVec, blockXi_apply]
      have hinv_sym : (blockSubmatrix j S_mat)⁻¹.IsSymm := hS₂₂.inv.isHermitian
      have hinner : ∀ k : Fin q,
          ∑ l : Fin q, S_mat j (j.succAbove l) * (blockSubmatrix j S_mat)⁻¹ l k =
            ∑ l : Fin q, (blockSubmatrix j S_mat)⁻¹ k l * S_mat (j.succAbove l) j := fun k ↦
        Finset.sum_congr rfl fun l _ ↦ by
          have hl : S_mat j (j.succAbove l) = S_mat (j.succAbove l) j :=
            congr_fun (congr_fun (selfAdjoint.isHermitian_coe S) (j.succAbove l)) j
          have hinv_kl : (blockSubmatrix j S_mat)⁻¹ l k = (blockSubmatrix j S_mat)⁻¹ k l :=
            congr_fun (congr_fun hinv_sym k) l
          rw [hl, mul_comm, hinv_kl]
      simp_rw [hinner]
      rfl
    have hvar_nn : (⟨S_split.gaussianCondCov 0 0, hgc_pos.le⟩ : ℝ≥0) =
        ⟨(posDefThetaJ j θ).2.2.1, (posDefThetaJ j θ).2.2.2.le⟩ :=
      Subtype.ext hvar
    rw [hmean, hvar_nn]
  exact condDistrib_ae_eq_of_measure_eq_compProd
    (measurable_coordsNegJ j).aemeasurable (measurable_coordJ j).aemeasurable hmap_pair

end BlockReparameterization

end Papers.arxiv_2208_12930
