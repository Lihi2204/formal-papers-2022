module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erhan Bayraktar, Ibrahim Ekren, Xin Zhang,
   "A smooth variational principle on Wasserstein space", arXiv:2209.15028,
   https://arxiv.org/abs/2209.15028, DOI: https://doi.org/10.1090/proc/16466. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_15028.Defs
public import TauCeti.Probability.Quantile

import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Convolution
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Rearrangement
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Quantile.Map

/-!
# Quantile Optimal Transport Map and Lions Derivative Second-Moment Bound

This module defines the one-dimensional monotone quantile transport map $T^\sigma_\theta$ between
projected Gaussian-convolved measures $(\mu^\sigma)_\theta$ and $(\nu^\sigma)_\theta$, proves
that $T^\sigma_\theta$ realizes $W_2(\mu^\sigma_\theta, \nu^\sigma_\theta)^2$, defines the
directional and spherical-average Lions derivative fields
$D_\mu (W_2(\mu^\sigma_\theta, \nu^\sigma_\theta)^2)$ and $D_\mu SW_2^\sigma(\mu, \nu)^2$, and
establishes the quadratic $L^2(\mu)$ moment estimate.

## Main declarations

- `Papers.arxiv_2209_15028.quantileTransportMap1D`,
  `Papers.arxiv_2209_15028.quantileTransportMap`: one-dimensional monotone quantile transport map
  $T^\sigma_\theta(x) = F_{\nu^\sigma_\theta}^{-1}(F_{\mu^\sigma_\theta}(x))$.
- `Papers.arxiv_2209_15028.wassersteinSq_projMeasure_eq_integral_quantileTransportMap`:
  realization of $W_2(\mu^\sigma_\theta, \nu^\sigma_\theta)^2$ by $T^\sigma_\theta$.
- `Papers.arxiv_2209_15028.lDerivProjWassersteinSq`,
  `Papers.arxiv_2209_15028.lDerivRegSlicedWassersteinSq`: directional and spherical-average
  Lions derivative vector fields.
- `Papers.arxiv_2209_15028.integral_norm_sq_lDerivProjWassersteinSq_le`,
  `Papers.arxiv_2209_15028.integral_norm_sq_lDerivRegSlicedWassersteinSq_le`,
  `Papers.arxiv_2209_15028.exists_const_integral_norm_sq_lDerivRegSlicedWassersteinSq_le`:
  quadratic $L^2(\mu)$ moment estimates for $D_\mu SW_2^\sigma(\mu, \nu)^2$.

## Source correspondence

- `main.tex` (`arXiv:2209.15028`, Section 2):
  - Display at line 286: `quantileTransportMap1D`, `quantileTransportMap`.
  - Display at line 288: `wassersteinSq_projMeasure_eq_integral_quantileTransportMap`.
  - , , :
    `lDerivProjWassersteinSq`, `lDerivRegSlicedWassersteinSq`,
    `integral_norm_sq_lDerivRegSlicedWassersteinSq_le`,
    `exists_const_integral_norm_sq_lDerivRegSlicedWassersteinSq_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace BoundedContinuousFunction

namespace Papers.arxiv_2209_15028

private abbrev UnitSphere (k : ℕ) := Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1

private abbrev projW2 {k : ℕ} (θ : UnitSphere k) (ρ : P2 k) : TauCeti.WassersteinSpace 2 ℝ :=
  projMeasure θ.1 ρ

private abbrev projConvMeas {k : ℕ} (σ : ℝ) (θ : UnitSphere k) (μ : P2 k) : Measure ℝ :=
  ((projW2 θ (gaussianConv σ μ) : ProbabilityMeasure ℝ) : Measure ℝ)

private abbrev gauss1D (σ : ℝ) : Measure ℝ :=
  gaussianReal 0 (Real.toNNReal (σ ^ 2))

/-! ### Section 1: One-Dimensional Quantile Optimal Transport Map -/

/-- One-dimensional monotone quantile transport map $T_{\mu_1 \to \nu_1}(x) =
F_{\nu_1}^{-1}(F_{\mu_1}(x))$ pushing $\mu_1$ to $\nu_1$. -/
def quantileTransportMap1D (μ₁ ν₁ : Measure ℝ) (x : ℝ) : ℝ :=
  ν₁.quantile (cdf μ₁ x)

/-- Definitional equation for `quantileTransportMap1D`. -/
theorem quantileTransportMap1D_def (μ₁ ν₁ : Measure ℝ) (x : ℝ) :
    quantileTransportMap1D μ₁ ν₁ x = ν₁.quantile (cdf μ₁ x) := by
  unfold quantileTransportMap1D; rfl

/-- `quantileTransportMap1D μ₁ ν₁` is measurable. -/
@[fun_prop]
theorem measurable_quantileTransportMap1D (μ₁ ν₁ : Measure ℝ) :
    Measurable (quantileTransportMap1D μ₁ ν₁) := by
  have hcomp : quantileTransportMap1D μ₁ ν₁ = ν₁.quantile ∘ cdf μ₁ :=
    funext (quantileTransportMap1D_def μ₁ ν₁)
  rw [hcomp]; exact (Measure.measurable_quantile ν₁).comp (cdf μ₁).mono.measurable

/-- One-dimensional quantile optimal transport map
$T^\sigma_\theta(x) = F_{\nu^\sigma_\theta}^{-1}(F_{\mu^\sigma_\theta}(x))$
between the projected Gaussian-convolved measures $(\mu^\sigma)_\theta$ and
$(\nu^\sigma)_\theta$. -/
def quantileTransportMap {k : ℕ} (σ : ℝ)
    (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1) (μ ν : P2 k) (x : ℝ) : ℝ :=
  quantileTransportMap1D (projConvMeas σ θ μ) (projConvMeas σ θ ν) x

/-- Definitional equation for `quantileTransportMap`. -/
theorem quantileTransportMap_def {k : ℕ} (σ : ℝ)
    (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1) (μ ν : P2 k) (x : ℝ) :
    quantileTransportMap σ θ μ ν x =
      quantileTransportMap1D
        ((projMeasure (θ : EuclideanSpace ℝ (Fin k)) (gaussianConv σ μ) :
          ProbabilityMeasure ℝ) : Measure ℝ)
        ((projMeasure (θ : EuclideanSpace ℝ (Fin k)) (gaussianConv σ ν) :
          ProbabilityMeasure ℝ) : Measure ℝ) x := by
  unfold quantileTransportMap; rfl

/-- `quantileTransportMap σ θ μ ν` is measurable. -/
@[fun_prop]
theorem measurable_quantileTransportMap {k : ℕ} (σ : ℝ)
    (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1) (μ ν : P2 k) :
    Measurable (quantileTransportMap σ θ μ ν) := by
  unfold quantileTransportMap; exact measurable_quantileTransportMap1D _ _

/-- When `μ₁` has a continuous CDF, `quantileTransportMap1D μ₁ ν₁` pushes `μ₁` forward to
`ν₁`. -/
theorem map_quantileTransportMap1D_eq {μ₁ ν₁ : Measure ℝ}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure ν₁]
    (hcont : Continuous (cdf μ₁)) :
    μ₁.map (quantileTransportMap1D μ₁ ν₁) = ν₁ := by
  have hatom : NullSingletonClass μ₁ :=
    ⟨fun x ↦ (Measure.continuousAt_cdf_iff μ₁ x).1 hcont.continuousAt⟩
  have hcomp : quantileTransportMap1D μ₁ ν₁ = ν₁.quantile ∘ cdf μ₁ :=
    funext (quantileTransportMap1D_def μ₁ ν₁)
  rw [hcomp, ← Measure.map_map (Measure.measurable_quantile ν₁) (cdf μ₁).mono.measurable,
    Measure.cdf_map_eq_volume_restrict μ₁, ← restrict_Ioo_eq_restrict_Icc,
    Measure.map_quantile_volume_Ioo ν₁]

private lemma isOptimalCoupling_quantileCoupling_two (m₁ m₂ : Measure ℝ)
    [IsProbabilityMeasure m₁] [IsProbabilityMeasure m₂] :
    TauCeti.IsOptimalCoupling (fun z : ℝ × ℝ ↦ edist z.1 z.2 ^ (2 : ℝ))
      (m₁.quantileCoupling m₂) m₁ m₂ := by
  simpa using Measure.isOptimalCoupling_quantileCoupling m₁ m₂ (p := 2) one_le_two

/-- Half-squared $2$-Wasserstein distance in one dimension equals the transport cost of
`quantileTransportMap1D` whenever the source CDF is continuous. -/
theorem wassersteinSq_1D_eq_integral_quantileTransportMap1D
    (μ₁ ν₁ : TauCeti.WassersteinSpace 2 ℝ)
    (hcont : Continuous (cdf ((μ₁ : ProbabilityMeasure ℝ) : Measure ℝ))) :
    (1 / 2 : ℝ) * dist μ₁ ν₁ ^ 2 = ∫ x, (1 / 2 : ℝ) *
        |x - quantileTransportMap1D ((μ₁ : ProbabilityMeasure ℝ) : Measure ℝ)
          ((ν₁ : ProbabilityMeasure ℝ) : Measure ℝ) x| ^ 2
        ∂((μ₁ : ProbabilityMeasure ℝ) : Measure ℝ) := by
  let m₁ : Measure ℝ := ((μ₁ : ProbabilityMeasure ℝ) : Measure ℝ)
  let m₂ : Measure ℝ := ((ν₁ : ProbabilityMeasure ℝ) : Measure ℝ)
  have hopt := isOptimalCoupling_quantileCoupling_two m₁ m₂
  have hdist_sq : dist μ₁ ν₁ ^ 2 = ∫ t in Ioo (0 : ℝ) 1, |m₁.quantile t - m₂.quantile t| ^ 2 := by
    rw [TauCeti.WassersteinSpace.dist_sq_eq_integral hopt, Measure.quantileCoupling_def,
      integral_map (by fun_prop : Measurable fun t : ℝ ↦
        (m₁.quantile t, m₂.quantile t)).aemeasurable
        (by fun_prop : Measurable fun z : ℝ × ℝ ↦ ‖z.1 - z.2‖ ^ 2).aestronglyMeasurable]
    exact setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by simp [Real.norm_eq_abs, sq_abs]
  let f_tr : ℝ → ℝ := fun x ↦ |x - quantileTransportMap1D m₁ m₂ x| ^ 2
  have hmeas_f : Measurable f_tr := (continuous_abs.measurable.comp
    (measurable_id.sub (measurable_quantileTransportMap1D m₁ m₂))).pow_const 2
  have h_map_int : ∫ x, f_tr x ∂m₁ = ∫ t in Ioo (0 : ℝ) 1, |m₁.quantile t - m₂.quantile t| ^ 2 := by
    calc ∫ x, f_tr x ∂m₁ = ∫ x, f_tr x ∂((volume.restrict (Ioo (0 : ℝ) 1)).map m₁.quantile) :=
          congrArg (integral · f_tr) (Measure.map_quantile_volume_Ioo m₁).symm
      _ = ∫ t in Ioo (0 : ℝ) 1, f_tr (m₁.quantile t) :=
          integral_map (Measure.measurable_quantile m₁).aemeasurable hmeas_f.aestronglyMeasurable
      _ = _ := setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by
          dsimp only [f_tr]
          rw [quantileTransportMap1D_def, Measure.cdf_quantile m₁ hcont ht.1 ht.2]
  change (1 / 2 : ℝ) * dist μ₁ ν₁ ^ 2 = ∫ x, (1 / 2 : ℝ) * f_tr x ∂m₁
  rw [integral_const_mul, hdist_sq, h_map_int]

/-- For every $\sigma \ge 0$ and $\theta \in \mathcal{S}^{k-1}$, the projected Gaussian-convolved
measure $(\mu^\sigma)_\theta$ equals $\mu_\theta * \mathcal{N}(0, \sigma^2)$. -/
theorem toMeasure_projMeasure_gaussianConv_of_nonneg {k : ℕ} {σ : ℝ} (hσ : 0 ≤ σ)
    (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1) (μ : P2 k) :
    ((projMeasure (θ : EuclideanSpace ℝ (Fin k)) (gaussianConv σ μ) :
      ProbabilityMeasure ℝ) : Measure ℝ) =
      ((projMeasure (θ : EuclideanSpace ℝ (Fin k)) μ : ProbabilityMeasure ℝ) : Measure ℝ) ∗
        gaussianReal 0 (Real.toNNReal (σ ^ 2)) := by
  rcases eq_or_lt_of_le hσ with rfl | hpos
  · simp [gaussianConv_zero]
  · exact toMeasure_projMeasure_gaussianConv hpos θ μ

/-- For $\sigma > 0$, $(\mu^\sigma)_\theta$ is atomless (`NullSingletonClass`). -/
theorem nullSingletonClass_projMeasure_gaussianConv {k : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1) (μ : P2 k) :
    NullSingletonClass
      ((projMeasure (θ : EuclideanSpace ℝ (Fin k)) (gaussianConv σ μ) :
        ProbabilityMeasure ℝ) : Measure ℝ) := by
  rw [toMeasure_projMeasure_gaussianConv hσ θ μ]
  have hv : Real.toNNReal (σ ^ 2) ≠ 0 := by rw [ne_eq, Real.toNNReal_eq_zero, not_le]; positivity
  have hG := nullSingletonClass_gaussianReal (μ := 0) hv; refine ⟨fun c ↦ ?_⟩
  rw [Measure.conv, Measure.map_apply measurable_add (measurableSet_singleton c),
    Measure.prod_apply ((measurableSet_singleton c).preimage measurable_add)]
  refine lintegral_eq_zero_of_ae_eq_zero (.of_forall fun x ↦ ?_)
  have hpre : Prod.mk x ⁻¹' ((fun z : ℝ × ℝ ↦ z.1 + z.2) ⁻¹' ({c} : Set ℝ)) = {c - x} := by
    ext y; simp only [mem_preimage, mem_singleton_iff]; constructor <;> intro h <;> linarith
  simp [hpre, hG.measure_singleton]

/-- For $\sigma > 0$, the cumulative distribution function of $(\mu^\sigma)_\theta$ is
continuous and strictly increasing on $\mathbb{R}$. -/
theorem continuous_and_strictMono_cdf_projMeasure_gaussianConv {k : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1) (μ : P2 k) :
    Continuous (cdf
      ((projMeasure (θ : EuclideanSpace ℝ (Fin k)) (gaussianConv σ μ) :
        ProbabilityMeasure ℝ) : Measure ℝ)) ∧
    StrictMono (cdf ((projMeasure (θ : EuclideanSpace ℝ (Fin k)) (gaussianConv σ μ) :
        ProbabilityMeasure ℝ) : Measure ℝ)) := by
  have hatom := nullSingletonClass_projMeasure_gaussianConv hσ θ μ
  refine ⟨Measure.continuous_cdf_of_noAtoms _, ?_⟩; rw [toMeasure_projMeasure_gaussianConv hσ θ μ]
  set mθ : Measure ℝ := ((projW2 θ μ : ProbabilityMeasure ℝ) : Measure ℝ)
  have _ : IsProbabilityMeasure mθ := (projW2 θ μ : ProbabilityMeasure ℝ).2
  set v : ℝ≥0 := Real.toNNReal (σ ^ 2)
  have hv : v ≠ 0 := by rw [ne_eq, Real.toNNReal_eq_zero, not_le]; positivity
  intro x₁ x₂ hx
  rw [Measure.cdf_conv mθ (gaussianReal 0 v) x₁, Measure.cdf_conv mθ (gaussianReal 0 v) x₂]
  have hint (x : ℝ) : Integrable (fun y ↦ cdf (gaussianReal 0 v) (x - y)) mθ :=
    Integrable.of_bound ((cdf (gaussianReal 0 v)).mono.measurable.comp
      (measurable_const.sub measurable_id)).aestronglyMeasurable 1 (.of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (cdf_nonneg _ _)]; exact cdf_le_one _ _)
  rw [← sub_pos, ← integral_sub (hint x₂) (hint x₁)]
  have hpos_ae (y : ℝ) : 0 < cdf (gaussianReal 0 v) (x₂ - y) - cdf (gaussianReal 0 v) (x₁ - y) :=
    sub_pos.mpr (TauCeti.Probability.strictMono_cdf_gaussianReal 0 hv (by linarith))
  refine (integral_pos_iff_support_of_nonneg_ae
    (.of_forall fun y ↦ (hpos_ae y).le) ((hint x₂).sub (hint x₁))).mpr ?_
  have hsupp : Function.support (fun y ↦ cdf (gaussianReal 0 v) (x₂ - y) -
      cdf (gaussianReal 0 v) (x₁ - y)) = Set.univ := by
    ext y; simp only [Function.mem_support, ne_eq, Set.mem_univ, iff_true]; exact (hpos_ae y).ne'
  rw [hsupp, measure_univ]; exact zero_lt_one

/-- For $\sigma > 0$, the one-dimensional half-squared Wasserstein distance
$W_2(\mu^\sigma_\theta, \nu^\sigma_\theta)^2$ is realized by the quantile transport map
$T^\sigma_\theta$. -/
theorem wassersteinSq_projMeasure_eq_integral_quantileTransportMap {k : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1) (μ ν : P2 k) :
    (1 / 2 : ℝ) * dist (projMeasure (θ : EuclideanSpace ℝ (Fin k)) (gaussianConv σ μ))
        (projMeasure (θ : EuclideanSpace ℝ (Fin k)) (gaussianConv σ ν)) ^ 2 =
      ∫ x, (1 / 2 : ℝ) * |x - quantileTransportMap σ θ μ ν x| ^ 2
        ∂((projMeasure (θ : EuclideanSpace ℝ (Fin k)) (gaussianConv σ μ) :
          ProbabilityMeasure ℝ) : Measure ℝ) := by
  unfold quantileTransportMap; exact wassersteinSq_1D_eq_integral_quantileTransportMap1D _ _
    (continuous_and_strictMono_cdf_projMeasure_gaussianConv hσ θ μ).1

/-! ### Section 2: Lions Derivative Definitions and Second-Moment Bound -/

/-- Directional Lions derivative $D_\mu(W_2(\mu^\sigma_\theta, \nu^\sigma_\theta)^2)(x) =
\theta (\theta^\top x - \mathbb{E}[T^\sigma_\theta(\theta^\top (x + N_\sigma))])$
for a fixed direction $\theta \in \mathcal{S}^{k-1}$. -/
def lDerivProjWassersteinSq {k : ℕ} (σ : ℝ)
    (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1) (μ ν : P2 k)
    (x : EuclideanSpace ℝ (Fin k)) : EuclideanSpace ℝ (Fin k) :=
  if 0 < σ then
    (projMap (θ : EuclideanSpace ℝ (Fin k)) x -
      ∫ y, quantileTransportMap σ θ μ ν (projMap (θ : EuclideanSpace ℝ (Fin k)) x + y)
        ∂gaussianReal 0 (Real.toNNReal (σ ^ 2))) •
      (θ : EuclideanSpace ℝ (Fin k))
  else
    (projMap (θ : EuclideanSpace ℝ (Fin k)) x -
      quantileTransportMap σ θ μ ν (projMap (θ : EuclideanSpace ℝ (Fin k)) x)) •
      (θ : EuclideanSpace ℝ (Fin k))

/-- For every $\sigma \ge 0$, `lDerivProjWassersteinSq` agrees with the Gaussian integral
formula against `gaussianReal 0 (Real.toNNReal (σ ^ 2))`. -/
theorem lDerivProjWassersteinSq_eq_integral {k : ℕ} {σ : ℝ} (hσ : 0 ≤ σ)
    (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1) (μ ν : P2 k)
    (x : EuclideanSpace ℝ (Fin k)) :
    lDerivProjWassersteinSq σ θ μ ν x =
      (projMap (θ : EuclideanSpace ℝ (Fin k)) x -
        ∫ y, quantileTransportMap σ θ μ ν (projMap (θ : EuclideanSpace ℝ (Fin k)) x + y)
          ∂gaussianReal 0 (Real.toNNReal (σ ^ 2))) •
        (θ : EuclideanSpace ℝ (Fin k)) := by
  unfold lDerivProjWassersteinSq; rcases eq_or_lt_of_le hσ with rfl | hpos
  · simp [gaussianReal_zero_var]
  · rw [ite_eq_left hpos]

/-- Lions derivative $D_\mu SW_2^\sigma(\mu, \nu)^2(x) =
\int_{\mathcal{S}^{k-1}} \theta (\theta^\top x -
\mathbb{E}[T^\sigma_\theta(\theta^\top (x + N_\sigma))]) \, d\theta$. -/
def lDerivRegSlicedWassersteinSq {k : ℕ} (σ : ℝ) (μ ν : P2 k)
    (x : EuclideanSpace ℝ (Fin k)) : EuclideanSpace ℝ (Fin k) :=
  ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1,
    lDerivProjWassersteinSq σ θ μ ν x ∂sphereMeasure k

/-- Definitional equation for `lDerivRegSlicedWassersteinSq`. -/
theorem lDerivRegSlicedWassersteinSq_def {k : ℕ} (σ : ℝ) (μ ν : P2 k)
    (x : EuclideanSpace ℝ (Fin k)) :
    lDerivRegSlicedWassersteinSq σ μ ν x =
      ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1,
        lDerivProjWassersteinSq σ θ μ ν x ∂sphereMeasure k := by
  unfold lDerivRegSlicedWassersteinSq; rfl

private lemma sq_sub_le_two_mul_sq_add (a b : ℝ) : (a - b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  nlinarith [sq_nonneg (a + b)]

private lemma sphere_norm {k : ℕ} (θ : UnitSphere k) : ‖θ.1‖ = 1 := by simp

private lemma isEmpty_unitSphere_zero : IsEmpty (UnitSphere 0) :=
  ⟨fun θ ↦ by
    have h1 := sphere_norm θ; rw [Subsingleton.elim θ.1 0, norm_zero] at h1; exact zero_ne_one h1⟩

private lemma memLp_id_of_hasFiniteMoment {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] {ν : Measure E} [IsFiniteMeasure ν]
    (hν : TauCeti.HasFiniteMoment 2 ν) : MemLp (fun x : E ↦ x) 2 ν := by
  rw [TauCeti.hasFiniteMoment_def] at hν; obtain ⟨x₀, hx₀⟩ := hν
  have h0 : MemLp (fun x : E ↦ x - x₀) 2 ν :=
    (memLp_congr_eNorm (continuous_id.sub continuous_const).aestronglyMeasurable
      (measurable_edist_right.comp_aemeasurable measurable_id.aemeasurable).aestronglyMeasurable
      (.of_forall fun x ↦ by simp [edist_dist, dist_eq_norm', ofReal_norm])).2 hx₀
  exact (h0.add (memLp_const x₀)).ae_eq (.of_forall fun x ↦ by simp)

private lemma memLp_id_projMeasure {k : ℕ} (θ : UnitSphere k) (ρ : P2 k) :
    MemLp (fun x : ℝ ↦ x) 2 ((projW2 θ ρ : ProbabilityMeasure ℝ) : Measure ℝ) :=
  memLp_id_of_hasFiniteMoment (projW2 θ ρ).hasFiniteMoment

private lemma memLp_of_map_eq {α : Type*} [MeasurableSpace α] (m : Measure α)
    {f : α → ℝ} (hf : Measurable f) {ν : Measure ℝ}
    (hmap : m.map f = ν) (hν : MemLp (fun x : ℝ ↦ x) 2 ν) : MemLp f 2 m :=
  (memLp_map_measure_iff aestronglyMeasurable_id hf.aemeasurable).1 (hmap.symm ▸ hν)

private lemma memLp_two_of_integrable_norm_sq {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {m : Measure α} {f : α → E}
    (hf : AEStronglyMeasurable f m) (hsq : Integrable (fun x ↦ ‖f x‖ ^ 2) m) : MemLp f 2 m := by
  rw [MemLp, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (hf := hf)
    two_ne_zero ENNReal.ofNat_ne_top]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
  have hfin : ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2) ∂m < ∞ := by
    simpa [HasFiniteIntegral] using hsq.2
  simpa only [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)] using hfin

private lemma sq_integral_le_integral_sq_of_memLp {α : Type*} [MeasurableSpace α]
    (m : Measure α) [IsProbabilityMeasure m] {f : α → ℝ} (hf : MemLp f 2 m) :
    (∫ y, f y ∂m) ^ 2 ≤ ∫ y, f y ^ 2 ∂m := by
  set c : ℝ := ∫ y, f y ∂m
  have hnonneg : 0 ≤ ∫ y, (f y - c) ^ 2 ∂m := integral_nonneg fun _ ↦ sq_nonneg _
  have hexp : ∫ y, (f y - c) ^ 2 ∂m = ∫ y, f y ^ 2 ∂m - 2 * c * ∫ y, f y ∂m + c ^ 2 := by
    have hi1 := hf.integrable_sq.sub ((hf.integrable one_le_two).const_mul (2 * c))
    calc ∫ y, (f y - c) ^ 2 ∂m = ∫ y, ((f y ^ 2 - 2 * c * f y) + c ^ 2) ∂m :=
          integral_congr_ae (.of_forall fun _ ↦ by ring)
      _ = ∫ y, (f y ^ 2 - 2 * c * f y) ∂m + ∫ _ : α, c ^ 2 ∂m :=
          integral_add hi1 (integrable_const _)
      _ = _ := by rw [integral_sub hf.integrable_sq ((hf.integrable one_le_two).const_mul _),
          integral_const_mul, integral_const, probReal_univ, one_smul]
  rw [hexp] at hnonneg; dsimp only [c] at hnonneg; nlinarith

private lemma abs_projMap_le_norm {k : ℕ} (θ : UnitSphere k) (x : EuclideanSpace ℝ (Fin k)) :
    |projMap θ.1 x| ≤ ‖x‖ := by
  rw [projMap_def]; simpa [sphere_norm θ] using abs_real_inner_le_norm x θ.1

private lemma projMap_sq_le_norm_sq {k : ℕ} (θ : UnitSphere k) (x : EuclideanSpace ℝ (Fin k)) :
    projMap θ.1 x ^ 2 ≤ ‖x‖ ^ 2 := by
  rw [← sq_abs]; exact sq_le_sq.mpr (by rw [abs_abs, abs_norm]; exact abs_projMap_le_norm θ x)

private lemma integrable_projMap_sq {k : ℕ} (θ : UnitSphere k) (μ : P2 k) :
    Integrable (fun x ↦ projMap θ.1 x ^ 2) (toMeasure μ) :=
  (integrable_norm_sq_toMeasure μ).mono' ((measurable_projMap _).pow_const 2).aestronglyMeasurable
    (.of_forall fun x ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact projMap_sq_le_norm_sq θ x)

private lemma integral_projMap_sq_le {k : ℕ} (θ : UnitSphere k) (μ : P2 k) :
    ∫ x, projMap θ.1 x ^ 2 ∂toMeasure μ ≤ ∫ x, ‖x‖ ^ 2 ∂toMeasure μ :=
  integral_mono (integrable_projMap_sq θ μ) (integrable_norm_sq_toMeasure μ)
    (projMap_sq_le_norm_sq θ)

private lemma integral_projMeasure_sq_le {k : ℕ} (θ : UnitSphere k) (ρ : P2 k) :
    ∫ w, w ^ 2 ∂((projW2 θ ρ : ProbabilityMeasure ℝ) : Measure ℝ) ≤ ∫ y, ‖y‖ ^ 2 ∂toMeasure ρ := by
  rw [toMeasure_projMeasure, integral_map (measurable_projMap _).aemeasurable
    (by fun_prop : Measurable fun w : ℝ ↦ w ^ 2).aestronglyMeasurable]
  exact integral_projMap_sq_le θ ρ

private lemma map_prod_projMap_add_eq {k : ℕ} {σ : ℝ} (hσ : 0 ≤ σ) (θ : UnitSphere k) (μ : P2 k) :
    ((toMeasure μ).prod (gauss1D σ)).map
        (fun p : EuclideanSpace ℝ (Fin k) × ℝ ↦ projMap θ.1 p.1 + p.2) = projConvMeas σ θ μ := by
  unfold projConvMeas projW2
  rw [toMeasure_projMeasure_gaussianConv_of_nonneg hσ θ μ, toMeasure_projMeasure, Measure.conv]
  change ((toMeasure μ).prod (gauss1D σ)).map
    ((fun z : ℝ × ℝ ↦ z.1 + z.2) ∘ Prod.map (projMap θ.1) id) = _
  rw [← Measure.map_map measurable_add ((measurable_projMap _).prodMap measurable_id),
    ← Measure.map_prod_map (μa := toMeasure μ) (μc := gauss1D σ)
      (measurable_projMap _) measurable_id, Measure.map_id]

private lemma memLp_quantileTransportMap_prod {k : ℕ} {σ : ℝ} (hσ : 0 ≤ σ)
    (θ : UnitSphere k) (μ ν : P2 k) (hcont : Continuous (cdf (projConvMeas σ θ μ))) :
    MemLp (fun p : EuclideanSpace ℝ (Fin k) × ℝ ↦
        quantileTransportMap σ θ μ ν (projMap θ.1 p.1 + p.2)) 2
      ((toMeasure μ).prod (gauss1D σ)) := by
  have hT_mem := memLp_of_map_eq _ (measurable_quantileTransportMap σ θ μ ν)
    (map_quantileTransportMap1D_eq (μ₁ := projConvMeas σ θ μ) (ν₁ := projConvMeas σ θ ν) hcont)
    (memLp_id_projMeasure θ (gaussianConv σ ν))
  exact (memLp_map_measure_iff (measurable_quantileTransportMap σ θ μ ν).aestronglyMeasurable
    (((measurable_projMap _).comp measurable_fst).add measurable_snd).aemeasurable).1
    ((map_prod_projMap_add_eq hσ θ μ).symm ▸ hT_mem)

private lemma integral_sq_integral_quantileTransportMap_le {k : ℕ} {σ : ℝ} (hσ : 0 ≤ σ)
    (θ : UnitSphere k) (μ ν : P2 k) (hcont : Continuous (cdf (projConvMeas σ θ μ))) :
    Integrable (fun x ↦ (∫ y, quantileTransportMap σ θ μ ν
          (projMap θ.1 x + y) ∂gauss1D σ) ^ 2) (toMeasure μ) ∧
      StronglyMeasurable (fun x ↦ ∫ y, quantileTransportMap σ θ μ ν
          (projMap θ.1 x + y) ∂gauss1D σ) ∧
      ∫ x, (∫ y, quantileTransportMap σ θ μ ν (projMap θ.1 x + y) ∂gauss1D σ) ^ 2 ∂toMeasure μ ≤
        ∫ y, ‖y‖ ^ 2 ∂toMeasure (gaussianConv σ ν) := by
  let F : EuclideanSpace ℝ (Fin k) × ℝ → ℝ :=
    fun p ↦ quantileTransportMap σ θ μ ν (projMap θ.1 p.1 + p.2)
  have hm_proj : Measurable (fun p : EuclideanSpace ℝ (Fin k) × ℝ ↦ projMap θ.1 p.1 + p.2) :=
    ((measurable_projMap _).comp measurable_fst).add measurable_snd
  have hF_meas : Measurable F := (measurable_quantileTransportMap σ θ μ ν).comp hm_proj
  have hF_sq_int := (memLp_quantileTransportMap_prod hσ θ μ ν hcont).integrable_sq
  have hF_ae : ∀ᵐ x ∂toMeasure μ, MemLp (fun y ↦ F (x, y)) 2 (gauss1D σ) := by
    filter_upwards [hF_sq_int.prod_right_ae] with x hx; exact memLp_two_of_integrable_norm_sq
      (hF_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (by simpa [Real.norm_eq_abs, sq_abs] using hx)
  have h_int_F_sm :=
    StronglyMeasurable.integral_prod_right' (ν := gauss1D σ) hF_meas.stronglyMeasurable
  have h_int_F_sq_int : Integrable (fun x ↦ (∫ y, F (x, y) ∂gauss1D σ) ^ 2) (toMeasure μ) :=
    hF_sq_int.integral_prod_left.mono' (h_int_F_sm.measurable.pow_const 2).aestronglyMeasurable
      (by filter_upwards [hF_ae] with x hx; rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact sq_integral_le_integral_sq_of_memLp (gauss1D σ) hx)
  refine ⟨h_int_F_sq_int, h_int_F_sm, ?_⟩
  calc ∫ x, (∫ y, F (x, y) ∂gauss1D σ) ^ 2 ∂toMeasure μ
      ≤ ∫ x, (∫ y, F (x, y) ^ 2 ∂gauss1D σ) ∂toMeasure μ := by
          refine integral_mono_ae h_int_F_sq_int hF_sq_int.integral_prod_left ?_
          filter_upwards [hF_ae] with x hx; exact sq_integral_le_integral_sq_of_memLp (gauss1D σ) hx
    _ = ∫ p, F p ^ 2 ∂((toMeasure μ).prod (gauss1D σ)) := (integral_prod _ hF_sq_int).symm
    _ = ∫ z, quantileTransportMap σ θ μ ν z ^ 2 ∂projConvMeas σ θ μ := by
          dsimp only [F]
          rw [← map_prod_projMap_add_eq hσ θ μ,
            integral_map hm_proj.aemeasurable
              ((measurable_quantileTransportMap σ θ μ ν).pow_const 2).aestronglyMeasurable]
    _ = ∫ w, w ^ 2 ∂projConvMeas σ θ ν := by
          rw [← map_quantileTransportMap1D_eq
              (μ₁ := projConvMeas σ θ μ) (ν₁ := projConvMeas σ θ ν) hcont,
            integral_map (measurable_quantileTransportMap1D _ _).aemeasurable
              (by fun_prop : Measurable fun w : ℝ ↦ w ^ 2).aestronglyMeasurable]
          rfl
    _ ≤ ∫ y, ‖y‖ ^ 2 ∂toMeasure (gaussianConv σ ν) :=
          integral_projMeasure_sq_le θ (gaussianConv σ ν)

private lemma memLp_lDerivProjWassersteinSq_toMeasure {k : ℕ} {σ : ℝ} (hσ : 0 ≤ σ)
    (θ : UnitSphere k) (μ ν : P2 k) (hcont : Continuous (cdf (projConvMeas σ θ μ))) :
    MemLp (lDerivProjWassersteinSq σ θ μ ν) 2 (toMeasure μ) := by
  obtain ⟨h_int_sq, h_sm, _⟩ := integral_sq_integral_quantileTransportMap_le hσ θ μ ν hcont
  have h_sm_diff : AEStronglyMeasurable (fun x ↦ projMap θ.1 x -
      ∫ y, quantileTransportMap σ θ μ ν (projMap θ.1 x + y) ∂gauss1D σ) (toMeasure μ) :=
    (measurable_projMap _).aestronglyMeasurable.sub h_sm.aestronglyMeasurable
  have h_int_diff : Integrable (fun x ↦ (projMap θ.1 x -
      ∫ y, quantileTransportMap σ θ μ ν (projMap θ.1 x + y) ∂gauss1D σ) ^ 2) (toMeasure μ) := by
    refine (((integrable_projMap_sq θ μ).add h_int_sq).const_mul 2).mono'
      (h_sm_diff.pow 2) (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), Pi.add_apply]
    linarith [sq_sub_le_two_mul_sq_add (projMap θ.1 x)
      (∫ y, quantileTransportMap σ θ μ ν (projMap θ.1 x + y) ∂gauss1D σ)]
  exact memLp_two_of_integrable_norm_sq
    ((h_sm_diff.smul_const (θ.1 : EuclideanSpace ℝ (Fin k))).congr
      (.of_forall fun x ↦ (lDerivProjWassersteinSq_eq_integral hσ θ μ ν x).symm))
    (h_int_diff.congr (.of_forall fun x ↦ by
      dsimp only
      rw [lDerivProjWassersteinSq_eq_integral hσ θ μ ν x, norm_smul, Real.norm_eq_abs,
        sphere_norm θ, mul_one, sq_abs]))

/-- Directional $L^2(\mu)$ second-moment bound for `lDerivProjWassersteinSq`. -/
theorem integral_norm_sq_lDerivProjWassersteinSq_le {k : ℕ} {σ : ℝ} (hσ : 0 ≤ σ)
    (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1) (μ ν : P2 k)
    (hcont : Continuous (cdf
      ((projMeasure (θ : EuclideanSpace ℝ (Fin k)) (gaussianConv σ μ) :
        ProbabilityMeasure ℝ) : Measure ℝ))) :
    ∫ x, ‖lDerivProjWassersteinSq σ θ μ ν x‖ ^ 2 ∂toMeasure μ ≤
      2 * (∫ x, ‖x‖ ^ 2 ∂toMeasure μ + ∫ y, ‖y‖ ^ 2 ∂toMeasure (gaussianConv σ ν)) := by
  obtain ⟨h_int_sq, _, h_bound⟩ := integral_sq_integral_quantileTransportMap_le hσ θ μ ν hcont
  have h_lhs_int : Integrable (fun x ↦ ‖lDerivProjWassersteinSq σ θ μ ν x‖ ^ 2) (toMeasure μ) := by
    simpa [Real.rpow_two] using
      (memLp_lDerivProjWassersteinSq_toMeasure hσ θ μ ν hcont).integrable_norm_rpow
        two_ne_zero ENNReal.ofNat_ne_top
  calc ∫ x, ‖lDerivProjWassersteinSq σ θ μ ν x‖ ^ 2 ∂toMeasure μ
      ≤ ∫ x, 2 * (projMap θ.1 x ^ 2 +
          (∫ y, quantileTransportMap σ θ μ ν (projMap θ.1 x + y) ∂gauss1D σ) ^ 2) ∂toMeasure μ := by
        refine integral_mono h_lhs_int
          (((integrable_projMap_sq θ μ).add h_int_sq).const_mul 2) fun x ↦ ?_
        rw [lDerivProjWassersteinSq_eq_integral hσ θ μ ν x, norm_smul, Real.norm_eq_abs,
          sphere_norm θ, mul_one, sq_abs]
        linarith [sq_sub_le_two_mul_sq_add (projMap θ.1 x)
          (∫ y, quantileTransportMap σ θ μ ν (projMap θ.1 x + y) ∂gauss1D σ)]
    _ = 2 * (∫ x, projMap θ.1 x ^ 2 ∂toMeasure μ + ∫ x, (∫ y, quantileTransportMap σ θ μ ν
            (projMap θ.1 x + y) ∂gauss1D σ) ^ 2 ∂toMeasure μ) := by
        rw [integral_const_mul, integral_add (integrable_projMap_sq θ μ) h_int_sq]
    _ ≤ 2 * (∫ x, ‖x‖ ^ 2 ∂toMeasure μ + ∫ y, ‖y‖ ^ 2 ∂toMeasure (gaussianConv σ ν)) :=
        mul_le_mul_of_nonneg_left (add_le_add (integral_projMap_sq_le θ μ) h_bound) zero_le_two

private lemma continuous_projMeasure {k : ℕ} (ρ : P2 k) :
    Continuous fun θ : UnitSphere k ↦ (projW2 θ ρ : ProbabilityMeasure ℝ) := by
  rw [continuous_iff_seqContinuous]; intro θs θ hθ
  change Tendsto (fun n ↦ (projW2 (θs n) ρ : ProbabilityMeasure ℝ))
    atTop (𝓝 (projW2 θ ρ : ProbabilityMeasure ℝ))
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]; intro f
  have hint (u : UnitSphere k) :
      ∫ z, f z ∂(projW2 u ρ : ProbabilityMeasure ℝ) = ∫ w, f (projMap u.1 w) ∂toMeasure ρ := by
    rw [toMeasure_projMeasure,
      integral_map (measurable_projMap _).aemeasurable f.continuous.aestronglyMeasurable]
  simp_rw [hint]; refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖f‖)
    (fun n ↦ (f.continuous.comp
      (lipschitzWith_projMap (by simp : ‖(θs n).1‖ ≤ 1)).continuous).aestronglyMeasurable)
    (integrable_const _) (fun _ ↦ .of_forall fun w ↦ f.norm_coe_le_norm _)
    (.of_forall fun w ↦ (f.continuous.tendsto _).comp ?_)
  have hinner : Continuous fun u : UnitSphere k ↦ projMap u.1 w := by
    simp only [projMap_def]
    exact continuous_inner.comp (continuous_const.prodMk continuous_subtype_val)
  exact (hinner.tendsto θ).comp hθ

private lemma measurable_cdf_projConvMeas_const {k : ℕ} (σ : ℝ) (ρ : P2 k) (b : ℝ) :
    Measurable fun θ : UnitSphere k ↦ cdf (projConvMeas σ θ ρ) b := by
  let φ : ℕ → ℝ →ᵇ ℝ := fun m ↦
    { toFun := fun z ↦ max 0 (min 1 ((b + 1 / ((m : ℝ) + 1) - z) / (1 / ((m : ℝ) + 1))))
      continuous_toFun := continuous_const.max (continuous_const.min
        ((continuous_const.sub continuous_id).div_const _))
      map_bounded' := ⟨2, fun x y ↦ by
        have hb (z : ℝ) : max (0 : ℝ) (min 1 ((b + 1 / ((m : ℝ) + 1) - z) /
            (1 / ((m : ℝ) + 1)))) ∈ Icc (0 : ℝ) 1 :=
          ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
        rw [Real.dist_eq, abs_le]
        constructor <;> linarith [(hb x).1, (hb x).2, (hb y).1, (hb y).2]⟩ }
  have hcont_m (m : ℕ) : Continuous fun θ : UnitSphere k ↦ ∫ z, φ m z ∂projConvMeas σ θ ρ := by
    rw [continuous_iff_seqContinuous]; intro θs θ hθ
    exact (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
      (((continuous_projMeasure (gaussianConv σ ρ)).tendsto θ).comp hθ)) (φ m)
  refine measurable_of_tendsto_metrizable (fun m ↦ (hcont_m m).measurable)
    (tendsto_pi_nhds.mpr fun θ ↦ ?_)
  rw [cdf_eq_real, ← integral_indicator_one measurableSet_Iic]
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (fun m ↦ (φ m).continuous.aestronglyMeasurable) (integrable_const (1 : ℝ))
    (fun m ↦ .of_forall fun z ↦ by
      dsimp only [φ, BoundedContinuousFunction.coe_mk]
      rw [Real.norm_of_nonneg (le_max_left _ _)]; exact max_le zero_le_one (min_le_left _ _))
    (.of_forall fun z ↦ ?_)
  by_cases hz : z ≤ b
  · rw [indicator_of_mem hz, Pi.one_apply]; refine tendsto_const_nhds.congr fun m ↦ ?_
    have hδ : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    have h1 : 1 ≤ (b + 1 / ((m : ℝ) + 1) - z) / (1 / ((m : ℝ) + 1)) :=
      (le_div_iff₀ hδ).mpr (by linarith)
    dsimp only [φ, BoundedContinuousFunction.coe_mk]; rw [min_eq_left h1, max_eq_right zero_le_one]
  · push Not at hz; rw [indicator_of_notMem (not_le.mpr hz)]; refine tendsto_const_nhds.congr' ?_
    filter_upwards [Metric.tendsto_nhds.mp (tendsto_one_div_add_atTop_nhds_zero_nat :
      Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0))
      (z - b) (sub_pos.mpr hz)] with m hm
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hm
    have hδ : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    have hle0 : (b + 1 / ((m : ℝ) + 1) - z) / (1 / ((m : ℝ) + 1)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
    dsimp only [φ, BoundedContinuousFunction.coe_mk]
    rw [min_eq_right (hle0.trans zero_le_one), max_eq_left hle0]

private lemma measurable_cdf_projConvMeas {k : ℕ} (σ : ℝ) (ρ : P2 k) :
    Measurable fun p : UnitSphere k × ℝ ↦ cdf (projConvMeas σ p.1 ρ) p.2 := by
  apply measurable_of_Iio
  intro c
  have hset : (fun p : UnitSphere k × ℝ ↦ cdf (projConvMeas σ p.1 ρ) p.2) ⁻¹' Iio c =
      ⋃ q : ℚ, {θ : UnitSphere k | cdf (projConvMeas σ θ ρ) (q : ℝ) < c} ×ˢ Iio (q : ℝ) := by
    ext ⟨θ, z⟩
    simp only [mem_preimage, mem_Iio, mem_iUnion, mem_prod, mem_ofPred_eq]
    constructor
    · intro hlt
      obtain ⟨δ, hδ_pos, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp
        ((cdf (projConvMeas σ θ ρ)).right_continuous z)
        (c - cdf (projConvMeas σ θ ρ) z) (sub_pos.mpr hlt)
      obtain ⟨q, hzq, hqδ⟩ := exists_rat_btwn (lt_add_of_pos_right z hδ_pos)
      refine ⟨q, ?_, hzq⟩
      have hd := hball hzq.le
        (by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hzq.le)]; linarith)
      rw [Real.dist_eq] at hd
      linarith [(le_abs_self _).trans_lt hd]
    · rintro ⟨q, hqc, hzq⟩
      exact ((cdf (projConvMeas σ θ ρ)).mono hzq.le).trans_lt hqc
  rw [hset]
  exact MeasurableSet.iUnion fun q : ℚ ↦
    (measurableSet_lt (measurable_cdf_projConvMeas_const σ ρ q) measurable_const).prod
      measurableSet_Iio

private lemma measurableSet_const_prop {α : Type*} [MeasurableSpace α] (P : Prop) :
    MeasurableSet (Set.ofPred fun _ : α ↦ P) := by
  by_cases hP : P
  · have hset : (Set.ofPred fun _ : α ↦ P) = Set.univ := Set.ext fun _ ↦ iff_of_true hP trivial
    rw [hset]; exact MeasurableSet.univ
  · have hset : (Set.ofPred fun _ : α ↦ P) = ∅ := Set.ext fun _ ↦ iff_of_false hP id
    rw [hset]; exact MeasurableSet.empty

private lemma measurable_quantile_projConvMeas {k : ℕ} (σ : ℝ) (ρ : P2 k) :
    Measurable fun q : UnitSphere k × ℝ ↦ (projConvMeas σ q.1 ρ).quantile q.2 := by
  have hp_ioo : MeasurableSet {t : ℝ | 0 < t ∧ t < 1} :=
    (measurableSet_lt measurable_const measurable_id).inter
      (measurableSet_lt measurable_id measurable_const)
  have h_one : Measurable fun θ : UnitSphere k ↦ (projConvMeas σ θ ρ).quantile 1 := by
    apply measurable_of_Iic; intro b
    have hset : {θ : UnitSphere k | (projConvMeas σ θ ρ).quantile 1 ≤ b} =
        ({θ : UnitSphere k | ∀ r : ℚ, cdf (projConvMeas σ θ ρ) r < 1} ∩ {θ | (0 : ℝ) ≤ b}) ∪
        (⋂ m : ℕ, {θ : UnitSphere k | ∃ r : ℚ, (r : ℝ) < b + 1 / ((m : ℝ) + 1) ∧
          1 ≤ cdf (projConvMeas σ θ ρ) r}) := by
      ext θ; simp only [mem_ofPred_eq, mem_union, mem_inter_iff, mem_iInter]
      let s1 : Set ℝ := {x : ℝ | 1 ≤ cdf (projConvMeas σ θ ρ) x}
      rw [Measure.quantile_def]; constructor
      · intro hle; by_cases hemp : s1.Nonempty
        · right; obtain ⟨x₀, hx₀⟩ := hemp; have hclosed : IsClosed s1 := by
            rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]; intro x hx
            simp only [s1, mem_compl_iff, mem_ofPred_eq, not_le] at hx
            obtain ⟨δ, hδ_pos, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp
              ((cdf (projConvMeas σ θ ρ)).right_continuous x)
              (1 - cdf (projConvMeas σ θ ρ) x) (sub_pos.mpr hx)
            refine mem_of_superset (Iio_mem_nhds (lt_add_of_pos_right x hδ_pos))
              fun y (hy : y < x + δ) ↦ ?_
            simp only [s1, mem_compl_iff, mem_ofPred_eq, not_le]
            rcases lt_or_ge y x with hyx | hyx
            · exact ((cdf _).mono hyx.le).trans_lt hx
            · have hd := hball hyx
                (by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hyx)]; linarith)
              rw [Real.dist_eq] at hd; linarith [(le_abs_self _).trans_lt hd]
          have hmem_inf : 1 ≤ cdf (projConvMeas σ θ ρ) (sInf s1) :=
            hclosed.csInf_mem ⟨x₀, hx₀⟩ (Measure.bddBelow_setOf_le_cdf _ zero_lt_one)
          intro m; have hm_pos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
          obtain ⟨r, hsr, hrb⟩ := exists_rat_btwn (show sInf s1 < b + 1 / ((m : ℝ) + 1) by linarith)
          exact ⟨r, hrb, hmem_inf.trans ((cdf _).mono hsr.le)⟩
        · left; rw [not_nonempty_iff_eq_empty] at hemp
          have hq0 : sInf s1 = 0 := by rw [hemp, Real.sInf_empty]
          refine ⟨fun r ↦ ?_, hq0 ▸ hle⟩; by_contra hge; push Not at hge
          have : (r : ℝ) ∈ s1 := hge; rw [hemp] at this; exact this
      · rintro (⟨hall, hb0⟩ | hall_m)
        · have hemp : s1 = ∅ := by
            ext x; simp only [s1, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
            obtain ⟨r, hxr⟩ := exists_rat_gt x; exact ((cdf _).mono hxr.le).trans_lt (hall r)
          change sInf s1 ≤ b; rw [hemp, Real.sInf_empty]; exact hb0
        · by_contra hlt; push Not at hlt
          obtain ⟨m, hm⟩ := Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp
            (tendsto_one_div_add_atTop_nhds_zero_nat :
              Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0))
            (sInf s1 - b) (sub_pos.mpr hlt))
          have hm := hm m le_rfl
          rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hm
          obtain ⟨r, hrb, hrcdf⟩ := hall_m m
          have := csInf_le (Measure.bddBelow_setOf_le_cdf _ zero_lt_one) hrcdf; linarith
    change MeasurableSet {θ : UnitSphere k | (projConvMeas σ θ ρ).quantile 1 ≤ b}; rw [hset]
    simp only [ofPred_forall, ofPred_exists, ofPred_and]
    exact ((MeasurableSet.iInter fun r : ℚ ↦
        measurableSet_lt (measurable_cdf_projConvMeas_const σ ρ r) measurable_const).inter
      (measurableSet_const_prop (α := UnitSphere k) _)).union
      (MeasurableSet.iInter fun m : ℕ ↦ MeasurableSet.iUnion fun r : ℚ ↦
        (measurableSet_const_prop (α := UnitSphere k) _).inter
          (measurableSet_le measurable_const (measurable_cdf_projConvMeas_const σ ρ r)))
  have h_mid : Measurable fun q : UnitSphere k × ℝ ↦
      if 0 < q.2 ∧ q.2 < 1 then (projConvMeas σ q.1 ρ).quantile q.2 else 0 := by
    apply measurable_of_Iic; intro b; have hset : {q : UnitSphere k × ℝ |
        (if 0 < q.2 ∧ q.2 < 1 then (projConvMeas σ q.1 ρ).quantile q.2 else 0) ≤ b} =
        (((Set.univ : Set (UnitSphere k)) ×ˢ {t : ℝ | 0 < t ∧ t < 1}) ∩
          {q : UnitSphere k × ℝ | q.2 ≤ cdf (projConvMeas σ q.1 ρ) b}) ∪
        (((Set.univ : Set (UnitSphere k)) ×ˢ {t : ℝ | 0 < t ∧ t < 1})ᶜ ∩
          {q : UnitSphere k × ℝ | (0 : ℝ) ≤ b}) := by
      ext ⟨θ, t⟩; simp only [mem_ofPred_eq, mem_union, mem_inter_iff, mem_prod, mem_univ,
        true_and, mem_compl_iff]
      by_cases ht : 0 < t ∧ t < 1 <;> simp [ht, Measure.quantile_le_iff]
    change MeasurableSet {q : UnitSphere k × ℝ |
      (if 0 < q.2 ∧ q.2 < 1 then (projConvMeas σ q.1 ρ).quantile q.2 else 0) ≤ b}; rw [hset]
    exact ((MeasurableSet.univ.prod hp_ioo).inter (measurableSet_le measurable_snd
        ((measurable_cdf_projConvMeas σ ρ).comp (measurable_fst.prodMk measurable_const)))).union
      ((MeasurableSet.univ.prod hp_ioo).compl.inter (measurableSet_const_prop _))
  rw [show (fun q : UnitSphere k × ℝ ↦ (projConvMeas σ q.1 ρ).quantile q.2) =
      fun q ↦ if q.2 = 1 then (projConvMeas σ q.1 ρ).quantile 1
        else if 0 < q.2 ∧ q.2 < 1 then (projConvMeas σ q.1 ρ).quantile q.2 else 0 by
    ext ⟨θ, t⟩; by_cases ht1 : t = 1
    · simp [ht1]
    · simp only [ht1, ↓reduceIte]; by_cases ht0 : 0 < t ∧ t < 1
      · simp [ht0]
      · simp only [ht0, ↓reduceIte]; rcases le_or_gt t 0 with hle0 | hgt0
        · exact Measure.quantile_of_nonpos _ hle0
        · exact Measure.quantile_of_one_lt _
            (lt_of_le_of_ne (not_lt.mp fun hlt1 ↦ ht0 ⟨hgt0, hlt1⟩) (Ne.symm ht1))]
  exact Measurable.ite (measurableSet_eq_fun measurable_snd measurable_const)
    (h_one.comp measurable_fst) h_mid

private lemma integrable_projMeasure_dist_sq {k : ℕ} (σ : ℝ) (ρ ν : P2 k) :
    Integrable (fun θ : UnitSphere k ↦
      (1 / 2 : ℝ) * dist (projW2 θ (gaussianConv σ ρ)) (projW2 θ (gaussianConv σ ν)) ^ 2)
      (sphereMeasure k) := by
  have heq (θ : UnitSphere k) :
      (1 / 2 : ℝ) * dist (projW2 θ (gaussianConv σ ρ)) (projW2 θ (gaussianConv σ ν)) ^ 2 =
      ∫ t in Ioo (0 : ℝ) 1,
        (1 / 2 : ℝ) * |(projConvMeas σ θ ρ).quantile t - (projConvMeas σ θ ν).quantile t| ^ 2 := by
    have hopt := isOptimalCoupling_quantileCoupling_two (projConvMeas σ θ ρ) (projConvMeas σ θ ν)
    rw [TauCeti.WassersteinSpace.dist_sq_eq_integral hopt, Measure.quantileCoupling_def,
      integral_map (by fun_prop : Measurable fun t : ℝ ↦
        ((projConvMeas σ θ ρ).quantile t, (projConvMeas σ θ ν).quantile t)).aemeasurable
        (by fun_prop : Measurable fun z : ℝ × ℝ ↦ ‖z.1 - z.2‖ ^ 2).aestronglyMeasurable,
      ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by simp [Real.norm_eq_abs, sq_abs]
  simp_rw [heq]; have hm : Measurable fun q : UnitSphere k × ℝ ↦
      (1 / 2 : ℝ) * |(projConvMeas σ q.1 ρ).quantile q.2 -
        (projConvMeas σ q.1 ν).quantile q.2| ^ 2 :=
    measurable_const.mul ((continuous_abs.measurable.comp
      ((measurable_quantile_projConvMeas σ ρ).sub
        (measurable_quantile_projConvMeas σ ν))).pow_const 2)
  set B : ℝ := ∫ w, ‖w‖ ^ 2 ∂toMeasure (gaussianConv σ ρ) +
    ∫ w, ‖w‖ ^ 2 ∂toMeasure (gaussianConv σ ν)
  refine Integrable.of_bound hm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable B
    (.of_forall fun θ ↦ ?_)
  rw [← heq θ, Real.norm_of_nonneg (by positivity)]
  have hopt := isOptimalCoupling_quantileCoupling_two (projConvMeas σ θ ρ) (projConvMeas σ θ ν)
  have _ : IsProbabilityMeasure ((projConvMeas σ θ ρ).quantileCoupling (projConvMeas σ θ ν)) :=
    hopt.1.isProbabilityMeasure
  have hi1 := hopt.1.integrable_comp_fst (memLp_id_projMeasure θ (gaussianConv σ ρ)).integrable_sq
  have hi2 := hopt.1.integrable_comp_snd (memLp_id_projMeasure θ (gaussianConv σ ν)).integrable_sq
  have hd_int : Integrable (fun z : ℝ × ℝ ↦ ‖z.1 - z.2‖ ^ 2)
      ((projConvMeas σ θ ρ).quantileCoupling (projConvMeas σ θ ν)) :=
    ((hi1.add hi2).const_mul 2).mono'
      (by fun_prop : Measurable fun z : ℝ × ℝ ↦ ‖z.1 - z.2‖ ^ 2).aestronglyMeasurable
      (.of_forall fun z ↦ by
        dsimp only [Pi.add_apply]; rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs, sq_abs]
        linarith [sq_sub_le_two_mul_sq_add z.1 z.2])
  rw [TauCeti.WassersteinSpace.dist_sq_eq_integral hopt]; have hle : ∫ z : ℝ × ℝ, ‖z.1 - z.2‖ ^ 2
      ∂((projConvMeas σ θ ρ).quantileCoupling (projConvMeas σ θ ν)) ≤
      2 * ∫ w, w ^ 2 ∂projConvMeas σ θ ρ + 2 * ∫ w, w ^ 2 ∂projConvMeas σ θ ν := by
    calc _ ≤ ∫ z : ℝ × ℝ, (2 * z.1 ^ 2 + 2 * z.2 ^ 2)
            ∂((projConvMeas σ θ ρ).quantileCoupling (projConvMeas σ θ ν)) := by
          refine integral_mono hd_int ((hi1.const_mul 2).add (hi2.const_mul 2)) fun z ↦ ?_
          rw [Real.norm_eq_abs, sq_abs]; exact sq_sub_le_two_mul_sq_add z.1 z.2
      _ = _ := by
          have hm_sq : AEStronglyMeasurable (fun w : ℝ ↦ w ^ 2) (projConvMeas σ θ ρ) :=
            (by fun_prop : Measurable fun w : ℝ ↦ w ^ 2).aestronglyMeasurable
          have hm_sq2 : AEStronglyMeasurable (fun w : ℝ ↦ w ^ 2) (projConvMeas σ θ ν) :=
            (by fun_prop : Measurable fun w : ℝ ↦ w ^ 2).aestronglyMeasurable
          rw [integral_add (hi1.const_mul 2) (hi2.const_mul 2), integral_const_mul,
            integral_const_mul, hopt.1.integral_comp_fst hm_sq, hopt.1.integral_comp_snd hm_sq2]
  linarith [integral_projMeasure_sq_le θ (gaussianConv σ ρ),
    integral_projMeasure_sq_le θ (gaussianConv σ ν)]

private lemma stronglyMeasurable_lDerivProjWassersteinSq_prod {k : ℕ} {σ : ℝ} (hσ : 0 ≤ σ)
    (μ ν : P2 k) : StronglyMeasurable fun p : EuclideanSpace ℝ (Fin k) × UnitSphere k ↦
      lDerivProjWassersteinSq σ p.2 μ ν p.1 := by
  have hm_proj :
      Measurable fun p : EuclideanSpace ℝ (Fin k) × UnitSphere k ↦ projMap p.2.1 p.1 := by
    simp only [projMap_def]; exact (continuous_inner.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd))).measurable
  have hm_T : Measurable fun q : (EuclideanSpace ℝ (Fin k) × UnitSphere k) × ℝ ↦
      quantileTransportMap σ q.1.2 μ ν (projMap q.1.2.1 q.1.1 + q.2) := by
    unfold quantileTransportMap quantileTransportMap1D; exact
    (measurable_quantile_projConvMeas σ ν).comp ((measurable_snd.comp measurable_fst).prodMk
      ((measurable_cdf_projConvMeas σ μ).comp ((measurable_snd.comp measurable_fst).prodMk
        ((hm_proj.comp measurable_fst).add measurable_snd))))
  rw [show (fun p : EuclideanSpace ℝ (Fin k) × UnitSphere k ↦
      lDerivProjWassersteinSq σ p.2 μ ν p.1) =
      fun p ↦ (projMap p.2.1 p.1 - ∫ y, quantileTransportMap σ p.2 μ ν
        (projMap p.2.1 p.1 + y) ∂gauss1D σ) • p.2.1 from
      funext fun p ↦ lDerivProjWassersteinSq_eq_integral hσ p.2 μ ν p.1]
  exact (hm_proj.stronglyMeasurable.sub hm_T.stronglyMeasurable.integral_prod_right').smul
    (continuous_subtype_val.comp continuous_snd).stronglyMeasurable

private lemma stronglyMeasurable_lDerivProjWassersteinSq {k : ℕ} {σ : ℝ} (hσ : 0 ≤ σ)
    (μ ν : P2 k) (x : EuclideanSpace ℝ (Fin k)) :
    StronglyMeasurable fun θ : UnitSphere k ↦ lDerivProjWassersteinSq σ θ μ ν x :=
  (stronglyMeasurable_lDerivProjWassersteinSq_prod hσ μ ν).comp_measurable
    (Measurable.prodMk (measurable_const (a := x)) measurable_id)

private lemma integrable_lDerivProjWassersteinSq_norm_sq_prod {k : ℕ} {σ : ℝ} (hσ : 0 ≤ σ)
    (μ ν : P2 k)
    (hcont : ∀ θ : UnitSphere k, Continuous (cdf (projConvMeas σ θ μ))) :
    Integrable (fun p : EuclideanSpace ℝ (Fin k) × UnitSphere k ↦
      ‖lDerivProjWassersteinSq σ p.2 μ ν p.1‖ ^ 2) ((toMeasure μ).prod (sphereMeasure k)) := by
  have hF_sm := stronglyMeasurable_lDerivProjWassersteinSq_prod hσ μ ν; rw [integrable_prod_iff'
    (f := fun p : EuclideanSpace ℝ (Fin k) × UnitSphere k ↦
      ‖lDerivProjWassersteinSq σ p.2 μ ν p.1‖ ^ 2) (hF_sm.aestronglyMeasurable.norm.pow 2)]
  refine ⟨.of_forall fun θ ↦ ?_, ?_⟩
  · simpa [Real.rpow_two] using (memLp_lDerivProjWassersteinSq_toMeasure hσ θ μ ν
      (hcont θ)).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
  · refine (integrable_const (2 * (∫ x, ‖x‖ ^ 2 ∂toMeasure μ +
        ∫ y, ‖y‖ ^ 2 ∂toMeasure (gaussianConv σ ν)))).mono
      ((hF_sm.norm.pow 2).norm.integral_prod_left' (μ := toMeasure μ)).aestronglyMeasurable
      (.of_forall fun θ ↦ ?_)
    dsimp only
    simp only [Real.norm_of_nonneg (sq_nonneg _),
      Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _),
      Real.norm_of_nonneg (by positivity : 0 ≤ 2 * (∫ x, ‖x‖ ^ 2 ∂toMeasure μ +
        ∫ y, ‖y‖ ^ 2 ∂toMeasure (gaussianConv σ ν)))]
    exact integral_norm_sq_lDerivProjWassersteinSq_le hσ θ μ ν (hcont θ)

/-- Spherical-average $L^2(\mu)$ second-moment bound for `lDerivRegSlicedWassersteinSq`
for $\sigma \ge 0$ when every directional projected CDF is continuous. -/
theorem integral_norm_sq_lDerivRegSlicedWassersteinSq_le_of_nonneg {k : ℕ} {σ : ℝ} (hσ : 0 ≤ σ)
    (μ ν : P2 k)
    (hcont : ∀ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1, Continuous (cdf
        ((projMeasure (θ : EuclideanSpace ℝ (Fin k)) (gaussianConv σ μ) :
          ProbabilityMeasure ℝ) : Measure ℝ))) :
    ∫ x, ‖lDerivRegSlicedWassersteinSq σ μ ν x‖ ^ 2 ∂toMeasure μ ≤
      2 * (∫ x, ‖x‖ ^ 2 ∂toMeasure μ + ∫ y, ‖y‖ ^ 2 ∂toMeasure (gaussianConv σ ν)) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hzero : ∀ x : EuclideanSpace ℝ (Fin 0), lDerivRegSlicedWassersteinSq σ μ ν x = 0 := by
      intro x; have := isEmpty_unitSphere_zero
      simp [lDerivRegSlicedWassersteinSq_def, integral_of_isEmpty]
    simp_rw [hzero, norm_zero, sq, mul_zero, integral_zero]; positivity
  · have : NeZero k := ⟨hk.ne'⟩
    let F : EuclideanSpace ℝ (Fin k) × UnitSphere k → EuclideanSpace ℝ (Fin k) :=
      fun p ↦ lDerivProjWassersteinSq σ p.2 μ ν p.1
    have hF_sm := stronglyMeasurable_lDerivProjWassersteinSq_prod hσ μ ν
    have h_norm_sq_int_prod := integrable_lDerivProjWassersteinSq_norm_sq_prod hσ μ ν hcont
    have h_pt_x : ∀ᵐ x ∂toMeasure μ, ‖lDerivRegSlicedWassersteinSq σ μ ν x‖ ^ 2 ≤
        ∫ θ : UnitSphere k, ‖F (x, θ)‖ ^ 2 ∂sphereMeasure k := by
      filter_upwards [h_norm_sq_int_prod.prod_right_ae] with x hx
      have hmem := memLp_two_of_integrable_norm_sq
        (stronglyMeasurable_lDerivProjWassersteinSq hσ μ ν x).norm.aestronglyMeasurable
        (by simpa [Real.norm_eq_abs, sq_abs] using hx)
      have h1 : ‖lDerivRegSlicedWassersteinSq σ μ ν x‖ ≤
          ∫ θ : UnitSphere k, ‖F (x, θ)‖ ∂sphereMeasure k := by
        rw [lDerivRegSlicedWassersteinSq_def]
        exact norm_integral_le_integral_norm fun θ ↦ lDerivProjWassersteinSq σ θ μ ν x
      have h2 := sq_integral_le_integral_sq_of_memLp (sphereMeasure k) hmem
      nlinarith [norm_nonneg (lDerivRegSlicedWassersteinSq σ μ ν x)]
    have h_lhs_int : Integrable (fun x ↦ ‖lDerivRegSlicedWassersteinSq σ μ ν x‖ ^ 2)
        (toMeasure μ) :=
      h_norm_sq_int_prod.integral_prod_left.mono'
        ((hF_sm.integral_prod_right').aestronglyMeasurable.norm.pow 2)
        (by filter_upwards [h_pt_x] with x hx; rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hx)
    calc ∫ x, ‖lDerivRegSlicedWassersteinSq σ μ ν x‖ ^ 2 ∂toMeasure μ
        ≤ ∫ x, (∫ θ : UnitSphere k, ‖F (x, θ)‖ ^ 2 ∂sphereMeasure k) ∂toMeasure μ :=
          integral_mono_ae h_lhs_int h_norm_sq_int_prod.integral_prod_left h_pt_x
      _ = ∫ θ : UnitSphere k, (∫ x, ‖F (x, θ)‖ ^ 2 ∂toMeasure μ) ∂sphereMeasure k :=
          integral_integral_swap h_norm_sq_int_prod
      _ ≤ ∫ _ : UnitSphere k, 2 * (∫ x, ‖x‖ ^ 2 ∂toMeasure μ +
            ∫ y, ‖y‖ ^ 2 ∂toMeasure (gaussianConv σ ν)) ∂sphereMeasure k :=
          integral_mono h_norm_sq_int_prod.integral_prod_right (integrable_const _) fun θ ↦
            integral_norm_sq_lDerivProjWassersteinSq_le hσ θ μ ν (hcont θ)
      _ = 2 * (∫ x, ‖x‖ ^ 2 ∂toMeasure μ + ∫ y, ‖y‖ ^ 2 ∂toMeasure (gaussianConv σ ν)) := by
          rw [integral_const, probReal_univ, one_smul]

/-- Second-moment bound for $D_\mu SW_2^\sigma(\mu, \nu)^2$
whenever $\sigma > 0$. -/
theorem integral_norm_sq_lDerivRegSlicedWassersteinSq_le {k : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (μ ν : P2 k) :
    ∫ x, ‖lDerivRegSlicedWassersteinSq σ μ ν x‖ ^ 2 ∂toMeasure μ ≤
      2 * (∫ x, ‖x‖ ^ 2 ∂toMeasure μ + ∫ y, ‖y‖ ^ 2 ∂toMeasure (gaussianConv σ ν)) :=
  integral_norm_sq_lDerivRegSlicedWassersteinSq_le_of_nonneg hσ.le μ ν fun θ ↦
    (continuous_and_strictMono_cdf_projMeasure_gaussianConv hσ θ μ).1

/-- Existential second-moment bound: for every $\sigma > 0$, there
exists $C > 0$ such that $\int_{\mathbb{R}^k} |D_\mu SW_2^\sigma(\mu, \nu)^2(x)|^2 \, \mu(dx) \le
C (\int_{\mathbb{R}^k} |x|^2 \, \mu(dx) + \int_{\mathbb{R}^k} |y|^2 \, \nu^\sigma(dy))$
for all $\mu, \nu \in \mathcal{P}_2(\mathbb{R}^k)$. -/
theorem exists_const_integral_norm_sq_lDerivRegSlicedWassersteinSq_le {k : ℕ} {σ : ℝ} (hσ : 0 < σ) :
    ∃ C > 0, ∀ (μ ν : P2 k), ∫ x, ‖lDerivRegSlicedWassersteinSq σ μ ν x‖ ^ 2 ∂toMeasure μ ≤
        C * (∫ x, ‖x‖ ^ 2 ∂toMeasure μ + ∫ y, ‖y‖ ^ 2 ∂toMeasure (gaussianConv σ ν)) :=
  ⟨2, by norm_num, fun μ ν ↦ integral_norm_sq_lDerivRegSlicedWassersteinSq_le hσ μ ν⟩

end Papers.arxiv_2209_15028
