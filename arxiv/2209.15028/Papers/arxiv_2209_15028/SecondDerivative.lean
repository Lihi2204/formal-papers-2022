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

public import Papers.arxiv_2209_15028.QuantileDerivative

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Spatial Fréchet Derivative of the Lions Derivative and $L^1(\mu)$ Moment Estimate

This module establishes the spherical-average mixed spatial-measure derivative
$D^2_{x\mu} SW_2^\sigma(\mu, \nu)^2(x)$ when $\sigma > 0$, spatial Fréchet differentiability of
$x \mapsto D_\mu SW_2^\sigma(\mu, \nu)^2(x)$ with its outer-product integral formula and
orthonormal-basis matrix representation, the $L^1(\mu)$ operator-norm
moment bound, and uniform pointwise norm bounds on bounded second-moment
balls.

## Main declarations

- `Papers.arxiv_2209_15028.mixedDerivRegSlicedWassersteinSq`,
  `Papers.arxiv_2209_15028.mixedDerivRegSlicedWassersteinSq_def`,
  `Papers.arxiv_2209_15028.mixedDerivRegSlicedWassersteinSqMatrix`,
  `Papers.arxiv_2209_15028.mixedDerivRegSlicedWassersteinSqMatrix_def`:
  spherical-average and matrix representations of $D^2_{x\mu} SW_2^\sigma(\mu, \nu)^2$.
- `Papers.arxiv_2209_15028.hasFDerivAt_lDerivRegSlicedWassersteinSq`,
  `Papers.arxiv_2209_15028.differentiable_lDerivRegSlicedWassersteinSq`,
  `Papers.arxiv_2209_15028.fderiv_lDerivRegSlicedWassersteinSq_eq`:
  spatial Fréchet differentiability of $D_\mu SW_2^\sigma(\mu, \nu)^2$.
- `Papers.arxiv_2209_15028.toMatrix'_mixedDerivRegSlicedWassersteinSq_eq`,
  `Papers.arxiv_2209_15028.mixedDerivRegSlicedWassersteinSq_apply_ofLp`:
  matrix equivalence in the standard orthonormal basis of $\mathbb{R}^k$.
- `Papers.arxiv_2209_15028.integrable_norm_mixedDerivRegSlicedWassersteinSq`,
  `Papers.arxiv_2209_15028.integral_norm_mixedDerivRegSlicedWassersteinSq_le`,
  `Papers.arxiv_2209_15028.exists_const_integral_norm_mixedDerivRegSlicedWassersteinSq_le`:
  $L^1(\mu)$ integrability and operator-norm moment estimates.
- `Papers.arxiv_2209_15028.exists_bound_norm_lDerivRegSlicedWassersteinSq_of_moment_le`,
  `Papers.arxiv_2209_15028.exists_bound_norm_mixedDerivRegSlicedWassersteinSq_of_moment_le`:
  uniform pointwise norm bounds over bounded second-moment balls and spatial balls $\|x\| \le B$.

## Source correspondence

- `main.tex` (`arXiv:2209.15028`, Section 2, lines 418–445):
  - : `mixedDerivRegSlicedWassersteinSq`,
    `mixedDerivRegSlicedWassersteinSqMatrix`, `hasFDerivAt_lDerivRegSlicedWassersteinSq`,
    `fderiv_lDerivRegSlicedWassersteinSq_eq`.
  - :
    `integral_norm_mixedDerivRegSlicedWassersteinSq_le`,
    `exists_const_integral_norm_mixedDerivRegSlicedWassersteinSq_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Metric Set Topology
open scoped ENNReal NNReal Real RealInnerProductSpace BoundedContinuousFunction
open scoped Matrix.Norms.Frobenius

namespace Papers.arxiv_2209_15028

private abbrev UnitSphere (k : ℕ) := Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1

private abbrev projW2 {k : ℕ} (θ : UnitSphere k) (ρ : P2 k) : TauCeti.WassersteinSpace 2 ℝ :=
  projMeasure θ.1 ρ

private abbrev projConvMeas {k : ℕ} (σ : ℝ) (θ : UnitSphere k) (μ : P2 k) : Measure ℝ :=
  ((projW2 θ (gaussianConv σ μ) : ProbabilityMeasure ℝ) : Measure ℝ)

private abbrev gauss1D (σ : ℝ) : Measure ℝ :=
  gaussianReal 0 (Real.toNNReal (σ ^ 2))

private lemma coe_var_toNNReal_sq (σ : ℝ) : ((Real.toNNReal (σ ^ 2) : ℝ≥0) : ℝ) = σ ^ 2 :=
  Real.coe_toNNReal (σ ^ 2) (sq_nonneg σ)

/-! ### Section 1: Spatial Fréchet Derivative $D^2_{x\mu} SW_2^\sigma(\mu, \nu)^2(x)$ -/

/-- Mixed spatial-measure derivative:
$D^2_{x\mu} SW_2^\sigma(\mu, \nu)^2(x) = \int_{\mathcal{S}^{k-1}}
(1 - \mathbb{E}[(T^\sigma_\theta)'(\theta^\top(x + N_\sigma))]) \, \theta \theta^\top \,
d\theta$. -/
def mixedDerivRegSlicedWassersteinSq {k : ℕ} (σ : ℝ) (μ ν : P2 k)
    (x : EuclideanSpace ℝ (Fin k)) :
    EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k) :=
  ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1,
    (1 - ∫ y, deriv (quantileTransportMap σ θ μ ν)
      (projMap (θ : EuclideanSpace ℝ (Fin k)) x + y)
      ∂gaussianReal 0 (Real.toNNReal (σ ^ 2))) •
      ContinuousLinearMap.smulRight
        (innerSL ℝ (θ : EuclideanSpace ℝ (Fin k)))
        (θ : EuclideanSpace ℝ (Fin k)) ∂sphereMeasure k

/-- Definitional equation for `mixedDerivRegSlicedWassersteinSq`. -/
theorem mixedDerivRegSlicedWassersteinSq_def {k : ℕ} (σ : ℝ) (μ ν : P2 k)
    (x : EuclideanSpace ℝ (Fin k)) :
    mixedDerivRegSlicedWassersteinSq σ μ ν x =
      ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1,
        (1 - ∫ y, deriv (quantileTransportMap σ θ μ ν)
          (projMap (θ : EuclideanSpace ℝ (Fin k)) x + y)
          ∂gaussianReal 0 (Real.toNNReal (σ ^ 2))) •
          ContinuousLinearMap.smulRight
            (innerSL ℝ (θ : EuclideanSpace ℝ (Fin k)))
            (θ : EuclideanSpace ℝ (Fin k)) ∂sphereMeasure k := by
  unfold mixedDerivRegSlicedWassersteinSq; rfl

private lemma opNorm_smulRight_innerSL_sphere_le_one {k : ℕ} (θ : UnitSphere k) :
    ‖ContinuousLinearMap.smulRight (innerSL ℝ θ.1) θ.1‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  have hθ : ‖θ.1‖ = 1 := by simp
  simp only [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, norm_smul,
    Real.norm_eq_abs, hθ, mul_one, one_mul]
  simpa [hθ] using abs_real_inner_le_norm θ.1 v

private lemma measurable_cdf_projConvMeas_pt {k : ℕ} (σ : ℝ) (ρ : P2 k) (b : ℝ) :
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
    have ht : Tendsto (fun n ↦ (projW2 (θs n) (gaussianConv σ ρ) : ProbabilityMeasure ℝ))
        atTop (𝓝 (projW2 θ (gaussianConv σ ρ) : ProbabilityMeasure ℝ)) := by
      rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]; intro f
      have hint (u : UnitSphere k) :
          ∫ z, f z ∂(projW2 u (gaussianConv σ ρ) : ProbabilityMeasure ℝ) =
            ∫ w, f (projMap u.1 w) ∂toMeasure (gaussianConv σ ρ) := by
        rw [toMeasure_projMeasure,
          integral_map (measurable_projMap _).aemeasurable f.continuous.aestronglyMeasurable]
      simp_rw [hint]
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖f‖)
        (fun n ↦ (f.continuous.comp
          (lipschitzWith_projMap (by simp : ‖(θs n).1‖ ≤ 1)).continuous).aestronglyMeasurable)
        (integrable_const _) (fun _ ↦ .of_forall fun w ↦ f.norm_coe_le_norm _)
        (.of_forall fun w ↦ (f.continuous.tendsto _).comp ?_)
      have hinner : Continuous fun u : UnitSphere k ↦ projMap u.1 w := by
        simp only [projMap_def]
        exact continuous_inner.comp (continuous_const.prodMk continuous_subtype_val)
      exact (hinner.tendsto θ).comp hθ
    exact (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp ht) (φ m)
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

private lemma measurable_cdf_projConvMeas_pair {k : ℕ} (σ : ℝ) (ρ : P2 k) :
    Measurable fun p : UnitSphere k × ℝ ↦ cdf (projConvMeas σ p.1 ρ) p.2 := by
  apply measurable_of_Iio; intro c
  have hset : (fun p : UnitSphere k × ℝ ↦ cdf (projConvMeas σ p.1 ρ) p.2) ⁻¹' Iio c =
      ⋃ q : ℚ, {θ : UnitSphere k | cdf (projConvMeas σ θ ρ) (q : ℝ) < c} ×ˢ Iio (q : ℝ) := by
    ext ⟨θ, z⟩; simp only [mem_preimage, mem_Iio, mem_iUnion, mem_prod, mem_ofPred_eq]
    constructor
    · intro hlt
      obtain ⟨δ, hδ_pos, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp
        ((cdf (projConvMeas σ θ ρ)).right_continuous z)
        (c - cdf (projConvMeas σ θ ρ) z) (sub_pos.mpr hlt)
      obtain ⟨q, hzq, hqδ⟩ := exists_rat_btwn (lt_add_of_pos_right z hδ_pos)
      refine ⟨q, ?_, hzq⟩
      have hd := hball hzq.le
        (by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hzq.le)]; linarith)
      rw [Real.dist_eq] at hd; linarith [(le_abs_self _).trans_lt hd]
    · rintro ⟨q, hqc, hzq⟩; exact ((cdf (projConvMeas σ θ ρ)).mono hzq.le).trans_lt hqc
  rw [hset]
  exact MeasurableSet.iUnion fun q : ℚ ↦
    (measurableSet_lt (measurable_cdf_projConvMeas_pt σ ρ q) measurable_const).prod
      measurableSet_Iio

private lemma measurable_quantile_projConvMeas_Ioo {k : ℕ} (σ : ℝ) (ρ : P2 k) :
    Measurable fun q : UnitSphere k × ℝ ↦
      if 0 < q.2 ∧ q.2 < 1 then (projConvMeas σ q.1 ρ).quantile q.2 else 0 := by
  have hp_ioo : MeasurableSet {t : ℝ | 0 < t ∧ t < 1} :=
    (measurableSet_lt measurable_const measurable_id).inter
      (measurableSet_lt measurable_id measurable_const)
  apply measurable_of_Iic; intro b
  have hset : {q : UnitSphere k × ℝ |
      (if 0 < q.2 ∧ q.2 < 1 then (projConvMeas σ q.1 ρ).quantile q.2 else 0) ≤ b} =
      (((Set.univ : Set (UnitSphere k)) ×ˢ {t : ℝ | 0 < t ∧ t < 1}) ∩
        {q : UnitSphere k × ℝ | q.2 ≤ cdf (projConvMeas σ q.1 ρ) b}) ∪
      (((Set.univ : Set (UnitSphere k)) ×ˢ {t : ℝ | 0 < t ∧ t < 1})ᶜ ∩
        {q : UnitSphere k × ℝ | (0 : ℝ) ≤ b}) := by
    ext ⟨θ, t⟩; simp only [mem_ofPred_eq, mem_union, mem_inter_iff, mem_prod, mem_univ,
      true_and, mem_compl_iff]
    by_cases ht : 0 < t ∧ t < 1 <;> simp [ht, Measure.quantile_le_iff]
  change MeasurableSet {q : UnitSphere k × ℝ |
    (if 0 < q.2 ∧ q.2 < 1 then (projConvMeas σ q.1 ρ).quantile q.2 else 0) ≤ b}
  rw [hset]
  refine ((MeasurableSet.univ.prod hp_ioo).inter (measurableSet_le measurable_snd
      ((measurable_cdf_projConvMeas_pair σ ρ).comp
        (measurable_fst.prodMk measurable_const)))).union
    ((MeasurableSet.univ.prod hp_ioo).compl.inter ?_)
  by_cases hb : (0 : ℝ) ≤ b
  · have : {q : UnitSphere k × ℝ | (0 : ℝ) ≤ b} = Set.univ :=
      Set.ext fun _ ↦ iff_of_true hb trivial
    rw [this]; exact MeasurableSet.univ
  · have : {q : UnitSphere k × ℝ | (0 : ℝ) ≤ b} = ∅ :=
      Set.ext fun _ ↦ iff_of_false hb id
    rw [this]; exact MeasurableSet.empty

private lemma measurable_quantileTransportMap_sphere_prod {k : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (μ ν : P2 k) :
    Measurable fun q : (EuclideanSpace ℝ (Fin k) × UnitSphere k) × ℝ ↦
      quantileTransportMap σ q.1.2 μ ν (projMap q.1.2.1 q.1.1 + q.2) := by
  have hm_proj :
      Measurable fun p : EuclideanSpace ℝ (Fin k) × UnitSphere k ↦ projMap p.2.1 p.1 := by
    simp only [projMap_def]
    exact (continuous_inner.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd))).measurable
  have heq : (fun q : (EuclideanSpace ℝ (Fin k) × UnitSphere k) × ℝ ↦
      quantileTransportMap σ q.1.2 μ ν (projMap q.1.2.1 q.1.1 + q.2)) =
      fun q ↦ if 0 < cdf (projConvMeas σ q.1.2 μ) (projMap q.1.2.1 q.1.1 + q.2) ∧
          cdf (projConvMeas σ q.1.2 μ) (projMap q.1.2.1 q.1.1 + q.2) < 1 then
        (projConvMeas σ q.1.2 ν).quantile
          (cdf (projConvMeas σ q.1.2 μ) (projMap q.1.2.1 q.1.1 + q.2)) else 0 := by
    ext q
    have hmem := cdf_projConvMeas_mem_Ioo hσ q.1.2 μ (projMap q.1.2.1 q.1.1 + q.2)
    simp only [hmem.1, hmem.2, and_self, ↓reduceIte, quantileTransportMap_def,
      quantileTransportMap1D_def]
  rw [heq]
  exact (measurable_quantile_projConvMeas_Ioo σ ν).comp
    ((measurable_snd.comp measurable_fst).prodMk
      ((measurable_cdf_projConvMeas_pair σ μ).comp
        ((measurable_snd.comp measurable_fst).prodMk
          ((hm_proj.comp measurable_fst).add measurable_snd))))

private lemma continuous_smulRight_innerSL_sphere {k : ℕ} :
    Continuous fun θ : UnitSphere k ↦
      ContinuousLinearMap.smulRight (innerSL ℝ θ.1) θ.1 := by
  rw [continuous_clm_apply]; intro v
  simp only [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
  exact (Continuous.inner (𝕜 := ℝ) continuous_subtype_val
    (continuous_const (y := v))).smul continuous_subtype_val

private lemma stronglyMeasurable_lDerivProj_sphere {k : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (μ ν : P2 k) (x : EuclideanSpace ℝ (Fin k)) :
    StronglyMeasurable fun θ : UnitSphere k ↦ lDerivProjWassersteinSq σ θ μ ν x := by
  have heq : (fun θ : UnitSphere k ↦ lDerivProjWassersteinSq σ θ μ ν x) =
      fun θ ↦ (projMap θ.1 x - ∫ y, quantileTransportMap σ θ μ ν
        (projMap θ.1 x + y) ∂gauss1D σ) • θ.1 :=
    funext fun θ ↦ lDerivProjWassersteinSq_eq_integral hσ.le θ μ ν x
  rw [heq]
  have hm_proj : Measurable fun θ : UnitSphere k ↦ projMap θ.1 x := by
    simp only [projMap_def]
    exact (continuous_inner.comp (continuous_const.prodMk continuous_subtype_val)).measurable
  have hm_T : Measurable fun p : UnitSphere k × ℝ ↦
      quantileTransportMap σ p.1 μ ν (projMap p.1.1 x + p.2) :=
    (measurable_quantileTransportMap_sphere_prod hσ μ ν).comp
      ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  exact (hm_proj.stronglyMeasurable.sub hm_T.stronglyMeasurable.integral_prod_right').smul
    continuous_subtype_val.stronglyMeasurable

private lemma stronglyMeasurable_mixedDerivProjWassersteinSq {k : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (μ ν : P2 k) (x : EuclideanSpace ℝ (Fin k)) :
    StronglyMeasurable fun θ : UnitSphere k ↦ mixedDerivProjWassersteinSq σ θ μ ν x := by
  have heq : (fun θ : UnitSphere k ↦ mixedDerivProjWassersteinSq σ θ μ ν x) =
      fun θ ↦ (1 - (1 / σ ^ 2) *
        ∫ y, y * quantileTransportMap σ θ μ ν (projMap θ.1 x + y) ∂gauss1D σ) •
        ContinuousLinearMap.smulRight (innerSL ℝ θ.1) θ.1 := by
    ext θ
    rw [mixedDerivProjWassersteinSq_eq_integral hσ.le,
      integral_deriv_quantileTransportMap_add_eq hσ θ μ ν (projMap θ.1 x)]
  rw [heq]
  have hm_T : Measurable fun p : UnitSphere k × ℝ ↦
      p.2 * quantileTransportMap σ p.1 μ ν (projMap p.1.1 x + p.2) :=
    measurable_snd.mul ((measurable_quantileTransportMap_sphere_prod hσ μ ν).comp
      ((measurable_const.prodMk measurable_fst).prodMk measurable_snd))
  exact ((stronglyMeasurable_const.sub
    (hm_T.stronglyMeasurable.integral_prod_right'.const_mul (1 / σ ^ 2)))).smul
    continuous_smulRight_innerSL_sphere.stronglyMeasurable

/-- For $\sigma > 0$, `lDerivRegSlicedWassersteinSq σ μ ν` is Fréchet differentiable at every
$x \in \mathbb{R}^k$ with derivative `mixedDerivRegSlicedWassersteinSq σ μ ν x`. -/
theorem hasFDerivAt_lDerivRegSlicedWassersteinSq {k : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (μ ν : P2 k) (x₀ : EuclideanSpace ℝ (Fin k)) :
    HasFDerivAt (lDerivRegSlicedWassersteinSq σ μ ν)
      (mixedDerivRegSlicedWassersteinSq σ μ ν x₀) x₀ := by
  set B : ℝ := ‖x₀‖ + 1
  obtain ⟨C_T, C_dT, _, _, hbounds⟩ :=
    uniform_sphere_gaussian_moment_bounds hσ μ ν (by positivity : 0 ≤ B)
  have hproj_mem (θ : UnitSphere k) {x : EuclideanSpace ℝ (Fin k)} (hx : x ∈ Metric.ball x₀ 1) :
      projMap θ.1 x ∈ Set.Icc (-B) B := by
    rw [Metric.mem_ball, dist_eq_norm] at hx
    have hθ : ‖θ.1‖ = 1 := by simp
    have habs : |projMap θ.1 x| ≤ B := by
      rw [projMap_def]
      have h1 : |⟪x, θ.1⟫| ≤ ‖x‖ := by simpa [hθ] using abs_real_inner_le_norm x θ.1
      have h2 : ‖x‖ ≤ ‖x₀‖ + ‖x - x₀‖ := by simpa using norm_add_le x₀ (x - x₀)
      dsimp only [B]; linarith
    exact ⟨by linarith [neg_abs_le (projMap θ.1 x)], (le_abs_self _).trans habs⟩
  have hF_int : Integrable (fun θ : UnitSphere k ↦ lDerivProjWassersteinSq σ θ μ ν x₀)
      (sphereMeasure k) := by
    refine Integrable.of_bound
      (stronglyMeasurable_lDerivProj_sphere hσ μ ν x₀).aestronglyMeasurable
      (‖x₀‖ + C_T) (.of_forall fun θ ↦ ?_)
    rw [lDerivProjWassersteinSq_eq_integral hσ.le θ μ ν x₀, norm_smul, Real.norm_eq_abs,
      show ‖θ.1‖ = 1 by simp, mul_one]
    have hθ : ‖θ.1‖ = 1 := by simp
    have h1 : |projMap θ.1 x₀| ≤ ‖x₀‖ := by
      rw [projMap_def]; simpa [hθ] using abs_real_inner_le_norm x₀ θ.1
    have h2 := (hbounds θ (projMap θ.1 x₀)
      (hproj_mem θ (Metric.mem_ball_self zero_lt_one))).1
    linarith [abs_sub (projMap θ.1 x₀)
      (∫ y, quantileTransportMap σ θ μ ν (projMap θ.1 x₀ + y) ∂gauss1D σ)]
  have hF'_bound : ∀ θ : UnitSphere k, ∀ x ∈ Metric.ball x₀ 1,
      ‖mixedDerivProjWassersteinSq σ θ μ ν x‖ ≤ 1 + C_dT := by
    intro θ x hx
    rw [mixedDerivProjWassersteinSq_eq_integral hσ.le θ μ ν x, norm_smul, Real.norm_eq_abs]
    have h1 : |1 - ∫ y, deriv (quantileTransportMap σ θ μ ν) (projMap θ.1 x + y) ∂gauss1D σ| ≤
        1 + C_dT := by
      have h2 := (hbounds θ (projMap θ.1 x) (hproj_mem θ hx)).2
      linarith [abs_sub (1 : ℝ)
        (∫ y, deriv (quantileTransportMap σ θ μ ν) (projMap θ.1 x + y) ∂gauss1D σ),
        abs_one (α := ℝ)]
    have hop := opNorm_smulRight_innerSL_sphere_le_one θ
    nlinarith [norm_nonneg (ContinuousLinearMap.smulRight (innerSL ℝ θ.1) θ.1), abs_nonneg
      (1 - ∫ y, deriv (quantileTransportMap σ θ μ ν) (projMap θ.1 x + y) ∂gauss1D σ)]
  have hder := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (Metric.ball_mem_nhds x₀ zero_lt_one)
    (.of_forall fun x ↦ (stronglyMeasurable_lDerivProj_sphere hσ μ ν x).aestronglyMeasurable)
    hF_int
    (stronglyMeasurable_mixedDerivProjWassersteinSq hσ μ ν x₀).aestronglyMeasurable
    (.of_forall hF'_bound)
    (integrable_const (1 + C_dT))
    (.of_forall fun θ x _ ↦ hasFDerivAt_lDerivProjWassersteinSq hσ θ μ ν x)
  have hfun_eq : lDerivRegSlicedWassersteinSq σ μ ν =
      fun x ↦ ∫ θ : UnitSphere k, lDerivProjWassersteinSq σ θ μ ν x ∂sphereMeasure k :=
    funext (lDerivRegSlicedWassersteinSq_def σ μ ν)
  have hval_eq : mixedDerivRegSlicedWassersteinSq σ μ ν x₀ =
      ∫ θ : UnitSphere k, mixedDerivProjWassersteinSq σ θ μ ν x₀ ∂sphereMeasure k := by
    rw [mixedDerivRegSlicedWassersteinSq_def]
    exact integral_congr_ae (.of_forall fun θ ↦
      (mixedDerivProjWassersteinSq_eq_integral hσ.le θ μ ν x₀).symm)
  rw [hfun_eq, hval_eq]; exact hder

/-- For $\sigma > 0$, `lDerivRegSlicedWassersteinSq σ μ ν` is Fréchet differentiable everywhere on
$\mathbb{R}^k$. -/
theorem differentiable_lDerivRegSlicedWassersteinSq {k : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (μ ν : P2 k) :
    Differentiable ℝ (lDerivRegSlicedWassersteinSq σ μ ν) :=
  fun x ↦ (hasFDerivAt_lDerivRegSlicedWassersteinSq hσ μ ν x).differentiableAt

/-- For $\sigma > 0$, the Fréchet derivative of $D_\mu SW_2^\sigma(\mu, \nu)^2$ at $x$ equals
`mixedDerivRegSlicedWassersteinSq σ μ ν x`. -/
theorem fderiv_lDerivRegSlicedWassersteinSq_eq {k : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (μ ν : P2 k) (x : EuclideanSpace ℝ (Fin k)) :
    fderiv ℝ (lDerivRegSlicedWassersteinSq σ μ ν) x =
      mixedDerivRegSlicedWassersteinSq σ μ ν x :=
  (hasFDerivAt_lDerivRegSlicedWassersteinSq hσ μ ν x).fderiv

/-- Matrix representation of the mixed spatial-measure derivative:
$D^2_{x\mu} SW_2^\sigma(\mu, \nu)^2(x) = \int_{\mathcal{S}^{k-1}}
\theta \theta^\top (1 - \mathbb{E}[(T^\sigma_\theta)'(\theta^\top(x + N_\sigma))]) \, d\theta$. -/
def mixedDerivRegSlicedWassersteinSqMatrix {k : ℕ} (σ : ℝ) (μ ν : P2 k)
    (x : EuclideanSpace ℝ (Fin k)) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j ↦
    ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1,
      (1 - ∫ y, deriv (quantileTransportMap σ θ μ ν)
        (projMap (θ : EuclideanSpace ℝ (Fin k)) x + y)
        ∂gaussianReal 0 (Real.toNNReal (σ ^ 2))) *
        ((θ : EuclideanSpace ℝ (Fin k)).ofLp i *
          (θ : EuclideanSpace ℝ (Fin k)).ofLp j) ∂sphereMeasure k

/-- Definitional equation for `mixedDerivRegSlicedWassersteinSqMatrix`. -/
theorem mixedDerivRegSlicedWassersteinSqMatrix_def {k : ℕ} (σ : ℝ) (μ ν : P2 k)
    (x : EuclideanSpace ℝ (Fin k)) (i j : Fin k) :
    mixedDerivRegSlicedWassersteinSqMatrix σ μ ν x i j =
      ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1,
        (1 - ∫ y, deriv (quantileTransportMap σ θ μ ν)
          (projMap (θ : EuclideanSpace ℝ (Fin k)) x + y)
          ∂gaussianReal 0 (Real.toNNReal (σ ^ 2))) *
          ((θ : EuclideanSpace ℝ (Fin k)).ofLp i *
            (θ : EuclideanSpace ℝ (Fin k)).ofLp j) ∂sphereMeasure k := by
  unfold mixedDerivRegSlicedWassersteinSqMatrix; rfl

private lemma integrable_mixedDerivProjWassersteinSq {k : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (μ ν : P2 k) (x : EuclideanSpace ℝ (Fin k)) :
    Integrable (fun θ : UnitSphere k ↦ mixedDerivProjWassersteinSq σ θ μ ν x)
      (sphereMeasure k) := by
  obtain ⟨_, C_dT, _, _, hbounds⟩ :=
    uniform_sphere_gaussian_moment_bounds hσ μ ν (norm_nonneg x)
  refine Integrable.of_bound
    (stronglyMeasurable_mixedDerivProjWassersteinSq hσ μ ν x).aestronglyMeasurable
    (1 + C_dT) (.of_forall fun θ ↦ ?_)
  rw [mixedDerivProjWassersteinSq_eq_integral hσ.le θ μ ν x, norm_smul, Real.norm_eq_abs]
  have hmem : projMap θ.1 x ∈ Set.Icc (-‖x‖) ‖x‖ := by
    have hθ : ‖θ.1‖ = 1 := by simp
    have h1 : |projMap θ.1 x| ≤ ‖x‖ := by
      rw [projMap_def]; simpa [hθ] using abs_real_inner_le_norm x θ.1
    exact ⟨by linarith [neg_abs_le (projMap θ.1 x)], (le_abs_self _).trans h1⟩
  have h1 : |1 - ∫ y, deriv (quantileTransportMap σ θ μ ν) (projMap θ.1 x + y) ∂gauss1D σ| ≤
      1 + C_dT := by
    have h2 := (hbounds θ (projMap θ.1 x) hmem).2
    linarith [abs_sub (1 : ℝ)
      (∫ y, deriv (quantileTransportMap σ θ μ ν) (projMap θ.1 x + y) ∂gauss1D σ),
      abs_one (α := ℝ)]
  have hop := opNorm_smulRight_innerSL_sphere_le_one θ
  nlinarith [norm_nonneg (ContinuousLinearMap.smulRight (innerSL ℝ θ.1) θ.1), abs_nonneg
    (1 - ∫ y, deriv (quantileTransportMap σ θ μ ν) (projMap θ.1 x + y) ∂gauss1D σ)]

private def opEntryCLM (k : ℕ) (i j : Fin k) :
    (EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k)) →L[ℝ] ℝ :=
  (EuclideanSpace.proj i).comp (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin k))
    (WithLp.toLp 2 (Pi.single j (1 : ℝ))))

private lemma opEntryCLM_apply {k : ℕ} (i j : Fin k)
    (A : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k)) :
    opEntryCLM k i j A = (A (WithLp.toLp 2 (Pi.single j (1 : ℝ)))).ofLp i := rfl

private lemma opEntryCLM_smulRight_innerSL {k : ℕ} (i j : Fin k)
    (θ : EuclideanSpace ℝ (Fin k)) :
    opEntryCLM k i j (ContinuousLinearMap.smulRight (innerSL ℝ θ) θ) =
      θ.ofLp i * θ.ofLp j := by
  rw [opEntryCLM_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, WithLp.ofLp_toLp, single_dotProduct, one_mul, mul_comm]

/-- In the standard orthonormal basis of `EuclideanSpace ℝ (Fin k)`, the matrix of
`mixedDerivRegSlicedWassersteinSq σ μ ν x` equals `mixedDerivRegSlicedWassersteinSqMatrix`. -/
theorem toMatrix'_mixedDerivRegSlicedWassersteinSq_eq {k : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (μ ν : P2 k) (x : EuclideanSpace ℝ (Fin k)) :
    LinearMap.toMatrix' ((WithLp.linearEquiv 2 ℝ (Fin k → ℝ)).toLinearMap.comp
      ((mixedDerivRegSlicedWassersteinSq σ μ ν x).toLinearMap.comp
        (WithLp.linearEquiv 2 ℝ (Fin k → ℝ)).symm.toLinearMap)) =
      mixedDerivRegSlicedWassersteinSqMatrix σ μ ν x := by
  have hint_op : Integrable (fun θ : UnitSphere k ↦ mixedDerivProjWassersteinSq σ θ μ ν x)
      (sphereMeasure k) := integrable_mixedDerivProjWassersteinSq hσ μ ν x
  have heq : (fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1 ↦
      (1 - ∫ y, deriv (quantileTransportMap σ θ μ ν)
        (projMap (θ : EuclideanSpace ℝ (Fin k)) x + y) ∂gauss1D σ) •
        ContinuousLinearMap.smulRight (innerSL ℝ (θ : EuclideanSpace ℝ (Fin k)))
          (θ : EuclideanSpace ℝ (Fin k))) =
      fun θ ↦ mixedDerivProjWassersteinSq σ θ μ ν x :=
    funext fun θ ↦ (mixedDerivProjWassersteinSq_eq_integral hσ.le θ μ ν x).symm
  ext i j
  have hlhs : LinearMap.toMatrix' ((WithLp.linearEquiv 2 ℝ (Fin k → ℝ)).toLinearMap.comp
      ((mixedDerivRegSlicedWassersteinSq σ μ ν x).toLinearMap.comp
        (WithLp.linearEquiv 2 ℝ (Fin k → ℝ)).symm.toLinearMap)) i j =
      opEntryCLM k i j (mixedDerivRegSlicedWassersteinSq σ μ ν x) := rfl
  rw [hlhs, mixedDerivRegSlicedWassersteinSq_def, mixedDerivRegSlicedWassersteinSqMatrix_def, heq,
    ← (opEntryCLM k i j).integral_comp_comm hint_op]
  refine integral_congr_ae (.of_forall fun θ ↦ ?_)
  dsimp only
  rw [mixedDerivProjWassersteinSq_eq_integral hσ.le, map_smul, opEntryCLM_smulRight_innerSL,
    smul_eq_mul]

/-- Coordinate action of `mixedDerivRegSlicedWassersteinSq` agrees with matrix-vector
multiplication by `mixedDerivRegSlicedWassersteinSqMatrix`. -/
theorem mixedDerivRegSlicedWassersteinSq_apply_ofLp {k : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (μ ν : P2 k) (x v : EuclideanSpace ℝ (Fin k)) (i : Fin k) :
    (mixedDerivRegSlicedWassersteinSq σ μ ν x v).ofLp i =
      ((mixedDerivRegSlicedWassersteinSqMatrix σ μ ν x).mulVec v.ofLp) i := by
  rw [← toMatrix'_mixedDerivRegSlicedWassersteinSq_eq hσ μ ν x,
    ← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
  rfl

/-! ### Section 2: $L^1(\mu)$ Operator-Norm Moment Bound -/

private lemma integral_mul_le_sqrt_mul_sqrt {α : Type*} [MeasurableSpace α] (P : Measure α)
    {f g : α → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    |∫ p, f p * g p ∂P| ≤ Real.sqrt (∫ p, f p ^ 2 ∂P) * Real.sqrt (∫ p, g p ^ 2 ∂P) := by
  have hfg : Integrable (fun p ↦ f p * g p) P := hf.integrable_mul hg
  have hnonneg : ∀ t : ℝ, 0 ≤ ∫ p, (t * f p + g p) ^ 2 ∂P :=
    fun t ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hexp (t : ℝ) :
      ∫ p, (t * f p + g p) ^ 2 ∂P =
        t ^ 2 * (∫ p, f p ^ 2 ∂P) + 2 * t * (∫ p, f p * g p ∂P) + (∫ p, g p ^ 2 ∂P) := by
    have h1 : Integrable (fun p ↦ t ^ 2 * f p ^ 2 + 2 * t * (f p * g p)) P :=
      (hf.integrable_sq.const_mul (t ^ 2)).add (hfg.const_mul (2 * t))
    calc ∫ p, (t * f p + g p) ^ 2 ∂P
        = ∫ p, ((t ^ 2 * f p ^ 2 + 2 * t * (f p * g p)) + g p ^ 2) ∂P :=
          integral_congr_ae (.of_forall fun _ ↦ by ring)
      _ = ∫ p, (t ^ 2 * f p ^ 2 + 2 * t * (f p * g p)) ∂P + ∫ p, g p ^ 2 ∂P :=
          integral_add h1 hg.integrable_sq
      _ = _ := by
          rw [integral_add (hf.integrable_sq.const_mul _) (hfg.const_mul _),
            integral_const_mul, integral_const_mul]
  set A : ℝ := ∫ p, f p ^ 2 ∂P
  set B : ℝ := ∫ p, f p * g p ∂P
  set C : ℝ := ∫ p, g p ^ 2 ∂P
  have hA : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
  have hC : 0 ≤ C := integral_nonneg fun _ ↦ sq_nonneg _
  have hdisc : B ^ 2 ≤ A * C := by
    rcases eq_or_lt_of_le hA with hA0 | hApos
    · have hlin : ∀ t : ℝ, 0 ≤ 2 * t * B + C := fun t ↦ by
        have h := hexp t ▸ hnonneg t
        change 0 ≤ t ^ 2 * A + 2 * t * B + C at h
        rw [← hA0, mul_zero, zero_add] at h
        exact h
      by_contra hBne; push Not at hBne
      rw [← hA0, zero_mul] at hBne
      have hB0 : B ≠ 0 := fun h0 ↦ by rw [h0] at hBne; linarith
      have h := hlin (-(C + 1) / (2 * B))
      have hcalc : 2 * (-(C + 1) / (2 * B)) * B + C = -1 := by field_simp [hB0]; ring
      linarith
    · have h := hexp (-B / A) ▸ hnonneg (-B / A)
      change 0 ≤ (-B / A) ^ 2 * A + 2 * (-B / A) * B + C at h
      have hcalc : (-B / A) ^ 2 * A + 2 * (-B / A) * B + C = (A * C - B ^ 2) / A := by
        field_simp [hApos.ne']; ring
      rw [hcalc, div_nonneg_iff] at h
      rcases h with ⟨hnum, _⟩ | ⟨_, hden⟩ <;> linarith
  rw [← Real.sqrt_sq (abs_nonneg B), sq_abs, ← Real.sqrt_mul hA]
  exact Real.sqrt_le_sqrt hdisc

private lemma map_prod_projMap_add_eq {k : ℕ} {σ : ℝ} (hσ : 0 < σ) (θ : UnitSphere k) (μ : P2 k) :
    ((toMeasure μ).prod (gauss1D σ)).map
        (fun p : EuclideanSpace ℝ (Fin k) × ℝ ↦ projMap θ.1 p.1 + p.2) = projConvMeas σ θ μ := by
  unfold projConvMeas projW2
  rw [toMeasure_projMeasure_gaussianConv hσ θ μ, toMeasure_projMeasure, Measure.conv]
  change ((toMeasure μ).prod (gauss1D σ)).map
    ((fun z : ℝ × ℝ ↦ z.1 + z.2) ∘ Prod.map (projMap θ.1) id) = _
  rw [← Measure.map_map measurable_add ((measurable_projMap θ.1).prodMap measurable_id),
    ← Measure.map_prod_map (μa := toMeasure μ) (μc := gauss1D σ)
      (measurable_projMap θ.1) measurable_id, Measure.map_id]

private lemma memLp_quantileTransportMap_prod_gaussian {k : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (θ : UnitSphere k) (μ ν : P2 k) :
    MemLp (fun p : EuclideanSpace ℝ (Fin k) × ℝ ↦
        quantileTransportMap σ θ μ ν (projMap θ.1 p.1 + p.2)) 2
      ((toMeasure μ).prod (gauss1D σ)) := by
  have hm_proj : Measurable fun p : EuclideanSpace ℝ (Fin k) × ℝ ↦ projMap θ.1 p.1 + p.2 :=
    ((measurable_projMap θ.1).comp measurable_fst).add measurable_snd
  have hmem : MemLp (quantileTransportMap σ θ μ ν) 2 (projConvMeas σ θ μ) :=
    memLp_quantileTransportMap_projConvMeas hσ θ μ ν
  exact (memLp_map_measure_iff (measurable_quantileTransportMap σ θ μ ν).aestronglyMeasurable
    hm_proj.aemeasurable).1 ((map_prod_projMap_add_eq hσ θ μ).symm ▸ hmem)

private lemma integral_deriv_quantileTransportMap_proj_le {k : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (θ : UnitSphere k) (μ ν : P2 k) :
    0 ≤ ∫ x, (∫ y, deriv (quantileTransportMap σ θ μ ν)
        (projMap θ.1 x + y) ∂gauss1D σ) ∂toMeasure μ ∧
      ∫ x, (∫ y, deriv (quantileTransportMap σ θ μ ν)
        (projMap θ.1 x + y) ∂gauss1D σ) ∂toMeasure μ ≤
      (1 / σ) * Real.sqrt (∫ y, ‖y‖ ^ 2 ∂toMeasure (gaussianConv σ ν)) := by
  have hnonneg : 0 ≤ ∫ x, (∫ y, deriv (quantileTransportMap σ θ μ ν)
      (projMap θ.1 x + y) ∂gauss1D σ) ∂toMeasure μ :=
    integral_nonneg fun x ↦ integral_nonneg fun y ↦
      deriv_quantileTransportMap_nonneg hσ θ μ ν (projMap θ.1 x + y)
  refine ⟨hnonneg, ?_⟩
  have hstein_x (x : EuclideanSpace ℝ (Fin k)) :
      ∫ y, deriv (quantileTransportMap σ θ μ ν) (projMap θ.1 x + y) ∂gauss1D σ =
        (1 / σ ^ 2) *
          ∫ y, y * quantileTransportMap σ θ μ ν (projMap θ.1 x + y) ∂gauss1D σ :=
    integral_deriv_quantileTransportMap_add_eq hσ θ μ ν (projMap θ.1 x)
  simp_rw [hstein_x]
  rw [integral_const_mul]
  let P : Measure (EuclideanSpace ℝ (Fin k) × ℝ) := (toMeasure μ).prod (gauss1D σ)
  let f : EuclideanSpace ℝ (Fin k) × ℝ → ℝ := fun p ↦ p.2
  let g : EuclideanSpace ℝ (Fin k) × ℝ → ℝ :=
    fun p ↦ quantileTransportMap σ θ μ ν (projMap θ.1 p.1 + p.2)
  have hf_mem : MemLp f 2 P :=
    (memLp_id_gaussianReal' (μ := 0) (v := Real.toNNReal (σ ^ 2)) 2
      ENNReal.ofNat_ne_top).comp_snd (toMeasure μ)
  have hg_mem : MemLp g 2 P := memLp_quantileTransportMap_prod_gaussian hσ θ μ ν
  have hprod_eq : ∫ p, f p * g p ∂P =
      ∫ x, ∫ y, y * quantileTransportMap σ θ μ ν (projMap θ.1 x + y) ∂gauss1D σ ∂toMeasure μ :=
    integral_prod (fun p : EuclideanSpace ℝ (Fin k) × ℝ ↦ f p * g p) (hf_mem.integrable_mul hg_mem)
  rw [← hprod_eq]
  have hcs := integral_mul_le_sqrt_mul_sqrt P hf_mem hg_mem
  have hA_eq : ∫ p, f p ^ 2 ∂P = σ ^ 2 := by
    rw [integral_prod _ (hf_mem.integrable_sq)]
    simp [f, TauCeti.Probability.integral_sq_gaussianReal, coe_var_toNNReal_sq σ]
  have hC_le : ∫ p, g p ^ 2 ∂P ≤ ∫ y, ‖y‖ ^ 2 ∂toMeasure (gaussianConv σ ν) := by
    have hcont := (continuous_and_strictMono_cdf_projMeasure_gaussianConv hσ θ μ).1
    have hm_proj : Measurable fun p : EuclideanSpace ℝ (Fin k) × ℝ ↦ projMap θ.1 p.1 + p.2 :=
      ((measurable_projMap θ.1).comp measurable_fst).add measurable_snd
    calc ∫ p, g p ^ 2 ∂P
        = ∫ z, quantileTransportMap σ θ μ ν z ^ 2 ∂projConvMeas σ θ μ := by
          dsimp only [g]
          rw [← map_prod_projMap_add_eq hσ θ μ, integral_map hm_proj.aemeasurable
            ((measurable_quantileTransportMap σ θ μ ν).pow_const 2).aestronglyMeasurable]
      _ = ∫ w, w ^ 2 ∂projConvMeas σ θ ν := by
          rw [funext (quantileTransportMap_def σ θ μ ν),
            ← map_quantileTransportMap1D_eq
              (μ₁ := projConvMeas σ θ μ) (ν₁ := projConvMeas σ θ ν) hcont,
            integral_map (measurable_quantileTransportMap1D _ _).aemeasurable
              (by fun_prop : Measurable fun w : ℝ ↦ w ^ 2).aestronglyMeasurable]
      _ ≤ ∫ y, ‖y‖ ^ 2 ∂toMeasure (gaussianConv σ ν) :=
          integral_sq_projMeasure_le_secondMoment θ (gaussianConv σ ν)
  rw [hA_eq, Real.sqrt_sq hσ.le] at hcs
  have h1 : ∫ p, f p * g p ∂P ≤
      σ * Real.sqrt (∫ y, ‖y‖ ^ 2 ∂toMeasure (gaussianConv σ ν)) :=
    (le_abs_self _).trans (hcs.trans (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt hC_le) hσ.le))
  calc (1 / σ ^ 2) * ∫ p, f p * g p ∂P
      ≤ (1 / σ ^ 2) * (σ * Real.sqrt (∫ y, ‖y‖ ^ 2 ∂toMeasure (gaussianConv σ ν))) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = (1 / σ) * Real.sqrt (∫ y, ‖y‖ ^ 2 ∂toMeasure (gaussianConv σ ν)) := by
        field_simp [hσ.ne']

private lemma mixedDeriv_integrable_and_integral_le {k : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (μ ν : P2 k) :
    Integrable (fun x ↦ ‖mixedDerivRegSlicedWassersteinSq σ μ ν x‖) (toMeasure μ) ∧
      ∫ x, ‖mixedDerivRegSlicedWassersteinSq σ μ ν x‖ ∂toMeasure μ ≤
        1 + (1 / σ) * Real.sqrt (∫ y, ‖y‖ ^ 2 ∂toMeasure (gaussianConv σ ν)) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hemp : IsEmpty (UnitSphere 0) := ⟨fun θ ↦ by
      have h1 : ‖θ.1‖ = 1 := by simp
      rw [Subsingleton.elim θ.1 0, norm_zero] at h1; exact zero_ne_one h1⟩
    have hzero : ∀ x : EuclideanSpace ℝ (Fin 0), mixedDerivRegSlicedWassersteinSq σ μ ν x = 0 :=
      fun x ↦ by rw [mixedDerivRegSlicedWassersteinSq_def, integral_of_isEmpty]
    refine ⟨?_, ?_⟩
    · simp_rw [hzero, norm_zero]
      exact integrable_zero _ _ _
    · simp_rw [hzero, norm_zero, integral_zero]; positivity
  · have : NeZero k := ⟨hk.ne'⟩
    let I : UnitSphere k → EuclideanSpace ℝ (Fin k) → ℝ := fun θ x ↦
      ∫ y, deriv (quantileTransportMap σ θ μ ν) (projMap θ.1 x + y) ∂gauss1D σ
    have hI_nonneg (θ : UnitSphere k) (x : EuclideanSpace ℝ (Fin k)) : 0 ≤ I θ x :=
      integral_nonneg fun y ↦ deriv_quantileTransportMap_nonneg hσ θ μ ν (projMap θ.1 x + y)
    have hI_score (θ : UnitSphere k) (x : EuclideanSpace ℝ (Fin k)) :
        I θ x = (1 / σ ^ 2) *
          ∫ y, y * quantileTransportMap σ θ μ ν (projMap θ.1 x + y) ∂gauss1D σ :=
      integral_deriv_quantileTransportMap_add_eq hσ θ μ ν (projMap θ.1 x)
    have hI_sm_prod : StronglyMeasurable
        (fun p : EuclideanSpace ℝ (Fin k) × UnitSphere k ↦ I p.2 p.1) := by
      have heq : (fun p : EuclideanSpace ℝ (Fin k) × UnitSphere k ↦ I p.2 p.1) =
          fun p ↦ (1 / σ ^ 2) *
            ∫ y, y * quantileTransportMap σ p.2 μ ν (projMap p.2.1 p.1 + y) ∂gauss1D σ :=
        funext fun p ↦ hI_score p.2 p.1
      rw [heq]
      have hm_T : Measurable fun q : (EuclideanSpace ℝ (Fin k) × UnitSphere k) × ℝ ↦
          q.2 * quantileTransportMap σ q.1.2 μ ν (projMap q.1.2.1 q.1.1 + q.2) :=
        measurable_snd.mul (measurable_quantileTransportMap_sphere_prod hσ μ ν)
      exact hm_T.stronglyMeasurable.integral_prod_right'.const_mul (1 / σ ^ 2)
    have hI_int_x (θ : UnitSphere k) : Integrable (fun x ↦ I θ x) (toMeasure μ) := by
      have hsm : StronglyMeasurable (fun x ↦ I θ x) :=
        hI_sm_prod.comp_measurable (measurable_id.prodMk measurable_const)
      have hf_mem : MemLp (fun p : EuclideanSpace ℝ (Fin k) × ℝ ↦ p.2) 2
          ((toMeasure μ).prod (gauss1D σ)) :=
        (memLp_id_gaussianReal' (μ := 0) (v := Real.toNNReal (σ ^ 2)) 2
          ENNReal.ofNat_ne_top).comp_snd (toMeasure μ)
      have hfg_int := ((hf_mem.integrable_mul
        (memLp_quantileTransportMap_prod_gaussian hσ θ μ ν)).norm.integral_prod_left).const_mul
        (1 / σ ^ 2)
      refine hfg_int.mono' hsm.aestronglyMeasurable (.of_forall fun x ↦ ?_)
      rw [Real.norm_of_nonneg (hI_nonneg θ x), hI_score θ x]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact (le_abs_self _).trans (by
        simpa only [Pi.mul_apply, Real.norm_eq_abs] using abs_integral_le_integral_abs
          (μ := gauss1D σ) (f := fun y ↦ y * quantileTransportMap σ θ μ ν (projMap θ.1 x + y)))
    have hI_int_prod : Integrable
        (fun p : EuclideanSpace ℝ (Fin k) × UnitSphere k ↦ I p.2 p.1)
        ((toMeasure μ).prod (sphereMeasure k)) := by
      rw [integrable_prod_iff' hI_sm_prod.aestronglyMeasurable]
      refine ⟨.of_forall hI_int_x, ?_⟩
      refine (integrable_const ((1 / σ) *
        Real.sqrt (∫ y, ‖y‖ ^ 2 ∂toMeasure (gaussianConv σ ν)))).mono'
        (hI_sm_prod.norm.integral_prod_left' (μ := toMeasure μ)).aestronglyMeasurable
        (.of_forall fun θ ↦ ?_)
      rw [Real.norm_of_nonneg (integral_nonneg fun x ↦ norm_nonneg (I θ x))]
      have heq : (∫ x, ‖I θ x‖ ∂toMeasure μ) = ∫ x, I θ x ∂toMeasure μ :=
        integral_congr_ae (.of_forall fun x ↦ Real.norm_of_nonneg (hI_nonneg θ x))
      rw [heq]; exact (integral_deriv_quantileTransportMap_proj_le hσ θ μ ν).2
    have hI_int_θ (x : EuclideanSpace ℝ (Fin k)) :
        Integrable (fun θ : UnitSphere k ↦ I θ x) (sphereMeasure k) := by
      obtain ⟨_, C_dT, _, _, hbounds⟩ :=
        uniform_sphere_gaussian_moment_bounds hσ μ ν (norm_nonneg x)
      refine (integrable_const C_dT).mono'
        (hI_sm_prod.comp_measurable
          (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        (.of_forall fun θ ↦ ?_)
      have hmem : projMap θ.1 x ∈ Set.Icc (-‖x‖) ‖x‖ := by
        have hθ : ‖θ.1‖ = 1 := by simp
        have h1 : |projMap θ.1 x| ≤ ‖x‖ := by
          rw [projMap_def]; simpa [hθ] using abs_real_inner_le_norm x θ.1
        exact ⟨by linarith [neg_abs_le (projMap θ.1 x)], (le_abs_self _).trans h1⟩
      exact (hbounds θ (projMap θ.1 x) hmem).2
    have hpt_x (x : EuclideanSpace ℝ (Fin k)) :
        ‖mixedDerivRegSlicedWassersteinSq σ μ ν x‖ ≤
          1 + ∫ θ : UnitSphere k, I θ x ∂sphereMeasure k := by
      rw [mixedDerivRegSlicedWassersteinSq_def]
      refine norm_integral_le_integral_norm _ |>.trans ?_
      have hint_lhs : Integrable (fun θ : UnitSphere k ↦
          ‖(1 - I θ x) • ContinuousLinearMap.smulRight (innerSL ℝ θ.1) θ.1‖)
          (sphereMeasure k) :=
        (integrable_mixedDerivProjWassersteinSq hσ μ ν x).norm.congr
          (.of_forall fun θ ↦ by
            dsimp only; rw [mixedDerivProjWassersteinSq_eq_integral hσ.le θ μ ν x])
      calc ∫ θ : UnitSphere k,
            ‖(1 - I θ x) • ContinuousLinearMap.smulRight (innerSL ℝ θ.1) θ.1‖ ∂sphereMeasure k
          ≤ ∫ θ : UnitSphere k, (1 + I θ x) ∂sphereMeasure k := by
            refine integral_mono hint_lhs ((integrable_const (1 : ℝ)).add (hI_int_θ x)) fun θ ↦ ?_
            rw [norm_smul, Real.norm_eq_abs]
            have h1 : |1 - I θ x| ≤ 1 + I θ x := by
              linarith [abs_sub (1 : ℝ) (I θ x), abs_one (α := ℝ),
                abs_of_nonneg (hI_nonneg θ x)]
            have hop := opNorm_smulRight_innerSL_sphere_le_one θ
            nlinarith [norm_nonneg (ContinuousLinearMap.smulRight (innerSL ℝ θ.1) θ.1),
              abs_nonneg (1 - I θ x)]
        _ = 1 + ∫ θ : UnitSphere k, I θ x ∂sphereMeasure k := by
            rw [integral_add (integrable_const (1 : ℝ)) (hI_int_θ x),
              integral_const, probReal_univ, one_smul]
    have h_lhs_int : Integrable (fun x ↦ ‖mixedDerivRegSlicedWassersteinSq σ μ ν x‖)
        (toMeasure μ) := by
      have hsm_prod : StronglyMeasurable
          (fun p : EuclideanSpace ℝ (Fin k) × UnitSphere k ↦
            (1 - I p.2 p.1) • ContinuousLinearMap.smulRight (innerSL ℝ p.2.1) p.2.1) :=
        (stronglyMeasurable_const.sub hI_sm_prod).smul
          (continuous_smulRight_innerSL_sphere.comp continuous_snd).stronglyMeasurable
      have hsm_op : StronglyMeasurable (mixedDerivRegSlicedWassersteinSq σ μ ν) := by
        have heq : mixedDerivRegSlicedWassersteinSq σ μ ν =
            fun x ↦ ∫ θ : UnitSphere k,
              (1 - I θ x) • ContinuousLinearMap.smulRight (innerSL ℝ θ.1) θ.1 ∂sphereMeasure k :=
          funext (mixedDerivRegSlicedWassersteinSq_def σ μ ν)
        rw [heq]; exact hsm_prod.integral_prod_right'
      refine ((integrable_const (1 : ℝ)).add hI_int_prod.integral_prod_left).mono'
        hsm_op.norm.aestronglyMeasurable (.of_forall fun x ↦ ?_)
      rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hpt_x x
    refine ⟨h_lhs_int, ?_⟩
    calc ∫ x, ‖mixedDerivRegSlicedWassersteinSq σ μ ν x‖ ∂toMeasure μ
        ≤ ∫ x, (1 + ∫ θ : UnitSphere k, I θ x ∂sphereMeasure k) ∂toMeasure μ :=
          integral_mono h_lhs_int ((integrable_const (1 : ℝ)).add hI_int_prod.integral_prod_left)
            hpt_x
      _ = 1 + ∫ x, (∫ θ : UnitSphere k, I θ x ∂sphereMeasure k) ∂toMeasure μ := by
          rw [integral_add (integrable_const (1 : ℝ)) hI_int_prod.integral_prod_left,
            integral_const, probReal_univ, one_smul]
      _ = 1 + ∫ θ : UnitSphere k, (∫ x, I θ x ∂toMeasure μ) ∂sphereMeasure k := by
          rw [integral_integral_swap hI_int_prod]
      _ ≤ 1 + ∫ _ : UnitSphere k,
            ((1 / σ) * Real.sqrt (∫ y, ‖y‖ ^ 2 ∂toMeasure (gaussianConv σ ν))) ∂sphereMeasure k :=
          add_le_add_right
            (integral_mono hI_int_prod.integral_prod_right (integrable_const _)
              fun θ ↦ (integral_deriv_quantileTransportMap_proj_le hσ θ μ ν).2) 1
      _ = 1 + (1 / σ) * Real.sqrt (∫ y, ‖y‖ ^ 2 ∂toMeasure (gaussianConv σ ν)) := by
          rw [integral_const, probReal_univ, one_smul]

/-- Integrability of the operator norm of the mixed spatial-measure derivative
$\|D^2_{x\mu} SW_2^\sigma(\mu, \nu)^2(x)\|$ under $\mu$ for $\sigma > 0$. -/
theorem integrable_norm_mixedDerivRegSlicedWassersteinSq {k : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (μ ν : P2 k) :
    Integrable (fun x ↦ ‖mixedDerivRegSlicedWassersteinSq σ μ ν x‖) (toMeasure μ) :=
  (mixedDeriv_integrable_and_integral_le hσ μ ν).1

/-- $L^1(\mu)$ operator-norm moment estimate: for $\sigma > 0$ and
all $\mu, \nu \in \mathcal{P}_2(\mathbb{R}^k)$,
$\int_{\mathbb{R}^k} \|D^2_{x\mu} SW_2^\sigma(\mu, \nu)^2(x)\| \, \mu(dx) \le
1 + \frac{1}{\sigma} \sqrt{\int_{\mathbb{R}^k} \|y\|^2 \, \nu^\sigma(dy)}$. -/
theorem integral_norm_mixedDerivRegSlicedWassersteinSq_le {k : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (μ ν : P2 k) :
    ∫ x, ‖mixedDerivRegSlicedWassersteinSq σ μ ν x‖ ∂toMeasure μ ≤
      1 + (1 / σ) * Real.sqrt (∫ y, ‖y‖ ^ 2 ∂toMeasure (gaussianConv σ ν)) :=
  (mixedDeriv_integrable_and_integral_le hσ μ ν).2

/-- Existential $L^1(\mu)$ operator-norm moment bound: for every
$\sigma > 0$, there exists $C > 0$ such that
$\int_{\mathbb{R}^k} \|D^2_{x\mu} SW_2^\sigma(\mu, \nu)^2(x)\| \, \mu(dx) \le
C \left(1 + \frac{1}{\sigma} \sqrt{\int_{\mathbb{R}^k} \|y\|^2 \, \nu^\sigma(dy)}\right)$
for all $\mu, \nu \in \mathcal{P}_2(\mathbb{R}^k)$. -/
theorem exists_const_integral_norm_mixedDerivRegSlicedWassersteinSq_le {k : ℕ} {σ : ℝ}
    (hσ : 0 < σ) :
    ∃ C > 0, ∀ (μ ν : P2 k),
      ∫ x, ‖mixedDerivRegSlicedWassersteinSq σ μ ν x‖ ∂toMeasure μ ≤
        C * (1 + (1 / σ) * Real.sqrt (∫ y, ‖y‖ ^ 2 ∂toMeasure (gaussianConv σ ν))) :=
  ⟨1, zero_lt_one, fun μ ν ↦ by
    simpa using integral_norm_mixedDerivRegSlicedWassersteinSq_le hσ μ ν⟩

/-! ### Section 3: Uniform Pointwise Norm Bounds on Bounded Second-Moment Balls -/

/-- Uniform pointwise norm bound for $D_\mu SW_2^\sigma(\mu, \nu)^2(x)$ over all
$\mu, \nu \in \mathcal{P}_2(\mathbb{R}^k)$ with bounded second moments and all
$x \in \mathbb{R}^k$ with $\|x\| \le B$. -/
theorem exists_bound_norm_lDerivRegSlicedWassersteinSq_of_moment_le {k : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {M_μ M_ν B : ℝ} (hM_μ : 0 ≤ M_μ) (hM_ν : 0 ≤ M_ν) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (μ ν : P2 k) (x : EuclideanSpace ℝ (Fin k)),
        (∫ u, ‖u‖ ^ 2 ∂toMeasure μ ≤ M_μ) →
        (∫ y, ‖y‖ ^ 2 ∂toMeasure (gaussianConv σ ν) ≤ M_ν) →
        ‖x‖ ≤ B →
        ‖lDerivRegSlicedWassersteinSq σ μ ν x‖ ≤ C := by
  obtain ⟨C_T, _, hC_T, _, hbounds⟩ :=
    uniform_sphere_gaussian_moment_bounds_of_le hσ hM_μ hM_ν hB
  refine ⟨B + C_T, by positivity, fun μ ν x hμ hν hx ↦ ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hemp : IsEmpty (UnitSphere 0) := ⟨fun θ ↦ by
      have h1 : ‖θ.1‖ = 1 := by simp
      rw [Subsingleton.elim θ.1 0, norm_zero] at h1; exact zero_ne_one h1⟩
    have hzero : lDerivRegSlicedWassersteinSq σ μ ν x = 0 := by
      rw [lDerivRegSlicedWassersteinSq_def, integral_of_isEmpty]
    rw [hzero, norm_zero]; positivity
  · have : NeZero k := ⟨hk.ne'⟩
    have hpt : ∀ θ : UnitSphere k, ‖lDerivProjWassersteinSq σ θ μ ν x‖ ≤ B + C_T := by
      intro θ
      have hθ : ‖θ.1‖ = 1 := by simp
      have h1 : |projMap θ.1 x| ≤ B := by
        rw [projMap_def]
        have hcs : |⟪x, θ.1⟫| ≤ ‖x‖ := by simpa [hθ] using abs_real_inner_le_norm x θ.1
        exact hcs.trans hx
      have hmem : projMap θ.1 x ∈ Set.Icc (-B) B :=
        ⟨by linarith [neg_abs_le (projMap θ.1 x)], (le_abs_self _).trans h1⟩
      have h2 := (hbounds μ ν hμ hν θ (projMap θ.1 x) hmem).1
      rw [lDerivProjWassersteinSq_eq_integral hσ.le θ μ ν x, norm_smul, Real.norm_eq_abs, hθ,
        mul_one]
      linarith [abs_sub (projMap θ.1 x)
        (∫ y, quantileTransportMap σ θ μ ν (projMap θ.1 x + y) ∂gauss1D σ)]
    have hint : Integrable (fun θ : UnitSphere k ↦ lDerivProjWassersteinSq σ θ μ ν x)
        (sphereMeasure k) :=
      Integrable.of_bound (stronglyMeasurable_lDerivProj_sphere hσ μ ν x).aestronglyMeasurable
        (B + C_T) (.of_forall hpt)
    calc ‖lDerivRegSlicedWassersteinSq σ μ ν x‖
        = ‖∫ θ : UnitSphere k, lDerivProjWassersteinSq σ θ μ ν x ∂sphereMeasure k‖ := by
            rw [lDerivRegSlicedWassersteinSq_def]
      _ ≤ ∫ θ : UnitSphere k, ‖lDerivProjWassersteinSq σ θ μ ν x‖ ∂sphereMeasure k :=
            norm_integral_le_integral_norm _
      _ ≤ ∫ _ : UnitSphere k, (B + C_T) ∂sphereMeasure k :=
            integral_mono hint.norm (integrable_const _) hpt
      _ = B + C_T := by rw [integral_const, probReal_univ, one_smul]

/-- Uniform pointwise operator-norm bound for $D^2_{x\mu} SW_2^\sigma(\mu, \nu)^2(x)$ over all
$\mu, \nu \in \mathcal{P}_2(\mathbb{R}^k)$ with bounded second moments and all
$x \in \mathbb{R}^k$ with $\|x\| \le B$. -/
theorem exists_bound_norm_mixedDerivRegSlicedWassersteinSq_of_moment_le {k : ℕ} {σ : ℝ}
    (hσ : 0 < σ) {M_μ M_ν B : ℝ} (hM_μ : 0 ≤ M_μ) (hM_ν : 0 ≤ M_ν) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (μ ν : P2 k) (x : EuclideanSpace ℝ (Fin k)),
        (∫ u, ‖u‖ ^ 2 ∂toMeasure μ ≤ M_μ) →
        (∫ y, ‖y‖ ^ 2 ∂toMeasure (gaussianConv σ ν) ≤ M_ν) →
        ‖x‖ ≤ B →
        ‖mixedDerivRegSlicedWassersteinSq σ μ ν x‖ ≤ C := by
  obtain ⟨_, C_dT, _, hC_dT, hbounds⟩ :=
    uniform_sphere_gaussian_moment_bounds_of_le hσ hM_μ hM_ν hB
  refine ⟨1 + C_dT, by positivity, fun μ ν x hμ hν hx ↦ ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hemp : IsEmpty (UnitSphere 0) := ⟨fun θ ↦ by
      have h1 : ‖θ.1‖ = 1 := by simp
      rw [Subsingleton.elim θ.1 0, norm_zero] at h1; exact zero_ne_one h1⟩
    have hzero : mixedDerivRegSlicedWassersteinSq σ μ ν x = 0 := by
      rw [mixedDerivRegSlicedWassersteinSq_def, integral_of_isEmpty]
    rw [hzero, norm_zero]; positivity
  · have : NeZero k := ⟨hk.ne'⟩
    have hpt : ∀ θ : UnitSphere k, ‖mixedDerivProjWassersteinSq σ θ μ ν x‖ ≤ 1 + C_dT := by
      intro θ
      have hθ : ‖θ.1‖ = 1 := by simp
      have h1 : |projMap θ.1 x| ≤ B := by
        rw [projMap_def]
        have hcs : |⟪x, θ.1⟫| ≤ ‖x‖ := by simpa [hθ] using abs_real_inner_le_norm x θ.1
        exact hcs.trans hx
      have hmem : projMap θ.1 x ∈ Set.Icc (-B) B :=
        ⟨by linarith [neg_abs_le (projMap θ.1 x)], (le_abs_self _).trans h1⟩
      have h2 := (hbounds μ ν hμ hν θ (projMap θ.1 x) hmem).2
      rw [mixedDerivProjWassersteinSq_eq_integral hσ.le θ μ ν x, norm_smul, Real.norm_eq_abs]
      have hsc : |1 - ∫ y, deriv (quantileTransportMap σ θ μ ν)
          (projMap θ.1 x + y) ∂gauss1D σ| ≤ 1 + C_dT := by
        linarith [abs_sub (1 : ℝ)
          (∫ y, deriv (quantileTransportMap σ θ μ ν) (projMap θ.1 x + y) ∂gauss1D σ),
          abs_one (α := ℝ)]
      have hop := opNorm_smulRight_innerSL_sphere_le_one θ
      nlinarith [norm_nonneg (ContinuousLinearMap.smulRight (innerSL ℝ θ.1) θ.1),
        abs_nonneg
          (1 - ∫ y, deriv (quantileTransportMap σ θ μ ν) (projMap θ.1 x + y) ∂gauss1D σ)]
    have hval_eq : mixedDerivRegSlicedWassersteinSq σ μ ν x =
        ∫ θ : UnitSphere k, mixedDerivProjWassersteinSq σ θ μ ν x ∂sphereMeasure k := by
      rw [mixedDerivRegSlicedWassersteinSq_def]
      exact integral_congr_ae (.of_forall fun θ ↦
        (mixedDerivProjWassersteinSq_eq_integral hσ.le θ μ ν x).symm)
    calc ‖mixedDerivRegSlicedWassersteinSq σ μ ν x‖
        = ‖∫ θ : UnitSphere k, mixedDerivProjWassersteinSq σ θ μ ν x ∂sphereMeasure k‖ := by
            rw [hval_eq]
      _ ≤ ∫ θ : UnitSphere k, ‖mixedDerivProjWassersteinSq σ θ μ ν x‖ ∂sphereMeasure k :=
            norm_integral_le_integral_norm _
      _ ≤ ∫ _ : UnitSphere k, (1 + C_dT) ∂sphereMeasure k :=
            integral_mono (integrable_mixedDerivProjWassersteinSq hσ μ ν x).norm
              (integrable_const _) hpt
      _ = 1 + C_dT := by rw [integral_const, probReal_univ, one_smul]

end Papers.arxiv_2209_15028
