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

public import Papers.arxiv_2209_15028.QuantileTransport

import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.Probability.Cdf.Density
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts
import TauCeti.Probability.Distributions.Gaussian.Smooth

/-!
# Quantile Transport Derivative, Gaussian Bounds, and Directional Mixed Derivative

This module establishes $C^1$ regularity and monotonicity of the one-dimensional quantile transport
map $T^\sigma_\theta$ for $\sigma > 0$, Gaussian-kernel domination estimates, the Stein
integration-by-parts identity, uniform Gaussian-smoothed moment bounds over unit directions and
bounded second-moment balls, and the spatial Fréchet derivative of the directional Lions
derivative $D_\mu (W_2(\mu^\sigma_\theta, \nu^\sigma_\theta)^2)(x)$.

## Main declarations

- `Papers.arxiv_2209_15028.gaussConvDensity1D`: smooth positive density of a 1D Gaussian
  convolution $m * \mathcal{N}(0, v)$.
- `Papers.arxiv_2209_15028.hasDerivAt_quantileTransportMap`,
  `Papers.arxiv_2209_15028.differentiable_quantileTransportMap`,
  `Papers.arxiv_2209_15028.deriv_quantileTransportMap_nonneg`:
  differentiability and nonnegativity of the derivative of $T^\sigma_\theta$ for $\sigma > 0$.
- `Papers.arxiv_2209_15028.hasDerivAt_integral_quantileTransportMap_add_gaussianReal`,
  `Papers.arxiv_2209_15028.integral_deriv_quantileTransportMap_add_eq`:
  differentiation under the Gaussian kernel and Stein integration-by-parts identity.
- `Papers.arxiv_2209_15028.uniform_sphere_gaussian_moment_bounds_of_le`,
  `Papers.arxiv_2209_15028.uniform_sphere_gaussian_moment_bounds`:
  uniform bounds on $\mathbb{E}[T^\sigma_\theta(z + N_\sigma)]$ and
  $\mathbb{E}[(T^\sigma_\theta)'(z + N_\sigma)]$ on bounded second-moment balls.
- `Papers.arxiv_2209_15028.mixedDerivProjWassersteinSq`,
  `Papers.arxiv_2209_15028.mixedDerivProjWassersteinSq_eq_integral`,
  `Papers.arxiv_2209_15028.hasFDerivAt_lDerivProjWassersteinSq`:
  directional mixed spatial-measure derivative $D^2_{x\mu}(W_2(\mu^\sigma_\theta,
  \nu^\sigma_\theta)^2)(x)$.

## Source correspondence

- `main.tex` (`arXiv:2209.15028`, Section 2, lines 418–445):
  - : `hasDerivAt_quantileTransportMap`,
    `integral_deriv_quantileTransportMap_add_eq`,
    `hasDerivAt_integral_quantileTransportMap_add_gaussianReal`,
    `mixedDerivProjWassersteinSq`, `hasFDerivAt_lDerivProjWassersteinSq`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Metric Set Topology
open scoped ENNReal NNReal Real RealInnerProductSpace

namespace Papers.arxiv_2209_15028

private abbrev UnitSphere (k : ℕ) := Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1

private abbrev projW2 {k : ℕ} (θ : UnitSphere k) (ρ : P2 k) : TauCeti.WassersteinSpace 2 ℝ :=
  projMeasure θ.1 ρ

private abbrev projConvMeas {k : ℕ} (σ : ℝ) (θ : UnitSphere k) (μ : P2 k) : Measure ℝ :=
  ((projW2 θ (gaussianConv σ μ) : ProbabilityMeasure ℝ) : Measure ℝ)

private abbrev gauss1D (σ : ℝ) : Measure ℝ :=
  gaussianReal 0 (Real.toNNReal (σ ^ 2))

private lemma var_toNNReal_sq_ne_zero {σ : ℝ} (hσ : 0 < σ) : Real.toNNReal (σ ^ 2) ≠ 0 := by
  rw [ne_eq, Real.toNNReal_eq_zero, not_le]; positivity

private lemma coe_var_toNNReal_sq (σ : ℝ) : ((Real.toNNReal (σ ^ 2) : ℝ≥0) : ℝ) = σ ^ 2 :=
  Real.coe_toNNReal (σ ^ 2) (sq_nonneg σ)

/-! ### Section 1: Smooth Positive Density and Derivative of $T^\sigma_\theta$ -/

/-- Convolution density $(m * \mathcal{N}(0, v))(w) = \int \varphi_{0, v}(w - u) \, dm(u)$
on $\mathbb{R}$. -/
def gaussConvDensity1D (m : Measure ℝ) (v : ℝ≥0) (w : ℝ) : ℝ :=
  ∫ u, gaussianPDFReal 0 v (w - u) ∂m

private lemma gaussianPDFReal_zero_le_inv_sqrt (v : ℝ≥0) (x : ℝ) :
    gaussianPDFReal 0 v x ≤ (Real.sqrt (2 * π * (v : ℝ)))⁻¹ := by
  rw [gaussianPDFReal_def]
  have h1 : (0 : ℝ) ≤ (Real.sqrt (2 * π * (v : ℝ)))⁻¹ := by positivity
  have h2 : Real.exp (-(x - 0) ^ 2 / (2 * (v : ℝ))) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
  simpa using mul_le_mul_of_nonneg_left h2 h1

private lemma integrable_gaussianPDFReal_sub (m : Measure ℝ) [IsFiniteMeasure m]
    (v : ℝ≥0) (w : ℝ) : Integrable (fun u ↦ gaussianPDFReal 0 v (w - u)) m := by
  refine Integrable.of_bound
    ((TauCeti.Probability.contDiff_gaussianPDFReal (n := 0) 0 v).continuous.comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable
    (Real.sqrt (2 * π * (v : ℝ)))⁻¹ (.of_forall fun u ↦ ?_)
  rw [Real.norm_of_nonneg (gaussianPDFReal_nonneg 0 v _)]
  exact gaussianPDFReal_zero_le_inv_sqrt v _

private lemma gaussConvDensity1D_pos (m : Measure ℝ) [IsProbabilityMeasure m]
    {v : ℝ≥0} (hv : v ≠ 0) (w : ℝ) : 0 < gaussConvDensity1D m v w := by
  unfold gaussConvDensity1D
  have hpos : ∀ u : ℝ, 0 < gaussianPDFReal 0 v (w - u) :=
    fun u ↦ gaussianPDFReal_pos 0 v (w - u) hv
  refine (integral_pos_iff_support_of_nonneg_ae
    (.of_forall fun u ↦ (hpos u).le) (integrable_gaussianPDFReal_sub m v w)).mpr ?_
  have hsupp : Function.support (fun u ↦ gaussianPDFReal 0 v (w - u)) = Set.univ := by
    ext u; simp only [Function.mem_support, ne_eq, Set.mem_univ, iff_true]; exact (hpos u).ne'
  rw [hsupp, measure_univ]; exact zero_lt_one

private lemma gaussConvDensity1D_nonneg (m : Measure ℝ) (v : ℝ≥0) (w : ℝ) :
    0 ≤ gaussConvDensity1D m v w :=
  integral_nonneg fun u ↦ gaussianPDFReal_nonneg 0 v (w - u)

private lemma continuous_gaussConvDensity1D (m : Measure ℝ) [IsFiniteMeasure m] (v : ℝ≥0) :
    Continuous (gaussConvDensity1D m v) := by
  have hcont_u (u : ℝ) : Continuous fun w : ℝ ↦ gaussianPDFReal 0 v (w - u) :=
    (TauCeti.Probability.contDiff_gaussianPDFReal (n := 0) 0 v).continuous.comp
      (continuous_id.sub continuous_const)
  refine continuous_of_dominated
    (bound := fun _ ↦ (Real.sqrt (2 * π * (v : ℝ)))⁻¹)
    (fun w ↦ (by fun_prop : Continuous fun u ↦ gaussianPDFReal 0 v (w - u)).aestronglyMeasurable)
    (fun w ↦ .of_forall fun u ↦ ?_) (integrable_const _) (.of_forall hcont_u)
  rw [Real.norm_of_nonneg (gaussianPDFReal_nonneg 0 v _)]
  exact gaussianPDFReal_zero_le_inv_sqrt v _

private lemma conv_gaussianReal_eq_withDensity (m : Measure ℝ) [IsProbabilityMeasure m]
    {v : ℝ≥0} (hv : v ≠ 0) :
    m ∗ gaussianReal 0 v =
      volume.withDensity (fun w ↦ ENNReal.ofReal (gaussConvDensity1D m v w)) := by
  apply Measure.ext; intro s hs
  rw [withDensity_apply _ hs, Measure.conv,
    Measure.map_apply measurable_add hs, Measure.prod_apply (hs.preimage measurable_add)]
  have hinner (u : ℝ) :
      gaussianReal 0 v (Prod.mk u ⁻¹' ((fun z : ℝ × ℝ ↦ z.1 + z.2) ⁻¹' s)) =
        ∫⁻ w in s, gaussianPDF 0 v (w - u) := by
    have hmeas_pre : MeasurableSet (Prod.mk u ⁻¹' ((fun z : ℝ × ℝ ↦ z.1 + z.2) ⁻¹' s)) :=
      (hs.preimage measurable_add).preimage measurable_prodMk_left
    rw [gaussianReal_of_var_ne_zero 0 hv, withDensity_apply _ hmeas_pre,
      ← lintegral_indicator hmeas_pre, ← lintegral_indicator hs]
    have hcomp : (fun w ↦ s.indicator (fun w ↦ gaussianPDF 0 v (w - u)) w) =
        (fun y ↦ (Prod.mk u ⁻¹' ((fun z : ℝ × ℝ ↦ z.1 + z.2) ⁻¹' s)).indicator
          (gaussianPDF 0 v) y) ∘ (fun w ↦ w - u) := by
      ext w; by_cases hw : w ∈ s <;> simp [hw, add_sub_cancel]
    rw [hcomp]
    exact ((measurePreserving_sub_right volume u).lintegral_comp_emb
      (measurableEmbedding_subRight u) _).symm
  simp_rw [hinner]
  have hm_prod : AEMeasurable
      (Function.uncurry fun (u : ℝ) (w : ℝ) ↦ gaussianPDF 0 v (w - u))
      (m.prod (volume.restrict s)) :=
    ((measurable_gaussianPDF 0 v).comp (measurable_snd.sub measurable_fst)).aemeasurable
  rw [lintegral_lintegral_swap hm_prod]
  refine setLIntegral_congr_fun hs fun w _ ↦ ?_
  rw [gaussConvDensity1D,
    ofReal_integral_eq_lintegral_ofReal (integrable_gaussianPDFReal_sub m v w)
      (.of_forall fun u ↦ gaussianPDFReal_nonneg 0 v (w - u))]
  rfl

private lemma projConvMeas_eq_withDensity {k : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (θ : UnitSphere k) (ρ : P2 k) :
    projConvMeas σ θ ρ =
      volume.withDensity (fun w ↦ ENNReal.ofReal
        (gaussConvDensity1D ((projW2 θ ρ : ProbabilityMeasure ℝ) : Measure ℝ)
          (Real.toNNReal (σ ^ 2)) w)) := by
  unfold projConvMeas; rw [toMeasure_projMeasure_gaussianConv hσ θ ρ]
  exact conv_gaussianReal_eq_withDensity _ (var_toNNReal_sq_ne_zero hσ)

private lemma hasDerivAt_cdf_projConvMeas {k : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (θ : UnitSphere k) (ρ : P2 k) (w : ℝ) :
    HasDerivAt (cdf (projConvMeas σ θ ρ))
      (gaussConvDensity1D ((projW2 θ ρ : ProbabilityMeasure ℝ) : Measure ℝ)
        (Real.toNNReal (σ ^ 2)) w) w := by
  set m : Measure ℝ := ((projW2 θ ρ : ProbabilityMeasure ℝ) : Measure ℝ)
  set v : ℝ≥0 := Real.toNNReal (σ ^ 2)
  exact TauCeti.Probability.hasDerivAt_cdf_of_eq_withDensity
    (projConvMeas_eq_withDensity hσ θ ρ) (continuous_gaussConvDensity1D m v).aemeasurable
    (.of_forall fun z ↦ gaussConvDensity1D_nonneg m v z)
    ((continuous_gaussConvDensity1D m v).continuousAt)

/-- For $\sigma > 0$, the cumulative distribution function of the projected convolved measure
$(\rho^\sigma)_\theta$ takes values strictly inside $(0, 1)$. -/
theorem cdf_projConvMeas_mem_Ioo {k : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1) (ρ : P2 k) (z : ℝ) :
    cdf ((projMeasure (θ : EuclideanSpace ℝ (Fin k)) (gaussianConv σ ρ) :
      ProbabilityMeasure ℝ) : Measure ℝ) z ∈ Set.Ioo (0 : ℝ) 1 := by
  have hmono := (continuous_and_strictMono_cdf_projMeasure_gaussianConv hσ θ ρ).2
  exact ⟨(cdf_nonneg _ (z - 1)).trans_lt (hmono (by linarith)),
    (hmono (by linarith : z < z + 1)).trans_le (cdf_le_one _ (z + 1))⟩

private lemma hasDerivAt_quantile_projConvMeas {k : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (θ : UnitSphere k) (ν : P2 k) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (projConvMeas σ θ ν).quantile
      (gaussConvDensity1D ((projW2 θ ν : ProbabilityMeasure ℝ) : Measure ℝ)
        (Real.toNNReal (σ ^ 2)) ((projConvMeas σ θ ν).quantile t))⁻¹ t := by
  have ⟨hcont, hmono⟩ := continuous_and_strictMono_cdf_projMeasure_gaussianConv hσ θ ν
  have hcont_q : ContinuousAt (projConvMeas σ θ ν).quantile t :=
    ((projConvMeas σ θ ν).continuousOn_quantile
      (hmono.strictMonoOn _)).continuousAt (Ioo_mem_nhds ht.1 ht.2)
  have hder := hasDerivAt_cdf_projConvMeas hσ θ ν ((projConvMeas σ θ ν).quantile t)
  have hne : gaussConvDensity1D ((projW2 θ ν : ProbabilityMeasure ℝ) : Measure ℝ)
      (Real.toNNReal (σ ^ 2)) ((projConvMeas σ θ ν).quantile t) ≠ 0 :=
    (gaussConvDensity1D_pos _ (var_toNNReal_sq_ne_zero hσ) _).ne'
  have hinv : ∀ᶠ y in 𝓝 t, cdf (projConvMeas σ θ ν) ((projConvMeas σ θ ν).quantile y) = y := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with y hy
    exact Measure.cdf_quantile _ hcont hy.1 hy.2
  exact hder.of_local_left_inverse hcont_q hne hinv

/-- For $\sigma > 0$, the quantile transport map $T^\sigma_\theta$ is differentiable at every
$z \in \mathbb{R}$ with derivative
$f_{\mu^\sigma_\theta}(z) / f_{\nu^\sigma_\theta}(T^\sigma_\theta(z))$. -/
theorem hasDerivAt_quantileTransportMap {k : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1) (μ ν : P2 k) (z : ℝ) :
    HasDerivAt (quantileTransportMap σ θ μ ν)
      (gaussConvDensity1D ((projMeasure (θ : EuclideanSpace ℝ (Fin k)) μ :
          ProbabilityMeasure ℝ) : Measure ℝ) (Real.toNNReal (σ ^ 2)) z /
        gaussConvDensity1D ((projMeasure (θ : EuclideanSpace ℝ (Fin k)) ν :
          ProbabilityMeasure ℝ) : Measure ℝ) (Real.toNNReal (σ ^ 2))
        (quantileTransportMap σ θ μ ν z)) z := by
  have hq := hasDerivAt_quantile_projConvMeas hσ θ ν (cdf_projConvMeas_mem_Ioo hσ θ μ z)
  have hc := hasDerivAt_cdf_projConvMeas hσ θ μ z
  have hcomp : quantileTransportMap σ θ μ ν =
      (projConvMeas σ θ ν).quantile ∘ cdf (projConvMeas σ θ μ) := by
    ext x; rw [quantileTransportMap_def, quantileTransportMap1D_def]; rfl
  rw [hcomp]
  convert hq.comp z hc using 1
  rw [div_eq_inv_mul]; rfl

/-- For $\sigma > 0$, `quantileTransportMap σ θ μ ν` is differentiable everywhere on
$\mathbb{R}$. -/
theorem differentiable_quantileTransportMap {k : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1) (μ ν : P2 k) :
    Differentiable ℝ (quantileTransportMap σ θ μ ν) :=
  fun z ↦ (hasDerivAt_quantileTransportMap hσ θ μ ν z).differentiableAt

/-- For $\sigma > 0$, the derivative of $T^\sigma_\theta$ is nonnegative everywhere on
$\mathbb{R}$. -/
theorem deriv_quantileTransportMap_nonneg {k : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1) (μ ν : P2 k) (z : ℝ) :
    0 ≤ deriv (quantileTransportMap σ θ μ ν) z := by
  rw [(hasDerivAt_quantileTransportMap hσ θ μ ν z).deriv]
  exact div_nonneg
    (gaussConvDensity1D_nonneg _ (Real.toNNReal (σ ^ 2)) z)
    (gaussConvDensity1D_nonneg _ (Real.toNNReal (σ ^ 2)) (quantileTransportMap σ θ μ ν z))

private lemma monotone_quantileTransportMap {k : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (θ : UnitSphere k) (μ ν : P2 k) : Monotone (quantileTransportMap σ θ μ ν) :=
  monotone_of_deriv_nonneg (differentiable_quantileTransportMap hσ θ μ ν)
    (deriv_quantileTransportMap_nonneg hσ θ μ ν)

/-! ### Section 2: Gaussian Kernel Domination and Stein Integration by Parts -/

private lemma mul_abs_le_half_sq_add_div {f p a : ℝ} (hf : 0 < f) :
    p * |a| ≤ (1 / 2 : ℝ) * (f * a ^ 2) + (1 / 2 : ℝ) * (p ^ 2 / f) := by
  have hsq : 0 ≤ (f * |a| - p) ^ 2 := sq_nonneg _
  rw [sub_sq, mul_pow, sq_abs] at hsq
  have hinv := mul_le_mul_of_nonneg_left
    (show 2 * f * (p * |a|) ≤ f * (f * a ^ 2) + p ^ 2 by linarith) (inv_pos.mpr hf).le
  have hcancel : f⁻¹ * f = 1 := inv_mul_cancel₀ hf.ne'
  calc p * |a| = (1 / 2 : ℝ) * (f⁻¹ * (2 * f * (p * |a|))) := by
        rw [← mul_assoc (f⁻¹), ← mul_assoc (f⁻¹) 2 f, mul_comm (f⁻¹) 2, mul_assoc 2,
          hcancel, mul_one]; ring
    _ ≤ (1 / 2 : ℝ) * (f⁻¹ * (f * (f * a ^ 2) + p ^ 2)) :=
        mul_le_mul_of_nonneg_left hinv (by norm_num)
    _ = (1 / 2 : ℝ) * (f * a ^ 2) + (1 / 2 : ℝ) * (p ^ 2 / f) := by
        rw [mul_add, ← mul_assoc (f⁻¹) f, hcancel, one_mul, div_eq_mul_inv]; ring

private lemma sub_sq_mul_exp_neg_div_eight_le {σ B w z : ℝ} (hσ : 0 < σ)
    (hz : z ∈ Set.Icc (-B) B) :
    (w - z) ^ 2 * Real.exp (-(w ^ 2 / (8 * σ ^ 2))) ≤
      (32 * σ ^ 2 + 2 * B ^ 2) * Real.exp (-(w ^ 2 / (16 * σ ^ 2))) := by
  have ht : w ^ 2 / (16 * σ ^ 2) ≤ Real.exp (w ^ 2 / (16 * σ ^ 2)) := by
    linarith [Real.add_one_le_exp (w ^ 2 / (16 * σ ^ 2))]
  have hprod : Real.exp (-(w ^ 2 / (8 * σ ^ 2))) =
      Real.exp (-(w ^ 2 / (16 * σ ^ 2))) * Real.exp (-(w ^ 2 / (16 * σ ^ 2))) := by
    rw [← Real.exp_add]; congr 1; ring
  have hw_exp : w ^ 2 * Real.exp (-(w ^ 2 / (8 * σ ^ 2))) ≤
      16 * σ ^ 2 * Real.exp (-(w ^ 2 / (16 * σ ^ 2))) := by
    rw [hprod]
    have h1 : Real.exp (w ^ 2 / (16 * σ ^ 2)) * Real.exp (-(w ^ 2 / (16 * σ ^ 2))) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have h2 := mul_le_mul_of_nonneg_right ht (Real.exp_nonneg (-(w ^ 2 / (16 * σ ^ 2))))
    rw [h1] at h2
    have h3 := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right h2 (Real.exp_nonneg (-(w ^ 2 / (16 * σ ^ 2)))))
      (by positivity : 0 ≤ 16 * σ ^ 2)
    have hcancel : (16 * σ ^ 2) * (w ^ 2 / (16 * σ ^ 2) *
        Real.exp (-(w ^ 2 / (16 * σ ^ 2))) * Real.exp (-(w ^ 2 / (16 * σ ^ 2)))) =
        w ^ 2 * (Real.exp (-(w ^ 2 / (16 * σ ^ 2))) * Real.exp (-(w ^ 2 / (16 * σ ^ 2)))) := by
      field_simp [hσ.ne']
    linarith
  have hexp_mono : Real.exp (-(w ^ 2 / (8 * σ ^ 2))) ≤ Real.exp (-(w ^ 2 / (16 * σ ^ 2))) := by
    refine Real.exp_le_exp.mpr (neg_le_neg ?_)
    exact div_le_div_of_nonneg_left (sq_nonneg w) (by positivity) (by nlinarith [sq_pos_of_pos hσ])
  have hz_sq : z ^ 2 ≤ B ^ 2 := by nlinarith [hz.1, hz.2]
  have hwz : (w - z) ^ 2 ≤ 2 * w ^ 2 + 2 * B ^ 2 := by nlinarith [sq_nonneg (w + z)]
  have h1 := mul_le_mul_of_nonneg_right hwz (Real.exp_nonneg (-(w ^ 2 / (8 * σ ^ 2))))
  nlinarith [sq_nonneg B, Real.exp_nonneg (-(w ^ 2 / (16 * σ ^ 2)))]

private lemma integrable_sq_projMeasure_toMeasure {k : ℕ} (θ : UnitSphere k) (ρ : P2 k) :
    Integrable (fun u : ℝ ↦ u ^ 2) ((projW2 θ ρ : ProbabilityMeasure ℝ) : Measure ℝ) := by
  rw [toMeasure_projMeasure,
    integrable_map_measure (by fun_prop : Measurable fun u : ℝ ↦ u ^ 2).aestronglyMeasurable
      (measurable_projMap θ.1).aemeasurable]
  refine (integrable_norm_sq_toMeasure ρ).mono'
    ((by fun_prop : Measurable fun u : ℝ ↦ u ^ 2).comp
      (measurable_projMap θ.1)).aestronglyMeasurable
    (.of_forall fun x ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [Real.norm_of_nonneg (sq_nonneg _), projMap_def, ← sq_abs]
  have hθ : ‖θ.1‖ = 1 := by simp
  exact sq_le_sq.mpr (by rw [abs_abs, abs_norm]; simpa [hθ] using abs_real_inner_le_norm x θ.1)

/-- The second moment of the projected measure $\rho_\theta$ is bounded above by the second
moment of $\rho$ for every unit direction $\theta \in \mathcal{S}^{k-1}$. -/
theorem integral_sq_projMeasure_le_secondMoment {k : ℕ}
    (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1) (ρ : P2 k) :
    ∫ u, u ^ 2 ∂((projMeasure (θ : EuclideanSpace ℝ (Fin k)) ρ :
      ProbabilityMeasure ℝ) : Measure ℝ) ≤
      ∫ y, ‖y‖ ^ 2 ∂toMeasure ρ := by
  have hm_sq : Integrable (fun x : EuclideanSpace ℝ (Fin k) ↦ projMap θ.1 x ^ 2) (toMeasure ρ) := by
    have h := integrable_sq_projMeasure_toMeasure θ ρ
    rw [toMeasure_projMeasure,
      integrable_map_measure (by fun_prop : Measurable fun u : ℝ ↦ u ^ 2).aestronglyMeasurable
        (measurable_projMap θ.1).aemeasurable] at h
    exact h
  rw [toMeasure_projMeasure,
    integral_map (measurable_projMap θ.1).aemeasurable
      (by fun_prop : Measurable fun u : ℝ ↦ u ^ 2).aestronglyMeasurable]
  refine integral_mono hm_sq (integrable_norm_sq_toMeasure ρ) fun x ↦ ?_
  rw [projMap_def, ← sq_abs]
  have hθ : ‖θ.1‖ = 1 := by simp
  exact sq_le_sq.mpr (by rw [abs_abs, abs_norm]; simpa [hθ] using abs_real_inner_le_norm x θ.1)

private def gaussianDensityRatioConst (M σ B : ℝ) : ℝ :=
  let R := Real.sqrt (2 * M) + 1
  let c₀ := (Real.sqrt (2 * π * σ ^ 2))⁻¹ * Real.exp (-(3 * R ^ 2 / (2 * σ ^ 2)))
  let c := (1 / 2 : ℝ) * c₀
  ((Real.sqrt (2 * π * σ ^ 2))⁻¹ ^ 2 * Real.exp (7 * B ^ 2 / σ ^ 2)) / c

private lemma gaussianDensityRatioConst_pos {M σ B : ℝ} (hσ : 0 < σ) :
    0 < gaussianDensityRatioConst M σ B := by
  dsimp only [gaussianDensityRatioConst]; positivity

private lemma gaussianPDFReal_sq_div_density_le {m : Measure ℝ} [IsProbabilityMeasure m]
    (hm2 : Integrable (fun u : ℝ ↦ u ^ 2) m) {M : ℝ} (hM_nonneg : 0 ≤ M)
    (hM : ∫ u, u ^ 2 ∂m ≤ M) {σ : ℝ} (hσ : 0 < σ) {B : ℝ} (_hB : 0 ≤ B)
    {z : ℝ} (hz : z ∈ Set.Icc (-B) B) (w : ℝ) :
    gaussianPDFReal 0 (Real.toNNReal (σ ^ 2)) (w - z) ^ 2 /
      gaussConvDensity1D m (Real.toNNReal (σ ^ 2)) w ≤
      gaussianDensityRatioConst M σ B * Real.exp (-(w ^ 2 / (8 * σ ^ 2))) := by
  set R : ℝ := Real.sqrt (2 * M) + 1
  have hR_pos : 0 < R := by positivity
  have hR_sq : 2 * M < R ^ 2 := by
    dsimp only [R]
    have hsq : Real.sqrt (2 * M) ^ 2 = 2 * M := Real.sq_sqrt (by positivity)
    nlinarith [Real.sqrt_nonneg (2 * M)]
  let A : Set ℝ := Set.Icc (-R) R
  have hA_meas : MeasurableSet A := measurableSet_Icc
  have hAc_bound : R ^ 2 * m.real Aᶜ ≤ M := by
    have h1 : ∫ u in Aᶜ, R ^ 2 ∂m ≤ ∫ u in Aᶜ, u ^ 2 ∂m := by
      refine setIntegral_mono_on (integrableOn_const (measure_ne_top m Aᶜ))
        hm2.integrableOn hA_meas.compl fun u hu ↦ ?_
      simp only [A, Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le] at hu
      rcases hu with hlt | hgt <;> nlinarith
    have h2 : ∫ u in Aᶜ, u ^ 2 ∂m ≤ ∫ u, u ^ 2 ∂m :=
      setIntegral_le_integral hm2 (.of_forall fun _ ↦ sq_nonneg _)
    rw [setIntegral_const, smul_eq_mul, mul_comm] at h1
    exact h1.trans (h2.trans hM)
  have hA_half : (1 / 2 : ℝ) ≤ m.real A := by
    have hcomp : m.real A + m.real Aᶜ = 1 := by
      rw [← measureReal_union disjoint_compl_right hA_meas.compl
        (measure_ne_top m A) (measure_ne_top m Aᶜ), Set.union_compl_self, probReal_univ]
    have hAc_le : m.real Aᶜ ≤ 1 / 2 := by nlinarith [sq_pos_of_pos hR_pos]
    linarith
  set v : ℝ≥0 := Real.toNNReal (σ ^ 2)
  have hv_coe : (v : ℝ) = σ ^ 2 := coe_var_toNNReal_sq σ
  set c₀ : ℝ := (Real.sqrt (2 * π * σ ^ 2))⁻¹ * Real.exp (-(3 * R ^ 2 / (2 * σ ^ 2)))
  set c : ℝ := (1 / 2 : ℝ) * c₀
  have hc₀_pos : 0 < c₀ := by positivity
  have hc_pos : 0 < c := by positivity
  have hlow : c * Real.exp (-(3 * w ^ 2 / (4 * σ ^ 2))) ≤ gaussConvDensity1D m v w := by
    have hpt : ∀ u ∈ A,
        c₀ * Real.exp (-(3 * w ^ 2 / (4 * σ ^ 2))) ≤ gaussianPDFReal 0 v (w - u) := by
      intro u hu; simp only [A, Set.mem_Icc] at hu
      have hu_sq : u ^ 2 ≤ R ^ 2 := by nlinarith [hu.1, hu.2]
      have hquad : (w - u) ^ 2 ≤ (3 / 2 : ℝ) * w ^ 2 + 3 * R ^ 2 := by
        nlinarith [sq_nonneg (w + 2 * u)]
      rw [gaussianPDFReal_def]; simp only [hv_coe, sub_zero]
      have hexp : -(3 * R ^ 2 / (2 * σ ^ 2)) + -(3 * w ^ 2 / (4 * σ ^ 2)) ≤
          -(w - u) ^ 2 / (2 * σ ^ 2) := by
        refine le_of_mul_le_mul_right ?_ (by positivity : 0 < 4 * σ ^ 2)
        have h1 : (-(3 * R ^ 2 / (2 * σ ^ 2)) + -(3 * w ^ 2 / (4 * σ ^ 2))) * (4 * σ ^ 2) =
            -6 * R ^ 2 - 3 * w ^ 2 := by field_simp [hσ.ne']; ring
        have h2 : (-(w - u) ^ 2 / (2 * σ ^ 2)) * (4 * σ ^ 2) = -2 * (w - u) ^ 2 := by
          field_simp [hσ.ne']; ring
        linarith
      calc c₀ * Real.exp (-(3 * w ^ 2 / (4 * σ ^ 2)))
          = (Real.sqrt (2 * π * σ ^ 2))⁻¹ *
              Real.exp (-(3 * R ^ 2 / (2 * σ ^ 2)) + -(3 * w ^ 2 / (4 * σ ^ 2))) := by
            dsimp only [c₀]; rw [Real.exp_add]; ring
        _ ≤ (Real.sqrt (2 * π * σ ^ 2))⁻¹ * Real.exp (-(w - u) ^ 2 / (2 * σ ^ 2)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by positivity)
    have hnonneg_c : 0 ≤ c₀ * Real.exp (-(3 * w ^ 2 / (4 * σ ^ 2))) := by positivity
    calc c * Real.exp (-(3 * w ^ 2 / (4 * σ ^ 2)))
        ≤ m.real A * (c₀ * Real.exp (-(3 * w ^ 2 / (4 * σ ^ 2)))) := by
          simpa only [c, c₀, mul_assoc] using mul_le_mul_of_nonneg_right hA_half hnonneg_c
      _ = ∫ _ in A, c₀ * Real.exp (-(3 * w ^ 2 / (4 * σ ^ 2))) ∂m := by
          rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ u in A, gaussianPDFReal 0 v (w - u) ∂m :=
          setIntegral_mono_on (integrableOn_const (measure_ne_top m A))
            (integrable_gaussianPDFReal_sub m v w).integrableOn hA_meas hpt
      _ ≤ gaussConvDensity1D m v w :=
          setIntegral_le_integral (integrable_gaussianPDFReal_sub m v w)
            (.of_forall fun u ↦ gaussianPDFReal_nonneg 0 v (w - u))
  have hz_sq : z ^ 2 ≤ B ^ 2 := by nlinarith [hz.1, hz.2]
  have hnum_eq : gaussianPDFReal 0 v (w - z) ^ 2 =
      (Real.sqrt (2 * π * σ ^ 2))⁻¹ ^ 2 * Real.exp (-(w - z) ^ 2 / σ ^ 2) := by
    rw [gaussianPDFReal_def]; simp only [hv_coe, sub_zero]
    rw [mul_pow, ← Real.exp_nat_mul]; congr 2; field_simp; ring
  have hquad : -(w - z) ^ 2 / σ ^ 2 ≤ 7 * B ^ 2 / σ ^ 2 + -(3 * w ^ 2 / (4 * σ ^ 2)) +
      -(w ^ 2 / (8 * σ ^ 2)) := by
    have hpoly : (3 / 4 : ℝ) * w ^ 2 + (1 / 8 : ℝ) * w ^ 2 - 7 * B ^ 2 ≤ (w - z) ^ 2 := by
      nlinarith [sq_nonneg (w - 8 * z)]
    rw [div_le_iff₀ (sq_pos_of_pos hσ)]
    have hclear : (7 * B ^ 2 / σ ^ 2 + -(3 * w ^ 2 / (4 * σ ^ 2)) +
        -(w ^ 2 / (8 * σ ^ 2))) * σ ^ 2 =
        7 * B ^ 2 - (3 / 4 : ℝ) * w ^ 2 - (1 / 8 : ℝ) * w ^ 2 := by field_simp [hσ.ne']; ring
    linarith
  have hnum_le : gaussianPDFReal 0 v (w - z) ^ 2 ≤
      (Real.sqrt (2 * π * σ ^ 2))⁻¹ ^ 2 * Real.exp (7 * B ^ 2 / σ ^ 2) *
        Real.exp (-(3 * w ^ 2 / (4 * σ ^ 2))) * Real.exp (-(w ^ 2 / (8 * σ ^ 2))) := by
    rw [hnum_eq]
    calc (Real.sqrt (2 * π * σ ^ 2))⁻¹ ^ 2 * Real.exp (-(w - z) ^ 2 / σ ^ 2)
        ≤ (Real.sqrt (2 * π * σ ^ 2))⁻¹ ^ 2 *
            Real.exp (7 * B ^ 2 / σ ^ 2 + -(3 * w ^ 2 / (4 * σ ^ 2)) +
              -(w ^ 2 / (8 * σ ^ 2))) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hquad) (by positivity)
      _ = _ := by rw [Real.exp_add, Real.exp_add]; ring
  have hden_pos : 0 < c * Real.exp (-(3 * w ^ 2 / (4 * σ ^ 2))) := by positivity
  calc gaussianPDFReal 0 v (w - z) ^ 2 / gaussConvDensity1D m v w
      ≤ gaussianPDFReal 0 v (w - z) ^ 2 / (c * Real.exp (-(3 * w ^ 2 / (4 * σ ^ 2)))) :=
        div_le_div_of_nonneg_left (sq_nonneg _) hden_pos hlow
    _ ≤ ((Real.sqrt (2 * π * σ ^ 2))⁻¹ ^ 2 * Real.exp (7 * B ^ 2 / σ ^ 2) *
          Real.exp (-(3 * w ^ 2 / (4 * σ ^ 2))) * Real.exp (-(w ^ 2 / (8 * σ ^ 2)))) /
          (c * Real.exp (-(3 * w ^ 2 / (4 * σ ^ 2)))) :=
        div_le_div_of_nonneg_right hnum_le hden_pos.le
    _ = gaussianDensityRatioConst M σ B * Real.exp (-(w ^ 2 / (8 * σ ^ 2))) := by
        dsimp only [gaussianDensityRatioConst, c, c₀, R]
        have hexp_ne : Real.exp (-(3 * w ^ 2 / (4 * σ ^ 2))) ≠ 0 := Real.exp_ne_zero _
        field_simp [hc_pos.ne', hexp_ne]

private lemma integrable_exp_neg_div_sq {σ : ℝ} (hσ : 0 < σ) {a : ℝ} (ha : 0 < a) :
    Integrable (fun w : ℝ ↦ Real.exp (-(w ^ 2 / (a * σ ^ 2)))) volume := by
  set v₀ : ℝ≥0 := Real.toNNReal ((a / 2) * σ ^ 2)
  have hv₀ : v₀ ≠ 0 := by rw [ne_eq, Real.toNNReal_eq_zero, not_le]; positivity
  have hv₀_coe : (v₀ : ℝ) = (a / 2) * σ ^ 2 := Real.coe_toNNReal _ (by positivity)
  refine ((integrable_gaussianPDFReal 0 v₀).const_mul (Real.sqrt (2 * π * (v₀ : ℝ)))).congr
    (.of_forall fun w ↦ ?_)
  rw [gaussianPDFReal_def]; dsimp only
  rw [sub_zero, ← mul_assoc,
    mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr (by positivity)), one_mul, hv₀_coe]
  congr 1; field_simp [hσ.ne', ha.ne']

/-- For $\sigma > 0$, the quantile transport map $T^\sigma_\theta$ belongs to
$L^2((\mu^\sigma)_\theta)$. -/
theorem memLp_quantileTransportMap_projConvMeas {k : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1) (μ ν : P2 k) :
    MemLp (quantileTransportMap σ θ μ ν) 2
      ((projMeasure (θ : EuclideanSpace ℝ (Fin k)) (gaussianConv σ μ) :
        ProbabilityMeasure ℝ) : Measure ℝ) := by
  have hcont := (continuous_and_strictMono_cdf_projMeasure_gaussianConv hσ θ μ).1
  have hmap := map_quantileTransportMap1D_eq
    (μ₁ := projConvMeas σ θ μ) (ν₁ := projConvMeas σ θ ν) hcont
  have h_id : MemLp (fun u : ℝ ↦ u) 2 (projConvMeas σ θ ν) := by
    have hm := (projW2 θ (gaussianConv σ ν)).hasFiniteMoment
    rw [TauCeti.hasFiniteMoment_def] at hm
    obtain ⟨x₀, hx₀⟩ := hm
    have h0 : MemLp (fun u : ℝ ↦ u - x₀) 2 (projConvMeas σ θ ν) :=
      (memLp_congr_eNorm (continuous_id.sub continuous_const).aestronglyMeasurable
        (measurable_edist_right.comp_aemeasurable measurable_id.aemeasurable).aestronglyMeasurable
        (.of_forall fun u ↦ by
          simp [edist_dist, Real.dist_eq, Real.eNorm_eq_ofReal_abs, abs_sub_comm])).2 hx₀
    exact (h0.add (memLp_const x₀)).ae_eq (.of_forall fun u ↦ by simp)
  rw [funext (quantileTransportMap_def σ θ μ ν)]
  exact (memLp_map_measure_iff aestronglyMeasurable_id
    (measurable_quantileTransportMap1D _ _).aemeasurable).1 (hmap.symm ▸ h_id)

private lemma integrable_quantileTransportMap_sq_volume {k : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (θ : UnitSphere k) (μ ν : P2 k) :
    Integrable (fun w : ℝ ↦
      gaussConvDensity1D ((projW2 θ μ : ProbabilityMeasure ℝ) : Measure ℝ)
        (Real.toNNReal (σ ^ 2)) w * quantileTransportMap σ θ μ ν w ^ 2) volume := by
  set m : Measure ℝ := ((projW2 θ μ : ProbabilityMeasure ℝ) : Measure ℝ)
  set v : ℝ≥0 := Real.toNNReal (σ ^ 2)
  have hmem : Integrable (fun w : ℝ ↦ quantileTransportMap σ θ μ ν w ^ 2) (projConvMeas σ θ μ) :=
    (memLp_quantileTransportMap_projConvMeas hσ θ μ ν).integrable_sq
  rw [projConvMeas_eq_withDensity hσ θ μ,
    TauCeti.Probability.integrable_withDensity_ofReal_iff
      (continuous_gaussConvDensity1D m v).aemeasurable
      (.of_forall fun w ↦ gaussConvDensity1D_nonneg m v w)] at hmem
  simpa only [smul_eq_mul] using hmem

private lemma integrable_comp_add_left_iff {g : ℝ → ℝ} (z : ℝ) :
    Integrable (fun y ↦ g (z + y)) volume ↔ Integrable g volume :=
  (measurePreserving_add_left volume z).integrable_comp_emb (measurableEmbedding_addLeft z)

private lemma integral_quantileTransportMap_add_eq_volume {k : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (θ : UnitSphere k) (μ ν : P2 k) (z : ℝ) :
    ∫ y, quantileTransportMap σ θ μ ν (z + y) ∂gauss1D σ =
      ∫ w, gaussianPDFReal 0 (Real.toNNReal (σ ^ 2)) (w - z) *
        quantileTransportMap σ θ μ ν w := by
  rw [integral_gaussianReal_eq_integral_smul (var_toNNReal_sq_ne_zero hσ)]
  simp only [smul_eq_mul]
  rw [← integral_add_left_eq_self
    (fun w ↦ gaussianPDFReal 0 (Real.toNNReal (σ ^ 2)) (w - z) *
      quantileTransportMap σ θ μ ν w) z]
  exact integral_congr_ae (.of_forall fun y ↦ by simp)

private lemma pointwise_pdf_sub_mul_quantileTransportMap_le {k : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (θ : UnitSphere k) (μ ν : P2 k) {M B z : ℝ} (hM_nonneg : 0 ≤ M)
    (hM : ∫ u, u ^ 2 ∂((projW2 θ μ : ProbabilityMeasure ℝ) : Measure ℝ) ≤ M)
    (hB : 0 ≤ B) (hz : z ∈ Set.Icc (-B) B) (w : ℝ) :
    |gaussianPDFReal 0 (Real.toNNReal (σ ^ 2)) (w - z) * quantileTransportMap σ θ μ ν w| ≤
      (1 / 2 : ℝ) *
        (gaussConvDensity1D ((projW2 θ μ : ProbabilityMeasure ℝ) : Measure ℝ)
          (Real.toNNReal (σ ^ 2)) w * quantileTransportMap σ θ μ ν w ^ 2) +
        (gaussianDensityRatioConst M σ B / 2) * Real.exp (-(w ^ 2 / (8 * σ ^ 2))) := by
  set m : Measure ℝ := ((projW2 θ μ : ProbabilityMeasure ℝ) : Measure ℝ)
  set v : ℝ≥0 := Real.toNNReal (σ ^ 2)
  rw [abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg 0 v (w - z))]
  have hamgm := mul_abs_le_half_sq_add_div
    (gaussConvDensity1D_pos m (var_toNNReal_sq_ne_zero hσ) w)
    (p := gaussianPDFReal 0 v (w - z)) (a := quantileTransportMap σ θ μ ν w)
  have hKw := gaussianPDFReal_sq_div_density_le
    (integrable_sq_projMeasure_toMeasure θ μ) hM_nonneg hM hσ hB hz w
  dsimp only [v] at *; linarith

private lemma pointwise_pdf_sub_mul_sub_mul_quantileTransportMap_le {k : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (θ : UnitSphere k) (μ ν : P2 k) {M B z : ℝ} (hM_nonneg : 0 ≤ M)
    (hM : ∫ u, u ^ 2 ∂((projW2 θ μ : ProbabilityMeasure ℝ) : Measure ℝ) ≤ M)
    (hB : 0 ≤ B) (hz : z ∈ Set.Icc (-B) B) (w : ℝ) :
    |gaussianPDFReal 0 (Real.toNNReal (σ ^ 2)) (w - z) *
        ((w - z) * quantileTransportMap σ θ μ ν w)| ≤
      (1 / 2 : ℝ) *
        (gaussConvDensity1D ((projW2 θ μ : ProbabilityMeasure ℝ) : Measure ℝ)
          (Real.toNNReal (σ ^ 2)) w * quantileTransportMap σ θ μ ν w ^ 2) +
        (gaussianDensityRatioConst M σ B / 2) * (32 * σ ^ 2 + 2 * B ^ 2) *
          Real.exp (-(w ^ 2 / (16 * σ ^ 2))) := by
  set m : Measure ℝ := ((projW2 θ μ : ProbabilityMeasure ℝ) : Measure ℝ)
  set v : ℝ≥0 := Real.toNNReal (σ ^ 2)
  rw [abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg 0 v (w - z)), abs_mul]
  have hamgm := mul_abs_le_half_sq_add_div
    (gaussConvDensity1D_pos m (var_toNNReal_sq_ne_zero hσ) w)
    (p := gaussianPDFReal 0 v (w - z) * |w - z|) (a := quantileTransportMap σ θ μ ν w)
  have hp_sq : (gaussianPDFReal 0 v (w - z) * |w - z|) ^ 2 =
      (w - z) ^ 2 * gaussianPDFReal 0 v (w - z) ^ 2 := by rw [mul_pow, sq_abs]; ring
  rw [hp_sq] at hamgm
  have hexp_sq := sub_sq_mul_exp_neg_div_eight_le hσ hz (w := w)
  have hKw := mul_le_mul_of_nonneg_left
    (gaussianPDFReal_sq_div_density_le (integrable_sq_projMeasure_toMeasure θ μ)
      hM_nonneg hM hσ hB hz w) (sq_nonneg (w - z))
  have h1 : (w - z) ^ 2 * (gaussianPDFReal 0 v (w - z) ^ 2 / gaussConvDensity1D m v w) ≤
      gaussianDensityRatioConst M σ B *
        ((32 * σ ^ 2 + 2 * B ^ 2) * Real.exp (-(w ^ 2 / (16 * σ ^ 2)))) := by
    have hKw' : (w - z) ^ 2 * (gaussianPDFReal 0 v (w - z) ^ 2 / gaussConvDensity1D m v w) ≤
        gaussianDensityRatioConst M σ B * ((w - z) ^ 2 * Real.exp (-(w ^ 2 / (8 * σ ^ 2)))) := by
      calc (w - z) ^ 2 * (gaussianPDFReal 0 v (w - z) ^ 2 / gaussConvDensity1D m v w)
          ≤ (w - z) ^ 2 * (gaussianDensityRatioConst M σ B *
              Real.exp (-(w ^ 2 / (8 * σ ^ 2)))) := hKw
        _ = gaussianDensityRatioConst M σ B *
              ((w - z) ^ 2 * Real.exp (-(w ^ 2 / (8 * σ ^ 2)))) := by ring
    exact hKw'.trans (mul_le_mul_of_nonneg_left hexp_sq (gaussianDensityRatioConst_pos hσ).le)
  have h1' : (1 / 2 : ℝ) *
      ((w - z) ^ 2 * gaussianPDFReal 0 v (w - z) ^ 2 / gaussConvDensity1D m v w) ≤
      (gaussianDensityRatioConst M σ B / 2) * (32 * σ ^ 2 + 2 * B ^ 2) *
        Real.exp (-(w ^ 2 / (16 * σ ^ 2))) := by
    have h1m := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    calc (1 / 2 : ℝ) *
          ((w - z) ^ 2 * gaussianPDFReal 0 v (w - z) ^ 2 / gaussConvDensity1D m v w)
        = (1 / 2 : ℝ) *
          ((w - z) ^ 2 * (gaussianPDFReal 0 v (w - z) ^ 2 / gaussConvDensity1D m v w)) := by ring
      _ ≤ (1 / 2 : ℝ) * (gaussianDensityRatioConst M σ B *
          ((32 * σ ^ 2 + 2 * B ^ 2) * Real.exp (-(w ^ 2 / (16 * σ ^ 2))))) := h1m
      _ = (gaussianDensityRatioConst M σ B / 2) * (32 * σ ^ 2 + 2 * B ^ 2) *
          Real.exp (-(w ^ 2 / (16 * σ ^ 2))) := by ring
  calc gaussianPDFReal 0 v (w - z) * (|w - z| * |quantileTransportMap σ θ μ ν w|)
      = gaussianPDFReal 0 v (w - z) * |w - z| * |quantileTransportMap σ θ μ ν w| := by ring
    _ ≤ (1 / 2 : ℝ) * (gaussConvDensity1D m v w * quantileTransportMap σ θ μ ν w ^ 2) +
        (1 / 2 : ℝ) * ((w - z) ^ 2 * gaussianPDFReal 0 v (w - z) ^ 2 /
          gaussConvDensity1D m v w) := hamgm
    _ ≤ _ := add_le_add_right h1' _

private lemma integrable_pdf_sub_mul_quantileTransportMap {k : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (θ : UnitSphere k) (μ ν : P2 k) (z : ℝ) :
    Integrable (fun w : ℝ ↦
      gaussianPDFReal 0 (Real.toNNReal (σ ^ 2)) (w - z) *
        quantileTransportMap σ θ μ ν w) volume := by
  set m : Measure ℝ := ((projW2 θ μ : ProbabilityMeasure ℝ) : Measure ℝ)
  set v : ℝ≥0 := Real.toNNReal (σ ^ 2)
  set K : ℝ := gaussianDensityRatioConst (∫ u, u ^ 2 ∂m) σ |z|
  refine (((integrable_quantileTransportMap_sq_volume hσ θ μ ν).const_mul (1 / 2)).add
    ((integrable_exp_neg_div_sq hσ (by norm_num : (0 : ℝ) < 8)).const_mul (K / 2))).mono'
    ((((TauCeti.Probability.contDiff_gaussianPDFReal (n := 0) 0 v).continuous.comp
      (continuous_id.sub continuous_const)).measurable.mul
      (measurable_quantileTransportMap σ θ μ ν)).aestronglyMeasurable)
    (.of_forall fun w ↦ ?_)
  rw [Real.norm_eq_abs]
  exact pointwise_pdf_sub_mul_quantileTransportMap_le hσ θ μ ν
    (integral_nonneg fun _ ↦ sq_nonneg _) le_rfl (abs_nonneg z) ⟨neg_abs_le z, le_abs_self z⟩ w

private lemma integrable_pdf_sub_mul_sub_mul_quantileTransportMap {k : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (θ : UnitSphere k) (μ ν : P2 k) (z : ℝ) :
    Integrable (fun w : ℝ ↦
      gaussianPDFReal 0 (Real.toNNReal (σ ^ 2)) (w - z) *
        ((w - z) * quantileTransportMap σ θ μ ν w)) volume := by
  set m : Measure ℝ := ((projW2 θ μ : ProbabilityMeasure ℝ) : Measure ℝ)
  set v : ℝ≥0 := Real.toNNReal (σ ^ 2)
  set C_exp : ℝ := (gaussianDensityRatioConst (∫ u, u ^ 2 ∂m) σ |z| / 2) *
    (32 * σ ^ 2 + 2 * |z| ^ 2)
  refine (((integrable_quantileTransportMap_sq_volume hσ θ μ ν).const_mul (1 / 2)).add
    ((integrable_exp_neg_div_sq hσ (by norm_num : (0 : ℝ) < 16)).const_mul C_exp)).mono'
    ((((TauCeti.Probability.contDiff_gaussianPDFReal (n := 0) 0 v).continuous.comp
      (continuous_id.sub continuous_const)).measurable.mul
      ((measurable_id.sub measurable_const).mul
        (measurable_quantileTransportMap σ θ μ ν))).aestronglyMeasurable)
    (.of_forall fun w ↦ ?_)
  rw [Real.norm_eq_abs]
  exact pointwise_pdf_sub_mul_sub_mul_quantileTransportMap_le hσ θ μ ν
    (integral_nonneg fun _ ↦ sq_nonneg _) le_rfl (abs_nonneg z) ⟨neg_abs_le z, le_abs_self z⟩ w

/-- For $\sigma > 0$, $y \mapsto T^\sigma_\theta(z + y)$ is integrable against the centered
Gaussian $\mathcal{N}(0, \sigma^2)$. -/
theorem integrable_quantileTransportMap_add_gaussianReal {k : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1) (μ ν : P2 k) (z : ℝ) :
    Integrable (fun y ↦ quantileTransportMap σ θ μ ν (z + y))
      (ProbabilityTheory.gaussianReal 0 (Real.toNNReal (σ ^ 2))) := by
  rw [TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
    (var_toNNReal_sq_ne_zero hσ)]
  simp only [smul_eq_mul]
  exact ((integrable_comp_add_left_iff z).2
    (integrable_pdf_sub_mul_quantileTransportMap hσ θ μ ν z)).congr (.of_forall fun y ↦ by simp)

/-- For $\sigma > 0$, $y \mapsto y \, T^\sigma_\theta(z + y)$ is integrable against the centered
Gaussian $\mathcal{N}(0, \sigma^2)$. -/
theorem integrable_mul_quantileTransportMap_add_gaussianReal {k : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1) (μ ν : P2 k) (z : ℝ) :
    Integrable (fun y ↦ y * quantileTransportMap σ θ μ ν (z + y))
      (ProbabilityTheory.gaussianReal 0 (Real.toNNReal (σ ^ 2))) := by
  rw [TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
    (var_toNNReal_sq_ne_zero hσ)]
  simp only [smul_eq_mul]
  exact ((integrable_comp_add_left_iff z).2
    (integrable_pdf_sub_mul_sub_mul_quantileTransportMap hσ θ μ ν z)).congr
    (.of_forall fun y ↦ by simp)

private lemma hasDerivAt_integral_quantileTransportMap_add_eq_score {k : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (θ : UnitSphere k) (μ ν : P2 k) (z₀ : ℝ) :
    HasDerivAt
      (fun z ↦ ∫ y, quantileTransportMap σ θ μ ν (z + y) ∂gauss1D σ)
      ((1 / σ ^ 2) * ∫ y, y * quantileTransportMap σ θ μ ν (z₀ + y) ∂gauss1D σ) z₀ := by
  set m : Measure ℝ := ((projW2 θ μ : ProbabilityMeasure ℝ) : Measure ℝ)
  set v : ℝ≥0 := Real.toNNReal (σ ^ 2)
  have hv_coe : (v : ℝ) = σ ^ 2 := coe_var_toNNReal_sq σ
  have hv_ne : v ≠ 0 := var_toNNReal_sq_ne_zero hσ
  let F : ℝ → ℝ → ℝ := fun z w ↦ gaussianPDFReal 0 v (w - z) * quantileTransportMap σ θ μ ν w
  let F' : ℝ → ℝ → ℝ := fun z w ↦
    ((w - z) / σ ^ 2) * gaussianPDFReal 0 v (w - z) * quantileTransportMap σ θ μ ν w
  have hdiff : ∀ w : ℝ, ∀ z ∈ Metric.ball z₀ 1, HasDerivAt (F · w) (F' z w) z := by
    intro w z _
    have h2 := (TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 v (w - z)).comp z
      ((hasDerivAt_id z).const_sub w)
    convert h2.mul_const (quantileTransportMap σ θ μ ν w) using 1
    · rfl
    · dsimp only [F']; rw [hv_coe]; ring
  set B : ℝ := |z₀| + 1
  have hB_nonneg : 0 ≤ B := by positivity
  set K : ℝ := gaussianDensityRatioConst (∫ u, u ^ 2 ∂m) σ B
  set C_exp : ℝ := (K / (2 * σ ^ 4)) * (32 * σ ^ 2 + 2 * B ^ 2)
  let bound : ℝ → ℝ := fun w ↦
    (1 / 2 : ℝ) * (gaussConvDensity1D m v w * quantileTransportMap σ θ μ ν w ^ 2) +
      C_exp * Real.exp (-(w ^ 2 / (16 * σ ^ 2)))
  have hbound_int : Integrable bound volume :=
    ((integrable_quantileTransportMap_sq_volume hσ θ μ ν).const_mul (1 / 2)).add
      ((integrable_exp_neg_div_sq hσ (by norm_num : (0 : ℝ) < 16)).const_mul C_exp)
  have hbound_le : ∀ w : ℝ, ∀ z ∈ Metric.ball z₀ 1, ‖F' z w‖ ≤ bound w := by
    intro w z hz
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hz
    have hz_mem : z ∈ Set.Icc (-B) B := by
      dsimp only [B]; constructor <;> linarith [neg_abs_le z₀, le_abs_self z₀]
    dsimp only [F', bound]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_of_pos (sq_pos_of_pos hσ),
      abs_of_nonneg (gaussianPDFReal_nonneg 0 v (w - z))]
    have hamgm := mul_abs_le_half_sq_add_div
      (gaussConvDensity1D_pos m hv_ne w)
      (p := (|w - z| / σ ^ 2) * gaussianPDFReal 0 v (w - z))
      (a := quantileTransportMap σ θ μ ν w)
    have hp_sq : ((|w - z| / σ ^ 2) * gaussianPDFReal 0 v (w - z)) ^ 2 /
        gaussConvDensity1D m v w =
        (1 / σ ^ 4) * ((w - z) ^ 2 *
          (gaussianPDFReal 0 v (w - z) ^ 2 / gaussConvDensity1D m v w)) := by
      rw [mul_pow, div_pow, sq_abs]; ring
    rw [hp_sq] at hamgm
    have hexp_sq := sub_sq_mul_exp_neg_div_eight_le hσ hz_mem (w := w)
    have hK_w := mul_le_mul_of_nonneg_left
      (gaussianPDFReal_sq_div_density_le (integrable_sq_projMeasure_toMeasure θ μ)
        (integral_nonneg fun _ ↦ sq_nonneg _) le_rfl hσ hB_nonneg hz_mem w)
      (sq_nonneg (w - z))
    have h1 : (w - z) ^ 2 * (gaussianPDFReal 0 v (w - z) ^ 2 / gaussConvDensity1D m v w) ≤
        K * ((32 * σ ^ 2 + 2 * B ^ 2) * Real.exp (-(w ^ 2 / (16 * σ ^ 2)))) := by
      have hK_w' : (w - z) ^ 2 * (gaussianPDFReal 0 v (w - z) ^ 2 / gaussConvDensity1D m v w) ≤
          K * ((w - z) ^ 2 * Real.exp (-(w ^ 2 / (8 * σ ^ 2)))) := by
        calc (w - z) ^ 2 * (gaussianPDFReal 0 v (w - z) ^ 2 / gaussConvDensity1D m v w)
            ≤ (w - z) ^ 2 * (K * Real.exp (-(w ^ 2 / (8 * σ ^ 2)))) := hK_w
          _ = K * ((w - z) ^ 2 * Real.exp (-(w ^ 2 / (8 * σ ^ 2)))) := by ring
      exact hK_w'.trans (mul_le_mul_of_nonneg_left hexp_sq (gaussianDensityRatioConst_pos hσ).le)
    have h2 : (1 / 2 : ℝ) * ((1 / σ ^ 4) * ((w - z) ^ 2 *
        (gaussianPDFReal 0 v (w - z) ^ 2 / gaussConvDensity1D m v w))) ≤
        C_exp * Real.exp (-(w ^ 2 / (16 * σ ^ 2))) := by
      have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 1 / (2 * σ ^ 4))
      calc (1 / 2 : ℝ) * ((1 / σ ^ 4) * ((w - z) ^ 2 *
            (gaussianPDFReal 0 v (w - z) ^ 2 / gaussConvDensity1D m v w)))
          = (1 / (2 * σ ^ 4)) * ((w - z) ^ 2 *
            (gaussianPDFReal 0 v (w - z) ^ 2 / gaussConvDensity1D m v w)) := by ring
        _ ≤ (1 / (2 * σ ^ 4)) * (K * ((32 * σ ^ 2 + 2 * B ^ 2) *
            Real.exp (-(w ^ 2 / (16 * σ ^ 2))))) := hmul
        _ = C_exp * Real.exp (-(w ^ 2 / (16 * σ ^ 2))) := by dsimp only [C_exp]; ring
    linarith
  have hF'_meas : AEStronglyMeasurable (F' z₀) volume := by
    dsimp only [F']
    exact ((((measurable_id.sub measurable_const).div_const (σ ^ 2)).mul
      (((TauCeti.Probability.contDiff_gaussianPDFReal (n := 0) 0 v).continuous.comp
        (continuous_id.sub continuous_const)).measurable)).mul
      (measurable_quantileTransportMap σ θ μ ν)).aestronglyMeasurable
  obtain ⟨_, hder⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds z₀ zero_lt_one)
    (.of_forall fun z ↦
      (integrable_pdf_sub_mul_quantileTransportMap hσ θ μ ν z).aestronglyMeasurable)
    (integrable_pdf_sub_mul_quantileTransportMap hσ θ μ ν z₀)
    hF'_meas (.of_forall hbound_le) hbound_int (.of_forall hdiff)
  have hfun_eq : (fun z ↦ ∫ y, quantileTransportMap σ θ μ ν (z + y) ∂gauss1D σ) =
      fun z ↦ ∫ w, F z w :=
    funext fun z ↦ integral_quantileTransportMap_add_eq_volume hσ θ μ ν z
  have hval_eq : ∫ w, F' z₀ w =
      (1 / σ ^ 2) * ∫ y, y * quantileTransportMap σ θ μ ν (z₀ + y) ∂gauss1D σ := by
    rw [integral_gaussianReal_eq_integral_smul hv_ne]
    simp only [smul_eq_mul]
    rw [← integral_add_left_eq_self (F' z₀) z₀, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only [F']; simp; ring
  rw [hfun_eq, ← hval_eq]; exact hder

/-- For $\sigma > 0$, $y \mapsto (T^\sigma_\theta)'(z_0 + y)$ is integrable against the centered
Gaussian $\mathcal{N}(0, \sigma^2)$. -/
theorem integrable_deriv_quantileTransportMap_add_gaussianReal {k : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1) (μ ν : P2 k) (z₀ : ℝ) :
    Integrable (fun y ↦ deriv (quantileTransportMap σ θ μ ν) (z₀ + y))
      (ProbabilityTheory.gaussianReal 0 (Real.toNNReal (σ ^ 2))) := by
  let g : ℝ → ℝ := fun z ↦ ∫ y, quantileTransportMap σ θ μ ν (z + y) ∂gauss1D σ
  have hg_der := hasDerivAt_integral_quantileTransportMap_add_eq_score hσ θ μ ν z₀
  let h : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have hh_pos (n : ℕ) : 0 < h n := by dsimp only [h]; positivity
  have hh_tendsto : Tendsto h atTop (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨tendsto_one_div_add_atTop_nhds_zero_nat.congr fun n ↦ one_div _,
      .of_forall fun n ↦ (hh_pos n).ne'⟩
  let q : ℕ → ℝ → ℝ := fun n y ↦
    (h n)⁻¹ * (quantileTransportMap σ θ μ ν (z₀ + h n + y) - quantileTransportMap σ θ μ ν (z₀ + y))
  have hq_nonneg (n : ℕ) (y : ℝ) : 0 ≤ q n y :=
    mul_nonneg (inv_nonneg.mpr (hh_pos n).le)
      (sub_nonneg.mpr (monotone_quantileTransportMap hσ θ μ ν (by linarith [hh_pos n])))
  have hq_int (n : ℕ) : Integrable (q n) (gauss1D σ) :=
    ((integrable_quantileTransportMap_add_gaussianReal hσ θ μ ν (z₀ + h n)).sub
      (integrable_quantileTransportMap_add_gaussianReal hσ θ μ ν z₀)).const_mul (h n)⁻¹
  have hq_val (n : ℕ) : ∫ y, q n y ∂gauss1D σ = (h n)⁻¹ • (g (z₀ + h n) - g z₀) := by
    dsimp only [q, g]
    rw [integral_const_mul, integral_sub
      (integrable_quantileTransportMap_add_gaussianReal hσ θ μ ν (z₀ + h n))
      (integrable_quantileTransportMap_add_gaussianReal hσ θ μ ν z₀), smul_eq_mul]
  have hq_lim (y : ℝ) : Tendsto (fun n ↦ q n y) atTop
      (𝓝 (deriv (quantileTransportMap σ θ μ ν) (z₀ + y))) := by
    have h1 := ((hasDerivAt_quantileTransportMap hσ θ μ ν (z₀ + y)).tendsto_slope_zero.comp
      hh_tendsto)
    rw [(hasDerivAt_quantileTransportMap hσ θ μ ν (z₀ + y)).deriv]
    refine h1.congr fun n ↦ ?_
    dsimp only [q, Function.comp_apply, slope_def_field]
    rw [smul_eq_mul, inv_mul_eq_div]; ring_nf
  have hslope_lim : Tendsto (fun n ↦ ∫ y, q n y ∂gauss1D σ) atTop
      (𝓝 ((1 / σ ^ 2) * ∫ y, y * quantileTransportMap σ θ μ ν (z₀ + y) ∂gauss1D σ)) :=
    (hg_der.tendsto_slope_zero.comp hh_tendsto).congr fun n ↦ (hq_val n).symm
  have hq_meas (n : ℕ) : Measurable (q n) :=
    measurable_const.mul
      (((measurable_quantileTransportMap σ θ μ ν).comp
        (measurable_const.add measurable_id)).sub
        ((measurable_quantileTransportMap σ θ μ ν).comp
          (measurable_const.add measurable_id)))
  have hfatou :
      ∫⁻ y, ENNReal.ofReal (deriv (quantileTransportMap σ θ μ ν) (z₀ + y)) ∂gauss1D σ ≤
        ENNReal.ofReal ((1 / σ ^ 2) *
          ∫ y, y * quantileTransportMap σ θ μ ν (z₀ + y) ∂gauss1D σ) := by
    have hf := lintegral_liminf_le (μ := gauss1D σ) (u := (atTop : Filter ℕ))
      (f := fun n y ↦ ENNReal.ofReal (q n y))
      (fun n ↦ ENNReal.measurable_ofReal.comp (hq_meas n))
    have hlim_pt (y : ℝ) :
        atTop.liminf (fun n ↦ ENNReal.ofReal (q n y)) =
          ENNReal.ofReal (deriv (quantileTransportMap σ θ μ ν) (z₀ + y)) :=
      (ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hq_lim y)).liminf_eq
    have hlint (n : ℕ) :
        ∫⁻ y, ENNReal.ofReal (q n y) ∂gauss1D σ = ENNReal.ofReal (∫ y, q n y ∂gauss1D σ) :=
      (ofReal_integral_eq_lintegral_ofReal (hq_int n) (.of_forall (hq_nonneg n))).symm
    have hlim_int :
        atTop.liminf (fun n ↦ ENNReal.ofReal (∫ y, q n y ∂gauss1D σ)) =
          ENNReal.ofReal ((1 / σ ^ 2) *
            ∫ y, y * quantileTransportMap σ θ μ ν (z₀ + y) ∂gauss1D σ) :=
      (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hslope_lim).liminf_eq
    simp_rw [hlim_pt, hlint] at hf
    rwa [hlim_int] at hf
  refine ⟨((measurable_deriv _).comp (measurable_const.add measurable_id)).aemeasurable
    |>.aestronglyMeasurable, ?_⟩
  change ∫⁻ y, ‖deriv (quantileTransportMap σ θ μ ν) (z₀ + y)‖ₑ ∂gauss1D σ < ⊤
  simp_rw [Real.eNorm_eq_ofReal_abs,
    abs_of_nonneg (deriv_quantileTransportMap_nonneg hσ θ μ ν _)]
  exact hfatou.trans_lt ENNReal.ofReal_lt_top

/-- Gaussian-kernel Stein integration-by-parts identity: for $\sigma > 0$,
$\mathbb{E}[(T^\sigma_\theta)'(z + N_\sigma)] = \frac{1}{\sigma^2}
\mathbb{E}[N_\sigma T^\sigma_\theta(z + N_\sigma)]$. -/
theorem integral_deriv_quantileTransportMap_add_eq {k : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1) (μ ν : P2 k) (z : ℝ) :
    ∫ y, deriv (quantileTransportMap σ θ μ ν) (z + y)
      ∂gaussianReal 0 (Real.toNNReal (σ ^ 2)) =
    (1 / σ ^ 2) * ∫ y, y * quantileTransportMap σ θ μ ν (z + y)
      ∂gaussianReal 0 (Real.toNNReal (σ ^ 2)) := by
  set v : ℝ≥0 := Real.toNNReal (σ ^ 2)
  have hcomp_der : deriv (fun y : ℝ ↦ quantileTransportMap σ θ μ ν (z + y)) =
      fun y : ℝ ↦ deriv (quantileTransportMap σ θ μ ν) (z + y) := by
    ext y
    have h1 := ((hasDerivAt_quantileTransportMap hσ θ μ ν (z + y)).comp y
      ((hasDerivAt_id y).const_add z)).deriv
    rw [(hasDerivAt_quantileTransportMap hσ θ μ ν (z + y)).deriv]
    simpa only [Function.comp_def, mul_one] using h1
  have hstein := TauCeti.Probability.integral_sub_mul_eq_mul_integral_deriv_gaussianReal
    0 v (fun y ↦ quantileTransportMap σ θ μ ν (z + y))
    ((differentiable_quantileTransportMap hσ θ μ ν).comp (differentiable_id.const_add z))
    (by simpa only [sub_zero] using
      integrable_mul_quantileTransportMap_add_gaussianReal hσ θ μ ν z)
    (by rw [hcomp_der]; exact integrable_deriv_quantileTransportMap_add_gaussianReal hσ θ μ ν z)
  rw [hcomp_der, coe_var_toNNReal_sq σ] at hstein
  simp only [sub_zero] at hstein
  rw [hstein, one_div, inv_mul_cancel_left₀ (sq_pos_of_pos hσ).ne']

/-- Differentiating the Gaussian-smoothed quantile transport map in its spatial parameter $z$:
for $\sigma > 0$, $\frac{d}{dz}\mathbb{E}[T^\sigma_\theta(z + N_\sigma)] =
\mathbb{E}[(T^\sigma_\theta)'(z + N_\sigma)]$. -/
theorem hasDerivAt_integral_quantileTransportMap_add_gaussianReal {k : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1) (μ ν : P2 k) (z : ℝ) :
    HasDerivAt
      (fun z ↦ ∫ y, quantileTransportMap σ θ μ ν (z + y)
        ∂gaussianReal 0 (Real.toNNReal (σ ^ 2)))
      (∫ y, deriv (quantileTransportMap σ θ μ ν) (z + y)
        ∂gaussianReal 0 (Real.toNNReal (σ ^ 2))) z := by
  rw [integral_deriv_quantileTransportMap_add_eq hσ θ μ ν z]
  exact hasDerivAt_integral_quantileTransportMap_add_eq_score hσ θ μ ν z

/-- Uniform Gaussian-smoothed bounds on $\mathbb{E}[T^\sigma_\theta(z + N_\sigma)]$ and
$\mathbb{E}[(T^\sigma_\theta)'(z + N_\sigma)]$ over $\theta \in \mathcal{S}^{k-1}$,
$z \in [-B, B]$, and measures $\mu, \nu \in \mathcal{P}_2(\mathbb{R}^k)$ satisfying
$\int \|x\|^2 \, d\mu \le M_\mu$ and $\int \|y\|^2 \, d\nu^\sigma \le M_\nu$. -/
theorem uniform_sphere_gaussian_moment_bounds_of_le {k : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {M_μ M_ν B : ℝ} (hM_μ : 0 ≤ M_μ) (hM_ν : 0 ≤ M_ν) (hB : 0 ≤ B) :
    ∃ C_T C_dT : ℝ, 0 ≤ C_T ∧ 0 ≤ C_dT ∧
      ∀ (μ ν : P2 k),
        (∫ x, ‖x‖ ^ 2 ∂toMeasure μ ≤ M_μ) →
        (∫ y, ‖y‖ ^ 2 ∂toMeasure (gaussianConv σ ν) ≤ M_ν) →
        ∀ (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1) (z : ℝ),
          z ∈ Set.Icc (-B) B →
          |∫ y, quantileTransportMap σ θ μ ν (z + y)
            ∂ProbabilityTheory.gaussianReal 0 (Real.toNNReal (σ ^ 2))| ≤ C_T ∧
          |∫ y, deriv (quantileTransportMap σ θ μ ν) (z + y)
            ∂ProbabilityTheory.gaussianReal 0 (Real.toNNReal (σ ^ 2))| ≤ C_dT := by
  set v : ℝ≥0 := Real.toNNReal (σ ^ 2)
  have hv_ne : v ≠ 0 := var_toNNReal_sq_ne_zero hσ
  set K : ℝ := gaussianDensityRatioConst M_μ σ B
  set I8 : ℝ := ∫ w : ℝ, Real.exp (-(w ^ 2 / (8 * σ ^ 2)))
  set I16 : ℝ := ∫ w : ℝ, Real.exp (-(w ^ 2 / (16 * σ ^ 2)))
  have hI8 : 0 ≤ I8 := integral_nonneg fun _ ↦ Real.exp_nonneg _
  have hI16 : 0 ≤ I16 := integral_nonneg fun _ ↦ Real.exp_nonneg _
  have hK_pos : 0 < K := gaussianDensityRatioConst_pos hσ
  set C_T : ℝ := (1 / 2 : ℝ) * M_ν + (K / 2) * I8
  set C_dT : ℝ := (1 / σ ^ 2) * ((1 / 2 : ℝ) * M_ν + (K / 2) * (32 * σ ^ 2 + 2 * B ^ 2) * I16)
  refine ⟨C_T, C_dT, by positivity, by positivity, fun μ ν hμ hν θ z hz ↦ ?_⟩
  set m : Measure ℝ := ((projW2 θ μ : ProbabilityMeasure ℝ) : Measure ℝ)
  have hm_le : ∫ u, u ^ 2 ∂m ≤ M_μ :=
    (integral_sq_projMeasure_le_secondMoment θ μ).trans hμ
  have hT2_int : ∫ w : ℝ, gaussConvDensity1D m v w * quantileTransportMap σ θ μ ν w ^ 2 ≤ M_ν := by
    have hcont := (continuous_and_strictMono_cdf_projMeasure_gaussianConv hσ θ μ).1
    calc ∫ w : ℝ, gaussConvDensity1D m v w * quantileTransportMap σ θ μ ν w ^ 2
        = ∫ w : ℝ, quantileTransportMap σ θ μ ν w ^ 2 ∂projConvMeas σ θ μ := by
          rw [projConvMeas_eq_withDensity hσ θ μ,
            TauCeti.Probability.integral_withDensity_ofReal
              (continuous_gaussConvDensity1D m v).aemeasurable
              (.of_forall fun w ↦ gaussConvDensity1D_nonneg m v w)]
          simp only [smul_eq_mul]
      _ = ∫ u : ℝ, u ^ 2 ∂projConvMeas σ θ ν := by
          rw [funext (quantileTransportMap_def σ θ μ ν),
            ← map_quantileTransportMap1D_eq
              (μ₁ := projConvMeas σ θ μ) (ν₁ := projConvMeas σ θ ν) hcont,
            integral_map (measurable_quantileTransportMap1D _ _).aemeasurable
              (by fun_prop : Measurable fun u : ℝ ↦ u ^ 2).aestronglyMeasurable]
      _ ≤ M_ν := (integral_sq_projMeasure_le_secondMoment θ (gaussianConv σ ν)).trans hν
  have hT_dom : Integrable (fun w : ℝ ↦
      (1 / 2 : ℝ) * (gaussConvDensity1D m v w * quantileTransportMap σ θ μ ν w ^ 2) +
        (K / 2) * Real.exp (-(w ^ 2 / (8 * σ ^ 2)))) volume :=
    ((integrable_quantileTransportMap_sq_volume hσ θ μ ν).const_mul (1 / 2)).add
      ((integrable_exp_neg_div_sq hσ (by norm_num : (0 : ℝ) < 8)).const_mul (K / 2))
  have hT_le : |∫ y, quantileTransportMap σ θ μ ν (z + y) ∂gauss1D σ| ≤ C_T := by
    rw [integral_quantileTransportMap_add_eq_volume hσ θ μ ν z]
    refine abs_integral_le_integral_abs.trans ?_
    calc ∫ w : ℝ, |gaussianPDFReal 0 v (w - z) * quantileTransportMap σ θ μ ν w|
        ≤ ∫ w : ℝ, ((1 / 2 : ℝ) *
            (gaussConvDensity1D m v w * quantileTransportMap σ θ μ ν w ^ 2) +
            (K / 2) * Real.exp (-(w ^ 2 / (8 * σ ^ 2)))) :=
          integral_mono (integrable_pdf_sub_mul_quantileTransportMap hσ θ μ ν z).norm hT_dom
            (pointwise_pdf_sub_mul_quantileTransportMap_le hσ θ μ ν hM_μ hm_le hB hz)
      _ = (1 / 2 : ℝ) *
            (∫ w : ℝ, gaussConvDensity1D m v w * quantileTransportMap σ θ μ ν w ^ 2) +
            (K / 2) * I8 := by
          rw [integral_add ((integrable_quantileTransportMap_sq_volume hσ θ μ ν).const_mul (1 / 2))
            ((integrable_exp_neg_div_sq hσ (by norm_num : (0 : ℝ) < 8)).const_mul (K / 2)),
            integral_const_mul, integral_const_mul]
      _ ≤ C_T := by dsimp only [C_T]; linarith
  have hdT_le : |∫ y, deriv (quantileTransportMap σ θ μ ν) (z + y) ∂gauss1D σ| ≤ C_dT := by
    rw [integral_deriv_quantileTransportMap_add_eq hσ θ μ ν z, abs_mul,
      abs_of_pos (by positivity : 0 < 1 / σ ^ 2),
      integral_gaussianReal_eq_integral_smul hv_ne]
    simp only [smul_eq_mul]
    have hshift : (∫ y : ℝ, gaussianPDFReal 0 v y * (y * quantileTransportMap σ θ μ ν (z + y))) =
        ∫ w : ℝ, gaussianPDFReal 0 v (w - z) * ((w - z) * quantileTransportMap σ θ μ ν w) := by
      rw [← integral_add_left_eq_self
        (fun w ↦ gaussianPDFReal 0 v (w - z) * ((w - z) * quantileTransportMap σ θ μ ν w)) z]
      exact integral_congr_ae (.of_forall fun y ↦ by simp)
    rw [hshift]
    set C_exp2 : ℝ := (K / 2) * (32 * σ ^ 2 + 2 * B ^ 2)
    have hdom2 : Integrable (fun w : ℝ ↦
        (1 / 2 : ℝ) * (gaussConvDensity1D m v w * quantileTransportMap σ θ μ ν w ^ 2) +
          C_exp2 * Real.exp (-(w ^ 2 / (16 * σ ^ 2)))) volume :=
      ((integrable_quantileTransportMap_sq_volume hσ θ μ ν).const_mul (1 / 2)).add
        ((integrable_exp_neg_div_sq hσ (by norm_num : (0 : ℝ) < 16)).const_mul C_exp2)
    have habs_int :
        |∫ w : ℝ, gaussianPDFReal 0 v (w - z) * ((w - z) * quantileTransportMap σ θ μ ν w)| ≤
          (1 / 2 : ℝ) * M_ν + C_exp2 * I16 := by
      calc |∫ w : ℝ, gaussianPDFReal 0 v (w - z) * ((w - z) * quantileTransportMap σ θ μ ν w)|
          ≤ ∫ w : ℝ,
              |gaussianPDFReal 0 v (w - z) * ((w - z) * quantileTransportMap σ θ μ ν w)| :=
            abs_integral_le_integral_abs
        _ ≤ ∫ w : ℝ, ((1 / 2 : ℝ) *
              (gaussConvDensity1D m v w * quantileTransportMap σ θ μ ν w ^ 2) +
              C_exp2 * Real.exp (-(w ^ 2 / (16 * σ ^ 2)))) :=
            integral_mono (integrable_pdf_sub_mul_sub_mul_quantileTransportMap hσ θ μ ν z).norm
              hdom2 (pointwise_pdf_sub_mul_sub_mul_quantileTransportMap_le hσ θ μ ν hM_μ hm_le
                hB hz)
        _ = (1 / 2 : ℝ) *
              (∫ w : ℝ, gaussConvDensity1D m v w * quantileTransportMap σ θ μ ν w ^ 2) +
              C_exp2 * I16 := by
            rw [integral_add
              ((integrable_quantileTransportMap_sq_volume hσ θ μ ν).const_mul (1 / 2))
              ((integrable_exp_neg_div_sq hσ (by norm_num : (0 : ℝ) < 16)).const_mul C_exp2),
              integral_const_mul, integral_const_mul]
        _ ≤ (1 / 2 : ℝ) * M_ν + C_exp2 * I16 := by linarith
    have hmul_pos := mul_le_mul_of_nonneg_left habs_int (by positivity : 0 ≤ 1 / σ ^ 2)
    dsimp only [C_dT, C_exp2] at *; exact hmul_pos
  exact ⟨hT_le, hdT_le⟩

/-- Uniform Gaussian-smoothed bounds on $\mathbb{E}[T^\sigma_\theta(z + N_\sigma)]$ and
$\mathbb{E}[(T^\sigma_\theta)'(z + N_\sigma)]$ over $\theta \in \mathcal{S}^{k-1}$ and
$z \in [-B, B]$ for fixed $\mu, \nu \in \mathcal{P}_2(\mathbb{R}^k)$. -/
theorem uniform_sphere_gaussian_moment_bounds {k : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (μ ν : P2 k) {B : ℝ} (hB : 0 ≤ B) :
    ∃ C_T C_dT : ℝ, 0 ≤ C_T ∧ 0 ≤ C_dT ∧
      ∀ (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1) (z : ℝ),
        z ∈ Set.Icc (-B) B →
        |∫ y, quantileTransportMap σ θ μ ν (z + y)
          ∂ProbabilityTheory.gaussianReal 0 (Real.toNNReal (σ ^ 2))| ≤ C_T ∧
        |∫ y, deriv (quantileTransportMap σ θ μ ν) (z + y)
          ∂ProbabilityTheory.gaussianReal 0 (Real.toNNReal (σ ^ 2))| ≤ C_dT := by
  obtain ⟨C_T, C_dT, hC_T, hC_dT, hbounds⟩ := uniform_sphere_gaussian_moment_bounds_of_le hσ
    (integral_nonneg fun _ ↦ sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _) hB
  exact ⟨C_T, C_dT, hC_T, hC_dT, hbounds μ ν le_rfl le_rfl⟩

/-! ### Section 3: Directional Mixed Spatial-Measure Derivative -/

/-- Directional mixed spatial-measure derivative operator
$D^2_{x\mu}(W_2(\mu^\sigma_\theta, \nu^\sigma_\theta)^2)(x) =
(1 - \mathbb{E}[(T^\sigma_\theta)'(\theta^\top(x + N_\sigma))]) \, \theta \theta^\top$
for a fixed direction $\theta \in \mathcal{S}^{k-1}$. -/
def mixedDerivProjWassersteinSq {k : ℕ} (σ : ℝ)
    (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1) (μ ν : P2 k)
    (x : EuclideanSpace ℝ (Fin k)) :
    EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k) :=
  if 0 < σ then
    (1 - ∫ y, deriv (quantileTransportMap σ θ μ ν)
      (projMap (θ : EuclideanSpace ℝ (Fin k)) x + y)
      ∂gaussianReal 0 (Real.toNNReal (σ ^ 2))) •
      ContinuousLinearMap.smulRight
        (innerSL ℝ (θ : EuclideanSpace ℝ (Fin k)))
        (θ : EuclideanSpace ℝ (Fin k))
  else
    (1 - deriv (quantileTransportMap σ θ μ ν)
      (projMap (θ : EuclideanSpace ℝ (Fin k)) x)) •
      ContinuousLinearMap.smulRight
        (innerSL ℝ (θ : EuclideanSpace ℝ (Fin k)))
        (θ : EuclideanSpace ℝ (Fin k))

/-- For every $\sigma \ge 0$, `mixedDerivProjWassersteinSq` agrees with the Gaussian integral
formula against `gaussianReal 0 (Real.toNNReal (σ ^ 2))`. -/
theorem mixedDerivProjWassersteinSq_eq_integral {k : ℕ} {σ : ℝ} (hσ : 0 ≤ σ)
    (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1) (μ ν : P2 k)
    (x : EuclideanSpace ℝ (Fin k)) :
    mixedDerivProjWassersteinSq σ θ μ ν x =
      (1 - ∫ y, deriv (quantileTransportMap σ θ μ ν)
        (projMap (θ : EuclideanSpace ℝ (Fin k)) x + y)
        ∂gaussianReal 0 (Real.toNNReal (σ ^ 2))) •
        ContinuousLinearMap.smulRight
          (innerSL ℝ (θ : EuclideanSpace ℝ (Fin k)))
          (θ : EuclideanSpace ℝ (Fin k)) := by
  unfold mixedDerivProjWassersteinSq
  rcases eq_or_lt_of_le hσ with rfl | hpos
  · simp [gaussianReal_zero_var]
  · rw [ite_eq_left hpos]

/-- For $\sigma > 0$, `lDerivProjWassersteinSq σ θ μ ν` is Fréchet differentiable at every
$x \in \mathbb{R}^k$ with derivative `mixedDerivProjWassersteinSq σ θ μ ν x`. -/
theorem hasFDerivAt_lDerivProjWassersteinSq {k : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1) (μ ν : P2 k)
    (x : EuclideanSpace ℝ (Fin k)) :
    HasFDerivAt (lDerivProjWassersteinSq σ θ μ ν)
      (mixedDerivProjWassersteinSq σ θ μ ν x) x := by
  have hfn : lDerivProjWassersteinSq σ θ μ ν =
      fun x ↦ (projMap θ.1 x -
        ∫ y, quantileTransportMap σ θ μ ν (projMap θ.1 x + y) ∂gauss1D σ) • θ.1 :=
    funext (lDerivProjWassersteinSq_eq_integral hσ.le θ μ ν)
  rw [hfn, mixedDerivProjWassersteinSq_eq_integral hσ.le]
  have hproj : HasFDerivAt (projMap θ.1) (innerSL ℝ θ.1) x := by
    have heq : projMap θ.1 = innerSL ℝ θ.1 := by
      ext y; rw [projMap_def, innerSL_apply_apply, real_inner_comm]
    rw [heq]; exact (innerSL ℝ θ.1).hasFDerivAt
  have h1d : HasDerivAt
      (fun z ↦ z - ∫ y, quantileTransportMap σ θ μ ν (z + y) ∂gauss1D σ)
      (1 - ∫ y, deriv (quantileTransportMap σ θ μ ν) (projMap θ.1 x + y) ∂gauss1D σ)
      (projMap θ.1 x) :=
    (hasDerivAt_id (projMap θ.1 x)).sub
      (hasDerivAt_integral_quantileTransportMap_add_gaussianReal hσ θ μ ν (projMap θ.1 x))
  have hcomp : HasFDerivAt
      (fun x ↦ projMap θ.1 x -
        ∫ y, quantileTransportMap σ θ μ ν (projMap θ.1 x + y) ∂gauss1D σ)
      ((1 - ∫ y, deriv (quantileTransportMap σ θ μ ν) (projMap θ.1 x + y) ∂gauss1D σ) •
        innerSL ℝ θ.1) x :=
    h1d.comp_hasFDerivAt x hproj
  convert hcomp.smul_const θ.1 using 1
  exact ContinuousLinearMap.ext fun v ↦ by
    simp [smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_smul]

end Papers.arxiv_2209_15028
