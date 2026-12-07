module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jared C. Bronski, Lingyun Ding, Richard M.
   McLaughlin, "Correlation function of a random scalar field evolving with a rapidly
   fluctuating Gaussian process", arXiv:2202.11223v1, https://arxiv.org/abs/2202.11223. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Diffusion.OrnsteinUhlenbeck
public import PaperLib.Probability.Diffusion.OrnsteinUhlenbeckCovariance
public import PaperLib.Probability.Diffusion.StationaryOrnsteinUhlenbeck
public import Papers.arxiv_2202_11223.PreliminariesFeynmanKac

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Pi
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# Ornstein–Uhlenbeck Correlation, Resnick Augmented PDE, and Projected Moment Closure

This module formalizes the stationary Ornstein–Uhlenbeck correlation kernel, white-noise
approximate-identity convergence, Resnick's augmented PDE, normalized Gaussian averaging, and the
projected moment equation from Section 4 of Jared C. Bronski, Lingyun Ding, and Richard M.
McLaughlin, *"Correlation function of a random scalar field evolving with a rapidly fluctuating
Gaussian process"* (`arXiv:2202.11223v1`), proved in Lean with standard axioms. (The
$\gamma^{-1/2}$ perturbation hierarchy and exact linear-shear solution live in
`Papers.arxiv_2202_11223.OrnsteinUhlenbeckPerturbation` and
`Papers.arxiv_2202_11223.OrnsteinUhlenbeckShear`.)

## Main declarations

- `Papers.arxiv_2202_11223.ouCorrelation`,
  `Papers.arxiv_2202_11223.variance_ornsteinUhlenbeckStationaryMeasure_eq_ouCorrelation`,
  `Papers.arxiv_2202_11223.integral_compProd_ornsteinUhlenbeckKernel_eq_ouCorrelation`,
  `Papers.arxiv_2202_11223.covariance_stationaryIndependentOU2D_eq_ouCorrelation`,
  `Papers.arxiv_2202_11223.integral_ouCorrelation_whiteNoise`,
  `Papers.arxiv_2202_11223.tendsto_integral_ouCorrelation_whiteNoise`: stationary OU correlation
  $R(t, s) = \frac{\sigma^2}{2\gamma} e^{-\gamma |t - s|}$ and white-noise approximate identity.
- `Papers.arxiv_2202_11223.ouGaussianAvg`,
  `Papers.arxiv_2202_11223.ouGaussianWeight_integral_one`,
  `Papers.arxiv_2202_11223.multiOUGaussianAvg`,
  `Papers.arxiv_2202_11223.ouHermiteOp`, `Papers.arxiv_2202_11223.multiOUHermiteOp`,
  `Papers.arxiv_2202_11223.resnickGeneralOp`, `Papers.arxiv_2202_11223.SolvesResnickGeneralPDE`,
  `Papers.arxiv_2202_11223.resnickMultiplicativeOp`,
  `Papers.arxiv_2202_11223.SolvesResnickMultiplicativePDE`,
  `Papers.arxiv_2202_11223.SolvesMultiOUResnickPDE`,
  `Papers.arxiv_2202_11223.SolvesOUGaussianProjectedPDE`,
  `Papers.arxiv_2202_11223.solvesOUGaussianProjectedPDE_of_resnickMultiplicativePDE`: normalized
  Gaussian averaging, $M$-variable product-Gaussian generalization, Hermite generator
  $z \partial_z - \frac{1}{2} \partial_z^2$, divergence identity, and projected moment equation.

## Source correspondence

- Section 4 (`MomentClosure.tex` lines 230–264):
  - Lines 235–243 (Equation (10)): `ouCorrelation`,
    `variance_ornsteinUhlenbeckStationaryMeasure_eq_ouCorrelation`,
    `integral_compProd_ornsteinUhlenbeckKernel_eq_ouCorrelation`,
    `covariance_stationaryIndependentOU2D_eq_ouCorrelation`, `integral_ouCorrelation_whiteNoise`,
    `tendsto_integral_ouCorrelation_whiteNoise`.
  - Lines 244–258 (Equations (11)–(12) and (16)): `ouGaussianAvg`, `multiOUGaussianAvg`,
    `ouHermiteOp`, `multiOUHermiteOp`, `resnickGeneralOp`, `SolvesResnickGeneralPDE`,
    `resnickMultiplicativeOp`, `SolvesResnickMultiplicativePDE`, `SolvesMultiOUResnickPDE`,
    `SolvesOUGaussianProjectedPDE`, `solvesOUGaussianProjectedPDE_of_resnickMultiplicativePDE`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2202_11223

open Asymptotics Filter InnerProductSpace Laplacian MeasureTheory Metric ProbabilityTheory Set
open TauCeti PaperLib.Analysis.PDE TauCeti.Probability
open scoped ContDiff ENNReal Matrix NNReal RealInnerProductSpace Topology

/-! ### Stationary Ornstein–Uhlenbeck Process and White-Noise Correlation Limit -/

section StationaryOUWhiteNoise

/-- Stationary Ornstein–Uhlenbeck two-time correlation kernel
$R(t, s) = \frac{\sigma^2}{2\gamma} e^{-\gamma |t - s|}$ with damping rate $\gamma$ and dispersion
$\sigma$. -/
@[expose] def ouCorrelation (γ σ t s : ℝ) : ℝ :=
  (σ ^ 2 / (2 * γ)) * Real.exp (-γ * |t - s|)

theorem ouCorrelation_def (γ σ : ℝ) :
    ouCorrelation γ σ = fun t s ↦ (σ ^ 2 / (2 * γ)) * Real.exp (-γ * |t - s|) := rfl

@[simp, grind =]
theorem ouCorrelation_apply (γ σ t s : ℝ) :
    ouCorrelation γ σ t s = (σ ^ 2 / (2 * γ)) * Real.exp (-γ * |t - s|) := rfl

theorem ouCorrelation_comm (γ σ t s : ℝ) :
    ouCorrelation γ σ t s = ouCorrelation γ σ s t := by
  simp only [ouCorrelation_apply, abs_sub_comm]

theorem ouCorrelation_self (γ σ t : ℝ) :
    ouCorrelation γ σ t t = σ ^ 2 / (2 * γ) := by
  simp [ouCorrelation_apply]

theorem ouCorrelation_nonneg {γ : ℝ} (hγ : 0 < γ) (σ t s : ℝ) :
    0 ≤ ouCorrelation γ σ t s := by
  rw [ouCorrelation_apply]
  exact mul_nonneg (div_nonneg (sq_nonneg σ) (by positivity)) (Real.exp_nonneg _)

/-- Under the white-noise scaling $\sigma = g \gamma$ ($\gamma > 0$), the stationary OU correlation
kernel simplifies to $\frac{g^2 \gamma}{2} e^{-\gamma |t - s|}$. -/
theorem ouCorrelation_whiteNoise_apply {γ : ℝ} (hγ : 0 < γ) (g t s : ℝ) :
    ouCorrelation γ (g * γ) t s = (g ^ 2 * γ / 2) * Real.exp (-γ * |t - s|) := by
  rw [ouCorrelation_apply]
  have hγ0 : γ ≠ 0 := hγ.ne'
  field_simp

/-- The centered stationary Ornstein–Uhlenbeck measure `ornsteinUhlenbeckStationaryMeasure γ 0 σ`
has mean zero. -/
theorem integral_id_ornsteinUhlenbeckStationaryMeasure (γ σ : ℝ) :
    (∫ x, x ∂ornsteinUhlenbeckStationaryMeasure γ 0 σ) = 0 := by
  rw [ornsteinUhlenbeckStationaryMeasure_def]
  exact integral_id_gaussianReal

/-- For $\gamma > 0$, the stationary variance of `ornsteinUhlenbeckStationaryMeasure γ 0 σ` equals
the equal-time correlation `ouCorrelation γ σ t t = σ ^ 2 / (2 * γ)`. -/
theorem variance_ornsteinUhlenbeckStationaryMeasure_eq_ouCorrelation {γ : ℝ} (hγ : 0 < γ)
    (σ t : ℝ) :
    Var[id; ornsteinUhlenbeckStationaryMeasure γ 0 σ] = ouCorrelation γ σ t t := by
  rw [ornsteinUhlenbeckStationaryMeasure_def, variance_id_gaussianReal, ouCorrelation_self]
  exact Real.coe_toNNReal _ (div_nonneg (sq_nonneg σ) (by positivity))

/-- Action of `ornsteinUhlenbeckSemigroup γ 0 σ τ` on the linear coordinate `id`. -/
theorem ornsteinUhlenbeckSemigroup_id (γ σ τ x : ℝ) :
    ornsteinUhlenbeckSemigroup γ 0 σ τ id x = Real.exp (-γ * τ) * x := by
  rw [ornsteinUhlenbeckSemigroup_apply, ornsteinUhlenbeckKernel_apply]
  change (∫ y : ℝ, y ∂gaussianReal (ornsteinUhlenbeckMean γ 0 τ x)
    (ornsteinUhlenbeckVar γ σ τ)) = _
  rw [integral_id_gaussianReal, ornsteinUhlenbeckMean_apply]
  ring

/-- Two-time stationary Markov correlation identity: under the joint stationary-transition law
`ornsteinUhlenbeckStationaryMeasure γ 0 σ ⊗ₘ ornsteinUhlenbeckKernel γ 0 σ |t - s|`, the product
expectation $\mathbb{E}[\xi_0 \xi_{|t - s|}]$ equals `ouCorrelation γ σ t s` for $\gamma > 0$. -/
theorem integral_compProd_ornsteinUhlenbeckKernel_eq_ouCorrelation {γ : ℝ} (hγ : 0 < γ)
    (σ t s : ℝ) :
    (∫ p, p.1 * p.2
      ∂((ornsteinUhlenbeckStationaryMeasure γ 0 σ) ⊗ₘ
        (ornsteinUhlenbeckKernel γ 0 σ |t - s|))) =
      ouCorrelation γ σ t s := by
  let π := ornsteinUhlenbeckStationaryMeasure γ 0 σ
  let κ := ornsteinUhlenbeckKernel γ 0 σ |t - s|
  let v_inf : ℝ := σ ^ 2 / (2 * γ)
  let c : ℝ := Real.exp (-γ * |t - s|)
  let r_t : ℝ := Real.sqrt (1 - Real.exp (-2 * γ * |t - s|))
  let s_t : ℝ := Real.sqrt (ornsteinUhlenbeckVar γ σ |t - s|)
  let Φ : ℝ × ℝ → ℝ × ℝ := fun q ↦
    (Real.sqrt v_inf * q.1, Real.sqrt v_inf * (c * q.1 + r_t * q.2))
  have hv_nonneg : 0 ≤ v_inf := div_nonneg (sq_nonneg σ) (by positivity)
  have hΦ : Measurable Φ := by dsimp [Φ]; fun_prop
  have hmap : π ⊗ₘ κ = ((gaussianReal 0 1).prod (gaussianReal 0 1)).map Φ := by
    have hv_t : s_t = Real.sqrt v_inf * r_t := by
      dsimp [s_t, v_inf, r_t]
      rw [coe_ornsteinUhlenbeckVar hγ (abs_nonneg _) σ, Real.sqrt_mul hv_nonneg]
    have hπ : π = (gaussianReal 0 1).map (fun u : ℝ ↦ Real.sqrt v_inf * u) := by
      have h1 := TauCeti.Probability.gaussianReal_map_const_add_const_mul 0 1 0 (Real.sqrt v_inf)
      simp only [zero_add, mul_zero, mul_one] at h1
      change ornsteinUhlenbeckStationaryMeasure γ 0 σ = _
      rw [ornsteinUhlenbeckStationaryMeasure_def, h1]
      congr 1; apply NNReal.coe_injective
      change (v_inf.toNNReal : ℝ) = √v_inf ^ 2
      rw [Real.sq_sqrt hv_nonneg, Real.coe_toNNReal _ hv_nonneg]
    ext E hE
    rw [Measure.compProd_apply hE, Measure.map_apply hΦ hE]
    have hslice : ∀ x : ℝ, κ x (Prod.mk x ⁻¹' E) =
        ∫⁻ z, E.indicator 1 (x, c * x + s_t * z) ∂(gaussianReal 0 1) := by
      intro x
      have hkx : κ x = (gaussianReal 0 1).map (fun z : ℝ ↦ c * x + s_t * z) := by
        dsimp [κ, c, s_t]
        rw [ornsteinUhlenbeckKernel_apply,
          TauCeti.Probability.gaussianReal_map_const_add_const_mul, ornsteinUhlenbeckMean_apply]
        simp only [zero_add, sub_zero, mul_zero, add_zero, mul_one]
        congr 1; apply NNReal.coe_injective
        simp only [NNReal.coe_mk, Real.sq_sqrt (NNReal.coe_nonneg _)]
      rw [hkx, Measure.map_apply (by fun_prop) (hE.preimage measurable_prodMk_left),
        ← lintegral_indicator_one ((hE.preimage measurable_prodMk_left).preimage (by fun_prop))]
      rfl
    simp_rw [hslice]
    have hmeas_inner : Measurable (fun x : ℝ ↦
        ∫⁻ z, E.indicator 1 (x, c * x + s_t * z) ∂(gaussianReal 0 1)) :=
      (measurable_const.indicator (hE.preimage (by fun_prop)) :
        Measurable fun q : ℝ × ℝ ↦
          E.indicator (1 : ℝ × ℝ → ℝ≥0∞) (q.1, c * q.1 + s_t * q.2)).lintegral_prod_right'
    rw [hπ, lintegral_map hmeas_inner (by fun_prop), ← lintegral_indicator_one (hE.preimage hΦ),
      MeasureTheory.lintegral_prod ((Φ ⁻¹' E).indicator (1 : ℝ × ℝ → ℝ≥0∞))
        (measurable_const.indicator (hE.preimage hΦ)).aemeasurable]
    refine lintegral_congr fun u ↦ lintegral_congr fun z ↦ ?_
    have hpair : (Real.sqrt v_inf * u, c * (Real.sqrt v_inf * u) + s_t * z) = Φ (u, z) := by
      dsimp [Φ]; rw [hv_t]; ext <;> ring
    rw [hpair]
    by_cases hmem : Φ (u, z) ∈ E
    · have hp : (u, z) ∈ Φ ⁻¹' E := hmem
      rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hp]; rfl
    · have hp : (u, z) ∉ Φ ⁻¹' E := hmem
      rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hp]
  rw [hmap, integral_map hΦ.aemeasurable (by fun_prop)]
  have hexp : (fun q : ℝ × ℝ ↦ (Φ q).1 * (Φ q).2) =
      fun q ↦ (v_inf * c) * q.1 ^ 2 + (v_inf * r_t) * (q.1 * q.2) := by
    ext q; dsimp [Φ]
    have hsq : Real.sqrt v_inf * Real.sqrt v_inf = v_inf := Real.mul_self_sqrt hv_nonneg
    calc (Real.sqrt v_inf * q.1) * (Real.sqrt v_inf * (c * q.1 + r_t * q.2))
        = (Real.sqrt v_inf * Real.sqrt v_inf) * (c * q.1 ^ 2 + r_t * (q.1 * q.2)) := by ring
      _ = (v_inf * c) * q.1 ^ 2 + (v_inf * r_t) * (q.1 * q.2) := by rw [hsq]; ring
  let γ₂ := (gaussianReal 0 1).prod (gaussianReal 0 1)
  have hi1_base : Integrable (fun u : ℝ ↦ u ^ 2) (gaussianReal 0 1) :=
    TauCeti.integrable_pow_gaussianReal 0 1 2
  have hi_sq : Integrable (fun q : ℝ × ℝ ↦ q.1 ^ 2) γ₂ :=
    hi1_base.comp_fst (gaussianReal 0 1)
  have hi_mul : Integrable (fun q : ℝ × ℝ ↦ q.1 * q.2) γ₂ := by
    have hm : AEStronglyMeasurable (fun q : ℝ × ℝ ↦ q.1 * q.2) γ₂ := by fun_prop
    have h2 : Integrable (fun q : ℝ × ℝ ↦ q.2 ^ 2) γ₂ :=
      hi1_base.comp_snd (gaussianReal 0 1)
    refine (hi_sq.add h2).mono' hm (ae_of_all _ fun q ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    calc |q.1| * |q.2| ≤ q.1 ^ 2 + q.2 ^ 2 := by
          nlinarith [sq_abs q.1, sq_abs q.2, sq_nonneg (|q.1| - |q.2|)]
      _ = ((fun q : ℝ × ℝ ↦ q.1 ^ 2) + fun q : ℝ × ℝ ↦ q.2 ^ 2) q := rfl
  rw [hexp, integral_add (hi_sq.const_mul _) (hi_mul.const_mul _),
    integral_const_mul, integral_const_mul]
  have h1 : (∫ q, q.1 ^ 2 ∂γ₂) = 1 := by
    simpa [γ₂] using (integral_prod_mul (μ := gaussianReal 0 1) (ν := gaussianReal 0 1)
      (fun u : ℝ ↦ u ^ 2) (fun _ : ℝ ↦ (1 : ℝ))).trans
        (by simp [TauCeti.Probability.integral_sq_gaussianReal])
  have h2 : (∫ q, q.1 * q.2 ∂γ₂) = 0 := by
    rw [show (∫ q, q.1 * q.2 ∂γ₂) = (∫ u, u ∂gaussianReal 0 1) * (∫ v, v ∂gaussianReal 0 1) from
      integral_prod_mul (μ := gaussianReal 0 1) (ν := gaussianReal 0 1) id id]
    simp [integral_id_gaussianReal]
  rw [h1, h2, ouCorrelation_apply]
  dsimp [v_inf, c]
  ring

/-- Pathwise stationary Ornstein–Uhlenbeck covariance bridge: the first coordinate of
`ProbabilityTheory.stationaryIndependentOU2D γ 1 (σ ^ 2) 1` on `stationaryOU2DSpace` has exact
two-time covariance `ouCorrelation γ σ t s` for all $\gamma > 0$, $\sigma \neq 0$, and
$s, t \in \mathbb{R}_{\ge 0}$. -/
theorem covariance_stationaryIndependentOU2D_eq_ouCorrelation {γ σ : ℝ} (hγ : 0 < γ)
    (hσ : σ ≠ 0) (s t : ℝ≥0) :
    cov[fun ω_ ↦ (stationaryIndependentOU2D γ 1 (σ ^ 2) 1 ω_ s).1,
      fun ω_ ↦ (stationaryIndependentOU2D γ 1 (σ ^ 2) 1 ω_ t).1;
      stationaryOU2DMeasure γ 1 (σ ^ 2) 1] =
      ouCorrelation γ σ t s := by
  rw [covariance_stationaryIndependentOU2D_fst hγ (sq_pos_of_ne_zero hσ) s t, ouCorrelation_apply]

private lemma integrableOn_exp_neg_mul_Ioi {γ : ℝ} (hγ : 0 < γ) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (-γ * u)) (Ioi 0) := by
  have hderiv : ∀ x ∈ Ici (0 : ℝ),
      HasDerivAt (fun u : ℝ ↦ -(1 / γ) * Real.exp (-γ * u)) (Real.exp (-γ * x)) x := by
    intro x _
    have hlin : HasDerivAt (fun u : ℝ ↦ -γ * u) (-γ) x := by
      simpa using (hasDerivAt_id x).const_mul (-γ)
    refine (hlin.exp.const_mul (-(1 / γ))).congr_deriv ?_
    have hγ0 : γ ≠ 0 := hγ.ne'
    field_simp
  have hlim : Tendsto (fun u : ℝ ↦ -(1 / γ) * Real.exp (-γ * u)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hγ) tendsto_id)).const_mul (-(1 / γ))
  exact integrableOn_Ioi_deriv_of_nonneg' hderiv (fun x _ ↦ Real.exp_nonneg _) hlim

private lemma integral_exp_neg_mul_Ioi {γ : ℝ} (hγ : 0 < γ) :
    (∫ u : ℝ in Ioi 0, Real.exp (-γ * u)) = 1 / γ := by
  have hderiv : ∀ x ∈ Ici (0 : ℝ),
      HasDerivAt (fun u : ℝ ↦ -(1 / γ) * Real.exp (-γ * u)) (Real.exp (-γ * x)) x := by
    intro x _
    have hlin : HasDerivAt (fun u : ℝ ↦ -γ * u) (-γ) x := by
      simpa using (hasDerivAt_id x).const_mul (-γ)
    refine (hlin.exp.const_mul (-(1 / γ))).congr_deriv ?_
    have hγ0 : γ ≠ 0 := hγ.ne'
    field_simp
  have hlim : Tendsto (fun u : ℝ ↦ -(1 / γ) * Real.exp (-γ * u)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hγ) tendsto_id)).const_mul (-(1 / γ))
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv (fun x _ ↦ Real.exp_nonneg _) hlim]
  simp

private lemma integrable_exp_neg_mul_abs {γ : ℝ} (hγ : 0 < γ) :
    Integrable (fun u : ℝ ↦ Real.exp (-γ * |u|)) := by
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
  refine ⟨?_, ?_⟩
  · rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
        (Homeomorph.neg ℝ).measurableEmbedding]
    simp only [Function.comp_def, abs_neg, neg_preimage, neg_Iic, neg_zero]
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact (integrableOn_exp_neg_mul_Ioi hγ).congr_fun
      (fun u (hu : 0 < u) ↦ by rw [abs_of_pos hu]) measurableSet_Ioi
  · exact (integrableOn_exp_neg_mul_Ioi hγ).congr_fun
      (fun u (hu : 0 < u) ↦ by rw [abs_of_pos hu]) measurableSet_Ioi

private lemma integral_exp_neg_mul_abs {γ : ℝ} (hγ : 0 < γ) :
    (∫ u : ℝ, Real.exp (-γ * |u|)) = 2 / γ := by
  calc
    (∫ u : ℝ, Real.exp (-γ * |u|))
      = ∫ u : ℝ, (fun x : ℝ ↦ Real.exp (-γ * x)) |u| := rfl
    _ = 2 * ∫ u : ℝ in Ioi 0, Real.exp (-γ * u) :=
      integral_comp_abs (f := fun x : ℝ ↦ Real.exp (-γ * x))
    _ = 2 / γ := by rw [integral_exp_neg_mul_Ioi hγ]; ring

/-- Under the white-noise scaling $\sigma = g\gamma$ ($\gamma > 0$), `s ↦ ouCorrelation γ (g * γ)
t s` is Lebesgue integrable on $\mathbb{R}$. -/
theorem integrable_ouCorrelation_whiteNoise {γ : ℝ} (hγ : 0 < γ) (g t : ℝ) :
    Integrable (fun s : ℝ ↦ ouCorrelation γ (g * γ) t s) := by
  have heq : (fun s : ℝ ↦ ouCorrelation γ (g * γ) t s) =
      fun s : ℝ ↦ (g ^ 2 * γ / 2) * Real.exp (-γ * |s - t|) := by
    ext s; rw [ouCorrelation_whiteNoise_apply hγ, abs_sub_comm]
  rw [heq]
  exact ((integrable_exp_neg_mul_abs hγ).comp_sub_right t).const_mul _

/-- **White-Noise Scaling Total Mass**: under $\sigma = g\gamma$ and $\gamma > 0$, the stationary
Ornstein–Uhlenbeck correlation kernel has exact total integral $g^2$ independent of $\gamma$ and
$t$. -/
theorem integral_ouCorrelation_whiteNoise {γ : ℝ} (hγ : 0 < γ) (g t : ℝ) :
    (∫ s : ℝ, ouCorrelation γ (g * γ) t s) = g ^ 2 := by
  have heq : (fun s : ℝ ↦ ouCorrelation γ (g * γ) t s) =
      fun s : ℝ ↦ (g ^ 2 * γ / 2) * Real.exp (-γ * |s - t|) := by
    ext s; rw [ouCorrelation_whiteNoise_apply hγ, abs_sub_comm]
  rw [heq, integral_const_mul,
    integral_sub_right_eq_self (μ := volume) (fun u : ℝ ↦ Real.exp (-γ * |u|)) t,
    integral_exp_neg_mul_abs hγ]
  have hγ0 : γ ≠ 0 := hγ.ne'
  field_simp

/-- **Approximate-Identity White-Noise Limit**: for any bounded continuous test function
$\varphi : \mathbb{R} \to \mathbb{R}$ and $t \in \mathbb{R}$, integrating $\varphi(s)$ against the
white-noise-scaled OU correlation kernel `ouCorrelation γ (g * γ) t s` converges to $g^2 \varphi(t)$
as $\gamma \to \infty$. -/
theorem tendsto_integral_ouCorrelation_whiteNoise (g t : ℝ) {φ : ℝ → ℝ}
    (hφ_cont : Continuous φ) (hφ_bdd : ∃ M : ℝ, ∀ s : ℝ, |φ s| ≤ M) :
    Tendsto (fun γ : ℝ ↦ ∫ s : ℝ, ouCorrelation γ (g * γ) t s * φ s)
      atTop (𝓝 (g ^ 2 * φ t)) := by
  rcases hφ_bdd with ⟨M, hM⟩
  let F : ℝ → ℝ → ℝ := fun γ u ↦ (g ^ 2 / 2) * Real.exp (-|u|) * φ (t + u / γ)
  have hchange : ∀ᶠ γ : ℝ in atTop,
      (∫ s : ℝ, ouCorrelation γ (g * γ) t s * φ s) = ∫ u : ℝ, F γ u := by
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with γ (hγ : 0 < γ)
    have hγ0 : γ ≠ 0 := hγ.ne'
    have hmul := Measure.integral_comp_mul_left (fun v : ℝ ↦
      (g ^ 2 * γ / 2) * Real.exp (-γ * |v|) * φ (t + v)) (a := γ⁻¹)
    simp only [inv_inv, abs_of_pos hγ, smul_eq_mul] at hmul
    have hshift := integral_add_left_eq_self (μ := volume)
      (fun s : ℝ ↦ ouCorrelation γ (g * γ) t s * φ s) t
    have hshift_eq : (fun v : ℝ ↦ ouCorrelation γ (g * γ) t (t + v) * φ (t + v)) =
        fun v : ℝ ↦ (g ^ 2 * γ / 2) * Real.exp (-γ * |v|) * φ (t + v) := by
      ext v
      rw [ouCorrelation_whiteNoise_apply hγ, show t - (t + v) = -v by ring, abs_neg]
    rw [← hshift, hshift_eq]
    have hlhs : (∫ u : ℝ, F γ u) =
        γ⁻¹ * ∫ u : ℝ, (g ^ 2 * γ / 2) * Real.exp (-γ * |γ⁻¹ * u|) * φ (t + γ⁻¹ * u) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
      dsimp [F]
      rw [abs_mul, abs_of_pos (inv_pos.mpr hγ), div_eq_inv_mul u γ]
      field_simp
    rw [hlhs, hmul, inv_mul_cancel_left₀ hγ0]
  rw [tendsto_congr' hchange]
  have hlim_val : g ^ 2 * φ t = ∫ u : ℝ, (g ^ 2 / 2) * Real.exp (-|u|) * φ t := by
    have h1 : (∫ u : ℝ, Real.exp (-|u|)) = 2 := by
      simpa using integral_exp_neg_mul_abs one_pos
    have heq : (fun u : ℝ ↦ (g ^ 2 / 2) * Real.exp (-|u|) * φ t) =
        fun u : ℝ ↦ ((g ^ 2 / 2) * φ t) * Real.exp (-|u|) := by ext u; ring
    rw [heq, integral_const_mul, h1]
    ring
  rw [hlim_val]
  refine tendsto_integral_filter_of_dominated_convergence
    (bound := fun u : ℝ ↦ (g ^ 2 / 2 * M) * Real.exp (-|u|)) ?_ ?_ ?_ ?_
  · refine Eventually.of_forall fun γ ↦ ?_
    dsimp [F]; fun_prop
  · refine Eventually.of_forall fun γ ↦ ae_of_all _ fun u ↦ ?_
    dsimp [F]
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ g ^ 2 / 2),
      abs_of_pos (Real.exp_pos _)]
    calc (g ^ 2 / 2) * Real.exp (-|u|) * |φ (t + u / γ)|
        ≤ (g ^ 2 / 2) * Real.exp (-|u|) * M := by gcongr; exact hM _
      _ = (g ^ 2 / 2 * M) * Real.exp (-|u|) := by ring
  · exact (by simpa using integrable_exp_neg_mul_abs one_pos :
      Integrable fun u : ℝ ↦ Real.exp (-|u|)).const_mul _
  · refine ae_of_all _ fun u ↦ ?_
    dsimp [F]
    have hdiv : Tendsto (fun γ : ℝ ↦ t + u / γ) atTop (𝓝 (t + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
    rw [add_zero] at hdiv
    exact tendsto_const_nhds.mul (hφ_cont.continuousAt.tendsto.comp hdiv)

end StationaryOUWhiteNoise

/-! ### Resnick's Augmented OU PDE, Multi-OU Generalization, and Normalized Gaussian Averaging -/

section ResnickAugmentedPDE

/-- Normalized 1D Gaussian expectation functional
$\Psi(\mathbf{x}, t) = \frac{1}{\sqrt{\pi}} \int_{-\infty}^{+\infty} \psi(\mathbf{x}, z, t)
e^{-z^2}\,\mathrm{d}z$ over the auxiliary stationary-OU initial variable $z$. -/
@[expose] def ouGaussianAvg {d : ℕ} (ψ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  (1 / Real.sqrt Real.pi) * ∫ z : ℝ, ψ x z t * Real.exp (-z ^ 2)

theorem ouGaussianAvg_def {d : ℕ} (ψ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ) :
    ouGaussianAvg ψ =
      fun x t ↦ (1 / Real.sqrt Real.pi) * ∫ z : ℝ, ψ x z t * Real.exp (-z ^ 2) := rfl

@[simp, grind =]
theorem ouGaussianAvg_apply {d : ℕ} (ψ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    ouGaussianAvg ψ x t = (1 / Real.sqrt Real.pi) * ∫ z : ℝ, ψ x z t * Real.exp (-z ^ 2) := rfl

private lemma gaussianPDFReal_zero_half (z : ℝ) :
    gaussianPDFReal 0 (1 / 2 : ℝ≥0) z = (1 / Real.sqrt Real.pi) * Real.exp (-z ^ 2) := by
  rw [gaussianPDFReal_def]
  simp only [sub_zero, one_div]
  rw [show ((2⁻¹ : ℝ≥0) : ℝ) = (2 : ℝ)⁻¹ by norm_num,
    show (2 : ℝ) * Real.pi * 2⁻¹ = Real.pi by ring,
    show -z ^ 2 / (2 * 2⁻¹) = -z ^ 2 by ring]

/-- Integration against $\pi^{-1/2} e^{-z^2}\,\mathrm{d}z$ coincides identically with integration
against `gaussianReal 0 (1 / 2)` for every real observable $f : \mathbb{R} \to \mathbb{R}$. -/
theorem integral_gaussianReal_zero_half (f : ℝ → ℝ) :
    (∫ z : ℝ, f z ∂gaussianReal 0 (1 / 2 : ℝ≥0)) =
      (1 / Real.sqrt Real.pi) * ∫ z : ℝ, f z * Real.exp (-z ^ 2) := by
  have hv : (1 / 2 : ℝ≥0) ≠ 0 := by norm_num
  rw [integral_gaussianReal_eq_integral_smul hv]
  simp only [smul_eq_mul, gaussianPDFReal_zero_half]
  rw [← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun z ↦ by ring)

theorem ouGaussianAvg_eq_integral_gaussianReal {d : ℕ}
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    ouGaussianAvg ψ x t = ∫ z : ℝ, ψ x z t ∂gaussianReal 0 (1 / 2 : ℝ≥0) :=
  (integral_gaussianReal_zero_half (fun z ↦ ψ x z t)).symm

/-- Pushing forward `gaussianReal 0 (1 / 2)` along $z \mapsto g \sqrt{\gamma} z$ recovers
`ornsteinUhlenbeckStationaryMeasure γ 0 (g * γ)` for every $\gamma > 0$ and $g \in \mathbb{R}$. -/
theorem map_scale_gaussianReal_half_eq_stationaryMeasure {γ : ℝ} (hγ : 0 < γ) (g : ℝ) :
    (gaussianReal 0 (1 / 2 : ℝ≥0)).map (fun z : ℝ ↦ g * Real.sqrt γ * z) =
      ornsteinUhlenbeckStationaryMeasure γ 0 (g * γ) := by
  have h1 := TauCeti.Probability.gaussianReal_map_const_add_const_mul 0 (1 / 2 : ℝ≥0) 0
    (g * Real.sqrt γ)
  simp only [zero_add, mul_zero] at h1
  rw [h1, ornsteinUhlenbeckStationaryMeasure_def]
  congr 1; apply NNReal.coe_injective
  rw [NNReal.coe_mul, NNReal.coe_mk,
    Real.coe_toNNReal _ (div_nonneg (sq_nonneg _) (by positivity))]
  push_cast
  rw [mul_pow, Real.sq_sqrt hγ.le]
  have hγ0 : γ ≠ 0 := hγ.ne'
  field_simp

/-- Exact Gaussian moments of the normalized weight $w(z) = \pi^{-1/2} e^{-z^2}$: unit mass,
vanishing first moment, second moment $1/2$, and orthogonality of $4 z^2 - 2$. -/
theorem ouGaussianWeight_integral_one :
    (1 / Real.sqrt Real.pi) * (∫ z : ℝ, Real.exp (-z ^ 2)) = 1 := by
  simpa using (integral_gaussianReal_zero_half (fun _ ↦ (1 : ℝ))).symm.trans (by simp)

private lemma integral_exp_neg_sq : (∫ z : ℝ, Real.exp (-z ^ 2)) = Real.sqrt Real.pi := by
  simpa using integral_gaussian 1

theorem integral_id_mul_exp_neg_sq : (∫ z : ℝ, z * Real.exp (-z ^ 2)) = 0 := by
  have h := (integral_gaussianReal_zero_half id).symm.trans integral_id_gaussianReal
  have hpi : 1 / Real.sqrt Real.pi ≠ 0 := one_div_ne_zero (Real.sqrt_ne_zero'.mpr Real.pi_pos)
  exact (mul_eq_zero.mp h).resolve_left hpi

private lemma ouGaussianWeight_integral_id :
    (1 / Real.sqrt Real.pi) * (∫ z : ℝ, z * Real.exp (-z ^ 2)) = 0 := by
  rw [integral_id_mul_exp_neg_sq, mul_zero]

theorem ouGaussianWeight_integral_sq :
    (1 / Real.sqrt Real.pi) * (∫ z : ℝ, z ^ 2 * Real.exp (-z ^ 2)) = 1 / 2 := by
  have h := (integral_gaussianReal_zero_half (fun z : ℝ ↦ z ^ 2)).symm.trans
    (TauCeti.Probability.integral_sq_gaussianReal 0 (1 / 2 : ℝ≥0))
  simpa using h

theorem integral_sq_mul_exp_neg_sq :
    (∫ z : ℝ, z ^ 2 * Real.exp (-z ^ 2)) = Real.sqrt Real.pi / 2 := by
  have h := ouGaussianWeight_integral_sq
  have hpi : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  have hmul : (∫ z : ℝ, z ^ 2 * Real.exp (-z ^ 2)) =
      Real.sqrt Real.pi * ((1 / Real.sqrt Real.pi) * ∫ z : ℝ, z ^ 2 * Real.exp (-z ^ 2)) := by
    field_simp
  rw [hmul, h]
  ring

theorem integral_hermiteTwo_mul_exp_neg_sq :
    (∫ z : ℝ, (4 * z ^ 2 - 2) * Real.exp (-z ^ 2)) = 0 := by
  have hi2 : Integrable (fun z : ℝ ↦ z ^ 2 * Real.exp (-z ^ 2)) := by
    refine (TauCeti.integrable_eval_mul_exp_neg_sq (Polynomial.X ^ 2)).congr
      (ae_of_all _ fun z ↦ ?_)
    simp
  have hi0 : Integrable (fun z : ℝ ↦ Real.exp (-z ^ 2)) := by
    simpa using integrable_exp_neg_mul_sq one_pos
  have hexp : (fun z : ℝ ↦ (4 * z ^ 2 - 2) * Real.exp (-z ^ 2)) =
      fun z : ℝ ↦ 4 * (z ^ 2 * Real.exp (-z ^ 2)) - 2 * Real.exp (-z ^ 2) := by
    ext z; ring
  rw [hexp, integral_sub (hi2.const_mul 4) (hi0.const_mul 2), integral_const_mul,
    integral_const_mul, integral_sq_mul_exp_neg_sq, integral_exp_neg_sq]
  ring

private lemma ouGaussianWeight_integral_hermiteTwo :
    (1 / Real.sqrt Real.pi) * (∫ z : ℝ, (4 * z ^ 2 - 2) * Real.exp (-z ^ 2)) = 0 := by
  rw [integral_hermiteTwo_mul_exp_neg_sq, mul_zero]

theorem integral_mul_hermiteTwo_mul_exp_neg_sq :
    (∫ z : ℝ, z * (4 * z ^ 2 - 2) * Real.exp (-z ^ 2)) = 0 := by
  have hodd : (∫ z : ℝ, z * (4 * z ^ 2 - 2) ∂gaussianReal 0 (1 / 2 : ℝ≥0)) = 0 := by
    have h3 := TauCeti.Probability.centralMoment_id_two_mul_add_one_gaussianReal
      0 (1 / 2 : ℝ≥0) 1
    simp only [centralMoment, Pi.sub_apply, Pi.pow_apply, id_eq, integral_id_gaussianReal,
      sub_zero] at h3
    have hi3 : Integrable (fun z : ℝ ↦ z ^ 3) (gaussianReal 0 (1 / 2 : ℝ≥0)) :=
      TauCeti.integrable_pow_gaussianReal 0 (1 / 2 : ℝ≥0) 3
    have hi1 : Integrable (fun z : ℝ ↦ z) (gaussianReal 0 (1 / 2 : ℝ≥0)) :=
      (TauCeti.integrable_pow_gaussianReal 0 (1 / 2 : ℝ≥0) 1).congr
        (ae_of_all _ fun z ↦ by simp)
    have heq : (fun z : ℝ ↦ z * (4 * z ^ 2 - 2)) = fun z : ℝ ↦ 4 * z ^ 3 - 2 * z := by
      ext z; ring
    rw [heq, integral_sub (hi3.const_mul 4) (hi1.const_mul 2), integral_const_mul,
      integral_const_mul]
    have h3' : (∫ x : ℝ, x ^ 3 ∂gaussianReal 0 (1 / 2 : ℝ≥0)) = 0 := h3
    rw [h3', integral_id_gaussianReal]
    ring
  have h := (integral_gaussianReal_zero_half (fun z : ℝ ↦ z * (4 * z ^ 2 - 2))).symm.trans hodd
  have hpi : 1 / Real.sqrt Real.pi ≠ 0 := one_div_ne_zero (Real.sqrt_ne_zero'.mpr Real.pi_pos)
  exact (mul_eq_zero.mp h).resolve_left hpi

theorem contDiff_one_deriv_of_contDiff_two {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (deriv f) := by
  have heq : deriv f = (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)) ∘ fderiv ℝ f := by
    ext z; rfl
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp
    (hf.fderiv_right (m := 1) (by norm_num))

/-- 1D Ornstein–Uhlenbeck Hermite differential operator
$(L_z f)(z) = z f'(z) - \frac{1}{2} f''(z)$. -/
@[expose] def ouHermiteOp (f : ℝ → ℝ) (z : ℝ) : ℝ :=
  z * deriv f z - (1 / 2) * deriv (deriv f) z

theorem ouHermiteOp_def (f : ℝ → ℝ) :
    ouHermiteOp f = fun z ↦ z * deriv f z - (1 / 2) * deriv (deriv f) z := rfl

@[simp, grind =]
theorem ouHermiteOp_apply (f : ℝ → ℝ) (z : ℝ) :
    ouHermiteOp f z = z * deriv f z - (1 / 2) * deriv (deriv f) z := rfl

theorem ouHermiteOp_const (c z : ℝ) :
    ouHermiteOp (fun _ ↦ c) z = 0 := by
  simp [ouHermiteOp_apply]

theorem ouHermiteOp_const_mul (c : ℝ) (f : ℝ → ℝ) (z : ℝ) :
    ouHermiteOp (fun u ↦ c * f u) z = c * ouHermiteOp f z := by
  have hd1 : deriv (fun u : ℝ ↦ c * f u) = fun u ↦ c * deriv f u := by
    ext u; exact deriv_const_mul_field c
  have hd2 : deriv (deriv (fun u ↦ c * f u)) z = c * deriv (deriv f) z := by
    rw [hd1]
    exact deriv_const_mul_field c
  rw [ouHermiteOp_apply, ouHermiteOp_apply, hd2, congrFun hd1 z]
  ring

theorem ouHermiteOp_add {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (z : ℝ) :
    ouHermiteOp (fun u ↦ f u + g u) z = ouHermiteOp f z + ouHermiteOp g z := by
  have hd1 : deriv (fun u ↦ f u + g u) = fun u ↦ deriv f u + deriv g u := by
    ext u; exact deriv_add (hf.differentiable two_ne_zero u) (hg.differentiable two_ne_zero u)
  have hdf : Differentiable ℝ (deriv f) :=
    (contDiff_one_deriv_of_contDiff_two hf).differentiable one_ne_zero
  have hdg : Differentiable ℝ (deriv g) :=
    (contDiff_one_deriv_of_contDiff_two hg).differentiable one_ne_zero
  have hd2 : deriv (deriv (fun u ↦ f u + g u)) z = deriv (deriv f) z + deriv (deriv g) z := by
    rw [hd1]; exact deriv_add (hdf z) (hdg z)
  rw [ouHermiteOp_apply, ouHermiteOp_apply, ouHermiteOp_apply, hd2, congrFun hd1 z]
  ring

theorem ouHermiteOp_sub {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (z : ℝ) :
    ouHermiteOp (fun u ↦ f u - g u) z = ouHermiteOp f z - ouHermiteOp g z := by
  have hneg : ContDiff ℝ 2 (fun u ↦ (-1 : ℝ) * g u) := contDiff_const.mul hg
  have heq : (fun u ↦ f u - g u) = fun u ↦ f u + (-1 : ℝ) * g u := by ext u; ring
  rw [heq, ouHermiteOp_add hf hneg, ouHermiteOp_const_mul]
  ring

/-- Generator bridge: pulling `ornsteinUhlenbeckGenerator γ 0 (g * γ)` back along the stationary
scaling $\xi = g \sqrt{\gamma} z$ ($\gamma \ge 0$) produces $-\gamma \cdot \mathrm{ouHermiteOp}$. -/
theorem ornsteinUhlenbeckGenerator_comp_scale_eq_neg_ouHermiteOp {γ : ℝ} (hγ : 0 ≤ γ) (g : ℝ)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (z : ℝ) :
    ornsteinUhlenbeckGenerator γ 0 (g * γ) f (g * Real.sqrt γ * z) =
      -γ * ouHermiteOp (fun u ↦ f (g * Real.sqrt γ * u)) z := by
  let s : ℝ := g * Real.sqrt γ
  have hd1 : deriv (fun u ↦ f (s * u)) = fun u ↦ deriv f (s * u) * s := by
    ext u
    have h1 : HasDerivAt (fun v : ℝ ↦ s * v) s u := by simpa using (hasDerivAt_id u).const_mul s
    exact ((hf.differentiable two_ne_zero (s * u)).hasDerivAt.comp u h1).deriv
  have hd2 : deriv (deriv (fun u ↦ f (s * u))) z = deriv (deriv f) (s * z) * s ^ 2 := by
    rw [hd1]
    have hdf : DifferentiableAt ℝ (deriv f) (s * z) :=
      (contDiff_one_deriv_of_contDiff_two hf).differentiable one_ne_zero (s * z)
    have h1 : HasDerivAt (fun v : ℝ ↦ s * v) s z := by simpa using (hasDerivAt_id z).const_mul s
    exact (((hdf.hasDerivAt.comp z h1).mul_const s).congr_deriv (by ring)).deriv
  rw [ornsteinUhlenbeckGenerator_apply, ouHermiteOp_apply, show g * Real.sqrt γ = s from rfl,
    hd2, congrFun hd1 z]
  have hs2 : γ * s ^ 2 = (g * γ) ^ 2 := by
    dsimp [s]; rw [mul_pow, Real.sq_sqrt hγ]; ring
  calc -γ * (s * z - 0) * deriv f (s * z) + 1 / 2 * (g * γ) ^ 2 * deriv (deriv f) (s * z)
      = -γ * (s * z) * deriv f (s * z) + 1 / 2 * (γ * s ^ 2) * deriv (deriv f) (s * z) := by
          rw [hs2]; ring
    _ = -γ * (z * (deriv f (s * z) * s) - 1 / 2 * (deriv (deriv f) (s * z) * s ^ 2)) := by ring

/-- **Weighted Divergence Identity for `ouHermiteOp`**: for any function whose first derivative is
differentiable at $z$,
$(L_z f)(z) e^{-z^2} = -\frac{1}{2} \frac{\mathrm{d}}{\mathrm{d}z}\bigl(f'(z) e^{-z^2}\bigr)$. -/
theorem hasDerivAt_deriv_mul_exp_neg_sq {f : ℝ → ℝ} {z : ℝ}
    (hdf : DifferentiableAt ℝ (deriv f) z) :
    HasDerivAt (fun u ↦ deriv f u * Real.exp (-u ^ 2))
      (-2 * (ouHermiteOp f z * Real.exp (-z ^ 2))) z := by
  have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-u ^ 2)) ((-2 * z) * Real.exp (-z ^ 2)) z := by
    have hq : HasDerivAt (fun u : ℝ ↦ -u ^ 2) (-2 * z) z :=
      ((hasDerivAt_pow 2 z).neg).congr_deriv (by ring)
    simpa [mul_comm] using hq.exp
  refine (hdf.hasDerivAt.mul hexp).congr_deriv ?_
  rw [ouHermiteOp_apply]
  ring

theorem ouHermiteOp_mul_exp_neg_sq_eq_neg_half_deriv {f : ℝ → ℝ} {z : ℝ}
    (hdf : DifferentiableAt ℝ (deriv f) z) :
    ouHermiteOp f z * Real.exp (-z ^ 2) =
      -(1 / 2) * deriv (fun u ↦ deriv f u * Real.exp (-u ^ 2)) z := by
  rw [(hasDerivAt_deriv_mul_exp_neg_sq hdf).deriv]
  ring

theorem integrable_one_add_abs_pow_mul_exp_neg_sq (k : ℕ) :
    Integrable (fun z : ℝ ↦ (1 + |z|) ^ k * Real.exp (-z ^ 2)) := by
  have hpos : IntegrableOn (fun z : ℝ ↦ (1 + z) ^ k * Real.exp (-z ^ 2)) (Ioi 0) := by
    have hi : Integrable (fun z : ℝ ↦
        (Polynomial.eval z ((1 + Polynomial.X) ^ k)) * Real.exp (-z ^ 2)) :=
      TauCeti.integrable_eval_mul_exp_neg_sq ((1 + Polynomial.X) ^ k)
    exact (hi.congr (ae_of_all _ fun z ↦ by simp)).integrableOn
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
  refine ⟨?_, ?_⟩
  · rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
        (Homeomorph.neg ℝ).measurableEmbedding]
    simp only [Function.comp_def, abs_neg, neg_sq, neg_preimage, neg_Iic, neg_zero]
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact hpos.congr_fun (fun z (hz : 0 < z) ↦ by rw [abs_of_pos hz]) measurableSet_Ioi
  · exact hpos.congr_fun (fun z (hz : 0 < z) ↦ by rw [abs_of_pos hz]) measurableSet_Ioi

theorem integrable_mul_exp_neg_sq_of_polyGrowth {g : ℝ → ℝ}
    (hg_meas : AEStronglyMeasurable g volume)
    (hg_bd : ∃ C : ℝ, ∃ k : ℕ, ∀ z : ℝ, |g z| ≤ C * (1 + |z|) ^ k) :
    Integrable (fun z : ℝ ↦ g z * Real.exp (-z ^ 2)) := by
  rcases hg_bd with ⟨C, k, hC⟩
  refine ((integrable_one_add_abs_pow_mul_exp_neg_sq k).const_mul (max C 0)).mono'
    (hg_meas.mul (by fun_prop)) (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc |g z| * Real.exp (-z ^ 2)
      ≤ (C * (1 + |z|) ^ k) * Real.exp (-z ^ 2) := by gcongr; exact hC z
    _ ≤ (max C 0 * (1 + |z|) ^ k) * Real.exp (-z ^ 2) := by
        gcongr; exact le_max_left C 0
    _ = max C 0 * ((1 + |z|) ^ k * Real.exp (-z ^ 2)) := by ring

/-- Vanishing weighted integral of `ouHermiteOp` whenever `f` is $C^2$, `f'` has polynomial growth,
and `(ouHermiteOp f z) * exp(-z²)` is integrable. -/
theorem integral_ouHermiteOp_mul_exp_neg_sq_of_integrable {f : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f)
    (hderiv_bd : ∃ C : ℝ, ∃ k : ℕ, ∀ z : ℝ, |deriv f z| ≤ C * (1 + |z|) ^ k)
    (hint : Integrable (fun z : ℝ ↦ ouHermiteOp f z * Real.exp (-z ^ 2))) :
    (∫ z : ℝ, ouHermiteOp f z * Real.exp (-z ^ 2)) = 0 := by
  have hdf : Differentiable ℝ (deriv f) :=
    (contDiff_one_deriv_of_contDiff_two hf).differentiable one_ne_zero
  have hG_int : Integrable (fun z : ℝ ↦ deriv f z * Real.exp (-z ^ 2)) :=
    integrable_mul_exp_neg_sq_of_polyGrowth hdf.continuous.aestronglyMeasurable hderiv_bd
  have hzero := integral_eq_zero_of_hasDerivAt_of_integrable
    (fun z ↦ hasDerivAt_deriv_mul_exp_neg_sq (hdf z)) (hint.const_mul (-2)) hG_int
  rw [integral_const_mul] at hzero
  linarith

/-- Vanishing weighted integral of `ouHermiteOp` for $C^2$ functions with polynomial derivative
growth up to second order. -/
theorem integral_ouHermiteOp_mul_exp_neg_sq {f : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f)
    (hbd : ∃ C : ℝ, ∃ k : ℕ, ∀ z : ℝ,
      |deriv f z| ≤ C * (1 + |z|) ^ k ∧ |deriv (deriv f) z| ≤ C * (1 + |z|) ^ k) :
    Integrable (fun z : ℝ ↦ ouHermiteOp f z * Real.exp (-z ^ 2)) ∧
      (∫ z : ℝ, ouHermiteOp f z * Real.exp (-z ^ 2)) = 0 := by
  rcases hbd with ⟨C, k, hCk⟩
  have hdf : ContDiff ℝ 1 (deriv f) := contDiff_one_deriv_of_contDiff_two hf
  have hd2f : Continuous (deriv (deriv f)) := hdf.continuous_deriv le_rfl
  have hi1 : Integrable (fun z : ℝ ↦ (z * deriv f z) * Real.exp (-z ^ 2)) := by
    refine integrable_mul_exp_neg_sq_of_polyGrowth
      (continuous_id.mul hdf.continuous).aestronglyMeasurable ⟨max C 0, k + 1, fun z ↦ ?_⟩
    rw [abs_mul, pow_succ]
    have hz : |z| ≤ 1 + |z| := by linarith [abs_nonneg z]
    calc |z| * |deriv f z|
        ≤ (1 + |z|) * (max C 0 * (1 + |z|) ^ k) :=
          mul_le_mul hz ((hCk z).1.trans (mul_le_mul_of_nonneg_right (le_max_left C 0)
            (by positivity))) (abs_nonneg _) (by positivity)
      _ = max C 0 * ((1 + |z|) ^ k * (1 + |z|)) := by ring
  have hi2 : Integrable (fun z : ℝ ↦ deriv (deriv f) z * Real.exp (-z ^ 2)) :=
    integrable_mul_exp_neg_sq_of_polyGrowth hd2f.aestronglyMeasurable
      ⟨C, k, fun z ↦ (hCk z).2⟩
  have hint : Integrable (fun z : ℝ ↦ ouHermiteOp f z * Real.exp (-z ^ 2)) := by
    have heq : (fun z : ℝ ↦ ouHermiteOp f z * Real.exp (-z ^ 2)) =
        fun z : ℝ ↦ (z * deriv f z) * Real.exp (-z ^ 2) -
          (1 / 2) * (deriv (deriv f) z * Real.exp (-z ^ 2)) := by
      ext z; rw [ouHermiteOp_apply]; ring
    rw [heq]; exact hi1.sub (hi2.const_mul (1 / 2))
  exact ⟨hint, integral_ouHermiteOp_mul_exp_neg_sq_of_integrable hf
    ⟨C, k, fun z ↦ (hCk z).1⟩ hint⟩

/-- Resnick's general-flow augmented spatial-$z$ evolution operator
$\kappa \Delta_{\mathbf{x}} \phi - \mathbf{v}(\mathbf{x}, g\sqrt{\gamma}z) \cdot \nabla_{\mathbf{x}}
\phi - \gamma L_z \phi$. -/
@[expose] def resnickGeneralOp {d : ℕ} (κ g γ : ℝ)
    (v : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (ϕ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (z : ℝ) : ℝ :=
  κ * (Δ (fun y ↦ ϕ y z)) x -
    advectionOp (fun y ↦ v y (g * Real.sqrt γ * z)) (fun y ↦ ϕ y z) x -
    γ * ouHermiteOp (fun z' ↦ ϕ x z') z

@[simp, grind =]
theorem resnickGeneralOp_apply {d : ℕ} (κ g γ : ℝ)
    (v : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (ϕ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (z : ℝ) :
    resnickGeneralOp κ g γ v ϕ x z =
      κ * (Δ (fun y ↦ ϕ y z)) x -
        advectionOp (fun y ↦ v y (g * Real.sqrt γ * z)) (fun y ↦ ϕ y z) x -
        γ * ouHermiteOp (fun z' ↦ ϕ x z') z := rfl

/-- Resnick's augmented PDE for a general random velocity field $\mathbf{v}(\mathbf{x}, \xi, t)$
driven by a stationary Ornstein–Uhlenbeck process:
$\partial_t \psi + \mathbf{v}(\mathbf{x}, g\sqrt{\gamma}z, t) \cdot \nabla\psi +
\gamma (z \partial_z - \frac{1}{2}\partial_z^2)\psi = \kappa \Delta\psi$ with initial profile
$\psi(\mathbf{x}, z, 0) = T_I(\mathbf{x})$. -/
structure SolvesResnickGeneralPDE {d : ℕ} (κ g γ : ℝ)
    (v : EuclideanSpace ℝ (Fin d) → ℝ → ℝ → EuclideanSpace ℝ (Fin d))
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ)
    (T_I : EuclideanSpace ℝ (Fin d) → ℝ) : Prop where
  differentiable_time : ∀ x z t, DifferentiableAt ℝ (fun s ↦ ψ x z s) t
  pde_eq : ∀ x z t,
    deriv (fun s ↦ ψ x z s) t +
      advectionOp (fun y ↦ v y (g * Real.sqrt γ * z) t) (fun y ↦ ψ y z t) x +
      γ * ouHermiteOp (fun z' ↦ ψ x z' t) z =
      κ * (Δ (fun y ↦ ψ y z t)) x
  init_eq : ∀ x z, ψ x z 0 = T_I x

/-- Resnick's multiplicative-flow spatial-$z$ evolution operator
$\kappa \Delta_{\mathbf{x}} \phi - g\sqrt{\gamma}z (\mathbf{v}(\mathbf{x}) \cdot \nabla_{\mathbf{x}}
\phi) - \gamma L_z \phi$. -/
@[expose] def resnickMultiplicativeOp {d : ℕ} (κ g γ : ℝ)
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ϕ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (z : ℝ) : ℝ :=
  κ * (Δ (fun y ↦ ϕ y z)) x -
    g * Real.sqrt γ * z * advectionOp v (fun y ↦ ϕ y z) x -
    γ * ouHermiteOp (fun z' ↦ ϕ x z') z

@[simp, grind =]
theorem resnickMultiplicativeOp_apply {d : ℕ} (κ g γ : ℝ)
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ϕ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (z : ℝ) :
    resnickMultiplicativeOp κ g γ v ϕ x z =
      κ * (Δ (fun y ↦ ϕ y z)) x -
        g * Real.sqrt γ * z * advectionOp v (fun y ↦ ϕ y z) x -
        γ * ouHermiteOp (fun z' ↦ ϕ x z') z := rfl

/-- Resnick's augmented PDE for a multiplicative Ornstein–Uhlenbeck velocity field
$\xi(t) \mathbf{v}(\mathbf{x}, t)$:
$\partial_t \psi + g\sqrt{\gamma}z (\mathbf{v}(\mathbf{x}, t) \cdot \nabla\psi) +
\gamma (z \partial_z - \frac{1}{2}\partial_z^2)\psi = \kappa \Delta\psi$ with initial profile
$\psi(\mathbf{x}, z, 0) = T_I(\mathbf{x})$. -/
structure SolvesResnickMultiplicativePDE {d : ℕ} (κ g γ : ℝ)
    (v : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ)
    (T_I : EuclideanSpace ℝ (Fin d) → ℝ) : Prop where
  differentiable_time : ∀ x z t, DifferentiableAt ℝ (fun s ↦ ψ x z s) t
  pde_eq : ∀ x z t,
    deriv (fun s ↦ ψ x z s) t +
      g * Real.sqrt γ * z * advectionOp (fun y ↦ v y t) (fun y ↦ ψ y z t) x +
      γ * ouHermiteOp (fun z' ↦ ψ x z' t) z =
      κ * (Δ (fun y ↦ ψ y z t)) x
  init_eq : ∀ x z, ψ x z 0 = T_I x

/-- Exact specialization equivalence: for a multiplicative velocity field
$\mathbf{v}(\mathbf{x}, \xi, t) = \xi \cdot \mathbf{v}_0(\mathbf{x}, t)$,
`SolvesResnickGeneralPDE` and `SolvesResnickMultiplicativePDE` coincide identically. -/
theorem solvesResnickGeneralPDE_multiplicative_iff {d : ℕ} (κ g γ : ℝ)
    (v₀ : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ)
    (T_I : EuclideanSpace ℝ (Fin d) → ℝ) :
    SolvesResnickGeneralPDE κ g γ (fun x ξ t ↦ ξ • v₀ x t) ψ T_I ↔
      SolvesResnickMultiplicativePDE κ g γ v₀ ψ T_I := by
  have hadv : ∀ x z t,
      advectionOp (fun y ↦ (g * Real.sqrt γ * z) • v₀ y t) (fun y ↦ ψ y z t) x =
        g * Real.sqrt γ * z * advectionOp (fun y ↦ v₀ y t) (fun y ↦ ψ y z t) x := fun x z t ↦ by
    simp [advectionOp_apply, real_inner_smul_left]
  refine ⟨fun h ↦ ⟨h.differentiable_time, fun x z t ↦ ?_, h.init_eq⟩,
    fun h ↦ ⟨h.differentiable_time, fun x z t ↦ ?_, h.init_eq⟩⟩
  · have he := h.pde_eq x z t
    rw [hadv x z t] at he
    exact he
  · have he := h.pde_eq x z t
    rw [← hadv x z t] at he
    exact he

/-! #### Multi-Variable Ornstein–Uhlenbeck Product-Gaussian Generalization -/

/-- $M$-variable normalized product-Gaussian expectation functional
$\Psi(x, t) = \pi^{-M/2} \int_{\mathbb{R}^M} \psi(x, \mathbf{z}, t)
\exp\bigl(-\sum_{m=1}^M z_m^2\bigr)\,\mathrm{d}\mathbf{z}$ for flows driven by $M$ independent
stationary Ornstein–Uhlenbeck processes. -/
@[expose] def multiOUGaussianAvg {E : Type*} (M : ℕ) (ψ : E → (Fin M → ℝ) → ℝ → ℝ)
    (x : E) (t : ℝ) : ℝ :=
  Real.pi ^ (-(M : ℝ) / 2) *
    ∫ zs : Fin M → ℝ, ψ x zs t * Real.exp (-∑ m : Fin M, (zs m) ^ 2)

@[simp, grind =]
theorem multiOUGaussianAvg_apply {E : Type*} (M : ℕ) (ψ : E → (Fin M → ℝ) → ℝ → ℝ)
    (x : E) (t : ℝ) :
    multiOUGaussianAvg M ψ x t =
      Real.pi ^ (-(M : ℝ) / 2) *
        ∫ zs : Fin M → ℝ, ψ x zs t * Real.exp (-∑ m : Fin M, (zs m) ^ 2) := rfl

/-- At $M = 1$, `multiOUGaussianAvg 1` coincides with `ouGaussianAvg`. -/
theorem multiOUGaussianAvg_one_eq_ouGaussianAvg {d : ℕ}
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    multiOUGaussianAvg 1 (fun y zs s ↦ ψ y (zs 0) s) x t = ouGaussianAvg ψ x t := by
  rw [multiOUGaussianAvg_apply, ouGaussianAvg_apply]
  have hpow : Real.pi ^ (-((1 : ℕ) : ℝ) / 2) = 1 / Real.sqrt Real.pi := by
    rw [Nat.cast_one, Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg Real.pi_pos.le]
    congr 1; ring
  have hmp : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) ℝ)
      (volume : Measure (Fin 1 → ℝ)) (volume : Measure ℝ) :=
    volume_preserving_funUnique (Fin 1) ℝ
  have hint_eq := hmp.integral_comp' (fun z : ℝ ↦ ψ x z t * Real.exp (-z ^ 2))
  simp only [MeasurableEquiv.funUnique_apply] at hint_eq
  have hsum : (fun zs : Fin 1 → ℝ ↦ ψ x (zs 0) t * Real.exp (-∑ m : Fin 1, (zs m) ^ 2)) =
      fun zs ↦ ψ x (zs 0) t * Real.exp (-(zs 0) ^ 2) := by
    ext zs; simp
  have h0def : (fun zs : Fin 1 → ℝ ↦ ψ x (zs 0) t * Real.exp (-(zs 0) ^ 2)) =
      fun zs ↦ ψ x (zs default) t * Real.exp (-(zs default) ^ 2) := rfl
  rw [hpow, hsum, h0def, hint_eq]

/-- Product-Gaussian measure bridge: `multiOUGaussianAvg M` equals integration against the $M$-fold
product measure `Measure.pi (fun _ : Fin M ↦ gaussianReal 0 (1 / 2))`. -/
theorem multiOUGaussianAvg_eq_integral_pi_gaussianReal {E : Type*} (M : ℕ)
    (ψ : E → (Fin M → ℝ) → ℝ → ℝ) (x : E) (t : ℝ) :
    multiOUGaussianAvg M ψ x t =
      ∫ zs : Fin M → ℝ, ψ x zs t ∂(Measure.pi fun _ : Fin M ↦ gaussianReal 0 (1 / 2 : ℝ≥0)) := by
  have hv : (1 / 2 : ℝ≥0) ≠ 0 := by norm_num
  have hγ : (volume.withDensity fun z : ℝ ↦ ENNReal.ofReal (gaussianPDFReal 0 (1 / 2 : ℝ≥0) z)) =
      gaussianReal 0 (1 / 2 : ℝ≥0) := by
    rw [gaussianReal_of_var_ne_zero 0 hv, gaussianPDF_def]
  have : IsProbabilityMeasure
      (volume.withDensity fun z : ℝ ↦ ENNReal.ofReal (gaussianPDFReal 0 (1 / 2 : ℝ≥0) z)) := by
    rw [hγ]; infer_instance
  have hpi : (Measure.pi fun _ : Fin M ↦ gaussianReal 0 (1 / 2 : ℝ≥0)) =
      (volume : Measure (Fin M → ℝ)).withDensity fun zs ↦
        ENNReal.ofReal (∏ m : Fin M, gaussianPDFReal 0 (1 / 2 : ℝ≥0) (zs m)) := by
    have hfam : (fun _ : Fin M ↦ gaussianReal 0 (1 / 2 : ℝ≥0)) =
        fun _ : Fin M ↦ volume.withDensity fun z : ℝ ↦
          ENNReal.ofReal (gaussianPDFReal 0 (1 / 2 : ℝ≥0) z) :=
      funext fun _ ↦ hγ.symm
    have hvol : (Measure.pi fun _ : Fin M ↦ (volume : Measure ℝ)) = volume := volume_pi
    rw [hfam,
      TauCeti.pi_withDensity (fun _ : Fin M ↦ (volume : Measure ℝ))
        (fun _ ↦ (measurable_gaussianPDFReal 0 (1 / 2 : ℝ≥0)).ennreal_ofReal), hvol]
    exact withDensity_congr_ae (.of_forall fun zs ↦
      (ENNReal.ofReal_prod_of_nonneg fun m _ ↦
        gaussianPDFReal_nonneg 0 (1 / 2 : ℝ≥0) (zs m)).symm)
  have hprod_pdf : ∀ zs : Fin M → ℝ,
      (∏ m : Fin M, gaussianPDFReal 0 (1 / 2 : ℝ≥0) (zs m)) =
        Real.pi ^ (-(M : ℝ) / 2) * Real.exp (-∑ m : Fin M, (zs m) ^ 2) := by
    intro zs
    simp_rw [gaussianPDFReal_zero_half, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, ← Real.exp_sum, Finset.sum_neg_distrib]
    congr 1
    rw [one_div]
    exact Real.inv_sqrt_pow_eq_rpow Real.pi_pos.le M
  have hmeas_prod : Measurable (fun zs : Fin M → ℝ ↦
      ENNReal.ofReal (∏ m : Fin M, gaussianPDFReal 0 (1 / 2 : ℝ≥0) (zs m))) :=
    (Finset.measurable_prod _ fun m _ ↦
      (measurable_gaussianPDFReal 0 (1 / 2 : ℝ≥0)).comp (measurable_pi_apply m)).ennreal_ofReal
  rw [hpi, integral_withDensity_eq_integral_toReal_smul hmeas_prod
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    multiOUGaussianAvg_apply, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun zs ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (Finset.prod_nonneg fun m _ ↦ gaussianPDFReal_nonneg _ _ _),
    hprod_pdf zs, smul_eq_mul]
  ring

/-- $M$-variable Ornstein–Uhlenbeck Hermite operator
$\sum_{m=1}^M \gamma_m (z_m \partial_{z_m} - \frac{1}{2} \partial_{z_m}^2)$. -/
@[expose] def multiOUHermiteOp {M : ℕ} (γ : Fin M → ℝ) (f : (Fin M → ℝ) → ℝ) (zs : Fin M → ℝ) : ℝ :=
  ∑ m : Fin M, γ m * slotLiftOp m ouHermiteOp f zs

@[simp, grind =]
theorem multiOUHermiteOp_apply {M : ℕ} (γ : Fin M → ℝ) (f : (Fin M → ℝ) → ℝ)
    (zs : Fin M → ℝ) :
    multiOUHermiteOp γ f zs = ∑ m : Fin M, γ m * slotLiftOp m ouHermiteOp f zs := rfl

/-- Multi-OU $N$-point Resnick PDE for a velocity field
$\mathbf{v}(\mathbf{x}, \boldsymbol{\xi}, t)$ driven by $M$ independent stationary
Ornstein–Uhlenbeck processes with rates $\gamma_m$ and white-noise couplings $g_m$:
$\partial_t \psi + \sum_{j=1}^N \mathbf{v}(\mathbf{x}_j, (g_m \sqrt{\gamma_m} z_m)_m, t) \cdot
\nabla_{\mathbf{x}_j} \psi + \sum_{m=1}^M \gamma_m L_{z_m} \psi = \kappa \sum_{j=1}^N
\Delta_{\mathbf{x}_j} \psi$. -/
structure SolvesMultiOUResnickPDE {N M d : ℕ} (κ : ℝ) (g γ : Fin M → ℝ)
    (v : EuclideanSpace ℝ (Fin d) → (Fin M → ℝ) → ℝ → EuclideanSpace ℝ (Fin d))
    (ψ : (Fin N → EuclideanSpace ℝ (Fin d)) → (Fin M → ℝ) → ℝ → ℝ)
    (Ψ_I : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ) : Prop where
  differentiable_time : ∀ xs zs t, DifferentiableAt ℝ (fun s ↦ ψ xs zs s) t
  pde_eq : ∀ xs zs t,
    deriv (fun s ↦ ψ xs zs s) t +
      nPointSumOp N (advectionOp (fun y ↦ v y (fun m ↦ g m * Real.sqrt (γ m) * zs m) t))
        (fun ys ↦ ψ ys zs t) xs +
      multiOUHermiteOp γ (fun ws ↦ ψ xs ws t) zs =
      κ * nPointSumOp N (fun f ↦ Δ f) (fun ys ↦ ψ ys zs t) xs
  init_eq : ∀ xs zs, ψ xs zs 0 = Ψ_I xs

/-! #### Projected Moment Equation After Normalized Gaussian Integration -/

/-- Projected moment PDE obtained by integrating Resnick's multiplicative-flow equation against
$\pi^{-1/2} e^{-z^2}$:
$\partial_t \Psi(\mathbf{x}, t) + \frac{1}{\sqrt{\pi}} \int_{-\infty}^{+\infty} g \sqrt{\gamma} z
(\mathbf{v}(\mathbf{x}, t) \cdot \nabla\psi(\mathbf{x}, z, t)) e^{-z^2}\,\mathrm{d}z =
\kappa \Delta\Psi(\mathbf{x}, t)$ with $\Psi(\mathbf{x}, 0) = T_I(\mathbf{x})$. -/
structure SolvesOUGaussianProjectedPDE {d : ℕ} (κ g γ : ℝ)
    (v : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ)
    (T_I : EuclideanSpace ℝ (Fin d) → ℝ) : Prop where
  differentiable_time : ∀ x t, DifferentiableAt ℝ (fun s ↦ ouGaussianAvg ψ x s) t
  proj_eq : ∀ x t,
    deriv (fun s ↦ ouGaussianAvg ψ x s) t +
      (1 / Real.sqrt Real.pi) *
        (∫ z : ℝ, g * Real.sqrt γ * z *
          advectionOp (fun y ↦ v y t) (fun y ↦ ψ y z t) x * Real.exp (-z ^ 2)) =
      κ * (Δ (fun y ↦ ouGaussianAvg ψ y t)) x
  init_eq : ∀ x, ouGaussianAvg ψ x 0 = T_I x

/-- Classical regularity and local polynomial-in-$z$ growth hypotheses under which differentiation
in $(x, t)$ commutes with Gaussian averaging against $\pi^{-1/2} e^{-z^2}$ and the Hermite term
$\gamma L_z \psi$ integrates to zero. -/
structure SmoothPolyGrowthOU {d : ℕ} (ψ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ) : Prop where
  contDiff_space : ∀ z t, ContDiff ℝ 2 (fun y ↦ ψ y z t)
  contDiff_z : ∀ x t, ContDiff ℝ 2 (fun z ↦ ψ x z t)
  continuous_z_time_deriv : ∀ x s, Continuous (fun z ↦ deriv (fun τ ↦ ψ x z τ) s)
  continuous_z_space : ∀ y t, Continuous (fun z ↦ ψ y z t)
  continuous_z_fderiv1 : ∀ y t, Continuous (fun z ↦ fderiv ℝ (fun w ↦ ψ w z t) y)
  continuous_z_fderiv2 : ∀ y t, Continuous (fun z ↦ fderiv ℝ (fderiv ℝ (fun w ↦ ψ w z t)) y)
  bound_time : ∀ x t, ∃ δ > 0, ∃ C : ℝ, ∃ k : ℕ,
    (∀ z, |ψ x z t| ≤ C * (1 + |z|) ^ k) ∧
    (∀ s ∈ ball t δ, ∀ z, |deriv (fun τ ↦ ψ x z τ) s| ≤ C * (1 + |z|) ^ k)
  bound_space : ∀ x t, ∃ δ > 0, ∃ C : ℝ, ∃ k : ℕ, ∀ y ∈ ball x δ, ∀ z,
    |ψ y z t| ≤ C * (1 + |z|) ^ k ∧
    ‖fderiv ℝ (fun w ↦ ψ w z t) y‖ ≤ C * (1 + |z|) ^ k ∧
    ‖fderiv ℝ (fderiv ℝ (fun w ↦ ψ w z t)) y‖ ≤ C * (1 + |z|) ^ k
  bound_z : ∀ x t, ∃ C : ℝ, ∃ k : ℕ, ∀ z,
    |deriv (fun u ↦ ψ x u t) z| ≤ C * (1 + |z|) ^ k ∧
    |deriv (deriv (fun u ↦ ψ x u t)) z| ≤ C * (1 + |z|) ^ k

private lemma hasDerivAt_ouGaussianAvg_time {d : ℕ} {ψ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ}
    (hdiff : ∀ x z t, DifferentiableAt ℝ (fun s ↦ ψ x z s) t)
    (hreg : SmoothPolyGrowthOU ψ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    Integrable (fun z : ℝ ↦ deriv (fun τ ↦ ψ x z τ) t * Real.exp (-z ^ 2)) ∧
      HasDerivAt (fun s ↦ ouGaussianAvg ψ x s)
        ((1 / Real.sqrt Real.pi) *
          ∫ z : ℝ, deriv (fun τ ↦ ψ x z τ) t * Real.exp (-z ^ 2)) t := by
  rcases hreg.bound_time x t with ⟨δ, hδ, C, k, hbd0, hbd1⟩
  let F : ℝ → ℝ → ℝ := fun s z ↦ ψ x z s * Real.exp (-z ^ 2)
  let F' : ℝ → ℝ → ℝ := fun s z ↦ deriv (fun τ ↦ ψ x z τ) s * Real.exp (-z ^ 2)
  have hdom := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    (s := ball t δ) (bound := fun z ↦ max C 0 * ((1 + |z|) ^ k * Real.exp (-z ^ 2)))
    (ball_mem_nhds t hδ)
    (Eventually.of_forall fun s ↦
      ((hreg.continuous_z_space x s).mul (by fun_prop)).aestronglyMeasurable)
    (integrable_mul_exp_neg_sq_of_polyGrowth (hreg.continuous_z_space x t).aestronglyMeasurable
      ⟨C, k, hbd0⟩)
    (((hreg.continuous_z_time_deriv x t).mul (by fun_prop)).aestronglyMeasurable)
    (ae_of_all _ fun z s hs ↦ by
      dsimp [F']
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      calc |deriv (fun τ ↦ ψ x z τ) s| * Real.exp (-z ^ 2)
          ≤ (C * (1 + |z|) ^ k) * Real.exp (-z ^ 2) := by gcongr; exact hbd1 s hs z
        _ ≤ (max C 0 * (1 + |z|) ^ k) * Real.exp (-z ^ 2) := by gcongr; exact le_max_left C 0
        _ = max C 0 * ((1 + |z|) ^ k * Real.exp (-z ^ 2)) := by ring)
    ((integrable_one_add_abs_pow_mul_exp_neg_sq k).const_mul (max C 0))
    (ae_of_all _ fun z s _ ↦ (hdiff x z s).hasDerivAt.mul_const (Real.exp (-z ^ 2)))
  exact ⟨hdom.1, hdom.2.const_mul (1 / Real.sqrt Real.pi)⟩

private lemma laplacian_ouGaussianAvg_eq {d : ℕ} {ψ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ}
    (hreg : SmoothPolyGrowthOU ψ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    Integrable (fun z : ℝ ↦ (Δ (fun y ↦ ψ y z t)) x * Real.exp (-z ^ 2)) ∧
      (Δ (fun y ↦ ouGaussianAvg ψ y t)) x =
        (1 / Real.sqrt Real.pi) *
          ∫ z : ℝ, (Δ (fun y ↦ ψ y z t)) x * Real.exp (-z ^ 2) := by
  let E := EuclideanSpace ℝ (Fin d)
  rcases hreg.bound_space x t with ⟨δ, hδ, C, k, hbd⟩
  let G : E → ℝ := fun y ↦ ∫ z : ℝ, ψ y z t * Real.exp (-z ^ 2)
  let G₁ : E → (E →L[ℝ] ℝ) := fun y ↦
    ∫ z : ℝ, Real.exp (-z ^ 2) • fderiv ℝ (fun w ↦ ψ w z t) y
  have hcont_smul1 : ∀ y : E,
      Continuous (fun z : ℝ ↦ Real.exp (-z ^ 2) • fderiv ℝ (fun w ↦ ψ w z t) y) := fun y ↦
    (by fun_prop : Continuous fun z : ℝ ↦ Real.exp (-z ^ 2)).smul (hreg.continuous_z_fderiv1 y t)
  have hcont_smul2 :
      Continuous (fun z : ℝ ↦ Real.exp (-z ^ 2) • fderiv ℝ (fderiv ℝ (fun w ↦ ψ w z t)) x) :=
    (by fun_prop : Continuous fun z : ℝ ↦ Real.exp (-z ^ 2)).smul (hreg.continuous_z_fderiv2 x t)
  have hG_fderiv : ∀ y ∈ ball x δ, HasFDerivAt G (G₁ y) y := by
    intro y hy
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := fun w z ↦ ψ w z t * Real.exp (-z ^ 2))
      (F' := fun w z ↦ Real.exp (-z ^ 2) • fderiv ℝ (fun u ↦ ψ u z t) w)
      (s := ball x δ) (bound := fun z ↦ max C 0 * ((1 + |z|) ^ k * Real.exp (-z ^ 2)))
      (isOpen_ball.mem_nhds hy)
      (Eventually.of_forall fun w ↦
        ((hreg.continuous_z_space w t).mul (by fun_prop)).aestronglyMeasurable)
      (integrable_mul_exp_neg_sq_of_polyGrowth (hreg.continuous_z_space y t).aestronglyMeasurable
        ⟨C, k, fun z ↦ (hbd y hy z).1⟩)
      (hcont_smul1 y).aestronglyMeasurable
      (ae_of_all _ fun z w hw ↦ by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        calc Real.exp (-z ^ 2) * ‖fderiv ℝ (fun u ↦ ψ u z t) w‖
            ≤ Real.exp (-z ^ 2) * (C * (1 + |z|) ^ k) := by gcongr; exact (hbd w hw z).2.1
          _ ≤ Real.exp (-z ^ 2) * (max C 0 * (1 + |z|) ^ k) := by gcongr; exact le_max_left C 0
          _ = max C 0 * ((1 + |z|) ^ k * Real.exp (-z ^ 2)) := by ring)
      ((integrable_one_add_abs_pow_mul_exp_neg_sq k).const_mul (max C 0))
      (ae_of_all _ fun z w _ ↦ by
        have hd := ((hreg.contDiff_space z t).differentiable two_ne_zero w).hasFDerivAt
        simpa [mul_comm (Real.exp (-z ^ 2)), smul_eq_mul] using
          hd.mul_const (Real.exp (-z ^ 2)))
  have hG₁_int : ∀ y ∈ ball x δ,
      Integrable (fun z : ℝ ↦ Real.exp (-z ^ 2) • fderiv ℝ (fun w ↦ ψ w z t) y) := by
    intro y hy
    refine ((integrable_one_add_abs_pow_mul_exp_neg_sq k).const_mul (max C 0)).mono'
      (hcont_smul1 y).aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-z ^ 2) * ‖fderiv ℝ (fun w ↦ ψ w z t) y‖
        ≤ Real.exp (-z ^ 2) * (max C 0 * (1 + |z|) ^ k) := by
          gcongr
          exact (hbd y hy z).2.1.trans
            (mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity))
      _ = max C 0 * ((1 + |z|) ^ k * Real.exp (-z ^ 2)) := by ring
  have hG₂_int : Integrable
      (fun z : ℝ ↦ Real.exp (-z ^ 2) • fderiv ℝ (fderiv ℝ (fun w ↦ ψ w z t)) x) := by
    refine ((integrable_one_add_abs_pow_mul_exp_neg_sq k).const_mul (max C 0)).mono'
      hcont_smul2.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-z ^ 2) * ‖fderiv ℝ (fderiv ℝ (fun w ↦ ψ w z t)) x‖
        ≤ Real.exp (-z ^ 2) * (max C 0 * (1 + |z|) ^ k) := by
          gcongr
          exact (hbd x (mem_ball_self hδ) z).2.2.trans
            (mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity))
      _ = max C 0 * ((1 + |z|) ^ k * Real.exp (-z ^ 2)) := by ring
  have hG₁_fderiv : HasFDerivAt G₁
      (∫ z : ℝ, Real.exp (-z ^ 2) • fderiv ℝ (fderiv ℝ (fun w ↦ ψ w z t)) x) x := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := fun w z ↦ Real.exp (-z ^ 2) • fderiv ℝ (fun u ↦ ψ u z t) w)
      (F' := fun w z ↦ Real.exp (-z ^ 2) • fderiv ℝ (fderiv ℝ (fun u ↦ ψ u z t)) w)
      (s := ball x δ) (bound := fun z ↦ max C 0 * ((1 + |z|) ^ k * Real.exp (-z ^ 2)))
      (ball_mem_nhds x hδ)
      (Eventually.of_forall fun w ↦ (hcont_smul1 w).aestronglyMeasurable)
      (hG₁_int x (mem_ball_self hδ))
      hcont_smul2.aestronglyMeasurable
      (ae_of_all _ fun z w hw ↦ by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        calc Real.exp (-z ^ 2) * ‖fderiv ℝ (fderiv ℝ (fun u ↦ ψ u z t)) w‖
            ≤ Real.exp (-z ^ 2) * (max C 0 * (1 + |z|) ^ k) := by
              gcongr
              exact (hbd w hw z).2.2.trans
                (mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity))
          _ = max C 0 * ((1 + |z|) ^ k * Real.exp (-z ^ 2)) := by ring)
      ((integrable_one_add_abs_pow_mul_exp_neg_sq k).const_mul (max C 0))
      (ae_of_all _ fun z w _ ↦ by
        have hd : DifferentiableAt ℝ (fderiv ℝ (fun u ↦ ψ u z t)) w :=
          ((hreg.contDiff_space z t).fderiv_right (m := 1) (by norm_num)).differentiable
            one_ne_zero w
        exact hd.hasFDerivAt.const_smul (Real.exp (-z ^ 2)))
  let c_pi : ℝ := 1 / Real.sqrt Real.pi
  have havg_eq : (fun y ↦ ouGaussianAvg ψ y t) = c_pi • G := rfl
  have hfderiv_avg : fderiv ℝ (fun y ↦ ouGaussianAvg ψ y t) =ᶠ[𝓝 x] fun y ↦ c_pi • G₁ y := by
    filter_upwards [ball_mem_nhds x hδ] with y hy
    rw [havg_eq]
    exact ((hG_fderiv y hy).const_smul c_pi).fderiv
  have hfderiv2_avg : HasFDerivAt (fderiv ℝ (fun y ↦ ouGaussianAvg ψ y t))
      (c_pi • ∫ z : ℝ, Real.exp (-z ^ 2) • fderiv ℝ (fderiv ℝ (fun w ↦ ψ w z t)) x) x :=
    (hG₁_fderiv.const_smul c_pi).congr_of_eventuallyEq hfderiv_avg
  have hΔ_psi_eq : ∀ z : ℝ, (Δ (fun y ↦ ψ y z t)) x * Real.exp (-z ^ 2) =
      ∑ i : Fin d,
        ((Real.exp (-z ^ 2) • fderiv ℝ (fderiv ℝ (fun w ↦ ψ w z t)) x)
          (EuclideanSpace.single i 1)) (EuclideanSpace.single i 1) := by
    intro z
    rw [laplacian_eq_sum_partialDeriv_of_contDiffAt (hreg.contDiff_space z t).contDiffAt,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcomp_eq : partialDeriv i (fun y ↦ ψ y z t) =
        (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))) ∘
          fderiv ℝ (fun y ↦ ψ y z t) := by
      ext y; rfl
    have hdf : DifferentiableAt ℝ (fderiv ℝ (fun y ↦ ψ y z t)) x :=
      ((hreg.contDiff_space z t).fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
    have hf2 := ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).hasFDerivAt.comp
      x hdf.hasFDerivAt).fderiv
    rw [partialDeriv_apply, hcomp_eq, hf2]
    simp [mul_comm]
  have hev2_int : ∀ i : Fin d, Integrable (fun z : ℝ ↦
      ((Real.exp (-z ^ 2) • fderiv ℝ (fderiv ℝ (fun w ↦ ψ w z t)) x)
        (EuclideanSpace.single i 1)) (EuclideanSpace.single i 1)) := by
    intro i
    let ev2 : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).comp
        (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) (EuclideanSpace.single i (1 : ℝ)))
    exact ev2.integrable_comp hG₂_int
  have hΔ_int : Integrable (fun z : ℝ ↦ (Δ (fun y ↦ ψ y z t)) x * Real.exp (-z ^ 2)) := by
    simp_rw [hΔ_psi_eq]
    exact integrable_finsetSum _ fun i _ ↦ hev2_int i
  refine ⟨hΔ_int, ?_⟩
  rw [laplacian_eq_sum_partialDeriv hfderiv2_avg.differentiableAt]
  have hsum_eval : (∑ i : Fin d, partialDeriv i (partialDeriv i (fun y ↦ ouGaussianAvg ψ y t)) x) =
      c_pi * ∑ i : Fin d,
        ((∫ z : ℝ, Real.exp (-z ^ 2) • fderiv ℝ (fderiv ℝ (fun w ↦ ψ w z t)) x)
          (EuclideanSpace.single i 1)) (EuclideanSpace.single i 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    let ev1 : (E →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))
    have hpar_eq : partialDeriv i (fun y ↦ ouGaussianAvg ψ y t) =
        fun y ↦ ev1 (fderiv ℝ (fun w ↦ ouGaussianAvg ψ w t) y) := rfl
    have hcomp : HasFDerivAt
        (fun y ↦ ev1 (fderiv ℝ (fun w ↦ ouGaussianAvg ψ w t) y))
        (ev1.comp (c_pi • ∫ z : ℝ, Real.exp (-z ^ 2) • fderiv ℝ (fderiv ℝ (fun w ↦ ψ w z t)) x))
        x := ev1.hasFDerivAt.comp x hfderiv2_avg
    rw [partialDeriv_apply, hpar_eq, hcomp.fderiv]
    simp [ev1, smul_eq_mul]
  rw [hsum_eval]
  congr 1
  simp_rw [hΔ_psi_eq]
  rw [integral_finsetSum _ fun i _ ↦ hev2_int i]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 := ContinuousLinearMap.integral_apply hG₂_int (EuclideanSpace.single i (1 : ℝ))
  have h2 := ContinuousLinearMap.integral_apply
    (hG₂_int.apply_continuousLinearMap (EuclideanSpace.single i (1 : ℝ)))
    (EuclideanSpace.single i (1 : ℝ))
  rw [h1, h2]

/-- **Derivation of the Projected Moment Equation**: integrating Resnick's multiplicative-flow PDE
against $\pi^{-1/2} e^{-z^2}$ eliminates the Ornstein–Uhlenbeck Hermite generator $\gamma L_z \psi$
and yields `SolvesOUGaussianProjectedPDE`. -/
theorem solvesOUGaussianProjectedPDE_of_resnickMultiplicativePDE {d : ℕ} {κ g γ : ℝ}
    {v : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ}
    {T_I : EuclideanSpace ℝ (Fin d) → ℝ}
    (hpde : SolvesResnickMultiplicativePDE κ g γ v ψ T_I)
    (hreg : SmoothPolyGrowthOU ψ) :
    SolvesOUGaussianProjectedPDE κ g γ v ψ T_I where
  differentiable_time x t :=
    (hasDerivAt_ouGaussianAvg_time hpde.differentiable_time hreg x t).2.differentiableAt
  proj_eq x t := by
    obtain ⟨hi_dt, hd_t⟩ := hasDerivAt_ouGaussianAvg_time hpde.differentiable_time hreg x t
    obtain ⟨hi_Δ, hΔ_eq⟩ := laplacian_ouGaussianAvg_eq hreg x t
    obtain ⟨hi_herm, hherm_zero⟩ :=
      integral_ouHermiteOp_mul_exp_neg_sq (hreg.contDiff_z x t) (hreg.bound_z x t)
    rcases hreg.bound_space x t with ⟨δ, hδ, C, k, hbd⟩
    have hi_adv : Integrable (fun z : ℝ ↦
        g * Real.sqrt γ * z * advectionOp (fun y ↦ v y t) (fun y ↦ ψ y z t) x *
          Real.exp (-z ^ 2)) := by
      have hadv_eq : ∀ z : ℝ, advectionOp (fun y ↦ v y t) (fun y ↦ ψ y z t) x =
          fderiv ℝ (fun y ↦ ψ y z t) x (v x t) := fun z ↦
        advectionOp_eq_fderiv _ ((hreg.contDiff_space z t).differentiable two_ne_zero x)
      simp_rw [hadv_eq]
      refine integrable_mul_exp_neg_sq_of_polyGrowth
        ((continuous_const.mul continuous_id).mul
          ((ContinuousLinearMap.apply ℝ ℝ (v x t)).continuous.comp
            (hreg.continuous_z_fderiv1 x t))).aestronglyMeasurable
        ⟨|g * Real.sqrt γ| * ‖v x t‖ * max C 0, k + 1, fun z ↦ ?_⟩
      rw [abs_mul, abs_mul, ← Real.norm_eq_abs (fderiv ℝ _ _ _), pow_succ]
      have hz : |z| ≤ 1 + |z| := by linarith [abs_nonneg z]
      have hfnorm : ‖fderiv ℝ (fun y ↦ ψ y z t) x (v x t)‖ ≤
          max C 0 * (1 + |z|) ^ k * ‖v x t‖ := by
        calc ‖fderiv ℝ (fun y ↦ ψ y z t) x (v x t)‖
            ≤ ‖fderiv ℝ (fun y ↦ ψ y z t) x‖ * ‖v x t‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ (max C 0 * (1 + |z|) ^ k) * ‖v x t‖ := by
              gcongr
              exact (hbd x (mem_ball_self hδ) z).2.1.trans
                (mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity))
      calc |g * Real.sqrt γ| * |z| * ‖fderiv ℝ (fun y ↦ ψ y z t) x (v x t)‖
          ≤ |g * Real.sqrt γ| * (1 + |z|) * (max C 0 * (1 + |z|) ^ k * ‖v x t‖) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hz (abs_nonneg _)) hfnorm
              (norm_nonneg _) (by positivity)
        _ = |g * Real.sqrt γ| * ‖v x t‖ * max C 0 * ((1 + |z|) ^ k * (1 + |z|)) := by ring
    have hpde_int :
        (∫ z : ℝ, (deriv (fun s ↦ ψ x z s) t +
            g * Real.sqrt γ * z * advectionOp (fun y ↦ v y t) (fun y ↦ ψ y z t) x +
            γ * ouHermiteOp (fun z' ↦ ψ x z' t) z) * Real.exp (-z ^ 2)) =
        ∫ z : ℝ, κ * (Δ (fun y ↦ ψ y z t)) x * Real.exp (-z ^ 2) :=
      integral_congr_ae (ae_of_all _ fun z ↦ congrArg (· * Real.exp (-z ^ 2)) (hpde.pde_eq x z t))
    have hlhs : (∫ z : ℝ, (deriv (fun s ↦ ψ x z s) t +
            g * Real.sqrt γ * z * advectionOp (fun y ↦ v y t) (fun y ↦ ψ y z t) x +
            γ * ouHermiteOp (fun z' ↦ ψ x z' t) z) * Real.exp (-z ^ 2)) =
        (∫ z : ℝ, deriv (fun s ↦ ψ x z s) t * Real.exp (-z ^ 2)) +
          (∫ z : ℝ, g * Real.sqrt γ * z * advectionOp (fun y ↦ v y t) (fun y ↦ ψ y z t) x *
            Real.exp (-z ^ 2)) +
          γ * (∫ z : ℝ, ouHermiteOp (fun z' ↦ ψ x z' t) z * Real.exp (-z ^ 2)) := by
      have hsplit : (fun z : ℝ ↦ (deriv (fun s ↦ ψ x z s) t +
            g * Real.sqrt γ * z * advectionOp (fun y ↦ v y t) (fun y ↦ ψ y z t) x +
            γ * ouHermiteOp (fun z' ↦ ψ x z' t) z) * Real.exp (-z ^ 2)) =
          (fun z ↦ deriv (fun s ↦ ψ x z s) t * Real.exp (-z ^ 2)) +
            (fun z ↦ g * Real.sqrt γ * z * advectionOp (fun y ↦ v y t) (fun y ↦ ψ y z t) x *
              Real.exp (-z ^ 2)) +
            (fun z ↦ γ * (ouHermiteOp (fun z' ↦ ψ x z' t) z * Real.exp (-z ^ 2))) := by
        ext z; dsimp; ring
      have hsub1 : (∫ z : ℝ,
            ((fun z ↦ deriv (fun s ↦ ψ x z s) t * Real.exp (-z ^ 2)) +
              (fun z ↦ g * Real.sqrt γ * z * advectionOp (fun y ↦ v y t) (fun y ↦ ψ y z t) x *
                Real.exp (-z ^ 2))) z +
              (fun z ↦ γ * (ouHermiteOp (fun z' ↦ ψ x z' t) z * Real.exp (-z ^ 2))) z) =
          (∫ z : ℝ,
            (deriv (fun s ↦ ψ x z s) t * Real.exp (-z ^ 2) +
              g * Real.sqrt γ * z * advectionOp (fun y ↦ v y t) (fun y ↦ ψ y z t) x *
                Real.exp (-z ^ 2))) +
          ∫ z : ℝ, γ * (ouHermiteOp (fun z' ↦ ψ x z' t) z * Real.exp (-z ^ 2)) :=
        integral_add (hi_dt.add hi_adv) (hi_herm.const_mul γ)
      have hsub2 : (∫ z : ℝ,
            deriv (fun s ↦ ψ x z s) t * Real.exp (-z ^ 2) +
              g * Real.sqrt γ * z * advectionOp (fun y ↦ v y t) (fun y ↦ ψ y z t) x *
                Real.exp (-z ^ 2)) =
          (∫ z : ℝ, deriv (fun s ↦ ψ x z s) t * Real.exp (-z ^ 2)) +
          ∫ z : ℝ, g * Real.sqrt γ * z * advectionOp (fun y ↦ v y t) (fun y ↦ ψ y z t) x *
            Real.exp (-z ^ 2) :=
        integral_add hi_dt hi_adv
      rw [hsplit]
      change (∫ z : ℝ,
            ((fun z ↦ deriv (fun s ↦ ψ x z s) t * Real.exp (-z ^ 2)) +
              (fun z ↦ g * Real.sqrt γ * z * advectionOp (fun y ↦ v y t) (fun y ↦ ψ y z t) x *
                Real.exp (-z ^ 2))) z +
              (fun z ↦ γ * (ouHermiteOp (fun z' ↦ ψ x z' t) z * Real.exp (-z ^ 2))) z) = _
      rw [hsub1, hsub2, integral_const_mul]
    have hrhs : (∫ z : ℝ, κ * (Δ (fun y ↦ ψ y z t)) x * Real.exp (-z ^ 2)) =
        κ * ∫ z : ℝ, (Δ (fun y ↦ ψ y z t)) x * Real.exp (-z ^ 2) := by
      simp_rw [mul_assoc κ, integral_const_mul]
    rw [hlhs, hherm_zero, mul_zero, add_zero, hrhs] at hpde_int
    rw [hd_t.deriv, hΔ_eq, ← mul_add, hpde_int]
    ring
  init_eq x := by
    simp only [ouGaussianAvg_apply, hpde.init_eq]
    rw [integral_const_mul]
    calc (1 / Real.sqrt Real.pi) * (T_I x * ∫ z : ℝ, Real.exp (-z ^ 2))
        = T_I x * ((1 / Real.sqrt Real.pi) * ∫ z : ℝ, Real.exp (-z ^ 2)) := by ring
      _ = T_I x := by rw [ouGaussianWeight_integral_one, mul_one]

end ResnickAugmentedPDE

end Papers.arxiv_2202_11223
