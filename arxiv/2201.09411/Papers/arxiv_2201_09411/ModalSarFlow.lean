module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ye Zhang, Chuchu Chen, "Stochastic
   asymptotical regularization for linear inverse problems", arXiv:2201.09411 (v1),
   https://arxiv.org/abs/2201.09411, DOI: https://doi.org/10.1088/1361-6420/aca70f. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Papers.arxiv_2201_09411.IndexFunctions
public import Papers.arxiv_2201_09411.SingularShowalter
public import Papers.arxiv_2201_09411.StochasticFlow

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Papers.arxiv_2201_09411.GaussianWienerSeries
import TauCeti.Analysis.ODE.Gronwall

/-!
# Modal Stochastic Asymptotical Regularization (SAR) Flow

Formalizes Proposition 3 and the scalar modal Ornstein–Uhlenbeck variance analysis
for Ye Zhang and Chuchu Chen, *Stochastic asymptotical regularization for linear inverse problems*
(`arXiv:2201.09411v1`, `ChenZhang.tex`), under standard Lean axioms:

1. **Modal mean, variance, and closed-form solution**: `modalSarMean`, `modalSarVariance`,
   `modalSarL2`, mean/variance identities, Gaussian law `hasLaw_modalSarL2`, and weak convergence
   to the degenerate limit `gaussianReal (y_vj / lam_j) 0` when `f(t) → 0` as `t → ∞`.
2. **Integral-SDE uniqueness via Grönwall**: `IsModalSarIntegralSolution` formalizing the scalar
   linear SDE, proof that `modalSarL2` is an integral solution
   (`isModalSarIntegralSolution_modalSarL2`), and pathwise `L²(P)` uniqueness
   (`eq_modalSarL2_of_isModalSarIntegralSolution`).
3. **Literal `f ∈ I` discrepancy and repaired modal variance decay**: explicit counterexample
   `f(t) = t / (1 + t)` (`exists_isIndexFunction_not_tendsto_modalSarVariance`) refuting literal
   variance decay under `f ∈ I`, and sharp `[0, t / 2] + [t / 2, t]` decay
   (`tendsto_modalSarVariance_atTop`) under `IsBoundedAuxFun f` and `Tendsto f atTop (nhds 0)`.

## Main declarations

* `Papers.arxiv_2201_09411.modalSarMean`, `Papers.arxiv_2201_09411.modalSarVariance`,
  `Papers.arxiv_2201_09411.modalSarL2`
* `Papers.arxiv_2201_09411.IsModalSarIntegralSolution`,
  `Papers.arxiv_2201_09411.isModalSarIntegralSolution_modalSarL2`,
  `Papers.arxiv_2201_09411.eq_modalSarL2_of_isModalSarIntegralSolution`
* `Papers.arxiv_2201_09411.hasLaw_modalSarL2`, `Papers.arxiv_2201_09411.integral_modalSarL2`,
  `Papers.arxiv_2201_09411.variance_modalSarL2`,
  `Papers.arxiv_2201_09411.tendsto_modalSarVariance_atTop`,
  `Papers.arxiv_2201_09411.tendsto_law_modalSarL2`
* `Papers.arxiv_2201_09411.exists_isIndexFunction_not_tendsto_modalSarVariance`
-/

public section

open Filter InnerProductSpace MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2201_09411

/-! ### 1. Modal SAR Mean, Variance, Solution, and Integral-SDE Uniqueness -/

section ModalSarDefinitions

/-- Deterministic mean trajectory of the `j`-th SAR Fourier mode:
`exp(-λ_j² t) * x_uj + ((1 - exp(-λ_j² t)) / λ_j) * y_vj`. -/
noncomputable def modalSarMean (lam_j x_uj y_vj t : ℝ) : ℝ :=
  Real.exp (-lam_j ^ 2 * t) * x_uj + ((1 - Real.exp (-lam_j ^ 2 * t)) / lam_j) * y_vj

theorem modalSarMean_def (lam_j x_uj y_vj t : ℝ) :
    modalSarMean lam_j x_uj y_vj t =
      Real.exp (-lam_j ^ 2 * t) * x_uj + ((1 - Real.exp (-lam_j ^ 2 * t)) / lam_j) * y_vj := by
  rfl

@[simp]
theorem modalSarMean_zero (lam_j x_uj y_vj : ℝ) : modalSarMean lam_j x_uj y_vj 0 = x_uj := by
  simp [modalSarMean_def]

theorem continuous_modalSarMean (lam_j x_uj y_vj : ℝ) :
    Continuous (modalSarMean lam_j x_uj y_vj) := by
  unfold modalSarMean
  fun_prop

theorem tendsto_modalSarMean_atTop {lam_j : ℝ} (hlam : lam_j ≠ 0) (x_uj y_vj : ℝ) :
    Tendsto (modalSarMean lam_j x_uj y_vj) atTop (𝓝 (y_vj / lam_j)) := by
  have hpow : 0 < lam_j ^ 2 := sq_pos_of_ne_zero hlam
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-lam_j ^ 2 * t)) atTop (𝓝 0) := by
    have hmul : Tendsto (fun t : ℝ ↦ (-lam_j ^ 2) * t) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hpow) tendsto_id
    exact Real.tendsto_exp_atBot.comp hmul
  have hlim : Tendsto (fun t : ℝ ↦ Real.exp (-lam_j ^ 2 * t) * x_uj +
      ((1 - Real.exp (-lam_j ^ 2 * t)) / lam_j) * y_vj) atTop
      (𝓝 (0 * x_uj + ((1 - 0) / lam_j) * y_vj)) :=
    (hexp.mul_const x_uj).add (((tendsto_const_nhds.sub hexp).div_const lam_j).mul_const y_vj)
  rw [zero_mul, zero_add, sub_zero, div_mul_eq_mul_div, one_mul] at hlim
  exact hlim

/-- Closed-form variance of the `j`-th SAR Fourier mode at horizon `T : ℝ≥0`:
`∫₀ᵀ q_j * exp(-2 λ_j² (T - s)) * (f s)^2 ds`. -/
noncomputable def modalSarVariance (lam_j q_j : ℝ) (f : ℝ → ℝ) (T : ℝ≥0) : ℝ :=
  ∫ s in (0 : ℝ)..(T : ℝ), q_j * Real.exp (-2 * lam_j ^ 2 * ((T : ℝ) - s)) * (f s) ^ 2

theorem modalSarVariance_def (lam_j q_j : ℝ) (f : ℝ → ℝ) (T : ℝ≥0) :
    modalSarVariance lam_j q_j f T =
      ∫ s in (0 : ℝ)..(T : ℝ), q_j * Real.exp (-2 * lam_j ^ 2 * ((T : ℝ) - s)) * (f s) ^ 2 := by
  rfl

@[simp]
theorem modalSarVariance_zero (lam_j q_j : ℝ) (f : ℝ → ℝ) :
    modalSarVariance lam_j q_j f 0 = 0 := by
  simp [modalSarVariance_def]

theorem modalSarVariance_nonneg {q_j : ℝ} (hq : 0 ≤ q_j) (lam_j : ℝ) (f : ℝ → ℝ) (T : ℝ≥0) :
    0 ≤ modalSarVariance lam_j q_j f T := by
  rw [modalSarVariance_def]
  exact intervalIntegral.integral_nonneg T.coe_nonneg fun s _ ↦
    mul_nonneg (mul_nonneg hq (Real.exp_pos _).le) (sq_nonneg _)

/-- Modal variance equals the squared `L²(timeMeasure T)` norm of `modalSarIntegrand`. -/
theorem norm_modalSarIntegrand_sq_eq_modalSarVariance (lam_j : ℝ) {q_j : ℝ} (hq : 0 ≤ q_j)
    {f : ℝ → ℝ} (hf : IsBoundedAuxFun f) (T : ℝ≥0) :
    ‖modalSarIntegrand lam_j q_j f T‖ ^ 2 = modalSarVariance lam_j q_j f T :=
  norm_modalSarIntegrand_sq lam_j hq hf T

/-- Sharp Ornstein–Uhlenbeck variance upper bound
`(q_j / (2 λ_j²)) * ‖f‖_{∞}² * (1 - e^{-2 λ_j² T})`. -/
theorem modalSarVariance_le {lam_j q_j : ℝ} (hlam : 0 < lam_j) (hq : 0 ≤ q_j)
    {f : ℝ → ℝ} (hf : IsBoundedAuxFun f) (T : ℝ≥0) :
    modalSarVariance lam_j q_j f T ≤
      (q_j / (2 * lam_j ^ 2)) * (auxSupNorm f) ^ 2 *
        (1 - Real.exp (-2 * lam_j ^ 2 * (T : ℝ))) := by
  rw [← norm_modalSarIntegrand_sq_eq_modalSarVariance lam_j hq hf T]
  exact norm_modalSarIntegrand_sq_le hlam hq hf T

/-- Uniform-in-`T` bound `modalSarVariance lam_j q_j f T ≤ (q_j / (2 λ_j²)) * ‖f‖_{∞}²`. -/
theorem modalSarVariance_le_div {lam_j q_j : ℝ} (hlam : 0 < lam_j) (hq : 0 ≤ q_j)
    {f : ℝ → ℝ} (hf : IsBoundedAuxFun f) (T : ℝ≥0) :
    modalSarVariance lam_j q_j f T ≤ (q_j / (2 * lam_j ^ 2)) * (auxSupNorm f) ^ 2 := by
  rw [← norm_modalSarIntegrand_sq_eq_modalSarVariance lam_j hq hf T]
  exact norm_modalSarIntegrand_sq_le_div hlam hq hf T

/-- Summability of `modalSarVariance` across modes when `SummableInvGramTrace lam q` and
`IsBoundedAuxFun f`. -/
theorem summable_modalSarVariance {lam q : ℕ → ℝ} (hlam : ∀ j, 0 < lam j)
    (hq : ∀ j, 0 ≤ q j) (htr : SummableInvGramTrace lam q) {f : ℝ → ℝ} (hf : IsBoundedAuxFun f)
    (T : ℝ≥0) :
    Summable fun j : ℕ ↦ modalSarVariance (lam j) (q j) f T := by
  rw [summableInvGramTrace_iff] at htr
  refine Summable.of_nonneg_of_le (fun j ↦ modalSarVariance_nonneg (hq j) (lam j) f T)
    (fun j ↦ modalSarVariance_le_div (hlam j) (hq j) hf T) ?_
  have hrew : (fun j : ℕ ↦ (q j / (2 * (lam j) ^ 2)) * (auxSupNorm f) ^ 2) =
      fun j : ℕ ↦ ((auxSupNorm f) ^ 2 / 2) * (q j / (lam j) ^ 2) := by
    ext j; ring
  rw [hrew]
  exact htr.mul_left ((auxSupNorm f) ^ 2 / 2)

/-- Closed-form modal SAR process `ξ_j(t)` in `Lp ℝ 2 P`. -/
noncomputable def modalSarL2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (lam_j q_j x_uj y_vj : ℝ) (f : ℝ → ℝ) (t : ℝ≥0) :
    Lp ℝ 2 P :=
  have := hB.isGaussianProcess.isProbabilityMeasure
  Lp.const 2 P (modalSarMean lam_j x_uj y_vj t) +
    hB.wienerIntegralL2 t (modalSarIntegrand lam_j q_j f t)

theorem modalSarL2_def {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (lam_j q_j x_uj y_vj : ℝ) (f : ℝ → ℝ) (t : ℝ≥0) :
    have := hB.isGaussianProcess.isProbabilityMeasure
    modalSarL2 hB lam_j q_j x_uj y_vj f t =
      Lp.const 2 P (modalSarMean lam_j x_uj y_vj t) +
        hB.wienerIntegralL2 t (modalSarIntegrand lam_j q_j f t) := by rfl

@[simp]
theorem modalSarL2_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (lam_j q_j x_uj y_vj : ℝ) (f : ℝ → ℝ) :
    have := hB.isGaussianProcess.isProbabilityMeasure
    modalSarL2 hB lam_j q_j x_uj y_vj f 0 = Lp.const 2 P x_uj := by
  simp [modalSarL2_def]

theorem coeFn_modalSarL2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (lam_j q_j x_uj y_vj : ℝ) (f : ℝ → ℝ) (t : ℝ≥0) :
    ⇑(modalSarL2 hB lam_j q_j x_uj y_vj f t) =ᵐ[P]
      fun ω ↦ modalSarMean lam_j x_uj y_vj t +
        hB.wienerIntegralL2 t (modalSarIntegrand lam_j q_j f t) ω := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  filter_upwards [Lp.coeFn_add (Lp.const 2 P (modalSarMean lam_j x_uj y_vj t))
      (hB.wienerIntegralL2 t (modalSarIntegrand lam_j q_j f t)),
    Lp.coeFn_const 2 P (modalSarMean lam_j x_uj y_vj t)] with ω hadd hconst
  rw [modalSarL2_def, hadd, Pi.add_apply, hconst]
  rfl

private lemma continuous_lpConst {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] : Continuous (fun c : ℝ ↦ Lp.const 2 P c) := by
  refine continuous_iff_continuousAt.mpr fun c₀ ↦ ?_
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have htend : Tendsto (fun c : ℝ ↦ ‖c - c₀‖) (𝓝 c₀) (𝓝 0) := by
    have h1 := ((continuous_id.sub (continuous_const (y := c₀))).norm).tendsto c₀
    simpa [sub_self, norm_zero] using h1
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun c ↦ ?_) htend
  have hsub : Lp.const 2 P c - Lp.const 2 P c₀ = Lp.const 2 P (c - c₀) := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (Lp.const 2 P c) (Lp.const 2 P c₀),
      Lp.coeFn_const 2 P c, Lp.coeFn_const 2 P c₀, Lp.coeFn_const 2 P (c - c₀)] with ω h1 h2 h3 h4
    rw [h1, Pi.sub_apply, h2, h3, h4]
    rfl
  rw [hsub]
  have hle : ‖Lp.const 2 P (c - c₀)‖ ≤
      ↑(measureUnivNNReal P) ^ ((2 : ℝ≥0∞).toReal)⁻¹ * ‖c - c₀‖ := by
    refine Lp.norm_le_of_ae_bound (norm_nonneg _) ?_
    filter_upwards [Lp.coeFn_const 2 P (c - c₀)] with ω hω
    rw [hω]
    exact le_rfl
  simpa [measureUnivNNReal] using hle

/-- Continuity in `t : ℝ≥0` of the modal SAR trajectory in `Lp ℝ 2 P`. -/
theorem continuous_modalSarL2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (lam_j q_j x_uj y_vj : ℝ) (f : ℝ → ℝ) :
    Continuous (modalSarL2 hB lam_j q_j x_uj y_vj f) := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  unfold modalSarL2
  have hmean : Continuous (fun t : ℝ≥0 ↦ Lp.const 2 P (modalSarMean lam_j x_uj y_vj t)) :=
    (continuous_lpConst P).comp
      ((continuous_modalSarMean lam_j x_uj y_vj).comp NNReal.continuous_coe)
  exact hmean.add (continuous_wienerIntegralL2_modalSarIntegrand hB lam_j q_j f)

/-- Mean-zero Gaussian distribution of the stochastic integral term in `modalSarL2`. -/
theorem hasLaw_modalSarStochIntegral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (lam_j : ℝ) {q_j : ℝ} (hq : 0 ≤ q_j)
    {f : ℝ → ℝ} (hf : IsBoundedAuxFun f) (t : ℝ≥0) :
    HasLaw (hB.wienerIntegralL2 t (modalSarIntegrand lam_j q_j f t))
      (gaussianReal 0 (modalSarVariance lam_j q_j f t).toNNReal) P := by
  have hlaw := hB.hasLaw_wienerIntegralL2 t (modalSarIntegrand lam_j q_j f t)
  have hvar : ‖modalSarIntegrand lam_j q_j f t‖₊ ^ 2 =
      (modalSarVariance lam_j q_j f t).toNNReal := by
    apply NNReal.coe_injective
    rw [NNReal.coe_pow, coe_nnNorm, norm_modalSarIntegrand_sq_eq_modalSarVariance lam_j hq hf t,
      Real.coe_toNNReal _ (modalSarVariance_nonneg hq lam_j f t)]
  rwa [← hvar]

/-- Exact Gaussian distribution of `modalSarL2`:
`ξ_j(t) ~ N(modalSarMean lam_j x_uj y_vj t, modalSarVariance lam_j q_j f t)`. -/
theorem hasLaw_modalSarL2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (lam_j : ℝ) {q_j : ℝ} (hq : 0 ≤ q_j) (x_uj y_vj : ℝ)
    {f : ℝ → ℝ} (hf : IsBoundedAuxFun f) (t : ℝ≥0) :
    HasLaw (modalSarL2 hB lam_j q_j x_uj y_vj f t)
      (gaussianReal (modalSarMean lam_j x_uj y_vj t)
        (modalSarVariance lam_j q_j f t).toNNReal) P := by
  have hlaw := hasLaw_const_add_wienerIntegralL2 hB (modalSarMean lam_j x_uj y_vj t) t
    (modalSarIntegrand lam_j q_j f t)
  have hvar : ‖modalSarIntegrand lam_j q_j f t‖₊ ^ 2 =
      (modalSarVariance lam_j q_j f t).toNNReal := by
    apply NNReal.coe_injective
    rw [NNReal.coe_pow, coe_nnNorm, norm_modalSarIntegrand_sq_eq_modalSarVariance lam_j hq hf t,
      Real.coe_toNNReal _ (modalSarVariance_nonneg hq lam_j f t)]
  rw [hvar] at hlaw
  exact hlaw.congr (coeFn_modalSarL2 hB lam_j q_j x_uj y_vj f t)

/-- Gaussian law property `HasGaussianLaw` for `modalSarL2`. -/
theorem hasGaussianLaw_modalSarL2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (lam_j : ℝ) {q_j : ℝ} (hq : 0 ≤ q_j)
    (x_uj y_vj : ℝ) {f : ℝ → ℝ} (hf : IsBoundedAuxFun f) (t : ℝ≥0) :
    HasGaussianLaw (modalSarL2 hB lam_j q_j x_uj y_vj f t) P :=
  (hasLaw_modalSarL2 hB lam_j hq x_uj y_vj hf t).hasGaussianLaw

/-- Expectation identity `𝔼[ξ_j(t)] = modalSarMean lam_j x_uj y_vj t`. -/
@[simp]
theorem integral_modalSarL2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (lam_j q_j x_uj y_vj : ℝ) (f : ℝ → ℝ) (t : ℝ≥0) :
    ∫ ω, (modalSarL2 hB lam_j q_j x_uj y_vj f t) ω ∂P = modalSarMean lam_j x_uj y_vj t := by
  rw [integral_congr_ae (coeFn_modalSarL2 hB lam_j q_j x_uj y_vj f t),
    integral_const_add_wienerIntegralL2]

/-- Variance identity `Var[ξ_j(t)] = modalSarVariance lam_j q_j f t`. -/
theorem variance_modalSarL2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (lam_j : ℝ) {q_j : ℝ} (hq : 0 ≤ q_j) (x_uj y_vj : ℝ)
    {f : ℝ → ℝ} (hf : IsBoundedAuxFun f) (t : ℝ≥0) :
    Var[modalSarL2 hB lam_j q_j x_uj y_vj f t; P] = modalSarVariance lam_j q_j f t := by
  rw [variance_congr (coeFn_modalSarL2 hB lam_j q_j x_uj y_vj f t),
    variance_const_add_wienerIntegralL2,
    norm_modalSarIntegrand_sq_eq_modalSarVariance lam_j hq hf t]

/-- Integral formulation of the modal SAR stochastic differential equation: `ξ : ℝ≥0 → Lp ℝ 2 P`
is continuous and satisfies for all `t : ℝ≥0`,
`ξ(t) = x_uj + ∫ s in 0..t, (λ_j y_vj - λ_j² ξ(s)) ds + ∫₀ᵗ √q_j f(s) dβ_j(s)`. -/
def IsModalSarIntegralSolution {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (lam_j q_j x_uj y_vj : ℝ) (f : ℝ → ℝ)
    (ξ : ℝ≥0 → Lp ℝ 2 P) : Prop :=
  have := hB.isGaussianProcess.isProbabilityMeasure
  Continuous ξ ∧ ∀ t : ℝ≥0,
    ξ t = Lp.const 2 P x_uj +
      (∫ s in (0 : ℝ)..(t : ℝ), (Lp.const 2 P (lam_j * y_vj) - lam_j ^ 2 • ξ s.toNNReal)) +
      hB.wienerIntegralL2 t (modalNoiseIntegrand q_j f t)

theorem isModalSarIntegralSolution_def {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (lam_j q_j x_uj y_vj : ℝ) (f : ℝ → ℝ)
    (ξ : ℝ≥0 → Lp ℝ 2 P) :
    have := hB.isGaussianProcess.isProbabilityMeasure
    IsModalSarIntegralSolution hB lam_j q_j x_uj y_vj f ξ ↔
      Continuous ξ ∧ ∀ t : ℝ≥0,
        ξ t = Lp.const 2 P x_uj +
          (∫ s in (0 : ℝ)..(t : ℝ), (Lp.const 2 P (lam_j * y_vj) - lam_j ^ 2 • ξ s.toNNReal)) +
          hB.wienerIntegralL2 t (modalNoiseIntegrand q_j f t) :=
  Iff.rfl

private lemma modalSarMean_integral_eq {lam_j : ℝ} (hlam : lam_j ≠ 0) (x_uj y_vj t : ℝ) :
    modalSarMean lam_j x_uj y_vj t =
      x_uj + ∫ s in (0 : ℝ)..t, (lam_j * y_vj - lam_j ^ 2 * modalSarMean lam_j x_uj y_vj s) := by
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (modalSarMean lam_j x_uj y_vj)
        (lam_j * y_vj - lam_j ^ 2 * modalSarMean lam_j x_uj y_vj s) s := fun s _ ↦ by
    have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-lam_j ^ 2 * u))
        (-lam_j ^ 2 * Real.exp (-lam_j ^ 2 * s)) s := by
      have hlin : HasDerivAt (fun u : ℝ ↦ -lam_j ^ 2 * u) (-lam_j ^ 2) s := by
        simpa using (hasDerivAt_id s).const_mul (-lam_j ^ 2)
      exact ((Real.hasDerivAt_exp _).comp s hlin).congr_deriv (by ring)
    have h1 := hexp.mul_const x_uj
    have h2 := ((hasDerivAt_const s (1 : ℝ)).sub hexp |>.div_const lam_j).mul_const y_vj
    refine (h1.add h2).congr_deriv ?_
    rw [modalSarMean_def]
    field_simp [hlam]
    ring
  have hint : IntervalIntegrable
      (fun s ↦ lam_j * y_vj - lam_j ^ 2 * modalSarMean lam_j x_uj y_vj s) volume 0 t :=
    ((continuous_const.sub (continuous_const.mul (continuous_modalSarMean lam_j x_uj y_vj)))
      |>.intervalIntegrable 0 t)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, modalSarMean_zero]
  ring

private lemma intervalIntegral_lpConst {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (g : ℝ → ℝ) {a b : ℝ}
    (hg : IntervalIntegrable g volume a b) :
    (∫ s in a..b, Lp.const 2 P (g s)) = Lp.const 2 P (∫ s in a..b, g s) := by
  let φ : ℝ →L[ℝ] Lp ℝ 2 P := (1 : ℝ →L[ℝ] ℝ).smulRight (Lp.const 2 P (1 : ℝ))
  have hpt : ∀ c : ℝ, φ c = Lp.const 2 P c := fun c ↦ by
    apply Lp.ext
    filter_upwards [Lp.coeFn_smul c (Lp.const 2 P (1 : ℝ)),
      Lp.coeFn_const 2 P (1 : ℝ), Lp.coeFn_const 2 P c] with ω h1 h2 h3
    change (c • Lp.const 2 P (1 : ℝ)) ω = (Lp.const 2 P c) ω
    rw [h1, Pi.smul_apply, smul_eq_mul, h2, h3]
    change c * 1 = c
    exact mul_one c
  calc (∫ s in a..b, Lp.const 2 P (g s))
      = ∫ s in a..b, φ (g s) := intervalIntegral.integral_congr fun s _ ↦ (hpt (g s)).symm
    _ = φ (∫ s in a..b, g s) := φ.intervalIntegral_comp_comm hg
    _ = Lp.const 2 P (∫ s in a..b, g s) := hpt _

/-- Existence part of Proposition 3: `modalSarL2` solves the modal
integral SDE `IsModalSarIntegralSolution` for any `lam_j ≠ 0`. -/
theorem isModalSarIntegralSolution_modalSarL2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) {lam_j : ℝ} (hlam : lam_j ≠ 0)
    (q_j x_uj y_vj : ℝ) (f : ℝ → ℝ) :
    IsModalSarIntegralSolution hB lam_j q_j x_uj y_vj f
      (modalSarL2 hB lam_j q_j x_uj y_vj f) := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  refine ⟨continuous_modalSarL2 hB lam_j q_j x_uj y_vj f, fun t ↦ ?_⟩
  let m : ℝ → ℝ := fun s ↦ modalSarMean lam_j x_uj y_vj s
  let Z : ℝ≥0 → Lp ℝ 2 P := fun s ↦ hB.wienerIntegralL2 s (modalSarIntegrand lam_j q_j f s)
  have hm_int : IntervalIntegrable (fun s ↦ lam_j * y_vj - lam_j ^ 2 * m s) volume 0 (t : ℝ) :=
    (continuous_const.sub (continuous_const.mul (continuous_modalSarMean lam_j x_uj y_vj)))
      |>.intervalIntegrable 0 (t : ℝ)
  have hZ_cont : Continuous (fun s : ℝ ↦ Z s.toNNReal) :=
    (continuous_wienerIntegralL2_modalSarIntegrand hB lam_j q_j f).comp continuous_real_toNNReal
  have hZ_int : IntervalIntegrable (fun s ↦ lam_j ^ 2 • Z s.toNNReal) volume 0 (t : ℝ) :=
    (hZ_cont.const_smul (lam_j ^ 2)).intervalIntegrable 0 (t : ℝ)
  have hm_lp : IntervalIntegrable (fun s ↦ Lp.const 2 P (lam_j * y_vj - lam_j ^ 2 * m s))
      volume 0 (t : ℝ) :=
    ((continuous_lpConst P).comp (continuous_const.sub (continuous_const.mul
      (continuous_modalSarMean lam_j x_uj y_vj)))).intervalIntegrable 0 (t : ℝ)
  have hcongr_rhs : (∫ s in (0 : ℝ)..(t : ℝ),
      (Lp.const 2 P (lam_j * y_vj) -
        lam_j ^ 2 • modalSarL2 hB lam_j q_j x_uj y_vj f s.toNNReal)) =
      ∫ s in (0 : ℝ)..(t : ℝ),
        (Lp.const 2 P (lam_j * y_vj - lam_j ^ 2 * m s) - lam_j ^ 2 • Z s.toNNReal) := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le t.coe_nonneg] at hs
    have hs_coe : (s.toNNReal : ℝ) = s := Real.coe_toNNReal s hs.1
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (Lp.const 2 P (lam_j * y_vj))
        (lam_j ^ 2 • modalSarL2 hB lam_j q_j x_uj y_vj f s.toNNReal),
      Lp.coeFn_sub (Lp.const 2 P (lam_j * y_vj - lam_j ^ 2 * m s)) (lam_j ^ 2 • Z s.toNNReal),
      Lp.coeFn_const 2 P (lam_j * y_vj), Lp.coeFn_const 2 P (lam_j * y_vj - lam_j ^ 2 * m s),
      Lp.coeFn_smul (lam_j ^ 2) (modalSarL2 hB lam_j q_j x_uj y_vj f s.toNNReal),
      Lp.coeFn_smul (lam_j ^ 2) (Z s.toNNReal),
      coeFn_modalSarL2 hB lam_j q_j x_uj y_vj f s.toNNReal] with ω h1 h2 h3 h4 h5 h6 h7
    rw [h1, h2, Pi.sub_apply, Pi.sub_apply, h3, h4, h5, h6, Pi.smul_apply, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul, h7]
    dsimp only [m, Z]
    rw [hs_coe]
    change lam_j * y_vj - lam_j ^ 2 * (modalSarMean lam_j x_uj y_vj s + _) =
      (lam_j * y_vj - lam_j ^ 2 * modalSarMean lam_j x_uj y_vj s) - lam_j ^ 2 * _
    ring
  rw [hcongr_rhs, intervalIntegral.integral_sub hm_lp hZ_int, intervalIntegral_lpConst _ hm_int]
  have hm_eq : Lp.const 2 P x_uj + Lp.const 2 P (∫ s in (0 : ℝ)..(t : ℝ),
      (lam_j * y_vj - lam_j ^ 2 * m s)) = Lp.const 2 P (m (t : ℝ)) := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_add (Lp.const 2 P x_uj)
        (Lp.const 2 P (∫ s in (0 : ℝ)..(t : ℝ), (lam_j * y_vj - lam_j ^ 2 * m s))),
      Lp.coeFn_const 2 P x_uj,
      Lp.coeFn_const 2 P (∫ s in (0 : ℝ)..(t : ℝ), (lam_j * y_vj - lam_j ^ 2 * m s)),
      Lp.coeFn_const 2 P (m (t : ℝ))] with ω h1 h2 h3 h4
    rw [h1, Pi.add_apply, h2, h3, h4]
    exact (modalSarMean_integral_eq hlam x_uj y_vj (t : ℝ)).symm
  rw [modalSarL2_def, modalSarIntegrand_stochastic_fubini hB lam_j q_j f t]
  have h1 : Lp.const 2 P x_uj +
      (Lp.const 2 P (∫ s in (0 : ℝ)..(t : ℝ), (lam_j * y_vj - lam_j ^ 2 * m s)) -
        ∫ s in (0 : ℝ)..(t : ℝ), lam_j ^ 2 • Z s.toNNReal) +
      hB.wienerIntegralL2 t (modalNoiseIntegrand q_j f t) =
      Lp.const 2 P (m (t : ℝ)) +
        (-(lam_j ^ 2 • ∫ s in (0 : ℝ)..(t : ℝ), Z s.toNNReal) +
          hB.wienerIntegralL2 t (modalNoiseIntegrand q_j f t)) := by
    rw [← hm_eq, intervalIntegral.integral_smul]
    abel
  exact h1.symm

/-- Uniqueness part of Proposition 3: any `IsModalSarIntegralSolution`
for `lam_j ≠ 0` coincides with `modalSarL2` at all `t : ℝ≥0`. -/
theorem eq_modalSarL2_of_isModalSarIntegralSolution {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) {lam_j : ℝ} (hlam : lam_j ≠ 0)
    (q_j x_uj y_vj : ℝ) (f : ℝ → ℝ) {ξ : ℝ≥0 → Lp ℝ 2 P}
    (hξ : IsModalSarIntegralSolution hB lam_j q_j x_uj y_vj f ξ) (t : ℝ≥0) :
    ξ t = modalSarL2 hB lam_j q_j x_uj y_vj f t := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  have hsol := isModalSarIntegralSolution_modalSarL2 hB hlam q_j x_uj y_vj f
  let φ : ℝ → ℝ := fun s ↦ ‖ξ s.toNNReal - modalSarL2 hB lam_j q_j x_uj y_vj f s.toNNReal‖
  have hφ_cont : Continuous φ :=
    ((hξ.1.sub hsol.1).comp continuous_real_toNNReal).norm
  have hgron : ∀ s ∈ Set.Icc (0 : ℝ) (t : ℝ), φ s ≤ 0 + lam_j ^ 2 * ∫ u in (0 : ℝ)..s, φ u := by
    intro s hs
    have hs_coe : (s.toNNReal : ℝ) = s := Real.coe_toNNReal s hs.1
    have hdiff : ξ s.toNNReal - modalSarL2 hB lam_j q_j x_uj y_vj f s.toNNReal =
        ∫ u in (0 : ℝ)..s,
          -(lam_j ^ 2 • (ξ u.toNNReal - modalSarL2 hB lam_j q_j x_uj y_vj f u.toNNReal)) := by
      have hi₁ : IntervalIntegrable
          (fun u : ℝ ↦ Lp.const 2 P (lam_j * y_vj) - lam_j ^ 2 • ξ u.toNNReal) volume 0 s :=
        ((continuous_const.sub ((hξ.1.comp continuous_real_toNNReal).const_smul (lam_j ^ 2)))
          |>.intervalIntegrable 0 s)
      have hi₂ : IntervalIntegrable
          (fun u : ℝ ↦ Lp.const 2 P (lam_j * y_vj) -
            lam_j ^ 2 • modalSarL2 hB lam_j q_j x_uj y_vj f u.toNNReal) volume 0 s :=
        ((continuous_const.sub ((hsol.1.comp continuous_real_toNNReal).const_smul (lam_j ^ 2)))
          |>.intervalIntegrable 0 s)
      rw [hξ.2 s.toNNReal, hsol.2 s.toNNReal, hs_coe]
      have hcancel :
          (Lp.const 2 P x_uj +
            (∫ u in (0 : ℝ)..s, (Lp.const 2 P (lam_j * y_vj) - lam_j ^ 2 • ξ u.toNNReal)) +
            hB.wienerIntegralL2 s.toNNReal (modalNoiseIntegrand q_j f s.toNNReal)) -
          (Lp.const 2 P x_uj +
            (∫ u in (0 : ℝ)..s, (Lp.const 2 P (lam_j * y_vj) -
              lam_j ^ 2 • modalSarL2 hB lam_j q_j x_uj y_vj f u.toNNReal)) +
            hB.wienerIntegralL2 s.toNNReal (modalNoiseIntegrand q_j f s.toNNReal)) =
          (∫ u in (0 : ℝ)..s, (Lp.const 2 P (lam_j * y_vj) - lam_j ^ 2 • ξ u.toNNReal)) -
            ∫ u in (0 : ℝ)..s, (Lp.const 2 P (lam_j * y_vj) -
              lam_j ^ 2 • modalSarL2 hB lam_j q_j x_uj y_vj f u.toNNReal) := by
        abel
      rw [hcancel, ← intervalIntegral.integral_sub hi₁ hi₂]
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      rw [smul_sub]
      abel
    have hnorm : φ s ≤ ∫ u in (0 : ℝ)..s,
        ‖-(lam_j ^ 2 • (ξ u.toNNReal - modalSarL2 hB lam_j q_j x_uj y_vj f u.toNNReal))‖ := by
      dsimp only [φ]
      rw [hdiff]
      exact intervalIntegral.norm_integral_le_integral_norm hs.1
    refine hnorm.trans_eq ?_
    rw [zero_add, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    rw [norm_neg, norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
  have hle0 := TauCeti.le_mul_exp_of_le_add_mul_integral hφ_cont.continuousOn (sq_nonneg lam_j)
    hgron (t : ℝ) ⟨t.coe_nonneg, le_rfl⟩
  rw [zero_mul] at hle0
  have h0 : φ (t : ℝ) = 0 := le_antisymm hle0 (norm_nonneg _)
  dsimp only [φ] at h0
  rw [Real.toNNReal_coe, norm_eq_zero, sub_eq_zero] at h0
  exact h0

end ModalSarDefinitions

/-! ### 2. Literal `f ∈ I` Variance Counterexample and Repaired Variance Decay -/

section VarianceDecayAndDisproof

private lemma isBoundedAuxFun_id_div_one_add :
    IsBoundedAuxFun (fun s : ℝ ↦ s / (1 + s)) := by
  refine IsBoundedAuxFun.of_bound ?_ (M := 1) fun s hs ↦ ?_
  · refine aestronglyMeasurable_Ici_of_continuousOn_Ioi ?_
    exact continuousOn_id.div (continuousOn_const.add continuousOn_id) fun x hx ↦
      by linarith [hx.out]
  · rw [abs_of_nonneg (div_nonneg hs (by linarith))]
    exact (div_le_one (by linarith)).mpr (by linarith)

/-- **Literal `f ∈ I` disproof for Proposition 3 & Theorem 1**: `f(t) = t / (1 + t)` is an index
function (`IsIndexFunction f`) and
bounded (`IsBoundedAuxFun f`), yet for `lam_j > 0` and `q_j > 0`, `modalSarVariance lam_j q_j f t`
does NOT tend to `0` as `t → ∞` (in fact it stays bounded below by `q_j / (16 * lam_j ^ 2) > 0` for
large `t`). -/
theorem exists_isIndexFunction_not_tendsto_modalSarVariance {lam_j q_j : ℝ} (hlam : 0 < lam_j)
    (hq : 0 < q_j) :
    ∃ f : ℝ → ℝ, IsIndexFunction f ∧ IsBoundedAuxFun f ∧
      ¬ Tendsto (modalSarVariance lam_j q_j f) atTop (𝓝 0) := by
  let f : ℝ → ℝ := fun s ↦ s / (1 + s)
  have hf_idx : IsIndexFunction f := by
    rw [isIndexFunction_iff]
    refine ⟨fun x hx ↦ div_pos hx (by linarith), ?_, ?_, ?_⟩
    · exact continuousOn_id.div (continuousOn_const.add continuousOn_id) fun x hx ↦
        by linarith [hx.out]
    · intro x hx y hy hxy
      rw [div_lt_div_iff₀ (by linarith [hx.out]) (by linarith [hy.out])]
      nlinarith
    · have hc : ContinuousAt f 0 :=
        continuousAt_id.div (continuousAt_const.add continuousAt_id) (by norm_num)
      simpa [f] using hc.tendsto.mono_left nhdsWithin_le_nhds
  refine ⟨f, hf_idx, isBoundedAuxFun_id_div_one_add, fun htend ↦ ?_⟩
  let c : ℝ := 2 * lam_j ^ 2
  have hc_pos : 0 < c := by positivity
  let eps : ℝ := q_j / (8 * c)
  have heps_pos : 0 < eps := by positivity
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (htend (Metric.ball_mem_nhds 0 heps_pos))
  let T₁ : ℝ := max 2 (2 * Real.log 2 / c)
  set T : ℝ≥0 := ⟨max (T₀ : ℝ) T₁,
    le_trans (by norm_num) (le_trans (le_max_left 2 _) (le_max_right (T₀ : ℝ) T₁))⟩
  have hT_ge₀ : (T₀ : ℝ) ≤ (T : ℝ) := le_max_left _ _
  have hT_ge₂ : (2 : ℝ) ≤ (T : ℝ) := (le_max_left 2 _).trans (le_max_right (T₀ : ℝ) T₁)
  have hT_log : 2 * Real.log 2 / c ≤ (T : ℝ) := (le_max_right 2 _).trans (le_max_right (T₀ : ℝ) T₁)
  have hhalf_ge1 : (1 : ℝ) ≤ (T : ℝ) / 2 := by linarith
  have hhalf_le : (T : ℝ) / 2 ≤ (T : ℝ) := by linarith
  have hint_all : IntervalIntegrable
      (fun s ↦ q_j * Real.exp (-c * ((T : ℝ) - s)) * (f s) ^ 2) volume 0 (T : ℝ) := by
    have hcont : ContinuousOn (fun s ↦ q_j * Real.exp (-c * ((T : ℝ) - s)) * (f s) ^ 2)
        (Set.Icc 0 (T : ℝ)) := by
      refine (continuousOn_const.mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn).mul ?_
      exact (continuousOn_id.div (continuousOn_const.add continuousOn_id)
        fun x hx ↦ by have := hx.1; simp only [Pi.add_apply, id_eq]; linarith).pow 2
    exact hcont.intervalIntegrable_of_Icc T.coe_nonneg
  have hmono_int : (∫ s in ((T : ℝ) / 2)..(T : ℝ),
      q_j * Real.exp (-c * ((T : ℝ) - s)) * (f s) ^ 2) ≤ modalSarVariance lam_j q_j f T := by
    rw [modalSarVariance_def]
    have hc_eq : -2 * lam_j ^ 2 = -c := by dsimp [c]; ring
    simp_rw [hc_eq]
    refine intervalIntegral.integral_mono_interval (a := (T : ℝ) / 2) (b := (T : ℝ))
      (c := 0) (d := (T : ℝ)) (by linarith [T.coe_nonneg]) hhalf_le le_rfl ?_ hint_all
    filter_upwards with s
    exact mul_nonneg (mul_nonneg hq.le (Real.exp_pos _).le) (sq_nonneg _)
  have hlow_on : (∫ s in ((T : ℝ) / 2)..(T : ℝ), (q_j / 4) * Real.exp (-c * ((T : ℝ) - s))) ≤
      ∫ s in ((T : ℝ) / 2)..(T : ℝ), q_j * Real.exp (-c * ((T : ℝ) - s)) * (f s) ^ 2 := by
    refine intervalIntegral.integral_mono_on hhalf_le
      ((by fun_prop : Continuous fun s ↦ (q_j / 4) * Real.exp (-c * ((T : ℝ) - s)))
        |>.intervalIntegrable _ _)
      (hint_all.mono_set (Set.uIcc_subset_uIcc_right
        (by rw [Set.uIcc_of_le T.coe_nonneg]; exact ⟨by linarith, hhalf_le⟩)))
      fun s hs ↦ ?_
    have hs1 : 1 ≤ s := hhalf_ge1.trans hs.1
    have hfs : (1 / 2 : ℝ) ≤ f s := by
      dsimp only [f]
      rw [le_div_iff₀ (by linarith)]
      linarith
    have hfs_sq : (1 / 4 : ℝ) ≤ (f s) ^ 2 := by nlinarith
    calc (q_j / 4) * Real.exp (-c * ((T : ℝ) - s))
        = q_j * Real.exp (-c * ((T : ℝ) - s)) * (1 / 4) := by ring
      _ ≤ q_j * Real.exp (-c * ((T : ℝ) - s)) * (f s) ^ 2 :=
          mul_le_mul_of_nonneg_left hfs_sq (mul_nonneg hq.le (Real.exp_pos _).le)
  have heval : (∫ s in ((T : ℝ) / 2)..(T : ℝ), (q_j / 4) * Real.exp (-c * ((T : ℝ) - s))) =
      (q_j / (4 * c)) * (1 - Real.exp (-c * ((T : ℝ) / 2))) := by
    rw [intervalIntegral.integral_const_mul]
    let G : ℝ → ℝ := fun s ↦ Real.exp (-c * ((T : ℝ) - s)) / c
    have hd : ∀ s ∈ Set.uIcc ((T : ℝ) / 2) (T : ℝ),
        HasDerivAt G (Real.exp (-c * ((T : ℝ) - s))) s := fun s _ ↦ by
      have hlin : HasDerivAt (fun u : ℝ ↦ -c * ((T : ℝ) - u)) c s := by
        simpa using ((hasDerivAt_const s (T : ℝ)).sub (hasDerivAt_id s)).const_mul (-c)
      refine ((Real.hasDerivAt_exp _).comp s hlin |>.div_const c).congr_deriv ?_
      field_simp [hc_pos.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun s ↦ Real.exp (-c * ((T : ℝ) - s))).intervalIntegrable _ _)]
    simp only [G, sub_self, mul_zero, Real.exp_zero]
    rw [show (T : ℝ) - (T : ℝ) / 2 = (T : ℝ) / 2 by ring]
    ring
  have hexp_le_half : Real.exp (-c * ((T : ℝ) / 2)) ≤ 1 / 2 := by
    have hle : Real.log 2 ≤ c * ((T : ℝ) / 2) := by
      set x : ℝ := c * ((T : ℝ) / 2)
      have h1 : 2 * Real.log 2 ≤ 2 * x := by
        have h2 : 2 * Real.log 2 ≤ (T : ℝ) * c := (div_le_iff₀ hc_pos).mp hT_log
        linarith [show (T : ℝ) * c = 2 * x by dsimp only [x]; ring]
      linarith
    calc Real.exp (-c * ((T : ℝ) / 2))
        ≤ Real.exp (-Real.log 2) := Real.exp_le_exp.mpr (by linarith)
      _ = 1 / 2 := by rw [Real.exp_neg, Real.exp_log two_pos, one_div]
  have hvar_ge : q_j / (8 * c) ≤ modalSarVariance lam_j q_j f T := by
    have h1 : q_j / (8 * c) ≤ (q_j / (4 * c)) * (1 - Real.exp (-c * ((T : ℝ) / 2))) := by
      have h2 : (1 / 2 : ℝ) ≤ 1 - Real.exp (-c * ((T : ℝ) / 2)) := by linarith
      calc q_j / (8 * c) = (q_j / (4 * c)) * (1 / 2) := by ring
        _ ≤ (q_j / (4 * c)) * (1 - Real.exp (-c * ((T : ℝ) / 2))) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
    linarith [heval ▸ hlow_on, hmono_int]
  have hball := hT₀ T (NNReal.coe_le_coe.mp hT_ge₀)
  rw [Metric.mem_ball, Real.dist_eq, sub_zero,
    abs_of_nonneg (modalSarVariance_nonneg hq.le lam_j f T)] at hball
  dsimp only [eps] at hball
  linarith

/-- **Repaired modal variance decay**: if `lam_j > 0`, `q_j ≥ 0`,
`IsBoundedAuxFun f`, and `Tendsto f atTop (𝓝 0)`, then `modalSarVariance lam_j q_j f t → 0`
as `t → ∞` (proved without differentiability of `f` by splitting `[0, t]` at `t / 2`). -/
theorem tendsto_modalSarVariance_atTop {lam_j q_j : ℝ} (hlam : 0 < lam_j) (hq : 0 ≤ q_j)
    {f : ℝ → ℝ} (hf : IsBoundedAuxFun f) (hf0 : Tendsto f atTop (𝓝 0)) :
    Tendsto (modalSarVariance lam_j q_j f) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let c : ℝ := 2 * lam_j ^ 2
  have hc_pos : 0 < c := by positivity
  by_cases hq0 : q_j = 0
  · refine ⟨0, fun t _ ↦ ?_⟩
    simp [hq0, modalSarVariance_def, hε]
  · have hq_pos : 0 < q_j := lt_of_le_of_ne hq (Ne.symm hq0)
    let M : ℝ := auxSupNorm f
    let δ : ℝ := Real.sqrt (ε * c / (2 * q_j))
    have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (by positivity)
    obtain ⟨S₀, hS₀⟩ := eventually_atTop.mp (hf0 (Metric.ball_mem_nhds 0 hδ_pos))
    have hexp_tend : Tendsto (fun t : ℝ ↦ (q_j * M ^ 2 / c) * Real.exp (-c * (t / 2)))
        atTop (𝓝 0) := by
      have harg : Tendsto (fun t : ℝ ↦ -c * (t / 2)) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hc_pos)
          (tendsto_id.atTop_div_const two_pos)
      simpa only [Function.comp_apply, mul_zero] using
        (Real.tendsto_exp_atBot.comp harg).const_mul (q_j * M ^ 2 / c)
    obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (hexp_tend (gt_mem_nhds (half_pos hε)))
    let T_req : ℝ := max (max 0 (2 * S₀)) T₀
    refine ⟨⟨T_req, le_trans (le_max_left _ _) (le_max_left _ _)⟩, fun t ht ↦ ?_⟩
    have ht_real : T_req ≤ (t : ℝ) := NNReal.coe_le_coe.mp ht
    have hhalf_ge : S₀ ≤ (t : ℝ) / 2 := by
      have := (le_max_right (0 : ℝ) (2 * S₀)).trans (le_max_left _ _) |>.trans ht_real
      linarith
    have ht_T₀ : T₀ ≤ (t : ℝ) := (le_max_right _ _).trans ht_real
    have hhalf_nn : 0 ≤ (t : ℝ) / 2 := by linarith [t.coe_nonneg]
    have hhalf_le : (t : ℝ) / 2 ≤ (t : ℝ) := by linarith [t.coe_nonneg]
    have hint_all : IntervalIntegrable
        (fun s ↦ q_j * Real.exp (-c * ((t : ℝ) - s)) * (f s) ^ 2) volume 0 (t : ℝ) := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le t.coe_nonneg]
      have hdom : IntegrableOn (fun s ↦ q_j * Real.exp (-c * ((t : ℝ) - s)) * M ^ 2)
          (Set.Ioc 0 (t : ℝ)) volume :=
        ((by fun_prop : Continuous fun s ↦ q_j * Real.exp (-c * ((t : ℝ) - s)) * M ^ 2)
          |>.continuousOn).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
      have hmeas_f : AEStronglyMeasurable f (volume.restrict (Set.Ioc 0 (t : ℝ))) := by
        have hmem := (isBoundedAuxFun_iff f).mp hf
        exact hmem.aestronglyMeasurable.mono_measure
          (Measure.restrict_mono (fun _ (hx : _ ∈ Set.Ioc 0 (t : ℝ)) ↦ hx.1.le) le_rfl)
      have hmeas : AEStronglyMeasurable
          (fun s ↦ q_j * Real.exp (-c * ((t : ℝ) - s)) * (f s) ^ 2)
          (volume.restrict (Set.Ioc 0 (t : ℝ))) :=
        ((by fun_prop : Continuous fun s ↦ q_j * Real.exp (-c * ((t : ℝ) - s)))
          |>.aestronglyMeasurable).mul (hmeas_f.pow 2)
      refine hdom.mono' hmeas ?_
      have hae : ∀ᵐ s ∂volume.restrict (Set.Ioc 0 (t : ℝ)), |f s| ≤ M :=
        ae_restrict_of_ae_restrict_of_subset
          (fun _ (hx : _ ∈ Set.Ioc 0 (t : ℝ)) ↦ hx.1.le)
          (ae_abs_le_auxSupNorm_Ici hf)
      filter_upwards [hae] with s hs_bound
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hq (Real.exp_pos _).le) (sq_nonneg _))]
      have hsq : (f s) ^ 2 ≤ M ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hs_bound 2
      exact mul_le_mul_of_nonneg_left hsq (mul_nonneg hq (Real.exp_pos _).le)
    have hsplit1 : IntervalIntegrable
        (fun s ↦ q_j * Real.exp (-c * ((t : ℝ) - s)) * (f s) ^ 2) volume 0 ((t : ℝ) / 2) :=
      hint_all.mono_set (Set.uIcc_subset_uIcc_left
        (by rw [Set.uIcc_of_le t.coe_nonneg]; exact ⟨hhalf_nn, hhalf_le⟩))
    have hsplit2 : IntervalIntegrable
        (fun s ↦ q_j * Real.exp (-c * ((t : ℝ) - s)) * (f s) ^ 2) volume ((t : ℝ) / 2) (t : ℝ) :=
      hint_all.mono_set (Set.uIcc_subset_uIcc_right
        (by rw [Set.uIcc_of_le t.coe_nonneg]; exact ⟨hhalf_nn, hhalf_le⟩))
    have hvar_split : modalSarVariance lam_j q_j f t =
        (∫ s in (0 : ℝ)..((t : ℝ) / 2), q_j * Real.exp (-c * ((t : ℝ) - s)) * (f s) ^ 2) +
        (∫ s in ((t : ℝ) / 2)..(t : ℝ), q_j * Real.exp (-c * ((t : ℝ) - s)) * (f s) ^ 2) := by
      rw [modalSarVariance_def, show -2 * lam_j ^ 2 = -c by dsimp only [c]; ring]
      exact (intervalIntegral.integral_add_adjacent_intervals hsplit1 hsplit2).symm
    have hpart1 : (∫ s in (0 : ℝ)..((t : ℝ) / 2),
        q_j * Real.exp (-c * ((t : ℝ) - s)) * (f s) ^ 2) < ε / 2 := by
      have hm1 : (∫ s in (0 : ℝ)..((t : ℝ) / 2),
          q_j * Real.exp (-c * ((t : ℝ) - s)) * (f s) ^ 2) ≤
          ∫ s in (0 : ℝ)..((t : ℝ) / 2), q_j * Real.exp (-c * ((t : ℝ) - s)) * M ^ 2 := by
        rw [intervalIntegral.integral_of_le hhalf_nn, intervalIntegral.integral_of_le hhalf_nn]
        refine setIntegral_mono_ae_restrict ?_ ?_ ?_
        · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hhalf_nn).mp hsplit1
        · exact ((by fun_prop : Continuous fun s ↦ q_j * Real.exp (-c * ((t : ℝ) - s)) * M ^ 2)
            |>.continuousOn).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
        · have hae : ∀ᵐ s ∂volume.restrict (Set.Ioc 0 ((t : ℝ) / 2)), |f s| ≤ M :=
            ae_restrict_of_ae_restrict_of_subset
              (fun _ (hx : _ ∈ Set.Ioc 0 ((t : ℝ) / 2)) ↦ hx.1.le)
              (ae_abs_le_auxSupNorm_Ici hf)
          filter_upwards [hae] with s hs_bound
          have hsq : (f s) ^ 2 ≤ M ^ 2 := by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) hs_bound 2
          exact mul_le_mul_of_nonneg_left hsq (mul_nonneg hq (Real.exp_pos _).le)
      have heval1 : (∫ s in (0 : ℝ)..((t : ℝ) / 2), q_j * Real.exp (-c * ((t : ℝ) - s)) * M ^ 2) ≤
          (q_j * M ^ 2 / c) * Real.exp (-c * ((t : ℝ) / 2)) := by
        have hpull : (∫ s in (0 : ℝ)..((t : ℝ) / 2),
            q_j * Real.exp (-c * ((t : ℝ) - s)) * M ^ 2) =
            (q_j * M ^ 2) * ∫ s in (0 : ℝ)..((t : ℝ) / 2), Real.exp (-c * ((t : ℝ) - s)) := by
          rw [← intervalIntegral.integral_const_mul]
          exact intervalIntegral.integral_congr fun s _ ↦ by ring
        rw [hpull]
        let G : ℝ → ℝ := fun s ↦ Real.exp (-c * ((t : ℝ) - s)) / c
        have hd : ∀ s ∈ Set.uIcc (0 : ℝ) ((t : ℝ) / 2),
            HasDerivAt G (Real.exp (-c * ((t : ℝ) - s))) s := fun s _ ↦ by
          have hlin : HasDerivAt (fun u : ℝ ↦ -c * ((t : ℝ) - u)) c s := by
            simpa using ((hasDerivAt_const s (t : ℝ)).sub (hasDerivAt_id s)).const_mul (-c)
          refine ((Real.hasDerivAt_exp _).comp s hlin |>.div_const c).congr_deriv ?_
          field_simp [hc_pos.ne']
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          ((by fun_prop : Continuous fun s ↦ Real.exp (-c * ((t : ℝ) - s))).intervalIntegrable _ _)]
        simp only [G, sub_zero, show (t : ℝ) - (t : ℝ) / 2 = (t : ℝ) / 2 by ring]
        have hdrop : Real.exp (-c * ((t : ℝ) / 2)) / c - Real.exp (-c * (t : ℝ)) / c ≤
            Real.exp (-c * ((t : ℝ) / 2)) / c :=
          sub_le_self _ (div_nonneg (Real.exp_pos _).le hc_pos.le)
        calc (q_j * M ^ 2) * (Real.exp (-c * ((t : ℝ) / 2)) / c - Real.exp (-c * (t : ℝ)) / c)
            ≤ (q_j * M ^ 2) * (Real.exp (-c * ((t : ℝ) / 2)) / c) :=
              mul_le_mul_of_nonneg_left hdrop (by positivity)
          _ = (q_j * M ^ 2 / c) * Real.exp (-c * ((t : ℝ) / 2)) := by ring
      exact (hm1.trans heval1).trans_lt (hT₀ (t : ℝ) ht_T₀)
    have hpart2 : (∫ s in ((t : ℝ) / 2)..(t : ℝ),
        q_j * Real.exp (-c * ((t : ℝ) - s)) * (f s) ^ 2) < ε / 2 := by
      have hm2 : (∫ s in ((t : ℝ) / 2)..(t : ℝ),
          q_j * Real.exp (-c * ((t : ℝ) - s)) * (f s) ^ 2) ≤
          ∫ s in ((t : ℝ) / 2)..(t : ℝ), q_j * Real.exp (-c * ((t : ℝ) - s)) * δ ^ 2 := by
        refine intervalIntegral.integral_mono_on hhalf_le hsplit2
          ((by fun_prop : Continuous fun s ↦ q_j * Real.exp (-c * ((t : ℝ) - s)) * δ ^ 2)
            |>.intervalIntegrable _ _)
          fun s hs ↦ ?_
        have hball := hS₀ s (hhalf_ge.trans hs.1)
        rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hball
        have hsq : (f s) ^ 2 ≤ δ ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) hball.le 2
        exact mul_le_mul_of_nonneg_left hsq (mul_nonneg hq (Real.exp_pos _).le)
      have heval2 : (∫ s in ((t : ℝ) / 2)..(t : ℝ), q_j * Real.exp (-c * ((t : ℝ) - s)) * δ ^ 2) =
          (q_j * δ ^ 2 / c) * (1 - Real.exp (-c * ((t : ℝ) / 2))) := by
        have hpull : (∫ s in ((t : ℝ) / 2)..(t : ℝ),
            q_j * Real.exp (-c * ((t : ℝ) - s)) * δ ^ 2) =
            (q_j * δ ^ 2) * ∫ s in ((t : ℝ) / 2)..(t : ℝ), Real.exp (-c * ((t : ℝ) - s)) := by
          rw [← intervalIntegral.integral_const_mul]
          exact intervalIntegral.integral_congr fun s _ ↦ by ring
        rw [hpull]
        let G : ℝ → ℝ := fun s ↦ Real.exp (-c * ((t : ℝ) - s)) / c
        have hd : ∀ s ∈ Set.uIcc ((t : ℝ) / 2) (t : ℝ),
            HasDerivAt G (Real.exp (-c * ((t : ℝ) - s))) s := fun s _ ↦ by
          have hlin : HasDerivAt (fun u : ℝ ↦ -c * ((t : ℝ) - u)) c s := by
            simpa using ((hasDerivAt_const s (t : ℝ)).sub (hasDerivAt_id s)).const_mul (-c)
          refine ((Real.hasDerivAt_exp _).comp s hlin |>.div_const c).congr_deriv ?_
          field_simp [hc_pos.ne']
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          ((by fun_prop : Continuous fun s ↦ Real.exp (-c * ((t : ℝ) - s))).intervalIntegrable _ _)]
        simp only [G, sub_self, mul_zero, Real.exp_zero,
          show (t : ℝ) - (t : ℝ) / 2 = (t : ℝ) / 2 by ring]
        ring
      have hbd2 : (q_j * δ ^ 2 / c) * (1 - Real.exp (-c * ((t : ℝ) / 2))) < ε / 2 := by
        have hδ_sq : δ ^ 2 = ε * c / (2 * q_j) := Real.sq_sqrt (by positivity)
        have hcoeff : q_j * δ ^ 2 / c = ε / 2 := by
          rw [hδ_sq]
          field_simp [hq_pos.ne', hc_pos.ne']
        rw [hcoeff]
        have hexp_pos : 0 < Real.exp (-c * ((t : ℝ) / 2)) := Real.exp_pos _
        nlinarith
      linarith
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (modalSarVariance_nonneg hq lam_j f t), hvar_split]
    linarith

/-- **Weak degenerate Gaussian limit of `modalSarL2`**: if `lam_j ≠ 0`,
`q_j ≥ 0`, `IsBoundedAuxFun f`, and `Tendsto f atTop (𝓝 0)`, then the pushforward laws of
`modalSarL2 hB lam_j q_j x_uj y_vj f t` converge weakly to `gaussianReal (y_vj / lam_j) 0` as
`t → ∞`. -/
theorem tendsto_law_modalSarL2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) {lam_j q_j : ℝ} (hlam : lam_j ≠ 0) (hq : 0 ≤ q_j)
    (x_uj y_vj : ℝ) {f : ℝ → ℝ} (hf : IsBoundedAuxFun f) (hf0 : Tendsto f atTop (𝓝 0)) :
    Tendsto (β := ProbabilityMeasure ℝ)
      (fun t : ℝ≥0 ↦
        ⟨P.map (modalSarL2 hB lam_j q_j x_uj y_vj f t),
          (hasLaw_modalSarL2 hB lam_j hq x_uj y_vj hf t).map_eq ▸ inferInstance⟩)
      atTop (𝓝 ⟨gaussianReal (y_vj / lam_j) 0, inferInstance⟩) := by
  have hmean : Tendsto (fun t : ℝ≥0 ↦ modalSarMean lam_j x_uj y_vj t) atTop (𝓝 (y_vj / lam_j)) :=
    (tendsto_modalSarMean_atTop hlam x_uj y_vj).comp
      (NNReal.tendsto_coe_atTop.mpr tendsto_id)
  have hnorm_var : Tendsto (fun t : ℝ≥0 ↦ ‖modalSarIntegrand lam_j q_j f t‖) atTop (𝓝 0) := by
    have hvar_pos_lam : 0 < |lam_j| := abs_pos.mpr hlam
    have hvar_sq : Tendsto (fun t : ℝ≥0 ↦ ‖modalSarIntegrand lam_j q_j f t‖ ^ 2) atTop (𝓝 0) := by
      have hvar' := tendsto_modalSarVariance_atTop hvar_pos_lam hq hf hf0
      refine hvar'.congr fun t ↦ ?_
      rw [norm_modalSarIntegrand_sq_eq_modalSarVariance lam_j hq hf t, modalSarVariance_def,
        modalSarVariance_def, sq_abs]
    simpa only [Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using hvar_sq.sqrt
  have hlim := tendsto_law_const_add_wienerIntegralL2 hB hmean
    (fun t ↦ modalSarIntegrand lam_j q_j f t) hnorm_var
  refine hlim.congr' (Eventually.of_forall fun t ↦ ?_)
  refine ProbabilityMeasure.toMeasure_injective ?_
  exact Measure.map_congr (coeFn_modalSarL2 hB lam_j q_j x_uj y_vj f t).symm

end VarianceDecayAndDisproof

end Papers.arxiv_2201_09411
