module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenyong Zhang, Boyu Chen, Jianfeng Feng,
   Wenlian Lu, "On a framework of data assimilation for neuronal networks", arXiv:2206.02986,
   https://arxiv.org/abs/2206.02986. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Renyi.Gaussian
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2206_02986.AsymptoticNormality

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.Moments.Variance
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Gaussian Location Witnesses and Sharpness Counterexamples for Hierarchical MLE

Formalization of concrete Gaussian observation models, intended-domain non-vacuity witnesses, and
sharpness counterexamples for the asymptotic hyperparameter estimation results of Wenyong Zhang,
Boyu Chen, Jianfeng Feng, and Wenlian Lu (*"On a framework of data assimilation for neuronal
networks"*, `arXiv:2206.02986v1`), proved under standard Lean axioms.

## Main declarations

- `remarkObservationMean`, `remarkObservationMean_hasLaw`,
  `remarkObservationMean_noisy_hellinger_tendsto`,
  `remarkObservationMean_noiseless_hellinger_const`: marginal Gaussian law of the sample-averaged
  observation $\bar{y}_m$, Hellinger affinity convergence to $1$ under positive macroscopic
  observation variance $\sigma^2 > 0$, and constant sub-unit Hellinger affinity in the rescaled
  noiseless regime.
- `mleHyperparam_gaussian_location_witness`: concrete misspecified Gaussian location witness
  instantiating both `mleHyperparam_tendstoInProbability` and `mleHyperparam_asymptotic_normal`
  with $p_j(h, y) = \varphi(y - h)$, $p_j^{\mathrm{true}}(y) = \varphi(y - (j + 1)^{-1})$, and
  $m_n = n^2$.
- `s3ScaleMixturePdf`, `s3_secondDeriv_log_not_memLp_two_counterexample`: smooth positive
  normalized Gaussian scale-location mixture satisfying `(R1)`–`(R3)` whose second log-derivative
  has infinite $L^2(p_0)$ norm.
- `s3_asymptotic_normality_abs_and_rate_counterexample`: impossibility of convergence in
  distribution of unsigned $\sqrt{n}|\hat{h}_n - \tilde{h}|$ to $\mathcal{N}(0, v)$ ($v \ne 0$),
  together with failure of $\sqrt{n}\,\hat{h}_{n,n} \xrightarrow{d} \mathcal{N}(0, 1)$ when
  $\varepsilon_j \to 0$ holds without $\sqrt{n}\,\varepsilon(m_n) \to 0$.

## Source correspondence

- `On_a_framework_of_data_assimilation_for_neuronal_networks.tex`:
  `Remark`, `Theorem 1`, and `S3 Appendix`.

## Formalization notes

1. **Macroscopic vs. microscopic observation noise in `Remark`**: when observation noise
   scales only as $1/m$ without macroscopic variance $\sigma^2 > 0$, the Hellinger affinity between
   conditional and unconditional observation laws remains bounded away from $1$
   (`remarkObservationMean_noiseless_hellinger_const`).
2. **Additional $L^2$ second-log-derivative bound and $\sqrt{n}\,\varepsilon(m_n) \to 0$ rate in
   `S3 Appendix`**: established sharp by
   `s3_secondDeriv_log_not_memLp_two_counterexample` and
   `s3_asymptotic_normality_abs_and_rate_counterexample`.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2206_02986

/-! ### Section 1: Hierarchical Gaussian Mean Observation Model (`Remark`) -/

section RemarkObservationModel

/-- Sample-averaged observation mean
$\bar{y}_m = \frac{1}{m} \sum_{i=0}^{m-1} (\mu_i + \varepsilon_i)$
in the hierarchical Gaussian observation model (`Remark`). -/
@[nolint defsWithUnderscore] noncomputable def remarkObservationMean
    (m : ℕ) (μ ε : Fin m → ℝ) : ℝ := (m : ℝ)⁻¹ * ∑ i : Fin m, (μ i + ε i)

/-- Definitional unfolding of `remarkObservationMean`. -/
theorem remarkObservationMean_def (m : ℕ) (μ ε : Fin m → ℝ) :
    remarkObservationMean m μ ε = (m : ℝ)⁻¹ * ∑ i : Fin m, (μ i + ε i) := by rfl

/-- Pointwise evaluation of `remarkObservationMean`. -/
@[simp, grind =]
theorem remarkObservationMean_apply (m : ℕ) (μ ε : Fin m → ℝ) :
    remarkObservationMean m μ ε = (m : ℝ)⁻¹ * ∑ i : Fin m, (μ i + ε i) := by rfl

/-- **Marginal law of the averaged Gaussian observations**: for $m \ge 1$ independent pairs
$\mu_i \sim \mathcal{N}(\mu_0, 1)$ and $\varepsilon_i \sim \mathcal{N}(0, 1)$, the observation
average $\bar{y}_m = \frac{1}{m} \sum_{i=0}^{m-1} (\mu_i + \varepsilon_i)$ is distributed as
$\mathcal{N}(\mu_0, 2/m)$. -/
theorem remarkObservationMean_hasLaw {m : ℕ} (hm : 1 ≤ m) (μ₀ : ℝ)
    {P : Measure (Fin m ⊕ Fin m → ℝ)} [IsProbabilityMeasure P]
    (hindep : iIndepFun (fun k (ω : Fin m ⊕ Fin m → ℝ) ↦ ω k) P)
    (hμ : ∀ i : Fin m, HasLaw (fun ω ↦ ω (Sum.inl i)) (gaussianReal μ₀ 1) P)
    (hε : ∀ i : Fin m, HasLaw (fun ω ↦ ω (Sum.inr i)) (gaussianReal 0 1) P) :
    Measure.map
      (fun ω ↦ remarkObservationMean m (fun i ↦ ω (Sum.inl i)) (fun i ↦ ω (Sum.inr i))) P =
      gaussianReal μ₀ (2 / (m : ℝ≥0)) := by
  have hsum_fn : (fun ω : Fin m ⊕ Fin m → ℝ ↦
      remarkObservationMean m (fun i ↦ ω (Sum.inl i)) (fun i ↦ ω (Sum.inr i))) =
      fun ω ↦ (m : ℝ)⁻¹ * ∑ k : Fin m ⊕ Fin m, ω k :=
    funext fun ω ↦ by
      simp only [remarkObservationMean_apply, Fintype.sum_sum_type, Finset.sum_add_distrib]
  rw [hsum_fn]
  have hS_aem : AEMeasurable (fun ω : Fin m ⊕ Fin m → ℝ ↦ ∑ k : Fin m ⊕ Fin m, ω k) P :=
    Finset.aemeasurable_fun_sum _ fun k _ ↦ (measurable_pi_apply k).aemeasurable
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  rw [charFun_map_mul_comp hS_aem,
    iIndepFun.charFun_map_fun_sum_eq_prod (fun k ↦ (measurable_pi_apply k).aemeasurable) hindep,
    Fintype.prod_sum_type, Pi.mul_apply, Finset.prod_apply, Finset.prod_apply]
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hm)
  have hprod₁ : ∏ i : Fin m, charFun (P.map (fun ω ↦ ω (Sum.inl i))) ((m : ℝ)⁻¹ * t) =
      Complex.exp ((t : ℂ) * (μ₀ : ℂ) * Complex.I - ((m : ℝ)⁻¹ : ℂ) * (t : ℂ) ^ 2 / 2) := by
    simp_rw [fun i ↦ (hμ i).map_eq, charFun_gaussianReal, Finset.prod_const, Finset.card_fin,
      ← Complex.exp_nat_mul]
    congr 1; push_cast; field_simp [hmC]
  have hprod₂ : ∏ i : Fin m, charFun (P.map (fun ω ↦ ω (Sum.inr i))) ((m : ℝ)⁻¹ * t) =
      Complex.exp (-(((m : ℝ)⁻¹ : ℂ) * (t : ℂ) ^ 2 / 2)) := by
    simp_rw [fun i ↦ (hε i).map_eq, charFun_gaussianReal, Finset.prod_const, Finset.card_fin,
      ← Complex.exp_nat_mul]
    congr 1; push_cast; field_simp [hmC]; ring
  rw [hprod₁, hprod₂, ← Complex.exp_add, charFun_gaussianReal]
  congr 1; push_cast; ring

/-- **Hellinger convergence under macroscopic observation noise**: when $\sigma^2 > 0$ and
$\bar{\mu}_m \to \mu_0$, the Hellinger affinity between $\mathcal{N}(\bar{\mu}_m, \sigma^2)$ and
$\mathcal{N}(\mu_0, \sigma^2 + 1/m)$ converges to $1$ as $m \to \infty$. -/
theorem remarkObservationMean_noisy_hellinger_tendsto
    {μ₀ : ℝ} {σSq : ℝ≥0} (hσ : 0 < σSq)
    {μBar : ℕ → ℝ} (hμ : Tendsto μBar atTop (𝓝 μ₀)) :
    Tendsto (fun m : ℕ ↦
      ehellingerAffinity (gaussianReal (μBar m) σSq)
        (gaussianReal μ₀ (σSq + 1 / (m : ℝ≥0))))
      atTop (𝓝 1) := by
  let v₂ : ℕ → ℝ≥0 := fun m ↦ σSq + 1 / (m : ℝ≥0)
  have hv₂_ne : ∀ m, v₂ m ≠ 0 := fun m ↦ (add_pos_of_pos_of_nonneg hσ bot_le).ne'
  have hσR : (0 : ℝ) < σSq := hσ
  have hv₂_lim : Tendsto (fun m : ℕ ↦ (v₂ m : ℝ)) atTop (𝓝 (σSq : ℝ)) := by
    simpa [v₂] using (tendsto_const_nhds (x := (σSq : ℝ))).add
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  let s : ℕ → ℝ := fun m ↦ (1 - (1 / 2 : ℝ)) * (σSq : ℝ) + (1 / 2 : ℝ) * (v₂ m : ℝ)
  have hs_lim : Tendsto s atTop (𝓝 (σSq : ℝ)) := by
    have h1 := (hv₂_lim.const_mul (1 / 2 : ℝ)).const_add ((1 - (1 / 2 : ℝ)) * (σSq : ℝ))
    rwa [show (1 - (1 / 2 : ℝ)) * (σSq : ℝ) + (1 / 2 : ℝ) * (σSq : ℝ) = (σSq : ℝ) by ring] at h1
  have hdiv_lim := ((hv₂_lim.rpow_const (p := (1 / 2 : ℝ) / 2) (Or.inl hσR.ne')).const_mul
    ((σSq : ℝ) ^ ((1 - (1 / 2 : ℝ)) / 2))).div hs_lim.sqrt (Real.sqrt_pos.mpr hσR).ne'
  have hnum_lim : Tendsto (fun m : ℕ ↦
      ((σSq : ℝ) ^ ((1 - (1 / 2 : ℝ)) / 2) * (v₂ m : ℝ) ^ ((1 / 2 : ℝ) / 2)) / √(s m))
      atTop (𝓝 1) := by
    rwa [← Real.rpow_add hσR, show (1 - (1 / 2 : ℝ)) / 2 + (1 / 2 : ℝ) / 2 = 1 / 2 by norm_num,
      Real.sqrt_eq_rpow, div_self (Real.rpow_pos_of_pos hσR _).ne'] at hdiv_lim
  have hexp_lim : Tendsto (fun m : ℕ ↦
      Real.exp ((1 / 2 : ℝ) * (1 / 2 - 1) * (μBar m - μ₀) ^ 2 / (2 * s m)))
      atTop (𝓝 1) := by
    have hsub : Tendsto (fun m : ℕ ↦ (μBar m - μ₀) ^ 2) atTop (𝓝 0) := by
      simpa using (hμ.sub (tendsto_const_nhds (x := μ₀))).pow 2
    have hdiv : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) * (1 / 2 - 1) * (μBar m - μ₀) ^ 2 / (2 * s m))
        atTop (𝓝 0) := by
      have h :=
        (hsub.const_mul ((1 / 2 : ℝ) * (1 / 2 - 1))).div (hs_lim.const_mul 2) (by positivity)
      rw [mul_zero, zero_div] at h
      exact h.congr fun _ ↦ rfl
    have h := Real.continuous_exp.continuousAt.tendsto.comp hdiv
    rw [Real.exp_zero] at h
    exact h.congr fun _ ↦ rfl
  have hlim := ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hnum_lim.mul hexp_lim)
  rw [mul_one, ENNReal.ofReal_one] at hlim
  refine hlim.congr fun m ↦ ?_
  rw [Function.comp_apply, ehellingerAffinity_def,
    hellingerIntegral_gaussianReal_of_pos (μBar m) μ₀ hσ.ne' (hv₂_ne m) (by norm_num)
      (by positivity)]

/-- **Noiseless Hellinger gap (`Remark` sharpness witness)**: when $\sigma^2 = 0$ (rescaled
by $m$ to variance $\sigma^2 > 0$ against $\mu_0 \ne 0$), the Hellinger affinity between
$\mathcal{N}(0, \sigma^2)$ and $\mathcal{N}(\mu_0, \sigma^2)$ equals
$\exp(-\mu_0^2 / (8\sigma^2)) < 1$ and does not converge to $1$. -/
theorem remarkObservationMean_noiseless_hellinger_const
    {μ₀ : ℝ} {σSq : ℝ≥0} (hσ : 0 < σSq) (hμ₀ : μ₀ ≠ 0) :
    ehellingerAffinity (gaussianReal 0 σSq) (gaussianReal μ₀ σSq) =
      ENNReal.ofReal (Real.exp (-μ₀ ^ 2 / (8 * (σSq : ℝ)))) ∧
    ehellingerAffinity (gaussianReal 0 σSq) (gaussianReal μ₀ σSq) < 1 := by
  have hσR : (0 : ℝ) < σSq := hσ
  have h_eq : ehellingerAffinity (gaussianReal 0 σSq) (gaussianReal μ₀ σSq) =
      ENNReal.ofReal (Real.exp (-μ₀ ^ 2 / (8 * (σSq : ℝ)))) := by
    rw [ehellingerAffinity_def,
      hellingerIntegral_gaussianReal_of_pos 0 μ₀ hσ.ne' hσ.ne' (by norm_num) (by positivity)]
    congr 1
    have hpow : (σSq : ℝ) ^ ((1 - (1 / 2 : ℝ)) / 2) * (σSq : ℝ) ^ ((1 / 2 : ℝ) / 2) =
        √((1 - (1 / 2 : ℝ)) * (σSq : ℝ) + (1 / 2 : ℝ) * (σSq : ℝ)) := by
      rw [← Real.rpow_add hσR, show ((1 - (1 / 2 : ℝ)) / 2 + (1 / 2 : ℝ) / 2) = 1 / 2 by norm_num,
        Real.sqrt_eq_rpow]
      congr 1; ring
    rw [hpow, div_self (Real.sqrt_pos.mpr (by positivity)).ne', one_mul]
    congr 1; ring
  refine ⟨h_eq, ?_⟩
  rw [h_eq, ← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff one_pos, Real.exp_lt_one_iff]
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (sq_pos_of_ne_zero hμ₀)) (by positivity)

end RemarkObservationModel

/-! ### Section 2: Gaussian Derivative, Tail, and Moment Helpers -/

section GaussianHelpers

private lemma hasDerivAt_log_gaussianPDFReal_one (y t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.log (gaussianPDFReal s 1 y)) (y - t) t := by
  have heq : (fun s : ℝ ↦ Real.log (gaussianPDFReal s 1 y)) =
      fun s : ℝ ↦ Real.log ((√(2 * π))⁻¹) - (y - s) ^ 2 / 2 := funext fun s ↦ by
    rw [gaussianPDFReal, NNReal.coe_one, mul_one,
      Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]; ring
  rw [heq]
  have hd := (hasDerivAt_const t (Real.log ((√(2 * π))⁻¹))).sub
    (((((hasDerivAt_const t y).sub (hasDerivAt_id' t)).pow 2).div_const 2))
  exact (hd.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
    (by simp only [Pi.sub_apply]; ring)

private lemma deriv_gaussianPDFReal_one (y t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ gaussianPDFReal s 1 y) ((y - t) * gaussianPDFReal t 1 y) t := by
  have heq : (fun s : ℝ ↦ gaussianPDFReal s 1 y) =
      fun s : ℝ ↦ (√(2 * π))⁻¹ * Real.exp (-(y - s) ^ 2 / 2) := funext fun s ↦ by
    simp [gaussianPDFReal]
  have hd_in : HasDerivAt (fun s : ℝ ↦ -(y - s) ^ 2 / 2) (y - t) t :=
    (((((hasDerivAt_const t y).sub (hasDerivAt_id' t)).pow 2).neg).div_const 2
      |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
      (by simp only [Pi.sub_apply]; ring)
  rw [heq]
  refine (hd_in.exp.const_mul (√(2 * π))⁻¹).congr_deriv ?_
  simp [gaussianPDFReal]; ring

private lemma secondDeriv_gaussianPDFReal_one (y t : ℝ) :
    iteratedDeriv 2 (fun s : ℝ ↦ gaussianPDFReal s 1 y) t =
      ((y - t) ^ 2 - 1) * gaussianPDFReal t 1 y := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  change deriv (fun s ↦ deriv (fun u ↦ gaussianPDFReal u 1 y) s) t = _
  rw [funext fun s ↦ (deriv_gaussianPDFReal_one y s).deriv]
  have hd : HasDerivAt (fun s ↦ (y - s) * gaussianPDFReal s 1 y) _ t :=
    (((hasDerivAt_const t y).sub (hasDerivAt_id' t)).mul
      (deriv_gaussianPDFReal_one y t)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  rw [hd.deriv]; simp only [Pi.sub_apply]; ring

private lemma gaussianPDFReal_one_le_two_of_mem_Ioo {h : ℝ} (hh : h ∈ Ioo (-1 : ℝ) 1) (y : ℝ) :
    gaussianPDFReal h 1 y ≤ √2 * Real.exp (1 / 2) * gaussianPDFReal 0 2 y := by
  have hh2 : h ^ 2 ≤ 1 := by nlinarith [hh.1, hh.2]
  have hexp : Real.exp (-(y - h) ^ 2 / 2) ≤ Real.exp (1 / 2) * Real.exp (-y ^ 2 / 4) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (y - 2 * h)])
  have hnorm : (√(2 * π))⁻¹ = √2 * (√(2 * π * 2))⁻¹ := by
    rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * π) 2, mul_inv]
    field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne']
  simp only [gaussianPDFReal, NNReal.coe_one, NNReal.coe_ofNat, mul_one, sub_zero]
  rw [show -(y ^ 2) / (2 * 2) = -y ^ 2 / 4 by ring, hnorm]
  calc √2 * (√(2 * π * 2))⁻¹ * Real.exp (-(y - h) ^ 2 / 2)
      ≤ √2 * (√(2 * π * 2))⁻¹ * (Real.exp (1 / 2) * Real.exp (-y ^ 2 / 4)) := by gcongr
    _ = √2 * Real.exp (1 / 2) * ((√(2 * π * 2))⁻¹ * Real.exp (-y ^ 2 / 4)) := by ring

private lemma integral_mul_gaussianPDFReal {μ : ℝ} {v : ℝ≥0} (hv : v ≠ 0) (f : ℝ → ℝ) :
    ∫ y, f y * gaussianPDFReal μ v y ∂volume = ∫ y, f y ∂gaussianReal μ v := by
  rw [integral_gaussianReal_eq_integral_smul (μ := μ) (v := v) hv]
  exact integral_congr_ae (Eventually.of_forall fun y ↦ by dsimp only; rw [smul_eq_mul, mul_comm])

private lemma integrable_mul_gaussianPDFReal {μ : ℝ} {v : ℝ≥0} (hv : v ≠ 0) {f : ℝ → ℝ}
    (hf : Integrable f (gaussianReal μ v)) :
    Integrable (fun y ↦ f y * gaussianPDFReal μ v y) volume := by
  rw [gaussianReal_of_var_ne_zero μ hv,
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF μ v)
      (Eventually.of_forall fun _ ↦ by rw [gaussianPDF_def]; exact ENNReal.ofReal_lt_top)] at hf
  exact hf.congr (Eventually.of_forall fun y ↦ by
    dsimp only; rw [smul_eq_mul, toReal_gaussianPDF, mul_comm])

private lemma integrable_quad_mul_gaussianPDFReal_two (a b : ℝ) :
    Integrable (fun y : ℝ ↦ (a * y ^ 2 + b) * gaussianPDFReal 0 2 y) volume :=
  integrable_mul_gaussianPDFReal (by norm_num : (2 : ℝ≥0) ≠ 0)
    (((memLp_id_gaussianReal' (μ := 0) (v := 2) 2 ENNReal.ofNat_ne_top).integrable_sq.const_mul a
      ).add (integrable_const b))

private lemma integrable_pow_four_gaussianReal (μ : ℝ) :
    Integrable (fun y : ℝ ↦ y ^ 4) (gaussianReal μ 1) :=
  ((memLp_id_gaussianReal' (μ := μ) (v := 1) 4 ENNReal.ofNat_ne_top).integrable_norm_pow
    (by norm_num)).congr (Eventually.of_forall fun y ↦ by
      simp only [Real.norm_eq_abs, id_eq]
      rw [show |y| ^ 4 = (|y| ^ 2) ^ 2 by ring, sq_abs]; ring)

private lemma integral_pow_four_gaussianReal_le {μ : ℝ} (hμ₀ : 0 ≤ μ) (hμ₁ : μ ≤ 1) :
    ∫ y : ℝ, y ^ 4 ∂gaussianReal μ 1 ≤ 32 := by
  have hsub4 : Integrable (fun y : ℝ ↦ (y - μ) ^ 4) (gaussianReal μ 1) :=
    (((memLp_id_gaussianReal' (μ := μ) (v := 1) 4 ENNReal.ofNat_ne_top).sub
      (memLp_const μ)).integrable_norm_pow (by norm_num)).congr (Eventually.of_forall fun y ↦ by
        simp only [Real.norm_eq_abs, Pi.sub_apply, id_eq]
        rw [show |y - μ| ^ 4 = (|y - μ| ^ 2) ^ 2 by ring, sq_abs]; ring)
  have h_mono : ∫ y : ℝ, y ^ 4 ∂gaussianReal μ 1 ≤
      ∫ y : ℝ, 8 * ((y - μ) ^ 4 + μ ^ 4) ∂gaussianReal μ 1 :=
    integral_mono (integrable_pow_four_gaussianReal μ)
      ((hsub4.add (integrable_const _)).const_mul 8) fun y ↦ by
        nlinarith [sq_nonneg ((y - μ) ^ 2 - μ ^ 2), sq_nonneg (y - 2 * μ), sq_nonneg y]
  have h_eval : ∫ y : ℝ, 8 * ((y - μ) ^ 4 + μ ^ 4) ∂gaussianReal μ 1 = 8 * (3 + μ ^ 4) := by
    rw [integral_const_mul, integral_add hsub4 (integrable_const _),
      TauCeti.Probability.integral_sub_pow_four_gaussianReal μ 1, integral_const, probReal_univ]
    simp
  linarith [pow_le_one₀ (n := 4) hμ₀ hμ₁]

private lemma densityHellingerDist_gaussian_le {μ : ℝ} (hμ : 0 ≤ μ) :
    densityHellingerDist volume (gaussianPDFReal μ 1) (gaussianPDFReal 0 1) ≤ μ := by
  have h_law0 : volume.withDensity (fun y ↦ ENNReal.ofReal (gaussianPDFReal 0 1 y)) =
      gaussianReal 0 1 := by rw [gaussianReal_of_var_ne_zero 0 one_ne_zero]; rfl
  have h_law1 : volume.withDensity (fun y ↦ ENNReal.ofReal (gaussianPDFReal μ 1 y)) =
      gaussianReal μ 1 := by rw [gaussianReal_of_var_ne_zero μ one_ne_zero]; rfl
  rw [densityHellingerDist_def, h_law1, h_law0, hellingerDist_def,
    hellingerSq_eq_two_mul_one_sub_hellingerAffinity]
  have haff_eq : hellingerAffinity (gaussianReal μ 1) (gaussianReal 0 1) =
      Real.exp (-μ ^ 2 / 8) := by
    have he1 : ENNReal.ofReal (hellingerAffinity (gaussianReal μ 1) (gaussianReal 0 1)) =
        ENNReal.ofReal (Real.exp (-μ ^ 2 / 8)) := by
      rw [← ehellingerAffinity_eq_ofReal_hellingerAffinity, ehellingerAffinity_def,
        hellingerIntegral_gaussianReal_of_pos μ 0 one_ne_zero one_ne_zero (by norm_num)
          (by positivity)]
      congr 1; norm_num; ring
    simpa [ENNReal.toReal_ofReal (Real.exp_pos _).le,
      ENNReal.toReal_ofReal (hellingerAffinity_nonneg _ _)] using congrArg ENNReal.toReal he1
  rw [haff_eq]
  have hsq_le : 2 * (1 - Real.exp (-μ ^ 2 / 8)) ≤ (μ / 2) ^ 2 := by
    linarith [Real.add_one_le_exp (-μ ^ 2 / 8)]
  calc √(2 * (1 - Real.exp (-μ ^ 2 / 8))) ≤ √((μ / 2) ^ 2) := Real.sqrt_le_sqrt hsq_le
    _ = μ / 2 := Real.sqrt_sq (div_nonneg hμ zero_le_two)
    _ ≤ μ := by linarith

end GaussianHelpers

/-! ### Section 3: Concrete Non-Vacuity Witness (`mleHyperparam_gaussian_location_witness`) -/

section GaussianLocationWitness

/-- **Non-vacuity witness on a misspecified Gaussian location family**: for the Gaussian location
model $p_j(h, y) = \varphi(y - h)$ with limiting density $p_{\lim}(y) = \varphi(y)$, true
misspecified density $p_j^{\mathrm{true}}(y) = \varphi(y - (j+1)^{-1})$ ($\tilde{h} = 0$,
$K_\infty = 1$), and sample mean estimator
$\hat{h}_{n,j}(\omega) = \frac{1}{n} \sum_{i=0}^{n-1} Y_{n,j,i}(\omega)$, both
`mleHyperparam_tendstoInProbability` and `mleHyperparam_asymptotic_normal` (with $m_n = n^2$)
are satisfied and yield consistency in probability and
$\sqrt{n}\,\hat{h}_{n,n^2} \xrightarrow{d} \mathcal{N}(0, 1)$. -/
theorem mleHyperparam_gaussian_location_witness :
    let p : ℕ → ℝ → ℝ → ℝ := fun _ h y ↦ gaussianPDFReal h 1 y
    let pTrue : ℕ → ℝ → ℝ := fun j y ↦ gaussianPDFReal ((j + 1 : ℝ)⁻¹) 1 y
    let Ω₂ : ℕ → ℕ → Type := fun n _ ↦ Fin n → ℝ
    let P₂ : (n j : ℕ) → Measure (Ω₂ n j) :=
      fun n j ↦ Measure.pi (fun _ : Fin n ↦ gaussianReal ((j + 1 : ℝ)⁻¹) 1)
    let hHat₂ : (n j : ℕ) → Ω₂ n j → ℝ := fun n _ ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, ω i
    let m : ℕ → ℕ := fun n ↦ n ^ 2
    let Ω : ℕ → Type := fun n ↦ Fin n → ℝ
    let P : (n : ℕ) → Measure (Ω n) := fun n ↦ P₂ n (m n)
    let hHat : (n : ℕ) → Ω n → ℝ := fun n ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, ω i
    (∀ n j (i : Fin n),
      Measure.map (fun ω : Ω₂ n j ↦ ω i) (P₂ n j) =
        volume.withDensity (fun y ↦ ENNReal.ofReal (pTrue j y))) ∧
    (∀ n j ω, 1 ≤ n →
      deriv (empiricalNegLogLik p (fun _ _ i ω ↦ ω i) n j ω) (hHat₂ n j ω) = 0) ∧
    (∀ {η : ℝ}, 0 < η →
      Tendsto (fun nm : ℕ × ℕ ↦ (P₂ nm.1 nm.2).real {ω | η ≤ |hHat₂ nm.1 nm.2 ω|})
        (atTop ×ˢ atTop) (𝓝 0)) ∧
    TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) * hHat n ω)
      atTop (fun x : ℝ ↦ x) P (gaussianReal 0 1) := by
  intro p pTrue Ω₂ P₂ hHat₂ m Ω P hHat
  let pLim : ℝ → ℝ := gaussianPDFReal 0 1
  have hY_meas : ∀ n j (i : Fin n), Measurable (fun ω : Ω₂ n j ↦ ω i) :=
    fun _ _ i ↦ measurable_pi_apply i
  have hY_indep : ∀ n j, iIndepFun (fun (i : Fin n) (ω : Ω₂ n j) ↦ ω i) (P₂ n j) :=
    fun _ _ ↦ iIndepFun_pi fun _ ↦ aemeasurable_id
  have hY_law : ∀ n j (i : Fin n),
      Measure.map (fun ω : Ω₂ n j ↦ ω i) (P₂ n j) =
        volume.withDensity (fun y ↦ ENNReal.ofReal (pTrue j y)) := fun n j i ↦ by
    rw [(measurePreserving_eval (fun _ : Fin n ↦ gaussianReal ((j + 1 : ℝ)⁻¹) 1) i).map_eq,
      gaussianReal_of_var_ne_zero _ one_ne_zero]
    rfl
  have hp_meas : ∀ j, ∀ h ∈ Ioo (0 - (1 : ℝ)) (0 + 1), Measurable (p j h) :=
    fun _ h _ ↦ measurable_gaussianPDFReal h 1
  have hpTrue_meas : ∀ j, Measurable (pTrue j) := fun j ↦ measurable_gaussianPDFReal _ 1
  have hpLim_meas : Measurable pLim := measurable_gaussianPDFReal 0 1
  have hp_smooth : ∀ j y, ContDiffOn ℝ 3 (fun h ↦ p j h y) (Ioo (0 - (1 : ℝ)) (0 + 1)) :=
    fun _ y ↦ (by dsimp [p]; unfold gaussianPDFReal; fun_prop :
      ContDiff ℝ 3 (fun h ↦ p 0 h y)).contDiffOn
  have hp_pos : ∀ j, ∀ h ∈ Ioo (0 - (1 : ℝ)) (0 + 1), ∀ y, 0 < p j h y :=
    fun _ h _ y ↦ gaussianPDFReal_pos h 1 y one_ne_zero
  have hpTrue_pos : ∀ j y, 0 < pTrue j y := fun j y ↦ gaussianPDFReal_pos _ 1 y one_ne_zero
  have hpLim_nn : ∀ y, 0 ≤ pLim y := fun y ↦ (gaussianPDFReal_pos 0 1 y one_ne_zero).le
  have hp_int_one : ∀ j, ∀ h ∈ Ioo (0 - (1 : ℝ)) (0 + 1), ∫ y, p j h y ∂volume = 1 :=
    fun _ h _ ↦ integral_gaussianPDFReal_eq_one h one_ne_zero
  have hpTrue_int_one : ∀ j, ∫ y, pTrue j y ∂volume = 1 :=
    fun j ↦ integral_gaussianPDFReal_eq_one _ one_ne_zero
  have hpLim_int_one : ∫ y, pLim y ∂volume = 1 :=
    integral_gaussianPDFReal_eq_one 0 one_ne_zero
  let dom : ℕ → ℝ → ℝ :=
    fun _ y ↦ (2 * √2 * Real.exp (1 / 2) * y ^ 2 + 3 * √2 * Real.exp (1 / 2)) *
      gaussianPDFReal 0 2 y
  have hdom_int : ∀ j, Integrable (dom j) volume :=
    fun _ ↦ integrable_quad_mul_gaussianPDFReal_two _ _
  have hdom_deriv : ∀ j, ∀ h ∈ Ioo (0 - (1 : ℝ)) (0 + 1), ∀ y,
      |deriv (fun t ↦ p j t y) h| ≤ dom j y := fun j h hh y ↦ by
    have hh' : h ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hh.1], by linarith [hh.2]⟩
    rw [(deriv_gaussianPDFReal_one y h).deriv, abs_mul,
      abs_of_pos (gaussianPDFReal_pos h 1 y one_ne_zero)]
    have hpoly : |y - h| ≤ 2 * y ^ 2 + 3 := by
      have hh2 : h ^ 2 ≤ 1 := by nlinarith [hh'.1, hh'.2]
      have hu : |y - h| ≤ (y - h) ^ 2 + 1 := by
        nlinarith [sq_abs (y - h), sq_nonneg (|y - h| - 1)]
      nlinarith [sq_nonneg (y + h)]
    calc |y - h| * gaussianPDFReal h 1 y
        ≤ (2 * y ^ 2 + 3) * (√2 * Real.exp (1 / 2) * gaussianPDFReal 0 2 y) :=
          mul_le_mul hpoly (gaussianPDFReal_one_le_two_of_mem_Ioo hh' y)
            (gaussianPDFReal_pos h 1 y one_ne_zero).le (by positivity)
      _ = dom j y := by dsimp [dom]; ring
  have hdom_d2 : ∀ j, ∀ h ∈ Ioo (0 - (1 : ℝ)) (0 + 1), ∀ y,
      |iteratedDeriv 2 (fun t ↦ p j t y) h| ≤ dom j y := fun j h hh y ↦ by
    have hh' : h ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hh.1], by linarith [hh.2]⟩
    rw [secondDeriv_gaussianPDFReal_one y h, abs_mul,
      abs_of_pos (gaussianPDFReal_pos h 1 y one_ne_zero)]
    have hpoly : |(y - h) ^ 2 - 1| ≤ 2 * y ^ 2 + 3 := by
      have hh2 : h ^ 2 ≤ 1 := by nlinarith [hh'.1, hh'.2]
      exact abs_le.mpr ⟨by nlinarith [sq_nonneg (y - h)], by nlinarith [sq_nonneg (y + h)]⟩
    calc |(y - h) ^ 2 - 1| * gaussianPDFReal h 1 y
        ≤ (2 * y ^ 2 + 3) * (√2 * Real.exp (1 / 2) * gaussianPDFReal 0 2 y) :=
          mul_le_mul hpoly (gaussianPDFReal_one_le_two_of_mem_Ioo hh' y)
            (gaussianPDFReal_pos h 1 y one_ne_zero).le (by positivity)
      _ = dom j y := by dsimp [dom]; ring
  have hscore_eq : ∀ j s y, deriv (fun t ↦ Real.log (p j t y)) s = y - s :=
    fun _ s y ↦ (hasDerivAt_log_gaussianPDFReal_one y s).deriv
  have hd2log_eq : ∀ j s y, iteratedDeriv 2 (fun t ↦ Real.log (p j t y)) s = -1 := fun j s y ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    change deriv (fun t ↦ deriv (fun u ↦ Real.log (p j u y)) t) s = -1
    rw [funext fun t ↦ hscore_eq j t y]
    exact ((hasDerivAt_id s).const_sub y).deriv
  have hd3log_eq : ∀ j s y, iteratedDeriv 3 (fun t ↦ Real.log (p j t y)) s = 0 := fun j s y ↦ by
    rw [iteratedDeriv_succ]
    change deriv (fun t ↦ iteratedDeriv 2 (fun u ↦ Real.log (p j u y)) t) s = 0
    rw [funext fun t ↦ hd2log_eq j t y]
    exact (hasDerivAt_const s (-1 : ℝ)).deriv
  have hscore_sq_int : ∀ μ : ℝ, Integrable (fun y ↦ y ^ 2 * gaussianPDFReal μ 1 y) volume :=
    fun μ ↦ integrable_mul_gaussianPDFReal one_ne_zero
      ((memLp_id_gaussianReal' (μ := μ) (v := 1) 2 ENNReal.ofNat_ne_top).integrable_sq)
  have hscore_sq_eval : ∀ μ : ℝ, ∫ y, y ^ 2 * gaussianPDFReal μ 1 y ∂volume = 1 + μ ^ 2 :=
    fun μ ↦ by
      rw [integral_mul_gaussianPDFReal one_ne_zero (fun y ↦ y ^ 2),
        TauCeti.Probability.integral_sq_gaussianReal μ 1]
      simp [add_comm]
  have hscore_four_int : ∀ μ : ℝ, Integrable (fun y ↦ y ^ 4 * gaussianPDFReal μ 1 y) volume :=
    fun μ ↦ integrable_mul_gaussianPDFReal one_ne_zero (integrable_pow_four_gaussianReal μ)
  have hd2log_sq_int : ∀ μ : ℝ,
      Integrable (fun y ↦ (-1 : ℝ) ^ 2 * gaussianPDFReal μ 1 y) volume :=
    fun μ ↦ integrable_mul_gaussianPDFReal one_ne_zero (integrable_const _)
  have hd2log_sq_eval : ∀ μ : ℝ,
      ∫ y, (-1 : ℝ) ^ 2 * gaussianPDFReal μ 1 y ∂volume ≤ 32 := fun μ ↦ by
    have heq : (fun y ↦ (-1 : ℝ) ^ 2 * gaussianPDFReal μ 1 y) = gaussianPDFReal μ 1 :=
      funext fun y ↦ by ring
    rw [heq, integral_gaussianPDFReal_eq_one μ one_ne_zero]
    norm_num
  have hμ_bounds : ∀ j : ℕ, 0 ≤ (j + 1 : ℝ)⁻¹ ∧ (j + 1 : ℝ)⁻¹ ≤ 1 := fun j ↦
    ⟨by positivity, inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) j])⟩
  let ε : ℕ → ℝ := fun j ↦ (j + 1 : ℝ)⁻¹
  have hε_lim : Tendsto ε atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hHell_model : ∀ j, densityHellingerDist volume (p j 0) pLim ≤ ε j := fun j ↦ by
    dsimp [p, pLim]
    rw [densityHellingerDist_def, hellingerDist_self]
    exact (hμ_bounds j).1
  have hHell_true : ∀ j, densityHellingerDist volume (pTrue j) pLim ≤ ε j :=
    fun j ↦ densityHellingerDist_gaussian_le (hμ_bounds j).1
  have hRoot_deriv : ∀ n (ω : Fin n → ℝ), 1 ≤ n →
      deriv (fun h ↦ -(n : ℝ)⁻¹ * ∑ i : Fin n, Real.log (gaussianPDFReal h 1 (ω i)))
        (hHat n ω) = 0 := fun n ω hn1 ↦ by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hd_i : ∀ i : Fin n,
        DifferentiableAt ℝ (fun h ↦ Real.log (gaussianPDFReal h 1 (ω i))) (hHat n ω) :=
      fun i ↦ (hasDerivAt_log_gaussianPDFReal_one (ω i) (hHat n ω)).differentiableAt
    rw [deriv_const_mul _ (DifferentiableAt.fun_sum fun i _ ↦ hd_i i),
      deriv_fun_sum fun i _ ↦ hd_i i]
    simp_rw [(hasDerivAt_log_gaussianPDFReal_one _ _).deriv, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_fin, nsmul_eq_mul, hHat]
    field_simp [hn_pos.ne']; ring
  have hLocalRoot₂ : Tendsto (fun nm : ℕ × ℕ ↦
      (P₂ nm.1 nm.2).real {ω | ¬ (deriv (empiricalNegLogLik p (fun _ _ i ω ↦ ω i) nm.1 nm.2 ω)
        (hHat₂ nm.1 nm.2 ω) = 0 ∧ |hHat₂ nm.1 nm.2 ω - 0| ≤ 1 / 2)})
      (atTop ×ˢ atTop) (𝓝 0) := by
    let Z : (n j : ℕ) → Fin n → Ω₂ n j → ℝ := fun _ j i ω ↦ ω i - ε j
    have hid : ∀ n j (i : Fin n), MemLp (fun ω : Ω₂ n j ↦ ω i) 2 (P₂ n j) := fun n j i ↦
      (memLp_id_gaussianReal' (μ := ε j) (v := 1) 2 ENNReal.ofNat_ne_top).comp_measurePreserving
        (measurePreserving_eval (fun _ : Fin n ↦ gaussianReal (ε j) 1) i)
    have hZ_indep : ∀ n j, iIndepFun (Z n j) (P₂ n j) := fun n j ↦
      (hY_indep n j).comp (fun _ y ↦ y - ε j) (fun _ ↦ measurable_id.sub_const _)
    have hZ_lp : ∀ n j i, MemLp (Z n j i) 2 (P₂ n j) := fun n j i ↦
      (hid n j i).sub (memLp_const _)
    have hZ_var : ∀ n j i, Var[Z n j i; P₂ n j] ≤ 1 := fun n j i ↦ by
      dsimp [Z]
      rw [variance_sub_const (hY_meas n j i).aestronglyMeasurable,
        ← variance_id_map (hY_meas n j i).aemeasurable,
        (measurePreserving_eval (fun _ : Fin n ↦ gaussianReal (ε j) 1) i).map_eq,
        variance_id_gaussianReal]
      norm_num
    have hZ_mean : ∀ n j i, |∫ ω, Z n j i ω ∂(P₂ n j)| ≤ 0 * ε j := fun n j i ↦ by
      dsimp [Z]
      have hint_eval : ∫ ω : Ω₂ n j, ω i ∂(P₂ n j) = ε j := by
        have hm := (integral_map (μ := P₂ n j) (hY_meas n j i).aemeasurable
          measurable_id.aestronglyMeasurable).symm
        dsimp only [id_eq] at hm
        rw [hm, (measurePreserving_eval (fun _ : Fin n ↦ gaussianReal (ε j) 1) i).map_eq,
          integral_id_gaussianReal]
      rw [integral_sub ((hid n j i).integrable one_le_two) (integrable_const _), integral_const,
        probReal_univ, one_smul, hint_eval, sub_self, abs_zero, zero_mul]
    have h_avg := tendsto_measureReal_abs_avg_ge_of_moment_bound
      hZ_indep hZ_lp hZ_var hZ_mean hε_lim (by norm_num : (0 : ℝ) < 1 / 4)
    have h_ev : ∀ᶠ nm : ℕ × ℕ in atTop ×ˢ atTop,
        (P₂ nm.1 nm.2).real {ω | ¬ (deriv (empiricalNegLogLik p (fun _ _ i ω ↦ ω i) nm.1 nm.2 ω)
          (hHat₂ nm.1 nm.2 ω) = 0 ∧ |hHat₂ nm.1 nm.2 ω - 0| ≤ 1 / 2)} ≤
        (P₂ nm.1 nm.2).real {ω | 1 / 4 ≤ |(nm.1 : ℝ)⁻¹ * ∑ i : Fin nm.1, Z nm.1 nm.2 i ω|} := by
      have h1 : ∀ᶠ nm : ℕ × ℕ in atTop ×ˢ atTop, 1 ≤ nm.1 := tendsto_fst (eventually_ge_atTop 1)
      have h2 : ∀ᶠ nm : ℕ × ℕ in atTop ×ˢ atTop, ε nm.2 ≤ 1 / 4 :=
        (Metric.tendsto_nhds.mp (hε_lim.comp tendsto_snd) (1 / 4) (by norm_num)).mono
          fun nm (h : dist (ε nm.2) 0 < 1 / 4) ↦ by
            rw [Real.dist_eq, sub_zero, abs_of_nonneg (hμ_bounds nm.2).1] at h
            exact h.le
      filter_upwards [h1, h2] with ⟨n, j⟩ hn1 hj4
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
      refine measureReal_mono fun ω hω ↦ ?_
      simp only [Set.mem_ofPred_eq, not_and, not_le] at hω ⊢
      have hderiv_emp :
          deriv (empiricalNegLogLik p (fun _ _ i ω ↦ ω i) n j ω) (hHat₂ n j ω) = 0 := by
        rw [funext (empiricalNegLogLik_def p (fun _ _ i ω ↦ ω i) n j ω)]
        exact hRoot_deriv n ω hn1
      have hlt : 1 / 2 < |hHat₂ n j ω| := by simpa [sub_zero] using hω hderiv_emp
      have hid_sum : (n : ℝ)⁻¹ * ∑ i : Fin n, Z n j i ω = hHat₂ n j ω - ε j := by
        simp only [Z, hHat₂, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
          nsmul_eq_mul]
        field_simp [hn_pos.ne']
      rw [hid_sum]
      have htri : |hHat₂ n j ω| - |ε j| ≤ |hHat₂ n j ω - ε j| := abs_sub_abs_le_abs_sub _ _
      rw [abs_of_nonneg (hμ_bounds j).1] at htri
      linarith
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) h_ev h_avg
  have h_score_sq_int_p : ∀ j,
      Integrable (fun y ↦ (deriv (fun t ↦ Real.log (p j t y)) 0) ^ 2 * p j 0 y) volume :=
    fun j ↦ by simp_rw [hscore_eq j 0 _, sub_zero]; exact hscore_sq_int 0
  have h_score_sq_int_q : ∀ j,
      Integrable (fun y ↦ (deriv (fun t ↦ Real.log (p j t y)) 0) ^ 2 * pTrue j y) volume :=
    fun j ↦ by simp_rw [hscore_eq j 0 _, sub_zero]; exact hscore_sq_int (ε j)
  have h_score_sq_mem_p : ∀ j,
      (∫ y, (deriv (fun t ↦ Real.log (p j t y)) 0) ^ 2 * p j 0 y ∂volume) ∈ Icc 1 32 := fun j ↦ by
    simp_rw [hscore_eq j 0 _, sub_zero]
    rw [hscore_sq_eval 0]
    norm_num
  have h_score_sq_mem_q : ∀ j,
      (∫ y, (deriv (fun t ↦ Real.log (p j t y)) 0) ^ 2 * pTrue j y ∂volume) ∈ Icc 1 32 := fun j ↦ by
    simp_rw [hscore_eq j 0 _, sub_zero]
    rw [hscore_sq_eval (ε j)]
    exact ⟨by linarith [sq_nonneg (ε j)], by nlinarith [(hμ_bounds j).1, (hμ_bounds j).2]⟩
  have h_d2log_sq_int_p : ∀ j,
      Integrable (fun y ↦ (iteratedDeriv 2 (fun t ↦ Real.log (p j t y)) 0) ^ 2 * p j 0 y) volume :=
    fun j ↦ by simp_rw [hd2log_eq j 0 _]; exact hd2log_sq_int 0
  have h_d2log_sq_int_q : ∀ j,
      Integrable (fun y ↦ (iteratedDeriv 2 (fun t ↦ Real.log (p j t y)) 0) ^ 2 * pTrue j y)
        volume := fun j ↦ by simp_rw [hd2log_eq j 0 _]; exact hd2log_sq_int (ε j)
  have h_d2log_sq_le_p : ∀ j,
      ∫ y, (iteratedDeriv 2 (fun t ↦ Real.log (p j t y)) 0) ^ 2 * p j 0 y ∂volume ≤ 32 := fun j ↦ by
    simp_rw [hd2log_eq j 0 _]
    exact hd2log_sq_eval 0
  have h_d2log_sq_le_q : ∀ j,
      ∫ y, (iteratedDeriv 2 (fun t ↦ Real.log (p j t y)) 0) ^ 2 * pTrue j y ∂volume ≤ 32 :=
    fun j ↦ by
      simp_rw [hd2log_eq j 0 _]
      exact hd2log_sq_eval (ε j)
  have h_fisher_lim : Tendsto
      (fun j ↦ ∫ y, (deriv (fun t ↦ Real.log (p j t y)) 0) ^ 2 * p j 0 y ∂volume)
      atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr fun j ↦ ?_
    simp_rw [hscore_eq j 0 _, sub_zero]
    rw [hscore_sq_eval 0]
    norm_num
  refine ⟨hY_law, fun n j ω hn1 ↦ ?_, ?_, ?_⟩
  · rw [funext (empiricalNegLogLik_def p (fun _ _ i ω ↦ ω i) n j ω)]
    exact hRoot_deriv n ω hn1
  · intro η hη
    have hcons := mleHyperparam_tendstoInProbability p pTrue pLim (fun _ _ i ω ↦ ω i)
      hY_meas hY_indep hY_law 0 1 hp_meas hpTrue_meas hpLim_meas hp_smooth hp_pos hpTrue_pos
      hpLim_nn hp_int_one hpTrue_int_one hpLim_int_one dom dom hdom_int hdom_int
      hdom_deriv hdom_d2 (fun _ ↦ 0) measurable_const
      (fun j s _ y ↦ by rw [hd3log_eq j s y, abs_zero])
      (fun _ ↦ by simp) (by simp) (by simp) 1 32 1 zero_lt_one
      h_score_sq_int_p h_score_sq_int_q h_score_sq_mem_p h_score_sq_mem_q
      h_d2log_sq_int_p h_d2log_sq_int_q h_d2log_sq_le_p h_d2log_sq_le_q h_fisher_lim
      ε hHell_model hHell_true hε_lim hHat₂ (1 / 2) (by norm_num) (by norm_num)
      (by simp; norm_num) hLocalRoot₂ hη
    simpa only [sub_zero] using hcons
  · have hm_tendsto : Tendsto m atTop atTop := tendsto_pow_atTop (by norm_num : 2 ≠ 0)
    have hSqrtEps : Tendsto (fun n : ℕ ↦ √(n : ℝ) * ε (m n)) atTop (𝓝 0) := by
      have h_up : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      refine squeeze_zero (fun n ↦ by positivity) (fun n ↦ ?_) h_up
      rcases Nat.eq_zero_or_pos n with rfl | hn_pos
      · simp
      have hnR_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
      have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn_pos
      have h1 : √(n : ℝ) ≤ n :=
        (Real.sqrt_le_sqrt (le_self_pow₀ hn1 (by norm_num))).trans_eq (Real.sqrt_sq hnR_pos.le)
      have hinv : ((n : ℝ) ^ 2 + 1)⁻¹ ≤ ((n : ℝ) ^ 2)⁻¹ :=
        inv_anti₀ (by positivity) (by linarith)
      have hmul : √(n : ℝ) * ((n : ℝ) ^ 2 + 1)⁻¹ ≤ (n : ℝ)⁻¹ := by
        calc √(n : ℝ) * ((n : ℝ) ^ 2 + 1)⁻¹
            ≤ n * ((n : ℝ) ^ 2 + 1)⁻¹ := by gcongr
          _ ≤ n * ((n : ℝ) ^ 2)⁻¹ := by gcongr
          _ = (n : ℝ)⁻¹ := by field_simp [hnR_pos.ne']
      simpa only [ε, m, Nat.cast_pow, Nat.cast_ofNat] using hmul
    have hLocalRoot₁ : Tendsto (fun n : ℕ ↦
        (P n).real {ω | ¬ (deriv (empiricalSeqNegLogLik (Ω := Ω) p m (fun _ i ω ↦ ω i) n ω)
          (hHat n ω) = 0 ∧ |hHat n ω - 0| ≤ 1 / 2)}) atTop (𝓝 0) := by
      have hsub : ∀ n,
          (P n).real {ω | ¬ (deriv (empiricalSeqNegLogLik (Ω := Ω) p m (fun _ i ω ↦ ω i) n ω)
            (hHat n ω) = 0 ∧ |hHat n ω - 0| ≤ 1 / 2)} ≤
          (P₂ n (m n)).real {ω | ¬ (deriv (empiricalNegLogLik (Ω := Ω₂) p (fun _ _ i ω ↦ ω i)
            n (m n) ω) (hHat₂ n (m n) ω) = 0 ∧ |hHat₂ n (m n) ω - 0| ≤ 1 / 2)} := fun n ↦ by
        refine measureReal_mono fun ω hω ↦ ?_
        simp only [Set.mem_ofPred_eq] at hω ⊢
        have hfn : empiricalSeqNegLogLik (Ω := Ω) p m (fun _ i ω ↦ ω i) n ω =
            empiricalNegLogLik (Ω := Ω₂) p (fun _ _ i ω ↦ ω i) n (m n) ω :=
          funext fun h ↦ by simp [empiricalSeqNegLogLik_apply, empiricalNegLogLik_apply]
        rwa [hfn] at hω
      exact squeeze_zero (fun _ ↦ measureReal_nonneg) hsub
        (hLocalRoot₂.comp (tendsto_id.prodMk hm_tendsto))
    have hnorm := mleHyperparam_asymptotic_normal p pTrue pLim m hm_tendsto
      (fun _ i ω ↦ ω i) (fun n i ↦ hY_meas n (m n) i) (fun n ↦ hY_indep n (m n))
      (fun n i ↦ hY_law n (m n) i) 0 1 hp_meas hpTrue_meas hpLim_meas hp_smooth hp_pos hpTrue_pos
      hpLim_nn hp_int_one hpTrue_int_one hpLim_int_one dom dom hdom_int hdom_int
      hdom_deriv hdom_d2 (fun _ ↦ 0) measurable_const
      (fun j s _ y ↦ by rw [hd3log_eq j s y, abs_zero])
      (fun _ ↦ by simp) (by simp) (by simp) 1 32 1 zero_lt_one
      h_score_sq_int_p h_score_sq_int_q h_score_sq_mem_p h_score_sq_mem_q
      (fun j ↦ by simp_rw [hscore_eq j 0 _, sub_zero]; exact hscore_four_int 0)
      (fun j ↦ by simp_rw [hscore_eq j 0 _, sub_zero]; exact hscore_four_int (ε j))
      (fun j ↦ by
        simp_rw [hscore_eq j 0 _, sub_zero]
        rw [integral_mul_gaussianPDFReal one_ne_zero (fun y ↦ y ^ 4)]
        exact integral_pow_four_gaussianReal_le le_rfl zero_le_one)
      (fun j ↦ by
        simp_rw [hscore_eq j 0 _, sub_zero]
        rw [integral_mul_gaussianPDFReal one_ne_zero (fun y ↦ y ^ 4)]
        exact integral_pow_four_gaussianReal_le (hμ_bounds j).1 (hμ_bounds j).2)
      h_d2log_sq_int_p h_d2log_sq_int_q
      h_d2log_sq_le_p h_d2log_sq_le_q h_fisher_lim
      ε hHell_model hHell_true hε_lim hSqrtEps hHat
      (fun n ↦ (Finset.measurable_sum Finset.univ fun i _ ↦
        measurable_pi_apply i).const_mul _ |>.aemeasurable)
      (1 / 2) (by norm_num) (by norm_num) (by simp; norm_num) hLocalRoot₁
    simpa only [mul_one, sub_zero] using hnorm

end GaussianLocationWitness

/-! ### Section 4: Sharpness Counterexamples for `S3 Appendix` -/

section S3SharpnessCounterexamples

/-- Gaussian scale-location mixture
$p(h, y) = \bigl(1 - \frac{1}{4}h^2\bigr)\varphi_{h,1}(y) + \frac{1}{4}h^2 \varphi_{0,2}(y)$
demonstrating that `(R1)`–`(R3)` do not imply $\partial_h^2 \log p(0, \cdot) \in L^2(p_0)$. -/
@[nolint defsWithUnderscore] noncomputable def s3ScaleMixturePdf (h y : ℝ) : ℝ :=
  (1 - (1 / 4) * h ^ 2) * gaussianPDFReal h 1 y + (1 / 4) * h ^ 2 * gaussianPDFReal 0 2 y

/-- Definitional unfolding of `s3ScaleMixturePdf`. -/
theorem s3ScaleMixturePdf_def (h y : ℝ) : s3ScaleMixturePdf h y =
    (1 - (1 / 4) * h ^ 2) * gaussianPDFReal h 1 y +
      (1 / 4) * h ^ 2 * gaussianPDFReal 0 2 y := by rfl

/-- Pointwise evaluation of `s3ScaleMixturePdf`. -/
@[simp, grind =]
theorem s3ScaleMixturePdf_apply (h y : ℝ) : s3ScaleMixturePdf h y =
    (1 - (1 / 4) * h ^ 2) * gaussianPDFReal h 1 y +
      (1 / 4) * h ^ 2 * gaussianPDFReal 0 2 y := by rfl

private lemma hasDerivAt_s3ScaleMixturePdf (y t : ℝ) :
    HasDerivAt (fun s ↦ s3ScaleMixturePdf s y)
      ((-(1 / 2) * t + (1 - (1 / 4) * t ^ 2) * (y - t)) * gaussianPDFReal t 1 y +
        (1 / 2) * t * gaussianPDFReal 0 2 y) t := by
  have hw₁ : HasDerivAt (fun s : ℝ ↦ 1 - (1 / 4) * s ^ 2) (-(1 / 2) * t) t :=
    (((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).const_mul (1 / 4 : ℝ)))
      |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
  have hw₂ : HasDerivAt (fun s : ℝ ↦ (1 / 4) * s ^ 2 * gaussianPDFReal 0 2 y)
      ((1 / 2) * t * gaussianPDFReal 0 2 y) t :=
    ((((hasDerivAt_pow 2 t).const_mul (1 / 4 : ℝ)).mul_const
      (gaussianPDFReal 0 2 y)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
      (by ring)
  exact (((hw₁.mul (deriv_gaussianPDFReal_one y t)).add hw₂).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)

private lemma hasDerivAt_s3_Q₁ (y t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ -(1 / 2) * s + (1 - (1 / 4) * s ^ 2) * (y - s))
      (-3 / 2 - (1 / 2) * t * y + (3 / 4) * t ^ 2) t := by
  have hw₁ : HasDerivAt (fun s : ℝ ↦ -(1 / 2) * s) (-(1 / 2)) t := by
    simpa using (hasDerivAt_id' t).const_mul (-(1 / 2 : ℝ))
  have hw₂ : HasDerivAt (fun s : ℝ ↦ 1 - (1 / 4) * s ^ 2) (-(1 / 2) * t) t :=
    (((hasDerivAt_const t (1 : ℝ)).sub
      ((hasDerivAt_pow 2 t).const_mul (1 / 4 : ℝ))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
  exact ((hw₁.add (hw₂.mul ((hasDerivAt_const t y).sub (hasDerivAt_id' t)))).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by simp only [Pi.sub_apply]; ring)

private lemma secondDeriv_s3ScaleMixturePdf (y t : ℝ) :
    iteratedDeriv 2 (fun s ↦ s3ScaleMixturePdf s y) t =
      ((-3 / 2 - (1 / 2) * t * y + (3 / 4) * t ^ 2 +
        (-(1 / 2) * t + (1 - (1 / 4) * t ^ 2) * (y - t)) * (y - t)) * gaussianPDFReal t 1 y +
        (1 / 2) * gaussianPDFReal 0 2 y) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  change deriv (fun s ↦ deriv (fun u ↦ s3ScaleMixturePdf u y) s) t = _
  rw [funext fun s ↦ (hasDerivAt_s3ScaleMixturePdf y s).deriv]
  have hterm₂ : HasDerivAt (fun s : ℝ ↦ (1 / 2) * s * gaussianPDFReal 0 2 y)
      ((1 / 2) * gaussianPDFReal 0 2 y) t :=
    ((((hasDerivAt_id' t).const_mul (1 / 2 : ℝ)).mul_const
      (gaussianPDFReal 0 2 y)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
  have hfull : HasDerivAt
      (fun s ↦ (-(1 / 2) * s + (1 - (1 / 4) * s ^ 2) * (y - s)) * gaussianPDFReal s 1 y +
        (1 / 2) * s * gaussianPDFReal 0 2 y) _ t :=
    (((hasDerivAt_s3_Q₁ y t).mul (deriv_gaussianPDFReal_one y t)).add hterm₂).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  rw [hfull.deriv]; ring

private lemma thirdDeriv_s3ScaleMixturePdf (y t : ℝ) :
    iteratedDeriv 3 (fun s ↦ s3ScaleMixturePdf s y) t =
      ((-(1 / 2) * y + (3 / 2) * t +
          (-3 / 2 - (1 / 2) * t * y + (3 / 4) * t ^ 2) * (y - t) -
          (-(1 / 2) * t + (1 - (1 / 4) * t ^ 2) * (y - t))) +
        (-3 / 2 - (1 / 2) * t * y + (3 / 4) * t ^ 2 +
          (-(1 / 2) * t + (1 - (1 / 4) * t ^ 2) * (y - t)) * (y - t)) * (y - t)) *
        gaussianPDFReal t 1 y := by
  rw [iteratedDeriv_succ (n := 2), funext fun s ↦ secondDeriv_s3ScaleMixturePdf y s]
  let Q₁ : ℝ → ℝ := fun s ↦ -(1 / 2) * s + (1 - (1 / 4) * s ^ 2) * (y - s)
  let Qlin : ℝ → ℝ := fun s ↦ -3 / 2 - (1 / 2) * s * y + (3 / 4) * s ^ 2
  let Q₂ : ℝ → ℝ := fun s ↦ Qlin s + Q₁ s * (y - s)
  have hQ₁ : HasDerivAt Q₁ (Qlin t) t := hasDerivAt_s3_Q₁ y t
  have hQlin : HasDerivAt Qlin (-(1 / 2) * y + (3 / 2) * t) t :=
    ((((hasDerivAt_const t (-3 / 2 : ℝ)).sub
      (((hasDerivAt_id t).const_mul (1 / 2 : ℝ)).mul_const y)).add
      ((hasDerivAt_pow 2 t).const_mul (3 / 4 : ℝ))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
  have hQ₂ : HasDerivAt Q₂ (-(1 / 2) * y + (3 / 2) * t + Qlin t * (y - t) - Q₁ t) t :=
    ((hQlin.add (hQ₁.mul ((hasDerivAt_id t).const_sub y))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by simp only [id_eq]; ring)
  have hfull : HasDerivAt
      (fun s ↦ Q₂ s * gaussianPDFReal s 1 y + (1 / 2) * gaussianPDFReal 0 2 y) _ t :=
    ((hQ₂.mul (deriv_gaussianPDFReal_one y t)).add
      (hasDerivAt_const t ((1 / 2) * gaussianPDFReal 0 2 y))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  change deriv (fun s ↦ Q₂ s * gaussianPDFReal s 1 y + (1 / 2) * gaussianPDFReal 0 2 y) t = _
  rw [hfull.deriv]; simp only [Q₂, Qlin, Q₁]; ring

private lemma log_iteratedDeriv_three_eq {f : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hf : ContDiffOn ℝ 3 f s) (hpos : ∀ t ∈ s, 0 < f t) {h : ℝ} (hh : h ∈ s) :
    iteratedDeriv 3 (fun t ↦ Real.log (f t)) h =
      iteratedDeriv 3 f h / f h -
        3 * (deriv f h / f h) * (iteratedDeriv 2 f h / f h) +
        2 * (deriv f h / f h) ^ 3 := by
  have hcd2 : ContDiffOn ℝ 2 (deriv f) s := hf.deriv_of_isOpen hs (m := (2 : ℕ∞)) (by norm_num)
  have hcd1 : ContDiffOn ℝ 1 (iteratedDeriv 2 f) s :=
    (hcd2.deriv_of_isOpen hs (m := (1 : ℕ∞)) (by norm_num)).congr fun u _ ↦ by
      rw [iteratedDeriv_succ (n := 1), iteratedDeriv_one]
  have hd0 : ∀ t ∈ s, HasDerivAt f (deriv f t) t := fun t ht ↦
    ((hf.contDiffAt (hs.mem_nhds ht)).differentiableAt (by norm_num)).hasDerivAt
  have hd1 : ∀ t ∈ s, HasDerivAt (deriv f) (iteratedDeriv 2 f t) t := fun t ht ↦ by
    rw [iteratedDeriv_succ (n := 1), iteratedDeriv_one]
    exact ((hcd2.contDiffAt (hs.mem_nhds ht)).differentiableAt (by norm_num)).hasDerivAt
  have hd2 : HasDerivAt (iteratedDeriv 2 f) (iteratedDeriv 3 f h) h := by
    rw [iteratedDeriv_succ (n := 2)]
    exact ((hcd1.contDiffAt (hs.mem_nhds hh)).differentiableAt (by norm_num)).hasDerivAt
  have hdiv1 : ∀ t ∈ s, HasDerivAt (fun u ↦ deriv f u / f u)
      (iteratedDeriv 2 f t / f t - (deriv f t / f t) ^ 2) t := fun t ht ↦
    ((hd1 t ht).div (hd0 t ht) (hpos t ht).ne').congr_deriv
      (by have hft := (hpos t ht).ne'; field_simp [hft])
  have hev2 : iteratedDeriv 2 (fun u ↦ Real.log (f u)) =ᶠ[𝓝 h]
      fun u ↦ iteratedDeriv 2 f u / f u - (deriv f u / f u) ^ 2 :=
    eventually_of_mem (hs.mem_nhds hh) fun t ht ↦ by
      rw [iteratedDeriv_succ (n := 1), iteratedDeriv_one]
      change deriv (fun u ↦ deriv (fun v ↦ Real.log (f v)) u) t = _
      have hev1 : (fun u ↦ deriv (fun v ↦ Real.log (f v)) u) =ᶠ[𝓝 t] fun u ↦ deriv f u / f u :=
        eventually_of_mem (hs.mem_nhds ht) fun u hu ↦ ((hd0 u hu).log (hpos u hu).ne').deriv
      rw [hev1.deriv_eq, (hdiv1 t ht).deriv]
  rw [iteratedDeriv_succ (n := 2), hev2.deriv_eq]
  have hcomb : HasDerivAt (fun u ↦ iteratedDeriv 2 f u / f u - (deriv f u / f u) ^ 2) _ h :=
    ((hd2.div (hd0 h hh) (hpos h hh).ne').sub ((hdiv1 h hh).pow 2)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  rw [hcomb.deriv]
  simp only [Nat.reduceSub, pow_one]
  have hfh := (hpos h hh).ne'; field_simp [hfh]; ring

private noncomputable def s3HDom (y : ℝ) : ℝ :=
  600 * (y ^ 4 + 2) + 1504 * Real.exp 19 * Real.exp ((15 / 32 : ℝ) * y ^ 2)

private lemma integrable_s3HDom_mul :
    Integrable (fun y ↦ s3HDom y * s3ScaleMixturePdf 0 y) volume := by
  have hi_pow4 : Integrable (fun y : ℝ ↦ (600 * (y ^ 4 + 2)) * gaussianPDFReal 0 1 y) volume :=
    integrable_mul_gaussianPDFReal one_ne_zero
      (((integrable_pow_four_gaussianReal 0).add (integrable_const 2)).const_mul 600)
  have hi₁₆ : Integrable (gaussianPDFReal 0 16) volume := Integrable.of_integral_ne_zero
    (by rw [integral_gaussianPDFReal_eq_one 0 (by norm_num)]; exact one_ne_zero)
  have hexp_eq : (fun y : ℝ ↦
      (1504 * Real.exp 19 * Real.exp ((15 / 32 : ℝ) * y ^ 2)) * gaussianPDFReal 0 1 y) =
      fun y : ℝ ↦ (1504 * Real.exp 19 * 4) * gaussianPDFReal 0 16 y := by
    ext y
    rw [gaussianPDFReal, gaussianPDFReal, NNReal.coe_one, NNReal.coe_ofNat, sub_zero]
    simp_rw [mul_one]
    have hsq : √(2 * π * 16) = 4 * √(2 * π) := by
      rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * π) 16,
        show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by positivity), mul_comm]
    rw [hsq, mul_inv]
    calc (1504 * Real.exp 19 * Real.exp ((15 / 32 : ℝ) * y ^ 2)) *
            ((√(2 * π))⁻¹ * Real.exp (-(y ^ 2) / 2))
        = (1504 * Real.exp 19 * 4) * ((4⁻¹ * (√(2 * π))⁻¹) *
            (Real.exp ((15 / 32 : ℝ) * y ^ 2) * Real.exp (-(y ^ 2) / 2))) := by ring
      _ = (1504 * Real.exp 19 * 4) * ((4⁻¹ * (√(2 * π))⁻¹) *
            Real.exp (-(y ^ 2) / (2 * 16))) := by
          rw [← Real.exp_add]; congr 3; ring
  have hsplit : (fun y : ℝ ↦ s3HDom y * s3ScaleMixturePdf 0 y) =
      fun y ↦ (600 * (y ^ 4 + 2)) * gaussianPDFReal 0 1 y +
        (1504 * Real.exp 19 * Real.exp ((15 / 32 : ℝ) * y ^ 2)) * gaussianPDFReal 0 1 y := by
    ext y; simp [s3HDom, s3ScaleMixturePdf_apply]; ring
  rw [hsplit]
  exact hi_pow4.add (by rw [hexp_eq]; exact hi₁₆.const_mul _)

private lemma s3_log_thirdDeriv_algebra {u₁ u₂ u₃ y E : ℝ} (hE : 1 ≤ E)
    (hu₁_nn : 0 ≤ u₁) (hu₂_nn : 0 ≤ u₂)
    (hu₁ : u₁ ≤ 2 * (|y| + 1) + √E) (hu₂ : u₂ ≤ 10 * (|y| + 1) ^ 2 + E)
    (hu₃ : u₃ ≤ 18 * (|y| + 1) ^ 3)
    (hE_le : E ≤ Real.exp ((1 / 4 : ℝ) * y ^ 2 + |y| + 1 / 2)) :
    u₃ + 3 * u₁ * u₂ + 2 * u₁ ^ 3 ≤ s3HDom y := by
  set A : ℝ := |y| + 1
  have hA_ge : 1 ≤ A := by dsimp [A]; linarith [abs_nonneg y]
  have hA_12 : A ≤ A ^ 2 := by nlinarith
  have hs_ge : 1 ≤ √E := Real.one_le_sqrt.mpr hE
  have hs_mul : √E ≤ E * √E := le_mul_of_one_le_left (Real.sqrt_nonneg _) hE
  have hE_mul : E ≤ E * √E := le_mul_of_one_le_right (by linarith) hs_ge
  have hprod : u₁ * u₂ ≤ 20 * A ^ 3 + 13 * A ^ 2 * (E * √E) := by
    have hmul := mul_le_mul hu₁ hu₂ hu₂_nn (by positivity)
    have h1 : 2 * A * E ≤ 2 * A ^ 2 * (E * √E) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hA_12 zero_le_two) hE_mul (by linarith) (by positivity)
    have h2 : 10 * A ^ 2 * √E ≤ 10 * A ^ 2 * (E * √E) :=
      mul_le_mul_of_nonneg_left hs_mul (by positivity)
    have h3 : √E * E ≤ A ^ 2 * (E * √E) := by
      calc √E * E = 1 * (E * √E) := by ring
        _ ≤ A ^ 2 * (E * √E) :=
            mul_le_mul_of_nonneg_right (hA_ge.trans hA_12) (by positivity)
    linarith
  have hcube : u₁ ^ 3 ≤ 32 * A ^ 3 + 4 * A ^ 2 * (E * √E) := by
    have hp3 := pow_le_pow_left₀ hu₁_nn hu₁ 3
    have hbin : (2 * A + √E) ^ 3 ≤ 4 * ((2 * A) ^ 3 + (√E) ^ 3) := by
      nlinarith [sq_nonneg (2 * A - √E), Real.sqrt_nonneg E]
    have hs3 : (√E) ^ 3 ≤ A ^ 2 * (E * √E) := by
      rw [pow_succ, Real.sq_sqrt (by linarith)]
      exact le_mul_of_one_le_left (by positivity) (hA_ge.trans hA_12)
    linarith
  have hA3_le : A ^ 3 ≤ 4 * (y ^ 4 + 2) := by
    have h1 : A ^ 3 ≤ 4 * (|y| ^ 3 + 1) := by
      dsimp [A]; nlinarith [sq_nonneg (|y| - 1), abs_nonneg y]
    have h2 : |y| ^ 3 ≤ y ^ 4 + 1 := by
      rcases le_or_gt |y| 1 with hy1 | hy1
      · linarith [pow_le_one₀ (n := 3) (abs_nonneg y) hy1, sq_nonneg (y ^ 2)]
      · have h34 : |y| ^ 3 ≤ |y| ^ 4 :=
          (mul_one _).symm.trans_le (mul_le_mul_of_nonneg_left hy1.le (by positivity))
            |>.trans_eq (by ring)
        have hy4 : |y| ^ 4 = y ^ 4 := by
          rw [show |y| ^ 4 = (|y| ^ 2) ^ 2 by ring, sq_abs]; ring
        linarith
    linarith
  have hA2_le : A ^ 2 ≤ 2 * (y ^ 2 + 1) := by dsimp [A]; nlinarith [sq_abs y, sq_nonneg (|y| - 1)]
  have hy2_exp : y ^ 2 + 1 ≤ 16 * Real.exp ((1 / 16 : ℝ) * y ^ 2) := by
    linarith [Real.add_one_le_exp ((1 / 16 : ℝ) * y ^ 2)]
  have hE32 : E * √E ≤ Real.exp ((3 / 8 : ℝ) * y ^ 2 + (3 / 2 : ℝ) * |y| + 3 / 4) := by
    have hs : √E ≤ Real.exp (((1 / 4 : ℝ) * y ^ 2 + |y| + 1 / 2) / 2) :=
      (Real.sqrt_le_sqrt hE_le).trans_eq (by rw [Real.sqrt_eq_rpow, ← Real.exp_mul]; ring_nf)
    exact (mul_le_mul hE_le hs (Real.sqrt_nonneg _) (Real.exp_pos _).le).trans_eq
      (by rw [← Real.exp_add]; congr 1; ring)
  have hlin_sq : (3 / 2 : ℝ) * |y| ≤ (1 / 32 : ℝ) * y ^ 2 + 18 := by
    nlinarith [sq_abs y, sq_nonneg (|y| - 24)]
  have htail : 47 * A ^ 2 * (E * √E) ≤
      1504 * Real.exp 19 * Real.exp ((15 / 32 : ℝ) * y ^ 2) := by
    have h1 : A ^ 2 * (E * √E) ≤
        32 * Real.exp ((7 / 16 : ℝ) * y ^ 2 + (3 / 2 : ℝ) * |y| + 3 / 4) :=
      calc A ^ 2 * (E * √E)
          ≤ (2 * (y ^ 2 + 1)) * Real.exp ((3 / 8 : ℝ) * y ^ 2 + (3 / 2 : ℝ) * |y| + 3 / 4) :=
            mul_le_mul hA2_le hE32 (by positivity) (by positivity)
        _ ≤ (2 * (16 * Real.exp ((1 / 16 : ℝ) * y ^ 2))) *
              Real.exp ((3 / 8 : ℝ) * y ^ 2 + (3 / 2 : ℝ) * |y| + 3 / 4) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le; linarith
        _ = 32 * (Real.exp ((1 / 16 : ℝ) * y ^ 2) *
              Real.exp ((3 / 8 : ℝ) * y ^ 2 + (3 / 2 : ℝ) * |y| + 3 / 4)) := by ring
        _ = 32 * Real.exp ((7 / 16 : ℝ) * y ^ 2 + (3 / 2 : ℝ) * |y| + 3 / 4) := by
            rw [← Real.exp_add]; congr 2; ring
    have h2 : Real.exp ((7 / 16 : ℝ) * y ^ 2 + (3 / 2 : ℝ) * |y| + 3 / 4) ≤
        Real.exp (19 + (15 / 32 : ℝ) * y ^ 2) := Real.exp_le_exp.mpr (by linarith)
    calc 47 * A ^ 2 * (E * √E) = 47 * (A ^ 2 * (E * √E)) := by ring
      _ ≤ 47 * (32 * Real.exp ((7 / 16 : ℝ) * y ^ 2 + (3 / 2 : ℝ) * |y| + 3 / 4)) := by nlinarith
      _ ≤ 47 * (32 * Real.exp (19 + (15 / 32 : ℝ) * y ^ 2)) := by nlinarith
      _ = 1504 * Real.exp 19 * Real.exp ((15 / 32 : ℝ) * y ^ 2) := by rw [Real.exp_add]; ring
  have hhead : 142 * A ^ 3 ≤ 600 * (y ^ 4 + 2) := by nlinarith [hA3_le, sq_nonneg (y ^ 2)]
  dsimp [s3HDom]; linarith

private lemma s3_Q₁_abs_le {h : ℝ} (hh : h ∈ Ioo (-1 : ℝ) 1) (y : ℝ) :
    |-(1 / 2) * h + (1 - (1 / 4) * h ^ 2) * (y - h)| ≤ |y| + 3 / 2 := by
  have hh_abs : |h| ≤ 1 := abs_le.mpr ⟨hh.1.le, hh.2.le⟩
  have hw_nn : 0 ≤ 1 - (1 / 4) * h ^ 2 := by nlinarith [hh.1, hh.2]
  have hw_le : 1 - (1 / 4) * h ^ 2 ≤ 1 := by nlinarith [sq_nonneg h]
  calc |-(1 / 2) * h + (1 - (1 / 4) * h ^ 2) * (y - h)|
      ≤ |-(1 / 2) * h| + |(1 - (1 / 4) * h ^ 2) * (y - h)| := abs_add_le _ _
    _ = (1 / 2) * |h| + (1 - (1 / 4) * h ^ 2) * |y - h| := by
        rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
          abs_mul, abs_of_nonneg hw_nn]
    _ ≤ (1 / 2) * 1 + 1 * (|y| + |h|) := by gcongr; exact (abs_sub y h).trans le_rfl
    _ ≤ |y| + 3 / 2 := by linarith

private lemma s3_Qlin_abs_le {h : ℝ} (hh : h ∈ Ioo (-1 : ℝ) 1) (y : ℝ) :
    |-3 / 2 - (1 / 2) * h * y + (3 / 4) * h ^ 2| ≤ (1 / 2) * |y| + 9 / 4 := by
  have hh_abs : |h| ≤ 1 := abs_le.mpr ⟨hh.1.le, hh.2.le⟩
  have hhy : |h * y| ≤ |y| := by rw [abs_mul]; nlinarith [abs_nonneg y]
  have h1 : |-3 / 2 - (1 / 2) * h * y + (3 / 4) * h ^ 2| ≤
      |-3 / 2 + (3 / 4) * h ^ 2| + (1 / 2) * |h * y| := by
    rw [← abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), ← abs_mul]
    convert abs_sub (-3 / 2 + (3 / 4) * h ^ 2) ((1 / 2) * (h * y)) using 2; ring
  have h2 : |-3 / 2 + (3 / 4) * h ^ 2| ≤ 3 / 2 :=
    abs_le.mpr ⟨by nlinarith [sq_nonneg h], by nlinarith [hh.1, hh.2]⟩
  linarith

private lemma abs_thirdDeriv_log_s3ScaleMixturePdf_le
    (hp_pos : ∀ h ∈ Ioo (-1 : ℝ) 1, ∀ y, 0 < s3ScaleMixturePdf h y)
    (hp_smooth : ∀ y, ContDiffOn ℝ 3 (fun h ↦ s3ScaleMixturePdf h y) (Ioo (-1 : ℝ) 1))
    {h : ℝ} (hh : h ∈ Ioo (-1 : ℝ) 1) (y : ℝ) :
    |iteratedDeriv 3 (fun t ↦ Real.log (s3ScaleMixturePdf t y)) h| ≤ s3HDom y := by
  rw [log_iteratedDeriv_three_eq isOpen_Ioo (hp_smooth y) (fun t ht ↦ hp_pos t ht y) hh]
  set pHy := s3ScaleMixturePdf h y
  set φ₁ := gaussianPDFReal h 1 y
  set φ₂ := gaussianPDFReal 0 2 y
  have hφ₁_pos : 0 < φ₁ := gaussianPDFReal_pos h 1 y one_ne_zero
  have hφ₂_pos : 0 < φ₂ := gaussianPDFReal_pos 0 2 y (by norm_num)
  have hp_pos' : 0 < pHy := hp_pos h hh y
  have hh_abs : |h| ≤ 1 := abs_le.mpr ⟨hh.1.le, hh.2.le⟩
  have hh2 : h ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg h) hh_abs
  have hp_ge_one : (3 / 4 : ℝ) * φ₁ ≤ pHy := by
    have : (3 / 4 : ℝ) * φ₁ ≤ (1 - (1 / 4) * h ^ 2) * φ₁ :=
      mul_le_mul_of_nonneg_right (by linarith) hφ₁_pos.le
    have : (0 : ℝ) ≤ (1 / 4) * h ^ 2 * φ₂ := by positivity
    rw [show pHy = (1 - (1 / 4) * h ^ 2) * φ₁ + (1 / 4) * h ^ 2 * φ₂
      from s3ScaleMixturePdf_apply h y]
    linarith
  let E : ℝ := Real.exp ((1 / 4 : ℝ) * y ^ 2 + |y| + 1 / 2)
  have hE_ge_one : 1 ≤ E := Real.one_le_exp (by positivity)
  have hR_le_E : φ₂ / φ₁ ≤ E := by
    have hhy : -(h * y) ≤ |y| := (neg_le_abs (h * y)).trans
      (by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg y) hh_abs)
    have hnorm : (√(2 * π * 2))⁻¹ / (√(2 * π))⁻¹ ≤ 1 := (div_le_one (by positivity)).mpr <|
      (inv_le_inv₀ (by positivity) (by positivity)).mpr <|
        Real.sqrt_le_sqrt (by linarith [Real.two_pi_pos])
    dsimp [φ₂, φ₁, E]
    rw [gaussianPDFReal, gaussianPDFReal, NNReal.coe_one, NNReal.coe_ofNat, sub_zero,
      mul_div_mul_comm]
    simp_rw [mul_one]
    rw [← Real.exp_sub, show -(y ^ 2) / (2 * 2) - -((y - h) ^ 2) / 2 =
      (y - h) ^ 2 / 2 - y ^ 2 / 4 by ring]
    exact (mul_le_mul hnorm (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le
      zero_le_one).trans_eq (one_mul _)
  have hsqrtE_amgm : (1 / 2 : ℝ) * |h| * φ₂ ≤ pHy * √E := by
    have hp_ge_am : (1 / 4 : ℝ) * (φ₁ + h ^ 2 * φ₂) ≤ pHy := by
      have h1 : (1 / 4 : ℝ) * φ₁ ≤ (1 - (1 / 4) * h ^ 2) * φ₁ :=
        mul_le_mul_of_nonneg_right (by linarith) hφ₁_pos.le
      rw [show pHy = (1 - (1 / 4) * h ^ 2) * φ₁ + (1 / 4) * h ^ 2 * φ₂
        from s3ScaleMixturePdf_apply h y]
      linarith
    have ham : 2 * |h| * √(φ₁ * φ₂) ≤ φ₁ + h ^ 2 * φ₂ := by
      calc 2 * |h| * √(φ₁ * φ₂) = 2 * √φ₁ * (|h| * √φ₂) := by
            rw [Real.sqrt_mul hφ₁_pos.le φ₂]; ring
        _ ≤ √φ₁ ^ 2 + (|h| * √φ₂) ^ 2 := two_mul_le_add_sq _ _
        _ = φ₁ + h ^ 2 * φ₂ := by
            rw [Real.sq_sqrt hφ₁_pos.le, mul_pow, sq_abs, Real.sq_sqrt hφ₂_pos.le]
    have hprod_sqrt : √(φ₁ * φ₂) * √(φ₂ / φ₁) = φ₂ := by
      rw [← Real.sqrt_mul (mul_nonneg hφ₁_pos.le hφ₂_pos.le),
        show φ₁ * φ₂ * (φ₂ / φ₁) = φ₂ ^ 2 by field_simp [hφ₁_pos.ne'], Real.sqrt_sq hφ₂_pos.le]
    calc (1 / 2 : ℝ) * |h| * φ₂
        = (1 / 4 : ℝ) * (2 * |h| * √(φ₁ * φ₂)) * √(φ₂ / φ₁) := by
            rw [show (1 / 4 : ℝ) * (2 * |h| * √(φ₁ * φ₂)) * √(φ₂ / φ₁) =
              (1 / 2 : ℝ) * |h| * (√(φ₁ * φ₂) * √(φ₂ / φ₁)) by ring, hprod_sqrt]
      _ ≤ (1 / 4 : ℝ) * (φ₁ + h ^ 2 * φ₂) * √(φ₂ / φ₁) := by gcongr
      _ ≤ pHy * √E := mul_le_mul hp_ge_am (Real.sqrt_le_sqrt hR_le_E)
          (Real.sqrt_nonneg _) hp_pos'.le
  set A : ℝ := |y| + 1
  have hA_ge : 1 ≤ A := by dsimp [A]; linarith [abs_nonneg y]
  have hyh : |y - h| ≤ A := (abs_sub y h).trans (by dsimp [A]; linarith)
  have hQ₁ : |-(1 / 2) * h + (1 - (1 / 4) * h ^ 2) * (y - h)| ≤ (3 / 2) * A := by
    have := s3_Q₁_abs_le hh y; dsimp [A]; linarith
  have hlin : |-3 / 2 - (1 / 2) * h * y + (3 / 4) * h ^ 2| ≤ (9 / 4) * A := by
    have := s3_Qlin_abs_le hh y; dsimp [A]; linarith
  have hQ₂ : |-3 / 2 - (1 / 2) * h * y + (3 / 4) * h ^ 2 +
      (-(1 / 2) * h + (1 - (1 / 4) * h ^ 2) * (y - h)) * (y - h)| ≤ 7 * A ^ 2 := by
    have hp : |(-(1 / 2) * h + (1 - (1 / 4) * h ^ 2) * (y - h)) * (y - h)| ≤
        (3 / 2) * A * A := by rw [abs_mul]; exact mul_le_mul hQ₁ hyh (abs_nonneg _) (by positivity)
    have htri := (abs_add_le _ _).trans (add_le_add hlin hp)
    have hA12 : A ≤ A ^ 2 := le_self_pow₀ hA_ge (by norm_num)
    linarith
  have hu₁ : |deriv (fun t ↦ s3ScaleMixturePdf t y) h / pHy| ≤ 2 * A + √E := by
    rw [(hasDerivAt_s3ScaleMixturePdf y h).deriv, abs_div, abs_of_pos hp_pos']
    have hnum : |(-(1 / 2) * h + (1 - (1 / 4) * h ^ 2) * (y - h)) * φ₁ + (1 / 2) * h * φ₂| ≤
        (3 / 2) * A * φ₁ + (1 / 2) * |h| * φ₂ := by
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_pos hφ₁_pos]; gcongr
      · rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
          abs_of_pos hφ₂_pos, mul_assoc]
    have h1 : (3 / 2 : ℝ) * A * φ₁ ≤ 2 * A * pHy := by
      calc (3 / 2 : ℝ) * A * φ₁ = A * ((3 / 2 : ℝ) * φ₁) := by ring
        _ ≤ A * (2 * pHy) := mul_le_mul_of_nonneg_left
            (by linarith [hp_ge_one, hφ₁_pos.le]) (zero_le_one.trans hA_ge)
        _ = 2 * A * pHy := by ring
    exact (div_le_iff₀ hp_pos').mpr (hnum.trans (by linarith [h1, hsqrtE_amgm]))
  have hu₂ : |iteratedDeriv 2 (fun t ↦ s3ScaleMixturePdf t y) h / pHy| ≤ 10 * A ^ 2 + E := by
    rw [secondDeriv_s3ScaleMixturePdf y h, abs_div, abs_of_pos hp_pos']
    have hnum : |(-3 / 2 - (1 / 2) * h * y + (3 / 4) * h ^ 2 +
          (-(1 / 2) * h + (1 - (1 / 4) * h ^ 2) * (y - h)) * (y - h)) * φ₁ + (1 / 2) * φ₂| ≤
        7 * A ^ 2 * φ₁ + (1 / 2) * φ₂ := by
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_pos hφ₁_pos]; gcongr
      · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_pos hφ₂_pos]
    have h1 : 7 * A ^ 2 * φ₁ ≤ 10 * A ^ 2 * pHy := by
      calc 7 * A ^ 2 * φ₁ = (7 * φ₁) * A ^ 2 := by ring
        _ ≤ (10 * pHy) * A ^ 2 := mul_le_mul_of_nonneg_right
            (by linarith [hp_ge_one, hφ₁_pos.le]) (sq_nonneg A)
        _ = 10 * A ^ 2 * pHy := by ring
    have hφ₂_le : φ₂ ≤ E * φ₁ := (div_le_iff₀ hφ₁_pos).mp hR_le_E
    have h2 : (1 / 2 : ℝ) * φ₂ ≤ E * pHy := by
      calc (1 / 2 : ℝ) * φ₂ ≤ (1 / 2 : ℝ) * (E * φ₁) := by linarith
        _ = E * ((1 / 2 : ℝ) * φ₁) := by ring
        _ ≤ E * pHy := mul_le_mul_of_nonneg_left
            (by linarith [hp_ge_one, hφ₁_pos.le]) (by positivity)
    exact (div_le_iff₀ hp_pos').mpr (hnum.trans (by linarith))
  have hu₃ : |iteratedDeriv 3 (fun t ↦ s3ScaleMixturePdf t y) h / pHy| ≤ 18 * A ^ 3 := by
    rw [thirdDeriv_s3ScaleMixturePdf y h, abs_div, abs_of_pos hp_pos', abs_mul, abs_of_pos hφ₁_pos]
    have hhy2 : |-(1 / 2) * y + (3 / 2) * h| ≤ (3 / 2) * A := by
      have h1 : |-(1 / 2) * y + (3 / 2) * h| ≤ (1 / 2) * |y| + (3 / 2) * |h| := by
        simpa [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
          abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
          using abs_add_le (-(1 / 2) * y) ((3 / 2) * h)
      dsimp [A]; linarith
    have hm1 : |(-3 / 2 - (1 / 2) * h * y + (3 / 4) * h ^ 2) * (y - h)| ≤ (9 / 4) * A ^ 2 := by
      rw [abs_mul]; exact (mul_le_mul hlin hyh (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have hm2 : |(-3 / 2 - (1 / 2) * h * y + (3 / 4) * h ^ 2 +
          (-(1 / 2) * h + (1 - (1 / 4) * h ^ 2) * (y - h)) * (y - h)) * (y - h)| ≤ 7 * A ^ 3 := by
      rw [abs_mul]; exact (mul_le_mul hQ₂ hyh (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have hQ₃ : |(-(1 / 2) * y + (3 / 2) * h +
          (-3 / 2 - (1 / 2) * h * y + (3 / 4) * h ^ 2) * (y - h) -
          (-(1 / 2) * h + (1 - (1 / 4) * h ^ 2) * (y - h))) +
          (-3 / 2 - (1 / 2) * h * y + (3 / 4) * h ^ 2 +
            (-(1 / 2) * h + (1 - (1 / 4) * h ^ 2) * (y - h)) * (y - h)) * (y - h)| ≤
        13 * A ^ 3 := by
      let T₁ := -(1 / 2) * y + (3 / 2) * h +
        (-3 / 2 - (1 / 2) * h * y + (3 / 4) * h ^ 2) * (y - h) -
        (-(1 / 2) * h + (1 - (1 / 4) * h ^ 2) * (y - h))
      let T₂ := (-3 / 2 - (1 / 2) * h * y + (3 / 4) * h ^ 2 +
        (-(1 / 2) * h + (1 - (1 / 4) * h ^ 2) * (y - h)) * (y - h)) * (y - h)
      have ht1 := abs_add_le T₁ T₂
      have ht2 := abs_sub (-(1 / 2) * y + (3 / 2) * h +
        (-3 / 2 - (1 / 2) * h * y + (3 / 4) * h ^ 2) * (y - h))
        (-(1 / 2) * h + (1 - (1 / 4) * h ^ 2) * (y - h))
      have ht3 := abs_add_le (-(1 / 2) * y + (3 / 2) * h)
        ((-3 / 2 - (1 / 2) * h * y + (3 / 4) * h ^ 2) * (y - h))
      have hA12 : A ≤ A ^ 2 := le_self_pow₀ hA_ge (by norm_num)
      have hA23 : A ^ 2 ≤ A ^ 3 := pow_le_pow_right₀ hA_ge (by norm_num)
      dsimp only [T₁, T₂] at ht1
      linarith
    have hmul : 13 * A ^ 3 * φ₁ ≤ 18 * A ^ 3 * pHy := by
      calc 13 * A ^ 3 * φ₁ = (13 * φ₁) * A ^ 3 := by ring
        _ ≤ (18 * pHy) * A ^ 3 :=
            mul_le_mul_of_nonneg_right (by linarith [hp_ge_one, hφ₁_pos.le]) (by positivity)
        _ = 18 * A ^ 3 * pHy := by ring
    exact (div_le_iff₀ hp_pos').mpr ((mul_le_mul_of_nonneg_right hQ₃ hφ₁_pos.le).trans hmul)
  set D₁ := deriv (fun t ↦ s3ScaleMixturePdf t y) h / pHy
  set D₂ := iteratedDeriv 2 (fun t ↦ s3ScaleMixturePdf t y) h / pHy
  set D₃ := iteratedDeriv 3 (fun t ↦ s3ScaleMixturePdf t y) h / pHy
  set u₁ := |D₁|
  set u₂ := |D₂|
  set u₃ := |D₃|
  have htri : |D₃ - 3 * D₁ * D₂ + 2 * D₁ ^ 3| ≤ u₃ + 3 * u₁ * u₂ + 2 * u₁ ^ 3 := by
    have h1 := abs_add_le (D₃ - 3 * D₁ * D₂) (2 * D₁ ^ 3)
    have h2 := abs_sub D₃ (3 * D₁ * D₂)
    have h3 : |3 * D₁ * D₂| = 3 * u₁ * u₂ := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    have h4 : |2 * D₁ ^ 3| = 2 * u₁ ^ 3 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_pow]
    linarith
  exact htri.trans
    (s3_log_thirdDeriv_algebra hE_ge_one (abs_nonneg _) (abs_nonneg _) hu₁ hu₂ hu₃ le_rfl)

/-- **Sharpness counterexample for the omitted $L^2$ second-log-derivative hypothesis
(`S3 Appendix`)**: `s3ScaleMixturePdf` on $h \in (-1, 1)$ and $y \in \mathbb{R}$ (with
Lebesgue measure `volume`) satisfies `(R1)` ($C^3$ smoothness, strict positivity, unit integral),
`(R2)` (integrable dominating envelopes for $\partial_h p$ and $\partial_h^2 p$ together with a
uniform third log-derivative envelope $H$ integrable against $p(0, \cdot)$), and `(R3)` at
$\tilde{h} = 0$ ($\int (\partial_h \log p(0, y))^2 p(0, y)\,dy = 1 > 0$ and
$\int (\partial_h \log p(0, y))^4 p(0, y)\,dy = 3$), yet
$\int (\partial_h^2 \log p(0, y))^2 p(0, y)\,dy$ is not Lebesgue-integrable. -/
theorem s3_secondDeriv_log_not_memLp_two_counterexample :
    (∀ h ∈ Ioo (-1 : ℝ) 1, Measurable (s3ScaleMixturePdf h)) ∧
    (∀ y, ContDiffOn ℝ 3 (fun h ↦ s3ScaleMixturePdf h y) (Ioo (-1 : ℝ) 1)) ∧
    (∀ h ∈ Ioo (-1 : ℝ) 1, ∀ y, 0 < s3ScaleMixturePdf h y) ∧
    (∀ h ∈ Ioo (-1 : ℝ) 1, ∫ y, s3ScaleMixturePdf h y ∂volume = 1) ∧
    (∃ fDom gDom H : ℝ → ℝ, Integrable fDom volume ∧ Integrable gDom volume ∧
      Measurable H ∧ Integrable (fun y ↦ H y * s3ScaleMixturePdf 0 y) volume ∧
      (∀ h ∈ Ioo (-1 : ℝ) 1, ∀ y, |deriv (fun t ↦ s3ScaleMixturePdf t y) h| ≤ fDom y) ∧
      (∀ h ∈ Ioo (-1 : ℝ) 1, ∀ y, |iteratedDeriv 2 (fun t ↦ s3ScaleMixturePdf t y) h| ≤ gDom y) ∧
      (∀ h ∈ Ioo (-1 : ℝ) 1, ∀ y,
        |iteratedDeriv 3 (fun t ↦ Real.log (s3ScaleMixturePdf t y)) h| ≤ H y)) ∧
    (∫ y, (deriv (fun t ↦ Real.log (s3ScaleMixturePdf t y)) 0) ^ 2 *
      s3ScaleMixturePdf 0 y ∂volume = 1) ∧
    (∫ y, (deriv (fun t ↦ Real.log (s3ScaleMixturePdf t y)) 0) ^ 4 *
      s3ScaleMixturePdf 0 y ∂volume = 3) ∧
    ¬ Integrable (fun y ↦ (iteratedDeriv 2 (fun t ↦ Real.log (s3ScaleMixturePdf t y)) 0) ^ 2 *
      s3ScaleMixturePdf 0 y) volume := by
  have hp_pos : ∀ h ∈ Ioo (-1 : ℝ) 1, ∀ y, 0 < s3ScaleMixturePdf h y := fun h hh y ↦ by
    rw [s3ScaleMixturePdf_apply]
    have hh2 : h ^ 2 < 1 := by nlinarith [hh.1, hh.2]
    nlinarith [sq_nonneg h, gaussianPDFReal_pos h 1 y one_ne_zero,
      gaussianPDFReal_pos 0 2 y (by norm_num)]
  have hp_meas : ∀ h ∈ Ioo (-1 : ℝ) 1, Measurable (s3ScaleMixturePdf h) := fun h _ ↦
    ((measurable_gaussianPDFReal h 1).const_mul _).add
      ((measurable_gaussianPDFReal 0 2).const_mul _)
  have hp_smooth : ∀ y, ContDiffOn ℝ 3 (fun h ↦ s3ScaleMixturePdf h y) (Ioo (-1 : ℝ) 1) :=
    fun y ↦ (by unfold s3ScaleMixturePdf gaussianPDFReal; fun_prop :
      ContDiff ℝ 3 (fun h ↦ s3ScaleMixturePdf h y)).contDiffOn
  have hp_int_one : ∀ h ∈ Ioo (-1 : ℝ) 1, ∫ y, s3ScaleMixturePdf h y ∂volume = 1 := fun h _ ↦ by
    have hi₁ := Integrable.of_integral_ne_zero
      (by rw [integral_gaussianPDFReal_eq_one h one_ne_zero]; exact one_ne_zero)
    have hi₂ := Integrable.of_integral_ne_zero
      (by rw [integral_gaussianPDFReal_eq_one 0 (by norm_num : (2 : ℝ≥0) ≠ 0)]; exact one_ne_zero)
    simp_rw [s3ScaleMixturePdf_apply]
    rw [integral_add (hi₁.const_mul _) (hi₂.const_mul _), integral_const_mul, integral_const_mul,
      integral_gaussianPDFReal_eq_one h one_ne_zero,
      integral_gaussianPDFReal_eq_one 0 (by norm_num)]
    ring
  let gDom : ℝ → ℝ :=
    fun y ↦ (3 * √2 * Real.exp (1 / 2) * y ^ 2 + (7 * √2 * Real.exp (1 / 2) + 1)) *
      gaussianPDFReal 0 2 y
  have hgDom_int : Integrable gDom volume := integrable_quad_mul_gaussianPDFReal_two _ _
  have hfDom_le : ∀ h ∈ Ioo (-1 : ℝ) 1, ∀ y,
      |deriv (fun t ↦ s3ScaleMixturePdf t y) h| ≤ gDom y := fun h hh y ↦ by
    rw [(hasDerivAt_s3ScaleMixturePdf y h).deriv]
    have hpoly : |y| + 3 / 2 ≤ 3 * y ^ 2 + 7 := by nlinarith [sq_abs y, sq_nonneg (|y| - 1)]
    have h₁ : |(-(1 / 2) * h + (1 - (1 / 4) * h ^ 2) * (y - h)) * gaussianPDFReal h 1 y| ≤
        (3 * y ^ 2 + 7) * (√2 * Real.exp (1 / 2) * gaussianPDFReal 0 2 y) := by
      rw [abs_mul, abs_of_pos (gaussianPDFReal_pos h 1 y one_ne_zero)]
      exact mul_le_mul ((s3_Q₁_abs_le hh y).trans hpoly)
        (gaussianPDFReal_one_le_two_of_mem_Ioo hh y)
        (gaussianPDFReal_pos h 1 y one_ne_zero).le (by positivity)
    have h₂ : |(1 / 2) * h * gaussianPDFReal 0 2 y| ≤ gaussianPDFReal 0 2 y := by
      have hh_abs : |h| ≤ 1 := abs_le.mpr ⟨hh.1.le, hh.2.le⟩
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
        abs_of_pos (gaussianPDFReal_pos 0 2 y (by norm_num))]
      nlinarith [gaussianPDFReal_pos 0 2 y (by norm_num)]
    exact (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by dsimp [gDom]; ring))
  have hgDom_le : ∀ h ∈ Ioo (-1 : ℝ) 1, ∀ y,
      |iteratedDeriv 2 (fun t ↦ s3ScaleMixturePdf t y) h| ≤ gDom y := fun h hh y ↦ by
    rw [secondDeriv_s3ScaleMixturePdf y h]
    have hh_abs : |h| ≤ 1 := abs_le.mpr ⟨hh.1.le, hh.2.le⟩
    have hyh : |y - h| ≤ |y| + 1 := (abs_sub y h).trans (by linarith)
    have hprod_abs : |(-(1 / 2) * h + (1 - (1 / 4) * h ^ 2) * (y - h)) * (y - h)| ≤
        (|y| + 3 / 2) * (|y| + 1) := by
      rw [abs_mul]; exact mul_le_mul (s3_Q₁_abs_le hh y) hyh (abs_nonneg _) (by positivity)
    have hcoef : |-3 / 2 - (1 / 2) * h * y + (3 / 4) * h ^ 2 +
        (-(1 / 2) * h + (1 - (1 / 4) * h ^ 2) * (y - h)) * (y - h)| ≤ 3 * y ^ 2 + 7 := by
      have htri := (abs_add_le _ _).trans (add_le_add (s3_Qlin_abs_le hh y) hprod_abs)
      nlinarith [sq_abs y, sq_nonneg (|y| - 3 / 2)]
    have h₁ : |(-3 / 2 - (1 / 2) * h * y + (3 / 4) * h ^ 2 +
          (-(1 / 2) * h + (1 - (1 / 4) * h ^ 2) * (y - h)) * (y - h)) *
          gaussianPDFReal h 1 y| ≤
        (3 * y ^ 2 + 7) * (√2 * Real.exp (1 / 2) * gaussianPDFReal 0 2 y) := by
      rw [abs_mul, abs_of_pos (gaussianPDFReal_pos h 1 y one_ne_zero)]
      exact mul_le_mul hcoef (gaussianPDFReal_one_le_two_of_mem_Ioo hh y)
        (gaussianPDFReal_pos h 1 y one_ne_zero).le (by positivity)
    have h₂ : |(1 / 2 : ℝ) * gaussianPDFReal 0 2 y| ≤ gaussianPDFReal 0 2 y := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
        abs_of_pos (gaussianPDFReal_pos 0 2 y (by norm_num))]
      linarith [gaussianPDFReal_pos 0 2 y (by norm_num)]
    exact (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by dsimp [gDom]; ring))
  have hlog_deriv : ∀ h ∈ Ioo (-1 : ℝ) 1, ∀ y,
      HasDerivAt (fun t ↦ Real.log (s3ScaleMixturePdf t y))
        (deriv (fun t ↦ s3ScaleMixturePdf t y) h / s3ScaleMixturePdf h y) h := fun h hh y ↦ by
    have hd := (hasDerivAt_s3ScaleMixturePdf y h).log (hp_pos h hh y).ne'
    rwa [← (hasDerivAt_s3ScaleMixturePdf y h).deriv] at hd
  have hscore_zero : ∀ y, deriv (fun t ↦ Real.log (s3ScaleMixturePdf t y)) 0 = y := fun y ↦ by
    rw [(hlog_deriv 0 ⟨by norm_num, by norm_num⟩ y).deriv,
      (hasDerivAt_s3ScaleMixturePdf y 0).deriv, s3ScaleMixturePdf_apply]
    have hg₁ := (gaussianPDFReal_pos 0 1 y one_ne_zero).ne'; field_simp [hg₁]; ring
  have hp_zero : ∀ y, s3ScaleMixturePdf 0 y = gaussianPDFReal 0 1 y :=
    fun y ↦ by simp [s3ScaleMixturePdf_apply]
  have hscore_sq_one : ∫ y, (deriv (fun t ↦ Real.log (s3ScaleMixturePdf t y)) 0) ^ 2 *
      s3ScaleMixturePdf 0 y ∂volume = 1 := by
    simp_rw [hscore_zero, hp_zero]
    rw [integral_mul_gaussianPDFReal one_ne_zero (fun y ↦ y ^ 2),
      TauCeti.Probability.integral_sq_gaussianReal 0 1]; norm_num
  have hscore_four_three : ∫ y, (deriv (fun t ↦ Real.log (s3ScaleMixturePdf t y)) 0) ^ 4 *
      s3ScaleMixturePdf 0 y ∂volume = 3 := by
    simp_rw [hscore_zero, hp_zero]
    rw [integral_mul_gaussianPDFReal one_ne_zero (fun y ↦ y ^ 4),
      show (fun y : ℝ ↦ y ^ 4) = fun y ↦ (y - 0) ^ 4 from funext fun y ↦ by ring,
      TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 1]; norm_num
  have hd2log_zero : ∀ y, iteratedDeriv 2 (fun t ↦ Real.log (s3ScaleMixturePdf t y)) 0 =
      -3 / 2 + gaussianPDFReal 0 2 y / (2 * gaussianPDFReal 0 1 y) := fun y ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    change deriv (fun t ↦ deriv (fun u ↦ Real.log (s3ScaleMixturePdf u y)) t) 0 = _
    have hev : (fun t ↦ deriv (fun u ↦ Real.log (s3ScaleMixturePdf u y)) t) =ᶠ[𝓝 0]
        fun t ↦ deriv (fun u ↦ s3ScaleMixturePdf u y) t / s3ScaleMixturePdf t y :=
      eventually_of_mem (isOpen_Ioo.mem_nhds (⟨by norm_num, by norm_num⟩ : (0 : ℝ) ∈ Ioo (-1) 1))
        fun t ht ↦ (hlog_deriv t ht y).deriv
    rw [hev.deriv_eq]
    have hd_num : HasDerivAt (fun t ↦ deriv (fun u ↦ s3ScaleMixturePdf u y) t)
        (iteratedDeriv 2 (fun u ↦ s3ScaleMixturePdf u y) 0) 0 := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact (((hp_smooth y).deriv_of_isOpen isOpen_Ioo (m := (2 : ℕ∞)) (by norm_num)).contDiffAt
        (isOpen_Ioo.mem_nhds ⟨by norm_num, by norm_num⟩)).differentiableAt
        (by norm_num) |>.hasDerivAt
    have hd_den : HasDerivAt (fun t ↦ s3ScaleMixturePdf t y)
        (deriv (fun u ↦ s3ScaleMixturePdf u y) 0) 0 :=
      (hasDerivAt_s3ScaleMixturePdf y 0).congr_deriv (hasDerivAt_s3ScaleMixturePdf y 0).deriv.symm
    have hg₁ := (gaussianPDFReal_pos 0 1 y one_ne_zero).ne'
    have hdiv : HasDerivAt
        (fun t ↦ deriv (fun u ↦ s3ScaleMixturePdf u y) t / s3ScaleMixturePdf t y) _ 0 :=
      (hd_num.div hd_den (by rw [hp_zero]; exact hg₁)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    rw [hdiv.deriv, secondDeriv_s3ScaleMixturePdf y 0,
      (hasDerivAt_s3ScaleMixturePdf y 0).deriv, hp_zero]
    field_simp [hg₁]; ring
  have hnot_int : ¬ Integrable (fun y ↦
      (iteratedDeriv 2 (fun t ↦ Real.log (s3ScaleMixturePdf t y)) 0) ^ 2 *
        s3ScaleMixturePdf 0 y) volume := by
    intro hint
    let c₀ : ℝ := (4 * π)⁻¹ / (4 * (√(2 * π))⁻¹)
    have hc₀_pos : 0 < c₀ := by positivity
    have hident : ∀ y, (iteratedDeriv 2 (fun t ↦ Real.log (s3ScaleMixturePdf t y)) 0) ^ 2 *
        s3ScaleMixturePdf 0 y -
        ((9 / 4) * gaussianPDFReal 0 1 y - (3 / 2) * gaussianPDFReal 0 2 y) = c₀ := fun y ↦ by
      rw [hd2log_zero y, hp_zero y]
      have hg₁ := (gaussianPDFReal_pos 0 1 y one_ne_zero).ne'
      have hratio : gaussianPDFReal 0 2 y ^ 2 / (4 * gaussianPDFReal 0 1 y) = c₀ := by
        rw [gaussianPDFReal, gaussianPDFReal, NNReal.coe_one, NNReal.coe_ofNat, sub_zero]
        simp_rw [mul_one]
        rw [mul_pow, inv_pow, Real.sq_sqrt (by positivity),
          show Real.exp (-(y ^ 2) / (2 * 2)) ^ 2 = Real.exp (-(y ^ 2) / 2) by
            rw [sq, ← Real.exp_add]; congr 1; ring]
        dsimp [c₀]; field_simp [(Real.exp_pos _).ne', Real.pi_ne_zero,
          (Real.sqrt_pos.mpr Real.two_pi_pos).ne']; ring
      calc (-3 / 2 + gaussianPDFReal 0 2 y / (2 * gaussianPDFReal 0 1 y)) ^ 2 *
              gaussianPDFReal 0 1 y -
            (9 / 4 * gaussianPDFReal 0 1 y - 3 / 2 * gaussianPDFReal 0 2 y)
          = gaussianPDFReal 0 2 y ^ 2 / (4 * gaussianPDFReal 0 1 y) := by field_simp [hg₁]; ring
        _ = c₀ := hratio
    have hi₁ := Integrable.of_integral_ne_zero
      (by rw [integral_gaussianPDFReal_eq_one 0 one_ne_zero]; exact one_ne_zero)
    have hi₂ := Integrable.of_integral_ne_zero
      (by rw [integral_gaussianPDFReal_eq_one 0 (by norm_num : (2 : ℝ≥0) ≠ 0)]; exact one_ne_zero)
    have hfin : IsFiniteMeasure (volume : Measure ℝ) := (integrable_const_iff_isFiniteMeasure
      hc₀_pos.ne').mp ((hint.sub ((hi₁.const_mul (9 / 4)).sub (hi₂.const_mul (3 / 2)))).congr
        (Eventually.of_forall hident))
    let M : ℝ := (volume : Measure ℝ).real Set.univ
    have hM_nn : 0 ≤ M := measureReal_nonneg
    have hle : (volume : Measure ℝ).real (Icc 0 (M + 1)) ≤ M := measureReal_mono (Set.subset_univ _)
    rw [Measure.real_def, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal (by linarith)] at hle
    linarith
  exact ⟨hp_meas, hp_smooth, hp_pos, hp_int_one, ⟨gDom, gDom, s3HDom, hgDom_int, hgDom_int,
    by unfold s3HDom; fun_prop, integrable_s3HDom_mul, hfDom_le, hgDom_le,
    fun h hh y ↦ abs_thirdDeriv_log_s3ScaleMixturePdf_le hp_pos hp_smooth hh y⟩,
    hscore_sq_one, hscore_four_three, hnot_int⟩

private lemma not_tendstoInDistribution_nonneg_gaussianReal
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Z : (n : ℕ) → Ω n → ℝ} (hZ_nn : ∀ n ω, 0 ≤ Z n ω)
    {v : ℝ≥0} (hv : v ≠ 0) :
    ¬ TendstoInDistribution Z atTop (fun x : ℝ ↦ x) P (gaussianReal 0 v) := by
  intro hdist
  let gFun : ℝ → ℝ := fun x ↦ max 0 (min 1 (-x))
  have hg_bounds : ∀ x, 0 ≤ gFun x ∧ gFun x ≤ 1 := fun x ↦
    ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 _)⟩
  let gBcf : BoundedContinuousFunction ℝ ℝ := BoundedContinuousFunction.mkOfBound
    ⟨gFun, continuous_const.max (continuous_const.min continuous_id.neg)⟩ 1 fun x y ↦ by
      dsimp only [ContinuousMap.coe_mk]; rw [Real.dist_eq]
      exact abs_le.mpr ⟨by linarith [(hg_bounds x).1, (hg_bounds y).2],
        by linarith [(hg_bounds x).2, (hg_bounds y).1]⟩
  have hconv := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hdist.tendsto) gBcf
  dsimp only [ProbabilityMeasure.coe_mk] at hconv; rw [Measure.map_id'] at hconv
  have hzero_seq : ∀ n, ∫ x, gBcf x ∂((P n).map (Z n)) = 0 := fun n ↦ by
    rw [integral_map (hdist.forall_aemeasurable n) gBcf.continuous.aestronglyMeasurable]
    have h0 : ∀ ω, gBcf (Z n ω) = 0 := fun ω ↦
      max_eq_left ((min_le_right 1 (-Z n ω)).trans (neg_nonpos.mpr (hZ_nn n ω)))
    simp_rw [h0]; exact integral_zero _ _
  have hlim_zero : ∫ x, gFun x * gaussianPDFReal 0 v x ∂volume = 0 := by
    rw [integral_mul_gaussianPDFReal hv gFun]
    exact tendsto_nhds_unique (hconv.congr fun n ↦ hzero_seq n) tendsto_const_nhds
  let c₁ : ℝ := gaussianPDFReal 0 v (-2)
  have hc₁_pos : 0 < c₁ := gaussianPDFReal_pos 0 v (-2) hv
  have hind_int : Integrable ((Icc (-2 : ℝ) (-1)).indicator (fun _ ↦ c₁)) volume :=
    (integrableOn_const (hs := Real.volume_Icc ▸ ENNReal.ofReal_ne_top)).integrable_indicator
      measurableSet_Icc
  have hg_int : Integrable (fun x ↦ gFun x * gaussianPDFReal 0 v x) volume :=
    integrable_mul_gaussianPDFReal hv (gBcf.integrable (μ := gaussianReal 0 v))
  have hpt : ∀ x, (Icc (-2 : ℝ) (-1)).indicator (fun _ ↦ c₁) x ≤
      gFun x * gaussianPDFReal 0 v x := fun x ↦ by
    by_cases hx : x ∈ Icc (-2 : ℝ) (-1)
    · rw [Set.indicator_of_mem hx, show gFun x = 1 from by
        dsimp [gFun]; rw [min_eq_left (by linarith [hx.2]), max_eq_right zero_le_one], one_mul]
      dsimp [c₁]; rw [gaussianPDFReal, gaussianPDFReal, sub_zero, sub_zero]
      have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
      have hsq : x ^ 2 ≤ (-2 : ℝ) ^ 2 := by nlinarith [hx.1, hx.2]
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith) (by positivity)))
        (by positivity)
    · rw [Set.indicator_of_notMem hx]
      exact mul_nonneg (hg_bounds x).1 (gaussianPDFReal_pos 0 v x hv).le
  have hmono := integral_mono hind_int hg_int hpt
  rw [hlim_zero, integral_indicator_const _ measurableSet_Icc, Measure.real_def,
    Real.volume_Icc, show (-1 : ℝ) - -2 = 1 by ring, ENNReal.ofReal_one, ENNReal.toReal_one,
    one_smul] at hmono
  linarith

/-- **Sharpness counterexample for the unsigned error and omitted $\sqrt{n}\,\varepsilon(m_n) \to 0$
rate (`S3 Appendix`)**:
1. For *any* estimator sequence $\hat{h}_n$ and any $v \ne 0$, the unsigned rescaled error
   $\sqrt{n}|\hat{h}_n - \tilde{h}|$ cannot converge in distribution to $\mathcal{N}(0, v)$.
2. For the Gaussian location model $p_j(h, y) = \varphi(y - h)$ with true observation density
   $p_j^{\mathrm{true}}(y) = \varphi(y - (j + 1)^{-1/2})$ ($\varepsilon_j = (j + 1)^{-1/2} \to 0$)
   and $m_n = n$, all consistency hypotheses hold so $\hat{h}_{n,j} \xrightarrow{P} 0$, yet
   $\sqrt{n}\,\varepsilon(m_n) \to 1 \ne 0$ and $\sqrt{n}(\hat{h}_{n,n} - 0)$ does not converge in
   distribution to $\mathcal{N}(0, 1)$. -/
theorem s3_asymptotic_normality_abs_and_rate_counterexample :
    (∀ {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)]
      (P : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
      (hHat : (n : ℕ) → Ω n → ℝ) (hTrue : ℝ) {v : ℝ≥0}, v ≠ 0 →
      ¬ TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) * |hHat n ω - hTrue|)
          atTop (fun x : ℝ ↦ x) P (gaussianReal 0 v)) ∧
    (let pTrue : ℕ → ℝ → ℝ := fun j y ↦ gaussianPDFReal ((√(j + 1 : ℝ))⁻¹) 1 y
     let P₂ : (n j : ℕ) → Measure (Fin n → ℝ) :=
       fun n j ↦ Measure.pi (fun _ : Fin n ↦ gaussianReal ((√(j + 1 : ℝ))⁻¹) 1)
     let hHat₂ : (n j : ℕ) → (Fin n → ℝ) → ℝ := fun n _ ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, ω i
     let P : (n : ℕ) → Measure (Fin n → ℝ) := fun n ↦ P₂ n n
     let hHat : (n : ℕ) → (Fin n → ℝ) → ℝ := fun n ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, ω i
     let ε : ℕ → ℝ := fun j ↦ (√(j + 1 : ℝ))⁻¹
     Tendsto ε atTop (𝓝 0) ∧
     (∀ j, densityHellingerDist volume (pTrue j) (gaussianPDFReal 0 1) ≤ ε j) ∧
     (∀ {η : ℝ}, 0 < η →
       Tendsto (fun nm : ℕ × ℕ ↦ (P₂ nm.1 nm.2).real {ω | η ≤ |hHat₂ nm.1 nm.2 ω|})
         (atTop ×ˢ atTop) (𝓝 0)) ∧
     ¬ Tendsto (fun n : ℕ ↦ √(n : ℝ) * ε n) atTop (𝓝 0) ∧
     ¬ TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) * hHat n ω)
         atTop (fun x : ℝ ↦ x) P (gaussianReal 0 1)) := by
  refine ⟨fun P _ hHat hTrue v hv ↦ not_tendstoInDistribution_nonneg_gaussianReal
    (fun n ω ↦ mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)) hv, ?_⟩
  intro pTrue P₂ hHat₂ P hHat ε
  have hε_bounds : ∀ j : ℕ, 0 ≤ ε j ∧ ε j ≤ 1 := fun j ↦
    ⟨by dsimp [ε]; positivity,
     inv_le_one_of_one_le₀ (Real.sqrt_one.symm.trans_le
       (Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) j])))⟩
  have hε_lim : Tendsto ε atTop (𝓝 0) := tendsto_inv_atTop_zero.comp
    (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  have hHell : ∀ j, densityHellingerDist volume (pTrue j) (gaussianPDFReal 0 1) ≤ ε j :=
    fun j ↦ densityHellingerDist_gaussian_le (hε_bounds j).1
  have hcons : ∀ {η : ℝ}, 0 < η →
      Tendsto (fun nm : ℕ × ℕ ↦ (P₂ nm.1 nm.2).real {ω | η ≤ |hHat₂ nm.1 nm.2 ω|})
        (atTop ×ˢ atTop) (𝓝 0) := fun {η} hη ↦ by
    let Z : (n j : ℕ) → Fin n → (Fin n → ℝ) → ℝ := fun _ j i ω ↦ ω i - ε j
    have hid : ∀ n j (i : Fin n), MemLp (fun ω : Fin n → ℝ ↦ ω i) 2 (P₂ n j) := fun n j i ↦
      (memLp_id_gaussianReal' (μ := ε j) (v := 1) 2 ENNReal.ofNat_ne_top).comp_measurePreserving
        (measurePreserving_eval (fun _ : Fin n ↦ gaussianReal (ε j) 1) i)
    have hZ_indep : ∀ n j, iIndepFun (Z n j) (P₂ n j) := fun n j ↦
      (iIndepFun_pi fun _ ↦ aemeasurable_id).comp
        (fun _ y ↦ y - ε j) (fun _ ↦ measurable_id.sub_const _)
    have hZ_lp : ∀ n j i, MemLp (Z n j i) 2 (P₂ n j) := fun n j i ↦ (hid n j i).sub (memLp_const _)
    have hZ_var : ∀ n j i, Var[Z n j i; P₂ n j] ≤ 1 := fun n j i ↦ by
      dsimp [Z]; rw [variance_sub_const (measurable_pi_apply i).aestronglyMeasurable,
        ← variance_id_map (measurable_pi_apply i).aemeasurable,
        (measurePreserving_eval (fun _ : Fin n ↦ gaussianReal (ε j) 1) i).map_eq,
        variance_id_gaussianReal]; norm_num
    have hZ_mean : ∀ n j i, |∫ ω, Z n j i ω ∂(P₂ n j)| ≤ 0 * ε j := fun n j i ↦ by
      dsimp [Z]
      have hint_eval : ∫ ω : Fin n → ℝ, ω i ∂(P₂ n j) = ε j := by
        have hm := (integral_map (μ := P₂ n j) (measurable_pi_apply i).aemeasurable
          measurable_id.aestronglyMeasurable).symm
        dsimp only [id_eq] at hm
        rw [hm, (measurePreserving_eval (fun _ : Fin n ↦ gaussianReal (ε j) 1) i).map_eq,
          integral_id_gaussianReal]
      rw [integral_sub ((hid n j i).integrable one_le_two) (integrable_const _), integral_const,
        probReal_univ, one_smul, hint_eval, sub_self, abs_zero, zero_mul]
    have h_avg := tendsto_measureReal_abs_avg_ge_of_moment_bound
      hZ_indep hZ_lp hZ_var hZ_mean hε_lim (half_pos hη)
    have h_ev : ∀ᶠ nm : ℕ × ℕ in atTop ×ˢ atTop,
        (P₂ nm.1 nm.2).real {ω | η ≤ |hHat₂ nm.1 nm.2 ω|} ≤
        (P₂ nm.1 nm.2).real {ω | η / 2 ≤ |(nm.1 : ℝ)⁻¹ * ∑ i : Fin nm.1, Z nm.1 nm.2 i ω|} := by
      filter_upwards [tendsto_fst (eventually_ge_atTop 1),
        (Metric.tendsto_nhds.mp (hε_lim.comp tendsto_snd) (η / 2) (half_pos hη)).mono
          fun nm (h : dist (ε nm.2) 0 < η / 2) ↦
            (by rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hε_bounds nm.2).1] at h :
              ε nm.2 < η / 2).le] with ⟨n, j⟩ hn1 hj_le
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
      refine measureReal_mono fun ω hω ↦ ?_
      simp only [Set.mem_ofPred_eq] at hω ⊢
      have hid_sum : (n : ℝ)⁻¹ * ∑ i : Fin n, Z n j i ω = hHat₂ n j ω - ε j := by
        simp only [Z, hHat₂, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
          nsmul_eq_mul]; field_simp [hn_pos.ne']
      have htri : |hHat₂ n j ω| - |ε j| ≤ |hHat₂ n j ω - ε j| := abs_sub_abs_le_abs_sub _ _
      rw [hid_sum]; rw [abs_of_nonneg (hε_bounds j).1] at htri; linarith
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) h_ev h_avg
  have hrate_lim : Tendsto (fun n : ℕ ↦ √(n : ℝ) * ε n) atTop (𝓝 1) := by
    have h_inv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hsqrt_lim : Tendsto (fun n : ℕ ↦ √((1 : ℝ) - ((n : ℝ) + 1)⁻¹)) atTop (𝓝 1) := by
      simpa only [sub_zero, Real.sqrt_one] using
        ((tendsto_const_nhds (x := (1 : ℝ))).sub h_inv).sqrt
    refine hsqrt_lim.congr fun n ↦ ?_
    have hden_pos : (0 : ℝ) < n + 1 := by positivity
    rw [show (1 : ℝ) - ((n : ℝ) + 1)⁻¹ = (n : ℝ) / (n + 1 : ℝ) by field_simp [hden_pos.ne']; ring,
      Real.sqrt_div (Nat.cast_nonneg n)]
    dsimp [ε]; ring
  have hnot_rate : ¬ Tendsto (fun n : ℕ ↦ √(n : ℝ) * ε n) atTop (𝓝 0) := fun h0 ↦
    one_ne_zero (tendsto_nhds_unique hrate_lim h0)
  have hnot_clt : ¬ TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) * hHat n ω)
      atTop (fun x : ℝ ↦ x) P (gaussianReal 0 1) := by
    intro hclt
    have hmap_law : ∀ n : ℕ, 1 ≤ n →
        (P n).map (fun ω ↦ √(n : ℝ) * hHat n ω) = gaussianReal (√(n : ℝ) * ε n) 1 :=
      fun n hn1 ↦ by
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
        have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
        have hfn : (fun ω : Fin n → ℝ ↦ √(n : ℝ) * hHat n ω) =
            fun ω ↦ (√(n : ℝ))⁻¹ * ∑ i : Fin n, ω i := funext fun ω ↦ by
          dsimp [hHat]; field_simp [hn_pos.ne', hsqrt_pos.ne']; rw [Real.sq_sqrt hn_pos.le]
        rw [hfn]
        refine Measure.ext_of_charFun (funext fun t ↦ ?_)
        rw [charFun_map_mul_comp
          (Finset.aemeasurable_fun_sum _ fun i _ ↦ (measurable_pi_apply i).aemeasurable),
          iIndepFun.charFun_map_fun_sum_eq_prod (fun i ↦ (measurable_pi_apply i).aemeasurable)
            (iIndepFun_pi fun _ ↦ aemeasurable_id), Finset.prod_apply]
        have hterm : ∀ i : Fin n,
            charFun ((P n).map (fun ω ↦ ω i)) ((√(n : ℝ))⁻¹ * t) =
              Complex.exp ((((√(n : ℝ))⁻¹ * t : ℝ) : ℂ) * ((ε n : ℝ) : ℂ) * Complex.I -
                (((1 : ℝ≥0) : ℝ) : ℂ) * (((√(n : ℝ))⁻¹ * t : ℝ) : ℂ) ^ 2 / 2) := fun i ↦ by
          rw [(measurePreserving_eval (fun _ : Fin n ↦ gaussianReal (ε n) 1) i).map_eq,
            charFun_gaussianReal]
        rw [Finset.prod_congr rfl fun i _ ↦ hterm i, Finset.prod_const, Finset.card_fin,
          ← Complex.exp_nat_mul, charFun_gaussianReal]
        congr 1
        have hsq : ((√(n : ℝ) : ℂ)) ^ 2 = (n : ℂ) := by norm_cast; exact Real.sq_sqrt hn_pos.le
        push_cast; field_simp [(Complex.ofReal_ne_zero.mpr hsqrt_pos.ne')]; rw [hsq]
    have hcf := Complex.continuous_im.continuousAt.tendsto.comp (hclt.tendsto_charFun 1)
    rw [Measure.map_id', charFun_gaussianReal] at hcf
    have him0 : (Complex.exp (((1 : ℝ) : ℂ) * ((0 : ℝ) : ℂ) * Complex.I -
        (((1 : ℝ≥0) : ℝ) : ℂ) * ((1 : ℝ) : ℂ) ^ 2 / 2)).im = 0 := by
      rw [show (((1 : ℝ) : ℂ) * ((0 : ℝ) : ℂ) * Complex.I -
        (((1 : ℝ≥0) : ℝ) : ℂ) * ((1 : ℝ) : ℂ) ^ 2 / 2) = ((-1 / 2 : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_exp, Complex.ofReal_im]
    rw [him0] at hcf
    have him_seq : ∀ᶠ n : ℕ in atTop,
        (Function.comp Complex.im
          (fun n ↦ charFun ((P n).map (fun ω ↦ √(n : ℝ) * hHat n ω)) 1)) n =
        Real.exp (-1 / 2) * Real.sin (√(n : ℝ) * ε n) := by
      filter_upwards [eventually_ge_atTop 1] with n hn1
      dsimp only [Function.comp_apply]
      rw [hmap_law n hn1, charFun_gaussianReal]
      set μn : ℝ := √(n : ℝ) * ε n
      rw [show (((1 : ℝ) : ℂ) * (μn : ℂ) * Complex.I -
        (((1 : ℝ≥0) : ℝ) : ℂ) * ((1 : ℝ) : ℂ) ^ 2 / 2) =
        ((-1 / 2 : ℝ) : ℂ) + (μn : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_mul_I,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp only [Complex.mul_im, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_zero, mul_one, zero_mul, zero_add, add_zero]
    have him_lim :=
      (Real.continuous_sin.continuousAt.tendsto.comp hrate_lim).const_mul (Real.exp (-1 / 2))
    have h_eq0 := tendsto_nhds_unique (him_lim.congr' (him_seq.mono fun _ h ↦ h.symm)) hcf
    have h_pos := mul_pos (Real.exp_pos (-1 / 2))
      (Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.two_le_pi]))
    linarith
  exact ⟨hε_lim, hHell, hcons, hnot_rate, hnot_clt⟩
end S3SharpnessCounterexamples
end Papers.arxiv_2206_02986
end
