module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hadi Hashemi, Beatriz Soret, M. Carmen
   Aguayo-Torres, "Analysis of the Outage Probability of Ground-Based Relaying for Satellite
   Systems", arXiv:2212.06712 (v1), https://arxiv.org/abs/2212.06712. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.Gamma.Basic
public import TauCeti.Probability.Distributions.Nakagami.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.MeasureTheory.Integral.Gamma
import Papers.arxiv_2212_06712.ChannelModels
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Fluctuating Two-Ray Ground-Link Fading Model (`arXiv:2212.06712v1`, Section II)

This module formalizes the Fluctuating Two-Ray (FTR) millimeter-wave relay-to-destination fading
channel from Section II of Hashemi, Soret, and Aguayo-Torres, *Analysis of the Outage Probability
of Ground-Based Relaying for Satellite Systems* (`arXiv:2212.06712v1`).

## Main declarations

* `FTRChannelParams`, `FTRChannelParams.K`, `FTRChannelParams.Δ`: FTR channel parameters
  `(m, V₁, V₂, σ)`, specular-to-diffuse power ratio `K`, and specular similarity `Δ`.
* `ftrSampleMeasure`, `ftrBasebandChannel`, `integral_normSq_ftrBasebandChannel`,
  `integral_sq_normSq_ftrBasebandChannel`: canonical 5-coordinate product probability space for
  `h_{FTR} = ζ V₁ e^{jφ₁} + ζ V₂ e^{jφ₂} + X + jY` (Eq. (6)) and exact first and second moments
  of `|h_{FTR}|²`.
* `ftrM`, `ftrNodePaper`, `ftrNodeApprox`, `ftrQuadratureIntegral`, `ftrWeight`,
  `ftrBetaWithNode`, `ftrAlphaWithNode`, `ftrSqPDFWithNodes`, `ftrSqPDFPaper`, `ftrSqPDFApprox`:
  closed-form Newton–Cotes finite Erlang-mixture expressions from Eq. (7).
* `sum_ftrWeight_eq_one`: exact partition-of-unity identity `∑_{i=1}^{2M} w_i = 1` for all `M ≥ 1`
  via Lagrange interpolation.
* `integral_ftrSqPDFWithNodes_eq_one`, `integral_ftrSqPDFApprox_eq_one`,
  `integral_ftrSqPDFPaper_eq_one`: unit total integral `∫_0^∞ f(x) dx = 1`.
* `ftrWeight_nonneg_of_le_four`, `ftrSqPDFApprox_nonneg_of_le_four`, `ftrApproxSqMeasure`,
  `isProbabilityMeasure_ftrApproxSqMeasure`: nonnegativity and probability-measure construction
  for `M ≤ 4`.
-/

@[expose] public section

noncomputable section

open Complex Finset MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Real

namespace Papers.arxiv_2212_06712

/-! ### Fluctuating Two-Ray (FTR) Channel Parameters (Eq. (6)) -/

/-- Parameter bundle for a Fluctuating Two-Ray (FTR) millimeter-wave channel
`h_{FTR} = ζ V₁ e^{jφ₁} + ζ V₂ e^{jφ₂} + X + jY` (Eq. (6) of `arXiv:2212.06712v1`):
Nakagami severity `m ≥ 1`, specular wave amplitudes `V₁, V₂ ≥ 0` not both zero, and diffuse
Gaussian standard deviation `σ > 0` (diffuse power `2σ²`). -/
structure FTRChannelParams where
  /-- Nakagami specular fading severity `m ∈ ℕ` (`m ≥ 1`). -/
  m : ℕ
  /-- Amplitude `V₁ ≥ 0` of the first specular component. -/
  V₁ : ℝ
  /-- Amplitude `V₂ ≥ 0` of the second specular component. -/
  V₂ : ℝ
  /-- Diffuse real/imaginary Gaussian standard deviation `σ > 0`. -/
  σ : ℝ
  /-- Integrality and positivity `m ≥ 1`. -/
  hm : 1 ≤ m
  /-- Nonnegativity of `V₁` and `V₂`. -/
  hV : 0 ≤ V₁ ∧ 0 ≤ V₂
  /-- Nonvanishing specular power `0 < V₁² + V₂²`. -/
  hV_pos : 0 < V₁ ^ 2 + V₂ ^ 2
  /-- Strict positivity of diffuse standard deviation `σ > 0`. -/
  hσ : 0 < σ

namespace FTRChannelParams

/-- Ratio `K = (V₁² + V₂²) / (2σ²)` of total specular power to diffuse power (Eq. (6)). -/
def K (p : FTRChannelParams) : ℝ :=
  (p.V₁ ^ 2 + p.V₂ ^ 2) / (2 * p.σ ^ 2)

/-- Unfolding equation for `FTRChannelParams.K`. -/
theorem K_def (p : FTRChannelParams) :
    p.K = (p.V₁ ^ 2 + p.V₂ ^ 2) / (2 * p.σ ^ 2) :=
  rfl

/-- Specular component similarity parameter `Δ = 2 V₁ V₂ / (V₁² + V₂²)` (Eq. (6)). -/
def Δ (p : FTRChannelParams) : ℝ :=
  (2 * p.V₁ * p.V₂) / (p.V₁ ^ 2 + p.V₂ ^ 2)

/-- Unfolding equation for `FTRChannelParams.Δ`. -/
theorem Δ_def (p : FTRChannelParams) :
    p.Δ = (2 * p.V₁ * p.V₂) / (p.V₁ ^ 2 + p.V₂ ^ 2) :=
  rfl

/-- Strict positivity of `m` as a real number. -/
theorem m_pos (p : FTRChannelParams) : (0 : ℝ) < p.m :=
  Nat.cast_pos.mpr p.hm

/-- Strict positivity of `K`. -/
theorem K_pos (p : FTRChannelParams) : 0 < p.K :=
  div_pos p.hV_pos (by positivity [p.hσ])

/-- Nonnegativity of `Δ`. -/
theorem delta_nonneg (p : FTRChannelParams) : 0 ≤ p.Δ :=
  div_nonneg (by positivity [p.hV.1, p.hV.2]) p.hV_pos.le

/-- Upper bound `Δ ≤ 1` (by AM–GM `2 V₁ V₂ ≤ V₁² + V₂²`). -/
theorem delta_le_one (p : FTRChannelParams) : p.Δ ≤ 1 := by
  rw [Δ, div_le_one p.hV_pos]
  nlinarith [sq_nonneg (p.V₁ - p.V₂)]

/-- Unit-power normalization equivalence: `V₁² + V₂² + 2σ² = 1 ↔ 2σ² = 1 / (K + 1)`. -/
theorem unit_power_iff (p : FTRChannelParams) :
    p.V₁ ^ 2 + p.V₂ ^ 2 + 2 * p.σ ^ 2 = 1 ↔ 2 * p.σ ^ 2 = 1 / (p.K + 1) := by
  have h2σ : 2 * p.σ ^ 2 ≠ 0 := by positivity [p.hσ]
  rw [K, div_add_one h2σ, one_div_div]
  constructor
  · intro h
    rw [h, div_one]
  · intro h
    rw [eq_div_iff (by positivity [p.hσ, p.hV_pos])] at h
    exact mul_left_cancel₀ h2σ (h.trans (mul_one _).symm)

end FTRChannelParams

/-! ### Canonical FTR Baseband Channel and Exact Moments (Eq. (6)) -/

/-- Canonical 5-coordinate sample space `Fin 5 → ℝ` for the FTR baseband channel
`h_{FTR} = ζ V₁ e^{jφ₁} + ζ V₂ e^{jφ₂} + X + jY` (Eq. (6)):
- `0`: `ζ ~ Nakagami(m, 1)`,
- `1, 2`: `φ₁, φ₂ ~ Uniform(0, 2π]` independent phases,
- `3, 4`: `Z₁, Z₂ ~ N(0, 1)` independent diffuse Gaussian coordinates scaled by `σ`. -/
abbrev FTRSample := Fin 5 → ℝ

/-- Coordinate probability measures for `FTRSample`. -/
def ftrCoordMeasure (p : FTRChannelParams) : Fin 5 → Measure ℝ := fun i ↦ match i with
  | ⟨0, _⟩ => TauCeti.Probability.nakagamiMeasure p.m 1
  | ⟨1, _⟩ => TauCeti.Probability.uniformMeasure 0 (2 * π)
  | ⟨2, _⟩ => TauCeti.Probability.uniformMeasure 0 (2 * π)
  | ⟨3, _⟩ => ProbabilityTheory.gaussianReal 0 1
  | ⟨4, _⟩ => ProbabilityTheory.gaussianReal 0 1

/-- Definitional unfolding of `ftrCoordMeasure`. -/
theorem ftrCoordMeasure_def (p : FTRChannelParams) :
    ftrCoordMeasure p = fun i : Fin 5 ↦ match i with
      | ⟨0, _⟩ => TauCeti.Probability.nakagamiMeasure p.m 1
      | ⟨1, _⟩ => TauCeti.Probability.uniformMeasure 0 (2 * π)
      | ⟨2, _⟩ => TauCeti.Probability.uniformMeasure 0 (2 * π)
      | ⟨3, _⟩ => ProbabilityTheory.gaussianReal 0 1
      | ⟨4, _⟩ => ProbabilityTheory.gaussianReal 0 1 :=
  rfl

instance isProbabilityMeasure_ftrCoordMeasure (p : FTRChannelParams) (i : Fin 5) :
    IsProbabilityMeasure (ftrCoordMeasure p i) := by
  fin_cases i
  · exact TauCeti.Probability.isProbabilityMeasure_nakagamiMeasure p.m_pos zero_lt_one
  · exact TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by positivity)
  · exact TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by positivity)
  · change IsProbabilityMeasure (ProbabilityTheory.gaussianReal 0 1); infer_instance
  · change IsProbabilityMeasure (ProbabilityTheory.gaussianReal 0 1); infer_instance

/-- Joint product probability measure on `FTRSample`. -/
def ftrSampleMeasure (p : FTRChannelParams) : Measure FTRSample :=
  Measure.pi (ftrCoordMeasure p)

/-- Definitional unfolding of `ftrSampleMeasure`. -/
theorem ftrSampleMeasure_def (p : FTRChannelParams) :
    ftrSampleMeasure p = Measure.pi (ftrCoordMeasure p) :=
  rfl

instance isProbabilityMeasure_ftrSampleMeasure (p : FTRChannelParams) :
    IsProbabilityMeasure (ftrSampleMeasure p) := by
  rw [ftrSampleMeasure_def]
  infer_instance

/-- Complex baseband FTR channel sample `h_{FTR} = ζ V₁ e^{jφ₁} + ζ V₂ e^{jφ₂} + X + jY`
(Eq. (6) of `arXiv:2212.06712v1`). -/
def ftrBasebandChannel (p : FTRChannelParams) (ω : FTRSample) : ℂ :=
  (ω 0 : ℂ) * p.V₁ * Complex.exp (Complex.I * ω 1) +
    (ω 0 : ℂ) * p.V₂ * Complex.exp (Complex.I * ω 2) +
    ((p.σ * ω 3 : ℝ) + Complex.I * (p.σ * ω 4 : ℝ))

/-- Pointwise evaluation of `ftrBasebandChannel`. -/
theorem ftrBasebandChannel_apply (p : FTRChannelParams) (ω : FTRSample) :
    ftrBasebandChannel p ω =
      (ω 0 : ℂ) * p.V₁ * Complex.exp (Complex.I * ω 1) +
        (ω 0 : ℂ) * p.V₂ * Complex.exp (Complex.I * ω 2) +
        ((p.σ * ω 3 : ℝ) + Complex.I * (p.σ * ω 4 : ℝ)) :=
  rfl

/-- Function-level unfolding of `ftrBasebandChannel`. -/
theorem ftrBasebandChannel_def (p : FTRChannelParams) :
    ftrBasebandChannel p = fun ω : FTRSample ↦
      (ω 0 : ℂ) * p.V₁ * Complex.exp (Complex.I * ω 1) +
        (ω 0 : ℂ) * p.V₂ * Complex.exp (Complex.I * ω 2) +
        ((p.σ * ω 3 : ℝ) + Complex.I * (p.σ * ω 4 : ℝ)) :=
  rfl

private lemma normSq_ftrBasebandChannel (p : FTRChannelParams) (ω : FTRSample) :
    ‖ftrBasebandChannel p ω‖ ^ 2 =
      (ω 0 * (p.V₁ * Real.cos (ω 1) + p.V₂ * Real.cos (ω 2)) + p.σ * ω 3) ^ 2 +
        (ω 0 * (p.V₁ * Real.sin (ω 1) + p.V₂ * Real.sin (ω 2)) + p.σ * ω 4) ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, ftrBasebandChannel]
  have hc (θ : ℝ) : (Complex.exp (Complex.I * θ)).re = Real.cos θ := by
    rw [mul_comm, Complex.exp_ofReal_mul_I_re]
  have hre : ((ω 0 : ℂ) * p.V₁ * Complex.exp (Complex.I * ω 1) +
      (ω 0 : ℂ) * p.V₂ * Complex.exp (Complex.I * ω 2) +
      ((p.σ * ω 3 : ℝ) + Complex.I * (p.σ * ω 4 : ℝ))).re =
      ω 0 * (p.V₁ * Real.cos (ω 1) + p.V₂ * Real.cos (ω 2)) + p.σ * ω 3 := by
    simp only [Complex.add_re, Complex.mul_re, ← Complex.ofReal_mul, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero, hc]
    ring
  have hs (θ : ℝ) : (Complex.exp (Complex.I * θ)).im = Real.sin θ := by
    rw [mul_comm, Complex.exp_ofReal_mul_I_im]
  have him : ((ω 0 : ℂ) * p.V₁ * Complex.exp (Complex.I * ω 1) +
      (ω 0 : ℂ) * p.V₂ * Complex.exp (Complex.I * ω 2) +
      ((p.σ * ω 3 : ℝ) + Complex.I * (p.σ * ω 4 : ℝ))).im =
      ω 0 * (p.V₁ * Real.sin (ω 1) + p.V₂ * Real.sin (ω 2)) + p.σ * ω 4 := by
    simp only [Complex.add_im, Complex.mul_im, ← Complex.ofReal_mul, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, add_zero, zero_add, hs]
    ring
  rw [Complex.normSq_apply, hre, him, sq, sq]

private lemma integrable_pow_nakagami_one (m : ℕ) (hm : 1 ≤ m) (k : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ k) (TauCeti.Probability.nakagamiMeasure m 1) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rw [TauCeti.Probability.nakagamiMeasure_of_pos hm_pos zero_lt_one,
    integrable_map_measure (by fun_prop) (by fun_prop)]
  have hint : Integrable (fun y : ℝ ↦ y ^ ((k : ℝ) / 2))
      (ProbabilityTheory.gammaMeasure m (m / 1)) := by
    rw [TauCeti.Probability.integrable_rpow_gammaMeasure_iff hm_pos (div_pos hm_pos zero_lt_one)]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  refine hint.congr ?_
  filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure m (m / 1)] with y hy
  simp only [Function.comp_apply, Real.sqrt_eq_rpow, ← Real.rpow_mul hy.le,
    ← Real.rpow_natCast]
  congr 1
  ring

private lemma integral_pow_two_nakagami_one (m : ℕ) (hm : 1 ≤ m) :
    ∫ x : ℝ, x ^ 2 ∂(TauCeti.Probability.nakagamiMeasure m 1) = 1 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hmap := TauCeti.Probability.nakagamiMeasure_map_sq hm_pos zero_lt_one
  rw [div_one] at hmap
  have hid : (∫ x : ℝ, x ^ 2 ∂(TauCeti.Probability.nakagamiMeasure m 1)) =
      ∫ y : ℝ, y ∂(ProbabilityTheory.gammaMeasure m m) := by
    rw [← hmap, integral_map (by fun_prop) (by fun_prop)]
  rw [hid, TauCeti.Probability.integral_id_gammaMeasure hm_pos hm_pos, div_self hm_pos.ne']

private lemma integral_pow_four_nakagami_one (m : ℕ) (hm : 1 ≤ m) :
    ∫ x : ℝ, x ^ 4 ∂(TauCeti.Probability.nakagamiMeasure m 1) = ((m : ℝ) + 1) / m := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hmap := TauCeti.Probability.nakagamiMeasure_map_sq hm_pos zero_lt_one
  rw [div_one] at hmap
  have hsq : (∫ x : ℝ, x ^ 4 ∂(TauCeti.Probability.nakagamiMeasure m 1)) =
      ∫ y : ℝ, y ^ 2 ∂(ProbabilityTheory.gammaMeasure m m) := by
    rw [← hmap, integral_map (by fun_prop) (by fun_prop)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    ring
  rw [hsq, TauCeti.Probability.integral_sq_gammaMeasure hm_pos hm_pos,
    div_eq_div_iff (by positivity) hm_pos.ne']
  ring

private lemma integrable_pow_gaussian_zero_one (k : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ k) (ProbabilityTheory.gaussianReal 0 1) := by
  have h := (memLp_id_gaussianReal' (μ := (0 : ℝ)) (v := 1) k
    (ENNReal.natCast_ne_top k)).integrable_norm_pow'
  refine h.mono' (by fun_prop) (Filter.Eventually.of_forall fun x ↦ ?_)
  simp [Real.norm_eq_abs]

private lemma integral_pow_gaussian_zero_one_eq :
    (∫ x : ℝ, x ^ 0 ∂(ProbabilityTheory.gaussianReal 0 1) = 1) ∧
    (∫ x : ℝ, x ^ 1 ∂(ProbabilityTheory.gaussianReal 0 1) = 0) ∧
    (∫ x : ℝ, x ^ 2 ∂(ProbabilityTheory.gaussianReal 0 1) = 1) ∧
    (∫ x : ℝ, x ^ 3 ∂(ProbabilityTheory.gaussianReal 0 1) = 0) ∧
    (∫ x : ℝ, x ^ 4 ∂(ProbabilityTheory.gaussianReal 0 1) = 3) := by
  refine ⟨by simp, by simp, ?_, ?_, ?_⟩
  · simpa using TauCeti.Probability.integral_sq_gaussianReal 0 1
  · have h := TauCeti.Probability.centralMoment_id_two_mul_add_one_gaussianReal 0 1 1
    simpa [ProbabilityTheory.centralMoment] using h
  · have h := TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 1
    simpa using h

private lemma integral_uniform_trig :
    (∫ _φ : ℝ, (1 : ℝ) ∂(TauCeti.Probability.uniformMeasure 0 (2 * π)) = 1) ∧
    (∫ φ : ℝ, Real.cos φ ∂(TauCeti.Probability.uniformMeasure 0 (2 * π)) = 0) ∧
    (∫ φ : ℝ, Real.sin φ ∂(TauCeti.Probability.uniformMeasure 0 (2 * π)) = 0) ∧
    (∫ φ : ℝ, Real.cos φ ^ 2 ∂(TauCeti.Probability.uniformMeasure 0 (2 * π)) = 1 / 2) ∧
    (∫ φ : ℝ, Real.sin φ ^ 2 ∂(TauCeti.Probability.uniformMeasure 0 (2 * π)) = 1 / 2) ∧
    (∫ φ : ℝ, Real.cos φ * Real.sin φ ∂(TauCeti.Probability.uniformMeasure 0 (2 * π)) = 0) := by
  have h2pi : (0 : ℝ) < 2 * π := by positivity
  have hint_unif : ∀ f : ℝ → ℝ, Continuous f →
      ∫ φ : ℝ, f φ ∂(TauCeti.Probability.uniformMeasure 0 (2 * π)) =
        (2 * π)⁻¹ * ∫ φ in (0 : ℝ)..2 * π, f φ := by
    intro f _hf
    rw [TauCeti.Probability.uniformMeasure_eq_smul, integral_smul_measure, ENNReal.toReal_inv,
      sub_zero, ENNReal.toReal_ofReal h2pi.le, smul_eq_mul,
      ← intervalIntegral.integral_of_le h2pi.le]
  have hprob_unif : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 (2 * π)) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure h2pi
  refine ⟨by simp, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hint_unif _ Real.continuous_cos, integral_cos, Real.sin_two_pi, Real.sin_zero,
      sub_self, mul_zero]
  · rw [hint_unif _ Real.continuous_sin, integral_sin, Real.cos_two_pi, Real.cos_zero,
      sub_self, mul_zero]
  · rw [hint_unif _ (by fun_prop), integral_cos_sq]
    field_simp [pi_ne_zero]
    simp [Real.cos_two_pi, Real.sin_two_pi]
  · rw [hint_unif _ (by fun_prop), integral_sin_sq]
    field_simp [pi_ne_zero]
    simp [Real.cos_two_pi, Real.sin_two_pi]
  · rw [hint_unif _ (by fun_prop)]
    have htrig : ∀ φ : ℝ, Real.cos φ * Real.sin φ = Real.sin (2 * φ) / 2 := fun φ ↦ by
      rw [Real.sin_two_mul]
      ring
    have h4pi : 2 * (2 * π) = ((2 : ℕ) : ℝ) * (2 * π) := by ring
    simp_rw [htrig, intervalIntegral.integral_div, intervalIntegral.integral_comp_mul_left
      Real.sin (two_ne_zero)]
    simp [h4pi, Real.cos_nat_mul_two_pi]

private structure FTRMonomial where
  c : ℝ
  a : ℕ
  f₁ : ℝ → ℝ
  f₂ : ℝ → ℝ
  hf₁ : Continuous f₁
  hf₂ : Continuous f₂
  d₁ : ℕ
  d₂ : ℕ

private def FTRMonomial.eval (t : FTRMonomial) (ω : FTRSample) : ℝ :=
  t.c * (ω 0 ^ t.a * t.f₁ (ω 1) * t.f₂ (ω 2) * ω 3 ^ t.d₁ * ω 4 ^ t.d₂)

private def FTRMonomial.val (p : FTRChannelParams) (t : FTRMonomial) : ℝ :=
  t.c * ((∫ x : ℝ, x ^ t.a ∂(TauCeti.Probability.nakagamiMeasure p.m 1)) *
    (∫ φ : ℝ, t.f₁ φ ∂(TauCeti.Probability.uniformMeasure 0 (2 * π))) *
    (∫ φ : ℝ, t.f₂ φ ∂(TauCeti.Probability.uniformMeasure 0 (2 * π))) *
    (∫ z : ℝ, z ^ t.d₁ ∂(ProbabilityTheory.gaussianReal 0 1)) *
    (∫ z : ℝ, z ^ t.d₂ ∂(ProbabilityTheory.gaussianReal 0 1)))

private lemma ftrMonomial_integrable (p : FTRChannelParams) (t : FTRMonomial) :
    Integrable t.eval (ftrSampleMeasure p) := by
  refine Integrable.const_mul ?_ t.c
  let g : (i : Fin 5) → ℝ → ℝ
    | ⟨0, _⟩ => fun x ↦ x ^ t.a
    | ⟨1, _⟩ => t.f₁
    | ⟨2, _⟩ => t.f₂
    | ⟨3, _⟩ => fun x ↦ x ^ t.d₁
    | ⟨4, _⟩ => fun x ↦ x ^ t.d₂
  have hprod : (fun ω : FTRSample ↦ ω 0 ^ t.a * t.f₁ (ω 1) * t.f₂ (ω 2) * ω 3 ^ t.d₁ * ω 4 ^ t.d₂) =
      fun ω : FTRSample ↦ ∏ i : Fin 5, g i (ω i) := by
    ext ω
    simp [Fin.prod_univ_five, g]
  rw [hprod]
  refine Integrable.fin_nat_prod fun i ↦ ?_
  fin_cases i
  · exact integrable_pow_nakagami_one p.m p.hm t.a
  · rw [ftrCoordMeasure, TauCeti.Probability.uniformMeasure_eq_smul]
    exact (t.hf₁.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).smul_measure
      (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (sub_pos.mpr (mul_pos two_pos pi_pos))).ne')
  · rw [ftrCoordMeasure, TauCeti.Probability.uniformMeasure_eq_smul]
    exact (t.hf₂.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).smul_measure
      (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (sub_pos.mpr (mul_pos two_pos pi_pos))).ne')
  · exact integrable_pow_gaussian_zero_one t.d₁
  · exact integrable_pow_gaussian_zero_one t.d₂

private lemma ftrMonomial_integral (p : FTRChannelParams) (t : FTRMonomial) :
    ∫ ω : FTRSample, t.eval ω ∂(ftrSampleMeasure p) = t.val p := by
  dsimp only [FTRMonomial.eval]
  rw [integral_const_mul]
  congr 1
  let g : (i : Fin 5) → ℝ → ℝ
    | ⟨0, _⟩ => fun x ↦ x ^ t.a
    | ⟨1, _⟩ => t.f₁
    | ⟨2, _⟩ => t.f₂
    | ⟨3, _⟩ => fun x ↦ x ^ t.d₁
    | ⟨4, _⟩ => fun x ↦ x ^ t.d₂
  have hprod : (fun ω : FTRSample ↦ ω 0 ^ t.a * t.f₁ (ω 1) * t.f₂ (ω 2) * ω 3 ^ t.d₁ * ω 4 ^ t.d₂) =
      fun ω : FTRSample ↦ ∏ i : Fin 5, g i (ω i) := by
    ext ω
    simp [Fin.prod_univ_five, g]
  rw [hprod, ftrSampleMeasure, integral_fin_nat_prod_eq_prod, Fin.prod_univ_five]
  simp only [g, ftrCoordMeasure, mul_assoc]

private lemma ftrMonomialList_integral (p : FTRChannelParams) (ts : List FTRMonomial) :
    Integrable (fun ω : FTRSample ↦ (ts.map (·.eval ω)).sum) (ftrSampleMeasure p) ∧
      ∫ ω : FTRSample, (ts.map (·.eval ω)).sum ∂(ftrSampleMeasure p) =
        (ts.map (·.val p)).sum := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons]
    refine ⟨(ftrMonomial_integrable p t).add ih.1, ?_⟩
    rw [integral_add (ftrMonomial_integrable p t) ih.1, ftrMonomial_integral, ih.2]

/-- Exact first moment (average received channel power) of `|h_{FTR}|²` under Eq. (6):
`𝔼[|h_{FTR}|²] = V₁² + V₂² + 2σ²`. Under unit-power normalization, `V₁² + V₂² + 2σ² = 1`. -/
theorem integral_normSq_ftrBasebandChannel (p : FTRChannelParams) :
    ∫ ω : FTRSample, ‖ftrBasebandChannel p ω‖ ^ 2 ∂(ftrSampleMeasure p) =
      p.V₁ ^ 2 + p.V₂ ^ 2 + 2 * p.σ ^ 2 := by
  let ts : List FTRMonomial :=
    [ ⟨p.V₁ ^ 2, 2, fun φ ↦ Real.cos φ ^ 2 + Real.sin φ ^ 2, fun _ ↦ 1,
        by fun_prop, by fun_prop, 0, 0⟩,
      ⟨p.V₂ ^ 2, 2, fun _ ↦ 1, fun φ ↦ Real.cos φ ^ 2 + Real.sin φ ^ 2,
        by fun_prop, by fun_prop, 0, 0⟩,
      ⟨2 * p.V₁ * p.V₂, 2, Real.cos, Real.cos, by fun_prop, by fun_prop, 0, 0⟩,
      ⟨2 * p.V₁ * p.V₂, 2, Real.sin, Real.sin, by fun_prop, by fun_prop, 0, 0⟩,
      ⟨2 * p.V₁ * p.σ, 1, Real.cos, fun _ ↦ 1, by fun_prop, by fun_prop, 1, 0⟩,
      ⟨2 * p.V₂ * p.σ, 1, fun _ ↦ 1, Real.cos, by fun_prop, by fun_prop, 1, 0⟩,
      ⟨2 * p.V₁ * p.σ, 1, Real.sin, fun _ ↦ 1, by fun_prop, by fun_prop, 0, 1⟩,
      ⟨2 * p.V₂ * p.σ, 1, fun _ ↦ 1, Real.sin, by fun_prop, by fun_prop, 0, 1⟩,
      ⟨p.σ ^ 2, 0, fun _ ↦ 1, fun _ ↦ 1, by fun_prop, by fun_prop, 2, 0⟩,
      ⟨p.σ ^ 2, 0, fun _ ↦ 1, fun _ ↦ 1, by fun_prop, by fun_prop, 0, 2⟩ ]
  have hfun : (fun ω : FTRSample ↦ ‖ftrBasebandChannel p ω‖ ^ 2) =
      fun ω : FTRSample ↦ (ts.map (·.eval ω)).sum := by
    ext ω
    rw [normSq_ftrBasebandChannel]
    calc
      (ω 0 * (p.V₁ * Real.cos (ω 1) + p.V₂ * Real.cos (ω 2)) + p.σ * ω 3) ^ 2 +
          (ω 0 * (p.V₁ * Real.sin (ω 1) + p.V₂ * Real.sin (ω 2)) + p.σ * ω 4) ^ 2
        = ω 0 ^ 2 * p.V₁ ^ 2 * (Real.cos (ω 1) ^ 2 + Real.sin (ω 1) ^ 2) +
            ω 0 ^ 2 * p.V₂ ^ 2 * (Real.cos (ω 2) ^ 2 + Real.sin (ω 2) ^ 2) +
            2 * p.V₁ * p.V₂ * ω 0 ^ 2 *
              (Real.cos (ω 1) * Real.cos (ω 2) + Real.sin (ω 1) * Real.sin (ω 2)) +
            2 * p.σ * ω 0 * (p.V₁ * Real.cos (ω 1) + p.V₂ * Real.cos (ω 2)) * ω 3 +
            2 * p.σ * ω 0 * (p.V₁ * Real.sin (ω 1) + p.V₂ * Real.sin (ω 2)) * ω 4 +
            p.σ ^ 2 * (ω 3 ^ 2 + ω 4 ^ 2) := by ring
      _ = (ts.map (·.eval ω)).sum := by
        simp only [ts, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, FTRMonomial.eval,
          pow_zero, pow_one, mul_one]
        ring
  rw [hfun, (ftrMonomialList_integral p ts).2]
  obtain ⟨hu1, hucos, husin, _, _, _⟩ := integral_uniform_trig
  obtain ⟨hg0, hg1, hg2, _, _⟩ := integral_pow_gaussian_zero_one_eq
  have hnak0 : ∫ x : ℝ, x ^ 0 ∂(TauCeti.Probability.nakagamiMeasure p.m 1) = 1 := by
    let _ := TauCeti.Probability.isProbabilityMeasure_nakagamiMeasure p.m_pos zero_lt_one
    simp
  have hnak2 := integral_pow_two_nakagami_one p.m p.hm
  have hprob_unif : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 (2 * π)) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by positivity)
  have hcs1 : ∫ φ : ℝ, Real.cos φ ^ 2 + Real.sin φ ^ 2
      ∂(TauCeti.Probability.uniformMeasure 0 (2 * π)) = 1 := by
    simp [Real.cos_sq_add_sin_sq]
  simp only [ts, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, FTRMonomial.val,
    hcs1, hucos, husin, hu1, hg0, hg1, hg2, hnak0, hnak2]
  ring

/-- Exact second moment of `|h_{FTR}|²` (fourth moment `𝔼[|h_{FTR}|⁴]`) under Eq. (6):
`𝔼[|h_{FTR}|⁴] = ((m + 1) / m) ((V₁² + V₂²)² + 2 V₁² V₂²) + 8σ² (V₁² + V₂²) + 8σ⁴`. -/
theorem integral_sq_normSq_ftrBasebandChannel (p : FTRChannelParams) :
    ∫ ω : FTRSample, (‖ftrBasebandChannel p ω‖ ^ 2) ^ 2 ∂(ftrSampleMeasure p) =
      ((p.m : ℝ) + 1) / p.m * ((p.V₁ ^ 2 + p.V₂ ^ 2) ^ 2 + 2 * p.V₁ ^ 2 * p.V₂ ^ 2) +
        8 * p.σ ^ 2 * (p.V₁ ^ 2 + p.V₂ ^ 2) + 8 * p.σ ^ 4 := by
  let Sx : FTRSample → ℝ := fun ω ↦ ω 0 * (p.V₁ * Real.cos (ω 1) + p.V₂ * Real.cos (ω 2))
  let Sy : FTRSample → ℝ := fun ω ↦ ω 0 * (p.V₁ * Real.sin (ω 1) + p.V₂ * Real.sin (ω 2))
  let R2 : FTRSample → ℝ := fun ω ↦ Sx ω ^ 2 + Sy ω ^ 2
  have hR2_eq : ∀ ω : FTRSample, R2 ω =
      ω 0 ^ 2 * (p.V₁ ^ 2 + p.V₂ ^ 2 +
        2 * p.V₁ * p.V₂ * (Real.cos (ω 1) * Real.cos (ω 2) + Real.sin (ω 1) * Real.sin (ω 2))) := by
    intro ω
    simp only [R2, Sx, Sy]
    have h1 : Real.cos (ω 1) ^ 2 + Real.sin (ω 1) ^ 2 = 1 := Real.cos_sq_add_sin_sq _
    have h2 : Real.cos (ω 2) ^ 2 + Real.sin (ω 2) ^ 2 = 1 := Real.cos_sq_add_sin_sq _
    calc
      (ω 0 * (p.V₁ * Real.cos (ω 1) + p.V₂ * Real.cos (ω 2))) ^ 2 +
          (ω 0 * (p.V₁ * Real.sin (ω 1) + p.V₂ * Real.sin (ω 2))) ^ 2
        = ω 0 ^ 2 * (p.V₁ ^ 2 * (Real.cos (ω 1) ^ 2 + Real.sin (ω 1) ^ 2) +
            p.V₂ ^ 2 * (Real.cos (ω 2) ^ 2 + Real.sin (ω 2) ^ 2) +
            2 * p.V₁ * p.V₂ * (Real.cos (ω 1) * Real.cos (ω 2) +
              Real.sin (ω 1) * Real.sin (ω 2))) := by ring
      _ = _ := by rw [h1, h2]; ring
  let ts_even : List FTRMonomial :=
    [ ⟨(p.V₁ ^ 2 + p.V₂ ^ 2) ^ 2, 4, fun _ ↦ 1, fun _ ↦ 1, by fun_prop, by fun_prop, 0, 0⟩,
      ⟨4 * (p.V₁ ^ 2 + p.V₂ ^ 2) * p.V₁ * p.V₂, 4, Real.cos, Real.cos,
        by fun_prop, by fun_prop, 0, 0⟩,
      ⟨4 * (p.V₁ ^ 2 + p.V₂ ^ 2) * p.V₁ * p.V₂, 4, Real.sin, Real.sin,
        by fun_prop, by fun_prop, 0, 0⟩,
      ⟨4 * p.V₁ ^ 2 * p.V₂ ^ 2, 4, fun φ ↦ Real.cos φ ^ 2, fun φ ↦ Real.cos φ ^ 2,
        by fun_prop, by fun_prop, 0, 0⟩,
      ⟨4 * p.V₁ ^ 2 * p.V₂ ^ 2, 4, fun φ ↦ Real.sin φ ^ 2, fun φ ↦ Real.sin φ ^ 2,
        by fun_prop, by fun_prop, 0, 0⟩,
      ⟨8 * p.V₁ ^ 2 * p.V₂ ^ 2, 4, fun φ ↦ Real.cos φ * Real.sin φ,
        fun φ ↦ Real.cos φ * Real.sin φ, by fun_prop, by fun_prop, 0, 0⟩,
      ⟨4 * p.σ ^ 2 * p.V₁ ^ 2, 2, fun φ ↦ Real.cos φ ^ 2, fun _ ↦ 1,
        by fun_prop, by fun_prop, 2, 0⟩,
      ⟨4 * p.σ ^ 2 * p.V₂ ^ 2, 2, fun _ ↦ 1, fun φ ↦ Real.cos φ ^ 2,
        by fun_prop, by fun_prop, 2, 0⟩,
      ⟨12 * p.σ ^ 2 * p.V₁ * p.V₂, 2, Real.cos, Real.cos, by fun_prop, by fun_prop, 2, 0⟩,
      ⟨2 * p.σ ^ 2 * (p.V₁ ^ 2 + p.V₂ ^ 2), 2, fun _ ↦ 1, fun _ ↦ 1,
        by fun_prop, by fun_prop, 2, 0⟩,
      ⟨4 * p.σ ^ 2 * p.V₁ * p.V₂, 2, Real.sin, Real.sin, by fun_prop, by fun_prop, 2, 0⟩,
      ⟨4 * p.σ ^ 2 * p.V₁ ^ 2, 2, fun φ ↦ Real.sin φ ^ 2, fun _ ↦ 1,
        by fun_prop, by fun_prop, 0, 2⟩,
      ⟨4 * p.σ ^ 2 * p.V₂ ^ 2, 2, fun _ ↦ 1, fun φ ↦ Real.sin φ ^ 2,
        by fun_prop, by fun_prop, 0, 2⟩,
      ⟨12 * p.σ ^ 2 * p.V₁ * p.V₂, 2, Real.sin, Real.sin, by fun_prop, by fun_prop, 0, 2⟩,
      ⟨2 * p.σ ^ 2 * (p.V₁ ^ 2 + p.V₂ ^ 2), 2, fun _ ↦ 1, fun _ ↦ 1,
        by fun_prop, by fun_prop, 0, 2⟩,
      ⟨4 * p.σ ^ 2 * p.V₁ * p.V₂, 2, Real.cos, Real.cos, by fun_prop, by fun_prop, 0, 2⟩,
      ⟨p.σ ^ 4, 0, fun _ ↦ 1, fun _ ↦ 1, by fun_prop, by fun_prop, 4, 0⟩,
      ⟨2 * p.σ ^ 4, 0, fun _ ↦ 1, fun _ ↦ 1, by fun_prop, by fun_prop, 2, 2⟩,
      ⟨p.σ ^ 4, 0, fun _ ↦ 1, fun _ ↦ 1, by fun_prop, by fun_prop, 0, 4⟩ ]
  let ts_odd : List FTRMonomial :=
    [ ⟨4 * p.σ * (p.V₁ ^ 2 + p.V₂ ^ 2) * p.V₁, 3, Real.cos, fun _ ↦ 1,
        by fun_prop, by fun_prop, 1, 0⟩,
      ⟨4 * p.σ * (p.V₁ ^ 2 + p.V₂ ^ 2) * p.V₂, 3, fun _ ↦ 1, Real.cos,
        by fun_prop, by fun_prop, 1, 0⟩,
      ⟨8 * p.σ * p.V₁ ^ 2 * p.V₂, 3, fun φ ↦ Real.cos φ ^ 2, Real.cos,
        by fun_prop, by fun_prop, 1, 0⟩,
      ⟨8 * p.σ * p.V₁ ^ 2 * p.V₂, 3, fun φ ↦ Real.sin φ * Real.cos φ, Real.sin,
        by fun_prop, by fun_prop, 1, 0⟩,
      ⟨8 * p.σ * p.V₁ * p.V₂ ^ 2, 3, Real.cos, fun φ ↦ Real.cos φ ^ 2,
        by fun_prop, by fun_prop, 1, 0⟩,
      ⟨8 * p.σ * p.V₁ * p.V₂ ^ 2, 3, Real.sin, fun φ ↦ Real.sin φ * Real.cos φ,
        by fun_prop, by fun_prop, 1, 0⟩,
      ⟨4 * p.σ * (p.V₁ ^ 2 + p.V₂ ^ 2) * p.V₁, 3, Real.sin, fun _ ↦ 1,
        by fun_prop, by fun_prop, 0, 1⟩,
      ⟨4 * p.σ * (p.V₁ ^ 2 + p.V₂ ^ 2) * p.V₂, 3, fun _ ↦ 1, Real.sin,
        by fun_prop, by fun_prop, 0, 1⟩,
      ⟨8 * p.σ * p.V₁ ^ 2 * p.V₂, 3, fun φ ↦ Real.cos φ * Real.sin φ, Real.cos,
        by fun_prop, by fun_prop, 0, 1⟩,
      ⟨8 * p.σ * p.V₁ ^ 2 * p.V₂, 3, fun φ ↦ Real.sin φ ^ 2, Real.sin,
        by fun_prop, by fun_prop, 0, 1⟩,
      ⟨8 * p.σ * p.V₁ * p.V₂ ^ 2, 3, Real.cos, fun φ ↦ Real.cos φ * Real.sin φ,
        by fun_prop, by fun_prop, 0, 1⟩,
      ⟨8 * p.σ * p.V₁ * p.V₂ ^ 2, 3, Real.sin, fun φ ↦ Real.sin φ ^ 2,
        by fun_prop, by fun_prop, 0, 1⟩,
      ⟨4 * p.σ ^ 3 * p.V₁, 1, Real.cos, fun _ ↦ 1, by fun_prop, by fun_prop, 3, 0⟩,
      ⟨4 * p.σ ^ 3 * p.V₂, 1, fun _ ↦ 1, Real.cos, by fun_prop, by fun_prop, 3, 0⟩,
      ⟨4 * p.σ ^ 3 * p.V₁, 1, Real.sin, fun _ ↦ 1, by fun_prop, by fun_prop, 0, 3⟩,
      ⟨4 * p.σ ^ 3 * p.V₂, 1, fun _ ↦ 1, Real.sin, by fun_prop, by fun_prop, 0, 3⟩,
      ⟨4 * p.σ ^ 3 * p.V₁, 1, Real.cos, fun _ ↦ 1, by fun_prop, by fun_prop, 1, 2⟩,
      ⟨4 * p.σ ^ 3 * p.V₂, 1, fun _ ↦ 1, Real.cos, by fun_prop, by fun_prop, 1, 2⟩,
      ⟨4 * p.σ ^ 3 * p.V₁, 1, Real.sin, fun _ ↦ 1, by fun_prop, by fun_prop, 2, 1⟩,
      ⟨4 * p.σ ^ 3 * p.V₂, 1, fun _ ↦ 1, Real.sin, by fun_prop, by fun_prop, 2, 1⟩,
      ⟨8 * p.σ ^ 2 * p.V₁ ^ 2, 2, fun φ ↦ Real.cos φ * Real.sin φ, fun _ ↦ 1,
        by fun_prop, by fun_prop, 1, 1⟩,
      ⟨8 * p.σ ^ 2 * p.V₁ * p.V₂, 2, Real.cos, Real.sin, by fun_prop, by fun_prop, 1, 1⟩,
      ⟨8 * p.σ ^ 2 * p.V₂ * p.V₁, 2, Real.sin, Real.cos, by fun_prop, by fun_prop, 1, 1⟩,
      ⟨8 * p.σ ^ 2 * p.V₂ ^ 2, 2, fun _ ↦ 1, fun φ ↦ Real.cos φ * Real.sin φ,
        by fun_prop, by fun_prop, 1, 1⟩ ]
  have hdecomp : (fun ω : FTRSample ↦ (‖ftrBasebandChannel p ω‖ ^ 2) ^ 2) =
      fun ω : FTRSample ↦ (ts_even.map (·.eval ω)).sum + (ts_odd.map (·.eval ω)).sum := by
    ext ω
    have hsplit : (‖ftrBasebandChannel p ω‖ ^ 2) ^ 2 =
        (R2 ω ^ 2 + (4 * p.σ ^ 2 * Sx ω ^ 2 + 2 * p.σ ^ 2 * R2 ω) * ω 3 ^ 2 +
          (4 * p.σ ^ 2 * Sy ω ^ 2 + 2 * p.σ ^ 2 * R2 ω) * ω 4 ^ 2 +
          p.σ ^ 4 * ω 3 ^ 4 + 2 * p.σ ^ 4 * ω 3 ^ 2 * ω 4 ^ 2 + p.σ ^ 4 * ω 4 ^ 4) +
        (4 * p.σ * R2 ω * Sx ω * ω 3 + 4 * p.σ * R2 ω * Sy ω * ω 4 +
          4 * p.σ ^ 3 * Sx ω * ω 3 ^ 3 + 4 * p.σ ^ 3 * Sy ω * ω 4 ^ 3 +
          4 * p.σ ^ 3 * Sx ω * ω 3 * ω 4 ^ 2 + 4 * p.σ ^ 3 * Sy ω * ω 3 ^ 2 * ω 4 +
          8 * p.σ ^ 2 * Sx ω * Sy ω * ω 3 * ω 4) := by
      rw [normSq_ftrBasebandChannel]
      simp only [R2, Sx, Sy]
      ring
    have heven_eq :
        R2 ω ^ 2 + (4 * p.σ ^ 2 * Sx ω ^ 2 + 2 * p.σ ^ 2 * R2 ω) * ω 3 ^ 2 +
          (4 * p.σ ^ 2 * Sy ω ^ 2 + 2 * p.σ ^ 2 * R2 ω) * ω 4 ^ 2 +
          p.σ ^ 4 * ω 3 ^ 4 + 2 * p.σ ^ 4 * ω 3 ^ 2 * ω 4 ^ 2 + p.σ ^ 4 * ω 4 ^ 4 =
        (ts_even.map (·.eval ω)).sum := by
      simp only [ts_even, hR2_eq ω, Sx, Sy, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, FTRMonomial.eval, pow_zero, mul_one]
      ring
    have hodd_eq :
        4 * p.σ * R2 ω * Sx ω * ω 3 + 4 * p.σ * R2 ω * Sy ω * ω 4 +
          4 * p.σ ^ 3 * Sx ω * ω 3 ^ 3 + 4 * p.σ ^ 3 * Sy ω * ω 4 ^ 3 +
          4 * p.σ ^ 3 * Sx ω * ω 3 * ω 4 ^ 2 + 4 * p.σ ^ 3 * Sy ω * ω 3 ^ 2 * ω 4 +
          8 * p.σ ^ 2 * Sx ω * Sy ω * ω 3 * ω 4 =
        (ts_odd.map (·.eval ω)).sum := by
      simp only [ts_odd, hR2_eq ω, Sx, Sy, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, FTRMonomial.eval, pow_one]
      ring
    rw [hsplit, heven_eq, hodd_eq]
  have hev := ftrMonomialList_integral p ts_even
  have hod := ftrMonomialList_integral p ts_odd
  rw [hdecomp, integral_add hev.1 hod.1, hev.2, hod.2]
  obtain ⟨hu1, hucos, husin, hucos2, husin2, hucossin⟩ := integral_uniform_trig
  obtain ⟨hg0, hg1, hg2, hg3, hg4⟩ := integral_pow_gaussian_zero_one_eq
  have hnak0 : ∫ x : ℝ, x ^ 0 ∂(TauCeti.Probability.nakagamiMeasure p.m 1) = 1 := by
    let _ := TauCeti.Probability.isProbabilityMeasure_nakagamiMeasure p.m_pos zero_lt_one
    simp
  have hnak2 := integral_pow_two_nakagami_one p.m p.hm
  have hnak4 := integral_pow_four_nakagami_one p.m p.hm
  have hodd_zero : (ts_odd.map (·.val p)).sum = 0 := by
    simp only [ts_odd, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, FTRMonomial.val,
      hg1, hg3]
    ring
  rw [hodd_zero, add_zero]
  simp only [ts_even, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, FTRMonomial.val,
    hu1, hucos, husin, hucos2, husin2, hucossin, hg0, hg2, hg4, hnak0, hnak2, hnak4]
  field_simp [p.m_pos.ne']
  ring

/-! ### Finite-Sum FTR Density and Newton–Cotes Quadrature Properties (Eq. (7)) -/

/-- Quadrature parameter `M = ⌈K Δ⌉ + 1` in Eq. (7) of `arXiv:2212.06712v1`. -/
def ftrM (K Δ : ℝ) : ℕ :=
  Nat.ceil (K * Δ) + 1

/-- Unfolding equation for `ftrM`. -/
theorem ftrM_def (K Δ : ℝ) :
    ftrM K Δ = Nat.ceil (K * Δ) + 1 :=
  rfl

/-- `1 ≤ ftrM K Δ` for all `K, Δ : ℝ`. -/
@[simp]
theorem one_le_ftrM (K Δ : ℝ) : 1 ≤ ftrM K Δ :=
  Nat.le_add_left 1 _

/-- Literal quadrature node `δ_i = Δ cos((i - 1) π) / (2M - 1)` written in Eq. (7) of
`arXiv:2212.06712v1` (line 112). -/
def ftrNodePaper (Δ : ℝ) (M i : ℕ) : ℝ :=
  Δ * Real.cos (((i : ℝ) - 1) * π) / (2 * (M : ℝ) - 1)

/-- Unfolding equation for `ftrNodePaper`. -/
theorem ftrNodePaper_def (Δ : ℝ) (M i : ℕ) :
    ftrNodePaper Δ M i = Δ * Real.cos (((i : ℝ) - 1) * π) / (2 * (M : ℝ) - 1) :=
  rfl

/-- Gauss–Lobatto / Chebyshev quadrature node `δ_i = Δ cos((i - 1) π / (2M - 1))` from
Romero-Jerez et al. (2017), Eq. (12). -/
def ftrNodeApprox (Δ : ℝ) (M i : ℕ) : ℝ :=
  Δ * Real.cos (((i : ℝ) - 1) * π / (2 * (M : ℝ) - 1))

/-- Unfolding equation for `ftrNodeApprox`. -/
theorem ftrNodeApprox_def (Δ : ℝ) (M i : ℕ) :
    ftrNodeApprox Δ M i = Δ * Real.cos (((i : ℝ) - 1) * π / (2 * (M : ℝ) - 1)) :=
  rfl

/-- Newton–Cotes quadrature integral `I_i = ∫_0^{2M - 1} ∏_{k=1, k ≠ i}^{2M} (u - k + 1) du`
in Eq. (7) of `arXiv:2212.06712v1`. -/
def ftrQuadratureIntegral (M i : ℕ) : ℝ :=
  ∫ u in (0 : ℝ)..(2 * (M : ℝ) - 1),
    ∏ k ∈ (Finset.Icc 1 (2 * M)).erase i, (u - (k : ℝ) + 1)

/-- Unfolding equation for `ftrQuadratureIntegral`. -/
theorem ftrQuadratureIntegral_def (M i : ℕ) :
    ftrQuadratureIntegral M i =
      ∫ u in (0 : ℝ)..(2 * (M : ℝ) - 1),
        ∏ k ∈ (Finset.Icc 1 (2 * M)).erase i, (u - (k : ℝ) + 1) :=
  rfl

/-- Normalized Newton–Cotes quadrature weight
`w_i = (-1)^i I_i / ((2M - 1) Γ(2M - i + 1) Γ(i))` associated with index `i`. -/
def ftrWeight (M i : ℕ) : ℝ :=
  (-1 : ℝ) ^ i * ftrQuadratureIntegral M i /
    ((2 * (M : ℝ) - 1) * Real.Gamma ((2 * M - i + 1 : ℕ) : ℝ) * Real.Gamma (i : ℝ))

/-- Unfolding equation for `ftrWeight`. -/
theorem ftrWeight_def (M i : ℕ) :
    ftrWeight M i =
      (-1 : ℝ) ^ i * ftrQuadratureIntegral M i /
        ((2 * (M : ℝ) - 1) * Real.Gamma ((2 * M - i + 1 : ℕ) : ℝ) * Real.Gamma (i : ℝ)) :=
  rfl

/-- Rate parameter `β_{FTR}(i, j)` parameterized by a node `δ_i` (Eq. (7)). -/
def ftrBetaWithNode (m : ℕ) (K δ : ℝ) (j : ℕ) : ℝ :=
  ((K + 1) * (m : ℝ)) / (K * (1 + (-1 : ℝ) ^ j * δ) + (m : ℝ))

/-- Unfolding equation for `ftrBetaWithNode`. -/
theorem ftrBetaWithNode_def (m : ℕ) (K δ : ℝ) (j : ℕ) :
    ftrBetaWithNode m K δ j =
      ((K + 1) * (m : ℝ)) / (K * (1 + (-1 : ℝ) ^ j * δ) + (m : ℝ)) :=
  rfl

/-- Mixture coefficient `α_{FTR}(i, j, b)` parameterized by node `δ_i` and quadrature integral
`I_i` (Eq. (7) of `arXiv:2212.06712v1`, line 112). -/
def ftrAlphaWithNode (m M : ℕ) (K δ : ℝ) (i j b : ℕ) : ℝ :=
  ((m : ℝ) ^ m * (K + 1) ^ (b + 1) * (-1 : ℝ) ^ i *
      (K * (1 + (-1 : ℝ) ^ j * δ)) ^ b * (Nat.choose (m - 1) b : ℝ) *
      ftrQuadratureIntegral M i) /
    ((K * (1 + (-1 : ℝ) ^ j * δ) + (m : ℝ)) ^ (m + b) *
      (2 * (M : ℝ) - 1) * Real.Gamma ((2 * M - i + 1 : ℕ) : ℝ) *
      Real.Gamma (i : ℝ) * Real.Gamma ((b + 1 : ℕ) : ℝ))

/-- Unfolding equation for `ftrAlphaWithNode`. -/
theorem ftrAlphaWithNode_def (m M : ℕ) (K δ : ℝ) (i j b : ℕ) :
    ftrAlphaWithNode m M K δ i j b =
      ((m : ℝ) ^ m * (K + 1) ^ (b + 1) * (-1 : ℝ) ^ i *
          (K * (1 + (-1 : ℝ) ^ j * δ)) ^ b * (Nat.choose (m - 1) b : ℝ) *
          ftrQuadratureIntegral M i) /
        ((K * (1 + (-1 : ℝ) ^ j * δ) + (m : ℝ)) ^ (m + b) *
          (2 * (M : ℝ) - 1) * Real.Gamma ((2 * M - i + 1 : ℕ) : ℝ) *
          Real.Gamma (i : ℝ) * Real.Gamma ((b + 1 : ℕ) : ℝ)) :=
  rfl

/-- Finite-sum FTR squared-gain expression parameterized by an arbitrary node family `δ : ℕ → ℝ`
(Eq. (7) of `arXiv:2212.06712v1`). -/
def ftrSqPDFWithNodes (m M : ℕ) (K : ℝ) (δ : ℕ → ℝ) (x : ℝ) : ℝ :=
  if 0 ≤ x then
    ∑ i ∈ Finset.Icc 1 M, ∑ j ∈ Finset.Icc 1 2, ∑ b ∈ Finset.range m,
      ftrAlphaWithNode m M K (δ i) i j b * x ^ b * Real.exp (-ftrBetaWithNode m K (δ i) j * x)
  else 0

/-- Unfolding equation for `ftrSqPDFWithNodes`. -/
theorem ftrSqPDFWithNodes_def (m M : ℕ) (K : ℝ) (δ : ℕ → ℝ) (x : ℝ) :
    ftrSqPDFWithNodes m M K δ x =
      if 0 ≤ x then
        ∑ i ∈ Finset.Icc 1 M, ∑ j ∈ Finset.Icc 1 2, ∑ b ∈ Finset.range m,
          ftrAlphaWithNode m M K (δ i) i j b * x ^ b * Real.exp (-ftrBetaWithNode m K (δ i) j * x)
      else 0 :=
  rfl

/-- Literal finite-sum FTR formula from Eq. (7) (`\label{pdf-h2-ftr}`) of `arXiv:2212.06712v1`
using `ftrNodePaper`. -/
def ftrSqPDFPaper (p : FTRChannelParams) (x : ℝ) : ℝ :=
  ftrSqPDFWithNodes p.m (ftrM p.K p.Δ) p.K (ftrNodePaper p.Δ (ftrM p.K p.Δ)) x

/-- Finite-sum Newton–Cotes FTR approximation using the Romero-Jerez nodes `ftrNodeApprox`. -/
def ftrSqPDFApprox (p : FTRChannelParams) (x : ℝ) : ℝ :=
  ftrSqPDFWithNodes p.m (ftrM p.K p.Δ) p.K (ftrNodeApprox p.Δ (ftrM p.K p.Δ)) x

/-- Vanishing of `ftrSqPDFApprox p x` for `x < 0`. -/
@[simp]
theorem ftrSqPDFApprox_of_neg (p : FTRChannelParams) {x : ℝ} (hx : x < 0) :
    ftrSqPDFApprox p x = 0 :=
  ite_eq_right (not_le.mpr hx)

private lemma prod_sub_nodes_eq_gamma {M i : ℕ} (hi : i ∈ Finset.Icc 1 (2 * M)) :
    (∏ k ∈ (Finset.Icc 1 (2 * M)).erase i, (((i : ℝ) - 1) - ((k : ℝ) - 1))) =
      (-1 : ℝ) ^ i * Real.Gamma ((2 * M - i + 1 : ℕ) : ℝ) * Real.Gamma (i : ℝ) := by
  have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
  have hi2 : i ≤ 2 * M := (Finset.mem_Icc.mp hi).2
  have hsplit : (Finset.Icc 1 (2 * M)).erase i =
      Finset.Icc 1 (i - 1) ∪ Finset.Icc (i + 1) (2 * M) := by
    ext k
    simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.Icc 1 (i - 1)) (Finset.Icc (i + 1) (2 * M)) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    rw [Finset.mem_Icc] at hk1 hk2
    omega
  rw [hsplit, Finset.prod_union hdisj]
  have hleft : (∏ k ∈ Finset.Icc 1 (i - 1), (((i : ℝ) - 1) - ((k : ℝ) - 1))) =
      Real.Gamma (i : ℝ) := by
    have hcongr : (∏ k ∈ Finset.Icc 1 (i - 1), (((i : ℝ) - 1) - ((k : ℝ) - 1))) =
        ∏ d ∈ Finset.Icc 1 (i - 1), (d : ℝ) := by
      refine Finset.prod_bij (fun k _ ↦ i - k) ?_ ?_ ?_ ?_
      · intro k hk
        rw [Finset.mem_Icc] at hk ⊢
        omega
      · intro k₁ hk₁ k₂ hk₂ heq
        rw [Finset.mem_Icc] at hk₁ hk₂
        omega
      · intro d hd
        rw [Finset.mem_Icc] at hd
        refine ⟨i - d, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k hk
        rw [Finset.mem_Icc] at hk
        rw [Nat.cast_sub (by omega)]
        ring
    have hIcc : Finset.Icc 1 (i - 1) = Finset.Ico 1 (i - 1 + 1) := by
      ext k; simp
    rw [hcongr, hIcc, ← Nat.cast_prod, Finset.prod_Ico_id_eq_factorial,
      ← Real.Gamma_nat_eq_factorial (i - 1), ← Nat.cast_add_one, Nat.sub_add_cancel hi1]
  have hright : (∏ k ∈ Finset.Icc (i + 1) (2 * M), (((i : ℝ) - 1) - ((k : ℝ) - 1))) =
      (-1 : ℝ) ^ i * Real.Gamma ((2 * M - i + 1 : ℕ) : ℝ) := by
    have hcongr : (∏ k ∈ Finset.Icc (i + 1) (2 * M), (((i : ℝ) - 1) - ((k : ℝ) - 1))) =
        ∏ d ∈ Finset.Icc 1 (2 * M - i), (-(d : ℝ)) := by
      refine Finset.prod_bij (fun k _ ↦ k - i) ?_ ?_ ?_ ?_
      · intro k hk
        rw [Finset.mem_Icc] at hk ⊢
        omega
      · intro k₁ hk₁ k₂ hk₂ heq
        rw [Finset.mem_Icc] at hk₁ hk₂
        omega
      · intro d hd
        rw [Finset.mem_Icc] at hd
        refine ⟨i + d, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k hk
        rw [Finset.mem_Icc] at hk
        rw [Nat.cast_sub (by omega)]
        ring
    have hIcc : Finset.Icc 1 (2 * M - i) = Finset.Ico 1 (2 * M - i + 1) := by
      ext k; simp
    rw [hcongr, Finset.prod_neg, hIcc, Nat.card_Ico, Nat.add_sub_cancel,
      ← Nat.cast_prod, Finset.prod_Ico_id_eq_factorial, ← Real.Gamma_nat_eq_factorial (2 * M - i)]
    push_cast
    have hsign : (-1 : ℝ) ^ (2 * M - i) = (-1 : ℝ) ^ i := by
      have h1 : (-1 : ℝ) ^ (2 * M - i) * (-1 : ℝ) ^ i = (-1 : ℝ) ^ (2 * M) := by
        rw [← pow_add, Nat.sub_add_cancel hi2]
      have h2 : (-1 : ℝ) ^ (2 * M) = 1 := by
        rw [pow_mul, neg_one_sq, one_pow]
      have h3 : (-1 : ℝ) ^ i * (-1 : ℝ) ^ i = 1 := by
        rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
      calc
        (-1 : ℝ) ^ (2 * M - i) = (-1 : ℝ) ^ (2 * M - i) * ((-1 : ℝ) ^ i * (-1 : ℝ) ^ i) := by
          rw [h3, mul_one]
        _ = ((-1 : ℝ) ^ (2 * M - i) * (-1 : ℝ) ^ i) * (-1 : ℝ) ^ i := by ring
        _ = (-1 : ℝ) ^ i := by rw [h1, h2, one_mul]
    rw [hsign]
  rw [hleft, hright]
  ring

private lemma intervalIntegral_finset_sum' {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (a b : ℝ) (h : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ u in a..b, ∑ i ∈ s, f i u) = ∑ i ∈ s, ∫ u in a..b, f i u := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert x t hx ih =>
    have hsub : ∀ i ∈ t, IntervalIntegrable (f i) volume a b :=
      fun i hi ↦ h i (Finset.mem_insert_of_mem hi)
    have ht : IntervalIntegrable (fun u ↦ ∑ i ∈ t, f i u) volume a b := by
      have hfun : (fun u ↦ ∑ i ∈ t, f i u) = ∑ i ∈ t, f i := by ext u; simp
      rw [hfun]
      exact IntervalIntegrable.sum t hsub
    simp only [Finset.sum_insert hx]
    rw [intervalIntegral.integral_add (h x (Finset.mem_insert_self x t)) ht, ih hsub]

/-- Exact partition-of-unity property of the `2M` Newton–Cotes quadrature weights:
`∑_{i=1}^{2M} w_i = 1` for every `M ≥ 1`, proved via Lagrange interpolation. -/
theorem sum_ftrWeight_eq_one {M : ℕ} (hM : 1 ≤ M) :
    ∑ i ∈ Finset.Icc 1 (2 * M), ftrWeight M i = 1 := by
  let s : Finset ℕ := Finset.Icc 1 (2 * M)
  let v : ℕ → ℝ := fun k ↦ (k : ℝ) - 1
  have hvs : Set.InjOn v s := by
    intro a _ b _ hab
    simp only [v, sub_left_inj, Nat.cast_inj] at hab
    exact hab
  have hs_ne : s.Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  have hsum_poly : ∑ i ∈ s, Lagrange.basis s v i = 1 := Lagrange.sum_basis hvs hs_ne
  have h2M1_pos : (0 : ℝ) < 2 * (M : ℝ) - 1 := by
    have : (1 : ℝ) ≤ M := Nat.one_le_cast.mpr hM
    linarith
  have hterm : ∀ i ∈ s, (2 * (M : ℝ) - 1) * ftrWeight M i =
      ∫ u in (0 : ℝ)..(2 * (M : ℝ) - 1), (Lagrange.basis s v i).eval u := by
    intro i hi
    have hbasis_eval : ∀ u : ℝ, (Lagrange.basis s v i).eval u =
        (∏ k ∈ s.erase i, (u - (k : ℝ) + 1)) /
          ((-1 : ℝ) ^ i * Real.Gamma ((2 * M - i + 1 : ℕ) : ℝ) * Real.Gamma (i : ℝ)) := by
      intro u
      rw [Lagrange.basis, Polynomial.eval_prod]
      simp only [Lagrange.basisDivisor, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C, v]
      rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib,
        prod_sub_nodes_eq_gamma hi, div_eq_inv_mul]
      refine congrArg (_ * ·) (Finset.prod_congr rfl fun k _ ↦ ?_)
      ring
    simp_rw [hbasis_eval, intervalIntegral.integral_div, ftrWeight, ftrQuadratureIntegral]
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hgam1 : Real.Gamma ((2 * M - i + 1 : ℕ) : ℝ) ≠ 0 :=
      (Real.Gamma_pos_of_pos (Nat.cast_pos.mpr (Nat.succ_pos _))).ne'
    have hgam2 : Real.Gamma (i : ℝ) ≠ 0 :=
      (Real.Gamma_pos_of_pos (Nat.cast_pos.mpr hi1)).ne'
    have h2M1 : 2 * (M : ℝ) - 1 ≠ 0 := h2M1_pos.ne'
    field_simp
    have hsq : ((-1 : ℝ) ^ i) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm i 2, pow_mul, neg_one_sq, one_pow]
    rw [hsq, one_mul]
  have hsum_int : (2 * (M : ℝ) - 1) * ∑ i ∈ s, ftrWeight M i =
      2 * (M : ℝ) - 1 := by
    rw [Finset.mul_sum, Finset.sum_congr rfl hterm,
      ← intervalIntegral_finset_sum' s (fun i u ↦ (Lagrange.basis s v i).eval u)
        0 (2 * (M : ℝ) - 1) fun i _ ↦ (Lagrange.basis s v i).continuous.intervalIntegrable _ _]
    have heval_sum : ∀ u : ℝ, (∑ i ∈ s, (Lagrange.basis s v i).eval u) = 1 := by
      intro u
      rw [← Polynomial.eval_finsetSum, hsum_poly, Polynomial.eval_one]
    simp_rw [heval_sum, intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one]
  exact mul_left_cancel₀ h2M1_pos.ne' (by simpa using hsum_int)

private lemma ftrQuadratureIntegral_symm {M i : ℕ} (hM : 1 ≤ M) (hi : i ∈ Finset.Icc 1 (2 * M)) :
    ftrQuadratureIntegral M (2 * M + 1 - i) = -ftrQuadratureIntegral M i := by
  have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
  have hi2 : i ≤ 2 * M := (Finset.mem_Icc.mp hi).2
  unfold ftrQuadratureIntegral
  have hsub := @intervalIntegral.integral_comp_sub_left ℝ _ _ 0 (2 * (M : ℝ) - 1)
    (fun u : ℝ ↦ ∏ k ∈ (Finset.Icc 1 (2 * M)).erase (2 * M + 1 - i), (u - (k : ℝ) + 1))
    (2 * (M : ℝ) - 1)
  simp only [sub_zero, sub_self] at hsub
  rw [← hsub]
  have hprod : ∀ v : ℝ,
      (∏ k ∈ (Finset.Icc 1 (2 * M)).erase (2 * M + 1 - i),
        ((2 * (M : ℝ) - 1 - v) - (k : ℝ) + 1)) =
      -(∏ k ∈ (Finset.Icc 1 (2 * M)).erase i, (v - (k : ℝ) + 1)) := by
    intro v
    have hbij : (∏ k ∈ (Finset.Icc 1 (2 * M)).erase (2 * M + 1 - i),
        ((2 * (M : ℝ) - 1 - v) - (k : ℝ) + 1)) =
        ∏ k' ∈ (Finset.Icc 1 (2 * M)).erase i, (-(v - (k' : ℝ) + 1)) := by
      refine Finset.prod_bij (fun k _ ↦ 2 * M + 1 - k) ?_ ?_ ?_ ?_
      · intro k hk
        rw [Finset.mem_erase, Finset.mem_Icc] at hk ⊢
        omega
      · intro k₁ hk₁ k₂ hk₂ heq
        rw [Finset.mem_erase, Finset.mem_Icc] at hk₁ hk₂
        omega
      · intro k' hk'
        rw [Finset.mem_erase, Finset.mem_Icc] at hk'
        refine ⟨2 * M + 1 - k',
          Finset.mem_erase.mpr ⟨by omega, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩, by omega⟩
      · intro k hk
        rw [Finset.mem_erase, Finset.mem_Icc] at hk
        rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
        ring
    have hIcc : Finset.Icc 1 (2 * M) = Finset.Ico 1 (2 * M + 1) := by
      ext k; simp
    rw [hbij, Finset.prod_neg, Finset.card_erase_of_mem hi, hIcc,
      Nat.card_Ico, Nat.add_sub_cancel]
    have hodd : (-1 : ℝ) ^ (2 * M - 1) = -1 := by
      have h1 : (-1 : ℝ) ^ (2 * M - 1) * (-1 : ℝ) = (-1 : ℝ) ^ (2 * M) := by
        have hpos : 1 ≤ 2 * M := by omega
        calc
          (-1 : ℝ) ^ (2 * M - 1) * (-1 : ℝ)
            = (-1 : ℝ) ^ (2 * M - 1) * (-1 : ℝ) ^ 1 := by rw [pow_one]
          _ = (-1 : ℝ) ^ (2 * M - 1 + 1) := (pow_add _ _ _).symm
          _ = (-1 : ℝ) ^ (2 * M) := by rw [Nat.sub_add_cancel hpos]
      have h2 : (-1 : ℝ) ^ (2 * M) = 1 := by rw [pow_mul, neg_one_sq, one_pow]
      linarith
    rw [hodd, neg_one_mul]
  simp_rw [hprod, intervalIntegral.integral_neg]

private lemma ftrWeight_symm {M i : ℕ} (hM : 1 ≤ M) (hi : i ∈ Finset.Icc 1 (2 * M)) :
    ftrWeight M (2 * M + 1 - i) = ftrWeight M i := by
  have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
  have hi2 : i ≤ 2 * M := (Finset.mem_Icc.mp hi).2
  unfold ftrWeight
  rw [ftrQuadratureIntegral_symm hM hi]
  have hgam_eq1 : 2 * M - (2 * M + 1 - i) + 1 = i := by omega
  have hgam_eq2 : 2 * M + 1 - i = 2 * M - i + 1 := by omega
  have hsign : (-1 : ℝ) ^ (2 * M + 1 - i) = -((-1 : ℝ) ^ i) := by
    have h1 : (-1 : ℝ) ^ (2 * M + 1 - i) * (-1 : ℝ) ^ i = (-1 : ℝ) ^ (2 * M + 1) := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    have h2 : (-1 : ℝ) ^ (2 * M + 1) = -1 := by
      rw [pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul]
    have h3 : (-1 : ℝ) ^ i * (-1 : ℝ) ^ i = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    calc
      (-1 : ℝ) ^ (2 * M + 1 - i) =
          (-1 : ℝ) ^ (2 * M + 1 - i) * ((-1 : ℝ) ^ i * (-1 : ℝ) ^ i) := by rw [h3, mul_one]
      _ = ((-1 : ℝ) ^ (2 * M + 1 - i) * (-1 : ℝ) ^ i) * (-1 : ℝ) ^ i := by ring
      _ = -((-1 : ℝ) ^ i) := by rw [h1, h2, neg_one_mul]
  rw [hgam_eq1, hsign, hgam_eq2]
  ring

private lemma ftr_inner_b_integral {m M : ℕ} (hm : 1 ≤ m) {K δ : ℝ}
    (hK : 0 ≤ K) (hδ : |δ| ≤ 1) (i j : ℕ) :
    (∑ b ∈ Finset.range m,
      ftrAlphaWithNode m M K δ i j b *
        ∫ x in Set.Ioi (0 : ℝ), x ^ b * Real.exp (-ftrBetaWithNode m K δ j * x)) =
      ftrWeight M i := by
  have h1d : 0 ≤ 1 + (-1 : ℝ) ^ j * δ := by
    rcases neg_one_pow_eq_or ℝ j with hj | hj <;> rw [hj] <;> linarith [abs_le.mp hδ]
  have hc_nn : 0 ≤ K * (1 + (-1 : ℝ) ^ j * δ) := mul_nonneg hK h1d
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hden_pos : 0 < K * (1 + (-1 : ℝ) ^ j * δ) + (m : ℝ) := by linarith
  have hK1_pos : 0 < K + 1 := by linarith
  have hbeta_pos : 0 < ftrBetaWithNode m K δ j := by
    rw [ftrBetaWithNode]
    exact div_pos (mul_pos hK1_pos hm_pos) hden_pos
  have hterm : ∀ b ∈ Finset.range m,
      ftrAlphaWithNode m M K δ i j b *
        ∫ x in Set.Ioi (0 : ℝ), x ^ b * Real.exp (-ftrBetaWithNode m K δ j * x) =
      ftrWeight M i *
        ((Nat.choose (m - 1) b : ℝ) * (K * (1 + (-1 : ℝ) ^ j * δ)) ^ b *
          (m : ℝ) ^ (m - 1 - b) / (K * (1 + (-1 : ℝ) ^ j * δ) + (m : ℝ)) ^ (m - 1)) := by
    intro b hb
    have hb_lt : b < m := Finset.mem_range.mp hb
    rw [integral_pow_mul_exp_neg_Ioi b hbeta_pos]
    unfold ftrAlphaWithNode ftrBetaWithNode ftrWeight
    have hgam_b : Real.Gamma ((b + 1 : ℕ) : ℝ) = (Nat.factorial b : ℝ) := by
      push_cast
      exact Real.Gamma_nat_eq_factorial b
    have hfac : (Nat.factorial b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero b)
    have hK1_ne : (K + 1) ^ (b + 1) ≠ 0 := (pow_pos hK1_pos _).ne'
    have hden_ne : K * (1 + (-1 : ℝ) ^ j * δ) + (m : ℝ) ≠ 0 := hden_pos.ne'
    have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
    have hmpow : (m : ℝ) ^ m = (m : ℝ) ^ (m - 1 - b) * (m : ℝ) ^ (b + 1) := by
      rw [← pow_add, show m - 1 - b + (b + 1) = m by omega]
    have hdenpow : (K * (1 + (-1 : ℝ) ^ j * δ) + (m : ℝ)) ^ (m + b) =
        (K * (1 + (-1 : ℝ) ^ j * δ) + (m : ℝ)) ^ (m - 1) *
          (K * (1 + (-1 : ℝ) ^ j * δ) + (m : ℝ)) ^ (b + 1) := by
      rw [← pow_add, show m - 1 + (b + 1) = m + b by omega]
    rw [hgam_b, div_pow, mul_pow, hmpow, hdenpow]
    field_simp
    rw [mul_pow]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← Finset.sum_div]
  have hbin := add_pow (K * (1 + (-1 : ℝ) ^ j * δ)) (m : ℝ) (m - 1)
  have hsum : ∑ b ∈ Finset.range m,
      (Nat.choose (m - 1) b : ℝ) * (K * (1 + (-1 : ℝ) ^ j * δ)) ^ b * (m : ℝ) ^ (m - 1 - b) =
      (K * (1 + (-1 : ℝ) ^ j * δ) + (m : ℝ)) ^ (m - 1) := by
    nth_rw 1 [← Nat.sub_add_cancel hm]
    rw [hbin]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    ring
  rw [hsum, div_self (pow_pos hden_pos _).ne', mul_one]

private lemma integrableOn_finset_sum' {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (h : ∀ i ∈ s, IntegrableOn (f i) (Set.Ioi 0) volume) :
    IntegrableOn (fun x ↦ ∑ i ∈ s, f i x) (Set.Ioi 0) volume := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum' {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (h : ∀ i ∈ s, IntegrableOn (f i) (Set.Ioi 0) volume) :
    ∫ x in Set.Ioi (0 : ℝ), (∑ i ∈ s, f i x) =
      ∑ i ∈ s, ∫ x in Set.Ioi (0 : ℝ), f i x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (h a (Finset.mem_insert_self a s))
      (integrableOn_finset_sum' s f fun i hi ↦ h i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)]

/-- Integrability and unit total integral `∫_0^∞ f(x) dx = 1` for any bounded-node
Newton–Cotes FTR finite sum (covering both `ftrSqPDFApprox` and `ftrSqPDFPaper`). -/
theorem integral_ftrSqPDFWithNodes_eq_one {m M : ℕ} (hm : 1 ≤ m) (hM : 1 ≤ M)
    {K : ℝ} (hK : 0 ≤ K) {δ : ℕ → ℝ}
    (hδ_bound : ∀ i ∈ Finset.Icc 1 M, |δ i| ≤ 1) :
    IntegrableOn (ftrSqPDFWithNodes m M K δ) (Set.Ioi 0) volume ∧
      ∫ x in Set.Ioi (0 : ℝ), ftrSqPDFWithNodes m M K δ x = 1 := by
  have hbeta_pos : ∀ i ∈ Finset.Icc 1 M, ∀ j ∈ Finset.Icc 1 2,
      0 < ftrBetaWithNode m K (δ i) j := by
    intro i hi j _
    have h1d : 0 ≤ 1 + (-1 : ℝ) ^ j * δ i := by
      rcases neg_one_pow_eq_or ℝ j with hj | hj <;> rw [hj] <;>
        linarith [abs_le.mp (hδ_bound i hi)]
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    rw [ftrBetaWithNode]
    exact div_pos (mul_pos (by linarith) hm_pos) (by nlinarith)
  have hint : IntegrableOn (ftrSqPDFWithNodes m M K δ) (Set.Ioi 0) volume := by
    refine (integrableOn_finset_sum' (Finset.Icc 1 M)
      (fun i x ↦ ∑ j ∈ Finset.Icc 1 2, ∑ b ∈ Finset.range m,
        ftrAlphaWithNode m M K (δ i) i j b *
          (x ^ b * Real.exp (-ftrBetaWithNode m K (δ i) j * x))) fun i hi ↦
      integrableOn_finset_sum' (Finset.Icc 1 2) _ fun j hj ↦
        integrableOn_finset_sum' (Finset.range m) _ fun b _ ↦
          (integrableOn_pow_mul_exp_neg_Ioi b (hbeta_pos i hi j hj)).const_mul _).congr ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ ?_
    rw [ftrSqPDFWithNodes, ite_eq_left hx.le]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun b _ ↦ ?_
    ring
  refine ⟨hint, ?_⟩
  have hcongr : ∫ x in Set.Ioi (0 : ℝ), ftrSqPDFWithNodes m M K δ x =
      ∫ x in Set.Ioi (0 : ℝ),
        ∑ i ∈ Finset.Icc 1 M, ∑ j ∈ Finset.Icc 1 2, ∑ b ∈ Finset.range m,
          ftrAlphaWithNode m M K (δ i) i j b *
            (x ^ b * Real.exp (-ftrBetaWithNode m K (δ i) j * x)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    rw [ftrSqPDFWithNodes, ite_eq_left hx.le]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun b _ ↦ ?_
    ring
  rw [hcongr, integral_finset_sum' _ _ fun i hi ↦
    integrableOn_finset_sum' _ _ fun j hj ↦ integrableOn_finset_sum' _ _ fun b _ ↦
      (integrableOn_pow_mul_exp_neg_Ioi b (hbeta_pos i hi j hj)).const_mul _]
  have hsum_ij : ∑ i ∈ Finset.Icc 1 M,
      (∫ x in Set.Ioi (0 : ℝ), ∑ j ∈ Finset.Icc 1 2, ∑ b ∈ Finset.range m,
        ftrAlphaWithNode m M K (δ i) i j b *
          (x ^ b * Real.exp (-ftrBetaWithNode m K (δ i) j * x))) =
      ∑ i ∈ Finset.Icc 1 M, 2 * ftrWeight M i := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [integral_finset_sum' _ _ fun j hj ↦
      integrableOn_finset_sum' _ _ fun b _ ↦
        (integrableOn_pow_mul_exp_neg_Ioi b (hbeta_pos i hi j hj)).const_mul _]
    have hsum_j : ∑ j ∈ Finset.Icc 1 2,
        (∫ x in Set.Ioi (0 : ℝ), ∑ b ∈ Finset.range m,
          ftrAlphaWithNode m M K (δ i) i j b *
            (x ^ b * Real.exp (-ftrBetaWithNode m K (δ i) j * x))) =
        ∑ j ∈ Finset.Icc 1 2, ftrWeight M i := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [integral_finset_sum' _ _ fun b _ ↦
        (integrableOn_pow_mul_exp_neg_Ioi b (hbeta_pos i hi j hj)).const_mul _]
      simp_rw [integral_const_mul]
      exact ftr_inner_b_integral hm hK (hδ_bound i hi) i j
    rw [hsum_j]
    simp [two_mul]
  rw [hsum_ij]
  have hsplit_2M : ∑ i ∈ Finset.Icc 1 (2 * M), ftrWeight M i =
      (∑ i ∈ Finset.Icc 1 M, ftrWeight M i) + ∑ i ∈ Finset.Icc (M + 1) (2 * M), ftrWeight M i := by
    have hunion : Finset.Icc 1 (2 * M) = Finset.Icc 1 M ∪ Finset.Icc (M + 1) (2 * M) := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_union]
      omega
    have hdisj : Disjoint (Finset.Icc 1 M) (Finset.Icc (M + 1) (2 * M)) := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      rw [Finset.mem_Icc] at hi1 hi2
      omega
    rw [hunion, Finset.sum_union hdisj]
  have hsymm_sum : ∑ i ∈ Finset.Icc (M + 1) (2 * M), ftrWeight M i =
      ∑ i ∈ Finset.Icc 1 M, ftrWeight M i := by
    refine Finset.sum_bij (fun i _ ↦ 2 * M + 1 - i) ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_Icc] at hi ⊢
      omega
    · intro i₁ hi₁ i₂ hi₂ heq
      rw [Finset.mem_Icc] at hi₁ hi₂
      omega
    · intro j hj
      rw [Finset.mem_Icc] at hj
      refine ⟨2 * M + 1 - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro i hi
      rw [Finset.mem_Icc] at hi
      exact (ftrWeight_symm hM (Finset.mem_Icc.mpr ⟨by omega, hi.2⟩)).symm
  have hdouble : (∑ i ∈ Finset.Icc 1 M, 2 * ftrWeight M i) =
      ∑ i ∈ Finset.Icc 1 (2 * M), ftrWeight M i := by
    rw [hsplit_2M, hsymm_sum, ← Finset.mul_sum, two_mul]
  rw [hdouble, sum_ftrWeight_eq_one hM]

/-- The Romero-Jerez Newton–Cotes finite-sum FTR density `ftrSqPDFApprox p` integrates to `1`
on `(0, ∞)` for every `p : FTRChannelParams`. -/
theorem integral_ftrSqPDFApprox_eq_one (p : FTRChannelParams) :
    ∫ x in Set.Ioi (0 : ℝ), ftrSqPDFApprox p x = 1 :=
  (integral_ftrSqPDFWithNodes_eq_one p.hm (one_le_ftrM p.K p.Δ) p.K_pos.le
    (fun i _ ↦ by
      rw [ftrNodeApprox, abs_mul, abs_of_nonneg p.delta_nonneg]
      exact (mul_le_of_le_one_right p.delta_nonneg (Real.abs_cos_le_one _)).trans
        p.delta_le_one)).2

/-- The literal finite-sum expression `ftrSqPDFPaper p` (Eq. (7)) integrates to `1` on `(0, ∞)`. -/
theorem integral_ftrSqPDFPaper_eq_one (p : FTRChannelParams) :
    ∫ x in Set.Ioi (0 : ℝ), ftrSqPDFPaper p x = 1 :=
  (integral_ftrSqPDFWithNodes_eq_one p.hm (one_le_ftrM p.K p.Δ) p.K_pos.le
    (fun i _ ↦ by
      rw [ftrNodePaper, abs_div, abs_mul, abs_of_nonneg p.delta_nonneg]
      have h2M1 : (1 : ℝ) ≤ 2 * (ftrM p.K p.Δ : ℝ) - 1 := by
        have : (1 : ℝ) ≤ ftrM p.K p.Δ := Nat.one_le_cast.mpr (one_le_ftrM p.K p.Δ)
        linarith
      have hden_pos : (0 : ℝ) < 2 * (ftrM p.K p.Δ : ℝ) - 1 := by linarith
      rw [abs_of_pos hden_pos, div_le_one hden_pos]
      exact ((mul_le_of_le_one_right p.delta_nonneg (Real.abs_cos_le_one _)).trans
        p.delta_le_one).trans h2M1)).2

private def evalCoeffs : List ℝ → ℝ → ℝ
  | [], _ => 0
  | a :: as, u => a + u * evalCoeffs as u

private def addCoeffs : List ℝ → List ℝ → List ℝ
  | [], bs => bs
  | as, [] => as
  | a :: as, b :: bs => (a + b) :: addCoeffs as bs

private def scaleCoeffs (k : ℝ) : List ℝ → List ℝ
  | [] => []
  | a :: as => (k * a) :: scaleCoeffs k as

private def mulLinearCoeffs (c : ℝ) (as : List ℝ) : List ℝ :=
  addCoeffs (0 :: as) (scaleCoeffs (-c) as)

private def intCoeffs (a b : ℝ) : List ℝ → ℕ → ℝ
  | [], _ => 0
  | c :: cs, k => c * (b ^ k - a ^ k) / (k : ℝ) + intCoeffs a b cs (k + 1)

private lemma continuous_evalCoeffs (as : List ℝ) : Continuous (evalCoeffs as) := by
  induction as with
  | nil =>
    have h : evalCoeffs [] = fun _ : ℝ ↦ (0 : ℝ) := rfl
    rw [h]
    exact continuous_const
  | cons a as ih =>
    have h : evalCoeffs (a :: as) = fun u : ℝ ↦ a + u * evalCoeffs as u := rfl
    rw [h]
    exact continuous_const.add (continuous_id.mul ih)

private lemma evalCoeffs_add (as bs : List ℝ) (u : ℝ) :
    evalCoeffs (addCoeffs as bs) u = evalCoeffs as u + evalCoeffs bs u := by
  induction as generalizing bs with
  | nil => simp [addCoeffs, evalCoeffs]
  | cons a as ih =>
    cases bs with
    | nil => simp [addCoeffs, evalCoeffs]
    | cons b bs =>
      simp only [addCoeffs, evalCoeffs, ih bs]
      ring

private lemma evalCoeffs_scale (k : ℝ) (as : List ℝ) (u : ℝ) :
    evalCoeffs (scaleCoeffs k as) u = k * evalCoeffs as u := by
  induction as with
  | nil => simp [scaleCoeffs, evalCoeffs]
  | cons a as ih =>
    simp only [scaleCoeffs, evalCoeffs, ih]
    ring

private lemma evalCoeffs_mulLinear (c : ℝ) (as : List ℝ) (u : ℝ) :
    (u - c) * evalCoeffs as u = evalCoeffs (mulLinearCoeffs c as) u := by
  rw [mulLinearCoeffs, evalCoeffs_add, evalCoeffs_scale]
  simp only [evalCoeffs, zero_add]
  ring

private lemma integral_evalCoeffs (a b : ℝ) (as : List ℝ) :
    (∫ u in a..b, evalCoeffs as u) = intCoeffs a b as 1 := by
  have hgen : ∀ (k : ℕ) (hk : 1 ≤ k),
      (∫ u in a..b, u ^ (k - 1) * evalCoeffs as u) = intCoeffs a b as k := by
    intro k hk
    induction as generalizing k with
    | nil => simp [evalCoeffs, intCoeffs]
    | cons c cs ih =>
      have hcongr : (fun u : ℝ ↦ u ^ (k - 1) * evalCoeffs (c :: cs) u) =
          fun u : ℝ ↦ c * u ^ (k - 1) + u ^ ((k + 1) - 1) * evalCoeffs cs u := by
        ext u
        simp only [evalCoeffs, Nat.add_sub_cancel]
        have hpow : u ^ k = u ^ (k - 1) * u := by
          nth_rw 1 [← Nat.sub_add_cancel hk, pow_add, pow_one]
        rw [hpow]
        ring
      have hcont₁ : Continuous fun u : ℝ ↦ c * u ^ (k - 1) :=
        continuous_const.mul (continuous_pow (k - 1))
      have hcont₂ : Continuous fun u : ℝ ↦ u ^ ((k + 1) - 1) * evalCoeffs cs u :=
        (continuous_pow ((k + 1) - 1)).mul (continuous_evalCoeffs cs)
      rw [hcongr, intervalIntegral.integral_add (hcont₁.intervalIntegrable a b)
        (hcont₂.intervalIntegrable a b),
        intervalIntegral.integral_const_mul, integral_pow, Nat.sub_add_cancel hk,
        ih (k + 1) (by omega), intCoeffs]
      have hk1 : ((k - 1 : ℕ) : ℝ) + 1 = k := by
        exact_mod_cast Nat.sub_add_cancel hk
      rw [hk1]
      ring
  simpa using hgen 1 le_rfl

private def prodCoeffs : List ℕ → List ℝ
  | [] => [1]
  | k :: ks => mulLinearCoeffs ((k : ℝ) - 1) (prodCoeffs ks)

private lemma prod_list_eq_evalCoeffs (ks : List ℕ) (hnd : ks.Nodup) (u : ℝ) :
    (∏ k ∈ ks.toFinset, (u - (k : ℝ) + 1)) = evalCoeffs (prodCoeffs ks) u := by
  induction ks generalizing u with
  | nil => simp [prodCoeffs, evalCoeffs]
  | cons k ks ih =>
    rw [List.nodup_cons] at hnd
    rw [List.toFinset_cons, Finset.prod_insert (by simpa using hnd.1),
      ih hnd.2 u, prodCoeffs, ← evalCoeffs_mulLinear]
    ring

private lemma ftrWeight_eval_M1_to_M4 :
    (ftrWeight 1 1 = 1 / 2) ∧
    (ftrWeight 2 1 = 1 / 8 ∧ ftrWeight 2 2 = 3 / 8) ∧
    (ftrWeight 3 1 = 19 / 288 ∧ ftrWeight 3 2 = 75 / 288 ∧ ftrWeight 3 3 = 50 / 288) ∧
    (ftrWeight 4 1 = 751 / 17280 ∧ ftrWeight 4 2 = 3577 / 17280 ∧
      ftrWeight 4 3 = 1323 / 17280 ∧ ftrWeight 4 4 = 2989 / 17280) := by
  have hs11 : (Finset.Icc 1 (2 * 1)).erase 1 = ([2] : List ℕ).toFinset := by decide
  have hs21 : (Finset.Icc 1 (2 * 2)).erase 1 = ([2, 3, 4] : List ℕ).toFinset := by decide
  have hs22 : (Finset.Icc 1 (2 * 2)).erase 2 = ([1, 3, 4] : List ℕ).toFinset := by decide
  have hs31 : (Finset.Icc 1 (2 * 3)).erase 1 = ([2, 3, 4, 5, 6] : List ℕ).toFinset := by decide
  have hs32 : (Finset.Icc 1 (2 * 3)).erase 2 = ([1, 3, 4, 5, 6] : List ℕ).toFinset := by decide
  have hs33 : (Finset.Icc 1 (2 * 3)).erase 3 = ([1, 2, 4, 5, 6] : List ℕ).toFinset := by decide
  have hs41 : (Finset.Icc 1 (2 * 4)).erase 1 =
      ([2, 3, 4, 5, 6, 7, 8] : List ℕ).toFinset := by decide
  have hs42 : (Finset.Icc 1 (2 * 4)).erase 2 =
      ([1, 3, 4, 5, 6, 7, 8] : List ℕ).toFinset := by decide
  have hs43 : (Finset.Icc 1 (2 * 4)).erase 3 =
      ([1, 2, 4, 5, 6, 7, 8] : List ℕ).toFinset := by decide
  have hs44 : (Finset.Icc 1 (2 * 4)).erase 4 =
      ([1, 2, 3, 5, 6, 7, 8] : List ℕ).toFinset := by decide
  refine ⟨?_, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · unfold ftrWeight ftrQuadratureIntegral
    rw [hs11]
    simp_rw [prod_list_eq_evalCoeffs [2] (by decide), integral_evalCoeffs]
    norm_num [prodCoeffs, intCoeffs, mulLinearCoeffs, addCoeffs, scaleCoeffs]
  · unfold ftrWeight ftrQuadratureIntegral
    rw [hs21]
    simp_rw [prod_list_eq_evalCoeffs [2, 3, 4] (by decide), integral_evalCoeffs]
    norm_num [prodCoeffs, intCoeffs, mulLinearCoeffs, addCoeffs, scaleCoeffs]
  · unfold ftrWeight ftrQuadratureIntegral
    rw [hs22]
    simp_rw [prod_list_eq_evalCoeffs [1, 3, 4] (by decide), integral_evalCoeffs]
    norm_num [prodCoeffs, intCoeffs, mulLinearCoeffs, addCoeffs, scaleCoeffs]
  · unfold ftrWeight ftrQuadratureIntegral
    rw [hs31]
    simp_rw [prod_list_eq_evalCoeffs [2, 3, 4, 5, 6] (by decide), integral_evalCoeffs]
    norm_num [prodCoeffs, intCoeffs, mulLinearCoeffs, addCoeffs, scaleCoeffs]
  · unfold ftrWeight ftrQuadratureIntegral
    rw [hs32]
    simp_rw [prod_list_eq_evalCoeffs [1, 3, 4, 5, 6] (by decide), integral_evalCoeffs]
    norm_num [prodCoeffs, intCoeffs, mulLinearCoeffs, addCoeffs, scaleCoeffs]
  · unfold ftrWeight ftrQuadratureIntegral
    rw [hs33]
    simp_rw [prod_list_eq_evalCoeffs [1, 2, 4, 5, 6] (by decide), integral_evalCoeffs]
    norm_num [prodCoeffs, intCoeffs, mulLinearCoeffs, addCoeffs, scaleCoeffs]
  · unfold ftrWeight ftrQuadratureIntegral
    rw [hs41]
    simp_rw [prod_list_eq_evalCoeffs [2, 3, 4, 5, 6, 7, 8] (by decide), integral_evalCoeffs]
    norm_num [prodCoeffs, intCoeffs, mulLinearCoeffs, addCoeffs, scaleCoeffs]
  · unfold ftrWeight ftrQuadratureIntegral
    rw [hs42]
    simp_rw [prod_list_eq_evalCoeffs [1, 3, 4, 5, 6, 7, 8] (by decide), integral_evalCoeffs]
    norm_num [prodCoeffs, intCoeffs, mulLinearCoeffs, addCoeffs, scaleCoeffs]
  · unfold ftrWeight ftrQuadratureIntegral
    rw [hs43]
    simp_rw [prod_list_eq_evalCoeffs [1, 2, 4, 5, 6, 7, 8] (by decide), integral_evalCoeffs]
    norm_num [prodCoeffs, intCoeffs, mulLinearCoeffs, addCoeffs, scaleCoeffs]
  · unfold ftrWeight ftrQuadratureIntegral
    rw [hs44]
    simp_rw [prod_list_eq_evalCoeffs [1, 2, 3, 5, 6, 7, 8] (by decide), integral_evalCoeffs]
    norm_num [prodCoeffs, intCoeffs, mulLinearCoeffs, addCoeffs, scaleCoeffs]

/-- Nonnegativity of all closed Newton–Cotes weights `ftrWeight M i` for `1 ≤ M ≤ 4`
(corresponding to 2-, 4-, 6-, and 8-point Newton–Cotes quadrature rules). -/
theorem ftrWeight_nonneg_of_le_four {M i : ℕ} (hM1 : 1 ≤ M) (hM4 : M ≤ 4)
    (hi1 : 1 ≤ i) (hi2 : i ≤ 2 * M) : 0 ≤ ftrWeight M i := by
  obtain ⟨h11, ⟨h21, h22⟩, ⟨h31, h32, h33⟩, ⟨h41, h42, h43, h44⟩⟩ := ftrWeight_eval_M1_to_M4
  interval_cases M
  · interval_cases i
    · linarith
    · rw [show (2 : ℕ) = 2 * 1 + 1 - 1 by rfl,
        ftrWeight_symm le_rfl (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)]
      linarith
  · interval_cases i
    · linarith
    · linarith
    · rw [show (3 : ℕ) = 2 * 2 + 1 - 2 by rfl,
        ftrWeight_symm (by omega) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)]
      linarith
    · rw [show (4 : ℕ) = 2 * 2 + 1 - 1 by rfl,
        ftrWeight_symm (by omega) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)]
      linarith
  · interval_cases i
    · linarith
    · linarith
    · linarith
    · rw [show (4 : ℕ) = 2 * 3 + 1 - 3 by rfl,
        ftrWeight_symm (by omega) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)]
      linarith
    · rw [show (5 : ℕ) = 2 * 3 + 1 - 2 by rfl,
        ftrWeight_symm (by omega) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)]
      linarith
    · rw [show (6 : ℕ) = 2 * 3 + 1 - 1 by rfl,
        ftrWeight_symm (by omega) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)]
      linarith
  · interval_cases i
    · linarith
    · linarith
    · linarith
    · linarith
    · rw [show (5 : ℕ) = 2 * 4 + 1 - 4 by rfl,
        ftrWeight_symm (by omega) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)]
      linarith
    · rw [show (6 : ℕ) = 2 * 4 + 1 - 3 by rfl,
        ftrWeight_symm (by omega) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)]
      linarith
    · rw [show (7 : ℕ) = 2 * 4 + 1 - 2 by rfl,
        ftrWeight_symm (by omega) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)]
      linarith
    · rw [show (8 : ℕ) = 2 * 4 + 1 - 1 by rfl,
        ftrWeight_symm (by omega) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)]
      linarith

private lemma ftrAlphaWithNode_eq_ftrWeight_mul (m M : ℕ) (K δ : ℝ) (i j b : ℕ) :
    ftrAlphaWithNode m M K δ i j b =
      ftrWeight M i *
        ((m : ℝ) ^ m * (K + 1) ^ (b + 1) * (K * (1 + (-1 : ℝ) ^ j * δ)) ^ b *
          (Nat.choose (m - 1) b : ℝ) /
          ((K * (1 + (-1 : ℝ) ^ j * δ) + (m : ℝ)) ^ (m + b) *
            Real.Gamma ((b + 1 : ℕ) : ℝ))) := by
  unfold ftrAlphaWithNode ftrWeight
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- Nonnegativity of `ftrSqPDFApprox p x` whenever `ftrM p.K p.Δ ≤ 4`. -/
theorem ftrSqPDFApprox_nonneg_of_le_four (p : FTRChannelParams)
    (hM4 : ftrM p.K p.Δ ≤ 4) (x : ℝ) : 0 ≤ ftrSqPDFApprox p x := by
  by_cases hx : 0 ≤ x
  swap
  · simp [ftrSqPDFApprox, ftrSqPDFWithNodes, hx]
  simp only [ftrSqPDFApprox, ftrSqPDFWithNodes, hx, ↓reduceIte]
  refine Finset.sum_nonneg fun i hi ↦ Finset.sum_nonneg fun j _ ↦
    Finset.sum_nonneg fun b _ ↦ ?_
  have hi' := Finset.mem_Icc.mp hi
  have hw := ftrWeight_nonneg_of_le_four (one_le_ftrM p.K p.Δ) hM4 hi'.1 (by omega)
  have hδ : |ftrNodeApprox p.Δ (ftrM p.K p.Δ) i| ≤ 1 := by
    rw [ftrNodeApprox, abs_mul, abs_of_nonneg p.delta_nonneg]
    exact (mul_le_of_le_one_right p.delta_nonneg (Real.abs_cos_le_one _)).trans p.delta_le_one
  have h1d : 0 ≤ 1 + (-1 : ℝ) ^ j * ftrNodeApprox p.Δ (ftrM p.K p.Δ) i := by
    rcases neg_one_pow_eq_or ℝ j with hj | hj <;> rw [hj] <;> linarith [abs_le.mp hδ]
  have hc_nn : 0 ≤ p.K * (1 + (-1 : ℝ) ^ j * ftrNodeApprox p.Δ (ftrM p.K p.Δ) i) :=
    mul_nonneg p.K_pos.le h1d
  have hden_pos : 0 < p.K * (1 + (-1 : ℝ) ^ j * ftrNodeApprox p.Δ (ftrM p.K p.Δ) i) + p.m := by
    linarith [p.m_pos]
  have hα_nn : 0 ≤ ftrAlphaWithNode p.m (ftrM p.K p.Δ) p.K
      (ftrNodeApprox p.Δ (ftrM p.K p.Δ) i) i j b := by
    rw [ftrAlphaWithNode_eq_ftrWeight_mul]
    refine mul_nonneg hw (div_nonneg ?_ ?_)
    · positivity [p.m_pos, p.K_pos, hc_nn]
    · exact mul_nonneg (pow_nonneg hden_pos.le _)
        (Real.Gamma_pos_of_pos (Nat.cast_pos.mpr (Nat.succ_pos b))).le
  exact mul_nonneg (mul_nonneg hα_nn (pow_nonneg hx b)) (Real.exp_pos _).le

/-- Measurability of `ftrSqPDFWithNodes`. -/
theorem measurable_ftrSqPDFWithNodes (m M : ℕ) (K : ℝ) (δ : ℕ → ℝ) :
    Measurable (ftrSqPDFWithNodes m M K δ) := by
  refine Measurable.ite measurableSet_Ici ?_ measurable_const
  refine Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦
    Finset.measurable_sum _ fun b _ ↦ ?_
  exact (measurable_const.mul (measurable_id.pow_const b)).mul
    (Real.measurable_exp.comp (measurable_const.mul measurable_id))

/-- Borel measure on `ℝ` associated with the Newton–Cotes FTR finite-sum density
`ftrSqPDFApprox p`. -/
def ftrApproxSqMeasure (p : FTRChannelParams) : Measure ℝ :=
  volume.withDensity fun x ↦ ENNReal.ofReal (ftrSqPDFApprox p x)

/-- Whenever `ftrM p.K p.Δ ≤ 4`, `ftrApproxSqMeasure p` is a genuine Borel probability measure. -/
theorem isProbabilityMeasure_ftrApproxSqMeasure (p : FTRChannelParams)
    (hM4 : ftrM p.K p.Δ ≤ 4) : IsProbabilityMeasure (ftrApproxSqMeasure p) := by
  have hint_pos : IntegrableOn (ftrSqPDFApprox p) (Set.Ioi 0) volume :=
    (integral_ftrSqPDFWithNodes_eq_one p.hm (one_le_ftrM p.K p.Δ) p.K_pos.le
      (fun i _ ↦ by
        rw [ftrNodeApprox, abs_mul, abs_of_nonneg p.delta_nonneg]
        exact (mul_le_of_le_one_right p.delta_nonneg (Real.abs_cos_le_one _)).trans
          p.delta_le_one)).1
  have hint : Integrable (ftrSqPDFApprox p) volume := by
    rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
    refine ⟨?_, hint_pos⟩
    have hae : (ftrSqPDFApprox p) =ᵐ[volume.restrict (Set.Iic 0)] (0 : ℝ → ℝ) := by
      filter_upwards [ae_restrict_mem measurableSet_Iic,
        ae_restrict_of_ae (volume.ae_ne (0 : ℝ))] with x hx hne
      simp [ftrSqPDFApprox, ftrSqPDFWithNodes, not_le.mpr (lt_of_le_of_ne hx hne)]
    exact (integrableOn_zero (μ := volume) (s := Set.Iic 0)).congr_fun_ae hae.symm
  have huniv : ∫ x, ftrSqPDFApprox p x = 1 := by
    rw [← setIntegral_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)),
      setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hint.integrableOn hint.integrableOn]
    have hzero : ∫ x in Set.Iic (0 : ℝ), ftrSqPDFApprox p x = 0 := by
      have hae : (ftrSqPDFApprox p) =ᵐ[volume.restrict (Set.Iic 0)] (0 : ℝ → ℝ) := by
        filter_upwards [ae_restrict_mem measurableSet_Iic,
          ae_restrict_of_ae (volume.ae_ne (0 : ℝ))] with x hx hne
        simp [ftrSqPDFApprox, ftrSqPDFWithNodes, not_le.mpr (lt_of_le_of_ne hx hne)]
      rw [integral_congr_ae hae]
      simp
    rw [hzero, zero_add, integral_ftrSqPDFApprox_eq_one]
  refine ⟨?_⟩
  rw [ftrApproxSqMeasure, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall (ftrSqPDFApprox_nonneg_of_le_four p hM4)),
    huniv, ENNReal.ofReal_one]

end Papers.arxiv_2212_06712
