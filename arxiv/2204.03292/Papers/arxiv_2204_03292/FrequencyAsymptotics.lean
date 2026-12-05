module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thavamani Govindaraj, Jukka-Pekka Humaloja,
   Lassi Paunonen, "Robust Controllers for a Flexible Satellite Model", arXiv:2204.03292,
   https://arxiv.org/abs/2204.03292, DOI: https://doi.org/10.3934/mcrf.2023007. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_03292.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Bornology.Constructions

/-!
# Closed-Form Beam Boundary Value Solutions and High-Frequency Transfer Asymptotics

This module formalizes the complex dispersion root `α(ω)`, the trigonometric-hyperbolic boundary
determinants and coefficients, the explicit smooth classical solutions `(f_r, g_r)` of the right
solar-panel boundary value problem (`arXiv:2204.03292`) under standard Lean axioms, the
closed-form beam transfer operators `P_r(iω)` and `P_b(iω)` with linear high-frequency
growth bounds and zero-frequency invertibility, and the high-frequency sensitivity lower bounds for
`Q_1(ω)`, `Q_2(ω)`, and `\tilde{Q}_1(ω)` yielding uniform invertibility of `I + P_b(iω) P_c(iω)`.

## Source correspondence
* `GovHum22-updated.tex`:
  - Section 3, Lemma 3.5 (, , , ,
    , , , , lines 807–994).
  - Section 3, Lemma 3.8 (, , lines 1114–1352).

## Formalization Notes
None.
-/

public section
noncomputable section

open Complex Filter MeasureTheory Set Topology WithLp
open scoped ComplexConjugate

namespace Papers.arxiv_2204_03292

/-! ### 1. Dispersion Root `α(ω)` and Trigonometric-Hyperbolic Denominators -/

private theorem pow_three_mul_sqrt {A x : ℝ} (hx : 0 ≤ x) :
    (A * Real.sqrt x) ^ 3 = A ^ 3 * (x * Real.sqrt x) := by
  rw [mul_pow, pow_succ (Real.sqrt x) 2, Real.sq_sqrt hx]

private theorem sqrt_mul_sqrt_eq {A B x : ℝ} (hx : 0 ≤ x) :
    A * Real.sqrt x * (B * Real.sqrt x) = A * B * x := by
  calc A * Real.sqrt x * (B * Real.sqrt x) = A * B * (Real.sqrt x * Real.sqrt x) := by ring
    _ = A * B * x := by rw [Real.mul_self_sqrt hx]

private theorem normSq_complex_sin (z : ℂ) :
    normSq (sin z) = Real.sin z.re ^ 2 + Real.sinh z.im ^ 2 := by
  rw [sin_eq, ← ofReal_sin, ← ofReal_cos, ← ofReal_sinh, ← ofReal_cosh, ← ofReal_mul, ← ofReal_mul,
    normSq_add_mul_I]
  linear_combination Real.sin z.re ^ 2 * Real.cosh_sq_sub_sinh_sq z.im +
    Real.sinh z.im ^ 2 * Real.sin_sq_add_cos_sq z.re

private theorem normSq_complex_cos (z : ℂ) :
    normSq (cos z) = Real.cos z.re ^ 2 + Real.sinh z.im ^ 2 := by
  rw [cos_eq, ← ofReal_sin, ← ofReal_cos, ← ofReal_sinh, ← ofReal_cosh, ← ofReal_mul, ← ofReal_mul,
    sub_eq_add_neg, ← neg_mul, ← ofReal_neg, normSq_add_mul_I]
  linear_combination Real.cos z.re ^ 2 * Real.cosh_sq_sub_sinh_sq z.im +
    Real.sinh z.im ^ 2 * Real.sin_sq_add_cos_sq z.re

private theorem normSq_complex_sinh (z : ℂ) :
    normSq (sinh z) = Real.sinh z.re ^ 2 + Real.sin z.im ^ 2 := by
  have hz : sinh z = ↑(Real.sinh z.re * Real.cos z.im) + ↑(Real.cosh z.re * Real.sin z.im) * I := by
    conv_lhs => rw [← re_add_im z]
    rw [sinh_add, cosh_mul_I, sinh_mul_I, ← ofReal_sinh, ← ofReal_cosh, ← ofReal_cos, ← ofReal_sin]
    push_cast; ring
  rw [hz, normSq_add_mul_I]
  linear_combination Real.sin z.im ^ 2 * Real.cosh_sq_sub_sinh_sq z.re +
    Real.sinh z.re ^ 2 * Real.cos_sq_add_sin_sq z.im

private theorem normSq_complex_cosh (z : ℂ) :
    normSq (cosh z) = Real.sinh z.re ^ 2 + Real.cos z.im ^ 2 := by
  have hz : cosh z = ↑(Real.cosh z.re * Real.cos z.im) + ↑(Real.sinh z.re * Real.sin z.im) * I := by
    conv_lhs => rw [← re_add_im z]
    rw [cosh_add, cosh_mul_I, sinh_mul_I, ← ofReal_sinh, ← ofReal_cosh, ← ofReal_cos, ← ofReal_sin]
    push_cast; ring
  rw [hz, normSq_add_mul_I]
  linear_combination Real.cos z.im ^ 2 * Real.cosh_sq_sub_sinh_sq z.re +
    Real.sinh z.re ^ 2 * Real.cos_sq_add_sin_sq z.im

private def mode4 (c₁ c₂ c₃ c₄ α : ℂ) (ξ : ℝ) : ℂ :=
  c₁ * cosh (α * ξ) + c₂ * sinh (α * ξ) + c₃ * cos (α * ξ) + c₄ * sin (α * ξ)

private theorem hasDerivAt_mode4 (c₁ c₂ c₃ c₄ α : ℂ) (ξ : ℝ) :
    HasDerivAt (mode4 c₁ c₂ c₃ c₄ α) (α * mode4 c₂ c₁ c₄ (-c₃) α ξ) ξ := by
  have hm : HasDerivAt (fun t : ℝ ↦ α * (t : ℂ)) α ξ := by
    simpa using (ofRealCLM.hasDerivAt (x := ξ)).const_mul α
  refine ((((((hasDerivAt_cosh _).comp ξ hm).const_mul c₁).add
    (((hasDerivAt_sinh _).comp ξ hm).const_mul c₂)).add
    (((hasDerivAt_cos _).comp ξ hm).const_mul c₃)).add
    (((hasDerivAt_sin _).comp ξ hm).const_mul c₄)).congr_deriv
    (by dsimp only [mode4]; ring) |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)

private theorem contDiff_mode4 (c₁ c₂ c₃ c₄ α : ℂ) :
    ContDiff ℝ (⊤ : ℕ∞) (mode4 c₁ c₂ c₃ c₄ α) := by
  have hl : ContDiff ℝ (⊤ : ℕ∞) (fun ξ : ℝ ↦ α * (ξ : ℂ)) := contDiff_const.mul ofRealCLM.contDiff
  exact (((contDiff_const.mul ((contDiff_cosh.restrict_scalars ℝ).comp hl)).add
    (contDiff_const.mul ((contDiff_sinh.restrict_scalars ℝ).comp hl))).add
    (contDiff_const.mul ((contDiff_cos.restrict_scalars ℝ).comp hl))).add
    (contDiff_const.mul ((contDiff_sin.restrict_scalars ℝ).comp hl))

/-- Phase angle `θ(ω) = \arctan(-(γ (ρ a)⁻¹) / ω)` of the damped beam dispersion polynomial. -/
def beamTheta (p : SatelliteConstants) (ω : ℝ) : ℝ := Real.arctan (-(p.γ * (p.ρa)⁻¹) / ω)

theorem beamTheta_mem_Ioo (p : SatelliteConstants) (ω : ℝ) :
    beamTheta p ω ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2) := by
  simpa [beamTheta, neg_div] using Real.arctan_mem_Ioo (-(p.γ * (p.ρa)⁻¹) / ω)

theorem beamTheta_ne_zero (p : SatelliteConstants) {ω : ℝ} (hω : ω ≠ 0) :
    beamTheta p ω ≠ 0 := fun h0 ↦
  div_ne_zero (neg_ne_zero.mpr (mul_ne_zero p.γ_ne_zero (inv_ne_zero p.ρa_ne_zero))) hω
    (Real.sin_arctan_eq_zero.mp (by rw [show Real.arctan _ = beamTheta p ω from rfl, h0,
      Real.sin_zero]))

/-- Modulus `|α(ω)| = ((ρ a / (E I)) |ω| √(ω² + γ² (ρ a)⁻²))^{1/4}` of the beam dispersion root. -/
def beamAlphaAbs (p : SatelliteConstants) (ω : ℝ) : ℝ :=
  ((p.ρa / p.EI) * |ω| * Real.sqrt (ω ^ 2 + (p.γ * (p.ρa)⁻¹) ^ 2)) ^ (1 / 4 : ℝ)

private theorem beamAlphaAbs_nonneg (p : SatelliteConstants) (ω : ℝ) : 0 ≤ beamAlphaAbs p ω :=
  Real.rpow_nonneg (mul_nonneg (mul_nonneg (div_pos p.ρa_pos p.EI_pos).le (abs_nonneg ω))
    (Real.sqrt_nonneg _)) _

private theorem beamAlphaAbs_pos (p : SatelliteConstants) {ω : ℝ} (hω : ω ≠ 0) :
    0 < beamAlphaAbs p ω :=
  Real.rpow_pos_of_pos (mul_pos (mul_pos (div_pos p.ρa_pos p.EI_pos) (abs_pos.mpr hω))
    (Real.sqrt_pos.mpr (by positivity))) _

private theorem beamAlphaAbs_pow_four (p : SatelliteConstants) (ω : ℝ) :
    beamAlphaAbs p ω ^ 4 = (p.ρa / p.EI) * |ω| * Real.sqrt (ω ^ 2 + (p.γ * (p.ρa)⁻¹) ^ 2) := by
  rw [beamAlphaAbs, ← Real.rpow_natCast, ← Real.rpow_mul (mul_nonneg (mul_nonneg
    (div_pos p.ρa_pos p.EI_pos).le (abs_nonneg ω)) (Real.sqrt_nonneg _))]; norm_num

/-- Principal fourth root `α(ω) = |α(ω)| \exp(i θ(ω) / 4)` with `α(0) = 0`. -/
def beamAlpha (p : SatelliteConstants) (ω : ℝ) : ℂ :=
  if ω = 0 then 0 else (beamAlphaAbs p ω : ℂ) * exp (((beamTheta p ω / 4 : ℝ) : ℂ) * I)

@[simp] theorem beamAlpha_zero (p : SatelliteConstants) : beamAlpha p 0 = 0 := by simp [beamAlpha]

theorem beamAlpha_neg (p : SatelliteConstants) (ω : ℝ) :
    beamAlpha p (-ω) = conj (beamAlpha p ω) := by
  by_cases hω : ω = 0
  · simp [hω]
  · simp only [beamAlpha, neg_eq_zero, hω, ↓reduceIte, beamAlphaAbs, abs_neg, neg_sq, beamTheta,
      div_neg, Real.arctan_neg, map_mul, conj_ofReal, ← exp_conj]
    congr 2; rw [conj_I, neg_div, ofReal_neg, mul_neg, neg_mul]

theorem norm_beamAlpha (p : SatelliteConstants) (ω : ℝ) : ‖beamAlpha p ω‖ = beamAlphaAbs p ω := by
  by_cases hω : ω = 0
  · simp [hω, beamAlphaAbs]
  · simp only [beamAlpha, hω, ↓reduceIte, norm_mul,
      Complex.norm_of_nonneg (beamAlphaAbs_nonneg p ω), norm_exp_ofReal_mul_I, mul_one]

theorem beamAlpha_ne_zero (p : SatelliteConstants) {ω : ℝ} (hω : ω ≠ 0) : beamAlpha p ω ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_beamAlpha]; exact (beamAlphaAbs_pos p hω).ne'

private theorem beamAlpha_re_im (p : SatelliteConstants) {ω : ℝ} (hω : ω ≠ 0) :
    (beamAlpha p ω).re = beamAlphaAbs p ω * Real.cos (beamTheta p ω / 4) ∧
      (beamAlpha p ω).im = beamAlphaAbs p ω * Real.sin (beamTheta p ω / 4) := by
  simp only [beamAlpha, hω, ↓reduceIte, re_ofReal_mul, im_ofReal_mul, exp_ofReal_mul_I_re,
    exp_ofReal_mul_I_im, and_self]

private theorem beamAlpha_pow_four_of_pos (p : SatelliteConstants) {ω : ℝ} (hω : 0 < ω) :
    beamAlpha p ω ^ 4 =
      ((p.ρa / p.EI : ℝ) : ℂ) * ((ω : ℂ) ^ 2 - I * ((p.γ * (p.ρa)⁻¹ : ℝ) : ℂ) * (ω : ℂ)) := by
  have hsq_pos : 0 < ω ^ 2 + (p.γ * (p.ρa)⁻¹) ^ 2 := by positivity
  have hsqrt_ne : Real.sqrt (ω ^ 2 + (p.γ * (p.ρa)⁻¹) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hsq_pos).ne'
  have h1 : Real.sqrt (1 + (-(p.γ * (p.ρa)⁻¹) / ω) ^ 2) =
      Real.sqrt (ω ^ 2 + (p.γ * (p.ρa)⁻¹) ^ 2) / ω := by
    rw [show 1 + (-(p.γ * (p.ρa)⁻¹) / ω) ^ 2 = (ω ^ 2 + (p.γ * (p.ρa)⁻¹) ^ 2) / ω ^ 2 by
      field_simp [hω.ne'], Real.sqrt_div hsq_pos.le, Real.sqrt_sq hω.le]
  simp only [beamAlpha, hω.ne', ↓reduceIte, mul_pow, ← ofReal_pow, beamAlphaAbs_pow_four,
    abs_of_pos hω, ← exp_nat_mul]
  rw [show ((4 : ℕ) : ℂ) * (((beamTheta p ω / 4 : ℝ) : ℂ) * I) = (beamTheta p ω : ℂ) * I by
      push_cast; ring, exp_ofReal_mul_I, beamTheta, Real.cos_arctan, Real.sin_arctan, h1,
    one_div_div, div_div_div_cancel_right₀ hω.ne']
  apply Complex.ext <;> simp only [mul_re, mul_im, ofReal_re, ofReal_im, add_re, add_im, sub_re,
    sub_im, I_re, I_im] <;> field_simp [hsqrt_ne] <;> ring

/-- Exact dispersion identity `α(ω)⁴ = (ρ a / (E I)) (ω² - i γ (ρ a)⁻¹ ω)` for all `ω ≠ 0`. -/
theorem beamAlpha_pow_four (p : SatelliteConstants) {ω : ℝ} (hω : ω ≠ 0) :
    beamAlpha p ω ^ 4 =
      ((p.ρa / p.EI : ℝ) : ℂ) * ((ω : ℂ) ^ 2 - I * ((p.γ * (p.ρa)⁻¹ : ℝ) : ℂ) * (ω : ℂ)) := by
  rcases lt_or_gt_of_ne hω with hneg | hpos
  · have h := congrArg conj (beamAlpha_pow_four_of_pos p (neg_pos.mpr hneg))
    rw [map_pow, beamAlpha_neg, conj_conj] at h; rw [h]
    simp only [ofReal_neg, map_mul, map_sub, map_pow, map_neg, conj_ofReal, conj_I]; ring
  · exact beamAlpha_pow_four_of_pos p hpos

/-- Strict sector inequality `|\mathrm{Im}\,α(ω)| < \mathrm{Re}\,α(ω)` for every nonzero `ω`. -/
theorem abs_beamAlpha_im_lt_re (p : SatelliteConstants) {ω : ℝ} (hω : ω ≠ 0) :
    |(beamAlpha p ω).im| < (beamAlpha p ω).re := by
  rw [(beamAlpha_re_im p hω).1, (beamAlpha_re_im p hω).2, abs_mul,
    abs_of_pos (beamAlphaAbs_pos p hω)]
  refine mul_lt_mul_of_pos_left ?_ (beamAlphaAbs_pos p hω)
  rcases beamTheta_mem_Ioo p ω with ⟨hθ1, hθ2⟩; have hpi : 0 < Real.pi := Real.pi_pos
  have hmem : beamTheta p ω / 4 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith, by linarith⟩
  have habs : |beamTheta p ω / 4| < Real.pi / 4 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hsin : |Real.sin (beamTheta p ω / 4)| < Real.sqrt 2 / 2 := by
    rw [abs_lt, ← Real.sin_pi_div_four, ← Real.sin_neg]
    exact ⟨Real.strictMonoOn_sin ⟨by linarith, by linarith⟩ hmem (by linarith),
      Real.strictMonoOn_sin hmem ⟨by linarith, by linarith⟩ (by linarith)⟩
  rw [← Real.cos_abs (beamTheta p ω / 4)]
  exact hsin.trans (Real.cos_pi_div_four ▸ Real.strictAntiOn_cos ⟨abs_nonneg _, by linarith⟩
    ⟨by positivity, by linarith⟩ habs)

/-- Positivity `\mathrm{Re}\,α(ω) > 0` for every nonzero real frequency `ω`. -/
theorem beamAlpha_re_pos (p : SatelliteConstants) {ω : ℝ} (hω : ω ≠ 0) :
    0 < (beamAlpha p ω).re := (abs_nonneg _).trans_lt (abs_beamAlpha_im_lt_re p hω)

private theorem beamAlpha_four_im (p : SatelliteConstants) {ω : ℝ} (hω : ω ≠ 0) :
    4 * (beamAlpha p ω).re * (beamAlpha p ω).im *
        ((beamAlpha p ω).re ^ 2 - (beamAlpha p ω).im ^ 2) = -(p.γ / p.EI) * ω := by
  have h4 := congrArg Complex.im (beamAlpha_pow_four p hω)
  rw [show (beamAlpha p ω ^ 4).im = 4 * (beamAlpha p ω).re * (beamAlpha p ω).im *
      ((beamAlpha p ω).re ^ 2 - (beamAlpha p ω).im ^ 2) by
    set z := beamAlpha p ω; rw [show z ^ 4 = (z * z) * (z * z) by ring]
    simp only [mul_im, mul_re]; ring] at h4
  rw [h4]; simp only [mul_im, ofReal_re, ofReal_im, sub_im, I_re, I_im, ← ofReal_pow, zero_mul,
    mul_zero, add_zero, zero_sub, one_mul]
  have hρ : p.ρa ≠ 0 := p.ρa_ne_zero; have hEI : p.EI ≠ 0 := p.EI_ne_zero
  field_simp [hρ, hEI]; ring

/-- Two-sided `√|ω|` growth of `\mathrm{Re}\,α(ω)` and `1/√|ω|` decay of `|\mathrm{Im}\,α(ω)|`. -/
theorem exists_beamAlpha_re_im_bounds (p : SatelliteConstants) :
    ∃ ω₂ > 0, ∃ M₁ > 0, ∃ M₂ > 0, ∃ M₃ > 0, ∃ M₄ > 0, ∀ ω : ℝ, ω₂ ≤ |ω| →
      (M₁ * Real.sqrt |ω| ≤ (beamAlpha p ω).re ∧ (beamAlpha p ω).re ≤ M₂ * Real.sqrt |ω|) ∧
      (M₃ / Real.sqrt |ω| ≤ |(beamAlpha p ω).im| ∧ |(beamAlpha p ω).im| ≤ M₄ / Real.sqrt |ω|) := by
  have hρEI : 0 < p.ρa / p.EI := div_pos p.ρa_pos p.EI_pos
  have hγEI : 0 < p.γ / p.EI := div_pos p.γ_pos p.EI_pos
  have hEI : p.EI ≠ 0 := p.EI_ne_zero
  set c : ℝ := p.γ * (p.ρa)⁻¹; set κ : ℝ := (p.ρa / p.EI) ^ (1 / 4 : ℝ)
  have hc : 0 < c := mul_pos p.γ_pos (inv_pos.mpr p.ρa_pos)
  have hκ : 0 < κ := Real.rpow_pos_of_pos hρEI _
  have hκ4 : κ ^ 4 = p.ρa / p.EI := by
    dsimp [κ]; rw [← Real.rpow_natCast, ← Real.rpow_mul hρEI.le]; norm_num
  set M₁ : ℝ := (Real.sqrt 2 / 2) * κ; set M₂ : ℝ := 2 * κ
  have hM₁ : 0 < M₁ := by positivity
  have hM₂ : 0 < M₂ := by positivity
  set M₃ : ℝ := (p.γ / p.EI) / (4 * M₂ ^ 3)
  set M₄ : ℝ := (p.γ / p.EI) / (2 * Real.sqrt 2 * M₁ * κ ^ 2)
  refine ⟨c, hc, M₁, hM₁, M₂, hM₂, M₃, by positivity, M₄, by positivity, fun ω hω ↦ ?_⟩
  have hω_pos : 0 < |ω| := hc.trans_le hω; have hω_ne : ω ≠ 0 := abs_pos.mp hω_pos
  have hsqrt4 : Real.sqrt |ω| ^ 4 = |ω| ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (abs_nonneg ω)]
  have habs_lo : κ * Real.sqrt |ω| ≤ beamAlphaAbs p ω :=
    le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (beamAlphaAbs_nonneg p ω) (by
      rw [mul_pow, hκ4, hsqrt4, beamAlphaAbs_pow_four]
      have hsq : |ω| ≤ Real.sqrt (ω ^ 2 + c ^ 2) :=
        Real.sqrt_sq_eq_abs ω ▸ Real.sqrt_le_sqrt (by linarith [sq_nonneg c])
      simpa [sq, mul_assoc, c] using mul_le_mul_of_nonneg_left hsq (mul_nonneg hρEI.le hω_pos.le))
  have habs_hi : beamAlphaAbs p ω ≤ M₂ * Real.sqrt |ω| :=
    le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by positivity) (by
      rw [mul_pow, show M₂ ^ 4 = 16 * (p.ρa / p.EI) by dsimp [M₂]; rw [mul_pow, hκ4]; ring,
        hsqrt4, beamAlphaAbs_pow_four]
      have hc2 : (p.γ * (p.ρa)⁻¹) ^ 2 ≤ ω ^ 2 := sq_abs ω ▸ pow_le_pow_left₀ hc.le hω 2
      have hsq : Real.sqrt (ω ^ 2 + (p.γ * (p.ρa)⁻¹) ^ 2) ≤ 2 * |ω| := (Real.sqrt_le_sqrt (by
        rw [show (2 * |ω|) ^ 2 = 4 * ω ^ 2 by rw [mul_pow, sq_abs]; ring]
        linarith [sq_nonneg ω])).trans_eq (Real.sqrt_sq (by positivity))
      have := mul_le_mul_of_nonneg_left hsq (mul_nonneg hρEI.le hω_pos.le)
      nlinarith [mul_nonneg hρEI.le (sq_nonneg |ω|)])
  rcases beamTheta_mem_Ioo p ω with ⟨hθ1, hθ2⟩; have hpi : 0 < Real.pi := Real.pi_pos
  have hcos_bd : ∀ t : ℝ, |t| ≤ Real.pi / 4 → Real.sqrt 2 / 2 ≤ Real.cos t := fun t ht ↦ by
    rw [← Real.cos_abs t, ← Real.cos_pi_div_four]
    exact Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg _, by linarith⟩ ⟨by positivity, by linarith⟩
      ht
  have hcos4 := hcos_bd (beamTheta p ω / 4) (abs_le.mpr ⟨by linarith, by linarith⟩)
  have hcos2 := hcos_bd (beamTheta p ω / 2) (abs_le.mpr ⟨by linarith, by linarith⟩)
  have hre_lo : M₁ * Real.sqrt |ω| ≤ (beamAlpha p ω).re := by
    rw [(beamAlpha_re_im p hω_ne).1, mul_comm (beamAlphaAbs p ω)]
    exact (show M₁ * Real.sqrt |ω| = (Real.sqrt 2 / 2) * (κ * Real.sqrt |ω|) by ring).le.trans
      (mul_le_mul hcos4 habs_lo (by positivity) ((by positivity : (0 : ℝ) ≤ _).trans hcos4))
  have hre_hi : (beamAlpha p ω).re ≤ M₂ * Real.sqrt |ω| := (beamAlpha_re_im p hω_ne).1 ▸
    (mul_le_of_le_one_right (beamAlphaAbs_nonneg p ω) (Real.cos_le_one _)).trans habs_hi
  have hdiff_lo : (Real.sqrt 2 / 2) * (κ ^ 2 * |ω|) ≤
      (beamAlpha p ω).re ^ 2 - (beamAlpha p ω).im ^ 2 := by
    rw [(beamAlpha_re_im p hω_ne).1, (beamAlpha_re_im p hω_ne).2]
    have hsq_abs : κ ^ 2 * |ω| ≤ beamAlphaAbs p ω ^ 2 := by
      simpa [mul_pow, Real.sq_sqrt hω_pos.le] using pow_le_pow_left₀ (by positivity) habs_lo 2
    refine (mul_le_mul hcos2 hsq_abs (by positivity)
      ((by positivity : (0 : ℝ) ≤ _).trans hcos2)).trans_eq ?_
    rw [show beamTheta p ω / 2 = 2 * (beamTheta p ω / 4) by ring, Real.cos_two_mul']; ring
  have hdiff_pos : 0 < (beamAlpha p ω).re ^ 2 - (beamAlpha p ω).im ^ 2 :=
    lt_of_lt_of_le (by positivity) hdiff_lo
  have hdiff_hi : (beamAlpha p ω).re ^ 2 - (beamAlpha p ω).im ^ 2 ≤ M₂ ^ 2 * |ω| := by
    have := pow_le_pow_left₀ (beamAlpha_re_pos p hω_ne).le hre_hi 2
    rw [mul_pow, Real.sq_sqrt hω_pos.le] at this; linarith [sq_nonneg (beamAlpha p ω).im]
  set D₄ := 4 * (beamAlpha p ω).re * ((beamAlpha p ω).re ^ 2 - (beamAlpha p ω).im ^ 2)
  have hD₄_pos : 0 < D₄ := mul_pos (mul_pos (by norm_num) (beamAlpha_re_pos p hω_ne)) hdiff_pos
  have him_div : |(beamAlpha p ω).im| = (p.γ / p.EI) * |ω| / D₄ := eq_div_of_mul_eq hD₄_pos.ne' (by
    have h4 := congrArg abs (beamAlpha_four_im p hω_ne)
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
      abs_of_pos (beamAlpha_re_pos p hω_ne), abs_of_pos hdiff_pos, abs_mul, abs_neg,
      abs_of_pos hγEI] at h4; dsimp [D₄]; linarith)
  have hsqrt_pos : 0 < Real.sqrt |ω| := Real.sqrt_pos.mpr hω_pos
  have hD₄_hi : D₄ ≤ 4 * M₂ ^ 3 * (|ω| * Real.sqrt |ω|) := by
    have := mul_le_mul hre_hi hdiff_hi hdiff_pos.le (by positivity)
    dsimp [D₄]; linarith [show 4 * (M₂ * Real.sqrt |ω| * (M₂ ^ 2 * |ω|)) =
      4 * M₂ ^ 3 * (|ω| * Real.sqrt |ω|) by ring]
  have hD₄_lo : 2 * Real.sqrt 2 * M₁ * κ ^ 2 * (|ω| * Real.sqrt |ω|) ≤ D₄ := by
    have := mul_le_mul hre_lo hdiff_lo (by positivity) (beamAlpha_re_pos p hω_ne).le
    dsimp [D₄]; linarith [show 4 * (M₁ * Real.sqrt |ω| * ((Real.sqrt 2 / 2) * (κ ^ 2 * |ω|))) =
      2 * Real.sqrt 2 * M₁ * κ ^ 2 * (|ω| * Real.sqrt |ω|) by ring]
  refine ⟨⟨hre_lo, hre_hi⟩, ?_, ?_⟩ <;> rw [him_div]
  · exact (show M₃ / Real.sqrt |ω| = (p.γ / p.EI) * |ω| / (4 * M₂ ^ 3 * (|ω| * Real.sqrt |ω|)) by
      dsimp [M₃]; field_simp [hM₂.ne', hEI, hω_pos.ne', hsqrt_pos.ne']).le.trans
      (div_le_div_of_nonneg_left (by positivity) hD₄_pos hD₄_hi)
  · exact (div_le_div_of_nonneg_left (by positivity) (by positivity) hD₄_lo).trans_eq
      (by dsimp [M₄]; field_simp [hM₁.ne', hκ.ne', hEI, hω_pos.ne', hsqrt_pos.ne'])

/-- Boundary auxiliary function `C_1(ω) = 1 + \cos α(ω) \cosh α(ω) + \sin α(ω) \sinh α(ω)`. -/
def beamC1 (p : SatelliteConstants) (ω : ℝ) : ℂ :=
  1 + cos (beamAlpha p ω) * cosh (beamAlpha p ω) + sin (beamAlpha p ω) * sinh (beamAlpha p ω)

/-- Boundary auxiliary denominator `C_2(ω) = 2 + 2 \cosh α(ω) \cos α(ω)`. -/
def beamC2 (p : SatelliteConstants) (ω : ℝ) : ℂ :=
  2 + 2 * cosh (beamAlpha p ω) * cos (beamAlpha p ω)

/-- Boundary auxiliary denominator `C_3(ω) = \sinh α(ω) + \sin α(ω)`. -/
def beamC3 (p : SatelliteConstants) (ω : ℝ) : ℂ := sinh (beamAlpha p ω) + sin (beamAlpha p ω)

/-- Boundary auxiliary function `C_4(ω) = \cos α(ω) \sinh α(ω) - \sin α(ω) \cosh α(ω)`. -/
def beamC4 (p : SatelliteConstants) (ω : ℝ) : ℂ :=
  cos (beamAlpha p ω) * sinh (beamAlpha p ω) - sin (beamAlpha p ω) * cosh (beamAlpha p ω)

/-- Boundary auxiliary function `C_5(ω) = \cosh α(ω) + \cos α(ω)`. -/
def beamC5 (p : SatelliteConstants) (ω : ℝ) : ℂ := cosh (beamAlpha p ω) + cos (beamAlpha p ω)

/-- Beam boundary coefficient `C_{1,ω} = C_1(ω) / C_2(ω)`. -/
def beamCoeff1 (p : SatelliteConstants) (ω : ℝ) : ℂ := beamC1 p ω / beamC2 p ω

/-- Beam boundary coefficient `C_{2,ω} = (C_2(ω) \cos α(ω) - C_1(ω) C_5(ω)) / (C_2(ω) C_3(ω))`. -/
def beamCoeff2 (p : SatelliteConstants) (ω : ℝ) : ℂ :=
  (beamC2 p ω * cos (beamAlpha p ω) - beamC1 p ω * beamC5 p ω) / (beamC2 p ω * beamC3 p ω)

/-- Beam boundary coefficient `C_{3,ω} = C_4(ω) / C_2(ω)`. -/
def beamCoeff3 (p : SatelliteConstants) (ω : ℝ) : ℂ := beamC4 p ω / beamC2 p ω

/-- Beam boundary coefficient `C_{4,ω} = (C_2(ω) \sin α(ω) + C_4(ω) C_5(ω)) / (C_2(ω) C_3(ω))`. -/
def beamCoeff4 (p : SatelliteConstants) (ω : ℝ) : ℂ :=
  (beamC2 p ω * sin (beamAlpha p ω) + beamC4 p ω * beamC5 p ω) / (beamC2 p ω * beamC3 p ω)

private theorem self_le_sinh {t : ℝ} (ht : 0 ≤ t) : t ≤ Real.sinh t := by
  have hm : MonotoneOn (fun u : ℝ ↦ Real.sinh u - u) (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun u _ ↦ by
      have hd : HasDerivAt (fun s : ℝ ↦ Real.sinh s - s) (Real.cosh u - 1) u :=
        (Real.hasDerivAt_sinh u).sub (hasDerivAt_id' u)
      rw [hd.deriv]; linarith [Real.one_le_cosh u]
  have h := hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  simp only [Real.sinh_zero, sub_zero] at h; linarith

/-- Nonvanishing of `C_3(ω) = \sinh α(ω) + \sin α(ω)` for every nonzero real frequency `ω`. -/
theorem beamC3_ne_zero (p : SatelliteConstants) {ω : ℝ} (hω : ω ≠ 0) : beamC3 p ω ≠ 0 := fun h0 ↦ by
  have hns : normSq (sinh (beamAlpha p ω)) = normSq (sin (beamAlpha p ω)) := by
    rw [eq_neg_of_add_eq_zero_left h0, normSq_neg]
  rw [normSq_complex_sinh, normSq_complex_sin] at hns
  have hm : StrictMonoOn (fun t : ℝ ↦ Real.sinh t ^ 2 - Real.sin t ^ 2) (Set.Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0) (by fun_prop) fun t ht ↦ by
      have ht' : 0 < t := by rwa [interior_Ici] at ht
      have hd : HasDerivAt (fun s : ℝ ↦ Real.sinh s ^ 2 - Real.sin s ^ 2)
          (Real.sinh (2 * t) - Real.sin (2 * t)) t := by
        convert ((Real.hasDerivAt_sinh t).pow 2).sub ((Real.hasDerivAt_sin t).pow 2) using 1
        rw [Real.sinh_two_mul, Real.sin_two_mul]; ring
      rw [hd.deriv]
      linarith [(Real.sin_lt (by linarith : 0 < 2 * t)).trans_le (self_le_sinh (by linarith))]
  have hlt := hm (Set.mem_Ici.mpr (abs_nonneg (beamAlpha p ω).im))
    (Set.mem_Ici.mpr (beamAlpha_re_pos p hω).le) (abs_beamAlpha_im_lt_re p hω)
  dsimp only at hlt
  rw [← Real.abs_sinh, sq_abs, Real.sin_sq, Real.cos_abs, ← Real.sin_sq] at hlt; linarith

private theorem deriv_zero_on_Icc_of_eq_zero {f f' : ℝ → ℂ} (hf' : Continuous f')
    (hd : ∀ ξ : ℝ, HasDerivAt f (f' ξ) ξ) (h0 : ∀ ξ ∈ Set.Icc (0 : ℝ) 1, f ξ = 0) :
    ∀ ξ ∈ Set.Icc (0 : ℝ) 1, f' ξ = 0 := fun ξ hξ ↦ by
  have hIoo : ∀ t ∈ Set.Ioo (0 : ℝ) 1, f' t = 0 := fun t ht ↦
    (hd t).unique ((hasDerivAt_const t (0 : ℂ)).congr_of_eventuallyEq
      (eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun s hs ↦ h0 s (Ioo_subset_Icc_self hs)))
  rcases mem_closure_iff_seq_limit.mp (by rwa [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)] :
    ξ ∈ closure (Set.Ioo (0 : ℝ) 1)) with ⟨u, hu, hut⟩
  have hlim := (hf'.tendsto ξ).comp hut
  rw [show (f' ∘ u) = fun _ ↦ (0 : ℂ) from funext fun n ↦ hIoo (u n) (hu n)] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

/-- Nonvanishing of `1 + \cosh α(ω) \cos α(ω)` for every nonzero real frequency `ω`. -/
theorem one_add_cosh_mul_cos_beamAlpha_ne_zero (p : SatelliteConstants) {ω : ℝ} (hω : ω ≠ 0) :
    1 + cosh (beamAlpha p ω) * cos (beamAlpha p ω) ≠ 0 := fun hzero ↦ by
  set α : ℂ := beamAlpha p ω; set A : ℂ := cosh α + cos α; set B : ℂ := sinh α - sin α
  let φ₀ := mode4 A (-B) (-A) B α; let φ₁ : ℝ → ℂ := fun ξ ↦ α * mode4 (-B) A B A α ξ
  let φ₂ : ℝ → ℂ := fun ξ ↦ α ^ 2 * mode4 A (-B) A (-B) α ξ
  let φ₃ : ℝ → ℂ := fun ξ ↦ α ^ 3 * mode4 (-B) A (-B) (-A) α ξ
  let φ₄ : ℝ → ℂ := fun ξ ↦ α ^ 4 * φ₀ ξ
  have hd0 : ∀ ξ, HasDerivAt φ₀ (φ₁ ξ) ξ := fun ξ ↦ by
    simpa [φ₀, φ₁] using hasDerivAt_mode4 A (-B) (-A) B α ξ
  have hd1 : ∀ ξ, HasDerivAt φ₁ (φ₂ ξ) ξ := fun ξ ↦
    ((hasDerivAt_mode4 (-B) A B A α ξ).const_mul α).congr_deriv (by dsimp [φ₂, mode4]; ring)
  have hd2 : ∀ ξ, HasDerivAt φ₂ (φ₃ ξ) ξ := fun ξ ↦
    ((hasDerivAt_mode4 A (-B) A (-B) α ξ).const_mul (α ^ 2)).congr_deriv
      (by dsimp [φ₃, mode4]; ring)
  have hd3 : ∀ ξ, HasDerivAt φ₃ (φ₄ ξ) ξ := fun ξ ↦
    ((hasDerivAt_mode4 (-B) A (-B) (-A) α ξ).const_mul (α ^ 3)).congr_deriv
      (by dsimp [φ₄, φ₀, mode4]; ring)
  have hc0 : Continuous φ₀ := (contDiff_mode4 _ _ _ _ _).continuous
  have hc1 : Continuous φ₁ := continuous_const.mul (contDiff_mode4 _ _ _ _ _).continuous
  have hc2 : Continuous φ₂ := continuous_const.mul (contDiff_mode4 _ _ _ _ _).continuous
  have hc3 : Continuous φ₃ := continuous_const.mul (contDiff_mode4 _ _ _ _ _).continuous
  have hibp : ∀ (g g' f f' : ℝ → ℂ), Continuous g' → Continuous f' →
      (∀ ξ, HasDerivAt g (g' ξ) ξ) → (∀ ξ, HasDerivAt f (f' ξ) ξ) → g 0 = 0 → f 1 = 0 →
      ∫ ξ in (0 : ℝ)..1, f' ξ * conj (g ξ) = -∫ ξ in (0 : ℝ)..1, f ξ * conj (g' ξ) :=
    fun g g' f f' hcg' hcf' hdg hdf hg0 hf1 ↦ by
      have hdc : ∀ ξ, HasDerivAt (fun t ↦ conj (g t)) (conj (g' ξ)) ξ := fun ξ ↦ by
        simpa [Function.comp_def] using
          (conjCLE.toContinuousLinearMap.hasFDerivAt.comp ξ (hdg ξ).hasFDerivAt).hasDerivAt
      have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := (0 : ℝ)) (b := 1)
        (fun ξ _ ↦ hdc ξ) (fun ξ _ ↦ hdf ξ)
        ((continuous_conj.comp hcg').intervalIntegrable 0 1) (hcf'.intervalIntegrable 0 1)
      simp_rw [mul_comm (conj _) _] at h; rw [hf1, hg0] at h; simp at h; linear_combination h
  have hφ₂_1 : φ₂ 1 = 0 := by
    have halg : A * cosh α + (-B) * sinh α + A * cos α + (-B) * sin α =
        2 * (1 + cosh α * cos α) := by
      simp only [A, B]; linear_combination cosh_sq_sub_sinh_sq α + cos_sq_add_sin_sq α
    simp only [φ₂, mode4, ofReal_one, mul_one, halg, hzero, mul_zero]
  have heq_int : α ^ 4 * ((∫ ξ in (0 : ℝ)..1, normSq (φ₀ ξ) : ℝ) : ℂ) =
      ((∫ ξ in (0 : ℝ)..1, normSq (φ₂ ξ) : ℝ) : ℂ) := by
    have h1 := hibp φ₀ φ₁ φ₃ φ₄ hc1 (continuous_const.mul hc0) hd0 hd3 (by simp [φ₀, mode4])
      (by simp only [φ₃, mode4, A, B, ofReal_one, mul_one]; ring)
    have h2 := hibp φ₁ φ₂ φ₂ φ₃ hc2 hc3 hd1 hd2 (by simp [φ₁, mode4]) hφ₂_1
    have hl : ∫ ξ in (0 : ℝ)..1, φ₄ ξ * conj (φ₀ ξ) =
        α ^ 4 * ↑(∫ ξ in (0 : ℝ)..1, normSq (φ₀ ξ)) := by
      dsimp only [φ₄]; simp_rw [mul_assoc, mul_conj, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_ofReal]
    rw [← hl, h1, h2, neg_neg]; simp_rw [mul_conj, intervalIntegral.integral_ofReal]
  have him_int := congrArg Complex.im heq_int
  simp only [mul_im, ofReal_re, ofReal_im, mul_zero, zero_add] at him_int
  have hα4_im : (α ^ 4).im ≠ 0 := by
    rw [show (α ^ 4).im = 4 * α.re * α.im * (α.re ^ 2 - α.im ^ 2) by
      rw [show α ^ 4 = (α * α) * (α * α) by ring]; simp only [mul_im, mul_re]; ring,
      beamAlpha_four_im p hω]
    exact mul_ne_zero (neg_ne_zero.mpr (div_ne_zero p.γ_ne_zero p.EI_ne_zero)) hω
  have hae := (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae (by norm_num : (0 : ℝ) ≤ 1)
    (Eventually.of_forall fun ξ ↦ normSq_nonneg (φ₀ ξ))
    ((continuous_normSq.comp hc0).intervalIntegrable 0 1)).mp
    ((mul_eq_zero.mp him_int).resolve_left hα4_im)
  have hφ₀_Icc : ∀ ξ ∈ Set.Icc (0 : ℝ) 1, φ₀ ξ = 0 := fun ξ hξ ↦ by
    by_contra hne
    rcases (mem_closure_iff.mp (by rwa [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)] :
      ξ ∈ closure (Set.Ioo (0 : ℝ) 1))) {t | φ₀ t ≠ 0} (isOpen_ne_fun hc0 continuous_const) hne
      with ⟨t₀, ht₀_ne, ht₀_Ioo⟩
    refine (isOpen_Ioo.inter (isOpen_ne_fun hc0 continuous_const)).measure_pos volume
      ⟨t₀, ht₀_Ioo, ht₀_ne⟩ |>.ne' (measure_eq_zero_iff_ae_notMem.mpr ?_)
    filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp hae] with t ht ⟨htIoo, htne⟩
    exact (normSq_pos.mpr htne).ne' (ht (Ioo_subset_Ioc_self htIoo))
  have hφ₂_Icc :=
    deriv_zero_on_Icc_of_eq_zero hc2 hd1 (deriv_zero_on_Icc_of_eq_zero hc1 hd0 hφ₀_Icc)
  have hφ₂_0 := hφ₂_Icc 0 ⟨le_rfl, by norm_num⟩
  have hφ₃_0 := deriv_zero_on_Icc_of_eq_zero hc3 hd2 hφ₂_Icc 0 ⟨le_rfl, by norm_num⟩
  simp only [φ₂, φ₃, mode4, ofReal_zero, mul_zero, cosh_zero, cos_zero, sinh_zero, sin_zero,
    mul_one, add_zero, mul_eq_zero] at hφ₂_0 hφ₃_0
  have hα_ne := beamAlpha_ne_zero p hω
  have hA0 : A = 0 := hφ₂_0.elim (fun hp ↦ absurd (eq_zero_of_pow_eq_zero hp) hα_ne)
    fun hl ↦ by linear_combination hl / 2
  have hB0 : B = 0 := hφ₃_0.elim (fun hp ↦ absurd (eq_zero_of_pow_eq_zero hp) hα_ne)
    fun hl ↦ by linear_combination -hl / 2
  have hsin_sq : sin α ^ 2 = 0 := by
    rw [eq_neg_of_add_eq_zero_left hA0] at hzero; linear_combination hzero + cos_sq_add_sin_sq α
  have hns : normSq (sinh α) = 0 := by
    rw [sub_eq_zero.mp hB0, eq_zero_of_pow_eq_zero hsin_sq, map_zero]
  rw [normSq_complex_sinh] at hns
  nlinarith [sq_pos_of_pos (Real.sinh_pos_iff.mpr (beamAlpha_re_pos p hω)),
    sq_nonneg (Real.sin α.im)]

/-- Nonvanishing of `C_2(ω) = 2 + 2 \cosh α(ω) \cos α(ω)` for every nonzero real frequency `ω`. -/
theorem beamC2_ne_zero (p : SatelliteConstants) {ω : ℝ} (hω : ω ≠ 0) : beamC2 p ω ≠ 0 := by
  rw [show beamC2 p ω = 2 * (1 + cosh (beamAlpha p ω) * cos (beamAlpha p ω)) by
    dsimp [beamC2]; ring]
  exact mul_ne_zero two_ne_zero (one_add_cosh_mul_cos_beamAlpha_ne_zero p hω)

/-- Exact cancellation identity for `C_{2,ω}` eliminating `C_3(ω)`. -/
theorem beamCoeff2_eq (p : SatelliteConstants) {ω : ℝ} (hω : ω ≠ 0) :
    beamCoeff2 p ω = -(cos (beamAlpha p ω) * sinh (beamAlpha p ω) +
        sin (beamAlpha p ω) * cosh (beamAlpha p ω)) /
      (2 * (1 + cosh (beamAlpha p ω) * cos (beamAlpha p ω))) := by
  set α := beamAlpha p ω
  have hnum : beamC2 p ω * cos α - beamC1 p ω * beamC5 p ω =
      -(cos α * sinh α + sin α * cosh α) * beamC3 p ω := by
    dsimp only [beamC1, beamC2, beamC3, beamC5, α]
    linear_combination -cos α * cosh_sq_sub_sinh_sq α + cosh α * cos_sq_add_sin_sq α
  rw [beamCoeff2, hnum, mul_div_mul_right _ _ (beamC3_ne_zero p hω)]; dsimp [beamC2, α]; ring

private theorem beamCoeff4_eq (p : SatelliteConstants) {ω : ℝ} (hω : ω ≠ 0) :
    beamCoeff4 p ω = (1 + cosh (beamAlpha p ω) * cos (beamAlpha p ω) -
        sin (beamAlpha p ω) * sinh (beamAlpha p ω)) /
      (2 * (1 + cosh (beamAlpha p ω) * cos (beamAlpha p ω))) := by
  set α := beamAlpha p ω
  have hnum : beamC2 p ω * sin α + beamC4 p ω * beamC5 p ω =
      (1 + cosh α * cos α - sin α * sinh α) * beamC3 p ω := by
    dsimp only [beamC2, beamC3, beamC4, beamC5, α]
    linear_combination -sin α * cosh_sq_sub_sinh_sq α + sinh α * cos_sq_add_sin_sq α
  rw [beamCoeff4, hnum, mul_div_mul_right _ _ (beamC3_ne_zero p hω)]; dsimp [beamC2, α]; ring

/-- Exact algebraic simplification of `2 C_{4,ω} - 1`. -/
theorem two_mul_beamCoeff4_sub_one (p : SatelliteConstants) {ω : ℝ} (hω : ω ≠ 0) :
    2 * beamCoeff4 p ω - 1 = -(sin (beamAlpha p ω) * sinh (beamAlpha p ω)) /
      (1 + cosh (beamAlpha p ω) * cos (beamAlpha p ω)) := by
  rw [beamCoeff4_eq p hω]; field_simp [one_add_cosh_mul_cos_beamAlpha_ne_zero p hω]; ring

private theorem two_mul_beamCoeff1_sub_one (p : SatelliteConstants) {ω : ℝ} (hω : ω ≠ 0) :
    2 * beamCoeff1 p ω - 1 = (sin (beamAlpha p ω) * sinh (beamAlpha p ω)) /
      (1 + cosh (beamAlpha p ω) * cos (beamAlpha p ω)) := by
  rw [beamCoeff1, beamC1, mul_comm (cos _) (cosh _),
    show beamC2 p ω = 2 * (1 + cosh (beamAlpha p ω) * cos (beamAlpha p ω)) by dsimp [beamC2]; ring]
  field_simp [one_add_cosh_mul_cos_beamAlpha_ne_zero p hω]; ring

/-! ### 2. Explicit Classical Solutions `(f_r, g_r)` and Closed-Form Beam Transfer Operators -/

private def poly3 (c₀ c₁ c₂ c₃ : ℂ) (ξ : ℝ) : ℂ :=
  c₀ + c₁ * (ξ : ℂ) + c₂ * (ξ : ℂ) ^ 2 + c₃ * (ξ : ℂ) ^ 3

private theorem hasDerivAt_poly3 (c₀ c₁ c₂ c₃ : ℂ) (ξ : ℝ) :
    HasDerivAt (poly3 c₀ c₁ c₂ c₃) (poly3 c₁ (2 * c₂) (3 * c₃) 0 ξ) ξ := by
  have hx : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 ξ := ofRealCLM.hasDerivAt
  refine (((((hasDerivAt_const ξ c₀).add (hx.const_mul c₁)).add ((hx.pow 2).const_mul c₂)).add
    ((hx.pow 3).const_mul c₃)).congr_deriv (by dsimp only [poly3]; ring)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)

private theorem contDiff_poly3 (c₀ c₁ c₂ c₃ : ℂ) : ContDiff ℝ (⊤ : ℕ∞) (poly3 c₀ c₁ c₂ c₃) := by
  have hx : ContDiff ℝ (⊤ : ℕ∞) (fun ξ : ℝ ↦ (ξ : ℂ)) := ofRealCLM.contDiff
  exact ((contDiff_const.add (contDiff_const.mul hx)).add (contDiff_const.mul (hx.pow 2))).add
    (contDiff_const.mul (hx.pow 3))

private def bvpMode (cA cB u₀ u₁ α s : ℂ) : ℝ → ℂ :=
  mode4 cA cB (s * (u₀ - cA)) (s * (u₁ / α - cB)) α

private theorem deriv_deriv_const_mul_bvpMode (k cA cB u₀ u₁ α s : ℂ) (ξ : ℝ) :
    deriv (deriv (fun t ↦ k * bvpMode cA cB u₀ u₁ α s t)) ξ =
      k * α ^ 2 * bvpMode cA cB u₀ u₁ α (-s) ξ := by
  have hd1 : deriv (fun t ↦ k * bvpMode cA cB u₀ u₁ α s t) =
      fun t ↦ (k * α) * mode4 cB cA (s * (u₁ / α - cB)) (-s * (u₀ - cA)) α t :=
    funext fun t ↦ (((hasDerivAt_mode4 _ _ _ _ α t).const_mul k).congr_deriv (by ring)).deriv
  rw [hd1, ((hasDerivAt_mode4 _ _ _ _ α ξ).const_mul (k * α)).deriv]; dsimp [bvpMode, mode4]; ring

/-- Explicit classical solution component `f_r` of the right solar-panel boundary value problem. -/
def rightBvpF (p : SatelliteConstants) (ω : ℝ) (u : ComplexControlSpace) : ℝ → ℂ :=
  if ω = 0 then poly3 ((p.ρa : ℂ) * u.ofLp 0) ((p.ρa : ℂ) * u.ofLp 1) 0 0
  else fun ξ ↦ (p.ρa : ℂ) * bvpMode
    (beamCoeff1 p ω * u.ofLp 0 - (beamCoeff3 p ω / beamAlpha p ω) * u.ofLp 1)
    (beamCoeff2 p ω * u.ofLp 0 + (beamCoeff4 p ω / beamAlpha p ω) * u.ofLp 1)
    (u.ofLp 0) (u.ofLp 1) (beamAlpha p ω) 1 ξ

/-- Explicit classical solution component `g_r` of the right solar-panel boundary value problem. -/
def rightBvpG (p : SatelliteConstants) (ω : ℝ) (u : ComplexControlSpace) : ℝ → ℂ :=
  if ω = 0 then poly3 (((p.γ / p.EI : ℝ) : ℂ) * (-(u.ofLp 0 / 2) - u.ofLp 1 / 3))
    (((p.γ / p.EI : ℝ) : ℂ) * (u.ofLp 0 + u.ofLp 1 / 2))
    (((p.γ / p.EI : ℝ) : ℂ) * (-(u.ofLp 0 / 2))) (((p.γ / p.EI : ℝ) : ℂ) * (-(u.ofLp 1 / 6)))
  else fun ξ ↦ (beamAlpha p ω ^ 2 / ((ω : ℂ) * I)) * bvpMode
    (beamCoeff1 p ω * u.ofLp 0 - (beamCoeff3 p ω / beamAlpha p ω) * u.ofLp 1)
    (beamCoeff2 p ω * u.ofLp 0 + (beamCoeff4 p ω / beamAlpha p ω) * u.ofLp 1)
    (u.ofLp 0) (u.ofLp 1) (beamAlpha p ω) (-1) ξ

theorem rightBvpF_zero_freq (p : SatelliteConstants) (u : ComplexControlSpace) (ξ : ℝ) :
    rightBvpF p 0 u ξ = (p.ρa : ℂ) * (u.ofLp 0 + (ξ : ℂ) * u.ofLp 1) := by
  simp only [rightBvpF, ↓reduceIte, poly3]; ring

theorem rightBvpG_zero_freq (p : SatelliteConstants) (u : ComplexControlSpace) (ξ : ℝ) :
    rightBvpG p 0 u ξ = ((p.γ / p.EI : ℝ) : ℂ) * ((-(ξ : ℂ) ^ 2 / 2 + (ξ : ℂ) - 1 / 2) * u.ofLp 0 +
      (-(ξ : ℂ) ^ 3 / 6 + (ξ : ℂ) / 2 - 1 / 3) * u.ofLp 1) := by
  simp only [rightBvpG, ↓reduceIte, poly3]; ring

/-- Smoothness `C^∞(ℝ, ℂ)` of `rightBvpF p ω u` for every real frequency `ω` and input `u`. -/
theorem contDiff_rightBvpF (p : SatelliteConstants) (ω : ℝ) (u : ComplexControlSpace) :
    ContDiff ℝ (⊤ : ℕ∞) (rightBvpF p ω u) := by
  by_cases hω : ω = 0 <;> simp only [rightBvpF, hω, ↓reduceIte, bvpMode]
  · exact contDiff_poly3 _ _ _ _
  · exact contDiff_const.mul (contDiff_mode4 _ _ _ _ _)

/-- Smoothness `C^∞(ℝ, ℂ)` of `rightBvpG p ω u` for every real frequency `ω` and input `u`. -/
theorem contDiff_rightBvpG (p : SatelliteConstants) (ω : ℝ) (u : ComplexControlSpace) :
    ContDiff ℝ (⊤ : ℕ∞) (rightBvpG p ω u) := by
  by_cases hω : ω = 0 <;> simp only [rightBvpG, hω, ↓reduceIte, bvpMode]
  · exact contDiff_poly3 _ _ _ _
  · exact contDiff_const.mul (contDiff_mode4 _ _ _ _ _)

/-- First ordinary differential equation `(iω + γ (ρ a)⁻¹) f_r(ξ) + E I g_r''(ξ) = 0` on `ℝ`. -/
theorem rightBvp_ode_one (p : SatelliteConstants) (ω : ℝ) (u : ComplexControlSpace) (ξ : ℝ) :
    ((ω : ℂ) * I + ((p.γ * (p.ρa)⁻¹ : ℝ) : ℂ)) * rightBvpF p ω u ξ +
      (p.EI : ℂ) * deriv (deriv (rightBvpG p ω u)) ξ = 0 := by
  have hρ : (p.ρa : ℂ) ≠ 0 := ofReal_ne_zero.mpr p.ρa_ne_zero
  have hEI : (p.EI : ℂ) ≠ 0 := ofReal_ne_zero.mpr p.EI_ne_zero
  by_cases hω : ω = 0
  · subst hω; rw [rightBvpF_zero_freq]
    have hd1 : deriv (rightBvpG p 0 u) = poly3 (((p.γ / p.EI : ℝ) : ℂ) * (u.ofLp 0 + u.ofLp 1 / 2))
        (2 * (((p.γ / p.EI : ℝ) : ℂ) * (-(u.ofLp 0 / 2))))
        (3 * (((p.γ / p.EI : ℝ) : ℂ) * (-(u.ofLp 1 / 6)))) 0 :=
      funext fun t ↦ by simp only [rightBvpG, ↓reduceIte]; exact (hasDerivAt_poly3 _ _ _ _ t).deriv
    rw [hd1, (hasDerivAt_poly3 _ _ _ _ ξ).deriv]; dsimp [poly3]
    push_cast; field_simp [hρ, hEI]; ring
  · have hωc : (ω : ℂ) ≠ 0 := ofReal_ne_zero.mpr hω
    have hd2 : deriv (deriv (rightBvpG p ω u)) ξ =
        (beamAlpha p ω ^ 4 / (((ω : ℂ) * I) * (p.ρa : ℂ))) * rightBvpF p ω u ξ := by
      simp only [rightBvpG, rightBvpF, hω, ↓reduceIte]
      rw [deriv_deriv_const_mul_bvpMode, neg_neg]; field_simp [hρ, hωc, I_ne_zero]
    rw [hd2, beamAlpha_pow_four p hω]; push_cast; field_simp [hρ, hEI, hωc, I_ne_zero]
    linear_combination rightBvpF p ω u ξ * (ω : ℂ) * (p.ρa : ℂ) * I_sq

/-- Second ordinary differential equation `-(ρ a)⁻¹ f_r''(ξ) + iω g_r(ξ) = 0` on `ℝ`. -/
theorem rightBvp_ode_two (p : SatelliteConstants) (ω : ℝ) (u : ComplexControlSpace) (ξ : ℝ) :
    -(((p.ρa)⁻¹ : ℝ) : ℂ) * deriv (deriv (rightBvpF p ω u)) ξ +
      ((ω : ℂ) * I) * rightBvpG p ω u ξ = 0 := by
  by_cases hω : ω = 0
  · subst hω
    have hd1 : deriv (rightBvpF p 0 u) = poly3 ((p.ρa : ℂ) * u.ofLp 1) 0 0 0 := funext fun t ↦ by
      simp only [rightBvpF, ↓reduceIte]; rw [(hasDerivAt_poly3 _ _ _ _ t).deriv, mul_zero, mul_zero]
    rw [hd1, (hasDerivAt_poly3 _ _ _ _ ξ).deriv]; simp [poly3]
  · have hρ : (p.ρa : ℂ) ≠ 0 := ofReal_ne_zero.mpr p.ρa_ne_zero
    have hωc : (ω : ℂ) ≠ 0 := ofReal_ne_zero.mpr hω
    simp only [rightBvpF, rightBvpG, hω, ↓reduceIte]; rw [deriv_deriv_const_mul_bvpMode]
    set M := bvpMode (beamCoeff1 p ω * u.ofLp 0 - (beamCoeff3 p ω / beamAlpha p ω) * u.ofLp 1)
      (beamCoeff2 p ω * u.ofLp 0 + (beamCoeff4 p ω / beamAlpha p ω) * u.ofLp 1)
      (u.ofLp 0) (u.ofLp 1) (beamAlpha p ω) (-1) ξ
    push_cast; field_simp [hρ, hωc, I_ne_zero]; ring

/-- Clamped junction value `f_r(0) = ρ a u₁` at `ξ = 0`. -/
@[simp] theorem rightBvpF_eval_zero (p : SatelliteConstants) (ω : ℝ) (u : ComplexControlSpace) :
    rightBvpF p ω u 0 = (p.ρa : ℂ) * u.ofLp 0 := by
  by_cases hω : ω = 0 <;> simp [rightBvpF, hω, poly3, bvpMode, mode4]

/-- Clamped junction slope `f_r'(0) = ρ a u₂` at `ξ = 0`. -/
@[simp] theorem deriv_rightBvpF_eval_zero (p : SatelliteConstants) (ω : ℝ)
    (u : ComplexControlSpace) : deriv (rightBvpF p ω u) 0 = (p.ρa : ℂ) * u.ofLp 1 := by
  by_cases hω : ω = 0
  · subst hω; simp only [rightBvpF, ↓reduceIte]
    rw [(hasDerivAt_poly3 _ _ _ _ 0).deriv]; simp [poly3]
  · have hα := beamAlpha_ne_zero p hω; simp only [rightBvpF, hω, ↓reduceIte, bvpMode]
    rw [((hasDerivAt_mode4 _ _ _ _ _ 0).const_mul _).deriv]
    simp only [mode4, ofReal_zero, mul_zero, cosh_zero, sinh_zero, cos_zero, sin_zero]
    field_simp [hα]; ring

/-- Free-tip bending moment boundary condition `g_r(1) = 0` at `ξ = 1`. -/
@[simp] theorem rightBvpG_eval_one (p : SatelliteConstants) (ω : ℝ) (u : ComplexControlSpace) :
    rightBvpG p ω u 1 = 0 := by
  by_cases hω : ω = 0
  · subst hω; rw [rightBvpG_zero_freq]; push_cast; ring
  · simp only [rightBvpG, hω, ↓reduceIte, bvpMode]; apply mul_eq_zero_of_right
    simp only [mode4, ofReal_one, mul_one]; set α := beamAlpha p ω
    have hα : α ≠ 0 := beamAlpha_ne_zero p hω
    have hden := one_add_cosh_mul_cos_beamAlpha_ne_zero p hω
    rw [beamCoeff1, beamCoeff2_eq p hω, beamCoeff3, beamCoeff4_eq p hω, beamC1, beamC4,
      show beamC2 p ω = 2 * (1 + cosh α * cos α) by dsimp [beamC2]; ring]
    simp_rw [mul_comm (cos _) (cosh _)]; dsimp only [α] at hden hα ⊢; field_simp [hden, hα]
    linear_combination (u.ofLp 0 * α * cos α + u.ofLp 1 * sin α) * cosh_sq_sub_sinh_sq α -
      (u.ofLp 0 * α * cosh α + u.ofLp 1 * sinh α) * cos_sq_add_sin_sq α

/-- Free-tip shear boundary condition `g_r'(1) = 0` at `ξ = 1`. -/
@[simp] theorem deriv_rightBvpG_eval_one (p : SatelliteConstants) (ω : ℝ)
    (u : ComplexControlSpace) : deriv (rightBvpG p ω u) 1 = 0 := by
  by_cases hω : ω = 0
  · subst hω; simp only [rightBvpG, ↓reduceIte]
    rw [(hasDerivAt_poly3 _ _ _ _ 1).deriv]; dsimp [poly3]; push_cast; ring
  · simp only [rightBvpG, hω, ↓reduceIte, bvpMode]
    rw [((hasDerivAt_mode4 _ _ _ _ _ 1).const_mul _).deriv]
    apply mul_eq_zero_of_right; apply mul_eq_zero_of_right
    simp only [mode4, ofReal_one, mul_one]; set α := beamAlpha p ω
    have hα : α ≠ 0 := beamAlpha_ne_zero p hω
    have hden := one_add_cosh_mul_cos_beamAlpha_ne_zero p hω
    have hden' : 1 + cos α * cosh α ≠ 0 := mul_comm (cos α) (cosh α) ▸ hden
    rw [beamCoeff1, beamCoeff2_eq p hω, beamCoeff3, beamCoeff4_eq p hω, beamC1, beamC4,
      show beamC2 p ω = 2 * (1 + cosh α * cos α) by dsimp [beamC2]; ring]
    dsimp only [α] at hden hden' hα ⊢; field_simp [hden, hden', hα]
    linear_combination (-u.ofLp 0 * α * sin α + u.ofLp 1 * cos α) * cosh_sq_sub_sinh_sq α +
      (-u.ofLp 0 * α * sinh α - u.ofLp 1 * cosh α) * cos_sq_add_sin_sq α

/-- Zero-frequency junction shear evaluation `E I g_r'(0) = γ (u₁ + u₂ / 2)`. -/
theorem mul_EI_deriv_rightBvpG_zero_freq (p : SatelliteConstants) (u : ComplexControlSpace) :
    (p.EI : ℂ) * deriv (rightBvpG p 0 u) 0 = (p.γ : ℂ) * (u.ofLp 0 + (1 / 2 : ℂ) * u.ofLp 1) := by
  have hEI : (p.EI : ℂ) ≠ 0 := ofReal_ne_zero.mpr p.EI_ne_zero
  simp only [rightBvpG, ↓reduceIte]; rw [(hasDerivAt_poly3 _ _ _ _ 0).deriv]; dsimp [poly3]
  push_cast; field_simp [hEI]; ring

/-- Zero-frequency junction moment evaluation `-E I g_r(0) = γ (u₁ / 2 + u₂ / 3)`. -/
theorem neg_mul_EI_rightBvpG_zero_freq (p : SatelliteConstants) (u : ComplexControlSpace) :
    -(p.EI : ℂ) * rightBvpG p 0 u 0 =
      (p.γ : ℂ) * ((1 / 2 : ℂ) * u.ofLp 0 + (1 / 3 : ℂ) * u.ofLp 1) := by
  have hEI : (p.EI : ℂ) ≠ 0 := ofReal_ne_zero.mpr p.EI_ne_zero
  rw [rightBvpG_zero_freq]; push_cast; field_simp [hEI]; ring

/-- Nonzero-frequency junction shear derivative `g_r'(0)` formula. -/
theorem deriv_rightBvpG_eval_zero_of_ne_zero (p : SatelliteConstants) {ω : ℝ} (hω : ω ≠ 0)
    (u : ComplexControlSpace) :
    deriv (rightBvpG p ω u) 0 =
      2 * (beamAlpha p ω ^ 3 / ((ω : ℂ) * I)) * beamCoeff2 p ω * u.ofLp 0 +
        (beamAlpha p ω ^ 2 / ((ω : ℂ) * I)) * (2 * beamCoeff4 p ω - 1) * u.ofLp 1 := by
  have hα := beamAlpha_ne_zero p hω; simp only [rightBvpG, hω, ↓reduceIte, bvpMode]
  rw [((hasDerivAt_mode4 _ _ _ _ _ 0).const_mul _).deriv]
  simp only [mode4, ofReal_zero, mul_zero, sinh_zero, sin_zero, cosh_zero, cos_zero]
  field_simp [hα, ofReal_ne_zero.mpr hω, I_ne_zero]; ring

/-- Nonzero-frequency junction value `g_r(0)` formula. -/
theorem rightBvpG_eval_zero_of_ne_zero (p : SatelliteConstants) {ω : ℝ} (hω : ω ≠ 0)
    (u : ComplexControlSpace) :
    rightBvpG p ω u 0 = (beamAlpha p ω ^ 2 / ((ω : ℂ) * I)) * (2 * beamCoeff1 p ω - 1) * u.ofLp 0 -
      2 * (beamAlpha p ω / ((ω : ℂ) * I)) * beamCoeff3 p ω * u.ofLp 1 := by
  have hα := beamAlpha_ne_zero p hω
  simp only [rightBvpG, hω, ↓reduceIte, bvpMode, mode4, ofReal_zero, mul_zero, cosh_zero, cos_zero,
    sinh_zero, sin_zero]; field_simp [hα, ofReal_ne_zero.mpr hω, I_ne_zero]; ring

private def matrix2CLM (a₀₀ a₀₁ a₁₀ a₁₁ : ℂ) : ComplexControlSpace →L[ℂ] ComplexControlSpace :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ mkComplexControl (a₀₀ * u.ofLp 0 + a₀₁ * u.ofLp 1)
        (a₁₀ * u.ofLp 0 + a₁₁ * u.ofLp 1)
      map_add' := fun _ _ ↦ by apply ofLp_injective 2; ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun _ _ ↦ by apply ofLp_injective 2; ext i; fin_cases i <;> simp <;> ring }

private theorem norm_matrix2CLM_le (a₀₀ a₀₁ a₁₀ a₁₁ : ℂ) :
    ‖matrix2CLM a₀₀ a₀₁ a₁₀ a₁₁‖ ≤ ‖a₀₀‖ + ‖a₀₁‖ + ‖a₁₀‖ + ‖a₁₁‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
  have hu : ‖u.ofLp 0‖ ≤ ‖u‖ ∧ ‖u.ofLp 1‖ ≤ ‖u‖ := by
    constructor <;>
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), complexControlSpace_norm_sq] <;>
      linarith [sq_nonneg ‖u.ofLp 0‖, sq_nonneg ‖u.ofLp 1‖]
  have hr0 : ‖a₀₀ * u.ofLp 0 + a₀₁ * u.ofLp 1‖ ≤ (‖a₀₀‖ + ‖a₀₁‖) * ‖u‖ :=
    (norm_add_le _ _).trans (by simp only [norm_mul]; nlinarith [norm_nonneg a₀₀, norm_nonneg a₀₁])
  have hr1 : ‖a₁₀ * u.ofLp 0 + a₁₁ * u.ofLp 1‖ ≤ (‖a₁₀‖ + ‖a₁₁‖) * ‖u‖ :=
    (norm_add_le _ _).trans (by simp only [norm_mul]; nlinarith [norm_nonneg a₁₀, norm_nonneg a₁₁])
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, complexControlSpace_norm_sq]
  simp only [matrix2CLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    mkComplexControl_zero, mkComplexControl_one]
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) hr0 2, pow_le_pow_left₀ (norm_nonneg _) hr1 2,
    mul_nonneg (add_nonneg (norm_nonneg a₀₀) (norm_nonneg a₀₁))
      (add_nonneg (norm_nonneg a₁₀) (norm_nonneg a₁₁)), sq_nonneg ‖u‖]

/-- Closed-form imaginary-axis transfer operator `P_r(iω) : ℂ² →L[ℂ] ℂ²` of the right panel. -/
def rightBeamTransferCLM (p : SatelliteConstants) (ω : ℝ) :
    ComplexControlSpace →L[ℂ] ComplexControlSpace :=
  if ω = 0 then matrix2CLM (p.γ : ℂ) ((p.γ : ℂ) / 2) ((p.γ : ℂ) / 2) ((p.γ : ℂ) / 3)
  else matrix2CLM (2 * (p.EI : ℂ) * (beamAlpha p ω ^ 3 / ((ω : ℂ) * I)) * beamCoeff2 p ω)
    ((p.EI : ℂ) * (beamAlpha p ω ^ 2 / ((ω : ℂ) * I)) * (2 * beamCoeff4 p ω - 1))
    (-(p.EI : ℂ) * (beamAlpha p ω ^ 2 / ((ω : ℂ) * I)) * (2 * beamCoeff1 p ω - 1))
    (2 * (p.EI : ℂ) * (beamAlpha p ω / ((ω : ℂ) * I)) * beamCoeff3 p ω)

/-- Identity matching `rightBeamTransferCLM p ω u` with `E I [g_r'(0), -g_r(0)]ᵀ` for `ω ∈ ℝ`. -/
theorem rightBeamTransferCLM_eq_bvp (p : SatelliteConstants) (ω : ℝ) (u : ComplexControlSpace) :
    rightBeamTransferCLM p ω u =
      mkComplexControl ((p.EI : ℂ) * deriv (rightBvpG p ω u) 0)
        (-(p.EI : ℂ) * rightBvpG p ω u 0) := by
  by_cases hω : ω = 0
  · subst hω; rw [mul_EI_deriv_rightBvpG_zero_freq, neg_mul_EI_rightBvpG_zero_freq]
    apply ofLp_injective 2; ext i; fin_cases i <;> simp [rightBeamTransferCLM, matrix2CLM] <;> ring
  · rw [deriv_rightBvpG_eval_zero_of_ne_zero p hω, rightBvpG_eval_zero_of_ne_zero p hω]
    apply ofLp_injective 2; ext i; fin_cases i <;>
      simp [rightBeamTransferCLM, hω, matrix2CLM] <;> ring

/-- Closed-form diagonal transfer operator `P_b(iω) : ℂ² →L[ℂ] ℂ²` of the combined beam system. -/
def beamTransferDiagCLM (p : SatelliteConstants) (ω : ℝ) :
    ComplexControlSpace →L[ℂ] ComplexControlSpace :=
  if ω = 0 then diagComplexControlCLM (2 * (p.γ : ℂ)) ((2 / 3 : ℂ) * (p.γ : ℂ))
  else diagComplexControlCLM (4 * (p.EI : ℂ) * (beamAlpha p ω ^ 3 / ((ω : ℂ) * I)) * beamCoeff2 p ω)
    (4 * (p.EI : ℂ) * (beamAlpha p ω / ((ω : ℂ) * I)) * beamCoeff3 p ω)

@[simp] theorem beamTransferDiagCLM_zero_freq (p : SatelliteConstants) :
    beamTransferDiagCLM p 0 = diagComplexControlCLM (2 * (p.γ : ℂ)) ((2 / 3 : ℂ) * (p.γ : ℂ)) := by
  simp [beamTransferDiagCLM]

theorem beamTransferDiagCLM_of_ne_zero (p : SatelliteConstants) {ω : ℝ} (hω : ω ≠ 0) :
    beamTransferDiagCLM p ω = diagComplexControlCLM
      (4 * (p.EI : ℂ) * (beamAlpha p ω ^ 3 / ((ω : ℂ) * I)) * beamCoeff2 p ω)
      (4 * (p.EI : ℂ) * (beamAlpha p ω / ((ω : ℂ) * I)) * beamCoeff3 p ω) := by
  simp [beamTransferDiagCLM, hω]

/-- Parity-cancellation identity `J P_r(iω) J + P_r(iω) = P_b(iω)` for every real frequency `ω`. -/
theorem rightBeamTransferCLM_add_parity_eq_beamTransferDiagCLM (p : SatelliteConstants) (ω : ℝ) :
    (diagComplexControlCLM 1 (-1)).comp
        ((rightBeamTransferCLM p ω).comp (diagComplexControlCLM 1 (-1))) +
      rightBeamTransferCLM p ω = beamTransferDiagCLM p ω := by
  ext u i; by_cases hω : ω = 0 <;> fin_cases i <;>
    simp [rightBeamTransferCLM, beamTransferDiagCLM, hω, matrix2CLM] <;> ring

/-- Nonsingularity (bijectivity) of the zero-frequency beam transfer operator `P_b(0)`. -/
theorem beamTransferDiagCLM_zero_bijective (p : SatelliteConstants) :
    Function.Bijective (beamTransferDiagCLM p 0) := by
  have hγ : (p.γ : ℂ) ≠ 0 := ofReal_ne_zero.mpr p.γ_ne_zero
  have hd0 : (2 * (p.γ : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero hγ
  have hd1 : ((2 / 3 : ℂ) * (p.γ : ℂ)) ≠ 0 := mul_ne_zero (by norm_num) hγ
  refine ⟨fun u v h ↦ ?_, fun w ↦ ⟨diagComplexControlCLM (2 * (p.γ : ℂ))⁻¹
    (((2 / 3 : ℂ) * (p.γ : ℂ))⁻¹) w, ?_⟩⟩
  · have h0 := congrArg (fun z : ComplexControlSpace ↦ z.ofLp 0) h
    have h1 := congrArg (fun z : ComplexControlSpace ↦ z.ofLp 1) h
    simp only [beamTransferDiagCLM_zero_freq, diagComplexControlCLM_zero, diagComplexControlCLM_one,
      mul_eq_mul_left_iff, hd0, hd1, or_false] at h0 h1
    apply ofLp_injective 2; ext i; fin_cases i <;> assumption
  · apply ofLp_injective 2; ext i; fin_cases i <;>
      simp [beamTransferDiagCLM_zero_freq] <;> field_simp [hγ]

private theorem cube_div_six_le_sinh {t : ℝ} (ht : 0 ≤ t) : t ^ 3 / 6 ≤ Real.sinh t := by
  have hm2 : MonotoneOn (fun u : ℝ ↦ Real.cosh u - u ^ 2 / 2) (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun u hu ↦ by
      have hd : HasDerivAt (fun s : ℝ ↦ Real.cosh s - s ^ 2 / 2) (Real.sinh u - u) u := by
        convert (Real.hasDerivAt_cosh u).sub (((hasDerivAt_id' u).pow 2).div_const 2) using 1; ring
      rw [hd.deriv]; linarith [self_le_sinh (Set.mem_Ici.mp (interior_subset hu))]
  have hm3 : MonotoneOn (fun u : ℝ ↦ Real.sinh u - u ^ 3 / 6) (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun u hu ↦ by
      have hu0 := Set.mem_Ici.mp (interior_subset hu)
      have hd : HasDerivAt (fun s : ℝ ↦ Real.sinh s - s ^ 3 / 6) (Real.cosh u - u ^ 2 / 2) u := by
        convert (Real.hasDerivAt_sinh u).sub (((hasDerivAt_id' u).pow 3).div_const 6) using 1; ring
      rw [hd.deriv]; have h := hm2 (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hu0) hu0
      simp only [Real.cosh_zero] at h; norm_num at h; linarith
  have h := hm3 (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  simp only [Real.sinh_zero] at h; norm_num at h; linarith

private theorem cosh_mul_cos_den_bounds {α : ℂ} (h2 : 2 ≤ ‖cosh α * cos α‖) :
    0 < ‖cosh α * cos α‖ ∧ ‖cosh α‖ ≠ 0 ∧ cos α ≠ 0 ∧
      ‖cosh α * cos α‖ ≤ 2 * ‖1 + cosh α * cos α‖ := by
  have hp : 0 < ‖cosh α * cos α‖ := lt_of_lt_of_le (by norm_num) h2
  have htri := norm_sub_norm_le (cosh α * cos α) (-1 : ℂ)
  rw [sub_neg_eq_add, add_comm _ 1, norm_neg, norm_one] at htri
  exact ⟨hp, fun h0 ↦ by rw [norm_mul, h0, zero_mul] at hp; linarith,
    fun h0 ↦ by rw [h0, mul_zero, norm_zero] at hp; linarith, by linarith⟩

private theorem high_freq_trig_hyp_estimates (p : SatelliteConstants) :
    ∃ ω₀ > 0, ∃ c_den > 0, ∃ C_th > 0, ∃ C_tn > 0, ∀ ω : ℝ, ω₀ ≤ |ω| →
      2 ≤ ‖cosh (beamAlpha p ω) * cos (beamAlpha p ω)‖ ∧
      c_den * |ω| ≤ ‖1 + cosh (beamAlpha p ω) * cos (beamAlpha p ω)‖ ∧
      ‖tanh (beamAlpha p ω)‖ ≤ C_th ∧ ‖tan (beamAlpha p ω)‖ ≤ C_tn * Real.sqrt |ω| := by
  rcases exists_beamAlpha_re_im_bounds p with ⟨ω₂, hω₂, M₁, hM₁, _, _, M₃, hM₃, _, _, hbd⟩
  set c₀ : ℝ := M₁ ^ 3 * M₃ / 6; have hc₀ : 0 < c₀ := by positivity
  set C_th : ℝ := Real.sqrt (1 + 1 / M₁ ^ 2); set C_tn : ℝ := Real.sqrt (1 + 1 / M₃ ^ 2)
  refine ⟨max (max ω₂ 1) (2 / c₀), by positivity, c₀ / 2, by positivity, C_th, by positivity,
    C_tn, by positivity, fun ω hω ↦ ?_⟩
  simp only [max_le_iff] at hω; rcases hω with ⟨⟨hω₂_le, h1_le⟩, hc₀_le⟩
  rcases hbd ω hω₂_le with ⟨⟨hre_lo, _⟩, ⟨him_lo, _⟩⟩
  set α := beamAlpha p ω; have hre_pos : 0 < α.re := lt_of_lt_of_le (by positivity) hre_lo
  have hsh_re : M₁ ^ 3 * (|ω| * Real.sqrt |ω|) / 6 ≤ Real.sinh α.re :=
    (pow_three_mul_sqrt (abs_nonneg ω) ▸ div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) hre_lo 3) (by positivity)).trans
      (cube_div_six_le_sinh hre_pos.le)
  have hsh_im : M₃ / Real.sqrt |ω| ≤ |Real.sinh α.im| :=
    Real.abs_sinh α.im ▸ him_lo.trans (self_le_sinh (abs_nonneg _))
  have hch_lo : Real.sinh α.re ≤ ‖cosh α‖ := by
    rw [← sq_le_sq₀ (Real.sinh_pos_iff.mpr hre_pos).le (norm_nonneg _), Complex.sq_norm,
      normSq_complex_cosh]
    linarith [sq_nonneg (Real.cos α.im)]
  have hcs_lo : |Real.sinh α.im| ≤ ‖cos α‖ := by
    rw [← sq_le_sq₀ (abs_nonneg _) (norm_nonneg _), sq_abs, Complex.sq_norm, normSq_complex_cos]
    linarith [sq_nonneg (Real.cos α.re)]
  have hprod_lo : c₀ * |ω| ≤ ‖cosh α * cos α‖ := by
    rw [norm_mul]
    calc c₀ * |ω| = (M₁ ^ 3 * (|ω| * Real.sqrt |ω|) / 6) * (M₃ / Real.sqrt |ω|) := by
          dsimp [c₀]; field_simp [(Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < |ω|)).ne']
      _ ≤ Real.sinh α.re * |Real.sinh α.im| :=
          mul_le_mul hsh_re hsh_im (by positivity) (Real.sinh_pos_iff.mpr hre_pos).le
      _ ≤ ‖cosh α‖ * ‖cos α‖ := mul_le_mul hch_lo hcs_lo (abs_nonneg _) (norm_nonneg _)
  have hprod2 : 2 ≤ ‖cosh α * cos α‖ :=
    ((div_le_iff₀ hc₀).mp hc₀_le |>.trans_eq (mul_comm _ _)).trans hprod_lo
  have hden_lo := (cosh_mul_cos_den_bounds hprod2).2.2.2
  have hth : ‖tanh α‖ ≤ C_th := by
    have hsh1 : M₁ ≤ Real.sinh α.re := (le_mul_of_one_le_right hM₁.le
      (Real.one_le_sqrt.mpr h1_le)).trans (hre_lo.trans (self_le_sinh hre_pos.le))
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), tanh_eq_sinh_div_cosh, norm_div, div_pow,
      Complex.sq_norm, Complex.sq_norm, normSq_complex_sinh, normSq_complex_cosh,
      Real.sq_sqrt (by positivity),
      div_le_iff₀ (add_pos_of_pos_of_nonneg (sq_pos_of_pos (hM₁.trans_le hsh1)) (sq_nonneg _))]
    have hinv : 1 ≤ Real.sinh α.re ^ 2 / M₁ ^ 2 :=
      (one_le_div (sq_pos_of_pos hM₁)).mpr (pow_le_pow_left₀ hM₁.le hsh1 2)
    linarith [Real.sin_sq_le_one α.im, show (1 + 1 / M₁ ^ 2) *
      (Real.sinh α.re ^ 2 + Real.cos α.im ^ 2) = Real.sinh α.re ^ 2 + Real.sinh α.re ^ 2 / M₁ ^ 2 +
        (1 + 1 / M₁ ^ 2) * Real.cos α.im ^ 2 by ring,
      (by positivity : 0 ≤ (1 + 1 / M₁ ^ 2) * Real.cos α.im ^ 2)]
  have htn : ‖tan α‖ ≤ C_tn * Real.sqrt |ω| := by
    have hsh_sq : M₃ ^ 2 / |ω| ≤ Real.sinh α.im ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hsh_im 2
      rwa [div_pow, Real.sq_sqrt (abs_nonneg ω), sq_abs] at this
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), tan_eq_sin_div_cos, norm_div, div_pow,
      Complex.sq_norm, Complex.sq_norm, normSq_complex_sin, normSq_complex_cos, mul_pow,
      Real.sq_sqrt (by positivity), Real.sq_sqrt (abs_nonneg ω),
      div_le_iff₀ (add_pos_of_nonneg_of_pos (sq_nonneg _) (lt_of_lt_of_le (by positivity) hsh_sq))]
    have h1 : 1 ≤ |ω| * Real.sinh α.im ^ 2 / M₃ ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hM₃), one_mul, mul_comm]
      exact (div_le_iff₀ (zero_lt_one.trans_le h1_le)).mp hsh_sq
    linarith [Real.sin_sq_le_one α.re, le_mul_of_one_le_left (sq_nonneg (Real.sinh α.im)) h1_le,
      show (1 + 1 / M₃ ^ 2) * |ω| * (Real.cos α.re ^ 2 + Real.sinh α.im ^ 2) =
        |ω| * Real.sinh α.im ^ 2 + |ω| * Real.sinh α.im ^ 2 / M₃ ^ 2 +
          (1 + 1 / M₃ ^ 2) * |ω| * Real.cos α.re ^ 2 by ring,
      (by positivity : 0 ≤ (1 + 1 / M₃ ^ 2) * |ω| * Real.cos α.re ^ 2)]
  exact ⟨hprod2, by linarith, hth, htn⟩

private theorem exists_norm_beamAlpha_bound (p : SatelliteConstants) :
    ∃ ω₂ > 0, ∃ Amax > 0, ∀ ω : ℝ, ω₂ ≤ |ω| → ‖beamAlpha p ω‖ ≤ Amax * Real.sqrt |ω| := by
  rcases exists_beamAlpha_re_im_bounds p with ⟨ω₂, hω₂, _, _, M₂, hM₂, _, _, _, _, hbd⟩
  refine ⟨ω₂, hω₂, 2 * M₂, by positivity, fun ω hω ↦ ?_⟩
  have hω_pos : 0 < |ω| := hω₂.trans_le hω; have hω_ne : ω ≠ 0 := abs_pos.mp hω_pos
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), Complex.sq_norm, normSq_apply, ← sq, ← sq,
    ← sq_abs (beamAlpha p ω).im, mul_pow, Real.sq_sqrt hω_pos.le]
  have hre2 := pow_le_pow_left₀ (beamAlpha_re_pos p hω_ne).le (hbd ω hω).1.2 2
  rw [mul_pow, Real.sq_sqrt hω_pos.le] at hre2
  linarith [pow_le_pow_left₀ (abs_nonneg _) (abs_beamAlpha_im_lt_re p hω_ne).le 2,
    show (2 * M₂) ^ 2 * |ω| = 4 * (M₂ ^ 2 * |ω|) by ring, mul_nonneg (sq_nonneg M₂) hω_pos.le]

/-- High-frequency `√|ω|` upper bounds on the boundary coefficients `|C_{2,ω}|` and `|C_{3,ω}|`. -/
theorem exists_beamCoeff_high_freq_bounds (p : SatelliteConstants) :
    ∃ ω₀ > 0, ∃ K₂ > 0, ∃ K₃ > 0, ∀ ω : ℝ, ω₀ ≤ |ω| →
      ‖beamCoeff2 p ω‖ ≤ K₂ * Real.sqrt |ω| ∧ ‖beamCoeff3 p ω‖ ≤ K₃ * Real.sqrt |ω| := by
  rcases high_freq_trig_hyp_estimates p with ⟨ω₀, hω₀, _, _, C_th, hC_th, C_tn, hC_tn, hest⟩
  set K : ℝ := C_th + C_tn
  refine ⟨max ω₀ 1, by positivity, K, by positivity, K, by positivity, fun ω hω ↦ ?_⟩
  rcases max_le_iff.mp hω with ⟨hω₀_le, h1_le⟩
  have hω_ne : ω ≠ 0 := abs_pos.mp (zero_lt_one.trans_le h1_le)
  rcases hest ω hω₀_le with ⟨hprod2, _, hth, htn⟩; set α := beamAlpha p ω
  rcases cosh_mul_cos_den_bounds hprod2 with ⟨hden_pos, hch, hcs, hden_lo⟩
  have hsum_le : ∀ s : ℂ, ‖s‖ = 1 →
      ‖(cos α * sinh α + s * (sin α * cosh α)) / (2 * (1 + cosh α * cos α))‖ ≤
        K * Real.sqrt |ω| := fun s hs ↦ by
    rw [norm_div, norm_mul, norm_ofNat]
    calc ‖cos α * sinh α + s * (sin α * cosh α)‖ / (2 * ‖1 + cosh α * cos α‖)
        ≤ (‖cos α * sinh α‖ + ‖sin α * cosh α‖) / ‖cosh α * cos α‖ := div_le_div₀ (by positivity)
          (by simpa [norm_mul, hs] using norm_add_le (cos α * sinh α) (s * (sin α * cosh α)))
          hden_pos hden_lo
      _ = ‖tanh α‖ + ‖tan α‖ := by
          rw [add_div, tanh_eq_sinh_div_cosh, tan_eq_sin_div_cos, norm_div, norm_div, norm_mul,
            norm_mul, norm_mul]; field_simp [hch, norm_ne_zero_iff.mpr hcs]
      _ ≤ K * Real.sqrt |ω| := by
          dsimp [K]; linarith [le_mul_of_one_le_right hC_th.le (Real.one_le_sqrt.mpr h1_le)]
  refine ⟨?_, ?_⟩
  · rw [beamCoeff2_eq p hω_ne, neg_div, norm_neg]; simpa using hsum_le 1 norm_one
  · rw [beamCoeff3, beamC4, show beamC2 p ω = 2 * (1 + cosh α * cos α) by dsimp [beamC2]; ring]
    simpa [sub_eq_add_neg] using hsum_le (-1) (by simp)

/-- High-frequency linear operator-norm bound `‖P_r(iω)‖ ≤ M₀ (|ω| + 1)` on `P_r(iω)`. -/
theorem exists_rightBeamTransferCLM_high_freq_bound (p : SatelliteConstants) :
    ∃ ω₀ > 0, ∃ M₀ > 0, ∀ ω : ℝ, ω₀ ≤ |ω| → ‖rightBeamTransferCLM p ω‖ ≤ M₀ * (|ω| + 1) := by
  rcases exists_norm_beamAlpha_bound p with ⟨ω₂, _, Amax, hAmax, hα_all⟩
  rcases high_freq_trig_hyp_estimates p with ⟨ω₁, _, _, _, C_th, hC_th, C_tn, hC_tn, hest⟩
  rcases exists_beamCoeff_high_freq_bounds p with ⟨ω₃, _, K₂, hK₂, K₃, hK₃, hK⟩
  have hEI : 0 < p.EI := p.EI_pos
  set M₀ : ℝ := p.EI * (2 * Amax ^ 3 * K₂ + 4 * Amax ^ 2 * C_tn * C_th + 2 * Amax * K₃)
  refine ⟨max (max ω₁ ω₂) (max ω₃ 1), by positivity, M₀, by positivity, fun ω hω ↦ ?_⟩
  simp only [max_le_iff] at hω; rcases hω with ⟨⟨hω₁_le, hω₂_le⟩, hω₃_le, h1⟩
  have hω_pos : 0 < |ω| := zero_lt_one.trans_le h1; have hω_ne : ω ≠ 0 := abs_pos.mp hω_pos
  have hα_bd := hα_all ω hω₂_le; rcases hest ω hω₁_le with ⟨hprod2, _, hth, htn⟩
  rcases hK ω hω₃_le with ⟨hC2_bd, hC3_bd⟩; set α := beamAlpha p ω
  rcases cosh_mul_cos_den_bounds hprod2 with ⟨hden_pos, hch, hcs, hden_lo⟩
  have h2C4 : ‖2 * beamCoeff4 p ω - 1‖ ≤ 2 * C_tn * C_th * Real.sqrt |ω| := by
    rw [two_mul_beamCoeff4_sub_one p hω_ne, neg_div, norm_neg, norm_div, norm_mul]
    calc ‖sin α‖ * ‖sinh α‖ / ‖1 + cosh α * cos α‖
        ≤ 2 * (‖sin α‖ * ‖sinh α‖) / ‖cosh α * cos α‖ := (div_le_div_iff₀ (by linarith)
          hden_pos).mpr ((mul_le_mul_of_nonneg_left hden_lo (by positivity)).trans_eq (by ring))
      _ = 2 * (‖tan α‖ * ‖tanh α‖) := by
          rw [tan_eq_sin_div_cos, tanh_eq_sinh_div_cosh, norm_div, norm_div, norm_mul]
          field_simp [hch, norm_ne_zero_iff.mpr hcs]
      _ ≤ 2 * C_tn * C_th * Real.sqrt |ω| := by
          linarith [mul_le_mul htn hth (norm_nonneg _) (by positivity)]
  have h2C1 : ‖2 * beamCoeff1 p ω - 1‖ ≤ 2 * C_tn * C_th * Real.sqrt |ω| := by
    rw [show 2 * beamCoeff1 p ω - 1 = -(2 * beamCoeff4 p ω - 1) by
      rw [two_mul_beamCoeff1_sub_one p hω_ne, two_mul_beamCoeff4_sub_one p hω_ne]; ring, norm_neg]
    exact h2C4
  simp only [rightBeamTransferCLM, hω_ne, ↓reduceIte]; refine (norm_matrix2CLM_le _ _ _ _).trans ?_
  have hsqrt_le : Real.sqrt |ω| ≤ |ω| + 1 := by
    have hsq := sq_nonneg (Real.sqrt |ω| - 1)
    rw [sub_sq, Real.sq_sqrt hω_pos.le] at hsq; linarith [Real.sqrt_nonneg |ω|]
  have hα2_div : ‖α‖ ^ 2 / |ω| ≤ Amax ^ 2 := (div_le_iff₀ hω_pos).mpr (by
    have := pow_le_pow_left₀ (norm_nonneg _) hα_bd 2; rwa [mul_pow, Real.sq_sqrt hω_pos.le] at this)
  have he00 : ‖2 * (p.EI : ℂ) * (α ^ 3 / ((ω : ℂ) * I)) * beamCoeff2 p ω‖ ≤
      p.EI * (2 * Amax ^ 3 * K₂) * (|ω| + 1) := by
    simp only [norm_mul, norm_div, norm_pow, norm_ofNat, Complex.norm_of_nonneg hEI.le, norm_real,
      Real.norm_eq_abs, norm_I, mul_one]
    have hdiv : ‖α‖ ^ 3 / |ω| ≤ Amax ^ 3 * Real.sqrt |ω| := (div_le_iff₀ hω_pos).mpr
      ((pow_le_pow_left₀ (norm_nonneg _) hα_bd 3).trans_eq
        ((pow_three_mul_sqrt hω_pos.le).trans (by ring)))
    have hp := (mul_le_mul hdiv hC2_bd (norm_nonneg _) (by positivity)).trans_eq
      (sqrt_mul_sqrt_eq hω_pos.le)
    exact ((mul_assoc (2 * p.EI) _ _).le.trans (mul_le_mul_of_nonneg_left hp (by positivity))).trans
      ((by ring : 2 * p.EI * (Amax ^ 3 * K₂ * |ω|) = p.EI * (2 * Amax ^ 3 * K₂) * |ω|).le.trans
        (mul_le_mul_of_nonneg_left (by linarith) (by positivity)))
  have he_off : ∀ c : ℂ, ‖c‖ ≤ 2 * C_tn * C_th * Real.sqrt |ω| →
      ‖(p.EI : ℂ) * (α ^ 2 / ((ω : ℂ) * I)) * c‖ ≤
        p.EI * (2 * Amax ^ 2 * C_tn * C_th) * (|ω| + 1) := fun c hc ↦ by
    simp only [norm_mul, norm_div, norm_pow, Complex.norm_of_nonneg hEI.le, norm_real,
      Real.norm_eq_abs, norm_I, mul_one]
    exact ((mul_assoc p.EI _ _).le.trans
      (mul_le_mul_of_nonneg_left (mul_le_mul hα2_div hc (norm_nonneg _) (by positivity))
        hEI.le)).trans ((by ring : p.EI * (Amax ^ 2 * (2 * C_tn * C_th * Real.sqrt |ω|)) =
          p.EI * (2 * Amax ^ 2 * C_tn * C_th) * Real.sqrt |ω|).le.trans
            (mul_le_mul_of_nonneg_left hsqrt_le (by positivity)))
  have he11 : ‖2 * (p.EI : ℂ) * (α / ((ω : ℂ) * I)) * beamCoeff3 p ω‖ ≤
      p.EI * (2 * Amax * K₃) * (|ω| + 1) := by
    simp only [norm_mul, norm_div, norm_ofNat, Complex.norm_of_nonneg hEI.le, norm_real,
      Real.norm_eq_abs, norm_I, mul_one]
    have hp := (mul_le_mul hα_bd hC3_bd (norm_nonneg _) (by positivity)).trans_eq
      (sqrt_mul_sqrt_eq hω_pos.le)
    have hdiv : ‖α‖ / |ω| * ‖beamCoeff3 p ω‖ ≤ Amax * K₃ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hω_pos]; linarith
    exact ((mul_assoc (2 * p.EI) _ _).le.trans
      (mul_le_mul_of_nonneg_left hdiv (by positivity))).trans
        ((by ring : 2 * p.EI * (Amax * K₃) = p.EI * (2 * Amax * K₃) * 1).le.trans
          (mul_le_mul_of_nonneg_left (by linarith) (by positivity)))
  have he01 := he_off _ h2C4
  have he10 : ‖-(p.EI : ℂ) * (α ^ 2 / ((ω : ℂ) * I)) * (2 * beamCoeff1 p ω - 1)‖ ≤
      p.EI * (2 * Amax ^ 2 * C_tn * C_th) * (|ω| + 1) := by simpa [neg_mul] using he_off _ h2C1
  dsimp [M₀]; linarith

/-- High-frequency linear operator-norm bound `‖P_b(iω)‖ ≤ M₀ (|ω| + 1)` on `P_b(iω)`. -/
theorem exists_beamTransferDiagCLM_high_freq_bound (p : SatelliteConstants) :
    ∃ ω₀ > 0, ∃ M₀ > 0, ∀ ω : ℝ, ω₀ ≤ |ω| → ‖beamTransferDiagCLM p ω‖ ≤ M₀ * (|ω| + 1) := by
  rcases exists_rightBeamTransferCLM_high_freq_bound p with ⟨ω₀, hω₀, M₀, hM₀, hbd⟩
  refine ⟨ω₀, hω₀, 2 * M₀, by positivity, fun ω hω ↦ ?_⟩
  rw [← rightBeamTransferCLM_add_parity_eq_beamTransferDiagCLM]
  have hJ : ‖diagComplexControlCLM 1 (-1)‖ ≤ 1 := by
    simpa using norm_diagComplexControlCLM_le 1 (-1)
  have h1 : ‖(diagComplexControlCLM 1 (-1)).comp
      ((rightBeamTransferCLM p ω).comp (diagComplexControlCLM 1 (-1)))‖ ≤
      ‖rightBeamTransferCLM p ω‖ :=
    ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))).trans
      ((mul_le_mul hJ (mul_le_mul_of_nonneg_left hJ (norm_nonneg _)) (by positivity)
        zero_le_one).trans_eq (by ring))
  exact (norm_add_le _ _).trans (by linarith [hbd ω hω])

/-! ### 3. High-Frequency Sensitivity Bounds and Uniform Invertibility -/

/-- First diagonal sensitivity entry `Q_1(ω) = 1 - (4 E I / m) (α(ω)³ / ω²) C_{2,ω}`. -/
def sensitivityQ1 (p : SatelliteConstants) (ω : ℝ) : ℂ :=
  1 - (4 * (p.EI : ℂ) / (p.m : ℂ)) * (beamAlpha p ω ^ 3 / (ω : ℂ) ^ 2) * beamCoeff2 p ω

theorem sensitivityQ1_def (p : SatelliteConstants) (ω : ℝ) :
    sensitivityQ1 p ω =
      1 - (4 * (p.EI : ℂ) / (p.m : ℂ)) * (beamAlpha p ω ^ 3 / (ω : ℂ) ^ 2) * beamCoeff2 p ω := by
  rfl

/-- Second diagonal sensitivity entry `Q_2(ω) = 1 - (4 E I / I_m) (α(ω) / ω²) C_{3,ω}`. -/
def sensitivityQ2 (p : SatelliteConstants) (ω : ℝ) : ℂ :=
  1 - (4 * (p.EI : ℂ) / (p.inertia : ℂ)) * (beamAlpha p ω / (ω : ℂ) ^ 2) * beamCoeff3 p ω

theorem sensitivityQ2_def (p : SatelliteConstants) (ω : ℝ) :
    sensitivityQ2 p ω = 1 -
      (4 * (p.EI : ℂ) / (p.inertia : ℂ)) * (beamAlpha p ω / (ω : ℂ) ^ 2) * beamCoeff3 p ω := by
  rfl

/-- Diagonal representation `I + P_b(iω) P_c(iω) = \mathrm{diag}(Q_1(ω), Q_2(ω))` for `ω ≠ 0`. -/
theorem id_add_beamTransfer_comp_rigidBody_eq_diag (p : SatelliteConstants) {ω : ℝ} (hω : ω ≠ 0) :
    ContinuousLinearMap.id ℂ ComplexControlSpace +
        (beamTransferDiagCLM p ω).comp (rigidBodyTransferCLM p ω) =
      diagComplexControlCLM (sensitivityQ1 p ω) (sensitivityQ2 p ω) := by
  have hωc : (ω : ℂ) ≠ 0 := ofReal_ne_zero.mpr hω
  ext u i; fin_cases i
  · simp [beamTransferDiagCLM_of_ne_zero p hω, sensitivityQ1]
    field_simp [hωc, ofReal_ne_zero.mpr p.m_ne_zero, I_ne_zero]; ring
  · simp [beamTransferDiagCLM_of_ne_zero p hω, sensitivityQ2]
    field_simp [hωc, ofReal_ne_zero.mpr p.inertia_ne_zero, I_ne_zero]; ring

private theorem tendsto_cocompact_zero_of_inv_sqrt_bound {g : ℝ → ℝ} {W C : ℝ} (hW : 0 < W)
    (hC : 0 ≤ C) (h0 : ∀ ω, W ≤ |ω| → 0 ≤ g ω)
    (hbd : ∀ ω, W ≤ |ω| → g ω ≤ C / Real.sqrt |ω|) :
    Filter.Tendsto g (Filter.cocompact ℝ) (nhds 0) := by
  rw [Metric.tendsto_nhds]; intro ε hε; set R : ℝ := max W ((C / ε) ^ 2 + 1)
  filter_upwards [(isCompact_Icc (a := -R) (b := R)).compl_mem_cocompact] with ω hω
  have habs : R < |ω| := by
    rw [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le, not_le] at hω
    rcases hω with hlt | hgt
    · rw [abs_of_neg (hlt.trans_le (neg_nonpos.mpr (le_max_of_le_left hW.le)))]; linarith
    · rw [abs_of_pos ((hW.trans_le (le_max_left _ _)).trans hgt)]; exact hgt
  have hW_le : W ≤ |ω| := (le_max_left _ _).trans habs.le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (h0 ω hW_le)]
  have hlt_sqrt : C / ε < Real.sqrt |ω| := (Real.sqrt_sq (div_nonneg hC hε.le)).symm.trans_lt
    (Real.sqrt_lt_sqrt (sq_nonneg _)
      (lt_of_lt_of_le (by linarith [le_max_right W ((C / ε) ^ 2 + 1)]) habs.le))
  exact (hbd ω hW_le).trans_lt ((div_lt_iff₀ (Real.sqrt_pos.mpr (hW.trans_le hW_le))).mpr
    (by have := (div_lt_iff₀ hε).mp hlt_sqrt; linarith))

private theorem exists_sensitivityQ2_sub_one_bound (p : SatelliteConstants) :
    ∃ ω₀ > 0, ∃ C > 0, ∀ ω : ℝ, ω₀ ≤ |ω| → ‖sensitivityQ2 p ω - 1‖ ≤ C / Real.sqrt |ω| := by
  rcases exists_norm_beamAlpha_bound p with ⟨ω₁, _, Amax, hAmax, hα⟩
  rcases exists_beamCoeff_high_freq_bounds p with ⟨ω₂, _, _, _, K₃, hK₃, hK⟩
  have hEI : 0 < p.EI := p.EI_pos; have hIm : 0 < p.inertia := p.inertia_pos
  set C : ℝ := 4 * p.EI / p.inertia * Amax * K₃
  refine ⟨max (max ω₁ ω₂) 1, by positivity, C, by positivity, fun ω hω ↦ ?_⟩
  simp only [max_le_iff] at hω; rcases hω with ⟨⟨hω₁_le, hω₂_le⟩, h1⟩
  have hω_pos : 0 < |ω| := zero_lt_one.trans_le h1
  rw [show sensitivityQ2 p ω - 1 =
    -(4 * (p.EI : ℂ) / (p.inertia : ℂ) * (beamAlpha p ω / (ω : ℂ) ^ 2) * beamCoeff3 p ω) by
      dsimp [sensitivityQ2]; ring, norm_neg]
  simp only [norm_mul, norm_div, norm_pow, norm_ofNat, Complex.norm_of_nonneg hEI.le,
    Complex.norm_of_nonneg hIm.le, norm_real, Real.norm_eq_abs]
  have hp := (mul_le_mul (hα ω hω₁_le) (hK ω hω₂_le).2 (norm_nonneg _) (by positivity)).trans_eq
    (sqrt_mul_sqrt_eq hω_pos.le)
  have hsqrt_le : Real.sqrt |ω| ≤ |ω| := by
    have := mul_le_mul_of_nonneg_left (Real.one_le_sqrt.mpr h1) (Real.sqrt_nonneg |ω|)
    rwa [mul_one, Real.mul_self_sqrt hω_pos.le] at this
  have hdiv : ‖beamAlpha p ω‖ / |ω| ^ 2 * ‖beamCoeff3 p ω‖ ≤ Amax * K₃ / Real.sqrt |ω| :=
    (div_mul_eq_mul_div _ _ _).le.trans (((div_le_div_of_nonneg_right hp (sq_nonneg _)).trans_eq
      (by rw [sq]; field_simp [hω_pos.ne'])).trans
        (div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr hω_pos) hsqrt_le))
  exact ((mul_assoc (4 * p.EI / p.inertia) _ _).le.trans
    (mul_le_mul_of_nonneg_left hdiv (by positivity))).trans_eq (by dsimp [C]; ring)

/-- Asymptotic convergence `‖Q_2(ω) - 1‖ → 0` as `|ω| → ∞`. -/
theorem tendsto_sensitivityQ2 (p : SatelliteConstants) :
    Filter.Tendsto (fun ω : ℝ ↦ ‖sensitivityQ2 p ω - 1‖) (Filter.cocompact ℝ) (nhds 0) := by
  rcases exists_sensitivityQ2_sub_one_bound p with ⟨ω₀, hω₀, C, hC, hbd⟩
  exact tendsto_cocompact_zero_of_inv_sqrt_bound hω₀ hC.le (fun _ _ ↦ norm_nonneg _) hbd

/-- High-frequency uniform lower bound `1 / 2 ≤ ‖Q_2(ω)‖` for sufficiently large `|ω|`. -/
theorem exists_sensitivityQ2_lower_bound (p : SatelliteConstants) :
    ∃ ω₀ > 0, ∀ ω : ℝ, ω₀ ≤ |ω| → (1 / 2 : ℝ) ≤ ‖sensitivityQ2 p ω‖ := by
  rcases exists_sensitivityQ2_sub_one_bound p with ⟨W, hW, C, hC, hbd⟩
  refine ⟨max W ((2 * C) ^ 2 + 1), by positivity, fun ω hω ↦ ?_⟩
  rcases max_le_iff.mp hω with ⟨hW_le, hsq⟩
  have hsqrt := Real.le_sqrt_of_sq_le (by linarith : (2 * C) ^ 2 ≤ |ω|)
  have hle : ‖sensitivityQ2 p ω - 1‖ ≤ 1 / 2 := (hbd ω hW_le).trans
    ((div_le_iff₀ (Real.sqrt_pos.mpr (hW.trans_le hW_le))).mpr (by linarith))
  have htri := norm_sub_norm_le (1 : ℂ) (1 - sensitivityQ2 p ω)
  rw [sub_sub_cancel, norm_one, norm_sub_rev] at htri; linarith

/-- Auxiliary coefficient `f(ω) = 2 E I α(ω)³ / (m ω²)` in the asymptotic approximation of `Q_1`. -/
def sensitivityF (p : SatelliteConstants) (ω : ℝ) : ℂ :=
  (2 * (p.EI : ℂ)) * beamAlpha p ω ^ 3 / ((p.m : ℂ) * (ω : ℂ) ^ 2)

theorem sensitivityF_def (p : SatelliteConstants) (ω : ℝ) :
    sensitivityF p ω = (2 * (p.EI : ℂ)) * beamAlpha p ω ^ 3 / ((p.m : ℂ) * (ω : ℂ) ^ 2) := by rfl

/-- Asymptotic surrogate `\tilde{Q}_1(ω) = 1 + f(ω) \tan α(ω)` for `Q_1(ω)`. -/
def sensitivityQ1Tilde (p : SatelliteConstants) (ω : ℝ) : ℂ :=
  1 + sensitivityF p ω * tan (beamAlpha p ω)

theorem sensitivityQ1Tilde_def (p : SatelliteConstants) (ω : ℝ) :
    sensitivityQ1Tilde p ω = 1 + sensitivityF p ω * tan (beamAlpha p ω) := by rfl

private theorem exists_sensitivityQ1_sub_tilde_bound (p : SatelliteConstants) :
    ∃ ω₀ > 0, ∃ C > 0, ∀ ω : ℝ, ω₀ ≤ |ω| →
      ‖sensitivityQ1 p ω - sensitivityQ1Tilde p ω‖ ≤ C / Real.sqrt |ω| := by
  rcases exists_norm_beamAlpha_bound p with ⟨ω₂, _, Amax, hAmax, hα_all⟩
  rcases high_freq_trig_hyp_estimates p with ⟨ω₁, _, c_den, hc_den, C_th, hC_th, C_tn, hC_tn, hest⟩
  have hEI : 0 < p.EI := p.EI_pos; have hm : 0 < p.m := p.m_pos
  set CF : ℝ := 2 * p.EI / p.m * Amax ^ 3; set CB : ℝ := C_tn / c_den + 2 * C_th
  refine ⟨max (max ω₁ ω₂) 1, by positivity, CF * CB, by positivity, fun ω hω ↦ ?_⟩
  simp only [max_le_iff] at hω; rcases hω with ⟨⟨hω₁_le, hω₂_le⟩, h1⟩
  have hω_pos : 0 < |ω| := zero_lt_one.trans_le h1; have hω_ne : ω ≠ 0 := abs_pos.mp hω_pos
  have hα_bd := hα_all ω hω₂_le; rcases hest ω hω₁_le with ⟨hprod2, hden_abs, hth, htn⟩
  set α := beamAlpha p ω
  rcases cosh_mul_cos_den_bounds hprod2 with ⟨hden_pos, hch_ne, hcs_ne, hden_lo⟩
  have hden_ne := one_add_cosh_mul_cos_beamAlpha_ne_zero p hω_ne
  have hden_ne' : 1 + cos α * cosh α ≠ 0 := mul_comm (cos α) (cosh α) ▸ hden_ne
  have halg : sensitivityQ1 p ω - sensitivityQ1Tilde p ω = -sensitivityF p ω *
      (tan α / (1 + cosh α * cos α) - (cos α * sinh α) / (1 + cosh α * cos α)) := by
    rw [sensitivityQ1, sensitivityQ1Tilde, sensitivityF, beamCoeff2_eq p hω_ne, tan_eq_sin_div_cos]
    dsimp only [α] at hcs_ne hden_ne hden_ne' ⊢
    field_simp [ofReal_ne_zero.mpr p.m_ne_zero, ofReal_ne_zero.mpr hω_ne, hcs_ne, hden_ne, hden_ne']
    ring
  have hF_bd : ‖sensitivityF p ω‖ ≤ CF / Real.sqrt |ω| := by
    simp only [sensitivityF, norm_div, norm_mul, norm_pow, norm_ofNat,
      Complex.norm_of_nonneg hEI.le, Complex.norm_of_nonneg hm.le, norm_real, Real.norm_eq_abs]
    have hcube : ‖α‖ ^ 3 ≤ Amax ^ 3 * (|ω| * Real.sqrt |ω|) :=
      (pow_le_pow_left₀ (norm_nonneg _) hα_bd 3).trans_eq (pow_three_mul_sqrt hω_pos.le)
    have hsqrt_pos : 0 < Real.sqrt |ω| := Real.sqrt_pos.mpr hω_pos
    rw [div_le_div_iff₀ (by positivity) hsqrt_pos]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcube (by positivity))
      hsqrt_pos.le).trans_eq ?_
    dsimp [CF]; rw [show |ω| ^ 2 = |ω| * (Real.sqrt |ω| * Real.sqrt |ω|) by
      rw [Real.mul_self_sqrt hω_pos.le, sq]]; field_simp [hm.ne']
  have hsqrt_le : Real.sqrt |ω| ≤ |ω| := by
    have := mul_le_mul_of_nonneg_left (Real.one_le_sqrt.mpr h1) (Real.sqrt_nonneg |ω|)
    rwa [mul_one, Real.mul_self_sqrt hω_pos.le] at this
  have hterm1 : ‖tan α / (1 + cosh α * cos α)‖ ≤ C_tn / c_den := by
    rw [norm_div]; exact ((div_le_div₀ (by positivity) htn (by positivity) hden_abs).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt_le hC_tn.le)
        (by positivity))).trans_eq (mul_div_mul_right C_tn c_den hω_pos.ne')
  have hterm2 : ‖(cos α * sinh α) / (1 + cosh α * cos α)‖ ≤ 2 * C_th := by
    rw [norm_div]
    calc ‖cos α * sinh α‖ / ‖1 + cosh α * cos α‖
        ≤ 2 * ‖cos α * sinh α‖ / ‖cosh α * cos α‖ := (div_le_div_iff₀ (by linarith) hden_pos).mpr
          ((mul_le_mul_of_nonneg_left hden_lo (norm_nonneg _)).trans_eq (by ring))
      _ = 2 * ‖tanh α‖ := by
          rw [tanh_eq_sinh_div_cosh, norm_div, norm_mul, norm_mul]
          field_simp [hch_ne, norm_ne_zero_iff.mpr hcs_ne]
      _ ≤ 2 * C_th := by linarith
  rw [halg, norm_mul, norm_neg]
  exact (mul_le_mul hF_bd ((norm_sub_le _ _).trans (by dsimp [CB]; linarith)) (norm_nonneg _)
    (by positivity)).trans_eq (div_mul_eq_mul_div _ _ _)

/-- Asymptotic convergence `‖Q_1(ω) - \tilde{Q}_1(ω)‖ → 0` as `|ω| → ∞`. -/
theorem tendsto_sensitivityQ1_sub_tilde (p : SatelliteConstants) :
    Filter.Tendsto (fun ω : ℝ ↦ ‖sensitivityQ1 p ω - sensitivityQ1Tilde p ω‖)
      (Filter.cocompact ℝ) (nhds 0) := by
  rcases exists_sensitivityQ1_sub_tilde_bound p with ⟨ω₀, hω₀, C, hC, hbd⟩
  exact tendsto_cocompact_zero_of_inv_sqrt_bound hω₀ hC.le (fun _ _ ↦ norm_nonneg _) hbd

private theorem complex_tan_re_im (z : ℂ) :
    (tan z).re = Real.sin z.re * Real.cos z.re / (Real.cos z.re ^ 2 + Real.sinh z.im ^ 2) ∧
      (tan z).im = Real.sinh z.im * Real.cosh z.im / (Real.cos z.re ^ 2 + Real.sinh z.im ^ 2) := by
  have hs : sin z =
      (Real.sin z.re * Real.cosh z.im : ℝ) + (Real.cos z.re * Real.sinh z.im : ℝ) * I := by
    rw [sin_eq, ← ofReal_sin, ← ofReal_cos, ← ofReal_sinh, ← ofReal_cosh, ← ofReal_mul,
      ← ofReal_mul]
  have hc : cos z =
      (Real.cos z.re * Real.cosh z.im : ℝ) + (-Real.sin z.re * Real.sinh z.im : ℝ) * I := by
    rw [cos_eq, ← ofReal_sin, ← ofReal_cos, ← ofReal_sinh, ← ofReal_cosh]; push_cast; ring
  rw [tan_eq_sin_div_cos, div_re, div_im, normSq_complex_cos, hs, hc]
  simp only [add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im, mul_zero, mul_one,
    sub_zero, add_zero, zero_add]
  exact ⟨by rw [← add_div]; congr 1; linear_combination Real.sin z.re * Real.cos z.re *
      Real.cosh_sq_sub_sinh_sq z.im,
    by rw [← sub_div]; congr 1; linear_combination Real.sinh z.im * Real.cosh z.im *
      Real.sin_sq_add_cos_sq z.re⟩

private theorem abs_sinh_le_cosh_one_mul {y : ℝ} (hy : |y| ≤ 1) :
    |Real.sinh y| ≤ Real.cosh 1 * |y| := by
  have hm : MonotoneOn (fun t : ℝ ↦ Real.cosh 1 * t - Real.sinh t) (Set.Icc 0 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 1) (by fun_prop) (by fun_prop) fun u hu ↦ by
      have hu' : u ∈ Set.Ioo (0 : ℝ) 1 := by rwa [interior_Icc] at hu
      have hd : HasDerivAt (fun s : ℝ ↦ Real.cosh 1 * s - Real.sinh s)
          (Real.cosh 1 - Real.cosh u) u := by
        convert ((hasDerivAt_id' u).const_mul (Real.cosh 1)).sub (Real.hasDerivAt_sinh u) using 1
        ring
      rw [hd.deriv]; linarith [Real.cosh_le_cosh.mpr
        (show |u| ≤ |1| by rw [abs_of_pos hu'.1, abs_one]; exact hu'.2.le)]
  have h := hm ⟨le_rfl, zero_le_one⟩ ⟨abs_nonneg y, hy⟩ (abs_nonneg y)
  rw [Real.abs_sinh]; simp only [mul_zero, Real.sinh_zero, sub_self] at h; linarith

/-- High-frequency uniform lower bound on `‖\tilde{Q}_1(ω)‖` via `|\cos(\mathrm{Re}\,α)|` cases. -/
theorem exists_sensitivityQ1Tilde_lower_bound (p : SatelliteConstants) :
    ∃ ω₁ > 0, ∃ c' > 0, ∀ ω : ℝ, ω₁ ≤ |ω| → c' ≤ ‖sensitivityQ1Tilde p ω‖ := by
  rcases exists_beamAlpha_re_im_bounds p with ⟨ω₂, hω₂, M₁, hM₁, M₂, hM₂, M₃, hM₃, M₄, hM₄, hbd⟩
  have hEI : 0 < p.EI := p.EI_pos; have hm : 0 < p.m := p.m_pos
  have hch1 : 0 < Real.cosh 1 := Real.cosh_pos 1
  set c_fre : ℝ := (p.EI / p.m) * M₁ ^ 3; have hc_fre : 0 < c_fre := by positivity
  set C_fre : ℝ := (2 * p.EI / p.m) * M₂ ^ 3; have hC_fre : 0 < C_fre := by positivity
  set C_fim : ℝ := (8 * p.EI / p.m) * M₂ ^ 2 * M₄; have hC_fim : 0 < C_fim := by positivity
  set C₁ : ℝ := C_fim * Real.cosh 1 ^ 2 * M₄; have hC₁ : 0 < C₁ := by positivity
  set W₁ : ℝ := max (max ω₂ 1) (max (M₄ ^ 2) (6 * M₄ ^ 2 / M₁ ^ 2))
  set W₂ : ℝ := max ((2 * C_fim / (c_fre * M₃)) ^ 2)
    (max ((2 * (C_fre + C₁) / M₃ ^ 2) ^ 2) ((C₁ / C_fre) ^ 2))
  set c' : ℝ := min (1 / 2) ((c_fre * M₃) / (32 * C_fre ^ 2))
  refine ⟨max W₁ W₂, by positivity, c', by positivity, fun ω hω ↦ ?_⟩
  simp only [W₁, W₂, max_le_iff] at hω
  rcases hω with ⟨⟨⟨hω₂_le, h1_le⟩, hM₄_sq, h6M₄⟩, hW₂a, hW₂b, hW₂c⟩
  have hω_pos : 0 < |ω| := zero_lt_one.trans_le h1_le
  have hsqrt_pos : 0 < Real.sqrt |ω| := Real.sqrt_pos.mpr hω_pos
  have hsqrt_le_abs : Real.sqrt |ω| ≤ |ω| := by
    have := mul_le_mul_of_nonneg_left (Real.one_le_sqrt.mpr h1_le) hsqrt_pos.le
    rwa [mul_one, Real.mul_self_sqrt hω_pos.le] at this
  have hω2_eq : |ω| ^ 2 = |ω| * (Real.sqrt |ω| * Real.sqrt |ω|) := by
    rw [Real.mul_self_sqrt hω_pos.le, sq]
  rcases hbd ω hω₂_le with ⟨⟨hx_lo, hx_hi⟩, ⟨hy_lo, hy_hi⟩⟩
  set α := beamAlpha p ω; set x := α.re; set y := α.im
  have hx_pos : 0 < x := lt_of_lt_of_le (by positivity) hx_lo
  have hy_le_one : |y| ≤ 1 :=
    hy_hi.trans ((div_le_one hsqrt_pos).mpr (Real.le_sqrt_of_sq_le hM₄_sq))
  have hch_lo : 1 ≤ Real.cosh y := Real.one_le_cosh y
  have hch_hi : Real.cosh y ≤ Real.cosh 1 := Real.cosh_le_cosh.mpr (by simpa using hy_le_one)
  have hsh_lo : M₃ / Real.sqrt |ω| ≤ |Real.sinh y| :=
    Real.abs_sinh y ▸ hy_lo.trans (self_le_sinh (abs_nonneg y))
  have hsh_hi : |Real.sinh y| ≤ Real.cosh 1 * M₄ / Real.sqrt |ω| :=
    (abs_sinh_le_cosh_one_mul hy_le_one).trans
      ((mul_le_mul_of_nonneg_left hy_hi hch1.le).trans_eq (mul_div_assoc' _ _ _))
  set f := sensitivityF p ω
  have hf_eq : f = ((2 * p.EI / (p.m * |ω| ^ 2) : ℝ) : ℂ) * α ^ 3 := by
    rw [show f = sensitivityF p ω from rfl, sensitivityF, ← ofReal_pow, ← sq_abs ω]; push_cast; ring
  have hcube : (α ^ 3).re = x * (x ^ 2 - 3 * y ^ 2) ∧ (α ^ 3).im = y * (3 * x ^ 2 - y ^ 2) := by
    rw [show α ^ 3 = α * (α * α) by ring]; simp only [mul_re, mul_im, x, y]
    exact ⟨by ring, by ring⟩
  have hx2_lo : M₁ ^ 2 * |ω| ≤ x ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hx_lo 2; rwa [mul_pow, Real.sq_sqrt hω_pos.le] at this
  have hx2_hi : x ^ 2 ≤ M₂ ^ 2 * |ω| := by
    have := pow_le_pow_left₀ hx_pos.le hx_hi 2; rwa [mul_pow, Real.sq_sqrt hω_pos.le] at this
  have hy2_hi : y ^ 2 ≤ M₄ ^ 2 / |ω| := by
    rw [← sq_abs y]; have := pow_le_pow_left₀ (abs_nonneg y) hy_hi 2
    rwa [div_pow, Real.sq_sqrt hω_pos.le] at this
  have h3y2_le : 3 * y ^ 2 ≤ M₁ ^ 2 * |ω| / 2 := by
    have h2 : 6 * M₄ ^ 2 ≤ |ω| * M₁ ^ 2 := (div_le_iff₀ (sq_pos_of_pos hM₁)).mp h6M₄
    have h3 : |ω| * M₁ ^ 2 ≤ M₁ ^ 2 * |ω| ^ 2 := by
      rw [mul_comm |ω|, sq |ω|, ← mul_assoc]; exact le_mul_of_one_le_right (by positivity) h1_le
    have h4 : 3 * (M₄ ^ 2 / |ω|) ≤ M₁ ^ 2 * |ω| / 2 := by
      rw [mul_div_assoc', div_le_div_iff₀ hω_pos (by norm_num : (0 : ℝ) < 2)]; linarith
    linarith
  have hfre_lo : c_fre / Real.sqrt |ω| ≤ f.re := by
    rw [hf_eq, re_ofReal_mul, hcube.1]
    have hp := mul_le_mul hx_lo (by linarith : M₁ ^ 2 * |ω| / 2 ≤ x ^ 2 - 3 * y ^ 2)
      (by positivity) hx_pos.le
    refine (le_of_eq ?_).trans (mul_le_mul_of_nonneg_left hp (by positivity))
    dsimp [c_fre]; rw [hω2_eq]; field_simp [hm.ne', hω_pos.ne', hsqrt_pos.ne']
  have hfre_hi : f.re ≤ C_fre / Real.sqrt |ω| := by
    rw [hf_eq, re_ofReal_mul, hcube.1]
    have hp := mul_le_mul hx_hi (by linarith [sq_nonneg y] : x ^ 2 - 3 * y ^ 2 ≤ M₂ ^ 2 * |ω|)
      (le_trans (by positivity : 0 ≤ M₁ ^ 2 * |ω| / 2) (by linarith)) (by positivity)
    refine (mul_le_mul_of_nonneg_left hp (by positivity)).trans_eq ?_
    dsimp [C_fre]; rw [hω2_eq]; field_simp [hm.ne', hω_pos.ne', hsqrt_pos.ne']
  have hfim_hi : |f.im| ≤ C_fim / (|ω| * Real.sqrt |ω|) := by
    rw [hf_eq, im_ofReal_mul, hcube.2, abs_mul, abs_mul,
      abs_of_pos (by positivity : 0 < 2 * p.EI / (p.m * |ω| ^ 2))]
    have hp := mul_le_mul hy_hi (abs_le.mpr ⟨by linarith [sq_nonneg x],
      by linarith [sq_nonneg y]⟩ : |3 * x ^ 2 - y ^ 2| ≤ 4 * M₂ ^ 2 * |ω|)
      (abs_nonneg _) (by positivity)
    refine (mul_le_mul_of_nonneg_left hp (by positivity)).trans_eq ?_
    dsimp [C_fim]; field_simp [hm.ne', hω_pos.ne', hsqrt_pos.ne']; norm_num
  set D : ℝ := Real.cos x ^ 2 + Real.sinh y ^ 2
  have hD_lo_sh : M₃ ^ 2 / |ω| ≤ D := by
    have := pow_le_pow_left₀ (by positivity) hsh_lo 2
    rw [div_pow, Real.sq_sqrt hω_pos.le, sq_abs] at this; linarith [sq_nonneg (Real.cos x)]
  have hD_pos : 0 < D := lt_of_lt_of_le (by positivity) hD_lo_sh
  rcases complex_tan_re_im α with ⟨htan_re, htan_im⟩
  have hQ_re : (sensitivityQ1Tilde p ω).re - 1 =
      (f.re * Real.sin x * Real.cos x - f.im * Real.sinh y * Real.cosh y) / D := by
    simp only [sensitivityQ1Tilde, add_re, one_re, mul_re]; rw [htan_re, htan_im]
    dsimp only [f, x, y, D]; ring
  have hQ_im : (sensitivityQ1Tilde p ω).im =
      (f.re * Real.sinh y * Real.cosh y + f.im * Real.sin x * Real.cos x) / D := by
    simp only [sensitivityQ1Tilde, add_im, one_im, zero_add, mul_im]; rw [htan_re, htan_im]
    dsimp only [f, x, y, D]; ring
  have hfre_pos : 0 < f.re := lt_of_lt_of_le (by positivity) hfre_lo
  have him_lb : (c_fre * M₃ / 2 / |ω|) / D ≤ |(sensitivityQ1Tilde p ω).im| := by
    rw [hQ_im, abs_div, abs_of_pos hD_pos]; refine div_le_div_of_nonneg_right ?_ hD_pos.le
    have hmain : c_fre * M₃ / |ω| ≤ |f.re * Real.sinh y * Real.cosh y| := by
      rw [abs_mul, abs_mul, abs_of_pos hfre_pos, abs_of_pos (zero_lt_one.trans_le hch_lo)]
      have hp1 := mul_le_mul hfre_lo hsh_lo (by positivity) hfre_pos.le
      rw [div_mul_div_comm, Real.mul_self_sqrt hω_pos.le] at hp1
      exact hp1.trans (le_mul_of_one_le_right (by positivity) hch_lo)
    have herr : |f.im * Real.sin x * Real.cos x| ≤ c_fre * M₃ / 2 / |ω| := by
      have hsc : |Real.sin x * Real.cos x| ≤ 1 := abs_mul (Real.sin x) (Real.cos x) ▸
        (mul_le_mul (Real.abs_sin_le_one x) (Real.abs_cos_le_one x) (abs_nonneg _)
          zero_le_one).trans_eq (mul_one 1)
      have h1 : |f.im * Real.sin x * Real.cos x| ≤ C_fim / (|ω| * Real.sqrt |ω|) := by
        rw [mul_assoc, abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) hsc).trans hfim_hi
      have hlin : C_fim ≤ (c_fre * M₃ / 2) * Real.sqrt |ω| := by
        have := (div_le_iff₀ (by positivity : 0 < c_fre * M₃)).mp (Real.le_sqrt_of_sq_le hW₂a)
        linarith
      exact (h1.trans (div_le_div_of_nonneg_right hlin (by positivity))).trans_eq
        (mul_div_mul_right _ _ hsqrt_pos.ne')
    have htri := abs_sub_abs_le_abs_sub (f.re * Real.sinh y * Real.cosh y)
      (-(f.im * Real.sin x * Real.cos x))
    rw [sub_neg_eq_add, abs_neg] at htri
    rw [show c_fre * M₃ / 2 / |ω| = (c_fre * M₃ / |ω|) / 2 by ring] at herr ⊢; linarith
  have hnum_re : |f.re * Real.sin x * Real.cos x - f.im * Real.sinh y * Real.cosh y| ≤
      C_fre * |Real.cos x| / Real.sqrt |ω| + C₁ / |ω| ^ 2 := by
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_mul, abs_of_pos hfre_pos]
      exact (mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right hfre_pos.le
        (Real.abs_sin_le_one x)).trans hfre_hi) (abs_nonneg _)).trans_eq (div_mul_eq_mul_div _ _ _)
    · rw [abs_mul, abs_mul, abs_of_pos (zero_lt_one.trans_le hch_lo)]
      refine (mul_le_mul (mul_le_mul hfim_hi hsh_hi (abs_nonneg _) (by positivity)) hch_hi
        (by positivity) (by positivity)).trans_eq ?_
      dsimp [C₁]; rw [div_mul_div_comm, mul_assoc |ω|, Real.mul_self_sqrt hω_pos.le]; ring
  have hnorm_ge_re : (1 / 2 : ℝ) ≥ |(sensitivityQ1Tilde p ω).re - 1| →
      c' ≤ ‖sensitivityQ1Tilde p ω‖ := fun hre_le ↦ by
    rcases abs_le.mp hre_le with ⟨hlo, _⟩
    exact (min_le_left _ _).trans (((by linarith : (1 / 2 : ℝ) ≤ _).trans (le_abs_self _)).trans
      (abs_re_le_norm _))
  by_cases hcase : |Real.cos x| ≤ 1 / |ω|
  · refine hnorm_ge_re ?_; rw [hQ_re, abs_div, abs_of_pos hD_pos]
    have hn1 : C_fre * |Real.cos x| / Real.sqrt |ω| + C₁ / |ω| ^ 2 ≤
        (C_fre + C₁) / (|ω| * Real.sqrt |ω|) := by
      have ha : C_fre * |Real.cos x| / Real.sqrt |ω| ≤ C_fre / (|ω| * Real.sqrt |ω|) := by
        have := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcase hC_fre.le) hsqrt_pos.le
        rwa [mul_one_div, div_div] at this
      have hb : C₁ / |ω| ^ 2 ≤ C₁ / (|ω| * Real.sqrt |ω|) := sq |ω| ▸
        div_le_div_of_nonneg_left hC₁.le (by positivity)
          (mul_le_mul_of_nonneg_left hsqrt_le_abs hω_pos.le)
      linarith [add_div C_fre C₁ (|ω| * Real.sqrt |ω|)]
    have hq : ((C_fre + C₁) / (|ω| * Real.sqrt |ω|)) / (M₃ ^ 2 / |ω|) ≤ 1 / 2 := by
      have hsqrtW := Real.le_sqrt_of_sq_le hW₂b
      rw [show ((C_fre + C₁) / (|ω| * Real.sqrt |ω|)) / (M₃ ^ 2 / |ω|) =
        ((C_fre + C₁) / M₃ ^ 2) / Real.sqrt |ω| by field_simp [hω_pos.ne', hsqrt_pos.ne', hM₃.ne'],
        div_le_iff₀ hsqrt_pos]
      linarith [show 2 * (C_fre + C₁) / M₃ ^ 2 = 2 * ((C_fre + C₁) / M₃ ^ 2) by ring]
    exact (div_le_div₀ (by positivity) (hnum_re.trans hn1) (by positivity) hD_lo_sh).trans hq
  · push Not at hcase
    by_cases hre_half : |(sensitivityQ1Tilde p ω).re - 1| ≤ 1 / 2
    · exact hnorm_ge_re hre_half
    · push Not at hre_half
      have hcos_pos : 0 < |Real.cos x| := lt_trans (by positivity) hcase
      have hC1_le : C₁ / |ω| ^ 2 ≤ C_fre * |Real.cos x| / Real.sqrt |ω| := by
        have hC1_le_fre : C₁ / Real.sqrt |ω| ≤ C_fre := (div_le_iff₀ hsqrt_pos).mpr
          (by have := (div_le_iff₀ hC_fre).mp (Real.le_sqrt_of_sq_le hW₂c); linarith)
        have h1 : 1 / |ω| ^ 2 ≤ |Real.cos x| / |ω| := by
          rw [sq, ← div_div]; exact div_le_div_of_nonneg_right hcase.le hω_pos.le
        calc C₁ / |ω| ^ 2 = C₁ * (1 / |ω| ^ 2) := by ring
          _ ≤ C₁ * (|Real.cos x| / |ω|) := mul_le_mul_of_nonneg_left h1 hC₁.le
          _ = (C₁ / Real.sqrt |ω|) * (|Real.cos x| / Real.sqrt |ω|) := by
              rw [div_mul_div_comm, Real.mul_self_sqrt hω_pos.le]; ring
          _ ≤ C_fre * |Real.cos x| / Real.sqrt |ω| :=
              (mul_le_mul_of_nonneg_right hC1_le_fre (by positivity)).trans_eq (by ring)
      have hre_ub : |(sensitivityQ1Tilde p ω).re - 1| ≤
          (2 * C_fre * |Real.cos x| / Real.sqrt |ω|) / D := by
        rw [hQ_re, abs_div, abs_of_pos hD_pos]; refine div_le_div_of_nonneg_right ?_ hD_pos.le
        linarith [show 2 * C_fre * |Real.cos x| / Real.sqrt |ω| =
          2 * (C_fre * |Real.cos x| / Real.sqrt |ω|) by ring]
      have hD_lt1 : D < 4 * C_fre * |Real.cos x| / Real.sqrt |ω| := by
        have := (lt_div_iff₀ hD_pos).mp (hre_half.trans_le hre_ub)
        linarith [show 4 * C_fre * |Real.cos x| / Real.sqrt |ω| =
          2 * (2 * C_fre * |Real.cos x| / Real.sqrt |ω|) by ring]
      have hcos_lt : |Real.cos x| < 4 * C_fre / Real.sqrt |ω| := by
        have hcs2 : |Real.cos x| ^ 2 ≤ D := by rw [sq_abs]; linarith [sq_nonneg (Real.sinh y)]
        exact lt_of_mul_lt_mul_left
          ((sq |Real.cos x| ▸ hcs2.trans_lt hD_lt1).trans_eq (by ring)) hcos_pos.le
      have hD_lt2 : D < 16 * C_fre ^ 2 / |ω| :=
        (hD_lt1.trans (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hcos_lt (by positivity))
          hsqrt_pos)).trans_eq (by rw [mul_div_assoc', div_div, Real.mul_self_sqrt hω_pos.le]; ring)
      have him_const : (c_fre * M₃) / (32 * C_fre ^ 2) ≤ |(sensitivityQ1Tilde p ω).im| := by
        refine le_trans ?_ him_lb
        rw [← show (c_fre * M₃ / 2 / |ω|) / (16 * C_fre ^ 2 / |ω|) =
          (c_fre * M₃) / (32 * C_fre ^ 2) by field_simp [hω_pos.ne', hC_fre.ne']; ring]
        exact div_le_div_of_nonneg_left (by positivity) hD_pos hD_lt2.le
      exact (min_le_right _ _).trans (him_const.trans (abs_im_le_norm _))

/-- High-frequency uniform lower bound `c₂ ≤ ‖Q_1(ω)‖` for all sufficiently large `|ω|`. -/
theorem exists_sensitivityQ1_lower_bound (p : SatelliteConstants) :
    ∃ ω₀ > 0, ∃ c₂ > 0, ∀ ω : ℝ, ω₀ ≤ |ω| → c₂ ≤ ‖sensitivityQ1 p ω‖ := by
  rcases exists_sensitivityQ1Tilde_lower_bound p with ⟨ω₁, hω₁, c', hc', htilde⟩
  rcases exists_sensitivityQ1_sub_tilde_bound p with ⟨ω₂, hω₂, C, hC, hdiff⟩
  refine ⟨max (max ω₁ ω₂) ((2 * C / c') ^ 2 + 1), by positivity, c' / 2, by positivity,
    fun ω hω ↦ ?_⟩
  simp only [max_le_iff] at hω; rcases hω with ⟨⟨hω₁_le, hω₂_le⟩, hsq⟩
  have hsqrt_pos : 0 < Real.sqrt |ω| := Real.sqrt_pos.mpr (hω₁.trans_le hω₁_le)
  have hsqrt := Real.le_sqrt_of_sq_le (by linarith : (2 * C / c') ^ 2 ≤ |ω|)
  have hd_le : ‖sensitivityQ1 p ω - sensitivityQ1Tilde p ω‖ ≤ c' / 2 := (hdiff ω hω₂_le).trans
    ((div_le_iff₀ hsqrt_pos).mpr (by have := (div_le_iff₀ hc').mp hsqrt; linarith))
  have htri :=
    norm_sub_norm_le (sensitivityQ1Tilde p ω) (sensitivityQ1Tilde p ω - sensitivityQ1 p ω)
  rw [sub_sub_cancel, norm_sub_rev] at htri; linarith [htilde ω hω₁_le]

/-- Uniform high-frequency invertibility and norm bound for `\mathrm{diag}(Q_1(ω), Q_2(ω))`. -/
theorem exists_sensitivityDiag_inv_bound (p : SatelliteConstants) :
    ∃ ω₀ > 0, ∃ M_tilde > 0, ∀ ω : ℝ, ω₀ ≤ |ω| →
      (diagComplexControlCLM (sensitivityQ1 p ω) (sensitivityQ2 p ω)).comp
          (diagComplexControlCLM (sensitivityQ1 p ω)⁻¹ (sensitivityQ2 p ω)⁻¹) =
        ContinuousLinearMap.id ℂ ComplexControlSpace ∧
      (diagComplexControlCLM (sensitivityQ1 p ω)⁻¹ (sensitivityQ2 p ω)⁻¹).comp
          (diagComplexControlCLM (sensitivityQ1 p ω) (sensitivityQ2 p ω)) =
        ContinuousLinearMap.id ℂ ComplexControlSpace ∧
      ‖diagComplexControlCLM (sensitivityQ1 p ω)⁻¹ (sensitivityQ2 p ω)⁻¹‖ ≤ M_tilde := by
  rcases exists_sensitivityQ1_lower_bound p with ⟨ω₁, hω₁, c₂, hc₂, hQ1⟩
  rcases exists_sensitivityQ2_lower_bound p with ⟨ω₂, hω₂, hQ2⟩
  refine ⟨max ω₁ ω₂, by positivity, max (1 / c₂) 2, by positivity, fun ω hω ↦ ?_⟩
  rcases max_le_iff.mp hω with ⟨hω₁_le, hω₂_le⟩
  have h1 := hQ1 ω hω₁_le; have h2 := hQ2 ω hω₂_le
  have hne1 : sensitivityQ1 p ω ≠ 0 := norm_ne_zero_iff.mp (hc₂.trans_le h1).ne'
  have hne2 : sensitivityQ2 p ω ≠ 0 :=
    norm_ne_zero_iff.mp (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) h2).ne'
  refine ⟨by ext u i; fin_cases i <;>
      simp [← mul_assoc, mul_inv_cancel₀ hne1, mul_inv_cancel₀ hne2],
    by ext u i; fin_cases i <;>
      simp [← mul_assoc, inv_mul_cancel₀ hne1, inv_mul_cancel₀ hne2],
    (norm_diagComplexControlCLM_le _ _).trans (max_le ?_ ?_)⟩
  · rw [norm_inv]; exact (one_div ‖sensitivityQ1 p ω‖ ▸ one_div_le_one_div_of_le hc₂ h1).trans
      (le_max_left _ _)
  · rw [norm_inv, ← one_div]
    exact ((div_le_iff₀ (lt_of_lt_of_le (by positivity) h2)).mpr (by linarith)).trans
      (le_max_right _ _)

end Papers.arxiv_2204_03292
