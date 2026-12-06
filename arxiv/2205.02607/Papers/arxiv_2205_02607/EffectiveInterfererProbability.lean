module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harsh Tataria, "RF Interference in
   Lens-Based Massive MIMO Systems -- An Application Note", arXiv:2205.02607 (v1),
   https://arxiv.org/abs/2205.02607. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_02607.SystemModel
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Artanh

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Effective Interferer Probability in Lens-Based Massive MIMO

Formalizes Section II, Proposition 1 (equations (10)–(14)) of Harsh Tataria,
*RF Interference in Lens-Based Massive MIMO Systems --- An Application Note* (`arXiv:2205.02607v1`).

## Main definitions

* `Papers.arxiv_2205_02607.sectorAngleMeasure`: uniform probability measure on the sector
  $[-\pi/3, \pi/3]$ of width $2\pi/3$.
* `Papers.arxiv_2205_02607.effectiveInterfererEvent`: mainlobe interference event
  $\{|\Theta_{\ell,k}| \le 1\}$ where
  $\Theta_{\ell,k} = \tilde{D}(\tilde{\phi}_\ell - \tilde{\phi}_k)$.
* `Papers.arxiv_2205_02607.effectiveInterfererProb`: exact effective interferer probability
  $p_k = \mathbb{P}(|\Theta_{\ell,k}| \le 1)$.
* `Papers.arxiv_2205_02607.normalizedSeparationDensity`: convolution probability density
  $f_{\Theta_{\ell,k}}^{(M)}(z)$ of the normalized angular separation $\Theta_{\ell,k}$.

## Main results

* `Papers.arxiv_2205_02607.isProbabilityMeasure_sectorAngleMeasure`: `sectorAngleMeasure`
  is a probability measure on $\mathbb{R}$.
* `Papers.arxiv_2205_02607.effectiveInterfererProb_eq_integral`: exact integral formula
  $p_k = \int_{-1}^{1} f_{\Theta_{\ell,k}}^{(M)}(z)\,dz$ for $\tilde{D} > 0$.
* `Papers.arxiv_2205_02607.normalizedSeparationDensity_zero`: closed-form value
  $f_{\Theta_{\ell,k}}^{(M)}(0) = \frac{9}{2\tilde{D}\pi^2}\tanh^{-1}(\sqrt{3}/2)$.
* `Papers.arxiv_2205_02607.proposition1_asymptotic_bound`: quantitative error bound
  $|p_k - \frac{9}{\tilde{D}\pi^2}\tanh^{-1}(\sqrt{3}/2)| \le \frac{162}{\pi^2 \tilde{D}^2}$
  for $\tilde{D} \ge 2$.
* `Papers.arxiv_2205_02607.proposition1_asymptotic_lower_bound`: matching lower bound
  $\frac{9}{8\pi^2 \tilde{D}^2} \le \frac{9}{\tilde{D}\pi^2}\tanh^{-1}(\sqrt{3}/2) - p_k$
  for $\tilde{D} \ge 128$ (establishing $\Theta(1/\tilde{D}^2)$ remainder order).
* `Papers.arxiv_2205_02607.proposition1_effectiveInterfererProb_tendsto` and
  `Papers.arxiv_2205_02607.proposition1_effectiveInterfererProb_tendsto_M`: asymptotic
  limits $\tilde{D} p_k \to \frac{9}{\pi^2}\tanh^{-1}(\sqrt{3}/2)$ and
  $M p_k \to \frac{18}{\pi^2}\tanh^{-1}(\sqrt{3}/2)$ as $\tilde{D} \to \infty$.
-/

public section

namespace Papers.arxiv_2205_02607

noncomputable section

open MeasureTheory Set Filter
open scoped Topology Interval

/-! ### Uniform Sector Angle Probability Measure -/

/-- Uniform probability measure for terminal azimuth direction-of-arrival
$\phi \in [-\pi/3, \pi/3]$ covering a sector of $2\pi/3$ radians (Section I & Section II). -/
@[nolint defsWithUnderscore]
def sectorAngleMeasure : Measure ℝ :=
  ENNReal.ofReal (3 / (2 * Real.pi)) •
    volume.restrict (Icc (-Real.pi / 3) (Real.pi / 3))

theorem sectorAngleMeasure_def :
    sectorAngleMeasure =
      ENNReal.ofReal (3 / (2 * Real.pi)) •
        volume.restrict (Icc (-Real.pi / 3) (Real.pi / 3)) := by
  rw [sectorAngleMeasure]

scoped instance isProbabilityMeasure_sectorAngleMeasure :
    IsProbabilityMeasure sectorAngleMeasure where
  measure_univ := by
    rw [sectorAngleMeasure_def, smul_apply, smul_eq_mul,
      Measure.restrict_apply_univ, Real.volume_Icc]
    have hpi : 0 < Real.pi := Real.pi_pos
    have hlen : Real.pi / 3 - -Real.pi / 3 = 2 * Real.pi / 3 := by ring
    rw [hlen, ← ENNReal.ofReal_mul (by positivity)]
    have hprod : (3 / (2 * Real.pi)) * (2 * Real.pi / 3) = 1 := by
      field_simp
    rw [hprod, ENNReal.ofReal_one]

/-! ### Effective Interferer Event and Probability -/

/-- Mainlobe effective interferer event $|\Theta_{\ell,k}| \le 1$, where
$\Theta_{\ell,k} = \tilde{D}(\tilde{\phi}_\ell - \tilde{\phi}_k)$ (Section II, eqs. (8), (11)). -/
@[nolint defsWithUnderscore]
def effectiveInterfererEvent (Dtilde : ℝ) : Set (ℝ × ℝ) :=
  {p | |Dtilde * (spatialFreq p.1 - spatialFreq p.2)| ≤ 1}

theorem effectiveInterfererEvent_def (Dtilde : ℝ) :
    effectiveInterfererEvent Dtilde =
      {p | |Dtilde * (spatialFreq p.1 - spatialFreq p.2)| ≤ 1} := by
  rw [effectiveInterfererEvent]

@[simp]
theorem mem_effectiveInterfererEvent_iff {Dtilde : ℝ} {p : ℝ × ℝ} :
    p ∈ effectiveInterfererEvent Dtilde ↔
      |Dtilde * (spatialFreq p.1 - spatialFreq p.2)| ≤ 1 := by
  rw [effectiveInterfererEvent_def, mem_ofPred_eq]

/-- Exact effective interferer probability
$p_k = \mathbb{P}(-1 \le \Theta_{\ell,k} \le 1)$ for independent uniform DOAs
$\phi_\ell, \phi_k \sim \mathrm{Unif}([-\pi/3, \pi/3])$ (Section II, eq. (11)). -/
@[nolint defsWithUnderscore]
def effectiveInterfererProb (Dtilde : ℝ) : ℝ :=
  (sectorAngleMeasure.prod sectorAngleMeasure).real (effectiveInterfererEvent Dtilde)

theorem effectiveInterfererProb_def (Dtilde : ℝ) :
    effectiveInterfererProb Dtilde =
      (sectorAngleMeasure.prod sectorAngleMeasure).real (effectiveInterfererEvent Dtilde) := by
  rw [effectiveInterfererProb]

theorem effectiveInterfererProb_nonneg (Dtilde : ℝ) :
    0 ≤ effectiveInterfererProb Dtilde := by
  rw [effectiveInterfererProb_def, Measure.real_def]
  exact ENNReal.toReal_nonneg

theorem effectiveInterfererProb_le_one (Dtilde : ℝ) :
    effectiveInterfererProb Dtilde ≤ 1 := by
  rw [effectiveInterfererProb_def, Measure.real_def]
  have hle :
      (sectorAngleMeasure.prod sectorAngleMeasure) (effectiveInterfererEvent Dtilde) ≤
        (sectorAngleMeasure.prod sectorAngleMeasure) univ :=
    measure_mono (subset_univ _)
  rw [measure_univ] at hle
  exact ENNReal.toReal_mono ENNReal.one_ne_top hle

/-! ### Convolution Density of Normalized Angular Separation -/

/-- Lower integration bound $y_L = \max(-\sqrt{3}/2, -\sqrt{3}/2 - z/\tilde{D})$ in the
convolution density of $\Theta_{\ell,k}$ (Section II, text following eq. (12)). -/
@[nolint defsWithUnderscore]
def densityLowerBound (Dtilde z : ℝ) : ℝ :=
  max (-Real.sqrt 3 / 2) (-Real.sqrt 3 / 2 - z / Dtilde)

theorem densityLowerBound_def (Dtilde z : ℝ) :
    densityLowerBound Dtilde z =
      max (-Real.sqrt 3 / 2) (-Real.sqrt 3 / 2 - z / Dtilde) := by
  rw [densityLowerBound]

/-- Upper integration bound $y_U = \min(\sqrt{3}/2, \sqrt{3}/2 - z/\tilde{D})$ in the
convolution density of $\Theta_{\ell,k}$ (Section II, text following eq. (12)). -/
@[nolint defsWithUnderscore]
def densityUpperBound (Dtilde z : ℝ) : ℝ :=
  min (Real.sqrt 3 / 2) (Real.sqrt 3 / 2 - z / Dtilde)

theorem densityUpperBound_def (Dtilde z : ℝ) :
    densityUpperBound Dtilde z =
      min (Real.sqrt 3 / 2) (Real.sqrt 3 / 2 - z / Dtilde) := by
  rw [densityUpperBound]

/-- Convolution probability density function $f_{\Theta_{\ell,k}}^{(M)}(z)$ of the normalized
angular separation $\Theta_{\ell,k} = \tilde{D}(\tilde{\phi}_\ell - \tilde{\phi}_k)$ supported on
$|z| \le \sqrt{3}\tilde{D}$ (Section II, eq. (12)). -/
@[nolint defsWithUnderscore]
def normalizedSeparationDensity (Dtilde z : ℝ) : ℝ :=
  if |z| ≤ Real.sqrt 3 * Dtilde then
    (1 / Dtilde) * (3 / (2 * Real.pi)) ^ 2 *
      ∫ y in densityLowerBound Dtilde z..densityUpperBound Dtilde z,
        1 / (Real.sqrt (1 - (z / Dtilde + y) ^ 2) * Real.sqrt (1 - y ^ 2))
  else
    0

theorem normalizedSeparationDensity_def (Dtilde z : ℝ) :
    normalizedSeparationDensity Dtilde z =
      if |z| ≤ Real.sqrt 3 * Dtilde then
        (1 / Dtilde) * (3 / (2 * Real.pi)) ^ 2 *
          ∫ y in densityLowerBound Dtilde z..densityUpperBound Dtilde z,
            1 / (Real.sqrt (1 - (z / Dtilde + y) ^ 2) * Real.sqrt (1 - y ^ 2))
      else
        0 := by
  rw [normalizedSeparationDensity]

private lemma densityBounds_le_iff {Dtilde z : ℝ} (hD : 0 < Dtilde) :
    densityLowerBound Dtilde z ≤ densityUpperBound Dtilde z ↔ |z| ≤ Real.sqrt 3 * Dtilde := by
  rw [densityLowerBound_def, densityUpperBound_def, max_le_iff, le_min_iff, le_min_iff, abs_le]
  constructor
  · rintro ⟨⟨_, h1⟩, ⟨h2, _⟩⟩
    have hz1 : -Real.sqrt 3 ≤ z / Dtilde := by linarith
    have hz2 : z / Dtilde ≤ Real.sqrt 3 := by linarith
    have hl := (le_div_iff₀ hD).mp hz1
    have hu := (div_le_iff₀ hD).mp hz2
    rw [neg_mul] at hl
    exact ⟨hl, hu⟩
  · rintro ⟨hz1, hz2⟩
    have hz1' : -Real.sqrt 3 * Dtilde ≤ z := by
      rw [neg_mul]
      exact hz1
    have hd1 : -Real.sqrt 3 ≤ z / Dtilde := (le_div_iff₀ hD).mpr hz1'
    have hd2 : z / Dtilde ≤ Real.sqrt 3 := (div_le_iff₀ hD).mpr hz2
    refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

theorem normalizedSeparationDensity_nonneg {Dtilde : ℝ} (hD : 0 < Dtilde) (z : ℝ) :
    0 ≤ normalizedSeparationDensity Dtilde z := by
  rw [normalizedSeparationDensity_def]
  split_ifs with hz
  · refine mul_nonneg (by positivity) ?_
    refine intervalIntegral.integral_nonneg ((densityBounds_le_iff hD).mpr hz) fun y _ => ?_
    positivity
  · exact le_rfl

theorem normalizedSeparationDensity_even (Dtilde z : ℝ) :
    normalizedSeparationDensity Dtilde (-z) = normalizedSeparationDensity Dtilde z := by
  rw [normalizedSeparationDensity_def, normalizedSeparationDensity_def, abs_neg]
  split_ifs with hz
  · congr 1
    have hsub :
        (∫ y in densityLowerBound Dtilde (-z)..densityUpperBound Dtilde (-z),
          1 / (Real.sqrt (1 - (-z / Dtilde + y) ^ 2) * Real.sqrt (1 - y ^ 2))) =
        ∫ u in (densityLowerBound Dtilde (-z) - z / Dtilde)..
            (densityUpperBound Dtilde (-z) - z / Dtilde),
          1 / (Real.sqrt (1 - u ^ 2) * Real.sqrt (1 - (u + z / Dtilde) ^ 2)) := by
      have h1 := intervalIntegral.integral_comp_sub_right
        (fun u => 1 / (Real.sqrt (1 - u ^ 2) * Real.sqrt (1 - (u + z / Dtilde) ^ 2)))
        (z / Dtilde) (a := densityLowerBound Dtilde (-z)) (b := densityUpperBound Dtilde (-z))
      refine Eq.trans ?_ h1
      refine intervalIntegral.integral_congr fun y _ => ?_
      have heq1 : -z / Dtilde + y = y - z / Dtilde := by ring
      have heq2 : y - z / Dtilde + z / Dtilde = y := by ring
      rw [heq1, heq2]
    have hmax : ∀ a b c : ℝ, max a b - c = max (a - c) (b - c) := fun a b c => by grind
    have hmin : ∀ a b c : ℝ, min a b - c = min (a - c) (b - c) := fun a b c => by grind
    have hlo : densityLowerBound Dtilde (-z) - z / Dtilde = densityLowerBound Dtilde z := by
      rw [densityLowerBound_def, densityLowerBound_def, hmax]
      have h1 : -Real.sqrt 3 / 2 - -z / Dtilde - z / Dtilde = -Real.sqrt 3 / 2 := by ring
      rw [h1, max_comm]
    have hhi : densityUpperBound Dtilde (-z) - z / Dtilde = densityUpperBound Dtilde z := by
      rw [densityUpperBound_def, densityUpperBound_def, hmin]
      have h1 : Real.sqrt 3 / 2 - -z / Dtilde - z / Dtilde = Real.sqrt 3 / 2 := by ring
      rw [h1, min_comm]
    rw [hsub, hlo, hhi]
    refine intervalIntegral.integral_congr fun u _ => ?_
    have hcomm : u + z / Dtilde = z / Dtilde + u := add_comm u (z / Dtilde)
    rw [hcomm, mul_comm (Real.sqrt (1 - u ^ 2))]
  · rfl

/-! ### Exact Integral Representation (Equation (13)) -/

private lemma sqrt3_half_lt_one : Real.sqrt 3 / 2 < 1 := by
  have hsq : Real.sqrt 3 ^ 2 < 2 ^ 2 := by
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  have hlt : Real.sqrt 3 < 2 := by nlinarith [Real.sqrt_nonneg 3]
  linarith

private lemma one_sub_sq_ge_quarter {y : ℝ} (hy : y ∈ Icc (-Real.sqrt 3 / 2) (Real.sqrt 3 / 2)) :
    (1 : ℝ) / 4 ≤ 1 - y ^ 2 := by
  rw [mem_Icc] at hy
  have hy_abs : |y| ≤ Real.sqrt 3 / 2 :=
    abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hsq : y ^ 2 ≤ (Real.sqrt 3 / 2) ^ 2 := by
    nlinarith [sq_abs y, abs_nonneg y, Real.sqrt_nonneg 3]
  have hval : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
    calc
      (Real.sqrt 3 / 2) ^ 2 = Real.sqrt 3 ^ 2 / 4 := by ring
      _ = 3 / 4 := by rw [Real.sq_sqrt (by norm_num)]
  linarith

private lemma sqrt_one_sub_sq_ge_half {y : ℝ}
    (hy : y ∈ Icc (-Real.sqrt 3 / 2) (Real.sqrt 3 / 2)) :
    (1 : ℝ) / 2 ≤ Real.sqrt (1 - y ^ 2) := by
  have hq := one_sub_sq_ge_quarter hy
  have hhalf : (1 : ℝ) / 2 = Real.sqrt (1 / 4) := by
    rw [show (1 : ℝ) / 4 = ((1 : ℝ) / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hhalf]
  exact Real.sqrt_le_sqrt hq

private lemma integral_sin_subst (g : ℝ → ℝ) :
    (∫ φ in (-Real.pi / 3)..(Real.pi / 3), g (Real.sin φ)) =
      ∫ x in (-Real.sqrt 3 / 2)..(Real.sqrt 3 / 2), g x / Real.sqrt (1 - x ^ 2) := by
  have hle : -Real.pi / 3 ≤ Real.pi / 3 := by linarith [Real.pi_pos]
  have hcongr :
      (∫ φ in (-Real.pi / 3)..(Real.pi / 3), g (Real.sin φ)) =
        ∫ φ in (-Real.pi / 3)..(Real.pi / 3),
          ((fun x => g x / Real.sqrt (1 - x ^ 2)) ∘ Real.sin) φ * Real.cos φ := by
    refine intervalIntegral.integral_congr fun φ hφ => ?_
    rw [uIcc_of_le hle] at hφ
    have hφ_half : φ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [hφ.1, Real.pi_pos], by linarith [hφ.2, Real.pi_pos]⟩
    have hcos_nonneg : 0 ≤ Real.cos φ := Real.cos_nonneg_of_mem_Icc hφ_half
    have hsqrt : Real.sqrt (1 - Real.sin φ ^ 2) = Real.cos φ := by
      rw [← Real.cos_sq', Real.sqrt_sq hcos_nonneg]
    have hcos_ne : Real.cos φ ≠ 0 := by
      have hlt1 : φ < Real.pi / 2 := by linarith [hφ.2, Real.pi_pos]
      have hgt1 : -(Real.pi / 2) < φ := by linarith [hφ.1, Real.pi_pos]
      exact (Real.cos_pos_of_mem_Ioo ⟨hgt1, hlt1⟩).ne'
    dsimp [Function.comp]
    rw [hsqrt, div_mul_cancel₀ _ hcos_ne]
  have hsubst := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (a := -Real.pi / 3) (b := Real.pi / 3)
    (f := Real.sin) (f' := Real.cos) (g := fun x => g x / Real.sqrt (1 - x ^ 2))
    Real.continuous_sin.continuousOn
    (fun φ _ => Real.hasDerivAt_sin φ)
    (fun φ hφ => by
      rw [min_eq_left hle, max_eq_right hle] at hφ
      exact Real.cos_nonneg_of_mem_Icc
        ⟨by linarith [hφ.1, Real.pi_pos], by linarith [hφ.2, Real.pi_pos]⟩)
  have hsin_neg : Real.sin (-Real.pi / 3) = -Real.sqrt 3 / 2 := by
    rw [show -Real.pi / 3 = -(Real.pi / 3) by ring, Real.sin_neg, Real.sin_pi_div_three]
    ring
  have hsin_pos : Real.sin (Real.pi / 3) = Real.sqrt 3 / 2 := Real.sin_pi_div_three
  rw [hcongr, hsubst, hsin_neg, hsin_pos]

private lemma integrableOn_ind_kernel (Dtilde : ℝ) :
    IntegrableOn
      (fun p : ℝ × ℝ =>
        (if |Dtilde * (p.1 - p.2)| ≤ 1 then (1 : ℝ) else 0) /
          (Real.sqrt (1 - p.1 ^ 2) * Real.sqrt (1 - p.2 ^ 2)))
      (Icc (-Real.sqrt 3 / 2) (Real.sqrt 3 / 2) ×ˢ
        Icc (-Real.sqrt 3 / 2) (Real.sqrt 3 / 2))
      (volume.prod volume) := by
  let S₀ : Set (ℝ × ℝ) := {p | |Dtilde * (p.1 - p.2)| ≤ 1}
  have hS₀_cont : Continuous (fun p : ℝ × ℝ => |Dtilde * (p.1 - p.2)|) := by fun_prop
  have hS₀ : MeasurableSet S₀ := measurableSet_Iic.preimage hS₀_cont.measurable
  have hden_cont :
      Continuous (fun p : ℝ × ℝ => Real.sqrt (1 - p.1 ^ 2) * Real.sqrt (1 - p.2 ^ 2)) := by
    fun_prop
  have hmeas :
      Measurable
        (fun p : ℝ × ℝ =>
          (if |Dtilde * (p.1 - p.2)| ≤ 1 then (1 : ℝ) else 0) /
            (Real.sqrt (1 - p.1 ^ 2) * Real.sqrt (1 - p.2 ^ 2))) :=
    (Measurable.ite hS₀ measurable_const measurable_const).div hden_cont.measurable
  have hfin :
      (volume.prod volume)
        (Icc (-Real.sqrt 3 / 2) (Real.sqrt 3 / 2) ×ˢ
          Icc (-Real.sqrt 3 / 2) (Real.sqrt 3 / 2)) < ⊤ := by
    rw [Measure.prod_prod, Real.volume_Icc]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  refine Measure.integrableOn_of_bounded hfin.ne hmeas.aestronglyMeasurable (M := 4) ?_
  filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with p hp
  rw [Real.norm_eq_abs, abs_div]
  have hnum : |if |Dtilde * (p.1 - p.2)| ≤ 1 then (1 : ℝ) else 0| ≤ 1 := by
    split_ifs <;> norm_num
  have hs1 : (1 : ℝ) / 2 ≤ Real.sqrt (1 - p.1 ^ 2) := sqrt_one_sub_sq_ge_half hp.1
  have hs2 : (1 : ℝ) / 2 ≤ Real.sqrt (1 - p.2 ^ 2) := sqrt_one_sub_sq_ge_half hp.2
  have hden : (1 : ℝ) / 4 ≤ |Real.sqrt (1 - p.1 ^ 2) * Real.sqrt (1 - p.2 ^ 2)| := by
    rw [abs_of_nonneg (by positivity)]
    nlinarith
  calc
    |if |Dtilde * (p.1 - p.2)| ≤ 1 then (1 : ℝ) else 0| /
        |Real.sqrt (1 - p.1 ^ 2) * Real.sqrt (1 - p.2 ^ 2)|
      ≤ 1 / ((1 : ℝ) / 4) := div_le_div₀ zero_le_one hnum (by norm_num) hden
    _ = 4 := by norm_num

private lemma integrableOn_z_y_kernel {Dtilde : ℝ} (hD : 0 < Dtilde) :
    IntegrableOn
      (fun p : ℝ × ℝ =>
        if p.2 ∈ Icc (Dtilde * (-Real.sqrt 3 / 2 - p.1)) (Dtilde * (Real.sqrt 3 / 2 - p.1)) then
          (if |p.2| ≤ 1 then (1 : ℝ) else 0) /
            (Real.sqrt (1 - (p.2 / Dtilde + p.1) ^ 2) * Real.sqrt (1 - p.1 ^ 2))
        else
          0)
      (Icc (-Real.sqrt 3 / 2) (Real.sqrt 3 / 2) ×ˢ
        Icc (-(Real.sqrt 3 * Dtilde)) (Real.sqrt 3 * Dtilde))
      (volume.prod volume) := by
  let E : Set (ℝ × ℝ) :=
    {p | Dtilde * (-Real.sqrt 3 / 2 - p.1) ≤ p.2 ∧ p.2 ≤ Dtilde * (Real.sqrt 3 / 2 - p.1)}
  have hc1 : Continuous (fun p : ℝ × ℝ => Dtilde * (-Real.sqrt 3 / 2 - p.1)) := by fun_prop
  have hc2 : Continuous (fun p : ℝ × ℝ => p.2) := by fun_prop
  have hc3 : Continuous (fun p : ℝ × ℝ => Dtilde * (Real.sqrt 3 / 2 - p.1)) := by fun_prop
  have hE : MeasurableSet E :=
    (measurableSet_le hc1.measurable hc2.measurable).inter
      (measurableSet_le hc2.measurable hc3.measurable)
  let Z : Set (ℝ × ℝ) := {p | |p.2| ≤ 1}
  have hcZ : Continuous (fun p : ℝ × ℝ => |p.2|) := by fun_prop
  have hZ : MeasurableSet Z := measurableSet_Iic.preimage hcZ.measurable
  have hden_cont :
      Continuous
        (fun p : ℝ × ℝ =>
          Real.sqrt (1 - (p.2 / Dtilde + p.1) ^ 2) * Real.sqrt (1 - p.1 ^ 2)) := by
    fun_prop
  have hmeas :
      Measurable
        (fun p : ℝ × ℝ =>
          if p.2 ∈ Icc (Dtilde * (-Real.sqrt 3 / 2 - p.1)) (Dtilde * (Real.sqrt 3 / 2 - p.1)) then
            (if |p.2| ≤ 1 then (1 : ℝ) else 0) /
              (Real.sqrt (1 - (p.2 / Dtilde + p.1) ^ 2) * Real.sqrt (1 - p.1 ^ 2))
          else
            0) := by
    have hinner :
        Measurable
          (fun p : ℝ × ℝ =>
            (if |p.2| ≤ 1 then (1 : ℝ) else 0) /
              (Real.sqrt (1 - (p.2 / Dtilde + p.1) ^ 2) * Real.sqrt (1 - p.1 ^ 2))) :=
      (Measurable.ite hZ measurable_const measurable_const).div hden_cont.measurable
    exact Measurable.ite hE hinner measurable_const
  have hfin :
      (volume.prod volume)
        (Icc (-Real.sqrt 3 / 2) (Real.sqrt 3 / 2) ×ˢ
          Icc (-(Real.sqrt 3 * Dtilde)) (Real.sqrt 3 * Dtilde)) < ⊤ := by
    rw [Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  refine Measure.integrableOn_of_bounded hfin.ne hmeas.aestronglyMeasurable (M := 4) ?_
  filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with p hp
  by_cases hp2 : p.2 ∈ Icc (Dtilde * (-Real.sqrt 3 / 2 - p.1)) (Dtilde * (Real.sqrt 3 / 2 - p.1))
  · simp only [hp2, ↓reduceIte, Real.norm_eq_abs, abs_div]
    have hx_mem : p.2 / Dtilde + p.1 ∈ Icc (-Real.sqrt 3 / 2) (Real.sqrt 3 / 2) := by
      have hp21 : (-Real.sqrt 3 / 2 - p.1) * Dtilde ≤ p.2 := by
        rw [mul_comm]
        exact hp2.1
      have hp22 : p.2 ≤ (Real.sqrt 3 / 2 - p.1) * Dtilde := by
        rw [mul_comm]
        exact hp2.2
      have h1 : -Real.sqrt 3 / 2 - p.1 ≤ p.2 / Dtilde := (le_div_iff₀ hD).mpr hp21
      have h2 : p.2 / Dtilde ≤ Real.sqrt 3 / 2 - p.1 := (div_le_iff₀ hD).mpr hp22
      exact ⟨by linarith, by linarith⟩
    have hnum : |if |p.2| ≤ 1 then (1 : ℝ) else 0| ≤ 1 := by
      split_ifs <;> norm_num
    have hs1 : (1 : ℝ) / 2 ≤ Real.sqrt (1 - (p.2 / Dtilde + p.1) ^ 2) :=
      sqrt_one_sub_sq_ge_half hx_mem
    have hs2 : (1 : ℝ) / 2 ≤ Real.sqrt (1 - p.1 ^ 2) := sqrt_one_sub_sq_ge_half hp.1
    have hden :
        (1 : ℝ) / 4 ≤ |Real.sqrt (1 - (p.2 / Dtilde + p.1) ^ 2) * Real.sqrt (1 - p.1 ^ 2)| := by
      rw [abs_of_nonneg (by positivity)]
      nlinarith
    calc
      |if |p.2| ≤ 1 then (1 : ℝ) else 0| /
          |Real.sqrt (1 - (p.2 / Dtilde + p.1) ^ 2) * Real.sqrt (1 - p.1 ^ 2)|
        ≤ 1 / ((1 : ℝ) / 4) := div_le_div₀ zero_le_one hnum (by norm_num) hden
      _ = 4 := by norm_num
  · simp [hp2]

private lemma intervalIntegral_eq_setIntegral_Icc {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) :
    (∫ x in a..b, f x) = ∫ x in Icc a b, f x := by
  rw [intervalIntegral.integral_of_le hab, setIntegral_congr_set Ioc_ae_eq_Icc]

private lemma z_y_inner_integral_eq {Dtilde : ℝ} (hD : 0 < Dtilde) (z : ℝ) :
    (1 / Dtilde) * (3 / (2 * Real.pi)) ^ 2 *
        ∫ y in (-Real.sqrt 3 / 2)..(Real.sqrt 3 / 2),
          (if z ∈ Icc (Dtilde * (-Real.sqrt 3 / 2 - y)) (Dtilde * (Real.sqrt 3 / 2 - y)) then
            (if |z| ≤ 1 then (1 : ℝ) else 0) /
              (Real.sqrt (1 - (z / Dtilde + y) ^ 2) * Real.sqrt (1 - y ^ 2))
          else
            0) =
      (if |z| ≤ 1 then (1 : ℝ) else 0) * normalizedSeparationDensity Dtilde z := by
  let J : Set ℝ := Icc (-Real.sqrt 3 / 2) (Real.sqrt 3 / 2)
  have ha_le : -Real.sqrt 3 / 2 ≤ Real.sqrt 3 / 2 := by linarith [Real.sqrt_nonneg 3]
  rw [normalizedSeparationDensity_def]
  by_cases hz : |z| ≤ Real.sqrt 3 * Dtilde
  · rw [ite_eq_left_iff.mpr (fun h => False.elim (h hz))]
    have hy_bounds := (densityBounds_le_iff hD).mpr hz
    have hsub_y : Icc (densityLowerBound Dtilde z) (densityUpperBound Dtilde z) ⊆ J :=
      Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
    have h_iff :
        ∀ y, y ∈ Icc (densityLowerBound Dtilde z) (densityUpperBound Dtilde z) ↔
          y ∈ J ∧ z ∈ Icc (Dtilde * (-Real.sqrt 3 / 2 - y)) (Dtilde * (Real.sqrt 3 / 2 - y)) := by
      intro y
      rw [densityLowerBound_def, densityUpperBound_def, mem_Icc, max_le_iff, le_min_iff]
      dsimp [J]
      rw [mem_Icc, mem_Icc]
      constructor
      · rintro ⟨⟨hy1, _⟩, ⟨hy3, hy4⟩⟩
        refine ⟨⟨hy1, hy3⟩, ?_, ?_⟩
        · rw [mul_comm]; exact (le_div_iff₀ hD).mp (by linarith)
        · rw [mul_comm]; exact (div_le_iff₀ hD).mp (by linarith)
      · rintro ⟨⟨hy1, hy3⟩, hz1, hz2⟩
        have hd1 : -Real.sqrt 3 / 2 - y ≤ z / Dtilde :=
          (le_div_iff₀ hD).mpr (by rw [mul_comm]; exact hz1)
        have hd2 : z / Dtilde ≤ Real.sqrt 3 / 2 - y :=
          (div_le_iff₀ hD).mpr (by rw [mul_comm]; exact hz2)
        exact ⟨⟨hy1, by linarith⟩, ⟨hy3, by linarith⟩⟩
    let F : ℝ → ℝ := fun y =>
      1 / (Real.sqrt (1 - (z / Dtilde + y) ^ 2) * Real.sqrt (1 - y ^ 2))
    have h_inner_eq :
        (∫ y in (-Real.sqrt 3 / 2)..(Real.sqrt 3 / 2),
          if z ∈ Icc (Dtilde * (-Real.sqrt 3 / 2 - y)) (Dtilde * (Real.sqrt 3 / 2 - y)) then
            (if |z| ≤ 1 then (1 : ℝ) else 0) /
              (Real.sqrt (1 - (z / Dtilde + y) ^ 2) * Real.sqrt (1 - y ^ 2))
          else
            0) =
        (if |z| ≤ 1 then (1 : ℝ) else 0) *
          ∫ y in densityLowerBound Dtilde z..densityUpperBound Dtilde z, F y := by
      rw [intervalIntegral_eq_setIntegral_Icc ha_le, intervalIntegral_eq_setIntegral_Icc hy_bounds,
        ← inter_eq_right.mpr hsub_y, ← setIntegral_indicator measurableSet_Icc,
        ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Icc fun y hy => ?_
      by_cases hy_sub : y ∈ Icc (densityLowerBound Dtilde z) (densityUpperBound Dtilde z)
      · have hz_in := ((h_iff y).mp hy_sub).2
        rw [ite_eq_left_iff.mpr (fun hnot => False.elim (hnot hz_in)),
          Set.indicator_of_mem hy_sub]
        dsimp [F]
        ring
      · have hz_not :
            z ∉ Icc (Dtilde * (-Real.sqrt 3 / 2 - y)) (Dtilde * (Real.sqrt 3 / 2 - y)) :=
          fun hmem => hy_sub ((h_iff y).mpr ⟨hy, hmem⟩)
        rw [ite_eq_right_iff.mpr (fun h => False.elim (hz_not h)),
          Set.indicator_of_notMem hy_sub, mul_zero]
    rw [h_inner_eq]
    dsimp [F]
    ring
  · rw [ite_eq_right_iff.mpr (fun h => False.elim (hz h)), mul_zero]
    have hz_not_in :
        ∀ y ∈ J, z ∉ Icc (Dtilde * (-Real.sqrt 3 / 2 - y)) (Dtilde * (Real.sqrt 3 / 2 - y)) := by
      intro y hy hz_in
      apply hz
      rw [abs_le]
      exact ⟨by nlinarith [hz_in.1, hy.2], by nlinarith [hz_in.2, hy.1]⟩
    have hzero :
        (∫ y in (-Real.sqrt 3 / 2)..(Real.sqrt 3 / 2),
          if z ∈ Icc (Dtilde * (-Real.sqrt 3 / 2 - y)) (Dtilde * (Real.sqrt 3 / 2 - y)) then
            (if |z| ≤ 1 then (1 : ℝ) else 0) /
              (Real.sqrt (1 - (z / Dtilde + y) ^ 2) * Real.sqrt (1 - y ^ 2))
          else
            0) = 0 := by
      have hcongr :
          (∫ y in (-Real.sqrt 3 / 2)..(Real.sqrt 3 / 2),
            if z ∈ Icc (Dtilde * (-Real.sqrt 3 / 2 - y)) (Dtilde * (Real.sqrt 3 / 2 - y)) then
              (if |z| ≤ 1 then (1 : ℝ) else 0) /
                (Real.sqrt (1 - (z / Dtilde + y) ^ 2) * Real.sqrt (1 - y ^ 2))
            else
              0) = ∫ _ in (-Real.sqrt 3 / 2)..(Real.sqrt 3 / 2), (0 : ℝ) := by
        refine intervalIntegral.integral_congr fun y hy => ?_
        rw [uIcc_of_le ha_le] at hy
        exact ite_eq_right_iff.mpr (fun h => False.elim (hz_not_in y hy h))
      rw [hcongr, intervalIntegral.integral_zero]
    rw [hzero, mul_zero]

/-- Exact integral representation $p_k = \int_{-1}^{1} f_{\Theta_{\ell,k}}^{(M)}(z)\,dz$
for $\tilde{D} > 0$ (Section II, eq. (13)). -/
theorem effectiveInterfererProb_eq_integral {Dtilde : ℝ} (hD : 0 < Dtilde) :
    effectiveInterfererProb Dtilde =
      ∫ z in (-1 : ℝ)..1, normalizedSeparationDensity Dtilde z := by
  let Iphi : Set ℝ := Icc (-Real.pi / 3) (Real.pi / 3)
  let J : Set ℝ := Icc (-Real.sqrt 3 / 2) (Real.sqrt 3 / 2)
  let c : ℝ := 3 / (2 * Real.pi)
  have hc_pos : 0 < c := by positivity
  have hpi_le : -Real.pi / 3 ≤ Real.pi / 3 := by linarith [Real.pi_pos]
  have ha_le : -Real.sqrt 3 / 2 ≤ Real.sqrt 3 / 2 := by linarith [Real.sqrt_nonneg 3]
  have hS_meas : MeasurableSet (effectiveInterfererEvent Dtilde) := by
    rw [effectiveInterfererEvent_def]
    exact measurableSet_Iic.preimage (by
      have h1 : Continuous fun p : ℝ × ℝ => |Dtilde * (spatialFreq p.1 - spatialFreq p.2)| := by
        simp only [spatialFreq_def]
        fun_prop
      exact h1.measurable)
  -- Step 1: Rewrite product probability as an iterated integral over `[-π/3, π/3] × [-π/3, π/3]`.
  have hprob_iter :
      effectiveInterfererProb Dtilde =
        c ^ 2 *
          ∫ φ₁ in (-Real.pi / 3)..(Real.pi / 3),
            ∫ φ₂ in (-Real.pi / 3)..(Real.pi / 3),
              if |Dtilde * (Real.sin φ₁ - Real.sin φ₂)| ≤ 1 then (1 : ℝ) else 0 := by
    rw [effectiveInterfererProb_def, sectorAngleMeasure_def,
      Measure.prod_smul_left, Measure.prod_smul_right, Measure.prod_restrict,
      Measure.real_def, smul_apply, smul_apply,
      smul_eq_mul, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hc_pos.le, ← mul_assoc, ← sq]
    congr 1
    rw [← Measure.real_def, ← integral_indicator_one hS_meas]
    have hint_prod :
        IntegrableOn
          (fun p : ℝ × ℝ => (effectiveInterfererEvent Dtilde).indicator (1 : ℝ × ℝ → ℝ) p)
          (Iphi ×ˢ Iphi) (volume.prod volume) := by
      have hfin : (volume.prod volume) (Iphi ×ˢ Iphi) < ⊤ := by
        rw [Measure.prod_prod, Real.volume_Icc]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
      exact (integrableOn_const (hs := hfin.ne)).indicator hS_meas
    rw [setIntegral_prod ((effectiveInterfererEvent Dtilde).indicator (1 : ℝ × ℝ → ℝ)) hint_prod]
    have houter :
        (∫ φ₁ in Iphi, ∫ φ₂ in Iphi,
            (effectiveInterfererEvent Dtilde).indicator (1 : ℝ × ℝ → ℝ) (φ₁, φ₂)) =
          ∫ φ₁ in (-Real.pi / 3)..(Real.pi / 3),
            ∫ φ₂ in Iphi,
              (effectiveInterfererEvent Dtilde).indicator (1 : ℝ × ℝ → ℝ) (φ₁, φ₂) := by
      rw [intervalIntegral_eq_setIntegral_Icc hpi_le]
    rw [houter]
    refine intervalIntegral.integral_congr fun φ₁ _ => ?_
    rw [intervalIntegral_eq_setIntegral_Icc hpi_le]
    refine setIntegral_congr_fun measurableSet_Icc fun φ₂ _ => ?_
    simp [effectiveInterfererEvent_def, spatialFreq_def, Set.indicator]
  -- Step 2: Substitute `x = sin φ₁` and `y = sin φ₂`.
  have hxy_iter :
      (∫ φ₁ in (-Real.pi / 3)..(Real.pi / 3),
        ∫ φ₂ in (-Real.pi / 3)..(Real.pi / 3),
          if |Dtilde * (Real.sin φ₁ - Real.sin φ₂)| ≤ 1 then (1 : ℝ) else 0) =
      ∫ x in (-Real.sqrt 3 / 2)..(Real.sqrt 3 / 2),
        ∫ y in (-Real.sqrt 3 / 2)..(Real.sqrt 3 / 2),
          (if |Dtilde * (x - y)| ≤ 1 then (1 : ℝ) else 0) /
            (Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2)) := by
    rw [integral_sin_subst fun x =>
      ∫ φ₂ in (-Real.pi / 3)..(Real.pi / 3),
        if |Dtilde * (x - Real.sin φ₂)| ≤ 1 then (1 : ℝ) else 0]
    refine intervalIntegral.integral_congr fun x _ => ?_
    rw [integral_sin_subst fun y => if |Dtilde * (x - y)| ≤ 1 then (1 : ℝ) else 0,
      ← intervalIntegral.integral_div]
    refine intervalIntegral.integral_congr fun y _ => ?_
    rw [div_div, mul_comm (Real.sqrt (1 - y ^ 2))]
  -- Step 3: Swap `x` and `y` via Fubini and substitute `z = Dtilde * (x - y)`.
  have hswap1 :
      (∫ x in (-Real.sqrt 3 / 2)..(Real.sqrt 3 / 2),
        ∫ y in (-Real.sqrt 3 / 2)..(Real.sqrt 3 / 2),
          (if |Dtilde * (x - y)| ≤ 1 then (1 : ℝ) else 0) /
            (Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2))) =
      ∫ y in (-Real.sqrt 3 / 2)..(Real.sqrt 3 / 2),
        ∫ x in (-Real.sqrt 3 / 2)..(Real.sqrt 3 / 2),
          (if |Dtilde * (x - y)| ≤ 1 then (1 : ℝ) else 0) /
            (Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2)) := by
    have h1 := integrableOn_ind_kernel Dtilde
    have h2 :
        Integrable
          (Function.uncurry fun x y =>
            (if |Dtilde * (x - y)| ≤ 1 then (1 : ℝ) else 0) /
              (Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2)))
          ((volume.restrict J).prod (volume.restrict J)) := by
      rw [Measure.prod_restrict]
      exact h1
    have hswap := integral_integral_swap h2
    rw [intervalIntegral_eq_setIntegral_Icc ha_le, intervalIntegral_eq_setIntegral_Icc ha_le]
    convert hswap using 1
    · refine setIntegral_congr_fun measurableSet_Icc fun x _ => ?_
      rw [intervalIntegral_eq_setIntegral_Icc ha_le]
    · refine setIntegral_congr_fun measurableSet_Icc fun y _ => ?_
      rw [intervalIntegral_eq_setIntegral_Icc ha_le]
  let R : ℝ := Real.sqrt 3 * Dtilde
  have hR_le : -R ≤ R := by
    have : 0 ≤ R := mul_nonneg (Real.sqrt_nonneg 3) hD.le
    linarith
  have hz_inner :
      (∫ y in (-Real.sqrt 3 / 2)..(Real.sqrt 3 / 2),
        ∫ x in (-Real.sqrt 3 / 2)..(Real.sqrt 3 / 2),
          (if |Dtilde * (x - y)| ≤ 1 then (1 : ℝ) else 0) /
            (Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2))) =
      (1 / Dtilde) *
        ∫ y in (-Real.sqrt 3 / 2)..(Real.sqrt 3 / 2),
          ∫ z in (-R)..R,
            if z ∈ Icc (Dtilde * (-Real.sqrt 3 / 2 - y)) (Dtilde * (Real.sqrt 3 / 2 - y)) then
              (if |z| ≤ 1 then (1 : ℝ) else 0) /
                (Real.sqrt (1 - (z / Dtilde + y) ^ 2) * Real.sqrt (1 - y ^ 2))
            else
              0 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [uIcc_of_le ha_le] at hy
    let G : ℝ → ℝ := fun z =>
      (if |z| ≤ 1 then (1 : ℝ) else 0) /
        (Real.sqrt (1 - (z / Dtilde + y) ^ 2) * Real.sqrt (1 - y ^ 2))
    have hcomp :
        (∫ x in (-Real.sqrt 3 / 2)..(Real.sqrt 3 / 2),
          (if |Dtilde * (x - y)| ≤ 1 then (1 : ℝ) else 0) /
            (Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2))) =
        (1 / Dtilde) *
          ∫ z in (Dtilde * (-Real.sqrt 3 / 2) - Dtilde * y)..
              (Dtilde * (Real.sqrt 3 / 2) - Dtilde * y), G z := by
      have hcongr_lhs :
          (∫ x in (-Real.sqrt 3 / 2)..(Real.sqrt 3 / 2),
            (if |Dtilde * (x - y)| ≤ 1 then (1 : ℝ) else 0) /
              (Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2))) =
          ∫ x in (-Real.sqrt 3 / 2)..(Real.sqrt 3 / 2), G (Dtilde * x - Dtilde * y) := by
        refine intervalIntegral.integral_congr fun x _ => ?_
        dsimp [G]
        have harg : Dtilde * x - Dtilde * y = Dtilde * (x - y) := by ring
        have hdiv : Dtilde * (x - y) / Dtilde + y = x := by
          field_simp [hD.ne']
          ring
        rw [harg, hdiv]
      have hsub := intervalIntegral.integral_comp_mul_sub G hD.ne' (Dtilde * y)
        (a := -Real.sqrt 3 / 2) (b := Real.sqrt 3 / 2)
      rw [hcongr_lhs, hsub, smul_eq_mul, one_div]
    rw [hcomp]
    congr 1
    set u := Dtilde * (-Real.sqrt 3 / 2 - y)
    set v := Dtilde * (Real.sqrt 3 / 2 - y)
    have hlim1 : Dtilde * (-Real.sqrt 3 / 2) - Dtilde * y = u := by dsimp [u]; ring
    have hlim2 : Dtilde * (Real.sqrt 3 / 2) - Dtilde * y = v := by dsimp [v]; ring
    have huv : u ≤ v := mul_le_mul_of_nonneg_left (by linarith) hD.le
    have hu_lo : -R ≤ u := by
      dsimp [R, u]
      nlinarith [hy.2]
    have hv_hi : v ≤ R := by
      dsimp [R, v]
      nlinarith [hy.1]
    rw [hlim1, hlim2, intervalIntegral_eq_setIntegral_Icc huv,
      intervalIntegral_eq_setIntegral_Icc hR_le]
    have hsub_icc : Icc u v ⊆ Icc (-R) R := Icc_subset_Icc hu_lo hv_hi
    have hind_eq :
        (fun z => if z ∈ Icc u v then G z else 0) = (Icc u v).indicator G := by
      funext z
      simp [Set.indicator]
    rw [hind_eq, setIntegral_indicator measurableSet_Icc, inter_eq_right.mpr hsub_icc]
  -- Step 4: Swap `y` and `z` via Fubini and collapse the `y`-limits.
  have hswap2 :
      (∫ y in (-Real.sqrt 3 / 2)..(Real.sqrt 3 / 2),
        ∫ z in (-R)..R,
          if z ∈ Icc (Dtilde * (-Real.sqrt 3 / 2 - y)) (Dtilde * (Real.sqrt 3 / 2 - y)) then
            (if |z| ≤ 1 then (1 : ℝ) else 0) /
              (Real.sqrt (1 - (z / Dtilde + y) ^ 2) * Real.sqrt (1 - y ^ 2))
          else
            0) =
      ∫ z in (-R)..R,
        ∫ y in (-Real.sqrt 3 / 2)..(Real.sqrt 3 / 2),
          if z ∈ Icc (Dtilde * (-Real.sqrt 3 / 2 - y)) (Dtilde * (Real.sqrt 3 / 2 - y)) then
            (if |z| ≤ 1 then (1 : ℝ) else 0) /
              (Real.sqrt (1 - (z / Dtilde + y) ^ 2) * Real.sqrt (1 - y ^ 2))
          else
            0 := by
    have h1 := integrableOn_z_y_kernel hD
    have h2 :
        Integrable
          (Function.uncurry fun y z =>
            if z ∈ Icc (Dtilde * (-Real.sqrt 3 / 2 - y)) (Dtilde * (Real.sqrt 3 / 2 - y)) then
              (if |z| ≤ 1 then (1 : ℝ) else 0) /
                (Real.sqrt (1 - (z / Dtilde + y) ^ 2) * Real.sqrt (1 - y ^ 2))
            else
              0)
          ((volume.restrict J).prod (volume.restrict (Icc (-R) R))) := by
      rw [Measure.prod_restrict]
      exact h1
    have hswap := integral_integral_swap h2
    rw [intervalIntegral_eq_setIntegral_Icc ha_le, intervalIntegral_eq_setIntegral_Icc hR_le]
    convert hswap using 1
    · refine setIntegral_congr_fun measurableSet_Icc fun y _ => ?_
      rw [intervalIntegral_eq_setIntegral_Icc hR_le]
    · refine setIntegral_congr_fun measurableSet_Icc fun z _ => ?_
      rw [intervalIntegral_eq_setIntegral_Icc ha_le]
  -- Step 5: Assemble `normalizedSeparationDensity` and restrict `z` to `[-1, 1]`.
  rw [hprob_iter, hxy_iter, hswap1, hz_inner, hswap2]
  have hassemble :
      (c ^ 2 *
        ((1 / Dtilde) *
          ∫ z in (-R)..R,
            ∫ y in (-Real.sqrt 3 / 2)..(Real.sqrt 3 / 2),
              if z ∈ Icc (Dtilde * (-Real.sqrt 3 / 2 - y)) (Dtilde * (Real.sqrt 3 / 2 - y)) then
                (if |z| ≤ 1 then (1 : ℝ) else 0) /
                  (Real.sqrt (1 - (z / Dtilde + y) ^ 2) * Real.sqrt (1 - y ^ 2))
              else
                0)) =
      ∫ z in (-R)..R,
        (if |z| ≤ 1 then (1 : ℝ) else 0) * normalizedSeparationDensity Dtilde z := by
    rw [← mul_assoc, mul_comm (c ^ 2) (1 / Dtilde), ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun z _ => z_y_inner_integral_eq hD z
  rw [hassemble]
  -- Truncate `[-R, R]` to `[-1, 1]`.
  rw [intervalIntegral_eq_setIntegral_Icc hR_le,
    intervalIntegral_eq_setIntegral_Icc (by norm_num : (-1 : ℝ) ≤ 1)]
  have h1_eq :
      (∫ z in Icc (-R) R, (if |z| ≤ 1 then (1 : ℝ) else 0) * normalizedSeparationDensity Dtilde z) =
        ∫ z in Icc (-R) R, (Icc (-1 : ℝ) 1).indicator (normalizedSeparationDensity Dtilde) z := by
    refine setIntegral_congr_fun measurableSet_Icc fun z _ => ?_
    by_cases hz1 : |z| ≤ 1
    · have hm : z ∈ Icc (-1 : ℝ) 1 := abs_le.mp hz1
      simp [hz1, Set.indicator_of_mem hm]
    · have hm : z ∉ Icc (-1 : ℝ) 1 := fun h => hz1 (abs_le.mpr h)
      simp [hz1, Set.indicator_of_notMem hm]
  rw [h1_eq, ← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Icc]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  by_cases hz1 : z ∈ Icc (-1 : ℝ) 1
  · rw [Set.indicator_of_mem hz1]
    by_cases hzR : z ∈ Icc (-R) R
    · rw [Set.indicator_of_mem hzR, Set.indicator_of_mem hz1]
    · rw [Set.indicator_of_notMem hzR, normalizedSeparationDensity_def]
      have hgt : ¬(|z| ≤ Real.sqrt 3 * Dtilde) := by
        intro hle
        exact hzR (abs_le.mp hle)
      simp [hgt]
  · rw [Set.indicator_of_notMem hz1, indicator_apply_eq_zero]
    intro _
    exact Set.indicator_of_notMem hz1 _

/-! ### Closed-Form Value at `z = 0` and Asymptotic Bound (Proposition 1) -/

private lemma hasDerivAt_artanh_on_Ioo {y : ℝ} (hy : y ∈ Ioo (-1) 1) :
    HasDerivAt Real.artanh (1 / (1 - y ^ 2)) y := by
  have h1 : 0 < 1 + y := by linarith [hy.1]
  have h2 : 0 < 1 - y := by linarith [hy.2]
  have hlog :
      HasDerivAt (fun x => (1 / 2 : ℝ) * Real.log ((1 + x) / (1 - x)))
        ((1 / 2 : ℝ) *
          ((((1 : ℝ) * (1 - y) - (1 + y) * (-1)) / (1 - y) ^ 2) / ((1 + y) / (1 - y))))
        y := by
    have hd1 : HasDerivAt (fun x => 1 + x) 1 y := (hasDerivAt_id y).const_add (1 : ℝ)
    have hd2 : HasDerivAt (fun x => 1 - x) (-1) y := by
      simpa [sub_eq_add_neg] using (hasDerivAt_id y).neg.const_add (1 : ℝ)
    have hq : HasDerivAt (fun x => (1 + x) / (1 - x))
        (((1 : ℝ) * (1 - y) - (1 + y) * (-1)) / (1 - y) ^ 2) y :=
      hd1.div hd2 h2.ne'
    have hlogq : HasDerivAt (fun x => Real.log ((1 + x) / (1 - x)))
        ((((1 : ℝ) * (1 - y) - (1 + y) * (-1)) / (1 - y) ^ 2) / ((1 + y) / (1 - y))) y := by
      simpa [div_eq_mul_inv] using hq.log (div_pos h1 h2).ne'
    exact hlogq.const_mul (1 / 2 : ℝ)
  have hcongr : Real.artanh =ᶠ[𝓝 y] fun x => (1 / 2 : ℝ) * Real.log ((1 + x) / (1 - x)) := by
    filter_upwards [Ioo_mem_nhds hy.1 hy.2] with x hx
    exact Real.artanh_eq_half_log (Ioo_subset_Icc_self hx)
  refine (hlog.congr_of_eventuallyEq hcongr).congr_deriv ?_
  have hsq : 1 - y ^ 2 ≠ 0 := by nlinarith [hy.1, hy.2]
  field_simp [h1.ne', h2.ne', hsq]
  ring

private lemma artanh_neg {x : ℝ} (hx : x ∈ Icc (-1) 1) :
    Real.artanh (-x) = -Real.artanh x := by
  have hx' : -x ∈ Icc (-1) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  rw [Real.artanh_eq_half_log hx', Real.artanh_eq_half_log hx]
  by_cases h1 : x = 1
  · subst h1; simp
  by_cases h2 : x = -1
  · subst h2; simp
  have hpos1 : 0 < 1 + x := by linarith [lt_of_le_of_ne hx.1 (Ne.symm h2)]
  have hpos2 : 0 < 1 - x := by linarith [lt_of_le_of_ne hx.2 h1]
  have hinv : (1 + -x) / (1 - -x) = ((1 + x) / (1 - x))⁻¹ := by
    field_simp [hpos1.ne', hpos2.ne']
    ring
  rw [hinv, Real.log_inv]
  ring

/-- Fundamental integral identity
$\int_{-\sqrt{3}/2}^{\sqrt{3}/2} \frac{1}{1 - y^2}\,dy = 2\tanh^{-1}(\sqrt{3}/2)$. -/
theorem integral_inv_one_sub_sq_sqrt3_half :
    (∫ y in (-Real.sqrt 3 / 2)..(Real.sqrt 3 / 2), 1 / (1 - y ^ 2)) =
      2 * Real.artanh (Real.sqrt 3 / 2) := by
  have ha_le : -Real.sqrt 3 / 2 ≤ Real.sqrt 3 / 2 := by linarith [Real.sqrt_nonneg 3]
  have hsub : Icc (-Real.sqrt 3 / 2) (Real.sqrt 3 / 2) ⊆ Ioo (-1) 1 := by
    intro y hy
    exact ⟨by linarith [hy.1, sqrt3_half_lt_one], by linarith [hy.2, sqrt3_half_lt_one]⟩
  have hcont :
      ContinuousOn (fun y : ℝ => 1 / (1 - y ^ 2))
        (Icc (-Real.sqrt 3 / 2) (Real.sqrt 3 / 2)) := by
    refine ContinuousOn.div continuousOn_const (by fun_prop) fun y hy => ?_
    have hq := one_sub_sq_ge_quarter hy
    linarith
  have hint :
      IntervalIntegrable (fun y : ℝ => 1 / (1 - y ^ 2)) volume
        (-Real.sqrt 3 / 2) (Real.sqrt 3 / 2) :=
    hcont.intervalIntegrable_of_Icc ha_le
  have hderiv :
      ∀ y ∈ uIcc (-Real.sqrt 3 / 2) (Real.sqrt 3 / 2),
        HasDerivAt Real.artanh (1 / (1 - y ^ 2)) y := by
    intro y hy
    rw [uIcc_of_le ha_le] at hy
    exact hasDerivAt_artanh_on_Ioo (hsub hy)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hmem : Real.sqrt 3 / 2 ∈ Icc (-1 : ℝ) 1 :=
    ⟨by linarith [Real.sqrt_nonneg 3], sqrt3_half_lt_one.le⟩
  rw [show (-Real.sqrt 3 / 2 : ℝ) = -(Real.sqrt 3 / 2) by ring, artanh_neg hmem]
  ring

/-- Closed-form value of the convolution PDF at $z = 0$:
$f_{\Theta_{\ell,k}}^{(M)}(0) =
\frac{9}{2\tilde{D}\pi^2}\tanh^{-1}\!\left(\frac{\sqrt{3}}{2}\right)$
(Section II, eq. (12)). -/
theorem normalizedSeparationDensity_zero {Dtilde : ℝ} (hD : 0 < Dtilde) :
    normalizedSeparationDensity Dtilde 0 =
      (9 / (2 * Dtilde * Real.pi ^ 2)) * Real.artanh (Real.sqrt 3 / 2) := by
  rw [normalizedSeparationDensity_def]
  have h0 : |(0 : ℝ)| ≤ Real.sqrt 3 * Dtilde := by
    rw [abs_zero]
    exact mul_nonneg (Real.sqrt_nonneg 3) hD.le
  rw [ite_eq_left_iff.mpr (fun h => False.elim (h h0))]
  have hlo : densityLowerBound Dtilde 0 = -Real.sqrt 3 / 2 := by
    rw [densityLowerBound_def, zero_div, sub_zero, max_self]
  have hhi : densityUpperBound Dtilde 0 = Real.sqrt 3 / 2 := by
    rw [densityUpperBound_def, zero_div, sub_zero, min_self]
  rw [hlo, hhi]
  have hcongr :
      (∫ y in (-Real.sqrt 3 / 2)..(Real.sqrt 3 / 2),
        1 / (Real.sqrt (1 - (0 / Dtilde + y) ^ 2) * Real.sqrt (1 - y ^ 2))) =
      ∫ y in (-Real.sqrt 3 / 2)..(Real.sqrt 3 / 2), 1 / (1 - y ^ 2) := by
    refine intervalIntegral.integral_congr fun y hy => ?_
    have ha_le : -Real.sqrt 3 / 2 ≤ Real.sqrt 3 / 2 := by linarith [Real.sqrt_nonneg 3]
    rw [uIcc_of_le ha_le] at hy
    have hq : 0 ≤ 1 - y ^ 2 := by linarith [one_sub_sq_ge_quarter hy]
    rw [zero_div, zero_add, Real.mul_self_sqrt hq]
  rw [hcongr, integral_inv_one_sub_sq_sqrt3_half]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hD.ne', hpi]
  ring

private lemma density_kernel_lip_bound {u y : ℝ}
    (hy : y ∈ Icc (-Real.sqrt 3 / 2) (Real.sqrt 3 / 2))
    (huy : u + y ∈ Icc (-Real.sqrt 3 / 2) (Real.sqrt 3 / 2)) :
    |1 / (Real.sqrt (1 - (u + y) ^ 2) * Real.sqrt (1 - y ^ 2)) - 1 / (1 - y ^ 2)| ≤
      16 * |u| := by
  have hs1 : (1 : ℝ) / 2 ≤ Real.sqrt (1 - (u + y) ^ 2) := sqrt_one_sub_sq_ge_half huy
  have hs2 : (1 : ℝ) / 2 ≤ Real.sqrt (1 - y ^ 2) := sqrt_one_sub_sq_ge_half hy
  have hq1 : (1 : ℝ) / 4 ≤ 1 - (u + y) ^ 2 := one_sub_sq_ge_quarter huy
  have hq2 : (1 : ℝ) / 4 ≤ 1 - y ^ 2 := one_sub_sq_ge_quarter hy
  have hsqrt_id : Real.sqrt (1 - y ^ 2) * Real.sqrt (1 - y ^ 2) = 1 - y ^ 2 :=
    Real.mul_self_sqrt (by linarith)
  have hdiff_id :
      1 / (Real.sqrt (1 - (u + y) ^ 2) * Real.sqrt (1 - y ^ 2)) - 1 / (1 - y ^ 2) =
        (Real.sqrt (1 - y ^ 2) - Real.sqrt (1 - (u + y) ^ 2)) /
          (Real.sqrt (1 - (u + y) ^ 2) * (1 - y ^ 2)) := by
    have hs1_ne : Real.sqrt (1 - (u + y) ^ 2) ≠ 0 := by linarith
    have hs2_ne : Real.sqrt (1 - y ^ 2) ≠ 0 := by linarith
    have h1eq :
        1 / (Real.sqrt (1 - (u + y) ^ 2) * Real.sqrt (1 - y ^ 2)) - 1 / (1 - y ^ 2) =
          1 / (Real.sqrt (1 - (u + y) ^ 2) * Real.sqrt (1 - y ^ 2)) -
            1 / (Real.sqrt (1 - y ^ 2) * Real.sqrt (1 - y ^ 2)) := by
      rw [hsqrt_id]
    rw [h1eq]
    field_simp [hs1_ne, hs2_ne]
    rw [Real.sq_sqrt (by linarith)]
  have hrad_diff :
      |Real.sqrt (1 - y ^ 2) - Real.sqrt (1 - (u + y) ^ 2)| ≤ 2 * |u| := by
    have hmul :
        (Real.sqrt (1 - y ^ 2) - Real.sqrt (1 - (u + y) ^ 2)) *
            (Real.sqrt (1 - y ^ 2) + Real.sqrt (1 - (u + y) ^ 2)) =
          u * (u + 2 * y) := by
      have hs1_sq : Real.sqrt (1 - (u + y) ^ 2) ^ 2 = 1 - (u + y) ^ 2 :=
        Real.sq_sqrt (by linarith)
      have hs2_sq : Real.sqrt (1 - y ^ 2) ^ 2 = 1 - y ^ 2 :=
        Real.sq_sqrt (by linarith)
      calc
        (Real.sqrt (1 - y ^ 2) - Real.sqrt (1 - (u + y) ^ 2)) *
            (Real.sqrt (1 - y ^ 2) + Real.sqrt (1 - (u + y) ^ 2))
          = Real.sqrt (1 - y ^ 2) ^ 2 - Real.sqrt (1 - (u + y) ^ 2) ^ 2 := by ring
        _ = (1 - y ^ 2) - (1 - (u + y) ^ 2) := by rw [hs1_sq, hs2_sq]
        _ = u * (u + 2 * y) := by ring
    have hsum_pos : 0 < Real.sqrt (1 - y ^ 2) + Real.sqrt (1 - (u + y) ^ 2) := by linarith
    have hsum_ge1 : (1 : ℝ) ≤ Real.sqrt (1 - y ^ 2) + Real.sqrt (1 - (u + y) ^ 2) := by linarith
    have hu_y_sum : |u + 2 * y| ≤ 2 := by
      have huy_abs : |u + y| ≤ Real.sqrt 3 / 2 :=
        abs_le.mpr ⟨by linarith [huy.1], by linarith [huy.2]⟩
      have hy_abs : |y| ≤ Real.sqrt 3 / 2 :=
        abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
      have htri : |u + 2 * y| ≤ |u + y| + |y| := by
        simpa [two_mul, add_assoc] using abs_add_le (u + y) y
      linarith [sqrt3_half_lt_one]
    have heq :
        |Real.sqrt (1 - y ^ 2) - Real.sqrt (1 - (u + y) ^ 2)| =
          |u * (u + 2 * y)| / |Real.sqrt (1 - y ^ 2) + Real.sqrt (1 - (u + y) ^ 2)| := by
      rw [← abs_div]
      congr 1
      field_simp [hsum_pos.ne']
      linarith [hmul]
    rw [heq, abs_mul, abs_of_pos hsum_pos]
    calc
      |u| * |u + 2 * y| / (Real.sqrt (1 - y ^ 2) + Real.sqrt (1 - (u + y) ^ 2))
        ≤ |u| * 2 / 1 := by
          refine div_le_div₀ (by positivity) ?_ zero_lt_one hsum_ge1
          exact mul_le_mul_of_nonneg_left hu_y_sum (abs_nonneg u)
      _ = 2 * |u| := by ring
  have hden_prod_ge : (1 : ℝ) / 8 ≤ |Real.sqrt (1 - (u + y) ^ 2) * (1 - y ^ 2)| := by
    rw [abs_of_nonneg (by positivity)]
    nlinarith
  rw [hdiff_id, abs_div]
  calc
    |Real.sqrt (1 - y ^ 2) - Real.sqrt (1 - (u + y) ^ 2)| /
        |Real.sqrt (1 - (u + y) ^ 2) * (1 - y ^ 2)|
      ≤ (2 * |u|) / ((1 : ℝ) / 8) :=
        div_le_div₀ (by positivity) hrad_diff (by norm_num) hden_prod_ge
    _ = 16 * |u| := by ring

private lemma density_uniform_error_bound {Dtilde z : ℝ} (hD : 2 ≤ Dtilde) (hz : |z| ≤ 1) :
    |Dtilde * normalizedSeparationDensity Dtilde z -
        (9 / (2 * Real.pi ^ 2)) * Real.artanh (Real.sqrt 3 / 2)| ≤
      81 / (Real.pi ^ 2 * Dtilde) := by
  have hD_pos : 0 < Dtilde := by linarith
  have hsqrt3_gt1 : (1 : ℝ) < Real.sqrt 3 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]
  have hz_supp : |z| ≤ Real.sqrt 3 * Dtilde := by nlinarith
  have hbounds := (densityBounds_le_iff hD_pos).mpr hz_supp
  set a := -Real.sqrt 3 / 2
  set b := Real.sqrt 3 / 2
  set L := densityLowerBound Dtilde z
  set U := densityUpperBound Dtilde z
  set u := z / Dtilde
  have ha_le_L : a ≤ L := le_max_left _ _
  have hU_le_b : U ≤ b := min_le_left _ _
  have hL_le_b : L ≤ b := hbounds.trans hU_le_b
  have ha_le_U : a ≤ U := ha_le_L.trans hbounds
  let F : ℝ → ℝ := fun y => 1 / (Real.sqrt (1 - (u + y) ^ 2) * Real.sqrt (1 - y ^ 2))
  let G : ℝ → ℝ := fun y => 1 / (1 - y ^ 2)
  have hF_cont : ContinuousOn F (Icc L U) := by
    refine ContinuousOn.div continuousOn_const ?_ ?_
    · exact Continuous.continuousOn (by fun_prop)
    · intro y hy
      have hy_J : y ∈ Icc a b := ⟨ha_le_L.trans hy.1, hy.2.trans hU_le_b⟩
      have huy_J : u + y ∈ Icc a b := by
        have hL_ge : -Real.sqrt 3 / 2 - z / Dtilde ≤ y :=
          (le_max_right _ _).trans hy.1
        have hU_le : y ≤ Real.sqrt 3 / 2 - z / Dtilde :=
          hy.2.trans (min_le_right _ _)
        exact ⟨by dsimp [a, u]; linarith, by dsimp [b, u]; linarith⟩
      have hs1 := sqrt_one_sub_sq_ge_half huy_J
      have hs2 := sqrt_one_sub_sq_ge_half hy_J
      nlinarith
  have hG_cont : ContinuousOn G (Icc a b) := by
    refine ContinuousOn.div continuousOn_const (by fun_prop) fun y hy => ?_
    linarith [one_sub_sq_ge_quarter hy]
  have hF_int : IntervalIntegrable F volume L U := hF_cont.intervalIntegrable_of_Icc hbounds
  have hG_int_LU : IntervalIntegrable G volume L U :=
    (hG_cont.mono (Icc_subset_Icc ha_le_L hU_le_b)).intervalIntegrable_of_Icc hbounds
  have hG_int_aL : IntervalIntegrable G volume a L :=
    (hG_cont.mono (Icc_subset_Icc le_rfl hL_le_b)).intervalIntegrable_of_Icc ha_le_L
  have hG_int_Ub : IntervalIntegrable G volume U b :=
    (hG_cont.mono (Icc_subset_Icc ha_le_U le_rfl)).intervalIntegrable_of_Icc hU_le_b
  have hG_split :
      (∫ y in a..b, G y) = (∫ y in a..L, G y) + (∫ y in L..U, G y) + (∫ y in U..b, G y) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals hG_int_aL hG_int_LU
    have hG_int_aU : IntervalIntegrable G volume a U := hG_int_aL.trans hG_int_LU
    have h2 := intervalIntegral.integral_add_adjacent_intervals hG_int_aU hG_int_Ub
    linarith
  have h_diff_int :
      |(∫ y in L..U, F y) - (∫ y in a..b, G y)| ≤
        |∫ y in L..U, (F y - G y)| + |∫ y in a..L, G y| + |∫ y in U..b, G y| := by
    have hsub : (∫ y in L..U, F y) - (∫ y in L..U, G y) = ∫ y in L..U, (F y - G y) :=
      (intervalIntegral.integral_sub hF_int hG_int_LU).symm
    have hrew :
        (∫ y in L..U, F y) - (∫ y in a..b, G y) =
          (∫ y in L..U, (F y - G y)) - ((∫ y in a..L, G y) + (∫ y in U..b, G y)) := by
      rw [hG_split, ← hsub]
      ring
    rw [hrew]
    have h1 := abs_sub (∫ y in L..U, (F y - G y)) ((∫ y in a..L, G y) + (∫ y in U..b, G y))
    have h2 := abs_add_le (∫ y in a..L, G y) (∫ y in U..b, G y)
    linarith
  have h_main : |∫ y in L..U, (F y - G y)| ≤ 28 * |u| := by
    have hsqrt3_le : Real.sqrt 3 ≤ (7 : ℝ) / 4 := by
      have hsq : Real.sqrt 3 ^ 2 ≤ ((7 : ℝ) / 4) ^ 2 := by
        rw [Real.sq_sqrt (by norm_num)]
        norm_num
      nlinarith [Real.sqrt_nonneg 3]
    calc
      |∫ y in L..U, (F y - G y)| ≤ ∫ y in L..U, |F y - G y| :=
        intervalIntegral.abs_integral_le_integral_abs hbounds
      _ ≤ ∫ _ in L..U, (16 * |u| : ℝ) := by
        refine intervalIntegral.integral_mono_on hbounds
          ((ContinuousOn.abs (hF_cont.sub
            (hG_cont.mono (Icc_subset_Icc ha_le_L hU_le_b)))).intervalIntegrable_of_Icc hbounds)
          intervalIntegrable_const fun y hy => ?_
        have hy_J : y ∈ Icc a b := ⟨ha_le_L.trans hy.1, hy.2.trans hU_le_b⟩
        have huy_J : u + y ∈ Icc a b := by
          have hyL := le_trans (le_max_right _ _) hy.1
          have hyU := le_trans hy.2 (min_le_right _ _)
          exact ⟨by dsimp [a, u]; linarith, by dsimp [b, u]; linarith⟩
        exact density_kernel_lip_bound hy_J huy_J
      _ = (U - L) * (16 * |u|) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
      _ ≤ (7 / 4 : ℝ) * (16 * |u|) := by
        have hlen : U - L ≤ 7 / 4 := by
          have h1 : b - a = Real.sqrt 3 := by dsimp [a, b]; ring
          have h2 : U - L ≤ b - a := by linarith
          linarith
        nlinarith [abs_nonneg u]
      _ = 28 * |u| := by ring
  have h_left : |∫ y in a..L, G y| ≤ 4 * |u| := by
    have hnonneg : 0 ≤ ∫ y in a..L, G y :=
      intervalIntegral.integral_nonneg ha_le_L fun y hy =>
        div_nonneg zero_le_one (by linarith [one_sub_sq_ge_quarter ⟨hy.1, hy.2.trans hL_le_b⟩])
    rw [abs_of_nonneg hnonneg]
    calc
      ∫ y in a..L, G y ≤ ∫ _ in a..L, (4 : ℝ) := by
        refine intervalIntegral.integral_mono_on ha_le_L hG_int_aL
          intervalIntegrable_const fun y hy => ?_
        have hq := one_sub_sq_ge_quarter ⟨hy.1, hy.2.trans hL_le_b⟩
        dsimp [G]
        rw [div_le_iff₀ (by linarith)]
        linarith
      _ = (L - a) * 4 := by rw [intervalIntegral.integral_const, smul_eq_mul]
      _ ≤ |u| * 4 := by
        have hLa : L - a ≤ |u| := by
          dsimp [L, a, u]
          rw [densityLowerBound_def]
          have h1 : -Real.sqrt 3 / 2 - -Real.sqrt 3 / 2 ≤ |z / Dtilde| := by
            rw [sub_self]
            exact abs_nonneg _
          have h2 : (-Real.sqrt 3 / 2 - z / Dtilde) - -Real.sqrt 3 / 2 ≤ |z / Dtilde| := by
            rw [show (-Real.sqrt 3 / 2 - z / Dtilde) - -Real.sqrt 3 / 2 = -(z / Dtilde) by ring]
            exact neg_le_abs _
          rcases max_cases (-Real.sqrt 3 / 2) (-Real.sqrt 3 / 2 - z / Dtilde) with
            ⟨hmax, _⟩ | ⟨hmax, _⟩
          · rw [hmax]; exact h1
          · rw [hmax]; exact h2
        nlinarith
      _ = 4 * |u| := by ring
  have h_right : |∫ y in U..b, G y| ≤ 4 * |u| := by
    have hnonneg : 0 ≤ ∫ y in U..b, G y :=
      intervalIntegral.integral_nonneg hU_le_b fun y hy =>
        div_nonneg zero_le_one (by linarith [one_sub_sq_ge_quarter ⟨ha_le_U.trans hy.1, hy.2⟩])
    rw [abs_of_nonneg hnonneg]
    calc
      ∫ y in U..b, G y ≤ ∫ _ in U..b, (4 : ℝ) := by
        refine intervalIntegral.integral_mono_on hU_le_b hG_int_Ub
          intervalIntegrable_const fun y hy => ?_
        have hq := one_sub_sq_ge_quarter ⟨ha_le_U.trans hy.1, hy.2⟩
        dsimp [G]
        rw [div_le_iff₀ (by linarith)]
        linarith
      _ = (b - U) * 4 := by rw [intervalIntegral.integral_const, smul_eq_mul]
      _ ≤ |u| * 4 := by
        have hbU : b - U ≤ |u| := by
          dsimp [b, U, u]
          rw [densityUpperBound_def]
          have h1 : Real.sqrt 3 / 2 - Real.sqrt 3 / 2 ≤ |z / Dtilde| := by
            rw [sub_self]
            exact abs_nonneg _
          have h2 : Real.sqrt 3 / 2 - (Real.sqrt 3 / 2 - z / Dtilde) ≤ |z / Dtilde| := by
            rw [show Real.sqrt 3 / 2 - (Real.sqrt 3 / 2 - z / Dtilde) = z / Dtilde by ring]
            exact le_abs_self _
          rcases min_cases (Real.sqrt 3 / 2) (Real.sqrt 3 / 2 - z / Dtilde) with
            ⟨hmin, _⟩ | ⟨hmin, _⟩
          · rw [hmin]; exact h1
          · rw [hmin]; exact h2
        nlinarith
      _ = 4 * |u| := by ring
  have h_int_bound : |(∫ y in L..U, F y) - 2 * Real.artanh (Real.sqrt 3 / 2)| ≤ 36 / Dtilde := by
    have h_ab : (∫ y in a..b, G y) = 2 * Real.artanh (Real.sqrt 3 / 2) :=
      integral_inv_one_sub_sq_sqrt3_half
    have hu_le : |u| ≤ 1 / Dtilde := by
      dsimp [u]
      rw [abs_div, abs_of_pos hD_pos]
      exact div_le_div_of_nonneg_right hz hD_pos.le
    calc
      |(∫ y in L..U, F y) - 2 * Real.artanh (Real.sqrt 3 / 2)|
        = |(∫ y in L..U, F y) - (∫ y in a..b, G y)| := by rw [h_ab]
      _ ≤ |∫ y in L..U, (F y - G y)| + |∫ y in a..L, G y| + |∫ y in U..b, G y| := h_diff_int
      _ ≤ 28 * |u| + 4 * |u| + 4 * |u| := by linarith
      _ = 36 * |u| := by ring
      _ ≤ 36 / Dtilde := by
        rw [div_eq_mul_inv]
        nlinarith [show |u| ≤ Dtilde⁻¹ by simpa [one_div] using hu_le]
  have hrew :
      Dtilde * normalizedSeparationDensity Dtilde z -
          (9 / (2 * Real.pi ^ 2)) * Real.artanh (Real.sqrt 3 / 2) =
        (9 / (4 * Real.pi ^ 2)) * ((∫ y in L..U, F y) - 2 * Real.artanh (Real.sqrt 3 / 2)) := by
    rw [normalizedSeparationDensity_def, ite_eq_left_iff.mpr (fun h => False.elim (h hz_supp))]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    dsimp [L, U, F, u]
    field_simp [hD_pos.ne', hpi]
    ring
  rw [hrew, abs_mul, abs_of_nonneg (by positivity)]
  calc
    (9 / (4 * Real.pi ^ 2)) * |(∫ y in L..U, F y) - 2 * Real.artanh (Real.sqrt 3 / 2)|
      ≤ (9 / (4 * Real.pi ^ 2)) * (36 / Dtilde) :=
        mul_le_mul_of_nonneg_left h_int_bound (by positivity)
    _ = 81 / (Real.pi ^ 2 * Dtilde) := by
        have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
        field_simp [hD_pos.ne', hpi]
        ring

private lemma intervalIntegrable_normalizedSeparationDensity {Dtilde : ℝ} (hD : 0 < Dtilde) :
    IntervalIntegrable (normalizedSeparationDensity Dtilde) volume (-1) 1 := by
  let R : ℝ := Real.sqrt 3 * Dtilde
  let J : Set ℝ := Icc (-Real.sqrt 3 / 2) (Real.sqrt 3 / 2)
  have h1 := integrableOn_z_y_kernel hD
  let K : ℝ → ℝ → ℝ := fun z y =>
    if z ∈ Icc (Dtilde * (-Real.sqrt 3 / 2 - y)) (Dtilde * (Real.sqrt 3 / 2 - y)) then
      (if |z| ≤ 1 then (1 : ℝ) else 0) /
        (Real.sqrt (1 - (z / Dtilde + y) ^ 2) * Real.sqrt (1 - y ^ 2))
    else
      0
  have h2 :
      Integrable (Function.uncurry K)
        ((volume.restrict (Icc (-R) R)).prod (volume.restrict J)) := by
    rw [Measure.prod_restrict]
    exact h1.swap
  have hint_prod : Integrable (fun z => ∫ y in J, K z y) (volume.restrict (Icc (-R) R)) :=
    h2.integral_prod_left
  have houter :
      IntegrableOn (fun z => (1 / Dtilde) * (3 / (2 * Real.pi)) ^ 2 * ∫ y in J, K z y)
        (Icc (-R) R) volume :=
    hint_prod.const_mul ((1 / Dtilde) * (3 / (2 * Real.pi)) ^ 2)
  have h_eq :
      ∀ z ∈ Icc (-R) R,
        (1 / Dtilde) * (3 / (2 * Real.pi)) ^ 2 * ∫ y in J, K z y =
          (if |z| ≤ 1 then (1 : ℝ) else 0) * normalizedSeparationDensity Dtilde z := by
    intro z _
    have ha_le : -Real.sqrt 3 / 2 ≤ Real.sqrt 3 / 2 := by linarith [Real.sqrt_nonneg 3]
    have hset :
        (∫ y in J, K z y) =
          ∫ y in (-Real.sqrt 3 / 2)..(Real.sqrt 3 / 2), K z y := by
      rw [← intervalIntegral_eq_setIntegral_Icc ha_le]
    rw [hset]
    exact z_y_inner_integral_eq hD z
  have hinter :
      IntegrableOn
        (fun z => (if |z| ≤ 1 then (1 : ℝ) else 0) * normalizedSeparationDensity Dtilde z)
        (Icc (-R) R) volume :=
    IntegrableOn.congr_fun houter (fun z hz => h_eq z hz) measurableSet_Icc
  have hint_full :
      IntegrableOn (normalizedSeparationDensity Dtilde) (Icc (-1 : ℝ) 1) volume := by
    have hsplit :
        Integrable
          ((Icc (-R) R).indicator
            (fun z => (if |z| ≤ 1 then (1 : ℝ) else 0) * normalizedSeparationDensity Dtilde z))
          volume :=
      (integrable_indicator_iff measurableSet_Icc).mpr hinter
    have heq_all :
        ((Icc (-R) R).indicator
          (fun z => (if |z| ≤ 1 then (1 : ℝ) else 0) * normalizedSeparationDensity Dtilde z)) =
        ((Icc (-1 : ℝ) 1).indicator (normalizedSeparationDensity Dtilde)) := by
      funext z
      by_cases hz1 : z ∈ Icc (-1 : ℝ) 1
      · by_cases hzR : z ∈ Icc (-R) R
        · rw [Set.indicator_of_mem hzR, Set.indicator_of_mem hz1]
          have hle1 : |z| ≤ 1 := abs_le.mpr hz1
          rw [ite_eq_left_iff.mpr (fun h => False.elim (h hle1)), one_mul]
        · rw [Set.indicator_of_notMem hzR, Set.indicator_of_mem hz1,
            normalizedSeparationDensity_def]
          have hgt : ¬(|z| ≤ R) := fun hle => hzR (abs_le.mp hle)
          rw [ite_eq_right_iff.mpr (fun h => False.elim (hgt h))]
      · rw [Set.indicator_of_notMem hz1, indicator_apply_eq_zero]
        intro _
        have hgt1 : ¬(|z| ≤ 1) := fun hle => hz1 (abs_le.mp hle)
        rw [ite_eq_right_iff.mpr (fun h => False.elim (hgt1 h)), zero_mul]
    rw [heq_all, integrable_indicator_iff measurableSet_Icc] at hsplit
    exact hsplit
  rw [intervalIntegrable_iff, uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  exact hint_full.mono_set Ioc_subset_Icc_self

/-- Quantitative asymptotic bound for Proposition 1 (Section II, eqs. (10), (14)):
$\left|p_k - \frac{9}{\tilde{D}\pi^2}\tanh^{-1}\!\left(\frac{\sqrt{3}}{2}\right)\right| \le
\frac{162}{\pi^2\tilde{D}^2}$ for $\tilde{D} \ge 2$. -/
theorem proposition1_asymptotic_bound {Dtilde : ℝ} (hD : 2 ≤ Dtilde) :
    |effectiveInterfererProb Dtilde -
        (9 / (Dtilde * Real.pi ^ 2)) * Real.artanh (Real.sqrt 3 / 2)| ≤
      162 / (Real.pi ^ 2 * Dtilde ^ 2) := by
  have hD_pos : 0 < Dtilde := by linarith
  rw [effectiveInterfererProb_eq_integral hD_pos]
  let C : ℝ := (9 / (2 * Real.pi ^ 2)) * Real.artanh (Real.sqrt 3 / 2)
  have hC_int : (∫ _ in (-1 : ℝ)..1, C / Dtilde) =
      (9 / (Dtilde * Real.pi ^ 2)) * Real.artanh (Real.sqrt 3 / 2) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    dsimp [C]; field_simp [hD_pos.ne', Real.pi_ne_zero]; ring
  have hf_int := intervalIntegrable_normalizedSeparationDensity hD_pos
  have hsub_int := hf_int.sub (intervalIntegrable_const (μ := volume) (c := C / Dtilde))
  rw [← hC_int, ← intervalIntegral.integral_sub hf_int intervalIntegrable_const]
  calc |∫ z in (-1 : ℝ)..1, (normalizedSeparationDensity Dtilde z - C / Dtilde)|
      ≤ ∫ z in (-1 : ℝ)..1, |normalizedSeparationDensity Dtilde z - C / Dtilde| :=
        intervalIntegral.abs_integral_le_integral_abs (by norm_num)
    _ ≤ ∫ _ in (-1 : ℝ)..1, (81 / (Real.pi ^ 2 * Dtilde ^ 2) : ℝ) := by
      refine intervalIntegral.integral_mono_on (by norm_num) hsub_int.abs
        intervalIntegrable_const fun z hz => ?_
      have hbd := density_uniform_error_bound hD (abs_le.mpr hz)
      have hrew : normalizedSeparationDensity Dtilde z - C / Dtilde =
          (Dtilde * normalizedSeparationDensity Dtilde z - C) / Dtilde := by
        field_simp [hD_pos.ne']
      rw [hrew, abs_div, abs_of_pos hD_pos]
      exact (div_le_div_of_nonneg_right hbd hD_pos.le).trans_eq (by
        field_simp [hD_pos.ne', Real.pi_ne_zero])
    _ = 162 / (Real.pi ^ 2 * Dtilde ^ 2) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring

private lemma density_symm_upper_bound {Dtilde z : ℝ} (hD : 128 ≤ Dtilde)
    (hz : z ∈ Icc (0 : ℝ) 1) :
    normalizedSeparationDensity Dtilde z ≤
      (9 / (2 * Dtilde * Real.pi ^ 2)) * Real.artanh (Real.sqrt 3 / 2) -
        9 * z / (8 * Real.pi ^ 2 * Dtilde ^ 2) := by
  have hD_pos : 0 < Dtilde := by linarith
  have hsqrt3_gt1 : (1 : ℝ) < Real.sqrt 3 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]
  set u := z / Dtilde; set a := -Real.sqrt 3 / 2; set b := Real.sqrt 3 / 2
  have hu_nn : 0 ≤ u := div_nonneg hz.1 hD_pos.le
  have hu_le : u ≤ 1 / 128 := by rw [div_le_iff₀ hD_pos]; linarith [hz.2]
  have hz_supp : |z| ≤ Real.sqrt 3 * Dtilde := by rw [abs_of_nonneg hz.1]; nlinarith [hz.2]
  have ha_le : a + u / 2 ≤ b - u / 2 := by dsimp [a, b]; linarith
  have ha_sub : a ≤ a + u / 2 := by linarith
  have hb_sub : b - u / 2 ≤ b := by linarith
  let F : ℝ → ℝ := fun s =>
    1 / (Real.sqrt (1 - (s + u / 2) ^ 2) * Real.sqrt (1 - (s - u / 2) ^ 2))
  let G : ℝ → ℝ := fun s => 1 / (1 - s ^ 2)
  have hshift : (∫ y in a..(b - u), 1 / (Real.sqrt (1 - (u + y) ^ 2) * Real.sqrt (1 - y ^ 2))) =
      ∫ s in (a + u / 2)..(b - u / 2), F s := by
    have h1 := intervalIntegral.integral_comp_sub_right
      (fun y => 1 / (Real.sqrt (1 - (u + y) ^ 2) * Real.sqrt (1 - y ^ 2)))
      (u / 2) (a := a + u / 2) (b := b - u / 2)
    rw [show a + u / 2 - u / 2 = a by ring, show b - u / 2 - u / 2 = b - u by ring] at h1
    rw [← h1]; exact intervalIntegral.integral_congr fun s _ => by
      dsimp [F]; rw [show u + (s - u / 2) = s + u / 2 by ring]
  have hF_int : IntervalIntegrable F volume (a + u / 2) (b - u / 2) :=
    (ContinuousOn.div continuousOn_const (Continuous.continuousOn (by fun_prop)) fun s hs => by
      nlinarith [sqrt_one_sub_sq_ge_half (⟨by linarith [hs.1], by linarith [hs.2]⟩ :
        s + u / 2 ∈ Icc a b), sqrt_one_sub_sq_ge_half (⟨by linarith [hs.1], by linarith [hs.2]⟩ :
        s - u / 2 ∈ Icc a b)]).intervalIntegrable_of_Icc ha_le
  have hG_cont : ContinuousOn G (Icc a b) := ContinuousOn.div continuousOn_const (by fun_prop)
    fun s hs => by linarith [one_sub_sq_ge_quarter hs]
  have hGm :=
    (hG_cont.mono (Icc_subset_Icc ha_sub hb_sub)).intervalIntegrable_of_Icc (μ := volume) ha_le
  have hGl := (hG_cont.mono (Icc_subset_Icc le_rfl (ha_le.trans hb_sub))).intervalIntegrable_of_Icc
    (μ := volume) ha_sub
  have hGr := (hG_cont.mono (Icc_subset_Icc (ha_sub.trans ha_le) le_rfl)).intervalIntegrable_of_Icc
    (μ := volume) hb_sub
  have hpoint : ∀ s ∈ Icc (a + u / 2) (b - u / 2), F s ≤ G s + 32 * u ^ 2 := fun s hs => by
    have hs1 : s + u / 2 ∈ Icc a b := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hs2 : s - u / 2 ∈ Icc a b := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hq1 := one_sub_sq_ge_quarter hs1; have hq2 := one_sub_sq_ge_quarter hs2
    have hq0 := one_sub_sq_ge_quarter ⟨ha_sub.trans hs.1, hs.2.trans hb_sub⟩
    set p := Real.sqrt (1 - (s + u / 2) ^ 2) * Real.sqrt (1 - (s - u / 2) ^ 2); set q := 1 - s ^ 2
    have hp_ge : (1 : ℝ) / 4 ≤ p := by
      nlinarith [sqrt_one_sub_sq_ge_half hs1, sqrt_one_sub_sq_ge_half hs2]
    have hp_sq : p ^ 2 = (1 - (s + u / 2) ^ 2) * (1 - (s - u / 2) ^ 2) := by
      dsimp [p]; rw [mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
    have hdiff_abs : |q ^ 2 - p ^ 2| ≤ u ^ 2 := by
      rw [show q ^ 2 - p ^ 2 = (u ^ 2 / 2) * (1 + s ^ 2) - u ^ 4 / 16 by
        dsimp [q]; rw [hp_sq]; ring, abs_le]
      have hu2 : u ^ 2 ≤ 1 := by nlinarith
      have hu4 : u ^ 4 ≤ u ^ 2 := by nlinarith [sq_nonneg u]
      constructor <;> nlinarith [sq_nonneg s, sq_nonneg u]
    have hsub : 1 / p - 1 / q = (q ^ 2 - p ^ 2) / ((q + p) * p * q) := by
      field_simp [show p ≠ 0 by linarith, show q ≠ 0 by linarith, show q + p ≠ 0 by linarith]; ring
    have hle := div_le_div₀ (by positivity : 0 ≤ u ^ 2) (le_trans (le_abs_self _) hdiff_abs)
      (by norm_num : (0 : ℝ) < 1 / 32) (by nlinarith : (1 : ℝ) / 32 ≤ (q + p) * p * q)
    change 1 / p ≤ 1 / q + 32 * u ^ 2; linarith
  have hmid_le : (∫ s in (a + u / 2)..(b - u / 2), F s) ≤
      (∫ s in (a + u / 2)..(b - u / 2), G s) + 64 * u ^ 2 := by
    have h1 := intervalIntegral.integral_mono_on ha_le hF_int
      (hGm.add intervalIntegrable_const) hpoint
    rw [intervalIntegral.integral_add hGm intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul] at h1
    have hba : b - u / 2 - (a + u / 2) ≤ 2 := by dsimp [a, b]; linarith [sqrt3_half_lt_one]
    nlinarith [sq_nonneg u]
  have hG_ge1 : ∀ s ∈ Icc a b, 1 ≤ G s := fun s hs => by
    dsimp [G]; rw [le_div_iff₀ (by linarith [one_sub_sq_ge_quarter hs])]; nlinarith [sq_nonneg s]
  have hL_ge : u / 2 ≤ ∫ s in a..(a + u / 2), G s := by
    simpa [smul_eq_mul] using intervalIntegral.integral_mono_on ha_sub intervalIntegrable_const hGl
      fun s hs => hG_ge1 s ⟨hs.1, hs.2.trans (ha_le.trans hb_sub)⟩
  have hR_ge : u / 2 ≤ ∫ s in (b - u / 2)..b, G s := by
    simpa [smul_eq_mul] using intervalIntegral.integral_mono_on hb_sub intervalIntegrable_const hGr
      fun s hs => hG_ge1 s ⟨(ha_sub.trans ha_le).trans hs.1, hs.2⟩
  have hint_le : (∫ y in a..(b - u), 1 / (Real.sqrt (1 - (u + y) ^ 2) * Real.sqrt (1 - y ^ 2))) ≤
      2 * Real.artanh (Real.sqrt 3 / 2) - u / 2 := by
    have hquad : -u + 64 * u ^ 2 ≤ -(u / 2) := by nlinarith
    have h1 := intervalIntegral.integral_add_adjacent_intervals hGl hGm
    have h2 := intervalIntegral.integral_add_adjacent_intervals (hGl.trans hGm) hGr
    rw [hshift]; linarith [integral_inv_one_sub_sq_sqrt3_half]
  rw [normalizedSeparationDensity_def, ite_eq_left_iff.mpr (fun h => False.elim (h hz_supp)),
    densityLowerBound_def, max_eq_left (by linarith), densityUpperBound_def,
    min_eq_right (by linarith)]
  refine (mul_le_mul_of_nonneg_left hint_le (by positivity)).trans_eq ?_
  dsimp [u]; field_simp [hD_pos.ne', Real.pi_ne_zero]; ring

/-- Exact lower bound on the remainder in Proposition 1 (Section II, eq. (14), line 529):
for $\tilde{D} \ge 128$, the exact effective interferer probability lies strictly below the
leading asymptotic term by at least $\frac{9}{8\pi^2\tilde{D}^2}$. Thus the true remainder
inside the brackets of eq. (14) is $\Theta(1/\tilde{D}) = \Theta(1/M)$ (overall
$\Theta(1/\tilde{D}^2)$), rather than $\mathcal{O}(1/M^2)$. -/
theorem proposition1_asymptotic_lower_bound {Dtilde : ℝ} (hD : 128 ≤ Dtilde) :
    9 / (8 * Real.pi ^ 2 * Dtilde ^ 2) ≤
      (9 / (Dtilde * Real.pi ^ 2)) * Real.artanh (Real.sqrt 3 / 2) -
        effectiveInterfererProb Dtilde := by
  have hD_pos : 0 < Dtilde := by linarith
  rw [effectiveInterfererProb_eq_integral hD_pos]
  have hf := intervalIntegrable_normalizedSeparationDensity hD_pos
  have hf01 := hf.mono_set (by
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1), uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    exact Icc_subset_Icc (by norm_num) le_rfl)
  have hfn10 := hf.mono_set (by
    rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0), uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    exact Icc_subset_Icc le_rfl (by norm_num))
  have hev := intervalIntegral.integral_comp_neg (normalizedSeparationDensity Dtilde)
    (a := 0) (b := 1)
  simp_rw [normalizedSeparationDensity_even, neg_zero] at hev
  have hsplit : (∫ z in (-1 : ℝ)..1, normalizedSeparationDensity Dtilde z) =
      2 * ∫ z in (0 : ℝ)..1, normalizedSeparationDensity Dtilde z := by
    linarith [intervalIntegral.integral_add_adjacent_intervals hfn10 hf01]
  let C := (9 / (2 * Dtilde * Real.pi ^ 2)) * Real.artanh (Real.sqrt 3 / 2)
  let K := 9 / (8 * Real.pi ^ 2 * Dtilde ^ 2)
  have hlin_int : IntervalIntegrable (fun z : ℝ => C - K * z) volume 0 1 :=
    (continuous_const.sub (continuous_const.mul continuous_id)).intervalIntegrable 0 1
  have h_upper := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1) hf01 hlin_int
    fun z hz => by
      have h1 := density_symm_upper_bound hD hz
      have hK : K * z = 9 * z / (8 * Real.pi ^ 2 * Dtilde ^ 2) := by dsimp [K]; ring
      dsimp [C] at *; linarith
  have h_rhs : (∫ z in (0 : ℝ)..1, (C - K * z)) = C - K / 2 := by
    have hderiv : ∀ z ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => C * t - (K / 2) * t ^ 2) (C - K * z) z := fun z _ => by
      have h1 := ((hasDerivAt_id z).const_mul C).sub ((hasDerivAt_pow 2 z).const_mul (K / 2))
      convert h1 using 1
      · ext t; rfl
      · simp; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hlin_int]; ring
  have hC2 : 2 * C = (9 / (Dtilde * Real.pi ^ 2)) * Real.artanh (Real.sqrt 3 / 2) := by
    dsimp [C]; field_simp [hD_pos.ne', Real.pi_ne_zero]
  linarith

/-- Asymptotic scaling of the effective interferer probability as $\tilde{D} \to \infty$
(Section II, Proposition 1, eq. (10)):
$\tilde{D}\,p_k \to \frac{9}{\pi^2}\tanh^{-1}\!\left(\frac{\sqrt{3}}{2}\right)$. -/
theorem proposition1_effectiveInterfererProb_tendsto :
    Tendsto (fun Dtilde => Dtilde * effectiveInterfererProb Dtilde) atTop
      (nhds ((9 / Real.pi ^ 2) * Real.artanh (Real.sqrt 3 / 2))) := by
  let L : ℝ := (9 / Real.pi ^ 2) * Real.artanh (Real.sqrt 3 / 2)
  have h_bound :
      ∀ᶠ Dtilde : ℝ in atTop,
        |Dtilde * effectiveInterfererProb Dtilde - L| ≤ 162 / (Real.pi ^ 2 * Dtilde) := by
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with Dtilde hD
    have hD_pos : 0 < Dtilde := by linarith
    have hrew :
        Dtilde * effectiveInterfererProb Dtilde - L = Dtilde * (effectiveInterfererProb Dtilde -
          (9 / (Dtilde * Real.pi ^ 2)) * Real.artanh (Real.sqrt 3 / 2)) := by
      dsimp [L]; field_simp [hD_pos.ne', Real.pi_ne_zero]
    rw [hrew, abs_mul, abs_of_pos hD_pos]
    exact (mul_le_mul_of_nonneg_left (proposition1_asymptotic_bound hD) hD_pos.le).trans_eq (by
      field_simp [hD_pos.ne', Real.pi_ne_zero])
  have h_zero : Tendsto (fun Dtilde : ℝ => 162 / (Real.pi ^ 2 * Dtilde)) atTop (nhds 0) := by
    convert (tendsto_const_nhds (x := (162 / Real.pi ^ 2 : ℝ))).mul tendsto_inv_atTop_zero
      using 1
    · ext D; ring
    · simp
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h_zero
  filter_upwards [h_bound] with Dtilde hbd
  simpa [Real.norm_eq_abs] using hbd

/-- Asymptotic scaling in terms of the element count $M = 1 + \lfloor 2\tilde{D} \rfloor$
(Section II, Proposition 1, eq. (10)):
$M\,p_k \to \frac{18}{\pi^2}\tanh^{-1}\!\left(\frac{\sqrt{3}}{2}\right)$ as
$\tilde{D} \to \infty$. -/
theorem proposition1_effectiveInterfererProb_tendsto_M :
    Tendsto (fun Dtilde => (elementCount Dtilde : ℝ) * effectiveInterfererProb Dtilde) atTop
      (nhds ((18 / Real.pi ^ 2) * Real.artanh (Real.sqrt 3 / 2))) := by
  have h_ratio : Tendsto (fun Dtilde : ℝ => (elementCount Dtilde : ℝ) / Dtilde) atTop (nhds 2) := by
    have h_ev : ∀ᶠ Dtilde : ℝ in atTop,
        (elementCount Dtilde : ℝ) / Dtilde ∈ Icc 2 (2 + 1 / Dtilde) := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with Dtilde hD
      have hD_pos : 0 < Dtilde := by linarith
      have hfl_le : (Nat.floor (2 * Dtilde) : ℝ) ≤ 2 * Dtilde := Nat.floor_le (by positivity)
      have hfl_lt : 2 * Dtilde < (Nat.floor (2 * Dtilde) : ℝ) + 1 := Nat.lt_floor_add_one _
      rw [elementCount_def]; push_cast
      refine ⟨(le_div_iff₀ hD_pos).mpr (by linarith), (div_le_iff₀ hD_pos).mpr ?_⟩
      have h1 : (2 + 1 / Dtilde) * Dtilde = 2 * Dtilde + 1 := by field_simp [hD_pos.ne']
      linarith
    have h_hi : Tendsto (fun Dtilde : ℝ => 2 + 1 / Dtilde) atTop (nhds (2 : ℝ)) := by
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).add tendsto_inv_atTop_zero
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_hi
      (h_ev.mono fun _ hx => hx.1) (h_ev.mono fun _ hx => hx.2)
  have h_prod := h_ratio.mul proposition1_effectiveInterfererProb_tendsto
  rw [show (2 : ℝ) * ((9 / Real.pi ^ 2) * Real.artanh (Real.sqrt 3 / 2)) =
    (18 / Real.pi ^ 2) * Real.artanh (Real.sqrt 3 / 2) by ring] at h_prod
  exact h_prod.congr'
    (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with _ hD; field_simp [hD.ne'])

/-- Non-vacuity positivity: for every $\tilde{D} > 0$, the effective interferer probability is
strictly positive. -/
theorem effectiveInterfererProb_pos_of_pos {Dtilde : ℝ} (hD : 0 < Dtilde) :
    0 < effectiveInterfererProb Dtilde := by
  have hc_pos : 0 < 3 / (2 * Real.pi) := by positivity
  let δ : ℝ := min (Real.pi / 6) (1 / (2 * Dtilde))
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  let B : Set ℝ := Icc (-δ) δ
  have hB_sub_Iphi : B ⊆ Icc (-Real.pi / 3) (Real.pi / 3) := fun φ hφ => by
    have h1 : δ ≤ Real.pi / 6 := min_le_left _ _
    exact ⟨by linarith [hφ.1, Real.pi_pos], by linarith [hφ.2, Real.pi_pos]⟩
  have hBB_sub : B ×ˢ B ⊆ effectiveInterfererEvent Dtilde := by
    rintro ⟨φ₁, φ₂⟩ ⟨h1, h2⟩
    rw [mem_effectiveInterfererEvent_iff, spatialFreq_def, spatialFreq_def]
    dsimp only at h1 h2 ⊢
    have hdiff : |φ₁ - φ₂| ≤ 2 * δ :=
      abs_le.mpr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
    have h2δ : 2 * δ ≤ 1 / Dtilde :=
      (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)).trans_eq (by
        field_simp [hD.ne'])
    rw [abs_mul, abs_of_pos hD]
    exact (mul_le_mul_of_nonneg_left ((Real.abs_sin_sub_sin_le φ₁ φ₂).trans hdiff) hD.le).trans
      ((mul_le_mul_of_nonneg_left h2δ hD.le).trans_eq (mul_one_div_cancel hD.ne'))
  have hvol_B : 0 < sectorAngleMeasure B := by
    rw [sectorAngleMeasure_def, smul_apply, smul_eq_mul,
      Measure.restrict_apply measurableSet_Icc, inter_eq_left.mpr hB_sub_Iphi, Real.volume_Icc]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hc_pos).ne'
      (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  have hprod_pos : 0 < (sectorAngleMeasure.prod sectorAngleMeasure) (B ×ˢ B) := by
    rw [Measure.prod_prod]; exact ENNReal.mul_pos hvol_B.ne' hvol_B.ne'
  rw [effectiveInterfererProb_def, Measure.real_def]
  exact ENNReal.toReal_pos (lt_of_lt_of_le hprod_pos (measure_mono hBB_sub)).ne'
    (measure_lt_top _ _).ne

end

end Papers.arxiv_2205_02607
