module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gilles Mordant, "About limiting spectral
   distributions of block-rescaled empirical covariance matrices", arXiv:2201.07621,
   https://arxiv.org/abs/2201.07621. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.EquilibriumArcsine
public import PaperLib.Probability.Moments.CarlemanWeakConvergence
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2201_07621.Defs
public import TauCeti.Probability.Distributions.Arcsine.Basic
public import TauCeti.Probability.Distributions.Arcsine.PDF

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Data.Nat.Choose.Central
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Probability.Independence.Process.Basic

/-!
# Limiting Distributions and Conjecture for Block-Rescaled Covariance Matrices

This module defines and analyzes the limiting spectral distributions and Section 1.2 conjecture in
Mordant's paper `arXiv:2201.07621v1` (*About limiting spectral distributions of block-rescaled
empirical covariance matrices*):

1. **Shifted arcsine law on `[0, 2]`**: `shiftedArcsineDensity`, `shiftedArcsineMeasure`, and
   `shiftedArcsineProbMeasure`, built directly on `TauCeti.Probability.arcsineMeasure` and
   `ProbabilityTheory.equilibriumArcsineMeasure`, with exact Gamma-ratio and central-binomial
   moments (`LSD_blockCov.tex` line 144) and moment determinacy.
2. **Shifted (generalized) Kesten–McKay law and §1.2 conjecture**: `shiftedKestenMcKayDensity`,
   `shiftedKestenMcKayMeasure`, `shiftedKestenMcKayProbMeasure`, probability-measure verification
   for `c ∈ (0, 1]`, `IsTwoIndepStandardGaussianArrays`, and the formal statement
   `generalRatioKestenMcKayConjecture`.

## Source correspondence

* `LSD_blockCov.tex` (`arXiv:2201.07621v1`), §1.1 (lines 133–159) and §1.2 (lines 161–167).

## Source Notes

None in these definitions; the two finite-sample/parameter discrepancies elsewhere in the source are
recorded in `README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2201_07621

/-! ### Part 1: Shifted arcsine law on `[0, 2]` -/

section ShiftedArcsine

/-- Lebesgue density `(π * √(x * (2 - x)))⁻¹` of the shifted arcsine law on `(0, 2)`
(`LSD_blockCov.tex` line 140), equal to `(1/2) * arcsinePDFReal (x/2)`. -/
def shiftedArcsineDensity (x : ℝ) : ℝ :=
  if x ∈ Set.Ioo 0 2 then 1 / (Real.pi * Real.sqrt (x * (2 - x))) else 0

/-- Definitional expansion of `shiftedArcsineDensity`. -/
theorem shiftedArcsineDensity_def (x : ℝ) :
    shiftedArcsineDensity x =
      if x ∈ Set.Ioo 0 2 then 1 / (Real.pi * Real.sqrt (x * (2 - x))) else 0 := by rfl

/-- Evaluation of `shiftedArcsineDensity` on `(0, 2)`. -/
@[simp]
theorem shiftedArcsineDensity_of_mem {x : ℝ} (hx : x ∈ Set.Ioo 0 2) :
    shiftedArcsineDensity x = 1 / (Real.pi * Real.sqrt (x * (2 - x))) := by
  simp only [shiftedArcsineDensity_def, hx, ↓reduceIte]

/-- `shiftedArcsineDensity` vanishes outside `(0, 2)`. -/
@[simp]
theorem shiftedArcsineDensity_of_notMem {x : ℝ} (hx : x ∉ Set.Ioo 0 2) :
    shiftedArcsineDensity x = 0 := by
  simp only [shiftedArcsineDensity_def, hx, ↓reduceIte]

/-- `shiftedArcsineDensity` is everywhere nonnegative. -/
theorem shiftedArcsineDensity_nonneg (x : ℝ) : 0 ≤ shiftedArcsineDensity x := by
  rw [shiftedArcsineDensity_def]
  split_ifs <;> positivity

/-- Relation to `TauCeti.Probability.arcsinePDFReal`: `2 * shiftedArcsineDensity (2 * t) =
arcsinePDFReal t`. -/
theorem two_mul_shiftedArcsineDensity_two_mul (t : ℝ) :
    2 * shiftedArcsineDensity (2 * t) = TauCeti.Probability.arcsinePDFReal t := by
  by_cases ht : t ∈ Set.Ioo (0 : ℝ) 1
  · have h2t : 2 * t ∈ Set.Ioo (0 : ℝ) 2 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [shiftedArcsineDensity_of_mem h2t, TauCeti.Probability.arcsinePDFReal_of_mem ht]
    have hprod : 2 * t * (2 - 2 * t) = 4 * (t * (1 - t)) := by ring
    have hsqrt4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hprod, Real.sqrt_mul (by norm_num), hsqrt4]
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hsq : Real.sqrt (t * (1 - t)) ≠ 0 :=
      (Real.sqrt_pos.mpr (mul_pos ht.1 (sub_pos.mpr ht.2))).ne'
    field_simp
  · have h2t : 2 * t ∉ Set.Ioo (0 : ℝ) 2 := by
      intro h; apply ht; exact ⟨by linarith [h.1], by linarith [h.2]⟩
    rw [shiftedArcsineDensity_of_notMem h2t, TauCeti.Probability.arcsinePDFReal_of_notMem ht,
      mul_zero]

/-- Borel measurability of `shiftedArcsineDensity`. -/
@[fun_prop]
theorem measurable_shiftedArcsineDensity : Measurable shiftedArcsineDensity := by
  have hfun : shiftedArcsineDensity =
      fun x ↦ Set.Ioo (0 : ℝ) 2 |>.indicator
        (fun x ↦ 1 / (Real.pi * Real.sqrt (x * (2 - x)))) x := by
    ext x
    rw [shiftedArcsineDensity_def, Set.indicator_apply]
  rw [hfun]
  exact (Measurable.div measurable_const (measurable_const.mul
    ((measurable_id.mul (measurable_const.sub measurable_id)).sqrt))).indicator measurableSet_Ioo

/-- The shifted arcsine probability measure on `[0, 2]`, defined as the pushforward of
`TauCeti.Probability.arcsineMeasure` under `t ↦ 2 * t`. -/
def shiftedArcsineMeasure : Measure ℝ :=
  TauCeti.Probability.arcsineMeasure.map (fun t : ℝ ↦ 2 * t)

/-- Definitional expansion of `shiftedArcsineMeasure`. -/
theorem shiftedArcsineMeasure_def :
    shiftedArcsineMeasure = TauCeti.Probability.arcsineMeasure.map (fun t : ℝ ↦ 2 * t) := by rfl

/-- `shiftedArcsineMeasure` is a probability measure. -/
instance isProbabilityMeasure_shiftedArcsineMeasure :
    IsProbabilityMeasure shiftedArcsineMeasure :=
  (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance

/-- Bundled `ProbabilityMeasure ℝ` for `shiftedArcsineMeasure`. -/
def shiftedArcsineProbMeasure : ProbabilityMeasure ℝ :=
  ⟨shiftedArcsineMeasure, isProbabilityMeasure_shiftedArcsineMeasure⟩

@[simp]
theorem coe_shiftedArcsineProbMeasure :
    (shiftedArcsineProbMeasure : Measure ℝ) = shiftedArcsineMeasure := by rfl

/-- `shiftedArcsineMeasure` equals `ProbabilityTheory.equilibriumArcsineMeasure.map (1 + ·)`. -/
theorem shiftedArcsineMeasure_eq_map_equilibriumArcsineMeasure :
    shiftedArcsineMeasure =
      ProbabilityTheory.equilibriumArcsineMeasure.map (fun x : ℝ ↦ 1 + x) := by
  rw [shiftedArcsineMeasure_def, ProbabilityTheory.equilibriumArcsineMeasure_eq_map_arcsineMeasure,
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext t
  dsimp only [Function.comp_apply]
  ring

/-- `shiftedArcsineMeasure` has Lebesgue density `shiftedArcsineDensity`. -/
theorem shiftedArcsineMeasure_eq_withDensity :
    shiftedArcsineMeasure =
      volume.withDensity (fun x ↦ ENNReal.ofReal (shiftedArcsineDensity x)) := by
  have hmeas_d : Measurable (fun x : ℝ ↦ ENNReal.ofReal (shiftedArcsineDensity x)) :=
    measurable_shiftedArcsineDensity.ennreal_ofReal
  ext s hs
  rw [shiftedArcsineMeasure_def, Measure.map_apply (measurable_const_mul 2) hs,
    TauCeti.Probability.arcsineMeasure_eq_withDensity,
    withDensity_apply _ ((measurable_const_mul 2) hs),
    withDensity_apply _ hs,
    ← lintegral_indicator ((measurable_const_mul 2) hs),
    ← lintegral_indicator hs]
  have hscale := Real.smul_map_volume_mul_left (a := (2 : ℝ)) two_ne_zero
  have h2 : |(2 : ℝ)| = 2 := by norm_num
  rw [h2] at hscale
  conv_rhs => rw [← hscale]
  rw [lintegral_smul_measure, lintegral_map (hmeas_d.indicator hs) (measurable_const_mul 2),
    smul_eq_mul]
  have hpt :
      (fun t : ℝ ↦ ((2 * ·) ⁻¹' s).indicator TauCeti.Probability.arcsinePDF t) =
        fun t : ℝ ↦ ENNReal.ofReal 2 *
          s.indicator (fun x ↦ ENNReal.ofReal (shiftedArcsineDensity x)) (2 * t) := by
    ext t
    by_cases ht : 2 * t ∈ s
    · rw [Set.indicator_of_mem (Set.mem_preimage.mpr ht), Set.indicator_of_mem ht,
        TauCeti.Probability.arcsinePDF_eq_ofReal, ← two_mul_shiftedArcsineDensity_two_mul t,
        ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    · simp [Set.mem_preimage, ht]
  rw [hpt]
  exact lintegral_const_mul _ ((hmeas_d.indicator hs).comp (measurable_const_mul 2))

/-- Almost every point under `shiftedArcsineMeasure` lies in `[0, 2]`. -/
theorem ae_mem_Icc_shiftedArcsineMeasure :
    ∀ᵐ x ∂shiftedArcsineMeasure, x ∈ Set.Icc (0 : ℝ) 2 := by
  have hcompl : {a : ℝ | a ∉ Set.Icc (0 : ℝ) 2} = (Set.Icc (0 : ℝ) 2)ᶜ := rfl
  rw [ae_iff, hcompl, shiftedArcsineMeasure_eq_map_equilibriumArcsineMeasure,
    Measure.map_apply (by fun_prop) measurableSet_Icc.compl]
  refine measure_mono_null (fun x hx ↦ ?_) ProbabilityTheory.equilibriumArcsineMeasure_compl_Icc
  simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le] at hx ⊢
  rcases hx with h | h
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

/-- The complement of `[0, 2]` has zero mass under `shiftedArcsineMeasure`. -/
@[simp]
theorem shiftedArcsineMeasure_compl_Icc : shiftedArcsineMeasure (Set.Icc (0 : ℝ) 2)ᶜ = 0 :=
  ae_iff.mp ae_mem_Icc_shiftedArcsineMeasure

/-- Exact Gamma-ratio moments of `shiftedArcsineMeasure` (`LSD_blockCov.tex` line 144). -/
theorem integral_pow_shiftedArcsineMeasure_eq_gamma (k : ℕ) :
    ∫ x, x ^ k ∂shiftedArcsineMeasure =
      (2 : ℝ) ^ k * Real.Gamma ((k : ℝ) + 1 / 2) /
        (Real.sqrt Real.pi * Real.Gamma ((k : ℝ) + 1)) := by
  rw [shiftedArcsineMeasure_def, integral_map (by fun_prop) (by fun_prop)]
  simp_rw [mul_pow]
  rw [integral_const_mul, TauCeti.Probability.integral_pow_arcsineMeasure]
  have h1 : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  rw [h1, Real.Gamma_one, mul_one, Real.Gamma_one_half_eq, add_comm (1 / 2 : ℝ) k,
    add_comm (1 : ℝ) k]
  ring

/-- Exact central-binomial moments of `shiftedArcsineMeasure`. -/
theorem integral_pow_shiftedArcsineMeasure_eq_centralBinom (k : ℕ) :
    ∫ x, x ^ k ∂shiftedArcsineMeasure = ((2 * k).choose k : ℝ) / (2 : ℝ) ^ k := by
  rw [shiftedArcsineMeasure_eq_map_equilibriumArcsineMeasure,
    integral_map (by fun_prop) (by fun_prop)]
  exact ProbabilityTheory.integral_one_add_pow_equilibriumArcsineMeasure k

/-- Interval-integral formula for the moments of `shiftedArcsineMeasure` (`LSD_blockCov.tex`
line 144 LHS). -/
theorem integral_pow_shiftedArcsineMeasure_eq_intervalIntegral (k : ℕ) :
    ∫ x, x ^ k ∂shiftedArcsineMeasure =
      ∫ x in (0 : ℝ)..2, x ^ k / (Real.pi * Real.sqrt (x * (2 - x))) := by
  rw [shiftedArcsineMeasure_eq_map_equilibriumArcsineMeasure,
    integral_map (by fun_prop) (by fun_prop),
    ProbabilityTheory.integral_equilibriumArcsineMeasure_eq_intervalIntegral]
  have hsub := intervalIntegral.integral_comp_add_right
    (fun y : ℝ ↦ y ^ k * ProbabilityTheory.equilibriumArcsineDensity (y - 1)) 1
    (a := (-1 : ℝ)) (b := 1)
  simp only [neg_add_cancel, add_sub_cancel_right, one_add_one_eq_two] at hsub
  have hsimp : (fun x : ℝ ↦ (x + 1) ^ k * ProbabilityTheory.equilibriumArcsineDensity x) =
      fun x : ℝ ↦ (1 + x) ^ k * ProbabilityTheory.equilibriumArcsineDensity x := by
    ext x; ring_nf
  rw [← hsimp, hsub]
  refine intervalIntegral.integral_congr_ae (ae_of_all _ fun y _ ↦ ?_)
  rw [ProbabilityTheory.equilibriumArcsineDensity_def]
  have hsq : 1 - (y - 1) ^ 2 = y * (2 - y) := by ring
  rw [hsq]
  ring

/-- `shiftedArcsineProbMeasure` is uniquely determined by its moments. -/
theorem isMomentDeterminate_shiftedArcsineProbMeasure :
    ProbabilityTheory.IsMomentDeterminate shiftedArcsineProbMeasure :=
  ProbabilityTheory.isMomentDeterminate_of_isCompact_support isCompact_Icc
    shiftedArcsineMeasure_compl_Icc

end ShiftedArcsine

/-! ### Part 2: Shifted (generalized) Kesten–McKay law and §1.2 conjecture -/

section ShiftedKestenMcKay

/-- Density of the shifted (generalized) Kesten–McKay distribution on `[0, 2]` with parameter
`c ∈ (0, 1]`, supported on `[1 - √(c(2-c)), 1 + √(c(2-c))]` and reducing to
`shiftedArcsineDensity` at `c = 1`. -/
def shiftedKestenMcKayDensity (c x : ℝ) : ℝ :=
  if 0 < c ∧ c ≤ 1 ∧
      x ∈ Set.Ioo (1 - Real.sqrt (c * (2 - c))) (1 + Real.sqrt (c * (2 - c))) then
    Real.sqrt (c * (2 - c) - (x - 1) ^ 2) / (Real.pi * c * x * (2 - x))
  else 0

/-- Definitional expansion of `shiftedKestenMcKayDensity`. -/
theorem shiftedKestenMcKayDensity_def (c x : ℝ) :
    shiftedKestenMcKayDensity c x =
      if 0 < c ∧ c ≤ 1 ∧
          x ∈ Set.Ioo (1 - Real.sqrt (c * (2 - c))) (1 + Real.sqrt (c * (2 - c))) then
        Real.sqrt (c * (2 - c) - (x - 1) ^ 2) / (Real.pi * c * x * (2 - x))
      else 0 := by rfl

/-- `shiftedKestenMcKayDensity` is everywhere nonnegative. -/
theorem shiftedKestenMcKayDensity_nonneg (c x : ℝ) : 0 ≤ shiftedKestenMcKayDensity c x := by
  rw [shiftedKestenMcKayDensity_def]
  split_ifs with h
  · have hx0 : 0 < x := by
      have hr : Real.sqrt (c * (2 - c)) ≤ 1 := by
        rw [Real.sqrt_le_one]
        nlinarith [sq_nonneg (1 - c)]
      linarith [h.2.2.1]
    have hx2 : 0 < 2 - x := by
      have hr : Real.sqrt (c * (2 - c)) ≤ 1 := by
        rw [Real.sqrt_le_one]
        nlinarith [sq_nonneg (1 - c)]
      linarith [h.2.2.2]
    exact div_nonneg (Real.sqrt_nonneg _)
      (mul_nonneg (mul_nonneg (mul_nonneg Real.pi_pos.le h.1.le) hx0.le) hx2.le)
  · rfl

/-- At `c = 1`, `shiftedKestenMcKayDensity 1` coincides with `shiftedArcsineDensity`. -/
@[simp]
theorem shiftedKestenMcKayDensity_one (x : ℝ) :
    shiftedKestenMcKayDensity 1 x = shiftedArcsineDensity x := by
  rw [shiftedKestenMcKayDensity_def, shiftedArcsineDensity_def]
  have h1 : Real.sqrt ((1 : ℝ) * (2 - 1)) = 1 := by norm_num
  rw [h1]
  norm_num only
  by_cases hx : x ∈ Set.Ioo (0 : ℝ) 2
  · simp only [hx, true_and, ↓reduceIte]
    have hprod : 1 - (x - 1) ^ 2 = x * (2 - x) := by ring
    have hnn : 0 ≤ x * (2 - x) := (mul_pos hx.1 (sub_pos.mpr hx.2)).le
    have hsq : Real.sqrt (x * (2 - x)) ≠ 0 :=
      (Real.sqrt_pos.mpr (mul_pos hx.1 (sub_pos.mpr hx.2))).ne'
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    rw [hprod, mul_one]
    field_simp
    rw [Real.sq_sqrt hnn, div_self (mul_pos hx.1 (sub_pos.mpr hx.2)).ne']
  · simp only [hx, and_false, ↓reduceIte]

/-- Borel measurability of `shiftedKestenMcKayDensity c`. -/
@[fun_prop]
theorem measurable_shiftedKestenMcKayDensity (c : ℝ) :
    Measurable (shiftedKestenMcKayDensity c) := by
  by_cases hc : 0 < c ∧ c ≤ 1
  · have hfun : shiftedKestenMcKayDensity c =
        (Set.Ioo (1 - Real.sqrt (c * (2 - c))) (1 + Real.sqrt (c * (2 - c)))).indicator
          (fun x ↦ Real.sqrt (c * (2 - c) - (x - 1) ^ 2) / (Real.pi * c * x * (2 - x))) := by
      ext x
      simp [shiftedKestenMcKayDensity_def, hc, Set.indicator_apply]
    rw [hfun]
    exact (Measurable.div
      ((measurable_const.sub ((measurable_id.sub_const 1).pow_const 2)).sqrt)
      ((measurable_const.mul measurable_id).mul (measurable_const.sub measurable_id))).indicator
      measurableSet_Ioo
  · have hfun : shiftedKestenMcKayDensity c = 0 := by
      ext x
      rw [shiftedKestenMcKayDensity_def, Pi.zero_apply, ite_eq_right_iff]
      rintro ⟨h1, h2, _⟩
      exact absurd ⟨h1, h2⟩ hc
    rw [hfun]
    exact measurable_zero

/-- The shifted (generalized) Kesten–McKay measure with parameter `c ∈ (0, 1]`. -/
def shiftedKestenMcKayMeasure (c : ℝ) : Measure ℝ :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (shiftedKestenMcKayDensity c x))

/-- Definitional expansion of `shiftedKestenMcKayMeasure`. -/
theorem shiftedKestenMcKayMeasure_def (c : ℝ) :
    shiftedKestenMcKayMeasure c =
      volume.withDensity (fun x ↦ ENNReal.ofReal (shiftedKestenMcKayDensity c x)) := by rfl

/-- At `c = 1`, `shiftedKestenMcKayMeasure 1` equals `shiftedArcsineMeasure`. -/
@[simp]
theorem shiftedKestenMcKayMeasure_one : shiftedKestenMcKayMeasure 1 = shiftedArcsineMeasure := by
  rw [shiftedKestenMcKayMeasure_def, shiftedArcsineMeasure_eq_withDensity]
  simp_rw [shiftedKestenMcKayDensity_one]

/-- The Lebesgue integral of `shiftedKestenMcKayDensity c` over `ℝ` is `1`
for every `c ∈ (0, 1]`. -/
theorem integral_shiftedKestenMcKayDensity_eq_one {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) :
    ∫ x, shiftedKestenMcKayDensity c x = 1 := by
  rcases eq_or_lt_of_le hc1 with rfl | hclt
  · simp_rw [shiftedKestenMcKayDensity_one]
    have hfin : (volume.withDensity (fun x ↦ ENNReal.ofReal (shiftedArcsineDensity x)))
        Set.univ = 1 := by
      rw [← shiftedArcsineMeasure_eq_withDensity, measure_univ]
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hfin
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ shiftedArcsineDensity_nonneg)
      measurable_shiftedArcsineDensity.aestronglyMeasurable, hfin, ENNReal.toReal_one]
  -- For `0 < c < 1`, substitute `x = 1 + R * sin θ` on `[-π/2, π/2]` and evaluate via
  -- the primitive `θ - (1 - c) * arctan ((1 - c) * tan θ)` on `[-a, a]` as `a → (π/2)⁻`.
  set R : ℝ := Real.sqrt (c * (2 - c))
  have hR2 : R ^ 2 = c * (2 - c) := Real.sq_sqrt (by nlinarith)
  have h1mR2 : 1 - R ^ 2 = (1 - c) ^ 2 := by rw [hR2]; ring
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by nlinarith)
  have hR_lt : R < 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by nlinarith) (by nlinarith [sq_pos_of_pos (sub_pos.mpr hclt)])
  have h1c_pos : 0 < 1 - c := sub_pos.mpr hclt
  let g : ℝ → ℝ := fun x ↦
    Real.sqrt (c * (2 - c) - (x - 1) ^ 2) / (Real.pi * c * x * (2 - x))
  have hg_cont : ContinuousOn g (Set.Icc (1 - R) (1 + R)) := by
    refine ContinuousOn.div ?_ ?_ fun x hx ↦ ?_
    · exact Continuous.continuousOn
        (Continuous.sqrt (continuous_const.sub ((continuous_id.sub continuous_const).pow 2)))
    · exact Continuous.continuousOn
        ((continuous_const.mul continuous_id).mul (continuous_const.sub continuous_id))
    · have hx0 : 0 < x := by linarith [hx.1]
      have hx2 : 0 < 2 - x := by linarith [hx.2]
      exact (mul_pos (mul_pos (mul_pos Real.pi_pos hc0) hx0) hx2).ne'
  have hint_eq :
      ∫ x, shiftedKestenMcKayDensity c x = ∫ x in (1 - R)..(1 + R), g x := by
    have hsupp : ∀ x ∉ Set.Icc (1 - R) (1 + R), shiftedKestenMcKayDensity c x = 0 := by
      intro x hx
      rw [shiftedKestenMcKayDensity_def, ite_eq_right_iff]
      rintro ⟨_, _, hxoo⟩
      exact absurd ⟨hxoo.1.le, hxoo.2.le⟩ hx
    have hSet : Set.EqOn (shiftedKestenMcKayDensity c) g (Set.Icc (1 - R) (1 + R)) := by
      intro x hx
      by_cases hxoo : x ∈ Set.Ioo (1 - R) (1 + R)
      · have hxoo' : x ∈ Set.Ioo (1 - Real.sqrt (c * (2 - c)))
            (1 + Real.sqrt (c * (2 - c))) := hxoo
        simp [shiftedKestenMcKayDensity_def, hc0, hc1, hxoo', g]
      · have hnot : ¬ (0 < c ∧ c ≤ 1 ∧
            x ∈ Set.Ioo (1 - Real.sqrt (c * (2 - c))) (1 + Real.sqrt (c * (2 - c)))) :=
          fun h ↦ hxoo h.2.2
        have hsq : c * (2 - c) - (x - 1) ^ 2 = 0 := by
          have hlr : x = 1 - R ∨ x = 1 + R := by
            simp only [Set.mem_Ioo, not_and_or, not_lt] at hxoo
            rcases hxoo with h1 | h2
            · exact Or.inl (le_antisymm h1 hx.1)
            · exact Or.inr (le_antisymm hx.2 h2)
          rcases hlr with rfl | rfl <;> linarith [hR2]
        rw [shiftedKestenMcKayDensity_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)]
        simp [g, hsq]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp,
      setIntegral_congr_fun measurableSet_Icc hSet,
      intervalIntegral.integral_of_le (by linarith : 1 - R ≤ 1 + R),
      Measure.restrict_congr_set Ioc_ae_eq_Icc]
  rw [hint_eq]
  let φ : ℝ → ℝ := fun θ ↦ 1 + R * Real.sin θ
  have hφ_deriv : ∀ θ ∈ Set.uIcc (-(Real.pi / 2)) (Real.pi / 2),
      HasDerivAt φ (R * Real.cos θ) θ := fun θ _ ↦
    by simpa [φ] using ((Real.hasDerivAt_sin θ).const_mul R).const_add 1
  have hφ_cont :
      ContinuousOn (fun θ ↦ R * Real.cos θ) (Set.uIcc (-(Real.pi / 2)) (Real.pi / 2)) :=
    (continuous_const.mul Real.continuous_cos).continuousOn
  have hg_uIcc : ContinuousOn g (φ '' Set.uIcc (-(Real.pi / 2)) (Real.pi / 2)) := by
    refine hg_cont.mono ?_
    rintro x ⟨θ, _, rfl⟩
    have hs1 : -1 ≤ Real.sin θ := Real.neg_one_le_sin θ
    have hs2 : Real.sin θ ≤ 1 := Real.sin_le_one θ
    exact ⟨by dsimp only [φ]; nlinarith, by dsimp only [φ]; nlinarith⟩
  have hcov := intervalIntegral.integral_comp_mul_deriv' hφ_deriv hφ_cont hg_uIcc
  have hφ_a : φ (-(Real.pi / 2)) = 1 - R := by
    simp [φ, Real.sin_neg, Real.sin_pi_div_two]; ring
  have hφ_b : φ (Real.pi / 2) = 1 + R := by
    simp [φ, Real.sin_pi_div_two]
  rw [hφ_a, hφ_b] at hcov
  dsimp only [Function.comp_def] at hcov
  rw [← hcov]
  let f : ℝ → ℝ := fun θ ↦ (R ^ 2 * Real.cos θ ^ 2) / (1 - R ^ 2 * Real.sin θ ^ 2)
  have hf_denom_pos : ∀ θ : ℝ, 0 < 1 - R ^ 2 * Real.sin θ ^ 2 := fun θ ↦ by
    have hs : Real.sin θ ^ 2 ≤ 1 := Real.sin_sq_le_one θ
    nlinarith [sq_pos_of_pos hR_pos, hR_lt]
  have hf_eq : Set.EqOn (fun θ ↦ g (φ θ) * (R * Real.cos θ)) (fun θ ↦ (Real.pi * c)⁻¹ * f θ)
      (Set.Icc (-(Real.pi / 2)) (Real.pi / 2)) := by
    intro θ hθ
    have hcos_nn : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc hθ
    have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    have hrad : c * (2 - c) - (φ θ - 1) ^ 2 = (R * Real.cos θ) ^ 2 := by
      dsimp only [φ]
      rw [← hR2]
      calc
        R ^ 2 - (1 + R * Real.sin θ - 1) ^ 2 = R ^ 2 * 1 - R ^ 2 * Real.sin θ ^ 2 := by ring
        _ = R ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) - R ^ 2 * Real.sin θ ^ 2 := by rw [hcs]
        _ = (R * Real.cos θ) ^ 2 := by ring
    have hden : φ θ * (2 - φ θ) = 1 - R ^ 2 * Real.sin θ ^ 2 := by
      dsimp only [φ]; ring
    dsimp only [g, f]
    rw [hrad, Real.sqrt_sq (mul_nonneg hR_pos.le hcos_nn), mul_assoc (Real.pi * c) (φ θ), hden]
    have hpi_c : Real.pi * c ≠ 0 := (mul_pos Real.pi_pos hc0).ne'
    have hfd : 1 - R ^ 2 * Real.sin θ ^ 2 ≠ 0 := (hf_denom_pos θ).ne'
    field_simp
  have hf_int_eq :
      ∫ θ in (-(Real.pi / 2))..(Real.pi / 2), g (φ θ) * (R * Real.cos θ) =
        (Real.pi * c)⁻¹ * ∫ θ in (-(Real.pi / 2))..(Real.pi / 2), f θ := by
    rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_congr_ae]
    exact ae_of_all _ fun θ hθ ↦ hf_eq (by
      have hle : -(Real.pi / 2) ≤ Real.pi / 2 := by linarith [Real.pi_pos]
      rw [Set.uIoc_of_le hle] at hθ
      exact Set.Ioc_subset_Icc_self hθ)
  rw [hf_int_eq]
  have hf_cont : Continuous f :=
    Continuous.div (continuous_const.mul (Real.continuous_cos.pow 2))
      (continuous_const.sub (continuous_const.mul (Real.continuous_sin.pow 2)))
      (fun θ ↦ (hf_denom_pos θ).ne')
  have hprim_tendsto :
      Tendsto (fun a : ℝ ↦ ∫ θ in (-a)..a, f θ) (𝓝[<] (Real.pi / 2))
        (𝓝 (∫ θ in (-(Real.pi / 2))..(Real.pi / 2), f θ)) := by
    have hsplit : (fun a : ℝ ↦ ∫ θ in (-a)..a, f θ) =
        fun a : ℝ ↦ (∫ θ in (0 : ℝ)..a, f θ) - (∫ θ in (0 : ℝ)..(-a), f θ) := by
      ext a
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hf_cont.intervalIntegrable (-a) 0) (hf_cont.intervalIntegrable 0 a),
        intervalIntegral.integral_symm 0 (-a)]
      ring
    have hcont_P : Continuous (fun a : ℝ ↦ ∫ θ in (0 : ℝ)..a, f θ) :=
      intervalIntegral.continuous_primitive (fun _ _ ↦ hf_cont.intervalIntegrable _ _) 0
    have hcont_full : Continuous (fun a : ℝ ↦
        (∫ θ in (0 : ℝ)..a, f θ) - (∫ θ in (0 : ℝ)..(-a), f θ)) :=
      hcont_P.sub (hcont_P.comp continuous_neg)
    rw [hsplit]
    have ht : Tendsto (fun a : ℝ ↦ (∫ θ in (0 : ℝ)..a, f θ) - (∫ θ in (0 : ℝ)..(-a), f θ))
        (𝓝[<] (Real.pi / 2))
        (𝓝 ((∫ θ in (0 : ℝ)..(Real.pi / 2), f θ) - (∫ θ in (0 : ℝ)..(-(Real.pi / 2)), f θ))) :=
      (hcont_full.continuousAt (x := Real.pi / 2)).tendsto.mono_left nhdsWithin_le_nhds
    have hval : (∫ θ in (0 : ℝ)..(Real.pi / 2), f θ) -
        (∫ θ in (0 : ℝ)..(-(Real.pi / 2)), f θ) =
        ∫ θ in (-(Real.pi / 2))..(Real.pi / 2), f θ := by
      rw [sub_eq_add_neg, ← intervalIntegral.integral_symm 0 (-(Real.pi / 2)), add_comm,
        intervalIntegral.integral_add_adjacent_intervals
          (hf_cont.intervalIntegrable (-(Real.pi / 2)) 0)
          (hf_cont.intervalIntegrable 0 (Real.pi / 2))]
    rwa [hval] at ht
  let F : ℝ → ℝ := fun θ ↦ θ - (1 - c) * Real.arctan ((1 - c) * Real.tan θ)
  have hF_deriv : ∀ a ∈ Set.Ioo (0 : ℝ) (Real.pi / 2), ∀ θ ∈ Set.uIcc (-a) a,
      HasDerivAt F (f θ) θ := by
    intro a ha θ hθ
    have hθ_icc : θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
      rw [Set.uIcc_of_le (by linarith [ha.1])] at hθ
      exact ⟨by linarith [ha.2, hθ.1], by linarith [ha.2, hθ.2]⟩
    have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo hθ_icc
    have hcos_ne : Real.cos θ ≠ 0 := hcos_pos.ne'
    have htan : HasDerivAt Real.tan (Real.cos θ ^ 2)⁻¹ θ := by
      simpa using Real.hasDerivAt_tan hcos_ne
    have harg : HasDerivAt (fun x ↦ (1 - c) * Real.tan x) ((1 - c) * (Real.cos θ ^ 2)⁻¹) θ :=
      htan.const_mul (1 - c)
    have harctan := (Real.hasDerivAt_arctan ((1 - c) * Real.tan θ)).comp θ harg
    have hsub : HasDerivAt F
        (1 - (1 - c) * (1 / (1 + ((1 - c) * Real.tan θ) ^ 2) *
          ((1 - c) * (Real.cos θ ^ 2)⁻¹))) θ :=
      (hasDerivAt_id θ).sub (harctan.const_mul (1 - c))
    convert hsub using 1
    have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    have htan_eq : Real.tan θ = Real.sin θ / Real.cos θ := Real.tan_eq_sin_div_cos θ
    have hcos2 : Real.cos θ ^ 2 ≠ 0 := pow_ne_zero 2 hcos_ne
    have hden_pos : 0 < 1 + ((1 - c) * Real.tan θ) ^ 2 := by positivity
    have hden_eq : (1 + ((1 - c) * Real.tan θ) ^ 2) * Real.cos θ ^ 2 =
        1 - R ^ 2 * Real.sin θ ^ 2 := by
      rw [htan_eq]
      field_simp
      rw [← h1mR2]
      linear_combination hcs
    have hden2 : 1 - R ^ 2 * Real.sin θ ^ 2 ≠ 0 := (hf_denom_pos θ).ne'
    dsimp only [f]
    rw [show 1 / (1 + ((1 - c) * Real.tan θ) ^ 2) * ((1 - c) * (Real.cos θ ^ 2)⁻¹) =
        (1 - c) / ((1 + ((1 - c) * Real.tan θ) ^ 2) * Real.cos θ ^ 2) by
      field_simp, hden_eq]
    field_simp
    rw [← h1mR2]
    linear_combination R ^ 2 * hcs
  have heval_tendsto :
      Tendsto (fun a : ℝ ↦ ∫ θ in (-a)..a, f θ) (𝓝[<] (Real.pi / 2)) (𝓝 (Real.pi * c)) := by
    have hev : ∀ᶠ a in 𝓝[<] (Real.pi / 2),
        ∫ θ in (-a)..a, f θ =
          2 * a - 2 * (1 - c) * Real.arctan ((1 - c) * Real.tan a) := by
      filter_upwards [Ioo_mem_nhdsLT (half_pos Real.pi_pos)] with a ha
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (hF_deriv a ha)
        (hf_cont.intervalIntegrable (-a) a)]
      dsimp only [F]
      rw [Real.tan_neg, mul_neg, Real.arctan_neg]
      ring
    refine Tendsto.congr' (hev.mono fun _ h ↦ h.symm) ?_
    have hcos_pos : ∀ᶠ a in 𝓝[<] (Real.pi / 2), 0 < Real.cos a := by
      filter_upwards [Ioo_mem_nhdsLT (half_pos Real.pi_pos)] with a ha
      exact Real.cos_pos_of_mem_Ioo ⟨by linarith [ha.1, Real.pi_pos], ha.2⟩
    have hcos_tend : Tendsto Real.cos (𝓝[<] (Real.pi / 2)) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨(Real.continuous_cos.tendsto _).mono_left nhdsWithin_le_nhds
        |>.trans_eq (by rw [Real.cos_pi_div_two]), hcos_pos⟩
    have hinv_cos : Tendsto (fun a ↦ (Real.cos a)⁻¹) (𝓝[<] (Real.pi / 2)) atTop :=
      tendsto_inv_nhdsGT_zero.comp hcos_tend
    have htan_atTop : Tendsto Real.tan (𝓝[<] (Real.pi / 2)) atTop := by
      have hsin : Tendsto Real.sin (𝓝[<] (Real.pi / 2)) (𝓝 1) :=
        (Real.continuous_sin.tendsto _).mono_left nhdsWithin_le_nhds
          |>.trans_eq (by rw [Real.sin_pi_div_two])
      have hmul := hsin.pos_mul_atTop zero_lt_one hinv_cos
      have htan_eq : (fun x : ℝ ↦ Real.sin x * (Real.cos x)⁻¹) = Real.tan := by
        ext x; rw [Real.tan_eq_sin_div_cos, div_eq_mul_inv]
      rwa [htan_eq] at hmul
    have harctan_tend :
        Tendsto (fun a ↦ Real.arctan ((1 - c) * Real.tan a)) (𝓝[<] (Real.pi / 2))
          (𝓝 (Real.pi / 2)) :=
      (Real.tendsto_arctan_atTop.comp (htan_atTop.const_mul_atTop h1c_pos)).mono_right
        nhdsWithin_le_nhds
    have h2a : Tendsto (fun a : ℝ ↦ 2 * a) (𝓝[<] (Real.pi / 2)) (𝓝 Real.pi) := by
      have ht : Tendsto (fun a : ℝ ↦ 2 * a) (𝓝 (Real.pi / 2)) (𝓝 (2 * (Real.pi / 2))) :=
        (continuous_const.mul continuous_id).continuousAt.tendsto
      rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at ht
      exact ht.mono_left nhdsWithin_le_nhds
    have hlim :
        Tendsto (fun a : ℝ ↦ 2 * a - 2 * (1 - c) * Real.arctan ((1 - c) * Real.tan a))
          (𝓝[<] (Real.pi / 2)) (𝓝 (Real.pi - 2 * (1 - c) * (Real.pi / 2))) :=
      h2a.sub (harctan_tend.const_mul (2 * (1 - c)))
    convert hlim using 2
    ring
  have hf_val : ∫ θ in (-(Real.pi / 2))..(Real.pi / 2), f θ = Real.pi * c :=
    tendsto_nhds_unique hprim_tendsto heval_tendsto
  rw [hf_val, inv_mul_cancel₀ (mul_pos Real.pi_pos hc0).ne']

/-- For `c ∈ (0, 1]`, `shiftedKestenMcKayMeasure c` is a probability measure. -/
theorem isProbabilityMeasure_shiftedKestenMcKayMeasure {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) :
    IsProbabilityMeasure (shiftedKestenMcKayMeasure c) := by
  constructor
  rw [shiftedKestenMcKayMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hint : Integrable (shiftedKestenMcKayDensity c) volume := by
    rcases eq_or_lt_of_le hc1 with rfl | hlt
    · have hfin : (volume.withDensity (fun x ↦ ENNReal.ofReal (shiftedArcsineDensity x)))
          Set.univ = 1 := by
        rw [← shiftedArcsineMeasure_eq_withDensity, measure_univ]
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hfin
      have hEq : shiftedKestenMcKayDensity 1 = shiftedArcsineDensity :=
        funext shiftedKestenMcKayDensity_one
      rw [hEq]
      exact ⟨measurable_shiftedArcsineDensity.aestronglyMeasurable, by
        rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ shiftedArcsineDensity_nonneg)]
        exact hfin ▸ ENNReal.one_lt_top⟩
    · set R : ℝ := Real.sqrt (c * (2 - c))
      have hR_lt : R < 1 := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_lt_sqrt (by nlinarith) (by nlinarith [sq_pos_of_pos (sub_pos.mpr hlt)])
      let g : ℝ → ℝ := fun x ↦
        Real.sqrt (c * (2 - c) - (x - 1) ^ 2) / (Real.pi * c * x * (2 - x))
      have hg_cont : ContinuousOn g (Set.Icc (1 - R) (1 + R)) := by
        refine ContinuousOn.div ?_ ?_ fun x hx ↦ ?_
        · exact Continuous.continuousOn
            (Continuous.sqrt (continuous_const.sub ((continuous_id.sub continuous_const).pow 2)))
        · exact Continuous.continuousOn
            ((continuous_const.mul continuous_id).mul (continuous_const.sub continuous_id))
        · exact (mul_pos (mul_pos (mul_pos Real.pi_pos hc0) (by linarith [hx.1]))
            (by linarith [hx.2])).ne'
      have hIntOn :
          IntegrableOn (shiftedKestenMcKayDensity c) (Set.Icc (1 - R) (1 + R)) volume := by
        refine (hg_cont.integrableOn_Icc).congr_fun ?_ measurableSet_Icc
        intro x hx
        by_cases hxoo : x ∈ Set.Ioo (1 - R) (1 + R)
        · have hxoo' : x ∈ Set.Ioo (1 - Real.sqrt (c * (2 - c)))
              (1 + Real.sqrt (c * (2 - c))) := hxoo
          simp [shiftedKestenMcKayDensity_def, hc0, hc1, hxoo', g]
        · have hnot : ¬ (0 < c ∧ c ≤ 1 ∧
              x ∈ Set.Ioo (1 - Real.sqrt (c * (2 - c))) (1 + Real.sqrt (c * (2 - c)))) :=
            fun h ↦ hxoo h.2.2
          have hsq : c * (2 - c) - (x - 1) ^ 2 = 0 := by
            have hR2 : R ^ 2 = c * (2 - c) := Real.sq_sqrt (by nlinarith)
            have hlr : x = 1 - R ∨ x = 1 + R := by
              simp only [Set.mem_Ioo, not_and_or, not_lt] at hxoo
              rcases hxoo with h1 | h2
              · exact Or.inl (le_antisymm h1 hx.1)
              · exact Or.inr (le_antisymm hx.2 h2)
            rcases hlr with rfl | rfl <;> linarith [hR2]
          rw [shiftedKestenMcKayDensity_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)]
          simp [g, hsq]
      refine (hIntOn.integrable_indicator measurableSet_Icc).congr (ae_of_all _ fun x ↦ ?_)
      by_cases hx : x ∈ Set.Icc (1 - R) (1 + R)
      · simp [Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem hx, shiftedKestenMcKayDensity_def]
        exact (ite_eq_right_iff.mpr fun h ↦ absurd ⟨h.2.2.1.le, h.2.2.2.le⟩ hx).symm
  have hfin_lt : ∫⁻ x, ENNReal.ofReal (shiftedKestenMcKayDensity c x) ∂volume < ⊤ := by
    rw [← hasFiniteIntegral_iff_ofReal (ae_of_all _ (shiftedKestenMcKayDensity_nonneg c))]
    exact hint.hasFiniteIntegral
  rw [← ENNReal.ofReal_toReal hfin_lt.ne,
    ← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (shiftedKestenMcKayDensity_nonneg c))
      (measurable_shiftedKestenMcKayDensity c).aestronglyMeasurable,
    integral_shiftedKestenMcKayDensity_eq_one hc0 hc1, ENNReal.ofReal_one]

/-- Bundled `ProbabilityMeasure ℝ` for `shiftedKestenMcKayMeasure c` (`0 < c ≤ 1`). -/
def shiftedKestenMcKayProbMeasure (c : ℝ) (hc0 : 0 < c) (hc1 : c ≤ 1) : ProbabilityMeasure ℝ :=
  ⟨shiftedKestenMcKayMeasure c, isProbabilityMeasure_shiftedKestenMcKayMeasure hc0 hc1⟩

@[simp]
theorem coe_shiftedKestenMcKayProbMeasure (c : ℝ) (hc0 : 0 < c) (hc1 : c ≤ 1) :
    (shiftedKestenMcKayProbMeasure c hc0 hc1 : Measure ℝ) = shiftedKestenMcKayMeasure c := by rfl

/-- Almost every point under `shiftedKestenMcKayMeasure c` (`0 < c ≤ 1`) lies in
`[1 - √(c(2-c)), 1 + √(c(2-c))] ⊆ [0, 2]`. -/
theorem ae_mem_Icc_shiftedKestenMcKayMeasure {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) :
    ∀ᵐ x ∂shiftedKestenMcKayMeasure c,
      x ∈ Set.Icc (1 - Real.sqrt (c * (2 - c))) (1 + Real.sqrt (c * (2 - c))) := by
  have : IsProbabilityMeasure (shiftedKestenMcKayMeasure c) :=
    isProbabilityMeasure_shiftedKestenMcKayMeasure hc0 hc1
  have hcompl :
      {a : ℝ | a ∉ Set.Icc (1 - Real.sqrt (c * (2 - c))) (1 + Real.sqrt (c * (2 - c)))} =
        (Set.Icc (1 - Real.sqrt (c * (2 - c))) (1 + Real.sqrt (c * (2 - c))))ᶜ := rfl
  rw [ae_iff, hcompl, shiftedKestenMcKayMeasure_def, withDensity_apply _ measurableSet_Icc.compl,
    setLIntegral_eq_zero_iff measurableSet_Icc.compl
      (measurable_shiftedKestenMcKayDensity c).ennreal_ofReal]
  refine ae_of_all _ fun x hx ↦ ?_
  rw [Set.mem_compl_iff] at hx
  have hzero : shiftedKestenMcKayDensity c x = 0 := by
    rw [shiftedKestenMcKayDensity_def, ite_eq_right_iff]
    rintro ⟨_, _, hxoo⟩
    exact absurd ⟨hxoo.1.le, hxoo.2.le⟩ hx
  simp [hzero]

/-- `shiftedKestenMcKayProbMeasure c hc0 hc1` is supported in `[0, 2]`. -/
theorem ae_mem_zero_two_shiftedKestenMcKayMeasure {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) :
    ∀ᵐ x ∂shiftedKestenMcKayMeasure c, x ∈ Set.Icc (0 : ℝ) 2 := by
  filter_upwards [ae_mem_Icc_shiftedKestenMcKayMeasure hc0 hc1] with x hx
  have hr : Real.sqrt (c * (2 - c)) ≤ 1 := by
    rw [Real.sqrt_le_one]
    nlinarith [sq_nonneg (1 - c)]
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- `shiftedKestenMcKayProbMeasure c hc0 hc1` is uniquely determined by its moments. -/
theorem isMomentDeterminate_shiftedKestenMcKayProbMeasure {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) :
    ProbabilityTheory.IsMomentDeterminate (shiftedKestenMcKayProbMeasure c hc0 hc1) :=
  ProbabilityTheory.isMomentDeterminate_of_isCompact_support isCompact_Icc
    (ae_iff.mp (ae_mem_zero_two_shiftedKestenMcKayMeasure hc0 hc1))

/-- Predicate asserting that two infinite real arrays `X, Y : Ω → ℕ → ℕ → ℝ` have mutually
independent standard normal entries `gaussianReal 0 1` under `P` (`LSD_blockCov.tex` line 149). -/
def IsTwoIndepStandardGaussianArrays {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X Y : Ω → ℕ → ℕ → ℝ) : Prop :=
  ProbabilityTheory.iIndepFun (fun bijk : Bool × ℕ × ℕ ↦ fun ω ↦
    if bijk.1 = true then X ω bijk.2.1 bijk.2.2 else Y ω bijk.2.1 bijk.2.2) P ∧
  (∀ b i j, ProbabilityTheory.HasLaw
    (fun ω ↦ if b = true then X ω i j else Y ω i j) (gaussianReal 0 1) P)

/-- Unfolding characterization of `IsTwoIndepStandardGaussianArrays`. -/
@[simp]
theorem isTwoIndepStandardGaussianArrays_iff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X Y : Ω → ℕ → ℕ → ℝ) :
    IsTwoIndepStandardGaussianArrays P X Y ↔
      ProbabilityTheory.iIndepFun (fun bijk : Bool × ℕ × ℕ ↦ fun ω ↦
        if bijk.1 = true then X ω bijk.2.1 bijk.2.2 else Y ω bijk.2.1 bijk.2.2) P ∧
      (∀ b i j, ProbabilityTheory.HasLaw
        (fun ω ↦ if b = true then X ω i j else Y ω i j) (gaussianReal 0 1) P) := by rfl

/-- Each entry `(X · i j)` and `(Y · i j)` of `IsTwoIndepStandardGaussianArrays` has law
`gaussianReal 0 1`. -/
theorem IsTwoIndepStandardGaussianArrays.hasLaw_entry {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X Y : Ω → ℕ → ℕ → ℝ} (hXY : IsTwoIndepStandardGaussianArrays P X Y)
    (i j : ℕ) :
    ProbabilityTheory.HasLaw (fun ω ↦ X ω i j) (gaussianReal 0 1) P ∧
      ProbabilityTheory.HasLaw (fun ω ↦ Y ω i j) (gaussianReal 0 1) P :=
  ⟨by simpa using hXY.2 true i j, by simpa using hXY.2 false i j⟩

/-- The two infinite arrays `X` and `Y` in `IsTwoIndepStandardGaussianArrays` are independent
as random arrays (`ℕ → ℕ → ℝ`). -/
theorem IsTwoIndepStandardGaussianArrays.indepFun_arrays {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X Y : Ω → ℕ → ℕ → ℝ}
    (hXY : IsTwoIndepStandardGaussianArrays P X Y) :
    ProbabilityTheory.IndepFun X Y P := by
  let S : Set (Bool × ℕ × ℕ) := {p | p.1 = true}
  let T : Set (Bool × ℕ × ℕ) := {p | p.1 = false}
  have hST : Disjoint S T := by
    rw [Set.disjoint_left]
    intro p hpS hpT
    simp only [S, T, Set.mem_ofPred_eq] at hpS hpT
    exact Bool.false_ne_true (hpT.symm.trans hpS)
  have hm : ∀ bijk : Bool × ℕ × ℕ, AEMeasurable (fun ω ↦
      if bijk.1 = true then X ω bijk.2.1 bijk.2.2 else Y ω bijk.2.1 bijk.2.2) P :=
    fun bijk ↦ (hXY.2 bijk.1 bijk.2.1 bijk.2.2).aemeasurable
  have hind := ProbabilityTheory.iIndepFun.indepFun_set₀ hST hXY.1 hm
  let π₁ : (S → ℝ) → (ℕ → ℕ → ℝ) := fun f i j ↦ f ⟨(true, i, j), rfl⟩
  let π₂ : (T → ℝ) → (ℕ → ℕ → ℝ) := fun g i j ↦ g ⟨(false, i, j), rfl⟩
  have hπ₁ : Measurable π₁ :=
    measurable_pi_iff.mpr fun _ ↦ measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
  have hπ₂ : Measurable π₂ :=
    measurable_pi_iff.mpr fun _ ↦ measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
  have hXeq : (π₁ ∘ fun ω (x : S) ↦
      if x.1.1 = true then X ω x.1.2.1 x.1.2.2 else Y ω x.1.2.1 x.1.2.2) = X := by
    ext ω i j; simp [π₁]
  have hYeq : (π₂ ∘ fun ω (y : T) ↦
      if y.1.1 = true then X ω y.1.2.1 y.1.2.2 else Y ω y.1.2.1 y.1.2.2) = Y := by
    ext ω i j; simp [π₂]
  rw [← hXeq, ← hYeq]
  exact hind.comp hπ₁ hπ₂

/-- **Section 1.2 Conjecture** (`LSD_blockCov.tex` lines 162–164): for independent infinite
standard normal matrices `X, Y` and dimension sequence `p` satisfying `2p/n → c ∈ (0, 1)`,
the limiting empirical spectral distribution of `\tilde{Σ}_n \tilde{Σ}_{n,0}⁻¹` is almost surely
the shifted (generalized) Kesten–McKay law `shiftedKestenMcKayProbMeasure c`. -/
def generalRatioKestenMcKayConjecture.{u} : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ℕ → ℕ → ℝ} (_hXY : IsTwoIndepStandardGaussianArrays P X Y)
    {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) {p : ℕ → ℕ}
    (_hp : Tendsto (fun n : ℕ ↦ (2 * p n : ℝ) / n) atTop (𝓝 c)),
    ∀ᵐ ω ∂P,
      Tendsto
        (fun n : ℕ ↦
          sampleBlockCorrSpectralMeasure
            (upperLeftSubmatrix (X ω) (p n) (n - 1))
            (upperLeftSubmatrix (Y ω) (p n) (n - 1)))
        atTop (𝓝 (shiftedKestenMcKayProbMeasure c hc0 hc1.le))

/-- Definitional unfolding of `generalRatioKestenMcKayConjecture`. -/
theorem generalRatioKestenMcKayConjecture_def.{u} :
    generalRatioKestenMcKayConjecture.{u} ↔
      ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {X Y : Ω → ℕ → ℕ → ℝ} (_hXY : IsTwoIndepStandardGaussianArrays P X Y)
        {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) {p : ℕ → ℕ}
        (_hp : Tendsto (fun n : ℕ ↦ (2 * p n : ℝ) / n) atTop (𝓝 c)),
        ∀ᵐ ω ∂P,
          Tendsto
            (fun n : ℕ ↦
              sampleBlockCorrSpectralMeasure
                (upperLeftSubmatrix (X ω) (p n) (n - 1))
                (upperLeftSubmatrix (Y ω) (p n) (n - 1)))
            atTop (𝓝 (shiftedKestenMcKayProbMeasure c hc0 hc1.le)) := by rfl

end ShiftedKestenMcKay

end Papers.arxiv_2201_07621

end
