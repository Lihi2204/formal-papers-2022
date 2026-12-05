module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reza Aghazadeh Ayoubi, Umberto Spagnolini,
   "Performance of dense wireless networks in 5G and beyond using stochastic geometry",
   arXiv:2202.10363 (v1), https://arxiv.org/abs/2202.10363. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2202_10363.Defs
public import Mathlib.Basic.Real.Sign
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.Independence.Basic

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Probability.Independence.Integration

/-!
# Multipath NLOS Geometry, MRC Optimality, Noise/Blockage, and Augmented CF

This module formalizes multipath NLOS reflected-path geometry, Maximal Ratio Combining (MRC)
Rayleigh-quotient optimality, MRC outage event equivalences with additive noise and dynamic
blockage, the product characteristic function for independent branch interferences, and the
augmented NLOS characteristic function formulas and compiled errata witnesses for Reza Aghazadeh
Ayoubi and Umberto Spagnolini, *Performance of dense wireless networks in 5G and beyond using
stochastic geometry* (`arXiv:2202.10363v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2202_10363.nlosPathRadius`, `Papers.arxiv_2202_10363.nlosPathDist`,
  `Papers.arxiv_2202_10363.meanNlosPathRadius`, `Papers.arxiv_2202_10363.meanNlosPathDist`:
  Weyl-model single-bounce NLOS reflected ground distance, 3D path distance, lower/upper
  distance bounds, and angular mean radius/distance bounds.
- `Papers.arxiv_2202_10363.rayleighSIR`, `Papers.arxiv_2202_10363.mrcWeights`,
  `Papers.arxiv_2202_10363.scSIR`, `Papers.arxiv_2202_10363.rayleighSIR_mrcWeights`,
  `Papers.arxiv_2202_10363.rayleighSIR_le_mrcWeights`,
  `Papers.arxiv_2202_10363.scSIR_le_rayleighSIR_mrcWeights`: Rayleigh-quotient SIR objective,
  selection combining comparison, and optimality of the normalized inverse-variance MRC combiner.
- `Papers.arxiv_2202_10363.mrcAlpha`, `Papers.arxiv_2202_10363.mrcThreshold`,
  `Papers.arxiv_2202_10363.mrc_outage_event_iff`,
  `Papers.arxiv_2202_10363.mrc_noise_blockage_outage_iff`,
  `Papers.arxiv_2202_10363.erratum_pserviceNLOSMRC_counterexample`,
  `Papers.arxiv_2202_10363.erratum_pserviceNoise_counterexample`,
  `Papers.arxiv_2202_10363.erratum_serviceDynamicBlockage_counterexample`,
  `Papers.arxiv_2202_10363.erratum_probMRC_spurious_sigma_counterexample`: outage event
  equivalences with additive noise and binary path blockage, plus concrete counterexamples for the
  denominator typos in `eq:PserviceNLOSMRC`, `eq:PservieConsiderNoise`, and
  `eq:ServiceDynamicBlockage`, and the spurious `\sigma` in `eq:ProbMRC`.
- `Papers.arxiv_2202_10363.charFun_sum_mul_eq_prod`,
  `Papers.arxiv_2202_10363.serviceProb_mrc_eq`: product factorization of the characteristic
  function for weighted sums of independent interferences and service probability equivalence.
- `Papers.arxiv_2202_10363.psiAugmented1`, `Papers.arxiv_2202_10363.psiAugmented2`,
  `Papers.arxiv_2202_10363.psiAugmented`,
  `Papers.arxiv_2202_10363.erratum_append3_limit_gt_one`:
  augmented NLOS characteristic function terms and proof that `‖psiAugmented ... ω‖ > 1` for
  small `ω > 0`, refuting its validity as a probability characteristic function.

## Source correspondence (`arXiv:2202.10363v1`)

- `Content/NLOS_Noise_Blockage.tex`: `eq:DistanceNLOS`, `eq:PserviceNLOSMRC`, `eq:CFNLOSMRC`,
  `eq:PservieConsiderNoise`, `eq:ServiceDynamicBlockage`.
- `Content/Append_2.tex`: `eq:RayleighQuotient`, `eq:QuotientEigMax`, `eq:ProbMRC`,
  `eq:MRC_Interf_Proof`, `eq:CFMRC`.
- `Content/Append_3.tex`: augmented NLOS factors `Ψ₁`, `Ψ₂`, and `Ψ_I`.

## Formalization Notes

- `eq:PserviceNLOSMRC` in `Content/NLOS_Noise_Blockage.tex` prints `\bar{I}_\ell^2` instead of
  `\bar{I}_\ell` in the right-hand side threshold denominator
  (`erratum_pserviceNLOSMRC_counterexample`).
- `eq:ProbMRC` (`Content/Append_2.tex:16`) prints an undefined factor `\sigma` in `\sigma / T`
  that is dropped in `eq:MRC_Interf_Proof` (`erratum_probMRC_spurious_sigma_counterexample`).
- `eq:PservieConsiderNoise` and `eq:ServiceDynamicBlockage` omit `+\sigma_n^2` in the right-hand
  side threshold denominator, while the true MRC equivalence (`mrc_noise_blockage_outage_iff`) uses
  `Ibar l + σnSq`.
- `Content/Append_3.tex` has a positive sign and mismatched exponent/normalization in `Ψ₂(ω)`,
  causing `Ψ₂(ω) → exp(π λ d √(h² + d²) (2 + βbar^α C_{α/2} / C_α)) > 1` as `ω → 0⁺` so
  `‖psiAugmented L ... ω‖ > 1` for small `ω > 0` (`erratum_append3_limit_gt_one`).
-/

public section

noncomputable section

namespace Papers.arxiv_2202_10363

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

/-! ### NLOS reflected path geometry -/

/-- Ground path length `d + √(R₀² + d² - 2 d R₀ cos η)` of a single-bounce NLOS link reflected
from a circle of radius `d` around a user at LOS ground distance `R₀` and reflection angle `η`. -/
def nlosPathRadius (R₀ d η : ℝ) : ℝ :=
  d + Real.sqrt (R₀ ^ 2 + d ^ 2 - 2 * d * R₀ * Real.cos η)

theorem nlosPathRadius_def (R₀ d η : ℝ) :
    nlosPathRadius R₀ d η = d + Real.sqrt (R₀ ^ 2 + d ^ 2 - 2 * d * R₀ * Real.cos η) := by
  rfl

/-- Three-dimensional NLOS path distance `√(nlosPathRadius R₀ d η ^ 2 + h ^ 2)` to an access
point at height `h`. -/
def nlosPathDist (R₀ d η h : ℝ) : ℝ :=
  Real.sqrt (nlosPathRadius R₀ d η ^ 2 + h ^ 2)

theorem nlosPathDist_def (R₀ d η h : ℝ) :
    nlosPathDist R₀ d η h = Real.sqrt (nlosPathRadius R₀ d η ^ 2 + h ^ 2) := by
  rfl

/-- The law-of-cosines radicand in `nlosPathRadius` is bounded below by `(R₀ - d) ^ 2` for
nonnegative `R₀` and `d`. -/
theorem nlosPathRadius_inner_nonneg {R₀ d : ℝ} (hR : 0 ≤ R₀) (hd : 0 ≤ d) (η : ℝ) :
    (R₀ - d) ^ 2 ≤ R₀ ^ 2 + d ^ 2 - 2 * d * R₀ * Real.cos η := by
  have hcos : 2 * d * R₀ * Real.cos η ≤ 2 * d * R₀ :=
    mul_le_of_le_one_right (by positivity) (Real.cos_le_one η)
  have hsq : (R₀ - d) ^ 2 = R₀ ^ 2 + d ^ 2 - 2 * d * R₀ := by ring
  linarith

/-- Every NLOS ground path length is at least the direct LOS ground distance `R₀`. -/
theorem le_nlosPathRadius {R₀ d : ℝ} (hR : 0 ≤ R₀) (hd : 0 ≤ d) (η : ℝ) :
    R₀ ≤ nlosPathRadius R₀ d η := by
  rw [nlosPathRadius_def]
  have hsq := Real.sqrt_le_sqrt (nlosPathRadius_inner_nonneg hR hd η)
  rw [Real.sqrt_sq_eq_abs] at hsq
  linarith [le_abs_self (R₀ - d)]

/-- Every NLOS ground path length is bounded above by `R₀ + 2 * d`. -/
theorem nlosPathRadius_le_add_two_mul {R₀ d : ℝ} (hR : 0 ≤ R₀) (hd : 0 ≤ d) (η : ℝ) :
    nlosPathRadius R₀ d η ≤ R₀ + 2 * d := by
  rw [nlosPathRadius_def]
  have hcos : -(2 * d * R₀) ≤ 2 * d * R₀ * Real.cos η := by
    have hmul := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos η) (by positivity : 0 ≤ 2 * d * R₀)
    linarith
  have hinner : R₀ ^ 2 + d ^ 2 - 2 * d * R₀ * Real.cos η ≤ (R₀ + d) ^ 2 := by
    have hsq : (R₀ + d) ^ 2 = R₀ ^ 2 + d ^ 2 + 2 * d * R₀ := by ring
    linarith
  have hsqrt := (Real.sqrt_le_sqrt hinner).trans_eq (Real.sqrt_sq (add_nonneg hR hd))
  linarith

/-- The 3D direct LOS distance `√(R₀² + h²)` does not exceed the 3D NLOS distance. -/
theorem losDist_le_nlosPathDist {R₀ d : ℝ} (hR : 0 ≤ R₀) (hd : 0 ≤ d) (η h : ℝ) :
    Real.sqrt (R₀ ^ 2 + h ^ 2) ≤ nlosPathDist R₀ d η h := by
  rw [nlosPathDist_def]
  have hrad := le_nlosPathRadius hR hd η
  have hsq : R₀ ^ 2 ≤ nlosPathRadius R₀ d η ^ 2 := by nlinarith
  exact Real.sqrt_le_sqrt (by linarith)

/-- Continuity of `nlosPathRadius R₀ d` as a function of the reflection angle `η`. -/
@[fun_prop]
theorem continuous_nlosPathRadius (R₀ d : ℝ) : Continuous (nlosPathRadius R₀ d) := by
  have heq : nlosPathRadius R₀ d =
      fun η ↦ d + Real.sqrt (R₀ ^ 2 + d ^ 2 - 2 * d * R₀ * Real.cos η) := by
    ext η
    exact nlosPathRadius_def R₀ d η
  rw [heq]
  exact continuous_const.add
    (Continuous.sqrt (continuous_const.sub (continuous_const.mul Real.continuous_cos)))

/-- Mean NLOS ground distance `(2π)⁻¹ ∫₀^{2π} nlosPathRadius R₀ d η dη` averaged uniformly over
the reflection angle `η`. -/
def meanNlosPathRadius (R₀ d : ℝ) : ℝ :=
  (∫ η in (0 : ℝ)..(2 * Real.pi), nlosPathRadius R₀ d η) / (2 * Real.pi)

theorem meanNlosPathRadius_def (R₀ d : ℝ) :
    meanNlosPathRadius R₀ d =
      (∫ η in (0 : ℝ)..(2 * Real.pi), nlosPathRadius R₀ d η) / (2 * Real.pi) := by
  rfl

/-- The mean NLOS ground distance is at least the direct LOS ground distance `R₀`. -/
theorem le_meanNlosPathRadius {R₀ d : ℝ} (hR : 0 ≤ R₀) (hd : 0 ≤ d) :
    R₀ ≤ meanNlosPathRadius R₀ d := by
  rw [meanNlosPathRadius_def, le_div_iff₀ (by positivity)]
  have hint := intervalIntegral.integral_mono_on (μ := volume) (by positivity)
    intervalIntegrable_const
    ((continuous_nlosPathRadius R₀ d).intervalIntegrable 0 (2 * Real.pi))
    (fun η _ ↦ le_nlosPathRadius hR hd η)
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hint
  linarith

/-- The mean NLOS ground distance is bounded above by `R₀ + 2 * d`. -/
theorem meanNlosPathRadius_le_add_two_mul {R₀ d : ℝ} (hR : 0 ≤ R₀) (hd : 0 ≤ d) :
    meanNlosPathRadius R₀ d ≤ R₀ + 2 * d := by
  rw [meanNlosPathRadius_def, div_le_iff₀ (by positivity)]
  have hint := intervalIntegral.integral_mono_on (μ := volume) (by positivity)
    ((continuous_nlosPathRadius R₀ d).intervalIntegrable 0 (2 * Real.pi))
    intervalIntegrable_const (fun η _ ↦ nlosPathRadius_le_add_two_mul hR hd η)
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hint
  linarith

/-- When the reflection circle radius `d` vanishes, `meanNlosPathRadius R₀ 0` reduces to `R₀`. -/
theorem meanNlosPathRadius_zero_right {R₀ : ℝ} (hR : 0 ≤ R₀) :
    meanNlosPathRadius R₀ 0 = R₀ :=
  le_antisymm (by simpa using meanNlosPathRadius_le_add_two_mul hR le_rfl)
    (le_meanNlosPathRadius hR le_rfl)

/-- Mean NLOS 3D path distance `D̄_ℓ = √(R̄_{o,ℓ}² + h²)` (`NLOS_Noise_Blockage.tex:62`). -/
def meanNlosPathDist (R₀ d h : ℝ) : ℝ :=
  Real.sqrt (meanNlosPathRadius R₀ d ^ 2 + h ^ 2)

theorem meanNlosPathDist_def (R₀ d h : ℝ) :
    meanNlosPathDist R₀ d h = Real.sqrt (meanNlosPathRadius R₀ d ^ 2 + h ^ 2) := by
  rfl

/-- The 3D direct LOS distance `√(R₀² + h²)` does not exceed `meanNlosPathDist R₀ d h`. -/
theorem losDist_le_meanNlosPathDist {R₀ d : ℝ} (hR : 0 ≤ R₀) (hd : 0 ≤ d) (h : ℝ) :
    Real.sqrt (R₀ ^ 2 + h ^ 2) ≤ meanNlosPathDist R₀ d h := by
  rw [meanNlosPathDist_def]
  have hr := le_meanNlosPathRadius hR hd
  exact Real.sqrt_le_sqrt (by nlinarith)

/-- Upper bound `meanNlosPathDist R₀ d h ≤ √((R₀ + 2 d)² + h²)`. -/
theorem meanNlosPathDist_le_add_two_mul {R₀ d : ℝ} (hR : 0 ≤ R₀) (hd : 0 ≤ d) (h : ℝ) :
    meanNlosPathDist R₀ d h ≤ Real.sqrt ((R₀ + 2 * d) ^ 2 + h ^ 2) := by
  rw [meanNlosPathDist_def]
  have h0 := le_meanNlosPathRadius hR hd
  have hr := meanNlosPathRadius_le_add_two_mul hR hd
  exact Real.sqrt_le_sqrt (by nlinarith)

/-- When `d = 0`, `meanNlosPathDist R₀ 0 h` reduces to the LOS distance `√(R₀² + h²)`. -/
theorem meanNlosPathDist_zero_right {R₀ : ℝ} (hR : 0 ≤ R₀) (h : ℝ) :
    meanNlosPathDist R₀ 0 h = Real.sqrt (R₀ ^ 2 + h ^ 2) := by
  rw [meanNlosPathDist_def, meanNlosPathRadius_zero_right hR]

/-! ### MRC Rayleigh quotient maximization -/

/-- Rayleigh quotient SIR `‖cᴴ h‖² / ∑ l, dBar l * ‖c l‖²` for channel vector `h`, positive
diagonal interference-plus-noise powers `dBar`, and linear combiner `c`. -/
def rayleighSIR {L : ℕ} (h : Fin L → ℂ) (dBar : Fin L → ℝ) (c : Fin L → ℂ) : ℝ :=
  ‖∑ l, star (c l) * h l‖ ^ 2 / (∑ l, dBar l * ‖c l‖ ^ 2)

theorem rayleighSIR_def {L : ℕ} (h : Fin L → ℂ) (dBar : Fin L → ℝ) (c : Fin L → ℂ) :
    rayleighSIR h dBar c = ‖∑ l, star (c l) * h l‖ ^ 2 / (∑ l, dBar l * ‖c l‖ ^ 2) := by
  rfl

/-- Distortionless MRC combiner weights `D̄⁻¹ h / (hᴴ D̄⁻¹ h)`. -/
def mrcWeights {L : ℕ} (h : Fin L → ℂ) (dBar : Fin L → ℝ) : Fin L → ℂ :=
  fun l ↦ ((dBar l : ℂ)⁻¹ * h l) / ((∑ j, ‖h j‖ ^ 2 / dBar j : ℝ) : ℂ)

theorem mrcWeights_def {L : ℕ} (h : Fin L → ℂ) (dBar : Fin L → ℝ) :
    mrcWeights h dBar = fun l ↦ ((dBar l : ℂ)⁻¹ * h l) / ((∑ j, ‖h j‖ ^ 2 / dBar j : ℝ) : ℂ) := by
  rfl

@[simp]
theorem mrcWeights_apply {L : ℕ} (h : Fin L → ℂ) (dBar : Fin L → ℝ) (l : Fin L) :
    mrcWeights h dBar l = ((dBar l : ℂ)⁻¹ * h l) / ((∑ j, ‖h j‖ ^ 2 / dBar j : ℝ) : ℂ) := by
  rfl

private lemma mrc_denom_pos {L : ℕ} {h : Fin L → ℂ} {dBar : Fin L → ℝ}
    (hd : ∀ l, 0 < dBar l) (hh : h ≠ 0) :
    0 < ∑ j, ‖h j‖ ^ 2 / dBar j := by
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hh
  have hj_pos : 0 < ‖h j₀‖ ^ 2 / dBar j₀ :=
    div_pos (pow_pos (norm_pos_iff.mpr hj₀) 2) (hd j₀)
  exact lt_of_lt_of_le hj_pos (Finset.single_le_sum (f := fun j ↦ ‖h j‖ ^ 2 / dBar j)
    (fun j _ ↦ div_nonneg (sq_nonneg ‖h j‖) (hd j).le) (Finset.mem_univ j₀))

private lemma star_mul_self_complex (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.conj_mul']
  push_cast
  rfl

/-- The normalized MRC combiner satisfies the distortionless unit-gain identity `c_optᴴ h = 1`. -/
theorem mrcWeights_inner_h {L : ℕ} {h : Fin L → ℂ} {dBar : Fin L → ℝ}
    (hd : ∀ l, 0 < dBar l) (hh : h ≠ 0) :
    ∑ l, star (mrcWeights h dBar l) * h l = 1 := by
  set S : ℝ := ∑ j, ‖h j‖ ^ 2 / dBar j
  have hS : S ≠ 0 := (mrc_denom_pos hd hh).ne'
  have hterm : ∀ l : Fin L,
      star (mrcWeights h dBar l) * h l = ((‖h l‖ ^ 2 / dBar l : ℝ) : ℂ) / (S : ℂ) := by
    intro l
    rw [mrcWeights_apply, star_div₀, star_mul, star_inv₀]
    simp only [Complex.star_def, Complex.conj_ofReal]
    rw [← Complex.star_def]
    have hmul : star (h l) * (dBar l : ℂ)⁻¹ / (S : ℂ) * h l =
        ((dBar l : ℂ)⁻¹ * (star (h l) * h l)) / (S : ℂ) := by ring
    rw [hmul, star_mul_self_complex]
    push_cast
    rw [div_eq_mul_inv, mul_comm ((dBar l : ℂ)⁻¹)]
    ring
  simp_rw [hterm, ← Finset.sum_div]
  have hsum : (∑ l : Fin L, ((‖h l‖ ^ 2 / dBar l : ℝ) : ℂ)) = (S : ℂ) := by
    dsimp [S]
    push_cast
    rfl
  rw [hsum, div_self (Complex.ofReal_ne_zero.mpr hS)]

/-- Weighted interference-plus-noise variance `c_optᴴ D̄ c_opt` equals `(hᴴ D̄⁻¹ h)⁻¹`. -/
theorem mrcWeights_weighted_norm_sq {L : ℕ} {h : Fin L → ℂ} {dBar : Fin L → ℝ}
    (hd : ∀ l, 0 < dBar l) (hh : h ≠ 0) :
    ∑ l, dBar l * ‖mrcWeights h dBar l‖ ^ 2 = (∑ j, ‖h j‖ ^ 2 / dBar j)⁻¹ := by
  set S : ℝ := ∑ j, ‖h j‖ ^ 2 / dBar j
  have hS_pos : 0 < S := mrc_denom_pos hd hh
  have hterm : ∀ l : Fin L,
      dBar l * ‖mrcWeights h dBar l‖ ^ 2 = (‖h l‖ ^ 2 / dBar l) / S ^ 2 := by
    intro l
    have hd_pos : 0 < dBar l := hd l
    rw [mrcWeights_apply, norm_div, norm_mul, norm_inv, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hd_pos.le, Real.norm_of_nonneg hS_pos.le]
    field_simp
  simp_rw [hterm, ← Finset.sum_div]
  change S / S ^ 2 = S⁻¹
  field_simp

/-- The Rayleigh quotient SIR achieved by `mrcWeights` equals `∑ l, ‖h l‖ ^ 2 / dBar l`. -/
theorem rayleighSIR_mrcWeights {L : ℕ} {h : Fin L → ℂ} {dBar : Fin L → ℝ}
    (hd : ∀ l, 0 < dBar l) (hh : h ≠ 0) :
    rayleighSIR h dBar (mrcWeights h dBar) = ∑ l, ‖h l‖ ^ 2 / dBar l := by
  rw [rayleighSIR_def, mrcWeights_inner_h hd hh, mrcWeights_weighted_norm_sq hd hh]
  simp [div_inv_eq_mul]

/-- Optimality of MRC: for any nonzero combiner `c`, `rayleighSIR h dBar c` is bounded above by
`rayleighSIR h dBar (mrcWeights h dBar)`. -/
theorem rayleighSIR_le_mrcWeights {L : ℕ} {h : Fin L → ℂ} {dBar : Fin L → ℝ} {c : Fin L → ℂ}
    (hd : ∀ l, 0 < dBar l) (hh : h ≠ 0) (hc : 0 < ∑ l, dBar l * ‖c l‖ ^ 2) :
    rayleighSIR h dBar c ≤ rayleighSIR h dBar (mrcWeights h dBar) := by
  rw [rayleighSIR_def, rayleighSIR_mrcWeights hd hh, div_le_iff₀ hc]
  have htri : ‖∑ l : Fin L, star (c l) * h l‖ ≤
      ∑ l : Fin L, (Real.sqrt (dBar l) * ‖c l‖) * (‖h l‖ / Real.sqrt (dBar l)) := by
    refine (norm_sum_le Finset.univ _).trans_eq ?_
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hsq_ne : Real.sqrt (dBar l) ≠ 0 := (Real.sqrt_pos.mpr (hd l)).ne'
    rw [norm_mul, norm_star]
    field_simp
  have hsq1 : ‖∑ l : Fin L, star (c l) * h l‖ ^ 2 ≤
      (∑ l : Fin L, (Real.sqrt (dBar l) * ‖c l‖) * (‖h l‖ / Real.sqrt (dBar l))) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun l : Fin L ↦ Real.sqrt (dBar l) * ‖c l‖)
    (fun l : Fin L ↦ ‖h l‖ / Real.sqrt (dBar l))
  have hf : (∑ l : Fin L, (Real.sqrt (dBar l) * ‖c l‖) ^ 2) = ∑ l : Fin L, dBar l * ‖c l‖ ^ 2 := by
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [mul_pow, Real.sq_sqrt (hd l).le]
  have hg : (∑ l : Fin L, (‖h l‖ / Real.sqrt (dBar l)) ^ 2) = ∑ l : Fin L, ‖h l‖ ^ 2 / dBar l := by
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [div_pow, Real.sq_sqrt (hd l).le]
  rw [hf, hg] at hcs
  exact (hsq1.trans hcs).trans_eq (mul_comm _ _)

/-- Selection combining (SC) SIR selecting the branch with the largest single-path SIR
(`NLOS_Noise_Blockage.tex:80`). -/
def scSIR {L : ℕ} (h : Fin L → ℂ) (dBar : Fin L → ℝ) (hL : 0 < L) : ℝ :=
  Finset.sup' Finset.univ ⟨⟨0, hL⟩, Finset.mem_univ _⟩ (fun l ↦ ‖h l‖ ^ 2 / dBar l)

theorem scSIR_def {L : ℕ} (h : Fin L → ℂ) (dBar : Fin L → ℝ) (hL : 0 < L) :
    scSIR h dBar hL =
      Finset.sup' Finset.univ ⟨⟨0, hL⟩, Finset.mem_univ _⟩ (fun l ↦ ‖h l‖ ^ 2 / dBar l) := by
  rfl

/-- Evaluating `rayleighSIR` on a single-branch selector `Pi.single l 1` yields
`‖h l‖² / dBar l`. -/
theorem rayleighSIR_single {L : ℕ} (h : Fin L → ℂ) (dBar : Fin L → ℝ) (l : Fin L) :
    rayleighSIR h dBar (Pi.single l (1 : ℂ)) = ‖h l‖ ^ 2 / dBar l := by
  rw [rayleighSIR_def]
  have hnum : (∑ j : Fin L, star ((Pi.single l (1 : ℂ) : Fin L → ℂ) j) * h j) = h l := by
    have hterm : ∀ j : Fin L,
        star ((Pi.single l (1 : ℂ) : Fin L → ℂ) j) * h j = if j = l then h l else 0 := by
      intro j
      by_cases hj : j = l
      · subst hj; simp
      · simp [hj]
    simp_rw [hterm]
    simp
  have hden : (∑ j : Fin L, dBar j * ‖(Pi.single l (1 : ℂ) : Fin L → ℂ) j‖ ^ 2) = dBar l := by
    have hterm : ∀ j : Fin L,
        dBar j * ‖(Pi.single l (1 : ℂ) : Fin L → ℂ) j‖ ^ 2 = if j = l then dBar l else 0 := by
      intro j
      by_cases hj : j = l
      · subst hj; simp
      · simp [hj]
    simp_rw [hterm]
    simp
  rw [hnum, hden]

/-- MRC outperforms selection combining (`NLOS_Noise_Blockage.tex:80`):
`scSIR h dBar hL ≤ rayleighSIR h dBar (mrcWeights h dBar)`. -/
theorem scSIR_le_rayleighSIR_mrcWeights {L : ℕ} {h : Fin L → ℂ} {dBar : Fin L → ℝ}
    (hL : 0 < L) (hd : ∀ l, 0 < dBar l) (hh : h ≠ 0) :
    scSIR h dBar hL ≤ rayleighSIR h dBar (mrcWeights h dBar) := by
  rw [scSIR_def, rayleighSIR_mrcWeights hd hh]
  refine Finset.sup'_le _ _ fun l _ ↦ ?_
  exact Finset.single_le_sum (f := fun j ↦ ‖h j‖ ^ 2 / dBar j)
    (fun j _ ↦ div_nonneg (sq_nonneg ‖h j‖) (hd j).le) (Finset.mem_univ l)

/-! ### MRC outage event equivalence, noise, blockage, and erratum witness -/

/-- Branch interference weight `α_l = ‖h l‖² / dBar_l²` in the reduced MRC outage inequality. -/
def mrcAlpha {L : ℕ} (h : Fin L → ℂ) (dBar : Fin L → ℝ) (l : Fin L) : ℝ :=
  ‖h l‖ ^ 2 / (dBar l) ^ 2

theorem mrcAlpha_def {L : ℕ} (h : Fin L → ℂ) (dBar : Fin L → ℝ) (l : Fin L) :
    mrcAlpha h dBar l = ‖h l‖ ^ 2 / (dBar l) ^ 2 := by
  rfl

/-- Reduced MRC threshold `(∑ l, ‖h l‖² / dBar_l)² / T` for SIR threshold `T`. -/
def mrcThreshold {L : ℕ} (h : Fin L → ℂ) (dBar : Fin L → ℝ) (T : ℝ) : ℝ :=
  (∑ l, ‖h l‖ ^ 2 / dBar l) ^ 2 / T

theorem mrcThreshold_def {L : ℕ} (h : Fin L → ℂ) (dBar : Fin L → ℝ) (T : ℝ) :
    mrcThreshold h dBar T = (∑ l, ‖h l‖ ^ 2 / dBar l) ^ 2 / T := by
  rfl

/-- Equivalence between the Rayleigh-combiner MRC service inequality and the reduced weighted
interference threshold inequality. -/
theorem mrc_outage_event_iff {L : ℕ} {h : Fin L → ℂ} {dBar : Fin L → ℝ} {T : ℝ}
    (hd : ∀ l, 0 < dBar l) (hh : h ≠ 0) (_hT : 0 < T) (I : Fin L → ℝ) :
    (∑ l, I l * ‖mrcWeights h dBar l‖ ^ 2 < ‖∑ l, star (mrcWeights h dBar l) * h l‖ ^ 2 / T) ↔
      (∑ l, mrcAlpha h dBar l * I l < mrcThreshold h dBar T) := by
  set S : ℝ := ∑ j, ‖h j‖ ^ 2 / dBar j
  have hS_pos : 0 < S := mrc_denom_pos hd hh
  have hS2_pos : 0 < S ^ 2 := sq_pos_of_pos hS_pos
  have hlhs : (∑ l : Fin L, I l * ‖mrcWeights h dBar l‖ ^ 2) =
      (∑ l : Fin L, mrcAlpha h dBar l * I l) / S ^ 2 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [mrcWeights_apply, mrcAlpha_def, norm_div, norm_mul, norm_inv, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg (hd l).le, Real.norm_of_nonneg hS_pos.le]
    ring
  rw [hlhs, mrcWeights_inner_h hd hh, norm_one, one_pow, mrcThreshold_def, div_lt_iff₀ hS2_pos]
  change (∑ l : Fin L, mrcAlpha h dBar l * I l) < 1 / T * S ^ 2 ↔
    (∑ l : Fin L, mrcAlpha h dBar l * I l) < S ^ 2 / T
  rw [one_div_mul_eq_div]

/-- Noise-adjusted MRC branch weight `‖h l‖² / (Ibar l + σnSq)²`. -/
def mrcNoiseAlpha {L : ℕ} (h : Fin L → ℂ) (Ibar : Fin L → ℝ) (σnSq : ℝ) (l : Fin L) : ℝ :=
  mrcAlpha h (fun j ↦ Ibar j + σnSq) l

theorem mrcNoiseAlpha_def {L : ℕ} (h : Fin L → ℂ) (Ibar : Fin L → ℝ) (σnSq : ℝ) (l : Fin L) :
    mrcNoiseAlpha h Ibar σnSq l = mrcAlpha h (fun j ↦ Ibar j + σnSq) l := by
  rfl

/-- Dynamic-blockage MRC branch weight switching off `mrcNoiseAlpha` when `μ l = false`. -/
def mrcBlockageAlpha {L : ℕ} (h : Fin L → ℂ) (Ibar : Fin L → ℝ) (σnSq : ℝ)
    (μ : Fin L → Bool) (l : Fin L) : ℝ :=
  (if μ l then 1 else 0) * mrcNoiseAlpha h Ibar σnSq l

theorem mrcBlockageAlpha_def {L : ℕ} (h : Fin L → ℂ) (Ibar : Fin L → ℝ) (σnSq : ℝ)
    (μ : Fin L → Bool) (l : Fin L) :
    mrcBlockageAlpha h Ibar σnSq μ l =
      (if μ l then 1 else 0) * mrcNoiseAlpha h Ibar σnSq l := by
  rfl

/-- Dynamic-blockage MRC threshold `(∑ l, μ_l ‖h l‖² / (Ibar l + σnSq))² / T`. -/
def mrcBlockageThreshold {L : ℕ} (h : Fin L → ℂ) (Ibar : Fin L → ℝ) (σnSq T : ℝ)
    (μ : Fin L → Bool) : ℝ :=
  (∑ l, (if μ l then (1 : ℝ) else 0) * (‖h l‖ ^ 2 / (Ibar l + σnSq))) ^ 2 / T

theorem mrcBlockageThreshold_def {L : ℕ} (h : Fin L → ℂ) (Ibar : Fin L → ℝ) (σnSq T : ℝ)
    (μ : Fin L → Bool) :
    mrcBlockageThreshold h Ibar σnSq T μ =
      (∑ l, (if μ l then (1 : ℝ) else 0) * (‖h l‖ ^ 2 / (Ibar l + σnSq))) ^ 2 / T := by
  rfl

/-- Noise-extended MRC outage event equivalence with `dBar l = Ibar l + σnSq`. -/
theorem mrc_noise_outage_iff {L : ℕ} {h : Fin L → ℂ} {Ibar : Fin L → ℝ} {σnSq T : ℝ}
    (hd : ∀ l, 0 < Ibar l + σnSq) (hh : h ≠ 0) (hT : 0 < T) (I : Fin L → ℝ) :
    (∑ l, (I l + σnSq) * ‖mrcWeights h (fun j ↦ Ibar j + σnSq) l‖ ^ 2 <
      ‖∑ l, star (mrcWeights h (fun j ↦ Ibar j + σnSq) l) * h l‖ ^ 2 / T) ↔
      (∑ l, mrcNoiseAlpha h Ibar σnSq l * I l + σnSq * ∑ l, mrcNoiseAlpha h Ibar σnSq l <
        mrcThreshold h (fun j ↦ Ibar j + σnSq) T) := by
  have hbase := mrc_outage_event_iff hd hh hT (fun l ↦ I l + σnSq)
  refine hbase.trans ?_
  have hsum : (∑ l : Fin L, mrcAlpha h (fun j ↦ Ibar j + σnSq) l * (I l + σnSq)) =
      ∑ l : Fin L, mrcNoiseAlpha h Ibar σnSq l * I l +
        σnSq * ∑ l : Fin L, mrcNoiseAlpha h Ibar σnSq l := by
    simp_rw [mrcNoiseAlpha_def, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun l _ ↦ mul_comm _ _
  rw [hsum]

/-- Noise-and-blockage MRC outage event equivalence for binary path indicators `μ : Fin L → Bool`,
using the idempotence `(if μ l then 1 else 0)^2 = if μ l then 1 else 0`. -/
theorem mrc_noise_blockage_outage_iff {L : ℕ} {h : Fin L → ℂ} {Ibar : Fin L → ℝ} {σnSq T : ℝ}
    {μ : Fin L → Bool} (hd : ∀ l, 0 < Ibar l + σnSq) (hμ : ∃ l, μ l = true ∧ h l ≠ 0)
    (hT : 0 < T) (I : Fin L → ℝ) :
    let hBlocked : Fin L → ℂ := fun l ↦ if μ l then h l else 0
    let dBar : Fin L → ℝ := fun j ↦ Ibar j + σnSq
    (∑ l, (I l + σnSq) * ‖mrcWeights hBlocked dBar l‖ ^ 2 <
      ‖∑ l, star (mrcWeights hBlocked dBar l) * hBlocked l‖ ^ 2 / T) ↔
      (∑ l, mrcBlockageAlpha h Ibar σnSq μ l * I l +
          σnSq * ∑ l, mrcBlockageAlpha h Ibar σnSq μ l <
        mrcBlockageThreshold h Ibar σnSq T μ) := by
  intro hBlocked dBar
  have hne : hBlocked ≠ 0 := by
    obtain ⟨l₀, hμ₀, hh₀⟩ := hμ
    exact Function.ne_iff.mpr ⟨l₀, by simp [hBlocked, hμ₀, hh₀]⟩
  have hbase := mrc_outage_event_iff (dBar := dBar) hd hne hT (fun l ↦ I l + σnSq)
  refine hbase.trans ?_
  have hα : ∀ l : Fin L, mrcAlpha hBlocked dBar l = mrcBlockageAlpha h Ibar σnSq μ l := by
    intro l
    rw [mrcAlpha_def, mrcBlockageAlpha_def, mrcNoiseAlpha_def, mrcAlpha_def]
    cases hml : μ l
    · simp [hBlocked, hml]
    · simp [hBlocked, hml, dBar]
  have hthr : mrcThreshold hBlocked dBar T = mrcBlockageThreshold h Ibar σnSq T μ := by
    rw [mrcThreshold_def, mrcBlockageThreshold_def]
    congr 2
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    cases hml : μ l <;> simp [hBlocked, hml, dBar]
  simp_rw [hα, hthr, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  have hcomm : (∑ l : Fin L, mrcBlockageAlpha h Ibar σnSq μ l * σnSq) =
      ∑ l : Fin L, σnSq * mrcBlockageAlpha h Ibar σnSq μ l :=
    Finset.sum_congr rfl fun l _ ↦ mul_comm _ _
  rw [hcomm]

/-- Concrete counterexample showing that the misprinted threshold denominator `\bar{I}_\ell^2` in
`eq:PserviceNLOSMRC` is inequivalent to the true MRC outage inequality (`eq:MRC_Interf_Proof`): for
`L = 1`, `h = ![1]`, `Ibar = ![2]`, `T = 1`, and `I = ![1 / 2]`, the true MRC condition `1/8 < 1/4`
holds while the misprinted condition `1/8 < 1/16` fails. -/
theorem erratum_pserviceNLOSMRC_counterexample :
    let h : Fin 1 → ℂ := ![1]
    let Ibar : Fin 1 → ℝ := ![2]
    let I : Fin 1 → ℝ := ![1 / 2]
    let T : ℝ := 1
    (∀ l, 0 < Ibar l) ∧ h ≠ 0 ∧ 0 < T ∧
    (∑ l, I l * ‖mrcWeights h Ibar l‖ ^ 2 <
      ‖∑ l, star (mrcWeights h Ibar l) * h l‖ ^ 2 / T) ∧
    (∑ l, mrcAlpha h Ibar l * I l < mrcThreshold h Ibar T) ∧
    ¬ (∑ l, mrcAlpha h Ibar l * I l < (∑ l, ‖h l‖ ^ 2 / (Ibar l) ^ 2) ^ 2 / T) := by
  intro h Ibar I T
  have hd : ∀ l, 0 < Ibar l := fun l ↦ by fin_cases l; norm_num [Ibar]
  have hh : h ≠ 0 := Function.ne_iff.mpr ⟨0, by simp [h]⟩
  have hT : 0 < T := by norm_num [T]
  have htrue : ∑ l, mrcAlpha h Ibar l * I l < mrcThreshold h Ibar T := by
    simp [mrcAlpha_def, mrcThreshold_def, h, Ibar, I, T]
    norm_num
  have hray : ∑ l, I l * ‖mrcWeights h Ibar l‖ ^ 2 <
      ‖∑ l, star (mrcWeights h Ibar l) * h l‖ ^ 2 / T :=
    (mrc_outage_event_iff hd hh hT I).mpr htrue
  have hfalse : ¬ (∑ l, mrcAlpha h Ibar l * I l < (∑ l, ‖h l‖ ^ 2 / (Ibar l) ^ 2) ^ 2 / T) := by
    simp [mrcAlpha_def, h, Ibar, I, T]
    norm_num
  exact ⟨hd, hh, hT, hray, htrue, hfalse⟩

/-- Concrete counterexample showing that the spurious factor `\sigma` in `eq:ProbMRC`
(`Content/Append_2.tex:16`, `\mathbf{c}_{opt}^H \mathbf{D}_I \mathbf{c}_{opt} < ... \sigma / T`)
disagrees with `eq:MRC_Interf_Proof` (`Append_2.tex:21`) whenever `σ ≠ 1`: for `L = 1`, `h = ![1]`,
`Ibar = ![1]`, `T = 1`, `σ = 2`, and `I = ![3 / 2]`, the `σ / T` inequality holds (`3 / 2 < 2`)
while the reduced MRC inequality (`3 / 2 < 1`) and `mrc_outage_event_iff` fail. -/
theorem erratum_probMRC_spurious_sigma_counterexample :
    let h : Fin 1 → ℂ := ![1]
    let Ibar : Fin 1 → ℝ := ![1]
    let I : Fin 1 → ℝ := ![3 / 2]
    let T : ℝ := 1
    let σ : ℝ := 2
    (∀ l, 0 < Ibar l) ∧ h ≠ 0 ∧ 0 < T ∧ σ ≠ 1 ∧
    (∑ l, I l * ‖mrcWeights h Ibar l‖ ^ 2 <
      ‖∑ l, star (mrcWeights h Ibar l) * h l‖ ^ 2 * (σ / T)) ∧
    ¬ (∑ l, I l * ‖mrcWeights h Ibar l‖ ^ 2 <
      ‖∑ l, star (mrcWeights h Ibar l) * h l‖ ^ 2 / T) ∧
    ¬ (∑ l, mrcAlpha h Ibar l * I l < mrcThreshold h Ibar T) := by
  intro h Ibar I T σ
  have hd : ∀ l, 0 < Ibar l := fun l ↦ by fin_cases l; norm_num [Ibar]
  have hh : h ≠ 0 := Function.ne_iff.mpr ⟨0, by simp [h]⟩
  have hT : 0 < T := by norm_num [T]
  have hσ : σ ≠ 1 := by norm_num [σ]
  have hwith : ∑ l, I l * ‖mrcWeights h Ibar l‖ ^ 2 <
      ‖∑ l, star (mrcWeights h Ibar l) * h l‖ ^ 2 * (σ / T) := by
    simp [h, Ibar, I, T, σ]
    norm_num
  have hfalse : ¬ (∑ l, mrcAlpha h Ibar l * I l < mrcThreshold h Ibar T) := by
    simp [mrcAlpha_def, mrcThreshold_def, h, Ibar, I, T]
    norm_num
  have hray : ¬ (∑ l, I l * ‖mrcWeights h Ibar l‖ ^ 2 <
      ‖∑ l, star (mrcWeights h Ibar l) * h l‖ ^ 2 / T) := by
    rw [mrc_outage_event_iff hd hh hT I]
    exact hfalse
  exact ⟨hd, hh, hT, hσ, hwith, hray, hfalse⟩

/-- Concrete counterexample showing that the misprinted threshold denominator `\bar{I}_\ell`
(omitting `+\sigma_n^2`) in `eq:PservieConsiderNoise` (`NLOS_Noise_Blockage.tex:88`) is
inequivalent to the true noise-aware MRC outage inequality `mrc_noise_outage_iff`. -/
theorem erratum_pserviceNoise_counterexample :
    let β : Fin 1 → ℂ := ![1]
    let D : Fin 1 → ℝ := ![1]
    let b : ℝ := 1
    let h : Fin 1 → ℂ := fun l ↦ β l / ((D l ^ b : ℝ) : ℂ)
    let Ibar : Fin 1 → ℝ := ![1]
    let σnSq : ℝ := 1
    let T : ℝ := 1
    let I : Fin 1 → ℝ := ![1]
    (∀ l, 0 < D l) ∧ (∀ l, 0 < Ibar l) ∧ 0 < σnSq ∧ h ≠ 0 ∧ 0 < T ∧
    ¬ (∑ l, (I l + σnSq) * ‖mrcWeights h (fun j ↦ Ibar j + σnSq) l‖ ^ 2 <
        ‖∑ l, star (mrcWeights h (fun j ↦ Ibar j + σnSq) l) * h l‖ ^ 2 / T) ∧
    ¬ (∑ l, mrcNoiseAlpha h Ibar σnSq l * I l + σnSq * ∑ l, mrcNoiseAlpha h Ibar σnSq l <
        mrcThreshold h (fun j ↦ Ibar j + σnSq) T) ∧
    (∑ l, mrcNoiseAlpha h Ibar σnSq l * I l + σnSq * ∑ l, mrcNoiseAlpha h Ibar σnSq l <
        (∑ l, ‖β l‖ ^ 2 / (Ibar l * D l ^ (2 * b))) ^ 2 / T) := by
  intro β D b h Ibar σnSq T I
  have hD : ∀ l, 0 < D l := fun l ↦ by fin_cases l; norm_num [D]
  have hIbar : ∀ l, 0 < Ibar l := fun l ↦ by fin_cases l; norm_num [Ibar]
  have hσ : 0 < σnSq := by norm_num [σnSq]
  have hd : ∀ l, 0 < Ibar l + σnSq := fun l ↦ add_pos (hIbar l) hσ
  have hh : h ≠ 0 := Function.ne_iff.mpr ⟨0, by simp [h, β, D, b]⟩
  have hT : 0 < T := by norm_num [T]
  have hfalse_red : ¬ (∑ l, mrcNoiseAlpha h Ibar σnSq l * I l +
      σnSq * ∑ l, mrcNoiseAlpha h Ibar σnSq l <
      mrcThreshold h (fun j ↦ Ibar j + σnSq) T) := by
    simp [mrcNoiseAlpha_def, mrcAlpha_def, mrcThreshold_def, h, β, D, b, Ibar, σnSq, I, T]
  have hfalse_ray : ¬ (∑ l, (I l + σnSq) * ‖mrcWeights h (fun j ↦ Ibar j + σnSq) l‖ ^ 2 <
      ‖∑ l, star (mrcWeights h (fun j ↦ Ibar j + σnSq) l) * h l‖ ^ 2 / T) := by
    rw [mrc_noise_outage_iff hd hh hT I]
    exact hfalse_red
  have hmisprint : ∑ l, mrcNoiseAlpha h Ibar σnSq l * I l +
      σnSq * ∑ l, mrcNoiseAlpha h Ibar σnSq l <
      (∑ l, ‖β l‖ ^ 2 / (Ibar l * D l ^ (2 * b))) ^ 2 / T := by
    simp [mrcNoiseAlpha_def, mrcAlpha_def, h, β, D, b, Ibar, σnSq, I, T]
    norm_num
  exact ⟨hD, hIbar, hσ, hh, hT, hfalse_ray, hfalse_red, hmisprint⟩

/-- Concrete counterexample showing that the misprinted threshold denominator `\bar{I}_\ell`
(omitting `+\sigma_n^2`) in `eq:ServiceDynamicBlockage` (`NLOS_Noise_Blockage.tex:96`) is
inequivalent to the true noise-and-blockage MRC outage inequality `mrc_noise_blockage_outage_iff`.
-/
theorem erratum_serviceDynamicBlockage_counterexample :
    let β : Fin 2 → ℂ := ![1, 1]
    let D : Fin 2 → ℝ := ![1, 1]
    let b : ℝ := 1
    let h : Fin 2 → ℂ := fun l ↦ β l / ((D l ^ b : ℝ) : ℂ)
    let Ibar : Fin 2 → ℝ := ![1, 1]
    let σnSq : ℝ := 1
    let T : ℝ := 1
    let μ : Fin 2 → Bool := ![true, false]
    let I : Fin 2 → ℝ := ![1, 1]
    (∀ l, 0 < D l) ∧ (∀ l, 0 < Ibar l) ∧ 0 < σnSq ∧ (∃ l, μ l = true ∧ h l ≠ 0) ∧ 0 < T ∧
    ¬ (∑ l, (I l + σnSq) * ‖mrcWeights (fun j ↦ if μ j then h j else 0)
        (fun j ↦ Ibar j + σnSq) l‖ ^ 2 <
        ‖∑ l, star (mrcWeights (fun j ↦ if μ j then h j else 0) (fun j ↦ Ibar j + σnSq) l) *
          (if μ l then h l else 0)‖ ^ 2 / T) ∧
    ¬ (∑ l, mrcBlockageAlpha h Ibar σnSq μ l * I l +
        σnSq * ∑ l, mrcBlockageAlpha h Ibar σnSq μ l < mrcBlockageThreshold h Ibar σnSq T μ) ∧
    (∑ l, mrcBlockageAlpha h Ibar σnSq μ l * I l +
        σnSq * ∑ l, mrcBlockageAlpha h Ibar σnSq μ l <
        (∑ l, (if μ l then (1 : ℝ) else 0) * (‖β l‖ ^ 2 / (Ibar l * D l ^ (2 * b)))) ^ 2 / T) := by
  intro β D b h Ibar σnSq T μ I
  have hD : ∀ l, 0 < D l := fun l ↦ by fin_cases l <;> norm_num [D]
  have hIbar : ∀ l, 0 < Ibar l := fun l ↦ by fin_cases l <;> norm_num [Ibar]
  have hσ : 0 < σnSq := by norm_num [σnSq]
  have hd : ∀ l, 0 < Ibar l + σnSq := fun l ↦ add_pos (hIbar l) hσ
  have hμ : ∃ l, μ l = true ∧ h l ≠ 0 := ⟨0, by simp [μ, h, β, D, b]⟩
  have hT : 0 < T := by norm_num [T]
  have hfalse_red : ¬ (∑ l, mrcBlockageAlpha h Ibar σnSq μ l * I l +
      σnSq * ∑ l, mrcBlockageAlpha h Ibar σnSq μ l < mrcBlockageThreshold h Ibar σnSq T μ) := by
    simp [mrcBlockageAlpha_def, mrcNoiseAlpha_def, mrcAlpha_def, mrcBlockageThreshold_def,
      h, β, D, b, Ibar, σnSq, μ, I, T]
  have hfalse_ray : ¬ (∑ l, (I l + σnSq) * ‖mrcWeights (fun j ↦ if μ j then h j else 0)
      (fun j ↦ Ibar j + σnSq) l‖ ^ 2 <
      ‖∑ l, star (mrcWeights (fun j ↦ if μ j then h j else 0) (fun j ↦ Ibar j + σnSq) l) *
        (if μ l then h l else 0)‖ ^ 2 / T) := by
    have heqv := mrc_noise_blockage_outage_iff hd hμ hT I
    dsimp only at heqv
    rw [heqv]
    exact hfalse_red
  have hmisprint : ∑ l, mrcBlockageAlpha h Ibar σnSq μ l * I l +
      σnSq * ∑ l, mrcBlockageAlpha h Ibar σnSq μ l <
      (∑ l, (if μ l then (1 : ℝ) else 0) * (‖β l‖ ^ 2 / (Ibar l * D l ^ (2 * b)))) ^ 2 / T := by
    simp [mrcBlockageAlpha_def, mrcNoiseAlpha_def, mrcAlpha_def, h, β, D, b, Ibar, σnSq, μ, I, T]
    norm_num
  exact ⟨hD, hIbar, hσ, hμ, hT, hfalse_ray, hfalse_red, hmisprint⟩

/-! ### Product characteristic function and service probability -/

/-- The characteristic function of a weighted sum `∑ l, a l * I l` of mutually independent
real random variables factors as the product `∏ l, charFun (P.map (I l)) (a l * t)`. -/
theorem charFun_sum_mul_eq_prod {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : ℕ} {I : Fin L → Ω → ℝ} {a : Fin L → ℝ}
    (hI : ProbabilityTheory.iIndepFun I P) (hmI : ∀ l, AEMeasurable (I l) P) (t : ℝ) :
    MeasureTheory.charFun (P.map (fun ω ↦ ∑ l, a l * I l ω)) t =
      ∏ l, MeasureTheory.charFun (P.map (I l)) (a l * t) := by
  rw [MeasureTheory.charFun_apply_real]
  have hm_sum : AEMeasurable (fun ω ↦ ∑ l : Fin L, a l * I l ω) P :=
    Finset.aemeasurable_fun_sum Finset.univ fun l _ ↦ (hmI l).const_mul (a l)
  have hcont_char : ∀ u : ℝ, Continuous fun x : ℝ ↦ Complex.exp ((u : ℂ) * (x : ℂ) * Complex.I) :=
    fun u ↦ Complex.continuous_exp.comp
      ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)
  rw [MeasureTheory.integral_map hm_sum (hcont_char t).aestronglyMeasurable]
  have hexp_prod : (fun ω : Ω ↦
      Complex.exp ((t : ℂ) * ((∑ l : Fin L, a l * I l ω : ℝ) : ℂ) * Complex.I)) =
      fun ω : Ω ↦ ∏ l : Fin L, Complex.exp (((a l * t : ℝ) : ℂ) * (I l ω : ℂ) * Complex.I) := by
    ext ω
    rw [← Complex.exp_sum]
    congr 1
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  rw [hexp_prod]
  rw [hI.integral_fun_prod_comp hmI (fun l ↦ (hcont_char (a l * t)).aestronglyMeasurable)]
  refine Finset.prod_congr rfl fun l _ ↦ ?_
  rw [← MeasureTheory.integral_map (hmI l) (hcont_char (a l * t)).aestronglyMeasurable,
    ← MeasureTheory.charFun_apply_real]

/-- When mutually independent branch interferences `I l` share a common law `μI`, the
characteristic function of `∑ l, a l * I l` factors as `∏ l, charFun μI (a l * t)`. -/
theorem charFun_sum_mul_eq_prod_of_identDistrib {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μI : Measure ℝ} {L : ℕ} {I : Fin L → Ω → ℝ} {a : Fin L → ℝ}
    (hI : ProbabilityTheory.iIndepFun I P) (hmI : ∀ l, AEMeasurable (I l) P)
    (hid : ∀ l, P.map (I l) = μI) (t : ℝ) :
    MeasureTheory.charFun (P.map (fun ω ↦ ∑ l, a l * I l ω)) t =
      ∏ l, MeasureTheory.charFun μI (a l * t) := by
  rw [charFun_sum_mul_eq_prod hI hmI t]
  refine Finset.prod_congr rfl fun l _ ↦ ?_
  rw [hid l]

/-- Service probability equivalence for the optimal MRC combiner in terms of the weighted sum
`∑ l, mrcAlpha h dBar l * I l ω`. -/
theorem serviceProb_mrc_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {L : ℕ}
    {h : Fin L → ℂ} {dBar : Fin L → ℝ} (I : Fin L → Ω → ℝ) {T : ℝ}
    (hd : ∀ l, 0 < dBar l) (hh : h ≠ 0) (hT : 0 < T) :
    P.real {ω | ∑ l, I l ω * ‖mrcWeights h dBar l‖ ^ 2 <
      ‖∑ l, star (mrcWeights h dBar l) * h l‖ ^ 2 / T} =
      P.real {ω | ∑ l, mrcAlpha h dBar l * I l ω < mrcThreshold h dBar T} := by
  congr 1
  ext ω
  exact mrc_outage_event_iff hd hh hT (fun l ↦ I l ω)

/-! ### Augmented NLOS characteristic function and Appendix C erratum witness -/

/-- Point-antenna LOS interference characteristic function factor `Ψ_LOS(ω)` for height `h`. -/
def psiPointLOS (lam α b h βbar ω : ℝ) : ℂ :=
  Complex.exp
    (-((Real.pi * lam / cAlpha α * |ω| ^ α * |βbar| ^ (2 * α) : ℝ) : ℂ) *
      regularizedLowerGamma (-α)
        (-Complex.I * ((|ω| : ℝ) : ℂ) * ((βbar ^ 2 : ℝ) : ℂ) / (((h ^ 2) ^ b : ℝ) : ℂ)) *
      (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * α / 2) : ℂ)) +
      ((Real.pi * lam * h ^ 2 : ℝ) : ℂ))

theorem psiPointLOS_def (lam α b h βbar ω : ℝ) :
    psiPointLOS lam α b h βbar ω =
      Complex.exp
        (-((Real.pi * lam / cAlpha α * |ω| ^ α * |βbar| ^ (2 * α) : ℝ) : ℂ) *
          regularizedLowerGamma (-α)
            (-Complex.I * ((|ω| : ℝ) : ℂ) * ((βbar ^ 2 : ℝ) : ℂ) / (((h ^ 2) ^ b : ℝ) : ℂ)) *
          (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * α / 2) : ℂ)) +
          ((Real.pi * lam * h ^ 2 : ℝ) : ℂ)) := by
  rfl

/-- First factor `Ψ₁(ω)` in the augmented NLOS characteristic function formula. -/
def psiAugmented1 (lam α b h d βbar ω : ℝ) : ℂ :=
  Complex.exp
    (-((Real.pi * lam / cAlpha α * |ω| ^ α * |βbar| ^ (2 * α) : ℝ) : ℂ) *
      regularizedLowerGamma (-α)
        (-Complex.I * ((|ω| : ℝ) : ℂ) * ((βbar ^ 2 : ℝ) : ℂ) /
          (((h ^ 2 + d ^ 2) ^ b : ℝ) : ℂ)) *
      (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * α / 2) : ℂ)) +
      ((Real.pi * lam * (h ^ 2 + d ^ 2) : ℝ) : ℂ))

theorem psiAugmented1_def (lam α b h d βbar ω : ℝ) :
    psiAugmented1 lam α b h d βbar ω =
      Complex.exp
        (-((Real.pi * lam / cAlpha α * |ω| ^ α * |βbar| ^ (2 * α) : ℝ) : ℂ) *
          regularizedLowerGamma (-α)
            (-Complex.I * ((|ω| : ℝ) : ℂ) * ((βbar ^ 2 : ℝ) : ℂ) /
              (((h ^ 2 + d ^ 2) ^ b : ℝ) : ℂ)) *
          (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * α / 2) : ℂ)) +
          ((Real.pi * lam * (h ^ 2 + d ^ 2) : ℝ) : ℂ)) := by
  rfl

/-- Second factor `Ψ₂(ω)` in the augmented NLOS characteristic function formula. -/
def psiAugmented2 (lam α b h d βbar ω : ℝ) : ℂ :=
  Complex.exp
    (((Real.pi * lam * d / cAlpha α * |ω| ^ (α / 2) * |βbar| ^ (2 * α) : ℝ) : ℂ) *
      regularizedLowerGamma (-(α / 2))
        (-Complex.I * ((|ω| : ℝ) : ℂ) * ((βbar ^ 2 : ℝ) : ℂ) /
          (((h ^ 2 + d ^ 2) ^ b : ℝ) : ℂ)) *
      (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * α / 4) : ℂ)) +
      ((2 * Real.pi * lam * d * Real.sqrt (h ^ 2 + d ^ 2) : ℝ) : ℂ))

theorem psiAugmented2_def (lam α b h d βbar ω : ℝ) :
    psiAugmented2 lam α b h d βbar ω =
      Complex.exp
        (((Real.pi * lam * d / cAlpha α * |ω| ^ (α / 2) * |βbar| ^ (2 * α) : ℝ) : ℂ) *
          regularizedLowerGamma (-(α / 2))
            (-Complex.I * ((|ω| : ℝ) : ℂ) * ((βbar ^ 2 : ℝ) : ℂ) /
              (((h ^ 2 + d ^ 2) ^ b : ℝ) : ℂ)) *
          (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * α / 4) : ℂ)) +
          ((2 * Real.pi * lam * d * Real.sqrt (h ^ 2 + d ^ 2) : ℝ) : ℂ)) := by
  rfl

/-- Single-path NLOS augmented characteristic function factor `Ψ_NLOS(ω) = Ψ₁(ω) Ψ₂(ω)`. -/
def psiNLOS (lam α b h d βbar ω : ℝ) : ℂ :=
  psiAugmented1 lam α b h d βbar ω * psiAugmented2 lam α b h d βbar ω

theorem psiNLOS_def (lam α b h d βbar ω : ℝ) :
    psiNLOS lam α b h d βbar ω =
      psiAugmented1 lam α b h d βbar ω * psiAugmented2 lam α b h d βbar ω := by
  rfl

/-- Total `L`-path augmented interference expression `Ψ_I(ω) = Ψ_NLOS(ω)^{L - 1} Ψ_LOS(ω)`. -/
def psiAugmented (L : ℕ) (lam α b h d βbar ω : ℝ) : ℂ :=
  psiNLOS lam α b h d βbar ω ^ (L - 1) * psiPointLOS lam α b h βbar ω

theorem psiAugmented_def (L : ℕ) (lam α b h d βbar ω : ℝ) :
    psiAugmented L lam α b h d βbar ω =
      psiNLOS lam α b h d βbar ω ^ (L - 1) * psiPointLOS lam α b h βbar ω := by
  rfl

private lemma rpow_mul_regularizedLowerGamma_mul_tan {q κ ω : ℝ}
    (hκ : 0 < κ) (hω : 0 < ω) (hq_pos : 0 < q) (hq_lt : q < 1) :
    ((ω ^ q : ℝ) : ℂ) * regularizedLowerGamma (-q) (-Complex.I * (ω : ℂ) * (κ : ℂ)) *
        (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * q / 2) : ℂ)) =
      ((κ ^ (-q) / Real.cos (Real.pi * q / 2) : ℝ) : ℂ) *
        Complex.tricomiIncompleteGamma (-q) (-Complex.I * (ω : ℂ) * (κ : ℂ)) := by
  rw [regularizedLowerGamma_def]
  have h_arg_eq : -Complex.I * (ω : ℂ) * (κ : ℂ) = (((ω * κ : ℝ) : ℂ)) * (-Complex.I) := by
    push_cast
    ring
  have hωκ : 0 < ω * κ := mul_pos hω hκ
  have hcpow_split : ((-Complex.I * (ω : ℂ) * (κ : ℂ)) ^ (-(q : ℂ))) =
      (((ω * κ : ℝ) : ℂ) ^ (-(q : ℂ))) * ((-Complex.I) ^ (-(q : ℂ))) := by
    rw [h_arg_eq]
    have h1 : (((ω * κ : ℝ) : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.mpr hωκ.ne'
    have h2 : (-Complex.I : ℂ) ≠ 0 := neg_ne_zero.mpr Complex.I_ne_zero
    rw [Complex.cpow_def_of_ne_zero (mul_ne_zero h1 h2), Complex.log_ofReal_mul hωκ h2,
      Complex.ofReal_log hωκ.le, add_mul, Complex.exp_add,
      ← Complex.cpow_def_of_ne_zero h1, ← Complex.cpow_def_of_ne_zero h2]
  have hreal_cpow : (((ω * κ : ℝ) : ℂ) ^ (-(q : ℂ))) = (((ω * κ) ^ (-q) : ℝ) : ℂ) := by
    rw [show -(q : ℂ) = ((-q : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_cpow hωκ.le (-q)]
  have hnegI_cpow : (-Complex.I) ^ (-(q : ℂ)) =
      (Real.cos (Real.pi * q / 2) : ℂ) + (Real.sin (Real.pi * q / 2) : ℂ) * Complex.I := by
    rw [Complex.cpow_def_of_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero), Complex.log_neg_I]
    have harg : -(Real.pi / 2 : ℂ) * Complex.I * (-(q : ℂ)) =
        ((Real.pi * q / 2 : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [harg, ← Complex.cos_add_sin_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have hcos_pos : 0 < Real.cos (Real.pi * q / 2) := by
    refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
    · nlinarith [Real.pi_pos]
    · nlinarith [Real.pi_pos]
  have htan_cancel : ((Real.cos (Real.pi * q / 2) : ℂ) +
        (Real.sin (Real.pi * q / 2) : ℂ) * Complex.I) *
      (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * q / 2) : ℂ)) =
      ((Real.cos (Real.pi * q / 2) : ℂ))⁻¹ := by
    rw [Real.sign_of_pos hω, Real.tan_eq_sin_div_cos, Complex.ofReal_one, Complex.ofReal_div]
    have hcos_ne : (Real.cos (Real.pi * q / 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcos_pos.ne'
    have hpyth :
        (Real.cos (Real.pi * q / 2) : ℂ) ^ 2 + (Real.sin (Real.pi * q / 2) : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq (Real.pi * q / 2)
    field_simp [hcos_ne]
    calc
      ((Real.cos (Real.pi * q / 2) : ℂ) + (Real.sin (Real.pi * q / 2) : ℂ) * Complex.I) *
          ((Real.cos (Real.pi * q / 2) : ℂ) - (Real.sin (Real.pi * q / 2) : ℂ) * Complex.I)
          = (Real.cos (Real.pi * q / 2) : ℂ) ^ 2 -
              (Complex.I ^ 2) * (Real.sin (Real.pi * q / 2) : ℂ) ^ 2 := by ring
      _ = (Real.cos (Real.pi * q / 2) : ℂ) ^ 2 + (Real.sin (Real.pi * q / 2) : ℂ) ^ 2 := by
            rw [Complex.I_sq]; ring
      _ = 1 := hpyth
  have hrpow_cancel : ω ^ q * (ω * κ) ^ (-q) = κ ^ (-q) := by
    rw [Real.mul_rpow hω.le hκ.le, ← mul_assoc, ← Real.rpow_add hω, add_neg_cancel,
      Real.rpow_zero, one_mul]
  rw [hcpow_split, hreal_cpow, hnegI_cpow]
  calc
    ((ω ^ q : ℝ) : ℂ) * ((((ω * κ) ^ (-q) : ℝ) : ℂ) *
        ((Real.cos (Real.pi * q / 2) : ℂ) + (Real.sin (Real.pi * q / 2) : ℂ) * Complex.I) *
        Complex.tricomiIncompleteGamma (-q) (-Complex.I * (ω : ℂ) * (κ : ℂ))) *
        (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * q / 2) : ℂ))
        = ((((ω ^ q * (ω * κ) ^ (-q) : ℝ) : ℂ)) *
            (((Real.cos (Real.pi * q / 2) : ℂ) + (Real.sin (Real.pi * q / 2) : ℂ) * Complex.I) *
              (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * q / 2) : ℂ)))) *
            Complex.tricomiIncompleteGamma (-q) (-Complex.I * (ω : ℂ) * (κ : ℂ)) := by
          push_cast
          ring
    _ = ((κ ^ (-q) / Real.cos (Real.pi * q / 2) : ℝ) : ℂ) *
          Complex.tricomiIncompleteGamma (-q) (-Complex.I * (ω : ℂ) * (κ : ℂ)) := by
          rw [hrpow_cancel, htan_cancel]
          push_cast
          ring

/-- As `ω → 0⁺`, `psiAugmented1 lam α α⁻¹ h d βbar ω` converges to `1`. -/
theorem tendsto_psiAugmented1_zero_right {lam α h d βbar : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hd : 0 < d) (hβ : 0 < βbar) :
    Tendsto (psiAugmented1 lam α α⁻¹ h d βbar) (𝓝[>] 0) (𝓝 1) := by
  set κ : ℝ := βbar ^ 2 / (h ^ 2 + d ^ 2) ^ α⁻¹
  have hhd_pos : 0 < h ^ 2 + d ^ 2 := by positivity
  have hκ_pos : 0 < κ := div_pos (sq_pos_of_pos hβ) (Real.rpow_pos_of_pos hhd_pos _)
  let g : ℝ → ℂ := fun ω ↦
    Complex.exp
      (-((Real.pi * lam * (h ^ 2 + d ^ 2) * Real.Gamma (1 - α) : ℝ) : ℂ) *
          Complex.tricomiIncompleteGamma (-α) (-Complex.I * (ω : ℂ) * (κ : ℂ)) +
        ((Real.pi * lam * (h ^ 2 + d ^ 2) : ℝ) : ℂ))
  have hg_cont : Continuous g := by
    refine Complex.continuous_exp.comp ((continuous_const.mul ?_).add continuous_const)
    exact (Complex.differentiable_tricomiIncompleteGamma (-α)).continuous.comp
      ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)
  have hg_zero : g 0 = 1 := by
    simp only [g, Complex.ofReal_zero, mul_zero, zero_mul,
      Complex.tricomiIncompleteGamma_zero_right]
    have hsub : (-α : ℂ) + 1 = ((1 - α : ℝ) : ℂ) := by push_cast; ring
    rw [hsub, Complex.Gamma_ofReal]
    have hgam_ne : (Real.Gamma (1 - α) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos (sub_pos.mpr hα1)).ne'
    have hzero : -((Real.pi * lam * (h ^ 2 + d ^ 2) * Real.Gamma (1 - α) : ℝ) : ℂ) *
        ((Real.Gamma (1 - α) : ℝ) : ℂ)⁻¹ + ((Real.pi * lam * (h ^ 2 + d ^ 2) : ℝ) : ℂ) = 0 := by
      push_cast
      field_simp
      ring
    rw [hzero, Complex.exp_zero]
  have hev : psiAugmented1 lam α α⁻¹ h d βbar =ᶠ[𝓝[>] (0 : ℝ)] g := by
    filter_upwards [self_mem_nhdsWithin] with ω hω
    have hω_pos : 0 < ω := hω
    rw [psiAugmented1_def]
    have h_abs_ω : |ω| = ω := abs_of_pos hω_pos
    have h_abs_β : |βbar| = βbar := abs_of_pos hβ
    have harg : -Complex.I * ((|ω| : ℝ) : ℂ) * ((βbar ^ 2 : ℝ) : ℂ) /
        (((h ^ 2 + d ^ 2) ^ α⁻¹ : ℝ) : ℂ) = -Complex.I * (ω : ℂ) * (κ : ℂ) := by
      rw [h_abs_ω]
      push_cast [κ]
      ring
    rw [harg, h_abs_ω, h_abs_β]
    have hred := rpow_mul_regularizedLowerGamma_mul_tan hκ_pos hω_pos hα0 hα1
    have hκ_pow : κ ^ (-α) = βbar ^ (-2 * α) * (h ^ 2 + d ^ 2) := by
      rw [show κ = βbar ^ 2 / (h ^ 2 + d ^ 2) ^ α⁻¹ from rfl,
        Real.div_rpow (sq_nonneg βbar) (Real.rpow_nonneg hhd_pos.le _),
        ← Real.rpow_natCast βbar 2, ← Real.rpow_mul hβ.le, ← Real.rpow_mul hhd_pos.le,
        show ((2 : ℕ) : ℝ) * -α = -2 * α by ring,
        show α⁻¹ * -α = -1 by rw [mul_neg, inv_mul_cancel₀ hα0.ne'],
        Real.rpow_neg_one, div_inv_eq_mul]
    have hcoeff :
        -((Real.pi * lam / cAlpha α * (βbar ^ (2 * α)) : ℝ) : ℂ) *
            ((κ ^ (-α) / Real.cos (Real.pi * α / 2) : ℝ) : ℂ) =
          -((Real.pi * lam * (h ^ 2 + d ^ 2) * Real.Gamma (1 - α) : ℝ) : ℂ) := by
      have hβ_cancel : βbar ^ (2 * α) * βbar ^ (-2 * α) = 1 := by
        rw [← Real.rpow_add hβ, show 2 * α + -2 * α = 0 by ring, Real.rpow_zero]
      have hc_eq : (cAlpha α)⁻¹ = Real.Gamma (1 - α) * Real.cos (Real.pi * α / 2) := by
        rw [cAlpha_def, inv_inv]
      have hcos_ne : Real.cos (Real.pi * α / 2) ≠ 0 := by
        refine (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩).ne'
        · nlinarith [Real.pi_pos]
        · nlinarith [Real.pi_pos]
      rw [neg_mul, ← Complex.ofReal_mul, ← Complex.ofReal_neg, ← Complex.ofReal_neg]
      congr 1
      rw [hκ_pow]
      calc
        -(Real.pi * lam / cAlpha α * βbar ^ (2 * α) *
            (βbar ^ (-2 * α) * (h ^ 2 + d ^ 2) / Real.cos (Real.pi * α / 2)))
            = -(Real.pi * lam * (cAlpha α)⁻¹ * (βbar ^ (2 * α) * βbar ^ (-2 * α)) *
                (h ^ 2 + d ^ 2) / Real.cos (Real.pi * α / 2)) := by ring
        _ = -(Real.pi * lam * (h ^ 2 + d ^ 2) * Real.Gamma (1 - α)) := by
              rw [hβ_cancel, hc_eq]
              field_simp
    have hexp_eq :
        -((Real.pi * lam / cAlpha α * ω ^ α * βbar ^ (2 * α) : ℝ) : ℂ) *
            regularizedLowerGamma (-α) (-Complex.I * (ω : ℂ) * (κ : ℂ)) *
            (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * α / 2) : ℂ)) +
          ((Real.pi * lam * (h ^ 2 + d ^ 2) : ℝ) : ℂ) =
        -((Real.pi * lam * (h ^ 2 + d ^ 2) * Real.Gamma (1 - α) : ℝ) : ℂ) *
            Complex.tricomiIncompleteGamma (-α) (-Complex.I * (ω : ℂ) * (κ : ℂ)) +
          ((Real.pi * lam * (h ^ 2 + d ^ 2) : ℝ) : ℂ) := by
      have hsplit : -((Real.pi * lam / cAlpha α * ω ^ α * βbar ^ (2 * α) : ℝ) : ℂ) *
          regularizedLowerGamma (-α) (-Complex.I * (ω : ℂ) * (κ : ℂ)) *
          (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * α / 2) : ℂ)) =
          -((Real.pi * lam / cAlpha α * βbar ^ (2 * α) : ℝ) : ℂ) *
            (((ω ^ α : ℝ) : ℂ) *
              regularizedLowerGamma (-α) (-Complex.I * (ω : ℂ) * (κ : ℂ)) *
              (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * α / 2) : ℂ))) := by
        push_cast
        ring
      rw [hsplit, hred, ← mul_assoc, hcoeff]
    rw [hexp_eq]
  have hlim : Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    simpa [hg_zero] using (hg_cont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  exact hlim.congr' hev.symm

/-- As `ω → 0⁺`, `psiAugmented2 lam α α⁻¹ h d βbar ω` converges to
`exp (π * lam * d * √(h^2 + d^2) * (2 + βbar ^ α * cAlpha (α / 2) / cAlpha α))`. -/
theorem tendsto_psiAugmented2_zero_right {lam α h d βbar : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hd : 0 < d) (hβ : 0 < βbar) :
    Tendsto (psiAugmented2 lam α α⁻¹ h d βbar) (𝓝[>] 0)
      (𝓝 (Complex.exp ((Real.pi * lam * d * Real.sqrt (h ^ 2 + d ^ 2) *
        (2 + βbar ^ α * cAlpha (α / 2) / cAlpha α) : ℝ)))) := by
  set κ : ℝ := βbar ^ 2 / (h ^ 2 + d ^ 2) ^ α⁻¹
  have hhd_pos : 0 < h ^ 2 + d ^ 2 := by positivity
  have hκ_pos : 0 < κ := div_pos (sq_pos_of_pos hβ) (Real.rpow_pos_of_pos hhd_pos _)
  have hcos_ne : Real.cos (Real.pi * (α / 2) / 2) ≠ 0 := by
    refine (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩).ne'
    · nlinarith [Real.pi_pos]
    · nlinarith [Real.pi_pos]
  let C₂ : ℝ := Real.pi * lam * d * Real.sqrt (h ^ 2 + d ^ 2) *
    βbar ^ α / (cAlpha α * Real.cos (Real.pi * (α / 2) / 2))
  let g : ℝ → ℂ := fun ω ↦
    Complex.exp
      ((C₂ : ℂ) * Complex.tricomiIncompleteGamma (-(α / 2)) (-Complex.I * (ω : ℂ) * (κ : ℂ)) +
        ((2 * Real.pi * lam * d * Real.sqrt (h ^ 2 + d ^ 2) : ℝ) : ℂ))
  have hg_cont : Continuous g := by
    refine Complex.continuous_exp.comp ((continuous_const.mul ?_).add continuous_const)
    exact (Complex.differentiable_tricomiIncompleteGamma (-(α / 2))).continuous.comp
      ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)
  have hg_zero : g 0 = Complex.exp ((Real.pi * lam * d * Real.sqrt (h ^ 2 + d ^ 2) *
      (2 + βbar ^ α * cAlpha (α / 2) / cAlpha α) : ℝ)) := by
    simp only [g, Complex.ofReal_zero, mul_zero, zero_mul,
      Complex.tricomiIncompleteGamma_zero_right]
    congr 1
    have hsub : (-(α / 2) : ℂ) + 1 = ((1 - α / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hsub, Complex.Gamma_ofReal]
    have hc2 : cAlpha (α / 2) = (Real.Gamma (1 - α / 2) * Real.cos (Real.pi * (α / 2) / 2))⁻¹ :=
      cAlpha_def (α / 2)
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_add]
    congr 1
    rw [hc2]
    dsimp [C₂]
    field_simp [cAlpha_ne_zero hα0 hα1, hcos_ne,
      (Real.Gamma_pos_of_pos (by linarith : 0 < 1 - α / 2)).ne']
    ring
  have hev : psiAugmented2 lam α α⁻¹ h d βbar =ᶠ[𝓝[>] (0 : ℝ)] g := by
    filter_upwards [self_mem_nhdsWithin] with ω hω
    have hω_pos : 0 < ω := hω
    rw [psiAugmented2_def]
    have h_abs_ω : |ω| = ω := abs_of_pos hω_pos
    have h_abs_β : |βbar| = βbar := abs_of_pos hβ
    have harg : -Complex.I * ((|ω| : ℝ) : ℂ) * ((βbar ^ 2 : ℝ) : ℂ) /
        (((h ^ 2 + d ^ 2) ^ α⁻¹ : ℝ) : ℂ) = -Complex.I * (ω : ℂ) * (κ : ℂ) := by
      rw [h_abs_ω]
      push_cast [κ]
      ring
    rw [harg, h_abs_ω, h_abs_β]
    have hred := rpow_mul_regularizedLowerGamma_mul_tan hκ_pos hω_pos
      (by positivity : 0 < α / 2) (by linarith : α / 2 < 1)
    have htan_arg : Real.pi * α / 4 = Real.pi * (α / 2) / 2 := by ring
    rw [htan_arg]
    have hκ_pow : κ ^ (-(α / 2)) = βbar ^ (-α) * Real.sqrt (h ^ 2 + d ^ 2) := by
      rw [show κ = βbar ^ 2 / (h ^ 2 + d ^ 2) ^ α⁻¹ from rfl,
        Real.div_rpow (sq_nonneg βbar) (Real.rpow_nonneg hhd_pos.le _),
        ← Real.rpow_natCast βbar 2, ← Real.rpow_mul hβ.le, ← Real.rpow_mul hhd_pos.le,
        Real.sqrt_eq_rpow,
        show ((2 : ℕ) : ℝ) * -(α / 2) = -α by push_cast; ring,
        show α⁻¹ * -(α / 2) = -(1 / 2 : ℝ) by field_simp [hα0.ne'],
        Real.rpow_neg hhd_pos.le, div_inv_eq_mul]
    have hβ_prod : βbar ^ (2 * α) * βbar ^ (-α) = βbar ^ α := by
      rw [← Real.rpow_add hβ]
      ring_nf
    have hcoeff : ((Real.pi * lam * d / cAlpha α * (βbar ^ (2 * α)) : ℝ) : ℂ) *
        ((κ ^ (-(α / 2)) / Real.cos (Real.pi * (α / 2) / 2) : ℝ) : ℂ) = (C₂ : ℂ) := by
      rw [← Complex.ofReal_mul]
      congr 1
      rw [hκ_pow]
      dsimp [C₂]
      calc
        Real.pi * lam * d / cAlpha α * βbar ^ (2 * α) *
            (βbar ^ (-α) * Real.sqrt (h ^ 2 + d ^ 2) / Real.cos (Real.pi * (α / 2) / 2))
            = Real.pi * lam * d * Real.sqrt (h ^ 2 + d ^ 2) * (βbar ^ (2 * α) * βbar ^ (-α)) /
                (cAlpha α * Real.cos (Real.pi * (α / 2) / 2)) := by ring
        _ = Real.pi * lam * d * Real.sqrt (h ^ 2 + d ^ 2) * βbar ^ α /
              (cAlpha α * Real.cos (Real.pi * (α / 2) / 2)) := by rw [hβ_prod]
    have hexp_eq :
        ((Real.pi * lam * d / cAlpha α * ω ^ (α / 2) * βbar ^ (2 * α) : ℝ) : ℂ) *
            regularizedLowerGamma (-(α / 2)) (-Complex.I * (ω : ℂ) * (κ : ℂ)) *
            (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * (α / 2) / 2) : ℂ)) +
          ((2 * Real.pi * lam * d * Real.sqrt (h ^ 2 + d ^ 2) : ℝ) : ℂ) =
        (C₂ : ℂ) * Complex.tricomiIncompleteGamma (-(α / 2)) (-Complex.I * (ω : ℂ) * (κ : ℂ)) +
          ((2 * Real.pi * lam * d * Real.sqrt (h ^ 2 + d ^ 2) : ℝ) : ℂ) := by
      have harg_half : (-(α / 2) : ℂ) = -((α / 2 : ℝ) : ℂ) := by push_cast; ring
      have hsplit :
          ((Real.pi * lam * d / cAlpha α * ω ^ (α / 2) * βbar ^ (2 * α) : ℝ) : ℂ) *
              regularizedLowerGamma (-(α / 2)) (-Complex.I * (ω : ℂ) * (κ : ℂ)) *
              (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * (α / 2) / 2) : ℂ)) =
            ((Real.pi * lam * d / cAlpha α * βbar ^ (2 * α) : ℝ) : ℂ) *
              (((ω ^ (α / 2) : ℝ) : ℂ) *
                regularizedLowerGamma (-((α / 2 : ℝ) : ℂ)) (-Complex.I * (ω : ℂ) * (κ : ℂ)) *
                (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * (α / 2) / 2) : ℂ))) := by
        rw [harg_half]
        push_cast
        ring
      rw [hsplit, hred, ← mul_assoc, hcoeff]
      rw [harg_half]
    rw [hexp_eq]
  have hlim : Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 (Complex.exp ((Real.pi * lam * d *
      Real.sqrt (h ^ 2 + d ^ 2) * (2 + βbar ^ α * cAlpha (α / 2) / cAlpha α) : ℝ)))) := by
    simpa [hg_zero] using (hg_cont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  exact hlim.congr' hev.symm

/-- As `ω → 0⁺`, the point-antenna LOS characteristic function `psiPointLOS` converges to `1`
for every height `h : ℝ`. -/
theorem tendsto_psiPointLOS_zero_right {lam α h βbar : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < βbar) :
    Tendsto (psiPointLOS lam α α⁻¹ h βbar) (𝓝[>] 0) (𝓝 1) := by
  by_cases hh : h = 0
  · subst hh
    have hev : psiPointLOS lam α α⁻¹ 0 βbar =ᶠ[𝓝[>] (0 : ℝ)] fun _ ↦ (1 : ℂ) := by
      filter_upwards [self_mem_nhdsWithin] with ω _
      rw [psiPointLOS_def]
      have hb0 : α⁻¹ ≠ 0 := inv_ne_zero hα0.ne'
      have hzero_base : ((0 : ℝ) ^ 2) ^ α⁻¹ = 0 := by
        rw [sq, mul_zero, Real.zero_rpow hb0]
      rw [hzero_base]
      have hdiv0 : (-Complex.I * ((|ω| : ℝ) : ℂ) * ((βbar ^ 2 : ℝ) : ℂ) / ((0 : ℝ) : ℂ)) = 0 := by
        simp
      rw [hdiv0, regularizedLowerGamma_def, Complex.zero_cpow (neg_ne_zero.mpr
        (Complex.ofReal_ne_zero.mpr hα0.ne'))]
      simp
    exact tendsto_const_nhds.congr' hev.symm
  · have hh_pos : 0 < h ^ 2 := sq_pos_of_ne_zero hh
    set κ : ℝ := βbar ^ 2 / (h ^ 2) ^ α⁻¹
    have hκ_pos : 0 < κ := div_pos (sq_pos_of_pos hβ) (Real.rpow_pos_of_pos hh_pos _)
    let g : ℝ → ℂ := fun ω ↦
      Complex.exp
        (-((Real.pi * lam * h ^ 2 * Real.Gamma (1 - α) : ℝ) : ℂ) *
            Complex.tricomiIncompleteGamma (-α) (-Complex.I * (ω : ℂ) * (κ : ℂ)) +
          ((Real.pi * lam * h ^ 2 : ℝ) : ℂ))
    have hg_cont : Continuous g := by
      refine Complex.continuous_exp.comp ((continuous_const.mul ?_).add continuous_const)
      exact (Complex.differentiable_tricomiIncompleteGamma (-α)).continuous.comp
        ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)
    have hg_zero : g 0 = 1 := by
      simp only [g, Complex.ofReal_zero, mul_zero, zero_mul,
        Complex.tricomiIncompleteGamma_zero_right]
      have hsub : (-α : ℂ) + 1 = ((1 - α : ℝ) : ℂ) := by push_cast; ring
      rw [hsub, Complex.Gamma_ofReal]
      have hgam_ne : (Real.Gamma (1 - α) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos (sub_pos.mpr hα1)).ne'
      have hzero : -((Real.pi * lam * h ^ 2 * Real.Gamma (1 - α) : ℝ) : ℂ) *
          ((Real.Gamma (1 - α) : ℝ) : ℂ)⁻¹ + ((Real.pi * lam * h ^ 2 : ℝ) : ℂ) = 0 := by
        push_cast
        field_simp
        ring
      rw [hzero, Complex.exp_zero]
    have hev : psiPointLOS lam α α⁻¹ h βbar =ᶠ[𝓝[>] (0 : ℝ)] g := by
      filter_upwards [self_mem_nhdsWithin] with ω hω
      have hω_pos : 0 < ω := hω
      rw [psiPointLOS_def]
      have h_abs_ω : |ω| = ω := abs_of_pos hω_pos
      have h_abs_β : |βbar| = βbar := abs_of_pos hβ
      have harg : -Complex.I * ((|ω| : ℝ) : ℂ) * ((βbar ^ 2 : ℝ) : ℂ) /
          (((h ^ 2) ^ α⁻¹ : ℝ) : ℂ) = -Complex.I * (ω : ℂ) * (κ : ℂ) := by
        rw [h_abs_ω]
        push_cast [κ]
        ring
      rw [harg, h_abs_ω, h_abs_β]
      have hred := rpow_mul_regularizedLowerGamma_mul_tan hκ_pos hω_pos hα0 hα1
      have hκ_pow : κ ^ (-α) = βbar ^ (-2 * α) * h ^ 2 := by
        rw [show κ = βbar ^ 2 / (h ^ 2) ^ α⁻¹ from rfl,
          Real.div_rpow (sq_nonneg βbar) (Real.rpow_nonneg hh_pos.le _),
          ← Real.rpow_natCast βbar 2, ← Real.rpow_mul hβ.le, ← Real.rpow_mul hh_pos.le,
          show ((2 : ℕ) : ℝ) * -α = -2 * α by ring,
          show α⁻¹ * -α = -1 by rw [mul_neg, inv_mul_cancel₀ hα0.ne'],
          Real.rpow_neg_one, div_inv_eq_mul]
      have hcoeff :
          -((Real.pi * lam / cAlpha α * (βbar ^ (2 * α)) : ℝ) : ℂ) *
              ((κ ^ (-α) / Real.cos (Real.pi * α / 2) : ℝ) : ℂ) =
            -((Real.pi * lam * h ^ 2 * Real.Gamma (1 - α) : ℝ) : ℂ) := by
        have hβ_cancel : βbar ^ (2 * α) * βbar ^ (-2 * α) = 1 := by
          rw [← Real.rpow_add hβ, show 2 * α + -2 * α = 0 by ring, Real.rpow_zero]
        have hc_eq : (cAlpha α)⁻¹ = Real.Gamma (1 - α) * Real.cos (Real.pi * α / 2) := by
          rw [cAlpha_def, inv_inv]
        have hcos_ne : Real.cos (Real.pi * α / 2) ≠ 0 := by
          refine (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩).ne'
          · nlinarith [Real.pi_pos]
          · nlinarith [Real.pi_pos]
        rw [neg_mul, ← Complex.ofReal_mul, ← Complex.ofReal_neg, ← Complex.ofReal_neg]
        congr 1
        rw [hκ_pow]
        calc
          -(Real.pi * lam / cAlpha α * βbar ^ (2 * α) *
              (βbar ^ (-2 * α) * h ^ 2 / Real.cos (Real.pi * α / 2)))
              = -(Real.pi * lam * (cAlpha α)⁻¹ * (βbar ^ (2 * α) * βbar ^ (-2 * α)) * h ^ 2 /
                  Real.cos (Real.pi * α / 2)) := by ring
          _ = -(Real.pi * lam * h ^ 2 * Real.Gamma (1 - α)) := by
                rw [hβ_cancel, hc_eq]
                field_simp
      have hexp_eq :
          -((Real.pi * lam / cAlpha α * ω ^ α * βbar ^ (2 * α) : ℝ) : ℂ) *
              regularizedLowerGamma (-α) (-Complex.I * (ω : ℂ) * (κ : ℂ)) *
              (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * α / 2) : ℂ)) +
            ((Real.pi * lam * h ^ 2 : ℝ) : ℂ) =
          -((Real.pi * lam * h ^ 2 * Real.Gamma (1 - α) : ℝ) : ℂ) *
              Complex.tricomiIncompleteGamma (-α) (-Complex.I * (ω : ℂ) * (κ : ℂ)) +
            ((Real.pi * lam * h ^ 2 : ℝ) : ℂ) := by
        have hsplit : -((Real.pi * lam / cAlpha α * ω ^ α * βbar ^ (2 * α) : ℝ) : ℂ) *
            regularizedLowerGamma (-α) (-Complex.I * (ω : ℂ) * (κ : ℂ)) *
            (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * α / 2) : ℂ)) =
            -((Real.pi * lam / cAlpha α * βbar ^ (2 * α) : ℝ) : ℂ) *
              (((ω ^ α : ℝ) : ℂ) *
                regularizedLowerGamma (-α) (-Complex.I * (ω : ℂ) * (κ : ℂ)) *
                (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * α / 2) : ℂ))) := by
          push_cast
          ring
        rw [hsplit, hred, ← mul_assoc, hcoeff]
      rw [hexp_eq]
    have hlim : Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      simpa [hg_zero] using
        (hg_cont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    exact hlim.congr' hev.symm

/-- For `0 < α < 1`, `0 < lam`, `0 < d`, `0 < βbar`, and `2 ≤ L`, the augmented NLOS formula
`psiAugmented L lam α α⁻¹ h d βbar ω` exceeds `1` in modulus for sufficiently small `ω > 0`. -/
theorem erratum_append3_limit_gt_one {L : ℕ} {lam α h d βbar : ℝ}
    (hL : 2 ≤ L) (hα0 : 0 < α) (hα1 : α < 1) (hlam : 0 < lam) (hd : 0 < d) (hβ : 0 < βbar) :
    ∃ ω > 0, 1 < ‖psiAugmented L lam α α⁻¹ h d βbar ω‖ := by
  let E : ℝ := Real.pi * lam * d * Real.sqrt (h ^ 2 + d ^ 2) *
    (2 + βbar ^ α * cAlpha (α / 2) / cAlpha α)
  have hE_pos : 0 < E := by
    have hc1 := cAlpha_pos hα0 hα1
    have hc2 := cAlpha_pos (by positivity : 0 < α / 2) (by linarith : α / 2 < 1)
    have hsqrt : 0 < Real.sqrt (h ^ 2 + d ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hfac : 0 < 2 + βbar ^ α * cAlpha (α / 2) / cAlpha α := by positivity
    positivity
  have ht1 := tendsto_psiAugmented1_zero_right (lam := lam) (h := h) hα0 hα1 hd hβ
  have ht2 := tendsto_psiAugmented2_zero_right (lam := lam) (h := h) hα0 hα1 hd hβ
  have htp := tendsto_psiPointLOS_zero_right (lam := lam) (h := h) hα0 hα1 hβ
  have ht_nlos : Tendsto (psiNLOS lam α α⁻¹ h d βbar) (𝓝[>] 0) (𝓝 (Complex.exp (E : ℂ))) := by
    have hmul : Tendsto (fun ω ↦ psiAugmented1 lam α α⁻¹ h d βbar ω *
        psiAugmented2 lam α α⁻¹ h d βbar ω) (𝓝[>] 0)
        (𝓝 (1 * Complex.exp (E : ℂ))) := ht1.mul ht2
    rw [one_mul] at hmul
    exact hmul.congr (fun ω ↦ (psiNLOS_def lam α α⁻¹ h d βbar ω).symm)
  have ht_aug : Tendsto (psiAugmented L lam α α⁻¹ h d βbar) (𝓝[>] 0)
      (𝓝 ((Complex.exp (E : ℂ)) ^ (L - 1))) := by
    have hmul : Tendsto (fun ω ↦ psiNLOS lam α α⁻¹ h d βbar ω ^ (L - 1) *
        psiPointLOS lam α α⁻¹ h βbar ω) (𝓝[>] 0)
        (𝓝 ((Complex.exp (E : ℂ)) ^ (L - 1) * 1)) := (ht_nlos.pow (L - 1)).mul htp
    rw [mul_one] at hmul
    exact hmul.congr (fun ω ↦ (psiAugmented_def L lam α α⁻¹ h d βbar ω).symm)
  have ht_norm : Tendsto (fun ω ↦ ‖psiAugmented L lam α α⁻¹ h d βbar ω‖) (𝓝[>] 0)
      (𝓝 (‖(Complex.exp (E : ℂ)) ^ (L - 1)‖)) :=
    ht_aug.norm
  have hlim_gt : 1 < ‖(Complex.exp (E : ℂ)) ^ (L - 1)‖ := by
    rw [norm_pow, ← Complex.ofReal_exp, Complex.norm_of_nonneg (Real.exp_pos E).le]
    have hexp_gt : 1 < Real.exp E := Real.one_lt_exp_iff.mpr hE_pos
    exact one_lt_pow₀ hexp_gt (Nat.sub_ne_zero_of_lt hL)
  have hev : ∀ᶠ ω in 𝓝[>] (0 : ℝ), 1 < ‖psiAugmented L lam α α⁻¹ h d βbar ω‖ :=
    ht_norm.eventually (Ioi_mem_nhds hlim_gt)
  obtain ⟨ω, hω_gt, hω_pos⟩ := (hev.and self_mem_nhdsWithin).exists
  exact ⟨ω, hω_pos, hω_gt⟩

/-- No probability measure on `ℝ` has `psiAugmented L lam α α⁻¹ h d βbar` as its characteristic
function when `2 ≤ L`, `0 < α < 1`, `0 < lam`, `0 < d`, and `0 < βbar`. -/
theorem erratum_append3_not_charFun {L : ℕ} {lam α h d βbar : ℝ}
    (hL : 2 ≤ L) (hα0 : 0 < α) (hα1 : α < 1) (hlam : 0 < lam) (hd : 0 < d) (hβ : 0 < βbar) :
    ¬ ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧
      ∀ ω, MeasureTheory.charFun μ ω = psiAugmented L lam α α⁻¹ h d βbar ω := by
  rintro ⟨μ, hμ, hcf⟩
  obtain ⟨ω, _, hgt⟩ := erratum_append3_limit_gt_one hL hα0 hα1 hlam hd hβ
  have hle := MeasureTheory.norm_charFun_le_one (μ := μ) ω
  rw [hcf ω] at hle
  exact not_lt_of_ge hle hgt

end Papers.arxiv_2202_10363
