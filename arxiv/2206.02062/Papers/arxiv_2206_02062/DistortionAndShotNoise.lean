module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shenjie Huang, Yichen Li, Cheng Chen,
   Mohammad Dehghani Soltani, Robert Henderson, Majid Safari, Harald Haas, "Performance Analysis
   of SPAD-Based Optical Wireless Communication with OFDM", arXiv:2206.02062 (v1),
   https://arxiv.org/abs/2206.02062. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_02062.ChannelAndSpadStats
public import Papers.arxiv_2206_02062.DistortionMoments

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Second Moment, Distortion Variance, Frequency Channel, and Shot-Noise Variance

Formalization of Section 3 (Proposition 3 `spadSecondMomentClosed`, distortion noise variance
`spadDistortNoiseVar`, frequency-domain channel, and Proposition 4 `spadShotNoiseVarClosed`,
Eqs. (32), (38)–(56)) of `arXiv:2206.02062v1` under standard Lean axioms.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators NNReal Topology

namespace Papers.arxiv_2206_02062

private lemma sqrt_two_pi_ne_zero : Real.sqrt (2 * Real.pi) ≠ 0 :=
  (Real.sqrt_pos.mpr (by positivity)).ne'

private lemma stdGaussPDF_eq_exp (x : ℝ) :
    stdGaussPDF x = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) := by
  rw [stdGaussPDF_apply, TauCeti.Probability.gaussianPDFReal_zero_one]; congr 2; ring

private lemma sqrt_two_pi_mul_stdGaussPDF (u : ℝ) :
    Real.sqrt (2 * Real.pi) * stdGaussPDF u = Real.exp (-(u ^ 2 / 2)) := by
  rw [stdGaussPDF_eq_exp, ← mul_assoc, mul_inv_cancel₀ sqrt_two_pi_ne_zero, one_mul, neg_div]

private lemma exp_two_sq_div_two_eq (ψ₁ τd : ℝ) (Na : ℕ) :
    (2 * ψ₁ * τd / Na) ^ 2 / 2 = 2 * ψ₁ ^ 2 * τd ^ 2 / (Na : ℝ) ^ 2 := by
  rw [div_pow, div_div, mul_comm ((Na : ℝ) ^ 2) 2, ← div_div,
    show (2 * ψ₁ * τd) ^ 2 / 2 = 2 * ψ₁ ^ 2 * τd ^ 2 by ring]

private lemma exp_combine_shifted_two (ψ₁ ψ₂ κ τd : ℝ) (Na : ℕ) :
    Real.exp (-(2 * ψ₂ * τd / Na) + 2 * ψ₁ ^ 2 * τd ^ 2 / (Na : ℝ) ^ 2) *
        Real.exp (-(κ + 2 * ψ₁ * τd / Na) ^ 2 / 2) =
      Real.exp (-(2 * (ψ₁ * κ + ψ₂) * τd / Na)) * Real.exp (-(1 / 2 * κ ^ 2)) := by
  rw [← exp_two_sq_div_two_eq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring

private lemma fft_apply_eq (K : ℕ) [NeZero K] (y : EuclideanSpace ℂ (ZMod K)) (k : ZMod K) :
    ofdmFFT K y k = (Real.sqrt K : ℂ)⁻¹ * ∑ n : ZMod K, y n * ZMod.stdAddChar (-(n * k)) := by
  rw [ofdmFFT_def, ZMod.unitaryDFT_apply, ZMod.dft_apply]; congr 1
  exact Finset.sum_congr rfl fun n _ ↦ by change ZMod.stdAddChar (-(n * k)) * y n = _; rw [mul_comm]

/-! ### 1. Proposition 3: Closed-Form Second Moment and Distortion Noise Variance -/

section Proposition3

/-- Shifted second-order Gaussian interval integral $\mathcal{U}_1$. -/
@[nolint defsWithUnderscore]
def spadU1 (ψ₁ κb κt τd : ℝ) (Na : ℕ) : ℝ :=
  ∫ x in κb..κt, x ^ 2 * Real.exp (-(1 / 2) * (x + 2 * ψ₁ * τd / Na) ^ 2)
/-- Definitional formula for `spadU1`. -/
theorem spadU1_def (ψ₁ κb κt τd : ℝ) (Na : ℕ) : spadU1 ψ₁ κb κt τd Na =
    ∫ x in κb..κt, x ^ 2 * Real.exp (-(1 / 2) * (x + 2 * ψ₁ * τd / Na) ^ 2) := by rfl
/-- Reduction of `spadU1` to `expShiftedTwo`. -/
theorem spadU1_eq_expShiftedTwo (ψ₁ κb κt τd : ℝ) (Na : ℕ) :
    spadU1 ψ₁ κb κt τd Na = ProbabilityTheory.expShiftedTwo κb κt (2 * ψ₁ * τd / Na) := by
  rw [spadU1_def, ProbabilityTheory.expShiftedTwo_def]
  exact intervalIntegral.integral_congr fun x _ ↦ by congr 2; ring
/-- Relation between `spadU1` and `spadW1` with $\psi_1$ doubled to $2\psi_1$. -/
theorem spadU1_eq_spadW1 (ψ₁ ψ₂ κb κt τd : ℝ) (Na : ℕ) : spadU1 ψ₁ κb κt τd Na =
    Real.exp (ψ₂ * τd / Na - 2 * ψ₁ ^ 2 * τd ^ 2 / (Na : ℝ) ^ 2) *
      spadW1 (2 * ψ₁) ψ₂ κb κt τd Na := by
  rw [spadU1_eq_expShiftedTwo, ProbabilityTheory.expShiftedTwo_eq_expTiltedTwo,
    spadW1_eq_expTiltedTwo, exp_two_sq_div_two_eq, ← mul_assoc, ← Real.exp_add]; congr 2; ring
/-- Closed form of `spadU1` in terms of `Real.exp` and `gaussianQ`. -/
theorem spadU1_eq (ψ₁ κb κt τd : ℝ) (Na : ℕ) : spadU1 ψ₁ κb κt τd Na =
    Real.sqrt (2 * Real.pi) * (1 + (2 * ψ₁ * τd / Na) ^ 2) *
        (gaussianQ (κb + 2 * ψ₁ * τd / Na) - gaussianQ (κt + 2 * ψ₁ * τd / Na)) +
      (κb - 2 * ψ₁ * τd / Na) * Real.exp (-(κb + 2 * ψ₁ * τd / Na) ^ 2 / 2) -
      (κt - 2 * ψ₁ * τd / Na) * Real.exp (-(κt + 2 * ψ₁ * τd / Na) ^ 2 / 2) := by
  rw [spadU1_eq_expShiftedTwo, ProbabilityTheory.expShiftedTwo_eq_exp]

/-- Shifted first-order Gaussian interval integral $\mathcal{U}_2$. -/
@[nolint defsWithUnderscore]
def spadU2 (ψ₁ κb κt τd : ℝ) (Na : ℕ) : ℝ :=
  ∫ x in κb..κt, x * Real.exp (-(1 / 2) * (x + 2 * ψ₁ * τd / Na) ^ 2)
/-- Definitional formula for `spadU2`. -/
theorem spadU2_def (ψ₁ κb κt τd : ℝ) (Na : ℕ) : spadU2 ψ₁ κb κt τd Na =
    ∫ x in κb..κt, x * Real.exp (-(1 / 2) * (x + 2 * ψ₁ * τd / Na) ^ 2) := by rfl
/-- Reduction of `spadU2` to `expShiftedOne`. -/
theorem spadU2_eq_expShiftedOne (ψ₁ κb κt τd : ℝ) (Na : ℕ) :
    spadU2 ψ₁ κb κt τd Na = ProbabilityTheory.expShiftedOne κb κt (2 * ψ₁ * τd / Na) := by
  rw [spadU2_def, ProbabilityTheory.expShiftedOne_def]
  exact intervalIntegral.integral_congr fun x _ ↦ by congr 2; ring
/-- Relation between `spadU2` and `spadW2` with $\psi_1$ doubled to $2\psi_1$. -/
theorem spadU2_eq_spadW2 (ψ₁ ψ₂ κb κt τd : ℝ) (Na : ℕ) : spadU2 ψ₁ κb κt τd Na =
    Real.exp (ψ₂ * τd / Na - 2 * ψ₁ ^ 2 * τd ^ 2 / (Na : ℝ) ^ 2) *
      spadW2 (2 * ψ₁) ψ₂ κb κt τd Na := by
  rw [spadU2_eq_expShiftedOne, ProbabilityTheory.expShiftedOne_eq_expTiltedOne,
    spadW2_eq_expTiltedOne, exp_two_sq_div_two_eq, ← mul_assoc, ← Real.exp_add]; congr 2; ring
/-- Closed form of `spadU2` in terms of `Real.exp` and `gaussianQ`. -/
theorem spadU2_eq (ψ₁ κb κt τd : ℝ) (Na : ℕ) : spadU2 ψ₁ κb κt τd Na =
    Real.exp (-(κb + 2 * ψ₁ * τd / Na) ^ 2 / 2) - Real.exp (-(κt + 2 * ψ₁ * τd / Na) ^ 2 / 2) -
      Real.sqrt (2 * Real.pi) * (2 * ψ₁ * τd / Na) * (gaussianQ (κb + 2 * ψ₁ * τd / Na) -
        gaussianQ (κt + 2 * ψ₁ * τd / Na)) := by
  rw [spadU2_eq_expShiftedOne, ProbabilityTheory.expShiftedOne_eq_exp]

/-- Shifted zeroth-order Gaussian interval integral $\mathcal{U}_3$. -/
@[nolint defsWithUnderscore]
def spadU3 (ψ₁ κb κt τd : ℝ) (Na : ℕ) : ℝ :=
  ∫ x in κb..κt, Real.exp (-(1 / 2) * (x + 2 * ψ₁ * τd / Na) ^ 2)
/-- Definitional formula for `spadU3`. -/
theorem spadU3_def (ψ₁ κb κt τd : ℝ) (Na : ℕ) : spadU3 ψ₁ κb κt τd Na =
    ∫ x in κb..κt, Real.exp (-(1 / 2) * (x + 2 * ψ₁ * τd / Na) ^ 2) := by rfl
/-- Reduction of `spadU3` to `expShiftedZero`. -/
theorem spadU3_eq_expShiftedZero (ψ₁ κb κt τd : ℝ) (Na : ℕ) :
    spadU3 ψ₁ κb κt τd Na = ProbabilityTheory.expShiftedZero κb κt (2 * ψ₁ * τd / Na) := by
  rw [spadU3_def, ProbabilityTheory.expShiftedZero_def]
  exact intervalIntegral.integral_congr fun x _ ↦ by congr 1; ring
/-- Closed form of `spadU3` in terms of `ProbabilityTheory.gaussianQ`. -/
theorem spadU3_eq (ψ₁ κb κt τd : ℝ) (Na : ℕ) : spadU3 ψ₁ κb κt τd Na = Real.sqrt (2 * Real.pi) *
    (gaussianQ (κb + 2 * ψ₁ * τd / Na) - gaussianQ (κt + 2 * ψ₁ * τd / Na)) := by
  rw [spadU3_eq_expShiftedZero, ProbabilityTheory.expShiftedZero_eq]

/-- Interior second-moment integral $\mathcal{U}$. -/
@[nolint defsWithUnderscore]
def spadU (ψ₁ ψ₂ κb κt Ts τd : ℝ) (Na : ℕ) : ℝ :=
  ∫ x in κb..κt, spadDistortCore ψ₁ ψ₂ Ts τd Na x ^ 2 * stdGaussPDF x
/-- Definitional formula for `spadU`. -/
theorem spadU_def (ψ₁ ψ₂ κb κt Ts τd : ℝ) (Na : ℕ) : spadU ψ₁ ψ₂ κb κt Ts τd Na =
    ∫ x in κb..κt, spadDistortCore ψ₁ ψ₂ Ts τd Na x ^ 2 * stdGaussPDF x := by rfl
/-- Decomposition of $\mathcal{U}$ in terms of `spadU1`, `spadU2`, and `spadU3`. -/
theorem spadU_eq (ψ₁ ψ₂ κb κt Ts τd : ℝ) (Na : ℕ) : spadU ψ₁ ψ₂ κb κt Ts τd Na =
    Ts ^ 2 / Real.sqrt (2 * Real.pi) *
        Real.exp (-(2 * ψ₂ * τd / Na) + 2 * ψ₁ ^ 2 * τd ^ 2 / (Na : ℝ) ^ 2) *
        (ψ₁ ^ 2 * spadU1 ψ₁ κb κt τd Na + 2 * ψ₁ * ψ₂ * spadU2 ψ₁ κb κt τd Na +
          ψ₂ ^ 2 * spadU3 ψ₁ κb κt τd Na) := by
  let c := Ts ^ 2 / Real.sqrt (2 * Real.pi) *
    Real.exp (-(2 * ψ₂ * τd / Na) + 2 * ψ₁ ^ 2 * τd ^ 2 / (Na : ℝ) ^ 2)
  let g (k : ℕ) (x : ℝ) := x ^ k * Real.exp (-(1 / 2) * (x + 2 * ψ₁ * τd / Na) ^ 2)
  have hi (a : ℝ) (k : ℕ) : IntervalIntegrable (fun x ↦ a * g k x) volume κb κt :=
    (by dsimp [g]; fun_prop : Continuous _).intervalIntegrable κb κt
  have hcongr : spadU ψ₁ ψ₂ κb κt Ts τd Na =
      ∫ x in κb..κt, c * (ψ₁ ^ 2 * g 2 x + 2 * ψ₁ * ψ₂ * g 1 x + ψ₂ ^ 2 * g 0 x) := by
    rw [spadU_def]; refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [spadDistortCore_apply, stdGaussPDF_eq_exp]; dsimp [c, g]; simp only [pow_one, pow_zero,
      one_mul]
    rw [mul_pow, mul_pow,
      show Real.exp (-((ψ₁ * x + ψ₂) * τd / Na)) ^ 2 =
        Real.exp (-(2 * (ψ₁ * x + ψ₂) * τd / Na)) by rw [sq, ← Real.exp_add]; congr 1; ring,
      show -(1 / 2) * (x + 2 * ψ₁ * τd / Na) ^ 2 = -(x + 2 * ψ₁ * τd / Na) ^ 2 / 2 by ring,
      show -x ^ 2 / 2 = -(1 / 2 * x ^ 2) by ring]
    rw [show (ψ₁ * x + ψ₂) ^ 2 * Ts ^ 2 * Real.exp (-(2 * (ψ₁ * x + ψ₂) * τd / Na)) *
          ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 * x ^ 2))) =
        (ψ₁ * x + ψ₂) ^ 2 * Ts ^ 2 * (Real.sqrt (2 * Real.pi))⁻¹ *
          (Real.exp (-(2 * (ψ₁ * x + ψ₂) * τd / Na)) * Real.exp (-(1 / 2 * x ^ 2))) by ring,
      ← exp_combine_shifted_two ψ₁ ψ₂ x τd Na, div_eq_mul_inv (Ts ^ 2)]
    ring
  rw [hcongr, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add ((hi _ 2).add (hi _ 1)) (hi _ 0),
    intervalIntegral.integral_add (hi _ 2) (hi _ 1), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  dsimp only [c]
  simp only [g, pow_one, pow_zero, one_mul, spadU1_def, spadU2_def, spadU3_def]

/-- Closed-form second moment $\mathbb{E}[\mu_{\mathrm{a}}^2(x)]$ of the clipped PQ-SPAD output. -/
@[nolint defsWithUnderscore]
def spadSecondMomentClosed (ψ₁ ψ₂ κb κt Ts τd : ℝ) (Na : ℕ) : ℝ :=
  Ts ^ 2 / Real.sqrt (2 * Real.pi) * Real.exp (-(2 * (ψ₁ * κb + ψ₂) * τd / Na)) *
      ((ψ₁ ^ 2 * κb - 2 * ψ₁ ^ 3 * τd / Na + 2 * ψ₁ * ψ₂) * Real.exp (-(1 / 2 * κb ^ 2)) +
        Real.sqrt (2 * Real.pi) * (ψ₁ * κb + ψ₂) ^ 2 * gaussianQ (-κb)) -
    Ts ^ 2 / Real.sqrt (2 * Real.pi) * Real.exp (-(2 * (ψ₁ * κt + ψ₂) * τd / Na)) *
      ((ψ₁ ^ 2 * κt - 2 * ψ₁ ^ 3 * τd / Na + 2 * ψ₁ * ψ₂) * Real.exp (-(1 / 2 * κt ^ 2)) -
        Real.sqrt (2 * Real.pi) * (ψ₁ * κt + ψ₂) ^ 2 * gaussianQ κt) +
    Ts ^ 2 * Real.exp (-(2 * ψ₂ * τd / Na) + 2 * ψ₁ ^ 2 * τd ^ 2 / Na ^ 2) *
      (ψ₁ ^ 2 + (2 * ψ₁ ^ 2 * τd / Na - ψ₂) ^ 2) *
      (gaussianQ (κb + 2 * ψ₁ * τd / Na) - gaussianQ (κt + 2 * ψ₁ * τd / Na))
/-- Definitional formula for `spadSecondMomentClosed`. -/
theorem spadSecondMomentClosed_def (ψ₁ ψ₂ κb κt Ts τd : ℝ) (Na : ℕ) :
    spadSecondMomentClosed ψ₁ ψ₂ κb κt Ts τd Na =
      Ts ^ 2 / Real.sqrt (2 * Real.pi) * Real.exp (-(2 * (ψ₁ * κb + ψ₂) * τd / Na)) *
          ((ψ₁ ^ 2 * κb - 2 * ψ₁ ^ 3 * τd / Na + 2 * ψ₁ * ψ₂) * Real.exp (-(1 / 2 * κb ^ 2)) +
            Real.sqrt (2 * Real.pi) * (ψ₁ * κb + ψ₂) ^ 2 * gaussianQ (-κb)) -
        Ts ^ 2 / Real.sqrt (2 * Real.pi) * Real.exp (-(2 * (ψ₁ * κt + ψ₂) * τd / Na)) *
          ((ψ₁ ^ 2 * κt - 2 * ψ₁ ^ 3 * τd / Na + 2 * ψ₁ * ψ₂) * Real.exp (-(1 / 2 * κt ^ 2)) -
            Real.sqrt (2 * Real.pi) * (ψ₁ * κt + ψ₂) ^ 2 * gaussianQ κt) +
        Ts ^ 2 * Real.exp (-(2 * ψ₂ * τd / Na) + 2 * ψ₁ ^ 2 * τd ^ 2 / Na ^ 2) *
          (ψ₁ ^ 2 + (2 * ψ₁ ^ 2 * τd / Na - ψ₂) ^ 2) *
          (gaussianQ (κb + 2 * ψ₁ * τd / Na) - gaussianQ (κt + 2 * ψ₁ * τd / Na)) := by rfl

/-- Boundary plus interior decomposition of $\mathbb{E}[\mu_{\mathrm{a}}^2(x)]$ via `spadU`. -/
theorem integral_spadDistort_sq_eq_add_spadU (ψ₁ ψ₂ : ℝ) {κb κt : ℝ} (hκ : κb ≤ κt)
    (Ts τd : ℝ) (Na : ℕ) : ∫ x, spadDistort ψ₁ ψ₂ κb κt hκ Ts τd Na x ^ 2 ∂(gaussianReal 0 1) =
    (ψ₁ * κt + ψ₂) ^ 2 * Ts ^ 2 * Real.exp (-(2 * (ψ₁ * κt + ψ₂) * τd / Na)) * gaussianQ κt +
      (ψ₁ * κb + ψ₂) ^ 2 * Ts ^ 2 * Real.exp (-(2 * (ψ₁ * κb + ψ₂) * τd / Na)) *
        gaussianQ (-κb) + spadU ψ₁ ψ₂ κb κt Ts τd Na := by
  rw [spadDistort_eq_clippedLift]
  change ∫ x, ProbabilityTheory.clippedLift κb κt (spadDistortCore ψ₁ ψ₂ Ts τd Na) x ^ 2 ∂_ = _
  rw [ProbabilityTheory.integral_sq_clippedLift_gaussianReal hκ
    (continuous_spadDistortCore ψ₁ ψ₂ Ts τd Na).continuousOn, spadDistortCore_apply,
    spadDistortCore_apply, spadU_def]
  have hexp (κ : ℝ) : ((ψ₁ * κ + ψ₂) * Ts * Real.exp (-((ψ₁ * κ + ψ₂) * τd / Na))) ^ 2 =
      (ψ₁ * κ + ψ₂) ^ 2 * Ts ^ 2 * Real.exp (-(2 * (ψ₁ * κ + ψ₂) * τd / Na)) := by
    rw [mul_pow, mul_pow, sq (Real.exp _), ← Real.exp_add]; congr 2; ring
  rw [hexp κb, hexp κt]; simp_rw [stdGaussPDF_apply]; ring

/-- Closed-form second moment $\mathbb{E}[\mu_{\mathrm{a}}^2(x)]$ under $x \sim N(0, 1)$. -/
theorem integral_spadDistort_sq_eq_spadSecondMomentClosed (ψ₁ ψ₂ : ℝ) {κb κt : ℝ}
    (hκ : κb ≤ κt) (Ts τd : ℝ) {Na : ℕ} (hNa : 0 < Na) :
    ∫ x, spadDistort ψ₁ ψ₂ κb κt hκ Ts τd Na x ^ 2 ∂(gaussianReal 0 1) =
      spadSecondMomentClosed ψ₁ ψ₂ κb κt Ts τd Na := by
  have hs := sqrt_two_pi_ne_zero; have hNaR : (Na : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNa.ne'
  rw [integral_spadDistort_sq_eq_add_spadU, spadU_eq, spadU1_eq, spadU2_eq, spadU3_eq,
    spadSecondMomentClosed_def]
  have hcb :
      Real.exp (-(2 * ψ₂ * τd / Na) + 2 * ψ₁ ^ 2 * τd ^ 2 / (Na : ℝ) ^ 2) *
          Real.exp (-(κb + 2 * ψ₁ * τd / Na) ^ 2 / 2) =
        Real.exp (-(2 * (ψ₁ * κb + ψ₂) * τd / Na)) * Real.exp (-(1 / 2 * κb ^ 2)) :=
    exp_combine_shifted_two ψ₁ ψ₂ κb τd Na
  have hct :
      Real.exp (-(2 * ψ₂ * τd / Na) + 2 * ψ₁ ^ 2 * τd ^ 2 / (Na : ℝ) ^ 2) *
          Real.exp (-(κt + 2 * ψ₁ * τd / Na) ^ 2 / 2) =
        Real.exp (-(2 * (ψ₁ * κt + ψ₂) * τd / Na)) * Real.exp (-(1 / 2 * κt ^ 2)) :=
    exp_combine_shifted_two ψ₁ ψ₂ κt τd Na
  set E := Real.exp (-(2 * ψ₂ * τd / Na) + 2 * ψ₁ ^ 2 * τd ^ 2 / (Na : ℝ) ^ 2)
  set Eb := Real.exp (-(κb + 2 * ψ₁ * τd / Na) ^ 2 / 2)
  set Et := Real.exp (-(κt + 2 * ψ₁ * τd / Na) ^ 2 / 2)
  set E2b := Real.exp (-(2 * (ψ₁ * κb + ψ₂) * τd / Na))
  set E2t := Real.exp (-(2 * (ψ₁ * κt + ψ₂) * τd / Na))
  set Gb := Real.exp (-(1 / 2 * κb ^ 2))
  set Gt := Real.exp (-(1 / 2 * κt ^ 2))
  set Qb := gaussianQ (κb + 2 * ψ₁ * τd / Na)
  set Qt := gaussianQ (κt + 2 * ψ₁ * τd / Na)
  have hrew :
      Ts ^ 2 / Real.sqrt (2 * Real.pi) * E *
          (ψ₁ ^ 2 * (Real.sqrt (2 * Real.pi) * (1 + (2 * ψ₁ * τd / Na) ^ 2) * (Qb - Qt) +
            (κb - 2 * ψ₁ * τd / Na) * Eb - (κt - 2 * ψ₁ * τd / Na) * Et) +
            2 * ψ₁ * ψ₂ * (Eb - Et - Real.sqrt (2 * Real.pi) * (2 * ψ₁ * τd / Na) * (Qb - Qt)) +
            ψ₂ ^ 2 * (Real.sqrt (2 * Real.pi) * (Qb - Qt))) =
        Ts ^ 2 / Real.sqrt (2 * Real.pi) * (ψ₁ ^ 2 * (κb - 2 * ψ₁ * τd / Na) + 2 * ψ₁ * ψ₂) *
            (E * Eb) -
          Ts ^ 2 / Real.sqrt (2 * Real.pi) * (ψ₁ ^ 2 * (κt - 2 * ψ₁ * τd / Na) + 2 * ψ₁ * ψ₂) *
            (E * Et) +
          Ts ^ 2 * E * (ψ₁ ^ 2 * (1 + (2 * ψ₁ * τd / Na) ^ 2) - 4 * ψ₁ ^ 2 * ψ₂ * τd / Na +
            ψ₂ ^ 2) * (Qb - Qt) := by
    field_simp [hs, hNaR]; ring
  rw [hrew, hcb, hct]
  field_simp [hs, hNaR]; ring

/-- Closed-form variance $\sigma_{w_{\mathrm{d}}}^2$ of the Bussgang distortion-induced noise. -/
@[nolint defsWithUnderscore]
def spadDistortNoiseVar (ψ₁ ψ₂ κb κt Ts τd : ℝ) (Na : ℕ) : ℝ :=
  spadSecondMomentClosed ψ₁ ψ₂ κb κt Ts τd Na -
    spadMeanClosed ψ₁ ψ₂ κb κt Ts τd Na ^ 2 - spadGainClosed ψ₁ ψ₂ κb κt Ts τd Na ^ 2
/-- Definitional formula for `spadDistortNoiseVar`. -/
theorem spadDistortNoiseVar_def (ψ₁ ψ₂ κb κt Ts τd : ℝ) (Na : ℕ) :
    spadDistortNoiseVar ψ₁ ψ₂ κb κt Ts τd Na = spadSecondMomentClosed ψ₁ ψ₂ κb κt Ts τd Na -
      spadMeanClosed ψ₁ ψ₂ κb κt Ts τd Na ^ 2 - spadGainClosed ψ₁ ψ₂ κb κt Ts τd Na ^ 2 := by rfl

/-- Exact equality between `ProbabilityTheory.variance (spadDistortNoise ...)` under `N(0, 1)`
and `spadDistortNoiseVar`. -/
theorem variance_spadDistortNoise_eq (ψ₁ ψ₂ : ℝ) {κb κt : ℝ} (hκ : κb ≤ κt)
    (Ts τd : ℝ) {Na : ℕ} (hNa : 0 < Na) :
    ProbabilityTheory.variance (spadDistortNoise ψ₁ ψ₂ κb κt hκ Ts τd Na) (gaussianReal 0 1) =
      spadDistortNoiseVar ψ₁ ψ₂ κb κt Ts τd Na := by
  rw [spadDistortNoise_def,
    ProbabilityTheory.bussgang_noise_variance_eq (memLp_two_spadDistort ψ₁ ψ₂ κb κt hκ Ts τd Na),
    integral_spadDistort_sq_eq_spadSecondMomentClosed ψ₁ ψ₂ hκ Ts τd hNa,
    integral_spadDistort_eq_spadMeanClosed ψ₁ ψ₂ hκ Ts τd hNa]
  rw [show ProbabilityTheory.bussgangGain (spadDistort ψ₁ ψ₂ κb κt hκ Ts τd Na) =
        spadBussgangGain ψ₁ ψ₂ κb κt hκ Ts τd Na by rw [spadBussgangGain_def],
    spadBussgangGain_eq_spadGainClosed ψ₁ ψ₂ hκ Ts τd hNa, spadDistortNoiseVar_def]

/-- Closed-form distortion noise variance for an ideal receiver ($\tau_{\mathrm{d}} = 0$). -/
@[nolint defsWithUnderscore]
def spadDistortNoiseVarIdeal (ψ₁ κb κt Ts : ℝ) : ℝ :=
  ψ₁ ^ 2 * Ts ^ 2 * (gaussianQ κb - gaussianQ κt + κb * stdGaussPDF κb - κt * stdGaussPDF κt) +
    ψ₁ ^ 2 * Ts ^ 2 *
      (κb ^ 2 * gaussianQ (-κb) + κt ^ 2 * gaussianQ κt - (gaussianQ κb - gaussianQ κt) ^ 2) -
    ψ₁ ^ 2 * Ts ^ 2 *
      (stdGaussPDF κb - stdGaussPDF κt + κb * gaussianQ (-κb) + κt * gaussianQ κt) ^ 2
/-- Definitional formula for `spadDistortNoiseVarIdeal`. -/
theorem spadDistortNoiseVarIdeal_def (ψ₁ κb κt Ts : ℝ) : spadDistortNoiseVarIdeal ψ₁ κb κt Ts =
    ψ₁ ^ 2 * Ts ^ 2 * (gaussianQ κb - gaussianQ κt + κb * stdGaussPDF κb - κt * stdGaussPDF κt) +
      ψ₁ ^ 2 * Ts ^ 2 *
        (κb ^ 2 * gaussianQ (-κb) + κt ^ 2 * gaussianQ κt - (gaussianQ κb - gaussianQ κt) ^ 2) -
      ψ₁ ^ 2 * Ts ^ 2 *
        (stdGaussPDF κb - stdGaussPDF κt + κb * gaussianQ (-κb) + κt * gaussianQ κt) ^ 2 := by rfl

/-- Specialization of `spadDistortNoiseVar` to zero dead time ($\tau_{\mathrm{d}} = 0$). -/
theorem spadDistortNoiseVar_ideal (ψ₁ ψ₂ κb κt Ts : ℝ) (Na : ℕ) :
    spadDistortNoiseVar ψ₁ ψ₂ κb κt Ts 0 Na = spadDistortNoiseVarIdeal ψ₁ κb κt Ts := by
  have hs := sqrt_two_pi_ne_zero
  have hQb : gaussianQ (-κb) = 1 - gaussianQ κb := by
    have h := gaussianQ_add_gaussianQ_neg κb; linarith
  rw [spadDistortNoiseVar_def, spadSecondMomentClosed_def, spadMeanClosed_ideal,
    spadGainClosed_ideal, spadGainIdeal_def, spadDistortNoiseVarIdeal_def]
  simp only [mul_zero, zero_div, neg_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, add_zero, Real.exp_zero, mul_one, sub_zero]
  rw [show Real.exp (-(1 / 2 * κb ^ 2)) = Real.sqrt (2 * Real.pi) * stdGaussPDF κb by
      rw [sqrt_two_pi_mul_stdGaussPDF]; congr 1; ring,
    show Real.exp (-(1 / 2 * κt ^ 2)) = Real.sqrt (2 * Real.pi) * stdGaussPDF κt by
      rw [sqrt_two_pi_mul_stdGaussPDF]; congr 1; ring,
    hQb]
  field_simp [hs]; ring

/-- Nonnegativity of the closed-form distortion-induced noise variance. -/
theorem spadDistortNoiseVar_nonneg (ψ₁ ψ₂ : ℝ) {κb κt : ℝ} (hκ : κb ≤ κt)
    (Ts τd : ℝ) {Na : ℕ} (hNa : 0 < Na) : 0 ≤ spadDistortNoiseVar ψ₁ ψ₂ κb κt Ts τd Na := by
  rw [← variance_spadDistortNoise_eq ψ₁ ψ₂ hκ Ts τd hNa]; exact variance_nonneg _ _

/-- Strict positivity of distortion-induced noise variance. -/
theorem spadDistortNoiseVar_pos {ψ₁ ψ₂ κb κt Ts τd : ℝ} {Na : ℕ}
    (hκ : κb < κt) (hψ₁ : ψ₁ ≠ 0) (hTs : Ts ≠ 0) (hNa : 0 < Na) :
    0 < spadDistortNoiseVar ψ₁ ψ₂ κb κt Ts τd Na := by
  rw [← variance_spadDistortNoise_eq ψ₁ ψ₂ hκ.le Ts τd hNa]
  refine lt_of_le_of_ne (variance_nonneg _ _) (Ne.symm fun hvar ↦ ?_)
  let w := spadDistortNoise ψ₁ ψ₂ κb κt hκ.le Ts τd Na
  let c := ∫ x, w x ∂(gaussianReal 0 1)
  have : (gaussianReal 0 1).IsOpenPosMeasure :=
    (gaussianReal_absolutelyContinuous' (μ := 0) (v := 1) one_ne_zero).isOpenPosMeasure
  have heq := MeasureTheory.Measure.eq_of_ae_eq (ae_eq_integral_of_variance_eq_zero
    (memLp_two_spadDistortNoise ψ₁ ψ₂ κb κt hκ.le Ts τd Na) hvar)
    (continuous_spadDistortNoise ψ₁ ψ₂ κb κt hκ.le Ts τd Na) continuous_const
  let α := spadBussgangGain ψ₁ ψ₂ κb κt hκ.le Ts τd Na
  have hw (x : ℝ) : spadDistort ψ₁ ψ₂ κb κt hκ.le Ts τd Na x - α * x = c := by
    have hx := congrFun heq x
    rw [spadDistortNoise_apply] at hx
    change ProbabilityTheory.bussgangNoise (spadDistort ψ₁ ψ₂ κb κt hκ.le Ts τd Na) x = c at hx
    rw [ProbabilityTheory.bussgangNoise_apply] at hx
    dsimp only [α]; rwa [spadBussgangGain_def]
  have h1 := hw (κb - 1); have h2 := hw (κb - 2)
  rw [spadDistort_apply, ofdmClip_of_le hκ.le (by linarith)] at h1
  rw [spadDistort_apply, ofdmClip_of_le hκ.le (by linarith)] at h2
  have hα : α = 0 := by linarith
  have hcore : ∀ x ∈ Set.Ioo κb κt, spadDistortCore ψ₁ ψ₂ Ts τd Na x = c := fun x hx ↦ by
    have hwx := hw x
    rwa [spadDistort_apply, ofdmClip_of_mem_Icc hκ.le (Set.Ioo_subset_Icc_self hx),
      hα, zero_mul, sub_zero] at hwx
  have hdz : ∀ x ∈ Set.Ioo κb κt, 1 - (ψ₁ * x + ψ₂) * τd / Na = 0 := fun x hx ↦ by
    have hd0 := (hasDerivAt_const x c).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx) hcore)
    have hd1 : HasDerivAt (spadDistortCore ψ₁ ψ₂ Ts τd Na) (ψ₁ * Ts *
        (1 - (ψ₁ * x + ψ₂) * τd / Na) * Real.exp (-((ψ₁ * x + ψ₂) * τd / Na))) x := by
      rw [spadDistortCore_def]
      exact ((((hasDerivAt_id x).const_mul ψ₁).add_const ψ₂ |>.mul_const Ts).mul
        ((((hasDerivAt_id x).const_mul ψ₁).add_const ψ₂ |>.mul_const τd).div_const
          (Na : ℝ)).neg.exp).congr_deriv (by simp [id_eq]; ring)
    exact ((mul_eq_zero.mp (hd1.unique hd0)).resolve_right (Real.exp_pos _).ne' |>
      mul_eq_zero.mp).resolve_left (mul_ne_zero hψ₁ hTs)
  have hd₁ := hdz (κb + (κt - κb) / 3) ⟨by linarith, by linarith⟩
  have hd₂ := hdz (κb + 2 * (κt - κb) / 3) ⟨by linarith, by linarith⟩
  by_cases hτ : τd = 0
  · subst hτ; norm_num at hd₁
  · have hdiff : ψ₁ * ((κt - κb) / 3) * τd / Na = 0 := by linear_combination hd₁ - hd₂
    exact div_ne_zero (mul_ne_zero (mul_ne_zero hψ₁ (by linarith)) hτ)
      (Nat.cast_ne_zero.mpr hNa.ne') hdiff

/-- Strict positivity of the ideal linear-receiver clipping noise variance. -/
theorem spadDistortNoiseVarIdeal_pos {ψ₁ κb κt Ts : ℝ} (hκ : κb < κt)
    (hψ₁ : ψ₁ ≠ 0) (hTs : Ts ≠ 0) : 0 < spadDistortNoiseVarIdeal ψ₁ κb κt Ts := by
  rw [← spadDistortNoiseVar_ideal (ψ₂ := 0) (Na := 1)]
  exact spadDistortNoiseVar_pos hκ hψ₁ hTs one_pos

end Proposition3

/-! ### 2. Frequency-Domain Channel Model and Proposition 4 (Shot-Noise Variance) -/

section FrequencyDomainAndProposition4

/-- Frequency-domain linear channel decomposition on every subcarrier $k$. -/
theorem ofdmChannelOutput_fft (K : ℕ) [NeZero K] (α : ℝ) (X wd ws y : EuclideanSpace ℂ (ZMod K))
    (hy : y = (α : ℂ) • ofdmIFFT K X + wd + ws) (k : ZMod K) :
    ofdmFFT K y k = (α : ℂ) * X k + ofdmFFT K wd k + ofdmFFT K ws k := by
  subst hy
  rw [ofdmFFT_def, map_add, map_add, map_smul, PiLp.add_apply, PiLp.add_apply, PiLp.smul_apply,
    ← ofdmFFT_def, ← ofdmFFT_def, ← ofdmFFT_def,
    show ofdmFFT K (ofdmIFFT K X) = X by
      rw [ofdmFFT_def, ofdmIFFT_def]; exact (ZMod.unitaryDFT K).apply_symm_apply X, smul_eq_mul]

/-- The normalized OFDM FFT of a constant vector vanishes at every nonzero subcarrier $k \neq 0$. -/
theorem ofdmFFT_const_eq_zero {K : ℕ} [NeZero K] (c : ℂ) {k : ZMod K} (hk : k ≠ 0) :
    ofdmFFT K (WithLp.toLp 2 fun _ : ZMod K ↦ c) k = 0 := by
  rw [fft_apply_eq]
  have hsum : ∑ n : ZMod K, (WithLp.toLp 2 fun _ : ZMod K ↦ c) n * ZMod.stdAddChar (-(n * k)) =
      c * ∑ n : ZMod K, ZMod.stdAddCharHom (-k) n := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ ↦ by rw [PiLp.toLp_apply, ZMod.stdAddCharHom_apply, mul_neg]
  have hne : ZMod.stdAddCharHom (-k) ≠ 1 := fun h1 ↦ by
    have hpt := DFunLike.congr_fun h1 1
    simp only [ZMod.stdAddCharHom_apply, one_mul, one_apply] at hpt
    rw [← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := K))] at hpt
    exact hk (neg_eq_zero.mp (ZMod.injective_stdAddChar hpt))
  rw [hsum, AddChar.sum_eq_zero_of_ne_one hne, mul_zero, mul_zero]

private lemma ofdmFFT_real_integral_eq {K : ℕ} [NeZero K] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {f : ZMod K → Ω → ℝ}
    (hf : ∀ n, Integrable (f n) P) (k : ZMod K) :
    ∫ ω, ofdmFFT K (WithLp.toLp 2 fun n ↦ (f n ω : ℂ)) k ∂P = (Real.sqrt K : ℂ)⁻¹ *
      ∑ n : ZMod K, ((∫ ω, f n ω ∂P : ℝ) : ℂ) * ZMod.stdAddChar (-(n * k)) := by
  have hpt : ∀ ω, ofdmFFT K (WithLp.toLp 2 fun n ↦ (f n ω : ℂ)) k = (Real.sqrt K : ℂ)⁻¹ *
      ∑ n : ZMod K, (f n ω : ℂ) * ZMod.stdAddChar (-(n * k)) := fun ω ↦ by
    rw [fft_apply_eq]
  simp_rw [hpt]
  rw [integral_const_mul, integral_finsetSum _ fun n _ ↦ (hf n).ofReal.mul_const _]
  congr 1; exact Finset.sum_congr rfl fun n _ ↦ by rw [integral_mul_const, integral_complex_ofReal]

/-- Zero mean of frequency-domain shot noise $W_{\mathrm{s}}[k]$ on every subcarrier. -/
theorem ofdmFFT_shotNoise_integral_eq_zero {K : ℕ} [NeZero K] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {ws : ZMod K → Ω → ℝ}
    (hmem : ∀ n, MemLp (ws n) 2 P) (hmean : ∀ n, ∫ ω, ws n ω ∂P = 0) (k : ZMod K) :
    ∫ ω, ofdmFFT K (WithLp.toLp 2 fun n ↦ (ws n ω : ℂ)) k ∂P = 0 := by
  rw [ofdmFFT_real_integral_eq (fun n ↦ (hmem n).integrable one_le_two)]; simp [hmean]

/-- Frequency-domain shot-noise variance identity. -/
theorem ofdmFFT_shotNoise_sq_mean {K : ℕ} [NeZero K] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ws : ZMod K → Ω → ℝ} (hmem : ∀ n, MemLp (ws n) 2 P)
    (hmean : ∀ n, ∫ ω, ws n ω ∂P = 0)
    (huncorr : ∀ n m, n ≠ m → ProbabilityTheory.covariance (ws n) (ws m) P = 0) (k : ZMod K) :
    ∫ ω, ‖ofdmFFT K (WithLp.toLp 2 fun n ↦ (ws n ω : ℂ)) k‖ ^ 2 ∂P =
      (K : ℝ)⁻¹ * ∑ n : ZMod K, ProbabilityTheory.variance (ws n) P := by
  have hnorm : ∀ ω, ‖ofdmFFT K (WithLp.toLp 2 fun n ↦ (ws n ω : ℂ)) k‖ ^ 2 =
      (K : ℝ)⁻¹ * ∑ n : ZMod K, ∑ m : ZMod K, (ws n ω * ws m ω) *
        (ZMod.stdAddChar (-(n * k)) * starRingEnd ℂ (ZMod.stdAddChar (-(m * k)))).re := fun ω ↦ by
    have hinv : ‖(Real.sqrt K : ℂ)⁻¹‖ ^ 2 = (K : ℝ)⁻¹ := by
      rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg K),
        inv_pow, Real.sq_sqrt (Nat.cast_nonneg K)]
    rw [fft_apply_eq, norm_mul, mul_pow, hinv]; congr 1
    rw [show ∀ z : ℂ, ‖z‖ ^ 2 = (z * starRingEnd ℂ z).re from fun z ↦ by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re],
      map_sum, Finset.sum_mul, Complex.re_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Finset.mul_sum, Complex.re_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [PiLp.toLp_apply, PiLp.toLp_apply, map_mul, Complex.conj_ofReal,
      show ((ws n ω : ℂ) * ZMod.stdAddChar (-(n * k))) * ((ws m ω : ℂ) *
        starRingEnd ℂ (ZMod.stdAddChar (-(m * k)))) = ((ws n ω * ws m ω : ℝ) : ℂ) *
        (ZMod.stdAddChar (-(n * k)) * starRingEnd ℂ (ZMod.stdAddChar (-(m * k)))) by
        push_cast; ring, Complex.re_ofReal_mul]
  simp_rw [hnorm]
  have hint : ∀ n m : ZMod K, Integrable (fun ω ↦ (ws n ω * ws m ω) *
      (ZMod.stdAddChar (-(n * k)) * starRingEnd ℂ (ZMod.stdAddChar (-(m * k)))).re) P :=
    fun n m ↦ ((hmem n).integrable_mul (hmem m)).mul_const _
  rw [integral_const_mul, integral_finsetSum _ fun n _ ↦ integrable_finsetSum _ fun m _ ↦ hint n m]
  congr 1; refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [integral_finsetSum _ fun m _ ↦ hint n m, Finset.sum_eq_single n]
  · have hunit : (ZMod.stdAddChar (-(n * k)) *
        starRingEnd ℂ (ZMod.stdAddChar (-(n * k)))).re = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re,
        (ZMod.stdAddChar (N := K)).norm_apply, one_pow]
    rw [integral_mul_const, hunit, mul_one,
      ProbabilityTheory.variance_of_integral_eq_zero (hmem n).aemeasurable (hmean n)]
    congr 1; ext ω; ring
  · intro m _ hmn
    have hmul0 : ∫ ω, ws n ω * ws m ω ∂P = 0 := by
      have hcov := ProbabilityTheory.covariance_eq_sub (hmem n) (hmem m)
      rw [huncorr n m hmn.symm, hmean n, hmean m, mul_zero, sub_zero] at hcov; exact hcov.symm
    rw [integral_mul_const, hmul0, zero_mul]
  · exact fun hn ↦ absurd (Finset.mem_univ n) hn

/-- Uniform shot-noise variance identity. -/
theorem ofdmFFT_shotNoise_sq_mean_of_eq {K : ℕ} [NeZero K] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ws : ZMod K → Ω → ℝ} (hmem : ∀ n, MemLp (ws n) 2 P)
    (hmean : ∀ n, ∫ ω, ws n ω ∂P = 0)
    (huncorr : ∀ n m, n ≠ m → ProbabilityTheory.covariance (ws n) (ws m) P = 0)
    {σWs2 : ℝ} (hvar : ∀ n, ProbabilityTheory.variance (ws n) P = σWs2) (k : ZMod K) :
    ∫ ω, ‖ofdmFFT K (WithLp.toLp 2 fun n ↦ (ws n ω : ℂ)) k‖ ^ 2 ∂P = σWs2 := by
  have hK : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne K)
  rw [ofdmFFT_shotNoise_sq_mean hmem hmean huncorr k]
  simp_rw [hvar, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]; field_simp [hK]

/-- Cancellation of constant DC bias in frequency-domain distortion noise on $k \neq 0$. -/
theorem ofdmFFT_distortNoise_integral_eq_zero {K : ℕ} [NeZero K] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {wd : ZMod K → Ω → ℝ}
    (hmem : ∀ n, MemLp (wd n) 2 P) {μd : ℝ} (hmean : ∀ n, ∫ ω, wd n ω ∂P = μd)
    {k : ZMod K} (hk : k ≠ 0) :
    ∫ ω, ofdmFFT K (WithLp.toLp 2 fun n ↦ (wd n ω : ℂ)) k ∂P = 0 := by
  rw [ofdmFFT_real_integral_eq (fun n ↦ (hmem n).integrable one_le_two)]
  simp_rw [hmean]
  have hc := ofdmFFT_const_eq_zero (K := K) (μd : ℂ) hk
  rw [fft_apply_eq] at hc
  exact hc

/-- Preservation of distortion-noise variance across the unitary FFT on every nonzero subcarrier. -/
theorem ofdmFFT_distortNoise_sq_mean {K : ℕ} [NeZero K] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {wd : ZMod K → Ω → ℝ} (hmem : ∀ n, MemLp (wd n) 2 P)
    {μd σWd2 : ℝ} (hmean : ∀ n, ∫ ω, wd n ω ∂P = μd)
    (hvar : ∀ n, ProbabilityTheory.variance (wd n) P = σWd2)
    (huncorr : ∀ n m, n ≠ m → ProbabilityTheory.covariance (wd n) (wd m) P = 0)
    {k : ZMod K} (hk : k ≠ 0) :
    ∫ ω, ‖ofdmFFT K (WithLp.toLp 2 fun n ↦ (wd n ω : ℂ)) k‖ ^ 2 ∂P = σWd2 := by
  let wd0 : ZMod K → Ω → ℝ := fun n ω ↦ wd n ω - μd
  have hmem0 : ∀ n, MemLp (wd0 n) 2 P := fun n ↦ (hmem n).sub (memLp_const μd)
  have hmean0 : ∀ n, ∫ ω, wd0 n ω ∂P = 0 := fun n ↦ by
    dsimp [wd0]; rw [integral_sub ((hmem n).integrable one_le_two) (integrable_const μd), hmean n,
      integral_const, probReal_univ, smul_eq_mul, one_mul, sub_self]
  have hvar0 : ∀ n, ProbabilityTheory.variance (wd0 n) P = σWd2 := fun n ↦ by
    dsimp [wd0]; rw [ProbabilityTheory.variance_sub_const (hmem n).aestronglyMeasurable μd, hvar n]
  have huncorr0 : ∀ n m, n ≠ m → ProbabilityTheory.covariance (wd0 n) (wd0 m) P = 0 :=
    fun n m hnm ↦ by
      change ProbabilityTheory.covariance (wd n - fun _ ↦ μd) (wd m - fun _ ↦ μd) P = 0
      rw [ProbabilityTheory.covariance_sub_left (hmem n) (memLp_const μd)
          ((hmem m).sub (memLp_const μd)),
        ProbabilityTheory.covariance_sub_right (hmem n) (hmem m) (memLp_const μd),
        ProbabilityTheory.covariance_const_right, sub_zero,
        ProbabilityTheory.covariance_sub_right (memLp_const μd) (hmem m) (memLp_const μd),
        ProbabilityTheory.covariance_const_left, ProbabilityTheory.covariance_const_left,
        sub_self, sub_zero, huncorr n m hnm]
  have hfft : ∀ ω, ofdmFFT K (WithLp.toLp 2 fun n ↦ (wd n ω : ℂ)) k =
      ofdmFFT K (WithLp.toLp 2 fun n ↦ (wd0 n ω : ℂ)) k := fun ω ↦ by
    have hsplit : (WithLp.toLp 2 fun n : ZMod K ↦ (wd n ω : ℂ)) =
        (WithLp.toLp 2 fun n : ZMod K ↦ (wd0 n ω : ℂ)) +
          (WithLp.toLp 2 fun _ : ZMod K ↦ (μd : ℂ)) := by ext n; simp [wd0]
    rw [hsplit, ofdmFFT_def, map_add, PiLp.add_apply, ← ofdmFFT_def, ← ofdmFFT_def,
      ofdmFFT_const_eq_zero (μd : ℂ) hk, add_zero]
  simp_rw [hfft]; exact ofdmFFT_shotNoise_sq_mean_of_eq hmem0 hmean0 huncorr0 hvar0 k

/-- Counterexample showing the necessity of pairwise uncorrelatedness in Eq. (32) and
Proposition 4 (`SPAD_OFDM.tex`, Section 3, lines 316 and 335–343): for any nonzero subcarrier
$k \neq 0$, feeding identical standard Gaussian time-domain samples $x[n] = Z \sim \mathcal{N}(0,
1)$ into `spadDistortNoise` preserves all marginal moments (`HasLaw`, `MemLp`, mean, and
positive time-domain variance `spadDistortNoiseVar`), yet the frequency-domain FFT variance at $k$
vanishes (`0 ≠ spadDistortNoiseVar`). -/
theorem exists_correlated_distortNoise_fft_variance_ne {K : ℕ} [NeZero K] {k : ZMod K}
    (hk : k ≠ 0) {ψ₁ ψ₂ κb κt Ts τd : ℝ} {Na : ℕ}
    (hκ : κb < κt) (hψ₁ : ψ₁ ≠ 0) (hTs : Ts ≠ 0) (hNa : 0 < Na) :
    ∃ (Ω : Type) (_mΩ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (x wd : ZMod K → Ω → ℝ),
      (∀ n, HasLaw (x n) (gaussianReal 0 1) P) ∧
      (∀ n, MemLp (wd n) 2 P) ∧
      (∀ n, ∫ ω, wd n ω ∂P =
        ∫ t, spadDistortNoise ψ₁ ψ₂ κb κt hκ.le Ts τd Na t ∂(gaussianReal 0 1)) ∧
      (∀ n, ProbabilityTheory.variance (wd n) P = spadDistortNoiseVar ψ₁ ψ₂ κb κt Ts τd Na) ∧
      ∫ ω, ‖ofdmFFT K (WithLp.toLp 2 fun n ↦ (wd n ω : ℂ)) k‖ ^ 2 ∂P ≠
        spadDistortNoiseVar ψ₁ ψ₂ κb κt Ts τd Na := by
  let wd₀ : ℝ → ℝ := spadDistortNoise ψ₁ ψ₂ κb κt hκ.le Ts τd Na
  refine ⟨ℝ, inferInstance, gaussianReal 0 1, inferInstance, fun _ y ↦ y, fun _ y ↦ wd₀ y,
    fun _ ↦ HasLaw.id, fun _ ↦ memLp_two_spadDistortNoise ψ₁ ψ₂ κb κt hκ.le Ts τd Na,
    fun _ ↦ rfl, fun _ ↦ variance_spadDistortNoise_eq ψ₁ ψ₂ hκ.le Ts τd hNa, ?_⟩
  have hzero : ∀ y : ℝ,
      ofdmFFT K (WithLp.toLp 2 fun _ : ZMod K ↦ (wd₀ y : ℂ)) k = 0 :=
    fun y ↦ ofdmFFT_const_eq_zero (wd₀ y : ℂ) hk
  simp_rw [hzero, norm_zero, zero_pow (by norm_num : 2 ≠ 0), integral_zero]
  exact (spadDistortNoiseVar_pos hκ hψ₁ hTs hNa).ne

/-- Unclipped PQ-SPAD array conditional shot-noise variance kernel $\sigma_{\mathrm{a}}^2(x)$. -/
@[nolint defsWithUnderscore]
def spadCondVarCore (ψ₁ ψ₂ Ts τd : ℝ) (Na : ℕ) (x : ℝ) : ℝ :=
  (ψ₁ * x + ψ₂) * Ts * Real.exp (-((ψ₁ * x + ψ₂) * τd / Na)) -
    ((ψ₁ * x + ψ₂) ^ 2 * Ts * τd / Na) * (2 - τd / Ts) *
      Real.exp (-(2 * (ψ₁ * x + ψ₂) * τd / Na))
/-- Function-level definitional formula for `spadCondVarCore`. -/
theorem spadCondVarCore_def (ψ₁ ψ₂ Ts τd : ℝ) (Na : ℕ) : spadCondVarCore ψ₁ ψ₂ Ts τd Na =
    fun x ↦ (ψ₁ * x + ψ₂) * Ts * Real.exp (-((ψ₁ * x + ψ₂) * τd / Na)) -
      ((ψ₁ * x + ψ₂) ^ 2 * Ts * τd / Na) * (2 - τd / Ts) *
        Real.exp (-(2 * (ψ₁ * x + ψ₂) * τd / Na)) := by rfl
/-- Pointwise evaluation formula for `spadCondVarCore`. -/
@[simp, grind =] theorem spadCondVarCore_apply (ψ₁ ψ₂ Ts τd : ℝ) (Na : ℕ) (x : ℝ) :
    spadCondVarCore ψ₁ ψ₂ Ts τd Na x =
      (ψ₁ * x + ψ₂) * Ts * Real.exp (-((ψ₁ * x + ψ₂) * τd / Na)) -
        ((ψ₁ * x + ψ₂) ^ 2 * Ts * τd / Na) * (2 - τd / Ts) *
          Real.exp (-(2 * (ψ₁ * x + ψ₂) * τd / Na)) := by rfl
/-- Continuity of `spadCondVarCore`. -/
@[fun_prop] theorem continuous_spadCondVarCore (ψ₁ ψ₂ Ts τd : ℝ) (Na : ℕ) :
    Continuous (spadCondVarCore ψ₁ ψ₂ Ts τd Na) := by rw [spadCondVarCore_def]; fun_prop

/-- Clipped PQ-SPAD array conditional shot-noise variance. -/
@[nolint defsWithUnderscore]
def spadCondVar (ψ₁ ψ₂ κb κt : ℝ) (hκ : κb ≤ κt) (Ts τd : ℝ) (Na : ℕ) (x : ℝ) : ℝ :=
  spadCondVarCore ψ₁ ψ₂ Ts τd Na (ofdmClip κb κt hκ x)
/-- Function-level definitional formula for `spadCondVar`. -/
theorem spadCondVar_def (ψ₁ ψ₂ κb κt : ℝ) (hκ : κb ≤ κt) (Ts τd : ℝ) (Na : ℕ) :
    spadCondVar ψ₁ ψ₂ κb κt hκ Ts τd Na =
      fun x ↦ spadCondVarCore ψ₁ ψ₂ Ts τd Na (ofdmClip κb κt hκ x) := by rfl
/-- Pointwise evaluation formula for `spadCondVar`. -/
@[simp, grind =] theorem spadCondVar_apply (ψ₁ ψ₂ κb κt : ℝ) (hκ : κb ≤ κt) (Ts τd : ℝ)
    (Na : ℕ) (x : ℝ) : spadCondVar ψ₁ ψ₂ κb κt hκ Ts τd Na x =
      spadCondVarCore ψ₁ ψ₂ Ts τd Na (ofdmClip κb κt hκ x) := by rfl
/-- Continuity of `spadCondVar`. -/
@[fun_prop] theorem continuous_spadCondVar (ψ₁ ψ₂ κb κt : ℝ) (hκ : κb ≤ κt) (Ts τd : ℝ) (Na : ℕ) :
    Continuous (spadCondVar ψ₁ ψ₂ κb κt hκ Ts τd Na) := by
  rw [spadCondVar_def]
  exact (continuous_spadCondVarCore _ _ _ _ _).comp (by rw [ofdmClip_def]; fun_prop)

/-- Representation of `spadCondVar` as the `clippedLift` of `spadCondVarCore`. -/
theorem spadCondVar_eq_clippedLift (ψ₁ ψ₂ κb κt : ℝ) (hκ : κb ≤ κt) (Ts τd : ℝ) (Na : ℕ) :
    spadCondVar ψ₁ ψ₂ κb κt hκ Ts τd Na =
      ProbabilityTheory.clippedLift κb κt (spadCondVarCore ψ₁ ψ₂ Ts τd Na) := by
  ext x; rw [spadCondVar_apply, ProbabilityTheory.clippedLift_apply]
  split_ifs with h1 h2
  · rw [ofdmClip_of_le hκ h1]
  · rw [ofdmClip_of_ge hκ h2]
  · rw [ofdmClip_of_mem_Icc hκ ⟨(lt_of_not_ge h1).le, (lt_of_not_ge h2).le⟩]

/-- Connection between `spadCondVar` and `pqArraySpadVar ∘ incidentPhotonRate ∘ txOpticalSignal`. -/
theorem spadCondVar_eq_pqArraySpadVar (cs cn pMin pMax κb κt : ℝ) (hκ : κb ≤ κt)
    (Ts τd : ℝ) (Na : ℕ) (x : ℝ) :
    spadCondVar (spadCoeffPsi1 cs (txScale pMin pMax κb κt))
        (spadCoeffPsi2 cs (txBias pMin pMax κb κt) cn) κb κt hκ Ts τd Na x =
      pqArraySpadVar (incidentPhotonRate cs cn (txOpticalSignal pMin pMax κb κt hκ x))
        Ts τd Na := by
  rw [spadCondVar_apply, spadCondVarCore_apply, spadCoeffPsi1_def, spadCoeffPsi2_def,
    pqArraySpadVar_def, incidentPhotonRate_def, txOpticalSignal_apply]; ring_nf

/-- Square-integrability of `spadCondVar` under `N(0, 1)`. -/
theorem memLp_two_spadCondVar (ψ₁ ψ₂ κb κt : ℝ) (hκ : κb ≤ κt) (Ts τd : ℝ) (Na : ℕ) :
    MemLp (spadCondVar ψ₁ ψ₂ κb κt hκ Ts τd Na) 2 (gaussianReal 0 1) := by
  rw [spadCondVar_eq_clippedLift]
  exact ProbabilityTheory.memLp_two_clippedLift_gaussianReal hκ
    (continuous_spadCondVarCore ψ₁ ψ₂ Ts τd Na).continuousOn

/-- Integrability of `spadCondVar` under `N(0, 1)`. -/
theorem integrable_spadCondVar (ψ₁ ψ₂ κb κt : ℝ) (hκ : κb ≤ κt) (Ts τd : ℝ) (Na : ℕ) :
    Integrable (spadCondVar ψ₁ ψ₂ κb κt hκ Ts τd Na) (gaussianReal 0 1) :=
  (memLp_two_spadCondVar ψ₁ ψ₂ κb κt hκ Ts τd Na).integrable one_le_two

/-- First interior shot-noise integral $\mathcal{S}_1$. -/
@[nolint defsWithUnderscore]
def spadS1 (ψ₁ ψ₂ κb κt Ts τd : ℝ) (Na : ℕ) : ℝ :=
  ∫ x in κb..κt, (ψ₁ * x + ψ₂) * Ts * Real.exp (-((ψ₁ * x + ψ₂) * τd / Na)) * stdGaussPDF x
/-- Definitional formula for `spadS1`. -/
theorem spadS1_def (ψ₁ ψ₂ κb κt Ts τd : ℝ) (Na : ℕ) : spadS1 ψ₁ ψ₂ κb κt Ts τd Na =
    ∫ x in κb..κt,
      (ψ₁ * x + ψ₂) * Ts * Real.exp (-((ψ₁ * x + ψ₂) * τd / Na)) * stdGaussPDF x := by rfl

/-- Second interior shot-noise integral $\mathcal{S}_2$. -/
@[nolint defsWithUnderscore]
def spadS2 (ψ₁ ψ₂ κb κt Ts τd : ℝ) (Na : ℕ) : ℝ :=
  ∫ x in κb..κt, ((ψ₁ * x + ψ₂) ^ 2 * Ts * τd / Na) * (2 - τd / Ts) *
    Real.exp (-(2 * (ψ₁ * x + ψ₂) * τd / Na)) * stdGaussPDF x
/-- Definitional formula for `spadS2`. -/
theorem spadS2_def (ψ₁ ψ₂ κb κt Ts τd : ℝ) (Na : ℕ) : spadS2 ψ₁ ψ₂ κb κt Ts τd Na =
    ∫ x in κb..κt, ((ψ₁ * x + ψ₂) ^ 2 * Ts * τd / Na) * (2 - τd / Ts) *
      Real.exp (-(2 * (ψ₁ * x + ψ₂) * τd / Na)) * stdGaussPDF x := by rfl

/-- Total interior shot-noise integral $\mathcal{S}$. -/
@[nolint defsWithUnderscore]
def spadS (ψ₁ ψ₂ κb κt Ts τd : ℝ) (Na : ℕ) : ℝ :=
  ∫ x in κb..κt, spadCondVarCore ψ₁ ψ₂ Ts τd Na x * stdGaussPDF x
/-- Definitional formula for `spadS`. -/
theorem spadS_def (ψ₁ ψ₂ κb κt Ts τd : ℝ) (Na : ℕ) : spadS ψ₁ ψ₂ κb κt Ts τd Na =
    ∫ x in κb..κt, spadCondVarCore ψ₁ ψ₂ Ts τd Na x * stdGaussPDF x := by rfl

/-- Splitting $\mathcal{S} = \mathcal{S}_1 - \mathcal{S}_2$. -/
theorem spadS_eq_sub (ψ₁ ψ₂ κb κt Ts τd : ℝ) (Na : ℕ) :
    spadS ψ₁ ψ₂ κb κt Ts τd Na = spadS1 ψ₁ ψ₂ κb κt Ts τd Na - spadS2 ψ₁ ψ₂ κb κt Ts τd Na := by
  have hi : ∀ f : ℝ → ℝ, Continuous f →
      IntervalIntegrable (fun x ↦ f x * stdGaussPDF x) volume κb κt := fun f hf ↦ by
    simp_rw [stdGaussPDF_eq_exp]; exact (hf.mul (by fun_prop)).intervalIntegrable κb κt
  have hcongr : spadS ψ₁ ψ₂ κb κt Ts τd Na = ∫ x in κb..κt,
      ((ψ₁ * x + ψ₂) * Ts * Real.exp (-((ψ₁ * x + ψ₂) * τd / Na)) * stdGaussPDF x -
        ((ψ₁ * x + ψ₂) ^ 2 * Ts * τd / Na) * (2 - τd / Ts) *
          Real.exp (-(2 * (ψ₁ * x + ψ₂) * τd / Na)) * stdGaussPDF x) := by
    rw [spadS_def]
    exact intervalIntegral.integral_congr fun x _ ↦ by
      rw [spadCondVarCore_apply]; ring
  rw [hcongr, intervalIntegral.integral_sub (hi _ (by fun_prop)) (hi _ (by fun_prop)),
    spadS1_def, spadS2_def]

/-- Reduction of `spadS1` to `spadW2` and `gaussianQ`. -/
theorem spadS1_eq (ψ₁ ψ₂ κb κt Ts τd : ℝ) (Na : ℕ) : spadS1 ψ₁ ψ₂ κb κt Ts τd Na =
    (ψ₁ * Ts / Real.sqrt (2 * Real.pi)) * spadW2 ψ₁ ψ₂ κb κt τd Na +
      ψ₂ * Ts * Real.exp (-(ψ₂ * τd / Na) + ψ₁ ^ 2 * τd ^ 2 / (2 * Na ^ 2)) *
        (gaussianQ (κb + ψ₁ * τd / Na) - gaussianQ (κt + ψ₁ * τd / Na)) := by
  have hs := sqrt_two_pi_ne_zero
  have hm : spadS1 ψ₁ ψ₂ κb κt Ts τd Na = spadM ψ₁ ψ₂ κb κt Ts τd Na := by
    rw [spadS1_def,
      spadM_def]; exact intervalIntegral.integral_congr fun x _ ↦ by rw [spadDistortCore_apply]
  rw [hm, spadM_eq, spadM1_eq]
  have hexp : Real.exp (-(ψ₂ * τd / Na)) * Real.exp (ψ₁ ^ 2 * τd ^ 2 / (2 * (Na : ℝ) ^ 2)) =
      Real.exp (-(ψ₂ * τd / Na) + ψ₁ ^ 2 * τd ^ 2 / (2 * (Na : ℝ) ^ 2)) := (Real.exp_add _ _).symm
  rw [mul_assoc (Ts * ψ₂ / Real.sqrt (2 * Real.pi)),
    show Real.exp (-(ψ₂ * τd / Na)) *
        (Real.sqrt (2 * Real.pi) * Real.exp (ψ₁ ^ 2 * τd ^ 2 / (2 * (Na : ℝ) ^ 2)) *
          (gaussianQ (κb + ψ₁ * τd / Na) - gaussianQ (κt + ψ₁ * τd / Na))) =
      Real.sqrt (2 * Real.pi) *
        Real.exp (-(ψ₂ * τd / Na) + ψ₁ ^ 2 * τd ^ 2 / (2 * (Na : ℝ) ^ 2)) *
        (gaussianQ (κb + ψ₁ * τd / Na) - gaussianQ (κt + ψ₁ * τd / Na)) by
      rw [← hexp]; ring]
  field_simp [hs]

/-- Reduction of `spadS2` to `spadU`. -/
theorem spadS2_eq (ψ₁ ψ₂ κb κt : ℝ) {Ts : ℝ} (hTs : Ts ≠ 0) (τd : ℝ) {Na : ℕ} (hNa : Na ≠ 0) :
    spadS2 ψ₁ ψ₂ κb κt Ts τd Na =
      (2 - τd / Ts) * (τd / (Na * Ts)) * spadU ψ₁ ψ₂ κb κt Ts τd Na := by
  have hNaR : (Na : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNa
  rw [spadS2_def, spadU_def, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_; rw [spadDistortCore_apply, mul_pow, mul_pow,
    show Real.exp (-((ψ₁ * x + ψ₂) * τd / Na)) ^ 2 = Real.exp (-(2 * (ψ₁ * x + ψ₂) * τd / Na)) by
      rw [sq, ← Real.exp_add]; congr 1; ring]
  field_simp [hTs, hNaR]

/-- Closed-form frequency-domain shot-noise variance $\sigma_{W_{\mathrm{s}}}^2$. -/
@[nolint defsWithUnderscore]
def spadShotNoiseVarClosed (ψ₁ ψ₂ κb κt Ts τd : ℝ) (Na : ℕ) : ℝ :=
  spadCondVarCore ψ₁ ψ₂ Ts τd Na κb * gaussianQ (-κb) +
    spadCondVarCore ψ₁ ψ₂ Ts τd Na κt * gaussianQ κt +
    Ts * ψ₁ / Real.sqrt (2 * Real.pi) * Real.exp (-(ψ₂ * τd / Na)) *
      (Real.exp (-(1 / 2 * κb ^ 2) - ψ₁ * τd * κb / Na) -
        Real.exp (-(1 / 2 * κt ^ 2) - ψ₁ * τd * κt / Na)) +
    Ts * (τd * ψ₁ ^ 2 / Na - ψ₂) * Real.exp (-(ψ₂ * τd / Na) + ψ₁ ^ 2 * τd ^ 2 / (2 * Na ^ 2)) *
      (gaussianQ (κt + ψ₁ * τd / Na) - gaussianQ (κb + ψ₁ * τd / Na)) -
    (2 * Ts - τd) * τd / (Real.sqrt (2 * Real.pi) * Na) *
      Real.exp (-(2 * ψ₂ * τd / Na) + 2 * ψ₁ ^ 2 * τd ^ 2 / Na ^ 2) *
      ((ψ₁ ^ 2 * κb - 2 * ψ₁ ^ 3 * τd / Na + 2 * ψ₁ * ψ₂) *
          Real.exp (-(1 / 2) * (κb + 2 * ψ₁ * τd / Na) ^ 2) -
        (ψ₁ ^ 2 * κt - 2 * ψ₁ ^ 3 * τd / Na + 2 * ψ₁ * ψ₂) *
          Real.exp (-(1 / 2) * (κt + 2 * ψ₁ * τd / Na) ^ 2) +
        (Real.sqrt (2 * Real.pi) * ψ₁ ^ 2 +
          Real.sqrt (2 * Real.pi) * (2 * ψ₁ ^ 2 * τd / Na - ψ₂) ^ 2) *
          (gaussianQ (κb + 2 * ψ₁ * τd / Na) - gaussianQ (κt + 2 * ψ₁ * τd / Na)))
/-- Definitional formula for `spadShotNoiseVarClosed`. -/
theorem spadShotNoiseVarClosed_def (ψ₁ ψ₂ κb κt Ts τd : ℝ) (Na : ℕ) :
    spadShotNoiseVarClosed ψ₁ ψ₂ κb κt Ts τd Na =
      spadCondVarCore ψ₁ ψ₂ Ts τd Na κb * gaussianQ (-κb) +
        spadCondVarCore ψ₁ ψ₂ Ts τd Na κt * gaussianQ κt +
        Ts * ψ₁ / Real.sqrt (2 * Real.pi) * Real.exp (-(ψ₂ * τd / Na)) *
          (Real.exp (-(1 / 2 * κb ^ 2) - ψ₁ * τd * κb / Na) -
            Real.exp (-(1 / 2 * κt ^ 2) - ψ₁ * τd * κt / Na)) +
        Ts * (τd * ψ₁ ^ 2 / Na - ψ₂) *
          Real.exp (-(ψ₂ * τd / Na) + ψ₁ ^ 2 * τd ^ 2 / (2 * Na ^ 2)) *
          (gaussianQ (κt + ψ₁ * τd / Na) - gaussianQ (κb + ψ₁ * τd / Na)) -
        (2 * Ts - τd) * τd / (Real.sqrt (2 * Real.pi) * Na) *
          Real.exp (-(2 * ψ₂ * τd / Na) + 2 * ψ₁ ^ 2 * τd ^ 2 / Na ^ 2) *
          ((ψ₁ ^ 2 * κb - 2 * ψ₁ ^ 3 * τd / Na + 2 * ψ₁ * ψ₂) *
              Real.exp (-(1 / 2) * (κb + 2 * ψ₁ * τd / Na) ^ 2) -
            (ψ₁ ^ 2 * κt - 2 * ψ₁ ^ 3 * τd / Na + 2 * ψ₁ * ψ₂) *
              Real.exp (-(1 / 2) * (κt + 2 * ψ₁ * τd / Na) ^ 2) +
            (Real.sqrt (2 * Real.pi) * ψ₁ ^ 2 +
              Real.sqrt (2 * Real.pi) * (2 * ψ₁ ^ 2 * τd / Na - ψ₂) ^ 2) *
              (gaussianQ (κb + 2 * ψ₁ * τd / Na) - gaussianQ (κt + 2 * ψ₁ * τd / Na))) := by rfl

/-- Boundary plus interior decomposition of $\mathbb{E}[\sigma_{\mathrm{a}}^2(\mathrm{clip}(x))]$.
-/
theorem integral_spadCondVar_eq_add_spadS (ψ₁ ψ₂ : ℝ) {κb κt : ℝ} (hκ : κb ≤ κt)
    (Ts τd : ℝ) (Na : ℕ) : ∫ x, spadCondVar ψ₁ ψ₂ κb κt hκ Ts τd Na x ∂(gaussianReal 0 1) =
    spadCondVarCore ψ₁ ψ₂ Ts τd Na κb * gaussianQ (-κb) +
      spadCondVarCore ψ₁ ψ₂ Ts τd Na κt * gaussianQ κt + spadS ψ₁ ψ₂ κb κt Ts τd Na := by
  rw [spadCondVar_eq_clippedLift, ProbabilityTheory.integral_clippedLift_gaussianReal hκ
    (continuous_spadCondVarCore ψ₁ ψ₂ Ts τd Na).continuousOn, spadS_def]

/-- Closed-form frequency-domain shot-noise variance under $x \sim N(0, 1)$ (Proposition 4). -/
theorem integral_spadCondVar_eq_spadShotNoiseVarClosed (ψ₁ ψ₂ : ℝ) {κb κt : ℝ} (hκ : κb ≤ κt)
    {Ts : ℝ} (hTs : Ts ≠ 0) (τd : ℝ) {Na : ℕ} (hNa : 0 < Na) :
    ∫ x, spadCondVar ψ₁ ψ₂ κb κt hκ Ts τd Na x ∂(gaussianReal 0 1) =
      spadShotNoiseVarClosed ψ₁ ψ₂ κb κt Ts τd Na := by
  have hs := sqrt_two_pi_ne_zero; have hNaR : (Na : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNa.ne'
  rw [integral_spadCondVar_eq_add_spadS, spadS_eq_sub, spadS1_eq, spadW2_eq,
    spadS2_eq _ _ _ _ hTs _ hNa.ne', spadU_eq, spadU1_eq, spadU2_eq, spadU3_eq,
    spadShotNoiseVarClosed_def]
  have hsplit (κ : ℝ) : Real.exp (-(κ ^ 2 / 2) - τd / Na * (ψ₁ * κ + ψ₂)) =
      Real.exp (-(ψ₂ * τd / Na)) * Real.exp (-(1 / 2 * κ ^ 2) - ψ₁ * τd * κ / Na) := by
    rw [← Real.exp_add]; congr 1; ring
  have hexp : Real.exp (-(ψ₂ * τd / Na)) * Real.exp (ψ₁ ^ 2 * τd ^ 2 / (2 * (Na : ℝ) ^ 2)) =
      Real.exp (-(ψ₂ * τd / Na) + ψ₁ ^ 2 * τd ^ 2 / (2 * (Na : ℝ) ^ 2)) :=
    (Real.exp_add _ _).symm
  rw [hsplit κb, hsplit κt,
    show -(1 / 2) * (κb + 2 * ψ₁ * τd / Na) ^ 2 = -(κb + 2 * ψ₁ * τd / Na) ^ 2 / 2 by ring,
    show -(1 / 2) * (κt + 2 * ψ₁ * τd / Na) ^ 2 = -(κt + 2 * ψ₁ * τd / Na) ^ 2 / 2 by ring,
    ← hexp]
  set E₁ := Real.exp (-(ψ₂ * τd / Na))
  set E₂ := Real.exp (ψ₁ ^ 2 * τd ^ 2 / (2 * (Na : ℝ) ^ 2))
  set Esh := Real.exp (-(2 * ψ₂ * τd / Na) + 2 * ψ₁ ^ 2 * τd ^ 2 / (Na : ℝ) ^ 2)
  set Q₁ := gaussianQ (κb + ψ₁ * τd / Na) - gaussianQ (κt + ψ₁ * τd / Na)
  have hQ₁ : gaussianQ (κt + ψ₁ * τd / Na) - gaussianQ (κb + ψ₁ * τd / Na) = -Q₁ := by
    dsimp [Q₁]; ring
  set Q₂ := gaussianQ (κb + 2 * ψ₁ * τd / Na) - gaussianQ (κt + 2 * ψ₁ * τd / Na)
  rw [hQ₁]
  field_simp [hs, hTs, hNaR]
  ring

/-- Ideal linear receiver ($\tau_{\mathrm{d}} = 0$) frequency-domain shot-noise variance. -/
@[nolint defsWithUnderscore]
def spadShotNoiseVarIdeal (ψ₁ ψ₂ κb κt Ts : ℝ) : ℝ :=
  (ψ₁ * κb + ψ₂) * Ts - ψ₁ * κb * gaussianQ κb * Ts + ψ₁ * κt * gaussianQ κt * Ts +
    ψ₁ * Ts * stdGaussPDF κb - ψ₁ * Ts * stdGaussPDF κt
/-- Definitional formula for `spadShotNoiseVarIdeal`. -/
theorem spadShotNoiseVarIdeal_def (ψ₁ ψ₂ κb κt Ts : ℝ) : spadShotNoiseVarIdeal ψ₁ ψ₂ κb κt Ts =
    (ψ₁ * κb + ψ₂) * Ts - ψ₁ * κb * gaussianQ κb * Ts + ψ₁ * κt * gaussianQ κt * Ts +
      ψ₁ * Ts * stdGaussPDF κb - ψ₁ * Ts * stdGaussPDF κt := by rfl

/-- Specialization of `spadShotNoiseVarClosed` to zero dead time ($\tau_{\mathrm{d}} = 0$). -/
theorem spadShotNoiseVarClosed_ideal (ψ₁ ψ₂ κb κt Ts : ℝ) (Na : ℕ) :
    spadShotNoiseVarClosed ψ₁ ψ₂ κb κt Ts 0 Na = spadShotNoiseVarIdeal ψ₁ ψ₂ κb κt Ts := by
  have hs := sqrt_two_pi_ne_zero
  have hQb : gaussianQ (-κb) = 1 - gaussianQ κb := by
    have h := gaussianQ_add_gaussianQ_neg κb; linarith
  rw [spadShotNoiseVarClosed_def, spadCondVarCore_apply, spadCondVarCore_apply,
    spadShotNoiseVarIdeal_def, stdGaussPDF_eq_exp κb, stdGaussPDF_eq_exp κt, hQb]
  simp only [mul_zero, zero_div, neg_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, add_zero, Real.exp_zero, mul_one, sub_zero, zero_mul]
  rw [show -(1 / 2 * κb ^ 2) = -κb ^ 2 / 2 by ring,
    show -(1 / 2 * κt ^ 2) = -κt ^ 2 / 2 by ring]
  field_simp [hs]; ring

private lemma spadCondVar_nonneg {ψ₁ ψ₂ κb κt Ts τd : ℝ} {Na : ℕ}
    (hκ : κb ≤ κt) (hb : 0 ≤ ψ₁ * κb + ψ₂) (ht : 0 ≤ ψ₁ * κt + ψ₂)
    (hτ0 : 0 ≤ τd) (hτTs : τd ≤ Ts) (hTs : 0 < Ts) (hNa : 0 < Na) (x : ℝ) :
    0 ≤ spadCondVar ψ₁ ψ₂ κb κt hκ Ts τd Na x := by
  have hmem := (Set.projIcc κb κt hκ x).property
  have hlam : 0 ≤ ψ₁ * ofdmClip κb κt hκ x + ψ₂ := by
    rw [ofdmClip_apply]; by_cases hψ : 0 ≤ ψ₁
    · exact hb.trans (by nlinarith [hmem.1])
    · exact ht.trans (by nlinarith [hmem.2])
  rw [show spadCondVar ψ₁ ψ₂ κb κt hκ Ts τd Na x =
      pqArraySpadVar (ψ₁ * ofdmClip κb κt hκ x + ψ₂) Ts τd Na by
    rw [spadCondVar_apply, spadCondVarCore_apply, pqArraySpadVar_def]; ring]
  exact pqArraySpadVar_nonneg hlam hτ0 hτTs hTs hNa

/-- Nonnegativity of `spadShotNoiseVarClosed` in the PQ-SPAD operating regime. -/
theorem spadShotNoiseVarClosed_nonneg {ψ₁ ψ₂ κb κt Ts τd : ℝ} {Na : ℕ}
    (hκ : κb ≤ κt) (hb : 0 ≤ ψ₁ * κb + ψ₂) (ht : 0 ≤ ψ₁ * κt + ψ₂)
    (hτ0 : 0 ≤ τd) (hτTs : τd ≤ Ts) (hTs : 0 < Ts) (hNa : 0 < Na) :
    0 ≤ spadShotNoiseVarClosed ψ₁ ψ₂ κb κt Ts τd Na := by
  rw [← integral_spadCondVar_eq_spadShotNoiseVarClosed ψ₁ ψ₂ hκ hTs.ne' τd hNa]
  exact integral_nonneg (spadCondVar_nonneg hκ hb ht hτ0 hτTs hTs hNa)

/-- Strict positivity of `spadShotNoiseVarClosed` for non-degenerate clipping and $\psi_1 \neq 0$.
-/
theorem spadShotNoiseVarClosed_pos {ψ₁ ψ₂ κb κt Ts τd : ℝ} {Na : ℕ}
    (hκ : κb < κt) (hψ₁ : ψ₁ ≠ 0) (hb : 0 ≤ ψ₁ * κb + ψ₂) (ht : 0 ≤ ψ₁ * κt + ψ₂)
    (hτ0 : 0 ≤ τd) (hτTs : τd ≤ Ts) (hTs : 0 < Ts) (hNa : 0 < Na) :
    0 < spadShotNoiseVarClosed ψ₁ ψ₂ κb κt Ts τd Na := by
  rw [← integral_spadCondVar_eq_spadShotNoiseVarClosed ψ₁ ψ₂ hκ.le hTs.ne' τd hNa]
  have : (gaussianReal 0 1).IsOpenPosMeasure :=
    (gaussianReal_absolutelyContinuous' (μ := 0) (v := 1) one_ne_zero).isOpenPosMeasure
  rw [MeasureTheory.integral_pos_iff_support_of_nonneg
    (spadCondVar_nonneg hκ.le hb ht hτ0 hτTs hTs hNa)
    (integrable_spadCondVar ψ₁ ψ₂ κb κt hκ.le Ts τd Na)]
  let x₀ := (κb + κt) / 2
  have hx₀ : x₀ ∈ Set.Ioo κb κt := ⟨by dsimp [x₀]; linarith, by dsimp [x₀]; linarith⟩
  have hlam₀ : 0 < ψ₁ * x₀ + ψ₂ := by
    rcases lt_or_gt_of_ne hψ₁ with hneg | hpos
    · have : ψ₁ * x₀ + ψ₂ > ψ₁ * κt + ψ₂ := by dsimp [x₀]; nlinarith
      linarith
    · have : ψ₁ * x₀ + ψ₂ > ψ₁ * κb + ψ₂ := by dsimp [x₀]; nlinarith
      linarith
  let u := (ψ₁ * x₀ + ψ₂) * τd / Na
  have hu_nn : 0 ≤ u := by positivity
  have hu_le : u ≤ Real.exp (u - 1) := by linarith [Real.add_one_le_exp (u - 1)]
  have hmul_le : u * Real.exp (-u) ≤ Real.exp (-1) :=
    (mul_le_mul_of_nonneg_right hu_le (Real.exp_pos _).le).trans_eq
      (by rw [← Real.exp_add]; congr 1; ring)
  have h2_div_e : 2 * Real.exp (-1) < 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos 1)]; linarith [Real.exp_one_gt_d9]
  have h2_le : 2 - τd / Ts ≤ 2 := by linarith [div_nonneg hτ0 hTs.le]
  have h2_nn : 0 ≤ 2 - τd / Ts := by linarith [(div_le_one hTs).mpr hτTs]
  have hfactor : u * Real.exp (-u) * (2 - τd / Ts) ≤ 2 * Real.exp (-1) :=
    (mul_le_mul hmul_le h2_le h2_nn (Real.exp_pos (-1)).le).trans_eq (by ring)
  have hbracket : 0 < 1 - u * Real.exp (-u) * (2 - τd / Ts) := by linarith
  have hexp2 : Real.exp (-(2 * (ψ₁ * x₀ + ψ₂) * τd / Na)) = Real.exp (-u) * Real.exp (-u) := by
    rw [← Real.exp_add]; congr 1; dsimp [u]; ring
  have hf_pos : 0 < spadCondVar ψ₁ ψ₂ κb κt hκ.le Ts τd Na x₀ := by
    rw [spadCondVar_apply, ofdmClip_of_mem_Icc hκ.le (Set.Ioo_subset_Icc_self hx₀),
      show spadCondVarCore ψ₁ ψ₂ Ts τd Na x₀ = (ψ₁ * x₀ + ψ₂) * Ts * Real.exp (-u) *
        (1 - u * Real.exp (-u) * (2 - τd / Ts)) by
      rw [spadCondVarCore_apply, hexp2]; dsimp [u]; ring]
    positivity
  exact (continuous_spadCondVar ψ₁ ψ₂ κb κt hκ.le Ts τd Na).isOpen_support.measure_pos
    (gaussianReal 0 1) ⟨x₀, hf_pos.ne'⟩

/-- Key ideal-receiver ($\tau_{\mathrm{d}} = 0$) moment and noise-variance bounds at any symmetric
clipping threshold $\kappa \in (0, 1/2]$: lower bound on squared Bussgang gain $\alpha^2$, exact
shot-noise variance identity $\sigma_{W_{\mathrm{s}}}^2 = \sigma_{\mathrm{s}}^2$, and
linear-in-$\kappa$ upper bound on $\sigma_{w_{\mathrm{d}}}^2 + \alpha^2$. -/
theorem idealSymmClipping_moments_bound {cs cn pMin pMax Ts κ : ℝ} {Na : ℕ}
    (hNa : 0 < Na) (hTs : 0 < Ts) (hp : pMin < pMax) (hcs : 0 < cs)
    (hκ : 0 < κ) (hκ_half : κ ≤ 1 / 2) :
    let Δ := cs * (pMax - pMin) * Ts
    let σs2 := (cs * ((pMin + pMax) / 2) + cn) * Ts
    let ψ₁ := spadCoeffPsi1 cs (txScale pMin pMax (-κ) κ)
    let ψ₂ := spadCoeffPsi2 cs (txBias pMin pMax (-κ) κ) cn
    let α₀ := Δ / Real.sqrt (2 * Real.pi)
    α₀ ^ 2 * (1 - κ ^ 2 / 3) ≤ spadGainClosed ψ₁ ψ₂ (-κ) κ Ts 0 Na ^ 2 ∧
      spadShotNoiseVarClosed ψ₁ ψ₂ (-κ) κ Ts 0 Na = σs2 ∧
      spadDistortNoiseVar ψ₁ ψ₂ (-κ) κ Ts 0 Na + spadGainClosed ψ₁ ψ₂ (-κ) κ Ts 0 Na ^ 2 ≤
        Δ ^ 2 / 4 * (1 - 7 / 12 * (Real.sqrt (2 * Real.pi))⁻¹ * κ) := by
  intro Δ σs2 ψ₁ ψ₂ α₀
  have hΔ : 0 < Δ := mul_pos (mul_pos hcs (sub_pos.mpr hp)) hTs
  have hα₀ : 0 < α₀ := by dsimp [α₀]; positivity
  have hψ₁_eq : ψ₁ * Ts = Δ / (2 * κ) := by
    dsimp [ψ₁, Δ]; rw [spadCoeffPsi1_def, txScale_symm]; ring
  have hψ₂_eq : ψ₂ * Ts = σs2 := by
    dsimp [ψ₂, σs2]; rw [spadCoeffPsi2_def, txBias_symm pMin pMax hκ.ne']; ring
  have hκle : -κ ≤ κ := by linarith
  have hα_sq_lb : α₀ ^ 2 * (1 - κ ^ 2 / 3) ≤ spadGainClosed ψ₁ ψ₂ (-κ) κ Ts 0 Na ^ 2 := by
    have hα_lb : α₀ * (1 - κ ^ 2 / 6) ≤ spadGainClosed ψ₁ ψ₂ (-κ) κ Ts 0 Na := by
      rw [spadGainClosed_ideal, spadGainIdeal_def, hψ₁_eq]
      have hmul := mul_le_mul_of_nonneg_left (gaussianQ_symm_diff_ge hκ)
        (div_nonneg hΔ.le (by positivity : 0 ≤ 2 * κ))
      refine le_trans ?_ hmul
      dsimp [α₀]; field_simp [hκ.ne']; ring_nf; rfl
    have hpoly : α₀ ^ 2 * (1 - κ ^ 2 / 3) ≤ (α₀ * (1 - κ ^ 2 / 6)) ^ 2 := by
      have : (α₀ * (1 - κ ^ 2 / 6)) ^ 2 - α₀ ^ 2 * (1 - κ ^ 2 / 3) = α₀ ^ 2 * κ ^ 4 / 36 := by ring
      linarith [show 0 ≤ α₀ ^ 2 * κ ^ 4 / 36 by positivity]
    exact hpoly.trans (pow_le_pow_left₀ (mul_nonneg hα₀.le (by nlinarith)) hα_lb 2)
  have hshot_eq : spadShotNoiseVarClosed ψ₁ ψ₂ (-κ) κ Ts 0 Na = σs2 := by
    rw [spadShotNoiseVarClosed_ideal, spadShotNoiseVarIdeal_def]
    have hpdf : stdGaussPDF (-κ) = stdGaussPDF κ := by rw [stdGaussPDF_eq, stdGaussPDF_eq]; ring_nf
    rw [hpdf, ← hψ₂_eq]
    linear_combination ψ₁ * Ts * κ * gaussianQ_add_gaussianQ_neg κ
  have hmean_eq : spadMeanClosed ψ₁ ψ₂ (-κ) κ Ts 0 Na = σs2 := by
    rw [← integral_spadDistort_eq_spadMeanClosed ψ₁ ψ₂ hκle Ts 0 hNa]
    have hfun : spadDistort ψ₁ ψ₂ (-κ) κ hκle Ts 0 Na =
        fun x ↦ cs * Ts * txOpticalSignal pMin pMax (-κ) κ hκle x + cn * Ts := by
      ext x
      rw [spadDistort_eq_pqArraySpadMean, pqArraySpadMean_ideal, incidentPhotonRate_def]; ring
    have htx_int : Integrable (txOpticalSignal pMin pMax (-κ) κ hκle) (gaussianReal 0 1) := by
      refine (MemLp.of_bound ?_ (max |pMin| |pMax|) (.of_forall fun x ↦ ?_)).integrable
        one_le_two
      · simp_rw [txOpticalSignal_def, ofdmClip_def]; fun_prop
      · have hmem := txOpticalSignal_mem_Icc hp.le (by linarith : -κ < κ) x
        rw [Real.norm_eq_abs]; exact abs_le_max_abs_abs hmem.1 hmem.2
    rw [hfun, integral_add (htx_int.const_mul _) (integrable_const _), integral_const_mul,
      integral_txOpticalSignal_gaussianReal pMin pMax (by linarith : -κ < κ),
      avgTxOpticalPower_symm pMin pMax hκ.ne', integral_const, probReal_univ, smul_eq_mul, one_mul]
    dsimp [σs2]; ring
  have hwd_ub : spadDistortNoiseVar ψ₁ ψ₂ (-κ) κ Ts 0 Na +
      spadGainClosed ψ₁ ψ₂ (-κ) κ Ts 0 Na ^ 2 ≤
      Δ ^ 2 / 4 * (1 - 7 / 12 * (Real.sqrt (2 * Real.pi))⁻¹ * κ) := by
    have hvar_eq : spadDistortNoiseVar ψ₁ ψ₂ (-κ) κ Ts 0 Na +
        spadGainClosed ψ₁ ψ₂ (-κ) κ Ts 0 Na ^ 2 =
        ∫ x, (spadDistort ψ₁ ψ₂ (-κ) κ hκle Ts 0 Na x - σs2) ^ 2 ∂(gaussianReal 0 1) := by
      have hsq : ∀ x, (spadDistort ψ₁ ψ₂ (-κ) κ hκle Ts 0 Na x - σs2) ^ 2 =
          spadDistort ψ₁ ψ₂ (-κ) κ hκle Ts 0 Na x ^ 2 -
            2 * σs2 * spadDistort ψ₁ ψ₂ (-κ) κ hκle Ts 0 Na x + σs2 ^ 2 := fun x ↦ by ring
      simp_rw [hsq]
      have hint2 := integrable_sq_spadDistort ψ₁ ψ₂ (-κ) κ hκle Ts 0 Na
      have hint1 := integrable_spadDistort ψ₁ ψ₂ (-κ) κ hκle Ts 0 Na
      rw [integral_add (f := fun x ↦ spadDistort ψ₁ ψ₂ (-κ) κ hκle Ts 0 Na x ^ 2 -
            2 * σs2 * spadDistort ψ₁ ψ₂ (-κ) κ hκle Ts 0 Na x)
          (hint2.sub (hint1.const_mul _)) (integrable_const _),
        integral_sub hint2 (hint1.const_mul _), integral_const_mul,
        integral_spadDistort_sq_eq_spadSecondMomentClosed ψ₁ ψ₂ hκle Ts 0 hNa,
        integral_spadDistort_eq_spadMeanClosed ψ₁ ψ₂ hκle Ts 0 hNa,
        integral_const, probReal_univ, smul_eq_mul, one_mul, spadDistortNoiseVar_def, hmean_eq]
      ring
    have hclip_eq : ∀ x, (spadDistort ψ₁ ψ₂ (-κ) κ hκle Ts 0 Na x - σs2) ^ 2 =
        (Δ ^ 2 / 4) * (ofdmClip (-κ) κ hκle x / κ) ^ 2 := fun x ↦ by
      rw [spadDistort_apply, spadDistortCore_apply]
      simp only [mul_zero, zero_div, neg_zero, Real.exp_zero, mul_one]
      have hlin : (ψ₁ * ofdmClip (-κ) κ hκle x + ψ₂) * Ts - σs2 =
          (Δ / 2) * (ofdmClip (-κ) κ hκle x / κ) := by
        calc (ψ₁ * ofdmClip (-κ) κ hκle x + ψ₂) * Ts - σs2
            = ψ₁ * Ts * ofdmClip (-κ) κ hκle x + ψ₂ * Ts - σs2 := by ring
          _ = (Δ / 2) * (ofdmClip (-κ) κ hκle x / κ) := by rw [hψ₁_eq, hψ₂_eq]; ring
      rw [hlin]; ring
    simp_rw [hclip_eq, integral_const_mul] at hvar_eq
    rw [hvar_eq]
    exact mul_le_mul_of_nonneg_left (integral_ofdmClip_div_sq_le hκ hκ_half) (by positivity)
  exact ⟨hα_sq_lb, hshot_eq, hwd_ub⟩

end FrequencyDomainAndProposition4

end Papers.arxiv_2206_02062
