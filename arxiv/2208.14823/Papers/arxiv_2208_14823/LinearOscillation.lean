module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mathew Zuparic, Sergiy Shelyag, Maia Angelova, Ye Zhu, and Alexander Kalloniatis,
"Modelling host population support for combat adversaries", arXiv:2208.14823 (v1),
https://arxiv.org/abs/2208.14823. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.Analysis.ODE.DampedOscillation
public import PaperLib.Analysis.ODE.LinearScalar
public import Papers.arxiv_2208_14823.ContributorReduction

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Linearised Oscillation Theory for the Contributing Host-Support Model

Formalization of the linearised second-order ODE
(`Papers.arxiv_2208_14823.IsLinearisedAlphaSol`, defined in
`Papers.arxiv_2208_14823.ContributorReduction`) for the integrated deviation variable `α` in the
symmetric contributing host-population combat model, its characteristic discriminant and
oscillation criterion, exact three-regime general solution and initial-value problem, oscillation
period, approximate oscillation count over `Papers.arxiv_2208_14823.oscTimescale`, comparative
statics, and benchmark evaluation.

## Main declarations

* Affine particular solution & homogeneous reduction:
  `Papers.arxiv_2208_14823.iteratedDeriv_two_zero_of_isLinearisedAlphaSol`,
  `Papers.arxiv_2208_14823.linearParticularSlope`,
  `Papers.arxiv_2208_14823.linearParticularIntercept`,
  `Papers.arxiv_2208_14823.linearParticularSol`,
  `Papers.arxiv_2208_14823.isLinearisedAlphaSol_linearParticularSol`,
  `Papers.arxiv_2208_14823.isLinearisedAlphaSolOn_linearParticularSol`,
  `Papers.arxiv_2208_14823.isLinearisedAlphaSol_iff_sub_particular`.
* Discriminant, oscillation criterion, angular frequency, and period:
  `Papers.arxiv_2208_14823.linearDiscriminant`,
  `Papers.arxiv_2208_14823.linearDiscriminant_eq_dampedDiscriminant`,
  `Papers.arxiv_2208_14823.linearDiscriminant_neg_iff`,
  `Papers.arxiv_2208_14823.linearDiscriminant_neg_iff_of_quarter_le`,
  `Papers.arxiv_2208_14823.exists_pos_overdamped_of_lt_quarter`,
  `Papers.arxiv_2208_14823.linearOscFreq`, `Papers.arxiv_2208_14823.linearOscPeriod`,
  `Papers.arxiv_2208_14823.linearOscPeriod_eq`,
  `Papers.arxiv_2208_14823.linearOscFreq_eq_dampedComplexRootPlus_im`,
  `Papers.arxiv_2208_14823.kTB_add_kCR_mul_Gamma0_pos_of_discriminant_neg`.
* Three-regime general solutions, zero-crossing spacing, and exact IVP:
  `Papers.arxiv_2208_14823.isLinearisedAlphaHomSol_underdamped_iff`,
  `Papers.arxiv_2208_14823.isLinearisedAlphaSol_underdamped_iff`,
  `Papers.arxiv_2208_14823.isLinearisedAlphaHomSol_critical_iff`,
  `Papers.arxiv_2208_14823.isLinearisedAlphaSol_critical_iff`,
  `Papers.arxiv_2208_14823.isLinearisedAlphaHomSol_overdamped_iff`,
  `Papers.arxiv_2208_14823.isLinearisedAlphaSol_overdamped_iff`,
  `Papers.arxiv_2208_14823.overdamped_roots_neg`,
  `Papers.arxiv_2208_14823.oscillatoryFactor_periodic`,
  `Papers.arxiv_2208_14823.homSol_halfPeriod_scaling`,
  `Papers.arxiv_2208_14823.exists_zero_of_underdamped_homSol`,
  `Papers.arxiv_2208_14823.nonoscillatory_at_most_one_zero_of_discriminant_nonneg`,
  `Papers.arxiv_2208_14823.linearAlphaIVPSol`,
  `Papers.arxiv_2208_14823.isLinearisedAlphaSol_ivp_underdamped_iff`,
  `Papers.arxiv_2208_14823.deriv_linearAlphaIVPSol_sub_slope_homSol`,
  `Papers.arxiv_2208_14823.exists_deriv_linearAlphaIVPSol_eq_slope_of_underdamped`,
  `Papers.arxiv_2208_14823.counterexample_oneSided_oscillation_bound`,
  `Papers.arxiv_2208_14823.not_oneSided_oscillation_bound`,
  `Papers.arxiv_2208_14823.counterexample_forced_ivp_overdamped`.
* Approximate oscillation count, comparative statics, and benchmark:
  `Papers.arxiv_2208_14823.linearOscCount`,
  `Papers.arxiv_2208_14823.linearOscCount_eq_timescale_div_period`,
  `Papers.arxiv_2208_14823.linearOscCount_symm_kTB`,
  `Papers.arxiv_2208_14823.strictAntiOn_linearOscCount_kTB_ge_one`,
  `Papers.arxiv_2208_14823.strictMonoOn_linearOscCount_kTB_le_one`,
  `Papers.arxiv_2208_14823.linearOscCount_le_at_one`,
  `Papers.arxiv_2208_14823.hasDerivAt_linearOscCount_kCR`,
  `Papers.arxiv_2208_14823.strictAntiOn_linearOscCount_kCR`,
  `Papers.arxiv_2208_14823.strictMonoOn_linearOscCount_kCR_of_gt`,
  `Papers.arxiv_2208_14823.tendsto_linearOscCount_kCR_atTop`,
  `Papers.arxiv_2208_14823.benchmark_figure_linear_oscillation`.

## Source correspondence

`pre_review_version.tex`, Section
(arXiv:2208.14823v1):
- : particular affine solution `linearParticularSol` of `IsLinearisedAlphaSol`,
  three-regime general solutions, and exact IVP `linearAlphaIVPSol`.
- : negative-discriminant oscillation criterion `linearDiscriminant_neg_iff`,
  sufficient-regime specialization `linearDiscriminant_neg_iff_of_quarter_le`, and positive
  counterexample `counterexample_oneSided_oscillation_bound`.
- : angular frequency `linearOscFreq`, period `linearOscPeriod`, and
  exact period formula `linearOscPeriod_eq`.
- , : approximate oscillation count `linearOscCount`,
  exact ratio `oscTimescale / linearOscPeriod` (`linearOscCount_eq_timescale_div_period`),
  comparative statics in `kTB` and `kCR` (including reflection symmetry about `kTB = 1` and strict
  monotonicity on `[1 - 2 * √(kCR * Γ₀), 1]` and `[1, 1 + 2 * √(kCR * Γ₀)]`), and benchmark
  evaluation at  /  parameters
  (`g₀ = 3, Γ₀ = 20, kTB = 1, kCR = 1`).

## Formalization notes

In `pre_review_version.tex` (arXiv:2208.14823v1),  writes the negative
discriminant condition `(kTB - 1) ^ 2 - 4 * kCR * Γ₀ < 0` as the one-sided upper bound
`kTB < 1 + 2 * √(kCR * Γ₀)`. For `0 ≤ kCR * Γ₀`, the exact equivalence is the two-sided interval
`1 - 2 * √(kCR * Γ₀) < kTB ∧ kTB < 1 + 2 * √(kCR * Γ₀)` (`linearDiscriminant_neg_iff`). The lower
bound is automatically satisfied by every `kTB > 0` whenever `1 / 4 ≤ kCR * Γ₀`
(`linearDiscriminant_neg_iff_of_quarter_le`), which holds across the illustrated parameter range
with `Γ₀ = 20`, whereas on `0 < kCR * Γ₀ < 1 / 4` there is a nonempty interval of positive `kTB`
satisfying `kTB < 1 + 2 * √(kCR * Γ₀)` with `0 < linearDiscriminant kTB kCR Γ₀`
(`exists_pos_overdamped_of_lt_quarter`, `counterexample_oneSided_oscillation_bound`,
`not_oneSided_oscillation_bound`, and the forced overdamped IVP witness
`counterexample_forced_ivp_overdamped`).

For the Eq. (, Eq. (30)) comparative statics in `kCR`, the derivative sign
splits at `2 * kCR * Γ₀ = (kTB - 1) ^ 2`: `linearOscCount` is strictly decreasing in `kCR` on
`(kTB - 1) ^ 2 ≤ 2 * kCR * Γ₀` (`strictAntiOn_linearOscCount_kCR`, covering all `kCR > 0` when
`kTB = 1`) and strictly increasing in `kCR` on `2 * kCR * Γ₀ < (kTB - 1) ^ 2 < 4 * kCR * Γ₀`
(`strictMonoOn_linearOscCount_kCR_of_gt`).
-/

@[expose] public section

noncomputable section

open Filter Set Topology

namespace Papers.arxiv_2208_14823

/-! ### 1. Affine Particular Solution and Homogeneous Reduction -/

section LinearisedODE

/-- Any solution of the linearised ODE with `α(0) = 0` and `α'(0) = 0` automatically has initial
second derivative `α''(0) = kTB * g₀ - kCR`. -/
theorem iteratedDeriv_two_zero_of_isLinearisedAlphaSol {kTB kCR g₀ Γ₀ : ℝ} {α : ℝ → ℝ}
    (hα : IsLinearisedAlphaSol kTB kCR g₀ Γ₀ α) (h0 : α 0 = 0) (hd0 : deriv α 0 = 0) :
    iteratedDeriv 2 α 0 = kTB * g₀ - kCR := by
  have heq := ((isLinearisedAlphaSol_iff kTB kCR g₀ Γ₀ α).mp hα).2 0
  rw [h0, hd0] at heq; linarith

/-- Slope `A = -(kTB * kCR) / (kTB + kCR * Γ₀)` of the affine particular solution of the
linearised ODE. -/
def linearParticularSlope (kTB kCR Γ₀ : ℝ) : ℝ := -(kTB * kCR) / (kTB + kCR * Γ₀)
theorem linearParticularSlope_def :
    linearParticularSlope = fun kTB kCR Γ₀ : ℝ ↦ -(kTB * kCR) / (kTB + kCR * Γ₀) := rfl
@[simp, grind =] theorem linearParticularSlope_apply (kTB kCR Γ₀ : ℝ) :
    linearParticularSlope kTB kCR Γ₀ = -(kTB * kCR) / (kTB + kCR * Γ₀) := rfl

/-- Intercept `B = (kTB * g₀ - kCR - (kTB + 1) * A) / (kTB + kCR * Γ₀)` of the affine particular
solution of the linearised ODE. -/
def linearParticularIntercept (kTB kCR g₀ Γ₀ : ℝ) : ℝ :=
  (kTB * g₀ - kCR - (kTB + 1) * linearParticularSlope kTB kCR Γ₀) / (kTB + kCR * Γ₀)
theorem linearParticularIntercept_def :
    linearParticularIntercept = fun kTB kCR g₀ Γ₀ : ℝ ↦
      (kTB * g₀ - kCR - (kTB + 1) * linearParticularSlope kTB kCR Γ₀) / (kTB + kCR * Γ₀) := rfl
@[simp, grind =] theorem linearParticularIntercept_apply (kTB kCR g₀ Γ₀ : ℝ) :
    linearParticularIntercept kTB kCR g₀ Γ₀ =
      (kTB * g₀ - kCR - (kTB + 1) * linearParticularSlope kTB kCR Γ₀) / (kTB + kCR * Γ₀) := rfl

/-- Explicit affine particular solution `t ↦ A * t + B` of the forced linearised ODE when
`kTB + kCR * Γ₀ ≠ 0`. -/
def linearParticularSol (kTB kCR g₀ Γ₀ t : ℝ) : ℝ :=
  linearParticularSlope kTB kCR Γ₀ * t + linearParticularIntercept kTB kCR g₀ Γ₀
theorem linearParticularSol_def (kTB kCR g₀ Γ₀ : ℝ) :
    linearParticularSol kTB kCR g₀ Γ₀ = fun t ↦
      linearParticularSlope kTB kCR Γ₀ * t + linearParticularIntercept kTB kCR g₀ Γ₀ := rfl
@[simp, grind =] theorem linearParticularSol_apply (kTB kCR g₀ Γ₀ t : ℝ) :
    linearParticularSol kTB kCR g₀ Γ₀ t =
      linearParticularSlope kTB kCR Γ₀ * t + linearParticularIntercept kTB kCR g₀ Γ₀ := rfl

/-- Smoothness of `linearParticularSol` to every order. -/
theorem contDiff_linearParticularSol {n : WithTop ℕ∞} (kTB kCR g₀ Γ₀ : ℝ) :
    ContDiff ℝ n (linearParticularSol kTB kCR g₀ Γ₀) := by
  rw [linearParticularSol_def]; exact (contDiff_const.mul contDiff_id).add contDiff_const

/-- First derivative of `linearParticularSol`. -/
theorem hasDerivAt_linearParticularSol (kTB kCR g₀ Γ₀ t : ℝ) :
    HasDerivAt (linearParticularSol kTB kCR g₀ Γ₀) (linearParticularSlope kTB kCR Γ₀) t := by
  rw [linearParticularSol_def]
  simpa only [mul_one] using
    ((hasDerivAt_id' t).const_mul (linearParticularSlope kTB kCR Γ₀)).add_const
      (linearParticularIntercept kTB kCR g₀ Γ₀)

/-- `deriv` evaluation of `linearParticularSol`. -/
theorem deriv_linearParticularSol (kTB kCR g₀ Γ₀ t : ℝ) :
    deriv (linearParticularSol kTB kCR g₀ Γ₀) t = linearParticularSlope kTB kCR Γ₀ :=
  (hasDerivAt_linearParticularSol kTB kCR g₀ Γ₀ t).deriv

/-- Second derivative of `linearParticularSol` vanishes identically. -/
theorem iteratedDeriv_two_linearParticularSol (kTB kCR g₀ Γ₀ t : ℝ) :
    iteratedDeriv 2 (linearParticularSol kTB kCR g₀ Γ₀) t = 0 := by
  rw [iteratedDeriv_succ, iteratedDeriv_one,
    show deriv (linearParticularSol kTB kCR g₀ Γ₀) = fun _ ↦ linearParticularSlope kTB kCR Γ₀ from
      funext (deriv_linearParticularSol kTB kCR g₀ Γ₀)]
  exact deriv_const t _

/-- Whenever `kTB + kCR * Γ₀ ≠ 0`, `linearParticularSol` solves the forced linearised ODE. -/
theorem isLinearisedAlphaSol_linearParticularSol {kTB kCR g₀ Γ₀ : ℝ}
    (hc : kTB + kCR * Γ₀ ≠ 0) :
    IsLinearisedAlphaSol kTB kCR g₀ Γ₀ (linearParticularSol kTB kCR g₀ Γ₀) := by
  rw [isLinearisedAlphaSol_iff]
  refine ⟨contDiff_linearParticularSol kTB kCR g₀ Γ₀, fun t ↦ ?_⟩
  rw [iteratedDeriv_two_linearParticularSol, deriv_linearParticularSol, linearParticularSol_apply,
    linearParticularIntercept_apply, linearParticularSlope_apply]
  field_simp [hc]; ring

/-- Restriction of `linearParticularSol` to any subset `s ⊆ ℝ` when `kTB + kCR * Γ₀ ≠ 0`. -/
theorem isLinearisedAlphaSolOn_linearParticularSol {kTB kCR g₀ Γ₀ : ℝ}
    (hc : kTB + kCR * Γ₀ ≠ 0) (s : Set ℝ) :
    IsLinearisedAlphaSolOn kTB kCR g₀ Γ₀ s (linearParticularSol kTB kCR g₀ Γ₀) :=
  (isLinearisedAlphaSol_linearParticularSol hc).on s

/-- Affine reduction of the forced linearised ODE to the homogeneous constant-coefficient equation
via subtraction of `linearParticularSol`. -/
theorem isLinearisedAlphaSol_iff_sub_particular {kTB kCR g₀ Γ₀ : ℝ}
    (hc : kTB + kCR * Γ₀ ≠ 0) (α : ℝ → ℝ) :
    IsLinearisedAlphaSol kTB kCR g₀ Γ₀ α ↔
      ODE.IsSecondOrderLinearSol (fun _ ↦ 1) (fun _ ↦ kTB + 1) (fun _ ↦ kTB + kCR * Γ₀) 0
        (α - linearParticularSol kTB kCR g₀ Γ₀) := by
  rw [isLinearisedAlphaSol_def]
  exact ODE.isSecondOrderLinearSol_iff_sub_homogeneous
    (isLinearisedAlphaSol_linearParticularSol (g₀ := g₀) hc)

end LinearisedODE

/-! ### 2. Characteristic Discriminant, Oscillatory Criterion, Frequency, and Period -/

section DiscriminantAndPeriod

/-- Characteristic discriminant `(kTB - 1) ^ 2 - 4 * kCR * Γ₀` of the linearised ODE
`α'' + (kTB + 1) * α' + (kTB + kCR * Γ₀) * α = 0`. -/
def linearDiscriminant (kTB kCR Γ₀ : ℝ) : ℝ := (kTB - 1) ^ 2 - 4 * kCR * Γ₀
theorem linearDiscriminant_def :
    linearDiscriminant = fun kTB kCR Γ₀ : ℝ ↦ (kTB - 1) ^ 2 - 4 * kCR * Γ₀ := rfl
@[simp, grind =] theorem linearDiscriminant_apply (kTB kCR Γ₀ : ℝ) :
    linearDiscriminant kTB kCR Γ₀ = (kTB - 1) ^ 2 - 4 * kCR * Γ₀ := rfl

/-- Identification of `linearDiscriminant` with `ODE.dampedDiscriminant` at damping `kTB + 1`
and stiffness `kTB + kCR * Γ₀`. -/
theorem linearDiscriminant_eq_dampedDiscriminant (kTB kCR Γ₀ : ℝ) :
    linearDiscriminant kTB kCR Γ₀ = ODE.dampedDiscriminant (kTB + 1) (kTB + kCR * Γ₀) := by
  simp only [linearDiscriminant_apply, ODE.dampedDiscriminant_apply]; ring

/-- **Exact negative-discriminant oscillatory criterion**: when `0 ≤ kCR * Γ₀`, the characteristic
discriminant is strictly negative iff `kTB` lies strictly in the symmetric open interval
`(1 - 2 * √(kCR * Γ₀), 1 + 2 * √(kCR * Γ₀))`. -/
theorem linearDiscriminant_neg_iff {kTB kCR Γ₀ : ℝ} (h : 0 ≤ kCR * Γ₀) :
    linearDiscriminant kTB kCR Γ₀ < 0 ↔
      1 - 2 * Real.sqrt (kCR * Γ₀) < kTB ∧ kTB < 1 + 2 * Real.sqrt (kCR * Γ₀) := by
  have hsq : (2 * Real.sqrt (kCR * Γ₀)) ^ 2 = 4 * kCR * Γ₀ := by
    rw [mul_pow, Real.sq_sqrt h]; ring
  have hnn : 0 ≤ 2 * Real.sqrt (kCR * Γ₀) := mul_nonneg zero_le_two (Real.sqrt_nonneg _)
  rw [linearDiscriminant_apply, sub_neg, ← hsq, sq_lt_sq, abs_of_nonneg hnn, abs_lt]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- **One-sided oscillatory criterion on `1 / 4 ≤ kCR * Γ₀`**: whenever `1 / 4 ≤ kCR * Γ₀` and
`0 < kTB`, the lower bound `1 - 2 * √(kCR * Γ₀) < kTB` holds automatically, so negative
discriminant is equivalent to the one-sided inequality `kTB < 1 + 2 * √(kCR * Γ₀)`. -/
theorem linearDiscriminant_neg_iff_of_quarter_le {kTB kCR Γ₀ : ℝ}
    (hprod : 1 / 4 ≤ kCR * Γ₀) (hkTB : 0 < kTB) :
    linearDiscriminant kTB kCR Γ₀ < 0 ↔ kTB < 1 + 2 * Real.sqrt (kCR * Γ₀) := by
  rw [linearDiscriminant_neg_iff (by linarith)]
  have hhalf : (1 / 2 : ℝ) ≤ Real.sqrt (kCR * Γ₀) := by
    have hsq := Real.sqrt_le_sqrt (show (1 / 2 : ℝ) ^ 2 ≤ kCR * Γ₀ by linarith)
    rwa [Real.sqrt_sq (by norm_num)] at hsq
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨by linarith, h⟩⟩

/-- **Necessity of `1 / 4 ≤ kCR * Γ₀` for the one-sided bound**: whenever `0 ≤ kCR * Γ₀ < 1 / 4`,
there exists a strictly positive `kTB` satisfying `kTB < 1 + 2 * √(kCR * Γ₀)` whose characteristic
discriminant is strictly positive (overdamped, non-oscillatory). -/
theorem exists_pos_overdamped_of_lt_quarter {kCR Γ₀ : ℝ} (h0 : 0 ≤ kCR * Γ₀)
    (hlt : kCR * Γ₀ < 1 / 4) :
    ∃ kTB > 0, kTB < 1 + 2 * Real.sqrt (kCR * Γ₀) ∧ 0 < linearDiscriminant kTB kCR Γ₀ := by
  have hsqrt_lt : Real.sqrt (kCR * Γ₀) < 1 / 2 := by
    have h1 := Real.sqrt_lt_sqrt h0 (show kCR * Γ₀ < (1 / 2 : ℝ) ^ 2 by linarith)
    rwa [Real.sqrt_sq (by norm_num)] at h1
  set s := Real.sqrt (kCR * Γ₀)
  refine ⟨(1 - 2 * s) / 2, by linarith, by linarith [Real.sqrt_nonneg (kCR * Γ₀)], ?_⟩
  have hsq : (2 * s) ^ 2 = 4 * kCR * Γ₀ := by rw [mul_pow, Real.sq_sqrt h0]; ring
  rw [linearDiscriminant_apply]
  have hnn : 0 ≤ 2 * s := mul_nonneg zero_le_two (Real.sqrt_nonneg _)
  nlinarith

/-- In the underdamped regime `Δ < 0`, the effective stiffness `kTB + kCR * Γ₀` is strictly
positive (in particular nonzero). -/
theorem kTB_add_kCR_mul_Gamma0_pos_of_discriminant_neg {kTB kCR Γ₀ : ℝ}
    (hΔ : linearDiscriminant kTB kCR Γ₀ < 0) : 0 < kTB + kCR * Γ₀ := by
  rw [linearDiscriminant_apply] at hΔ; nlinarith [sq_nonneg (kTB + 1)]

/-- Angular frequency `ω = √|linearDiscriminant kTB kCR Γ₀| / 2` of the linearised oscillator. -/
def linearOscFreq (kTB kCR Γ₀ : ℝ) : ℝ := Real.sqrt |linearDiscriminant kTB kCR Γ₀| / 2
theorem linearOscFreq_def :
    linearOscFreq = fun kTB kCR Γ₀ : ℝ ↦ Real.sqrt |linearDiscriminant kTB kCR Γ₀| / 2 := rfl
@[simp, grind =] theorem linearOscFreq_apply (kTB kCR Γ₀ : ℝ) :
    linearOscFreq kTB kCR Γ₀ = Real.sqrt |linearDiscriminant kTB kCR Γ₀| / 2 := rfl

/-- Oscillation period `T = 2 * π / ω` of the linearised oscillator. -/
def linearOscPeriod (kTB kCR Γ₀ : ℝ) : ℝ := 2 * Real.pi / linearOscFreq kTB kCR Γ₀
theorem linearOscPeriod_def :
    linearOscPeriod = fun kTB kCR Γ₀ : ℝ ↦ 2 * Real.pi / linearOscFreq kTB kCR Γ₀ := rfl
@[simp, grind =] theorem linearOscPeriod_apply (kTB kCR Γ₀ : ℝ) :
    linearOscPeriod kTB kCR Γ₀ = 2 * Real.pi / linearOscFreq kTB kCR Γ₀ := rfl

/-- Closed-form period identity `T = 4 * π / √|(kTB - 1) ^ 2 - 4 * kCR * Γ₀|`. -/
theorem linearOscPeriod_eq (kTB kCR Γ₀ : ℝ) :
    linearOscPeriod kTB kCR Γ₀ = 4 * Real.pi / Real.sqrt |(kTB - 1) ^ 2 - 4 * kCR * Γ₀| := by
  rw [linearOscPeriod_apply, linearOscFreq_apply, linearDiscriminant_apply, div_div_eq_mul_div]
  ring

/-- When `linearDiscriminant kTB kCR Γ₀ ≤ 0`, `linearOscFreq` simplifies to
`√(4 * kCR * Γ₀ - (kTB - 1) ^ 2) / 2`. -/
theorem linearOscFreq_eq_sqrt_neg_discriminant {kTB kCR Γ₀ : ℝ}
    (hΔ : linearDiscriminant kTB kCR Γ₀ ≤ 0) :
    linearOscFreq kTB kCR Γ₀ = Real.sqrt (4 * kCR * Γ₀ - (kTB - 1) ^ 2) / 2 := by
  rw [linearOscFreq_apply, abs_of_nonpos hΔ, linearDiscriminant_apply]; congr 2; ring

/-- When `linearDiscriminant kTB kCR Γ₀ ≤ 0`, `linearOscFreq` equals the imaginary part of
`ODE.dampedComplexRootPlus (kTB + 1) (kTB + kCR * Γ₀)`. -/
theorem linearOscFreq_eq_dampedComplexRootPlus_im {kTB kCR Γ₀ : ℝ}
    (hΔ : linearDiscriminant kTB kCR Γ₀ ≤ 0) :
    linearOscFreq kTB kCR Γ₀ = (ODE.dampedComplexRootPlus (kTB + 1) (kTB + kCR * Γ₀)).im := by
  rw [linearOscFreq_eq_sqrt_neg_discriminant hΔ, ODE.dampedComplexRootPlus_im]; congr 2; ring

/-- Strictly positive angular frequency in the underdamped regime. -/
theorem linearOscFreq_pos {kTB kCR Γ₀ : ℝ} (hΔ : linearDiscriminant kTB kCR Γ₀ < 0) :
    0 < linearOscFreq kTB kCR Γ₀ := by
  rw [linearOscFreq_apply]; exact div_pos (Real.sqrt_pos.mpr (abs_pos.mpr hΔ.ne)) zero_lt_two

/-- Strictly positive oscillation period in the underdamped regime. -/
theorem linearOscPeriod_pos {kTB kCR Γ₀ : ℝ} (hΔ : linearDiscriminant kTB kCR Γ₀ < 0) :
    0 < linearOscPeriod kTB kCR Γ₀ := by
  rw [linearOscPeriod_apply]; exact div_pos (mul_pos zero_lt_two Real.pi_pos) (linearOscFreq_pos hΔ)

/-- Characteristic frequency-decay decomposition
`(-(kTB + 1) / 2) ^ 2 + ω ^ 2 = kTB + kCR * Γ₀` whenever `linearDiscriminant kTB kCR Γ₀ ≤ 0`. -/
theorem linearOscFreq_sq_add_decay_sq {kTB kCR Γ₀ : ℝ}
    (hΔ : linearDiscriminant kTB kCR Γ₀ ≤ 0) :
    (-(kTB + 1) / 2) ^ 2 + linearOscFreq kTB kCR Γ₀ ^ 2 = kTB + kCR * Γ₀ := by
  rw [linearOscFreq_eq_sqrt_neg_discriminant hΔ]
  linear_combination (Real.sq_sqrt (show 0 ≤ 4 * kCR * Γ₀ - (kTB - 1) ^ 2 by
    rw [linearDiscriminant_apply] at hΔ; linarith)) / 4

end DiscriminantAndPeriod

/-! ### 3. Complete Three-Regime Classification, Oscillation Spacing, and Exact IVP -/

section ThreeRegimeClassification

/-- **Underdamped homogeneous classification (`Δ < 0`)**: every global `C²` solution of
`u'' + (kTB + 1) * u' + (kTB + kCR * Γ₀) * u = 0` has the form
`exp (-(kTB + 1) / 2 * t) * (c₁ * cos (ω * t) + c₂ * sin (ω * t))`. -/
theorem isLinearisedAlphaHomSol_underdamped_iff {kTB kCR Γ₀ : ℝ}
    (hΔ : linearDiscriminant kTB kCR Γ₀ < 0) (u : ℝ → ℝ) :
    ODE.IsSecondOrderLinearSol (fun _ ↦ 1) (fun _ ↦ kTB + 1) (fun _ ↦ kTB + kCR * Γ₀) 0 u ↔
      ∃ c₁ c₂ : ℝ, ∀ t : ℝ,
        u t = Real.exp (-(kTB + 1) / 2 * t) *
          (c₁ * Real.cos (linearOscFreq kTB kCR Γ₀ * t) +
            c₂ * Real.sin (linearOscFreq kTB kCR Γ₀ * t)) := by
  have hb : (fun _ : ℝ ↦ kTB + 1) = fun _ ↦ -(2 * (-(kTB + 1) / 2)) := funext fun _ ↦ by ring
  have hc : (fun _ : ℝ ↦ kTB + kCR * Γ₀) =
      fun _ ↦ (-(kTB + 1) / 2) ^ 2 + linearOscFreq kTB kCR Γ₀ ^ 2 :=
    funext fun _ ↦ (linearOscFreq_sq_add_decay_sq hΔ.le).symm
  rw [hb, hc]
  exact ODE.isSecondOrderLinearSol_const_complexRoots_iff (-(kTB + 1) / 2)
    (linearOscFreq_pos hΔ).ne' u

/-- **Underdamped forced classification (`Δ < 0`)**: complete general solution of the forced
linearised ODE as a damped oscillation plus `linearParticularSol`. -/
theorem isLinearisedAlphaSol_underdamped_iff {kTB kCR g₀ Γ₀ : ℝ}
    (hΔ : linearDiscriminant kTB kCR Γ₀ < 0) (α : ℝ → ℝ) :
    IsLinearisedAlphaSol kTB kCR g₀ Γ₀ α ↔
      ∃ c₁ c₂ : ℝ, ∀ t : ℝ,
        α t = Real.exp (-(kTB + 1) / 2 * t) *
            (c₁ * Real.cos (linearOscFreq kTB kCR Γ₀ * t) +
              c₂ * Real.sin (linearOscFreq kTB kCR Γ₀ * t)) +
          linearParticularSol kTB kCR g₀ Γ₀ t := by
  have hc : kTB + kCR * Γ₀ ≠ 0 := (kTB_add_kCR_mul_Gamma0_pos_of_discriminant_neg hΔ).ne'
  rw [isLinearisedAlphaSol_iff_sub_particular hc, isLinearisedAlphaHomSol_underdamped_iff hΔ]
  constructor <;> rintro ⟨c₁, c₂, h⟩ <;> exact ⟨c₁, c₂, fun t ↦ by
    have ht := h t; simp only [Pi.sub_apply] at ht ⊢; linarith⟩

/-- **Critically damped homogeneous classification (`Δ = 0`)**: every global `C²` solution of
`u'' + (kTB + 1) * u' + (kTB + kCR * Γ₀) * u = 0` has the secular form
`(c₁ + c₂ * t) * exp (-(kTB + 1) / 2 * t)`. -/
theorem isLinearisedAlphaHomSol_critical_iff {kTB kCR Γ₀ : ℝ}
    (hΔ : linearDiscriminant kTB kCR Γ₀ = 0) (u : ℝ → ℝ) :
    ODE.IsSecondOrderLinearSol (fun _ ↦ 1) (fun _ ↦ kTB + 1) (fun _ ↦ kTB + kCR * Γ₀) 0 u ↔
      ∃ c₁ c₂ : ℝ, ∀ t : ℝ, u t = (c₁ + c₂ * t) * Real.exp (-(kTB + 1) / 2 * t) := by
  have hb : (fun _ : ℝ ↦ kTB + 1) = fun _ ↦ -(2 * (-(kTB + 1) / 2)) := funext fun _ ↦ by ring
  have hc : (fun _ : ℝ ↦ kTB + kCR * Γ₀) = fun _ ↦ (-(kTB + 1) / 2) ^ 2 := funext fun _ ↦ by
    rw [linearDiscriminant_apply] at hΔ; linarith
  rw [hb, hc]; exact ODE.isSecondOrderLinearSol_const_doubleRoot_iff (-(kTB + 1) / 2) u

/-- **Critically damped forced classification (`Δ = 0`, `kTB + kCR * Γ₀ ≠ 0`)**: complete general
solution of the forced linearised ODE as a secular decaying mode plus `linearParticularSol`. -/
theorem isLinearisedAlphaSol_critical_iff {kTB kCR g₀ Γ₀ : ℝ}
    (hΔ : linearDiscriminant kTB kCR Γ₀ = 0) (hc : kTB + kCR * Γ₀ ≠ 0) (α : ℝ → ℝ) :
    IsLinearisedAlphaSol kTB kCR g₀ Γ₀ α ↔
      ∃ c₁ c₂ : ℝ, ∀ t : ℝ,
        α t = (c₁ + c₂ * t) * Real.exp (-(kTB + 1) / 2 * t) +
          linearParticularSol kTB kCR g₀ Γ₀ t := by
  rw [isLinearisedAlphaSol_iff_sub_particular hc, isLinearisedAlphaHomSol_critical_iff hΔ]
  constructor <;> rintro ⟨c₁, c₂, h⟩ <;> exact ⟨c₁, c₂, fun t ↦ by
    have ht := h t; simp only [Pi.sub_apply] at ht ⊢; linarith⟩

/-- **Overdamped homogeneous classification (`Δ > 0`)**: every global `C²` solution of
`u'' + (kTB + 1) * u' + (kTB + kCR * Γ₀) * u = 0` is a linear combination of the two distinct real
exponentials with rates `ODE.dampedRoot1 (kTB + 1) (kTB + kCR * Γ₀)` and
`ODE.dampedRoot2 (kTB + 1) (kTB + kCR * Γ₀)`. -/
theorem isLinearisedAlphaHomSol_overdamped_iff {kTB kCR Γ₀ : ℝ}
    (hΔ : 0 < linearDiscriminant kTB kCR Γ₀) (u : ℝ → ℝ) :
    ODE.IsSecondOrderLinearSol (fun _ ↦ 1) (fun _ ↦ kTB + 1) (fun _ ↦ kTB + kCR * Γ₀) 0 u ↔
      ∃ c₁ c₂ : ℝ, ∀ t : ℝ,
        u t = c₁ * Real.exp (ODE.dampedRoot1 (kTB + 1) (kTB + kCR * Γ₀) * t) +
          c₂ * Real.exp (ODE.dampedRoot2 (kTB + 1) (kTB + kCR * Γ₀) * t) := by
  have hgt : 4 * (kTB + kCR * Γ₀) < (kTB + 1) ^ 2 := by
    rwa [linearDiscriminant_eq_dampedDiscriminant, ODE.dampedDiscriminant_pos_iff] at hΔ
  have hr_ne := (ODE.dampedRoot2_lt_dampedRoot1_of_gt hgt).ne'
  have hb : (fun _ : ℝ ↦ kTB + 1) =
      fun _ ↦ -(ODE.dampedRoot1 (kTB + 1) (kTB + kCR * Γ₀) +
        ODE.dampedRoot2 (kTB + 1) (kTB + kCR * Γ₀)) :=
    funext fun _ ↦ by rw [ODE.dampedRoot1_add_dampedRoot2, neg_neg]
  have hc : (fun _ : ℝ ↦ kTB + kCR * Γ₀) =
      fun _ ↦ ODE.dampedRoot1 (kTB + 1) (kTB + kCR * Γ₀) *
        ODE.dampedRoot2 (kTB + 1) (kTB + kCR * Γ₀) :=
    funext fun _ ↦ (ODE.dampedRoot1_mul_dampedRoot2 hgt.le).symm
  rw [hb, hc]; exact ODE.isSecondOrderLinearSol_const_distinctRoots_iff hr_ne u

/-- **Overdamped forced classification (`Δ > 0`, `kTB + kCR * Γ₀ ≠ 0`)**: complete general solution
of the forced linearised ODE as two real exponentials plus `linearParticularSol`. -/
theorem isLinearisedAlphaSol_overdamped_iff {kTB kCR g₀ Γ₀ : ℝ}
    (hΔ : 0 < linearDiscriminant kTB kCR Γ₀) (hc : kTB + kCR * Γ₀ ≠ 0) (α : ℝ → ℝ) :
    IsLinearisedAlphaSol kTB kCR g₀ Γ₀ α ↔
      ∃ c₁ c₂ : ℝ, ∀ t : ℝ,
        α t = c₁ * Real.exp (ODE.dampedRoot1 (kTB + 1) (kTB + kCR * Γ₀) * t) +
          c₂ * Real.exp (ODE.dampedRoot2 (kTB + 1) (kTB + kCR * Γ₀) * t) +
          linearParticularSol kTB kCR g₀ Γ₀ t := by
  rw [isLinearisedAlphaSol_iff_sub_particular hc, isLinearisedAlphaHomSol_overdamped_iff hΔ]
  constructor <;> rintro ⟨c₁, c₂, h⟩ <;> exact ⟨c₁, c₂, fun t ↦ by
    have ht := h t; simp only [Pi.sub_apply] at ht ⊢; linarith⟩

/-- For positive parameters `kTB > 0`, `kCR > 0`, `Γ₀ > 0`, both real characteristic roots are
strictly negative (strict exponential decay). -/
theorem overdamped_roots_neg {kTB kCR Γ₀ : ℝ} (hkTB : 0 < kTB) (hkCR : 0 < kCR) (hΓ₀ : 0 < Γ₀) :
    ODE.dampedRoot2 (kTB + 1) (kTB + kCR * Γ₀) ≤ ODE.dampedRoot1 (kTB + 1) (kTB + kCR * Γ₀) ∧
      ODE.dampedRoot1 (kTB + 1) (kTB + kCR * Γ₀) < 0 ∧
      ODE.dampedRoot2 (kTB + 1) (kTB + kCR * Γ₀) < 0 :=
  ⟨ODE.dampedRoot2_le_dampedRoot1 _ _,
    ODE.dampedRoot1_neg_of_pos (by linarith) (by positivity),
    ODE.dampedRoot2_neg_of_pos (by linarith) _⟩

/-- Exact periodicity of the trigonometric factor `c₁ * cos (ω * t) + c₂ * sin (ω * t)` with
period `T = linearOscPeriod kTB kCR Γ₀`. -/
theorem oscillatoryFactor_periodic {kTB kCR Γ₀ : ℝ}
    (hΔ : linearDiscriminant kTB kCR Γ₀ < 0) (c₁ c₂ t : ℝ) :
    c₁ * Real.cos (linearOscFreq kTB kCR Γ₀ * (t + linearOscPeriod kTB kCR Γ₀)) +
        c₂ * Real.sin (linearOscFreq kTB kCR Γ₀ * (t + linearOscPeriod kTB kCR Γ₀)) =
      c₁ * Real.cos (linearOscFreq kTB kCR Γ₀ * t) +
        c₂ * Real.sin (linearOscFreq kTB kCR Γ₀ * t) := by
  have harg : linearOscFreq kTB kCR Γ₀ * (t + linearOscPeriod kTB kCR Γ₀) =
      linearOscFreq kTB kCR Γ₀ * t + 2 * Real.pi := by
    rw [linearOscPeriod_apply, mul_add, mul_div_cancel₀ _ (linearOscFreq_pos hΔ).ne']
  rw [harg, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- Half-period sign reversal of the trigonometric factor `c₁ * cos (ω * t) + c₂ * sin (ω * t)`
at shift `T / 2`. -/
theorem oscillatoryFactor_halfPeriod_neg {kTB kCR Γ₀ : ℝ}
    (hΔ : linearDiscriminant kTB kCR Γ₀ < 0) (c₁ c₂ t : ℝ) :
    c₁ * Real.cos (linearOscFreq kTB kCR Γ₀ * (t + linearOscPeriod kTB kCR Γ₀ / 2)) +
        c₂ * Real.sin (linearOscFreq kTB kCR Γ₀ * (t + linearOscPeriod kTB kCR Γ₀ / 2)) =
      -(c₁ * Real.cos (linearOscFreq kTB kCR Γ₀ * t) +
        c₂ * Real.sin (linearOscFreq kTB kCR Γ₀ * t)) := by
  have harg : linearOscFreq kTB kCR Γ₀ * (t + linearOscPeriod kTB kCR Γ₀ / 2) =
      linearOscFreq kTB kCR Γ₀ * t + Real.pi := by
    rw [linearOscPeriod_apply, mul_add, ← mul_div_assoc,
      mul_div_cancel₀ _ (linearOscFreq_pos hΔ).ne']; ring
  rw [harg, Real.cos_add_pi, Real.sin_add_pi]; ring

/-- Every underdamped homogeneous solution flips sign across every half-period `T / 2`, scaled by
the exponential damping factor `exp (-(kTB + 1) / 2 * (T / 2))`. -/
theorem homSol_halfPeriod_scaling {kTB kCR Γ₀ : ℝ} (hΔ : linearDiscriminant kTB kCR Γ₀ < 0)
    {u : ℝ → ℝ}
    (hu : ODE.IsSecondOrderLinearSol (fun _ ↦ 1) (fun _ ↦ kTB + 1) (fun _ ↦ kTB + kCR * Γ₀) 0 u)
    (t : ℝ) :
    u (t + linearOscPeriod kTB kCR Γ₀ / 2) =
      -Real.exp (-(kTB + 1) / 2 * (linearOscPeriod kTB kCR Γ₀ / 2)) * u t := by
  obtain ⟨c₁, c₂, hu_eq⟩ := (isLinearisedAlphaHomSol_underdamped_iff hΔ u).mp hu
  rw [hu_eq (t + linearOscPeriod kTB kCR Γ₀ / 2), hu_eq t,
    oscillatoryFactor_halfPeriod_neg hΔ c₁ c₂ t, mul_add, Real.exp_add]; ring

/-- **Half-period Sturm–Picone oscillation**: in the underdamped regime `Δ < 0`, every homogeneous
solution of the linearised ODE vanishes in the interior of every interval `[a, b]` of length
strictly exceeding `T / 2`. -/
theorem exists_zero_of_underdamped_homSol {kTB kCR Γ₀ a b : ℝ}
    (hΔ : linearDiscriminant kTB kCR Γ₀ < 0) {u : ℝ → ℝ}
    (hu : ODE.IsSecondOrderLinearSol (fun _ ↦ 1) (fun _ ↦ kTB + 1) (fun _ ↦ kTB + kCR * Γ₀) 0 u)
    (hlen : linearOscPeriod kTB kCR Γ₀ / 2 < b - a) :
    ∃ t ∈ Ioo a b, u t = 0 := by
  obtain ⟨hC2, heq⟩ := (ODE.isSecondOrderLinearSol_iff ..).mp hu
  have hm : (kTB + 1) ^ 2 < 4 * (kTB + kCR * Γ₀) := by
    rwa [linearDiscriminant_eq_dampedDiscriminant, ODE.dampedDiscriminant_neg_iff] at hΔ
  have hω_eq : Real.sqrt (4 * (kTB + kCR * Γ₀) - (kTB + 1) ^ 2) / 2 =
      linearOscFreq kTB kCR Γ₀ := by
    rw [linearOscFreq_eq_sqrt_neg_discriminant hΔ.le]; congr 2; ring
  have hlen' : Real.pi / (Real.sqrt (4 * (kTB + kCR * Γ₀) - (kTB + 1) ^ 2) / 2) < b - a := by
    rw [hω_eq]; have : linearOscPeriod kTB kCR Γ₀ / 2 = Real.pi / linearOscFreq kTB kCR Γ₀ := by
      rw [linearOscPeriod_apply]; ring
    linarith
  have hd1 : Differentiable ℝ u := hC2.differentiable (by decide)
  have hd2 : Differentiable ℝ (deriv u) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp hC2).2.2.differentiable (by decide)
  refine ODE.exists_zero_of_underdamped_dampedSecondOrder hm hlen' (fun _ _ ↦ le_rfl)
    (fun t _ ↦ (hd1 t).hasDerivAt.hasDerivWithinAt) (fun t _ ↦ ?_)
  refine (hd2 t).hasDerivAt.hasDerivWithinAt.congr_deriv ?_
  have ht := heq t
  simp only [ODE.secondOrderLinearOp_apply, one_mul, Pi.zero_apply, iteratedDeriv_succ,
    iteratedDeriv_zero] at ht
  linarith

/-- **Non-oscillation for `Δ ≥ 0`**: whenever `0 ≤ linearDiscriminant kTB kCR Γ₀`, every nontrivial
homogeneous solution of the linearised ODE has at most one real zero. -/
theorem nonoscillatory_at_most_one_zero_of_discriminant_nonneg {kTB kCR Γ₀ t₁ t₂ : ℝ}
    (hΔ : 0 ≤ linearDiscriminant kTB kCR Γ₀) {u : ℝ → ℝ}
    (hu : ODE.IsSecondOrderLinearSol (fun _ ↦ 1) (fun _ ↦ kTB + 1) (fun _ ↦ kTB + kCR * Γ₀) 0 u)
    (hne : u ≠ 0) (ht₁ : u t₁ = 0) (ht₂ : u t₂ = 0) : t₁ = t₂ := by
  rcases hΔ.eq_or_lt with h0 | hpos
  · obtain ⟨c₁, c₂, hu_eq⟩ := (isLinearisedAlphaHomSol_critical_iff h0.symm u).mp hu
    have hlin₁ : c₁ + c₂ * t₁ = 0 :=
      (mul_eq_zero.mp (hu_eq t₁ ▸ ht₁)).resolve_right (Real.exp_pos _).ne'
    have hlin₂ : c₁ + c₂ * t₂ = 0 :=
      (mul_eq_zero.mp (hu_eq t₂ ▸ ht₂)).resolve_right (Real.exp_pos _).ne'
    by_cases hc₂ : c₂ = 0
    · exfalso; apply hne; ext t
      rw [hc₂, zero_mul, add_zero] at hlin₁
      simp [hu_eq t, hc₂, hlin₁]
    · exact mul_left_cancel₀ hc₂ (by linarith)
  · obtain ⟨c₁, c₂, hu_eq⟩ := (isLinearisedAlphaHomSol_overdamped_iff hpos u).mp hu
    set r₁ := ODE.dampedRoot1 (kTB + 1) (kTB + kCR * Γ₀)
    set r₂ := ODE.dampedRoot2 (kTB + 1) (kTB + kCR * Γ₀)
    have hr_lt : r₂ < r₁ := ODE.dampedRoot2_lt_dampedRoot1_of_gt (by
      rwa [linearDiscriminant_eq_dampedDiscriminant, ODE.dampedDiscriminant_pos_iff] at hpos)
    have hfactor : ∀ t : ℝ, u t = 0 → c₁ * Real.exp ((r₁ - r₂) * t) + c₂ = 0 := fun t ht ↦ by
      have h1 : Real.exp (r₂ * t) * (c₁ * Real.exp ((r₁ - r₂) * t) + c₂) = 0 := by
        rw [mul_add, mul_left_comm, ← Real.exp_add, show r₂ * t + (r₁ - r₂) * t = r₁ * t by ring,
          mul_comm (Real.exp (r₂ * t)) c₂, ← hu_eq t]; exact ht
      exact (mul_eq_zero.mp h1).resolve_left (Real.exp_pos _).ne'
    have hf₁ := hfactor t₁ ht₁; have hf₂ := hfactor t₂ ht₂
    by_cases hc₁ : c₁ = 0
    · exfalso; apply hne; ext t
      rw [hc₁, zero_mul, zero_add] at hf₁
      simp [hu_eq t, hc₁, hf₁]
    · have hexp : Real.exp ((r₁ - r₂) * t₁) = Real.exp ((r₁ - r₂) * t₂) :=
        mul_left_cancel₀ hc₁ (by linarith)
      exact mul_left_cancel₀ (sub_ne_zero.mpr hr_lt.ne') (Real.exp_injective hexp)

/-- Explicit closed-form solution of the underdamped initial-value problem for the linearised ODE
with initial conditions `α(0) = 0` and `α'(0) = 0`. -/
def linearAlphaIVPSol (kTB kCR g₀ Γ₀ t : ℝ) : ℝ :=
  Real.exp (-(kTB + 1) / 2 * t) *
      ((-linearParticularIntercept kTB kCR g₀ Γ₀) * Real.cos (linearOscFreq kTB kCR Γ₀ * t) +
        ((-linearParticularSlope kTB kCR Γ₀ -
            (kTB + 1) / 2 * linearParticularIntercept kTB kCR g₀ Γ₀) /
          linearOscFreq kTB kCR Γ₀) * Real.sin (linearOscFreq kTB kCR Γ₀ * t)) +
    linearParticularSol kTB kCR g₀ Γ₀ t

theorem linearAlphaIVPSol_def (kTB kCR g₀ Γ₀ : ℝ) :
    linearAlphaIVPSol kTB kCR g₀ Γ₀ = fun t ↦
      Real.exp (-(kTB + 1) / 2 * t) *
          ((-linearParticularIntercept kTB kCR g₀ Γ₀) * Real.cos (linearOscFreq kTB kCR Γ₀ * t) +
            ((-linearParticularSlope kTB kCR Γ₀ -
                (kTB + 1) / 2 * linearParticularIntercept kTB kCR g₀ Γ₀) /
              linearOscFreq kTB kCR Γ₀) * Real.sin (linearOscFreq kTB kCR Γ₀ * t)) +
        linearParticularSol kTB kCR g₀ Γ₀ t := rfl

@[simp, grind =] theorem linearAlphaIVPSol_apply (kTB kCR g₀ Γ₀ t : ℝ) :
    linearAlphaIVPSol kTB kCR g₀ Γ₀ t =
      Real.exp (-(kTB + 1) / 2 * t) *
          ((-linearParticularIntercept kTB kCR g₀ Γ₀) * Real.cos (linearOscFreq kTB kCR Γ₀ * t) +
            ((-linearParticularSlope kTB kCR Γ₀ -
                (kTB + 1) / 2 * linearParticularIntercept kTB kCR g₀ Γ₀) /
              linearOscFreq kTB kCR Γ₀) * Real.sin (linearOscFreq kTB kCR Γ₀ * t)) +
        linearParticularSol kTB kCR g₀ Γ₀ t := rfl

private lemma hasDerivAt_dampedOsc_at_zero (μ ω c₁ c₂ : ℝ) :
    HasDerivAt (fun t ↦ Real.exp (μ * t) * (c₁ * Real.cos (ω * t) + c₂ * Real.sin (ω * t)))
      (μ * c₁ + ω * c₂) 0 := by
  have hexp : HasDerivAt (fun t ↦ Real.exp (μ * t)) μ 0 := by
    simpa only [mul_zero, Real.exp_zero, one_mul, mul_one] using
      ((hasDerivAt_id' (0 : ℝ)).const_mul μ).exp
  have hlin : HasDerivAt (fun t : ℝ ↦ ω * t) ω 0 := by
    simpa only [mul_one] using (hasDerivAt_id' (0 : ℝ)).const_mul ω
  have hcos : HasDerivAt (fun t ↦ c₁ * Real.cos (ω * t)) 0 0 := by
    have h1 : HasDerivAt (fun t ↦ c₁ * Real.cos (ω * t)) (c₁ * (-Real.sin (ω * 0) * ω)) 0 :=
      ((Real.hasDerivAt_cos (ω * 0)).comp (0 : ℝ) hlin).const_mul c₁
    exact h1.congr_deriv (by simp)
  have hsin : HasDerivAt (fun t ↦ c₂ * Real.sin (ω * t)) (ω * c₂) 0 := by
    have h1 : HasDerivAt (fun t ↦ c₂ * Real.sin (ω * t)) (c₂ * (Real.cos (ω * 0) * ω)) 0 :=
      ((Real.hasDerivAt_sin (ω * 0)).comp (0 : ℝ) hlin).const_mul c₂
    exact h1.congr_deriv (by simp [mul_comm])
  refine (hexp.fun_mul (hcos.fun_add hsin)).congr_deriv ?_
  simp

/-- `linearAlphaIVPSol` solves the forced linearised ODE in the underdamped regime. -/
theorem isLinearisedAlphaSol_linearAlphaIVPSol {kTB kCR g₀ Γ₀ : ℝ}
    (hΔ : linearDiscriminant kTB kCR Γ₀ < 0) :
    IsLinearisedAlphaSol kTB kCR g₀ Γ₀ (linearAlphaIVPSol kTB kCR g₀ Γ₀) :=
  (isLinearisedAlphaSol_underdamped_iff hΔ _).mpr ⟨_, _, fun _ ↦ rfl⟩

/-- `linearAlphaIVPSol` vanishes at `t = 0`. -/
@[grind =] theorem linearAlphaIVPSol_zero (kTB kCR g₀ Γ₀ : ℝ) :
    linearAlphaIVPSol kTB kCR g₀ Γ₀ 0 = 0 := by
  simp [linearAlphaIVPSol_apply, linearParticularSol_apply]

/-- `linearAlphaIVPSol` has zero initial derivative in the underdamped regime. -/
theorem deriv_linearAlphaIVPSol_zero {kTB kCR g₀ Γ₀ : ℝ}
    (hΔ : linearDiscriminant kTB kCR Γ₀ < 0) :
    deriv (linearAlphaIVPSol kTB kCR g₀ Γ₀) 0 = 0 := by
  have hω : linearOscFreq kTB kCR Γ₀ ≠ 0 := (linearOscFreq_pos hΔ).ne'
  rw [linearAlphaIVPSol_def]
  have hd := (hasDerivAt_dampedOsc_at_zero (-(kTB + 1) / 2) (linearOscFreq kTB kCR Γ₀)
    (-linearParticularIntercept kTB kCR g₀ Γ₀)
    ((-linearParticularSlope kTB kCR Γ₀ -
      (kTB + 1) / 2 * linearParticularIntercept kTB kCR g₀ Γ₀) / linearOscFreq kTB kCR Γ₀)).fun_add
    (hasDerivAt_linearParticularSol kTB kCR g₀ Γ₀ 0)
  rw [hd.deriv, mul_div_cancel₀ _ hω]; ring

/-- `linearAlphaIVPSol` has initial second derivative `kTB * g₀ - kCR`. -/
theorem iteratedDeriv_two_linearAlphaIVPSol_zero {kTB kCR g₀ Γ₀ : ℝ}
    (hΔ : linearDiscriminant kTB kCR Γ₀ < 0) :
    iteratedDeriv 2 (linearAlphaIVPSol kTB kCR g₀ Γ₀) 0 = kTB * g₀ - kCR :=
  iteratedDeriv_two_zero_of_isLinearisedAlphaSol (isLinearisedAlphaSol_linearAlphaIVPSol hΔ)
    (linearAlphaIVPSol_zero kTB kCR g₀ Γ₀) (deriv_linearAlphaIVPSol_zero hΔ)

/-- **Existence and uniqueness for the underdamped initial-value problem**: `α` solves the
linearised ODE with `α(0) = 0` and `α'(0) = 0` iff `α = linearAlphaIVPSol kTB kCR g₀ Γ₀`. -/
theorem isLinearisedAlphaSol_ivp_underdamped_iff {kTB kCR g₀ Γ₀ : ℝ}
    (hΔ : linearDiscriminant kTB kCR Γ₀ < 0) (α : ℝ → ℝ) :
    (IsLinearisedAlphaSol kTB kCR g₀ Γ₀ α ∧ α 0 = 0 ∧ deriv α 0 = 0) ↔
      α = linearAlphaIVPSol kTB kCR g₀ Γ₀ := by
  constructor
  · rintro ⟨hsol, h0, hd0⟩
    obtain ⟨c₁, c₂, hα⟩ := (isLinearisedAlphaSol_underdamped_iff hΔ α).mp hsol
    have hω : linearOscFreq kTB kCR Γ₀ ≠ 0 := (linearOscFreq_pos hΔ).ne'
    have hc₁ : c₁ = -linearParticularIntercept kTB kCR g₀ Γ₀ := by
      have hval := hα 0
      simp only [h0, mul_zero, Real.exp_zero, Real.cos_zero, Real.sin_zero, mul_one, one_mul,
        add_zero, linearParticularSol_apply, zero_add] at hval; linarith
    have hc₂ : c₂ = (-linearParticularSlope kTB kCR Γ₀ -
        (kTB + 1) / 2 * linearParticularIntercept kTB kCR g₀ Γ₀) / linearOscFreq kTB kCR Γ₀ := by
      have hd : deriv α 0 = -(kTB + 1) / 2 * c₁ + linearOscFreq kTB kCR Γ₀ * c₂ +
          linearParticularSlope kTB kCR Γ₀ := by
        rw [show α = fun t ↦ Real.exp (-(kTB + 1) / 2 * t) *
            (c₁ * Real.cos (linearOscFreq kTB kCR Γ₀ * t) +
              c₂ * Real.sin (linearOscFreq kTB kCR Γ₀ * t)) +
            linearParticularSol kTB kCR g₀ Γ₀ t from funext hα]
        exact ((hasDerivAt_dampedOsc_at_zero (-(kTB + 1) / 2) (linearOscFreq kTB kCR Γ₀) c₁ c₂
          ).fun_add (hasDerivAt_linearParticularSol kTB kCR g₀ Γ₀ 0)).deriv
      rw [hd0, hc₁] at hd; exact eq_div_of_mul_eq hω (by linarith)
    ext t; rw [hα t, hc₁, hc₂, linearAlphaIVPSol_apply]
  · rintro rfl
    exact ⟨isLinearisedAlphaSol_linearAlphaIVPSol hΔ, linearAlphaIVPSol_zero kTB kCR g₀ Γ₀,
      deriv_linearAlphaIVPSol_zero hΔ⟩

/-- In the underdamped regime, the linearised deviation `deriv (linearAlphaIVPSol kTB kCR g₀ Γ₀)`
oscillates around `linearParticularSlope kTB kCR Γ₀` as a homogeneous solution with the same
angular frequency and period. -/
theorem deriv_linearAlphaIVPSol_sub_slope_homSol {kTB kCR g₀ Γ₀ : ℝ}
    (hΔ : linearDiscriminant kTB kCR Γ₀ < 0) :
    ODE.IsSecondOrderLinearSol (fun _ ↦ 1) (fun _ ↦ kTB + 1) (fun _ ↦ kTB + kCR * Γ₀) 0
      (fun t ↦
        deriv (linearAlphaIVPSol kTB kCR g₀ Γ₀) t - linearParticularSlope kTB kCR Γ₀) := by
  set μ : ℝ := -(kTB + 1) / 2
  set ω : ℝ := linearOscFreq kTB kCR Γ₀
  set c₁ : ℝ := -linearParticularIntercept kTB kCR g₀ Γ₀
  set c₂ : ℝ := (-linearParticularSlope kTB kCR Γ₀ -
    (kTB + 1) / 2 * linearParticularIntercept kTB kCR g₀ Γ₀) / ω
  set d₁ : ℝ := μ * c₁ + ω * c₂
  set d₂ : ℝ := μ * c₂ - ω * c₁
  refine (isLinearisedAlphaHomSol_underdamped_iff hΔ _).mpr ⟨d₁, d₂, fun t ↦ ?_⟩
  have hexp : HasDerivAt (fun s ↦ Real.exp (μ * s)) (μ * Real.exp (μ * t)) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ μ * s) μ t := by
      simpa only [mul_one] using (hasDerivAt_id' t).const_mul μ
    exact ((Real.hasDerivAt_exp (μ * t)).comp t hlin).congr_deriv (by ring)
  have hlinω : HasDerivAt (fun s : ℝ ↦ ω * s) ω t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul ω
  have hcos : HasDerivAt (fun s ↦ c₁ * Real.cos (ω * s)) (-c₁ * ω * Real.sin (ω * t)) t :=
    (((Real.hasDerivAt_cos (ω * t)).comp t hlinω).const_mul c₁).congr_deriv (by ring)
  have hsin : HasDerivAt (fun s ↦ c₂ * Real.sin (ω * s)) (c₂ * ω * Real.cos (ω * t)) t :=
    (((Real.hasDerivAt_sin (ω * t)).comp t hlinω).const_mul c₂).congr_deriv (by ring)
  have hosc : HasDerivAt
      (fun s ↦ Real.exp (μ * s) * (c₁ * Real.cos (ω * s) + c₂ * Real.sin (ω * s)))
      (Real.exp (μ * t) * (d₁ * Real.cos (ω * t) + d₂ * Real.sin (ω * t))) t := by
    refine (hexp.fun_mul (hcos.fun_add hsin)).congr_deriv ?_
    dsimp only [d₁, d₂]; ring
  have hfull : HasDerivAt (linearAlphaIVPSol kTB kCR g₀ Γ₀)
      (Real.exp (μ * t) * (d₁ * Real.cos (ω * t) + d₂ * Real.sin (ω * t)) +
        linearParticularSlope kTB kCR Γ₀) t := by
    rw [linearAlphaIVPSol_def]
    exact hosc.fun_add (hasDerivAt_linearParticularSol kTB kCR g₀ Γ₀ t)
  rw [hfull.deriv]; dsimp only [μ, ω]; ring

/-- On every open interval `(a, b)` of length exceeding `linearOscPeriod kTB kCR Γ₀ / 2`, the
linearised deviation `deriv (linearAlphaIVPSol kTB kCR g₀ Γ₀)` crosses its equilibrium drift
`linearParticularSlope kTB kCR Γ₀`. -/
theorem exists_deriv_linearAlphaIVPSol_eq_slope_of_underdamped {kTB kCR g₀ Γ₀ a b : ℝ}
    (hΔ : linearDiscriminant kTB kCR Γ₀ < 0) (hlen : linearOscPeriod kTB kCR Γ₀ / 2 < b - a) :
    ∃ t ∈ Ioo a b, deriv (linearAlphaIVPSol kTB kCR g₀ Γ₀) t =
      linearParticularSlope kTB kCR Γ₀ := by
  obtain ⟨t, ht, hzero⟩ :=
    exists_zero_of_underdamped_homSol hΔ (deriv_linearAlphaIVPSol_sub_slope_homSol hΔ) hlen
  exact ⟨t, ht, sub_eq_zero.mp hzero⟩

end ThreeRegimeClassification

/-! ### 4. Counterexample to the One-Sided Oscillatory Bound -/

section Counterexample

/-- **Positive-parameter counterexample to the one-sided oscillatory bound**: at strictly positive
parameters `kTB = 1 / 5`, `kCR = 1 / 100`, `Γ₀ = 9`, the upper inequality
`kTB < 1 + 2 * √(kCR * Γ₀)` holds (`1 / 5 < 8 / 5`), yet the characteristic discriminant is
strictly positive (`7 / 25 > 0`), both characteristic roots are distinct negative reals, every
nontrivial homogeneous solution is a sum of real decaying exponentials with at most one zero, and
`t ↦ exp (r₁ * t)` is a strictly positive global homogeneous solution. -/
theorem counterexample_oneSided_oscillation_bound :
    let kTB : ℝ := 1 / 5
    let kCR : ℝ := 1 / 100
    let Γ₀ : ℝ := 9
    let r₁ := ODE.dampedRoot1 (kTB + 1) (kTB + kCR * Γ₀)
    let r₂ := ODE.dampedRoot2 (kTB + 1) (kTB + kCR * Γ₀)
    (0 < kTB ∧ 0 < kCR ∧ 0 < Γ₀) ∧
      kTB < 1 + 2 * Real.sqrt (kCR * Γ₀) ∧
      linearDiscriminant kTB kCR Γ₀ = 7 / 25 ∧
      0 < linearDiscriminant kTB kCR Γ₀ ∧
      r₂ < r₁ ∧ r₁ < 0 ∧
      (∀ u : ℝ → ℝ,
        ODE.IsSecondOrderLinearSol (fun _ ↦ 1) (fun _ ↦ kTB + 1) (fun _ ↦ kTB + kCR * Γ₀) 0 u →
        (∃ c₁ c₂ : ℝ, ∀ t : ℝ, u t = c₁ * Real.exp (r₁ * t) + c₂ * Real.exp (r₂ * t)) ∧
        (u ≠ 0 → ∀ t₁ t₂ : ℝ, u t₁ = 0 → u t₂ = 0 → t₁ = t₂)) ∧
      (ODE.IsSecondOrderLinearSol (fun _ ↦ 1) (fun _ ↦ kTB + 1) (fun _ ↦ kTB + kCR * Γ₀) 0
          (fun t ↦ Real.exp (r₁ * t)) ∧
        ∀ t : ℝ, 0 < Real.exp (r₁ * t)) := by
  dsimp only
  have hsqrt : Real.sqrt ((1 / 100 : ℝ) * 9) = 3 / 10 := by
    rw [show (1 / 100 : ℝ) * 9 = (3 / 10 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hΔ_eq : linearDiscriminant (1 / 5) (1 / 100) 9 = 7 / 25 := by
    rw [linearDiscriminant_apply]; norm_num
  have hΔ_pos : 0 < linearDiscriminant (1 / 5) (1 / 100) 9 := by linarith
  have hgt : 4 * ((1 / 5 : ℝ) + (1 / 100) * 9) < (1 / 5 + 1) ^ 2 := by norm_num
  refine ⟨by norm_num, by rw [hsqrt]; norm_num, hΔ_eq, hΔ_pos,
    ODE.dampedRoot2_lt_dampedRoot1_of_gt hgt,
    ODE.dampedRoot1_neg_of_pos (by norm_num) (by norm_num),
    fun u hu ↦ ⟨(isLinearisedAlphaHomSol_overdamped_iff hΔ_pos u).mp hu,
      fun hne t₁ t₂ ht₁ ht₂ ↦
        nonoscillatory_at_most_one_zero_of_discriminant_nonneg hΔ_pos.le hu hne ht₁ ht₂⟩,
    (isLinearisedAlphaHomSol_overdamped_iff hΔ_pos _).mpr ⟨1, 0, fun t ↦ by simp⟩,
    fun t ↦ Real.exp_pos _⟩

/-- Explicit negation of the universal one-sided oscillatory bound for positive parameters. -/
theorem not_oneSided_oscillation_bound :
    ¬ (∀ kTB kCR Γ₀ : ℝ, 0 < kTB → 0 < kCR → 0 < Γ₀ →
      kTB < 1 + 2 * Real.sqrt (kCR * Γ₀) → linearDiscriminant kTB kCR Γ₀ < 0) := by
  intro h
  obtain ⟨⟨h1, h2, h3⟩, hlt, _, hΔ, _⟩ := counterexample_oneSided_oscillation_bound
  linarith [h _ _ _ h1 h2 h3 hlt]

/-- Forced overdamped initial-value witness at `kTB = 1 / 5`, `kCR = 1 / 100`, `Γ₀ = 9`: for
every `g₀`, there exists a global solution `α` with `α(0) = 0` and `α'(0) = 0` whose transient
part is a linear combination of real exponentials rather than damped oscillations. -/
theorem counterexample_forced_ivp_overdamped (g₀ : ℝ) :
    ∃ α : ℝ → ℝ, IsLinearisedAlphaSol (1 / 5) (1 / 100) g₀ 9 α ∧ α 0 = 0 ∧ deriv α 0 = 0 ∧
      (∃ c₁ c₂ : ℝ, ∀ t : ℝ,
        α t - linearParticularSol (1 / 5) (1 / 100) g₀ 9 t =
          c₁ * Real.exp (ODE.dampedRoot1 (1 / 5 + 1) (1 / 5 + 1 / 100 * 9) * t) +
            c₂ * Real.exp (ODE.dampedRoot2 (1 / 5 + 1) (1 / 5 + 1 / 100 * 9) * t)) := by
  set r₁ : ℝ := ODE.dampedRoot1 (1 / 5 + 1) (1 / 5 + 1 / 100 * 9)
  set r₂ : ℝ := ODE.dampedRoot2 (1 / 5 + 1) (1 / 5 + 1 / 100 * 9)
  set A : ℝ := linearParticularSlope (1 / 5) (1 / 100) 9
  set B : ℝ := linearParticularIntercept (1 / 5) (1 / 100) g₀ 9
  set c₁ : ℝ := (r₂ * B - A) / (r₁ - r₂)
  set c₂ : ℝ := (A - r₁ * B) / (r₁ - r₂)
  set α : ℝ → ℝ := fun t ↦
    c₁ * Real.exp (r₁ * t) + c₂ * Real.exp (r₂ * t) + linearParticularSol (1 / 5) (1 / 100) g₀ 9 t
  have hgt : 4 * ((1 / 5 : ℝ) + (1 / 100) * 9) < (1 / 5 + 1) ^ 2 := by norm_num
  have hr_ne : r₁ - r₂ ≠ 0 := sub_ne_zero.mpr (ODE.dampedRoot2_lt_dampedRoot1_of_gt hgt).ne'
  have hΔ_pos : 0 < linearDiscriminant (1 / 5) (1 / 100) 9 := by
    rw [linearDiscriminant_apply]; norm_num
  have hc : (1 / 5 : ℝ) + 1 / 100 * 9 ≠ 0 := by norm_num
  have hsol : IsLinearisedAlphaSol (1 / 5) (1 / 100) g₀ 9 α :=
    (isLinearisedAlphaSol_overdamped_iff hΔ_pos hc α).mpr ⟨c₁, c₂, fun _ ↦ rfl⟩
  have h0 : α 0 = 0 := by
    dsimp only [α, linearParticularSol_apply]
    simp only [mul_zero, Real.exp_zero, mul_one, zero_add]
    dsimp only [c₁, c₂, B]
    field_simp [hr_ne]; ring
  have hd0 : deriv α 0 = 0 := by
    have he1 : HasDerivAt (fun t ↦ c₁ * Real.exp (r₁ * t)) (c₁ * r₁) 0 := by
      have hlin : HasDerivAt (fun t : ℝ ↦ r₁ * t) r₁ 0 := by
        simpa only [mul_one] using (hasDerivAt_id' (0 : ℝ)).const_mul r₁
      exact (((Real.hasDerivAt_exp (r₁ * 0)).comp (0 : ℝ) hlin).const_mul c₁).congr_deriv
        (by simp)
    have he2 : HasDerivAt (fun t ↦ c₂ * Real.exp (r₂ * t)) (c₂ * r₂) 0 := by
      have hlin : HasDerivAt (fun t : ℝ ↦ r₂ * t) r₂ 0 := by
        simpa only [mul_one] using (hasDerivAt_id' (0 : ℝ)).const_mul r₂
      exact (((Real.hasDerivAt_exp (r₂ * 0)).comp (0 : ℝ) hlin).const_mul c₂).congr_deriv
        (by simp)
    have hsum : HasDerivAt α (c₁ * r₁ + c₂ * r₂ + A) 0 :=
      (he1.fun_add he2).fun_add (hasDerivAt_linearParticularSol (1 / 5) (1 / 100) g₀ 9 0)
    rw [hsum.deriv]
    dsimp only [c₁, c₂]
    field_simp [hr_ne]; ring
  exact ⟨α, hsol, h0, hd0, c₁, c₂, fun t ↦ by dsimp only [α]; ring⟩

end Counterexample

/-! ### 5. Approximate Oscillation Count and Comparative Statics -/

section OscillationCount

/-- Approximate number of oscillation periods
`N = ((2 * g₀ + Γ₀) * √|(kTB - 1) ^ 2 - 4 * kCR * Γ₀|) / (8 * π * kCR)` over the conflict
timescale `(1 / kCR) * (g₀ + Γ₀ / 2)`. -/
def linearOscCount (kTB kCR g₀ Γ₀ : ℝ) : ℝ :=
  ((2 * g₀ + Γ₀) * Real.sqrt |(kTB - 1) ^ 2 - 4 * kCR * Γ₀|) / (8 * Real.pi * kCR)
theorem linearOscCount_def :
    linearOscCount = fun kTB kCR g₀ Γ₀ : ℝ ↦
      ((2 * g₀ + Γ₀) * Real.sqrt |(kTB - 1) ^ 2 - 4 * kCR * Γ₀|) / (8 * Real.pi * kCR) := rfl
@[simp, grind =] theorem linearOscCount_apply (kTB kCR g₀ Γ₀ : ℝ) :
    linearOscCount kTB kCR g₀ Γ₀ =
      ((2 * g₀ + Γ₀) * Real.sqrt |(kTB - 1) ^ 2 - 4 * kCR * Γ₀|) / (8 * Real.pi * kCR) := rfl

/-- Exact ratio identity: dividing the natural timescale `oscTimescale kCR g₀ Γ₀` by the linearised
oscillation period `linearOscPeriod kTB kCR Γ₀` yields `linearOscCount`. -/
theorem linearOscCount_eq_timescale_div_period {kTB kCR g₀ Γ₀ : ℝ}
    (hkCR : kCR ≠ 0) (hΔ : linearDiscriminant kTB kCR Γ₀ ≠ 0) :
    oscTimescale kCR g₀ Γ₀ / linearOscPeriod kTB kCR Γ₀ =
      linearOscCount kTB kCR g₀ Γ₀ := by
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hs : Real.sqrt |(kTB - 1) ^ 2 - 4 * kCR * Γ₀| ≠ 0 :=
    (Real.sqrt_pos.mpr (abs_pos.mpr (by rwa [linearDiscriminant_apply] at hΔ))).ne'
  rw [oscTimescale_def, linearOscPeriod_eq, linearOscCount_apply]; field_simp [hkCR, hpi, hs]; ring

/-- Strictly positive approximate oscillation count in the underdamped regime when `kCR > 0` and
`2 * g₀ + Γ₀ > 0`. -/
theorem linearOscCount_pos {kTB kCR g₀ Γ₀ : ℝ} (hkCR : 0 < kCR) (hinit : 0 < 2 * g₀ + Γ₀)
    (hΔ : linearDiscriminant kTB kCR Γ₀ < 0) :
    0 < linearOscCount kTB kCR g₀ Γ₀ := by
  rw [linearOscCount_apply]
  have hs : 0 < Real.sqrt |(kTB - 1) ^ 2 - 4 * kCR * Γ₀| :=
    Real.sqrt_pos.mpr (abs_pos.mpr (by rw [linearDiscriminant_apply] at hΔ; exact hΔ.ne))
  exact div_pos (mul_pos hinit hs) (mul_pos (mul_pos (by norm_num) Real.pi_pos) hkCR)

/-- Reflection symmetry of `linearOscCount` about `kTB = 1`. -/
theorem linearOscCount_symm_kTB (kTB kCR g₀ Γ₀ : ℝ) :
    linearOscCount (2 - kTB) kCR g₀ Γ₀ = linearOscCount kTB kCR g₀ Γ₀ := by
  simp only [linearOscCount_apply, show (2 - kTB - 1) ^ 2 = (kTB - 1) ^ 2 by ring]

/-- Value of `linearOscCount` at the symmetric transfer rate `kTB = 1`. -/
theorem linearOscCount_at_one {kCR g₀ Γ₀ : ℝ} (hprod : 0 ≤ kCR * Γ₀) :
    linearOscCount 1 kCR g₀ Γ₀ =
      (2 * g₀ + Γ₀) * Real.sqrt (kCR * Γ₀) / (4 * Real.pi * kCR) := by
  rw [linearOscCount_apply]
  have habs : |(1 - 1 : ℝ) ^ 2 - 4 * kCR * Γ₀| = 4 * (kCR * Γ₀) := by
    rw [sub_self, zero_pow two_ne_zero, zero_sub, abs_neg, mul_assoc,
      abs_of_nonneg (mul_nonneg (by norm_num) hprod)]
  rw [habs, Real.sqrt_mul (by norm_num), show Real.sqrt (4 : ℝ) = 2 by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
  ring

/-- Inverse-square-root scaling `N ∝ 1 / √kCR` at `kTB = 1` for `kCR > 0` and `0 ≤ Γ₀`. -/
theorem linearOscCount_at_one_eq_inv_sqrt {kCR g₀ Γ₀ : ℝ} (hkCR : 0 < kCR) (hΓ₀ : 0 ≤ Γ₀) :
    linearOscCount 1 kCR g₀ Γ₀ =
      (2 * g₀ + Γ₀) * Real.sqrt Γ₀ / (4 * Real.pi * Real.sqrt kCR) := by
  rw [linearOscCount_at_one (mul_nonneg hkCR.le hΓ₀), Real.sqrt_mul hkCR.le]
  have hs : Real.sqrt kCR ≠ 0 := (Real.sqrt_pos.mpr hkCR).ne'
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp [hs, hpi]; rw [Real.sq_sqrt hkCR.le]; ring

private lemma linearOscCount_eq_of_discriminant_nonpos {kTB kCR g₀ Γ₀ : ℝ}
    (hΔ : linearDiscriminant kTB kCR Γ₀ ≤ 0) :
    linearOscCount kTB kCR g₀ Γ₀ =
      ((2 * g₀ + Γ₀) / (8 * Real.pi * kCR)) * Real.sqrt (4 * kCR * Γ₀ - (kTB - 1) ^ 2) := by
  rw [linearOscCount_apply]
  have habs : |(kTB - 1) ^ 2 - 4 * kCR * Γ₀| = 4 * kCR * Γ₀ - (kTB - 1) ^ 2 := by
    rw [linearDiscriminant_apply] at hΔ; rw [abs_of_nonpos hΔ]; ring
  rw [habs, mul_div_right_comm]

/-- For fixed `kCR > 0`, `Γ₀ > 0`, and `2 * g₀ + Γ₀ > 0`, `linearOscCount` is strictly decreasing
in `kTB` on `[1, 1 + 2 * √(kCR * Γ₀)]`. -/
theorem strictAntiOn_linearOscCount_kTB_ge_one {kCR g₀ Γ₀ : ℝ} (hkCR : 0 < kCR) (hΓ₀ : 0 < Γ₀)
    (hinit : 0 < 2 * g₀ + Γ₀) :
    StrictAntiOn (fun kTB ↦ linearOscCount kTB kCR g₀ Γ₀)
      (Icc 1 (1 + 2 * Real.sqrt (kCR * Γ₀))) := by
  intro k₁ hk₁ k₂ hk₂ hlt; dsimp only
  have hsq : (2 * Real.sqrt (kCR * Γ₀)) ^ 2 = 4 * kCR * Γ₀ := by
    rw [mul_pow, Real.sq_sqrt (mul_pos hkCR hΓ₀).le]; ring
  have hΔ₂ : linearDiscriminant k₂ kCR Γ₀ ≤ 0 := by
    rw [linearDiscriminant_apply]; nlinarith [hk₂.1, hk₂.2, hsq]
  have hΔ₁ : linearDiscriminant k₁ kCR Γ₀ ≤ 0 := by
    rw [linearDiscriminant_apply]; nlinarith [hk₁.1, hk₂.2, hlt, hsq]
  rw [linearOscCount_eq_of_discriminant_nonpos hΔ₂, linearOscCount_eq_of_discriminant_nonpos hΔ₁]
  have hpref : 0 < (2 * g₀ + Γ₀) / (8 * Real.pi * kCR) :=
    div_pos hinit (mul_pos (mul_pos (by norm_num) Real.pi_pos) hkCR)
  refine mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt ?_ ?_) hpref
  · rw [linearDiscriminant_apply] at hΔ₂; linarith
  · nlinarith [hk₁.1, hlt]

/-- For fixed `kCR > 0`, `Γ₀ > 0`, and `2 * g₀ + Γ₀ > 0`, `linearOscCount` is strictly increasing
in `kTB` on `[1 - 2 * √(kCR * Γ₀), 1]` (equivalently, strictly decreasing as `kTB` drops below
`1`). -/
theorem strictMonoOn_linearOscCount_kTB_le_one {kCR g₀ Γ₀ : ℝ} (hkCR : 0 < kCR) (hΓ₀ : 0 < Γ₀)
    (hinit : 0 < 2 * g₀ + Γ₀) :
    StrictMonoOn (fun kTB ↦ linearOscCount kTB kCR g₀ Γ₀)
      (Icc (1 - 2 * Real.sqrt (kCR * Γ₀)) 1) := by
  intro k₁ hk₁ k₂ hk₂ hlt
  have hanti := strictAntiOn_linearOscCount_kTB_ge_one (g₀ := g₀) hkCR hΓ₀ hinit
  have h1 : 2 - k₂ ∈ Icc 1 (1 + 2 * Real.sqrt (kCR * Γ₀)) :=
    ⟨by linarith [hk₂.2], by linarith [hk₂.1]⟩
  have h2 : 2 - k₁ ∈ Icc 1 (1 + 2 * Real.sqrt (kCR * Γ₀)) :=
    ⟨by linarith [hk₁.2], by linarith [hk₁.1]⟩
  simpa only [linearOscCount_symm_kTB] using hanti h1 h2 (by linarith)

/-- Over the entire underdamped closure `linearDiscriminant kTB kCR Γ₀ ≤ 0`, `linearOscCount` is
bounded above by its value at `kTB = 1`. -/
theorem linearOscCount_le_at_one {kTB kCR g₀ Γ₀ : ℝ} (hkCR : 0 < kCR) (hΓ₀ : 0 < Γ₀)
    (hinit : 0 < 2 * g₀ + Γ₀) (hΔ : linearDiscriminant kTB kCR Γ₀ ≤ 0) :
    linearOscCount kTB kCR g₀ Γ₀ ≤ linearOscCount 1 kCR g₀ Γ₀ := by
  have hΔ1 : linearDiscriminant 1 kCR Γ₀ ≤ 0 := by rw [linearDiscriminant_apply]; nlinarith
  rw [linearOscCount_eq_of_discriminant_nonpos hΔ, linearOscCount_eq_of_discriminant_nonpos hΔ1]
  have hpref : 0 ≤ (2 * g₀ + Γ₀) / (8 * Real.pi * kCR) :=
    (div_pos hinit (mul_pos (mul_pos (by norm_num) Real.pi_pos) hkCR)).le
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (kTB - 1)])) hpref

/-- Strict maximality of `linearOscCount` at `kTB = 1` over the underdamped closure. -/
theorem linearOscCount_lt_at_one_of_ne {kTB kCR g₀ Γ₀ : ℝ} (hkCR : 0 < kCR) (hΓ₀ : 0 < Γ₀)
    (hinit : 0 < 2 * g₀ + Γ₀) (hΔ : linearDiscriminant kTB kCR Γ₀ ≤ 0) (hne : kTB ≠ 1) :
    linearOscCount kTB kCR g₀ Γ₀ < linearOscCount 1 kCR g₀ Γ₀ := by
  have hΔ1 : linearDiscriminant 1 kCR Γ₀ ≤ 0 := by rw [linearDiscriminant_apply]; nlinarith
  rw [linearOscCount_eq_of_discriminant_nonpos hΔ, linearOscCount_eq_of_discriminant_nonpos hΔ1]
  have hpref : 0 < (2 * g₀ + Γ₀) / (8 * Real.pi * kCR) :=
    div_pos hinit (mul_pos (mul_pos (by norm_num) Real.pi_pos) hkCR)
  refine mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt ?_ ?_) hpref
  · rw [linearDiscriminant_apply] at hΔ; linarith
  · have hpos : 0 < (kTB - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne); linarith

/-- Exact derivative of `linearOscCount` with respect to `kCR` in the underdamped regime:
its sign matches `(kTB - 1) ^ 2 - 2 * kCR * Γ₀`. -/
theorem hasDerivAt_linearOscCount_kCR {kTB kCR g₀ Γ₀ : ℝ} (hkCR : 0 < kCR)
    (hΔ : linearDiscriminant kTB kCR Γ₀ < 0) :
    HasDerivAt (fun k ↦ linearOscCount kTB k g₀ Γ₀)
      (((2 * g₀ + Γ₀) * ((kTB - 1) ^ 2 - 2 * kCR * Γ₀)) /
        (8 * Real.pi * kCR ^ 2 * Real.sqrt (4 * kCR * Γ₀ - (kTB - 1) ^ 2))) kCR := by
  have hpos : 0 < 4 * kCR * Γ₀ - (kTB - 1) ^ 2 := by
    rw [linearDiscriminant_apply] at hΔ; linarith
  have hev : (fun k ↦ linearOscCount kTB k g₀ Γ₀) =ᶠ[𝓝 kCR]
      fun k ↦ ((2 * g₀ + Γ₀) * Real.sqrt (4 * k * Γ₀ - (kTB - 1) ^ 2)) / (8 * Real.pi * k) := by
    have hcont : Continuous (fun k : ℝ ↦ (kTB - 1) ^ 2 - 4 * k * Γ₀) :=
      continuous_const.sub ((continuous_const.mul continuous_id).mul continuous_const)
    have hopen : IsOpen {k : ℝ | (kTB - 1) ^ 2 - 4 * k * Γ₀ < 0} :=
      isOpen_lt hcont continuous_const
    refine eventually_of_mem (hopen.mem_nhds (by rw [linearDiscriminant_apply] at hΔ; exact hΔ))
      fun k hk ↦ ?_
    dsimp only; rw [linearOscCount_apply, abs_of_neg hk]; congr 3; ring
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  have hlin : HasDerivAt (fun k ↦ 4 * k * Γ₀ - (kTB - 1) ^ 2) (4 * Γ₀) kCR :=
    ((((hasDerivAt_id' kCR).const_mul (4 : ℝ)).mul_const Γ₀).sub_const ((kTB - 1) ^ 2)).congr_deriv
      (by ring)
  set s := Real.sqrt (4 * kCR * Γ₀ - (kTB - 1) ^ 2)
  have hsqrt : HasDerivAt (fun k ↦ Real.sqrt (4 * k * Γ₀ - (kTB - 1) ^ 2))
      ((4 * Γ₀) / (2 * s)) kCR :=
    ((Real.hasDerivAt_sqrt hpos.ne').comp kCR hlin).congr_deriv (by dsimp only [s]; ring)
  have hnum : HasDerivAt (fun k ↦ (2 * g₀ + Γ₀) * Real.sqrt (4 * k * Γ₀ - (kTB - 1) ^ 2))
      ((2 * g₀ + Γ₀) * ((4 * Γ₀) / (2 * s))) kCR := hsqrt.const_mul (2 * g₀ + Γ₀)
  have hden : HasDerivAt (fun k ↦ 8 * Real.pi * k) (8 * Real.pi) kCR := by
    simpa only [mul_one] using (hasDerivAt_id' kCR).const_mul (8 * Real.pi)
  have hden_ne : 8 * Real.pi * kCR ≠ 0 :=
    (mul_pos (mul_pos (by norm_num) Real.pi_pos) hkCR).ne'
  refine (hnum.fun_div hden hden_ne).congr_deriv ?_
  have hs_ne : s ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hsq : s ^ 2 = 4 * kCR * Γ₀ - (kTB - 1) ^ 2 := Real.sq_sqrt hpos.le
  change ((2 * g₀ + Γ₀) * (4 * Γ₀ / (2 * s)) * (8 * Real.pi * kCR) -
      (2 * g₀ + Γ₀) * s * (8 * Real.pi)) / (8 * Real.pi * kCR) ^ 2 =
    ((2 * g₀ + Γ₀) * ((kTB - 1) ^ 2 - 2 * kCR * Γ₀)) / (8 * Real.pi * kCR ^ 2 * s)
  field_simp [hs_ne, hpi, hkCR.ne']
  linear_combination -2 * (2 * g₀ + Γ₀) * hsq

/-- **Monotonicity in `kCR`**: for `Γ₀ > 0` and `2 * g₀ + Γ₀ > 0`, `linearOscCount` is strictly
decreasing in `kCR` on the entire region `{k > 0 | (kTB - 1) ^ 2 ≤ 2 * k * Γ₀}` (which lies
strictly inside the underdamped regime and equals `(0, ∞)` when `kTB = 1`). -/
theorem strictAntiOn_linearOscCount_kCR {kTB g₀ Γ₀ : ℝ} (hΓ₀ : 0 < Γ₀)
    (hinit : 0 < 2 * g₀ + Γ₀) :
    StrictAntiOn (fun k ↦ linearOscCount kTB k g₀ Γ₀)
      {k : ℝ | 0 < k ∧ (kTB - 1) ^ 2 ≤ 2 * k * Γ₀} := by
  intro k₁ hk₁ k₂ hk₂ hlt; dsimp only
  have hΔ₁ : linearDiscriminant kTB k₁ Γ₀ < 0 := by
    rw [linearDiscriminant_apply]; nlinarith [hk₁.1, hk₁.2]
  have hΔ₂ : linearDiscriminant kTB k₂ Γ₀ < 0 := by
    rw [linearDiscriminant_apply]; nlinarith [hk₂.1, hk₂.2]
  have hval : ∀ {k : ℝ}, 0 < k → linearDiscriminant kTB k Γ₀ < 0 →
      linearOscCount kTB k g₀ Γ₀ =
        ((2 * g₀ + Γ₀) / (8 * Real.pi)) *
          Real.sqrt ((4 * k * Γ₀ - (kTB - 1) ^ 2) / k ^ 2) := fun {k} hk hΔ ↦ by
    rw [linearOscCount_eq_of_discriminant_nonpos hΔ.le,
      Real.sqrt_div (by rw [linearDiscriminant_apply] at hΔ; linarith), Real.sqrt_sq hk.le]; ring
  rw [hval hk₂.1 hΔ₂, hval hk₁.1 hΔ₁]
  have hpref : 0 < (2 * g₀ + Γ₀) / (8 * Real.pi) :=
    div_pos hinit (mul_pos (by norm_num) Real.pi_pos)
  refine mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt ?_ ?_) hpref
  · exact div_nonneg (by rw [linearDiscriminant_apply] at hΔ₂; linarith) (sq_nonneg k₂)
  · rw [div_lt_div_iff₀ (sq_pos_of_pos hk₂.1) (sq_pos_of_pos hk₁.1)]
    have hfactor :
        (4 * k₁ * Γ₀ - (kTB - 1) ^ 2) * k₂ ^ 2 - (4 * k₂ * Γ₀ - (kTB - 1) ^ 2) * k₁ ^ 2 =
          (k₂ - k₁) * (k₁ * (2 * Γ₀ * k₂ - (kTB - 1) ^ 2) +
            k₂ * (2 * Γ₀ * k₁ - (kTB - 1) ^ 2)) := by ring
    have h1 : 0 ≤ 2 * Γ₀ * k₁ - (kTB - 1) ^ 2 := by nlinarith [hk₁.2]
    have h2 : 0 < 2 * Γ₀ * k₂ - (kTB - 1) ^ 2 := by nlinarith [hk₁.2, hlt]
    have hpos : 0 < (k₂ - k₁) * (k₁ * (2 * Γ₀ * k₂ - (kTB - 1) ^ 2) +
        k₂ * (2 * Γ₀ * k₁ - (kTB - 1) ^ 2)) :=
      mul_pos (sub_pos.mpr hlt)
        (add_pos_of_pos_of_nonneg (mul_pos hk₁.1 h2) (mul_nonneg hk₂.1.le h1))
    linarith

/-- **Counterpart monotonicity in `kCR`**: for `2 * g₀ + Γ₀ > 0`, `linearOscCount` is strictly
increasing in `kCR` on the underdamped subinterval
`{k > 0 | 2 * k * Γ₀ < (kTB - 1) ^ 2 ∧ (kTB - 1) ^ 2 < 4 * k * Γ₀}`. -/
theorem strictMonoOn_linearOscCount_kCR_of_gt {kTB g₀ Γ₀ : ℝ}
    (hinit : 0 < 2 * g₀ + Γ₀) :
    StrictMonoOn (fun k ↦ linearOscCount kTB k g₀ Γ₀)
      {k : ℝ | 0 < k ∧ 2 * k * Γ₀ < (kTB - 1) ^ 2 ∧ (kTB - 1) ^ 2 < 4 * k * Γ₀} := by
  intro k₁ hk₁ k₂ hk₂ hlt; dsimp only
  have hΔ₁ : linearDiscriminant kTB k₁ Γ₀ < 0 := by
    rw [linearDiscriminant_apply]; linarith [hk₁.2.2]
  have hΔ₂ : linearDiscriminant kTB k₂ Γ₀ < 0 := by
    rw [linearDiscriminant_apply]; linarith [hk₂.2.2]
  have hval : ∀ {k : ℝ}, 0 < k → linearDiscriminant kTB k Γ₀ < 0 →
      linearOscCount kTB k g₀ Γ₀ =
        ((2 * g₀ + Γ₀) / (8 * Real.pi)) *
          Real.sqrt ((4 * k * Γ₀ - (kTB - 1) ^ 2) / k ^ 2) := fun {k} hk hΔ ↦ by
    rw [linearOscCount_eq_of_discriminant_nonpos hΔ.le,
      Real.sqrt_div (by rw [linearDiscriminant_apply] at hΔ; linarith), Real.sqrt_sq hk.le]; ring
  rw [hval hk₁.1 hΔ₁, hval hk₂.1 hΔ₂]
  have hpref : 0 < (2 * g₀ + Γ₀) / (8 * Real.pi) :=
    div_pos hinit (mul_pos (by norm_num) Real.pi_pos)
  refine mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt ?_ ?_) hpref
  · exact div_nonneg (by rw [linearDiscriminant_apply] at hΔ₁; linarith) (sq_nonneg k₁)
  · rw [div_lt_div_iff₀ (sq_pos_of_pos hk₁.1) (sq_pos_of_pos hk₂.1)]
    have hfactor :
        (4 * k₂ * Γ₀ - (kTB - 1) ^ 2) * k₁ ^ 2 - (4 * k₁ * Γ₀ - (kTB - 1) ^ 2) * k₂ ^ 2 =
          (k₂ - k₁) * (k₁ * ((kTB - 1) ^ 2 - 2 * Γ₀ * k₂) +
            k₂ * ((kTB - 1) ^ 2 - 2 * Γ₀ * k₁)) := by ring
    have h1 : 0 < (kTB - 1) ^ 2 - 2 * Γ₀ * k₁ := by linarith [hk₁.2.1]
    have h2 : 0 < (kTB - 1) ^ 2 - 2 * Γ₀ * k₂ := by linarith [hk₂.2.1]
    have hpos : 0 < (k₂ - k₁) * (k₁ * ((kTB - 1) ^ 2 - 2 * Γ₀ * k₂) +
        k₂ * ((kTB - 1) ^ 2 - 2 * Γ₀ * k₁)) :=
      mul_pos (sub_pos.mpr hlt) (add_pos (mul_pos hk₁.1 h2) (mul_pos hk₂.1 h1))
    linarith

/-- Specialization of `strictAntiOn_linearOscCount_kCR` to `kTB = 1`: strictly decreasing on all
of `(0, ∞)`. -/
theorem strictAntiOn_linearOscCount_kCR_at_one {g₀ Γ₀ : ℝ} (hΓ₀ : 0 < Γ₀)
    (hinit : 0 < 2 * g₀ + Γ₀) :
    StrictAntiOn (fun k ↦ linearOscCount 1 k g₀ Γ₀) (Ioi 0) :=
  (strictAntiOn_linearOscCount_kCR (kTB := 1) hΓ₀ hinit).mono fun k hk ↦ by
    have hk' : 0 < k := hk
    exact ⟨hk', by simp only [sub_self, zero_pow two_ne_zero]; positivity⟩

/-- Vanishing asymptotic limit `linearOscCount kTB kCR g₀ Γ₀ → 0` as `kCR → ∞`. -/
theorem tendsto_linearOscCount_kCR_atTop (kTB g₀ Γ₀ : ℝ) :
    Tendsto (fun k ↦ linearOscCount kTB k g₀ Γ₀) atTop (𝓝 0) := by
  set C : ℝ := |2 * g₀ + Γ₀| / (8 * Real.pi)
  set M : ℝ := (kTB - 1) ^ 2 + 4 * |Γ₀|
  have hlim : Tendsto (fun k : ℝ ↦ C * Real.sqrt (M / k)) atTop (𝓝 0) := by
    have hdiv : Tendsto (fun k : ℝ ↦ M / k) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    simpa only [Function.comp_def, Real.sqrt_zero, mul_zero] using
      (Real.continuous_sqrt.tendsto 0 |>.comp hdiv).const_mul C
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with k hk
  have hk_pos : 0 < k := lt_of_lt_of_le zero_lt_one hk
  rw [Real.norm_eq_abs, linearOscCount_apply, abs_div, abs_mul,
    abs_of_nonneg (Real.sqrt_nonneg _),
    abs_of_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) hk_pos)]
  have hrew : |2 * g₀ + Γ₀| * Real.sqrt |(kTB - 1) ^ 2 - 4 * k * Γ₀| / (8 * Real.pi * k) =
      C * Real.sqrt (|(kTB - 1) ^ 2 - 4 * k * Γ₀| / k ^ 2) := by
    rw [Real.sqrt_div (abs_nonneg _), Real.sqrt_sq hk_pos.le]; dsimp only [C]; ring
  rw [hrew]
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_)
    (div_nonneg (abs_nonneg _) (mul_pos (by norm_num) Real.pi_pos).le)
  have habs_le : |(kTB - 1) ^ 2 - 4 * k * Γ₀| ≤ M * k := by
    have h1 : |(kTB - 1) ^ 2 - 4 * k * Γ₀| ≤ |(kTB - 1) ^ 2| + |4 * k * Γ₀| := abs_sub _ _
    have h2 : |(kTB - 1) ^ 2| = (kTB - 1) ^ 2 := abs_of_nonneg (sq_nonneg _)
    have h3 : |4 * k * Γ₀| = 4 * k * |Γ₀| := by
      rw [abs_mul, abs_of_pos (mul_pos (by norm_num) hk_pos)]
    dsimp only [M]; nlinarith [sq_nonneg (kTB - 1)]
  rw [div_le_div_iff₀ (sq_pos_of_pos hk_pos) hk_pos]; nlinarith

end OscillationCount

/-! ### 6. Concrete Benchmark Evaluation at Figure Parameters -/

section Benchmark

/-- Exact benchmark evaluation at `kTB = 1`, `kCR = 1`, `g₀ = 3`, `Γ₀ = 20`:
discriminant `-80`, frequency `2 * √5`, period `π / √5`, approximate oscillation count
`13 * √5 / π`, particular affine solution `(-1 / 21) * t + 44 / 441`, and exact IVP solution
satisfying `α(0) = 0`, `α'(0) = 0`, and `α''(0) = 2`. -/
theorem benchmark_figure_linear_oscillation :
    linearDiscriminant 1 1 20 = -80 ∧
      linearOscFreq 1 1 20 = 2 * Real.sqrt 5 ∧
      linearOscPeriod 1 1 20 = Real.pi / Real.sqrt 5 ∧
      linearOscCount 1 1 3 20 = 13 * Real.sqrt 5 / Real.pi ∧
      linearParticularSlope 1 1 20 = -(1 / 21) ∧
      linearParticularIntercept 1 1 3 20 = 44 / 441 ∧
      IsLinearisedAlphaSol 1 1 3 20 (linearAlphaIVPSol 1 1 3 20) ∧
      linearAlphaIVPSol 1 1 3 20 0 = 0 ∧
      deriv (linearAlphaIVPSol 1 1 3 20) 0 = 0 ∧
      iteratedDeriv 2 (linearAlphaIVPSol 1 1 3 20) 0 = 2 := by
  have hΔ : linearDiscriminant 1 1 20 = -80 := by rw [linearDiscriminant_apply]; norm_num
  have hΔ_neg : linearDiscriminant 1 1 20 < 0 := by linarith
  have hsqrt80 : Real.sqrt 80 = 4 * Real.sqrt 5 := by
    rw [show (80 : ℝ) = 4 ^ 2 * 5 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have hfreq : linearOscFreq 1 1 20 = 2 * Real.sqrt 5 := by
    rw [linearOscFreq_apply, hΔ]; norm_num [hsqrt80]; ring
  have hper : linearOscPeriod 1 1 20 = Real.pi / Real.sqrt 5 := by
    rw [linearOscPeriod_apply, hfreq]; ring
  have hcnt : linearOscCount 1 1 3 20 = 13 * Real.sqrt 5 / Real.pi := by
    rw [linearOscCount_apply]; norm_num [hsqrt80]; ring
  have hslope : linearParticularSlope 1 1 20 = -(1 / 21) := by
    rw [linearParticularSlope_apply]; norm_num
  have hintercept : linearParticularIntercept 1 1 3 20 = 44 / 441 := by
    rw [linearParticularIntercept_apply, hslope]; norm_num
  refine ⟨hΔ, hfreq, hper, hcnt, hslope, hintercept,
    isLinearisedAlphaSol_linearAlphaIVPSol hΔ_neg,
    linearAlphaIVPSol_zero 1 1 3 20,
    deriv_linearAlphaIVPSol_zero hΔ_neg, ?_⟩
  rw [iteratedDeriv_two_linearAlphaIVPSol_zero hΔ_neg]; norm_num

end Benchmark

end Papers.arxiv_2208_14823

end
