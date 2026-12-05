module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Vanderbei, "Flat Map of a Sphere via
   Stress Minimization", arXiv:2204.02798 (v1), https://arxiv.org/abs/2204.02798. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Papers.arxiv_2204_02798.StressFunctional

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Homogeneous ODE, Regular Power Series, and Two-Sided Laurent Series

This module formalizes the homogeneous-ODE analysis in Section 4.2 of Vanderbei
(`arXiv:2204.02798v1`, lines 516–698): the product reduction `f = γ * g`, the trigonometric
substitution `γ(θ) = β(sin θ)` reducing the homogeneous ODE to
`x^2 (1 - x^2) β''(x) + x (1 - 2 x^2) β'(x) - β(x) = 0`, the regular power-series solution
`β_reg(x) = 2 x / (1 + √(1 - x^2))`, and the two-sided Laurent-series derivation of the singular
solution `β_sing(x) = 1 / x`.

## Main declarations

* `Papers.arxiv_2204_02798.betaOdeLhs`: homogeneous beta-ODE differential operator
  `x^2 (1 - x^2) β''(x) + x (1 - 2 x^2) β'(x) - β(x)`.
* `Papers.arxiv_2204_02798.product_ode_expansion` and
  `Papers.arxiv_2204_02798.beta_sin_homogeneous_ode`: product reduction `f = γ * g` and
  change of variable `γ(θ) = β(sin θ)`.
* `Papers.arxiv_2204_02798.regularBetaCoeff`, `Papers.arxiv_2204_02798.regularBeta`,
  `Papers.arxiv_2204_02798.regularBeta_hasSum`, and
  `Papers.arxiv_2204_02798.regularBeta_homogeneous_ode`: power-series expansion and ODE
  verification for `β_reg(x) = 2 x / (1 + √(1 - x^2))`.
* `Papers.arxiv_2204_02798.laurentRecurrenceCoeff`, `Papers.arxiv_2204_02798.betaOdeLhs_zpow`,
  `Papers.arxiv_2204_02798.betaOdeLhs_finset_sum`,
  `Papers.arxiv_2204_02798.betaOdeLhs_laurentSeries`, and
  `Papers.arxiv_2204_02798.laurentRecurrence_eq_zero_of_zero_one`: Laurent operator expansion,
  recurrence classification, and erratum check at `j = -1`.
* `Papers.arxiv_2204_02798.singularBeta`, `Papers.arxiv_2204_02798.regularHomogeneousProfile`,
  and `Papers.arxiv_2204_02798.singularHomogeneousProfile`: both homogeneous solutions in
  `x`- and `θ`-coordinates.

## Source correspondence & erratum

* `MinStressFlatMap.tex` (, Section 4.2, lines 516–698).
* Line 683 prints `(-1 + 1) a_{-1} = (-1 - 3) a_{-3}`; the exact recurrence `(j + 1) a_j =
  (j - 2) a_{j - 2}` at `j = -1` gives `(-1 + 1) a_{-1} = (-1 - 2) a_{-3}`, still forcing
  `a_{-3} = 0`.
-/

public section

namespace Papers.arxiv_2204_02798

open Set Filter

/-! ### 1. Product Reduction and `x = sin θ` Transformation -/

/-- Left-hand side of the transformed homogeneous ODE (`\eqref{beta_ode}`):
`x^2 (1 - x^2) β''(x) + x (1 - 2 x^2) β'(x) - β(x)`. -/
noncomputable def betaOdeLhs (β : ℝ → ℝ) (x : ℝ) : ℝ :=
  x ^ 2 * (1 - x ^ 2) * deriv (deriv β) x + x * (1 - 2 * x ^ 2) * deriv β x - β x

theorem betaOdeLhs_def (β : ℝ → ℝ) (x : ℝ) :
    betaOdeLhs β x =
      x ^ 2 * (1 - x ^ 2) * deriv (deriv β) x + x * (1 - 2 * x ^ 2) * deriv β x - β x := by
  unfold betaOdeLhs; rfl

@[simp, grind =]
theorem betaOdeLhs_apply (β : ℝ → ℝ) (x : ℝ) :
    betaOdeLhs β x =
      x ^ 2 * (1 - x ^ 2) * deriv (deriv β) x + x * (1 - 2 * x ^ 2) * deriv β x - β x :=
  betaOdeLhs_def β x

/-- Product-rule expansion of the Euler–Lagrange differential operator applied to `γ * g`. -/
theorem product_ode_expansion {γ g : ℝ → ℝ} {θ : ℝ}
    (hγ : ContDiffAt ℝ 2 γ θ) (hg : ContDiffAt ℝ 2 g θ) :
    Real.sin θ ^ 2 * deriv (deriv (fun t ↦ γ t * g t)) θ +
      Real.sin θ * Real.cos θ * deriv (fun t ↦ γ t * g t) θ - γ θ * g θ =
    Real.sin θ ^ 2 * γ θ * deriv (deriv g) θ +
      (2 * Real.sin θ ^ 2 * deriv γ θ + Real.sin θ * Real.cos θ * γ θ) * deriv g θ +
      (Real.sin θ ^ 2 * deriv (deriv γ) θ +
        Real.sin θ * Real.cos θ * deriv γ θ - γ θ) * g θ := by
  have hγ1 : ContDiffAt ℝ 1 (deriv γ) θ := hγ.derivWithin (by decide)
  have hg1 : ContDiffAt ℝ 1 (deriv g) θ := hg.derivWithin (by decide)
  have hγ_diff : DifferentiableAt ℝ γ θ := hγ.differentiableAt (by decide)
  have hg_diff : DifferentiableAt ℝ g θ := hg.differentiableAt (by decide)
  have hγ'_diff : DifferentiableAt ℝ (deriv γ) θ := hγ1.differentiableAt (by decide)
  have hg'_diff : DifferentiableAt ℝ (deriv g) θ := hg1.differentiableAt (by decide)
  have hd1 : deriv (fun t ↦ γ t * g t) θ = deriv γ θ * g θ + γ θ * deriv g θ :=
    (hγ_diff.hasDerivAt.mul hg_diff.hasDerivAt).deriv
  have hev : deriv (fun t ↦ γ t * g t) =ᶠ[nhds θ] fun t ↦ deriv γ t * g t + γ t * deriv g t := by
    filter_upwards [(hγ.eventually (by decide)).and (hg.eventually (by decide))] with t ⟨htγ, htg⟩
    exact ((htγ.differentiableAt (by decide)).hasDerivAt.mul
      (htg.differentiableAt (by decide)).hasDerivAt).deriv
  have hd2 : deriv (deriv (fun t ↦ γ t * g t)) θ =
      deriv (deriv γ) θ * g θ + 2 * deriv γ θ * deriv g θ + γ θ * deriv (deriv g) θ := by
    rw [Filter.EventuallyEq.deriv_eq hev]
    have hprod := (hγ'_diff.hasDerivAt.mul hg_diff.hasDerivAt).add
      (hγ_diff.hasDerivAt.mul hg'_diff.hasDerivAt)
    change deriv (deriv γ * g + γ * deriv g) θ = _
    rw [hprod.deriv]
    ring
  rw [hd1, hd2]
  ring

/-- Under `γ(θ) = β(sin θ)` with `x = sin θ`, the homogeneous ODE
`sin^2(θ) γ''(θ) + sin(θ) cos(θ) γ'(θ) - γ(θ) = 0` transforms into
`x^2 (1 - x^2) β''(x) + x (1 - 2 x^2) β'(x) - β(x) = 0`. -/
theorem beta_sin_homogeneous_ode {β : ℝ → ℝ} {θ : ℝ}
    (hβ : ContDiffAt ℝ 2 β (Real.sin θ)) :
    Real.sin θ ^ 2 * deriv (deriv (fun t ↦ β (Real.sin t))) θ +
      Real.sin θ * Real.cos θ * deriv (fun t ↦ β (Real.sin t)) θ - β (Real.sin θ) =
    Real.sin θ ^ 2 * (1 - Real.sin θ ^ 2) * deriv (deriv β) (Real.sin θ) +
      Real.sin θ * (1 - 2 * Real.sin θ ^ 2) * deriv β (Real.sin θ) - β (Real.sin θ) := by
  have hβ1 : ContDiffAt ℝ 1 (deriv β) (Real.sin θ) := hβ.derivWithin (by decide)
  have hβ_diff : DifferentiableAt ℝ β (Real.sin θ) := hβ.differentiableAt (by decide)
  have hβ'_diff : DifferentiableAt ℝ (deriv β) (Real.sin θ) := hβ1.differentiableAt (by decide)
  have hd1 : deriv (fun t ↦ β (Real.sin t)) θ = deriv β (Real.sin θ) * Real.cos θ :=
    (hβ_diff.hasDerivAt.comp θ (Real.hasDerivAt_sin θ)).deriv
  have hev : deriv (fun t ↦ β (Real.sin t)) =ᶠ[nhds θ]
      fun t ↦ deriv β (Real.sin t) * Real.cos t := by
    have hcont : ContinuousAt Real.sin θ := Real.continuous_sin.continuousAt
    filter_upwards [hcont.eventually (hβ.eventually (by decide))] with t htβ
    exact ((htβ.differentiableAt (by decide)).hasDerivAt.comp t (Real.hasDerivAt_sin t)).deriv
  have hd2 : deriv (deriv (fun t ↦ β (Real.sin t))) θ =
      deriv (deriv β) (Real.sin θ) * Real.cos θ ^ 2 - deriv β (Real.sin θ) * Real.sin θ := by
    rw [Filter.EventuallyEq.deriv_eq hev]
    have hcomp := hβ'_diff.hasDerivAt.comp θ (Real.hasDerivAt_sin θ)
    have hprod := hcomp.mul (Real.hasDerivAt_cos θ)
    change deriv (deriv β ∘ Real.sin * Real.cos) θ = _
    rw [hprod.deriv]
    simp only [Function.comp_apply]
    ring
  rw [hd1, hd2]
  have hcs : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
  calc
    Real.sin θ ^ 2 *
          (deriv (deriv β) (Real.sin θ) * Real.cos θ ^ 2 - deriv β (Real.sin θ) * Real.sin θ) +
        Real.sin θ * Real.cos θ * (deriv β (Real.sin θ) * Real.cos θ) -
      β (Real.sin θ)
    _ = Real.sin θ ^ 2 * Real.cos θ ^ 2 * deriv (deriv β) (Real.sin θ) +
        Real.sin θ * (Real.cos θ ^ 2 - Real.sin θ ^ 2) * deriv β (Real.sin θ) -
      β (Real.sin θ) := by ring
    _ = Real.sin θ ^ 2 * (1 - Real.sin θ ^ 2) * deriv (deriv β) (Real.sin θ) +
        Real.sin θ * (1 - 2 * Real.sin θ ^ 2) * deriv β (Real.sin θ) -
      β (Real.sin θ) := by rw [hcs]; ring

/-- Restates `beta_sin_homogeneous_ode` directly in terms of `betaOdeLhs`. -/
theorem beta_sin_homogeneous_ode_eq_betaOdeLhs {β : ℝ → ℝ} {θ : ℝ}
    (hβ : ContDiffAt ℝ 2 β (Real.sin θ)) :
    Real.sin θ ^ 2 * deriv (deriv (fun t ↦ β (Real.sin t))) θ +
      Real.sin θ * Real.cos θ * deriv (fun t ↦ β (Real.sin t)) θ - β (Real.sin θ) =
    betaOdeLhs β (Real.sin θ) := by
  rw [beta_sin_homogeneous_ode hβ, betaOdeLhs_apply]

/-! ### 2. Regular Power-Series Solution -/

/-- Power-series coefficients of the regular homogeneous solution `β_reg(x) = ∑_{j=0}^∞ a_j x^j`,
defined by `a_0 = 0`, `a_1 = 1`, and `a_{j + 2} = (j / (j + 3)) * a_j`. -/
noncomputable def regularBetaCoeff : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | j + 2 => ((j : ℝ) / ((j : ℝ) + 3)) * regularBetaCoeff j

@[simp, grind =]
theorem regularBetaCoeff_zero : regularBetaCoeff 0 = 0 := by
  unfold regularBetaCoeff; rfl

@[simp, grind =]
theorem regularBetaCoeff_one : regularBetaCoeff 1 = 1 := by
  unfold regularBetaCoeff; rfl

/-- Recurrence relation `a_{j + 2} = (((j + 2) - 2) / ((j + 2) + 1)) * a_j` for all `j : ℕ`. -/
theorem regularBetaCoeff_add_two (j : ℕ) :
    regularBetaCoeff (j + 2) =
      (((j : ℝ) + 2 - 2) / ((j : ℝ) + 2 + 1)) * regularBetaCoeff j := by
  have h : regularBetaCoeff (j + 2) = ((j : ℝ) / ((j : ℝ) + 3)) * regularBetaCoeff j := by
    simp [regularBetaCoeff]
  rw [h]
  ring

/-- All even-indexed coefficients of the regular power series vanish. -/
@[simp, grind =]
theorem regularBetaCoeff_two_mul (k : ℕ) : regularBetaCoeff (2 * k) = 0 := by
  induction k with
  | zero => exact regularBetaCoeff_zero
  | succ k ih =>
    have hidx : 2 * (k + 1) = 2 * k + 2 := by omega
    rw [hidx, regularBetaCoeff_add_two, ih, mul_zero]

/-- Regular homogeneous solution `β_reg(x) = 2 x / (1 + √(1 - x^2))`. -/
noncomputable def regularBeta (x : ℝ) : ℝ :=
  2 * x / (1 + Real.sqrt (1 - x ^ 2))

theorem regularBeta_def (x : ℝ) :
    regularBeta x = 2 * x / (1 + Real.sqrt (1 - x ^ 2)) := by
  unfold regularBeta; rfl

@[simp, grind =]
theorem regularBeta_apply (x : ℝ) :
    regularBeta x = 2 * x / (1 + Real.sqrt (1 - x ^ 2)) :=
  regularBeta_def x

theorem regularBeta_zero : regularBeta 0 = 0 := by
  simp [regularBeta_apply]

/-- Rationalized form `β_reg(x) = 2 (1 - √(1 - x^2)) / x` for `x ≠ 0` and `x^2 ≤ 1`. -/
theorem regularBeta_eq_two_sub_sqrt {x : ℝ} (hx0 : x ≠ 0) (hx : x ^ 2 ≤ 1) :
    regularBeta x = 2 * (1 - Real.sqrt (1 - x ^ 2)) / x := by
  rw [regularBeta_apply]
  have h1 : 0 ≤ 1 - x ^ 2 := by linarith
  have hden : 1 + Real.sqrt (1 - x ^ 2) ≠ 0 := by linarith [Real.sqrt_nonneg (1 - x ^ 2)]
  have hsq : Real.sqrt (1 - x ^ 2) ^ 2 = 1 - x ^ 2 := Real.sq_sqrt h1
  field_simp [hx0, hden]
  nlinarith

private theorem regularBetaCoeff_odd_eq_binomial (k : ℕ) :
    regularBetaCoeff (2 * k + 1) =
      (-2 : ℝ) * (-1 : ℝ) ^ (k + 1) * Ring.choose (1 / 2 : ℝ) (k + 1) := by
  induction k with
  | zero =>
    rw [mul_zero, zero_add, regularBetaCoeff_one]
    simp
  | succ k ih =>
    have hidx : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
    rw [hidx, regularBetaCoeff_add_two, ih]
    have hrec : ((k + 2 : ℕ) : ℝ) * Ring.choose (1 / 2 : ℝ) (k + 2) =
        ((1 / 2 : ℝ) - ((k + 1 : ℕ) : ℝ)) * Ring.choose (1 / 2 : ℝ) (k + 1) := by
      rw [Ring.choose_eq_smul, Ring.choose_eq_smul, descPochhammer_succ_right]
      simp only [Polynomial.smeval_mul, Polynomial.smeval_sub, Polynomial.smeval_X,
        Polynomial.smeval_natCast, smul_eq_mul, Nat.factorial_succ, Nat.cast_mul]
      have hfac : ((k + 1).factorial : ℝ) ≠ 0 := by positivity
      have hk2 : ((k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hfac, hk2]
      push_cast
      ring
    have hk2 : ((k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    have hchoose : Ring.choose (1 / 2 : ℝ) (k + 2) =
        (((1 / 2 : ℝ) - ((k + 1 : ℕ) : ℝ)) / ((k + 2 : ℕ) : ℝ)) *
          Ring.choose (1 / 2 : ℝ) (k + 1) := by
      rw [div_mul_eq_mul_div, eq_div_iff hk2]
      linarith
    rw [show k + 1 + 1 = k + 2 from rfl, hchoose, pow_succ]
    push_cast
    have hden : (2 * (k : ℝ) + 1 + 2 + 1) ≠ 0 := by positivity
    have hden' : ((k : ℝ) + 2) ≠ 0 := by positivity
    field_simp [hden, hden']
    ring

/-- The regular power series `∑_{j=0}^∞ regularBetaCoeff j * x^j` converges to
`regularBeta x = 2 x / (1 + √(1 - x^2))` for every `x ∈ (-1, 1)`. -/
theorem regularBeta_hasSum {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasSum (fun j : ℕ ↦ regularBetaCoeff j * x ^ j) (regularBeta x) := by
  by_cases hx0 : x = 0
  · subst hx0
    rw [regularBeta_zero]
    convert hasSum_zero (α := ℝ) (β := ℕ) using 1
    ext j
    cases j with
    | zero => simp
    | succ j => simp
  · have hsq_lt : x ^ 2 < 1 := by nlinarith [hx.1, hx.2]
    have hball : (-x ^ 2 : ℝ) ∈ Metric.eball (0 : ℝ) 1 := by
      simp only [Metric.mem_eball, dist_zero_right, edist_dist]
      rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg (sq_nonneg x)]
      exact ENNReal.ofReal_lt_one.mpr hsq_lt
    have hfps := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := (1 / 2 : ℝ))).hasSum hball
    simp only [zero_add] at hfps
    have hsqrt : (1 + -x ^ 2 : ℝ) ^ (1 / 2 : ℝ) = Real.sqrt (1 - x ^ 2) := by
      rw [← sub_eq_add_neg, Real.sqrt_eq_rpow]
    rw [hsqrt] at hfps
    have hterm : ∀ n : ℕ, binomialSeries ℝ (1 / 2 : ℝ) n (fun _ ↦ -x ^ 2) =
        Ring.choose (1 / 2 : ℝ) n * (-x ^ 2) ^ n := by
      intro n
      rw [binomialSeries_apply]
      simp
    have hfps' : HasSum (fun n : ℕ ↦ Ring.choose (1 / 2 : ℝ) n * (-x ^ 2) ^ n)
        (Real.sqrt (1 - x ^ 2)) := by
      simpa only [hterm] using hfps
    have hshift : HasSum (fun k : ℕ ↦ Ring.choose (1 / 2 : ℝ) (k + 1) * (-x ^ 2) ^ (k + 1))
        (Real.sqrt (1 - x ^ 2) - 1) := by
      have h0 : Ring.choose (1 / 2 : ℝ) 0 * (-x ^ 2) ^ 0 = 1 := by simp
      have hs := (hasSum_nat_add_iff' 1).mpr hfps'
      simpa [h0] using hs
    have hmul : HasSum
        (fun k : ℕ ↦ (-2 / x) * (Ring.choose (1 / 2 : ℝ) (k + 1) * (-x ^ 2) ^ (k + 1)))
        ((-2 / x) * (Real.sqrt (1 - x ^ 2) - 1)) :=
      hshift.mul_left (-2 / x)
    have hrhs : (-2 / x) * (Real.sqrt (1 - x ^ 2) - 1) = regularBeta x := by
      rw [regularBeta_eq_two_sub_sqrt hx0 (le_of_lt hsq_lt)]
      ring
    rw [hrhs] at hmul
    have hodd_eq : (fun k : ℕ ↦ (-2 / x) * (Ring.choose (1 / 2 : ℝ) (k + 1) * (-x ^ 2) ^ (k + 1))) =
        fun k : ℕ ↦ regularBetaCoeff (2 * k + 1) * x ^ (2 * k + 1) := by
      ext k
      rw [regularBetaCoeff_odd_eq_binomial k]
      have hneg : (-x ^ 2) ^ (k + 1) = (-1 : ℝ) ^ (k + 1) * (x ^ 2) ^ (k + 1) := by
        rw [show -x ^ 2 = (-1 : ℝ) * x ^ 2 by ring, mul_pow]
      rw [hneg, ← pow_mul]
      have hpow : x ^ (2 * (k + 1)) = x * x ^ (2 * k + 1) := by
        rw [← pow_succ']
        congr 1
      rw [hpow]
      field_simp [hx0]
    rw [hodd_eq] at hmul
    have hinj : Function.Injective (fun k : ℕ ↦ 2 * k + 1) := by
      intro a b hab
      dsimp only at hab
      omega
    refine (hinj.hasSum_iff ?_).mp hmul
    intro j hj
    rcases Nat.even_or_odd j with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [show k + k = 2 * k by omega, regularBetaCoeff_two_mul, zero_mul]
    · exact absurd ⟨k, rfl⟩ hj

private theorem hasDerivAt_regularBeta {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt regularBeta
      (2 / (Real.sqrt (1 - x ^ 2) * (1 + Real.sqrt (1 - x ^ 2)))) x := by
  have h1 : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hs_pos : 0 < Real.sqrt (1 - x ^ 2) := Real.sqrt_pos.mpr h1
  have hs_ne : Real.sqrt (1 - x ^ 2) ≠ 0 := ne_of_gt hs_pos
  have hden_ne : 1 + Real.sqrt (1 - x ^ 2) ≠ 0 := by linarith
  have hsq : Real.sqrt (1 - x ^ 2) ^ 2 = 1 - x ^ 2 := Real.sq_sqrt (le_of_lt h1)
  have hu : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-2 * x) x := by
    have h := (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_pow 2 x)
    refine h.congr_deriv ?_
    ring
  have hsqrt : HasDerivAt (fun t : ℝ ↦ Real.sqrt (1 - t ^ 2)) (-x / Real.sqrt (1 - x ^ 2)) x := by
    have h := hu.sqrt (ne_of_gt h1)
    refine h.congr_deriv ?_
    field_simp [hs_ne]
  have hnum : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 x := by
    simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
  have hden : HasDerivAt (fun t : ℝ ↦ 1 + Real.sqrt (1 - t ^ 2))
      (-x / Real.sqrt (1 - x ^ 2)) x :=
    hsqrt.const_add (1 : ℝ)
  have hdiv := hnum.div hden hden_ne
  refine (hdiv.congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ (regularBeta_apply t).symm)).congr_deriv ?_
  field_simp [hs_ne, hden_ne]
  nlinarith

/-- `regularBeta` is `C^∞` on `(-1, 1)`. -/
theorem contDiffAt_regularBeta {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    ContDiffAt ℝ ⊤ regularBeta x := by
  have h1 : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hden_ne : 1 + Real.sqrt (1 - x ^ 2) ≠ 0 := by linarith [Real.sqrt_pos.mpr h1]
  have hnum : ContDiffAt ℝ ⊤ (fun t : ℝ ↦ 2 * t) x := contDiffAt_const.mul contDiffAt_id
  have hsub : ContDiffAt ℝ ⊤ (fun t : ℝ ↦ 1 - t ^ 2) x :=
    contDiffAt_const.sub (contDiffAt_id.pow 2)
  have hsqrt : ContDiffAt ℝ ⊤ (fun t : ℝ ↦ Real.sqrt (1 - t ^ 2)) x :=
    hsub.sqrt (ne_of_gt h1)
  have hden : ContDiffAt ℝ ⊤ (fun t : ℝ ↦ 1 + Real.sqrt (1 - t ^ 2)) x :=
    contDiffAt_const.add hsqrt
  exact (hnum.div hden hden_ne).congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ (regularBeta_apply t).symm)

/-- The regular solution `β_reg(x) = 2 x / (1 + √(1 - x^2))` satisfies the homogeneous ODE
`betaOdeLhs regularBeta x = 0` on `(-1, 1)`. -/
theorem regularBeta_homogeneous_ode {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    betaOdeLhs regularBeta x = 0 := by
  have h1 : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hs_pos : 0 < Real.sqrt (1 - x ^ 2) := Real.sqrt_pos.mpr h1
  have hs_ne : Real.sqrt (1 - x ^ 2) ≠ 0 := ne_of_gt hs_pos
  have hden_ne : 1 + Real.sqrt (1 - x ^ 2) ≠ 0 := by linarith
  have hsq : Real.sqrt (1 - x ^ 2) ^ 2 = 1 - x ^ 2 := Real.sq_sqrt (le_of_lt h1)
  have hd1 : deriv regularBeta x = 2 / (Real.sqrt (1 - x ^ 2) * (1 + Real.sqrt (1 - x ^ 2))) :=
    (hasDerivAt_regularBeta hx).deriv
  have hev : deriv regularBeta =ᶠ[nhds x]
      fun t ↦ 2 / (Real.sqrt (1 - t ^ 2) * (1 + Real.sqrt (1 - t ^ 2))) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
    exact (hasDerivAt_regularBeta ht).deriv
  have hu : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-2 * x) x := by
    have h := (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_pow 2 x)
    refine h.congr_deriv ?_
    ring
  have hsqrt : HasDerivAt (fun t : ℝ ↦ Real.sqrt (1 - t ^ 2)) (-x / Real.sqrt (1 - x ^ 2)) x := by
    have h := hu.sqrt (ne_of_gt h1)
    refine h.congr_deriv ?_
    field_simp [hs_ne]
  have hprod : HasDerivAt (fun t : ℝ ↦ Real.sqrt (1 - t ^ 2) * (1 + Real.sqrt (1 - t ^ 2)))
      ((-x / Real.sqrt (1 - x ^ 2)) * (1 + 2 * Real.sqrt (1 - x ^ 2))) x := by
    have h := hsqrt.mul (hsqrt.const_add (1 : ℝ))
    refine h.congr_deriv ?_
    ring
  have hd2 : deriv (deriv regularBeta) x =
      2 * x * (1 + 2 * Real.sqrt (1 - x ^ 2)) /
        (Real.sqrt (1 - x ^ 2) ^ 3 * (1 + Real.sqrt (1 - x ^ 2)) ^ 2) := by
    rw [Filter.EventuallyEq.deriv_eq hev]
    have hdiv := (hasDerivAt_const x (2 : ℝ)).div hprod (mul_ne_zero hs_ne hden_ne)
    refine hdiv.deriv.trans ?_
    field_simp [hs_ne, hden_ne]
    ring
  rw [betaOdeLhs_apply, hd1, hd2, regularBeta_apply]
  set S : ℝ := Real.sqrt (1 - x ^ 2)
  have hS_ne : S ≠ 0 := hs_ne
  have hS_sq : S ^ 2 = 1 - x ^ 2 := hsq
  have hden_S : 1 + S ≠ 0 := hden_ne
  have hxsq : x ^ 2 = 1 - S ^ 2 := by linarith
  field_simp [hS_ne, hden_S]
  rw [hxsq]
  ring

/-- Regular homogeneous solution `γ₁(θ) = 2 sin θ / (1 + cos θ)` corresponding to the power
series `β_reg(x) = 2 x / (1 + √(1 - x^2))`. -/
noncomputable def regularHomogeneousProfile (θ : ℝ) : ℝ :=
  2 * Real.sin θ / (1 + Real.cos θ)

theorem regularHomogeneousProfile_def (θ : ℝ) :
    regularHomogeneousProfile θ = 2 * Real.sin θ / (1 + Real.cos θ) := by
  unfold regularHomogeneousProfile; rfl

@[simp, grind =]
theorem regularHomogeneousProfile_apply (θ : ℝ) :
    regularHomogeneousProfile θ = 2 * Real.sin θ / (1 + Real.cos θ) :=
  regularHomogeneousProfile_def θ

/-- On `[0, π / 2]`, substituting `x = sin θ` into `regularBeta` recovers
`regularHomogeneousProfile θ = 2 sin θ / (1 + cos θ)`. -/
theorem regularBeta_sin_eq {θ : ℝ} (hθ : θ ∈ northernInterval) :
    regularBeta (Real.sin θ) = regularHomogeneousProfile θ := by
  rw [regularBeta_apply, regularHomogeneousProfile_apply]
  have hcs : 1 - Real.sin θ ^ 2 = Real.cos θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
  rw [hcs, Real.sqrt_sq (cos_nonneg_of_mem_northernInterval hθ)]

theorem contDiffAt_regularHomogeneousProfile {θ : ℝ} (hθ : 1 + Real.cos θ ≠ 0) :
    ContDiffAt ℝ ⊤ regularHomogeneousProfile θ := by
  have hnum : ContDiffAt ℝ ⊤ (fun t ↦ 2 * Real.sin t) θ :=
    contDiffAt_const.mul Real.analyticAt_sin.contDiffAt
  have hden : ContDiffAt ℝ ⊤ (fun t ↦ 1 + Real.cos t) θ :=
    contDiffAt_const.add Real.analyticAt_cos.contDiffAt
  exact (hnum.div hden hθ).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)

/-- `regularHomogeneousProfile` solves the homogeneous ODE wherever `1 + cos θ ≠ 0`. -/
theorem regularHomogeneousProfile_homogeneous_ode {θ : ℝ} (hθ : 1 + Real.cos θ ≠ 0) :
    Real.sin θ ^ 2 * deriv (deriv regularHomogeneousProfile) θ +
      Real.sin θ * Real.cos θ * deriv regularHomogeneousProfile θ -
      regularHomogeneousProfile θ = 0 := by
  have h1 : ∀ t, 1 + Real.cos t ≠ 0 →
      HasDerivAt regularHomogeneousProfile (2 / (1 + Real.cos t)) t := by
    intro t ht
    have hd := ((Real.hasDerivAt_sin t).const_mul 2).div
      ((hasDerivAt_const t (1 : ℝ)).add (Real.hasDerivAt_cos t)) ht
    refine hd.congr_deriv ?_
    dsimp only [Pi.add_apply]
    have hcs : Real.sin t ^ 2 + Real.cos t ^ 2 = 1 := Real.sin_sq_add_cos_sq t
    field_simp [ht]
    linarith
  have hev : deriv regularHomogeneousProfile =ᶠ[nhds θ] fun t ↦ 2 / (1 + Real.cos t) := by
    have hcont : ContinuousAt (fun t ↦ 1 + Real.cos t) θ :=
      continuousAt_const.add Real.continuous_cos.continuousAt
    filter_upwards [hcont.eventually_ne hθ] with t ht
    exact (h1 t ht).deriv
  have hd2 : deriv (deriv regularHomogeneousProfile) θ =
      2 * Real.sin θ / (1 + Real.cos θ) ^ 2 := by
    rw [Filter.EventuallyEq.deriv_eq hev]
    have hd := (hasDerivAt_const θ (2 : ℝ)).div
      ((hasDerivAt_const θ (1 : ℝ)).add (Real.hasDerivAt_cos θ)) hθ
    refine hd.deriv.trans ?_
    dsimp only [Pi.add_apply]
    ring
  rw [hd2, (h1 θ hθ).deriv, regularHomogeneousProfile_apply]
  have hcs : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  field_simp [hθ]
  have hfac : Real.sin θ ^ 2 + Real.cos θ * (1 + Real.cos θ) - (1 + Real.cos θ) = 0 := by
    nlinarith
  rw [hfac]
  ring

/-- `regularHomogeneousProfile` solves the homogeneous ODE on `northernInterval`. -/
theorem regularHomogeneousProfile_homogeneous_ode_within {θ : ℝ} (hθ : θ ∈ northernInterval) :
    Real.sin θ ^ 2 *
        derivWithin (derivWithin regularHomogeneousProfile northernInterval) northernInterval θ +
      Real.sin θ * Real.cos θ * derivWithin regularHomogeneousProfile northernInterval θ -
      regularHomogeneousProfile θ = 0 := by
  have hcos : 1 + Real.cos θ ≠ 0 := by linarith [cos_nonneg_of_mem_northernInterval hθ]
  have hev : EqOn (derivWithin regularHomogeneousProfile northernInterval)
      (deriv regularHomogeneousProfile) northernInterval := by
    intro t ht
    have hct : 1 + Real.cos t ≠ 0 := by linarith [cos_nonneg_of_mem_northernInterval ht]
    exact ((contDiffAt_regularHomogeneousProfile hct).differentiableAt (by decide)).hasDerivAt
      |>.hasDerivWithinAt.derivWithin (uniqueDiffOn_northernInterval t ht)
  rw [derivWithin_congr hev (hev hθ), hev hθ]
  have hd1_diff : DifferentiableAt ℝ (deriv regularHomogeneousProfile) θ :=
    ((contDiffAt_regularHomogeneousProfile hcos).derivWithin (m := 1) (by decide)).differentiableAt
      (by decide)
  rw [hd1_diff.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_northernInterval θ hθ)]
  exact regularHomogeneousProfile_homogeneous_ode hcos

/-! ### 3. Two-Sided Laurent Series Recurrence and Operator Identity -/

/-- Coefficient of `x^j` after substituting a two-sided Laurent series `∑_{j=-∞}^∞ a_j x^j` into
`x^2 (1 - x^2) β''(x) + x (1 - 2 x^2) β'(x) - β(x)`. -/
def laurentRecurrenceCoeff (a : ℤ → ℝ) (j : ℤ) : ℝ :=
  ((j : ℝ) - 1) * (((j : ℝ) + 1) * a j - ((j : ℝ) - 2) * a (j - 2))

theorem laurentRecurrenceCoeff_def (a : ℤ → ℝ) (j : ℤ) :
    laurentRecurrenceCoeff a j =
      ((j : ℝ) - 1) * (((j : ℝ) + 1) * a j - ((j : ℝ) - 2) * a (j - 2)) := by
  unfold laurentRecurrenceCoeff; rfl

@[simp, grind =]
theorem laurentRecurrenceCoeff_apply (a : ℤ → ℝ) (j : ℤ) :
    laurentRecurrenceCoeff a j =
      ((j : ℝ) - 1) * (((j : ℝ) + 1) * a j - ((j : ℝ) - 2) * a (j - 2)) :=
  laurentRecurrenceCoeff_def a j

/-- Vanishing of the `j`-th Laurent series ODE coefficient holds iff `j = 1` or
`(j + 1) a_j = (j - 2) a_{j - 2}`. -/
theorem laurentRecurrenceCoeff_eq_zero_iff (a : ℤ → ℝ) (j : ℤ) :
    laurentRecurrenceCoeff a j = 0 ↔
      j = 1 ∨ ((j : ℝ) + 1) * a j = ((j : ℝ) - 2) * a (j - 2) := by
  rw [laurentRecurrenceCoeff_def, mul_eq_zero, sub_eq_zero, sub_eq_zero, Int.cast_eq_one]

/-- Exact recurrence at `j = -1`: `laurentRecurrenceCoeff a (-1) = 0` iff
`(-1 + 1) a_{-1} = (-1 - 2) a_{-3}`. -/
theorem laurentRecurrenceCoeff_neg_one_iff (a : ℤ → ℝ) :
    laurentRecurrenceCoeff a (-1) = 0 ↔
      ((-1 : ℝ) + 1) * a (-1) = ((-1 : ℝ) - 2) * a (-3) := by
  rw [laurentRecurrenceCoeff_eq_zero_iff]
  constructor
  · rintro (h1 | h2)
    · omega
    · simpa [show (-1 : ℤ) - 2 = -3 by omega] using h2
  · intro h
    exact Or.inr (by simpa [show (-1 : ℤ) - 2 = -3 by omega] using h)

/-- Verification of the arithmetic typo on line 683 of the source paper: the exact coefficient on
`a_{-3}` is `-1 - 2 = -3`, not `-1 - 3 = -4`. -/
theorem laurentRecurrenceCoeff_neg_one_rhs_ne :
    ((-1 : ℝ) - 2) ≠ (-1 : ℝ) - 3 := by
  norm_num

/-- In any Laurent solution of the homogeneous ODE, `a_{-3} = 0` regardless of `a_{-1}`, because
the recurrence at `j = -1` reads `0 * a_{-1} = -3 * a_{-3}`. -/
theorem laurentRecurrence_neg_three_eq_zero {a : ℤ → ℝ}
    (ha : ∀ j : ℤ, laurentRecurrenceCoeff a j = 0) :
    a (-3) = 0 := by
  have h := (laurentRecurrenceCoeff_neg_one_iff a).mp (ha (-1))
  norm_num at h
  exact h

/-- Extending `regularBetaCoeff` by zero on negative integers yields a solution to the Laurent
recurrence for every `j : ℤ`. -/
theorem laurentRecurrenceCoeff_regularBetaCoeff (j : ℤ) :
    laurentRecurrenceCoeff (fun k : ℤ ↦ if 0 ≤ k then regularBetaCoeff k.toNat else 0) j = 0 := by
  rw [laurentRecurrenceCoeff_eq_zero_iff]
  by_cases hj1 : j = 1
  · exact Or.inl hj1
  · right
    by_cases hj2 : 2 ≤ j
    · have hj0 : 0 ≤ j := by omega
      have hjm2 : 0 ≤ j - 2 := by omega
      simp only [hj0, hjm2, ↓reduceIte]
      have htoNat : j.toNat = (j - 2).toNat + 2 := by omega
      rw [htoNat, regularBetaCoeff_add_two]
      have hcast : ((j - 2).toNat : ℝ) = (j : ℝ) - 2 := by
        exact_mod_cast (show ((j - 2).toNat : ℤ) = j - 2 by omega)
      rw [hcast]
      have hden : ((j : ℝ) - 2 + 2 + 1) ≠ 0 := by
        have : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj2
        linarith
      field_simp [hden]
      ring
    · by_cases hj0 : j = 0
      · subst hj0
        simp
      · have hneg : ¬ (0 ≤ j) := by omega
        have hneg2 : ¬ (0 ≤ j - 2) := by omega
        simp only [hneg, hneg2, ↓reduceIte, mul_zero]

/-- Action of `betaOdeLhs` on a single Laurent monomial `t ↦ t ^ j` for `x ≠ 0`. -/
theorem betaOdeLhs_zpow {x : ℝ} (hx : x ≠ 0) (j : ℤ) :
    betaOdeLhs (fun t ↦ t ^ j) x =
      ((j : ℝ) - 1) * ((j : ℝ) + 1) * x ^ j - (j : ℝ) * ((j : ℝ) + 1) * x ^ (j + 2) := by
  have hd1 : ∀ t ≠ 0, HasDerivAt (fun s : ℝ ↦ s ^ j) ((j : ℝ) * t ^ (j - 1)) t :=
    fun t ht ↦ hasDerivAt_zpow j t (Or.inl ht)
  have hev : deriv (fun s : ℝ ↦ s ^ j) =ᶠ[nhds x] fun t ↦ (j : ℝ) * t ^ (j - 1) := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hx] with t ht
    exact (hd1 t ht).deriv
  have hd2 : deriv (deriv (fun s : ℝ ↦ s ^ j)) x =
      (j : ℝ) * ((j : ℝ) - 1) * x ^ (j - 2) := by
    rw [Filter.EventuallyEq.deriv_eq hev]
    have h := (hasDerivAt_zpow (j - 1) x (Or.inl hx)).const_mul (j : ℝ)
    refine h.deriv.trans ?_
    have hsub : j - 1 - 1 = j - 2 := by omega
    rw [hsub]
    push_cast
    ring
  rw [betaOdeLhs_apply, (hd1 x hx).deriv, hd2]
  have hp2 : x ^ 2 * x ^ (j - 2) = x ^ j := by
    rw [← zpow_natCast x 2, ← zpow_add₀ hx]
    congr 1; omega
  have hp4 : x ^ 4 * x ^ (j - 2) = x ^ (j + 2) := by
    rw [← zpow_natCast x 4, ← zpow_add₀ hx]
    congr 1; omega
  have hp1 : x * x ^ (j - 1) = x ^ j := by
    rw [zpow_sub_one₀ hx]
    field_simp [hx]
  have hp3 : x ^ 3 * x ^ (j - 1) = x ^ (j + 2) := by
    rw [← zpow_natCast x 3, ← zpow_add₀ hx]
    congr 1; omega
  calc
    x ^ 2 * (1 - x ^ 2) * ((j : ℝ) * ((j : ℝ) - 1) * x ^ (j - 2)) +
        x * (1 - 2 * x ^ 2) * ((j : ℝ) * x ^ (j - 1)) - x ^ j
      = (j : ℝ) * ((j : ℝ) - 1) * (x ^ 2 * x ^ (j - 2)) -
          (j : ℝ) * ((j : ℝ) - 1) * (x ^ 4 * x ^ (j - 2)) +
          (j : ℝ) * (x * x ^ (j - 1)) - 2 * (j : ℝ) * (x ^ 3 * x ^ (j - 1)) - x ^ j := by ring
    _ = (j : ℝ) * ((j : ℝ) - 1) * x ^ j - (j : ℝ) * ((j : ℝ) - 1) * x ^ (j + 2) +
          (j : ℝ) * x ^ j - 2 * (j : ℝ) * x ^ (j + 2) - x ^ j := by rw [hp2, hp4, hp1, hp3]
    _ = ((j : ℝ) - 1) * ((j : ℝ) + 1) * x ^ j - (j : ℝ) * ((j : ℝ) + 1) * x ^ (j + 2) := by ring

/-- Action of `betaOdeLhs` on any finite Laurent polynomial `∑ j ∈ s, a j * t ^ j` for `x ≠ 0`,
expressed via `laurentRecurrenceCoeff` on `s ∪ s.image (· + 2)`. -/
theorem betaOdeLhs_finset_sum (s : Finset ℤ) (a : ℤ → ℝ) {x : ℝ} (hx : x ≠ 0) :
    betaOdeLhs (fun t ↦ ∑ j ∈ s, a j * t ^ j) x =
      ∑ j ∈ s ∪ s.image (· + 2),
        laurentRecurrenceCoeff (fun k ↦ if k ∈ s then a k else 0) j * x ^ j := by
  have hd1 : ∀ t ≠ 0, HasDerivAt (fun u : ℝ ↦ ∑ j ∈ s, a j * u ^ j)
      (∑ j ∈ s, a j * ((j : ℝ) * t ^ (j - 1))) t := by
    intro t ht
    simpa using HasDerivAt.fun_sum (u := s)
      (fun j _ ↦ (hasDerivAt_zpow j t (Or.inl ht)).const_mul (a j))
  have hev : deriv (fun u : ℝ ↦ ∑ j ∈ s, a j * u ^ j) =ᶠ[nhds x]
      fun t ↦ ∑ j ∈ s, a j * ((j : ℝ) * t ^ (j - 1)) := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hx] with t ht
    exact (hd1 t ht).deriv
  have hd2 : deriv (deriv (fun u : ℝ ↦ ∑ j ∈ s, a j * u ^ j)) x =
      ∑ j ∈ s, a j * ((j : ℝ) * ((j : ℝ) - 1) * x ^ (j - 2)) := by
    rw [Filter.EventuallyEq.deriv_eq hev]
    have h := HasDerivAt.fun_sum (u := s) (fun j _ ↦
      ((hasDerivAt_zpow (j - 1) x (Or.inl hx)).const_mul (j : ℝ)).const_mul (a j))
    refine h.deriv.trans ?_
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show j - 1 - 1 = j - 2 by omega]
    push_cast
    ring
  rw [betaOdeLhs_apply, (hd1 x hx).deriv, hd2, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  have hterm : ∀ j ∈ s,
      x ^ 2 * (1 - x ^ 2) * (a j * ((j : ℝ) * ((j : ℝ) - 1) * x ^ (j - 2))) +
        x * (1 - 2 * x ^ 2) * (a j * ((j : ℝ) * x ^ (j - 1))) - a j * x ^ j =
      a j * (((j : ℝ) - 1) * ((j : ℝ) + 1) * x ^ j) -
        a j * ((j : ℝ) * ((j : ℝ) + 1) * x ^ (j + 2)) := by
    intro j _
    have hmon := betaOdeLhs_zpow hx j
    rw [betaOdeLhs_apply] at hmon
    have hd1j : deriv (fun t : ℝ ↦ t ^ j) x = (j : ℝ) * x ^ (j - 1) :=
      (hasDerivAt_zpow j x (Or.inl hx)).deriv
    have hd2j : deriv (deriv (fun t : ℝ ↦ t ^ j)) x = (j : ℝ) * ((j : ℝ) - 1) * x ^ (j - 2) := by
      have hevj : deriv (fun t : ℝ ↦ t ^ j) =ᶠ[nhds x] fun t ↦ (j : ℝ) * t ^ (j - 1) := by
        filter_upwards [isOpen_compl_singleton.mem_nhds hx] with t ht
        exact (hasDerivAt_zpow j t (Or.inl ht)).deriv
      rw [Filter.EventuallyEq.deriv_eq hevj]
      have h := (hasDerivAt_zpow (j - 1) x (Or.inl hx)).const_mul (j : ℝ)
      refine h.deriv.trans ?_
      rw [show j - 1 - 1 = j - 2 by omega]
      push_cast
      ring
    rw [hd1j, hd2j] at hmon
    linear_combination a j * hmon
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
  let a' : ℤ → ℝ := fun k ↦ if k ∈ s then a k else 0
  have hsum1 : ∑ j ∈ s, a j * (((j : ℝ) - 1) * ((j : ℝ) + 1) * x ^ j) =
      ∑ j ∈ s ∪ s.image (· + 2), a' j * (((j : ℝ) - 1) * ((j : ℝ) + 1) * x ^ j) := by
    have hsub : ∑ j ∈ s, a' j * (((j : ℝ) - 1) * ((j : ℝ) + 1) * x ^ j) =
        ∑ j ∈ s ∪ s.image (· + 2), a' j * (((j : ℝ) - 1) * ((j : ℝ) + 1) * x ^ j) := by
      refine Finset.sum_subset Finset.subset_union_left fun j _ hj ↦ ?_
      simp [a', hj]
    rw [← hsub]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp [a', hj]
  have hsum2 : ∑ j ∈ s, a j * ((j : ℝ) * ((j : ℝ) + 1) * x ^ (j + 2)) =
      ∑ j ∈ s ∪ s.image (· + 2), a' (j - 2) * (((j : ℝ) - 2) * ((j : ℝ) - 1) * x ^ j) := by
    have hbij : ∑ j ∈ s, a j * ((j : ℝ) * ((j : ℝ) + 1) * x ^ (j + 2)) =
        ∑ k ∈ s.image (· + 2), a' (k - 2) * (((k : ℝ) - 2) * ((k : ℝ) - 1) * x ^ k) := by
      rw [Finset.sum_image (by intro i _ j _ hij; dsimp only at hij; omega)]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp only [a', show j + 2 - 2 = j by omega, hj, ↓reduceIte]
      push_cast
      ring
    rw [hbij]
    refine Finset.sum_subset Finset.subset_union_right fun k _ hk ↦ ?_
    have hnot : k - 2 ∉ s := fun hmem ↦ hk (Finset.mem_image.mpr ⟨k - 2, hmem, by omega⟩)
    simp [a', hnot]
  rw [hsum1, hsum2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [laurentRecurrenceCoeff_apply]
  ring

/-- Simplified finite Laurent polynomial identity when `a` vanishes outside `s`. -/
theorem betaOdeLhs_finset_sum_of_support {s : Finset ℤ} {a : ℤ → ℝ}
    (hsupp : ∀ j ∉ s, a j = 0) {x : ℝ} (hx : x ≠ 0) :
    betaOdeLhs (fun t ↦ ∑ j ∈ s, a j * t ^ j) x =
      ∑ j ∈ s ∪ s.image (· + 2), laurentRecurrenceCoeff a j * x ^ j := by
  rw [betaOdeLhs_finset_sum s a hx]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have heq : (fun k ↦ if k ∈ s then a k else 0) = a := by
    ext k
    by_cases hk : k ∈ s
    · simp [hk]
    · simp [hk, hsupp k hk]
  rw [heq]

private theorem exists_bound_nat_sq_mul_pow {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ((n : ℝ) ^ 2 + (n : ℝ) + 1) * q ^ n ≤ C := by
  have ht2 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * q ^ n) atTop (nhds 0) :=
    tendsto_pow_const_mul_const_pow_of_lt_one 2 hq0 hq1
  have ht1 : Tendsto (fun n : ℕ ↦ (n : ℝ) * q ^ n) atTop (nhds 0) := by
    simpa using tendsto_pow_const_mul_const_pow_of_lt_one 1 hq0 hq1
  have ht0 : Tendsto (fun n : ℕ ↦ q ^ n) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1
  have hsum : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ 2 + (n : ℝ) + 1) * q ^ n) atTop (nhds 0) := by
    have h := (ht2.add ht1).add ht0
    simp only [add_zero] at h
    refine h.congr fun n ↦ ?_
    ring
  rcases hsum.bddAbove_range with ⟨C, hC⟩
  refine ⟨max C 0, le_max_right _ _, fun n ↦ le_trans (hC ⟨n, rfl⟩) (le_max_left _ _)⟩

private theorem zpow_abs_bound_on_annulus {r₁ r₂ s₁ s₂ : ℝ}
    (hr₁ : 0 < r₁) (hs₁ : r₁ < s₁) (hs12 : s₁ ≤ s₂) (hs₂ : s₂ < r₂) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, s₁ ≤ |t| → |t| ≤ s₂ → ∀ j : ℤ,
      (|(j : ℝ)| ^ 2 + |(j : ℝ)| + 1) * |t| ^ j ≤ M * (r₁ ^ j + r₂ ^ j) := by
  have hs₁_pos : 0 < s₁ := lt_trans hr₁ hs₁
  have hs₂_pos : 0 < s₂ := lt_of_lt_of_le hs₁_pos hs12
  have hr₂ : 0 < r₂ := lt_trans hs₂_pos hs₂
  rcases exists_bound_nat_sq_mul_pow (q := s₂ / r₂) (by positivity) ((div_lt_one hr₂).mpr hs₂) with
    ⟨C₂, hC₂_nonneg, hC₂⟩
  rcases exists_bound_nat_sq_mul_pow (q := r₁ / s₁) (by positivity) ((div_lt_one hs₁_pos).mpr hs₁)
    with ⟨C₁, hC₁_nonneg, hC₁⟩
  refine ⟨max C₁ C₂, le_trans hC₁_nonneg (le_max_left _ _), fun t ht₁ ht₂ j ↦ ?_⟩
  by_cases hj : 0 ≤ j
  · lift j to ℕ using hj
    have hpow : |t| ^ (j : ℤ) ≤ s₂ ^ j := by
      rw [zpow_natCast]
      exact pow_le_pow_left₀ (abs_nonneg t) ht₂ j
    have hdiv : s₂ ^ j = (s₂ / r₂) ^ j * r₂ ^ j := by
      rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero j (ne_of_gt hr₂))]
    have habs : |((j : ℤ) : ℝ)| = (j : ℝ) := by simp
    rw [habs]
    calc
      ((j : ℝ) ^ 2 + (j : ℝ) + 1) * |t| ^ (j : ℤ)
        ≤ ((j : ℝ) ^ 2 + (j : ℝ) + 1) * ((s₂ / r₂) ^ j * r₂ ^ j) := by
          rw [← hdiv]
          exact mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = (((j : ℝ) ^ 2 + (j : ℝ) + 1) * (s₂ / r₂) ^ j) * r₂ ^ (j : ℤ) := by
          rw [zpow_natCast]; ring
      _ ≤ C₂ * r₂ ^ (j : ℤ) :=
          mul_le_mul_of_nonneg_right (hC₂ j) (zpow_nonneg (le_of_lt hr₂) _)
      _ ≤ max C₁ C₂ * r₂ ^ (j : ℤ) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (zpow_nonneg (le_of_lt hr₂) _)
      _ ≤ max C₁ C₂ * (r₁ ^ (j : ℤ) + r₂ ^ (j : ℤ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (le_trans hC₁_nonneg (le_max_left _ _))
          linarith [zpow_nonneg (le_of_lt hr₁) (j : ℤ)]
  · push Not at hj
    set m : ℕ := (-j).toNat
    have hjm : j = -(m : ℤ) := by omega
    rw [hjm]
    have hpow : |t| ^ (-(m : ℤ)) ≤ s₁ ^ (-(m : ℤ)) := by
      rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
      exact inv_anti₀ (pow_pos hs₁_pos m) (pow_le_pow_left₀ (le_of_lt hs₁_pos) ht₁ m)
    have hdiv : s₁ ^ (-(m : ℤ)) = (r₁ / s₁) ^ m * r₁ ^ (-(m : ℤ)) := by
      rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, div_pow]
      field_simp [ne_of_gt hs₁_pos, ne_of_gt hr₁]
    have habs : |((-(m : ℤ) : ℤ) : ℝ)| = (m : ℝ) := by simp
    rw [habs]
    calc
      ((m : ℝ) ^ 2 + (m : ℝ) + 1) * |t| ^ (-(m : ℤ))
        ≤ ((m : ℝ) ^ 2 + (m : ℝ) + 1) * ((r₁ / s₁) ^ m * r₁ ^ (-(m : ℤ))) := by
          rw [← hdiv]
          exact mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = (((m : ℝ) ^ 2 + (m : ℝ) + 1) * (r₁ / s₁) ^ m) * r₁ ^ (-(m : ℤ)) := by ring
      _ ≤ C₁ * r₁ ^ (-(m : ℤ)) :=
          mul_le_mul_of_nonneg_right (hC₁ m) (zpow_nonneg (le_of_lt hr₁) _)
      _ ≤ max C₁ C₂ * r₁ ^ (-(m : ℤ)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (zpow_nonneg (le_of_lt hr₁) _)
      _ ≤ max C₁ C₂ * (r₁ ^ (-(m : ℤ)) + r₂ ^ (-(m : ℤ))) := by
          refine mul_le_mul_of_nonneg_left ?_ (le_trans hC₁_nonneg (le_max_left _ _))
          linarith [zpow_nonneg (le_of_lt hr₂) (-(m : ℤ))]

/-- Action of `betaOdeLhs` on any two-sided Laurent series `β(t) = ∑' j : ℤ, a j * t ^ j`
converging absolutely on an annulus `r₁ < |x| < r₂` (`0 < r₁`), matching the formal termwise
expansion `∑' j : ℤ, laurentRecurrenceCoeff a j * x ^ j` from lines 658–671. -/
theorem betaOdeLhs_laurentSeries {a : ℤ → ℝ} (r₁ r₂ x : ℝ)
    (hr₁ : 0 < r₁) (hx₁ : r₁ < |x|) (hx₂ : |x| < r₂)
    (h1 : Summable fun j : ℤ ↦ |a j| * r₁ ^ j)
    (h2 : Summable fun j : ℤ ↦ |a j| * r₂ ^ j) :
    betaOdeLhs (fun t ↦ ∑' j : ℤ, a j * t ^ j) x =
      ∑' j : ℤ, laurentRecurrenceCoeff a j * x ^ j := by
  have hx : x ≠ 0 := by
    intro h0; subst h0; simp at hx₁; linarith
  let s₁ : ℝ := (r₁ + |x|) / 2
  let s₂ : ℝ := (|x| + r₂) / 2
  have hrs₁ : r₁ < s₁ := by dsimp only [s₁]; linarith
  have hs₁x : s₁ < |x| := by dsimp only [s₁]; linarith
  have hxs₂ : |x| < s₂ := by dsimp only [s₂]; linarith
  have hs₂r : s₂ < r₂ := by dsimp only [s₂]; linarith
  have hs₁_pos : 0 < s₁ := lt_trans hr₁ hrs₁
  let δ : ℝ := min (|x| - s₁) (s₂ - |x|)
  have hδ : 0 < δ := lt_min (by linarith) (by linarith)
  let U : Set ℝ := Ioo (x - δ) (x + δ)
  have hxU : x ∈ U := ⟨by linarith, by linarith⟩
  have hU_open : IsOpen U := isOpen_Ioo
  have hU_pre : IsPreconnected U := isPreconnected_Ioo
  have hU_ann : ∀ t ∈ U, s₁ ≤ |t| ∧ |t| ≤ s₂ := by
    intro t ht
    have hdiff : |t - x| < δ := by
      rw [abs_lt]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h1' : |x| - |t| ≤ |t - x| := by
      have := abs_sub_abs_le_abs_sub x t
      rwa [abs_sub_comm] at this
    have h2' : |t| - |x| ≤ |t - x| := abs_sub_abs_le_abs_sub t x
    exact ⟨by linarith [min_le_left (|x| - s₁) (s₂ - |x|)],
      by linarith [min_le_right (|x| - s₁) (s₂ - |x|)]⟩
  have hU_ne : ∀ t ∈ U, t ≠ 0 := by
    intro t ht h0
    have := (hU_ann t ht).1
    rw [h0, abs_zero] at this
    linarith
  rcases zpow_abs_bound_on_annulus hr₁ hrs₁ (le_of_lt (lt_trans hs₁x hxs₂)) hs₂r with
    ⟨M, _, hM_all⟩
  have hM : ∀ t ∈ U, ∀ j : ℤ,
      (|(j : ℝ)| ^ 2 + |(j : ℝ)| + 1) * |t| ^ j ≤ M * (r₁ ^ j + r₂ ^ j) :=
    fun t ht j ↦ hM_all t (hU_ann t ht).1 (hU_ann t ht).2 j
  have hsum_maj : Summable fun j : ℤ ↦ |a j| * (r₁ ^ j + r₂ ^ j) := by
    simpa [mul_add] using h1.add h2
  have hmaj_scale : ∀ c : ℝ, Summable fun j : ℤ ↦ (c * M) * (|a j| * (r₁ ^ j + r₂ ^ j)) :=
    fun c ↦ hsum_maj.mul_left (c * M)
  have h0_bound : ∀ t ∈ U, ∀ j : ℤ,
      ‖a j * t ^ j‖ ≤ M * (|a j| * (r₁ ^ j + r₂ ^ j)) := by
    intro t ht j
    rw [Real.norm_eq_abs, abs_mul, abs_zpow]
    have hle : |t| ^ j ≤ (|(j : ℝ)| ^ 2 + |(j : ℝ)| + 1) * |t| ^ j := by
      have hge1 : (1 : ℝ) ≤ |(j : ℝ)| ^ 2 + |(j : ℝ)| + 1 := by
        linarith [sq_nonneg |(j : ℝ)|, abs_nonneg (j : ℝ)]
      exact le_mul_of_one_le_left (zpow_nonneg (abs_nonneg t) j) hge1
    calc
      |a j| * |t| ^ j ≤ |a j| * ((|(j : ℝ)| ^ 2 + |(j : ℝ)| + 1) * |t| ^ j) :=
        mul_le_mul_of_nonneg_left hle (abs_nonneg _)
      _ ≤ |a j| * (M * (r₁ ^ j + r₂ ^ j)) :=
        mul_le_mul_of_nonneg_left (hM t ht j) (abs_nonneg _)
      _ = M * (|a j| * (r₁ ^ j + r₂ ^ j)) := by ring
  have h1_bound : ∀ t ∈ U, ∀ j : ℤ,
      ‖a j * ((j : ℝ) * t ^ (j - 1))‖ ≤ (s₁⁻¹ * M) * (|a j| * (r₁ ^ j + r₂ ^ j)) := by
    intro t ht j
    have ht_ne : t ≠ 0 := hU_ne t ht
    have ht1 : s₁ ≤ |t| := (hU_ann t ht).1
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_zpow, zpow_sub_one₀ (abs_ne_zero.mpr ht_ne)]
    have hinv : |t|⁻¹ ≤ s₁⁻¹ := inv_anti₀ hs₁_pos ht1
    have hle : |(j : ℝ)| ≤ |(j : ℝ)| ^ 2 + |(j : ℝ)| + 1 := by linarith [sq_nonneg |(j : ℝ)|]
    calc
      |a j| * (|(j : ℝ)| * (|t| ^ j * |t|⁻¹))
        = |t|⁻¹ * (|a j| * (|(j : ℝ)| * |t| ^ j)) := by ring
      _ ≤ s₁⁻¹ * (|a j| * ((|(j : ℝ)| ^ 2 + |(j : ℝ)| + 1) * |t| ^ j)) := by
          refine mul_le_mul hinv ?_ (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hle (zpow_nonneg (abs_nonneg t) j)) (abs_nonneg _)
      _ ≤ s₁⁻¹ * (|a j| * (M * (r₁ ^ j + r₂ ^ j))) := by
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hM t ht j) (abs_nonneg _))
            (by positivity)
      _ = (s₁⁻¹ * M) * (|a j| * (r₁ ^ j + r₂ ^ j)) := by ring
  have h2_bound : ∀ t ∈ U, ∀ j : ℤ,
      ‖a j * ((j : ℝ) * ((j : ℝ) - 1) * t ^ (j - 2))‖ ≤
        ((s₁ ^ 2)⁻¹ * M) * (|a j| * (r₁ ^ j + r₂ ^ j)) := by
    intro t ht j
    have ht_ne : t ≠ 0 := hU_ne t ht
    have ht1 : s₁ ≤ |t| := (hU_ann t ht).1
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_zpow]
    have hpow2 : |t| ^ (j - 2) = |t| ^ j * (|t| ^ 2)⁻¹ := by
      rw [zpow_sub₀ (abs_ne_zero.mpr ht_ne), zpow_two, div_eq_mul_inv, sq]
    rw [hpow2]
    have hinv : (|t| ^ 2)⁻¹ ≤ (s₁ ^ 2)⁻¹ :=
      inv_anti₀ (pow_pos hs₁_pos 2) (pow_le_pow_left₀ (le_of_lt hs₁_pos) ht1 2)
    have hle : |(j : ℝ)| * |(j : ℝ) - 1| ≤ |(j : ℝ)| ^ 2 + |(j : ℝ)| + 1 := by
      have htri : |(j : ℝ) - 1| ≤ |(j : ℝ)| + 1 := by
        simpa [sub_eq_add_neg] using abs_add_le (j : ℝ) (-1)
      nlinarith [abs_nonneg (j : ℝ)]
    calc
      |a j| * (|(j : ℝ)| * |(j : ℝ) - 1| * (|t| ^ j * (|t| ^ 2)⁻¹))
        = (|t| ^ 2)⁻¹ * (|a j| * (|(j : ℝ)| * |(j : ℝ) - 1| * |t| ^ j)) := by ring
      _ ≤ (s₁ ^ 2)⁻¹ * (|a j| * ((|(j : ℝ)| ^ 2 + |(j : ℝ)| + 1) * |t| ^ j)) := by
          refine mul_le_mul hinv ?_ (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hle (zpow_nonneg (abs_nonneg t) j)) (abs_nonneg _)
      _ ≤ (s₁ ^ 2)⁻¹ * (|a j| * (M * (r₁ ^ j + r₂ ^ j))) := by
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hM t ht j) (abs_nonneg _))
            (by positivity)
      _ = ((s₁ ^ 2)⁻¹ * M) * (|a j| * (r₁ ^ j + r₂ ^ j)) := by ring
  have hsum0 : Summable fun j : ℤ ↦ a j * x ^ j :=
    Summable.of_norm_bounded (hsum_maj.mul_left M) (h0_bound x hxU)
  have hsum1 : Summable fun j : ℤ ↦ a j * ((j : ℝ) * x ^ (j - 1)) :=
    Summable.of_norm_bounded (hmaj_scale s₁⁻¹) (h1_bound x hxU)
  have hsum2 : Summable fun j : ℤ ↦ a j * ((j : ℝ) * ((j : ℝ) - 1) * x ^ (j - 2)) :=
    Summable.of_norm_bounded (hmaj_scale (s₁ ^ 2)⁻¹) (h2_bound x hxU)
  have hderiv1 : ∀ t ∈ U, HasDerivAt (fun u ↦ ∑' j : ℤ, a j * u ^ j)
      (∑' j : ℤ, a j * ((j : ℝ) * t ^ (j - 1))) t := by
    intro t ht
    exact hasDerivAt_tsum_of_isPreconnected (hmaj_scale s₁⁻¹) hU_open hU_pre
      (fun j y hy ↦ (hasDerivAt_zpow j y (Or.inl (hU_ne y hy))).const_mul (a j))
      (fun j y hy ↦ h1_bound y hy j) hxU hsum0 ht
  have hev : deriv (fun u ↦ ∑' j : ℤ, a j * u ^ j) =ᶠ[nhds x]
      fun t ↦ ∑' j : ℤ, a j * ((j : ℝ) * t ^ (j - 1)) := by
    filter_upwards [hU_open.mem_nhds hxU] with t ht
    exact (hderiv1 t ht).deriv
  have hderiv2 : HasDerivAt (fun t ↦ ∑' j : ℤ, a j * ((j : ℝ) * t ^ (j - 1)))
      (∑' j : ℤ, a j * ((j : ℝ) * ((j : ℝ) - 1) * x ^ (j - 2))) x := by
    refine hasDerivAt_tsum_of_isPreconnected (hmaj_scale (s₁ ^ 2)⁻¹) hU_open hU_pre
      (fun j y hy ↦ ?_) (fun j y hy ↦ h2_bound y hy j) hxU hsum1 hxU
    have h := ((hasDerivAt_zpow (j - 1) y (Or.inl (hU_ne y hy))).const_mul (j : ℝ)).const_mul (a j)
    refine h.congr_deriv ?_
    rw [show j - 1 - 1 = j - 2 by omega]
    push_cast
    ring
  rw [betaOdeLhs_apply, (hderiv1 x hxU).deriv, Filter.EventuallyEq.deriv_eq hev, hderiv2.deriv]
  rw [← tsum_mul_left, ← tsum_mul_left]
  have hsA : Summable fun j : ℤ ↦
      x ^ 2 * (1 - x ^ 2) * (a j * ((j : ℝ) * ((j : ℝ) - 1) * x ^ (j - 2))) :=
    hsum2.mul_left _
  have hsB : Summable fun j : ℤ ↦ x * (1 - 2 * x ^ 2) * (a j * ((j : ℝ) * x ^ (j - 1))) :=
    hsum1.mul_left _
  rw [← hsA.tsum_add hsB, ← (hsA.add hsB).tsum_sub hsum0]
  have hcomb : (fun j : ℤ ↦
      x ^ 2 * (1 - x ^ 2) * (a j * ((j : ℝ) * ((j : ℝ) - 1) * x ^ (j - 2))) +
        x * (1 - 2 * x ^ 2) * (a j * ((j : ℝ) * x ^ (j - 1))) - a j * x ^ j) =
      fun j : ℤ ↦
        a j * (((j : ℝ) - 1) * ((j : ℝ) + 1) * x ^ j) -
          a j * ((j : ℝ) * ((j : ℝ) + 1) * x ^ (j + 2)) := by
    ext j
    have hp2 : x ^ 2 * x ^ (j - 2) = x ^ j := by
      rw [← zpow_natCast x 2, ← zpow_add₀ hx]; congr 1; omega
    have hp4 : x ^ 4 * x ^ (j - 2) = x ^ (j + 2) := by
      rw [← zpow_natCast x 4, ← zpow_add₀ hx]; congr 1; omega
    have hp1 : x * x ^ (j - 1) = x ^ j := by
      rw [zpow_sub_one₀ hx]; field_simp [hx]
    have hp3 : x ^ 3 * x ^ (j - 1) = x ^ (j + 2) := by
      rw [← zpow_natCast x 3, ← zpow_add₀ hx]; congr 1; omega
    calc
      x ^ 2 * (1 - x ^ 2) * (a j * ((j : ℝ) * ((j : ℝ) - 1) * x ^ (j - 2))) +
          x * (1 - 2 * x ^ 2) * (a j * ((j : ℝ) * x ^ (j - 1))) - a j * x ^ j
        = a j * ((j : ℝ) * ((j : ℝ) - 1) * (x ^ 2 * x ^ (j - 2)) -
            (j : ℝ) * ((j : ℝ) - 1) * (x ^ 4 * x ^ (j - 2)) +
            (j : ℝ) * (x * x ^ (j - 1)) - 2 * (j : ℝ) * (x ^ 3 * x ^ (j - 1)) - x ^ j) := by ring
      _ = a j * ((j : ℝ) * ((j : ℝ) - 1) * x ^ j - (j : ℝ) * ((j : ℝ) - 1) * x ^ (j + 2) +
            (j : ℝ) * x ^ j - 2 * (j : ℝ) * x ^ (j + 2) - x ^ j) := by rw [hp2, hp4, hp1, hp3]
      _ = a j * (((j : ℝ) - 1) * ((j : ℝ) + 1) * x ^ j) -
            a j * ((j : ℝ) * ((j : ℝ) + 1) * x ^ (j + 2)) := by ring
  rw [hcomb]
  have hs_left : Summable fun j : ℤ ↦ a j * (((j : ℝ) - 1) * ((j : ℝ) + 1) * x ^ j) := by
    refine Summable.of_norm_bounded (hsum_maj.mul_left M) fun j ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_zpow]
    have htri : |(j : ℝ) - 1| * |(j : ℝ) + 1| ≤ |(j : ℝ)| ^ 2 + |(j : ℝ)| + 1 := by
      have h1' : |(j : ℝ) - 1| * |(j : ℝ) + 1| = |(j : ℝ) ^ 2 - 1| := by
        rw [← abs_mul]; congr 1; ring
      rw [h1']
      have h2' : |(j : ℝ) ^ 2 - 1| ≤ |(j : ℝ) ^ 2| + |(1 : ℝ)| := by
        rw [sub_eq_add_neg, ← abs_neg (1 : ℝ)]
        exact abs_add_le ((j : ℝ) ^ 2) (-1)
      have h3' : |(j : ℝ) ^ 2| = |(j : ℝ)| ^ 2 := abs_pow (j : ℝ) 2
      have h4' : |(1 : ℝ)| = 1 := abs_one
      linarith [abs_nonneg (j : ℝ)]
    calc
      |a j| * (|(j : ℝ) - 1| * |(j : ℝ) + 1| * |x| ^ j)
        ≤ |a j| * ((|(j : ℝ)| ^ 2 + |(j : ℝ)| + 1) * |x| ^ j) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right htri (zpow_nonneg (abs_nonneg x) j)) (abs_nonneg _)
      _ ≤ |a j| * (M * (r₁ ^ j + r₂ ^ j)) :=
          mul_le_mul_of_nonneg_left (hM x hxU j) (abs_nonneg _)
      _ = M * (|a j| * (r₁ ^ j + r₂ ^ j)) := by ring
  have hs_right : Summable fun j : ℤ ↦ a j * ((j : ℝ) * ((j : ℝ) + 1) * x ^ (j + 2)) := by
    refine Summable.of_norm_bounded (hmaj_scale (|x| ^ 2)) fun j ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_zpow, zpow_add₀ (abs_ne_zero.mpr hx),
      zpow_two, ← sq]
    have htri : |(j : ℝ)| * |(j : ℝ) + 1| ≤ |(j : ℝ)| ^ 2 + |(j : ℝ)| + 1 := by
      have h1' : |(j : ℝ) + 1| ≤ |(j : ℝ)| + 1 := by
        simpa using abs_add_le (j : ℝ) 1
      nlinarith [abs_nonneg (j : ℝ)]
    calc
      |a j| * (|(j : ℝ)| * |(j : ℝ) + 1| * (|x| ^ j * |x| ^ 2))
        = |x| ^ 2 * (|a j| * (|(j : ℝ)| * |(j : ℝ) + 1| * |x| ^ j)) := by ring
      _ ≤ |x| ^ 2 * (|a j| * ((|(j : ℝ)| ^ 2 + |(j : ℝ)| + 1) * |x| ^ j)) := by
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right htri (zpow_nonneg (abs_nonneg x) j)) (abs_nonneg _))
            (sq_nonneg _)
      _ ≤ |x| ^ 2 * (|a j| * (M * (r₁ ^ j + r₂ ^ j))) := by
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hM x hxU j) (abs_nonneg _)) (sq_nonneg _)
      _ = (|x| ^ 2 * M) * (|a j| * (r₁ ^ j + r₂ ^ j)) := by ring
  rw [hs_left.tsum_sub hs_right]
  have hshift_eq : (∑' j : ℤ, a j * ((j : ℝ) * ((j : ℝ) + 1) * x ^ (j + 2))) =
      ∑' j : ℤ, a (j - 2) * (((j : ℝ) - 2) * ((j : ℝ) - 1) * x ^ j) := by
    rw [← (Equiv.subRight (2 : ℤ)).tsum_eq]
    refine tsum_congr fun j ↦ ?_
    simp only [Equiv.subRight_apply, show j - 2 + 2 = j by omega]
    push_cast
    ring
  have hs_right_shift : Summable fun j : ℤ ↦
      a (j - 2) * (((j : ℝ) - 2) * ((j : ℝ) - 1) * x ^ j) := by
    have h := (Equiv.subRight (2 : ℤ)).summable_iff.mpr hs_right
    refine h.congr fun j ↦ ?_
    simp only [Function.comp_apply, Equiv.subRight_apply, show j - 2 + 2 = j by omega]
    push_cast
    ring
  rw [hshift_eq, ← hs_left.tsum_sub hs_right_shift]
  refine tsum_congr fun j ↦ ?_
  rw [laurentRecurrenceCoeff_apply]
  ring

/-! ### 4. Full Laurent Recurrence Classification and Singular Solution -/

/-- If `a` satisfies the Laurent recurrence with `a 0 = 0` and `a 1 = 0`, then `a j = 0` for all
`j ≥ 0`. -/
theorem laurentRecurrence_nat_eq_zero {a : ℤ → ℝ}
    (ha : ∀ j : ℤ, laurentRecurrenceCoeff a j = 0)
    (h0 : a 0 = 0) (h1 : a 1 = 0) :
    ∀ n : ℕ, a (n : ℤ) = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simpa using h0
    | 1 => simpa using h1
    | m + 2 =>
      have hrec := (laurentRecurrenceCoeff_eq_zero_iff a ((m + 2 : ℕ) : ℤ)).mp (ha _)
      rcases hrec with hne | heq
      · omega
      · have hsub : ((m + 2 : ℕ) : ℤ) - 2 = (m : ℤ) := by omega
        rw [hsub, ih m (by omega), mul_zero] at heq
        have hpos : (((m + 2 : ℕ) : ℝ) + 1) ≠ 0 := by positivity
        exact (mul_eq_zero.mp heq).resolve_left hpos

/-- If `a` satisfies the Laurent recurrence with `a 0 = 0`, then `a j = 0` for all `j ≤ -2`
(both even `j ≤ -2` and odd `j ≤ -3`). -/
theorem laurentRecurrence_neg_sub_two_eq_zero {a : ℤ → ℝ}
    (ha : ∀ j : ℤ, laurentRecurrenceCoeff a j = 0)
    (h0 : a 0 = 0) :
    ∀ n : ℕ, a (-(n : ℤ) - 2) = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 =>
      have hrec := (laurentRecurrenceCoeff_eq_zero_iff a 0).mp (ha 0)
      rcases hrec with hne | heq
      · omega
      · have heq' : (-2 : ℝ) * a (-2) = 0 := by
          simpa [h0] using heq.symm
        exact (mul_eq_zero.mp heq').resolve_left (by norm_num)
    | 1 =>
      simpa using laurentRecurrence_neg_three_eq_zero ha
    | m + 2 =>
      have hrec := (laurentRecurrenceCoeff_eq_zero_iff a (-(m : ℤ) - 2)).mp (ha _)
      rcases hrec with hne | heq
      · omega
      · have hprev : a (-(m : ℤ) - 2) = 0 := ih m (by omega)
        have hsub : (-(m : ℤ) - 2) - 2 = -((m + 2 : ℕ) : ℤ) - 2 := by omega
        rw [hprev, mul_zero, hsub] at heq
        have hnz : (((-(m : ℤ) - 2 : ℤ) : ℝ) - 2) ≠ 0 := by
          push_cast
          linarith
        exact (mul_eq_zero.mp heq.symm).resolve_left hnz

/-- Full classification of the singular Laurent branch (lines 678–689): if `a` satisfies the
Laurent recurrence with `a 0 = 0` and `a 1 = 0`, then `a j = 0` for every `j ≠ -1`. -/
theorem laurentRecurrence_eq_zero_of_zero_one {a : ℤ → ℝ}
    (ha : ∀ j : ℤ, laurentRecurrenceCoeff a j = 0)
    (h0 : a 0 = 0) (h1 : a 1 = 0) :
    ∀ j : ℤ, j ≠ -1 → a j = 0 := by
  intro j hj
  by_cases hnonneg : 0 ≤ j
  · lift j to ℕ using hnonneg
    exact laurentRecurrence_nat_eq_zero ha h0 h1 j
  · have hle : j ≤ -2 := by omega
    set n : ℕ := (-j - 2).toNat
    have hjn : j = -(n : ℤ) - 2 := by omega
    rw [hjn]
    exact laurentRecurrence_neg_sub_two_eq_zero ha h0 n

/-- Equivalent single-term formula for any Laurent recurrence solution with `a 0 = a 1 = 0`. -/
theorem laurentRecurrence_eq_single_neg_one {a : ℤ → ℝ}
    (ha : ∀ j : ℤ, laurentRecurrenceCoeff a j = 0)
    (h0 : a 0 = 0) (h1 : a 1 = 0) (j : ℤ) :
    a j = if j = -1 then a (-1) else 0 := by
  split_ifs with hj
  · subst hj; rfl
  · exact laurentRecurrence_eq_zero_of_zero_one ha h0 h1 j hj

/-- Conversely, for any scalar `c : ℝ`, the single-term Laurent sequence supported at `j = -1`
satisfies `laurentRecurrenceCoeff a j = 0` for all `j : ℤ`. -/
theorem laurentRecurrenceCoeff_single_neg_one (c : ℝ) (j : ℤ) :
    laurentRecurrenceCoeff (fun k : ℤ ↦ if k = -1 then c else 0) j = 0 := by
  rw [laurentRecurrenceCoeff_eq_zero_iff]
  by_cases hj1 : j = 1
  · exact Or.inl hj1
  · right
    by_cases hjm1 : j = -1
    · subst hjm1; norm_num
    · have hsub : j - 2 ≠ -1 := by omega
      simp [hjm1, hsub]

/-- Singular homogeneous solution `β_sing(x) = 1 / x` corresponding to the single-term Laurent
series `a_{-1} = 1`. -/
noncomputable def singularBeta (x : ℝ) : ℝ :=
  1 / x

theorem singularBeta_def (x : ℝ) : singularBeta x = 1 / x := by
  unfold singularBeta; rfl

@[simp, grind =]
theorem singularBeta_apply (x : ℝ) : singularBeta x = 1 / x :=
  singularBeta_def x

/-- `singularBeta` solves the homogeneous beta-ODE `betaOdeLhs singularBeta x = 0` for all
`x ≠ 0`. -/
theorem singularBeta_homogeneous_ode {x : ℝ} (hx : x ≠ 0) :
    betaOdeLhs singularBeta x = 0 := by
  have heq : singularBeta = fun t : ℝ ↦ t ^ (-1 : ℤ) := by
    ext t; simp [singularBeta_apply]
  rw [heq, betaOdeLhs_zpow hx (-1)]
  norm_num

/-- Singular homogeneous solution `γ₂(θ) = 1 / sin θ` corresponding to the Laurent term
`β_sing(x) = 1 / x`. -/
noncomputable def singularHomogeneousProfile (θ : ℝ) : ℝ :=
  1 / Real.sin θ

theorem singularHomogeneousProfile_def (θ : ℝ) :
    singularHomogeneousProfile θ = 1 / Real.sin θ := by
  unfold singularHomogeneousProfile; rfl

@[simp, grind =]
theorem singularHomogeneousProfile_apply (θ : ℝ) :
    singularHomogeneousProfile θ = 1 / Real.sin θ :=
  singularHomogeneousProfile_def θ

/-- Substituting `x = sin θ` into `singularBeta` yields `singularHomogeneousProfile θ`. -/
theorem singularBeta_sin_eq (θ : ℝ) :
    singularBeta (Real.sin θ) = singularHomogeneousProfile θ := by
  rw [singularBeta_apply, singularHomogeneousProfile_apply]

theorem contDiffAt_singularHomogeneousProfile {θ : ℝ} (hθ : Real.sin θ ≠ 0) :
    ContDiffAt ℝ ⊤ singularHomogeneousProfile θ := by
  exact (contDiffAt_const.div Real.analyticAt_sin.contDiffAt hθ).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)

/-- `singularHomogeneousProfile` solves the homogeneous ODE wherever `sin θ ≠ 0`. -/
theorem singularHomogeneousProfile_homogeneous_ode {θ : ℝ} (hθ : Real.sin θ ≠ 0) :
    Real.sin θ ^ 2 * deriv (deriv singularHomogeneousProfile) θ +
      Real.sin θ * Real.cos θ * deriv singularHomogeneousProfile θ -
      singularHomogeneousProfile θ = 0 := by
  have h1 : ∀ t, Real.sin t ≠ 0 →
      HasDerivAt singularHomogeneousProfile (-Real.cos t / Real.sin t ^ 2) t := by
    intro t ht
    have hd := (hasDerivAt_const t (1 : ℝ)).div (Real.hasDerivAt_sin t) ht
    refine hd.congr_deriv ?_
    ring
  have hev : deriv singularHomogeneousProfile =ᶠ[nhds θ] fun t ↦ -Real.cos t / Real.sin t ^ 2 := by
    filter_upwards [Real.continuous_sin.continuousAt.eventually_ne hθ] with t ht
    exact (h1 t ht).deriv
  have hd2 : deriv (deriv singularHomogeneousProfile) θ =
      (Real.sin θ ^ 2 + 2 * Real.cos θ ^ 2) / Real.sin θ ^ 3 := by
    rw [Filter.EventuallyEq.deriv_eq hev]
    have hden : HasDerivAt (fun t ↦ Real.sin t ^ 2) (2 * Real.sin θ * Real.cos θ) θ := by
      have hm := (Real.hasDerivAt_sin θ).mul (Real.hasDerivAt_sin θ)
      exact (hm.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ sq (Real.sin t))).congr_deriv
        (by ring)
    have hd := (Real.hasDerivAt_cos θ).neg.div hden (pow_ne_zero 2 hθ)
    refine hd.deriv.trans ?_
    change (- -Real.sin θ * Real.sin θ ^ 2 - -Real.cos θ * (2 * Real.sin θ * Real.cos θ)) /
      (Real.sin θ ^ 2) ^ 2 = _
    field_simp [hθ]
    ring
  rw [hd2, (h1 θ hθ).deriv, singularHomogeneousProfile_apply]
  have hcs : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  field_simp [hθ]
  nlinarith

/-- `singularHomogeneousProfile` solves the homogeneous ODE on `(0, π / 2]`. -/
theorem singularHomogeneousProfile_homogeneous_ode_within {θ : ℝ}
    (hθ : θ ∈ Ioc 0 (Real.pi / 2)) :
    Real.sin θ ^ 2 *
        derivWithin (derivWithin singularHomogeneousProfile (Ioc 0 (Real.pi / 2)))
          (Ioc 0 (Real.pi / 2)) θ +
      Real.sin θ * Real.cos θ * derivWithin singularHomogeneousProfile (Ioc 0 (Real.pi / 2)) θ -
      singularHomogeneousProfile θ = 0 := by
  have hud : UniqueDiffOn ℝ (Ioc (0 : ℝ) (Real.pi / 2)) :=
    uniqueDiffOn_Ioc 0 (Real.pi / 2)
  have hsin_ioc : ∀ t ∈ Ioc (0 : ℝ) (Real.pi / 2), Real.sin t ≠ 0 := by
    intro t ht
    exact sin_ne_zero_of_mem_northernInterval_of_ne_zero
      (mem_northernInterval.mpr ⟨le_of_lt ht.1, ht.2⟩) (ne_of_gt ht.1)
  have hev : EqOn (derivWithin singularHomogeneousProfile (Ioc 0 (Real.pi / 2)))
      (deriv singularHomogeneousProfile) (Ioc 0 (Real.pi / 2)) := by
    intro t ht
    exact ((contDiffAt_singularHomogeneousProfile (hsin_ioc t ht)).differentiableAt
      (by decide)).hasDerivAt.hasDerivWithinAt.derivWithin (hud t ht)
  rw [derivWithin_congr hev (hev hθ), hev hθ]
  have hd1_diff : DifferentiableAt ℝ (deriv singularHomogeneousProfile) θ :=
    ((contDiffAt_singularHomogeneousProfile (hsin_ioc θ hθ)).derivWithin (m := 1)
      (by decide)).differentiableAt (by decide)
  rw [hd1_diff.hasDerivAt.hasDerivWithinAt.derivWithin (hud θ hθ)]
  exact singularHomogeneousProfile_homogeneous_ode (hsin_ioc θ hθ)

/-! ### 5. Non-Vacuity and Laurent-Series Bridges for Regular and Singular Solutions -/

/-- Two-sided Laurent coefficients of `regularBeta`, extending `regularBetaCoeff` by zero on
negative integers. -/
noncomputable def regularLaurentCoeff (j : ℤ) : ℝ :=
  if 0 ≤ j then regularBetaCoeff j.toNat else 0

theorem regularLaurentCoeff_def (j : ℤ) :
    regularLaurentCoeff j = if 0 ≤ j then regularBetaCoeff j.toNat else 0 := by
  unfold regularLaurentCoeff; rfl

@[simp, grind =]
theorem regularLaurentCoeff_apply (j : ℤ) :
    regularLaurentCoeff j = if 0 ≤ j then regularBetaCoeff j.toNat else 0 :=
  regularLaurentCoeff_def j

/-- Every power-series coefficient of `regularBeta` satisfies `|regularBetaCoeff n| ≤ 1`. -/
theorem abs_regularBetaCoeff_le_one (n : ℕ) : |regularBetaCoeff n| ≤ 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp
    | 1 => simp
    | m + 2 =>
      have hrec : regularBetaCoeff (m + 2) =
          ((m : ℝ) / ((m : ℝ) + 3)) * regularBetaCoeff m := by
        simp [regularBetaCoeff]
      rw [hrec, abs_mul]
      have hfrac_nonneg : 0 ≤ (m : ℝ) / ((m : ℝ) + 3) := by positivity
      have hfrac_le : |(m : ℝ) / ((m : ℝ) + 3)| ≤ 1 := by
        rw [abs_of_nonneg hfrac_nonneg, div_le_one (by positivity)]
        linarith
      calc
        |(m : ℝ) / ((m : ℝ) + 3)| * |regularBetaCoeff m| ≤ 1 * 1 :=
          mul_le_mul hfrac_le (ih m (by omega)) (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1

/-- Absolute convergence of the two-sided Laurent series for `regularBeta` at any radius
`0 < r < 1`. -/
theorem summable_abs_regularLaurentCoeff_mul_zpow {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Summable fun j : ℤ ↦ |regularLaurentCoeff j| * r ^ j := by
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨?_, ?_⟩
  · refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
      (summable_geometric_of_lt_one (le_of_lt hr0) hr1)
    simp only [regularLaurentCoeff_apply, Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast,
      zpow_natCast]
    calc
      |regularBetaCoeff n| * r ^ n ≤ 1 * r ^ n :=
        mul_le_mul_of_nonneg_right (abs_regularBetaCoeff_le_one n) (pow_nonneg (le_of_lt hr0) n)
      _ = r ^ n := one_mul _
  · have hzero : (fun n : ℕ ↦ |regularLaurentCoeff (-(n : ℤ))| * r ^ (-(n : ℤ))) = 0 := by
      ext n
      cases n with
      | zero => simp [regularLaurentCoeff_apply]
      | succ m =>
        have hneg : ¬ (0 ≤ -((m + 1 : ℕ) : ℤ)) := by omega
        simp only [Pi.zero_apply, regularLaurentCoeff_apply, hneg, ↓reduceIte, abs_zero, zero_mul]
    rw [hzero]
    exact summable_zero

/-- The two-sided Laurent series with coefficients `regularLaurentCoeff` sums to `regularBeta x`
on `(-1, 1)`. -/
theorem hasSum_regularLaurentCoeff {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasSum (fun j : ℤ ↦ regularLaurentCoeff j * x ^ j) (regularBeta x) := by
  refine (Nat.cast_injective.hasSum_iff ?_).mp ?_
  · intro j hj
    have hneg : ¬ (0 ≤ j) := fun hnonneg ↦ hj ⟨j.toNat, Int.toNat_of_nonneg hnonneg⟩
    simp only [regularLaurentCoeff_apply, hneg, ↓reduceIte, zero_mul]
  · refine (regularBeta_hasSum hx).congr_fun fun n ↦ ?_
    simp [regularLaurentCoeff_apply]

private theorem betaOdeLhs_congr_of_eventuallyEq {β₁ β₂ : ℝ → ℝ} {x : ℝ}
    (h : β₁ =ᶠ[nhds x] β₂) :
    betaOdeLhs β₁ x = betaOdeLhs β₂ x := by
  have hx : β₁ x = β₂ x := h.eq_of_nhds
  have hd1 : deriv β₁ x = deriv β₂ x := h.deriv_eq
  have hd1_ev : deriv β₁ =ᶠ[nhds x] deriv β₂ := by
    rcases eventually_nhds_iff.mp h with ⟨U, hU, hU_open, hxU⟩
    filter_upwards [hU_open.mem_nhds hxU] with t ht
    have hft : β₁ =ᶠ[nhds t] β₂ := eventually_nhds_iff.mpr ⟨U, hU, hU_open, ht⟩
    exact hft.deriv_eq
  rw [betaOdeLhs_apply, betaOdeLhs_apply, hx, hd1, hd1_ev.deriv_eq]

/-- Recovering `betaOdeLhs regularBeta x = 0` on `(-1, 1) \ {0}` directly from the two-sided
Laurent operator theorem `betaOdeLhs_laurentSeries` and `laurentRecurrenceCoeff_regularBetaCoeff`,
demonstrating non-vacuity of `betaOdeLhs_laurentSeries` on an infinite series. -/
theorem betaOdeLhs_regularBeta_via_laurentSeries {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) (hx0 : x ≠ 0) :
    betaOdeLhs regularBeta x = 0 := by
  have hx_pos : 0 < |x| := abs_pos.mpr hx0
  have hx_lt1 : |x| < 1 := abs_lt.mpr hx
  have hr₁ : 0 < |x| / 2 := by linarith
  have hx₁ : |x| / 2 < |x| := by linarith
  have hx₂ : |x| < (|x| + 1) / 2 := by linarith
  have hr₂ : 0 < (|x| + 1) / 2 := by linarith
  have hr₁_lt1 : |x| / 2 < 1 := by linarith
  have hr₂_lt1 : (|x| + 1) / 2 < 1 := by linarith
  have hev : regularBeta =ᶠ[nhds x] fun t ↦ ∑' j : ℤ, regularLaurentCoeff j * t ^ j := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
    exact (hasSum_regularLaurentCoeff ht).tsum_eq.symm
  rw [betaOdeLhs_congr_of_eventuallyEq hev,
    betaOdeLhs_laurentSeries (|x| / 2) ((|x| + 1) / 2) x hr₁ hx₁ hx₂
      (summable_abs_regularLaurentCoeff_mul_zpow hr₁ hr₁_lt1)
      (summable_abs_regularLaurentCoeff_mul_zpow hr₂ hr₂_lt1)]
  have hzero : (fun j : ℤ ↦ laurentRecurrenceCoeff regularLaurentCoeff j * x ^ j) = fun _ ↦ 0 := by
    ext j
    have hrec : laurentRecurrenceCoeff regularLaurentCoeff j = 0 :=
      laurentRecurrenceCoeff_regularBetaCoeff j
    rw [hrec, zero_mul]
  rw [hzero, tsum_zero]

/-- Two-sided Laurent coefficients of `singularBeta x = 1 / x`, supported at `j = -1`. -/
def singularLaurentCoeff (j : ℤ) : ℝ :=
  if j = -1 then 1 else 0

theorem singularLaurentCoeff_def (j : ℤ) :
    singularLaurentCoeff j = if j = -1 then 1 else 0 := by
  unfold singularLaurentCoeff; rfl

@[simp, grind =]
theorem singularLaurentCoeff_apply (j : ℤ) :
    singularLaurentCoeff j = if j = -1 then 1 else 0 :=
  singularLaurentCoeff_def j

/-- The two-sided Laurent series with coefficients `singularLaurentCoeff` sums to `singularBeta x`
for every `x ≠ 0`. -/
theorem hasSum_singularLaurentCoeff {x : ℝ} (hx : x ≠ 0) :
    HasSum (fun j : ℤ ↦ singularLaurentCoeff j * x ^ j) (singularBeta x) := by
  have hs : HasSum (fun j : ℤ ↦ singularLaurentCoeff j * x ^ j)
      (singularLaurentCoeff (-1) * x ^ (-1 : ℤ)) :=
    hasSum_single (-1 : ℤ) fun j hj ↦ by
      simp only [singularLaurentCoeff_apply, hj, ↓reduceIte, zero_mul]
  convert hs using 1
  rw [singularLaurentCoeff_apply]
  simp only [↓reduceIte, singularBeta_apply, one_mul, zpow_neg_one]
  field_simp [hx]

/-- Recovering `betaOdeLhs singularBeta x = 0` for `x ≠ 0` directly from the two-sided Laurent
operator theorem `betaOdeLhs_laurentSeries` and `laurentRecurrenceCoeff_single_neg_one`. -/
theorem betaOdeLhs_singularBeta_via_laurentSeries {x : ℝ} (hx : x ≠ 0) :
    betaOdeLhs singularBeta x = 0 := by
  have hx_pos : 0 < |x| := abs_pos.mpr hx
  have hr₁ : 0 < |x| / 2 := by linarith
  have hx₁ : |x| / 2 < |x| := by linarith
  have hx₂ : |x| < 2 * |x| := by linarith
  have hsum : ∀ r : ℝ, Summable fun j : ℤ ↦ |singularLaurentCoeff j| * r ^ j := by
    intro r
    refine summable_of_ne_finset_zero (s := {-1}) fun j hj ↦ ?_
    have hne : j ≠ -1 := by simpa using hj
    simp only [singularLaurentCoeff_apply, hne, ↓reduceIte, abs_zero, zero_mul]
  have hev : singularBeta =ᶠ[nhds x] fun t ↦ ∑' j : ℤ, singularLaurentCoeff j * t ^ j := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hx] with t ht
    exact (hasSum_singularLaurentCoeff ht).tsum_eq.symm
  rw [betaOdeLhs_congr_of_eventuallyEq hev,
    betaOdeLhs_laurentSeries (|x| / 2) (2 * |x|) x hr₁ hx₁ hx₂ (hsum _) (hsum _)]
  have hzero : (fun j : ℤ ↦ laurentRecurrenceCoeff singularLaurentCoeff j * x ^ j) = fun _ ↦ 0 := by
    ext j
    have hrec : laurentRecurrenceCoeff singularLaurentCoeff j = 0 :=
      laurentRecurrenceCoeff_single_neg_one 1 j
    rw [hrec, zero_mul]
  rw [hzero, tsum_zero]

end Papers.arxiv_2204_02798
