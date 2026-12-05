module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Flank D. M. Bezerra, Lucas A. Santos, "An
   extended version of the Cayley-Hamilton-Ziebur Theorem", arXiv:2210.01976,
   https://arxiv.org/abs/2210.01976. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2210_01976.ExtendedZiebur
public import Papers.arxiv_2210_01976.FractionalPowers
public import Papers.arxiv_2210_01976.LowOrderCorollaries

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases

/-!
# ODE Applications and Fractional Approximations

This module formalizes under standard Lean axioms the differential-equation applications from
Section 3 of Flank D. M. Bezerra and Lucas A. Santos, *"An extended version of the
Cayley-Hamilton-Ziebur Theorem"* (`arXiv:2210.01976v1`):

1. **Forced spring-mass harmonic oscillator and fractional approximation**:
   proves the first-order reduction `springMass_system_iff`, defines `springMassEnergy` and proves
   energy conservation (`hasDerivAt_springMassEnergy_zero`, `springMassEnergy_const`,
   `springMassEnergy_conserved`) for the unforced system, proves damping-coefficient positivity
   `two_mul_rpow_cos_pos`, establishes the repaired fractional scalar ODE and uniqueness
   `harmonicFrac_scalar_ode_and_unique` via `corol1_real_vector_and_scalar`, and provides
   counterexamples `harmonicFrac_printed_ode_counterexample` and
   `harmonicFrac_printed_ode_unit_freq_counterexample` to the printed signs and exponent.
2. **Third-order semilinear ODE and fractional approximation**:
   proves the first-order reduction `thirdOrder_system_iff`, establishes coefficient positivity
   `two_mul_cos_two_pi_div_three_add_one_pos`, proves the repaired third-order fractional scalar
   ODE and uniqueness `thirdOrderFrac_scalar_ode_and_unique` via `corol2_real_vector_and_scalar`,
   and provides both unforced and forced counterexamples
   (`thirdOrderFrac_printed_ode_unforced_counterexample`,
   `thirdOrderFrac_printed_ode_forced_counterexample`).
3. **Three-tank brine cascade**:
   defines `brineCascadeMatrix` with entry, trace, squared-trace, and determinant APIs; proves
   `brineCascade_system_iff`, the repaired third-order vector and component equations
   (`brineCascade_third_order_vector`, `brineCascade_third_order_component`), asymptotic salt
   washout `tendsto_brineCascade_atTop_zero` via a weighted quadratic Lyapunov function (valid
   including equal tank volumes `v₁ ≤ v₂ ≤ v₃`), and the sign counterexample
   `brineCascade_printed_ode_counterexample`.
4. **Non-degenerate nonlinear benchmark**:
   proves `exists_nondegenerate_nonlinear_ziebur_suite`, jointly verifying `IsSemilinearCauchySol`,
   `extended_cayley_hamilton_ziebur`, `corol2_vector_fin_three`, and
   `corol2_scalar_first_component` on a concrete `3 × 3` system with all matrix entries nonzero,
   nonzero trace and determinant, nonzero scalar forcing coefficients, and genuinely nonlinear
   time-dependent forcing.

## Main declarations

* `Papers.arxiv_2210_01976.springMass_system_iff`,
  `Papers.arxiv_2210_01976.springMassEnergy`,
  `Papers.arxiv_2210_01976.hasDerivAt_springMassEnergy_zero`,
  `Papers.arxiv_2210_01976.springMassEnergy_const`,
  `Papers.arxiv_2210_01976.springMassEnergy_conserved`,
  `Papers.arxiv_2210_01976.two_mul_rpow_cos_pos`,
  `Papers.arxiv_2210_01976.harmonicFrac_scalar_ode_and_unique`,
  `Papers.arxiv_2210_01976.harmonicFrac_printed_ode_counterexample`,
  `Papers.arxiv_2210_01976.harmonicFrac_printed_ode_unit_freq_counterexample`.
* `Papers.arxiv_2210_01976.thirdOrder_system_iff`,
  `Papers.arxiv_2210_01976.two_mul_cos_two_pi_div_three_add_one_pos`,
  `Papers.arxiv_2210_01976.thirdOrderFrac_scalar_ode_and_unique`,
  `Papers.arxiv_2210_01976.thirdOrderFrac_printed_ode_unforced_counterexample`,
  `Papers.arxiv_2210_01976.thirdOrderFrac_printed_ode_forced_counterexample`.
* `Papers.arxiv_2210_01976.brineCascadeMatrix`,
  `Papers.arxiv_2210_01976.trace_brineCascadeMatrix`,
  `Papers.arxiv_2210_01976.trace_sq_brineCascadeMatrix`,
  `Papers.arxiv_2210_01976.det_brineCascadeMatrix`,
  `Papers.arxiv_2210_01976.brineCascade_system_iff`,
  `Papers.arxiv_2210_01976.brineCascade_third_order_component`,
  `Papers.arxiv_2210_01976.brineCascade_third_order_vector`,
  `Papers.arxiv_2210_01976.tendsto_brineCascade_atTop_zero`,
  `Papers.arxiv_2210_01976.brineCascade_printed_ode_counterexample`.
* `Papers.arxiv_2210_01976.exists_nondegenerate_nonlinear_ziebur_suite`.

## Source correspondence

`main.tex` (`arXiv:2210.01976v1`, Section 3 `\label{Sec03}`):

* `\label{EqASD000}`, `\label{EqFracPoASDjhjh}` (lines 406–420) — `springMass_system_iff`.
* Lines 431–440 — `springMassEnergy`,
  `hasDerivAt_springMassEnergy_zero`, `springMassEnergy_const`, `springMassEnergy_conserved`,
  `two_mul_rpow_cos_pos`, `harmonicFrac_scalar_ode_and_unique`.
* `\label{EqASD}`, `\label{EqFracPoASD}` (lines 446–461) — `thirdOrder_system_iff`.
* Lines 498–505 — `two_mul_cos_two_pi_div_three_add_one_pos`,
  `thirdOrderFrac_scalar_ode_and_unique`.
* Lines 508–549 — `brineCascadeMatrix`, `trace_brineCascadeMatrix`,
  `trace_sq_brineCascadeMatrix`, `det_brineCascadeMatrix`, `brineCascade_system_iff`,
  `brineCascade_third_order_component`, `brineCascade_third_order_vector`,
  `tendsto_brineCascade_atTop_zero`.

## Formalization Notes

1. **Printed fractional harmonic oscillator equation `\label{EqASDfrac}` (line 437)**: prints
   `+ 2 \omega ^ \alpha \cos(\alpha \pi / 2) x_\alpha'(t)` instead of
   `- 2 \omega ^ \alpha \cos(\alpha \pi / 2) x_\alpha'(t)` (since
   `- \mathrm{tr}(\Lambda_{(\omega)}^\alpha) = - 2 \omega ^ \alpha \cos(\alpha \pi / 2)`), and
   prints `\omega ^ {\alpha + 1} x_\alpha(t)` instead of `\omega ^ {2\alpha} x_\alpha(t)`
   (since `\det(\Lambda_{(\omega)}^\alpha) = \omega ^ {2\alpha}`). Refuted by
   `harmonicFrac_printed_ode_counterexample` (`\omega = 4, \alpha = 1/2`, printed LHS equals `12`)
   and `harmonicFrac_printed_ode_unit_freq_counterexample` (`\omega = 1, \alpha = 1/2`, printed LHS
   equals `2`); repaired in `harmonicFrac_scalar_ode_and_unique`.
2. **Printed fractional third-order scalar equation (line 503)**: prints `-` signs before both
   `[2 \cos(2\pi\alpha/3) + 1] \beta^{\alpha/3} x_\alpha''(t)` and
   `[2 \cos(2\pi\alpha/3) + 1] \beta^{2\alpha/3} x_\alpha'(t)` instead of `+` signs, omits the
   forcing derivative term `k_{\alpha, 1} \beta^{(\alpha - 2)/3} (f(t, x_\alpha(t)))'`, and omits
   the forcing coefficient `k_{\alpha, 2} \beta^{(2\alpha - 2)/3}` on `f(t, x_\alpha(t))`. Refuted
   by `thirdOrderFrac_printed_ode_unforced_counterexample` (printed LHS equals `4`) and
   `thirdOrderFrac_printed_ode_forced_counterexample` (`2 / 3 = 1`); repaired in
   `thirdOrderFrac_scalar_ode_and_unique`.
3. **Printed brine cascade third-order equation (lines 544–545)**: prints `-` signs before
   `r_0 (1/v_1 + 1/v_2 + 1/v_3) X''(t)` and `(r_0^3 / (v_1 v_2 v_3)) X(t)` instead of `+` signs
   (since `\mathrm{tr}(C) < 0` and `\det(C) < 0`). Refuted by
   `brineCascade_printed_ode_counterexample` and repaired in `brineCascade_third_order_vector` and
   `brineCascade_third_order_component`.
-/

@[expose] public section
noncomputable section

open scoped Matrix Topology

namespace Papers.arxiv_2210_01976

/-! ### Private Calculus and Complexification Helpers -/

private lemma hasDerivAt_fin_two {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Y : ℝ → Fin 2 → E} {V : Fin 2 → E} {t : ℝ}
    (h0 : HasDerivAt (fun s ↦ Y s 0) (V 0) t) (h1 : HasDerivAt (fun s ↦ Y s 1) (V 1) t) :
    HasDerivAt Y V t := by
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  exacts [h0, h1]

private lemma hasDerivAt_fin_three {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Y : ℝ → Fin 3 → E} {V : Fin 3 → E} {t : ℝ}
    (h0 : HasDerivAt (fun s ↦ Y s 0) (V 0) t) (h1 : HasDerivAt (fun s ↦ Y s 1) (V 1) t)
    (h2 : HasDerivAt (fun s ↦ Y s 2) (V 2) t) :
    HasDerivAt Y V t := by
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  exacts [h0, h1, h2]

private lemma hasDerivAt_exp_mul_cos (a b t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (a * s) * Real.cos (b * s))
      (Real.exp (a * t) * (a * Real.cos (b * t) - b * Real.sin (b * t))) t := by
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (a * s)) (Real.exp (a * t) * a) t := by
    simpa only [mul_one] using ((hasDerivAt_id' t).const_mul a).exp
  have hcos : HasDerivAt (fun s : ℝ ↦ Real.cos (b * s)) (-Real.sin (b * t) * b) t := by
    simpa only [mul_one] using ((hasDerivAt_id' t).const_mul b).cos
  refine (hexp.mul hcos).congr_deriv ?_
  ring

private lemma hasDerivAt_exp_mul_sin (a b t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (a * s) * Real.sin (b * s))
      (Real.exp (a * t) * (a * Real.sin (b * t) + b * Real.cos (b * t))) t := by
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (a * s)) (Real.exp (a * t) * a) t := by
    simpa only [mul_one] using ((hasDerivAt_id' t).const_mul a).exp
  have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (b * s)) (Real.cos (b * t) * b) t := by
    simpa only [mul_one] using ((hasDerivAt_id' t).const_mul b).sin
  refine (hexp.mul hsin).congr_deriv ?_
  ring

private noncomputable def complexifyVecCLM (n : ℕ) : (Fin n → ℝ) →L[ℝ] (Fin n → ℂ) :=
  ContinuousLinearMap.pi fun i ↦
    Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i)

@[simp]
private lemma complexifyVecCLM_apply (n : ℕ) (v : Fin n → ℝ) (i : Fin n) :
    complexifyVecCLM n v i = (v i : ℂ) := rfl

private noncomputable def reVecCLM (n : ℕ) : (Fin n → ℂ) →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.pi fun i ↦
    Complex.reCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℂ) i)

@[simp]
private lemma reVecCLM_apply (n : ℕ) (v : Fin n → ℂ) (i : Fin n) :
    reVecCLM n v i = (v i).re := rfl

@[simp]
private lemma reVecCLM_complexifyVecCLM (n : ℕ) (v : Fin n → ℝ) :
    reVecCLM n (complexifyVecCLM n v) = v := by ext i; simp

private lemma map_ofReal_mulVec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    A.map Complex.ofReal *ᵥ complexifyVecCLM n v = complexifyVecCLM n (A *ᵥ v) := by
  ext i; simp [Matrix.mulVec, dotProduct]

private lemma map_ofReal_trace {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    (A.map Complex.ofReal).trace = (A.trace : ℂ) := by
  simp [Matrix.trace]

private lemma map_ofReal_det {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    (A.map Complex.ofReal).det = (A.det : ℂ) := by
  simpa using (RingHom.map_det (algebraMap ℝ ℂ) A).symm

private lemma map_ofReal_sq_trace {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ((A.map Complex.ofReal) ^ 2).trace = ((A ^ 2).trace : ℂ) := by
  have hpow : (A.map Complex.ofReal) ^ 2 = (A ^ 2).map Complex.ofReal := by
    ext i j; simp [sq, Matrix.mul_apply]
  rw [hpow, map_ofReal_trace]

private lemma iteratedDeriv_clm_comp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) {g : ℝ → E} {m : WithTop ℕ∞}
    {t : ℝ} (hg : ContDiffAt ℝ m g t) {k : ℕ} (hk : (k : WithTop ℕ∞) ≤ m) :
    iteratedDeriv k (fun s ↦ L (g s)) t = L (iteratedDeriv k g t) := by
  change iteratedDeriv k (L ∘ g) t = L (iteratedDeriv k g t)
  simp only [iteratedDeriv, L.iteratedFDeriv_comp_left hg hk,
    ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply]

/-! ### 1. Forced Spring-Mass Harmonic Oscillator and Fractional Approximation -/

section HarmonicOscillator

/-- First-order system equivalence for the forced spring-mass harmonic oscillator
$x''(t) + (k / m) x(t) = f(t, x(t))$ with $\omega = \sqrt{k / m}$. -/
theorem springMass_system_iff {m k : ℝ} (hm : 0 < m) (hk : 0 < k) (f : ℝ × ℝ → ℝ)
    (x : ℝ → ℝ) (t : ℝ) (hx : DifferentiableAt ℝ x t) (hdx : DifferentiableAt ℝ (deriv x) t) :
    iteratedDeriv 2 x t + (k / m) * x t = f (t, x t) ↔
      HasDerivAt (fun s ↦ (![x s, deriv x s] : Fin 2 → ℝ))
        (harmonicMatrix (Real.sqrt (k / m)) *ᵥ ![x t, deriv x t] + ![0, f (t, x t)]) t := by
  have hsq : Real.sqrt (k / m) ^ 2 = k / m := Real.sq_sqrt (div_pos hk hm).le
  have hvec0 :
      (harmonicMatrix (Real.sqrt (k / m)) *ᵥ ![x t, deriv x t] + ![0, f (t, x t)]) 0 =
        deriv x t := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, harmonicMatrix_apply_zero_zero,
      harmonicMatrix_apply_zero_one]
  have hvec1 :
      (harmonicMatrix (Real.sqrt (k / m)) *ᵥ ![x t, deriv x t] + ![0, f (t, x t)]) 1 =
        -(k / m) * x t + f (t, x t) := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, harmonicMatrix_apply_one_zero,
      harmonicMatrix_apply_one_one, hsq]
  have h2 : iteratedDeriv 2 x t = deriv (deriv x) t := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  constructor
  · intro hode
    refine hasDerivAt_fin_two ?_ ?_
    · rw [hvec0]
      exact hx.hasDerivAt
    · rw [hvec1]
      refine hdx.hasDerivAt.congr_deriv ?_
      linarith [h2, hode]
  · intro hsys
    have hd1 : HasDerivAt (deriv x) (-(k / m) * x t + f (t, x t)) t := by
      simpa only [Matrix.cons_val_one, Matrix.cons_val_zero, hvec1] using (hasDerivAt_pi.mp hsys) 1
    linarith [h2, hd1.deriv]

/-- Total mechanical energy $\frac{1}{2} m (x'(t))^2 + \frac{1}{2} k x(t)^2$ of the unforced
spring-mass harmonic oscillator. -/
def springMassEnergy (m k : ℝ) (x : ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * m * deriv x t ^ 2 + (1 / 2 : ℝ) * k * x t ^ 2

/-- Function-level defining identity for `springMassEnergy`. -/
theorem springMassEnergy_def (m k : ℝ) (x : ℝ → ℝ) :
    springMassEnergy m k x =
      fun t ↦ (1 / 2 : ℝ) * m * deriv x t ^ 2 + (1 / 2 : ℝ) * k * x t ^ 2 := by
  rfl

/-- Pointwise evaluation formula for `springMassEnergy`. -/
@[simp, grind =]
theorem springMassEnergy_apply (m k : ℝ) (x : ℝ → ℝ) (t : ℝ) :
    springMassEnergy m k x t = (1 / 2 : ℝ) * m * deriv x t ^ 2 + (1 / 2 : ℝ) * k * x t ^ 2 := by
  rfl

/-- Nonnegativity of `springMassEnergy` when `0 < m` and `0 < k`. -/
theorem springMassEnergy_nonneg {m k : ℝ} (hm : 0 < m) (hk : 0 < k) (x : ℝ → ℝ) (t : ℝ) :
    0 ≤ springMassEnergy m k x t := by
  rw [springMassEnergy_apply]
  positivity

/-- Vanishing derivative of `springMassEnergy` along any solution of the unforced spring-mass
harmonic oscillator $x''(t) + (k / m) x(t) = 0$. -/
theorem hasDerivAt_springMassEnergy_zero {m k : ℝ} (hm : 0 < m) {x : ℝ → ℝ}
    (hx : ∀ t : ℝ, DifferentiableAt ℝ x t ∧ DifferentiableAt ℝ (deriv x) t ∧
      iteratedDeriv 2 x t + (k / m) * x t = 0) (t : ℝ) :
    HasDerivAt (springMassEnergy m k x) 0 t := by
  obtain ⟨h1, h2, hode⟩ := hx t
  have hd_kin :
      HasDerivAt (fun s ↦ (1 / 2 : ℝ) * m * deriv x s ^ 2)
        ((1 / 2 : ℝ) * m * (2 * deriv x t * deriv (deriv x) t)) t := by
    have hp := (h2.hasDerivAt.pow 2).const_mul ((1 / 2 : ℝ) * m)
    refine hp.congr_deriv ?_
    ring
  have hd_pot :
      HasDerivAt (fun s ↦ (1 / 2 : ℝ) * k * x s ^ 2)
        ((1 / 2 : ℝ) * k * (2 * x t * deriv x t)) t := by
    have hp := (h1.hasDerivAt.pow 2).const_mul ((1 / 2 : ℝ) * k)
    refine hp.congr_deriv ?_
    ring
  have hd_sum :
      HasDerivAt (springMassEnergy m k x)
        ((1 / 2 : ℝ) * m * (2 * deriv x t * deriv (deriv x) t) +
          (1 / 2 : ℝ) * k * (2 * x t * deriv x t)) t := by
    rw [springMassEnergy_def]
    exact hd_kin.add hd_pot
  refine hd_sum.congr_deriv ?_
  have h2eq : iteratedDeriv 2 x t = deriv (deriv x) t := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hm_ne : m ≠ 0 := hm.ne'
  calc
    (1 / 2 : ℝ) * m * (2 * deriv x t * deriv (deriv x) t) +
        (1 / 2 : ℝ) * k * (2 * x t * deriv x t)
        = m * deriv x t * (iteratedDeriv 2 x t + (k / m) * x t) := by
        rw [h2eq]
        field_simp
    _ = 0 := by rw [hode, mul_zero]

/-- Exact time-invariance of `springMassEnergy` along any global solution of the unforced
spring-mass harmonic oscillator. -/
theorem springMassEnergy_const {m k : ℝ} (hm : 0 < m) {x : ℝ → ℝ}
    (hx : ∀ t : ℝ, DifferentiableAt ℝ x t ∧ DifferentiableAt ℝ (deriv x) t ∧
      iteratedDeriv 2 x t + (k / m) * x t = 0) (t₁ t₂ : ℝ) :
    springMassEnergy m k x t₁ = springMassEnergy m k x t₂ :=
  is_const_of_deriv_eq_zero
    (fun t ↦ (hasDerivAt_springMassEnergy_zero hm hx t).differentiableAt)
    (fun t ↦ (hasDerivAt_springMassEnergy_zero hm hx t).deriv) t₁ t₂

/-- Combined mechanical energy nonnegativity and conservation theorem for the unforced spring-mass
harmonic oscillator with `0 < m` and `0 < k`. -/
theorem springMassEnergy_conserved {m k : ℝ} (hm : 0 < m) (hk : 0 < k) {x : ℝ → ℝ}
    (hx : ∀ t : ℝ, DifferentiableAt ℝ x t ∧ DifferentiableAt ℝ (deriv x) t ∧
      iteratedDeriv 2 x t + (k / m) * x t = 0) :
    (∀ t : ℝ, 0 ≤ springMassEnergy m k x t) ∧
      (∀ t : ℝ, HasDerivAt (springMassEnergy m k x) 0 t) ∧
      (∀ t₁ t₂ : ℝ, springMassEnergy m k x t₁ = springMassEnergy m k x t₂) :=
  ⟨fun t ↦ springMassEnergy_nonneg hm hk x t,
   fun t ↦ hasDerivAt_springMassEnergy_zero hm hx t,
   fun t₁ t₂ ↦ springMassEnergy_const hm hx t₁ t₂⟩

/-- Positivity of the fractional damping coefficient $2 \omega^\alpha \cos(\alpha \pi / 2)$ for
$\omega > 0$ and $\alpha \in (0, 1)$. -/
theorem two_mul_rpow_cos_pos {ω α : ℝ} (hω : 0 < ω) (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    0 < 2 * ω ^ α * Real.cos (α * Real.pi / 2) := by
  have hrpow : 0 < ω ^ α := Real.rpow_pos_of_pos hω α
  have hpos_arg : 0 < α * Real.pi / 2 := by
    have := mul_pos hα.1 Real.pi_pos
    linarith
  have hcos : 0 < Real.cos (α * Real.pi / 2) := by
    refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
    · linarith [Real.pi_pos, hpos_arg]
    · nlinarith [Real.pi_pos, hα.2]
  positivity

/-- **Repaired fractional harmonic oscillator scalar ODE and uniqueness**: for $\omega > 0$,
$\alpha \in (0, 1)$, $C^1$ forcing $f$, and a solution $X_\alpha$ of
$X_\alpha'(t) = \Lambda_{(\omega)}^\alpha X_\alpha(t) + [0, f(t, X_{\alpha, 0}(t))]^\top$ on
$(\tau, \infty)$ continuous on $[\tau, \infty)$ with $X_\alpha(\tau) = X_0$, the trajectory is
$C^2$ on $(\tau, \infty)$, its first component $x_\alpha(t) = X_{\alpha, 0}(t)$ satisfies the
repaired scalar ODE
$x_\alpha''(t) - 2 \omega^\alpha \cos(\alpha\pi/2) x_\alpha'(t) + \omega^{2\alpha} x_\alpha(t)
= \omega^{\alpha - 1} \sin(\alpha\pi/2) f(t, x_\alpha(t))$, and $x_\alpha$ is the unique
solution of `IsRealScalarSecondOrderCauchySol (harmonicFracMatrix ω α) f τ X₀` on
$[\tau, \infty)$. -/
theorem harmonicFrac_scalar_ode_and_unique {ω α : ℝ} (hω : 0 < ω)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    {τ : ℝ} {X₀ : Fin 2 → ℝ} {Xα : ℝ → Fin 2 → ℝ}
    (hXα : ContinuousOn Xα (Set.Ici τ) ∧
      (∀ t > τ, HasDerivAt Xα (harmonicFracMatrix ω α *ᵥ Xα t + ![0, f (t, Xα t 0)]) t) ∧
      Xα τ = X₀) :
    ContDiffOn ℝ 2 Xα (Set.Ioi τ) ∧
      (∀ t > τ,
        iteratedDeriv 2 (fun s ↦ Xα s 0) t -
            2 * ω ^ α * Real.cos (α * Real.pi / 2) * deriv (fun s ↦ Xα s 0) t +
            ω ^ (2 * α) * Xα t 0 =
          ω ^ (α - 1) * Real.sin (α * Real.pi / 2) * f (t, Xα t 0)) ∧
      0 < 2 * ω ^ α * Real.cos (α * Real.pi / 2) ∧
      IsRealScalarSecondOrderCauchySol (harmonicFracMatrix ω α) f τ X₀ (fun s ↦ Xα s 0) ∧
      (∀ y : ℝ → ℝ, IsRealScalarSecondOrderCauchySol (harmonicFracMatrix ω α) f τ X₀ y →
        Set.EqOn y (fun s ↦ Xα s 0) (Set.Ici τ)) := by
  obtain ⟨hcd2, _, _, hode, hscal, huniq⟩ := corol1_real_vector_and_scalar hf hXα
  refine ⟨hcd2, fun t ht ↦ ?_, two_mul_rpow_cos_pos hω hα, hscal, huniq⟩
  have ht_eq := hode t ht
  rw [trace_harmonicFracMatrix hω α, det_harmonicFracMatrix hω α,
    harmonicFracMatrix_apply_zero_one] at ht_eq
  exact ht_eq

private lemma harmonicFrac_half_sol {ω : ℝ} (hω : 0 < ω) :
    let a : ℝ := ω ^ (1 / 2 : ℝ) * (Real.sqrt 2 / 2)
    let Xα : ℝ → Fin 2 → ℝ := fun t ↦
      ![Real.exp (a * t) * Real.cos (a * t), -ω * Real.exp (a * t) * Real.sin (a * t)]
    ∀ t : ℝ, HasDerivAt Xα (harmonicFracMatrix ω (1 / 2) *ᵥ Xα t + ![0, 0]) t := by
  intro a Xα t
  have hω_ne : ω ≠ 0 := hω.ne'
  have harg : (1 / 2 : ℝ) * Real.pi / 2 = Real.pi / 4 := by ring
  have hpow_sub : ω ^ ((1 / 2 : ℝ) - 1) = ω ^ (1 / 2 : ℝ) / ω := by
    rw [Real.rpow_sub hω, Real.rpow_one]
  have he00 : harmonicFracMatrix ω (1 / 2) 0 0 = a := by
    rw [harmonicFracMatrix_apply_zero_zero, harg, Real.cos_pi_div_four, hpow_sub]
    dsimp only [a]
    field_simp
  have he01 : harmonicFracMatrix ω (1 / 2) 0 1 = a / ω := by
    rw [harmonicFracMatrix_apply_zero_one, harg, Real.sin_pi_div_four, hpow_sub]
    dsimp only [a]
    ring
  have he10 : harmonicFracMatrix ω (1 / 2) 1 0 = -ω * a := by
    rw [harmonicFracMatrix_apply_one_zero, harg, Real.sin_pi_div_four, hpow_sub]
    dsimp only [a]
    field_simp
  have he11 : harmonicFracMatrix ω (1 / 2) 1 1 = a := by
    rw [harmonicFracMatrix_apply_one_one, harg, Real.cos_pi_div_four, hpow_sub]
    dsimp only [a]
    field_simp
  refine hasDerivAt_fin_two ?_ ?_
  · have hd := hasDerivAt_exp_mul_cos a a t
    refine hd.congr_deriv ?_
    simp only [Xα, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.add_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, add_zero, he00, he01]
    field_simp
    ring
  · have hd := (hasDerivAt_exp_mul_sin a a t).const_mul (-ω)
    have hcongr : (fun s : ℝ ↦ -ω * (Real.exp (a * s) * Real.sin (a * s))) =
        fun s : ℝ ↦ Xα s 1 := by
      ext s
      simp only [Xα, Matrix.cons_val_one, Matrix.cons_val_zero]
      ring
    rw [hcongr] at hd
    refine hd.congr_deriv ?_
    simp only [Xα, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.add_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, add_zero, he10, he11]
    ring

private lemma iteratedDeriv_two_exp_mul_cos_same_zero (a : ℝ) :
    deriv (fun s ↦ Real.exp (a * s) * Real.cos (a * s)) 0 = a ∧
      iteratedDeriv 2 (fun s ↦ Real.exp (a * s) * Real.cos (a * s)) 0 = 0 := by
  have hd1 : ∀ s : ℝ,
      HasDerivAt (fun u ↦ Real.exp (a * u) * Real.cos (a * u))
        (a * (Real.exp (a * s) * Real.cos (a * s)) -
          a * (Real.exp (a * s) * Real.sin (a * s))) s := fun s ↦ by
    refine (hasDerivAt_exp_mul_cos a a s).congr_deriv ?_
    ring
  have hderiv_fun :
      deriv (fun u ↦ Real.exp (a * u) * Real.cos (a * u)) =
        fun s ↦ a * (Real.exp (a * s) * Real.cos (a * s)) -
          a * (Real.exp (a * s) * Real.sin (a * s)) :=
    funext fun s ↦ (hd1 s).deriv
  have hd2 :
      HasDerivAt
        (fun s ↦ a * (Real.exp (a * s) * Real.cos (a * s)) -
          a * (Real.exp (a * s) * Real.sin (a * s)))
        (a * (Real.exp (a * 0) * (a * Real.cos (a * 0) - a * Real.sin (a * 0))) -
          a * (Real.exp (a * 0) * (a * Real.sin (a * 0) + a * Real.cos (a * 0)))) 0 :=
    ((hasDerivAt_exp_mul_cos a a 0).const_mul a).sub
      ((hasDerivAt_exp_mul_sin a a 0).const_mul a)
  refine ⟨by rw [hderiv_fun]; simp, ?_⟩
  rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv_fun, hd2.deriv]
  simp

/-- **Counterexample to the printed fractional harmonic oscillator equation**: at $\omega = 4$
($m = 1, k = 16$), $\alpha = 1/2$, $f = 0$, $\tau = -1$, and
$X_\alpha(t) = [e^{\sqrt{2} t} \cos(\sqrt{2} t), -4 e^{\sqrt{2} t} \sin(\sqrt{2} t)]^\top$, the
printed left-hand side at $t = 0 > \tau$ evaluates to $12 \ne 0$, refuting both the printed `+`
trace sign and the printed $\omega^{\alpha + 1}$ coefficient. -/
theorem harmonicFrac_printed_ode_counterexample :
    ∃ (ω α τ : ℝ) (f : ℝ × ℝ → ℝ) (X₀ : Fin 2 → ℝ) (Xα : ℝ → Fin 2 → ℝ) (t : ℝ),
      0 < ω ∧ α ∈ Set.Ioo (0 : ℝ) 1 ∧ ContDiff ℝ 1 f ∧ (∀ p, f p = 0) ∧
      ContinuousOn Xα (Set.Ici τ) ∧
      (∀ s : ℝ, HasDerivAt Xα (harmonicFracMatrix ω α *ᵥ Xα s + ![0, f (s, Xα s 0)]) s) ∧
      Xα τ = X₀ ∧ t > τ ∧
      iteratedDeriv 2 (fun s ↦ Xα s 0) t +
          2 * ω ^ α * Real.cos (α * Real.pi / 2) * deriv (fun s ↦ Xα s 0) t +
          ω ^ (α + 1) * Xα t 0 = 12 ∧
      iteratedDeriv 2 (fun s ↦ Xα s 0) t +
          2 * ω ^ α * Real.cos (α * Real.pi / 2) * deriv (fun s ↦ Xα s 0) t +
          ω ^ (α + 1) * Xα t 0 ≠
        ω ^ (α - 1) * Real.sin (α * Real.pi / 2) * f (t, Xα t 0) := by
  have h4_half : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
    rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have ha_eq : (4 : ℝ) ^ (1 / 2 : ℝ) * (Real.sqrt 2 / 2) = Real.sqrt 2 := by
    rw [h4_half]
    ring
  let Xα : ℝ → Fin 2 → ℝ := fun t ↦
    ![Real.exp (Real.sqrt 2 * t) * Real.cos (Real.sqrt 2 * t),
      -4 * Real.exp (Real.sqrt 2 * t) * Real.sin (Real.sqrt 2 * t)]
  have hsol : ∀ s : ℝ, HasDerivAt Xα (harmonicFracMatrix 4 (1 / 2) *ᵥ Xα s + ![0, 0]) s := by
    simpa only [ha_eq] using harmonicFrac_half_sol (ω := 4) (by norm_num)
  have hcont : ContinuousOn Xα (Set.Ici (-1 : ℝ)) :=
    (continuous_iff_continuousAt.mpr fun s ↦ (hsol s).continuousAt).continuousOn
  obtain ⟨hd1, hd2⟩ := iteratedDeriv_two_exp_mul_cos_same_zero (Real.sqrt 2)
  have hx0_fun :
      (fun s ↦ Xα s 0) = fun s ↦ Real.exp (Real.sqrt 2 * s) * Real.cos (Real.sqrt 2 * s) :=
    rfl
  have hpow32 : (4 : ℝ) ^ ((1 / 2 : ℝ) + 1) = 8 := by
    rw [Real.rpow_add (by norm_num), h4_half, Real.rpow_one]
    norm_num
  have hcos_eq : Real.cos ((1 / 2 : ℝ) * Real.pi / 2) = Real.sqrt 2 / 2 := by
    rw [show (1 / 2 : ℝ) * Real.pi / 2 = Real.pi / 4 by ring, Real.cos_pi_div_four]
  have hsqrt2_sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hx0_zero : Xα 0 0 = 1 := by simp [Xα]
  have hlhs_val :
      iteratedDeriv 2 (fun s ↦ Xα s 0) 0 +
          2 * (4 : ℝ) ^ (1 / 2 : ℝ) * Real.cos ((1 / 2 : ℝ) * Real.pi / 2) *
            deriv (fun s ↦ Xα s 0) 0 +
          (4 : ℝ) ^ ((1 / 2 : ℝ) + 1) * Xα 0 0 = 12 := by
    rw [hx0_fun, hd1, hd2, h4_half, hcos_eq, hpow32, hx0_zero]
    linear_combination 2 * hsqrt2_sq
  refine ⟨4, 1 / 2, -1, 0, Xα (-1), Xα, 0, by norm_num, ⟨by norm_num, by norm_num⟩,
    contDiff_const, fun _ ↦ rfl, hcont, fun s ↦ by simpa using hsol s, rfl, by norm_num,
    hlhs_val, ?_⟩
  rw [hlhs_val]
  simp

/-- **Unit-frequency counterexample isolating the printed `+` trace sign**: at $\omega = 1$,
$\alpha = 1/2$, $f = 0$, $\tau = -1$, and $t = 0 > \tau$, where $\omega^{2\alpha} =
\omega^{\alpha + 1} = 1$, the printed left-hand side still fails and evaluates to $2 \ne 0$. -/
theorem harmonicFrac_printed_ode_unit_freq_counterexample :
    ∃ (α τ : ℝ) (f : ℝ × ℝ → ℝ) (X₀ : Fin 2 → ℝ) (Xα : ℝ → Fin 2 → ℝ) (t : ℝ),
      α ∈ Set.Ioo (0 : ℝ) 1 ∧ ContDiff ℝ 1 f ∧ (∀ p, f p = 0) ∧
      ContinuousOn Xα (Set.Ici τ) ∧
      (∀ s : ℝ, HasDerivAt Xα (harmonicFracMatrix 1 α *ᵥ Xα s + ![0, f (s, Xα s 0)]) s) ∧
      Xα τ = X₀ ∧ t > τ ∧
      iteratedDeriv 2 (fun s ↦ Xα s 0) t +
          2 * (1 : ℝ) ^ α * Real.cos (α * Real.pi / 2) * deriv (fun s ↦ Xα s 0) t +
          (1 : ℝ) ^ (α + 1) * Xα t 0 = 2 ∧
      iteratedDeriv 2 (fun s ↦ Xα s 0) t +
          2 * (1 : ℝ) ^ α * Real.cos (α * Real.pi / 2) * deriv (fun s ↦ Xα s 0) t +
          (1 : ℝ) ^ (α + 1) * Xα t 0 ≠
        (1 : ℝ) ^ (α - 1) * Real.sin (α * Real.pi / 2) * f (t, Xα t 0) := by
  let a : ℝ := Real.sqrt 2 / 2
  have ha_eq : (1 : ℝ) ^ (1 / 2 : ℝ) * (Real.sqrt 2 / 2) = a := by simp [a]
  let Xα : ℝ → Fin 2 → ℝ := fun t ↦
    ![Real.exp (a * t) * Real.cos (a * t), -Real.exp (a * t) * Real.sin (a * t)]
  have hsol : ∀ s : ℝ, HasDerivAt Xα (harmonicFracMatrix 1 (1 / 2) *ᵥ Xα s + ![0, 0]) s := by
    have h0 := harmonicFrac_half_sol (ω := 1) one_pos
    simpa only [ha_eq, neg_one_mul] using h0
  have hcont : ContinuousOn Xα (Set.Ici (-1 : ℝ)) :=
    (continuous_iff_continuousAt.mpr fun s ↦ (hsol s).continuousAt).continuousOn
  obtain ⟨hd1, hd2⟩ := iteratedDeriv_two_exp_mul_cos_same_zero a
  have hx0_fun : (fun s ↦ Xα s 0) = fun s ↦ Real.exp (a * s) * Real.cos (a * s) := rfl
  have hcos_eq : Real.cos ((1 / 2 : ℝ) * Real.pi / 2) = Real.sqrt 2 / 2 := by
    rw [show (1 / 2 : ℝ) * Real.pi / 2 = Real.pi / 4 by ring, Real.cos_pi_div_four]
  have hsqrt2_sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hx0_zero : Xα 0 0 = 1 := by simp [Xα]
  have hlhs_val :
      iteratedDeriv 2 (fun s ↦ Xα s 0) 0 +
          2 * (1 : ℝ) ^ (1 / 2 : ℝ) * Real.cos ((1 / 2 : ℝ) * Real.pi / 2) *
            deriv (fun s ↦ Xα s 0) 0 +
          (1 : ℝ) ^ ((1 / 2 : ℝ) + 1) * Xα 0 0 = 2 := by
    rw [hx0_fun, hd1, hd2, hcos_eq, hx0_zero, Real.one_rpow, Real.one_rpow]
    dsimp only [a]
    linear_combination (1 / 2 : ℝ) * hsqrt2_sq
  refine ⟨1 / 2, -1, 0, Xα (-1), Xα, 0, ⟨by norm_num, by norm_num⟩, contDiff_const,
    fun _ ↦ rfl, hcont, fun s ↦ by simpa using hsol s, rfl, by norm_num, hlhs_val, ?_⟩
  rw [hlhs_val]
  simp

end HarmonicOscillator

/-! ### 2. Third-Order Semilinear ODE and Fractional Approximation -/

section ThirdOrderOscillator

/-- First-order system equivalence for the third-order semilinear differential equation
$x'''(t) + \beta x(t) = f(t, x(t))$. -/
theorem thirdOrder_system_iff (β : ℝ) (f : ℝ × ℝ → ℝ) (x : ℝ → ℝ) (t : ℝ)
    (hx : DifferentiableAt ℝ x t) (hdx : DifferentiableAt ℝ (deriv x) t)
    (hddx : DifferentiableAt ℝ (iteratedDeriv 2 x) t) :
    iteratedDeriv 3 x t + β * x t = f (t, x t) ↔
      HasDerivAt (fun s ↦ (![x s, deriv x s, iteratedDeriv 2 x s] : Fin 3 → ℝ))
        (thirdOrderMatrix β *ᵥ ![x t, deriv x t, iteratedDeriv 2 x t] + ![0, 0, f (t, x t)]) t := by
  have hvec0 :
      (thirdOrderMatrix β *ᵥ ![x t, deriv x t, iteratedDeriv 2 x t] + ![0, 0, f (t, x t)]) 0 =
        deriv x t := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, thirdOrderMatrix_zero_zero,
      thirdOrderMatrix_zero_one, thirdOrderMatrix_zero_two]
  have hvec1 :
      (thirdOrderMatrix β *ᵥ ![x t, deriv x t, iteratedDeriv 2 x t] + ![0, 0, f (t, x t)]) 1 =
        iteratedDeriv 2 x t := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, thirdOrderMatrix_one_zero,
      thirdOrderMatrix_one_one, thirdOrderMatrix_one_two]
  have hvec2 :
      (thirdOrderMatrix β *ᵥ ![x t, deriv x t, iteratedDeriv 2 x t] + ![0, 0, f (t, x t)]) 2 =
        -β * x t + f (t, x t) := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, thirdOrderMatrix_two_zero,
      thirdOrderMatrix_two_one, thirdOrderMatrix_two_two]
  have h2 : iteratedDeriv 2 x t = deriv (deriv x) t := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  have h3 : iteratedDeriv 3 x t = deriv (iteratedDeriv 2 x) t := by
    rw [iteratedDeriv_succ]
  constructor
  · intro hode
    refine hasDerivAt_fin_three ?_ ?_ ?_
    · rw [hvec0]
      exact hx.hasDerivAt
    · rw [hvec1, h2]
      exact hdx.hasDerivAt
    · rw [hvec2]
      refine hddx.hasDerivAt.congr_deriv ?_
      linarith [h3, hode]
  · intro hsys
    have hd2 : HasDerivAt (iteratedDeriv 2 x) (-β * x t + f (t, x t)) t := by
      simpa only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, hvec2] using
        (hasDerivAt_pi.mp hsys) 2
    linarith [h3, hd2.deriv]

/-- Positivity of $2 \cos(2 \pi \alpha / 3) + 1$ for $\alpha \in (0, 1)$. -/
theorem two_mul_cos_two_pi_div_three_add_one_pos {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    0 < 2 * Real.cos (2 * Real.pi * α / 3) + 1 := by
  have hcos_lt : Real.cos (2 * Real.pi / 3) < Real.cos (2 * Real.pi * α / 3) :=
    Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity [Real.pi_pos, hα.1])
      (by linarith [Real.pi_pos]) (by nlinarith [Real.pi_pos, hα.2])
  have hcos_two_pi_three : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
    ring
  linarith

/-- **Repaired third-order fractional scalar ODE and uniqueness**: for $\beta > 0$,
$\alpha \in (0, 1)$, $C^2$ forcing $f$, and a solution $X_\alpha$ of
$X_\alpha'(t) = \Lambda_{(\beta)}^\alpha X_\alpha(t) + [0, 0, f(t, X_{\alpha, 0}(t))]^\top$ on
$(\tau, \infty)$ continuous on $[\tau, \infty)$ with $X_\alpha(\tau) = X_0$, the trajectory is
$C^3$ on $(\tau, \infty)$, its first component $x_\alpha(t) = X_{\alpha, 0}(t)$ satisfies the
repaired third-order semilinear scalar equation with positive damping invariants, derivative
forcing $k_{\alpha, 1} \beta^{(\alpha - 2)/3} (f(t, x_\alpha(t)))'$, and scaled forcing
$k_{\alpha, 2} \beta^{(2\alpha - 2)/3} f(t, x_\alpha(t))$, and $x_\alpha$ is the unique
solution of `IsRealScalarThirdOrderCauchySol (thirdOrderFracMatrix β α) f τ X₀` on
$[\tau, \infty)$. -/
theorem thirdOrderFrac_scalar_ode_and_unique {β α : ℝ} (hβ : 0 < β)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    {τ : ℝ} {X₀ : Fin 3 → ℝ} {Xα : ℝ → Fin 3 → ℝ}
    (hXα : ContinuousOn Xα (Set.Ici τ) ∧
      (∀ t > τ, HasDerivAt Xα (thirdOrderFracMatrix β α *ᵥ Xα t + ![0, 0, f (t, Xα t 0)]) t) ∧
      Xα τ = X₀) :
    ContDiffOn ℝ 3 Xα (Set.Ioi τ) ∧
      (∀ t > τ,
        iteratedDeriv 3 (fun s ↦ Xα s 0) t +
            (2 * Real.cos (2 * Real.pi * α / 3) + 1) * β ^ (α / 3) *
              iteratedDeriv 2 (fun s ↦ Xα s 0) t +
            (2 * Real.cos (2 * Real.pi * α / 3) + 1) * β ^ (2 * α / 3) *
              deriv (fun s ↦ Xα s 0) t +
            β ^ α * Xα t 0 +
            kCoeff α 1 * β ^ ((α - 2) / 3) * deriv (fun s ↦ f (s, Xα s 0)) t =
          kCoeff α 2 * β ^ ((2 * α - 2) / 3) * f (t, Xα t 0)) ∧
      0 < 2 * Real.cos (2 * Real.pi * α / 3) + 1 ∧
      IsRealScalarThirdOrderCauchySol (thirdOrderFracMatrix β α) f τ X₀ (fun s ↦ Xα s 0) ∧
      (∀ y : ℝ → ℝ, IsRealScalarThirdOrderCauchySol (thirdOrderFracMatrix β α) f τ X₀ y →
        Set.EqOn y (fun s ↦ Xα s 0) (Set.Ici τ)) := by
  obtain ⟨hcd3, _, _, hode, hscal, huniq⟩ := corol2_real_vector_and_scalar hf hXα
  refine ⟨hcd3, fun t ht ↦ ?_, two_mul_cos_two_pi_div_three_add_one_pos hα, hscal, huniq⟩
  have ht_eq := hode t ht
  have hrpow1 : β ^ ((α - 1) / 3) * β ^ ((α - 1) / 3) = β ^ ((2 * α - 2) / 3) := by
    rw [← Real.rpow_add hβ]
    ring_nf
  have hrpow2 : β ^ (α / 3) * β ^ ((α - 2) / 3) = β ^ ((2 * α - 2) / 3) := by
    rw [← Real.rpow_add hβ]
    ring_nf
  have hcoupling :
      thirdOrderFracMatrix β α 0 1 * thirdOrderFracMatrix β α 1 2 -
          thirdOrderFracMatrix β α 1 1 * thirdOrderFracMatrix β α 0 2 =
        kCoeff α 2 * β ^ ((2 * α - 2) / 3) := by
    rw [thirdOrderFracMatrix_zero_one, thirdOrderFracMatrix_one_two,
      thirdOrderFracMatrix_one_one, thirdOrderFracMatrix_zero_two]
    calc
      kCoeff α 2 * β ^ ((α - 1) / 3) * (kCoeff α 2 * β ^ ((α - 1) / 3)) -
          -kCoeff α 0 * β ^ (α / 3) * (-kCoeff α 1 * β ^ ((α - 2) / 3))
          = kCoeff α 2 ^ 2 * (β ^ ((α - 1) / 3) * β ^ ((α - 1) / 3)) -
              kCoeff α 0 * kCoeff α 1 * (β ^ (α / 3) * β ^ ((α - 2) / 3)) := by ring
      _ = (kCoeff α 2 ^ 2 - kCoeff α 0 * kCoeff α 1) * β ^ ((2 * α - 2) / 3) := by
          rw [hrpow1, hrpow2]; ring
      _ = kCoeff α 2 * β ^ ((2 * α - 2) / 3) := by rw [kCoeff_two_sq_sub_mul α]
  rw [secondInvariant_thirdOrderFracMatrix hβ α, trace_thirdOrderFracMatrix,
    det_thirdOrderFracMatrix hβ α, hcoupling, thirdOrderFracMatrix_zero_two] at ht_eq
  linear_combination ht_eq

private lemma thirdOrderFrac_one_half_eq_printed :
    thirdOrderFracMatrix 1 (1 / 2) = printedThirdOrderFracMatrix 1 (1 / 2) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [printedThirdOrderFracMatrix_def]

/-- **Unforced sign counterexample to the printed third-order fractional equation**: at $\beta = 1$,
$\alpha = 1/2$, $f = 0$, and $\tau = -1$ (where `thirdOrderFracMatrix 1 (1/2)` and
`printedThirdOrderFracMatrix 1 (1/2)` coincide), the oscillatory trajectory with first component
$x_\alpha(t) = e^{-t / 2} \cos(\sqrt{3} t / 2)$ satisfies the matrix system globally, yet at
$t = 0 > \tau$ the printed left-hand side evaluates to $4 \ne 0$. -/
theorem thirdOrderFrac_printed_ode_unforced_counterexample :
    ∃ (β α τ : ℝ) (f : ℝ × ℝ → ℝ) (X₀ : Fin 3 → ℝ) (Xα : ℝ → Fin 3 → ℝ) (t : ℝ),
      0 < β ∧ α ∈ Set.Ioo (0 : ℝ) 1 ∧
      thirdOrderFracMatrix β α = printedThirdOrderFracMatrix β α ∧
      ContDiff ℝ 2 f ∧ (∀ p, f p = 0) ∧
      ContinuousOn Xα (Set.Ici τ) ∧
      (∀ s : ℝ, HasDerivAt Xα (thirdOrderFracMatrix β α *ᵥ Xα s + ![0, 0, f (s, Xα s 0)]) s) ∧
      Xα τ = X₀ ∧ t > τ ∧
      iteratedDeriv 3 (fun s ↦ Xα s 0) t -
          (2 * Real.cos (2 * Real.pi * α / 3) + 1) * β ^ (α / 3) *
            iteratedDeriv 2 (fun s ↦ Xα s 0) t -
          (2 * Real.cos (2 * Real.pi * α / 3) + 1) * β ^ (2 * α / 3) *
            deriv (fun s ↦ Xα s 0) t +
          β ^ α * Xα t 0 = 4 ∧
      iteratedDeriv 3 (fun s ↦ Xα s 0) t -
          (2 * Real.cos (2 * Real.pi * α / 3) + 1) * β ^ (α / 3) *
            iteratedDeriv 2 (fun s ↦ Xα s 0) t -
          (2 * Real.cos (2 * Real.pi * α / 3) + 1) * β ^ (2 * α / 3) *
            deriv (fun s ↦ Xα s 0) t +
          β ^ α * Xα t 0 ≠ f (t, Xα t 0) := by
  obtain ⟨hk0, hk1, hk2⟩ := kCoeff_one_half
  let a : ℝ := -(1 / 2 : ℝ)
  let b : ℝ := Real.sqrt 3 / 2
  let c : ℝ → ℝ := fun s ↦ Real.cos (b * s)
  let s : ℝ → ℝ := fun s ↦ Real.sin (b * s)
  let e : ℝ → ℝ := fun s ↦ Real.exp (a * s)
  let Xα : ℝ → Fin 3 → ℝ := fun t ↦
    ![e t * c t,
      e t * ((1 / 2 : ℝ) * c t - b * s t),
      e t * (-(1 / 2 : ℝ) * c t - b * s t)]
  have hb_sq : b * b = 3 / 4 := by
    dsimp only [b]
    have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    linarith
  have hm00 : thirdOrderFracMatrix 1 (1 / 2) 0 0 = -2 / 3 := by
    rw [thirdOrderFracMatrix_zero_zero, hk0, Real.one_rpow]; norm_num
  have hm01 : thirdOrderFracMatrix 1 (1 / 2) 0 1 = 2 / 3 := by
    rw [thirdOrderFracMatrix_zero_one, hk2, Real.one_rpow, mul_one]
  have hm02 : thirdOrderFracMatrix 1 (1 / 2) 0 2 = 1 / 3 := by
    rw [thirdOrderFracMatrix_zero_two, hk1, Real.one_rpow]; norm_num
  have hm10 : thirdOrderFracMatrix 1 (1 / 2) 1 0 = -1 / 3 := by
    rw [thirdOrderFracMatrix_one_zero, hk1, Real.one_rpow, mul_one]
  have hm11 : thirdOrderFracMatrix 1 (1 / 2) 1 1 = -2 / 3 := by
    rw [thirdOrderFracMatrix_one_one, hk0, Real.one_rpow]; norm_num
  have hm12 : thirdOrderFracMatrix 1 (1 / 2) 1 2 = 2 / 3 := by
    rw [thirdOrderFracMatrix_one_two, hk2, Real.one_rpow, mul_one]
  have hm20 : thirdOrderFracMatrix 1 (1 / 2) 2 0 = -2 / 3 := by
    rw [thirdOrderFracMatrix_two_zero, hk2, Real.one_rpow]; norm_num
  have hm21 : thirdOrderFracMatrix 1 (1 / 2) 2 1 = -1 / 3 := by
    rw [thirdOrderFracMatrix_two_one, hk1, Real.one_rpow, mul_one]
  have hm22 : thirdOrderFracMatrix 1 (1 / 2) 2 2 = -2 / 3 := by
    rw [thirdOrderFracMatrix_two_two, hk0, Real.one_rpow]; norm_num
  have hsol : ∀ t : ℝ, HasDerivAt Xα (thirdOrderFracMatrix 1 (1 / 2) *ᵥ Xα t + ![0, 0, 0]) t := by
    intro t
    refine hasDerivAt_fin_three ?_ ?_ ?_
    · have hd := hasDerivAt_exp_mul_cos a b t
      refine hd.congr_deriv ?_
      simp only [Xα, e, c, s, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.add_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, add_zero, hm00, hm01, hm02, a]
      ring
    · have hd := ((hasDerivAt_exp_mul_cos a b t).const_mul (1 / 2 : ℝ)).sub
        ((hasDerivAt_exp_mul_sin a b t).const_mul b)
      have hd' : HasDerivAt (fun u ↦ Xα u 1) _ t :=
        hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ by
          simp only [Xα, e, c, s, Matrix.cons_val_one, Matrix.cons_val_zero, Pi.sub_apply]
          ring)
      refine hd'.congr_deriv ?_
      simp only [Xα, e, c, s, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.add_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, add_zero, hm10, hm11, hm12, a]
      linear_combination -(Real.exp (-(1 / 2 : ℝ) * t) * Real.cos (b * t)) * hb_sq
    · have hd := ((hasDerivAt_exp_mul_cos a b t).const_mul (-(1 / 2 : ℝ))).sub
        ((hasDerivAt_exp_mul_sin a b t).const_mul b)
      have hd' : HasDerivAt (fun u ↦ Xα u 2) _ t :=
        hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ by
          simp only [Xα, e, c, s, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
            Pi.sub_apply]
          ring)
      refine hd'.congr_deriv ?_
      simp only [Xα, e, c, s, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.add_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, add_zero, hm20, hm21, hm22, a]
      linear_combination -(Real.exp (-(1 / 2 : ℝ) * t) * Real.cos (b * t)) * hb_sq
  have hd_x0 : ∀ u : ℝ,
      HasDerivAt (fun r ↦ e r * c r)
        (e u * (-(1 / 2 : ℝ) * c u - b * s u)) u := fun u ↦ by
    simpa only [a] using hasDerivAt_exp_mul_cos a b u
  have hderiv_x0 : deriv (fun r ↦ e r * c r) = fun u ↦ e u * (-(1 / 2 : ℝ) * c u - b * s u) :=
    funext fun u ↦ (hd_x0 u).deriv
  have hd_x1 : ∀ u : ℝ,
      HasDerivAt (fun r ↦ e r * (-(1 / 2 : ℝ) * c r - b * s r))
        (e u * (-(1 / 2 : ℝ) * c u + b * s u)) u := fun u ↦ by
    have hd := ((hasDerivAt_exp_mul_cos a b u).const_mul (-(1 / 2 : ℝ))).sub
      ((hasDerivAt_exp_mul_sin a b u).const_mul b)
    have hd' : HasDerivAt (fun r ↦ e r * (-(1 / 2 : ℝ) * c r - b * s r)) _ u :=
      hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r ↦ by
        simp only [e, c, s, Pi.sub_apply]; ring)
    refine hd'.congr_deriv ?_
    dsimp only [a, e, c, s]
    linear_combination -(Real.exp (-(1 / 2 : ℝ) * u) * Real.cos (b * u)) * hb_sq
  have hderiv2_x0 :
      iteratedDeriv 2 (fun r ↦ e r * c r) = fun u ↦ e u * (-(1 / 2 : ℝ) * c u + b * s u) := by
    ext u
    rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv_x0, (hd_x1 u).deriv]
  have hd_x2_zero :
      HasDerivAt (fun r ↦ e r * (-(1 / 2 : ℝ) * c r + b * s r)) (e 0 * c 0) 0 := by
    have hd := ((hasDerivAt_exp_mul_cos a b 0).const_mul (-(1 / 2 : ℝ))).add
      ((hasDerivAt_exp_mul_sin a b 0).const_mul b)
    have hd' : HasDerivAt (fun r ↦ e r * (-(1 / 2 : ℝ) * c r + b * s r)) _ 0 :=
      hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r ↦ by
        simp only [e, c, s, Pi.add_apply]; ring)
    refine hd'.congr_deriv ?_
    dsimp only [a, e, c, s]
    linear_combination (Real.exp (-(1 / 2 : ℝ) * 0) * Real.cos (b * 0)) * hb_sq
  have hval1 : deriv (fun r ↦ Xα r 0) 0 = -1 / 2 := by
    change deriv (fun r ↦ e r * c r) 0 = -1 / 2
    rw [hderiv_x0]
    simp [e, c, s]
    norm_num
  have hval2 : iteratedDeriv 2 (fun r ↦ Xα r 0) 0 = -1 / 2 := by
    change iteratedDeriv 2 (fun r ↦ e r * c r) 0 = -1 / 2
    rw [hderiv2_x0]
    simp [e, c, s]
    norm_num
  have hval3 : iteratedDeriv 3 (fun r ↦ Xα r 0) 0 = 1 := by
    change iteratedDeriv 3 (fun r ↦ e r * c r) 0 = 1
    rw [iteratedDeriv_succ, hderiv2_x0, hd_x2_zero.deriv]
    simp [e, c]
  have hcos_eq : 2 * Real.cos (2 * Real.pi * (1 / 2 : ℝ) / 3) + 1 = 2 := by
    rw [show 2 * Real.pi * (1 / 2 : ℝ) / 3 = Real.pi / 3 by ring, Real.cos_pi_div_three]
    norm_num
  have hcont : ContinuousOn Xα (Set.Ici (-1 : ℝ)) :=
    (continuous_iff_continuousAt.mpr fun t ↦ (hsol t).continuousAt).continuousOn
  have hx0_zero : Xα 0 0 = 1 := by simp [Xα, e, c]
  have hlhs_val :
      iteratedDeriv 3 (fun r ↦ Xα r 0) 0 -
          (2 * Real.cos (2 * Real.pi * (1 / 2 : ℝ) / 3) + 1) * (1 : ℝ) ^ ((1 / 2 : ℝ) / 3) *
            iteratedDeriv 2 (fun r ↦ Xα r 0) 0 -
          (2 * Real.cos (2 * Real.pi * (1 / 2 : ℝ) / 3) + 1) * (1 : ℝ) ^ (2 * (1 / 2 : ℝ) / 3) *
            deriv (fun r ↦ Xα r 0) 0 +
          (1 : ℝ) ^ (1 / 2 : ℝ) * Xα 0 0 = 4 := by
    rw [hval3, hval2, hval1, hcos_eq, hx0_zero, Real.one_rpow, Real.one_rpow, Real.one_rpow]
    norm_num
  refine ⟨1, 1 / 2, -1, 0, Xα (-1), Xα, 0, one_pos, ⟨by norm_num, by norm_num⟩,
    thirdOrderFrac_one_half_eq_printed, contDiff_const, fun _ ↦ rfl, hcont,
    fun t ↦ by simpa using hsol t, rfl, by norm_num, hlhs_val, ?_⟩
  rw [hlhs_val]
  simp

/-- **Forced RHS counterexample to the printed third-order fractional equation**: at $\beta = 1$,
$\alpha = 1/2$, constant forcing $f = 1$, $\tau = -1$, and constant equilibrium trajectory
$X_\alpha(t) = [2/3, 1/3, 2/3]^\top$, the printed equation at $t = 0 > \tau$ asserts $2 / 3 = 1$,
which is false. -/
theorem thirdOrderFrac_printed_ode_forced_counterexample :
    ∃ (β α τ : ℝ) (f : ℝ × ℝ → ℝ) (X₀ : Fin 3 → ℝ) (Xα : ℝ → Fin 3 → ℝ) (t : ℝ),
      0 < β ∧ α ∈ Set.Ioo (0 : ℝ) 1 ∧
      thirdOrderFracMatrix β α = printedThirdOrderFracMatrix β α ∧
      ContDiff ℝ 2 f ∧ ContinuousOn Xα (Set.Ici τ) ∧
      (∀ s : ℝ, HasDerivAt Xα (thirdOrderFracMatrix β α *ᵥ Xα s + ![0, 0, f (s, Xα s 0)]) s) ∧
      Xα τ = X₀ ∧ t > τ ∧
      iteratedDeriv 3 (fun s ↦ Xα s 0) t -
          (2 * Real.cos (2 * Real.pi * α / 3) + 1) * β ^ (α / 3) *
            iteratedDeriv 2 (fun s ↦ Xα s 0) t -
          (2 * Real.cos (2 * Real.pi * α / 3) + 1) * β ^ (2 * α / 3) *
            deriv (fun s ↦ Xα s 0) t +
          β ^ α * Xα t 0 = 2 / 3 ∧
      f (t, Xα t 0) = 1 ∧
      iteratedDeriv 3 (fun s ↦ Xα s 0) t -
          (2 * Real.cos (2 * Real.pi * α / 3) + 1) * β ^ (α / 3) *
            iteratedDeriv 2 (fun s ↦ Xα s 0) t -
          (2 * Real.cos (2 * Real.pi * α / 3) + 1) * β ^ (2 * α / 3) *
            deriv (fun s ↦ Xα s 0) t +
          β ^ α * Xα t 0 ≠ f (t, Xα t 0) := by
  obtain ⟨hk0, hk1, hk2⟩ := kCoeff_one_half
  let X₀ : Fin 3 → ℝ := ![(2 / 3 : ℝ), 1 / 3, 2 / 3]
  let Xα : ℝ → Fin 3 → ℝ := fun _ ↦ X₀
  let f : ℝ × ℝ → ℝ := fun _ ↦ 1
  have hr0 : (thirdOrderFracMatrix 1 (1 / 2) *ᵥ X₀ + (![0, 0, 1] : Fin 3 → ℝ)) 0 = 0 := by
    simp only [X₀, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.add_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, add_zero, thirdOrderFracMatrix_zero_zero,
      thirdOrderFracMatrix_zero_one, thirdOrderFracMatrix_zero_two, Real.one_rpow, mul_one]
    rw [hk0, hk1, hk2]
    norm_num
  have hr1 : (thirdOrderFracMatrix 1 (1 / 2) *ᵥ X₀ + (![0, 0, 1] : Fin 3 → ℝ)) 1 = 0 := by
    simp only [X₀, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.add_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, add_zero, thirdOrderFracMatrix_one_zero,
      thirdOrderFracMatrix_one_one, thirdOrderFracMatrix_one_two, Real.one_rpow, mul_one]
    rw [hk0, hk1, hk2]
    norm_num
  have hr2 : (thirdOrderFracMatrix 1 (1 / 2) *ᵥ X₀ + (![0, 0, 1] : Fin 3 → ℝ)) 2 = 0 := by
    simp only [X₀, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.add_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, thirdOrderFracMatrix_two_zero, thirdOrderFracMatrix_two_one,
      thirdOrderFracMatrix_two_two, Real.one_rpow, mul_one]
    rw [hk0, hk1, hk2]
    norm_num
  have hrhs_zero : thirdOrderFracMatrix 1 (1 / 2) *ᵥ X₀ + ![0, 0, 1] = 0 := by
    ext i
    fin_cases i
    exacts [hr0, hr1, hr2]
  have hsol : ∀ s : ℝ,
      HasDerivAt Xα (thirdOrderFracMatrix 1 (1 / 2) *ᵥ Xα s + ![0, 0, f (s, Xα s 0)]) s := by
    intro s
    change HasDerivAt (fun _ : ℝ ↦ X₀) (thirdOrderFracMatrix 1 (1 / 2) *ᵥ X₀ + ![0, 0, 1]) s
    rw [hrhs_zero]
    exact hasDerivAt_const s X₀
  have hconst_x0 : (fun s ↦ Xα s 0) = fun _ : ℝ ↦ (2 / 3 : ℝ) := rfl
  have hx0_zero : Xα 0 0 = 2 / 3 := rfl
  have hlhs_val :
      iteratedDeriv 3 (fun s ↦ Xα s 0) 0 -
          (2 * Real.cos (2 * Real.pi * (1 / 2 : ℝ) / 3) + 1) * (1 : ℝ) ^ ((1 / 2 : ℝ) / 3) *
            iteratedDeriv 2 (fun s ↦ Xα s 0) 0 -
          (2 * Real.cos (2 * Real.pi * (1 / 2 : ℝ) / 3) + 1) * (1 : ℝ) ^ (2 * (1 / 2 : ℝ) / 3) *
            deriv (fun s ↦ Xα s 0) 0 +
          (1 : ℝ) ^ (1 / 2 : ℝ) * Xα 0 0 = 2 / 3 := by
    rw [hconst_x0, hx0_zero]
    simp only [iteratedDeriv_const, Nat.reduceEqDiff, ↓reduceIte, deriv_const', mul_zero,
      sub_zero, Real.one_rpow, one_mul, zero_add]
  refine ⟨1, 1 / 2, -1, f, X₀, Xα, 0, one_pos, ⟨by norm_num, by norm_num⟩,
    thirdOrderFrac_one_half_eq_printed, contDiff_const, continuousOn_const, hsol, rfl,
    by norm_num, hlhs_val, rfl, ?_⟩
  rw [hlhs_val]
  norm_num

end ThirdOrderOscillator

/-! ### 3. Three-Tank Brine Cascade -/

section BrineCascade

/-- Coefficient matrix $C$ for the three-tank brine cascade system with flow rate $r_0$ and tank
volumes $v_1, v_2, v_3$. -/
def brineCascadeMatrix (r₀ v₁ v₂ v₃ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![-r₀ / v₁, 0, 0], ![r₀ / v₁, -r₀ / v₂, 0], ![0, r₀ / v₂, -r₀ / v₃]]

/-- Definitional expansion of `brineCascadeMatrix`. -/
theorem brineCascadeMatrix_def (r₀ v₁ v₂ v₃ : ℝ) :
    brineCascadeMatrix r₀ v₁ v₂ v₃ =
      Matrix.of ![![-r₀ / v₁, 0, 0], ![r₀ / v₁, -r₀ / v₂, 0], ![0, r₀ / v₂, -r₀ / v₃]] := by
  rw [brineCascadeMatrix]

@[simp, grind =]
theorem brineCascadeMatrix_zero_zero (r₀ v₁ v₂ v₃ : ℝ) :
    brineCascadeMatrix r₀ v₁ v₂ v₃ 0 0 = -r₀ / v₁ := by
  simp [brineCascadeMatrix]

@[simp, grind =]
theorem brineCascadeMatrix_zero_one (r₀ v₁ v₂ v₃ : ℝ) :
    brineCascadeMatrix r₀ v₁ v₂ v₃ 0 1 = 0 := by
  simp [brineCascadeMatrix]

@[simp, grind =]
theorem brineCascadeMatrix_zero_two (r₀ v₁ v₂ v₃ : ℝ) :
    brineCascadeMatrix r₀ v₁ v₂ v₃ 0 2 = 0 := by
  simp [brineCascadeMatrix]

@[simp, grind =]
theorem brineCascadeMatrix_one_zero (r₀ v₁ v₂ v₃ : ℝ) :
    brineCascadeMatrix r₀ v₁ v₂ v₃ 1 0 = r₀ / v₁ := by
  simp [brineCascadeMatrix]

@[simp, grind =]
theorem brineCascadeMatrix_one_one (r₀ v₁ v₂ v₃ : ℝ) :
    brineCascadeMatrix r₀ v₁ v₂ v₃ 1 1 = -r₀ / v₂ := by
  simp [brineCascadeMatrix]

@[simp, grind =]
theorem brineCascadeMatrix_one_two (r₀ v₁ v₂ v₃ : ℝ) :
    brineCascadeMatrix r₀ v₁ v₂ v₃ 1 2 = 0 := by
  simp [brineCascadeMatrix]

@[simp, grind =]
theorem brineCascadeMatrix_two_zero (r₀ v₁ v₂ v₃ : ℝ) :
    brineCascadeMatrix r₀ v₁ v₂ v₃ 2 0 = 0 := by
  simp [brineCascadeMatrix]

@[simp, grind =]
theorem brineCascadeMatrix_two_one (r₀ v₁ v₂ v₃ : ℝ) :
    brineCascadeMatrix r₀ v₁ v₂ v₃ 2 1 = r₀ / v₂ := by
  simp [brineCascadeMatrix]

@[simp, grind =]
theorem brineCascadeMatrix_two_two (r₀ v₁ v₂ v₃ : ℝ) :
    brineCascadeMatrix r₀ v₁ v₂ v₃ 2 2 = -r₀ / v₃ := by
  simp [brineCascadeMatrix]

/-- Trace of `brineCascadeMatrix r₀ v₁ v₂ v₃`. -/
@[simp, grind =]
theorem trace_brineCascadeMatrix (r₀ v₁ v₂ v₃ : ℝ) :
    (brineCascadeMatrix r₀ v₁ v₂ v₃).trace = -r₀ * (1 / v₁ + 1 / v₂ + 1 / v₃) := by
  simp only [Matrix.trace, Fin.sum_univ_three, Matrix.diag_apply,
    brineCascadeMatrix_zero_zero, brineCascadeMatrix_one_one, brineCascadeMatrix_two_two]
  ring

/-- Trace of the square `(brineCascadeMatrix r₀ v₁ v₂ v₃) ^ 2`. -/
@[simp, grind =]
theorem trace_sq_brineCascadeMatrix (r₀ v₁ v₂ v₃ : ℝ) :
    (brineCascadeMatrix r₀ v₁ v₂ v₃ ^ 2).trace =
      r₀ ^ 2 * (1 / v₁ ^ 2 + 1 / v₂ ^ 2 + 1 / v₃ ^ 2) := by
  simp only [sq, Matrix.trace, Fin.sum_univ_three, Matrix.diag_apply, Matrix.mul_apply,
    brineCascadeMatrix_zero_zero, brineCascadeMatrix_zero_one, brineCascadeMatrix_zero_two,
    brineCascadeMatrix_one_zero, brineCascadeMatrix_one_one, brineCascadeMatrix_one_two,
    brineCascadeMatrix_two_zero, brineCascadeMatrix_two_one, brineCascadeMatrix_two_two]
  ring

/-- Determinant of `brineCascadeMatrix r₀ v₁ v₂ v₃`. -/
@[simp, grind =]
theorem det_brineCascadeMatrix (r₀ v₁ v₂ v₃ : ℝ) :
    (brineCascadeMatrix r₀ v₁ v₂ v₃).det = -r₀ ^ 3 / (v₁ * v₂ * v₃) := by
  rw [Matrix.det_fin_three]
  simp only [brineCascadeMatrix_zero_zero, brineCascadeMatrix_zero_one, brineCascadeMatrix_zero_two,
    brineCascadeMatrix_one_zero, brineCascadeMatrix_one_one, brineCascadeMatrix_one_two,
    brineCascadeMatrix_two_zero, brineCascadeMatrix_two_one, brineCascadeMatrix_two_two]
  ring

/-- Equivalence between the three-tank chemical balance equations and the first-order matrix
system $X'(t) = C X(t)$. -/
theorem brineCascade_system_iff (r₀ v₁ v₂ v₃ : ℝ) (X : ℝ → Fin 3 → ℝ) (t : ℝ) :
    (HasDerivAt (fun s ↦ X s 0) (-(r₀ / v₁) * X t 0) t ∧
      HasDerivAt (fun s ↦ X s 1) ((r₀ / v₁) * X t 0 - (r₀ / v₂) * X t 1) t ∧
      HasDerivAt (fun s ↦ X s 2) ((r₀ / v₂) * X t 1 - (r₀ / v₃) * X t 2) t) ↔
      HasDerivAt X (brineCascadeMatrix r₀ v₁ v₂ v₃ *ᵥ X t) t := by
  have hr0 : (brineCascadeMatrix r₀ v₁ v₂ v₃ *ᵥ X t) 0 = -(r₀ / v₁) * X t 0 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
  have hr1 :
      (brineCascadeMatrix r₀ v₁ v₂ v₃ *ᵥ X t) 1 = (r₀ / v₁) * X t 0 - (r₀ / v₂) * X t 1 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
  have hr2 :
      (brineCascadeMatrix r₀ v₁ v₂ v₃ *ᵥ X t) 2 = (r₀ / v₂) * X t 1 - (r₀ / v₃) * X t 2 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
  constructor
  · rintro ⟨h0, h1, h2⟩
    refine hasDerivAt_fin_three ?_ ?_ ?_
    · rwa [hr0]
    · rwa [hr1]
    · rwa [hr2]
  · intro h
    rw [hasDerivAt_pi] at h
    refine ⟨?_, ?_, ?_⟩
    · simpa only [hr0] using h 0
    · simpa only [hr1] using h 1
    · simpa only [hr2] using h 2

/-- **Repaired componentwise third-order brine cascade equation**: every coordinate $x_j(t)$ of a
solution to $X'(t) = C X(t)$ on $(0, \infty)$ with $X(0) = X_0$ satisfies the third-order linear
ODE with `+` signs on both the $x_j''$ and $x_j$ terms. -/
theorem brineCascade_third_order_component {r₀ v₁ v₂ v₃ : ℝ} {X₀ : Fin 3 → ℝ}
    {X : ℝ → Fin 3 → ℝ}
    (hX : ∀ t > 0, HasDerivAt X (brineCascadeMatrix r₀ v₁ v₂ v₃ *ᵥ X t) t) (hinit : X 0 = X₀)
    (j : Fin 3) :
    (∀ t > 0,
      iteratedDeriv 3 (fun s ↦ X s j) t +
          (r₀ * (1 / v₁ + 1 / v₂ + 1 / v₃)) * iteratedDeriv 2 (fun s ↦ X s j) t +
          ((r₀ ^ 2 / 2) *
            ((1 / v₁ + 1 / v₂ + 1 / v₃) ^ 2 - (1 / v₁ ^ 2 + 1 / v₂ ^ 2 + 1 / v₃ ^ 2))) *
            deriv (fun s ↦ X s j) t +
          (r₀ ^ 3 / (v₁ * v₂ * v₃)) * X t j = 0) ∧
      X 0 = X₀ := by
  let C : Matrix (Fin 3) (Fin 3) ℝ := brineCascadeMatrix r₀ v₁ v₂ v₃
  let CC : Matrix (Fin 3) (Fin 3) ℂ := C.map Complex.ofReal
  let XC : ℝ → Fin 3 → ℂ := fun t ↦ complexifyVecCLM 3 (X t)
  have hXC_sol : IsLinearOdeSolOn CC XC (Set.Ioi 0) := by
    rw [isLinearOdeSolOn_iff]
    intro t ht
    have hd := (complexifyVecCLM 3).hasFDerivAt.comp_hasDerivAt t (hX t ht)
    refine hd.congr_deriv ?_
    change complexifyVecCLM 3 (C *ᵥ X t) = CC *ᵥ XC t
    exact (map_ofReal_mulVec C (X t)).symm
  have hXC_cd : ContDiffOn ℝ ⊤ XC (Set.Ioi 0) :=
    contDiffOn_top_of_isLinearOdeSolOn isOpen_Ioi hXC_sol
  have hX_cd : ContDiffOn ℝ ⊤ X (Set.Ioi 0) :=
    ((reVecCLM 3).contDiff.comp_contDiffOn hXC_cd).congr
      fun s _ ↦ (reVecCLM_complexifyVecCLM 3 (X s)).symm
  refine ⟨fun t ht ↦ ?_, hinit⟩
  have hca_x : ContDiffAt ℝ ⊤ X t := hX_cd.contDiffAt (isOpen_Ioi.mem_nhds ht)
  have hca_j : ContDiffAt ℝ ⊤ (fun s ↦ X s j) t := by
    simpa only [Function.comp_def, ContinuousLinearMap.proj_apply] using
      (ContinuousLinearMap.proj (R := ℝ) j).contDiff.contDiffAt.comp t hca_x
  have hch := cayley_hamilton_ziebur_fin_three isOpen_Ioi hXC_sol j ht
  have hi3 : iteratedDeriv 3 (fun s ↦ XC s j) t =
      Complex.ofReal (iteratedDeriv 3 (fun s ↦ X s j) t) := by
    simpa only [XC, complexifyVecCLM_apply, Complex.ofRealCLM_apply] using
      iteratedDeriv_clm_comp Complex.ofRealCLM hca_j (k := 3) le_top
  have hi2 : iteratedDeriv 2 (fun s ↦ XC s j) t =
      Complex.ofReal (iteratedDeriv 2 (fun s ↦ X s j) t) := by
    simpa only [XC, complexifyVecCLM_apply, Complex.ofRealCLM_apply] using
      iteratedDeriv_clm_comp Complex.ofRealCLM hca_j (k := 2) le_top
  have hi1 : deriv (fun s ↦ XC s j) t = Complex.ofReal (deriv (fun s ↦ X s j) t) := by
    simpa only [XC, complexifyVecCLM_apply, iteratedDeriv_one, Complex.ofRealCLM_apply] using
      iteratedDeriv_clm_comp Complex.ofRealCLM hca_j (k := 1) le_top
  rw [hi3, hi2, hi1, map_ofReal_trace, map_ofReal_sq_trace, map_ofReal_det] at hch
  have hR :
      iteratedDeriv 3 (fun s ↦ X s j) t - C.trace * iteratedDeriv 2 (fun s ↦ X s j) t +
          (1 / 2 : ℝ) * (C.trace ^ 2 - (C ^ 2).trace) * deriv (fun s ↦ X s j) t -
          C.det * X t j = 0 := by
    apply Complex.ofReal_inj.mp
    push_cast
    exact hch
  dsimp only [C] at hR
  rw [trace_brineCascadeMatrix, trace_sq_brineCascadeMatrix, det_brineCascadeMatrix] at hR
  linear_combination hR

/-- **Repaired vector third-order brine cascade equation**: any solution of $X'(t) = C X(t)$ on
$(0, \infty)$ with $X(0) = X_0$ satisfies
$X'''(t) + r_0 (1/v_1 + 1/v_2 + 1/v_3) X''(t) + \frac{r_0^2}{2} ((1/v_1 + 1/v_2 + 1/v_3)^2 -
(1/v_1^2 + 1/v_2^2 + 1/v_3^2)) X'(t) + \frac{r_0^3}{v_1 v_2 v_3} X(t) = 0$ on $(0, \infty)$. -/
theorem brineCascade_third_order_vector {r₀ v₁ v₂ v₃ : ℝ} {X₀ : Fin 3 → ℝ} {X : ℝ → Fin 3 → ℝ}
    (hX : ∀ t > 0, HasDerivAt X (brineCascadeMatrix r₀ v₁ v₂ v₃ *ᵥ X t) t) (hinit : X 0 = X₀) :
    (∀ t > 0,
      iteratedDeriv 3 X t +
          (r₀ * (1 / v₁ + 1 / v₂ + 1 / v₃)) • iteratedDeriv 2 X t +
          ((r₀ ^ 2 / 2) *
            ((1 / v₁ + 1 / v₂ + 1 / v₃) ^ 2 - (1 / v₁ ^ 2 + 1 / v₂ ^ 2 + 1 / v₃ ^ 2))) •
            deriv X t +
          (r₀ ^ 3 / (v₁ * v₂ * v₃)) • X t = 0) ∧
      X 0 = X₀ := by
  let C : Matrix (Fin 3) (Fin 3) ℝ := brineCascadeMatrix r₀ v₁ v₂ v₃
  let CC : Matrix (Fin 3) (Fin 3) ℂ := C.map Complex.ofReal
  let XC : ℝ → Fin 3 → ℂ := fun t ↦ complexifyVecCLM 3 (X t)
  have hXC_sol : IsLinearOdeSolOn CC XC (Set.Ioi 0) := by
    rw [isLinearOdeSolOn_iff]
    intro t ht
    have hd := (complexifyVecCLM 3).hasFDerivAt.comp_hasDerivAt t (hX t ht)
    refine hd.congr_deriv ?_
    change complexifyVecCLM 3 (C *ᵥ X t) = CC *ᵥ XC t
    exact (map_ofReal_mulVec C (X t)).symm
  have hX_cd : ContDiffOn ℝ ⊤ X (Set.Ioi 0) :=
    ((reVecCLM 3).contDiff.comp_contDiffOn
      (contDiffOn_top_of_isLinearOdeSolOn isOpen_Ioi hXC_sol)).congr
      fun s _ ↦ (reVecCLM_complexifyVecCLM 3 (X s)).symm
  refine ⟨fun t ht ↦ ?_, hinit⟩
  have hca : ContDiffAt ℝ ⊤ X t := hX_cd.contDiffAt (isOpen_Ioi.mem_nhds ht)
  ext j
  have hp3 : iteratedDeriv 3 X t j = iteratedDeriv 3 (fun s ↦ X s j) t := by
    simpa only [ContinuousLinearMap.proj_apply] using
      (iteratedDeriv_clm_comp (ContinuousLinearMap.proj (R := ℝ) j) hca (k := 3) le_top).symm
  have hp2 : iteratedDeriv 2 X t j = iteratedDeriv 2 (fun s ↦ X s j) t := by
    simpa only [ContinuousLinearMap.proj_apply] using
      (iteratedDeriv_clm_comp (ContinuousLinearMap.proj (R := ℝ) j) hca (k := 2) le_top).symm
  have hp1 : deriv X t j = deriv (fun s ↦ X s j) t := by
    simpa only [iteratedDeriv_one, ContinuousLinearMap.proj_apply] using
      (iteratedDeriv_clm_comp (ContinuousLinearMap.proj (R := ℝ) j) hca (k := 1) le_top).symm
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hp3, hp2, hp1]
  exact (brineCascade_third_order_component hX hinit j).1 t ht

/-- **Asymptotic salt washout**: for any positive flow rate $r_0 > 0$ and tank volumes
$v_1, v_2, v_3 > 0$ (including equal-volume regimes $0 < v_1 \le v_2 \le v_3$), every global
solution of $X'(t) = C X(t)$ decays exponentially to $0$ as $t \to +\infty$. -/
theorem tendsto_brineCascade_atTop_zero {r₀ v₁ v₂ v₃ : ℝ} (hr₀ : 0 < r₀) (hv₁ : 0 < v₁)
    (hv₂ : 0 < v₂) (hv₃ : 0 < v₃) {X : ℝ → Fin 3 → ℝ}
    (hX : ∀ t : ℝ, HasDerivAt X (brineCascadeMatrix r₀ v₁ v₂ v₃ *ᵥ X t) t) :
    Filter.Tendsto X Filter.atTop (nhds 0) := by
  let a₁ : ℝ := r₀ / v₁
  let a₂ : ℝ := r₀ / v₂
  let a₃ : ℝ := r₀ / v₃
  have ha₁ : 0 < a₁ := div_pos hr₀ hv₁
  have ha₂ : 0 < a₂ := div_pos hr₀ hv₂
  have ha₃ : 0 < a₃ := div_pos hr₀ hv₃
  let δ : ℝ := min a₁ (min a₂ a₃) / 2
  have hδ : 0 < δ := half_pos (lt_min ha₁ (lt_min ha₂ ha₃))
  have hδ₁ : 2 * δ ≤ a₁ := by dsimp only [δ]; linarith [min_le_left a₁ (min a₂ a₃)]
  have hδ₂ : 2 * δ ≤ a₂ := by
    dsimp only [δ]; linarith [min_le_right a₁ (min a₂ a₃), min_le_left a₂ a₃]
  have hδ₃ : 2 * δ ≤ a₃ := by
    dsimp only [δ]; linarith [min_le_right a₁ (min a₂ a₃), min_le_right a₂ a₃]
  let c₃ : ℝ := 1
  let c₂ : ℝ := 4 * a₂ / a₃ + 1
  let c₁ : ℝ := 4 * c₂ * a₁ / a₂ + 1
  have hc₃ : 0 < c₃ := one_pos
  have hc₂ : 0 < c₂ := by dsimp only [c₂]; positivity
  have hc₁ : 0 < c₁ := by dsimp only [c₁]; positivity
  let V : ℝ → ℝ := fun t ↦ c₁ * X t 0 ^ 2 + c₂ * X t 1 ^ 2 + c₃ * X t 2 ^ 2
  let W : ℝ → ℝ := fun t ↦ Real.exp (2 * δ * t) * V t
  have hV_deriv : ∀ t : ℝ,
      HasDerivAt V
        (-2 * c₁ * a₁ * X t 0 ^ 2 + 2 * c₂ * a₁ * X t 0 * X t 1 -
          2 * c₂ * a₂ * X t 1 ^ 2 + 2 * c₃ * a₂ * X t 1 * X t 2 -
          2 * c₃ * a₃ * X t 2 ^ 2) t := by
    intro t
    have hsys := (brineCascade_system_iff r₀ v₁ v₂ v₃ X t).mpr (hX t)
    have h0 := (hsys.1.pow 2).const_mul c₁
    have h1 := (hsys.2.1.pow 2).const_mul c₂
    have h2 := (hsys.2.2.pow 2).const_mul c₃
    refine ((h0.add h1).add h2).congr_deriv ?_
    dsimp only [a₁, a₂, a₃]
    ring
  have hW_deriv : ∀ t : ℝ, HasDerivAt W
      (Real.exp (2 * δ * t) *
        (-2 * c₁ * a₁ * X t 0 ^ 2 + 2 * c₂ * a₁ * X t 0 * X t 1 -
          2 * c₂ * a₂ * X t 1 ^ 2 + 2 * c₃ * a₂ * X t 1 * X t 2 -
          2 * c₃ * a₃ * X t 2 ^ 2 + 2 * δ * V t)) t := by
    intro t
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (2 * δ * s))
        (Real.exp (2 * δ * t) * (2 * δ)) t := by
      simpa only [mul_one] using ((hasDerivAt_id' t).const_mul (2 * δ)).exp
    refine (hexp.mul (hV_deriv t)).congr_deriv ?_
    ring
  have hW_nonpos : ∀ t : ℝ, deriv W t ≤ 0 := by
    intro t
    rw [(hW_deriv t).deriv]
    refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ?_
    have hle1 : (-2 * c₁ * a₁ + 2 * δ * c₁) * X t 0 ^ 2 ≤ -(c₁ * a₁) * X t 0 ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left (show 2 * δ - 2 * a₁ ≤ -a₁ by linarith [hδ₁])
        (show 0 ≤ c₁ * X t 0 ^ 2 by positivity)
      linarith
    have hle2 : (-2 * c₂ * a₂ + 2 * δ * c₂) * X t 1 ^ 2 ≤ -(c₂ * a₂) * X t 1 ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left (show 2 * δ - 2 * a₂ ≤ -a₂ by linarith [hδ₂])
        (show 0 ≤ c₂ * X t 1 ^ 2 by positivity)
      linarith
    have hle3 : (-2 * c₃ * a₃ + 2 * δ * c₃) * X t 2 ^ 2 ≤ -(c₃ * a₃) * X t 2 ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left (show 2 * δ - 2 * a₃ ≤ -a₃ by linarith [hδ₃])
        (show 0 ≤ c₃ * X t 2 ^ 2 by positivity)
      linarith
    have hsos1 : 0 ≤ (c₂ / (2 * a₂)) * (2 * a₁ * X t 0 - a₂ * X t 1) ^ 2 := by positivity
    have hsos2 : 0 ≤ (1 / a₃) * (a₂ * X t 1 - a₃ * X t 2) ^ 2 := by positivity
    have hsq1 :
        (c₂ / (2 * a₂)) * (2 * a₁ * X t 0 - a₂ * X t 1) ^ 2 =
          (2 * c₂ * a₁ ^ 2 / a₂) * X t 0 ^ 2 - 2 * c₂ * a₁ * X t 0 * X t 1 +
            (c₂ * a₂ / 2) * X t 1 ^ 2 := by
      field_simp
      ring
    have hsq2 :
        (1 / a₃) * (a₂ * X t 1 - a₃ * X t 2) ^ 2 =
          (a₂ ^ 2 / a₃) * X t 1 ^ 2 - 2 * a₂ * X t 1 * X t 2 + a₃ * X t 2 ^ 2 := by
      field_simp
      ring
    have hexcess1 :
        (c₁ * a₁ - 2 * c₂ * a₁ ^ 2 / a₂) * X t 0 ^ 2 =
          (2 * c₂ * a₁ ^ 2 / a₂ + a₁) * X t 0 ^ 2 := by
      dsimp only [c₁]
      field_simp
      ring
    have hexcess2 :
        (c₂ * a₂ / 2 - a₂ ^ 2 / a₃) * X t 1 ^ 2 =
          (a₂ ^ 2 / a₃ + a₂ / 2) * X t 1 ^ 2 := by
      dsimp only [c₂]
      field_simp
      ring
    have hrem1 : 0 ≤ (2 * c₂ * a₁ ^ 2 / a₂ + a₁) * X t 0 ^ 2 := by positivity
    have hrem2 : 0 ≤ (a₂ ^ 2 / a₃ + a₂ / 2) * X t 1 ^ 2 := by positivity
    dsimp only [V, c₃] at hle1 hle2 hle3 ⊢
    linarith
  have hW_anti : Antitone W :=
    antitone_of_deriv_nonpos (fun t ↦ (hW_deriv t).differentiableAt) hW_nonpos
  have hV_bound : ∀ t ≥ 0, V t ≤ V 0 * Real.exp (-(2 * δ * t)) := by
    intro t ht
    have hWt : W t ≤ W 0 := hW_anti ht
    have hW0 : W 0 = V 0 := by simp [W]
    rw [hW0] at hWt
    calc
      V t = Real.exp (-(2 * δ * t)) * W t := by
        dsimp only [W]
        rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
      _ ≤ Real.exp (-(2 * δ * t)) * V 0 := mul_le_mul_of_nonneg_left hWt (Real.exp_pos _).le
      _ = V 0 * Real.exp (-(2 * δ * t)) := mul_comm _ _
  have hexp_tend : Filter.Tendsto (fun t : ℝ ↦ Real.exp (-(2 * δ * t))) Filter.atTop (nhds 0) := by
    have hmul : Filter.Tendsto (fun t : ℝ ↦ -(2 * δ * t)) Filter.atTop Filter.atBot :=
      Filter.tendsto_neg_atTop_atBot.comp
        (Filter.Tendsto.const_mul_atTop (by positivity) Filter.tendsto_id)
    exact Real.tendsto_exp_atBot.comp hmul
  rw [tendsto_pi_nhds]
  intro i
  have hsq_tend : Filter.Tendsto (fun t : ℝ ↦ X t i ^ 2) Filter.atTop (nhds 0) := by
    let c : Fin 3 → ℝ := ![c₁, c₂, c₃]
    have hci : 0 < c i := by fin_cases i <;> assumption
    have hupper : Filter.Tendsto (fun t : ℝ ↦ (V 0 / c i) * Real.exp (-(2 * δ * t)))
        Filter.atTop (nhds 0) := by
      simpa only [mul_zero] using hexp_tend.const_mul (V 0 / c i)
    refine squeeze_zero' (Filter.Eventually.of_forall fun t ↦ sq_nonneg (X t i)) ?_ hupper
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
    have hV_ge : c i * X t i ^ 2 ≤ V t := by
      fin_cases i
      · have h12 : 0 ≤ c₂ * X t 1 ^ 2 + c₃ * X t 2 ^ 2 := by positivity
        change c₁ * X t 0 ^ 2 ≤ c₁ * X t 0 ^ 2 + c₂ * X t 1 ^ 2 + c₃ * X t 2 ^ 2
        linarith
      · have h02 : 0 ≤ c₁ * X t 0 ^ 2 + c₃ * X t 2 ^ 2 := by positivity
        change c₂ * X t 1 ^ 2 ≤ c₁ * X t 0 ^ 2 + c₂ * X t 1 ^ 2 + c₃ * X t 2 ^ 2
        linarith
      · have h01 : 0 ≤ c₁ * X t 0 ^ 2 + c₂ * X t 1 ^ 2 := by positivity
        change c₃ * X t 2 ^ 2 ≤ c₁ * X t 0 ^ 2 + c₂ * X t 1 ^ 2 + c₃ * X t 2 ^ 2
        linarith
    have hle := hV_ge.trans (hV_bound t ht)
    rw [← mul_div_right_comm, le_div_iff₀ hci]
    linarith
  have habs : Filter.Tendsto (fun t : ℝ ↦ |X t i|) Filter.atTop (nhds 0) := by
    have hsqrt :
        Filter.Tendsto (fun t : ℝ ↦ Real.sqrt (X t i ^ 2)) Filter.atTop (nhds (Real.sqrt 0)) :=
      Real.continuous_sqrt.continuousAt.tendsto.comp hsq_tend
    simpa only [Real.sqrt_sq_eq_abs, Real.sqrt_zero] using hsqrt
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using habs)

/-- **Counterexample to the printed signs in the third-order brine cascade equation**: at
$r_0 = 1$, $v_1 = v_2 = v_3 = 1$, $X_0 = [1, 0, 0]^\top$, and
$X(t) = [e^{-t}, t e^{-t}, (t^2 / 2) e^{-t}]^\top$, at $t = 1 > 0$ the printed third-order vector
expression evaluates in component $0$ to $-8 e^{-1} \ne 0$. -/
theorem brineCascade_printed_ode_counterexample :
    ∃ (r₀ v₁ v₂ v₃ : ℝ) (X₀ : Fin 3 → ℝ) (X : ℝ → Fin 3 → ℝ) (t : ℝ),
      0 < r₀ ∧ 0 < v₁ ∧ v₁ ≤ v₂ ∧ v₂ ≤ v₃ ∧
      (∀ s : ℝ, HasDerivAt X (brineCascadeMatrix r₀ v₁ v₂ v₃ *ᵥ X s) s) ∧
      X 0 = X₀ ∧ t > 0 ∧
      iteratedDeriv 3 X t -
          (r₀ * (1 / v₁ + 1 / v₂ + 1 / v₃)) • iteratedDeriv 2 X t +
          ((r₀ ^ 2 / 2) *
            ((1 / v₁ + 1 / v₂ + 1 / v₃) ^ 2 - (1 / v₁ ^ 2 + 1 / v₂ ^ 2 + 1 / v₃ ^ 2))) •
            deriv X t -
          (r₀ ^ 3 / (v₁ * v₂ * v₃)) • X t ≠ 0 := by
  let X₀ : Fin 3 → ℝ := ![1, 0, 0]
  let X : ℝ → Fin 3 → ℝ := fun s ↦
    ![Real.exp (-s), s * Real.exp (-s), (s ^ 2 / 2) * Real.exp (-s)]
  have hexp_neg (s : ℝ) : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (-Real.exp (-s)) s :=
    (hasDerivAt_id' s).fun_neg.exp.congr_deriv (by ring)
  have hsol : ∀ s : ℝ, HasDerivAt X (brineCascadeMatrix 1 1 1 1 *ᵥ X s) s := by
    intro s
    rw [← brineCascade_system_iff]
    refine ⟨?_, ?_, ?_⟩
    · refine (hexp_neg s).congr_deriv ?_
      simp [X]
    · have hprod := (hasDerivAt_id s).mul (hexp_neg s)
      refine hprod.congr_deriv ?_
      simp [X]
      ring
    · have hpow : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) s s := by
        simpa [mul_div_cancel_left₀] using (hasDerivAt_pow 2 s).div_const (2 : ℝ)
      have hprod := hpow.mul (hexp_neg s)
      refine hprod.congr_deriv ?_
      simp [X]
      ring
  have hinit : X 0 = X₀ := by ext i; fin_cases i <;> simp [X, X₀]
  have hX_cd : ContDiff ℝ ⊤ X := by
    rw [contDiff_pi]
    intro i
    fin_cases i
    · exact Real.contDiff_exp.comp contDiff_id.neg
    · exact contDiff_id.mul (Real.contDiff_exp.comp contDiff_id.neg)
    · exact ((contDiff_id.pow 2).div_const 2).mul (Real.contDiff_exp.comp contDiff_id.neg)
  have hd1 : deriv (fun s : ℝ ↦ Real.exp (-s)) = fun s ↦ -Real.exp (-s) :=
    funext fun s ↦ (hexp_neg s).deriv
  have hd2 : iteratedDeriv 2 (fun s : ℝ ↦ Real.exp (-s)) = fun s ↦ Real.exp (-s) := by
    ext s
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1,
      ((hexp_neg s).fun_neg.congr_deriv (neg_neg _)).deriv]
  have hd3 : iteratedDeriv 3 (fun s : ℝ ↦ Real.exp (-s)) = fun s ↦ -Real.exp (-s) := by
    ext s
    rw [iteratedDeriv_succ, hd2, (hexp_neg s).deriv]
  refine ⟨1, 1, 1, 1, X₀, X, 1, one_pos, one_pos, le_rfl, le_rfl, hsol, hinit, one_pos, ?_⟩
  intro hbad
  have hbad0 := congr_fun hbad 0
  have hca : ContDiffAt ℝ ⊤ X 1 := hX_cd.contDiffAt
  have hp3 : iteratedDeriv 3 X 1 0 = iteratedDeriv 3 (fun s ↦ X s 0) 1 := by
    simpa only [ContinuousLinearMap.proj_apply] using
      (iteratedDeriv_clm_comp (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 3)) hca
        (k := 3) le_top).symm
  have hp2 : iteratedDeriv 2 X 1 0 = iteratedDeriv 2 (fun s ↦ X s 0) 1 := by
    simpa only [ContinuousLinearMap.proj_apply] using
      (iteratedDeriv_clm_comp (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 3)) hca
        (k := 2) le_top).symm
  have hp1 : deriv X 1 0 = deriv (fun s ↦ X s 0) 1 := by
    simpa only [iteratedDeriv_one, ContinuousLinearMap.proj_apply] using
      (iteratedDeriv_clm_comp (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 3)) hca
        (k := 1) le_top).symm
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hp3, hp2, hp1,
    hd1, hd2, hd3, X, Matrix.cons_val_zero] at hbad0
  have hval : -Real.exp (-1) - 1 * (1 / 1 + 1 / 1 + 1 / 1) * Real.exp (-1) +
      1 ^ 2 / 2 * ((1 / 1 + 1 / 1 + 1 / 1) ^ 2 - (1 / 1 ^ 2 + 1 / 1 ^ 2 + 1 / 1 ^ 2)) *
        -Real.exp (-1) - 1 ^ 3 / (1 * 1 * 1) * Real.exp (-1) = -8 * Real.exp (-1) := by
    ring
  rw [hval] at hbad0
  have hne : -8 * Real.exp (-1) ≠ 0 :=
    mul_ne_zero (by norm_num) (Real.exp_pos (-1)).ne'
  exact hne hbad0

end BrineCascade

/-! ### 4. Non-Degenerate Nonlinear Intended-Domain Joint Benchmark -/

section NondegenerateBenchmark

/-- **Non-degenerate nonlinear joint benchmark**: constructs a concrete $3 \times 3$ matrix `A`
with all nine entries nonzero, nonzero trace and determinant, and nonzero scalar forcing
coefficients, together with a genuinely nonlinear, time-dependent $C^\infty$ forcing function `f`
and global closed-form solution `X` satisfying `IsSemilinearCauchySol`,
`extended_cayley_hamilton_ziebur`, `corol2_vector_fin_three`, and
`corol2_scalar_first_component` simultaneously. -/
theorem exists_nondegenerate_nonlinear_ziebur_suite :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℂ) (f : ℝ × ℂ → ℂ) (X₀ : Fin 3 → ℂ) (X : ℝ → Fin 3 → ℂ),
      A.trace ≠ 0 ∧ A.det ≠ 0 ∧ (∀ i j : Fin 3, A i j ≠ 0) ∧
      (A 0 1 * A 1 2 - A 1 1 * A 0 2) ≠ 0 ∧
      ContDiff ℝ 2 f ∧
      (f (1, 2) - 2 * f (1, 1) + f (1, 0) ≠ 0) ∧
      f (1, 1) ≠ f (0, 1) ∧
      IsSemilinearCauchySol A (thirdRowForcing3 f) 0 X₀ X ∧
      (ContDiffOn ℝ 3 X (Set.Ioi 0) ∧
        ContDiffOn ℝ 2 (fun s ↦ thirdRowForcing3 f (s, X s)) (Set.Ioi 0) ∧
        (∀ t > 0,
          (∑ k ∈ Finset.range 4, A.charpoly.coeff k • iteratedDeriv k X t) -
            ∑ j ∈ Finset.range 2,
              (Polynomial.aeval A (hornerCharpoly A j)) *ᵥ
                iteratedDeriv (3 - j - 1) (fun s ↦ thirdRowForcing3 f (s, X s)) t =
            (Polynomial.aeval A (hornerCharpoly A 2)) *ᵥ thirdRowForcing3 f (t, X t)) ∧
        X 0 = X₀) ∧
      (∀ t > 0,
        iteratedDeriv 3 X t - A.trace • iteratedDeriv 2 X t +
            ((1 / 2 : ℂ) * (A.trace ^ 2 - (A ^ 2).trace)) • deriv X t - A.det • X t -
            iteratedDeriv 2 (fun s ↦ thirdRowForcing3 f (s, X s)) t -
            (A - A.trace • (1 : Matrix (Fin 3) (Fin 3) ℂ)) *ᵥ
              deriv (fun s ↦ thirdRowForcing3 f (s, X s)) t =
          (A ^ 2 - A.trace • A +
              ((1 / 2 : ℂ) * (A.trace ^ 2 - (A ^ 2).trace)) •
                (1 : Matrix (Fin 3) (Fin 3) ℂ)) *ᵥ thirdRowForcing3 f (t, X t)) ∧
      IsScalarThirdOrderCauchySol A f 0 X₀ (fun t ↦ X t 0) := by
  let A : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of ![![1, 1, 1], ![2, 1, 2], ![1, 1, 2]]
  let f : ℝ × ℂ → ℂ := fun p ↦
    (p.1 : ℂ) * p.2 ^ 2 - (p.1 : ℂ) * Complex.exp (2 * (p.1 : ℂ)) - Complex.exp (p.1 : ℂ)
  let X₀ : Fin 3 → ℂ := ![1, 1, -1]
  let X : ℝ → Fin 3 → ℂ := fun t ↦ ![Complex.exp (t : ℂ), Complex.exp (t : ℂ), -Complex.exp (t : ℂ)]
  have hf_top : ContDiff ℝ ⊤ f := by
    have ht : ContDiff ℝ ⊤ (fun p : ℝ × ℂ ↦ (p.1 : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp contDiff_fst
    have h2t : ContDiff ℝ ⊤ (fun p : ℝ × ℂ ↦ Complex.exp (2 * (p.1 : ℂ))) :=
      Complex.contDiff_exp.comp (contDiff_const.mul ht)
    have h1t : ContDiff ℝ ⊤ (fun p : ℝ × ℂ ↦ Complex.exp (p.1 : ℂ)) :=
      Complex.contDiff_exp.comp ht
    exact ((ht.mul (contDiff_snd.pow 2)).sub (ht.mul h2t)).sub h1t
  have hf : ContDiff ℝ 2 f := hf_top.of_le le_top
  have htr : A.trace ≠ 0 := by
    simp [A, Matrix.trace, Fin.sum_univ_three]
    norm_num
  have hdet : A.det ≠ 0 := by
    rw [Matrix.det_fin_three]
    simp [A]
    norm_num
  have hentries : ∀ i j : Fin 3, A i j ≠ 0 := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [A]
  have hcoup : (A 0 1 * A 1 2 - A 1 1 * A 0 2) ≠ 0 := by
    simp [A]
    norm_num
  have hnonlin : f (1, 2) - 2 * f (1, 1) + f (1, 0) ≠ 0 := by
    dsimp only [f]
    ring_nf
    norm_num
  have hnonauto : f (1, 1) ≠ f (0, 1) := by
    intro heq
    have hre := congr_arg Complex.re heq
    have hexp1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero)]
    have hexp2 : (3 : ℝ) < Real.exp 2 := by linarith [Real.add_one_lt_exp (two_ne_zero)]
    dsimp only [f] at hre
    rw [show (2 : ℂ) * ((1 : ℝ) : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
      show (2 : ℂ) * ((0 : ℝ) : ℂ) = ((0 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_exp, ← Complex.ofReal_exp, ← Complex.ofReal_exp] at hre
    simp only [Complex.ofReal_one, one_mul, one_pow, Complex.ofReal_zero, zero_mul, zero_sub,
      Complex.sub_re, Complex.ofReal_re, Complex.neg_re, Complex.one_re, Complex.zero_re,
      Real.exp_zero] at hre
    linarith
  have hX_deriv : ∀ t : ℝ, HasDerivAt X (A *ᵥ X t + thirdRowForcing3 f (t, X t)) t := by
    intro t
    have hexp : HasDerivAt (fun s : ℝ ↦ Complex.exp (s : ℂ)) (Complex.exp (t : ℂ)) t := by
      simpa only [Function.comp_def] using (Complex.hasDerivAt_exp (t : ℂ)).comp_ofReal
    have hf_val : f (t, Complex.exp (t : ℂ)) = -Complex.exp (t : ℂ) := by
      dsimp only [f]
      have hsq : Complex.exp (t : ℂ) ^ 2 = Complex.exp (2 * (t : ℂ)) := by
        rw [← Complex.exp_nat_mul]
        norm_num
      rw [hsq]
      ring
    refine hasDerivAt_fin_three ?_ ?_ ?_
    · refine hexp.congr_deriv ?_
      simp [X, A, thirdRowForcing3_zero]
    · refine hexp.congr_deriv ?_
      simp [X, A, thirdRowForcing3_one]
    · refine hexp.neg.congr_deriv ?_
      simp [X, A, thirdRowForcing3_two, hf_val]
      ring
  have hX_init : X 0 = X₀ := by
    ext i
    fin_cases i <;> simp [X, X₀]
  have hX_sol : IsSemilinearCauchySol A (thirdRowForcing3 f) 0 X₀ X :=
    IsSemilinearCauchySol.of_forall_hasDerivAt hX_deriv hX_init
  have hext := extended_cayley_hamilton_ziebur (by decide : 1 ≤ 3) (contDiff_thirdRowForcing3 hf)
    hX_sol
  have hcor_vec := corol2_vector_fin_three hf hX_sol
  have hcor_scal := corol2_scalar_first_component hf hX_sol
  refine ⟨A, f, X₀, X, htr, hdet, hentries, hcoup, hf, hnonlin, hnonauto, hX_sol, hext,
    hcor_vec.2.2.1, hcor_scal⟩

end NondegenerateBenchmark

end Papers.arxiv_2210_01976
