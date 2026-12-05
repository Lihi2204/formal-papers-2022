module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jamie M. Taylor, David Pardo, Ignacio Muga,
   "A Deep Fourier Residual Method for solving PDEs using Neural Networks", arXiv:2210.14129v1,
   https://arxiv.org/abs/2210.14129v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_14129.Defs
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Analytical Verification of the Six Model Problems

This module formalizes the analytical PDE/ODE formulations, exact-solution verifications,
uniqueness and strict-convexity properties, and counterexamples together with repaired weak
formulations for localized formula discrepancies across all six model problems in Section 4 of
Jamie M. Taylor, David Pardo, and Ignacio Muga, *A Deep Fourier Residual Method for solving PDEs
using Neural Networks* (`arXiv:2210.14129v1`):

* Model Problem 1 (Section 4.1): smooth 1D Dirichlet ODE with exact solution `sin (2 x)`.
* Model Problem 2 (Section 4.2): high-gradient 1D mixed-BC ODE with exact solution
  `tanh(a(x - π/2)) + tanh(aπ/2)`, including the sign erratum disproof and repaired weak form.
* Model Problem 3 (Section 4.3): 1D discontinuous-coefficient ODE with exact weak solution `u*`
  (exhibiting a gradient jump at `π/2`) and the unique `C¹` strong-form solution `ũ`.
* Model Problem 4 (Section 4.4): 1D Dirac point-source ODE, including the factor-of-two erratum
  disproof for the literal printed formula and verification of the repaired unique weak solution.
* Model Problem 5 (Section 4.5): 1D nonlinear ODE, strict convexity of its integral energy
  functional, Euler–Lagrange first variation, and uniqueness of weak critical points.
* Model Problem 6 (Section 4.6): 2D discontinuous-coefficient elliptic PDE on `[0, π]²`,
  continuity of `u*` across the interface circle, flux identity `σ ∇u* = ∇w`, and the Neumann
  boundary-term erratum disproof together with the repaired 2D weak formulation.
-/

public section

namespace Papers.arxiv_2210_14129

open MeasureTheory Set Filter

private theorem continuous_if_lt_const {f g : ℝ → ℝ} {c : ℝ}
    (hf : Continuous f) (hg : Continuous g) (heq : f c = g c) :
    Continuous (fun x => if x < c then f x else g x) := by
  refine Continuous.if (fun a ha => ?_) hf hg
  have hopen : IsOpen {x : ℝ | x < c} := isOpen_lt continuous_id continuous_const
  have hnot : ¬ (a < c) := by simpa [hopen.interior_eq] using ha.2
  have hsub : {x : ℝ | x < c} ⊆ Set.Iic c := fun _ hx => le_of_lt hx
  rw [le_antisymm (closure_minimal hsub isClosed_Iic ha.1) (not_lt.mp hnot)]
  exact heq

private theorem eq_const_on_Icc_of_hasDerivAt_zero {f : ℝ → ℝ} {a b : ℝ} (_hab : a ≤ b)
    (hcont : ContinuousOn f (Set.Icc a b)) (hderiv : ∀ x ∈ Set.Ioo a b, HasDerivAt f 0 x) :
    ∀ x ∈ Set.Icc a b, f x = f b := by
  intro x hx
  rcases eq_or_lt_of_le hx.2 with rfl | hlt
  · rfl
  · obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope f _ hlt
      (hcont.mono (Set.Icc_subset_Icc hx.1 le_rfl))
      (fun t ht => hderiv t ⟨lt_of_le_of_lt hx.1 ht.1, ht.2⟩)
    exact (sub_eq_zero.mp ((div_eq_zero_iff.mp hslope.symm).resolve_right
      (sub_ne_zero.mpr hlt.ne'))).symm

private theorem hasDerivAt_sin_two_mul (x : ℝ) :
    HasDerivAt (fun t : ℝ => Real.sin (2 * t)) (2 * Real.cos (2 * x)) x :=
  ((Real.hasDerivAt_sin (2 * x)).comp x ((hasDerivAt_id x).const_mul 2)).congr_deriv (by ring)

private theorem hasDerivAt_cos_two_mul (x : ℝ) :
    HasDerivAt (fun t : ℝ => Real.cos (2 * t)) (-2 * Real.sin (2 * x)) x :=
  ((Real.hasDerivAt_cos (2 * x)).comp x ((hasDerivAt_id x).const_mul 2)).congr_deriv (by ring)

/-! ### Section 4.1: Model Problem 1 (Smooth solution) -/

/-- Exact solution `u*(x) = sin (2 x)` of Model Problem 1. -/
noncomputable def mp1Exact (x : ℝ) : ℝ := Real.sin (2 * x)

/-- Pointwise evaluation of `mp1Exact`. -/
@[simp] theorem mp1Exact_apply (x : ℝ) : mp1Exact x = Real.sin (2 * x) := by rfl

/-- Homogeneous Dirichlet boundary condition `u*(0) = 0` for Model Problem 1. -/
theorem mp1Exact_zero : mp1Exact 0 = 0 := by simp

/-- Homogeneous Dirichlet boundary condition `u*(π) = 0` for Model Problem 1. -/
theorem mp1Exact_pi : mp1Exact Real.pi = 0 := by simp [Real.sin_two_mul]

/-- Exact derivative `(u*)'(x) = 2 cos (2 x)` of `mp1Exact`. -/
theorem mp1Exact_hasDerivAt (x : ℝ) : HasDerivAt mp1Exact (2 * Real.cos (2 * x)) x :=
  hasDerivAt_sin_two_mul x

/-- `mp1Exact` satisfies the weak formulation of Model Problem 1 against every `C¹` test function
vanishing at `0` and `π`. -/
theorem mp1Exact_weak_solution {v v' : ℝ → ℝ}
    (hv : ∀ x ∈ Set.uIcc 0 Real.pi, HasDerivAt v (v' x) x)
    (hv' : ContinuousOn v' (Set.uIcc 0 Real.pi)) (hv0 : v 0 = 0) (hvpi : v Real.pi = 0) :
    ∫ x in (0 : ℝ)..Real.pi, (deriv mp1Exact x * v' x - 4 * Real.sin (2 * x) * v x) = 0 := by
  have hderiv : ∀ x, deriv mp1Exact x = 2 * Real.cos (2 * x) := fun x =>
    (mp1Exact_hasDerivAt x).deriv
  have hF : ∀ x ∈ Set.uIcc 0 Real.pi, HasDerivAt (fun t => 2 * Real.cos (2 * t) * v t)
      (deriv mp1Exact x * v' x - 4 * Real.sin (2 * x) * v x) x := fun x hx =>
    (((hasDerivAt_cos_two_mul x).const_mul 2).mul (hv x hx)).congr_deriv (by rw [hderiv x]; ring)
  have hv_cont : ContinuousOn v (Set.uIcc 0 Real.pi) := fun x hx =>
    (hv x hx).continuousAt.continuousWithinAt
  have hint : IntervalIntegrable
      (fun x => deriv mp1Exact x * v' x - 4 * Real.sin (2 * x) * v x) volume 0 Real.pi :=
    (by simp_rw [hderiv]; fun_prop (disch := assumption) :
      ContinuousOn _ (Set.uIcc 0 Real.pi)).intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]; simp [hv0, hvpi]

/-! ### Section 4.2: Model Problem 2 (Large gradients & sign erratum) -/

/-- Exact solution `u*(x) = tanh(a(x - π/2)) + tanh(aπ/2)` of Model Problem 2. -/
noncomputable def mp2Exact (a x : ℝ) : ℝ :=
  Real.tanh (a * (x - Real.pi / 2)) + Real.tanh (a * Real.pi / 2)

/-- Pointwise evaluation of `mp2Exact`. -/
@[simp] theorem mp2Exact_apply (a x : ℝ) :
    mp2Exact a x = Real.tanh (a * (x - Real.pi / 2)) + Real.tanh (a * Real.pi / 2) := by rfl

/-- Homogeneous Dirichlet boundary condition `u*(0) = 0` for Model Problem 2. -/
theorem mp2Exact_zero (a : ℝ) : mp2Exact a 0 = 0 := by
  simp only [mp2Exact_apply, zero_sub]
  rw [show a * -(Real.pi / 2) = -(a * Real.pi / 2) by ring, Real.tanh_neg, neg_add_cancel]

private theorem hasDerivAt_tanh_real (y : ℝ) : HasDerivAt Real.tanh (1 / Real.cosh y ^ 2) y := by
  rw [show Real.tanh = fun t => Real.sinh t / Real.cosh t from funext Real.tanh_eq_sinh_div_cosh]
  have hc : Real.cosh y ≠ 0 := (Real.cosh_pos y).ne'
  refine ((Real.hasDerivAt_sinh y).div (Real.hasDerivAt_cosh y) hc).congr_deriv ?_
  have hsq := Real.cosh_sq_sub_sinh_sq y
  field_simp [hc]; linarith

/-- First derivative `(u*)'(x) = a / cosh(a(x - π/2))²` of `mp2Exact`. -/
theorem mp2Exact_deriv (a x : ℝ) :
    HasDerivAt (mp2Exact a) (a / Real.cosh (a * (x - Real.pi / 2)) ^ 2) x := by
  have hlin : HasDerivAt (fun t : ℝ => a * (t - Real.pi / 2)) a x :=
    (((hasDerivAt_id x).sub_const (Real.pi / 2)).const_mul a).congr_deriv (by ring)
  have h : HasDerivAt (mp2Exact a) (1 / Real.cosh (a * (x - Real.pi / 2)) ^ 2 * a) x :=
    ((hasDerivAt_tanh_real (a * (x - Real.pi / 2))).comp x hlin).add_const _
  exact h.congr_deriv (by ring)

/-- Second derivative `(u*)''(x) = -2 a² tanh(a(x - π/2)) / cosh(a(x - π/2))²` of `mp2Exact`. -/
theorem mp2Exact_second_deriv (a x : ℝ) :
    HasDerivAt (fun t => a / Real.cosh (a * (t - Real.pi / 2)) ^ 2)
      (-2 * a ^ 2 * Real.tanh (a * (x - Real.pi / 2)) /
        Real.cosh (a * (x - Real.pi / 2)) ^ 2) x := by
  have hc : Real.cosh (a * (x - Real.pi / 2)) ≠ 0 := (Real.cosh_pos _).ne'
  have hlin : HasDerivAt (fun t : ℝ => a * (t - Real.pi / 2)) a x :=
    (((hasDerivAt_id x).sub_const (Real.pi / 2)).const_mul a).congr_deriv (by ring)
  let hcosh := (Real.hasDerivAt_cosh (a * (x - Real.pi / 2))).comp x hlin
  have hdiv : HasDerivAt (fun t => a / Real.cosh (a * (t - Real.pi / 2)) ^ 2) _ x :=
    (hasDerivAt_const x a).div (hcosh.pow 2) (pow_ne_zero 2 hc)
  refine hdiv.congr_deriv ?_
  rw [Real.tanh_eq_sinh_div_cosh]
  dsimp only [Pi.pow_apply, Function.comp_apply]
  field_simp [hc]; ring

/-- Repaired weak formulation of Model Problem 2: with the corrected `-` sign on the Neumann
boundary term at `x = π`, `mp2Exact a` satisfies the weak equation for every `C¹` test function
`v` vanishing at `0`. -/
theorem mp2Exact_weak_solution_repaired (a : ℝ) {v v' : ℝ → ℝ}
    (hv : ∀ x ∈ Set.uIcc 0 Real.pi, HasDerivAt v (v' x) x)
    (hv' : ContinuousOn v' (Set.uIcc 0 Real.pi)) (hv0 : v 0 = 0) :
    (∫ x in (0 : ℝ)..Real.pi,
      (deriv (mp2Exact a) x * v' x -
        2 * a ^ 2 *
          (Real.tanh (a * (x - Real.pi / 2)) / Real.cosh (a * (x - Real.pi / 2)) ^ 2) * v x)) -
      (a / Real.cosh (a * (Real.pi / 2)) ^ 2) * v Real.pi = 0 := by
  have hderiv : ∀ x, deriv (mp2Exact a) x = a / Real.cosh (a * (x - Real.pi / 2)) ^ 2 :=
    fun x => (mp2Exact_deriv a x).deriv
  have hF : ∀ x ∈ Set.uIcc 0 Real.pi,
      HasDerivAt (fun t => (a / Real.cosh (a * (t - Real.pi / 2)) ^ 2) * v t)
        (deriv (mp2Exact a) x * v' x -
          2 * a ^ 2 *
            (Real.tanh (a * (x - Real.pi / 2)) / Real.cosh (a * (x - Real.pi / 2)) ^ 2) *
              v x) x := fun x hx =>
    ((mp2Exact_second_deriv a x).mul (hv x hx)).congr_deriv (by rw [hderiv x]; ring)
  have hv_cont : ContinuousOn v (Set.uIcc 0 Real.pi) := fun x hx =>
    (hv x hx).continuousAt.continuousWithinAt
  have hne : ∀ x ∈ Set.uIcc 0 Real.pi, Real.cosh (a * (x - Real.pi / 2)) ^ 2 ≠ 0 :=
    fun _ _ => pow_ne_zero 2 (Real.cosh_pos _).ne'
  have htanh : ContinuousOn (fun x => Real.tanh (a * (x - Real.pi / 2))) (Set.uIcc 0 Real.pi) := by
    rw [show (fun x => Real.tanh (a * (x - Real.pi / 2))) =
      fun x => Real.sinh (a * (x - Real.pi / 2)) / Real.cosh (a * (x - Real.pi / 2)) from
      funext fun x => Real.tanh_eq_sinh_div_cosh _]
    exact (by fun_prop : ContinuousOn (fun x => Real.sinh (a * (x - Real.pi / 2))) _).div
      (by fun_prop) (fun _ _ => (Real.cosh_pos _).ne')
  have hint : IntervalIntegrable
      (fun x => deriv (mp2Exact a) x * v' x -
        2 * a ^ 2 *
          (Real.tanh (a * (x - Real.pi / 2)) / Real.cosh (a * (x - Real.pi / 2)) ^ 2) * v x)
      volume 0 Real.pi := by
    have hc : ContinuousOn
        (fun x => deriv (mp2Exact a) x * v' x -
          2 * a ^ 2 *
            (Real.tanh (a * (x - Real.pi / 2)) / Real.cosh (a * (x - Real.pi / 2)) ^ 2) * v x)
        (Set.uIcc 0 Real.pi) := by
      simp_rw [hderiv]
      exact ((continuousOn_const.div (by fun_prop) hne).mul hv').sub
        ((continuousOn_const.mul (htanh.div (by fun_prop) hne)).mul hv_cont)
    exact hc.intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint,
    show Real.pi - Real.pi / 2 = Real.pi / 2 by ring, hv0]; ring

/-- Counterexample refuting the literal printed sign `+ a sech(aπ/2)² v(π)` in Model Problem 2:
at `a = 1` and `v(x) = x`, the literal residual evaluates to `2 π / cosh(π/2)² > 0`. -/
theorem mp2_literal_sign_counterexample :
    (∫ x in (0 : ℝ)..Real.pi,
      (deriv (mp2Exact 1) x * 1 -
        2 * (1 : ℝ) ^ 2 *
          (Real.tanh (1 * (x - Real.pi / 2)) / Real.cosh (1 * (x - Real.pi / 2)) ^ 2) * x)) +
      (1 / Real.cosh (1 * (Real.pi / 2)) ^ 2) * Real.pi ≠ 0 := by
  have hrep := mp2Exact_weak_solution_repaired 1 (v := fun x => x) (v' := fun _ => 1)
    (fun x _ => hasDerivAt_id x) continuousOn_const rfl
  have hpos : 0 < (1 / Real.cosh (1 * (Real.pi / 2)) ^ 2) * Real.pi := by
    positivity [Real.cosh_pos, Real.pi_pos]
  linarith

/-! ### Section 4.3: Model Problem 3 (Discontinuous parameters) -/

/-- Piecewise-constant diffusion coefficient `σ(x)` of Model Problem 3. -/
noncomputable def mp3Sigma (x : ℝ) : ℝ := if x < Real.pi / 2 then 1 else 2

/-- Definitional formula for `mp3Sigma`. -/
theorem mp3Sigma_def (x : ℝ) : mp3Sigma x = if x < Real.pi / 2 then 1 else 2 := by rfl

/-- Exact weak solution `u*(x)` of Model Problem 3. -/
noncomputable def mp3Exact (x : ℝ) : ℝ :=
  if x < Real.pi / 2 then Real.sin (2 * x) else (1 / 2) * Real.sin (2 * x)

/-- Definitional formula for `mp3Exact`. -/
theorem mp3Exact_def (x : ℝ) :
    mp3Exact x = if x < Real.pi / 2 then Real.sin (2 * x) else (1 / 2) * Real.sin (2 * x) := by rfl

/-- Piecewise derivative of `mp3Exact` on `(0, π/2) ∪ (π/2, π)`. -/
noncomputable def mp3ExactDeriv (x : ℝ) : ℝ :=
  if x < Real.pi / 2 then 2 * Real.cos (2 * x) else Real.cos (2 * x)

/-- Definitional formula for `mp3ExactDeriv`. -/
theorem mp3ExactDeriv_def (x : ℝ) :
    mp3ExactDeriv x = if x < Real.pi / 2 then 2 * Real.cos (2 * x) else Real.cos (2 * x) := by rfl

/-- Unique `C¹` strong-form solution `ũ(x)` of `u'' + (4 / σ) sin(2 x) = 0` on
`(0, π) \ {π/2}` vanishing at `0` and `π`. -/
noncomputable def mp3StrongTilde (x : ℝ) : ℝ :=
  if x < Real.pi / 2 then Real.sin (2 * x) + (1 / 2) * x
  else (1 / 2) * Real.sin (2 * x) - (1 / 2) * (x - Real.pi)

/-- Definitional formula for `mp3StrongTilde`. -/
theorem mp3StrongTilde_def (x : ℝ) :
    mp3StrongTilde x =
      if x < Real.pi / 2 then Real.sin (2 * x) + (1 / 2) * x
      else (1 / 2) * Real.sin (2 * x) - (1 / 2) * (x - Real.pi) := by rfl

/-- Continuous first derivative `ũ'(x)` of `mp3StrongTilde`. -/
noncomputable def mp3StrongTildeDeriv (x : ℝ) : ℝ :=
  if x < Real.pi / 2 then 2 * Real.cos (2 * x) + 1 / 2 else Real.cos (2 * x) - 1 / 2

/-- Definitional formula for `mp3StrongTildeDeriv`. -/
theorem mp3StrongTildeDeriv_def (x : ℝ) :
    mp3StrongTildeDeriv x =
      if x < Real.pi / 2 then 2 * Real.cos (2 * x) + 1 / 2 else Real.cos (2 * x) - 1 / 2 := by rfl

/-- Continuity of `mp3Exact` across `x = π/2`. -/
theorem mp3Exact_continuous : Continuous mp3Exact :=
  continuous_if_lt_const (by fun_prop) (by fun_prop) (by
    rw [show 2 * (Real.pi / 2) = Real.pi by ring, Real.sin_pi]; ring)

/-- Homogeneous Dirichlet boundary condition `u*(0) = 0` for Model Problem 3. -/
theorem mp3Exact_zero : mp3Exact 0 = 0 := by
  simp [mp3Exact_def, show (0 : ℝ) < Real.pi / 2 by positivity [Real.pi_pos]]

/-- Homogeneous Dirichlet boundary condition `u*(π) = 0` for Model Problem 3. -/
theorem mp3Exact_pi : mp3Exact Real.pi = 0 := by
  simp [mp3Exact_def, show ¬ (Real.pi < Real.pi / 2) by linarith [Real.pi_pos], Real.sin_two_mul]

/-- Derivative of `mp3Exact` on `(0, π/2)`. -/
theorem mp3Exact_hasDerivAt_left {x : ℝ} (hx : x ∈ Set.Ioo 0 (Real.pi / 2)) :
    HasDerivAt mp3Exact (mp3ExactDeriv x) x := by
  have hEq : mp3Exact =ᶠ[nhds x] fun t => Real.sin (2 * t) := by
    filter_upwards [Iio_mem_nhds hx.2] with t ht
    change t < Real.pi / 2 at ht
    rw [mp3Exact_def, ite_eq_left_iff.mpr fun h => (h ht).elim]
  rw [mp3ExactDeriv_def, ite_eq_left_iff.mpr fun h => (h hx.2).elim]
  exact (hasDerivAt_sin_two_mul x).congr_of_eventuallyEq hEq

/-- Derivative of `mp3Exact` on `(π/2, π)`. -/
theorem mp3Exact_hasDerivAt_right {x : ℝ} (hx : x ∈ Set.Ioo (Real.pi / 2) Real.pi) :
    HasDerivAt mp3Exact (mp3ExactDeriv x) x := by
  have hEq : mp3Exact =ᶠ[nhds x] fun t => (1 / 2) * Real.sin (2 * t) := by
    filter_upwards [Ioi_mem_nhds hx.1] with t ht
    rw [mp3Exact_def, ite_eq_right_iff.mpr fun h => (not_lt.mpr (le_of_lt ht) h).elim]
  have hd : HasDerivAt (fun t => (1 / 2) * Real.sin (2 * t)) (Real.cos (2 * x)) x :=
    ((hasDerivAt_sin_two_mul x).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
  rw [mp3ExactDeriv_def, ite_eq_right_iff.mpr fun h => (not_lt.mpr hx.1.le h).elim]
  exact hd.congr_of_eventuallyEq hEq

/-- The flux `σ(x) (u*)'(x)` equals `2 cos (2 x)` everywhere, cancelling the jump in `σ`. -/
theorem mp3Sigma_mul_mp3ExactDeriv (x : ℝ) :
    mp3Sigma x * mp3ExactDeriv x = 2 * Real.cos (2 * x) := by
  rw [mp3Sigma_def, mp3ExactDeriv_def]; split_ifs <;> ring

/-- `mp3Exact` satisfies the weak formulation of Model Problem 3. -/
theorem mp3Exact_weak_solution {v v' : ℝ → ℝ}
    (hv : ∀ x ∈ Set.uIcc 0 Real.pi, HasDerivAt v (v' x) x)
    (hv' : ContinuousOn v' (Set.uIcc 0 Real.pi)) (hv0 : v 0 = 0) (hvpi : v Real.pi = 0) :
    ∫ x in (0 : ℝ)..Real.pi, (mp3Sigma x * mp3ExactDeriv x * v' x - 4 * Real.sin (2 * x) * v x) =
      0 := by
  simp_rw [mp3Sigma_mul_mp3ExactDeriv, ← (mp1Exact_hasDerivAt _).deriv]
  exact mp1Exact_weak_solution hv hv' hv0 hvpi

/-- `mp3Exact` has left derivative `-2` and right derivative `-1` at `x = π/2`, and is therefore
not differentiable at `π/2`. -/
theorem mp3Exact_deriv_jump :
    HasDerivWithinAt mp3Exact (-2) (Set.Iic (Real.pi / 2)) (Real.pi / 2) ∧
    HasDerivWithinAt mp3Exact (-1) (Set.Ici (Real.pi / 2)) (Real.pi / 2) ∧
    ¬ DifferentiableAt ℝ mp3Exact (Real.pi / 2) := by
  have h2pi : 2 * (Real.pi / 2) = Real.pi := by ring
  have hleft : HasDerivWithinAt mp3Exact (-2) (Set.Iic (Real.pi / 2)) (Real.pi / 2) := by
    refine (((hasDerivAt_sin_two_mul (Real.pi / 2)).hasDerivWithinAt).congr_deriv
      (by rw [h2pi, Real.cos_pi]; ring)).congr (fun t ht => ?_) (by simp [mp3Exact_def, h2pi])
    rw [mp3Exact_def]; split_ifs with hlt
    · rfl
    · rw [le_antisymm ht (not_lt.mp hlt), h2pi, Real.sin_pi]; ring
  have hright : HasDerivWithinAt mp3Exact (-1) (Set.Ici (Real.pi / 2)) (Real.pi / 2) := by
    refine ((((hasDerivAt_sin_two_mul (Real.pi / 2)).const_mul (1 / 2 : ℝ)).hasDerivWithinAt
      ).congr_deriv (by rw [h2pi, Real.cos_pi]; ring)).congr (fun t ht => ?_)
      (by simp [mp3Exact_def])
    rw [mp3Exact_def, ite_eq_right_iff.mpr fun h => (not_lt.mpr ht h).elim]
  refine ⟨hleft, hright, fun hdiff => ?_⟩
  have h1 := (uniqueDiffOn_Iic (Real.pi / 2) _ le_rfl).eq_deriv _
    hdiff.hasDerivAt.hasDerivWithinAt hleft
  have h2 := (uniqueDiffOn_Ici (Real.pi / 2) _ le_rfl).eq_deriv _
    hdiff.hasDerivAt.hasDerivWithinAt hright
  linarith

/-- Continuity of `mp3StrongTildeDeriv` on `ℝ` (both one-sided limits equal `-3/2` at `π/2`). -/
theorem mp3StrongTildeDeriv_continuous : Continuous mp3StrongTildeDeriv :=
  continuous_if_lt_const (by fun_prop) (by fun_prop) (by
    rw [show 2 * (Real.pi / 2) = Real.pi by ring, Real.cos_pi]; ring)

/-- Homogeneous Dirichlet boundary condition `ũ(0) = 0`. -/
theorem mp3StrongTilde_zero : mp3StrongTilde 0 = 0 := by
  simp [mp3StrongTilde_def, show (0 : ℝ) < Real.pi / 2 by positivity [Real.pi_pos]]

/-- Homogeneous Dirichlet boundary condition `ũ(π) = 0`. -/
theorem mp3StrongTilde_pi : mp3StrongTilde Real.pi = 0 := by
  simp [mp3StrongTilde_def, show ¬ (Real.pi < Real.pi / 2) by linarith [Real.pi_pos],
    Real.sin_two_mul]

private theorem mp3StrongTilde_eq_integral (x : ℝ) :
    mp3StrongTilde x = ∫ t in (0 : ℝ)..x, mp3StrongTildeDeriv t := by
  have h2pi : 2 * (Real.pi / 2) = Real.pi := by ring
  have hF1 : ∀ t, HasDerivAt (fun s => Real.sin (2 * s) + (1 / 2) * s)
      (2 * Real.cos (2 * t) + 1 / 2) t := fun t =>
    (hasDerivAt_sin_two_mul t).add (((hasDerivAt_id t).const_mul (1 / 2 : ℝ)).congr_deriv (by ring))
  have hF2 : ∀ t, HasDerivAt (fun s => (1 / 2) * Real.sin (2 * s) - (1 / 2) * (s - Real.pi))
      (Real.cos (2 * t) - 1 / 2) t := fun t =>
    (((hasDerivAt_sin_two_mul t).const_mul (1 / 2 : ℝ)).sub
      (((hasDerivAt_id t).sub_const Real.pi).const_mul (1 / 2 : ℝ))).congr_deriv (by ring)
  have hint_left : ∀ y ≤ Real.pi / 2,
      ∫ t in (0 : ℝ)..y, mp3StrongTildeDeriv t = Real.sin (2 * y) + (1 / 2) * y := by
    intro y hy
    have hcongr : ∫ t in (0 : ℝ)..y, mp3StrongTildeDeriv t =
        ∫ t in (0 : ℝ)..y, (2 * Real.cos (2 * t) + 1 / 2) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [show ∀ᵐ t ∂volume, t ≠ Real.pi / 2 by simp [ae_iff]] with t ht hmem
      have hlt : t < Real.pi / 2 :=
        lt_of_le_of_ne ((Set.uIoc_subset_uIcc hmem).2.trans
          (max_le (by positivity [Real.pi_pos]) hy)) ht
      rw [mp3StrongTildeDeriv_def, ite_eq_left_iff.mpr fun h => (h hlt).elim]
    rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hF1 t)
      ((by fun_prop : Continuous fun t => 2 * Real.cos (2 * t) + 1 / 2).intervalIntegrable 0 y)]
    simp
  by_cases hle : x ≤ Real.pi / 2
  · rw [hint_left x hle, mp3StrongTilde_def]; split_ifs with hlt
    · rfl
    · rw [le_antisymm hle (not_lt.mp hlt), h2pi, Real.sin_pi]; ring
  · have hgt : Real.pi / 2 < x := not_le.mp hle
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (mp3StrongTildeDeriv_continuous.intervalIntegrable 0 (Real.pi / 2))
      (mp3StrongTildeDeriv_continuous.intervalIntegrable (Real.pi / 2) x),
      hint_left (Real.pi / 2) le_rfl]
    have h2 : ∫ t in (Real.pi / 2)..x, mp3StrongTildeDeriv t =
        ∫ t in (Real.pi / 2)..x, (Real.cos (2 * t) - 1 / 2) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le hgt.le] at ht
      rw [mp3StrongTildeDeriv_def, ite_eq_right_iff.mpr fun h => (not_lt.mpr ht.1 h).elim]
    rw [h2, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hF2 t)
      ((by fun_prop : Continuous fun t => Real.cos (2 * t) - 1 / 2).intervalIntegrable _ _),
      mp3StrongTilde_def, ite_eq_right_iff.mpr fun h => (not_lt.mpr hgt.le h).elim]
    simp [h2pi]; ring

/-- `mp3StrongTilde` is differentiable at every `x : ℝ` with derivative `mp3StrongTildeDeriv x`. -/
theorem mp3StrongTilde_hasDerivAt (x : ℝ) :
    HasDerivAt mp3StrongTilde (mp3StrongTildeDeriv x) x := by
  have h := intervalIntegral.integral_hasDerivAt_right
    (mp3StrongTildeDeriv_continuous.intervalIntegrable 0 x)
    (mp3StrongTildeDeriv_continuous.stronglyMeasurableAtFilter volume (nhds x))
    mp3StrongTildeDeriv_continuous.continuousAt
  rwa [← (funext mp3StrongTilde_eq_integral :
    mp3StrongTilde = fun y => ∫ t in (0 : ℝ)..y, mp3StrongTildeDeriv t)] at h

/-- `mp3StrongTilde` is globally `C¹` on `ℝ`. -/
theorem mp3StrongTilde_contDiff_one : ContDiff ℝ 1 mp3StrongTilde := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x => (mp3StrongTilde_hasDerivAt x).differentiableAt, ?_⟩
  rw [show deriv mp3StrongTilde = mp3StrongTildeDeriv from
    funext fun x => (mp3StrongTilde_hasDerivAt x).deriv]
  exact mp3StrongTildeDeriv_continuous

private theorem mp3StrongTildeDeriv_hasDerivAt {x : ℝ} (hne : x ≠ Real.pi / 2) :
    HasDerivAt mp3StrongTildeDeriv (-(4 / mp3Sigma x) * Real.sin (2 * x)) x := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hEq : mp3StrongTildeDeriv =ᶠ[nhds x] fun t => 2 * Real.cos (2 * t) + 1 / 2 := by
      filter_upwards [Iio_mem_nhds hlt] with t ht
      change t < Real.pi / 2 at ht
      rw [mp3StrongTildeDeriv_def, ite_eq_left_iff.mpr fun h => (h ht).elim]
    have hd : HasDerivAt (fun t => 2 * Real.cos (2 * t) + 1 / 2)
        (-(4 / mp3Sigma x) * Real.sin (2 * x)) x :=
      (((hasDerivAt_cos_two_mul x).const_mul 2).add_const (1 / 2 : ℝ)).congr_deriv
        (by rw [mp3Sigma_def, ite_eq_left_iff.mpr fun h => (h hlt).elim]; ring)
    exact hd.congr_of_eventuallyEq hEq
  · have hEq : mp3StrongTildeDeriv =ᶠ[nhds x] fun t => Real.cos (2 * t) - 1 / 2 := by
      filter_upwards [Ioi_mem_nhds hgt] with t ht
      rw [mp3StrongTildeDeriv_def, ite_eq_right_iff.mpr fun h => (not_lt.mpr (le_of_lt ht) h).elim]
    have hd : HasDerivAt (fun t => Real.cos (2 * t) - 1 / 2)
        (-(4 / mp3Sigma x) * Real.sin (2 * x)) x :=
      ((hasDerivAt_cos_two_mul x).sub_const (1 / 2 : ℝ)).congr_deriv
        (by rw [mp3Sigma_def, ite_eq_right_iff.mpr fun h => (not_lt.mpr hgt.le h).elim]; ring)
    exact hd.congr_of_eventuallyEq hEq

/-- `mp3StrongTilde` satisfies the pointwise strong ODE `ũ''(x) + (4 / σ(x)) sin(2 x) = 0` on
`(0, π) \ {π/2}`. -/
theorem mp3StrongTilde_ode {x : ℝ} (_hx : x ∈ Set.Ioo 0 Real.pi) (hne : x ≠ Real.pi / 2) :
    deriv (deriv mp3StrongTilde) x + (4 / mp3Sigma x) * Real.sin (2 * x) = 0 := by
  rw [show deriv mp3StrongTilde = mp3StrongTildeDeriv from
    funext fun t => (mp3StrongTilde_hasDerivAt t).deriv,
    (mp3StrongTildeDeriv_hasDerivAt hne).deriv]
  ring

/-- Uniqueness of `mp3StrongTilde`: any `C¹` function on `[0, π]` vanishing at `0` and `π` that
solves `u''(x) = -(4 / σ(x)) sin(2 x)` on `(0, π/2)` and `(π/2, π)` coincides with
`mp3StrongTilde` on `[0, π]`. -/
theorem mp3StrongTilde_unique {u : ℝ → ℝ}
    (hdiff : ∀ x ∈ Set.Icc 0 Real.pi, DifferentiableAt ℝ u x)
    (hcont : ContinuousOn (deriv u) (Set.Icc 0 Real.pi))
    (hu0 : u 0 = 0) (hupi : u Real.pi = 0)
    (hode₁ : ∀ x ∈ Set.Ioo 0 (Real.pi / 2),
      HasDerivAt (deriv u) (-(4 / mp3Sigma x) * Real.sin (2 * x)) x)
    (hode₂ : ∀ x ∈ Set.Ioo (Real.pi / 2) Real.pi,
      HasDerivAt (deriv u) (-(4 / mp3Sigma x) * Real.sin (2 * x)) x) :
    ∀ x ∈ Set.Icc 0 Real.pi, u x = mp3StrongTilde x := by
  let w : ℝ → ℝ := fun x => u x - mp3StrongTilde x
  let w' : ℝ → ℝ := fun x => deriv u x - mp3StrongTildeDeriv x
  have hw_deriv : ∀ x ∈ Set.Icc 0 Real.pi, HasDerivAt w (w' x) x := fun x hx =>
    (hdiff x hx).hasDerivAt.sub (mp3StrongTilde_hasDerivAt x)
  have hw'_cont : ContinuousOn w' (Set.Icc 0 Real.pi) :=
    hcont.sub mp3StrongTildeDeriv_continuous.continuousOn
  have hleft := eq_const_on_Icc_of_hasDerivAt_zero (by positivity [Real.pi_pos])
    (hw'_cont.mono (Set.Icc_subset_Icc_right (by linarith [Real.pi_pos])))
    (fun t ht => ((hode₁ t ht).sub (mp3StrongTildeDeriv_hasDerivAt ht.2.ne)).congr_deriv (by ring))
  have hright := eq_const_on_Icc_of_hasDerivAt_zero (by linarith [Real.pi_pos])
    (hw'_cont.mono (Set.Icc_subset_Icc_left (by positivity [Real.pi_pos])))
    (fun t ht => ((hode₂ t ht).sub (mp3StrongTildeDeriv_hasDerivAt ht.1.ne')).congr_deriv (by ring))
  set c := w' Real.pi
  have hw'_eq : ∀ x ∈ Set.Icc 0 Real.pi, w' x = c := fun x hx => by
    by_cases hle : x ≤ Real.pi / 2
    · exact (hleft x ⟨hx.1, hle⟩).trans (hright _ ⟨le_rfl, by linarith [Real.pi_pos]⟩)
    · exact hright x ⟨(not_le.mp hle).le, hx.2⟩
  have hw_cont : ContinuousOn w (Set.Icc 0 Real.pi) := fun t ht =>
    (hw_deriv t ht).continuousAt.continuousWithinAt
  have hg_const := eq_const_on_Icc_of_hasDerivAt_zero Real.pi_pos.le
    (hw_cont.sub (by fun_prop : ContinuousOn (fun t => c * t) _))
    (fun t ht => by
      have hmem : t ∈ Set.Icc 0 Real.pi := ⟨ht.1.le, ht.2.le⟩
      exact ((hw_deriv t hmem).sub ((hasDerivAt_id t).const_mul c)).congr_deriv
        (by rw [hw'_eq t hmem]; ring))
  have hw0 : w 0 = 0 := by simp [w, hu0, mp3StrongTilde_zero]
  have hwpi : w Real.pi = 0 := by simp [w, hupi, mp3StrongTilde_pi]
  have hc0 : c = 0 := by
    have h0 := hg_const 0 ⟨le_rfl, Real.pi_pos.le⟩
    simp only [Pi.sub_apply, hw0, hwpi] at h0
    exact (mul_eq_zero.mp (by linarith : c * Real.pi = 0)).resolve_right Real.pi_pos.ne'
  intro x hx
  have hx' := hg_const x hx
  simp only [Pi.sub_apply, hwpi, hc0] at hx'
  exact sub_eq_zero.mp (by linarith)

/-! ### Section 4.4: Model Problem 4 (Point source & factor-of-two erratum) -/

/-- Literal printed formula `π/2 - |x - π/2|` for Model Problem 4 (erroneous by a factor of 2). -/
noncomputable def mp4Literal (x : ℝ) : ℝ := Real.pi / 2 - |x - Real.pi / 2|

/-- Pointwise evaluation of `mp4Literal`. -/
@[simp] theorem mp4Literal_apply (x : ℝ) : mp4Literal x = Real.pi / 2 - |x - Real.pi / 2| := by rfl

/-- Repaired exact weak solution `(1/2)(π/2 - |x - π/2|)` of Model Problem 4. -/
noncomputable def mp4Exact (x : ℝ) : ℝ := (1 / 2) * (Real.pi / 2 - |x - Real.pi / 2|)

/-- Pointwise evaluation of `mp4Exact`. -/
@[simp] theorem mp4Exact_apply (x : ℝ) :
    mp4Exact x = (1 / 2) * (Real.pi / 2 - |x - Real.pi / 2|) := by rfl

/-- Piecewise derivative of `mp4Literal` away from `x = π/2`. -/
noncomputable def mp4LiteralDeriv (x : ℝ) : ℝ := if x < Real.pi / 2 then 1 else -1

/-- Definitional formula for `mp4LiteralDeriv`. -/
theorem mp4LiteralDeriv_def (x : ℝ) :
    mp4LiteralDeriv x = if x < Real.pi / 2 then 1 else -1 := by rfl

/-- Piecewise derivative of `mp4Exact` away from `x = π/2`. -/
noncomputable def mp4ExactDeriv (x : ℝ) : ℝ := if x < Real.pi / 2 then 1 / 2 else -(1 / 2)

/-- Definitional formula for `mp4ExactDeriv`. -/
theorem mp4ExactDeriv_def (x : ℝ) :
    mp4ExactDeriv x = if x < Real.pi / 2 then 1 / 2 else -(1 / 2) := by rfl

/-- Derivative of `mp4Literal` on `ℝ \ {π/2}`. -/
theorem mp4Literal_hasDerivAt {x : ℝ} (hx : x ≠ Real.pi / 2) :
    HasDerivAt mp4Literal (mp4LiteralDeriv x) x := by
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · have hEq : mp4Literal =ᶠ[nhds x] fun t => t := by
      filter_upwards [Iio_mem_nhds hlt] with t ht
      rw [mp4Literal_apply, abs_of_neg (sub_neg.mpr ht)]; ring
    rw [mp4LiteralDeriv_def, ite_eq_left_iff.mpr fun h => (h hlt).elim]
    exact (hasDerivAt_id x).congr_of_eventuallyEq hEq
  · have hEq : mp4Literal =ᶠ[nhds x] fun t => Real.pi - t := by
      filter_upwards [Ioi_mem_nhds hgt] with t ht
      rw [mp4Literal_apply, abs_of_pos (sub_pos.mpr ht)]; ring
    rw [mp4LiteralDeriv_def, ite_eq_right_iff.mpr fun h => (not_lt.mpr hgt.le h).elim]
    exact (((hasDerivAt_const x Real.pi).sub (hasDerivAt_id x)).congr_deriv
      (by ring)).congr_of_eventuallyEq hEq

/-- Derivative of `mp4Exact` on `ℝ \ {π/2}`. -/
theorem mp4Exact_hasDerivAt {x : ℝ} (hx : x ≠ Real.pi / 2) :
    HasDerivAt mp4Exact (mp4ExactDeriv x) x := by
  rw [show mp4Exact = fun t => (1 / 2) * mp4Literal t from funext fun _ => by simp]
  exact ((mp4Literal_hasDerivAt hx).const_mul (1 / 2 : ℝ)).congr_deriv (by
    rw [mp4ExactDeriv_def, mp4LiteralDeriv_def]; split_ifs <;> ring)

/-- Evaluating the weak-form integral against `mp4LiteralDeriv` yields `2 v(π/2)` rather than
`v(π/2)`. -/
theorem mp4Literal_integral {v v' : ℝ → ℝ}
    (hv : ∀ x ∈ Set.uIcc 0 Real.pi, HasDerivAt v (v' x) x)
    (hv' : ContinuousOn v' (Set.uIcc 0 Real.pi)) (hv0 : v 0 = 0) (hvpi : v Real.pi = 0) :
    ∫ x in (0 : ℝ)..Real.pi, mp4LiteralDeriv x * v' x = 2 * v (Real.pi / 2) := by
  have hpi0 : (0 : ℝ) ≤ Real.pi / 2 := by positivity [Real.pi_pos]
  have hpi1 : Real.pi / 2 ≤ Real.pi := by linarith [Real.pi_pos]
  have hsub1 : Set.uIcc 0 (Real.pi / 2) ⊆ Set.uIcc 0 Real.pi := by
    rw [Set.uIcc_of_le hpi0, Set.uIcc_of_le Real.pi_pos.le]; exact Set.Icc_subset_Icc_right hpi1
  have hsub2 : Set.uIcc (Real.pi / 2) Real.pi ⊆ Set.uIcc 0 Real.pi := by
    rw [Set.uIcc_of_le hpi1, Set.uIcc_of_le Real.pi_pos.le]; exact Set.Icc_subset_Icc_left hpi0
  have hint1_v : IntervalIntegrable v' volume 0 (Real.pi / 2) := (hv'.mono hsub1).intervalIntegrable
  have hint2_v : IntervalIntegrable (fun x => -v' x) volume (Real.pi / 2) Real.pi :=
    (hv'.mono hsub2).neg.intervalIntegrable
  have hae1 : ∀ᵐ x ∂volume, x ∈ Set.uIoc 0 (Real.pi / 2) → mp4LiteralDeriv x * v' x = v' x := by
    filter_upwards [show ∀ᵐ x ∂volume, x ≠ Real.pi / 2 by simp [ae_iff]] with x hx hmem
    rw [Set.uIoc_of_le hpi0] at hmem
    rw [mp4LiteralDeriv_def, ite_eq_left_iff.mpr fun h => (h (lt_of_le_of_ne hmem.2 hx)).elim,
      one_mul]
  have hae2 : ∀ᵐ x ∂volume, x ∈ Set.uIoc (Real.pi / 2) Real.pi →
      mp4LiteralDeriv x * v' x = -v' x := by
    filter_upwards with x hmem
    rw [Set.uIoc_of_le hpi1] at hmem
    rw [mp4LiteralDeriv_def, ite_eq_right_iff.mpr fun h => (not_lt.mpr hmem.1.le h).elim,
      neg_one_mul]
  have hint1 : IntervalIntegrable (fun x => mp4LiteralDeriv x * v' x) volume 0 (Real.pi / 2) :=
    hint1_v.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr
      (by filter_upwards [hae1] with x hx hmem using (hx hmem).symm))
  have hint2 : IntervalIntegrable (fun x => mp4LiteralDeriv x * v' x) volume (Real.pi / 2)
      Real.pi :=
    hint2_v.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr
      (by filter_upwards [hae2] with x hx hmem using (hx hmem).symm))
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2,
    intervalIntegral.integral_congr_ae hae1, intervalIntegral.integral_congr_ae hae2,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => hv x (hsub1 hx)) hint1_v,
    intervalIntegral.integral_neg,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => hv x (hsub2 hx))
      (hv'.mono hsub2).intervalIntegrable, hv0, hvpi]; ring

/-- Counterexample refuting the literal printed solution `u*(x) = π/2 - |x - π/2|` of Model
Problem 4: for `v(x) = sin x`, the weak residual equals `1 ≠ 0`. -/
theorem mp4_literal_factor_two_counterexample :
    (∫ x in (0 : ℝ)..Real.pi, mp4LiteralDeriv x * Real.cos x) - Real.sin (Real.pi / 2) ≠ 0 := by
  rw [mp4Literal_integral (v := Real.sin) (v' := Real.cos)
    (fun x _ => Real.hasDerivAt_sin x) Real.continuous_cos.continuousOn Real.sin_zero Real.sin_pi,
    Real.sin_pi_div_two]
  norm_num

/-- Boundary value `mp4Exact 0 = 0`. -/
theorem mp4Exact_zero : mp4Exact 0 = 0 := by
  have h : (0 : ℝ) ≤ Real.pi / 2 := by positivity [Real.pi_pos]
  simp [mp4Exact_apply, abs_of_nonpos (neg_nonpos.mpr h)]

/-- Boundary value `mp4Exact π = 0`. -/
theorem mp4Exact_pi : mp4Exact Real.pi = 0 := by
  have h : Real.pi - Real.pi / 2 = Real.pi / 2 := by ring
  simp [mp4Exact_apply, h, abs_of_nonneg (by positivity [Real.pi_pos] : (0 : ℝ) ≤ Real.pi / 2)]

/-- Continuity of `mp4Exact` on `ℝ`. -/
theorem mp4Exact_continuous : Continuous mp4Exact := by
  rw [show mp4Exact = fun x => (1 / 2) * (Real.pi / 2 - |x - Real.pi / 2|) from
    funext mp4Exact_apply]; fun_prop

/-- Repaired weak formulation of Model Problem 4: `mp4Exact` solves
`(∫_0^π u' v') - v(π/2) = 0` for every `C¹` test function `v` vanishing at `0` and `π`. -/
theorem mp4Exact_weak_solution_repaired {v v' : ℝ → ℝ}
    (hv : ∀ x ∈ Set.uIcc 0 Real.pi, HasDerivAt v (v' x) x)
    (hv' : ContinuousOn v' (Set.uIcc 0 Real.pi)) (hv0 : v 0 = 0) (hvpi : v Real.pi = 0) :
    (∫ x in (0 : ℝ)..Real.pi, mp4ExactDeriv x * v' x) - v (Real.pi / 2) = 0 := by
  have hscale : ∀ x, mp4ExactDeriv x * v' x = (1 / 2) * (mp4LiteralDeriv x * v' x) := fun x => by
    rw [mp4ExactDeriv_def, mp4LiteralDeriv_def]; split_ifs <;> ring
  simp_rw [hscale, intervalIntegral.integral_const_mul]
  rw [mp4Literal_integral hv hv' hv0 hvpi]; ring

/-! ### Section 4.5: Model Problem 5 (Nonlinear ODE & strictly convex energy) -/

/-- Manufactured exact solution `u*(x) = 5 x (x - π/2) tanh(5(x - π))` of Model Problem 5. -/
noncomputable def mp5Exact (x : ℝ) : ℝ :=
  5 * x * (x - Real.pi / 2) * Real.tanh (5 * (x - Real.pi))

/-- Pointwise evaluation of `mp5Exact`. -/
@[simp] theorem mp5Exact_apply (x : ℝ) :
    mp5Exact x = 5 * x * (x - Real.pi / 2) * Real.tanh (5 * (x - Real.pi)) := by rfl

/-- Homogeneous Dirichlet boundary condition `u*(0) = 0` for Model Problem 5. -/
theorem mp5Exact_zero : mp5Exact 0 = 0 := by simp

/-- Homogeneous Dirichlet boundary condition `u*(π) = 0` for Model Problem 5. -/
theorem mp5Exact_pi : mp5Exact Real.pi = 0 := by simp

/-- Gradient energy density `p ↦ (1/2) p² - (1/2) cos p` of Model Problem 5. -/
noncomputable def mp5GradEnergy (p : ℝ) : ℝ := (1 / 2) * p ^ 2 - (1 / 2) * Real.cos p

/-- Pointwise evaluation of `mp5GradEnergy`. -/
@[simp] theorem mp5GradEnergy_apply (p : ℝ) :
    mp5GradEnergy p = (1 / 2) * p ^ 2 - (1 / 2) * Real.cos p := by rfl

/-- Potential energy density `z ↦ f z + (1/2) z² + (1/4) z⁴` of Model Problem 5. -/
noncomputable def mp5ValEnergy (fval z : ℝ) : ℝ :=
  fval * z + (1 / 2) * z ^ 2 + (1 / 4) * z ^ 4

/-- Pointwise evaluation of `mp5ValEnergy`. -/
@[simp] theorem mp5ValEnergy_apply (fval z : ℝ) :
    mp5ValEnergy fval z = fval * z + (1 / 2) * z ^ 2 + (1 / 4) * z ^ 4 := by rfl

/-- Integral energy functional `F(u) = ∫_0^π (mp5GradEnergy (u' x) + mp5ValEnergy (f x) (u x)) dx`
of Model Problem 5. -/
noncomputable def mp5Functional (f u u' : ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..Real.pi, (mp5GradEnergy (u' x) + mp5ValEnergy (f x) (u x))

/-- Definitional formula for `mp5Functional`. -/
theorem mp5Functional_def (f u u' : ℝ → ℝ) :
    mp5Functional f u u' =
      ∫ x in (0 : ℝ)..Real.pi, (mp5GradEnergy (u' x) + mp5ValEnergy (f x) (u x)) := by rfl

/-- Derivative `p + (1/2) sin p` of `mp5GradEnergy`. -/
theorem mp5GradEnergy_hasDerivAt (p : ℝ) :
    HasDerivAt mp5GradEnergy (p + (1 / 2) * Real.sin p) p :=
  (((hasDerivAt_pow 2 p).const_mul (1 / 2 : ℝ)).sub
    ((Real.hasDerivAt_cos p).const_mul (1 / 2 : ℝ))).congr_deriv (by ring)

/-- Derivative `fval + z + z³` of `mp5ValEnergy fval`. -/
theorem mp5ValEnergy_hasDerivAt (fval z : ℝ) :
    HasDerivAt (mp5ValEnergy fval) (fval + z + z ^ 3) z :=
  ((((hasDerivAt_id z).const_mul fval).add ((hasDerivAt_pow 2 z).const_mul (1 / 2 : ℝ))).add
    ((hasDerivAt_pow 4 z).const_mul (1 / 4 : ℝ))).congr_deriv (by ring)

/-- `mp5GradEnergy` is strictly convex on `ℝ` (its second derivative is `1 + (1/2) cos p ≥ 1/2`). -/
theorem mp5GradEnergy_strictConvex : StrictConvexOn ℝ Set.univ mp5GradEnergy := by
  have hmono : StrictMono (fun p : ℝ => p + (1 / 2) * Real.sin p) := by
    apply strictMono_of_deriv_pos; intro p
    have hd : HasDerivAt (fun t : ℝ => t + (1 / 2) * Real.sin t) (1 + (1 / 2) * Real.cos p) p :=
      (hasDerivAt_id p).add ((Real.hasDerivAt_sin p).const_mul (1 / 2 : ℝ))
    rw [hd.deriv]; linarith [Real.neg_one_le_cos p]
  refine StrictMonoOn.strictConvexOn_of_deriv convex_univ
    (fun p _ => (mp5GradEnergy_hasDerivAt p).continuousAt.continuousWithinAt) ?_
  rw [show deriv mp5GradEnergy = fun p => p + (1 / 2) * Real.sin p from
    funext fun p => (mp5GradEnergy_hasDerivAt p).deriv]
  exact hmono.strictMonoOn _

/-- `mp5ValEnergy fval` is strictly convex on `ℝ` (its second derivative is `1 + 3 z² ≥ 1`). -/
theorem mp5ValEnergy_strictConvex (fval : ℝ) :
    StrictConvexOn ℝ Set.univ (mp5ValEnergy fval) := by
  have hmono : StrictMono (fun z : ℝ => fval + z + z ^ 3) := by
    apply strictMono_of_deriv_pos; intro z
    have hd : HasDerivAt (fun t : ℝ => fval + t + t ^ 3) (1 + 3 * z ^ 2) z :=
      (((hasDerivAt_const z fval).add (hasDerivAt_id z)).add (hasDerivAt_pow 3 z)).congr_deriv
        (by ring)
    rw [hd.deriv]; nlinarith
  refine StrictMonoOn.strictConvexOn_of_deriv convex_univ
    (fun z _ => (mp5ValEnergy_hasDerivAt fval z).continuousAt.continuousWithinAt) ?_
  rw [show deriv (mp5ValEnergy fval) = fun z => fval + z + z ^ 3 from
    funext fun z => (mp5ValEnergy_hasDerivAt fval z).deriv]
  exact hmono.strictMonoOn _

/-- First variation (Euler–Lagrange directional derivative) of `mp5Functional`: for continuous
`f, u, u', v, v'` on `[0, π]`, the Gateaux derivative of `mp5Functional` at `(u, u')` in direction
`(v, v')` equals the nonlinear weak form of Model Problem 5. -/
theorem mp5Functional_eulerLagrange {f u u' v v' : ℝ → ℝ}
    (hf : ContinuousOn f (Set.uIcc 0 Real.pi)) (hu : ContinuousOn u (Set.uIcc 0 Real.pi))
    (hu' : ContinuousOn u' (Set.uIcc 0 Real.pi)) (hv : ContinuousOn v (Set.uIcc 0 Real.pi))
    (hv' : ContinuousOn v' (Set.uIcc 0 Real.pi)) :
    HasDerivAt
      (fun t => mp5Functional f (fun x => u x + t * v x) (fun x => u' x + t * v' x))
      (∫ x in (0 : ℝ)..Real.pi,
        ((u' x + (1 / 2) * Real.sin (u' x)) * v' x + (f x + u x + u x ^ 3) * v x)) 0 := by
  let F : ℝ → ℝ → ℝ := fun t x =>
    mp5GradEnergy (u' x + t * v' x) + mp5ValEnergy (f x) (u x + t * v x)
  let F' : ℝ → ℝ → ℝ := fun t x =>
    (u' x + t * v' x + (1 / 2) * Real.sin (u' x + t * v' x)) * v' x +
      (f x + (u x + t * v x) + (u x + t * v x) ^ 3) * v x
  let μ : Measure ℝ := volume.restrict (Set.Ioc 0 Real.pi)
  let K : Set (ℝ × ℝ) := Metric.closedBall (0 : ℝ) 1 ×ˢ Set.uIcc (0 : ℝ) Real.pi
  have hFeq : (fun t => mp5Functional f (fun x => u x + t * v x) (fun x => u' x + t * v' x)) =
      fun t => ∫ x, F t x ∂μ :=
    funext fun t => by rw [mp5Functional_def, intervalIntegral.integral_of_le Real.pi_pos.le]
  have hLeq : (∫ x in (0 : ℝ)..Real.pi,
      ((u' x + (1 / 2) * Real.sin (u' x)) * v' x + (f x + u x + u x ^ 3) * v x)) =
      ∫ x, F' 0 x ∂μ := by
    rw [intervalIntegral.integral_of_le Real.pi_pos.le]
    exact setIntegral_congr_fun measurableSet_Ioc fun x _ => by simp [F']
  rw [hFeq, hLeq]
  have hsub : Set.Ioc 0 Real.pi ⊆ Set.uIcc 0 Real.pi := by
    rw [Set.uIcc_of_le Real.pi_pos.le]; exact Set.Ioc_subset_Icc_self
  have hF_cont : ∀ t, ContinuousOn (F t) (Set.uIcc 0 Real.pi) := fun t => by
    simp only [F, mp5GradEnergy_apply, mp5ValEnergy_apply]; fun_prop (disch := assumption)
  have hF0_int : Integrable (F 0) μ := by
    have hc := hF_cont 0; rw [Set.uIcc_of_le Real.pi_pos.le] at hc
    exact hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hF'_cont : ContinuousOn (F' 0) (Set.uIcc 0 Real.pi) := by
    simp only [F']; fun_prop (disch := assumption)
  have hF'_joint : ContinuousOn (fun p : ℝ × ℝ => F' p.1 p.2) K := by
    have hp1 : ContinuousOn (fun p : ℝ × ℝ => p.1) K := continuousOn_fst
    have hf2 : ContinuousOn (fun p : ℝ × ℝ => f p.2) K := hf.comp continuousOn_snd mapsTo_snd_prod
    have hu2 : ContinuousOn (fun p : ℝ × ℝ => u p.2) K := hu.comp continuousOn_snd mapsTo_snd_prod
    have hu'2 : ContinuousOn (fun p : ℝ × ℝ => u' p.2) K :=
      hu'.comp continuousOn_snd mapsTo_snd_prod
    have hv2 : ContinuousOn (fun p : ℝ × ℝ => v p.2) K := hv.comp continuousOn_snd mapsTo_snd_prod
    have hv'2 : ContinuousOn (fun p : ℝ × ℝ => v' p.2) K :=
      hv'.comp continuousOn_snd mapsTo_snd_prod
    have ha : ContinuousOn (fun p : ℝ × ℝ => u' p.2 + p.1 * v' p.2) K := hu'2.add (hp1.mul hv'2)
    have hb : ContinuousOn (fun p : ℝ × ℝ => u p.2 + p.1 * v p.2) K := hu2.add (hp1.mul hv2)
    exact ((ha.add (continuousOn_const.mul (Real.continuous_sin.comp_continuousOn ha))).mul
      hv'2).add (((hf2.add hb).add (hb.pow 3)).mul hv2)
  have hK : IsCompact K := (isCompact_closedBall (0 : ℝ) 1).prod isCompact_uIcc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hF'_joint
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (s := Metric.ball (0 : ℝ) 1) (F := F) (F' := F') (bound := fun _ => max C 0)
    (Metric.ball_mem_nhds 0 zero_lt_one)
    (Filter.Eventually.of_forall fun t =>
      ((hF_cont t).mono hsub).aestronglyMeasurable measurableSet_Ioc)
    hF0_int ((hF'_cont.mono hsub).aestronglyMeasurable measurableSet_Ioc)
    ((ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun x hx t ht =>
      (hC (t, x) ⟨Metric.ball_subset_closedBall ht, hsub hx⟩).trans (le_max_left C 0)))
    (integrableOn_const (hs := measure_Ioc_lt_top.ne))
    (Filter.Eventually.of_forall fun x t _ =>
      ((mp5GradEnergy_hasDerivAt _).comp t
        ((((hasDerivAt_id t).mul_const (v' x)).const_add (u' x)).congr_deriv (by ring))).add
      ((mp5ValEnergy_hasDerivAt (f x) _).comp t
        ((((hasDerivAt_id t).mul_const (v x)).const_add (u x)).congr_deriv (by ring))))).2

/-- Uniqueness of weak Euler–Lagrange critical points for Model Problem 5: any two `C¹` solutions
satisfying the weak equation against their difference `u₁ - u₂` must coincide on `[0, π]`. -/
theorem mp5Functional_unique_critical {f u₁ u₁' u₂ u₂' : ℝ → ℝ}
    (hu₁ : ContinuousOn u₁ (Set.Icc 0 Real.pi)) (hu₁' : ContinuousOn u₁' (Set.Icc 0 Real.pi))
    (hu₂ : ContinuousOn u₂ (Set.Icc 0 Real.pi)) (hu₂' : ContinuousOn u₂' (Set.Icc 0 Real.pi))
    (hf : ContinuousOn f (Set.Icc 0 Real.pi))
    (hsol₁ : ∫ x in (0 : ℝ)..Real.pi,
      ((u₁' x + (1 / 2) * Real.sin (u₁' x)) * (u₁' x - u₂' x) +
        (f x + u₁ x + u₁ x ^ 3) * (u₁ x - u₂ x)) = 0)
    (hsol₂ : ∫ x in (0 : ℝ)..Real.pi,
      ((u₂' x + (1 / 2) * Real.sin (u₂' x)) * (u₁' x - u₂' x) +
        (f x + u₂ x + u₂ x ^ 3) * (u₁ x - u₂ x)) = 0) :
    ∀ x ∈ Set.Icc 0 Real.pi, u₁ x = u₂ x := by
  let g : ℝ → ℝ := fun x =>
    ((u₁' x + (1 / 2) * Real.sin (u₁' x)) - (u₂' x + (1 / 2) * Real.sin (u₂' x))) *
      (u₁' x - u₂' x) + ((u₁ x + u₁ x ^ 3) - (u₂ x + u₂ x ^ 3)) * (u₁ x - u₂ x)
  have hg_cont : ContinuousOn g (Set.Icc 0 Real.pi) := by
    simp only [g]; fun_prop (disch := assumption)
  have hg_lb : ∀ x, (u₁ x - u₂ x) ^ 2 ≤ g x := fun x => by
    have hsin := Real.abs_sin_sub_sin_le (u₁' x) (u₂' x)
    have h1 : 0 ≤ ((u₁' x + (1 / 2) * Real.sin (u₁' x)) -
        (u₂' x + (1 / 2) * Real.sin (u₂' x))) * (u₁' x - u₂' x) := by
      have habs : |(Real.sin (u₁' x) - Real.sin (u₂' x)) * (u₁' x - u₂' x)| ≤
          (u₁' x - u₂' x) ^ 2 := by rw [abs_mul, ← sq_abs]; nlinarith [abs_nonneg (u₁' x - u₂' x)]
      have hneg := neg_abs_le ((Real.sin (u₁' x) - Real.sin (u₂' x)) * (u₁' x - u₂' x))
      nlinarith [sq_nonneg (u₁' x - u₂' x)]
    have h2 : (u₁ x - u₂ x) ^ 2 ≤ ((u₁ x + u₁ x ^ 3) - (u₂ x + u₂ x ^ 3)) * (u₁ x - u₂ x) := by
      have halg : ((u₁ x + u₁ x ^ 3) - (u₂ x + u₂ x ^ 3)) * (u₁ x - u₂ x) - (u₁ x - u₂ x) ^ 2 =
          (u₁ x - u₂ x) ^ 2 * ((u₁ x + u₂ x / 2) ^ 2 + (3 / 4) * (u₂ x) ^ 2) := by ring
      nlinarith [sq_nonneg (u₁ x - u₂ x), sq_nonneg (u₁ x + u₂ x / 2), sq_nonneg (u₂ x)]
    dsimp only [g]
    linarith
  have hi₁ : IntervalIntegrable (fun x => (u₁' x + (1 / 2) * Real.sin (u₁' x)) * (u₁' x - u₂' x) +
      (f x + u₁ x + u₁ x ^ 3) * (u₁ x - u₂ x)) volume 0 Real.pi :=
    (by rw [Set.uIcc_of_le Real.pi_pos.le]; fun_prop (disch := assumption) :
      ContinuousOn _ (Set.uIcc 0 Real.pi)).intervalIntegrable
  have hi₂ : IntervalIntegrable (fun x => (u₂' x + (1 / 2) * Real.sin (u₂' x)) * (u₁' x - u₂' x) +
      (f x + u₂ x + u₂ x ^ 3) * (u₁ x - u₂ x)) volume 0 Real.pi :=
    (by rw [Set.uIcc_of_le Real.pi_pos.le]; fun_prop (disch := assumption) :
      ContinuousOn _ (Set.uIcc 0 Real.pi)).intervalIntegrable
  have hint_zero : ∫ x in (0 : ℝ)..Real.pi, g x = 0 := by
    have hsub := intervalIntegral.integral_sub hi₁ hi₂
    rw [show (fun x => _) = g from funext fun x => by simp only [g]; ring,
      hsol₁, hsol₂, sub_self] at hsub
    exact hsub
  intro x hx; by_contra hne
  have hpos : 0 < g x := lt_of_lt_of_le (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)) (hg_lb x)
  have hint_pos := intervalIntegral.integral_pos Real.pi_pos hg_cont
    (fun t _ => (sq_nonneg _).trans (hg_lb t)) ⟨x, hx, hpos⟩
  linarith

/-! ### Section 4.6: Model Problem 6 (Discontinuous parameters in 2D & Neumann erratum) -/

/-- Smooth weight polynomial `w(x₁, x₂) = (x₁ - π)(x₂ - π) x₁ x₂ (1 - ‖x - (π/2, π/2)‖²)` for
Model Problem 6. -/
noncomputable def mp6Weight (x₁ x₂ : ℝ) : ℝ :=
  (x₁ - Real.pi) * (x₂ - Real.pi) * x₁ * x₂ *
    (1 - ((x₁ - Real.pi / 2) ^ 2 + (x₂ - Real.pi / 2) ^ 2))

/-- Pointwise evaluation of `mp6Weight`. -/
@[simp] theorem mp6Weight_apply (x₁ x₂ : ℝ) :
    mp6Weight x₁ x₂ = (x₁ - Real.pi) * (x₂ - Real.pi) * x₁ * x₂ *
      (1 - ((x₁ - Real.pi / 2) ^ 2 + (x₂ - Real.pi / 2) ^ 2)) := by rfl

/-- Piecewise-constant 2D diffusion coefficient `σ(x₁, x₂)` of Model Problem 6. -/
noncomputable def mp6Sigma (x₁ x₂ : ℝ) : ℝ :=
  if (x₁ - Real.pi / 2) ^ 2 + (x₂ - Real.pi / 2) ^ 2 < 1 then 2 else 1

/-- Definitional formula for `mp6Sigma`. -/
theorem mp6Sigma_def (x₁ x₂ : ℝ) :
    mp6Sigma x₁ x₂ = if (x₁ - Real.pi / 2) ^ 2 + (x₂ - Real.pi / 2) ^ 2 < 1 then 2 else 1 := by rfl

/-- Exact weak solution `u*(x₁, x₂) = w(x₁, x₂) / σ(x₁, x₂)` of Model Problem 6. -/
noncomputable def mp6Exact (x₁ x₂ : ℝ) : ℝ := mp6Weight x₁ x₂ / mp6Sigma x₁ x₂

/-- Pointwise evaluation of `mp6Exact`. -/
@[simp] theorem mp6Exact_apply (x₁ x₂ : ℝ) :
    mp6Exact x₁ x₂ = mp6Weight x₁ x₂ / mp6Sigma x₁ x₂ := by rfl

/-- Partial derivative `∂w/∂x₁` of `mp6Weight`. -/
noncomputable def mp6WeightDx₁ (x₁ x₂ : ℝ) : ℝ := deriv (fun t => mp6Weight t x₂) x₁

/-- Partial derivative `∂w/∂x₂` of `mp6Weight`. -/
noncomputable def mp6WeightDx₂ (x₁ x₂ : ℝ) : ℝ := deriv (fun t => mp6Weight x₁ t) x₂

/-- Forcing term `f = Δw = ∂²w/∂x₁² + ∂²w/∂x₂²` of Model Problem 6. -/
noncomputable def mp6Forcing (x₁ x₂ : ℝ) : ℝ :=
  deriv (fun t => mp6WeightDx₁ t x₂) x₁ + deriv (fun t => mp6WeightDx₂ x₁ t) x₂

/-- Literal printed Neumann boundary integrand `π (x₁ - π) x₁ (1 - π)` in Model Problem 6. -/
noncomputable def mp6NeumannLiteral (x₁ : ℝ) : ℝ := Real.pi * (x₁ - Real.pi) * x₁ * (1 - Real.pi)

/-- Pointwise evaluation of `mp6NeumannLiteral`. -/
@[simp] theorem mp6NeumannLiteral_apply (x₁ : ℝ) :
    mp6NeumannLiteral x₁ = Real.pi * (x₁ - Real.pi) * x₁ * (1 - Real.pi) := by rfl

/-- Repaired Neumann boundary integrand `(∂w/∂x₂)(x₁, π) = π(x₁ - π)x₁(1 - (x₁ - π/2)² - (π/2)²)`
for Model Problem 6. -/
noncomputable def mp6NeumannRepaired (x₁ : ℝ) : ℝ :=
  Real.pi * (x₁ - Real.pi) * x₁ * (1 - (x₁ - Real.pi / 2) ^ 2 - (Real.pi / 2) ^ 2)

/-- Pointwise evaluation of `mp6NeumannRepaired`. -/
@[simp] theorem mp6NeumannRepaired_apply (x₁ : ℝ) :
    mp6NeumannRepaired x₁ =
      Real.pi * (x₁ - Real.pi) * x₁ * (1 - (x₁ - Real.pi / 2) ^ 2 - (Real.pi / 2) ^ 2) := by rfl

/-- `mp6Exact` is continuous on all of `ℝ × ℝ`, including across the discontinuity circle
`(x₁ - π/2)² + (x₂ - π/2)² = 1` where `mp6Weight` vanishes. -/
theorem mp6Exact_continuous : Continuous (fun p : ℝ × ℝ => mp6Exact p.1 p.2) := by
  let r : ℝ × ℝ → ℝ := fun p => (p.1 - Real.pi / 2) ^ 2 + (p.2 - Real.pi / 2) ^ 2
  have hr : Continuous r := by fun_prop
  rw [show (fun p : ℝ × ℝ => mp6Exact p.1 p.2) =
      fun p => if r p < 1 then mp6Weight p.1 p.2 / 2 else mp6Weight p.1 p.2 from funext fun p => by
    simp only [mp6Exact_apply, mp6Sigma_def, r]; split_ifs <;> simp]
  refine Continuous.if (fun p hp => ?_) (by simp only [mp6Weight_apply]; fun_prop)
    (by simp only [mp6Weight_apply]; fun_prop)
  have hopen : IsOpen {q : ℝ × ℝ | r q < 1} := isOpen_lt hr continuous_const
  have hnot : ¬ (r p < 1) := by simpa [hopen.interior_eq] using hp.2
  have hsub : {q : ℝ × ℝ | r q < 1} ⊆ {q : ℝ × ℝ | r q ≤ 1} := fun q (hq : r q < 1) =>
    show r q ≤ 1 from le_of_lt hq
  have heq : (p.1 - Real.pi / 2) ^ 2 + (p.2 - Real.pi / 2) ^ 2 = 1 :=
    le_antisymm (closure_minimal hsub (isClosed_le hr continuous_const) hp.1) (not_lt.mp hnot)
  simp [mp6Weight_apply, heq]

/-- `mp6Exact` vanishes on the three Dirichlet boundary edges `x₁ = 0`, `x₁ = π`, and `x₂ = 0`. -/
theorem mp6Exact_dirichlet_bc (x₁ x₂ : ℝ) :
    mp6Exact 0 x₂ = 0 ∧ mp6Exact Real.pi x₂ = 0 ∧ mp6Exact x₁ 0 = 0 := by
  simp [mp6Exact_apply, mp6Weight_apply]

/-- Normal derivative `(∂w/∂x₂)(x₁, π)` equals `mp6NeumannRepaired x₁`. -/
theorem mp6Weight_neumann_deriv_pi (x₁ : ℝ) :
    HasDerivAt (fun x₂ => mp6Weight x₁ x₂) (mp6NeumannRepaired x₁) Real.pi := by
  let g : ℝ → ℝ := fun x₂ =>
    (x₁ - Real.pi) * x₁ * x₂ * (1 - ((x₁ - Real.pi / 2) ^ 2 + (x₂ - Real.pi / 2) ^ 2))
  rw [show (fun x₂ => mp6Weight x₁ x₂) = fun x₂ => (x₂ - Real.pi) * g x₂ from
    funext fun x₂ => by simp only [mp6Weight_apply, g]; ring]
  have hg_diff : DifferentiableAt ℝ g Real.pi := by simp only [g]; fun_prop
  exact (((hasDerivAt_id Real.pi).sub_const Real.pi).mul hg_diff.hasDerivAt).congr_deriv
    (by simp only [g, mp6NeumannRepaired_apply, id_eq]; ring)

/-- Off the interface circle `(x₁ - π/2)² + (x₂ - π/2)² = 1`, the flux `σ(x) ∇u*(x)` equals
`∇w(x)`. -/
theorem mp6Exact_flux_eq_weight_grad {x₁ x₂ : ℝ}
    (h : (x₁ - Real.pi / 2) ^ 2 + (x₂ - Real.pi / 2) ^ 2 ≠ 1) :
    mp6Sigma x₁ x₂ * deriv (fun t => mp6Exact t x₂) x₁ = mp6WeightDx₁ x₁ x₂ ∧
    mp6Sigma x₁ x₂ * deriv (fun t => mp6Exact x₁ t) x₂ = mp6WeightDx₂ x₁ x₂ := by
  have hσ_ne : mp6Sigma x₁ x₂ ≠ 0 := by rw [mp6Sigma_def]; split_ifs <;> norm_num
  have hloc : ∀ {g : ℝ → ℝ} {a : ℝ} (_hg : Continuous g) (hne : g a ≠ 1),
      (fun t => if g t < 1 then (2 : ℝ) else 1) =ᶠ[nhds a]
        fun _ => if g a < 1 then (2 : ℝ) else 1 := by
    intro g a hg hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · filter_upwards [hg.continuousAt.preimage_mem_nhds (Iio_mem_nhds hlt)] with t ht
      change g t < 1 at ht
      rw [ite_eq_left_iff.mpr fun h => (h ht).elim, ite_eq_left_iff.mpr fun h => (h hlt).elim]
    · filter_upwards [hg.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hgt)] with t ht
      change 1 < g t at ht
      rw [ite_eq_right_iff.mpr fun h => (not_lt.mpr (le_of_lt ht) h).elim,
        ite_eq_right_iff.mpr fun h => (not_lt.mpr hgt.le h).elim]
  have hloc₁ : (fun t => mp6Exact t x₂) =ᶠ[nhds x₁] fun t => mp6Weight t x₂ / mp6Sigma x₁ x₂ := by
    filter_upwards [hloc (g := fun t => (t - Real.pi / 2) ^ 2 + (x₂ - Real.pi / 2) ^ 2)
      (by fun_prop) h] with t ht
    simp only [mp6Exact_apply, mp6Sigma_def, ht]
  have hloc₂ : (fun t => mp6Exact x₁ t) =ᶠ[nhds x₂] fun t => mp6Weight x₁ t / mp6Sigma x₁ x₂ := by
    filter_upwards [hloc (g := fun t => (x₁ - Real.pi / 2) ^ 2 + (t - Real.pi / 2) ^ 2)
      (by fun_prop) h] with t ht
    simp only [mp6Exact_apply, mp6Sigma_def, ht]
  exact ⟨by rw [hloc₁.deriv_eq, deriv_div_const, mp6WeightDx₁]; field_simp [hσ_ne],
    by rw [hloc₂.deriv_eq, deriv_div_const, mp6WeightDx₂]; field_simp [hσ_ne]⟩

private theorem mp6WeightDx₁_explicit (x₁ x₂ : ℝ) :
    mp6WeightDx₁ x₁ x₂ =
      (x₂ - Real.pi) * x₂ *
        ((2 * x₁ - Real.pi) * (1 - ((x₁ - Real.pi / 2) ^ 2 + (x₂ - Real.pi / 2) ^ 2)) -
          2 * (x₁ - Real.pi) * x₁ * (x₁ - Real.pi / 2)) := by
  rw [mp6WeightDx₁, show (fun t => mp6Weight t x₂) = fun t =>
      (x₂ - Real.pi) * x₂ *
        ((t - Real.pi) * t * (1 - ((t - Real.pi / 2) ^ 2 + (x₂ - Real.pi / 2) ^ 2))) from
    funext fun t => by simp only [mp6Weight_apply]; ring]
  have ha := ((hasDerivAt_id x₁).sub_const Real.pi).mul (hasDerivAt_id x₁)
  have hb := (hasDerivAt_const x₁ (1 : ℝ)).sub
    ((((hasDerivAt_id x₁).sub_const (Real.pi / 2)).pow 2).add_const ((x₂ - Real.pi / 2) ^ 2))
  exact (((ha.mul hb).const_mul ((x₂ - Real.pi) * x₂)).congr_deriv (by
    simp only [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, id_eq]; ring)).deriv

private theorem mp6WeightDx₂_explicit (x₁ x₂ : ℝ) : mp6WeightDx₂ x₁ x₂ = mp6WeightDx₁ x₂ x₁ := by
  simp only [mp6WeightDx₂, mp6WeightDx₁]; congr 1; funext t; simp only [mp6Weight_apply]; ring

private theorem mp6WeightDxx₁_hasDerivAt (x₁ x₂ : ℝ) :
    HasDerivAt (fun t => mp6WeightDx₁ t x₂)
      ((x₂ - Real.pi) * x₂ *
        (2 * (1 - ((x₁ - Real.pi / 2) ^ 2 + (x₂ - Real.pi / 2) ^ 2)) -
          4 * (2 * x₁ - Real.pi) * (x₁ - Real.pi / 2) - 2 * (x₁ - Real.pi) * x₁)) x₁ := by
  rw [show (fun t => mp6WeightDx₁ t x₂) = fun t =>
      (x₂ - Real.pi) * x₂ *
        ((2 * t - Real.pi) * (1 - ((t - Real.pi / 2) ^ 2 + (x₂ - Real.pi / 2) ^ 2)) -
          2 * (t - Real.pi) * t * (t - Real.pi / 2)) from
    funext fun t => mp6WeightDx₁_explicit t x₂]
  have h1 := ((hasDerivAt_id x₁).const_mul 2).sub_const Real.pi
  have h2 := (hasDerivAt_const x₁ (1 : ℝ)).sub
    ((((hasDerivAt_id x₁).sub_const (Real.pi / 2)).pow 2).add_const ((x₂ - Real.pi / 2) ^ 2))
  have h3 := ((((hasDerivAt_id x₁).sub_const Real.pi).const_mul 2).mul (hasDerivAt_id x₁)).mul
    ((hasDerivAt_id x₁).sub_const (Real.pi / 2))
  exact (((h1.mul h2).sub h3).const_mul ((x₂ - Real.pi) * x₂)).congr_deriv (by
    simp only [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, id_eq]; ring)

/-- Repaired 2D weak formulation of Model Problem 6: using the flux `σ ∇u* = ∇w`, the exact
solution satisfies the 2D weak equation with the repaired Neumann boundary term
`mp6NeumannRepaired` for every `C¹` test function `v` vanishing on `Γ_D`. -/
theorem mp6_repaired_weak_solution {v v₁ v₂ : ℝ → ℝ → ℝ}
    (hv_cont : Continuous (fun p : ℝ × ℝ => v p.1 p.2))
    (hv₁_cont : Continuous (fun p : ℝ × ℝ => v₁ p.1 p.2))
    (hv₂_cont : Continuous (fun p : ℝ × ℝ => v₂ p.1 p.2))
    (hv₁ : ∀ x₁ x₂, HasDerivAt (fun t => v t x₂) (v₁ x₁ x₂) x₁)
    (hv₂ : ∀ x₁ x₂, HasDerivAt (fun t => v x₁ t) (v₂ x₁ x₂) x₂)
    (hbc₀ : ∀ x₂, v 0 x₂ = 0) (hbcπ : ∀ x₂, v Real.pi x₂ = 0) (hbc_bot : ∀ x₁, v x₁ 0 = 0) :
    (∫ x₁ in (0 : ℝ)..Real.pi, ∫ x₂ in (0 : ℝ)..Real.pi,
      (mp6WeightDx₁ x₁ x₂ * v₁ x₁ x₂ + mp6WeightDx₂ x₁ x₂ * v₂ x₁ x₂ +
        mp6Forcing x₁ x₂ * v x₁ x₂)) -
      ∫ x₁ in (0 : ℝ)..Real.pi, v x₁ Real.pi * mp6NeumannRepaired x₁ = 0 := by
  let A : ℝ → ℝ → ℝ := fun x₁ x₂ =>
    mp6WeightDx₁ x₁ x₂ * v₁ x₁ x₂ + deriv (fun t => mp6WeightDx₁ t x₂) x₁ * v x₁ x₂
  let B : ℝ → ℝ → ℝ := fun x₁ x₂ =>
    mp6WeightDx₂ x₁ x₂ * v₂ x₁ x₂ + deriv (fun t => mp6WeightDx₂ x₁ t) x₂ * v x₁ x₂
  have hDx₁_cont : Continuous (fun p : ℝ × ℝ => mp6WeightDx₁ p.1 p.2) := by
    rw [show (fun p : ℝ × ℝ => mp6WeightDx₁ p.1 p.2) = _ from
      funext fun p => mp6WeightDx₁_explicit p.1 p.2]; fun_prop
  have hDx₂_cont : Continuous (fun p : ℝ × ℝ => mp6WeightDx₂ p.1 p.2) := by
    rw [show (fun p : ℝ × ℝ => mp6WeightDx₂ p.1 p.2) = fun p => mp6WeightDx₁ p.2 p.1 from
      funext fun p => mp6WeightDx₂_explicit p.1 p.2]
    exact hDx₁_cont.comp continuous_swap
  have hDxx₁_cont : Continuous (fun p : ℝ × ℝ => deriv (fun t => mp6WeightDx₁ t p.2) p.1) := by
    rw [show (fun p : ℝ × ℝ => deriv (fun t => mp6WeightDx₁ t p.2) p.1) = _ from
      funext fun p => (mp6WeightDxx₁_hasDerivAt p.1 p.2).deriv]; fun_prop
  have hDxx₂_cont : Continuous (fun p : ℝ × ℝ => deriv (fun t => mp6WeightDx₂ p.1 t) p.2) := by
    rw [show (fun p : ℝ × ℝ => deriv (fun t => mp6WeightDx₂ p.1 t) p.2) =
      fun p => deriv (fun t => mp6WeightDx₁ t p.1) p.2 from funext fun p => by
        congr 1; funext t; exact mp6WeightDx₂_explicit p.1 t]
    exact hDxx₁_cont.comp continuous_swap
  have hA_cont : Continuous (fun p : ℝ × ℝ => A p.1 p.2) :=
    (hDx₁_cont.mul hv₁_cont).add (hDxx₁_cont.mul hv_cont)
  have hB_cont : Continuous (fun p : ℝ × ℝ => B p.1 p.2) :=
    (hDx₂_cont.mul hv₂_cont).add (hDxx₂_cont.mul hv_cont)
  have hsplit : ∀ x₁,
      ∫ x₂ in (0 : ℝ)..Real.pi,
        (mp6WeightDx₁ x₁ x₂ * v₁ x₁ x₂ + mp6WeightDx₂ x₁ x₂ * v₂ x₁ x₂ +
          mp6Forcing x₁ x₂ * v x₁ x₂) =
      (∫ x₂ in (0 : ℝ)..Real.pi, A x₁ x₂) + ∫ x₂ in (0 : ℝ)..Real.pi, B x₁ x₂ := fun x₁ => by
    rw [show (fun x₂ => mp6WeightDx₁ x₁ x₂ * v₁ x₁ x₂ + mp6WeightDx₂ x₁ x₂ * v₂ x₁ x₂ +
        mp6Forcing x₁ x₂ * v x₁ x₂) = fun x₂ => A x₁ x₂ + B x₁ x₂ from
      funext fun x₂ => by simp only [A, B, mp6Forcing]; ring]
    exact intervalIntegral.integral_add
      ((hA_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 Real.pi)
      ((hB_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 Real.pi)
  simp_rw [hsplit]
  have hB_eval : ∀ x₁, ∫ x₂ in (0 : ℝ)..Real.pi, B x₁ x₂ =
      v x₁ Real.pi * mp6NeumannRepaired x₁ := fun x₁ => by
    have hDxx₂ : ∀ x₂, DifferentiableAt ℝ (fun t => mp6WeightDx₂ x₁ t) x₂ := fun x₂ => by
      rw [show (fun t => mp6WeightDx₂ x₁ t) = fun t => mp6WeightDx₁ t x₁ from
        funext fun t => mp6WeightDx₂_explicit x₁ t]
      exact (mp6WeightDxx₁_hasDerivAt x₂ x₁).differentiableAt
    have hF : ∀ x₂ ∈ Set.uIcc 0 Real.pi,
        HasDerivAt (fun t => mp6WeightDx₂ x₁ t * v x₁ t) (B x₁ x₂) x₂ := fun x₂ _ =>
      ((hDxx₂ x₂).hasDerivAt.mul (hv₂ x₁ x₂)).congr_deriv (by simp only [B]; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      ((hB_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 Real.pi),
      hbc_bot x₁, mul_zero, sub_zero, mp6WeightDx₂, (mp6Weight_neumann_deriv_pi x₁).deriv, mul_comm]
  have hA_zero : ∫ x₁ in (0 : ℝ)..Real.pi, ∫ x₂ in (0 : ℝ)..Real.pi, A x₁ x₂ = 0 := by
    simp_rw [intervalIntegral.integral_of_le Real.pi_pos.le]
    have hint_prod : Integrable (Function.uncurry A)
        ((volume.restrict (Set.Ioc 0 Real.pi)).prod (volume.restrict (Set.Ioc 0 Real.pi))) := by
      rw [Measure.prod_restrict]
      exact (hA_cont.continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
    rw [MeasureTheory.integral_integral_swap hint_prod]
    refine setIntegral_eq_zero_of_forall_eq_zero fun x₂ _ => ?_
    rw [← intervalIntegral.integral_of_le Real.pi_pos.le]
    have hF : ∀ x₁ ∈ Set.uIcc 0 Real.pi,
        HasDerivAt (fun t => mp6WeightDx₁ t x₂ * v t x₂) (A x₁ x₂) x₁ := fun x₁ _ =>
      ((mp6WeightDxx₁_hasDerivAt x₁ x₂).differentiableAt.hasDerivAt.mul (hv₁ x₁ x₂)).congr_deriv
        (by simp only [A]; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      ((hA_cont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable 0 Real.pi),
      hbc₀ x₂, hbcπ x₂]; ring
  have hIntA : IntervalIntegrable (fun x₁ => ∫ x₂ in (0 : ℝ)..Real.pi, A x₁ x₂) volume 0
      Real.pi :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hA_cont 0
      Real.pi).intervalIntegrable 0 Real.pi
  have hIntB : IntervalIntegrable (fun x₁ => ∫ x₂ in (0 : ℝ)..Real.pi, B x₁ x₂) volume 0
      Real.pi := by
    simp_rw [hB_eval]
    have hnr : Continuous (fun x₁ => mp6NeumannRepaired x₁) := by
      simp only [mp6NeumannRepaired_apply]; fun_prop
    exact ((hv_cont.comp (continuous_id.prodMk continuous_const)).mul hnr).intervalIntegrable 0
      Real.pi
  rw [intervalIntegral.integral_add hIntA hIntB, hA_zero, zero_add]
  simp_rw [hB_eval]; ring

/-- Pointwise discrepancy between the printed and repaired Neumann integrands at `x₁ = π/2`. -/
theorem mp6_neumann_disagree_midpoint :
    mp6NeumannLiteral (Real.pi / 2) ≠ mp6NeumannRepaired (Real.pi / 2) := by
  simp only [mp6NeumannLiteral_apply, mp6NeumannRepaired_apply, sub_self, ne_eq]
  intro h
  have hfac : Real.pi * (Real.pi / 2 - Real.pi) * (Real.pi / 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero Real.pi_pos.ne' (by linarith [Real.pi_pos]))
      (by positivity [Real.pi_pos])
  have heq : 1 - Real.pi = 1 - 0 ^ 2 - (Real.pi / 2) ^ 2 := mul_left_cancel₀ hfac h
  have h2 : Real.pi * (Real.pi - 4) = 0 := by linarith
  rcases mul_eq_zero.mp h2 with h0 | h4 <;> linarith [Real.pi_pos, Real.pi_lt_four]

/-- Counterexample refuting the literal printed Neumann boundary term of Model Problem 6: for the
admissible test function `v(x₁, x₂) = sin x₁ sin(x₂ / 2)` (vanishing on `Γ_D`), the repaired 2D
weak residual vanishes while the literal printed 2D weak residual is strictly negative (hence
nonzero). -/
theorem mp6_literal_neumann_counterexample :
    (∫ x₁ in (0 : ℝ)..Real.pi, ∫ x₂ in (0 : ℝ)..Real.pi,
      (mp6WeightDx₁ x₁ x₂ * (Real.cos x₁ * Real.sin (x₂ / 2)) +
        mp6WeightDx₂ x₁ x₂ * (Real.sin x₁ * ((1 / 2) * Real.cos (x₂ / 2))) +
        mp6Forcing x₁ x₂ * (Real.sin x₁ * Real.sin (x₂ / 2)))) -
      ∫ x₁ in (0 : ℝ)..Real.pi,
        (Real.sin x₁ * Real.sin (Real.pi / 2)) * mp6NeumannLiteral x₁ ≠ 0 := by
  have hrep := mp6_repaired_weak_solution
    (v := fun x₁ x₂ => Real.sin x₁ * Real.sin (x₂ / 2))
    (v₁ := fun x₁ x₂ => Real.cos x₁ * Real.sin (x₂ / 2))
    (v₂ := fun x₁ x₂ => Real.sin x₁ * ((1 / 2) * Real.cos (x₂ / 2)))
    (by fun_prop) (by fun_prop) (by fun_prop)
    (fun x₁ x₂ => (Real.hasDerivAt_sin x₁).mul_const (Real.sin (x₂ / 2)))
    (fun x₁ x₂ => by
      have hlin : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) x₂ := (hasDerivAt_id x₂).div_const 2
      exact (hlin.sin.const_mul (Real.sin x₁)).congr_deriv (by ring))
    (fun x₂ => by simp) (fun x₂ => by simp) (fun x₁ => by simp)
  have hI : (∫ x₁ in (0 : ℝ)..Real.pi, ∫ x₂ in (0 : ℝ)..Real.pi,
      (mp6WeightDx₁ x₁ x₂ * (Real.cos x₁ * Real.sin (x₂ / 2)) +
        mp6WeightDx₂ x₁ x₂ * (Real.sin x₁ * ((1 / 2) * Real.cos (x₂ / 2))) +
        mp6Forcing x₁ x₂ * (Real.sin x₁ * Real.sin (x₂ / 2)))) =
      ∫ x₁ in (0 : ℝ)..Real.pi,
        (Real.sin x₁ * Real.sin (Real.pi / 2)) * mp6NeumannRepaired x₁ := by linarith
  rw [hI, ← intervalIntegral.integral_sub
    ((by simp only [mp6NeumannRepaired_apply]; fun_prop :
      Continuous fun x₁ => (Real.sin x₁ * Real.sin (Real.pi / 2)) * mp6NeumannRepaired x₁
    ).intervalIntegrable 0 Real.pi)
    ((by simp only [mp6NeumannLiteral_apply]; fun_prop :
      Continuous fun x₁ => (Real.sin x₁ * Real.sin (Real.pi / 2)) * mp6NeumannLiteral x₁
    ).intervalIntegrable 0 Real.pi)]
  let F : ℝ → ℝ := fun x₁ =>
    let t := x₁ - Real.pi / 2
    Real.pi * (
      -(((t ^ 4 - 12 * t ^ 2 + 24) * (-Real.cos x₁)) + (4 * t ^ 3 - 24 * t) * Real.sin x₁) +
      Real.pi * ((t ^ 2 - 2) * (-Real.cos x₁) + 2 * t * Real.sin x₁) -
      (Real.pi ^ 2 / 4) * (Real.pi - Real.pi ^ 2 / 4) * (-Real.cos x₁))
  have hF : ∀ x₁ ∈ Set.uIcc 0 Real.pi, HasDerivAt F
      ((Real.sin x₁ * Real.sin (Real.pi / 2)) * mp6NeumannRepaired x₁ -
        (Real.sin x₁ * Real.sin (Real.pi / 2)) * mp6NeumannLiteral x₁) x₁ := by
    intro x₁ _
    have ht := (hasDerivAt_id x₁).sub_const (Real.pi / 2)
    have hnc := (Real.hasDerivAt_cos x₁).neg
    have hs := Real.hasDerivAt_sin x₁
    have hp4 := ((ht.pow 4).sub ((ht.pow 2).const_mul 12)).add_const 24
    have hp3 := ((ht.pow 3).const_mul 4).sub (ht.const_mul 24)
    have hp2 := (ht.pow 2).sub_const 2
    have hp1 := ht.const_mul 2
    have hall := (((((hp4.mul hnc).add (hp3.mul hs)).neg).add
      (((hp2.mul hnc).add (hp1.mul hs)).const_mul Real.pi)).sub
      (hnc.const_mul ((Real.pi ^ 2 / 4) * (Real.pi - Real.pi ^ 2 / 4)))).const_mul Real.pi
    exact hall.congr_deriv (by
      simp only [Real.sin_pi_div_two, mul_one, mp6NeumannRepaired_apply, mp6NeumannLiteral_apply,
        Pi.sub_apply, Pi.pow_apply, Pi.neg_apply, id_eq]
      ring)
  have hint : IntervalIntegrable (fun x₁ =>
      (Real.sin x₁ * Real.sin (Real.pi / 2)) * mp6NeumannRepaired x₁ -
        (Real.sin x₁ * Real.sin (Real.pi / 2)) * mp6NeumannLiteral x₁) volume 0 Real.pi :=
    ((by simp only [mp6NeumannRepaired_apply, mp6NeumannLiteral_apply]; fun_prop :
      Continuous _).intervalIntegrable 0 Real.pi)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
  rw [show F Real.pi - F 0 = Real.pi * (6 * Real.pi ^ 2 - 4 * Real.pi - 48) by
    simp only [F, Real.cos_pi, Real.sin_pi, Real.cos_zero, Real.sin_zero]; ring]
  have hneg : 6 * Real.pi ^ 2 - 4 * Real.pi - 48 < 0 := by
    have hlo : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
    have hhi : Real.pi < 3.15 := Real.pi_lt_d2
    nlinarith
  exact (mul_neg_of_pos_of_neg Real.pi_pos hneg).ne

end Papers.arxiv_2210_14129
