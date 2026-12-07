module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arun Kumar Bhardwaj, Vishvesh Kumar, Shyam
   Swarup Mondal, "Estimates for the nonlinear viscoelastic damped wave equation on compact Lie
   groups", arXiv:2207.06645v3, https://arxiv.org/abs/2207.06645v3, DOI:
   https://doi.org/10.1017/prm.2023.38. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Viscoelastic Wave ODE Fundamental Kernels and Spectral Decay Estimates

Scalar fundamental kernels $\mathcal{K}_0(t, \lambda^2)$ and $\mathcal{K}_1(t, \lambda^2)$
solving the decoupled viscoelastic damped harmonic oscillator
$$y''(t) + (1 + \lambda^2) y'(t) + \lambda^2 y(t) = 0$$
with initial data $(1, 0)$ and $(0, 1)$, together with their first and second time derivatives,
semigroup/Duhamel identities, uniform spectral bounds across the four spectral regions
$\mathcal{R}_1, \mathcal{R}_2, \mathcal{R}_3, \mathcal{R}_4$, polynomial-exponential decay,
and a sharp integrable short-time smoothing bound for $\lambda \partial_t \mathcal{K}_1$.

## Main declarations

* `kernelZero`, `kernelOne`: fundamental kernels $\mathcal{K}_0(t, \lambda^2)$ and
  $\mathcal{K}_1(t, \lambda^2)$ covering both $\lambda^2 \neq 1$ and the resonant case
  $\lambda^2 = 1$.
* `derivKernelZero`, `derivKernelOne`, `secondDerivKernelZero`, `secondDerivKernelOne`: first
  and second time derivatives of $\mathcal{K}_0$ and $\mathcal{K}_1$.
* `hasDerivAt_kernelZero`, `hasDerivAt_kernelOne`, `ode_kernelZero`, `ode_kernelOne`: exact
  differentiability and satisfaction of the viscoelastic damped oscillator ODE.
* `kernelZero_add`, `kernelOne_add`, `duhamel_ode`: time-translation semigroup identities and
  Duhamel's principle for inhomogeneous forcing.
* `abs_kernelZero_zero_freq_le`, `abs_kernelZero_regionTwo_le`, `abs_kernelZero_regionThree_le`,
  `abs_kernelZero_regionFour_le`, `sqrt_mul_abs_kernelOne_regionFour_le`: uniform spectral
  decay bounds across $\mathcal{R}_1$–$\mathcal{R}_4$.
* `exists_sqrt_mul_abs_derivKernelOne_le`: sharp $t^{-1/2}(1+t)^{-1}$ smoothing bound for
  $\sqrt{\lambda^2} |\partial_t \mathcal{K}_1(t, \lambda^2)|$ valid for all $t > 0$ and
  $\lambda^2 \ge 0$.
* `exists_one_add_pow_mul_exp_neg_le_rpow_neg_three`: polynomial-exponential domination
  $(1 + t)^k e^{-\delta t} \le C (1 + t)^{-3}$ for $\delta > 0$.

## Source correspondence

* Section 3 (`\label{sec4}`): decoupled mode ODE (`\eqref{eq7}`), fundamental kernels
  (`\eqref{eq8}`–`\eqref{eq255}`), time derivatives (`\eqref{eq25}`), spectral regions
  $\mathcal{R}_1$–$\mathcal{R}_4$ (`\eqref{eqA}`, `\eqref{eqB}`), and modewise decay estimates
  (`\eqref{eq13}`–`\eqref{eq29}`, `\eqref{eqnew}`, `\eqref{eqneww}`, `\eqref{eqnewww}`).
* Section 5 (`\label{sec6}`): Duhamel representation (`\eqref{eq3111}`) and integrable
  short-time kernel bound repairing the $(i, j) = (1, 1)$ convolution step in `\eqref{f}`.

## Formalization notes

* In `\eqref{f}` at $(i, j) = (1, 1)$, the text bounds
  $\|\partial_t (-\mathcal{L})^{1/2} E_1(t - s, \cdot)\|_{L^2(G)}$ by $(1 + t - s)^{-3/2}$,
  which fails for $t - s \to 0^+$ because $\lambda_\xi e^{-\lambda_\xi^2 \tau}$ is only in
  $L^2$ with norm $O(\tau^{-1/2})$. The sharp bound `exists_sqrt_mul_abs_derivKernelOne_le`
  supplies the integrable factor $\tau^{-1/2} (1 + \tau)^{-1}$.
-/

namespace Papers.arxiv_2207_06645

@[expose] public section

/-! ### Definitions and Basic Identities -/

/-- Fundamental kernel $\mathcal{K}_0(t, \lambda^2)$ solving
$y'' + (1 + \lambda^2) y' + \lambda^2 y = 0$ with $y(0) = 1$, $y'(0) = 0$. -/
noncomputable def kernelZero (t lamSq : ℝ) : ℝ :=
  if lamSq = 1 then (1 + t) * Real.exp (-t)
  else (Real.exp (-lamSq * t) - lamSq * Real.exp (-t)) / (1 - lamSq)

/-- Fundamental kernel $\mathcal{K}_1(t, \lambda^2)$ solving
$y'' + (1 + \lambda^2) y' + \lambda^2 y = 0$ with $y(0) = 0$, $y'(0) = 1$. -/
noncomputable def kernelOne (t lamSq : ℝ) : ℝ :=
  if lamSq = 1 then t * Real.exp (-t)
  else (Real.exp (-lamSq * t) - Real.exp (-t)) / (1 - lamSq)

/-- First time derivative $\partial_t \mathcal{K}_0(t, \lambda^2)$. -/
noncomputable def derivKernelZero (t lamSq : ℝ) : ℝ :=
  if lamSq = 1 then -t * Real.exp (-t)
  else lamSq * (Real.exp (-t) - Real.exp (-lamSq * t)) / (1 - lamSq)

/-- First time derivative $\partial_t \mathcal{K}_1(t, \lambda^2)$. -/
noncomputable def derivKernelOne (t lamSq : ℝ) : ℝ :=
  if lamSq = 1 then (1 - t) * Real.exp (-t)
  else (Real.exp (-t) - lamSq * Real.exp (-lamSq * t)) / (1 - lamSq)

/-- Second time derivative $\partial_t^2 \mathcal{K}_0(t, \lambda^2)$. -/
noncomputable def secondDerivKernelZero (t lamSq : ℝ) : ℝ :=
  if lamSq = 1 then (t - 1) * Real.exp (-t)
  else (lamSq ^ 2 * Real.exp (-lamSq * t) - lamSq * Real.exp (-t)) / (1 - lamSq)

/-- Second time derivative $\partial_t^2 \mathcal{K}_1(t, \lambda^2)$. -/
noncomputable def secondDerivKernelOne (t lamSq : ℝ) : ℝ :=
  if lamSq = 1 then (t - 2) * Real.exp (-t)
  else (lamSq ^ 2 * Real.exp (-lamSq * t) - Real.exp (-t)) / (1 - lamSq)

theorem kernelZero_def (t lamSq : ℝ) :
    kernelZero t lamSq =
      if lamSq = 1 then (1 + t) * Real.exp (-t)
      else (Real.exp (-lamSq * t) - lamSq * Real.exp (-t)) / (1 - lamSq) := rfl

theorem kernelOne_def (t lamSq : ℝ) :
    kernelOne t lamSq =
      if lamSq = 1 then t * Real.exp (-t)
      else (Real.exp (-lamSq * t) - Real.exp (-t)) / (1 - lamSq) := rfl

theorem derivKernelZero_def (t lamSq : ℝ) :
    derivKernelZero t lamSq =
      if lamSq = 1 then -t * Real.exp (-t)
      else lamSq * (Real.exp (-t) - Real.exp (-lamSq * t)) / (1 - lamSq) := rfl

theorem derivKernelOne_def (t lamSq : ℝ) :
    derivKernelOne t lamSq =
      if lamSq = 1 then (1 - t) * Real.exp (-t)
      else (Real.exp (-t) - lamSq * Real.exp (-lamSq * t)) / (1 - lamSq) := rfl

theorem secondDerivKernelZero_def (t lamSq : ℝ) :
    secondDerivKernelZero t lamSq =
      if lamSq = 1 then (t - 1) * Real.exp (-t)
      else (lamSq ^ 2 * Real.exp (-lamSq * t) - lamSq * Real.exp (-t)) / (1 - lamSq) := rfl

theorem secondDerivKernelOne_def (t lamSq : ℝ) :
    secondDerivKernelOne t lamSq =
      if lamSq = 1 then (t - 2) * Real.exp (-t)
      else (lamSq ^ 2 * Real.exp (-lamSq * t) - Real.exp (-t)) / (1 - lamSq) := rfl

@[simp]
theorem kernelZero_one (t : ℝ) : kernelZero t 1 = (1 + t) * Real.exp (-t) := by
  simp [kernelZero]

@[simp]
theorem kernelOne_one (t : ℝ) : kernelOne t 1 = t * Real.exp (-t) := by
  simp [kernelOne]

@[simp]
theorem derivKernelZero_one (t : ℝ) : derivKernelZero t 1 = -t * Real.exp (-t) := by
  simp [derivKernelZero]

@[simp]
theorem derivKernelOne_one (t : ℝ) : derivKernelOne t 1 = (1 - t) * Real.exp (-t) := by
  simp [derivKernelOne]

@[simp]
theorem secondDerivKernelZero_one (t : ℝ) :
    secondDerivKernelZero t 1 = (t - 1) * Real.exp (-t) := by
  simp [secondDerivKernelZero]

@[simp]
theorem secondDerivKernelOne_one (t : ℝ) :
    secondDerivKernelOne t 1 = (t - 2) * Real.exp (-t) := by
  simp [secondDerivKernelOne]

theorem kernelZero_of_ne_one (t : ℝ) {lamSq : ℝ} (h : lamSq ≠ 1) :
    kernelZero t lamSq = (Real.exp (-lamSq * t) - lamSq * Real.exp (-t)) / (1 - lamSq) := by
  simp [kernelZero, h]

theorem kernelOne_of_ne_one (t : ℝ) {lamSq : ℝ} (h : lamSq ≠ 1) :
    kernelOne t lamSq = (Real.exp (-lamSq * t) - Real.exp (-t)) / (1 - lamSq) := by
  simp [kernelOne, h]

theorem derivKernelZero_of_ne_one (t : ℝ) {lamSq : ℝ} (h : lamSq ≠ 1) :
    derivKernelZero t lamSq = lamSq * (Real.exp (-t) - Real.exp (-lamSq * t)) / (1 - lamSq) := by
  simp [derivKernelZero, h]

theorem derivKernelOne_of_ne_one (t : ℝ) {lamSq : ℝ} (h : lamSq ≠ 1) :
    derivKernelOne t lamSq = (Real.exp (-t) - lamSq * Real.exp (-lamSq * t)) / (1 - lamSq) := by
  simp [derivKernelOne, h]

theorem secondDerivKernelZero_of_ne_one (t : ℝ) {lamSq : ℝ} (h : lamSq ≠ 1) :
    secondDerivKernelZero t lamSq =
      (lamSq ^ 2 * Real.exp (-lamSq * t) - lamSq * Real.exp (-t)) / (1 - lamSq) := by
  simp [secondDerivKernelZero, h]

theorem secondDerivKernelOne_of_ne_one (t : ℝ) {lamSq : ℝ} (h : lamSq ≠ 1) :
    secondDerivKernelOne t lamSq =
      (lamSq ^ 2 * Real.exp (-lamSq * t) - Real.exp (-t)) / (1 - lamSq) := by
  simp [secondDerivKernelOne, h]

@[simp]
theorem kernelZero_zero (lamSq : ℝ) : kernelZero 0 lamSq = 1 := by
  by_cases h : lamSq = 1
  · subst h; simp
  · rw [kernelZero_of_ne_one 0 h]; simp [sub_ne_zero.mpr (Ne.symm h)]

@[simp]
theorem kernelOne_zero (lamSq : ℝ) : kernelOne 0 lamSq = 0 := by
  by_cases h : lamSq = 1
  · subst h; simp
  · rw [kernelOne_of_ne_one 0 h]; simp

@[simp]
theorem derivKernelZero_zero (lamSq : ℝ) : derivKernelZero 0 lamSq = 0 := by
  by_cases h : lamSq = 1
  · subst h; simp
  · rw [derivKernelZero_of_ne_one 0 h]; simp

@[simp]
theorem derivKernelOne_zero (lamSq : ℝ) : derivKernelOne 0 lamSq = 1 := by
  by_cases h : lamSq = 1
  · subst h; simp
  · rw [derivKernelOne_of_ne_one 0 h]; simp [sub_ne_zero.mpr (Ne.symm h)]

@[simp]
theorem kernelZero_at_zero_freq (t : ℝ) : kernelZero t 0 = 1 := by
  rw [kernelZero_of_ne_one t zero_ne_one]; simp

@[simp]
theorem kernelOne_at_zero_freq (t : ℝ) : kernelOne t 0 = 1 - Real.exp (-t) := by
  rw [kernelOne_of_ne_one t zero_ne_one]; simp

@[simp]
theorem derivKernelZero_at_zero_freq (t : ℝ) : derivKernelZero t 0 = 0 := by
  rw [derivKernelZero_of_ne_one t zero_ne_one]; simp

@[simp]
theorem derivKernelOne_at_zero_freq (t : ℝ) : derivKernelOne t 0 = Real.exp (-t) := by
  rw [derivKernelOne_of_ne_one t zero_ne_one]; simp

/-- Algebraic relation $\mathcal{K}_0(t, \lambda^2) = \mathcal{K}_1(t, \lambda^2) + e^{-t}$. -/
theorem kernelZero_eq_kernelOne_add_exp (t lamSq : ℝ) :
    kernelZero t lamSq = kernelOne t lamSq + Real.exp (-t) := by
  by_cases h : lamSq = 1
  · subst h; simp; ring
  · rw [kernelZero_of_ne_one t h, kernelOne_of_ne_one t h]
    have h1 : 1 - lamSq ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    field_simp [h1]; ring

/-- Algebraic relation
$\partial_t \mathcal{K}_0(t, \lambda^2) = -\lambda^2 \mathcal{K}_1(t, \lambda^2)$. -/
theorem derivKernelZero_eq_neg_mul_kernelOne (t lamSq : ℝ) :
    derivKernelZero t lamSq = -lamSq * kernelOne t lamSq := by
  by_cases h : lamSq = 1
  · subst h; simp
  · rw [derivKernelZero_of_ne_one t h, kernelOne_of_ne_one t h]; ring

/-- Algebraic relation
$\partial_t \mathcal{K}_1(t, \lambda^2) =
\mathcal{K}_0(t, \lambda^2) - (1 + \lambda^2)\mathcal{K}_1(t, \lambda^2)$. -/
theorem derivKernelOne_eq (t lamSq : ℝ) :
    derivKernelOne t lamSq = kernelZero t lamSq - (1 + lamSq) * kernelOne t lamSq := by
  by_cases h : lamSq = 1
  · subst h; simp; ring
  · rw [derivKernelOne_of_ne_one t h, kernelZero_of_ne_one t h, kernelOne_of_ne_one t h]
    have h1 : 1 - lamSq ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    field_simp [h1]; ring

/-! ### Time Derivatives, Smoothness, and Viscoelastic Oscillator ODE -/

private lemma hasDerivAt_id' (t : ℝ) : HasDerivAt (fun s : ℝ => s) 1 t := hasDerivAt_id t

private lemma hasDerivAt_exp_neg_mul (a t : ℝ) :
    HasDerivAt (fun s => Real.exp (-a * s)) (-a * Real.exp (-a * t)) t := by
  have h1 : HasDerivAt (fun s => -a * s) (-a) t := by
    simpa using (hasDerivAt_id t).const_mul (-a)
  exact ((Real.hasDerivAt_exp (-a * t)).comp t h1).congr_deriv (mul_comm _ _)

private lemma hasDerivAt_exp_neg (t : ℝ) :
    HasDerivAt (fun s => Real.exp (-s)) (-Real.exp (-t)) t := by
  simpa using hasDerivAt_exp_neg_mul 1 t

/-- Time derivative of $\mathcal{K}_0(\cdot, \lambda^2)$ at $t$. -/
theorem hasDerivAt_kernelZero (t lamSq : ℝ) :
    HasDerivAt (fun s => kernelZero s lamSq) (derivKernelZero t lamSq) t := by
  by_cases h : lamSq = 1
  · subst h
    have h_eq : (fun s => kernelZero s 1) = (fun s => (1 + s) * Real.exp (-s)) :=
      funext kernelZero_one
    rw [h_eq, derivKernelZero_one]
    have hlin : HasDerivAt (fun s : ℝ => 1 + s) 1 t := by
      simpa using (hasDerivAt_id t).const_add 1
    convert hlin.mul (hasDerivAt_exp_neg t) using 1
    ring
  · have h_eq : (fun s => kernelZero s lamSq) =
        (fun s => (Real.exp (-lamSq * s) - lamSq * Real.exp (-s)) / (1 - lamSq)) :=
      funext fun s => kernelZero_of_ne_one s h
    rw [h_eq, derivKernelZero_of_ne_one t h]
    have hnum := (hasDerivAt_exp_neg_mul lamSq t).sub ((hasDerivAt_exp_neg t).const_mul lamSq)
    convert hnum.div_const (1 - lamSq) using 1
    ring

/-- Time derivative of $\mathcal{K}_1(\cdot, \lambda^2)$ at $t$. -/
theorem hasDerivAt_kernelOne (t lamSq : ℝ) :
    HasDerivAt (fun s => kernelOne s lamSq) (derivKernelOne t lamSq) t := by
  by_cases h : lamSq = 1
  · subst h
    have h_eq : (fun s => kernelOne s 1) = (fun s => s * Real.exp (-s)) :=
      funext kernelOne_one
    rw [h_eq, derivKernelOne_one]
    convert (hasDerivAt_id' t).mul (hasDerivAt_exp_neg t) using 1
    ring
  · have h_eq : (fun s => kernelOne s lamSq) =
        (fun s => (Real.exp (-lamSq * s) - Real.exp (-s)) / (1 - lamSq)) :=
      funext fun s => kernelOne_of_ne_one s h
    rw [h_eq, derivKernelOne_of_ne_one t h]
    have hnum := (hasDerivAt_exp_neg_mul lamSq t).sub (hasDerivAt_exp_neg t)
    convert hnum.div_const (1 - lamSq) using 1
    ring

/-- Second time derivative of $\mathcal{K}_0(\cdot, \lambda^2)$ at $t$. -/
theorem hasDerivAt_derivKernelZero (t lamSq : ℝ) :
    HasDerivAt (fun s => derivKernelZero s lamSq) (secondDerivKernelZero t lamSq) t := by
  by_cases h : lamSq = 1
  · subst h
    have h_eq : (fun s => derivKernelZero s 1) = (fun s => -s * Real.exp (-s)) :=
      funext derivKernelZero_one
    rw [h_eq, secondDerivKernelZero_one]
    have hlin : HasDerivAt (fun s : ℝ => -s) (-1) t :=
      (hasDerivAt_id t).neg.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
    exact (hlin.mul (hasDerivAt_exp_neg t)).congr_deriv (by ring)
  · have h_eq : (fun s => derivKernelZero s lamSq) =
        (fun s => lamSq * (Real.exp (-s) - Real.exp (-lamSq * s)) / (1 - lamSq)) :=
      funext fun s => derivKernelZero_of_ne_one s h
    rw [h_eq, secondDerivKernelZero_of_ne_one t h]
    have hnum := ((hasDerivAt_exp_neg t).sub (hasDerivAt_exp_neg_mul lamSq t)).const_mul lamSq
    convert hnum.div_const (1 - lamSq) using 1
    ring

/-- Second time derivative of $\mathcal{K}_1(\cdot, \lambda^2)$ at $t$. -/
theorem hasDerivAt_derivKernelOne (t lamSq : ℝ) :
    HasDerivAt (fun s => derivKernelOne s lamSq) (secondDerivKernelOne t lamSq) t := by
  by_cases h : lamSq = 1
  · subst h
    have h_eq : (fun s => derivKernelOne s 1) = (fun s => (1 - s) * Real.exp (-s)) :=
      funext derivKernelOne_one
    rw [h_eq, secondDerivKernelOne_one]
    have hlin : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub 1
    convert hlin.mul (hasDerivAt_exp_neg t) using 1
    ring
  · have h_eq : (fun s => derivKernelOne s lamSq) =
        (fun s => (Real.exp (-s) - lamSq * Real.exp (-lamSq * s)) / (1 - lamSq)) :=
      funext fun s => derivKernelOne_of_ne_one s h
    rw [h_eq, secondDerivKernelOne_of_ne_one t h]
    have hnum := (hasDerivAt_exp_neg t).sub ((hasDerivAt_exp_neg_mul lamSq t).const_mul lamSq)
    convert hnum.div_const (1 - lamSq) using 1
    ring

@[simp]
theorem deriv_kernelZero (t lamSq : ℝ) :
    deriv (fun s => kernelZero s lamSq) t = derivKernelZero t lamSq :=
  (hasDerivAt_kernelZero t lamSq).deriv

@[simp]
theorem deriv_kernelOne (t lamSq : ℝ) :
    deriv (fun s => kernelOne s lamSq) t = derivKernelOne t lamSq :=
  (hasDerivAt_kernelOne t lamSq).deriv

@[simp]
theorem deriv_derivKernelZero (t lamSq : ℝ) :
    deriv (fun s => derivKernelZero s lamSq) t = secondDerivKernelZero t lamSq :=
  (hasDerivAt_derivKernelZero t lamSq).deriv

@[simp]
theorem deriv_derivKernelOne (t lamSq : ℝ) :
    deriv (fun s => derivKernelOne s lamSq) t = secondDerivKernelOne t lamSq :=
  (hasDerivAt_derivKernelOne t lamSq).deriv

/-- Smoothness of $\mathcal{K}_0(\cdot, \lambda^2)$. -/
theorem contDiff_kernelZero (lamSq : ℝ) : ContDiff ℝ ⊤ (fun t => kernelZero t lamSq) := by
  by_cases h : lamSq = 1
  · subst h
    have h_eq : (fun t => kernelZero t 1) = (fun t => (1 + t) * Real.exp (-t)) :=
      funext kernelZero_one
    rw [h_eq]; fun_prop
  · have h_eq : (fun t => kernelZero t lamSq) =
        (fun t => (Real.exp (-lamSq * t) - lamSq * Real.exp (-t)) / (1 - lamSq)) :=
      funext fun t => kernelZero_of_ne_one t h
    rw [h_eq]; fun_prop

/-- Smoothness of $\mathcal{K}_1(\cdot, \lambda^2)$. -/
theorem contDiff_kernelOne (lamSq : ℝ) : ContDiff ℝ ⊤ (fun t => kernelOne t lamSq) := by
  by_cases h : lamSq = 1
  · subst h
    have h_eq : (fun t => kernelOne t 1) = (fun t => t * Real.exp (-t)) :=
      funext kernelOne_one
    rw [h_eq]; fun_prop
  · have h_eq : (fun t => kernelOne t lamSq) =
        (fun t => (Real.exp (-lamSq * t) - Real.exp (-t)) / (1 - lamSq)) :=
      funext fun t => kernelOne_of_ne_one t h
    rw [h_eq]; fun_prop

/-- Smoothness of $\partial_t \mathcal{K}_0(\cdot, \lambda^2)$. -/
theorem contDiff_derivKernelZero (lamSq : ℝ) :
    ContDiff ℝ ⊤ (fun t => derivKernelZero t lamSq) := by
  have h_eq : (fun t => derivKernelZero t lamSq) = (fun t => -lamSq * kernelOne t lamSq) :=
    funext fun t => derivKernelZero_eq_neg_mul_kernelOne t lamSq
  rw [h_eq]; exact contDiff_const.mul (contDiff_kernelOne lamSq)

/-- Smoothness of $\partial_t \mathcal{K}_1(\cdot, \lambda^2)$. -/
theorem contDiff_derivKernelOne (lamSq : ℝ) :
    ContDiff ℝ ⊤ (fun t => derivKernelOne t lamSq) := by
  have h_eq : (fun t => derivKernelOne t lamSq) =
      (fun t => kernelZero t lamSq - (1 + lamSq) * kernelOne t lamSq) :=
    funext fun t => derivKernelOne_eq t lamSq
  rw [h_eq]; exact (contDiff_kernelZero lamSq).sub (contDiff_const.mul (contDiff_kernelOne lamSq))

/-- Viscoelastic damped harmonic oscillator ODE for $\mathcal{K}_0$. -/
theorem ode_kernelZero (t lamSq : ℝ) :
    secondDerivKernelZero t lamSq + (1 + lamSq) * derivKernelZero t lamSq +
      lamSq * kernelZero t lamSq = 0 := by
  by_cases h : lamSq = 1
  · subst h; simp; ring
  · rw [secondDerivKernelZero_of_ne_one t h, derivKernelZero_of_ne_one t h,
      kernelZero_of_ne_one t h]
    have h1 : 1 - lamSq ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    field_simp [h1]; ring

/-- Viscoelastic damped harmonic oscillator ODE for $\mathcal{K}_1$. -/
theorem ode_kernelOne (t lamSq : ℝ) :
    secondDerivKernelOne t lamSq + (1 + lamSq) * derivKernelOne t lamSq +
      lamSq * kernelOne t lamSq = 0 := by
  by_cases h : lamSq = 1
  · subst h; simp; ring
  · rw [secondDerivKernelOne_of_ne_one t h, derivKernelOne_of_ne_one t h,
      kernelOne_of_ne_one t h]
    have h1 : 1 - lamSq ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    field_simp [h1]; ring

/-- Viscoelastic damped harmonic oscillator ODE for any real linear combination
$u_0 \mathcal{K}_0(t, \lambda^2) + u_1 \mathcal{K}_1(t, \lambda^2)$. -/
theorem ode_linearComb (t lamSq u₀ u₁ : ℝ) :
    (secondDerivKernelZero t lamSq * u₀ + secondDerivKernelOne t lamSq * u₁) +
      (1 + lamSq) * (derivKernelZero t lamSq * u₀ + derivKernelOne t lamSq * u₁) +
      lamSq * (kernelZero t lamSq * u₀ + kernelOne t lamSq * u₁) = 0 := by
  linear_combination u₀ * ode_kernelZero t lamSq + u₁ * ode_kernelOne t lamSq

/-! ### Semigroup Time-Translation Identities and Duhamel's Principle -/

/-- Time-translation semigroup identity for $\mathcal{K}_0(t + s, \lambda^2)$. -/
theorem kernelZero_add (t s lamSq : ℝ) :
    kernelZero (t + s) lamSq =
      kernelZero t lamSq * kernelZero s lamSq + kernelOne t lamSq * derivKernelZero s lamSq := by
  by_cases h : lamSq = 1
  · subst h
    simp only [kernelZero_one, kernelOne_one, derivKernelZero_one, neg_add_rev, Real.exp_add]
    ring
  · rw [kernelZero_of_ne_one (t + s) h, kernelZero_of_ne_one t h, kernelZero_of_ne_one s h,
      kernelOne_of_ne_one t h, derivKernelZero_of_ne_one s h]
    have h1 : 1 - lamSq ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    have hexp1 : Real.exp (-lamSq * (t + s)) = Real.exp (-lamSq * t) * Real.exp (-lamSq * s) := by
      rw [show -lamSq * (t + s) = -lamSq * t + -lamSq * s by ring, Real.exp_add]
    have hexp2 : Real.exp (-(t + s)) = Real.exp (-t) * Real.exp (-s) := by
      rw [show -(t + s) = -t + -s by ring, Real.exp_add]
    rw [hexp1, hexp2]; field_simp [h1]; ring

/-- Time-translation semigroup identity for $\mathcal{K}_1(t + s, \lambda^2)$. -/
theorem kernelOne_add (t s lamSq : ℝ) :
    kernelOne (t + s) lamSq =
      kernelZero t lamSq * kernelOne s lamSq + kernelOne t lamSq * derivKernelOne s lamSq := by
  by_cases h : lamSq = 1
  · subst h
    simp only [kernelOne_one, kernelZero_one, derivKernelOne_one, neg_add_rev, Real.exp_add]
    ring
  · rw [kernelOne_of_ne_one (t + s) h, kernelZero_of_ne_one t h, kernelOne_of_ne_one s h,
      kernelOne_of_ne_one t h, derivKernelOne_of_ne_one s h]
    have h1 : 1 - lamSq ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    have hexp1 : Real.exp (-lamSq * (t + s)) = Real.exp (-lamSq * t) * Real.exp (-lamSq * s) := by
      rw [show -lamSq * (t + s) = -lamSq * t + -lamSq * s by ring, Real.exp_add]
    have hexp2 : Real.exp (-(t + s)) = Real.exp (-t) * Real.exp (-s) := by
      rw [show -(t + s) = -t + -s by ring, Real.exp_add]
    rw [hexp1, hexp2]; field_simp [h1]; ring

private lemma hasDerivAt_add_const (s t : ℝ) : HasDerivAt (fun r : ℝ => r + s) 1 t := by
  simpa using (hasDerivAt_id t).add_const s

/-- Time-translation semigroup identity for $\partial_t \mathcal{K}_0(t + s, \lambda^2)$. -/
theorem derivKernelZero_add (t s lamSq : ℝ) :
    derivKernelZero (t + s) lamSq =
      derivKernelZero t lamSq * kernelZero s lamSq +
        derivKernelOne t lamSq * derivKernelZero s lamSq := by
  have hcomp : HasDerivAt ((fun r => kernelZero r lamSq) ∘ fun r => r + s)
      (derivKernelZero (t + s) lamSq * 1) t :=
    (hasDerivAt_kernelZero (t + s) lamSq).comp t (hasDerivAt_add_const s t)
  have h1 : HasDerivAt (fun r => kernelZero (r + s) lamSq) (derivKernelZero (t + s) lamSq) t :=
    hcomp.congr_deriv (mul_one _)
  have h2 : HasDerivAt
      (fun r => kernelZero r lamSq * kernelZero s lamSq +
        kernelOne r lamSq * derivKernelZero s lamSq)
      (derivKernelZero t lamSq * kernelZero s lamSq +
        derivKernelOne t lamSq * derivKernelZero s lamSq) t :=
    ((hasDerivAt_kernelZero t lamSq).mul_const _).add ((hasDerivAt_kernelOne t lamSq).mul_const _)
  have h_eq : (fun r => kernelZero (r + s) lamSq) =
      (fun r => kernelZero r lamSq * kernelZero s lamSq +
        kernelOne r lamSq * derivKernelZero s lamSq) :=
    funext fun r => kernelZero_add r s lamSq
  rw [h_eq] at h1; exact h1.unique h2

/-- Time-translation semigroup identity for $\partial_t \mathcal{K}_1(t + s, \lambda^2)$. -/
theorem derivKernelOne_add (t s lamSq : ℝ) :
    derivKernelOne (t + s) lamSq =
      derivKernelZero t lamSq * kernelOne s lamSq +
        derivKernelOne t lamSq * derivKernelOne s lamSq := by
  have hcomp : HasDerivAt ((fun r => kernelOne r lamSq) ∘ fun r => r + s)
      (derivKernelOne (t + s) lamSq * 1) t :=
    (hasDerivAt_kernelOne (t + s) lamSq).comp t (hasDerivAt_add_const s t)
  have h1 : HasDerivAt (fun r => kernelOne (r + s) lamSq) (derivKernelOne (t + s) lamSq) t :=
    hcomp.congr_deriv (mul_one _)
  have h2 : HasDerivAt
      (fun r => kernelZero r lamSq * kernelOne s lamSq +
        kernelOne r lamSq * derivKernelOne s lamSq)
      (derivKernelZero t lamSq * kernelOne s lamSq +
        derivKernelOne t lamSq * derivKernelOne s lamSq) t :=
    ((hasDerivAt_kernelZero t lamSq).mul_const _).add ((hasDerivAt_kernelOne t lamSq).mul_const _)
  have h_eq : (fun r => kernelOne (r + s) lamSq) =
      (fun r => kernelZero r lamSq * kernelOne s lamSq +
        kernelOne r lamSq * derivKernelOne s lamSq) :=
    funext fun r => kernelOne_add r s lamSq
  rw [h_eq] at h1; exact h1.unique h2

private lemma integral_exp_sub_mul (a t : ℝ) (g : ℝ → ℝ) :
    (∫ s in (0 : ℝ)..t, Real.exp (-a * (t - s)) * g s) =
      Real.exp (-a * t) * ∫ s in (0 : ℝ)..t, Real.exp (a * s) * g s := by
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s _ => ?_
  rw [show -a * (t - s) = -a * t + a * s by ring, Real.exp_add]; ring

private lemma hasDerivAt_exp_mul_integral {g : ℝ → ℝ} (hg : Continuous g) (a t : ℝ) :
    HasDerivAt (fun r => Real.exp (-a * r) * ∫ s in (0 : ℝ)..r, Real.exp (a * s) * g s)
      (-a * Real.exp (-a * t) * (∫ s in (0 : ℝ)..t, Real.exp (a * s) * g s) + g t) t := by
  have hcont : Continuous (fun s => Real.exp (a * s) * g s) := by fun_prop
  have hi : HasDerivAt (fun r => ∫ s in (0 : ℝ)..r, Real.exp (a * s) * g s)
      (Real.exp (a * t) * g t) t :=
    intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 t)
      (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt
  have hexp : Real.exp (-a * t) * Real.exp (a * t) = 1 := by rw [← Real.exp_add]; simp
  refine ((hasDerivAt_exp_neg_mul a t).mul hi).congr_deriv ?_
  calc -a * Real.exp (-a * t) * (∫ s in (0 : ℝ)..t, Real.exp (a * s) * g s) +
        Real.exp (-a * t) * (Real.exp (a * t) * g t)
      = -a * Real.exp (-a * t) * (∫ s in (0 : ℝ)..t, Real.exp (a * s) * g s) +
        (Real.exp (-a * t) * Real.exp (a * t)) * g t := by ring
    _ = -a * Real.exp (-a * t) * (∫ s in (0 : ℝ)..t, Real.exp (a * s) * g s) + g t := by
        rw [hexp]; ring

/-- First derivative of the Duhamel integral $\int_0^t \mathcal{K}_1(t - s, \lambda^2) f(s)\,ds$
for continuous forcing $f$. -/
theorem duhamel_hasDerivAt {f : ℝ → ℝ} (hf : Continuous f) (t lamSq : ℝ) :
    HasDerivAt (fun r => ∫ s in (0 : ℝ)..r, kernelOne (r - s) lamSq * f s)
      (∫ s in (0 : ℝ)..t, derivKernelOne (t - s) lamSq * f s) t := by
  by_cases h : lamSq = 1
  · subst h
    have hxf : Continuous (fun s => s * f s) := continuous_id.mul hf
    have hsplit : ∀ r : ℝ, (∫ s in (0 : ℝ)..r, kernelOne (r - s) 1 * f s) =
        r * (Real.exp (-1 * r) * ∫ s in (0 : ℝ)..r, Real.exp (1 * s) * f s) -
          Real.exp (-1 * r) * ∫ s in (0 : ℝ)..r, Real.exp (1 * s) * (s * f s) := by
      intro r
      have h1 : Continuous (fun s => r * (Real.exp (-1 * (r - s)) * f s)) := by fun_prop
      have h2 : Continuous (fun s => Real.exp (-1 * (r - s)) * (s * f s)) := by fun_prop
      have heq : (∫ s in (0 : ℝ)..r, kernelOne (r - s) 1 * f s) =
          r * (∫ s in (0 : ℝ)..r, Real.exp (-1 * (r - s)) * f s) -
            ∫ s in (0 : ℝ)..r, Real.exp (-1 * (r - s)) * (s * f s) := by
        rw [← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_sub (h1.intervalIntegrable 0 r) (h2.intervalIntegrable 0 r)]
        refine intervalIntegral.integral_congr fun s _ => ?_
        rw [kernelOne_one, neg_one_mul]; ring
      rw [heq, integral_exp_sub_mul 1 r f, integral_exp_sub_mul 1 r (fun s => s * f s)]
    simp_rw [hsplit]
    have hd1 := (hasDerivAt_id' t).mul (hasDerivAt_exp_mul_integral hf 1 t)
    have hd2 := hasDerivAt_exp_mul_integral hxf 1 t
    refine (hd1.sub hd2).congr_deriv ?_
    have h1 : Continuous (fun s => (1 - t) * (Real.exp (-1 * (t - s)) * f s)) := by fun_prop
    have h2 : Continuous (fun s => Real.exp (-1 * (t - s)) * (s * f s)) := by fun_prop
    have heq : (∫ s in (0 : ℝ)..t, derivKernelOne (t - s) 1 * f s) =
        (1 - t) * (∫ s in (0 : ℝ)..t, Real.exp (-1 * (t - s)) * f s) +
          ∫ s in (0 : ℝ)..t, Real.exp (-1 * (t - s)) * (s * f s) := by
      rw [← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add (h1.intervalIntegrable 0 t) (h2.intervalIntegrable 0 t)]
      refine intervalIntegral.integral_congr fun s _ => ?_
      rw [derivKernelOne_one, neg_one_mul]; ring
    rw [heq, integral_exp_sub_mul 1 t f, integral_exp_sub_mul 1 t (fun s => s * f s)]; ring
  · have hsplit : ∀ r : ℝ, (∫ s in (0 : ℝ)..r, kernelOne (r - s) lamSq * f s) =
        ((Real.exp (-lamSq * r) * ∫ s in (0 : ℝ)..r, Real.exp (lamSq * s) * f s) -
          (Real.exp (-1 * r) * ∫ s in (0 : ℝ)..r, Real.exp (1 * s) * f s)) / (1 - lamSq) := by
      intro r
      have h1 : Continuous (fun s => Real.exp (-lamSq * (r - s)) * f s) := by fun_prop
      have h2 : Continuous (fun s => Real.exp (-1 * (r - s)) * f s) := by fun_prop
      have heq : (∫ s in (0 : ℝ)..r, kernelOne (r - s) lamSq * f s) =
          ((∫ s in (0 : ℝ)..r, Real.exp (-lamSq * (r - s)) * f s) -
            ∫ s in (0 : ℝ)..r, Real.exp (-1 * (r - s)) * f s) / (1 - lamSq) := by
        rw [← intervalIntegral.integral_sub (h1.intervalIntegrable 0 r) (h2.intervalIntegrable 0 r),
          ← intervalIntegral.integral_div]
        refine intervalIntegral.integral_congr fun s _ => ?_
        rw [kernelOne_of_ne_one (r - s) h, neg_one_mul]; ring
      rw [heq, integral_exp_sub_mul lamSq r f, integral_exp_sub_mul 1 r f]
    simp_rw [hsplit]
    refine (((hasDerivAt_exp_mul_integral hf lamSq t).sub
      (hasDerivAt_exp_mul_integral hf 1 t)).div_const (1 - lamSq)).congr_deriv ?_
    have h1 : Continuous (fun s => Real.exp (-1 * (t - s)) * f s) := by fun_prop
    have h2 : Continuous (fun s => lamSq * (Real.exp (-lamSq * (t - s)) * f s)) := by fun_prop
    have heq : (∫ s in (0 : ℝ)..t, derivKernelOne (t - s) lamSq * f s) =
        ((∫ s in (0 : ℝ)..t, Real.exp (-1 * (t - s)) * f s) -
          lamSq * (∫ s in (0 : ℝ)..t, Real.exp (-lamSq * (t - s)) * f s)) / (1 - lamSq) := by
      rw [← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_sub (h1.intervalIntegrable 0 t) (h2.intervalIntegrable 0 t),
        ← intervalIntegral.integral_div]
      refine intervalIntegral.integral_congr fun s _ => ?_
      rw [derivKernelOne_of_ne_one (t - s) h, neg_one_mul]; ring
    rw [heq, integral_exp_sub_mul lamSq t f, integral_exp_sub_mul 1 t f]; ring

/-- Second derivative of the Duhamel integral $\int_0^t \mathcal{K}_1(t - s, \lambda^2) f(s)\,ds$
for continuous forcing $f$. -/
theorem duhamel_deriv_hasDerivAt {f : ℝ → ℝ} (hf : Continuous f) (t lamSq : ℝ) :
    HasDerivAt (fun r => ∫ s in (0 : ℝ)..r, derivKernelOne (r - s) lamSq * f s)
      (f t + ∫ s in (0 : ℝ)..t, secondDerivKernelOne (t - s) lamSq * f s) t := by
  by_cases h : lamSq = 1
  · subst h
    have hxf : Continuous (fun s => s * f s) := continuous_id.mul hf
    have hsplit : ∀ r : ℝ, (∫ s in (0 : ℝ)..r, derivKernelOne (r - s) 1 * f s) =
        (1 - r) * (Real.exp (-1 * r) * ∫ s in (0 : ℝ)..r, Real.exp (1 * s) * f s) +
          Real.exp (-1 * r) * ∫ s in (0 : ℝ)..r, Real.exp (1 * s) * (s * f s) := by
      intro r
      have h1 : Continuous (fun s => (1 - r) * (Real.exp (-1 * (r - s)) * f s)) := by fun_prop
      have h2 : Continuous (fun s => Real.exp (-1 * (r - s)) * (s * f s)) := by fun_prop
      have heq : (∫ s in (0 : ℝ)..r, derivKernelOne (r - s) 1 * f s) =
          (1 - r) * (∫ s in (0 : ℝ)..r, Real.exp (-1 * (r - s)) * f s) +
            ∫ s in (0 : ℝ)..r, Real.exp (-1 * (r - s)) * (s * f s) := by
        rw [← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_add (h1.intervalIntegrable 0 r) (h2.intervalIntegrable 0 r)]
        refine intervalIntegral.integral_congr fun s _ => ?_
        rw [derivKernelOne_one, neg_one_mul]; ring
      rw [heq, integral_exp_sub_mul 1 r f, integral_exp_sub_mul 1 r (fun s => s * f s)]
    simp_rw [hsplit]
    have hlin : HasDerivAt (fun r : ℝ => 1 - r) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub 1
    have hd1 := hlin.mul (hasDerivAt_exp_mul_integral hf 1 t)
    have hd2 := hasDerivAt_exp_mul_integral hxf 1 t
    refine (hd1.add hd2).congr_deriv ?_
    have h1 : Continuous (fun s => (t - 2) * (Real.exp (-1 * (t - s)) * f s)) := by fun_prop
    have h2 : Continuous (fun s => Real.exp (-1 * (t - s)) * (s * f s)) := by fun_prop
    have heq : (∫ s in (0 : ℝ)..t, secondDerivKernelOne (t - s) 1 * f s) =
        (t - 2) * (∫ s in (0 : ℝ)..t, Real.exp (-1 * (t - s)) * f s) -
          ∫ s in (0 : ℝ)..t, Real.exp (-1 * (t - s)) * (s * f s) := by
      rw [← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_sub (h1.intervalIntegrable 0 t) (h2.intervalIntegrable 0 t)]
      refine intervalIntegral.integral_congr fun s _ => ?_
      rw [secondDerivKernelOne_one, neg_one_mul]; ring
    rw [heq, integral_exp_sub_mul 1 t f, integral_exp_sub_mul 1 t (fun s => s * f s)]; ring
  · have hsplit : ∀ r : ℝ, (∫ s in (0 : ℝ)..r, derivKernelOne (r - s) lamSq * f s) =
        ((Real.exp (-1 * r) * ∫ s in (0 : ℝ)..r, Real.exp (1 * s) * f s) -
          lamSq * (Real.exp (-lamSq * r) *
            ∫ s in (0 : ℝ)..r, Real.exp (lamSq * s) * f s)) / (1 - lamSq) := by
      intro r
      have h1 : Continuous (fun s => Real.exp (-1 * (r - s)) * f s) := by fun_prop
      have h2 : Continuous (fun s => lamSq * (Real.exp (-lamSq * (r - s)) * f s)) := by fun_prop
      have heq : (∫ s in (0 : ℝ)..r, derivKernelOne (r - s) lamSq * f s) =
          ((∫ s in (0 : ℝ)..r, Real.exp (-1 * (r - s)) * f s) -
            lamSq * (∫ s in (0 : ℝ)..r, Real.exp (-lamSq * (r - s)) * f s)) / (1 - lamSq) := by
        rw [← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_sub (h1.intervalIntegrable 0 r) (h2.intervalIntegrable 0 r),
          ← intervalIntegral.integral_div]
        refine intervalIntegral.integral_congr fun s _ => ?_
        rw [derivKernelOne_of_ne_one (r - s) h, neg_one_mul]; ring
      rw [heq, integral_exp_sub_mul 1 r f, integral_exp_sub_mul lamSq r f]
    simp_rw [hsplit]
    refine (((hasDerivAt_exp_mul_integral hf 1 t).sub
      ((hasDerivAt_exp_mul_integral hf lamSq t).const_mul lamSq)).div_const
        (1 - lamSq)).congr_deriv ?_
    have h1 : Continuous (fun s => lamSq ^ 2 * (Real.exp (-lamSq * (t - s)) * f s)) := by fun_prop
    have h2 : Continuous (fun s => Real.exp (-1 * (t - s)) * f s) := by fun_prop
    have h1ne : 1 - lamSq ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    have heq : (∫ s in (0 : ℝ)..t, secondDerivKernelOne (t - s) lamSq * f s) =
        (lamSq ^ 2 * (∫ s in (0 : ℝ)..t, Real.exp (-lamSq * (t - s)) * f s) -
          ∫ s in (0 : ℝ)..t, Real.exp (-1 * (t - s)) * f s) / (1 - lamSq) := by
      rw [← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_sub (h1.intervalIntegrable 0 t) (h2.intervalIntegrable 0 t),
        ← intervalIntegral.integral_div]
      refine intervalIntegral.integral_congr fun s _ => ?_
      rw [secondDerivKernelOne_of_ne_one (t - s) h, neg_one_mul]; ring
    rw [heq, integral_exp_sub_mul 1 t f, integral_exp_sub_mul lamSq t f]
    field_simp [h1ne]; ring

/-- Forced damped harmonic oscillator identity for the Duhamel integral. -/
theorem duhamel_ode {f : ℝ → ℝ} (hf : Continuous f) (t lamSq : ℝ) :
    (f t + ∫ s in (0 : ℝ)..t, secondDerivKernelOne (t - s) lamSq * f s) +
      (1 + lamSq) * (∫ s in (0 : ℝ)..t, derivKernelOne (t - s) lamSq * f s) +
      lamSq * (∫ s in (0 : ℝ)..t, kernelOne (t - s) lamSq * f s) = f t := by
  have hc1 : Continuous (fun s => secondDerivKernelOne (t - s) lamSq * f s) := by
    have : Continuous (fun s => secondDerivKernelOne (t - s) lamSq) := by
      by_cases h : lamSq = 1
      · subst h
        have : (fun s => secondDerivKernelOne (t - s) 1) =
            (fun s => (t - s - 2) * Real.exp (-(t - s))) :=
          funext fun s => secondDerivKernelOne_one (t - s)
        rw [this]; fun_prop
      · have : (fun s => secondDerivKernelOne (t - s) lamSq) =
            (fun s => (lamSq ^ 2 * Real.exp (-lamSq * (t - s)) - Real.exp (-(t - s))) /
              (1 - lamSq)) :=
          funext fun s => secondDerivKernelOne_of_ne_one (t - s) h
        rw [this]; fun_prop
    exact this.mul hf
  have hc2 : Continuous (fun s => derivKernelOne (t - s) lamSq * f s) :=
    ((contDiff_derivKernelOne lamSq).continuous.comp (continuous_const.sub continuous_id)).mul hf
  have hc3 : Continuous (fun s => kernelOne (t - s) lamSq * f s) :=
    ((contDiff_kernelOne lamSq).continuous.comp (continuous_const.sub continuous_id)).mul hf
  have h12 : (∫ s in (0 : ℝ)..t,
      (secondDerivKernelOne (t - s) lamSq * f s +
        (1 + lamSq) * (derivKernelOne (t - s) lamSq * f s))) =
      (∫ s in (0 : ℝ)..t, secondDerivKernelOne (t - s) lamSq * f s) +
        ∫ s in (0 : ℝ)..t, (1 + lamSq) * (derivKernelOne (t - s) lamSq * f s) :=
    intervalIntegral.integral_add (hc1.intervalIntegrable 0 t)
      ((hc2.const_mul (1 + lamSq)).intervalIntegrable 0 t)
  have h123 : (∫ s in (0 : ℝ)..t,
      ((secondDerivKernelOne (t - s) lamSq * f s +
          (1 + lamSq) * (derivKernelOne (t - s) lamSq * f s)) +
        lamSq * (kernelOne (t - s) lamSq * f s))) =
      (∫ s in (0 : ℝ)..t,
        (secondDerivKernelOne (t - s) lamSq * f s +
          (1 + lamSq) * (derivKernelOne (t - s) lamSq * f s))) +
        ∫ s in (0 : ℝ)..t, lamSq * (kernelOne (t - s) lamSq * f s) :=
    intervalIntegral.integral_add ((hc1.add (hc2.const_mul (1 + lamSq))).intervalIntegrable 0 t)
      ((hc3.const_mul lamSq).intervalIntegrable 0 t)
  rw [← intervalIntegral.integral_const_mul (1 + lamSq),
    ← intervalIntegral.integral_const_mul lamSq]
  have hzero : ∫ s in (0 : ℝ)..t,
      ((secondDerivKernelOne (t - s) lamSq + (1 + lamSq) * derivKernelOne (t - s) lamSq +
        lamSq * kernelOne (t - s) lamSq) * f s) = 0 := by
    simp_rw [ode_kernelOne]; simp
  calc (f t + ∫ s in (0 : ℝ)..t, secondDerivKernelOne (t - s) lamSq * f s) +
        (∫ s in (0 : ℝ)..t, (1 + lamSq) * (derivKernelOne (t - s) lamSq * f s)) +
        ∫ s in (0 : ℝ)..t, lamSq * (kernelOne (t - s) lamSq * f s)
      = f t + (((∫ s in (0 : ℝ)..t, secondDerivKernelOne (t - s) lamSq * f s) +
          (∫ s in (0 : ℝ)..t, (1 + lamSq) * (derivKernelOne (t - s) lamSq * f s))) +
          ∫ s in (0 : ℝ)..t, lamSq * (kernelOne (t - s) lamSq * f s)) := by ring
    _ = f t + ((∫ s in (0 : ℝ)..t, secondDerivKernelOne (t - s) lamSq * f s +
          (1 + lamSq) * (derivKernelOne (t - s) lamSq * f s)) +
          ∫ s in (0 : ℝ)..t, lamSq * (kernelOne (t - s) lamSq * f s)) := by rw [← h12]
    _ = f t + ∫ s in (0 : ℝ)..t,
          ((secondDerivKernelOne (t - s) lamSq + (1 + lamSq) * derivKernelOne (t - s) lamSq +
            lamSq * kernelOne (t - s) lamSq) * f s) := by
        rw [← h123]; congr 1; refine intervalIntegral.integral_congr fun s _ => ?_; ring
    _ = f t := by rw [hzero, add_zero]

/-! ### Elementary Exponential Inequalities and Uniform Spectral Region Bounds -/

private lemma exp_neg_sub_exp_neg_le {a b t : ℝ} (hab : a ≤ b) (ht : 0 ≤ t) :
    0 ≤ Real.exp (-a * t) - Real.exp (-b * t) ∧
      Real.exp (-a * t) - Real.exp (-b * t) ≤ (b - a) * t * Real.exp (-a * t) := by
  have hfactor : Real.exp (-a * t) - Real.exp (-b * t) =
      Real.exp (-a * t) * (1 - Real.exp (-((b - a) * t))) := by
    rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
  have hexp_le : Real.exp (-((b - a) * t)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hone_sub : 1 - Real.exp (-((b - a) * t)) ≤ (b - a) * t := by
    linarith [Real.add_one_le_exp (-((b - a) * t))]
  rw [hfactor]
  refine ⟨mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr hexp_le), ?_⟩
  calc Real.exp (-a * t) * (1 - Real.exp (-((b - a) * t)))
      ≤ Real.exp (-a * t) * ((b - a) * t) :=
        mul_le_mul_of_nonneg_left hone_sub (Real.exp_pos _).le
    _ = (b - a) * t * Real.exp (-a * t) := by ring

private lemma mul_exp_neg_le_one (x : ℝ) : x * Real.exp (-x) ≤ 1 := by
  have h1 : x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  calc x * Real.exp (-x) ≤ Real.exp x * Real.exp (-x) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add]; simp

private lemma sqrt_mul_exp_neg_le_one {x : ℝ} (hx : 0 ≤ x) : Real.sqrt x * Real.exp (-x) ≤ 1 := by
  by_cases hx1 : x ≤ 1
  · calc Real.sqrt x * Real.exp (-x) ≤ 1 * 1 :=
          mul_le_mul (Real.sqrt_le_iff.mpr ⟨zero_le_one, by linarith⟩)
            (Real.exp_le_one_iff.mpr (by linarith)) (Real.exp_pos _).le zero_le_one
      _ = 1 := one_mul 1
  · push Not at hx1
    have hsqrt : Real.sqrt x ≤ x := Real.sqrt_le_iff.mpr ⟨hx, by nlinarith⟩
    calc Real.sqrt x * Real.exp (-x) ≤ x * Real.exp (-x) :=
          mul_le_mul_of_nonneg_right hsqrt (Real.exp_pos _).le
      _ ≤ 1 := mul_exp_neg_le_one x

/-- Nonnegativity and linear-exponential upper bound on $\mathcal{K}_1(t, \lambda^2)$
valid for all $t \ge 0$. -/
theorem kernelOne_nonneg_and_le {t lamSq : ℝ} (ht : 0 ≤ t) :
    0 ≤ kernelOne t lamSq ∧ kernelOne t lamSq ≤ t * Real.exp (-min 1 lamSq * t) := by
  rcases lt_trichotomy lamSq 1 with hlt | rfl | hgt
  · rw [kernelOne_of_ne_one t hlt.ne, min_eq_right hlt.le]
    have h1 : 0 < 1 - lamSq := sub_pos.mpr hlt
    obtain ⟨hlo, hhi⟩ := exp_neg_sub_exp_neg_le hlt.le ht
    rw [neg_one_mul] at hlo hhi
    refine ⟨div_nonneg hlo h1.le, ?_⟩
    rw [div_le_iff₀ h1]
    linarith [show (1 - lamSq) * t * Real.exp (-lamSq * t) =
      t * Real.exp (-lamSq * t) * (1 - lamSq) by ring]
  · simp [mul_nonneg ht (Real.exp_pos _).le]
  · rw [kernelOne_of_ne_one t hgt.ne', min_eq_left hgt.le]
    have h1 : 0 < lamSq - 1 := sub_pos.mpr hgt
    have heq : (Real.exp (-lamSq * t) - Real.exp (-t)) / (1 - lamSq) =
        (Real.exp (-t) - Real.exp (-lamSq * t)) / (lamSq - 1) := by
      have hne1 : lamSq - 1 ≠ 0 := h1.ne'
      have hne2 : 1 - lamSq ≠ 0 := by linarith
      field_simp [hne1, hne2]; ring
    rw [heq, neg_one_mul]
    obtain ⟨hlo, hhi⟩ := exp_neg_sub_exp_neg_le hgt.le ht
    rw [neg_one_mul] at hlo hhi
    refine ⟨div_nonneg hlo h1.le, ?_⟩
    rw [div_le_iff₀ h1]
    linarith [show (lamSq - 1) * t * Real.exp (-t) = t * Real.exp (-t) * (lamSq - 1) by ring]

/-- Region $\mathcal{R}_1$ ($\lambda^2 = 0$): $|\mathcal{K}_0(t, 0)| \le 1$. -/
theorem abs_kernelZero_zero_freq_le (t : ℝ) : |kernelZero t 0| ≤ 1 := by simp

/-- Region $\mathcal{R}_1$ ($\lambda^2 = 0$): $|\mathcal{K}_1(t, 0)| \le 1$ for $t \ge 0$. -/
theorem abs_kernelOne_zero_freq_le {t : ℝ} (ht : 0 ≤ t) : |kernelOne t 0| ≤ 1 := by
  rw [kernelOne_at_zero_freq,
    abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))]
  linarith [Real.exp_pos (-t)]

/-- Region $\mathcal{R}_1$ ($\lambda^2 = 0$): $|\partial_t \mathcal{K}_1(t, 0)| \le e^{-t}$. -/
theorem abs_derivKernelOne_zero_freq_le (t : ℝ) : |derivKernelOne t 0| ≤ Real.exp (-t) := by
  rw [derivKernelOne_at_zero_freq, abs_of_pos (Real.exp_pos _)]

private lemma regionTwo_exp_comb_le {t lamSq δ₁ δ₂ a b : ℝ} (ht : 0 ≤ t)
    (hlo : δ₁ ≤ lamSq) (hhi : lamSq ≤ δ₂) (hδ₂ : δ₂ < 1) (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hb : 0 ≤ b) (hb1 : b ≤ 1) :
    |(a * Real.exp (-lamSq * t) - b * Real.exp (-t)) / (1 - lamSq)| ≤
      (2 / (1 - δ₂)) * Real.exp (-δ₁ * t) := by
  have h1 : 0 < 1 - lamSq := by linarith
  have h2 : 0 < 1 - δ₂ := by linarith
  rw [abs_div, abs_of_pos h1]
  have he1 : Real.exp (-lamSq * t) ≤ Real.exp (-δ₁ * t) := Real.exp_le_exp.mpr (by nlinarith)
  have he2 : Real.exp (-t) ≤ Real.exp (-δ₁ * t) := Real.exp_le_exp.mpr (by nlinarith)
  have hnum : |a * Real.exp (-lamSq * t) - b * Real.exp (-t)| ≤ 2 * Real.exp (-δ₁ * t) := by
    calc |a * Real.exp (-lamSq * t) - b * Real.exp (-t)|
        ≤ |a * Real.exp (-lamSq * t)| + |b * Real.exp (-t)| := abs_sub _ _
      _ = a * Real.exp (-lamSq * t) + b * Real.exp (-t) := by
          rw [abs_of_nonneg (mul_nonneg ha (Real.exp_pos _).le),
            abs_of_nonneg (mul_nonneg hb (Real.exp_pos _).le)]
      _ ≤ 1 * Real.exp (-δ₁ * t) + 1 * Real.exp (-δ₁ * t) := by gcongr
      _ = 2 * Real.exp (-δ₁ * t) := by ring
  calc |a * Real.exp (-lamSq * t) - b * Real.exp (-t)| / (1 - lamSq)
      ≤ (2 * Real.exp (-δ₁ * t)) / (1 - δ₂) := div_le_div₀ (by positivity) hnum h2 (by linarith)
    _ = (2 / (1 - δ₂)) * Real.exp (-δ₁ * t) := by ring

/-- Region $\mathcal{R}_2$ ($0 \le \delta_1 \le \lambda^2 \le \delta_2 < 1$):
$|\mathcal{K}_0(t, \lambda^2)| \le \frac{2}{1 - \delta_2} e^{-\delta_1 t}$. -/
theorem abs_kernelZero_regionTwo_le {t lamSq δ₁ δ₂ : ℝ} (ht : 0 ≤ t)
    (hδ₁ : 0 ≤ δ₁) (hlo : δ₁ ≤ lamSq) (hhi : lamSq ≤ δ₂) (hδ₂ : δ₂ < 1) :
    |kernelZero t lamSq| ≤ (2 / (1 - δ₂)) * Real.exp (-δ₁ * t) := by
  rw [kernelZero_of_ne_one t (by linarith)]
  simpa using regionTwo_exp_comb_le ht hlo hhi hδ₂ zero_le_one le_rfl (by linarith) (by linarith)

/-- Region $\mathcal{R}_2$ ($0 \le \delta_1 \le \lambda^2 \le \delta_2 < 1$):
$|\mathcal{K}_1(t, \lambda^2)| \le \frac{2}{1 - \delta_2} e^{-\delta_1 t}$. -/
theorem abs_kernelOne_regionTwo_le {t lamSq δ₁ δ₂ : ℝ} (ht : 0 ≤ t)
    (hlo : δ₁ ≤ lamSq) (hhi : lamSq ≤ δ₂) (hδ₂ : δ₂ < 1) :
    |kernelOne t lamSq| ≤ (2 / (1 - δ₂)) * Real.exp (-δ₁ * t) := by
  rw [kernelOne_of_ne_one t (by linarith)]
  simpa using regionTwo_exp_comb_le ht hlo hhi hδ₂ zero_le_one le_rfl zero_le_one le_rfl

/-- Region $\mathcal{R}_2$ ($0 \le \delta_1 \le \lambda^2 \le \delta_2 < 1$):
$|\partial_t \mathcal{K}_0(t, \lambda^2)| \le \frac{2}{1 - \delta_2} e^{-\delta_1 t}$. -/
theorem abs_derivKernelZero_regionTwo_le {t lamSq δ₁ δ₂ : ℝ} (ht : 0 ≤ t)
    (hδ₁ : 0 ≤ δ₁) (hlo : δ₁ ≤ lamSq) (hhi : lamSq ≤ δ₂) (hδ₂ : δ₂ < 1) :
    |derivKernelZero t lamSq| ≤ (2 / (1 - δ₂)) * Real.exp (-δ₁ * t) := by
  rw [derivKernelZero_eq_neg_mul_kernelOne, abs_mul, abs_neg,
    abs_of_nonneg (by linarith : 0 ≤ lamSq)]
  calc lamSq * |kernelOne t lamSq| ≤ 1 * ((2 / (1 - δ₂)) * Real.exp (-δ₁ * t)) :=
        mul_le_mul (by linarith) (abs_kernelOne_regionTwo_le ht hlo hhi hδ₂)
          (abs_nonneg _) zero_le_one
    _ = (2 / (1 - δ₂)) * Real.exp (-δ₁ * t) := one_mul _

/-- Region $\mathcal{R}_2$ ($0 \le \delta_1 \le \lambda^2 \le \delta_2 < 1$):
$|\partial_t \mathcal{K}_1(t, \lambda^2)| \le \frac{2}{1 - \delta_2} e^{-\delta_1 t}$. -/
theorem abs_derivKernelOne_regionTwo_le {t lamSq δ₁ δ₂ : ℝ} (ht : 0 ≤ t)
    (hδ₁ : 0 ≤ δ₁) (hlo : δ₁ ≤ lamSq) (hhi : lamSq ≤ δ₂) (hδ₂ : δ₂ < 1) :
    |derivKernelOne t lamSq| ≤ (2 / (1 - δ₂)) * Real.exp (-δ₁ * t) := by
  rw [derivKernelOne_of_ne_one t (by linarith),
    show (Real.exp (-t) - lamSq * Real.exp (-lamSq * t)) / (1 - lamSq) =
      -((lamSq * Real.exp (-lamSq * t) - 1 * Real.exp (-t)) / (1 - lamSq)) by ring, abs_neg]
  exact regionTwo_exp_comb_le ht hlo hhi hδ₂ (by linarith) (by linarith) zero_le_one le_rfl

/-- Region $\mathcal{R}_3$ ($\lambda^2 = 1$): $|\mathcal{K}_0(t, 1)| \le (1 + t) e^{-t}$. -/
theorem abs_kernelZero_regionThree_le {t : ℝ} (ht : 0 ≤ t) :
    |kernelZero t 1| ≤ (1 + t) * Real.exp (-t) := by
  rw [kernelZero_one, abs_of_nonneg (mul_nonneg (by linarith) (Real.exp_pos _).le)]

/-- Region $\mathcal{R}_3$ ($\lambda^2 = 1$): $|\mathcal{K}_1(t, 1)| \le (1 + t) e^{-t}$. -/
theorem abs_kernelOne_regionThree_le {t : ℝ} (ht : 0 ≤ t) :
    |kernelOne t 1| ≤ (1 + t) * Real.exp (-t) := by
  rw [kernelOne_one, abs_of_nonneg (mul_nonneg ht (Real.exp_pos _).le)]
  exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le

/-- Region $\mathcal{R}_3$ ($\lambda^2 = 1$):
$|\partial_t \mathcal{K}_0(t, 1)| \le (1 + t) e^{-t}$. -/
theorem abs_derivKernelZero_regionThree_le {t : ℝ} (ht : 0 ≤ t) :
    |derivKernelZero t 1| ≤ (1 + t) * Real.exp (-t) := by
  rw [derivKernelZero_one, abs_mul, abs_neg, abs_of_nonneg ht, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le

/-- Region $\mathcal{R}_3$ ($\lambda^2 = 1$):
$|\partial_t \mathcal{K}_1(t, 1)| \le (1 + t) e^{-t}$. -/
theorem abs_derivKernelOne_regionThree_le {t : ℝ} (ht : 0 ≤ t) :
    |derivKernelOne t 1| ≤ (1 + t) * Real.exp (-t) := by
  rw [derivKernelOne_one, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) (Real.exp_pos _).le

private lemma regionFour_ratio_le {lamSq δ₃ : ℝ} (hδ₃ : 1 < δ₃) (hlo : δ₃ ≤ lamSq) :
    lamSq / (lamSq - 1) ≤ δ₃ / (δ₃ - 1) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith

private lemma kernelZero_regionFour_eq (t : ℝ) {lamSq : ℝ} (hgt : 1 < lamSq) :
    kernelZero t lamSq =
      (lamSq * Real.exp (-t) - Real.exp (-lamSq * t)) / (lamSq - 1) := by
  rw [kernelZero_of_ne_one t (by linarith)]
  have hne1 : lamSq - 1 ≠ 0 := by linarith
  have hne2 : 1 - lamSq ≠ 0 := by linarith
  field_simp [hne1, hne2]; ring

private lemma kernelOne_regionFour_eq (t : ℝ) {lamSq : ℝ} (hgt : 1 < lamSq) :
    kernelOne t lamSq = (Real.exp (-t) - Real.exp (-lamSq * t)) / (lamSq - 1) := by
  rw [kernelOne_of_ne_one t (by linarith)]
  have hne1 : lamSq - 1 ≠ 0 := by linarith
  have hne2 : 1 - lamSq ≠ 0 := by linarith
  field_simp [hne1, hne2]; ring

private lemma derivKernelOne_regionFour_eq (t : ℝ) {lamSq : ℝ} (hgt : 1 < lamSq) :
    derivKernelOne t lamSq =
      (lamSq * Real.exp (-lamSq * t) - Real.exp (-t)) / (lamSq - 1) := by
  rw [derivKernelOne_of_ne_one t (by linarith)]
  have hne1 : lamSq - 1 ≠ 0 := by linarith
  have hne2 : 1 - lamSq ≠ 0 := by linarith
  field_simp [hne1, hne2]; ring

/-- Region $\mathcal{R}_4$ ($1 < \delta_3 \le \lambda^2$):
$|\mathcal{K}_0(t, \lambda^2)| \le \frac{1 + \delta_3}{\delta_3 - 1} e^{-t}$. -/
theorem abs_kernelZero_regionFour_le {t lamSq δ₃ : ℝ} (ht : 0 ≤ t)
    (hδ₃ : 1 < δ₃) (hlo : δ₃ ≤ lamSq) :
    |kernelZero t lamSq| ≤ ((1 + δ₃) / (δ₃ - 1)) * Real.exp (-t) := by
  have h1 : 0 < lamSq - 1 := by linarith
  rw [kernelZero_regionFour_eq t (by linarith), abs_div, abs_of_pos h1]
  have he : Real.exp (-lamSq * t) ≤ Real.exp (-t) := Real.exp_le_exp.mpr (by nlinarith)
  have hnum : |lamSq * Real.exp (-t) - Real.exp (-lamSq * t)| ≤ (lamSq + 1) * Real.exp (-t) := by
    calc |lamSq * Real.exp (-t) - Real.exp (-lamSq * t)|
        ≤ |lamSq * Real.exp (-t)| + |Real.exp (-lamSq * t)| := abs_sub _ _
      _ = lamSq * Real.exp (-t) + Real.exp (-lamSq * t) := by
          rw [abs_of_nonneg (mul_nonneg (by linarith) (Real.exp_pos _).le),
            abs_of_pos (Real.exp_pos _)]
      _ ≤ (lamSq + 1) * Real.exp (-t) := by linarith
  have hratio : (lamSq + 1) / (lamSq - 1) ≤ (1 + δ₃) / (δ₃ - 1) := by
    rw [div_le_div_iff₀ h1 (by linarith)]; nlinarith
  calc |lamSq * Real.exp (-t) - Real.exp (-lamSq * t)| / (lamSq - 1)
      ≤ ((lamSq + 1) * Real.exp (-t)) / (lamSq - 1) := div_le_div_of_nonneg_right hnum h1.le
    _ = ((lamSq + 1) / (lamSq - 1)) * Real.exp (-t) := by ring
    _ ≤ ((1 + δ₃) / (δ₃ - 1)) * Real.exp (-t) :=
        mul_le_mul_of_nonneg_right hratio (Real.exp_pos _).le

/-- Region $\mathcal{R}_4$ ($1 < \delta_3 \le \lambda^2$):
$|\mathcal{K}_1(t, \lambda^2)| \le \frac{2}{\delta_3 - 1} e^{-t}$. -/
theorem abs_kernelOne_regionFour_le {t lamSq δ₃ : ℝ} (ht : 0 ≤ t)
    (hδ₃ : 1 < δ₃) (hlo : δ₃ ≤ lamSq) :
    |kernelOne t lamSq| ≤ (2 / (δ₃ - 1)) * Real.exp (-t) := by
  have h1 : 0 < lamSq - 1 := by linarith
  rw [kernelOne_regionFour_eq t (by linarith), abs_div, abs_of_pos h1]
  have he : Real.exp (-lamSq * t) ≤ Real.exp (-t) := Real.exp_le_exp.mpr (by nlinarith)
  have hnum : |Real.exp (-t) - Real.exp (-lamSq * t)| ≤ 2 * Real.exp (-t) := by
    calc |Real.exp (-t) - Real.exp (-lamSq * t)|
        ≤ |Real.exp (-t)| + |Real.exp (-lamSq * t)| := abs_sub _ _
      _ = Real.exp (-t) + Real.exp (-lamSq * t) := by
          rw [abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
      _ ≤ 2 * Real.exp (-t) := by linarith
  calc |Real.exp (-t) - Real.exp (-lamSq * t)| / (lamSq - 1)
      ≤ (2 * Real.exp (-t)) / (δ₃ - 1) :=
        div_le_div₀ (by positivity) hnum (by linarith) (by linarith)
    _ = (2 / (δ₃ - 1)) * Real.exp (-t) := by ring

/-- Region $\mathcal{R}_4$ ($1 < \delta_3 \le \lambda^2$):
$\sqrt{\lambda^2} |\mathcal{K}_0(t, \lambda^2)| \le
\frac{1 + \delta_3}{\delta_3 - 1} (1 + t) e^{-t} \sqrt{\lambda^2}$. -/
theorem sqrt_mul_abs_kernelZero_regionFour_le {t lamSq δ₃ : ℝ} (ht : 0 ≤ t)
    (hδ₃ : 1 < δ₃) (hlo : δ₃ ≤ lamSq) :
    Real.sqrt lamSq * |kernelZero t lamSq| ≤
      ((1 + δ₃) / (δ₃ - 1)) * (1 + t) * Real.exp (-t) * Real.sqrt lamSq := by
  have h0 := abs_kernelZero_regionFour_le ht hδ₃ hlo
  have hC : 0 ≤ ((1 + δ₃) / (δ₃ - 1)) * Real.exp (-t) := by
    have : 0 < δ₃ - 1 := by linarith
    positivity
  calc Real.sqrt lamSq * |kernelZero t lamSq|
      ≤ Real.sqrt lamSq * (((1 + δ₃) / (δ₃ - 1)) * Real.exp (-t)) :=
        mul_le_mul_of_nonneg_left h0 (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt lamSq * (((1 + δ₃) / (δ₃ - 1)) * Real.exp (-t) * (1 + t)) :=
        mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hC (by linarith)) (Real.sqrt_nonneg _)
    _ = ((1 + δ₃) / (δ₃ - 1)) * (1 + t) * Real.exp (-t) * Real.sqrt lamSq := by ring

/-- Region $\mathcal{R}_4$ ($1 < \delta_3 \le \lambda^2$):
$\sqrt{\lambda^2} |\mathcal{K}_1(t, \lambda^2)| \le \frac{\delta_3}{\delta_3 - 1} e^{-t}$,
removing the $\lambda^2$ weight on $u_1$. -/
theorem sqrt_mul_abs_kernelOne_regionFour_le {t lamSq δ₃ : ℝ} (ht : 0 ≤ t)
    (hδ₃ : 1 < δ₃) (hlo : δ₃ ≤ lamSq) :
    Real.sqrt lamSq * |kernelOne t lamSq| ≤ (δ₃ / (δ₃ - 1)) * Real.exp (-t) := by
  obtain ⟨hnonneg, _⟩ := kernelOne_nonneg_and_le ht
  have h1 : 0 < lamSq - 1 := by linarith
  rw [abs_of_nonneg hnonneg, kernelOne_regionFour_eq t (by linarith)]
  have hsqrt_le : Real.sqrt lamSq ≤ lamSq := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  have hnum : Real.exp (-t) - Real.exp (-lamSq * t) ≤ Real.exp (-t) := by
    linarith [Real.exp_pos (-lamSq * t)]
  calc Real.sqrt lamSq * ((Real.exp (-t) - Real.exp (-lamSq * t)) / (lamSq - 1))
      ≤ lamSq * (Real.exp (-t) / (lamSq - 1)) :=
        mul_le_mul hsqrt_le (div_le_div_of_nonneg_right hnum h1.le)
          (div_nonneg (by linarith [Real.exp_le_exp.mpr (by nlinarith : -lamSq * t ≤ -t)]) h1.le)
          (by linarith)
    _ = (lamSq / (lamSq - 1)) * Real.exp (-t) := by ring
    _ ≤ (δ₃ / (δ₃ - 1)) * Real.exp (-t) :=
        mul_le_mul_of_nonneg_right (regionFour_ratio_le hδ₃ hlo) (Real.exp_pos _).le

/-- Region $\mathcal{R}_4$ ($1 < \delta_3 \le \lambda^2$):
$|\partial_t \mathcal{K}_0(t, \lambda^2)| \le \frac{2 \delta_3}{\delta_3 - 1} e^{-t}$. -/
theorem abs_derivKernelZero_regionFour_le {t lamSq δ₃ : ℝ} (ht : 0 ≤ t)
    (hδ₃ : 1 < δ₃) (hlo : δ₃ ≤ lamSq) :
    |derivKernelZero t lamSq| ≤ (2 * δ₃ / (δ₃ - 1)) * Real.exp (-t) := by
  have h1 : 0 < lamSq - 1 := by linarith
  have hrew : derivKernelZero t lamSq =
      lamSq * (Real.exp (-lamSq * t) - Real.exp (-t)) / (lamSq - 1) := by
    rw [derivKernelZero_of_ne_one t (by linarith)]
    have hne1 : lamSq - 1 ≠ 0 := by linarith
    have hne2 : 1 - lamSq ≠ 0 := by linarith
    field_simp [hne1, hne2]; ring
  rw [hrew, abs_div, abs_mul, abs_of_pos (by linarith : 0 < lamSq), abs_of_pos h1]
  have he : Real.exp (-lamSq * t) ≤ Real.exp (-t) := Real.exp_le_exp.mpr (by nlinarith)
  have hnum : |Real.exp (-lamSq * t) - Real.exp (-t)| ≤ 2 * Real.exp (-t) := by
    calc |Real.exp (-lamSq * t) - Real.exp (-t)|
        ≤ |Real.exp (-lamSq * t)| + |Real.exp (-t)| := abs_sub _ _
      _ = Real.exp (-lamSq * t) + Real.exp (-t) := by
          rw [abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
      _ ≤ 2 * Real.exp (-t) := by linarith
  calc lamSq * |Real.exp (-lamSq * t) - Real.exp (-t)| / (lamSq - 1)
      ≤ lamSq * (2 * Real.exp (-t)) / (lamSq - 1) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnum (by linarith)) h1.le
    _ = 2 * ((lamSq / (lamSq - 1)) * Real.exp (-t)) := by ring
    _ ≤ 2 * ((δ₃ / (δ₃ - 1)) * Real.exp (-t)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (regionFour_ratio_le hδ₃ hlo) (Real.exp_pos _).le)
          zero_le_two
    _ = (2 * δ₃ / (δ₃ - 1)) * Real.exp (-t) := by ring

/-- Region $\mathcal{R}_4$ ($1 < \delta_3 \le \lambda^2$):
$|\partial_t \mathcal{K}_1(t, \lambda^2)| \le \frac{1 + \delta_3}{\delta_3 - 1} e^{-t}$. -/
theorem abs_derivKernelOne_regionFour_le {t lamSq δ₃ : ℝ} (ht : 0 ≤ t)
    (hδ₃ : 1 < δ₃) (hlo : δ₃ ≤ lamSq) :
    |derivKernelOne t lamSq| ≤ ((1 + δ₃) / (δ₃ - 1)) * Real.exp (-t) := by
  have h1 : 0 < lamSq - 1 := by linarith
  rw [derivKernelOne_regionFour_eq t (by linarith), abs_div, abs_of_pos h1]
  have he : Real.exp (-lamSq * t) ≤ Real.exp (-t) := Real.exp_le_exp.mpr (by nlinarith)
  have hnum : |lamSq * Real.exp (-lamSq * t) - Real.exp (-t)| ≤ (lamSq + 1) * Real.exp (-t) := by
    calc |lamSq * Real.exp (-lamSq * t) - Real.exp (-t)|
        ≤ |lamSq * Real.exp (-lamSq * t)| + |Real.exp (-t)| := abs_sub _ _
      _ = lamSq * Real.exp (-lamSq * t) + Real.exp (-t) := by
          rw [abs_of_nonneg (mul_nonneg (by linarith) (Real.exp_pos _).le),
            abs_of_pos (Real.exp_pos _)]
      _ ≤ lamSq * Real.exp (-t) + Real.exp (-t) := by nlinarith
      _ = (lamSq + 1) * Real.exp (-t) := by ring
  have hratio : (lamSq + 1) / (lamSq - 1) ≤ (1 + δ₃) / (δ₃ - 1) := by
    rw [div_le_div_iff₀ h1 (by linarith)]; nlinarith
  calc |lamSq * Real.exp (-lamSq * t) - Real.exp (-t)| / (lamSq - 1)
      ≤ ((lamSq + 1) * Real.exp (-t)) / (lamSq - 1) := div_le_div_of_nonneg_right hnum h1.le
    _ = ((lamSq + 1) / (lamSq - 1)) * Real.exp (-t) := by ring
    _ ≤ ((1 + δ₃) / (δ₃ - 1)) * Real.exp (-t) :=
        mul_le_mul_of_nonneg_right hratio (Real.exp_pos _).le

/-- Region $\mathcal{R}_4$ ($1 < \delta_3 \le \lambda^2$):
$\sqrt{\lambda^2} |\partial_t \mathcal{K}_0(t, \lambda^2)| \le
\frac{2 \delta_3}{\delta_3 - 1} e^{-t} \sqrt{\lambda^2}$. -/
theorem sqrt_mul_abs_derivKernelZero_regionFour_le {t lamSq δ₃ : ℝ} (ht : 0 ≤ t)
    (hδ₃ : 1 < δ₃) (hlo : δ₃ ≤ lamSq) :
    Real.sqrt lamSq * |derivKernelZero t lamSq| ≤
      (2 * δ₃ / (δ₃ - 1)) * Real.exp (-t) * Real.sqrt lamSq := by
  calc Real.sqrt lamSq * |derivKernelZero t lamSq|
      ≤ Real.sqrt lamSq * ((2 * δ₃ / (δ₃ - 1)) * Real.exp (-t)) :=
        mul_le_mul_of_nonneg_left (abs_derivKernelZero_regionFour_le ht hδ₃ hlo)
          (Real.sqrt_nonneg _)
    _ = (2 * δ₃ / (δ₃ - 1)) * Real.exp (-t) * Real.sqrt lamSq := by ring

/-- Region $\mathcal{R}_4$ ($1 < \delta_3 \le \lambda^2$):
$\sqrt{\lambda^2} |\partial_t \mathcal{K}_1(t, \lambda^2)| \le
\frac{1 + \delta_3}{\delta_3 - 1} e^{-t} \sqrt{\lambda^2}$. -/
theorem sqrt_mul_abs_derivKernelOne_regionFour_le {t lamSq δ₃ : ℝ} (ht : 0 ≤ t)
    (hδ₃ : 1 < δ₃) (hlo : δ₃ ≤ lamSq) :
    Real.sqrt lamSq * |derivKernelOne t lamSq| ≤
      ((1 + δ₃) / (δ₃ - 1)) * Real.exp (-t) * Real.sqrt lamSq := by
  calc Real.sqrt lamSq * |derivKernelOne t lamSq|
      ≤ Real.sqrt lamSq * (((1 + δ₃) / (δ₃ - 1)) * Real.exp (-t)) :=
        mul_le_mul_of_nonneg_left (abs_derivKernelOne_regionFour_le ht hδ₃ hlo)
          (Real.sqrt_nonneg _)
    _ = ((1 + δ₃) / (δ₃ - 1)) * Real.exp (-t) * Real.sqrt lamSq := by ring

/-! ### Sharp Short-Time Smoothing Bound and Polynomial-Exponential Decay -/

private lemma exp_neg_le_two_mul_rpow {t : ℝ} (ht : 0 < t) :
    Real.exp (-t) ≤ 2 * (t ^ (-(1 / 2 : ℝ)) * (1 + t) ^ (-1 : ℝ)) := by
  have ht1 : 0 < 1 + t := by linarith
  have hsq : t ^ (1 / 2 : ℝ) ≤ 1 + t := by
    rw [← Real.sqrt_eq_rpow]; exact Real.sqrt_le_iff.mpr ⟨ht1.le, by nlinarith⟩
  have hpow : (1 + t) ^ (2 : ℕ) ≤ 2 * Real.exp t := by
    have h2 := Real.sum_le_exp_of_nonneg ht.le 3
    simp [Finset.sum_range_succ, Nat.factorial] at h2
    nlinarith
  have hprod_pos : 0 < t ^ (1 / 2 : ℝ) * (1 + t) :=
    mul_pos (Real.rpow_pos_of_pos ht _) ht1
  have hrpow : t ^ (-(1 / 2 : ℝ)) * (1 + t) ^ (-1 : ℝ) = (t ^ (1 / 2 : ℝ) * (1 + t))⁻¹ := by
    rw [Real.rpow_neg ht.le, Real.rpow_neg ht1.le, Real.rpow_one, mul_inv]
  rw [hrpow, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ hprod_pos,
    inv_mul_le_iff₀ (Real.exp_pos t)]
  nlinarith

private lemma one_add_mul_exp_neg_le_six_mul_rpow {t : ℝ} (ht : 0 < t) :
    (1 + t) * Real.exp (-t) ≤ 6 * (t ^ (-(1 / 2 : ℝ)) * (1 + t) ^ (-1 : ℝ)) := by
  have ht1 : 0 < 1 + t := by linarith
  have hsq : t ^ (1 / 2 : ℝ) ≤ 1 + t := by
    rw [← Real.sqrt_eq_rpow]; exact Real.sqrt_le_iff.mpr ⟨ht1.le, by nlinarith⟩
  have hpow : (1 + t) ^ (3 : ℕ) ≤ 6 * Real.exp t := by
    have h3 := Real.sum_le_exp_of_nonneg ht.le 4
    simp [Finset.sum_range_succ, Nat.factorial] at h3
    nlinarith [sq_nonneg t]
  have hprod_pos : 0 < t ^ (1 / 2 : ℝ) * (1 + t) :=
    mul_pos (Real.rpow_pos_of_pos ht _) ht1
  have hrpow : t ^ (-(1 / 2 : ℝ)) * (1 + t) ^ (-1 : ℝ) = (t ^ (1 / 2 : ℝ) * (1 + t))⁻¹ := by
    rw [Real.rpow_neg ht.le, Real.rpow_neg ht1.le, Real.rpow_one, mul_inv]
  rw [hrpow, Real.exp_neg, ← div_eq_mul_inv, ← div_eq_mul_inv,
    div_le_div_iff₀ (Real.exp_pos t) hprod_pos]
  calc (1 + t) * (t ^ (1 / 2 : ℝ) * (1 + t))
      ≤ (1 + t) * ((1 + t) * (1 + t)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsq ht1.le) ht1.le
    _ = (1 + t) ^ (3 : ℕ) := by ring
    _ ≤ 6 * Real.exp t := hpow

private lemma one_add_mul_exp_neg_half_le_rpow {t : ℝ} (ht : 0 < t) :
    (1 + t) * Real.exp (-(1 / 2 : ℝ) * t) ≤
      48 * (t ^ (-(1 / 2 : ℝ)) * (1 + t) ^ (-1 : ℝ)) := by
  have hu : 0 < t / 2 := by linarith
  have ht1 : 0 < 1 + t := by linarith
  have hu1 : 0 < 1 + t / 2 := by linarith
  have hmain := one_add_mul_exp_neg_le_six_mul_rpow hu
  have hsq : t ^ (1 / 2 : ℝ) ≤ 2 * (t / 2) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
    exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [Real.sq_sqrt hu.le]⟩
  have hrpow_t : t ^ (-(1 / 2 : ℝ)) * (1 + t) ^ (-1 : ℝ) = (t ^ (1 / 2 : ℝ) * (1 + t))⁻¹ := by
    rw [Real.rpow_neg ht.le, Real.rpow_neg ht1.le, Real.rpow_one, mul_inv]
  have hrpow_u : (t / 2) ^ (-(1 / 2 : ℝ)) * (1 + t / 2) ^ (-1 : ℝ) =
      ((t / 2) ^ (1 / 2 : ℝ) * (1 + t / 2))⁻¹ := by
    rw [Real.rpow_neg hu.le, Real.rpow_neg hu1.le, Real.rpow_one, mul_inv]
  rw [hrpow_u] at hmain
  have hinv : ((t / 2) ^ (1 / 2 : ℝ) * (1 + t / 2))⁻¹ ≤
      4 * (t ^ (1 / 2 : ℝ) * (1 + t))⁻¹ := by
    have hp1 : 0 < (t / 2) ^ (1 / 2 : ℝ) * (1 + t / 2) :=
      mul_pos (Real.rpow_pos_of_pos hu _) hu1
    have hp2 : 0 < t ^ (1 / 2 : ℝ) * (1 + t) := mul_pos (Real.rpow_pos_of_pos ht _) ht1
    rw [← one_div, ← div_eq_mul_inv, div_le_div_iff₀ hp1 hp2]
    nlinarith [Real.rpow_pos_of_pos hu (1 / 2 : ℝ)]
  rw [show -(1 / 2 : ℝ) * t = -(t / 2) by ring, hrpow_t]
  calc (1 + t) * Real.exp (-(t / 2))
      ≤ (2 * (1 + t / 2)) * Real.exp (-(t / 2)) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    _ = 2 * ((1 + t / 2) * Real.exp (-(t / 2))) := by ring
    _ ≤ 2 * (6 * ((t / 2) ^ (1 / 2 : ℝ) * (1 + t / 2))⁻¹) :=
        mul_le_mul_of_nonneg_left hmain zero_le_two
    _ ≤ 2 * (6 * (4 * (t ^ (1 / 2 : ℝ) * (1 + t))⁻¹)) := by gcongr
    _ = 48 * (t ^ (1 / 2 : ℝ) * (1 + t))⁻¹ := by ring

/-- Sharp integrable short-time smoothing bound
$\sqrt{\lambda^2} |\partial_t \mathcal{K}_1(t, \lambda^2)| \le 64 t^{-1/2} (1 + t)^{-1}$
valid for all $t > 0$ and all $\lambda^2 \ge 0$. -/
theorem sqrt_mul_abs_derivKernelOne_le {t lamSq : ℝ} (ht : 0 < t) (hlam : 0 ≤ lamSq) :
    Real.sqrt lamSq * |derivKernelOne t lamSq| ≤
      64 * (t ^ (-(1 / 2 : ℝ)) * (1 + t) ^ (-1 : ℝ)) := by
  have ht1 : 0 < 1 + t := by linarith
  have hbase : 0 ≤ t ^ (-(1 / 2 : ℝ)) * (1 + t) ^ (-1 : ℝ) :=
    mul_nonneg (Real.rpow_nonneg ht.le _) (Real.rpow_nonneg ht1.le _)
  have hrpow : t ^ (-(1 / 2 : ℝ)) * (1 + t) ^ (-1 : ℝ) = (t ^ (1 / 2 : ℝ) * (1 + t))⁻¹ := by
    rw [Real.rpow_neg ht.le, Real.rpow_neg ht1.le, Real.rpow_one, mul_inv]
  by_cases h1 : lamSq ≤ 1 / 2
  · rw [derivKernelOne_of_ne_one t (by linarith), abs_div,
      abs_of_pos (by linarith : 0 < 1 - lamSq)]
    have hnum : |Real.exp (-t) - lamSq * Real.exp (-lamSq * t)| ≤
        Real.exp (-t) + lamSq * Real.exp (-lamSq * t) := by
      calc |Real.exp (-t) - lamSq * Real.exp (-lamSq * t)|
          ≤ |Real.exp (-t)| + |lamSq * Real.exp (-lamSq * t)| := abs_sub _ _
        _ = Real.exp (-t) + lamSq * Real.exp (-lamSq * t) := by
            rw [abs_of_pos (Real.exp_pos _), abs_of_nonneg (mul_nonneg hlam (Real.exp_pos _).le)]
    have hdiv : |Real.exp (-t) - lamSq * Real.exp (-lamSq * t)| / (1 - lamSq) ≤
        2 * (Real.exp (-t) + lamSq * Real.exp (-lamSq * t)) := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith [abs_nonneg (Real.exp (-t) - lamSq * Real.exp (-lamSq * t))]
    have hterm1 : Real.sqrt lamSq * Real.exp (-t) ≤
        2 * (t ^ (-(1 / 2 : ℝ)) * (1 + t) ^ (-1 : ℝ)) := by
      calc Real.sqrt lamSq * Real.exp (-t) ≤ 1 * Real.exp (-t) :=
            mul_le_mul_of_nonneg_right
              (Real.sqrt_le_iff.mpr ⟨zero_le_one, by linarith⟩) (Real.exp_pos _).le
        _ = Real.exp (-t) := one_mul _
        _ ≤ 2 * (t ^ (-(1 / 2 : ℝ)) * (1 + t) ^ (-1 : ℝ)) := exp_neg_le_two_mul_rpow ht
    have hterm2 : Real.sqrt lamSq * (lamSq * Real.exp (-lamSq * t)) ≤
        8 * (t ^ (-(1 / 2 : ℝ)) * (1 + t) ^ (-1 : ℝ)) := by
      by_cases ht_le : t ≤ 1
      · have hs : t ^ (1 / 2 : ℝ) ≤ 1 := by
          rw [← Real.sqrt_eq_rpow]; exact Real.sqrt_le_iff.mpr ⟨zero_le_one, by linarith⟩
        have hrpow1 : 1 ≤ 2 * (t ^ (-(1 / 2 : ℝ)) * (1 + t) ^ (-1 : ℝ)) := by
          rw [hrpow, ← div_eq_mul_inv, le_div_iff₀ (mul_pos (Real.rpow_pos_of_pos ht _) ht1)]
          nlinarith
        calc Real.sqrt lamSq * (lamSq * Real.exp (-lamSq * t))
            ≤ 1 * (1 * 1) :=
              mul_le_mul (Real.sqrt_le_iff.mpr ⟨zero_le_one, by linarith⟩)
                (mul_le_mul (by linarith) (Real.exp_le_one_iff.mpr (by nlinarith))
                  (Real.exp_pos _).le zero_le_one)
                (mul_nonneg hlam (Real.exp_pos _).le) zero_le_one
          _ ≤ 8 * (t ^ (-(1 / 2 : ℝ)) * (1 + t) ^ (-1 : ℝ)) := by linarith
      · push Not at ht_le
        have hlt : 0 ≤ lamSq * t := mul_nonneg hlam ht.le
        have h32 : Real.sqrt (lamSq * t) * ((lamSq * t) * Real.exp (-(lamSq * t))) ≤ 4 := by
          have hsq2 : Real.sqrt (lamSq * t) = Real.sqrt 2 * Real.sqrt ((lamSq * t) / 2) := by
            rw [← Real.sqrt_mul zero_le_two]; congr 1; ring
          have hexp2 : Real.exp (-(lamSq * t)) =
              Real.exp (-((lamSq * t) / 2)) * Real.exp (-((lamSq * t) / 2)) := by
            rw [← Real.exp_add]; congr 1; ring
          calc Real.sqrt (lamSq * t) * ((lamSq * t) * Real.exp (-(lamSq * t)))
              = (Real.sqrt 2 * (Real.sqrt ((lamSq * t) / 2) * Real.exp (-((lamSq * t) / 2)))) *
                  (2 * (((lamSq * t) / 2) * Real.exp (-((lamSq * t) / 2)))) := by
                rw [hsq2, hexp2]; ring
            _ ≤ (2 * 1) * (2 * 1) :=
                mul_le_mul
                  (mul_le_mul (Real.sqrt_le_iff.mpr ⟨zero_le_two, by norm_num⟩)
                    (sqrt_mul_exp_neg_le_one (by linarith))
                    (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le) zero_le_two)
                  (mul_le_mul_of_nonneg_left (mul_exp_neg_le_one ((lamSq * t) / 2)) zero_le_two)
                  (mul_nonneg zero_le_two (mul_nonneg (by linarith) (Real.exp_pos _).le))
                  (by norm_num)
            _ = 4 := by norm_num
        rw [hrpow, ← div_eq_mul_inv, le_div_iff₀ (mul_pos (Real.rpow_pos_of_pos ht _) ht1),
          ← Real.sqrt_eq_rpow]
        calc Real.sqrt lamSq * (lamSq * Real.exp (-lamSq * t)) * (Real.sqrt t * (1 + t))
            = (Real.sqrt (lamSq * t) * ((lamSq * t) * Real.exp (-(lamSq * t)))) *
                ((1 + t) / t) := by
              rw [Real.sqrt_mul hlam t]; field_simp [ht.ne']
          _ ≤ 4 * 2 :=
              mul_le_mul h32 (by rw [div_le_iff₀ ht]; linarith)
                (div_nonneg ht1.le ht.le) (by norm_num)
          _ = 8 := by norm_num
    calc Real.sqrt lamSq * (|Real.exp (-t) - lamSq * Real.exp (-lamSq * t)| / (1 - lamSq))
        ≤ Real.sqrt lamSq * (2 * (Real.exp (-t) + lamSq * Real.exp (-lamSq * t))) :=
          mul_le_mul_of_nonneg_left hdiv (Real.sqrt_nonneg _)
      _ = 2 * (Real.sqrt lamSq * Real.exp (-t)) +
            2 * (Real.sqrt lamSq * (lamSq * Real.exp (-lamSq * t))) := by ring
      _ ≤ 2 * (2 * (t ^ (-(1 / 2 : ℝ)) * (1 + t) ^ (-1 : ℝ))) +
            2 * (8 * (t ^ (-(1 / 2 : ℝ)) * (1 + t) ^ (-1 : ℝ))) := by gcongr
      _ ≤ 64 * (t ^ (-(1 / 2 : ℝ)) * (1 + t) ^ (-1 : ℝ)) := by linarith
  · push Not at h1
    by_cases h2 : lamSq < 1
    · have hrew : derivKernelOne t lamSq = Real.exp (-lamSq * t) - kernelOne t lamSq := by
        rw [derivKernelOne_of_ne_one t h2.ne, kernelOne_of_ne_one t h2.ne]
        have hne : 1 - lamSq ≠ 0 := by linarith
        field_simp [hne]; ring
      obtain ⟨hk_lo, hk_hi⟩ := kernelOne_nonneg_and_le ht.le
      rw [min_eq_right h2.le] at hk_hi
      have he : Real.exp (-lamSq * t) ≤ Real.exp (-(1 / 2 : ℝ) * t) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have habs : |derivKernelOne t lamSq| ≤ (1 + t) * Real.exp (-(1 / 2 : ℝ) * t) := by
        rw [hrew]
        calc |Real.exp (-lamSq * t) - kernelOne t lamSq|
            ≤ |Real.exp (-lamSq * t)| + |kernelOne t lamSq| := abs_sub _ _
          _ = Real.exp (-lamSq * t) + kernelOne t lamSq := by
              rw [abs_of_pos (Real.exp_pos _), abs_of_nonneg hk_lo]
          _ ≤ Real.exp (-(1 / 2 : ℝ) * t) + t * Real.exp (-(1 / 2 : ℝ) * t) := by nlinarith
          _ = (1 + t) * Real.exp (-(1 / 2 : ℝ) * t) := by ring
      calc Real.sqrt lamSq * |derivKernelOne t lamSq|
          ≤ 1 * ((1 + t) * Real.exp (-(1 / 2 : ℝ) * t)) :=
            mul_le_mul (Real.sqrt_le_iff.mpr ⟨zero_le_one, by linarith⟩) habs
              (abs_nonneg _) zero_le_one
        _ = (1 + t) * Real.exp (-(1 / 2 : ℝ) * t) := one_mul _
        _ ≤ 48 * (t ^ (-(1 / 2 : ℝ)) * (1 + t) ^ (-1 : ℝ)) :=
            one_add_mul_exp_neg_half_le_rpow ht
        _ ≤ 64 * (t ^ (-(1 / 2 : ℝ)) * (1 + t) ^ (-1 : ℝ)) := by linarith
    · push Not at h2
      by_cases h3 : lamSq = 1
      · subst h3
        rw [Real.sqrt_one, one_mul]
        calc |derivKernelOne t 1| ≤ (1 + t) * Real.exp (-t) :=
              abs_derivKernelOne_regionThree_le ht.le
          _ ≤ 6 * (t ^ (-(1 / 2 : ℝ)) * (1 + t) ^ (-1 : ℝ)) :=
              one_add_mul_exp_neg_le_six_mul_rpow ht
          _ ≤ 64 * (t ^ (-(1 / 2 : ℝ)) * (1 + t) ^ (-1 : ℝ)) := by linarith
      · have hgt : 1 < lamSq := lt_of_le_of_ne h2 (Ne.symm h3)
        by_cases h4 : lamSq ≤ 2
        · have hrew : derivKernelOne t lamSq = Real.exp (-t) - lamSq * kernelOne t lamSq := by
            rw [derivKernelOne_of_ne_one t hgt.ne', kernelOne_of_ne_one t hgt.ne']
            have hne1 : lamSq - 1 ≠ 0 := by linarith
            have hne2 : 1 - lamSq ≠ 0 := by linarith
            field_simp [hne1, hne2]; ring
          obtain ⟨hk_lo, hk_hi⟩ := kernelOne_nonneg_and_le ht.le
          rw [min_eq_left hgt.le, neg_one_mul] at hk_hi
          have habs : |derivKernelOne t lamSq| ≤ 2 * ((1 + t) * Real.exp (-t)) := by
            rw [hrew]
            calc |Real.exp (-t) - lamSq * kernelOne t lamSq|
                ≤ |Real.exp (-t)| + |lamSq * kernelOne t lamSq| := abs_sub _ _
              _ = Real.exp (-t) + lamSq * kernelOne t lamSq := by
                  rw [abs_of_pos (Real.exp_pos _), abs_of_nonneg (mul_nonneg hlam hk_lo)]
              _ ≤ Real.exp (-t) + 2 * (t * Real.exp (-t)) := by gcongr
              _ ≤ 2 * ((1 + t) * Real.exp (-t)) := by nlinarith [Real.exp_pos (-t)]
          calc Real.sqrt lamSq * |derivKernelOne t lamSq|
              ≤ 2 * (2 * ((1 + t) * Real.exp (-t))) :=
                mul_le_mul (Real.sqrt_le_iff.mpr ⟨zero_le_two, by linarith⟩) habs
                  (abs_nonneg _) zero_le_two
            _ = 4 * ((1 + t) * Real.exp (-t)) := by ring
            _ ≤ 4 * (6 * (t ^ (-(1 / 2 : ℝ)) * (1 + t) ^ (-1 : ℝ))) :=
                mul_le_mul_of_nonneg_left (one_add_mul_exp_neg_le_six_mul_rpow ht) (by norm_num)
            _ ≤ 64 * (t ^ (-(1 / 2 : ℝ)) * (1 + t) ^ (-1 : ℝ)) := by linarith
        · push Not at h4
          have h1' : 0 < lamSq - 1 := by linarith
          have hrew : derivKernelOne t lamSq =
              (lamSq * Real.exp (-lamSq * t) - Real.exp (-t)) / (lamSq - 1) := by
            rw [derivKernelOne_of_ne_one t hgt.ne']
            have hne1 : lamSq - 1 ≠ 0 := by linarith
            have hne2 : 1 - lamSq ≠ 0 := by linarith
            field_simp [hne1, hne2]; ring
          rw [hrew, abs_div, abs_of_pos h1']
          have hnum : |lamSq * Real.exp (-lamSq * t) - Real.exp (-t)| ≤
              lamSq * Real.exp (-lamSq * t) + Real.exp (-t) := by
            calc |lamSq * Real.exp (-lamSq * t) - Real.exp (-t)|
                ≤ |lamSq * Real.exp (-lamSq * t)| + |Real.exp (-t)| := abs_sub _ _
              _ = lamSq * Real.exp (-lamSq * t) + Real.exp (-t) := by
                  rw [abs_of_nonneg (mul_nonneg hlam (Real.exp_pos _).le),
                    abs_of_pos (Real.exp_pos _)]
          have hratio1 : lamSq / (lamSq - 1) ≤ 2 := by rw [div_le_iff₀ h1']; linarith
          have hratio2 : Real.sqrt lamSq / (lamSq - 1) ≤ 2 := by
            have hsq_le : Real.sqrt lamSq ≤ lamSq := Real.sqrt_le_iff.mpr ⟨hlam, by nlinarith⟩
            rw [div_le_iff₀ h1']; linarith
          have hterm_hi : Real.sqrt lamSq * Real.exp (-lamSq * t) ≤
              2 * (t ^ (-(1 / 2 : ℝ)) * (1 + t) ^ (-1 : ℝ)) := by
            have hsq2 : Real.sqrt (lamSq * t) = Real.sqrt 2 * Real.sqrt ((lamSq * t) / 2) := by
              rw [← Real.sqrt_mul zero_le_two]; congr 1; ring
            have hexp2 : Real.exp (-lamSq * t) =
                Real.exp (-((lamSq * t) / 2)) * Real.exp (-((lamSq * t) / 2)) := by
              rw [← Real.exp_add]; congr 1; ring
            have hhalf1 : Real.sqrt (lamSq * t) * Real.exp (-((lamSq * t) / 2)) ≤ 2 := by
              rw [hsq2]
              calc Real.sqrt 2 * Real.sqrt ((lamSq * t) / 2) * Real.exp (-((lamSq * t) / 2))
                  = Real.sqrt 2 *
                      (Real.sqrt ((lamSq * t) / 2) * Real.exp (-((lamSq * t) / 2))) := by
                    ring
                _ ≤ 2 * 1 :=
                    mul_le_mul (Real.sqrt_le_iff.mpr ⟨zero_le_two, by norm_num⟩)
                      (sqrt_mul_exp_neg_le_one (by positivity))
                      (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le) zero_le_two
                _ = 2 := mul_one 2
            have hhalf2 : Real.exp (-((lamSq * t) / 2)) * (1 + t) ≤ 1 := by
              calc Real.exp (-((lamSq * t) / 2)) * (1 + t) ≤ Real.exp (-t) * (1 + t) :=
                    mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith)) ht1.le
                _ = (Real.exp t)⁻¹ * (1 + t) := by rw [Real.exp_neg]
                _ ≤ (1 + t)⁻¹ * (1 + t) :=
                    mul_le_mul_of_nonneg_right
                      (inv_anti₀ ht1 (by linarith [Real.add_one_le_exp t])) ht1.le
                _ = 1 := inv_mul_cancel₀ ht1.ne'
            rw [hrpow, ← div_eq_mul_inv, le_div_iff₀ (mul_pos (Real.rpow_pos_of_pos ht _) ht1),
              ← Real.sqrt_eq_rpow]
            calc Real.sqrt lamSq * Real.exp (-lamSq * t) * (Real.sqrt t * (1 + t))
                = (Real.sqrt (lamSq * t) * Real.exp (-((lamSq * t) / 2))) *
                    (Real.exp (-((lamSq * t) / 2)) * (1 + t)) := by
                  rw [Real.sqrt_mul hlam t, hexp2]; ring
              _ ≤ 2 * 1 :=
                  mul_le_mul hhalf1 hhalf2
                    (mul_nonneg (Real.exp_pos _).le ht1.le) zero_le_two
              _ = 2 := mul_one 2
          have hexp_b := exp_neg_le_two_mul_rpow ht
          calc Real.sqrt lamSq * (|lamSq * Real.exp (-lamSq * t) - Real.exp (-t)| / (lamSq - 1))
              ≤ Real.sqrt lamSq * ((lamSq * Real.exp (-lamSq * t) + Real.exp (-t)) / (lamSq - 1)) :=
                mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hnum h1'.le)
                  (Real.sqrt_nonneg _)
            _ = (lamSq / (lamSq - 1)) * (Real.sqrt lamSq * Real.exp (-lamSq * t)) +
                  (Real.sqrt lamSq / (lamSq - 1)) * Real.exp (-t) := by ring
            _ ≤ 2 * (2 * (t ^ (-(1 / 2 : ℝ)) * (1 + t) ^ (-1 : ℝ))) +
                  2 * (2 * (t ^ (-(1 / 2 : ℝ)) * (1 + t) ^ (-1 : ℝ))) := by gcongr
            _ ≤ 64 * (t ^ (-(1 / 2 : ℝ)) * (1 + t) ^ (-1 : ℝ)) := by linarith

/-- Existential form of the sharp integrable short-time smoothing bound
$\sqrt{\lambda^2} |\partial_t \mathcal{K}_1(t, \lambda^2)| \le C t^{-1/2} (1 + t)^{-1}$
valid for all $t > 0$ and all $\lambda^2 \ge 0$. -/
theorem exists_sqrt_mul_abs_derivKernelOne_le :
    ∃ C > 0, ∀ {t lamSq : ℝ}, 0 < t → 0 ≤ lamSq →
      Real.sqrt lamSq * |derivKernelOne t lamSq| ≤
        C * (t ^ (-(1 / 2 : ℝ)) * (1 + t) ^ (-1 : ℝ)) :=
  ⟨64, by norm_num, fun ht hlam => sqrt_mul_abs_derivKernelOne_le ht hlam⟩

/-- Polynomial-exponential decay bound: for any $\delta > 0$ and $k \in \mathbb{N}$, there exists
$C > 0$ such that $(1 + t)^k e^{-\delta t} \le C (1 + t)^{-3}$ for all $t \ge 0$. -/
theorem exists_one_add_pow_mul_exp_neg_le_rpow_neg_three {δ : ℝ} (hδ : 0 < δ) (k : ℕ) :
    ∃ C > 0, ∀ {t : ℝ}, 0 ≤ t → (1 + t) ^ k * Real.exp (-δ * t) ≤ C * (1 + t) ^ (-3 : ℝ) := by
  let m := k + 3
  let C : ℝ := 1 + ∑ j ∈ Finset.range (m + 1),
    (Nat.choose m j : ℝ) * (j.factorial : ℝ) / δ ^ j
  refine ⟨C, ?_, ?_⟩
  · have hsum_nonneg : 0 ≤ ∑ j ∈ Finset.range (m + 1),
        (Nat.choose m j : ℝ) * (j.factorial : ℝ) / δ ^ j :=
      Finset.sum_nonneg fun j _ => by positivity
    linarith
  · intro t ht
    have ht1 : 0 < 1 + t := by linarith
    have hm : (1 + t) ^ m * Real.exp (-δ * t) ≤ C := by
      have hexp_sum : (1 + t) ^ m = ∑ j ∈ Finset.range (m + 1), (Nat.choose m j : ℝ) * t ^ j := by
        rw [add_comm, add_pow]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [mul_comm]
      rw [hexp_sum, Finset.sum_mul]
      have hterm : ∀ j ∈ Finset.range (m + 1),
          (Nat.choose m j : ℝ) * t ^ j * Real.exp (-δ * t) ≤
            (Nat.choose m j : ℝ) * (j.factorial : ℝ) / δ ^ j := by
        intro j _
        have hfac := Real.sum_le_exp_of_nonneg (mul_nonneg hδ.le ht) (j + 1)
        have hpow_le : (δ * t) ^ j / (j.factorial : ℝ) ≤ Real.exp (δ * t) :=
          le_trans (Finset.single_le_sum
            (fun i _ => div_nonneg (pow_nonneg (mul_nonneg hδ.le ht) i) (Nat.cast_nonneg _))
            (Finset.mem_range.mpr (Nat.lt_succ_self j))) hfac
        have hfac_pos : (0 : ℝ) < (j.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos j)
        have hpow_le' : t ^ j * Real.exp (-δ * t) ≤ (j.factorial : ℝ) / δ ^ j := by
          have h1 : (δ * t) ^ j ≤ (j.factorial : ℝ) * Real.exp (δ * t) :=
            ((div_le_iff₀ hfac_pos).mp hpow_le).trans_eq (mul_comm _ _)
          have h2 : δ ^ j * (t ^ j * Real.exp (-δ * t)) ≤ (j.factorial : ℝ) := by
            calc δ ^ j * (t ^ j * Real.exp (-δ * t))
                = ((δ * t) ^ j) * Real.exp (-δ * t) := by rw [mul_pow]; ring
              _ ≤ ((j.factorial : ℝ) * Real.exp (δ * t)) * Real.exp (-δ * t) :=
                mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
              _ = (j.factorial : ℝ) * (Real.exp (δ * t) * Real.exp (-δ * t)) := by ring
              _ = (j.factorial : ℝ) := by rw [← Real.exp_add]; simp
          exact (le_div_iff₀' (pow_pos hδ j)).mpr h2
        calc (Nat.choose m j : ℝ) * t ^ j * Real.exp (-δ * t)
            = (Nat.choose m j : ℝ) * (t ^ j * Real.exp (-δ * t)) := by ring
          _ ≤ (Nat.choose m j : ℝ) * ((j.factorial : ℝ) / δ ^ j) :=
            mul_le_mul_of_nonneg_left hpow_le' (Nat.cast_nonneg _)
          _ = (Nat.choose m j : ℝ) * (j.factorial : ℝ) / δ ^ j := by ring
      have hsum_le := Finset.sum_le_sum hterm
      linarith
    have hrpow : (1 + t) ^ (-3 : ℝ) = ((1 + t) ^ (3 : ℕ))⁻¹ := by
      have h3 : (-3 : ℝ) = -((3 : ℕ) : ℝ) := by norm_num
      rw [h3, Real.rpow_neg ht1.le, Real.rpow_natCast]
    rw [hrpow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos ht1 3)]
    calc (1 + t) ^ k * Real.exp (-δ * t) * (1 + t) ^ (3 : ℕ)
        = (1 + t) ^ (k + 3) * Real.exp (-δ * t) := by rw [pow_add]; ring
      _ ≤ C := hm

end

end Papers.arxiv_2207_06645
