module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elif Deniz, Adnan Rashid, Osman Hasan,
   Sofiène Tahar, "On the Formalization of the Heat Conduction Problem in HOL",
   arXiv:2208.06642, https://arxiv.org/abs/2208.06642. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2208_06642.HeatEquation

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Separation of Variables for the 1D Heat Equation

First part of Section 5 (`main.tex:251-405`) of Deniz, Rashid, Hasan, and Tahar,
*On the Formalization of the Heat Conduction Problem in HOL* (`arXiv:2208.06642`).

This module defines separable functions (`separable`, Definition 8), the spatial and temporal ODEs
arising from separation of variables (`FirstEquation`, `SecondEquation`, Definitions 9–10), and
their general solutions (`firstEquationSol`, `secondEquationSol`, Definitions 11–12). It proves
Theorems 4–9 (`THM:equivalence`, `THM:eqv_right`, `THM:sol_diff1`, `THM:sol_diff2`, `THM:arb_a`,
`THM:arb_b`), a compiling witness for the literal argument-order typo in the printed display of
Theorem 9 (`main.tex:396`), and the resulting Fourier eigenmode PDE and boundary-condition results.
-/

public section

namespace Papers.arxiv_2208_06642

/-- Definition 8 (`main.tex:260-262`): separable product `X x * W t` of a spatial factor `X` and a
temporal factor `W` (omitting the unused dummy parameter `u` present in the paper's HOL Light
display). -/
def separable (X W : ℝ → ℝ) (x t : ℝ) : ℝ :=
  X x * W t

/-- Unfolding lemma for `separable`. -/
theorem separable_eq (X W : ℝ → ℝ) (x t : ℝ) : separable X W x t = X x * W t := by
  rw [separable]

/-- Theorem 4 (`THM:equivalence` / `t4`, `main.tex:274-287`): equivalence of the time partial
derivative of a separable function with `deriv W t * X x`.

In Mathlib, scalar multiplication commutes unconditionally with `deriv` over `ℝ`, strictly
generalizing the source statement without differentiability assumptions on `X` or `W`. -/
theorem deriv_separable_time (X W : ℝ → ℝ) (x t : ℝ) :
    deriv (fun τ ↦ separable X W x τ) t = deriv W t * X x := by
  simp only [separable_eq, deriv_const_mul_field]
  ring

/-- Theorem 5 (`THM:eqv_right` / `t5`, `main.tex:289-303`): equivalence of the second spatial
partial derivative of a separable function with `W t * iteratedDeriv 2 X x`.

Strictly generalizes the source statement without differentiability assumptions on `X` or `W`. -/
theorem iteratedDeriv_two_separable_space (X W : ℝ → ℝ) (x t : ℝ) :
    iteratedDeriv 2 (fun y ↦ separable X W y t) x = W t * iteratedDeriv 2 X x := by
  have hfn : (fun y ↦ separable X W y t) = fun y ↦ W t * X y := by
    ext y
    simp only [separable_eq, mul_comm]
  rw [hfn, iteratedDeriv_const_mul_field]

/-- Definition 9 (`d9`, `main.tex:336-342`): the spatial ordinary differential equation
`X''(x) + b^2 * X(x) = 0` (Equation (9)). -/
def FirstEquation (X : ℝ → ℝ) (x b : ℝ) : Prop :=
  iteratedDeriv 2 X x + b ^ 2 * X x = 0

/-- Characterization of `FirstEquation`. -/
theorem firstEquation_iff (X : ℝ → ℝ) (x b : ℝ) :
    FirstEquation X x b ↔ iteratedDeriv 2 X x + b ^ 2 * X x = 0 :=
  Iff.rfl

/-- Definition 10 (`d10`, `main.tex:343-348`): the temporal ordinary differential equation
`W'(t) + c * b^2 * W(t) = 0` (Equation (10)). -/
def SecondEquation (W : ℝ → ℝ) (t b c : ℝ) : Prop :=
  deriv W t + c * b ^ 2 * W t = 0

/-- Characterization of `SecondEquation`. -/
theorem secondEquation_iff (W : ℝ → ℝ) (t b c : ℝ) :
    SecondEquation W t b c ↔ deriv W t + c * b ^ 2 * W t = 0 :=
  Iff.rfl

/-- Definition 11 (`d11`, `main.tex:350-354`): general solution
`A * cos (b * x) + B * sin (b * x)` of the spatial ODE (Equation (11)). -/
noncomputable def firstEquationSol (A B x b : ℝ) : ℝ :=
  A * Real.cos (b * x) + B * Real.sin (b * x)

/-- Formula for `firstEquationSol`. -/
theorem firstEquationSol_eq (A B x b : ℝ) :
    firstEquationSol A B x b = A * Real.cos (b * x) + B * Real.sin (b * x) := by
  rw [firstEquationSol]

/-- Definition 12 (`d12`, `main.tex:356-360`): general solution `C * exp (-c * b^2 * t)` of the
temporal ODE (Equation (12)). -/
noncomputable def secondEquationSol (C c b t : ℝ) : ℝ :=
  C * Real.exp (-c * b ^ 2 * t)

/-- Formula for `secondEquationSol`. -/
theorem secondEquationSol_eq (C c b t : ℝ) :
    secondEquationSol C c b t = C * Real.exp (-c * b ^ 2 * t) := by
  rw [secondEquationSol]

/-- First derivative of `firstEquationSol A B · b`. -/
theorem hasDerivAt_firstEquationSol (A B x b : ℝ) :
    HasDerivAt (fun y ↦ firstEquationSol A B y b)
      (-A * b * Real.sin (b * x) + B * b * Real.cos (b * x)) x := by
  have hmul : HasDerivAt (fun y ↦ b * y) b x := by
    simpa only [mul_one] using (hasDerivAt_id' x).const_mul b
  have hcos : HasDerivAt (fun y ↦ A * Real.cos (b * y)) (A * (-Real.sin (b * x) * b)) x :=
    (hmul.cos).const_mul A
  have hsin : HasDerivAt (fun y ↦ B * Real.sin (b * y)) (B * (Real.cos (b * x) * b)) x :=
    (hmul.sin).const_mul B
  have hsum : HasDerivAt (fun y ↦ A * Real.cos (b * y) + B * Real.sin (b * y))
      (A * (-Real.sin (b * x) * b) + B * (Real.cos (b * x) * b)) x := hcos.add hsin
  have hfn : (fun y ↦ firstEquationSol A B y b) =
      fun y ↦ A * Real.cos (b * y) + B * Real.sin (b * y) := by
    ext y
    exact firstEquationSol_eq A B y b
  rw [hfn]
  convert hsum using 1
  ring

/-- Theorem 6 (`THM:sol_diff1` / `t6`, `main.tex:363-369`): `firstEquationSol A B · b` satisfies
the spatial ODE `FirstEquation` everywhere. -/
theorem firstEquation_firstEquationSol (A B x b : ℝ) :
    FirstEquation (fun y ↦ firstEquationSol A B y b) x b := by
  rw [firstEquation_iff, iteratedDeriv_succ, iteratedDeriv_one]
  have hfirst :
      (deriv fun y ↦ firstEquationSol A B y b) =
        fun y ↦ -A * b * Real.sin (b * y) + B * b * Real.cos (b * y) := by
    ext y
    exact (hasDerivAt_firstEquationSol A B y b).deriv
  rw [hfirst]
  have hmul : HasDerivAt (fun y ↦ b * y) b x := by
    simpa only [mul_one] using (hasDerivAt_id' x).const_mul b
  have h1 :
      HasDerivAt (fun y ↦ -A * b * Real.sin (b * y)) (-A * b * (Real.cos (b * x) * b)) x :=
    (hmul.sin).const_mul (-A * b)
  have h2 :
      HasDerivAt (fun y ↦ B * b * Real.cos (b * y)) (B * b * (-Real.sin (b * x) * b)) x :=
    (hmul.cos).const_mul (B * b)
  have hsum : HasDerivAt (fun y ↦ -A * b * Real.sin (b * y) + B * b * Real.cos (b * y))
      (-A * b * (Real.cos (b * x) * b) + B * b * (-Real.sin (b * x) * b)) x := h1.add h2
  rw [hsum.deriv, firstEquationSol_eq]
  ring

/-- First derivative of `secondEquationSol C c b ·`. -/
theorem hasDerivAt_secondEquationSol (C c b t : ℝ) :
    HasDerivAt (fun τ ↦ secondEquationSol C c b τ)
      (C * (-c * b ^ 2) * Real.exp (-c * b ^ 2 * t)) t := by
  have hmul : HasDerivAt (fun τ ↦ -c * b ^ 2 * τ) (-c * b ^ 2) t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul (-c * b ^ 2)
  have hexp :
      HasDerivAt (fun τ ↦ C * Real.exp (-c * b ^ 2 * τ))
        (C * (Real.exp (-c * b ^ 2 * t) * (-c * b ^ 2))) t :=
    (hmul.exp).const_mul C
  have hfn : (fun τ ↦ secondEquationSol C c b τ) = fun τ ↦ C * Real.exp (-c * b ^ 2 * τ) := by
    ext τ
    exact secondEquationSol_eq C c b τ
  rw [hfn]
  convert hexp using 1
  ring

/-- Theorem 7 (`THM:sol_diff2` / `t7`, `main.tex:372-378`): `secondEquationSol C c b ·` satisfies
the temporal ODE `SecondEquation` everywhere. -/
theorem secondEquation_secondEquationSol (C c b t : ℝ) :
    SecondEquation (fun τ ↦ secondEquationSol C c b τ) t b c := by
  rw [secondEquation_iff, (hasDerivAt_secondEquationSol C c b t).deriv, secondEquationSol_eq]
  ring

/-- A separable product `X(x) * W(t)` built from solutions of Equations (9) and (10) solves the
one-dimensional heat equation (Equation (1)). -/
theorem heatEquation_separable_of_first_second (X W : ℝ → ℝ) (x t b c : ℝ)
    (hX : FirstEquation X x b) (hW : SecondEquation W t b c) :
    HeatEquation (fun p ↦ separable X W p.1 p.2) (x, t) c := by
  rw [heatEquation_iff, heatOperator_eq, deriv_separable_time,
    iteratedDeriv_two_separable_space]
  rw [firstEquation_iff] at hX
  rw [secondEquation_iff] at hW
  have h1 : deriv W t = -(c * b ^ 2 * W t) := eq_neg_of_add_eq_zero_left hW
  have h2 : iteratedDeriv 2 X x = -(b ^ 2 * X x) := eq_neg_of_add_eq_zero_left hX
  rw [h1, h2]
  ring

/-- Theorem 8 (`THM:arb_a` / `t8`, `main.tex:382-389`): applying the left boundary condition
`X(0) = 0` forces `A = 0`. -/
theorem arb_const_a (A B x b : ℝ) (hx : x = 0) (hsol : firstEquationSol A B x b = 0) :
    A = 0 := by
  subst hx
  simpa [firstEquationSol_eq] using hsol

/-- Theorem 9 (`THM:arb_b` / `t9`, `main.tex:391-398`, intended argument order `firstEquationSol A B
x b`): when `x = L` and `A = 0`, `firstEquationSol A B x b` reduces to `B * sin (b * L)`.

Strictly generalizes the corrected statement of Theorem 9 by not requiring `firstEquationSol A B x b
= 0`. See `arb_const_b` for the resulting boundary equation `B * sin (b * L) = 0` stated in the
surrounding prose (`main.tex:381`), and `arb_const_b_literal_arg_order_counterexample` for the
swapped-argument typo in `main.tex:396`. -/
theorem firstEquationSol_at_right_endpoint (A B x b L : ℝ) (hx : x = L) (hA : A = 0) :
    firstEquationSol A B x b = B * Real.sin (b * L) := by
  subst hx
  subst hA
  simp [firstEquationSol_eq]

/-- Boundary-condition consequence of Theorem 9 (`main.tex:381, 391-398`): combining `x = L`,
`A = 0`, and `firstEquationSol A B x b = 0` yields `B * sin (b * L) = 0`. -/
theorem arb_const_b (A B x b L : ℝ)
    (hx : x = L) (hA : A = 0) (hsol : firstEquationSol A B x b = 0) :
    B * Real.sin (b * L) = 0 := by
  rw [← firstEquationSol_at_right_endpoint A B x b L hx hA, hsol]

/-- Counterexample witness to the literal argument-order typo `first_equation_sol x b A B` in the
printed display of Theorem 9 (`main.tex:396` of `arXiv:2208.06642`): at `A = 0`, `B = 1`,
`x = L = π`, `b = 1`, all three hypotheses hold while `firstEquationSol x b A B = π ≠ 0`. -/
theorem arb_const_b_literal_arg_order_counterexample :
    ∃ A B x b L : ℝ,
      x = L ∧ A = 0 ∧ firstEquationSol A B x b = 0 ∧
        firstEquationSol x b A B ≠ B * Real.sin (b * L) := by
  refine ⟨0, 1, Real.pi, 1, Real.pi, rfl, rfl, ?_, ?_⟩
  · simp [firstEquationSol_eq]
  · simp [firstEquationSol_eq, Real.pi_ne_zero]

/-- Each Fourier sine eigenmode `u_w(x, t) = B * exp (-c * (w * π / L)^2 * t) * sin (w * π * x /
L)` (Equation (13), `main.tex:402`) satisfies the one-dimensional heat equation everywhere. -/
theorem heatEquation_eigenmode (B c L x t : ℝ) (w : ℕ) :
    HeatEquation
      (fun p ↦ B * Real.exp (-c * ((w : ℝ) * Real.pi / L) ^ 2 * p.2) *
        Real.sin ((w : ℝ) * Real.pi * p.1 / L))
      (x, t) c := by
  let b : ℝ := (w : ℝ) * Real.pi / L
  have hEq :
      (fun p : ℝ × ℝ ↦ B * Real.exp (-c * b ^ 2 * p.2) * Real.sin ((w : ℝ) * Real.pi * p.1 / L)) =
        fun p ↦ separable (fun y ↦ firstEquationSol 0 1 y b)
          (fun τ ↦ secondEquationSol B c b τ) p.1 p.2 := by
    ext ⟨y, τ⟩
    simp only [separable_eq, firstEquationSol_eq, secondEquationSol_eq, b]
    have harg : (w : ℝ) * Real.pi / L * y = (w : ℝ) * Real.pi * y / L := by ring
    rw [harg]
    ring
  rw [hEq]
  exact heatEquation_separable_of_first_second _ _ x t b c
    (firstEquation_firstEquationSol 0 1 x b)
    (secondEquation_secondEquationSol B c b t)

/-- Each separable Fourier sine eigenmode vanishes at the left boundary `x = 0` (Equation (3)). -/
theorem eigenmode_left_boundary (B c L t : ℝ) (w : ℕ) :
    separable (fun y ↦ firstEquationSol 0 1 y ((w : ℝ) * Real.pi / L))
      (fun τ ↦ secondEquationSol B c ((w : ℝ) * Real.pi / L) τ) 0 t = 0 := by
  simp [separable_eq, firstEquationSol_eq]

/-- Each separable Fourier sine eigenmode vanishes at the right boundary `x = L` for `L ≠ 0`
(Equation (4)). -/
theorem eigenmode_right_boundary (B c L t : ℝ) (w : ℕ) (hL : L ≠ 0) :
    separable (fun y ↦ firstEquationSol 0 1 y ((w : ℝ) * Real.pi / L))
      (fun τ ↦ secondEquationSol B c ((w : ℝ) * Real.pi / L) τ) L t = 0 := by
  have harg : (w : ℝ) * Real.pi / L * L = (w : ℝ) * Real.pi := by
    field_simp [hL]
  simp [separable_eq, firstEquationSol_eq, harg, Real.sin_nat_mul_pi]

end Papers.arxiv_2208_06642

end
