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

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Formalization of the 1D Heat Equation and Heat Operator

Section 4 (`main.tex:157-250`) of Deniz, Rashid, Hasan, and Tahar,
*On the Formalization of the Heat Conduction Problem in HOL* (`arXiv:2208.06642`).

This module defines the one-dimensional heat operator (`heatOperator`, Definition 7, `d7`) and the
one-dimensional heat equation (`HeatEquation`, Definition 6, `d6`), and proves linearity
(`heatOperator_add`, Theorem 2, `THM:linearity`) and scalar multiplication
(`heatOperator_const_mul`, Theorem 3, `THM:scalar`) of the heat operator.
-/

public section

namespace Papers.arxiv_2208_06642

/-- Definition 7 (`d7`, `main.tex:206-211`): the one-dimensional heat operator
`(∂u/∂t)(x, t) - c * (∂²u/∂x²)(x, t)` for thermal diffusivity `c`. -/
noncomputable def heatOperator (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) (c : ℝ) : ℝ :=
  iteratedDeriv 1 (fun t ↦ u (p.1, t)) p.2 - c * iteratedDeriv 2 (fun x ↦ u (x, p.2)) p.1

/-- Definition 6 (`d6`, `main.tex:200-203`): the one-dimensional homogeneous heat equation
`heatOperator u p c = 0`. -/
def HeatEquation (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) (c : ℝ) : Prop :=
  heatOperator u p c = 0

/-- Evaluation formula for `heatOperator` in terms of `deriv` and `iteratedDeriv 2`. -/
theorem heatOperator_eq (u : ℝ × ℝ → ℝ) (x t c : ℝ) :
    heatOperator u (x, t) c =
      deriv (fun τ ↦ u (x, τ)) t - c * iteratedDeriv 2 (fun y ↦ u (y, t)) x := by
  simp only [heatOperator, iteratedDeriv_one]

/-- Characterization of `HeatEquation` as vanishing of `heatOperator`. -/
theorem heatEquation_iff (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) (c : ℝ) :
    HeatEquation u p c ↔ heatOperator u p c = 0 :=
  Iff.rfl

/-- Theorem 2 (`THM:linearity`, `main.tex:215-232`): additivity of the heat operator.

Strictly generalizes the source statement by requiring differentiability of the time slices and
first spatial derivatives only at the evaluation point `(x, t)` (while keeping global spatial
differentiability of `u (·, t)` and `v (·, t)` as in `[A3]`–`[A4]`). -/
theorem heatOperator_add (u v : ℝ × ℝ → ℝ) (x t c : ℝ)
    (hu_t : DifferentiableAt ℝ (fun τ ↦ u (x, τ)) t)
    (hv_t : DifferentiableAt ℝ (fun τ ↦ v (x, τ)) t)
    (hu_x : Differentiable ℝ (fun y ↦ u (y, t)))
    (hv_x : Differentiable ℝ (fun y ↦ v (y, t)))
    (hu_xx : DifferentiableAt ℝ (deriv fun y ↦ u (y, t)) x)
    (hv_xx : DifferentiableAt ℝ (deriv fun y ↦ v (y, t)) x) :
    heatOperator (fun p ↦ u p + v p) (x, t) c =
      heatOperator u (x, t) c + heatOperator v (x, t) c := by
  have htime :
      deriv (fun τ ↦ u (x, τ) + v (x, τ)) t =
        deriv (fun τ ↦ u (x, τ)) t + deriv (fun τ ↦ v (x, τ)) t :=
    deriv_add hu_t hv_t
  have hfirst :
      (deriv fun y ↦ u (y, t) + v (y, t)) =
        fun y ↦ deriv (fun z ↦ u (z, t)) y + deriv (fun z ↦ v (z, t)) y := by
    ext y
    exact deriv_add (hu_x y) (hv_x y)
  have hsecond :
      iteratedDeriv 2 (fun y ↦ u (y, t) + v (y, t)) x =
        iteratedDeriv 2 (fun y ↦ u (y, t)) x + iteratedDeriv 2 (fun y ↦ v (y, t)) x := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one,
      iteratedDeriv_succ, iteratedDeriv_one, hfirst]
    exact deriv_add hu_xx hv_xx
  rw [heatOperator_eq, heatOperator_eq, heatOperator_eq, htime, hsecond]
  ring

/-- Theorem 3 (`THM:scalar`, `main.tex:235-248`): homogeneity (scalar multiplication) of the heat
operator.

In Mathlib, scalar multiplication commutes unconditionally with `deriv` and `iteratedDeriv` over
the field `ℝ`, strictly generalizing the source theorem without differentiability hypotheses. -/
theorem heatOperator_const_mul (u : ℝ × ℝ → ℝ) (x t a c : ℝ) :
    heatOperator (fun p ↦ a * u p) (x, t) c = a * heatOperator u (x, t) c := by
  rw [heatOperator_eq, heatOperator_eq]
  rw [deriv_const_mul_field, iteratedDeriv_const_mul_field]
  ring

/-- Superposition of two solutions of the heat equation under the differentiability hypotheses of
`heatOperator_add`. -/
theorem heatEquation_linear_comb (u v : ℝ × ℝ → ℝ) (x t a b c : ℝ)
    (hu_t : DifferentiableAt ℝ (fun τ ↦ u (x, τ)) t)
    (hv_t : DifferentiableAt ℝ (fun τ ↦ v (x, τ)) t)
    (hu_x : Differentiable ℝ (fun y ↦ u (y, t)))
    (hv_x : Differentiable ℝ (fun y ↦ v (y, t)))
    (hu_xx : DifferentiableAt ℝ (deriv fun y ↦ u (y, t)) x)
    (hv_xx : DifferentiableAt ℝ (deriv fun y ↦ v (y, t)) x)
    (hu_eq : HeatEquation u (x, t) c)
    (hv_eq : HeatEquation v (x, t) c) :
    HeatEquation (fun p ↦ a * u p + b * v p) (x, t) c := by
  rw [heatEquation_iff] at hu_eq hv_eq ⊢
  have hau_xx : DifferentiableAt ℝ (deriv fun y ↦ a * u (y, t)) x := by
    have heq : (deriv fun y ↦ a * u (y, t)) = fun y ↦ a * deriv (fun z ↦ u (z, t)) y := by
      ext y
      exact deriv_const_mul_field a
    rw [heq]
    exact hu_xx.const_mul a
  have hbv_xx : DifferentiableAt ℝ (deriv fun y ↦ b * v (y, t)) x := by
    have heq : (deriv fun y ↦ b * v (y, t)) = fun y ↦ b * deriv (fun z ↦ v (z, t)) y := by
      ext y
      exact deriv_const_mul_field b
    rw [heq]
    exact hv_xx.const_mul b
  rw [heatOperator_add (fun p ↦ a * u p) (fun p ↦ b * v p) x t c
    (hu_t.const_mul a) (hv_t.const_mul b) (hu_x.const_mul a) (hv_x.const_mul b) hau_xx hbv_xx,
    heatOperator_const_mul, heatOperator_const_mul, hu_eq, hv_eq]
  ring

end Papers.arxiv_2208_06642

end
