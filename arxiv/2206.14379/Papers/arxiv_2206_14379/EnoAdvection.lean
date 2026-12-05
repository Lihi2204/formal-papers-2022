module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas J. Derr, Chris H. Rycroft, "A
   projection method for porous media flow", arXiv:2206.14379 (v1),
   https://arxiv.org/abs/2206.14379. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Second-Order ENO Advection Stencils and Operators

This module formalizes the one-dimensional and multi-dimensional second-order essentially
non-oscillatory (ENO2) finite difference advection operators from Section 3.2 of Nicholas J. Derr
and Chris H. Rycroft, "A projection method for porous media flow" (`arXiv:2206.14379v1`), proved
under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2206.14379».eno2SmoothnessBackward`,
  `Papers.«arxiv-2206.14379».eno2SmoothnessCenter`,
  `Papers.«arxiv-2206.14379».eno2SmoothnessForward`: backward, centered, and forward second-order
  smoothness indicators (`s_b`, `s_c`, `s_f`).
- `Papers.«arxiv-2206.14379».eno2DerivBackward`,
  `Papers.«arxiv-2206.14379».eno2DerivCenter`,
  `Papers.«arxiv-2206.14379».eno2DerivForward`: backward, centered, and forward three-point first
  derivative stencils (`f_b`, `f_c`, `f_f`).
- `Papers.«arxiv-2206.14379».eno2Deriv1D`: one-dimensional ENO2 derivative operator `E[S; v, h]`.
- `Papers.«arxiv-2206.14379».eno2AdvectScalar2D`,
  `Papers.«arxiv-2206.14379».eno2AdvectVec2D`,
  `Papers.«arxiv-2206.14379».eno2AdvectScalar3D`,
  `Papers.«arxiv-2206.14379».eno2AdvectVec3D`: two- and three-dimensional periodic scalar and
  vector ENO2 advective derivative operators.
- `Papers.«arxiv-2206.14379».eno2Deriv1D_quadratic`,
  `Papers.«arxiv-2206.14379».eno2AdvectScalar2D_quadratic`,
  `Papers.«arxiv-2206.14379».eno2AdvectVec2D_quadratic`: exactness of the 1D and 2D ENO2
  operators on general quadratic polynomials.
- `Papers.«arxiv-2206.14379».eno2Deriv1D_eq_backward`,
  `Papers.«arxiv-2206.14379».eno2Deriv1D_eq_forward`: shock/kink upwind stencil selection theorems.
- `Papers.«arxiv-2206.14379».eno2Deriv1D_add_const`,
  `Papers.«arxiv-2206.14379».eno2Deriv1D_smul`,
  `Papers.«arxiv-2206.14379».eno2Deriv1D_reflect`: shift invariance, scalar homogeneity, and
  spatial reflection anti-symmetry.

## Source correspondence

- Section 3.2 (`main_arxiv.tex:331`), Eq. (23): `eno2SmoothnessBackward`,
  `eno2SmoothnessCenter`, `eno2SmoothnessForward`.
- Section 3.2 (`main_arxiv.tex:337`), Eq. (24): `eno2DerivBackward`, `eno2DerivCenter`,
  `eno2DerivForward`.
- Section 3.2 (`main_arxiv.tex:342`), Eq. (25): `eno2Deriv1D`.
- Section 3.2 (`main_arxiv.tex:348-358`), Eqs. (26)-(28) and 3D generalization:
  `eno2AdvectScalar2D`, `eno2AdvectVec2D`, `eno2AdvectScalar3D`, `eno2AdvectVec3D`.
-/

@[expose] public section

namespace Papers.arxiv_2206_14379

/-! ### 1D ENO2 Smoothness Indicators and Derivative Stencils -/

/-- Backward second-order ENO2 smoothness indicator `s_b = |\psi_{-2} - 2\psi_{-1} + \psi_0|`. -/
def eno2SmoothnessBackward (ψm2 ψm1 ψ0 : ℝ) : ℝ :=
  |ψm2 - 2 * ψm1 + ψ0|

/-- Centered second-order ENO2 smoothness indicator `s_c = |\psi_{-1} - 2\psi_0 + \psi_1|`. -/
def eno2SmoothnessCenter (ψm1 ψ0 ψp1 : ℝ) : ℝ :=
  |ψm1 - 2 * ψ0 + ψp1|

/-- Forward second-order ENO2 smoothness indicator `s_f = |\psi_0 - 2\psi_1 + \psi_2|`. -/
def eno2SmoothnessForward (ψ0 ψp1 ψp2 : ℝ) : ℝ :=
  |ψ0 - 2 * ψp1 + ψp2|

@[simp]
theorem eno2SmoothnessBackward_def (ψm2 ψm1 ψ0 : ℝ) :
    eno2SmoothnessBackward ψm2 ψm1 ψ0 = |ψm2 - 2 * ψm1 + ψ0| := rfl

@[simp]
theorem eno2SmoothnessCenter_def (ψm1 ψ0 ψp1 : ℝ) :
    eno2SmoothnessCenter ψm1 ψ0 ψp1 = |ψm1 - 2 * ψ0 + ψp1| := rfl

@[simp]
theorem eno2SmoothnessForward_def (ψ0 ψp1 ψp2 : ℝ) :
    eno2SmoothnessForward ψ0 ψp1 ψp2 = |ψ0 - 2 * ψp1 + ψp2| := rfl

/-- Nonnegativity of `eno2SmoothnessBackward`. -/
theorem eno2SmoothnessBackward_nonneg (ψm2 ψm1 ψ0 : ℝ) :
    0 ≤ eno2SmoothnessBackward ψm2 ψm1 ψ0 :=
  abs_nonneg _

/-- Nonnegativity of `eno2SmoothnessCenter`. -/
theorem eno2SmoothnessCenter_nonneg (ψm1 ψ0 ψp1 : ℝ) :
    0 ≤ eno2SmoothnessCenter ψm1 ψ0 ψp1 :=
  abs_nonneg _

/-- Nonnegativity of `eno2SmoothnessForward`. -/
theorem eno2SmoothnessForward_nonneg (ψ0 ψp1 ψp2 : ℝ) :
    0 ≤ eno2SmoothnessForward ψ0 ψp1 ψp2 :=
  abs_nonneg _

/-- Backward three-point second-order derivative stencil `f_b`. -/
noncomputable def eno2DerivBackward (ψm2 ψm1 ψ0 h : ℝ) : ℝ :=
  (ψm2 - 4 * ψm1 + 3 * ψ0) / (2 * h)

/-- Centered three-point second-order derivative stencil `f_c`. -/
noncomputable def eno2DerivCenter (ψm1 ψp1 h : ℝ) : ℝ :=
  (ψp1 - ψm1) / (2 * h)

/-- Forward three-point second-order derivative stencil `f_f`. -/
noncomputable def eno2DerivForward (ψ0 ψp1 ψp2 h : ℝ) : ℝ :=
  (-3 * ψ0 + 4 * ψp1 - ψp2) / (2 * h)

@[simp]
theorem eno2DerivBackward_def (ψm2 ψm1 ψ0 h : ℝ) :
    eno2DerivBackward ψm2 ψm1 ψ0 h = (ψm2 - 4 * ψm1 + 3 * ψ0) / (2 * h) := rfl

@[simp]
theorem eno2DerivCenter_def (ψm1 ψp1 h : ℝ) :
    eno2DerivCenter ψm1 ψp1 h = (ψp1 - ψm1) / (2 * h) := rfl

@[simp]
theorem eno2DerivForward_def (ψ0 ψp1 ψp2 h : ℝ) :
    eno2DerivForward ψ0 ψp1 ψp2 h = (-3 * ψ0 + 4 * ψp1 - ψp2) / (2 * h) := rfl

/-- One-dimensional ENO2 first-derivative operator `E[S; v, h]` on a five-point stencil
`(\psi_{-2}, \psi_{-1}, \psi_0, \psi_1, \psi_2)` with velocity `v` and grid spacing `h`. -/
noncomputable def eno2Deriv1D (ψm2 ψm1 ψ0 ψp1 ψp2 v h : ℝ) : ℝ := by
  classical
  exact
    if v > 0 ∧ eno2SmoothnessBackward ψm2 ψm1 ψ0 < eno2SmoothnessCenter ψm1 ψ0 ψp1 then
      eno2DerivBackward ψm2 ψm1 ψ0 h
    else if v < 0 ∧ eno2SmoothnessForward ψ0 ψp1 ψp2 < eno2SmoothnessCenter ψm1 ψ0 ψp1 then
      eno2DerivForward ψ0 ψp1 ψp2 h
    else
      eno2DerivCenter ψm1 ψp1 h

/-! ### Stencil Selection and Shock-Avoidance Properties -/

/-- When `v > 0` and the backward smoothness indicator is strictly smaller than the centered one,
`eno2Deriv1D` selects the backward upwind stencil `eno2DerivBackward`. -/
theorem eno2Deriv1D_eq_backward {ψm2 ψm1 ψ0 ψp1 ψp2 v h : ℝ}
    (hv : 0 < v)
    (hs : eno2SmoothnessBackward ψm2 ψm1 ψ0 < eno2SmoothnessCenter ψm1 ψ0 ψp1) :
    eno2Deriv1D ψm2 ψm1 ψ0 ψp1 ψp2 v h = eno2DerivBackward ψm2 ψm1 ψ0 h := by
  classical
  dsimp only [eno2Deriv1D]
  exact ite_eq_left_iff.mpr fun hNot ↦ False.elim (hNot ⟨hv, hs⟩)

/-- In particular, when `v > 0`, the backward stencil is linear (`s_b = 0`), and the centered
stencil crosses a kink or jump (`s_c > 0`), `eno2Deriv1D` selects `eno2DerivBackward`. -/
theorem eno2Deriv1D_eq_backward_of_zero {ψm2 ψm1 ψ0 ψp1 ψp2 v h : ℝ}
    (hv : 0 < v) (hsb : eno2SmoothnessBackward ψm2 ψm1 ψ0 = 0)
    (hsc : 0 < eno2SmoothnessCenter ψm1 ψ0 ψp1) :
    eno2Deriv1D ψm2 ψm1 ψ0 ψp1 ψp2 v h = eno2DerivBackward ψm2 ψm1 ψ0 h :=
  eno2Deriv1D_eq_backward hv (hsb ▸ hsc)

/-- When `v < 0` and the forward smoothness indicator is strictly smaller than the centered one,
`eno2Deriv1D` selects the forward upwind stencil `eno2DerivForward`. -/
theorem eno2Deriv1D_eq_forward {ψm2 ψm1 ψ0 ψp1 ψp2 v h : ℝ}
    (hv : v < 0)
    (hs : eno2SmoothnessForward ψ0 ψp1 ψp2 < eno2SmoothnessCenter ψm1 ψ0 ψp1) :
    eno2Deriv1D ψm2 ψm1 ψ0 ψp1 ψp2 v h = eno2DerivForward ψ0 ψp1 ψp2 h := by
  classical
  dsimp only [eno2Deriv1D]
  split_ifs with h1 h2
  · exact False.elim (lt_asymm hv h1.1)
  · rfl
  · exact False.elim (h2 ⟨hv, hs⟩)

/-- In particular, when `v < 0`, the forward stencil is linear (`s_f = 0`), and the centered
stencil crosses a kink or jump (`s_c > 0`), `eno2Deriv1D` selects `eno2DerivForward`. -/
theorem eno2Deriv1D_eq_forward_of_zero {ψm2 ψm1 ψ0 ψp1 ψp2 v h : ℝ}
    (hv : v < 0) (hsf : eno2SmoothnessForward ψ0 ψp1 ψp2 = 0)
    (hsc : 0 < eno2SmoothnessCenter ψm1 ψ0 ψp1) :
    eno2Deriv1D ψm2 ψm1 ψ0 ψp1 ψp2 v h = eno2DerivForward ψ0 ψp1 ψp2 h :=
  eno2Deriv1D_eq_forward hv (hsf ▸ hsc)

/-- When `v = 0`, `eno2Deriv1D` falls back to the centered stencil `eno2DerivCenter`. -/
theorem eno2Deriv1D_eq_center_of_vel_zero (ψm2 ψm1 ψ0 ψp1 ψp2 h : ℝ) :
    eno2Deriv1D ψm2 ψm1 ψ0 ψp1 ψp2 0 h = eno2DerivCenter ψm1 ψp1 h := by
  classical
  dsimp only [eno2Deriv1D]
  split_ifs with h1 h2
  · exact False.elim (lt_irrefl 0 h1.1)
  · exact False.elim (lt_irrefl 0 h2.1)
  · rfl

/-- When neither upwind stencil has strictly smaller smoothness indicator than the centered
stencil, `eno2Deriv1D` selects `eno2DerivCenter`. -/
theorem eno2Deriv1D_eq_center_of_smooth_le {ψm2 ψm1 ψ0 ψp1 ψp2 v h : ℝ}
    (hsb : eno2SmoothnessCenter ψm1 ψ0 ψp1 ≤ eno2SmoothnessBackward ψm2 ψm1 ψ0)
    (hsf : eno2SmoothnessCenter ψm1 ψ0 ψp1 ≤ eno2SmoothnessForward ψ0 ψp1 ψp2) :
    eno2Deriv1D ψm2 ψm1 ψ0 ψp1 ψp2 v h = eno2DerivCenter ψm1 ψp1 h := by
  classical
  dsimp only [eno2Deriv1D]
  split_ifs with h1 h2
  · exact False.elim (not_lt.mpr hsb h1.2)
  · exact False.elim (not_lt.mpr hsf h2.2)
  · rfl

/-! ### Exactness on Quadratic Polynomials -/

/-- Backward smoothness indicator on a quadratic polynomial `a_0 + a_1 x + a_2 x^2`. -/
theorem eno2SmoothnessBackward_quadratic (a0 a1 a2 x0 h : ℝ) :
    let q : ℝ → ℝ := fun x ↦ a0 + a1 * x + a2 * x ^ 2
    eno2SmoothnessBackward (q (x0 - 2 * h)) (q (x0 - h)) (q x0) = 2 * |a2| * h ^ 2 := by
  dsimp only [eno2SmoothnessBackward]
  have hId : (a0 + a1 * (x0 - 2 * h) + a2 * (x0 - 2 * h) ^ 2) -
      2 * (a0 + a1 * (x0 - h) + a2 * (x0 - h) ^ 2) + (a0 + a1 * x0 + a2 * x0 ^ 2) =
      a2 * (2 * h ^ 2) := by ring
  have hNonneg : 0 ≤ 2 * h ^ 2 := mul_nonneg zero_le_two (sq_nonneg h)
  rw [hId, abs_mul, abs_of_nonneg hNonneg]
  ring

/-- Centered smoothness indicator on a quadratic polynomial `a_0 + a_1 x + a_2 x^2`. -/
theorem eno2SmoothnessCenter_quadratic (a0 a1 a2 x0 h : ℝ) :
    let q : ℝ → ℝ := fun x ↦ a0 + a1 * x + a2 * x ^ 2
    eno2SmoothnessCenter (q (x0 - h)) (q x0) (q (x0 + h)) = 2 * |a2| * h ^ 2 := by
  dsimp only [eno2SmoothnessCenter]
  have hId : (a0 + a1 * (x0 - h) + a2 * (x0 - h) ^ 2) -
      2 * (a0 + a1 * x0 + a2 * x0 ^ 2) + (a0 + a1 * (x0 + h) + a2 * (x0 + h) ^ 2) =
      a2 * (2 * h ^ 2) := by ring
  have hNonneg : 0 ≤ 2 * h ^ 2 := mul_nonneg zero_le_two (sq_nonneg h)
  rw [hId, abs_mul, abs_of_nonneg hNonneg]
  ring

/-- Forward smoothness indicator on a quadratic polynomial `a_0 + a_1 x + a_2 x^2`. -/
theorem eno2SmoothnessForward_quadratic (a0 a1 a2 x0 h : ℝ) :
    let q : ℝ → ℝ := fun x ↦ a0 + a1 * x + a2 * x ^ 2
    eno2SmoothnessForward (q x0) (q (x0 + h)) (q (x0 + 2 * h)) = 2 * |a2| * h ^ 2 := by
  dsimp only [eno2SmoothnessForward]
  have hId : (a0 + a1 * x0 + a2 * x0 ^ 2) -
      2 * (a0 + a1 * (x0 + h) + a2 * (x0 + h) ^ 2) +
      (a0 + a1 * (x0 + 2 * h) + a2 * (x0 + 2 * h) ^ 2) =
      a2 * (2 * h ^ 2) := by ring
  have hNonneg : 0 ≤ 2 * h ^ 2 := mul_nonneg zero_le_two (sq_nonneg h)
  rw [hId, abs_mul, abs_of_nonneg hNonneg]
  ring

/-- On any quadratic polynomial, all three ENO2 smoothness indicators are equal. -/
theorem eno2Smoothness_eq_on_quadratic (a0 a1 a2 x0 h : ℝ) :
    let q : ℝ → ℝ := fun x ↦ a0 + a1 * x + a2 * x ^ 2
    eno2SmoothnessBackward (q (x0 - 2 * h)) (q (x0 - h)) (q x0) =
      eno2SmoothnessCenter (q (x0 - h)) (q x0) (q (x0 + h)) ∧
    eno2SmoothnessForward (q x0) (q (x0 + h)) (q (x0 + 2 * h)) =
      eno2SmoothnessCenter (q (x0 - h)) (q x0) (q (x0 + h)) := by
  dsimp only
  rw [eno2SmoothnessBackward_quadratic, eno2SmoothnessCenter_quadratic,
    eno2SmoothnessForward_quadratic]
  exact ⟨rfl, rfl⟩

/-- Exactness of `eno2DerivBackward` on every quadratic polynomial for `h ≠ 0`. -/
theorem eno2DerivBackward_quadratic (a0 a1 a2 x0 : ℝ) {h : ℝ} (hh : h ≠ 0) :
    let q : ℝ → ℝ := fun x ↦ a0 + a1 * x + a2 * x ^ 2
    eno2DerivBackward (q (x0 - 2 * h)) (q (x0 - h)) (q x0) h = a1 + 2 * a2 * x0 := by
  dsimp only [eno2DerivBackward]
  have hNum : (a0 + a1 * (x0 - 2 * h) + a2 * (x0 - 2 * h) ^ 2) -
      4 * (a0 + a1 * (x0 - h) + a2 * (x0 - h) ^ 2) + 3 * (a0 + a1 * x0 + a2 * x0 ^ 2) =
      (a1 + 2 * a2 * x0) * (2 * h) := by ring
  rw [hNum, mul_div_cancel_right₀ _ (mul_ne_zero two_ne_zero hh)]

/-- Exactness of `eno2DerivCenter` on every quadratic polynomial for `h ≠ 0`. -/
theorem eno2DerivCenter_quadratic (a0 a1 a2 x0 : ℝ) {h : ℝ} (hh : h ≠ 0) :
    let q : ℝ → ℝ := fun x ↦ a0 + a1 * x + a2 * x ^ 2
    eno2DerivCenter (q (x0 - h)) (q (x0 + h)) h = a1 + 2 * a2 * x0 := by
  dsimp only [eno2DerivCenter]
  have hNum : (a0 + a1 * (x0 + h) + a2 * (x0 + h) ^ 2) -
      (a0 + a1 * (x0 - h) + a2 * (x0 - h) ^ 2) =
      (a1 + 2 * a2 * x0) * (2 * h) := by ring
  rw [hNum, mul_div_cancel_right₀ _ (mul_ne_zero two_ne_zero hh)]

/-- Exactness of `eno2DerivForward` on every quadratic polynomial for `h ≠ 0`. -/
theorem eno2DerivForward_quadratic (a0 a1 a2 x0 : ℝ) {h : ℝ} (hh : h ≠ 0) :
    let q : ℝ → ℝ := fun x ↦ a0 + a1 * x + a2 * x ^ 2
    eno2DerivForward (q x0) (q (x0 + h)) (q (x0 + 2 * h)) h = a1 + 2 * a2 * x0 := by
  dsimp only [eno2DerivForward]
  have hNum : -3 * (a0 + a1 * x0 + a2 * x0 ^ 2) +
      4 * (a0 + a1 * (x0 + h) + a2 * (x0 + h) ^ 2) -
      (a0 + a1 * (x0 + 2 * h) + a2 * (x0 + 2 * h) ^ 2) =
      (a1 + 2 * a2 * x0) * (2 * h) := by ring
  rw [hNum, mul_div_cancel_right₀ _ (mul_ne_zero two_ne_zero hh)]

/-- Exactness of `eno2Deriv1D` on every quadratic polynomial `a_0 + a_1 x + a_2 x^2` for `h ≠ 0`
and arbitrary velocity `v`, recovering the exact first derivative `a_1 + 2 a_2 x_0`. -/
theorem eno2Deriv1D_quadratic (a0 a1 a2 x0 v : ℝ) {h : ℝ} (hh : h ≠ 0) :
    let q : ℝ → ℝ := fun x ↦ a0 + a1 * x + a2 * x ^ 2
    eno2Deriv1D (q (x0 - 2 * h)) (q (x0 - h)) (q x0) (q (x0 + h)) (q (x0 + 2 * h)) v h =
      a1 + 2 * a2 * x0 := by
  classical
  dsimp only [eno2Deriv1D]
  split_ifs
  · exact eno2DerivBackward_quadratic a0 a1 a2 x0 hh
  · exact eno2DerivForward_quadratic a0 a1 a2 x0 hh
  · exact eno2DerivCenter_quadratic a0 a1 a2 x0 hh

/-! ### Symmetries and Invariances of `eno2Deriv1D` -/

/-- Adding a constant `c` to every stencil value leaves `eno2Deriv1D` unchanged. -/
theorem eno2Deriv1D_add_const (ψm2 ψm1 ψ0 ψp1 ψp2 c v h : ℝ) :
    eno2Deriv1D (ψm2 + c) (ψm1 + c) (ψ0 + c) (ψp1 + c) (ψp2 + c) v h =
      eno2Deriv1D ψm2 ψm1 ψ0 ψp1 ψp2 v h := by
  classical
  have hsb : eno2SmoothnessBackward (ψm2 + c) (ψm1 + c) (ψ0 + c) =
      eno2SmoothnessBackward ψm2 ψm1 ψ0 := by
    dsimp only [eno2SmoothnessBackward]; congr 1; ring
  have hsc : eno2SmoothnessCenter (ψm1 + c) (ψ0 + c) (ψp1 + c) =
      eno2SmoothnessCenter ψm1 ψ0 ψp1 := by
    dsimp only [eno2SmoothnessCenter]; congr 1; ring
  have hsf : eno2SmoothnessForward (ψ0 + c) (ψp1 + c) (ψp2 + c) =
      eno2SmoothnessForward ψ0 ψp1 ψp2 := by
    dsimp only [eno2SmoothnessForward]; congr 1; ring
  dsimp only [eno2Deriv1D]
  simp only [hsb, hsc, hsf]
  split_ifs
  · dsimp only [eno2DerivBackward]; congr 1; ring
  · dsimp only [eno2DerivForward]; congr 1; ring
  · dsimp only [eno2DerivCenter]; congr 1; ring

/-- `eno2Deriv1D` vanishes on the zero stencil. -/
theorem eno2Deriv1D_zero (v h : ℝ) :
    eno2Deriv1D 0 0 0 0 0 v h = 0 := by
  classical
  dsimp only [eno2Deriv1D, eno2DerivBackward, eno2DerivForward, eno2DerivCenter]
  split_ifs <;> ring

/-- Scalar homogeneity of `eno2Deriv1D` in the field values. -/
theorem eno2Deriv1D_smul (c ψm2 ψm1 ψ0 ψp1 ψp2 v h : ℝ) :
    eno2Deriv1D (c * ψm2) (c * ψm1) (c * ψ0) (c * ψp1) (c * ψp2) v h =
      c * eno2Deriv1D ψm2 ψm1 ψ0 ψp1 ψp2 v h := by
  by_cases hc : c = 0
  · subst hc
    simp [eno2Deriv1D_zero]
  · classical
    have hcPos : 0 < |c| := abs_pos.mpr hc
    have hsb : eno2SmoothnessBackward (c * ψm2) (c * ψm1) (c * ψ0) =
        |c| * eno2SmoothnessBackward ψm2 ψm1 ψ0 := by
      dsimp only [eno2SmoothnessBackward]
      have hId : c * ψm2 - 2 * (c * ψm1) + c * ψ0 = c * (ψm2 - 2 * ψm1 + ψ0) := by ring
      rw [hId, abs_mul]
    have hsc : eno2SmoothnessCenter (c * ψm1) (c * ψ0) (c * ψp1) =
        |c| * eno2SmoothnessCenter ψm1 ψ0 ψp1 := by
      dsimp only [eno2SmoothnessCenter]
      have hId : c * ψm1 - 2 * (c * ψ0) + c * ψp1 = c * (ψm1 - 2 * ψ0 + ψp1) := by ring
      rw [hId, abs_mul]
    have hsf : eno2SmoothnessForward (c * ψ0) (c * ψp1) (c * ψp2) =
        |c| * eno2SmoothnessForward ψ0 ψp1 ψp2 := by
      dsimp only [eno2SmoothnessForward]
      have hId : c * ψ0 - 2 * (c * ψp1) + c * ψp2 = c * (ψ0 - 2 * ψp1 + ψp2) := by ring
      rw [hId, abs_mul]
    dsimp only [eno2Deriv1D]
    simp only [hsb, hsc, hsf, mul_lt_mul_iff_right₀ hcPos]
    split_ifs
    · dsimp only [eno2DerivBackward]; ring
    · dsimp only [eno2DerivForward]; ring
    · dsimp only [eno2DerivCenter]; ring

/-- Spatial reflection anti-symmetry of `eno2Deriv1D`: reversing the five stencil nodes and
negating the velocity `v` negates the computed derivative. -/
theorem eno2Deriv1D_reflect (ψm2 ψm1 ψ0 ψp1 ψp2 v h : ℝ) :
    eno2Deriv1D ψp2 ψp1 ψ0 ψm1 ψm2 (-v) h =
      -eno2Deriv1D ψm2 ψm1 ψ0 ψp1 ψp2 v h := by
  classical
  have hsb : eno2SmoothnessBackward ψp2 ψp1 ψ0 = eno2SmoothnessForward ψ0 ψp1 ψp2 := by
    dsimp only [eno2SmoothnessBackward, eno2SmoothnessForward]
    congr 1; ring
  have hsc : eno2SmoothnessCenter ψp1 ψ0 ψm1 = eno2SmoothnessCenter ψm1 ψ0 ψp1 := by
    dsimp only [eno2SmoothnessCenter]
    congr 1; ring
  have hsf : eno2SmoothnessForward ψ0 ψm1 ψm2 = eno2SmoothnessBackward ψm2 ψm1 ψ0 := by
    dsimp only [eno2SmoothnessForward, eno2SmoothnessBackward]
    congr 1; ring
  dsimp only [eno2Deriv1D]
  simp only [hsb, hsc, hsf]
  rcases lt_trichotomy v 0 with hv | rfl | hv
  · have hv1 : ¬ (-v < 0) := by linarith
    have hv2 : ¬ (v > 0) := by linarith
    have hv3 : -v > 0 := by linarith
    simp only [hv1, hv2, hv3, hv, true_and, false_and, ↓reduceIte]
    split_ifs <;> simp only [eno2DerivForward, eno2DerivBackward, eno2DerivCenter] <;> ring
  · simp [eno2DerivCenter]; ring
  · have hv1 : ¬ (-v > 0) := by linarith
    have hv2 : ¬ (v < 0) := by linarith
    have hv3 : -v < 0 := by linarith
    simp only [hv1, hv2, hv3, hv, true_and, false_and, ↓reduceIte]
    split_ifs <;> simp only [eno2DerivForward, eno2DerivBackward, eno2DerivCenter] <;> ring

/-! ### Periodic 2D and 3D ENO2 Advective Operators -/

/-- Periodic grid index shift `(i + k) mod m` on `Fin m`. -/
def periodicIndex {m : ℕ} (i : Fin m) (k : ℤ) : Fin m :=
  ⟨((i.val : ℤ) + k).natMod m, Int.natMod_lt (Nat.ne_of_gt i.pos)⟩

@[simp]
theorem periodicIndex_zero {m : ℕ} (i : Fin m) :
    periodicIndex i 0 = i := by
  ext
  have hi : (i.val : ℤ) % (m : ℤ) = (i.val : ℤ) :=
    Int.emod_eq_of_lt (Nat.cast_nonneg _) (by exact_mod_cast i.isLt)
  simp [periodicIndex, Int.natMod, hi]

/-- On interior grid cells where `0 ≤ i + k < m`, `periodicIndex i k` has real coordinate
`(i : ℝ) + (k : ℝ)`. -/
theorem periodicIndex_cast_val {m : ℕ} (i : Fin m) (k : ℤ)
    (hlo : 0 ≤ (i.val : ℤ) + k) (hhi : (i.val : ℤ) + k < m) :
    ((periodicIndex i k).val : ℝ) = (i.val : ℝ) + (k : ℝ) := by
  have hNat : ((i.val : ℤ) + k).natMod m = ((i.val : ℤ) + k).toNat := by
    rw [Int.natMod, Int.emod_eq_of_lt hlo hhi]
  have hVal : (periodicIndex i k).val = ((i.val : ℤ) + k).toNat := hNat
  have hInt : (((periodicIndex i k).val : ℕ) : ℤ) = (i.val : ℤ) + k := by
    rw [hVal, Int.toNat_of_nonneg hlo]
  exact_mod_cast hInt

/-- Two-dimensional periodic scalar ENO2 advective operator `(v · ∇ ψ)_{i,j}` (Eq. 27). -/
noncomputable def eno2AdvectScalar2D {m n : ℕ}
    (v : Fin m × Fin n → EuclideanSpace ℝ (Fin 2))
    (ψ : Fin m × Fin n → ℝ) (dx dy : ℝ) (ij : Fin m × Fin n) : ℝ :=
  let i := ij.1
  let j := ij.2
  let vx := v (i, j) 0
  let vy := v (i, j) 1
  vx * eno2Deriv1D
      (ψ (periodicIndex i (-2), j)) (ψ (periodicIndex i (-1), j)) (ψ (i, j))
      (ψ (periodicIndex i 1, j)) (ψ (periodicIndex i 2, j)) vx dx +
    vy * eno2Deriv1D
      (ψ (i, periodicIndex j (-2))) (ψ (i, periodicIndex j (-1))) (ψ (i, j))
      (ψ (i, periodicIndex j 1)) (ψ (i, periodicIndex j 2)) vy dy

/-- Two-dimensional periodic vector ENO2 advective operator `(v · ∇ ψ)_{i,j}` (Eq. 28),
applying `eno2AdvectScalar2D` independently to each velocity-aligned scalar component. -/
noncomputable def eno2AdvectVec2D {m n : ℕ}
    (v : Fin m × Fin n → EuclideanSpace ℝ (Fin 2))
    (ψ : Fin m × Fin n → EuclideanSpace ℝ (Fin 2)) (dx dy : ℝ)
    (ij : Fin m × Fin n) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun c : Fin 2 ↦ eno2AdvectScalar2D v (fun p ↦ ψ p c) dx dy ij

@[simp]
theorem eno2AdvectVec2D_apply {m n : ℕ}
    (v : Fin m × Fin n → EuclideanSpace ℝ (Fin 2))
    (ψ : Fin m × Fin n → EuclideanSpace ℝ (Fin 2)) (dx dy : ℝ)
    (ij : Fin m × Fin n) (c : Fin 2) :
    eno2AdvectVec2D v ψ dx dy ij c = eno2AdvectScalar2D v (fun p ↦ ψ p c) dx dy ij := rfl

/-- Three-dimensional periodic scalar ENO2 advective operator `(v · ∇ ψ)_{i,j,k}`. -/
noncomputable def eno2AdvectScalar3D {m n l : ℕ}
    (v : Fin m × Fin n × Fin l → EuclideanSpace ℝ (Fin 3))
    (ψ : Fin m × Fin n × Fin l → ℝ) (dx dy dz : ℝ) (ijk : Fin m × Fin n × Fin l) : ℝ :=
  let i := ijk.1
  let j := ijk.2.1
  let k := ijk.2.2
  let vx := v (i, j, k) 0
  let vy := v (i, j, k) 1
  let vz := v (i, j, k) 2
  vx * eno2Deriv1D
      (ψ (periodicIndex i (-2), j, k)) (ψ (periodicIndex i (-1), j, k)) (ψ (i, j, k))
      (ψ (periodicIndex i 1, j, k)) (ψ (periodicIndex i 2, j, k)) vx dx +
    vy * eno2Deriv1D
      (ψ (i, periodicIndex j (-2), k)) (ψ (i, periodicIndex j (-1), k)) (ψ (i, j, k))
      (ψ (i, periodicIndex j 1, k)) (ψ (i, periodicIndex j 2, k)) vy dy +
    vz * eno2Deriv1D
      (ψ (i, j, periodicIndex k (-2))) (ψ (i, j, periodicIndex k (-1))) (ψ (i, j, k))
      (ψ (i, j, periodicIndex k 1)) (ψ (i, j, periodicIndex k 2)) vz dz

/-- Three-dimensional periodic vector ENO2 advective operator `(v · ∇ ψ)_{i,j,k}`,
applying `eno2AdvectScalar3D` independently to each component. -/
noncomputable def eno2AdvectVec3D {m n l : ℕ}
    (v : Fin m × Fin n × Fin l → EuclideanSpace ℝ (Fin 3))
    (ψ : Fin m × Fin n × Fin l → EuclideanSpace ℝ (Fin 3)) (dx dy dz : ℝ)
    (ijk : Fin m × Fin n × Fin l) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun c : Fin 3 ↦ eno2AdvectScalar3D v (fun p ↦ ψ p c) dx dy dz ijk

@[simp]
theorem eno2AdvectVec3D_apply {m n l : ℕ}
    (v : Fin m × Fin n × Fin l → EuclideanSpace ℝ (Fin 3))
    (ψ : Fin m × Fin n × Fin l → EuclideanSpace ℝ (Fin 3)) (dx dy dz : ℝ)
    (ijk : Fin m × Fin n × Fin l) (c : Fin 3) :
    eno2AdvectVec3D v ψ dx dy dz ijk c =
      eno2AdvectScalar3D v (fun p ↦ ψ p c) dx dy dz ijk := rfl

/-- `eno2AdvectScalar2D` vanishes identically on constant scalar fields. -/
theorem eno2AdvectScalar2D_const {m n : ℕ}
    (v : Fin m × Fin n → EuclideanSpace ℝ (Fin 2)) (c dx dy : ℝ)
    (ij : Fin m × Fin n) :
    eno2AdvectScalar2D v (fun _ ↦ c) dx dy ij = 0 := by
  have h0 : eno2Deriv1D c c c c c (v ij 0) dx = 0 := by
    have h := eno2Deriv1D_add_const 0 0 0 0 0 c (v ij 0) dx
    simpa [eno2Deriv1D_zero] using h
  have h1 : eno2Deriv1D c c c c c (v ij 1) dy = 0 := by
    have h := eno2Deriv1D_add_const 0 0 0 0 0 c (v ij 1) dy
    simpa [eno2Deriv1D_zero] using h
  dsimp only [eno2AdvectScalar2D]
  rw [h0, h1]
  ring

/-! ### 2D Quadratic Polynomial Exactness -/

/-- Exactness of `eno2AdvectScalar2D` at any interior cell `(i, j)` (`2 ≤ i < m - 2`,
`2 ≤ j < n - 2`) when `ψ` samples a general 2D quadratic polynomial
`Q(x, y) = c_{00} + c_{10} x + c_{01} y + c_{20} x^2 + c_{11} x y + c_{02} y^2` at cell centers
`(x_0 + i Δx, y_0 + j Δy)`. -/
theorem eno2AdvectScalar2D_quadratic {m n : ℕ}
    (v : Fin m × Fin n → EuclideanSpace ℝ (Fin 2))
    (c00 c10 c01 c20 c11 c02 x0 y0 : ℝ) {dx dy : ℝ} (hdx : dx ≠ 0) (hdy : dy ≠ 0)
    (ij : Fin m × Fin n)
    (hiLo : 2 ≤ ij.1.val) (hiHi : ij.1.val + 2 < m)
    (hjLo : 2 ≤ ij.2.val) (hjHi : ij.2.val + 2 < n) :
    let q : ℝ → ℝ → ℝ := fun x y ↦
      c00 + c10 * x + c01 * y + c20 * x ^ 2 + c11 * x * y + c02 * y ^ 2
    let ψ : Fin m × Fin n → ℝ := fun p ↦
      q (x0 + (p.1.val : ℝ) * dx) (y0 + (p.2.val : ℝ) * dy)
    let xi := x0 + (ij.1.val : ℝ) * dx
    let yj := y0 + (ij.2.val : ℝ) * dy
    eno2AdvectScalar2D v ψ dx dy ij =
      v ij 0 * (c10 + 2 * c20 * xi + c11 * yj) +
        v ij 1 * (c01 + c11 * xi + 2 * c02 * yj) := by
  dsimp only
  set i := ij.1
  set j := ij.2
  set xi := x0 + (i.val : ℝ) * dx
  set yj := y0 + (j.val : ℝ) * dy
  have hxCoord : ∀ k : ℤ, -2 ≤ k → k ≤ 2 →
      x0 + ((periodicIndex i k).val : ℝ) * dx = xi + (k : ℝ) * dx := by
    intro k hkLo hkHi
    have hLo : 0 ≤ (i.val : ℤ) + k := by omega
    have hHi : (i.val : ℤ) + k < m := by omega
    rw [periodicIndex_cast_val i k hLo hHi]
    dsimp only [xi]
    ring
  have hyCoord : ∀ k : ℤ, -2 ≤ k → k ≤ 2 →
      y0 + ((periodicIndex j k).val : ℝ) * dy = yj + (k : ℝ) * dy := by
    intro k hkLo hkHi
    have hLo : 0 ≤ (j.val : ℤ) + k := by omega
    have hHi : (j.val : ℤ) + k < n := by omega
    rw [periodicIndex_cast_val j k hLo hHi]
    dsimp only [yj]
    ring
  have hxSlice : ∀ x : ℝ,
      c00 + c10 * x + c01 * yj + c20 * x ^ 2 + c11 * x * yj + c02 * yj ^ 2 =
        (c00 + c01 * yj + c02 * yj ^ 2) + (c10 + c11 * yj) * x + c20 * x ^ 2 := by
    intro x; ring
  have hySlice : ∀ y : ℝ,
      c00 + c10 * xi + c01 * y + c20 * xi ^ 2 + c11 * xi * y + c02 * y ^ 2 =
        (c00 + c10 * xi + c20 * xi ^ 2) + (c01 + c11 * xi) * y + c02 * y ^ 2 := by
    intro y; ring
  have hxm2 : x0 + ((periodicIndex i (-2)).val : ℝ) * dx = xi - 2 * dx := by
    simpa [sub_eq_add_neg] using hxCoord (-2) (by omega) (by omega)
  have hxm1 : x0 + ((periodicIndex i (-1)).val : ℝ) * dx = xi - dx := by
    simpa [sub_eq_add_neg] using hxCoord (-1) (by omega) (by omega)
  have hxp1 : x0 + ((periodicIndex i 1).val : ℝ) * dx = xi + dx := by
    simpa using hxCoord 1 (by omega) (by omega)
  have hxp2 : x0 + ((periodicIndex i 2).val : ℝ) * dx = xi + 2 * dx := by
    simpa using hxCoord 2 (by omega) (by omega)
  have hym2 : y0 + ((periodicIndex j (-2)).val : ℝ) * dy = yj - 2 * dy := by
    simpa [sub_eq_add_neg] using hyCoord (-2) (by omega) (by omega)
  have hym1 : y0 + ((periodicIndex j (-1)).val : ℝ) * dy = yj - dy := by
    simpa [sub_eq_add_neg] using hyCoord (-1) (by omega) (by omega)
  have hyp1 : y0 + ((periodicIndex j 1).val : ℝ) * dy = yj + dy := by
    simpa using hyCoord 1 (by omega) (by omega)
  have hyp2 : y0 + ((periodicIndex j 2).val : ℝ) * dy = yj + 2 * dy := by
    simpa using hyCoord 2 (by omega) (by omega)
  have hDerivX : eno2Deriv1D
      (c00 + c10 * (x0 + ((periodicIndex i (-2)).val : ℝ) * dx) + c01 * yj +
        c20 * (x0 + ((periodicIndex i (-2)).val : ℝ) * dx) ^ 2 +
        c11 * (x0 + ((periodicIndex i (-2)).val : ℝ) * dx) * yj + c02 * yj ^ 2)
      (c00 + c10 * (x0 + ((periodicIndex i (-1)).val : ℝ) * dx) + c01 * yj +
        c20 * (x0 + ((periodicIndex i (-1)).val : ℝ) * dx) ^ 2 +
        c11 * (x0 + ((periodicIndex i (-1)).val : ℝ) * dx) * yj + c02 * yj ^ 2)
      (c00 + c10 * xi + c01 * yj + c20 * xi ^ 2 + c11 * xi * yj + c02 * yj ^ 2)
      (c00 + c10 * (x0 + ((periodicIndex i 1).val : ℝ) * dx) + c01 * yj +
        c20 * (x0 + ((periodicIndex i 1).val : ℝ) * dx) ^ 2 +
        c11 * (x0 + ((periodicIndex i 1).val : ℝ) * dx) * yj + c02 * yj ^ 2)
      (c00 + c10 * (x0 + ((periodicIndex i 2).val : ℝ) * dx) + c01 * yj +
        c20 * (x0 + ((periodicIndex i 2).val : ℝ) * dx) ^ 2 +
        c11 * (x0 + ((periodicIndex i 2).val : ℝ) * dx) * yj + c02 * yj ^ 2)
      (v (i, j) 0) dx = c10 + 2 * c20 * xi + c11 * yj := by
    rw [hxm2, hxm1, hxp1, hxp2, hxSlice (xi - 2 * dx), hxSlice (xi - dx), hxSlice xi,
      hxSlice (xi + dx), hxSlice (xi + 2 * dx),
      eno2Deriv1D_quadratic (c00 + c01 * yj + c02 * yj ^ 2) (c10 + c11 * yj) c20 xi
        (v (i, j) 0) hdx]
    ring
  have hDerivY : eno2Deriv1D
      (c00 + c10 * xi + c01 * (y0 + ((periodicIndex j (-2)).val : ℝ) * dy) +
        c20 * xi ^ 2 + c11 * xi * (y0 + ((periodicIndex j (-2)).val : ℝ) * dy) +
        c02 * (y0 + ((periodicIndex j (-2)).val : ℝ) * dy) ^ 2)
      (c00 + c10 * xi + c01 * (y0 + ((periodicIndex j (-1)).val : ℝ) * dy) +
        c20 * xi ^ 2 + c11 * xi * (y0 + ((periodicIndex j (-1)).val : ℝ) * dy) +
        c02 * (y0 + ((periodicIndex j (-1)).val : ℝ) * dy) ^ 2)
      (c00 + c10 * xi + c01 * yj + c20 * xi ^ 2 + c11 * xi * yj + c02 * yj ^ 2)
      (c00 + c10 * xi + c01 * (y0 + ((periodicIndex j 1).val : ℝ) * dy) +
        c20 * xi ^ 2 + c11 * xi * (y0 + ((periodicIndex j 1).val : ℝ) * dy) +
        c02 * (y0 + ((periodicIndex j 1).val : ℝ) * dy) ^ 2)
      (c00 + c10 * xi + c01 * (y0 + ((periodicIndex j 2).val : ℝ) * dy) +
        c20 * xi ^ 2 + c11 * xi * (y0 + ((periodicIndex j 2).val : ℝ) * dy) +
        c02 * (y0 + ((periodicIndex j 2).val : ℝ) * dy) ^ 2)
      (v (i, j) 1) dy = c01 + c11 * xi + 2 * c02 * yj := by
    rw [hym2, hym1, hyp1, hyp2, hySlice (yj - 2 * dy), hySlice (yj - dy), hySlice yj,
      hySlice (yj + dy), hySlice (yj + 2 * dy),
      eno2Deriv1D_quadratic (c00 + c10 * xi + c20 * xi ^ 2) (c01 + c11 * xi) c02 yj
        (v (i, j) 1) hdy]
  dsimp only [eno2AdvectScalar2D]
  change v (i, j) 0 * _ + v (i, j) 1 * _ = _
  rw [hDerivX, hDerivY]

/-- Exactness of `eno2AdvectVec2D` at any interior cell `(i, j)` (`2 ≤ i < m - 2`,
`2 ≤ j < n - 2`) when each component of `ψ` samples a 2D quadratic polynomial at cell centers. -/
theorem eno2AdvectVec2D_quadratic {m n : ℕ}
    (v : Fin m × Fin n → EuclideanSpace ℝ (Fin 2))
    (c00 c10 c01 c20 c11 c02 : Fin 2 → ℝ) (x0 y0 : ℝ) {dx dy : ℝ} (hdx : dx ≠ 0) (hdy : dy ≠ 0)
    (ij : Fin m × Fin n)
    (hiLo : 2 ≤ ij.1.val) (hiHi : ij.1.val + 2 < m)
    (hjLo : 2 ≤ ij.2.val) (hjHi : ij.2.val + 2 < n) :
    let q : Fin 2 → ℝ → ℝ → ℝ := fun c x y ↦
      c00 c + c10 c * x + c01 c * y + c20 c * x ^ 2 + c11 c * x * y + c02 c * y ^ 2
    let ψ : Fin m × Fin n → EuclideanSpace ℝ (Fin 2) := fun p ↦
      WithLp.toLp 2 fun c : Fin 2 ↦ q c (x0 + (p.1.val : ℝ) * dx) (y0 + (p.2.val : ℝ) * dy)
    let xi := x0 + (ij.1.val : ℝ) * dx
    let yj := y0 + (ij.2.val : ℝ) * dy
    eno2AdvectVec2D v ψ dx dy ij =
      WithLp.toLp 2 fun c : Fin 2 ↦
        v ij 0 * (c10 c + 2 * c20 c * xi + c11 c * yj) +
          v ij 1 * (c01 c + c11 c * xi + 2 * c02 c * yj) := by
  ext c
  dsimp only [eno2AdvectVec2D]
  exact eno2AdvectScalar2D_quadratic v (c00 c) (c10 c) (c01 c) (c20 c) (c11 c) (c02 c)
    x0 y0 hdx hdy ij hiLo hiHi hjLo hjHi

end Papers.arxiv_2206_14379

end
