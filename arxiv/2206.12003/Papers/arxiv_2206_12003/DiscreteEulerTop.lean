module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nina Smeenk, "Geometry of the discrete time
   Euler top and related 3-dimensional birational maps", arXiv:2206.12003 (v1),
   https://arxiv.org/abs/2206.12003. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Basic
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrete Time Euler Top, Conserved Quantities, and Quadric Pencil

This module formalizes the Hirota–Kimura discretization of the Euler top, its explicit birational
map and inverse, its conserved quantities, the associated cylinders and quadric pencil, and the
sign structure distinguishing Cases (a) and (b).

All results are proved under standard Lean axioms.

## Source correspondence

Formalizes Section 2 preamble of `Masterarbeit.tex` (arXiv:2206.12003v1):
- Continuous Euler top vector field (`\ref{contin_eq_of_motion}`) and parameter `δ_i = ε α_i / 2`.
- Discrete time Euler top equations (`\ref{equations_of_motion}`), explicit birational map
  (`\ref{explicit_f}`), inverse `f(·, -δ)`, and coordinate-reflection symmetries.
- Conserved quantities `F_1, F_2, F_3` (`\ref{F_i}`) and their relation `F_1 F_2 F_3 = 1`.
- Cylinders `C_1, C_2, C_3` (`\ref{C_i}`), homogeneous bilinear forms (`T_X(H_i)`), and pencil
  quadrics `H = C_1 + λ C_3` (`\ref{H_i}`).
- Standing sign assumption (`\ref{sign_alphs}`) and bounds separating Case (a) and Case (b).
-/

public section

noncomputable section

namespace Papers.arxiv_2206_12003

open Matrix

/-! ### Continuous Euler top and discrete time Euler top map -/

/-- Right-hand side of the continuous Euler top system with inertia parameters `α`. -/
def continuousEulerTopRHS (α x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![α 0 * x 1 * x 2, α 1 * x 0 * x 2, α 2 * x 0 * x 1]

/-- Definitional equality for `continuousEulerTopRHS`. -/
theorem continuousEulerTopRHS_def :
    continuousEulerTopRHS = fun α x ↦ ![α 0 * x 1 * x 2, α 1 * x 0 * x 2, α 2 * x 0 * x 1] := by
  rfl

/-- Zeroth coordinate of `continuousEulerTopRHS`. -/
@[simp]
theorem continuousEulerTopRHS_zero (α x : Fin 3 → ℝ) :
    continuousEulerTopRHS α x 0 = α 0 * x 1 * x 2 := by rfl

/-- First coordinate of `continuousEulerTopRHS`. -/
@[simp]
theorem continuousEulerTopRHS_one (α x : Fin 3 → ℝ) :
    continuousEulerTopRHS α x 1 = α 1 * x 0 * x 2 := by rfl

/-- Second coordinate of `continuousEulerTopRHS`. -/
@[simp]
theorem continuousEulerTopRHS_two (α x : Fin 3 → ℝ) :
    continuousEulerTopRHS α x 2 = α 2 * x 0 * x 1 := by rfl

/-- Rescaled discrete time-step parameter `δ_i = ε α_i / 2`. -/
def deltaParam (ε : ℝ) (α : Fin 3 → ℝ) : Fin 3 → ℝ := (ε / 2) • α

/-- Definitional equality for `deltaParam`. -/
theorem deltaParam_def : deltaParam = fun ε α ↦ (ε / 2) • α := by rfl

/-- Coordinate evaluation for `deltaParam`. -/
@[simp]
theorem deltaParam_apply (ε : ℝ) (α : Fin 3 → ℝ) (i : Fin 3) :
    deltaParam ε α i = ε / 2 * α i := by rfl

/-- The Hirota–Kimura discrete time Euler top step equations between `x` and `x'`. -/
def IsDETStep (δ x x' : Fin 3 → ℝ) : Prop :=
  x' 0 - x 0 = δ 0 * (x' 1 * x 2 + x 1 * x' 2) ∧
  x' 1 - x 1 = δ 1 * (x' 2 * x 0 + x 2 * x' 0) ∧
  x' 2 - x 2 = δ 2 * (x' 0 * x 1 + x 0 * x' 1)

/-- Definitional equality for `IsDETStep`. -/
theorem isDETStep_def :
    IsDETStep = fun δ x x' ↦
      x' 0 - x 0 = δ 0 * (x' 1 * x 2 + x 1 * x' 2) ∧
      x' 1 - x 1 = δ 1 * (x' 2 * x 0 + x 2 * x' 0) ∧
      x' 2 - x 2 = δ 2 * (x' 0 * x 1 + x 0 * x' 1) := by rfl

/-- Characterization of `IsDETStep`. -/
@[simp]
theorem isDETStep_iff (δ x x' : Fin 3 → ℝ) :
    IsDETStep δ x x' ↔
      x' 0 - x 0 = δ 0 * (x' 1 * x 2 + x 1 * x' 2) ∧
      x' 1 - x 1 = δ 1 * (x' 2 * x 0 + x 2 * x' 0) ∧
      x' 2 - x 2 = δ 2 * (x' 0 * x 1 + x 0 * x' 1) :=
  Iff.rfl

/-- Common denominator (determinant) of the explicit discrete time Euler top map. -/
def detDenom (δ x : Fin 3 → ℝ) : ℝ :=
  1 - δ 1 * δ 2 * x 0 ^ 2 - δ 0 * δ 2 * x 1 ^ 2 - δ 0 * δ 1 * x 2 ^ 2 -
    2 * δ 0 * δ 1 * δ 2 * x 0 * x 1 * x 2

/-- Definitional equality for `detDenom`. -/
theorem detDenom_def :
    detDenom = fun δ x ↦
      1 - δ 1 * δ 2 * x 0 ^ 2 - δ 0 * δ 2 * x 1 ^ 2 - δ 0 * δ 1 * x 2 ^ 2 -
        2 * δ 0 * δ 1 * δ 2 * x 0 * x 1 * x 2 := by rfl

/-- Evaluation formula for `detDenom`. -/
@[simp]
theorem detDenom_apply (δ x : Fin 3 → ℝ) :
    detDenom δ x =
      1 - δ 1 * δ 2 * x 0 ^ 2 - δ 0 * δ 2 * x 1 ^ 2 - δ 0 * δ 1 * x 2 ^ 2 -
        2 * δ 0 * δ 1 * δ 2 * x 0 * x 1 * x 2 := by rfl

/-- Symmetric factor governing conservation and invertibility of `discreteEulerTop`. -/
def detFactor (δ x : Fin 3 → ℝ) : ℝ :=
  1 - 2 * (δ 1 * δ 2 * x 0 ^ 2 + δ 0 * δ 2 * x 1 ^ 2 + δ 0 * δ 1 * x 2 ^ 2) +
    ((δ 1 * δ 2 * x 0 ^ 2) ^ 2 + (δ 0 * δ 2 * x 1 ^ 2) ^ 2 + (δ 0 * δ 1 * x 2 ^ 2) ^ 2) -
    2 * (δ 1 * δ 2 * x 0 ^ 2 * (δ 0 * δ 2 * x 1 ^ 2) +
      δ 1 * δ 2 * x 0 ^ 2 * (δ 0 * δ 1 * x 2 ^ 2) +
      δ 0 * δ 2 * x 1 ^ 2 * (δ 0 * δ 1 * x 2 ^ 2)) -
    8 * δ 0 * δ 1 * δ 2 * x 0 * x 1 * x 2

/-- Definitional equality for `detFactor`. -/
theorem detFactor_def :
    detFactor = fun δ x ↦
      1 - 2 * (δ 1 * δ 2 * x 0 ^ 2 + δ 0 * δ 2 * x 1 ^ 2 + δ 0 * δ 1 * x 2 ^ 2) +
        ((δ 1 * δ 2 * x 0 ^ 2) ^ 2 + (δ 0 * δ 2 * x 1 ^ 2) ^ 2 + (δ 0 * δ 1 * x 2 ^ 2) ^ 2) -
        2 * (δ 1 * δ 2 * x 0 ^ 2 * (δ 0 * δ 2 * x 1 ^ 2) +
          δ 1 * δ 2 * x 0 ^ 2 * (δ 0 * δ 1 * x 2 ^ 2) +
          δ 0 * δ 2 * x 1 ^ 2 * (δ 0 * δ 1 * x 2 ^ 2)) -
        8 * δ 0 * δ 1 * δ 2 * x 0 * x 1 * x 2 := by rfl

/-- Evaluation formula for `detFactor`. -/
@[simp]
theorem detFactor_apply (δ x : Fin 3 → ℝ) :
    detFactor δ x =
      1 - 2 * (δ 1 * δ 2 * x 0 ^ 2 + δ 0 * δ 2 * x 1 ^ 2 + δ 0 * δ 1 * x 2 ^ 2) +
        ((δ 1 * δ 2 * x 0 ^ 2) ^ 2 + (δ 0 * δ 2 * x 1 ^ 2) ^ 2 + (δ 0 * δ 1 * x 2 ^ 2) ^ 2) -
        2 * (δ 1 * δ 2 * x 0 ^ 2 * (δ 0 * δ 2 * x 1 ^ 2) +
          δ 1 * δ 2 * x 0 ^ 2 * (δ 0 * δ 1 * x 2 ^ 2) +
          δ 0 * δ 2 * x 1 ^ 2 * (δ 0 * δ 1 * x 2 ^ 2)) -
        8 * δ 0 * δ 1 * δ 2 * x 0 * x 1 * x 2 := by rfl

/-- Explicit birational map giving one step of the discrete time Euler top. -/
def discreteEulerTop (δ x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![(x 0 + 2 * δ 0 * x 1 * x 2 +
      x 0 * (-δ 1 * δ 2 * x 0 ^ 2 + δ 0 * δ 2 * x 1 ^ 2 + δ 0 * δ 1 * x 2 ^ 2)) / detDenom δ x,
    (x 1 + 2 * δ 1 * x 0 * x 2 +
      x 1 * (δ 1 * δ 2 * x 0 ^ 2 - δ 0 * δ 2 * x 1 ^ 2 + δ 0 * δ 1 * x 2 ^ 2)) / detDenom δ x,
    (x 2 + 2 * δ 2 * x 0 * x 1 +
      x 2 * (δ 1 * δ 2 * x 0 ^ 2 + δ 0 * δ 2 * x 1 ^ 2 - δ 0 * δ 1 * x 2 ^ 2)) / detDenom δ x]

/-- Definitional equality for `discreteEulerTop`. -/
theorem discreteEulerTop_def :
    discreteEulerTop = fun δ x ↦
      ![(x 0 + 2 * δ 0 * x 1 * x 2 +
          x 0 * (-δ 1 * δ 2 * x 0 ^ 2 + δ 0 * δ 2 * x 1 ^ 2 + δ 0 * δ 1 * x 2 ^ 2)) /
            detDenom δ x,
        (x 1 + 2 * δ 1 * x 0 * x 2 +
          x 1 * (δ 1 * δ 2 * x 0 ^ 2 - δ 0 * δ 2 * x 1 ^ 2 + δ 0 * δ 1 * x 2 ^ 2)) /
            detDenom δ x,
        (x 2 + 2 * δ 2 * x 0 * x 1 +
          x 2 * (δ 1 * δ 2 * x 0 ^ 2 + δ 0 * δ 2 * x 1 ^ 2 - δ 0 * δ 1 * x 2 ^ 2)) /
            detDenom δ x] := by rfl

/-- Vector evaluation formula for `discreteEulerTop`. -/
theorem discreteEulerTop_apply (δ x : Fin 3 → ℝ) :
    discreteEulerTop δ x =
      ![(x 0 + 2 * δ 0 * x 1 * x 2 +
          x 0 * (-δ 1 * δ 2 * x 0 ^ 2 + δ 0 * δ 2 * x 1 ^ 2 + δ 0 * δ 1 * x 2 ^ 2)) /
            detDenom δ x,
        (x 1 + 2 * δ 1 * x 0 * x 2 +
          x 1 * (δ 1 * δ 2 * x 0 ^ 2 - δ 0 * δ 2 * x 1 ^ 2 + δ 0 * δ 1 * x 2 ^ 2)) /
            detDenom δ x,
        (x 2 + 2 * δ 2 * x 0 * x 1 +
          x 2 * (δ 1 * δ 2 * x 0 ^ 2 + δ 0 * δ 2 * x 1 ^ 2 - δ 0 * δ 1 * x 2 ^ 2)) /
            detDenom δ x] := by rfl

/-- Zeroth coordinate of `discreteEulerTop`. -/
@[simp]
theorem discreteEulerTop_zero (δ x : Fin 3 → ℝ) :
    discreteEulerTop δ x 0 =
      (x 0 + 2 * δ 0 * x 1 * x 2 +
        x 0 * (-δ 1 * δ 2 * x 0 ^ 2 + δ 0 * δ 2 * x 1 ^ 2 + δ 0 * δ 1 * x 2 ^ 2)) /
          detDenom δ x := by rfl

/-- First coordinate of `discreteEulerTop`. -/
@[simp]
theorem discreteEulerTop_one (δ x : Fin 3 → ℝ) :
    discreteEulerTop δ x 1 =
      (x 1 + 2 * δ 1 * x 0 * x 2 +
        x 1 * (δ 1 * δ 2 * x 0 ^ 2 - δ 0 * δ 2 * x 1 ^ 2 + δ 0 * δ 1 * x 2 ^ 2)) /
          detDenom δ x := by rfl

/-- Second coordinate of `discreteEulerTop`. -/
@[simp]
theorem discreteEulerTop_two (δ x : Fin 3 → ℝ) :
    discreteEulerTop δ x 2 =
      (x 2 + 2 * δ 2 * x 0 * x 1 +
        x 2 * (δ 1 * δ 2 * x 0 ^ 2 + δ 0 * δ 2 * x 1 ^ 2 - δ 0 * δ 1 * x 2 ^ 2)) /
          detDenom δ x := by rfl

/-- When `detDenom δ x ≠ 0`, `discreteEulerTop δ x` is the unique solution of `IsDETStep`. -/
theorem isDETStep_iff_eq_discreteEulerTop {δ x x' : Fin 3 → ℝ} (hD : detDenom δ x ≠ 0) :
    IsDETStep δ x x' ↔ x' = discreteEulerTop δ x := by
  constructor
  · rintro ⟨h0, h1, h2⟩
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, discreteEulerTop_zero]
      rw [eq_div_iff hD, detDenom_apply]
      linear_combination
        (1 - δ 1 * δ 2 * x 0 ^ 2) * h0 +
        (δ 0 * x 2 + δ 0 * δ 2 * x 0 * x 1) * h1 +
        (δ 0 * x 1 + δ 0 * δ 1 * x 0 * x 2) * h2
    · simp only [Fin.mk_one, Fin.isValue, discreteEulerTop_one]
      rw [eq_div_iff hD, detDenom_apply]
      linear_combination
        (δ 1 * x 2 + δ 1 * δ 2 * x 0 * x 1) * h0 +
        (1 - δ 0 * δ 2 * x 1 ^ 2) * h1 +
        (δ 1 * x 0 + δ 0 * δ 1 * x 1 * x 2) * h2
    · simp only [Fin.reduceFinMk, Fin.isValue, discreteEulerTop_two]
      rw [eq_div_iff hD, detDenom_apply]
      linear_combination
        (δ 2 * x 1 + δ 1 * δ 2 * x 0 * x 2) * h0 +
        (δ 2 * x 0 + δ 0 * δ 2 * x 1 * x 2) * h1 +
        (1 - δ 0 * δ 1 * x 2 ^ 2) * h2
  · rintro rfl
    refine ⟨?_, ?_, ?_⟩ <;>
      · simp only [discreteEulerTop_zero, discreteEulerTop_one, discreteEulerTop_two]
        field_simp [hD]
        simp only [detDenom_apply]
        ring

/-- Reversing the parameter `δ ↦ -δ` reverses the discrete time Euler top step relation. -/
theorem isDETStep_symm_neg (δ x x' : Fin 3 → ℝ) :
    IsDETStep δ x x' ↔ IsDETStep (-δ) x' x := by
  simp only [isDETStep_iff, Pi.neg_apply]
  constructor <;> rintro ⟨h0, h1, h2⟩ <;> exact ⟨by linarith, by linarith, by linarith⟩

/-- Algebraic factorization of `detDenom (-δ) (discreteEulerTop δ x)`. -/
theorem detDenom_neg_discreteEulerTop {δ x : Fin 3 → ℝ} (hD : detDenom δ x ≠ 0) :
    detDenom (-δ) (discreteEulerTop δ x) = detFactor δ x ^ 2 / detDenom δ x ^ 3 := by
  rw [detDenom_apply (-δ)]
  simp only [Pi.neg_apply, discreteEulerTop_zero, discreteEulerTop_one, discreteEulerTop_two]
  field_simp [hD]
  simp only [detDenom_apply, detFactor_apply]
  ring

/-- Inverting the sign of `δ` yields the inverse of `discreteEulerTop`. -/
theorem discreteEulerTop_neg_comp {δ x : Fin 3 → ℝ} (hD : detDenom δ x ≠ 0)
    (hD' : detDenom (-δ) (discreteEulerTop δ x) ≠ 0) :
    discreteEulerTop (-δ) (discreteEulerTop δ x) = x := by
  have hstep := (isDETStep_iff_eq_discreteEulerTop hD).2 rfl
  have hback := (isDETStep_symm_neg δ x (discreteEulerTop δ x)).1 hstep
  exact ((isDETStep_iff_eq_discreteEulerTop hD').1 hback).symm

/-- Inverse identity for `discreteEulerTop` under `detDenom δ x ≠ 0` and `detFactor δ x ≠ 0`. -/
theorem discreteEulerTop_neg_comp_of_detFactor {δ x : Fin 3 → ℝ} (hD : detDenom δ x ≠ 0)
    (hQ : detFactor δ x ≠ 0) :
    discreteEulerTop (-δ) (discreteEulerTop δ x) = x := by
  have hD' : detDenom (-δ) (discreteEulerTop δ x) ≠ 0 := by
    rw [detDenom_neg_discreteEulerTop hD]
    exact div_ne_zero (pow_ne_zero 2 hQ) (pow_ne_zero 3 hD)
  exact discreteEulerTop_neg_comp hD hD'

/-! ### Coordinate-reflection and negation symmetries -/

/-- Reflecting the third coordinate negates the parameter in `detDenom`. -/
theorem detDenom_reflect_z (δ x : Fin 3 → ℝ) :
    detDenom δ ![x 0, x 1, -x 2] = detDenom (-δ) x := by
  simp only [detDenom_apply, cons_val_zero, cons_val_one, cons_val, Pi.neg_apply]; ring

/-- Reflecting the first coordinate negates the parameter in `detDenom`. -/
theorem detDenom_reflect_x (δ x : Fin 3 → ℝ) :
    detDenom δ ![-x 0, x 1, x 2] = detDenom (-δ) x := by
  simp only [detDenom_apply, cons_val_zero, cons_val_one, cons_val, Pi.neg_apply]; ring

/-- Reflecting the second coordinate negates the parameter in `detDenom`. -/
theorem detDenom_reflect_y (δ x : Fin 3 → ℝ) :
    detDenom δ ![x 0, -x 1, x 2] = detDenom (-δ) x := by
  simp only [detDenom_apply, cons_val_zero, cons_val_one, cons_val, Pi.neg_apply]; ring

/-- Negating the state vector negates the parameter in `detDenom`. -/
theorem detDenom_neg (δ x : Fin 3 → ℝ) : detDenom δ (-x) = detDenom (-δ) x := by
  simp only [detDenom_apply, Pi.neg_apply]; ring

/-- Reflection symmetry of `discreteEulerTop` across the `x, y`-plane. -/
theorem discreteEulerTop_reflect_z (δ x : Fin 3 → ℝ) :
    discreteEulerTop δ ![x 0, x 1, -x 2] =
      ![discreteEulerTop (-δ) x 0, discreteEulerTop (-δ) x 1, -discreteEulerTop (-δ) x 2] := by
  ext i; fin_cases i <;>
    · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, discreteEulerTop_zero,
        discreteEulerTop_one, discreteEulerTop_two, cons_val_zero, cons_val_one, cons_val,
        detDenom_reflect_z, Pi.neg_apply]
      ring

/-- Reflection symmetry of `discreteEulerTop` across the `y, z`-plane. -/
theorem discreteEulerTop_reflect_x (δ x : Fin 3 → ℝ) :
    discreteEulerTop δ ![-x 0, x 1, x 2] =
      ![-discreteEulerTop (-δ) x 0, discreteEulerTop (-δ) x 1, discreteEulerTop (-δ) x 2] := by
  ext i; fin_cases i <;>
    · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, discreteEulerTop_zero,
        discreteEulerTop_one, discreteEulerTop_two, cons_val_zero, cons_val_one, cons_val,
        detDenom_reflect_x, Pi.neg_apply]
      ring

/-- Reflection symmetry of `discreteEulerTop` across the `x, z`-plane. -/
theorem discreteEulerTop_reflect_y (δ x : Fin 3 → ℝ) :
    discreteEulerTop δ ![x 0, -x 1, x 2] =
      ![discreteEulerTop (-δ) x 0, -discreteEulerTop (-δ) x 1, discreteEulerTop (-δ) x 2] := by
  ext i; fin_cases i <;>
    · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, discreteEulerTop_zero,
        discreteEulerTop_one, discreteEulerTop_two, cons_val_zero, cons_val_one, cons_val,
        detDenom_reflect_y, Pi.neg_apply]
      ring

/-- Negation symmetry `f(-x, δ) = -f(x, -δ)` of `discreteEulerTop`. -/
theorem discreteEulerTop_neg (δ x : Fin 3 → ℝ) :
    discreteEulerTop δ (-x) = -discreteEulerTop (-δ) x := by
  ext i; fin_cases i <;>
    · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, discreteEulerTop_zero,
        discreteEulerTop_one, discreteEulerTop_two, Pi.neg_apply, detDenom_neg]
      ring

/-! ### Conserved quantities -/

/-- First conserved quantity `F_1 = (1 - δ_3 δ_1 x_2^2) / (1 - δ_1 δ_2 x_3^2)`. -/
def conservedF1 (δ x : Fin 3 → ℝ) : ℝ :=
  (1 - δ 2 * δ 0 * x 1 ^ 2) / (1 - δ 0 * δ 1 * x 2 ^ 2)

/-- Definitional equality for `conservedF1`. -/
theorem conservedF1_def :
    conservedF1 = fun δ x ↦ (1 - δ 2 * δ 0 * x 1 ^ 2) / (1 - δ 0 * δ 1 * x 2 ^ 2) := by rfl

/-- Evaluation formula for `conservedF1`. -/
@[simp]
theorem conservedF1_apply (δ x : Fin 3 → ℝ) :
    conservedF1 δ x = (1 - δ 2 * δ 0 * x 1 ^ 2) / (1 - δ 0 * δ 1 * x 2 ^ 2) := by rfl

/-- Second conserved quantity `F_2 = (1 - δ_1 δ_2 x_3^2) / (1 - δ_2 δ_3 x_1^2)`. -/
def conservedF2 (δ x : Fin 3 → ℝ) : ℝ :=
  (1 - δ 0 * δ 1 * x 2 ^ 2) / (1 - δ 1 * δ 2 * x 0 ^ 2)

/-- Definitional equality for `conservedF2`. -/
theorem conservedF2_def :
    conservedF2 = fun δ x ↦ (1 - δ 0 * δ 1 * x 2 ^ 2) / (1 - δ 1 * δ 2 * x 0 ^ 2) := by rfl

/-- Evaluation formula for `conservedF2`. -/
@[simp]
theorem conservedF2_apply (δ x : Fin 3 → ℝ) :
    conservedF2 δ x = (1 - δ 0 * δ 1 * x 2 ^ 2) / (1 - δ 1 * δ 2 * x 0 ^ 2) := by rfl

/-- Third conserved quantity `F_3 = (1 - δ_2 δ_3 x_1^2) / (1 - δ_3 δ_1 x_2^2)`. -/
def conservedF3 (δ x : Fin 3 → ℝ) : ℝ :=
  (1 - δ 1 * δ 2 * x 0 ^ 2) / (1 - δ 2 * δ 0 * x 1 ^ 2)

/-- Definitional equality for `conservedF3`. -/
theorem conservedF3_def :
    conservedF3 = fun δ x ↦ (1 - δ 1 * δ 2 * x 0 ^ 2) / (1 - δ 2 * δ 0 * x 1 ^ 2) := by rfl

/-- Evaluation formula for `conservedF3`. -/
@[simp]
theorem conservedF3_apply (δ x : Fin 3 → ℝ) :
    conservedF3 δ x = (1 - δ 1 * δ 2 * x 0 ^ 2) / (1 - δ 2 * δ 0 * x 1 ^ 2) := by rfl

/-- The product `F_1 * F_2 * F_3` equals `1` whenever all three denominators are nonzero. -/
theorem conservedF_prod_eq_one {δ x : Fin 3 → ℝ} (h0 : 1 - δ 1 * δ 2 * x 0 ^ 2 ≠ 0)
    (h1 : 1 - δ 2 * δ 0 * x 1 ^ 2 ≠ 0) (h2 : 1 - δ 0 * δ 1 * x 2 ^ 2 ≠ 0) :
    conservedF1 δ x * conservedF2 δ x * conservedF3 δ x = 1 := by
  simp only [conservedF1_apply, conservedF2_apply, conservedF3_apply]
  rw [div_mul_div_comm, div_mul_div_comm, div_eq_one_iff_eq (mul_ne_zero (mul_ne_zero h2 h0) h1)]
  ring

/-- Transformation of `1 - δ_2 δ_3 x_1^2` under `discreteEulerTop`. -/
theorem one_sub_mul_discreteEulerTop_zero_sq {δ x : Fin 3 → ℝ} (hD : detDenom δ x ≠ 0) :
    1 - δ 1 * δ 2 * discreteEulerTop δ x 0 ^ 2 =
      (1 - δ 1 * δ 2 * x 0 ^ 2) * detFactor δ x / detDenom δ x ^ 2 := by
  simp only [discreteEulerTop_zero, detFactor_apply]
  field_simp [hD]; simp only [detDenom_apply]; ring

/-- Transformation of `1 - δ_3 δ_1 x_2^2` under `discreteEulerTop`. -/
theorem one_sub_mul_discreteEulerTop_one_sq {δ x : Fin 3 → ℝ} (hD : detDenom δ x ≠ 0) :
    1 - δ 2 * δ 0 * discreteEulerTop δ x 1 ^ 2 =
      (1 - δ 2 * δ 0 * x 1 ^ 2) * detFactor δ x / detDenom δ x ^ 2 := by
  simp only [discreteEulerTop_one, detFactor_apply]
  field_simp [hD]; simp only [detDenom_apply]; ring

/-- Transformation of `1 - δ_1 δ_2 x_3^2` under `discreteEulerTop`. -/
theorem one_sub_mul_discreteEulerTop_two_sq {δ x : Fin 3 → ℝ} (hD : detDenom δ x ≠ 0) :
    1 - δ 0 * δ 1 * discreteEulerTop δ x 2 ^ 2 =
      (1 - δ 0 * δ 1 * x 2 ^ 2) * detFactor δ x / detDenom δ x ^ 2 := by
  simp only [discreteEulerTop_two, detFactor_apply]
  field_simp [hD]; simp only [detDenom_apply]; ring

/-- Conservation of `F_1` under `discreteEulerTop`. -/
theorem conservedF1_discreteEulerTop {δ x : Fin 3 → ℝ} (hD : detDenom δ x ≠ 0)
    (hQ : detFactor δ x ≠ 0) (h2 : 1 - δ 0 * δ 1 * x 2 ^ 2 ≠ 0) :
    conservedF1 δ (discreteEulerTop δ x) = conservedF1 δ x := by
  simp only [conservedF1_apply]
  rw [one_sub_mul_discreteEulerTop_one_sq hD, one_sub_mul_discreteEulerTop_two_sq hD]
  field_simp [hD, hQ, h2]

/-- Conservation of `F_2` under `discreteEulerTop`. -/
theorem conservedF2_discreteEulerTop {δ x : Fin 3 → ℝ} (hD : detDenom δ x ≠ 0)
    (hQ : detFactor δ x ≠ 0) (h0 : 1 - δ 1 * δ 2 * x 0 ^ 2 ≠ 0) :
    conservedF2 δ (discreteEulerTop δ x) = conservedF2 δ x := by
  simp only [conservedF2_apply]
  rw [one_sub_mul_discreteEulerTop_two_sq hD, one_sub_mul_discreteEulerTop_zero_sq hD]
  field_simp [hD, hQ, h0]

/-- Conservation of `F_3` under `discreteEulerTop`. -/
theorem conservedF3_discreteEulerTop {δ x : Fin 3 → ℝ} (hD : detDenom δ x ≠ 0)
    (hQ : detFactor δ x ≠ 0) (h1 : 1 - δ 2 * δ 0 * x 1 ^ 2 ≠ 0) :
    conservedF3 δ (discreteEulerTop δ x) = conservedF3 δ x := by
  simp only [conservedF3_apply]
  rw [one_sub_mul_discreteEulerTop_zero_sq hD, one_sub_mul_discreteEulerTop_one_sq hD]
  field_simp [hD, hQ, h1]

/-- Invariance of `F_1` under `δ ↦ -δ`. -/
theorem conservedF1_neg_delta (δ x : Fin 3 → ℝ) : conservedF1 (-δ) x = conservedF1 δ x := by
  simp only [conservedF1_apply, Pi.neg_apply, neg_mul_neg]

/-- Invariance of `F_2` under `δ ↦ -δ`. -/
theorem conservedF2_neg_delta (δ x : Fin 3 → ℝ) : conservedF2 (-δ) x = conservedF2 δ x := by
  simp only [conservedF2_apply, Pi.neg_apply, neg_mul_neg]

/-- Invariance of `F_3` under `δ ↦ -δ`. -/
theorem conservedF3_neg_delta (δ x : Fin 3 → ℝ) : conservedF3 (-δ) x = conservedF3 δ x := by
  simp only [conservedF3_apply, Pi.neg_apply, neg_mul_neg]

/-- Invariance of `F_1` under coordinate sign flips. -/
theorem conservedF1_sign_flip (δ x : Fin 3 → ℝ) (s0 s1 s2 : ℝ)
    (hs1 : s1 ^ 2 = 1) (hs2 : s2 ^ 2 = 1) :
    conservedF1 δ ![s0 * x 0, s1 * x 1, s2 * x 2] = conservedF1 δ x := by
  simp only [conservedF1_apply, cons_val_one, cons_val, mul_pow, hs1, hs2, one_mul]

/-- Invariance of `F_2` under coordinate sign flips. -/
theorem conservedF2_sign_flip (δ x : Fin 3 → ℝ) (s0 s1 s2 : ℝ)
    (hs0 : s0 ^ 2 = 1) (hs2 : s2 ^ 2 = 1) :
    conservedF2 δ ![s0 * x 0, s1 * x 1, s2 * x 2] = conservedF2 δ x := by
  simp only [conservedF2_apply, cons_val_zero, cons_val, mul_pow, hs0, hs2, one_mul]

/-- Invariance of `F_3` under coordinate sign flips. -/
theorem conservedF3_sign_flip (δ x : Fin 3 → ℝ) (s0 s1 s2 : ℝ)
    (hs0 : s0 ^ 2 = 1) (hs1 : s1 ^ 2 = 1) :
    conservedF3 δ ![s0 * x 0, s1 * x 1, s2 * x 2] = conservedF3 δ x := by
  simp only [conservedF3_apply, cons_val_zero, cons_val_one, mul_pow, hs0, hs1, one_mul]

/-! ### Cylinders, quadrics, homogeneous bilinear forms, and pencil -/

/-- First conserved-quantity cylinder `C_1`. -/
def cylinder1 (δ : Fin 3 → ℝ) (F1 : ℝ) : Set (Fin 3 → ℝ) :=
  {x | δ 0 * δ 2 * x 1 ^ 2 - F1 * δ 0 * δ 1 * x 2 ^ 2 = 1 - F1}

/-- Definitional equality for `cylinder1`. -/
theorem cylinder1_def :
    cylinder1 = fun δ F1 ↦ {x | δ 0 * δ 2 * x 1 ^ 2 - F1 * δ 0 * δ 1 * x 2 ^ 2 = 1 - F1} := by
  rfl

/-- Membership characterization for `cylinder1`. -/
@[simp]
theorem mem_cylinder1_iff (δ : Fin 3 → ℝ) (F1 : ℝ) (x : Fin 3 → ℝ) :
    x ∈ cylinder1 δ F1 ↔ δ 0 * δ 2 * x 1 ^ 2 - F1 * δ 0 * δ 1 * x 2 ^ 2 = 1 - F1 := Iff.rfl

/-- Second conserved-quantity cylinder `C_2`. -/
def cylinder2 (δ : Fin 3 → ℝ) (F2 : ℝ) : Set (Fin 3 → ℝ) :=
  {x | -F2 * δ 1 * δ 2 * x 0 ^ 2 + δ 0 * δ 1 * x 2 ^ 2 = 1 - F2}

/-- Definitional equality for `cylinder2`. -/
theorem cylinder2_def :
    cylinder2 = fun δ F2 ↦ {x | -F2 * δ 1 * δ 2 * x 0 ^ 2 + δ 0 * δ 1 * x 2 ^ 2 = 1 - F2} := by
  rfl

/-- Membership characterization for `cylinder2`. -/
@[simp]
theorem mem_cylinder2_iff (δ : Fin 3 → ℝ) (F2 : ℝ) (x : Fin 3 → ℝ) :
    x ∈ cylinder2 δ F2 ↔ -F2 * δ 1 * δ 2 * x 0 ^ 2 + δ 0 * δ 1 * x 2 ^ 2 = 1 - F2 := Iff.rfl

/-- Third conserved-quantity cylinder `C_3`. -/
def cylinder3 (δ : Fin 3 → ℝ) (F3 : ℝ) : Set (Fin 3 → ℝ) :=
  {x | δ 1 * δ 2 * x 0 ^ 2 - F3 * δ 0 * δ 2 * x 1 ^ 2 = 1 - F3}

/-- Definitional equality for `cylinder3`. -/
theorem cylinder3_def :
    cylinder3 = fun δ F3 ↦ {x | δ 1 * δ 2 * x 0 ^ 2 - F3 * δ 0 * δ 2 * x 1 ^ 2 = 1 - F3} := by
  rfl

/-- Membership characterization for `cylinder3`. -/
@[simp]
theorem mem_cylinder3_iff (δ : Fin 3 → ℝ) (F3 : ℝ) (x : Fin 3 → ℝ) :
    x ∈ cylinder3 δ F3 ↔ δ 1 * δ 2 * x 0 ^ 2 - F3 * δ 0 * δ 2 * x 1 ^ 2 = 1 - F3 := Iff.rfl

/-- Axis-aligned affine quadric `{x | A x_0^2 + B x_1^2 + C x_2^2 + D = 0}` in `ℝ^3`. -/
def quadric (A B C D : ℝ) : Set (Fin 3 → ℝ) :=
  {x | A * x 0 ^ 2 + B * x 1 ^ 2 + C * x 2 ^ 2 + D = 0}

/-- Definitional equality for `quadric`. -/
theorem quadric_def :
    quadric = fun A B C D ↦ {x | A * x 0 ^ 2 + B * x 1 ^ 2 + C * x 2 ^ 2 + D = 0} := by rfl

/-- Membership characterization for `quadric`. -/
@[simp]
theorem mem_quadric_iff (A B C D : ℝ) (x : Fin 3 → ℝ) :
    x ∈ quadric A B C D ↔ A * x 0 ^ 2 + B * x 1 ^ 2 + C * x 2 ^ 2 + D = 0 := Iff.rfl

/-- Homogeneous lift `x ↦ (x_0, x_1, x_2, 1)` from `ℝ^3` to `ℝ^4`. -/
def homogLift (x : Fin 3 → ℝ) : Fin 4 → ℝ := ![x 0, x 1, x 2, 1]

/-- Definitional equality for `homogLift`. -/
theorem homogLift_def : homogLift = fun x ↦ ![x 0, x 1, x 2, 1] := by rfl

/-- Vector evaluation formula for `homogLift`. -/
theorem homogLift_apply (x : Fin 3 → ℝ) : homogLift x = ![x 0, x 1, x 2, 1] := by rfl

/-- Zeroth coordinate of `homogLift`. -/
@[simp] theorem homogLift_zero (x : Fin 3 → ℝ) : homogLift x 0 = x 0 := by rfl

/-- First coordinate of `homogLift`. -/
@[simp] theorem homogLift_one (x : Fin 3 → ℝ) : homogLift x 1 = x 1 := by rfl

/-- Second coordinate of `homogLift`. -/
@[simp] theorem homogLift_two (x : Fin 3 → ℝ) : homogLift x 2 = x 2 := by rfl

/-- Third coordinate of `homogLift`. -/
@[simp] theorem homogLift_three (x : Fin 3 → ℝ) : homogLift x 3 = 1 := by rfl

/-- Symmetric bilinear form on `ℝ^4` for the quadric `A x_0^2 + B x_1^2 + C x_2^2 + D`. -/
def quadricBilin (A B C D : ℝ) : LinearMap.BilinForm ℝ (Fin 4 → ℝ) :=
  LinearMap.mk₂ ℝ
    (fun u v ↦ A * u 0 * v 0 + B * u 1 * v 1 + C * u 2 * v 2 + D * u 3 * v 3)
    (fun u₁ u₂ v ↦ by simp only [Pi.add_apply]; ring)
    (fun r u v ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun u v₁ v₂ ↦ by simp only [Pi.add_apply]; ring)
    (fun r u v ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)

/-- Evaluation formula for `quadricBilin`. -/
@[simp]
theorem quadricBilin_apply (A B C D : ℝ) (u v : Fin 4 → ℝ) :
    quadricBilin A B C D u v =
      A * u 0 * v 0 + B * u 1 * v 1 + C * u 2 * v 2 + D * u 3 * v 3 := by rfl

/-- Symmetry of `quadricBilin`. -/
theorem quadricBilin_symm (A B C D : ℝ) (u v : Fin 4 → ℝ) :
    quadricBilin A B C D u v = quadricBilin A B C D v u := by
  simp only [quadricBilin_apply]; ring

/-- A point lies on `quadric A B C D` iff its homogeneous lift is isotropic for `quadricBilin`. -/
theorem mem_quadric_iff_quadricBilin (A B C D : ℝ) (x : Fin 3 → ℝ) :
    x ∈ quadric A B C D ↔ quadricBilin A B C D (homogLift x) (homogLift x) = 0 := by
  simp only [mem_quadric_iff, quadricBilin_apply, homogLift_zero, homogLift_one, homogLift_two,
    homogLift_three]
  constructor <;> intro h <;> linear_combination h

/-- Representation of `cylinder1` as a `quadric`. -/
theorem cylinder1_eq_quadric (δ : Fin 3 → ℝ) (F1 : ℝ) :
    cylinder1 δ F1 = quadric 0 (δ 0 * δ 2) (-F1 * δ 0 * δ 1) (-(1 - F1)) := by
  ext x; simp only [mem_cylinder1_iff, mem_quadric_iff]; constructor <;> intro h <;> linarith

/-- Representation of `cylinder2` as a `quadric`. -/
theorem cylinder2_eq_quadric (δ : Fin 3 → ℝ) (F2 : ℝ) :
    cylinder2 δ F2 = quadric (-F2 * δ 1 * δ 2) 0 (δ 0 * δ 1) (-(1 - F2)) := by
  ext x; simp only [mem_cylinder2_iff, mem_quadric_iff]; constructor <;> intro h <;> linarith

/-- Representation of `cylinder3` as a `quadric`. -/
theorem cylinder3_eq_quadric (δ : Fin 3 → ℝ) (F3 : ℝ) :
    cylinder3 δ F3 = quadric (δ 1 * δ 2) (-F3 * δ 0 * δ 2) 0 (-(1 - F3)) := by
  ext x; simp only [mem_cylinder3_iff, mem_quadric_iff]; constructor <;> intro h <;> linarith

/-- First quadratic coefficient `λ δ_2 δ_3` of the pencil quadric `C_1 + λ C_3`. -/
def pencilA (δ : Fin 3 → ℝ) (lam : ℝ) : ℝ := lam * δ 1 * δ 2

/-- Definitional equality for `pencilA`. -/
theorem pencilA_def : pencilA = fun δ lam ↦ lam * δ 1 * δ 2 := by rfl

/-- Evaluation formula for `pencilA`. -/
@[simp]
theorem pencilA_apply (δ : Fin 3 → ℝ) (lam : ℝ) : pencilA δ lam = lam * δ 1 * δ 2 := by rfl

/-- Second quadratic coefficient `(1 - λ F_3) δ_1 δ_3` of the pencil quadric `C_1 + λ C_3`. -/
def pencilB (δ : Fin 3 → ℝ) (F3 lam : ℝ) : ℝ := (1 - lam * F3) * δ 0 * δ 2

/-- Definitional equality for `pencilB`. -/
theorem pencilB_def : pencilB = fun δ F3 lam ↦ (1 - lam * F3) * δ 0 * δ 2 := by rfl

/-- Evaluation formula for `pencilB`. -/
@[simp]
theorem pencilB_apply (δ : Fin 3 → ℝ) (F3 lam : ℝ) :
    pencilB δ F3 lam = (1 - lam * F3) * δ 0 * δ 2 := by rfl

/-- Third quadratic coefficient `-F_1 δ_1 δ_2` of the pencil quadric `C_1 + λ C_3`. -/
def pencilC (δ : Fin 3 → ℝ) (F1 : ℝ) : ℝ := -F1 * δ 0 * δ 1

/-- Definitional equality for `pencilC`. -/
theorem pencilC_def : pencilC = fun δ F1 ↦ -F1 * δ 0 * δ 1 := by rfl

/-- Evaluation formula for `pencilC`. -/
@[simp] theorem pencilC_apply (δ : Fin 3 → ℝ) (F1 : ℝ) : pencilC δ F1 = -F1 * δ 0 * δ 1 := by rfl

/-- Constant coefficient `-(1 - F_1) - λ (1 - F_3)` of the pencil quadric `C_1 + λ C_3`. -/
def pencilD (F1 F3 lam : ℝ) : ℝ := -(1 - F1) - lam * (1 - F3)

/-- Definitional equality for `pencilD`. -/
theorem pencilD_def : pencilD = fun F1 F3 lam ↦ -(1 - F1) - lam * (1 - F3) := by rfl

/-- Evaluation formula for `pencilD`. -/
@[simp]
theorem pencilD_apply (F1 F3 lam : ℝ) : pencilD F1 F3 lam = -(1 - F1) - lam * (1 - F3) := by rfl

/-- The quadric `H = C_1 + λ C_3` in the pencil spanned by `C_1` and `C_3`. -/
def pencilQuadric (δ : Fin 3 → ℝ) (F1 F3 lam : ℝ) : Set (Fin 3 → ℝ) :=
  quadric (pencilA δ lam) (pencilB δ F3 lam) (pencilC δ F1) (pencilD F1 F3 lam)

/-- Definitional equality for `pencilQuadric`. -/
theorem pencilQuadric_def :
    pencilQuadric = fun δ F1 F3 lam ↦
      quadric (pencilA δ lam) (pencilB δ F3 lam) (pencilC δ F1) (pencilD F1 F3 lam) := by rfl

/-- Representation of `pencilQuadric` as an explicit `quadric`. -/
theorem pencilQuadric_eq_quadric (δ : Fin 3 → ℝ) (F1 F3 lam : ℝ) :
    pencilQuadric δ F1 F3 lam =
      quadric (pencilA δ lam) (pencilB δ F3 lam) (pencilC δ F1) (pencilD F1 F3 lam) := by rfl

/-- Membership characterization for `pencilQuadric`. -/
@[simp]
theorem mem_pencilQuadric_iff (δ : Fin 3 → ℝ) (F1 F3 lam : ℝ) (x : Fin 3 → ℝ) :
    x ∈ pencilQuadric δ F1 F3 lam ↔
      lam * δ 1 * δ 2 * x 0 ^ 2 + (1 - lam * F3) * δ 0 * δ 2 * x 1 ^ 2 +
        (-F1 * δ 0 * δ 1) * x 2 ^ 2 + (-(1 - F1) - lam * (1 - F3)) = 0 := Iff.rfl

/-- The bilinear form of `pencilQuadric` equals `B_{C_1} + λ B_{C_3}`. -/
theorem quadricBilin_pencil (δ : Fin 3 → ℝ) (F1 F3 lam : ℝ) :
    quadricBilin (pencilA δ lam) (pencilB δ F3 lam) (pencilC δ F1) (pencilD F1 F3 lam) =
      quadricBilin 0 (δ 0 * δ 2) (-F1 * δ 0 * δ 1) (-(1 - F1)) +
        lam • quadricBilin (δ 1 * δ 2) (-F3 * δ 0 * δ 2) 0 (-(1 - F3)) := by
  ext u v
  simp only [quadricBilin_apply, pencilA_apply, pencilB_apply, pencilC_apply, pencilD_apply,
    LinearMap.BilinForm.add_apply, LinearMap.smul_apply, smul_eq_mul]
  ring

/-- Any point lies on `cylinder1` with `F_1 = conservedF1 δ x`. -/
theorem mem_cylinder1_of_conserved {δ x : Fin 3 → ℝ} (h2 : 1 - δ 0 * δ 1 * x 2 ^ 2 ≠ 0) :
    x ∈ cylinder1 δ (conservedF1 δ x) := by
  simp only [mem_cylinder1_iff, conservedF1_apply]; field_simp [h2]; ring

/-- Any point lies on `cylinder2` with `F_2 = conservedF2 δ x`. -/
theorem mem_cylinder2_of_conserved {δ x : Fin 3 → ℝ} (h0 : 1 - δ 1 * δ 2 * x 0 ^ 2 ≠ 0) :
    x ∈ cylinder2 δ (conservedF2 δ x) := by
  simp only [mem_cylinder2_iff, conservedF2_apply]; field_simp [h0]; ring

/-- Any point lies on `cylinder3` with `F_3 = conservedF3 δ x`. -/
theorem mem_cylinder3_of_conserved {δ x : Fin 3 → ℝ} (h1 : 1 - δ 2 * δ 0 * x 1 ^ 2 ≠ 0) :
    x ∈ cylinder3 δ (conservedF3 δ x) := by
  simp only [mem_cylinder3_iff, conservedF3_apply]; field_simp [h1]; ring

/-- The base curve `C_1 ∩ C_3` is contained in `C_2` whenever `F_1 F_2 F_3 = 1`. -/
theorem cylinder1_inter_cylinder3_subset_cylinder2 {δ : Fin 3 → ℝ} {F1 F2 F3 : ℝ}
    (hprod : F1 * F2 * F3 = 1) :
    cylinder1 δ F1 ∩ cylinder3 δ F3 ⊆ cylinder2 δ F2 := by
  rintro x ⟨h1, h3⟩
  simp only [mem_cylinder1_iff, mem_cylinder2_iff, mem_cylinder3_iff] at h1 h3 ⊢
  linear_combination -F2 * F3 * h1 - F2 * h3 - (δ 0 * δ 1 * x 2 ^ 2 - 1) * hprod

/-- Every pencil quadric `C_1 + λ C_3` contains the base curve `C_1 ∩ C_3`. -/
theorem cylinder1_inter_cylinder3_subset_pencilQuadric (δ : Fin 3 → ℝ) (F1 F3 lam : ℝ) :
    cylinder1 δ F1 ∩ cylinder3 δ F3 ⊆ pencilQuadric δ F1 F3 lam := by
  rintro x ⟨h1, h3⟩
  simp only [mem_cylinder1_iff, mem_cylinder3_iff, mem_pencilQuadric_iff] at h1 h3 ⊢
  linear_combination h1 + lam * h3

/-- `discreteEulerTop δ` preserves `cylinder1 δ F1` wherever `detDenom δ x ≠ 0`. -/
theorem discreteEulerTop_mem_cylinder1 {δ x : Fin 3 → ℝ} {F1 : ℝ}
    (hx : x ∈ cylinder1 δ F1) (hD : detDenom δ x ≠ 0) :
    discreteEulerTop δ x ∈ cylinder1 δ F1 := by
  rw [mem_cylinder1_iff] at hx ⊢
  have h1 := one_sub_mul_discreteEulerTop_one_sq hD
  have h2 := one_sub_mul_discreteEulerTop_two_sq hD
  linear_combination -h1 + F1 * h2 + detFactor δ x / detDenom δ x ^ 2 * hx

/-- `discreteEulerTop δ` preserves `cylinder2 δ F2` wherever `detDenom δ x ≠ 0`. -/
theorem discreteEulerTop_mem_cylinder2 {δ x : Fin 3 → ℝ} {F2 : ℝ}
    (hx : x ∈ cylinder2 δ F2) (hD : detDenom δ x ≠ 0) :
    discreteEulerTop δ x ∈ cylinder2 δ F2 := by
  rw [mem_cylinder2_iff] at hx ⊢
  have h0 := one_sub_mul_discreteEulerTop_zero_sq hD
  have h2 := one_sub_mul_discreteEulerTop_two_sq hD
  linear_combination -h2 + F2 * h0 + detFactor δ x / detDenom δ x ^ 2 * hx

/-- `discreteEulerTop δ` preserves `cylinder3 δ F3` wherever `detDenom δ x ≠ 0`. -/
theorem discreteEulerTop_mem_cylinder3 {δ x : Fin 3 → ℝ} {F3 : ℝ}
    (hx : x ∈ cylinder3 δ F3) (hD : detDenom δ x ≠ 0) :
    discreteEulerTop δ x ∈ cylinder3 δ F3 := by
  rw [mem_cylinder3_iff] at hx ⊢
  have h0 := one_sub_mul_discreteEulerTop_zero_sq hD
  have h1 := one_sub_mul_discreteEulerTop_one_sq hD
  linear_combination -h0 + F3 * h1 + detFactor δ x / detDenom δ x ^ 2 * hx

/-! ### Standing sign assumption and Case (a) / Case (b) bounds -/

/-- Standing sign condition `δ_1 < 0`, `δ_2 > 0`, `δ_3 < 0`. -/
def HasStandardSigns (δ : Fin 3 → ℝ) : Prop := δ 0 < 0 ∧ 0 < δ 1 ∧ δ 2 < 0

/-- Definitional equality for `HasStandardSigns`. -/
theorem hasStandardSigns_def : HasStandardSigns = fun δ ↦ δ 0 < 0 ∧ 0 < δ 1 ∧ δ 2 < 0 := by rfl

/-- Characterization of `HasStandardSigns`. -/
@[simp]
theorem hasStandardSigns_iff (δ : Fin 3 → ℝ) :
    HasStandardSigns δ ↔ δ 0 < 0 ∧ 0 < δ 1 ∧ δ 2 < 0 := Iff.rfl

/-- Sum-of-squares decomposition of `detDenom`. -/
theorem detDenom_eq_sum_of_squares (δ x : Fin 3 → ℝ) :
    detDenom δ x =
      (1 - δ 0 * δ 2 * x 1 ^ 2) * (1 - δ 0 * δ 1 * x 2 ^ 2) -
        δ 1 * δ 2 * (x 0 + δ 0 * x 1 * x 2) ^ 2 := by
  simp only [detDenom_apply]; ring

/-- Sum-of-squares decomposition of `detFactor`. -/
theorem detFactor_eq_sum_of_squares (δ x : Fin 3 → ℝ) :
    detFactor δ x =
      (1 - δ 0 * δ 2 * x 1 ^ 2) ^ 2 +
        (δ 1 * δ 2 * x 0 ^ 2 - δ 0 * δ 1 * x 2 ^ 2) ^ 2 -
        2 * δ 1 * δ 2 * (x 0 + δ 0 * x 1 * x 2) ^ 2 -
        2 * δ 0 * δ 1 * (x 2 + δ 2 * x 0 * x 1) ^ 2 := by
  simp only [detFactor_apply]; ring

/-- Under `HasStandardSigns δ` and `1 - δ_1 δ_3 x_2^2 > 0`, `detDenom δ x > 0`. -/
theorem detDenom_pos_of_standardSigns {δ x : Fin 3 → ℝ} (hδ : HasStandardSigns δ)
    (h1 : 0 < 1 - δ 0 * δ 2 * x 1 ^ 2) : 0 < detDenom δ x := by
  rcases hδ with ⟨hδ0, hδ1, hδ2⟩
  rw [detDenom_eq_sum_of_squares]
  have h12 : 0 < -(δ 1 * δ 2) := by nlinarith
  have h01 : 0 < -(δ 0 * δ 1) := by nlinarith
  have hw : 1 ≤ 1 - δ 0 * δ 1 * x 2 ^ 2 := by nlinarith [sq_nonneg (x 2)]
  have hterm : 0 ≤ -(δ 1 * δ 2) * (x 0 + δ 0 * x 1 * x 2) ^ 2 := by positivity
  nlinarith

/-- Under `HasStandardSigns δ` and `1 - δ_1 δ_3 x_2^2 > 0`, `detFactor δ x > 0`. -/
theorem detFactor_pos_of_standardSigns {δ x : Fin 3 → ℝ} (hδ : HasStandardSigns δ)
    (h1 : 0 < 1 - δ 0 * δ 2 * x 1 ^ 2) : 0 < detFactor δ x := by
  rcases hδ with ⟨hδ0, hδ1, hδ2⟩
  rw [detFactor_eq_sum_of_squares]
  have h12 : 0 < -(δ 1 * δ 2) := by nlinarith
  have h01 : 0 < -(δ 0 * δ 1) := by nlinarith
  have hsq1 : 0 < (1 - δ 0 * δ 2 * x 1 ^ 2) ^ 2 := sq_pos_of_pos h1
  have hsq2 : 0 ≤ (δ 1 * δ 2 * x 0 ^ 2 - δ 0 * δ 1 * x 2 ^ 2) ^ 2 := sq_nonneg _
  have hsq3 : 0 ≤ -(δ 1 * δ 2) * (x 0 + δ 0 * x 1 * x 2) ^ 2 := by positivity
  have hsq4 : 0 ≤ -(δ 0 * δ 1) * (x 2 + δ 2 * x 0 * x 1) ^ 2 := by positivity
  linarith

/-- The physical domain `0 < 1 - δ_1 δ_3 x_2^2` is invariant under `discreteEulerTop δ`. -/
theorem one_sub_mul_discreteEulerTop_one_sq_pos {δ x : Fin 3 → ℝ} (hδ : HasStandardSigns δ)
    (h1 : 0 < 1 - δ 0 * δ 2 * x 1 ^ 2) :
    0 < 1 - δ 0 * δ 2 * discreteEulerTop δ x 1 ^ 2 := by
  have hD : 0 < detDenom δ x := detDenom_pos_of_standardSigns hδ h1
  have hQ : 0 < detFactor δ x := detFactor_pos_of_standardSigns hδ h1
  have heq := one_sub_mul_discreteEulerTop_one_sq hD.ne'
  have h1' : 0 < 1 - δ 2 * δ 0 * x 1 ^ 2 := by linarith
  have hpos : 0 < 1 - δ 2 * δ 0 * discreteEulerTop δ x 1 ^ 2 := by rw [heq]; positivity
  linarith

/-- Under `HasStandardSigns δ` and `1 - δ_1 δ_3 x_2^2 > 0`, the conserved quantities satisfy
`0 < F_1 ≤ 1`, `1 ≤ F_3`, `0 < F_2`, strict inequalities off the coordinate axes, and the
Case (a) / Case (b) equivalences `F_2 > 1 ↔ F_1 < F_3⁻¹` and `F_2 < 1 ↔ F_3⁻¹ < F_1`. -/
theorem conservedF_bounds_of_standardSigns {δ x : Fin 3 → ℝ} (hδ : HasStandardSigns δ)
    (h1 : 0 < 1 - δ 0 * δ 2 * x 1 ^ 2) :
    0 < conservedF1 δ x ∧
    conservedF1 δ x ≤ 1 ∧
    (x 1 ≠ 0 ∨ x 2 ≠ 0 → conservedF1 δ x < 1) ∧
    1 ≤ conservedF3 δ x ∧
    (x 0 ≠ 0 ∨ x 1 ≠ 0 → 1 < conservedF3 δ x) ∧
    0 < conservedF2 δ x ∧
    (1 < conservedF2 δ x ↔ conservedF1 δ x < (conservedF3 δ x)⁻¹) ∧
    (conservedF2 δ x < 1 ↔ (conservedF3 δ x)⁻¹ < conservedF1 δ x) := by
  rcases hδ with ⟨hδ0, hδ1, hδ2⟩
  have h02 : 0 < δ 0 * δ 2 := by nlinarith
  have h12 : 0 < -(δ 1 * δ 2) := by nlinarith
  have h01 : 0 < -(δ 0 * δ 1) := by nlinarith
  have hd0 : 0 < 1 - δ 1 * δ 2 * x 0 ^ 2 := by nlinarith [sq_nonneg (x 0)]
  have hd1 : 0 < 1 - δ 2 * δ 0 * x 1 ^ 2 := by linarith
  have hd2 : 0 < 1 - δ 0 * δ 1 * x 2 ^ 2 := by nlinarith [sq_nonneg (x 2)]
  have hF1_pos : 0 < conservedF1 δ x := div_pos hd1 hd2
  have hF2_pos : 0 < conservedF2 δ x := div_pos hd2 hd0
  have hF3_pos : 0 < conservedF3 δ x := div_pos hd0 hd1
  have hF1_le : conservedF1 δ x ≤ 1 := by
    rw [conservedF1_apply, div_le_one hd2]; nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)]
  have hF1_lt : x 1 ≠ 0 ∨ x 2 ≠ 0 → conservedF1 δ x < 1 := by
    intro hne; rw [conservedF1_apply, div_lt_one hd2]
    rcases hne with hx1 | hx2
    · nlinarith [sq_pos_of_ne_zero hx1, sq_nonneg (x 2)]
    · nlinarith [sq_nonneg (x 1), sq_pos_of_ne_zero hx2]
  have hF3_ge : 1 ≤ conservedF3 δ x := by
    rw [conservedF3_apply, one_le_div hd1]; nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  have hF3_gt : x 0 ≠ 0 ∨ x 1 ≠ 0 → 1 < conservedF3 δ x := by
    intro hne; rw [conservedF3_apply, one_lt_div hd1]
    rcases hne with hx0 | hx1
    · nlinarith [sq_pos_of_ne_zero hx0, sq_nonneg (x 1)]
    · nlinarith [sq_nonneg (x 0), sq_pos_of_ne_zero hx1]
  have hprod := conservedF_prod_eq_one hd0.ne' hd1.ne' hd2.ne'
  have hF2_eq : conservedF2 δ x = (conservedF1 δ x * conservedF3 δ x)⁻¹ :=
    eq_inv_of_mul_eq_one_left (by linarith)
  have hcase_a : 1 < conservedF2 δ x ↔ conservedF1 δ x < (conservedF3 δ x)⁻¹ := by
    rw [hF2_eq, one_lt_inv_iff₀, inv_eq_one_div, lt_div_iff₀ hF3_pos]
    exact ⟨fun h ↦ by linarith [h.2], fun h ↦ ⟨mul_pos hF1_pos hF3_pos, by linarith⟩⟩
  have hcase_b : conservedF2 δ x < 1 ↔ (conservedF3 δ x)⁻¹ < conservedF1 δ x := by
    rw [hF2_eq, inv_lt_one_iff₀, inv_eq_one_div, div_lt_iff₀ hF3_pos]
    exact ⟨fun h ↦ h.elim (fun h' ↦ by linarith [mul_pos hF1_pos hF3_pos]) (fun h' ↦ by linarith),
      fun h ↦ Or.inr (by linarith)⟩
  exact ⟨hF1_pos, hF1_le, hF1_lt, hF3_ge, hF3_gt, hF2_pos, hcase_a, hcase_b⟩

end Papers.arxiv_2206_12003
