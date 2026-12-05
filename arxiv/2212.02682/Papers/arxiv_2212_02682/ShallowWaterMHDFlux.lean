module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alina Chertock, Alexander Kurganov, Michael
   Redle, Kailiang Wu, "A New Locally Divergence-Free Path-Conservative Central-Upwind Scheme
   for Ideal and Shallow Water Magnetohydrodynamics", arXiv:2212.02682,
   https://arxiv.org/abs/2212.02682, DOI: https://doi.org/10.1137/22m1539009. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Mul

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# States, Fluxes, and Nonconservative Matrices for 2D Shallow Water MHD

Formalization of the 7-component conservative and reconstruction state vectors, rotational
$x \leftrightarrow y$ involution, physical fluxes, and Godunov–Powell nonconservative matrices
for two-dimensional shallow water
magnetohydrodynamics (SWMHD) from Chertock, Kurganov, Redle, and Wu (`arXiv:2212.02682v1`) under
standard Lean axioms.

## Main declarations

- `swmhdVelU`, `swmhdVelV`, `swmhdMagA`, `swmhdMagB`, `swmhdToPrim`, `swmhdOfPrim`,
  `swmhdToPrim_swmhdOfPrim`, `swmhdOfPrim_swmhdToPrim`, `swmhdSwapXY`.
- `swmhdFluxX`, `swmhdFluxY`, `swmhdFluxY_eq_swapXY`, `swmhdFluxX_eq_swapXY`,
  `swmhdFluxX_five_add_six`, `swmhdFluxY_five_add_six`.
- `swmhdNonconsQ`, `swmhdNonconsR`, `swmhdNonconsQ_mulVec_zero`..`six`,
  `swmhdNonconsR_mulVec_zero`..`six`.

## Source correspondence

- `main.tex` lines 901–929 and 940–948 (`arXiv:2212.02682v1`):
  `\label{3.8}`, `\label{sec321}`.

## Formalization Notes

- In `\label{3.8}` (`main.tex` line 910, `arXiv:2212.02682v1`), the second entry of $\bm F(\bm U)$
  prints $h u^2 + \frac{g}{2} g h^2 - h a^2$ instead of $h u^2 + \frac{g}{2} h^2 - h a^2$;
  `swmhdFluxX` uses `(g / 2) * h ^ 2`.
-/


@[expose] public section

noncomputable section

namespace Papers.arxiv_2212_02682

open scoped Matrix

section StatesAndFluxes

/-- Fluid $x$-velocity $u = (h u) / h$ from conservative SWMHD state `U` (default `0` if `U 0 = 0`).
-/
def swmhdVelU (U : Fin 7 → ℝ) : ℝ := U 1 / U 0
theorem swmhdVelU_def (U : Fin 7 → ℝ) : swmhdVelU U = U 1 / U 0 := rfl

/-- Fluid $y$-velocity $v = (h v) / h$ from conservative SWMHD state `U` (default `0` if `U 0 = 0`).
-/
def swmhdVelV (U : Fin 7 → ℝ) : ℝ := U 2 / U 0
theorem swmhdVelV_def (U : Fin 7 → ℝ) : swmhdVelV U = U 2 / U 0 := rfl

/-- Reduced magnetic $x$-component $a = (h a) / h$ from conservative state `U`. -/
def swmhdMagA (U : Fin 7 → ℝ) : ℝ := U 3 / U 0
theorem swmhdMagA_def (U : Fin 7 → ℝ) : swmhdMagA U = U 3 / U 0 := rfl

/-- Reduced magnetic $y$-component $b = (h b) / h$ from conservative state `U`. -/
def swmhdMagB (U : Fin 7 → ℝ) : ℝ := U 4 / U 0
theorem swmhdMagB_def (U : Fin 7 → ℝ) : swmhdMagB U = U 4 / U 0 := rfl

/-- Conversion from conservative state $(h, h u, h v, h a, h b, A, B)$ to reconstruction state
$(h, u, v, h a, h b, A, B)$. -/
def swmhdToPrim (U : Fin 7 → ℝ) : Fin 7 → ℝ :=
  ![U 0, U 1 / U 0, U 2 / U 0, U 3, U 4, U 5, U 6]
theorem swmhdToPrim_def (U : Fin 7 → ℝ) :
    swmhdToPrim U = ![U 0, U 1 / U 0, U 2 / U 0, U 3, U 4, U 5, U 6] := rfl

@[simp, grind =] theorem swmhdToPrim_zero (U : Fin 7 → ℝ) : swmhdToPrim U 0 = U 0 := rfl
@[simp, grind =] theorem swmhdToPrim_one (U : Fin 7 → ℝ) : swmhdToPrim U 1 = U 1 / U 0 := rfl
@[simp, grind =] theorem swmhdToPrim_two (U : Fin 7 → ℝ) : swmhdToPrim U 2 = U 2 / U 0 := rfl
@[simp, grind =] theorem swmhdToPrim_three (U : Fin 7 → ℝ) : swmhdToPrim U 3 = U 3 := rfl
@[simp, grind =] theorem swmhdToPrim_four (U : Fin 7 → ℝ) : swmhdToPrim U 4 = U 4 := rfl
@[simp, grind =] theorem swmhdToPrim_five (U : Fin 7 → ℝ) : swmhdToPrim U 5 = U 5 := rfl
@[simp, grind =] theorem swmhdToPrim_six (U : Fin 7 → ℝ) : swmhdToPrim U 6 = U 6 := rfl

/-- Conversion from reconstruction state $(h, u, v, h a, h b, A, B)$ to conservative state
$(h, h u, h v, h a, h b, A, B)$. -/
def swmhdOfPrim (W : Fin 7 → ℝ) : Fin 7 → ℝ :=
  ![W 0, W 0 * W 1, W 0 * W 2, W 3, W 4, W 5, W 6]
theorem swmhdOfPrim_def (W : Fin 7 → ℝ) :
    swmhdOfPrim W = ![W 0, W 0 * W 1, W 0 * W 2, W 3, W 4, W 5, W 6] := rfl

@[simp, grind =] theorem swmhdOfPrim_zero (W : Fin 7 → ℝ) : swmhdOfPrim W 0 = W 0 := rfl
@[simp, grind =] theorem swmhdOfPrim_one (W : Fin 7 → ℝ) : swmhdOfPrim W 1 = W 0 * W 1 := rfl
@[simp, grind =] theorem swmhdOfPrim_two (W : Fin 7 → ℝ) : swmhdOfPrim W 2 = W 0 * W 2 := rfl
@[simp, grind =] theorem swmhdOfPrim_three (W : Fin 7 → ℝ) : swmhdOfPrim W 3 = W 3 := rfl
@[simp, grind =] theorem swmhdOfPrim_four (W : Fin 7 → ℝ) : swmhdOfPrim W 4 = W 4 := rfl
@[simp, grind =] theorem swmhdOfPrim_five (W : Fin 7 → ℝ) : swmhdOfPrim W 5 = W 5 := rfl
@[simp, grind =] theorem swmhdOfPrim_six (W : Fin 7 → ℝ) : swmhdOfPrim W 6 = W 6 := rfl

/-- Left-inverse round-trip: `swmhdToPrim (swmhdOfPrim W) = W` whenever `W 0 ≠ 0`. -/
theorem swmhdToPrim_swmhdOfPrim {W : Fin 7 → ℝ} (hW : W 0 ≠ 0) :
    swmhdToPrim (swmhdOfPrim W) = W := by
  ext i; fin_cases i <;> simp [mul_div_cancel_left₀ _ hW]

/-- Right-inverse round-trip: `swmhdOfPrim (swmhdToPrim U) = U` whenever `U 0 ≠ 0`. -/
theorem swmhdOfPrim_swmhdToPrim {U : Fin 7 → ℝ} (hU : U 0 ≠ 0) :
    swmhdOfPrim (swmhdToPrim U) = U := by
  ext i; fin_cases i <;> simp [mul_div_cancel₀ _ hU]

theorem swmhdVelU_swmhdOfPrim {W : Fin 7 → ℝ} (hW : W 0 ≠ 0) :
    swmhdVelU (swmhdOfPrim W) = W 1 := by
  rw [swmhdVelU_def, swmhdOfPrim_one, swmhdOfPrim_zero, mul_div_cancel_left₀ _ hW]

theorem swmhdVelV_swmhdOfPrim {W : Fin 7 → ℝ} (hW : W 0 ≠ 0) :
    swmhdVelV (swmhdOfPrim W) = W 2 := by
  rw [swmhdVelV_def, swmhdOfPrim_two, swmhdOfPrim_zero, mul_div_cancel_left₀ _ hW]

@[simp, grind =] theorem swmhdMagA_swmhdOfPrim (W : Fin 7 → ℝ) :
    swmhdMagA (swmhdOfPrim W) = W 3 / W 0 := rfl
@[simp, grind =] theorem swmhdMagB_swmhdOfPrim (W : Fin 7 → ℝ) :
    swmhdMagB (swmhdOfPrim W) = W 4 / W 0 := rfl

/-- Spatial reflection $(h, h u, h v, h a, h b, A, B) \mapsto (h, h v, h u, h b, h a, B, A)$. -/
def swmhdSwapXY (U : Fin 7 → ℝ) : Fin 7 → ℝ := ![U 0, U 2, U 1, U 4, U 3, U 6, U 5]
theorem swmhdSwapXY_def (U : Fin 7 → ℝ) :
    swmhdSwapXY U = ![U 0, U 2, U 1, U 4, U 3, U 6, U 5] := rfl

@[simp, grind =] theorem swmhdSwapXY_zero (U : Fin 7 → ℝ) : swmhdSwapXY U 0 = U 0 := rfl
@[simp, grind =] theorem swmhdSwapXY_one (U : Fin 7 → ℝ) : swmhdSwapXY U 1 = U 2 := rfl
@[simp, grind =] theorem swmhdSwapXY_two (U : Fin 7 → ℝ) : swmhdSwapXY U 2 = U 1 := rfl
@[simp, grind =] theorem swmhdSwapXY_three (U : Fin 7 → ℝ) : swmhdSwapXY U 3 = U 4 := rfl
@[simp, grind =] theorem swmhdSwapXY_four (U : Fin 7 → ℝ) : swmhdSwapXY U 4 = U 3 := rfl
@[simp, grind =] theorem swmhdSwapXY_five (U : Fin 7 → ℝ) : swmhdSwapXY U 5 = U 6 := rfl
@[simp, grind =] theorem swmhdSwapXY_six (U : Fin 7 → ℝ) : swmhdSwapXY U 6 = U 5 := rfl
@[simp, grind =] theorem swmhdSwapXY_swmhdSwapXY (U : Fin 7 → ℝ) :
    swmhdSwapXY (swmhdSwapXY U) = U := by ext i; fin_cases i <;> rfl

/-- Repaired 7-component $x$-directional physical flux $\bm F(g, u_y, \bm U)$ (`(g / 2) * h ^ 2`
hydrostatic pressure term). -/
def swmhdFluxX (g uy : ℝ) (U : Fin 7 → ℝ) : Fin 7 → ℝ :=
  let u := swmhdVelU U; let v := swmhdVelV U; let a := swmhdMagA U; let b := swmhdMagB U
  ![U 1, U 0 * u ^ 2 + (g / 2) * U 0 ^ 2 - U 0 * a ^ 2, U 0 * u * v - U 0 * a * b,
    0, U 4 * u - U 3 * v, u * U 5 - U 4 * uy, u * U 6 + U 4 * uy]

theorem swmhdFluxX_def (g uy : ℝ) (U : Fin 7 → ℝ) :
    swmhdFluxX g uy U =
      ![U 1, U 0 * (swmhdVelU U) ^ 2 + (g / 2) * U 0 ^ 2 - U 0 * (swmhdMagA U) ^ 2,
        U 0 * swmhdVelU U * swmhdVelV U - U 0 * swmhdMagA U * swmhdMagB U, 0,
        U 4 * swmhdVelU U - U 3 * swmhdVelV U,
        swmhdVelU U * U 5 - U 4 * uy, swmhdVelU U * U 6 + U 4 * uy] := rfl

@[simp, grind =] theorem swmhdFluxX_zero (g uy : ℝ) (U : Fin 7 → ℝ) :
    swmhdFluxX g uy U 0 = U 1 := rfl
@[simp, grind =] theorem swmhdFluxX_one (g uy : ℝ) (U : Fin 7 → ℝ) :
    swmhdFluxX g uy U 1 = U 0 * (U 1 / U 0) ^ 2 + (g / 2) * U 0 ^ 2 - U 0 * (U 3 / U 0) ^ 2 := rfl
@[simp, grind =] theorem swmhdFluxX_two (g uy : ℝ) (U : Fin 7 → ℝ) :
    swmhdFluxX g uy U 2 = U 0 * (U 1 / U 0) * (U 2 / U 0) - U 0 * (U 3 / U 0) * (U 4 / U 0) := rfl
@[simp, grind =] theorem swmhdFluxX_three (g uy : ℝ) (U : Fin 7 → ℝ) :
    swmhdFluxX g uy U 3 = 0 := rfl
@[simp, grind =] theorem swmhdFluxX_four (g uy : ℝ) (U : Fin 7 → ℝ) :
    swmhdFluxX g uy U 4 = U 4 * (U 1 / U 0) - U 3 * (U 2 / U 0) := rfl
@[simp, grind =] theorem swmhdFluxX_five (g uy : ℝ) (U : Fin 7 → ℝ) :
    swmhdFluxX g uy U 5 = (U 1 / U 0) * U 5 - U 4 * uy := rfl
@[simp, grind =] theorem swmhdFluxX_six (g uy : ℝ) (U : Fin 7 → ℝ) :
    swmhdFluxX g uy U 6 = (U 1 / U 0) * U 6 + U 4 * uy := rfl

/-- 7-component $y$-directional physical flux $\bm G(g, v_x, \bm U)$. -/
def swmhdFluxY (g vx : ℝ) (U : Fin 7 → ℝ) : Fin 7 → ℝ :=
  let u := swmhdVelU U; let v := swmhdVelV U; let a := swmhdMagA U; let b := swmhdMagB U
  ![U 2, U 0 * u * v - U 0 * a * b, U 0 * v ^ 2 + (g / 2) * U 0 ^ 2 - U 0 * b ^ 2,
    U 3 * v - U 4 * u, 0, v * U 5 + U 3 * vx, v * U 6 - U 3 * vx]

theorem swmhdFluxY_def (g vx : ℝ) (U : Fin 7 → ℝ) :
    swmhdFluxY g vx U =
      ![U 2, U 0 * swmhdVelU U * swmhdVelV U - U 0 * swmhdMagA U * swmhdMagB U,
        U 0 * (swmhdVelV U) ^ 2 + (g / 2) * U 0 ^ 2 - U 0 * (swmhdMagB U) ^ 2,
        U 3 * swmhdVelV U - U 4 * swmhdVelU U, 0,
        swmhdVelV U * U 5 + U 3 * vx, swmhdVelV U * U 6 - U 3 * vx] := rfl

@[simp, grind =] theorem swmhdFluxY_zero (g vx : ℝ) (U : Fin 7 → ℝ) :
    swmhdFluxY g vx U 0 = U 2 := rfl
@[simp, grind =] theorem swmhdFluxY_one (g vx : ℝ) (U : Fin 7 → ℝ) :
    swmhdFluxY g vx U 1 = U 0 * (U 1 / U 0) * (U 2 / U 0) - U 0 * (U 3 / U 0) * (U 4 / U 0) := rfl
@[simp, grind =] theorem swmhdFluxY_two (g vx : ℝ) (U : Fin 7 → ℝ) :
    swmhdFluxY g vx U 2 = U 0 * (U 2 / U 0) ^ 2 + (g / 2) * U 0 ^ 2 - U 0 * (U 4 / U 0) ^ 2 := rfl
@[simp, grind =] theorem swmhdFluxY_three (g vx : ℝ) (U : Fin 7 → ℝ) :
    swmhdFluxY g vx U 3 = U 3 * (U 2 / U 0) - U 4 * (U 1 / U 0) := rfl
@[simp, grind =] theorem swmhdFluxY_four (g vx : ℝ) (U : Fin 7 → ℝ) : swmhdFluxY g vx U 4 = 0 := rfl
@[simp, grind =] theorem swmhdFluxY_five (g vx : ℝ) (U : Fin 7 → ℝ) :
    swmhdFluxY g vx U 5 = (U 2 / U 0) * U 5 + U 3 * vx := rfl
@[simp, grind =] theorem swmhdFluxY_six (g vx : ℝ) (U : Fin 7 → ℝ) :
    swmhdFluxY g vx U 6 = (U 2 / U 0) * U 6 - U 3 * vx := rfl

/-- Rotational $x \leftrightarrow y$ symmetry relating `swmhdFluxY` and `swmhdFluxX`. -/
theorem swmhdFluxY_eq_swapXY (g vx : ℝ) (U : Fin 7 → ℝ) :
    swmhdFluxY g vx U = swmhdSwapXY (swmhdFluxX g vx (swmhdSwapXY U)) := by
  ext i; fin_cases i <;> simp [mul_comm, mul_left_comm, mul_assoc]

/-- Rotational $x \leftrightarrow y$ symmetry expressing `swmhdFluxX` via `swmhdFluxY`. -/
theorem swmhdFluxX_eq_swapXY (g uy : ℝ) (U : Fin 7 → ℝ) :
    swmhdFluxX g uy U = swmhdSwapXY (swmhdFluxY g uy (swmhdSwapXY U)) := by
  rw [swmhdFluxY_eq_swapXY, swmhdSwapXY_swmhdSwapXY, swmhdSwapXY_swmhdSwapXY]

/-- Exact divergence-flux cancellation in $x$: `F_6 + F_7 = u (A + B)`. -/
theorem swmhdFluxX_five_add_six (g uy : ℝ) (U : Fin 7 → ℝ) :
    swmhdFluxX g uy U 5 + swmhdFluxX g uy U 6 = (U 1 / U 0) * (U 5 + U 6) := by
  simp only [swmhdFluxX_five, swmhdFluxX_six]; ring

/-- Exact divergence-flux cancellation in $y$: `G_6 + G_7 = v (A + B)`. -/
theorem swmhdFluxY_five_add_six (g vx : ℝ) (U : Fin 7 → ℝ) :
    swmhdFluxY g vx U 5 + swmhdFluxY g vx U 6 = (U 2 / U 0) * (U 5 + U 6) := by
  simp only [swmhdFluxY_five, swmhdFluxY_six]; ring

/-- 7-component $x$-directional Godunov–Powell nonconservative matrix $Q(\bm U)$, nonzero only in
column `3` at rows `1..4` with entries `(-a, -b, -u, -v)`. -/
def swmhdNonconsQ (U : Fin 7 → ℝ) : Matrix (Fin 7) (Fin 7) ℝ := Matrix.of fun i j ↦
  if j = 3 then if i = 1 then -swmhdMagA U else if i = 2 then -swmhdMagB U
    else if i = 3 then -swmhdVelU U else if i = 4 then -swmhdVelV U else 0 else 0

theorem swmhdNonconsQ_def (U : Fin 7 → ℝ) : swmhdNonconsQ U = Matrix.of fun i j ↦
    if j = 3 then if i = 1 then -swmhdMagA U else if i = 2 then -swmhdMagB U
      else if i = 3 then -swmhdVelU U else if i = 4 then -swmhdVelV U else 0 else 0 := rfl

@[simp, grind =] theorem swmhdNonconsQ_apply (U : Fin 7 → ℝ) (i j : Fin 7) :
    swmhdNonconsQ U i j = if j = 3 then if i = 1 then -swmhdMagA U else if i = 2 then -swmhdMagB U
      else if i = 3 then -swmhdVelU U else if i = 4 then -swmhdVelV U else 0 else 0 := rfl

/-- 7-component $y$-directional Godunov–Powell nonconservative matrix $R(\bm U)$, nonzero only in
column `4` at rows `1..4` with entries `(-a, -b, -u, -v)`. -/
def swmhdNonconsR (U : Fin 7 → ℝ) : Matrix (Fin 7) (Fin 7) ℝ := Matrix.of fun i j ↦
  if j = 4 then if i = 1 then -swmhdMagA U else if i = 2 then -swmhdMagB U
    else if i = 3 then -swmhdVelU U else if i = 4 then -swmhdVelV U else 0 else 0

theorem swmhdNonconsR_def (U : Fin 7 → ℝ) : swmhdNonconsR U = Matrix.of fun i j ↦
    if j = 4 then if i = 1 then -swmhdMagA U else if i = 2 then -swmhdMagB U
      else if i = 3 then -swmhdVelU U else if i = 4 then -swmhdVelV U else 0 else 0 := rfl

@[simp, grind =] theorem swmhdNonconsR_apply (U : Fin 7 → ℝ) (i j : Fin 7) :
    swmhdNonconsR U i j = if j = 4 then if i = 1 then -swmhdMagA U else if i = 2 then -swmhdMagB U
      else if i = 3 then -swmhdVelU U else if i = 4 then -swmhdVelV U else 0 else 0 := rfl

@[simp, grind =] theorem swmhdNonconsQ_mulVec_zero (U V : Fin 7 → ℝ) :
    (swmhdNonconsQ U *ᵥ V) 0 = 0 := by simp [Matrix.mulVec, dotProduct]
@[simp, grind =] theorem swmhdNonconsQ_mulVec_one (U V : Fin 7 → ℝ) : (swmhdNonconsQ U *ᵥ V) 1 =
    -(U 3 / U 0) * V 3 := by simp [Matrix.mulVec, dotProduct, swmhdMagA_def]
@[simp, grind =] theorem swmhdNonconsQ_mulVec_two (U V : Fin 7 → ℝ) : (swmhdNonconsQ U *ᵥ V) 2 =
    -(U 4 / U 0) * V 3 := by simp [Matrix.mulVec, dotProduct, swmhdMagB_def]
@[simp, grind =] theorem swmhdNonconsQ_mulVec_three (U V : Fin 7 → ℝ) : (swmhdNonconsQ U *ᵥ V) 3 =
    -(U 1 / U 0) * V 3 := by simp [Matrix.mulVec, dotProduct, swmhdVelU_def]
@[simp, grind =] theorem swmhdNonconsQ_mulVec_four (U V : Fin 7 → ℝ) : (swmhdNonconsQ U *ᵥ V) 4 =
    -(U 2 / U 0) * V 3 := by simp [Matrix.mulVec, dotProduct, swmhdVelV_def]
@[simp, grind =] theorem swmhdNonconsQ_mulVec_five (U V : Fin 7 → ℝ) :
    (swmhdNonconsQ U *ᵥ V) 5 = 0 := by simp [Matrix.mulVec, dotProduct]
@[simp, grind =] theorem swmhdNonconsQ_mulVec_six (U V : Fin 7 → ℝ) :
    (swmhdNonconsQ U *ᵥ V) 6 = 0 := by simp [Matrix.mulVec, dotProduct]

@[simp, grind =] theorem swmhdNonconsR_mulVec_zero (U V : Fin 7 → ℝ) :
    (swmhdNonconsR U *ᵥ V) 0 = 0 := by simp [Matrix.mulVec, dotProduct]
@[simp, grind =] theorem swmhdNonconsR_mulVec_one (U V : Fin 7 → ℝ) : (swmhdNonconsR U *ᵥ V) 1 =
    -(U 3 / U 0) * V 4 := by simp [Matrix.mulVec, dotProduct, swmhdMagA_def]
@[simp, grind =] theorem swmhdNonconsR_mulVec_two (U V : Fin 7 → ℝ) : (swmhdNonconsR U *ᵥ V) 2 =
    -(U 4 / U 0) * V 4 := by simp [Matrix.mulVec, dotProduct, swmhdMagB_def]
@[simp, grind =] theorem swmhdNonconsR_mulVec_three (U V : Fin 7 → ℝ) : (swmhdNonconsR U *ᵥ V) 3 =
    -(U 1 / U 0) * V 4 := by simp [Matrix.mulVec, dotProduct, swmhdVelU_def]
@[simp, grind =] theorem swmhdNonconsR_mulVec_four (U V : Fin 7 → ℝ) : (swmhdNonconsR U *ᵥ V) 4 =
    -(U 2 / U 0) * V 4 := by simp [Matrix.mulVec, dotProduct, swmhdVelV_def]
@[simp, grind =] theorem swmhdNonconsR_mulVec_five (U V : Fin 7 → ℝ) :
    (swmhdNonconsR U *ᵥ V) 5 = 0 := by simp [Matrix.mulVec, dotProduct]
@[simp, grind =] theorem swmhdNonconsR_mulVec_six (U V : Fin 7 → ℝ) :
    (swmhdNonconsR U *ᵥ V) 6 = 0 := by simp [Matrix.mulVec, dotProduct]

end StatesAndFluxes

end Papers.arxiv_2212_02682
