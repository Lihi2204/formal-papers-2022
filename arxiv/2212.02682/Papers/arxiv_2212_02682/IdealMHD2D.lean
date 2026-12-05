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

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Matrix.Mul

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Two-Dimensional Augmented Ideal MHD System

Formalization of the 10-component two-dimensional augmented ideal MHD system from Chertock,
Kurganov, Redle,
and Wu (`arXiv:2212.02682v1`) under standard Lean axioms:

- Conservative/primitive state conversions (`idealMHDPressure`, `idealMHDEnergy`, `idealMHDToPrim`,
  `idealMHDOfPrim`), round-trip identities, and positivity.
- Physical fluxes and Godunov–Powell nonconservative matrices (`idealMHDFluxX`, `idealMHDFluxY`,
  `idealMHDNonconsQ`, `idealMHDNonconsR`) with exact cancellation of components 9 and 10.
- Exact $C^2$ derivation of the magnetic-derivative evolution equations and
  2D divergence conservation from the planar Godunov–Powell induction equations.

## Main declarations

- `idealMHDPressure`, `idealMHDEnergy`, `idealMHDToPrim`, `idealMHDOfPrim`,
  `idealMHDToPrim_idealMHDOfPrim`, `idealMHDOfPrim_idealMHDToPrim`, `idealMHDEnergy_pos`.
- `idealMHDFluxX`, `idealMHDFluxY`, `idealMHDFluxX_eight_add_nine`, `idealMHDFluxY_eight_add_nine`,
  `idealMHDNonconsQ`, `idealMHDNonconsR`, `idealMHDNonconsQ_mulVec_eight`,
  `idealMHDNonconsQ_mulVec_nine`, `idealMHDNonconsR_mulVec_eight`, `idealMHDNonconsR_mulVec_nine`.
- `planarPartialX`, `planarPartialY`, `planarPartialT`, `augmented_induction_A_eq_zero`,
  `augmented_induction_B_eq_zero`, `augmented_induction_div_eq_zero`.

## Source correspondence

- `main.tex` lines 314–367 and 414–540 (`arXiv:2212.02682v1`):
  `\label{2.8}`, `\label{2.20}`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2212_02682

open scoped ContDiff Matrix

section Augmented2D

/-- Gas pressure $p$ recovered from the 10-component conservative augmented ideal MHD state
$\bm U = (\rho, \rho u, \rho v, \rho w, b_1, b_2, b_3, \mathcal{E}, A, B)$. -/
def idealMHDPressure (γ : ℝ) (U : Fin 10 → ℝ) : ℝ :=
  (γ - 1) * (U 7 - (1 / 2) * U 0 * ((U 1 / U 0) ^ 2 + (U 2 / U 0) ^ 2 + (U 3 / U 0) ^ 2) -
    (1 / 2) * (U 4 ^ 2 + U 5 ^ 2 + U 6 ^ 2))

lemma idealMHDPressure_def (γ : ℝ) (U : Fin 10 → ℝ) :
    idealMHDPressure γ U =
      (γ - 1) * (U 7 - (1 / 2) * U 0 * ((U 1 / U 0) ^ 2 + (U 2 / U 0) ^ 2 + (U 3 / U 0) ^ 2) -
        (1 / 2) * (U 4 ^ 2 + U 5 ^ 2 + U 6 ^ 2)) := rfl

/-- Total energy $\mathcal{E}$ computed from the 10-component primitive augmented ideal MHD state
$\bm W = (\rho, u, v, w, b_1, b_2, b_3, p, A, B)$. -/
def idealMHDEnergy (γ : ℝ) (W : Fin 10 → ℝ) : ℝ :=
  W 7 / (γ - 1) + (1 / 2) * W 0 * (W 1 ^ 2 + W 2 ^ 2 + W 3 ^ 2) +
    (1 / 2) * (W 4 ^ 2 + W 5 ^ 2 + W 6 ^ 2)

lemma idealMHDEnergy_def (γ : ℝ) (W : Fin 10 → ℝ) :
    idealMHDEnergy γ W =
      W 7 / (γ - 1) + (1 / 2) * W 0 * (W 1 ^ 2 + W 2 ^ 2 + W 3 ^ 2) +
        (1 / 2) * (W 4 ^ 2 + W 5 ^ 2 + W 6 ^ 2) := rfl

/-- Conversion from 10-component conservative variables $\bm U$ to primitive/reconstruction
variables $\bm W = (\rho, u, v, w, b_1, b_2, b_3, p, A, B)$. -/
def idealMHDToPrim (γ : ℝ) (U : Fin 10 → ℝ) : Fin 10 → ℝ
  | 0 => U 0
  | 1 => U 1 / U 0
  | 2 => U 2 / U 0
  | 3 => U 3 / U 0
  | 4 => U 4
  | 5 => U 5
  | 6 => U 6
  | 7 => idealMHDPressure γ U
  | 8 => U 8
  | 9 => U 9

lemma idealMHDToPrim_def (γ : ℝ) (U : Fin 10 → ℝ) :
    idealMHDToPrim γ U = fun i ↦ match i with
      | 0 => U 0 | 1 => U 1 / U 0 | 2 => U 2 / U 0 | 3 => U 3 / U 0 | 4 => U 4
      | 5 => U 5 | 6 => U 6 | 7 => idealMHDPressure γ U | 8 => U 8 | 9 => U 9 := rfl

@[simp, grind =] lemma idealMHDToPrim_zero (γ : ℝ) (U : Fin 10 → ℝ) :
    idealMHDToPrim γ U 0 = U 0 := rfl
@[simp, grind =] lemma idealMHDToPrim_one (γ : ℝ) (U : Fin 10 → ℝ) :
    idealMHDToPrim γ U 1 = U 1 / U 0 := rfl
@[simp, grind =] lemma idealMHDToPrim_two (γ : ℝ) (U : Fin 10 → ℝ) :
    idealMHDToPrim γ U 2 = U 2 / U 0 := rfl
@[simp, grind =] lemma idealMHDToPrim_three (γ : ℝ) (U : Fin 10 → ℝ) :
    idealMHDToPrim γ U 3 = U 3 / U 0 := rfl
@[simp, grind =] lemma idealMHDToPrim_four (γ : ℝ) (U : Fin 10 → ℝ) :
    idealMHDToPrim γ U 4 = U 4 := rfl
@[simp, grind =] lemma idealMHDToPrim_five (γ : ℝ) (U : Fin 10 → ℝ) :
    idealMHDToPrim γ U 5 = U 5 := rfl
@[simp, grind =] lemma idealMHDToPrim_six (γ : ℝ) (U : Fin 10 → ℝ) :
    idealMHDToPrim γ U 6 = U 6 := rfl
@[simp, grind =] lemma idealMHDToPrim_seven (γ : ℝ) (U : Fin 10 → ℝ) :
    idealMHDToPrim γ U 7 = idealMHDPressure γ U := rfl
@[simp, grind =] lemma idealMHDToPrim_eight (γ : ℝ) (U : Fin 10 → ℝ) :
    idealMHDToPrim γ U 8 = U 8 := rfl
@[simp, grind =] lemma idealMHDToPrim_nine (γ : ℝ) (U : Fin 10 → ℝ) :
    idealMHDToPrim γ U 9 = U 9 := rfl

/-- Conversion from 10-component primitive/reconstruction variables $\bm W$ to conservative
variables $\bm U = (\rho, \rho u, \rho v, \rho w, b_1, b_2, b_3, \mathcal{E}, A, B)$. -/
def idealMHDOfPrim (γ : ℝ) (W : Fin 10 → ℝ) : Fin 10 → ℝ
  | 0 => W 0 | 1 => W 0 * W 1 | 2 => W 0 * W 2 | 3 => W 0 * W 3 | 4 => W 4
  | 5 => W 5 | 6 => W 6 | 7 => idealMHDEnergy γ W | 8 => W 8 | 9 => W 9

lemma idealMHDOfPrim_def (γ : ℝ) (W : Fin 10 → ℝ) :
    idealMHDOfPrim γ W = fun i ↦ match i with
      | 0 => W 0 | 1 => W 0 * W 1 | 2 => W 0 * W 2 | 3 => W 0 * W 3 | 4 => W 4
      | 5 => W 5 | 6 => W 6 | 7 => idealMHDEnergy γ W | 8 => W 8 | 9 => W 9 := rfl

@[simp, grind =] lemma idealMHDOfPrim_zero (γ : ℝ) (W : Fin 10 → ℝ) :
    idealMHDOfPrim γ W 0 = W 0 := rfl
@[simp, grind =] lemma idealMHDOfPrim_one (γ : ℝ) (W : Fin 10 → ℝ) :
    idealMHDOfPrim γ W 1 = W 0 * W 1 := rfl
@[simp, grind =] lemma idealMHDOfPrim_two (γ : ℝ) (W : Fin 10 → ℝ) :
    idealMHDOfPrim γ W 2 = W 0 * W 2 := rfl
@[simp, grind =] lemma idealMHDOfPrim_three (γ : ℝ) (W : Fin 10 → ℝ) :
    idealMHDOfPrim γ W 3 = W 0 * W 3 := rfl
@[simp, grind =] lemma idealMHDOfPrim_four (γ : ℝ) (W : Fin 10 → ℝ) :
    idealMHDOfPrim γ W 4 = W 4 := rfl
@[simp, grind =] lemma idealMHDOfPrim_five (γ : ℝ) (W : Fin 10 → ℝ) :
    idealMHDOfPrim γ W 5 = W 5 := rfl
@[simp, grind =] lemma idealMHDOfPrim_six (γ : ℝ) (W : Fin 10 → ℝ) :
    idealMHDOfPrim γ W 6 = W 6 := rfl
@[simp, grind =] lemma idealMHDOfPrim_seven (γ : ℝ) (W : Fin 10 → ℝ) :
    idealMHDOfPrim γ W 7 = idealMHDEnergy γ W := rfl
@[simp, grind =] lemma idealMHDOfPrim_eight (γ : ℝ) (W : Fin 10 → ℝ) :
    idealMHDOfPrim γ W 8 = W 8 := rfl
@[simp, grind =] lemma idealMHDOfPrim_nine (γ : ℝ) (W : Fin 10 → ℝ) :
    idealMHDOfPrim γ W 9 = W 9 := rfl

@[simp, grind =]
lemma idealMHDPressure_idealMHDOfPrim {γ : ℝ} (W : Fin 10 → ℝ) (hγ : γ ≠ 1) :
    idealMHDPressure γ (idealMHDOfPrim γ W) = W 7 := by
  rw [idealMHDPressure_def, idealMHDOfPrim_zero, idealMHDOfPrim_one, idealMHDOfPrim_two,
    idealMHDOfPrim_three, idealMHDOfPrim_four, idealMHDOfPrim_five, idealMHDOfPrim_six,
    idealMHDOfPrim_seven, idealMHDEnergy_def]
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
  by_cases hρ : W 0 = 0
  · simp only [hρ, zero_mul, zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero, mul_zero]
    field_simp [hγ1]; ring
  · field_simp [hρ, hγ1]; ring

@[simp, grind =]
lemma idealMHDEnergy_idealMHDToPrim {γ : ℝ} (U : Fin 10 → ℝ) (hγ : γ ≠ 1) :
    idealMHDEnergy γ (idealMHDToPrim γ U) = U 7 := by
  rw [idealMHDEnergy_def, idealMHDToPrim_zero, idealMHDToPrim_one, idealMHDToPrim_two,
    idealMHDToPrim_three, idealMHDToPrim_four, idealMHDToPrim_five, idealMHDToPrim_six,
    idealMHDToPrim_seven, idealMHDPressure_def]
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
  field_simp [hγ1]; ring

@[simp, grind =]
theorem idealMHDToPrim_idealMHDOfPrim {γ : ℝ} {W : Fin 10 → ℝ}
    (hρ : W 0 ≠ 0) (hγ : γ ≠ 1) :
    idealMHDToPrim γ (idealMHDOfPrim γ W) = W := by
  ext i; fin_cases i <;> simp [hρ, hγ]

@[simp, grind =]
theorem idealMHDOfPrim_idealMHDToPrim {γ : ℝ} {U : Fin 10 → ℝ}
    (hρ : U 0 ≠ 0) (hγ : γ ≠ 1) :
    idealMHDOfPrim γ (idealMHDToPrim γ U) = U := by
  ext i; fin_cases i
  · rfl
  · exact mul_div_cancel₀ _ hρ
  · exact mul_div_cancel₀ _ hρ
  · exact mul_div_cancel₀ _ hρ
  · rfl
  · rfl
  · rfl
  · exact idealMHDEnergy_idealMHDToPrim U hγ
  · rfl
  · rfl

/-- Positivity of total energy `idealMHDEnergy γ W` when $\gamma > 1$, $\rho \ge 0$, and
$p > 0$. -/
theorem idealMHDEnergy_pos {γ : ℝ} {W : Fin 10 → ℝ}
    (hγ : 1 < γ) (hρ : 0 ≤ W 0) (hp : 0 < W 7) :
    0 < idealMHDEnergy γ W := by
  rw [idealMHDEnergy_def]
  have h1 : 0 < W 7 / (γ - 1) := div_pos hp (sub_pos.mpr hγ)
  have h2 : 0 ≤ (1 / 2 : ℝ) * W 0 * (W 1 ^ 2 + W 2 ^ 2 + W 3 ^ 2) := by positivity
  have h3 : 0 ≤ (1 / 2 : ℝ) * (W 4 ^ 2 + W 5 ^ 2 + W 6 ^ 2) := by positivity
  linarith

/-- Physical $x$-directional flux $\bm F(\bm U)$ for the 2D augmented ideal MHD system,
parameterized by the tangential velocity derivative `uy` ($u_y$). -/
def idealMHDFluxX (γ uy : ℝ) (U : Fin 10 → ℝ) : Fin 10 → ℝ
  | 0 => U 1
  | 1 => U 0 * (U 1 / U 0) ^ 2 + idealMHDPressure γ U +
      (1 / 2) * (U 4 ^ 2 + U 5 ^ 2 + U 6 ^ 2) - U 4 ^ 2
  | 2 => U 0 * (U 1 / U 0) * (U 2 / U 0) - U 4 * U 5
  | 3 => U 0 * (U 1 / U 0) * (U 3 / U 0) - U 4 * U 6
  | 4 => 0
  | 5 => (U 1 / U 0) * U 5 - (U 2 / U 0) * U 4
  | 6 => (U 1 / U 0) * U 6 - (U 3 / U 0) * U 4
  | 7 => (U 7 + idealMHDPressure γ U + (1 / 2) * (U 4 ^ 2 + U 5 ^ 2 + U 6 ^ 2)) *
      (U 1 / U 0) - ((U 1 / U 0) * U 4 + (U 2 / U 0) * U 5 + (U 3 / U 0) * U 6) * U 4
  | 8 => (U 1 / U 0) * U 8 - U 5 * uy
  | 9 => (U 1 / U 0) * U 9 + U 5 * uy

lemma idealMHDFluxX_def (γ uy : ℝ) (U : Fin 10 → ℝ) :
    idealMHDFluxX γ uy U = fun i ↦ match i with
      | 0 => U 1 | 1 => U 0 * (U 1 / U 0) ^ 2 + idealMHDPressure γ U +
          (1 / 2) * (U 4 ^ 2 + U 5 ^ 2 + U 6 ^ 2) - U 4 ^ 2
      | 2 => U 0 * (U 1 / U 0) * (U 2 / U 0) - U 4 * U 5
      | 3 => U 0 * (U 1 / U 0) * (U 3 / U 0) - U 4 * U 6 | 4 => 0
      | 5 => (U 1 / U 0) * U 5 - (U 2 / U 0) * U 4 | 6 => (U 1 / U 0) * U 6 - (U 3 / U 0) * U 4
      | 7 => (U 7 + idealMHDPressure γ U + (1 / 2) * (U 4 ^ 2 + U 5 ^ 2 + U 6 ^ 2)) *
          (U 1 / U 0) - ((U 1 / U 0) * U 4 + (U 2 / U 0) * U 5 + (U 3 / U 0) * U 6) * U 4
      | 8 => (U 1 / U 0) * U 8 - U 5 * uy | 9 => (U 1 / U 0) * U 9 + U 5 * uy := rfl

@[simp, grind =] lemma idealMHDFluxX_zero (γ uy : ℝ) (U : Fin 10 → ℝ) :
    idealMHDFluxX γ uy U 0 = U 1 := rfl
@[simp, grind =] lemma idealMHDFluxX_one (γ uy : ℝ) (U : Fin 10 → ℝ) :
    idealMHDFluxX γ uy U 1 = U 0 * (U 1 / U 0) ^ 2 + idealMHDPressure γ U +
      (1 / 2) * (U 4 ^ 2 + U 5 ^ 2 + U 6 ^ 2) - U 4 ^ 2 := rfl
@[simp, grind =] lemma idealMHDFluxX_two (γ uy : ℝ) (U : Fin 10 → ℝ) :
    idealMHDFluxX γ uy U 2 = U 0 * (U 1 / U 0) * (U 2 / U 0) - U 4 * U 5 := rfl
@[simp, grind =] lemma idealMHDFluxX_three (γ uy : ℝ) (U : Fin 10 → ℝ) :
    idealMHDFluxX γ uy U 3 = U 0 * (U 1 / U 0) * (U 3 / U 0) - U 4 * U 6 := rfl
@[simp, grind =] lemma idealMHDFluxX_four (γ uy : ℝ) (U : Fin 10 → ℝ) :
    idealMHDFluxX γ uy U 4 = 0 := rfl
@[simp, grind =] lemma idealMHDFluxX_five (γ uy : ℝ) (U : Fin 10 → ℝ) :
    idealMHDFluxX γ uy U 5 = (U 1 / U 0) * U 5 - (U 2 / U 0) * U 4 := rfl
@[simp, grind =] lemma idealMHDFluxX_six (γ uy : ℝ) (U : Fin 10 → ℝ) :
    idealMHDFluxX γ uy U 6 = (U 1 / U 0) * U 6 - (U 3 / U 0) * U 4 := rfl
@[simp, grind =] lemma idealMHDFluxX_seven (γ uy : ℝ) (U : Fin 10 → ℝ) :
    idealMHDFluxX γ uy U 7 =
      (U 7 + idealMHDPressure γ U + (1 / 2) * (U 4 ^ 2 + U 5 ^ 2 + U 6 ^ 2)) *
        (U 1 / U 0) - ((U 1 / U 0) * U 4 + (U 2 / U 0) * U 5 + (U 3 / U 0) * U 6) * U 4 := rfl
@[simp, grind =] lemma idealMHDFluxX_eight (γ uy : ℝ) (U : Fin 10 → ℝ) :
    idealMHDFluxX γ uy U 8 = (U 1 / U 0) * U 8 - U 5 * uy := rfl
@[simp, grind =] lemma idealMHDFluxX_nine (γ uy : ℝ) (U : Fin 10 → ℝ) :
    idealMHDFluxX γ uy U 9 = (U 1 / U 0) * U 9 + U 5 * uy := rfl

/-- Physical $y$-directional flux $\bm G(\bm U)$ for the 2D augmented ideal MHD system,
parameterized by the tangential velocity derivative `vx` ($v_x$). -/
def idealMHDFluxY (γ vx : ℝ) (U : Fin 10 → ℝ) : Fin 10 → ℝ
  | 0 => U 2
  | 1 => U 0 * (U 1 / U 0) * (U 2 / U 0) - U 4 * U 5
  | 2 => U 0 * (U 2 / U 0) ^ 2 + idealMHDPressure γ U +
      (1 / 2) * (U 4 ^ 2 + U 5 ^ 2 + U 6 ^ 2) - U 5 ^ 2
  | 3 => U 0 * (U 2 / U 0) * (U 3 / U 0) - U 5 * U 6
  | 4 => (U 2 / U 0) * U 4 - (U 1 / U 0) * U 5
  | 5 => 0
  | 6 => (U 2 / U 0) * U 6 - (U 3 / U 0) * U 5
  | 7 => (U 7 + idealMHDPressure γ U + (1 / 2) * (U 4 ^ 2 + U 5 ^ 2 + U 6 ^ 2)) *
      (U 2 / U 0) - ((U 1 / U 0) * U 4 + (U 2 / U 0) * U 5 + (U 3 / U 0) * U 6) * U 5
  | 8 => (U 2 / U 0) * U 8 + U 4 * vx
  | 9 => (U 2 / U 0) * U 9 - U 4 * vx

lemma idealMHDFluxY_def (γ vx : ℝ) (U : Fin 10 → ℝ) :
    idealMHDFluxY γ vx U = fun i ↦ match i with
      | 0 => U 2 | 1 => U 0 * (U 1 / U 0) * (U 2 / U 0) - U 4 * U 5
      | 2 => U 0 * (U 2 / U 0) ^ 2 + idealMHDPressure γ U +
          (1 / 2) * (U 4 ^ 2 + U 5 ^ 2 + U 6 ^ 2) - U 5 ^ 2
      | 3 => U 0 * (U 2 / U 0) * (U 3 / U 0) - U 5 * U 6
      | 4 => (U 2 / U 0) * U 4 - (U 1 / U 0) * U 5 | 5 => 0
      | 6 => (U 2 / U 0) * U 6 - (U 3 / U 0) * U 5
      | 7 => (U 7 + idealMHDPressure γ U + (1 / 2) * (U 4 ^ 2 + U 5 ^ 2 + U 6 ^ 2)) *
          (U 2 / U 0) - ((U 1 / U 0) * U 4 + (U 2 / U 0) * U 5 + (U 3 / U 0) * U 6) * U 5
      | 8 => (U 2 / U 0) * U 8 + U 4 * vx | 9 => (U 2 / U 0) * U 9 - U 4 * vx := rfl

@[simp, grind =] lemma idealMHDFluxY_zero (γ vx : ℝ) (U : Fin 10 → ℝ) :
    idealMHDFluxY γ vx U 0 = U 2 := rfl
@[simp, grind =] lemma idealMHDFluxY_one (γ vx : ℝ) (U : Fin 10 → ℝ) :
    idealMHDFluxY γ vx U 1 = U 0 * (U 1 / U 0) * (U 2 / U 0) - U 4 * U 5 := rfl
@[simp, grind =] lemma idealMHDFluxY_two (γ vx : ℝ) (U : Fin 10 → ℝ) :
    idealMHDFluxY γ vx U 2 = U 0 * (U 2 / U 0) ^ 2 + idealMHDPressure γ U +
      (1 / 2) * (U 4 ^ 2 + U 5 ^ 2 + U 6 ^ 2) - U 5 ^ 2 := rfl
@[simp, grind =] lemma idealMHDFluxY_three (γ vx : ℝ) (U : Fin 10 → ℝ) :
    idealMHDFluxY γ vx U 3 = U 0 * (U 2 / U 0) * (U 3 / U 0) - U 5 * U 6 := rfl
@[simp, grind =] lemma idealMHDFluxY_four (γ vx : ℝ) (U : Fin 10 → ℝ) :
    idealMHDFluxY γ vx U 4 = (U 2 / U 0) * U 4 - (U 1 / U 0) * U 5 := rfl
@[simp, grind =] lemma idealMHDFluxY_five (γ vx : ℝ) (U : Fin 10 → ℝ) :
    idealMHDFluxY γ vx U 5 = 0 := rfl
@[simp, grind =] lemma idealMHDFluxY_six (γ vx : ℝ) (U : Fin 10 → ℝ) :
    idealMHDFluxY γ vx U 6 = (U 2 / U 0) * U 6 - (U 3 / U 0) * U 5 := rfl
@[simp, grind =] lemma idealMHDFluxY_seven (γ vx : ℝ) (U : Fin 10 → ℝ) :
    idealMHDFluxY γ vx U 7 =
      (U 7 + idealMHDPressure γ U + (1 / 2) * (U 4 ^ 2 + U 5 ^ 2 + U 6 ^ 2)) *
        (U 2 / U 0) - ((U 1 / U 0) * U 4 + (U 2 / U 0) * U 5 + (U 3 / U 0) * U 6) * U 5 := rfl
@[simp, grind =] lemma idealMHDFluxY_eight (γ vx : ℝ) (U : Fin 10 → ℝ) :
    idealMHDFluxY γ vx U 8 = (U 2 / U 0) * U 8 + U 4 * vx := rfl
@[simp, grind =] lemma idealMHDFluxY_nine (γ vx : ℝ) (U : Fin 10 → ℝ) :
    idealMHDFluxY γ vx U 9 = (U 2 / U 0) * U 9 - U 4 * vx := rfl

/-- Sum of the ninth and tenth components of `idealMHDFluxX`, showing exact cancellation of the
$\pm b_2 u_y$ terms. -/
theorem idealMHDFluxX_eight_add_nine (γ uy : ℝ) (U : Fin 10 → ℝ) :
    idealMHDFluxX γ uy U 8 + idealMHDFluxX γ uy U 9 = (U 1 / U 0) * (U 8 + U 9) := by
  rw [idealMHDFluxX_eight, idealMHDFluxX_nine]; ring

/-- Sum of the ninth and tenth components of `idealMHDFluxY`, showing exact cancellation of the
$\pm b_1 v_x$ terms. -/
theorem idealMHDFluxY_eight_add_nine (γ vx : ℝ) (U : Fin 10 → ℝ) :
    idealMHDFluxY γ vx U 8 + idealMHDFluxY γ vx U 9 = (U 2 / U 0) * (U 8 + U 9) := by
  rw [idealMHDFluxY_eight, idealMHDFluxY_nine]; ring

/-- Nonconservative $x$-direction coupling matrix $Q(\bm U)$ for the 2D augmented ideal MHD
system, supported exclusively in column `4` ($b_1$) and rows `1..7`. -/
def idealMHDNonconsQ (U : Fin 10 → ℝ) : Matrix (Fin 10) (Fin 10) ℝ :=
  Matrix.of fun i j ↦ if j = 4 then match i with
    | 1 => -U 4 | 2 => -U 5 | 3 => -U 6 | 4 => -(U 1 / U 0) | 5 => -(U 2 / U 0)
    | 6 => -(U 3 / U 0) | 7 => -((U 1 / U 0) * U 4 + (U 2 / U 0) * U 5 + (U 3 / U 0) * U 6)
    | _ => 0 else 0

lemma idealMHDNonconsQ_def (U : Fin 10 → ℝ) :
    idealMHDNonconsQ U = Matrix.of fun i j ↦ if j = 4 then match i with
      | 1 => -U 4 | 2 => -U 5 | 3 => -U 6 | 4 => -(U 1 / U 0) | 5 => -(U 2 / U 0)
      | 6 => -(U 3 / U 0) | 7 => -((U 1 / U 0) * U 4 + (U 2 / U 0) * U 5 + (U 3 / U 0) * U 6)
      | _ => 0 else 0 := rfl

@[simp, grind =] lemma idealMHDNonconsQ_apply (U : Fin 10 → ℝ) (i j : Fin 10) :
    idealMHDNonconsQ U i j = if j = 4 then match i with
      | 1 => -U 4 | 2 => -U 5 | 3 => -U 6 | 4 => -(U 1 / U 0) | 5 => -(U 2 / U 0)
      | 6 => -(U 3 / U 0) | 7 => -((U 1 / U 0) * U 4 + (U 2 / U 0) * U 5 + (U 3 / U 0) * U 6)
      | _ => 0 else 0 := rfl

/-- Nonconservative $y$-direction coupling matrix $R(\bm U)$ for the 2D augmented ideal MHD
system, supported exclusively in column `5` ($b_2$) and rows `1..7`. -/
def idealMHDNonconsR (U : Fin 10 → ℝ) : Matrix (Fin 10) (Fin 10) ℝ :=
  Matrix.of fun i j ↦ if j = 5 then match i with
    | 1 => -U 4 | 2 => -U 5 | 3 => -U 6 | 4 => -(U 1 / U 0) | 5 => -(U 2 / U 0)
    | 6 => -(U 3 / U 0) | 7 => -((U 1 / U 0) * U 4 + (U 2 / U 0) * U 5 + (U 3 / U 0) * U 6)
    | _ => 0 else 0

lemma idealMHDNonconsR_def (U : Fin 10 → ℝ) :
    idealMHDNonconsR U = Matrix.of fun i j ↦ if j = 5 then match i with
      | 1 => -U 4 | 2 => -U 5 | 3 => -U 6 | 4 => -(U 1 / U 0) | 5 => -(U 2 / U 0)
      | 6 => -(U 3 / U 0) | 7 => -((U 1 / U 0) * U 4 + (U 2 / U 0) * U 5 + (U 3 / U 0) * U 6)
      | _ => 0 else 0 := rfl

@[simp, grind =] lemma idealMHDNonconsR_apply (U : Fin 10 → ℝ) (i j : Fin 10) :
    idealMHDNonconsR U i j = if j = 5 then match i with
      | 1 => -U 4 | 2 => -U 5 | 3 => -U 6 | 4 => -(U 1 / U 0) | 5 => -(U 2 / U 0)
      | 6 => -(U 3 / U 0) | 7 => -((U 1 / U 0) * U 4 + (U 2 / U 0) * U 5 + (U 3 / U 0) * U 6)
      | _ => 0 else 0 := rfl

@[simp, grind =]
lemma idealMHDNonconsQ_mulVec_apply (U V : Fin 10 → ℝ) (i : Fin 10) :
    (idealMHDNonconsQ U *ᵥ V) i = idealMHDNonconsQ U i 4 * V 4 := by
  rw [Matrix.mulVec, dotProduct]
  exact Finset.sum_eq_single 4
    (fun j _ hj ↦ by simp [idealMHDNonconsQ_apply, hj])
    (fun h4 ↦ (h4 (Finset.mem_univ 4)).elim)

@[simp, grind =]
lemma idealMHDNonconsR_mulVec_apply (U V : Fin 10 → ℝ) (i : Fin 10) :
    (idealMHDNonconsR U *ᵥ V) i = idealMHDNonconsR U i 5 * V 5 := by
  rw [Matrix.mulVec, dotProduct]
  exact Finset.sum_eq_single 5
    (fun j _ hj ↦ by simp [idealMHDNonconsR_apply, hj])
    (fun h5 ↦ (h5 (Finset.mem_univ 5)).elim)

/-- Vanishing of the ninth component of $Q(\bm U)\bm V$. -/
theorem idealMHDNonconsQ_mulVec_eight (U V : Fin 10 → ℝ) :
    (idealMHDNonconsQ U *ᵥ V) 8 = 0 := by simp

/-- Vanishing of the tenth component of $Q(\bm U)\bm V$. -/
theorem idealMHDNonconsQ_mulVec_nine (U V : Fin 10 → ℝ) :
    (idealMHDNonconsQ U *ᵥ V) 9 = 0 := by simp

/-- Vanishing of the ninth component of $R(\bm U)\bm V$. -/
theorem idealMHDNonconsR_mulVec_eight (U V : Fin 10 → ℝ) :
    (idealMHDNonconsR U *ᵥ V) 8 = 0 := by simp

/-- Vanishing of the tenth component of $R(\bm U)\bm V$. -/
theorem idealMHDNonconsR_mulVec_nine (U V : Fin 10 → ℝ) :
    (idealMHDNonconsR U *ᵥ V) 9 = 0 := by simp

/-! #### Exact $C^2$ derivation of `\label{2.8}` from 2D Godunov–Powell induction -/

/-- Partial derivative $\partial_x f(x, y, t)$ on planar space-time $\mathbb{R} \times \mathbb{R}
\times \mathbb{R}$. -/
def planarPartialX (f : ℝ × ℝ × ℝ → ℝ) (z : ℝ × ℝ × ℝ) : ℝ :=
  deriv (fun ξ ↦ f (ξ, z.2.1, z.2.2)) z.1

lemma planarPartialX_def (f : ℝ × ℝ × ℝ → ℝ) (z : ℝ × ℝ × ℝ) :
    planarPartialX f z = deriv (fun ξ ↦ f (ξ, z.2.1, z.2.2)) z.1 := rfl

/-- Partial derivative $\partial_y f(x, y, t)$ on planar space-time $\mathbb{R} \times \mathbb{R}
\times \mathbb{R}$. -/
def planarPartialY (f : ℝ × ℝ × ℝ → ℝ) (z : ℝ × ℝ × ℝ) : ℝ :=
  deriv (fun η ↦ f (z.1, η, z.2.2)) z.2.1

lemma planarPartialY_def (f : ℝ × ℝ × ℝ → ℝ) (z : ℝ × ℝ × ℝ) :
    planarPartialY f z = deriv (fun η ↦ f (z.1, η, z.2.2)) z.2.1 := rfl

/-- Partial derivative $\partial_t f(x, y, t)$ on planar space-time $\mathbb{R} \times \mathbb{R}
\times \mathbb{R}$. -/
def planarPartialT (f : ℝ × ℝ × ℝ → ℝ) (z : ℝ × ℝ × ℝ) : ℝ :=
  deriv (fun τ ↦ f (z.1, z.2.1, τ)) z.2.2

lemma planarPartialT_def (f : ℝ × ℝ × ℝ → ℝ) (z : ℝ × ℝ × ℝ) :
    planarPartialT f z = deriv (fun τ ↦ f (z.1, z.2.1, τ)) z.2.2 := rfl

private noncomputable def planarDir (v : ℝ × ℝ × ℝ) (f : ℝ × ℝ × ℝ → ℝ) (z : ℝ × ℝ × ℝ) : ℝ :=
  fderiv ℝ f z v

private lemma planarPartialX_eq_dir {f : ℝ × ℝ × ℝ → ℝ} (hf : Differentiable ℝ f) :
    planarPartialX f = planarDir (1, 0, 0) f := by
  ext z
  have hline : HasDerivAt (fun ξ : ℝ ↦ (ξ, z.2.1, z.2.2)) ((1 : ℝ), (0 : ℝ), (0 : ℝ)) z.1 :=
    (hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 (z.2.1, z.2.2))
  exact ((hf z).hasFDerivAt.comp_hasDerivAt z.1 hline).deriv

private lemma planarPartialY_eq_dir {f : ℝ × ℝ × ℝ → ℝ} (hf : Differentiable ℝ f) :
    planarPartialY f = planarDir (0, 1, 0) f := by
  ext z
  have hline : HasDerivAt (fun η : ℝ ↦ (z.1, η, z.2.2)) ((0 : ℝ), (1 : ℝ), (0 : ℝ)) z.2.1 :=
    (hasDerivAt_const z.2.1 z.1).prodMk
      ((hasDerivAt_id z.2.1).prodMk (hasDerivAt_const z.2.1 z.2.2))
  exact ((hf z).hasFDerivAt.comp_hasDerivAt z.2.1 hline).deriv

private lemma planarPartialT_eq_dir {f : ℝ × ℝ × ℝ → ℝ} (hf : Differentiable ℝ f) :
    planarPartialT f = planarDir (0, 0, 1) f := by
  ext z
  have hline : HasDerivAt (fun τ : ℝ ↦ (z.1, z.2.1, τ)) ((0 : ℝ), (0 : ℝ), (1 : ℝ)) z.2.2 :=
    (hasDerivAt_const z.2.2 z.1).prodMk
      ((hasDerivAt_const z.2.2 z.2.1).prodMk (hasDerivAt_id z.2.2))
  exact ((hf z).hasFDerivAt.comp_hasDerivAt z.2.2 hline).deriv

private lemma planarDir_diff {f : ℝ × ℝ × ℝ → ℝ} (hf : ContDiff ℝ 2 f) (v : ℝ × ℝ × ℝ) :
    Differentiable ℝ (planarDir v f) :=
  ((hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).differentiable one_ne_zero

private lemma planarDir_symm {f : ℝ × ℝ × ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (v w z : ℝ × ℝ × ℝ) :
    planarDir w (planarDir v f) z = planarDir v (planarDir w f) z := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero z
  have h1 : planarDir v f = fun y ↦ fderiv ℝ f y v := rfl
  have h2 : planarDir w f = fun y ↦ fderiv ℝ f y w := rfl
  simp only [planarDir, h1, h2]
  rw [fderiv_clm_apply hd (differentiableAt_const _),
    fderiv_clm_apply hd (differentiableAt_const _)]
  simpa using (hf.contDiffAt (x := z)).isSymmSndFDerivAt (by simp) w v

private lemma planarDir_add {f g : ℝ × ℝ × ℝ → ℝ} (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) (v z : ℝ × ℝ × ℝ) :
    planarDir v (fun p ↦ f p + g p) z = planarDir v f z + planarDir v g z := by
  simp only [planarDir]
  rw [((hf z).hasFDerivAt.fun_add (hg z).hasFDerivAt).fderiv]; rfl

private lemma planarDir_sub {f g : ℝ × ℝ × ℝ → ℝ} (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) (v z : ℝ × ℝ × ℝ) :
    planarDir v (fun p ↦ f p - g p) z = planarDir v f z - planarDir v g z := by
  simp only [planarDir]
  rw [((hf z).hasFDerivAt.fun_sub (hg z).hasFDerivAt).fderiv]; rfl

private lemma planarDir_mul {f g : ℝ × ℝ × ℝ → ℝ} (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) (v z : ℝ × ℝ × ℝ) :
    planarDir v (fun p ↦ f p * g p) z =
      planarDir v f z * g z + f z * planarDir v g z := by
  simp only [planarDir]
  rw [((hf z).hasFDerivAt.fun_mul (hg z).hasFDerivAt).fderiv]
  simp [smul_eq_mul]; ring

private lemma planarDir_const_zero (v z : ℝ × ℝ × ℝ) :
    planarDir v (fun _ ↦ (0 : ℝ)) z = 0 := by
  simp [planarDir]

/-- Exact $C^2$ derivation of the $A$-evolution equation from the 2D
Godunov–Powell induction equation for $b_1$:
$A_t + (uA - b_2 u_y)_x + (vA + b_1 v_x)_y = 0$, where $A := (b_1)_x$. -/
theorem augmented_induction_A_eq_zero {u v b1 b2 : ℝ × ℝ × ℝ → ℝ}
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (hb1 : ContDiff ℝ 2 b1) (hb2 : ContDiff ℝ 2 b2)
    (hgp1 : ∀ z, planarPartialT b1 z + planarPartialY (fun p ↦ v p * b1 p - u p * b2 p) z =
      -u z * (planarPartialX b1 z + planarPartialY b2 z))
    (z : ℝ × ℝ × ℝ) :
    planarPartialT (planarPartialX b1) z +
      planarPartialX (fun p ↦ u p * planarPartialX b1 p - b2 p * planarPartialY u p) z +
      planarPartialY (fun p ↦ v p * planarPartialX b1 p + b1 p * planarPartialX v p) z = 0 := by
  have hud := hu.differentiable (by norm_num)
  have hvd := hv.differentiable (by norm_num)
  have hb1d := hb1.differentiable (by norm_num)
  have hb2d := hb2.differentiable (by norm_num)
  have hb1t := planarDir_diff hb1 (0, 0, 1)
  have hb1x := planarDir_diff hb1 (1, 0, 0)
  have hb1y := planarDir_diff hb1 (0, 1, 0)
  have huy := planarDir_diff hu (0, 1, 0)
  have hvx := planarDir_diff hv (1, 0, 0)
  have hvy := planarDir_diff hv (0, 1, 0)
  simp only [planarPartialX_eq_dir hb1d, planarPartialY_eq_dir hb2d,
    planarPartialY_eq_dir hud, planarPartialX_eq_dir hvd,
    planarPartialT_eq_dir hb1d, planarPartialT_eq_dir hb1x,
    planarPartialX_eq_dir ((hud.fun_mul hb1x).fun_sub (hb2d.fun_mul huy)),
    planarPartialY_eq_dir ((hvd.fun_mul hb1x).fun_add (hb1d.fun_mul hvx)),
    planarPartialY_eq_dir ((hvd.fun_mul hb1d).fun_sub (hud.fun_mul hb2d))] at hgp1 ⊢
  let Φ : ℝ × ℝ × ℝ → ℝ := fun p ↦
    planarDir (0, 0, 1) b1 p + u p * planarDir (1, 0, 0) b1 p +
      v p * planarDir (0, 1, 0) b1 p + planarDir (0, 1, 0) v p * b1 p -
      planarDir (0, 1, 0) u p * b2 p
  have hΦ0 : Φ = fun _ ↦ 0 := by
    ext p
    have hp := hgp1 p
    rw [planarDir_sub (hvd.fun_mul hb1d) (hud.fun_mul hb2d),
      planarDir_mul hvd hb1d, planarDir_mul hud hb2d] at hp
    dsimp only [Φ]; linarith
  have hexp : planarDir (1, 0, 0) Φ z = 0 := by rw [hΦ0, planarDir_const_zero]
  dsimp only [Φ] at hexp
  rw [planarDir_sub (((hb1t.fun_add (hud.fun_mul hb1x)).fun_add
      (hvd.fun_mul hb1y)).fun_add (hvy.fun_mul hb1d)) (huy.fun_mul hb2d),
    planarDir_add ((hb1t.fun_add (hud.fun_mul hb1x)).fun_add (hvd.fun_mul hb1y))
      (hvy.fun_mul hb1d),
    planarDir_add (hb1t.fun_add (hud.fun_mul hb1x)) (hvd.fun_mul hb1y),
    planarDir_add hb1t (hud.fun_mul hb1x),
    planarDir_mul hud hb1x, planarDir_mul hvd hb1y,
    planarDir_mul hvy hb1d, planarDir_mul huy hb2d,
    planarDir_symm hb1 (0, 0, 1) (1, 0, 0) z,
    planarDir_symm hb1 (0, 1, 0) (1, 0, 0) z,
    planarDir_symm hv (0, 1, 0) (1, 0, 0) z] at hexp
  rw [planarDir_sub (hud.fun_mul hb1x) (hb2d.fun_mul huy),
    planarDir_add (hvd.fun_mul hb1x) (hb1d.fun_mul hvx),
    planarDir_mul hud hb1x, planarDir_mul hb2d huy,
    planarDir_mul hvd hb1x, planarDir_mul hb1d hvx]
  linarith

/-- Exact $C^2$ derivation of the $B$-evolution equation from the 2D
Godunov–Powell induction equation for $b_2$:
$B_t + (uB + b_2 u_y)_x + (vB - b_1 v_x)_y = 0$, where $B := (b_2)_y$. -/
theorem augmented_induction_B_eq_zero {u v b1 b2 : ℝ × ℝ × ℝ → ℝ}
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (hb1 : ContDiff ℝ 2 b1) (hb2 : ContDiff ℝ 2 b2)
    (hgp2 : ∀ z, planarPartialT b2 z + planarPartialX (fun p ↦ u p * b2 p - v p * b1 p) z =
      -v z * (planarPartialX b1 z + planarPartialY b2 z))
    (z : ℝ × ℝ × ℝ) :
    planarPartialT (planarPartialY b2) z +
      planarPartialX (fun p ↦ u p * planarPartialY b2 p + b2 p * planarPartialY u p) z +
      planarPartialY (fun p ↦ v p * planarPartialY b2 p - b1 p * planarPartialX v p) z = 0 := by
  have hud := hu.differentiable (by norm_num)
  have hvd := hv.differentiable (by norm_num)
  have hb1d := hb1.differentiable (by norm_num)
  have hb2d := hb2.differentiable (by norm_num)
  have hb2t := planarDir_diff hb2 (0, 0, 1)
  have hb2x := planarDir_diff hb2 (1, 0, 0)
  have hb2y := planarDir_diff hb2 (0, 1, 0)
  have hux := planarDir_diff hu (1, 0, 0)
  have huy := planarDir_diff hu (0, 1, 0)
  have hvx := planarDir_diff hv (1, 0, 0)
  simp only [planarPartialX_eq_dir hb1d, planarPartialY_eq_dir hb2d,
    planarPartialY_eq_dir hud, planarPartialX_eq_dir hvd,
    planarPartialT_eq_dir hb2d, planarPartialT_eq_dir hb2y,
    planarPartialX_eq_dir ((hud.fun_mul hb2y).fun_add (hb2d.fun_mul huy)),
    planarPartialY_eq_dir ((hvd.fun_mul hb2y).fun_sub (hb1d.fun_mul hvx)),
    planarPartialX_eq_dir ((hud.fun_mul hb2d).fun_sub (hvd.fun_mul hb1d))] at hgp2 ⊢
  let Ψ : ℝ × ℝ × ℝ → ℝ := fun p ↦
    planarDir (0, 0, 1) b2 p + v p * planarDir (0, 1, 0) b2 p +
      u p * planarDir (1, 0, 0) b2 p + planarDir (1, 0, 0) u p * b2 p -
      planarDir (1, 0, 0) v p * b1 p
  have hΨ0 : Ψ = fun _ ↦ 0 := by
    ext p
    have hp := hgp2 p
    rw [planarDir_sub (hud.fun_mul hb2d) (hvd.fun_mul hb1d),
      planarDir_mul hud hb2d, planarDir_mul hvd hb1d] at hp
    dsimp only [Ψ]; linarith
  have hexp : planarDir (0, 1, 0) Ψ z = 0 := by rw [hΨ0, planarDir_const_zero]
  dsimp only [Ψ] at hexp
  rw [planarDir_sub (((hb2t.fun_add (hvd.fun_mul hb2y)).fun_add
      (hud.fun_mul hb2x)).fun_add (hux.fun_mul hb2d)) (hvx.fun_mul hb1d),
    planarDir_add ((hb2t.fun_add (hvd.fun_mul hb2y)).fun_add (hud.fun_mul hb2x))
      (hux.fun_mul hb2d),
    planarDir_add (hb2t.fun_add (hvd.fun_mul hb2y)) (hud.fun_mul hb2x),
    planarDir_add hb2t (hvd.fun_mul hb2y),
    planarDir_mul hvd hb2y, planarDir_mul hud hb2x,
    planarDir_mul hux hb2d, planarDir_mul hvx hb1d,
    planarDir_symm hb2 (0, 0, 1) (0, 1, 0) z,
    planarDir_symm hb2 (1, 0, 0) (0, 1, 0) z,
    planarDir_symm hu (1, 0, 0) (0, 1, 0) z] at hexp
  rw [planarDir_add (hud.fun_mul hb2y) (hb2d.fun_mul huy),
    planarDir_sub (hvd.fun_mul hb2y) (hb1d.fun_mul hvx),
    planarDir_mul hud hb2y, planarDir_mul hb2d huy,
    planarDir_mul hvd hb2y, planarDir_mul hb1d hvx]
  linarith

/-- Conservation law for the 2D magnetic divergence $D := (b_1)_x + (b_2)_y$ deduced by summing
the two augmented equations: $D_t + (u D)_x + (v D)_y = 0$. -/
theorem augmented_induction_div_eq_zero {u v b1 b2 : ℝ × ℝ × ℝ → ℝ}
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (hb1 : ContDiff ℝ 2 b1) (hb2 : ContDiff ℝ 2 b2)
    (hgp1 : ∀ z, planarPartialT b1 z + planarPartialY (fun p ↦ v p * b1 p - u p * b2 p) z =
      -u z * (planarPartialX b1 z + planarPartialY b2 z))
    (hgp2 : ∀ z, planarPartialT b2 z + planarPartialX (fun p ↦ u p * b2 p - v p * b1 p) z =
      -v z * (planarPartialX b1 z + planarPartialY b2 z))
    (z : ℝ × ℝ × ℝ) :
    planarPartialT (fun p ↦ planarPartialX b1 p + planarPartialY b2 p) z +
      planarPartialX (fun p ↦ u p * (planarPartialX b1 p + planarPartialY b2 p)) z +
      planarPartialY (fun p ↦ v p * (planarPartialX b1 p + planarPartialY b2 p)) z = 0 := by
  have hud := hu.differentiable (by norm_num)
  have hvd := hv.differentiable (by norm_num)
  have hb1d := hb1.differentiable (by norm_num)
  have hb2d := hb2.differentiable (by norm_num)
  have hA := planarDir_diff hb1 (1, 0, 0)
  have hB := planarDir_diff hb2 (0, 1, 0)
  have huy := planarDir_diff hu (0, 1, 0)
  have hvx := planarDir_diff hv (1, 0, 0)
  have hA_eq : planarPartialX b1 = planarDir (1, 0, 0) b1 := planarPartialX_eq_dir hb1d
  have hB_eq : planarPartialY b2 = planarDir (0, 1, 0) b2 := planarPartialY_eq_dir hb2d
  have huy_eq : planarPartialY u = planarDir (0, 1, 0) u := planarPartialY_eq_dir hud
  have hvx_eq : planarPartialX v = planarDir (1, 0, 0) v := planarPartialX_eq_dir hvd
  have hsum := congr_arg₂ (· + ·) (augmented_induction_A_eq_zero hu hv hb1 hb2 hgp1 z)
    (augmented_induction_B_eq_zero hu hv hb1 hb2 hgp2 z)
  simp only [add_zero, hA_eq, hB_eq, huy_eq, hvx_eq] at hsum ⊢
  rw [planarPartialT_eq_dir (hA.fun_add hB),
    planarPartialX_eq_dir (hud.fun_mul (hA.fun_add hB)),
    planarPartialY_eq_dir (hvd.fun_mul (hA.fun_add hB))]
  rw [planarPartialT_eq_dir hA, planarPartialT_eq_dir hB,
    planarPartialX_eq_dir ((hud.fun_mul hA).fun_sub (hb2d.fun_mul huy)),
    planarPartialX_eq_dir ((hud.fun_mul hB).fun_add (hb2d.fun_mul huy)),
    planarPartialY_eq_dir ((hvd.fun_mul hA).fun_add (hb1d.fun_mul hvx)),
    planarPartialY_eq_dir ((hvd.fun_mul hB).fun_sub (hb1d.fun_mul hvx))] at hsum
  have hx_eq : (fun p ↦ u p * (planarDir (1, 0, 0) b1 p + planarDir (0, 1, 0) b2 p)) =
      fun p ↦ (u p * planarDir (1, 0, 0) b1 p - b2 p * planarDir (0, 1, 0) u p) +
        (u p * planarDir (0, 1, 0) b2 p + b2 p * planarDir (0, 1, 0) u p) := by ext p; ring
  have hy_eq : (fun p ↦ v p * (planarDir (1, 0, 0) b1 p + planarDir (0, 1, 0) b2 p)) =
      fun p ↦ (v p * planarDir (1, 0, 0) b1 p + b1 p * planarDir (1, 0, 0) v p) +
        (v p * planarDir (0, 1, 0) b2 p - b1 p * planarDir (1, 0, 0) v p) := by ext p; ring
  rw [planarDir_add hA hB, hx_eq,
    planarDir_add ((hud.fun_mul hA).fun_sub (hb2d.fun_mul huy))
      ((hud.fun_mul hB).fun_add (hb2d.fun_mul huy)),
    hy_eq,
    planarDir_add ((hvd.fun_mul hA).fun_add (hb1d.fun_mul hvx))
      ((hvd.fun_mul hB).fun_sub (hb1d.fun_mul hvx))]
  linarith

end Augmented2D

end Papers.arxiv_2212_02682
