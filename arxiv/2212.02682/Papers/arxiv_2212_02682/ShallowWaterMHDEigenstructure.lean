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

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2212_02682.ShallowWaterMHDFlux

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Quasilinear Eigenstructure and One-Sided Wave Speeds for 2D Shallow Water MHD

Formalization of the $5 \times 5$ quasilinear Jacobian-minus-nonconservative matrices
$\frac{\partial \bm F}{\partial \bm U} - Q(\bm U)$ and
$\frac{\partial \bm G}{\partial \bm U} - R(\bm U)$, their Fréchet-derivative derivation, exact
characteristic determinants, real eigenvalues ($u, u \pm a, u \pm \sqrt{a^2 + g h}$), and
one-sided propagation speed enclosure from Chertock, Kurganov, Redle, and Wu
(`arXiv:2212.02682v1`) under standard Lean axioms.

## Main declarations

- `swmhdPhysFluxX`, `swmhdPhysFluxY`, `swmhdNonconsQ5`, `swmhdNonconsR5`.
- `swmhdQuasilinearMatrixX`, `swmhdQuasilinearMatrixY`, `swmhdQuasilinearMatrixX_eq_fderiv_sub`,
  `swmhdQuasilinearMatrixY_eq_fderiv_sub`, `swmhdQuasilinearMatrixX_char_det`,
  `swmhdQuasilinearMatrixY_char_det`, `swmhdQuasilinearMatrixX_det_eq_zero_iff`,
  `swmhdQuasilinearMatrixY_det_eq_zero_iff`.
- `swmhdMagGravSpeed`, `swmhdSpeedPlus`, `swmhdSpeedMinus`, `swmhdSpeedXPlus`, `swmhdSpeedXMinus`,
  `swmhdSpeedYPlus`, `swmhdSpeedYMinus`, `swmhdQuasilinearMatrixX_eigenvalue_mem_Icc_left`,
  `swmhdQuasilinearMatrixX_eigenvalue_mem_Icc_right`,
  `swmhdQuasilinearMatrixY_eigenvalue_mem_Icc_left`,
  `swmhdQuasilinearMatrixY_eigenvalue_mem_Icc_right`.

## Source correspondence

- `main.tex` lines 974–992 (`arXiv:2212.02682v1`): `\label{sec322}`.

## Formalization Notes

None.
-/


@[expose] public section

noncomputable section

namespace Papers.arxiv_2212_02682

open scoped Matrix

private lemma diff_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {p : E} (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    DifferentiableAt ℝ (fun q ↦ f q + g q) p := hf.add hg
private lemma diff_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {p : E} (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    DifferentiableAt ℝ (fun q ↦ f q - g q) p := hf.sub hg
private lemma diff_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {p : E} (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    DifferentiableAt ℝ (fun q ↦ f q * g q) p := hf.mul hg
private lemma diff_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) {f : E → ℝ} {p : E} (hf : DifferentiableAt ℝ f p) :
    DifferentiableAt ℝ (fun q ↦ c * f q) p := hf.const_mul c

private lemma fd_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {p v : E} (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    fderiv ℝ (fun q ↦ f q + g q) p v = fderiv ℝ f p v + fderiv ℝ g p v := by
  rw [fderiv_fun_add hf hg]; rfl

private lemma fd_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {p v : E} (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    fderiv ℝ (fun q ↦ f q - g q) p v = fderiv ℝ f p v - fderiv ℝ g p v := by
  rw [fderiv_fun_sub hf hg]; rfl

private lemma fd_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {p v : E} (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    fderiv ℝ (fun q ↦ f q * g q) p v = fderiv ℝ f p v * g p + f p * fderiv ℝ g p v := by
  rw [fderiv_fun_mul hf hg]; simp [add_comm, mul_comm]


section Eigenstructure

/-- 5-component $x$-directional physical flux $\bm F_{1..5}(g, \bm U)$. -/
def swmhdPhysFluxX (g : ℝ) (U : Fin 5 → ℝ) : Fin 5 → ℝ :=
  ![U 1, U 0 * (U 1 / U 0) ^ 2 + (g / 2) * U 0 ^ 2 - U 0 * (U 3 / U 0) ^ 2,
    U 0 * (U 1 / U 0) * (U 2 / U 0) - U 0 * (U 3 / U 0) * (U 4 / U 0), 0,
    U 4 * (U 1 / U 0) - U 3 * (U 2 / U 0)]

theorem swmhdPhysFluxX_def (g : ℝ) (U : Fin 5 → ℝ) :
    swmhdPhysFluxX g U =
      ![U 1, U 0 * (U 1 / U 0) ^ 2 + (g / 2) * U 0 ^ 2 - U 0 * (U 3 / U 0) ^ 2,
        U 0 * (U 1 / U 0) * (U 2 / U 0) - U 0 * (U 3 / U 0) * (U 4 / U 0),
        0, U 4 * (U 1 / U 0) - U 3 * (U 2 / U 0)] := rfl

@[simp, grind =] theorem swmhdPhysFluxX_zero (g : ℝ) (U : Fin 5 → ℝ) :
    swmhdPhysFluxX g U 0 = U 1 := rfl
@[simp, grind =] theorem swmhdPhysFluxX_one (g : ℝ) (U : Fin 5 → ℝ) :
    swmhdPhysFluxX g U 1 = U 0 * (U 1 / U 0) ^ 2 + (g / 2) * U 0 ^ 2 - U 0 * (U 3 / U 0) ^ 2 := rfl
@[simp, grind =] theorem swmhdPhysFluxX_two (g : ℝ) (U : Fin 5 → ℝ) :
    swmhdPhysFluxX g U 2 = U 0 * (U 1 / U 0) * (U 2 / U 0) - U 0 * (U 3 / U 0) * (U 4 / U 0) := rfl
@[simp, grind =] theorem swmhdPhysFluxX_three (g : ℝ) (U : Fin 5 → ℝ) :
    swmhdPhysFluxX g U 3 = 0 := rfl
@[simp, grind =] theorem swmhdPhysFluxX_four (g : ℝ) (U : Fin 5 → ℝ) :
    swmhdPhysFluxX g U 4 = U 4 * (U 1 / U 0) - U 3 * (U 2 / U 0) := rfl

/-- 5-component $y$-directional physical flux $\bm G_{1..5}(g, \bm U)$. -/
def swmhdPhysFluxY (g : ℝ) (U : Fin 5 → ℝ) : Fin 5 → ℝ :=
  ![U 2, U 0 * (U 1 / U 0) * (U 2 / U 0) - U 0 * (U 3 / U 0) * (U 4 / U 0),
    U 0 * (U 2 / U 0) ^ 2 + (g / 2) * U 0 ^ 2 - U 0 * (U 4 / U 0) ^ 2,
    U 3 * (U 2 / U 0) - U 4 * (U 1 / U 0), 0]

theorem swmhdPhysFluxY_def (g : ℝ) (U : Fin 5 → ℝ) :
    swmhdPhysFluxY g U =
      ![U 2, U 0 * (U 1 / U 0) * (U 2 / U 0) - U 0 * (U 3 / U 0) * (U 4 / U 0),
        U 0 * (U 2 / U 0) ^ 2 + (g / 2) * U 0 ^ 2 - U 0 * (U 4 / U 0) ^ 2,
        U 3 * (U 2 / U 0) - U 4 * (U 1 / U 0), 0] := rfl

@[simp, grind =] theorem swmhdPhysFluxY_zero (g : ℝ) (U : Fin 5 → ℝ) :
    swmhdPhysFluxY g U 0 = U 2 := rfl
@[simp, grind =] theorem swmhdPhysFluxY_one (g : ℝ) (U : Fin 5 → ℝ) :
    swmhdPhysFluxY g U 1 = U 0 * (U 1 / U 0) * (U 2 / U 0) - U 0 * (U 3 / U 0) * (U 4 / U 0) := rfl
@[simp, grind =] theorem swmhdPhysFluxY_two (g : ℝ) (U : Fin 5 → ℝ) :
    swmhdPhysFluxY g U 2 = U 0 * (U 2 / U 0) ^ 2 + (g / 2) * U 0 ^ 2 - U 0 * (U 4 / U 0) ^ 2 := rfl
@[simp, grind =] theorem swmhdPhysFluxY_three (g : ℝ) (U : Fin 5 → ℝ) :
    swmhdPhysFluxY g U 3 = U 3 * (U 2 / U 0) - U 4 * (U 1 / U 0) := rfl
@[simp, grind =] theorem swmhdPhysFluxY_four (g : ℝ) (U : Fin 5 → ℝ) :
    swmhdPhysFluxY g U 4 = 0 := rfl

theorem swmhdFluxX_castAdd (g uy : ℝ) (U : Fin 7 → ℝ) (i : Fin 5) :
    swmhdFluxX g uy U (Fin.castAdd 2 i) =
      swmhdPhysFluxX g (fun k ↦ U (Fin.castAdd 2 k)) i := by fin_cases i <;> rfl
theorem swmhdFluxY_castAdd (g vx : ℝ) (U : Fin 7 → ℝ) (i : Fin 5) :
    swmhdFluxY g vx U (Fin.castAdd 2 i) =
      swmhdPhysFluxY g (fun k ↦ U (Fin.castAdd 2 k)) i := by fin_cases i <;> rfl

/-- Top-left $5 \times 5$ block $Q_{1..5,1..5}(\bm U)$ of `swmhdNonconsQ`. -/
def swmhdNonconsQ5 (U : Fin 5 → ℝ) : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of ![![0, 0, 0, 0, 0],
  ![0, 0, 0, -(U 3 / U 0), 0], ![0, 0, 0, -(U 4 / U 0), 0],
  ![0, 0, 0, -(U 1 / U 0), 0], ![0, 0, 0, -(U 2 / U 0), 0]]

theorem swmhdNonconsQ5_def (U : Fin 5 → ℝ) : swmhdNonconsQ5 U = Matrix.of ![![0, 0, 0, 0, 0],
    ![0, 0, 0, -(U 3 / U 0), 0], ![0, 0, 0, -(U 4 / U 0), 0],
    ![0, 0, 0, -(U 1 / U 0), 0], ![0, 0, 0, -(U 2 / U 0), 0]] := rfl

@[simp, grind =] theorem swmhdNonconsQ5_apply (U : Fin 5 → ℝ) (i j : Fin 5) :
    swmhdNonconsQ5 U i j = ![![0, 0, 0, 0, 0], ![0, 0, 0, -(U 3 / U 0), 0],
      ![0, 0, 0, -(U 4 / U 0), 0], ![0, 0, 0, -(U 1 / U 0), 0],
      ![0, 0, 0, -(U 2 / U 0), 0]] i j := rfl

/-- Top-left $5 \times 5$ block $R_{1..5,1..5}(\bm U)$ of `swmhdNonconsR`. -/
def swmhdNonconsR5 (U : Fin 5 → ℝ) : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of ![![0, 0, 0, 0, 0],
  ![0, 0, 0, 0, -(U 3 / U 0)], ![0, 0, 0, 0, -(U 4 / U 0)],
  ![0, 0, 0, 0, -(U 1 / U 0)], ![0, 0, 0, 0, -(U 2 / U 0)]]

theorem swmhdNonconsR5_def (U : Fin 5 → ℝ) : swmhdNonconsR5 U = Matrix.of ![![0, 0, 0, 0, 0],
    ![0, 0, 0, 0, -(U 3 / U 0)], ![0, 0, 0, 0, -(U 4 / U 0)],
    ![0, 0, 0, 0, -(U 1 / U 0)], ![0, 0, 0, 0, -(U 2 / U 0)]] := rfl

@[simp, grind =] theorem swmhdNonconsR5_apply (U : Fin 5 → ℝ) (i j : Fin 5) :
    swmhdNonconsR5 U i j = ![![0, 0, 0, 0, 0], ![0, 0, 0, 0, -(U 3 / U 0)],
      ![0, 0, 0, 0, -(U 4 / U 0)], ![0, 0, 0, 0, -(U 1 / U 0)],
      ![0, 0, 0, 0, -(U 2 / U 0)]] i j := rfl

theorem swmhdNonconsQ_castAdd (U : Fin 7 → ℝ) (i j : Fin 5) :
    swmhdNonconsQ U (Fin.castAdd 2 i) (Fin.castAdd 2 j) =
      swmhdNonconsQ5 (fun k ↦ U (Fin.castAdd 2 k)) i j := by fin_cases i <;> fin_cases j <;> rfl
theorem swmhdNonconsR_castAdd (U : Fin 7 → ℝ) (i j : Fin 5) :
    swmhdNonconsR U (Fin.castAdd 2 i) (Fin.castAdd 2 j) =
      swmhdNonconsR5 (fun k ↦ U (Fin.castAdd 2 k)) i j := by fin_cases i <;> fin_cases j <;> rfl

/-- Exact $5 \times 5$ $x$-directional quasilinear matrix
$A_x(g, \bm U) = \frac{\partial \bm F_{1..5}}{\partial \bm U_{1..5}}(\bm U) - Q_{1..5,1..5}(\bm U)$.
-/
def swmhdQuasilinearMatrixX (g : ℝ) (U : Fin 5 → ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of ![![0, 1, 0, 0, 0],
    ![-(U 1 / U 0) ^ 2 + g * U 0 + (U 3 / U 0) ^ 2, 2 * (U 1 / U 0), 0, -(U 3 / U 0), 0],
    ![-(U 1 / U 0) * (U 2 / U 0) + (U 3 / U 0) * (U 4 / U 0), U 2 / U 0, U 1 / U 0, 0,
      -(U 3 / U 0)], ![0, 0, 0, U 1 / U 0, 0],
    ![-(U 1 / U 0) * (U 4 / U 0) + (U 2 / U 0) * (U 3 / U 0), U 4 / U 0, -(U 3 / U 0), 0,
      U 1 / U 0]]

theorem swmhdQuasilinearMatrixX_def (g : ℝ) (U : Fin 5 → ℝ) :
    swmhdQuasilinearMatrixX g U = Matrix.of ![![0, 1, 0, 0, 0],
      ![-(U 1 / U 0) ^ 2 + g * U 0 + (U 3 / U 0) ^ 2, 2 * (U 1 / U 0), 0, -(U 3 / U 0), 0],
      ![-(U 1 / U 0) * (U 2 / U 0) + (U 3 / U 0) * (U 4 / U 0), U 2 / U 0, U 1 / U 0, 0,
        -(U 3 / U 0)], ![0, 0, 0, U 1 / U 0, 0],
      ![-(U 1 / U 0) * (U 4 / U 0) + (U 2 / U 0) * (U 3 / U 0), U 4 / U 0, -(U 3 / U 0), 0,
        U 1 / U 0]] := rfl

@[simp, grind =] theorem swmhdQuasilinearMatrixX_apply (g : ℝ) (U : Fin 5 → ℝ) (i j : Fin 5) :
    swmhdQuasilinearMatrixX g U i j = ![![0, 1, 0, 0, 0],
      ![-(U 1 / U 0) ^ 2 + g * U 0 + (U 3 / U 0) ^ 2, 2 * (U 1 / U 0), 0, -(U 3 / U 0), 0],
      ![-(U 1 / U 0) * (U 2 / U 0) + (U 3 / U 0) * (U 4 / U 0), U 2 / U 0, U 1 / U 0, 0,
        -(U 3 / U 0)], ![0, 0, 0, U 1 / U 0, 0],
      ![-(U 1 / U 0) * (U 4 / U 0) + (U 2 / U 0) * (U 3 / U 0), U 4 / U 0, -(U 3 / U 0), 0,
        U 1 / U 0]] i j := rfl

/-- Exact $5 \times 5$ $y$-directional quasilinear matrix
$A_y(g, \bm U) = \frac{\partial \bm G_{1..5}}{\partial \bm U_{1..5}}(\bm U) - R_{1..5,1..5}(\bm U)$.
-/
def swmhdQuasilinearMatrixY (g : ℝ) (U : Fin 5 → ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of ![![0, 0, 1, 0, 0],
    ![-(U 1 / U 0) * (U 2 / U 0) + (U 3 / U 0) * (U 4 / U 0), U 2 / U 0, U 1 / U 0,
      -(U 4 / U 0), 0],
    ![-(U 2 / U 0) ^ 2 + g * U 0 + (U 4 / U 0) ^ 2, 0, 2 * (U 2 / U 0), 0, -(U 4 / U 0)],
    ![-(U 2 / U 0) * (U 3 / U 0) + (U 1 / U 0) * (U 4 / U 0), -(U 4 / U 0), U 3 / U 0,
      U 2 / U 0, 0], ![0, 0, 0, 0, U 2 / U 0]]

theorem swmhdQuasilinearMatrixY_def (g : ℝ) (U : Fin 5 → ℝ) :
    swmhdQuasilinearMatrixY g U = Matrix.of ![![0, 0, 1, 0, 0],
      ![-(U 1 / U 0) * (U 2 / U 0) + (U 3 / U 0) * (U 4 / U 0), U 2 / U 0, U 1 / U 0,
        -(U 4 / U 0), 0],
      ![-(U 2 / U 0) ^ 2 + g * U 0 + (U 4 / U 0) ^ 2, 0, 2 * (U 2 / U 0), 0, -(U 4 / U 0)],
      ![-(U 2 / U 0) * (U 3 / U 0) + (U 1 / U 0) * (U 4 / U 0), -(U 4 / U 0), U 3 / U 0,
        U 2 / U 0, 0], ![0, 0, 0, 0, U 2 / U 0]] := rfl

@[simp, grind =] theorem swmhdQuasilinearMatrixY_apply (g : ℝ) (U : Fin 5 → ℝ) (i j : Fin 5) :
    swmhdQuasilinearMatrixY g U i j = ![![0, 0, 1, 0, 0],
      ![-(U 1 / U 0) * (U 2 / U 0) + (U 3 / U 0) * (U 4 / U 0), U 2 / U 0, U 1 / U 0,
        -(U 4 / U 0), 0],
      ![-(U 2 / U 0) ^ 2 + g * U 0 + (U 4 / U 0) ^ 2, 0, 2 * (U 2 / U 0), 0, -(U 4 / U 0)],
      ![-(U 2 / U 0) * (U 3 / U 0) + (U 1 / U 0) * (U 4 / U 0), -(U 4 / U 0), U 3 / U 0,
        U 2 / U 0, 0], ![0, 0, 0, 0, U 2 / U 0]] i j := rfl

private def swmhdSwapPerm5 : Equiv.Perm (Fin 5) where
  toFun | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 4 | 4 => 3
  invFun | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 4 | 4 => 3
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

private lemma swmhdQuasilinearMatrixY_eq_reindex (g : ℝ) (U : Fin 5 → ℝ) :
    swmhdQuasilinearMatrixY g U =
      (swmhdQuasilinearMatrixX g (U ∘ swmhdSwapPerm5)).reindex swmhdSwapPerm5 swmhdSwapPerm5 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [swmhdSwapPerm5, mul_comm]

private lemma fderiv_coord_div_zero {U : Fin 5 → ℝ} (hU : U 0 ≠ 0) (m n j : Fin 5) :
    fderiv ℝ (fun V : Fin 5 → ℝ ↦ (V m * V n) / V 0) U (Pi.single j 1) =
      (if m = j then U n / U 0 else 0) + (if n = j then U m / U 0 else 0) -
        (if (0 : Fin 5) = j then (U m / U 0) * (U n / U 0) else 0) := by
  have hm := (hasFDerivAt_apply (𝕜 := ℝ) m U).differentiableAt
  have hn := (hasFDerivAt_apply (𝕜 := ℝ) n U).differentiableAt
  have h0 := (hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 5) U).differentiableAt
  have heq : (fun V : Fin 5 → ℝ ↦ (V m * V n) / V 0) = fun V ↦ (V m * V n) * (V 0)⁻¹ := by
    ext V; exact div_eq_mul_inv _ _
  have hinv_fd : fderiv ℝ (fun V : Fin 5 → ℝ ↦ (V 0)⁻¹) U (Pi.single j 1) =
      -((U 0)⁻¹ * (Pi.single j (1 : ℝ) : Fin 5 → ℝ) 0 * (U 0)⁻¹) := by
    have h := (hasFDerivAt_inv' hU).comp U (hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 5) U)
    change fderiv ℝ (Inv.inv ∘ fun V : Fin 5 → ℝ ↦ V 0) U (Pi.single j 1) = _
    rw [h.fderiv]; simp [ContinuousLinearMap.mulLeftRight_apply]
  rw [heq, fd_mul (diff_mul hm hn) (h0.fun_inv hU), fd_mul hm hn,
    (hasFDerivAt_apply (𝕜 := ℝ) m U).fderiv, (hasFDerivAt_apply (𝕜 := ℝ) n U).fderiv, hinv_fd]
  simp only [ContinuousLinearMap.proj_apply, Pi.single_apply, div_eq_mul_inv]; split_ifs <;> ring

private lemma fderiv_sq_zero {U : Fin 5 → ℝ} (g : ℝ) (j : Fin 5) :
    fderiv ℝ (fun V : Fin 5 → ℝ ↦ (g / 2) * V 0 ^ 2) U (Pi.single j 1) =
      if (0 : Fin 5) = j then g * U 0 else 0 := by
  have hfd := ((hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 5) U).pow 2).const_mul (g / 2)
  rw [hfd.fderiv]; simp [Pi.single_apply]; split_ifs <;> ring

private lemma differentiableAt_coord_div {U : Fin 5 → ℝ} (hU : U 0 ≠ 0) (m n : Fin 5) :
    DifferentiableAt ℝ (fun V : Fin 5 → ℝ ↦ (V m * V n) / V 0) U := by
  have hm := (hasFDerivAt_apply (𝕜 := ℝ) m U).differentiableAt
  have hn := (hasFDerivAt_apply (𝕜 := ℝ) n U).differentiableAt
  have h0 := (hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 5) U).differentiableAt
  have heq : (fun V : Fin 5 → ℝ ↦ (V m * V n) / V 0) = fun V ↦ (V m * V n) * (V 0)⁻¹ := by
    ext V; exact div_eq_mul_inv _ _
  rw [heq]; exact diff_mul (diff_mul hm hn) (h0.fun_inv hU)

private lemma differentiableAt_sq_zero (g : ℝ) (U : Fin 5 → ℝ) :
    DifferentiableAt ℝ (fun V : Fin 5 → ℝ ↦ (g / 2) * V 0 ^ 2) U :=
  (((hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 5) U).pow 2).const_mul (g / 2)).differentiableAt

private lemma physFluxX_eventuallyEq {g : ℝ} {U : Fin 5 → ℝ} (hU : U 0 ≠ 0) (i : Fin 5) :
    (fun V ↦ swmhdPhysFluxX g V i) =ᶠ[nhds U] fun V ↦ match i with
      | 0 => V 1 | 1 => (V 1 * V 1) / V 0 + (g / 2) * V 0 ^ 2 - (V 3 * V 3) / V 0
      | 2 => (V 1 * V 2) / V 0 - (V 3 * V 4) / V 0 | 3 => 0
      | 4 => (V 4 * V 1) / V 0 - (V 3 * V 2) / V 0 := by
  filter_upwards [(continuous_apply 0).continuousAt.eventually_ne hU] with V hV
  fin_cases i <;> simp <;> field_simp [hV]

private lemma physFluxY_eventuallyEq {g : ℝ} {U : Fin 5 → ℝ} (hU : U 0 ≠ 0) (i : Fin 5) :
    (fun V ↦ swmhdPhysFluxY g V i) =ᶠ[nhds U] fun V ↦ match i with
      | 0 => V 2 | 1 => (V 1 * V 2) / V 0 - (V 3 * V 4) / V 0
      | 2 => (V 2 * V 2) / V 0 + (g / 2) * V 0 ^ 2 - (V 4 * V 4) / V 0
      | 3 => (V 3 * V 2) / V 0 - (V 4 * V 1) / V 0 | 4 => 0 := by
  filter_upwards [(continuous_apply 0).continuousAt.eventually_ne hU] with V hV
  fin_cases i <;> simp <;> field_simp [hV]

/-- Calculus bridge for `swmhdQuasilinearMatrixX`: when `U 0 ≠ 0`, entry `(i, j)` equals
$\partial(\bm F_i)/\partial U_j(\bm U) - Q_{i, j}(\bm U)$. -/
theorem swmhdQuasilinearMatrixX_eq_fderiv_sub {g : ℝ} {U : Fin 5 → ℝ} (hU : U 0 ≠ 0)
    (i j : Fin 5) :
    swmhdQuasilinearMatrixX g U i j =
      fderiv ℝ (fun V ↦ swmhdPhysFluxX g V i) U (Pi.single j 1) - swmhdNonconsQ5 U i j := by
  rw [(physFluxX_eventuallyEq hU i).fderiv_eq]
  have hd11 := differentiableAt_coord_div hU 1 1; have hd33 := differentiableAt_coord_div hU 3 3
  have hd12 := differentiableAt_coord_div hU 1 2; have hd34 := differentiableAt_coord_div hU 3 4
  have hd41 := differentiableAt_coord_div hU 4 1; have hd32 := differentiableAt_coord_div hU 3 2
  have hdsq := differentiableAt_sq_zero g U
  fin_cases i
  · rw [(hasFDerivAt_apply (𝕜 := ℝ) 1 U).fderiv]; fin_cases j <;> simp
  · change _ = fderiv ℝ (fun V ↦ (V 1 * V 1) / V 0 + (g / 2) * V 0 ^ 2 -
        (V 3 * V 3) / V 0) U (Pi.single j 1) - _
    rw [fd_sub (diff_add hd11 hdsq) hd33, fd_add hd11 hdsq, fderiv_coord_div_zero hU 1 1 j,
      fderiv_sq_zero g j, fderiv_coord_div_zero hU 3 3 j]
    fin_cases j <;> simp only [Fin.mk_one, Fin.isValue, Fin.zero_eta, Fin.reduceFinMk,
      Fin.reduceEq, swmhdQuasilinearMatrixX_apply, swmhdNonconsQ5_apply, Nat.succ_eq_add_one,
      Nat.reduceAdd, neg_mul, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one,
      Matrix.cons_val_one, Matrix.cons_val, one_ne_zero, zero_ne_one, ↓reduceIte, add_zero,
      zero_sub, sub_zero, sub_self, sub_neg_eq_add] <;> ring
  · change _ = fderiv ℝ (fun V ↦ (V 1 * V 2) / V 0 - (V 3 * V 4) / V 0) U (Pi.single j 1) - _
    rw [fd_sub hd12 hd34, fderiv_coord_div_zero hU 1 2 j, fderiv_coord_div_zero hU 3 4 j]
    fin_cases j <;> simp
  · change _ = fderiv ℝ (fun _ : Fin 5 → ℝ ↦ (0 : ℝ)) U (Pi.single j 1) - _
    fin_cases j <;> simp
  · change _ = fderiv ℝ (fun V ↦ (V 4 * V 1) / V 0 - (V 3 * V 2) / V 0) U (Pi.single j 1) - _
    rw [fd_sub hd41 hd32, fderiv_coord_div_zero hU 4 1 j, fderiv_coord_div_zero hU 3 2 j]
    fin_cases j <;> simp only [Fin.mk_one, Fin.isValue, Fin.zero_eta, Fin.reduceFinMk,
      Fin.reduceEq, swmhdQuasilinearMatrixX_apply, swmhdNonconsQ5_apply, Nat.succ_eq_add_one,
      Nat.reduceAdd, neg_mul, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one,
      Matrix.cons_val_one, Matrix.cons_val, one_ne_zero, zero_ne_one, ↓reduceIte, add_zero,
      zero_add, zero_sub, sub_zero, sub_self, sub_neg_eq_add]; ring

/-- Calculus bridge for `swmhdQuasilinearMatrixY`: when `U 0 ≠ 0`, entry `(i, j)` equals
$\partial(\bm G_i)/\partial U_j(\bm U) - R_{i, j}(\bm U)$. -/
theorem swmhdQuasilinearMatrixY_eq_fderiv_sub {g : ℝ} {U : Fin 5 → ℝ} (hU : U 0 ≠ 0)
    (i j : Fin 5) :
    swmhdQuasilinearMatrixY g U i j =
      fderiv ℝ (fun V ↦ swmhdPhysFluxY g V i) U (Pi.single j 1) - swmhdNonconsR5 U i j := by
  rw [(physFluxY_eventuallyEq hU i).fderiv_eq]
  have hd12 := differentiableAt_coord_div hU 1 2; have hd34 := differentiableAt_coord_div hU 3 4
  have hd22 := differentiableAt_coord_div hU 2 2; have hd44 := differentiableAt_coord_div hU 4 4
  have hd32 := differentiableAt_coord_div hU 3 2; have hd41 := differentiableAt_coord_div hU 4 1
  have hdsq := differentiableAt_sq_zero g U
  fin_cases i
  · rw [(hasFDerivAt_apply (𝕜 := ℝ) 2 U).fderiv]; fin_cases j <;> simp
  · change _ = fderiv ℝ (fun V ↦ (V 1 * V 2) / V 0 - (V 3 * V 4) / V 0) U (Pi.single j 1) - _
    rw [fd_sub hd12 hd34, fderiv_coord_div_zero hU 1 2 j, fderiv_coord_div_zero hU 3 4 j]
    fin_cases j <;> simp
  · change _ = fderiv ℝ (fun V ↦ (V 2 * V 2) / V 0 + (g / 2) * V 0 ^ 2 -
        (V 4 * V 4) / V 0) U (Pi.single j 1) - _
    rw [fd_sub (diff_add hd22 hdsq) hd44, fd_add hd22 hdsq, fderiv_coord_div_zero hU 2 2 j,
      fderiv_sq_zero g j, fderiv_coord_div_zero hU 4 4 j]
    fin_cases j <;> simp only [Fin.mk_one, Fin.isValue, Fin.zero_eta, Fin.reduceFinMk,
      Fin.reduceEq, swmhdQuasilinearMatrixY_apply, swmhdNonconsR5_apply, Nat.succ_eq_add_one,
      Nat.reduceAdd, neg_mul, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one,
      Matrix.cons_val_one, Matrix.cons_val, zero_ne_one, ↓reduceIte, add_zero,
      zero_sub, sub_zero, sub_self, sub_neg_eq_add] <;> ring
  · change _ = fderiv ℝ (fun V ↦ (V 3 * V 2) / V 0 - (V 4 * V 1) / V 0) U (Pi.single j 1) - _
    rw [fd_sub hd32 hd41, fderiv_coord_div_zero hU 3 2 j, fderiv_coord_div_zero hU 4 1 j]
    fin_cases j <;> simp only [Fin.mk_one, Fin.isValue, Fin.zero_eta, Fin.reduceFinMk,
      Fin.reduceEq, swmhdQuasilinearMatrixY_apply, swmhdNonconsR5_apply, Nat.succ_eq_add_one,
      Nat.reduceAdd, neg_mul, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one,
      Matrix.cons_val_one, Matrix.cons_val, one_ne_zero, zero_ne_one, ↓reduceIte, add_zero,
      zero_add, zero_sub, sub_zero, sub_self, sub_neg_eq_add]; ring
  · change _ = fderiv ℝ (fun _ : Fin 5 → ℝ ↦ (0 : ℝ)) U (Pi.single j 1) - _
    fin_cases j <;> simp

/-- Exact $5 \times 5$ characteristic determinant of `swmhdQuasilinearMatrixX g U`:
$\det(\mu I - A_x) = (\mu - u)\bigl((\mu - u)^2 - a^2\bigr)\bigl((\mu - u)^2 - (a^2 + g h)\bigr)$.
-/
theorem swmhdQuasilinearMatrixX_char_det (g : ℝ) (U : Fin 5 → ℝ) (μ : ℝ) :
    Matrix.det (μ • (1 : Matrix (Fin 5) (Fin 5) ℝ) - swmhdQuasilinearMatrixX g U) =
      (μ - U 1 / U 0) * ((μ - U 1 / U 0) ^ 2 - (U 3 / U 0) ^ 2) *
        ((μ - U 1 / U 0) ^ 2 - ((U 3 / U 0) ^ 2 + g * U 0)) := by
  let M := μ • (1 : Matrix (Fin 5) (Fin 5) ℝ) - swmhdQuasilinearMatrixX g U
  rw [Matrix.det_succ_row M 3, Fin.sum_univ_five]
  let N := M.submatrix (3 : Fin 5).succAbove (3 : Fin 5).succAbove
  have hrow3 : ∀ j : Fin 5, j ≠ 3 → M 3 j = 0 := fun j hj ↦ by fin_cases j <;> simp_all [M]
  have h33 : M 3 3 = μ - U 1 / U 0 := by simp [M]
  rw [hrow3 0 (by decide), hrow3 1 (by decide), hrow3 2 (by decide), hrow3 4 (by decide), h33]
  simp only [mul_zero, zero_mul, add_zero, zero_add]
  have hpow6 : ((-1 : ℝ) ^ ((3 : ℕ) + 3)) = 1 := by norm_num
  rw [show ((3 : Fin 5) : ℕ) = 3 from rfl, hpow6, one_mul]
  change (μ - U 1 / U 0) * N.det = _
  rw [Matrix.det_succ_row_zero N, Fin.sum_univ_four]
  have hN00 : N 0 0 = μ := by simp [N, M, Fin.succAbove]
  have hN01 : N 0 1 = -1 := by simp [N, M, Fin.succAbove]
  have hN02 : N 0 2 = 0 := by simp [N, M, Fin.succAbove]
  have hN03 : N 0 3 = 0 := by simp [N, M, Fin.succAbove]
  rw [hN00, hN01, hN02, hN03]; simp only [mul_zero, zero_mul, add_zero]
  rw [Matrix.det_fin_three, Matrix.det_fin_three]
  dsimp [N, M]; simp [Fin.succAbove, Matrix.one_apply]; ring

/-- Exact $5 \times 5$ characteristic determinant of `swmhdQuasilinearMatrixY g U`:
$\det(\mu I - A_y) = (\mu - v)\bigl((\mu - v)^2 - b^2\bigr)\bigl((\mu - v)^2 - (b^2 + g h)\bigr)$.
-/
theorem swmhdQuasilinearMatrixY_char_det (g : ℝ) (U : Fin 5 → ℝ) (μ : ℝ) :
    Matrix.det (μ • (1 : Matrix (Fin 5) (Fin 5) ℝ) - swmhdQuasilinearMatrixY g U) =
      (μ - U 2 / U 0) * ((μ - U 2 / U 0) ^ 2 - (U 4 / U 0) ^ 2) *
        ((μ - U 2 / U 0) ^ 2 - ((U 4 / U 0) ^ 2 + g * U 0)) := by
  have hre : μ • (1 : Matrix (Fin 5) (Fin 5) ℝ) - swmhdQuasilinearMatrixY g U =
      (μ • (1 : Matrix (Fin 5) (Fin 5) ℝ) -
        swmhdQuasilinearMatrixX g (U ∘ swmhdSwapPerm5)).reindex swmhdSwapPerm5 swmhdSwapPerm5 := by
    rw [swmhdQuasilinearMatrixY_eq_reindex]
    ext i j; simp [Matrix.sub_apply, Matrix.reindex_apply, Matrix.one_apply]
  rw [hre, Matrix.det_reindex_self, swmhdQuasilinearMatrixX_char_det]; rfl

private lemma det_factor_iff (μ u a c2 : ℝ) (hc2 : 0 ≤ c2) :
    (μ - u) * ((μ - u) ^ 2 - a ^ 2) * ((μ - u) ^ 2 - c2) = 0 ↔
      μ = u ∨ μ = u + a ∨ μ = u - a ∨ μ = u + Real.sqrt c2 ∨ μ = u - Real.sqrt c2 := by
  rw [mul_eq_zero, mul_eq_zero]
  have h1 : μ - u = 0 ↔ μ = u := sub_eq_zero
  have h2 : (μ - u) ^ 2 - a ^ 2 = 0 ↔ μ = u + a ∨ μ = u - a := by
    rw [sq_sub_sq, mul_eq_zero, sub_eq_zero]
    exact ⟨fun h ↦ h.elim (fun h' ↦ Or.inr (by linarith)) (fun h' ↦ Or.inl (by linarith)),
      fun h ↦ h.elim (fun h' ↦ Or.inr (by linarith)) (fun h' ↦ Or.inl (by linarith))⟩
  have h3 : (μ - u) ^ 2 - c2 = 0 ↔ μ = u + Real.sqrt c2 ∨ μ = u - Real.sqrt c2 := by
    nth_rw 1 [← Real.sq_sqrt hc2]; rw [sq_sub_sq, mul_eq_zero, sub_eq_zero]
    exact ⟨fun h ↦ h.elim (fun h' ↦ Or.inr (by linarith)) (fun h' ↦ Or.inl (by linarith)),
      fun h ↦ h.elim (fun h' ↦ Or.inr (by linarith)) (fun h' ↦ Or.inl (by linarith))⟩
  rw [h1, h2, h3, or_assoc, or_assoc]

/-- Complete real eigenvalue spectrum of `swmhdQuasilinearMatrixX g U` when
$0 \le (U_3 / U_0)^2 + g U_0$. -/
theorem swmhdQuasilinearMatrixX_det_eq_zero_iff (g : ℝ) (U : Fin 5 → ℝ) (μ : ℝ)
    (hc : 0 ≤ (U 3 / U 0) ^ 2 + g * U 0) :
    Matrix.det (μ • (1 : Matrix (Fin 5) (Fin 5) ℝ) - swmhdQuasilinearMatrixX g U) = 0 ↔
      μ = U 1 / U 0 ∨ μ = U 1 / U 0 + U 3 / U 0 ∨ μ = U 1 / U 0 - U 3 / U 0 ∨
        μ = U 1 / U 0 + Real.sqrt ((U 3 / U 0) ^ 2 + g * U 0) ∨
        μ = U 1 / U 0 - Real.sqrt ((U 3 / U 0) ^ 2 + g * U 0) := by
  rw [swmhdQuasilinearMatrixX_char_det]
  exact det_factor_iff μ (U 1 / U 0) (U 3 / U 0) ((U 3 / U 0) ^ 2 + g * U 0) hc

/-- Complete real eigenvalue spectrum of `swmhdQuasilinearMatrixY g U` when
$0 \le (U_4 / U_0)^2 + g U_0$. -/
theorem swmhdQuasilinearMatrixY_det_eq_zero_iff (g : ℝ) (U : Fin 5 → ℝ) (μ : ℝ)
    (hc : 0 ≤ (U 4 / U 0) ^ 2 + g * U 0) :
    Matrix.det (μ • (1 : Matrix (Fin 5) (Fin 5) ℝ) - swmhdQuasilinearMatrixY g U) = 0 ↔
      μ = U 2 / U 0 ∨ μ = U 2 / U 0 + U 4 / U 0 ∨ μ = U 2 / U 0 - U 4 / U 0 ∨
        μ = U 2 / U 0 + Real.sqrt ((U 4 / U 0) ^ 2 + g * U 0) ∨
        μ = U 2 / U 0 - Real.sqrt ((U 4 / U 0) ^ 2 + g * U 0) := by
  rw [swmhdQuasilinearMatrixY_char_det]
  exact det_factor_iff μ (U 2 / U 0) (U 4 / U 0) ((U 4 / U 0) ^ 2 + g * U 0) hc

/-- Magneto-gravity characteristic wave speed $\sqrt{a_n^2 + g h}$. -/
def swmhdMagGravSpeed (g h an : ℝ) : ℝ := Real.sqrt (an ^ 2 + g * h)
theorem swmhdMagGravSpeed_def (g h an : ℝ) :
    swmhdMagGravSpeed g h an = Real.sqrt (an ^ 2 + g * h) := rfl
theorem swmhdMagGravSpeed_nonneg (g h an : ℝ) : 0 ≤ swmhdMagGravSpeed g h an := Real.sqrt_nonneg _
/-- Right-going one-sided propagation speed $\max(u_L + c_L, u_R + c_R, 0)$. -/
def swmhdSpeedPlus (uL cL uR cR : ℝ) : ℝ := max (max (uL + cL) (uR + cR)) 0
theorem swmhdSpeedPlus_def (uL cL uR cR : ℝ) :
    swmhdSpeedPlus uL cL uR cR = max (max (uL + cL) (uR + cR)) 0 := rfl
/-- Left-going one-sided propagation speed $\min(u_L - c_L, u_R - c_R, 0)$. -/
def swmhdSpeedMinus (uL cL uR cR : ℝ) : ℝ := min (min (uL - cL) (uR - cR)) 0
theorem swmhdSpeedMinus_def (uL cL uR cR : ℝ) :
    swmhdSpeedMinus uL cL uR cR = min (min (uL - cL) (uR - cR)) 0 := rfl
theorem swmhdSpeedMinus_nonpos (uL cL uR cR : ℝ) :
    swmhdSpeedMinus uL cL uR cR ≤ 0 := min_le_right _ _
theorem swmhdSpeedPlus_nonneg (uL cL uR cR : ℝ) :
    0 ≤ swmhdSpeedPlus uL cL uR cR := le_max_right _ _
theorem swmhdSpeedMinus_le_swmhdSpeedPlus (uL cL uR cR : ℝ) :
    swmhdSpeedMinus uL cL uR cR ≤ swmhdSpeedPlus uL cL uR cR :=
  (swmhdSpeedMinus_nonpos uL cL uR cR).trans (swmhdSpeedPlus_nonneg uL cL uR cR)
/-- Right-going $x$-interface speed $s_{j+1/2, k}^+$ from primitive states `WE`, `WW`. -/
def swmhdSpeedXPlus (g : ℝ) (WE WW : Fin 7 → ℝ) : ℝ := swmhdSpeedPlus (WE 1)
  (swmhdMagGravSpeed g (WE 0) (WE 3 / WE 0)) (WW 1) (swmhdMagGravSpeed g (WW 0) (WW 3 / WW 0))
theorem swmhdSpeedXPlus_def (g : ℝ) (WE WW : Fin 7 → ℝ) : swmhdSpeedXPlus g WE WW =
    swmhdSpeedPlus (WE 1) (swmhdMagGravSpeed g (WE 0) (WE 3 / WE 0))
      (WW 1) (swmhdMagGravSpeed g (WW 0) (WW 3 / WW 0)) := rfl
/-- Left-going $x$-interface speed $s_{j+1/2, k}^-$ from primitive states `WE`, `WW`. -/
def swmhdSpeedXMinus (g : ℝ) (WE WW : Fin 7 → ℝ) : ℝ := swmhdSpeedMinus (WE 1)
  (swmhdMagGravSpeed g (WE 0) (WE 3 / WE 0)) (WW 1) (swmhdMagGravSpeed g (WW 0) (WW 3 / WW 0))
theorem swmhdSpeedXMinus_def (g : ℝ) (WE WW : Fin 7 → ℝ) : swmhdSpeedXMinus g WE WW =
    swmhdSpeedMinus (WE 1) (swmhdMagGravSpeed g (WE 0) (WE 3 / WE 0))
      (WW 1) (swmhdMagGravSpeed g (WW 0) (WW 3 / WW 0)) := rfl
/-- Right-going $y$-interface speed $s_{j, k+1/2}^+$ from primitive states `WN`, `WS`. -/
def swmhdSpeedYPlus (g : ℝ) (WN WS : Fin 7 → ℝ) : ℝ := swmhdSpeedPlus (WN 2)
  (swmhdMagGravSpeed g (WN 0) (WN 4 / WN 0)) (WS 2) (swmhdMagGravSpeed g (WS 0) (WS 4 / WS 0))
theorem swmhdSpeedYPlus_def (g : ℝ) (WN WS : Fin 7 → ℝ) : swmhdSpeedYPlus g WN WS =
    swmhdSpeedPlus (WN 2) (swmhdMagGravSpeed g (WN 0) (WN 4 / WN 0))
      (WS 2) (swmhdMagGravSpeed g (WS 0) (WS 4 / WS 0)) := rfl
/-- Left-going $y$-interface speed $s_{j, k+1/2}^-$ from primitive states `WN`, `WS`. -/
def swmhdSpeedYMinus (g : ℝ) (WN WS : Fin 7 → ℝ) : ℝ := swmhdSpeedMinus (WN 2)
  (swmhdMagGravSpeed g (WN 0) (WN 4 / WN 0)) (WS 2) (swmhdMagGravSpeed g (WS 0) (WS 4 / WS 0))
theorem swmhdSpeedYMinus_def (g : ℝ) (WN WS : Fin 7 → ℝ) : swmhdSpeedYMinus g WN WS =
    swmhdSpeedMinus (WN 2) (swmhdMagGravSpeed g (WN 0) (WN 4 / WN 0))
      (WS 2) (swmhdMagGravSpeed g (WS 0) (WS 4 / WS 0)) := rfl

theorem swmhdSpeedXMinus_nonpos (g : ℝ) (WE WW : Fin 7 → ℝ) :
    swmhdSpeedXMinus g WE WW ≤ 0 := swmhdSpeedMinus_nonpos _ _ _ _
theorem swmhdSpeedXPlus_nonneg (g : ℝ) (WE WW : Fin 7 → ℝ) :
    0 ≤ swmhdSpeedXPlus g WE WW := swmhdSpeedPlus_nonneg _ _ _ _
theorem swmhdSpeedXMinus_le_swmhdSpeedXPlus (g : ℝ) (WE WW : Fin 7 → ℝ) :
    swmhdSpeedXMinus g WE WW ≤ swmhdSpeedXPlus g WE WW :=
  swmhdSpeedMinus_le_swmhdSpeedPlus _ _ _ _
theorem swmhdSpeedYMinus_nonpos (g : ℝ) (WN WS : Fin 7 → ℝ) :
    swmhdSpeedYMinus g WN WS ≤ 0 := swmhdSpeedMinus_nonpos _ _ _ _
theorem swmhdSpeedYPlus_nonneg (g : ℝ) (WN WS : Fin 7 → ℝ) :
    0 ≤ swmhdSpeedYPlus g WN WS := swmhdSpeedPlus_nonneg _ _ _ _
theorem swmhdSpeedYMinus_le_swmhdSpeedYPlus (g : ℝ) (WN WS : Fin 7 → ℝ) :
    swmhdSpeedYMinus g WN WS ≤ swmhdSpeedYPlus g WN WS :=
  swmhdSpeedMinus_le_swmhdSpeedPlus _ _ _ _

private lemma speedMinus_le_left {uL cL uR cR : ℝ} (hcL : 0 ≤ cL) :
    swmhdSpeedMinus uL cL uR cR ≤ uL :=
  ((min_le_left _ _).trans (min_le_left _ _)).trans (sub_le_self _ hcL)

private lemma speedMinus_le_right {uL cL uR cR : ℝ} (hcR : 0 ≤ cR) :
    swmhdSpeedMinus uL cL uR cR ≤ uR :=
  ((min_le_left _ _).trans (min_le_right _ _)).trans (sub_le_self _ hcR)

private lemma left_le_speedPlus {uL cL uR cR : ℝ} (hcL : 0 ≤ cL) :
    uL ≤ swmhdSpeedPlus uL cL uR cR :=
  (le_add_of_nonneg_right hcL).trans ((le_max_left _ _).trans (le_max_left _ _))

private lemma right_le_speedPlus {uL cL uR cR : ℝ} (hcR : 0 ≤ cR) :
    uR ≤ swmhdSpeedPlus uL cL uR cR :=
  (le_add_of_nonneg_right hcR).trans ((le_max_right _ _).trans (le_max_left _ _))

theorem swmhdSpeedXMinus_le_left (g : ℝ) (WE WW : Fin 7 → ℝ) :
    swmhdSpeedXMinus g WE WW ≤ WE 1 := speedMinus_le_left (swmhdMagGravSpeed_nonneg _ _ _)
theorem left_le_swmhdSpeedXPlus (g : ℝ) (WE WW : Fin 7 → ℝ) :
    WE 1 ≤ swmhdSpeedXPlus g WE WW := left_le_speedPlus (swmhdMagGravSpeed_nonneg _ _ _)
theorem swmhdSpeedXMinus_le_right (g : ℝ) (WE WW : Fin 7 → ℝ) :
    swmhdSpeedXMinus g WE WW ≤ WW 1 := speedMinus_le_right (swmhdMagGravSpeed_nonneg _ _ _)
theorem right_le_swmhdSpeedXPlus (g : ℝ) (WE WW : Fin 7 → ℝ) :
    WW 1 ≤ swmhdSpeedXPlus g WE WW := right_le_speedPlus (swmhdMagGravSpeed_nonneg _ _ _)
theorem swmhdSpeedYMinus_le_left (g : ℝ) (WN WS : Fin 7 → ℝ) :
    swmhdSpeedYMinus g WN WS ≤ WN 2 := speedMinus_le_left (swmhdMagGravSpeed_nonneg _ _ _)
theorem left_le_swmhdSpeedYPlus (g : ℝ) (WN WS : Fin 7 → ℝ) :
    WN 2 ≤ swmhdSpeedYPlus g WN WS := left_le_speedPlus (swmhdMagGravSpeed_nonneg _ _ _)
theorem swmhdSpeedYMinus_le_right (g : ℝ) (WN WS : Fin 7 → ℝ) :
    swmhdSpeedYMinus g WN WS ≤ WS 2 := speedMinus_le_right (swmhdMagGravSpeed_nonneg _ _ _)
theorem right_le_swmhdSpeedYPlus (g : ℝ) (WN WS : Fin 7 → ℝ) :
    WS 2 ≤ swmhdSpeedYPlus g WN WS := right_le_speedPlus (swmhdMagGravSpeed_nonneg _ _ _)

private lemma abs_le_magGravSpeed {g h an : ℝ} (hg : 0 ≤ g) (hh : 0 ≤ h) :
    |an| ≤ swmhdMagGravSpeed g h an := by
  rw [swmhdMagGravSpeed_def, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by linarith [mul_nonneg hg hh])

private lemma det_eigenvalue_mem_Icc {u an h c sMin sMax μ : ℝ}
    (hg : 0 ≤ c) (hh : 0 ≤ h)
    (hlo : sMin ≤ u - swmhdMagGravSpeed c h an) (hhi : u + swmhdMagGravSpeed c h an ≤ sMax)
    (hspec : μ = u ∨ μ = u + an ∨ μ = u - an ∨
      μ = u + Real.sqrt (an ^ 2 + c * h) ∨ μ = u - Real.sqrt (an ^ 2 + c * h)) :
    μ ∈ Set.Icc sMin sMax := by
  have hc := abs_le_magGravSpeed (an := an) hg hh; have ha := abs_le.mp hc
  have hc0 : 0 ≤ swmhdMagGravSpeed c h an := swmhdMagGravSpeed_nonneg c h an
  change μ = u ∨ μ = u + an ∨ μ = u - an ∨
    μ = u + swmhdMagGravSpeed c h an ∨ μ = u - swmhdMagGravSpeed c h an at hspec
  rcases hspec with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by linarith, by linarith⟩

/-- Eigenvalue enclosure on the left ($W^{\mathrm{E}}$) side of an $x$-interface. -/
theorem swmhdQuasilinearMatrixX_eigenvalue_mem_Icc_left {g : ℝ} {WE WW : Fin 7 → ℝ}
    (hg : 0 ≤ g) (hWE : 0 < WE 0) {μ : ℝ}
    (hμ : Matrix.det (μ • (1 : Matrix (Fin 5) (Fin 5) ℝ) -
      swmhdQuasilinearMatrixX g (fun k ↦ swmhdOfPrim WE (Fin.castAdd 2 k))) = 0) :
    μ ∈ Set.Icc (swmhdSpeedXMinus g WE WW) (swmhdSpeedXPlus g WE WW) := by
  have hspec := (swmhdQuasilinearMatrixX_det_eq_zero_iff g _ μ
    (add_nonneg (sq_nonneg _) (mul_nonneg hg hWE.le))).mp hμ
  rw [show (fun k ↦ swmhdOfPrim WE (Fin.castAdd 2 k)) 1 /
      (fun k ↦ swmhdOfPrim WE (Fin.castAdd 2 k)) 0 = WE 1 from
    mul_div_cancel_left₀ _ hWE.ne'] at hspec
  exact det_eigenvalue_mem_Icc hg hWE.le ((min_le_left _ _).trans (min_le_left _ _))
    ((le_max_left _ _).trans (le_max_left _ _)) hspec

/-- Eigenvalue enclosure on the right ($W^{\mathrm{W}}$) side of an $x$-interface. -/
theorem swmhdQuasilinearMatrixX_eigenvalue_mem_Icc_right {g : ℝ} {WE WW : Fin 7 → ℝ}
    (hg : 0 ≤ g) (hWW : 0 < WW 0) {μ : ℝ}
    (hμ : Matrix.det (μ • (1 : Matrix (Fin 5) (Fin 5) ℝ) -
      swmhdQuasilinearMatrixX g (fun k ↦ swmhdOfPrim WW (Fin.castAdd 2 k))) = 0) :
    μ ∈ Set.Icc (swmhdSpeedXMinus g WE WW) (swmhdSpeedXPlus g WE WW) := by
  have hspec := (swmhdQuasilinearMatrixX_det_eq_zero_iff g _ μ
    (add_nonneg (sq_nonneg _) (mul_nonneg hg hWW.le))).mp hμ
  rw [show (fun k ↦ swmhdOfPrim WW (Fin.castAdd 2 k)) 1 /
      (fun k ↦ swmhdOfPrim WW (Fin.castAdd 2 k)) 0 = WW 1 from
    mul_div_cancel_left₀ _ hWW.ne'] at hspec
  exact det_eigenvalue_mem_Icc hg hWW.le ((min_le_left _ _).trans (min_le_right _ _))
    ((le_max_right _ _).trans (le_max_left _ _)) hspec

/-- Eigenvalue enclosure on the bottom ($W^{\mathrm{N}}$) side of a $y$-interface. -/
theorem swmhdQuasilinearMatrixY_eigenvalue_mem_Icc_left {g : ℝ} {WN WS : Fin 7 → ℝ}
    (hg : 0 ≤ g) (hWN : 0 < WN 0) {μ : ℝ}
    (hμ : Matrix.det (μ • (1 : Matrix (Fin 5) (Fin 5) ℝ) -
      swmhdQuasilinearMatrixY g (fun k ↦ swmhdOfPrim WN (Fin.castAdd 2 k))) = 0) :
    μ ∈ Set.Icc (swmhdSpeedYMinus g WN WS) (swmhdSpeedYPlus g WN WS) := by
  have hspec := (swmhdQuasilinearMatrixY_det_eq_zero_iff g _ μ
    (add_nonneg (sq_nonneg _) (mul_nonneg hg hWN.le))).mp hμ
  rw [show (fun k ↦ swmhdOfPrim WN (Fin.castAdd 2 k)) 2 /
      (fun k ↦ swmhdOfPrim WN (Fin.castAdd 2 k)) 0 = WN 2 from
    mul_div_cancel_left₀ _ hWN.ne'] at hspec
  exact det_eigenvalue_mem_Icc hg hWN.le ((min_le_left _ _).trans (min_le_left _ _))
    ((le_max_left _ _).trans (le_max_left _ _)) hspec

/-- Eigenvalue enclosure on the top ($W^{\mathrm{S}}$) side of a $y$-interface. -/
theorem swmhdQuasilinearMatrixY_eigenvalue_mem_Icc_right {g : ℝ} {WN WS : Fin 7 → ℝ}
    (hg : 0 ≤ g) (hWS : 0 < WS 0) {μ : ℝ}
    (hμ : Matrix.det (μ • (1 : Matrix (Fin 5) (Fin 5) ℝ) -
      swmhdQuasilinearMatrixY g (fun k ↦ swmhdOfPrim WS (Fin.castAdd 2 k))) = 0) :
    μ ∈ Set.Icc (swmhdSpeedYMinus g WN WS) (swmhdSpeedYPlus g WN WS) := by
  have hspec := (swmhdQuasilinearMatrixY_det_eq_zero_iff g _ μ
    (add_nonneg (sq_nonneg _) (mul_nonneg hg hWS.le))).mp hμ
  rw [show (fun k ↦ swmhdOfPrim WS (Fin.castAdd 2 k)) 2 /
      (fun k ↦ swmhdOfPrim WS (Fin.castAdd 2 k)) 0 = WS 2 from
    mul_div_cancel_left₀ _ hWS.ne'] at hspec
  exact det_eigenvalue_mem_Icc hg hWS.le ((min_le_left _ _).trans (min_le_right _ _))
    ((le_max_right _ _).trans (le_max_left _ _)) hspec

end Eigenstructure

end Papers.arxiv_2212_02682
