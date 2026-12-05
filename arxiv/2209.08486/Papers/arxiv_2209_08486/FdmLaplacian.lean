module

/- Source paper attribution (adapted work):
   Adapted from: Pelin G. Geredeli, Carson Givens, and Ahmed Zytoon, "Numerical Approximations
   for the Null Controllers of Structurally Damped Plate Dynamics", arXiv:2209.08486 (v1),
   https://arxiv.org/abs/2209.08486.
   Copyright (c) 2022 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original authors or licensors is implied.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.DirichletLaplacian
public import TauCeti.Analysis.Matrix.L2OpNorm

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# 2D Finite-Difference Dirichlet Laplacian and Spectral Lower Bounds

This module formalizes the 2D uniform finite-difference Dirichlet Laplacian `D_N` on
`Ω = (0, a)^2` (`a > 0`, `n : ℕ`, `h = a / (n + 1)`, `N = n^2`) from Section 3 of
Geredeli–Givens–Zytoon (`arXiv:2209.08486v1`), built directly on `Matrix.poissonTridiag`,
`Matrix.dstOneMatrix`, `Matrix.kroneckerSum`, and `Matrix.Norms.L2Operator`.

## Main declarations

* `Papers.arxiv_2209_08486.fdmStep`,
  `Papers.arxiv_2209_08486.fdmStep_pos`,
  `Papers.arxiv_2209_08486.tendsto_fdmStep_zero`,
  `Papers.arxiv_2209_08486.fdmGridCoord`,
  `Papers.arxiv_2209_08486.fdmGridCoord_mem_Ioo`,
  `Papers.arxiv_2209_08486.fdmGridEquiv`: uniform spatial step `h = a / (n + 1)`,
  interior grid coordinates in `(0, a)`, and canonical row-major grid bijection
  `Fin n × Fin n ≃ Fin (n * n)`.
* `Papers.arxiv_2209_08486.fdmMatrixE`,
  `Papers.arxiv_2209_08486.isSymm_fdmMatrixE`,
  `Papers.arxiv_2209_08486.posDef_fdmMatrixE`,
  `Papers.arxiv_2209_08486.fdmMatrixF`,
  `Papers.arxiv_2209_08486.isSymm_fdmMatrixF`,
  `Papers.arxiv_2209_08486.posDef_fdmMatrixF`: 1D tridiagonal matrix `E_n` and
  diagonal block `F_n = E_n + 2 I_n` with exact entry characterizations.
* `Papers.arxiv_2209_08486.fdmLaplacian`,
  `Papers.arxiv_2209_08486.fdmLaplacian_eq_kronecker`,
  `Papers.arxiv_2209_08486.fdmLaplacian_apply_diag_block`,
  `Papers.arxiv_2209_08486.fdmLaplacian_apply_adj_block`,
  `Papers.arxiv_2209_08486.fdmLaplacian_apply_off_block`,
  `Papers.arxiv_2209_08486.gridEval`,
  `Papers.arxiv_2209_08486.fdmLaplacian_mulVec_apply`: 2D Dirichlet Laplacian `D_N`,
  its Kronecker-sum representation, exact block tridiagonal structure, and 5-point central
  difference stencil.
* `Papers.arxiv_2209_08486.fdmDstTwo`,
  `Papers.arxiv_2209_08486.isSymm_fdmDstTwo`,
  `Papers.arxiv_2209_08486.fdmDstTwo_mul_self`,
  `Papers.arxiv_2209_08486.fdmDstTwo_mem_orthogonalGroup`,
  `Papers.arxiv_2209_08486.isUnit_fdmDstTwo`,
  `Papers.arxiv_2209_08486.fdmEig`,
  `Papers.arxiv_2209_08486.fdmEig_eq_add_poissonTridiagEig`,
  `Papers.arxiv_2209_08486.fdmEig_pos`,
  `Papers.arxiv_2209_08486.fdmLaplacian_eq_dst_diagonal`,
  `Papers.arxiv_2209_08486.isSymm_fdmLaplacian`,
  `Papers.arxiv_2209_08486.posDef_fdmLaplacian`,
  `Papers.arxiv_2209_08486.isUnit_fdmLaplacian`,
  `Papers.arxiv_2209_08486.fdmLaplacian_inv_eq_dst_diagonal`: 2D DST-I orthogonal
  diagonalization and exact spectrum of `D_N` and `D_N⁻¹`.
* `Papers.arxiv_2209_08486.fdmMinEig`,
  `Papers.arxiv_2209_08486.fdmMinEig_eq_fdmEig_zero`,
  `Papers.arxiv_2209_08486.fdmMinEig_eq_eight_mul_sin_sq`,
  `Papers.arxiv_2209_08486.fdmMinEig_le_fdmEig`,
  `Papers.arxiv_2209_08486.eight_div_sq_le_fdmMinEig`,
  `Papers.arxiv_2209_08486.fdmMinEig_pos`,
  `Papers.arxiv_2209_08486.tendsto_fdmMinEig`,
  `Papers.arxiv_2209_08486.fdmMinEig_mul_norm_sq_le_inner`,
  `Papers.arxiv_2209_08486.fdmMinEig_le_eigenvalues_fdmLaplacian`,
  `Papers.arxiv_2209_08486.eight_div_sq_le_eigenvalues_fdmLaplacian`,
  `Papers.arxiv_2209_08486.l2_opNorm_inv_fdmLaplacian_le`: smallest eigenvalue,
  uniform-in-`n` positive lower bound `8 / a^2`, repaired asymptotic limit `2π^2 / a^2`, Rayleigh
  lower bound, and uniform inverse operator norm bound `‖D_N⁻¹‖ ≤ a^2 / 8`.
* `Papers.arxiv_2209_08486.fdmLaplacian_one_eq`,
  `Papers.arxiv_2209_08486.fdmMinEig_one_eq`,
  `Papers.arxiv_2209_08486.eight_div_sq_le_fdmMinEig_one`,
  `Papers.arxiv_2209_08486.fdmMinEig_two_eq`: concrete `n = 1` and `n = 2`
  non-vacuity checks.

## Source correspondence

* `main.tex` (Section 3, lines 416–486 & 647–674):
  * Grid setup (lines 416–418): `fdmStep`, `fdmGridCoord`, `fdmGridCoord_mem_Ioo`,
    `fdmGridEquiv`.
  * 5-point central difference stencil `\eqref{FDF}` (lines 419–429): `gridEval`,
    `fdmLaplacian_mulVec_apply`.
  * Block tridiagonal matrix `D_N` `\eqref{MBN}` and `F_n` (lines 459–486): `fdmMatrixF`,
    `fdmLaplacian`, `fdmLaplacian_apply_diag_block`, `fdmLaplacian_apply_adj_block`,
    `fdmLaplacian_apply_off_block`.
  * Kronecker-sum form and `E_n` (lines 648–664): `fdmMatrixE`, `fdmLaplacian_eq_kronecker`.
  * 2D DST-I spectrum, smallest eigenvalue, limit, and `‖D_N⁻¹‖` bound (lines 665–674):
    `fdmDstTwo`, `fdmEig`, `fdmLaplacian_eq_dst_diagonal`, `isSymm_fdmLaplacian`,
    `posDef_fdmLaplacian`, `isUnit_fdmLaplacian`, `fdmMinEig`, `fdmMinEig_eq_fdmEig_zero`,
    `fdmMinEig_eq_eight_mul_sin_sq`, `fdmMinEig_le_fdmEig`, `eight_div_sq_le_fdmMinEig`,
    `tendsto_fdmMinEig`, `fdmMinEig_mul_norm_sq_le_inner`,
    `eight_div_sq_le_eigenvalues_fdmLaplacian`, `l2_opNorm_inv_fdmLaplacian_le`.

## Formalization Notes

* In `main.tex` (`arXiv:2209.08486v1`, line 671), the limit of the
  smallest eigenvalue `λ_{1,1} = 8 sin^2(h π / (2a)) / h^2` as `h → 0` is printed as `2π / a^2`
  with a missing exponent on `π`; the true limit is `2π^2 / a^2` (`tendsto_fdmMinEig`).
-/

@[expose] public section

open scoped InnerProductSpace Kronecker Matrix

namespace Papers.arxiv_2209_08486

/-! ### 1. Grid Geometry and 1D Stencil Matrices -/

section GridAndMatrices

/-- Uniform finite-difference mesh spacing `h = a / (n + 1)` on `(0, a)` with `n` interior
grid points per coordinate direction. -/
noncomputable def fdmStep (a : ℝ) (n : ℕ) : ℝ :=
  a / ((n : ℝ) + 1)

/-- Definitional unfolding of `fdmStep`. -/
theorem fdmStep_def (a : ℝ) (n : ℕ) : fdmStep a n = a / ((n : ℝ) + 1) :=
  rfl

/-- Positivity of the mesh spacing `fdmStep a n` whenever `a > 0`. -/
theorem fdmStep_pos {a : ℝ} (ha : 0 < a) (n : ℕ) : 0 < fdmStep a n := by
  rw [fdmStep_def]
  positivity

/-- The mesh spacing `fdmStep a n` tends to `0` as `n → ∞`. -/
theorem tendsto_fdmStep_zero (a : ℝ) :
    Filter.Tendsto (fdmStep a) Filter.atTop (nhds 0) := by
  have hfun : fdmStep a = fun n : ℕ ↦ a / ((n : ℝ) + 1) := funext (fdmStep_def a)
  rw [hfun]
  exact tendsto_const_nhds.div_atTop
    (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)

/-- The `i`-th interior 1D grid coordinate `x_{i+1} = (i + 1) * h` on `(0, a)`. -/
noncomputable def fdmGridCoord (a : ℝ) (n : ℕ) (i : Fin n) : ℝ :=
  ((i.1 : ℝ) + 1) * fdmStep a n

/-- Definitional unfolding of `fdmGridCoord`. -/
theorem fdmGridCoord_def (a : ℝ) (n : ℕ) (i : Fin n) :
    fdmGridCoord a n i = ((i.1 : ℝ) + 1) * fdmStep a n :=
  rfl

/-- Every interior grid coordinate `fdmGridCoord a n i` lies strictly in `(0, a)` when `a > 0`. -/
theorem fdmGridCoord_mem_Ioo {a : ℝ} (ha : 0 < a) (n : ℕ) (i : Fin n) :
    fdmGridCoord a n i ∈ Set.Ioo 0 a := by
  rw [fdmGridCoord_def, fdmStep_def]
  refine ⟨by positivity, ?_⟩
  have hi : (i.1 : ℝ) + 1 < (n : ℝ) + 1 := by exact_mod_cast Nat.succ_lt_succ i.isLt
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  calc ((i.1 : ℝ) + 1) * (a / ((n : ℝ) + 1))
      < ((n : ℝ) + 1) * (a / ((n : ℝ) + 1)) :=
        mul_lt_mul_of_pos_right hi (div_pos ha hn)
    _ = a := mul_div_cancel₀ a hn.ne'

/-- Canonical row-major bijection `Fin n × Fin n ≃ Fin (n * n)` identifying 2D grid indices
`(i, j)` with stacked vectors of length `N = n^2`. -/
def fdmGridEquiv (n : ℕ) : Fin n × Fin n ≃ Fin (n * n) :=
  finProdFinEquiv

/-- Definitional unfolding of `fdmGridEquiv`. -/
theorem fdmGridEquiv_def (n : ℕ) : fdmGridEquiv n = finProdFinEquiv :=
  rfl

/-- Row-major flat index formula `(fdmGridEquiv n ij).1 = ij.2.1 + n * ij.1.1`. -/
@[simp, grind =]
theorem fdmGridEquiv_apply (n : ℕ) (ij : Fin n × Fin n) :
    (fdmGridEquiv n ij).1 = ij.2.1 + n * ij.1.1 :=
  rfl

/-- Inverse row-major unstacking formula for `fdmGridEquiv`. -/
@[simp, grind =]
theorem fdmGridEquiv_symm_apply (n : ℕ) (k : Fin (n * n)) :
    (fdmGridEquiv n).symm k = (k.divNat, k.modNat) :=
  rfl

/-- The `n × n` tridiagonal 1D Dirichlet Laplacian matrix `E_n` with `2` on the diagonal and `-1`
on the first sub- and super-diagonals. -/
def fdmMatrixE (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.poissonTridiag n

/-- Definitional unfolding of `fdmMatrixE`. -/
theorem fdmMatrixE_def (n : ℕ) : fdmMatrixE n = Matrix.poissonTridiag n :=
  rfl

/-- Entry formula for `fdmMatrixE`. -/
@[simp, grind =]
theorem fdmMatrixE_apply (n : ℕ) (i j : Fin n) :
    fdmMatrixE n i j =
      if i.1 = j.1 then 2
      else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then -1
      else 0 := by
  rw [fdmMatrixE_def, Matrix.poissonTridiag_apply]

/-- `fdmMatrixE n` is symmetric. -/
theorem isSymm_fdmMatrixE (n : ℕ) : (fdmMatrixE n).IsSymm :=
  Matrix.isSymm_poissonTridiag n

/-- `fdmMatrixE n` is symmetric positive definite. -/
theorem posDef_fdmMatrixE (n : ℕ) : (fdmMatrixE n).PosDef :=
  Matrix.posDef_poissonTridiag n

/-- The `n × n` diagonal block `F_n = E_n + 2 I_n` of the 2D finite-difference Laplacian `D_N`,
with `4` on the diagonal, `-1` on the first sub- and super-diagonals, and `0` elsewhere. -/
def fdmMatrixF (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.poissonTridiag n + (2 : ℝ) • 1

/-- Definitional unfolding of `fdmMatrixF`. -/
theorem fdmMatrixF_def (n : ℕ) : fdmMatrixF n = Matrix.poissonTridiag n + (2 : ℝ) • 1 :=
  rfl

/-- Entry formula for `fdmMatrixF`. -/
@[simp, grind =]
theorem fdmMatrixF_apply (n : ℕ) (i j : Fin n) :
    fdmMatrixF n i j =
      if i.1 = j.1 then 4
      else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then -1
      else 0 := by
  rw [fdmMatrixF_def, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.poissonTridiag_apply, smul_eq_mul]
  by_cases hij : i.1 = j.1
  · have hij' : i = j := Fin.ext hij
    simp [hij']
    norm_num
  · have hij' : i ≠ j := fun h ↦ hij (congr_arg Fin.val h)
    simp [hij, hij']

/-- Diagonal entries of `fdmMatrixF n` equal `4`. -/
theorem fdmMatrixF_apply_self (n : ℕ) (i : Fin n) : fdmMatrixF n i i = 4 := by
  simp

/-- Superdiagonal entries (`i + 1 = j`) of `fdmMatrixF n` equal `-1`. -/
theorem fdmMatrixF_apply_superdiag {n : ℕ} {i j : Fin n} (hij : i.1 + 1 = j.1) :
    fdmMatrixF n i j = -1 := by
  have hne : i.1 ≠ j.1 := by omega
  simp [hne, hij]

/-- Subdiagonal entries (`j + 1 = i`) of `fdmMatrixF n` equal `-1`. -/
theorem fdmMatrixF_apply_subdiag {n : ℕ} {i j : Fin n} (hij : j.1 + 1 = i.1) :
    fdmMatrixF n i j = -1 := by
  have hne : i.1 ≠ j.1 := by omega
  simp [hne, hij]

/-- Adjacent sub- or super-diagonal entries (`i + 1 = j ∨ j + 1 = i`) of `fdmMatrixF n` equal
`-1`. -/
theorem fdmMatrixF_apply_of_adj {n : ℕ} {i j : Fin n}
    (hij : i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) : fdmMatrixF n i j = -1 := by
  rcases hij with h | h
  · exact fdmMatrixF_apply_superdiag h
  · exact fdmMatrixF_apply_subdiag h

/-- Off-tridiagonal entries of `fdmMatrixF n` equal `0`. -/
theorem fdmMatrixF_apply_off {n : ℕ} {i j : Fin n} (hne : i ≠ j)
    (h1 : i.1 + 1 ≠ j.1) (h2 : j.1 + 1 ≠ i.1) : fdmMatrixF n i j = 0 := by
  have hne_val : i.1 ≠ j.1 := fun h ↦ hne (Fin.ext h)
  simp [hne_val, h1, h2]

/-- `fdmMatrixF n` is symmetric. -/
theorem isSymm_fdmMatrixF (n : ℕ) : (fdmMatrixF n).IsSymm := by
  rw [fdmMatrixF_def]
  exact (Matrix.isSymm_poissonTridiag n).add (Matrix.isSymm_one.smul 2)

/-- `fdmMatrixF n` is symmetric positive definite. -/
theorem posDef_fdmMatrixF (n : ℕ) : (fdmMatrixF n).PosDef := by
  rw [fdmMatrixF_def]
  exact (Matrix.posDef_poissonTridiag n).add_posSemidef
    (Matrix.PosSemidef.one.smul (by norm_num))

end GridAndMatrices

/-! ### 2. 2D Finite-Difference Dirichlet Laplacian, Block Form, and 5-Point Stencil -/

section Laplacian2D

/-- The `n^2 × n^2` 2D finite-difference Dirichlet Laplacian `D_N = (1 / h^2) (E_n ⊕ E_n)` on the
interior grid `Fin n × Fin n` of `(0, a)^2`. -/
noncomputable def fdmLaplacian (a : ℝ) (n : ℕ) :
    Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ :=
  (1 / (fdmStep a n) ^ 2) • Matrix.kroneckerSum (Matrix.poissonTridiag n) (Matrix.poissonTridiag n)

/-- Definitional unfolding of `fdmLaplacian`. -/
theorem fdmLaplacian_def (a : ℝ) (n : ℕ) :
    fdmLaplacian a n =
      (1 / (fdmStep a n) ^ 2) •
        Matrix.kroneckerSum (Matrix.poissonTridiag n) (Matrix.poissonTridiag n) :=
  rfl

/-- Entry formula for `fdmLaplacian`. -/
@[simp, grind =]
theorem fdmLaplacian_apply (a : ℝ) (n : ℕ) (ij₁ ij₂ : Fin n × Fin n) :
    fdmLaplacian a n ij₁ ij₂ =
      (1 / (fdmStep a n) ^ 2) *
        ((if ij₁.2 = ij₂.2 then Matrix.poissonTridiag n ij₁.1 ij₂.1 else 0) +
          (if ij₁.1 = ij₂.1 then Matrix.poissonTridiag n ij₁.2 ij₂.2 else 0)) := by
  rw [fdmLaplacian_def, Matrix.smul_apply, Matrix.kroneckerSum_apply, smul_eq_mul]

/-- Kronecker-sum representation `D_N = (1 / h^2) • (1 ⊗ₖ E_n + E_n ⊗ₖ 1)`. -/
theorem fdmLaplacian_eq_kronecker (a : ℝ) (n : ℕ) :
    fdmLaplacian a n =
      (1 / (fdmStep a n) ^ 2) •
        ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ fdmMatrixE n +
          fdmMatrixE n ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) := by
  rw [fdmLaplacian_def, Matrix.kroneckerSum_def, fdmMatrixE_def, add_comm]

/-- Diagonal block entries (`i₁ = i₂`) of `fdmLaplacian a n` equal `(1 / h^2) * F_n`. -/
theorem fdmLaplacian_apply_diag_block (a : ℝ) (n : ℕ) (i j₁ j₂ : Fin n) :
    fdmLaplacian a n (i, j₁) (i, j₂) = (1 / (fdmStep a n) ^ 2) * fdmMatrixF n j₁ j₂ := by
  rw [fdmLaplacian_apply, fdmMatrixF_def, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.poissonTridiag_apply]
  simp only [ite_true, smul_eq_mul, eq_comm]
  by_cases hj : j₁ = j₂
  · subst hj; simp
  · simp [hj]

/-- Adjacent off-diagonal block entries (`i₁ + 1 = i₂ ∨ i₂ + 1 = i₁`) of `fdmLaplacian a n` equal
`(1 / h^2) * (-I_n)`. -/
theorem fdmLaplacian_apply_adj_block (a : ℝ) {n : ℕ} {i₁ i₂ : Fin n}
    (hij : i₁.1 + 1 = i₂.1 ∨ i₂.1 + 1 = i₁.1) (j₁ j₂ : Fin n) :
    fdmLaplacian a n (i₁, j₁) (i₂, j₂) =
      (1 / (fdmStep a n) ^ 2) * (-(1 : Matrix (Fin n) (Fin n) ℝ) j₁ j₂) := by
  have hne_val : i₁.1 ≠ i₂.1 := by omega
  have hne : i₁ ≠ i₂ := fun h ↦ hne_val (congr_arg Fin.val h)
  rw [fdmLaplacian_apply, Matrix.poissonTridiag_apply, Matrix.one_apply]
  by_cases hj : j₁ = j₂ <;> simp [hne, hne_val, hij, hj]

/-- Distant off-diagonal block entries (`i₁ ≠ i₂`, `i₁ + 1 ≠ i₂`, `i₂ + 1 ≠ i₁`) of
`fdmLaplacian a n` vanish. -/
theorem fdmLaplacian_apply_off_block (a : ℝ) {n : ℕ} {i₁ i₂ : Fin n}
    (hne : i₁ ≠ i₂) (h1 : i₁.1 + 1 ≠ i₂.1) (h2 : i₂.1 + 1 ≠ i₁.1) (j₁ j₂ : Fin n) :
    fdmLaplacian a n (i₁, j₁) (i₂, j₂) = 0 := by
  have hne_val : i₁.1 ≠ i₂.1 := fun h ↦ hne (Fin.ext h)
  rw [fdmLaplacian_apply, Matrix.poissonTridiag_apply]
  simp [hne, hne_val, h1, h2]

/-- Zero-padded grid evaluation of `w : Fin n × Fin n → ℝ` at integer lattice coordinates
`(i, j) ∈ ℤ × ℤ`, returning `0` outside `{0, …, n - 1}^2` (homogeneous Dirichlet boundary
extension). -/
def gridEval {n : ℕ} (w : Fin n × Fin n → ℝ) (i j : ℤ) : ℝ :=
  if hi : 0 ≤ i ∧ i < n then
    if hj : 0 ≤ j ∧ j < n then
      w (⟨i.toNat, by omega⟩, ⟨j.toNat, by omega⟩)
    else 0
  else 0

/-- Definitional unfolding of `gridEval`. -/
theorem gridEval_def {n : ℕ} (w : Fin n × Fin n → ℝ) (i j : ℤ) :
    gridEval w i j =
      if hi : 0 ≤ i ∧ i < n then
        if hj : 0 ≤ j ∧ j < n then
          w (⟨i.toNat, by omega⟩, ⟨j.toNat, by omega⟩)
        else 0
      else 0 :=
  rfl

/-- Evaluating `gridEval w` at interior `Fin n` coordinates `(i.1, j.1)` recovers `w (i, j)`. -/
@[simp, grind =]
theorem gridEval_coe {n : ℕ} (w : Fin n × Fin n → ℝ) (i j : Fin n) :
    gridEval w (i.1 : ℤ) (j.1 : ℤ) = w (i, j) := by
  have hi : 0 ≤ (i.1 : ℤ) ∧ (i.1 : ℤ) < n := ⟨Int.natCast_nonneg i.1, Int.ofNat_lt.mpr i.isLt⟩
  have hj : 0 ≤ (j.1 : ℤ) ∧ (j.1 : ℤ) < n := ⟨Int.natCast_nonneg j.1, Int.ofNat_lt.mpr j.isLt⟩
  rw [gridEval_def]
  simp [hi, hj]

private lemma poissonTridiag_mulVec_apply_stencil {n : ℕ} (u : Fin n → ℝ) (i : Fin n) :
    (Matrix.poissonTridiag n *ᵥ u) i =
      2 * u i -
        (if hi : 0 ≤ (i.1 : ℤ) - 1 ∧ (i.1 : ℤ) - 1 < n then
          u ⟨((i.1 : ℤ) - 1).toNat, by omega⟩ else 0) -
        (if hi : 0 ≤ (i.1 : ℤ) + 1 ∧ (i.1 : ℤ) + 1 < n then
          u ⟨((i.1 : ℤ) + 1).toNat, by omega⟩ else 0) := by
  rw [Matrix.mulVec, dotProduct]
  have hterm : ∀ k : Fin n,
      Matrix.poissonTridiag n i k * u k =
        (if k = i then 2 * u i else 0) +
        (if k.1 + 1 = i.1 then -u k else 0) +
        (if i.1 + 1 = k.1 then -u k else 0) := fun k ↦ by
    rw [Matrix.poissonTridiag_apply]
    by_cases h0 : i.1 = k.1
    · have hk : k = i := Fin.ext h0.symm
      simp [h0, hk]
    · have hk : k ≠ i := fun h ↦ h0 (congr_arg Fin.val h).symm
      by_cases h1 : k.1 + 1 = i.1
      · have h2 : ¬ i.1 + 1 = k.1 := by omega
        simp [h0, hk, h1, h2]
      · by_cases h2 : i.1 + 1 = k.1 <;> simp [h0, hk, h1, h2]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hprev : (∑ k : Fin n, if k.1 + 1 = i.1 then -u k else 0) =
      -(if hi : 0 ≤ (i.1 : ℤ) - 1 ∧ (i.1 : ℤ) - 1 < n then
        u ⟨((i.1 : ℤ) - 1).toNat, by omega⟩ else 0) := by
    split_ifs with hi
    · let k0 : Fin n := ⟨((i.1 : ℤ) - 1).toNat, by omega⟩
      have hite : ∀ k : Fin n,
          (if k.1 + 1 = i.1 then -u k else 0) = if k = k0 then -u k0 else 0 := fun k ↦ by
        by_cases hk : k = k0
        · subst hk
          have hk0 : k0.1 + 1 = i.1 := by dsimp [k0]; omega
          simp [hk0]
        · have hk' : k.1 + 1 ≠ i.1 := fun heq ↦ hk (Fin.ext (by dsimp [k0]; omega))
          simp [hk, hk']
      simp_rw [hite, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rfl
    · rw [neg_zero]
      exact Finset.sum_eq_zero fun k _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega
  have hnext : (∑ k : Fin n, if i.1 + 1 = k.1 then -u k else 0) =
      -(if hi : 0 ≤ (i.1 : ℤ) + 1 ∧ (i.1 : ℤ) + 1 < n then
        u ⟨((i.1 : ℤ) + 1).toNat, by omega⟩ else 0) := by
    split_ifs with hi
    · let k1 : Fin n := ⟨((i.1 : ℤ) + 1).toNat, by omega⟩
      have hite : ∀ k : Fin n,
          (if i.1 + 1 = k.1 then -u k else 0) = if k = k1 then -u k1 else 0 := fun k ↦ by
        by_cases hk : k = k1
        · subst hk
          have hk1 : i.1 + 1 = k1.1 := by dsimp [k1]
          simp [hk1]
        · have hk' : i.1 + 1 ≠ k.1 := fun heq ↦ hk (Fin.ext (by dsimp [k1]; omega))
          simp [hk, hk']
      simp_rw [hite, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rfl
    · rw [neg_zero]
      exact Finset.sum_eq_zero fun k _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega
  rw [hprev, hnext]
  ring

/-- **Exact 5-point central difference stencil** for `fdmLaplacian a n`:
`(D_N w)_{i,j} = (4 w_{i,j} - w_{i-1,j} - w_{i+1,j} - w_{i,j-1} - w_{i,j+1}) / h^2`
with homogeneous zero Dirichlet extension outside `{0, …, n - 1}^2`. -/
theorem fdmLaplacian_mulVec_apply (a : ℝ) {n : ℕ} (w : Fin n × Fin n → ℝ) (i j : Fin n) :
    (fdmLaplacian a n *ᵥ w) (i, j) =
      (4 * w (i, j) - gridEval w ((i.1 : ℤ) - 1) j.1 - gridEval w ((i.1 : ℤ) + 1) j.1 -
        gridEval w i.1 ((j.1 : ℤ) - 1) - gridEval w i.1 ((j.1 : ℤ) + 1)) /
        (fdmStep a n) ^ 2 := by
  rw [fdmLaplacian_def, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
  have hkron :
      (Matrix.kroneckerSum (Matrix.poissonTridiag n) (Matrix.poissonTridiag n) *ᵥ w) (i, j) =
        (Matrix.poissonTridiag n *ᵥ fun i' ↦ w (i', j)) i +
          (Matrix.poissonTridiag n *ᵥ fun j' ↦ w (i, j')) j := by
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    simp_rw [Matrix.kroneckerSum_apply, add_mul, Finset.sum_add_distrib]
    have h1 : (∑ i' : Fin n, ∑ j' : Fin n,
          (if j = j' then Matrix.poissonTridiag n i i' else 0) * w (i', j')) =
        (Matrix.poissonTridiag n *ᵥ fun i' ↦ w (i', j)) i := by
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      rfl
    have h2 : (∑ i' : Fin n, ∑ j' : Fin n,
          (if i = i' then Matrix.poissonTridiag n j j' else 0) * w (i', j')) =
        (Matrix.poissonTridiag n *ᵥ fun j' ↦ w (i, j')) j := by
      rw [Finset.sum_comm]
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      rfl
    rw [h1, h2]
  rw [hkron, poissonTridiag_mulVec_apply_stencil (fun i' ↦ w (i', j)) i,
    poissonTridiag_mulVec_apply_stencil (fun j' ↦ w (i, j')) j]
  have hi_bounds : 0 ≤ (i.1 : ℤ) ∧ (i.1 : ℤ) < n :=
    ⟨Int.natCast_nonneg i.1, Int.ofNat_lt.mpr i.isLt⟩
  have hj_bounds : 0 ≤ (j.1 : ℤ) ∧ (j.1 : ℤ) < n :=
    ⟨Int.natCast_nonneg j.1, Int.ofNat_lt.mpr j.isLt⟩
  have hg_row (z : ℤ) : gridEval w z j.1 =
      if hz : 0 ≤ z ∧ z < n then w (⟨z.toNat, by omega⟩, j) else 0 := by
    by_cases hz : 0 ≤ z ∧ z < n <;> simp [gridEval_def, hz, hj_bounds]
  have hg_col (z : ℤ) : gridEval w i.1 z =
      if hz : 0 ≤ z ∧ z < n then w (i, ⟨z.toNat, by omega⟩) else 0 := by
    by_cases hz : 0 ≤ z ∧ z < n <;> simp [gridEval_def, hz, hi_bounds]
  rw [hg_row, hg_row, hg_col, hg_col]
  ring

end Laplacian2D

/-! ### 3. 2D DST-I Diagonalization, Spectrum, and Positive Definiteness -/

section Spectral2D

/-- The `n^2 × n^2` 2D orthonormal Discrete Sine Transform Type I (DST-I) matrix
`Q_n ⊗ₖ Q_n`. -/
noncomputable def fdmDstTwo (n : ℕ) : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ :=
  Matrix.dstOneMatrix n ⊗ₖ Matrix.dstOneMatrix n

/-- Definitional unfolding of `fdmDstTwo`. -/
theorem fdmDstTwo_def (n : ℕ) :
    fdmDstTwo n = Matrix.dstOneMatrix n ⊗ₖ Matrix.dstOneMatrix n :=
  rfl

/-- Entry formula for `fdmDstTwo`. -/
@[simp, grind =]
theorem fdmDstTwo_apply (n : ℕ) (ij₁ ij₂ : Fin n × Fin n) :
    fdmDstTwo n ij₁ ij₂ =
      Matrix.dstOneMatrix n ij₁.1 ij₂.1 * Matrix.dstOneMatrix n ij₁.2 ij₂.2 :=
  rfl

/-- `fdmDstTwo n` is symmetric. -/
theorem isSymm_fdmDstTwo (n : ℕ) : (fdmDstTwo n).IsSymm := by
  rw [Matrix.IsSymm, fdmDstTwo_def, Matrix.transpose_kronecker, (Matrix.isSymm_dstOneMatrix n).eq]

/-- The 2D DST-I matrix is an involution: `fdmDstTwo n * fdmDstTwo n = 1`. -/
@[simp]
theorem fdmDstTwo_mul_self (n : ℕ) : fdmDstTwo n * fdmDstTwo n = 1 := by
  rw [fdmDstTwo_def, ← Matrix.mul_kronecker_mul, Matrix.dstOneMatrix_mul_self,
    Matrix.one_kronecker_one]

/-- `fdmDstTwo n` belongs to the real orthogonal group `O(n^2)`. -/
theorem fdmDstTwo_mem_orthogonalGroup (n : ℕ) :
    fdmDstTwo n ∈ Matrix.orthogonalGroup (Fin n × Fin n) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff, (isSymm_fdmDstTwo n).eq, fdmDstTwo_mul_self]

/-- `fdmDstTwo n` is invertible (`IsUnit`). -/
theorem isUnit_fdmDstTwo (n : ℕ) : IsUnit (fdmDstTwo n) :=
  ⟨⟨fdmDstTwo n, fdmDstTwo n, fdmDstTwo_mul_self n, fdmDstTwo_mul_self n⟩, rfl⟩

/-- `fdmDstTwo n` equals its own matrix inverse. -/
@[simp]
theorem fdmDstTwo_inv (n : ℕ) : (fdmDstTwo n)⁻¹ = fdmDstTwo n :=
  Matrix.inv_eq_right_inv (fdmDstTwo_mul_self n)

/-- Exact `(i, j)`-eigenvalue `λ_{i+1,j+1}` of `fdmLaplacian a n`:
`(1 / h^2) * (4 - 2 * (cos((i + 1) π / (n + 1)) + cos((j + 1) π / (n + 1))))`. -/
noncomputable def fdmEig (a : ℝ) (n : ℕ) (ij : Fin n × Fin n) : ℝ :=
  (1 / (fdmStep a n) ^ 2) *
    (4 - 2 * (Real.cos (((ij.1.1 + 1 : ℝ) * Real.pi) / ((n : ℝ) + 1)) +
      Real.cos (((ij.2.1 + 1 : ℝ) * Real.pi) / ((n : ℝ) + 1))))

/-- Definitional unfolding of `fdmEig`. -/
theorem fdmEig_def (a : ℝ) (n : ℕ) (ij : Fin n × Fin n) :
    fdmEig a n ij =
      (1 / (fdmStep a n) ^ 2) *
        (4 - 2 * (Real.cos (((ij.1.1 + 1 : ℝ) * Real.pi) / ((n : ℝ) + 1)) +
          Real.cos (((ij.2.1 + 1 : ℝ) * Real.pi) / ((n : ℝ) + 1)))) :=
  rfl

/-- Decomposition of `fdmEig a n (i, j)` into the sum of 1D eigenvalues
`(1 / h^2) * (λ_i(T_n) + λ_j(T_n))`. -/
theorem fdmEig_eq_add_poissonTridiagEig (a : ℝ) (n : ℕ) (i j : Fin n) :
    fdmEig a n (i, j) =
      (1 / (fdmStep a n) ^ 2) *
        (Matrix.poissonTridiagEig n i + Matrix.poissonTridiagEig n j) := by
  rw [fdmEig_def, Matrix.poissonTridiagEig_eq_two_sub_two_cos,
    Matrix.poissonTridiagEig_eq_two_sub_two_cos]
  ring

/-- Every eigenvalue `fdmEig a n ij` is strictly positive whenever `a > 0`. -/
theorem fdmEig_pos {a : ℝ} (ha : 0 < a) (n : ℕ) (ij : Fin n × Fin n) : 0 < fdmEig a n ij := by
  rw [fdmEig_eq_add_poissonTridiagEig]
  have h1 := Matrix.poissonTridiagEig_pos n ij.1
  have h2 := Matrix.poissonTridiagEig_pos n ij.2
  have hh := fdmStep_pos ha n
  positivity

/-- **Exact 2D DST-I orthogonal diagonalization of `fdmLaplacian`**:
`D_N = (Q_n ⊗ₖ Q_n) * diagonal (fdmEig a n) * (Q_n ⊗ₖ Q_n)`. -/
theorem fdmLaplacian_eq_dst_diagonal (a : ℝ) (n : ℕ) :
    fdmLaplacian a n = fdmDstTwo n * Matrix.diagonal (fdmEig a n) * fdmDstTwo n := by
  have hT : Matrix.poissonTridiag n =
      Matrix.dstOneMatrix n * Matrix.diagonal (Matrix.poissonTridiagEig n) *
        Matrix.dstOneMatrix n :=
    Matrix.poissonTridiag_eq_dstOneMatrix_mul_diagonal n
  have hQQ : (1 : Matrix (Fin n) (Fin n) ℝ) =
      Matrix.dstOneMatrix n * 1 * Matrix.dstOneMatrix n := by
    rw [Matrix.mul_one, Matrix.dstOneMatrix_mul_self]
  have hkron1 :
      Matrix.poissonTridiag n ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ) =
        fdmDstTwo n * (Matrix.diagonal (Matrix.poissonTridiagEig n) ⊗ₖ 1) * fdmDstTwo n := by
    conv_lhs => rw [hT, hQQ]
    simp only [fdmDstTwo_def, Matrix.mul_kronecker_mul]
  have hkron2 :
      (1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ Matrix.poissonTridiag n =
        fdmDstTwo n * (1 ⊗ₖ Matrix.diagonal (Matrix.poissonTridiagEig n)) * fdmDstTwo n := by
    conv_lhs => rw [hQQ, hT]
    simp only [fdmDstTwo_def, Matrix.mul_kronecker_mul]
  have hdiag :
      Matrix.diagonal (Matrix.poissonTridiagEig n) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ) +
        (1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ Matrix.diagonal (Matrix.poissonTridiagEig n) =
        Matrix.diagonal (fun ij : Fin n × Fin n ↦
          Matrix.poissonTridiagEig n ij.1 + Matrix.poissonTridiagEig n ij.2) := by
    rw [← Matrix.diagonal_one, Matrix.diagonal_kronecker_diagonal,
      Matrix.diagonal_kronecker_diagonal, Matrix.diagonal_add]
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    simp [Matrix.diagonal]
  rw [fdmLaplacian_def, Matrix.kroneckerSum_def, hkron1, hkron2, ← Matrix.add_mul,
    ← Matrix.mul_add, hdiag, ← smul_mul_assoc, ← mul_smul_comm,
    ← Matrix.diagonal_smul]
  congr 2
  refine congrArg Matrix.diagonal (funext fun ⟨i, j⟩ ↦ ?_)
  exact (fdmEig_eq_add_poissonTridiagEig a n i j).symm

/-- `fdmLaplacian a n` is symmetric for every `a` and `n`. -/
theorem isSymm_fdmLaplacian (a : ℝ) (n : ℕ) : (fdmLaplacian a n).IsSymm := by
  rw [fdmLaplacian_def]
  exact ((Matrix.isSymm_poissonTridiag n).kroneckerSum (Matrix.isSymm_poissonTridiag n)).smul _

/-- `fdmLaplacian a n` is symmetric positive definite whenever `a > 0`. -/
theorem posDef_fdmLaplacian {a : ℝ} (ha : 0 < a) (n : ℕ) : (fdmLaplacian a n).PosDef := by
  rw [fdmLaplacian_eq_dst_diagonal]
  have hdiag : (Matrix.diagonal (fdmEig a n)).PosDef :=
    Matrix.posDef_diagonal_iff.mpr (fdmEig_pos ha n)
  have hinj : Function.Injective (fdmDstTwo n).mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr (isUnit_fdmDstTwo n)
  have hpd := hdiag.conjTranspose_mul_mul_same hinj
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, (isSymm_fdmDstTwo n).eq] using hpd

/-- `fdmLaplacian a n` is invertible (`IsUnit`) whenever `a > 0`. -/
theorem isUnit_fdmLaplacian {a : ℝ} (ha : 0 < a) (n : ℕ) : IsUnit (fdmLaplacian a n) :=
  (posDef_fdmLaplacian ha n).isUnit

/-- Exact DST-I diagonalization of the inverse matrix `(fdmLaplacian a n)⁻¹` when `a > 0`. -/
theorem fdmLaplacian_inv_eq_dst_diagonal {a : ℝ} (ha : 0 < a) (n : ℕ) :
    (fdmLaplacian a n)⁻¹ =
      fdmDstTwo n * Matrix.diagonal (fun ij ↦ (fdmEig a n ij)⁻¹) * fdmDstTwo n := by
  refine Matrix.inv_eq_right_inv ?_
  rw [fdmLaplacian_eq_dst_diagonal]
  calc (fdmDstTwo n * Matrix.diagonal (fdmEig a n) * fdmDstTwo n) *
        (fdmDstTwo n * Matrix.diagonal (fun ij ↦ (fdmEig a n ij)⁻¹) * fdmDstTwo n)
      = fdmDstTwo n * Matrix.diagonal (fdmEig a n) * (fdmDstTwo n * fdmDstTwo n) *
          Matrix.diagonal (fun ij ↦ (fdmEig a n ij)⁻¹) * fdmDstTwo n := by
          simp only [Matrix.mul_assoc]
    _ = fdmDstTwo n * (Matrix.diagonal (fdmEig a n) *
          Matrix.diagonal (fun ij ↦ (fdmEig a n ij)⁻¹)) * fdmDstTwo n := by
          rw [fdmDstTwo_mul_self, Matrix.mul_one, Matrix.mul_assoc (fdmDstTwo n)]
    _ = fdmDstTwo n * 1 * fdmDstTwo n := by
          rw [Matrix.diagonal_mul_diagonal]
          have hid : Matrix.diagonal (fun ij ↦ fdmEig a n ij * (fdmEig a n ij)⁻¹) = 1 := by
            rw [← Matrix.diagonal_one]
            exact congrArg Matrix.diagonal
              (funext fun ij ↦ mul_inv_cancel₀ (fdmEig_pos ha n ij).ne')
          rw [hid]
    _ = 1 := by rw [Matrix.mul_one, fdmDstTwo_mul_self]

end Spectral2D

/-! ### 4. Smallest Eigenvalue, Uniform Lower Bound, Asymptotic Limit, and Inverse Bound -/

section SmallestEigenvalue

/-- Formula for the smallest eigenvalue `λ_{1,1} = (4 / h^2) * (1 - cos(π / (n + 1)))` of
`fdmLaplacian a n`. -/
noncomputable def fdmMinEig (a : ℝ) (n : ℕ) : ℝ :=
  (4 / (fdmStep a n) ^ 2) * (1 - Real.cos (Real.pi / ((n : ℝ) + 1)))

/-- Definitional unfolding of `fdmMinEig`. -/
theorem fdmMinEig_def (a : ℝ) (n : ℕ) :
    fdmMinEig a n = (4 / (fdmStep a n) ^ 2) * (1 - Real.cos (Real.pi / ((n : ℝ) + 1))) :=
  rfl

/-- For `n > 0`, `fdmMinEig a n` coincides with the `(0, 0)`-eigenvalue `fdmEig a n (0, 0)`. -/
theorem fdmMinEig_eq_fdmEig_zero {a : ℝ} {n : ℕ} (hn : 0 < n) :
    fdmMinEig a n = fdmEig a n (⟨0, hn⟩, ⟨0, hn⟩) := by
  rw [fdmMinEig_def, fdmEig_def]
  simp only [Nat.cast_zero, zero_add, one_mul]
  ring

/-- Trigonometric half-angle identity `λ_{1,1} = 8 sin^2(h π / (2a)) / h^2`. -/
theorem fdmMinEig_eq_eight_mul_sin_sq {a : ℝ} (ha : 0 < a) (n : ℕ) :
    fdmMinEig a n =
      8 * Real.sin (fdmStep a n * Real.pi / (2 * a)) ^ 2 / (fdmStep a n) ^ 2 := by
  rw [fdmMinEig_def, fdmStep_def]
  have ha_ne : a ≠ 0 := ha.ne'
  have hn_ne : (n : ℝ) + 1 ≠ 0 := by positivity
  have harg : Real.pi / ((n : ℝ) + 1) = 2 * ((a / ((n : ℝ) + 1)) * Real.pi / (2 * a)) := by
    field_simp
  rw [harg, Real.cos_two_mul, Real.cos_sq']
  ring

/-- `fdmMinEig a n` is a lower bound for every eigenvalue `fdmEig a n ij` when `a > 0`. -/
theorem fdmMinEig_le_fdmEig {a : ℝ} (ha : 0 < a) (n : ℕ) (ij : Fin n × Fin n) :
    fdmMinEig a n ≤ fdmEig a n ij := by
  have hn : 0 < n := Nat.zero_lt_of_lt ij.1.isLt
  rw [fdmMinEig_eq_fdmEig_zero hn, fdmEig_def, fdmEig_def]
  have hcos_le : ∀ k : Fin n,
      Real.cos (((k.1 + 1 : ℝ) * Real.pi) / ((n : ℝ) + 1)) ≤
        Real.cos (Real.pi / ((n : ℝ) + 1)) := fun k ↦ by
    refine Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) ?_ ?_
    · rw [div_le_iff₀ (by positivity)]
      have hk : (k.1 : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast (Nat.succ_lt_succ k.isLt).le
      nlinarith [Real.pi_pos]
    · exact div_le_div_of_nonneg_right
        (by nlinarith [Real.pi_pos, (Nat.cast_nonneg k.1 : (0 : ℝ) ≤ k.1)]) (by positivity)
  have hcos1 := hcos_le ij.1
  have hcos2 := hcos_le ij.2
  simp only [Nat.cast_zero, zero_add, one_mul]
  exact mul_le_mul_of_nonneg_left (by linarith)
    (one_div_pos.mpr (sq_pos_of_pos (fdmStep_pos ha n))).le

/-- **Uniform-in-`n` positive lower bound** on `fdmMinEig a n` via Jordan's inequality:
`8 / a^2 ≤ fdmMinEig a n` for every `a > 0` and `n : ℕ`. -/
theorem eight_div_sq_le_fdmMinEig {a : ℝ} (ha : 0 < a) (n : ℕ) :
    8 / a ^ 2 ≤ fdmMinEig a n := by
  rw [fdmMinEig_eq_eight_mul_sin_sq ha n, fdmStep_def]
  have ha_ne : a ≠ 0 := ha.ne'
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  let θ : ℝ := Real.pi / (2 * ((n : ℝ) + 1))
  have hθ_eq : (a / ((n : ℝ) + 1)) * Real.pi / (2 * a) = θ := by
    dsimp [θ]
    field_simp
  have hθ_le : θ ≤ Real.pi / 2 := by
    dsimp [θ]
    rw [div_le_div_iff₀ (by positivity) two_pos]
    nlinarith [Real.pi_pos]
  have hjordan : 1 / ((n : ℝ) + 1) ≤ Real.sin θ := by
    have hj := Real.mul_le_sin (by dsimp [θ]; positivity) hθ_le
    have hcoeff : 2 / Real.pi * θ = 1 / ((n : ℝ) + 1) := by
      dsimp [θ]
      have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp
    rwa [hcoeff] at hj
  have hsin_ge : 1 ≤ ((n : ℝ) + 1) * Real.sin θ := by
    calc (1 : ℝ) = ((n : ℝ) + 1) * (1 / ((n : ℝ) + 1)) := by field_simp
      _ ≤ ((n : ℝ) + 1) * Real.sin θ := mul_le_mul_of_nonneg_left hjordan hn_pos.le
  have hsq : 1 ≤ (((n : ℝ) + 1) * Real.sin θ) ^ 2 := by
    nlinarith [hsin_ge]
  have hrew : 8 * Real.sin θ ^ 2 / (a / ((n : ℝ) + 1)) ^ 2 =
      (8 / a ^ 2) * (((n : ℝ) + 1) * Real.sin θ) ^ 2 := by
    field_simp
  rw [hθ_eq, hrew]
  exact le_mul_of_one_le_right (by positivity) hsq

/-- `fdmMinEig a n` is strictly positive whenever `a > 0`. -/
theorem fdmMinEig_pos {a : ℝ} (ha : 0 < a) (n : ℕ) : 0 < fdmMinEig a n :=
  lt_of_lt_of_le (by positivity) (eight_div_sq_le_fdmMinEig ha n)

/-- **Exact asymptotic limit** of the smallest eigenvalue as `n → ∞`:
`fdmMinEig a n → 2π^2 / a^2`. -/
theorem tendsto_fdmMinEig {a : ℝ} (ha : 0 < a) :
    Filter.Tendsto (fdmMinEig a) Filter.atTop (nhds (2 * Real.pi ^ 2 / a ^ 2)) := by
  let u : ℕ → ℝ := fun n ↦ Real.pi / (2 * ((n : ℝ) + 1))
  have hu_pos : ∀ n : ℕ, 0 < u n := fun n ↦ by dsimp [u]; positivity
  have hu_tendsto : Filter.Tendsto u Filter.atTop (nhdsWithin 0 {0}ᶜ) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (Filter.Eventually.of_forall fun n ↦ (hu_pos n).ne')
    have hden : Filter.Tendsto (fun n : ℕ ↦ 2 * ((n : ℝ) + 1)) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop two_pos
        (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    exact tendsto_const_nhds.div_atTop hden
  have hratio : Filter.Tendsto (fun n : ℕ ↦ Real.sin (u n) / u n) Filter.atTop (nhds 1) :=
    Real.tendsto_sin_div_nhdsNE_zero.comp hu_tendsto
  have hsq : Filter.Tendsto (fun n : ℕ ↦ (Real.sin (u n) / u n) ^ 2) Filter.atTop (nhds 1) := by
    simpa only [one_pow] using hratio.pow 2
  have hmul : Filter.Tendsto (fun n : ℕ ↦ (2 * Real.pi ^ 2 / a ^ 2) * (Real.sin (u n) / u n) ^ 2)
      Filter.atTop (nhds (2 * Real.pi ^ 2 / a ^ 2)) := by
    simpa only [mul_one] using Filter.Tendsto.const_mul (2 * Real.pi ^ 2 / a ^ 2) hsq
  refine hmul.congr fun n ↦ ?_
  rw [fdmMinEig_eq_eight_mul_sin_sq ha n, fdmStep_def]
  have ha_ne : a ≠ 0 := ha.ne'
  have hn_ne : (n : ℝ) + 1 ≠ 0 := by positivity
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have harg : (a / ((n : ℝ) + 1)) * Real.pi / (2 * a) = u n := by
    dsimp [u]
    field_simp
  rw [harg]
  dsimp [u]
  field_simp
  ring

/-- **Rayleigh lower bound** for `fdmLaplacian a n`:
`fdmMinEig a n * ‖x‖^2 ≤ ⟪x, D_N x⟫_ℝ` for every `x : EuclideanSpace ℝ (Fin n × Fin n)`. -/
theorem fdmMinEig_mul_norm_sq_le_inner {a : ℝ} (ha : 0 < a) (n : ℕ)
    (x : EuclideanSpace ℝ (Fin n × Fin n)) :
    fdmMinEig a n * ‖x‖ ^ 2 ≤ ⟪x, (fdmLaplacian a n).toEuclideanLin x⟫_ℝ := by
  let y : Fin n × Fin n → ℝ := fdmDstTwo n *ᵥ x.ofLp
  have hnorm : ‖x‖ ^ 2 = ∑ ij : Fin n × Fin n, y ij ^ 2 := by
    have hdot : y ⬝ᵥ y = x.ofLp ⬝ᵥ x.ofLp := by
      dsimp only [y]
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, (isSymm_fdmDstTwo n).eq,
        Matrix.mulVec_mulVec, fdmDstTwo_mul_self, Matrix.one_mulVec]
    calc ‖x‖ ^ 2 = x.ofLp ⬝ᵥ x.ofLp := by
            rw [EuclideanSpace.real_norm_sq_eq]
            simp only [dotProduct, sq]
      _ = y ⬝ᵥ y := hdot.symm
      _ = ∑ ij : Fin n × Fin n, y ij ^ 2 := by simp only [dotProduct, sq]
  have hinner :
      ⟪x, (fdmLaplacian a n).toEuclideanLin x⟫_ℝ =
        ∑ ij : Fin n × Fin n, fdmEig a n ij * y ij ^ 2 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toLpLin_apply,
      WithLp.ofLp_toLp, dotProduct_comm, fdmLaplacian_eq_dst_diagonal,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, (isSymm_fdmDstTwo n).eq]
    change y ⬝ᵥ (Matrix.diagonal (fdmEig a n) *ᵥ y) = _
    simp only [dotProduct, Matrix.mulVec_diagonal]
    exact Finset.sum_congr rfl fun ij _ ↦ by ring
  rw [hnorm, hinner, Finset.mul_sum]
  exact Finset.sum_le_sum fun ij _ ↦ mul_le_mul_of_nonneg_right (fdmMinEig_le_fdmEig ha n ij)
    (sq_nonneg (y ij))

/-- Every Hermitian eigenvalue of `fdmLaplacian a n` is bounded below by `fdmMinEig a n`. -/
theorem fdmMinEig_le_eigenvalues_fdmLaplacian {a : ℝ} (ha : 0 < a) (n : ℕ)
    (i : Fin n × Fin n) :
    fdmMinEig a n ≤ (posDef_fdmLaplacian ha n).isHermitian.eigenvalues i := by
  let hH := (posDef_fdmLaplacian ha n).isHermitian
  let v := hH.eigenvectorBasis i
  have hv_norm : ‖v‖ = 1 := hH.eigenvectorBasis.norm_eq_one i
  have hray := fdmMinEig_mul_norm_sq_le_inner ha n v
  have hmul : (fdmLaplacian a n).toEuclideanLin v = hH.eigenvalues i • v := by
    apply WithLp.ofLp_injective 2
    simpa only [Matrix.toLpLin_apply, WithLp.ofLp_smul, v] using
      hH.mulVec_eigenvectorBasis i
  rw [hv_norm, one_pow, mul_one, hmul, inner_smul_right, real_inner_self_eq_norm_sq,
    hv_norm, one_pow, mul_one] at hray
  exact hray

/-- **Uniform-in-`n` eigenvalue lower bound** for `fdmLaplacian a n`:
every eigenvalue is at least `8 / a^2`. -/
theorem eight_div_sq_le_eigenvalues_fdmLaplacian {a : ℝ} (ha : 0 < a) (n : ℕ)
    (i : Fin n × Fin n) :
    8 / a ^ 2 ≤ (posDef_fdmLaplacian ha n).isHermitian.eigenvalues i :=
  (eight_div_sq_le_fdmMinEig ha n).trans (fdmMinEig_le_eigenvalues_fdmLaplacian ha n i)

open scoped Matrix.Norms.L2Operator in
/-- **Uniform-in-`n` `L^2` operator norm bound** on `D_N⁻¹`:
`‖(fdmLaplacian a n)⁻¹‖ ≤ a^2 / 8` for all `a > 0` and all `n : ℕ`. -/
theorem l2_opNorm_inv_fdmLaplacian_le {a : ℝ} (ha : 0 < a) (n : ℕ) :
    ‖(fdmLaplacian a n)⁻¹‖ ≤ a ^ 2 / 8 := by
  rw [fdmLaplacian_inv_eq_dst_diagonal ha n]
  have hmem : fdmDstTwo n ∈ unitary (Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ) := by
    rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      (isSymm_fdmDstTwo n).eq, fdmDstTwo_mul_self]
    exact ⟨rfl, rfl⟩
  rw [CStarRing.norm_mul_mem_unitary _ hmem, CStarRing.norm_mem_unitary_mul _ hmem,
    Matrix.l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun ij ↦ ?_
  have heig_pos : 0 < fdmEig a n ij := fdmEig_pos ha n ij
  have hlo : 8 / a ^ 2 ≤ fdmEig a n ij :=
    (eight_div_sq_le_fdmMinEig ha n).trans (fdmMinEig_le_fdmEig ha n ij)
  rw [Real.norm_of_nonneg (inv_nonneg.mpr heig_pos.le)]
  have hinv := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < 8 / a ^ 2) hlo
  simpa only [one_div, inv_div] using hinv

end SmallestEigenvalue

/-! ### 5. Concrete Non-Vacuity Checks -/

section Witnesses

/-- Concrete `n = 1` check: `fdmLaplacian a 1` is the `1 × 1` matrix with entry `16 / a^2`. -/
theorem fdmLaplacian_one_eq (a : ℝ) :
    fdmLaplacian a 1 = Matrix.of (fun _ _ : Fin 1 × Fin 1 ↦ 16 / a ^ 2) := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  fin_cases i₁; fin_cases j₁; fin_cases i₂; fin_cases j₂
  rw [fdmLaplacian_apply, fdmStep_def, Matrix.poissonTridiag_apply, Matrix.of_apply]
  simp only [Nat.cast_one, one_add_one_eq_two, ite_true]
  ring

/-- Concrete `n = 1` check: `fdmMinEig a 1 = 16 / a^2`. -/
theorem fdmMinEig_one_eq (a : ℝ) : fdmMinEig a 1 = 16 / a ^ 2 := by
  rw [fdmMinEig_def, fdmStep_def]
  simp only [Nat.cast_one, one_add_one_eq_two, Real.cos_pi_div_two, sub_zero, mul_one]
  ring

/-- Concrete `n = 1` comparison: `8 / a^2 ≤ fdmMinEig a 1` (`= 16 / a^2`) for `a > 0`. -/
theorem eight_div_sq_le_fdmMinEig_one {a : ℝ} (ha : 0 < a) : 8 / a ^ 2 ≤ fdmMinEig a 1 := by
  rw [fdmMinEig_one_eq]
  exact div_le_div_of_nonneg_right (by norm_num) (sq_pos_of_pos ha).le

/-- Concrete `n = 2` check: `fdmMinEig a 2 = 18 / a^2` (`8 / a^2 ≤ 18 / a^2`). -/
theorem fdmMinEig_two_eq (a : ℝ) : fdmMinEig a 2 = 18 / a ^ 2 := by
  rw [fdmMinEig_def, fdmStep_def]
  have hcos : Real.cos (Real.pi / (((2 : ℕ) : ℝ) + 1)) = 1 / 2 := by
    norm_num [Real.cos_pi_div_three]
  rw [hcos]
  ring

end Witnesses

end Papers.arxiv_2209_08486
