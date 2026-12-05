module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Honghua Dai, Zipu Yan, Xuechuan Wang,
   Xiaokui Yue, Satya N. Atluri, "Collocation-based harmonic balance framework for highly
   accurate periodic solution of nonlinear dynamical system", arXiv:2203.02990v1,
   https://arxiv.org/abs/2203.02990v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Star.Real
public import Papers.arxiv_2203_02990.TrigSumsAndNodes
public import Papers.arxiv_2203_02990.FourierHarmonicSystem
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Collocation Matrix, Exact Pseudoinverse, and RHB Algebraic System (`arxiv-2203.02990`)

Formalizes the time-domain collocation operator $\mathbf{E}$, its closed-form Moore--Penrose
pseudoinverse $\mathbf{E}^+$, the discrete Gram-matrix and left-inverse identities, and the
Reconstruction Harmonic Balance (RHB) algebraic system (Eqs. (5)--(7) and Section 2.2 of
`ReconstructionHarmoicBalance.tex`):

1. **Collocation matrix (`HarmonicBalance.collocationMatrix`)**: the $M \times (2N + 1)$
   evaluation matrix of the real trigonometric basis at the uniform collocation angles
   $\theta_m = 2\pi m / M$, together with its equivalence to `trigMode ω N (collocationNode ω M m)`
   and Eq. (5) (`HarmonicBalance.collocationEval_eq_matrixVecAct`).
2. **Explicit pseudoinverse and Gram matrices (`HarmonicBalance.collocationPinv`,
   `HarmonicBalance.collocationGramDiag`, `HarmonicBalance.collocationGramInv`)**: the
   $(2N + 1) \times M$ matrix $\mathbf{E}^+$ with DC row $1/M$ and harmonic rows
   $(2/M)\cos(n\theta_m)$, $(2/M)\sin(n\theta_m)$, factored as
   $\mathbf{D}^{-1}\mathbf{E}^{\mathrm{T}}$.
3. **Gram orthogonality, left inverse, full rank, and Moore--Penrose characterization**:
   for $2N + 1 \le M$, $\mathbf{E}^{\mathrm{T}}\mathbf{E} = \mathbf{D}$ is invertible diagonal,
   $\mathbf{E}^+\mathbf{E} = \mathbf{I}_{2N+1}$, $\mathbf{E}$ has injective `mulVec` and full
   column rank $2N + 1$ (characterizing `rank E = 2N + 1 ↔ 2N + 1 ≤ M`), $\mathbf{E}^+$
   satisfies all four Penrose equations (`Matrix.IsMoorePenroseInverse`), and
   `Matrix.pinv E = E^+`.
4. **Inverse collocation recovery and RHB algebraic system (`HarmonicBalance.IsRHBAlgebraicSol`)**:
   exact coefficient recovery $\mathbf{E}^+\tilde{\mathbf{x}} = \hat{\mathbf{x}}$, Eq. (7)
   ($\omega \mathbf{A}\mathbf{E}^+\tilde{\mathbf{x}} = \mathbf{E}^+\tilde{f}(\tilde{\mathbf{x}})$),
   reduction on the collocation image $\tilde{\mathbf{x}} = \mathbf{E}\hat{\mathbf{x}}$, and
   idempotence of the orthogonal collocation projector $\mathbf{E}\mathbf{E}^+$.

## Main declarations

* `HarmonicBalance.collocationMatrix`, `HarmonicBalance.collocationMatrix_def`,
  `HarmonicBalance.collocationMatrix_apply`,
  `HarmonicBalance.collocationMatrix_eq_trigMode_collocationNode`,
  `HarmonicBalance.collocationMatrix_zero`, `HarmonicBalance.collocationMatrix_two_mul_sub_one`,
  `HarmonicBalance.collocationMatrix_two_mul`, `HarmonicBalance.collocationEval_eq_matrixVecAct`.
* `HarmonicBalance.collocationPinv`, `HarmonicBalance.collocationPinv_def`,
  `HarmonicBalance.collocationPinv_apply`, `HarmonicBalance.collocationPinv_zero`,
  `HarmonicBalance.collocationPinv_two_mul_sub_one`, `HarmonicBalance.collocationPinv_two_mul`.
* `HarmonicBalance.collocationGramDiag`, `HarmonicBalance.collocationGramDiag_def`,
  `HarmonicBalance.collocationGramDiag_apply`, `HarmonicBalance.collocationGramInv`,
  `HarmonicBalance.collocationGramInv_def`, `HarmonicBalance.collocationGramInv_apply`,
  `HarmonicBalance.collocationGramInv_mul_collocationGramDiag`,
  `HarmonicBalance.collocationGramDiag_mul_collocationGramInv`,
  `HarmonicBalance.collocationPinv_eq_gramInv_mul_transpose`.
* `HarmonicBalance.transpose_mul_collocationMatrix_eq_diagonal`,
  `HarmonicBalance.collocationPinv_mul_collocationMatrix`,
  `HarmonicBalance.collocationMatrix_mulVec_injective`,
  `HarmonicBalance.rank_collocationMatrix_eq_iff`,
  `HarmonicBalance.isMoorePenroseInverse_collocationMatrix`,
  `HarmonicBalance.collocationMatrix_pinv_eq`.
* `HarmonicBalance.matrixVecAct_collocationPinv_collocationMatrix`,
  `HarmonicBalance.matrixVecAct_collocationPinv_collocationEval`,
  `HarmonicBalance.IsRHBAlgebraicSol`, `HarmonicBalance.isRHBAlgebraicSol_def`,
  `HarmonicBalance.isRHBAlgebraicSol_iff`,
  `HarmonicBalance.isRHBAlgebraicSol_collocationMatrix_iff`,
  `HarmonicBalance.collocationMatrix_mul_collocationPinv_idempotent`.

## Source correspondence

In `arXiv:2203.02990v1`, Section 2.2:
* Eq. (5): `collocationMatrix`, `collocationEval_eq_matrixVecAct`.
* Eq. (6) and explicit $\mathbf{E}^+$ display: `collocationPinv`,
  `collocationPinv_mul_collocationMatrix`, `isMoorePenroseInverse_collocationMatrix`,
  `collocationMatrix_pinv_eq`.
* Eq. (7): `IsRHBAlgebraicSol`, `isRHBAlgebraicSol_collocationMatrix_iff`.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2203_02990.HarmonicBalance

/-! ### 1. Collocation Matrix and Forward Evaluation (Eq. (5)) -/

section CollocationMatrix

/-- The $M \times (2N + 1)$ collocation matrix $\mathbf{E}$ whose $(m, j)$-entry evaluates the
`j`-th real trigonometric mode at the uniform collocation angle `collocationAngle M m`. -/
noncomputable def collocationMatrix (M N : ℕ) : Matrix (Fin M) (Fin (2 * N + 1)) ℝ :=
  Matrix.of fun m j ↦ trigMode 1 N (collocationAngle M m) j

/-- Defining formula for `HarmonicBalance.collocationMatrix`. -/
theorem collocationMatrix_def (M N : ℕ) :
    collocationMatrix M N = Matrix.of fun m j ↦ trigMode 1 N (collocationAngle M m) j := rfl

/-- Entrywise evaluation formula for `HarmonicBalance.collocationMatrix`. -/
@[simp, grind =]
theorem collocationMatrix_apply (M N : ℕ) (m : Fin M) (j : Fin (2 * N + 1)) :
    collocationMatrix M N m j = trigMode 1 N (collocationAngle M m) j := rfl

/-- For any nonzero angular frequency `ω`, the `(m, j)`-entry of `collocationMatrix M N` equals
`trigMode ω N (collocationNode ω M m) j`. -/
theorem collocationMatrix_eq_trigMode_collocationNode {ω : ℝ} (hω : ω ≠ 0) (M N : ℕ)
    (m : Fin M) (j : Fin (2 * N + 1)) :
    collocationMatrix M N m j = trigMode ω N (collocationNode ω M m) j := by
  rw [collocationMatrix_apply, trigMode_apply, trigMode_apply]
  simp only [mul_one, mul_assoc, omega_mul_collocationNode hω]

/-- Column `0` of `HarmonicBalance.collocationMatrix` is identically `1`. -/
theorem collocationMatrix_zero (M N : ℕ) (m : Fin M) : collocationMatrix M N m 0 = 1 := by
  rw [collocationMatrix_apply, trigMode_zero]

/-- Odd column `2n - 1` (`1 ≤ n ≤ N`) of `HarmonicBalance.collocationMatrix` evaluates to
`Real.cos (n * collocationAngle M m)`. -/
theorem collocationMatrix_two_mul_sub_one (M : ℕ) {N : ℕ} (m : Fin M) {n : ℕ}
    (hn₁ : 1 ≤ n) (hn₂ : n ≤ N) :
    collocationMatrix M N m ⟨2 * n - 1, by omega⟩ =
      Real.cos ((n : ℝ) * collocationAngle M m) := by
  rw [collocationMatrix_apply, trigMode_two_mul_sub_one 1 (collocationAngle M m) hn₁ hn₂, mul_one]

/-- Even positive column `2n` (`1 ≤ n ≤ N`) of `HarmonicBalance.collocationMatrix` evaluates to
`Real.sin (n * collocationAngle M m)`. -/
theorem collocationMatrix_two_mul (M : ℕ) {N : ℕ} (m : Fin M) {n : ℕ}
    (hn₁ : 1 ≤ n) (hn₂ : n ≤ N) :
    collocationMatrix M N m ⟨2 * n, by omega⟩ =
      Real.sin ((n : ℝ) * collocationAngle M m) := by
  rw [collocationMatrix_apply, trigMode_two_mul 1 (collocationAngle M m) hn₁ hn₂, mul_one]

/-- Forward collocation identity: for `ω ≠ 0` and any `ℝ`-module `E`, evaluating the truncated
Fourier series `fourierSeriesEval ω xHat` at the `M` uniform temporal collocation nodes coincides
with `matrixVecAct (collocationMatrix M N) xHat`. -/
theorem collocationEval_eq_matrixVecAct {ω : ℝ} (hω : ω ≠ 0) (M : ℕ) {N : ℕ} {E : Type*}
    [AddCommGroup E] [Module ℝ E] (xHat : Fin (2 * N + 1) → E) :
    (fun m ↦ fourierSeriesEval ω xHat (collocationNode ω M m)) =
      matrixVecAct (collocationMatrix M N) xHat := by
  ext m
  rw [fourierSeriesEval_apply, matrixVecAct_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [collocationMatrix_eq_trigMode_collocationNode hω]

end CollocationMatrix

/-! ### 2. Explicit Pseudoinverse and Diagonal Gram Matrices -/

section CollocationPinv

/-- The explicit $(2N + 1) \times M$ collocation pseudoinverse matrix $\mathbf{E}^+$, with
first row $1/M$ and harmonic rows $(2/M)\cos(n\theta_m)$ and $(2/M)\sin(n\theta_m)$. -/
noncomputable def collocationPinv (M N : ℕ) : Matrix (Fin (2 * N + 1)) (Fin M) ℝ :=
  Matrix.of fun i m ↦
    (2 / (M : ℝ)) * (if i.val = 0 then (1 / 2 : ℝ) else trigMode 1 N (collocationAngle M m) i)

/-- Defining formula for `HarmonicBalance.collocationPinv`. -/
theorem collocationPinv_def (M N : ℕ) :
    collocationPinv M N =
      Matrix.of fun i m ↦
        (2 / (M : ℝ)) *
          (if i.val = 0 then (1 / 2 : ℝ) else trigMode 1 N (collocationAngle M m) i) := rfl

/-- Entrywise evaluation formula for `HarmonicBalance.collocationPinv`. -/
@[simp, grind =]
theorem collocationPinv_apply (M N : ℕ) (i : Fin (2 * N + 1)) (m : Fin M) :
    collocationPinv M N i m =
      (2 / (M : ℝ)) *
        (if i.val = 0 then (1 / 2 : ℝ) else trigMode 1 N (collocationAngle M m) i) := rfl

/-- Row `0` of `HarmonicBalance.collocationPinv` is identically `1 / M`. -/
theorem collocationPinv_zero (M N : ℕ) (m : Fin M) :
    collocationPinv M N 0 m = 1 / (M : ℝ) := by
  rw [collocationPinv_apply]
  simp only [Fin.val_zero, ↓reduceIte]
  ring

/-- Odd row `2n - 1` (`1 ≤ n ≤ N`) of `HarmonicBalance.collocationPinv` evaluates to
`(2 / M) * Real.cos (n * collocationAngle M m)`. -/
theorem collocationPinv_two_mul_sub_one (M : ℕ) {N : ℕ} {n : ℕ} (hn₁ : 1 ≤ n) (hn₂ : n ≤ N)
    (m : Fin M) :
    collocationPinv M N ⟨2 * n - 1, by omega⟩ m =
      (2 / (M : ℝ)) * Real.cos ((n : ℝ) * collocationAngle M m) := by
  have hne : 2 * n - 1 ≠ 0 := by omega
  rw [collocationPinv_apply]
  simp only [hne, ↓reduceIte]
  rw [trigMode_two_mul_sub_one 1 (collocationAngle M m) hn₁ hn₂, mul_one]

/-- Even positive row `2n` (`1 ≤ n ≤ N`) of `HarmonicBalance.collocationPinv` evaluates to
`(2 / M) * Real.sin (n * collocationAngle M m)`. -/
theorem collocationPinv_two_mul (M : ℕ) {N : ℕ} {n : ℕ} (hn₁ : 1 ≤ n) (hn₂ : n ≤ N)
    (m : Fin M) :
    collocationPinv M N ⟨2 * n, by omega⟩ m =
      (2 / (M : ℝ)) * Real.sin ((n : ℝ) * collocationAngle M m) := by
  have hne : 2 * n ≠ 0 := by omega
  rw [collocationPinv_apply]
  simp only [hne, ↓reduceIte]
  rw [trigMode_two_mul 1 (collocationAngle M m) hn₁ hn₂, mul_one]

/-- The $(2N + 1) \times (2N + 1)$ diagonal Gram matrix `diag(M, M/2, ..., M/2)` matching
$\mathbf{E}^{\mathrm{T}}\mathbf{E}$ whenever $2N + 1 \le M$. -/
noncomputable def collocationGramDiag (M N : ℕ) :
    Matrix (Fin (2 * N + 1)) (Fin (2 * N + 1)) ℝ :=
  Matrix.diagonal fun i : Fin (2 * N + 1) ↦ if i.val = 0 then (M : ℝ) else (M : ℝ) / 2

/-- Defining formula for `HarmonicBalance.collocationGramDiag`. -/
theorem collocationGramDiag_def (M N : ℕ) :
    collocationGramDiag M N =
      Matrix.diagonal fun i : Fin (2 * N + 1) ↦ if i.val = 0 then (M : ℝ) else (M : ℝ) / 2 := rfl

/-- Entrywise evaluation formula for `HarmonicBalance.collocationGramDiag`. -/
@[simp, grind =]
theorem collocationGramDiag_apply (M N : ℕ) (i j : Fin (2 * N + 1)) :
    collocationGramDiag M N i j =
      if i = j then (if i.val = 0 then (M : ℝ) else (M : ℝ) / 2) else 0 := by
  rw [collocationGramDiag_def, Matrix.diagonal_apply]

/-- The $(2N + 1) \times (2N + 1)$ inverse diagonal Gram matrix `diag(1/M, 2/M, ..., 2/M)`. -/
noncomputable def collocationGramInv (M N : ℕ) :
    Matrix (Fin (2 * N + 1)) (Fin (2 * N + 1)) ℝ :=
  Matrix.diagonal fun i : Fin (2 * N + 1) ↦ if i.val = 0 then 1 / (M : ℝ) else 2 / (M : ℝ)

/-- Defining formula for `HarmonicBalance.collocationGramInv`. -/
theorem collocationGramInv_def (M N : ℕ) :
    collocationGramInv M N =
      Matrix.diagonal fun i : Fin (2 * N + 1) ↦
        if i.val = 0 then 1 / (M : ℝ) else 2 / (M : ℝ) := rfl

/-- Entrywise evaluation formula for `HarmonicBalance.collocationGramInv`. -/
@[simp, grind =]
theorem collocationGramInv_apply (M N : ℕ) (i j : Fin (2 * N + 1)) :
    collocationGramInv M N i j =
      if i = j then (if i.val = 0 then 1 / (M : ℝ) else 2 / (M : ℝ)) else 0 := by
  rw [collocationGramInv_def, Matrix.diagonal_apply]

/-- Left-inverse identity `collocationGramInv M N * collocationGramDiag M N = 1` for `1 ≤ M`. -/
theorem collocationGramInv_mul_collocationGramDiag {M : ℕ} (hM : 1 ≤ M) (N : ℕ) :
    collocationGramInv M N * collocationGramDiag M N = 1 := by
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [collocationGramInv_def, collocationGramDiag_def, Matrix.diagonal_mul_diagonal]
  rw [show (fun i : Fin (2 * N + 1) ↦
      (if i.val = 0 then 1 / (M : ℝ) else 2 / (M : ℝ)) *
        (if i.val = 0 then (M : ℝ) else (M : ℝ) / 2)) = fun _ ↦ (1 : ℝ) by
    ext i
    split_ifs <;> field_simp [hM0]]
  exact Matrix.diagonal_one

/-- Right-inverse identity `collocationGramDiag M N * collocationGramInv M N = 1` for `1 ≤ M`. -/
theorem collocationGramDiag_mul_collocationGramInv {M : ℕ} (hM : 1 ≤ M) (N : ℕ) :
    collocationGramDiag M N * collocationGramInv M N = 1 := by
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [collocationGramDiag_def, collocationGramInv_def, Matrix.diagonal_mul_diagonal]
  rw [show (fun i : Fin (2 * N + 1) ↦
      (if i.val = 0 then (M : ℝ) else (M : ℝ) / 2) *
        (if i.val = 0 then 1 / (M : ℝ) else 2 / (M : ℝ))) = fun _ ↦ (1 : ℝ) by
    ext i
    split_ifs <;> field_simp [hM0]]
  exact Matrix.diagonal_one

/-- Factorization of `HarmonicBalance.collocationPinv` as
`collocationGramInv M N * (collocationMatrix M N)ᵀ`. -/
theorem collocationPinv_eq_gramInv_mul_transpose (M N : ℕ) :
    collocationPinv M N = collocationGramInv M N * (collocationMatrix M N)ᵀ := by
  ext i m
  rw [collocationPinv_apply, collocationGramInv_def, Matrix.diagonal_mul,
    Matrix.transpose_apply, collocationMatrix_apply]
  by_cases hi : i.val = 0
  · have hi0 : i = 0 := Fin.ext hi
    rw [hi0]
    simp only [Fin.val_zero, ↓reduceIte, trigMode_zero, mul_one]
    ring
  · simp only [hi, ↓reduceIte]

end CollocationPinv

/-! ### 3. Gram Matrix, Left Inverse, Full Rank & Exact Moore--Penrose Pseudoinverse -/

section GramAndMoorePenrose

private lemma sum_cos_eq_zero_of_pos_of_lt {M a : ℕ} (ha : 0 < a) (haM : a < M) :
    ∑ m : Fin M, Real.cos ((a : ℝ) * collocationAngle M m) = 0 := by
  have hM : 1 ≤ M := lt_of_le_of_lt (Nat.zero_le _) haM
  rw [sum_cos_nat_mul_collocationAngle hM a]
  simp only [Nat.not_dvd_of_pos_of_lt ha haM, ↓reduceIte]

private lemma sum_eq_of_two_div_mul_eq_ite {M : ℕ} (hM : 1 ≤ M) (S : ℝ) {p : Prop}
    [Decidable p] (hS : (2 / (M : ℝ)) * S = if p then (1 : ℝ) else 0) :
    S = if p then (M : ℝ) / 2 else 0 := by
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmul : (M : ℝ) / 2 * (2 / (M : ℝ)) = 1 := by field_simp [hM0]
  calc S = ((M : ℝ) / 2 * (2 / (M : ℝ))) * S := by rw [hmul, one_mul]
    _ = ((M : ℝ) / 2) * ((2 / (M : ℝ)) * S) := by rw [mul_assoc]
    _ = ((M : ℝ) / 2) * (if p then (1 : ℝ) else 0) := by rw [hS]
    _ = if p then (M : ℝ) / 2 else 0 := by split_ifs <;> ring

private lemma sum_cos_mul_cos_eq_ite_of_add_lt {M a b : ℕ} (hpos : 0 < a + b) (hab : a + b < M) :
    ∑ m : Fin M, Real.cos ((a : ℝ) * collocationAngle M m) *
        Real.cos ((b : ℝ) * collocationAngle M m) =
      if a = b then (M : ℝ) / 2 else 0 :=
  sum_eq_of_two_div_mul_eq_ite (lt_of_le_of_lt (Nat.zero_le _) hab) _
    (two_div_mul_sum_cos_mul_cos_nat_of_add_lt hpos hab)

private lemma sum_sin_mul_sin_eq_ite_of_add_lt {M a b : ℕ} (hpos : 0 < a + b) (hab : a + b < M) :
    ∑ m : Fin M, Real.sin ((a : ℝ) * collocationAngle M m) *
        Real.sin ((b : ℝ) * collocationAngle M m) =
      if a = b then (M : ℝ) / 2 else 0 :=
  sum_eq_of_two_div_mul_eq_ite (lt_of_le_of_lt (Nat.zero_le _) hab) _
    (two_div_mul_sum_sin_mul_sin_nat_of_add_lt hpos hab)

/-- When `2 * N + 1 ≤ M`, the Gram matrix `(collocationMatrix M N)ᵀ * collocationMatrix M N`
is exactly the diagonal matrix `collocationGramDiag M N`. -/
theorem transpose_mul_collocationMatrix_eq_diagonal {M N : ℕ} (hMN : 2 * N + 1 ≤ M) :
    (collocationMatrix M N)ᵀ * collocationMatrix M N = collocationGramDiag M N := by
  ext i j
  rw [Matrix.mul_apply, collocationGramDiag_apply]
  simp_rw [Matrix.transpose_apply, collocationMatrix_apply, trigMode_apply, mul_one]
  by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0
  · have hij : i = j := Fin.ext (hi0.trans hj0.symm)
    simp [hj0, hij]
  · have hij : i ≠ j := fun h ↦ hj0 (hi0 ▸ congrArg Fin.val h.symm)
    simp only [hi0, hj0, ↓reduceIte, one_mul, hij]
    by_cases hj1 : j.val % 2 = 1
    · simp only [hj1, ↓reduceIte]
      exact sum_cos_eq_zero_of_pos_of_lt (by omega) (by have := j.isLt; omega)
    · simp only [hj1, ↓reduceIte]
      exact sum_sin_nat_mul_collocationAngle M (j.val / 2)
  · have hij : i ≠ j := fun h ↦ hi0 (hj0 ▸ congrArg Fin.val h)
    simp only [hi0, hj0, ↓reduceIte, mul_one, hij]
    by_cases hi1 : i.val % 2 = 1
    · simp only [hi1, ↓reduceIte]
      exact sum_cos_eq_zero_of_pos_of_lt (by omega) (by have := i.isLt; omega)
    · simp only [hi1, ↓reduceIte]
      exact sum_sin_nat_mul_collocationAngle M (i.val / 2)
  · simp only [hi0, hj0, ↓reduceIte]
    by_cases hi1 : i.val % 2 = 1 <;> by_cases hj1 : j.val % 2 = 1
    · simp only [hi1, hj1, ↓reduceIte]
      have heq : (i.val + 1) / 2 = (j.val + 1) / 2 ↔ i = j :=
        ⟨fun h ↦ Fin.ext (by omega), fun h ↦ by subst h; rfl⟩
      rw [sum_cos_mul_cos_eq_ite_of_add_lt (by omega) (by have := i.isLt; have := j.isLt; omega)]
      simp only [heq]
    · simp only [hi1, hj1, ↓reduceIte]
      have hij : i ≠ j := fun h ↦ hj1 (h ▸ hi1)
      simp only [hij, ↓reduceIte]
      simp_rw [mul_comm (Real.cos _)]
      exact sum_sin_mul_cos_nat_collocationAngle M (j.val / 2) ((i.val + 1) / 2)
    · simp only [hi1, hj1, ↓reduceIte]
      have hij : i ≠ j := fun h ↦ hi1 (h ▸ hj1)
      simp only [hij, ↓reduceIte]
      exact sum_sin_mul_cos_nat_collocationAngle M (i.val / 2) ((j.val + 1) / 2)
    · simp only [hi1, hj1, ↓reduceIte]
      have heq : i.val / 2 = j.val / 2 ↔ i = j :=
        ⟨fun h ↦ Fin.ext (by omega), fun h ↦ by subst h; rfl⟩
      rw [sum_sin_mul_sin_eq_ite_of_add_lt (by omega) (by have := i.isLt; have := j.isLt; omega)]
      simp only [heq]

/-- Left-inverse identity: when `2 * N + 1 ≤ M`,
`collocationPinv M N * collocationMatrix M N = 1`. -/
theorem collocationPinv_mul_collocationMatrix {M N : ℕ} (hMN : 2 * N + 1 ≤ M) :
    collocationPinv M N * collocationMatrix M N = 1 := by
  rw [collocationPinv_eq_gramInv_mul_transpose, Matrix.mul_assoc,
    transpose_mul_collocationMatrix_eq_diagonal hMN,
    collocationGramInv_mul_collocationGramDiag (by omega)]

/-- When `2 * N + 1 ≤ M`, multiplication on the left by `collocationMatrix M N` is injective. -/
theorem collocationMatrix_mulVec_injective {M N : ℕ} (hMN : 2 * N + 1 ≤ M) :
    Function.Injective (collocationMatrix M N).mulVec := by
  intro x y hxy
  calc x = (1 : Matrix (Fin (2 * N + 1)) (Fin (2 * N + 1)) ℝ) *ᵥ x := (Matrix.one_mulVec x).symm
    _ = (collocationPinv M N * collocationMatrix M N) *ᵥ x := by
          rw [collocationPinv_mul_collocationMatrix hMN]
    _ = collocationPinv M N *ᵥ (collocationMatrix M N *ᵥ x) := by rw [Matrix.mulVec_mulVec]
    _ = collocationPinv M N *ᵥ (collocationMatrix M N *ᵥ y) := by rw [hxy]
    _ = (collocationPinv M N * collocationMatrix M N) *ᵥ y := by rw [Matrix.mulVec_mulVec]
    _ = (1 : Matrix (Fin (2 * N + 1)) (Fin (2 * N + 1)) ℝ) *ᵥ y := by
          rw [collocationPinv_mul_collocationMatrix hMN]
    _ = y := Matrix.one_mulVec y

/-- The collocation matrix `collocationMatrix M N` has full column rank `2 * N + 1` if and only
if `2 * N + 1 ≤ M`. -/
theorem rank_collocationMatrix_eq_iff (M N : ℕ) :
    (collocationMatrix M N).rank = 2 * N + 1 ↔ 2 * N + 1 ≤ M := by
  constructor
  · intro hr
    have hle := Matrix.rank_le_card_height (collocationMatrix M N)
    simp only [Fintype.card_fin] at hle
    omega
  · intro hMN
    rw [Matrix.rank, LinearMap.finrank_range_of_inj (collocationMatrix_mulVec_injective hMN),
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

private lemma isHermitian_collocationGramInv (M N : ℕ) :
    (collocationGramInv M N).IsHermitian := by
  refine Matrix.IsHermitian.ext fun i j ↦ ?_
  rw [collocationGramInv_apply, collocationGramInv_apply, star_trivial]
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := fun h ↦ hij h.symm
    simp [hij, hji]

/-- When `2 * N + 1 ≤ M`, the explicit matrix `collocationPinv M N` satisfies all four Penrose
equations for `collocationMatrix M N`. -/
theorem isMoorePenroseInverse_collocationMatrix {M N : ℕ} (hMN : 2 * N + 1 ≤ M) :
    Matrix.IsMoorePenroseInverse (collocationMatrix M N) (collocationPinv M N) := by
  rw [Matrix.isMoorePenroseInverse_iff]
  have hleft : collocationPinv M N * collocationMatrix M N = 1 :=
    collocationPinv_mul_collocationMatrix hMN
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Matrix.mul_assoc, hleft, Matrix.mul_one]
  · rw [hleft, Matrix.one_mul]
  · have hEt : (collocationMatrix M N)ᵀ = (collocationMatrix M N)ᴴ :=
      (Matrix.conjTranspose_eq_transpose_of_trivial (collocationMatrix M N)).symm
    rw [collocationPinv_eq_gramInv_mul_transpose, hEt, ← Matrix.mul_assoc]
    exact Matrix.isHermitian_mul_mul_conjTranspose (collocationMatrix M N)
      (isHermitian_collocationGramInv M N)
  · rw [hleft]
    exact Matrix.isHermitian_one

/-- When `2 * N + 1 ≤ M`, the canonical Moore--Penrose pseudoinverse `(collocationMatrix M N).pinv`
equals the explicit matrix `collocationPinv M N`. -/
theorem collocationMatrix_pinv_eq {M N : ℕ} (hMN : 2 * N + 1 ≤ M) :
    (collocationMatrix M N).pinv = collocationPinv M N :=
  Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr (isMoorePenroseInverse_collocationMatrix hMN)

end GramAndMoorePenrose

/-! ### 4. Inverse Collocation Recovery and RHB Algebraic System (Eq. (7)) -/

section RHBAlgebraicSystem

/-- Left-inversion of `matrixVecAct (collocationMatrix M N)` by
`matrixVecAct (collocationPinv M N)` for any `ℝ`-module `E` when `2 * N + 1 ≤ M`. -/
theorem matrixVecAct_collocationPinv_collocationMatrix {M N : ℕ} (hMN : 2 * N + 1 ≤ M)
    {E : Type*} [AddCommGroup E] [Module ℝ E] (xHat : Fin (2 * N + 1) → E) :
    matrixVecAct (collocationPinv M N) (matrixVecAct (collocationMatrix M N) xHat) = xHat := by
  rw [← matrixVecAct_mul, collocationPinv_mul_collocationMatrix hMN, matrixVecAct_one]

/-- Exact recovery of the Fourier coefficient vector `xHat` from the collocation node values
`fourierSeriesEval ω xHat (collocationNode ω M m)` when `2 * N + 1 ≤ M` and `ω ≠ 0`. -/
theorem matrixVecAct_collocationPinv_collocationEval {M N : ℕ} (hMN : 2 * N + 1 ≤ M)
    {ω : ℝ} (hω : ω ≠ 0) {E : Type*} [AddCommGroup E] [Module ℝ E]
    (xHat : Fin (2 * N + 1) → E) :
    matrixVecAct (collocationPinv M N)
        (fun m ↦ fourierSeriesEval ω xHat (collocationNode ω M m)) = xHat := by
  rw [collocationEval_eq_matrixVecAct hω M xHat,
    matrixVecAct_collocationPinv_collocationMatrix hMN xHat]

/-- Solution predicate for the Reconstruction Harmonic Balance (RHB) algebraic system
`ω • A (E⁺ x̃) = E⁺ (fNode x̃)`. -/
def IsRHBAlgebraicSol (ω : ℝ) (M N : ℕ) {E : Type*} [AddCommGroup E] [Module ℝ E]
    (fNode : (Fin M → E) → (Fin M → E)) (xTilde : Fin M → E) : Prop :=
  ω • matrixVecAct (harmonicDerivMatrix N) (matrixVecAct (collocationPinv M N) xTilde) =
    matrixVecAct (collocationPinv M N) (fNode xTilde)

/-- Defining equality for `HarmonicBalance.IsRHBAlgebraicSol`. -/
theorem isRHBAlgebraicSol_def (ω : ℝ) (M N : ℕ) {E : Type*} [AddCommGroup E] [Module ℝ E]
    (fNode : (Fin M → E) → (Fin M → E)) (xTilde : Fin M → E) :
    IsRHBAlgebraicSol ω M N fNode xTilde =
      (ω • matrixVecAct (harmonicDerivMatrix N) (matrixVecAct (collocationPinv M N) xTilde) =
        matrixVecAct (collocationPinv M N) (fNode xTilde)) := rfl

/-- Characterization of `HarmonicBalance.IsRHBAlgebraicSol`. -/
@[simp, grind =]
theorem isRHBAlgebraicSol_iff (ω : ℝ) (M N : ℕ) {E : Type*} [AddCommGroup E] [Module ℝ E]
    (fNode : (Fin M → E) → (Fin M → E)) (xTilde : Fin M → E) :
    IsRHBAlgebraicSol ω M N fNode xTilde ↔
      ω • matrixVecAct (harmonicDerivMatrix N) (matrixVecAct (collocationPinv M N) xTilde) =
        matrixVecAct (collocationPinv M N) (fNode xTilde) := Iff.rfl

/-- On the collocation subspace `x̃ = E x̂`, the RHB algebraic system reduces to
`ω • A x̂ = E⁺ (fNode (E x̂))` whenever `2 * N + 1 ≤ M`. -/
theorem isRHBAlgebraicSol_collocationMatrix_iff (ω : ℝ) {M N : ℕ} (hMN : 2 * N + 1 ≤ M)
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (fNode : (Fin M → E) → (Fin M → E)) (xHat : Fin (2 * N + 1) → E) :
    IsRHBAlgebraicSol ω M N fNode (matrixVecAct (collocationMatrix M N) xHat) ↔
      ω • matrixVecAct (harmonicDerivMatrix N) xHat =
        matrixVecAct (collocationPinv M N)
          (fNode (matrixVecAct (collocationMatrix M N) xHat)) := by
  rw [isRHBAlgebraicSol_iff, matrixVecAct_collocationPinv_collocationMatrix hMN]

/-- When `2 * N + 1 ≤ M`, `collocationMatrix M N * collocationPinv M N` is idempotent, acting as
the orthogonal projection onto the trigonometric collocation subspace. -/
theorem collocationMatrix_mul_collocationPinv_idempotent {M N : ℕ} (hMN : 2 * N + 1 ≤ M) :
    (collocationMatrix M N * collocationPinv M N) *
        (collocationMatrix M N * collocationPinv M N) =
      collocationMatrix M N * collocationPinv M N := by
  calc (collocationMatrix M N * collocationPinv M N) *
          (collocationMatrix M N * collocationPinv M N)
      = collocationMatrix M N * (collocationPinv M N * collocationMatrix M N *
          collocationPinv M N) := by simp only [Matrix.mul_assoc]
    _ = collocationMatrix M N * ((1 : Matrix (Fin (2 * N + 1)) (Fin (2 * N + 1)) ℝ) *
          collocationPinv M N) := by
          rw [collocationPinv_mul_collocationMatrix hMN]
    _ = collocationMatrix M N * collocationPinv M N := by rw [Matrix.one_mul]

end RHBAlgebraicSystem

end Papers.arxiv_2203_02990.HarmonicBalance
