module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sunyo Moon, Hyungkee Yoo, "On the Laplacian
   spectrum of k-symmetric graphs", arXiv:2211.11164, https://arxiv.org/abs/2211.11164, DOI:
   https://doi.org/10.1016/j.disc.2023.113681. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.ToeplitzInversion
public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Row-Minus-Column Toeplitz Inversion and All-Ones Perturbations

This module formalizes Section 2 (`Preliminaries`) of Sunyo Moon and Hyungkee Yoo,
*On the Laplacian spectrum of $k$-symmetric graphs* (`arXiv:2211.11164`). Block Schur-complement
determinants, Kronecker product identities, and general determinant and inverse formulas for
$a I + b J$ (`Matrix.det_smul_one_add_smul_ones`, `Matrix.inv_smul_one_add_smul_ones_of_isUnit`) are
used directly from `Mathlib` and `PaperLib.LinearAlgebra.Matrix.ToeplitzInversion`.

## Main declarations

- **Row-minus-column Toeplitz matrices and Lv–Huang Toeplitz inversion**:
  `Papers.arxiv_2211_11164.rowToeplitz`,
  `Papers.arxiv_2211_11164.printedToeplitzRhs`,
  `Papers.arxiv_2211_11164.repairedToeplitzRhs`,
  `Papers.arxiv_2211_11164.isUnit_rowToeplitz_of_repaired`,
  `Papers.arxiv_2211_11164.rowToeplitz_inv_eq_of_repaired`,
  `Papers.arxiv_2211_11164.thm_toe_repaired`,
  `Papers.arxiv_2211_11164.thm_toe_repaired_field`,
  `Papers.arxiv_2211_11164.printed_thm_toe_part_a_counterexample`,
  `Papers.arxiv_2211_11164.printed_thm_toe_part_b_counterexample`.
- **Toeplitz-inversion derivation and $n = 1$ boundary of $(a I_n + b J_n)^{-1}$**:
  `Papers.arxiv_2211_11164.inv_smul_one_add_smul_ones_via_toeplitz`,
  `Papers.arxiv_2211_11164.coro_detinv_part_b_counterexample`.

## Source correspondence

- Section 2 (`\label{sec:pre}`, `main_arxiv.tex` lines 152–274):
  - Toeplitz matrix $T = (a_{i-j})_{i,j=1}^n$ and Theorem 2.1: lines 186–236.
  - Corollary 2.2 and its Toeplitz-inversion proof: lines 237–273
    (general ring/field forms in `Matrix.det_smul_one_add_smul_ones`,
    `Matrix.inv_smul_one_add_smul_ones_of_isUnit_of_ne_zero`, and
    `Matrix.inv_smul_one_add_smul_ones_of_isUnit`).

## Formalization Notes

- Theorem 2.1 (`\label{thm:Toe}`, `main_arxiv.tex` lines 198–236): transposing Theorem 1 of Lv and
  Huang (*Appl. Math. Lett.* 20(12), 2007, 1189–1193) from $T = (t_{j-i})$ to $T = (a_{i-j})$
  requires substituting $t_m = a_{-m}$ in the right-hand side vector, giving
  $f = (0, a_{-(n-1)} - a_1, \dots, a_{-1} - a_{n-1})^T$ (`repairedToeplitzRhs`) rather than the
  printed $f = (0, a_{n-1} - a_{-1}, \dots, a_1 - a_{-(n-1)})^T$ (`printedToeplitzRhs`). With
  `printedToeplitzRhs`, part (a) fails at $n = 3$ (`printed_thm_toe_part_a_counterexample`) and
  part (b) fails even for invertible $T$ at $n = 2$ (`printed_thm_toe_part_b_counterexample`).
- Corollary 2.2(b) (`\label{coro:detinv}`, `main_arxiv.tex` line 242): at $n = 1, a = 0, b = 1$,
  $a I_1 + b J_1 = [1]$ is invertible while $a(a + n b) = 0$ and $(a + n b) I_1 - b J_1 = [0]$
  (`coro_detinv_part_b_counterexample`). The formula holds whenever $a \ne 0$
  (`Matrix.inv_smul_one_add_smul_ones_of_isUnit_of_ne_zero` and
  `inv_smul_one_add_smul_ones_via_toeplitz`), which is automatic from invertibility whenever
  $n \ge 2$ (`Matrix.inv_smul_one_add_smul_ones_of_isUnit`).
-/

public section

namespace Papers.arxiv_2211_11164

open Matrix

/-! ### 1. Row-Minus-Column Toeplitz Matrices and Lv–Huang Inversion -/

section RowToeplitzInversion

/-- The $n \times n$ Toeplitz matrix $T = (a_{i - j})_{i, j = 0}^{n - 1}$ in the row-minus-column
indexing convention. -/
def rowToeplitz (n : ℕ) {R : Type*} (a : ℤ → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ a ((i : ℤ) - (j : ℤ))

theorem rowToeplitz_def (n : ℕ) {R : Type*} (a : ℤ → R) :
    rowToeplitz n a = Matrix.of fun i j : Fin n ↦ a ((i : ℤ) - (j : ℤ)) := by rfl

@[simp, grind =]
theorem rowToeplitz_apply (n : ℕ) {R : Type*} (a : ℤ → R) (i j : Fin n) :
    rowToeplitz n a i j = a ((i : ℤ) - (j : ℤ)) := by rfl

/-- Conversion from `rowToeplitz` to `Matrix.toeplitz` via symbol reflection $k \mapsto a(-k)$. -/
theorem rowToeplitz_eq_toeplitz_neg (n : ℕ) {R : Type*} (a : ℤ → R) :
    rowToeplitz n a = Matrix.toeplitz n (fun k ↦ a (-k)) := by
  rw [rowToeplitz_def, Matrix.of_sub_eq_toeplitz_neg]

/-- The printed right-hand side vector $f = (0, a_{n-1} - a_{-1}, \dots, a_1 - a_{-(n-1)})^T$
for `rowToeplitz n a`, which omits reflecting the symbol subscripts when passing from
$T_{i,j} = t_{j-i}$ to $T_{i,j} = a_{i-j}$. -/
def printedToeplitzRhs (n : ℕ) {R : Type*} [Zero R] [Sub R] (a : ℤ → R) : Fin n → R :=
  fun k ↦ if k.val = 0 then 0 else a ((n - k.val : ℕ) : ℤ) - a (-(k.val : ℤ))

theorem printedToeplitzRhs_def (n : ℕ) {R : Type*} [Zero R] [Sub R] (a : ℤ → R) :
    printedToeplitzRhs n a =
      fun k ↦ if k.val = 0 then 0 else a ((n - k.val : ℕ) : ℤ) - a (-(k.val : ℤ)) := by rfl

@[simp, grind =]
theorem printedToeplitzRhs_apply (n : ℕ) {R : Type*} [Zero R] [Sub R] (a : ℤ → R) (k : Fin n) :
    printedToeplitzRhs n a k =
      if k.val = 0 then 0 else a ((n - k.val : ℕ) : ℤ) - a (-(k.val : ℤ)) := by rfl

/-- The repaired Lv–Huang right-hand side vector
$f = (0, a_{-(n-1)} - a_1, \dots, a_{-1} - a_{n-1})^T$ associated to `rowToeplitz n a`. -/
def repairedToeplitzRhs (n : ℕ) {R : Type*} [Zero R] [Sub R] (a : ℤ → R) : Fin n → R :=
  fun k ↦ if k.val = 0 then 0 else a ((k.val : ℤ) - (n : ℤ)) - a (k.val : ℤ)

theorem repairedToeplitzRhs_def (n : ℕ) {R : Type*} [Zero R] [Sub R] (a : ℤ → R) :
    repairedToeplitzRhs n a =
      fun k ↦ if k.val = 0 then 0 else a ((k.val : ℤ) - (n : ℤ)) - a (k.val : ℤ) := by rfl

@[simp, grind =]
theorem repairedToeplitzRhs_apply (n : ℕ) {R : Type*} [Zero R] [Sub R] (a : ℤ → R) (k : Fin n) :
    repairedToeplitzRhs n a k =
      if k.val = 0 then 0 else a ((k.val : ℤ) - (n : ℤ)) - a (k.val : ℤ) := by rfl

/-- Identification of `repairedToeplitzRhs n a` with `Matrix.toeplitzLvHuangVec` on the reflected
symbol $m \mapsto a(-m)$. -/
theorem repairedToeplitzRhs_eq_toeplitzLvHuangVec_neg (n : ℕ) {R : Type*} [Zero R] [Sub R]
    (a : ℤ → R) :
    repairedToeplitzRhs n a = Matrix.toeplitzLvHuangVec n (fun m ↦ a (-m)) := by
  ext k
  exact (Matrix.toeplitzLvHuangVec_comp_neg_apply n a k).symm

/-- Solvability of the two Lv–Huang fundamental linear systems with `repairedToeplitzRhs` implies
that `rowToeplitz n a` is invertible over any commutative ring. -/
theorem isUnit_rowToeplitz_of_repaired {n : ℕ} [NeZero n] {R : Type*} [CommRing R]
    (a : ℤ → R) {x y : Fin n → R}
    (hx : rowToeplitz n a *ᵥ x = repairedToeplitzRhs n a)
    (hy : rowToeplitz n a *ᵥ y = Pi.single 0 1) :
    IsUnit (rowToeplitz n a) := by
  rw [rowToeplitz_def] at hx hy ⊢
  rw [repairedToeplitzRhs_def] at hx
  exact Matrix.isUnit_of_sub_of_lvHuang a hx hy

/-- Explicit circulant-triangular inverse formula for `rowToeplitz n a` from solutions of the two
Lv–Huang fundamental linear systems with `repairedToeplitzRhs` over any commutative ring. -/
theorem rowToeplitz_inv_eq_of_repaired {n : ℕ} [NeZero n] {R : Type*} [CommRing R]
    (a : ℤ → R) {x y : Fin n → R}
    (hx : rowToeplitz n a *ᵥ x = repairedToeplitzRhs n a)
    (hy : rowToeplitz n a *ᵥ y = Pi.single 0 1) :
    (rowToeplitz n a)⁻¹ =
      Matrix.circulant y * Matrix.unitUpperSubCirculant x +
        Matrix.circulant x * Matrix.upperCirculant y := by
  rw [rowToeplitz_def] at hx hy ⊢
  rw [repairedToeplitzRhs_def] at hx
  rw [Matrix.of_sub_inv_eq_toeplitzLvHuangInv a hx hy, Matrix.toeplitzLvHuangInv_def]

/-- Repaired Lv–Huang inversion theorem for `rowToeplitz n a` over any commutative ring: if
`rowToeplitz n a *ᵥ x = repairedToeplitzRhs n a` and `rowToeplitz n a *ᵥ y = Pi.single 0 1`, then
`rowToeplitz n a` is invertible and its inverse equals
`circulant y * unitUpperSubCirculant x + circulant x * upperCirculant y`. -/
theorem thm_toe_repaired {n : ℕ} [NeZero n] {R : Type*} [CommRing R]
    (a : ℤ → R) {x y : Fin n → R}
    (hx : rowToeplitz n a *ᵥ x = repairedToeplitzRhs n a)
    (hy : rowToeplitz n a *ᵥ y = Pi.single 0 1) :
    IsUnit (rowToeplitz n a) ∧
      (rowToeplitz n a)⁻¹ =
        Matrix.circulant y * Matrix.unitUpperSubCirculant x +
          Matrix.circulant x * Matrix.upperCirculant y :=
  ⟨isUnit_rowToeplitz_of_repaired a hx hy, rowToeplitz_inv_eq_of_repaired a hx hy⟩

/-- Field specialization of `thm_toe_repaired`. -/
theorem thm_toe_repaired_field {n : ℕ} [NeZero n] {K : Type*} [Field K]
    (a : ℤ → K) {x y : Fin n → K}
    (hx : rowToeplitz n a *ᵥ x = repairedToeplitzRhs n a)
    (hy : rowToeplitz n a *ᵥ y = Pi.single 0 1) :
    IsUnit (rowToeplitz n a) ∧
      (rowToeplitz n a)⁻¹ =
        Matrix.circulant y * Matrix.unitUpperSubCirculant x +
          Matrix.circulant x * Matrix.upperCirculant y :=
  thm_toe_repaired a hx hy

/-- Counterexample at $n = 3$ over $\mathbb{R}$ showing that solvability of
`rowToeplitz 3 a *ᵥ x = printedToeplitzRhs 3 a` and `rowToeplitz 3 a *ᵥ y = Pi.single 0 1` does
not imply invertibility of `rowToeplitz 3 a`: for $a_{-2} = -10$, $a_{-1} = 1$, $a_0 = 2$,
$a_1 = 4$, $a_2 = 8$, both linear systems admit explicit solutions while $\det T = 0$. -/
theorem printed_thm_toe_part_a_counterexample :
    ∃ (a : ℤ → ℝ) (x y : Fin 3 → ℝ),
      rowToeplitz 3 a *ᵥ x = printedToeplitzRhs 3 a ∧
      rowToeplitz 3 a *ᵥ y = Pi.single 0 1 ∧
      (rowToeplitz 3 a).det = 0 ∧
      ¬ IsUnit (rowToeplitz 3 a) := by
  let a : ℤ → ℝ := fun k ↦
    if k = -2 then -10
    else if k = -1 then 1
    else if k = 0 then 2
    else if k = 1 then 4
    else if k = 2 then 8
    else 0
  let x : Fin 3 → ℝ := ![0, 10 / 3, 1 / 3]
  let y : Fin 3 → ℝ := ![0, 1 / 21, -2 / 21]
  have hx : rowToeplitz 3 a *ᵥ x = printedToeplitzRhs 3 a := by
    ext i
    fin_cases i <;> simp [a, x, mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num
  have hy : rowToeplitz 3 a *ᵥ y = Pi.single 0 1 := by
    ext i
    fin_cases i <;> simp [a, y, mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num
  have hdet : (rowToeplitz 3 a).det = 0 := by
    rw [Matrix.det_fin_three]
    simp [a]
    norm_num
  have hnotunit : ¬ IsUnit (rowToeplitz 3 a) := by
    rw [Matrix.isUnit_iff_isUnit_det, hdet]
    exact not_isUnit_zero
  exact ⟨a, x, y, hx, hy, hdet, hnotunit⟩

/-- Counterexample at $n = 2$ over $\mathbb{R}$ showing that even when `rowToeplitz 2 a` is
invertible, solving `rowToeplitz 2 a *ᵥ x = printedToeplitzRhs 2 a` and
`rowToeplitz 2 a *ᵥ y = Pi.single 0 1` does not yield `(rowToeplitz 2 a)⁻¹` via the
Lv–Huang circulant-triangular sum: for $a_{-1} = 1$, $a_0 = 2$, $a_1 = 3$, $\det T = 1$ and
$T^{-1}$ has $(0, 1)$-entry $-1$, whereas the candidate sum with $x = (-2, 4)^T$ has
$(0, 1)$-entry $-5$. -/
theorem printed_thm_toe_part_b_counterexample :
    ∃ (a : ℤ → ℝ) (x y : Fin 2 → ℝ),
      IsUnit (rowToeplitz 2 a) ∧
      rowToeplitz 2 a *ᵥ x = printedToeplitzRhs 2 a ∧
      rowToeplitz 2 a *ᵥ y = Pi.single 0 1 ∧
      (rowToeplitz 2 a)⁻¹ ≠
        Matrix.circulant y * Matrix.unitUpperSubCirculant x +
          Matrix.circulant x * Matrix.upperCirculant y := by
  let a : ℤ → ℝ := fun k ↦
    if k = -1 then 1 else if k = 0 then 2 else if k = 1 then 3 else 0
  let x : Fin 2 → ℝ := ![-2, 4]
  let y : Fin 2 → ℝ := ![2, -3]
  have hdet : (rowToeplitz 2 a).det = 1 := by
    rw [Matrix.det_fin_two]
    simp [a]
    norm_num
  have hunit : IsUnit (rowToeplitz 2 a) := by
    rw [Matrix.isUnit_iff_isUnit_det, hdet]
    exact isUnit_one
  have hx : rowToeplitz 2 a *ᵥ x = printedToeplitzRhs 2 a := by
    ext i
    fin_cases i <;> simp [a, x, mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  have hy : rowToeplitz 2 a *ᵥ y = Pi.single 0 1 := by
    ext i
    fin_cases i <;> simp [a, y, mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  have hne :
      (rowToeplitz 2 a)⁻¹ ≠
        Matrix.circulant y * Matrix.unitUpperSubCirculant x +
          Matrix.circulant x * Matrix.upperCirculant y := by
    intro heq
    have hmul :
        rowToeplitz 2 a *
            (Matrix.circulant y * Matrix.unitUpperSubCirculant x +
              Matrix.circulant x * Matrix.upperCirculant y) = 1 := by
      rw [← heq]
      exact Matrix.mul_nonsing_inv (rowToeplitz 2 a) (hdet ▸ isUnit_one)
    have h01 := congrArg (fun M ↦ M 0 1) hmul
    simp [a, x, y, Matrix.mul_apply, Fin.sum_univ_two] at h01
    norm_num at h01
  exact ⟨a, x, y, hunit, hx, hy, hne⟩

end RowToeplitzInversion

/-! ### 2. Toeplitz Derivation and $n = 1$ Boundary of $(a I_n + b J_n)^{-1}$ -/

section SmulOneAddSmulOnes

/-- Derivation of $(a I_n + b J_n)^{-1} = (a(a + n b))^{-1}((a + n b) I_n - b J_n)$ on `Fin n`
via Toeplitz inversion (`thm_toe_repaired`), constructing the explicit fundamental solution vectors
$x = 0$ and $y = \big(\frac{a + n b - b}{a(a + n b)}, \frac{-b}{a(a + n b)}, \dots,
\frac{-b}{a(a + n b)}\big)^T$ and evaluating the circulant-triangular representation. -/
theorem inv_smul_one_add_smul_ones_via_toeplitz {n : ℕ} [NeZero n] {K : Type*} [Field K]
    {a b : K} (ha : a ≠ 0) (hab : a + (n : K) * b ≠ 0) :
    (a • (1 : Matrix (Fin n) (Fin n) K) + b • Matrix.of fun _ _ ↦ (1 : K))⁻¹ =
      (a * (a + (n : K) * b))⁻¹ •
        ((a + (n : K) * b) • (1 : Matrix (Fin n) (Fin n) K) -
          b • Matrix.of fun _ _ ↦ (1 : K)) := by
  let sym : ℤ → K := fun m ↦ if m = 0 then a + b else b
  have hM_eq : a • (1 : Matrix (Fin n) (Fin n) K) + b • Matrix.of (fun _ _ ↦ (1 : K)) =
      rowToeplitz n sym := by
    ext i j
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.of_apply, rowToeplitz_apply, smul_eq_mul, smul_eq_mul]
    have hiff : ((i : ℤ) - (j : ℤ) = 0) ↔ i = j := by
      rw [sub_eq_zero, Nat.cast_inj, Fin.ext_iff]
    simp only [sym, hiff]
    split_ifs <;> ring
  have hrhs : repairedToeplitzRhs n sym = 0 := by
    ext k
    rw [repairedToeplitzRhs_apply, Pi.zero_apply]
    split_ifs with hk
    · rfl
    · have hkn : ((k.val : ℤ) - (n : ℤ)) ≠ 0 := by
        have hlt : k.val < n := k.isLt
        omega
      have hk0 : k ≠ 0 := fun h ↦ hk (by simp [h])
      simp [sym, hkn, hk0]
  let d : K := a * (a + (n : K) * b)
  let x : Fin n → K := 0
  let y : Fin n → K := fun k ↦
    if k = 0 then (a + (n : K) * b - b) / d else -b / d
  have hx : rowToeplitz n sym *ᵥ x = repairedToeplitzRhs n sym := by
    rw [mulVec_zero, hrhs]
  have hy_decomp : ∀ k : Fin n, y k = (if k = 0 then a⁻¹ else 0) - b / d := by
    intro k
    dsimp [y, d]
    split_ifs with hk
    · field_simp
    · ring
  have hsum_y : ∑ j : Fin n, y j = (a + (n : K) * b)⁻¹ := by
    simp_rw [hy_decomp]
    simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp [d]
    field_simp
    ring
  have hy : rowToeplitz n sym *ᵥ y = Pi.single 0 1 := by
    rw [← hM_eq]
    ext i
    simp only [mulVec, dotProduct, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.of_apply, smul_eq_mul, mul_one, add_mul, Finset.sum_add_distrib]
    have hrow :
        (∑ j : Fin n, a * (if i = j then (1 : K) else 0) * y j) = a * y i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        have hij : i ≠ j := hji.symm
        simp [hij]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    have hones : (∑ j : Fin n, b * y j) = b * ∑ j : Fin n, y j := by
      rw [Finset.mul_sum]
    rw [hrow, hones, hsum_y, hy_decomp i, Pi.single_apply]
    dsimp [d]
    by_cases hi0 : i = 0
    · subst hi0
      simp only [↓reduceIte]
      field_simp
      ring
    · simp only [hi0, ↓reduceIte]
      field_simp
      ring
  have hinv := (thm_toe_repaired sym hx hy).2
  have hcirc0 : Matrix.circulant (0 : Fin n → K) = 0 := by
    ext i j
    simp
  rw [hM_eq, hinv]
  dsimp only [x]
  rw [Matrix.unitUpperSubCirculant_zero, mul_one, hcirc0, zero_mul, add_zero]
  ext i j
  rw [Matrix.circulant_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, smul_eq_mul, smul_eq_mul,
    smul_eq_mul]
  dsimp only [y, d]
  have hsub0 : (i - j = 0) ↔ i = j := sub_eq_zero
  simp only [hsub0]
  split_ifs <;> field_simp
  ring

/-- Counterexample at $n = 1$ over $\mathbb{R}$ showing that invertibility of $a I_1 + b J_1$
alone does not suffice for the formula $(a(a + n b))^{-1}((a + n b) I_1 - b J_1)$ when $a = 0$:
at $a = 0$ and $b = 1$, $a I_1 + b J_1 = I_1$ is invertible with inverse $I_1$, whereas
$(a(a + 1 \cdot b))^{-1}((a + 1 \cdot b) I_1 - b J_1) = 0$. -/
theorem coro_detinv_part_b_counterexample :
    ∃ a b : ℝ,
      IsUnit (a • (1 : Matrix (Fin 1) (Fin 1) ℝ) + b • Matrix.of fun _ _ ↦ (1 : ℝ)) ∧
      (a • (1 : Matrix (Fin 1) (Fin 1) ℝ) + b • Matrix.of fun _ _ ↦ (1 : ℝ))⁻¹ ≠
        (a * (a + (Fintype.card (Fin 1) : ℝ) * b))⁻¹ •
          ((a + (Fintype.card (Fin 1) : ℝ) * b) • (1 : Matrix (Fin 1) (Fin 1) ℝ) -
            b • Matrix.of fun _ _ ↦ (1 : ℝ)) := by
  refine ⟨0, 1, ?_, ?_⟩
  · have hmat :
        (0 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) + (1 : ℝ) • Matrix.of (fun _ _ ↦ (1 : ℝ)) =
          1 := by
      ext i j
      fin_cases i
      fin_cases j
      simp
    rw [hmat]
    exact isUnit_one
  · intro h
    have hmat :
        (0 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) + (1 : ℝ) • Matrix.of (fun _ _ ↦ (1 : ℝ)) =
          1 := by
      ext i j
      fin_cases i
      fin_cases j
      simp
    have h00 := congrArg (fun M ↦ M 0 0) h
    rw [hmat, inv_one] at h00
    simp at h00

end SmulOneAddSmulOnes

end Papers.arxiv_2211_11164
