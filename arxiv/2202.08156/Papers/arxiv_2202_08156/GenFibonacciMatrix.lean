module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kalika Prasad, Hrishikesh Mahato, Munesh
   Kumari, "A novel public key cryptography based on generalized Lucas matrices",
   arXiv:2202.08156 (v1), https://arxiv.org/abs/2202.08156, DOI:
   https://doi.org/10.22049/CCO.2024.28022.1419. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.NegOnePow
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

import Mathlib.Algebra.Ring.Parity

/-!
# Generalized Fibonacci Sequences and Generalized Fibonacci Matrices

This module formalizes the two-sided generalized Fibonacci sequences
$\{f_{k,n}\}_{n \in \mathbb{Z}}$ of order $k \ge 2$ and the corresponding generalized Fibonacci
matrices $Q_k^n = \mathrm{GFM}(k, n)$ from Prasad, Mahato, and Kumari (`arXiv:2202.08156v1`).

## Main declarations

- `Papers.arxiv_2202_08156.genFibOneR`, `Papers.arxiv_2202_08156.genFibOne`,
  `Papers.arxiv_2202_08156.genFibNegOne`, `Papers.arxiv_2202_08156.genFibGL`: the elementary
  generalized Fibonacci matrix $Q_k^1$ (over any semiring and over $\mathbb{Z}$), its inverse
  $Q_k^{-1}$, and its packaging in `GL (Fin k) ℤ` for $k \ge 2$.
- `Papers.arxiv_2202_08156.genFibOne_mul_apply_zero`,
  `Papers.arxiv_2202_08156.genFibOne_mul_apply_succ`: row-action formulas for left
  multiplication by $Q_k^1$.
- `Papers.arxiv_2202_08156.genFib`, `Papers.arxiv_2202_08156.genFib_init_lt`,
  `Papers.arxiv_2202_08156.genFib_init_pred`, `Papers.arxiv_2202_08156.genFib_add`,
  `Papers.arxiv_2202_08156.genFib_neg_one`, `Papers.arxiv_2202_08156.genFib_neg_two`: the
  two-sided generalized Fibonacci sequence $\{f_{k,n}\}_{n \in \mathbb{Z}}$, its initial values,
  its $k$-step linear recurrence across all integers, and its initial negative-index values.
- `Papers.arxiv_2202_08156.genFibMatrix`, `Papers.arxiv_2202_08156.genFibMatrix_apply_eq_sum`,
  `Papers.arxiv_2202_08156.genFibMatrix_eq_zpow`, `Papers.arxiv_2202_08156.det_genFibOne`:
  the generalized Fibonacci matrix $Q_k^n = \mathrm{GFM}(k, n)$, its unified entry-sum formula,
  its identification with $(Q_k^1)^n$ in `GL (Fin k) ℤ`, and $\det(Q_k^1) = (-1)^{k-1}$.
- `Papers.arxiv_2202_08156.genFibMatrix_zero`, `Papers.arxiv_2202_08156.genFibMatrix_one`,
  `Papers.arxiv_2202_08156.genFibMatrix_neg_one`, `Papers.arxiv_2202_08156.genFibOne_pow_eq`,
  `Papers.arxiv_2202_08156.genFibNegOne_pow_eq`, `Papers.arxiv_2202_08156.genFibMatrix_mul`,
  `Papers.arxiv_2202_08156.commute_genFibMatrix`,
  `Papers.arxiv_2202_08156.genFibMatrix_mul_neg`,
  `Papers.arxiv_2202_08156.genFibMatrix_neg_mul`, `Papers.arxiv_2202_08156.det_genFibMatrix`,
  `Papers.arxiv_2202_08156.det_genFibMatrix_eq_neg_one_zpow`: power, multiplication,
  commutativity, inverse, and determinant identities for $Q_k^n$.

## Source correspondence

- `5thLucasCryptography.tex` (`arXiv:2202.08156v1`, Section 3.1):
  - Equations  and : `genFib`, `genFib_init_lt`,
    `genFib_init_pred`, `genFib_add`, `genFib_neg_one`, `genFib_neg_two`.
  - Equation  and elementary matrices $Q_k^1, Q_k^{-1}$: `genFibOne`,
    `genFibNegOne`, `genFibOne_mul_genFibNegOne`, `genFibNegOne_mul_genFibOne`, `genFibGL`,
    `genFibMatrix`, `genFibMatrix_apply_eq_sum`, `genFibMatrix_eq_zpow`.
  - Theorem : `genFibOne_pow_eq`, `genFibNegOne_pow_eq`,
    `coe_genFibGL_zpow`, `coe_genFibGL_inv_zpow`, `genFibMatrix_mul`, `commute_genFibMatrix`,
    `genFibMatrix_mul_neg`, `genFibMatrix_neg_mul`, `det_genFibMatrix`,
    `det_genFibMatrix_eq_neg_one_zpow`.
  - Lemma : `genFibOneR_mul_apply_zero`, `genFibOneR_mul_apply_succ`,
    `genFibOne_mul_apply_zero`, `genFibOne_mul_apply_succ`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2202_08156

/-! ### Elementary generalized Fibonacci matrix $Q_k^1$ and its inverse $Q_k^{-1}$ -/

/-- Elementary generalized Fibonacci matrix $Q_k^1$ of order $k$ over a semiring $R$. -/
@[expose] def genFibOneR (R : Type*) [Semiring R] (k : ℕ) : Matrix (Fin k) (Fin k) R :=
  Matrix.of fun (i j : Fin k) ↦
    if (i : ℕ) = 0 then 1 else if (i : ℕ) = (j : ℕ) + 1 then 1 else 0

theorem genFibOneR_def (R : Type*) [Semiring R] (k : ℕ) :
    genFibOneR R k =
      Matrix.of fun (i j : Fin k) ↦
        if (i : ℕ) = 0 then 1 else if (i : ℕ) = (j : ℕ) + 1 then 1 else 0 :=
  rfl

@[simp, grind =]
theorem genFibOneR_apply_zero (R : Type*) [Semiring R] {k : ℕ} [NeZero k] (j : Fin k) :
    genFibOneR R k 0 j = 1 := by
  simp [genFibOneR]

@[simp, grind =]
theorem genFibOneR_apply_succ (R : Type*) [Semiring R] (k : ℕ) (i : Fin k) (j : Fin (k + 1)) :
    genFibOneR R (k + 1) i.succ j = if i.castSucc = j then 1 else 0 := by
  simp only [genFibOneR, Matrix.of_apply, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero,
    and_false, ↓reduceIte]
  by_cases h : i.castSucc = j
  · subst h
    simp
  · have hval : (i : ℕ) ≠ (j : ℕ) := fun hv ↦ h (Fin.ext hv)
    simp [h, hval]

/-- Elementary generalized Fibonacci matrix $Q_k^1$ of order $k$ over $\mathbb{Z}$. -/
@[expose] def genFibOne (k : ℕ) : Matrix (Fin k) (Fin k) ℤ :=
  Matrix.of fun (i j : Fin k) ↦
    if (i : ℕ) = 0 then 1 else if (i : ℕ) = (j : ℕ) + 1 then 1 else 0

theorem genFibOne_def (k : ℕ) :
    genFibOne k =
      Matrix.of fun (i j : Fin k) ↦
        if (i : ℕ) = 0 then 1 else if (i : ℕ) = (j : ℕ) + 1 then 1 else 0 :=
  rfl

theorem genFibOneR_int (k : ℕ) : genFibOneR ℤ k = genFibOne k := rfl

@[simp, grind =]
theorem genFibOne_apply_zero {k : ℕ} [NeZero k] (j : Fin k) :
    genFibOne k 0 j = 1 :=
  genFibOneR_apply_zero ℤ j

@[simp, grind =]
theorem genFibOne_apply_succ (k : ℕ) (i : Fin k) (j : Fin (k + 1)) :
    genFibOne (k + 1) i.succ j = if i.castSucc = j then 1 else 0 :=
  genFibOneR_apply_succ ℤ k i j

/-- Inverse elementary generalized Fibonacci matrix $Q_k^{-1}$ of order $k$ over $\mathbb{Z}$. -/
@[expose] def genFibNegOne (k : ℕ) : Matrix (Fin k) (Fin k) ℤ :=
  Matrix.of fun (i j : Fin k) ↦
    if (i : ℕ) + 1 < k then (if (i : ℕ) + 1 = (j : ℕ) then 1 else 0)
    else (if (j : ℕ) = 0 then 1 else -1)

theorem genFibNegOne_def (k : ℕ) :
    genFibNegOne k =
      Matrix.of fun (i j : Fin k) ↦
        if (i : ℕ) + 1 < k then (if (i : ℕ) + 1 = (j : ℕ) then 1 else 0)
        else (if (j : ℕ) = 0 then 1 else -1) :=
  rfl

@[simp, grind =]
theorem genFibNegOne_apply_castSucc (k : ℕ) (i : Fin k) (j : Fin (k + 1)) :
    genFibNegOne (k + 1) i.castSucc j = if i.succ = j then 1 else 0 := by
  simp only [genFibNegOne, Matrix.of_apply, Fin.val_castSucc, Nat.add_lt_add_iff_right, i.isLt,
    ↓reduceIte]
  by_cases h : i.succ = j
  · subst h
    simp
  · have hval : (i : ℕ) + 1 ≠ (j : ℕ) := fun hv ↦ h (Fin.ext hv)
    simp [h, hval]

@[simp, grind =]
theorem genFibNegOne_apply_last (k : ℕ) (j : Fin (k + 1)) :
    genFibNegOne (k + 1) (Fin.last k) j = if j = 0 then 1 else -1 := by
  simp only [genFibNegOne, Matrix.of_apply, Fin.val_last, lt_self_iff_false, ↓reduceIte]
  by_cases h : j = 0
  · subst h
    simp
  · have hval : (j : ℕ) ≠ 0 := fun hv ↦ h (Fin.ext hv)
    simp [h, hval]

/-! ### Row and column actions of $Q_k^1$ -/

/-- Left-multiplication by $Q_k^1$ sets row $0$ to the column sums of $A$. -/
theorem genFibOneR_mul_apply_zero {R : Type*} [Semiring R] {k n : ℕ}
    (A : Matrix (Fin k) (Fin n) R) (hk0 : 0 < k) (j : Fin n) :
    (genFibOneR R k * A) ⟨0, hk0⟩ j = ∑ i : Fin k, A i j := by
  simp [Matrix.mul_apply, genFibOneR]

/-- Left-multiplication by $Q_k^1$ shifts row $i$ of $A$ down to row $i + 1$ for $i + 1 < k$. -/
theorem genFibOneR_mul_apply_succ {R : Type*} [Semiring R] {k n : ℕ}
    (A : Matrix (Fin k) (Fin n) R) {i : ℕ} (hi : i + 1 < k) (j : Fin n) :
    (genFibOneR R k * A) ⟨i + 1, hi⟩ j = A ⟨i, Nat.lt_of_succ_lt hi⟩ j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single ⟨i, Nat.lt_of_succ_lt hi⟩]
  · simp [genFibOneR]
  · intro r _ hr
    have hne : i ≠ (r : ℕ) := fun h ↦ hr (Fin.ext h.symm)
    simp [genFibOneR, hne]
  · simp

/-- Left-multiplication by $Q_k^1$ over $\mathbb{Z}$ sets row $0$ to the column sums of $A$. -/
theorem genFibOne_mul_apply_zero {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℤ) (hk0 : 0 < k)
    (j : Fin n) :
    (genFibOne k * A) ⟨0, hk0⟩ j = ∑ i : Fin k, A i j :=
  genFibOneR_mul_apply_zero A hk0 j

/-- Left-multiplication by $Q_k^1$ over $\mathbb{Z}$ shifts row $i$ of $A$ down to row $i + 1$. -/
theorem genFibOne_mul_apply_succ {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℤ) {i : ℕ}
    (hi : i + 1 < k) (j : Fin n) :
    (genFibOne k * A) ⟨i + 1, hi⟩ j = A ⟨i, Nat.lt_of_succ_lt hi⟩ j :=
  genFibOneR_mul_apply_succ A hi j

private theorem mul_genFibOne_apply_castSucc {m k : ℕ} (A : Matrix (Fin m) (Fin (k + 1)) ℤ)
    (i : Fin m) (j : Fin k) :
    (A * genFibOne (k + 1)) i j.castSucc = A i 0 + A i j.succ := by
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  simp only [genFibOne_apply_zero, mul_one, genFibOne_apply_succ, Fin.castSucc_inj]
  congr 1
  rw [Finset.sum_eq_single j]
  · simp
  · intro r _ hr
    simp [hr]
  · simp

private theorem mul_genFibOne_apply_last {m k : ℕ} (A : Matrix (Fin m) (Fin (k + 1)) ℤ)
    (i : Fin m) :
    (A * genFibOne (k + 1)) i (Fin.last k) = A i 0 := by
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  simp only [genFibOne_apply_zero, mul_one, genFibOne_apply_succ]
  have hzero : ∑ x : Fin k, A i x.succ *
      (if x.castSucc = Fin.last k then (1 : ℤ) else 0) = 0 := by
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    have hne : x.castSucc ≠ Fin.last k := (Fin.castSucc_lt_last x).ne
    simp [hne]
  rw [hzero, add_zero]

private theorem genFibOne_succ_mul_genFibNegOne (m : ℕ) :
    genFibOne (m + 1) * genFibNegOne (m + 1) = 1 := by
  ext i j
  refine Fin.cases ?_ (fun i' ↦ ?_) i
  · have hrow0 : (genFibOne (m + 1) * genFibNegOne (m + 1)) 0 j =
        ∑ r : Fin (m + 1), genFibNegOne (m + 1) r j := by
      simpa using genFibOne_mul_apply_zero (genFibNegOne (m + 1)) (Nat.succ_pos m) j
    rw [hrow0, Fin.sum_univ_castSucc]
    simp only [genFibNegOne_apply_castSucc, genFibNegOne_apply_last]
    refine Fin.cases ?_ (fun j' ↦ ?_) j
    · simp
    · simp [(Fin.succ_ne_zero j').symm]
  · have hsucc : (genFibOne (m + 1) * genFibNegOne (m + 1)) i'.succ j =
        genFibNegOne (m + 1) i'.castSucc j :=
      genFibOne_mul_apply_succ (genFibNegOne (m + 1)) (Nat.succ_lt_succ i'.isLt) j
    rw [hsucc, genFibNegOne_apply_castSucc]
    simp [Matrix.one_apply]

private theorem genFibNegOne_succ_mul_genFibOne (m : ℕ) :
    genFibNegOne (m + 1) * genFibOne (m + 1) = 1 := by
  ext i j
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i
  · rw [Matrix.mul_apply, Fin.sum_univ_succ]
    simp only [genFibNegOne_apply_last, ↓reduceIte, genFibOne_apply_zero, mul_one,
      Fin.succ_ne_zero, genFibOne_apply_succ]
    refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · have hzero : ∑ x : Fin m, (-1 : ℤ) *
          (if x.castSucc = Fin.last m then (1 : ℤ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        have hne : x.castSucc ≠ Fin.last m := (Fin.castSucc_lt_last x).ne
        simp [hne]
      rw [hzero, add_zero]
      simp
    · simp only [Fin.castSucc_inj, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, add_neg_cancel]
      have hne : Fin.last m ≠ j'.castSucc := (Fin.castSucc_lt_last j').ne'
      simp [hne]
  · rw [Matrix.mul_apply, Finset.sum_eq_single i'.succ]
    · simp [Matrix.one_apply]
    · intro r _ hr
      simp [genFibNegOne_apply_castSucc, hr.symm]
    · simp

/-- Right inverse identity $Q_k^1 Q_k^{-1} = I_k$ for $k \ge 2$. -/
theorem genFibOne_mul_genFibNegOne {k : ℕ} (hk : 2 ≤ k) :
    genFibOne k * genFibNegOne k = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  exact genFibOne_succ_mul_genFibNegOne (m + 1)

/-- Left inverse identity $Q_k^{-1} Q_k^1 = I_k$ for $k \ge 2$. -/
theorem genFibNegOne_mul_genFibOne {k : ℕ} (hk : 2 ≤ k) :
    genFibNegOne k * genFibOne k = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  exact genFibNegOne_succ_mul_genFibOne (m + 1)

/-- Elementary generalized Fibonacci matrix $Q_k^1$ packaged in `GL (Fin k) ℤ` for $k \ge 2$. -/
@[expose] def genFibGL (k : ℕ) (hk : 2 ≤ k) : GL (Fin k) ℤ :=
  Units.mk (genFibOne k) (genFibNegOne k)
    (genFibOne_mul_genFibNegOne hk) (genFibNegOne_mul_genFibOne hk)

@[simp]
theorem coe_genFibGL (k : ℕ) (hk : 2 ≤ k) :
    ((genFibGL k hk : GL (Fin k) ℤ) : Matrix (Fin k) (Fin k) ℤ) = genFibOne k :=
  rfl

@[simp]
theorem coe_genFibGL_inv (k : ℕ) (hk : 2 ≤ k) :
    (((genFibGL k hk)⁻¹ : GL (Fin k) ℤ) : Matrix (Fin k) (Fin k) ℤ) = genFibNegOne k :=
  rfl

/-! ### Two-sided generalized Fibonacci sequence $\{f_{k,n}\}$ -/

/-- Two-sided generalized Fibonacci sequence $\{f_{k,n}\}_{n \in \mathbb{Z}}$ of order $k \ge 2$,
defined as the $(k-1, 0)$ entry of $(Q_k^1)^n$ in `GL (Fin k) ℤ` (and $0$ for $k < 2$). -/
@[expose] def genFib (k : ℕ) (n : ℤ) : ℤ :=
  if hk : 2 ≤ k then
    ((genFibGL k hk ^ n : GL (Fin k) ℤ) : Matrix (Fin k) (Fin k) ℤ)
      ⟨k - 1, Nat.sub_lt (by omega) zero_lt_one⟩ ⟨0, by omega⟩
  else 0

theorem genFib_def (k : ℕ) (n : ℤ) :
    genFib k n =
      if hk : 2 ≤ k then
        ((genFibGL k hk ^ n : GL (Fin k) ℤ) : Matrix (Fin k) (Fin k) ℤ)
          ⟨k - 1, Nat.sub_lt (by omega) zero_lt_one⟩ ⟨0, by omega⟩
      else 0 :=
  rfl

private theorem genFib_of_two_le {k : ℕ} (hk : 2 ≤ k) (n : ℤ) :
    genFib k n =
      ((genFibGL k hk ^ n : GL (Fin k) ℤ) : Matrix (Fin k) (Fin k) ℤ)
        ⟨k - 1, Nat.sub_lt (by omega) zero_lt_one⟩ ⟨0, by omega⟩ := by
  simp only [genFib, hk, ↓reduceDIte]

private noncomputable def genFibPowMat (k : ℕ) (hk : 2 ≤ k) (n : ℤ) : Matrix (Fin k) (Fin k) ℤ :=
  ((genFibGL k hk ^ n : GL (Fin k) ℤ) : Matrix (Fin k) (Fin k) ℤ)

private theorem genFibPowMat_add_one_left {k : ℕ} (hk : 2 ≤ k) (n : ℤ) :
    genFibPowMat k hk (n + 1) = genFibOne k * genFibPowMat k hk n := by
  simp only [genFibPowMat]
  rw [add_comm n 1, zpow_add, zpow_one, Units.val_mul, coe_genFibGL]

private theorem genFibPowMat_add_one_right {k : ℕ} (hk : 2 ≤ k) (n : ℤ) :
    genFibPowMat k hk (n + 1) = genFibPowMat k hk n * genFibOne k := by
  simp only [genFibPowMat]
  rw [zpow_add_one, Units.val_mul, coe_genFibGL]

private theorem genFibPowMat_row_shift {k : ℕ} (hk : 2 ≤ k) (d : ℕ) :
    ∀ (n : ℤ) (i : ℕ) (hid : i + d < k) (j : Fin k),
      genFibPowMat k hk n ⟨i, by omega⟩ j =
        genFibPowMat k hk (n + d) ⟨i + d, hid⟩ j := by
  induction d with
  | zero =>
    intro n i hid j
    simp
  | succ d ih =>
    intro n i hid j
    have hi1 : i + d < k := by omega
    rw [ih n i hi1 j, Nat.cast_add, Nat.cast_one, ← add_assoc,
      genFibPowMat_add_one_left hk (n + d)]
    have hsucc : (genFibOne k * genFibPowMat k hk (n + d)) ⟨(i + d) + 1, hid⟩ j =
        genFibPowMat k hk (n + d) ⟨i + d, hi1⟩ j :=
      genFibOne_mul_apply_succ (genFibPowMat k hk (n + d)) hid j
    exact hsucc.symm

private theorem genFibPowMat_col_zero {k : ℕ} (hk : 2 ≤ k) (n : ℤ) (i : Fin k) :
    genFibPowMat k hk n i ⟨0, by omega⟩ = genFib k (k + n - 1 - i) := by
  have hshift := genFibPowMat_row_shift hk (k - 1 - (i : ℕ)) n (i : ℕ) (by omega) ⟨0, by omega⟩
  have hid1 : (⟨(i : ℕ), i.isLt⟩ : Fin k) = i := Fin.ext rfl
  have hid2 : (⟨(i : ℕ) + (k - 1 - (i : ℕ)), by omega⟩ : Fin k) =
      ⟨k - 1, Nat.sub_lt (by omega) zero_lt_one⟩ := by
    ext
    dsimp
    omega
  have hexp : n + ((k - 1 - (i : ℕ) : ℕ) : ℤ) = (k : ℤ) + n - 1 - (i : ℤ) := by omega
  rw [hid1, hid2, hexp] at hshift
  rw [hshift, genFib_of_two_le hk]
  rfl

/-- Initial zero values of the generalized Fibonacci sequence: $f_{k, r} = 0$ for $r < k - 1$. -/
theorem genFib_init_lt {k : ℕ} (hk : 2 ≤ k) {r : ℕ} (hr : r < k - 1) :
    genFib k (r : ℤ) = 0 := by
  have hcol := genFibPowMat_col_zero hk 0 ⟨k - 1 - r, by omega⟩
  have hexp : (k : ℤ) + 0 - 1 - ((⟨k - 1 - r, by omega⟩ : Fin k) : ℕ) = (r : ℤ) := by
    dsimp
    omega
  rw [hexp] at hcol
  rw [← hcol]
  have hzero : genFibPowMat k hk 0 = 1 := by simp [genFibPowMat]
  rw [hzero, Matrix.one_apply]
  have hne : (⟨k - 1 - r, by omega⟩ : Fin k) ≠ ⟨0, by omega⟩ := by
    intro h
    have hv := congrArg Fin.val h
    dsimp at hv
    omega
  simp [hne]

/-- Initial unit value of the generalized Fibonacci sequence: $f_{k, k-1} = 1$. -/
theorem genFib_init_pred {k : ℕ} (hk : 2 ≤ k) :
    genFib k ((k - 1 : ℕ) : ℤ) = 1 := by
  have hcol := genFibPowMat_col_zero hk 0 ⟨0, by omega⟩
  have hexp : (k : ℤ) + 0 - 1 - ((⟨0, by omega⟩ : Fin k) : ℕ) = ((k - 1 : ℕ) : ℤ) := by
    dsimp
    omega
  rw [hexp] at hcol
  rw [← hcol]
  have hzero : genFibPowMat k hk 0 = 1 := by simp [genFibPowMat]
  rw [hzero, Matrix.one_apply]
  simp

/-- Two-sided $k$-step recurrence $f_{k, k+n} = \sum_{j=0}^{k-1} f_{k, n+j}$ for all
$n \in \mathbb{Z}$ and $k \ge 2$. -/
theorem genFib_add {k : ℕ} (hk : 2 ≤ k) (n : ℤ) :
    genFib k (k + n) = ∑ j : Fin k, genFib k (n + j) := by
  have hcol0 := genFibPowMat_col_zero hk (n + 1) ⟨0, by omega⟩
  have hexp0 : (k : ℤ) + (n + 1) - 1 - ((⟨0, by omega⟩ : Fin k) : ℕ) = (k : ℤ) + n := by
    dsimp
    omega
  rw [hexp0] at hcol0
  rw [← hcol0, genFibPowMat_add_one_left hk n,
    genFibOne_mul_apply_zero (genFibPowMat k hk n) (by omega) ⟨0, by omega⟩]
  have hsum : ∑ i : Fin k, genFibPowMat k hk n i ⟨0, by omega⟩ =
      ∑ i : Fin k, genFib k (n + ((Fin.rev i : Fin k) : ℕ)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [genFibPowMat_col_zero hk n i]
    congr 1
    rw [Fin.val_rev]
    omega
  rw [hsum]
  exact Equiv.sum_comp Fin.revPerm (fun j : Fin k ↦ genFib k (n + (j : ℕ)))

/-- Negative-index value $f_{k, -1} = 1$ for all $k \ge 2$. -/
theorem genFib_neg_one {k : ℕ} (hk : 2 ≤ k) : genFib k (-1) = 1 := by
  rw [genFib_of_two_le hk (-1), zpow_neg_one, coe_genFibGL_inv, genFibNegOne]
  simp [show ¬ ((k - 1 : ℕ) + 1 < k) by omega]

/-- Negative-index value $f_{k, -2} = -1$ for all $k \ge 3$. -/
theorem genFib_neg_two {k : ℕ} (hk : 3 ≤ k) : genFib k (-2) = -1 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
  have hrec := genFib_add (k := m + 3) (by omega) (-2)
  have hlhs : genFib (m + 3) (((m + 3 : ℕ) : ℤ) + (-2)) = 0 := by
    have hidx : (((m + 3 : ℕ) : ℤ) + (-2)) = ((m + 1 : ℕ) : ℤ) := by omega
    rw [hidx]
    exact genFib_init_lt (k := m + 3) (by omega) (by omega)
  rw [hlhs] at hrec
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at hrec
  have h0 : genFib (m + 3) (-2 + ((0 : Fin (m + 3)) : ℕ)) = genFib (m + 3) (-2) := by
    simp
  have h1 : genFib (m + 3) (-2 + (((0 : Fin (m + 2)).succ : Fin (m + 3)) : ℕ)) = 1 := by
    have hidx : (-2 + (((0 : Fin (m + 2)).succ : Fin (m + 3)) : ℕ) : ℤ) = -1 := by simp
    rw [hidx]
    exact genFib_neg_one (by omega)
  have hrest : ∑ x : Fin (m + 1),
      genFib (m + 3) (-2 + ((x.succ.succ : Fin (m + 3)) : ℕ)) = 0 := by
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    have hidx : (-2 + ((x.succ.succ : Fin (m + 3)) : ℕ) : ℤ) = ((x : ℕ) : ℤ) := by
      simp
      omega
    rw [hidx]
    exact genFib_init_lt (k := m + 3) (by omega) (by omega)
  rw [h0, h1, hrest] at hrec
  omega

/-! ### Generalized Fibonacci matrix $Q_k^n = \mathrm{GFM}(k, n)$ -/

/-- Generalized Fibonacci matrix $Q_k^n = \mathrm{GFM}(k, n)$ of order $k$ and index
$n \in \mathbb{Z}$. -/
@[expose] def genFibMatrix (k : ℕ) (n : ℤ) : Matrix (Fin k) (Fin k) ℤ :=
  Matrix.of fun (i j : Fin k) ↦
    if (j : ℕ) = 0 then genFib k (k + n - 1 - i)
    else ∑ r : Fin (k - j), genFib k (n - i + j - 1 + r)

theorem genFibMatrix_def (k : ℕ) (n : ℤ) :
    genFibMatrix k n =
      Matrix.of fun (i j : Fin k) ↦
        if (j : ℕ) = 0 then genFib k (k + n - 1 - i)
        else ∑ r : Fin (k - j), genFib k (n - i + j - 1 + r) :=
  rfl

@[simp, grind =]
theorem genFibMatrix_apply_zero {k : ℕ} [NeZero k] (n : ℤ) (i : Fin k) :
    genFibMatrix k n i 0 = genFib k (k + n - 1 - i) := by
  simp [genFibMatrix]

@[simp, grind =]
theorem genFibMatrix_apply_succ (k : ℕ) (n : ℤ) (i : Fin (k + 1)) (j : Fin k) :
    genFibMatrix (k + 1) n i j.succ =
      ∑ r : Fin (k - j), genFib (k + 1) (n - (i : ℤ) + (j : ℤ) + (r : ℤ)) := by
  simp only [genFibMatrix, Matrix.of_apply, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero,
    and_false, ↓reduceIte, Nat.cast_add, Nat.cast_one]
  have hdim : k + 1 - ((j : ℕ) + 1) = k - (j : ℕ) := by omega
  refine (Equiv.sum_comp (Fin.castOrderIso hdim.symm).toEquiv
    (fun r : Fin (k + 1 - ((j : ℕ) + 1)) ↦
      genFib (k + 1) (n - (i : ℤ) + ((j : ℤ) + 1) - 1 + (r : ℤ)))).symm.trans ?_
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  congr 1
  simp only [RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply, Fin.val_cast]
  omega

/-- Unified entry formula for `genFibMatrix k n i j` valid for all columns `j : Fin k`,
including `j = 0`. -/
theorem genFibMatrix_apply_eq_sum (k : ℕ) (n : ℤ) (i j : Fin k) :
    genFibMatrix k n i j = ∑ r : Fin (k - j), genFib k (n - i + j - 1 + r) := by
  rw [genFibMatrix, Matrix.of_apply]
  split_ifs with hj
  · rw [hj, Nat.sub_zero, Nat.cast_zero, add_zero]
    by_cases hk : 2 ≤ k
    · have hrec := genFib_add hk (n - (i : ℤ) - 1)
      have hexp : (k : ℤ) + (n - (i : ℤ) - 1) = (k : ℤ) + n - 1 - (i : ℤ) := by omega
      rw [hexp] at hrec
      rw [hrec]
    · simp [genFib, hk]
  · rfl

private theorem genFibPowMat_col_pos {k : ℕ} (hk : 2 ≤ k) (d : ℕ) :
    ∀ (hd1 : 1 ≤ d) (hdk : d < k) (n : ℤ) (i : Fin k),
      genFibPowMat k hk n i ⟨k - d, by omega⟩ =
        ∑ r : Fin d, genFib k (n - i + ((k - d : ℕ) : ℤ) - 1 + r) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  induction d with
  | zero =>
    intro hd1
    omega
  | succ d ih =>
    intro hd1 hdk n i
    by_cases hd0 : d = 0
    · subst hd0
      have hcol_last : (⟨m + 1 - 1, by omega⟩ : Fin (m + 1)) = Fin.last m := by
        ext
        simp
      have hn : n = (n - 1) + 1 := by omega
      rw [hcol_last]
      conv_lhs => rw [hn, genFibPowMat_add_one_right hk (n - 1)]
      rw [mul_genFibOne_apply_last (genFibPowMat (m + 1) hk (n - 1)) i]
      have hzero : (0 : Fin (m + 1)) = ⟨0, by omega⟩ := rfl
      rw [hzero, genFibPowMat_col_zero hk (n - 1) i, Fin.sum_univ_one]
      congr 1
      simp
      omega
    · have hd1' : 1 ≤ d := by omega
      have hdk' : d < m + 1 := by omega
      have hcast : (⟨m + 1 - (d + 1), by omega⟩ : Fin (m + 1)) =
          (⟨m + 1 - (d + 1), by omega⟩ : Fin m).castSucc := by
        ext
        rfl
      have hsucc : (⟨m + 1 - (d + 1), by omega⟩ : Fin m).succ =
          ⟨m + 1 - d, by omega⟩ := by
        ext
        dsimp
        omega
      have hn : n = (n - 1) + 1 := by omega
      rw [hcast]
      conv_lhs => rw [hn, genFibPowMat_add_one_right hk (n - 1)]
      rw [mul_genFibOne_apply_castSucc (genFibPowMat (m + 1) hk (n - 1)) i _, hsucc]
      have hzero : (0 : Fin (m + 1)) = ⟨0, by omega⟩ := rfl
      rw [hzero, genFibPowMat_col_zero hk (n - 1) i, ih hd1' hdk' (n - 1) i]
      rw [Fin.sum_univ_castSucc, add_comm]
      congr 1
      · refine Finset.sum_congr rfl fun r _ ↦ ?_
        congr 1
        simp only [Fin.val_castSucc]
        omega
      · congr 1
        simp only [Fin.val_last]
        omega

/-- Bridge identity identifying the combinatorial matrix `genFibMatrix k n` with the $n$-th
group power of `genFibGL k hk` in `GL (Fin k) ℤ` for all $k \ge 2$ and $n \in \mathbb{Z}$. -/
theorem genFibMatrix_eq_zpow {k : ℕ} (hk : 2 ≤ k) (n : ℤ) :
    genFibMatrix k n =
      ((genFibGL k hk ^ n : GL (Fin k) ℤ) : Matrix (Fin k) (Fin k) ℤ) := by
  ext i j
  change genFibMatrix k n i j = genFibPowMat k hk n i j
  rw [genFibMatrix, Matrix.of_apply]
  split_ifs with hj
  · have hj0 : j = ⟨0, by omega⟩ := Fin.ext hj
    rw [hj0, genFibPowMat_col_zero hk n i]
  · have hcol := genFibPowMat_col_pos hk (k - (j : ℕ)) (by omega) (by omega) n i
    have hjeq : (⟨k - (k - (j : ℕ)), by omega⟩ : Fin k) = j := by
      ext
      dsimp
      omega
    have hkeq : ((k - (k - (j : ℕ)) : ℕ) : ℤ) = (j : ℤ) := by omega
    rw [hjeq, hkeq] at hcol
    exact hcol.symm

/-- Determinant of the elementary generalized Fibonacci matrix:
$\det(Q_k^1) = (-1)^{k - 1}$ for all $k \ge 2$. -/
theorem det_genFibOne {k : ℕ} (hk : 2 ≤ k) :
    (genFibOne k).det = (-1 : ℤ) ^ (k - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [Matrix.det_succ_column (genFibOne (m + 1)) (Fin.last m)]
  rw [Fin.sum_univ_succ, Fin.succAbove_zero]
  have hsub : (genFibOne (m + 1)).submatrix Fin.succ (Fin.last m).succAbove = 1 := by
    ext a b
    simp only [Matrix.submatrix_apply, Fin.succAbove_last, genFibOne_apply_succ,
      Fin.castSucc_inj, Matrix.one_apply]
  have hzero : ∑ x : Fin m,
      (-1 : ℤ) ^ ((x.succ : ℕ) + (Fin.last m : ℕ)) *
        genFibOne (m + 1) x.succ (Fin.last m) *
        ((genFibOne (m + 1)).submatrix x.succ.succAbove (Fin.last m).succAbove).det = 0 := by
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    have hne : x.castSucc ≠ Fin.last m := (Fin.castSucc_lt_last x).ne
    simp [genFibOne_apply_succ, hne]
  rw [hzero, add_zero, hsub, Matrix.det_one]
  simp

/-! ### Algebraic properties of $Q_k^n$ -/

/-- Zero-th generalized Fibonacci matrix: $Q_k^0 = I_k$ for $k \ge 2$. -/
theorem genFibMatrix_zero {k : ℕ} (hk : 2 ≤ k) : genFibMatrix k 0 = 1 := by
  rw [genFibMatrix_eq_zpow hk 0, zpow_zero, Units.val_one]

/-- First generalized Fibonacci matrix: $Q_k^1 = \mathrm{GFM}(k, 1)$ for $k \ge 2$. -/
theorem genFibMatrix_one {k : ℕ} (hk : 2 ≤ k) : genFibMatrix k 1 = genFibOne k := by
  rw [genFibMatrix_eq_zpow hk 1, zpow_one, coe_genFibGL]

/-- Minus-first generalized Fibonacci matrix: $Q_k^{-1} = \mathrm{GFM}(k, -1)$ for $k \ge 2$. -/
theorem genFibMatrix_neg_one {k : ℕ} (hk : 2 ≤ k) :
    genFibMatrix k (-1) = genFibNegOne k := by
  rw [genFibMatrix_eq_zpow hk (-1), zpow_neg_one, coe_genFibGL_inv]

/-- Natural-number powers of $Q_k^1$: $(Q_k^1)^m = Q_k^m$ for $k \ge 2$ and $m \in \mathbb{N}$. -/
theorem genFibOne_pow_eq {k : ℕ} (hk : 2 ≤ k) (m : ℕ) :
    (genFibOne k) ^ m = genFibMatrix k m := by
  rw [genFibMatrix_eq_zpow hk m, zpow_natCast, Units.val_pow_eq_pow_val, coe_genFibGL]

/-- Natural-number powers of $Q_k^{-1}$: $(Q_k^{-1})^m = Q_k^{-m}$ for $k \ge 2$ and
$m \in \mathbb{N}$. -/
theorem genFibNegOne_pow_eq {k : ℕ} (hk : 2 ≤ k) (m : ℕ) :
    (genFibNegOne k) ^ m = genFibMatrix k (-m) := by
  rw [genFibMatrix_eq_zpow hk (-m), zpow_neg, ← inv_zpow, zpow_natCast,
    Units.val_pow_eq_pow_val, coe_genFibGL_inv]

/-- Integer powers of `genFibGL k hk` coerce to `genFibMatrix k n`. -/
theorem coe_genFibGL_zpow {k : ℕ} (hk : 2 ≤ k) (n : ℤ) :
    ((genFibGL k hk ^ n : GL (Fin k) ℤ) : Matrix (Fin k) (Fin k) ℤ) = genFibMatrix k n :=
  (genFibMatrix_eq_zpow hk n).symm

/-- Integer powers of `(genFibGL k hk)⁻¹` coerce to `genFibMatrix k (-n)`. -/
theorem coe_genFibGL_inv_zpow {k : ℕ} (hk : 2 ≤ k) (n : ℤ) :
    (((genFibGL k hk)⁻¹ ^ n : GL (Fin k) ℤ) : Matrix (Fin k) (Fin k) ℤ) =
      genFibMatrix k (-n) := by
  rw [inv_zpow, ← zpow_neg, genFibMatrix_eq_zpow hk (-n)]

/-- Multiplicative law $Q_k^n Q_k^l = Q_k^{n+l}$ for all $k \ge 2$ and $n, l \in \mathbb{Z}$. -/
theorem genFibMatrix_mul {k : ℕ} (hk : 2 ≤ k) (n l : ℤ) :
    genFibMatrix k n * genFibMatrix k l = genFibMatrix k (n + l) := by
  rw [genFibMatrix_eq_zpow hk n, genFibMatrix_eq_zpow hk l, genFibMatrix_eq_zpow hk (n + l),
    ← Units.val_mul, ← zpow_add]

/-- Commutativity $Q_k^n Q_k^l = Q_k^l Q_k^n$ for all $k \ge 2$ and $n, l \in \mathbb{Z}$. -/
theorem commute_genFibMatrix {k : ℕ} (hk : 2 ≤ k) (n l : ℤ) :
    Commute (genFibMatrix k n) (genFibMatrix k l) := by
  rw [Commute, SemiconjBy, genFibMatrix_mul hk n l, genFibMatrix_mul hk l n, add_comm]

/-- Right inverse relation $Q_k^n Q_k^{-n} = I_k$ for all $k \ge 2$ and $n \in \mathbb{Z}$. -/
theorem genFibMatrix_mul_neg {k : ℕ} (hk : 2 ≤ k) (n : ℤ) :
    genFibMatrix k n * genFibMatrix k (-n) = 1 := by
  rw [genFibMatrix_mul hk n (-n), add_neg_cancel, genFibMatrix_zero hk]

/-- Left inverse relation $Q_k^{-n} Q_k^n = I_k$ for all $k \ge 2$ and $n \in \mathbb{Z}$. -/
theorem genFibMatrix_neg_mul {k : ℕ} (hk : 2 ≤ k) (n : ℤ) :
    genFibMatrix k (-n) * genFibMatrix k n = 1 := by
  rw [genFibMatrix_mul hk (-n) n, neg_add_cancel, genFibMatrix_zero hk]

private theorem genFibGL_det_eq {k : ℕ} (hk : 2 ≤ k) :
    (genFibGL k hk).det = (-1 : ℤˣ) ^ (k - 1) := by
  ext
  simp [det_genFibOne hk]

/-- Determinant formula $\det(Q_k^n) = ((-1)^{k - 1})^n$ in $\mathbb{Z}$ via `ℤˣ` powers,
for all $k \ge 2$ and $n \in \mathbb{Z}$. -/
theorem det_genFibMatrix {k : ℕ} (hk : 2 ≤ k) (n : ℤ) :
    (genFibMatrix k n).det = ((((-1 : ℤˣ) ^ (k - 1)) ^ n : ℤˣ) : ℤ) := by
  rw [genFibMatrix_eq_zpow hk n]
  change (((genFibGL k hk ^ n).det : ℤˣ) : ℤ) = _
  rw [map_zpow, genFibGL_det_eq hk]

/-- Determinant formula $\det(Q_k^n) = (-1)^{(k - 1)n}$ in $\mathbb{Z}$ via `ℤˣ` powers,
for all $k \ge 2$ and $n \in \mathbb{Z}$. -/
theorem det_genFibMatrix_eq_neg_one_zpow {k : ℕ} (hk : 2 ≤ k) (n : ℤ) :
    (genFibMatrix k n).det = (((-1 : ℤˣ) ^ ((k - 1 : ℤ) * n) : ℤˣ) : ℤ) := by
  rw [det_genFibMatrix hk n, ← zpow_natCast, ← zpow_mul]
  have hk1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
  rw [hk1]

/-- Determinant formula $\det(Q_k^n) = \mathrm{negOnePow}((k - 1)n)$ for all $k \ge 2$ and
$n \in \mathbb{Z}$. -/
theorem det_genFibMatrix_eq_negOnePow {k : ℕ} (hk : 2 ≤ k) (n : ℤ) :
    (genFibMatrix k n).det = (((k - 1 : ℤ) * n).negOnePow : ℤ) := by
  rw [det_genFibMatrix_eq_neg_one_zpow hk n, Int.negOnePow_def]

/-- Determinant formula $\det(Q_k^n) = ((-1)^{k - 1})^{|n|}$ in $\mathbb{Z}$ for all $k \ge 2$
and $n \in \mathbb{Z}$. -/
theorem det_genFibMatrix_natAbs {k : ℕ} (hk : 2 ≤ k) (n : ℤ) :
    (genFibMatrix k n).det = ((-1 : ℤ) ^ (k - 1)) ^ n.natAbs := by
  have hcoe := Int.coe_negOnePow ℤ ((k - 1 : ℤ) * n)
  simp only [Int.cast_id] at hcoe
  rw [det_genFibMatrix_eq_negOnePow hk n, hcoe, ← pow_mul, Int.natAbs_mul]
  have habs : ((k : ℤ) - 1).natAbs = k - 1 := by omega
  rw [habs, pow_mul]

/-- Determinant formula for nonnegative indices $\det(Q_k^m) = ((-1)^{k - 1})^m$. -/
theorem det_genFibMatrix_natCast {k : ℕ} (hk : 2 ≤ k) (m : ℕ) :
    (genFibMatrix k m).det = ((-1 : ℤ) ^ (k - 1)) ^ m := by
  simpa using det_genFibMatrix_natAbs hk m

/-- Determinant formula for nonpositive indices $\det(Q_k^{-m}) = ((-1)^{k - 1})^m$. -/
theorem det_genFibMatrix_neg_natCast {k : ℕ} (hk : 2 ≤ k) (m : ℕ) :
    (genFibMatrix k (-m)).det = ((-1 : ℤ) ^ (k - 1)) ^ m := by
  simpa using det_genFibMatrix_natAbs hk (-m)

/-- Determinant formula cast into any division ring $K$:
$\det(Q_k^n) = ((-1)^{k - 1})^n = (-1)^{(k - 1)n}$. -/
theorem det_genFibMatrix_cast {K : Type*} [DivisionRing K] {k : ℕ} (hk : 2 ≤ k) (n : ℤ) :
    (((genFibMatrix k n).det : ℤ) : K) = ((-1 : K) ^ (k - 1)) ^ n := by
  rw [det_genFibMatrix_natAbs hk n]
  push_cast
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · simp
  · simp only [Int.natAbs_neg, Int.natAbs_natCast, zpow_neg, zpow_natCast]
    rw [← pow_mul, ← inv_pow, inv_neg, inv_one, pow_mul]

/-! ### Benchmark sanity checks for $k = 2$ and $k = 3$ -/

/-- Benchmark evaluation of $f_{2, n}$ at $n = 0, 1, 2, 3$ (standard Fibonacci numbers). -/
theorem genFib_two_benchmark :
    genFib 2 0 = 0 ∧ genFib 2 1 = 1 ∧ genFib 2 2 = 1 ∧ genFib 2 3 = 2 := by
  have h0 : genFib 2 0 = 0 := genFib_init_lt (k := 2) (by omega) (r := 0) (by omega)
  have h1 : genFib 2 1 = 1 := genFib_init_pred (k := 2) (by omega)
  have h2 : genFib 2 2 = 1 := by
    have hrec := genFib_add (k := 2) (by omega) 0
    simp only [Nat.cast_ofNat, add_zero, Fin.sum_univ_two, Fin.val_zero, CharP.cast_eq_zero,
      Fin.val_one, Nat.cast_one, zero_add] at hrec
    omega
  have h3 : genFib 2 3 = 2 := by
    have hrec := genFib_add (k := 2) (by omega) 1
    simp only [Nat.cast_ofNat, Fin.sum_univ_two, Fin.val_zero, CharP.cast_eq_zero, add_zero,
      Fin.val_one, Nat.cast_one] at hrec
    have h21 : (2 + 1 : ℤ) = 3 := rfl
    have h11 : (1 + 1 : ℤ) = 2 := rfl
    rw [h21, h11] at hrec
    omega
  exact ⟨h0, h1, h2, h3⟩

/-- Benchmark evaluation of $f_{3, n}$ at $n = 0, 1, 2, 3, 4$ (Tribonacci numbers). -/
theorem genFib_three_benchmark :
    genFib 3 0 = 0 ∧ genFib 3 1 = 0 ∧ genFib 3 2 = 1 ∧ genFib 3 3 = 1 ∧ genFib 3 4 = 2 := by
  have h0 : genFib 3 0 = 0 := genFib_init_lt (k := 3) (by omega) (r := 0) (by omega)
  have h1 : genFib 3 1 = 0 := genFib_init_lt (k := 3) (by omega) (r := 1) (by omega)
  have h2 : genFib 3 2 = 1 := genFib_init_pred (k := 3) (by omega)
  have h3 : genFib 3 3 = 1 := by
    have hrec := genFib_add (k := 3) (by omega) 0
    simp only [Nat.cast_ofNat, add_zero, Fin.sum_univ_three, Fin.val_zero, CharP.cast_eq_zero,
      Fin.val_one, Nat.cast_one, zero_add, Fin.val_two] at hrec
    omega
  have h4 : genFib 3 4 = 2 := by
    have hrec := genFib_add (k := 3) (by omega) 1
    simp only [Nat.cast_ofNat, Fin.sum_univ_three, Fin.val_zero, CharP.cast_eq_zero, add_zero,
      Fin.val_one, Nat.cast_one, Fin.val_two] at hrec
    have h31 : (3 + 1 : ℤ) = 4 := rfl
    have h11 : (1 + 1 : ℤ) = 2 := rfl
    have h12 : (1 + 2 : ℤ) = 3 := rfl
    rw [h31, h11, h12] at hrec
    omega
  exact ⟨h0, h1, h2, h3, h4⟩

end Papers.arxiv_2202_08156
