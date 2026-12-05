module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saad Kriouile, Mohamad Assaad, "Minimizing
   the Age of Incorrect Information for Unknown Markovian Source", arXiv:2210.09681 (v1),
   https://arxiv.org/abs/2210.09681. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.LinearAlgebra.Matrix.ToLin

import PaperLib.LinearAlgebra.Matrix.CompanionMatrix
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Fin.Rev
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lumped Markov Transition Matrix, Reduced Companion Matrix, and Geometric Decay

This module formalizes the finite-state lumped Markov chain reduction, companion-matrix
characteristic polynomial, spectral radius bound $\gamma < 1$, geometric convergence of matrix
powers, and unit-circle boundary sharpness at $\rho = 1$ for `arXiv:2210.09681v1`:

1. **Lumped transition matrix and affine companion reduction**:
   - `lumpedFullMatrix` defines the $(n + 1) \times (n + 1)$ column-stochastic transition matrix
     obtained by lumping all states $\ge n$ into state $n$ under a threshold policy with success
     probability $\rho$, with nonnegative entries for $0 \le \rho \le 1$
     (`lumpedFullMatrix_nonneg`) and unit column sums (`lumpedFullMatrix_col_sum`,
     `transpose_lumpedFullMatrix_row_sum`, `sum_lumpedFullMatrix_mulVec`).
   - `lumpedCompanionMatrix` and `lumpedDriftVec` define the $n \times n$ reduced companion
     matrix $Q$ and drift vector $v = (\rho, 0, \dots, 0)^\top$ obtained by eliminating the
     last coordinate via $\sum_{i=0}^n u_i = 1$ (`lumpedFullMatrix_step_eq`).
   - `stationaryPrefixVec` defines the stationary prefix $u^*_i = \rho / (n \rho + 1)$, proving
     the fixed-point equation `lumpedCompanionMatrix_mulVec_stationaryPrefixVec` and exact power
     evolution of the error vector (`lumpedFullMatrix_pow_mulVec_sub_stationary`).
2. **Characteristic polynomial and strict spectral radius bound**:
   - `charpoly_lumpedCompanionMatrix` establishes
     $\chi_Q(X) = X^n + \rho \sum_{i=0}^{n-1} X^i$.
   - `lumpedCompanionMatrix_eigenvalue_norm_lt_one` (with eigenvalue, spectrum, and real-root
     corollaries `lumpedCompanionMatrix_hasEigenvalue_norm_lt_one`,
     `lumpedCompanionMatrix_mem_spectrum_norm_lt_one`, and
     `lumpedCompanionMatrix_real_root_abs_lt_one`) proves that for $n \ge 1$ and $0 < \rho < 1$,
     every complex eigenvalue $\mu$ of $Q$ satisfies $\|\mu\| < 1$.
3. **Geometric decay of matrix powers and boundary sharpness**:
   - `exists_pow_lumpedCompanionMatrix_le` proves entrywise geometric decay
     $|(Q^t)_{i, j}| \le C \gamma^t$ with $C > 0$ and $0 \le \gamma < 1$, yielding geometric
     convergence of the lumped Markov chain (`exists_lumpedFullMatrix_pow_sub_stationary_le`).
   - `lumpedCompanionMatrix_rho_one_root_of_unity` and
     `lumpedCompanionMatrix_one_one_neg_one_root` witness unit-modulus eigenvalues at $\rho = 1$.

## Main declarations

- `lumpedFullMatrix`, `lumpedFullMatrix_nonneg`, `lumpedFullMatrix_col_sum`,
  `transpose_lumpedFullMatrix_row_sum`, `sum_lumpedFullMatrix_mulVec`
- `lumpedCompanionMatrix`, `lumpedDriftVec`, `lumpedFullMatrix_step_eq`,
  `stationaryPrefixVec`, `lumpedCompanionMatrix_mulVec_stationaryPrefixVec`,
  `lumpedCompanionMatrix_sub_stationary_step`, `lumpedFullMatrix_pow_mulVec_sub_stationary`
- `charpoly_lumpedCompanionMatrix`, `charpoly_map_lumpedCompanionMatrix`,
  `isRoot_charpoly_map_iff`, `lumpedCompanionMatrix_eigenvalue_norm_lt_one`,
  `lumpedCompanionMatrix_hasEigenvalue_norm_lt_one`,
  `lumpedCompanionMatrix_mem_spectrum_norm_lt_one`,
  `lumpedCompanionMatrix_real_root_abs_lt_one`
- `exists_pow_lumpedCompanionMatrix_le`, `exists_lumpedFullMatrix_pow_sub_stationary_le`,
  `lumpedCompanionMatrix_rho_one_root_of_unity`, `lumpedCompanionMatrix_one_one_neg_one_root`

## Source correspondence

- `age_belief.tex`:
  - Section 5, Equation (29): `lumpedFullMatrix`
  - Section 5, Equation (30): `lumpedCompanionMatrix`, `lumpedDriftVec`,
    `lumpedFullMatrix_step_eq`, `stationaryPrefixVec`,
    `lumpedCompanionMatrix_mulVec_stationaryPrefixVec`
  - Section 5, Proposition 9 and Appendix M: `charpoly_lumpedCompanionMatrix`,
    `lumpedCompanionMatrix_eigenvalue_norm_lt_one`, `exists_pow_lumpedCompanionMatrix_le`,
    `exists_lumpedFullMatrix_pow_sub_stationary_le`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_09681

open Matrix Polynomial

noncomputable section

section LumpedSystem

/-- The $(n + 1) \times (n + 1)$ column-stochastic transition matrix of the lumped discrete-time
Markov chain obtained by aggregating all states $\ge n$ into state $n$ under transmission success
probability $\rho$. -/
def lumpedFullMatrix (n : ℕ) (ρ : ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j ↦
    (if i.1 = 0 ∧ j.1 = n then ρ else 0) +
    (if i.1 = j.1 + 1 then 1 else 0) +
    (if i.1 = n ∧ j.1 = n then 1 - ρ else 0)

/-- Definitional unfolding of `lumpedFullMatrix`. -/
lemma lumpedFullMatrix_def (n : ℕ) (ρ : ℝ) :
    lumpedFullMatrix n ρ =
      Matrix.of fun i j ↦
        (if i.1 = 0 ∧ j.1 = n then ρ else 0) +
        (if i.1 = j.1 + 1 then 1 else 0) +
        (if i.1 = n ∧ j.1 = n then 1 - ρ else 0) :=
  rfl

/-- Entrywise evaluation of `lumpedFullMatrix`. -/
@[simp, grind =]
lemma lumpedFullMatrix_apply (n : ℕ) (ρ : ℝ) (i j : Fin (n + 1)) :
    lumpedFullMatrix n ρ i j =
      (if i.1 = 0 ∧ j.1 = n then ρ else 0) +
      (if i.1 = j.1 + 1 then 1 else 0) +
      (if i.1 = n ∧ j.1 = n then 1 - ρ else 0) :=
  rfl

/-- For `n = 0`, `lumpedFullMatrix 0 ρ` is the $1 \times 1$ identity matrix `![![1]]`. -/
@[simp]
theorem lumpedFullMatrix_zero (ρ : ℝ) :
    lumpedFullMatrix 0 ρ = ![![1]] := by
  ext i j
  fin_cases i
  fin_cases j
  simp [lumpedFullMatrix_apply]

/-- For `1 ≤ n`, row `0` of `lumpedFullMatrix n ρ` has `ρ` at column `n` and `0` elsewhere. -/
theorem lumpedFullMatrix_row_zero {n : ℕ} (hn : 1 ≤ n) (ρ : ℝ) (j : Fin (n + 1)) :
    lumpedFullMatrix n ρ 0 j = if j.1 = n then ρ else 0 := by
  rw [lumpedFullMatrix_apply, Fin.val_zero]
  have h0n : (0 : ℕ) ≠ n := by omega
  simp [h0n]

/-- For `i : Fin n` with `i.1 + 1 < n`, row `i.succ` of `lumpedFullMatrix n ρ` has `1` at
column `i.castSucc` and `0` elsewhere. -/
theorem lumpedFullMatrix_row_succ {n : ℕ} (i : Fin n) (hi : i.1 + 1 < n) (ρ : ℝ)
    (j : Fin (n + 1)) :
    lumpedFullMatrix n ρ i.succ j = if j = i.castSucc then 1 else 0 := by
  rw [lumpedFullMatrix_apply, Fin.val_succ]
  have hnen : i.1 + 1 ≠ n := hi.ne
  have heq : (i.1 = j.1) ↔ (j = i.castSucc) := by
    simp only [Fin.ext_iff, Fin.val_castSucc]
    exact eq_comm
  simp [hnen, heq]

/-- For `1 ≤ n`, row `n` of `lumpedFullMatrix n ρ` has `1` at column `n - 1`, `1 - ρ` at
column `n`, and `0` elsewhere. -/
theorem lumpedFullMatrix_row_last {n : ℕ} (hn : 1 ≤ n) (ρ : ℝ) (j : Fin (n + 1)) :
    lumpedFullMatrix n ρ (Fin.last n) j =
      (if j.1 + 1 = n then 1 else 0) + (if j = Fin.last n then 1 - ρ else 0) := by
  rw [lumpedFullMatrix_apply, Fin.val_last]
  have hn0 : n ≠ 0 := by omega
  have h1 : (n = j.1 + 1) ↔ (j.1 + 1 = n) := eq_comm
  have heq : (j.1 = n) ↔ (j = Fin.last n) := by
    simp [Fin.ext_iff]
  simp [hn0, h1, heq]

/-- Every entry of `lumpedFullMatrix n ρ` is nonnegative when `0 ≤ ρ` and `ρ ≤ 1`. -/
theorem lumpedFullMatrix_nonneg {n : ℕ} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (i j : Fin (n + 1)) :
    0 ≤ lumpedFullMatrix n ρ i j := by
  rw [lumpedFullMatrix_apply]
  have h1 : 0 ≤ if i.1 = 0 ∧ j.1 = n then ρ else 0 := by
    split_ifs <;> linarith
  have h2 : 0 ≤ if i.1 = j.1 + 1 then (1 : ℝ) else 0 := by
    split_ifs <;> norm_num
  have h3 : 0 ≤ if i.1 = n ∧ j.1 = n then 1 - ρ else 0 := by
    split_ifs <;> linarith
  linarith

/-- Every column of `lumpedFullMatrix n ρ` sums to `1`. -/
theorem lumpedFullMatrix_col_sum (n : ℕ) (ρ : ℝ) (j : Fin (n + 1)) :
    ∑ i : Fin (n + 1), lumpedFullMatrix n ρ i j = 1 := by
  simp only [lumpedFullMatrix_apply, Finset.sum_add_distrib]
  have h1 : ∑ i : Fin (n + 1), (if i.1 = 0 ∧ j.1 = n then ρ else 0) =
      if j.1 = n then ρ else 0 := by
    rw [Finset.sum_eq_single (0 : Fin (n + 1))]
    · simp
    · intro i _ hi
      have hi0 : i.1 ≠ 0 := Fin.val_ne_of_ne hi
      simp [hi0]
    · intro hmem
      exact absurd (Finset.mem_univ (0 : Fin (n + 1))) hmem
  have h2 : ∑ i : Fin (n + 1), (if i.1 = j.1 + 1 then (1 : ℝ) else 0) =
      if j.1 = n then 0 else 1 := by
    by_cases hjn : j.1 = n
    · rw [ite_eq_left hjn]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hi : i.1 ≠ j.1 + 1 := by omega
      rw [ite_eq_right hi]
    · rw [ite_eq_right hjn]
      let k : Fin (n + 1) := ⟨j.1 + 1, by omega⟩
      rw [Finset.sum_eq_single k]
      · simp [k]
      · intro i _ hik
        have hi : i.1 ≠ j.1 + 1 := fun h ↦ hik (Fin.ext h)
        rw [ite_eq_right hi]
      · intro hmem
        exact absurd (Finset.mem_univ k) hmem
  have h3 : ∑ i : Fin (n + 1), (if i.1 = n ∧ j.1 = n then 1 - ρ else 0) =
      if j.1 = n then 1 - ρ else 0 := by
    rw [Finset.sum_eq_single (Fin.last n)]
    · simp
    · intro i _ hi
      have hin : i.1 ≠ n := Fin.val_ne_of_ne hi
      simp [hin]
    · intro hmem
      exact absurd (Finset.mem_univ (Fin.last n)) hmem
  rw [h1, h2, h3]
  split_ifs <;> ring

/-- Every row of `(lumpedFullMatrix n ρ)ᵀ` sums to `1`. -/
theorem transpose_lumpedFullMatrix_row_sum (n : ℕ) (ρ : ℝ) (i : Fin (n + 1)) :
    ∑ j : Fin (n + 1), (lumpedFullMatrix n ρ)ᵀ i j = 1 := by
  simpa only [Matrix.transpose_apply] using lumpedFullMatrix_col_sum n ρ i

/-- Multiplication by `lumpedFullMatrix n ρ` preserves the total coordinate sum of any vector. -/
theorem sum_lumpedFullMatrix_mulVec (n : ℕ) (ρ : ℝ) (u : Fin (n + 1) → ℝ) :
    ∑ i : Fin (n + 1), (lumpedFullMatrix n ρ *ᵥ u) i = ∑ j : Fin (n + 1), u j := by
  simp_rw [Matrix.mulVec, dotProduct]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_mul, lumpedFullMatrix_col_sum, one_mul]

/-- The $n \times n$ reduced companion matrix obtained by eliminating the lumped tail state via
unit total probability mass: its top row has entries $-\rho$, its subdiagonal has entries $1$, and
all remaining entries are $0$. -/
def lumpedCompanionMatrix (n : ℕ) (ρ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if i.1 = 0 then -ρ else if i.1 = j.1 + 1 then 1 else 0

/-- Definitional unfolding of `lumpedCompanionMatrix`. -/
lemma lumpedCompanionMatrix_def (n : ℕ) (ρ : ℝ) :
    lumpedCompanionMatrix n ρ =
      Matrix.of fun i j ↦ if i.1 = 0 then -ρ else if i.1 = j.1 + 1 then 1 else 0 :=
  rfl

/-- Entrywise evaluation of `lumpedCompanionMatrix`. -/
@[simp, grind =]
lemma lumpedCompanionMatrix_apply (n : ℕ) (ρ : ℝ) (i j : Fin n) :
    lumpedCompanionMatrix n ρ i j =
      if i.1 = 0 then -ρ else if i.1 = j.1 + 1 then 1 else 0 :=
  rfl

/-- The $n$-dimensional drift vector $(\rho, 0, \dots, 0)^\top$ in the affine evolution of the
first $n$ state probabilities. -/
def lumpedDriftVec (n : ℕ) (ρ : ℝ) : Fin n → ℝ :=
  fun i ↦ if i.1 = 0 then ρ else 0

/-- Definitional unfolding of `lumpedDriftVec`. -/
lemma lumpedDriftVec_def (n : ℕ) (ρ : ℝ) :
    lumpedDriftVec n ρ = fun i ↦ if i.1 = 0 then ρ else 0 :=
  rfl

/-- Entrywise evaluation of `lumpedDriftVec`. -/
@[simp, grind =]
lemma lumpedDriftVec_apply (n : ℕ) (ρ : ℝ) (i : Fin n) :
    lumpedDriftVec n ρ i = if i.1 = 0 then ρ else 0 :=
  rfl

/-- Exact affine reduction of the $(n + 1)$-state lumped transition step onto the first $n$
coordinates when the state vector `u` has total sum `1`. -/
theorem lumpedFullMatrix_step_eq (n : ℕ) (ρ : ℝ) {u : Fin (n + 1) → ℝ}
    (hu : ∑ i : Fin (n + 1), u i = 1) :
    (lumpedFullMatrix n ρ *ᵥ u) ∘ Fin.castSucc =
      lumpedCompanionMatrix n ρ *ᵥ (u ∘ Fin.castSucc) + lumpedDriftVec n ρ := by
  ext i
  simp only [Function.comp_apply, Pi.add_apply]
  rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
  dsimp only [Function.comp_apply]
  have hlast : u (Fin.last n) = 1 - ∑ j : Fin n, u j.castSucc := by
    rw [Fin.sum_univ_castSucc] at hu
    linarith
  by_cases hi : i.1 = 0
  · rw [lumpedDriftVec_apply, ite_eq_left hi]
    simp_rw [lumpedCompanionMatrix_apply, ite_eq_left hi]
    rw [Fin.sum_univ_castSucc]
    have hzero : ∑ j : Fin n, lumpedFullMatrix n ρ i.castSucc j.castSucc * u j.castSucc = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [lumpedFullMatrix_apply, Fin.val_castSucc, Fin.val_castSucc, hi]
      have hjn : j.1 ≠ n := j.2.ne
      have h0n : (0 : ℕ) ≠ n := by omega
      simp [hjn, h0n]
    have htail : lumpedFullMatrix n ρ i.castSucc (Fin.last n) = ρ := by
      rw [lumpedFullMatrix_apply, Fin.val_castSucc, Fin.val_last, hi]
      have h0n : (0 : ℕ) ≠ n := by omega
      simp [h0n]
    rw [hzero, zero_add, htail, hlast, ← Finset.mul_sum]
    ring
  · rw [lumpedDriftVec_apply, ite_eq_right hi]
    simp_rw [lumpedCompanionMatrix_apply, ite_eq_right hi]
    let k : Fin n := ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩
    have hlhs : ∑ j : Fin (n + 1), lumpedFullMatrix n ρ i.castSucc j * u j = u k.castSucc := by
      rw [Finset.sum_eq_single k.castSucc]
      · rw [lumpedFullMatrix_apply, Fin.val_castSucc, Fin.val_castSucc]
        have hik : i.1 = k.1 + 1 := by simp [k]; omega
        have hkn : k.1 + 1 ≠ n := by omega
        simp [hik, hkn]
      · intro j _ hj
        rw [lumpedFullMatrix_apply, Fin.val_castSucc]
        have hin : i.1 ≠ n := i.2.ne
        have hik : i.1 ≠ j.1 + 1 := by
          intro h
          apply hj
          ext
          simp [k]
          omega
        simp [hi, hin, hik]
      · intro hmem
        exact absurd (Finset.mem_univ k.castSucc) hmem
    have hrhs : ∑ j : Fin n, (if i.1 = j.1 + 1 then (1 : ℝ) else 0) * u j.castSucc =
        u k.castSucc := by
      rw [Finset.sum_eq_single k]
      · have hik : i.1 = k.1 + 1 := by simp [k]; omega
        simp [hik]
      · intro j _ hj
        have hik : i.1 ≠ j.1 + 1 := by
          intro h
          apply hj
          ext
          simp [k]
          omega
        simp [hik]
      · intro hmem
        exact absurd (Finset.mem_univ k) hmem
    rw [hlhs, hrhs, add_zero]

/-- The stationary prefix probability vector $u^*_i = \rho / (n \rho + 1)$ for $i < n$. -/
def stationaryPrefixVec (n : ℕ) (ρ : ℝ) : Fin n → ℝ :=
  fun _ ↦ ρ / ((n : ℝ) * ρ + 1)

/-- Definitional unfolding of `stationaryPrefixVec`. -/
lemma stationaryPrefixVec_def (n : ℕ) (ρ : ℝ) :
    stationaryPrefixVec n ρ = fun _ ↦ ρ / ((n : ℝ) * ρ + 1) :=
  rfl

/-- Entrywise evaluation of `stationaryPrefixVec`. -/
@[simp, grind =]
lemma stationaryPrefixVec_apply (n : ℕ) (ρ : ℝ) (i : Fin n) :
    stationaryPrefixVec n ρ i = ρ / ((n : ℝ) * ρ + 1) :=
  rfl

/-- The stationary prefix vector `stationaryPrefixVec n ρ` is a fixed point of the affine
companion dynamics `x ↦ lumpedCompanionMatrix n ρ *ᵥ x + lumpedDriftVec n ρ` whenever
`(n : ℝ) * ρ + 1 ≠ 0`. -/
theorem lumpedCompanionMatrix_mulVec_stationaryPrefixVec (n : ℕ) (ρ : ℝ)
    (h : (n : ℝ) * ρ + 1 ≠ 0) :
    lumpedCompanionMatrix n ρ *ᵥ stationaryPrefixVec n ρ + lumpedDriftVec n ρ =
      stationaryPrefixVec n ρ := by
  ext i
  rw [Pi.add_apply, Matrix.mulVec, dotProduct, stationaryPrefixVec_apply]
  by_cases hi : i.1 = 0
  · rw [lumpedDriftVec_apply, ite_eq_left hi]
    simp_rw [lumpedCompanionMatrix_apply, ite_eq_left hi, stationaryPrefixVec_apply]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  · rw [lumpedDriftVec_apply, ite_eq_right hi, add_zero]
    simp_rw [lumpedCompanionMatrix_apply, ite_eq_right hi, stationaryPrefixVec_apply]
    let k : Fin n := ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩
    rw [Finset.sum_eq_single k]
    · have hik : i.1 = k.1 + 1 := by simp [k]; omega
      simp [hik]
    · intro j _ hj
      have hik : i.1 ≠ j.1 + 1 := by
        intro hjk
        apply hj
        ext
        simp [k]
        omega
      simp [hik]
    · intro hmem
      exact absurd (Finset.mem_univ k) hmem

/-- Subtracting `stationaryPrefixVec n ρ` cancels the affine drift `lumpedDriftVec n ρ`. -/
theorem lumpedCompanionMatrix_sub_stationary_step (n : ℕ) (ρ : ℝ)
    (h : (n : ℝ) * ρ + 1 ≠ 0) (w : Fin n → ℝ) :
    (lumpedCompanionMatrix n ρ *ᵥ w + lumpedDriftVec n ρ) - stationaryPrefixVec n ρ =
      lumpedCompanionMatrix n ρ *ᵥ (w - stationaryPrefixVec n ρ) := by
  have hfix := lumpedCompanionMatrix_mulVec_stationaryPrefixVec n ρ h
  calc
    (lumpedCompanionMatrix n ρ *ᵥ w + lumpedDriftVec n ρ) - stationaryPrefixVec n ρ
        = (lumpedCompanionMatrix n ρ *ᵥ w + lumpedDriftVec n ρ) -
            (lumpedCompanionMatrix n ρ *ᵥ stationaryPrefixVec n ρ + lumpedDriftVec n ρ) := by
          rw [hfix]
    _ = lumpedCompanionMatrix n ρ *ᵥ w -
          lumpedCompanionMatrix n ρ *ᵥ stationaryPrefixVec n ρ := by
          abel
    _ = lumpedCompanionMatrix n ρ *ᵥ (w - stationaryPrefixVec n ρ) := by
          rw [Matrix.mulVec_sub]

/-- For any initial distribution `u` summing to `1`, the prefix error relative to
`stationaryPrefixVec n ρ` after `t` transitions of `lumpedFullMatrix n ρ` evolves by
multiplication by `(lumpedCompanionMatrix n ρ) ^ t`. -/
theorem lumpedFullMatrix_pow_mulVec_sub_stationary (n : ℕ) (ρ : ℝ)
    (h : (n : ℝ) * ρ + 1 ≠ 0) (u : Fin (n + 1) → ℝ) (hu : ∑ i : Fin (n + 1), u i = 1)
    (t : ℕ) :
    ((lumpedFullMatrix n ρ ^ t) *ᵥ u) ∘ Fin.castSucc - stationaryPrefixVec n ρ =
      (lumpedCompanionMatrix n ρ ^ t) *ᵥ (u ∘ Fin.castSucc - stationaryPrefixVec n ρ) := by
  induction t with
  | zero =>
    simp
  | succ t ih =>
    have hsum : ∑ i : Fin (n + 1), ((lumpedFullMatrix n ρ ^ t) *ᵥ u) i = 1 := by
      clear ih
      induction t with
      | zero => simpa using hu
      | succ k ihk =>
        rw [pow_succ', ← Matrix.mulVec_mulVec, sum_lumpedFullMatrix_mulVec, ihk]
    rw [pow_succ', ← Matrix.mulVec_mulVec, lumpedFullMatrix_step_eq n ρ hsum,
      lumpedCompanionMatrix_sub_stationary_step n ρ h, ih, Matrix.mulVec_mulVec, ← pow_succ']

end LumpedSystem

section Spectrum

private lemma transpose_reindex_rev_lumpedCompanionMatrix (n : ℕ) (ρ : ℝ) :
    (lumpedCompanionMatrix n ρ)ᵀ.reindex Fin.revPerm Fin.revPerm =
      PaperLib.Matrix.companion n
        (Polynomial.X ^ n + Polynomial.C ρ * ∑ i ∈ Finset.range n, Polynomial.X ^ i) := by
  ext i j
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.transpose_apply,
    lumpedCompanionMatrix_apply, PaperLib.Matrix.companion_apply, Fin.revPerm_symm,
    Fin.revPerm_apply, Fin.revPerm_apply, Fin.val_rev, Fin.val_rev]
  by_cases hj : j.1 + 1 < n
  · rw [ite_eq_left hj]
    have hjn0 : n - (j.1 + 1) ≠ 0 := by omega
    rw [ite_eq_right hjn0]
    have hij : (n - (j.1 + 1) = n - (i.1 + 1) + 1) ↔ (i.1 = j.1 + 1) := by omega
    simp [hij]
  · rw [ite_eq_right hj]
    have hj0 : n - (j.1 + 1) = 0 := by omega
    rw [ite_eq_left hj0]
    have hcoeff :
        (Polynomial.X ^ n + Polynomial.C ρ * ∑ k ∈ Finset.range n, Polynomial.X ^ k).coeff i.1 =
          ρ := by
      rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, ite_eq_right i.2.ne, zero_add,
        Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
      simp_rw [Polynomial.coeff_X_pow]
      rw [Finset.sum_eq_single i.1]
      · simp
      · intro k _ hki
        exact ite_eq_right hki.symm
      · intro hmem
        exact absurd (Finset.mem_range.mpr i.2) hmem
    rw [hcoeff]

/-- The characteristic polynomial of `lumpedCompanionMatrix n ρ` equals
$X^n + \rho \sum_{i=0}^{n-1} X^i$. -/
theorem charpoly_lumpedCompanionMatrix (n : ℕ) (ρ : ℝ) :
    (lumpedCompanionMatrix n ρ).charpoly =
      Polynomial.X ^ n + Polynomial.C ρ * ∑ i ∈ Finset.range n, Polynomial.X ^ i := by
  let p : ℝ[X] := Polynomial.X ^ n + Polynomial.C ρ * ∑ i ∈ Finset.range n, Polynomial.X ^ i
  rw [← Matrix.charpoly_transpose, ← Matrix.charpoly_reindex Fin.revPerm,
    transpose_reindex_rev_lumpedCompanionMatrix, PaperLib.Matrix.charpoly_companion_eq]
  have hcoeff : ∀ k : Fin n, p.coeff k.1 = ρ := by
    intro k
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, ite_eq_right k.2.ne, zero_add,
      Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
    simp_rw [Polynomial.coeff_X_pow]
    rw [Finset.sum_eq_single k.1]
    · simp
    · intro r _ hrk
      exact ite_eq_right hrk.symm
    · intro hmem
      exact absurd (Finset.mem_range.mpr k.2) hmem
  have hsum : (∑ k : Fin n, Polynomial.C (p.coeff k.1) * Polynomial.X ^ k.1) =
      Polynomial.C ρ * ∑ i ∈ Finset.range n, Polynomial.X ^ i := by
    simp_rw [hcoeff]
    rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range]
  rw [hsum]

/-- Characteristic polynomial of `(lumpedCompanionMatrix n ρ).map Complex.ofRealHom` over `ℂ`. -/
@[simp]
theorem charpoly_map_lumpedCompanionMatrix (n : ℕ) (ρ : ℝ) :
    ((lumpedCompanionMatrix n ρ).map Complex.ofRealHom).charpoly =
      Polynomial.X ^ n +
        Polynomial.C (ρ : ℂ) * ∑ i ∈ Finset.range n, Polynomial.X ^ i := by
  rw [Matrix.charpoly_map, charpoly_lumpedCompanionMatrix]
  simp [Polynomial.map_sum]

/-- Characterization of complex roots of the characteristic polynomial of
`lumpedCompanionMatrix n ρ`. -/
theorem isRoot_charpoly_map_iff (n : ℕ) (ρ : ℝ) (μ : ℂ) :
    ((lumpedCompanionMatrix n ρ).charpoly.map Complex.ofRealHom).IsRoot μ ↔
      μ ^ n + (ρ : ℂ) * ∑ i ∈ Finset.range n, μ ^ i = 0 := by
  rw [← Matrix.charpoly_map, charpoly_map_lumpedCompanionMatrix]
  simp [Polynomial.IsRoot]

/-- For `1 ≤ n` and `0 < ρ < 1`, every complex root `μ` of the characteristic polynomial of
`lumpedCompanionMatrix n ρ` has modulus strictly less than `1`. -/
theorem lumpedCompanionMatrix_eigenvalue_norm_lt_one {n : ℕ} (hn : 1 ≤ n) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {μ : ℂ}
    (hμ : ((lumpedCompanionMatrix n ρ).charpoly.map Complex.ofRealHom).IsRoot μ) :
    ‖μ‖ < 1 := by
  rw [isRoot_charpoly_map_iff] at hμ
  have hμ1 : μ ≠ 1 := by
    rintro rfl
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hμ
    have hreal : (1 + ρ * (n : ℝ) : ℝ) = 0 := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_one,
        ← Complex.ofReal_add, Complex.ofReal_eq_zero] at hμ
      exact hμ
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    nlinarith
  have hmul : μ ^ n * (μ - ((1 - ρ : ℝ) : ℂ)) = (ρ : ℂ) := by
    have hgeom : (1 - μ) * ∑ i ∈ Finset.range n, μ ^ i = 1 - μ ^ n :=
      mul_neg_geom_sum μ n
    have h0 : (1 - μ) * (μ ^ n + (ρ : ℂ) * ∑ i ∈ Finset.range n, μ ^ i) = 0 := by
      rw [hμ, mul_zero]
    have h1 : (1 - μ) * (μ ^ n + (ρ : ℂ) * ∑ i ∈ Finset.range n, μ ^ i) =
        (ρ : ℂ) - μ ^ n * (μ - ((1 - ρ : ℝ) : ℂ)) := by
      calc
        (1 - μ) * (μ ^ n + (ρ : ℂ) * ∑ i ∈ Finset.range n, μ ^ i)
            = (1 - μ) * μ ^ n + (ρ : ℂ) * ((1 - μ) * ∑ i ∈ Finset.range n, μ ^ i) := by
              ring
        _ = (1 - μ) * μ ^ n + (ρ : ℂ) * (1 - μ ^ n) := by
              rw [hgeom]
        _ = (ρ : ℂ) - μ ^ n * (μ - ((1 - ρ : ℝ) : ℂ)) := by
              push_cast
              ring
    rw [h1] at h0
    exact (sub_eq_zero.mp h0).symm
  have hnorm_prod : ‖μ‖ ^ n * ‖μ - ((1 - ρ : ℝ) : ℂ)‖ = ρ := by
    have h := congrArg norm hmul
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hρ0.le] at h
    exact h
  by_contra! hge
  have h1ρ : ‖((1 - ρ : ℝ) : ℂ)‖ = 1 - ρ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (sub_pos.mpr hρ1).le]
  have hrev : ‖μ‖ - (1 - ρ) ≤ ‖μ - ((1 - ρ : ℝ) : ℂ)‖ := by
    simpa only [h1ρ] using norm_sub_norm_le μ ((1 - ρ : ℝ) : ℂ)
  have hpow : ‖μ‖ ≤ ‖μ‖ ^ n := le_self_pow₀ hge (by omega)
  have hdiff_nonneg : 0 ≤ ‖μ‖ - (1 - ρ) := by linarith
  have hineq1 : ‖μ‖ * (‖μ‖ - (1 - ρ)) ≤ ‖μ‖ ^ n * ‖μ - ((1 - ρ : ℝ) : ℂ)‖ :=
    mul_le_mul hpow hrev hdiff_nonneg (pow_nonneg (norm_nonneg μ) n)
  rw [hnorm_prod] at hineq1
  have hquad : (‖μ‖ - 1) * (‖μ‖ + ρ) ≤ 0 := by nlinarith
  have hnorm_eq : ‖μ‖ = 1 := by nlinarith
  rw [hnorm_eq, one_pow, one_mul] at hnorm_prod
  have hsq1 : μ.re ^ 2 + μ.im ^ 2 = 1 := by
    have h := congrArg (· ^ 2) hnorm_eq
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h
    nlinarith
  have hsq2 : (μ.re - (1 - ρ)) ^ 2 + μ.im ^ 2 = ρ ^ 2 := by
    have h := congrArg (· ^ 2) hnorm_prod
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero] at h
    nlinarith
  have hre_prod : 2 * (1 - ρ) * (1 - μ.re) = 0 := by nlinarith
  have hre : μ.re = 1 := by
    rcases mul_eq_zero.mp hre_prod with h | h
    · exfalso; linarith
    · linarith
  have him : μ.im = 0 := by nlinarith
  exact hμ1 (Complex.ext hre him)

/-- For `1 ≤ n` and `0 < ρ < 1`, every complex eigenvalue of
`(lumpedCompanionMatrix n ρ).map Complex.ofRealHom` has modulus strictly less than `1`. -/
theorem lumpedCompanionMatrix_hasEigenvalue_norm_lt_one {n : ℕ} (hn : 1 ≤ n) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {μ : ℂ}
    (hμ : Module.End.HasEigenvalue
      (Matrix.toLin' ((lumpedCompanionMatrix n ρ).map Complex.ofRealHom)) μ) :
    ‖μ‖ < 1 := by
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin',
    Matrix.charpoly_map] at hμ
  exact lumpedCompanionMatrix_eigenvalue_norm_lt_one hn hρ0 hρ1 hμ

/-- For `1 ≤ n` and `0 < ρ < 1`, every element of the complex spectrum of
`(lumpedCompanionMatrix n ρ).map Complex.ofRealHom` has modulus strictly less than `1`. -/
theorem lumpedCompanionMatrix_mem_spectrum_norm_lt_one {n : ℕ} (hn : 1 ≤ n) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ ((lumpedCompanionMatrix n ρ).map Complex.ofRealHom)) :
    ‖μ‖ < 1 := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_map] at hμ
  exact lumpedCompanionMatrix_eigenvalue_norm_lt_one hn hρ0 hρ1 hμ

/-- For `1 ≤ n` and `0 < ρ < 1`, every real root `r` of the characteristic polynomial of
`lumpedCompanionMatrix n ρ` satisfies `|r| < 1`. -/
theorem lumpedCompanionMatrix_real_root_abs_lt_one {n : ℕ} (hn : 1 ≤ n) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {r : ℝ}
    (hr : (lumpedCompanionMatrix n ρ).charpoly.IsRoot r) :
    |r| < 1 := by
  have hμ : ((lumpedCompanionMatrix n ρ).charpoly.map Complex.ofRealHom).IsRoot (r : ℂ) := by
    rw [Polynomial.IsRoot, Polynomial.eval_map, ← Complex.ofRealHom_eq_coe,
      Polynomial.eval₂_hom, hr, map_zero]
  simpa [Complex.norm_real, Real.norm_eq_abs] using
    lumpedCompanionMatrix_eigenvalue_norm_lt_one hn hρ0 hρ1 hμ

end Spectrum

section GeometricDecay

private def shiftStep (μ : ℂ) (x : ℕ → ℂ) : ℕ → ℂ :=
  fun t ↦ x (t + 1) - μ * x t

private def shiftLinearMap : Module.End ℂ (ℕ → ℂ) where
  toFun x t := x (t + 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma shiftLinearMap_pow_apply (k : ℕ) (x : ℕ → ℂ) (t : ℕ) :
    (shiftLinearMap ^ k) x t = x (t + k) := by
  have hshift : ∀ y : ℕ → ℂ, shiftLinearMap y = fun s ↦ y (s + 1) := fun _ ↦ rfl
  induction k generalizing t with
  | zero =>
    simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, hshift]
    dsimp only
    rw [ih (t + 1), Nat.add_assoc, Nat.add_comm 1 k]

private lemma aeval_shiftLinearMap_pow_entry {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (i j : Fin n) (f : ℂ[X]) (t : ℕ) :
    (Polynomial.aeval shiftLinearMap f (fun s ↦ (M ^ s) i j)) t =
      (M ^ t * Polynomial.aeval M f) i j := by
  induction f using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [map_add, map_add, LinearMap.add_apply, Pi.add_apply, ihp, ihq, Matrix.mul_add,
      Matrix.add_apply]
  | monomial k a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_mul, Polynomial.aeval_C,
      Polynomial.aeval_X_pow, Polynomial.aeval_C, Polynomial.aeval_X_pow]
    simp_rw [Algebra.algebraMap_eq_smul_one]
    rw [mul_apply_eq_comp, LinearMap.smul_apply, one_apply_eq_self, Pi.smul_apply, smul_eq_mul,
      shiftLinearMap_pow_apply, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, ← pow_add,
      Matrix.smul_apply, smul_eq_mul]

private lemma seq_eq_pow_add_sum (μ : ℂ) (x : ℕ → ℂ) (t : ℕ) :
    x t = μ ^ t * x 0 + ∑ s ∈ Finset.range t, μ ^ (t - 1 - s) * shiftStep μ x s := by
  induction t with
  | zero =>
    simp
  | succ t ih =>
    rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
    have hsum : ∑ s ∈ Finset.range t, μ ^ (t - s) * shiftStep μ x s =
        μ * ∑ s ∈ Finset.range t, μ ^ (t - 1 - s) * shiftStep μ x s := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      rw [Finset.mem_range] at hs
      have hexp : t - s = (t - 1 - s) + 1 := by omega
      rw [hexp, pow_succ', mul_assoc]
    rw [hsum, shiftStep, ih]
    ring

private lemma exists_norm_le_of_shiftStep {μ : ℂ} {x : ℕ → ℂ} {γ C_y : ℝ}
    (hμ : ‖μ‖ < γ) (hCy : 0 ≤ C_y) (hy : ∀ t : ℕ, ‖shiftStep μ x t‖ ≤ C_y * γ ^ t) :
    ∃ C ≥ 0, ∀ t : ℕ, ‖x t‖ ≤ C * γ ^ t := by
  have hγ_pos : 0 < γ := lt_of_le_of_lt (norm_nonneg μ) hμ
  have hdiff_pos : 0 < γ - ‖μ‖ := sub_pos.mpr hμ
  refine ⟨‖x 0‖ + C_y / (γ - ‖μ‖), by positivity, fun t ↦ ?_⟩
  have htri : ‖x t‖ ≤
      ‖μ‖ ^ t * ‖x 0‖ + ∑ s ∈ Finset.range t, ‖μ‖ ^ (t - 1 - s) * ‖shiftStep μ x s‖ := by
    calc
      ‖x t‖ = ‖μ ^ t * x 0 + ∑ s ∈ Finset.range t, μ ^ (t - 1 - s) * shiftStep μ x s‖ := by
        rw [← seq_eq_pow_add_sum]
      _ ≤ ‖μ ^ t * x 0‖ + ‖∑ s ∈ Finset.range t, μ ^ (t - 1 - s) * shiftStep μ x s‖ :=
        norm_add_le _ _
      _ = ‖μ‖ ^ t * ‖x 0‖ + ‖∑ s ∈ Finset.range t, μ ^ (t - 1 - s) * shiftStep μ x s‖ := by
        rw [norm_mul, norm_pow]
      _ ≤ ‖μ‖ ^ t * ‖x 0‖ + ∑ s ∈ Finset.range t, ‖μ‖ ^ (t - 1 - s) * ‖shiftStep μ x s‖ := by
        exact add_le_add le_rfl
          ((norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ ↦ by rw [norm_mul, norm_pow]))
  have hterm1 : ‖μ‖ ^ t * ‖x 0‖ ≤ γ ^ t * ‖x 0‖ :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg μ) hμ.le t) (norm_nonneg _)
  have hgeom_sum : ∑ s ∈ Finset.range t, γ ^ s * ‖μ‖ ^ (t - 1 - s) ≤ γ ^ t / (γ - ‖μ‖) := by
    rw [le_div_iff₀ hdiff_pos, mul_comm, (Commute.all γ ‖μ‖).mul_geom_sum₂ t]
    linarith [pow_nonneg (norm_nonneg μ) t]
  have hterm2 : ∑ s ∈ Finset.range t, ‖μ‖ ^ (t - 1 - s) * ‖shiftStep μ x s‖ ≤
      (C_y / (γ - ‖μ‖)) * γ ^ t := by
    calc
      ∑ s ∈ Finset.range t, ‖μ‖ ^ (t - 1 - s) * ‖shiftStep μ x s‖
          ≤ ∑ s ∈ Finset.range t, ‖μ‖ ^ (t - 1 - s) * (C_y * γ ^ s) :=
            Finset.sum_le_sum fun s _ ↦
              mul_le_mul_of_nonneg_left (hy s) (pow_nonneg (norm_nonneg μ) _)
      _ = C_y * ∑ s ∈ Finset.range t, γ ^ s * ‖μ‖ ^ (t - 1 - s) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            ring
      _ ≤ C_y * (γ ^ t / (γ - ‖μ‖)) := mul_le_mul_of_nonneg_left hgeom_sum hCy
      _ = (C_y / (γ - ‖μ‖)) * γ ^ t := by ring
  calc
    ‖x t‖ ≤ ‖μ‖ ^ t * ‖x 0‖ +
        ∑ s ∈ Finset.range t, ‖μ‖ ^ (t - 1 - s) * ‖shiftStep μ x s‖ := htri
    _ ≤ γ ^ t * ‖x 0‖ + (C_y / (γ - ‖μ‖)) * γ ^ t := add_le_add hterm1 hterm2
    _ = (‖x 0‖ + C_y / (γ - ‖μ‖)) * γ ^ t := by ring

private lemma exists_norm_le_of_multiset_annihilate :
    ∀ (s : Multiset ℂ) {γ : ℝ}, 0 < γ → (∀ μ ∈ s, ‖μ‖ < γ) →
      ∀ x : ℕ → ℂ,
        Polynomial.aeval shiftLinearMap
          (s.map fun μ ↦ Polynomial.X - Polynomial.C μ).prod x = 0 →
        ∃ C ≥ 0, ∀ t : ℕ, ‖x t‖ ≤ C * γ ^ t := by
  intro s
  induction s using Multiset.induction_on with
  | empty =>
    intro γ _ _ x hx
    simp only [Multiset.map_zero, Multiset.prod_zero, map_one, one_apply_eq_self] at hx
    refine ⟨0, le_rfl, fun t ↦ ?_⟩
    rw [hx, Pi.zero_apply, norm_zero, zero_mul]
  | cons μ s ih =>
    intro γ hγ hmem x hx
    have hprod : (Multiset.map (fun a ↦ Polynomial.X - Polynomial.C a) (μ ::ₘ s)).prod =
        (Multiset.map (fun a ↦ Polynomial.X - Polynomial.C a) s).prod *
          (Polynomial.X - Polynomial.C μ) := by
      rw [Multiset.map_cons, Multiset.prod_cons, mul_comm]
    have hstep : Polynomial.aeval shiftLinearMap (Polynomial.X - Polynomial.C μ) x =
        shiftStep μ x := by
      ext t
      simp [shiftLinearMap, shiftStep]
    rw [hprod, map_mul, mul_apply_eq_comp, hstep] at hx
    obtain ⟨Cy, hCy, hy⟩ :=
      ih hγ (fun a ha ↦ hmem a (Multiset.mem_cons_of_mem ha)) (shiftStep μ x) hx
    exact exists_norm_le_of_shiftStep (hmem μ (Multiset.mem_cons_self μ s)) hCy hy

private def listMaxNorm : List ℂ → ℝ
  | [] => 0
  | μ :: L => max ‖μ‖ (listMaxNorm L)

private lemma listMaxNorm_nonneg : ∀ L : List ℂ, 0 ≤ listMaxNorm L
  | [] => le_rfl
  | _ :: L => le_max_of_le_right (listMaxNorm_nonneg L)

private lemma le_listMaxNorm : ∀ (L : List ℂ) {μ : ℂ}, μ ∈ L → ‖μ‖ ≤ listMaxNorm L
  | μ :: L, a, ha => by
    rcases List.mem_cons.mp ha with rfl | ha
    · exact le_max_left _ _
    · exact le_max_of_le_right (le_listMaxNorm L ha)

private lemma listMaxNorm_lt_one :
    ∀ L : List ℂ, (∀ μ ∈ L, ‖μ‖ < 1) → listMaxNorm L < 1
  | [], _ => zero_lt_one
  | μ :: L, h =>
    max_lt (h μ List.mem_cons_self)
      (listMaxNorm_lt_one L fun a ha ↦ h a (List.mem_cons_of_mem μ ha))

/-- For `1 ≤ n` and `0 < ρ < 1`, the matrix powers `(lumpedCompanionMatrix n ρ) ^ t` decay
geometrically entrywise: there exist `C > 0` and `0 ≤ γ < 1` such that
`|(lumpedCompanionMatrix n ρ ^ t) i j| ≤ C * γ ^ t` for all `t : ℕ` and `i j : Fin n`. -/
theorem exists_pow_lumpedCompanionMatrix_le {n : ℕ} (hn : 1 ≤ n) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ C > 0, ∃ γ : ℝ, 0 ≤ γ ∧ γ < 1 ∧
      ∀ (t : ℕ) (i j : Fin n), |(lumpedCompanionMatrix n ρ ^ t) i j| ≤ C * γ ^ t := by
  let M : Matrix (Fin n) (Fin n) ℂ := (lumpedCompanionMatrix n ρ).map Complex.ofRealHom
  have hmonic : M.charpoly.Monic := Matrix.charpoly_monic M
  have hsplits : M.charpoly.Splits := IsAlgClosed.splits M.charpoly
  have hchar : M.charpoly =
      (M.charpoly.roots.map fun μ ↦ Polynomial.X - Polynomial.C μ).prod :=
    hsplits.eq_prod_roots_of_monic hmonic
  have hroots_lt : ∀ μ ∈ M.charpoly.roots, ‖μ‖ < 1 := by
    intro μ hμ
    rw [Polynomial.mem_roots hmonic.ne_zero, Matrix.charpoly_map] at hμ
    exact lumpedCompanionMatrix_eigenvalue_norm_lt_one hn hρ0 hρ1 hμ
  have hL_lt : ∀ μ ∈ M.charpoly.roots.toList, ‖μ‖ < 1 := fun μ hμ ↦
    hroots_lt μ (Multiset.mem_toList.mp hμ)
  have hmax_nonneg : 0 ≤ listMaxNorm M.charpoly.roots.toList :=
    listMaxNorm_nonneg M.charpoly.roots.toList
  have hmax_lt : listMaxNorm M.charpoly.roots.toList < 1 :=
    listMaxNorm_lt_one M.charpoly.roots.toList hL_lt
  let γ : ℝ := (listMaxNorm M.charpoly.roots.toList + 1) / 2
  have hγ_def : γ = (listMaxNorm M.charpoly.roots.toList + 1) / 2 := rfl
  have hγ0 : 0 ≤ γ := by rw [hγ_def]; linarith
  have hγ_pos : 0 < γ := by rw [hγ_def]; linarith
  have hγ1 : γ < 1 := by rw [hγ_def]; linarith
  have hμγ : ∀ μ ∈ M.charpoly.roots, ‖μ‖ < γ := fun μ hμ ↦ by
    have hle := le_listMaxNorm M.charpoly.roots.toList (Multiset.mem_toList.mpr hμ)
    rw [hγ_def]
    linarith
  have hentry : ∀ i j : Fin n, ∃ Cij ≥ 0, ∀ t : ℕ,
      |(lumpedCompanionMatrix n ρ ^ t) i j| ≤ Cij * γ ^ t := by
    intro i j
    have hann : Polynomial.aeval shiftLinearMap
        (M.charpoly.roots.map fun μ ↦ Polynomial.X - Polynomial.C μ).prod
        (fun s ↦ (M ^ s) i j) = 0 := by
      ext t
      rw [← hchar, aeval_shiftLinearMap_pow_entry, Matrix.aeval_self_charpoly, Matrix.mul_zero,
        Matrix.zero_apply, Pi.zero_apply]
    obtain ⟨Cij, hCij, hbound⟩ :=
      exists_norm_le_of_multiset_annihilate M.charpoly.roots hγ_pos hμγ _ hann
    refine ⟨Cij, hCij, fun t ↦ ?_⟩
    have hcast : ((lumpedCompanionMatrix n ρ ^ t) i j : ℂ) = (M ^ t) i j := by
      have hp : (lumpedCompanionMatrix n ρ ^ t).map Complex.ofRealHom = M ^ t :=
        map_pow (RingHom.mapMatrix Complex.ofRealHom) (lumpedCompanionMatrix n ρ) t
      rw [← hp, Matrix.map_apply, Complex.ofRealHom_eq_coe]
    simpa only [← hcast, Complex.norm_real, Real.norm_eq_abs] using hbound t
  choose Cfn hCfn_nonneg hCfn_bound using hentry
  let C : ℝ := 1 + ∑ i : Fin n, ∑ j : Fin n, Cfn i j
  have hsum_nonneg : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, Cfn i j :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hCfn_nonneg i j
  have hC_pos : 0 < C := by dsimp [C]; linarith
  refine ⟨C, hC_pos, γ, hγ0, hγ1, fun t i j ↦ ?_⟩
  have hij_le_row : Cfn i j ≤ ∑ j' : Fin n, Cfn i j' :=
    Finset.single_le_sum (fun j' _ ↦ hCfn_nonneg i j') (Finset.mem_univ j)
  have hrow_le_sum : (∑ j' : Fin n, Cfn i j') ≤ ∑ i' : Fin n, ∑ j' : Fin n, Cfn i' j' :=
    Finset.single_le_sum
      (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ hCfn_nonneg i' j') (Finset.mem_univ i)
  have hCij_le : Cfn i j ≤ C := by dsimp [C]; linarith
  exact (hCfn_bound i j t).trans
    (mul_le_mul_of_nonneg_right hCij_le (pow_nonneg hγ0 t))

/-- Geometric convergence of the lumped Markov chain prefix probabilities toward
`stationaryPrefixVec n ρ` for `1 ≤ n` and `0 < ρ < 1`. -/
theorem exists_lumpedFullMatrix_pow_sub_stationary_le {n : ℕ} (hn : 1 ≤ n) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ C > 0, ∃ γ : ℝ, 0 ≤ γ ∧ γ < 1 ∧
      ∀ (u : Fin (n + 1) → ℝ), ∑ i : Fin (n + 1), u i = 1 →
        ∀ (t : ℕ) (i : Fin n),
          |((lumpedFullMatrix n ρ ^ t) *ᵥ u) i.castSucc - stationaryPrefixVec n ρ i| ≤
            C * (∑ j : Fin n, |u j.castSucc - stationaryPrefixVec n ρ j|) * γ ^ t := by
  obtain ⟨C, hC, γ, hγ0, hγ1, hQ⟩ := exists_pow_lumpedCompanionMatrix_le hn hρ0 hρ1
  have hnρ : (n : ℝ) * ρ + 1 ≠ 0 := by positivity
  refine ⟨C, hC, γ, hγ0, hγ1, fun u hu t i ↦ ?_⟩
  have hvec := congrFun (lumpedFullMatrix_pow_mulVec_sub_stationary n ρ hnρ u hu t) i
  simp only [Pi.sub_apply, Function.comp_apply] at hvec ⊢
  rw [hvec, Matrix.mulVec, dotProduct]
  calc
    |∑ j : Fin n, (lumpedCompanionMatrix n ρ ^ t) i j *
        (u j.castSucc - stationaryPrefixVec n ρ j)|
        ≤ ∑ j : Fin n, |(lumpedCompanionMatrix n ρ ^ t) i j *
            (u j.castSucc - stationaryPrefixVec n ρ j)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin n, |(lumpedCompanionMatrix n ρ ^ t) i j| *
          |u j.castSucc - stationaryPrefixVec n ρ j| := by
          simp_rw [abs_mul]
    _ ≤ ∑ j : Fin n, (C * γ ^ t) * |u j.castSucc - stationaryPrefixVec n ρ j| :=
          Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_right (hQ t i j) (abs_nonneg _)
    _ = C * (∑ j : Fin n, |u j.castSucc - stationaryPrefixVec n ρ j|) * γ ^ t := by
          rw [← Finset.mul_sum]
          ring

/-- Boundary sharpness at `ρ = 1`: for every `1 ≤ n`, the primitive `(n + 1)`-st root of unity
`exp (2 * π * I / (n + 1))` has modulus `1` and is a root of the characteristic polynomial of
`lumpedCompanionMatrix n 1`. -/
theorem lumpedCompanionMatrix_rho_one_root_of_unity {n : ℕ} (hn : 1 ≤ n) :
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (n + 1 : ℕ))
    ‖ζ‖ = 1 ∧ ζ ≠ 1 ∧
      ((lumpedCompanionMatrix n 1).charpoly.map Complex.ofRealHom).IsRoot ζ := by
  intro ζ
  have harg : (2 * Real.pi * Complex.I / (n + 1 : ℕ) : ℂ) =
      ((2 * Real.pi / (n + 1 : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  have hnorm : ‖ζ‖ = 1 := by
    dsimp [ζ]
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  have hne1 : ζ ≠ 1 := by
    intro h1
    have hre : ζ.re = 1 := by rw [h1, Complex.one_re]
    dsimp [ζ] at hre
    rw [harg, Complex.exp_ofReal_mul_I_re] at hre
    have hn_pos : (0 : ℝ) < n + 1 := by positivity
    have hpos : 0 < 2 * Real.pi / (n + 1 : ℝ) := by positivity
    have hlt : 2 * Real.pi / (n + 1 : ℝ) < 2 * Real.pi :=
      div_lt_self (by positivity) (by exact_mod_cast (by omega : 1 < n + 1))
    have hgt : -(2 * Real.pi) < 2 * Real.pi / (n + 1 : ℝ) := by
      linarith [Real.pi_pos]
    rw [Real.cos_eq_one_iff_of_lt_of_lt hgt hlt] at hre
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    exact div_ne_zero hpi hn_pos.ne' hre
  have hpow : ζ ^ (n + 1) = 1 := by
    dsimp [ζ]
    rw [← Complex.exp_nat_mul]
    have hn0 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have hmul : ((n + 1 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / (n + 1 : ℕ)) =
        2 * Real.pi * Complex.I := by
      field_simp
    rw [hmul, Complex.exp_two_pi_mul_I]
  have hroot : ((lumpedCompanionMatrix n 1).charpoly.map Complex.ofRealHom).IsRoot ζ := by
    rw [isRoot_charpoly_map_iff, Complex.ofReal_one, one_mul, add_comm (ζ ^ n),
      ← Finset.sum_range_succ]
    have hmul : (ζ - 1) * ∑ i ∈ Finset.range (n + 1), ζ ^ i = 0 := by
      rw [mul_geom_sum, hpow, sub_self]
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne1)
  exact ⟨hnorm, hne1, hroot⟩

/-- Concrete boundary witness for `n = 1` and `ρ = 1`: `-1` has modulus `1` and is a root of the
characteristic polynomial of `lumpedCompanionMatrix 1 1`. -/
theorem lumpedCompanionMatrix_one_one_neg_one_root :
    ‖(-1 : ℂ)‖ = 1 ∧
      ((lumpedCompanionMatrix 1 1).charpoly.map Complex.ofRealHom).IsRoot (-1) := by
  refine ⟨by simp, ?_⟩
  rw [isRoot_charpoly_map_iff]
  norm_num

end GeometricDecay

end

end Papers.arxiv_2210_09681
