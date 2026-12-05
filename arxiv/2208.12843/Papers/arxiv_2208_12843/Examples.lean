module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moawwad El-Mikkawy, Abdelrahman Karawia, "A
   Breakdown Free Numerical Algorithm for Inverting General Tridiagonal Matrices",
   arXiv:2208.12843 (v1), https://arxiv.org/abs/2208.12843. Original paper copyright (c) 2022
   Moawwad El-Mikkawy, Abdelrahman Karawia, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (CC BY 4.0
   Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_12843.MainInversion

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Illustrative Examples for Breakdown-Free Tridiagonal Matrix Inversion

This module formalizes Section 4 (Examples 1–5) of Moawwad El-Mikkawy and Abdelrahman Karawia,
*A Breakdown Free Numerical Algorithm for Inverting General Tridiagonal Matrices*
(`arXiv:2208.12843v1`), in Lean with standard axioms:

1. **Example 1 (Singular `4 × 4` tridiagonal matrix)**: `ex1Mat` with `detgtriF = 0`, `det = 0`,
   non-invertibility `¬ IsUnit ex1Mat`, and `hinvgtri = none`.
2. **Example 2 (General `n × n` Fonseca symmetric tridiagonal matrix, `n ≥ 2`)**: explicit pivot
   vectors `c_i`, `e_i`, minor vectors `f_i`, `g_i`, determinant `(-1)^{n-1} / n`, and exact
   inverse `(A_n⁻¹)_{i,j} = max(i + 1, j + 1)` over any field `K` of characteristic zero.
3. **Example 3 (`4 × 4` positive-definite tridiagonal matrix and `d_4` typo witness)**: exact
   leading/trailing minors `f`, `g`, `Δ = 576`, exact rational inverse `ex3ExpectedInv`, and
   verification that the printed vector entry `d_4 = -1` (instead of `1` in the matrix display)
   yields `det = -1064 ≠ 576`.
4. **Example 4 (General `n × n` centrosymmetric `-1, 2, -1` tridiagonal matrix)**: centrosymmetry,
   minor formulas `f_i = i + 1` and `g_i = n + 1 - i`, `Δ = n + 1`, all-ones Hadamard sign
   factor `S = of 1`, and exact inverse `(min(i, j) + 1)(n - max(i, j)) / (n + 1)` over any field
   `K` of characteristic zero.
5. **Example 5 (`5 × 5` symmetric tridiagonal matrix with `g_4 = 0` and inverse typo witness)**:
   exact leading/trailing minors `f`, `g`, `Δ = -2`, exact rational inverse `ex5ExpectedInv`,
   and verification that the printed `(4, 4)`, `(5, 3)`, and `(5, 4)` entries `-1, 1, -1`
   (instead of `-1/2, -1, -1/2`) violate `A_5 * B = I_5`.

## Main declarations

* `ex1SeqB`, `ex1SeqD`, `ex1SeqA`, `ex1Mat`, `example1_singular`
* `fonsecaSeqA`, `fonsecaSeqD`, `fonsecaMat`, `example2_fonseca_pivots_minors_and_inverse`
* `ex3SeqB`, `ex3SeqD`, `ex3SeqDTypo`, `ex3Mat`, `ex3ExpectedInv`,
  `example3_minors_and_inverse`, `example3_d4_typo_witness`
* `centrosymmOneTwoSeqA`, `centrosymmOneTwoSeqD`, `centrosymmOneTwoMat`,
  `example4_centrosymmetric_and_inverse`
* `ex5SeqB`, `ex5SeqD`, `ex5Mat`, `ex5ExpectedInv`, `ex5PrintedInv`,
  `example5_minors_and_inverse`, `example5_printed_matrix_typo_witness`

## Source correspondence

* Section 4 (`mybibfile.tex`, lines 363–454):
  - Example 1 (lines 365–378) -> `ex1SeqB`, `ex1SeqD`, `ex1SeqA`, `ex1Mat`, `example1_singular`
  - Example 2 (lines 379–396) -> `fonsecaSeqA`, `fonsecaSeqD`, `fonsecaMat`,
    `example2_fonseca_pivots_minors_and_inverse`
  - Example 3 (lines 397–417) -> `ex3SeqB`, `ex3SeqD`, `ex3SeqDTypo`, `ex3Mat`,
    `ex3ExpectedInv`, `example3_minors_and_inverse`, `example3_d4_typo_witness`
  - Example 4 (lines 418–431) -> `centrosymmOneTwoSeqA`, `centrosymmOneTwoSeqD`,
    `centrosymmOneTwoMat`, `example4_centrosymmetric_and_inverse`
  - Example 5 (lines 432–454) -> `ex5SeqB`, `ex5SeqD`, `ex5Mat`, `ex5ExpectedInv`,
    `ex5PrintedInv`, `example5_minors_and_inverse`, `example5_printed_matrix_typo_witness`
-/

@[expose] public section

namespace Papers.arxiv_2208_12843

open Finset Matrix
open scoped Matrix

/-! ### 1. Example 1: Singular `4 × 4` tridiagonal matrix -/

section Example1

/-- Subdiagonal sequence `[-2, 1, -1]` (`0`-indexed) for Example 1. -/
def ex1SeqB : ℕ → ℚ | 0 => -2 | 1 => 1 | 2 => -1 | _ => 0
/-- Main diagonal sequence `[2, 2, 2, -3]` (`0`-indexed) for Example 1. -/
def ex1SeqD : ℕ → ℚ | 0 => 2 | 1 => 2 | 2 => 2 | 3 => -3 | _ => 0
/-- Superdiagonal sequence `[-1, 1, 3]` (`0`-indexed) for Example 1. -/
def ex1SeqA : ℕ → ℚ | 0 => -1 | 1 => 1 | 2 => 3 | _ => 0
/-- The `4 × 4` tridiagonal matrix `A_4` of Example 1 over `ℚ`. -/
def ex1Mat : Matrix (Fin 4) (Fin 4) ℚ := tridMat ex1SeqB ex1SeqD ex1SeqA 4

/-- **Example 1**: `DETGTRIF` gives `det(A_4) = 0`, so `A_4` is not invertible and `HINVGTRI`
returns `none`. -/
theorem example1_singular :
    detgtriF ex1SeqB ex1SeqD ex1SeqA 4 = 0 ∧
      ex1Mat.det = 0 ∧
      ¬ IsUnit ex1Mat ∧
      hinvgtri ex1SeqB ex1SeqD ex1SeqA 4 = none := by
  have hdet : ex1Mat.det = 0 := by
    rw [ex1Mat, tridMat_def, Matrix.det_tridiagonalMatrix_add_two,
      Matrix.det_tridiagonalMatrix_add_two, Matrix.det_tridiagonalMatrix_add_two,
      Matrix.det_tridiagonalMatrix_one, Matrix.det_tridiagonalMatrix_zero]
    norm_num [ex1SeqB, ex1SeqD, ex1SeqA]
  have hf : detgtriF ex1SeqB ex1SeqD ex1SeqA 4 = 0 := by
    rw [detgtriF_eq_det]; exact hdet
  have hnu : ¬ IsUnit ex1Mat := by
    rw [Matrix.isUnit_iff_isUnit_det, hdet]; exact not_isUnit_zero
  have hhinv : hinvgtri ex1SeqB ex1SeqD ex1SeqA 4 = none :=
    (hinvgtri_eq_none_iff_det_eq_zero ex1SeqB ex1SeqD ex1SeqA 4).mpr hdet
  exact ⟨hf, hdet, hnu, hhinv⟩

end Example1

/-! ### 2. Example 2: General `n × n` Fonseca symmetric tridiagonal matrix -/

section Example2

/-- Constant off-diagonal sequence `a_i = b_i = 1` for Example 2. -/
def fonsecaSeqA (K : Type*) [One K] (_ : ℕ) : K := 1

/-- Main diagonal sequence `d = [-1, -2, …, -2, -(n - 1)/n]` (`0`-indexed) for Example 2. -/
def fonsecaSeqD (K : Type*) [Field K] (n k : ℕ) : K :=
  if k = 0 then -1 else if k + 1 < n then -2 else -(((n : K) - 1) / (n : K))

/-- The `n × n` symmetric tridiagonal matrix `A_n` of Example 2 (Fonseca 2007). -/
def fonsecaMat (K : Type*) [Field K] (n : ℕ) : Matrix (Fin n) (Fin n) K :=
  tridMat (fonsecaSeqA K) (fonsecaSeqD K n) (fonsecaSeqA K) n

private theorem fonseca_forwardPivot_lt {K : Type*} [Field K] {n : ℕ} (_hn : 2 ≤ n) {i : ℕ}
    (hi : i + 1 < n) :
    forwardPivot (fonsecaSeqA K) (fonsecaSeqD K n) (fonsecaSeqA K) i = -1 := by
  induction i with
  | zero => simp [forwardPivot_zero, fonsecaSeqD]
  | succ m ih =>
    have hm : m + 1 < n := Nat.lt_of_succ_lt hi
    have hm0 : m + 1 ≠ 0 := Nat.succ_ne_zero m
    rw [forwardPivot_succ, ih hm, fonsecaSeqA, fonsecaSeqD]
    simp only [hm0, hi, ↓reduceIte]
    norm_num

private theorem fonseca_forwardPivot_last {K : Type*} [Field K] [CharZero K] {n : ℕ} (hn : 2 ≤ n) :
    forwardPivot (fonsecaSeqA K) (fonsecaSeqD K n) (fonsecaSeqA K) (n - 1) = 1 / (n : K) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hm0 : m + 1 ≠ 0 := Nat.succ_ne_zero m
  have hnotlt : ¬ (m + 1 + 1 < m + 2) := by omega
  have hn_ne : ((m + 2 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hprev := fonseca_forwardPivot_lt (K := K) hn (i := m) (by omega)
  change forwardPivot (fonsecaSeqA K) (fonsecaSeqD K (m + 2)) (fonsecaSeqA K) (m + 1) =
    1 / ((m + 2 : ℕ) : K)
  rw [forwardPivot_succ, hprev, fonsecaSeqA, fonsecaSeqD]
  simp only [hm0, hnotlt, ↓reduceIte]
  field_simp [hn_ne]
  ring

private theorem fonseca_backwardPivot_pos {K : Type*} [Field K] [CharZero K] {n : ℕ} (hn : 2 ≤ n)
    {i : ℕ} (hi1 : 1 ≤ i) (hin : i < n) :
    backwardPivot (fonsecaSeqA K) (fonsecaSeqD K n) (fonsecaSeqA K) n i =
      -((i : K) / ((i : K) + 1)) := by
  obtain ⟨s, hs⟩ : ∃ s, n - 1 - i = s := ⟨n - 1 - i, rfl⟩
  induction s generalizing i with
  | zero =>
    have hi_eq : i = n - 1 := by omega
    subst hi_eq
    have hi0 : n - 1 ≠ 0 := by omega
    have hnotlt : ¬ (n - 1 + 1 < n) := by omega
    have hn_ne : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [backwardPivot_last _ _ _ (by omega), fonsecaSeqD]
    simp only [hi0, hnotlt, ↓reduceIte]
    have hcast : ((n - 1 : ℕ) : K) = (n : K) - 1 := by
      rw [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one]
    rw [hcast]
    field_simp [hn_ne]
    ring
  | succ r ih =>
    have hi_lt : i + 1 < n := by omega
    have hi0 : i ≠ 0 := by omega
    have hnext := ih (by omega) hi_lt (by omega)
    have hi1_ne : (i : K) + 1 ≠ 0 := by
      have : ((i + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simpa using this
    have hi2_ne : (i : K) + 2 ≠ 0 := by
      have : ((i + 2 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simpa using this
    rw [backwardPivot_step _ _ _ hi_lt, hnext, fonsecaSeqA, fonsecaSeqD]
    simp only [hi0, hi_lt, ↓reduceIte]
    have hcast : ((i + 1 : ℕ) : K) = (i : K) + 1 := Nat.cast_succ i
    rw [hcast]
    field_simp [hi1_ne, hi2_ne]
    ring

private theorem fonseca_backwardPivot_zero {K : Type*} [Field K] [CharZero K] {n : ℕ} (hn : 2 ≤ n) :
    backwardPivot (fonsecaSeqA K) (fonsecaSeqD K n) (fonsecaSeqA K) n 0 = 1 := by
  rw [backwardPivot_step _ _ _ (by omega : 0 + 1 < n),
    fonseca_backwardPivot_pos hn le_rfl (by omega)]
  simp [fonsecaSeqA, fonsecaSeqD]

private theorem fonseca_leadingMinor_lt {K : Type*} [Field K] {n : ℕ} (hn : 2 ≤ n) {i : ℕ}
    (hi : i < n) :
    leadingMinor (fonsecaSeqA K) (fonsecaSeqD K n) (fonsecaSeqA K) n ⟨i, by omega⟩ =
      (-1 : K) ^ i := by
  rw [leadingMinor_eq_prod_forwardPivot _ _ _ n ⟨i, by omega⟩
      (fun r hr ↦ by rw [fonseca_forwardPivot_lt hn (by omega)]; norm_num),
    Finset.prod_congr rfl fun r hr ↦
      fonseca_forwardPivot_lt (K := K) hn (by have := Finset.mem_range.mp hr; dsimp at this; omega),
    Finset.prod_const, Finset.card_range]

private theorem fonseca_det {K : Type*} [Field K] [CharZero K] {n : ℕ} (hn : 2 ≤ n) :
    (fonsecaMat K n).det = (-1 : K) ^ (n - 1) / (n : K) := by
  have hlast : (Fin.last n : Fin (n + 1)) = (⟨n - 1, by omega⟩ : Fin n).succ :=
    Fin.ext (by simp; omega)
  rw [fonsecaMat, ← leadingMinor_last, hlast, leadingMinor_succ_eq_forwardPivot_mul _ _ _
    ⟨n - 1, by omega⟩ (fun r hr ↦ by rw [fonseca_forwardPivot_lt hn (by omega)]; norm_num)]
  have hcs : (⟨n - 1, by omega⟩ : Fin n).castSucc = ⟨n - 1, by omega⟩ := rfl
  rw [hcs, fonseca_forwardPivot_last hn, fonseca_leadingMinor_lt hn (by omega)]
  ring

private theorem fonseca_trailingMinor_pos {K : Type*} [Field K] [CharZero K] {n : ℕ} (hn : 2 ≤ n)
    {i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n) :
    trailingMinor (fonsecaSeqA K) (fonsecaSeqD K n) (fonsecaSeqA K) n ⟨i, by omega⟩ =
      (-1 : K) ^ (n - i) * ((i : K) / (n : K)) := by
  have hn_ne : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [trailingMinor_eq_prod_backwardPivot _ _ _ n ⟨i, by omega⟩
    (fun r hr1 hr2 ↦ by
      rw [fonseca_backwardPivot_pos hn (by omega) hr2]
      have hr_ne : (r : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hr1_ne : (r : K) + 1 ≠ 0 := by
        have : ((r + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); simpa using this
      exact neg_ne_zero.mpr (div_ne_zero hr_ne hr1_ne))]
  obtain ⟨s, hs⟩ : ∃ s, n - i = s := ⟨n - i, rfl⟩
  induction s generalizing i with
  | zero =>
    have hi_eq : i = n := by omega
    subst hi_eq
    simp [hn_ne]
  | succ r ih =>
    have hi_lt : i < n := by omega
    have hins : insert i (Finset.Ico (i + 1) n) = Finset.Ico i n := by
      ext x; simp only [Finset.mem_insert, Finset.mem_Ico]; omega
    rw [← hins, Finset.prod_insert (by simp), fonseca_backwardPivot_pos hn hi1 hi_lt,
      ih (by omega) (by omega) (by omega)]
    have hi_ne : (i : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hi1_ne : (i : K) + 1 ≠ 0 := by
      have : ((i + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); simpa using this
    have hcast : ((i + 1 : ℕ) : K) = (i : K) + 1 := Nat.cast_succ i
    have hexp : n - i = (n - (i + 1)) + 1 := by omega
    rw [hcast, hexp, pow_succ]
    field_simp [hi_ne, hi1_ne, hn_ne]

/-- **Example 2 (Fonseca 2007, general `n ≥ 2`)**: over any field `K` of characteristic zero,
for `n ≥ 2`, `fonsecaMat K n` has pivots `c_i = -1` (`i < n - 1`), `c_{n-1} = 1/n`,
`e_i = -i/(i+1)` (`1 ≤ i < n`), `e_0 = 1`, leading minors `f_i = (-1)^i` (`i < n`), trailing
minors `g_i = (-1)^{n-i} (i/n)` (`1 ≤ i ≤ n`), determinant `f_n = g_0 = (-1)^{n-1}/n ≠ 0`, and
inverse `(A_n⁻¹)_{i,j} = max((i : ℕ) + 1, (j : ℕ) + 1)`. -/
theorem example2_fonseca_pivots_minors_and_inverse {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (hn : 2 ≤ n) :
    (∀ i, i + 1 < n → forwardPivot (fonsecaSeqA K) (fonsecaSeqD K n) (fonsecaSeqA K) i = -1) ∧
      forwardPivot (fonsecaSeqA K) (fonsecaSeqD K n) (fonsecaSeqA K) (n - 1) = 1 / (n : K) ∧
      (∀ i, 1 ≤ i → i < n →
        backwardPivot (fonsecaSeqA K) (fonsecaSeqD K n) (fonsecaSeqA K) n i =
          -((i : K) / ((i : K) + 1))) ∧
      backwardPivot (fonsecaSeqA K) (fonsecaSeqD K n) (fonsecaSeqA K) n 0 = 1 ∧
      (∀ (i : ℕ) (hi : i < n),
        leadingMinor (fonsecaSeqA K) (fonsecaSeqD K n) (fonsecaSeqA K) n ⟨i, by omega⟩ =
          (-1 : K) ^ i) ∧
      (∀ i : ℕ, 1 ≤ i → ∀ (hin : i ≤ n),
        trailingMinor (fonsecaSeqA K) (fonsecaSeqD K n) (fonsecaSeqA K) n ⟨i, by omega⟩ =
          (-1 : K) ^ (n - i) * ((i : K) / (n : K))) ∧
      (fonsecaMat K n).det = (-1 : K) ^ (n - 1) / (n : K) ∧
      (∀ i j : Fin n, (fonsecaMat K n)⁻¹ i j = (max (i : ℕ) (j : ℕ) + 1 : K)) := by
  have hdet := fonseca_det (K := K) hn
  have hn_ne : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdet_ne : (fonsecaMat K n).det ≠ 0 := by
    rw [hdet]; exact div_ne_zero (pow_ne_zero _ (by norm_num)) hn_ne
  refine ⟨fun _ hi ↦ fonseca_forwardPivot_lt hn hi, fonseca_forwardPivot_last hn,
    fun _ hi1 hin ↦ fonseca_backwardPivot_pos hn hi1 hin, fonseca_backwardPivot_zero hn,
    fun _ hi ↦ fonseca_leadingMinor_lt hn hi,
    fun _ hi1 hin ↦ fonseca_trailingMinor_pos hn hi1 hin, hdet, fun i j ↦ ?_⟩
  rw [fonsecaMat, tridMat_inv_eq_tridInvFormula _ _ _ (by simpa [fonsecaMat] using hdet_ne)]
  have hfn : leadingMinor (fonsecaSeqA K) (fonsecaSeqD K n) (fonsecaSeqA K) n (Fin.last n) =
      (-1 : K) ^ (n - 1) / (n : K) := by rw [leadingMinor_last]; exact hdet
  have hfl : ∀ k : Fin n,
      leadingMinor (fonsecaSeqA K) (fonsecaSeqD K n) (fonsecaSeqA K) n k.castSucc =
        (-1 : K) ^ (k : ℕ) := fun k ↦ fonseca_leadingMinor_lt hn k.isLt
  have hft : ∀ k : Fin n,
      trailingMinor (fonsecaSeqA K) (fonsecaSeqD K n) (fonsecaSeqA K) n k.succ =
        (-1 : K) ^ (n - ((k : ℕ) + 1)) * (((k : K) + 1) / (n : K)) := fun k ↦ by
    have h1 : trailingMinor (fonsecaSeqA K) (fonsecaSeqD K n) (fonsecaSeqA K) n k.succ =
        (-1 : K) ^ (n - ((k : ℕ) + 1)) * ((((k : ℕ) + 1 : ℕ) : K) / (n : K)) :=
      fonseca_trailingMinor_pos (K := K) hn (i := (k : ℕ) + 1) (by omega) k.isLt
    simpa only [Nat.cast_succ] using h1
  rcases lt_trichotomy (i : ℕ) (j : ℕ) with hij | heq | hji
  · rw [tridInvFormula_apply_lt _ _ _ hij, hfn, hfl i, hft j]
    have hprod : (∏ r ∈ Finset.Ico (i : ℕ) (j : ℕ), negSuperdiag (fonsecaSeqA K) r) =
        (-1 : K) ^ ((j : ℕ) - (i : ℕ)) := by
      simp [negSuperdiag_apply, fonsecaSeqA]
    rw [hprod, max_eq_right (Nat.le_of_lt hij)]
    have hpow : (-1 : K) ^ (i : ℕ) * (-1 : K) ^ (n - ((j : ℕ) + 1)) *
        (-1 : K) ^ ((j : ℕ) - (i : ℕ)) = (-1 : K) ^ (n - 1) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    have hnum : (-1 : K) ^ (i : ℕ) * ((-1 : K) ^ (n - ((j : ℕ) + 1)) * (((j : K) + 1) / (n : K))) /
        ((-1 : K) ^ (n - 1) / (n : K)) * (-1 : K) ^ ((j : ℕ) - (i : ℕ)) =
        ((-1 : K) ^ (i : ℕ) * (-1 : K) ^ (n - ((j : ℕ) + 1)) * (-1 : K) ^ ((j : ℕ) - (i : ℕ))) /
          (-1 : K) ^ (n - 1) * ((j : K) + 1) := by
      field_simp [hn_ne, pow_ne_zero (n - 1) (by norm_num : (-1 : K) ≠ 0)]
    rw [hnum, hpow, div_self (pow_ne_zero (n - 1) (by norm_num : (-1 : K) ≠ 0)), one_mul]
  · cases Fin.ext heq
    rw [tridInvFormula_apply_diag, hfn, hfl i, hft i, max_self]
    have hpow : (-1 : K) ^ (i : ℕ) * (-1 : K) ^ (n - ((i : ℕ) + 1)) = (-1 : K) ^ (n - 1) := by
      rw [← pow_add]; congr 1; omega
    have hnum : (-1 : K) ^ (i : ℕ) * ((-1 : K) ^ (n - ((i : ℕ) + 1)) * (((i : K) + 1) / (n : K))) /
        ((-1 : K) ^ (n - 1) / (n : K)) =
        ((-1 : K) ^ (i : ℕ) * (-1 : K) ^ (n - ((i : ℕ) + 1))) / (-1 : K) ^ (n - 1) *
          ((i : K) + 1) := by
      field_simp [hn_ne, pow_ne_zero (n - 1) (by norm_num : (-1 : K) ≠ 0)]
    rw [hnum, hpow, div_self (pow_ne_zero (n - 1) (by norm_num : (-1 : K) ≠ 0)), one_mul]
  · rw [tridInvFormula_apply_gt _ _ _ hji, hfn, hfl j, hft i]
    have hprod : (∏ r ∈ Finset.Ico (j : ℕ) (i : ℕ), negSubdiag (fonsecaSeqA K) r) =
        (-1 : K) ^ ((i : ℕ) - (j : ℕ)) := by
      simp [negSubdiag_apply, fonsecaSeqA]
    rw [hprod, max_eq_left (Nat.le_of_lt hji)]
    have hpow : (-1 : K) ^ (j : ℕ) * (-1 : K) ^ (n - ((i : ℕ) + 1)) *
        (-1 : K) ^ ((i : ℕ) - (j : ℕ)) = (-1 : K) ^ (n - 1) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    have hnum : (-1 : K) ^ (j : ℕ) * ((-1 : K) ^ (n - ((i : ℕ) + 1)) * (((i : K) + 1) / (n : K))) /
        ((-1 : K) ^ (n - 1) / (n : K)) * (-1 : K) ^ ((i : ℕ) - (j : ℕ)) =
        ((-1 : K) ^ (j : ℕ) * (-1 : K) ^ (n - ((i : ℕ) + 1)) * (-1 : K) ^ ((i : ℕ) - (j : ℕ))) /
          (-1 : K) ^ (n - 1) * ((i : K) + 1) := by
      field_simp [hn_ne, pow_ne_zero (n - 1) (by norm_num : (-1 : K) ≠ 0)]
    rw [hnum, hpow, div_self (pow_ne_zero (n - 1) (by norm_num : (-1 : K) ≠ 0)), one_mul]

end Example2

/-! ### 3. Example 3: `4 × 4` symmetric tridiagonal matrix and `d_4` typo witness -/

section Example3

/-- Off-diagonal sequence `[-9, -4, -1]` (`0`-indexed) for Example 3. -/
def ex3SeqB : ℕ → ℚ | 0 => -9 | 1 => -4 | 2 => -1 | _ => 0
/-- True main diagonal sequence `[25, 13, 5, 1]` (`0`-indexed) matching the matrix display in
Example 3. -/
def ex3SeqD : ℕ → ℚ | 0 => 25 | 1 => 13 | 2 => 5 | 3 => 1 | _ => 0
/-- Vector-line typo diagonal sequence `[25, 13, 5, -1]` (`0`-indexed) in Example 3. -/
def ex3SeqDTypo : ℕ → ℚ | 0 => 25 | 1 => 13 | 2 => 5 | 3 => -1 | _ => 0
/-- The `4 × 4` symmetric tridiagonal matrix `A` of Example 3 over `ℚ`. -/
def ex3Mat : Matrix (Fin 4) (Fin 4) ℚ := tridMat ex3SeqB ex3SeqD ex3SeqB 4

/-- Explicit `4 × 4` inverse matrix `(1/576) [[36,36,36,36],[36,100,100,100],[36,100,244,244],
[36,100,244,820]]` in Example 3. -/
def ex3ExpectedInv : Matrix (Fin 4) (Fin 4) ℚ :=
  Matrix.of fun i j : Fin 4 ↦
    let num : ℚ :=
      match min (i : ℕ) (j : ℕ) with
      | 0 => 36
      | 1 => 100
      | 2 => 244
      | _ => 820
    num / 576

/-- **Example 3**: verifies `f = [1, 25, 244, 820, 576]`, `g = [576, 36, 4, 1, 1]`, `Δ = 576`,
and `ex3Mat⁻¹ = ex3ExpectedInv`. -/
theorem example3_minors_and_inverse :
    (List.ofFn fun i : Fin 5 ↦ leadingMinor ex3SeqB ex3SeqD ex3SeqB 4 i) =
        [1, 25, 244, 820, 576] ∧
      (List.ofFn fun i : Fin 5 ↦ trailingMinor ex3SeqB ex3SeqD ex3SeqB 4 i) =
        [576, 36, 4, 1, 1] ∧
      ex3Mat.det = 576 ∧
      ex3Mat⁻¹ = ex3ExpectedInv := by
  have hf0 : leadingMinor ex3SeqB ex3SeqD ex3SeqB 4 0 = 1 := leadingMinor_zero _ _ _ 4
  have hf1 : leadingMinor ex3SeqB ex3SeqD ex3SeqB 4 1 = 25 := by
    rw [show (1 : Fin 5) = ⟨1, by omega⟩ from rfl, leadingMinor_one _ _ _ (by omega)]; rfl
  have hf2 : leadingMinor ex3SeqB ex3SeqD ex3SeqB 4 2 = 244 := by
    rw [show (2 : Fin 5) = ⟨2, by omega⟩ from rfl, leadingMinor_add_two _ _ _ (n := 4) (k := 0)
      (by omega), show (⟨1, by omega⟩ : Fin 5) = 1 from rfl,
      show (⟨0, by omega⟩ : Fin 5) = 0 from rfl, hf1, hf0]
    norm_num [ex3SeqB, ex3SeqD]
  have hf3 : leadingMinor ex3SeqB ex3SeqD ex3SeqB 4 3 = 820 := by
    rw [show (3 : Fin 5) = ⟨3, by omega⟩ from rfl, leadingMinor_add_two _ _ _ (n := 4) (k := 1)
      (by omega), show (⟨2, by omega⟩ : Fin 5) = 2 from rfl,
      show (⟨1, by omega⟩ : Fin 5) = 1 from rfl, hf2, hf1]
    norm_num [ex3SeqB, ex3SeqD]
  have hf4 : leadingMinor ex3SeqB ex3SeqD ex3SeqB 4 4 = 576 := by
    rw [show (4 : Fin 5) = ⟨4, by omega⟩ from rfl, leadingMinor_add_two _ _ _ (n := 4) (k := 2)
      (by omega), show (⟨3, by omega⟩ : Fin 5) = 3 from rfl,
      show (⟨2, by omega⟩ : Fin 5) = 2 from rfl, hf3, hf2]
    norm_num [ex3SeqB, ex3SeqD]
  have hdet : ex3Mat.det = 576 := by
    rw [ex3Mat, ← leadingMinor_last]; exact hf4
  have hg4 : trailingMinor ex3SeqB ex3SeqD ex3SeqB 4 4 = 1 := trailingMinor_last _ _ _ 4
  have hg3 : trailingMinor ex3SeqB ex3SeqD ex3SeqB 4 3 = 1 := by
    rw [show (3 : Fin 5) = ⟨3, by omega⟩ from rfl, trailingMinor_pred_last _ _ _ (by omega)]; rfl
  have hg2 : trailingMinor ex3SeqB ex3SeqD ex3SeqB 4 2 = 4 := by
    rw [show (2 : Fin 5) = ⟨2, by omega⟩ from rfl, trailingMinor_rec _ _ _ (n := 4) (k := 2)
      (by omega), show (⟨3, by omega⟩ : Fin 5) = 3 from rfl,
      show (⟨4, by omega⟩ : Fin 5) = 4 from rfl, hg3, hg4]
    norm_num [ex3SeqB, ex3SeqD]
  have hg1 : trailingMinor ex3SeqB ex3SeqD ex3SeqB 4 1 = 36 := by
    rw [show (1 : Fin 5) = ⟨1, by omega⟩ from rfl, trailingMinor_rec _ _ _ (n := 4) (k := 1)
      (by omega), show (⟨2, by omega⟩ : Fin 5) = 2 from rfl,
      show (⟨3, by omega⟩ : Fin 5) = 3 from rfl, hg2, hg3]
    norm_num [ex3SeqB, ex3SeqD]
  have hg0 : trailingMinor ex3SeqB ex3SeqD ex3SeqB 4 0 = 576 := by
    rw [trailingMinor_zero]; exact hdet
  have hmul : ex3Mat * ex3ExpectedInv = 1 := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;>
      norm_num [ex3Mat, tridMat_apply, ex3SeqB, ex3SeqD, ex3ExpectedInv]
  refine ⟨?_, ?_, hdet, Matrix.inv_eq_right_inv hmul⟩
  · simp [List.ofFn_succ, hf0, hf1, hf2, hf3, hf4]
  · simp [List.ofFn_succ, hg0, hg1, hg2, hg3, hg4]

/-- **Example 3 (`d_4` typo witness)**: replacing `d_4 = 1` with `d_4 = -1` (printed in the
vector specification on line 406) changes the determinant from `576` to `-1064`. -/
theorem example3_d4_typo_witness :
    (tridMat ex3SeqB ex3SeqDTypo ex3SeqB 4).det = -1064 ∧
      (tridMat ex3SeqB ex3SeqDTypo ex3SeqB 4).det ≠ 576 := by
  have hdet : (tridMat ex3SeqB ex3SeqDTypo ex3SeqB 4).det = -1064 := by
    rw [tridMat_def, Matrix.det_tridiagonalMatrix_add_two, Matrix.det_tridiagonalMatrix_add_two,
      Matrix.det_tridiagonalMatrix_add_two, Matrix.det_tridiagonalMatrix_one,
      Matrix.det_tridiagonalMatrix_zero]
    norm_num [ex3SeqB, ex3SeqDTypo]
  exact ⟨hdet, by rw [hdet]; norm_num⟩

end Example3

/-! ### 4. Example 4: General `n × n` centrosymmetric `-1, 2, -1` tridiagonal matrix -/

section Example4

/-- Constant off-diagonal sequence `a_i = b_i = -1` for Example 4. -/
def centrosymmOneTwoSeqA (K : Type*) [Ring K] (_ : ℕ) : K := -1
/-- Constant main diagonal sequence `d_i = 2` for Example 4. -/
def centrosymmOneTwoSeqD (K : Type*) [Ring K] (_ : ℕ) : K := 2
/-- The `n × n` centrosymmetric tridiagonal matrix `trid(-1, 2, -1)` of Example 4. -/
def centrosymmOneTwoMat (K : Type*) [Ring K] (n : ℕ) : Matrix (Fin n) (Fin n) K :=
  tridMat (centrosymmOneTwoSeqA K) (centrosymmOneTwoSeqD K) (centrosymmOneTwoSeqA K) n

private theorem centrosymmOneTwo_leadingMinor {K : Type*} [CommRing K] (n : ℕ) (i : Fin (n + 1)) :
    leadingMinor (centrosymmOneTwoSeqA K) (centrosymmOneTwoSeqD K)
      (centrosymmOneTwoSeqA K) n i = (i : K) + 1 := by
  obtain ⟨m, hm⟩ := i
  induction m using Nat.twoStepInduction with
  | zero => simp [leadingMinor_zero]
  | one =>
    rw [leadingMinor_one _ _ _ (by omega)]
    simp [centrosymmOneTwoSeqD]; ring
  | more k ih0 ih1 =>
    rw [leadingMinor_add_two _ _ _ (n := n) (k := k) (by omega),
      ih1 (by omega), ih0 (by omega)]
    simp only [centrosymmOneTwoSeqA, centrosymmOneTwoSeqD]
    push_cast
    ring

/-- **Example 4 (general `n`)**: over any field `K` of characteristic zero, `centrosymmOneTwoMat K
n` is centrosymmetric with `f_i = i + 1`, `g_i = n + 1 - i`, `det = n + 1 ≠ 0`, `S = of 1`, and
`(A_n⁻¹)_{i,j} = (min(i, j) + 1)(n - max(i, j)) / (n + 1)`. -/
theorem example4_centrosymmetric_and_inverse {K : Type*} [Field K] [CharZero K] (n : ℕ) :
    (centrosymmOneTwoMat K n).IsCentrosymmetric ∧
      (∀ i : Fin (n + 1),
        leadingMinor (centrosymmOneTwoSeqA K) (centrosymmOneTwoSeqD K)
          (centrosymmOneTwoSeqA K) n i = (i : K) + 1) ∧
      (∀ i : Fin (n + 1),
        trailingMinor (centrosymmOneTwoSeqA K) (centrosymmOneTwoSeqD K)
          (centrosymmOneTwoSeqA K) n i = (n : K) + 1 - (i : K)) ∧
      (centrosymmOneTwoMat K n).det = (n : K) + 1 ∧
      tridInvHadamardS (centrosymmOneTwoSeqA K) (centrosymmOneTwoSeqA K) n = Matrix.of 1 ∧
      (∀ i j : Fin n,
        (centrosymmOneTwoMat K n)⁻¹ i j =
          (((min (i : ℕ) (j : ℕ) : ℕ) : K) + 1) *
            ((n : K) - ((max (i : ℕ) (j : ℕ) : ℕ) : K)) /
            ((n : K) + 1)) := by
  have hcs : (centrosymmOneTwoMat K n).IsCentrosymmetric := by
    rw [centrosymmOneTwoMat, isCentrosymmetric_iff_eq_matrixRotate, matrixRotate_tridMat]
    rfl
  have hf : ∀ i : Fin (n + 1),
      leadingMinor (centrosymmOneTwoSeqA K) (centrosymmOneTwoSeqD K)
        (centrosymmOneTwoSeqA K) n i = (i : K) + 1 :=
    centrosymmOneTwo_leadingMinor (K := K) n
  have hg : ∀ i : Fin (n + 1),
      trailingMinor (centrosymmOneTwoSeqA K) (centrosymmOneTwoSeqD K)
        (centrosymmOneTwoSeqA K) n i = (n : K) + 1 - (i : K) := fun i ↦ by
    have hrev : i = i.rev.rev := (Fin.rev_rev i).symm
    rw [hrev, trailingMinor_rev_eq_leadingMinor_of_isCentrosymmetric hcs i.rev, hf, Fin.val_rev]
    have hle : (i : ℕ) + 1 ≤ n + 1 := i.isLt
    rw [Nat.cast_sub hle, ← hrev]
    push_cast
    ring
  have hdet : (centrosymmOneTwoMat K n).det = (n : K) + 1 := by
    rw [centrosymmOneTwoMat, ← leadingMinor_last, hf]
    simp
  have hdet_ne : (centrosymmOneTwoMat K n).det ≠ 0 := by
    rw [hdet]
    have : ((n + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    simpa using this
  have hS : tridInvHadamardS (centrosymmOneTwoSeqA K) (centrosymmOneTwoSeqA K) n = Matrix.of 1 := by
    ext i j
    simp [tridInvHadamardS_apply, negSuperdiag_apply, negSubdiag_apply, centrosymmOneTwoSeqA]
  refine ⟨hcs, hf, hg, hdet, hS, fun i j ↦ ?_⟩
  rw [centrosymmOneTwoMat, tridMat_inv_eq_hadamard_symm _ _ _
    (by simpa [centrosymmOneTwoMat] using hdet_ne), hS, Matrix.hadamard_of_one,
    tridInvHadamardR_apply, hf, hg]
  change (((min (i : ℕ) (j : ℕ) : ℕ) : K) + 1) *
      ((n : K) + 1 - ((max (i : ℕ) (j : ℕ) + 1 : ℕ) : K)) /
      (centrosymmOneTwoMat K n).det = _
  rw [hdet]
  push_cast
  ring

end Example4

/-! ### 5. Example 5: `5 × 5` symmetric tridiagonal matrix and sign-typo witness -/

section Example5

/-- Off-diagonal sequence `[-1, -1, -1, -1]` (`0`-indexed) for Example 5. -/
def ex5SeqB : ℕ → ℚ | 0 => -1 | 1 => -1 | 2 => -1 | 3 => -1 | _ => 0
/-- Main diagonal sequence `[1, 3, 1, 1, 1]` (`0`-indexed) for Example 5. -/
def ex5SeqD : ℕ → ℚ | 0 => 1 | 1 => 3 | 2 => 1 | 3 => 1 | 4 => 1 | _ => 0
/-- The `5 × 5` symmetric tridiagonal matrix `A_5` of Example 5 over `ℚ`. -/
def ex5Mat : Matrix (Fin 5) (Fin 5) ℚ := tridMat ex5SeqB ex5SeqD ex5SeqB 5

/-- Exact `5 × 5` inverse matrix `A_5⁻¹` of Example 5 over `ℚ`. -/
def ex5ExpectedInv : Matrix (Fin 5) (Fin 5) ℚ :=
  Matrix.of fun i j : Fin 5 ↦
    match (i : ℕ), (j : ℕ) with
    | 0, 0 => 3 / 2
    | 0, 1 | 1, 0 => 1 / 2
    | 0, 2 | 2, 0 => 0
    | 0, 3 | 3, 0 => -1 / 2
    | 0, 4 | 4, 0 => -1 / 2
    | 1, 1 => 1 / 2
    | 1, 2 | 2, 1 => 0
    | 1, 3 | 3, 1 => -1 / 2
    | 1, 4 | 4, 1 => -1 / 2
    | 2, 2 => 0
    | 2, 3 | 3, 2 => -1
    | 2, 4 | 4, 2 => -1
    | 3, 3 => -1 / 2
    | 3, 4 | 4, 3 => -1 / 2
    | 4, 4 => 1 / 2
    | _, _ => 0

/-- Printed `5 × 5` candidate inverse matrix on lines 445–453 of `mybibfile.tex` (with typos
`-1` at `(4, 4)`, `+1` at `(5, 3)`, and `-1` at `(5, 4)` instead of `-1/2, -1, -1/2`). -/
def ex5PrintedInv : Matrix (Fin 5) (Fin 5) ℚ :=
  Matrix.of fun i j : Fin 5 ↦
    match (i : ℕ), (j : ℕ) with
    | 3, 3 => -1
    | 4, 2 => 1
    | 4, 3 => -1
    | _, _ => ex5ExpectedInv i j

/-- **Example 5**: verifies `f = [1, 1, 2, 1, -1, -2]`, `g = [-2, -3, -1, 0, 1, 1]` (with
`g_4 = trailingMinor ... 3 = 0`), `Δ = -2`, and `ex5Mat⁻¹ = ex5ExpectedInv`. -/
theorem example5_minors_and_inverse :
    (List.ofFn fun i : Fin 6 ↦ leadingMinor ex5SeqB ex5SeqD ex5SeqB 5 i) =
        [1, 1, 2, 1, -1, -2] ∧
      (List.ofFn fun i : Fin 6 ↦ trailingMinor ex5SeqB ex5SeqD ex5SeqB 5 i) =
        [-2, -3, -1, 0, 1, 1] ∧
      ex5Mat.det = -2 ∧
      ex5Mat⁻¹ = ex5ExpectedInv := by
  have hf0 : leadingMinor ex5SeqB ex5SeqD ex5SeqB 5 0 = 1 := leadingMinor_zero _ _ _ 5
  have hf1 : leadingMinor ex5SeqB ex5SeqD ex5SeqB 5 1 = 1 := by
    rw [show (1 : Fin 6) = ⟨1, by omega⟩ from rfl, leadingMinor_one _ _ _ (by omega)]; rfl
  have hf2 : leadingMinor ex5SeqB ex5SeqD ex5SeqB 5 2 = 2 := by
    rw [show (2 : Fin 6) = ⟨2, by omega⟩ from rfl, leadingMinor_add_two _ _ _ (n := 5) (k := 0)
      (by omega), show (⟨1, by omega⟩ : Fin 6) = 1 from rfl,
      show (⟨0, by omega⟩ : Fin 6) = 0 from rfl, hf1, hf0]
    norm_num [ex5SeqB, ex5SeqD]
  have hf3 : leadingMinor ex5SeqB ex5SeqD ex5SeqB 5 3 = 1 := by
    rw [show (3 : Fin 6) = ⟨3, by omega⟩ from rfl, leadingMinor_add_two _ _ _ (n := 5) (k := 1)
      (by omega), show (⟨2, by omega⟩ : Fin 6) = 2 from rfl,
      show (⟨1, by omega⟩ : Fin 6) = 1 from rfl, hf2, hf1]
    norm_num [ex5SeqB, ex5SeqD]
  have hf4 : leadingMinor ex5SeqB ex5SeqD ex5SeqB 5 4 = -1 := by
    rw [show (4 : Fin 6) = ⟨4, by omega⟩ from rfl, leadingMinor_add_two _ _ _ (n := 5) (k := 2)
      (by omega), show (⟨3, by omega⟩ : Fin 6) = 3 from rfl,
      show (⟨2, by omega⟩ : Fin 6) = 2 from rfl, hf3, hf2]
    norm_num [ex5SeqB, ex5SeqD]
  have hf5 : leadingMinor ex5SeqB ex5SeqD ex5SeqB 5 5 = -2 := by
    rw [show (5 : Fin 6) = ⟨5, by omega⟩ from rfl, leadingMinor_add_two _ _ _ (n := 5) (k := 3)
      (by omega), show (⟨4, by omega⟩ : Fin 6) = 4 from rfl,
      show (⟨3, by omega⟩ : Fin 6) = 3 from rfl, hf4, hf3]
    norm_num [ex5SeqB, ex5SeqD]
  have hdet : ex5Mat.det = -2 := by
    rw [ex5Mat, ← leadingMinor_last]; exact hf5
  have hg5 : trailingMinor ex5SeqB ex5SeqD ex5SeqB 5 5 = 1 := trailingMinor_last _ _ _ 5
  have hg4 : trailingMinor ex5SeqB ex5SeqD ex5SeqB 5 4 = 1 := by
    rw [show (4 : Fin 6) = ⟨4, by omega⟩ from rfl, trailingMinor_pred_last _ _ _ (by omega)]; rfl
  have hg3 : trailingMinor ex5SeqB ex5SeqD ex5SeqB 5 3 = 0 := by
    rw [show (3 : Fin 6) = ⟨3, by omega⟩ from rfl, trailingMinor_rec _ _ _ (n := 5) (k := 3)
      (by omega), show (⟨4, by omega⟩ : Fin 6) = 4 from rfl,
      show (⟨5, by omega⟩ : Fin 6) = 5 from rfl, hg4, hg5]
    norm_num [ex5SeqB, ex5SeqD]
  have hg2 : trailingMinor ex5SeqB ex5SeqD ex5SeqB 5 2 = -1 := by
    rw [show (2 : Fin 6) = ⟨2, by omega⟩ from rfl, trailingMinor_rec _ _ _ (n := 5) (k := 2)
      (by omega), show (⟨3, by omega⟩ : Fin 6) = 3 from rfl,
      show (⟨4, by omega⟩ : Fin 6) = 4 from rfl, hg3, hg4]
    norm_num [ex5SeqB, ex5SeqD]
  have hg1 : trailingMinor ex5SeqB ex5SeqD ex5SeqB 5 1 = -3 := by
    rw [show (1 : Fin 6) = ⟨1, by omega⟩ from rfl, trailingMinor_rec _ _ _ (n := 5) (k := 1)
      (by omega), show (⟨2, by omega⟩ : Fin 6) = 2 from rfl,
      show (⟨3, by omega⟩ : Fin 6) = 3 from rfl, hg2, hg3]
    norm_num [ex5SeqB, ex5SeqD]
  have hg0 : trailingMinor ex5SeqB ex5SeqD ex5SeqB 5 0 = -2 := by
    rw [trailingMinor_zero]; exact hdet
  have hmul : ex5Mat * ex5ExpectedInv = 1 := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_five]
    fin_cases i <;> fin_cases j <;>
      norm_num [ex5Mat, tridMat_apply, ex5SeqB, ex5SeqD, ex5ExpectedInv]
  refine ⟨?_, ?_, hdet, Matrix.inv_eq_right_inv hmul⟩
  · simp [List.ofFn_succ, hf0, hf1, hf2, hf3, hf4, hf5]
  · simp [List.ofFn_succ, hg0, hg1, hg2, hg3, hg4, hg5]

/-- **Example 5 (printed inverse typo witness)**: the printed matrix `ex5PrintedInv` differs
from `ex5Mat⁻¹` at `(4, 4)` (`-1 ≠ -1/2`), `(5, 3)` (`1 ≠ -1`), and `(5, 4)` (`-1 ≠ -1/2`),
and fails `(ex5Mat * ex5PrintedInv) 3 2 = -2 ≠ 0`. -/
theorem example5_printed_matrix_typo_witness :
    ex5PrintedInv 3 3 = -1 ∧ ex5Mat⁻¹ 3 3 = -1 / 2 ∧
      ex5PrintedInv 4 2 = 1 ∧ ex5Mat⁻¹ 4 2 = -1 ∧
      ex5PrintedInv 4 3 = -1 ∧ ex5Mat⁻¹ 4 3 = -1 / 2 ∧
      (ex5Mat * ex5PrintedInv) 3 2 = -2 ∧
      ex5Mat * ex5PrintedInv ≠ 1 := by
  obtain ⟨-, -, -, hinv⟩ := example5_minors_and_inverse
  have hp33 : ex5PrintedInv 3 3 = -1 := by simp [ex5PrintedInv]
  have hinv33 : ex5Mat⁻¹ 3 3 = -1 / 2 := by rw [hinv]; rfl
  have hp42 : ex5PrintedInv 4 2 = 1 := by simp [ex5PrintedInv]
  have hinv42 : ex5Mat⁻¹ 4 2 = -1 := by rw [hinv]; rfl
  have hp43 : ex5PrintedInv 4 3 = -1 := by simp [ex5PrintedInv]
  have hinv43 : ex5Mat⁻¹ 4 3 = -1 / 2 := by rw [hinv]; rfl
  have hprod32 : (ex5Mat * ex5PrintedInv) 3 2 = -2 := by
    rw [Matrix.mul_apply, Fin.sum_univ_five]
    have hm0 : ex5Mat 3 0 = 0 := by simp [ex5Mat, tridMat_apply]
    have hm1 : ex5Mat 3 1 = 0 := by simp [ex5Mat, tridMat_apply]
    have hm2 : ex5Mat 3 2 = -1 := by simp [ex5Mat, tridMat_apply, ex5SeqB]
    have hm3 : ex5Mat 3 3 = 1 := by simp [ex5Mat, tridMat_apply, ex5SeqD]
    have hm4 : ex5Mat 3 4 = -1 := by simp [ex5Mat, tridMat_apply, ex5SeqB]
    have hp2 : ex5PrintedInv 2 2 = 0 := rfl
    have hp3 : ex5PrintedInv 3 2 = -1 := rfl
    have hp4 : ex5PrintedInv 4 2 = 1 := rfl
    change ex5Mat 3 0 * ex5PrintedInv 0 2 + ex5Mat 3 1 * ex5PrintedInv 1 2 +
      ex5Mat 3 2 * ex5PrintedInv 2 2 + ex5Mat 3 3 * ex5PrintedInv 3 2 +
      ex5Mat 3 4 * ex5PrintedInv 4 2 = -2
    simp only [hm0, hm1, hm2, hm3, hm4, hp2, hp3, hp4, zero_mul, zero_add]
    norm_num
  refine ⟨hp33, hinv33, hp42, hinv42, hp43, hinv43, hprod32, fun h1 ↦ ?_⟩
  have h0 := congrFun (congrFun h1 3) 2
  rw [hprod32, Matrix.one_apply] at h0
  norm_num at h0

end Example5

end Papers.arxiv_2208_12843
