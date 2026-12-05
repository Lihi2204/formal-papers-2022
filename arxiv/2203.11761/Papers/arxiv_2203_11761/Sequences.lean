module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Tomislav Došlić, Luka Podrug, "Tilings of a Honeycomb Strip and Higher Order Fibonacci Numbers",
arXiv:2203.11761 (v1), https://arxiv.org/abs/2203.11761. Original paper copyright (c) 2022 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.NumberTheory.Real.SupergoldenRatio

/-!
# Higher-Order Fibonacci Sequences and Related Integer Recurrences

This module defines and develops the basic API for the integer recurrence sequences used in the
enumeration of honeycomb strip tilings from Došlić and Podrug (arXiv:2203.11761v1):

* `tetranacci` (OEIS A000078, $Q_n$): fourth-order Fibonacci numbers with $Q_0 = Q_1 = Q_2 = 0$,
  $Q_3 = 1$, and $Q_{n+4} = Q_{n+3} + Q_{n+2} + Q_{n+1} + Q_n$.
* `tribonacci` (OEIS A000073, $T_n$): third-order Fibonacci numbers with $T_0 = T_1 = 0$,
  $T_2 = 1$, and $T_{n+3} = T_{n+2} + T_{n+1} + T_n$, together with a verification that
  `tribonacci 8 = 24 ≠ 27` (correcting a typographical entry in Table 4 of the source).
* `intTribonacci`: bilateral extension of `tribonacci` to `ℤ` satisfying the universal
  recurrence $T_{z+3} = T_{z+2} + T_{z+1} + T_z$ and backward recurrence
  $T_{z-3} = T_z - T_{z-1} - T_{z-2}$ for all $z \in \mathbb{Z}$, with $T_{-1} = 1$,
  $T_{-2} = -1$, and $T_{-3} = 0$.
* `narayanaCow` (OEIS A000930, $N_n$): Narayana's cows sequence with $N_0 = N_1 = N_2 = 1$
  and $N_{n+3} = N_{n+2} + N_n$, connected to `LinearRecurrence.narayanaRec`.
* `padovan` (OEIS A000931, $P_n$): Padovan sequence with $P_0 = 1$, $P_1 = P_2 = 0$, and
  $P_{n+3} = P_{n+1} + P_n$.

## Main declarations

* `tetranacci`, `tetranacci_add_four`, `tetranacci_pos_of_three_le`.
* `tribonacci`, `tribonacci_add_three`, `tribonacci_eight_ne_twenty_seven`.
* `intTribonacci`, `intTribonacci_ofNat`, `intTribonacci_add_three`, `intTribonacci_sub_three`.
* `narayanaCow`, `narayanaCow_add_three`, `narayanaCow_pos`, `isSolution_narayanaRec_narayanaCow`.
* `padovan`, `padovan_add_three`, `padovan_eq_zero_iff`.

## Source correspondence

* `arXiv:2203.11761v1`:
  * Section 2 (lines 327–336): `tetranacci` ($Q_n$, OEIS A000078).
  * Section 5 (lines 1293–1312): `tribonacci` ($T_n$, OEIS A000073) and
    `tribonacci_eight_ne_twenty_seven`.
  * Section 5 (lines 1440–1455): `narayanaCow` ($N_n$, OEIS A000930) and
    `padovan` ($P_n$, OEIS A000931).
  * Section 6 (lines 1693–1698): `intTribonacci` and bilateral backward recurrence.

## Formalization Notes

* Table 4 (Section 5, line 1308) prints $T_8 = 27$ instead of $T_8 = 24$ (though $T_9 = 44$
  matches $T_6 + T_7 + T_8 = 7 + 13 + 24$). Recorded by `tribonacci_eight` and
  `tribonacci_eight_ne_twenty_seven`.
-/

@[expose] public section

namespace Papers.arxiv_2203_11761

/-! ### 1. Tetranacci numbers (OEIS A000078) -/

/-- The tetranacci sequence (OEIS A000078, $Q_n$):
`tetranacci 0 = 0`, `tetranacci 1 = 0`, `tetranacci 2 = 0`, `tetranacci 3 = 1`, and
`tetranacci (n + 4) =`
`tetranacci (n + 3) + tetranacci (n + 2) + tetranacci (n + 1) + tetranacci n`. -/
def tetranacci : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 1
  | n + 4 => tetranacci (n + 3) + tetranacci (n + 2) + tetranacci (n + 1) + tetranacci n

@[simp]
theorem tetranacci_zero : tetranacci 0 = 0 := rfl

@[simp]
theorem tetranacci_one : tetranacci 1 = 0 := rfl

@[simp]
theorem tetranacci_two : tetranacci 2 = 0 := rfl

@[simp]
theorem tetranacci_three : tetranacci 3 = 1 := rfl

/-- Four-step defining recurrence for `tetranacci`. -/
theorem tetranacci_add_four (n : ℕ) :
    tetranacci (n + 4) =
      tetranacci (n + 3) + tetranacci (n + 2) + tetranacci (n + 1) + tetranacci n := rfl

@[simp]
theorem tetranacci_four : tetranacci 4 = 1 := rfl

@[simp]
theorem tetranacci_five : tetranacci 5 = 2 := rfl

@[simp]
theorem tetranacci_six : tetranacci 6 = 4 := rfl

@[simp]
theorem tetranacci_seven : tetranacci 7 = 8 := rfl

@[simp]
theorem tetranacci_eight : tetranacci 8 = 15 := rfl

@[simp]
theorem tetranacci_nine : tetranacci 9 = 29 := rfl

@[simp]
theorem tetranacci_ten : tetranacci 10 = 56 := rfl

@[simp]
theorem tetranacci_eleven : tetranacci 11 = 108 := rfl

/-- Every tetranacci number `tetranacci n` with `3 ≤ n` is strictly positive. -/
theorem tetranacci_pos_of_three_le {n : ℕ} (hn : 3 ≤ n) : 0 < tetranacci n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm]
  induction m with
  | zero => simp
  | succ k ih =>
    rw [show k + 1 + 3 = k + 4 from rfl, tetranacci_add_four]
    omega

/-! ### 2. Tribonacci numbers (OEIS A000073) -/

/-- The tribonacci sequence (OEIS A000073, $T_n$):
`tribonacci 0 = 0`, `tribonacci 1 = 0`, `tribonacci 2 = 1`, and
`tribonacci (n + 3) = tribonacci (n + 2) + tribonacci (n + 1) + tribonacci n`. -/
def tribonacci : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | n + 3 => tribonacci (n + 2) + tribonacci (n + 1) + tribonacci n

@[simp]
theorem tribonacci_zero : tribonacci 0 = 0 := rfl

@[simp]
theorem tribonacci_one : tribonacci 1 = 0 := rfl

@[simp]
theorem tribonacci_two : tribonacci 2 = 1 := rfl

/-- Three-step defining recurrence for `tribonacci`. -/
theorem tribonacci_add_three (n : ℕ) :
    tribonacci (n + 3) = tribonacci (n + 2) + tribonacci (n + 1) + tribonacci n := rfl

@[simp]
theorem tribonacci_three : tribonacci 3 = 1 := rfl

@[simp]
theorem tribonacci_four : tribonacci 4 = 2 := rfl

@[simp]
theorem tribonacci_five : tribonacci 5 = 4 := rfl

@[simp]
theorem tribonacci_six : tribonacci 6 = 7 := rfl

@[simp]
theorem tribonacci_seven : tribonacci 7 = 13 := rfl

@[simp]
theorem tribonacci_eight : tribonacci 8 = 24 := rfl

@[simp]
theorem tribonacci_nine : tribonacci 9 = 44 := rfl

@[simp]
theorem tribonacci_ten : tribonacci 10 = 81 := rfl

/-- Every tribonacci number `tribonacci n` with `2 ≤ n` is strictly positive. -/
theorem tribonacci_pos_of_two_le {n : ℕ} (hn : 2 ≤ n) : 0 < tribonacci n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm]
  induction m with
  | zero => simp
  | succ k ih =>
    rw [show k + 1 + 2 = k + 3 from rfl, tribonacci_add_three]
    omega

/-- Disproof of the Table 4 typo (`T_8 = 27`) in `arXiv:2203.11761v1`:
`tribonacci 8 = 24 ≠ 27`. -/
theorem tribonacci_eight_ne_twenty_seven : tribonacci 8 ≠ 27 := by
  rw [tribonacci_eight]
  decide

/-! ### 3. Bilateral integer tribonacci numbers -/

/-- Auxiliary negative-index tribonacci values `T_{-(k+1)}` for `k : ℕ`, satisfying
`T_{-1} = 1`, `T_{-2} = -1`, `T_{-3} = 0`, and
`T_{-(k+4)} = T_{-(k+1)} - T_{-(k+2)} - T_{-(k+3)}`. -/
def tribonacciNeg : ℕ → ℤ
  | 0 => 1
  | 1 => -1
  | 2 => 0
  | k + 3 => tribonacciNeg k - tribonacciNeg (k + 1) - tribonacciNeg (k + 2)

/-- Bilateral integer extension of the tribonacci sequence `T_z` for `z : ℤ`, extending
`tribonacci` on `ℕ` via `T_{z-3} = T_z - T_{z-1} - T_{z-2}` so that `T_{-1} = 1`,
`T_{-2} = -1`, and `T_{-3} = 0`. -/
def intTribonacci : ℤ → ℤ
  | Int.ofNat n => tribonacci n
  | Int.negSucc k => tribonacciNeg k

@[simp]
theorem intTribonacci_ofNat (n : ℕ) : intTribonacci (n : ℤ) = tribonacci n := rfl

@[simp]
theorem intTribonacci_zero : intTribonacci 0 = 0 := rfl

@[simp]
theorem intTribonacci_one : intTribonacci 1 = 0 := rfl

@[simp]
theorem intTribonacci_two : intTribonacci 2 = 1 := rfl

@[simp]
theorem intTribonacci_neg_one : intTribonacci (-1) = 1 := by
  change intTribonacci (Int.negSucc 0) = 1
  rfl

@[simp]
theorem intTribonacci_neg_two : intTribonacci (-2) = -1 := by
  change intTribonacci (Int.negSucc 1) = -1
  rfl

@[simp]
theorem intTribonacci_neg_three : intTribonacci (-3) = 0 := by
  change intTribonacci (Int.negSucc 2) = 0
  rfl

private theorem intTribonacci_negSucc (k : ℕ) :
    intTribonacci (Int.negSucc k) = tribonacciNeg k := rfl

/-- Universal bilateral forward recurrence for `intTribonacci`:
`intTribonacci (z + 3) = intTribonacci (z + 2) + intTribonacci (z + 1) + intTribonacci z`
for all `z : ℤ`. -/
theorem intTribonacci_add_three (z : ℤ) :
    intTribonacci (z + 3) = intTribonacci (z + 2) + intTribonacci (z + 1) + intTribonacci z := by
  rcases z with n | k
  · change intTribonacci ((n + 3 : ℕ) : ℤ) =
        intTribonacci ((n + 2 : ℕ) : ℤ) + intTribonacci ((n + 1 : ℕ) : ℤ) + intTribonacci (n : ℤ)
    simp only [intTribonacci_ofNat]
    exact_mod_cast tribonacci_add_three n
  · match k with
    | 0 => simp [show Int.negSucc 0 = (-1 : ℤ) from rfl]
    | 1 => simp [show Int.negSucc 1 = (-2 : ℤ) from rfl]
    | 2 => simp [show Int.negSucc 2 = (-3 : ℤ) from rfl]
    | m + 3 =>
      have h1 : Int.negSucc (m + 3) + 1 = Int.negSucc (m + 2) := by omega
      have h2 : Int.negSucc (m + 3) + 2 = Int.negSucc (m + 1) := by omega
      have h3 : Int.negSucc (m + 3) + 3 = Int.negSucc m := by omega
      rw [h1, h2, h3]
      simp only [intTribonacci_negSucc, tribonacciNeg]
      ring

/-- Universal bilateral backward recurrence for `intTribonacci`:
`intTribonacci (z - 3) = intTribonacci z - intTribonacci (z - 1) - intTribonacci (z - 2)`
for all `z : ℤ`. -/
theorem intTribonacci_sub_three (z : ℤ) :
    intTribonacci (z - 3) = intTribonacci z - intTribonacci (z - 1) - intTribonacci (z - 2) := by
  have h := intTribonacci_add_three (z - 3)
  have h0 : z - 3 + 3 = z := by omega
  have h1 : z - 3 + 1 = z - 2 := by omega
  have h2 : z - 3 + 2 = z - 1 := by omega
  rw [h0, h1, h2] at h
  linarith

/-! ### 4. Narayana's cows sequence (OEIS A000930) -/

/-- Narayana's cows sequence (OEIS A000930, $N_n$):
`narayanaCow 0 = 1`, `narayanaCow 1 = 1`, `narayanaCow 2 = 1`, and
`narayanaCow (n + 3) = narayanaCow (n + 2) + narayanaCow n`. -/
def narayanaCow : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | n + 3 => narayanaCow (n + 2) + narayanaCow n

@[simp]
theorem narayanaCow_zero : narayanaCow 0 = 1 := rfl

@[simp]
theorem narayanaCow_one : narayanaCow 1 = 1 := rfl

@[simp]
theorem narayanaCow_two : narayanaCow 2 = 1 := rfl

/-- Three-step defining recurrence for `narayanaCow`. -/
theorem narayanaCow_add_three (n : ℕ) :
    narayanaCow (n + 3) = narayanaCow (n + 2) + narayanaCow n := rfl

@[simp]
theorem narayanaCow_three : narayanaCow 3 = 2 := rfl

@[simp]
theorem narayanaCow_four : narayanaCow 4 = 3 := rfl

@[simp]
theorem narayanaCow_five : narayanaCow 5 = 4 := rfl

@[simp]
theorem narayanaCow_six : narayanaCow 6 = 6 := rfl

@[simp]
theorem narayanaCow_seven : narayanaCow 7 = 9 := rfl

@[simp]
theorem narayanaCow_eight : narayanaCow 8 = 13 := rfl

/-- Every term of Narayana's cows sequence is strictly positive. -/
theorem narayanaCow_pos (n : ℕ) : 0 < narayanaCow n := by
  induction n using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => simp
    | 1 => simp
    | 2 => simp
    | m + 3 =>
      rw [narayanaCow_add_three]
      have hm := ih m (by omega)
      omega

/-- `narayanaCow` is a solution of `LinearRecurrence.narayanaRec ℕ`. -/
theorem isSolution_narayanaRec_narayanaCow :
    (LinearRecurrence.narayanaRec ℕ).IsSolution narayanaCow :=
  (LinearRecurrence.isSolution_narayanaRec_iff narayanaCow).mpr narayanaCow_add_three

/-! ### 5. Padovan sequence (OEIS A000931) -/

/-- The Padovan sequence (OEIS A000931, $P_n$):
`padovan 0 = 1`, `padovan 1 = 0`, `padovan 2 = 0`, and
`padovan (n + 3) = padovan (n + 1) + padovan n`. -/
def padovan : ℕ → ℕ
  | 0 => 1
  | 1 => 0
  | 2 => 0
  | n + 3 => padovan (n + 1) + padovan n

@[simp]
theorem padovan_zero : padovan 0 = 1 := rfl

@[simp]
theorem padovan_one : padovan 1 = 0 := rfl

@[simp]
theorem padovan_two : padovan 2 = 0 := rfl

/-- Three-step defining recurrence for `padovan`. -/
theorem padovan_add_three (n : ℕ) :
    padovan (n + 3) = padovan (n + 1) + padovan n := rfl

@[simp]
theorem padovan_three : padovan 3 = 1 := rfl

@[simp]
theorem padovan_four : padovan 4 = 0 := rfl

@[simp]
theorem padovan_five : padovan 5 = 1 := rfl

@[simp]
theorem padovan_six : padovan 6 = 1 := rfl

@[simp]
theorem padovan_seven : padovan 7 = 1 := rfl

@[simp]
theorem padovan_eight : padovan 8 = 2 := rfl

@[simp]
theorem padovan_nine : padovan 9 = 2 := rfl

@[simp]
theorem padovan_ten : padovan 10 = 3 := rfl

@[simp]
theorem padovan_eleven : padovan 11 = 4 := rfl

/-- Every Padovan number `padovan n` with `5 ≤ n` is strictly positive. -/
theorem padovan_pos_of_five_le {n : ℕ} (hn : 5 ≤ n) : 0 < padovan n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm]
  induction m using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => simp
    | 1 => simp
    | 2 => simp
    | k' + 3 =>
      rw [show k' + 3 + 5 = (k' + 5) + 3 from by omega, padovan_add_three]
      have hk := ih k' (by omega)
      omega

/-- `padovan n = 0` holds if and only if `n = 1`, `n = 2`, or `n = 4`. -/
theorem padovan_eq_zero_iff (n : ℕ) : padovan n = 0 ↔ n = 1 ∨ n = 2 ∨ n = 4 := by
  constructor
  · intro hn
    match n with
    | 0 => simp at hn
    | 1 => exact Or.inl rfl
    | 2 => exact Or.inr (Or.inl rfl)
    | 3 => simp at hn
    | 4 => exact Or.inr (Or.inr rfl)
    | m + 5 => exact absurd hn (padovan_pos_of_five_le (by omega)).ne'
  · rintro (rfl | rfl | rfl) <;> rfl

/-- `0 < padovan n` holds if and only if `n ≠ 1 ∧ n ≠ 2 ∧ n ≠ 4`. -/
theorem padovan_pos_iff (n : ℕ) : 0 < padovan n ↔ n ≠ 1 ∧ n ≠ 2 ∧ n ≠ 4 := by
  rw [Nat.pos_iff_ne_zero, ne_eq, padovan_eq_zero_iff]
  tauto

end Papers.arxiv_2203_11761
