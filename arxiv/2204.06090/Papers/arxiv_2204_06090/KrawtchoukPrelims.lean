module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rupert Li, "Unique Optima of the Delsarte
   Linear Program", arXiv:2204.06090, https://arxiv.org/abs/2204.06090, DOI:
   https://doi.org/10.1007/s10623-023-01191-y. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Krawtchouk.Binary

/-!
# Preliminaries of the Krawtchouk Polynomials

Formalization of Section 2 of Rupert Li, "Unique Optima of the Delsarte Linear Program"
(`arXiv:2204.06090`), recalling the binary Krawtchouk identities, orthogonality, matrix involution,
linear independence, column sums, recurrences, and interior maximum bound in integer, real, and
`Fin (n + 1)` forms under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2204.06090».krawtchouk_reciprocity`,
  `Papers.«arxiv-2204.06090».krawtchouk_reciprocity_real`
- `Papers.«arxiv-2204.06090».krawtchouk_basic_properties`
- `Papers.«arxiv-2204.06090».krawtchouk_orthogonality`,
  `Papers.«arxiv-2204.06090».krawtchouk_coeff_recovery`
- `Papers.«arxiv-2204.06090».krawtchouk_matrix_sq`,
  `Papers.«arxiv-2204.06090».linearIndependent_krawtchouk_rows`
- `Papers.«arxiv-2204.06090».krawtchouk_column_sum_zero`
- `Papers.«arxiv-2204.06090».krawtchouk_three_term_recurrence`,
  `Papers.«arxiv-2204.06090».krawtchouk_three_term_recurrence_zero`
- `Papers.«arxiv-2204.06090».krawtchouk_recurrence`
- `Papers.«arxiv-2204.06090».krawtchouk_extension`
- `Papers.«arxiv-2204.06090».krawtchouk_bound_one_pred`

## Additional declarations

- Basic evaluations and reflections: `krawtchouk_zero`, `krawtchouk_zero_real`,
  `krawtchouk_eval_zero`, `krawtchouk_eval_zero_real`, `krawtchouk_one`, `krawtchouk_one_real`,
  `krawtchouk_eval_one`, `krawtchouk_eval_one_real`, `krawtchouk_sub_left`,
  `krawtchouk_sub_left_real`, `krawtchouk_sub_right`, `krawtchouk_sub_right_real`,
  `krawtchouk_self_top`, `krawtchouk_self_top_real`, `krawtchouk_eval_self`,
  `krawtchouk_eval_self_real`, `krawtchouk_pred_left`, `krawtchouk_pred_left_real`,
  `krawtchouk_gt`, `krawtchouk_gt_real`.
- Orthogonality, involution, linear independence, and column sums:
  `krawtchouk_orthogonality_int`, `krawtchouk_orthogonality_fin`,
  `krawtchouk_coeff_recovery_fin`, `sum_krawtchouk_mul_krawtchouk`,
  `sum_krawtchouk_mul_krawtchouk_real`, `linearIndependent_krawtchouk_cols`,
  `krawtchouk_column_sum_zero_real`, `krawtchouk_column_sum_zero_fin`.
- Recurrences and bounds: `krawtchouk_three_term_recurrence_real`, `krawtchouk_recurrence_real`,
  `krawtchouk_recurrence_succ_real`, `krawtchouk_extension_real`, `krawtchouk_ge_eval_one`.
-/

public section

namespace Papers.arxiv_2204_06090

open Finset

/-! ### Reciprocity and Basic Properties -/

section ReciprocityAndBasic

/-- MacWilliams reciprocity for binary Krawtchouk polynomials (Lemma 2.1): for `i ≤ n` and
`j ≤ n`, `\binom{n}{i} K_j(i; n) = \binom{n}{j} K_i(j; n)`. -/
theorem krawtchouk_reciprocity {n i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) :
    (n.choose i : ℤ) * TauCeti.krawtchouk 2 n j i =
      (n.choose j : ℤ) * TauCeti.krawtchouk 2 n i j :=
  Krawtchouk.tauCeti_two_reciprocity hj hi

/-- Real-valued MacWilliams reciprocity for binary Krawtchouk polynomials: for `i ≤ n` and
`j ≤ n`, `\binom{n}{i} K_j(i; n) = \binom{n}{j} K_i(j; n)`. -/
theorem krawtchouk_reciprocity_real {n i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) :
    (n.choose i : ℝ) * (TauCeti.krawtchouk 2 n j i : ℝ) =
      (n.choose j : ℝ) * (TauCeti.krawtchouk 2 n i j : ℝ) := by
  exact_mod_cast krawtchouk_reciprocity hi hj

/-- Basic properties of binary Krawtchouk polynomials (Lemma 2.2): for all `i ≤ n` and `j ≤ n`,
(1) `K_0(i) = 1`, (2) `K_j(0) = \binom{n}{j}`, (3) `K_{n-j}(i) = (-1)^i K_j(i)`, and
(4) `K_j(n-i) = (-1)^j K_j(i)`. -/
theorem krawtchouk_basic_properties {n i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) :
    TauCeti.krawtchouk 2 n 0 i = 1 ∧
      TauCeti.krawtchouk 2 n j 0 = (n.choose j : ℤ) ∧
      TauCeti.krawtchouk 2 n (n - j) i = (-1 : ℤ) ^ i * TauCeti.krawtchouk 2 n j i ∧
      TauCeti.krawtchouk 2 n j (n - i) = (-1 : ℤ) ^ j * TauCeti.krawtchouk 2 n j i :=
  ⟨Krawtchouk.tauCeti_two_zero n i, Krawtchouk.tauCeti_two_eval_zero n j,
    Krawtchouk.tauCeti_two_sub_left hj hi, Krawtchouk.tauCeti_two_sub_right hi⟩

/-- Degree-zero evaluation `K_0(i; n) = 1` in `ℤ`. -/
theorem krawtchouk_zero (n i : ℕ) : TauCeti.krawtchouk 2 n 0 i = 1 :=
  Krawtchouk.tauCeti_two_zero n i

/-- Degree-zero evaluation `K_0(i; n) = 1` in `ℝ`. -/
theorem krawtchouk_zero_real (n i : ℕ) : (TauCeti.krawtchouk 2 n 0 i : ℝ) = 1 := by
  simp

/-- Weight-zero evaluation `K_j(0; n) = \binom{n}{j}` in `ℤ`. -/
theorem krawtchouk_eval_zero (n j : ℕ) : TauCeti.krawtchouk 2 n j 0 = (n.choose j : ℤ) :=
  Krawtchouk.tauCeti_two_eval_zero n j

/-- Weight-zero evaluation `K_j(0; n) = \binom{n}{j}` in `ℝ`. -/
theorem krawtchouk_eval_zero_real (n j : ℕ) :
    (TauCeti.krawtchouk 2 n j 0 : ℝ) = (n.choose j : ℝ) := by
  simp

/-- Degree-one evaluation `K_1(i; n) = n - 2i` in `ℤ` for `i ≤ n`. -/
theorem krawtchouk_one {n i : ℕ} (hi : i ≤ n) :
    TauCeti.krawtchouk 2 n 1 i = (n : ℤ) - 2 * (i : ℤ) :=
  Krawtchouk.tauCeti_two_one hi

/-- Degree-one evaluation `K_1(i; n) = n - 2i` in `ℝ` for `i ≤ n`. -/
theorem krawtchouk_one_real {n i : ℕ} (hi : i ≤ n) :
    (TauCeti.krawtchouk 2 n 1 i : ℝ) = (n : ℝ) - 2 * (i : ℝ) := by
  exact_mod_cast Krawtchouk.tauCeti_two_one hi

/-- Weight-one evaluation `n K_j(1; n) = \binom{n}{j}(n - 2j)` in `ℤ` for `j ≤ n`. -/
theorem krawtchouk_eval_one {n j : ℕ} (hj : j ≤ n) :
    (n : ℤ) * TauCeti.krawtchouk 2 n j 1 = (n.choose j : ℤ) * ((n : ℤ) - 2 * (j : ℤ)) :=
  Krawtchouk.tauCeti_two_eval_one hj

/-- Weight-one evaluation `K_j(1; n) = \binom{n}{j}((n - 2j)/n)` in `ℝ` for `j ≤ n`, `n ≠ 0`. -/
theorem krawtchouk_eval_one_real {n j : ℕ} (hj : j ≤ n) (hn : n ≠ 0) :
    (TauCeti.krawtchouk 2 n j 1 : ℝ) =
      (n.choose j : ℝ) * (((n : ℝ) - 2 * (j : ℝ)) / (n : ℝ)) := by
  rw [Krawtchouk.tauCeti_two_eval_one_div (K := ℝ) hj hn, mul_div_assoc]

/-- Degree reflection `K_{n-j}(i; n) = (-1)^i K_j(i; n)` in `ℤ` for `i ≤ n`, `j ≤ n`. -/
theorem krawtchouk_sub_left {n i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) :
    TauCeti.krawtchouk 2 n (n - j) i = (-1 : ℤ) ^ i * TauCeti.krawtchouk 2 n j i :=
  Krawtchouk.tauCeti_two_sub_left hj hi

/-- Degree reflection `K_{n-j}(i; n) = (-1)^i K_j(i; n)` in `ℝ` for `i ≤ n`, `j ≤ n`. -/
theorem krawtchouk_sub_left_real {n i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) :
    (TauCeti.krawtchouk 2 n (n - j) i : ℝ) =
      (-1 : ℝ) ^ i * (TauCeti.krawtchouk 2 n j i : ℝ) := by
  exact_mod_cast Krawtchouk.tauCeti_two_sub_left hj hi

/-- Weight reflection `K_j(n-i; n) = (-1)^j K_j(i; n)` in `ℤ` for `i ≤ n`. -/
theorem krawtchouk_sub_right {n i j : ℕ} (hi : i ≤ n) :
    TauCeti.krawtchouk 2 n j (n - i) = (-1 : ℤ) ^ j * TauCeti.krawtchouk 2 n j i :=
  Krawtchouk.tauCeti_two_sub_right hi

/-- Weight reflection `K_j(n-i; n) = (-1)^j K_j(i; n)` in `ℝ` for `i ≤ n`. -/
theorem krawtchouk_sub_right_real {n i j : ℕ} (hi : i ≤ n) :
    (TauCeti.krawtchouk 2 n j (n - i) : ℝ) =
      (-1 : ℝ) ^ j * (TauCeti.krawtchouk 2 n j i : ℝ) := by
  exact_mod_cast Krawtchouk.tauCeti_two_sub_right hi

/-- Top-degree evaluation `K_n(i; n) = (-1)^i` in `ℤ` for `i ≤ n`. -/
theorem krawtchouk_self_top {n i : ℕ} (hi : i ≤ n) :
    TauCeti.krawtchouk 2 n n i = (-1 : ℤ) ^ i :=
  Krawtchouk.tauCeti_two_self_top hi

/-- Top-degree evaluation `K_n(i; n) = (-1)^i` in `ℝ` for `i ≤ n`. -/
theorem krawtchouk_self_top_real {n i : ℕ} (hi : i ≤ n) :
    (TauCeti.krawtchouk 2 n n i : ℝ) = (-1 : ℝ) ^ i := by
  exact_mod_cast Krawtchouk.tauCeti_two_self_top hi

/-- Full-weight evaluation `K_j(n; n) = (-1)^j \binom{n}{j}` in `ℤ`. -/
theorem krawtchouk_eval_self (n j : ℕ) :
    TauCeti.krawtchouk 2 n j n = (-1 : ℤ) ^ j * (n.choose j : ℤ) :=
  Krawtchouk.tauCeti_two_eval_self n j

/-- Full-weight evaluation `K_j(n; n) = (-1)^j \binom{n}{j}` in `ℝ`. -/
theorem krawtchouk_eval_self_real (n j : ℕ) :
    (TauCeti.krawtchouk 2 n j n : ℝ) = (-1 : ℝ) ^ j * (n.choose j : ℝ) := by
  exact_mod_cast Krawtchouk.tauCeti_two_eval_self n j

/-- Penultimate-degree evaluation `K_{n-1}(i; n) = (-1)^i (n - 2i)` in `ℤ` for `1 ≤ n`,
`i ≤ n`. -/
theorem krawtchouk_pred_left {n i : ℕ} (hn : 1 ≤ n) (hi : i ≤ n) :
    TauCeti.krawtchouk 2 n (n - 1) i = (-1 : ℤ) ^ i * ((n : ℤ) - 2 * (i : ℤ)) :=
  Krawtchouk.tauCeti_two_pred_left hn hi

/-- Penultimate-degree evaluation `K_{n-1}(i; n) = (-1)^i (n - 2i)` in `ℝ` for `1 ≤ n`,
`i ≤ n`. -/
theorem krawtchouk_pred_left_real {n i : ℕ} (hn : 1 ≤ n) (hi : i ≤ n) :
    (TauCeti.krawtchouk 2 n (n - 1) i : ℝ) = (-1 : ℝ) ^ i * ((n : ℝ) - 2 * (i : ℝ)) := by
  exact_mod_cast Krawtchouk.tauCeti_two_pred_left hn hi

/-- Vanishing above ambient length `K_j(i; n) = 0` in `ℤ` for `i ≤ n < j`. -/
theorem krawtchouk_gt {n j i : ℕ} (hi : i ≤ n) (hj : n < j) :
    TauCeti.krawtchouk 2 n j i = 0 :=
  Krawtchouk.tauCeti_two_gt hi hj

/-- Vanishing above ambient length `K_j(i; n) = 0` in `ℝ` for `i ≤ n < j`. -/
theorem krawtchouk_gt_real {n j i : ℕ} (hi : i ≤ n) (hj : n < j) :
    (TauCeti.krawtchouk 2 n j i : ℝ) = 0 := by
  exact_mod_cast Krawtchouk.tauCeti_two_gt hi hj

end ReciprocityAndBasic

/-! ### Orthogonality, Matrix Involution, Linear Independence, and Column Sums -/

section OrthogonalityAndColumns

/-- Orthogonality of binary Krawtchouk polynomials (Lemma 2.3): for `j ≤ n` and `k ≤ n`,
`(1 / 2^n) \sum_{i=0}^n \binom{n}{i} K_j(i) K_k(i) = \binom{n}{j} \delta_{jk}`. -/
theorem krawtchouk_orthogonality {n j k : ℕ} (hj : j ≤ n) (hk : k ≤ n) :
    (1 / (2 : ℝ) ^ n) * ∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℝ) * (TauCeti.krawtchouk 2 n j i : ℝ) *
          (TauCeti.krawtchouk 2 n k i : ℝ) =
      if j = k then (n.choose j : ℝ) else 0 := by
  have hZ := congrArg (Int.cast (R := ℝ)) (Krawtchouk.tauCeti_two_orthogonality hj hk)
  push_cast at hZ
  have h2 : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  rw [one_div, inv_mul_eq_iff_eq_mul₀ h2]
  split_ifs at hZ ⊢ with hjk
  · simpa [hjk] using hZ
  · simpa [hjk] using hZ

/-- Integer orthogonality of binary Krawtchouk polynomials for `j ≤ n`, `k ≤ n`. -/
theorem krawtchouk_orthogonality_int {n j k : ℕ} (hj : j ≤ n) (hk : k ≤ n) :
    (∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℤ) * TauCeti.krawtchouk 2 n j i * TauCeti.krawtchouk 2 n k i) =
      if j = k then (2 : ℤ) ^ n * (n.choose j : ℤ) else 0 :=
  Krawtchouk.tauCeti_two_orthogonality hj hk

/-- `Fin (n + 1)` real orthogonality of binary Krawtchouk polynomials. -/
theorem krawtchouk_orthogonality_fin (n : ℕ) (j k : Fin (n + 1)) :
    (1 / (2 : ℝ) ^ n) * ∑ i : Fin (n + 1),
        (n.choose (i : ℕ) : ℝ) * (TauCeti.krawtchouk 2 n (j : ℕ) (i : ℕ) : ℝ) *
          (TauCeti.krawtchouk 2 n (k : ℕ) (i : ℕ) : ℝ) =
      if j = k then (n.choose (j : ℕ) : ℝ) else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun i ↦
    (n.choose i : ℝ) * (TauCeti.krawtchouk 2 n (j : ℕ) i : ℝ) *
      (TauCeti.krawtchouk 2 n (k : ℕ) i : ℝ)) (n + 1)]
  rw [krawtchouk_orthogonality (Nat.lt_succ_iff.mp j.isLt) (Nat.lt_succ_iff.mp k.isLt)]
  by_cases hjk : j = k
  · subst hjk; simp
  · have hjne : (j : ℕ) ≠ (k : ℕ) := Fin.val_ne_of_ne hjk
    simp [hjk, hjne]

/-- Coefficient recovery for a linear combination of Krawtchouk polynomials: if
`v i = \sum_{k=0}^n b_k K_k(i; n)` for `0 ≤ i ≤ n`, then
`(1 / 2^n) \sum_{i=0}^n \binom{n}{i} v_i K_j(i; n) = \binom{n}{j} b_j` for `j ≤ n`. -/
theorem krawtchouk_coeff_recovery {n j : ℕ} (hj : j ≤ n) (v b : ℕ → ℝ)
    (hv : ∀ i ≤ n, v i = ∑ k ∈ Finset.range (n + 1), b k * (TauCeti.krawtchouk 2 n k i : ℝ)) :
    (1 / (2 : ℝ) ^ n) * ∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℝ) * v i * (TauCeti.krawtchouk 2 n j i : ℝ) =
      (n.choose j : ℝ) * b j := by
  have hsum :
      ∑ i ∈ Finset.range (n + 1),
          (n.choose i : ℝ) * v i * (TauCeti.krawtchouk 2 n j i : ℝ) =
        ∑ k ∈ Finset.range (n + 1), b k * ∑ i ∈ Finset.range (n + 1),
          (n.choose i : ℝ) * (TauCeti.krawtchouk 2 n k i : ℝ) *
            (TauCeti.krawtchouk 2 n j i : ℝ) := by
    calc
      ∑ i ∈ Finset.range (n + 1),
          (n.choose i : ℝ) * v i * (TauCeti.krawtchouk 2 n j i : ℝ)
        = ∑ i ∈ Finset.range (n + 1),
            (n.choose i : ℝ) *
              (∑ k ∈ Finset.range (n + 1), b k * (TauCeti.krawtchouk 2 n k i : ℝ)) *
              (TauCeti.krawtchouk 2 n j i : ℝ) := by
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            rw [hv i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
      _ = ∑ i ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
            b k * ((n.choose i : ℝ) * (TauCeti.krawtchouk 2 n k i : ℝ) *
              (TauCeti.krawtchouk 2 n j i : ℝ)) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ = ∑ k ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (n + 1),
            b k * ((n.choose i : ℝ) * (TauCeti.krawtchouk 2 n k i : ℝ) *
              (TauCeti.krawtchouk 2 n j i : ℝ)) := Finset.sum_comm
      _ = ∑ k ∈ Finset.range (n + 1), b k * ∑ i ∈ Finset.range (n + 1),
            (n.choose i : ℝ) * (TauCeti.krawtchouk 2 n k i : ℝ) *
              (TauCeti.krawtchouk 2 n j i : ℝ) := by
            refine Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum _ _ _).symm
  rw [hsum, Finset.mul_sum]
  have hterm :
      ∑ k ∈ Finset.range (n + 1), (1 / (2 : ℝ) ^ n) * (b k * ∑ i ∈ Finset.range (n + 1),
          (n.choose i : ℝ) * (TauCeti.krawtchouk 2 n k i : ℝ) *
            (TauCeti.krawtchouk 2 n j i : ℝ)) =
        ∑ k ∈ Finset.range (n + 1),
          if k = j then b k * (n.choose k : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [mul_left_comm, krawtchouk_orthogonality hk_le hj]
    split_ifs <;> simp
  rw [hterm, Finset.sum_ite_eq' (Finset.range (n + 1)) j (fun k ↦ b k * (n.choose k : ℝ))]
  simp [Nat.lt_succ_of_le hj, mul_comm]

/-- `Fin (n + 1)` coefficient recovery for a linear combination of Krawtchouk polynomials. -/
theorem krawtchouk_coeff_recovery_fin {n : ℕ} (v b : Fin (n + 1) → ℝ)
    (hv : ∀ i : Fin (n + 1),
      v i = ∑ k : Fin (n + 1), b k * (TauCeti.krawtchouk 2 n (k : ℕ) (i : ℕ) : ℝ))
    (j : Fin (n + 1)) :
    (1 / (2 : ℝ) ^ n) * ∑ i : Fin (n + 1),
        (n.choose (i : ℕ) : ℝ) * v i * (TauCeti.krawtchouk 2 n (j : ℕ) (i : ℕ) : ℝ) =
      (n.choose (j : ℕ) : ℝ) * b j := by
  let vN : ℕ → ℝ := fun i ↦ if hi : i ≤ n then v ⟨i, Nat.lt_succ_of_le hi⟩ else 0
  let bN : ℕ → ℝ := fun k ↦ if hk : k ≤ n then b ⟨k, Nat.lt_succ_of_le hk⟩ else 0
  have hvN : ∀ i ≤ n,
      vN i = ∑ k ∈ Finset.range (n + 1), bN k * (TauCeti.krawtchouk 2 n k i : ℝ) := by
    intro i hi
    simp only [vN, hi, ↓reduceDIte, hv ⟨i, Nat.lt_succ_of_le hi⟩]
    calc
      (∑ k : Fin (n + 1), b k * (TauCeti.krawtchouk 2 n (k : ℕ) i : ℝ))
        = ∑ k : Fin (n + 1), bN (k : ℕ) * (TauCeti.krawtchouk 2 n (k : ℕ) i : ℝ) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            have hk_le : (k : ℕ) ≤ n := Nat.lt_succ_iff.mp k.isLt
            simp [bN, hk_le]
      _ = ∑ k ∈ Finset.range (n + 1), bN k * (TauCeti.krawtchouk 2 n k i : ℝ) :=
            Fin.sum_univ_eq_sum_range (fun k ↦ bN k * (TauCeti.krawtchouk 2 n k i : ℝ)) (n + 1)
  have hrec := krawtchouk_coeff_recovery (Nat.lt_succ_iff.mp j.isLt) vN bN hvN
  have hj_le : (j : ℕ) ≤ n := Nat.lt_succ_iff.mp j.isLt
  simp only [bN, hj_le, ↓reduceDIte, Fin.eta] at hrec
  calc
    (1 / (2 : ℝ) ^ n) * ∑ i : Fin (n + 1),
        (n.choose (i : ℕ) : ℝ) * v i * (TauCeti.krawtchouk 2 n (j : ℕ) (i : ℕ) : ℝ)
      = (1 / (2 : ℝ) ^ n) * ∑ i : Fin (n + 1),
          (n.choose (i : ℕ) : ℝ) * vN (i : ℕ) *
            (TauCeti.krawtchouk 2 n (j : ℕ) (i : ℕ) : ℝ) := by
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hi_le : (i : ℕ) ≤ n := Nat.lt_succ_iff.mp i.isLt
          simp [vN, hi_le]
    _ = (1 / (2 : ℝ) ^ n) * ∑ i ∈ Finset.range (n + 1),
          (n.choose i : ℝ) * vN i * (TauCeti.krawtchouk 2 n (j : ℕ) i : ℝ) := by
          rw [Fin.sum_univ_eq_sum_range (fun i ↦
            (n.choose i : ℝ) * vN i * (TauCeti.krawtchouk 2 n (j : ℕ) i : ℝ)) (n + 1)]
    _ = (n.choose (j : ℕ) : ℝ) * b j := hrec

/-- Matrix involution identity `K^2 = 2^n I` over `ℝ` for the binary Krawtchouk matrix. -/
theorem krawtchouk_matrix_sq (n : ℕ) :
    (Krawtchouk.matrix (1 : ℝ) 1 1 n) ^ 2 =
      (2 : ℝ) ^ n • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) := by
  rw [sq, Krawtchouk.matrix_one_one_one_sq (R := ℝ) n]

/-- Entrywise involution identity `\sum_{k=0}^n K_j(k; n) K_k(i; n) = 2^n \delta_{ji}` in `ℤ`. -/
theorem sum_krawtchouk_mul_krawtchouk {n j i : ℕ} (hj : j ≤ n) (hi : i ≤ n) :
    (∑ k ∈ Finset.range (n + 1), TauCeti.krawtchouk 2 n j k * TauCeti.krawtchouk 2 n k i) =
      if j = i then (2 : ℤ) ^ n else 0 :=
  Krawtchouk.sum_tauCeti_two_mul_tauCeti_two hj hi

/-- Entrywise involution identity `\sum_{k=0}^n K_j(k; n) K_k(i; n) = 2^n \delta_{ji}` in `ℝ`. -/
theorem sum_krawtchouk_mul_krawtchouk_real {n j i : ℕ} (hj : j ≤ n) (hi : i ≤ n) :
    (∑ k ∈ Finset.range (n + 1),
        (TauCeti.krawtchouk 2 n j k : ℝ) * (TauCeti.krawtchouk 2 n k i : ℝ)) =
      if j = i then (2 : ℝ) ^ n else 0 := by
  have hZ := congrArg (Int.cast (R := ℝ)) (Krawtchouk.sum_tauCeti_two_mul_tauCeti_two hj hi)
  push_cast at hZ
  split_ifs at hZ ⊢ with hji
  · simpa [hji] using hZ
  · simpa [hji] using hZ

/-- Linear independence of the rows `K_j = (K_j(0), ..., K_j(n))` of the binary Krawtchouk
matrix over `ℝ`. -/
theorem linearIndependent_krawtchouk_rows (n : ℕ) :
    LinearIndependent ℝ
      (fun j i : Fin (n + 1) ↦ (TauCeti.krawtchouk 2 n (j : ℕ) (i : ℕ) : ℝ)) := by
  rw [Fintype.linearIndependent_iff]
  intro b hb j
  have hb0 := Krawtchouk.eq_zero_of_sum_tauCeti_two_eq_zero (K := ℝ) fun i ↦ by
    have h := congrFun hb i
    simpa [Finset.sum_apply, smul_eq_mul] using h
  exact congrFun hb0 j

/-- Linear independence of the columns of the binary Krawtchouk matrix over `ℝ`. -/
theorem linearIndependent_krawtchouk_cols (n : ℕ) :
    LinearIndependent ℝ
      (fun i j : Fin (n + 1) ↦ (TauCeti.krawtchouk 2 n (j : ℕ) (i : ℕ) : ℝ)) := by
  rw [Fintype.linearIndependent_iff]
  intro a ha i
  have ha0 := Krawtchouk.eq_zero_of_sum_tauCeti_two_arg_eq_zero (K := ℝ) fun j ↦ by
    have h := congrFun ha j
    simpa [Finset.sum_apply, smul_eq_mul] using h
  exact congrFun ha0 i

/-- Column sum of the binary Krawtchouk matrix (Lemma 2.4): for `i ≤ n`,
`\sum_{j=0}^n K_j(i; n) = 2^n` if `i = 0` and `0` otherwise. -/
theorem krawtchouk_column_sum_zero {n i : ℕ} (hi : i ≤ n) :
    ∑ j ∈ Finset.range (n + 1), TauCeti.krawtchouk 2 n j i =
      if i = 0 then (2 : ℤ) ^ n else 0 :=
  Krawtchouk.sum_tauCeti_two_col hi

/-- Real column sum of the binary Krawtchouk matrix: for `i ≤ n`,
`\sum_{j=0}^n K_j(i; n) = 2^n` if `i = 0` and `0` otherwise. -/
theorem krawtchouk_column_sum_zero_real {n i : ℕ} (hi : i ≤ n) :
    ∑ j ∈ Finset.range (n + 1), (TauCeti.krawtchouk 2 n j i : ℝ) =
      if i = 0 then (2 : ℝ) ^ n else 0 := by
  have hZ := congrArg (Int.cast (R := ℝ)) (Krawtchouk.sum_tauCeti_two_col hi)
  push_cast at hZ
  split_ifs at hZ ⊢ with hi0
  · simpa [hi0] using hZ
  · simpa [hi0] using hZ

/-- `Fin (n + 1)` real column sum of the binary Krawtchouk matrix. -/
theorem krawtchouk_column_sum_zero_fin (n : ℕ) (i : Fin (n + 1)) :
    ∑ j : Fin (n + 1), (TauCeti.krawtchouk 2 n (j : ℕ) (i : ℕ) : ℝ) =
      if (i : ℕ) = 0 then (2 : ℝ) ^ n else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ (TauCeti.krawtchouk 2 n j (i : ℕ) : ℝ)) (n + 1)]
  exact krawtchouk_column_sum_zero_real (Nat.lt_succ_iff.mp i.isLt)

end OrthogonalityAndColumns

/-! ### Recurrences and Interior Maximum Bound -/

section RecurrencesAndBound

/-- Three-term recurrence for binary Krawtchouk polynomials (Lemma 2.5, `j ≥ 1`): for `i ≤ n`
and `1 ≤ j`, `(j + 1) K_{j+1}(i; n) = (n - 2i) K_j(i; n) - (n - j + 1) K_{j-1}(i; n)`. -/
theorem krawtchouk_three_term_recurrence {n i j : ℕ} (hi : i ≤ n) (hj : 1 ≤ j) :
    ((j : ℤ) + 1) * TauCeti.krawtchouk 2 n (j + 1) i =
      ((n : ℤ) - 2 * (i : ℤ)) * TauCeti.krawtchouk 2 n j i -
        ((n : ℤ) - (j : ℤ) + 1) * TauCeti.krawtchouk 2 n (j - 1) i :=
  Krawtchouk.tauCeti_two_three_term hi hj

/-- Base `j = 0` case of the three-term recurrence (Lemma 2.5): for `i ≤ n`,
`K_1(i; n) = n - 2i`. -/
theorem krawtchouk_three_term_recurrence_zero {n i : ℕ} (hi : i ≤ n) :
    TauCeti.krawtchouk 2 n 1 i = (n : ℤ) - 2 * (i : ℤ) :=
  Krawtchouk.tauCeti_two_one hi

/-- Real three-term recurrence for binary Krawtchouk polynomials (`j ≥ 1`). -/
theorem krawtchouk_three_term_recurrence_real {n i j : ℕ} (hi : i ≤ n) (hj : 1 ≤ j) :
    ((j : ℝ) + 1) * (TauCeti.krawtchouk 2 n (j + 1) i : ℝ) =
      ((n : ℝ) - 2 * (i : ℝ)) * (TauCeti.krawtchouk 2 n j i : ℝ) -
        ((n : ℝ) - (j : ℝ) + 1) * (TauCeti.krawtchouk 2 n (j - 1) i : ℝ) := by
  exact_mod_cast Krawtchouk.tauCeti_two_three_term hi hj

/-- Block-length Pascal recurrence for binary Krawtchouk polynomials (Lemma 2.6): for `1 ≤ n`,
`i ≤ n - 1`, and `j ≤ n`, `K_j(i; n) = K_j(i; n - 1) + K_{j-1}(i; n - 1)` (with `K_{-1} = 0`). -/
theorem krawtchouk_recurrence {n i j : ℕ} (hn : 1 ≤ n) (hi : i ≤ n - 1) (hj : j ≤ n) :
    TauCeti.krawtchouk 2 n j i =
      TauCeti.krawtchouk 2 (n - 1) j i +
        if 1 ≤ j then TauCeti.krawtchouk 2 (n - 1) (j - 1) i else 0 := by
  split_ifs with hj1
  · exact Krawtchouk.tauCeti_two_pred_n hn hj1 hi
  · obtain rfl : j = 0 := by omega
    simp

/-- Real block-length Pascal recurrence for binary Krawtchouk polynomials. -/
theorem krawtchouk_recurrence_real {n i j : ℕ} (hn : 1 ≤ n) (hi : i ≤ n - 1) (hj : j ≤ n) :
    (TauCeti.krawtchouk 2 n j i : ℝ) =
      (TauCeti.krawtchouk 2 (n - 1) j i : ℝ) +
        if 1 ≤ j then (TauCeti.krawtchouk 2 (n - 1) (j - 1) i : ℝ) else 0 := by
  have hZ := congrArg (Int.cast (R := ℝ)) (krawtchouk_recurrence hn hi hj)
  push_cast at hZ
  split_ifs at hZ ⊢ with hj1
  · simpa [hj1] using hZ
  · simpa [hj1] using hZ

/-- Successor form of the block-length Pascal recurrence: for `i ≤ n`,
`K_{j+1}(i; n + 1) = K_{j+1}(i; n) + K_j(i; n)` in `ℝ`. -/
theorem krawtchouk_recurrence_succ_real {n i j : ℕ} (hi : i ≤ n) :
    (TauCeti.krawtchouk 2 (n + 1) (j + 1) i : ℝ) =
      (TauCeti.krawtchouk 2 n (j + 1) i : ℝ) + (TauCeti.krawtchouk 2 n j i : ℝ) := by
  exact_mod_cast Krawtchouk.tauCeti_two_succ_n hi

/-- Block-length extension relation for binary Krawtchouk polynomials (Lemma 2.7): for `1 ≤ n`,
`i ≤ n - 1`, and `j ≤ n - 1`, `2 K_j(i; n - 1) = K_j(i; n) + K_j(i + 1; n)`. -/
theorem krawtchouk_extension {n i j : ℕ} (hn : 1 ≤ n) (hi : i ≤ n - 1) (_hj : j ≤ n - 1) :
    2 * TauCeti.krawtchouk 2 (n - 1) j i =
      TauCeti.krawtchouk 2 n j i + TauCeti.krawtchouk 2 n j (i + 1) := by
  have h := Krawtchouk.two_mul_tauCeti_two_eq_add (n := n - 1) (j := j) hi
  rwa [Nat.sub_add_cancel hn] at h

/-- Real block-length extension relation for binary Krawtchouk polynomials: for `1 ≤ n`,
`i ≤ n - 1`, and `j ≤ n - 1`, `2 K_j(i; n - 1) = K_j(i; n) + K_j(i + 1; n)`. -/
theorem krawtchouk_extension_real {n i j : ℕ} (hn : 1 ≤ n) (hi : i ≤ n - 1)
    (hj : j ≤ n - 1) :
    2 * (TauCeti.krawtchouk 2 (n - 1) j i : ℝ) =
      (TauCeti.krawtchouk 2 n j i : ℝ) + (TauCeti.krawtchouk 2 n j (i + 1) : ℝ) := by
  exact_mod_cast krawtchouk_extension hn hi hj

/-- Interior maximum bound at `i = 1` and `n - 1` (Lemma 2.8): if `j ≤ n`, `2 * j ≠ n`, and
`1 ≤ i ≤ n - 1`, then `|K_j(1)| = |\binom{n}{j}((n - 2j)/n)|` and `|K_j(i)| ≤ |K_j(1)|`. -/
theorem krawtchouk_bound_one_pred {n j i : ℕ} (hj : j ≤ n) (h2j : 2 * j ≠ n)
    (hi1 : 1 ≤ i) (hin : i ≤ n - 1) :
    |(TauCeti.krawtchouk 2 n j 1 : ℝ)| =
        |(n.choose j : ℝ) * (((n : ℝ) - 2 * (j : ℝ)) / (n : ℝ))| ∧
      |(TauCeti.krawtchouk 2 n j i : ℝ)| ≤ |(TauCeti.krawtchouk 2 n j 1 : ℝ)| := by
  have hn0 : n ≠ 0 := by omega
  have heval : (TauCeti.krawtchouk 2 n j 1 : ℝ) =
      (n.choose j : ℝ) * (((n : ℝ) - 2 * (j : ℝ)) / (n : ℝ)) := by
    rw [Krawtchouk.tauCeti_two_eval_one_div (K := ℝ) hj hn0, mul_div_assoc]
  refine ⟨congrArg abs heval, ?_⟩
  have hZ := Krawtchouk.abs_tauCeti_two_le_abs_eval_one hj h2j hi1 hin
  have hR := (Int.cast_le (R := ℝ)).mpr hZ
  simpa only [Int.cast_abs] using hR

/-- Signed lower bound for `2 * j > n`: whenever `j ≤ n`, `n < 2 * j`, and `1 ≤ i ≤ n - 1`,
`\binom{n}{j} ((n - 2j) / n) ≤ K_j(i; n)`. -/
theorem krawtchouk_ge_eval_one {n j i : ℕ} (hj : j ≤ n) (h2j : n < 2 * j)
    (hi1 : 1 ≤ i) (hin : i ≤ n - 1) :
    (n.choose j : ℝ) * (((n : ℝ) - 2 * (j : ℝ)) / (n : ℝ)) ≤
      (TauCeti.krawtchouk 2 n j i : ℝ) := by
  rw [← mul_div_assoc]
  exact Krawtchouk.tauCeti_two_ge_eval_one_of_two_mul_gt (K := ℝ) hj h2j hi1 hin

end RecurrencesAndBound

end Papers.arxiv_2204_06090
