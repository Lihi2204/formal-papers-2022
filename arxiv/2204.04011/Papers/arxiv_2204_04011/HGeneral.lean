module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bartosz Sobolewski, Maciej Ulas, "Solutions
   of certain meta-Fibonacci recurrences", arXiv:2204.04011, https://arxiv.org/abs/2204.04011,
   DOI: https://doi.org/10.4064/aa220613-19-1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_04011.Defs

/-!
# Analysis of `h_{a,b}` for `a ≥ 2` (`arXiv:2204.04011`, Section 5)

This module formalizes Section 5 of Bartosz Sobolewski and Maciej Ulas,
*Solutions of certain meta-Fibonacci recurrences* (`arXiv:2204.04011`), establishing the closed-form
formulas for `h_{a,b}` when `a ≥ 2` and `b ≥ 1`:
1. `a ≥ 2, b ≥ 2`: `h_{a,b}(2n) = (n + 1)a` and `h_{a,b}(2n + 1) = na + b` (`thm:h_a>=2_b>=1`).
2. `a ≥ 3, b = 1`: `h_{a,1}(0) = a` and `h_{a,1}(n) = ⌊n / 2⌋ a + 1` for `n ≥ 1`
   (`thm:h_a>=3_b=1`).
3. `a = 2, b = 1`: `h_{2,1}(0) = 2`, `h_{2,1}(1) = 1`, `h_{2,1}(2) = h_{2,1}(3) = 3`, and
   `h_{2,1}(2n) = 3n - 2`, `h_{2,1}(2n + 1) = 2n` for `n ≥ 2` (`thm:h_a=2_b=1`).

## Main declarations

- `Papers.arxiv_2204_04011.h_even_of_two_le`, `Papers.arxiv_2204_04011.h_odd_of_two_le`,
  `Papers.arxiv_2204_04011.h_even_and_odd_of_two_le`: closed-form formulas for `a ≥ 2, b ≥ 2`.
- `Papers.arxiv_2204_04011.h_a_ge_three_one_zero`, `Papers.arxiv_2204_04011.h_a_ge_three_one`:
  closed-form formula for `a ≥ 3, b = 1`.
- `Papers.arxiv_2204_04011.h_two_one_two`, `Papers.arxiv_2204_04011.h_two_one_three`,
  `Papers.arxiv_2204_04011.h_two_one_even`, `Papers.arxiv_2204_04011.h_two_one_odd`:
  closed-form formulas for `h_{2,1}`.

## Source correspondence

-  (`main.tex:646-660`): `h_even_and_odd_of_two_le`,
  `h_even_of_two_le`, `h_odd_of_two_le`.
-  (`main.tex:664-667`): `h_a_ge_three_one_zero`, `h_a_ge_three_one`.
-  (`main.tex:669-675`): `h_two_one_zero`, `h_two_one_one`,
  `h_two_one_two`, `h_two_one_three`, `h_two_one_even`, `h_two_one_odd`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_04011

/-! ### Case `a ≥ 2, b ≥ 2` -/

section CaseAGeTwoBGeTwo

/-- Closed-form characterization of `h_{a,b}` for `a ≥ 2` and `b ≥ 2`: for all `n : ℕ`,
`h_{a,b}(2n) = (n + 1) * a` and `h_{a,b}(2n + 1) = n * a + b`. -/
theorem h_even_and_odd_of_two_le {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (n : ℕ) :
    metaH a b (2 * n : ℤ) = (n + 1) * a ∧ metaH a b (2 * n + 1 : ℤ) = n * a + b := by
  have ha1 : 1 ≤ a := by omega
  have hb1 : 1 ≤ b := by omega
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨ihe, iho⟩ := ih
    have heven : metaH a b (2 * ((n : ℤ) + 1)) = (n + 2) * a := by
      have hidx : (2 * ((n : ℤ) + 1)) = ((2 * n : ℕ) : ℤ) + 2 := by omega
      rw [hidx, metaH_add_two ha1 hb1 (2 * n)]
      have h1 : ((2 * n : ℕ) : ℤ) + 1 = (2 * (n : ℤ) + 1) := by omega
      have h2 : ((2 * n : ℕ) : ℤ) = (2 * (n : ℤ)) := by omega
      rw [h1, h2, iho, ihe]
      have hle : 2 * (n : ℤ) + 2 - ((n * a + b : ℕ) : ℤ) ≤ 0 := by
        have hmul : 2 * n ≤ n * a :=
          (Nat.mul_le_mul_right n ha).trans_eq (Nat.mul_comm a n)
        omega
      rw [metaH_of_le_zero a b hle]
      ring
    have hodd : metaH a b (2 * ((n : ℤ) + 1) + 1) = (n + 1) * a + b := by
      have hidx : (2 * ((n : ℤ) + 1) + 1) = ((2 * n + 1 : ℕ) : ℤ) + 2 := by omega
      rw [hidx, metaH_add_two ha1 hb1 (2 * n + 1)]
      have h1 : ((2 * n + 1 : ℕ) : ℤ) + 1 = (2 * ((n : ℤ) + 1)) := by omega
      have h2 : ((2 * n + 1 : ℕ) : ℤ) = (2 * (n : ℤ) + 1) := by omega
      rw [h1, h2, heven, iho]
      have hle : 2 * (n : ℤ) + 1 + 2 - (((n + 2) * a : ℕ) : ℤ) ≤ 0 := by
        have hmul : 2 * (n + 2) ≤ (n + 2) * a := by
          rw [mul_comm (n + 2) a]
          exact Nat.mul_le_mul_right (n + 2) ha
        omega
      rw [metaH_of_le_zero a b hle]
      ring
    exact ⟨by simpa using heven, by simpa using hodd⟩

/-- Even-index formula `h_{a,b}(2n) = (n + 1) * a` for `a ≥ 2` and `b ≥ 2`. -/
theorem h_even_of_two_le {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (n : ℕ) :
    metaH a b (2 * n : ℤ) = (n + 1) * a :=
  (h_even_and_odd_of_two_le ha hb n).1

/-- Odd-index formula `h_{a,b}(2n + 1) = n * a + b` for `a ≥ 2` and `b ≥ 2`. -/
theorem h_odd_of_two_le {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (n : ℕ) :
    metaH a b (2 * n + 1 : ℤ) = n * a + b :=
  (h_even_and_odd_of_two_le ha hb n).2

end CaseAGeTwoBGeTwo

/-! ### Case `a ≥ 3, b = 1` -/

section CaseAGeThreeBOne

/-- Value of `h_{a,1}(0) = a`. -/
theorem h_a_ge_three_one_zero (a : ℕ) : metaH a 1 0 = a :=
  metaH_zero a 1

/-- Closed-form formula for `h_{a,1}(n)` with `a ≥ 3` and `n ≥ 1`:
`h_{a,1}(n) = (n / 2) * a + 1`. -/
theorem h_a_ge_three_one {a : ℕ} (ha : 3 ≤ a) {n : ℕ} (hn : 1 ≤ n) :
    metaH a 1 (n : ℤ) = (n / 2) * a + 1 := by
  have ha1 : 1 ≤ a := by omega
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn1 : n = 1
    · subst hn1
      simp
    · by_cases hn2 : n = 2
      · subst hn2
        have hrec := metaH_add_two ha1 le_rfl 0
        simpa [add_comm 1 a] using hrec
      · obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
        have hidx : ((k + 3 : ℕ) : ℤ) = ((k + 1 : ℕ) : ℤ) + 2 := by omega
        rw [hidx, metaH_add_two ha1 le_rfl (k + 1)]
        have h1 : ((k + 1 : ℕ) : ℤ) + 1 = ((k + 2 : ℕ) : ℤ) := by omega
        rw [h1, ih (k + 2) (by omega) (by omega), ih (k + 1) (by omega) (by omega)]
        have hle : ((k + 1 : ℕ) : ℤ) + 2 - (((k + 2) / 2 * a + 1 : ℕ) : ℤ) ≤ 0 := by
          have hq : k + 2 ≤ 3 * ((k + 2) / 2) := by omega
          have hmul : 3 * ((k + 2) / 2) ≤ (k + 2) / 2 * a := by
            rw [mul_comm ((k + 2) / 2) a]
            exact Nat.mul_le_mul_right ((k + 2) / 2) ha
          omega
        rw [metaH_of_le_zero a 1 hle]
        have hdiv : (k + 3) / 2 = (k + 1) / 2 + 1 := by omega
        rw [hdiv]
        ring

end CaseAGeThreeBOne

/-! ### Case `a = 2, b = 1` -/

section CaseATwoBOne

/-- Value `h_{2,1}(0) = 2`. -/
theorem h_two_one_zero : metaH 2 1 0 = 2 :=
  metaH_zero 2 1

/-- Value `h_{2,1}(1) = 1`. -/
theorem h_two_one_one : metaH 2 1 1 = 1 :=
  metaH_one 2 1

/-- Value `h_{2,1}(2) = 3`. -/
theorem h_two_one_two : metaH 2 1 2 = 3 := by
  have h := metaH_add_two (a := 2) (b := 1) (by omega) le_rfl 0
  simpa using h

/-- Value `h_{2,1}(3) = 3`. -/
theorem h_two_one_three : metaH 2 1 3 = 3 := by
  have h := metaH_add_two (a := 2) (b := 1) (by omega) le_rfl 1
  simp only [Nat.cast_one, Int.reduceAdd, h_two_one_two, h_two_one_one] at h
  simpa using h

/-- Simultaneous closed-form formula for `h_{2,1}(2n)` and `h_{2,1}(2n + 1)` when `n ≥ 2`. -/
theorem h_two_one_even_and_odd {n : ℕ} (hn : 2 ≤ n) :
    metaH 2 1 (2 * n : ℤ) = 3 * n - 2 ∧ metaH 2 1 (2 * n + 1 : ℤ) = 2 * n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  clear hn
  induction m with
  | zero =>
    have h4 : metaH 2 1 4 = 4 := by
      have h := metaH_add_two (a := 2) (b := 1) (by omega) le_rfl 2
      simp only [Nat.cast_ofNat, Int.reduceAdd, h_two_one_three, h_two_one_two] at h
      simpa using h
    have h5 : metaH 2 1 5 = 4 := by
      have h := metaH_add_two (a := 2) (b := 1) (by omega) le_rfl 3
      simp only [Nat.cast_ofNat, Int.reduceAdd, h4, h_two_one_three] at h
      simpa using h
    exact ⟨by simpa using h4, by simpa using h5⟩
  | succ m ih =>
    obtain ⟨ihe, iho⟩ := ih
    have heven : metaH 2 1 (2 * (((m + 2 : ℕ) : ℤ) + 1)) = 3 * (m + 1 + 2) - 2 := by
      have hidx : (2 * (((m + 2 : ℕ) : ℤ) + 1)) = ((2 * (m + 2) : ℕ) : ℤ) + 2 := by omega
      rw [hidx, metaH_add_two (a := 2) (b := 1) (by omega) le_rfl (2 * (m + 2))]
      have h1 : ((2 * (m + 2) : ℕ) : ℤ) + 1 = (2 * ((m + 2 : ℕ) : ℤ) + 1) := by omega
      have h2 : ((2 * (m + 2) : ℕ) : ℤ) = (2 * ((m + 2 : ℕ) : ℤ)) := by omega
      rw [h1, h2, iho, ihe]
      have hsub : 2 * ((m + 2 : ℕ) : ℤ) + 2 - ((2 * (m + 2) : ℕ) : ℤ) = 2 := by omega
      rw [hsub, h_two_one_two]
      omega
    have hodd : metaH 2 1 (2 * (((m + 2 : ℕ) : ℤ) + 1) + 1) = 2 * (m + 1 + 2) := by
      have hidx : (2 * (((m + 2 : ℕ) : ℤ) + 1) + 1) = ((2 * (m + 2) + 1 : ℕ) : ℤ) + 2 := by
        omega
      rw [hidx, metaH_add_two (a := 2) (b := 1) (by omega) le_rfl (2 * (m + 2) + 1)]
      have h1 : ((2 * (m + 2) + 1 : ℕ) : ℤ) + 1 = (2 * (((m + 2 : ℕ) : ℤ) + 1)) := by omega
      have h2 : ((2 * (m + 2) + 1 : ℕ) : ℤ) = (2 * ((m + 2 : ℕ) : ℤ) + 1) := by omega
      rw [h1, h2, heven, iho]
      have hle : 2 * ((m + 2 : ℕ) : ℤ) + 1 + 2 - ((3 * (m + 1 + 2) - 2 : ℕ) : ℤ) ≤ 0 := by
        omega
      rw [metaH_of_le_zero 2 1 hle]
      omega
    have hcast : ((m + 2 : ℕ) : ℤ) + 1 = ((m + 1 + 2 : ℕ) : ℤ) := by omega
    rw [hcast] at heven hodd
    exact ⟨heven, hodd⟩

/-- Even-index formula `h_{2,1}(2n) = 3n - 2` for `n ≥ 2`. -/
theorem h_two_one_even {n : ℕ} (hn : 2 ≤ n) : metaH 2 1 (2 * n : ℤ) = 3 * n - 2 :=
  (h_two_one_even_and_odd hn).1

/-- Odd-index formula `h_{2,1}(2n + 1) = 2n` for `n ≥ 2`. -/
theorem h_two_one_odd {n : ℕ} (hn : 2 ≤ n) : metaH 2 1 (2 * n + 1 : ℤ) = 2 * n :=
  (h_two_one_even_and_odd hn).2

end CaseATwoBOne

end Papers.arxiv_2204_04011
