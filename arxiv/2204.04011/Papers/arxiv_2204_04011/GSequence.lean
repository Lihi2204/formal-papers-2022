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
# Analysis of the sequence `g_{a,b}` (`arXiv:2204.04011`, Section 6)

This module formalizes Section 6 of Bartosz Sobolewski and Maciej Ulas,
*Solutions of certain meta-Fibonacci recurrences* (`arXiv:2204.04011`), classifying the behavior
of `g_{a,b}(n)` across all initial values `a, b ≥ 1`.

## Source correspondence

-  (`main.tex:682-684`): `g_even_monotone`, `g_odd_monotone`.
-  (`main.tex:688-720`): `g_two_mul_add_one_eq_of_gt`,
  `g_two_mul_add_two_rec_of_gt`, `g_two_mul_eq_of_lt_half`, `g_two_mul_eq_of_odd`,
  `g_two_mul_eq_of_b_eq_two`.
-  (`main.tex:722-739`): `g_two_mul_eq_of_lt`,
  `g_two_mul_add_three_rec_of_lt`, `g_two_mul_add_one_eq_of_lt_half`,
  `g_two_mul_add_one_eq_of_odd`, `g_two_mul_add_one_eq_of_a_eq_two`.
-  (`main.tex:743-755`): `g_shift_even`, `g_shift_odd`.
-  (`main.tex:759-802`): `g_even_one_two_mul`,
  `g_even_one_two_mul_add_one`, `g_odd_one_two_mul`, `g_odd_one_two_mul_add_one`.
- `a = 1, b ≥ 3` (`main.tex:804-823`): `g_one_ge_three_two_mul`,
  `g_one_ge_three_two_mul_add_one`.
- `(a, b) ∈ {(1, 1), (1, 2), (2, 1)}` (`main.tex:828-844`): `g11_two_mul_add_six`,
  `g11_two_mul_add_seven`, `g12_two_mul_add_six`, `g12_two_mul_add_five`,
  `g21_two_mul_add_eight`, `g21_two_mul_add_seven`.

## Formalization Notes

None (verified under standard Lean axioms).
-/

public section

namespace Papers.arxiv_2204_04011

section RecurrenceHelpers

private lemma metaG_step {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) {n : ℤ} (hn : 0 ≤ n) :
    metaG a b (n + 2) = metaG a b (n + 2 - metaG a b (n + 1)) + metaG a b n := by
  have h := metaG_rec ha hb (n := n + 2) (by omega)
  rwa [show n + 2 - 1 = n + 1 by omega, show n + 2 - 2 = n by omega] at h

private lemma metaG_even_succ {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (n : ℕ) :
    metaG a b (2 * ((n + 1 : ℕ) : ℤ)) =
      metaG a b (2 * (n : ℤ) + 2 - metaG a b (2 * n + 1 : ℤ)) + metaG a b (2 * n : ℤ) := by
  have h := metaG_step ha hb (n := 2 * (n : ℤ)) (by omega)
  rwa [show 2 * (n : ℤ) + 2 = 2 * ((n + 1 : ℕ) : ℤ) by omega] at h

private lemma metaG_odd_succ {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (n : ℕ) :
    metaG a b (2 * ((n + 1 : ℕ) : ℤ) + 1) =
      metaG a b (2 * (n : ℤ) + 3 - metaG a b (2 * ((n + 1 : ℕ) : ℤ))) +
        metaG a b (2 * n + 1 : ℤ) := by
  have h := metaG_step ha hb (n := 2 * (n : ℤ) + 1) (by omega)
  rwa [show 2 * (n : ℤ) + 1 + 2 = 2 * ((n + 1 : ℕ) : ℤ) + 1 by omega,
    show 2 * (n : ℤ) + 1 + 1 = 2 * ((n + 1 : ℕ) : ℤ) by omega] at h

private lemma metaG_step_add (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) {c : ℤ} (hc : 0 ≤ c) (n : ℕ) :
    metaG a b (2 * ((n + 1 : ℕ) : ℤ) + c) =
      metaG a b (2 * (n : ℤ) + c + 2 - metaG a b (2 * (n : ℤ) + c + 1)) +
        metaG a b (2 * (n : ℤ) + c) := by
  rw [show 2 * ((n + 1 : ℕ) : ℤ) + c = (2 * (n : ℤ) + c) + 2 by omega]
  exact metaG_step ha hb (by omega)

end RecurrenceHelpers

/-! ### Monotonicity of even and odd subsequences -/

section Monotonicity

/-- For every `a, b : ℕ`, the even subsequence `n ↦ g_{a,b}(2n)` is nondecreasing. -/
theorem g_even_monotone (a b : ℕ) : Monotone fun n : ℕ ↦ metaG a b (2 * n : ℤ) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  have h := metaG_gt_one a b (n := 2 * ((n + 1 : ℕ) : ℤ)) (by omega)
  rw [show 2 * ((n + 1 : ℕ) : ℤ) - 2 = (2 * (n : ℤ)) by omega] at h; omega

/-- For every `a, b : ℕ`, the odd subsequence `n ↦ g_{a,b}(2n + 1)` is nondecreasing. -/
theorem g_odd_monotone (a b : ℕ) : Monotone fun n : ℕ ↦ metaG a b (2 * n + 1 : ℤ) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  have h := metaG_gt_one a b (n := 2 * ((n + 1 : ℕ) : ℤ) + 1) (by omega)
  rw [show 2 * ((n + 1 : ℕ) : ℤ) + 1 - 2 = (2 * (n : ℤ) + 1) by omega] at h; omega

private lemma g_ge_a_of_even {a b : ℕ} (k : ℕ) : a ≤ metaG a b (2 * k : ℤ) := by
  simpa using g_even_monotone a b (Nat.zero_le k)

private lemma g_ge_b_of_odd {a b : ℕ} (k : ℕ) : b ≤ metaG a b (2 * k + 1 : ℤ) := by
  simpa using g_odd_monotone a b (Nat.zero_le k)

end Monotonicity

/-! ### Case `a = b ≥ 2` even or `a > b ≥ 2` -/

section CaseAGeBGeTwo

private lemma g_two_mul_add_one_and_gt {a b : ℕ}
    (h : (a = b ∧ 2 ≤ a ∧ Even a) ∨ (b < a ∧ 2 ≤ b)) (n : ℕ) :
    metaG a b (2 * n + 1 : ℤ) = b ∧ 2 * n + 1 < metaG a b (2 * n : ℤ) := by
  have ha1 : 1 ≤ a := by rcases h with ⟨rfl, ha, _⟩ | ⟨hba, hb⟩ <;> omega
  have hb1 : 1 ≤ b := by rcases h with ⟨rfl, ha, _⟩ | ⟨hba, hb⟩ <;> omega
  have hb2 : 2 ≤ b := by rcases h with ⟨rfl, ha, _⟩ | ⟨hba, hb⟩ <;> omega
  have ha2 : 2 ≤ a := by rcases h with ⟨rfl, ha, _⟩ | ⟨hba, hb⟩ <;> omega
  induction n with
  | zero =>
    have hgt : 1 < a := by omega
    simpa using hgt
  | succ n ih =>
    obtain ⟨iho, ihe⟩ := ih
    have heven_eq : metaG a b (2 * ((n + 1 : ℕ) : ℤ)) =
        metaG a b (2 * (n : ℤ) + 2 - (b : ℤ)) + metaG a b (2 * (n : ℤ)) := by
      rw [metaG_even_succ ha1 hb1 n, iho]
    have heven_gt : 2 * (n + 1) + 1 < metaG a b (2 * ((n + 1 : ℕ) : ℤ)) := by
      by_cases hlt : 2 * (n + 1) < b
      · have ha_le := g_ge_a_of_even (a := a) (b := b) (n + 1)
        rcases h with ⟨rfl, _, ⟨k, hk⟩⟩ | ⟨hba, _⟩ <;> omega
      · have hdiff_ge : 2 ≤ metaG a b (2 * (n : ℤ) + 2 - (b : ℤ)) := by
          rcases Nat.even_or_odd' b with ⟨k, rfl | rfl⟩
          · rw [show 2 * (n : ℤ) + 2 - ((2 * k : ℕ) : ℤ) = 2 * ((n + 1 - k : ℕ) : ℤ) by omega]
            exact ha2.trans (g_ge_a_of_even (n + 1 - k))
          · rw [show 2 * (n : ℤ) + 2 - ((2 * k + 1 : ℕ) : ℤ) = 2 * ((n - k : ℕ) : ℤ) + 1 by omega]
            exact hb2.trans (g_ge_b_of_odd (n - k))
        rw [heven_eq]; omega
    exact ⟨by rw [metaG_odd_succ ha1 hb1 n, iho, metaG_of_neg a b (by omega), Nat.zero_add],
      heven_gt⟩

/-- Odd-index values `g_{a,b}(2n + 1) = b` when `a = b ≥ 2` is even or `a > b ≥ 2`. -/
theorem g_two_mul_add_one_eq_of_gt {a b : ℕ}
    (h : (a = b ∧ 2 ≤ a ∧ Even a) ∨ (b < a ∧ 2 ≤ b)) (n : ℕ) :
    metaG a b (2 * n + 1 : ℤ) = b :=
  (g_two_mul_add_one_and_gt h n).1

/-- Even-index recurrence `g_{a,b}(2n + 2) = g_{a,b}(2n + 2 - b) + g_{a,b}(2n)` when
`a = b ≥ 2` is even or `a > b ≥ 2`. -/
theorem g_two_mul_add_two_rec_of_gt {a b : ℕ}
    (h : (a = b ∧ 2 ≤ a ∧ Even a) ∨ (b < a ∧ 2 ≤ b)) (n : ℕ) :
    metaG a b (2 * n + 2 : ℤ) = metaG a b (2 * n + 2 - b : ℤ) + metaG a b (2 * n : ℤ) := by
  have ha1 : 1 ≤ a := by rcases h with ⟨rfl, ha, _⟩ | ⟨hba, hb⟩ <;> omega
  have hb1 : 1 ≤ b := by rcases h with ⟨rfl, ha, _⟩ | ⟨hba, hb⟩ <;> omega
  have hrec := metaG_even_succ ha1 hb1 n
  rw [show 2 * ((n + 1 : ℕ) : ℤ) = 2 * (n : ℤ) + 2 by omega] at hrec
  rw [hrec, g_two_mul_add_one_eq_of_gt h n]

/-- Closed-form value `g_{a,b}(2n) = a` for `n < b / 2` when `a = b ≥ 2` is even or
`a > b ≥ 2`. -/
theorem g_two_mul_eq_of_lt_half {a b : ℕ}
    (h : (a = b ∧ 2 ≤ a ∧ Even a) ∨ (b < a ∧ 2 ≤ b)) {n : ℕ} (hn : n < b / 2) :
    metaG a b (2 * n : ℤ) = a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * ((n + 1 : ℕ) : ℤ) = 2 * (n : ℤ) + 2 by omega,
      g_two_mul_add_two_rec_of_gt h n, ih (by omega), metaG_of_neg a b (by omega), Nat.zero_add]

/-- Closed-form value `g_{a,b}(2n) = a + (n - b / 2) * b` when `b` is odd, `n ≥ b / 2`, and
`a > b ≥ 2` (or `a = b ≥ 2` even). -/
theorem g_two_mul_eq_of_odd {a b : ℕ}
    (h : (a = b ∧ 2 ≤ a ∧ Even a) ∨ (b < a ∧ 2 ≤ b)) (hbodd : Odd b) {n : ℕ}
    (hn : b / 2 ≤ n) : metaG a b (2 * n : ℤ) = a + (n - b / 2) * b := by
  have hb2 : 2 ≤ b := by rcases h with ⟨rfl, ha, _⟩ | ⟨hba, hb⟩ <;> omega
  obtain ⟨k, rfl⟩ := hbodd
  have hdiv : (2 * k + 1) / 2 = k := by omega
  rw [hdiv] at hn ⊢
  obtain ⟨m, rfl⟩ : ∃ m, n = m + k := ⟨n - k, by omega⟩
  clear hn
  induction m with
  | zero =>
    rw [show 2 * ((0 + k : ℕ) : ℤ) = 2 * ((k - 1 : ℕ) : ℤ) + 2 by omega,
      g_two_mul_add_two_rec_of_gt h (k - 1), g_two_mul_eq_of_lt_half h (by omega),
      metaG_of_neg a (2 * k + 1) (by omega)]
    simp
  | succ m ih =>
    rw [show 2 * ((m + 1 + k : ℕ) : ℤ) = 2 * ((m + k : ℕ) : ℤ) + 2 by omega,
      g_two_mul_add_two_rec_of_gt h (m + k), ih,
      show 2 * ((m + k : ℕ) : ℤ) + 2 - ((2 * k + 1 : ℕ) : ℤ) = 2 * (m : ℤ) + 1 by omega,
      g_two_mul_add_one_eq_of_gt h m, show m + k - k = m by omega,
      show m + 1 + k - k = m + 1 by omega]; ring

/-- Closed-form value `g_{a,2}(2n) = 2 ^ n * a` when `b = 2` and `a ≥ 2`. -/
theorem g_two_mul_eq_of_b_eq_two {a b : ℕ}
    (h : (a = b ∧ 2 ≤ a ∧ Even a) ∨ (b < a ∧ 2 ≤ b)) (hb2 : b = 2) (n : ℕ) :
    metaG a b (2 * n : ℤ) = 2 ^ n * a := by
  subst hb2
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * ((n + 1 : ℕ) : ℤ) = 2 * (n : ℤ) + 2 by omega,
      g_two_mul_add_two_rec_of_gt h n, show 2 * (n : ℤ) + 2 - (2 : ℕ) = 2 * (n : ℤ) by omega, ih]
    ring

end CaseAGeBGeTwo

/-! ### Case `b = a ≥ 3` odd or `b > a ≥ 2` -/

section CaseBGeAGeTwo

private lemma g_two_mul_and_gt {a b : ℕ}
    (h : (b = a ∧ 3 ≤ b ∧ Odd b) ∨ (a < b ∧ 2 ≤ a)) (n : ℕ) :
    metaG a b (2 * n : ℤ) = a ∧ 2 * n + 2 < metaG a b (2 * n + 1 : ℤ) := by
  have ha1 : 1 ≤ a := by rcases h with ⟨rfl, hb, _⟩ | ⟨hab, ha⟩ <;> omega
  have hb1 : 1 ≤ b := by rcases h with ⟨rfl, hb, _⟩ | ⟨hab, ha⟩ <;> omega
  have ha2 : 2 ≤ a := by rcases h with ⟨rfl, hb, _⟩ | ⟨hab, ha⟩ <;> omega
  have hb3 : 3 ≤ b := by rcases h with ⟨rfl, hb, _⟩ | ⟨hab, ha⟩ <;> omega
  induction n with
  | zero =>
    have hgt : 2 < b := by omega
    simpa using hgt
  | succ n ih =>
    obtain ⟨ihe, iho⟩ := ih
    have heven_eq : metaG a b (2 * ((n + 1 : ℕ) : ℤ)) = a := by
      rw [metaG_even_succ ha1 hb1 n, ihe, metaG_of_neg a b (by omega), Nat.zero_add]
    have hodd_eq : metaG a b (2 * ((n + 1 : ℕ) : ℤ) + 1) =
        metaG a b (2 * (n : ℤ) + 3 - (a : ℤ)) + metaG a b (2 * (n : ℤ) + 1) := by
      rw [metaG_odd_succ ha1 hb1 n, heven_eq]
    have hodd_gt : 2 * (n + 1) + 2 < metaG a b (2 * ((n + 1 : ℕ) : ℤ) + 1) := by
      by_cases hlt : 2 * (n + 1) + 1 < a
      · have hb_le := g_ge_b_of_odd (a := a) (b := b) (n + 1)
        rcases h with ⟨rfl, _, ⟨k, hk⟩⟩ | ⟨hab, _⟩ <;> omega
      · have hdiff_ge : 2 ≤ metaG a b (2 * (n : ℤ) + 3 - (a : ℤ)) := by
          rcases Nat.even_or_odd' a with ⟨k, rfl | rfl⟩
          · rw [show 2 * (n : ℤ) + 3 - ((2 * k : ℕ) : ℤ) =
                2 * ((n + 1 - k : ℕ) : ℤ) + 1 by omega]
            exact (by omega : 2 ≤ b).trans (g_ge_b_of_odd (n + 1 - k))
          · rw [show 2 * (n : ℤ) + 3 - ((2 * k + 1 : ℕ) : ℤ) = 2 * ((n + 1 - k : ℕ) : ℤ) by omega]
            exact ha2.trans (g_ge_a_of_even (n + 1 - k))
        rw [hodd_eq]; omega
    exact ⟨heven_eq, hodd_gt⟩

/-- Even-index values `g_{a,b}(2n) = a` when `b = a ≥ 3` is odd or `b > a ≥ 2`. -/
theorem g_two_mul_eq_of_lt {a b : ℕ}
    (h : (b = a ∧ 3 ≤ b ∧ Odd b) ∨ (a < b ∧ 2 ≤ a)) (n : ℕ) :
    metaG a b (2 * n : ℤ) = a :=
  (g_two_mul_and_gt h n).1

/-- Odd-index recurrence `g_{a,b}(2n + 3) = g_{a,b}(2n + 3 - a) + g_{a,b}(2n + 1)` when
`b = a ≥ 3` is odd or `b > a ≥ 2`. -/
theorem g_two_mul_add_three_rec_of_lt {a b : ℕ}
    (h : (b = a ∧ 3 ≤ b ∧ Odd b) ∨ (a < b ∧ 2 ≤ a)) (n : ℕ) :
    metaG a b (2 * n + 3 : ℤ) =
      metaG a b (2 * n + 3 - a : ℤ) + metaG a b (2 * n + 1 : ℤ) := by
  have ha1 : 1 ≤ a := by rcases h with ⟨rfl, hb, _⟩ | ⟨hab, ha⟩ <;> omega
  have hb1 : 1 ≤ b := by rcases h with ⟨rfl, hb, _⟩ | ⟨hab, ha⟩ <;> omega
  have hrec := metaG_odd_succ ha1 hb1 n
  rw [show 2 * ((n + 1 : ℕ) : ℤ) + 1 = 2 * (n : ℤ) + 3 by omega] at hrec
  rw [hrec, g_two_mul_eq_of_lt h (n + 1)]

/-- Closed-form value `g_{a,b}(2n + 1) = b` for `n < a / 2` when `b = a ≥ 3` is odd or
`b > a ≥ 2`. -/
theorem g_two_mul_add_one_eq_of_lt_half {a b : ℕ}
    (h : (b = a ∧ 3 ≤ b ∧ Odd b) ∨ (a < b ∧ 2 ≤ a)) {n : ℕ} (hn : n < a / 2) :
    metaG a b (2 * n + 1 : ℤ) = b := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * ((n + 1 : ℕ) : ℤ) + 1 = 2 * (n : ℤ) + 3 by omega,
      g_two_mul_add_three_rec_of_lt h n, ih (by omega), metaG_of_neg a b (by omega), Nat.zero_add]

/-- Closed-form value `g_{a,b}(2n + 1) = b + (n + 1 - a / 2) * a` when `a` is odd, `n ≥ a / 2`,
and `b = a ≥ 3` or `b > a ≥ 2`. -/
theorem g_two_mul_add_one_eq_of_odd {a b : ℕ}
    (h : (b = a ∧ 3 ≤ b ∧ Odd b) ∨ (a < b ∧ 2 ≤ a)) (haodd : Odd a) {n : ℕ}
    (hn : a / 2 ≤ n) : metaG a b (2 * n + 1 : ℤ) = b + (n + 1 - a / 2) * a := by
  have ha2 : 2 ≤ a := by rcases h with ⟨rfl, hb, _⟩ | ⟨hab, ha⟩ <;> omega
  obtain ⟨k, rfl⟩ := haodd
  have hdiv : (2 * k + 1) / 2 = k := by omega
  rw [hdiv] at hn ⊢
  obtain ⟨m, rfl⟩ : ∃ m, n = m + k := ⟨n - k, by omega⟩
  clear hn
  induction m with
  | zero =>
    rw [show 2 * ((0 + k : ℕ) : ℤ) + 1 = 2 * ((k - 1 : ℕ) : ℤ) + 3 by omega,
      g_two_mul_add_three_rec_of_lt h (k - 1), g_two_mul_add_one_eq_of_lt_half h (by omega),
      show 2 * ((k - 1 : ℕ) : ℤ) + 3 - ((2 * k + 1 : ℕ) : ℤ) = 0 by omega,
      metaG_zero, show 0 + k + 1 - k = 1 by omega]; ring
  | succ m ih =>
    rw [show 2 * ((m + 1 + k : ℕ) : ℤ) + 1 = 2 * ((m + k : ℕ) : ℤ) + 3 by omega,
      g_two_mul_add_three_rec_of_lt h (m + k), ih,
      show 2 * ((m + k : ℕ) : ℤ) + 3 - ((2 * k + 1 : ℕ) : ℤ) = 2 * ((m + 1 : ℕ) : ℤ) by omega,
      g_two_mul_eq_of_lt h (m + 1), show m + k + 1 - k = m + 1 by omega,
      show m + 1 + k + 1 - k = m + 2 by omega]; ring

/-- Closed-form value `g_{2,b}(2n + 1) = 2 ^ n * b` when `a = 2` and `b > 2`. -/
theorem g_two_mul_add_one_eq_of_a_eq_two {a b : ℕ}
    (h : (b = a ∧ 3 ≤ b ∧ Odd b) ∨ (a < b ∧ 2 ≤ a)) (ha2 : a = 2) (n : ℕ) :
    metaG a b (2 * n + 1 : ℤ) = 2 ^ n * b := by
  subst ha2
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * ((n + 1 : ℕ) : ℤ) + 1 = 2 * (n : ℤ) + 3 by omega,
      g_two_mul_add_three_rec_of_lt h n,
      show 2 * (n : ℤ) + 3 - (2 : ℕ) = 2 * (n : ℤ) + 1 by omega, ih]; ring

end CaseBGeAGeTwo

/-! ### Shift identities between `g_{b,a}` and `g_{a,b}` -/

section ShiftIdentities

private lemma g_two_mul_gt_add_two_of_even {a b : ℕ} (hb : 2 ≤ b) (hba : b < a)
    (heven : Even b) (m : ℕ) : 2 * m + 2 < metaG a b (2 * m : ℤ) := by
  have hcond : (a = b ∧ 2 ≤ a ∧ Even a) ∨ (b < a ∧ 2 ≤ b) := Or.inr ⟨hba, hb⟩
  obtain ⟨k, hk⟩ := heven
  induction m with
  | zero => simp; omega
  | succ m ih =>
    by_cases hlt : 2 * (m + 1) < b
    · have ha_le := g_ge_a_of_even (a := a) (b := b) (m + 1); omega
    · rw [show 2 * ((m + 1 : ℕ) : ℤ) = 2 * (m : ℤ) + 2 by omega,
        g_two_mul_add_two_rec_of_gt hcond m,
        show 2 * (m : ℤ) + 2 - (b : ℤ) = 2 * ((m + 1 - k : ℕ) : ℤ) by omega]
      have ha_le := g_ge_a_of_even (a := a) (b := b) (m + 1 - k); omega

/-- When `2 ≤ b < a` and `b` is even, `g_{b,a}(n + 1) = g_{a,b}(n)` for all `n : ℕ`. -/
theorem g_shift_even {a b : ℕ} (hb : 2 ≤ b) (hba : b < a) (heven : Even b) (n : ℕ) :
    metaG b a (n + 1 : ℤ) = metaG a b (n : ℤ) := by
  have ha1 : 1 ≤ a := by omega
  have hb1 : 1 ≤ b := by omega
  have hcond : (a = b ∧ 2 ≤ a ∧ Even a) ∨ (b < a ∧ 2 ≤ b) := Or.inr ⟨hba, hb⟩
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | k
    · simp
    · have hrec := metaG_step hb1 ha1 (n := 0) le_rfl
      rw [show (0 : ℤ) + 1 = 1 by omega, metaG_one, metaG_zero,
        metaG_of_neg b a (show (0 : ℤ) + 2 - (a : ℤ) < 0 by omega), Nat.zero_add] at hrec
      simpa using hrec
    · have hrec_ba := metaG_step hb1 ha1 (n := ((k + 1 : ℕ) : ℤ)) (by omega)
      have hrec_ab := metaG_step ha1 hb1 (n := (k : ℤ)) (by omega)
      rw [show ((k + 1 : ℕ) : ℤ) + 2 = ((k + 2 : ℕ) : ℤ) + 1 by omega,
        show ((k + 1 : ℕ) : ℤ) + 1 = ((k + 2 : ℕ) : ℤ) by omega] at hrec_ba
      rw [show (k : ℤ) + 2 = ((k + 2 : ℕ) : ℤ) by omega,
        show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by omega] at hrec_ab
      have ih1 := ih (k + 1) (by omega)
      rw [show ((k + 1 : ℕ) : ℤ) + 1 = ((k + 2 : ℕ) : ℤ) by omega] at ih1
      have ih0 := ih k (by omega)
      rw [show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by omega] at ih0
      have hpos := metaG_pos ha1 hb1 (n := ((k + 1 : ℕ) : ℤ)) (by omega)
      have hshift :
          metaG b a (((k + 2 : ℕ) : ℤ) + 1 - (metaG a b ((k + 1 : ℕ) : ℤ) : ℤ)) =
            metaG a b (((k + 2 : ℕ) : ℤ) - (metaG a b ((k + 1 : ℕ) : ℤ) : ℤ)) := by
        rcases lt_trichotomy (((k + 2 : ℕ) : ℤ) - (metaG a b ((k + 1 : ℕ) : ℤ) : ℤ)) (-1) with
            hm | hm | hm
        · rw [metaG_of_neg b a (by omega), metaG_of_neg a b (by omega)]
        · exfalso; rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
          · have hodd_val := g_two_mul_add_one_eq_of_gt hcond j
            rw [show ((2 * j + 1 : ℕ) : ℤ) = 2 * (j : ℤ) + 1 by omega, hodd_val] at hm
            obtain ⟨t, ht⟩ := heven; omega
          · have hgt_val := g_two_mul_gt_add_two_of_even hb hba heven (j + 1)
            rw [show ((2 * j + 1 + 1 : ℕ) : ℤ) = 2 * ((j + 1 : ℕ) : ℤ) by omega] at hm; omega
        · obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le (by omega :
            0 ≤ ((k + 2 : ℕ) : ℤ) - (metaG a b ((k + 1 : ℕ) : ℤ) : ℤ))
          rw [show ((k + 2 : ℕ) : ℤ) + 1 - (metaG a b ((k + 1 : ℕ) : ℤ) : ℤ) = (r : ℤ) + 1 by
            omega, hr]
          exact ih r (by omega)
      rw [hrec_ba, hrec_ab, ih1, ih0, hshift]

/-- When `2 ≤ b < a` and `b` is odd, `g_{b,a}(n) = g_{a,b}(n + 1)` for all `n : ℕ`. -/
theorem g_shift_odd {a b : ℕ} (hb : 2 ≤ b) (hba : b < a) (hodd : Odd b) (n : ℕ) :
    metaG b a (n : ℤ) = metaG a b (n + 1 : ℤ) := by
  have ha1 : 1 ≤ a := by omega
  have hb1 : 1 ≤ b := by omega
  have hb3 : 3 ≤ b := by obtain ⟨t, ht⟩ := hodd; omega
  have hcond : (a = b ∧ 2 ≤ a ∧ Even a) ∨ (b < a ∧ 2 ≤ b) := Or.inr ⟨hba, hb⟩
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | k
    · simp
    · have hrec := metaG_step ha1 hb1 (n := 0) le_rfl
      rw [show (0 : ℤ) + 1 = 1 by omega, metaG_one, metaG_zero,
        metaG_of_neg a b (show (0 : ℤ) + 2 - (b : ℤ) < 0 by omega), Nat.zero_add] at hrec
      simpa using hrec.symm
    · have hrec_ba := metaG_step hb1 ha1 (n := (k : ℤ)) (by omega)
      have hrec_ab := metaG_step ha1 hb1 (n := ((k + 1 : ℕ) : ℤ)) (by omega)
      rw [show (k : ℤ) + 2 = ((k + 2 : ℕ) : ℤ) by omega,
        show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by omega] at hrec_ba
      rw [show ((k + 1 : ℕ) : ℤ) + 2 = ((k + 2 : ℕ) : ℤ) + 1 by omega,
        show ((k + 1 : ℕ) : ℤ) + 1 = ((k + 2 : ℕ) : ℤ) by omega] at hrec_ab
      have ih1 := ih (k + 1) (by omega)
      rw [show ((k + 1 : ℕ) : ℤ) + 1 = ((k + 2 : ℕ) : ℤ) by omega] at ih1
      have ih0 := ih k (by omega)
      rw [show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by omega] at ih0
      have hpos := metaG_pos ha1 hb1 (n := ((k + 2 : ℕ) : ℤ)) (by omega)
      have hshift :
          metaG b a (((k + 2 : ℕ) : ℤ) - (metaG a b ((k + 2 : ℕ) : ℤ) : ℤ)) =
            metaG a b (((k + 2 : ℕ) : ℤ) + 1 - (metaG a b ((k + 2 : ℕ) : ℤ) : ℤ)) := by
        rcases lt_trichotomy (((k + 2 : ℕ) : ℤ) - (metaG a b ((k + 2 : ℕ) : ℤ) : ℤ)) (-1) with
            hm | hm | hm
        · rw [metaG_of_neg b a (by omega), metaG_of_neg a b (by omega)]
        · exfalso; rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
          · have hgt_val := (g_two_mul_add_one_and_gt hcond (j + 1)).2
            rw [show ((2 * j + 2 : ℕ) : ℤ) = 2 * ((j + 1 : ℕ) : ℤ) by omega] at hm; omega
          · have hodd_val := g_two_mul_add_one_eq_of_gt hcond (j + 1)
            rw [show ((2 * j + 1 + 2 : ℕ) : ℤ) = 2 * ((j + 1 : ℕ) : ℤ) + 1 by omega,
              hodd_val] at hm
            obtain ⟨t, ht⟩ := hodd; omega
        · obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le (by omega :
            0 ≤ ((k + 2 : ℕ) : ℤ) - (metaG a b ((k + 2 : ℕ) : ℤ) : ℤ))
          rw [show ((k + 2 : ℕ) : ℤ) + 1 - (metaG a b ((k + 2 : ℕ) : ℤ) : ℤ) = (r : ℤ) + 1 by
            omega, hr]
          exact ih r (by omega)
      rw [hrec_ba, hrec_ab, ih1, ih0, hshift]

end ShiftIdentities

/-! ### Case `a ≥ 3, b = 1` -/

section CaseAGeThreeBOne

private lemma g_one_lt_pred {a : ℕ} (ha : 3 ≤ a) {n : ℕ} (hn : n < a - 1) :
    metaG a 1 (2 * n : ℤ) = a + n ∧ metaG a 1 (2 * n + 1 : ℤ) = 1 := by
  have ha1 : 1 ≤ a := by omega
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨ihe, iho⟩ := ih (by omega)
    have heven : metaG a 1 (2 * ((n + 1 : ℕ) : ℤ)) = a + (n + 1) := by
      rw [metaG_even_succ ha1 le_rfl n, iho, ihe,
        show 2 * (n : ℤ) + 2 - (1 : ℕ) = 2 * (n : ℤ) + 1 by omega, iho]; omega
    exact ⟨heven, by
      rw [metaG_odd_succ ha1 le_rfl n, heven, iho, metaG_of_neg a 1 (by omega), Nat.zero_add]⟩

private lemma g_one_at_pred {a : ℕ} (ha : 3 ≤ a) :
    metaG a 1 (2 * ((a - 1 : ℕ) : ℤ)) = a + (a - 1) ∧
      metaG a 1 (2 * ((a - 1 : ℕ) : ℤ) + 1) = a + 1 := by
  have ha1 : 1 ≤ a := by omega
  obtain ⟨ihe, iho⟩ := g_one_lt_pred ha (n := a - 2) (by omega)
  have heven : metaG a 1 (2 * ((a - 1 : ℕ) : ℤ)) = a + (a - 1) := by
    rw [show a - 1 = (a - 2) + 1 by omega, metaG_even_succ ha1 le_rfl (a - 2), iho, ihe,
      show 2 * ((a - 2 : ℕ) : ℤ) + 2 - (1 : ℕ) = 2 * ((a - 2 : ℕ) : ℤ) + 1 by omega, iho]; omega
  refine ⟨heven, ?_⟩
  rw [show a - 1 = (a - 2) + 1 by omega] at heven ⊢
  rw [metaG_odd_succ ha1 le_rfl (a - 2), heven, iho,
    show 2 * ((a - 2 : ℕ) : ℤ) + 3 - ((a + (a - 2 + 1) : ℕ) : ℤ) = 0 by omega, metaG_zero]

private lemma g_even_one_at_a {a : ℕ} (ha : 3 ≤ a) (heven : Even a) :
    metaG a 1 (2 * (a : ℤ)) = 2 * a ∧ metaG a 1 (2 * (a : ℤ) + 1) = a + 2 := by
  have ha1 : 1 ≤ a := by omega
  obtain ⟨k, hk⟩ := heven
  obtain ⟨ihe_prev, iho_prev⟩ := g_one_at_pred ha
  have heven_a : metaG a 1 (2 * (a : ℤ)) = 2 * a := by
    rw [show (a : ℤ) = ((a - 1 + 1 : ℕ) : ℤ) by omega, metaG_even_succ ha1 le_rfl (a - 1),
      iho_prev, ihe_prev,
      show 2 * ((a - 1 : ℕ) : ℤ) + 2 - ((a + 1 : ℕ) : ℤ) =
        2 * ((k - 1 : ℕ) : ℤ) + 1 by omega, (g_one_lt_pred ha (n := k - 1) (by omega)).2]; omega
  refine ⟨heven_a, ?_⟩
  rw [show (a : ℤ) = ((a - 1 + 1 : ℕ) : ℤ) by omega, metaG_odd_succ ha1 le_rfl (a - 1),
    show 2 * ((a - 1 + 1 : ℕ) : ℤ) = 2 * (a : ℤ) by omega, heven_a, iho_prev,
    show 2 * ((a - 1 : ℕ) : ℤ) + 3 - ((2 * a : ℕ) : ℤ) = 1 by omega, metaG_one]; omega

private lemma g_even_one_ge_succ {a : ℕ} (ha : 3 ≤ a) (heven : Even a) (m : ℕ) :
    metaG a 1 (2 * ((m + (a + 1) : ℕ) : ℤ) + 1) = a + 2 ∧
      2 * (m + (a + 1)) + 1 < metaG a 1 (2 * ((m + (a + 1) : ℕ) : ℤ)) := by
  have ha1 : 1 ≤ a := by omega
  obtain ⟨k, hk⟩ := heven
  induction m with
  | zero =>
    obtain ⟨ihe_a, iho_a⟩ := g_even_one_at_a ha ⟨k, hk⟩
    have heven_gt : 2 * (0 + (a + 1)) + 1 < metaG a 1 (2 * ((0 + (a + 1) : ℕ) : ℤ)) := by
      rw [show 0 + (a + 1) = a + 1 by omega, metaG_even_succ ha1 le_rfl a, iho_a, ihe_a,
        show 2 * (a : ℤ) + 2 - ((a + 2 : ℕ) : ℤ) = 2 * (k : ℤ) by omega,
        (g_one_lt_pred ha (n := k) (by omega)).1]; omega
    refine ⟨?_, heven_gt⟩
    rw [show 0 + (a + 1) = a + 1 by omega] at heven_gt ⊢
    rw [metaG_odd_succ ha1 le_rfl a, iho_a, metaG_of_neg a 1 (by omega), Nat.zero_add]
  | succ m ih =>
    obtain ⟨iho, ihe⟩ := ih
    have heven_gt : 2 * (m + 1 + (a + 1)) + 1 < metaG a 1 (2 * ((m + 1 + (a + 1) : ℕ) : ℤ)) := by
      rw [show m + 1 + (a + 1) = (m + (a + 1)) + 1 by omega,
        metaG_even_succ ha1 le_rfl (m + (a + 1)), iho,
        show 2 * ((m + (a + 1) : ℕ) : ℤ) + 2 - ((a + 2 : ℕ) : ℤ) =
          2 * ((m + 1 + k : ℕ) : ℤ) by omega]
      have ha_le := g_ge_a_of_even (a := a) (b := 1) (m + 1 + k); omega
    refine ⟨?_, heven_gt⟩
    rw [show m + 1 + (a + 1) = (m + (a + 1)) + 1 by omega] at heven_gt ⊢
    rw [metaG_odd_succ ha1 le_rfl (m + (a + 1)), iho, metaG_of_neg a 1 (by omega), Nat.zero_add]

/-- Even-index formula for `g_{a,1}(2n)` when `a ≥ 3` is even. -/
theorem g_even_one_two_mul {a : ℕ} (ha : 3 ≤ a) (heven : Even a) (n : ℕ) :
    metaG a 1 (2 * n : ℤ) =
      if n < a + 1 then a + n
      else metaG a 1 (2 * n - 2 - a : ℤ) + metaG a 1 (2 * n - 2 : ℤ) := by
  by_cases hlt : n < a + 1
  · rw [ite_eq_left hlt]
    rcases lt_trichotomy n (a - 1) with hn_lt | hn_eq | hn_gt
    · exact (g_one_lt_pred ha hn_lt).1
    · subst hn_eq; exact (g_one_at_pred ha).1
    · have hna : n = a := by omega
      subst hna; simpa [Nat.two_mul] using (g_even_one_at_a ha heven).1
  · rw [ite_eq_right hlt]
    have ha1 : 1 ≤ a := by omega
    have hge : a + 1 ≤ n := by omega
    have hodd_prev : metaG a 1 (2 * ((n - 1 : ℕ) : ℤ) + 1) = a + 2 := by
      rcases eq_or_lt_of_le hge with rfl | hgt
      · simp [(g_even_one_at_a ha heven).2]
      · obtain ⟨r, hr⟩ : ∃ r, n - 1 = r + (a + 1) := ⟨n - 1 - (a + 1), by omega⟩
        rw [hr]; exact (g_even_one_ge_succ ha heven r).1
    have hrec := metaG_even_succ ha1 le_rfl (n - 1)
    rw [show ((n - 1 + 1 : ℕ) : ℤ) = (n : ℤ) by omega, hodd_prev,
      show 2 * ((n - 1 : ℕ) : ℤ) + 2 - ((a + 2 : ℕ) : ℤ) = 2 * (n : ℤ) - 2 - (a : ℤ) by omega,
      show 2 * ((n - 1 : ℕ) : ℤ) = 2 * (n : ℤ) - 2 by omega] at hrec
    exact hrec

/-- Odd-index formula for `g_{a,1}(2n + 1)` when `a ≥ 3` is even. -/
theorem g_even_one_two_mul_add_one {a : ℕ} (ha : 3 ≤ a) (heven : Even a) (n : ℕ) :
    metaG a 1 (2 * n + 1 : ℤ) =
      if n < a - 1 then 1 else if n = a - 1 then a + 1 else a + 2 := by
  by_cases hlt : n < a - 1
  · rw [ite_eq_left hlt]; exact (g_one_lt_pred ha hlt).2
  · rw [ite_eq_right hlt]
    by_cases heq : n = a - 1
    · rw [ite_eq_left heq, heq]; exact (g_one_at_pred ha).2
    · rw [ite_eq_right heq]
      by_cases hna : n = a
      · subst hna; exact (g_even_one_at_a ha heven).2
      · obtain ⟨m, hm⟩ : ∃ m, n = m + (a + 1) := ⟨n - (a + 1), by omega⟩
        rw [hm]; exact (g_even_one_ge_succ ha heven m).1

private lemma g_odd_one_ge_a {a : ℕ} (ha : 3 ≤ a) (hodd : Odd a) (m : ℕ) :
    metaG a 1 (2 * ((m + a : ℕ) : ℤ) + 1) = a + 1 ∧
      2 * (m + a) + 1 < metaG a 1 (2 * ((m + a : ℕ) : ℤ)) := by
  have ha1 : 1 ≤ a := by omega
  obtain ⟨k, hk⟩ := hodd
  induction m with
  | zero =>
    obtain ⟨ihe_prev, iho_prev⟩ := g_one_at_pred ha
    have heven_gt : 2 * (0 + a) + 1 < metaG a 1 (2 * ((0 + a : ℕ) : ℤ)) := by
      rw [show 0 + a = (a - 1) + 1 by omega, metaG_even_succ ha1 le_rfl (a - 1),
        iho_prev, ihe_prev,
        show 2 * ((a - 1 : ℕ) : ℤ) + 2 - ((a + 1 : ℕ) : ℤ) = 2 * (k : ℤ) by omega,
        (g_one_lt_pred ha (n := k) (by omega)).1]; omega
    refine ⟨?_, heven_gt⟩
    rw [show 0 + a = (a - 1) + 1 by omega] at heven_gt ⊢
    rw [metaG_odd_succ ha1 le_rfl (a - 1), iho_prev, metaG_of_neg a 1 (by omega), Nat.zero_add]
  | succ m ih =>
    obtain ⟨iho, ihe⟩ := ih
    have heven_gt : 2 * (m + 1 + a) + 1 < metaG a 1 (2 * ((m + 1 + a : ℕ) : ℤ)) := by
      rw [show m + 1 + a = (m + a) + 1 by omega, metaG_even_succ ha1 le_rfl (m + a), iho,
        show 2 * ((m + a : ℕ) : ℤ) + 2 - ((a + 1 : ℕ) : ℤ) = 2 * ((m + k + 1 : ℕ) : ℤ) by omega]
      have ha_le := g_ge_a_of_even (a := a) (b := 1) (m + k + 1); omega
    refine ⟨?_, heven_gt⟩
    rw [show m + 1 + a = (m + a) + 1 by omega] at heven_gt ⊢
    rw [metaG_odd_succ ha1 le_rfl (m + a), iho, metaG_of_neg a 1 (by omega), Nat.zero_add]

/-- Even-index formula for `g_{a,1}(2n)` when `a ≥ 3` is odd. -/
theorem g_odd_one_two_mul {a : ℕ} (ha : 3 ≤ a) (hodd : Odd a) (n : ℕ) :
    metaG a 1 (2 * n : ℤ) =
      if n < a then a + n
      else metaG a 1 (2 * n - 1 - a : ℤ) + metaG a 1 (2 * n - 2 : ℤ) := by
  by_cases hlt : n < a
  · rw [ite_eq_left hlt]
    rcases lt_or_eq_of_le (by omega : n ≤ a - 1) with hn_lt | hn_eq
    · exact (g_one_lt_pred ha hn_lt).1
    · rw [hn_eq]; exact (g_one_at_pred ha).1
  · rw [ite_eq_right hlt]
    have ha1 : 1 ≤ a := by omega
    have hge : a ≤ n := by omega
    have hodd_prev : metaG a 1 (2 * ((n - 1 : ℕ) : ℤ) + 1) = a + 1 := by
      rcases eq_or_lt_of_le hge with rfl | hgt
      · exact (g_one_at_pred ha).2
      · obtain ⟨r, hr⟩ : ∃ r, n - 1 = r + a := ⟨n - 1 - a, by omega⟩
        rw [hr]; exact (g_odd_one_ge_a ha hodd r).1
    have hrec := metaG_even_succ ha1 le_rfl (n - 1)
    rw [show ((n - 1 + 1 : ℕ) : ℤ) = (n : ℤ) by omega, hodd_prev,
      show 2 * ((n - 1 : ℕ) : ℤ) + 2 - ((a + 1 : ℕ) : ℤ) = 2 * (n : ℤ) - 1 - (a : ℤ) by omega,
      show 2 * ((n - 1 : ℕ) : ℤ) = 2 * (n : ℤ) - 2 by omega] at hrec
    exact hrec

/-- Odd-index formula for `g_{a,1}(2n + 1)` when `a ≥ 3` is odd. -/
theorem g_odd_one_two_mul_add_one {a : ℕ} (ha : 3 ≤ a) (hodd : Odd a) (n : ℕ) :
    metaG a 1 (2 * n + 1 : ℤ) = if n < a - 1 then 1 else a + 1 := by
  by_cases hlt : n < a - 1
  · rw [ite_eq_left hlt]; exact (g_one_lt_pred ha hlt).2
  · rw [ite_eq_right hlt]
    by_cases heq : n = a - 1
    · rw [heq]; exact (g_one_at_pred ha).2
    · obtain ⟨m, hm⟩ : ∃ m, n = m + a := ⟨n - a, by omega⟩
      rw [hm]; exact (g_odd_one_ge_a ha hodd m).1

end CaseAGeThreeBOne

/-! ### Case `a = 1, b ≥ 3` (`main.tex:804-823`) -/

section CaseAOneBGeThree

private lemma g_one_ge_three_lt {b : ℕ} (hb : 3 ≤ b) {n : ℕ} (hn : n < b - 1) :
    metaG 1 b (2 * n : ℤ) = 1 ∧ metaG 1 b (2 * n + 1 : ℤ) = b + n := by
  have hb1 : 1 ≤ b := by omega
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨ihe, iho⟩ := ih (by omega)
    have heven : metaG 1 b (2 * ((n + 1 : ℕ) : ℤ)) = 1 := by
      rw [metaG_even_succ le_rfl hb1 n, iho, ihe, metaG_of_neg 1 b (by omega), Nat.zero_add]
    refine ⟨heven, ?_⟩
    rw [metaG_odd_succ le_rfl hb1 n, heven, iho,
      show 2 * (n : ℤ) + 3 - (1 : ℕ) = 2 * ((n + 1 : ℕ) : ℤ) by omega, heven]; omega

private lemma g_one_ge_three_ge {b : ℕ} (hb : 3 ≤ b) (m : ℕ) :
    metaG 1 b (2 * ((m + (b - 1) : ℕ) : ℤ)) = 2 ∧
      metaG 1 b (2 * ((m + (b - 1) : ℕ) : ℤ) + 1) = 2 ^ (m + 2) * (b - 1) ∧
      2 * (m + (b - 1)) + 2 < metaG 1 b (2 * ((m + (b - 1) : ℕ) : ℤ) + 1) := by
  have hb1 : 1 ≤ b := by omega
  induction m with
  | zero =>
    obtain ⟨ihe_prev, iho_prev⟩ := g_one_ge_three_lt hb (n := b - 2) (by omega)
    have heven : metaG 1 b (2 * ((0 + (b - 1) : ℕ) : ℤ)) = 2 := by
      rw [show 0 + (b - 1) = (b - 2) + 1 by omega, metaG_even_succ le_rfl hb1 (b - 2),
        iho_prev, ihe_prev,
        show 2 * ((b - 2 : ℕ) : ℤ) + 2 - ((b + (b - 2) : ℕ) : ℤ) = 0 by omega, metaG_zero]
    have hodd : metaG 1 b (2 * ((0 + (b - 1) : ℕ) : ℤ) + 1) = 2 ^ (0 + 2) * (b - 1) := by
      rw [show 0 + (b - 1) = (b - 2) + 1 by omega] at heven ⊢
      rw [metaG_odd_succ le_rfl hb1 (b - 2), heven, iho_prev,
        show 2 * ((b - 2 : ℕ) : ℤ) + 3 - (2 : ℕ) = 2 * ((b - 2 : ℕ) : ℤ) + 1 by omega, iho_prev]
      omega
    refine ⟨heven, hodd, ?_⟩
    rw [hodd]; norm_num; omega
  | succ m ih =>
    obtain ⟨ihe, iho, ihgt⟩ := ih
    have hs : m + 1 + (b - 1) = (m + (b - 1)) + 1 := by omega
    have heven : metaG 1 b (2 * ((m + 1 + (b - 1) : ℕ) : ℤ)) = 2 := by
      rw [hs, metaG_even_succ le_rfl hb1 (m + (b - 1)), ihe, metaG_of_neg 1 b (by omega),
        Nat.zero_add]
    have hodd : metaG 1 b (2 * ((m + 1 + (b - 1) : ℕ) : ℤ) + 1) = 2 ^ (m + 1 + 2) * (b - 1) := by
      rw [hs] at heven ⊢
      rw [metaG_odd_succ le_rfl hb1 (m + (b - 1)), heven,
        show 2 * ((m + (b - 1) : ℕ) : ℤ) + 3 - (2 : ℕ) = 2 * ((m + (b - 1) : ℕ) : ℤ) + 1 by omega,
        iho]; ring
    refine ⟨heven, hodd, ?_⟩
    rw [hodd, show m + 1 + 2 = (m + 2) + 1 by omega, Nat.pow_succ]
    have h1 : 2 * (m + (b - 1)) + 2 < 2 ^ (m + 2) * (b - 1) := by rwa [← iho]
    have h2 : 2 ^ (m + 2) * 2 * (b - 1) = 2 * (2 ^ (m + 2) * (b - 1)) := by ring
    omega

/-- Even-index formula for `g_{1,b}(2n)` when `b ≥ 3`. -/
theorem g_one_ge_three_two_mul {b : ℕ} (hb : 3 ≤ b) (n : ℕ) :
    metaG 1 b (2 * n : ℤ) = if n < b - 1 then 1 else 2 := by
  by_cases hlt : n < b - 1
  · rw [ite_eq_left hlt]; exact (g_one_ge_three_lt hb hlt).1
  · rw [ite_eq_right hlt]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + (b - 1) := ⟨n - (b - 1), by omega⟩
    exact (g_one_ge_three_ge hb m).1

/-- Odd-index formula for `g_{1,b}(2n + 1)` when `b ≥ 3`. -/
theorem g_one_ge_three_two_mul_add_one {b : ℕ} (hb : 3 ≤ b) (n : ℕ) :
    metaG 1 b (2 * n + 1 : ℤ) = if n < b - 1 then b + n else 2 ^ (n + 3 - b) * (b - 1) := by
  by_cases hlt : n < b - 1
  · rw [ite_eq_left hlt]; exact (g_one_ge_three_lt hb hlt).2
  · rw [ite_eq_right hlt]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + (b - 1) := ⟨n - (b - 1), by omega⟩
    rw [show m + (b - 1) + 3 - b = m + 2 by omega]
    exact (g_one_ge_three_ge hb m).2.1

end CaseAOneBGeThree

/-! ### Sporadic cases `(a, b) ∈ {(1, 1), (1, 2), (2, 1)}` (`main.tex:828-844`) -/

section SporadicCases

private lemma g11_vals :
    metaG 1 1 2 = 2 ∧ metaG 1 1 3 = 2 ∧ metaG 1 1 4 = 4 ∧
      metaG 1 1 5 = 3 ∧ metaG 1 1 6 = 6 ∧ metaG 1 1 7 = 4 := by
  have step : ∀ n : ℕ, metaG 1 1 (n + 2 : ℤ) =
      metaG 1 1 ((n + 2 : ℤ) - metaG 1 1 (n + 1 : ℤ)) + metaG 1 1 (n : ℤ) :=
    metaG_add_two le_rfl le_rfl
  have h2 : metaG 1 1 2 = 2 := by simpa using step 0
  have h3 : metaG 1 1 3 = 2 := by simpa [h2] using step 1
  have h4 : metaG 1 1 4 = 4 := by simpa [h3, h2] using step 2
  have h5 : metaG 1 1 5 = 3 := by simpa [h4, h3] using step 3
  have h6 : metaG 1 1 6 = 6 := by simpa [h5, h4, h3] using step 4
  exact ⟨h2, h3, h4, h5, h6, by simpa [h6, h5] using step 5⟩

private lemma g11_ge_eight (k : ℕ) :
    2 * k + 9 < metaG 1 1 (2 * k + 8 : ℤ) ∧ metaG 1 1 (2 * k + 9 : ℤ) = 4 := by
  obtain ⟨h2, _, h4, _, h6, h7⟩ := g11_vals
  induction k with
  | zero =>
    have h8 : metaG 1 1 8 = 10 := by
      simpa [h7, h6, h4] using metaG_add_two (a := 1) (b := 1) le_rfl le_rfl 6
    have h9 : metaG 1 1 9 = 4 := by
      simpa [h8, h7] using metaG_add_two (a := 1) (b := 1) le_rfl le_rfl 7
    exact ⟨by simpa using (by omega : 9 < metaG 1 1 8), h9⟩
  | succ k ih =>
    obtain ⟨ihgt, iheq⟩ := ih
    have heven_gt : 2 * (k + 1) + 9 < metaG 1 1 (2 * ((k + 1 : ℕ) : ℤ) + 8) := by
      rw [metaG_step_add 1 1 le_rfl le_rfl (by omega) k,
        show 2 * (k : ℤ) + 8 + 1 = 2 * (k : ℤ) + 9 by omega, iheq,
        show 2 * (k : ℤ) + 8 + 2 - (4 : ℕ) = 2 * ((k + 3 : ℕ) : ℤ) by omega]
      have hm := g_even_monotone 1 1 (show 1 ≤ k + 3 by omega)
      simp only [Nat.cast_one, Int.reduceMul] at hm; rw [h2] at hm; omega
    refine ⟨heven_gt, ?_⟩
    rw [metaG_step_add 1 1 le_rfl le_rfl (by omega) k,
      show 2 * (k : ℤ) + 9 + 1 = 2 * ((k + 1 : ℕ) : ℤ) + 8 by omega, iheq,
      metaG_of_neg 1 1 (by omega), Nat.zero_add]

/-- Eventual odd-index constancy `g_{1,1}(2n + 7) = 4` for all `n : ℕ`. -/
theorem g11_two_mul_add_seven (n : ℕ) : metaG 1 1 (2 * n + 7 : ℤ) = 4 := by
  rcases n with _ | k
  · simpa using g11_vals.2.2.2.2.2
  · exact (g11_ge_eight k).2

/-- Eventual even-index linear recurrence `g_{1,1}(2n + 6) = g_{1,1}(2n + 4) + g_{1,1}(2n + 2)`
for all `n : ℕ`. -/
theorem g11_two_mul_add_six (n : ℕ) :
    metaG 1 1 (2 * n + 6 : ℤ) = metaG 1 1 (2 * n + 4 : ℤ) + metaG 1 1 (2 * n + 2 : ℤ) := by
  rcases n with _ | k
  · obtain ⟨h2, _, h4, _, h6, _⟩ := g11_vals; simp [h2, h4, h6]
  · rw [metaG_step_add 1 1 le_rfl le_rfl (by omega) k,
      show 2 * (k : ℤ) + 6 + 1 = 2 * (k : ℤ) + 7 by omega, g11_two_mul_add_seven k,
      show 2 * (k : ℤ) + 6 + 2 - (4 : ℕ) = 2 * ((k + 1 : ℕ) : ℤ) + 2 by omega,
      show 2 * (k : ℤ) + 6 = 2 * ((k + 1 : ℕ) : ℤ) + 4 by omega, add_comm]

private lemma g12_vals :
    metaG 1 2 2 = 2 ∧ metaG 1 2 3 = 4 ∧ metaG 1 2 4 = 3 ∧
      metaG 1 2 5 = 6 ∧ metaG 1 2 6 = 4 := by
  have step : ∀ n : ℕ, metaG 1 2 (n + 2 : ℤ) =
      metaG 1 2 ((n + 2 : ℤ) - metaG 1 2 (n + 1 : ℤ)) + metaG 1 2 (n : ℤ) :=
    metaG_add_two le_rfl (by omega)
  have h2 : metaG 1 2 2 = 2 := by simpa using step 0
  have h3 : metaG 1 2 3 = 4 := by simpa [h2] using step 1
  have h4 : metaG 1 2 4 = 3 := by simpa [h3, h2] using step 2
  have h5 : metaG 1 2 5 = 6 := by simpa [h4, h3, h2] using step 3
  exact ⟨h2, h3, h4, h5, by simpa [h5, h4] using step 4⟩

private lemma g12_ge_seven (k : ℕ) :
    2 * k + 8 < metaG 1 2 (2 * k + 7 : ℤ) ∧ metaG 1 2 (2 * k + 8 : ℤ) = 4 := by
  obtain ⟨h2, h3, _, h5, h6⟩ := g12_vals
  induction k with
  | zero =>
    have h7 : metaG 1 2 7 = 10 := by
      simpa [h6, h5, h3] using metaG_add_two (a := 1) (b := 2) le_rfl (by omega) 5
    have h8 : metaG 1 2 8 = 4 := by
      simpa [h7, h6] using metaG_add_two (a := 1) (b := 2) le_rfl (by omega) 6
    exact ⟨by simpa using (by omega : 8 < metaG 1 2 7), h8⟩
  | succ k ih =>
    obtain ⟨ihgt, iheq⟩ := ih
    have hodd_gt : 2 * (k + 1) + 8 < metaG 1 2 (2 * ((k + 1 : ℕ) : ℤ) + 7) := by
      rw [metaG_step_add 1 2 le_rfl (by omega) (by omega) k,
        show 2 * (k : ℤ) + 7 + 1 = 2 * (k : ℤ) + 8 by omega, iheq,
        show 2 * (k : ℤ) + 7 + 2 - (4 : ℕ) = 2 * ((k + 2 : ℕ) : ℤ) + 1 by omega]
      have hge := g_ge_b_of_odd (a := 1) (b := 2) (k + 2); omega
    refine ⟨hodd_gt, ?_⟩
    rw [metaG_step_add 1 2 le_rfl (by omega) (by omega) k,
      show 2 * (k : ℤ) + 8 + 1 = 2 * ((k + 1 : ℕ) : ℤ) + 7 by omega, iheq,
      metaG_of_neg 1 2 (by omega), Nat.zero_add]

/-- Eventual even-index constancy `g_{1,2}(2n + 6) = 4` for all `n : ℕ`. -/
theorem g12_two_mul_add_six (n : ℕ) : metaG 1 2 (2 * n + 6 : ℤ) = 4 := by
  rcases n with _ | k
  · simpa using g12_vals.2.2.2.2
  · exact (g12_ge_seven k).2

/-- Eventual odd-index linear recurrence `g_{1,2}(2n + 5) = g_{1,2}(2n + 3) + g_{1,2}(2n + 1)`
for all `n : ℕ`. -/
theorem g12_two_mul_add_five (n : ℕ) :
    metaG 1 2 (2 * n + 5 : ℤ) = metaG 1 2 (2 * n + 3 : ℤ) + metaG 1 2 (2 * n + 1 : ℤ) := by
  rcases n with _ | k
  · obtain ⟨_, h3, _, h5, _⟩ := g12_vals; simp [h3, h5]
  · rw [metaG_step_add 1 2 le_rfl (by omega) (by omega) k,
      show 2 * (k : ℤ) + 5 + 1 = 2 * (k : ℤ) + 6 by omega, g12_two_mul_add_six k,
      show 2 * (k : ℤ) + 5 + 2 - (4 : ℕ) = 2 * ((k + 1 : ℕ) : ℤ) + 1 by omega,
      show 2 * (k : ℤ) + 5 = 2 * ((k + 1 : ℕ) : ℤ) + 3 by omega, add_comm]

private lemma g21_vals :
    metaG 2 1 2 = 3 ∧ metaG 2 1 3 = 3 ∧ metaG 2 1 4 = 4 ∧
      metaG 2 1 5 = 4 ∧ metaG 2 1 6 = 7 ∧ metaG 2 1 7 = 6 := by
  have step : ∀ n : ℕ, metaG 2 1 (n + 2 : ℤ) =
      metaG 2 1 ((n + 2 : ℤ) - metaG 2 1 (n + 1 : ℤ)) + metaG 2 1 (n : ℤ) :=
    metaG_add_two (by omega) le_rfl
  have h2 : metaG 2 1 2 = 3 := by simpa using step 0
  have h3 : metaG 2 1 3 = 3 := by simpa [h2] using step 1
  have h4 : metaG 2 1 4 = 4 := by simpa [h3, h2] using step 2
  have h5 : metaG 2 1 5 = 4 := by simpa [h4, h3] using step 3
  have h6 : metaG 2 1 6 = 7 := by simpa [h5, h4, h2] using step 4
  exact ⟨h2, h3, h4, h5, h6, by simpa [h6, h5] using step 5⟩

private lemma g21_ge_seven (n : ℕ) :
    metaG 2 1 (2 * n + 7 : ℤ) = 6 ∧ 2 * n + 9 < metaG 2 1 (2 * n + 8 : ℤ) := by
  obtain ⟨h2, _, _, _, h6, h7⟩ := g21_vals
  induction n with
  | zero =>
    have h8 : metaG 2 1 8 = 10 := by
      simpa [h7, h6, h2] using metaG_add_two (a := 2) (b := 1) (by omega) le_rfl 6
    exact ⟨by simpa using h7, by simpa using (by omega : 9 < metaG 2 1 8)⟩
  | succ n ih =>
    obtain ⟨iheq, ihgt⟩ := ih
    have hodd_eq : metaG 2 1 (2 * ((n + 1 : ℕ) : ℤ) + 7) = 6 := by
      rw [metaG_step_add 2 1 (by omega) le_rfl (by omega) n,
        show 2 * (n : ℤ) + 7 + 1 = 2 * (n : ℤ) + 8 by omega, iheq,
        metaG_of_neg 2 1 (by omega), Nat.zero_add]
    refine ⟨hodd_eq, ?_⟩
    rw [metaG_step_add 2 1 (by omega) le_rfl (by omega) n,
      show 2 * (n : ℤ) + 8 + 1 = 2 * ((n + 1 : ℕ) : ℤ) + 7 by omega, hodd_eq,
      show 2 * (n : ℤ) + 8 + 2 - (6 : ℕ) = 2 * ((n + 2 : ℕ) : ℤ) by omega]
    have hge := g_ge_a_of_even (a := 2) (b := 1) (n + 2); omega

/-- Eventual odd-index constancy `g_{2,1}(2n + 7) = 6` for all `n : ℕ`. -/
theorem g21_two_mul_add_seven (n : ℕ) : metaG 2 1 (2 * n + 7 : ℤ) = 6 :=
  (g21_ge_seven n).1

/-- Eventual even-index linear recurrence `g_{2,1}(2n + 8) = g_{2,1}(2n + 6) + g_{2,1}(2n + 2)`
for all `n : ℕ`. -/
theorem g21_two_mul_add_eight (n : ℕ) :
    metaG 2 1 (2 * n + 8 : ℤ) = metaG 2 1 (2 * n + 6 : ℤ) + metaG 2 1 (2 * n + 2 : ℤ) := by
  have hrec := metaG_step (a := 2) (b := 1) (by omega) le_rfl (n := 2 * (n : ℤ) + 6) (by omega)
  rw [show 2 * (n : ℤ) + 6 + 2 = 2 * (n : ℤ) + 8 by omega,
    show 2 * (n : ℤ) + 6 + 1 = 2 * (n : ℤ) + 7 by omega] at hrec
  rw [hrec, g21_two_mul_add_seven n,
    show 2 * (n : ℤ) + 8 - (6 : ℕ) = 2 * (n : ℤ) + 2 by omega, add_comm]

end SporadicCases

end Papers.arxiv_2204_04011
