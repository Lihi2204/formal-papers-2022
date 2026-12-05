module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gérsica Freitas, Jean Lelis, Elaine Silva,
   "A Jacobi Symbol Criterion Involving k-Fibonacci and k-Lucas numbers and Integer Points on
   Elliptic Curves", arXiv:2203.11755 (v1), https://arxiv.org/abs/2203.11755v1.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2203_11755.JacobiCriterion
public import Papers.arxiv_2203_11755.Mod2800
public import Papers.arxiv_2203_11755.Mod67

/-!
# Classification of Integer Points on $y^2 = 5 x^2 (x + 3)^2 + 4 (-1)^n$

This module completes Section 3 of Gérsica Freitas, Jean Lelis, and Elaine Silva,
*A Jacobi Symbol Criterion Involving $k$-Fibonacci and $k$-Lucas numbers and Integer Points on
Elliptic Curves* (`arXiv:2203.11755v1`), under standard Lean axioms.

Combining the quartic Pell reduction (`LinearRecurrence.sq_eq_mul_sq_add_four_mul_neg_one_pow_iff`),
the master Jacobi symbol criterion (`LinearRecurrence.jacobiSym_four_mul_fib_two_mul_add_nine`,
`LinearRecurrence.jacobiSym_neg_four_mul_fib_two_mul_add_nine`), the modulo-`2800` sieve and
modulo-`7` Jacobi evaluation (`Mod2800`), and the modulo-`67` and `w = 3` modulo-`469` Jacobi
evaluations (`Mod67`), we classify all solutions `(n, x) : ℕ × ℤ` to `-F_n = x * (x + 3)` and
`F_n = x * (x + 3)` and deduce the complete determination of integer points on the quartic genus-`1`
elliptic curves $y^2 = 5 x^2 (x + 3)^2 + 4 (-1)^n$.

## Main declarations

* `Nat.neg_fib_eq_mul_add_three_iff`, `Nat.exists_nat_neg_fib_eq_mul_add_three_iff`: complete
  solution sets of `-(Nat.fib n : ℤ) = x * (x + 3)` over `ℕ × ℤ`
  (`{(-3, 0), (-2, 3), (-1, 3), (0, 0)}`, i.e. `x ∈ {-3, -2, -1, 0}`).
* `Nat.not_exists_pos_fib_eq_mul_add_three`, `Nat.fib_eq_mul_add_three_iff`,
  `Nat.fib_eq_mul_add_three_nat_iff`: proof that `(Nat.fib n : ℤ) = x * (x + 3)` has no solution
  with `0 < n`, so the full solution set over `ℕ × ℤ` is `{(-3, 0), (0, 0)}` (and `{(0, 0)}` over
  `ℕ × ℕ`).
* `Int.sq_eq_five_mul_sq_add_four_mul_neg_one_pow_iff`,
  `Int.sq_eq_five_mul_sq_add_four_mul_negOnePow_iff`: complete classification of integer points
  `(x, y)` on $y^2 = 5 x^2 (x + 3)^2 + 4 (-1)^n$ for every `n : ℕ` (respectively `n : ℤ`),
  showing `(x, y) ∈ {(-3, ±2), (0, ±2)}` when `Even n` and `(x, y) ∈ {(-2, ±4), (-1, ±4)}` when
  `Odd n`.
* `Int.sq_eq_five_mul_sq_add_four_iff`, `Int.sq_eq_five_mul_sq_sub_four_iff`: explicit `+4` and
  `-4` elliptic-curve specializations.
* `Int.fib_lucas_index_of_sq_eq_five_mul_sq_add_four_mul_neg_one_pow`: characterization of the
  Pell Fibonacci–Lucas index triples `(x, y, m)` in `{(-3, ±2, 0), (-2, ±4, 3), (-1, ±4, 3),
  (0, ±2, 0)}`.
* `Int.sq_eq_five_mul_sq_add_four_mul_neg_one_pow_counterexamples`: compiling counterexamples for
  the literal `(x, y, n)` statement discrepancy in Theorem 2 and the proof-overview omissions in
  Section 3.

## Source correspondence

From `main.tex` (`arXiv:2203.11755v1`, Section 3,
`\label{section 3}`):
* Lines 269–270, 276 (`-F_n = x(x + 3)` and `+F_n = x(x + 3)`):
  `Nat.neg_fib_eq_mul_add_three_iff`, `Nat.exists_nat_neg_fib_eq_mul_add_three_iff`,
  `Nat.not_exists_pos_fib_eq_mul_add_three`, `Nat.fib_eq_mul_add_three_iff`,
  `Nat.fib_eq_mul_add_three_nat_iff`.
* Lines 272–274, 406–454 (Theorem 2, `\label{theo2}`, Case 1 and Case 2):
  `Int.sq_eq_five_mul_sq_add_four_mul_neg_one_pow_iff`,
  `Int.sq_eq_five_mul_sq_add_four_mul_negOnePow_iff`, `Int.sq_eq_five_mul_sq_add_four_iff`,
  `Int.sq_eq_five_mul_sq_sub_four_iff`,
  `Int.fib_lucas_index_of_sq_eq_five_mul_sq_add_four_mul_neg_one_pow`.
-/

@[expose] public section

namespace Papers.arxiv_2203_11755

namespace Nat

/-! ### Solutions to `-F_n = x * (x + 3)` over `ℕ × ℤ` -/

/-- Complete classification of solutions `(n, x) : ℕ × ℤ` to `-(Nat.fib n : ℤ) = x * (x + 3)`:
the only solutions are `(0, -3)`, `(3, -2)`, `(3, -1)`, and `(0, 0)`. -/
theorem neg_fib_eq_mul_add_three_iff {n : ℕ} {x : ℤ} :
    -(Nat.fib n : ℤ) = x * (x + 3) ↔
      (x = -3 ∧ n = 0) ∨ (x = -2 ∧ n = 3) ∨ (x = -1 ∧ n = 3) ∨ (x = 0 ∧ n = 0) := by
  constructor
  · intro h
    have hsq : (2 * x + 3) ^ 2 + 4 * (Nat.fib n : ℤ) = 9 := by
      linear_combination -4 * h
    have hnn : 0 ≤ (2 * x + 3) ^ 2 := sq_nonneg (2 * x + 3)
    have hfib_le : Nat.fib n ≤ 2 := by omega
    have hn_lt : n < 4 := by
      by_contra hge
      have hle4 : 4 ≤ n := by omega
      have hmono : Nat.fib 4 ≤ Nat.fib n := Nat.fib_mono hle4
      have hf4 : Nat.fib 4 = 3 := by decide
      omega
    interval_cases n
    · have hx : x * (x + 3) = 0 := by simpa using h.symm
      rcases Int.mul_eq_zero.mp hx with rfl | hx3
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
      · exact Or.inl ⟨by omega, rfl⟩
    · exfalso
      have hpar : (2 : ℤ) ∣ x * (x + 3) := by
        rcases Int.even_or_odd x with ⟨t, rfl⟩ | ⟨t, rfl⟩
        · exact ⟨t * ((t + t) + 3), by ring⟩
        · exact ⟨(2 * t + 1) * (t + 2), by ring⟩
      rw [← h, Nat.fib_one, Nat.cast_one] at hpar
      exact absurd hpar (by decide)
    · exfalso
      have hpar : (2 : ℤ) ∣ x * (x + 3) := by
        rcases Int.even_or_odd x with ⟨t, rfl⟩ | ⟨t, rfl⟩
        · exact ⟨t * ((t + t) + 3), by ring⟩
        · exact ⟨(2 * t + 1) * (t + 2), by ring⟩
      rw [← h, Nat.fib_two, Nat.cast_one] at hpar
      exact absurd hpar (by decide)
    · have hf3 : (Nat.fib 3 : ℤ) = 2 := by decide
      rw [hf3] at h
      have hx : (x + 1) * (x + 2) = 0 := by linear_combination -h
      rcases Int.mul_eq_zero.mp hx with hx1 | hx2
      · exact Or.inr (Or.inr (Or.inl ⟨by omega, rfl⟩))
      · exact Or.inr (Or.inl ⟨by omega, rfl⟩)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide

/-- Existence form for `-F_n = x * (x + 3)`: an integer `x : ℤ` satisfies
`-(Nat.fib n : ℤ) = x * (x + 3)` for some `n : ℕ` if and only if `x ∈ {-3, -2, -1, 0}`. -/
theorem exists_nat_neg_fib_eq_mul_add_three_iff {x : ℤ} :
    (∃ n : ℕ, -(Nat.fib n : ℤ) = x * (x + 3)) ↔
      x = -3 ∨ x = -2 ∨ x = -1 ∨ x = 0 := by
  constructor
  · rintro ⟨n, hn⟩
    rw [neg_fib_eq_mul_add_three_iff] at hn
    rcases hn with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0, by decide⟩
    · exact ⟨3, by decide⟩
    · exact ⟨3, by decide⟩
    · exact ⟨0, by decide⟩

/-! ### Solutions to `F_n = x * (x + 3)` over `ℕ × ℤ` via the Jacobi criterion -/

private lemma two_pow_add_one_mod_six (u : ℕ) :
    2 ^ (u + 1) % 6 = 2 ∨ 2 ^ (u + 1) % 6 = 4 := by
  induction u with
  | zero => simp
  | succ u ih =>
    rw [Nat.pow_succ]
    rcases ih with h2 | h4 <;> omega

private lemma two_pow_mod_six_eq_two_or_four {w : ℕ} (hw : 1 ≤ w) :
    2 ^ w % 6 = 2 ∨ 2 ^ w % 6 = 4 := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le' hw
  exact two_pow_add_one_mod_six u

private lemma two_pow_mul_175_mod_six_eq_two_or_four {w : ℕ} (hw : 1 ≤ w) :
    (2 ^ w * 5 ^ 2 * 7) % 6 = 2 ∨ (2 ^ w * 5 ^ 2 * 7) % 6 = 4 := by
  have h175 : (2 ^ w * 5 ^ 2 * 7) % 6 = (2 ^ w * 175) % 6 := by
    rw [show 2 ^ w * 5 ^ 2 * 7 = 2 ^ w * 175 by ring]
  rw [h175, Nat.mul_mod]
  rcases two_pow_mod_six_eq_two_or_four hw with h2 | h4 <;> omega

private lemma sixteen_dvd_two_pow {w : ℕ} (hw : 4 ≤ w) : 2 ^ w % 16 = 0 := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hw
  rw [Nat.pow_add]
  omega

private lemma jacobiSym_469_eq_one_of_mod_seven_mod_67 {a : ℤ}
    (h7 : jacobiSym a 7 = 1) (h67 : jacobiSym a 67 = 1) :
    jacobiSym a 469 = 1 := by
  rw [show (469 : ℕ) = 7 * 67 by norm_num,
    jacobiSym.mul_right' a (by decide) (by decide), h7, h67, one_mul]

private lemma isCoprime_469_of_jacobiSym_eq_one {a : ℤ} (h : jacobiSym a 469 = 1) :
    IsCoprime a 469 := by
  have hne : jacobiSym a 469 ≠ 0 := by omega
  have hgcd : a.gcd 469 = 1 := by
    by_contra hbad
    exact hne (jacobiSym.eq_zero_iff.mpr ⟨by decide, hbad⟩)
  exact Int.isCoprime_iff_gcd_eq_one.mpr hgcd

private lemma contra_of_jacobiSym_469_pos {n k g : ℕ} {x : ℤ}
    (hn : n = 2 * k * g) (hg1 : g % 4 = 1) (hk6 : k % 6 = 2 ∨ k % 6 = 4)
    (hfib : (Nat.fib n : ℤ) = x * (x + 3))
    (hJ469 : jacobiSym (8 * (Nat.fib k : ℤ) + 9 * (Nat.lucas k : ℤ)) 469 = 1) :
    False := by
  have hcop := isCoprime_469_of_jacobiSym_eq_one hJ469
  have hcrit := LinearRecurrence.jacobiSym_four_mul_fib_two_mul_add_nine hk6 hcop
  rw [hJ469] at hcrit
  have hred := jacobiSym_four_mul_fib_two_mul_mul_add_nine_of_mod_four_eq_one (k := k) hg1
  rw [← hn, hcrit] at hred
  have hsq : IsSquare (4 * (Nat.fib n : ℤ) + 9) := ⟨2 * x + 3, by rw [hfib]; ring⟩
  exact jacobiSym.ne_neg_one_of_isSquare hsq (Nat.lucas (2 * k)) hred

private lemma contra_of_jacobiSym_469_neg {n k g : ℕ} {x : ℤ}
    (hn : n = 2 * k * g) (hg3 : g % 4 = 3) (hk6 : k % 6 = 2 ∨ k % 6 = 4)
    (hfib : (Nat.fib n : ℤ) = x * (x + 3))
    (hJ469 : jacobiSym (-8 * (Nat.fib k : ℤ) + 9 * (Nat.lucas k : ℤ)) 469 = 1) :
    False := by
  have hcop := isCoprime_469_of_jacobiSym_eq_one hJ469
  have hcrit := LinearRecurrence.jacobiSym_neg_four_mul_fib_two_mul_add_nine hk6 hcop
  rw [hJ469] at hcrit
  have hred := jacobiSym_four_mul_fib_two_mul_mul_add_nine_of_mod_four_eq_three (k := k) hg3
  rw [← hn, hcrit] at hred
  have hsq : IsSquare (4 * (Nat.fib n : ℤ) + 9) := ⟨2 * x + 3, by rw [hfib]; ring⟩
  exact jacobiSym.ne_neg_one_of_isSquare hsq (Nat.lucas (2 * k)) hred

/-- There is no positive natural index `n > 0` and integer `x : ℤ` such that
`(Nat.fib n : ℤ) = x * (x + 3)`. -/
theorem not_exists_pos_fib_eq_mul_add_three :
    ¬ ∃ n : ℕ, 0 < n ∧ ∃ x : ℤ, (Nat.fib n : ℤ) = x * (x + 3) := by
  rintro ⟨n, hn_pos, x, hfib⟩
  obtain ⟨q, hq⟩ := dvd_2800_of_fib_eq_mul_add_three hfib
  have hq0 : q ≠ 0 := by omega
  obtain ⟨v, t, h2t, hqt⟩ := Nat.exists_eq_pow_mul_and_not_dvd hq0 2 (by decide)
  set w : ℕ := v + 3
  have hn_eq : n = 2 * 2 ^ w * 5 ^ 2 * 7 * t := by
    rw [hq, hqt, show w = v + 3 from rfl, Nat.pow_add]
    ring
  have ht_odd : t % 2 = 1 := by
    rw [Nat.dvd_iff_mod_eq_zero] at h2t
    omega
  have ht4 : t % 4 = 1 ∨ t % 4 = 3 := by omega
  by_cases hw3 : w = 3
  · rcases ht4 with ht1 | ht3
    · exact contra_of_jacobiSym_469_pos (k := 56) (g := 5 ^ 2 * t)
        (by rw [hn_eq, hw3]; ring) (by omega) (Or.inl rfl) hfib
        jacobiSym_eight_fib_add_nine_lucas_56_469
    · exact contra_of_jacobiSym_469_pos (k := 200) (g := 7 * t)
        (by rw [hn_eq, hw3]; ring) (by omega) (Or.inl rfl) hfib
        jacobiSym_eight_fib_add_nine_lucas_200_469
  · have hw4 : 4 ≤ w := by omega
    have hk16_pow : 2 ^ w % 16 = 0 := sixteen_dvd_two_pow hw4
    have hk16_mul : (2 ^ w * 5 ^ 2 * 7) % 16 = 0 := by
      rw [Nat.mul_mod, Nat.mul_mod (2 ^ w), hk16_pow]
      norm_num
    have hk6_pow := two_pow_mod_six_eq_two_or_four (by omega : 1 ≤ w)
    have hk6_mul := two_pow_mul_175_mod_six_eq_two_or_four (by omega : 1 ≤ w)
    rcases ht4 with ht1 | ht3
    · have hsplit :
          (w % 8 = 0 ∨ w % 8 = 3 ∨ w % 8 = 5 ∨ w % 8 = 6 ∨ w % 8 = 7) ∨
            (w % 8 = 1 ∨ w % 8 = 2 ∨ w % 8 = 4) := by omega
      rcases hsplit with hres | hres
      · exact contra_of_jacobiSym_469_neg (k := 2 ^ w) (g := 5 ^ 2 * 7 * t)
          (by rw [hn_eq]; ring) (by omega) hk6_pow hfib
          (jacobiSym_469_eq_one_of_mod_seven_mod_67
            (jacobiSym_neg_eight_mul_fib_add_nine_mul_lucas_seven hk16_pow)
            (jacobiSym_neg_eight_fib_add_nine_lucas_two_pow_67 (by omega) hres))
      · exact contra_of_jacobiSym_469_pos (k := 2 ^ w * 5 ^ 2 * 7) (g := t)
          (by rw [hn_eq]; ring) ht1 hk6_mul hfib
          (jacobiSym_469_eq_one_of_mod_seven_mod_67
            (jacobiSym_eight_mul_fib_add_nine_mul_lucas_seven hk16_mul)
            (jacobiSym_eight_fib_add_nine_lucas_two_pow_mul_175_67 (by omega) hres))
    · have hsplit :
          (w % 8 = 1 ∨ w % 8 = 2 ∨ w % 8 = 3 ∨ w % 8 = 4 ∨ w % 8 = 7) ∨
            (w % 8 = 0 ∨ w % 8 = 5 ∨ w % 8 = 6) := by omega
      rcases hsplit with hres | hres
      · exact contra_of_jacobiSym_469_pos (k := 2 ^ w) (g := 5 ^ 2 * 7 * t)
          (by rw [hn_eq]; ring) (by omega) hk6_pow hfib
          (jacobiSym_469_eq_one_of_mod_seven_mod_67
            (jacobiSym_eight_mul_fib_add_nine_mul_lucas_seven hk16_pow)
            (jacobiSym_eight_fib_add_nine_lucas_two_pow_67 (by omega) hres))
      · exact contra_of_jacobiSym_469_neg (k := 2 ^ w * 5 ^ 2 * 7) (g := t)
          (by rw [hn_eq]; ring) ht3 hk6_mul hfib
          (jacobiSym_469_eq_one_of_mod_seven_mod_67
            (jacobiSym_neg_eight_mul_fib_add_nine_mul_lucas_seven hk16_mul)
            (jacobiSym_neg_eight_fib_add_nine_lucas_two_pow_mul_175_67 (by omega) hres))

/-- Complete classification of solutions `(n, x) : ℕ × ℤ` to `(Nat.fib n : ℤ) = x * (x + 3)`:
the only solutions are `(0, -3)` and `(0, 0)`. -/
theorem fib_eq_mul_add_three_iff {n : ℕ} {x : ℤ} :
    (Nat.fib n : ℤ) = x * (x + 3) ↔ (x = -3 ∧ n = 0) ∨ (x = 0 ∧ n = 0) := by
  constructor
  · intro h
    have hn0 : n = 0 := by
      by_contra hne
      exact not_exists_pos_fib_eq_mul_add_three ⟨n, Nat.pos_of_ne_zero hne, x, h⟩
    subst hn0
    have hx : x * (x + 3) = 0 := by simpa using h.symm
    rcases Int.mul_eq_zero.mp hx with rfl | hx3
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl ⟨by omega, rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num

/-- Natural-number specialization of `Nat.fib_eq_mul_add_three_iff`: for `n, x : ℕ`,
`Nat.fib n = x * (x + 3)` holds if and only if `x = 0 ∧ n = 0`. -/
theorem fib_eq_mul_add_three_nat_iff {n x : ℕ} :
    Nat.fib n = x * (x + 3) ↔ x = 0 ∧ n = 0 := by
  have hcast : (Nat.fib n : ℤ) = (x : ℤ) * ((x : ℤ) + 3) ↔ Nat.fib n = x * (x + 3) := by
    exact_mod_cast Iff.rfl
  rw [← hcast, fib_eq_mul_add_three_iff]
  omega

end Nat

namespace Int

/-! ### Integer points on `y ^ 2 = 5 * x ^ 2 * (x + 3) ^ 2 + 4 * (-1) ^ n` -/

/-- **Characterization of the Pell Fibonacci–Lucas index `m : ℕ`**: integer triples `(x, y, m)`
satisfy `x * (x + 3) = ± Nat.fib m` and `y = ± Nat.lucas m` if and only if
`(x, y, m) ∈ {(-3, ±2, 0), (-2, ±4, 3), (-1, ±4, 3), (0, ±2, 0)}`. -/
theorem fib_lucas_index_of_sq_eq_five_mul_sq_add_four_mul_neg_one_pow
    {x y : ℤ} {m : ℕ} :
    ((x * (x + 3) = (Nat.fib m : ℤ) ∨ x * (x + 3) = -(Nat.fib m : ℤ)) ∧
      (y = (Nat.lucas m : ℤ) ∨ y = -(Nat.lucas m : ℤ))) ↔
      (x = -3 ∧ (y = 2 ∨ y = -2) ∧ m = 0) ∨
      (x = -2 ∧ (y = 4 ∨ y = -4) ∧ m = 3) ∨
      (x = -1 ∧ (y = 4 ∨ y = -4) ∧ m = 3) ∨
      (x = 0 ∧ (y = 2 ∨ y = -2) ∧ m = 0) := by
  have hl0 : (Nat.lucas 0 : ℤ) = 2 := by simp [Nat.lucas_zero]
  have hl3 : (Nat.lucas 3 : ℤ) = 4 := by
    rw [Nat.lucas_add_two, Nat.lucas_one, Nat.lucas_two]
    norm_num
  constructor
  · rintro ⟨hF, hL⟩
    rcases hF with hFpos | hFneg
    · obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := Nat.fib_eq_mul_add_three_iff.mp hFpos.symm
      · exact Or.inl ⟨rfl, by rwa [hl0] at hL, rfl⟩
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, by rwa [hl0] at hL, rfl⟩))
    · have hFneg' : -(Nat.fib m : ℤ) = x * (x + 3) := by linarith
      obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ :=
        Nat.neg_fib_eq_mul_add_three_iff.mp hFneg'
      · exact Or.inl ⟨rfl, by rwa [hl0] at hL, rfl⟩
      · exact Or.inr (Or.inl ⟨rfl, by rwa [hl3] at hL, rfl⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, by rwa [hl3] at hL, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, by rwa [hl0] at hL, rfl⟩))
  · rintro (⟨rfl, rfl | rfl, rfl⟩ | ⟨rfl, rfl | rfl, rfl⟩ |
      ⟨rfl, rfl | rfl, rfl⟩ | ⟨rfl, rfl | rfl, rfl⟩) <;>
      · simp only [Nat.fib_zero, Nat.cast_zero, hl0, hl3,
          show (Nat.fib 3 : ℤ) = 2 by decide]
        decide

/-- **Integer points on `y ^ 2 = 5 * x ^ 2 * (x + 3) ^ 2 + 4 * (-1) ^ n` (`n : ℕ`).**
An integer pair `(x, y)` satisfies the curve equation if and only if either `Even n` and
`(x, y) ∈ {(-3, ±2), (0, ±2)}`, or `Odd n` and `(x, y) ∈ {(-2, ±4), (-1, ±4)}`. -/
theorem sq_eq_five_mul_sq_add_four_mul_neg_one_pow_iff (x y : ℤ) (n : ℕ) :
    y ^ 2 = 5 * x ^ 2 * (x + 3) ^ 2 + 4 * (-1) ^ n ↔
      (Even n ∧ ((x = -3 ∧ y = 2) ∨ (x = -3 ∧ y = -2) ∨
        (x = 0 ∧ y = 2) ∨ (x = 0 ∧ y = -2))) ∨
      (Odd n ∧ ((x = -2 ∧ y = 4) ∨ (x = -2 ∧ y = -4) ∨
        (x = -1 ∧ y = 4) ∨ (x = -1 ∧ y = -4))) := by
  constructor
  · intro h
    have hred : y ^ 2 =
        (1 : ℤ) ^ 2 * ((1 : ℤ) ^ 2 + 4) * (x + 0) ^ 2 * (x + 3) ^ 2 + 4 * (-1) ^ n := by
      linarith
    obtain ⟨m, hmod, hF, hL⟩ :=
      (LinearRecurrence.sq_eq_mul_sq_add_four_mul_neg_one_pow_iff
        (k := 1) le_rfl 1 0 3 x y n).mp hred
    have hF' :
        x * (x + 3) = (Nat.fib m : ℤ) ∨ x * (x + 3) = -(Nat.fib m : ℤ) := by
      simpa [_root_.LinearRecurrence.kFib_one_eq_fib] using hF
    have hL' : y = (Nat.lucas m : ℤ) ∨ y = -(Nat.lucas m : ℤ) := by
      simpa [_root_.LinearRecurrence.kLucas_one_eq_lucas] using hL
    rcases fib_lucas_index_of_sq_eq_five_mul_sq_add_four_mul_neg_one_pow.mp ⟨hF', hL'⟩ with
      ⟨rfl, rfl | rfl, rfl⟩ | ⟨rfl, rfl | rfl, rfl⟩ |
      ⟨rfl, rfl | rfl, rfl⟩ | ⟨rfl, rfl | rfl, rfl⟩
    · exact Or.inl ⟨Nat.even_iff.mpr (by omega), Or.inl ⟨rfl, rfl⟩⟩
    · exact Or.inl ⟨Nat.even_iff.mpr (by omega), Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    · exact Or.inr ⟨Nat.odd_iff.mpr (by omega), Or.inl ⟨rfl, rfl⟩⟩
    · exact Or.inr ⟨Nat.odd_iff.mpr (by omega), Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    · exact Or.inr ⟨Nat.odd_iff.mpr (by omega), Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
    · exact Or.inr ⟨Nat.odd_iff.mpr (by omega), Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩
    · exact Or.inl ⟨Nat.even_iff.mpr (by omega), Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
    · exact Or.inl ⟨Nat.even_iff.mpr (by omega), Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩
  · rintro (⟨hn, hxy⟩ | ⟨hn, hxy⟩) <;>
      · rw [hn.neg_one_pow]
        rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num

/-- **Integer points on `y ^ 2 = 5 * x ^ 2 * (x + 3) ^ 2 + 4 * n.negOnePow` for arbitrary
`n : ℤ`.** -/
theorem sq_eq_five_mul_sq_add_four_mul_negOnePow_iff (x y n : ℤ) :
    y ^ 2 = 5 * x ^ 2 * (x + 3) ^ 2 + 4 * (n.negOnePow : ℤ) ↔
      (Even n ∧ ((x = -3 ∧ y = 2) ∨ (x = -3 ∧ y = -2) ∨
        (x = 0 ∧ y = 2) ∨ (x = 0 ∧ y = -2))) ∨
      (Odd n ∧ ((x = -2 ∧ y = 4) ∨ (x = -2 ∧ y = -4) ∨
        (x = -1 ∧ y = 4) ∨ (x = -1 ∧ y = -4))) := by
  rcases Int.even_or_odd n with hn | hn
  · have hnot : ¬ Odd n := Int.not_odd_iff_even.mpr hn
    have h0 := sq_eq_five_mul_sq_add_four_mul_neg_one_pow_iff x y 0
    rw [pow_zero] at h0
    rw [Int.negOnePow_even n hn, Units.val_one, h0]
    simp [hn, hnot]
  · have hnot : ¬ Even n := Int.not_even_iff_odd.mpr hn
    have h1 := sq_eq_five_mul_sq_add_four_mul_neg_one_pow_iff x y 1
    rw [pow_one] at h1
    rw [Int.negOnePow_odd n hn, Units.val_neg, Units.val_one, h1]
    simp [hn, hnot]

/-- **Integer points on the `+4` curve `y ^ 2 = 5 * x ^ 2 * (x + 3) ^ 2 + 4`**:
exact solution set `{(-3, ±2), (0, ±2)}`. -/
theorem sq_eq_five_mul_sq_add_four_iff (x y : ℤ) :
    y ^ 2 = 5 * x ^ 2 * (x + 3) ^ 2 + 4 ↔
      (x = -3 ∧ y = 2) ∨ (x = -3 ∧ y = -2) ∨ (x = 0 ∧ y = 2) ∨ (x = 0 ∧ y = -2) := by
  have h0 := sq_eq_five_mul_sq_add_four_mul_neg_one_pow_iff x y 0
  have hev0 : Even (0 : ℕ) := Nat.even_iff.mpr rfl
  have hodd0 : ¬ Odd (0 : ℕ) := by decide
  simp only [pow_zero, mul_one, hev0, true_and, hodd0, false_and, or_false] at h0
  exact h0

/-- **Integer points on the `-4` curve `y ^ 2 = 5 * x ^ 2 * (x + 3) ^ 2 - 4`**:
exact solution set `{(-2, ±4), (-1, ±4)}`. -/
theorem sq_eq_five_mul_sq_sub_four_iff (x y : ℤ) :
    y ^ 2 = 5 * x ^ 2 * (x + 3) ^ 2 - 4 ↔
      (x = -2 ∧ y = 4) ∨ (x = -2 ∧ y = -4) ∨ (x = -1 ∧ y = 4) ∨ (x = -1 ∧ y = -4) := by
  have h1 := sq_eq_five_mul_sq_add_four_mul_neg_one_pow_iff x y 1
  have hev1 : ¬ Even (1 : ℕ) := by decide
  have hodd1 : Odd (1 : ℕ) := by decide
  simp only [pow_one, mul_neg_one, ← sub_eq_add_neg, hev1, false_and, false_or, hodd1,
    true_and] at h1
  exact h1

/-- **Compiling counterexamples to the literal triple statement and proof-overview claims in Section
3**:
1. `(x, y, n) = (0, 2, 2)` and `(-2, 4, 1)` satisfy `y ^ 2 = 5 * x ^ 2 * (x + 3) ^ 2 + 4 * (-1) ^ n`
   with `n ≠ 0` and `n ≠ 3`;
2. `(n, x) = (0, -3)` solves `(Nat.fib n : ℤ) = x * (x + 3)` with `x ≠ 0`;
3. `(-3, 2)` solves `y ^ 2 = 5 * x ^ 2 * (x + 3) ^ 2 + 4`, and `(-2, 4)` and `(-1, 4)` solve
   `y ^ 2 = 5 * x ^ 2 * (x + 3) ^ 2 - 4` (with `x ≠ 0`). -/
theorem sq_eq_five_mul_sq_add_four_mul_neg_one_pow_counterexamples :
    ((2 : ℤ) ^ 2 = 5 * (0 : ℤ) ^ 2 * (0 + 3) ^ 2 + 4 * (-1) ^ (2 : ℕ) ∧
        (2 : ℕ) ≠ 0 ∧ (2 : ℕ) ≠ 3) ∧
      ((4 : ℤ) ^ 2 = 5 * (-2 : ℤ) ^ 2 * (-2 + 3) ^ 2 + 4 * (-1) ^ (1 : ℕ) ∧
        (1 : ℕ) ≠ 0 ∧ (1 : ℕ) ≠ 3) ∧
      ((Nat.fib 0 : ℤ) = (-3 : ℤ) * (-3 + 3) ∧ (-3 : ℤ) ≠ 0) ∧
      ((2 : ℤ) ^ 2 = 5 * (-3 : ℤ) ^ 2 * (-3 + 3) ^ 2 + 4 ∧ (-3 : ℤ) ≠ 0) ∧
      ((4 : ℤ) ^ 2 = 5 * (-2 : ℤ) ^ 2 * (-2 + 3) ^ 2 - 4 ∧ (-2 : ℤ) ≠ 0) ∧
      ((4 : ℤ) ^ 2 = 5 * (-1 : ℤ) ^ 2 * (-1 + 3) ^ 2 - 4 ∧ (-1 : ℤ) ≠ 0) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

end Int

end Papers.arxiv_2203_11755
