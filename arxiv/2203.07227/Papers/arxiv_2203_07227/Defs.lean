module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Onnis, "On the general Smarandache's
   sigma product of digits", arXiv:2203.07227 (v2), https://arxiv.org/abs/2203.07227. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Data.Nat.Repdigit
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Smarandache's Sigma Product of Digits

This module defines the base-10 digit product function `digitProd` ($C(p)$), the even, odd, and
general Smarandache sigma-product-of-digits sequences (`evenSigmaProd`, `oddSigmaProd`,
`generalSigmaProd`, denoted $a(n)$, $b(n)$, $c(n)$), the interval contribution sums
(`evenContribSum`, `oddContribSum`), digit-product lemmas on base-10 repunits (`Nat.repunit 10`),
and the real analytic upper bound functions (`evenUpperBound`, `oddUpperBound`,
`generalUpperBound`, denoted $f(n)$, $g(n)$, $h(n)$).

## Main declarations

- `Papers.arxiv_2203_07227.digitProd`: product of base-10 digits of a natural number ($C(0) = 0$).
- `Papers.arxiv_2203_07227.prefixDigitProd`: digit product of a leading decimal prefix (with
  `prefixDigitProd 0 = 1`).
- `Papers.arxiv_2203_07227.evenSigmaProd`: $a(n) = \sum_{k=1}^{n} C(2k)$.
- `Papers.arxiv_2203_07227.oddSigmaProd`: $b(n) = \sum_{k=1}^{n} C(2k - 1)$.
- `Papers.arxiv_2203_07227.generalSigmaProd`: $c(n) = \sum_{k=1}^{n} C(k)$.
- `Papers.arxiv_2203_07227.evenContribSum` and `Papers.arxiv_2203_07227.oddContribSum`:
  sums of digit products over even or odd integers in a closed interval $[b, c]$.
- `Papers.arxiv_2203_07227.digitProd_eq_zero_of_lt_repunit`: vanishing of `digitProd` on
  `(k + 1)`-digit integers strictly below `Nat.repunit 10 (k + 1)`.
- `Papers.arxiv_2203_07227.log10FortyFive`: $\log_{10}(45)$.
- `Papers.arxiv_2203_07227.evenUpperBound`, `oddUpperBound`, `generalUpperBound`:
  the analytic upper bounds $f(n)$, $g(n)$, $h(n)$.

## Source correspondence

Formalizes Section 1 (, Definitions 1–3) and the upper-bound definitions
from Sections 2.3, 3.3, and 4.3 of Luca Onnis, *On the general Smarandache's sigma product of
digits*, `arXiv:2203.07227v2`, `main.tex`.

## Formalization Notes

In Definition 3(2) (`main.tex`, lines 84–87), the prose writes "even numbers" and "$C(b\to c)$"
where odd endpoints $d, e$ and $C(d\to e)$ are intended; the accompanying example on line 95
writes $a(4) - a(1)$ where $b(4) - b(1)$ is intended. Here `oddContribSum` is defined directly
as the sum of `digitProd` over odd integers in `[d, e]` and the difference formula is proved for
odd endpoints. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2203_07227

open Finset

/-! ### Digit product and decimal prefix product -/

/-- The product of the base-10 digits of a natural number `p`, with `digitProd 0 = 0`. -/
def digitProd (p : ℕ) : ℕ :=
  if p = 0 then 0 else (Nat.digits 10 p).prod

theorem digitProd_def (p : ℕ) :
    digitProd p = if p = 0 then 0 else (Nat.digits 10 p).prod := by rfl

@[simp]
theorem digitProd_zero : digitProd 0 = 0 := by rfl

theorem digitProd_of_ne_zero {p : ℕ} (hp : p ≠ 0) :
    digitProd p = (Nat.digits 10 p).prod := by
  simp [digitProd, hp]

theorem digitProd_of_lt_ten {p : ℕ} (hp : p < 10) : digitProd p = p := by
  rcases eq_or_ne p 0 with rfl | hne
  · exact digitProd_zero
  · rw [digitProd_of_ne_zero hne, Nat.digits_of_lt 10 p hne hp]
    simp

@[simp]
theorem digitProd_ten_mul (q : ℕ) : digitProd (10 * q) = 0 := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  · have hpos : 0 < q := Nat.pos_of_ne_zero hq
    rw [digitProd_of_ne_zero (by positivity), Nat.digits_base_mul (by norm_num) hpos]
    simp

theorem digitProd_ten_mul_add {q d : ℕ} (hq : q ≠ 0) (hd : d < 10) :
    digitProd (10 * q + d) = digitProd q * d := by
  have hne : 10 * q + d ≠ 0 := by omega
  rw [digitProd_of_ne_zero hne, digitProd_of_ne_zero hq]
  have hadd : 10 * q + d = d + 10 * q := by omega
  rw [hadd, Nat.digits_add 10 (by norm_num) d q hd (Or.inr hq)]
  simp [mul_comm]

theorem digitProd_eq_zero_of_zero_mem {p : ℕ} (h0 : 0 ∈ Nat.digits 10 p) :
    digitProd p = 0 := by
  rcases eq_or_ne p 0 with rfl | hp
  · exact digitProd_zero
  · rw [digitProd_of_ne_zero hp]
    exact List.prod_eq_zero h0

private lemma list_prod_pos_of_zero_not_mem : ∀ l : List ℕ, 0 ∉ l → 0 < l.prod
  | [], _ => by simp
  | a :: t, h => by
    simp only [List.mem_cons, not_or] at h
    rw [List.prod_cons]
    exact Nat.mul_pos (Nat.pos_of_ne_zero (Ne.symm h.1)) (list_prod_pos_of_zero_not_mem t h.2)

theorem digitProd_pos_iff {p : ℕ} :
    0 < digitProd p ↔ p ≠ 0 ∧ 0 ∉ Nat.digits 10 p := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  · rw [digitProd_of_ne_zero hp]
    constructor
    · intro hpos
      refine ⟨hp, fun hmem ↦ ?_⟩
      rw [List.prod_eq_zero hmem] at hpos
      omega
    · rintro ⟨_, hmem⟩
      exact list_prod_pos_of_zero_not_mem _ hmem

theorem digitProd_le_nine_pow {p k : ℕ} (hp : p < 10 ^ k) : digitProd p ≤ 9 ^ k := by
  induction k generalizing p with
  | zero =>
    have : p = 0 := by omega
    subst this
    simp
  | succ k ih =>
    rcases eq_or_ne (p / 10) 0 with hq | hq
    · have hlt : p < 10 := by omega
      rw [digitProd_of_lt_ten hlt]
      have h1 : 9 ≤ 9 ^ (k + 1) := by
        simpa using Nat.pow_le_pow_right (by norm_num : 1 ≤ 9) (Nat.succ_pos k)
      omega
    · have hEq : p = 10 * (p / 10) + p % 10 := by omega
      have hq_lt : p / 10 < 10 ^ k := by
        rw [pow_succ'] at hp
        omega
      have hd_lt : p % 10 < 10 := Nat.mod_lt p (by norm_num)
      rw [hEq, digitProd_ten_mul_add hq hd_lt]
      have hih := ih hq_lt
      have hd9 : p % 10 ≤ 9 := by omega
      calc
        digitProd (p / 10) * (p % 10) ≤ 9 ^ k * 9 := Nat.mul_le_mul hih hd9
        _ = 9 ^ (k + 1) := by rw [pow_succ]

/-- Splitting off the leading base-10 digit of `d * 10 ^ m + r` (with `1 ≤ d < 10` and
`r < 10 ^ m`). When `m ≥ 1` and `r < 10 ^ (m - 1)`, the `(m - 1)`-th decimal digit is `0` so
the digit product vanishes; otherwise the leading digit `d` factors out cleanly. -/
theorem digitProd_mul_pow_ten_add {m d r : ℕ} (hd1 : 1 ≤ d) (hd9 : d < 10) (hr : r < 10 ^ m) :
    digitProd (d * 10 ^ m + r) =
      if m = 0 then d else if r < 10 ^ (m - 1) then 0 else d * digitProd r := by
  induction m generalizing r with
  | zero =>
    have hr0 : r = 0 := by simpa using hr
    subst hr0
    simp [digitProd_of_lt_ten hd9]
  | succ m ih =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have hq_ne : d * 10 ^ m + r / 10 ≠ 0 := by
      have : 0 < d * 10 ^ m := Nat.mul_pos (by omega) (by positivity)
      omega
    have hsplit : d * 10 ^ (m + 1) + r = 10 * (d * 10 ^ m + r / 10) + r % 10 := by
      have h10 : d * 10 ^ (m + 1) = 10 * (d * 10 ^ m) := by ring
      omega
    rw [hsplit, digitProd_ten_mul_add hq_ne (Nat.mod_lt r (by norm_num))]
    have hr_div : r / 10 < 10 ^ m := by
      rw [pow_succ] at hr
      omega
    by_cases hrm : r < 10 ^ m
    · simp only [hrm, ↓reduceIte]
      cases m with
      | zero =>
        have hr0 : r = 0 := by simpa using hrm
        simp [hr0]
      | succ m' =>
        have hdiv_lt : r / 10 < 10 ^ m' := by
          rw [pow_succ] at hrm
          omega
        rw [ih hr_div]
        simp [hdiv_lt]
    · simp only [hrm, ↓reduceIte]
      cases m with
      | zero =>
        have hr_ne : r ≠ 0 := by
          simp only [pow_zero, not_lt] at hrm
          omega
        have hr_lt10 : r < 10 := by simpa using hr
        have hdiv0 : r / 10 = 0 := Nat.div_eq_of_lt hr_lt10
        have hmod : r % 10 = r := Nat.mod_eq_of_lt hr_lt10
        simp [hdiv0, hmod, digitProd_of_lt_ten hd9, digitProd_of_lt_ten hr_lt10]
      | succ m' =>
        have hdiv_ge : ¬ r / 10 < 10 ^ m' := by
          rw [pow_succ] at hrm
          omega
        have hdiv_ne : r / 10 ≠ 0 := by
          have : 0 < 10 ^ m' := by positivity
          omega
        rw [ih hr_div]
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hdiv_ge]
        have hr_eq : r = 10 * (r / 10) + r % 10 := by omega
        conv_rhs => rw [hr_eq]
        rw [digitProd_ten_mul_add hdiv_ne (Nat.mod_lt r (by norm_num))]
        ring

/-- Verification of the source examples `C(3688) = 1152` and `C(37) = 21`. -/
theorem digitProd_examples : digitProd 3688 = 1152 ∧ digitProd 37 = 21 := by
  constructor <;> decide

/-- The digit product of a leading decimal prefix `q`, equal to `1` when `q = 0` and
`digitProd q` when `q ≠ 0`. -/
def prefixDigitProd (q : ℕ) : ℕ :=
  if q = 0 then 1 else digitProd q

theorem prefixDigitProd_def (q : ℕ) :
    prefixDigitProd q = if q = 0 then 1 else digitProd q := by rfl

@[simp]
theorem prefixDigitProd_zero : prefixDigitProd 0 = 1 := by rfl

theorem prefixDigitProd_of_ne_zero {q : ℕ} (hq : q ≠ 0) :
    prefixDigitProd q = digitProd q := by
  simp [prefixDigitProd, hq]

theorem digitProd_ten_mul_add_eq_prefix (q : ℕ) {d : ℕ} (hd : d < 10) :
    digitProd (10 * q + d) = prefixDigitProd q * d := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp [digitProd_of_lt_ten hd]
  · rw [prefixDigitProd_of_ne_zero hq, digitProd_ten_mul_add hq hd]

theorem prefixDigitProd_le_nine_pow {q k : ℕ} (hq : q < 10 ^ k) :
    prefixDigitProd q ≤ 9 ^ k := by
  rcases eq_or_ne q 0 with rfl | hne
  · rw [prefixDigitProd_zero]
    exact Nat.one_le_pow k 9 (by norm_num)
  · rw [prefixDigitProd_of_ne_zero hne]
    exact digitProd_le_nine_pow hq

/-! ### The three Smarandache sigma-product-of-digits sequences -/

/-- The `n`-th term `a(n)` of the even Smarandache sigma-product-of-digits sequence, defined as
the sum of `digitProd (2 * k)` for `1 ≤ k ≤ n` (with `evenSigmaProd 0 = 0`). -/
def evenSigmaProd (n : ℕ) : ℕ :=
  ∑ k ∈ Icc 1 n, digitProd (2 * k)

theorem evenSigmaProd_def (n : ℕ) :
    evenSigmaProd n = ∑ k ∈ Icc 1 n, digitProd (2 * k) := by rfl

@[simp]
theorem evenSigmaProd_zero : evenSigmaProd 0 = 0 := by
  simp [evenSigmaProd]

theorem evenSigmaProd_succ (n : ℕ) :
    evenSigmaProd (n + 1) = evenSigmaProd n + digitProd (2 * (n + 1)) := by
  unfold evenSigmaProd
  rw [show Icc 1 (n + 1) = insert (n + 1) (Icc 1 n) by
    ext x; simp only [mem_Icc, mem_insert]; omega]
  rw [sum_insert (by simp), add_comm]

theorem evenSigmaProd_mono : Monotone evenSigmaProd := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  rw [evenSigmaProd_succ]
  omega

theorem evenSigmaProd_five_mul_eq {q : ℕ} (hq : 1 ≤ q) :
    evenSigmaProd (5 * q) = evenSigmaProd (5 * q - 1) := by
  have h : 5 * q = (5 * q - 1) + 1 := by omega
  conv_lhs => rw [h, evenSigmaProd_succ]
  rw [← h, show 2 * (5 * q) = 10 * q by ring, digitProd_ten_mul, add_zero]

/-- The first 11 terms of `evenSigmaProd` (`a(0)` through `a(10)`). -/
theorem evenSigmaProd_first_terms :
    (List.range 11).map evenSigmaProd = [0, 2, 6, 12, 20, 20, 22, 26, 32, 40, 40] := by
  decide

/-- The `n`-th term `b(n)` of the odd Smarandache sigma-product-of-digits sequence, defined as
the sum of `digitProd (2 * k - 1)` for `1 ≤ k ≤ n` (with `oddSigmaProd 0 = 0`). -/
def oddSigmaProd (n : ℕ) : ℕ :=
  ∑ k ∈ Icc 1 n, digitProd (2 * k - 1)

theorem oddSigmaProd_def (n : ℕ) :
    oddSigmaProd n = ∑ k ∈ Icc 1 n, digitProd (2 * k - 1) := by rfl

@[simp]
theorem oddSigmaProd_zero : oddSigmaProd 0 = 0 := by
  simp [oddSigmaProd]

theorem oddSigmaProd_succ (n : ℕ) :
    oddSigmaProd (n + 1) = oddSigmaProd n + digitProd (2 * n + 1) := by
  unfold oddSigmaProd
  rw [show Icc 1 (n + 1) = insert (n + 1) (Icc 1 n) by
    ext x; simp only [mem_Icc, mem_insert]; omega]
  rw [sum_insert (by simp), add_comm]
  have h : 2 * (n + 1) - 1 = 2 * n + 1 := by omega
  rw [h]

theorem oddSigmaProd_mono : Monotone oddSigmaProd := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  rw [oddSigmaProd_succ]
  omega

theorem oddSigmaProd_pos {n : ℕ} (hn : 1 ≤ n) : 0 < oddSigmaProd n := by
  have h1 : oddSigmaProd 1 = 1 := by decide
  have hle : oddSigmaProd 1 ≤ oddSigmaProd n := oddSigmaProd_mono hn
  omega

/-- The first 11 positive-index terms of `oddSigmaProd` (`b(1)` through `b(11)`). -/
theorem oddSigmaProd_first_terms :
    (List.range 11).map (fun i ↦ oddSigmaProd (i + 1)) =
      [1, 4, 9, 16, 25, 26, 29, 34, 41, 50, 52] := by
  decide

/-- The `n`-th term `c(n)` of the general Smarandache sigma-product-of-digits sequence, defined
as the sum of `digitProd k` for `1 ≤ k ≤ n` (with `generalSigmaProd 0 = 0`). -/
def generalSigmaProd (n : ℕ) : ℕ :=
  ∑ k ∈ Icc 1 n, digitProd k

theorem generalSigmaProd_def (n : ℕ) :
    generalSigmaProd n = ∑ k ∈ Icc 1 n, digitProd k := by rfl

@[simp]
theorem generalSigmaProd_zero : generalSigmaProd 0 = 0 := by
  simp [generalSigmaProd]

theorem generalSigmaProd_succ (n : ℕ) :
    generalSigmaProd (n + 1) = generalSigmaProd n + digitProd (n + 1) := by
  unfold generalSigmaProd
  rw [show Icc 1 (n + 1) = insert (n + 1) (Icc 1 n) by
    ext x; simp only [mem_Icc, mem_insert]; omega]
  rw [sum_insert (by simp), add_comm]

theorem generalSigmaProd_mono : Monotone generalSigmaProd := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  rw [generalSigmaProd_succ]
  omega

/-- The general sequence at an even index splits as the sum of the even and odd sequences:
`c(2n) = a(n) + b(n)`. -/
theorem generalSigmaProd_two_mul (n : ℕ) :
    generalSigmaProd (2 * n) = evenSigmaProd n + oddSigmaProd n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, generalSigmaProd_succ, generalSigmaProd_succ,
      ih, evenSigmaProd_succ, oddSigmaProd_succ]
    have h : 2 * n + 1 + 1 = 2 * (n + 1) := by omega
    rw [h]
    ring

/-- The general sequence at an odd index satisfies `c(2n + 1) = a(n) + b(n) + C(2n + 1)`. -/
theorem generalSigmaProd_two_mul_add_one (n : ℕ) :
    generalSigmaProd (2 * n + 1) = evenSigmaProd n + oddSigmaProd n + digitProd (2 * n + 1) := by
  rw [generalSigmaProd_succ, generalSigmaProd_two_mul]

/-- Equivalent odd-index decomposition `c(2n + 1) = a(n) + b(n + 1)`. -/
theorem generalSigmaProd_two_mul_add_one_eq_add_succ (n : ℕ) :
    generalSigmaProd (2 * n + 1) = evenSigmaProd n + oddSigmaProd (n + 1) := by
  rw [generalSigmaProd_two_mul_add_one, oddSigmaProd_succ, add_assoc]

/-- The first 11 positive-index terms of `generalSigmaProd` (`c(1)` through `c(11)`). -/
theorem generalSigmaProd_first_terms :
    (List.range 11).map (fun i ↦ generalSigmaProd (i + 1)) =
      [1, 3, 6, 10, 15, 21, 28, 36, 45, 45, 46] := by
  decide

/-! ### Interval contribution sums -/

/-- The sum of base-10 digit products over all even integers in `[b, c]`, written `C(b → c)` for
the even sequence in the paper. -/
def evenContribSum (b c : ℕ) : ℕ :=
  ∑ p ∈ (Icc b c).filter Even, digitProd p

theorem evenContribSum_def (b c : ℕ) :
    evenContribSum b c = ∑ p ∈ (Icc b c).filter Even, digitProd p := by rfl

theorem evenContribSum_eq_sum_Icc_div {b c : ℕ} (hb : Even b) (hc : Even c) :
    evenContribSum b c = ∑ k ∈ Icc (b / 2) (c / 2), digitProd (2 * k) := by
  rcases hb with ⟨b', rfl⟩
  rcases hc with ⟨c', rfl⟩
  unfold evenContribSum
  have h2b : (b' + b') / 2 = b' := by omega
  have h2c : (c' + c') / 2 = c' := by omega
  rw [h2b, h2c]
  refine (Finset.sum_nbij (fun k ↦ 2 * k) ?_ ?_ ?_ ?_).symm
  · intro k hk
    simp only [mem_Icc, mem_filter] at hk ⊢
    exact ⟨⟨by omega, by omega⟩, ⟨k, by omega⟩⟩
  · intro k₁ _ k₂ _ h
    dsimp only at h
    omega
  · intro p hp
    simp only [mem_coe, mem_filter, mem_Icc] at hp
    rcases hp.2 with ⟨k, rfl⟩
    refine ⟨k, ?_, ?_⟩
    · simp only [mem_coe, mem_Icc]; omega
    · dsimp only; omega
  · intro k _
    rfl

/-- Difference formula for `evenContribSum`: for even `b ≤ c`,
`evenContribSum b c = a(c / 2) - a(b / 2 - 1)`. -/
theorem evenContribSum_eq_sub {b c : ℕ} (hb : Even b) (hc : Even c) (hbc : b ≤ c) :
    evenContribSum b c = evenSigmaProd (c / 2) - evenSigmaProd (b / 2 - 1) := by
  rw [evenContribSum_eq_sum_Icc_div hb hc]
  unfold evenSigmaProd
  by_cases hb0 : b / 2 = 0
  · rw [hb0, Nat.zero_sub]
    simp only [Icc_eq_empty (by omega : ¬ (1 ≤ 0)), sum_empty, Nat.sub_zero]
    by_cases hc0 : c / 2 = 0
    · rw [hc0]
      simp
    · rw [show Icc 0 (c / 2) = insert 0 (Icc 1 (c / 2)) by
        ext x; simp only [mem_Icc, mem_insert]; omega]
      rw [sum_insert (by simp), mul_zero, digitProd_zero, zero_add]
  · have hsplit : Icc 1 (c / 2) = Icc 1 (b / 2 - 1) ∪ Icc (b / 2) (c / 2) := by
      ext x; simp only [mem_Icc, mem_union]; omega
    have hdisj : Disjoint (Icc 1 (b / 2 - 1)) (Icc (b / 2) (c / 2)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [mem_Icc] at hx1 hx2
      omega
    rw [hsplit, sum_union hdisj, Nat.add_sub_cancel_left]

theorem evenContribSum_two_eq (n : ℕ) : evenContribSum 2 (2 * n) = evenSigmaProd n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [evenContribSum]
  · rw [evenContribSum_eq_sub (by decide) ⟨n, by omega⟩ (by omega)]
    simp [Nat.mul_div_cancel_left n (by norm_num : 0 < 2)]

/-- Splitting `evenContribSum a c` at an intermediate cutoff `m`: all even integers in `[a, c]`
partition into those in `[a, m]` and those in `[m + 1, c]`. -/
theorem evenContribSum_split {a m c : ℕ} (ham : a ≤ m) (hmc : m ≤ c) :
    evenContribSum a c = evenContribSum a m + evenContribSum (m + 1) c := by
  unfold evenContribSum
  have hunion : (Icc a c).filter Even = (Icc a m).filter Even ∪ (Icc (m + 1) c).filter Even := by
    ext x
    simp only [mem_filter, mem_Icc, mem_union]
    constructor
    · rintro ⟨⟨h1, h2⟩, hev⟩
      by_cases hxm : x ≤ m
      · exact Or.inl ⟨⟨h1, hxm⟩, hev⟩
      · exact Or.inr ⟨⟨by omega, h2⟩, hev⟩
    · rintro (⟨⟨h1, h2⟩, hev⟩ | ⟨⟨h1, h2⟩, hev⟩)
      · exact ⟨⟨h1, by omega⟩, hev⟩
      · exact ⟨⟨by omega, h2⟩, hev⟩
  have hdisj : Disjoint ((Icc a m).filter Even) ((Icc (m + 1) c).filter Even) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [mem_filter, mem_Icc] at hx1 hx2
    omega
  rw [hunion, sum_union hdisj]

/-- Verification of the source example `C(14 → 22) = a(11) - a(6) = 22`. -/
theorem evenContribSum_example :
    evenContribSum 14 22 = evenSigmaProd 11 - evenSigmaProd 6 ∧ evenContribSum 14 22 = 22 := by
  constructor <;> decide

/-- The sum of base-10 digit products over all odd integers in `[d, e]`, written `C(d → e)` for
the odd sequence in the paper. -/
def oddContribSum (d e : ℕ) : ℕ :=
  ∑ p ∈ (Icc d e).filter Odd, digitProd p

theorem oddContribSum_def (d e : ℕ) :
    oddContribSum d e = ∑ p ∈ (Icc d e).filter Odd, digitProd p := by rfl

theorem oddContribSum_eq_sum_Icc_div {d e : ℕ} (hd : Odd d) (he : Odd e) :
    oddContribSum d e = ∑ k ∈ Icc ((d + 1) / 2) ((e + 1) / 2), digitProd (2 * k - 1) := by
  rcases hd with ⟨d', rfl⟩
  rcases he with ⟨e', rfl⟩
  unfold oddContribSum
  have hd' : (2 * d' + 1 + 1) / 2 = d' + 1 := by omega
  have he' : (2 * e' + 1 + 1) / 2 = e' + 1 := by omega
  rw [hd', he']
  refine (Finset.sum_nbij (fun k ↦ 2 * k - 1) ?_ ?_ ?_ ?_).symm
  · intro k hk
    simp only [mem_Icc, mem_filter] at hk ⊢
    exact ⟨⟨by omega, by omega⟩, ⟨k - 1, by omega⟩⟩
  · intro k₁ hk₁ k₂ hk₂ h
    simp only [mem_coe, mem_Icc] at hk₁ hk₂
    dsimp only at h
    omega
  · intro p hp
    simp only [mem_coe, mem_filter, mem_Icc] at hp
    rcases hp.2 with ⟨k, rfl⟩
    refine ⟨k + 1, ?_, ?_⟩
    · simp only [mem_coe, mem_Icc]; omega
    · dsimp only; omega
  · intro k _
    rfl

/-- Difference formula for `oddContribSum`: for odd `d ≤ e`,
`oddContribSum d e = b((e + 1) / 2) - b((d + 1) / 2 - 1)`. -/
theorem oddContribSum_eq_sub {d e : ℕ} (hd : Odd d) (he : Odd e) (hde : d ≤ e) :
    oddContribSum d e = oddSigmaProd ((e + 1) / 2) - oddSigmaProd ((d + 1) / 2 - 1) := by
  rw [oddContribSum_eq_sum_Icc_div hd he]
  unfold oddSigmaProd
  have hd_pos : 1 ≤ (d + 1) / 2 := by
    rcases hd with ⟨d', rfl⟩
    omega
  have hle : (d + 1) / 2 ≤ (e + 1) / 2 := by omega
  have hsplit : Icc 1 ((e + 1) / 2) =
      Icc 1 ((d + 1) / 2 - 1) ∪ Icc ((d + 1) / 2) ((e + 1) / 2) := by
    ext x; simp only [mem_Icc, mem_union]; omega
  have hdisj : Disjoint (Icc 1 ((d + 1) / 2 - 1)) (Icc ((d + 1) / 2) ((e + 1) / 2)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [mem_Icc] at hx1 hx2
    omega
  rw [hsplit, sum_union hdisj, Nat.add_sub_cancel_left]

theorem oddContribSum_one_eq {n : ℕ} (hn : 1 ≤ n) :
    oddContribSum 1 (2 * n - 1) = oddSigmaProd n := by
  have h1_odd : Odd 1 := ⟨0, rfl⟩
  have hodd : Odd (2 * n - 1) := ⟨n - 1, by omega⟩
  rw [oddContribSum_eq_sub h1_odd hodd (by omega)]
  have h1 : (2 * n - 1 + 1) / 2 = n := by omega
  rw [h1]
  simp

/-- Splitting `oddContribSum a c` at an intermediate cutoff `m`. -/
theorem oddContribSum_split {a m c : ℕ} (ham : a ≤ m) (hmc : m ≤ c) :
    oddContribSum a c = oddContribSum a m + oddContribSum (m + 1) c := by
  unfold oddContribSum
  have hunion : (Icc a c).filter Odd = (Icc a m).filter Odd ∪ (Icc (m + 1) c).filter Odd := by
    ext x
    simp only [mem_filter, mem_Icc, mem_union]
    constructor
    · rintro ⟨⟨h1, h2⟩, hodd⟩
      by_cases hxm : x ≤ m
      · exact Or.inl ⟨⟨h1, hxm⟩, hodd⟩
      · exact Or.inr ⟨⟨by omega, h2⟩, hodd⟩
    · rintro (⟨⟨h1, h2⟩, hodd⟩ | ⟨⟨h1, h2⟩, hodd⟩)
      · exact ⟨⟨h1, by omega⟩, hodd⟩
      · exact ⟨⟨by omega, h2⟩, hodd⟩
  have hdisj : Disjoint ((Icc a m).filter Odd) ((Icc (m + 1) c).filter Odd) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [mem_filter, mem_Icc] at hx1 hx2
    omega
  rw [hunion, sum_union hdisj]

/-- Verification of the corrected odd-interval example `C(3 → 7) = b(4) - b(1) = 15`. -/
theorem oddContribSum_example :
    oddContribSum 3 7 = oddSigmaProd 4 - oddSigmaProd 1 ∧ oddContribSum 3 7 = 15 := by
  constructor <;> decide

/-! ### Base-10 repunit digit-product vanishing -/

/-- Every `(k + 1)`-digit integer strictly less than `Nat.repunit 10 (k + 1)` contains a zero
digit and therefore has digit product `0`. -/
theorem digitProd_eq_zero_of_lt_repunit {k p : ℕ} (hp1 : 10 ^ k ≤ p)
    (hp2 : p < Nat.repunit 10 (k + 1)) : digitProd p = 0 := by
  induction k generalizing p with
  | zero =>
    rw [pow_zero] at hp1
    rw [zero_add, Nat.repunit_one] at hp2
    omega
  | succ k ih =>
    rw [Nat.repunit_succ'] at hp2
    have hsplit : p = 10 * (p / 10) + p % 10 := by omega
    rcases eq_or_ne (p % 10) 0 with h0 | hne
    · rw [hsplit, h0, add_zero, digitProd_ten_mul]
    · have hq1 : 10 ^ k ≤ p / 10 := by
        rw [pow_succ'] at hp1
        omega
      have hq2 : p / 10 < Nat.repunit 10 (k + 1) := by omega
      have hq_ne : p / 10 ≠ 0 := by
        have : 0 < 10 ^ k := by positivity
        omega
      rw [hsplit, digitProd_ten_mul_add hq_ne (Nat.mod_lt p (by norm_num)), ih hq1 hq2, zero_mul]

/-! ### Analytic upper bound functions `f`, `g`, `h` -/

/-- The growth exponent `\alpha = \log_{10}(45)`. -/
noncomputable def log10FortyFive : ℝ :=
  Real.logb 10 45

theorem log10FortyFive_def : log10FortyFive = Real.logb 10 45 := by rfl

theorem ten_rpow_log10FortyFive : (10 : ℝ) ^ log10FortyFive = 45 := by
  rw [log10FortyFive_def]
  exact Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)

theorem fortyFive_rpow_logb_ten {x : ℝ} (hx : 0 < x) :
    (45 : ℝ) ^ Real.logb 10 x = x ^ log10FortyFive := by
  rw [log10FortyFive_def, Real.logb, Real.logb, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 45),
    Real.rpow_def_of_pos hx]
  congr 1
  ring

/-- The upper bound function `f(n) = (5/11) * (45 ^ (log_10 ((n + 1) / 5) + 1) - 1)` for `a(n)`. -/
noncomputable def evenUpperBound (n : ℕ) : ℝ :=
  (5 / 11 : ℝ) * ((45 : ℝ) ^ (Real.logb 10 (((n : ℝ) + 1) / 5) + 1) - 1)

theorem evenUpperBound_def (n : ℕ) :
    evenUpperBound n =
      (5 / 11 : ℝ) * ((45 : ℝ) ^ (Real.logb 10 (((n : ℝ) + 1) / 5) + 1) - 1) := by rfl

/-- Simplification `f(n) = (5/11) * ((2n + 2) ^ log10FortyFive - 1)`. -/
theorem evenUpperBound_eq_rpow (n : ℕ) :
    evenUpperBound n = (5 / 11 : ℝ) * (((2 * n + 2 : ℕ) : ℝ) ^ log10FortyFive - 1) := by
  rw [evenUpperBound_def]
  have hpos : (0 : ℝ) < ((n : ℝ) + 1) / 5 := by positivity
  have hlog : Real.logb 10 (((n : ℝ) + 1) / 5) + 1 = Real.logb 10 ((2 * n + 2 : ℕ) : ℝ) := by
    have h10 : Real.logb 10 10 = 1 := Real.logb_self_eq_one (by norm_num)
    calc
      Real.logb 10 (((n : ℝ) + 1) / 5) + 1
          = Real.logb 10 (((n : ℝ) + 1) / 5) + Real.logb 10 10 := by rw [h10]
      _ = Real.logb 10 ((((n : ℝ) + 1) / 5) * 10) :=
          (Real.logb_mul hpos.ne' (by norm_num)).symm
      _ = Real.logb 10 ((2 * n + 2 : ℕ) : ℝ) := by congr 1; push_cast; ring
  rw [hlog, fortyFive_rpow_logb_ten (by positivity)]

/-- The upper bound function `g(n) = (25/44) * (45 ^ (log_10 (n / 5) + 1) - 1)` for `b(n)`. -/
noncomputable def oddUpperBound (n : ℕ) : ℝ :=
  (25 / 44 : ℝ) * ((45 : ℝ) ^ (Real.logb 10 ((n : ℝ) / 5) + 1) - 1)

theorem oddUpperBound_def (n : ℕ) :
    oddUpperBound n =
      (25 / 44 : ℝ) * ((45 : ℝ) ^ (Real.logb 10 ((n : ℝ) / 5) + 1) - 1) := by rfl

/-- Simplification `g(n) = (25/44) * ((2n) ^ log10FortyFive - 1)` for `n ≥ 1`. -/
theorem oddUpperBound_eq_rpow {n : ℕ} (hn : 1 ≤ n) :
    oddUpperBound n = (25 / 44 : ℝ) * (((2 * n : ℕ) : ℝ) ^ log10FortyFive - 1) := by
  rw [oddUpperBound_def]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hpos : (0 : ℝ) < (n : ℝ) / 5 := by positivity
  have hlog : Real.logb 10 ((n : ℝ) / 5) + 1 = Real.logb 10 ((2 * n : ℕ) : ℝ) := by
    have h10 : Real.logb 10 10 = 1 := Real.logb_self_eq_one (by norm_num)
    calc
      Real.logb 10 ((n : ℝ) / 5) + 1
          = Real.logb 10 ((n : ℝ) / 5) + Real.logb 10 10 := by rw [h10]
      _ = Real.logb 10 (((n : ℝ) / 5) * 10) :=
          (Real.logb_mul hpos.ne' (by norm_num)).symm
      _ = Real.logb 10 ((2 * n : ℕ) : ℝ) := by congr 1; push_cast; ring
  rw [hlog, fortyFive_rpow_logb_ten (by positivity)]

/-- The upper bound function
`h(n) = (25/44) * (45 ^ log_10 n - 1) + (5/11) * (45 ^ log_10 (n + 2) - 1)` for `c(n)`. -/
noncomputable def generalUpperBound (n : ℕ) : ℝ :=
  (25 / 44 : ℝ) * ((45 : ℝ) ^ Real.logb 10 (n : ℝ) - 1) +
    (5 / 11 : ℝ) * ((45 : ℝ) ^ Real.logb 10 ((n : ℝ) + 2) - 1)

theorem generalUpperBound_def (n : ℕ) :
    generalUpperBound n =
      (25 / 44 : ℝ) * ((45 : ℝ) ^ Real.logb 10 (n : ℝ) - 1) +
        (5 / 11 : ℝ) * ((45 : ℝ) ^ Real.logb 10 ((n : ℝ) + 2) - 1) := by rfl

/-- Equivalence with the paper's alternative form writing `log_10 ((n + 2) / 10) + 1`. -/
theorem generalUpperBound_eq_alt (n : ℕ) :
    generalUpperBound n =
      (25 / 44 : ℝ) * ((45 : ℝ) ^ Real.logb 10 (n : ℝ) - 1) +
        (5 / 11 : ℝ) * ((45 : ℝ) ^ (Real.logb 10 (((n : ℝ) + 2) / 10) + 1) - 1) := by
  rw [generalUpperBound_def]
  have hpos : (0 : ℝ) < ((n : ℝ) + 2) / 10 := by positivity
  have hlog : Real.logb 10 (((n : ℝ) + 2) / 10) + 1 = Real.logb 10 ((n : ℝ) + 2) := by
    have h10 : Real.logb 10 10 = 1 := Real.logb_self_eq_one (by norm_num)
    calc
      Real.logb 10 (((n : ℝ) + 2) / 10) + 1
          = Real.logb 10 (((n : ℝ) + 2) / 10) + Real.logb 10 10 := by rw [h10]
      _ = Real.logb 10 ((((n : ℝ) + 2) / 10) * 10) :=
          (Real.logb_mul hpos.ne' (by norm_num)).symm
      _ = Real.logb 10 ((n : ℝ) + 2) := by congr 1; ring
  rw [hlog]

/-- Power-law form
`h(n) = (25/44) * (n ^ log10FortyFive - 1) + (5/11) * ((n + 2) ^ log10FortyFive - 1)` for
`n ≥ 1`. -/
theorem generalUpperBound_eq_rpow {n : ℕ} (hn : 1 ≤ n) :
    generalUpperBound n =
      (25 / 44 : ℝ) * ((n : ℝ) ^ log10FortyFive - 1) +
        (5 / 11 : ℝ) * (((n : ℝ) + 2) ^ log10FortyFive - 1) := by
  rw [generalUpperBound_def]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [fortyFive_rpow_logb_ten hn_pos, fortyFive_rpow_logb_ten (by positivity)]

/-- At even arguments `2 * n` (`n ≥ 1`), `h(2n) = g(n) + f(n)`. -/
theorem generalUpperBound_two_mul {n : ℕ} (hn : 1 ≤ n) :
    generalUpperBound (2 * n) = oddUpperBound n + evenUpperBound n := by
  rw [generalUpperBound_eq_rpow (by omega), oddUpperBound_eq_rpow hn, evenUpperBound_eq_rpow]
  push_cast
  ring

end Papers.arxiv_2203_07227

end
