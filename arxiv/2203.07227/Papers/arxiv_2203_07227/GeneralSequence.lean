module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Onnis, "On the general Smarandache's
   sigma product of digits", arXiv:2203.07227 (v1), https://arxiv.org/abs/2203.07227. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2203_07227.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2203_07227.EvenSequence
import Papers.arxiv_2203_07227.OddSequence
import Papers.arxiv_2203_07227.UpperBounds

/-!
# Parity Formulas and Block Recursion for the General Sequence

This module formalizes the parity decomposition, the parity-split analytic upper bound, the exact
values at all-nines integers $10^k - 1$, and the leading-digit block recursion for the general
Smarandache sigma-product-of-digits sequence `generalSigmaProd` ($c(n)$), proved under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2203_07227.generalSigmaProd_parity_formula`: closed parity decomposition
  expressing $c(n)$ via $a(n/2)$, $b(n/2)$, and $C(n)$.
- `Papers.arxiv_2203_07227.generalSigmaProd_le_upperBound_parity`: parity-split analytic upper
  bound $c(n) \le h(n)$ for even $n \ge 1$ and $c(n) \le h(n) + C(n)$ for odd $n \ge 1$.
- `Papers.arxiv_2203_07227.fortyFour_mul_generalSigmaProd_pow_ten_sub_one`,
  `Papers.arxiv_2203_07227.generalSigmaProd_pow_ten_sub_one_real`,
  `Papers.arxiv_2203_07227.generalSigmaProd_table3_values`: exact evaluation
  $c(10^k - 1) = \frac{45}{44}(45^k - 1)$ and verification of $c(9), c(99), c(999)$.
- `Papers.arxiv_2203_07227.generalSigmaProd_mul_pow_ten_add`: leading-digit block recursion for
  `generalSigmaProd (d * 10 ^ m + r)`.
- `Papers.arxiv_2203_07227.errata_sec4_odd_step_typo`: counterexample witness for the display
  typo $c(2n_2 + 1) = c(2n_2) + C(2n_2)$ on line 581 of `main.tex`.

## Source correspondence

Formalizes Sections 4.1, 4.2, and the parity-split bound and Table 3 values in Section 4.3
(Eq. , lines 545–587 and 621–633) of Luca Onnis, *On the general Smarandache's
sigma product of digits*, `arXiv:2203.07227v1`, `main.tex`.

## Formalization Notes

In the odd-case proof step on line 581 of `main.tex`, the display writes
$c(2n_2 + 1) = c(2n_2) + C(2n_2) = a(n_2) + b(n_2) + C(2n_2)$ where $C(2n_2 + 1) = C(n)$ is
intended (and written on lines 565 and 585). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2203_07227

/-! ### Part 1: Parity decomposition and parity-split upper bound -/

/-- Closed parity formula for `generalSigmaProd`: `c(n) = a(n / 2) + b(n / 2)` for even `n`, and
`c(n) = a(n / 2) + b(n / 2) + C(n)` for odd `n`. -/
theorem generalSigmaProd_parity_formula (n : ℕ) :
    generalSigmaProd n =
      if Even n then evenSigmaProd (n / 2) + oddSigmaProd (n / 2)
      else evenSigmaProd (n / 2) + oddSigmaProd (n / 2) + digitProd n := by
  by_cases hev : Even n
  · simp only [hev, ↓reduceIte]
    rcases hev with ⟨q, rfl⟩
    have hq : (q + q) / 2 = q := by omega
    rw [hq, ← two_mul, generalSigmaProd_two_mul]
  · simp only [hev, ↓reduceIte]
    have hodd : Odd n := Nat.not_even_iff_odd.mp hev
    rcases hodd with ⟨q, rfl⟩
    have hq : (2 * q + 1) / 2 = q := by omega
    rw [hq, generalSigmaProd_two_mul_add_one]

/-- Parity-split analytic upper bound for `generalSigmaProd`: for `n ≥ 1`,
`c(n) ≤ h(n)` when `n` is even and `c(n) ≤ h(n) + C(n)` when `n` is odd. -/
theorem generalSigmaProd_le_upperBound_parity {n : ℕ} (hn : 1 ≤ n) :
    (generalSigmaProd n : ℝ) ≤
      if Even n then generalUpperBound n else generalUpperBound n + (digitProd n : ℝ) := by
  by_cases hev : Even n
  · simp only [hev, ↓reduceIte]
    rcases hev with ⟨q, rfl⟩
    have hq : 1 ≤ q := by omega
    rw [← two_mul, generalSigmaProd_two_mul, generalUpperBound_two_mul hq]
    push_cast
    linarith [evenSigmaProd_le_upperBound q, oddSigmaProd_le_upperBound hq]
  · simp only [hev, ↓reduceIte]
    have hodd : Odd n := Nat.not_even_iff_odd.mp hev
    rcases hodd with ⟨q, rfl⟩
    rw [generalSigmaProd_two_mul_add_one, generalUpperBound_eq_rpow hn]
    have ha_le : (evenSigmaProd q : ℝ) ≤
        (5 / 11 : ℝ) * ((((2 * q + 1 : ℕ) : ℝ) + 2) ^ log10FortyFive - 1) := by
      have ha1 := evenSigmaProd_le_upperBound q
      rw [evenUpperBound_eq_rpow] at ha1
      have hlt : ((2 * q + 2 : ℕ) : ℝ) < ((2 * q + 1 : ℕ) : ℝ) + 2 := by
        push_cast
        linarith
      have hα : (0 : ℝ) < log10FortyFive := by linarith [one_lt_log10FortyFive]
      have hrpow : ((2 * q + 2 : ℕ) : ℝ) ^ log10FortyFive <
          (((2 * q + 1 : ℕ) : ℝ) + 2) ^ log10FortyFive :=
        Real.rpow_lt_rpow (by positivity) hlt hα
      linarith
    rcases eq_or_ne q 0 with rfl | hq0
    · simp only [mul_zero, zero_add, evenSigmaProd_zero, oddSigmaProd_zero, Nat.cast_zero,
        Nat.cast_one, Real.one_rpow, sub_self, mul_zero] at ha_le ⊢
      linarith
    · have hq1 : 1 ≤ q := Nat.pos_of_ne_zero hq0
      have hb_le : (oddSigmaProd q : ℝ) ≤
          (25 / 44 : ℝ) * (((2 * q + 1 : ℕ) : ℝ) ^ log10FortyFive - 1) := by
        have hb1 := oddSigmaProd_le_upperBound hq1
        rw [oddUpperBound_eq_rpow hq1] at hb1
        have hlt : ((2 * q : ℕ) : ℝ) < ((2 * q + 1 : ℕ) : ℝ) := by
          exact_mod_cast (show 2 * q < 2 * q + 1 by omega)
        have hα : (0 : ℝ) < log10FortyFive := by linarith [one_lt_log10FortyFive]
        have hrpow : ((2 * q : ℕ) : ℝ) ^ log10FortyFive <
            ((2 * q + 1 : ℕ) : ℝ) ^ log10FortyFive :=
          Real.rpow_lt_rpow (by positivity) hlt hα
        linarith
      have hcast : ((evenSigmaProd q + oddSigmaProd q + digitProd (2 * q + 1) : ℕ) : ℝ) =
          (evenSigmaProd q : ℝ) + (oddSigmaProd q : ℝ) + (digitProd (2 * q + 1) : ℝ) := by
        push_cast
        rfl
      rw [hcast]
      linarith

/-! ### Part 2: Exact values at `10 ^ k - 1` and leading-digit recursion for `c(n)` -/

/-- Exact natural-number evaluation `44 * c(10 ^ k - 1) = 45 * (45 ^ k - 1)`. -/
theorem fortyFour_mul_generalSigmaProd_pow_ten_sub_one (k : ℕ) :
    44 * generalSigmaProd (10 ^ k - 1) = 45 * (45 ^ k - 1) := by
  cases k with
  | zero => simp
  | succ k =>
    have h10k : 1 ≤ 10 ^ k := Nat.one_le_pow k 10 (by norm_num)
    have hsplit : 10 ^ (k + 1) - 1 = 2 * (5 * 10 ^ k - 1) + 1 := by
      rw [pow_succ']
      omega
    have hsucc : 5 * 10 ^ k - 1 + 1 = 5 * 10 ^ k := by omega
    rw [hsplit, generalSigmaProd_two_mul_add_one_eq_add_succ, hsucc, mul_add]
    have ha := eleven_mul_evenSigmaProd_five_mul_pow_sub_one k
    have hb := fortyFour_mul_oddSigmaProd_five_mul_pow k
    have h4a : 44 * evenSigmaProd (5 * 10 ^ k - 1) = 20 * (45 ^ (k + 1) - 1) := by
      calc
        44 * evenSigmaProd (5 * 10 ^ k - 1)
            = 4 * (11 * evenSigmaProd (5 * 10 ^ k - 1)) := by ring
        _ = 4 * (5 * (45 ^ (k + 1) - 1)) := by rw [ha]
        _ = 20 * (45 ^ (k + 1) - 1) := by ring
    omega

/-- Real-valued exact evaluation `c(10 ^ k - 1) = (45 / 44) * (45 ^ k - 1)`. -/
theorem generalSigmaProd_pow_ten_sub_one_real (k : ℕ) :
    (generalSigmaProd (10 ^ k - 1) : ℝ) = (45 / 44 : ℝ) * ((45 : ℝ) ^ k - 1) := by
  have h := fortyFour_mul_generalSigmaProd_pow_ten_sub_one k
  have h45 : 1 ≤ 45 ^ k := Nat.one_le_pow k 45 (by norm_num)
  have hcast : ((44 * generalSigmaProd (10 ^ k - 1) : ℕ) : ℝ) =
      ((45 * (45 ^ k - 1) : ℕ) : ℝ) := by exact_mod_cast h
  push_cast [Nat.cast_sub h45] at hcast
  linarith

/-- Verification of the exact values `c(9) = 45`, `c(99) = 2070`, `c(999) = 93195`. -/
theorem generalSigmaProd_table3_values :
    generalSigmaProd 9 = 45 ∧ generalSigmaProd 99 = 2070 ∧ generalSigmaProd 999 = 93195 := by
  have h1 := fortyFour_mul_generalSigmaProd_pow_ten_sub_one 1
  have h2 := fortyFour_mul_generalSigmaProd_pow_ten_sub_one 2
  have h3 := fortyFour_mul_generalSigmaProd_pow_ten_sub_one 3
  norm_num at h1 h2 h3
  exact ⟨by omega, by omega, by omega⟩

/-- Exact formula `2 * generalSigmaProd n = n * (n + 1)` for single-digit arguments `n < 10`. -/
theorem two_mul_generalSigmaProd_of_lt_ten {n : ℕ} (hn : n < 10) :
    2 * generalSigmaProd n = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [generalSigmaProd_succ, digitProd_of_lt_ten hn, mul_add, ih (by omega)]
    ring

/-- Leading-digit block recursion for `generalSigmaProd`: for `m ≥ 1`, `1 ≤ d < 10`, and
`r < 10 ^ m`, decomposes `c(d * 10 ^ m + r)` into the `< 10 ^ m` total, the `d - 1` completed
leading-digit blocks, and `d` times the `r`-remainder block. -/
theorem generalSigmaProd_mul_pow_ten_add {m d r : ℕ} (hm : 1 ≤ m) (hd1 : 1 ≤ d) (hd9 : d < 10)
    (hr : r < 10 ^ m) :
    (generalSigmaProd (d * 10 ^ m + r) : ℝ) =
      (45 / 44 : ℝ) * ((45 : ℝ) ^ m - 1) +
        (1 / 2 : ℝ) * (d : ℝ) * ((d : ℝ) - 1) * (45 : ℝ) ^ m +
        (d : ℝ) *
          (if r < 10 ^ (m - 1) then 0
           else (generalSigmaProd r : ℝ) - (45 / 44 : ℝ) * ((45 : ℝ) ^ (m - 1) - 1)) := by
  have hpow_even : Even (10 ^ m) := by
    cases m with
    | zero => omega
    | succ m' => exact ⟨5 * 10 ^ m', by rw [pow_succ']; ring⟩
  by_cases hrev : Even r
  · have hn_even : Even (d * 10 ^ m + r) := (hpow_even.mul_left d).add hrev
    set q := (d * 10 ^ m + r) / 2
    have h2q : 2 * q = d * 10 ^ m + r := by
      rcases hn_even with ⟨t, ht⟩
      omega
    rw [← h2q, generalSigmaProd_two_mul]
    push_cast
    rw [evenSigmaProd_mul_pow_ten_add hm hd1 hd9 hr hrev]
    rcases eq_or_ne r 0 with rfl | hr0
    · have h10m : 1 ≤ 10 ^ m := Nat.one_le_pow m 10 (by norm_num)
      have h10m1 : 0 < 10 ^ (m - 1) := by positivity
      simp only [h10m1, ↓reduceIte, mul_zero, add_zero]
      have hq_eq : q = (d * 10 ^ m - 1 + 1) / 2 := by
        have : 2 * q = d * 10 ^ m := by omega
        omega
      rcases eq_or_ne d 1 with rfl | hd_ne1
      · have hq5 : q = 5 * 10 ^ (m - 1) := by
          cases m with
          | zero => omega
          | succ m' =>
            simp only [Nat.add_sub_cancel]
            have : 2 * q = 10 ^ (m' + 1) := by simpa using h2q
            rw [pow_succ'] at this
            omega
        rw [hq5, oddSigmaProd_five_mul_pow_real (m - 1), Nat.sub_add_cancel hm]
        ring
      · have hd_pred_pos : 1 ≤ d - 1 := by omega
        have hd_split : d * 10 ^ m - 1 = (d - 1) * 10 ^ m + (10 ^ m - 1) := by
          have : d * 10 ^ m = (d - 1) * 10 ^ m + 10 ^ m := by
            calc
              d * 10 ^ m = ((d - 1) + 1) * 10 ^ m := by rw [Nat.sub_add_cancel hd1]
              _ = (d - 1) * 10 ^ m + 10 ^ m := by ring
          omega
        have hr'_odd : Odd (10 ^ m - 1) := by
          rcases hpow_even with ⟨u, hu⟩
          exact ⟨u - 1, by omega⟩
        have hq_eq' : q = ((d - 1) * 10 ^ m + (10 ^ m - 1) + 1) / 2 := by
          rw [← hd_split]
          exact hq_eq
        rw [hq_eq', oddSigmaProd_mul_pow_ten_add hm hd_pred_pos (by omega) (by omega) hr'_odd]
        have hnot_lt : ¬ (10 ^ m - 1 < 10 ^ (m - 1)) := by
          cases m with
          | zero => omega
          | succ m' =>
            simp only [Nat.add_sub_cancel]
            have : 1 ≤ 10 ^ m' := Nat.one_le_pow m' 10 (by norm_num)
            rw [pow_succ']
            omega
        simp only [hnot_lt, ↓reduceIte]
        have h5pow : (10 ^ m - 1 + 1) / 2 = 5 * 10 ^ (m - 1) := by
          cases m with
          | zero => omega
          | succ m' =>
            simp only [Nat.add_sub_cancel]
            have : 1 ≤ 10 ^ (m' + 1) := Nat.one_le_pow (m' + 1) 10 (by norm_num)
            rw [Nat.sub_add_cancel this, pow_succ']
            omega
        rw [h5pow, oddSigmaProd_five_mul_pow_real (m - 1), Nat.sub_add_cancel hm,
          Nat.cast_sub hd1]
        have h45m : (45 : ℝ) ^ m = 45 * (45 : ℝ) ^ (m - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ']
        rw [h45m]
        push_cast
        ring
    · have hr_odd : Odd (r - 1) := by
        rcases hrev with ⟨t, ht⟩
        exact ⟨t - 1, by omega⟩
      have hq_eq : q = (d * 10 ^ m + (r - 1) + 1) / 2 := by omega
      rw [hq_eq, oddSigmaProd_mul_pow_ten_add hm hd1 hd9 (by omega) hr_odd]
      by_cases hlt : r < 10 ^ (m - 1)
      · have hlt' : r - 1 < 10 ^ (m - 1) := by omega
        simp only [hlt, hlt', ↓reduceIte, mul_zero, add_zero]
        ring
      · simp only [hlt, ↓reduceIte]
        by_cases hlt' : r - 1 < 10 ^ (m - 1)
        · have hr_eq : r = 10 ^ (m - 1) := by omega
          rcases eq_or_ne (m - 1) 0 with hm0 | hm_pos
          · rw [hm0, pow_zero] at hr_eq
            rcases hrev with ⟨t, ht⟩
            omega
          · simp only [hlt', ↓reduceIte, mul_zero, add_zero]
            have h10 : 10 ^ (m - 1) = 2 * (5 * 10 ^ (m - 2)) := by
              conv_lhs => rw [show m - 1 = (m - 2) + 1 by omega, pow_succ']
              ring
            have hr_half : r / 2 = 5 * 10 ^ (m - 2) := by omega
            have heven_zero : (evenSigmaProd (r / 2) : ℝ) -
                (5 / 11 : ℝ) * ((45 : ℝ) ^ (m - 1) - 1) = 0 := by
              have h5 : evenSigmaProd (5 * 10 ^ (m - 2)) =
                  evenSigmaProd (5 * 10 ^ (m - 2) - 1) :=
                evenSigmaProd_five_mul_eq (Nat.one_le_pow (m - 2) 10 (by norm_num))
              rw [hr_half, h5, evenSigmaProd_five_mul_pow_sub_one_real (m - 2),
                show m - 2 + 1 = m - 1 by omega, sub_self]
            have hc_eq : (generalSigmaProd r : ℝ) = (45 / 44 : ℝ) * ((45 : ℝ) ^ (m - 1) - 1) := by
              have h2r : r = 2 * (5 * 10 ^ (m - 2)) := by rw [hr_eq, h10]
              rw [h2r, generalSigmaProd_two_mul,
                evenSigmaProd_five_mul_eq (Nat.one_le_pow (m - 2) 10 (by norm_num))]
              push_cast
              rw [evenSigmaProd_five_mul_pow_sub_one_real (m - 2),
                oddSigmaProd_five_mul_pow_real (m - 2), show m - 2 + 1 = m - 1 by omega]
              ring
            rw [heven_zero, hc_eq]
            ring
        · simp only [hlt', ↓reduceIte]
          have hr_half : (r - 1 + 1) / 2 = r / 2 := by omega
          have h2r : 2 * (r / 2) = r := by
            rcases hrev with ⟨t, ht⟩
            omega
          have hc_r : (generalSigmaProd r : ℝ) =
              (evenSigmaProd (r / 2) : ℝ) + (oddSigmaProd (r / 2) : ℝ) := by
            conv_lhs => rw [← h2r, generalSigmaProd_two_mul]
            push_cast
            rfl
          rw [hr_half, hc_r]
          ring
  · have hrodd : Odd r := Nat.not_even_iff_odd.mp hrev
    have hn_odd : Odd (d * 10 ^ m + r) := (hpow_even.mul_left d).add_odd hrodd
    set q := (d * 10 ^ m + r - 1) / 2
    have h2q1 : d * 10 ^ m + r = 2 * q + 1 := by
      rcases hn_odd with ⟨t, ht⟩
      omega
    have hq_succ : q + 1 = (d * 10 ^ m + r + 1) / 2 := by omega
    have hr1_even : Even (r - 1) := by
      rcases hrodd with ⟨t, ht⟩
      exact ⟨t, by omega⟩
    have hq_eq : q = (d * 10 ^ m + (r - 1)) / 2 := by omega
    rw [h2q1, generalSigmaProd_two_mul_add_one_eq_add_succ]
    push_cast
    rw [hq_succ, oddSigmaProd_mul_pow_ten_add hm hd1 hd9 hr hrodd,
      hq_eq, evenSigmaProd_mul_pow_ten_add hm hd1 hd9 (by omega) hr1_even]
    by_cases hlt : r < 10 ^ (m - 1)
    · have hlt' : r - 1 < 10 ^ (m - 1) := by omega
      simp only [hlt, hlt', ↓reduceIte, mul_zero, add_zero]
      ring
    · simp only [hlt, ↓reduceIte]
      by_cases hlt' : r - 1 < 10 ^ (m - 1)
      · have hr_eq1 : r = 10 ^ (m - 1) := by omega
        have hm1 : m = 1 := by
          by_contra hm_ne
          have hev10 : Even (10 ^ (m - 1)) := by
            refine ⟨5 * 10 ^ (m - 2), ?_⟩
            conv_lhs => rw [show m - 1 = (m - 2) + 1 by omega, pow_succ']
            ring
          rw [← hr_eq1] at hev10
          exact hrev hev10
        subst hm1
        simp only [Nat.sub_self, pow_zero] at hr_eq1
        subst hr_eq1
        simp only [Nat.sub_self, mul_zero, pow_zero, sub_self]
        have hc1 : generalSigmaProd 1 = 1 := by
          have h := generalSigmaProd_succ 0
          rw [generalSigmaProd_zero, zero_add, digitProd_of_lt_ten (by norm_num)] at h
          exact h
        have hb1 : oddSigmaProd 1 = 1 := by
          have h := oddSigmaProd_succ 0
          rw [oddSigmaProd_zero, zero_add, mul_zero, zero_add,
            digitProd_of_lt_ten (by norm_num)] at h
          exact h
        norm_num [hc1, hb1]
        ring
      · simp only [hlt', ↓reduceIte]
        have hr_eq : 2 * ((r - 1) / 2) + 1 = r := by
          rcases hrodd with ⟨t, ht⟩
          omega
        have hr_succ : (r - 1) / 2 + 1 = (r + 1) / 2 := by omega
        have hc_r : (generalSigmaProd r : ℝ) =
            (evenSigmaProd ((r - 1) / 2) : ℝ) + (oddSigmaProd ((r + 1) / 2) : ℝ) := by
          conv_lhs => rw [← hr_eq, generalSigmaProd_two_mul_add_one_eq_add_succ, hr_succ]
          push_cast
          rfl
        rw [hc_r]
        ring

/-! ### Part 3: Errata witness for the odd-index display typo -/

/-- Counterexample witness for the display typo `c(2n_2 + 1) = c(2n_2) + C(2n_2)` on line 581 of
`main.tex`: at `n_2 = 1`, `c(3) = 6 ≠ 5 = c(2) + C(2)`. -/
theorem errata_sec4_odd_step_typo :
    generalSigmaProd (2 * 1 + 1) ≠ generalSigmaProd (2 * 1) + digitProd (2 * 1) := by
  have hc3 : generalSigmaProd 3 = 6 := by
    have h := two_mul_generalSigmaProd_of_lt_ten (n := 3) (by norm_num)
    omega
  have hc2 : generalSigmaProd 2 = 3 := by
    have h := two_mul_generalSigmaProd_of_lt_ten (n := 2) (by norm_num)
    omega
  have hd2 : digitProd 2 = 2 := digitProd_of_lt_ten (by norm_num)
  norm_num [hc3, hc2, hd2]

end Papers.arxiv_2203_07227

end
