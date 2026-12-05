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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2203_07227.Defs

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Block Formulas and Closed Formula for the Odd Sequence `b(n)`

This module develops the exact block-sum formulas, the leading-digit block recursion, and the
decimal closed formula for the odd Smarandache sigma-product-of-digits sequence
`oddSigmaProd` ($b(n) = \sum_{k=1}^{n} C(2k - 1)$), all under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2203_07227.oddContribSum_pow_ten_eq`: zero-digit reduction
  $C(10^{k-1} \to 10^k - 1) = C(\text{\texttt{Nat.repunit 10 }} k \to 10^k - 1)$ for $k \ge 1$.
- `Papers.arxiv_2203_07227.oddContribSum_repunit_block`: exact block formula
  $C(\text{\texttt{Nat.repunit 10 }} k \to 10^k - 1) = 5^{k+1} \cdot 9^{k-1}$ for $k \ge 1$.
- `Papers.arxiv_2203_07227.oddContribSum_pow_ten_block`: power-of-ten block formula
  $C(10^{k-1} \to 10^k - 1) = 5^{k+1} \cdot 9^{k-1}$ for $k \ge 1$.
- `Papers.arxiv_2203_07227.oddContribSum_table_values`: exact verification of the first four
  block totals ($25, 1125, 50625, 2278125$).
- `Papers.arxiv_2203_07227.fortyFour_mul_oddSigmaProd_five_mul_pow` and
  `Papers.arxiv_2203_07227.oddSigmaProd_five_mul_pow_real`: cumulative sum formula
  $b(5 \cdot 10^m) = \frac{25}{44}(45^{m+1} - 1)$.
- `Papers.arxiv_2203_07227.oddSigmaProd_mul_pow_ten_add`: leading-digit block recursion for
  $b((d \cdot 10^m + r + 1)/2)$.
- `Papers.arxiv_2203_07227.oddSigmaProd_closed_formula_of_sum` and
  `Papers.arxiv_2203_07227.oddSigmaProd_closed_formula`: decimal closed formula for $b(n)$.
- `Papers.arxiv_2203_07227.oddSigmaProd_4637`: evaluation $b(4637) = 1894354$.

## Source correspondence

Formalizes Sections 3.1 and 3.2 (Table 2, Eq. , Eq. , the example
$b(4637) = 1894354$, and Theorem 4 ) of Luca Onnis, *On the general Smarandache's
sigma product of digits*, `arXiv:2203.07227v1`, `main.tex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2203_07227

open Finset

/-! ### Zero-digit reduction and block formula -/

private lemma oddContribSum_eq_zero_of_lt {a b : ℕ} (h : b < a) : oddContribSum a b = 0 := by
  rw [oddContribSum_def, Icc_eq_empty (by omega : ¬ a ≤ b)]
  simp

private lemma even_pow_ten {m : ℕ} (hm : 1 ≤ m) : Even (10 ^ m) := by
  cases m with
  | zero => omega
  | succ m =>
    refine ⟨5 * 10 ^ m, ?_⟩
    rw [pow_succ']
    ring

private lemma oddSigmaProd_of_le_five {n : ℕ} (hn : n ≤ 5) : oddSigmaProd n = n ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [oddSigmaProd_succ, ih (by omega), digitProd_of_lt_ten (by omega)]
    ring

/-- Any `k`-digit integer below `Nat.repunit 10 k` contains a zero digit, so the odd contribution
sum over `[10 ^ (k - 1), 10 ^ k - 1]` coincides with that over `[Nat.repunit 10 k, 10 ^ k - 1]`. -/
theorem oddContribSum_pow_ten_eq {k : ℕ} (hk : 1 ≤ k) :
    oddContribSum (10 ^ (k - 1)) (10 ^ k - 1) = oddContribSum (Nat.repunit 10 k) (10 ^ k - 1) := by
  cases k with
  | zero => omega
  | succ k =>
    simp only [Nat.add_sub_cancel]
    rw [oddContribSum_def, oddContribSum_def]
    refine (Finset.sum_subset ?_ ?_).symm
    · intro p hp
      simp only [mem_filter, mem_Icc] at hp ⊢
      have hle : 10 ^ k ≤ Nat.repunit 10 (k + 1) := by
        rw [Nat.repunit_succ]
        omega
      exact ⟨⟨le_trans hle hp.1.1, hp.1.2⟩, hp.2⟩
    · intro p hp hnot
      simp only [mem_filter, mem_Icc] at hp hnot
      have hlt : p < Nat.repunit 10 (k + 1) := by
        by_contra hge
        exact hnot ⟨⟨by omega, hp.1.2⟩, hp.2⟩
      exact digitProd_eq_zero_of_lt_repunit hp.1.1 hlt

/-- Factoring out the leading digit `d` on a prefix `[d * 10 ^ m, d * 10 ^ m + u]` (with `m ≥ 1`,
`1 ≤ d < 10`, and `u < 10 ^ m`) of the `d`-th `(m + 1)`-digit block. -/
theorem oddContribSum_leading_digit_prefix {m d u : ℕ} (hm : 1 ≤ m) (hd1 : 1 ≤ d) (hd9 : d < 10)
    (hu : u < 10 ^ m) :
    oddContribSum (d * 10 ^ m) (d * 10 ^ m + u) =
      if u < 10 ^ (m - 1) then 0 else d * oddContribSum (10 ^ (m - 1)) u := by
  have h2 : ∃ q, d * 10 ^ m = 2 * q := by
    rcases even_pow_ten hm with ⟨q, hq⟩
    exact ⟨d * q, by rw [hq]; ring⟩
  rw [oddContribSum_def]
  have hshift :
      ∑ p ∈ (Icc (d * 10 ^ m) (d * 10 ^ m + u)).filter Odd, digitProd p =
        ∑ t ∈ (Icc 0 u).filter Odd, digitProd (d * 10 ^ m + t) := by
    refine (Finset.sum_nbij (fun t ↦ d * 10 ^ m + t) ?_ ?_ ?_ ?_).symm
    · intro t ht
      simp only [mem_filter, mem_Icc] at ht ⊢
      rcases ht.2 with ⟨k, rfl⟩
      rcases h2 with ⟨q, hq⟩
      exact ⟨⟨by omega, by omega⟩, ⟨q + k, by omega⟩⟩
    · intro t₁ _ t₂ _ h
      dsimp only at h
      omega
    · intro p hp
      simp only [mem_coe, mem_filter, mem_Icc] at hp
      rcases hp.2 with ⟨k, rfl⟩
      rcases h2 with ⟨q, hq⟩
      refine ⟨2 * k + 1 - d * 10 ^ m, ?_, ?_⟩
      · simp only [mem_coe, mem_filter, mem_Icc]
        exact ⟨⟨by omega, by omega⟩, ⟨k - q, by omega⟩⟩
      · dsimp only
        omega
    · intro t _
      rfl
  rw [hshift]
  have hterm :
      ∑ t ∈ (Icc 0 u).filter Odd, digitProd (d * 10 ^ m + t) =
        ∑ t ∈ (Icc 0 u).filter Odd, if t < 10 ^ (m - 1) then 0 else d * digitProd t := by
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    simp only [mem_filter, mem_Icc] at ht
    rw [digitProd_mul_pow_ten_add hd1 hd9 (by omega)]
    simp only [show m ≠ 0 by omega, ↓reduceIte]
  rw [hterm]
  split_ifs with hlt
  · refine Finset.sum_eq_zero fun t ht ↦ ?_
    simp only [mem_filter, mem_Icc] at ht
    simp only [show t < 10 ^ (m - 1) by omega, ↓reduceIte]
  · rw [oddContribSum_def, Finset.mul_sum]
    have hsub :
        ∑ t ∈ (Icc (10 ^ (m - 1)) u).filter Odd,
            (if t < 10 ^ (m - 1) then 0 else d * digitProd t) =
          ∑ t ∈ (Icc 0 u).filter Odd,
            (if t < 10 ^ (m - 1) then 0 else d * digitProd t) := by
      refine Finset.sum_subset ?_ ?_
      · intro t ht
        simp only [mem_filter, mem_Icc] at ht ⊢
        exact ⟨⟨by omega, ht.1.2⟩, ht.2⟩
      · intro t ht hnot
        simp only [mem_filter, mem_Icc] at ht hnot
        have ht_lt : t < 10 ^ (m - 1) := by
          by_contra hge
          exact hnot ⟨⟨by omega, ht.1.2⟩, ht.2⟩
        simp only [ht_lt, ↓reduceIte]
    rw [← hsub]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    simp only [mem_filter, mem_Icc] at ht
    simp only [show ¬ t < 10 ^ (m - 1) by omega, ↓reduceIte]

/-- Factoring out the leading digit `d` on a complete `(m + 1)`-digit block
`[d * 10 ^ m, (d + 1) * 10 ^ m - 1]`. -/
theorem oddContribSum_leading_digit_block {m d : ℕ} (hm : 1 ≤ m) (hd1 : 1 ≤ d) (hd9 : d < 10) :
    oddContribSum (d * 10 ^ m) ((d + 1) * 10 ^ m - 1) =
      d * oddContribSum (10 ^ (m - 1)) (10 ^ m - 1) := by
  have h10m : 1 ≤ 10 ^ m := Nat.one_le_pow m 10 (by norm_num)
  have h10prev : 10 ^ (m - 1) ≤ 10 ^ m - 1 := by
    cases m with
    | zero => omega
    | succ m' =>
      simp only [Nat.add_sub_cancel]
      have hpos : 1 ≤ 10 ^ m' := Nat.one_le_pow m' 10 (by norm_num)
      rw [pow_succ']
      omega
  have hsub := oddContribSum_leading_digit_prefix hm hd1 hd9 (u := 10 ^ m - 1) (by omega)
  have hend : d * 10 ^ m + (10 ^ m - 1) = (d + 1) * 10 ^ m - 1 := by
    have hmul : (d + 1) * 10 ^ m = d * 10 ^ m + 10 ^ m := by ring
    omega
  rw [hend] at hsub
  rw [hsub]
  simp only [show ¬ 10 ^ m - 1 < 10 ^ (m - 1) by omega, ↓reduceIte]

/-- Sum of complete `(m + 1)`-digit blocks with leading digits `1, ..., d - 1`. -/
theorem oddContribSum_full_blocks {m d : ℕ} (hm : 1 ≤ m) (hd1 : 1 ≤ d) (hd10 : d ≤ 10) :
    oddContribSum (10 ^ m) (d * 10 ^ m - 1) =
      (∑ j ∈ Ico 1 d, j) * oddContribSum (10 ^ (m - 1)) (10 ^ m - 1) := by
  have h10m : 1 ≤ 10 ^ m := Nat.one_le_pow m 10 (by norm_num)
  induction d with
  | zero => omega
  | succ d ih =>
    rcases eq_or_ne d 0 with rfl | hd0
    · simp only [zero_add, one_mul, Ico_self, sum_empty, zero_mul]
      exact oddContribSum_eq_zero_of_lt (by omega)
    · have hd1' : 1 ≤ d := by omega
      have hd9 : d < 10 := by omega
      rcases eq_or_ne d 1 with rfl | hd_ne1
      · have hIco : ∑ j ∈ Ico 1 2, j = 1 := by decide
        have h1 := oddContribSum_leading_digit_block hm (d := 1) (by omega) (by omega)
        norm_num at h1
        rw [hIco, one_mul]
        exact h1
      · have hle1 : 10 ^ m ≤ d * 10 ^ m - 1 := by
          have : 2 * 10 ^ m ≤ d * 10 ^ m := Nat.mul_le_mul_right _ (by omega)
          omega
        have hle2 : d * 10 ^ m - 1 ≤ (d + 1) * 10 ^ m - 1 := by
          have : d * 10 ^ m ≤ (d + 1) * 10 ^ m := Nat.mul_le_mul_right _ (by omega)
          omega
        rw [oddContribSum_split hle1 hle2]
        have hsucc : d * 10 ^ m - 1 + 1 = d * 10 ^ m := by
          have : 1 ≤ d * 10 ^ m := Nat.mul_pos hd1' h10m
          omega
        rw [hsucc, ih hd1' (by omega), oddContribSum_leading_digit_block hm hd1' hd9,
          Finset.sum_Ico_succ_top hd1']
        ring

/-- Exact power-of-ten block formula for the odd sequence: for every `k ≥ 1`,
`oddContribSum (10 ^ (k - 1)) (10 ^ k - 1) = 5 ^ (k + 1) * 9 ^ (k - 1)`. -/
theorem oddContribSum_pow_ten_block {k : ℕ} (hk : 1 ≤ k) :
    oddContribSum (10 ^ (k - 1)) (10 ^ k - 1) = 5 ^ (k + 1) * 9 ^ (k - 1) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk0
    · norm_num
      rw [oddContribSum_one_eq (n := 5) (by norm_num), oddSigmaProd_of_le_five (by norm_num)]
      rfl
    · have hk1 : 1 ≤ k := by omega
      simp only [Nat.add_sub_cancel]
      have h10 : 10 ^ (k + 1) = 10 * 10 ^ k := by rw [pow_succ']
      rw [h10, oddContribSum_full_blocks hk1 (by norm_num) (by norm_num)]
      have h45 : ∑ j ∈ Ico 1 10, j = 45 := by decide
      rw [h45, ih hk1]
      have h9 : 9 * 9 ^ (k - 1) = 9 ^ k := by
        rw [← pow_succ', Nat.sub_add_cancel hk1]
      calc
        45 * (5 ^ (k + 1) * 9 ^ (k - 1)) = 5 ^ (k + 2) * (9 * 9 ^ (k - 1)) := by ring
        _ = 5 ^ (k + 2) * 9 ^ k := by rw [h9]

/-- Exact repunit block formula for the odd sequence: for every `k ≥ 1`,
`oddContribSum (Nat.repunit 10 k) (10 ^ k - 1) = 5 ^ (k + 1) * 9 ^ (k - 1)`. -/
theorem oddContribSum_repunit_block {k : ℕ} (hk : 1 ≤ k) :
    oddContribSum (Nat.repunit 10 k) (10 ^ k - 1) = 5 ^ (k + 1) * 9 ^ (k - 1) := by
  rw [← oddContribSum_pow_ten_eq hk, oddContribSum_pow_ten_block hk]

/-- Verification of the first four repunit-to-nines odd block totals (`k = 1, 2, 3, 4`). -/
theorem oddContribSum_table_values :
    oddContribSum 1 9 = 25 ∧
      oddContribSum 11 99 = 1125 ∧
      oddContribSum 111 999 = 50625 ∧
      oddContribSum 1111 9999 = 2278125 := by
  have h1 := oddContribSum_repunit_block (k := 1) (by norm_num)
  have h2 := oddContribSum_repunit_block (k := 2) (by norm_num)
  have h3 := oddContribSum_repunit_block (k := 3) (by norm_num)
  have h4 := oddContribSum_repunit_block (k := 4) (by norm_num)
  norm_num [Nat.repunit_succ', Nat.repunit_zero] at h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

/-! ### Cumulative block sum -/

/-- Expression of `oddSigmaProd (5 * 10 ^ m)` as the full odd contribution sum up to
`10 ^ (m + 1) - 1`. -/
theorem oddSigmaProd_five_mul_pow_eq (m : ℕ) :
    oddSigmaProd (5 * 10 ^ m) = oddContribSum 1 (10 ^ (m + 1) - 1) := by
  have hpos : 1 ≤ 5 * 10 ^ m := by
    have : 1 ≤ 10 ^ m := Nat.one_le_pow m 10 (by norm_num)
    omega
  rw [← oddContribSum_one_eq hpos]
  congr 1
  rw [pow_succ']
  omega

/-- Natural-number form of the cumulative block sum:
`44 * oddSigmaProd (5 * 10 ^ m) = 25 * (45 ^ (m + 1) - 1)`. -/
theorem fortyFour_mul_oddSigmaProd_five_mul_pow (m : ℕ) :
    44 * oddSigmaProd (5 * 10 ^ m) = 25 * (45 ^ (m + 1) - 1) := by
  induction m with
  | zero =>
    rw [oddSigmaProd_five_mul_pow_eq]
    have h1 : oddContribSum 1 9 = 25 := oddContribSum_table_values.1
    norm_num [h1]
  | succ m ih =>
    rw [oddSigmaProd_five_mul_pow_eq]
    have h10 : 1 ≤ 10 ^ (m + 1) := Nat.one_le_pow (m + 1) 10 (by norm_num)
    have h10_ge : 1 ≤ 10 ^ (m + 1) - 1 := by
      have : 1 ≤ 10 ^ m := Nat.one_le_pow m 10 (by norm_num)
      rw [pow_succ']
      omega
    have h10_le : 10 ^ (m + 1) - 1 ≤ 10 ^ (m + 2) - 1 := by
      rw [pow_succ' (10 : ℕ) (m + 1)]
      omega
    rw [oddContribSum_split h10_ge h10_le, Nat.sub_add_cancel h10,
      ← oddSigmaProd_five_mul_pow_eq m]
    have hblock := oddContribSum_pow_ten_block (k := m + 2) (by omega)
    rw [show m + 2 - 1 = m + 1 by omega, show m + 2 + 1 = m + 3 by omega] at hblock
    rw [hblock, mul_add, ih]
    have h45 : 1 ≤ 45 ^ (m + 1) := Nat.one_le_pow (m + 1) 45 (by norm_num)
    have h59 : 5 ^ (m + 3) * 9 ^ (m + 1) = 25 * 45 ^ (m + 1) := by
      rw [show (45 : ℕ) = 5 * 9 by norm_num, mul_pow]
      ring
    have hpow : 45 ^ (m + 2) = 45 * 45 ^ (m + 1) := by rw [pow_succ']
    rw [h59, hpow]
    omega

/-- Real-valued cumulative block sum:
`oddSigmaProd (5 * 10 ^ m) = (25 / 44) * (45 ^ (m + 1) - 1)`. -/
theorem oddSigmaProd_five_mul_pow_real (m : ℕ) :
    (oddSigmaProd (5 * 10 ^ m) : ℝ) = (25 / 44 : ℝ) * ((45 : ℝ) ^ (m + 1) - 1) := by
  have hnat := fortyFour_mul_oddSigmaProd_five_mul_pow m
  have h45 : 1 ≤ 45 ^ (m + 1) := Nat.one_le_pow (m + 1) 45 (by norm_num)
  have hreal : (44 : ℝ) * (oddSigmaProd (5 * 10 ^ m) : ℝ) =
      (25 : ℝ) * ((45 : ℝ) ^ (m + 1) - 1) := by
    have hcast : ((44 * oddSigmaProd (5 * 10 ^ m) : ℕ) : ℝ) =
        ((25 * (45 ^ (m + 1) - 1) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast [Nat.cast_sub h45] at hcast
    exact hcast
  linarith

/-! ### Leading-digit block recursion -/

private lemma sum_Ico_one_real {d : ℕ} (hd : 1 ≤ d) :
    ∑ j ∈ Ico 1 d, (j : ℝ) = (d : ℝ) * ((d : ℝ) - 1) / 2 := by
  induction d with
  | zero => omega
  | succ d ih =>
    rcases eq_or_ne d 0 with rfl | hd0
    · simp
    · rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ d), ih (by omega)]
      push_cast
      ring

private lemma oddContribSum_pow_ten_to_odd_real {m r : ℕ} (hm : 1 ≤ m)
    (hge : 10 ^ (m - 1) ≤ r) (hrodd : Odd r) :
    (oddContribSum (10 ^ (m - 1)) r : ℝ) =
      (oddSigmaProd ((r + 1) / 2) : ℝ) - (25 / 44 : ℝ) * ((45 : ℝ) ^ (m - 1) - 1) := by
  have hr_pos : 1 ≤ (r + 1) / 2 := by
    rcases hrodd with ⟨k, rfl⟩
    omega
  have hr_eq : 2 * ((r + 1) / 2) - 1 = r := by
    rcases hrodd with ⟨k, rfl⟩
    omega
  have hsum_r : oddContribSum 1 r = oddSigmaProd ((r + 1) / 2) := by
    conv_lhs => rw [← hr_eq]
    exact oddContribSum_one_eq hr_pos
  cases m with
  | zero => omega
  | succ m' =>
    simp only [Nat.add_sub_cancel] at hge ⊢
    cases m' with
    | zero =>
      simp only [pow_zero, sub_self, mul_zero, sub_zero]
      exact_mod_cast hsum_r
    | succ m'' =>
      have h10 : 1 ≤ 10 ^ (m'' + 1) := Nat.one_le_pow (m'' + 1) 10 (by norm_num)
      have h10_ge : 1 ≤ 10 ^ (m'' + 1) - 1 := by
        have : 1 ≤ 10 ^ m'' := Nat.one_le_pow m'' 10 (by norm_num)
        rw [pow_succ']
        omega
      have hsplit := oddContribSum_split h10_ge (by omega : 10 ^ (m'' + 1) - 1 ≤ r)
      rw [Nat.sub_add_cancel h10, hsum_r, ← oddSigmaProd_five_mul_pow_eq m''] at hsplit
      have hcast : (oddSigmaProd ((r + 1) / 2) : ℝ) =
          (oddSigmaProd (5 * 10 ^ m'') : ℝ) + (oddContribSum (10 ^ (m'' + 1)) r : ℝ) := by
        exact_mod_cast hsplit
      rw [oddSigmaProd_five_mul_pow_real m''] at hcast
      linarith

/-- Leading-digit block recursion for `oddSigmaProd`: decomposes `b((d * 10 ^ m + r + 1) / 2)`
into the cumulative lower-digit total, the full blocks with leading digits `1, ..., d - 1`, and
the leading-digit-`d` remainder up to `r`. -/
theorem oddSigmaProd_mul_pow_ten_add {m d r : ℕ} (hm : 1 ≤ m) (hd1 : 1 ≤ d) (hd9 : d < 10)
    (hr : r < 10 ^ m) (hrodd : Odd r) :
    (oddSigmaProd ((d * 10 ^ m + r + 1) / 2) : ℝ) =
      (25 / 44 : ℝ) * ((45 : ℝ) ^ m - 1) +
        (5 / 18 : ℝ) * (d : ℝ) * ((d : ℝ) - 1) * (45 : ℝ) ^ m +
        (d : ℝ) *
          (if r < 10 ^ (m - 1) then 0
           else (oddSigmaProd ((r + 1) / 2) : ℝ) - (25 / 44 : ℝ) * ((45 : ℝ) ^ (m - 1) - 1)) := by
  have h10m : 1 ≤ 10 ^ m := Nat.one_le_pow m 10 (by norm_num)
  have hN_odd : Odd (d * 10 ^ m + r) := by
    rcases even_pow_ten hm with ⟨q, hq⟩
    rcases hrodd with ⟨k, rfl⟩
    refine ⟨d * q + k, ?_⟩
    rw [hq]
    ring
  have hN_pos : 1 ≤ (d * 10 ^ m + r + 1) / 2 := by
    rcases hN_odd with ⟨k, hk⟩
    omega
  have hN_eq : 2 * ((d * 10 ^ m + r + 1) / 2) - 1 = d * 10 ^ m + r := by
    rcases hN_odd with ⟨k, hk⟩
    omega
  have htotal : oddSigmaProd ((d * 10 ^ m + r + 1) / 2) = oddContribSum 1 (d * 10 ^ m + r) := by
    rw [← oddContribSum_one_eq hN_pos, hN_eq]
  have h10_ge : 1 ≤ 10 ^ m - 1 := by
    cases m with
    | zero => omega
    | succ m' =>
      have : 1 ≤ 10 ^ m' := Nat.one_le_pow m' 10 (by norm_num)
      rw [pow_succ']
      omega
  have h10_le : 10 ^ m - 1 ≤ d * 10 ^ m + r := by
    have : 10 ^ m ≤ d * 10 ^ m := Nat.le_mul_of_pos_left _ hd1
    omega
  have hsplit1 :
      oddContribSum 1 (d * 10 ^ m + r) =
        oddContribSum 1 (10 ^ m - 1) + oddContribSum (10 ^ m) (d * 10 ^ m + r) := by
    rw [oddContribSum_split h10_ge h10_le, Nat.sub_add_cancel h10m]
  have hsplit2 :
      oddContribSum (10 ^ m) (d * 10 ^ m + r) =
        oddContribSum (10 ^ m) (d * 10 ^ m - 1) +
          oddContribSum (d * 10 ^ m) (d * 10 ^ m + r) := by
    rcases eq_or_ne d 1 with rfl | hd_ne1
    · rw [one_mul, oddContribSum_eq_zero_of_lt (a := 10 ^ m) (b := 10 ^ m - 1) (by omega),
        zero_add]
    · have hle1 : 10 ^ m ≤ d * 10 ^ m - 1 := by
        have : 2 * 10 ^ m ≤ d * 10 ^ m := Nat.mul_le_mul_right _ (by omega)
        omega
      have hle2 : d * 10 ^ m - 1 ≤ d * 10 ^ m + r := by omega
      have hsucc : d * 10 ^ m - 1 + 1 = d * 10 ^ m := by
        have : 1 ≤ d * 10 ^ m := Nat.mul_pos hd1 h10m
        omega
      rw [oddContribSum_split hle1 hle2, hsucc]
  have hlow : (oddContribSum 1 (10 ^ m - 1) : ℝ) = (25 / 44 : ℝ) * ((45 : ℝ) ^ m - 1) := by
    have hpow : m - 1 + 1 = m := Nat.sub_add_cancel hm
    have heq := oddSigmaProd_five_mul_pow_eq (m - 1)
    rw [hpow] at heq
    rw [← heq, oddSigmaProd_five_mul_pow_real (m - 1), hpow]
  have hmid :
      (oddContribSum (10 ^ m) (d * 10 ^ m - 1) : ℝ) =
        (5 / 18 : ℝ) * (d : ℝ) * ((d : ℝ) - 1) * (45 : ℝ) ^ m := by
    rw [oddContribSum_full_blocks hm hd1 (by omega), oddContribSum_pow_ten_block hm]
    push_cast
    rw [sum_Ico_one_real hd1]
    have h9 : (9 : ℝ) * (9 : ℝ) ^ (m - 1) = (9 : ℝ) ^ m := by
      rw [← pow_succ', Nat.sub_add_cancel hm]
    have h45 : (45 : ℝ) ^ m = (5 : ℝ) ^ m * (9 : ℝ) ^ m := by
      rw [show (45 : ℝ) = 5 * 9 by norm_num, mul_pow]
    rw [h45, ← h9]
    ring
  have hrem :
      (oddContribSum (d * 10 ^ m) (d * 10 ^ m + r) : ℝ) =
        (d : ℝ) *
          (if r < 10 ^ (m - 1) then 0
           else (oddSigmaProd ((r + 1) / 2) : ℝ) - (25 / 44 : ℝ) * ((45 : ℝ) ^ (m - 1) - 1)) := by
    rw [oddContribSum_leading_digit_prefix hm hd1 hd9 hr]
    split_ifs with hlt
    · simp
    · push_cast
      rw [oddContribSum_pow_ten_to_odd_real hm (by omega) hrodd]
  have hcast :
      (oddSigmaProd ((d * 10 ^ m + r + 1) / 2) : ℝ) =
        (oddContribSum 1 (10 ^ m - 1) : ℝ) +
          (oddContribSum (10 ^ m) (d * 10 ^ m - 1) : ℝ) +
          (oddContribSum (d * 10 ^ m) (d * 10 ^ m + r) : ℝ) := by
    have hnat :
        oddSigmaProd ((d * 10 ^ m + r + 1) / 2) =
          oddContribSum 1 (10 ^ m - 1) +
            oddContribSum (10 ^ m) (d * 10 ^ m - 1) +
            oddContribSum (d * 10 ^ m) (d * 10 ^ m + r) := by
      rw [htotal, hsplit1, hsplit2, add_assoc]
    exact_mod_cast hnat
  rw [hcast, hlow, hmid, hrem]

/-! ### Decimal closed formula for `oddSigmaProd` -/

private lemma sum_digits_lt_pow_ten {M : ℕ} {a : ℕ → ℕ} (hlt : ∀ k < M, a k < 10) :
    ∑ k ∈ range M, a k * 10 ^ k < 10 ^ M := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have hih := ih (fun k hk ↦ hlt k (by omega))
    have hM := hlt M (by omega)
    have hmul : a M * 10 ^ M ≤ 9 * 10 ^ M := Nat.mul_le_mul_right _ (by omega)
    have h10 : 9 * 10 ^ M + 10 ^ M = 10 ^ M * 10 := by ring
    omega

private lemma odd_sum_digits_iff {m : ℕ} {a : ℕ → ℕ} :
    Odd (∑ k ∈ range (m + 1), a k * 10 ^ k) ↔ Odd (a 0) := by
  rw [Finset.sum_range_succ']
  simp only [pow_zero, mul_one]
  have hev : ∃ q, ∑ k ∈ range m, a (k + 1) * 10 ^ (k + 1) = 2 * q := by
    refine ⟨∑ k ∈ range m, a (k + 1) * (5 * 10 ^ k), ?_⟩
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [pow_succ']
    ring
  rcases hev with ⟨q, hq⟩
  rw [hq]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k - q, by omega⟩
  · rintro ⟨k, hk⟩
    exact ⟨q + k, by omega⟩

private lemma ofDigits_eq_sum_getD (b : ℕ) :
    ∀ l : List ℕ, Nat.ofDigits b l = ∑ k ∈ range l.length, l.getD k 0 * b ^ k
  | [] => by simp [Nat.ofDigits]
  | d :: t => by
    simp only [Nat.ofDigits, List.length_cons]
    rw [Finset.sum_range_succ', ofDigits_eq_sum_getD b t, Finset.mul_sum]
    simp only [pow_zero, mul_one, List.getD_cons_zero, List.getD_cons_succ]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [pow_succ']
    ring

/-- Closed formula for `oddSigmaProd n` given any base-10 digit expansion of `2 * n - 1` with
nonzero leading digit `a m` and odd units digit `a 0`. -/
theorem oddSigmaProd_closed_formula_of_sum {n m : ℕ} {a : ℕ → ℕ}
    (hsum : 2 * n - 1 = ∑ k ∈ range (m + 1), a k * 10 ^ k)
    (hlt : ∀ k ≤ m, a k < 10) (ham : a m ≠ 0) (ha0 : Odd (a 0)) :
    (oddSigmaProd n : ℝ) =
      (25 / 44 : ℝ) * ((45 : ℝ) ^ m - 1) +
        ∑ k ∈ Icc 1 m,
          (∏ j ∈ Ioc k m, (a j : ℝ)) *
            ((5 : ℝ) ^ (k + 1) * (9 : ℝ) ^ (k - 1) * ((a k : ℝ) * ((a k : ℝ) - 1) / 2)) +
        (∏ i ∈ Icc 1 m, (a i : ℝ)) * (((a 0 : ℝ) + 1) / 2) ^ 2 := by
  induction m generalizing n with
  | zero =>
    simp only [zero_add, range_one, sum_singleton, pow_zero, mul_one] at hsum
    have ha0_lt : a 0 < 10 := hlt 0 le_rfl
    have ha0_ge : 1 ≤ a 0 := by
      rcases ha0 with ⟨k, hk⟩
      omega
    have hn_le : n ≤ 5 := by omega
    have hn_ge : 1 ≤ n := by omega
    have h2n : 2 * n = a 0 + 1 := by omega
    have hsq : oddSigmaProd n = n ^ 2 := oddSigmaProd_of_le_five hn_le
    have hn_real : ((a 0 : ℝ) + 1) / 2 = (n : ℝ) := by
      have hcast : (2 : ℝ) * (n : ℝ) = (a 0 : ℝ) + 1 := by exact_mod_cast h2n
      linarith
    simp only [pow_zero, sub_self, mul_zero, Icc_eq_empty (by omega : ¬ 1 ≤ 0), sum_empty,
      prod_empty, zero_add, one_mul, hn_real]
    exact_mod_cast hsq
  | succ m ih =>
    set d : ℕ := a (m + 1)
    set r : ℕ := ∑ k ∈ range (m + 1), a k * 10 ^ k
    have hsum' : 2 * n - 1 = d * 10 ^ (m + 1) + r := by
      rw [hsum, Finset.sum_range_succ, add_comm]
    have hd1 : 1 ≤ d := by omega
    have hd9 : d < 10 := hlt (m + 1) le_rfl
    have hr_lt : r < 10 ^ (m + 1) := sum_digits_lt_pow_ten (fun k hk ↦ hlt k (by omega))
    have hrodd : Odd r := odd_sum_digits_iff.mpr ha0
    have hpos : 1 ≤ d * 10 ^ (m + 1) + r := by
      have h1 : 1 ≤ d * 10 ^ (m + 1) := Nat.mul_pos hd1 (Nat.one_le_pow (m + 1) 10 (by norm_num))
      omega
    have hn_eq : n = (d * 10 ^ (m + 1) + r + 1) / 2 := by omega
    rw [hn_eq, oddSigmaProd_mul_pow_ten_add (by omega : 1 ≤ m + 1) hd1 hd9 hr_lt hrodd]
    simp only [Nat.add_sub_cancel]
    have htop_term :
        (5 / 18 : ℝ) * (d : ℝ) * ((d : ℝ) - 1) * (45 : ℝ) ^ (m + 1) =
          (5 : ℝ) ^ (m + 2) * (9 : ℝ) ^ m * ((d : ℝ) * ((d : ℝ) - 1) / 2) := by
      rw [show (45 : ℝ) = 5 * 9 by norm_num, mul_pow]
      ring
    have hsum_split :
        ∑ k ∈ Icc 1 (m + 1),
            (∏ j ∈ Ioc k (m + 1), (a j : ℝ)) *
              ((5 : ℝ) ^ (k + 1) * (9 : ℝ) ^ (k - 1) * ((a k : ℝ) * ((a k : ℝ) - 1) / 2)) =
          (d : ℝ) *
              (∑ k ∈ Icc 1 m,
                (∏ j ∈ Ioc k m, (a j : ℝ)) *
                  ((5 : ℝ) ^ (k + 1) * (9 : ℝ) ^ (k - 1) *
                    ((a k : ℝ) * ((a k : ℝ) - 1) / 2))) +
            (5 : ℝ) ^ (m + 2) * (9 : ℝ) ^ m * ((d : ℝ) * ((d : ℝ) - 1) / 2) := by
      rw [Finset.sum_Icc_succ_top (Nat.succ_pos m)]
      simp only [Ioc_self, prod_empty, one_mul, Nat.add_sub_cancel]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp only [mem_Icc] at hk
      have hIoc : Ioc k (m + 1) = insert (m + 1) (Ioc k m) := by
        ext x
        simp only [mem_Ioc, mem_insert]
        omega
      rw [hIoc, Finset.prod_insert (by simp only [mem_Ioc]; omega)]
      ring
    have hprod_split :
        ∏ i ∈ Icc 1 (m + 1), (a i : ℝ) = (d : ℝ) * ∏ i ∈ Icc 1 m, (a i : ℝ) := by
      have hIcc : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
        ext x
        simp only [mem_Icc, mem_insert]
        omega
      rw [hIcc, Finset.prod_insert (by simp only [mem_Icc]; omega)]
    have hrem :
        (if r < 10 ^ m then (0 : ℝ)
         else (oddSigmaProd ((r + 1) / 2) : ℝ) - (25 / 44 : ℝ) * ((45 : ℝ) ^ m - 1)) =
          ∑ k ∈ Icc 1 m,
              (∏ j ∈ Ioc k m, (a j : ℝ)) *
                ((5 : ℝ) ^ (k + 1) * (9 : ℝ) ^ (k - 1) * ((a k : ℝ) * ((a k : ℝ) - 1) / 2)) +
            (∏ i ∈ Icc 1 m, (a i : ℝ)) * (((a 0 : ℝ) + 1) / 2) ^ 2 := by
      by_cases ham0 : a m = 0
      · have hr_lt_m : r < 10 ^ m := by
          have hr_eq : r = ∑ k ∈ range m, a k * 10 ^ k := by
            simp only [r, Finset.sum_range_succ, ham0, zero_mul, add_zero]
          rw [hr_eq]
          exact sum_digits_lt_pow_ten (fun k hk ↦ hlt k (by omega))
        have hm_pos : 1 ≤ m := by
          by_contra hm0
          have hm_eq : m = 0 := by omega
          subst hm_eq
          rcases ha0 with ⟨k, hk⟩
          omega
        simp only [hr_lt_m, ↓reduceIte]
        have hsum_zero :
            ∑ k ∈ Icc 1 m,
                (∏ j ∈ Ioc k m, (a j : ℝ)) *
                  ((5 : ℝ) ^ (k + 1) * (9 : ℝ) ^ (k - 1) *
                    ((a k : ℝ) * ((a k : ℝ) - 1) / 2)) = 0 := by
          refine Finset.sum_eq_zero fun k hk ↦ ?_
          simp only [mem_Icc] at hk
          rcases eq_or_lt_of_le hk.2 with rfl | hkm
          · simp [ham0]
          · have hzero : ∏ j ∈ Ioc k m, (a j : ℝ) = 0 :=
              Finset.prod_eq_zero (mem_Ioc.mpr ⟨hkm, le_rfl⟩) (by simp [ham0])
            rw [hzero, zero_mul]
        have hprod_zero : ∏ i ∈ Icc 1 m, (a i : ℝ) = 0 :=
          Finset.prod_eq_zero (mem_Icc.mpr ⟨hm_pos, le_rfl⟩) (by simp [ham0])
        rw [hsum_zero, hprod_zero, zero_mul, add_zero]
      · have hr_ge_m : ¬ r < 10 ^ m := by
          have hr_ge : 10 ^ m ≤ r := by
            have hdecomp : r = (∑ k ∈ range m, a k * 10 ^ k) + a m * 10 ^ m := by
              simp only [r, Finset.sum_range_succ]
            have h1 : 10 ^ m ≤ a m * 10 ^ m := Nat.le_mul_of_pos_left _ (by omega)
            omega
          omega
        simp only [hr_ge_m, ↓reduceIte]
        have h2r : 2 * ((r + 1) / 2) - 1 = ∑ k ∈ range (m + 1), a k * 10 ^ k := by
          rcases hrodd with ⟨k, hk⟩
          omega
        have hih := ih h2r (fun k hk ↦ hlt k (by omega)) ham0
        linarith
    rw [htop_term, hsum_split, hprod_split, hrem]
    ring

/-- Closed formula for `oddSigmaProd n` (`n ≥ 1`) in terms of the base-10 digits of
`2 * n - 1`. -/
theorem oddSigmaProd_closed_formula {n : ℕ} (hn : 1 ≤ n) :
    let digits := Nat.digits 10 (2 * n - 1)
    let m := digits.length - 1
    let a : ℕ → ℕ := fun k ↦ digits.getD k 0
    (oddSigmaProd n : ℝ) =
      (25 / 44 : ℝ) * ((45 : ℝ) ^ m - 1) +
        ∑ k ∈ Icc 1 m,
          (∏ j ∈ Ioc k m, (a j : ℝ)) *
            ((5 : ℝ) ^ (k + 1) * (9 : ℝ) ^ (k - 1) * ((a k : ℝ) * ((a k : ℝ) - 1) / 2)) +
        (∏ i ∈ Icc 1 m, (a i : ℝ)) * (((a 0 : ℝ) + 1) / 2) ^ 2 := by
  dsimp only
  set digits := Nat.digits 10 (2 * n - 1)
  set m := digits.length - 1
  set a : ℕ → ℕ := fun k ↦ digits.getD k 0
  have hN_ne : 2 * n - 1 ≠ 0 := by omega
  have hne : digits ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hN_ne
  have hlen : m + 1 = digits.length := Nat.sub_add_cancel (List.length_pos_iff.mpr hne)
  have hsum : 2 * n - 1 = ∑ k ∈ range (m + 1), a k * 10 ^ k := by
    rw [hlen, ← ofDigits_eq_sum_getD 10 digits]
    exact (Nat.ofDigits_digits 10 (2 * n - 1)).symm
  have hlt : ∀ k ≤ m, a k < 10 := by
    intro k hk
    have hk_lt : k < digits.length := by omega
    have hget : a k = digits[k] := by
      simp only [a, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk_lt, Option.getD_some]
    rw [hget]
    exact Nat.digits_lt_base (by norm_num) (List.getElem_mem hk_lt)
  have ham : a m ≠ 0 := by
    have hm_lt : m < digits.length := by omega
    have hget : a m = digits.getLast hne := by
      rw [List.getLast_eq_getElem]
      simp only [a, m, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm_lt,
        Option.getD_some]
    rw [hget]
    exact Nat.getLast_digit_ne_zero 10 hN_ne
  have ha0 : Odd (a 0) := by
    have hN_odd : Odd (2 * n - 1) := ⟨n - 1, by omega⟩
    rw [hsum] at hN_odd
    exact odd_sum_digits_iff.mp hN_odd
  exact oddSigmaProd_closed_formula_of_sum hsum hlt ham ha0

/-- Evaluation of the source example `oddSigmaProd 4637 = 1894354` via the closed formula. -/
theorem oddSigmaProd_4637 : oddSigmaProd 4637 = 1894354 := by
  have hform := oddSigmaProd_closed_formula (n := 4637) (by norm_num)
  have hdig : Nat.digits 10 (2 * 4637 - 1) = [3, 7, 2, 9] := by decide
  dsimp only at hform
  rw [hdig] at hform
  have hlen : ([3, 7, 2, 9] : List ℕ).length - 1 = 3 := rfl
  rw [hlen] at hform
  have hsum3 : ∀ f : ℕ → ℝ, ∑ k ∈ Icc 1 3, f k = f 1 + f 2 + f 3 := fun f ↦ by
    rw [show Icc 1 3 = insert 3 (insert 2 {1}) by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    ring
  have hprod3 : ∀ f : ℕ → ℝ, ∏ k ∈ Icc 1 3, f k = f 1 * f 2 * f 3 := fun f ↦ by
    rw [show Icc 1 3 = insert 3 (insert 2 {1}) by decide,
      Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    ring
  have hIoc1 : ∀ f : ℕ → ℝ, ∏ j ∈ Ioc 1 3, f j = f 2 * f 3 := fun f ↦ by
    rw [show Ioc 1 3 = insert 2 {3} by decide,
      Finset.prod_insert (by decide), Finset.prod_singleton]
  have hIoc2 : ∀ f : ℕ → ℝ, ∏ j ∈ Ioc 2 3, f j = f 3 := fun f ↦ by
    rw [show Ioc 2 3 = {3} by decide, Finset.prod_singleton]
  have ha0 : ([3, 7, 2, 9] : List ℕ).getD 0 0 = 3 := rfl
  have ha1 : ([3, 7, 2, 9] : List ℕ).getD 1 0 = 7 := rfl
  have ha2 : ([3, 7, 2, 9] : List ℕ).getD 2 0 = 2 := rfl
  have ha3 : ([3, 7, 2, 9] : List ℕ).getD 3 0 = 9 := rfl
  rw [hsum3, hprod3, hIoc1, hIoc2, Ioc_self, Finset.prod_empty, ha0, ha1, ha2, ha3] at hform
  norm_num at hform
  exact_mod_cast hform

end Papers.arxiv_2203_07227

end
