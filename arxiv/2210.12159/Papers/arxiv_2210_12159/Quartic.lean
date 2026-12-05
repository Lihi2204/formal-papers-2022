module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kunle Adegoke, Robert Frontczak, Taras Goy,
   "New binomial Fibonacci sums", arXiv:2210.12159 (arXiv:2210.12159v1),
   https://arxiv.org/abs/2210.12159. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2210_12159.Cubic
public import Papers.arxiv_2210_12159.PartThreeParity

/-!
# Quartic Binomial Summation Identities

This module formalizes Section 8 (Quartic binomial summation identities, lines 942–1033) of Kunle
Adegoke, Robert Frontczak, and Taras Goy, *New binomial Fibonacci sums* (`arXiv:2210.12159v1`),
under standard Lean axioms.

Combining the quadratic Fibonacci–Lucas product and Vajda addition–subtraction identities from
`PaperLib.Data.Int.LucasBinet` with the cubic product formulas from
`Papers.arxiv_2210_12159.Cubic`, we first prove all five quartic linearization identities over
`ℤ` for arbitrary integer shifts `p, q, r, s : ℤ`. Multiplying by `2 * (2 * n).choose (2 * k)` and
summing over `k ∈ Finset.Icc 0 n` for `0 < n` via the step-`4` binomial sums from
`Papers.arxiv_2210_12159.PartOne`, the alternating step-`2` cosine sums from
`Papers.arxiv_2210_12159.PartThreeParity`, and the even-index scalar binomial sum from
`Papers.arxiv_2210_12159.Preliminaries` yields all five quartic binomial summation identities
over `ℝ`.

## Main declarations

* `Papers.arxiv_2210_12159.twenty_five_mul_fib_quartic`,
  `Papers.arxiv_2210_12159.five_mul_lucas_mul_fib_cubic`,
  `Papers.arxiv_2210_12159.five_mul_lucas_sq_mul_fib_sq`,
  `Papers.arxiv_2210_12159.lucas_cubic_mul_fib`,
  `Papers.arxiv_2210_12159.lucas_quartic`: quartic Fibonacci–Lucas product linearization
  identities over `ℤ`.
* `Papers.arxiv_2210_12159.fifty_mul_sum_two_mul_choose_two_mul_fib_quartic`,
  `Papers.arxiv_2210_12159.ten_mul_sum_two_mul_choose_two_mul_lucas_mul_fib_cubic`,
  `Papers.arxiv_2210_12159.ten_mul_sum_two_mul_choose_two_mul_lucas_sq_mul_fib_sq`,
  `Papers.arxiv_2210_12159.two_mul_sum_two_mul_choose_two_mul_lucas_cubic_mul_fib`,
  `Papers.arxiv_2210_12159.two_mul_sum_two_mul_choose_two_mul_lucas_quartic`: quartic
  even-binomial Fibonacci and Lucas summation identities over `ℝ` for `0 < n`.

## Source correspondence

From `main.tex` (`arXiv:2210.12159v1`), lines 942–1033:
* **Section 8, Lemma 14** (`\label{eq.dh8k87a}`–`\label{eq.cfrtedwr}`, lines 946–980):
  `twenty_five_mul_fib_quartic`, `five_mul_lucas_mul_fib_cubic`,
  `five_mul_lucas_sq_mul_fib_sq`, `lucas_cubic_mul_fib`, `lucas_quartic`.
* **Section 8, Theorem 32** (`\label{eq.wqn2nu3}`, lines 981–1033):
  `fifty_mul_sum_two_mul_choose_two_mul_fib_quartic`,
  `ten_mul_sum_two_mul_choose_two_mul_lucas_mul_fib_cubic`,
  `ten_mul_sum_two_mul_choose_two_mul_lucas_sq_mul_fib_sq`,
  `two_mul_sum_two_mul_choose_two_mul_lucas_cubic_mul_fib`,
  `two_mul_sum_two_mul_choose_two_mul_lucas_quartic`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_12159

open Real
open scoped goldenRatio

/-! ### Sign-parity helper lemmas -/

private lemma negOnePow_add_two_mul_int (a b : ℤ) :
    ((a + 2 * b).negOnePow : ℤ) = (a.negOnePow : ℤ) := by
  rw [Int.negOnePow_add, Int.negOnePow_even _ ⟨b, two_mul b⟩]
  simp

private lemma negOnePow_two_mul_add_int (k a : ℤ) :
    ((2 * k + a).negOnePow : ℤ) = (a.negOnePow : ℤ) := by
  rw [show 2 * k + a = a + 2 * k by ring]
  exact negOnePow_add_two_mul_int a k

private lemma negOnePow_add_mul_add_cancel (k a b : ℤ) :
    ((k + a).negOnePow : ℤ) * ((k + b).negOnePow : ℤ) = ((a + b).negOnePow : ℤ) := by
  rw [← Units.val_mul, ← Int.negOnePow_add,
    show (k + a) + (k + b) = (a + b) + 2 * k by ring]
  exact negOnePow_add_two_mul_int (a + b) k

private lemma negOnePow_mul_sub_cancel (k r s : ℤ) :
    ((k + s).negOnePow : ℤ) * ((r - s).negOnePow : ℤ) = ((r + k).negOnePow : ℤ) := by
  rw [← Units.val_mul, ← Int.negOnePow_add, show (k + s) + (r - s) = r + k by ring]

/-! ### Quartic Fibonacci–Lucas product linearization identities over `ℤ` -/

/-- Quartic Fibonacci product linearization identity over `ℤ`: for all integers `k`, `p`, `q`, `r`,
and `s`, `25 * F_{k+p} * F_{k+q} * F_{k+r} * F_{k+s}` expands as a signed linear combination of
Lucas numbers at shifted indices `4k + p + q + r + s`, `2k + p + q + r - s`,
`2k + p + q - r + s`, `2k + r + s`, `p + q - r - s`, and `r - s`. -/
theorem twenty_five_mul_fib_quartic (k p q r s : ℤ) :
    25 * Int.fib (k + p) * Int.fib (k + q) * Int.fib (k + r) * Int.fib (k + s) =
      Int.lucas (4 * k + p + q + r + s) -
        ((s + k).negOnePow : ℤ) * Int.lucas (2 * k + p + q + r - s) -
        ((r + k).negOnePow : ℤ) * Int.lucas (2 * k + p + q - r + s) -
        ((q + k).negOnePow : ℤ) * Int.lucas (p - q) * Int.lucas (2 * k + r + s) +
        ((r + s).negOnePow : ℤ) * Int.lucas (p + q - r - s) +
        ((q + s).negOnePow : ℤ) * Int.lucas (p - q) * Int.lucas (r - s) := by
  have hcub := five_mul_fib_add_mul_fib_add_mul_fib_add k r p q
  rw [show 3 * k + r + p + q = k + (2 * k + p + q + r) by ring,
    show k + p + q - r = k + (p + q - r) by ring] at hcub
  have hq1 := Int.five_mul_fib_add_mul_fib_add k (2 * k + p + q + r) s
  rw [show 2 * k + (2 * k + p + q + r) + s = 4 * k + p + q + r + s by ring] at hq1
  have hq2 := Int.five_mul_fib_add_mul_fib_add k (p + q - r) s
  rw [show 2 * k + (p + q - r) + s = 2 * k + p + q - r + s by ring] at hq2
  have hq3 := Int.five_mul_fib_add_mul_fib_add k r s
  have hlin :
      25 * Int.fib (k + p) * Int.fib (k + q) * Int.fib (k + r) * Int.fib (k + s) =
        Int.lucas (4 * k + p + q + r + s) -
          ((k + s).negOnePow : ℤ) * Int.lucas (2 * k + p + q + r - s) -
          ((k + r).negOnePow : ℤ) * Int.lucas (2 * k + p + q - r + s) -
          ((k + q).negOnePow : ℤ) * Int.lucas (p - q) * Int.lucas (2 * k + r + s) +
          (((k + r).negOnePow : ℤ) * ((k + s).negOnePow : ℤ)) * Int.lucas (p + q - r - s) +
          (((k + q).negOnePow : ℤ) * ((k + s).negOnePow : ℤ)) *
            Int.lucas (p - q) * Int.lucas (r - s) := by
    linear_combination 5 * Int.fib (k + s) * hcub + hq1 - ((k + r).negOnePow : ℤ) * hq2 -
      ((k + q).negOnePow : ℤ) * Int.lucas (p - q) * hq3
  rw [hlin, negOnePow_add_mul_add_cancel k r s, negOnePow_add_mul_add_cancel k q s,
    add_comm k s, add_comm k r, add_comm k q]

/-- Quartic product linearization identity over `ℤ` for one Lucas factor and three Fibonacci
factors: for all integers `k`, `p`, `q`, `r`, and `s`,
`5 * L_{k+p} * F_{k+q} * F_{k+r} * F_{k+s}` expands as a signed linear combination of Fibonacci
and Lucas terms at shifted indices. -/
theorem five_mul_lucas_mul_fib_cubic (k p q r s : ℤ) :
    5 * Int.lucas (k + p) * Int.fib (k + q) * Int.fib (k + r) * Int.fib (k + s) =
      Int.fib (4 * k + p + q + r + s) -
        ((s + k).negOnePow : ℤ) * Int.fib (2 * k + p + q + r - s) -
        ((r + k).negOnePow : ℤ) * Int.fib (2 * k + p + q - r + s) -
        ((q + k).negOnePow : ℤ) * Int.fib (p - q) * Int.lucas (2 * k + r + s) +
        ((r + s).negOnePow : ℤ) * Int.fib (p + q - r - s) +
        ((q + s).negOnePow : ℤ) * Int.fib (p - q) * Int.lucas (r - s) := by
  have h1 := Int.lucas_add_mul_fib_add k p q
  have h2 := Int.five_mul_fib_add_mul_fib_add k r s
  have hv1 := (Int.fib_add_add_negOnePow_mul_fib_sub (2 * k + p + q) (2 * k + r + s)).symm
  rw [show (2 * k + p + q) + (2 * k + r + s) = 4 * k + p + q + r + s by ring,
    show (2 * k + p + q) - (2 * k + r + s) = p + q - r - s by ring,
    show (((2 * k + r + s).negOnePow : ℤ)) = ((r + s).negOnePow : ℤ) by
      rw [show 2 * k + r + s = 2 * k + (r + s) by ring]
      exact negOnePow_two_mul_add_int k (r + s)] at hv1
  have hv2 := (Int.fib_add_add_negOnePow_mul_fib_sub (2 * k + p + q) (r - s)).symm
  rw [show (2 * k + p + q) + (r - s) = 2 * k + p + q + r - s by ring,
    show (2 * k + p + q) - (r - s) = 2 * k + p + q - r + s by ring] at hv2
  have hmul :
      5 * Int.lucas (k + p) * Int.fib (k + q) * Int.fib (k + r) * Int.fib (k + s) =
        (Int.lucas (k + p) * Int.fib (k + q)) * (5 * Int.fib (k + r) * Int.fib (k + s)) := by
    ring
  rw [hmul, h1, h2]
  have hlin :
      (Int.fib (2 * k + p + q) - ((k + q).negOnePow : ℤ) * Int.fib (p - q)) *
          (Int.lucas (2 * k + r + s) - ((k + s).negOnePow : ℤ) * Int.lucas (r - s)) =
        Int.fib (4 * k + p + q + r + s) -
          ((k + s).negOnePow : ℤ) * Int.fib (2 * k + p + q + r - s) -
          (((k + s).negOnePow : ℤ) * ((r - s).negOnePow : ℤ)) *
            Int.fib (2 * k + p + q - r + s) -
          ((k + q).negOnePow : ℤ) * Int.fib (p - q) * Int.lucas (2 * k + r + s) +
          ((r + s).negOnePow : ℤ) * Int.fib (p + q - r - s) +
          (((k + q).negOnePow : ℤ) * ((k + s).negOnePow : ℤ)) *
            Int.fib (p - q) * Int.lucas (r - s) := by
    linear_combination hv1 - ((k + s).negOnePow : ℤ) * hv2
  rw [hlin, negOnePow_mul_sub_cancel k r s, negOnePow_add_mul_add_cancel k q s,
    add_comm k s, add_comm k q]

/-- Quartic product linearization identity over `ℤ` for two Lucas factors and two Fibonacci
factors: for all integers `k`, `p`, `q`, `r`, and `s`,
`5 * L_{k+p} * L_{k+q} * F_{k+r} * F_{k+s}` expands as a signed linear combination of Lucas numbers
at shifted indices. -/
theorem five_mul_lucas_sq_mul_fib_sq (k p q r s : ℤ) :
    5 * Int.lucas (k + p) * Int.lucas (k + q) * Int.fib (k + r) * Int.fib (k + s) =
      Int.lucas (4 * k + p + q + r + s) -
        ((s + k).negOnePow : ℤ) * Int.lucas (2 * k + p + q + r - s) -
        ((r + k).negOnePow : ℤ) * Int.lucas (2 * k + p + q - r + s) +
        ((q + k).negOnePow : ℤ) * Int.lucas (p - q) * Int.lucas (2 * k + r + s) +
        ((r + s).negOnePow : ℤ) * Int.lucas (p + q - r - s) -
        ((q + s).negOnePow : ℤ) * Int.lucas (p - q) * Int.lucas (r - s) := by
  have h1 := Int.lucas_add_mul_lucas_add k p q
  have h2 := Int.five_mul_fib_add_mul_fib_add k r s
  have hv1 := (Int.lucas_add_add_negOnePow_mul_lucas_sub (2 * k + p + q) (2 * k + r + s)).symm
  rw [show (2 * k + p + q) + (2 * k + r + s) = 4 * k + p + q + r + s by ring,
    show (2 * k + p + q) - (2 * k + r + s) = p + q - r - s by ring,
    show (((2 * k + r + s).negOnePow : ℤ)) = ((r + s).negOnePow : ℤ) by
      rw [show 2 * k + r + s = 2 * k + (r + s) by ring]
      exact negOnePow_two_mul_add_int k (r + s)] at hv1
  have hv2 := (Int.lucas_add_add_negOnePow_mul_lucas_sub (2 * k + p + q) (r - s)).symm
  rw [show (2 * k + p + q) + (r - s) = 2 * k + p + q + r - s by ring,
    show (2 * k + p + q) - (r - s) = 2 * k + p + q - r + s by ring] at hv2
  have hmul :
      5 * Int.lucas (k + p) * Int.lucas (k + q) * Int.fib (k + r) * Int.fib (k + s) =
        (Int.lucas (k + p) * Int.lucas (k + q)) * (5 * Int.fib (k + r) * Int.fib (k + s)) := by
    ring
  rw [hmul, h1, h2]
  have hlin :
      (Int.lucas (2 * k + p + q) + ((k + q).negOnePow : ℤ) * Int.lucas (p - q)) *
          (Int.lucas (2 * k + r + s) - ((k + s).negOnePow : ℤ) * Int.lucas (r - s)) =
        Int.lucas (4 * k + p + q + r + s) -
          ((k + s).negOnePow : ℤ) * Int.lucas (2 * k + p + q + r - s) -
          (((k + s).negOnePow : ℤ) * ((r - s).negOnePow : ℤ)) *
            Int.lucas (2 * k + p + q - r + s) +
          ((k + q).negOnePow : ℤ) * Int.lucas (p - q) * Int.lucas (2 * k + r + s) +
          ((r + s).negOnePow : ℤ) * Int.lucas (p + q - r - s) -
          (((k + q).negOnePow : ℤ) * ((k + s).negOnePow : ℤ)) *
            Int.lucas (p - q) * Int.lucas (r - s) := by
    linear_combination hv1 - ((k + s).negOnePow : ℤ) * hv2
  rw [hlin, negOnePow_mul_sub_cancel k r s, negOnePow_add_mul_add_cancel k q s,
    add_comm k s, add_comm k q]

/-- Quartic product linearization identity over `ℤ` for three Lucas factors and one Fibonacci
factor: for all integers `k`, `p`, `q`, `r`, and `s`,
`L_{k+p} * L_{k+q} * L_{k+r} * F_{k+s}` expands as a signed linear combination of Fibonacci and
Lucas terms at shifted indices. -/
theorem lucas_cubic_mul_fib (k p q r s : ℤ) :
    Int.lucas (k + p) * Int.lucas (k + q) * Int.lucas (k + r) * Int.fib (k + s) =
      Int.fib (4 * k + p + q + r + s) -
        ((s + k).negOnePow : ℤ) * Int.fib (2 * k + p + q + r - s) +
        ((r + k).negOnePow : ℤ) * Int.fib (2 * k + p + q - r + s) +
        ((q + k).negOnePow : ℤ) * Int.lucas (p - q) * Int.fib (2 * k + r + s) -
        ((r + s).negOnePow : ℤ) * Int.fib (p + q - r - s) -
        ((q + s).negOnePow : ℤ) * Int.lucas (p - q) * Int.fib (r - s) := by
  have hcub := lucas_add_mul_lucas_add_mul_lucas_add k r p q
  rw [show 3 * k + r + p + q = k + (2 * k + p + q + r) by ring,
    show k + p + q - r = k + (p + q - r) by ring] at hcub
  have hq1 := Int.lucas_add_mul_fib_add k (2 * k + p + q + r) s
  rw [show 2 * k + (2 * k + p + q + r) + s = 4 * k + p + q + r + s by ring] at hq1
  have hq2 := Int.lucas_add_mul_fib_add k (p + q - r) s
  rw [show 2 * k + (p + q - r) + s = 2 * k + p + q - r + s by ring] at hq2
  have hq3 := Int.lucas_add_mul_fib_add k r s
  have hlin :
      Int.lucas (k + p) * Int.lucas (k + q) * Int.lucas (k + r) * Int.fib (k + s) =
        Int.fib (4 * k + p + q + r + s) -
          ((k + s).negOnePow : ℤ) * Int.fib (2 * k + p + q + r - s) +
          ((k + r).negOnePow : ℤ) * Int.fib (2 * k + p + q - r + s) +
          ((k + q).negOnePow : ℤ) * Int.lucas (p - q) * Int.fib (2 * k + r + s) -
          (((k + r).negOnePow : ℤ) * ((k + s).negOnePow : ℤ)) * Int.fib (p + q - r - s) -
          (((k + q).negOnePow : ℤ) * ((k + s).negOnePow : ℤ)) *
            Int.lucas (p - q) * Int.fib (r - s) := by
    linear_combination Int.fib (k + s) * hcub + hq1 + ((k + r).negOnePow : ℤ) * hq2 +
      ((k + q).negOnePow : ℤ) * Int.lucas (p - q) * hq3
  rw [hlin, negOnePow_add_mul_add_cancel k r s, negOnePow_add_mul_add_cancel k q s,
    add_comm k s, add_comm k r, add_comm k q]

/-- Quartic Lucas product linearization identity over `ℤ`: for all integers `k`, `p`, `q`, `r`,
and `s`, `L_{k+p} * L_{k+q} * L_{k+r} * L_{k+s}` expands as a linear combination of Lucas numbers
at shifted indices. -/
theorem lucas_quartic (k p q r s : ℤ) :
    Int.lucas (k + p) * Int.lucas (k + q) * Int.lucas (k + r) * Int.lucas (k + s) =
      Int.lucas (4 * k + p + q + r + s) +
        ((s + k).negOnePow : ℤ) * Int.lucas (2 * k + p + q + r - s) +
        ((r + k).negOnePow : ℤ) * Int.lucas (2 * k + p + q - r + s) +
        ((q + k).negOnePow : ℤ) * Int.lucas (p - q) * Int.lucas (2 * k + r + s) +
        ((r + s).negOnePow : ℤ) * Int.lucas (p + q - r - s) +
        ((q + s).negOnePow : ℤ) * Int.lucas (p - q) * Int.lucas (r - s) := by
  have hcub := lucas_add_mul_lucas_add_mul_lucas_add k r p q
  rw [show 3 * k + r + p + q = k + (2 * k + p + q + r) by ring,
    show k + p + q - r = k + (p + q - r) by ring] at hcub
  have hq1 := Int.lucas_add_mul_lucas_add k (2 * k + p + q + r) s
  rw [show 2 * k + (2 * k + p + q + r) + s = 4 * k + p + q + r + s by ring] at hq1
  have hq2 := Int.lucas_add_mul_lucas_add k (p + q - r) s
  rw [show 2 * k + (p + q - r) + s = 2 * k + p + q - r + s by ring] at hq2
  have hq3 := Int.lucas_add_mul_lucas_add k r s
  have hlin :
      Int.lucas (k + p) * Int.lucas (k + q) * Int.lucas (k + r) * Int.lucas (k + s) =
        Int.lucas (4 * k + p + q + r + s) +
          ((k + s).negOnePow : ℤ) * Int.lucas (2 * k + p + q + r - s) +
          ((k + r).negOnePow : ℤ) * Int.lucas (2 * k + p + q - r + s) +
          ((k + q).negOnePow : ℤ) * Int.lucas (p - q) * Int.lucas (2 * k + r + s) +
          (((k + r).negOnePow : ℤ) * ((k + s).negOnePow : ℤ)) * Int.lucas (p + q - r - s) +
          (((k + q).negOnePow : ℤ) * ((k + s).negOnePow : ℤ)) *
            Int.lucas (p - q) * Int.lucas (r - s) := by
    linear_combination Int.lucas (k + s) * hcub + hq1 + ((k + r).negOnePow : ℤ) * hq2 +
      ((k + q).negOnePow : ℤ) * Int.lucas (p - q) * hq3
  rw [hlin, negOnePow_add_mul_add_cancel k r s, negOnePow_add_mul_add_cancel k q s,
    add_comm k s, add_comm k r, add_comm k q]

/-! ### Specialization helpers for quartic binomial summation over `ℝ` -/

private lemma coe_negOnePow_add_natCast (a : ℤ) (k : ℕ) :
    (((a + (k : ℤ)).negOnePow : ℤ) : ℝ) = (-1 : ℝ) ^ a * (-1 : ℝ) ^ k := by
  rw [Int.coe_negOnePow_zpow, zpow_add₀ (by norm_num), zpow_natCast]

private lemma coe_negOnePow_add_int (a b : ℤ) :
    (((a + b).negOnePow : ℤ) : ℝ) = (-1 : ℝ) ^ a * (-1 : ℝ) ^ b := by
  rw [Int.coe_negOnePow_zpow, zpow_add₀ (by norm_num)]

private lemma two_mul_sum_even_choose_four_mul_intLucas (n : ℕ) (t : ℤ) :
    2 * ∑ k ∈ Finset.Icc 0 n,
        ((2 * n).choose (2 * k) : ℝ) * (Int.lucas (4 * (k : ℤ) + t) : ℝ) =
      ((5 : ℝ) ^ n + 1) * (Int.lucas (2 * (n : ℤ) + t) : ℝ) := by
  have h := congrArg (Int.cast (R := ℝ))
    (two_mul_sum_two_mul_choose_two_mul_four_mul_intLucas n t 1)
  simp only [one_mul, Int.lucas_one, one_pow, mul_one, show Int.fib 1 = 1 from rfl] at h
  push_cast at h
  linear_combination h

private lemma two_mul_sum_even_choose_four_mul_intFib (n : ℕ) (t : ℤ) :
    2 * ∑ k ∈ Finset.Icc 0 n,
        ((2 * n).choose (2 * k) : ℝ) * (Int.fib (4 * (k : ℤ) + t) : ℝ) =
      ((5 : ℝ) ^ n + 1) * (Int.fib (2 * (n : ℤ) + t) : ℝ) := by
  have h := congrArg (Int.cast (R := ℝ))
    (two_mul_sum_two_mul_choose_two_mul_four_mul_intFib n t 1)
  simp only [one_mul, Int.lucas_one, one_pow, mul_one, show Int.fib 1 = 1 from rfl] at h
  push_cast at h
  linear_combination h

private lemma sqrt_five_pow_eq_rpow_div_two (n : ℕ) :
    √((5 : ℝ) ^ n) = (5 : ℝ) ^ ((n : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
    show (n : ℝ) * (1 / 2) = (n : ℝ) / 2 by ring]

private lemma sum_alt_even_choose_two_mul_intLucas (n : ℕ) (t : ℤ) :
    ∑ k ∈ Finset.Icc 0 n,
        (-1 : ℝ) ^ k * ((2 * n).choose (2 * k) : ℝ) * (Int.lucas (2 * (k : ℤ) + t) : ℝ) =
      (5 : ℝ) ^ ((n : ℝ) / 2) * (Int.lucas ((n : ℤ) + t) : ℝ) *
        cos (2 * (n : ℝ) * arctan φ) := by
  have h := sum_alt_choose_even_intLucas n 1 1 t
  simp only [one_mul, mul_one, odd_one, ↓reduceIte, zpow_one,
    show Int.fib 1 = 1 from rfl, Int.cast_one, one_pow, sqrt_five_pow_eq_rpow_div_two] at h
  exact h

private lemma sum_alt_even_choose_two_mul_intFib (n : ℕ) (t : ℤ) :
    ∑ k ∈ Finset.Icc 0 n,
        (-1 : ℝ) ^ k * ((2 * n).choose (2 * k) : ℝ) * (Int.fib (2 * (k : ℤ) + t) : ℝ) =
      (5 : ℝ) ^ ((n : ℝ) / 2) * (Int.fib ((n : ℤ) + t) : ℝ) *
        cos (2 * (n : ℝ) * arctan φ) := by
  have h := sum_alt_choose_even_intFib n 1 1 t
  simp only [one_mul, mul_one, odd_one, ↓reduceIte, zpow_one,
    show Int.fib 1 = 1 from rfl, Int.cast_one, one_pow, sqrt_five_pow_eq_rpow_div_two] at h
  exact h

private lemma two_mul_sum_even_choose_eq_four_pow {n : ℕ} (hn : 0 < n) :
    2 * ∑ k ∈ Finset.Icc 0 n, ((2 * n).choose (2 * k) : ℝ) = (4 : ℝ) ^ n := by
  have h := two_mul_sum_choose_two_mul_eq_add_pow_add_sub_pow (2 * n) (1 : ℝ) (1 : ℝ)
  have h2n : 2 * n ≠ 0 := by omega
  simp only [Nat.mul_div_right _ two_pos, one_pow, mul_one, sub_self, zero_pow h2n, add_zero,
    show (1 + 1 : ℝ) ^ (2 * n) = (4 : ℝ) ^ n by rw [pow_mul]; norm_num] at h
  exact h

private lemma cast_quartic_rhs (k : ℕ) (q r s a₁ a₂ a₃ b₄ a₄ c₅ c₆ e₂ e₃ e₄ e₅ e₆ : ℤ) :
    ((a₁ + e₂ * ((s + (k : ℤ)).negOnePow : ℤ) * a₂ +
        e₃ * ((r + (k : ℤ)).negOnePow : ℤ) * a₃ +
        e₄ * ((q + (k : ℤ)).negOnePow : ℤ) * b₄ * a₄ +
        e₅ * ((r + s).negOnePow : ℤ) * c₅ +
        e₆ * ((q + s).negOnePow : ℤ) * c₆ : ℤ) : ℝ) =
      (a₁ : ℝ) +
        ((e₂ : ℝ) * (-1 : ℝ) ^ s) * (-1 : ℝ) ^ k * (a₂ : ℝ) +
        ((e₃ : ℝ) * (-1 : ℝ) ^ r) * (-1 : ℝ) ^ k * (a₃ : ℝ) +
        ((e₄ : ℝ) * (-1 : ℝ) ^ q * (b₄ : ℝ)) * (-1 : ℝ) ^ k * (a₄ : ℝ) +
        ((e₅ : ℝ) * (-1 : ℝ) ^ r * (-1 : ℝ) ^ s * (c₅ : ℝ)) +
        ((e₆ : ℝ) * (-1 : ℝ) ^ q * (-1 : ℝ) ^ s * (c₆ : ℝ)) := by
  push_cast
  rw [coe_negOnePow_add_natCast s k, coe_negOnePow_add_natCast r k,
    coe_negOnePow_add_natCast q k, coe_negOnePow_add_int r s, coe_negOnePow_add_int q s]
  ring

private lemma two_mul_sum_even_choose_six_terms (n : ℕ) (c₂ c₃ c₄ c₅ c₆ : ℝ)
    (f₁ f₂ f₃ f₄ : ℕ → ℝ) :
    2 * ∑ k ∈ Finset.Icc 0 n,
        ((2 * n).choose (2 * k) : ℝ) *
          (f₁ k + c₂ * (-1 : ℝ) ^ k * f₂ k + c₃ * (-1 : ℝ) ^ k * f₃ k +
            c₄ * (-1 : ℝ) ^ k * f₄ k + c₅ + c₆) =
      (2 * ∑ k ∈ Finset.Icc 0 n, ((2 * n).choose (2 * k) : ℝ) * f₁ k) +
        2 * c₂ * (∑ k ∈ Finset.Icc 0 n, (-1 : ℝ) ^ k * ((2 * n).choose (2 * k) : ℝ) * f₂ k) +
        2 * c₃ * (∑ k ∈ Finset.Icc 0 n, (-1 : ℝ) ^ k * ((2 * n).choose (2 * k) : ℝ) * f₃ k) +
        2 * c₄ * (∑ k ∈ Finset.Icc 0 n, (-1 : ℝ) ^ k * ((2 * n).choose (2 * k) : ℝ) * f₄ k) +
        (c₅ + c₆) * (2 * ∑ k ∈ Finset.Icc 0 n, ((2 * n).choose (2 * k) : ℝ)) := by
  have hterm (k : ℕ) :
      ((2 * n).choose (2 * k) : ℝ) *
          (f₁ k + c₂ * (-1 : ℝ) ^ k * f₂ k + c₃ * (-1 : ℝ) ^ k * f₃ k +
            c₄ * (-1 : ℝ) ^ k * f₄ k + c₅ + c₆) =
        ((2 * n).choose (2 * k) : ℝ) * f₁ k +
          c₂ * ((-1 : ℝ) ^ k * ((2 * n).choose (2 * k) : ℝ) * f₂ k) +
          c₃ * ((-1 : ℝ) ^ k * ((2 * n).choose (2 * k) : ℝ) * f₃ k) +
          c₄ * ((-1 : ℝ) ^ k * ((2 * n).choose (2 * k) : ℝ) * f₄ k) +
          (c₅ + c₆) * ((2 * n).choose (2 * k) : ℝ) := by ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

private lemma two_mul_sum_even_choose_lucas_quartic_rhs {n : ℕ} (hn : 0 < n)
    (p q r s e₂ e₃ e₄ e₅ e₆ : ℤ) :
    2 * ∑ k ∈ Finset.Icc 0 n,
        ((2 * n).choose (2 * k) : ℝ) *
          ((Int.lucas (4 * (k : ℤ) + p + q + r + s) +
              e₂ * ((s + (k : ℤ)).negOnePow : ℤ) * Int.lucas (2 * (k : ℤ) + p + q + r - s) +
              e₃ * ((r + (k : ℤ)).negOnePow : ℤ) * Int.lucas (2 * (k : ℤ) + p + q - r + s) +
              e₄ * ((q + (k : ℤ)).negOnePow : ℤ) * Int.lucas (p - q) *
                Int.lucas (2 * (k : ℤ) + r + s) +
              e₅ * ((r + s).negOnePow : ℤ) * Int.lucas (p + q - r - s) +
              e₆ * ((q + s).negOnePow : ℤ) *
                (Int.lucas (p - q) * Int.lucas (r - s)) : ℤ) : ℝ) =
      ((5 : ℝ) ^ n + 1) * (Int.lucas (2 * (n : ℤ) + p + q + r + s) : ℝ) +
        (e₂ : ℝ) * (-1 : ℝ) ^ s * 2 * (5 : ℝ) ^ ((n : ℝ) / 2) *
          (Int.lucas ((n : ℤ) + p + q + r - s) : ℝ) * cos (2 * (n : ℝ) * arctan φ) +
        2 * (5 : ℝ) ^ ((n : ℝ) / 2) * cos (2 * (n : ℝ) * arctan φ) *
          ((e₃ : ℝ) * (-1 : ℝ) ^ r * (Int.lucas ((n : ℤ) + p + q - r + s) : ℝ) +
            (e₄ : ℝ) * (-1 : ℝ) ^ q * (Int.lucas (p - q) : ℝ) *
              (Int.lucas ((n : ℤ) + r + s) : ℝ)) +
        (-1 : ℝ) ^ s * (4 : ℝ) ^ n *
          ((e₅ : ℝ) * (-1 : ℝ) ^ r * (Int.lucas (p + q - r - s) : ℝ) +
            (e₆ : ℝ) * (-1 : ℝ) ^ q * (Int.lucas (p - q) : ℝ) * (Int.lucas (r - s) : ℝ)) := by
  have hcast (k : ℕ) := cast_quartic_rhs k q r s
    (Int.lucas (4 * (k : ℤ) + (p + q + r + s)))
    (Int.lucas (2 * (k : ℤ) + (p + q + r - s)))
    (Int.lucas (2 * (k : ℤ) + (p + q - r + s)))
    (Int.lucas (p - q)) (Int.lucas (2 * (k : ℤ) + (r + s)))
    (Int.lucas (p + q - r - s)) (Int.lucas (p - q) * Int.lucas (r - s))
    e₂ e₃ e₄ e₅ e₆
  have hstep (k : ℕ) :
      ((2 * n).choose (2 * k) : ℝ) *
          ((Int.lucas (4 * (k : ℤ) + p + q + r + s) +
              e₂ * ((s + (k : ℤ)).negOnePow : ℤ) * Int.lucas (2 * (k : ℤ) + p + q + r - s) +
              e₃ * ((r + (k : ℤ)).negOnePow : ℤ) * Int.lucas (2 * (k : ℤ) + p + q - r + s) +
              e₄ * ((q + (k : ℤ)).negOnePow : ℤ) * Int.lucas (p - q) *
                Int.lucas (2 * (k : ℤ) + r + s) +
              e₅ * ((r + s).negOnePow : ℤ) * Int.lucas (p + q - r - s) +
              e₆ * ((q + s).negOnePow : ℤ) *
                (Int.lucas (p - q) * Int.lucas (r - s)) : ℤ) : ℝ) =
        ((2 * n).choose (2 * k) : ℝ) *
          ((Int.lucas (4 * (k : ℤ) + (p + q + r + s)) : ℝ) +
            ((e₂ : ℝ) * (-1 : ℝ) ^ s) * (-1 : ℝ) ^ k *
              (Int.lucas (2 * (k : ℤ) + (p + q + r - s)) : ℝ) +
            ((e₃ : ℝ) * (-1 : ℝ) ^ r) * (-1 : ℝ) ^ k *
              (Int.lucas (2 * (k : ℤ) + (p + q - r + s)) : ℝ) +
            ((e₄ : ℝ) * (-1 : ℝ) ^ q * (Int.lucas (p - q) : ℝ)) * (-1 : ℝ) ^ k *
              (Int.lucas (2 * (k : ℤ) + (r + s)) : ℝ) +
            ((e₅ : ℝ) * (-1 : ℝ) ^ r * (-1 : ℝ) ^ s * (Int.lucas (p + q - r - s) : ℝ)) +
            ((e₆ : ℝ) * (-1 : ℝ) ^ q * (-1 : ℝ) ^ s *
              ((Int.lucas (p - q) * Int.lucas (r - s) : ℤ) : ℝ))) := by
    rw [show 4 * (k : ℤ) + p + q + r + s = 4 * (k : ℤ) + (p + q + r + s) by ring,
      show 2 * (k : ℤ) + p + q + r - s = 2 * (k : ℤ) + (p + q + r - s) by ring,
      show 2 * (k : ℤ) + p + q - r + s = 2 * (k : ℤ) + (p + q - r + s) by ring,
      show 2 * (k : ℤ) + r + s = 2 * (k : ℤ) + (r + s) by ring, hcast k]
  simp_rw [hstep]
  rw [two_mul_sum_even_choose_six_terms, two_mul_sum_even_choose_four_mul_intLucas,
    sum_alt_even_choose_two_mul_intLucas, sum_alt_even_choose_two_mul_intLucas,
    sum_alt_even_choose_two_mul_intLucas, two_mul_sum_even_choose_eq_four_pow hn,
    show 2 * (n : ℤ) + (p + q + r + s) = 2 * (n : ℤ) + p + q + r + s by ring,
    show (n : ℤ) + (p + q + r - s) = (n : ℤ) + p + q + r - s by ring,
    show (n : ℤ) + (p + q - r + s) = (n : ℤ) + p + q - r + s by ring,
    show (n : ℤ) + (r + s) = (n : ℤ) + r + s by ring]
  push_cast
  ring

/-! ### Quartic even-binomial Fibonacci and Lucas summation identities over `ℝ` -/

/-- Quartic even-binomial Fibonacci summation identity over `ℝ`: for any positive natural number
`n` and integers `p`, `q`, `r`, and `s`,
`50 * ∑ k ∈ Finset.Icc 0 n, (2 * n).choose (2 * k) * F_{k+p} * F_{k+q} * F_{k+r} * F_{k+s}`
is expressed in closed form via Lucas numbers, `5 ^ n`, `5 ^ (n / 2)`, `4 ^ n`, and
`cos (2 * n * arctan φ)`. -/
theorem fifty_mul_sum_two_mul_choose_two_mul_fib_quartic {n : ℕ} (hn : 0 < n) (p q r s : ℤ) :
    50 * ∑ k ∈ Finset.Icc 0 n,
        ((2 * n).choose (2 * k) : ℝ) * (Int.fib ((k : ℤ) + p) : ℝ) *
          (Int.fib ((k : ℤ) + q) : ℝ) * (Int.fib ((k : ℤ) + r) : ℝ) *
          (Int.fib ((k : ℤ) + s) : ℝ) =
      ((5 : ℝ) ^ n + 1) * (Int.lucas (2 * (n : ℤ) + p + q + r + s) : ℝ) -
        (-1 : ℝ) ^ s * 2 * (5 : ℝ) ^ ((n : ℝ) / 2) *
          (Int.lucas ((n : ℤ) + p + q + r - s) : ℝ) * cos (2 * (n : ℝ) * arctan φ) -
        2 * (5 : ℝ) ^ ((n : ℝ) / 2) * cos (2 * (n : ℝ) * arctan φ) *
          ((-1 : ℝ) ^ r * (Int.lucas ((n : ℤ) + p + q - r + s) : ℝ) +
            (-1 : ℝ) ^ q * (Int.lucas (p - q) : ℝ) * (Int.lucas ((n : ℤ) + r + s) : ℝ)) +
        (-1 : ℝ) ^ s * (4 : ℝ) ^ n *
          ((-1 : ℝ) ^ r * (Int.lucas (p + q - r - s) : ℝ) +
            (-1 : ℝ) ^ q * (Int.lucas (p - q) : ℝ) * (Int.lucas (r - s) : ℝ)) := by
  have hrhs := two_mul_sum_even_choose_lucas_quartic_rhs hn p q r s (-1) (-1) (-1) 1 1
  rw [Finset.sum_congr rfl fun k _ ↦ show _ =
      ((2 * n).choose (2 * k) : ℝ) * (25 * (Int.fib ((k : ℤ) + p) : ℝ) *
        (Int.fib ((k : ℤ) + q) : ℝ) * (Int.fib ((k : ℤ) + r) : ℝ) *
        (Int.fib ((k : ℤ) + s) : ℝ)) from by
    have hq := congrArg (Int.cast (R := ℝ)) (twenty_five_mul_fib_quartic (k : ℤ) p q r s)
    push_cast at hq ⊢
    linear_combination -((2 * n).choose (2 * k) : ℝ) * hq] at hrhs
  rw [show (50 : ℝ) = 2 * 25 by norm_num, mul_assoc, Finset.mul_sum]
  rw [Finset.mul_sum] at hrhs
  have hgoal :
      ∑ k ∈ Finset.Icc 0 n,
          25 * (((2 * n).choose (2 * k) : ℝ) * (Int.fib ((k : ℤ) + p) : ℝ) *
            (Int.fib ((k : ℤ) + q) : ℝ) * (Int.fib ((k : ℤ) + r) : ℝ) *
            (Int.fib ((k : ℤ) + s) : ℝ)) =
        ∑ k ∈ Finset.Icc 0 n,
          ((2 * n).choose (2 * k) : ℝ) * (25 * (Int.fib ((k : ℤ) + p) : ℝ) *
            (Int.fib ((k : ℤ) + q) : ℝ) * (Int.fib ((k : ℤ) + r) : ℝ) *
            (Int.fib ((k : ℤ) + s) : ℝ)) :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hgoal, Finset.mul_sum]
  push_cast at hrhs
  linear_combination hrhs

/-- Quartic even-binomial summation identity over `ℝ` for one Lucas factor and three Fibonacci
factors: for any positive natural number `n` and integers `p`, `q`, `r`, and `s`,
`10 * ∑ k ∈ Finset.Icc 0 n, (2 * n).choose (2 * k) * L_{k+p} * F_{k+q} * F_{k+r} * F_{k+s}`
is expressed in closed form via Fibonacci and Lucas numbers, `5 ^ n`, `5 ^ (n / 2)`, `4 ^ n`, and
`cos (2 * n * arctan φ)`. -/
theorem ten_mul_sum_two_mul_choose_two_mul_lucas_mul_fib_cubic {n : ℕ} (hn : 0 < n)
    (p q r s : ℤ) :
    10 * ∑ k ∈ Finset.Icc 0 n,
        ((2 * n).choose (2 * k) : ℝ) * (Int.lucas ((k : ℤ) + p) : ℝ) *
          (Int.fib ((k : ℤ) + q) : ℝ) * (Int.fib ((k : ℤ) + r) : ℝ) *
          (Int.fib ((k : ℤ) + s) : ℝ) =
      ((5 : ℝ) ^ n + 1) * (Int.fib (2 * (n : ℤ) + p + q + r + s) : ℝ) -
        (-1 : ℝ) ^ s * 2 * (5 : ℝ) ^ ((n : ℝ) / 2) *
          (Int.fib ((n : ℤ) + p + q + r - s) : ℝ) * cos (2 * (n : ℝ) * arctan φ) -
        2 * (5 : ℝ) ^ ((n : ℝ) / 2) * cos (2 * (n : ℝ) * arctan φ) *
          ((-1 : ℝ) ^ r * (Int.fib ((n : ℤ) + p + q - r + s) : ℝ) +
            (-1 : ℝ) ^ q * (Int.fib (p - q) : ℝ) * (Int.lucas ((n : ℤ) + r + s) : ℝ)) +
        (-1 : ℝ) ^ s * (4 : ℝ) ^ n *
          ((-1 : ℝ) ^ r * (Int.fib (p + q - r - s) : ℝ) +
            (-1 : ℝ) ^ q * (Int.fib (p - q) : ℝ) * (Int.lucas (r - s) : ℝ)) := by
  have hstep (k : ℕ) :
      ((2 * n).choose (2 * k) : ℝ) * (Int.lucas ((k : ℤ) + p) : ℝ) *
          (Int.fib ((k : ℤ) + q) : ℝ) * (Int.fib ((k : ℤ) + r) : ℝ) *
          (Int.fib ((k : ℤ) + s) : ℝ) =
        (1 / 5 : ℝ) * (((2 * n).choose (2 * k) : ℝ) *
          ((Int.fib (4 * (k : ℤ) + (p + q + r + s)) : ℝ) +
            ((-1 : ℝ) * (-1 : ℝ) ^ s) * (-1 : ℝ) ^ k *
              (Int.fib (2 * (k : ℤ) + (p + q + r - s)) : ℝ) +
            ((-1 : ℝ) * (-1 : ℝ) ^ r) * (-1 : ℝ) ^ k *
              (Int.fib (2 * (k : ℤ) + (p + q - r + s)) : ℝ) +
            ((-1 : ℝ) * (-1 : ℝ) ^ q * (Int.fib (p - q) : ℝ)) * (-1 : ℝ) ^ k *
              (Int.lucas (2 * (k : ℤ) + (r + s)) : ℝ) +
            ((1 : ℝ) * (-1 : ℝ) ^ r * (-1 : ℝ) ^ s * (Int.fib (p + q - r - s) : ℝ)) +
            ((1 : ℝ) * (-1 : ℝ) ^ q * (-1 : ℝ) ^ s *
              ((Int.fib (p - q) * Int.lucas (r - s) : ℤ) : ℝ)))) := by
    have hq := congrArg (Int.cast (R := ℝ)) (five_mul_lucas_mul_fib_cubic (k : ℤ) p q r s)
    have hr := cast_quartic_rhs k q r s
      (Int.fib (4 * (k : ℤ) + (p + q + r + s)))
      (Int.fib (2 * (k : ℤ) + (p + q + r - s)))
      (Int.fib (2 * (k : ℤ) + (p + q - r + s)))
      (Int.fib (p - q)) (Int.lucas (2 * (k : ℤ) + (r + s)))
      (Int.fib (p + q - r - s)) (Int.fib (p - q) * Int.lucas (r - s))
      (-1) (-1) (-1) 1 1
    rw [show 4 * (k : ℤ) + p + q + r + s = 4 * (k : ℤ) + (p + q + r + s) by ring,
      show 2 * (k : ℤ) + p + q + r - s = 2 * (k : ℤ) + (p + q + r - s) by ring,
      show 2 * (k : ℤ) + p + q - r + s = 2 * (k : ℤ) + (p + q - r + s) by ring,
      show 2 * (k : ℤ) + r + s = 2 * (k : ℤ) + (r + s) by ring] at hq
    push_cast at hq hr ⊢
    linear_combination (1 / 5 : ℝ) * ((2 * n).choose (2 * k) : ℝ) * (hq + hr)
  simp_rw [hstep, ← Finset.mul_sum]
  rw [show (10 : ℝ) * (1 / 5 * _) = 2 * _ by ring, two_mul_sum_even_choose_six_terms,
    two_mul_sum_even_choose_four_mul_intFib, sum_alt_even_choose_two_mul_intFib,
    sum_alt_even_choose_two_mul_intFib, sum_alt_even_choose_two_mul_intLucas,
    two_mul_sum_even_choose_eq_four_pow hn,
    show 2 * (n : ℤ) + (p + q + r + s) = 2 * (n : ℤ) + p + q + r + s by ring,
    show (n : ℤ) + (p + q + r - s) = (n : ℤ) + p + q + r - s by ring,
    show (n : ℤ) + (p + q - r + s) = (n : ℤ) + p + q - r + s by ring,
    show (n : ℤ) + (r + s) = (n : ℤ) + r + s by ring]
  push_cast
  ring

/-- Quartic even-binomial summation identity over `ℝ` for two Lucas factors and two Fibonacci
factors: for any positive natural number `n` and integers `p`, `q`, `r`, and `s`,
`10 * ∑ k ∈ Finset.Icc 0 n, (2 * n).choose (2 * k) * L_{k+p} * L_{k+q} * F_{k+r} * F_{k+s}`
is expressed in closed form via Lucas numbers, `5 ^ n`, `5 ^ (n / 2)`, `4 ^ n`, and
`cos (2 * n * arctan φ)`. -/
theorem ten_mul_sum_two_mul_choose_two_mul_lucas_sq_mul_fib_sq {n : ℕ} (hn : 0 < n)
    (p q r s : ℤ) :
    10 * ∑ k ∈ Finset.Icc 0 n,
        ((2 * n).choose (2 * k) : ℝ) * (Int.lucas ((k : ℤ) + p) : ℝ) *
          (Int.lucas ((k : ℤ) + q) : ℝ) * (Int.fib ((k : ℤ) + r) : ℝ) *
          (Int.fib ((k : ℤ) + s) : ℝ) =
      ((5 : ℝ) ^ n + 1) * (Int.lucas (2 * (n : ℤ) + p + q + r + s) : ℝ) -
        (-1 : ℝ) ^ s * 2 * (5 : ℝ) ^ ((n : ℝ) / 2) *
          (Int.lucas ((n : ℤ) + p + q + r - s) : ℝ) * cos (2 * (n : ℝ) * arctan φ) -
        2 * (5 : ℝ) ^ ((n : ℝ) / 2) * cos (2 * (n : ℝ) * arctan φ) *
          ((-1 : ℝ) ^ r * (Int.lucas ((n : ℤ) + p + q - r + s) : ℝ) -
            (-1 : ℝ) ^ q * (Int.lucas (p - q) : ℝ) * (Int.lucas ((n : ℤ) + r + s) : ℝ)) +
        (-1 : ℝ) ^ s * (4 : ℝ) ^ n *
          ((-1 : ℝ) ^ r * (Int.lucas (p + q - r - s) : ℝ) -
            (-1 : ℝ) ^ q * (Int.lucas (p - q) : ℝ) * (Int.lucas (r - s) : ℝ)) := by
  have hrhs := two_mul_sum_even_choose_lucas_quartic_rhs hn p q r s (-1) (-1) 1 1 (-1)
  rw [Finset.sum_congr rfl fun k _ ↦ show _ =
      ((2 * n).choose (2 * k) : ℝ) * (5 * (Int.lucas ((k : ℤ) + p) : ℝ) *
        (Int.lucas ((k : ℤ) + q) : ℝ) * (Int.fib ((k : ℤ) + r) : ℝ) *
        (Int.fib ((k : ℤ) + s) : ℝ)) from by
    have hq := congrArg (Int.cast (R := ℝ)) (five_mul_lucas_sq_mul_fib_sq (k : ℤ) p q r s)
    push_cast at hq ⊢
    linear_combination -((2 * n).choose (2 * k) : ℝ) * hq] at hrhs
  rw [show (10 : ℝ) = 2 * 5 by norm_num, mul_assoc, Finset.mul_sum]
  rw [Finset.mul_sum] at hrhs
  have hgoal :
      ∑ k ∈ Finset.Icc 0 n,
          5 * (((2 * n).choose (2 * k) : ℝ) * (Int.lucas ((k : ℤ) + p) : ℝ) *
            (Int.lucas ((k : ℤ) + q) : ℝ) * (Int.fib ((k : ℤ) + r) : ℝ) *
            (Int.fib ((k : ℤ) + s) : ℝ)) =
        ∑ k ∈ Finset.Icc 0 n,
          ((2 * n).choose (2 * k) : ℝ) * (5 * (Int.lucas ((k : ℤ) + p) : ℝ) *
            (Int.lucas ((k : ℤ) + q) : ℝ) * (Int.fib ((k : ℤ) + r) : ℝ) *
            (Int.fib ((k : ℤ) + s) : ℝ)) :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hgoal, Finset.mul_sum]
  push_cast at hrhs
  linear_combination hrhs

/-- Quartic even-binomial summation identity over `ℝ` for three Lucas factors and one Fibonacci
factor: for any positive natural number `n` and integers `p`, `q`, `r`, and `s`,
`2 * ∑ k ∈ Finset.Icc 0 n, (2 * n).choose (2 * k) * L_{k+p} * L_{k+q} * L_{k+r} * F_{k+s}`
is expressed in closed form via Fibonacci and Lucas numbers, `5 ^ n`, `5 ^ (n / 2)`, `4 ^ n`, and
`cos (2 * n * arctan φ)`. -/
theorem two_mul_sum_two_mul_choose_two_mul_lucas_cubic_mul_fib {n : ℕ} (hn : 0 < n)
    (p q r s : ℤ) :
    2 * ∑ k ∈ Finset.Icc 0 n,
        ((2 * n).choose (2 * k) : ℝ) * (Int.lucas ((k : ℤ) + p) : ℝ) *
          (Int.lucas ((k : ℤ) + q) : ℝ) * (Int.lucas ((k : ℤ) + r) : ℝ) *
          (Int.fib ((k : ℤ) + s) : ℝ) =
      ((5 : ℝ) ^ n + 1) * (Int.fib (2 * (n : ℤ) + p + q + r + s) : ℝ) -
        (-1 : ℝ) ^ s * 2 * (5 : ℝ) ^ ((n : ℝ) / 2) *
          (Int.fib ((n : ℤ) + p + q + r - s) : ℝ) * cos (2 * (n : ℝ) * arctan φ) +
        2 * (5 : ℝ) ^ ((n : ℝ) / 2) * cos (2 * (n : ℝ) * arctan φ) *
          ((-1 : ℝ) ^ r * (Int.fib ((n : ℤ) + p + q - r + s) : ℝ) +
            (-1 : ℝ) ^ q * (Int.lucas (p - q) : ℝ) * (Int.fib ((n : ℤ) + r + s) : ℝ)) -
        (-1 : ℝ) ^ s * (4 : ℝ) ^ n *
          ((-1 : ℝ) ^ r * (Int.fib (p + q - r - s) : ℝ) +
            (-1 : ℝ) ^ q * (Int.lucas (p - q) : ℝ) * (Int.fib (r - s) : ℝ)) := by
  have hstep (k : ℕ) :
      ((2 * n).choose (2 * k) : ℝ) * (Int.lucas ((k : ℤ) + p) : ℝ) *
          (Int.lucas ((k : ℤ) + q) : ℝ) * (Int.lucas ((k : ℤ) + r) : ℝ) *
          (Int.fib ((k : ℤ) + s) : ℝ) =
        ((2 * n).choose (2 * k) : ℝ) *
          ((Int.fib (4 * (k : ℤ) + (p + q + r + s)) : ℝ) +
            ((-1 : ℝ) * (-1 : ℝ) ^ s) * (-1 : ℝ) ^ k *
              (Int.fib (2 * (k : ℤ) + (p + q + r - s)) : ℝ) +
            ((1 : ℝ) * (-1 : ℝ) ^ r) * (-1 : ℝ) ^ k *
              (Int.fib (2 * (k : ℤ) + (p + q - r + s)) : ℝ) +
            ((1 : ℝ) * (-1 : ℝ) ^ q * (Int.lucas (p - q) : ℝ)) * (-1 : ℝ) ^ k *
              (Int.fib (2 * (k : ℤ) + (r + s)) : ℝ) +
            ((-1 : ℝ) * (-1 : ℝ) ^ r * (-1 : ℝ) ^ s * (Int.fib (p + q - r - s) : ℝ)) +
            ((-1 : ℝ) * (-1 : ℝ) ^ q * (-1 : ℝ) ^ s *
              ((Int.lucas (p - q) * Int.fib (r - s) : ℤ) : ℝ))) := by
    have hq := congrArg (Int.cast (R := ℝ)) (lucas_cubic_mul_fib (k : ℤ) p q r s)
    have hr := cast_quartic_rhs k q r s
      (Int.fib (4 * (k : ℤ) + (p + q + r + s)))
      (Int.fib (2 * (k : ℤ) + (p + q + r - s)))
      (Int.fib (2 * (k : ℤ) + (p + q - r + s)))
      (Int.lucas (p - q)) (Int.fib (2 * (k : ℤ) + (r + s)))
      (Int.fib (p + q - r - s)) (Int.lucas (p - q) * Int.fib (r - s))
      (-1) 1 1 (-1) (-1)
    rw [show 4 * (k : ℤ) + p + q + r + s = 4 * (k : ℤ) + (p + q + r + s) by ring,
      show 2 * (k : ℤ) + p + q + r - s = 2 * (k : ℤ) + (p + q + r - s) by ring,
      show 2 * (k : ℤ) + p + q - r + s = 2 * (k : ℤ) + (p + q - r + s) by ring,
      show 2 * (k : ℤ) + r + s = 2 * (k : ℤ) + (r + s) by ring] at hq
    push_cast at hq hr ⊢
    linear_combination ((2 * n).choose (2 * k) : ℝ) * (hq + hr)
  simp_rw [hstep]
  rw [two_mul_sum_even_choose_six_terms, two_mul_sum_even_choose_four_mul_intFib,
    sum_alt_even_choose_two_mul_intFib, sum_alt_even_choose_two_mul_intFib,
    sum_alt_even_choose_two_mul_intFib, two_mul_sum_even_choose_eq_four_pow hn,
    show 2 * (n : ℤ) + (p + q + r + s) = 2 * (n : ℤ) + p + q + r + s by ring,
    show (n : ℤ) + (p + q + r - s) = (n : ℤ) + p + q + r - s by ring,
    show (n : ℤ) + (p + q - r + s) = (n : ℤ) + p + q - r + s by ring,
    show (n : ℤ) + (r + s) = (n : ℤ) + r + s by ring]
  push_cast
  ring

/-- Quartic even-binomial Lucas summation identity over `ℝ`: for any positive natural number `n`
and integers `p`, `q`, `r`, and `s`,
`2 * ∑ k ∈ Finset.Icc 0 n, (2 * n).choose (2 * k) * L_{k+p} * L_{k+q} * L_{k+r} * L_{k+s}`
is expressed in closed form via Lucas numbers, `5 ^ n`, `5 ^ (n / 2)`, `4 ^ n`, and
`cos (2 * n * arctan φ)`. -/
theorem two_mul_sum_two_mul_choose_two_mul_lucas_quartic {n : ℕ} (hn : 0 < n) (p q r s : ℤ) :
    2 * ∑ k ∈ Finset.Icc 0 n,
        ((2 * n).choose (2 * k) : ℝ) * (Int.lucas ((k : ℤ) + p) : ℝ) *
          (Int.lucas ((k : ℤ) + q) : ℝ) * (Int.lucas ((k : ℤ) + r) : ℝ) *
          (Int.lucas ((k : ℤ) + s) : ℝ) =
      ((5 : ℝ) ^ n + 1) * (Int.lucas (2 * (n : ℤ) + p + q + r + s) : ℝ) +
        (-1 : ℝ) ^ s * 2 * (5 : ℝ) ^ ((n : ℝ) / 2) *
          (Int.lucas ((n : ℤ) + p + q + r - s) : ℝ) * cos (2 * (n : ℝ) * arctan φ) +
        2 * (5 : ℝ) ^ ((n : ℝ) / 2) * cos (2 * (n : ℝ) * arctan φ) *
          ((-1 : ℝ) ^ r * (Int.lucas ((n : ℤ) + p + q - r + s) : ℝ) +
            (-1 : ℝ) ^ q * (Int.lucas (p - q) : ℝ) * (Int.lucas ((n : ℤ) + r + s) : ℝ)) +
        (-1 : ℝ) ^ s * (4 : ℝ) ^ n *
          ((-1 : ℝ) ^ r * (Int.lucas (p + q - r - s) : ℝ) +
            (-1 : ℝ) ^ q * (Int.lucas (p - q) : ℝ) * (Int.lucas (r - s) : ℝ)) := by
  have hrhs := two_mul_sum_even_choose_lucas_quartic_rhs hn p q r s 1 1 1 1 1
  rw [Finset.sum_congr rfl fun k _ ↦ show _ =
      ((2 * n).choose (2 * k) : ℝ) * ((Int.lucas ((k : ℤ) + p) : ℝ) *
        (Int.lucas ((k : ℤ) + q) : ℝ) * (Int.lucas ((k : ℤ) + r) : ℝ) *
        (Int.lucas ((k : ℤ) + s) : ℝ)) from by
    have hq := congrArg (Int.cast (R := ℝ)) (lucas_quartic (k : ℤ) p q r s)
    push_cast at hq ⊢
    linear_combination -((2 * n).choose (2 * k) : ℝ) * hq] at hrhs
  have hgoal :
      ∑ k ∈ Finset.Icc 0 n,
          ((2 * n).choose (2 * k) : ℝ) * (Int.lucas ((k : ℤ) + p) : ℝ) *
            (Int.lucas ((k : ℤ) + q) : ℝ) * (Int.lucas ((k : ℤ) + r) : ℝ) *
            (Int.lucas ((k : ℤ) + s) : ℝ) =
        ∑ k ∈ Finset.Icc 0 n,
          ((2 * n).choose (2 * k) : ℝ) * ((Int.lucas ((k : ℤ) + p) : ℝ) *
            (Int.lucas ((k : ℤ) + q) : ℝ) * (Int.lucas ((k : ℤ) + r) : ℝ) *
            (Int.lucas ((k : ℤ) + s) : ℝ)) :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hgoal, Finset.mul_sum]
  rw [Finset.mul_sum] at hrhs
  push_cast at hrhs
  linear_combination hrhs

end Papers.arxiv_2210_12159
