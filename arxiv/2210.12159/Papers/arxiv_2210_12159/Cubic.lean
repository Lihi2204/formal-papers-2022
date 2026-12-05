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
public import Papers.arxiv_2210_12159.PartOne

/-!
# Cubic Binomial Summation Identities

This module formalizes Section 7 (Cubic binomial summation identities, lines 885–936) of Kunle
Adegoke, Robert Frontczak, and Taras Goy, *New binomial Fibonacci sums* (`arXiv:2210.12159v1`),
under standard Lean axioms.

Starting from the quadratic Fibonacci–Lucas product identities in
`PaperLib.Data.Int.LucasBinet` (Vajda/Kronenburg linearization formulas), we first establish all
four cubic linearization
identities for `Int.fib (k + r)`, `Int.fib (k + s)`, `Int.fib (k + t)` and their Lucas
counterparts over `ℤ`. Substituting `2 * k` for `k` and summing against `n.choose (2 * k)` via
the step-`2` and step-`6` binomial Fibonacci and Lucas summation theorems from
`Papers.arxiv_2210_12159.PartOne` yields all four cubic binomial summation identities over `ℤ`
for every `n : ℕ` and `r s t : ℤ`.

## Main declarations

* `Papers.arxiv_2210_12159.five_mul_fib_add_mul_fib_add_mul_fib_add`,
  `Papers.arxiv_2210_12159.five_mul_lucas_add_mul_fib_add_mul_fib_add`,
  `Papers.arxiv_2210_12159.lucas_add_mul_lucas_add_mul_fib_add`,
  `Papers.arxiv_2210_12159.lucas_add_mul_lucas_add_mul_lucas_add`: cubic Fibonacci–Lucas product
  linearization identities (Lemma 13, Eqs. (63)–(64)).
* `Papers.arxiv_2210_12159.ten_mul_sum_choose_two_mul_fib_cube`,
  `Papers.arxiv_2210_12159.ten_mul_sum_choose_two_mul_lucas_fib_sq`,
  `Papers.arxiv_2210_12159.two_mul_sum_choose_two_mul_lucas_sq_fib`,
  `Papers.arxiv_2210_12159.two_mul_sum_choose_two_mul_lucas_cube`: cubic even-index binomial
  Fibonacci and Lucas summation identities (Theorem 31, Eq. (65)).

## Source correspondence

From `main.tex` (`arXiv:2210.12159v1`), lines 885–936:
* **Section 7, Lemma 13** (Eqs. (63)–(64)):
  `five_mul_fib_add_mul_fib_add_mul_fib_add`,
  `five_mul_lucas_add_mul_fib_add_mul_fib_add`,
  `lucas_add_mul_lucas_add_mul_fib_add`,
  `lucas_add_mul_lucas_add_mul_lucas_add`.
* **Section 7, Theorem 31** (Eq. (65)):
  `ten_mul_sum_choose_two_mul_fib_cube`,
  `ten_mul_sum_choose_two_mul_lucas_fib_sq`,
  `two_mul_sum_choose_two_mul_lucas_sq_fib`,
  `two_mul_sum_choose_two_mul_lucas_cube`.
-/

public section

namespace Papers.arxiv_2210_12159

/-! ### Sign-parity helper lemmas -/

private lemma negOnePow_add_two_mul (a b : ℤ) :
    ((a + 2 * b).negOnePow : ℤ) = (a.negOnePow : ℤ) := by
  rw [Int.negOnePow_add, Int.negOnePow_even _ ⟨b, two_mul b⟩]
  simp

private lemma negOnePow_two_mul_add (a b : ℤ) :
    ((2 * a + b).negOnePow : ℤ) = (b.negOnePow : ℤ) := by
  rw [add_comm]
  exact negOnePow_add_two_mul b a

/-! ### Cubic Fibonacci–Lucas product identities (`\label{eq.urjg5k6}`–`\label{eq.hwl0m82}`) -/

/-- Cubic product identity: for all integers `k`, `r`, `s`, and `t`,
`5 * F_{k+r} * F_{k+s} * F_{k+t} = F_{3k+r+s+t} - (-1)^{k+r} F_{k+s+t-r} -`
`(-1)^{k+t} L_{s-t} F_{k+r}`. -/
theorem five_mul_fib_add_mul_fib_add_mul_fib_add (k r s t : ℤ) :
    5 * Int.fib (k + r) * Int.fib (k + s) * Int.fib (k + t) =
      Int.fib (3 * k + r + s + t) - ((k + r).negOnePow : ℤ) * Int.fib (k + s + t - r) -
        ((k + t).negOnePow : ℤ) * Int.lucas (s - t) * Int.fib (k + r) := by
  have h1 := Int.five_mul_fib_add_mul_fib_add k s t
  have h2 := Int.lucas_add_mul_fib_add k (k + s + t) r
  calc
    5 * Int.fib (k + r) * Int.fib (k + s) * Int.fib (k + t)
      = Int.fib (k + r) * (5 * Int.fib (k + s) * Int.fib (k + t)) := by ring
    _ = Int.fib (k + r) *
          (Int.lucas (2 * k + s + t) - ((k + t).negOnePow : ℤ) * Int.lucas (s - t)) := by
          rw [h1]
    _ = Int.lucas (k + (k + s + t)) * Int.fib (k + r) -
          ((k + t).negOnePow : ℤ) * Int.lucas (s - t) * Int.fib (k + r) := by
          rw [show 2 * k + s + t = k + (k + s + t) by ring]; ring
    _ = Int.fib (2 * k + (k + s + t) + r) -
          ((k + r).negOnePow : ℤ) * Int.fib (k + s + t - r) -
          ((k + t).negOnePow : ℤ) * Int.lucas (s - t) * Int.fib (k + r) := by
          rw [h2]
    _ = Int.fib (3 * k + r + s + t) - ((k + r).negOnePow : ℤ) * Int.fib (k + s + t - r) -
          ((k + t).negOnePow : ℤ) * Int.lucas (s - t) * Int.fib (k + r) := by
          rw [show 2 * k + (k + s + t) + r = 3 * k + r + s + t by ring]

/-- Cubic product identity for one Lucas and two Fibonacci factors: for `k`, `r`, `s`, `t`,
`5 * L_{k+r} * F_{k+s} * F_{k+t} = L_{3k+r+s+t} + (-1)^{k+r} L_{k+s+t-r} -`
`(-1)^{k+t} L_{s-t} L_{k+r}`. -/
theorem five_mul_lucas_add_mul_fib_add_mul_fib_add (k r s t : ℤ) :
    5 * Int.lucas (k + r) * Int.fib (k + s) * Int.fib (k + t) =
      Int.lucas (3 * k + r + s + t) + ((k + r).negOnePow : ℤ) * Int.lucas (k + s + t - r) -
        ((k + t).negOnePow : ℤ) * Int.lucas (s - t) * Int.lucas (k + r) := by
  have h1 := Int.five_mul_fib_add_mul_fib_add k s t
  have h2 := Int.lucas_add_mul_lucas_add k (k + s + t) r
  calc
    5 * Int.lucas (k + r) * Int.fib (k + s) * Int.fib (k + t)
      = Int.lucas (k + r) * (5 * Int.fib (k + s) * Int.fib (k + t)) := by ring
    _ = Int.lucas (k + r) *
          (Int.lucas (2 * k + s + t) - ((k + t).negOnePow : ℤ) * Int.lucas (s - t)) := by
          rw [h1]
    _ = Int.lucas (k + (k + s + t)) * Int.lucas (k + r) -
          ((k + t).negOnePow : ℤ) * Int.lucas (s - t) * Int.lucas (k + r) := by
          rw [show 2 * k + s + t = k + (k + s + t) by ring]; ring
    _ = Int.lucas (2 * k + (k + s + t) + r) +
          ((k + r).negOnePow : ℤ) * Int.lucas (k + s + t - r) -
          ((k + t).negOnePow : ℤ) * Int.lucas (s - t) * Int.lucas (k + r) := by
          rw [h2]
    _ = Int.lucas (3 * k + r + s + t) + ((k + r).negOnePow : ℤ) * Int.lucas (k + s + t - r) -
          ((k + t).negOnePow : ℤ) * Int.lucas (s - t) * Int.lucas (k + r) := by
          rw [show 2 * k + (k + s + t) + r = 3 * k + r + s + t by ring]

/-- Cubic product identity for two Lucas factors and one Fibonacci factor: for `k`, `r`, `s`,
and `t`, `L_{k+r} * L_{k+s} * F_{k+t} = F_{3k+r+s+t} + (-1)^{k+r} F_{k+s+t-r} -`
`(-1)^{k+t} F_{s-t} L_{k+r}`. -/
theorem lucas_add_mul_lucas_add_mul_fib_add (k r s t : ℤ) :
    Int.lucas (k + r) * Int.lucas (k + s) * Int.fib (k + t) =
      Int.fib (3 * k + r + s + t) + ((k + r).negOnePow : ℤ) * Int.fib (k + s + t - r) -
        ((k + t).negOnePow : ℤ) * Int.fib (s - t) * Int.lucas (k + r) := by
  have h1 := Int.lucas_add_mul_fib_add k s t
  have h2 := Int.lucas_add_mul_fib_add k r (k + s + t)
  have hneg := Int.fib_neg_eq_neg_negOnePow_mul (k + s + t - r)
  have hsign :
      ((k + (k + s + t)).negOnePow : ℤ) * ((k + s + t - r).negOnePow : ℤ) =
        ((k + r).negOnePow : ℤ) := by
    rw [← Units.val_mul, ← Int.negOnePow_add,
      show k + (k + s + t) + (k + s + t - r) = (k + r) + 2 * (k + s + t - r) by ring]
    exact negOnePow_add_two_mul (k + r) (k + s + t - r)
  calc
    Int.lucas (k + r) * Int.lucas (k + s) * Int.fib (k + t)
      = Int.lucas (k + r) * (Int.lucas (k + s) * Int.fib (k + t)) := by ring
    _ = Int.lucas (k + r) *
          (Int.fib (2 * k + s + t) - ((k + t).negOnePow : ℤ) * Int.fib (s - t)) := by
          rw [h1]
    _ = Int.lucas (k + r) * Int.fib (k + (k + s + t)) -
          ((k + t).negOnePow : ℤ) * Int.fib (s - t) * Int.lucas (k + r) := by
          rw [show 2 * k + s + t = k + (k + s + t) by ring]; ring
    _ = Int.fib (2 * k + r + (k + s + t)) -
          ((k + (k + s + t)).negOnePow : ℤ) * Int.fib (r - (k + s + t)) -
          ((k + t).negOnePow : ℤ) * Int.fib (s - t) * Int.lucas (k + r) := by
          rw [h2]
    _ = Int.fib (3 * k + r + s + t) +
          (((k + (k + s + t)).negOnePow : ℤ) * ((k + s + t - r).negOnePow : ℤ)) *
            Int.fib (k + s + t - r) -
          ((k + t).negOnePow : ℤ) * Int.fib (s - t) * Int.lucas (k + r) := by
          rw [show 2 * k + r + (k + s + t) = 3 * k + r + s + t by ring,
            show r - (k + s + t) = -(k + s + t - r) by ring, hneg]
          ring
    _ = Int.fib (3 * k + r + s + t) + ((k + r).negOnePow : ℤ) * Int.fib (k + s + t - r) -
          ((k + t).negOnePow : ℤ) * Int.fib (s - t) * Int.lucas (k + r) := by
          rw [hsign]

/-- Cubic Lucas product identity: for all `k`, `r`, `s`, and `t`,
`L_{k+r} * L_{k+s} * L_{k+t} = L_{3k+r+s+t} + (-1)^{k+r} L_{k+s+t-r} +`
`(-1)^{k+t} L_{s-t} L_{k+r}`. -/
theorem lucas_add_mul_lucas_add_mul_lucas_add (k r s t : ℤ) :
    Int.lucas (k + r) * Int.lucas (k + s) * Int.lucas (k + t) =
      Int.lucas (3 * k + r + s + t) + ((k + r).negOnePow : ℤ) * Int.lucas (k + s + t - r) +
        ((k + t).negOnePow : ℤ) * Int.lucas (s - t) * Int.lucas (k + r) := by
  have h1 := Int.lucas_add_mul_lucas_add k s t
  have h2 := Int.lucas_add_mul_lucas_add k (k + s + t) r
  calc
    Int.lucas (k + r) * Int.lucas (k + s) * Int.lucas (k + t)
      = Int.lucas (k + r) * (Int.lucas (k + s) * Int.lucas (k + t)) := by ring
    _ = Int.lucas (k + r) *
          (Int.lucas (2 * k + s + t) + ((k + t).negOnePow : ℤ) * Int.lucas (s - t)) := by
          rw [h1]
    _ = Int.lucas (k + (k + s + t)) * Int.lucas (k + r) +
          ((k + t).negOnePow : ℤ) * Int.lucas (s - t) * Int.lucas (k + r) := by
          rw [show 2 * k + s + t = k + (k + s + t) by ring]; ring
    _ = Int.lucas (2 * k + (k + s + t) + r) +
          ((k + r).negOnePow : ℤ) * Int.lucas (k + s + t - r) +
          ((k + t).negOnePow : ℤ) * Int.lucas (s - t) * Int.lucas (k + r) := by
          rw [h2]
    _ = Int.lucas (3 * k + r + s + t) + ((k + r).negOnePow : ℤ) * Int.lucas (k + s + t - r) +
          ((k + t).negOnePow : ℤ) * Int.lucas (s - t) * Int.lucas (k + r) := by
          rw [show 2 * k + (k + s + t) + r = 3 * k + r + s + t by ring]

/-! ### Cubic binomial summation identities -/

private lemma two_mul_sum_choose_linear (n : ℕ) (a b : ℤ) (f₁ f₂ f₃ : ℕ → ℤ) :
    2 * ∑ k ∈ Finset.Icc 0 (n / 2),
        (n.choose (2 * k) : ℤ) * (f₁ k + a * f₂ k + b * f₃ k) =
      2 * ∑ k ∈ Finset.Icc 0 (n / 2), (n.choose (2 * k) : ℤ) * f₁ k +
        a * (2 * ∑ k ∈ Finset.Icc 0 (n / 2), (n.choose (2 * k) : ℤ) * f₂ k) +
        b * (2 * ∑ k ∈ Finset.Icc 0 (n / 2), (n.choose (2 * k) : ℤ) * f₃ k) := by
  have hterm (k : ℕ) :
      (n.choose (2 * k) : ℤ) * (f₁ k + a * f₂ k + b * f₃ k) =
        (n.choose (2 * k) : ℤ) * f₁ k + a * ((n.choose (2 * k) : ℤ) * f₂ k) +
          b * ((n.choose (2 * k) : ℤ) * f₃ k) := by ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

private lemma two_mul_sum_choose_fib_six_add (n : ℕ) (r s t : ℤ) :
    2 * ∑ k ∈ Finset.Icc 0 (n / 2),
        (n.choose (2 * k) : ℤ) * Int.fib (6 * (k : ℤ) + (r + s + t)) =
      2 ^ n * (Int.fib (2 * (n : ℤ) + s + r + t) +
        (-1 : ℤ) ^ n * Int.fib ((n : ℤ) + s + r + t)) := by
  rw [two_mul_sum_choose_two_mul_intFib_six_mul_add,
    show 2 * (n : ℤ) + (r + s + t) = 2 * (n : ℤ) + s + r + t by ring,
    show (n : ℤ) + (r + s + t) = (n : ℤ) + s + r + t by ring]

private lemma two_mul_sum_choose_lucas_six_add (n : ℕ) (r s t : ℤ) :
    2 * ∑ k ∈ Finset.Icc 0 (n / 2),
        (n.choose (2 * k) : ℤ) * Int.lucas (6 * (k : ℤ) + (r + s + t)) =
      2 ^ n * (Int.lucas (2 * (n : ℤ) + s + r + t) +
        (-1 : ℤ) ^ n * Int.lucas ((n : ℤ) + s + r + t)) := by
  rw [two_mul_sum_choose_two_mul_intLucas_six_mul_add,
    show 2 * (n : ℤ) + (r + s + t) = 2 * (n : ℤ) + s + r + t by ring,
    show (n : ℤ) + (r + s + t) = (n : ℤ) + s + r + t by ring]

private lemma two_mul_sum_choose_fib_two_add_sub (n : ℕ) (r s t : ℤ) :
    2 * ∑ k ∈ Finset.Icc 0 (n / 2),
        (n.choose (2 * k) : ℤ) * Int.fib (2 * (k : ℤ) + (s + t - r)) =
      Int.fib (2 * (n : ℤ) + s + t - r) -
        ((s + t - r).negOnePow : ℤ) * Int.fib ((n : ℤ) - s - t + r) := by
  rw [two_mul_sum_choose_two_mul_intFib_two_mul_add,
    show 2 * (n : ℤ) + (s + t - r) = 2 * (n : ℤ) + s + t - r by ring,
    show (n : ℤ) - (s + t - r) = (n : ℤ) - s - t + r by ring]

private lemma two_mul_sum_choose_lucas_two_add_sub (n : ℕ) (r s t : ℤ) :
    2 * ∑ k ∈ Finset.Icc 0 (n / 2),
        (n.choose (2 * k) : ℤ) * Int.lucas (2 * (k : ℤ) + (s + t - r)) =
      Int.lucas (2 * (n : ℤ) + s + t - r) +
        ((s + t - r).negOnePow : ℤ) * Int.lucas ((n : ℤ) - s - t + r) := by
  rw [two_mul_sum_choose_two_mul_intLucas_two_mul_add,
    show 2 * (n : ℤ) + (s + t - r) = 2 * (n : ℤ) + s + t - r by ring,
    show (n : ℤ) - (s + t - r) = (n : ℤ) - s - t + r by ring]

private lemma five_mul_fib_two_mul_add_cube (k : ℕ) (r s t : ℤ) :
    5 * Int.fib (2 * (k : ℤ) + r) * Int.fib (2 * (k : ℤ) + s) * Int.fib (2 * (k : ℤ) + t) =
      Int.fib (6 * (k : ℤ) + (r + s + t)) +
        (-(r.negOnePow : ℤ)) * Int.fib (2 * (k : ℤ) + (s + t - r)) +
        (-((t.negOnePow : ℤ) * Int.lucas (s - t))) * Int.fib (2 * (k : ℤ) + r) := by
  have h := five_mul_fib_add_mul_fib_add_mul_fib_add (2 * (k : ℤ)) r s t
  rw [negOnePow_two_mul_add, negOnePow_two_mul_add,
    show 3 * (2 * (k : ℤ)) + r + s + t = 6 * (k : ℤ) + (r + s + t) by ring,
    show 2 * (k : ℤ) + s + t - r = 2 * (k : ℤ) + (s + t - r) by ring] at h
  linear_combination h

private lemma five_mul_lucas_two_mul_add_fib_sq (k : ℕ) (r s t : ℤ) :
    5 * Int.lucas (2 * (k : ℤ) + r) * Int.fib (2 * (k : ℤ) + s) * Int.fib (2 * (k : ℤ) + t) =
      Int.lucas (6 * (k : ℤ) + (r + s + t)) +
        (r.negOnePow : ℤ) * Int.lucas (2 * (k : ℤ) + (s + t - r)) +
        (-((t.negOnePow : ℤ) * Int.lucas (s - t))) * Int.lucas (2 * (k : ℤ) + r) := by
  have h := five_mul_lucas_add_mul_fib_add_mul_fib_add (2 * (k : ℤ)) r s t
  rw [negOnePow_two_mul_add, negOnePow_two_mul_add,
    show 3 * (2 * (k : ℤ)) + r + s + t = 6 * (k : ℤ) + (r + s + t) by ring,
    show 2 * (k : ℤ) + s + t - r = 2 * (k : ℤ) + (s + t - r) by ring] at h
  linear_combination h

private lemma lucas_two_mul_add_sq_fib (k : ℕ) (r s t : ℤ) :
    Int.lucas (2 * (k : ℤ) + r) * Int.lucas (2 * (k : ℤ) + s) * Int.fib (2 * (k : ℤ) + t) =
      Int.fib (6 * (k : ℤ) + (r + s + t)) +
        (r.negOnePow : ℤ) * Int.fib (2 * (k : ℤ) + (s + t - r)) +
        (-((t.negOnePow : ℤ) * Int.fib (s - t))) * Int.lucas (2 * (k : ℤ) + r) := by
  have h := lucas_add_mul_lucas_add_mul_fib_add (2 * (k : ℤ)) r s t
  rw [negOnePow_two_mul_add, negOnePow_two_mul_add,
    show 3 * (2 * (k : ℤ)) + r + s + t = 6 * (k : ℤ) + (r + s + t) by ring,
    show 2 * (k : ℤ) + s + t - r = 2 * (k : ℤ) + (s + t - r) by ring] at h
  linear_combination h

private lemma lucas_two_mul_add_cube (k : ℕ) (r s t : ℤ) :
    Int.lucas (2 * (k : ℤ) + r) * Int.lucas (2 * (k : ℤ) + s) * Int.lucas (2 * (k : ℤ) + t) =
      Int.lucas (6 * (k : ℤ) + (r + s + t)) +
        (r.negOnePow : ℤ) * Int.lucas (2 * (k : ℤ) + (s + t - r)) +
        ((t.negOnePow : ℤ) * Int.lucas (s - t)) * Int.lucas (2 * (k : ℤ) + r) := by
  have h := lucas_add_mul_lucas_add_mul_lucas_add (2 * (k : ℤ)) r s t
  rw [negOnePow_two_mul_add, negOnePow_two_mul_add,
    show 3 * (2 * (k : ℤ)) + r + s + t = 6 * (k : ℤ) + (r + s + t) by ring,
    show 2 * (k : ℤ) + s + t - r = 2 * (k : ℤ) + (s + t - r) by ring] at h
  linear_combination h

/-- Cubic even-index binomial Fibonacci summation identity: for any
`n : ℕ` and `r s t : ℤ`,
`10 * ∑ k ∈ Finset.Icc 0 (n / 2), binom(n, 2k) F_{2k+r} F_{2k+s} F_{2k+t}` equals
`2^n (F_{2n+s+r+t} + (-1)^n F_{n+s+r+t}) - (-1)^r (F_{2n+s+t-r} - (-1)^{s+t-r} F_{n-s-t+r}) -`
`(-1)^t L_{s-t} (F_{2n+r} - (-1)^r F_{n-r})`. -/
theorem ten_mul_sum_choose_two_mul_fib_cube (n : ℕ) (r s t : ℤ) :
    10 * ∑ k ∈ Finset.Icc 0 (n / 2),
        (n.choose (2 * k) : ℤ) * Int.fib (2 * (k : ℤ) + r) *
          Int.fib (2 * (k : ℤ) + s) * Int.fib (2 * (k : ℤ) + t) =
      2 ^ n * (Int.fib (2 * (n : ℤ) + s + r + t) +
          (-1 : ℤ) ^ n * Int.fib ((n : ℤ) + s + r + t)) -
        (r.negOnePow : ℤ) * (Int.fib (2 * (n : ℤ) + s + t - r) -
          ((s + t - r).negOnePow : ℤ) * Int.fib ((n : ℤ) - s - t + r)) -
        (t.negOnePow : ℤ) * Int.lucas (s - t) *
          (Int.fib (2 * (n : ℤ) + r) - (r.negOnePow : ℤ) * Int.fib ((n : ℤ) - r)) := by
  calc
    10 * ∑ k ∈ Finset.Icc 0 (n / 2),
        (n.choose (2 * k) : ℤ) * Int.fib (2 * (k : ℤ) + r) *
          Int.fib (2 * (k : ℤ) + s) * Int.fib (2 * (k : ℤ) + t)
      = 2 * ∑ k ∈ Finset.Icc 0 (n / 2),
          (n.choose (2 * k) : ℤ) *
            (Int.fib (6 * (k : ℤ) + (r + s + t)) +
              (-(r.negOnePow : ℤ)) * Int.fib (2 * (k : ℤ) + (s + t - r)) +
              (-((t.negOnePow : ℤ) * Int.lucas (s - t))) * Int.fib (2 * (k : ℤ) + r)) := by
          rw [show (10 : ℤ) = 2 * 5 by norm_num, mul_assoc, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          linear_combination (n.choose (2 * k) : ℤ) * five_mul_fib_two_mul_add_cube k r s t
    _ = 2 ^ n * (Int.fib (2 * (n : ℤ) + s + r + t) +
            (-1 : ℤ) ^ n * Int.fib ((n : ℤ) + s + r + t)) -
          (r.negOnePow : ℤ) * (Int.fib (2 * (n : ℤ) + s + t - r) -
            ((s + t - r).negOnePow : ℤ) * Int.fib ((n : ℤ) - s - t + r)) -
          (t.negOnePow : ℤ) * Int.lucas (s - t) *
            (Int.fib (2 * (n : ℤ) + r) - (r.negOnePow : ℤ) * Int.fib ((n : ℤ) - r)) := by
          rw [two_mul_sum_choose_linear, two_mul_sum_choose_fib_six_add,
            two_mul_sum_choose_fib_two_add_sub, two_mul_sum_choose_two_mul_intFib_two_mul_add]
          ring

/-- Cubic even-index binomial summation identity for `L_{2k+r} * F_{2k+s} * F_{2k+t}`: for any
`n : ℕ` and `r s t : ℤ`,
`10 * ∑ k ∈ Finset.Icc 0 (n / 2), binom(n, 2k) L_{2k+r} F_{2k+s} F_{2k+t}` equals
`2^n (L_{2n+s+r+t} + (-1)^n L_{n+s+r+t}) + (-1)^r (L_{2n+s+t-r} + (-1)^{s+t-r} L_{n-s-t+r}) -`
`(-1)^t L_{s-t} (L_{2n+r} + (-1)^r L_{n-r})`. -/
theorem ten_mul_sum_choose_two_mul_lucas_fib_sq (n : ℕ) (r s t : ℤ) :
    10 * ∑ k ∈ Finset.Icc 0 (n / 2),
        (n.choose (2 * k) : ℤ) * Int.lucas (2 * (k : ℤ) + r) *
          Int.fib (2 * (k : ℤ) + s) * Int.fib (2 * (k : ℤ) + t) =
      2 ^ n * (Int.lucas (2 * (n : ℤ) + s + r + t) +
          (-1 : ℤ) ^ n * Int.lucas ((n : ℤ) + s + r + t)) +
        (r.negOnePow : ℤ) * (Int.lucas (2 * (n : ℤ) + s + t - r) +
          ((s + t - r).negOnePow : ℤ) * Int.lucas ((n : ℤ) - s - t + r)) -
        (t.negOnePow : ℤ) * Int.lucas (s - t) *
          (Int.lucas (2 * (n : ℤ) + r) + (r.negOnePow : ℤ) * Int.lucas ((n : ℤ) - r)) := by
  calc
    10 * ∑ k ∈ Finset.Icc 0 (n / 2),
        (n.choose (2 * k) : ℤ) * Int.lucas (2 * (k : ℤ) + r) *
          Int.fib (2 * (k : ℤ) + s) * Int.fib (2 * (k : ℤ) + t)
      = 2 * ∑ k ∈ Finset.Icc 0 (n / 2),
          (n.choose (2 * k) : ℤ) *
            (Int.lucas (6 * (k : ℤ) + (r + s + t)) +
              (r.negOnePow : ℤ) * Int.lucas (2 * (k : ℤ) + (s + t - r)) +
              (-((t.negOnePow : ℤ) * Int.lucas (s - t))) * Int.lucas (2 * (k : ℤ) + r)) := by
          rw [show (10 : ℤ) = 2 * 5 by norm_num, mul_assoc, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          linear_combination (n.choose (2 * k) : ℤ) * five_mul_lucas_two_mul_add_fib_sq k r s t
    _ = 2 ^ n * (Int.lucas (2 * (n : ℤ) + s + r + t) +
            (-1 : ℤ) ^ n * Int.lucas ((n : ℤ) + s + r + t)) +
          (r.negOnePow : ℤ) * (Int.lucas (2 * (n : ℤ) + s + t - r) +
            ((s + t - r).negOnePow : ℤ) * Int.lucas ((n : ℤ) - s - t + r)) -
          (t.negOnePow : ℤ) * Int.lucas (s - t) *
            (Int.lucas (2 * (n : ℤ) + r) + (r.negOnePow : ℤ) * Int.lucas ((n : ℤ) - r)) := by
          rw [two_mul_sum_choose_linear, two_mul_sum_choose_lucas_six_add,
            two_mul_sum_choose_lucas_two_add_sub, two_mul_sum_choose_two_mul_intLucas_two_mul_add]
          ring

/-- Cubic even-index binomial summation identity for `L_{2k+r} * L_{2k+s} * F_{2k+t}`: for any
`n : ℕ` and `r s t : ℤ`,
`2 * ∑ k ∈ Finset.Icc 0 (n / 2), binom(n, 2k) L_{2k+r} L_{2k+s} F_{2k+t}` equals
`2^n (F_{2n+s+r+t} + (-1)^n F_{n+s+r+t}) + (-1)^r (F_{2n+s+t-r} - (-1)^{s+t-r} F_{n-s-t+r}) -`
`(-1)^t F_{s-t} (L_{2n+r} + (-1)^r L_{n-r})`. -/
theorem two_mul_sum_choose_two_mul_lucas_sq_fib (n : ℕ) (r s t : ℤ) :
    2 * ∑ k ∈ Finset.Icc 0 (n / 2),
        (n.choose (2 * k) : ℤ) * Int.lucas (2 * (k : ℤ) + r) *
          Int.lucas (2 * (k : ℤ) + s) * Int.fib (2 * (k : ℤ) + t) =
      2 ^ n * (Int.fib (2 * (n : ℤ) + s + r + t) +
          (-1 : ℤ) ^ n * Int.fib ((n : ℤ) + s + r + t)) +
        (r.negOnePow : ℤ) * (Int.fib (2 * (n : ℤ) + s + t - r) -
          ((s + t - r).negOnePow : ℤ) * Int.fib ((n : ℤ) - s - t + r)) -
        (t.negOnePow : ℤ) * Int.fib (s - t) *
          (Int.lucas (2 * (n : ℤ) + r) + (r.negOnePow : ℤ) * Int.lucas ((n : ℤ) - r)) := by
  calc
    2 * ∑ k ∈ Finset.Icc 0 (n / 2),
        (n.choose (2 * k) : ℤ) * Int.lucas (2 * (k : ℤ) + r) *
          Int.lucas (2 * (k : ℤ) + s) * Int.fib (2 * (k : ℤ) + t)
      = 2 * ∑ k ∈ Finset.Icc 0 (n / 2),
          (n.choose (2 * k) : ℤ) *
            (Int.fib (6 * (k : ℤ) + (r + s + t)) +
              (r.negOnePow : ℤ) * Int.fib (2 * (k : ℤ) + (s + t - r)) +
              (-((t.negOnePow : ℤ) * Int.fib (s - t))) * Int.lucas (2 * (k : ℤ) + r)) := by
          congr 1
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          linear_combination (n.choose (2 * k) : ℤ) * lucas_two_mul_add_sq_fib k r s t
    _ = 2 ^ n * (Int.fib (2 * (n : ℤ) + s + r + t) +
            (-1 : ℤ) ^ n * Int.fib ((n : ℤ) + s + r + t)) +
          (r.negOnePow : ℤ) * (Int.fib (2 * (n : ℤ) + s + t - r) -
            ((s + t - r).negOnePow : ℤ) * Int.fib ((n : ℤ) - s - t + r)) -
          (t.negOnePow : ℤ) * Int.fib (s - t) *
            (Int.lucas (2 * (n : ℤ) + r) + (r.negOnePow : ℤ) * Int.lucas ((n : ℤ) - r)) := by
          rw [two_mul_sum_choose_linear, two_mul_sum_choose_fib_six_add,
            two_mul_sum_choose_fib_two_add_sub, two_mul_sum_choose_two_mul_intLucas_two_mul_add]
          ring

/-- Cubic even-index binomial Lucas summation identity: for any `n : ℕ` and `r s t : ℤ`,
`2 * ∑ k ∈ Finset.Icc 0 (n / 2), binom(n, 2k) L_{2k+r} L_{2k+s} L_{2k+t}` equals
`2^n (L_{2n+s+r+t} + (-1)^n L_{n+s+r+t}) + (-1)^r (L_{2n+s+t-r} + (-1)^{s+t-r} L_{n-s-t+r}) +`
`(-1)^t L_{s-t} (L_{2n+r} + (-1)^r L_{n-r})`. -/
theorem two_mul_sum_choose_two_mul_lucas_cube (n : ℕ) (r s t : ℤ) :
    2 * ∑ k ∈ Finset.Icc 0 (n / 2),
        (n.choose (2 * k) : ℤ) * Int.lucas (2 * (k : ℤ) + r) *
          Int.lucas (2 * (k : ℤ) + s) * Int.lucas (2 * (k : ℤ) + t) =
      2 ^ n * (Int.lucas (2 * (n : ℤ) + s + r + t) +
          (-1 : ℤ) ^ n * Int.lucas ((n : ℤ) + s + r + t)) +
        (r.negOnePow : ℤ) * (Int.lucas (2 * (n : ℤ) + s + t - r) +
          ((s + t - r).negOnePow : ℤ) * Int.lucas ((n : ℤ) - s - t + r)) +
        (t.negOnePow : ℤ) * Int.lucas (s - t) *
          (Int.lucas (2 * (n : ℤ) + r) + (r.negOnePow : ℤ) * Int.lucas ((n : ℤ) - r)) := by
  calc
    2 * ∑ k ∈ Finset.Icc 0 (n / 2),
        (n.choose (2 * k) : ℤ) * Int.lucas (2 * (k : ℤ) + r) *
          Int.lucas (2 * (k : ℤ) + s) * Int.lucas (2 * (k : ℤ) + t)
      = 2 * ∑ k ∈ Finset.Icc 0 (n / 2),
          (n.choose (2 * k) : ℤ) *
            (Int.lucas (6 * (k : ℤ) + (r + s + t)) +
              (r.negOnePow : ℤ) * Int.lucas (2 * (k : ℤ) + (s + t - r)) +
              ((t.negOnePow : ℤ) * Int.lucas (s - t)) * Int.lucas (2 * (k : ℤ) + r)) := by
          congr 1
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          linear_combination (n.choose (2 * k) : ℤ) * lucas_two_mul_add_cube k r s t
    _ = 2 ^ n * (Int.lucas (2 * (n : ℤ) + s + r + t) +
            (-1 : ℤ) ^ n * Int.lucas ((n : ℤ) + s + r + t)) +
          (r.negOnePow : ℤ) * (Int.lucas (2 * (n : ℤ) + s + t - r) +
            ((s + t - r).negOnePow : ℤ) * Int.lucas ((n : ℤ) - s - t + r)) +
          (t.negOnePow : ℤ) * Int.lucas (s - t) *
            (Int.lucas (2 * (n : ℤ) + r) + (r.negOnePow : ℤ) * Int.lucas ((n : ℤ) - r)) := by
          rw [two_mul_sum_choose_linear, two_mul_sum_choose_lucas_six_add,
            two_mul_sum_choose_lucas_two_add_sub, two_mul_sum_choose_two_mul_intLucas_two_mul_add]

end Papers.arxiv_2210_12159
