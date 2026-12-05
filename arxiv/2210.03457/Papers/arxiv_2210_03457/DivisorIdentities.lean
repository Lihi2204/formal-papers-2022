module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Archit Agarwal, Subhash Chand Bhoria,
   Pramod Eyyunni, Bibekananda Maji, "Bressoud-Subbarao type weighted partition identities for a
   generalized divisor function", arXiv:2210.03457, https://arxiv.org/abs/2210.03457. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_03457.BressoudSubbarao

import Papers.arxiv_2210_03457.WeightedPartitions
import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-!
# Interval-Sum Divisor Identities and Two-Part-Size Partition Analogue

This module formalizes under standard Lean axioms the interval-sum weighted partition identity
for the generalized divisor function $\sigma_{k,c}(n)$, its $k = 0, c = 1$ reduction, the signed
distinct-partition formula for the number $p^{(2)}(n)$ of partitions of $n$ into two distinct
part sizes, and the exact $k = 0$ discrepancy analysis from Sections 2–3 of Agarwal, Bhoria,
Eyyunni, and Maji (`arXiv:2210.03457v1`):

- **Interval-sum generalized divisor identities (`Papers.arxiv_2210_03457`)**:
  Establishes in Lean with standard axioms that for all $n \in \mathbb{N}$ and all $k, c \in
  \mathbb{C}$ (with no restriction on $\mathrm{Re}(k)$),
  $$\sum_{\pi \in \mathcal{D}(n)} (-1)^{\#(\pi) - 1} \sum_{j=1}^{s(\pi)} j^k c^j
    = \sum_{\substack{\pi \in \mathcal{P}(n) \\ \nu_d(\pi) \ge 2}}
        \sum_{j=0}^{\nu_d(\pi) - 1} (-1)^j \binom{\nu_d(\pi) - 1}{j}
          (\ell(\pi) - j)^k c^{\ell(\pi) - j}
      + \sigma_{k,c}(n),$$
  together with its natural-exponent counterpart over arbitrary commutative rings and the vanishing
  of the $\nu_d(\pi) \ge 2$ double sum at $k = 0, c = 1$.
- **Analogue of the Bressoud–Subbarao divisor-count identity for $p^{(2)}(n)$
  (`Papers.arxiv_2210_03457`)**:
  Combines the $k = c = 1$ interval-sum identity with the $z = c = 1$ Bressoud–Subbarao sum-of-
  divisors identity and polynomial finite-difference vanishing to prove
  $$p^{(2)}(n)
    = \sum_{\pi \in \mathcal{D}(n)} (-1)^{\#(\pi)} s(\pi)\bigl(\ell(\pi) - s(\pi)\bigr)$$
  for all $n \in \mathbb{N}$, in both integer-subtraction and cast natural-subtraction forms.
- **Exact $k = 0$ discrepancy formula, $n = 5$ counterexamples, and $n = 6$ benchmarks
  (`Papers.arxiv_2210_03457`)**:
  Proves that for every $n \ge 1$ and $c \in \mathbb{C}$, the difference between the literal
  left-hand side and the unfiltered right-hand side of the smallest-part complex-power identity at
  $k = 0$ equals $\sum_{\pi \in \mathcal{D}(n)} (-1)^{\#(\pi) - 1}$, derives non-degenerate
  three-partition counterexamples at $n = 5$ ($c = 2$ and $c = 1$), and verifies concrete numerical
  evaluations at $n = 6$.

## Main declarations

- `Papers.arxiv_2210_03457.sum_distincts_Icc_cpow_mul_pow_eq`,
  `Papers.arxiv_2210_03457.sum_distincts_Icc_pow_mul_pow_eq`,
  `Papers.arxiv_2210_03457.sum_filter_two_le_numDistinctParts_zero_eq_zero`:
  unconditional complex-exponent and commutative-ring interval-sum weighted partition identities
  for $\sigma_{k,c}(n)$ and the $k = 0, c = 1$ vanishing reduction.
- `Papers.arxiv_2210_03457.card_distinctPartSizes_two_eq_sum_distincts`,
  `Papers.arxiv_2210_03457.card_distinctPartSizes_two_eq_sum_distincts_sub`:
  signed distinct-partition representations of
  $p^{(2)}(n) = |\{\pi \in \mathcal{P}(n) : \nu_d(\pi) = 2\}|$.
- `Papers.arxiv_2210_03457.sum_distincts_pow_smallestPart_sub_unfiltered_zero_eq`,
  `Papers.arxiv_2210_03457.d_on_agl_counterexample_five`,
  `Papers.arxiv_2210_03457.ffw_exponent_zero_counterexample_five`,
  `Papers.arxiv_2210_03457.acem_and_analogue_six_witness`:
  exact $k = 0$ discrepancy formula, multi-partition counterexamples at $n = 5$, and concrete
  benchmark evaluations at $n = 6$.

## Source correspondence

Source file: `main.tex` (`arXiv:2210.03457v1`):

- Theorem  (Equation , via Equations
  , , , and
  ):
  `Papers.arxiv_2210_03457.sum_distincts_Icc_cpow_mul_pow_eq`,
  `Papers.arxiv_2210_03457.sum_distincts_Icc_pow_mul_pow_eq`,
  `Papers.arxiv_2210_03457.acem_and_analogue_six_witness`.
- Equation  ($k = 0, c = 1$ reduction remark following Theorem
  ):
  `Papers.arxiv_2210_03457.sum_filter_two_le_numDistinctParts_zero_eq_zero`.
- Corollary  (Equation , via Equations
  , , , and ):
  `Papers.arxiv_2210_03457.card_distinctPartSizes_two_eq_sum_distincts`,
  `Papers.arxiv_2210_03457.card_distinctPartSizes_two_eq_sum_distincts_sub`.
- Theorem  (Equation ) and Corollary
   (Equation ) boundary analysis at $k = 0$:
  `Papers.arxiv_2210_03457.sum_distincts_pow_smallestPart_sub_unfiltered_zero_eq`,
  `Papers.arxiv_2210_03457.d_on_agl_counterexample_five`,
  `Papers.arxiv_2210_03457.ffw_exponent_zero_counterexample_five`.

## Formalization Notes

Statement discrepancies and formalization notes:

- Unlike , where the $j = \nu_d(\pi)$
  summand can have zero base $\ell(\pi) - \nu_d(\pi) = 0$, every summand
  $0 \le j \le \nu_d(\pi) - 1$ in Theorem  satisfies
  $\ell(\pi) - j \ge 1$ because $\nu_d(\pi) \le \ell(\pi)$. Thus  holds
  unconditionally for all $n \in \mathbb{N}$ (including $n = 0$, where both sides vanish) and all
  $k, c \in \mathbb{C}$ (`Papers.arxiv_2210_03457.sum_distincts_Icc_cpow_mul_pow_eq`), and
  Corollary , stated in the source for
  positive integers $n$, likewise holds at $n = 0$
  (`Papers.arxiv_2210_03457.card_distinctPartSizes_two_eq_sum_distincts`).
- For  and  at $k = 0$ under $0^0 = 1$, the difference between the literal
  left-hand side and the unfiltered right-hand side over $0 \le j \le \nu_d(\pi)$ equals
  $\sum_{\pi \in \mathcal{D}(n)} (-1)^{\#(\pi) - 1}$ for every $n \ge 1$ and $c \in \mathbb{C}$
  (`Papers.arxiv_2210_03457.sum_distincts_pow_smallestPart_sub_unfiltered_zero_eq`), which
  evaluates to $-1 \ne 0$ at $n = 5$ (`Papers.arxiv_2210_03457.d_on_agl_counterexample_five`,
  `Papers.arxiv_2210_03457.ffw_exponent_zero_counterexample_five`).
-/

public section

namespace Papers.arxiv_2210_03457

open Nat.Partition
open scoped Finset Polynomial

/-! ### Section 1: Interval-Sum Weighted Partition Identities for the Generalized Divisor Function
-/

/-- **Interval-sum natural-power and geometric weighted partition identity**: over any commutative
ring `R`, for all natural numbers `n, k : ℕ` (including `n = 0` and `k = 0`) and any `c : R`,
$$\sum_{\pi \in \mathcal{D}(n)} (-1)^{\#(\pi) - 1} \sum_{j=1}^{s(\pi)} j^k c^j
  = \sum_{\substack{\pi \in \mathcal{P}(n) \\ \nu_d(\pi) \ge 2}}
      \sum_{j=0}^{\nu_d(\pi) - 1} (-1)^j \binom{\nu_d(\pi) - 1}{j}
        (\ell(\pi) - j)^k c^{\ell(\pi) - j}
    + \sum_{d \mid n} d^k c^d.$$ -/
theorem sum_distincts_Icc_pow_mul_pow_eq {R : Type*} [CommRing R] (n k : ℕ) (c : R) :
    ∑ p ∈ distincts n,
        (-1 : R) ^ (p.parts.card - 1) *
          ∑ j ∈ Finset.Icc 1 p.smallestPart, (j : R) ^ k * c ^ j =
      (∑ p ∈ Finset.univ.filter (fun p : n.Partition ↦ 2 ≤ p.numDistinctParts),
        ∑ j ∈ Finset.range p.numDistinctParts,
          (-1 : R) ^ j * ((p.numDistinctParts - 1).choose j : R) *
            ((p.largestPart - j : ℕ) : R) ^ k * c ^ (p.largestPart - j)) +
        ∑ d ∈ n.divisors, (d : R) ^ k * c ^ d := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have h := sum_distincts_Icc_smallestPart_apply_eq (fun m : ℕ ↦ (m : R) ^ k * c ^ m) hn
    simp only [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_mul,
      Int.cast_natCast] at h
    exact h.trans (congrArg (· + _)
      (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring))

/-- **Interval-sum complex-power weighted partition identity for the generalized divisor function**:
for all `n : ℕ` and all `k c : ℂ` (with no restriction on `k.re`),
$$\sum_{\pi \in \mathcal{D}(n)} (-1)^{\#(\pi) - 1} \sum_{j=1}^{s(\pi)} j^k c^j
  = \sum_{\substack{\pi \in \mathcal{P}(n) \\ \nu_d(\pi) \ge 2}}
      \sum_{j=0}^{\nu_d(\pi) - 1} (-1)^j \binom{\nu_d(\pi) - 1}{j}
        (\ell(\pi) - j)^k c^{\ell(\pi) - j}
    + \sigma_{k,c}(n).$$ -/
theorem sum_distincts_Icc_cpow_mul_pow_eq (n : ℕ) (k c : ℂ) :
    ∑ p ∈ distincts n,
        (-1 : ℂ) ^ (p.parts.card - 1) *
          ∑ j ∈ Finset.Icc 1 p.smallestPart, (j : ℂ) ^ k * c ^ j =
      (∑ p ∈ Finset.univ.filter (fun p : n.Partition ↦ 2 ≤ p.numDistinctParts),
        ∑ j ∈ Finset.range p.numDistinctParts,
          (-1 : ℂ) ^ j * (((p.numDistinctParts - 1).choose j : ℕ) : ℂ) *
            ((p.largestPart - j : ℕ) : ℂ) ^ k * c ^ (p.largestPart - j)) +
        generalizedDivisorSum k c n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [generalizedDivisorSum_def]
    have h := sum_distincts_Icc_smallestPart_apply_eq (fun m : ℕ ↦ (m : ℂ) ^ k * c ^ m) hn
    simp only [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_mul,
      Int.cast_natCast] at h
    exact h.trans (congrArg (· + _)
      (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring))

/-- **Vanishing of the $\nu_d(\pi) \ge 2$ alternating binomial sum at $k = 0, c = 1$**: over any
commutative ring `R` and for any `n : ℕ`, the double sum over partitions with at least two distinct
part sizes in `sum_distincts_Icc_cpow_mul_pow_eq` and `sum_distincts_Icc_pow_mul_pow_eq` vanishes
identically when specialized to $k = 0$ and $c = 1$, reducing the identity to the divisor-count
formula $\sum_{\pi \in \mathcal{D}(n)} (-1)^{\#(\pi) - 1} s(\pi) = d(n)$. -/
theorem sum_filter_two_le_numDistinctParts_zero_eq_zero {R : Type*} [CommRing R] (n : ℕ) :
    ∑ p ∈ Finset.univ.filter (fun p : n.Partition ↦ 2 ≤ p.numDistinctParts),
      ∑ j ∈ Finset.range p.numDistinctParts,
        (-1 : R) ^ j * ((p.numDistinctParts - 1).choose j : R) = 0 := by
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  have hv2 : 2 ≤ p.numDistinctParts := (Finset.mem_filter.mp hp).2
  have hv_eq : p.numDistinctParts = (p.numDistinctParts - 1) + 1 := by omega
  have hdeg : (1 : R[X]).natDegree < p.numDistinctParts - 1 := by
    rw [Polynomial.natDegree_one]; omega
  rw [hv_eq]
  refine Eq.trans ?_ (Polynomial.sum_neg_one_pow_choose_mul_eval_of_natDegree_lt hdeg)
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [Nat.add_sub_cancel, Polynomial.eval_one, mul_one]

/-! ### Section 2: Weighted Partition Representation of Two-Part-Size Partitions -/

/-- **Weighted distinct-partition identity for $p^{(2)}(n)$**: for every `n : ℕ`, the number of
partitions of `n` having two distinct part sizes equals
$$\sum_{\pi \in \mathcal{D}(n)} (-1)^{\#(\pi)} s(\pi)\bigl(\ell(\pi) - s(\pi)\bigr).$$ -/
theorem card_distinctPartSizes_two_eq_sum_distincts (n : ℕ) :
    ((distinctPartSizes n 2).card : ℤ) =
      ∑ p ∈ distincts n,
        (-1 : ℤ) ^ p.parts.card * (p.smallestPart : ℤ) *
          ((p.largestPart : ℤ) - (p.smallestPart : ℤ)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [distinctPartSizes_def]
  · have hk1 := sum_distincts_Icc_pow_mul_pow_eq (R := ℤ) n 1 1
    simp only [pow_one, one_pow, mul_one] at hk1
    have hz1 := sum_distincts_pow_eq_sigma 1 hn
    rw [ArithmeticFunction.sigma_apply, Nat.cast_sum] at hz1
    simp only [pow_one] at hz1
    have hdiff :
        ∑ p ∈ distincts n,
            (-1 : ℤ) ^ p.parts.card * (p.smallestPart : ℤ) *
              ((p.largestPart : ℤ) - (p.smallestPart : ℤ)) =
          (∑ p ∈ distincts n,
              (-1 : ℤ) ^ (p.parts.card - 1) * ∑ j ∈ Finset.Icc 1 p.smallestPart, (j : ℤ)) -
            ∑ p ∈ distincts n,
              (-1 : ℤ) ^ (p.parts.card - 1) *
                ∑ j ∈ Finset.Icc 1 p.smallestPart,
                  ((p.largestPart - p.smallestPart + j : ℕ) : ℤ) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have hcard_pos : 1 ≤ p.parts.card :=
        Multiset.card_pos_iff_exists_mem.mpr ⟨p.smallestPart, smallestPart_mem_parts hn p⟩
      have hpow : (-1 : ℤ) ^ p.parts.card = -((-1 : ℤ) ^ (p.parts.card - 1)) := by
        conv_lhs => rw [← Nat.sub_add_cancel hcard_pos, pow_succ]
        ring
      have hle := p.smallestPart_le_largestPart
      have hinner :
          (∑ j ∈ Finset.Icc 1 p.smallestPart, (j : ℤ)) -
              ∑ j ∈ Finset.Icc 1 p.smallestPart,
                ((p.largestPart - p.smallestPart + j : ℕ) : ℤ) =
            -(p.smallestPart : ℤ) * ((p.largestPart : ℤ) - (p.smallestPart : ℤ)) := by
        rw [← Finset.sum_sub_distrib]
        have hconst :
            ∑ j ∈ Finset.Icc 1 p.smallestPart,
                ((j : ℤ) - ((p.largestPart - p.smallestPart + j : ℕ) : ℤ)) =
              ∑ _j ∈ Finset.Icc 1 p.smallestPart,
                -((p.largestPart : ℤ) - (p.smallestPart : ℤ)) :=
          Finset.sum_congr rfl fun j _ ↦ by
            rw [Nat.cast_add, Nat.cast_sub hle]; ring
        rw [hconst, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
        ring
      rw [← mul_sub, hinner, hpow]; ring
    have hdouble :
        ∑ p ∈ distincts n,
            (-1 : ℤ) ^ p.parts.card * (p.smallestPart : ℤ) *
              ((p.largestPart : ℤ) - (p.smallestPart : ℤ)) =
          ∑ p ∈ Finset.univ.filter (fun p : n.Partition ↦ 2 ≤ p.numDistinctParts),
            ∑ j ∈ Finset.range p.numDistinctParts,
              (-1 : ℤ) ^ j * ((p.numDistinctParts - 1).choose j : ℤ) *
                ((p.largestPart - j : ℕ) : ℤ) := by
      rw [hdiff, hk1, hz1, add_sub_cancel_right]
    rw [hdouble, ← Finset.sum_filter_add_sum_filter_not
      (Finset.univ.filter (fun p : n.Partition ↦ 2 ≤ p.numDistinctParts))
      (fun p : n.Partition ↦ p.numDistinctParts = 2)]
    have hfilt2 :
        (Finset.univ.filter (fun p : n.Partition ↦ 2 ≤ p.numDistinctParts)).filter
            (fun p : n.Partition ↦ p.numDistinctParts = 2) = distinctPartSizes n 2 := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_distinctPartSizes]
      omega
    have h2 :
        ∑ p ∈ distinctPartSizes n 2,
            ∑ j ∈ Finset.range p.numDistinctParts,
              (-1 : ℤ) ^ j * ((p.numDistinctParts - 1).choose j : ℤ) *
                ((p.largestPart - j : ℕ) : ℤ) =
          ((distinctPartSizes n 2).card : ℤ) := by
      have hinner : ∀ p ∈ distinctPartSizes n 2,
          ∑ j ∈ Finset.range p.numDistinctParts,
            (-1 : ℤ) ^ j * ((p.numDistinctParts - 1).choose j : ℤ) *
              ((p.largestPart - j : ℕ) : ℤ) = 1 := fun p hp ↦ by
        have hv2 : p.numDistinctParts = 2 := mem_distinctPartSizes.mp hp
        have hℓ2 : 2 ≤ p.largestPart := hv2 ▸ numDistinctParts_le_largestPart p
        rw [hv2, Finset.sum_range_succ, Finset.sum_range_one]
        simp only [pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, tsub_zero, pow_one,
          Nat.choose_self, Nat.cast_sub (by omega : 1 ≤ p.largestPart)]
        ring
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hge3 :
        ∑ p ∈ (Finset.univ.filter (fun p : n.Partition ↦ 2 ≤ p.numDistinctParts)).filter
              (fun p : n.Partition ↦ ¬ p.numDistinctParts = 2),
            ∑ j ∈ Finset.range p.numDistinctParts,
              (-1 : ℤ) ^ j * ((p.numDistinctParts - 1).choose j : ℤ) *
                ((p.largestPart - j : ℕ) : ℤ) = 0 := by
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      have hv_le := numDistinctParts_le_largestPart p
      have hv_eq : p.numDistinctParts = (p.numDistinctParts - 1) + 1 := by omega
      have hdeg : (Polynomial.X : ℤ[X]).natDegree < p.numDistinctParts - 1 := by
        rw [Polynomial.natDegree_X]; omega
      rw [hv_eq]
      refine Eq.trans ?_
        (Polynomial.sum_neg_one_pow_choose_mul_eval_sub_of_natDegree_lt hdeg (p.largestPart : ℤ))
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_le : j ≤ p.largestPart := by
        have := Finset.mem_range.mp hj; omega
      rw [Nat.add_sub_cancel, Nat.cast_sub hj_le, Polynomial.eval_X]
    rw [hfilt2, h2, hge3, add_zero]

/-- Natural-subtraction cast form of `card_distinctPartSizes_two_eq_sum_distincts`: since
`p.smallestPart ≤ p.largestPart` for every partition `p`, the factor `p.largestPart -
p.smallestPart` may be computed in `ℕ` before casting to `ℤ`. -/
theorem card_distinctPartSizes_two_eq_sum_distincts_sub (n : ℕ) :
    ((distinctPartSizes n 2).card : ℤ) =
      ∑ p ∈ distincts n,
        (-1 : ℤ) ^ p.parts.card * (p.smallestPart : ℤ) *
          ((p.largestPart - p.smallestPart : ℕ) : ℤ) := by
  rw [card_distinctPartSizes_two_eq_sum_distincts]
  exact Finset.sum_congr rfl fun p _ ↦ by rw [Nat.cast_sub p.smallestPart_le_largestPart]

/-! ### Section 3: Exact $k = 0$ Discrepancy Formula, $n = 5$ Counterexamples, and $n = 6$
Benchmarks -/

/-- **Exact $k = 0$ discrepancy formula for the unfiltered smallest-part complex-power identity**:
for every positive integer `n` and every `c : ℂ`, the literal left-hand side of
`sum_distincts_smallestPart_cpow_mul_pow_eq` at `k = 0` minus its unfiltered right-hand side over
`j ∈ Finset.range (p.numDistinctParts + 1)` equals $\sum_{\pi \in \mathcal{D}(n)} (-1)^{\#(\pi) -
1}$ (independently of `c`), because the `j = p.largestPart` boundary terms when `p.largestPart =
p.numDistinctParts` evaluate `0 ^ 0 = 1`. -/
theorem sum_distincts_pow_smallestPart_sub_unfiltered_zero_eq {n : ℕ} (hn : 0 < n) (c : ℂ) :
    (∑ p ∈ distincts n,
        (-1 : ℂ) ^ (p.parts.card - 1) * (p.smallestPart : ℂ) ^ (0 : ℂ) * c ^ p.smallestPart) -
      (∑ p : n.Partition,
        ∑ j ∈ Finset.range (p.numDistinctParts + 1),
          (-1 : ℂ) ^ j * (p.numDistinctParts.choose j : ℂ) *
            ((p.largestPart - j : ℕ) : ℂ) ^ (0 : ℂ) * c ^ (p.largestPart - j)) =
      ∑ p ∈ distincts n, (-1 : ℂ) ^ (p.parts.card - 1) := by
  have hagl := sum_distincts_pow_smallestPart_sub_one_eq c hn
  have hlhs :
      ∑ p ∈ distincts n,
          (-1 : ℂ) ^ (p.parts.card - 1) * (p.smallestPart : ℂ) ^ (0 : ℂ) * c ^ p.smallestPart =
        (∑ p ∈ distincts n, (-1 : ℂ) ^ (p.parts.card - 1) * (c ^ p.smallestPart - 1)) +
          ∑ p ∈ distincts n, (-1 : ℂ) ^ (p.parts.card - 1) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Complex.cpow_zero]; ring
  have hrhs :
      ∑ p : n.Partition,
          ∑ j ∈ Finset.range (p.numDistinctParts + 1),
            (-1 : ℂ) ^ j * (p.numDistinctParts.choose j : ℂ) *
              ((p.largestPart - j : ℕ) : ℂ) ^ (0 : ℂ) * c ^ (p.largestPart - j) =
        ∑ p : n.Partition,
          c ^ (p.largestPart - p.numDistinctParts) * (c - 1) ^ p.numDistinctParts := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hv_le := numDistinctParts_le_largestPart p
    have hbin : (c - 1) ^ p.numDistinctParts = ((-1 : ℂ) + c) ^ p.numDistinctParts := by ring
    rw [hbin, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ p.numDistinctParts := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hexp : p.largestPart - p.numDistinctParts + (p.numDistinctParts - j) =
        p.largestPart - j := by omega
    rw [Complex.cpow_zero, mul_one]
    calc (-1 : ℂ) ^ j * (p.numDistinctParts.choose j : ℂ) * c ^ (p.largestPart - j)
        = (-1 : ℂ) ^ j * (p.numDistinctParts.choose j : ℂ) *
            (c ^ (p.largestPart - p.numDistinctParts) * c ^ (p.numDistinctParts - j)) := by
          rw [← pow_add, hexp]
      _ = c ^ (p.largestPart - p.numDistinctParts) *
            ((-1 : ℂ) ^ j * c ^ (p.numDistinctParts - j) *
              (p.numDistinctParts.choose j : ℂ)) := by ring
  rw [hlhs, hrhs, hagl, add_sub_cancel_left]

section Benchmarks

private def distinctSubsets (n : ℕ) : Finset (Finset ℕ) :=
  (Finset.Icc 1 n).powerset.filter fun S ↦ ∑ x ∈ S, x = n

private theorem sum_distincts_eq_sum_distinctSubsets {M : Type*} [AddCommMonoid M] (n : ℕ)
    (F : ℕ → ℕ → ℕ → M) :
    ∑ p ∈ distincts n, F p.parts.card p.smallestPart p.largestPart =
      ∑ S ∈ distinctSubsets n, F S.card (S.min.getD 0) (S.max.getD 0) := by
  refine Finset.sum_bij (fun p _ ↦ p.parts.toFinset) ?_ ?_ ?_ ?_
  · intro p hp
    rw [distincts, Finset.mem_filter] at hp
    simp only [distinctSubsets, Finset.mem_filter, Finset.mem_powerset, Finset.subset_iff,
      Finset.mem_Icc, Multiset.mem_toFinset]
    refine ⟨fun a ha ↦ ⟨p.parts_pos ha, p.le_of_mem_parts ha⟩, ?_⟩
    rw [Finset.sum_eq_multiset_sum, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hp.2,
      Multiset.map_id', p.parts_sum]
  · intro p₁ hp₁ p₂ hp₂ heq
    rw [distincts, Finset.mem_filter] at hp₁ hp₂
    apply Nat.Partition.ext
    have hval := congrArg Finset.val heq
    rwa [Multiset.toFinset_val, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hp₁.2,
      Multiset.dedup_eq_self.mpr hp₂.2] at hval
  · intro S hS
    simp only [distinctSubsets, Finset.mem_filter, Finset.mem_powerset, Finset.subset_iff,
      Finset.mem_Icc] at hS
    let p : n.Partition :=
      { parts := S.val
        parts_pos := fun ha ↦ (hS.1 ha).1
        parts_sum := by have := hS.2; rwa [Finset.sum_eq_multiset_sum, Multiset.map_id'] at this }
    exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, S.nodup⟩, S.val_toFinset⟩
  · intro p hp
    rw [distincts, Finset.mem_filter] at hp
    rw [← Multiset.toFinset_card_of_nodup hp.2, smallestPart_def, largestPart_def]

private theorem card_distincts_five : (distincts 5).card = 3 := by
  have h := sum_distincts_eq_sum_distinctSubsets 5 (fun _ _ _ ↦ (1 : ℕ))
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at h
  rw [h]; decide

private theorem sum_distincts_five_neg_one_pow :
    ∑ p ∈ distincts 5, (-1 : ℂ) ^ (p.parts.card - 1) = -1 := by
  have hz : ∑ p ∈ distincts 5, (-1 : ℤ) ^ (p.parts.card - 1) = -1 := by
    rw [sum_distincts_eq_sum_distinctSubsets 5 (fun c _ _ ↦ (-1 : ℤ) ^ (c - 1))]; decide
  have hcast := congrArg (Int.cast : ℤ → ℂ) hz
  simpa only [Int.cast_sum, Int.cast_pow, Int.cast_neg, Int.cast_one] using hcast

/-- **Non-degenerate multi-partition counterexample at $n = 5, k = 0, c = 2$**: at `n = 5` (where
`distincts 5` has `3` partitions: `{5}`, `{4, 1}`, and `{3, 2}`), the literal left-hand side of
`sum_distincts_smallestPart_cpow_mul_pow_eq` at `k = 0, c = 2` equals `26`, whereas the unfiltered
right-hand side over `j ∈ Finset.range (p.numDistinctParts + 1)` equals `27`, differing by
$\sum_{\pi \in \mathcal{D}(5)} (-1)^{\#(\pi) - 1} = -1 \ne 0$. -/
theorem d_on_agl_counterexample_five :
    (distincts 5).card = 3 ∧
    (∑ p ∈ distincts 5, (-1 : ℂ) ^ (p.parts.card - 1) = -1) ∧
    (∑ p ∈ distincts 5,
      (-1 : ℂ) ^ (p.parts.card - 1) * (p.smallestPart : ℂ) ^ (0 : ℂ) *
        (2 : ℂ) ^ p.smallestPart = 26) ∧
    (∑ p : (5 : ℕ).Partition,
      ∑ j ∈ Finset.range (p.numDistinctParts + 1),
        (-1 : ℂ) ^ j * (p.numDistinctParts.choose j : ℂ) *
          ((p.largestPart - j : ℕ) : ℂ) ^ (0 : ℂ) * (2 : ℂ) ^ (p.largestPart - j) = 27) ∧
    (∑ p ∈ distincts 5,
      (-1 : ℂ) ^ (p.parts.card - 1) * (p.smallestPart : ℂ) ^ (0 : ℂ) *
        (2 : ℂ) ^ p.smallestPart ≠
    ∑ p : (5 : ℕ).Partition,
      ∑ j ∈ Finset.range (p.numDistinctParts + 1),
        (-1 : ℂ) ^ j * (p.numDistinctParts.choose j : ℂ) *
          ((p.largestPart - j : ℕ) : ℂ) ^ (0 : ℂ) * (2 : ℂ) ^ (p.largestPart - j)) := by
  have hlhs :
      ∑ p ∈ distincts 5,
          (-1 : ℂ) ^ (p.parts.card - 1) * (p.smallestPart : ℂ) ^ (0 : ℂ) *
            (2 : ℂ) ^ p.smallestPart = 26 := by
    have hz : ∑ p ∈ distincts 5, (-1 : ℤ) ^ (p.parts.card - 1) * (2 : ℤ) ^ p.smallestPart = 26 := by
      rw [sum_distincts_eq_sum_distinctSubsets 5 (fun c s _ ↦ (-1 : ℤ) ^ (c - 1) * (2 : ℤ) ^ s)]
      decide
    have hcast := congrArg (Int.cast : ℤ → ℂ) hz
    simp only [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
      Int.cast_ofNat] at hcast
    simpa only [Complex.cpow_zero, mul_one] using hcast
  have hdisc := sum_distincts_pow_smallestPart_sub_unfiltered_zero_eq (by omega : 0 < 5) (2 : ℂ)
  rw [hlhs, sum_distincts_five_neg_one_pow] at hdisc
  have hrhs :
      ∑ p : (5 : ℕ).Partition,
          ∑ j ∈ Finset.range (p.numDistinctParts + 1),
            (-1 : ℂ) ^ j * (p.numDistinctParts.choose j : ℂ) *
              ((p.largestPart - j : ℕ) : ℂ) ^ (0 : ℂ) * (2 : ℂ) ^ (p.largestPart - j) = 27 := by
    linear_combination -hdisc
  exact ⟨card_distincts_five, sum_distincts_five_neg_one_pow, hlhs, hrhs, by
    rw [hlhs, hrhs]; norm_num⟩

/-- **Non-degenerate multi-partition counterexample at $n = 5, k = 0, c = 1$**: at `n = 5` and
`k = 0`, the literal left-hand side of `sum_distincts_smallestPart_cpow_eq` evaluates to `-1` over
the three distinct-parts partitions of `5`, whereas the unfiltered right-hand side evaluates to `0`,
so `-1 ≠ 0`. -/
theorem ffw_exponent_zero_counterexample_five :
    (distincts 5).card = 3 ∧
    (∑ p ∈ distincts 5, (-1 : ℂ) ^ (p.parts.card - 1) * (p.smallestPart : ℂ) ^ (0 : ℂ) = -1) ∧
    (∑ p : (5 : ℕ).Partition,
      ∑ j ∈ Finset.range (p.numDistinctParts + 1),
        (-1 : ℂ) ^ j * (p.numDistinctParts.choose j : ℂ) *
          ((p.largestPart - j : ℕ) : ℂ) ^ (0 : ℂ) = 0) ∧
    (∑ p ∈ distincts 5, (-1 : ℂ) ^ (p.parts.card - 1) * (p.smallestPart : ℂ) ^ (0 : ℂ) ≠
    ∑ p : (5 : ℕ).Partition,
      ∑ j ∈ Finset.range (p.numDistinctParts + 1),
        (-1 : ℂ) ^ j * (p.numDistinctParts.choose j : ℂ) *
          ((p.largestPart - j : ℕ) : ℂ) ^ (0 : ℂ)) := by
  have hlhs :
      ∑ p ∈ distincts 5, (-1 : ℂ) ^ (p.parts.card - 1) * (p.smallestPart : ℂ) ^ (0 : ℂ) = -1 := by
    simpa only [Complex.cpow_zero, mul_one] using sum_distincts_five_neg_one_pow
  have hdisc := sum_distincts_pow_smallestPart_sub_unfiltered_zero_eq (by omega : 0 < 5) (1 : ℂ)
  simp only [one_pow, mul_one] at hdisc
  rw [hlhs, sum_distincts_five_neg_one_pow] at hdisc
  have hrhs :
      ∑ p : (5 : ℕ).Partition,
          ∑ j ∈ Finset.range (p.numDistinctParts + 1),
            (-1 : ℂ) ^ j * (p.numDistinctParts.choose j : ℂ) *
              ((p.largestPart - j : ℕ) : ℂ) ^ (0 : ℂ) = 0 := by
    linear_combination -hdisc
  exact ⟨card_distincts_five, hlhs, hrhs, by rw [hlhs, hrhs]; norm_num⟩

/-- Concrete benchmark evaluations at `n = 6` verifying `(distinctPartSizes 6 2).card = 6` (matching
the six partitions `5+1`, `4+2`, `4+1+1`, `3+1+1+1`, `2+2+1+1`, `2+1+1+1+1`), the signed
distinct-partition sum `6`, and the explicit term-by-term decomposition `632 = 214 + 418` of
`sum_distincts_Icc_cpow_mul_pow_eq 6 1 2`. -/
theorem acem_and_analogue_six_witness :
    (distinctPartSizes 6 2).card = 6 ∧
    (∑ p ∈ distincts 6,
      (-1 : ℤ) ^ p.parts.card * (p.smallestPart : ℤ) *
        ((p.largestPart : ℤ) - (p.smallestPart : ℤ)) = 6) ∧
    (∑ p ∈ distincts 6,
      (-1 : ℂ) ^ (p.parts.card - 1) *
        ∑ j ∈ Finset.Icc 1 p.smallestPart, (j : ℂ) ^ (1 : ℂ) * (2 : ℂ) ^ j = 632) ∧
    (∑ p ∈ Finset.univ.filter (fun p : (6 : ℕ).Partition ↦ 2 ≤ p.numDistinctParts),
      ∑ j ∈ Finset.range p.numDistinctParts,
        (-1 : ℂ) ^ j * (((p.numDistinctParts - 1).choose j : ℕ) : ℂ) *
          ((p.largestPart - j : ℕ) : ℂ) ^ (1 : ℂ) * (2 : ℂ) ^ (p.largestPart - j) = 214) ∧
    generalizedDivisorSum 1 2 6 = 418 := by
  have hsum_bs2 :
      ∑ p ∈ distincts 6,
          (-1 : ℤ) ^ p.parts.card * (p.smallestPart : ℤ) *
            ((p.largestPart : ℤ) - (p.smallestPart : ℤ)) = 6 := by
    rw [sum_distincts_eq_sum_distinctSubsets 6
      (fun c s ℓ ↦ (-1 : ℤ) ^ c * (s : ℤ) * ((ℓ : ℤ) - (s : ℤ)))]
    decide
  have hcard2 : (distinctPartSizes 6 2).card = 6 := by
    have hcast := card_distinctPartSizes_two_eq_sum_distincts 6
    rw [hsum_bs2] at hcast
    exact_mod_cast hcast
  have hlhs_acem :
      ∑ p ∈ distincts 6,
          (-1 : ℂ) ^ (p.parts.card - 1) *
            ∑ j ∈ Finset.Icc 1 p.smallestPart, (j : ℂ) ^ (1 : ℂ) * (2 : ℂ) ^ j = 632 := by
    have hz :
        ∑ p ∈ distincts 6,
            (-1 : ℤ) ^ (p.parts.card - 1) *
              ∑ j ∈ Finset.Icc 1 p.smallestPart, (j : ℤ) * (2 : ℤ) ^ j = 632 := by
      rw [sum_distincts_eq_sum_distinctSubsets 6
        (fun c s _ ↦ (-1 : ℤ) ^ (c - 1) * ∑ j ∈ Finset.Icc 1 s, (j : ℤ) * (2 : ℤ) ^ j)]
      decide
    have hcast := congrArg (Int.cast : ℤ → ℂ) hz
    simp only [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
      Int.cast_natCast, Int.cast_ofNat] at hcast
    simpa only [Complex.cpow_one] using hcast
  have hdiv6 : generalizedDivisorSum 1 2 6 = 418 :=
    bressoud_subbarao_six_witness.2.2.2.2.2.2.2.2
  have hacem := sum_distincts_Icc_cpow_mul_pow_eq 6 1 2
  rw [hlhs_acem, hdiv6] at hacem
  have hdouble_acem :
      ∑ p ∈ Finset.univ.filter (fun p : (6 : ℕ).Partition ↦ 2 ≤ p.numDistinctParts),
          ∑ j ∈ Finset.range p.numDistinctParts,
            (-1 : ℂ) ^ j * (((p.numDistinctParts - 1).choose j : ℕ) : ℂ) *
              ((p.largestPart - j : ℕ) : ℂ) ^ (1 : ℂ) * (2 : ℂ) ^ (p.largestPart - j) = 214 := by
    linear_combination -hacem
  exact ⟨hcard2, hsum_bs2, hlhs_acem, hdouble_acem, hdiv6⟩

end Benchmarks

end Papers.arxiv_2210_03457
