module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tewodros Amdeberhan, George E. Andrews,
   Cristina Ballantine, "Refinements of Beck-type partition identities", arXiv:2204.00105,
   https://arxiv.org/abs/2204.00105. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_00105.ModularPerimeter
public import Papers.arxiv_2204_00105.PerimeterBeck

import Mathlib.Algebra.BigOperators.NatAntidiagonal

/-!
# Generating Functions, Binomial Formulas, and Index Interpretation for Fixed-Perimeter Partitions

Formalizes the closed-form binomial sums, rational generating functions, signed-index Beck
interpretation, and cross-section specialization bridges for fixed-perimeter partition statistics
on `Nat.Partition`:

- **Section 4 binomial formulas**: closed forms for `sumOddWithPerimeterParts` ($g(M)$),
  `sumDistinctWithPerimeterParts` ($h(M)$), `cardOddExceptOneEvenWithPerimeter` ($g_1(M)$), and
  `cardDistinctExceptOneRepeatedWithPerimeter` ($h_1(M)$) via `PerimeterBeck` recurrences,
  `Nat.choose_succ_succ`, and `Nat.fib_succ_eq_sum_choose`.
- **Rational formal power series**: cleared-denominator (`* (1 - X - X ^ 2) ^ 2 = ...`) and
  `PowerSeries.invOfUnit ((1 - X - X ^ 2) ^ 2) 1` identities over any `[CommRing R]` for $g(M)$,
  $h(M)$, $g_1(M)$, $h_1(M)$, first differences of $g_1$ and $h_1$, the excess $g(M) - h(M)$,
  and the three Fibonacci series $F_M$, $M F_M$, and $\sum_{j=0}^M F_j F_{M-j}$.
- **Section 6 signed-index interpretation**: $(g(M) : \mathbb{Z}) - h(M) =
  \sum_{p \in \mathcal{G}(M)} \mathrm{partIndex}(p)$, its binomial sum, nonnegativity, and the
  concrete $M = 4$ witness exhibiting $(3, 1)$, $(3, 3)$, and $(1, 1, 1, 1)$.
- **Cross-section bridges and witness**: $r = 2$ identifications of `regularWithPerimeter`,
  `countRestrictedWithPerimeter`, and `modEqWithPerimeter` with `oddWithPerimeter` and
  `distinctWithPerimeter`, plus a joint intended-domain witness at `M = 5, r = 3, d = 2`.

## Main declarations

- **Binomial**: `Nat.Partition.sumOddWithPerimeterParts_eq_sum_choose`,
  `Nat.Partition.sumDistinctWithPerimeterParts_eq_sum_choose`,
  `Nat.Partition.cardOddExceptOneEvenWithPerimeter_eq_sum_choose`,
  `Nat.Partition.cardDistinctExceptOneRepeatedWithPerimeter_eq_sum_choose`.
- **Power series**: `Nat.Partition.powerSeries_sumOddWithPerimeterParts_mul_eq`,
  `Nat.Partition.powerSeries_sumOddWithPerimeterParts_eq`,
  `Nat.Partition.powerSeries_sumDistinctWithPerimeterParts_mul_eq`,
  `Nat.Partition.powerSeries_sumDistinctWithPerimeterParts_eq`,
  `Nat.Partition.powerSeries_cardOddExceptOneEvenWithPerimeter_mul_eq`,
  `Nat.Partition.powerSeries_cardOddExceptOneEvenWithPerimeter_eq`,
  `Nat.Partition.powerSeries_cardDistinctExceptOneRepeatedWithPerimeter_mul_eq`,
  `Nat.Partition.powerSeries_cardDistinctExceptOneRepeatedWithPerimeter_eq`,
  `Nat.Partition.powerSeries_cardOddExceptOneEven_eq_cardDistinctExceptOneRepeated`,
  `Nat.Partition.powerSeries_cardOddExceptOneEvenWithPerimeter_diff_mul_eq`,
  `Nat.Partition.powerSeries_cardOddExceptOneEvenWithPerimeter_diff_eq`,
  `Nat.Partition.powerSeries_cardOddExceptOneEvenWithPerimeter_diff_nat_eq`,
  `Nat.Partition.powerSeries_cardDistinctExceptOneRepeatedWithPerimeter_diff_mul_eq`,
  `Nat.Partition.powerSeries_cardDistinctExceptOneRepeatedWithPerimeter_diff_eq`,
  `Nat.Partition.powerSeries_cardDistinctExceptOneRepeatedWithPerimeter_diff_nat_eq`,
  `Nat.Partition.powerSeries_sumOddSubDistinctWithPerimeterParts_mul_eq`,
  `Nat.Partition.powerSeries_sumOddSubDistinctWithPerimeterParts_eq`,
  `Nat.Partition.powerSeries_sumOddSubDistinctWithPerimeterParts_nat_eq`,
  `Nat.Partition.powerSeries_fib_mul_eq`, `Nat.Partition.powerSeries_fib_eq_invOfUnit`,
  `Nat.Partition.powerSeries_fib_eq`, `Nat.Partition.powerSeries_mul_fib_mul_eq`,
  `Nat.Partition.powerSeries_mul_fib_eq`, `Nat.Partition.powerSeries_fib_conv_mul_eq`,
  `Nat.Partition.powerSeries_fib_conv_eq`.
- **Signed-index**: `Nat.Partition.sumOddWithPerimeterParts_sub_eq_sum_partIndex`,
  `Nat.Partition.sum_partIndex_oddWithPerimeter_eq_sum_choose`,
  `Nat.Partition.sum_partIndex_oddWithPerimeter_nonneg`,
  `Nat.Partition.partIndex_oddWithPerimeter_four_example`.
- **Bridges & witness**: `Nat.Partition.regularWithPerimeter_two_eq_oddWithPerimeter`,
  `Nat.Partition.countRestrictedWithPerimeter_two_eq_distinctWithPerimeter`,
  `Nat.Partition.modEqWithPerimeter_two_one_eq_oddWithPerimeter`,
  `Nat.Partition.perimeter_generating_joint_witness`.

## Source correspondence

Source: `main.tex` (Amdeberhan--Andrews--Ballantine):
- Sec. 1 `\label{T6}` (lines 121--123) and Unlabelled Corollary (lines 128--130):
  generating series for `g(M)`, `h(M)`, `g_1(M)`, `h_1(M)`, differences, and `g(M) - h(M)`.
- Sec. 4 `\label{A}` (line 246), `\label{B}` (line 261), line 280, and Remark (lines 313--315):
  binomial sum formulas and Fibonacci generating series.
- Sec. 6 `\label{T7}` (line 421), Ex. 3 (line 425), line 438, Remark (line 444):
  signed-index interpretation of `g(M) - h(M)`, binomial formula, nonnegativity, and `M = 4`.
-/

@[expose] public section

namespace Papers.arxiv_2204_00105

namespace Nat.Partition

open _root_.Nat.Partition
open Finset

private lemma beck_vals_1_2_4_5 :
    (sumOddWithPerimeterParts 1 = 1 ∧ sumOddWithPerimeterParts 2 = 2 ∧
      sumOddWithPerimeterParts 4 = 8 ∧ sumOddWithPerimeterParts 5 = 15) ∧
    (sumDistinctWithPerimeterParts 1 = 1 ∧ sumDistinctWithPerimeterParts 2 = 1 ∧
      sumDistinctWithPerimeterParts 4 = 5 ∧ sumDistinctWithPerimeterParts 5 = 10) ∧
    (cardOddExceptOneEvenWithPerimeter 1 = 0 ∧ cardOddExceptOneEvenWithPerimeter 2 = 1) := by
  have h := perimeter_beck_sequence_examples
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
  exact ⟨⟨h.1.1, h.1.2.1, h.1.2.2.2.1, h.1.2.2.2.2.1⟩,
    ⟨h.2.1.1, h.2.1.2.1, h.2.1.2.2.2.1, h.2.1.2.2.2.2.1⟩, ⟨h.2.2.1.1, h.2.2.1.2.1⟩⟩

/-! ### Section 4: Closed-Form Binomial Formulas -/

private lemma fib_eq_sum_choose (M : ℕ) :
    Nat.fib M = ∑ k ∈ Finset.range ((M + 1) / 2), (M - k - 1).choose k := by
  cases M with
  | zero => simp
  | succ n =>
    have hfib := Nat.fib_succ_eq_sum_choose n
    rw [← Finset.Nat.sum_antidiagonal_swap] at hfib
    simp only [Prod.fst_swap, Prod.snd_swap] at hfib
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦ b.choose a)] at hfib
    rw [hfib, show (fun k ↦ (n + 1 - k - 1).choose k) = fun k ↦ (n - k).choose k from
      funext fun k ↦ by rw [Nat.sub_right_comm, Nat.add_sub_cancel]]
    symm
    refine Finset.sum_subset (Finset.range_mono (by omega : (n + 2) / 2 ≤ n + 1)) fun k hk hnot ↦ ?_
    rw [Finset.mem_range] at hk hnot; exact Nat.choose_eq_zero_of_lt (by omega)

private lemma fib_eq_sum_choose_of_le {M L : ℕ} (hM : 1 ≤ M) (hL : (M + 1) / 2 ≤ L) :
    Nat.fib M = ∑ k ∈ Finset.range L, (M - k - 1).choose k := by
  rw [fib_eq_sum_choose]
  refine Finset.sum_subset (Finset.range_mono hL) fun k hk hnot ↦ ?_
  rw [Finset.mem_range] at hk hnot; exact Nat.choose_eq_zero_of_lt (by omega)

private def binomSumG (M : ℕ) : ℕ :=
  ∑ n ∈ Finset.range ((M + 1) / 2), (M - 2 * n) * (M - n - 1).choose n

private def binomSumH (M : ℕ) : ℕ :=
  ∑ j ∈ Finset.range ((M + 1) / 2), (j + 1) * (M - j - 1).choose j

private def binomSumG1 (M : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (M / 2), (k + 1) * (M - k - 1).choose (k + 1)

private lemma sum_mul_choose_range_eq {M L : ℕ} (c : ℕ → ℕ) (hM : 1 ≤ M) (hL : (M + 1) / 2 ≤ L) :
    ∑ k ∈ Finset.range ((M + 1) / 2), c k * (M - k - 1).choose k =
      ∑ k ∈ Finset.range L, c k * (M - k - 1).choose k := by
  refine Finset.sum_subset (Finset.range_mono hL) fun k hk hnot ↦ ?_
  rw [Finset.mem_range] at hk hnot; rw [Nat.choose_eq_zero_of_lt (by omega), mul_zero]

private lemma binomSumG1_eq_sum_range {M L : ℕ} (hL : M / 2 ≤ L) :
    binomSumG1 M = ∑ k ∈ Finset.range L, (k + 1) * (M - k - 1).choose (k + 1) := by
  rw [binomSumG1]
  refine Finset.sum_subset (Finset.range_mono hL) fun k hk hnot ↦ ?_
  rw [Finset.mem_range] at hk hnot; rw [Nat.choose_eq_zero_of_lt (by omega), mul_zero]

private lemma binomSumG_add_three (m : ℕ) :
    binomSumG (m + 3) = binomSumG (m + 2) + binomSumG (m + 1) + Nat.fib (m + 2) := by
  rw [binomSumG, sum_mul_choose_range_eq _ (by omega) (by omega : (m + 4) / 2 ≤ m + 2),
    binomSumG, sum_mul_choose_range_eq _ (by omega) (by omega : (m + 3) / 2 ≤ m + 2),
    binomSumG, sum_mul_choose_range_eq _ (by omega) (by omega : (m + 2) / 2 ≤ m + 1),
    fib_eq_sum_choose_of_le (by omega) (by omega : (m + 3) / 2 ≤ m + 2)]
  conv_lhs => rw [Finset.sum_range_succ']
  conv_rhs =>
    rw [Finset.sum_range_succ' (f := fun n ↦ (m + 2 - 2 * n) * (m + 2 - n - 1).choose n),
      Finset.sum_range_succ' (f := fun k ↦ (m + 2 - k - 1).choose k)]
  simp only [Nat.mul_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.mul_one]
  have hterm :
      ∑ k ∈ Finset.range (m + 1),
          (m + 3 - 2 * (k + 1)) * (m + 3 - (k + 1) - 1).choose (k + 1) =
        ∑ k ∈ Finset.range (m + 1),
          ((m + 2 - 2 * (k + 1)) * (m + 2 - (k + 1) - 1).choose (k + 1) +
            (m + 1 - 2 * k) * (m + 1 - k - 1).choose k +
            (m + 2 - (k + 1) - 1).choose (k + 1)) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    by_cases h2k : 2 * k ≤ m
    · rw [show m + 3 - (k + 1) - 1 = (m - k) + 1 by omega, Nat.choose_succ_succ,
        show m + 3 - 2 * (k + 1) = (m - 2 * k) + 1 by omega,
        show m + 2 - 2 * (k + 1) = m - 2 * k by omega,
        show m + 1 - 2 * k = (m - 2 * k) + 1 by omega,
        show m + 2 - (k + 1) - 1 = m - k by omega, show m + 1 - k - 1 = m - k by omega]; ring
    · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega),
        Nat.choose_eq_zero_of_lt (by omega)]; ring
  rw [hterm, Finset.sum_add_distrib, Finset.sum_add_distrib]; omega

private lemma binomSumH_add_three (m : ℕ) :
    binomSumH (m + 3) = binomSumH (m + 2) + binomSumH (m + 1) + Nat.fib (m + 1) := by
  rw [binomSumH, sum_mul_choose_range_eq _ (by omega) (by omega : (m + 4) / 2 ≤ m + 2),
    binomSumH, sum_mul_choose_range_eq _ (by omega) (by omega : (m + 3) / 2 ≤ m + 2),
    binomSumH, sum_mul_choose_range_eq _ (by omega) (by omega : (m + 2) / 2 ≤ m + 1),
    fib_eq_sum_choose_of_le (by omega) (by omega : (m + 2) / 2 ≤ m + 1)]
  conv_lhs => rw [Finset.sum_range_succ']
  conv_rhs => rw [Finset.sum_range_succ' (f := fun j ↦ (j + 1) * (m + 2 - j - 1).choose j)]
  simp only [Nat.zero_add, Nat.one_mul, Nat.sub_zero, Nat.choose_zero_right]
  have hterm :
      ∑ k ∈ Finset.range (m + 1),
          (k + 1 + 1) * (m + 3 - (k + 1) - 1).choose (k + 1) =
        ∑ k ∈ Finset.range (m + 1),
          ((k + 1 + 1) * (m + 2 - (k + 1) - 1).choose (k + 1) +
            (k + 1) * (m + 1 - k - 1).choose k + (m + 1 - k - 1).choose k) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    rw [show m + 3 - (k + 1) - 1 = (m - k) + 1 by omega, Nat.choose_succ_succ,
      show m + 2 - (k + 1) - 1 = m - k by omega, show m + 1 - k - 1 = m - k by omega]; ring
  rw [hterm, Finset.sum_add_distrib, Finset.sum_add_distrib]; omega

private lemma binomSumG1_add_three (m : ℕ) :
    binomSumG1 (m + 3) = binomSumG1 (m + 2) + binomSumG1 (m + 1) + Nat.fib (m + 2) := by
  rw [binomSumG1_eq_sum_range (by omega : (m + 3) / 2 ≤ m + 2),
    binomSumG1_eq_sum_range (by omega : (m + 2) / 2 ≤ m + 2),
    binomSumG1_eq_sum_range (by omega : (m + 1) / 2 ≤ m + 1),
    fib_eq_sum_choose_of_le (by omega) (by omega : (m + 3) / 2 ≤ m + 2)]
  have hsplit :
      ∑ k ∈ Finset.range (m + 2), (k + 1) * (m + 3 - k - 1).choose (k + 1) =
        (∑ k ∈ Finset.range (m + 2), (k + 1) * (m + 2 - k - 1).choose (k + 1)) +
          ∑ k ∈ Finset.range (m + 2), (k + 1) * (m + 2 - k - 1).choose k := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    rw [show m + 3 - k - 1 = (m + 2 - k - 1) + 1 by omega, Nat.choose_succ_succ]; ring
  rw [hsplit]
  conv_lhs => rw [Finset.sum_range_succ' (f := fun k ↦ (k + 1) * (m + 2 - k - 1).choose k)]
  conv_rhs => rw [Finset.sum_range_succ' (f := fun k ↦ (m + 2 - k - 1).choose k)]
  simp only [Nat.zero_add, Nat.one_mul, Nat.sub_zero, Nat.choose_zero_right]
  have htail :
      ∑ j ∈ Finset.range (m + 1), (j + 1 + 1) * (m + 2 - (j + 1) - 1).choose (j + 1) =
        (∑ j ∈ Finset.range (m + 1), (j + 1) * (m + 1 - j - 1).choose (j + 1)) +
          ∑ j ∈ Finset.range (m + 1), (m + 2 - (j + 1) - 1).choose (j + 1) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show m + 2 - (j + 1) - 1 = m + 1 - j - 1 by omega]; ring
  rw [htail]; omega

private lemma eq_of_fib_rec {a b : ℕ → ℕ} {f : ℕ → ℕ}
    (h0 : a 0 = b 0) (h1 : a 1 = b 1) (h2 : a 2 = b 2)
    (ha : ∀ m, a (m + 3) = a (m + 2) + a (m + 1) + f m)
    (hb : ∀ m, b (m + 3) = b (m + 2) + b (m + 1) + f m) (M : ℕ) : a M = b M := by
  induction M using Nat.strong_induction_on with
  | ind M ih =>
    rcases (by omega : M = 0 ∨ M = 1 ∨ M = 2 ∨ 3 ≤ M) with rfl | rfl | rfl | hM3
    · exact h0
    · exact h1
    · exact h2
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hM3
      rw [show 3 + m = m + 3 by omega, ha, hb, ih (m + 2) (by omega), ih (m + 1) (by omega)]

/-- Closed-form binomial formula for `sumOddWithPerimeterParts M`. -/
theorem sumOddWithPerimeterParts_eq_sum_choose (M : ℕ) :
    sumOddWithPerimeterParts M =
      ∑ n ∈ Finset.range ((M + 1) / 2), (M - 2 * n) * (M - n - 1).choose n := by
  change sumOddWithPerimeterParts M = binomSumG M
  refine eq_of_fib_rec (f := fun m ↦ Nat.fib (m + 2))
    (by rw [sumOddWithPerimeterParts_zero]; decide)
    (by rw [beck_vals_1_2_4_5.1.1]; decide) (by rw [beck_vals_1_2_4_5.1.2.1]; decide)
    (fun m ↦ by
      have h := sumOddWithPerimeterParts_rec (M := m + 3) (by omega)
      simpa only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega] using h)
    binomSumG_add_three M

/-- Closed-form binomial formula for `sumDistinctWithPerimeterParts M`. -/
theorem sumDistinctWithPerimeterParts_eq_sum_choose (M : ℕ) :
    sumDistinctWithPerimeterParts M =
      ∑ j ∈ Finset.range ((M + 1) / 2), (j + 1) * (M - j - 1).choose j := by
  change sumDistinctWithPerimeterParts M = binomSumH M
  refine eq_of_fib_rec (f := fun m ↦ Nat.fib (m + 1))
    (by rw [sumDistinctWithPerimeterParts_zero]; decide)
    (by rw [beck_vals_1_2_4_5.2.1.1]; decide) (by rw [beck_vals_1_2_4_5.2.1.2.1]; decide)
    (fun m ↦ by
      have h := sumDistinctWithPerimeterParts_rec (M := m + 3) (by omega)
      simpa only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega] using h)
    binomSumH_add_three M

/-- Closed-form binomial formula for `cardOddExceptOneEvenWithPerimeter M`. -/
theorem cardOddExceptOneEvenWithPerimeter_eq_sum_choose (M : ℕ) :
    cardOddExceptOneEvenWithPerimeter M =
      ∑ k ∈ Finset.range (M / 2), (k + 1) * (M - k - 1).choose (k + 1) := by
  change cardOddExceptOneEvenWithPerimeter M = binomSumG1 M
  refine eq_of_fib_rec (f := fun m ↦ Nat.fib (m + 2))
    (by rw [cardOddExceptOneEvenWithPerimeter_zero]; decide)
    (by rw [beck_vals_1_2_4_5.2.2.1]; decide) (by rw [beck_vals_1_2_4_5.2.2.2]; decide)
    (fun m ↦ by
      have h := cardOddExceptOneEvenWithPerimeter_rec (M := m + 3) (by omega)
      simpa only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega] using h)
    binomSumG1_add_three M

/-- Closed-form binomial formula for `cardDistinctExceptOneRepeatedWithPerimeter M`. -/
theorem cardDistinctExceptOneRepeatedWithPerimeter_eq_sum_choose (M : ℕ) :
    cardDistinctExceptOneRepeatedWithPerimeter M =
      ∑ k ∈ Finset.range (M / 2), (k + 1) * (M - k - 1).choose (k + 1) := by
  rw [← cardOddExceptOneEvenWithPerimeter_eq_cardDistinctExceptOneRepeatedWithPerimeter,
    cardOddExceptOneEvenWithPerimeter_eq_sum_choose]

/-! ### Section 1 & Section 4: Rational Generating Series and Fibonacci Identities -/

private lemma powerSeries_mul_one_sub_X_sub_X_sq_eq {R : Type*} [CommRing R]
    (a : ℕ → R) (P : PowerSeries R) (h0 : a 0 = P.coeff 0) (h1 : a 1 - a 0 = P.coeff 1)
    (hrec : ∀ m : ℕ, a (m + 2) - a (m + 1) - a m = P.coeff (m + 2)) :
    PowerSeries.mk a * (1 - PowerSeries.X - PowerSeries.X ^ 2) = P := by
  ext n
  rw [mul_sub, mul_sub, mul_one, map_sub, map_sub]
  rcases n with _ | _ | m
  · simp only [PowerSeries.coeff_mk, PowerSeries.coeff_zero_mul_X, sub_zero]
    rw [PowerSeries.coeff_mul_X_pow']; simp [h0]
  · simp only [PowerSeries.coeff_mk, PowerSeries.coeff_succ_mul_X]
    rw [PowerSeries.coeff_mul_X_pow']; simp [h1]
  · simp only [PowerSeries.coeff_mk, PowerSeries.coeff_succ_mul_X]
    rw [PowerSeries.coeff_mul_X_pow']; simp [hrec m]

private lemma powerSeries_eq_of_mul_sq {R : Type*} [CommRing R] {F P : PowerSeries R}
    (hmul : F * (1 - PowerSeries.X - PowerSeries.X ^ 2) ^ 2 = P) :
    F = P * PowerSeries.invOfUnit ((1 - PowerSeries.X - PowerSeries.X ^ 2) ^ 2) 1 := by
  have hconst : PowerSeries.constantCoeff
      ((1 - PowerSeries.X - PowerSeries.X ^ 2 : PowerSeries R) ^ 2) = ((1 : Rˣ) : R) := by simp
  calc
    F = F * ((1 - PowerSeries.X - PowerSeries.X ^ 2) ^ 2 *
          PowerSeries.invOfUnit ((1 - PowerSeries.X - PowerSeries.X ^ 2) ^ 2) 1) := by
        rw [PowerSeries.mul_invOfUnit _ 1 hconst, mul_one]
    _ = (F * (1 - PowerSeries.X - PowerSeries.X ^ 2) ^ 2) *
          PowerSeries.invOfUnit ((1 - PowerSeries.X - PowerSeries.X ^ 2) ^ 2) 1 := by ring
    _ = P * PowerSeries.invOfUnit ((1 - PowerSeries.X - PowerSeries.X ^ 2) ^ 2) 1 := by rw [hmul]

/-- Cleared-denominator Fibonacci generating series over any commutative ring `R`. -/
theorem powerSeries_fib_mul_eq (R : Type*) [CommRing R] :
    PowerSeries.mk (fun M ↦ (Nat.fib M : R)) * (1 - PowerSeries.X - PowerSeries.X ^ 2) =
      PowerSeries.X := by
  refine powerSeries_mul_one_sub_X_sub_X_sq_eq _ PowerSeries.X (by simp) (by simp) fun m ↦ ?_
  have hX : (PowerSeries.X : PowerSeries R).coeff (m + 2) = 0 := by rw [PowerSeries.coeff_X]; simp
  rw [hX, Nat.fib_add_two]; push_cast; ring

/-- Rational `PowerSeries.invOfUnit` form of the Fibonacci generating series over `R`. -/
theorem powerSeries_fib_eq_invOfUnit (R : Type*) [CommRing R] :
    PowerSeries.mk (fun M ↦ (Nat.fib M : R)) =
      PowerSeries.X * PowerSeries.invOfUnit (1 - PowerSeries.X - PowerSeries.X ^ 2) 1 := by
  have hconst : PowerSeries.constantCoeff (1 - PowerSeries.X - PowerSeries.X ^ 2 : PowerSeries R) =
      ((1 : Rˣ) : R) := by simp
  calc
    _ = (PowerSeries.mk (fun M ↦ (Nat.fib M : R)) * (1 - PowerSeries.X - PowerSeries.X ^ 2)) *
          PowerSeries.invOfUnit (1 - PowerSeries.X - PowerSeries.X ^ 2) 1 := by
        rw [mul_assoc, PowerSeries.mul_invOfUnit _ 1 hconst, mul_one]
    _ = PowerSeries.X * PowerSeries.invOfUnit (1 - PowerSeries.X - PowerSeries.X ^ 2) 1 := by
        rw [powerSeries_fib_mul_eq]

/-- Rational Fibonacci generating series over the squared denominator `(1 - X - X ^ 2) ^ 2`. -/
theorem powerSeries_fib_eq (R : Type*) [CommRing R] :
    PowerSeries.mk (fun M ↦ (Nat.fib M : R)) =
      PowerSeries.X * (1 - PowerSeries.X - PowerSeries.X ^ 2) *
        PowerSeries.invOfUnit ((1 - PowerSeries.X - PowerSeries.X ^ 2) ^ 2) 1 :=
  powerSeries_eq_of_mul_sq (by rw [pow_two, ← mul_assoc, powerSeries_fib_mul_eq])

private lemma coeff_X_mul_mk {R : Type*} [CommRing R] (a : ℕ → R) (n : ℕ) :
    ((PowerSeries.X : PowerSeries R) * PowerSeries.mk a).coeff n =
      if n = 0 then 0 else a (n - 1) := by
  cases n with | zero => simp | succ m => simp

private lemma coeff_X_sq_mul_mk {R : Type*} [CommRing R] (a : ℕ → R) (n : ℕ) :
    ((PowerSeries.X : PowerSeries R) ^ 2 * PowerSeries.mk a).coeff n =
      if n < 2 then 0 else a (n - 2) := by
  rw [PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_mk]; split_ifs <;> first | rfl | omega

private lemma powerSeries_mul_sq_of_fib_step {R : Type*} [CommRing R]
    (a : ℕ → R) (A B Q : PowerSeries R)
    (h0 : a 0 = (A + B * PowerSeries.mk fun M ↦ (Nat.fib M : R)).coeff 0)
    (h1 : a 1 - a 0 = (A + B * PowerSeries.mk fun M ↦ (Nat.fib M : R)).coeff 1)
    (hrec : ∀ m : ℕ,
      a (m + 2) - a (m + 1) - a m = (A + B * PowerSeries.mk fun M ↦ (Nat.fib M : R)).coeff (m + 2))
    (hQ : A * (1 - PowerSeries.X - PowerSeries.X ^ 2) + B * PowerSeries.X = Q) :
    PowerSeries.mk a * (1 - PowerSeries.X - PowerSeries.X ^ 2) ^ 2 = Q := by
  have hstep := powerSeries_mul_one_sub_X_sub_X_sq_eq a _ h0 h1 hrec
  calc
    PowerSeries.mk a * (1 - PowerSeries.X - PowerSeries.X ^ 2) ^ 2
        = (PowerSeries.mk a * (1 - PowerSeries.X - PowerSeries.X ^ 2)) *
            (1 - PowerSeries.X - PowerSeries.X ^ 2) := by ring
    _ = A * (1 - PowerSeries.X - PowerSeries.X ^ 2) +
          B * (PowerSeries.mk (fun M ↦ (Nat.fib M : R)) *
            (1 - PowerSeries.X - PowerSeries.X ^ 2)) := by rw [hstep]; ring
    _ = Q := by rw [powerSeries_fib_mul_eq, hQ]

/-- Cleared-denominator generating series for `sumOddWithPerimeterParts M` ($g(M)$). -/
theorem powerSeries_sumOddWithPerimeterParts_mul_eq (R : Type*) [CommRing R] :
    PowerSeries.mk (fun M ↦ (sumOddWithPerimeterParts M : R)) *
        (1 - PowerSeries.X - PowerSeries.X ^ 2) ^ 2 = PowerSeries.X - PowerSeries.X ^ 3 := by
  refine powerSeries_mul_sq_of_fib_step _ PowerSeries.X PowerSeries.X _ (by simp)
    (by simp [beck_vals_1_2_4_5.1.1]) (fun m ↦ ?_) (by ring)
  have hrec := sumOddWithPerimeterParts_rec (M := m + 2) (by omega)
  simp only [Nat.add_sub_cancel, show m + 2 - 1 = m + 1 by omega] at hrec
  rw [map_add, PowerSeries.coeff_X, ite_eq_right (by omega), zero_add,
    coeff_X_mul_mk _ (m + 2), ite_eq_right (by omega), show m + 2 - 1 = m + 1 by omega, hrec]
  push_cast; ring

/-- Rational generating series for `sumOddWithPerimeterParts M` ($g(M)$). -/
theorem powerSeries_sumOddWithPerimeterParts_eq (R : Type*) [CommRing R] :
    PowerSeries.mk (fun M ↦ (sumOddWithPerimeterParts M : R)) =
      (PowerSeries.X - PowerSeries.X ^ 3) *
        PowerSeries.invOfUnit ((1 - PowerSeries.X - PowerSeries.X ^ 2) ^ 2) 1 :=
  powerSeries_eq_of_mul_sq (powerSeries_sumOddWithPerimeterParts_mul_eq R)

/-- Cleared-denominator generating series for `sumDistinctWithPerimeterParts M` ($h(M)$). -/
theorem powerSeries_sumDistinctWithPerimeterParts_mul_eq (R : Type*) [CommRing R] :
    PowerSeries.mk (fun M ↦ (sumDistinctWithPerimeterParts M : R)) *
        (1 - PowerSeries.X - PowerSeries.X ^ 2) ^ 2 = PowerSeries.X - PowerSeries.X ^ 2 := by
  refine powerSeries_mul_sq_of_fib_step _ PowerSeries.X (PowerSeries.X ^ 2) _ (by simp)
    (by simp [beck_vals_1_2_4_5.2.1.1, coeff_X_sq_mul_mk]) (fun m ↦ ?_) (by ring)
  have hrec := sumDistinctWithPerimeterParts_rec (M := m + 2) (by omega)
  simp only [Nat.add_sub_cancel, show m + 2 - 1 = m + 1 by omega] at hrec
  rw [map_add, PowerSeries.coeff_X, ite_eq_right (by omega), zero_add,
    coeff_X_sq_mul_mk _ (m + 2), ite_eq_right (by omega), Nat.add_sub_cancel, hrec]
  push_cast; ring

/-- Rational generating series for `sumDistinctWithPerimeterParts M` ($h(M)$). -/
theorem powerSeries_sumDistinctWithPerimeterParts_eq (R : Type*) [CommRing R] :
    PowerSeries.mk (fun M ↦ (sumDistinctWithPerimeterParts M : R)) =
      (PowerSeries.X - PowerSeries.X ^ 2) *
        PowerSeries.invOfUnit ((1 - PowerSeries.X - PowerSeries.X ^ 2) ^ 2) 1 :=
  powerSeries_eq_of_mul_sq (powerSeries_sumDistinctWithPerimeterParts_mul_eq R)

/-- Cleared-denominator generating series for `cardOddExceptOneEvenWithPerimeter M` ($g_1(M)$). -/
theorem powerSeries_cardOddExceptOneEvenWithPerimeter_mul_eq (R : Type*) [CommRing R] :
    PowerSeries.mk (fun M ↦ (cardOddExceptOneEvenWithPerimeter M : R)) *
        (1 - PowerSeries.X - PowerSeries.X ^ 2) ^ 2 = PowerSeries.X ^ 2 := by
  refine powerSeries_mul_sq_of_fib_step _ 0 PowerSeries.X _ (by simp)
    (by simp [beck_vals_1_2_4_5.2.2.1]) (fun m ↦ ?_) (by ring)
  have hrec := cardOddExceptOneEvenWithPerimeter_rec (M := m + 2) (by omega)
  simp only [Nat.add_sub_cancel, show m + 2 - 1 = m + 1 by omega] at hrec
  rw [zero_add, coeff_X_mul_mk _ (m + 2), ite_eq_right (by omega),
    show m + 2 - 1 = m + 1 by omega, hrec]
  push_cast; ring

/-- Rational generating series for `cardOddExceptOneEvenWithPerimeter M` ($g_1(M)$). -/
theorem powerSeries_cardOddExceptOneEvenWithPerimeter_eq (R : Type*) [CommRing R] :
    PowerSeries.mk (fun M ↦ (cardOddExceptOneEvenWithPerimeter M : R)) =
      PowerSeries.X ^ 2 * PowerSeries.invOfUnit ((1 - PowerSeries.X - PowerSeries.X ^ 2) ^ 2) 1 :=
  powerSeries_eq_of_mul_sq (powerSeries_cardOddExceptOneEvenWithPerimeter_mul_eq R)

/-- Equality of formal generating series for `g_1(M)` and `h_1(M)` over any commutative ring. -/
theorem powerSeries_cardOddExceptOneEven_eq_cardDistinctExceptOneRepeated
    (R : Type*) [CommRing R] :
    PowerSeries.mk (fun M ↦ (cardOddExceptOneEvenWithPerimeter M : R)) =
      PowerSeries.mk (fun M ↦ (cardDistinctExceptOneRepeatedWithPerimeter M : R)) := by
  ext M; simp [cardOddExceptOneEvenWithPerimeter_eq_cardDistinctExceptOneRepeatedWithPerimeter M]

/-- Cleared-denominator generating series for `cardDistinctExceptOneRepeatedWithPerimeter M`
($h_1(M)$). -/
theorem powerSeries_cardDistinctExceptOneRepeatedWithPerimeter_mul_eq (R : Type*) [CommRing R] :
    PowerSeries.mk (fun M ↦ (cardDistinctExceptOneRepeatedWithPerimeter M : R)) *
        (1 - PowerSeries.X - PowerSeries.X ^ 2) ^ 2 = PowerSeries.X ^ 2 := by
  rw [← powerSeries_cardOddExceptOneEven_eq_cardDistinctExceptOneRepeated]
  exact powerSeries_cardOddExceptOneEvenWithPerimeter_mul_eq R

/-- Rational generating series for `cardDistinctExceptOneRepeatedWithPerimeter M` ($h_1(M)$). -/
theorem powerSeries_cardDistinctExceptOneRepeatedWithPerimeter_eq (R : Type*) [CommRing R] :
    PowerSeries.mk (fun M ↦ (cardDistinctExceptOneRepeatedWithPerimeter M : R)) =
      PowerSeries.X ^ 2 * PowerSeries.invOfUnit ((1 - PowerSeries.X - PowerSeries.X ^ 2) ^ 2) 1 :=
  powerSeries_eq_of_mul_sq (powerSeries_cardDistinctExceptOneRepeatedWithPerimeter_mul_eq R)

private lemma powerSeries_one_sub_X_mul_mk {R : Type*} [CommRing R] (a : ℕ → R) (ha0 : a 0 = 0) :
    (1 - PowerSeries.X) * PowerSeries.mk a =
      PowerSeries.mk (fun M ↦ if M = 0 then (0 : R) else a M - a (M - 1)) := by
  ext M; rw [sub_mul, one_mul, map_sub]
  cases M with | zero => simp [ha0] | succ m => simp

private lemma powerSeries_mk_nat_diff_eq {R : Type*} [CommRing R] (a : ℕ → ℕ) (ha0 : a 0 = 0)
    (hle : ∀ M, a (M - 1) ≤ a M) :
    PowerSeries.mk (fun M ↦ ((a M - a (M - 1) : ℕ) : R)) =
      PowerSeries.mk (fun M ↦ if M = 0 then (0 : R) else (a M : R) - (a (M - 1) : R)) := by
  congr 1; funext M
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp [ha0]
  · rw [ite_eq_right hM.ne', Nat.cast_sub (hle M)]

/-- Cleared-denominator generating series for `g_1(M) - g_1(M - 1)` over any commutative ring. -/
theorem powerSeries_cardOddExceptOneEvenWithPerimeter_diff_mul_eq (R : Type*) [CommRing R] :
    PowerSeries.mk (fun M ↦ if M = 0 then (0 : R) else
        (cardOddExceptOneEvenWithPerimeter M : R) -
          (cardOddExceptOneEvenWithPerimeter (M - 1) : R)) *
        (1 - PowerSeries.X - PowerSeries.X ^ 2) ^ 2 = PowerSeries.X ^ 2 - PowerSeries.X ^ 3 := by
  rw [← powerSeries_one_sub_X_mul_mk _ (by simp), mul_assoc,
    powerSeries_cardOddExceptOneEvenWithPerimeter_mul_eq]; ring

/-- Rational generating series for `g_1(M) - g_1(M - 1)` over any commutative ring. -/
theorem powerSeries_cardOddExceptOneEvenWithPerimeter_diff_eq (R : Type*) [CommRing R] :
    PowerSeries.mk (fun M ↦ if M = 0 then (0 : R) else
        (cardOddExceptOneEvenWithPerimeter M : R) -
          (cardOddExceptOneEvenWithPerimeter (M - 1) : R)) =
      (PowerSeries.X ^ 2 - PowerSeries.X ^ 3) *
        PowerSeries.invOfUnit ((1 - PowerSeries.X - PowerSeries.X ^ 2) ^ 2) 1 :=
  powerSeries_eq_of_mul_sq (powerSeries_cardOddExceptOneEvenWithPerimeter_diff_mul_eq R)

/-- Rational generating series for the guarded natural-number difference
`g_1(M) - g_1(M - 1)`. -/
theorem powerSeries_cardOddExceptOneEvenWithPerimeter_diff_nat_eq (R : Type*) [CommRing R] :
    PowerSeries.mk (fun M ↦
        ((cardOddExceptOneEvenWithPerimeter M -
          cardOddExceptOneEvenWithPerimeter (M - 1) : ℕ) : R)) =
      (PowerSeries.X ^ 2 - PowerSeries.X ^ 3) *
        PowerSeries.invOfUnit ((1 - PowerSeries.X - PowerSeries.X ^ 2) ^ 2) 1 := by
  rw [powerSeries_mk_nat_diff_eq _ cardOddExceptOneEvenWithPerimeter_zero
      cardOddExceptOneEvenWithPerimeter_pred_le,
    powerSeries_cardOddExceptOneEvenWithPerimeter_diff_eq]

/-- Cleared-denominator generating series for `h_1(M) - h_1(M - 1)` over any commutative ring. -/
theorem powerSeries_cardDistinctExceptOneRepeatedWithPerimeter_diff_mul_eq
    (R : Type*) [CommRing R] :
    PowerSeries.mk (fun M ↦ if M = 0 then (0 : R) else
        (cardDistinctExceptOneRepeatedWithPerimeter M : R) -
          (cardDistinctExceptOneRepeatedWithPerimeter (M - 1) : R)) *
        (1 - PowerSeries.X - PowerSeries.X ^ 2) ^ 2 = PowerSeries.X ^ 2 - PowerSeries.X ^ 3 := by
  rw [← powerSeries_one_sub_X_mul_mk _ (by simp), mul_assoc,
    powerSeries_cardDistinctExceptOneRepeatedWithPerimeter_mul_eq]; ring

/-- Rational generating series for `h_1(M) - h_1(M - 1)` over any commutative ring. -/
theorem powerSeries_cardDistinctExceptOneRepeatedWithPerimeter_diff_eq (R : Type*) [CommRing R] :
    PowerSeries.mk (fun M ↦ if M = 0 then (0 : R) else
        (cardDistinctExceptOneRepeatedWithPerimeter M : R) -
          (cardDistinctExceptOneRepeatedWithPerimeter (M - 1) : R)) =
      (PowerSeries.X ^ 2 - PowerSeries.X ^ 3) *
        PowerSeries.invOfUnit ((1 - PowerSeries.X - PowerSeries.X ^ 2) ^ 2) 1 :=
  powerSeries_eq_of_mul_sq (powerSeries_cardDistinctExceptOneRepeatedWithPerimeter_diff_mul_eq R)

/-- Rational generating series for the guarded natural-number difference
`h_1(M) - h_1(M - 1)`. -/
theorem powerSeries_cardDistinctExceptOneRepeatedWithPerimeter_diff_nat_eq
    (R : Type*) [CommRing R] :
    PowerSeries.mk (fun M ↦
        ((cardDistinctExceptOneRepeatedWithPerimeter M -
          cardDistinctExceptOneRepeatedWithPerimeter (M - 1) : ℕ) : R)) =
      (PowerSeries.X ^ 2 - PowerSeries.X ^ 3) *
        PowerSeries.invOfUnit ((1 - PowerSeries.X - PowerSeries.X ^ 2) ^ 2) 1 := by
  rw [powerSeries_mk_nat_diff_eq _ cardDistinctExceptOneRepeatedWithPerimeter_zero
      cardDistinctExceptOneRepeatedWithPerimeter_pred_le,
    powerSeries_cardDistinctExceptOneRepeatedWithPerimeter_diff_eq]

/-- Cleared-denominator generating series for `g(M) - h(M)` over any commutative ring. -/
theorem powerSeries_sumOddSubDistinctWithPerimeterParts_mul_eq (R : Type*) [CommRing R] :
    PowerSeries.mk (fun M ↦
        (sumOddWithPerimeterParts M : R) - (sumDistinctWithPerimeterParts M : R)) *
        (1 - PowerSeries.X - PowerSeries.X ^ 2) ^ 2 = PowerSeries.X ^ 2 - PowerSeries.X ^ 3 := by
  have hdiff :
      PowerSeries.mk (fun M ↦
          (sumOddWithPerimeterParts M : R) - (sumDistinctWithPerimeterParts M : R)) =
        PowerSeries.mk (fun M ↦ (sumOddWithPerimeterParts M : R)) -
          PowerSeries.mk (fun M ↦ (sumDistinctWithPerimeterParts M : R)) := by ext M; simp
  rw [hdiff, sub_mul, powerSeries_sumOddWithPerimeterParts_mul_eq,
    powerSeries_sumDistinctWithPerimeterParts_mul_eq]; ring

/-- Rational generating series for `g(M) - h(M)` over any commutative ring. -/
theorem powerSeries_sumOddSubDistinctWithPerimeterParts_eq (R : Type*) [CommRing R] :
    PowerSeries.mk (fun M ↦
        (sumOddWithPerimeterParts M : R) - (sumDistinctWithPerimeterParts M : R)) =
      (PowerSeries.X ^ 2 - PowerSeries.X ^ 3) *
        PowerSeries.invOfUnit ((1 - PowerSeries.X - PowerSeries.X ^ 2) ^ 2) 1 :=
  powerSeries_eq_of_mul_sq (powerSeries_sumOddSubDistinctWithPerimeterParts_mul_eq R)

/-- Rational generating series for the guarded natural-number difference `g(M) - h(M)`. -/
theorem powerSeries_sumOddSubDistinctWithPerimeterParts_nat_eq (R : Type*) [CommRing R] :
    PowerSeries.mk (fun M ↦
        ((sumOddWithPerimeterParts M - sumDistinctWithPerimeterParts M : ℕ) : R)) =
      (PowerSeries.X ^ 2 - PowerSeries.X ^ 3) *
        PowerSeries.invOfUnit ((1 - PowerSeries.X - PowerSeries.X ^ 2) ^ 2) 1 := by
  rw [← powerSeries_sumOddSubDistinctWithPerimeterParts_eq]
  congr 1; funext M
  exact Nat.cast_sub (sumDistinctWithPerimeterParts_le_sumOddWithPerimeterParts M)

/-- Cleared-denominator generating series for `M * Nat.fib M` over any commutative ring `R`. -/
theorem powerSeries_mul_fib_mul_eq (R : Type*) [CommRing R] :
    PowerSeries.mk (fun M ↦ (M : R) * (Nat.fib M : R)) *
        (1 - PowerSeries.X - PowerSeries.X ^ 2) ^ 2 = PowerSeries.X + PowerSeries.X ^ 3 := by
  refine powerSeries_mul_sq_of_fib_step _ PowerSeries.X (PowerSeries.X + 2 * PowerSeries.X ^ 2) _
    (by simp) ?_ (fun m ↦ ?_) (by ring)
  · rw [add_mul, map_add, map_add, mul_assoc, PowerSeries.coeff_one_X, coeff_X_mul_mk _ 1,
      ite_eq_right (by omega), PowerSeries.coeff_ofNat_mul, coeff_X_sq_mul_mk _ 1,
      ite_eq_left (by omega)]
    simp
  · rw [add_mul, map_add, map_add, mul_assoc, PowerSeries.coeff_X, ite_eq_right (by omega),
      zero_add, coeff_X_mul_mk _ (m + 2), ite_eq_right (by omega),
      show m + 2 - 1 = m + 1 by omega, PowerSeries.coeff_ofNat_mul, coeff_X_sq_mul_mk _ (m + 2),
      ite_eq_right (by omega), Nat.add_sub_cancel, Nat.fib_add_two]
    push_cast; ring

/-- Rational generating series for `M * Nat.fib M` over any commutative ring `R`. -/
theorem powerSeries_mul_fib_eq (R : Type*) [CommRing R] :
    PowerSeries.mk (fun M ↦ (M : R) * (Nat.fib M : R)) =
      (PowerSeries.X + PowerSeries.X ^ 3) *
        PowerSeries.invOfUnit ((1 - PowerSeries.X - PowerSeries.X ^ 2) ^ 2) 1 :=
  powerSeries_eq_of_mul_sq (powerSeries_mul_fib_mul_eq R)

/-- Cleared-denominator Fibonacci convolution generating series over any commutative ring `R`. -/
theorem powerSeries_fib_conv_mul_eq (R : Type*) [CommRing R] :
    PowerSeries.mk (fun M ↦
        ∑ j ∈ Finset.range (M + 1), (Nat.fib j : R) * (Nat.fib (M - j) : R)) *
        (1 - PowerSeries.X - PowerSeries.X ^ 2) ^ 2 = PowerSeries.X ^ 2 := by
  let F : PowerSeries R := PowerSeries.mk fun M ↦ (Nat.fib M : R)
  have hsq : PowerSeries.mk (fun M ↦
      ∑ j ∈ Finset.range (M + 1), (Nat.fib j : R) * (Nat.fib (M - j) : R)) = F * F := by
    ext M; rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦ F.coeff a * F.coeff b)]
    simp [F]
  rw [hsq]
  calc
    F * F * (1 - PowerSeries.X - PowerSeries.X ^ 2) ^ 2
        = (F * (1 - PowerSeries.X - PowerSeries.X ^ 2)) ^ 2 := by ring
    _ = PowerSeries.X ^ 2 := by rw [powerSeries_fib_mul_eq]

/-- Rational Fibonacci convolution generating series over any commutative ring `R`. -/
theorem powerSeries_fib_conv_eq (R : Type*) [CommRing R] :
    PowerSeries.mk (fun M ↦
        ∑ j ∈ Finset.range (M + 1), (Nat.fib j : R) * (Nat.fib (M - j) : R)) =
      PowerSeries.X ^ 2 * PowerSeries.invOfUnit ((1 - PowerSeries.X - PowerSeries.X ^ 2) ^ 2) 1 :=
  powerSeries_eq_of_mul_sq (powerSeries_fib_conv_mul_eq R)

/-! ### Section 6: Signed-Index Interpretation of `g(M) - h(M)` -/

private def oddInteriorWords (L : ℕ) : Finset (List Bool) :=
  ((Fintype.piFinset fun _ : Fin L ↦ (Finset.univ : Finset Bool)).image List.ofFn).filter
    fun mid ↦ isOddInterior mid = true

private lemma mem_oddInteriorWords {L : ℕ} {mid : List Bool} :
    mid ∈ oddInteriorWords L ↔ mid.length = L ∧ isOddInterior mid = true := by
  rw [oddInteriorWords, Finset.mem_filter, Finset.mem_image]
  refine ⟨by rintro ⟨⟨v, _, rfl⟩, hodd⟩; exact ⟨by simp, hodd⟩, fun ⟨hlen, hodd⟩ ↦ ?_⟩
  let v : Fin L → Bool := fun i ↦ mid[i.1]'(by omega)
  refine ⟨⟨v, Fintype.mem_piFinset.mpr fun _ ↦ Finset.mem_univ _, ?_⟩, hodd⟩
  exact List.ext_getElem (by simp [hlen]) fun i _ _ ↦ by simp [v]

private lemma oddInteriorWords_zero : oddInteriorWords 0 = {[]} := by
  ext mid; simp only [mem_oddInteriorWords, Finset.mem_singleton, List.length_eq_zero_iff]
  exact ⟨fun ⟨h, _⟩ ↦ h, by rintro rfl; simp⟩

private lemma oddInteriorWords_one : oddInteriorWords 1 = {[false]} := by
  ext mid; simp only [mem_oddInteriorWords, Finset.mem_singleton]
  refine ⟨fun ⟨hlen, hodd⟩ ↦ ?_, by rintro rfl; decide⟩
  cases mid with
  | nil => simp at hlen
  | cons b r => cases r with | nil => cases b <;> simp at hodd ⊢ | cons _ _ => simp at hlen

private def partIndexOfMid (mid : List Bool) : ℤ :=
  (mid.count false : ℤ) - (((mid.count true + 1) / 2 : ℕ) : ℤ)

private def oddInteriorEquiv (M : ℕ) (hM : 1 ≤ M) :
    oddWithPerimeter M ≃ oddInteriorWords (M - 1) where
  toFun p :=
    let hw := (mem_oddWithPerimeter.mp p.2).1
    let hdec := borderBits_eq_cons_tail_dropLast hw
    ⟨(borderBits p.1.2).tail.dropLast, mem_oddInteriorWords.mpr
      ⟨hdec.2, (mem_oddWithPerimeter_iff_isOddInterior hw hdec.1).mp p.2⟩⟩
  invFun mid :=
    let hmid := mem_oddInteriorWords.mp mid.2
    let l : borderBitStrings M :=
      ⟨true :: mid.1 ++ [false], mem_borderBitStrings_of_length hM hmid.1⟩
    let q := (withPerimeterEquivBorderBits M).symm l
    ⟨q.1, (mem_oddWithPerimeter_iff_isOddInterior q.2
      (borderBits_symm_withPerimeterEquivBorderBits M l)).mpr hmid.2⟩
  left_inv p := by
    apply Subtype.ext
    have hw := (mem_oddWithPerimeter.mp p.2).1
    have hdec := borderBits_eq_cons_tail_dropLast hw
    let l : borderBitStrings M := ⟨true :: (borderBits p.1.2).tail.dropLast ++ [false],
      mem_borderBitStrings_of_length hM hdec.2⟩
    have hinj : withPerimeterEquivBorderBits M ((withPerimeterEquivBorderBits M).symm l) =
        withPerimeterEquivBorderBits M ⟨p.1, hw⟩ := by
      rw [Equiv.apply_symm_apply]
      exact Subtype.ext (by rw [withPerimeterEquivBorderBits_apply_coe]; exact hdec.1.symm)
    exact congrArg (fun x : withPerimeter M ↦ x.1) ((withPerimeterEquivBorderBits M).injective hinj)
  right_inv mid := by
    apply Subtype.ext
    have hbits := borderBits_symm_withPerimeterEquivBorderBits M ⟨true :: mid.1 ++ [false],
      mem_borderBitStrings_of_length hM (mem_oddInteriorWords.mp mid.2).1⟩
    change (borderBits ((withPerimeterEquivBorderBits M).symm _).1.2).tail.dropLast = mid.1
    rw [hbits]; simp

private lemma card_oddInteriorWords (L : ℕ) : #(oddInteriorWords L) = Nat.fib (L + 1) := by
  have heq := Fintype.card_congr (oddInteriorEquiv (L + 1) (Nat.succ_pos L))
  rw [Fintype.card_coe, Fintype.card_coe, card_oddWithPerimeter_eq_fib (L + 1),
    Nat.add_sub_cancel] at heq
  exact heq.symm

private lemma sum_partIndex_oddWithPerimeter_eq_interior {M : ℕ} (hM : 1 ≤ M) :
    ∑ p ∈ oddWithPerimeter M, partIndex p.2 =
      ∑ mid ∈ oddInteriorWords (M - 1), partIndexOfMid mid := by
  rw [← Finset.sum_coe_sort (oddWithPerimeter M), ← Finset.sum_coe_sort (oddInteriorWords (M - 1))]
  refine Fintype.sum_equiv (oddInteriorEquiv M hM) _ _ fun p ↦ ?_
  have hw := (mem_oddWithPerimeter.mp p.2).1
  have hbits := (borderBits_eq_cons_tail_dropLast hw).1
  have hf : p.1.2.parts.card = (borderBits p.1.2).tail.dropLast.count false + 1 := by
    rw [← count_false_borderBits p.1.2, hbits]; simp [List.count_append]
  have ht : p.1.2.largestPart = (borderBits p.1.2).tail.dropLast.count true + 1 := by
    rw [← count_true_borderBits p.1.2, hbits]; simp [List.count_append]
  change partIndex p.1.2 = partIndexOfMid (borderBits p.1.2).tail.dropLast
  rw [partIndex_def, hf, ht, partIndexOfMid]; push_cast; ring

private lemma sum_partIndexOfMid_succ_succ (k : ℕ) :
    ∑ mid ∈ oddInteriorWords (k + 2), partIndexOfMid mid =
      (∑ r ∈ oddInteriorWords (k + 1), partIndexOfMid r) + (Nat.fib (k + 2) : ℤ) +
        (∑ r ∈ oddInteriorWords k, partIndexOfMid r) - (Nat.fib (k + 1) : ℤ) := by
  have hunion : oddInteriorWords (k + 2) =
      (oddInteriorWords (k + 1)).image (false :: ·) ∪
        (oddInteriorWords k).image (fun r ↦ true :: true :: r) := by
    ext mid; simp only [mem_oddInteriorWords, Finset.mem_union, Finset.mem_image]
    refine ⟨?_, ?_⟩
    · rintro ⟨hlen, hodd⟩
      rcases mid with _ | ⟨_ | _, rest⟩
      · simp at hlen
      · exact Or.inl ⟨rest, ⟨by simpa using hlen, by simpa using hodd⟩, rfl⟩
      · rcases rest with _ | ⟨_ | _, r⟩
        · simp at hlen
        · simp at hodd
        · exact Or.inr ⟨r, ⟨by simpa using hlen, by simpa using hodd⟩, rfl⟩
    · rintro (⟨r, ⟨hrlen, hrodd⟩, rfl⟩ | ⟨r, ⟨hrlen, hrodd⟩, rfl⟩) <;>
        exact ⟨by simp [hrlen], by simpa using hrodd⟩
  have hdisj : Disjoint ((oddInteriorWords (k + 1)).image (false :: ·))
      ((oddInteriorWords k).image (fun r ↦ true :: true :: r)) := by
    rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_image] at hx hy
    obtain ⟨_, _, rfl⟩ := hx; obtain ⟨_, _, h⟩ := hy; cases h
  rw [hunion, Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h ↦ (List.cons.inj h).2),
    Finset.sum_image (fun _ _ _ _ h ↦ (List.cons.inj (List.cons.inj h).2).2)]
  have hfalse : ∀ r : List Bool, partIndexOfMid (false :: r) = partIndexOfMid r + 1 := fun r ↦ by
    simp only [partIndexOfMid, List.count_cons_self,
      List.count_cons_of_ne (by decide : false ≠ true)]; push_cast; ring
  have htrue : ∀ r : List Bool,
      partIndexOfMid (true :: true :: r) = partIndexOfMid r - 1 := fun r ↦ by
    simp only [partIndexOfMid, List.count_cons_self,
      List.count_cons_of_ne (by decide : true ≠ false)]
    rw [show r.count true + 1 + 1 + 1 = (r.count true + 1) + 2 by omega,
      Nat.add_div_right _ (by decide : 0 < 2)]
    push_cast; ring
  simp_rw [hfalse, htrue, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    nsmul_eq_mul, mul_one, card_oddInteriorWords]
  simp only [show k + 1 + 1 = k + 2 by omega]; omega

/-- **Signed-index Beck theorem**: for every `M : ℕ`, `g(M) - h(M)` equals the sum of
`partIndex` over all odd-part partitions of perimeter `M`. -/
theorem sumOddWithPerimeterParts_sub_eq_sum_partIndex (M : ℕ) :
    (sumOddWithPerimeterParts M : ℤ) - (sumDistinctWithPerimeterParts M : ℤ) =
      ∑ p ∈ oddWithPerimeter M, partIndex p.2 := by
  induction M using Nat.strong_induction_on with
  | ind M ih =>
    rcases (by omega : M = 0 ∨ M = 1 ∨ M = 2 ∨ 3 ≤ M) with rfl | rfl | rfl | hM3
    · simp
    · rw [sum_partIndex_oddWithPerimeter_eq_interior le_rfl, oddInteriorWords_zero]
      simp [beck_vals_1_2_4_5.1.1, beck_vals_1_2_4_5.2.1.1, partIndexOfMid]
    · rw [sum_partIndex_oddWithPerimeter_eq_interior (by decide), oddInteriorWords_one]
      simp [beck_vals_1_2_4_5.1.2.1, beck_vals_1_2_4_5.2.1.2.1, partIndexOfMid]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hM3
      rw [show 3 + k = k + 3 by omega]
      have hrecG := sumOddWithPerimeterParts_rec (M := k + 3) (by omega)
      have hrecH := sumDistinctWithPerimeterParts_rec (M := k + 3) (by omega)
      have hsub : (sumOddWithPerimeterParts (k + 3) : ℤ) -
            (sumDistinctWithPerimeterParts (k + 3) : ℤ) =
          ((sumOddWithPerimeterParts (k + 2) : ℤ) - (sumDistinctWithPerimeterParts (k + 2) : ℤ)) +
            (Nat.fib (k + 2) : ℤ) +
          ((sumOddWithPerimeterParts (k + 1) : ℤ) - (sumDistinctWithPerimeterParts (k + 1) : ℤ)) -
            (Nat.fib (k + 1) : ℤ) := by
        simp only [show k + 3 - 1 = k + 2 by omega, show k + 3 - 2 = k + 1 by omega] at hrecG hrecH
        omega
      rw [hsub, ih (k + 2) (by omega), ih (k + 1) (by omega),
        sum_partIndex_oddWithPerimeter_eq_interior (by omega),
        sum_partIndex_oddWithPerimeter_eq_interior (by omega),
        sum_partIndex_oddWithPerimeter_eq_interior (by omega),
        show k + 3 - 1 = k + 2 by omega, show k + 2 - 1 = k + 1 by omega,
        show k + 1 - 1 = k by omega, sum_partIndexOfMid_succ_succ k]

/-- Binomial formula for the sum of `partIndex` over `oddWithPerimeter M`. -/
theorem sum_partIndex_oddWithPerimeter_eq_sum_choose (M : ℕ) :
    ∑ p ∈ oddWithPerimeter M, partIndex p.2 =
      ∑ n ∈ Finset.range ((M + 1) / 2),
        ((M : ℤ) - 3 * (n : ℤ) - 1) * ((M - n - 1).choose n : ℤ) := by
  rw [← sumOddWithPerimeterParts_sub_eq_sum_partIndex,
    sumOddWithPerimeterParts_eq_sum_choose, sumDistinctWithPerimeterParts_eq_sum_choose]
  push_cast; rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [Finset.mem_range] at hn; rw [Nat.cast_sub (by omega : 2 * n ≤ M)]; push_cast; ring

/-- Nonnegativity of the sum of `partIndex` over all odd-part partitions of perimeter `M`. -/
theorem sum_partIndex_oddWithPerimeter_nonneg (M : ℕ) :
    0 ≤ ∑ p ∈ oddWithPerimeter M, partIndex p.2 := by
  rw [← sumOddWithPerimeterParts_sub_eq_sum_partIndex]
  have hle := sumDistinctWithPerimeterParts_le_sumOddWithPerimeterParts M; omega

private lemma exists_oddPart4 (l : List ℕ) (m : ℕ) (hm_pos : 0 < m)
    (hpos : ∀ a ∈ l, 0 < a) (hodd : ∀ a ∈ l, Odd a) (hm_mem : m ∈ l)
    (hle : ∀ a ∈ l, a ≤ m) (hper : m + l.length - 1 = 4) :
    ∃ p : (l.sum).Partition, p.parts = ↑l ∧
      (⟨l.sum, p⟩ : Σ n : ℕ, n.Partition) ∈ oddWithPerimeter 4 ∧
      partIndex p = (l.length : ℤ) - 1 - ((m / 2 : ℕ) : ℤ) := by
  let p : (l.sum).Partition := ⟨↑l, fun ha ↦ hpos _ (Multiset.mem_coe.mp ha), Multiset.sum_coe l⟩
  have hmax : p.largestPart = m := (largestPart_eq_iff hm_pos).mpr
    ⟨Multiset.mem_coe.mpr hm_mem, fun a ha ↦ hle a (Multiset.mem_coe.mp ha)⟩
  have hcard : p.parts.card = l.length := by simp [p]
  refine ⟨p, rfl, (mem_oddWithPerimeter.mpr ⟨mem_withPerimeter.mpr ⟨hm_pos.trans_le
    (List.le_sum_of_mem hm_mem), by rw [perimeter_def, hmax, hcard, hper]⟩,
    fun a ha ↦ hodd a (Multiset.mem_coe.mp ha)⟩), by rw [partIndex_def, hcard, hmax]⟩

/-- Concrete `M = 4` signed-index example: `g(4) - h(4) = 3` and the three odd-part partitions
of perimeter `4` are `(3, 1)`, `(3, 3)`, and `(1, 1, 1, 1)` with `partIndex` `0`, `0`, and `3`. -/
theorem partIndex_oddWithPerimeter_four_example :
    (sumOddWithPerimeterParts 4 : ℤ) - (sumDistinctWithPerimeterParts 4 : ℤ) = 3 ∧
      ∑ p ∈ oddWithPerimeter 4, partIndex p.2 = 3 ∧
      ∃ (p₁ : (4 : ℕ).Partition) (p₂ : (6 : ℕ).Partition) (p₃ : (4 : ℕ).Partition),
        p₁.parts = ↑[3, 1] ∧ p₂.parts = ↑[3, 3] ∧ p₃.parts = ↑[1, 1, 1, 1] ∧
        (⟨4, p₁⟩ : Σ n : ℕ, n.Partition) ∈ oddWithPerimeter 4 ∧
        (⟨6, p₂⟩ : Σ n : ℕ, n.Partition) ∈ oddWithPerimeter 4 ∧
        (⟨4, p₃⟩ : Σ n : ℕ, n.Partition) ∈ oddWithPerimeter 4 ∧
        partIndex p₁ = 0 ∧ partIndex p₂ = 0 ∧ partIndex p₃ = 3 ∧
        oddWithPerimeter 4 = {⟨4, p₁⟩, ⟨6, p₂⟩, ⟨4, p₃⟩} := by
  have hsub4 : (sumOddWithPerimeterParts 4 : ℤ) - (sumDistinctWithPerimeterParts 4 : ℤ) = 3 := by
    rw [beck_vals_1_2_4_5.1.2.2.1, beck_vals_1_2_4_5.2.1.2.2.1]; norm_num
  have hidx4 : ∑ p ∈ oddWithPerimeter 4, partIndex p.2 = 3 := by
    rw [← sumOddWithPerimeterParts_sub_eq_sum_partIndex, hsub4]
  obtain ⟨p₁, hp₁_parts, hp₁_mem, hp₁_idx⟩ :=
    exists_oddPart4 [3, 1] 3 (by decide) (by decide) (by decide) (by decide) (by decide) rfl
  obtain ⟨p₂, hp₂_parts, hp₂_mem, hp₂_idx⟩ :=
    exists_oddPart4 [3, 3] 3 (by decide) (by decide) (by decide) (by decide) (by decide) rfl
  obtain ⟨p₃, hp₃_parts, hp₃_mem, hp₃_idx⟩ :=
    exists_oddPart4 [1, 1, 1, 1] 1 (by decide) (by decide) (by decide) (by decide) (by decide) rfl
  have h12 : (⟨4, p₁⟩ : Σ n : ℕ, n.Partition) ≠ ⟨6, p₂⟩ := fun h ↦ by cases h
  have h23 : (⟨6, p₂⟩ : Σ n : ℕ, n.Partition) ≠ ⟨4, p₃⟩ := fun h ↦ by cases h
  have h13 : (⟨4, p₁⟩ : Σ n : ℕ, n.Partition) ≠ ⟨4, p₃⟩ := fun h ↦ by
    have := congrArg (fun x : Σ n : ℕ, n.Partition ↦ x.2.parts.card) h
    dsimp only at this; rw [hp₁_parts, hp₃_parts] at this; simp at this
  have hset : oddWithPerimeter 4 = {⟨4, p₁⟩, ⟨6, p₂⟩, ⟨4, p₃⟩} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    · rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
        Finset.card_pair h23, card_oddWithPerimeter_eq_fib]; decide
  refine ⟨hsub4, hidx4, p₁, p₂, p₃, hp₁_parts, hp₂_parts, hp₃_parts, hp₁_mem, hp₂_mem, hp₃_mem,
    by simpa using hp₁_idx, by simpa using hp₂_idx, by simpa using hp₃_idx, hset⟩

/-! ### Cross-Section Bridges (`PerimeterBeck` ↔ `ModularPerimeter`) and Joint Witness -/

/-- The `r = 2` specialization of `regularWithPerimeter` equals `oddWithPerimeter`. -/
theorem regularWithPerimeter_two_eq_oddWithPerimeter (M : ℕ) :
    regularWithPerimeter 2 M = oddWithPerimeter M := by
  ext p; simp only [mem_regularWithPerimeter, mem_oddWithPerimeter, mem_withPerimeter, and_assoc]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun a _ ↦ ?_
  rw [← even_iff_two_dvd, Nat.not_even_iff_odd]

/-- The `r = 2` specialization of `countRestrictedWithPerimeter` equals `distinctWithPerimeter`. -/
theorem countRestrictedWithPerimeter_two_eq_distinctWithPerimeter (M : ℕ) :
    countRestrictedWithPerimeter 2 M = distinctWithPerimeter M := by
  ext p
  simp only [mem_countRestrictedWithPerimeter, mem_distinctWithPerimeter, mem_withPerimeter,
    and_assoc, Multiset.nodup_iff_count_le_one]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h a ↦ ?_, fun h a _ ↦ ?_⟩
  · by_cases ha : a ∈ p.2.parts
    · exact Nat.lt_succ_iff.mp (h a ha)
    · rw [Multiset.count_eq_zero.mpr ha]; omega
  · exact Nat.lt_succ_iff.mpr (h a)

/-- The `r = 2, d = 1` specialization of `modEqWithPerimeter` equals `oddWithPerimeter`. -/
theorem modEqWithPerimeter_two_one_eq_oddWithPerimeter (M : ℕ) :
    modEqWithPerimeter 2 1 M = oddWithPerimeter M := by
  ext p; simp only [mem_modEqWithPerimeter, mem_oddWithPerimeter, mem_withPerimeter, and_assoc]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun a _ ↦ ?_
  rw [Nat.ModEq, Nat.odd_iff]

private lemma card_regularWithPerimeter_three_five : #(regularWithPerimeter 3 5) = 9 := by
  have hmul := powerSeries_regularWithPerimeter_mul_eq (r := 3) (by decide) ℤ
  have hm_eq :
      (PowerSeries.mk fun m ↦ (#(regularWithPerimeter 3 m) : ℤ)) *
          ((1 - 2 * PowerSeries.X) * ((1 - PowerSeries.X) ^ 2 - PowerSeries.X ^ 3)) =
        let F := PowerSeries.mk fun m ↦ (#(regularWithPerimeter 3 m) : ℤ)
        F - 4 * (F * PowerSeries.X ^ 1) + 5 * (F * PowerSeries.X ^ 2) -
          3 * (F * PowerSeries.X ^ 3) + 2 * (F * PowerSeries.X ^ 4) := by ring
  have hrhs : (PowerSeries.X : PowerSeries ℤ) * ((1 - PowerSeries.X) ^ 2 - PowerSeries.X ^ 2) =
      PowerSeries.X - 2 * PowerSeries.X ^ 2 := by ring
  rw [mul_assoc, hm_eq, hrhs] at hmul
  have heval (M : ℕ) := congrArg (PowerSeries.coeff M) hmul
  have hc1 := heval 1; have hc2 := heval 2; have hc3 := heval 3
  have hc4 := heval 4; have hc5 := heval 5
  simp only [map_add, map_sub, PowerSeries.coeff_ofNat_mul, PowerSeries.coeff_mul_X_pow',
    PowerSeries.coeff_mk, PowerSeries.coeff_X, PowerSeries.coeff_X_pow] at hc1 hc2 hc3 hc4 hc5
  norm_num [regularWithPerimeter_zero] at hc1 hc2 hc3 hc4 hc5; omega

private lemma card_countRestrictedWithPerimeter_three_five :
    #(countRestrictedWithPerimeter 3 5) = 11 := by
  have hmul := powerSeries_countRestrictedWithPerimeter_mul_eq (r := 3) (by decide) ℤ
  have hden : (1 - ∑ k ∈ Finset.Icc 1 3, (PowerSeries.X : PowerSeries ℤ) ^ k) =
      1 - PowerSeries.X - PowerSeries.X ^ 2 - PowerSeries.X ^ 3 := by
    rw [show Finset.Icc 1 3 = {1, 2, 3} by decide, Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton, pow_one]; ring
  have hnum : (∑ k ∈ Finset.Ico 1 3, (PowerSeries.X : PowerSeries ℤ) ^ k) =
      PowerSeries.X + PowerSeries.X ^ 2 := by
    rw [show Finset.Ico 1 3 = {1, 2} by decide, Finset.sum_pair (by decide), pow_one]
  rw [hden, hnum] at hmul
  have heval (M : ℕ) := congrArg (PowerSeries.coeff M) hmul
  have hr1 := heval 1; have hr2 := heval 2; have hr3 := heval 3
  have hr4 := heval 4; have hr5 := heval 5
  simp only [mul_sub, mul_one, map_sub, map_add, PowerSeries.coeff_succ_mul_X,
    PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_mk, PowerSeries.coeff_X,
    PowerSeries.coeff_X_pow] at hr1 hr2 hr3 hr4 hr5
  norm_num [countRestrictedWithPerimeter_zero] at hr1 hr2 hr3 hr4 hr5; omega

/-- Concrete joint intended-domain witness at `M = 5, r = 3, d = 2` linking signed indices,
`1`-free unique-even partitions, modular congruence counts, and the `r = 3` failure of Glaisher's
identity at fixed perimeter. -/
theorem perimeter_generating_joint_witness :
    0 < ∑ p ∈ oddWithPerimeter 5, partIndex p.2 ∧
      #((oddExceptOneEvenWithPerimeter 5).filter fun p ↦ 1 ∉ p.2.parts) = 5 ∧
      #(modEqWithPerimeter 3 2 5) = 2 ∧
      #(regularWithPerimeter 3 5) < #(countRestrictedWithPerimeter 3 5) := by
  have hpart5 : 0 < ∑ p ∈ oddWithPerimeter 5, partIndex p.2 := by
    rw [← sumOddWithPerimeterParts_sub_eq_sum_partIndex, beck_vals_1_2_4_5.1.2.2.2,
      beck_vals_1_2_4_5.2.1.2.2.2]; norm_num
  have hbeck5 : #((oddExceptOneEvenWithPerimeter 5).filter fun p ↦ 1 ∉ p.2.parts) = 5 := by
    rw [← sumOddWithPerimeterParts_sub_eq_card_not_one_nat, beck_vals_1_2_4_5.1.2.2.2,
      beck_vals_1_2_4_5.2.1.2.2.2]
  exact ⟨hpart5, hbeck5, modular_perimeter_witnesses.1, by
    rw [card_regularWithPerimeter_three_five, card_countRestrictedWithPerimeter_three_five]
    decide⟩

end Nat.Partition

end Papers.arxiv_2204_00105
