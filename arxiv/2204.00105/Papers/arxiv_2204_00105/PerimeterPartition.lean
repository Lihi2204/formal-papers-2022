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

public import PaperLib.Combinatorics.Enumerative.PartitionStats
public import PaperLib.Combinatorics.Enumerative.RectangularPartition
public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import Mathlib.RingTheory.PowerSeries.WellKnown

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.Chain

/-!
# Perimeter Partitions, Gaussian $q$-Binomials, and Border Bit Strings

This module develops the combinatorics, bijective $q$-binomial generating series, and border-bit
coding of integer partitions of fixed perimeter $M = \lambda_1 + \ell(\lambda) - 1$:

- **Rectangular partition $q$-binomial theorem (`QAnalogue`)**:
  Proves that the coefficients of the universal Gaussian $q$-binomial polynomial
  $\binom{k + l}{k}_X \in R[X]$ over any semiring `R` count partitions inside a $k \times l$
  bounding box (`QAnalogue.coeff_polyQBinom_eq_card_rectPartitions` and
  `QAnalogue.sum_range_card_rectPartitions_mul_X_pow`).
- **Perimeter, index, and finite partition sets (`Nat.Partition`)**:
  Defines the perimeter `Nat.Partition.perimeter` and signed index `Nat.Partition.partIndex` of a
  partition $p \vdash n$, proves conjugation symmetry `Nat.Partition.perimeter_conjugate`, sharp
  two-sided bounds $M \le n \le \lfloor (M + 1)^2 / 4 \rfloor \le M^2$ on positive partitions of
  perimeter $M$, and packages the finite sets `Nat.Partition.withPerimeter` and
  `Nat.Partition.withPerimeterSize`.
- **Outer-hook bijection and $q$-binomial generating function (`Nat.Partition`)**:
  Constructs the explicit outer-hook equivalence `Nat.Partition.outerHookEquiv` between
  `withPerimeterSize (M + n) M` and $\bigsqcup_{j=0}^{M-1} \mathscr{P}_{j, M - 1 - j}(n)$, and
  deduces the polynomial and formal power-series identities
  `Nat.Partition.sum_Iic_card_withPerimeterSize_mul_X_pow` and
  `Nat.Partition.powerSeries_withPerimeterSize_eq`.
- **Border bit strings and enumeration (`Nat.Partition`)**:
  Encodes the boundary walk of a partition from bottom-left to top-right (`true` for East steps,
  `false` for North steps) via `Nat.Partition.borderBits`, relates conjugation to bit reversal and
  complement (`Nat.Partition.borderBits_conjugate`), proves that $n$ equals the inversion count of
  `true` before `false` (`Nat.Partition.sum_eq_card_inversions_borderBits`), constructs the
  explicit bijection `Nat.Partition.withPerimeterEquivBorderBits` onto valid border bit strings of
  length $M + 1$ (`Nat.Partition.borderBitStrings`), and deduces `#(withPerimeter M) = 2 ^ (M - 1)`
  for $M > 0$, together with concrete witnesses.

## Main declarations

- `QAnalogue.coeff_polyQBinom_eq_card_rectPartitions`,
  `QAnalogue.sum_range_card_rectPartitions_mul_X_pow`: Gaussian $q$-binomial coefficients as
  rectangular partition generating polynomials over any semiring `R`.
- `Nat.Partition.perimeter`, `Nat.Partition.partIndex`, `Nat.Partition.withPerimeter`,
  `Nat.Partition.withPerimeterSize`, `Nat.Partition.withPerimeterEquivSigma`,
  `Nat.Partition.card_withPerimeter_eq_sum_card_withPerimeterSize`: perimeter, signed index, bounds,
  conjugation symmetry, and finite-set stratification by size.
- `Nat.Partition.outerHookEquiv`, `Nat.Partition.card_withPerimeterSize_add`,
  `Nat.Partition.sum_Iic_card_withPerimeterSize_mul_X_pow`,
  `Nat.Partition.powerSeries_withPerimeterSize_eq`: outer-hook decomposition and $q$-binomial
  generating function for partitions of fixed perimeter.
- `Nat.Partition.borderBitsFrom`, `Nat.Partition.partsOfBitsFrom`,
  `Nat.Partition.borderBits`, `Nat.Partition.borderBitStrings`,
  `Nat.Partition.withPerimeterEquivBorderBits`, `Nat.Partition.card_withPerimeter`,
  `Nat.Partition.card_withPerimeter_eq`, `Nat.Partition.borderBits_conjugate`,
  `Nat.Partition.sum_eq_card_inversions_borderBits`, `Nat.Partition.perimeter_witness_twenty`,
  `Nat.Partition.perimeter_witness_three`: border bit encoding, inversion-sum formula, $2^{M - 1}$
  enumeration, conjugation duality, and explicit witnesses.

## Source correspondence

Source file: `main.tex` (Amdeberhan--Andrews--Ballantine):

- Section 1 (line 97, perimeter) and Section 6 (lines 416--417, signed index):
  `Nat.Partition.perimeter`, `Nat.Partition.partIndex`, `Nat.Partition.withPerimeter`,
  `Nat.Partition.withPerimeterSize`, `Nat.Partition.withPerimeterEquivSigma`,
  `Nat.Partition.card_withPerimeter_eq_sum_card_withPerimeterSize`,
  `Nat.Partition.perimeter_conjugate`, `Nat.Partition.le_sq_add_one_div_four_of_perimeter`,
  `Nat.Partition.perimeter_witness_three`.
- Section 2 (lines 175--182, border bit string representation, $(6, 6, 3, 2, 2, 1)$ example, and
  $2^{M - 1}$ fixed-perimeter enumeration): `Nat.Partition.borderBits`,
  `Nat.Partition.borderBitStrings`, `Nat.Partition.withPerimeterEquivBorderBits`,
  `Nat.Partition.card_withPerimeter`, `Nat.Partition.card_withPerimeter_eq`,
  `Nat.Partition.borderBits_conjugate`, `Nat.Partition.sum_eq_card_inversions_borderBits`,
  `Nat.Partition.perimeter_witness_twenty`.
- Section 2 (lines 190--197, unlabelled $q$-binomial generating function theorem and outer-hook
  proof): `QAnalogue.coeff_polyQBinom_eq_card_rectPartitions`,
  `QAnalogue.sum_range_card_rectPartitions_mul_X_pow`, `Nat.Partition.outerHookEquiv`,
  `Nat.Partition.card_withPerimeterSize_add`,
  `Nat.Partition.sum_Iic_card_withPerimeterSize_mul_X_pow`,
  `Nat.Partition.powerSeries_withPerimeterSize_eq`.
-/

@[expose] public section

namespace Papers.arxiv_2204_00105

open scoped Finset

/-! ### Rectangular Partition $q$-Binomial Theorem -/

namespace QAnalogue

open _root_.QAnalogue
open scoped Polynomial

private lemma card_rectPartitions_zero_left (l j : ℕ) :
    #(rectPartitions 0 l j) = if j = 0 then 1 else 0 := by
  by_cases hj : j = 0
  · subst hj
    have huniq : rectPartitions 0 l 0 = {Fin.elim0} := by
      ext lam
      rw [Finset.mem_singleton, mem_rectPartitions_iff]
      exact ⟨fun _ ↦ funext fun i ↦ Fin.elim0 i,
        fun h ↦ by subst h; exact ⟨fun a _ _ ↦ Fin.elim0 a, fun i ↦ Fin.elim0 i, by simp⟩⟩
    rw [huniq, Finset.card_singleton, ite_eq_left rfl]
  · have hemp : rectPartitions 0 l j = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun lam hlam ↦
      hj (by simpa using (mem_rectPartitions_iff.mp hlam).2.2.symm)
    rw [hemp, Finset.card_empty, ite_eq_right hj]

private lemma card_rectPartitions_zero_right (k j : ℕ) :
    #(rectPartitions k 0 j) = if j = 0 then 1 else 0 := by
  by_cases hj : j = 0
  · subst hj
    have huniq : rectPartitions k 0 0 = {fun _ ↦ 0} := by
      ext lam
      rw [Finset.mem_singleton, mem_rectPartitions_iff]
      exact ⟨fun h ↦ funext fun i ↦ Nat.le_zero.mp (h.2.1 i),
        fun h ↦ by subst h; exact ⟨fun _ _ _ ↦ le_rfl, fun _ ↦ le_rfl, by simp⟩⟩
    rw [huniq, Finset.card_singleton, ite_eq_left rfl]
  · have hemp : rectPartitions k 0 j = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun lam hlam ↦ by
      have hlam' := mem_rectPartitions_iff.mp hlam
      exact hj (hlam'.2.2.symm.trans (Finset.sum_eq_zero fun i _ ↦ Nat.le_zero.mp (hlam'.2.1 i)))
    rw [hemp, Finset.card_empty, ite_eq_right hj]

private lemma card_rectPartitions_succ_succ (k l j : ℕ) :
    #(rectPartitions (k + 1) (l + 1) j) =
      #(rectPartitions k (l + 1) j) +
        if k + 1 ≤ j then #(rectPartitions (k + 1) l (j - (k + 1))) else 0 := by
  classical
  rw [← Finset.card_filter_add_card_filter_not
    (s := rectPartitions (k + 1) (l + 1) j) (p := fun lam ↦ lam (Fin.last k) = 0)]
  congr 1
  · refine Finset.card_bij (fun lam _ i ↦ lam i.castSucc) ?_ ?_ ?_
    · intro lam hlam
      obtain ⟨⟨hanti, hle, hsum⟩, hlast⟩ := by
        simpa only [Finset.mem_filter, mem_rectPartitions_iff] using hlam
      rw [Fin.sum_univ_castSucc, hlast, add_zero] at hsum
      exact mem_rectPartitions_iff.mpr
        ⟨fun a b hab ↦ hanti (Fin.castSucc_le_castSucc_iff.mpr hab), fun i ↦ hle i.castSucc, hsum⟩
    · intro lam₁ hlam₁ lam₂ hlam₂ heq
      rw [Finset.mem_filter] at hlam₁ hlam₂
      funext i
      induction i using Fin.lastCases with
      | last => exact hlam₁.2.trans hlam₂.2.symm
      | cast i => exact congrFun heq i
    · intro mu hmu
      have hmu' := mem_rectPartitions_iff.mp hmu
      let f : Fin (k + 1) → ℕ := fun i ↦ if h : i.1 < k then mu ⟨i.1, h⟩ else 0
      have hf_cast : ∀ i : Fin k, f i.castSucc = mu i := fun i ↦ dite_eq_left i.2
      have hf_last : f (Fin.last k) = 0 := dite_eq_right (Nat.lt_irrefl k)
      refine ⟨f, Finset.mem_filter.mpr ⟨mem_rectPartitions_iff.mpr ⟨?_, ?_, ?_⟩, hf_last⟩,
        funext hf_cast⟩
      · intro a b hab
        by_cases hb : b.1 < k
        · have ha : a.1 < k := Nat.lt_of_le_of_lt (Fin.le_def.mp hab) hb
          simp only [f, dite_eq_left ha, dite_eq_left hb]
          exact hmu'.1 (Fin.le_def.mpr hab)
        · simp only [f, dite_eq_right hb]; exact Nat.zero_le _
      · intro i
        by_cases hi : i.1 < k
        · simp only [f, dite_eq_left hi]; exact hmu'.2.1 ⟨i.1, hi⟩
        · simp only [f, dite_eq_right hi]; exact Nat.zero_le _
      · rw [Fin.sum_univ_castSucc, hf_last, add_zero]; simp_rw [hf_cast]; exact hmu'.2.2
  · by_cases hj : k + 1 ≤ j
    · rw [ite_eq_left hj]
      refine Finset.card_bij (fun lam _ i ↦ lam i - 1) ?_ ?_ ?_
      · intro lam hlam
        obtain ⟨⟨hanti, hle, hsum⟩, hlast⟩ := by
          simpa only [Finset.mem_filter, mem_rectPartitions_iff] using hlam
        have hpos : ∀ i : Fin (k + 1), 1 ≤ lam i := fun i ↦
          Nat.succ_le_of_lt (Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero hlast) (hanti (Fin.le_last i)))
        have hsum_add : (∑ i : Fin (k + 1), (lam i - 1)) + (k + 1) = j := by
          calc
            (∑ i : Fin (k + 1), (lam i - 1)) + (k + 1)
                = ∑ i : Fin (k + 1), (lam i - 1 + 1) := by rw [Finset.sum_add_distrib]; simp
            _ = ∑ i : Fin (k + 1), lam i :=
                  Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hpos i)
            _ = j := hsum
        exact mem_rectPartitions_iff.mpr ⟨fun a b hab ↦ Nat.sub_le_sub_right (hanti hab) 1,
          fun i ↦ Nat.sub_le_of_le_add (hle i), Nat.eq_sub_of_add_eq hsum_add⟩
      · intro lam₁ hlam₁ lam₂ hlam₂ heq
        rw [Finset.mem_filter, mem_rectPartitions_iff] at hlam₁ hlam₂
        funext i
        have h1 : 1 ≤ lam₁ i := Nat.succ_le_of_lt
          (Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero hlam₁.2) (hlam₁.1.1 (Fin.le_last i)))
        have h2 : 1 ≤ lam₂ i := Nat.succ_le_of_lt
          (Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero hlam₂.2) (hlam₂.1.1 (Fin.le_last i)))
        have hi := congrFun heq i; omega
      · intro mu hmu
        have hmu' := mem_rectPartitions_iff.mp hmu
        refine ⟨fun i ↦ mu i + 1,
          Finset.mem_filter.mpr ⟨mem_rectPartitions_iff.mpr
            ⟨fun a b hab ↦ Nat.add_le_add_right (hmu'.1 hab) 1,
             fun i ↦ Nat.add_le_add_right (hmu'.2.1 i) 1,
             by rw [Finset.sum_add_distrib]; simp [hmu'.2.2, Nat.sub_add_cancel hj]⟩,
            Nat.succ_ne_zero _⟩,
          funext fun i ↦ Nat.add_sub_cancel (mu i) 1⟩
    · rw [ite_eq_right hj, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro lam hlam
      obtain ⟨⟨hanti, _, hsum⟩, hlast⟩ := by
        simpa only [Finset.mem_filter, mem_rectPartitions_iff] using hlam
      have hle_sum : k + 1 ≤ ∑ i : Fin (k + 1), lam i := by
        calc
          k + 1 = ∑ _i : Fin (k + 1), 1 := by simp
          _ ≤ ∑ i : Fin (k + 1), lam i := Finset.sum_le_sum fun i _ ↦
            Nat.succ_le_of_lt
              (Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero hlast) (hanti (Fin.le_last i)))
      omega

/-- The coefficient of $X^j$ in the Gaussian $q$-binomial polynomial
$\binom{k + l}{k}_X \in R[X]$ over any semiring `R` counts rectangular partitions of `j` inside a
$k \times l$ bounding box. -/
theorem coeff_polyQBinom_eq_card_rectPartitions (R : Type*) [Semiring R] (k l j : ℕ) :
    (polyQBinom R (k + l) k).coeff j = (#(rectPartitions k l j) : R) := by
  induction hsum : k + l generalizing k l j with
  | zero =>
    obtain ⟨rfl, rfl⟩ : k = 0 ∧ l = 0 := by omega
    rw [polyQBinom_zero_right, Polynomial.coeff_one, card_rectPartitions_zero_left]
    split_ifs <;> simp
  | succ s ih =>
    rcases k with _ | k
    · rw [polyQBinom_zero_right, Polynomial.coeff_one, card_rectPartitions_zero_left]
      split_ifs <;> simp
    · rcases l with _ | l
      · have hs : s + 1 = k + 1 := by omega
        rw [hs, polyQBinom_def, qBinom_self, Polynomial.coeff_one, card_rectPartitions_zero_right]
        split_ifs <;> simp
      · have hsplit : s + 1 = (k + (l + 1)) + 1 := by omega
        have hs : s = k + (l + 1) := by omega
        rw [hsplit, polyQBinom_succ_succ, Polynomial.coeff_add, Polynomial.coeff_X_pow_mul']
        have ih1 := ih (k + 1) l (j - (k + 1)) (by omega)
        have ih2 := ih k (l + 1) j (by omega)
        rw [hs] at ih1 ih2
        rw [ih1, ih2, card_rectPartitions_succ_succ]
        split_ifs with h
        · rw [Nat.cast_add, add_comm]
        · simp

/-- **Rectangular partition $q$-binomial theorem**: over any semiring `R`, the generating
polynomial of rectangular partitions in a $k \times l$ box equals the Gaussian $q$-binomial
polynomial $\binom{k + l}{k}_X \in R[X]$. -/
theorem sum_range_card_rectPartitions_mul_X_pow (R : Type*) [Semiring R] (k l : ℕ) :
    (∑ j ∈ Finset.range (k * l + 1),
        Polynomial.C (#(rectPartitions k l j) : R) * Polynomial.X ^ j) =
      polyQBinom R (k + l) k := by
  ext j
  rw [Polynomial.finsetSum_coeff, coeff_polyQBinom_eq_card_rectPartitions]
  simp only [Polynomial.coeff_C_mul_X_pow, eq_comm (a := j), Finset.sum_ite_eq', Finset.mem_range]
  split_ifs with hj
  · rfl
  · rw [card_rectPartitions_eq_zero_of_mul_lt (Nat.lt_of_not_ge fun h ↦ hj (Nat.lt_succ_of_le h)),
      Nat.cast_zero]

end QAnalogue

/-! ### Perimeter, Signed Index, and Finite Partition Sets -/

namespace Nat.Partition

open _root_.Nat.Partition

private lemma card_parts_pos_of_pos {n : ℕ} (hn : 0 < n) (p : n.Partition) :
    0 < p.parts.card :=
  Multiset.card_pos_iff_exists_mem.mpr ⟨p.largestPart, largestPart_mem_parts hn p⟩

/-- The **perimeter** of an integer partition `p : n.Partition`, defined as
`p.largestPart + p.parts.card - 1`. -/
def perimeter {n : ℕ} (p : n.Partition) : ℕ :=
  p.largestPart + p.parts.card - 1

/-- Definitional unfolding of `Nat.Partition.perimeter`. -/
theorem perimeter_def {n : ℕ} (p : n.Partition) :
    perimeter p = p.largestPart + p.parts.card - 1 := rfl

/-- The empty partition of `0` has perimeter `0`. -/
@[simp]
theorem perimeter_zero (p : _root_.Nat.Partition 0) : perimeter p = 0 := by simp [perimeter_def]

/-- Every partition of a positive integer `n > 0` has strictly positive perimeter. -/
theorem perimeter_pos {n : ℕ} (hn : 0 < n) (p : n.Partition) : 0 < perimeter p := by
  have h1 : 1 ≤ p.largestPart := largestPart_pos hn p
  have h2 : 1 ≤ p.parts.card := card_parts_pos_of_pos hn p
  rw [perimeter_def]; omega

/-- A partition has perimeter `0` if and only if `n = 0`. -/
theorem perimeter_eq_zero_iff {n : ℕ} {p : n.Partition} : perimeter p = 0 ↔ n = 0 :=
  ⟨fun h ↦ by by_contra hn; exact (perimeter_pos (Nat.pos_of_ne_zero hn) p).ne' h,
   by rintro rfl; exact perimeter_zero p⟩

/-- For `0 < n`, `p.perimeter + 1 = p.largestPart + p.parts.card`. -/
theorem perimeter_add_one {n : ℕ} (hn : 0 < n) (p : n.Partition) :
    perimeter p + 1 = p.largestPart + p.parts.card := by
  have h1 : 1 ≤ p.largestPart := largestPart_pos hn p
  have h2 : 1 ≤ p.parts.card := card_parts_pos_of_pos hn p
  rw [perimeter_def]; omega

/-- The largest part of `p` is bounded above by `p.perimeter`. -/
theorem largestPart_le_perimeter {n : ℕ} (p : n.Partition) : p.largestPart ≤ perimeter p := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hcard : 1 ≤ p.parts.card := card_parts_pos_of_pos hn p
    rw [perimeter_def]; omega

/-- The number of parts of `p` is bounded above by `p.perimeter`. -/
theorem card_parts_le_perimeter {n : ℕ} (p : n.Partition) : p.parts.card ≤ perimeter p := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hmax : 1 ≤ p.largestPart := largestPart_pos hn p
    rw [perimeter_def]; omega

/-- The perimeter of a partition of `n` is bounded above by `n`. -/
theorem perimeter_le {n : ℕ} (p : n.Partition) : perimeter p ≤ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hmem : p.largestPart ∈ p.parts := largestPart_mem_parts hn p
    have hsplit : p.largestPart + (p.parts.erase p.largestPart).sum = n := by
      simpa [p.parts_sum] using congrArg Multiset.sum (Multiset.cons_erase hmem)
    have htail : p.parts.card - 1 ≤ (p.parts.erase p.largestPart).sum := by
      have hcard : (p.parts.erase p.largestPart).card = p.parts.card - 1 :=
        Multiset.card_erase_of_mem hmem
      have hnsmul := (p.parts.erase p.largestPart).card_nsmul_le_sum (a := 1) fun x hx ↦
        p.parts_pos (Multiset.erase_subset _ _ hx)
      simpa [hcard] using hnsmul
    rw [perimeter_def]; omega

/-- Any partition of `n` with perimeter `M` satisfies `n ≤ M * M`. -/
theorem le_mul_self_of_perimeter {n M : ℕ} {p : n.Partition} (hp : perimeter p = M) :
    n ≤ M * M := by
  have hsum_le : n ≤ p.parts.card * p.largestPart := by
    have h := p.parts.sum_le_card_nsmul p.largestPart fun x hx ↦ le_largestPart_of_mem hx
    simpa [p.parts_sum, smul_eq_mul] using h
  exact hsum_le.trans (Nat.mul_le_mul (hp ▸ card_parts_le_perimeter p)
    (hp ▸ largestPart_le_perimeter p))

/-- Sharp quadratic perimeter upper bound in product form: `4 * n ≤ (M + 1) ^ 2`. -/
theorem four_mul_le_sq_of_perimeter {n M : ℕ} {p : n.Partition} (hp : perimeter p = M) :
    4 * n ≤ (M + 1) ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hsum_le : n ≤ p.parts.card * p.largestPart := by
      have h := p.parts.sum_le_card_nsmul p.largestPart fun x hx ↦ le_largestPart_of_mem hx
      simpa [p.parts_sum, smul_eq_mul] using h
    have hadd : p.largestPart + p.parts.card = M + 1 := hp ▸ (perimeter_add_one hn p).symm
    have hsq : 4 * (p.parts.card * p.largestPart) ≤ (p.largestPart + p.parts.card) ^ 2 := by
      zify; nlinarith [sq_nonneg ((p.largestPart : ℤ) - (p.parts.card : ℤ))]
    rw [hadd] at hsq
    exact (Nat.mul_le_mul_left 4 hsum_le).trans hsq

/-- Sharp quadratic perimeter upper bound: `n ≤ (M + 1) ^ 2 / 4`. -/
theorem le_sq_add_one_div_four_of_perimeter {n M : ℕ} {p : n.Partition} (hp : perimeter p = M) :
    n ≤ (M + 1) ^ 2 / 4 :=
  (Nat.le_div_iff_mul_le (by decide)).mpr (by rw [mul_comm]; exact four_mul_le_sq_of_perimeter hp)

/-- Conjugation preserves the perimeter of a partition. -/
@[simp]
theorem perimeter_conjugate {n : ℕ} (p : n.Partition) : perimeter p.conjugate = perimeter p := by
  rw [perimeter_def, perimeter_def, largestPart_conjugate, card_conjugate_parts, add_comm]

/-- The single-part partition `(n)` has perimeter `n`. -/
@[simp]
theorem perimeter_indiscrete (n : ℕ) : perimeter (indiscrete n) = n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [perimeter_def, largestPart_indiscrete, indiscrete_parts hn.ne', Multiset.card_singleton]
    omega

/-- The all-ones partition `(1^n)` has perimeter `n`. -/
theorem perimeter_ones (n : ℕ) : perimeter (TauCeti.Nat.Partition.ones n) = n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [perimeter_def, largestPart_ones hn, TauCeti.Nat.Partition.ones_parts,
      Multiset.card_replicate]
    omega

/-- The signed **index** of `p : n.Partition`: `p.parts.card - 1 - ⌊p.largestPart / 2⌋` in `ℤ`. -/
def partIndex {n : ℕ} (p : n.Partition) : ℤ :=
  (p.parts.card : ℤ) - 1 - ((p.largestPart / 2 : ℕ) : ℤ)

/-- Definitional unfolding of `Nat.Partition.partIndex`. -/
theorem partIndex_def {n : ℕ} (p : n.Partition) :
    partIndex p = (p.parts.card : ℤ) - 1 - ((p.largestPart / 2 : ℕ) : ℤ) := rfl

/-- The empty partition of `0` has signed index `-1`. -/
@[simp]
theorem partIndex_zero (p : _root_.Nat.Partition 0) : partIndex p = -1 := by simp [partIndex_def]

/-- For `0 < n`, the single-part partition `(n)` has signed index `-⌊n / 2⌋`. -/
theorem partIndex_indiscrete {n : ℕ} (hn : 0 < n) :
    partIndex (indiscrete n) = -((n / 2 : ℕ) : ℤ) := by
  rw [partIndex_def, indiscrete_parts hn.ne', Multiset.card_singleton, largestPart_indiscrete]
  norm_num

/-- For `0 < n`, the all-ones partition `(1^n)` has signed index `n - 1`. -/
theorem partIndex_ones {n : ℕ} (hn : 0 < n) :
    partIndex (TauCeti.Nat.Partition.ones n) = (n : ℤ) - 1 := by
  rw [partIndex_def, TauCeti.Nat.Partition.ones_parts, Multiset.card_replicate,
    largestPart_ones hn]
  norm_num

/-- For `0 < n` and `p.perimeter = M`, `p.partIndex = M - p.largestPart - ⌊p.largestPart / 2⌋`. -/
theorem partIndex_eq_sub_of_perimeter {n M : ℕ} (hn : 0 < n) {p : n.Partition}
    (hp : perimeter p = M) :
    partIndex p = (M : ℤ) - (p.largestPart : ℤ) - ((p.largestPart / 2 : ℕ) : ℤ) := by
  have hadd : (p.largestPart : ℤ) + (p.parts.card : ℤ) = (M : ℤ) + 1 := by
    exact_mod_cast hp ▸ (perimeter_add_one hn p).symm
  rw [partIndex_def]; omega

/-- Lower bound `-⌊M / 2⌋ ≤ p.partIndex` for any positive partition of perimeter `M`. -/
theorem neg_div_two_le_partIndex {n M : ℕ} (hn : 0 < n) {p : n.Partition}
    (hp : perimeter p = M) : -((M / 2 : ℕ) : ℤ) ≤ partIndex p := by
  have hcard : 1 ≤ p.parts.card := card_parts_pos_of_pos hn p
  have hdiv : p.largestPart / 2 ≤ M / 2 :=
    Nat.div_le_div_right (hp ▸ largestPart_le_perimeter p)
  rw [partIndex_def]; omega

/-- Upper bound `p.partIndex ≤ M - 1` for any partition of perimeter `M`. -/
theorem partIndex_le_sub_one {n M : ℕ} {p : n.Partition} (hp : perimeter p = M) :
    partIndex p ≤ (M : ℤ) - 1 := by
  have hcard : p.parts.card ≤ M := hp ▸ card_parts_le_perimeter p
  rw [partIndex_def]; omega

/-- The finite set of all positive integer partitions `(n, p)` with perimeter `M`. -/
def withPerimeter (M : ℕ) : Finset (Σ n : ℕ, n.Partition) :=
  ((Finset.Icc 1 (M * M)).sigma fun _ ↦ Finset.univ).filter fun p ↦ perimeter p.2 = M

/-- Definitional unfolding of `Nat.Partition.withPerimeter`. -/
theorem withPerimeter_def (M : ℕ) :
    withPerimeter M =
      ((Finset.Icc 1 (M * M)).sigma fun _ ↦ Finset.univ).filter fun p ↦ perimeter p.2 = M := rfl

/-- Membership characterization for `Nat.Partition.withPerimeter`. -/
@[simp, grind =]
theorem mem_withPerimeter {M : ℕ} {p : Σ n : ℕ, n.Partition} :
    p ∈ withPerimeter M ↔ 0 < p.1 ∧ perimeter p.2 = M := by
  rw [withPerimeter_def, Finset.mem_filter, Finset.mem_sigma, Finset.mem_Icc]
  exact ⟨fun ⟨⟨⟨h1, _⟩, _⟩, hp⟩ ↦ ⟨h1, hp⟩,
    fun ⟨hpos, hp⟩ ↦ ⟨⟨⟨hpos, le_mul_self_of_perimeter hp⟩, Finset.mem_univ _⟩, hp⟩⟩

/-- No positive partition has perimeter `0`. -/
@[simp]
theorem withPerimeter_zero : withPerimeter 0 = ∅ :=
  Finset.eq_empty_iff_forall_notMem.mpr fun ⟨_, p⟩ hp ↦
    (perimeter_pos (mem_withPerimeter.mp hp).1 p).ne' (mem_withPerimeter.mp hp).2

/-- The finite set of partitions of `n` having perimeter `M` (empty when `n = 0`). -/
def withPerimeterSize (n M : ℕ) : Finset n.Partition :=
  Finset.univ.filter fun p ↦ 0 < n ∧ perimeter p = M

/-- Definitional unfolding of `Nat.Partition.withPerimeterSize`. -/
theorem withPerimeterSize_def (n M : ℕ) :
    withPerimeterSize n M = Finset.univ.filter fun p ↦ 0 < n ∧ perimeter p = M := rfl

/-- Membership characterization for `Nat.Partition.withPerimeterSize`. -/
@[simp, grind =]
theorem mem_withPerimeterSize {n M : ℕ} {p : n.Partition} :
    p ∈ withPerimeterSize n M ↔ 0 < n ∧ perimeter p = M := by
  simp [withPerimeterSize_def]

/-- `withPerimeterSize 0 M = ∅`. -/
@[simp]
theorem withPerimeterSize_zero_left (M : ℕ) : withPerimeterSize 0 M = ∅ :=
  Finset.eq_empty_iff_forall_notMem.mpr fun _ hp ↦ Nat.lt_irrefl 0 (mem_withPerimeterSize.mp hp).1

/-- `withPerimeterSize n 0 = ∅`. -/
@[simp]
theorem withPerimeterSize_zero_right (n : ℕ) : withPerimeterSize n 0 = ∅ :=
  Finset.eq_empty_iff_forall_notMem.mpr fun p hp ↦
    (perimeter_pos (mem_withPerimeterSize.mp hp).1 p).ne' (mem_withPerimeterSize.mp hp).2

/-- If `n < M`, no partition of `n` has perimeter `M`. -/
theorem withPerimeterSize_eq_empty_of_lt {n M : ℕ} (h : n < M) : withPerimeterSize n M = ∅ :=
  Finset.eq_empty_iff_forall_notMem.mpr fun p hp ↦ by
    have hle := (mem_withPerimeterSize.mp hp).2 ▸ perimeter_le p; omega

/-- If `(M + 1) ^ 2 / 4 < n`, no partition of `n` has perimeter `M`. -/
theorem withPerimeterSize_eq_empty_of_sq_add_one_div_four_lt {n M : ℕ}
    (h : (M + 1) ^ 2 / 4 < n) : withPerimeterSize n M = ∅ :=
  Finset.eq_empty_iff_forall_notMem.mpr fun p hp ↦ by
    have hle := le_sq_add_one_div_four_of_perimeter (mem_withPerimeterSize.mp hp).2; omega

/-- Two-sided size bounds on any entry of `withPerimeter M`. -/
theorem le_of_mem_withPerimeter {M : ℕ} {p : Σ n : ℕ, n.Partition} (hp : p ∈ withPerimeter M) :
    M ≤ p.1 ∧ p.1 ≤ (M + 1) ^ 2 / 4 :=
  ⟨(mem_withPerimeter.mp hp).2 ▸ perimeter_le p.2,
   le_sq_add_one_div_four_of_perimeter (mem_withPerimeter.mp hp).2⟩

/-- Stratification equivalence between `withPerimeter M` and the dependent sum of
`withPerimeterSize n.1 M` over `n ∈ Finset.Icc 1 (M * M)`. -/
def withPerimeterEquivSigma (M : ℕ) :
    withPerimeter M ≃ Σ n : Finset.Icc 1 (M * M), withPerimeterSize n.1 M where
  toFun p :=
    let hp := mem_withPerimeter.mp p.2
    ⟨⟨p.1.1, Finset.mem_Icc.mpr ⟨hp.1, le_mul_self_of_perimeter hp.2⟩⟩,
      ⟨p.1.2, mem_withPerimeterSize.mpr hp⟩⟩
  invFun q := ⟨⟨q.1.1, q.2.1⟩, mem_withPerimeter.mpr (mem_withPerimeterSize.mp q.2.2)⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Forward size projection of `Nat.Partition.withPerimeterEquivSigma`. -/
@[simp]
theorem withPerimeterEquivSigma_apply_fst_val (M : ℕ) (p : withPerimeter M) :
    ((withPerimeterEquivSigma M p).1 : ℕ) = p.1.1 := rfl

/-- Forward parts multiset of `Nat.Partition.withPerimeterEquivSigma`. -/
@[simp]
theorem withPerimeterEquivSigma_apply_snd_parts (M : ℕ) (p : withPerimeter M) :
    (withPerimeterEquivSigma M p).2.1.parts = p.1.2.parts := rfl

/-- Inverse evaluation of `Nat.Partition.withPerimeterEquivSigma`. -/
@[simp]
theorem withPerimeterEquivSigma_symm_apply_coe (M : ℕ)
    (q : Σ n : Finset.Icc 1 (M * M), withPerimeterSize n.1 M) :
    ((withPerimeterEquivSigma M).symm q : Σ n : ℕ, n.Partition) = ⟨q.1.1, q.2.1⟩ := rfl

/-- Total count of perimeter-`M` partitions as a sum of fixed-size counts over `1 ≤ n ≤ M^2`. -/
theorem card_withPerimeter_eq_sum_card_withPerimeterSize (M : ℕ) :
    #(withPerimeter M) = ∑ n ∈ Finset.Icc 1 (M * M), #(withPerimeterSize n M) := by
  rw [← Fintype.card_coe, Fintype.card_congr (withPerimeterEquivSigma M), Fintype.card_sigma]
  simp_rw [Fintype.card_coe]
  exact Finset.sum_attach (Finset.Icc 1 (M * M)) fun n ↦ #(withPerimeterSize n M)

/-- Total count of perimeter-`M` partitions summed over `0 ≤ n ≤ M^2`. -/
theorem card_withPerimeter_eq_sum_Iic_card_withPerimeterSize (M : ℕ) :
    #(withPerimeter M) = ∑ n ∈ Finset.Iic (M * M), #(withPerimeterSize n M) := by
  have hIic : Finset.Iic (M * M) = insert 0 (Finset.Icc 1 (M * M)) := by
    ext x; simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [card_withPerimeter_eq_sum_card_withPerimeterSize, hIic, Finset.sum_insert (by simp),
    withPerimeterSize_zero_left, Finset.card_empty, zero_add]

end Nat.Partition

/-! ### Outer-Hook Bijection and $q$-Binomial Generating Function -/

namespace Nat.Partition

open _root_.Nat.Partition
open scoped Polynomial

/-- The largest entry of `p.parts.sort (· ≥ ·)` equals `p.largestPart`. -/
theorem sort_ge_head_eq_largestPart {n : ℕ} (hn : 0 < n) (p : n.Partition)
    (hlen : 0 < (p.parts.sort (· ≥ ·)).length) :
    (p.parts.sort (· ≥ ·))[0]'hlen = p.largestPart := by
  set s := p.parts.sort (· ≥ ·)
  have hle : s[0] ≤ p.largestPart :=
    le_largestPart_of_mem ((Multiset.mem_sort (· ≥ ·)).mp (List.getElem_mem hlen))
  obtain ⟨k, hk, hget⟩ :=
    List.getElem_of_mem ((Multiset.mem_sort (· ≥ ·)).mpr (largestPart_mem_parts hn p))
  have hge : p.largestPart ≤ s[0] := by
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · rw [hget]
    · rw [← hget]
      exact (List.pairwise_iff_getElem.mp (Multiset.pairwise_sort p.parts (· ≥ ·)))
        0 k hlen hk hkpos
  exact le_antisymm hle hge

private lemma sigma_rect_eq {M n : ℕ} {x y : Σ j : Fin M, rectPartitions j.1 (M - 1 - j.1) n}
    (h1 : x.1 = y.1)
    (h2 : ∀ (i : Fin y.1.1) (hi : i.1 < x.1.1),
      (x.2 : Fin x.1.1 → ℕ) ⟨i.1, hi⟩ = (y.2 : Fin y.1.1 → ℕ) i) :
    x = y := by
  rcases x with ⟨j₁, v₁⟩; rcases y with ⟨j₂, v₂⟩
  dsimp only at h1; subst h1
  congr 1; apply Subtype.ext; funext i; exact h2 i i.2

/-- **Outer-hook bijection**: for `0 < M` and `n : ℕ`, removing the top row (length `M - j`) and
first column (height `j + 1`) from a partition of `M + n` of perimeter `M` yields an explicit
bijection with $\bigsqcup_{j=0}^{M-1} \mathscr{P}_{j, M - 1 - j}(n)$. -/
def outerHookEquiv (M n : ℕ) (hM : 0 < M) :
    withPerimeterSize (M + n) M ≃ Σ j : Fin M, rectPartitions j.1 (M - 1 - j.1) n where
  toFun p :=
    let hp := mem_withPerimeterSize.mp p.2
    let s := p.1.parts.sort (· ≥ ·)
    have hcard_pos : 0 < p.1.parts.card :=
      Multiset.card_pos_iff_exists_mem.mpr ⟨_, largestPart_mem_parts hp.1 p.1⟩
    have hadd : p.1.largestPart + p.1.parts.card = M + 1 := by
      have h1 := perimeter_add_one hp.1 p.1
      rw [hp.2] at h1
      exact h1.symm
    have hmax_pos : 1 ≤ p.1.largestPart := largestPart_pos hp.1 p.1
    have hslen : s.length = p.1.parts.card := Multiset.length_sort (· ≥ ·)
    let j : Fin M := ⟨p.1.parts.card - 1, by omega⟩
    let lam : Fin j.1 → ℕ := fun i ↦ s[i.1 + 1]'(by rw [hslen]; exact Nat.add_lt_of_lt_sub i.2) - 1
    have hs0 : s[0]'(by omega) = p.1.largestPart := sort_ge_head_eq_largestPart hp.1 p.1 _
    have hpair : s.Pairwise (· ≥ ·) := Multiset.pairwise_sort p.1.parts (· ≥ ·)
    have hmem_pos : ∀ i : Fin j.1,
        1 ≤ s[i.1 + 1]'(by rw [hslen]; exact Nat.add_lt_of_lt_sub i.2) := fun i ↦
      p.1.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp (List.getElem_mem _))
    have hlam_mem : lam ∈ rectPartitions j.1 (M - 1 - j.1) n := by
      refine mem_rectPartitions_iff.mpr ⟨?_, ?_, ?_⟩
      · intro a b hab
        rcases eq_or_lt_of_le hab with rfl | hlt
        · exact le_rfl
        · have ha_lt : a.1 + 1 < s.length := by rw [hslen]; exact Nat.add_lt_of_lt_sub a.2
          have hb_lt : b.1 + 1 < s.length := by rw [hslen]; exact Nat.add_lt_of_lt_sub b.2
          exact Nat.sub_le_sub_right
            ((List.pairwise_iff_getElem.mp hpair) (a.1 + 1) (b.1 + 1) ha_lt hb_lt (by omega)) 1
      · intro i
        have hi_lt : i.1 + 1 < s.length := by rw [hslen]; exact Nat.add_lt_of_lt_sub i.2
        have hle0 := (List.pairwise_iff_getElem.mp hpair) 0 (i.1 + 1) (by omega) hi_lt
          (Nat.succ_pos i.1)
        rw [hs0] at hle0
        have hj_eq : j.1 = p.1.parts.card - 1 := rfl
        dsimp only [lam]; omega
      · have hcons : s = s[0]'(by omega) :: List.ofFn fun i : Fin j.1 ↦
            s[i.1 + 1]'(by rw [hslen]; exact Nat.add_lt_of_lt_sub i.2) := by
          refine List.ext_getElem (by simp [hslen, j]; omega) fun r hr1 hr2 ↦ ?_
          rcases r with _ | r
          · simp
          · simp
        have hsum_split : p.1.largestPart +
            ∑ i : Fin j.1, s[i.1 + 1]'(by rw [hslen]; exact Nat.add_lt_of_lt_sub i.2) = M + n := by
          have h' := congrArg List.sum hcons
          rw [_root_.Nat.Partition.sum_sort_parts, hs0, List.sum_cons, List.sum_ofFn] at h'
          exact h'.symm
        have hsum_lam : (∑ i : Fin j.1, lam i) + j.1 =
            ∑ i : Fin j.1, s[i.1 + 1]'(by rw [hslen]; exact Nat.add_lt_of_lt_sub i.2) := by
          calc
            (∑ i : Fin j.1, lam i) + j.1
                = ∑ i : Fin j.1, (lam i + 1) := by rw [Finset.sum_add_distrib]; simp
            _ = ∑ i : Fin j.1, s[i.1 + 1]'(by rw [hslen]; exact Nat.add_lt_of_lt_sub i.2) :=
              Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hmem_pos i)
        have hj_eq : j.1 = p.1.parts.card - 1 := rfl
        omega
    ⟨j, ⟨lam, hlam_mem⟩⟩
  invFun x :=
    let j := x.1
    let lam := x.2
    have hlam := mem_rectPartitions_iff.mp lam.2
    let l : List ℕ := (M - j.1) :: List.ofFn fun i : Fin j.1 ↦ lam.1 i + 1
    have hl_pos : ∀ {a}, a ∈ (↑l : Multiset ℕ) → 0 < a := by
      intro a ha
      rw [Multiset.mem_coe, List.mem_cons] at ha
      rcases ha with rfl | ha
      · exact Nat.sub_pos_of_lt j.2
      · rw [List.mem_ofFn] at ha; obtain ⟨i, hia⟩ := ha; rw [← hia]; exact Nat.succ_pos _
    have hl_sum : (↑l : Multiset ℕ).sum = M + n := by
      rw [Multiset.sum_coe, List.sum_cons, List.sum_ofFn, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_fin, smul_eq_mul, mul_one, hlam.2.2]
      have hj : j.1 < M := j.2; omega
    let q : (M + n).Partition := ⟨↑l, hl_pos, hl_sum⟩
    have hq_perim : perimeter q = M := by
      have hcard_q : q.parts.card = j.1 + 1 := by simp [q, l]
      have hmax_q : q.largestPart = M - j.1 := by
        rw [largestPart_eq_iff (Nat.sub_pos_of_lt j.2)]
        refine ⟨by simp [q, l], fun a ha ↦ ?_⟩
        change a ∈ (↑l : Multiset ℕ) at ha
        rw [Multiset.mem_coe, List.mem_cons, List.mem_ofFn] at ha
        rcases ha with rfl | ⟨i, hia⟩
        · exact le_rfl
        · rw [← hia]; have hi := hlam.2.1 i; have hj : j.1 < M := j.2; omega
      rw [perimeter_def, hmax_q, hcard_q]
      have hj : j.1 < M := j.2; omega
    ⟨q, mem_withPerimeterSize.mpr ⟨Nat.lt_of_lt_of_le hM (Nat.le_add_right M n), hq_perim⟩⟩
  left_inv p := by
    apply Subtype.ext; apply _root_.Nat.Partition.sort_parts_injective
    set hp := mem_withPerimeterSize.mp p.2
    set s := p.1.parts.sort (· ≥ ·)
    have hcard_pos : 0 < p.1.parts.card := card_parts_pos_of_pos hp.1 p.1
    have hadd : p.1.largestPart + p.1.parts.card = M + 1 := by
      have h1 := perimeter_add_one hp.1 p.1; rw [hp.2] at h1; exact h1.symm
    have hslen : s.length = p.1.parts.card := Multiset.length_sort (· ≥ ·)
    have hs0 : s[0]'(by omega) = p.1.largestPart := sort_ge_head_eq_largestPart hp.1 p.1 _
    let l : List ℕ := (M - (p.1.parts.card - 1)) ::
      List.ofFn fun i : Fin (p.1.parts.card - 1) ↦ (s[i.1 + 1]'(by rw [hslen]; omega) - 1) + 1
    have hls : l = s := by
      refine List.ext_getElem (by simp [l, hslen]; omega) fun r hr1 hr2 ↦ ?_
      rcases r with _ | r
      · simp only [l, List.getElem_cons_zero]; rw [hs0]; omega
      · simp only [l, List.getElem_cons_succ, List.getElem_ofFn]
        exact Nat.sub_add_cancel
          (p.1.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp (List.getElem_mem _)))
    change (↑l : Multiset ℕ).sort (· ≥ ·) = s
    rw [hls, Multiset.sort_eq]
  right_inv x := by
    rcases x with ⟨j, ⟨lam, hlam⟩⟩
    have hlam' := mem_rectPartitions_iff.mp hlam
    let l : List ℕ := (M - j.1) :: List.ofFn fun i : Fin j.1 ↦ lam i + 1
    have hpair : l.Pairwise (· ≥ ·) := by
      rw [List.pairwise_cons]
      refine ⟨fun a ha ↦ ?_, List.pairwise_iff_getElem.mpr fun a b ha hb hab ↦ ?_⟩
      · rw [List.mem_ofFn] at ha; obtain ⟨i, hia⟩ := ha; rw [← hia]
        have hi := hlam'.2.1 i; have hj : j.1 < M := j.2; omega
      · simp only [List.length_ofFn] at ha hb; simp only [List.getElem_ofFn]
        exact Nat.add_le_add_right (hlam'.1 (Fin.le_def.mpr hab.le)) 1
    have hsort : ((↑l : Multiset ℕ).sort (· ≥ ·)) = l :=
      ((Multiset.coe_eq_coe.mp (Multiset.sort_eq (↑l : Multiset ℕ) (· ≥ ·))).eq_of_pairwise'
        (Multiset.pairwise_sort _ _) hpair)
    have hcard_eq : (↑l : Multiset ℕ).card = j.1 + 1 := by simp [l]
    have hj_eq : (⟨(↑l : Multiset ℕ).card - 1,
        by rw [hcard_eq, Nat.add_sub_cancel]; exact j.2⟩ : Fin M) = j := by
      ext; simp [hcard_eq]
    refine sigma_rect_eq hj_eq fun i hi ↦ ?_
    have hi_lt : i.1 < j.1 := i.2
    have hlen_sort : ((↑l : Multiset ℕ).sort (· ≥ ·)).length = j.1 + 1 := by
      rw [Multiset.length_sort]; simp [l]
    have hget_sort : ((↑l : Multiset ℕ).sort (· ≥ ·))[i.1 + 1]'(by rw [hlen_sort]; omega) =
        lam i + 1 := by
      simp_rw [hsort]
      simp [l]
    change ((↑l : Multiset ℕ).sort (· ≥ ·))[i.1 + 1]'(by rw [hlen_sort]; omega) - 1 = lam i
    rw [hget_sort]
    exact Nat.add_sub_cancel (lam i) 1

/-- Forward first-coordinate projection of `Nat.Partition.outerHookEquiv`. -/
@[simp]
theorem outerHookEquiv_apply_fst_val (M n : ℕ) (hM : 0 < M) (p : withPerimeterSize (M + n) M) :
    ((outerHookEquiv M n hM p).1 : ℕ) = p.1.parts.card - 1 := rfl

/-- Inverse parts multiset of `Nat.Partition.outerHookEquiv`. -/
@[simp]
theorem outerHookEquiv_symm_apply_parts (M n : ℕ) (hM : 0 < M)
    (x : Σ j : Fin M, rectPartitions j.1 (M - 1 - j.1) n) :
    ((outerHookEquiv M n hM).symm x).1.parts =
      ↑((M - x.1.1) :: List.ofFn fun i : Fin x.1.1 ↦ (x.2 : Fin x.1.1 → ℕ) i + 1) := rfl

/-- Unconditional outer-hook counting identity: for all `M, n : ℕ`,
`#(withPerimeterSize (M + n) M) = ∑ j ∈ Finset.range M, #(rectPartitions j (M - 1 - j) n)`. -/
theorem card_withPerimeterSize_add (M n : ℕ) :
    #(withPerimeterSize (M + n) M) =
      ∑ j ∈ Finset.range M, #(rectPartitions j (M - 1 - j) n) := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  · rw [← Fintype.card_coe, Fintype.card_congr (outerHookEquiv M n hM), Fintype.card_sigma,
      Fin.sum_univ_eq_sum_range (fun j ↦ Fintype.card (rectPartitions j (M - 1 - j) n)) M]
    simp_rw [Fintype.card_coe]

/-- Fixed-perimeter generating polynomial over any semiring `R`:
`∑ m ≤ M^2, #(withPerimeterSize m M) * X ^ m = X ^ M * ∑ j < M, polyQBinom R (M - 1) j`. -/
theorem sum_Iic_card_withPerimeterSize_mul_X_pow (R : Type*) [Semiring R] (M : ℕ) :
    (∑ m ∈ Finset.Iic (M * M),
        Polynomial.C (#(withPerimeterSize m M) : R) * Polynomial.X ^ m) =
      Polynomial.X ^ M * ∑ j ∈ Finset.range M, _root_.QAnalogue.polyQBinom R (M - 1) j := by
  ext r
  rw [Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow_mul']
  simp only [Polynomial.coeff_C_mul_X_pow, eq_comm (a := r), Finset.sum_ite_eq', Finset.mem_Iic]
  by_cases hrM : r ≤ M * M <;> by_cases hrmul : M ≤ r
  · simp only [hrM, hrmul, ↓reduceIte]
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hrmul
    rw [Polynomial.finsetSum_coeff, card_withPerimeterSize_add, Nat.cast_sum,
      Nat.add_sub_cancel_left]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjadd : j + (M - 1 - j) = M - 1 := by have := Finset.mem_range.mp hj; omega
    rw [← hjadd, QAnalogue.coeff_polyQBinom_eq_card_rectPartitions, hjadd]
  · simp only [hrM, hrmul, ↓reduceIte]
    rw [withPerimeterSize_eq_empty_of_lt (Nat.lt_of_not_ge hrmul), Finset.card_empty, Nat.cast_zero]
  · simp only [hrM, hrmul, ↓reduceIte]
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hrmul
    have hemp : withPerimeterSize (M + n) M = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
      fun p hp ↦ by have := le_mul_self_of_perimeter (mem_withPerimeterSize.mp hp).2; omega
    have hrhs : (∑ j ∈ Finset.range M, _root_.QAnalogue.polyQBinom R (M - 1) j).coeff n = 0 := by
      rw [Polynomial.finsetSum_coeff]
      calc
        ∑ j ∈ Finset.range M, (_root_.QAnalogue.polyQBinom R (M - 1) j).coeff n
            = ∑ j ∈ Finset.range M, (#(rectPartitions j (M - 1 - j) n) : R) := by
              refine Finset.sum_congr rfl fun j hj ↦ ?_
              have hjadd : j + (M - 1 - j) = M - 1 := by have := Finset.mem_range.mp hj; omega
              rw [← hjadd, QAnalogue.coeff_polyQBinom_eq_card_rectPartitions, hjadd]
        _ = (#(withPerimeterSize (M + n) M) : R) := by
              rw [← Nat.cast_sum, ← card_withPerimeterSize_add]
        _ = 0 := by rw [hemp, Finset.card_empty, Nat.cast_zero]
    rw [Nat.add_sub_cancel_left, hrhs]
  · simp only [hrM, hrmul, ↓reduceIte]

/-- Formal power-series identity in `(Polynomial R)⟦X⟧` equating the two-variable perimeter-size
generating function with the $q$-binomial sum series. -/
theorem powerSeries_withPerimeterSize_eq (R : Type*) [Semiring R] :
    PowerSeries.mk
        (fun M : ℕ ↦ ∑ m ∈ Finset.Iic (M * M),
          Polynomial.C (#(withPerimeterSize m M) : R) * Polynomial.X ^ m) =
      PowerSeries.mk
        (fun M : ℕ ↦
          Polynomial.X ^ M * ∑ j ∈ Finset.range M, _root_.QAnalogue.polyQBinom R (M - 1) j) :=
  congrArg PowerSeries.mk (funext (sum_Iic_card_withPerimeterSize_mul_X_pow R))

end Nat.Partition

/-! ### Border Bit Strings, Conjugation Duality, and $2^{M - 1}$ Enumeration -/

namespace Nat.Partition

open _root_.Nat.Partition

/-- Encode a weakly increasing list of parts starting from baseline `prev` into a boundary
walk (`true` for East, `false` for North). -/
def borderBitsFrom : ℕ → List ℕ → List Bool
  | _, [] => []
  | prev, a :: l => List.replicate (a - prev) true ++ false :: borderBitsFrom a l

/-- Decode a boundary walk (`true` for East, `false` for North) starting at column `x` into a
weakly increasing list of row lengths. -/
def partsOfBitsFrom (x : ℕ) : List Bool → List ℕ
  | [] => []
  | true :: bs => partsOfBitsFrom (x + 1) bs
  | false :: bs => x :: partsOfBitsFrom x bs

@[simp] lemma borderBitsFrom_nil (prev : ℕ) : borderBitsFrom prev [] = [] := rfl

@[simp] lemma borderBitsFrom_cons (prev a : ℕ) (l : List ℕ) :
    borderBitsFrom prev (a :: l) = List.replicate (a - prev) true ++ false :: borderBitsFrom a l :=
  rfl

@[simp] lemma partsOfBitsFrom_nil (x : ℕ) : partsOfBitsFrom x [] = [] := rfl

@[simp] lemma partsOfBitsFrom_cons_true (x : ℕ) (bs : List Bool) :
    partsOfBitsFrom x (true :: bs) = partsOfBitsFrom (x + 1) bs := rfl

@[simp] lemma partsOfBitsFrom_cons_false (x : ℕ) (bs : List Bool) :
    partsOfBitsFrom x (false :: bs) = x :: partsOfBitsFrom x bs := rfl

private lemma partsOfBitsFrom_replicate_true_append (k x : ℕ) (bs : List Bool) :
    partsOfBitsFrom x (List.replicate k true ++ bs) = partsOfBitsFrom (x + k) bs := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, partsOfBitsFrom_cons_true, ih]
    congr 1; omega

private lemma partsOfBitsFrom_borderBitsFrom (prev : ℕ) (l : List ℕ)
    (h : (prev :: l).IsChain (· ≤ ·)) :
    partsOfBitsFrom prev (borderBitsFrom prev l) = l := by
  induction l generalizing prev with
  | nil => rfl
  | cons a l ih =>
    rw [borderBitsFrom_cons, partsOfBitsFrom_replicate_true_append,
      Nat.add_sub_cancel' h.rel, partsOfBitsFrom_cons_false, ih a h.of_cons]

private lemma partsOfBitsFrom_add (x y : ℕ) (bs : List Bool) :
    partsOfBitsFrom (x + y) bs = (partsOfBitsFrom x bs).map (· + y) := by
  induction bs generalizing x with
  | nil => rfl
  | cons b bs ih =>
    cases b with
    | true => simp [show x + y + 1 = (x + 1) + y by omega, ih (x + 1)]
    | false => simp [ih x]

private lemma partsOfBitsFrom_append_true (x : ℕ) (bs : List Bool) :
    partsOfBitsFrom x (bs ++ [true]) = partsOfBitsFrom x bs := by
  induction bs generalizing x with
  | nil => rfl
  | cons b bs ih => cases b <;> [exact congrArg (x :: ·) (ih x); exact ih (x + 1)]

private lemma partsOfBitsFrom_append_false (x : ℕ) (bs : List Bool) :
    partsOfBitsFrom x (bs ++ [false]) = partsOfBitsFrom x bs ++ [x + bs.count true] := by
  induction bs generalizing x with
  | nil => rfl
  | cons b bs ih =>
    cases b with
    | true =>
      rw [List.cons_append, partsOfBitsFrom_cons_true, ih (x + 1), List.count_cons_self,
        partsOfBitsFrom_cons_true]
      congr 2; omega
    | false =>
      rw [List.cons_append, partsOfBitsFrom_cons_false, ih x, List.count_cons_of_ne (by decide)]
      rfl

private lemma length_partsOfBitsFrom (x : ℕ) (bs : List Bool) :
    (partsOfBitsFrom x bs).length = bs.count false := by
  induction bs generalizing x with
  | nil => rfl
  | cons b bs ih => cases b <;> simp [ih]

/-- Every part decoded by `partsOfBitsFrom x bs` is at least `x`. -/
theorem mem_partsOfBitsFrom_ge {x : ℕ} {bs : List Bool} {a : ℕ}
    (ha : a ∈ partsOfBitsFrom x bs) : x ≤ a := by
  induction bs generalizing x with
  | nil => contradiction
  | cons b bs ih =>
    cases b with
    | true => exact (Nat.le_succ x).trans (ih ha)
    | false =>
      rw [partsOfBitsFrom_cons_false, List.mem_cons] at ha
      exact ha.elim (fun h ↦ h ▸ le_rfl) ih

/-- The parts list decoded by `partsOfBitsFrom x bs` is weakly increasing. -/
theorem isChain_partsOfBitsFrom (x : ℕ) (bs : List Bool) :
    (partsOfBitsFrom x bs).IsChain (· ≤ ·) := by
  induction bs generalizing x with
  | nil => exact .nil
  | cons b bs ih =>
    cases b with
    | true => exact ih (x + 1)
    | false =>
      rw [partsOfBitsFrom_cons_false, List.isChain_cons]
      exact ⟨fun y hy ↦ mem_partsOfBitsFrom_ge (List.mem_of_mem_head? hy), ih x⟩

/-- If `bs` ends in `false`, `partsOfBitsFrom x bs` is nonempty. -/
theorem partsOfBitsFrom_ne_nil_of_getLast? {x : ℕ} {bs : List Bool}
    (hlast : bs.getLast? = some false) : partsOfBitsFrom x bs ≠ [] := by
  have hpos : 0 < (partsOfBitsFrom x bs).length := by
    rw [length_partsOfBitsFrom, List.count_pos_iff]
    exact List.mem_of_getLast? hlast
  exact List.ne_nil_of_length_pos hpos

/-- Encoding `partsOfBitsFrom x bs` recovers `bs` whenever `bs` ends with `false`. -/
theorem borderBitsFrom_partsOfBitsFrom {x : ℕ} {bs : List Bool}
    (hlast : bs.getLast? = some false) :
    borderBitsFrom x (partsOfBitsFrom x bs) = bs := by
  induction bs generalizing x with
  | nil => simp at hlast
  | cons b bs ih =>
    cases b with
    | false =>
      rw [partsOfBitsFrom_cons_false, borderBitsFrom_cons, Nat.sub_self, List.replicate_zero,
        List.nil_append]
      cases bs with
      | nil => rfl
      | cons c cs => rw [List.getLast?_cons_cons] at hlast; rw [ih hlast]
    | true =>
      cases bs with
      | nil => simp at hlast
      | cons c cs =>
        have hlast' : (c :: cs).getLast? = some false := by simpa using hlast
        obtain ⟨a, rest, hcons⟩ :=
          List.exists_cons_of_ne_nil (partsOfBitsFrom_ne_nil_of_getLast? (x := x + 1) hlast')
        have ha : x + 1 ≤ a := mem_partsOfBitsFrom_ge (hcons ▸ List.mem_cons_self)
        rw [partsOfBitsFrom_cons_true, hcons, borderBitsFrom_cons,
          show a - x = (a - (x + 1)) + 1 by omega, List.replicate_succ, List.cons_append]
        congr 1
        have ih' := ih (x := x + 1) hlast'
        rw [hcons, borderBitsFrom_cons] at ih'
        exact ih'

private lemma count_true_borderBitsFrom_cons (prev a : ℕ) (l : List ℕ)
    (h : (prev :: a :: l).IsChain (· ≤ ·)) :
    (borderBitsFrom prev (a :: l)).count true = (a :: l).getLast (List.cons_ne_nil _ _) - prev := by
  induction l generalizing prev a with
  | nil => simp [borderBitsFrom_cons]
  | cons b t ih =>
    rw [borderBitsFrom_cons, List.count_append, List.count_replicate]
    simp only [beq_self_eq_true, ↓reduceIte]
    rw [List.count_cons, ite_eq_right (by decide), add_zero, ih a b h.of_cons]
    have hpa : prev ≤ a := h.rel
    have hab : a ≤ (b :: t).getLast (List.cons_ne_nil _ _) :=
      (h.of_cons.sortedLE.pairwise).rel_head_tail (List.getLast_mem _)
    simp only [List.getLast_cons_cons]
    omega

private lemma count_false_borderBitsFrom (prev : ℕ) (l : List ℕ) :
    (borderBitsFrom prev l).count false = l.length := by
  induction l generalizing prev with
  | nil => rfl
  | cons a l ih =>
    rw [borderBitsFrom_cons, List.count_append, List.count_replicate, ite_eq_right (by decide),
      zero_add, List.count_cons_self, ih a, List.length_cons]

private lemma getLast?_borderBitsFrom (prev : ℕ) (l : List ℕ) :
    (borderBitsFrom prev l).getLast? = if l = [] then none else some false := by
  induction l generalizing prev with
  | nil => rfl
  | cons a l ih =>
    rw [borderBitsFrom_cons, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
    cases l with
    | nil => simp
    | cons b t =>
      have hne : borderBitsFrom a (b :: t) ≠ [] := by
        intro hemp
        have hfalse := congrArg (List.count false) hemp
        rw [count_false_borderBitsFrom] at hfalse
        simp at hfalse
      rw [List.getLast?_cons, ih a]
      simp

/-- The **border bit string** of an integer partition `p : n.Partition`, encoding its boundary
walk from bottom-left to top-right (`true` for an East step, `false` for a North step). -/
def borderBits {n : ℕ} (p : n.Partition) : List Bool :=
  borderBitsFrom 0 (p.parts.sort (· ≤ ·))

/-- Definitional unfolding of `Nat.Partition.borderBits`. -/
theorem borderBits_def {n : ℕ} (p : n.Partition) :
    borderBits p = borderBitsFrom 0 (p.parts.sort (· ≤ ·)) := rfl

/-- The empty partition of `0` has empty border bit string `[]`. -/
@[simp]
theorem borderBits_zero (p : _root_.Nat.Partition 0) : borderBits p = [] := by
  simp [borderBits_def]

private theorem isChain_zero_cons_sort_parts {n : ℕ} (p : n.Partition) :
    (0 :: p.parts.sort (· ≤ ·)).IsChain (· ≤ ·) := by
  rw [List.isChain_cons]
  exact ⟨fun y _ ↦ Nat.zero_le y, (Multiset.pairwise_sort p.parts (· ≤ ·)).isChain⟩

/-- The number of `true` (East) steps in `p.borderBits` equals `p.largestPart`. -/
theorem count_true_borderBits {n : ℕ} (p : n.Partition) :
    (borderBits p).count true = p.largestPart := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · generalize hl : p.parts.sort (· ≤ ·) = l
    have hne : l ≠ [] := by
      rw [← hl, ← List.length_pos_iff_ne_nil, Multiset.length_sort]
      exact card_parts_pos_of_pos hn p
    obtain ⟨a, t, hcons⟩ := List.exists_cons_of_ne_nil hne
    have hchain : (0 :: a :: t).IsChain (· ≤ ·) := by
      rw [← hcons, ← hl]; exact isChain_zero_cons_sort_parts p
    rw [borderBits_def, hl, hcons, count_true_borderBitsFrom_cons 0 a t hchain, Nat.sub_zero]
    have hlast_eq : ∀ {l' : List ℕ} (h' : l' = a :: t) (hne' : l' ≠ []),
        (a :: t).getLast (List.cons_ne_nil a t) = l'.getLast hne' := by
      rintro _ rfl _; rfl
    rw [hlast_eq hcons hne]
    have hle : l.getLast hne ≤ p.largestPart :=
      le_largestPart_of_mem ((Multiset.mem_sort (· ≤ ·)).mp (hl ▸ List.getLast_mem hne))
    obtain ⟨k, hk, hget⟩ :=
      List.getElem_of_mem (hl ▸ (Multiset.mem_sort (· ≤ ·)).mpr (largestPart_mem_parts hn p))
    have hpair : l.Pairwise (· ≤ ·) := hl ▸ Multiset.pairwise_sort p.parts (· ≤ ·)
    have hge : p.largestPart ≤ l.getLast hne := by
      rw [List.getLast_eq_getElem, ← hget]
      rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hk) with hlast | hlt
      · simp [hlast]
      · exact (List.pairwise_iff_getElem.mp hpair) k (l.length - 1) hk
          (Nat.sub_lt (by omega) one_pos) hlt
    exact le_antisymm hle hge

/-- The number of `false` (North) steps in `p.borderBits` equals `p.parts.card`. -/
theorem count_false_borderBits {n : ℕ} (p : n.Partition) :
    (borderBits p).count false = p.parts.card := by
  rw [borderBits_def, count_false_borderBitsFrom, Multiset.length_sort]

/-- The length of `p.borderBits` equals `p.largestPart + p.parts.card`. -/
theorem length_borderBits {n : ℕ} (p : n.Partition) :
    (borderBits p).length = p.largestPart + p.parts.card := by
  have hlen : (borderBits p).length = (borderBits p).count true + (borderBits p).count false := by
    induction borderBits p with
    | nil => rfl
    | cons b bs ih => cases b <;> simp [ih] <;> omega
  rw [hlen, count_true_borderBits, count_false_borderBits]

/-- For `0 < n`, `p.borderBits` has length `p.perimeter + 1`. -/
theorem length_borderBits_of_pos {n : ℕ} (hn : 0 < n) (p : n.Partition) :
    (borderBits p).length = perimeter p + 1 := by
  rw [length_borderBits, perimeter_add_one hn p]

/-- For `0 < n`, `p.borderBits` starts with `true`. -/
theorem head?_borderBits {n : ℕ} (hn : 0 < n) (p : n.Partition) :
    (borderBits p).head? = some true := by
  generalize hl : p.parts.sort (· ≤ ·) = l
  have hne : l ≠ [] := by
    rw [← hl, ← List.length_pos_iff_ne_nil, Multiset.length_sort]; exact card_parts_pos_of_pos hn p
  obtain ⟨a, t, hcons⟩ := List.exists_cons_of_ne_nil hne
  have ha_mem : a ∈ p.parts := (Multiset.mem_sort (· ≤ ·)).mp (by rw [hl, hcons]; simp)
  have ha_pos : 0 < a := p.parts_pos ha_mem
  rw [borderBits_def, hl, hcons, borderBitsFrom_cons,
    Nat.sub_zero, ← Nat.sub_add_cancel ha_pos, List.replicate_succ, List.cons_append]
  rfl

/-- For `0 < n`, `p.borderBits` ends with `false`. -/
theorem getLast?_borderBits {n : ℕ} (hn : 0 < n) (p : n.Partition) :
    (borderBits p).getLast? = some false := by
  generalize hl : p.parts.sort (· ≤ ·) = l
  have hne : l ≠ [] := by
    rw [← hl, ← List.length_pos_iff_ne_nil, Multiset.length_sort]; exact card_parts_pos_of_pos hn p
  rw [borderBits_def, hl, getLast?_borderBitsFrom, ite_eq_right hne]

/-- `p.borderBits = []` if and only if `n = 0`. -/
theorem borderBits_eq_nil_iff {n : ℕ} {p : n.Partition} : borderBits p = [] ↔ n = 0 :=
  ⟨fun h ↦ by
    by_contra hn
    have hhead := head?_borderBits (Nat.pos_of_ne_zero hn) p
    rw [h] at hhead; simp at hhead,
   by rintro rfl; exact borderBits_zero p⟩

private lemma count_true_map_not (bs : List Bool) :
    (bs.map (! ·)).count true = bs.count false := by
  induction bs with
  | nil => rfl
  | cons b bs ih => cases b <;> simp [ih]

private lemma count_true_reverse_map_not (bs : List Bool) :
    (bs.reverse.map (! ·)).count true = bs.count false := by
  rw [List.map_reverse, List.count_reverse, count_true_map_not]

private lemma list_range_succ_cons (k : ℕ) :
    List.range (k + 1) = 0 :: (List.range k).map (· + 1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    conv_lhs => rw [List.range_succ, ih]
    conv_rhs => rw [List.range_succ, List.map_append, List.map_singleton]
    simp

private lemma partsOfBitsFrom_reverse_map_not (bs : List Bool) :
    partsOfBitsFrom 0 (bs.reverse.map (! ·)) =
      ((List.range (bs.count true)).map fun j ↦
        (partsOfBitsFrom 0 bs).countP (fun x ↦ decide (j < x))).reverse := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    cases b with
    | false =>
      rw [List.reverse_cons, List.map_append, List.map_singleton, Bool.not_false,
        partsOfBitsFrom_append_true, ih, List.count_cons_of_ne (by decide)]
      simp
    | true =>
      rw [List.reverse_cons, List.map_append, List.map_singleton, Bool.not_true,
        partsOfBitsFrom_append_false, ih, zero_add, count_true_reverse_map_not,
        List.count_cons_self, list_range_succ_cons, List.map_cons, List.reverse_cons, List.map_map]
      congr 1
      · congr 1
        refine List.map_congr_left fun j _ ↦ ?_
        simp only [partsOfBitsFrom_cons_true, partsOfBitsFrom_add 0 1 bs, List.countP_map]
        rfl
      · simp only [partsOfBitsFrom_cons_true, partsOfBitsFrom_add 0 1 bs, List.countP_map]
        have htrue : ((fun x ↦ decide (0 < x)) ∘ fun x : ℕ ↦ x + 1) = fun _ ↦ true :=
          funext fun x ↦ by simp
        rw [htrue, List.countP_true, length_partsOfBitsFrom]

/-- **Conjugation duality on border bit strings**: conjugating a partition reverses and flips
its border bit string (`true ↔ false`). -/
theorem borderBits_conjugate {n : ℕ} (p : n.Partition) :
    borderBits p.conjugate = (borderBits p).reverse.map (! ·) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · set bs := borderBits p
    set bs' := bs.reverse.map (! ·)
    have hhead : bs.head? = some true := head?_borderBits hn p
    obtain ⟨t, ht⟩ : ∃ t, bs = true :: t := by
      cases h : bs with
      | nil => simp [h] at hhead
      | cons b t => rw [h, List.head?_cons] at hhead; cases hhead; exact ⟨t, rfl⟩
    have hlast' : bs'.getLast? = some false := by simp [bs', ht]
    have hparts_bs : partsOfBitsFrom 0 bs = p.parts.sort (· ≤ ·) :=
      partsOfBitsFrom_borderBitsFrom 0 _ (isChain_zero_cons_sort_parts p)
    have hparts_bs' : (partsOfBitsFrom 0 bs' : Multiset ℕ) = p.conjugate.parts := by
      rw [partsOfBitsFrom_reverse_map_not, count_true_borderBits p, hparts_bs, Multiset.coe_reverse]
      have hmap : (List.range p.largestPart).map
          (fun j ↦ (p.parts.sort (· ≤ ·)).countP (fun x ↦ decide (j < x))) =
          (YoungDiagram.ofPartition p.conjugate).rowLens := by
        have hcol : (YoungDiagram.ofPartition p.conjugate).colLen 0 = p.largestPart := by
          rw [YoungDiagram.colLen_zero_ofPartition, card_conjugate_parts]
        rw [YoungDiagram.rowLens, hcol]
        refine List.map_congr_left fun j _ ↦ ?_
        rw [YoungDiagram.ofPartition_conjugate, YoungDiagram.rowLen_transpose,
          YoungDiagram.colLen_ofPartition, List.countP_eq_length_filter,
          ← Multiset.coe_card, ← Multiset.filter_coe, Multiset.sort_eq]
      rw [hmap, YoungDiagram.rowLens_ofPartition_eq_sort_parts, Multiset.sort_eq]
    have hsort' : partsOfBitsFrom 0 bs' = p.conjugate.parts.sort (· ≤ ·) :=
      ((Multiset.coe_eq_coe.mp (hparts_bs'.trans (Multiset.sort_eq _ _).symm)).eq_of_pairwise'
        (isChain_partsOfBitsFrom 0 bs').sortedLE.pairwise (Multiset.pairwise_sort _ _))
    rw [borderBits_def, ← hsort', borderBitsFrom_partsOfBitsFrom hlast']

private lemma sum_fin_cons {α : Type*} (b : α) (bs : List α) (f : Fin (b :: bs).length → ℕ) :
    (∑ j : Fin (b :: bs).length, f j) = f 0 + ∑ j : Fin bs.length, f j.succ :=
  Fin.sum_univ_succ (fun j : Fin (bs.length + 1) ↦ f j)

private lemma sum_fin_eq_count_false (l : List Bool) :
    (∑ j : Fin l.length, if l[j] = false then 1 else 0) = l.count false := by
  induction l with
  | nil => rfl
  | cons b bs ih =>
    rw [sum_fin_cons]
    have htail : (∑ j : Fin bs.length, if (b :: bs)[j.succ] = false then 1 else 0) =
        bs.count false :=
      (Finset.sum_congr rfl fun _ _ ↦ rfl).trans ih
    cases b with
    | false =>
      have h0 : (if (false :: bs)[(0 : Fin (false :: bs).length)] = false then 1 else 0) = 1 :=
        rfl
      rw [h0, htail, List.count_cons_self, Nat.add_comm]
    | true =>
      have h0 : (if (true :: bs)[(0 : Fin (true :: bs).length)] = false then 1 else 0) = 0 :=
        rfl
      rw [h0, zero_add, htail, List.count_cons_of_ne (by decide)]

private lemma list_sum_map_add_one (l : List ℕ) :
    (l.map (· + 1)).sum = l.sum + l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, List.sum_cons, List.sum_cons, ih, List.length_cons]; omega

private lemma sum_partsOfBitsFrom_zero (l : List Bool) :
    (partsOfBitsFrom 0 l).sum =
      ∑ i : Fin l.length, ∑ j : Fin l.length,
        if i < j ∧ l[i] = true ∧ l[j] = false then 1 else 0 := by
  induction l with
  | nil => rfl
  | cons b bs ih =>
    rw [sum_fin_cons]
    have htail :
        (∑ i : Fin bs.length, ∑ j : Fin (b :: bs).length,
          if i.succ < j ∧ (b :: bs)[i.succ] = true ∧ (b :: bs)[j] = false then 1 else 0) =
        (partsOfBitsFrom 0 bs).sum := by
      rw [ih]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [sum_fin_cons]
      simp [Fin.succ_lt_succ_iff]
    cases b with
    | false =>
      have hhead : (∑ j : Fin (false :: bs).length,
          if (0 : Fin (false :: bs).length) < j ∧
            (false :: bs)[(0 : Fin (false :: bs).length)] = true ∧
            (false :: bs)[j] = false then 1 else 0) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by simp
      rw [partsOfBitsFrom_cons_false, List.sum_cons, zero_add, hhead, zero_add, htail]
    | true =>
      have hhead : (∑ j : Fin (true :: bs).length,
          if (0 : Fin (true :: bs).length) < j ∧
            (true :: bs)[(0 : Fin (true :: bs).length)] = true ∧
            (true :: bs)[j] = false then 1 else 0) = bs.count false := by
        rw [sum_fin_cons]
        have h0 : (if (0 : Fin (true :: bs).length) < (0 : Fin (true :: bs).length) ∧
            (true :: bs)[(0 : Fin (true :: bs).length)] = true ∧
            (true :: bs)[(0 : Fin (true :: bs).length)] = false then 1 else 0) = 0 := by simp
        rw [h0, zero_add]
        have h1 : (∑ j : Fin bs.length,
            if (0 : Fin (true :: bs).length) < j.succ ∧
              (true :: bs)[(0 : Fin (true :: bs).length)] = true ∧
              (true :: bs)[j.succ] = false then 1 else 0) =
            ∑ j : Fin bs.length, if bs[j] = false then 1 else 0 :=
          Finset.sum_congr rfl fun j _ ↦ by simp [Fin.succ_pos]
        rw [h1, sum_fin_eq_count_false]
      rw [partsOfBitsFrom_cons_true, partsOfBitsFrom_add 0 1 bs, list_sum_map_add_one,
        length_partsOfBitsFrom, hhead, htail, Nat.add_comm]

/-- **Inversion-count identity**: for every partition `p : n.Partition`, `n` equals the number
of ordered pairs `(i, j)` with `i < j`, `p.borderBits[i] = true`, and `p.borderBits[j] = false`. -/
theorem sum_eq_card_inversions_borderBits {n : ℕ} (p : n.Partition) :
    n = #((Finset.univ : Finset (Fin (borderBits p).length × Fin (borderBits p).length)).filter
      fun q ↦ q.1 < q.2 ∧ (borderBits p)[q.1] = true ∧ (borderBits p)[q.2] = false) := by
  have hcard :
      #((Finset.univ : Finset (Fin (borderBits p).length × Fin (borderBits p).length)).filter
        fun q ↦ q.1 < q.2 ∧ (borderBits p)[q.1] = true ∧ (borderBits p)[q.2] = false) =
      ∑ i : Fin (borderBits p).length, ∑ j : Fin (borderBits p).length,
        if i < j ∧ (borderBits p)[i] = true ∧ (borderBits p)[j] = false then 1 else 0 := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
  rw [hcard, ← sum_partsOfBitsFrom_zero, borderBits_def,
    partsOfBitsFrom_borderBitsFrom 0 _ (isChain_zero_cons_sort_parts p),
    ← Multiset.sum_coe, Multiset.sort_eq, p.parts_sum]

/-- The finite set of valid border bit strings of perimeter `M`: lists of length `M + 1`
beginning with `true` and ending with `false` (empty for `M = 0`). -/
def borderBitStrings (M : ℕ) : Finset (List Bool) :=
  if M = 0 then ∅
  else (Fintype.piFinset fun _ : Fin (M - 1) ↦ (Finset.univ : Finset Bool)).image
    fun v ↦ true :: List.ofFn v ++ [false]

/-- Definitional unfolding of `Nat.Partition.borderBitStrings`. -/
theorem borderBitStrings_def (M : ℕ) :
    borderBitStrings M =
      if M = 0 then ∅
      else (Fintype.piFinset fun _ : Fin (M - 1) ↦ (Finset.univ : Finset Bool)).image
        fun v ↦ true :: List.ofFn v ++ [false] := rfl

/-- There are no valid border bit strings of perimeter `0`. -/
@[simp]
theorem borderBitStrings_zero : borderBitStrings 0 = ∅ := by
  rw [borderBitStrings_def, ite_eq_left rfl]

/-- Membership characterization for `Nat.Partition.borderBitStrings`: `l ∈ borderBitStrings M` iff
`l.length = M + 1`, `l.head? = some true`, and `l.getLast? = some false`. -/
@[simp, grind =]
theorem mem_borderBitStrings {M : ℕ} {l : List Bool} :
    l ∈ borderBitStrings M ↔
      l.length = M + 1 ∧ l.head? = some true ∧ l.getLast? = some false := by
  rw [borderBitStrings_def]
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · rw [ite_eq_left rfl]
    simp only [Finset.notMem_empty, false_iff, not_and]
    intro hlen hhead hlast
    cases l with
    | nil => simp at hlen
    | cons a l' =>
      cases l' with
      | nil =>
        simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at hhead hlast
        exact Bool.false_ne_true (hlast.symm.trans hhead)
      | cons b l'' => simp at hlen
  · rw [ite_eq_right hM.ne', Finset.mem_image]
    constructor
    · rintro ⟨v, _, rfl⟩
      refine ⟨by simp; omega, rfl, ?_⟩
      rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
      rfl
    · rintro ⟨hlen, hhead, hlast⟩
      cases l with
      | nil => simp at hlen
      | cons a t =>
        rw [List.head?_cons, Option.some.injEq] at hhead; subst hhead
        have ht_ne : t ≠ [] := by intro ht; rw [ht] at hlen; simp at hlen; omega
        have hlast_t : t.getLast? = some false := by
          cases htl : t.getLast? with
          | none => exact absurd (List.getLast?_eq_none_iff.mp htl) ht_ne
          | some c =>
            rw [List.getLast?_cons, htl] at hlast
            simpa using hlast
        let mid := t.dropLast
        have hmid_eq : mid ++ [false] = t :=
          List.dropLast_append_getLast? false (Option.mem_def.mpr hlast_t)
        have hmid_len : mid.length = M - 1 := by
          have h1 := congrArg List.length hmid_eq
          simp only [List.length_append, List.length_singleton] at h1
          simp only [List.length_cons] at hlen; omega
        let v : Fin (M - 1) → Bool := fun i ↦ mid[i.1]'(by omega)
        refine ⟨v, Fintype.mem_piFinset.mpr fun _ ↦ Finset.mem_univ _, ?_⟩
        have hofFn : List.ofFn v = mid :=
          List.ext_getElem (by simp [hmid_len]) fun i _ _ ↦ by simp [v]
        rw [hofFn, List.cons_append, hmid_eq]

/-- For `0 < M`, `#(borderBitStrings M) = 2 ^ (M - 1)`. -/
theorem card_borderBitStrings {M : ℕ} (hM : 0 < M) : #(borderBitStrings M) = 2 ^ (M - 1) := by
  rw [borderBitStrings_def, ite_eq_right hM.ne', Finset.card_image_of_injective]
  · simp
  · intro v₁ v₂ heq
    exact List.ofFn_injective (List.append_cancel_right (List.cons.inj heq).2)

/-- Unconditional cardinality of `borderBitStrings M`: `0` for `M = 0` and `2 ^ (M - 1)` for
`M > 0`. -/
theorem card_borderBitStrings_eq (M : ℕ) :
    #(borderBitStrings M) = if M = 0 then 0 else 2 ^ (M - 1) := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  · rw [ite_eq_right hM.ne', card_borderBitStrings hM]

private theorem partition_heq_of_parts_eq {n m : ℕ} {p : n.Partition} {q : m.Partition}
    (hnm : n = m) (hpq : p.parts = q.parts) : HEq p q := by
  subst hnm; exact heq_of_eq (_root_.Nat.Partition.ext hpq)

/-- A partition whose parts equal `↑(partsOfBitsFrom 0 bs)` for a bit string `bs` ending in
`false` has `borderBits = bs`. -/
theorem borderBits_eq_of_parts_eq_partsOfBitsFrom {n : ℕ} {q : n.Partition}
    {bs : List Bool} (hlast : bs.getLast? = some false)
    (hq : q.parts = ↑(partsOfBitsFrom 0 bs)) : borderBits q = bs := by
  have hsort : q.parts.sort (· ≤ ·) = partsOfBitsFrom 0 bs :=
    ((Multiset.coe_eq_coe.mp (hq ▸ Multiset.sort_eq q.parts (· ≤ ·))).eq_of_pairwise'
      (Multiset.pairwise_sort _ _) (isChain_partsOfBitsFrom 0 bs).sortedLE.pairwise)
  rw [borderBits_def, hsort, borderBitsFrom_partsOfBitsFrom hlast]

/-- **Border-bit bijection**: for every `M : ℕ`, encoding each partition in `withPerimeter M` as
its border bit string gives an explicit bijection `withPerimeter M ≃ borderBitStrings M`. -/
def withPerimeterEquivBorderBits (M : ℕ) :
    withPerimeter M ≃ borderBitStrings M where
  toFun p :=
    let hp := mem_withPerimeter.mp p.2
    ⟨borderBits p.1.2, mem_borderBitStrings.mpr
      ⟨by rw [length_borderBits_of_pos hp.1 p.1.2, hp.2],
       head?_borderBits hp.1 p.1.2,
       getLast?_borderBits hp.1 p.1.2⟩⟩
  invFun l :=
    have hl := mem_borderBitStrings.mp l.2
    let partsList := partsOfBitsFrom 0 l.1
    have hl_head_true : ∃ t, l.1 = true :: t := by
      cases h : l.1 with
      | nil => simp [h] at hl
      | cons b t => rw [h, List.head?_cons, Option.some.injEq] at hl; exact ⟨t, by rw [hl.2.1]⟩
    have hmem_pos : ∀ {a}, a ∈ (↑partsList : Multiset ℕ) → 0 < a := by
      intro a ha
      rw [Multiset.mem_coe] at ha
      change a ∈ partsOfBitsFrom 0 l.1 at ha
      obtain ⟨t, ht⟩ := hl_head_true
      rw [ht, partsOfBitsFrom_cons_true] at ha
      exact mem_partsOfBitsFrom_ge ha
    let n := partsList.sum
    let q : n.Partition := ⟨↑partsList, hmem_pos, Multiset.sum_coe partsList⟩
    have hq_border : borderBits q = l.1 :=
      borderBits_eq_of_parts_eq_partsOfBitsFrom hl.2.2 rfl
    have hq_pos : 0 < n := by
      obtain ⟨a, t, hcons⟩ :=
        List.exists_cons_of_ne_nil (partsOfBitsFrom_ne_nil_of_getLast? (x := 0) hl.2.2)
      have ha : 0 < a := hmem_pos (Multiset.mem_coe.mpr (by
        change a ∈ partsOfBitsFrom 0 l.1; rw [hcons]; simp))
      change 0 < (partsOfBitsFrom 0 l.1).sum; rw [hcons, List.sum_cons]; omega
    have hq_perim : perimeter q = M := by
      have hlen : perimeter q + 1 = M + 1 := by
        rw [← length_borderBits_of_pos hq_pos q, hq_border, hl.1]
      omega
    ⟨⟨n, q⟩, mem_withPerimeter.mpr ⟨hq_pos, hq_perim⟩⟩
  left_inv p := by
    rcases p with ⟨⟨n, p⟩, hp⟩
    apply Subtype.ext
    have hparts : partsOfBitsFrom 0 (borderBits p) = p.parts.sort (· ≤ ·) :=
      partsOfBitsFrom_borderBitsFrom 0 _ (isChain_zero_cons_sort_parts p)
    have hsum : (partsOfBitsFrom 0 (borderBits p)).sum = n := by
      rw [hparts, ← Multiset.sum_coe, Multiset.sort_eq, p.parts_sum]
    exact Sigma.ext hsum
      (partition_heq_of_parts_eq hsum (by dsimp only; rw [hparts, Multiset.sort_eq]))
  right_inv l := by
    apply Subtype.ext
    have hl := mem_borderBitStrings.mp l.2
    exact borderBits_eq_of_parts_eq_partsOfBitsFrom hl.2.2 rfl

/-- Forward evaluation of `Nat.Partition.withPerimeterEquivBorderBits`. -/
@[simp]
theorem withPerimeterEquivBorderBits_apply_coe (M : ℕ) (p : withPerimeter M) :
    ((withPerimeterEquivBorderBits M p : borderBitStrings M) : List Bool) = borderBits p.1.2 :=
  rfl

/-- Inverse parts multiset of `Nat.Partition.withPerimeterEquivBorderBits`. -/
@[simp]
theorem withPerimeterEquivBorderBits_symm_apply_parts (M : ℕ)
    (l : borderBitStrings M) :
    ((withPerimeterEquivBorderBits M).symm l).1.2.parts = ↑(partsOfBitsFrom 0 l.1) := rfl

/-- For `0 < M`, `#(withPerimeter M) = 2 ^ (M - 1)`. -/
theorem card_withPerimeter {M : ℕ} (hM : 0 < M) : #(withPerimeter M) = 2 ^ (M - 1) := by
  rw [← Fintype.card_coe, Fintype.card_congr (withPerimeterEquivBorderBits M),
    Fintype.card_coe, card_borderBitStrings hM]

/-- `#(withPerimeter 0) = 0`. -/
theorem card_withPerimeter_zero : #(withPerimeter 0) = 0 := by
  rw [withPerimeter_zero, Finset.card_empty]

/-- Unconditional enumeration of perimeter-`M` partitions: `0` for `M = 0` and `2 ^ (M - 1)` for
`M > 0`. -/
theorem card_withPerimeter_eq (M : ℕ) :
    #(withPerimeter M) = if M = 0 then 0 else 2 ^ (M - 1) := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  · rw [ite_eq_right hM.ne', card_withPerimeter hM]

/-- Sum of fixed-size perimeter counts: `∑ n ≤ M^2, #(withPerimeterSize n M) = 2 ^ (M - 1)` for
`M > 0`. -/
theorem sum_Iic_card_withPerimeterSize {M : ℕ} (hM : 0 < M) :
    ∑ n ∈ Finset.Iic (M * M), #(withPerimeterSize n M) = 2 ^ (M - 1) := by
  rw [← card_withPerimeter_eq_sum_Iic_card_withPerimeterSize, card_withPerimeter hM]

/-- Sum of fixed-size perimeter counts over `1 ≤ n ≤ M^2`. -/
theorem sum_Icc_card_withPerimeterSize {M : ℕ} (hM : 0 < M) :
    ∑ n ∈ Finset.Icc 1 (M * M), #(withPerimeterSize n M) = 2 ^ (M - 1) := by
  rw [← card_withPerimeter_eq_sum_card_withPerimeterSize, card_withPerimeter hM]

/-! ### Concrete Witnesses -/

/-- Concrete witness on `(6, 6, 3, 2, 2, 1) ⊢ 20`: `borderBits` equals
`[true, false, true, false, false, true, false, true, true, true, false, false]`, `perimeter = 11`,
and `partIndex = 2`. -/
theorem perimeter_witness_twenty :
    ∃ p : (20 : ℕ).Partition,
      p.parts = ↑[1, 2, 2, 3, 6, 6] ∧
      borderBits p =
        [true, false, true, false, false, true, false, true, true, true, false, false] ∧
      perimeter p = 11 ∧ partIndex p = 2 ∧
      (⟨20, p⟩ : Σ n : ℕ, n.Partition) ∈ withPerimeter 11 := by
  have hex : ∃ p : (20 : ℕ).Partition, p.parts = ↑[1, 2, 2, 3, 6, 6] :=
    ⟨⟨↑[1, 2, 2, 3, 6, 6],
      fun {a} ha ↦ by
        simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> exact Nat.succ_pos _,
      by simp⟩, rfl⟩
  obtain ⟨p, hparts⟩ := hex
  have hcard : p.parts.card = 6 := by rw [hparts]; rfl
  have hmax : p.largestPart = 6 := by
    rw [largestPart_eq_iff (Nat.succ_pos 5)]
    refine ⟨by simp [hparts], fun a ha ↦ ?_⟩
    rw [hparts] at ha
    simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have hsort : p.parts.sort (· ≤ ·) = [1, 2, 2, 3, 6, 6] := by
    have hperm : (p.parts.sort (· ≤ ·)).Perm [1, 2, 2, 3, 6, 6] := by
      rw [← Multiset.coe_eq_coe, Multiset.sort_eq, hparts]
    exact hperm.eq_of_pairwise' (Multiset.pairwise_sort _ _) (by simp [List.pairwise_cons])
  have hborder : borderBits p =
      [true, false, true, false, false, true, false, true, true, true, false, false] := by
    rw [borderBits_def, hsort]; rfl
  have hperim : perimeter p = 11 := by rw [perimeter_def, hmax, hcard]
  have hidx : partIndex p = 2 := by rw [partIndex_def, hmax, hcard]; norm_num
  refine ⟨p, hparts, hborder, hperim, hidx, ?_⟩
  rw [mem_withPerimeter]
  exact ⟨Nat.succ_pos 19, hperim⟩

/-- Concrete negative-index witness on `(3) ⊢ 3`: `perimeter = 3`, `partIndex = -1 < 0`, and
`borderBits = [true, true, true, false]`. -/
theorem perimeter_witness_three :
    perimeter (indiscrete 3) = 3 ∧ partIndex (indiscrete 3) = -1 ∧
      partIndex (indiscrete 3) < 0 ∧
      borderBits (indiscrete 3) = [true, true, true, false] := by
  refine ⟨perimeter_indiscrete 3, ?_, ?_, ?_⟩
  · rw [partIndex_indiscrete (by decide)]; norm_num
  · rw [partIndex_indiscrete (by decide)]; norm_num
  · rw [borderBits_def, indiscrete_parts (by decide), Multiset.sort_singleton]; rfl

end Nat.Partition

end Papers.arxiv_2204_00105
