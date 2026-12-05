module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Omar Khadir, "A simple coding-decoding algorithm for the Hamming code", arXiv:2201.02066 (v1),
https://arxiv.org/abs/2201.02066. Original paper copyright (c) 2022 the author, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Prod
public import Mathlib.Order.Interval.Finset.Nat

import PaperLib.Data.Nat.BinaryProduct

/-!
# Hamming Parity-Check Index Sets, Block Decompositions, and Strides (`arXiv:2201.02066v1`)

This module formalizes the three equivalent characterizations of the parity-check index sets for
binary Hamming codes of length $n = 2^k - 1$ ($k \ge 1$) and bit index $0 \le j < k$ from Section 3
of Omar Khadir, *"A simple coding-decoding algorithm for the Hamming code"* (`arXiv:2201.02066v1`):

1. **Binary support sets `Papers.arxiv_2201_02066.hammingSupportSet`**:
   $S(j, n) = \{0 \le u \le n \mid u\text{ has bit }j\text{ equal to }1\}$, together with
   positivity, upper bounds, power-of-two membership characterizations, top-element membership
   $2^k - 1 \in S(j, 2^k - 1)$, and concrete evaluations on $n = 7$ and $n = 15$.
2. **Block-indexed sets `Papers.arxiv_2201_02066.hammingBlockSet`**:
   $T(j, 2^k - 1) = \{(2\alpha + 1)2^j + i \mid 0 \le \alpha \le 2^{k-j-1} - 1,\,
   0 \le i \le 2^j - 1\}$,
   establishing $T(j, 2^k - 1) = S(j, 2^k - 1)$, $|S(j, 2^k - 1)| = 2^{k-1}$, and the full and
   punctured double-sum reindexings over $S(j, 2^k - 1)$ and $S(j, 2^k - 1) \setminus \{2^j\}$.
3. **Stride-indexed sets `Papers.arxiv_2201_02066.hammingStrideSet`**:
   $U(j, 2^k - 1) = \{2^j + 2i - (i \bmod 2^j) \mid 0 \le i \le 2^{k-1} - 1\}$, establishing
   injectivity, identification with `(2 * (i / 2 ^ j) + 1) * 2 ^ j + i % 2 ^ j` and
   `2 ^ j * (1 + i / 2 ^ j) + i`, the equality $U(j, 2^k - 1) = T(j, 2^k - 1) = S(j, 2^k - 1)$,
   and the corresponding full and punctured single-sum reindexings.

## Main declarations

* `Papers.arxiv_2201_02066.hammingSupportSet`, `Papers.arxiv_2201_02066.hammingSupportSet_def`,
  `Papers.arxiv_2201_02066.mem_hammingSupportSet_iff`,
  `Papers.arxiv_2201_02066.pos_of_mem_hammingSupportSet`,
  `Papers.arxiv_2201_02066.le_of_mem_hammingSupportSet`,
  `Papers.arxiv_2201_02066.two_pow_mem_hammingSupportSet`,
  `Papers.arxiv_2201_02066.two_pow_mem_hammingSupportSet_iff`,
  `Papers.arxiv_2201_02066.two_pow_sub_one_mem_hammingSupportSet`:
  binary support sets $S(j, n)$ and their membership API.
* `Papers.arxiv_2201_02066.hammingSupportSet_zero_seven`,
  `Papers.arxiv_2201_02066.hammingSupportSet_one_seven`,
  `Papers.arxiv_2201_02066.hammingSupportSet_two_seven`,
  `Papers.arxiv_2201_02066.hammingSupportSet_three_fifteen`:
  explicit evaluations of $S(0, 7)$, $S(1, 7)$, $S(2, 7)$, and $S(3, 15)$.
* `Papers.arxiv_2201_02066.hammingBlockIndex`, `Papers.arxiv_2201_02066.hammingBlockIndex_def`,
  `Papers.arxiv_2201_02066.hammingBlockSet`, `Papers.arxiv_2201_02066.hammingBlockSet_def`,
  `Papers.arxiv_2201_02066.mem_hammingBlockSet_iff`,
  `Papers.arxiv_2201_02066.hammingBlockIndex_zero_zero`,
  `Papers.arxiv_2201_02066.hammingBlockIndex_eq_iff`,
  `Papers.arxiv_2201_02066.testBit_hammingBlockIndex`,
  `Papers.arxiv_2201_02066.hammingBlockIndex_le_two_pow_sub_one`:
  block index $(2\alpha + 1)2^j + i$, block set $T(j, 2^k - 1)$, injectivity, bit extraction,
  and upper bound.
* `Papers.arxiv_2201_02066.hammingBlockIndex_mem_hammingSupportSet`,
  `Papers.arxiv_2201_02066.hammingBlockSet_subset_hammingSupportSet`:
  inclusion $T(j, 2^k - 1) \subseteq S(j, 2^k - 1)$.
* `Papers.arxiv_2201_02066.hammingBlockSet_eq_hammingSupportSet`,
  `Papers.arxiv_2201_02066.card_hammingSupportSet`,
  `Papers.arxiv_2201_02066.sum_hammingSupportSet_eq_doubleSum`,
  `Papers.arxiv_2201_02066.sum_hammingSupportSet_sdiff_two_pow_eq_doubleSum`: equality
  $T(j, 2^k - 1) = S(j, 2^k - 1)$, cardinality $2^{k-1}$, and double-sum reindexings.
* `Papers.arxiv_2201_02066.hammingStrideIndex`, `Papers.arxiv_2201_02066.hammingStrideIndex_def`,
  `Papers.arxiv_2201_02066.hammingStrideSet`, `Papers.arxiv_2201_02066.hammingStrideSet_def`,
  `Papers.arxiv_2201_02066.mem_hammingStrideSet_iff`,
  `Papers.arxiv_2201_02066.hammingStrideIndex_zero`,
  `Papers.arxiv_2201_02066.hammingStrideIndex_eq_blockIndex`,
  `Papers.arxiv_2201_02066.hammingStrideIndex_injective`,
  `Papers.arxiv_2201_02066.hammingStrideIndex_eq_two_pow_iff`,
  `Papers.arxiv_2201_02066.hammingStrideIndex_eq_div_add`: stride index $2^j + 2i - (i \bmod 2^j)$,
  stride set $U(j, 2^k - 1)$, injectivity, and algebraic identities.
* `Papers.arxiv_2201_02066.hammingStrideSet_eq_hammingBlockSet`,
  `Papers.arxiv_2201_02066.hammingStrideSet_eq_hammingSupportSet`,
  `Papers.arxiv_2201_02066.sum_hammingSupportSet_eq_strideSum`,
  `Papers.arxiv_2201_02066.sum_hammingSupportSet_sdiff_two_pow_eq_strideSum`,
  `Papers.arxiv_2201_02066.sum_hammingSupportSet_eq_divSum`,
  `Papers.arxiv_2201_02066.sum_hammingSupportSet_sdiff_two_pow_eq_divSum`: equality
  $U(j, 2^k - 1) = T(j, 2^k - 1) = S(j, 2^k - 1)$ and single-sum reindexings.

## Source correspondence

* Section 3, Eq. (1) & examples (`main.tex` lines 157–166):
  `Papers.arxiv_2201_02066.hammingSupportSet`,
  `Papers.arxiv_2201_02066.hammingSupportSet_zero_seven`,
  `Papers.arxiv_2201_02066.hammingSupportSet_one_seven`,
  `Papers.arxiv_2201_02066.hammingSupportSet_two_seven`,
  `Papers.arxiv_2201_02066.hammingSupportSet_three_fifteen`,
  `Papers.arxiv_2201_02066.two_pow_sub_one_mem_hammingSupportSet`.
* Section 3, Proposition 3.1 (`main.tex` lines 177–186):
  `Papers.arxiv_2201_02066.hammingBlockIndex_mem_hammingSupportSet`,
  `Papers.arxiv_2201_02066.hammingBlockSet_subset_hammingSupportSet`.
* Section 3, Theorem 3.1 (`main.tex` lines 194–204): `Papers.arxiv_2201_02066.hammingBlockSet`,
  `Papers.arxiv_2201_02066.hammingBlockSet_eq_hammingSupportSet`,
  `Papers.arxiv_2201_02066.card_hammingSupportSet`.
* Section 3, Corollary 3.1, Eqs. (4)–(5) (`main.tex` lines 207–223):
  `Papers.arxiv_2201_02066.sum_hammingSupportSet_eq_doubleSum`,
  `Papers.arxiv_2201_02066.sum_hammingSupportSet_sdiff_two_pow_eq_doubleSum`.
* Section 3, Theorem 3.2, Eq. (6) (`main.tex` lines 264–275):
  `Papers.arxiv_2201_02066.hammingStrideIndex`, `Papers.arxiv_2201_02066.hammingStrideSet`,
  `Papers.arxiv_2201_02066.hammingStrideSet_eq_hammingBlockSet`,
  `Papers.arxiv_2201_02066.hammingStrideSet_eq_hammingSupportSet`.
* Section 3, Corollary 3.2, Eqs. (7)–(8) (`main.tex` lines 278–298):
  `Papers.arxiv_2201_02066.sum_hammingSupportSet_eq_strideSum`,
  `Papers.arxiv_2201_02066.sum_hammingSupportSet_sdiff_two_pow_eq_strideSum`.
* Section 3, Corollary 3.3, Eqs. (10)–(11) (`main.tex` lines 304–316):
  `Papers.arxiv_2201_02066.hammingStrideIndex_eq_div_add`,
  `Papers.arxiv_2201_02066.sum_hammingSupportSet_eq_divSum`,
  `Papers.arxiv_2201_02066.sum_hammingSupportSet_sdiff_two_pow_eq_divSum`.
-/

@[expose] public section

namespace Papers.arxiv_2201_02066

/-! ### Binary support sets -/

/-- The Hamming support set of natural numbers `u ≤ n` whose `j`-th binary digit is `1`. -/
def hammingSupportSet (j n : ℕ) : Finset ℕ :=
  (Finset.Icc 0 n).filter fun u ↦ u.testBit j

/-- Definitional expansion of `Papers.arxiv_2201_02066.hammingSupportSet`. -/
theorem hammingSupportSet_def (j n : ℕ) :
    hammingSupportSet j n = (Finset.Icc 0 n).filter fun u ↦ u.testBit j := rfl

/-- Membership characterization for `Papers.arxiv_2201_02066.hammingSupportSet`. -/
@[simp, grind =]
theorem mem_hammingSupportSet_iff {j n u : ℕ} :
    u ∈ hammingSupportSet j n ↔ u ≤ n ∧ u.testBit j = true := by
  simp [hammingSupportSet_def]

/-- Every element of `hammingSupportSet j n` is strictly positive. -/
theorem pos_of_mem_hammingSupportSet {j n u : ℕ} (hu : u ∈ hammingSupportSet j n) :
    0 < u := by
  rw [mem_hammingSupportSet_iff] at hu
  refine Nat.pos_of_ne_zero fun h0 ↦ ?_
  simp [h0] at hu

/-- Every element of `hammingSupportSet j n` is at most `n`. -/
theorem le_of_mem_hammingSupportSet {j n u : ℕ} (hu : u ∈ hammingSupportSet j n) :
    u ≤ n :=
  (mem_hammingSupportSet_iff.mp hu).1

/-- If `2 ^ j ≤ n`, then `2 ^ j` belongs to `hammingSupportSet j n`. -/
theorem two_pow_mem_hammingSupportSet {j n : ℕ} (hj : 2 ^ j ≤ n) :
    2 ^ j ∈ hammingSupportSet j n :=
  mem_hammingSupportSet_iff.mpr ⟨hj, by simp⟩

/-- A power of two `2 ^ j` lies in `hammingSupportSet j' (2 ^ k - 1)` if and only if
`j < k` and `j' = j`. -/
theorem two_pow_mem_hammingSupportSet_iff {j j' k : ℕ} :
    2 ^ j ∈ hammingSupportSet j' (2 ^ k - 1) ↔ j < k ∧ j' = j := by
  rw [mem_hammingSupportSet_iff, Nat.testBit_two_pow, decide_eq_true_iff, eq_comm (a := j)]
  have hlt : 2 ^ j ≤ 2 ^ k - 1 ↔ j < k := by
    rw [Nat.le_sub_one_iff_lt (Nat.two_pow_pos k), Nat.pow_lt_pow_iff_right (by omega : 1 < 2)]
  rw [hlt]

/-- If `j < k`, then `2 ^ k - 1` lies in `hammingSupportSet j (2 ^ k - 1)`. -/
theorem two_pow_sub_one_mem_hammingSupportSet {j k : ℕ} (hj : j < k) :
    2 ^ k - 1 ∈ hammingSupportSet j (2 ^ k - 1) := by
  rw [mem_hammingSupportSet_iff]
  refine ⟨le_rfl, ?_⟩
  rw [← Nat.finTwoPowEquivFinset_symm_univ k,
    Nat.testBit_finTwoPowEquivFinset_symm Finset.univ ⟨j, hj⟩, decide_eq_true_iff]
  exact Finset.mem_univ _

/-- Explicit evaluation of `hammingSupportSet 0 7`. -/
theorem hammingSupportSet_zero_seven :
    hammingSupportSet 0 7 = {1, 3, 5, 7} := by
  decide

/-- Explicit evaluation of `hammingSupportSet 1 7`. -/
theorem hammingSupportSet_one_seven :
    hammingSupportSet 1 7 = {2, 3, 6, 7} := by
  decide

/-- Explicit evaluation of `hammingSupportSet 2 7`. -/
theorem hammingSupportSet_two_seven :
    hammingSupportSet 2 7 = {4, 5, 6, 7} := by
  decide

/-- Explicit evaluation of `hammingSupportSet 3 15`. -/
theorem hammingSupportSet_three_fifteen :
    hammingSupportSet 3 15 = {8, 9, 10, 11, 12, 13, 14, 15} := by
  decide

/-! ### Block-indexed sets -/

/-- Block-structured index `(2 * α + 1) * 2 ^ j + i` enumerating elements with bit `j` set. -/
def hammingBlockIndex (j α i : ℕ) : ℕ :=
  (2 * α + 1) * 2 ^ j + i

/-- Definitional expansion of `Papers.arxiv_2201_02066.hammingBlockIndex`. -/
theorem hammingBlockIndex_def (j α i : ℕ) :
    hammingBlockIndex j α i = (2 * α + 1) * 2 ^ j + i := rfl

/-- Block-indexed finite set corresponding to bit `j` and word length `2 ^ k - 1`. -/
def hammingBlockSet (j k : ℕ) : Finset ℕ :=
  ((Finset.Icc 0 (2 ^ (k - j - 1) - 1)) ×ˢ (Finset.Icc 0 (2 ^ j - 1))).image
    fun p ↦ hammingBlockIndex j p.1 p.2

/-- Definitional expansion of `Papers.arxiv_2201_02066.hammingBlockSet`. -/
theorem hammingBlockSet_def (j k : ℕ) :
    hammingBlockSet j k =
      ((Finset.Icc 0 (2 ^ (k - j - 1) - 1)) ×ˢ (Finset.Icc 0 (2 ^ j - 1))).image
        fun p ↦ hammingBlockIndex j p.1 p.2 := rfl

/-- Membership characterization for `Papers.arxiv_2201_02066.hammingBlockSet`. -/
@[simp, grind =]
theorem mem_hammingBlockSet_iff {j k u : ℕ} :
    u ∈ hammingBlockSet j k ↔
      ∃ α ≤ 2 ^ (k - j - 1) - 1, ∃ i ≤ 2 ^ j - 1, hammingBlockIndex j α i = u := by
  simp only [hammingBlockSet_def, Finset.mem_image, Finset.mem_product, Finset.mem_Icc,
    zero_le, true_and, Prod.exists]
  exact ⟨fun ⟨α, i, ⟨hα, hi⟩, hu⟩ ↦ ⟨α, hα, i, hi, hu⟩,
    fun ⟨α, hα, i, hi, hu⟩ ↦ ⟨α, i, ⟨hα, hi⟩, hu⟩⟩

/-- At `(α, i) = (0, 0)`, `hammingBlockIndex j 0 0` equals `2 ^ j`. -/
@[simp]
theorem hammingBlockIndex_zero_zero (j : ℕ) :
    hammingBlockIndex j 0 0 = 2 ^ j := by
  simp [hammingBlockIndex_def]

/-- Uniqueness of `(α, i)` in `hammingBlockIndex j α i` when `i, i' < 2 ^ j`. -/
theorem hammingBlockIndex_eq_iff {j α i α' i' : ℕ} (hi : i < 2 ^ j) (hi' : i' < 2 ^ j) :
    hammingBlockIndex j α i = hammingBlockIndex j α' i' ↔ α = α' ∧ i = i' := by
  constructor
  · intro h
    rw [hammingBlockIndex_def, hammingBlockIndex_def] at h
    have hpos : 0 < 2 ^ j := Nat.two_pow_pos j
    have hdiv : ((2 * α + 1) * 2 ^ j + i) / 2 ^ j =
        ((2 * α' + 1) * 2 ^ j + i') / 2 ^ j := by rw [h]
    have hmod : ((2 * α + 1) * 2 ^ j + i) % 2 ^ j =
        ((2 * α' + 1) * 2 ^ j + i') % 2 ^ j := by rw [h]
    rw [mul_comm (2 * α + 1), mul_comm (2 * α' + 1),
      Nat.mul_add_div hpos, Nat.mul_add_div hpos,
      Nat.div_eq_of_lt hi, Nat.div_eq_of_lt hi'] at hdiv
    rw [mul_comm (2 * α + 1), mul_comm (2 * α' + 1),
      Nat.mul_add_mod, Nat.mul_add_mod,
      Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hi'] at hmod
    omega
  · rintro ⟨rfl, rfl⟩
    rfl

/-- For `i < 2 ^ j`, bit `j` of `hammingBlockIndex j α i` is `true`. -/
theorem testBit_hammingBlockIndex {j α i : ℕ} (hi : i < 2 ^ j) :
    (hammingBlockIndex j α i).testBit j = true := by
  rw [hammingBlockIndex_def, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_iff]
  have hpos : 0 < 2 ^ j := Nat.two_pow_pos j
  rw [mul_comm (2 * α + 1), Nat.mul_add_div hpos, Nat.div_eq_of_lt hi, add_zero]
  omega

private lemma two_mul_two_pow_mul_two_pow {j k : ℕ} (hj : j < k) :
    2 * 2 ^ (k - j - 1) * 2 ^ j = 2 ^ k := by
  calc
    2 * 2 ^ (k - j - 1) * 2 ^ j = 2 ^ 1 * 2 ^ (k - j - 1) * 2 ^ j := by rw [pow_one]
    _ = 2 ^ (1 + (k - j - 1) + j) := by rw [pow_add, pow_add]
    _ = 2 ^ k := by congr 1; omega

/-- Upper bound `hammingBlockIndex j α i ≤ 2 ^ k - 1` for `j < k`, `α ≤ 2 ^ (k - j - 1) - 1`,
and `i ≤ 2 ^ j - 1`. -/
theorem hammingBlockIndex_le_two_pow_sub_one {j k α i : ℕ} (hj : j < k)
    (hα : α ≤ 2 ^ (k - j - 1) - 1) (hi : i ≤ 2 ^ j - 1) :
    hammingBlockIndex j α i ≤ 2 ^ k - 1 := by
  rw [hammingBlockIndex_def]
  have h2j : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  have h2m : 1 ≤ 2 ^ (k - j - 1) := Nat.one_le_two_pow
  have hmul : (2 * α + 1) * 2 ^ j ≤ (2 * (2 ^ (k - j - 1) - 1) + 1) * 2 ^ j :=
    Nat.mul_le_mul_right _ (by omega)
  have htop : (2 * (2 ^ (k - j - 1) - 1) + 1) * 2 ^ j + (2 ^ j - 1) = 2 ^ k - 1 := by
    have h1 : 2 * (2 ^ (k - j - 1) - 1) + 1 = 2 * 2 ^ (k - j - 1) - 1 := by omega
    rw [h1, Nat.sub_mul, one_mul, two_mul_two_pow_mul_two_pow hj]
    have hge : 2 ^ j ≤ 2 ^ k := Nat.pow_le_pow_right Nat.two_pos (by omega)
    omega
  omega

/-- Every block index `hammingBlockIndex j α i` with `α ≤ 2 ^ (k - j - 1) - 1` and
`i ≤ 2 ^ j - 1` (for `1 ≤ k` and `j < k`) satisfies `1 ≤ hammingBlockIndex j α i` and belongs
to `hammingSupportSet j (2 ^ k - 1)`. -/
theorem hammingBlockIndex_mem_hammingSupportSet {j k α i : ℕ} (hk : 1 ≤ k) (hj : j < k)
    (hα : α ≤ 2 ^ (k - j - 1) - 1) (hi : i ≤ 2 ^ j - 1) :
    1 ≤ hammingBlockIndex j α i ∧
      hammingBlockIndex j α i ∈ hammingSupportSet j (2 ^ k - 1) := by
  have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel hk
  have hpos : 1 ≤ hammingBlockIndex j α i := by
    rw [hammingBlockIndex_def]
    have hmul : 1 ≤ (2 * α + 1) * 2 ^ j := Nat.mul_pos (by omega) (Nat.two_pow_pos j)
    omega
  refine ⟨hpos, mem_hammingSupportSet_iff.mpr
    ⟨?_, testBit_hammingBlockIndex (Nat.lt_of_le_sub_one (Nat.two_pow_pos j) hi)⟩⟩
  rw [← hk1]
  exact hammingBlockIndex_le_two_pow_sub_one (Nat.lt_of_lt_of_eq hj hk1.symm)
    (by rw [show k - 1 + 1 - j - 1 = k - j - 1 by omega]; exact hα) hi

/-- Inclusion of `hammingBlockSet j k` in `hammingSupportSet j (2 ^ k - 1)` for `1 ≤ k` and
`j < k`. -/
theorem hammingBlockSet_subset_hammingSupportSet {j k : ℕ} (hk : 1 ≤ k) (hj : j < k) :
    hammingBlockSet j k ⊆ hammingSupportSet j (2 ^ k - 1) := by
  intro u hu
  rcases mem_hammingBlockSet_iff.mp hu with ⟨α, hα, i, hi, rfl⟩
  exact (hammingBlockIndex_mem_hammingSupportSet hk hj hα hi).2

private lemma injOn_hammingBlockIndex (j m : ℕ) :
    Set.InjOn (fun p : ℕ × ℕ ↦ hammingBlockIndex j p.1 p.2)
      (((Finset.Icc 0 m) ×ˢ (Finset.Icc 0 (2 ^ j - 1)) : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
  rintro ⟨α, i⟩ hp ⟨α', i'⟩ hp' h
  simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_Icc] at hp hp'
  have hi : i < 2 ^ j := Nat.lt_of_le_sub_one (Nat.two_pow_pos j) hp.2.2
  have hi' : i' < 2 ^ j := Nat.lt_of_le_sub_one (Nat.two_pow_pos j) hp'.2.2
  rcases (hammingBlockIndex_eq_iff hi hi').mp h with ⟨rfl, rfl⟩
  rfl

/-- Equality of `hammingBlockSet j k` and `hammingSupportSet j (2 ^ k - 1)` for `1 ≤ k` and
`j < k`. -/
theorem hammingBlockSet_eq_hammingSupportSet {j k : ℕ} (hk : 1 ≤ k) (hj : j < k) :
    hammingBlockSet j k = hammingSupportSet j (2 ^ k - 1) := by
  apply Finset.Subset.antisymm (hammingBlockSet_subset_hammingSupportSet hk hj)
  intro u hu
  rw [mem_hammingSupportSet_iff] at hu
  rcases hu with ⟨hu_le, hu_bit⟩
  rw [mem_hammingBlockSet_iff]
  have hpos : 0 < 2 ^ j := Nat.two_pow_pos j
  have hu_lt : u < 2 ^ k := Nat.lt_of_le_sub_one (Nat.two_pow_pos k) hu_le
  set q := u / 2 ^ j
  set i := u % 2 ^ j
  have hi_le : i ≤ 2 ^ j - 1 := Nat.le_sub_one_of_lt (Nat.mod_lt u hpos)
  have hq_mod : q % 2 = 1 := by
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_iff] at hu_bit
    exact hu_bit
  set α := q / 2
  have hq_eq : q = 2 * α + 1 := by omega
  have hu_eq : hammingBlockIndex j α i = u := by
    rw [hammingBlockIndex_def, ← hq_eq]
    exact Nat.div_add_mod' u (2 ^ j)
  have hα_le : α ≤ 2 ^ (k - j - 1) - 1 := by
    have hle : (2 * α + 1) * 2 ^ j ≤ u := by
      rw [← hu_eq, hammingBlockIndex_def]
      omega
    have hmul_lt : (2 * α + 1) * 2 ^ j < (2 * 2 ^ (k - j - 1)) * 2 ^ j := by
      rw [two_mul_two_pow_mul_two_pow hj]
      omega
    have hlt : 2 * α + 1 < 2 * 2 ^ (k - j - 1) := Nat.lt_of_mul_lt_mul_right hmul_lt
    omega
  exact ⟨α, hα_le, i, hi_le, hu_eq⟩

/-- Cardinality of `hammingSupportSet j (2 ^ k - 1)` for `1 ≤ k` and `j < k`. -/
theorem card_hammingSupportSet {j k : ℕ} (hk : 1 ≤ k) (hj : j < k) :
    (hammingSupportSet j (2 ^ k - 1)).card = 2 ^ (k - 1) := by
  rw [← hammingBlockSet_eq_hammingSupportSet hk hj, hammingBlockSet_def,
    Finset.card_image_of_injOn (injOn_hammingBlockIndex j (2 ^ (k - j - 1) - 1)),
    Finset.card_product, Nat.card_Icc, Nat.card_Icc]
  simp only [tsub_zero]
  rw [Nat.sub_add_cancel Nat.one_le_two_pow, Nat.sub_add_cancel Nat.one_le_two_pow, ← pow_add,
    show k - j - 1 + j = k - 1 by omega]

/-- Double-sum reindexing of a sum over `hammingSupportSet j (2 ^ k - 1)` for `1 ≤ k` and
`j < k`. -/
theorem sum_hammingSupportSet_eq_doubleSum {M : Type*} [AddCommMonoid M] {j k : ℕ}
    (hk : 1 ≤ k) (hj : j < k) (f : ℕ → M) :
    ∑ u ∈ hammingSupportSet j (2 ^ k - 1), f u =
      ∑ α ∈ Finset.Icc 0 (2 ^ (k - j - 1) - 1),
        ∑ i ∈ Finset.Icc 0 (2 ^ j - 1), f (hammingBlockIndex j α i) := by
  rw [← hammingBlockSet_eq_hammingSupportSet hk hj, hammingBlockSet_def,
    Finset.sum_image (injOn_hammingBlockIndex j (2 ^ (k - j - 1) - 1)),
    Finset.sum_product]

/-- Double-sum reindexing of a sum over `hammingSupportSet j (2 ^ k - 1) \ {2 ^ j}` for
`1 ≤ k` and `j < k`, splitting the `α = 0` row (with `i ≥ 1`) from the remaining rows `α ≥ 1`. -/
theorem sum_hammingSupportSet_sdiff_two_pow_eq_doubleSum {M : Type*} [AddCommMonoid M]
    {j k : ℕ} (hk : 1 ≤ k) (hj : j < k) (f : ℕ → M) :
    ∑ u ∈ hammingSupportSet j (2 ^ k - 1) \ {2 ^ j}, f u =
      (∑ i ∈ Finset.Icc 1 (2 ^ j - 1), f (hammingBlockIndex j 0 i)) +
        ∑ α ∈ Finset.Icc 1 (2 ^ (k - j - 1) - 1),
          ∑ i ∈ Finset.Icc 0 (2 ^ j - 1), f (hammingBlockIndex j α i) := by
  let A := Finset.Icc 0 (2 ^ (k - j - 1) - 1)
  let B := Finset.Icc 0 (2 ^ j - 1)
  let φ : ℕ × ℕ → ℕ := fun p ↦ hammingBlockIndex j p.1 p.2
  have hinj := injOn_hammingBlockIndex j (2 ^ (k - j - 1) - 1)
  have hsdiff : ((A ×ˢ B).image φ) \ {2 ^ j} = ((A ×ˢ B) \ {(0, 0)}).image φ := by
    ext u
    simp only [Finset.mem_sdiff, Finset.mem_image, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, hne⟩
      refine ⟨p, ⟨hp, ?_⟩, rfl⟩
      rintro rfl
      exact hne (hammingBlockIndex_zero_zero j)
    · rintro ⟨p, ⟨hp, hp0⟩, rfl⟩
      refine ⟨⟨p, hp, rfl⟩, ?_⟩
      intro h
      apply hp0
      apply hinj hp (by simp)
      exact h.trans (hammingBlockIndex_zero_zero j).symm
  have hdecomp : (A ×ˢ B) \ {(0, 0)} =
      ({0} ×ˢ Finset.Icc 1 (2 ^ j - 1)) ∪ (Finset.Icc 1 (2 ^ (k - j - 1) - 1) ×ˢ B) := by
    ext ⟨α, i⟩
    simp only [A, B, Finset.mem_sdiff, Finset.mem_product, Finset.mem_Icc,
      Finset.mem_singleton, Finset.mem_union, Prod.mk.injEq]
    omega
  have hdisj : Disjoint
      ({0} ×ˢ Finset.Icc 1 (2 ^ j - 1))
      (Finset.Icc 1 (2 ^ (k - j - 1) - 1) ×ˢ B) := by
    rw [Finset.disjoint_left]
    intro ⟨α, i⟩ h1 h2
    simp only [Finset.mem_product, Finset.mem_singleton, Finset.mem_Icc] at h1 h2
    omega
  have hinj_sub : Set.InjOn φ (((A ×ˢ B) \ {(0, 0)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) :=
    hinj.mono (Finset.coe_subset.mpr Finset.sdiff_subset)
  rw [← hammingBlockSet_eq_hammingSupportSet hk hj, hammingBlockSet_def]
  change ∑ u ∈ ((A ×ˢ B).image φ) \ {2 ^ j}, f u = _
  rw [hsdiff, Finset.sum_image hinj_sub, hdecomp, Finset.sum_union hdisj,
    Finset.sum_product, Finset.sum_singleton, Finset.sum_product]

/-! ### Stride-indexed sets -/

/-- Stride-indexed formula `2 ^ j + 2 * i - i % 2 ^ j` enumerating elements with bit `j` set. -/
def hammingStrideIndex (j i : ℕ) : ℕ :=
  2 ^ j + 2 * i - i % 2 ^ j

/-- Definitional expansion of `Papers.arxiv_2201_02066.hammingStrideIndex`. -/
theorem hammingStrideIndex_def (j i : ℕ) :
    hammingStrideIndex j i = 2 ^ j + 2 * i - i % 2 ^ j := rfl

/-- Stride-indexed finite set corresponding to bit `j` and word length `2 ^ k - 1`. -/
def hammingStrideSet (j k : ℕ) : Finset ℕ :=
  (Finset.Icc 0 (2 ^ (k - 1) - 1)).image (hammingStrideIndex j)

/-- Definitional expansion of `Papers.arxiv_2201_02066.hammingStrideSet`. -/
theorem hammingStrideSet_def (j k : ℕ) :
    hammingStrideSet j k = (Finset.Icc 0 (2 ^ (k - 1) - 1)).image (hammingStrideIndex j) := rfl

/-- Membership characterization for `Papers.arxiv_2201_02066.hammingStrideSet`. -/
@[simp, grind =]
theorem mem_hammingStrideSet_iff {j k u : ℕ} :
    u ∈ hammingStrideSet j k ↔
      ∃ i ≤ 2 ^ (k - 1) - 1, hammingStrideIndex j i = u := by
  simp [hammingStrideSet_def]

/-- At `i = 0`, `hammingStrideIndex j 0` equals `2 ^ j`. -/
@[simp]
theorem hammingStrideIndex_zero (j : ℕ) :
    hammingStrideIndex j 0 = 2 ^ j := by
  simp [hammingStrideIndex_def]

/-- Identification of `hammingStrideIndex j i` with
`hammingBlockIndex j (i / 2 ^ j) (i % 2 ^ j)`. -/
theorem hammingStrideIndex_eq_blockIndex (j i : ℕ) :
    hammingStrideIndex j i = hammingBlockIndex j (i / 2 ^ j) (i % 2 ^ j) := by
  rw [hammingStrideIndex_def, hammingBlockIndex_def]
  set c := 2 ^ j
  have hdiv : i / c * c + i % c = i := Nat.div_add_mod' i c
  have hmod : i % c ≤ i := Nat.mod_le i c
  have hmul : (2 * (i / c) + 1) * c = 2 * (i / c * c) + c := by
    rw [add_mul, one_mul, mul_assoc]
  change c + 2 * i - i % c = (2 * (i / c) + 1) * c + i % c
  omega

/-- Injectivity of `hammingStrideIndex j` for every fixed `j`. -/
theorem hammingStrideIndex_injective (j : ℕ) :
    Function.Injective (hammingStrideIndex j) := by
  intro i i' h
  rw [hammingStrideIndex_eq_blockIndex, hammingStrideIndex_eq_blockIndex] at h
  have hpos : 0 < 2 ^ j := Nat.two_pow_pos j
  rcases (hammingBlockIndex_eq_iff (Nat.mod_lt i hpos) (Nat.mod_lt i' hpos)).mp h with
    ⟨hdiv, hmod⟩
  rw [← Nat.div_add_mod' i (2 ^ j), ← Nat.div_add_mod' i' (2 ^ j), hdiv, hmod]

/-- Characterization of when `hammingStrideIndex j i = 2 ^ j`. -/
theorem hammingStrideIndex_eq_two_pow_iff {j i : ℕ} :
    hammingStrideIndex j i = 2 ^ j ↔ i = 0 := by
  rw [← hammingStrideIndex_zero j]
  exact (hammingStrideIndex_injective j).eq_iff

/-- Quotient-remainder identity `hammingStrideIndex j i = 2 ^ j * (1 + i / 2 ^ j) + i`. -/
theorem hammingStrideIndex_eq_div_add (j i : ℕ) :
    hammingStrideIndex j i = 2 ^ j * (1 + i / 2 ^ j) + i := by
  rw [hammingStrideIndex_def]
  have hdiv : 2 ^ j * (i / 2 ^ j) + i % 2 ^ j = i := Nat.div_add_mod i (2 ^ j)
  have hmod : i % 2 ^ j ≤ i := Nat.mod_le i (2 ^ j)
  rw [mul_add, mul_one]
  omega

/-- Equality of `hammingStrideSet j k` and `hammingBlockSet j k` for `1 ≤ k` and `j < k`. -/
theorem hammingStrideSet_eq_hammingBlockSet {j k : ℕ} (hk : 1 ≤ k) (hj : j < k) :
    hammingStrideSet j k = hammingBlockSet j k := by
  ext u
  rw [mem_hammingStrideSet_iff, mem_hammingBlockSet_iff]
  have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel hk
  have hpos : 0 < 2 ^ j := Nat.two_pow_pos j
  have hexp_nat : k - j - 1 + j = k - 1 :=
    calc k - j - 1 + j
      _ = k - (j + 1) + j := Nat.sub_sub k j 1 ▸ rfl
      _ = (k - 1 + 1) - (j + 1) + j := hk1 ▸ rfl
      _ = (k - 1 - j) + j := Nat.add_sub_add_right (k - 1) 1 j ▸ rfl
      _ = k - 1 := Nat.sub_add_cancel (Nat.le_pred_of_lt hj)
  have hexp : 2 ^ (k - j - 1) * 2 ^ j = 2 ^ (k - 1) := by
    rw [← pow_add, hexp_nat]
  constructor
  · rintro ⟨i, hi, rfl⟩
    refine ⟨i / 2 ^ j, ?_, i % 2 ^ j, Nat.le_sub_one_of_lt (Nat.mod_lt i hpos),
      (hammingStrideIndex_eq_blockIndex j i).symm⟩
    have hi_lt : i < 2 ^ (k - 1) :=
      Nat.lt_of_le_sub_one (Nat.two_pow_pos (k - 1)) hi
    rw [← hexp, mul_comm] at hi_lt
    exact Nat.le_sub_one_of_lt (Nat.div_lt_of_lt_mul hi_lt)
  · rintro ⟨α, hα, i, hi, rfl⟩
    have hi_lt : i < 2 ^ j := Nat.lt_of_le_sub_one hpos hi
    refine ⟨α * 2 ^ j + i, ?_, ?_⟩
    · have hα_lt : α < 2 ^ (k - j - 1) :=
        Nat.lt_of_le_sub_one (Nat.two_pow_pos (k - j - 1)) hα
      have h1 : α * 2 ^ j + i < 2 ^ (k - j - 1) * 2 ^ j := by
        have hmul : α * 2 ^ j + 2 ^ j ≤ 2 ^ (k - j - 1) * 2 ^ j := by
          rw [← Nat.succ_mul]
          exact Nat.mul_le_mul_right _ hα_lt
        omega
      rw [hexp] at h1
      exact Nat.le_sub_one_of_lt h1
    · rw [hammingStrideIndex_eq_blockIndex, mul_comm α (2 ^ j), Nat.mul_add_div hpos,
        Nat.div_eq_of_lt hi_lt, add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hi_lt]

/-- Equality of `hammingStrideSet j k` and `hammingSupportSet j (2 ^ k - 1)` for `1 ≤ k` and
`j < k`. -/
theorem hammingStrideSet_eq_hammingSupportSet {j k : ℕ} (hk : 1 ≤ k) (hj : j < k) :
    hammingStrideSet j k = hammingSupportSet j (2 ^ k - 1) :=
  (hammingStrideSet_eq_hammingBlockSet hk hj).trans
    (hammingBlockSet_eq_hammingSupportSet hk hj)

/-- Stride-indexed reindexing of a sum over `hammingSupportSet j (2 ^ k - 1)` for `1 ≤ k` and
`j < k`. -/
theorem sum_hammingSupportSet_eq_strideSum {M : Type*} [AddCommMonoid M] {j k : ℕ}
    (hk : 1 ≤ k) (hj : j < k) (f : ℕ → M) :
    ∑ u ∈ hammingSupportSet j (2 ^ k - 1), f u =
      ∑ i ∈ Finset.Icc 0 (2 ^ (k - 1) - 1), f (hammingStrideIndex j i) := by
  rw [← hammingStrideSet_eq_hammingSupportSet hk hj, hammingStrideSet_def,
    Finset.sum_image (fun i _ i' _ h ↦ hammingStrideIndex_injective j h)]

/-- Stride-indexed reindexing of a sum over `hammingSupportSet j (2 ^ k - 1) \ {2 ^ j}` for
`1 ≤ k` and `j < k`, starting the stride index at `i = 1`. -/
theorem sum_hammingSupportSet_sdiff_two_pow_eq_strideSum {M : Type*} [AddCommMonoid M]
    {j k : ℕ} (hk : 1 ≤ k) (hj : j < k) (f : ℕ → M) :
    ∑ u ∈ hammingSupportSet j (2 ^ k - 1) \ {2 ^ j}, f u =
      ∑ i ∈ Finset.Icc 1 (2 ^ (k - 1) - 1), f (hammingStrideIndex j i) := by
  rw [← hammingStrideSet_eq_hammingSupportSet hk hj, hammingStrideSet_def]
  have hsdiff : ((Finset.Icc 0 (2 ^ (k - 1) - 1)).image (hammingStrideIndex j)) \ {2 ^ j} =
      (Finset.Icc 1 (2 ^ (k - 1) - 1)).image (hammingStrideIndex j) := by
    ext u
    simp only [Finset.mem_sdiff, Finset.mem_image, Finset.mem_Icc, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨i, ⟨_, hi⟩, rfl⟩, hi0⟩
      refine ⟨i, ⟨?_, hi⟩, rfl⟩
      exact Nat.pos_of_ne_zero fun h ↦ hi0 ((hammingStrideIndex_eq_two_pow_iff).mpr h)
    · rintro ⟨i, ⟨hi1, hi⟩, rfl⟩
      refine ⟨⟨i, ⟨Nat.zero_le i, hi⟩, rfl⟩, ?_⟩
      rw [hammingStrideIndex_eq_two_pow_iff]
      omega
  rw [hsdiff, Finset.sum_image (fun i _ i' _ h ↦ hammingStrideIndex_injective j h)]

/-- Quotient-indexed reindexing of a sum over `hammingSupportSet j (2 ^ k - 1)` for `1 ≤ k` and
`j < k`. -/
theorem sum_hammingSupportSet_eq_divSum {M : Type*} [AddCommMonoid M] {j k : ℕ}
    (hk : 1 ≤ k) (hj : j < k) (f : ℕ → M) :
    ∑ u ∈ hammingSupportSet j (2 ^ k - 1), f u =
      ∑ i ∈ Finset.Icc 0 (2 ^ (k - 1) - 1), f (2 ^ j * (1 + i / 2 ^ j) + i) := by
  rw [sum_hammingSupportSet_eq_strideSum hk hj]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hammingStrideIndex_eq_div_add]

/-- Quotient-indexed reindexing of a sum over `hammingSupportSet j (2 ^ k - 1) \ {2 ^ j}` for
`1 ≤ k` and `j < k`, starting the index at `i = 1`. -/
theorem sum_hammingSupportSet_sdiff_two_pow_eq_divSum {M : Type*} [AddCommMonoid M]
    {j k : ℕ} (hk : 1 ≤ k) (hj : j < k) (f : ℕ → M) :
    ∑ u ∈ hammingSupportSet j (2 ^ k - 1) \ {2 ^ j}, f u =
      ∑ i ∈ Finset.Icc 1 (2 ^ (k - 1) - 1), f (2 ^ j * (1 + i / 2 ^ j) + i) := by
  rw [sum_hammingSupportSet_sdiff_two_pow_eq_strideSum hk hj]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hammingStrideIndex_eq_div_add]

end Papers.arxiv_2201_02066
