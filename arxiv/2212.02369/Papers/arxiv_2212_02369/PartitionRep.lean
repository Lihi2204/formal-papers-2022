module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wael Baalbaki, Thomas Garrity, "Generating
   New Partition Identities via a Generalized Continued Fraction Algorithm", arXiv:2212.02369,
   https://arxiv.org/abs/2212.02369, DOI: https://doi.org/10.37236/12178. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.PartitionStats
public import Papers.arxiv_2212_02369.SlowTriangle

import PaperLib.Combinatorics.Enumerative.Partition
import Mathlib.Combinatorics.Enumerative.Partition.Glaisher

/-!
# Partition Representations and Concrete Partition Counts

Part-multiplicity vector representations $(\lambda_1, \dots, \lambda_m) \times [k_1, \dots, k_m]$,
extremal statistics (`largestMult`, `secondLargestPart`, `secondLargestMult`, `penultimatePart`,
`penultimateMult`, `smallestMult`), generic parts-sum identification lemmas, bridge to the real cone
`SlowTriangle.cone`, Euler's odd-distinct identity, and concrete small partition counts.

## Main declarations

- `distinctPartSizesGe`, `distinctPartsList`, `partAt`,
  `multAt`, `parts_eq_sum_partAt`,
  `sum_multAt_mul_partAt`, `sigma_partition_ext`.
- `largestMult`, `smallestMult`, `secondLargestPart`,
  `secondLargestMult`, `penultimatePart`,
  `penultimateMult`.
- `sum_fin_split_zero_one`, `sum_fin_split_zero_last`,
  `parts_split_zero_one`, `parts_split_zero_last`,
  `parts_split_zero_one_last`, `sum_sub_replicate_largestMult`.
- `count_parts_eq_of_parts_sum`, `numDistinctParts_eq_of_parts_sum`,
  `partAt_eq_of_parts_sum`, `multAt_eq_of_parts_sum`,
  `largestPart_eq_of_parts_sum`, `largestMult_eq_of_parts_sum`,
  `smallestPart_eq_of_parts_sum`, `smallestMult_eq_of_parts_sum`,
  `secondLargestPart_eq_of_parts_sum`,
  `secondLargestMult_eq_of_parts_sum`,
  `penultimatePart_eq_of_parts_sum`,
  `penultimateMult_eq_of_parts_sum`.
- `ofPartMult`, `partMultEquiv`,
  `mem_distincts_iff_forall_multAt_eq_one`,
  `mem_odds_iff_forall_odd_partAt`, `euler_partition_identity`,
  `partAtReal`, `partAtReal_mem_cone`.
- `card_partition_four`, `card_partition_seven`,
  `card_distincts_seven`, `card_odds_seven`,
  `card_partition_eleven`.

## Source correspondence

Formalized under standard Lean axioms from `arXiv:2212.02369v1`:

`main.tex`: Section 2 ($p(4)=5$, $p(7)=15$, part-multiplicity
notation $\mathcal{P}_m, \mathcal{P}_{\geq m}$, Euler's theorem) and Appendix ($p(11)=56$).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_02369

open Nat.Partition

/-! ### Part-Multiplicity Representation and Dimension Accessors -/

/-- The finset of partitions of `n` having at least `k` distinct part sizes. -/
@[expose] def distinctPartSizesGe (n k : ℕ) : Finset n.Partition :=
  Finset.univ.filter fun p ↦ k ≤ p.numDistinctParts

theorem distinctPartSizesGe_def (n k : ℕ) :
    distinctPartSizesGe n k = Finset.univ.filter fun p ↦ k ≤ p.numDistinctParts :=
  rfl

@[simp, grind =]
theorem mem_distinctPartSizesGe {n k : ℕ} {p : n.Partition} :
    p ∈ distinctPartSizesGe n k ↔ k ≤ p.numDistinctParts := by
  simp [distinctPartSizesGe_def]

/-- For `n > 0`, the counts of partitions of `n` with `dim ≥ 2` and `dim = 1` sum to `p(n)`. -/
theorem card_distinctPartSizesGe_two_add_card_distinctPartSizes_one {n : ℕ} (hn : 0 < n) :
    (distinctPartSizesGe n 2).card + (distinctPartSizes n 1).card =
      Fintype.card n.Partition := by
  have hd : Disjoint (distinctPartSizes n 1) (distinctPartSizesGe n 2) :=
    Finset.disjoint_left.mpr fun p h1 h2 ↦ by
      rw [mem_distinctPartSizes] at h1
      rw [mem_distinctPartSizesGe] at h2
      omega
  have hu : distinctPartSizes n 1 ∪ distinctPartSizesGe n 2 = Finset.univ := by
    ext p
    simp only [Finset.mem_union, mem_distinctPartSizes, mem_distinctPartSizesGe,
      Finset.mem_univ, iff_true]
    have := numDistinctParts_pos hn p
    omega
  have h := Finset.card_union_of_disjoint hd
  rw [hu, Finset.card_univ] at h
  omega

/-- The strictly decreasing list of distinct part sizes occurring in `p`. -/
@[expose] def distinctPartsList {n : ℕ} (p : n.Partition) : List ℕ :=
  p.parts.toFinset.sort (· ≥ ·)

theorem distinctPartsList_def {n : ℕ} (p : n.Partition) :
    distinctPartsList p = p.parts.toFinset.sort (· ≥ ·) :=
  rfl

@[simp]
theorem length_distinctPartsList {n : ℕ} (p : n.Partition) :
    (distinctPartsList p).length = p.numDistinctParts := by
  rw [distinctPartsList_def, Finset.length_sort, numDistinctParts_def]

/-- `p.distinctPartsList` is strictly decreasing. -/
theorem pairwise_gt_distinctPartsList {n : ℕ} (p : n.Partition) :
    (distinctPartsList p).Pairwise (· > ·) :=
  (Finset.sortedGT_sort _).pairwise

@[simp]
theorem mem_distinctPartsList {n : ℕ} {p : n.Partition} {a : ℕ} :
    a ∈ distinctPartsList p ↔ a ∈ p.parts := by
  rw [distinctPartsList_def, Finset.mem_sort, Multiset.mem_toFinset]

/-- The `i`-th distinct part of `p` in strictly decreasing order (`0`-indexed). -/
@[expose] def partAt {n : ℕ} (p : n.Partition) (i : Fin p.numDistinctParts) : ℕ :=
  (distinctPartsList p)[i.1]'(by rw [length_distinctPartsList]; exact i.isLt)

theorem partAt_def {n : ℕ} (p : n.Partition) (i : Fin p.numDistinctParts) :
    partAt p i =
      (distinctPartsList p)[i.1]'(by rw [length_distinctPartsList]; exact i.isLt) :=
  rfl

/-- The multiplicity of the `i`-th distinct part `p.partAt i` in `p`. -/
@[expose] def multAt {n : ℕ} (p : n.Partition) (i : Fin p.numDistinctParts) : ℕ :=
  p.parts.count (partAt p i)

theorem multAt_def {n : ℕ} (p : n.Partition) (i : Fin p.numDistinctParts) :
    multAt p i = p.parts.count (partAt p i) :=
  rfl

/-- `p.partAt` is strictly decreasing in the index `i`. -/
theorem strictAnti_partAt {n : ℕ} (p : n.Partition) : StrictAnti (partAt p) :=
  fun _ _ hij ↦ (pairwise_gt_distinctPartsList p).rel_get_of_lt (by simpa using hij)

/-- Every `p.partAt i` belongs to `p.parts`. -/
theorem partAt_mem_parts {n : ℕ} (p : n.Partition) (i : Fin p.numDistinctParts) :
    partAt p i ∈ p.parts :=
  mem_distinctPartsList.mp (List.getElem_mem _)

/-- Every `p.partAt i` is positive. -/
theorem partAt_pos {n : ℕ} (p : n.Partition) (i : Fin p.numDistinctParts) :
    0 < partAt p i :=
  p.parts_pos (partAt_mem_parts p i)

/-- Every `p.multAt i` is positive. -/
theorem multAt_pos {n : ℕ} (p : n.Partition) (i : Fin p.numDistinctParts) :
    0 < multAt p i :=
  Multiset.count_pos.mpr (partAt_mem_parts p i)

/-- A natural number belongs to `p.parts` if and only if it equals `p.partAt i` for some `i`. -/
theorem mem_parts_iff_exists_partAt {n : ℕ} {p : n.Partition} {a : ℕ} :
    a ∈ p.parts ↔ ∃ i : Fin p.numDistinctParts, partAt p i = a := by
  rw [← mem_distinctPartsList, List.mem_iff_getElem]
  exact ⟨fun ⟨k, hk, h⟩ ↦ ⟨⟨k, by simpa [length_distinctPartsList] using hk⟩, h⟩,
    fun ⟨i, h⟩ ↦ ⟨i.1, by rw [length_distinctPartsList]; exact i.isLt, h⟩⟩

/-- Canonical expansion of `p.parts` as a sum of `Multiset.replicate (p.multAt i) (p.partAt i)`. -/
theorem parts_eq_sum_partAt {n : ℕ} (p : n.Partition) :
    p.parts = ∑ i : Fin p.numDistinctParts, Multiset.replicate (multAt p i) (partAt p i) := by
  ext a
  rw [Multiset.count_sum']
  simp_rw [Multiset.count_replicate]
  by_cases ha : a ∈ p.parts
  · obtain ⟨i₀, rfl⟩ := mem_parts_iff_exists_partAt.mp ha
    rw [Finset.sum_eq_single i₀]
    · simp [multAt_def]
    · intro j _ hj
      split_ifs with h
      · exact absurd ((strictAnti_partAt p).injective h) hj
      · rfl
    · simp
  · rw [Multiset.count_eq_zero.mpr ha, Finset.sum_eq_zero]
    intro i _
    split_ifs with h
    · exact absurd (h ▸ partAt_mem_parts p i) ha
    · rfl

/-- Dot-product identity $\sum_{i=1}^{m} k_i \lambda_i = n$. -/
theorem sum_multAt_mul_partAt {n : ℕ} (p : n.Partition) :
    ∑ i : Fin p.numDistinctParts, multAt p i * partAt p i = n := by
  have hs := congrArg Multiset.sum (parts_eq_sum_partAt p)
  rw [p.parts_sum, Multiset.sum_sum] at hs
  simpa [Multiset.sum_replicate, smul_eq_mul] using hs.symm

/-- Equality criterion in `Σ n : ℕ, n.Partition` from equal `parts` multisets. -/
theorem sigma_partition_ext {a b : ℕ} {p : a.Partition} {q : b.Partition}
    (hparts : p.parts = q.parts) : (⟨a, p⟩ : Σ n : ℕ, n.Partition) = ⟨b, q⟩ := by
  have hab : a = b := by rw [← p.parts_sum, ← q.parts_sum, hparts]
  subst hab
  exact congrArg (Sigma.mk _) (Nat.Partition.ext hparts)

/-! ### Extremal Parts and Multiplicities -/

/-- The multiplicity `k₁` of the largest part of `p`. -/
@[expose] def largestMult {n : ℕ} (p : n.Partition) : ℕ :=
  p.parts.count p.largestPart

theorem largestMult_def {n : ℕ} (p : n.Partition) :
    largestMult p = p.parts.count p.largestPart :=
  rfl

/-- The multiplicity `k_m` of the smallest part of `p`. -/
@[expose] def smallestMult {n : ℕ} (p : n.Partition) : ℕ :=
  p.parts.count p.smallestPart

theorem smallestMult_def {n : ℕ} (p : n.Partition) :
    smallestMult p = p.parts.count p.smallestPart :=
  rfl

/-- For `n > 0`, the multiplicity of the largest part of `p` is positive. -/
theorem largestMult_pos {n : ℕ} (hn : 0 < n) (p : n.Partition) : 0 < largestMult p :=
  Multiset.count_pos.mpr (largestPart_mem_parts hn p)

/-- For `n > 0`, the multiplicity of the smallest part of `p` is positive. -/
theorem smallestMult_pos {n : ℕ} (hn : 0 < n) (p : n.Partition) : 0 < smallestMult p :=
  Multiset.count_pos.mpr (smallestPart_mem_parts hn p)

/-- `Multiset.replicate p.largestMult p.largestPart ≤ p.parts`. -/
theorem replicate_largestMult_le_parts {n : ℕ} (p : n.Partition) :
    Multiset.replicate (largestMult p) p.largestPart ≤ p.parts := by
  rw [Multiset.le_iff_count]
  intro a
  rw [Multiset.count_replicate]
  split_ifs with h
  · exact h ▸ le_rfl
  · exact Nat.zero_le _

/-- `Multiset.replicate p.smallestMult p.smallestPart ≤ p.parts`. -/
theorem replicate_smallestMult_le_parts {n : ℕ} (p : n.Partition) :
    Multiset.replicate (smallestMult p) p.smallestPart ≤ p.parts := by
  rw [Multiset.le_iff_count]
  intro a
  rw [Multiset.count_replicate]
  split_ifs with h
  · exact h ▸ le_rfl
  · exact Nat.zero_le _

/-- The second largest distinct part `λ₂` of `p` when `2 ≤ p.numDistinctParts`. -/
@[expose] def secondLargestPart {n : ℕ} (p : n.Partition) (hp : 2 ≤ p.numDistinctParts) : ℕ :=
  partAt p ⟨1, hp⟩

theorem secondLargestPart_def {n : ℕ} (p : n.Partition) (hp : 2 ≤ p.numDistinctParts) :
    secondLargestPart p hp = partAt p ⟨1, hp⟩ :=
  rfl

/-- The multiplicity `k₂` of the second largest distinct part of `p`. -/
@[expose] def secondLargestMult {n : ℕ} (p : n.Partition) (hp : 2 ≤ p.numDistinctParts) : ℕ :=
  multAt p ⟨1, hp⟩

theorem secondLargestMult_def {n : ℕ} (p : n.Partition) (hp : 2 ≤ p.numDistinctParts) :
    secondLargestMult p hp = multAt p ⟨1, hp⟩ :=
  rfl

/-- The penultimate distinct part `λ_{m-1}` of `p` when `2 ≤ p.numDistinctParts`. -/
@[expose] def penultimatePart {n : ℕ} (p : n.Partition) (hp : 2 ≤ p.numDistinctParts) : ℕ :=
  partAt p ⟨p.numDistinctParts - 2, by omega⟩

theorem penultimatePart_def {n : ℕ} (p : n.Partition) (hp : 2 ≤ p.numDistinctParts) :
    penultimatePart p hp = partAt p ⟨p.numDistinctParts - 2, by omega⟩ :=
  rfl

/-- The multiplicity `k_{m-1}` of the penultimate distinct part of `p`. -/
@[expose] def penultimateMult {n : ℕ} (p : n.Partition) (hp : 2 ≤ p.numDistinctParts) : ℕ :=
  multAt p ⟨p.numDistinctParts - 2, by omega⟩

theorem penultimateMult_def {n : ℕ} (p : n.Partition) (hp : 2 ≤ p.numDistinctParts) :
    penultimateMult p hp = multAt p ⟨p.numDistinctParts - 2, by omega⟩ :=
  rfl

/-- Index `0` of `p.partAt` equals `p.largestPart`. -/
theorem partAt_zero_eq_largestPart {n : ℕ} (p : n.Partition) (hp : 0 < p.numDistinctParts) :
    partAt p ⟨0, hp⟩ = p.largestPart := by
  symm
  rw [largestPart_eq_iff (partAt_pos p ⟨0, hp⟩)]
  refine ⟨partAt_mem_parts p ⟨0, hp⟩, fun a ha ↦ ?_⟩
  obtain ⟨i, rfl⟩ := mem_parts_iff_exists_partAt.mp ha
  exact (strictAnti_partAt p).antitone (by change 0 ≤ i.1; omega)

/-- Index `0` of `p.multAt` equals `p.largestMult`. -/
theorem multAt_zero_eq_largestMult {n : ℕ} (p : n.Partition) (hp : 0 < p.numDistinctParts) :
    multAt p ⟨0, hp⟩ = largestMult p := by
  rw [multAt_def, partAt_zero_eq_largestPart p hp, largestMult_def]

/-- The final index of `p.partAt` equals `p.smallestPart`. -/
theorem partAt_last_eq_smallestPart {n : ℕ} (p : n.Partition) (hp : 0 < p.numDistinctParts) :
    partAt p ⟨p.numDistinctParts - 1, by omega⟩ = p.smallestPart := by
  symm
  rw [smallestPart_eq_iff (partAt_pos p ⟨p.numDistinctParts - 1, by omega⟩)]
  refine ⟨partAt_mem_parts p _, fun a ha ↦ ?_⟩
  obtain ⟨i, rfl⟩ := mem_parts_iff_exists_partAt.mp ha
  exact (strictAnti_partAt p).antitone (by change i.1 ≤ p.numDistinctParts - 1; omega)

/-- The final index of `p.multAt` equals `p.smallestMult`. -/
theorem multAt_last_eq_smallestMult {n : ℕ} (p : n.Partition) (hp : 0 < p.numDistinctParts) :
    multAt p ⟨p.numDistinctParts - 1, by omega⟩ = smallestMult p := by
  rw [multAt_def, partAt_last_eq_smallestPart p hp, smallestMult_def]

/-- `p.secondLargestPart hp` is positive. -/
theorem secondLargestPart_pos {n : ℕ} {p : n.Partition} (hp : 2 ≤ p.numDistinctParts) :
    0 < secondLargestPart p hp :=
  partAt_pos p ⟨1, hp⟩

/-- `p.secondLargestMult hp` is positive. -/
theorem secondLargestMult_pos {n : ℕ} {p : n.Partition} (hp : 2 ≤ p.numDistinctParts) :
    0 < secondLargestMult p hp :=
  multAt_pos p ⟨1, hp⟩

/-- `p.penultimatePart hp` is positive. -/
theorem penultimatePart_pos {n : ℕ} {p : n.Partition} (hp : 2 ≤ p.numDistinctParts) :
    0 < penultimatePart p hp :=
  partAt_pos p ⟨p.numDistinctParts - 2, by omega⟩

/-- `p.penultimateMult hp` is positive. -/
theorem penultimateMult_pos {n : ℕ} {p : n.Partition} (hp : 2 ≤ p.numDistinctParts) :
    0 < penultimateMult p hp :=
  multAt_pos p ⟨p.numDistinctParts - 2, by omega⟩

/-- The second largest part is strictly smaller than the largest part. -/
theorem secondLargestPart_lt_largestPart {n : ℕ} {p : n.Partition}
    (hp : 2 ≤ p.numDistinctParts) : secondLargestPart p hp < p.largestPart := by
  rw [← partAt_zero_eq_largestPart p (by omega), secondLargestPart_def]
  exact strictAnti_partAt p (by change (0 : ℕ) < 1; omega)

/-- The smallest part is strictly smaller than the penultimate part. -/
theorem smallestPart_lt_penultimatePart {n : ℕ} {p : n.Partition}
    (hp : 2 ≤ p.numDistinctParts) : p.smallestPart < penultimatePart p hp := by
  rw [← partAt_last_eq_smallestPart p (by omega), penultimatePart_def]
  exact strictAnti_partAt p (by change p.numDistinctParts - 2 < p.numDistinctParts - 1; omega)

/-- `2 ≤ p.numDistinctParts` if and only if `p.smallestPart < p.largestPart`. -/
theorem two_le_numDistinctParts_iff_smallestPart_lt_largestPart {n : ℕ} (p : n.Partition) :
    2 ≤ p.numDistinctParts ↔ p.smallestPart < p.largestPart := by
  refine ⟨fun hp ↦ ?_, fun hlt ↦ ?_⟩
  · rw [← partAt_last_eq_smallestPart p (by omega), ← partAt_zero_eq_largestPart p (by omega)]
    exact strictAnti_partAt p (by change 0 < p.numDistinctParts - 1; omega)
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp at hlt
    have hpos := numDistinctParts_pos hn p
    by_contra hp
    have h0 := partAt_zero_eq_largestPart p hpos
    have hl := partAt_last_eq_smallestPart p hpos
    have hidx : (⟨0, hpos⟩ : Fin p.numDistinctParts) = ⟨p.numDistinctParts - 1, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx, hl] at h0
    omega

/-- Any partition with at least two distinct parts partitions a positive integer `n`. -/
theorem pos_of_two_le_numDistinctParts {n : ℕ} {p : n.Partition} (hp : 2 ≤ p.numDistinctParts) :
    0 < n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have := numDistinctParts_zero p
    omega
  · exact hn

/-- In dimension `2`, `secondLargestPart` coincides with `smallestPart`. -/
theorem secondLargestPart_eq_smallestPart_of_numDistinctParts_eq_two {n : ℕ} {p : n.Partition}
    (h2 : p.numDistinctParts = 2) : secondLargestPart p h2.ge = p.smallestPart := by
  rw [secondLargestPart_def, ← partAt_last_eq_smallestPart p (by omega)]
  congr 1
  ext
  dsimp
  omega

/-- In dimension `2`, `secondLargestMult` coincides with `smallestMult`. -/
theorem secondLargestMult_eq_smallestMult_of_numDistinctParts_eq_two {n : ℕ} {p : n.Partition}
    (h2 : p.numDistinctParts = 2) : secondLargestMult p h2.ge = smallestMult p := by
  rw [secondLargestMult_def, ← multAt_last_eq_smallestMult p (by omega)]
  congr 1
  ext
  dsimp
  omega

/-- In dimension `2`, `penultimatePart` coincides with `largestPart`. -/
theorem penultimatePart_eq_largestPart_of_numDistinctParts_eq_two {n : ℕ} {p : n.Partition}
    (h2 : p.numDistinctParts = 2) : penultimatePart p h2.ge = p.largestPart := by
  rw [penultimatePart_def, ← partAt_zero_eq_largestPart p (by omega)]
  congr 1
  ext
  dsimp
  omega

/-- In dimension `2`, `penultimateMult` coincides with `largestMult`. -/
theorem penultimateMult_eq_largestMult_of_numDistinctParts_eq_two {n : ℕ} {p : n.Partition}
    (h2 : p.numDistinctParts = 2) : penultimateMult p h2.ge = largestMult p := by
  rw [penultimateMult_def, ← multAt_zero_eq_largestMult p (by omega)]
  congr 1
  ext
  dsimp
  omega

/-! ### Finite-Index Splitting Helpers and Generic Parts-Sum API -/

/-- Splits a `Fin m` sum (`m ≥ 2`) at indices `0`, `1`, and the remaining `m - 2` indices. -/
theorem sum_fin_split_zero_one {M : Type*} [AddCommMonoid M] {m : ℕ} (hm : 2 ≤ m)
    (f : Fin m → M) :
    ∑ i, f i =
      f ⟨0, by omega⟩ + f ⟨1, hm⟩ + ∑ j : Fin (m - 2), f ⟨j.1 + 2, by omega⟩ := by
  rw [← Fin.sum_congr' f (by omega : m - 2 + 1 + 1 = m), Fin.sum_univ_succ,
    Fin.sum_univ_succ, ← add_assoc]
  rfl

/-- Splits a `Fin m` sum (`m ≥ 2`) at index `0`, the middle `m - 2` indices, and `m - 1`. -/
theorem sum_fin_split_zero_last {M : Type*} [AddCommMonoid M] {m : ℕ} (hm : 2 ≤ m)
    (f : Fin m → M) :
    ∑ i, f i =
      f ⟨0, by omega⟩ + (∑ j : Fin (m - 2), f ⟨j.1 + 1, by omega⟩) + f ⟨m - 1, by omega⟩ := by
  rw [← Fin.sum_congr' f (by omega : m - 2 + 1 + 1 = m), Fin.sum_univ_castSucc,
    Fin.sum_univ_succ]
  congr 1
  congr 1
  ext
  simp
  omega

/-- Splits `p.parts` (`dim ≥ 2`) into its two largest parts and remaining tail. -/
theorem parts_split_zero_one {n : ℕ} {p : n.Partition} (hp : 2 ≤ p.numDistinctParts) :
    p.parts = Multiset.replicate (largestMult p) p.largestPart +
      Multiset.replicate (secondLargestMult p hp) (secondLargestPart p hp) +
      ∑ j : Fin (p.numDistinctParts - 2),
        Multiset.replicate (multAt p ⟨j.1 + 2, by omega⟩) (partAt p ⟨j.1 + 2, by omega⟩) := by
  rw [parts_eq_sum_partAt p, sum_fin_split_zero_one hp,
    partAt_zero_eq_largestPart p (by omega), multAt_zero_eq_largestMult p (by omega)]
  rfl

/-- Splits `p.parts` (`dim ≥ 2`) into its largest part, interior parts, and smallest part. -/
theorem parts_split_zero_last {n : ℕ} {p : n.Partition} (hp : 2 ≤ p.numDistinctParts) :
    p.parts = Multiset.replicate (largestMult p) p.largestPart +
      (∑ j : Fin (p.numDistinctParts - 2),
        Multiset.replicate (multAt p ⟨j.1 + 1, by omega⟩) (partAt p ⟨j.1 + 1, by omega⟩)) +
      Multiset.replicate (smallestMult p) p.smallestPart := by
  rw [parts_eq_sum_partAt p, sum_fin_split_zero_last hp,
    partAt_zero_eq_largestPart p (by omega), multAt_zero_eq_largestMult p (by omega),
    partAt_last_eq_smallestPart p (by omega), multAt_last_eq_smallestMult p (by omega)]

/-- Splits `p.parts` (`dim ≥ 3`) into its two largest parts, middle tail, and smallest part. -/
theorem parts_split_zero_one_last {n : ℕ} {p : n.Partition} (hp : 3 ≤ p.numDistinctParts) :
    p.parts = Multiset.replicate (largestMult p) p.largestPart +
      Multiset.replicate (secondLargestMult p (by omega)) (secondLargestPart p (by omega)) +
      (∑ j : Fin (p.numDistinctParts - 3),
        Multiset.replicate (multAt p ⟨j.1 + 2, by omega⟩) (partAt p ⟨j.1 + 2, by omega⟩)) +
      Multiset.replicate (smallestMult p) p.smallestPart := by
  have hs := parts_split_zero_last (by omega : 2 ≤ p.numDistinctParts) (p := p)
  rw [← Fin.sum_congr' (fun j : Fin (p.numDistinctParts - 2) ↦ _)
    (by omega : p.numDistinctParts - 3 + 1 = p.numDistinctParts - 2), Fin.sum_univ_succ] at hs
  rw [hs, ← add_assoc]
  rfl

/-- Any partition with at least two distinct parts sums to at least `3`. -/
theorem three_le_of_two_le_numDistinctParts {n : ℕ} {p : n.Partition}
    (hp : 2 ≤ p.numDistinctParts) : 3 ≤ n := by
  have hsum := congrArg Multiset.sum (parts_split_zero_one hp)
  have hn := pos_of_two_le_numDistinctParts hp
  have h1 : 2 ≤ largestMult p * p.largestPart := by
    have := largestMult_pos hn p
    have := secondLargestPart_pos hp
    have := secondLargestPart_lt_largestPart hp
    nlinarith
  have h2 : 1 ≤ secondLargestMult p hp * secondLargestPart p hp := by
    have := secondLargestMult_pos hp
    have := secondLargestPart_pos hp
    nlinarith
  rw [p.parts_sum, Multiset.sum_add, Multiset.sum_add, Multiset.sum_replicate,
    Multiset.sum_replicate, smul_eq_mul, smul_eq_mul] at hsum
  omega

/-- Deleting all copies of the largest part leaves sum `n - largestMult * largestPart`. -/
theorem sum_sub_replicate_largestMult {n : ℕ} (p : n.Partition) :
    (p.parts - Multiset.replicate (largestMult p) p.largestPart).sum +
      largestMult p * p.largestPart = n := by
  have h := congrArg Multiset.sum (tsub_add_cancel_of_le (replicate_largestMult_le_parts p))
  simpa [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, p.parts_sum] using h

section PartsSumHelpers
variable {m n : ℕ} {q : n.Partition} (pv mv : Fin m → ℕ)

/-- Recovers the multiplicity of `pv j` when `q.parts` is given as a replicate sum. -/
theorem count_parts_eq_of_parts_sum (hA : StrictAnti pv)
    (hq : q.parts = ∑ i, Multiset.replicate (mv i) (pv i)) (j : Fin m) :
    q.parts.count (pv j) = mv j := by
  rw [hq, Multiset.count_sum']
  simp_rw [Multiset.count_replicate]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    split_ifs with h
    · exact absurd (hA.injective h) hij
    · rfl
  · simp

/-- Recovers `q.distinctPartsList` when `q.parts` is given as a strictly decreasing replicate
sum. -/
theorem distinctPartsList_eq_of_parts_sum (hA : StrictAnti pv) (hmp : ∀ i, 0 < mv i)
    (hq : q.parts = ∑ i, Multiset.replicate (mv i) (pv i)) :
    distinctPartsList q = (List.finRange m).map pv := by
  have hl : ((List.finRange m).map pv).Pairwise (· > ·) := by
    rw [List.pairwise_map]
    exact List.Pairwise.imp (fun hij ↦ hA hij) (List.pairwise_lt_finRange m)
  have hmem : ∀ a, a ∈ (List.finRange m).map pv ↔ a ∈ q.parts := fun a ↦ by
    simp only [List.mem_map, List.mem_finRange, true_and, hq, Multiset.mem_sum,
      Finset.mem_univ, Multiset.mem_replicate, ne_eq]
    exact ⟨fun ⟨i, h⟩ ↦ ⟨i, (hmp i).ne', h.symm⟩, fun ⟨i, _, h⟩ ↦ ⟨i, h.symm⟩⟩
  rw [distinctPartsList_def,
    show q.parts.toFinset = ((List.finRange m).map pv).toFinset from by ext a; simp [hmem]]
  exact (List.toFinset_sort (· ≥ ·) (hl.imp ne_of_gt)).mpr (hl.imp le_of_lt)

/-- Recovers `q.numDistinctParts` from a strictly decreasing positive replicate sum. -/
theorem numDistinctParts_eq_of_parts_sum (hA : StrictAnti pv) (hmp : ∀ i, 0 < mv i)
    (hq : q.parts = ∑ i, Multiset.replicate (mv i) (pv i)) : q.numDistinctParts = m := by
  rw [← length_distinctPartsList, distinctPartsList_eq_of_parts_sum pv mv hA hmp hq,
    List.length_map, List.length_finRange]

/-- Recovers `q.partAt i` from a strictly decreasing positive replicate sum. -/
theorem partAt_eq_of_parts_sum (hA : StrictAnti pv) (hmp : ∀ i, 0 < mv i)
    (hq : q.parts = ∑ i, Multiset.replicate (mv i) (pv i)) (i : Fin q.numDistinctParts) :
    partAt q i = pv (Fin.cast (numDistinctParts_eq_of_parts_sum pv mv hA hmp hq) i) := by
  simp [partAt_def, distinctPartsList_eq_of_parts_sum pv mv hA hmp hq]
  rfl

/-- Recovers `q.multAt i` from a strictly decreasing positive replicate sum. -/
theorem multAt_eq_of_parts_sum (hA : StrictAnti pv) (hmp : ∀ i, 0 < mv i)
    (hq : q.parts = ∑ i, Multiset.replicate (mv i) (pv i)) (i : Fin q.numDistinctParts) :
    multAt q i = mv (Fin.cast (numDistinctParts_eq_of_parts_sum pv mv hA hmp hq) i) := by
  rw [multAt_def, partAt_eq_of_parts_sum pv mv hA hmp hq, count_parts_eq_of_parts_sum pv mv hA hq]

/-- Recovers `q.largestPart` from a strictly decreasing positive replicate sum. -/
theorem largestPart_eq_of_parts_sum (hm : 0 < m) (hA : StrictAnti pv) (hmp : ∀ i, 0 < mv i)
    (hq : q.parts = ∑ i, Multiset.replicate (mv i) (pv i)) :
    q.largestPart = pv ⟨0, hm⟩ := by
  rw [← partAt_zero_eq_largestPart q (numDistinctParts_eq_of_parts_sum pv mv hA hmp hq ▸ hm),
    partAt_eq_of_parts_sum pv mv hA hmp hq]
  rfl

/-- Recovers `q.largestMult` from a strictly decreasing positive replicate sum. -/
theorem largestMult_eq_of_parts_sum (hm : 0 < m) (hA : StrictAnti pv) (hmp : ∀ i, 0 < mv i)
    (hq : q.parts = ∑ i, Multiset.replicate (mv i) (pv i)) :
    largestMult q = mv ⟨0, hm⟩ := by
  rw [largestMult_def, largestPart_eq_of_parts_sum pv mv hm hA hmp hq,
    count_parts_eq_of_parts_sum pv mv hA hq]

/-- Recovers `q.smallestPart` from a strictly decreasing positive replicate sum. -/
theorem smallestPart_eq_of_parts_sum (hm : 0 < m) (hA : StrictAnti pv) (hmp : ∀ i, 0 < mv i)
    (hq : q.parts = ∑ i, Multiset.replicate (mv i) (pv i)) :
    q.smallestPart = pv ⟨m - 1, by omega⟩ := by
  rw [← partAt_last_eq_smallestPart q (numDistinctParts_eq_of_parts_sum pv mv hA hmp hq ▸ hm),
    partAt_eq_of_parts_sum pv mv hA hmp hq]
  congr 1
  ext
  simp [numDistinctParts_eq_of_parts_sum pv mv hA hmp hq]

/-- Recovers `q.smallestMult` from a strictly decreasing positive replicate sum. -/
theorem smallestMult_eq_of_parts_sum (hm : 0 < m) (hA : StrictAnti pv) (hmp : ∀ i, 0 < mv i)
    (hq : q.parts = ∑ i, Multiset.replicate (mv i) (pv i)) :
    smallestMult q = mv ⟨m - 1, by omega⟩ := by
  rw [smallestMult_def, smallestPart_eq_of_parts_sum pv mv hm hA hmp hq,
    count_parts_eq_of_parts_sum pv mv hA hq]

/-- Recovers `q.secondLargestPart` from a strictly decreasing positive replicate sum. -/
theorem secondLargestPart_eq_of_parts_sum (hm : 2 ≤ m) (hA : StrictAnti pv)
    (hmp : ∀ i, 0 < mv i) (hq : q.parts = ∑ i, Multiset.replicate (mv i) (pv i)) :
    secondLargestPart q (by rw [numDistinctParts_eq_of_parts_sum pv mv hA hmp hq]; exact hm) =
      pv ⟨1, hm⟩ := by
  rw [secondLargestPart_def, partAt_eq_of_parts_sum pv mv hA hmp hq]
  rfl

/-- Recovers `q.secondLargestMult` from a strictly decreasing positive replicate sum. -/
theorem secondLargestMult_eq_of_parts_sum (hm : 2 ≤ m) (hA : StrictAnti pv)
    (hmp : ∀ i, 0 < mv i) (hq : q.parts = ∑ i, Multiset.replicate (mv i) (pv i)) :
    secondLargestMult q (by rw [numDistinctParts_eq_of_parts_sum pv mv hA hmp hq]; exact hm) =
      mv ⟨1, hm⟩ := by
  rw [secondLargestMult_def, multAt_eq_of_parts_sum pv mv hA hmp hq]
  rfl

/-- Recovers `q.penultimatePart` from a strictly decreasing positive replicate sum. -/
theorem penultimatePart_eq_of_parts_sum (hm : 2 ≤ m) (hA : StrictAnti pv)
    (hmp : ∀ i, 0 < mv i) (hq : q.parts = ∑ i, Multiset.replicate (mv i) (pv i)) :
    penultimatePart q (by rw [numDistinctParts_eq_of_parts_sum pv mv hA hmp hq]; exact hm) =
      pv ⟨m - 2, by omega⟩ := by
  rw [penultimatePart_def, partAt_eq_of_parts_sum pv mv hA hmp hq]
  congr 1
  ext
  simp [numDistinctParts_eq_of_parts_sum pv mv hA hmp hq]

/-- Recovers `q.penultimateMult` from a strictly decreasing positive replicate sum. -/
theorem penultimateMult_eq_of_parts_sum (hm : 2 ≤ m) (hA : StrictAnti pv)
    (hmp : ∀ i, 0 < mv i) (hq : q.parts = ∑ i, Multiset.replicate (mv i) (pv i)) :
    penultimateMult q (by rw [numDistinctParts_eq_of_parts_sum pv mv hA hmp hq]; exact hm) =
      mv ⟨m - 2, by omega⟩ := by
  rw [penultimateMult_def, multAt_eq_of_parts_sum pv mv hA hmp hq]
  congr 1
  ext
  simp [numDistinctParts_eq_of_parts_sum pv mv hA hmp hq]

end PartsSumHelpers

/-! ### Part-Multiplicity Constructor and Bundled Equivalence -/

/-- Construct a partition of `n` from strictly decreasing positive parts and positive
multiplicities whose dot product is `n`. -/
@[expose] def ofPartMult {m n : ℕ} (partsVec multsVec : Fin m → ℕ)
    (_hAnti : StrictAnti partsVec) (hPartsPos : ∀ i, 0 < partsVec i)
    (_hMultsPos : ∀ i, 0 < multsVec i) (hSum : ∑ i, multsVec i * partsVec i = n) :
    n.Partition where
  parts := ∑ i : Fin m, Multiset.replicate (multsVec i) (partsVec i)
  parts_pos ha := by
    obtain ⟨i, _, hi⟩ := Multiset.mem_sum.mp ha
    exact (Multiset.mem_replicate.mp hi).2 ▸ hPartsPos i
  parts_sum := by simpa [Multiset.sum_sum, Multiset.sum_replicate, smul_eq_mul] using hSum

@[simp]
theorem parts_ofPartMult {m n : ℕ} (pv mv : Fin m → ℕ) (hA : StrictAnti pv)
    (hpp : ∀ i, 0 < pv i) (hmp : ∀ i, 0 < mv i) (hS : ∑ i, mv i * pv i = n) :
    (ofPartMult pv mv hA hpp hmp hS).parts = ∑ i, Multiset.replicate (mv i) (pv i) :=
  rfl

@[simp]
theorem numDistinctParts_ofPartMult {m n : ℕ} (pv mv : Fin m → ℕ) (hA : StrictAnti pv)
    (hpp : ∀ i, 0 < pv i) (hmp : ∀ i, 0 < mv i) (hS : ∑ i, mv i * pv i = n) :
    (ofPartMult pv mv hA hpp hmp hS).numDistinctParts = m :=
  numDistinctParts_eq_of_parts_sum pv mv hA hmp rfl

/-- Equivalence between `n.Partition` and pairs of strictly decreasing positive part vectors and
positive multiplicity vectors whose dot product is `n`. -/
@[expose] def partMultEquiv (n : ℕ) :
    n.Partition ≃ Σ m : ℕ, { pm : (Fin m → ℕ) × (Fin m → ℕ) //
      StrictAnti pm.1 ∧ (∀ i, 0 < pm.1 i) ∧ (∀ i, 0 < pm.2 i) ∧ ∑ i, pm.2 i * pm.1 i = n } where
  toFun p := ⟨p.numDistinctParts, ⟨(partAt p, multAt p), strictAnti_partAt p, partAt_pos p,
    multAt_pos p, sum_multAt_mul_partAt p⟩⟩
  invFun x := ofPartMult x.2.1.1 x.2.1.2 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2
  left_inv p := Nat.Partition.ext (parts_eq_sum_partAt p).symm
  right_inv x := by
    rcases x with ⟨m, ⟨⟨pv, mv⟩, hA, hpp, hmp, hS⟩⟩
    suffices h : ∀ {m₁ : ℕ} {pv₁ mv₁ : Fin m₁ → ℕ}
        {h₁ : StrictAnti pv₁ ∧ (∀ i, 0 < pv₁ i) ∧ (∀ i, 0 < mv₁ i) ∧
          ∑ i, mv₁ i * pv₁ i = n}
        (he : m₁ = m),
        (∀ i, pv₁ i = pv (Fin.cast he i)) → (∀ i, mv₁ i = mv (Fin.cast he i)) →
        (⟨m₁, ⟨(pv₁, mv₁), h₁⟩⟩ : Σ k : ℕ, { pm : (Fin k → ℕ) × (Fin k → ℕ) //
          StrictAnti pm.1 ∧ (∀ i, 0 < pm.1 i) ∧ (∀ i, 0 < pm.2 i) ∧
            ∑ i, pm.2 i * pm.1 i = n }) =
          ⟨m, ⟨(pv, mv), hA, hpp, hmp, hS⟩⟩ from
      h (numDistinctParts_ofPartMult pv mv hA hpp hmp hS)
        (partAt_eq_of_parts_sum pv mv hA hmp rfl) (multAt_eq_of_parts_sum pv mv hA hmp rfl)
    intro _ _ _ _ he hp hv
    subst he
    congr 1
    ext1
    exact Prod.ext (funext hp) (funext hv)

@[simp]
theorem partMultEquiv_apply (n : ℕ) (p : n.Partition) :
    partMultEquiv n p = ⟨p.numDistinctParts, ⟨(partAt p, multAt p), strictAnti_partAt p,
      partAt_pos p, multAt_pos p, sum_multAt_mul_partAt p⟩⟩ :=
  rfl

@[simp]
theorem partMultEquiv_symm_apply (n : ℕ) (x : Σ m : ℕ,
    { pm : (Fin m → ℕ) × (Fin m → ℕ) // StrictAnti pm.1 ∧ (∀ i, 0 < pm.1 i) ∧
      (∀ i, 0 < pm.2 i) ∧ ∑ i, pm.2 i * pm.1 i = n }) :
    (partMultEquiv n).symm x =
      ofPartMult x.2.1.1 x.2.1.2 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 :=
  rfl

/-! ### Distinct/Odd Characterizations, Euler's Theorem, and Real Cone Bridge -/

/-- A partition has distinct parts if and only if all of its multiplicities equal `1`. -/
theorem mem_distincts_iff_forall_multAt_eq_one {n : ℕ} {p : n.Partition} :
    p ∈ distincts n ↔ ∀ i : Fin p.numDistinctParts, multAt p i = 1 := by
  rw [distincts, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, Multiset.nodup_iff_count_le_one]
  constructor
  · intro h i
    have hle : multAt p i ≤ 1 := h (partAt p i)
    have hpos : 0 < multAt p i := multAt_pos p i
    omega
  · intro h a
    by_cases ha : a ∈ p.parts
    · obtain ⟨i, rfl⟩ := mem_parts_iff_exists_partAt.mp ha
      exact (h i).le
    · simp [Multiset.count_eq_zero.mpr ha]

/-- A partition has odd parts if and only if every distinct part `p.partAt i` is odd. -/
theorem mem_odds_iff_forall_odd_partAt {n : ℕ} {p : n.Partition} :
    p ∈ odds n ↔ ∀ i : Fin p.numDistinctParts, Odd (partAt p i) := by
  rw [odds, restricted, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, Nat.not_even_iff_odd]
  constructor
  · intro h i
    exact h (partAt p i) (partAt_mem_parts p i)
  · intro h a ha
    obtain ⟨i, rfl⟩ := mem_parts_iff_exists_partAt.mp ha
    exact h i

/-- Euler's partition theorem: every integer `n` has as many partitions into odd parts as into
distinct parts. -/
theorem euler_partition_identity (n : ℕ) : (odds n).card = (distincts n).card :=
  card_odds_eq_card_distincts n

/-- The real vector of strictly decreasing positive distinct parts of `p`. -/
@[expose] def partAtReal {n : ℕ} (p : n.Partition) : Fin p.numDistinctParts → ℝ :=
  fun i ↦ (partAt p i : ℝ)

theorem partAtReal_def {n : ℕ} (p : n.Partition) :
    partAtReal p = fun i ↦ (partAt p i : ℝ) :=
  rfl

@[simp, grind =]
theorem partAtReal_apply {n : ℕ} (p : n.Partition) (i : Fin p.numDistinctParts) :
    partAtReal p i = (partAt p i : ℝ) :=
  rfl

/-- The real vector of distinct parts of any partition `p` lies in `SlowTriangle.cone`. -/
theorem partAtReal_mem_cone {n : ℕ} (p : n.Partition) :
    partAtReal p ∈ SlowTriangle.cone p.numDistinctParts := by
  rw [SlowTriangle.mem_cone]
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · exact Nat.cast_lt.mpr (strictAnti_partAt p hij)
  · exact Nat.cast_pos.mpr (partAt_pos p i)

/-! ### Concrete Partition Counts -/

private theorem sum_pentagonal_le_eleven {m : ℕ} (hm1 : 1 ≤ m) (hm11 : m ≤ 11) :
    (Fintype.card m.Partition : ℤ) =
      (if 1 ≤ m then (Fintype.card (m - 1).Partition : ℤ) else 0) +
      (if 2 ≤ m then (Fintype.card (m - 2).Partition : ℤ) else 0) -
      (if 5 ≤ m then (Fintype.card (m - 5).Partition : ℤ) else 0) -
      (if 7 ≤ m then (Fintype.card (m - 7).Partition : ℤ) else 0) := by
  have hrec := card_partition_eq_sum_pentagonal hm1
  have hp : pentagonal 1 = 1 ∧ pentagonal (-1) = 2 ∧ pentagonal 2 = 5 ∧ pentagonal (-2) = 7 :=
    ⟨by have := two_mul_natCast_pentagonal 1; omega,
     by have := two_mul_natCast_pentagonal (-1); omega,
     by have := two_mul_natCast_pentagonal 2; omega,
     by have := two_mul_natCast_pentagonal (-2); omega⟩
  have hset : (Finset.Icc (-(m : ℤ)) m).filter (fun k ↦ k ≠ 0 ∧ pentagonal k ≤ m) =
      ({-2, -1, 1, 2} : Finset ℤ).filter (fun k ↦ pentagonal k ≤ m) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨_, _, hle⟩ ↦ ⟨?_, hle⟩, fun ⟨hk, hle⟩ ↦ ?_⟩
    · have := two_mul_natCast_pentagonal k
      have : -2 ≤ k ∧ k ≤ 2 := by constructor <;> by_contra! h <;> nlinarith
      omega
    · rcases hk with rfl | rfl | rfl | rfl <;> exact ⟨⟨by omega, by omega⟩, by omega, hle⟩
  rw [hset, Finset.sum_filter, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton, hp.2.2.2, hp.2.1, hp.1, hp.2.2.1] at hrec
  rw [show (Int.negOnePow (-2 - 1) : ℤ) = -1 by decide,
    show (Int.negOnePow (-1 - 1) : ℤ) = 1 by decide,
    show (Int.negOnePow (1 - 1) : ℤ) = 1 by decide,
    show (Int.negOnePow (2 - 1) : ℤ) = -1 by decide] at hrec
  simp only [one_mul, neg_one_mul] at hrec
  rw [hrec]
  split_ifs <;> omega

private def smallPartVal : ℕ → ℕ
  | 0 => 1 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 5 | 5 => 7
  | 6 => 11 | 7 => 15 | 8 => 22 | 9 => 30 | 10 => 42 | 11 => 56 | _ => 0

private theorem card_partition_lt_twelve (m : ℕ) (hm : m ≤ 11) :
    Fintype.card m.Partition = smallPartVal m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | _ | m
    · exact Fintype.card_unique
    · change Fintype.card (Nat.Partition 1) = 1
      exact Fintype.card_unique
    · rw [show m + 1 + 1 = m + 2 from rfl] at hm ⊢
      have hrec := sum_pentagonal_le_eleven (m := m + 2) (by omega) hm
      rw [ite_eq_left (by omega : 1 ≤ m + 2), ite_eq_left (by omega : 2 ≤ m + 2),
        show m + 2 - 1 = m + 1 from rfl, show m + 2 - 2 = m from rfl,
        ih (m + 1) (by omega) (by omega), ih m (by omega) (by omega)] at hrec
      have hif5 : (if 5 ≤ m + 2 then (Fintype.card (m + 2 - 5).Partition : ℤ) else 0) =
          if 5 ≤ m + 2 then (smallPartVal (m + 2 - 5) : ℤ) else 0 := by
        split_ifs
        · rw [ih _ (by omega) (by omega)]
        · rfl
      have hif7 : (if 7 ≤ m + 2 then (Fintype.card (m + 2 - 7).Partition : ℤ) else 0) =
          if 7 ≤ m + 2 then (smallPartVal (m + 2 - 7) : ℤ) else 0 := by
        split_ifs
        · rw [ih _ (by omega) (by omega)]
        · rfl
      rw [hif5, hif7] at hrec
      rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨
          m = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [Nat.reduceAdd, Nat.reduceSub, smallPartVal] at hrec ⊢ <;> omega

/-- The partition number $p(4) = 5$. -/
theorem card_partition_four : Fintype.card (Nat.Partition 4) = 5 :=
  card_partition_lt_twelve 4 (by omega)

/-- The partition number $p(7) = 15$. -/
theorem card_partition_seven : Fintype.card (Nat.Partition 7) = 15 :=
  card_partition_lt_twelve 7 (by omega)

/-- The partition number $p(11) = 56$. -/
theorem card_partition_eleven : Fintype.card (Nat.Partition 11) = 56 :=
  card_partition_lt_twelve 11 (by omega)

/-- There are `5` partitions of `7` into distinct parts. -/
theorem card_distincts_seven : (distincts 7).card = 5 := by
  have hset : distincts 7 = ({ofSums 7 {7} (by simp), ofSums 7 {6, 1} (by simp),
      ofSums 7 {5, 2} (by simp), ofSums 7 {4, 3} (by simp),
      ofSums 7 {4, 2, 1} (by simp)} : Finset (7 : ℕ).Partition) := by
    ext p
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hp
      have hsort : distinctPartsList p = p.parts.sort (· ≥ ·) := by
        rw [distincts, Finset.mem_filter] at hp
        rw [distinctPartsList_def]
        change p.parts.toFinset.1.sort (· ≥ ·) = p.parts.sort (· ≥ ·)
        rw [Multiset.toFinset_val, hp.2.dedup]
      have hp_parts : p.parts = ↑(distinctPartsList p) := by rw [hsort, Multiset.sort_eq]
      have hs := pairwise_gt_distinctPartsList p
      have hsum : (distinctPartsList p).sum = 7 := by rw [hsort, sum_sort_parts]
      have hpos : ∀ x ∈ distinctPartsList p, 0 < x := fun _ h ↦
        p.parts_pos (mem_distinctPartsList.mp h)
      have hcases : distinctPartsList p = [7] ∨ distinctPartsList p = [6, 1] ∨
          distinctPartsList p = [5, 2] ∨ distinctPartsList p = [4, 3] ∨
          distinctPartsList p = [4, 2, 1] := by
        generalize distinctPartsList p = w at hs hpos hsum ⊢
        rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, t⟩⟩⟩⟩
        · simp at hsum
        · simp at hsum
          simp [hsum]
        · simp at hs hpos hsum
          have : (a = 6 ∧ b = 1) ∨ (a = 5 ∧ b = 2) ∨ (a = 4 ∧ b = 3) := by omega
          rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
        · simp at hs hpos hsum
          obtain ⟨rfl, rfl, rfl⟩ : a = 4 ∧ b = 2 ∧ c = 1 := by omega
          simp
        · rcases t with _ | ⟨e, t'⟩ <;> simp at hs hpos hsum <;> omega
      rcases hcases with h | h | h | h | h
      · exact Or.inl (Nat.Partition.ext (by rw [hp_parts, h]; rfl))
      · exact Or.inr (Or.inl (Nat.Partition.ext (by rw [hp_parts, h]; rfl)))
      · exact Or.inr (Or.inr (Or.inl (Nat.Partition.ext (by rw [hp_parts, h]; rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (Nat.Partition.ext (by rw [hp_parts, h]; rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Nat.Partition.ext (by rw [hp_parts, h]; rfl)))))
    · rintro (rfl | rfl | rfl | rfl | rfl) <;>
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩
  rw [hset]
  decide

/-- There are `5` partitions of `7` into odd parts. -/
theorem card_odds_seven : (odds 7).card = 5 := by
  rw [card_odds_eq_card_distincts, card_distincts_seven]

end Papers.arxiv_2212_02369
