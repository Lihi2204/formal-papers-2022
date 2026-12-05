module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Fuchs, Alexandre Kirillov, "Jordan
   types of triangular matrices over a finite field", arXiv:2204.00066 (v1),
   https://arxiv.org/abs/2204.00066, DOI: https://doi.org/10.1007/s40598-022-00214-1. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.PartitionStats
public import PaperLib.RepresentationTheory.Symmetric.Branching

/-!
# Partition and Young Diagram Combinatorics for Triangular Jordan Types

This module formalizes the partition, Young-diagram, and Specht-dimension combinatorics used
in the study of strictly upper triangular matrices of fixed Jordan type over $\mathbb{F}_q$
(`main.tex`, `arXiv:2204.00066v1`, Section 2).

## Main declarations

- **Column and row lengths**: `Papers.arxiv_2204_00066.colLen`,
  `Papers.arxiv_2204_00066.rowLen`, `colLen_zero`, `rowLen_zero`, `colLen_eq_zero_of_le`,
  `rowLen_eq_zero_of_le`, `sum_colLen`, `sum_rowLen`, `colLen_conjugate`, `rowLen_conjugate`,
  `colLen_erasePartition`, `rowLen_erasePartition`, `colLen_eq_colLen_succ_add_count`,
  `rowLen_eq_rowLen_succ_add_count_conjugate`.
- **Ordered removable cells (`sortedCorners`)**: `Papers.arxiv_2204_00066.sortedCorners`,
  `mem_sortedCorners`, `sortedCorners_nodup`, `length_sortedCorners`,
  `sortedCorners_fst_strictMono`, `sortedCorners_snd_strictAnti`, `sortedCorners_nonempty`,
  `sortedCorners_conjugate`, `sortedCorners_head_snd`, `sortedCorners_getLast_fst`,
  `sortedCorners_getLast_snd_eq_zero_iff`, `colLen_succ_sortedCorners`,
  `count_eq_zero_between_sortedCorners`.
- **Corner-multiplicity reconstruction and conjugate sum identities**:
  `reconstructPartsFromCorners`, `reconstructConjugatePartsFromCorners`,
  `count_parts_sortedCorners_zero`, `count_parts_sortedCorners_succ`,
  `count_parts_eq_sortedCorners`, `count_conjugate_parts_eq_sortedCorners`,
  `parts_eq_reconstructPartsFromCorners`, `conjugate_parts_eq_reconstructConjugatePartsFromCorners`,
  `colLen_eq_sum_count`, `rowLen_eq_sum_count_conjugate`,
  `erratum_eq1_printed_twoOneOne`, `erratum_eq1_printed_fig1`, `erratum_eq1_dual_missing_one`.
- **Box removal, $n = 6$ examples, and Specht branching**:
  `count_erasePartition_self`, `count_erasePartition_pred`, `count_erasePartition_of_ne`,
  `partition_six_card_eq_eleven`, `partition_six_conjugates`,
  `Papers.arxiv_2204_00066.dimRep`, `dimRep_pos`, `dimRep_branching`.

## Source correspondence

Source file: `main.tex` (`arXiv:2204.00066v1`, ):

- Eq. `(1)` (repaired): `reconstructPartsFromCorners`, `reconstructConjugatePartsFromCorners`,
  `parts_eq_reconstructPartsFromCorners`,
  `conjugate_parts_eq_reconstructConjugatePartsFromCorners`.
- Eq. `(2)`: `colLen_eq_sum_count`, `rowLen_eq_sum_count_conjugate`.
- Line 291 ($n = 6$): `partition_six_card_eq_eleven`, `partition_six_conjugates`.
- Line 297 (corner erasure on part multiplicities): `count_erasePartition_self`,
  `count_erasePartition_pred`, `count_erasePartition_of_ne`.
- Eq. `(3)` (Specht branching): `dimRep`, `dimRep_pos`, `dimRep_branching`.

## Formalization Notes

One statement discrepancy in Section 2 of `main.tex` is
documented and witnessed here:

- **Eq. (1), line 293**: the part exponents in $\lambda$ are listed in reversed order
  $(i'_1)^{i_s-i_{s-1}} \cdots (i'_s)^{i_1}$ instead of $(i'_1)^{i_1}(i'_2)^{i_2-i_1}\cdots$,
  and the last exponent in $\lambda'$ is printed as $i'_s - 1$ instead of $i'_s$.
  Witnessed by `erratum_eq1_printed_twoOneOne`, `erratum_eq1_printed_fig1`, and
  `erratum_eq1_dual_missing_one`.
-/

@[expose] public section

namespace Papers.arxiv_2204_00066

open scoped BigOperators

/-! ### Section 1: Column Lengths, Row Lengths, and Corner-Erasure Identities -/

section ColRowLen

/-- The length of column `j` (`0`-based) of the Young diagram of `lam` ($\lambda'_{j+1}$). -/
def colLen {n : ℕ} (lam : n.Partition) (j : ℕ) : ℕ := (YoungDiagram.ofPartition lam).colLen j

/-- Definitional unfolding of `colLen`. -/
theorem colLen_def {n : ℕ} (lam : n.Partition) (j : ℕ) :
    colLen lam j = (YoungDiagram.ofPartition lam).colLen j := rfl

/-- The length of row `i` (`0`-based) of the Young diagram of `lam` ($\lambda_{i+1}$). -/
def rowLen {n : ℕ} (lam : n.Partition) (i : ℕ) : ℕ := (YoungDiagram.ofPartition lam).rowLen i

/-- Definitional unfolding of `rowLen`. -/
theorem rowLen_def {n : ℕ} (lam : n.Partition) (i : ℕ) :
    rowLen lam i = (YoungDiagram.ofPartition lam).rowLen i := rfl

@[simp, grind =] theorem colLen_zero {n : ℕ} (lam : n.Partition) :
    colLen lam 0 = lam.parts.card := by
  rw [colLen_def, YoungDiagram.colLen_zero_ofPartition]

@[simp, grind =] theorem rowLen_zero {n : ℕ} (lam : n.Partition) :
    rowLen lam 0 = lam.largestPart := by
  rw [rowLen_def, ← lam.largestPart_eq_rowLen_zero]

/-- Column lengths are antitone. -/
theorem colLen_anti {n : ℕ} (lam : n.Partition) {j₁ j₂ : ℕ} (h : j₁ ≤ j₂) :
    colLen lam j₂ ≤ colLen lam j₁ := (YoungDiagram.ofPartition lam).colLen_anti j₁ j₂ h

/-- Row lengths are antitone. -/
theorem rowLen_anti {n : ℕ} (lam : n.Partition) {i₁ i₂ : ℕ} (h : i₁ ≤ i₂) :
    rowLen lam i₂ ≤ rowLen lam i₁ := (YoungDiagram.ofPartition lam).rowLen_anti i₁ i₂ h

/-- Row-column duality for cell membership in the Young diagram of `lam`. -/
theorem lt_colLen_iff_lt_rowLen {n : ℕ} (lam : n.Partition) (i j : ℕ) :
    i < colLen lam j ↔ j < rowLen lam i := by
  rw [colLen_def, rowLen_def, ← YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_rowLen]

/-- Column `j` is nonempty iff `j < lam.largestPart`. -/
theorem colLen_pos_iff {n : ℕ} (lam : n.Partition) (j : ℕ) :
    0 < colLen lam j ↔ j < lam.largestPart := by rw [lt_colLen_iff_lt_rowLen, rowLen_zero]

/-- Row `i` is nonempty iff `i < lam.parts.card`. -/
theorem rowLen_pos_iff {n : ℕ} (lam : n.Partition) (i : ℕ) :
    0 < rowLen lam i ↔ i < lam.parts.card := by rw [← lt_colLen_iff_lt_rowLen, colLen_zero]

@[simp] theorem colLen_eq_zero_of_le {n : ℕ} (lam : n.Partition) {j : ℕ}
    (hj : lam.largestPart ≤ j) : colLen lam j = 0 := by
  by_contra h; have := (colLen_pos_iff lam j).mp (Nat.pos_of_ne_zero h); omega

@[simp] theorem rowLen_eq_zero_of_le {n : ℕ} (lam : n.Partition) {i : ℕ}
    (hi : lam.parts.card ≤ i) : rowLen lam i = 0 := by
  by_contra h; have := (rowLen_pos_iff lam i).mp (Nat.pos_of_ne_zero h); omega

/-- Every column length is bounded by `lam.parts.card`. -/
theorem colLen_le_card_parts {n : ℕ} (lam : n.Partition) (j : ℕ) :
    colLen lam j ≤ lam.parts.card := by simpa using colLen_anti lam (Nat.zero_le j)

/-- Every row length is bounded by `lam.largestPart`. -/
theorem rowLen_le_largestPart {n : ℕ} (lam : n.Partition) (i : ℕ) :
    rowLen lam i ≤ lam.largestPart := by simpa using rowLen_anti lam (Nat.zero_le i)

/-- Every column length of a partition of `n` is at most `n`. -/
theorem colLen_le_n {n : ℕ} (lam : n.Partition) (j : ℕ) : colLen lam j ≤ n :=
  (colLen_le_card_parts lam j).trans lam.card_parts_le

@[simp, grind =] theorem colLen_conjugate {n : ℕ} (lam : n.Partition) (j : ℕ) :
    colLen lam.conjugate j = rowLen lam j := by
  rw [colLen_def, rowLen_def, YoungDiagram.ofPartition_conjugate, YoungDiagram.colLen_transpose]

@[simp, grind =] theorem rowLen_conjugate {n : ℕ} (lam : n.Partition) (i : ℕ) :
    rowLen lam.conjugate i = colLen lam i := by
  rw [rowLen_def, colLen_def, YoungDiagram.ofPartition_conjugate, YoungDiagram.rowLen_transpose]

/-- The row lengths of `lam` sum to `n`. -/
theorem sum_rowLen {n : ℕ} (lam : n.Partition) :
    ∑ i ∈ Finset.range lam.parts.card, rowLen lam i = n := by
  have hcard := YoungDiagram.card_eq_sum_range_rowLen (YoungDiagram.ofPartition lam)
    (le_of_eq (YoungDiagram.colLen_zero_ofPartition lam))
  simpa [YoungDiagram.card_ofPartition, rowLen_def] using hcard.symm

@[simp]
theorem sum_colLen {n : ℕ} (lam : n.Partition) :
    ∑ j ∈ Finset.range lam.largestPart, colLen lam j = n := by
  have h := sum_rowLen lam.conjugate
  rw [Nat.Partition.card_conjugate_parts] at h
  simpa [rowLen_conjugate] using h

/-- Extending the column-length sum beyond `lam.largestPart` leaves the total `n` unchanged. -/
theorem sum_colLen_of_le {n : ℕ} (lam : n.Partition) {m : ℕ} (hm : lam.largestPart ≤ m) :
    ∑ j ∈ Finset.range m, colLen lam j = n := by
  rw [← Finset.sum_subset (Finset.range_subset_range.mpr hm) (fun j _ hj ↦ ?_), sum_colLen]
  rw [Finset.mem_range, not_lt] at hj; exact colLen_eq_zero_of_le lam hj

@[simp] theorem colLen_erasePartition {n : ℕ} {lam : (n + 1).Partition} {c : ℕ × ℕ}
    (hc : (YoungDiagram.ofPartition lam).IsCorner c) (j : ℕ) :
    colLen hc.erasePartition j = if c.2 = j then colLen lam j - 1 else colLen lam j := by
  rw [colLen_def, colLen_def, YoungDiagram.ofPartition_erasePartition, hc.colLen_erase]

@[simp] theorem rowLen_erasePartition {n : ℕ} {lam : (n + 1).Partition} {c : ℕ × ℕ}
    (hc : (YoungDiagram.ofPartition lam).IsCorner c) (i : ℕ) :
    rowLen hc.erasePartition i = if c.1 = i then rowLen lam i - 1 else rowLen lam i := by
  rw [rowLen_def, rowLen_def, YoungDiagram.ofPartition_erasePartition, hc.rowLen_erase]

/-- Fundamental column-difference identity: $\lambda'_{j+1} = \lambda'_{j+2} + \alpha_{j+1}$. -/
theorem colLen_eq_colLen_succ_add_count {n : ℕ} (lam : n.Partition) (j : ℕ) :
    colLen lam j = colLen lam (j + 1) + lam.parts.count (j + 1) := by
  rw [colLen_def, colLen_def, YoungDiagram.colLen_ofPartition, YoungDiagram.colLen_ofPartition]
  have hsplit : lam.parts.filter (j < ·) =
      lam.parts.filter (j + 1 < ·) + lam.parts.filter (· = j + 1) := by
    rw [Multiset.ext]; intro a; simp only [Multiset.count_add, Multiset.count_filter]
    split_ifs <;> omega
  rw [hsplit, Multiset.card_add, Multiset.filter_eq', Multiset.card_replicate]

/-- Dual row-difference identity: $\lambda_{i+1} = \lambda_{i+2} + \alpha'_{i+1}$. -/
theorem rowLen_eq_rowLen_succ_add_count_conjugate {n : ℕ} (lam : n.Partition) (i : ℕ) :
    rowLen lam i = rowLen lam (i + 1) + lam.conjugate.parts.count (i + 1) := by
  rw [← colLen_conjugate, ← colLen_conjugate, colLen_eq_colLen_succ_add_count]

/-- Characterization of removable cells in terms of `colLen`. -/
theorem isCorner_iff_colLen {n : ℕ} (lam : n.Partition) (c : ℕ × ℕ) :
    (YoungDiagram.ofPartition lam).IsCorner c ↔
      0 < colLen lam c.2 ∧ c.1 = colLen lam c.2 - 1 ∧ colLen lam (c.2 + 1) < colLen lam c.2 := by
  rw [YoungDiagram.isCorner_def, YoungDiagram.mem_iff_lt_colLen,
    YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_colLen]
  simp only [← colLen_def]; omega

/-- A positive integer `k` occurs as a part of `lam` iff some corner sits in column `k - 1`. -/
theorem mem_parts_iff_exists_isCorner {n : ℕ} (lam : n.Partition) (k : ℕ) :
    k ∈ lam.parts ↔
      ∃ c : ℕ × ℕ, (YoungDiagram.ofPartition lam).IsCorner c ∧ c.2 + 1 = k := by
  constructor
  · intro hk
    set j := k - 1; have hj : j + 1 = k := Nat.sub_add_cancel (lam.parts_pos hk)
    have hcnt : 0 < lam.parts.count (j + 1) := hj ▸ Multiset.count_pos.mpr hk
    have hdiff := colLen_eq_colLen_succ_add_count lam j
    refine ⟨(colLen lam j - 1, j), (isCorner_iff_colLen lam _).mpr ?_, hj⟩
    dsimp only; exact ⟨by omega, rfl, by omega⟩
  · rintro ⟨c, hc, rfl⟩
    have hdiff := colLen_eq_colLen_succ_add_count lam c.2
    have hlt := ((isCorner_iff_colLen lam c).mp hc).2.2
    exact Multiset.count_pos.mp (by omega)

end ColRowLen

/-! ### Section 2: Ordered Removable Cells (`sortedCorners`) -/

section SortedCorners

/-- The removable cells of `lam` ordered by strictly increasing `0`-based row index
(equivalently, strictly decreasing `0`-based column index). -/
def sortedCorners {n : ℕ} (lam : n.Partition) : List (ℕ × ℕ) :=
  ((YoungDiagram.ofPartition lam).corners.map toLex.toEmbedding).sort.map ofLex

/-- Definitional unfolding of `sortedCorners`. -/
theorem sortedCorners_def {n : ℕ} (lam : n.Partition) :
    sortedCorners lam =
      ((YoungDiagram.ofPartition lam).corners.map toLex.toEmbedding).sort.map ofLex := rfl

@[simp, grind =] theorem mem_sortedCorners {n : ℕ} {lam : n.Partition} {c : ℕ × ℕ} :
    c ∈ sortedCorners lam ↔ (YoungDiagram.ofPartition lam).IsCorner c := by simp [sortedCorners_def]

/-- `sortedCorners lam` has no duplicate cells. -/
theorem sortedCorners_nodup {n : ℕ} (lam : n.Partition) : (sortedCorners lam).Nodup := by
  rw [sortedCorners_def]; exact (Finset.sort_nodup _ _).map ofLex.injective

/-- The number of removable cells of `lam` equals `lam.numDistinctParts`. -/
theorem card_corners_eq_numDistinctParts {n : ℕ} (lam : n.Partition) :
    (YoungDiagram.ofPartition lam).corners.card = lam.numDistinctParts := by
  rw [Nat.Partition.numDistinctParts_def]; refine Finset.card_bij (fun c _ ↦ c.2 + 1) ?_ ?_ ?_
  · intro c hc; exact Multiset.mem_toFinset.mpr
      ((mem_parts_iff_exists_isCorner lam (c.2 + 1)).mpr ⟨c, YoungDiagram.mem_corners.mp hc, rfl⟩)
  · intro c₁ hc₁ c₂ hc₂ heq; have h2 : c₁.2 = c₂.2 := Nat.succ.inj heq
    have hc₁' := (isCorner_iff_colLen lam c₁).mp (YoungDiagram.mem_corners.mp hc₁)
    have hc₂' := (isCorner_iff_colLen lam c₂).mp (YoungDiagram.mem_corners.mp hc₂)
    exact Prod.ext (by rw [hc₁'.2.1, hc₂'.2.1, h2]) h2
  · intro k hk
    obtain ⟨c, hc, rfl⟩ := (mem_parts_iff_exists_isCorner lam k).mp (Multiset.mem_toFinset.mp hk)
    exact ⟨c, YoungDiagram.mem_corners.mpr hc, rfl⟩

@[simp, grind =] theorem length_sortedCorners {n : ℕ} (lam : n.Partition) :
    (sortedCorners lam).length = lam.numDistinctParts := by
  rw [sortedCorners_def, List.length_map, Finset.length_sort, Finset.card_map,
    card_corners_eq_numDistinctParts]

/-- Consecutive elements of `sortedCorners lam` have strictly increasing row indices. -/
theorem sortedCorners_pairwise_fst_lt {n : ℕ} (lam : n.Partition) :
    (sortedCorners lam).Pairwise (fun a b ↦ a.1 < b.1) := by
  rw [sortedCorners_def]
  have hlt :=
    (Finset.sortedLT_sort ((YoungDiagram.ofPartition lam).corners.map toLex.toEmbedding)).pairwise
  have hmap : ((YoungDiagram.ofPartition lam).corners.map toLex.toEmbedding).sort.Pairwise
      (fun a b ↦ (ofLex a).1 < (ofLex b).1) := by
    refine hlt.imp_of_mem fun {a b} ha hb hab ↦ ?_
    rw [Finset.mem_sort, Finset.mem_map] at ha hb
    obtain ⟨a', ha', rfl⟩ := ha; obtain ⟨b', hb', rfl⟩ := hb
    refine lt_of_le_of_ne (Prod.Lex.toLex_lt_toLex'.mp hab).1 fun h1 ↦ ?_
    have heq :=
      (YoungDiagram.mem_corners.mp ha').eq_of_fst_eq (YoungDiagram.mem_corners.mp hb') h1
    subst heq; exact hab.ne rfl
  simpa [List.pairwise_map] using hmap

/-- Consecutive elements of `sortedCorners lam` have strictly decreasing column indices. -/
theorem sortedCorners_pairwise_snd_gt {n : ℕ} (lam : n.Partition) :
    (sortedCorners lam).Pairwise (fun a b ↦ b.2 < a.2) := by
  refine (sortedCorners_pairwise_fst_lt lam).imp_of_mem fun {a b} ha hb hfst ↦ ?_
  have ha' := mem_sortedCorners.mp ha; have hb' := mem_sortedCorners.mp hb
  have hle : b.2 ≤ a.2 := by
    by_contra! hgt
    exact ha'.right_notMem ((YoungDiagram.ofPartition lam).up_left_mem hfst.le hgt hb'.mem)
  refine lt_of_le_of_ne hle fun h2 ↦ ?_
  have ha1 := ha'.colLen_eq_fst_add_one; have hb1 := hb'.colLen_eq_fst_add_one
  rw [h2] at hb1; omega

/-- The `0`-based row coordinate along `sortedCorners lam` is strictly increasing. -/
theorem sortedCorners_fst_strictMono {n : ℕ} (lam : n.Partition) {a b : ℕ}
    (_ : a < (sortedCorners lam).length) (_ : b < (sortedCorners lam).length) (hab : a < b) :
    (sortedCorners lam)[a].1 < (sortedCorners lam)[b].1 :=
  (sortedCorners_pairwise_fst_lt lam).rel_get_of_lt hab

/-- The `0`-based column coordinate along `sortedCorners lam` is strictly decreasing. -/
theorem sortedCorners_snd_strictAnti {n : ℕ} (lam : n.Partition) {a b : ℕ}
    (_ : a < (sortedCorners lam).length) (_ : b < (sortedCorners lam).length) (hab : a < b) :
    (sortedCorners lam)[b].2 < (sortedCorners lam)[a].2 :=
  (sortedCorners_pairwise_snd_gt lam).rel_get_of_lt hab

/-- Any partition of a positive integer has at least one removable cell. -/
theorem sortedCorners_nonempty {n : ℕ} (lam : n.Partition) (hn : 0 < n) :
    sortedCorners lam ≠ [] := by
  intro h; have hlen := length_sortedCorners lam; rw [h, List.length_nil] at hlen
  have := lam.numDistinctParts_pos hn; omega

/-- Any partition of a positive integer has positive `sortedCorners` length. -/
theorem length_sortedCorners_pos {n : ℕ} (lam : n.Partition) (hn : 0 < n) :
    0 < (sortedCorners lam).length := List.length_pos_of_ne_nil (sortedCorners_nonempty lam hn)

/-- If `sortedCorners lam` is nonempty, then `0 < n`. -/
theorem pos_of_length_sortedCorners_pos {n : ℕ} {lam : n.Partition}
    (h : 0 < (sortedCorners lam).length) : 0 < n := by
  by_contra! hn; obtain rfl : n = 0 := Nat.eq_zero_of_le_zero hn
  have hlen := length_sortedCorners lam; rw [Nat.Partition.numDistinctParts_zero] at hlen; omega

/-- Recognizing `sortedCorners lam` from a strictly row-increasing corner list of right length. -/
theorem eq_sortedCorners_of_pairwise_mem {n : ℕ} {lam : n.Partition} {l : List (ℕ × ℕ)}
    (hp : l.Pairwise (fun a b ↦ a.1 < b.1))
    (hmem : ∀ c ∈ l, (YoungDiagram.ofPartition lam).IsCorner c)
    (hlen : l.length = lam.numDistinctParts) : sortedCorners lam = l := by
  have hlex_sc : ((sortedCorners lam).map toLex).Pairwise (· < ·) := by
    rw [List.pairwise_map]
    exact (sortedCorners_pairwise_fst_lt lam).imp fun h ↦ Prod.Lex.toLex_lt_toLex.mpr (.inl h)
  have hlex_l : (l.map toLex).Pairwise (· < ·) := by
    rw [List.pairwise_map]; exact hp.imp fun h ↦ Prod.Lex.toLex_lt_toLex.mpr (.inl h)
  have hnodup_l : l.Nodup := hp.imp fun {a b} h heq ↦ by rw [heq] at h; exact lt_irrefl _ h
  have hfin_eq : l.toFinset = (YoungDiagram.ofPartition lam).corners :=
    Finset.eq_of_subset_of_card_le
      (fun c hc ↦ YoungDiagram.mem_corners.mpr (hmem c (List.mem_toFinset.mp hc)))
      (by rw [List.toFinset_card_of_nodup hnodup_l, hlen, card_corners_eq_numDistinctParts])
  have hperm : List.Perm ((sortedCorners lam).map toLex) (l.map toLex) :=
    List.Perm.map _ <| (List.perm_ext_iff_of_nodup (sortedCorners_nodup lam) hnodup_l).mpr fun c ↦
      by rw [mem_sortedCorners, ← YoungDiagram.mem_corners, ← hfin_eq, List.mem_toFinset]
  have : Std.Antisymm (fun x y : ℕ ×ₗ ℕ ↦ x < y) := ⟨fun _ _ h1 h2 ↦ absurd h1 h2.asymm⟩
  exact List.map_injective_iff.mpr toLex.injective (hperm.eq_of_pairwise' hlex_sc hlex_l)

/-- Conjugating `lam` reverses `sortedCorners` and swaps each corner's coordinates. -/
theorem sortedCorners_conjugate {n : ℕ} (lam : n.Partition) :
    sortedCorners lam.conjugate = ((sortedCorners lam).map Prod.swap).reverse := by
  refine eq_sortedCorners_of_pairwise_mem ?_ ?_ ?_
  · rw [List.pairwise_reverse, List.pairwise_map]; exact (sortedCorners_pairwise_snd_gt lam).imp id
  · intro c hc; rw [List.mem_reverse, List.mem_map] at hc; obtain ⟨c', hc', rfl⟩ := hc
    rw [YoungDiagram.ofPartition_conjugate, YoungDiagram.isCorner_transpose, Prod.swap_swap]
    exact mem_sortedCorners.mp hc'
  · rw [List.length_reverse, List.length_map, length_sortedCorners, lam.numDistinctParts_conjugate]

/-- The first removable cell of a nonempty partition sits in column `lam.largestPart - 1`. -/
theorem sortedCorners_getElem_zero_snd {n : ℕ} (lam : n.Partition) (hn : 0 < n) :
    ((sortedCorners lam)[0]'(length_sortedCorners_pos lam hn)).2 = lam.largestPart - 1 := by
  have hmem := mem_sortedCorners.mp (List.getElem_mem (length_sortedCorners_pos lam hn))
  have hlt : ((sortedCorners lam)[0]'(length_sortedCorners_pos lam hn)).2 <
      rowLen lam ((sortedCorners lam)[0]'(length_sortedCorners_pos lam hn)).1 := by
    rw [rowLen_def, ← YoungDiagram.mem_iff_lt_rowLen]; exact hmem.mem
  have hrow :=
    rowLen_le_largestPart lam ((sortedCorners lam)[0]'(length_sortedCorners_pos lam hn)).1
  obtain ⟨c0, hc0, _⟩ :=
    (mem_parts_iff_exists_isCorner lam lam.largestPart).mp (lam.largestPart_mem_parts hn)
  obtain ⟨r, hr, hr_eq⟩ := List.getElem_of_mem (mem_sortedCorners.mpr hc0)
  have hge : c0.2 ≤ ((sortedCorners lam)[0]'(length_sortedCorners_pos lam hn)).2 := by
    rcases Nat.eq_zero_or_pos r with rfl | hrpos
    · rw [hr_eq]
    · exact (hr_eq ▸ sortedCorners_snd_strictAnti lam (length_sortedCorners_pos lam hn)
        hr hrpos).le
  omega

/-- The first removable cell of a nonempty partition sits in column `lam.largestPart - 1`. -/
theorem sortedCorners_head_snd {n : ℕ} (lam : n.Partition) (hn : 0 < n) :
    (sortedCorners lam).head?.map Prod.snd = some (lam.largestPart - 1) := by
  rw [List.head?_eq_some_head (sortedCorners_nonempty lam hn), List.head_eq_getElem,
    Option.map_some, sortedCorners_getElem_zero_snd lam hn]

/-- The column immediately to the right of the first removable cell is empty. -/
theorem colLen_head_succ_eq_zero {n : ℕ} (lam : n.Partition) (hn : 0 < n) :
    colLen lam (((sortedCorners lam)[0]'(length_sortedCorners_pos lam hn)).2 + 1) = 0 := by
  rw [sortedCorners_getElem_zero_snd lam hn, Nat.sub_add_cancel (lam.largestPart_pos hn)]
  exact colLen_eq_zero_of_le lam le_rfl

/-- The last removable cell of a nonempty partition sits in row `lam.parts.card - 1`. -/
theorem sortedCorners_getLast_fst {n : ℕ} (lam : n.Partition) (hn : 0 < n) :
    (sortedCorners lam).getLast?.map Prod.fst = some (lam.parts.card - 1) := by
  have hhead := sortedCorners_head_snd lam.conjugate hn
  rw [sortedCorners_conjugate, List.head?_reverse, List.getLast?_map, Option.map_map,
    Nat.Partition.largestPart_conjugate] at hhead
  simpa [Function.comp_def] using hhead

/-- Characterization of `1 ∈ lam.parts` via `lam.smallestPart = 1`. -/
theorem smallestPart_eq_one_iff_one_mem_parts {n : ℕ} {lam : n.Partition} :
    lam.smallestPart = 1 ↔ 1 ∈ lam.parts := by
  rw [Nat.Partition.smallestPart_eq_iff Nat.one_pos]
  exact ⟨And.left, fun h ↦ ⟨h, fun a ha ↦ lam.parts_pos ha⟩⟩

/-- The last removable cell lies in column `0` (`i'_s = 1`) iff `lam.smallestPart = 1`. -/
theorem sortedCorners_getLast_snd_eq_zero_iff {n : ℕ} (lam : n.Partition) (hn : 0 < n) :
    ((sortedCorners lam).getLast (sortedCorners_nonempty lam hn)).2 = 0 ↔
      lam.smallestPart = 1 := by
  rw [smallestPart_eq_one_iff_one_mem_parts, mem_parts_iff_exists_isCorner]
  constructor
  · intro h
    exact ⟨_, mem_sortedCorners.mp (List.getLast_mem (sortedCorners_nonempty lam hn)), by rw [h]⟩
  · rintro ⟨c, hc, hc2⟩
    obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem (mem_sortedCorners.mpr hc)
    rw [List.getLast_eq_getElem]
    rcases eq_or_lt_of_le (show r ≤ (sortedCorners lam).length - 1 by omega) with rfl | hlt
    · omega
    · have := sortedCorners_snd_strictAnti lam hr
        (Nat.sub_lt (length_sortedCorners_pos lam hn) Nat.one_pos) hlt; omega

/-- A part size not equal to `c.2 + 1` for any corner `c` has multiplicity `0` in `lam`. -/
theorem count_eq_zero_of_notMem_corners {n : ℕ} (lam : n.Partition) {m : ℕ}
    (hm : ∀ c ∈ sortedCorners lam, c.2 + 1 ≠ m) : lam.parts.count m = 0 := by
  rw [Multiset.count_eq_zero]; intro hmem
  obtain ⟨c, hc, rfl⟩ := (mem_parts_iff_exists_isCorner lam m).mp hmem
  exact hm c (mem_sortedCorners.mpr hc) rfl

/-- No part sizes occur strictly between consecutive corner column values. -/
theorem count_eq_zero_between_sortedCorners {n : ℕ} (lam : n.Partition) {r m : ℕ}
    (hr : r + 1 < (sortedCorners lam).length)
    (hlo : (sortedCorners lam)[r + 1].2 + 1 < m) (hhi : m < (sortedCorners lam)[r].2 + 1) :
    lam.parts.count m = 0 := by
  refine count_eq_zero_of_notMem_corners lam fun c hc hcm ↦ ?_
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc
  rcases lt_trichotomy k r with hkr | rfl | hkr
  · have := sortedCorners_snd_strictAnti lam hk (Nat.lt_of_succ_lt hr) hkr; omega
  · omega
  · rcases eq_or_lt_of_le (show r + 1 ≤ k from hkr) with rfl | hkgt
    · omega
    · have := sortedCorners_snd_strictAnti lam hr hk hkgt; omega

/-- Adjacent corner plateau identity: $\lambda'_{i'_{r+1}+1} = \lambda'_{i'_r}$ in `0`-based
coordinates. -/
theorem colLen_succ_sortedCorners {n : ℕ} (lam : n.Partition) {r : ℕ}
    (hr : r + 1 < (sortedCorners lam).length) :
    colLen lam ((sortedCorners lam)[r + 1].2 + 1) = colLen lam (sortedCorners lam)[r].2 := by
  have hlt : (sortedCorners lam)[r + 1].2 + 1 ≤ (sortedCorners lam)[r].2 :=
    sortedCorners_snd_strictAnti lam (Nat.lt_of_succ_lt hr) hr (Nat.lt_succ_self r)
  set a := (sortedCorners lam)[r + 1].2 + 1
  have hstep : ∀ d, a + d ≤ (sortedCorners lam)[r].2 → colLen lam (a + d) = colLen lam a := by
    intro d; induction d with
    | zero => intro _; rfl
    | succ d ih =>
      intro hd; have hcol := colLen_eq_colLen_succ_add_count lam (a + d)
      have hcnt := count_eq_zero_between_sortedCorners lam hr (m := a + d + 1) (by omega) (by omega)
      rw [hcnt, add_zero] at hcol; rw [← add_assoc, ← ih (by omega), ← hcol]
  have := hstep ((sortedCorners lam)[r].2 - a) (by omega)
  rw [Nat.add_sub_cancel' hlt] at this; exact this.symm

end SortedCorners

/-! ### Section 3: Corner-Multiplicity Reconstruction (Eq. (1)) and Erratum 2 -/

section Eq1Reconstruction

/-- Multiplicity of the largest part size `(sortedCorners lam)[0].2 + 1` equals `c_0.1 + 1`. -/
theorem count_parts_sortedCorners_zero {n : ℕ} (lam : n.Partition)
    (h : 0 < (sortedCorners lam).length) :
    lam.parts.count ((sortedCorners lam)[0].2 + 1) = (sortedCorners lam)[0].1 + 1 := by
  have hn := pos_of_length_sortedCorners_pos h
  have hdiff := colLen_eq_colLen_succ_add_count lam (sortedCorners lam)[0].2
  have hzero := colLen_head_succ_eq_zero lam hn
  have hcol := (mem_sortedCorners.mp (List.getElem_mem h)).colLen_eq_fst_add_one
  rw [← colLen_def] at hcol; omega

/-- Multiplicity of `(sortedCorners lam)[r + 1].2 + 1` equals `c_{r+1}.1 - c_r.1`. -/
theorem count_parts_sortedCorners_succ {n : ℕ} (lam : n.Partition) {r : ℕ}
    (hr : r + 1 < (sortedCorners lam).length) :
    lam.parts.count ((sortedCorners lam)[r + 1].2 + 1) =
      (sortedCorners lam)[r + 1].1 - (sortedCorners lam)[r].1 := by
  have hdiff := colLen_eq_colLen_succ_add_count lam (sortedCorners lam)[r + 1].2
  have hplat := colLen_succ_sortedCorners lam hr
  have hcol1 :=
    (mem_sortedCorners.mp (List.getElem_mem (Nat.lt_of_succ_lt hr))).colLen_eq_fst_add_one
  have hcol2 := (mem_sortedCorners.mp (List.getElem_mem hr)).colLen_eq_fst_add_one
  rw [← colLen_def] at hcol1 hcol2; omega

/-- Unified formula for `lam.parts.count k` from `sortedCorners lam`. -/
theorem count_parts_eq_sortedCorners {n : ℕ} (lam : n.Partition) (k : ℕ) :
    lam.parts.count k =
      ∑ r : Fin (sortedCorners lam).length,
        if (sortedCorners lam)[r].2 + 1 = k then
          if _ : r.1 = 0 then (sortedCorners lam)[r].1 + 1
          else (sortedCorners lam)[r].1 - (sortedCorners lam)[r.1 - 1].1
        else 0 := by
  by_cases hex : ∃ r : Fin (sortedCorners lam).length, (sortedCorners lam)[r].2 + 1 = k
  · obtain ⟨r₀, hr₀⟩ := hex; rw [Finset.sum_eq_single r₀]
    · simp only [Fin.getElem_fin] at hr₀ ⊢; rw [ite_eq_left hr₀]
      rcases r₀ with ⟨_ | r', hr'⟩
      · simp only [↓reduceDIte]; exact hr₀ ▸ count_parts_sortedCorners_zero lam hr'
      · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel]
        exact hr₀ ▸ count_parts_sortedCorners_succ lam hr'
    · intro r _ hne; refine ite_eq_right_iff.mpr fun h ↦ absurd ?_ hne
      ext; rcases lt_trichotomy r.1 r₀.1 with hlt | heq | hlt
      · have := sortedCorners_snd_strictAnti lam r.2 r₀.2 hlt
        simp only [Fin.getElem_fin] at h hr₀; omega
      · exact heq
      · have := sortedCorners_snd_strictAnti lam r₀.2 r.2 hlt
        simp only [Fin.getElem_fin] at h hr₀; omega
    · intro habs; exact absurd (Finset.mem_univ r₀) habs
  · push Not at hex
    rw [Finset.sum_eq_zero fun r _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (hex r)]
    exact count_eq_zero_of_notMem_corners lam fun c hc ↦
      by obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hc; exact hex ⟨r, hr⟩

/-- Multiplicity of `(sortedCorners lam)[r].1 + 1` in `lam.conjugate` for `r + 1 < s`. -/
theorem count_conjugate_parts_sortedCorners_lt {n : ℕ} (lam : n.Partition) {r : ℕ}
    (hr : r + 1 < (sortedCorners lam).length) :
    lam.conjugate.parts.count ((sortedCorners lam)[r].1 + 1) =
      (sortedCorners lam)[r].2 - (sortedCorners lam)[r + 1].2 := by
  have hconj := sortedCorners_conjugate lam
  have hrs : (sortedCorners lam).length - 1 - (r + 1) + 1 <
      (sortedCorners lam.conjugate).length := by
    rw [hconj, List.length_reverse, List.length_map]; omega
  have hsucc := count_parts_sortedCorners_succ lam.conjugate hrs
  have hidx1 : (sortedCorners lam.conjugate)[(sortedCorners lam).length - 1 - (r + 1)] =
      ((sortedCorners lam)[r + 1]).swap := by
    simp only [hconj, List.getElem_reverse, List.length_map, List.getElem_map]; congr 2; omega
  have hidx2 : (sortedCorners lam.conjugate)[(sortedCorners lam).length - 1 - (r + 1) + 1] =
      ((sortedCorners lam)[r]).swap := by
    simp only [hconj, List.getElem_reverse, List.length_map, List.getElem_map]; congr 2; omega
  rw [hidx1, hidx2, Prod.snd_swap, Prod.fst_swap, Prod.fst_swap] at hsucc; exact hsucc

/-- Multiplicity of `(sortedCorners lam)[s - 1].1 + 1` in `lam.conjugate` equals `c_{s-1}.2 + 1`. -/
theorem count_conjugate_parts_sortedCorners_last {n : ℕ} (lam : n.Partition)
    (h : 0 < (sortedCorners lam).length) :
    lam.conjugate.parts.count ((sortedCorners lam)[(sortedCorners lam).length - 1].1 + 1) =
      (sortedCorners lam)[(sortedCorners lam).length - 1].2 + 1 := by
  have hconj := sortedCorners_conjugate lam
  have hpos : 0 < (sortedCorners lam.conjugate).length := by
    rw [hconj, List.length_reverse, List.length_map]; exact h
  have hzero := count_parts_sortedCorners_zero lam.conjugate hpos
  have hidx : (sortedCorners lam.conjugate)[0] =
      ((sortedCorners lam)[(sortedCorners lam).length - 1]).swap := by
    simp only [hconj, List.getElem_reverse, List.length_map, List.getElem_map]; congr 2
  rw [hidx, Prod.snd_swap, Prod.fst_swap] at hzero; exact hzero

/-- Unified formula for `lam.conjugate.parts.count k` from `sortedCorners lam`. -/
theorem count_conjugate_parts_eq_sortedCorners {n : ℕ} (lam : n.Partition) (k : ℕ) :
    lam.conjugate.parts.count k =
      ∑ r : Fin (sortedCorners lam).length,
        if (sortedCorners lam)[r].1 + 1 = k then
          if _ : r.1 + 1 < (sortedCorners lam).length then
            (sortedCorners lam)[r].2 - (sortedCorners lam)[r.1 + 1].2
          else (sortedCorners lam)[r].2 + 1
        else 0 := by
  by_cases hex : ∃ r : Fin (sortedCorners lam).length, (sortedCorners lam)[r].1 + 1 = k
  · obtain ⟨r₀, hr₀⟩ := hex; rw [Finset.sum_eq_single r₀]
    · simp only [Fin.getElem_fin] at hr₀ ⊢; rw [ite_eq_left hr₀]
      by_cases hr' : r₀.1 + 1 < (sortedCorners lam).length
      · rw [dite_eq_left hr']; exact hr₀ ▸ count_conjugate_parts_sortedCorners_lt lam hr'
      · rw [dite_eq_right hr']
        have hlast : r₀.1 = (sortedCorners lam).length - 1 := by omega
        have h0 := count_conjugate_parts_sortedCorners_last lam (r₀.isLt.trans_le' (Nat.zero_le _))
        simp only [← hlast] at h0; exact hr₀ ▸ h0
    · intro r _ hne; refine ite_eq_right_iff.mpr fun h ↦ absurd ?_ hne
      ext; rcases lt_trichotomy r.1 r₀.1 with hlt | heq | hlt
      · have := sortedCorners_fst_strictMono lam r.2 r₀.2 hlt
        simp only [Fin.getElem_fin] at h hr₀; omega
      · exact heq
      · have := sortedCorners_fst_strictMono lam r₀.2 r.2 hlt
        simp only [Fin.getElem_fin] at h hr₀; omega
    · intro habs; exact absurd (Finset.mem_univ r₀) habs
  · push Not at hex
    rw [Finset.sum_eq_zero fun r _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (hex r)]
    refine count_eq_zero_of_notMem_corners lam.conjugate fun c hc ↦ ?_
    rw [mem_sortedCorners, YoungDiagram.ofPartition_conjugate,
      YoungDiagram.isCorner_transpose] at hc
    obtain ⟨r, hr, hreq⟩ := List.getElem_of_mem (mem_sortedCorners.mpr hc)
    have heq : (sortedCorners lam)[r].1 + 1 = c.2 + 1 := by simpa using congrArg Prod.fst hreq
    exact heq ▸ hex ⟨r, hr⟩

/-- Repaired Eq. (1) multiset reconstruction of `lam.parts` from an ordered corner list `cs`:
$\prod_{r=1}^s (i'_r)^{i_r - i_{r-1}}$ (with $i_0 = 0$). -/
def reconstructPartsFromCorners (cs : List (ℕ × ℕ)) : Multiset ℕ :=
  ∑ r : Fin cs.length, Multiset.replicate
    (if _ : r.1 = 0 then cs[r].1 + 1 else cs[r].1 - cs[r.1 - 1].1) (cs[r].2 + 1)

/-- Definitional unfolding of `reconstructPartsFromCorners`. -/
theorem reconstructPartsFromCorners_def (cs : List (ℕ × ℕ)) :
    reconstructPartsFromCorners cs = ∑ r : Fin cs.length, Multiset.replicate
      (if _ : r.1 = 0 then cs[r].1 + 1 else cs[r].1 - cs[r.1 - 1].1) (cs[r].2 + 1) := rfl

@[simp] theorem reconstructPartsFromCorners_nil : reconstructPartsFromCorners [] = 0 := by
  simp [reconstructPartsFromCorners]

/-- Repaired Eq. (1) multiset reconstruction of `lam.conjugate.parts` from an ordered corner list
`cs`: $\prod_{r=1}^{s-1} (i_r)^{i'_r - i'_{r+1}} \cdot (i_s)^{i'_s}$. -/
def reconstructConjugatePartsFromCorners (cs : List (ℕ × ℕ)) : Multiset ℕ :=
  ∑ r : Fin cs.length, Multiset.replicate
    (if _ : r.1 + 1 < cs.length then cs[r].2 - cs[r.1 + 1].2 else cs[r].2 + 1) (cs[r].1 + 1)

/-- Definitional unfolding of `reconstructConjugatePartsFromCorners`. -/
theorem reconstructConjugatePartsFromCorners_def (cs : List (ℕ × ℕ)) :
    reconstructConjugatePartsFromCorners cs = ∑ r : Fin cs.length, Multiset.replicate
      (if _ : r.1 + 1 < cs.length then cs[r].2 - cs[r.1 + 1].2 else cs[r].2 + 1)
      (cs[r].1 + 1) := rfl

@[simp] theorem reconstructConjugatePartsFromCorners_nil :
    reconstructConjugatePartsFromCorners [] = 0 := by
  simp [reconstructConjugatePartsFromCorners]

/-- Repaired Eq. (1): `lam.parts` is reconstructed exactly from `sortedCorners lam`. -/
theorem parts_eq_reconstructPartsFromCorners {n : ℕ} (lam : n.Partition) :
    lam.parts = reconstructPartsFromCorners (sortedCorners lam) := by
  rw [Multiset.ext]; intro k
  rw [count_parts_eq_sortedCorners, reconstructPartsFromCorners, Multiset.count_sum']
  refine Finset.sum_congr rfl fun r _ ↦ ?_; rw [Multiset.count_replicate, eq_comm]

/-- Repaired Eq. (1) (dual): `lam.conjugate.parts` is reconstructed from `sortedCorners lam`. -/
theorem conjugate_parts_eq_reconstructConjugatePartsFromCorners {n : ℕ} (lam : n.Partition) :
    lam.conjugate.parts = reconstructConjugatePartsFromCorners (sortedCorners lam) := by
  rw [Multiset.ext]; intro k
  rw [count_conjugate_parts_eq_sortedCorners, reconstructConjugatePartsFromCorners,
    Multiset.count_sum']
  refine Finset.sum_congr rfl fun r _ ↦ ?_; rw [Multiset.count_replicate, eq_comm]

/-- Partition-level reconstruction from `sortedCorners lam` (repaired Eq. (1)). -/
theorem partition_eq_ofSums_reconstructPartsFromCorners {n : ℕ} (lam : n.Partition) :
    lam = Nat.Partition.ofSums n (reconstructPartsFromCorners (sortedCorners lam))
      (by rw [← parts_eq_reconstructPartsFromCorners lam, lam.parts_sum]) := by
  ext a; rw [Nat.Partition.ofSums_parts, Multiset.filter_eq_self.mpr ?_,
    ← parts_eq_reconstructPartsFromCorners lam]
  intro x hx; rw [← parts_eq_reconstructPartsFromCorners lam] at hx; exact (lam.parts_pos hx).ne'

/-- Dual partition-level reconstruction from `sortedCorners lam` (repaired Eq. (1)). -/
theorem conjugate_eq_ofSums_reconstructConjugatePartsFromCorners {n : ℕ} (lam : n.Partition) :
    lam.conjugate =
      Nat.Partition.ofSums n (reconstructConjugatePartsFromCorners (sortedCorners lam))
        (by rw [← conjugate_parts_eq_reconstructConjugatePartsFromCorners lam,
          lam.conjugate.parts_sum]) := by
  ext a; rw [Nat.Partition.ofSums_parts, Multiset.filter_eq_self.mpr ?_,
    ← conjugate_parts_eq_reconstructConjugatePartsFromCorners lam]
  intro x hx; rw [← conjugate_parts_eq_reconstructConjugatePartsFromCorners lam] at hx
  exact (lam.conjugate.parts_pos hx).ne'

private theorem isCorner_of_list {n : ℕ} {l : List ℕ} (hpos : ∀ x ∈ l, 0 < x)
    (hl : (↑l : Multiset ℕ).sum = n) (i j : ℕ)
    (hcheck : i + 1 = (l.filter (j < ·)).length ∧ (l.filter (j + 1 < ·)).length ≤ i) :
    (YoungDiagram.ofPartition (Nat.Partition.ofSums n ↑l hl)).IsCorner (i, j) := by
  have hparts : (Nat.Partition.ofSums n ↑l hl).parts = ↑l := by
    rw [Nat.Partition.ofSums_parts]
    exact Multiset.filter_eq_self.mpr (by simpa using fun x hx ↦ (hpos x hx).ne')
  have hcol : ∀ k, colLen (Nat.Partition.ofSums n ↑l hl) k = (l.filter (k < ·)).length := by
    intro k; rw [colLen_def, YoungDiagram.colLen_ofPartition, hparts]; simp
  rw [isCorner_iff_colLen, hcol, hcol]; dsimp only; omega

private theorem numDistinctParts_of_list {n : ℕ} {l : List ℕ} (hpos : ∀ x ∈ l, 0 < x)
    (hl : (↑l : Multiset ℕ).sum = n) :
    (Nat.Partition.ofSums n ↑l hl).numDistinctParts = l.toFinset.card := by
  have hparts : (Nat.Partition.ofSums n ↑l hl).parts = ↑l := by
    rw [Nat.Partition.ofSums_parts]
    exact Multiset.filter_eq_self.mpr (by simpa using fun x hx ↦ (hpos x hx).ne')
  rw [Nat.Partition.numDistinctParts_def, hparts]; rfl

/-- **Erratum 2a**: On $\lambda = (2, 1, 1) \vdash 4$, printed Eq. (1) yields $\{2, 2, 1\}$
(sum $5 \ne 4$) instead of $\{2, 1, 1\}$. -/
theorem erratum_eq1_printed_twoOneOne :
    let lam : (4 : ℕ).Partition := Nat.Partition.ofSums 4 (↑[2, 1, 1]) (by decide)
    let printed (cs : List (ℕ × ℕ)) : Multiset ℕ :=
      ∑ r : Fin cs.length, Multiset.replicate
        (if _ : r.1 + 1 = cs.length then cs[0].1 + 1
         else cs[cs.length - 1 - r.1].1 - cs[cs.length - 2 - r.1].1)
        (cs[r].2 + 1)
    sortedCorners lam = [(0, 1), (2, 0)] ∧
      printed (sortedCorners lam) = (↑[2, 2, 1] : Multiset ℕ) ∧
      (printed (sortedCorners lam)).sum = 5 ∧ printed (sortedCorners lam) ≠ lam.parts ∧
      reconstructPartsFromCorners (sortedCorners lam) = lam.parts := by
  intro lam printed
  have hsc : sortedCorners lam = [(0, 1), (2, 0)] := by
    refine eq_sortedCorners_of_pairwise_mem (by decide) (fun c hc ↦ ?_)
      (by rw [numDistinctParts_of_list (by decide) _]; decide)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> exact isCorner_of_list (by decide) _ _ _ (by decide)
  refine ⟨hsc, ?_, ?_, ?_, (parts_eq_reconstructPartsFromCorners lam).symm⟩ <;> rw [hsc] <;> decide

/-- **Erratum 2b**: On Figure 1's partition $\lambda = (5,5,3,3,3,2,2,1,1) \vdash 25$, printed
Eq. (1) has sum $24 \ne 25$, whereas `reconstructPartsFromCorners` recovers `lam.parts`. -/
theorem erratum_eq1_printed_fig1 :
    let lam : (25 : ℕ).Partition :=
      Nat.Partition.ofSums 25 (↑[5, 5, 3, 3, 3, 2, 2, 1, 1]) (by decide)
    let printed (cs : List (ℕ × ℕ)) : Multiset ℕ :=
      ∑ r : Fin cs.length, Multiset.replicate
        (if _ : r.1 + 1 = cs.length then cs[0].1 + 1
         else cs[cs.length - 1 - r.1].1 - cs[cs.length - 2 - r.1].1)
        (cs[r].2 + 1)
    sortedCorners lam = [(1, 4), (4, 2), (6, 1), (8, 0)] ∧
      (printed (sortedCorners lam)).sum = 24 ∧ printed (sortedCorners lam) ≠ lam.parts ∧
      reconstructPartsFromCorners (sortedCorners lam) = lam.parts := by
  intro lam printed
  have hsc : sortedCorners lam = [(1, 4), (4, 2), (6, 1), (8, 0)] := by
    refine eq_sortedCorners_of_pairwise_mem (by decide) (fun c hc ↦ ?_)
      (by rw [numDistinctParts_of_list (by decide) _]; decide)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;> exact isCorner_of_list (by decide) _ _ _ (by decide)
  refine ⟨hsc, ?_, ?_, (parts_eq_reconstructPartsFromCorners lam).symm⟩ <;> rw [hsc] <;> decide

/-- **Erratum 2c**: The printed dual Eq. (1) exponent $i'_s - 1$ drops the last part $i_s$ on
both $(1) \vdash 1$ (sum $0 \ne 1$) and $(2, 1, 1) \vdash 4$ (sum $1 \ne 4$). -/
theorem erratum_eq1_dual_missing_one :
    let lam1 : (1 : ℕ).Partition := Nat.Partition.indiscrete 1
    let lam4 : (4 : ℕ).Partition := Nat.Partition.ofSums 4 (↑[2, 1, 1]) (by decide)
    let printedDual (cs : List (ℕ × ℕ)) : Multiset ℕ :=
      ∑ r : Fin cs.length, Multiset.replicate
        (if _ : r.1 + 1 < cs.length then cs[r].2 - cs[r.1 + 1].2 else cs[r].2)
        (cs[r].1 + 1)
    printedDual (sortedCorners lam1) = 0 ∧ (printedDual (sortedCorners lam4)).sum = 1 ∧
      reconstructConjugatePartsFromCorners (sortedCorners lam1) = lam1.conjugate.parts ∧
      reconstructConjugatePartsFromCorners (sortedCorners lam4) = lam4.conjugate.parts := by
  intro lam1 lam4 printedDual
  have h1eq : lam1 = Nat.Partition.ofSums 1 (↑[1]) (by decide) := Subsingleton.elim _ _
  have hsc1 : sortedCorners lam1 = [(0, 0)] := by
    rw [h1eq]; refine eq_sortedCorners_of_pairwise_mem (by decide) ?_
      (by rw [numDistinctParts_of_list (by decide) _]; decide)
    intro c hc; simp only [List.mem_singleton] at hc; subst hc
    exact isCorner_of_list (by decide) _ 0 0 (by decide)
  have hsc4 : sortedCorners lam4 = [(0, 1), (2, 0)] := erratum_eq1_printed_twoOneOne.1
  refine ⟨?_, ?_, (conjugate_parts_eq_reconstructConjugatePartsFromCorners lam1).symm,
    (conjugate_parts_eq_reconstructConjugatePartsFromCorners lam4).symm⟩
  · rw [hsc1]; decide
  · rw [hsc4]; decide

end Eq1Reconstruction

/-! ### Section 4: Eq. (2), Box Removal, $n = 6$ Examples, and Specht Branching (Eq. (3)) -/

section Eq2AndBranching

private theorem card_filter_gt_eq_sum_count {m : Multiset ℕ} {j M : ℕ}
    (hm : ∀ a ∈ m, a ≤ M) :
    (m.filter (j < ·)).card = ∑ k ∈ Finset.Icc (j + 1) M, m.count k := by
  induction m using Multiset.induction_on with
  | empty => simp
  | @cons a m ih =>
    have hm' : ∀ x ∈ m, x ≤ M := fun x hx ↦ hm x (Multiset.mem_cons_of_mem hx)
    by_cases hja : j < a
    · have hain : a ∈ Finset.Icc (j + 1) M :=
        Finset.mem_Icc.mpr ⟨hja, hm a (Multiset.mem_cons_self a m)⟩
      rw [Multiset.filter_cons_of_pos _ hja, Multiset.card_cons, ih hm']
      simp_rw [Multiset.count_cons, Finset.sum_add_distrib]; simp [hain]
    · rw [Multiset.filter_cons_of_neg _ hja, ih hm']
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Multiset.count_cons_of_ne]; have := (Finset.mem_Icc.mp hk).1; omega

/-- Eq. (2): $\lambda'_{j+1} = \sum_{k = j+1}^{\lambda_1} \alpha_k$. -/
theorem colLen_eq_sum_count {n : ℕ} (lam : n.Partition) (j : ℕ) :
    colLen lam j = ∑ k ∈ Finset.Icc (j + 1) lam.largestPart, lam.parts.count k := by
  rw [colLen_def, YoungDiagram.colLen_ofPartition]
  exact card_filter_gt_eq_sum_count fun a ha ↦ lam.le_largestPart_of_mem ha

/-- Eq. (2) over `Finset.Ico (j + 1) (n + 1)`. -/
theorem colLen_eq_sum_count_Ico {n : ℕ} (lam : n.Partition) (j : ℕ) :
    colLen lam j = ∑ k ∈ Finset.Ico (j + 1) (n + 1), lam.parts.count k := by
  have hico : Finset.Ico (j + 1) (n + 1) = Finset.Icc (j + 1) n := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  rw [colLen_def, YoungDiagram.colLen_ofPartition, hico]
  exact card_filter_gt_eq_sum_count fun a ha ↦ lam.le_of_mem_parts ha

/-- Eq. (2) (dual): $\lambda_{i+1} = \sum_{k = i+1}^{N} \alpha'_k$. -/
theorem rowLen_eq_sum_count_conjugate {n : ℕ} (lam : n.Partition) (i : ℕ) :
    rowLen lam i = ∑ k ∈ Finset.Icc (i + 1) lam.parts.card, lam.conjugate.parts.count k := by
  rw [← colLen_conjugate, colLen_eq_sum_count, Nat.Partition.largestPart_conjugate]

private theorem count_erase_nat (m : Multiset ℕ) (a b : ℕ) :
    (m.erase a).count b = if b = a then m.count a - 1 else m.count b := by
  split_ifs with h
  · subst h; exact Multiset.count_erase_self b m
  · exact Multiset.count_erase_of_ne h m

/-- Line 297: Removing a corner `c` with `0 < c.2` reduces `c.2 + 1` by one and increments `c.2`. -/
theorem parts_erasePartition_of_pos {n : ℕ} {lam : (n + 1).Partition} {c : ℕ × ℕ}
    (hc : (YoungDiagram.ofPartition lam).IsCorner c) (hc2 : 0 < c.2) :
    hc.erasePartition.parts = c.2 ::ₘ lam.parts.erase (c.2 + 1) := by
  rw [Multiset.ext]; intro m; rcases m with _ | k
  · have h1 := Multiset.count_eq_zero.mpr fun h ↦ Nat.lt_irrefl 0 (hc.erasePartition.parts_pos h)
    have h2 : (c.2 ::ₘ lam.parts.erase (c.2 + 1)).count 0 = 0 := by
      rw [Multiset.count_cons_of_ne hc2.ne'.symm, Multiset.count_erase_of_ne (by omega)]
      exact Multiset.count_eq_zero.mpr fun h ↦ Nat.lt_irrefl 0 (lam.parts_pos h)
    exact h1.trans h2.symm
  · have h1 := colLen_eq_colLen_succ_add_count hc.erasePartition k
    have h2 := colLen_eq_colLen_succ_add_count lam k
    have hdiff := colLen_eq_colLen_succ_add_count lam c.2
    have hlt := ((isCorner_iff_colLen lam c).mp hc).2.2
    rw [colLen_erasePartition hc, colLen_erasePartition hc] at h1
    rw [Multiset.count_cons, count_erase_nat]
    by_cases hk1 : k = c.2
    · subst hk1
      rw [ite_eq_left rfl, ite_eq_right (by omega : c.2 ≠ c.2 + 1)] at h1
      rw [ite_eq_right (by omega : c.2 + 1 ≠ c.2), ite_eq_left rfl]; omega
    · by_cases hk2 : k + 1 = c.2
      · rw [← hk2, ite_eq_right (by omega : k + 1 ≠ k), ite_eq_left rfl] at h1
        rw [← hk2, ite_eq_left rfl, ite_eq_right (by omega : k + 1 ≠ k + 1 + 1)]
        rw [← hk2] at hdiff hlt; omega
      · rw [ite_eq_right (Ne.symm hk1), ite_eq_right (Ne.symm hk2)] at h1
        rw [ite_eq_right hk2, ite_eq_right (by omega : k + 1 ≠ c.2 + 1)]; omega

/-- Line 297 (`c.2 = 0` case): removing `c` deletes one copy of `1`. -/
theorem parts_erasePartition_of_zero {n : ℕ} {lam : (n + 1).Partition} {c : ℕ × ℕ}
    (hc : (YoungDiagram.ofPartition lam).IsCorner c) (hc2 : c.2 = 0) :
    hc.erasePartition.parts = lam.parts.erase 1 := by
  rw [Multiset.ext]; intro m; rcases m with _ | k
  · have h1 := Multiset.count_eq_zero.mpr fun h ↦ Nat.lt_irrefl 0 (hc.erasePartition.parts_pos h)
    have h2 : (lam.parts.erase 1).count 0 = 0 := by
      rw [Multiset.count_erase_of_ne (by omega)]
      exact Multiset.count_eq_zero.mpr fun h ↦ Nat.lt_irrefl 0 (lam.parts_pos h)
    exact h1.trans h2.symm
  · have h1 := colLen_eq_colLen_succ_add_count hc.erasePartition k
    have h2 := colLen_eq_colLen_succ_add_count lam k
    have hdiff := colLen_eq_colLen_succ_add_count lam 0
    have hlt : colLen lam 1 < colLen lam 0 := by
      have := ((isCorner_iff_colLen lam c).mp hc).2.2; simpa [hc2] using this
    rw [colLen_erasePartition hc, colLen_erasePartition hc, hc2] at h1
    rw [count_erase_nat]
    rcases k with _ | k'
    · rw [ite_eq_left rfl, ite_eq_right (by omega : 0 ≠ 0 + 1)] at h1
      rw [zero_add] at h1 h2 ⊢; rw [ite_eq_left rfl]; omega
    · rw [ite_eq_right (by omega : 0 ≠ k' + 1), ite_eq_right (by omega : 0 ≠ k' + 1 + 1)] at h1
      rw [ite_eq_right (by omega : k' + 1 + 1 ≠ 1)]; omega

/-- Removing corner `c` decreases the multiplicity of `c.2 + 1` by `1`. -/
theorem count_erasePartition_self {n : ℕ} {lam : (n + 1).Partition} {c : ℕ × ℕ}
    (hc : (YoungDiagram.ofPartition lam).IsCorner c) :
    hc.erasePartition.parts.count (c.2 + 1) = lam.parts.count (c.2 + 1) - 1 := by
  rcases Nat.eq_zero_or_pos c.2 with hc2 | hc2
  · rw [parts_erasePartition_of_zero hc hc2, hc2, zero_add, Multiset.count_erase_self]
  · rw [parts_erasePartition_of_pos hc hc2, Multiset.count_cons_of_ne (by omega),
      Multiset.count_erase_self]

/-- Removing corner `c` with `0 < c.2` increases the multiplicity of `c.2` by `1`. -/
theorem count_erasePartition_pred {n : ℕ} {lam : (n + 1).Partition} {c : ℕ × ℕ}
    (hc : (YoungDiagram.ofPartition lam).IsCorner c) (hc2 : 0 < c.2) :
    hc.erasePartition.parts.count c.2 = lam.parts.count c.2 + 1 := by
  rw [parts_erasePartition_of_pos hc hc2, Multiset.count_cons_self,
    Multiset.count_erase_of_ne (by omega)]

/-- Removing corner `c` leaves the multiplicity of every other part size unchanged. -/
theorem count_erasePartition_of_ne {n : ℕ} {lam : (n + 1).Partition} {c : ℕ × ℕ}
    (hc : (YoungDiagram.ofPartition lam).IsCorner c) {k : ℕ}
    (hk1 : k ≠ c.2 + 1) (hk2 : k ≠ c.2) :
    hc.erasePartition.parts.count k = lam.parts.count k := by
  rcases Nat.eq_zero_or_pos c.2 with hc2 | hc2
  · rw [parts_erasePartition_of_zero hc hc2, Multiset.count_erase_of_ne (by omega)]
  · rw [parts_erasePartition_of_pos hc hc2, Multiset.count_cons_of_ne hk2,
      Multiset.count_erase_of_ne hk1]

private def listsOfSum : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, _, _ => []
  | _ + 1, _, 0 => [[]]
  | fuel + 1, bound, s + 1 => (List.range (min bound (s + 1))).flatMap fun k ↦
      (listsOfSum fuel (k + 1) (s - k)).map ((k + 1) :: ·)

private theorem mem_listsOfSum {l : List ℕ} (hl : l.SortedGE) (hpos : ∀ x ∈ l, 0 < x)
    {fuel bound sum : ℕ} (hfuel : sum < fuel) (hb : ∀ x ∈ l, x ≤ bound) (hs : l.sum = sum) :
    l ∈ listsOfSum fuel bound sum := by
  induction l generalizing fuel bound sum with
  | nil =>
    obtain ⟨f, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : fuel ≠ 0)
    subst hs; simp [listsOfSum]
  | cons a l ih =>
    obtain ⟨f, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : fuel ≠ 0)
    simp only [List.sum_cons] at hs
    have ha_pos := hpos a List.mem_cons_self; have ha_le := hb a List.mem_cons_self
    obtain ⟨s, rfl⟩ : ∃ s, sum = s + 1 := ⟨sum - 1, by omega⟩
    rw [listsOfSum, List.mem_flatMap]
    refine ⟨a - 1, List.mem_range.mpr (by omega), List.mem_map.mpr ?_⟩
    refine ⟨l, ih hl.pairwise.tail.sortedGE (fun x hx ↦ hpos x (List.mem_cons_of_mem _ hx))
      (by omega) (fun x hx ↦ ?_) (by omega), by simp [Nat.sub_add_cancel ha_pos]⟩
    have := (List.pairwise_cons.mp hl.pairwise).1 x hx; omega

private theorem listsOfSum_spec : ∀ {fuel bound sum : ℕ} {l : List ℕ},
    l ∈ listsOfSum fuel bound sum →
      l.SortedGE ∧ (∀ x ∈ l, 0 < x) ∧ (∀ x ∈ l, x ≤ bound) ∧ l.sum = sum := by
  intro fuel; induction fuel with
  | zero => intro _ _ _ h; simp [listsOfSum] at h
  | succ fuel ih =>
    intro bound sum l hl; rcases sum with _ | s
    · simp only [listsOfSum, List.mem_singleton] at hl; subst hl
      exact ⟨List.sortedGE_nil, by simp, by simp, rfl⟩
    · rw [listsOfSum, List.mem_flatMap] at hl; obtain ⟨k, hk, hmem⟩ := hl
      rw [List.mem_map] at hmem; obtain ⟨l', hl', rfl⟩ := hmem
      have hlt := List.mem_range.mp hk
      obtain ⟨hs1, hs2, hs3, hs4⟩ := ih hl'
      refine ⟨(List.pairwise_cons.mpr ⟨hs3, hs1.pairwise⟩).sortedGE, fun x hx ↦ ?_,
        fun x hx ↦ ?_, by simp [hs4]; omega⟩
      · rcases List.mem_cons.mp hx with rfl | hx'
        · exact Nat.succ_pos k
        · exact hs2 x hx'
      · rcases List.mem_cons.mp hx with rfl | hx'
        · omega
        · exact (hs3 x hx').trans (by omega)

/-- Line 291: There are `11` partitions of `6`. -/
theorem partition_six_card_eq_eleven : Fintype.card (Nat.Partition 6) = 11 := by
  have hequiv : Nat.Partition 6 ≃ {l : List ℕ // l ∈ listsOfSum 7 6 6} :=
    { toFun := fun p ↦ ⟨p.parts.sort (· ≥ ·), mem_listsOfSum
        (Multiset.pairwise_sort p.parts (· ≥ ·)).sortedGE
        (fun x hx ↦ p.parts_pos ((Multiset.mem_sort _).mp hx)) (by omega)
        (fun x hx ↦ p.le_of_mem_parts ((Multiset.mem_sort _).mp hx))
        (by rw [← Multiset.sum_coe, Multiset.sort_eq, p.parts_sum])⟩
      invFun := fun l ↦
        have h := listsOfSum_spec l.2
        ⟨↑l.1, fun hx ↦ h.2.1 _ (Multiset.mem_coe.mp hx), by simpa using h.2.2.2⟩
      left_inv := fun p ↦ Nat.Partition.ext (by simp)
      right_inv := fun l ↦ Subtype.ext <| by
        have h := listsOfSum_spec l.2; dsimp only; rw [Multiset.coe_sort]
        exact List.mergeSort_eq_self _ h.1.pairwise }
  have hdec : listsOfSum 7 6 6 = [[1, 1, 1, 1, 1, 1], [2, 1, 1, 1, 1], [2, 2, 1, 1], [2, 2, 2],
      [3, 1, 1, 1], [3, 2, 1], [3, 3], [4, 1, 1], [4, 2], [5, 1], [6]] := rfl
  have hnodup : (listsOfSum 7 6 6).Nodup := by rw [hdec]; decide
  have hlen : (listsOfSum 7 6 6).length = 11 := by rw [hdec]; rfl
  have hequiv2 : {l : List ℕ // l ∈ listsOfSum 7 6 6} ≃ (listsOfSum 7 6 6).toFinset :=
    Equiv.subtypeEquivRight (fun _ ↦ List.mem_toFinset.symm)
  rw [Fintype.card_congr (hequiv.trans hequiv2), Fintype.card_coe,
    List.toFinset_card_of_nodup hnodup, hlen]

private theorem conjugate_eq_of_lists {n : ℕ} (l₁ l₂ : List ℕ)
    (hs1 : l₁.SortedGE) (hp1 : ∀ x ∈ l₁, 0 < x) (hsum1 : (↑l₁ : Multiset ℕ).sum = n)
    (hp2 : ∀ x ∈ l₂, 0 < x) (hsum2 : (↑l₂ : Multiset ℕ).sum = n)
    (h : ∀ i < n, l₁.getD i 0 - l₁.getD (i + 1) 0 = l₂.count (i + 1)) :
    (Nat.Partition.ofSums n ↑l₁ hsum1).conjugate = Nat.Partition.ofSums n ↑l₂ hsum2 := by
  apply Nat.Partition.ext; refine Nat.Partition.parts_eq_of_count_succ fun i ↦ ?_
  have hcol := rowLen_eq_rowLen_succ_add_count_conjugate (Nat.Partition.ofSums n ↑l₁ hsum1) i
  rw [rowLen_def, rowLen_def, YoungDiagram.rowLen_ofPartition,
    YoungDiagram.rowLen_ofPartition] at hcol
  have hsort1 : (Nat.Partition.ofSums n ↑l₁ hsum1).parts.sort (· ≥ ·) = l₁ := by
    rw [Nat.Partition.ofSums_parts, Multiset.filter_eq_self.mpr (by simpa using fun x hx ↦
      (hp1 x hx).ne'), Multiset.coe_sort]
    exact List.mergeSort_eq_self _ hs1.pairwise
  have hparts2 : (Nat.Partition.ofSums n ↑l₂ hsum2).parts = ↑l₂ := by
    rw [Nat.Partition.ofSums_parts]
    exact Multiset.filter_eq_self.mpr (by simpa using fun x hx ↦ (hp2 x hx).ne')
  rw [hsort1] at hcol; rw [hparts2, Multiset.coe_count]
  rcases lt_or_ge i n with hi | hi
  · have := h i hi; omega
  · have hc1 : (Nat.Partition.ofSums n ↑l₁ hsum1).conjugate.parts.count (i + 1) = 0 :=
      Multiset.count_eq_zero.mpr fun hm ↦ by
        have := (Nat.Partition.ofSums n ↑l₁ hsum1).conjugate.le_of_mem_parts hm; omega
    have hc2 : l₂.count (i + 1) = 0 := List.count_eq_zero.mpr fun hm ↦ by
      have hle := List.le_sum_of_mem hm; have hsum2' : l₂.sum = n := by simpa using hsum2
      omega
    omega

/-- Line 291: All six conjugate pairs among the partitions of `6`. -/
theorem partition_six_conjugates :
    (Nat.Partition.ofSums 6 (↑[6]) (by decide)).conjugate =
      Nat.Partition.ofSums 6 (↑[1, 1, 1, 1, 1, 1]) (by decide) ∧
    (Nat.Partition.ofSums 6 (↑[5, 1]) (by decide)).conjugate =
      Nat.Partition.ofSums 6 (↑[2, 1, 1, 1, 1]) (by decide) ∧
    (Nat.Partition.ofSums 6 (↑[4, 2]) (by decide)).conjugate =
      Nat.Partition.ofSums 6 (↑[2, 2, 1, 1]) (by decide) ∧
    (Nat.Partition.ofSums 6 (↑[4, 1, 1]) (by decide)).conjugate =
      Nat.Partition.ofSums 6 (↑[3, 1, 1, 1]) (by decide) ∧
    (Nat.Partition.ofSums 6 (↑[3, 3]) (by decide)).conjugate =
      Nat.Partition.ofSums 6 (↑[2, 2, 2]) (by decide) ∧
    (Nat.Partition.ofSums 6 (↑[3, 2, 1]) (by decide)).conjugate =
      Nat.Partition.ofSums 6 (↑[3, 2, 1]) (by decide) :=
  ⟨conjugate_eq_of_lists _ _ (by decide) (by decide) _ (by decide) _ (by decide),
    conjugate_eq_of_lists _ _ (by decide) (by decide) _ (by decide) _ (by decide),
    conjugate_eq_of_lists _ _ (by decide) (by decide) _ (by decide) _ (by decide),
    conjugate_eq_of_lists _ _ (by decide) (by decide) _ (by decide) _ (by decide),
    conjugate_eq_of_lists _ _ (by decide) (by decide) _ (by decide) _ (by decide),
    conjugate_eq_of_lists _ _ (by decide) (by decide) _ (by decide) _ (by decide)⟩

/-- The dimension $\dim V_\lambda$ of the rational Specht module of shape `lam`. -/
noncomputable def dimRep {n : ℕ} (lam : n.Partition) : ℕ :=
  Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) lam)

/-- Definitional unfolding of `dimRep`. -/
theorem dimRep_def {n : ℕ} (lam : n.Partition) :
    dimRep lam = Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) lam) := rfl

/-- Every Specht module has positive dimension. -/
theorem dimRep_pos {n : ℕ} (lam : n.Partition) : 0 < dimRep lam :=
  TauCeti.finrank_spechtModule_pos lam

/-- Eq. (3): Branching $\dim V_\lambda = \sum_{j=1}^s \dim V_{\lambda\downarrow_j}$. -/
theorem dimRep_branching {n : ℕ} (lam : (n + 1).Partition) :
    dimRep lam =
      ∑ c ∈ (YoungDiagram.ofPartition lam).corners.attach,
        dimRep (YoungDiagram.mem_corners.mp c.2).erasePartition :=
  TauCeti.finrank_spechtModule_eq_sum_corners lam

end Eq2AndBranching

end Papers.arxiv_2204_00066
