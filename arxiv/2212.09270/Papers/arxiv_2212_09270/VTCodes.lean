module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ishaq Aden-Ali, Yeshwanth Cherapanamjeri,
   Abhishek Shetty, Nikita Zhivotovskiy, "The One-Inclusion Graph Algorithm is not Always
   Optimal", arXiv:2212.09270 (v1), https://arxiv.org/abs/2212.09270. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Varshamov–Tenengolts Codes, Coverage, and the Matching Bipartite Graph

This module formalizes the first part of Section 3 of Ishaq Aden-Ali, Yeshwanth Cherapanamjeri,
Abhishek Shetty, and Nikita Zhivotovskiy, *"The One-Inclusion Graph Algorithm is not Always
Optimal"* (`arXiv:2212.09270v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2212_09270.finsetEquivBoolVec`: canonical bijection between subsets
  `Finset (Fin m)` and binary vectors `Fin m → Bool`.
* `Papers.arxiv_2212_09270.vtWeight`, `Papers.arxiv_2212_09270.vtSyndrome`,
  `Papers.arxiv_2212_09270.vtCode`, `Papers.arxiv_2212_09270.vtCodeVec`:
  1-indexed Varshamov–Tenengolts weights, syndromes modulo `m + 1`, and VT codes $\mathcal{C}_a(m)$
  in both finite-set and binary-vector representations.
* `Papers.arxiv_2212_09270.Covers`: the coverage relation $S' \prec S$ on subsets of `Fin m`,
  Together with its equivalence `covers_iff_exists_unique_diff` to the coordinate definition.
* `Papers.arxiv_2212_09270.unique_covers_mem_vtCode` and
  `Papers.arxiv_2212_09270.card_filter_covers_vtCode_le_one`: unique neighborhood property of
  Varshamov–Tenengolts codes under coverage.
* `Papers.arxiv_2212_09270.fixedSizeSubsets`, `Papers.arxiv_2212_09270.vtSlice`,
  `Papers.arxiv_2212_09270.vtSliceSortPerm`, `Papers.arxiv_2212_09270.sortedVtSlice`, and
  `Papers.arxiv_2212_09270.sum_card_sortedVtSlice_ge`: VT code slices $T_i$, their cardinality-
  decreasing reordering $T_{(i)}$, and the prefix-sum lower bound.
* `Papers.arxiv_2212_09270.numTopSlices`, `Papers.arxiv_2212_09270.leftVertices`,
  `Papers.arxiv_2212_09270.rightVertices`, `Papers.arxiv_2212_09270.candidateLeftNeighbors`,
  `Papers.arxiv_2212_09270.candidateRightNeighbors`: bipartite vertex sets $V_1, V_2$ and
  candidate coverage neighborhoods $M(v), Q(v')$.
* `Papers.arxiv_2212_09270.MatchingBipartiteGraph` and
  `Papers.arxiv_2212_09270.exists_matchingBipartiteGraph`: existence of the bounded-degree
  bipartite matching graph $G = (V_1, V_2, E)$ proved via the probabilistic method and Chebyshev's
  inequality on the finite product space of uniform fixed-size neighbor subsets.

## Source correspondence

* VT codes $\mathcal{C}_a(m)$ (`construction.tex:9-12`) ↔ `vtWeight`, `vtSyndrome`, `vtCode`,
  `vtCodeVec`, `vtCodeEquivVtCodeVec`
* Definition 3.1 (`construction.tex:14-16`) ↔ `Covers`, `covers_iff_exists_unique_diff`
* Lemma 3.2 (`\label{lem:uniqueness}`, `construction.tex:19-29`) ↔ `unique_covers_mem_vtCode`,
  `card_filter_covers_vtCode_le_one`
* Vertex sets $V_1, V_2$ (`\label{eq:vert-set}`, `construction.tex:42-48`) ↔ `fixedSizeSubsets`,
  `vtSlice`, `sortedVtSlice`, `numTopSlices`, `leftVertices`, `rightVertices`
* Equation (4) (`\label{eq:reordering}`, `construction.tex:49-52`) ↔
  `nat_mul_sum_card_sortedVtSlice_ge`, `sum_card_sortedVtSlice_ge`, `card_leftVertices_ge`
* Lemma 3.3 (`\label{lem:matching_graph}`, `construction.tex:58-103`) ↔
  `MatchingBipartiteGraph`, `exists_matchingBipartiteGraph`
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2212_09270

/-! ### Section 3.1: Binary Vectors, Varshamov–Tenengolts Codes, and Coverage -/

/-- Canonical equivalence between subsets `S : Finset (Fin m)` of an `m`-element set and binary
indicator vectors `C : Fin m → Bool`. -/
def finsetEquivBoolVec (m : ℕ) : Finset (Fin m) ≃ (Fin m → Bool) where
  toFun S i := decide (i ∈ S)
  invFun C := Finset.univ.filter fun i : Fin m ↦ C i = true
  left_inv S := by
    ext i
    simp
  right_inv C := by
    ext i
    simp

@[simp, grind =]
theorem finsetEquivBoolVec_apply (m : ℕ) (S : Finset (Fin m)) (i : Fin m) :
    finsetEquivBoolVec m S i = decide (i ∈ S) :=
  rfl

@[simp, grind =]
theorem finsetEquivBoolVec_symm_apply (m : ℕ) (C : Fin m → Bool) :
    (finsetEquivBoolVec m).symm C = Finset.univ.filter (fun i : Fin m ↦ C i = true) :=
  rfl

@[grind =]
theorem mem_finsetEquivBoolVec_symm_iff (m : ℕ) (C : Fin m → Bool) (i : Fin m) :
    i ∈ (finsetEquivBoolVec m).symm C ↔ C i = true := by
  simp

/-- The 1-indexed Varshamov–Tenengolts weight $\sum_{i \in S} (i + 1)$ of a subset
`S : Finset (Fin m)`. -/
def vtWeight (m : ℕ) (S : Finset (Fin m)) : ℕ :=
  ∑ i ∈ S, (i.1 + 1)

theorem vtWeight_def (m : ℕ) (S : Finset (Fin m)) :
    vtWeight m S = ∑ i ∈ S, (i.1 + 1) :=
  rfl

@[simp, grind =]
theorem vtWeight_empty (m : ℕ) : vtWeight m ∅ = 0 :=
  Finset.sum_empty

theorem vtWeight_insert {m : ℕ} {S : Finset (Fin m)} {i : Fin m} (hi : i ∉ S) :
    vtWeight m (insert i S) = vtWeight m S + (i.1 + 1) := by
  rw [vtWeight, Finset.sum_insert hi, add_comm, vtWeight]

theorem vtWeight_erase_add {m : ℕ} {S : Finset (Fin m)} {i : Fin m} (hi : i ∈ S) :
    vtWeight m (S.erase i) + (i.1 + 1) = vtWeight m S :=
  Finset.sum_erase_add S (fun j : Fin m ↦ j.1 + 1) hi

/-- The Varshamov–Tenengolts syndrome $(\sum_{i \in S} (i + 1)) \bmod (m + 1)$ of a subset
`S : Finset (Fin m)`. -/
def vtSyndrome (m : ℕ) (S : Finset (Fin m)) : ℕ :=
  vtWeight m S % (m + 1)

theorem vtSyndrome_def (m : ℕ) (S : Finset (Fin m)) :
    vtSyndrome m S = vtWeight m S % (m + 1) :=
  rfl

@[simp, grind =]
theorem vtSyndrome_empty (m : ℕ) : vtSyndrome m ∅ = 0 := by
  simp [vtSyndrome]

theorem vtSyndrome_lt (m : ℕ) (S : Finset (Fin m)) : vtSyndrome m S < m + 1 :=
  Nat.mod_lt _ (Nat.succ_pos m)

/-- The Varshamov–Tenengolts code $\mathcal{C}_a(m)$ of length `m` and parameter `a`, represented as
the family of subsets `S : Finset (Fin m)` with `vtSyndrome m S = a`. -/
def vtCode (m a : ℕ) : Finset (Finset (Fin m)) :=
  Finset.univ.filter fun S : Finset (Fin m) ↦ vtSyndrome m S = a

theorem vtCode_def (m a : ℕ) :
    vtCode m a = Finset.univ.filter (fun S : Finset (Fin m) ↦ vtSyndrome m S = a) :=
  rfl

@[simp, grind =]
theorem mem_vtCode_iff {m a : ℕ} {S : Finset (Fin m)} :
    S ∈ vtCode m a ↔ vtSyndrome m S = a := by
  simp [vtCode]

theorem vtCode_eq_empty_of_ge {m a : ℕ} (ha : m + 1 ≤ a) : vtCode m a = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro S hS
  rw [mem_vtCode_iff] at hS
  have hlt := vtSyndrome_lt m S
  omega

theorem disjoint_vtCode {m a b : ℕ} (hab : a ≠ b) :
    Disjoint (vtCode m a) (vtCode m b) := by
  rw [Finset.disjoint_left]
  intro S hSa hSb
  rw [mem_vtCode_iff] at hSa hSb
  exact hab (hSa.symm.trans hSb)

/-- The 1-indexed Varshamov–Tenengolts weight $\sum_{i=1}^m i \cdot C(i)$ of a binary vector
`C : Fin m → Bool`. -/
def vtWeightVec (m : ℕ) (C : Fin m → Bool) : ℕ :=
  ∑ i : Fin m, if C i then i.1 + 1 else 0

theorem vtWeightVec_def (m : ℕ) (C : Fin m → Bool) :
    vtWeightVec m C = ∑ i : Fin m, if C i then i.1 + 1 else 0 :=
  rfl

/-- The Varshamov–Tenengolts syndrome $(\sum_{i=1}^m i \cdot C(i)) \bmod (m + 1)$ of a binary vector
`C : Fin m → Bool`. -/
def vtSyndromeVec (m : ℕ) (C : Fin m → Bool) : ℕ :=
  vtWeightVec m C % (m + 1)

theorem vtSyndromeVec_def (m : ℕ) (C : Fin m → Bool) :
    vtSyndromeVec m C = vtWeightVec m C % (m + 1) :=
  rfl

/-- The Varshamov–Tenengolts code $\mathcal{C}_a(m)$ in binary-vector representation
`{C ∈ {0, 1}^m : ∑_{i=1}^m i · C(i) ≡ a (mod m + 1)}`. -/
def vtCodeVec (m a : ℕ) : Finset (Fin m → Bool) :=
  Finset.univ.filter fun C : Fin m → Bool ↦ vtSyndromeVec m C = a

theorem vtCodeVec_def (m a : ℕ) :
    vtCodeVec m a = Finset.univ.filter (fun C : Fin m → Bool ↦ vtSyndromeVec m C = a) :=
  rfl

@[simp, grind =]
theorem mem_vtCodeVec_iff {m a : ℕ} {C : Fin m → Bool} :
    C ∈ vtCodeVec m a ↔ vtSyndromeVec m C = a := by
  simp [vtCodeVec]

@[simp, grind =]
theorem vtWeightVec_finsetEquivBoolVec (m : ℕ) (S : Finset (Fin m)) :
    vtWeightVec m (finsetEquivBoolVec m S) = vtWeight m S := by
  simp [vtWeightVec, vtWeight]

@[simp, grind =]
theorem vtSyndromeVec_finsetEquivBoolVec (m : ℕ) (S : Finset (Fin m)) :
    vtSyndromeVec m (finsetEquivBoolVec m S) = vtSyndrome m S := by
  simp [vtSyndromeVec, vtSyndrome]

@[grind =]
theorem finsetEquivBoolVec_mem_vtCodeVec_iff (m a : ℕ) (S : Finset (Fin m)) :
    finsetEquivBoolVec m S ∈ vtCodeVec m a ↔ S ∈ vtCode m a := by
  simp

theorem map_finsetEquivBoolVec_vtCode (m a : ℕ) :
    (vtCode m a).map (finsetEquivBoolVec m).toEmbedding = vtCodeVec m a := by
  ext C
  simp only [Finset.mem_map, Equiv.toEmbedding_apply, mem_vtCode_iff, mem_vtCodeVec_iff]
  constructor
  · rintro ⟨S, rfl, rfl⟩
    exact vtSyndromeVec_finsetEquivBoolVec m S
  · intro hC
    refine ⟨(finsetEquivBoolVec m).symm C, ?_, (finsetEquivBoolVec m).apply_symm_apply C⟩
    have h := vtSyndromeVec_finsetEquivBoolVec m ((finsetEquivBoolVec m).symm C)
    rw [(finsetEquivBoolVec m).apply_symm_apply] at h
    exact h.symm.trans hC

/-- Equivalence between the subset representation `vtCode m a` and the binary-vector representation
`vtCodeVec m a` of the Varshamov–Tenengolts code $\mathcal{C}_a(m)$. -/
def vtCodeEquivVtCodeVec (m a : ℕ) : vtCode m a ≃ vtCodeVec m a where
  toFun S := ⟨finsetEquivBoolVec m S.1, (finsetEquivBoolVec_mem_vtCodeVec_iff m a S.1).mpr S.2⟩
  invFun C := ⟨(finsetEquivBoolVec m).symm C.1, by
    rw [← finsetEquivBoolVec_mem_vtCodeVec_iff m a, (finsetEquivBoolVec m).apply_symm_apply]
    exact C.2⟩
  left_inv S := by
    ext
    simp
  right_inv C := by
    ext
    simp

@[simp]
theorem card_vtCodeVec (m a : ℕ) : #(vtCodeVec m a) = #(vtCode m a) := by
  rw [← map_finsetEquivBoolVec_vtCode, Finset.card_map]

/-- Coverage relation $S' \prec S$ on subsets of `Fin m`: `S'` covers `S` if `S'` is obtained from
`S` by deleting a single element `i ∈ S`. -/
def Covers {m : ℕ} (S' S : Finset (Fin m)) : Prop :=
  ∃ i : Fin m, i ∈ S ∧ S' = S.erase i

instance instDecidableCovers {m : ℕ} (S' S : Finset (Fin m)) : Decidable (Covers S' S) := by
  unfold Covers
  infer_instance

theorem covers_def {m : ℕ} (S' S : Finset (Fin m)) :
    Covers S' S = (∃ i : Fin m, i ∈ S ∧ S' = S.erase i) :=
  rfl

@[simp, grind =]
theorem covers_iff {m : ℕ} {S' S : Finset (Fin m)} :
    Covers S' S ↔ ∃ i : Fin m, i ∈ S ∧ S' = S.erase i :=
  Iff.rfl

/-- Equivalence between `Covers S' S` and the coordinate definition of coverage: there exists an
index `i ∈ S` with `i ∉ S'` such that `S` and `S'` agree on all other indices `j ≠ i`. -/
theorem covers_iff_exists_unique_diff {m : ℕ} {S' S : Finset (Fin m)} :
    Covers S' S ↔ ∃ i : Fin m, i ∈ S ∧ i ∉ S' ∧ ∀ j : Fin m, j ≠ i → (j ∈ S ↔ j ∈ S') := by
  constructor
  · rintro ⟨i, hi, rfl⟩
    refine ⟨i, hi, Finset.notMem_erase i S, fun j hj ↦ ?_⟩
    rw [Finset.mem_erase]
    exact ⟨fun hjS ↦ ⟨hj, hjS⟩, And.right⟩
  · rintro ⟨i, hiS, hiS', hagree⟩
    refine ⟨i, hiS, ?_⟩
    ext j
    rw [Finset.mem_erase]
    by_cases hji : j = i
    · subst hji
      simp [hiS']
    · exact ⟨fun hjS' ↦ ⟨hji, (hagree j hji).mpr hjS'⟩, fun ⟨_, hjS⟩ ↦ (hagree j hji).mp hjS⟩

theorem Covers.subset {m : ℕ} {S' S : Finset (Fin m)} (h : Covers S' S) : S' ⊆ S := by
  rcases h with ⟨i, _, rfl⟩
  exact Finset.erase_subset i S

theorem Covers.card_eq {m : ℕ} {S' S : Finset (Fin m)} (h : Covers S' S) :
    S.card = S'.card + 1 := by
  rcases h with ⟨i, hi, rfl⟩
  exact (Finset.card_erase_add_one hi).symm

theorem covers_erase {m : ℕ} {S : Finset (Fin m)} {i : Fin m} (hi : i ∈ S) :
    Covers (S.erase i) S :=
  ⟨i, hi, rfl⟩

theorem covers_insert_iff {m : ℕ} {S' : Finset (Fin m)} {i : Fin m} (hi : i ∉ S') :
    Covers S' (insert i S') :=
  ⟨i, Finset.mem_insert_self i S', (Finset.erase_insert hi).symm⟩

theorem covers_iff_subset_of_card {m : ℕ} {S' S : Finset (Fin m)}
    (hcard : S.card = S'.card + 1) :
    Covers S' S ↔ S' ⊆ S := by
  constructor
  · exact Covers.subset
  · intro hsub
    have hdiff : (S \ S').card = 1 := by
      rw [Finset.card_sdiff_of_subset hsub, hcard]
      omega
    rcases Finset.card_eq_one.mp hdiff with ⟨i, hi⟩
    have hi_mem : i ∈ S \ S' := by
      rw [hi]
      exact Finset.mem_singleton_self i
    rw [Finset.mem_sdiff] at hi_mem
    refine ⟨i, hi_mem.1, ?_⟩
    ext j
    rw [Finset.mem_erase]
    constructor
    · intro hjS'
      refine ⟨?_, hsub hjS'⟩
      rintro rfl
      exact hi_mem.2 hjS'
    · rintro ⟨hji, hjS⟩
      by_contra hjS'
      have hj_sdiff : j ∈ S \ S' := Finset.mem_sdiff.mpr ⟨hjS, hjS'⟩
      rw [hi, Finset.mem_singleton] at hj_sdiff
      exact hji hj_sdiff

/-! ### Section 3.2: Unique Neighborhoods in Varshamov–Tenengolts Codes -/

theorem vtWeight_eq_of_erase {m : ℕ} {S' S : Finset (Fin m)} {i : Fin m}
    (hi : i ∈ S) (hS' : S' = S.erase i) :
    vtWeight m S = vtWeight m S' + (i.1 + 1) := by
  subst hS'
  exact (vtWeight_erase_add hi).symm

/-- Unique neighborhood property for Varshamov–Tenengolts codes: for any subset `S : Finset (Fin m)`
and parameter `a`, at most one codeword `S' ∈ vtCode m a` covers `S`. -/
theorem unique_covers_mem_vtCode {m a : ℕ} (S : Finset (Fin m))
    {S' S'' : Finset (Fin m)} (hS' : S' ∈ vtCode m a) (hS'' : S'' ∈ vtCode m a)
    (hcov' : Covers S' S) (hcov'' : Covers S'' S) : S' = S'' := by
  rcases hcov' with ⟨i, hi, hS'eq⟩
  rcases hcov'' with ⟨j, hj, hS''eq⟩
  have hw' : vtWeight m S = vtWeight m S' + (i.1 + 1) := vtWeight_eq_of_erase hi hS'eq
  have hw'' : vtWeight m S = vtWeight m S'' + (j.1 + 1) := vtWeight_eq_of_erase hj hS''eq
  rw [mem_vtCode_iff, vtSyndrome] at hS' hS''
  have hdiv' := Nat.div_add_mod (vtWeight m S') (m + 1)
  have hdiv'' := Nat.div_add_mod (vtWeight m S'') (m + 1)
  rw [hS'] at hdiv'
  rw [hS''] at hdiv''
  have hi_lt : i.1 < m := i.2
  have hj_lt : j.1 < m := j.2
  have hq : vtWeight m S' / (m + 1) = vtWeight m S'' / (m + 1) := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : (m + 1) * (vtWeight m S' / (m + 1) + 1) ≤
          (m + 1) * (vtWeight m S'' / (m + 1)) :=
        Nat.mul_le_mul_left (m + 1) hlt
      linarith
    · have hle : (m + 1) * (vtWeight m S'' / (m + 1) + 1) ≤
          (m + 1) * (vtWeight m S' / (m + 1)) :=
        Nat.mul_le_mul_left (m + 1) hgt
      linarith
  have hw_eq : vtWeight m S' = vtWeight m S'' := by
    rw [← hdiv', ← hdiv'', hq]
  have hij : i = j := by
    ext
    omega
  rw [hS'eq, hS''eq, hij]

/-- Cardinality form of the unique neighborhood property: for any `S : Finset (Fin m)` and `a : ℕ`,
the set of codewords `S' ∈ vtCode m a` covering `S` has cardinality at most `1`. -/
theorem card_filter_covers_vtCode_le_one (m a : ℕ) (S : Finset (Fin m)) :
    #((vtCode m a).filter fun S' ↦ Covers S' S) ≤ 1 := by
  rw [Finset.card_le_one_iff]
  intro S' S'' hS' hS''
  rw [Finset.mem_filter] at hS' hS''
  exact unique_covers_mem_vtCode S hS'.1 hS''.1 hS'.2 hS''.2

/-! ### Section 3.3: VT Code Slices, Reordering, and Vertex Sets $V_1, V_2$ -/

/-- The family $\mathcal{S}_k([m])$ of all `k`-element subsets of `Fin m`. -/
def fixedSizeSubsets (m k : ℕ) : Finset (Finset (Fin m)) :=
  (Finset.univ : Finset (Fin m)).powersetCard k

theorem fixedSizeSubsets_def (m k : ℕ) :
    fixedSizeSubsets m k = (Finset.univ : Finset (Fin m)).powersetCard k :=
  rfl

@[simp, grind =]
theorem mem_fixedSizeSubsets_iff {m k : ℕ} {S : Finset (Fin m)} :
    S ∈ fixedSizeSubsets m k ↔ S.card = k := by
  simp [fixedSizeSubsets]

@[simp, grind =]
theorem card_fixedSizeSubsets (m k : ℕ) :
    #(fixedSizeSubsets m k) = m.choose k := by
  simp [fixedSizeSubsets]

/-- The Varshamov–Tenengolts code slice $T_a = \mathcal{C}_a(2n) \cap \mathcal{S}_k([2n])$ for
`a : Fin (2 * n + 1)`. -/
def vtSlice (n k : ℕ) (a : Fin (2 * n + 1)) : Finset (Finset (Fin (2 * n))) :=
  vtCode (2 * n) a.1 ∩ fixedSizeSubsets (2 * n) k

theorem vtSlice_def (n k : ℕ) (a : Fin (2 * n + 1)) :
    vtSlice n k a = vtCode (2 * n) a.1 ∩ fixedSizeSubsets (2 * n) k :=
  rfl

@[simp, grind =]
theorem mem_vtSlice_iff {n k : ℕ} {a : Fin (2 * n + 1)} {S : Finset (Fin (2 * n))} :
    S ∈ vtSlice n k a ↔ vtSyndrome (2 * n) S = a.1 ∧ S.card = k := by
  simp [vtSlice]

theorem vtSlice_subset_vtCode (n k : ℕ) (a : Fin (2 * n + 1)) :
    vtSlice n k a ⊆ vtCode (2 * n) a.1 :=
  Finset.inter_subset_left

theorem vtSlice_subset_fixedSizeSubsets (n k : ℕ) (a : Fin (2 * n + 1)) :
    vtSlice n k a ⊆ fixedSizeSubsets (2 * n) k :=
  Finset.inter_subset_right

theorem disjoint_vtSlice {n k : ℕ} {a b : Fin (2 * n + 1)} (hab : a ≠ b) :
    Disjoint (vtSlice n k a) (vtSlice n k b) := by
  have hval : a.1 ≠ b.1 := fun h ↦ hab (Fin.ext h)
  exact (disjoint_vtCode hval).mono (vtSlice_subset_vtCode n k a) (vtSlice_subset_vtCode n k b)

theorem biUnion_vtSlice (n k : ℕ) :
    (Finset.univ : Finset (Fin (2 * n + 1))).biUnion (vtSlice n k) =
      fixedSizeSubsets (2 * n) k := by
  ext S
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_vtSlice_iff,
    mem_fixedSizeSubsets_iff]
  constructor
  · rintro ⟨_, _, hcard⟩
    exact hcard
  · intro hcard
    exact ⟨⟨vtSyndrome (2 * n) S, vtSyndrome_lt (2 * n) S⟩, rfl, hcard⟩

theorem sum_card_vtSlice (n k : ℕ) :
    ∑ a : Fin (2 * n + 1), #(vtSlice n k a) = #(fixedSizeSubsets (2 * n) k) := by
  rw [← Finset.card_biUnion (fun a _ b _ hab ↦ disjoint_vtSlice hab), biUnion_vtSlice]

/-- Permutation of `Fin (2 * n + 1)` sorting the VT code slices `vtSlice n k a` in decreasing order
of cardinality:
`#(vtSlice n k (vtSliceSortPerm n k 0)) ≥ ... ≥ #(vtSlice n k (vtSliceSortPerm n k (2n)))`. -/
def vtSliceSortPerm (n k : ℕ) : Equiv.Perm (Fin (2 * n + 1)) :=
  Tuple.sortDesc fun a : Fin (2 * n + 1) ↦ #(vtSlice n k a)

theorem vtSliceSortPerm_def (n k : ℕ) :
    vtSliceSortPerm n k = Tuple.sortDesc (fun a : Fin (2 * n + 1) ↦ #(vtSlice n k a)) :=
  rfl

/-- The reordered VT code slices $T_{(0)}, \dots, T_{(2n)}$ sorted in non-increasing order of
cardinality. -/
def sortedVtSlice (n k : ℕ) (i : Fin (2 * n + 1)) : Finset (Finset (Fin (2 * n))) :=
  vtSlice n k (vtSliceSortPerm n k i)

theorem sortedVtSlice_def (n k : ℕ) (i : Fin (2 * n + 1)) :
    sortedVtSlice n k i = vtSlice n k (vtSliceSortPerm n k i) :=
  rfl

theorem sortedVtSlice_subset_vtCode (n k : ℕ) (i : Fin (2 * n + 1)) :
    sortedVtSlice n k i ⊆ vtCode (2 * n) (vtSliceSortPerm n k i).1 :=
  vtSlice_subset_vtCode n k (vtSliceSortPerm n k i)

theorem sortedVtSlice_subset_fixedSizeSubsets (n k : ℕ) (i : Fin (2 * n + 1)) :
    sortedVtSlice n k i ⊆ fixedSizeSubsets (2 * n) k :=
  vtSlice_subset_fixedSizeSubsets n k (vtSliceSortPerm n k i)

theorem card_sortedVtSlice_antitone (n k : ℕ) :
    Antitone fun i : Fin (2 * n + 1) ↦ #(sortedVtSlice n k i) :=
  Tuple.antitone_sortDesc (fun a : Fin (2 * n + 1) ↦ #(vtSlice n k a))

theorem card_sortedVtSlice_anti {n k : ℕ} {i j : Fin (2 * n + 1)} (hij : i ≤ j) :
    #(sortedVtSlice n k j) ≤ #(sortedVtSlice n k i) :=
  card_sortedVtSlice_antitone n k hij

theorem disjoint_sortedVtSlice {n k : ℕ} {i j : Fin (2 * n + 1)} (hij : i ≠ j) :
    Disjoint (sortedVtSlice n k i) (sortedVtSlice n k j) :=
  disjoint_vtSlice ((vtSliceSortPerm n k).injective.ne hij)

theorem biUnion_sortedVtSlice (n k : ℕ) :
    (Finset.univ : Finset (Fin (2 * n + 1))).biUnion (sortedVtSlice n k) =
      fixedSizeSubsets (2 * n) k := by
  ext S
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, sortedVtSlice]
  rw [← biUnion_vtSlice n k, Finset.mem_biUnion]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨vtSliceSortPerm n k i, Finset.mem_univ _, hi⟩
  · rintro ⟨a, _, ha⟩
    exact ⟨(vtSliceSortPerm n k).symm a, by simpa using ha⟩

theorem sum_card_sortedVtSlice (n k : ℕ) :
    ∑ i : Fin (2 * n + 1), #(sortedVtSlice n k i) = #(fixedSizeSubsets (2 * n) k) := by
  rw [← Finset.card_biUnion (fun i _ j _ hij ↦ disjoint_sortedVtSlice hij), biUnion_sortedVtSlice]

private theorem card_filter_val_lt {N m : ℕ} (hm : m ≤ N) :
    #(Finset.univ.filter fun i : Fin N ↦ i.1 < m) = m := by
  have hmap :
      (Finset.univ.filter fun i : Fin N ↦ i.1 < m) =
        (Finset.univ : Finset (Fin m)).map
          ⟨fun j : Fin m ↦ ⟨j.1, Nat.lt_of_lt_of_le j.2 hm⟩, fun j₁ j₂ h ↦ by
             injection h with h'
             exact Fin.ext h'⟩ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · intro hi
      exact ⟨⟨i.1, hi⟩, rfl⟩
    · rintro ⟨j, rfl⟩
      exact j.2
  rw [hmap, Finset.card_map, Finset.card_fin]

private theorem card_filter_val_lt_le (N m : ℕ) :
    #(Finset.univ.filter fun i : Fin N ↦ i.1 < m) ≤ m := by
  by_cases hm : m ≤ N
  · rw [card_filter_val_lt hm]
  · calc
      #(Finset.univ.filter fun i : Fin N ↦ i.1 < m) ≤ #(Finset.univ : Finset (Fin N)) :=
        Finset.card_filter_le _ _
      _ = N := Finset.card_fin N
      _ ≤ m := Nat.le_of_not_le hm

/-- Prefix-sum lower bound for the reordered VT code slices in natural-number form: the sum of the
largest `m` slice cardinalities is at least `(m / (2n + 1)) · |S_k|`. -/
theorem nat_mul_sum_card_sortedVtSlice_ge (n k m : ℕ) (hm : m ≤ 2 * n + 1) :
    m * #(fixedSizeSubsets (2 * n) k) ≤
      (2 * n + 1) *
        ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * n + 1) ↦ i.1 < m),
          #(sortedVtSlice n k i) := by
  let A : Finset (Fin (2 * n + 1)) := Finset.univ.filter fun i : Fin (2 * n + 1) ↦ i.1 < m
  let B : Finset (Fin (2 * n + 1)) := Finset.univ.filter fun i : Fin (2 * n + 1) ↦ ¬ i.1 < m
  have hA : #A = m := card_filter_val_lt hm
  have hAB_card : #A + #B = 2 * n + 1 := by
    dsimp [A, B]
    rw [Finset.card_filter_add_card_filter_not, Finset.card_fin]
  have hAB_sum :
      (∑ i ∈ A, #(sortedVtSlice n k i)) + (∑ j ∈ B, #(sortedVtSlice n k j)) =
        #(fixedSizeSubsets (2 * n) k) := by
    dsimp [A, B]
    rw [Finset.sum_filter_add_sum_filter_not, sum_card_sortedVtSlice]
  have hcross :
      #A * (∑ j ∈ B, #(sortedVtSlice n k j)) ≤
        #B * (∑ i ∈ A, #(sortedVtSlice n k i)) := by
    calc
      #A * (∑ j ∈ B, #(sortedVtSlice n k j))
          = ∑ _i ∈ A, ∑ j ∈ B, #(sortedVtSlice n k j) := by
            rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ i ∈ A, ∑ _j ∈ B, #(sortedVtSlice n k i) := by
            refine Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦ ?_
            have hi' : i.1 < m := (Finset.mem_filter.mp hi).2
            have hj' : m ≤ j.1 := Nat.le_of_not_lt (Finset.mem_filter.mp hj).2
            have hij : i ≤ j :=
              Fin.le_iff_val_le_val.mpr (Nat.le_of_lt (Nat.lt_of_lt_of_le hi' hj'))
            exact card_sortedVtSlice_anti hij
      _ = #B * (∑ i ∈ A, #(sortedVtSlice n k i)) := by
            simp only [Finset.sum_const, smul_eq_mul]
            rw [← Finset.mul_sum]
  calc
    m * #(fixedSizeSubsets (2 * n) k)
        = #A * ((∑ i ∈ A, #(sortedVtSlice n k i)) + (∑ j ∈ B, #(sortedVtSlice n k j))) := by
          rw [hA, hAB_sum]
    _ = #A * (∑ i ∈ A, #(sortedVtSlice n k i)) + #A * (∑ j ∈ B, #(sortedVtSlice n k j)) := by
          rw [mul_add]
    _ ≤ #A * (∑ i ∈ A, #(sortedVtSlice n k i)) + #B * (∑ i ∈ A, #(sortedVtSlice n k i)) :=
          Nat.add_le_add_left hcross _
    _ = (#A + #B) * (∑ i ∈ A, #(sortedVtSlice n k i)) := by
          rw [add_mul]
    _ = (2 * n + 1) * (∑ i ∈ A, #(sortedVtSlice n k i)) := by
          rw [hAB_card]

/-- Prefix-sum lower bound for the reordered VT code slices $T_{(0)}, \dots, T_{(\ell)}$:
for any `1 ≤ n` and `ℓ ≤ 2n`,
`((ℓ + 1) / (3n)) · |S_k| ≤ ((ℓ + 1) / (2n + 1)) · |S_k| ≤ ∑_{i=0}^ℓ |T_{(i)}|`. -/
theorem sum_card_sortedVtSlice_ge (n k ℓ : ℕ) (hn : 1 ≤ n) (hℓ : ℓ ≤ 2 * n) :
    ((ℓ : ℝ) + 1) / (3 * (n : ℝ)) * (#(fixedSizeSubsets (2 * n) k) : ℝ) ≤
      ((ℓ : ℝ) + 1) / (2 * (n : ℝ) + 1) * (#(fixedSizeSubsets (2 * n) k) : ℝ) ∧
    ((ℓ : ℝ) + 1) / (2 * (n : ℝ) + 1) * (#(fixedSizeSubsets (2 * n) k) : ℝ) ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * n + 1) ↦ i.1 ≤ ℓ),
        (#(sortedVtSlice n k i) : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  have h2n1_pos : (0 : ℝ) < 2 * (n : ℝ) + 1 := by positivity
  constructor
  · refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
    refine div_le_div_of_nonneg_left (by positivity) h2n1_pos ?_
    have hn_real : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    linarith
  · have hnat := nat_mul_sum_card_sortedVtSlice_ge n k (ℓ + 1) (Nat.add_le_add_right hℓ 1)
    have hreal :
        (((ℓ + 1 : ℕ) : ℝ) * (#(fixedSizeSubsets (2 * n) k) : ℝ)) ≤
          ((2 * n + 1 : ℕ) : ℝ) *
            ((∑ i ∈ Finset.univ.filter (fun i : Fin (2 * n + 1) ↦ i.1 < ℓ + 1),
              #(sortedVtSlice n k i) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    have hfilter :
        (Finset.univ.filter fun i : Fin (2 * n + 1) ↦ i.1 < ℓ + 1) =
          (Finset.univ.filter fun i : Fin (2 * n + 1) ↦ i.1 ≤ ℓ) := by
      ext i
      simp [Nat.lt_succ_iff]
    rw [hfilter, Nat.cast_sum] at hreal
    push_cast at hreal
    rw [div_mul_eq_mul_div, div_le_iff₀ h2n1_pos]
    linarith

/-- Number of top VT code slices $4 \lceil \delta n \rceil$ used to form the left vertex set
$V_1$. -/
noncomputable def numTopSlices (n : ℕ) (δ : ℝ) : ℕ :=
  4 * ⌈δ * (n : ℝ)⌉₊

theorem numTopSlices_def (n : ℕ) (δ : ℝ) :
    numTopSlices n δ = 4 * ⌈δ * (n : ℝ)⌉₊ :=
  rfl

/-- The left vertex set
$V_1 = \bigcup_{0 \le i < 4 \lceil \delta n \rceil} T_{(i)} \subseteq \mathcal{S}_k([2n])$. -/
noncomputable def leftVertices (n k : ℕ) (δ : ℝ) : Finset (Finset (Fin (2 * n))) :=
  (Finset.univ.filter fun i : Fin (2 * n + 1) ↦ i.1 < numTopSlices n δ).biUnion
    (sortedVtSlice n k)

theorem leftVertices_def (n k : ℕ) (δ : ℝ) :
    leftVertices n k δ =
      (Finset.univ.filter fun i : Fin (2 * n + 1) ↦ i.1 < numTopSlices n δ).biUnion
        (sortedVtSlice n k) :=
  rfl

/-- The right vertex set $V_2 = \mathcal{S}_{k+1}([2n])$. -/
def rightVertices (n k : ℕ) : Finset (Finset (Fin (2 * n))) :=
  fixedSizeSubsets (2 * n) (k + 1)

theorem rightVertices_def (n k : ℕ) :
    rightVertices n k = fixedSizeSubsets (2 * n) (k + 1) :=
  rfl

@[simp, grind =]
theorem mem_rightVertices_iff {n k : ℕ} {v : Finset (Fin (2 * n))} :
    v ∈ rightVertices n k ↔ v.card = k + 1 :=
  mem_fixedSizeSubsets_iff

theorem leftVertices_subset_fixedSizeSubsets (n k : ℕ) (δ : ℝ) :
    leftVertices n k δ ⊆ fixedSizeSubsets (2 * n) k := by
  intro S hS
  rw [leftVertices, Finset.mem_biUnion] at hS
  rcases hS with ⟨i, _, hiS⟩
  exact sortedVtSlice_subset_fixedSizeSubsets n k i hiS

theorem card_leftVertices_eq_sum (n k : ℕ) (δ : ℝ) :
    #(leftVertices n k δ) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * n + 1) ↦ i.1 < numTopSlices n δ),
        #(sortedVtSlice n k i) :=
  Finset.card_biUnion fun _ _ _ _ hij ↦ disjoint_sortedVtSlice hij

theorem card_leftVertices_ge_div_three_mul (n k : ℕ) (δ : ℝ)
    (hn : 1 ≤ n) (hslice : numTopSlices n δ ≤ 2 * n + 1) :
    ((numTopSlices n δ : ℝ) / (3 * (n : ℝ))) * (#(fixedSizeSubsets (2 * n) k) : ℝ) ≤
      (#(leftVertices n k δ) : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  have h2n1_pos : (0 : ℝ) < 2 * (n : ℝ) + 1 := by positivity
  have hnat := nat_mul_sum_card_sortedVtSlice_ge n k (numTopSlices n δ) hslice
  rw [← card_leftVertices_eq_sum] at hnat
  have hreal :
      (numTopSlices n δ : ℝ) * (#(fixedSizeSubsets (2 * n) k) : ℝ) ≤
        (2 * (n : ℝ) + 1) * (#(leftVertices n k δ) : ℝ) := by
    exact_mod_cast hnat
  have hmid :
      ((numTopSlices n δ : ℝ) / (2 * (n : ℝ) + 1)) * (#(fixedSizeSubsets (2 * n) k) : ℝ) ≤
        (#(leftVertices n k δ) : ℝ) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ h2n1_pos]
    linarith
  refine le_trans ?_ hmid
  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
  refine div_le_div_of_nonneg_left (Nat.cast_nonneg _) h2n1_pos ?_
  have hn_real : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  linarith

theorem card_leftVertices_ge (n k : ℕ) (δ : ℝ)
    (hn : 1 ≤ n) (hslice : numTopSlices n δ ≤ 2 * n + 1) :
    ((4 : ℝ) / 3) * δ * (#(fixedSizeSubsets (2 * n) k) : ℝ) ≤
      (#(leftVertices n k δ) : ℝ) := by
  refine le_trans ?_ (card_leftVertices_ge_div_three_mul n k δ hn hslice)
  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  have h3n_pos : (0 : ℝ) < 3 * (n : ℝ) := by positivity
  rw [numTopSlices, Nat.cast_mul, Nat.cast_ofNat]
  have hceil : δ * (n : ℝ) ≤ (⌈δ * (n : ℝ)⌉₊ : ℝ) := Nat.le_ceil (δ * (n : ℝ))
  rw [le_div_iff₀ h3n_pos]
  nlinarith

/-- The set $M(v) = \{v' \in V_1 : v' \prec v\}$ of candidate left neighbors of `v` in $V_1$. -/
noncomputable def candidateLeftNeighbors (n k : ℕ) (δ : ℝ)
    (v : Finset (Fin (2 * n))) : Finset (Finset (Fin (2 * n))) :=
  (leftVertices n k δ).filter fun v' ↦ Covers v' v

theorem candidateLeftNeighbors_def (n k : ℕ) (δ : ℝ) (v : Finset (Fin (2 * n))) :
    candidateLeftNeighbors n k δ v = (leftVertices n k δ).filter (fun v' ↦ Covers v' v) :=
  rfl

@[simp, grind =]
theorem mem_candidateLeftNeighbors_iff {n k : ℕ} {δ : ℝ}
    {v v' : Finset (Fin (2 * n))} :
    v' ∈ candidateLeftNeighbors n k δ v ↔ v' ∈ leftVertices n k δ ∧ Covers v' v :=
  Finset.mem_filter

theorem candidateLeftNeighbors_subset_leftVertices (n k : ℕ) (δ : ℝ)
    (v : Finset (Fin (2 * n))) :
    candidateLeftNeighbors n k δ v ⊆ leftVertices n k δ :=
  Finset.filter_subset _ _

/-- By the unique neighborhood property of VT codes, every `v` is covered by at most one element
in each of the `4⌈δn⌉` top VT code slices making up $V_1$, so
$|M(v)| \le 4\lceil \delta n \rceil$. -/
theorem card_candidateLeftNeighbors_le (n k : ℕ) (δ : ℝ) (v : Finset (Fin (2 * n))) :
    #(candidateLeftNeighbors n k δ v) ≤ numTopSlices n δ := by
  let I : Finset (Fin (2 * n + 1)) :=
    Finset.univ.filter fun i : Fin (2 * n + 1) ↦ i.1 < numTopSlices n δ
  have hEq :
      candidateLeftNeighbors n k δ v =
        I.biUnion fun i ↦ (sortedVtSlice n k i).filter (fun v' ↦ Covers v' v) := by
    ext v'
    simp only [candidateLeftNeighbors, leftVertices, I, Finset.mem_filter, Finset.mem_biUnion,
      Finset.mem_univ, true_and]
    grind
  rw [hEq]
  calc
    #(I.biUnion fun i ↦ (sortedVtSlice n k i).filter (fun v' ↦ Covers v' v))
        ≤ ∑ i ∈ I, #((sortedVtSlice n k i).filter (fun v' ↦ Covers v' v)) :=
          Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ I, 1 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          calc
            #((sortedVtSlice n k i).filter (fun v' ↦ Covers v' v))
                ≤ #((vtCode (2 * n) (vtSliceSortPerm n k i).1).filter (fun v' ↦ Covers v' v)) :=
                  Finset.card_le_card
                    (Finset.filter_subset_filter _ (sortedVtSlice_subset_vtCode n k i))
            _ ≤ 1 := card_filter_covers_vtCode_le_one (2 * n) (vtSliceSortPerm n k i).1 v
    _ = #I := by simp
    _ ≤ numTopSlices n δ := card_filter_val_lt_le (2 * n + 1) (numTopSlices n δ)

/-- The set $Q(v') = \{v \in \mathcal{S}_{k+1} : v' \prec v\}$ of candidate right neighbors of
`v'` in $V_2 = \mathcal{S}_{k+1}$. -/
def candidateRightNeighbors (n k : ℕ)
    (v' : Finset (Fin (2 * n))) : Finset (Finset (Fin (2 * n))) :=
  (rightVertices n k).filter fun v ↦ Covers v' v

theorem candidateRightNeighbors_def (n k : ℕ) (v' : Finset (Fin (2 * n))) :
    candidateRightNeighbors n k v' = (rightVertices n k).filter (fun v ↦ Covers v' v) :=
  rfl

@[simp, grind =]
theorem mem_candidateRightNeighbors_iff {n k : ℕ} {v' v : Finset (Fin (2 * n))} :
    v ∈ candidateRightNeighbors n k v' ↔ v ∈ rightVertices n k ∧ Covers v' v :=
  Finset.mem_filter

theorem candidateRightNeighbors_subset_rightVertices (n k : ℕ)
    (v' : Finset (Fin (2 * n))) :
    candidateRightNeighbors n k v' ⊆ rightVertices n k :=
  Finset.filter_subset _ _

/-- Each `k`-element subset `v' ∈ S_k([2n])` is covered by exactly `2n - k` subsets
`v ∈ S_{k+1}([2n])`, obtained by inserting any of the `2n - k` elements `i ∉ v'`. -/
theorem card_candidateRightNeighbors {n k : ℕ} {v' : Finset (Fin (2 * n))}
    (hv' : v' ∈ fixedSizeSubsets (2 * n) k) :
    #(candidateRightNeighbors n k v') = 2 * n - k := by
  rw [mem_fixedSizeSubsets_iff] at hv'
  have hbij :
      #((Finset.univ : Finset (Fin (2 * n))) \ v') = #(candidateRightNeighbors n k v') := by
    refine Finset.card_bij (fun i _ ↦ insert i v') ?_ ?_ ?_
    · intro i hi
      have hi' : i ∉ v' := (Finset.mem_sdiff.mp hi).2
      rw [mem_candidateRightNeighbors_iff, mem_rightVertices_iff,
        Finset.card_insert_of_notMem hi', hv']
      exact ⟨rfl, covers_insert_iff hi'⟩
    · intro i₁ hi₁ i₂ _ hEq
      have hi₁' : i₁ ∉ v' := (Finset.mem_sdiff.mp hi₁).2
      have hmem : i₁ ∈ insert i₂ v' := hEq ▸ Finset.mem_insert_self i₁ v'
      rcases Finset.mem_insert.mp hmem with rfl | hmem'
      · rfl
      · exact False.elim (hi₁' hmem')
    · intro v hv
      rw [mem_candidateRightNeighbors_iff] at hv
      rcases hv.2 with ⟨i, hiv, rfl⟩
      refine ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, Finset.notMem_erase i v⟩, ?_⟩
      exact Finset.insert_erase hiv
  rw [← hbij, Finset.card_sdiff_of_subset (Finset.subset_univ v'), Finset.card_fin, hv']

theorem card_candidateRightNeighbors_ge {n k : ℕ} {v' : Finset (Fin (2 * n))}
    (hv' : v' ∈ fixedSizeSubsets (2 * n) k) (hkn : k ≤ n) :
    n ≤ #(candidateRightNeighbors n k v') := by
  rw [card_candidateRightNeighbors hv']
  omega

/-! ### Section 3.4: Existence of the Matching Bipartite Graph $G = (V_1, V_2, E)$ -/

/-- Absolute constant $c_1 = 2$ bounding the sample size condition $\delta > c_1 d / n$. -/
def c₁Const : ℝ := 2

/-- Absolute constant $c_2 = 1 / 600$ bounding the confidence parameter $\delta < c_2$. -/
noncomputable def c₂Const : ℝ := 1 / 600

/-- Absolute constant $c_3 = 1 / 16$ in the lower bound of the main result. -/
noncomputable def c₃Const : ℝ := 1 / 16

/-- Bipartite graph $G = (V_1, V_2, E)$ between $V_1 = \mathrm{leftVertices}\;n\;k\;\delta$ and
$V_2 = \mathrm{rightVertices}\;n\;k$, specified by assigning to each right vertex $v \in V_2$ its
chosen neighbor set $N(v) \subseteq M(v) \subseteq V_1$. -/
structure MatchingBipartiteGraph (n k : ℕ) (δ : ℝ) where
  /-- For each `v ∈ V₂ = rightVertices n k`, the chosen subset `N(v) ⊆ M(v) ⊆ V₁` of neighbors. -/
  rightNgh : Finset (Fin (2 * n)) → Finset (Finset (Fin (2 * n)))
  /-- Every chosen neighbor of `v ∈ V₂` belongs to `candidateLeftNeighbors n k δ v`. -/
  rightNgh_subset : ∀ v ∈ rightVertices n k, rightNgh v ⊆ candidateLeftNeighbors n k δ v

namespace MatchingBipartiteGraph

/-- The neighbor set $N(v') = \{v \in V_2 : v' \in N(v)\}$ of a left vertex $v' \in V_1$ in the
bipartite graph `G`. -/
def leftNgh {n k : ℕ} {δ : ℝ} (G : MatchingBipartiteGraph n k δ)
    (v' : Finset (Fin (2 * n))) : Finset (Finset (Fin (2 * n))) :=
  (rightVertices n k).filter fun v ↦ v' ∈ G.rightNgh v

theorem leftNgh_def {n k : ℕ} {δ : ℝ} (G : MatchingBipartiteGraph n k δ)
    (v' : Finset (Fin (2 * n))) :
    G.leftNgh v' = (rightVertices n k).filter (fun v ↦ v' ∈ G.rightNgh v) :=
  rfl

@[simp, grind =]
theorem mem_leftNgh_iff {n k : ℕ} {δ : ℝ} (G : MatchingBipartiteGraph n k δ)
    {v' v : Finset (Fin (2 * n))} (hv : v ∈ rightVertices n k) :
    v ∈ G.leftNgh v' ↔ v' ∈ G.rightNgh v := by
  simp [leftNgh, hv]

theorem leftNgh_subset_candidateRightNeighbors {n k : ℕ} {δ : ℝ}
    (G : MatchingBipartiteGraph n k δ) (v' : Finset (Fin (2 * n))) :
    G.leftNgh v' ⊆ candidateRightNeighbors n k v' := by
  intro v hv
  rw [leftNgh, Finset.mem_filter] at hv
  rw [mem_candidateRightNeighbors_iff]
  refine ⟨hv.1, ?_⟩
  have hmem := G.rightNgh_subset v hv.1 hv.2
  exact (mem_candidateLeftNeighbors_iff.mp hmem).2

theorem leftNgh_eq_filter_candidateRightNeighbors {n k : ℕ} {δ : ℝ}
    (G : MatchingBipartiteGraph n k δ) (v' : Finset (Fin (2 * n))) :
    G.leftNgh v' = (candidateRightNeighbors n k v').filter (fun v ↦ v' ∈ G.rightNgh v) := by
  ext v
  simp only [leftNgh, candidateRightNeighbors, Finset.mem_filter]
  constructor
  · rintro ⟨hv, hmem⟩
    exact ⟨⟨hv, (mem_candidateLeftNeighbors_iff.mp (G.rightNgh_subset v hv hmem)).2⟩, hmem⟩
  · rintro ⟨⟨hv, _⟩, hmem⟩
    exact ⟨hv, hmem⟩

end MatchingBipartiteGraph

export MatchingBipartiteGraph (leftNgh leftNgh_def mem_leftNgh_iff
  leftNgh_subset_candidateRightNeighbors leftNgh_eq_filter_candidateRightNeighbors)

/-! #### Combinatorial Moment Lemmas on Fixed-Size Subsets and Finite Product Spaces -/

private theorem card_filter_mem_powersetCard_succ {α : Type*} [DecidableEq α]
    (M : Finset α) {x : α} (hx : x ∈ M) (ℓ : ℕ) :
    #((M.powersetCard (ℓ + 1)).filter fun A ↦ x ∈ A) = #((M.erase x).powersetCard ℓ) := by
  refine Finset.card_bij (fun A _ ↦ A.erase x) ?_ ?_ ?_
  · intro A hA
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hA
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.erase_subset_erase x hA.1.1, ?_⟩
    have hcard := Finset.card_erase_add_one hA.2
    omega
  · intro A₁ hA₁ A₂ hA₂ hEq
    rw [Finset.mem_filter] at hA₁ hA₂
    rw [← Finset.insert_erase hA₁.2, ← Finset.insert_erase hA₂.2, hEq]
  · intro B hB
    rw [Finset.mem_powersetCard] at hB
    have hxB : x ∉ B := fun h ↦ Finset.notMem_erase x M (hB.1 h)
    refine ⟨insert x B, ?_, Finset.erase_insert hxB⟩
    rw [Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨Finset.insert_subset_iff.mpr ⟨hx, hB.1.trans (Finset.erase_subset x M)⟩, ?_⟩,
      Finset.mem_insert_self x B⟩
    rw [Finset.card_insert_of_notMem hxB, hB.2]

private theorem card_filter_mem_powersetCard_mul {α : Type*} [DecidableEq α]
    (M : Finset α) {x : α} (hx : x ∈ M) (ℓ : ℕ) :
    #((M.powersetCard ℓ).filter fun A ↦ x ∈ A) * #M = ℓ * #(M.powersetCard ℓ) := by
  rcases ℓ with _ | ℓ
  · simp
  · rw [card_filter_mem_powersetCard_succ M hx ℓ, Finset.card_powersetCard,
      Finset.card_powersetCard]
    have hcardM : #(M.erase x) + 1 = #M := Finset.card_erase_add_one hx
    have hchoose := Nat.add_one_mul_choose_eq (#(M.erase x)) ℓ
    rw [hcardM] at hchoose
    linarith

private theorem sum_indicator_powersetCard {α : Type*} [DecidableEq α]
    (M : Finset α) {x : α} (hx : x ∈ M) (ℓ : ℕ) :
    ∑ A ∈ M.powersetCard ℓ, (if x ∈ A then (1 : ℝ) else 0) =
      ((ℓ : ℝ) / (#M : ℝ)) * (#(M.powersetCard ℓ) : ℝ) := by
  have hM_pos : (0 : ℝ) < (#M : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨x, hx⟩)
  have hmul :
      ((#((M.powersetCard ℓ).filter fun A ↦ x ∈ A) : ℝ)) * (#M : ℝ) =
        (ℓ : ℝ) * (#(M.powersetCard ℓ) : ℝ) := by
    exact_mod_cast card_filter_mem_powersetCard_mul M hx ℓ
  have hsum :
      ∑ A ∈ M.powersetCard ℓ, (if x ∈ A then (1 : ℝ) else 0) =
        (#((M.powersetCard ℓ).filter fun A ↦ x ∈ A) : ℝ) := by
    simp [Finset.sum_boole]
  rw [hsum, div_mul_eq_mul_div, eq_div_iff (ne_of_gt hM_pos)]
  exact hmul

private theorem sum_centered_powersetCard_eq_zero {α : Type*} [DecidableEq α]
    (M : Finset α) {x : α} (hx : x ∈ M) (ℓ : ℕ) :
    ∑ A ∈ M.powersetCard ℓ, ((if x ∈ A then (1 : ℝ) else 0) - (ℓ : ℝ) / (#M : ℝ)) = 0 := by
  rw [Finset.sum_sub_distrib, sum_indicator_powersetCard M hx ℓ, Finset.sum_const, nsmul_eq_mul,
    mul_comm]
  ring

private theorem sum_sq_centered_powersetCard_le {α : Type*} [DecidableEq α]
    (M : Finset α) {x : α} (hx : x ∈ M) (ℓ : ℕ) :
    ∑ A ∈ M.powersetCard ℓ, ((if x ∈ A then (1 : ℝ) else 0) - (ℓ : ℝ) / (#M : ℝ)) ^ 2 ≤
      ((ℓ : ℝ) / (#M : ℝ)) * (#(M.powersetCard ℓ) : ℝ) := by
  set p : ℝ := (ℓ : ℝ) / (#M : ℝ)
  have hpoint :
      ∀ A : Finset α,
        ((if x ∈ A then (1 : ℝ) else 0) - p) ^ 2 =
          (if x ∈ A then (1 : ℝ) else 0) * (1 - 2 * p) + p ^ 2 := by
    intro A
    by_cases hxA : x ∈ A
    · simp [hxA]
      ring
    · simp [hxA]
  have hsum_eq :
      ∑ A ∈ M.powersetCard ℓ, ((if x ∈ A then (1 : ℝ) else 0) - p) ^ 2 =
        p * (1 - p) * (#(M.powersetCard ℓ) : ℝ) := by
    calc
      ∑ A ∈ M.powersetCard ℓ, ((if x ∈ A then (1 : ℝ) else 0) - p) ^ 2
          = ∑ A ∈ M.powersetCard ℓ,
              ((if x ∈ A then (1 : ℝ) else 0) * (1 - 2 * p) + p ^ 2) := by
            refine Finset.sum_congr rfl fun A _ ↦ hpoint A
      _ = (∑ A ∈ M.powersetCard ℓ, (if x ∈ A then (1 : ℝ) else 0)) * (1 - 2 * p) +
            (#(M.powersetCard ℓ) : ℝ) * p ^ 2 := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
      _ = (p * (#(M.powersetCard ℓ) : ℝ)) * (1 - 2 * p) +
            (#(M.powersetCard ℓ) : ℝ) * p ^ 2 := by
            rw [sum_indicator_powersetCard M hx ℓ]
      _ = p * (1 - p) * (#(M.powersetCard ℓ) : ℝ) := by ring
  rw [hsum_eq]
  have hcard_nonneg : (0 : ℝ) ≤ (#(M.powersetCard ℓ) : ℝ) := Nat.cast_nonneg _
  nlinarith [hcard_nonneg, sq_nonneg p]

private theorem sum_filter_piFinset_eq_of_update {ι β : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq β] (Ω : ι → Finset β) (i : ι) {a b : β} (ha : a ∈ Ω i) (hb : b ∈ Ω i)
    (ψ : (ι → β) → ℝ) (hψ : ∀ ω : ι → β, ψ (Function.update ω i b) = ψ ω) :
    ∑ ω ∈ (Fintype.piFinset Ω).filter (fun ω ↦ ω i = a), ψ ω =
      ∑ ω ∈ (Fintype.piFinset Ω).filter (fun ω ↦ ω i = b), ψ ω := by
  refine Finset.sum_bij (fun ω _ ↦ Function.update ω i b) ?_ ?_ ?_ ?_
  · intro ω hω
    rw [Finset.mem_filter, Fintype.mem_piFinset] at hω ⊢
    refine ⟨fun j ↦ ?_, Function.update_self i b ω⟩
    by_cases hji : j = i
    · subst hji
      simpa using hb
    · simpa [hji] using hω.1 j
  · intro ω₁ hω₁ ω₂ hω₂ hEq
    rw [Finset.mem_filter] at hω₁ hω₂
    ext j
    by_cases hji : j = i
    · subst hji
      exact hω₁.2.trans hω₂.2.symm
    · have h := congr_fun hEq j
      simpa [hji] using h
  · intro ω hω
    rw [Finset.mem_filter, Fintype.mem_piFinset] at hω
    refine ⟨Function.update ω i a, ?_, ?_⟩
    · rw [Finset.mem_filter, Fintype.mem_piFinset]
      refine ⟨fun j ↦ ?_, Function.update_self i a ω⟩
      by_cases hji : j = i
      · subst hji
        simpa using ha
      · simpa [hji] using hω.1 j
    · ext j
      by_cases hji : j = i
      · subst hji
        simpa using hω.2.symm
      · simp [hji]
  · intro ω _
    exact (hψ ω).symm

private theorem sum_piFinset_mul_of_update {ι β : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq β] (Ω : ι → Finset β) (i : ι) {a₀ : β} (ha₀ : a₀ ∈ Ω i)
    (φ : β → ℝ) (ψ : (ι → β) → ℝ)
    (hψ : ∀ ω : ι → β, ∀ b ∈ Ω i, ψ (Function.update ω i b) = ψ ω) :
    ∑ ω ∈ Fintype.piFinset Ω, φ (ω i) * ψ ω =
      (∑ a ∈ Ω i, φ a) *
        (∑ ω ∈ (Fintype.piFinset Ω).filter (fun ω ↦ ω i = a₀), ψ ω) := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun ω ↦ ω i)
    (fun ω hω ↦ Fintype.mem_piFinset.mp hω i)]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have hcong :
      ∑ ω ∈ (Fintype.piFinset Ω).filter (fun ω ↦ ω i = a), φ (ω i) * ψ ω =
        φ a * ∑ ω ∈ (Fintype.piFinset Ω).filter (fun ω ↦ ω i = a), ψ ω := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω hω ↦ ?_
    rw [(Finset.mem_filter.mp hω).2]
  rw [hcong, sum_filter_piFinset_eq_of_update Ω i ha ha₀ ψ (fun ω ↦ hψ ω a₀ ha₀)]

private theorem card_piFinset_eq_mul_filter {ι β : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq β] (Ω : ι → Finset β) (i : ι) {a₀ : β} (ha₀ : a₀ ∈ Ω i) :
    (#(Fintype.piFinset Ω) : ℝ) =
      (#(Ω i) : ℝ) * (#((Fintype.piFinset Ω).filter (fun ω ↦ ω i = a₀)) : ℝ) := by
  have h := sum_piFinset_mul_of_update Ω i ha₀ (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ))
    (fun _ _ _ ↦ rfl)
  simpa using h

private theorem sum_piFinset_coord_le {ι β : Type*} [Fintype ι] [DecidableEq ι]
    (Ω : ι → Finset β) (i : ι) (hΩi : (Ω i).Nonempty)
    (φ : β → ℝ) (c : ℝ) (hφ : ∑ a ∈ Ω i, φ a ≤ c * (#(Ω i) : ℝ)) :
    ∑ ω ∈ Fintype.piFinset Ω, φ (ω i) ≤ c * (#(Fintype.piFinset Ω) : ℝ) := by
  classical
  rcases hΩi with ⟨a₀, ha₀⟩
  have h := sum_piFinset_mul_of_update Ω i ha₀ φ (fun _ ↦ (1 : ℝ)) (fun _ _ _ ↦ rfl)
  simp only [mul_one, Finset.sum_const, nsmul_eq_mul] at h
  rw [h, card_piFinset_eq_mul_filter Ω i ha₀, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hφ (Nat.cast_nonneg _)

private theorem sum_piFinset_mul_coord_eq_zero {ι β : Type*} [Fintype ι] [DecidableEq ι]
    (Ω : ι → Finset β) {i j : ι} (hij : i ≠ j) (hΩi : (Ω i).Nonempty)
    (φ₁ φ₂ : β → ℝ) (hφ₁ : ∑ a ∈ Ω i, φ₁ a = 0) :
    ∑ ω ∈ Fintype.piFinset Ω, φ₁ (ω i) * φ₂ (ω j) = 0 := by
  classical
  rcases hΩi with ⟨a₀, ha₀⟩
  have h := sum_piFinset_mul_of_update Ω i ha₀ φ₁ (fun ω ↦ φ₂ (ω j)) (fun ω b _ ↦ by
    simp [hij.symm])
  rw [h, hφ₁, zero_mul]

private theorem sum_piFinset_sq_sum_le {ι β : Type*} [Fintype ι] [DecidableEq ι]
    (Ω : ι → Finset β) (Q : Finset ι) (hΩ : ∀ i ∈ Q, (Ω i).Nonempty)
    (X : ι → β → ℝ) (p : ι → ℝ)
    (hmean : ∀ i ∈ Q, ∑ a ∈ Ω i, X i a = 0)
    (hvar : ∀ i ∈ Q, ∑ a ∈ Ω i, (X i a) ^ 2 ≤ p i * (#(Ω i) : ℝ)) :
    ∑ ω ∈ Fintype.piFinset Ω, (∑ i ∈ Q, X i (ω i)) ^ 2 ≤
      (∑ i ∈ Q, p i) * (#(Fintype.piFinset Ω) : ℝ) := by
  have hexpand :
      ∑ ω ∈ Fintype.piFinset Ω, (∑ i ∈ Q, X i (ω i)) ^ 2 =
        ∑ i ∈ Q, ∑ j ∈ Q, ∑ ω ∈ Fintype.piFinset Ω, X i (ω i) * X j (ω j) := by
    calc
      ∑ ω ∈ Fintype.piFinset Ω, (∑ i ∈ Q, X i (ω i)) ^ 2
          = ∑ ω ∈ Fintype.piFinset Ω, ∑ i ∈ Q, ∑ j ∈ Q, X i (ω i) * X j (ω j) := by
            refine Finset.sum_congr rfl fun ω _ ↦ ?_
            rw [sq, Finset.sum_mul_sum]
      _ = ∑ i ∈ Q, ∑ j ∈ Q, ∑ ω ∈ Fintype.piFinset Ω, X i (ω i) * X j (ω j) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
  rw [hexpand, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hinner :
      ∑ j ∈ Q, ∑ ω ∈ Fintype.piFinset Ω, X i (ω i) * X j (ω j) =
        ∑ ω ∈ Fintype.piFinset Ω, X i (ω i) * X i (ω i) := by
    rw [← Finset.sum_singleton (f := fun j ↦ ∑ ω ∈ Fintype.piFinset Ω, X i (ω i) * X j (ω j)) i]
    refine (Finset.sum_subset (Finset.singleton_subset_iff.mpr hi) ?_).symm
    intro j _ hji
    rw [Finset.mem_singleton] at hji
    exact sum_piFinset_mul_coord_eq_zero Ω (Ne.symm hji) (hΩ i hi) (X i) (X j) (hmean i hi)
  rw [hinner]
  have hsq :
      (∑ ω ∈ Fintype.piFinset Ω, X i (ω i) * X i (ω i)) =
        ∑ ω ∈ Fintype.piFinset Ω, (X i (ω i)) ^ 2 := by
    refine Finset.sum_congr rfl fun ω _ ↦ (sq (X i (ω i))).symm
  rw [hsq]
  exact sum_piFinset_coord_le Ω i (hΩ i hi) (fun a ↦ (X i a) ^ 2) (p i) (hvar i hi)

/-! #### Existence of the Matching Bipartite Graph -/

/-- Existence of a bipartite graph $G = (V_1, V_2, E)$ between
$V_1 = \mathrm{leftVertices}\;n\;k\;\delta$ and $V_2 = \mathrm{rightVertices}\;n\;k$ such that
every right vertex $v \in V_2$ has degree $|N(v)| \le d$ and at least $\frac{3}{4} |V_1|$ left
vertices $v' \in V_1$ have degree $|N(v')| \ge \frac{d}{8\delta}$. -/
theorem exists_matchingBipartiteGraph {n k d : ℕ} {δ : ℝ}
    (hd : 1 ≤ d) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hδ_low : c₁Const * (d : ℝ) / (n : ℝ) < δ) (hδ_high : δ < c₂Const) :
    ∃ G : MatchingBipartiteGraph n k δ,
      (∀ v ∈ rightVertices n k, #(G.rightNgh v) ≤ d) ∧
      ((3 : ℝ) / 4) * (#(leftVertices n k δ) : ℝ) ≤
        (#((leftVertices n k δ).filter fun v' ↦
          (d : ℝ) / (8 * δ) ≤ (#(G.leftNgh v') : ℝ)) : ℝ) := by
  have hn1 : 1 ≤ n := le_trans hk1 hkn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn1)
  have hd_real : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  rw [c₁Const] at hδ_low
  rw [c₂Const] at hδ_high
  have h2d_lt_δn : 2 * (d : ℝ) < δ * (n : ℝ) := (div_lt_iff₀ hn_pos).mp hδ_low
  have hδ_pos : 0 < δ := by
    have : (0 : ℝ) < 2 * (d : ℝ) / (n : ℝ) := by positivity
    linarith
  have hnumTop_le : (numTopSlices n δ : ℝ) ≤ 6 * δ * (n : ℝ) := by
    rw [numTopSlices, Nat.cast_mul, Nat.cast_ofNat]
    have hceil_lt : (⌈δ * (n : ℝ)⌉₊ : ℝ) < δ * (n : ℝ) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    linarith
  -- Construct the finite probability space `piΩ = Fintype.piFinset Ω`
  let M : Finset (Fin (2 * n)) → Finset (Finset (Fin (2 * n))) :=
    candidateLeftNeighbors n k δ
  let ℓ : Finset (Fin (2 * n)) → ℕ := fun v ↦ min d #(M v)
  let Ω : Finset (Fin (2 * n)) → Finset (Finset (Finset (Fin (2 * n)))) :=
    fun v ↦ (M v).powersetCard (ℓ v)
  let piΩ : Finset (Finset (Fin (2 * n)) → Finset (Finset (Fin (2 * n)))) :=
    Fintype.piFinset Ω
  have hΩ_nonempty : ∀ v : Finset (Fin (2 * n)), (Ω v).Nonempty := by
    intro v
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hcard : #(Ω v) = 0 := by rw [hemp, Finset.card_empty]
    rw [Finset.card_powersetCard] at hcard
    have hpos : 0 < (#(M v)).choose (ℓ v) := Nat.choose_pos (Nat.min_le_right d #(M v))
    omega
  have hpiΩ_nonempty : piΩ.Nonempty := Fintype.piFinset_nonempty.mpr hΩ_nonempty
  have hpiΩ_pos : (0 : ℝ) < (#piΩ : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hpiΩ_nonempty)
  -- Each `ω ∈ piΩ` defines a valid `MatchingBipartiteGraph n k δ` with right degrees `≤ d`
  have hω_sub :
      ∀ ω ∈ piΩ, ∀ v ∈ rightVertices n k, ω v ⊆ candidateLeftNeighbors n k δ v := by
    intro ω hω v _
    exact (Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp hω v)).1
  have hω_card :
      ∀ ω ∈ piΩ, ∀ v ∈ rightVertices n k, #(ω v) ≤ d := by
    intro ω hω v _
    have hcard := (Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp hω v)).2
    rw [hcard]
    exact Nat.min_le_left d #(M v)
  let p : Finset (Fin (2 * n)) → ℝ := fun v ↦ (ℓ v : ℝ) / (#(M v) : ℝ)
  let Q : Finset (Fin (2 * n)) → Finset (Finset (Fin (2 * n))) :=
    candidateRightNeighbors n k
  let deg : Finset (Fin (2 * n)) →
      (Finset (Fin (2 * n)) → Finset (Finset (Fin (2 * n)))) → ℝ :=
    fun v' ω ↦ ∑ v ∈ Q v', (if v' ∈ ω v then (1 : ℝ) else 0)
  have hdeg_eq :
      ∀ (ω : Finset (Fin (2 * n)) → Finset (Finset (Fin (2 * n)))) (hω : ω ∈ piΩ)
        (v' : Finset (Fin (2 * n))),
        (#((⟨ω, hω_sub ω hω⟩ : MatchingBipartiteGraph n k δ).leftNgh v') : ℝ) = deg v' ω := by
    intro ω hω v'
    rw [leftNgh_eq_filter_candidateRightNeighbors]
    dsimp [deg, Q]
    simp [Finset.sum_boole]
  -- Lower bound on `p v` whenever `v' ∈ M v`
  have hp_ge :
      ∀ {v' v : Finset (Fin (2 * n))}, v' ∈ M v → (d : ℝ) / (6 * δ * (n : ℝ)) ≤ p v := by
    intro v' v hv'
    have hMv_pos : (0 : ℝ) < (#(M v) : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨v', hv'⟩)
    have hMv_le : (#(M v) : ℝ) ≤ 6 * δ * (n : ℝ) := by
      have h1 : (#(M v) : ℝ) ≤ (numTopSlices n δ : ℝ) := by
        exact_mod_cast card_candidateLeftNeighbors_le n k δ v
      linarith
    dsimp [p, ℓ]
    by_cases hdM : d ≤ #(M v)
    · rw [Nat.min_eq_left hdM]
      exact div_le_div_of_nonneg_left (by positivity) hMv_pos hMv_le
    · rw [Nat.min_eq_right (Nat.le_of_not_le hdM), div_self (ne_of_gt hMv_pos)]
      rw [div_le_iff₀ (by positivity)]
      linarith
  -- Pointwise Chebyshev bound for each `v' ∈ leftVertices n k δ`
  have hchebyshev :
      ∀ v' ∈ leftVertices n k δ,
        ((3 : ℝ) / 4) * (#piΩ : ℝ) ≤
          ∑ ω ∈ piΩ, (if (d : ℝ) / (8 * δ) ≤ deg v' ω then (1 : ℝ) else 0) := by
    intro v' hv'
    let μ : ℝ := ∑ v ∈ Q v', p v
    have hv'_mem_Qv : ∀ v ∈ Q v', v' ∈ M v := by
      intro v hv
      rw [mem_candidateRightNeighbors_iff] at hv
      exact mem_candidateLeftNeighbors_iff.mpr ⟨hv', hv.2⟩
    have hQ_card : (n : ℝ) ≤ (#(Q v') : ℝ) := by
      exact_mod_cast card_candidateRightNeighbors_ge
        (leftVertices_subset_fixedSizeSubsets n k δ hv') hkn
    have hμ_ge : (d : ℝ) / (6 * δ) ≤ μ := by
      have hsum_ge :
          (#(Q v') : ℝ) * ((d : ℝ) / (6 * δ * (n : ℝ))) ≤ μ := by
        calc
          (#(Q v') : ℝ) * ((d : ℝ) / (6 * δ * (n : ℝ)))
              = ∑ _v ∈ Q v', (d : ℝ) / (6 * δ * (n : ℝ)) := by
                rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ v ∈ Q v', p v :=
                Finset.sum_le_sum fun v hv ↦ hp_ge (hv'_mem_Qv v hv)
      have hn_step :
          (n : ℝ) * ((d : ℝ) / (6 * δ * (n : ℝ))) ≤
            (#(Q v') : ℝ) * ((d : ℝ) / (6 * δ * (n : ℝ))) :=
        mul_le_mul_of_nonneg_right hQ_card (by positivity)
      have hcancel : (n : ℝ) * ((d : ℝ) / (6 * δ * (n : ℝ))) = (d : ℝ) / (6 * δ) := by
        have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
        field_simp [hn_ne]
      linarith
    have hμ_ge_64 : 64 ≤ μ := by
      have h600 : 100 ≤ (d : ℝ) / (6 * δ) := by
        rw [le_div_iff₀ (by positivity)]
        nlinarith
      linarith
    have hμ_pos : 0 < μ := by linarith
    -- Variance bound via `sum_piFinset_sq_sum_le`
    let X : Finset (Fin (2 * n)) → Finset (Finset (Fin (2 * n))) → ℝ :=
      fun v A ↦ (if v' ∈ A then (1 : ℝ) else 0) - p v
    have hdeg_sub_μ :
        ∀ ω : Finset (Fin (2 * n)) → Finset (Finset (Fin (2 * n))),
          deg v' ω - μ = ∑ v ∈ Q v', X v (ω v) := by
      intro ω
      dsimp [deg, μ, X]
      rw [Finset.sum_sub_distrib]
    have hvar_sum :
        ∑ ω ∈ piΩ, (deg v' ω - μ) ^ 2 ≤ μ * (#piΩ : ℝ) := by
      have h1 :
          ∑ ω ∈ piΩ, (deg v' ω - μ) ^ 2 =
            ∑ ω ∈ piΩ, (∑ v ∈ Q v', X v (ω v)) ^ 2 := by
        refine Finset.sum_congr rfl fun ω _ ↦ by rw [hdeg_sub_μ ω]
      rw [h1]
      refine sum_piFinset_sq_sum_le Ω (Q v') (fun v _ ↦ hΩ_nonempty v) X p ?_ ?_
      · intro v hv
        exact sum_centered_powersetCard_eq_zero (M v) (hv'_mem_Qv v hv) (ℓ v)
      · intro v hv
        exact sum_sq_centered_powersetCard_le (M v) (hv'_mem_Qv v hv) (ℓ v)
    -- Bound the bad event `deg v' ω < d / (8 * δ)`
    let piΩ_good := piΩ.filter fun ω ↦ (d : ℝ) / (8 * δ) ≤ deg v' ω
    let piΩ_bad := piΩ.filter fun ω ↦ ¬ (d : ℝ) / (8 * δ) ≤ deg v' ω
    have hgood_add_bad : (#piΩ_good : ℝ) + (#piΩ_bad : ℝ) = (#piΩ : ℝ) := by
      exact_mod_cast Finset.card_filter_add_card_filter_not
        (s := piΩ) (p := fun ω ↦ (d : ℝ) / (8 * δ) ≤ deg v' ω)
    have hbad_pointwise :
        ∀ ω ∈ piΩ_bad, 4 * μ ≤ (deg v' ω - μ) ^ 2 := by
      intro ω hω
      have hlt : deg v' ω < (d : ℝ) / (8 * δ) :=
        lt_of_not_ge (Finset.mem_filter.mp hω).2
      have hthresh : (d : ℝ) / (8 * δ) = ((3 : ℝ) / 4) * ((d : ℝ) / (6 * δ)) := by ring
      have hdeg_le : deg v' ω ≤ ((3 : ℝ) / 4) * μ := by linarith
      nlinarith
    have hbad_sum :
        (#piΩ_bad : ℝ) * (4 * μ) ≤ μ * (#piΩ : ℝ) := by
      calc
        (#piΩ_bad : ℝ) * (4 * μ)
            = ∑ _ω ∈ piΩ_bad, 4 * μ := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ ω ∈ piΩ_bad, (deg v' ω - μ) ^ 2 :=
              Finset.sum_le_sum hbad_pointwise
        _ ≤ ∑ ω ∈ piΩ, (deg v' ω - μ) ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                (fun ω _ _ ↦ sq_nonneg _)
        _ ≤ μ * (#piΩ : ℝ) := hvar_sum
    have hbad_le : 4 * (#piΩ_bad : ℝ) ≤ (#piΩ : ℝ) := by
      nlinarith
    have hgood_sum :
        ∑ ω ∈ piΩ, (if (d : ℝ) / (8 * δ) ≤ deg v' ω then (1 : ℝ) else 0) =
          (#piΩ_good : ℝ) := by
      simp [piΩ_good, Finset.sum_boole]
    rw [hgood_sum]
    linarith
  -- Average over `v' ∈ leftVertices n k δ` and swap the sums over `v'` and `ω ∈ piΩ`
  have hdouble :
      ((3 : ℝ) / 4) * (#(leftVertices n k δ) : ℝ) * (#piΩ : ℝ) ≤
        ∑ ω ∈ piΩ,
          ∑ v' ∈ leftVertices n k δ,
            (if (d : ℝ) / (8 * δ) ≤ deg v' ω then (1 : ℝ) else 0) := by
    calc
      ((3 : ℝ) / 4) * (#(leftVertices n k δ) : ℝ) * (#piΩ : ℝ)
          = ∑ _v' ∈ leftVertices n k δ, ((3 : ℝ) / 4) * (#piΩ : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            ring
      _ ≤ ∑ v' ∈ leftVertices n k δ,
            ∑ ω ∈ piΩ, (if (d : ℝ) / (8 * δ) ≤ deg v' ω then (1 : ℝ) else 0) :=
            Finset.sum_le_sum hchebyshev
      _ = ∑ ω ∈ piΩ,
            ∑ v' ∈ leftVertices n k δ,
              (if (d : ℝ) / (8 * δ) ≤ deg v' ω then (1 : ℝ) else 0) :=
            Finset.sum_comm
  -- Choose `ω ∈ piΩ` achieving at least the average
  have hexists_ω :
      ∃ ω ∈ piΩ,
        ((3 : ℝ) / 4) * (#(leftVertices n k δ) : ℝ) ≤
          ∑ v' ∈ leftVertices n k δ,
            (if (d : ℝ) / (8 * δ) ≤ deg v' ω then (1 : ℝ) else 0) := by
    by_contra hnot
    push Not at hnot
    have hlt :
        ∑ ω ∈ piΩ,
          ∑ v' ∈ leftVertices n k δ,
            (if (d : ℝ) / (8 * δ) ≤ deg v' ω then (1 : ℝ) else 0) <
        ∑ _ω ∈ piΩ, ((3 : ℝ) / 4) * (#(leftVertices n k δ) : ℝ) :=
      Finset.sum_lt_sum_of_nonempty hpiΩ_nonempty hnot
    rw [Finset.sum_const, nsmul_eq_mul] at hlt
    linarith
  rcases hexists_ω with ⟨ω, hω, hω_good⟩
  refine ⟨⟨ω, hω_sub ω hω⟩, hω_card ω hω, ?_⟩
  have hfilter_eq :
      ∑ v' ∈ leftVertices n k δ,
          (if (d : ℝ) / (8 * δ) ≤ deg v' ω then (1 : ℝ) else 0) =
        (#((leftVertices n k δ).filter fun v' ↦
          (d : ℝ) / (8 * δ) ≤
            (#((⟨ω, hω_sub ω hω⟩ : MatchingBipartiteGraph n k δ).leftNgh v') : ℝ)) : ℝ) := by
    simp only [hdeg_eq ω hω, Finset.sum_boole]
  rw [← hfilter_eq]
  exact hω_good

end Papers.arxiv_2212_09270

end
