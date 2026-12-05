module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noga Alon, Péter Frankl, "Turán graphs with
   bounded matching number", arXiv:2210.15076, https://arxiv.org/abs/2210.15076, DOI:
   https://doi.org/10.1016/j.jctb.2023.12.002. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Operations
public import Papers.arxiv_2210_15076.Defs

import Mathlib.Data.Fin.Tuple.Sort

/-!
# Zykov Symmetrization on the Tutte–Berge Barrier

This module formalizes the Zykov barrier-symmetrization and barrier $k$-partition arguments in the
first part of Section 2 (lines 110–214) of Noga Alon and Péter Frankl, *Turán graphs with bounded
matching number* (`arXiv:2210.15076`):

1. **Zykov vertex replacement (`SimpleGraph.replaceVertex`)**: clique-number monotonicity, exact
   edge-count balance for non-adjacent vertices, and strict edge increase under double replacement
   onto a common non-neighbor;
2. **Odd-component decompositions (`IsOddComponentDecomposition`)**: barrier-complement invariance,
   Tutte–Berge matching bound, index permutation invariance, and characterization of
   `SimpleGraph.IsTutteBergeOddDecomposition`;
3. **Barrier homogenization and antitone $k$-partition**: equal
   degrees and transitive non-adjacency on the barrier `B`, complete multipartiteness of
   `G.induce B`, neighborhood homogenization across `V`, and simultaneous barrier-class swapping so
   every odd component `A i` contains a vertex non-adjacent to the smallest barrier class
   `P ⟨k - 1, _⟩`.

## Main declarations

- **Zykov vertex replacement**: `cliqueNum_replaceVertex_le`,
  `card_edgeFinset_replaceVertex_add_degree`, `card_edgeFinset_lt_replaceVertex_replaceVertex`.
- **Odd-component decompositions**: `IsOddComponentDecomposition`,
  `isOddComponentDecomposition_def`, `isOddComponentDecomposition_iff`,
  `IsOddComponentDecomposition.card_pos`, `IsOddComponentDecomposition.card_add_sum_card`,
  `IsOddComponentDecomposition.oddComponentsCard_eq`,
  `IsOddComponentDecomposition.maxMatchingSize_le`,
  `IsOddComponentDecomposition.congr_of_adj_compl`, `IsOddComponentDecomposition.comp_equiv`,
  `isOddComponentDecomposition_of_isTutteBergeOddDecomposition`,
  `isTutteBergeOddDecomposition_iff_isOddComponentDecomposition`.
- **Barrier equivalence and antitone $k$-partition**:
  `degree_eq_of_not_adj_of_edge_maximal`, `not_adj_trans_of_edge_maximal`,
  `isCompleteMultipartite_induce_of_edge_maximal`, `exists_homogenized_barrier_of_edge_maximal`,
  `exists_antitone_k_partition_disjoint_last_part`.
- **Witnesses and sharpness**: `replaceVertex_witness_pathGraph3_compl`,
  `replaceVertex_not_adj_sharpness_pathGraph3`, `isOddComponentDecomposition_witness_pathGraph3`,
  `not_isOddComponentDecomposition_pathGraph3_singleton`.

## Source correspondence

Corresponds to `main.tex`, Section 2 (lines 110–214):
- Barrier setup (lines 110–139): `IsOddComponentDecomposition`,
  `isTutteBergeOddDecomposition_iff_isOddComponentDecomposition`.
- Barrier Zykov symmetrization (`\label{l20}`, lines 140–167):
  `cliqueNum_replaceVertex_le`, `card_edgeFinset_replaceVertex_add_degree`,
  `card_edgeFinset_lt_replaceVertex_replaceVertex`, `degree_eq_of_not_adj_of_edge_maximal`,
  `not_adj_trans_of_edge_maximal`, `isCompleteMultipartite_induce_of_edge_maximal`,
  `exists_homogenized_barrier_of_edge_maximal`.
- Disjointness from the smallest barrier class (`\label{c22}`, lines 174–213):
  `exists_antitone_k_partition_disjoint_last_part`.

## Formalization Notes

None in Section 2, lines 110–214 (for $k \ge 1$; see `README.md#formalization-notes`). In
`\label{l20}` (lines 149–167), the Zykov argument directly proves equal degrees and transitive
non-adjacency on `B` (`not_adj_trans_of_edge_maximal`), so `G.induce B` is complete multipartite
and cloning one representative per class gives `exists_homogenized_barrier_of_edge_maximal`
(moreover, `MainTheorem.lean` proves unconditionally that in every sum-of-squares-maximal
decomposition of an edge-maximizer for $k \ge 2$ and $n \ge 2s + 1$, non-adjacent vertices of `B`
already have identical neighborhoods in `G` itself).
-/

public section

namespace Papers.arxiv_2210_15076

open SimpleGraph Finset

/-! ### 1. Zykov Vertex-Replacement Lemmas on `SimpleGraph.replaceVertex` -/

section ZykovReplaceVertex

variable {V : Type*}

/-- Zykov vertex replacement `G.replaceVertex s t` (giving `t` the `G`-neighborhood of `s`) never
increases the clique number. -/
theorem cliqueNum_replaceVertex_le [Finite V] [DecidableEq V] {G : SimpleGraph V} (s t : V) :
    (G.replaceVertex s t).cliqueNum ≤ G.cliqueNum := by
  rw [cliqueNum_le_iff_cliqueFree_succ]
  exact (cliqueNum_le_iff_cliqueFree_succ.mp le_rfl).replaceVertex s t

/-- Exact edge-count balance for Zykov vertex replacement of non-adjacent vertices: when
`¬ G.Adj s t`, `#(G.replaceVertex s t).edgeFinset + G.degree t = #G.edgeFinset + G.degree s`. -/
theorem card_edgeFinset_replaceVertex_add_degree [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {s t : V} (hst : ¬ G.Adj s t) :
    #(G.replaceVertex s t).edgeFinset + G.degree t = #G.edgeFinset + G.degree s := by
  have hdeg_le : G.degree t ≤ #G.edgeFinset := by
    rw [← G.card_incidenceFinset_eq_degree]
    exact Finset.card_le_card (G.incidenceFinset_subset t)
  rw [G.card_edgeFinset_replaceVertex_of_not_adj hst]
  omega

/-- Double-replacement strict edge increase: if `u` is non-adjacent to both `v` and `w` while
`G.Adj v w`, `G.degree v ≤ G.degree u`, and `G.degree w ≤ G.degree u`, then replacing the
neighborhoods of both `v` and `w` by that of `u` strictly increases the number of edges. -/
theorem card_edgeFinset_lt_replaceVertex_replaceVertex [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v w : V} (huv : ¬ G.Adj u v) (huw : ¬ G.Adj u w)
    (hvw : G.Adj v w) (hdv : G.degree v ≤ G.degree u) (hdw : G.degree w ≤ G.degree u) :
    #G.edgeFinset < #((G.replaceVertex u v).replaceVertex u w).edgeFinset := by
  have huv_ne : u ≠ v := fun h ↦ huw (h ▸ hvw)
  have hwv_ne : w ≠ v := hvw.ne.symm
  have h1 := card_edgeFinset_replaceVertex_add_degree G huv
  have huw₁ : ¬ (G.replaceVertex u v).Adj u w := by
    rwa [G.adj_replaceVertex_iff_of_ne u huv_ne hwv_ne]
  have h2 := card_edgeFinset_replaceVertex_add_degree (G.replaceVertex u v) huw₁
  have hdeg_u : (G.replaceVertex u v).degree u = G.degree u := by
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
    congr 1; ext x
    simp only [mem_neighborFinset]
    by_cases hxv : x = v
    · subst hxv; simp [G.not_adj_replaceVertex_same, huv]
    · exact G.adj_replaceVertex_iff_of_ne u huv_ne hxv
  have hdeg_w : (G.replaceVertex u v).degree w + 1 = G.degree w := by
    have hv_mem : v ∈ G.neighborFinset w := (G.mem_neighborFinset w v).mpr hvw.symm
    have hnb : (G.replaceVertex u v).neighborFinset w = (G.neighborFinset w).erase v := by
      ext x; simp only [mem_neighborFinset, Finset.mem_erase]
      by_cases hxv : x = v
      · subst hxv
        have hnadj : ¬ (G.replaceVertex u x).Adj w x := by
          rw [adj_comm, G.adj_replaceVertex_iff_of_ne_right u hwv_ne]
          exact huw
        simp [hnadj]
      · exact ⟨fun h ↦ ⟨hxv, (G.adj_replaceVertex_iff_of_ne u hwv_ne hxv).mp h⟩,
          fun h ↦ (G.adj_replaceVertex_iff_of_ne u hwv_ne hxv).mpr h.2⟩
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree, hnb,
      Finset.card_erase_of_mem hv_mem, Nat.sub_add_cancel (Finset.card_pos.mpr ⟨v, hv_mem⟩)]
  omega

end ZykovReplaceVertex

/-! ### 2. Odd-Component Decompositions of `G - B` -/

section OddComponentDecomposition

variable {V : Type*}

/-- An *odd component decomposition* of `G - B` consists of a barrier `B : Finset V` and a family
`A : Fin m → Finset V` of pairwise disjoint induced-connected subsets covering `V \ B` with no
cross-edges and with every `A i` having odd cardinality. -/
def IsOddComponentDecomposition (G : SimpleGraph V) (B : Finset V) {m : ℕ}
    (A : Fin m → Finset V) : Prop :=
  (∀ i, Disjoint B (A i)) ∧ Pairwise (Function.onFun Disjoint A) ∧
    (∀ v : V, v ∈ B ∨ ∃ i, v ∈ A i) ∧ (∀ i, (G.induce (A i : Set V)).Connected) ∧
    (∀ ⦃i j : Fin m⦄, i ≠ j → ∀ ⦃u : V⦄, u ∈ A i → ∀ ⦃v : V⦄, v ∈ A j → ¬ G.Adj u v) ∧
    (∀ i, Odd #(A i))

/-- Definitional unfolding of `IsOddComponentDecomposition`. -/
theorem isOddComponentDecomposition_def (G : SimpleGraph V) (B : Finset V) {m : ℕ}
    (A : Fin m → Finset V) :
    IsOddComponentDecomposition G B A ↔
      (∀ i, Disjoint B (A i)) ∧ Pairwise (Function.onFun Disjoint A) ∧
        (∀ v : V, v ∈ B ∨ ∃ i, v ∈ A i) ∧ (∀ i, (G.induce (A i : Set V)).Connected) ∧
        (∀ ⦃i j : Fin m⦄, i ≠ j → ∀ ⦃u : V⦄, u ∈ A i → ∀ ⦃v : V⦄, v ∈ A j → ¬ G.Adj u v) ∧
        (∀ i, Odd #(A i)) := by
  rfl

@[simp, grind =]
theorem isOddComponentDecomposition_iff {G : SimpleGraph V} {B : Finset V} {m : ℕ}
    {A : Fin m → Finset V} :
    IsOddComponentDecomposition G B A ↔
      (∀ i, Disjoint B (A i)) ∧ Pairwise (Function.onFun Disjoint A) ∧
        (∀ v : V, v ∈ B ∨ ∃ i, v ∈ A i) ∧ (∀ i, (G.induce (A i : Set V)).Connected) ∧
        (∀ ⦃i j : Fin m⦄, i ≠ j → ∀ ⦃u : V⦄, u ∈ A i → ∀ ⦃v : V⦄, v ∈ A j → ¬ G.Adj u v) ∧
        (∀ i, Odd #(A i)) := by
  rfl

/-- Every component `A i` in an odd component decomposition has positive cardinality. -/
theorem IsOddComponentDecomposition.card_pos {G : SimpleGraph V} {B : Finset V} {m : ℕ}
    {A : Fin m → Finset V} (h : IsOddComponentDecomposition G B A) (i : Fin m) :
    0 < #(A i) :=
  ((isOddComponentDecomposition_iff.mp h).2.2.2.2.2 i).pos

/-- In any odd component decomposition on a finite vertex type, `#B + ∑ i, #(A i) =
Fintype.card V`. -/
theorem IsOddComponentDecomposition.card_add_sum_card [Fintype V] {G : SimpleGraph V}
    {B : Finset V} {m : ℕ} {A : Fin m → Finset V} (h : IsOddComponentDecomposition G B A) :
    #B + ∑ i, #(A i) = Fintype.card V := by
  classical
  obtain ⟨hdisjB, hpair, hcov, _, _, _⟩ := isOddComponentDecomposition_iff.mp h
  have hdisj : Disjoint B (Finset.univ.biUnion A) :=
    (Finset.disjoint_biUnion_right B Finset.univ A).mpr fun i _ ↦ hdisjB i
  have hunion : B ∪ Finset.univ.biUnion A = Finset.univ := by
    ext v; simp [hcov v]
  rw [← Finset.card_biUnion (fun i _ j _ hij ↦ hpair hij),
    ← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]

/-- In any odd component decomposition of `G - B`, `G.oddComponentsCard B = m`. -/
theorem IsOddComponentDecomposition.oddComponentsCard_eq {G : SimpleGraph V} {B : Finset V}
    {m : ℕ} {A : Fin m → Finset V} (h : IsOddComponentDecomposition G B A) :
    G.oddComponentsCard B = m := by
  obtain ⟨hdisjB, hpair, hcov, hconn, hno, hodd⟩ := isOddComponentDecomposition_iff.mp h
  rw [oddComponentsCard_eq_card_filter_odd_of_components hdisjB hpair hcov hconn hno]
  have hfilt : (Finset.univ.filter fun i : Fin m ↦ Odd #(A i)) = Finset.univ := by
    ext i; simp [hodd i]
  rw [hfilt, Finset.card_univ, Fintype.card_fin]

/-- Any odd component decomposition `(B, A)` of `G - B` bounds the matching number via
`G.maxMatchingSize ≤ #B + ∑ i, (#(A i) - 1) / 2`. -/
theorem IsOddComponentDecomposition.maxMatchingSize_le [Fintype V] {G : SimpleGraph V}
    {B : Finset V} {m : ℕ} {A : Fin m → Finset V} (h : IsOddComponentDecomposition G B A) :
    G.maxMatchingSize ≤ #B + ∑ i, (#(A i) - 1) / 2 := by
  have hub := G.two_mul_maxMatchingSize_add_oddComponentsCard_le B
  rw [h.oddComponentsCard_eq, ← h.card_add_sum_card] at hub
  have h2sum : 2 * ∑ i, (#(A i) - 1) / 2 + m = ∑ i, #(A i) := by
    have hm1 : (m : ℕ) = ∑ _i : Fin m, 1 := by simp
    rw [Finset.mul_sum]; conv_lhs => rhs; rw [hm1]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    obtain ⟨q, hq⟩ := (isOddComponentDecomposition_iff.mp h).2.2.2.2.2 i; omega
  omega

/-- Modifying edges with at least one endpoint in `B` preserves `IsOddComponentDecomposition`. -/
theorem IsOddComponentDecomposition.congr_of_adj_compl {G H : SimpleGraph V} {B : Finset V}
    {m : ℕ} {A : Fin m → Finset V} (h : IsOddComponentDecomposition G B A)
    (hadj : ∀ ⦃x : V⦄, x ∉ B → ∀ ⦃y : V⦄, y ∉ B → (H.Adj x y ↔ G.Adj x y)) :
    IsOddComponentDecomposition H B A := by
  obtain ⟨hdisjB, hpair, hcov, hconn, hno, hodd⟩ := isOddComponentDecomposition_iff.mp h
  refine isOddComponentDecomposition_iff.mpr
    ⟨hdisjB, hpair, hcov, fun i ↦ ?_, fun i j hij u hu v hv huv ↦ ?_, hodd⟩
  · have hEq : H.induce (A i : Set V) = G.induce (A i : Set V) := by
      ext x y
      exact hadj (Finset.disjoint_right.mp (hdisjB i) x.2)
        (Finset.disjoint_right.mp (hdisjB i) y.2)
    rw [hEq]; exact hconn i
  · exact hno hij hu hv ((hadj (Finset.disjoint_right.mp (hdisjB i) hu)
      (Finset.disjoint_right.mp (hdisjB j) hv)).mp huv)

/-- Permuting the component indices preserves `IsOddComponentDecomposition`. -/
theorem IsOddComponentDecomposition.comp_equiv {G : SimpleGraph V} {B : Finset V} {m m' : ℕ}
    {A : Fin m → Finset V} (h : IsOddComponentDecomposition G B A) (σ : Fin m' ≃ Fin m) :
    IsOddComponentDecomposition G B (fun j ↦ A (σ j)) := by
  obtain ⟨hdisjB, hpair, hcov, hconn, hno, hodd⟩ := isOddComponentDecomposition_iff.mp h
  refine isOddComponentDecomposition_iff.mpr
    ⟨fun j ↦ hdisjB (σ j), fun j₁ j₂ hj ↦ hpair (σ.injective.ne hj), fun v ↦ ?_,
      fun j ↦ hconn (σ j), fun j₁ j₂ hj u hu v hv ↦ hno (σ.injective.ne hj) hu hv,
      fun j ↦ hodd (σ j)⟩
  exact (hcov v).imp_right fun ⟨i, hvi⟩ ↦ ⟨σ.symm i, by simpa using hvi⟩

/-- Every `IsTutteBergeOddDecomposition` is an `IsOddComponentDecomposition`. -/
theorem isOddComponentDecomposition_of_isTutteBergeOddDecomposition [Fintype V] {G : SimpleGraph V}
    {B : Finset V} {m : ℕ} {A : Fin m → Finset V} (h : G.IsTutteBergeOddDecomposition B A) :
    IsOddComponentDecomposition G B A := by
  rw [isTutteBergeOddDecomposition_iff] at h
  exact isOddComponentDecomposition_iff.mpr
    ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩

/-- Characterization of `IsTutteBergeOddDecomposition` in terms of `IsOddComponentDecomposition`. -/
theorem isTutteBergeOddDecomposition_iff_isOddComponentDecomposition [Fintype V]
    {G : SimpleGraph V} {B : Finset V} {m : ℕ} {A : Fin m → Finset V} :
    G.IsTutteBergeOddDecomposition B A ↔
      IsOddComponentDecomposition G B A ∧ Antitone (fun i ↦ #(A i)) ∧
        #B + ∑ i, (#(A i) - 1) / 2 = G.maxMatchingSize := by
  rw [isTutteBergeOddDecomposition_iff, isOddComponentDecomposition_iff]; tauto

end OddComponentDecomposition

/-! ### 3. Barrier Non-Adjacency Equivalence and Neighborhood Homogenization -/

section BarrierEquivalence

variable {V : Type*}

private lemma cliqueNum_le_of_forall_isClique [Finite V] {H G : SimpleGraph V}
    (h : ∀ K : Finset V, H.IsClique K → ∃ K' : Finset V, #K' = #K ∧ G.IsClique K') :
    H.cliqueNum ≤ G.cliqueNum := by
  obtain ⟨K, hK⟩ := H.exists_isNClique_cliqueNum
  obtain ⟨K', hcard, hK'⟩ := h K hK.isClique
  rw [← hK.card_eq, ← hcard]; exact hK'.card_le_cliqueNum

private lemma two_mul_card_edgeFinset_eq_split [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (S : Finset V) :
    2 * #H.edgeFinset =
      (∑ x ∈ S, ∑ y ∈ S, if H.Adj x y then 1 else 0) +
      (∑ x ∈ S, ∑ y ∈ Finset.univ \ S, if H.Adj x y then 1 else 0) +
      (∑ x ∈ Finset.univ \ S, ∑ y ∈ S, if H.Adj x y then 1 else 0) +
      (∑ x ∈ Finset.univ \ S, ∑ y ∈ Finset.univ \ S, if H.Adj x y then 1 else 0) := by
  rw [← H.sum_degrees_eq_twice_card_edges]
  have huniv : ∀ g : V → ℕ, (∑ x : V, g x) = (∑ x ∈ S, g x) + ∑ x ∈ Finset.univ \ S, g x :=
    fun g ↦ by
      rw [← Finset.sum_union Finset.disjoint_sdiff,
        Finset.union_sdiff_of_subset (Finset.subset_univ S)]
  have hdeg : ∀ x : V, H.degree x =
      (∑ y ∈ S, if H.Adj x y then 1 else 0) +
        ∑ y ∈ Finset.univ \ S, if H.Adj x y then 1 else 0 := fun x ↦ by
    rw [← H.card_neighborFinset_eq_degree, neighborFinset_eq_filter, Finset.card_eq_sum_ones,
      Finset.sum_filter, huniv]
  simp_rw [hdeg]
  rw [Finset.sum_add_distrib, huniv, huniv]
  omega

private lemma ncard_edgeSet_le_of_split [Fintype V] [DecidableEq V] {H₁ H₂ : SimpleGraph V}
    [DecidableRel H₁.Adj] [DecidableRel H₂.Adj] (S : Finset V)
    (hSS : ∀ x ∈ S, ∀ y ∈ S, H₁.Adj x y ↔ H₂.Adj x y)
    (hCC : ∀ x ∉ S, ∀ y ∉ S, H₁.Adj x y ↔ H₂.Adj x y)
    (hSC : ∀ x ∈ S, (∑ y ∈ Finset.univ \ S, if H₁.Adj x y then 1 else 0) ≤
      ∑ y ∈ Finset.univ \ S, if H₂.Adj x y then 1 else 0) :
    H₁.edgeSet.ncard ≤ H₂.edgeSet.ncard := by
  rw [ncard_edgeSet_eq_card_edgeFinset H₁, ncard_edgeSet_eq_card_edgeFinset H₂]
  have h1 := two_mul_card_edgeFinset_eq_split H₁ S
  have h2 := two_mul_card_edgeFinset_eq_split H₂ S
  have hA : (∑ x ∈ S, ∑ y ∈ S, if H₁.Adj x y then 1 else 0) =
      ∑ x ∈ S, ∑ y ∈ S, if H₂.Adj x y then 1 else 0 :=
    Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun y hy ↦ by simp only [hSS x hx y hy]
  have hD : (∑ x ∈ Finset.univ \ S, ∑ y ∈ Finset.univ \ S, if H₁.Adj x y then 1 else 0) =
      ∑ x ∈ Finset.univ \ S, ∑ y ∈ Finset.univ \ S, if H₂.Adj x y then 1 else 0 :=
    Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun y hy ↦ by
      simp only [hCC x (Finset.mem_sdiff.mp hx).2 y (Finset.mem_sdiff.mp hy).2]
  have hB := Finset.sum_le_sum hSC
  have hC : (∑ x ∈ Finset.univ \ S, ∑ y ∈ S, if H₁.Adj x y then 1 else 0) ≤
      ∑ x ∈ Finset.univ \ S, ∑ y ∈ S, if H₂.Adj x y then 1 else 0 := by
    rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ \ S)]; simp_rw [adj_comm _ _]; exact hB
  omega

/-- In an edge-maximal graph with `cliqueNum ≤ k` and `maxMatchingSize ≤ s`, any two non-adjacent
vertices in the barrier `B` of an odd component decomposition satisfying `#B + ∑ i, (#(A i) - 1) /
2 ≤ s` have equal degree. -/
theorem degree_eq_of_not_adj_of_edge_maximal [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k s m : ℕ} {B : Finset V} {A : Fin m → Finset V} (hω : G.cliqueNum ≤ k)
    (hmax : ∀ H : SimpleGraph V, H.cliqueNum ≤ k → H.maxMatchingSize ≤ s →
      H.edgeSet.ncard ≤ G.edgeSet.ncard)
    (hdecomp : IsOddComponentDecomposition G B A) (hs : #B + ∑ i, (#(A i) - 1) / 2 ≤ s)
    {u v : V} (hu : u ∈ B) (hv : v ∈ B) (huv : ¬ G.Adj u v) :
    G.degree u = G.degree v := by
  classical
  have clone_le : ∀ {a b : V}, a ∈ B → ¬ G.Adj a b → G.degree b ≤ G.degree a :=
      fun {a b} ha hab ↦ by
    have hba : ¬ G.Adj b a := fun h ↦ hab h.symm
    have hH_decomp : IsOddComponentDecomposition (G.replaceVertex b a) B A :=
      hdecomp.congr_of_adj_compl fun x hx y hy ↦
        G.adj_replaceVertex_iff_of_ne b (by rintro rfl; exact hx ha) (by rintro rfl; exact hy ha)
    have hH_edges : #(G.replaceVertex b a).edgeFinset ≤ #G.edgeFinset := by
      simpa only [ncard_edgeSet_eq_card_edgeFinset] using
        hmax (G.replaceVertex b a) ((cliqueNum_replaceVertex_le b a).trans hω)
          (hH_decomp.maxMatchingSize_le.trans hs)
    have hbal := card_edgeFinset_replaceVertex_add_degree G hba; omega
  exact le_antisymm (clone_le hv fun h ↦ huv h.symm) (clone_le hu huv)

/-- In an edge-maximal graph with `cliqueNum ≤ k` and `maxMatchingSize ≤ s`, non-adjacency is
transitive on the barrier `B`. -/
theorem not_adj_trans_of_edge_maximal [Fintype V] {G : SimpleGraph V} {k s m : ℕ} {B : Finset V}
    {A : Fin m → Finset V} (hω : G.cliqueNum ≤ k)
    (hmax : ∀ H : SimpleGraph V, H.cliqueNum ≤ k → H.maxMatchingSize ≤ s →
      H.edgeSet.ncard ≤ G.edgeSet.ncard)
    (hdecomp : IsOddComponentDecomposition G B A) (hs : #B + ∑ i, (#(A i) - 1) / 2 ≤ s)
    {u v w : V} (hu : u ∈ B) (hv : v ∈ B) (hw : w ∈ B)
    (huv : ¬ G.Adj u v) (hvw : ¬ G.Adj v w) :
    ¬ G.Adj u w := by
  classical
  intro huw
  have hdu := degree_eq_of_not_adj_of_edge_maximal hω hmax hdecomp hs hu hv huv
  have hdw := degree_eq_of_not_adj_of_edge_maximal hω hmax hdecomp hs hw hv fun h ↦ hvw h.symm
  have hH_decomp :
      IsOddComponentDecomposition ((G.replaceVertex v u).replaceVertex v w) B A :=
    hdecomp.congr_of_adj_compl fun x hx y hy ↦ by
      rw [(G.replaceVertex v u).adj_replaceVertex_iff_of_ne v
          (by rintro rfl; exact hx hw) (by rintro rfl; exact hy hw),
        G.adj_replaceVertex_iff_of_ne v (by rintro rfl; exact hx hu) (by rintro rfl; exact hy hu)]
  have hle : #((G.replaceVertex v u).replaceVertex v w).edgeFinset ≤ #G.edgeFinset := by
    simpa only [ncard_edgeSet_eq_card_edgeFinset] using
      hmax ((G.replaceVertex v u).replaceVertex v w)
        ((cliqueNum_replaceVertex_le v w).trans ((cliqueNum_replaceVertex_le v u).trans hω))
        (hH_decomp.maxMatchingSize_le.trans hs)
  have hlt := card_edgeFinset_lt_replaceVertex_replaceVertex G
    (fun h ↦ huv h.symm) hvw huw hdu.le hdw.le
  omega

/-- The subgraph induced on the barrier `B` in an edge-maximal graph with `cliqueNum ≤ k` and
`maxMatchingSize ≤ s` is complete multipartite. -/
theorem isCompleteMultipartite_induce_of_edge_maximal [Fintype V] {G : SimpleGraph V} {k s m : ℕ}
    {B : Finset V} {A : Fin m → Finset V} (hω : G.cliqueNum ≤ k)
    (hmax : ∀ H : SimpleGraph V, H.cliqueNum ≤ k → H.maxMatchingSize ≤ s →
      H.edgeSet.ncard ≤ G.edgeSet.ncard)
    (hdecomp : IsOddComponentDecomposition G B A) (hs : #B + ∑ i, (#(A i) - 1) / 2 ≤ s) :
    (G.induce (B : Set V)).IsCompleteMultipartite :=
  ⟨fun a b c hab hbc ↦ not_adj_trans_of_edge_maximal hω hmax hdecomp hs a.2 b.2 c.2 hab hbc⟩

/-- **Barrier Neighborhood Homogenization**: given an edge-maximal graph `G` with `cliqueNum ≤ k`,
`maxMatchingSize ≤ s`, and an odd component decomposition `(B, A)` with `#B + ∑ i, (#(A i) - 1) /
2 ≤ s`, replacing each non-adjacency equivalence class in `B` by clones of a single representative
produces a graph `G₁` with the same edge count, `G₁.cliqueNum ≤ k`, `G₁.maxMatchingSize ≤ s`,
identical induced subgraphs on `B` and `Bᶜ`, `(G₁.induce B).IsCompleteMultipartite`, and identical
`G₁`-neighborhoods for every pair of non-adjacent vertices in `B`. -/
theorem exists_homogenized_barrier_of_edge_maximal [Fintype V] {G : SimpleGraph V} {k s m : ℕ}
    {B : Finset V} {A : Fin m → Finset V} (hω : G.cliqueNum ≤ k)
    (hmax : ∀ H : SimpleGraph V, H.cliqueNum ≤ k → H.maxMatchingSize ≤ s →
      H.edgeSet.ncard ≤ G.edgeSet.ncard)
    (hdecomp : IsOddComponentDecomposition G B A) (hs : #B + ∑ i, (#(A i) - 1) / 2 ≤ s) :
    ∃ G₁ : SimpleGraph V,
      G₁.cliqueNum ≤ k ∧ G₁.maxMatchingSize ≤ s ∧ G₁.edgeSet.ncard = G.edgeSet.ncard ∧
      (∀ ⦃x : V⦄, x ∉ B → ∀ ⦃y : V⦄, y ∉ B → (G₁.Adj x y ↔ G.Adj x y)) ∧
      (G₁.induce (B : Set V)).IsCompleteMultipartite ∧
      (∀ ⦃u : V⦄, u ∈ B → ∀ ⦃v : V⦄, v ∈ B → ¬ G₁.Adj u v →
        G₁.neighborSet u = G₁.neighborSet v) := by
  classical
  have hmp := isCompleteMultipartite_induce_of_edge_maximal hω hmax hdecomp hs
  let S : Setoid (B : Set V) := hmp.setoid
  let rep (x : (B : Set V)) : (B : Set V) := (Quotient.mk S x).out
  have hrep_rel : ∀ x : (B : Set V), ¬ G.Adj (rep x).1 x.1 := fun x ↦
    Quotient.exact (Quotient.out_eq (Quotient.mk S x))
  have hrep_eq_iff : ∀ x y : (B : Set V), rep x = rep y ↔ ¬ G.Adj x.1 y.1 := fun x y ↦ by
    rw [Quotient.out_inj, Quotient.eq]; rfl
  let f : V → V := fun x ↦ if hx : x ∈ B then (rep ⟨x, hx⟩).1 else x
  have hf_adj_B : ∀ {x y : V}, x ∈ B → y ∈ B → (G.Adj (f x) (f y) ↔ G.Adj x y) := by
    intro x y hx hy; simp only [f, hx, hy, ↓reduceDIte]
    refine ⟨fun hadj ↦ by_contra fun hxy ↦
      G.loopless.irrefl _ (((hrep_eq_iff ⟨x, hx⟩ ⟨y, hy⟩).mpr hxy) ▸ hadj), fun hxy ↦ ?_⟩
    by_contra hn
    exact ((hrep_eq_iff ⟨x, hx⟩ ⟨y, hy⟩).mp ((Quotient.out_inj.mpr (Quotient.sound
      (S.trans (S.symm (Quotient.exact (Quotient.out_eq _)))
        (S.trans hn (Quotient.exact (Quotient.out_eq _)))))))) hxy
  let G₁ : SimpleGraph V :=
    { Adj := fun x y ↦ x ≠ y ∧ G.Adj (f x) (f y)
      symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
  have hG₁_B : ∀ {x y : V}, x ∈ B → y ∈ B → (G₁.Adj x y ↔ G.Adj x y) := fun hx hy ↦
    ⟨fun h ↦ (hf_adj_B hx hy).mp h.2, fun h ↦ ⟨h.ne, (hf_adj_B hx hy).mpr h⟩⟩
  have hG₁_compl : ∀ ⦃x : V⦄, x ∉ B → ∀ ⦃y : V⦄, y ∉ B → (G₁.Adj x y ↔ G.Adj x y) :=
    fun x hx y hy ↦ by
      change (x ≠ y ∧ G.Adj (f x) (f y)) ↔ G.Adj x y; simp only [f, hx, hy, ↓reduceDIte]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.ne, h⟩⟩
  have hG₁_ω : G₁.cliqueNum ≤ k := (cliqueNum_le_of_forall_isClique fun K hK ↦ by
    have hinj : Set.InjOn f K := fun x hx y hy hfxy ↦ by_contra fun hne ↦
      G.loopless.irrefl (f x) (hfxy ▸ (hK hx hy hne).2)
    refine ⟨K.image f, Finset.card_image_of_injOn hinj, fun a ha b hb hab ↦ ?_⟩
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
    exact (hK hx hy fun h ↦ hab (congrArg f h)).2).trans hω
  have hG₁_ν : G₁.maxMatchingSize ≤ s :=
    (hdecomp.congr_of_adj_compl hG₁_compl).maxMatchingSize_le.trans hs
  have hG₁_mp : (G₁.induce (B : Set V)).IsCompleteMultipartite := by
    have hEq : G₁.induce (B : Set V) = G.induce (B : Set V) := by ext x y; exact hG₁_B x.2 y.2
    rw [hEq]; exact hmp
  have hG₁_nbhd : ∀ ⦃u : V⦄, u ∈ B → ∀ ⦃v : V⦄, v ∈ B → ¬ G₁.Adj u v →
      G₁.neighborSet u = G₁.neighborSet v := fun u hu v hv huv ↦ by
    have hfuv : f u = f v := by
      simp only [f, hu, hv, ↓reduceDIte,
        (hrep_eq_iff ⟨u, hu⟩ ⟨v, hv⟩).mpr fun h ↦ huv ((hG₁_B hu hv).mpr h)]
    ext w; simp only [mem_neighborSet]
    change (u ≠ w ∧ G.Adj (f u) (f w)) ↔ (v ≠ w ∧ G.Adj (f v) (f w)); rw [hfuv]
    exact ⟨fun ⟨_, h⟩ ↦ ⟨by rintro rfl; exact G.loopless.irrefl (f v) h, h⟩,
      fun ⟨_, h⟩ ↦ ⟨by rintro rfl; exact G.loopless.irrefl (f v) (hfuv ▸ h), h⟩⟩
  have hG₁_edges : G₁.edgeSet.ncard = G.edgeSet.ncard := by
    refine le_antisymm (hmax G₁ hG₁_ω hG₁_ν)
      (ncard_edgeSet_le_of_split B (fun x hx y hy ↦ (hG₁_B hx hy).symm)
        (fun x hx y hy ↦ (hG₁_compl hx hy).symm) fun x hx ↦ ?_)
    have hfxB : f x ∈ B := by simp [f, hx]
    have hnadj : ¬ G.Adj x (f x) := by
      simp only [f, hx, ↓reduceDIte]; exact fun h ↦ hrep_rel ⟨x, hx⟩ h.symm
    have hdeg_eq := degree_eq_of_not_adj_of_edge_maximal hω hmax hdecomp hs hx hfxB hnadj
    have hB_eq : (∑ y ∈ B, if G.Adj x y then 1 else 0) =
        ∑ y ∈ B, if G.Adj (f x) y then 1 else 0 :=
      Finset.sum_congr rfl fun y hy ↦ by
        simp only [show G.Adj x y ↔ G.Adj (f x) y from
          ⟨fun hxy ↦ by_contra fun hn ↦
              (not_adj_trans_of_edge_maximal hω hmax hdecomp hs hx hfxB hy hnadj hn) hxy,
           fun hfxy ↦ by_contra fun hn ↦
              (not_adj_trans_of_edge_maximal hω hmax hdecomp hs hfxB hx hy
                (fun h ↦ hnadj h.symm) hn) hfxy⟩]
    have hsplit_z : ∀ z : V, G.degree z = (∑ y ∈ B, if G.Adj z y then 1 else 0) +
        ∑ y ∈ Finset.univ \ B, if G.Adj z y then 1 else 0 := fun z ↦ by
      rw [← G.card_neighborFinset_eq_degree, neighborFinset_eq_filter, Finset.card_eq_sum_ones,
        Finset.sum_filter, ← Finset.sum_union Finset.disjoint_sdiff,
        Finset.union_sdiff_of_subset (Finset.subset_univ B)]
    have hrow₁ : (∑ y ∈ Finset.univ \ B, if G₁.Adj x y then 1 else 0) =
        ∑ y ∈ Finset.univ \ B, if G.Adj (f x) y then 1 else 0 :=
      Finset.sum_congr rfl fun y hy ↦ by
        have hyB : y ∉ B := (Finset.mem_sdiff.mp hy).2
        simp only [show G₁.Adj x y ↔ G.Adj (f x) y from by
          change (x ≠ y ∧ G.Adj (f x) (f y)) ↔ G.Adj (f x) y; simp only [f, hyB, ↓reduceDIte]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun hEq ↦ hyB (hEq ▸ hx), h⟩⟩]
    have hz1 := hsplit_z x; have hz2 := hsplit_z (f x); omega
  exact ⟨G₁, hG₁_ω, hG₁_ν, hG₁_edges, hG₁_compl, hG₁_mp, hG₁_nbhd⟩

end BarrierEquivalence

/-! ### 4. Antitone $k$-Partition of the Barrier with Disjoint Last Part -/

section AntitoneKPartition

variable {V : Type*}

private lemma exists_antitone_k_partition_of_isCompleteMultipartite [Finite V] [DecidableEq V]
    {G₁ : SimpleGraph V} {B : Finset V} {k : ℕ} (hω : G₁.cliqueNum ≤ k)
    (hmp : (G₁.induce (B : Set V)).IsCompleteMultipartite) :
    ∃ P₀ : Fin k → Finset V,
      Pairwise (Function.onFun Disjoint P₀) ∧ Finset.univ.biUnion P₀ = B ∧
      Antitone (fun j ↦ #(P₀ j)) ∧
      (∀ j₁ j₂ : Fin k, ∀ u ∈ P₀ j₁, ∀ v ∈ P₀ j₂, (G₁.Adj u v ↔ j₁ ≠ j₂)) := by
  cases nonempty_fintype V
  classical
  let S : Setoid (B : Set V) := hmp.setoid
  let Q := Quotient S
  have hcardQ : Fintype.card Q ≤ k := by
    let emb : Q ↪ V := ⟨fun c ↦ (Quotient.out c).1, fun c₁ c₂ hEq ↦ by
      rw [← Quotient.out_eq c₁, ← Quotient.out_eq c₂, Subtype.ext hEq]⟩
    have hC_clique : G₁.IsClique (Finset.univ.map emb) := by
      intro u hu v hv huv
      obtain ⟨c₁, -, rfl⟩ := Finset.mem_map.mp hu; obtain ⟨c₂, -, rfl⟩ := Finset.mem_map.mp hv
      by_contra hn
      have heq := Quotient.sound (s := S) hn
      rw [Quotient.out_eq, Quotient.out_eq] at heq; exact huv (congrArg emb heq)
    simpa using hC_clique.card_le_cliqueNum.trans hω
  let eQ : Q ≃ Fin (Fintype.card Q) := Fintype.equivFin Q
  let rawP : Fin k → Finset V := fun j ↦
    B.filter fun u ↦ ∃ hu : u ∈ B, (eQ (Quotient.mk S ⟨u, hu⟩)).1 = j.1
  have hraw_disj : Pairwise (Function.onFun Disjoint rawP) := fun j₁ j₂ hne ↦
    Finset.disjoint_left.mpr fun u hu₁ hu₂ ↦ hne <| Fin.ext <|
      (Finset.mem_filter.mp hu₁).2.2.symm.trans (Finset.mem_filter.mp hu₂).2.2
  have hraw_union : Finset.univ.biUnion rawP = B := by
    ext u; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, rawP, Finset.mem_filter]
    exact ⟨fun ⟨_, huB, _⟩ ↦ huB, fun huB ↦
      ⟨⟨(eQ (Quotient.mk S ⟨u, huB⟩)).1, (eQ _).2.trans_le hcardQ⟩, huB, huB, rfl⟩⟩
  have hraw_adj : ∀ j₁ j₂ : Fin k, ∀ u ∈ rawP j₁, ∀ v ∈ rawP j₂, (G₁.Adj u v ↔ j₁ ≠ j₂) := by
    intro j₁ j₂ u hu v hv
    obtain ⟨_, huB, hj₁⟩ := Finset.mem_filter.mp hu; obtain ⟨_, hvB, hj₂⟩ := Finset.mem_filter.mp hv
    refine not_iff_not.mp ?_
    rw [not_not, Fin.ext_iff, ← hj₁, ← hj₂, Fin.val_inj, eQ.injective.eq_iff, Quotient.eq]; rfl
  let σ : Equiv.Perm (Fin k) := Tuple.sort (fun j : Fin k ↦ OrderDual.toDual #(rawP j))
  refine ⟨fun j ↦ rawP (σ j), fun j₁ j₂ hne ↦ hraw_disj (σ.injective.ne hne), ?_,
    fun j₁ j₂ hj ↦ Tuple.monotone_sort (fun j : Fin k ↦ OrderDual.toDual #(rawP j)) hj,
    fun j₁ j₂ u hu v hv ↦ (hraw_adj (σ j₁) (σ j₂) u hu v hv).trans σ.injective.ne_iff⟩
  rw [← hraw_union]; ext u; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  exact ⟨fun ⟨j, hj⟩ ↦ ⟨σ j, hj⟩, fun ⟨j, hj⟩ ↦ ⟨σ.symm j, by simpa using hj⟩⟩

/-- **Antitone Barrier $k$-Partition with Disjoint Smallest Part**: for `1 ≤ k`, any edge-maximal
graph `G` in `{H | H.cliqueNum ≤ k ∧ H.maxMatchingSize ≤ s}` with an odd component decomposition
`(B, A)` satisfying `#B + ∑ i, (#(A i) - 1) / 2 ≤ s` admits an edge-maximal graph `G₂` agreeing
with `G` outside `B` and an antitone $k$-partition `P : Fin k → Finset V` of `B` into complete
multipartite classes such that every component `A i` contains a vertex non-adjacent in `G₂` to all
of `P ⟨k - 1, _⟩`. -/
theorem exists_antitone_k_partition_disjoint_last_part [Fintype V]
    {G : SimpleGraph V} {k s m : ℕ} {B : Finset V} {A : Fin m → Finset V} (hk : 1 ≤ k)
    (hω : G.cliqueNum ≤ k)
    (hmax : ∀ H : SimpleGraph V, H.cliqueNum ≤ k → H.maxMatchingSize ≤ s →
      H.edgeSet.ncard ≤ G.edgeSet.ncard)
    (hdecomp : IsOddComponentDecomposition G B A) (hs : #B + ∑ i, (#(A i) - 1) / 2 ≤ s) :
    ∃ (G₂ : SimpleGraph V) (P : Fin k → Finset V),
      G₂.cliqueNum ≤ k ∧ G₂.maxMatchingSize ≤ s ∧ G₂.edgeSet.ncard = G.edgeSet.ncard ∧
      (∀ ⦃x : V⦄, x ∉ B → ∀ ⦃y : V⦄, y ∉ B → (G₂.Adj x y ↔ G.Adj x y)) ∧
      Pairwise (Function.onFun Disjoint P) ∧ (∀ v : V, v ∈ B ↔ ∃ j, v ∈ P j) ∧
      Antitone (fun j ↦ #(P j)) ∧
      (∀ j₁ j₂ : Fin k, ∀ u ∈ P j₁, ∀ v ∈ P j₂, u ≠ v → (G₂.Adj u v ↔ j₁ ≠ j₂)) ∧
      (∀ i : Fin m, ∃ v ∈ A i, ∀ b ∈ P ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩, ¬ G₂.Adj v b) := by
  classical
  obtain ⟨hdisjB, hpairA, hcovA, _, hnoA, _⟩ := isOddComponentDecomposition_iff.mp hdecomp
  obtain ⟨G₁, hG₁_ω, hG₁_ν, hG₁_edges, hG₁_compl, hG₁_mp, hG₁_nbhd⟩ :=
    exists_homogenized_barrier_of_edge_maximal hω hmax hdecomp hs
  obtain ⟨P₀, hP₀_disj, hP₀_union, hP₀_anti, hP₀_adj⟩ :=
    exists_antitone_k_partition_of_isCompleteMultipartite (k := k) hG₁_ω hG₁_mp
  have hP₀_cov : ∀ v : V, v ∈ B ↔ ∃ j, v ∈ P₀ j := fun v ↦ by
    rw [← hP₀_union]; simp
  have hP₀_sub : ∀ j : Fin k, P₀ j ⊆ B := fun j u hu ↦ (hP₀_cov u).mpr ⟨j, hu⟩
  let lastK : Fin k := ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩
  by_cases hlast_empty : P₀ lastK = ∅
  · refine ⟨G₁, P₀, hG₁_ω, hG₁_ν, hG₁_edges, hG₁_compl, hP₀_disj, hP₀_cov, hP₀_anti,
      fun j₁ j₂ u hu v hv _ ↦ hP₀_adj j₁ j₂ u hu v hv, fun i ↦ ?_⟩
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (hdecomp.card_pos i)
    exact ⟨v, hv, fun b hb ↦ (Finset.notMem_empty b (hlast_empty ▸ hb)).elim⟩
  · have hP₀_ne : ∀ j : Fin k, (P₀ j).Nonempty := fun j ↦
      Finset.card_pos.mp (lt_of_lt_of_le
        (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hlast_empty))
        (hP₀_anti (show j.1 ≤ k - 1 by omega)))
    let bRep (j : Fin k) : V := (hP₀_ne j).choose
    have hbRep : ∀ j : Fin k, bRep j ∈ P₀ j := fun j ↦ (hP₀_ne j).choose_spec
    have hbRepB : ∀ j : Fin k, bRep j ∈ B := fun j ↦ hP₀_sub j (hbRep j)
    have hG₁_part_adj : ∀ (j : Fin k) {b : V}, b ∈ P₀ j → ∀ x : V,
        G₁.Adj x b ↔ G₁.Adj x (bRep j) := fun j b hb x ↦ by
      have hnadj : ¬ G₁.Adj b (bRep j) := by
        rw [hP₀_adj j j b hb (bRep j) (hbRep j)]; exact not_not.mpr rfl
      rw [adj_comm, ← mem_neighborSet, hG₁_nbhd (hP₀_sub j hb) (hbRepB j) hnadj,
        mem_neighborSet, adj_comm]
    have hex_disj : ∀ i : Fin m, ∃ j : Fin k, ∃ v ∈ A i, ¬ G₁.Adj v (bRep j) := fun i ↦ by
      obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (hdecomp.card_pos i)
      by_contra! hall
      let embB : Fin k ↪ V := ⟨bRep, fun j₁ j₂ hEq ↦ by_contra fun hne ↦
        G₁.loopless.irrefl (bRep j₁) (hEq ▸ (hP₀_adj j₁ j₂ _ (hbRep j₁) _ (hbRep j₂)).mpr hne)⟩
      have hv₀_not_map : v₀ ∉ Finset.univ.map embB := fun hmem ↦ by
        obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hmem
        exact Finset.disjoint_right.mp (hdisjB i) hv₀ (hbRepB j)
      let C : Finset V := insert v₀ (Finset.univ.map embB)
      have hC_card : #C = k + 1 := by
        rw [Finset.card_insert_of_notMem hv₀_not_map, Finset.card_map, Finset.card_univ,
          Fintype.card_fin]
      have hC_clique : G₁.IsClique C := fun u hu w hw huw ↦ by
        rcases Finset.mem_insert.mp hu with hu_eq | hu' <;>
          rcases Finset.mem_insert.mp hw with hw_eq | hw'
        · exact (huw (hu_eq.trans hw_eq.symm)).elim
        · obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hw'; exact hu_eq ▸ hall j v₀ hv₀
        · obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hu'; exact hw_eq ▸ (hall j v₀ hv₀).symm
        · obtain ⟨j₁, -, rfl⟩ := Finset.mem_map.mp hu'
          obtain ⟨j₂, -, rfl⟩ := Finset.mem_map.mp hw'
          exact (hP₀_adj j₁ j₂ _ (hbRep j₁) _ (hbRep j₂)).mpr fun h ↦ huw (congrArg embB h)
      have hle := hC_clique.card_le_cliqueNum.trans hG₁_ω; omega
    let jSel (i : Fin m) : Fin k :=
      if ∃ v ∈ A i, ¬ G₁.Adj v (bRep lastK) then lastK else (hex_disj i).choose
    have hjSel_witness : ∀ i : Fin m, ∃ v ∈ A i, ¬ G₁.Adj v (bRep (jSel i)) := fun i ↦ by
      dsimp only [jSel]; split_ifs with h; exacts [h, (hex_disj i).choose_spec]
    have hjSel_all_last : ∀ {i : Fin m}, jSel i ≠ lastK → ∀ x ∈ A i, G₁.Adj x (bRep lastK) := by
      intro i hne x hx; dsimp only [jSel] at hne
      split_ifs at hne with h; · exact (hne rfl).elim
      · push Not at h; exact h x hx
    let τ (i : Fin m) : Equiv.Perm (Fin k) := Equiv.swap (jSel i) lastK
    let G₂ : SimpleGraph V :=
      { Adj := fun x y ↦
          (x ∈ B ∧ y ∈ B ∧ G₁.Adj x y) ∨ (x ∉ B ∧ y ∉ B ∧ G₁.Adj x y) ∨
          (∃ (i : Fin m) (j : Fin k), x ∈ A i ∧ y ∈ P₀ j ∧ G₁.Adj x (bRep (τ i j))) ∨
          (∃ (i : Fin m) (j : Fin k), y ∈ A i ∧ x ∈ P₀ j ∧ G₁.Adj y (bRep (τ i j)))
        symm := ⟨fun _ _ h ↦ by
          rcases h with ⟨hx, hy, hxy⟩ | ⟨hx, hy, hxy⟩ | h3 | h4
          · exact Or.inl ⟨hy, hx, hxy.symm⟩
          · exact Or.inr (Or.inl ⟨hy, hx, hxy.symm⟩)
          · exact Or.inr (Or.inr (Or.inr h3))
          · exact Or.inr (Or.inr (Or.inl h4))⟩
        loopless := ⟨fun x h ↦ by
          rcases h with ⟨_, _, hxx⟩ | ⟨_, _, hxx⟩ | ⟨i, j, hxA, hxP, _⟩ | ⟨i, j, hxA, hxP, _⟩
          · exact G₁.loopless.irrefl x hxx
          · exact G₁.loopless.irrefl x hxx
          · exact Finset.disjoint_left.mp (hdisjB i) (hP₀_sub j hxP) hxA
          · exact Finset.disjoint_left.mp (hdisjB i) (hP₀_sub j hxP) hxA⟩ }
    have hG₂_B : ∀ {x y : V}, x ∈ B → y ∈ B → (G₂.Adj x y ↔ G₁.Adj x y) := fun hx hy ↦
      ⟨fun h ↦ by
        rcases h with ⟨_, _, hxy⟩ | ⟨hnx, _, _⟩ | ⟨i, _, hxA, _, _⟩ | ⟨i, _, hyA, _, _⟩
        · exact hxy
        · exact (hnx hx).elim
        · exact (Finset.disjoint_left.mp (hdisjB i) hx hxA).elim
        · exact (Finset.disjoint_left.mp (hdisjB i) hy hyA).elim,
       fun h ↦ Or.inl ⟨hx, hy, h⟩⟩
    have hG₂_compl : ∀ ⦃x : V⦄, x ∉ B → ∀ ⦃y : V⦄, y ∉ B → (G₂.Adj x y ↔ G.Adj x y) :=
      fun x hx y hy ↦ Iff.trans
        ⟨fun h ↦ by
          rcases h with ⟨hxB, _, _⟩ | ⟨_, _, hxy⟩ | ⟨_, j, _, hyP, _⟩ | ⟨_, j, _, hxP, _⟩
          · exact (hx hxB).elim
          · exact hxy
          · exact (hy (hP₀_sub j hyP)).elim
          · exact (hx (hP₀_sub j hxP)).elim,
         fun h ↦ Or.inr (Or.inl ⟨hx, hy, h⟩)⟩ (hG₁_compl hx hy)
    have hG₂_cross : ∀ {i : Fin m} {j : Fin k} {x y : V},
        x ∈ A i → y ∈ P₀ j → (G₂.Adj x y ↔ G₁.Adj x (bRep (τ i j))) := fun {i j x y} hxA hyP ↦
      ⟨fun h ↦ by
        have hxNotB := Finset.disjoint_right.mp (hdisjB i) hxA
        have hyB := hP₀_sub j hyP
        rcases h with ⟨hxB, _, _⟩ | ⟨_, hyNB, _⟩ | ⟨i', j', hxA', hyP', hadj⟩ | ⟨i', _, hyA', _, _⟩
        · exact (hxNotB hxB).elim
        · exact (hyNB hyB).elim
        · have hi : i' = i := by_contra fun hne ↦ Finset.disjoint_left.mp (hpairA hne) hxA' hxA
          have hj : j' = j := by_contra fun hne ↦ Finset.disjoint_left.mp (hP₀_disj hne) hyP' hyP
          exact hi ▸ hj ▸ hadj
        · exact (Finset.disjoint_left.mp (hdisjB i') hyB hyA').elim,
       fun h ↦ Or.inr (Or.inr (Or.inl ⟨i, j, hxA, hyP, h⟩))⟩
    have hG₂_ω : G₂.cliqueNum ≤ k := (cliqueNum_le_of_forall_isClique fun K hK ↦ by
      by_cases hKB : K ⊆ B
      · exact ⟨K, rfl, fun x hx y hy hxy ↦ (hG₂_B (hKB hx) (hKB hy)).mp (hK hx hy hxy)⟩
      · obtain ⟨x₀, hx₀K, hx₀NotB⟩ := Finset.not_subset.mp hKB
        obtain ⟨i₀, hx₀A⟩ := (hcovA x₀).resolve_left hx₀NotB
        have hK_out : ∀ {x : V}, x ∈ K → x ∉ B → x ∈ A i₀ := fun {x} hxK hxNotB ↦ by
          obtain ⟨i, hxA⟩ := (hcovA x).resolve_left hxNotB
          by_cases hi : i = i₀; · exact hi ▸ hxA
          · exact (hnoA (Ne.symm hi) hx₀A hxA ((hG₂_compl hx₀NotB hxNotB).mp
              (hK hx₀K hxK fun h ↦ Finset.disjoint_left.mp (hpairA hi) hxA (h ▸ hx₀A)))).elim
        let jOf (u : V) (hu : u ∈ B) : Fin k := ((hP₀_cov u).mp hu).choose
        have hjOf_mem : ∀ (u : V) (hu : u ∈ B), u ∈ P₀ (jOf u hu) := fun u hu ↦
          ((hP₀_cov u).mp hu).choose_spec
        let φ : V → V := fun u ↦ if hu : u ∈ B then bRep (τ i₀ (jOf u hu)) else u
        have hinj : Set.InjOn φ K := fun u₁ hu₁ u₂ hu₂ hφ ↦ by
          by_cases h₁ : u₁ ∈ B <;> by_cases h₂ : u₂ ∈ B
          · by_contra hne
            have hj_ne := (hP₀_adj _ _ u₁ (hjOf_mem u₁ h₁) u₂ (hjOf_mem u₂ h₂)).mp
              ((hG₂_B h₁ h₂).mp (hK hu₁ hu₂ hne))
            simp only [φ, h₁, h₂, ↓reduceDIte] at hφ
            exact G₁.loopless.irrefl _
              (hφ ▸ (hP₀_adj _ _ _ (hbRep _) _ (hbRep _)).mpr ((τ i₀).injective.ne hj_ne))
          · simp only [φ, h₁, h₂, ↓reduceDIte] at hφ; exact (h₂ (hφ ▸ hbRepB _)).elim
          · simp only [φ, h₁, h₂, ↓reduceDIte] at hφ; exact (h₁ (hφ.symm ▸ hbRepB _)).elim
          · simp only [φ, h₁, h₂, ↓reduceDIte] at hφ; exact hφ
        refine ⟨K.image φ, Finset.card_image_of_injOn hinj, fun a ha b hb hab ↦ ?_⟩
        obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨u₂, hu₂, rfl⟩ := Finset.mem_image.mp hb
        have hadj₂ := hK hu₁ hu₂ fun h ↦ hab (congrArg φ h)
        by_cases h₁ : u₁ ∈ B <;> by_cases h₂ : u₂ ∈ B
        · simp only [φ, h₁, h₂, ↓reduceDIte]
          exact (hP₀_adj _ _ _ (hbRep _) _ (hbRep _)).mpr ((τ i₀).injective.ne
            ((hP₀_adj _ _ u₁ (hjOf_mem u₁ h₁) u₂ (hjOf_mem u₂ h₂)).mp ((hG₂_B h₁ h₂).mp hadj₂)))
        · simp only [φ, h₁, h₂, ↓reduceDIte]
          exact ((hG₂_cross (hK_out hu₂ h₂) (hjOf_mem u₁ h₁)).mp hadj₂.symm).symm
        · simp only [φ, h₁, h₂, ↓reduceDIte]
          exact (hG₂_cross (hK_out hu₁ h₁) (hjOf_mem u₂ h₂)).mp hadj₂
        · simp only [φ, h₁, h₂, ↓reduceDIte]
          exact (hG₁_compl h₁ h₂).mpr ((hG₂_compl h₁ h₂).mp hadj₂)
      ).trans hG₁_ω
    have hG₂_ν : G₂.maxMatchingSize ≤ s :=
      (hdecomp.congr_of_adj_compl hG₂_compl).maxMatchingSize_le.trans hs
    have hG₂_edges : G₂.edgeSet.ncard = G.edgeSet.ncard := by
      refine le_antisymm (hmax G₂ hG₂_ω hG₂_ν) (hG₁_edges ▸ ?_)
      have hdom : Finset.univ \ (Finset.univ \ B) = Finset.univ.biUnion P₀ :=
        (Finset.sdiff_sdiff_eq_self (Finset.subset_univ B)).trans hP₀_union.symm
      refine ncard_edgeSet_le_of_split (Finset.univ \ B)
        (fun x hx y hy ↦ (hG₁_compl (Finset.mem_sdiff.mp hx).2 (Finset.mem_sdiff.mp hy).2).trans
          (hG₂_compl (Finset.mem_sdiff.mp hx).2 (Finset.mem_sdiff.mp hy).2).symm)
        (fun x hx y hy ↦ (hG₂_B
          (by_contra fun h ↦ hx (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, h⟩))
          (by_contra fun h ↦ hy (Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, h⟩))).symm)
        fun x hx ↦ ?_
      obtain ⟨i, hxA⟩ := (hcovA x).resolve_left (Finset.mem_sdiff.mp hx).2
      rw [Finset.sum_congr hdom fun _ _ ↦ rfl, Finset.sum_congr hdom fun _ _ ↦ rfl,
        Finset.sum_biUnion (fun a _ b _ hab ↦ hP₀_disj hab),
        Finset.sum_biUnion (fun a _ b _ hab ↦ hP₀_disj hab)]
      have hsum₁ : (∑ j : Fin k, ∑ y ∈ P₀ j, if G₁.Adj x y then 1 else 0) =
          ∑ j : Fin k, if G₁.Adj x (bRep j) then #(P₀ j) else 0 :=
        Finset.sum_congr rfl fun j _ ↦ by
          trans ∑ _y ∈ P₀ j, if G₁.Adj x (bRep j) then 1 else 0
          · exact Finset.sum_congr rfl fun y hy ↦ by simp only [hG₁_part_adj j hy x]
          · split_ifs <;> simp
      have hsum₂ : (∑ j : Fin k, ∑ y ∈ P₀ j, if G₂.Adj x y then 1 else 0) =
          ∑ j : Fin k, if G₁.Adj x (bRep (τ i j)) then #(P₀ j) else 0 :=
        Finset.sum_congr rfl fun j _ ↦ by
          trans ∑ _y ∈ P₀ j, if G₁.Adj x (bRep (τ i j)) then 1 else 0
          · exact Finset.sum_congr rfl fun y hy ↦ by simp only [hG₂_cross hxA hy]
          · split_ifs <;> simp
      rw [hsum₁, hsum₂]
      by_cases hsel : jSel i = lastK
      · simp_rw [show ∀ j : Fin k, τ i j = j from fun j ↦ by simp [τ, hsel]]; exact le_rfl
      · have hx_last : G₁.Adj x (bRep lastK) := hjSel_all_last hsel x hxA
        have hmem_j : jSel i ∈ (Finset.univ : Finset (Fin k)).erase lastK :=
          Finset.mem_erase.mpr ⟨hsel, Finset.mem_univ _⟩
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ lastK), ← Finset.add_sum_erase _ _ hmem_j,
          ← Finset.add_sum_erase _ (fun j ↦ if G₁.Adj x (bRep (τ i j)) then #(P₀ j) else 0)
            (Finset.mem_univ lastK),
          ← Finset.add_sum_erase _ (fun j ↦ if G₁.Adj x (bRep (τ i j)) then #(P₀ j) else 0) hmem_j]
        have hrest : (∑ j ∈ (Finset.univ.erase lastK).erase (jSel i),
              if G₁.Adj x (bRep j) then #(P₀ j) else 0) =
            ∑ j ∈ (Finset.univ.erase lastK).erase (jSel i),
              if G₁.Adj x (bRep (τ i j)) then #(P₀ j) else 0 :=
          Finset.sum_congr rfl fun j hj ↦ by
            rw [show τ i j = j from Equiv.swap_apply_of_ne_of_ne (Finset.mem_erase.mp hj).1
              (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1]
        have hcard_le : #(P₀ lastK) ≤ #(P₀ (jSel i)) :=
          hP₀_anti (show jSel i ≤ lastK from show (jSel i).1 ≤ k - 1 by omega)
        rw [hrest, show τ i lastK = jSel i from Equiv.swap_apply_right _ _,
          show τ i (jSel i) = lastK from Equiv.swap_apply_left _ _]
        simp only [hx_last, ↓reduceIte]; split_ifs <;> omega
    refine ⟨G₂, P₀, hG₂_ω, hG₂_ν, hG₂_edges, hG₂_compl, hP₀_disj, hP₀_cov, hP₀_anti,
      fun j₁ j₂ u hu v hv _ ↦ (hG₂_B (hP₀_sub j₁ hu) (hP₀_sub j₂ hv)).trans
        (hP₀_adj j₁ j₂ u hu v hv), fun i ↦ ?_⟩
    obtain ⟨v, hvA, hvn⟩ := hjSel_witness i
    refine ⟨v, hvA, fun b hb ↦ ?_⟩
    rw [hG₂_cross hvA hb, show τ i lastK = jSel i from Equiv.swap_apply_right _ _]; exact hvn

end AntitoneKPartition

/-! ### 5. Concrete `[Nontrivial]` Witnesses and Sharpness on `Fin 3` -/

section Witnesses

private lemma connected_induce_singleton_fin3 (G : SimpleGraph (Fin 3)) (v : Fin 3) :
    (G.induce (({v} : Finset (Fin 3)) : Set (Fin 3))).Connected := by
  have : Nonempty (({v} : Finset (Fin 3)) : Set (Fin 3)) := ⟨⟨v, Finset.mem_singleton_self v⟩⟩
  refine Connected.mk fun x y ↦ ?_
  have hxy : x = y :=
    Subtype.ext ((Finset.mem_singleton.mp x.2).trans (Finset.mem_singleton.mp y.2).symm)
  subst hxy; exact Reachable.refl _

/-- Positive `[Nontrivial]` witness on `Fin 3` (`(pathGraph 3)ᶜ` and `pathGraph 3`): in
`(pathGraph 3)ᶜ` (single edge `{0, 2}`, isolated vertex `1`), replacing `1`'s neighborhood by `0`'s
(`G.replaceVertex 0 1`) yields a `2`-edge path of clique number `2`. -/
theorem replaceVertex_witness_pathGraph3_compl :
    let G : SimpleGraph (Fin 3) := (pathGraph 3)ᶜ
    ¬ G.Adj 0 1 ∧ #G.edgeFinset = 1 ∧ G.degree 1 = 0 ∧ G.degree 0 = 1 ∧
      #(G.replaceVertex 0 1).edgeFinset = 2 ∧ (G.replaceVertex 0 1).cliqueNum ≤ 2 := by
  let G : SimpleGraph (Fin 3) := (pathGraph 3)ᶜ
  have hω : G.cliqueNum ≤ 2 := by
    rw [cliqueNum_le_iff_cliqueFree_succ]; intro K hK
    have hcard_univ : K = Finset.univ := Finset.eq_univ_of_card K hK.card_eq
    subst hcard_univ
    exact (by decide : ¬ G.Adj 0 1)
      (hK.isClique (Finset.mem_univ 0) (Finset.mem_univ 1) (by decide))
  exact ⟨by decide, by decide, by decide, by decide, by decide,
    (cliqueNum_replaceVertex_le 0 1).trans hω⟩

/-- Hypothesis-sharpness witness on `pathGraph 3` (`Fin 3`): adjacent vertices `0` and `1` satisfy
`(pathGraph 3).Adj 1 0`, `#(pathGraph 3).edgeFinset = 2`, `degree 0 = 1`, `degree 1 = 2`, yet
`#((pathGraph 3).replaceVertex 1 0).edgeFinset = 2`, refuting
`card_edgeFinset_replaceVertex_add_degree` when `¬ G.Adj s t` is omitted. -/
theorem replaceVertex_not_adj_sharpness_pathGraph3 :
    (pathGraph 3).Adj 1 0 ∧
      #((pathGraph 3).replaceVertex 1 0).edgeFinset + (pathGraph 3).degree 0 ≠
        #(pathGraph 3).edgeFinset + (pathGraph 3).degree 1 := by decide

/-- Positive `[Nontrivial]` witness on `Fin 3` (`pathGraph 3`): deleting `{1}` leaves the two odd
singleton components `{0}` and `{2}` satisfying `IsOddComponentDecomposition`. -/
theorem isOddComponentDecomposition_witness_pathGraph3 :
    IsOddComponentDecomposition (pathGraph 3) {1}
      (fun i : Fin 2 ↦ if i.1 = 0 then {0} else {2}) := by
  refine isOddComponentDecomposition_iff.mpr
    ⟨fun i ↦ ?_, fun i j hij ↦ ?_, fun v ↦ ?_, fun i ↦ ?_, fun i j hij u hu v hv ↦ ?_,
      fun i ↦ ?_⟩
  · fin_cases i <;> decide
  · fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | decide
  · fin_cases v; exacts [Or.inr ⟨0, by decide⟩, Or.inl (by decide), Or.inr ⟨1, by decide⟩]
  · fin_cases i
    exacts [connected_induce_singleton_fin3 (pathGraph 3) 0,
      connected_induce_singleton_fin3 (pathGraph 3) 2]
  · fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · obtain rfl := Finset.mem_singleton.mp hu; obtain rfl := Finset.mem_singleton.mp hv; decide
    · obtain rfl := Finset.mem_singleton.mp hu; obtain rfl := Finset.mem_singleton.mp hv; decide
    · exact (hij rfl).elim
  · fin_cases i <;> decide

/-- Negative `[Nontrivial]` witness on `Fin 3` (`pathGraph 3`): deleting `{0}` leaves `{1, 2}` of
even cardinality `2`, refuting `IsOddComponentDecomposition`. -/
theorem not_isOddComponentDecomposition_pathGraph3_singleton :
    ¬ IsOddComponentDecomposition (pathGraph 3) {0}
      (fun _ : Fin 1 ↦ ({1, 2} : Finset (Fin 3))) := by
  intro h; have hodd := (isOddComponentDecomposition_iff.mp h).2.2.2.2.2 0
  rw [show #({1, 2} : Finset (Fin 3)) = 2 by decide] at hodd
  exact (Nat.not_odd_iff_even.mpr ⟨1, rfl⟩) hodd

end Witnesses

end Papers.arxiv_2210_15076
