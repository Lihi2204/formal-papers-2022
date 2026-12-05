module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
François Pitois, Mohammed Haddad, Hamida Seba, Olivier Togni, "Hypergraphs with Polynomial
Representation: Introducing r-splits", arXiv:2212.13822 (v1), https://arxiv.org/abs/2212.13822.
Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Data.Finset.Card
public import Papers.arxiv_2212_13822.ClosureSystem
public import Papers.arxiv_2212_13822.RSplits

import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Essential Hyperedges and Polynomial Representation of $r$-Splits

This module formalizes the hypergraph of $r$-splits $H_r(G)$ and Section 2 of Pitois, Haddad,
Seba, and Togni, *Hypergraphs with Polynomial Representation: Introducing $r$-splits*
(`arXiv:2212.13822v1`), proving that every $r$-closed hypergraph on $n$ vertices (and in
particular $H_r(G)$ for any $r$-rank connected graph $G$) is generated under
$\langle \cdot \rangle_r$ by at most $\binom{n}{r+1} \le n^{r+1}$ essential hyperedges.

## Main declarations

* `Papers.arxiv_2212_13822.rSplitHypergraph`: the hypergraph $H_r(G)$ whose hyperedges are all
  $r$-splits of `G`.
* `Papers.arxiv_2212_13822.isKr_rSplitHypergraph`: for an $r$-rank connected finite graph `G`,
  `rSplitHypergraph G r` belongs to $\mathbb{K}_r(n)$.
* `Papers.arxiv_2212_13822.IsKr.inter_mem_of_two_mul_ncard_le`: Lemma 6, closure of
  $\mathbb{K}_r(n)$ under intersections of hyperedges of cardinality $\le n / 2$.
* `Papers.arxiv_2212_13822.smallSuperEdges`,
  `Papers.arxiv_2212_13822.IsKr.sInter_mem_smallSuperEdges`: Corollary 1, existence of a unique
  smallest hyperedge in $H \in \mathbb{K}_r(n)$ containing `X` of cardinality $\le n / 2$.
* `Papers.arxiv_2212_13822.phiMap`, `Papers.arxiv_2212_13822.essentialEdges`,
  `Papers.arxiv_2212_13822.essentialSubhypergraph`: Definition 6, the partial canonical selector
  $\varphi_H$ on $(r+1)$-element subsets and the essential subhypergraph of `H`.
* `Papers.arxiv_2212_13822.IsKr.iUnion_fin_mem`,
  `Papers.arxiv_2212_13822.IsKr.exists_essential_closure_of_le_half`,
  `Papers.arxiv_2212_13822.IsKr.exists_essential_closure_of_half_le`,
  `Papers.arxiv_2212_13822.mem_rClosure_empty_of_ncard_le_or_sub_le`: Lemma 7, Corollaries 2–3,
  and Lemma 8.
* `Papers.arxiv_2212_13822.IsKr.exists_essential_list_rClosure_eq`,
  `Papers.arxiv_2212_13822.IsKr.exists_rClosure_eq_and_size_le`: Lemma 9 and Corollary 4.
* `Papers.arxiv_2212_13822.IsRankConnected.exists_rClosure_eq_rSplitHypergraph_and_size_le`,
  `Papers.arxiv_2212_13822.exists_poly_rep_rSplitHypergraph`,
  `Papers.arxiv_2212_13822.cycleGraph_five_poly_rep_witness`: Theorem 1
  and its concrete $C_5$ witness.

## Source correspondence

* Section 1.2 & Line 781 (`introducing-r-splits.tex`):
  `Papers.arxiv_2212_13822.rSplitHypergraph`, `Papers.arxiv_2212_13822.isKr_rSplitHypergraph`.
*  (Lemma 6):
  `Papers.arxiv_2212_13822.IsKr.inter_mem_of_two_mul_ncard_le`,
  `Papers.arxiv_2212_13822.IsKr.inter_mem_of_ncard_le_div`.
*  (Corollary 1): `Papers.arxiv_2212_13822.smallSuperEdges`,
  `Papers.arxiv_2212_13822.IsKr.sInter_mem_smallSuperEdges`.
*  (Definition 6): `Papers.arxiv_2212_13822.phiMap`,
  `Papers.arxiv_2212_13822.essentialEdges`, `Papers.arxiv_2212_13822.essentialSubhypergraph`.
*  (Lemma 7): `Papers.arxiv_2212_13822.IsKr.iUnion_fin_mem`.
*  (Corollary 2):
  `Papers.arxiv_2212_13822.IsKr.exists_essential_closure_of_le_half`.
*  (Corollary 3):
  `Papers.arxiv_2212_13822.IsKr.exists_essential_closure_of_half_le`.
*  (Lemma 8):
  `Papers.arxiv_2212_13822.mem_rClosure_empty_of_ncard_le_or_sub_le`.
*  (Lemma 9):
  `Papers.arxiv_2212_13822.IsKr.exists_essential_list_rClosure_eq`.
*  (Corollary 4):
  `Papers.arxiv_2212_13822.IsKr.exists_rClosure_eq_and_size_le`.
*  (Theorem 1):
  `Papers.arxiv_2212_13822.IsRankConnected.exists_rClosure_eq_rSplitHypergraph_and_size_le`,
  `Papers.arxiv_2212_13822.exists_poly_rep_rSplitHypergraph`,
  `Papers.arxiv_2212_13822.cycleGraph_five_poly_rep_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_13822

open SimpleGraph Hypergraph

section RSplitHypergraph

variable {V : Type*}

/-- The hypergraph $H_r(G)$ on vertex set `Set.univ` whose hyperedges are all $r$-splits of
`G`. -/
@[expose]
def rSplitHypergraph (G : SimpleGraph V) (r : ℕ) : Hypergraph V :=
  ofEdgeSet {X : Set V | IsRSplit G r X}

/-- Definitional unfolding of `rSplitHypergraph`. -/
lemma rSplitHypergraph_def (G : SimpleGraph V) (r : ℕ) :
    rSplitHypergraph G r = ofEdgeSet {X : Set V | IsRSplit G r X} := rfl

/-- The vertex set of `rSplitHypergraph G r` is `Set.univ`. -/
@[simp]
theorem rSplitHypergraph_vertexSet (G : SimpleGraph V) (r : ℕ) :
    (rSplitHypergraph G r).vertexSet = Set.univ := rfl

/-- The hyperedge set of `rSplitHypergraph G r` is `{X : Set V | IsRSplit G r X}`. -/
@[simp]
theorem rSplitHypergraph_edgeSet (G : SimpleGraph V) (r : ℕ) :
    (rSplitHypergraph G r).edgeSet = {X : Set V | IsRSplit G r X} := rfl

/-- Membership in `(rSplitHypergraph G r).edgeSet` characterizes $r$-splits of `G`. -/
@[grind =]
theorem mem_rSplitHypergraph_edgeSet_iff {G : SimpleGraph V} {r : ℕ} {X : Set V} :
    X ∈ (rSplitHypergraph G r).edgeSet ↔ IsRSplit G r X := Iff.rfl

/-- For any finite $r$-rank connected graph `G`, the hypergraph `rSplitHypergraph G r` of its
$r$-splits belongs to $\mathbb{K}_r(n)$. -/
theorem isKr_rSplitHypergraph [Finite V] {G : SimpleGraph V} {r : ℕ}
    (hG : IsRankConnected G r) : IsKr (rSplitHypergraph G r) r := by
  rw [isKr_def]
  refine ⟨rfl, fun X hX ↦ isRSplit_of_ncard_le G hX,
    fun A hA ↦ (isRSplit_compl G r A).mpr hA,
    fun A hA B hB hinter ↦ hG.isRSplit_union hA hB hinter⟩

/-- For any finite $r$-rank connected graph `G`, `rSplitHypergraph G r` is $r$-closed. -/
theorem isRClosed_rSplitHypergraph [Finite V] {G : SimpleGraph V} {r : ℕ}
    (hG : IsRankConnected G r) : IsRClosed (rSplitHypergraph G r) r :=
  isRClosed_iff_isKr.mpr (isKr_rSplitHypergraph hG)

end RSplitHypergraph

section SmallIntersections

variable {V : Type*}

/-- Lemma 6: in `H ∈ \mathbb{K}_r(n)`, if two hyperedges `A`
and `B` satisfy `2 * A.ncard ≤ Fintype.card V` and `2 * B.ncard ≤ Fintype.card V`, then
`A ∩ B ∈ E(H)`. -/
theorem IsKr.inter_mem_of_two_mul_ncard_le [Fintype V] {H : Hypergraph V} {r : ℕ}
    (hH : IsKr H r) {A B : Set V} (hA : A ∈ E(H)) (hB : B ∈ E(H))
    (hAn : 2 * A.ncard ≤ Fintype.card V) (hBn : 2 * B.ncard ≤ Fintype.card V) :
    A ∩ B ∈ E(H) := by
  by_cases hinter : (A ∩ B).ncard ≤ r
  · exact hH.mem_of_ncard_le hinter
  · have hlt : r + 1 ≤ (A ∩ B).ncard := by omega
    have huni : (A ∪ B).ncard + (A ∩ B).ncard = A.ncard + B.ncard :=
      Set.ncard_union_add_ncard_inter A B
    have hsum : (A ∪ B).ncard + (A ∪ B)ᶜ.ncard = Fintype.card V := by
      simpa [Set.ncard_univ] using Set.ncard_add_ncard_compl (A ∪ B)
    have hcu : r ≤ (A ∪ B)ᶜ.ncard := by omega
    exact hH.inter_mem_of_le_compl_union_ncard hA hB hcu

/-- Floor-division form of Lemma 6 (`A.ncard ≤ Fintype.card V / 2`). -/
theorem IsKr.inter_mem_of_ncard_le_div [Fintype V] {H : Hypergraph V} {r : ℕ}
    (hH : IsKr H r) {A B : Set V} (hA : A ∈ E(H)) (hB : B ∈ E(H))
    (hAn : A.ncard ≤ Fintype.card V / 2) (hBn : B.ncard ≤ Fintype.card V / 2) :
    A ∩ B ∈ E(H) :=
  hH.inter_mem_of_two_mul_ncard_le hA hB
    (by rw [mul_comm]; exact (Nat.le_div_iff_mul_le zero_lt_two).mp hAn)
    (by rw [mul_comm]; exact (Nat.le_div_iff_mul_le zero_lt_two).mp hBn)

/-- The family `\mathcal{A}` of hyperedges `A ∈ E(H)` containing `X` with
`2 * A.ncard ≤ Fintype.card V`. -/
@[expose]
def smallSuperEdges [Fintype V] (H : Hypergraph V) (X : Set V) : Set (Set V) :=
  {A ∈ E(H) | X ⊆ A ∧ 2 * A.ncard ≤ Fintype.card V}

/-- Definitional unfolding of `smallSuperEdges`. -/
lemma smallSuperEdges_def [Fintype V] (H : Hypergraph V) (X : Set V) :
    smallSuperEdges H X = {A ∈ E(H) | X ⊆ A ∧ 2 * A.ncard ≤ Fintype.card V} := rfl

/-- Membership characterization for `smallSuperEdges`. -/
@[grind =]
theorem mem_smallSuperEdges_iff [Fintype V] {H : Hypergraph V} {X A : Set V} :
    A ∈ smallSuperEdges H X ↔ A ∈ E(H) ∧ X ⊆ A ∧ 2 * A.ncard ≤ Fintype.card V := Iff.rfl

private lemma sInter_finset_mem_smallSuperEdges [Fintype V] {H : Hypergraph V} {r : ℕ}
    (hH : IsKr H r) (X : Set V) (ℱ : Finset (Set V)) (hne : ℱ.Nonempty)
    (hℱ : ∀ A ∈ ℱ, A ∈ smallSuperEdges H X) :
    ⋂₀ (ℱ : Set (Set V)) ∈ smallSuperEdges H X := by
  induction hne using Finset.Nonempty.cons_induction with
  | singleton A =>
    simpa using hℱ A (Finset.mem_singleton_self A)
  | cons A ℱ' hA hne' ih =>
    have hA' : A ∈ smallSuperEdges H X := hℱ A (Finset.mem_cons_self A ℱ')
    have hIH : ⋂₀ (ℱ' : Set (Set V)) ∈ smallSuperEdges H X :=
      ih (fun B hB ↦ hℱ B (Finset.mem_cons_of_mem hB))
    have hcons : (Finset.cons A ℱ' hA : Set (Set V)) = insert A (ℱ' : Set (Set V)) := by
      simp
    rw [hcons, Set.sInter_insert]
    refine ⟨hH.inter_mem_of_two_mul_ncard_le hA'.1 hIH.1 hA'.2.2 hIH.2.2,
      Set.subset_inter hA'.2.1 hIH.2.1, ?_⟩
    exact (Nat.mul_le_mul_left 2
      (Set.ncard_le_ncard Set.inter_subset_left (Set.toFinite A))).trans hA'.2.2

/-- Corollary 1: for `H ∈ \mathbb{K}_r(n)` and `X : Set V`, if
`smallSuperEdges H X` is nonempty, then `⋂₀ smallSuperEdges H X` belongs to
`smallSuperEdges H X`. -/
theorem IsKr.sInter_mem_smallSuperEdges [Fintype V] {H : Hypergraph V} {r : ℕ}
    (hH : IsKr H r) {X : Set V} (hne : (smallSuperEdges H X).Nonempty) :
    ⋂₀ smallSuperEdges H X ∈ smallSuperEdges H X := by
  have hfin : (smallSuperEdges H X).Finite := Set.toFinite _
  have hne' : hfin.toFinset.Nonempty := hfin.toFinset_nonempty.mpr hne
  have hs : ⋂₀ (hfin.toFinset : Set (Set V)) ∈ smallSuperEdges H X :=
    sInter_finset_mem_smallSuperEdges hH X hfin.toFinset hne'
      (fun A hA ↦ hfin.mem_toFinset.mp hA)
  simpa [hfin.coe_toFinset] using hs

/-- Every element of `smallSuperEdges H X` contains `⋂₀ smallSuperEdges H X`. -/
theorem sInter_smallSuperEdges_subset [Fintype V] {H : Hypergraph V} {X A : Set V}
    (hA : A ∈ smallSuperEdges H X) : ⋂₀ smallSuperEdges H X ⊆ A :=
  Set.sInter_subset_of_mem hA

end SmallIntersections

section EssentialEdges

variable {V : Type*}

/-- Definition 6: the canonical partial map `\varphi_H` sending a
vertex subset `X` with `X.ncard = r + 1` to the unique smallest hyperedge `A ∈ E(H)` containing
`X` with `2 * A.ncard ≤ Fintype.card V` when such a hyperedge exists, and `none` otherwise. -/
@[expose]
noncomputable def phiMap [Fintype V] (H : Hypergraph V) (r : ℕ) (X : Set V) :
    Option (Set V) :=
  let _ := Classical.propDecidable
  if X.ncard = r + 1 ∧ (smallSuperEdges H X).Nonempty then
    some (⋂₀ smallSuperEdges H X)
  else none

/-- Definitional unfolding of `phiMap`. -/
lemma phiMap_def [Fintype V] (H : Hypergraph V) (r : ℕ) (X : Set V) :
    phiMap H r X =
      (let _ := Classical.propDecidable
       if X.ncard = r + 1 ∧ (smallSuperEdges H X).Nonempty then
         some (⋂₀ smallSuperEdges H X)
       else none) := rfl

/-- Characterization of `phiMap H r X = some A`. -/
theorem phiMap_eq_some_iff [Fintype V] {H : Hypergraph V} {r : ℕ} {X A : Set V} :
    phiMap H r X = some A ↔
      X.ncard = r + 1 ∧ (smallSuperEdges H X).Nonempty ∧ A = ⋂₀ smallSuperEdges H X := by
  classical
  rw [phiMap_def]
  split_ifs with h
  · simp [h, eq_comm]
  · simp only [false_iff]
    tauto

/-- Characterization of `phiMap H r X = none`. -/
theorem phiMap_eq_none_iff [Fintype V] {H : Hypergraph V} {r : ℕ} {X : Set V} :
    phiMap H r X = none ↔ ¬ (X.ncard = r + 1 ∧ (smallSuperEdges H X).Nonempty) := by
  classical
  rw [phiMap_def]
  split_ifs with h
  · simp [h]
  · simp [h]

/-- When `H ∈ \mathbb{K}_r(n)` and `phiMap H r X = some A`, `A ∈ smallSuperEdges H X`. -/
theorem IsKr.phiMap_mem_smallSuperEdges [Fintype V] {H : Hypergraph V} {r : ℕ}
    (hH : IsKr H r) {X A : Set V} (hphi : phiMap H r X = some A) :
    A ∈ smallSuperEdges H X := by
  obtain ⟨_, hne, rfl⟩ := phiMap_eq_some_iff.mp hphi
  exact hH.sInter_mem_smallSuperEdges hne

/-- When `H ∈ \mathbb{K}_r(n)` and `phiMap H r X = some A`, `A` is a hyperedge of `H`. -/
theorem IsKr.phiMap_mem_edgeSet [Fintype V] {H : Hypergraph V} {r : ℕ}
    (hH : IsKr H r) {X A : Set V} (hphi : phiMap H r X = some A) : A ∈ E(H) :=
  (hH.phiMap_mem_smallSuperEdges hphi).1

/-- When `H ∈ \mathbb{K}_r(n)` and `phiMap H r X = some A`, `X ⊆ A`. -/
theorem IsKr.subset_of_phiMap_eq_some [Fintype V] {H : Hypergraph V} {r : ℕ}
    (hH : IsKr H r) {X A : Set V} (hphi : phiMap H r X = some A) : X ⊆ A :=
  (hH.phiMap_mem_smallSuperEdges hphi).2.1

/-- When `H ∈ \mathbb{K}_r(n)` and `phiMap H r X = some A`, `A ⊆ B` for every `B ∈ E(H)`
containing `X` with `2 * B.ncard ≤ Fintype.card V`. -/
theorem IsKr.phiMap_subset_of_mem [Fintype V] {H : Hypergraph V} {r : ℕ}
    (hH : IsKr H r) {X A B : Set V} (hphi : phiMap H r X = some A)
    (hB : B ∈ E(H)) (hXB : X ⊆ B) (hBn : 2 * B.ncard ≤ Fintype.card V) : A ⊆ B := by
  have _ := hH
  obtain ⟨_, _, rfl⟩ := phiMap_eq_some_iff.mp hphi
  exact sInter_smallSuperEdges_subset ⟨hB, hXB, hBn⟩

/-- When `X.ncard = r + 1` and `B ∈ E(H)` satisfies `X ⊆ B` and `2 * B.ncard ≤ Fintype.card V`,
`phiMap H r X` is defined and returns a hyperedge contained in `B`. -/
theorem IsKr.exists_phiMap_subset [Fintype V] {H : Hypergraph V} {r : ℕ}
    (hH : IsKr H r) {X B : Set V} (hX : X.ncard = r + 1)
    (hB : B ∈ E(H)) (hXB : X ⊆ B) (hBn : 2 * B.ncard ≤ Fintype.card V) :
    ∃ A : Set V, phiMap H r X = some A ∧ X ⊆ A ∧ A ⊆ B := by
  have hne : (smallSuperEdges H X).Nonempty := ⟨B, hB, hXB, hBn⟩
  refine ⟨⋂₀ smallSuperEdges H X, phiMap_eq_some_iff.mpr ⟨hX, hne, rfl⟩, ?_, ?_⟩
  · exact (hH.sInter_mem_smallSuperEdges hne).2.1
  · exact sInter_smallSuperEdges_subset ⟨hB, hXB, hBn⟩

/-- The set of essential hyperedges of `H`: all hyperedges `A` of the form `\varphi_H(X)` for
some `X : Set V` (with `X.ncard = r + 1`). -/
@[expose]
def essentialEdges [Fintype V] (H : Hypergraph V) (r : ℕ) : Set (Set V) :=
  {A : Set V | ∃ X : Set V, phiMap H r X = some A}

/-- Definitional unfolding of `essentialEdges`. -/
lemma essentialEdges_def [Fintype V] (H : Hypergraph V) (r : ℕ) :
    essentialEdges H r = {A : Set V | ∃ X : Set V, phiMap H r X = some A} := rfl

/-- Membership characterization for `essentialEdges`. -/
@[grind =]
theorem mem_essentialEdges_iff [Fintype V] {H : Hypergraph V} {r : ℕ} {A : Set V} :
    A ∈ essentialEdges H r ↔ ∃ X : Set V, phiMap H r X = some A := Iff.rfl

/-- The subhypergraph of `H` consisting of all essential hyperedges of `H`. -/
@[expose]
def essentialSubhypergraph [Fintype V] (H : Hypergraph V) (r : ℕ) : Hypergraph V :=
  ofEdgeSet (essentialEdges H r)

/-- Definitional unfolding of `essentialSubhypergraph`. -/
lemma essentialSubhypergraph_def [Fintype V] (H : Hypergraph V) (r : ℕ) :
    essentialSubhypergraph H r = ofEdgeSet (essentialEdges H r) := rfl

/-- The vertex set of `essentialSubhypergraph H r` is `Set.univ`. -/
@[simp]
theorem essentialSubhypergraph_vertexSet [Fintype V] (H : Hypergraph V) (r : ℕ) :
    (essentialSubhypergraph H r).vertexSet = Set.univ := rfl

/-- The edge set of `essentialSubhypergraph H r` is `essentialEdges H r`. -/
@[simp]
theorem essentialSubhypergraph_edgeSet [Fintype V] (H : Hypergraph V) (r : ℕ) :
    (essentialSubhypergraph H r).edgeSet = essentialEdges H r := rfl

/-- When `H ∈ \mathbb{K}_r(n)`, `essentialSubhypergraph H r` is a subhypergraph of `H`. -/
theorem IsKr.essentialSubhypergraph_isSubhypergraph [Fintype V] {H : Hypergraph V} {r : ℕ}
    (hH : IsKr H r) : (essentialSubhypergraph H r).IsSubhypergraph H := by
  refine ⟨hH.vertexSet_eq ▸ Set.Subset.rfl, ?_⟩
  rintro A ⟨X, hphi⟩
  exact hH.phiMap_mem_edgeSet hphi

/-- Bound on the number of essential hyperedges: `|(essentialEdges H r)| ≤ (Fintype.card V).choose
(r + 1)`. -/
theorem essentialEdges_ncard_le_choose [Fintype V] (H : Hypergraph V) (r : ℕ) :
    (essentialEdges H r).ncard ≤ (Fintype.card V).choose (r + 1) := by
  classical
  let S : Finset (Finset V) := (Finset.univ : Finset V).powersetCard (r + 1)
  let T : Finset (Set V) := S.image (fun X : Finset V ↦ ⋂₀ smallSuperEdges H (X : Set V))
  have hsub : essentialEdges H r ⊆ (T : Set (Set V)) := by
    rintro A ⟨X, hphi⟩
    obtain ⟨hXcard, _, rfl⟩ := phiMap_eq_some_iff.mp hphi
    have hXfin : X.Finite := Set.toFinite X
    have hcard : hXfin.toFinset.card = r + 1 := by
      rw [← Set.ncard_coe_finset, hXfin.coe_toFinset, hXcard]
    have hmemS : hXfin.toFinset ∈ S :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard⟩
    rw [Finset.mem_coe, Finset.mem_image]
    refine ⟨hXfin.toFinset, hmemS, ?_⟩
    rw [hXfin.coe_toFinset]
  calc
    (essentialEdges H r).ncard ≤ (T : Set (Set V)).ncard :=
      Set.ncard_le_ncard hsub (Set.toFinite _)
    _ = T.card := Set.ncard_coe_finset T
    _ ≤ S.card := Finset.card_image_le
    _ = (Fintype.card V).choose (r + 1) := by
      simp [S, Finset.card_powersetCard]

/-- Polynomial bound on the number of essential hyperedges:
`(essentialEdges H r).ncard ≤ (Fintype.card V) ^ (r + 1)`. -/
theorem essentialEdges_ncard_le_pow [Fintype V] (H : Hypergraph V) (r : ℕ) :
    (essentialEdges H r).ncard ≤ (Fintype.card V) ^ (r + 1) :=
  (essentialEdges_ncard_le_choose H r).trans (Nat.choose_le_pow (Fintype.card V) (r + 1))

end EssentialEdges

section UnionClosureAndMainTheorem

variable {V : Type*}

/-- Lemma 7: in `H ∈ \mathbb{K}_r(n)`, if `A_1, \dots, A_k` are
hyperedges of `H` such that `r ≤ (A_i ∩ A_{i+1}).ncard` for all `i + 1 < k`, then `⋃ i, A i`
is a hyperedge of `H`. -/
theorem IsKr.iUnion_fin_mem [Finite V] {H : Hypergraph V} {r : ℕ} (hH : IsKr H r)
    {k : ℕ} (A : Fin k → Set V) (hA : ∀ i, A i ∈ E(H))
    (hinter : ∀ i : Fin k, (h : i.1 + 1 < k) → r ≤ (A i ∩ A ⟨i.1 + 1, h⟩).ncard) :
    (⋃ i, A i) ∈ E(H) := by
  induction k with
  | zero =>
    have hemp : (⋃ i : Fin 0, A i) = ∅ := by ext x; simp
    rw [hemp]
    exact hH.mem_of_ncard_le (by simp)
  | succ k ih =>
    cases k with
    | zero =>
      have h0 : (⋃ i : Fin 1, A i) = A 0 := by
        ext x
        simp [Fin.exists_fin_one]
      rw [h0]
      exact hA 0
    | succ k' =>
      let A' : Fin (k' + 1) → Set V := fun i ↦ A i.castSucc
      have hA' : (⋃ i : Fin (k' + 1), A' i) ∈ E(H) :=
        ih A' (fun i ↦ hA _) (fun i hi ↦ hinter i.castSucc (by simp; omega))
      have hunion : (⋃ i : Fin (k' + 2), A i) =
          (⋃ i : Fin (k' + 1), A' i) ∪ A (Fin.last (k' + 1)) := by
        ext x
        simp only [Set.mem_iUnion, Set.mem_union, A']
        constructor
        · rintro ⟨i, hx⟩
          refine Fin.lastCases (fun hx' ↦ Or.inr hx') (fun j hx' ↦ Or.inl ⟨j, hx'⟩) i hx
        · rintro (⟨j, hx⟩ | hx)
          · exact ⟨j.castSucc, hx⟩
          · exact ⟨Fin.last (k' + 1), hx⟩
      have hsub : A (Fin.last k').castSucc ∩ A (Fin.last (k' + 1)) ⊆
          (⋃ i : Fin (k' + 1), A' i) ∩ A (Fin.last (k' + 1)) := by
        rintro x ⟨hx1, hx2⟩
        exact ⟨Set.mem_iUnion.mpr ⟨Fin.last k', hx1⟩, hx2⟩
      have hk1 : (Fin.last k').castSucc.1 + 1 < k' + 2 := by simp
      have hinter' : r ≤
          ((⋃ i : Fin (k' + 1), A' i) ∩ A (Fin.last (k' + 1))).ncard :=
        (hinter (Fin.last k').castSucc hk1).trans (Set.ncard_le_ncard hsub (Set.toFinite _))
      rw [hunion]
      exact hH.union_mem_of_le_inter_ncard hA' (hA (Fin.last (k' + 1))) hinter'

/-- Corollary 2: for `H ∈ \mathbb{K}_r(n)` and `A ∈ E(H)` with
`r + 1 ≤ A.ncard` and `2 * A.ncard ≤ Fintype.card V`, there exist a list `xs` of
`(r + 1)`-element vertex subsets and a hypergraph `H'` whose hyperedges are `{B | ∃ X ∈ xs,
phiMap H r X = some B}` such that `A ∈ E(rClosure r H')`. -/
theorem IsKr.exists_essential_closure_of_le_half [Fintype V] {H : Hypergraph V} {r : ℕ}
    (hH : IsKr H r) {A : Set V} (hA : A ∈ E(H))
    (hr : r + 1 ≤ A.ncard) (hn : 2 * A.ncard ≤ Fintype.card V) :
    ∃ (xs : List (Set V)) (H' : Hypergraph V),
      V(H') = Set.univ ∧
      E(H') = {B : Set V | ∃ X ∈ xs, phiMap H r X = some B} ∧
      A ∈ E(rClosure r H') := by
  let m : ℕ := A.ncard
  let e : Fin m ≃ A := (Set.toFinite A).equivFin.symm
  let k : ℕ := m - r
  let X : Fin k → Set V :=
    fun i ↦ Set.range (fun j : Fin (r + 1) ↦ (e ⟨i.1 + j.1, by omega⟩ : V))
  have hXcard : ∀ i : Fin k, (X i).ncard = r + 1 := by
    intro i
    have hinj : Function.Injective (fun j : Fin (r + 1) ↦ (e ⟨i.1 + j.1, by omega⟩ : V)) := by
      intro j₁ j₂ hj
      have heq : (⟨i.1 + j₁.1, by omega⟩ : Fin m) = ⟨i.1 + j₂.1, by omega⟩ :=
        e.injective (Subtype.ext hj)
      ext
      have := Fin.mk.inj heq
      omega
    exact (Set.ncard_range_of_injective hinj).trans (by simp)
  have hXsub : ∀ i : Fin k, X i ⊆ A := by
    rintro i _ ⟨j, rfl⟩
    exact (e _).2
  let B : Fin k → Set V := fun i ↦ ⋂₀ smallSuperEdges H (X i)
  have hphi : ∀ i : Fin k, phiMap H r (X i) = some (B i) := by
    intro i
    exact phiMap_eq_some_iff.mpr ⟨hXcard i, ⟨A, hA, hXsub i, hn⟩, rfl⟩
  have hXB : ∀ i : Fin k, X i ⊆ B i := fun i ↦ hH.subset_of_phiMap_eq_some (hphi i)
  have hBA : ∀ i : Fin k, B i ⊆ A :=
    fun i ↦ hH.phiMap_subset_of_mem (hphi i) hA (hXsub i) hn
  let xs : List (Set V) := List.ofFn X
  let H' : Hypergraph V := ofEdgeSet {E : Set V | ∃ X₀ ∈ xs, phiMap H r X₀ = some E}
  refine ⟨xs, H', rfl, rfl, ?_⟩
  have hBmem : ∀ i : Fin k, B i ∈ E(rClosure r H') := by
    intro i
    exact mem_rClosure_of_mem ⟨X i, List.mem_ofFn.mpr ⟨i, rfl⟩, hphi i⟩
  have hinter : ∀ i : Fin k, (hi : i.1 + 1 < k) → r ≤ (B i ∩ B ⟨i.1 + 1, hi⟩).ncard := by
    intro i hi
    let g : Fin r → V := fun t ↦ (e ⟨i.1 + 1 + t.1, by omega⟩ : V)
    have hinj : Function.Injective g := by
      intro t₁ t₂ ht
      have heq : (⟨i.1 + 1 + t₁.1, by omega⟩ : Fin m) = ⟨i.1 + 1 + t₂.1, by omega⟩ :=
        e.injective (Subtype.ext ht)
      ext
      have := Fin.mk.inj heq
      omega
    have gsub : Set.range g ⊆ B i ∩ B ⟨i.1 + 1, hi⟩ := by
      rintro u ⟨t, rfl⟩
      refine ⟨hXB i ⟨⟨t.1 + 1, by omega⟩, ?_⟩, hXB ⟨i.1 + 1, hi⟩ ⟨⟨t.1, by omega⟩, ?_⟩⟩
      · have hidx : i.1 + (t.1 + 1) = i.1 + 1 + t.1 := by omega
        simp [g, hidx]
      · simp [g]
    have hcard : r = (Set.range g).ncard :=
      ((Set.ncard_range_of_injective hinj).trans (by simp)).symm
    exact hcard.trans_le (Set.ncard_le_ncard gsub (Set.toFinite _))
  have hUnionEq : (⋃ i : Fin k, B i) = A := by
    apply Set.Subset.antisymm
    · exact Set.iUnion_subset hBA
    · intro a ha
      obtain ⟨⟨idx, hidx⟩, hidxEq⟩ : ∃ idx : Fin m, e idx = ⟨a, ha⟩ :=
        ⟨e.symm ⟨a, ha⟩, e.apply_symm_apply ⟨a, ha⟩⟩
      have haEq : (e ⟨idx, hidx⟩ : V) = a := congrArg Subtype.val hidxEq
      by_cases hlt : idx < k
      · refine Set.mem_iUnion.mpr ⟨⟨idx, hlt⟩, hXB ⟨idx, hlt⟩ ?_⟩
        exact ⟨⟨0, by omega⟩, by simp [haEq]⟩
      · have hkpos : 0 < k := by dsimp only [k]; omega
        let i₀ : Fin k := ⟨k - 1, by omega⟩
        let j₀ : Fin (r + 1) := ⟨idx - (k - 1), by dsimp only [k] at *; omega⟩
        refine Set.mem_iUnion.mpr ⟨i₀, hXB i₀ ⟨j₀, ?_⟩⟩
        have hsum : i₀.1 + j₀.1 = idx := by dsimp only [i₀, j₀, k] at *; omega
        simp [i₀, j₀, hsum, haEq]
  rw [← hUnionEq]
  exact (isKr_rClosure r H').iUnion_fin_mem B hBmem hinter

/-- Corollary 3: for `H ∈ \mathbb{K}_r(n)` and `A ∈ E(H)` with
`Fintype.card V ≤ 2 * A.ncard` and `A.ncard + r + 1 ≤ Fintype.card V`, there exist `xs` and
`H'` generated by `\varphi_H(X)` (`X ∈ xs`) such that `A ∈ E(rClosure r H')`. -/
theorem IsKr.exists_essential_closure_of_half_le [Fintype V] {H : Hypergraph V} {r : ℕ}
    (hH : IsKr H r) {A : Set V} (hA : A ∈ E(H))
    (hn : Fintype.card V ≤ 2 * A.ncard) (hsub : A.ncard + r + 1 ≤ Fintype.card V) :
    ∃ (xs : List (Set V)) (H' : Hypergraph V),
      V(H') = Set.univ ∧
      E(H') = {B : Set V | ∃ X ∈ xs, phiMap H r X = some B} ∧
      A ∈ E(rClosure r H') := by
  have hsum : A.ncard + Aᶜ.ncard = Fintype.card V := by
    simpa [Set.ncard_univ] using Set.ncard_add_ncard_compl A
  have hrB : r + 1 ≤ Aᶜ.ncard := by omega
  have hnB : 2 * Aᶜ.ncard ≤ Fintype.card V := by omega
  obtain ⟨xs, H', hV', hE', hmem⟩ :=
    hH.exists_essential_closure_of_le_half (hH.compl_mem hA) hrB hnB
  refine ⟨xs, H', hV', hE', ?_⟩
  simpa [compl_compl] using compl_mem_rClosure hmem

/-- Truncated-subtraction form of Corollary 3 (`A.ncard ≤ Fintype.card V - r - 1` with
`r + 1 ≤ Fintype.card V`). -/
theorem IsKr.exists_essential_closure_of_le_sub [Fintype V] {H : Hypergraph V} {r : ℕ}
    (hH : IsKr H r) {A : Set V} (hA : A ∈ E(H))
    (hn : Fintype.card V ≤ 2 * A.ncard) (hrV : r + 1 ≤ Fintype.card V)
    (hsub : A.ncard ≤ Fintype.card V - r - 1) :
    ∃ (xs : List (Set V)) (H' : Hypergraph V),
      V(H') = Set.univ ∧
      E(H') = {B : Set V | ∃ X ∈ xs, phiMap H r X = some B} ∧
      A ∈ E(rClosure r H') :=
  hH.exists_essential_closure_of_half_le hA hn (by omega)

/-- Lemma 8: every vertex subset `A` with `A.ncard ≤ r` or
`Fintype.card V - r ≤ A.ncard` belongs to `E(rClosure r (trivialOn Set.univ))`. -/
theorem mem_rClosure_empty_of_ncard_le_or_sub_le [Fintype V] (r : ℕ) {A : Set V}
    (hA : A.ncard ≤ r ∨ Fintype.card V - r ≤ A.ncard) :
    A ∈ E(rClosure r (trivialOn (Set.univ : Set V))) := by
  rcases hA with hle | hge
  · exact mem_rClosure_of_ncard_le r _ hle
  · exact (isKr_rClosure r _).mem_of_sub_ncard_le hge

/-- Lemma 9: every `H ∈ \mathbb{K}_r(n)` satisfies
`rClosure r (essentialSubhypergraph H r) = H`, and its essential hyperedges are enumerated by a
finite list `xs` of `(r + 1)`-element vertex subsets. -/
theorem IsKr.exists_essential_list_rClosure_eq [Fintype V] {H : Hypergraph V} {r : ℕ}
    (hH : IsKr H r) :
    ∃ xs : List (Set V),
      E(essentialSubhypergraph H r) = {B : Set V | ∃ X ∈ xs, phiMap H r X = some B} ∧
      rClosure r (essentialSubhypergraph H r) = H := by
  classical
  let S : Finset (Finset V) :=
    ((Finset.univ : Finset V).powersetCard (r + 1)).filter
      (fun X ↦ (phiMap H r (X : Set V)).isSome)
  let xs : List (Set V) := S.toList.map (fun X : Finset V ↦ (X : Set V))
  refine ⟨xs, ?_, ?_⟩
  · ext B
    rw [essentialSubhypergraph_edgeSet, mem_essentialEdges_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨X, hphi⟩
      obtain ⟨hXcard, _, _⟩ := phiMap_eq_some_iff.mp hphi
      have hXfin : X.Finite := Set.toFinite X
      have hcard : hXfin.toFinset.card = r + 1 := by
        rw [← Set.ncard_coe_finset, hXfin.coe_toFinset, hXcard]
      have hmemS : hXfin.toFinset ∈ S := by
        rw [Finset.mem_filter, Finset.mem_powersetCard]
        exact ⟨⟨Finset.subset_univ _, hcard⟩, by simp [hphi]⟩
      have hmemxs : X ∈ xs :=
        List.mem_map.mpr ⟨hXfin.toFinset, Finset.mem_toList.mpr hmemS, hXfin.coe_toFinset⟩
      exact ⟨X, hmemxs, hphi⟩
    · rintro ⟨X, _, hphi⟩
      exact ⟨X, hphi⟩
  · apply Hypergraph.ext hH.vertexSet_eq.symm
    apply Set.Subset.antisymm
    · exact (rClosure_min hH.essentialSubhypergraph_isSubhypergraph hH).2
    · intro A hA
      by_cases hsmall : A.ncard ≤ r ∨ Fintype.card V - r ≤ A.ncard
      · have h0 : A ∈ E(rClosure r (trivialOn (Set.univ : Set V))) :=
          mem_rClosure_empty_of_ncard_le_or_sub_le r hsmall
        have hsub0 : (trivialOn (Set.univ : Set V)).IsSubhypergraph
            (essentialSubhypergraph H r) :=
          ⟨Set.Subset.rfl, Set.empty_subset _⟩
        exact (rClosure_mono hsub0).2 h0
      · push Not at hsmall
        have hlo : r + 1 ≤ A.ncard := by omega
        have hhi : A.ncard + r + 1 ≤ Fintype.card V := by omega
        by_cases hhalf : 2 * A.ncard ≤ Fintype.card V
        · obtain ⟨_, H', hV', hE', hmem⟩ :=
            hH.exists_essential_closure_of_le_half hA hlo hhalf
          have hsub' : H'.IsSubhypergraph (essentialSubhypergraph H r) := by
            refine ⟨hV' ▸ Set.Subset.rfl, ?_⟩
            rw [hE']
            rintro B ⟨X, _, hphi⟩
            exact ⟨X, hphi⟩
          exact (rClosure_mono hsub').2 hmem
        · push Not at hhalf
          obtain ⟨_, H', hV', hE', hmem⟩ :=
            hH.exists_essential_closure_of_half_le hA hhalf.le hhi
          have hsub' : H'.IsSubhypergraph (essentialSubhypergraph H r) := by
            refine ⟨hV' ▸ Set.Subset.rfl, ?_⟩
            rw [hE']
            rintro B ⟨X, _, hphi⟩
            exact ⟨X, hphi⟩
          exact (rClosure_mono hsub').2 hmem

/-- Corollary 4: every `H ∈ \mathbb{K}_r(n)` is the `r`-closure
of a hypergraph `H'` (specifically `essentialSubhypergraph H r`) with
`H'.size ≤ (Fintype.card V).choose (r + 1) ≤ (Fintype.card V) ^ (r + 1)`. -/
theorem IsKr.exists_rClosure_eq_and_size_le [Fintype V] {H : Hypergraph V} {r : ℕ}
    (hH : IsKr H r) :
    ∃ H' : Hypergraph V,
      rClosure r H' = H ∧
      H'.size ≤ (Fintype.card V).choose (r + 1) ∧
      H'.size ≤ (Fintype.card V) ^ (r + 1) := by
  obtain ⟨_, _, hcl⟩ := hH.exists_essential_list_rClosure_eq
  refine ⟨essentialSubhypergraph H r, hcl, ?_, ?_⟩
  · simpa [size_def] using essentialEdges_ncard_le_choose H r
  · simpa [size_def] using essentialEdges_ncard_le_pow H r

end UnionClosureAndMainTheorem

section MainTheorem

variable {V : Type*}

/-- Theorem 1: given any $r$-rank connected finite graph `G` on `V`,
there exists a hypergraph `H` on `V` such that `rClosure r H = rSplitHypergraph G r`
and `H.size ≤ (Fintype.card V).choose (r + 1) ≤ (Fintype.card V) ^ (r + 1)`. -/
theorem IsRankConnected.exists_rClosure_eq_rSplitHypergraph_and_size_le [Fintype V]
    {G : SimpleGraph V} {r : ℕ} (hG : IsRankConnected G r) :
    ∃ H : Hypergraph V,
      rClosure r H = rSplitHypergraph G r ∧
      H.size ≤ (Fintype.card V).choose (r + 1) ∧
      H.size ≤ (Fintype.card V) ^ (r + 1) :=
  (isKr_rSplitHypergraph hG).exists_rClosure_eq_and_size_le

/-- Uniform polynomial representation bound for Theorem 1: there exists a
constant `C > 0` (`C = 1`) such that for every $r$-rank connected finite graph `G`,
`rSplitHypergraph G r` is generated under `rClosure r` by a hypergraph `H` with
`(H.size : ℚ) ≤ C * (Fintype.card V : ℚ) ^ (r + 1)`. -/
theorem exists_poly_rep_rSplitHypergraph (r : ℕ) :
    ∃ C : ℚ, 0 < C ∧
      ∀ {V : Type} [Fintype V] (G : SimpleGraph V), IsRankConnected G r →
        ∃ H : Hypergraph V,
          rClosure r H = rSplitHypergraph G r ∧
          (H.size : ℚ) ≤ C * (Fintype.card V : ℚ) ^ (r + 1) := by
  refine ⟨1, zero_lt_one, fun {V} _ G hG ↦ ?_⟩
  obtain ⟨H, hcl, _, hpow⟩ := hG.exists_rClosure_eq_rSplitHypergraph_and_size_le
  refine ⟨H, hcl, ?_⟩
  have hrat : (H.size : ℚ) ≤ ((Fintype.card V ^ (r + 1) : ℕ) : ℚ) := by exact_mod_cast hpow
  simpa using hrat

/-- Intended-domain non-vacuity witness for Theorem 1: on the
`2`-rank connected `5`-cycle `cycleGraph 5`, `rSplitHypergraph (cycleGraph 5) 2` is generated
under `rClosure 2` by a hypergraph of size `≤ 10 ≤ 125`. -/
theorem cycleGraph_five_poly_rep_witness :
    ∃ H : Hypergraph (Fin 5),
      rClosure 2 H = rSplitHypergraph (cycleGraph 5) 2 ∧
      H.size ≤ 10 := by
  obtain ⟨H, hcl, hchoose, _⟩ :=
    cycleGraph_five_isRankConnected_two.exists_rClosure_eq_rSplitHypergraph_and_size_le
  refine ⟨H, hcl, hchoose.trans_eq (by decide)⟩

end MainTheorem

end Papers.arxiv_2212_13822
