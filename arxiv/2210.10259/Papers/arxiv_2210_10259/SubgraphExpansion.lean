module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Enrico Celestino Colón, John Urschel, "Hamilton Powers of Eulerian Digraphs",
   arXiv:2210.10259, https://arxiv.org/abs/2210.10259, DOI: https://doi.org/10.37236/11905.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2210_10259.CyclicDecomposition
public import Papers.arxiv_2210_10259.PathImbalance

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Iterative Subgraph Expansion and Acyclic-Eulerian Size Bound

This module formalizes the path-union subdigraph construction, the acyclic-plus-Eulerian size
estimate on path unions in a minimally Eulerian digraph, and the dyadic iterative index-set
sequence `H_0 ⊆ H_1 ⊆ ...` from Section 2 of Colón and Urschel (`arXiv:2210.10259`):

1. **Path-union subdigraph and vertex set (`subdigraphOfIndices`, `verticesOfIndices`)**:
   given a cyclic dipath decomposition `d : CyclicDipathDecomposition D` and an index subset
   `I : Finset (Fin (Fintype.card V))`, forms the subdigraph of arcs belonging to `d.path i`
   (`i ∈ I`) and the finite set of vertices visited by those paths, proving monotonicity,
   singleton vertex count `#(verticesOfIndices d {j}) = (d.path j).length + 1`, and exact arc
   count `(subdigraphOfIndices d I).arcCount = ∑ i ∈ I, (d.path i).length`.
2. **Acyclic + Eulerian decomposition size bound (`subdigraphOfIndices_arcCount_le`)**:
   decomposes the induced subdigraph on `U = verticesOfIndices d I` into an arc-disjoint union
   `H_a ⊔ H_e` with `H_a` acyclic (`imbalanceCount H_a ≤ #I`) and `H_e` balanced, decomposes
   `H_e` into connected components that inherit minimal Eulerianity from `D`, and combines the
   acyclic and minimally Eulerian size bounds to establish
   `#A(H) ≤ √(2 * #I) * #U + √(2 * (#U - 1)) * #U + (#U - 1)`.
3. **Iterative subgraph sequence (`levelIndices`)**:
   defines `I_0 = {j}` and `I_{l + 1}` as all indices whose dipath starts or ends in
   `verticesOfIndices d I_l` with length at least `m_0 / 2 ^ (l + 1)`, proving monotonicity
   `I_l ⊆ I_{l + 1}`, nonemptiness, the dyadic arc-count lower bound
   `(#I_l * m_0) / 2 ^ l ≤ (subdigraphOfIndices d I_l).arcCount`, and the endpoint-incidence
   expansion step `#U_l / 2 ≤ #I_{l + 1}`.

## Main declarations

- `subdigraphOfIndices`, `subdigraphOfIndices_def`, `subdigraphOfIndices_adj`,
  `subdigraphOfIndices_le`, `subdigraphOfIndices_mono`, `subdigraphOfIndices_arcCount`
- `verticesOfIndices`, `verticesOfIndices_def`, `mem_verticesOfIndices`,
  `verticesOfIndices_mono`, `card_verticesOfIndices_le_card`,
  `card_verticesOfIndices_singleton`, `verticesOfIndices_nonempty`
- `subdigraphOfIndices_arcCount_le`
- `levelIndices`, `levelIndices_zero`, `levelIndices_succ`, `mem_levelIndices_length_ge`,
  `levelIndices_subset_succ`, `mem_levelIndices_self`, `levelIndices_nonempty`,
  `mul_div_two_pow_le_subdigraphOfIndices_arcCount`, `levelIndices_mul_div_two_pow_le`,
  `half_card_vertices_le_card_levelIndices_succ`

## Source correspondence

- `main.tex` (`arXiv:2210.10259`):
  -  and  (iterative subdigraphs `H_l`,
    acyclic-plus-Eulerian decomposition `H_{l,a} ∪ H_{l,e}`, component size summation, and
    dyadic degree/incidence bounds, lines 155–165): `subdigraphOfIndices`,
    `verticesOfIndices`, `subdigraphOfIndices_arcCount_le`, `levelIndices`,
    `mul_div_two_pow_le_subdigraphOfIndices_arcCount`, `levelIndices_mul_div_two_pow_le`,
    `half_card_vertices_le_card_levelIndices_succ`.

## Formalization Notes

None. All results in this module are proved under standard Lean axioms.
-/

public section

open Finset Function

namespace Papers.arxiv_2210_10259

section PathUnion

private lemma start_mem_vertices {V : Type*} {Q : V → V → Type*} {s t : V}
    (p : TauCeti.ArrowWalk Q s t) : s ∈ p.vertices := by
  rw [TauCeti.ArrowWalk.vertices_eq_cons_map_target_arrows]
  exact List.mem_cons_self

private lemma target_mem_vertices {V : Type*} {Q : V → V → Type*} {s t : V}
    (p : TauCeti.ArrowWalk Q s t) : t ∈ p.vertices :=
  List.mem_of_getLast? (TauCeti.ArrowWalk.vertices_getLast? p)

private lemma target_mem_vertices_of_mem_arrows {V : Type*} {Q : V → V → Type*} {s t x y : V}
    (p : TauCeti.ArrowWalk Q s t) {e : Q x y} (he : ⟨x, y, e⟩ ∈ p.arrows) :
    y ∈ p.vertices := by
  rw [TauCeti.ArrowWalk.vertices_eq_cons_map_target_arrows]
  exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨⟨x, y, e⟩, he, rfl⟩)

/-- The subdigraph of `D` formed by the arcs of the dipaths `d.path i` for `i ∈ I`. -/
def subdigraphOfIndices {V : Type*} [Fintype V] {D : Digraph V}
    (d : CyclicDipathDecomposition D) (I : Finset (Fin (Fintype.card V))) : Digraph V where
  Adj u v := ∃ (e : D.AdjHom u v) (i : Fin (Fintype.card V)),
    i ∈ I ∧ ⟨u, v, e⟩ ∈ (d.path i).arrows

/-- Definitional unfolding of `subdigraphOfIndices`. -/
lemma subdigraphOfIndices_def {V : Type*} [Fintype V] {D : Digraph V}
    (d : CyclicDipathDecomposition D) (I : Finset (Fin (Fintype.card V))) :
    subdigraphOfIndices d I =
      ⟨fun u v ↦ ∃ (e : D.AdjHom u v) (i : Fin (Fintype.card V)),
        i ∈ I ∧ ⟨u, v, e⟩ ∈ (d.path i).arrows⟩ := by
  rfl

/-- Adjacency characterization for `subdigraphOfIndices`. -/
@[simp] theorem subdigraphOfIndices_adj {V : Type*} [Fintype V] {D : Digraph V}
    (d : CyclicDipathDecomposition D) (I : Finset (Fin (Fintype.card V))) {u v : V} :
    (subdigraphOfIndices d I).Adj u v ↔
      ∃ (e : D.AdjHom u v) (i : Fin (Fintype.card V)),
        i ∈ I ∧ ⟨u, v, e⟩ ∈ (d.path i).arrows := by
  rfl

/-- `subdigraphOfIndices d I` is a subdigraph of `D`. -/
theorem subdigraphOfIndices_le {V : Type*} [Fintype V] {D : Digraph V}
    (d : CyclicDipathDecomposition D) (I : Finset (Fin (Fintype.card V))) :
    subdigraphOfIndices d I ≤ D :=
  fun _ _ ⟨e, _, _, _⟩ ↦ e.down

/-- `subdigraphOfIndices d` is monotone in the index set. -/
theorem subdigraphOfIndices_mono {V : Type*} [Fintype V] {D : Digraph V}
    (d : CyclicDipathDecomposition D) {I₁ I₂ : Finset (Fin (Fintype.card V))} (h : I₁ ⊆ I₂) :
    subdigraphOfIndices d I₁ ≤ subdigraphOfIndices d I₂ :=
  fun _ _ ⟨e, i, hi, ha⟩ ↦ ⟨e, i, h hi, ha⟩

/-- The finite set of vertices visited by the dipaths `d.path i` for `i ∈ I`. -/
def verticesOfIndices {V : Type*} [Fintype V] [DecidableEq V] {D : Digraph V}
    (d : CyclicDipathDecomposition D) (I : Finset (Fin (Fintype.card V))) : Finset V :=
  I.biUnion fun i ↦ (d.path i).vertices.toFinset

/-- Definitional unfolding of `verticesOfIndices`. -/
lemma verticesOfIndices_def {V : Type*} [Fintype V] [DecidableEq V] {D : Digraph V}
    (d : CyclicDipathDecomposition D) (I : Finset (Fin (Fintype.card V))) :
    verticesOfIndices d I = I.biUnion fun i ↦ (d.path i).vertices.toFinset := by
  rfl

/-- Membership characterization for `verticesOfIndices`. -/
@[simp] theorem mem_verticesOfIndices {V : Type*} [Fintype V] [DecidableEq V] {D : Digraph V}
    (d : CyclicDipathDecomposition D) (I : Finset (Fin (Fintype.card V))) {v : V} :
    v ∈ verticesOfIndices d I ↔ ∃ i ∈ I, v ∈ (d.path i).vertices := by
  simp [verticesOfIndices_def]

/-- `verticesOfIndices d` is monotone in the index set. -/
theorem verticesOfIndices_mono {V : Type*} [Fintype V] [DecidableEq V] {D : Digraph V}
    (d : CyclicDipathDecomposition D) {I₁ I₂ : Finset (Fin (Fintype.card V))} (h : I₁ ⊆ I₂) :
    verticesOfIndices d I₁ ⊆ verticesOfIndices d I₂ := by
  intro v hv
  obtain ⟨i, hi, hv'⟩ := (mem_verticesOfIndices d I₁).mp hv
  exact (mem_verticesOfIndices d I₂).mpr ⟨i, h hi, hv'⟩

/-- `verticesOfIndices d I` has cardinality at most `Fintype.card V`. -/
theorem card_verticesOfIndices_le_card {V : Type*} [Fintype V] [DecidableEq V] {D : Digraph V}
    (d : CyclicDipathDecomposition D) (I : Finset (Fin (Fintype.card V))) :
    #(verticesOfIndices d I) ≤ Fintype.card V :=
  Finset.card_le_univ _

/-- For a singleton `{j}`, `#(verticesOfIndices d {j}) = (d.path j).length + 1`. -/
theorem card_verticesOfIndices_singleton {V : Type*} [Fintype V] [DecidableEq V] {D : Digraph V}
    (d : CyclicDipathDecomposition D) (j : Fin (Fintype.card V)) :
    #(verticesOfIndices d {j}) = (d.path j).length + 1 := by
  rw [verticesOfIndices_def, Finset.singleton_biUnion,
    List.toFinset_card_of_nodup (d.nodup_vertices j), d.length_vertices j]

/-- `verticesOfIndices d I` is nonempty whenever `I` is nonempty. -/
theorem verticesOfIndices_nonempty {V : Type*} [Fintype V] [DecidableEq V] {D : Digraph V}
    (d : CyclicDipathDecomposition D) {I : Finset (Fin (Fintype.card V))} (hI : I.Nonempty) :
    (verticesOfIndices d I).Nonempty := by
  obtain ⟨i, hi⟩ := hI
  exact ⟨d.order i, (mem_verticesOfIndices d I).mpr ⟨i, hi, start_mem_vertices (d.path i)⟩⟩

/-- Because the paths in `d` are simple and pairwise arrow-disjoint, the arc count of
`subdigraphOfIndices d I` equals `∑ i ∈ I, (d.path i).length`. -/
theorem subdigraphOfIndices_arcCount {V : Type*} [Fintype V] {D : Digraph V}
    (d : CyclicDipathDecomposition D) (I : Finset (Fin (Fintype.card V))) :
    (subdigraphOfIndices d I).arcCount = ∑ i ∈ I, (d.path i).length := by
  classical
  let A : Finset (Σ x y, D.AdjHom x y) := I.biUnion fun i ↦ (d.path i).arrows.toFinset
  have hdisj : (I : Set (Fin (Fintype.card V))).PairwiseDisjoint
      (fun i ↦ (d.path i).arrows.toFinset) :=
    fun i _ j _ hij ↦ Finset.disjoint_left.mpr fun a hai haj ↦
      d.pairwise_disjoint hij (List.mem_toFinset.mp hai) (List.mem_toFinset.mp haj)
  have hcardA : #A = ∑ i ∈ I, (d.path i).length := by
    rw [Finset.card_biUnion hdisj]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [List.toFinset_card_of_nodup (d.nodup_arrows i), TauCeti.ArrowWalk.length_arrows]
  rw [(subdigraphOfIndices d I).arcCount_eq_card_filter, ← hcardA]
  refine (Finset.card_bij (fun (a : Σ x y, D.AdjHom x y) _ ↦ (a.1, a.2.1))
    (fun ⟨u, v, e⟩ ha ↦ ?_) (fun ⟨u₁, v₁, e₁⟩ _ ⟨u₂, v₂, e₂⟩ _ hEq ↦ ?_)
    (fun ⟨u, v⟩ hp ↦ ?_)).symm
  · obtain ⟨i, hi, hmem⟩ := Finset.mem_biUnion.mp ha
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, e, i, hi, List.mem_toFinset.mp hmem⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
    simp [Subsingleton.elim e₁ e₂]
  · obtain ⟨e, i, hi, hmem⟩ := (Finset.mem_filter.mp hp).2
    exact ⟨⟨u, v, e⟩,
      Finset.mem_biUnion.mpr ⟨i, hi, List.mem_toFinset.mpr hmem⟩, rfl⟩

end PathUnion

section SizeBound

private def liftInducedArrow {V : Type*} {D H : Digraph V} (hHD : H ≤ D) {S : Set V}
    (a : Σ x y : ↥S, (H.induce S).AdjHom x y) : Σ x y, D.AdjHom x y :=
  ⟨a.1.1, a.2.1.1, ⟨hHD (Digraph.induce_adj.mp a.2.2.down)⟩⟩

private lemma liftInducedArrow_injective {V : Type*} {D H : Digraph V} (hHD : H ≤ D)
    {S : Set V} : Injective (liftInducedArrow hHD (S := S)) := by
  rintro ⟨x₁, y₁, e₁⟩ ⟨x₂, y₂, e₂⟩ h
  obtain ⟨hx, hy⟩ := Sigma.mk.inj_iff.mp h
  obtain rfl : x₁ = x₂ := Subtype.ext hx
  obtain ⟨hy', -⟩ := Sigma.mk.inj_iff.mp (eq_of_heq hy)
  obtain rfl : y₁ = y₂ := Subtype.ext hy'
  simp [Subsingleton.elim e₁ e₂]

private lemma exists_restrictWalk {V : Type*} {D H : Digraph V} (hHD : H ≤ D)
    {S : Set V} {s t : V} (hs : s ∈ S) (p : TauCeti.ArrowWalk D.AdjHom s t)
    (hp : ∀ a ∈ p.arrows, a.2.1 ∈ S ∧ H.Adj a.1 a.2.1) (ht : t ∈ S) :
    ∃ q : TauCeti.ArrowWalk (H.induce S).AdjHom ⟨s, hs⟩ ⟨t, ht⟩,
      q.arrows.map (liftInducedArrow hHD) = p.arrows := by
  induction p with
  | nil =>
    exact ⟨TauCeti.ArrowWalk.nil (⟨s, hs⟩ : ↥S), by simp⟩
  | @cons y z p e ih =>
    change TauCeti.ArrowWalk D.AdjHom s y at p
    have hy : y ∈ S := by
      have hmem := target_mem_vertices p
      rw [TauCeti.ArrowWalk.vertices_eq_cons_map_target_arrows] at hmem
      rcases List.mem_cons.mp hmem with rfl | htl
      · exact hs
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp htl
        exact (hp a (by simp [TauCeti.ArrowWalk.arrows_cons, ha])).1
    have hp' : ∀ a ∈ p.arrows, a.2.1 ∈ S ∧ H.Adj a.1 a.2.1 :=
      fun a ha ↦ hp a (by simp [TauCeti.ArrowWalk.arrows_cons, ha])
    have heH : H.Adj y z :=
      (hp ⟨y, z, e⟩ (by simp [TauCeti.ArrowWalk.arrows_cons])).2
    obtain ⟨q, hq⟩ := ih hp' hy
    refine ⟨q.cons ⟨Digraph.induce_adj.mpr heH⟩, ?_⟩
    rw [TauCeti.ArrowWalk.arrows_cons, TauCeti.ArrowWalk.arrows_cons, List.map_append,
      List.map_singleton, hq]
    rfl

private lemma arcCount_induce_eq_of_adj_mem {W : Type*} [Fintype W]
    (G : Digraph W) (S : Finset W) (hG : ∀ ⦃x y : W⦄, G.Adj x y → x ∈ S ∧ y ∈ S) :
    (G.induce (S : Set W)).arcCount = G.arcCount := by
  classical
  rw [Digraph.arcCount_eq_card_filter, Digraph.arcCount_eq_card_filter]
  refine Finset.card_bij (fun (p : ↥(S : Set W) × ↥(S : Set W)) _ ↦ (p.1.1, p.2.1))
    (fun p hp ↦ ?_) (fun p₁ _ p₂ _ hEq ↦ ?_) (fun ⟨x, y⟩ hxy ↦ ?_)
  · exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Digraph.induce_adj.mp (Finset.mem_filter.mp hp).2⟩
  · exact Prod.ext (Subtype.ext (Prod.mk.inj hEq).1) (Subtype.ext (Prod.mk.inj hEq).2)
  · have hadj : G.Adj x y := (Finset.mem_filter.mp hxy).2
    obtain ⟨hx, hy⟩ := hG hadj
    exact ⟨(⟨x, hx⟩, ⟨y, hy⟩),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Digraph.induce_adj.mpr hadj⟩, rfl⟩

private lemma imbalanceCount_induce_subdigraphOfIndices_le {V : Type*} [Fintype V]
    [DecidableEq V] {D : Digraph V} (d : CyclicDipathDecomposition D)
    (I : Finset (Fin (Fintype.card V))) :
    imbalanceCount
      ((subdigraphOfIndices d I).induce (verticesOfIndices d I : Set V)) ≤ #I := by
  classical
  let H := subdigraphOfIndices d I
  let U := verticesOfIndices d I
  let S : Set V := (U : Set V)
  have hHD : H ≤ D := subdigraphOfIndices_le d I
  have hex : ∀ i : {idx // idx ∈ I},
      ∃ (s t : ↥S) (q : TauCeti.ArrowWalk (H.induce S).AdjHom s t),
        q.arrows.map (liftInducedArrow hHD) = (d.path i.1).arrows := by
    intro i
    have hs : d.order i.1 ∈ S :=
      (mem_verticesOfIndices d I).mpr ⟨i.1, i.2, start_mem_vertices (d.path i.1)⟩
    have ht : d.order (cyclicNext i.1) ∈ S :=
      (mem_verticesOfIndices d I).mpr ⟨i.1, i.2, target_mem_vertices (d.path i.1)⟩
    have hp : ∀ a ∈ (d.path i.1).arrows, a.2.1 ∈ S ∧ H.Adj a.1 a.2.1 := by
      rintro ⟨x, y, e⟩ ha
      exact ⟨(mem_verticesOfIndices d I).mpr
        ⟨i.1, i.2, target_mem_vertices_of_mem_arrows (d.path i.1) ha⟩, e, i.1, i.2, ha⟩
    obtain ⟨q, hq⟩ := exists_restrictWalk hHD hs (d.path i.1) hp ht
    exact ⟨⟨d.order i.1, hs⟩, ⟨d.order (cyclicNext i.1), ht⟩, q, hq⟩
  let mkWalk (i : {idx // idx ∈ I}) :
      Σ s t : ↥S, TauCeti.ArrowWalk (H.induce S).AdjHom s t :=
    ⟨(hex i).choose, (hex i).choose_spec.choose, (hex i).choose_spec.choose_spec.choose⟩
  have harrows : ∀ i : {idx // idx ∈ I},
      (mkWalk i).2.2.arrows.map (liftInducedArrow hHD) = (d.path i.1).arrows :=
    fun i ↦ (hex i).choose_spec.choose_spec.choose_spec
  let Ps := I.attach.toList.map mkWalk
  have hlen : Ps.length = #I := by
    simp [Ps]
  rw [← hlen]
  refine imbalanceCount_le_length_of_disjoint_walk_cover ?_ ?_ ?_
  · intro p hp_mem
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp_mem
    exact List.Nodup.of_map (liftInducedArrow hHD) ((harrows i).symm ▸ d.nodup_arrows i.1)
  · rw [List.pairwise_map]
    refine I.attach.nodup_toList.pairwise_of_forall_ne fun i _ j _ hij a ha₁ ha₂ ↦ ?_
    have hne : i.1 ≠ j.1 := fun hEq ↦ hij (Subtype.ext hEq)
    have h₁ : liftInducedArrow hHD a ∈ (d.path i.1).arrows :=
      harrows i ▸ List.mem_map_of_mem ha₁
    have h₂ : liftInducedArrow hHD a ∈ (d.path j.1).arrows :=
      harrows j ▸ List.mem_map_of_mem ha₂
    exact d.pairwise_disjoint hne h₁ h₂
  · rintro ⟨x, y, eU⟩
    obtain ⟨eD, i, hi, ha⟩ := (subdigraphOfIndices_adj d I).mp (Digraph.induce_adj.mp eU.down)
    have heq : liftInducedArrow hHD ⟨x, y, eU⟩ = ⟨x.1, y.1, eD⟩ := by
      simp [liftInducedArrow, Subsingleton.elim _ eD]
    rw [← heq, ← harrows ⟨i, hi⟩, List.mem_map] at ha
    obtain ⟨a', ha', hlift⟩ := ha
    obtain rfl := liftInducedArrow_injective hHD hlift
    exact ⟨mkWalk ⟨i, hi⟩,
      List.mem_map.mpr ⟨⟨i, hi⟩, Finset.mem_toList.mpr (Finset.mem_attach _ _), rfl⟩, ha'⟩

private lemma closed_walk_subdigraph_isBalanced {W : Type*} [Fintype W] {G : Digraph W}
    {v : W} (c : TauCeti.ArrowWalk G.AdjHom v v) (hc : c.arrows.Nodup) :
    (⟨fun x y ↦ ∃ e : G.AdjHom x y, ⟨x, y, e⟩ ∈ c.arrows⟩ : Digraph W).IsBalanced := by
  classical
  let C : Digraph W := ⟨fun x y ↦ ∃ e : G.AdjHom x y, ⟨x, y, e⟩ ∈ c.arrows⟩
  have htel : ∀ (s t : W) (p : TauCeti.ArrowWalk G.AdjHom s t) (u : W),
      (p.arrows.map (·.1)).count u + (if t = u then 1 else 0) =
        (p.arrows.map (·.2.1)).count u + (if s = u then 1 else 0) := by
    intro s t p u
    induction p with
    | nil => simp
    | @cons y z p e ih =>
      simp only [TauCeti.ArrowWalk.arrows_cons, List.map_append, List.map_singleton,
        List.count_append, List.count_singleton, beq_iff_eq]
      omega
  have hcnt : ∀ (f : (Σ x y, G.AdjHom x y) → W) (u : W),
      #(c.arrows.toFinset.filter fun a ↦ f a = u) = (c.arrows.map f).count u := by
    intro f u
    have hfeq : c.arrows.toFinset.filter (fun a ↦ f a = u) =
        (c.arrows.filter fun a ↦ f a == u).toFinset := by ext a; simp [beq_iff_eq]
    have hlen : ∀ l : List (Σ x y, G.AdjHom x y),
        (l.filter fun a ↦ f a == u).length = (l.map f).count u := fun l ↦ by
      induction l with
      | nil => rfl
      | cons a l ih =>
        simp only [List.filter_cons, List.map_cons, List.count_cons]
        split_ifs <;> simp [List.length_cons, ih]
    rw [hfeq, List.toFinset_card_of_nodup (hc.filter _), hlen c.arrows]
  intro u
  have hout : C.outDegree u = (c.arrows.map (·.1)).count u := by
    rw [C.outDegree_eq_card_filter, ← hcnt (·.1) u]
    refine Finset.card_bij (fun w hw ↦ ⟨u, w, ⟨(Finset.mem_filter.mp hw).2.choose.down⟩⟩)
      (fun w hw ↦ ?_) (fun _ _ _ _ hEq ↦
        (Sigma.mk.inj_iff.mp (eq_of_heq (Sigma.mk.inj_iff.mp hEq).2)).1) ?_
    · obtain ⟨e, he⟩ := (Finset.mem_filter.mp hw).2
      exact Finset.mem_filter.mpr
        ⟨List.mem_toFinset.mpr (by simpa [Subsingleton.elim _ e] using he), rfl⟩
    · rintro ⟨x, y, e⟩ ha
      obtain ⟨hmem, rfl⟩ := Finset.mem_filter.mp ha
      refine ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, e, List.mem_toFinset.mp hmem⟩, ?_⟩
      simp [Subsingleton.elim _ e]
  have hin : C.inDegree u = (c.arrows.map (·.2.1)).count u := by
    rw [C.inDegree_eq_card_filter, ← hcnt (·.2.1) u]
    refine Finset.card_bij (fun w hw ↦ ⟨w, u, ⟨(Finset.mem_filter.mp hw).2.choose.down⟩⟩)
      (fun w hw ↦ ?_) (fun _ _ _ _ hEq ↦ (Sigma.mk.inj_iff.mp hEq).1) ?_
    · obtain ⟨e, he⟩ := (Finset.mem_filter.mp hw).2
      exact Finset.mem_filter.mpr
        ⟨List.mem_toFinset.mpr (by simpa [Subsingleton.elim _ e] using he), rfl⟩
    · rintro ⟨x, y, e⟩ ha
      obtain ⟨hmem, rfl⟩ := Finset.mem_filter.mp ha
      refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, e, List.mem_toFinset.mp hmem⟩, ?_⟩
      simp [Subsingleton.elim _ e]
  have heq := htel v v c u
  change C.inDegree u = C.outDegree u
  omega

private lemma exists_acyclic_sup_balanced_aux {W : Type*} [Fintype W] :
    ∀ (m : ℕ) (G : Digraph W), G.arcCount = m →
      ∃ Ga Ge : Digraph W,
        Disjoint Ga Ge ∧ Ga ⊔ Ge = G ∧ Ga.IsAcyclic ∧ Ge.IsBalanced := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro G hm
    by_cases hA : G.IsAcyclic
    · exact ⟨G, ⊥, disjoint_bot_right, sup_bot_eq G, hA, Digraph.isBalanced_bot⟩
    · classical
      rw [Digraph.isAcyclic_iff_not_exists_isCycle] at hA
      push Not at hA
      obtain ⟨v, c, hc⟩ := hA
      let C : Digraph W := ⟨fun x y ↦ ∃ e : G.AdjHom x y, ⟨x, y, e⟩ ∈ c.arrows⟩
      have hCG : C ≤ G := fun _ _ ⟨e, _⟩ ↦ e.down
      have hCbal : C.IsBalanced := closed_walk_subdigraph_isBalanced c hc.nodup_arrows
      obtain ⟨⟨x₀, y₀, e₀⟩, he₀⟩ := List.exists_mem_of_ne_nil c.arrows hc.arrows_ne_nil
      let R := G \ C
      have hRlt : R.arcCount < m := by
        rw [← hm, R.arcCount_eq_card_filter, G.arcCount_eq_card_filter]
        refine Finset.card_lt_card ⟨fun p hp ↦ ?_, fun hsub ↦ ?_⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ p, (Finset.mem_filter.mp hp).2.1⟩
        · have hx₀ : (x₀, y₀) ∈ Finset.univ.filter (fun p : W × W ↦ G.Adj p.1 p.2) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, e₀.down⟩
          exact (Finset.mem_filter.mp (hsub hx₀)).2.2 ⟨e₀, he₀⟩
      obtain ⟨Ga, Re, hdisjR, hsupR, hGaAcyc, hReBal⟩ := ih R.arcCount hRlt R rfl
      have hGaR : Ga ≤ R := hsupR ▸ le_sup_left
      have hReR : Re ≤ R := hsupR ▸ le_sup_right
      have hdisjReC : Disjoint Re C := by
        rw [disjoint_iff]
        ext x y
        exact ⟨fun ⟨h₁, h₂⟩ ↦ (hReR h₁).2 h₂, False.elim⟩
      have hdisjGa : Disjoint Ga (Re ⊔ C) := by
        rw [disjoint_iff]
        ext x y
        refine ⟨fun ⟨h₁, h₂⟩ ↦ ?_, False.elim⟩
        rcases h₂ with hRe | hC
        · have hbot : (Ga ⊓ Re).Adj x y := ⟨h₁, hRe⟩
          rwa [disjoint_iff.mp hdisjR] at hbot
        · exact (hGaR h₁).2 hC
      have hsupG : Ga ⊔ (Re ⊔ C) = G := by
        rw [← sup_assoc, hsupR]
        ext x y
        exact ⟨fun h ↦ h.elim And.left (@hCG x y),
          fun h ↦ by by_cases hC : C.Adj x y; exacts [.inr hC, .inl ⟨h, hC⟩]⟩
      exact ⟨Ga, Re ⊔ C, hdisjGa, hsupG, hGaAcyc, hReBal.sup_of_disjoint hdisjReC hCbal⟩

private lemma outDegree_sup_disjoint {W : Type*} [Fintype W] {D₁ D₂ : Digraph W}
    (hdisj : Disjoint D₁ D₂) (w : W) :
    (D₁ ⊔ D₂).outDegree w = D₁.outDegree w + D₂.outDegree w := by
  rw [Digraph.outDegree_eq_ncard, Digraph.outDegree_eq_ncard, Digraph.outDegree_eq_ncard,
    show (D₁ ⊔ D₂).outNeighborSet w = D₁.outNeighborSet w ∪ D₂.outNeighborSet w by ext; simp]
  refine Set.ncard_union_eq (Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_)
    (Set.toFinite _) (Set.toFinite _)
  have hbot : (D₁ ⊓ D₂).Adj w z := ⟨hz₁, hz₂⟩
  rwa [disjoint_iff.mp hdisj] at hbot

private lemma inDegree_sup_disjoint {W : Type*} [Fintype W] {D₁ D₂ : Digraph W}
    (hdisj : Disjoint D₁ D₂) (w : W) :
    (D₁ ⊔ D₂).inDegree w = D₁.inDegree w + D₂.inDegree w := by
  have hdisj_rev : Disjoint D₁.reverse D₂.reverse := by
    rw [disjoint_iff, ← Digraph.reverse_inf, disjoint_iff.mp hdisj, Digraph.reverse_bot]
  rw [← Digraph.outDegree_reverse, Digraph.reverse_sup, outDegree_sup_disjoint hdisj_rev,
    Digraph.outDegree_reverse, Digraph.outDegree_reverse]

private lemma toSimpleGraphInclusive_induce {W : Type*} (G : Digraph W) (S : Set W) :
    (G.induce S).toSimpleGraphInclusive = G.toSimpleGraphInclusive.induce S := by
  ext ⟨x, hx⟩ ⟨y, hy⟩
  simp [Digraph.toSimpleGraphInclusive, Subtype.ext_iff]

private lemma connected_toSimpleGraphInclusive_of_iso {W₁ W₂ : Type*}
    {G₁ : Digraph W₁} {G₂ : Digraph W₂} (φ : G₁.Iso G₂)
    (hconn : G₁.toSimpleGraphInclusive.Connected) :
    G₂.toSimpleGraphInclusive.Connected := by
  let ψ : G₁.toSimpleGraphInclusive ≃g G₂.toSimpleGraphInclusive :=
    { toEquiv := φ.toEquiv
      map_rel_iff' := by
        intro a b
        simp [Digraph.toSimpleGraphInclusive, φ.map_rel_iff] }
  exact ψ.connected_iff.mp hconn

private lemma outDegree_induce_component {W : Type*} [Fintype W] (Ge : Digraph W)
    (C : Ge.toSimpleGraphInclusive.ConnectedComponent) [Fintype ↥C.supp] (x : ↥C.supp) :
    (Ge.induce C.supp).outDegree x = Ge.outDegree x.1 := by
  classical
  rw [Digraph.outDegree_eq_card_filter, Digraph.outDegree_eq_card_filter]
  refine Finset.card_bij (fun (y : ↥C.supp) _ ↦ y.1)
    (fun y hy ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Digraph.induce_adj.mp (Finset.mem_filter.mp hy).2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun w hw ↦ ?_)
  have hadj : Ge.Adj x.1 w := (Finset.mem_filter.mp hw).2
  have hwC : w ∈ C.supp := by
    by_cases hxw : x.1 = w
    · exact hxw ▸ x.2
    · exact C.mem_supp_of_adj_mem_supp x.2 ⟨hxw, .inl hadj⟩
  exact ⟨⟨w, hwC⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Digraph.induce_adj.mpr hadj⟩, rfl⟩

private lemma inDegree_induce_component {W : Type*} [Fintype W] (Ge : Digraph W)
    (C : Ge.toSimpleGraphInclusive.ConnectedComponent) [Fintype ↥C.supp] (x : ↥C.supp) :
    (Ge.induce C.supp).inDegree x = Ge.inDegree x.1 := by
  classical
  rw [Digraph.inDegree_eq_card_filter, Digraph.inDegree_eq_card_filter]
  refine Finset.card_bij (fun (y : ↥C.supp) _ ↦ y.1)
    (fun y hy ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Digraph.induce_adj.mp (Finset.mem_filter.mp hy).2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun w hw ↦ ?_)
  have hadj : Ge.Adj w x.1 := (Finset.mem_filter.mp hw).2
  have hwC : w ∈ C.supp := by
    by_cases hxw : x.1 = w
    · exact hxw ▸ x.2
    · exact C.mem_supp_of_adj_mem_supp x.2 ⟨hxw, .inr hadj⟩
  exact ⟨⟨w, hwC⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Digraph.induce_adj.mpr hadj⟩, rfl⟩

private lemma balanced_subdigraph_arcCount_le {V : Type*} [Fintype V] {D : Digraph V}
    (hD : D.IsMinimallyEulerian) {S : Set V} [Fintype ↥S] [Nonempty ↥S]
    {Ge : Digraph ↥S} (hGeD : ∀ ⦃x y : ↥S⦄, Ge.Adj x y → D.Adj x.1 y.1)
    (hGeBal : Ge.IsBalanced) :
    (Ge.arcCount : ℝ) ≤
      Real.sqrt (2 * ((Fintype.card ↥S : ℝ) - 1)) * (Fintype.card ↥S : ℝ) +
        ((Fintype.card ↥S : ℝ) - 1) := by
  classical
  let E : Digraph V :=
    ⟨fun x y ↦ ∃ (hx : x ∈ S) (hy : y ∈ S), Ge.Adj ⟨x, hx⟩ ⟨y, hy⟩⟩
  have hED : E ≤ D := fun _ _ ⟨hx, hy, hadj⟩ ↦ hGeD hadj
  let Gs := Ge.toSimpleGraphInclusive
  let Comp := Gs.ConnectedComponent
  have hComp_ne : Nonempty Comp :=
    let ⟨s₀⟩ := ‹Nonempty ↥S›
    ⟨Gs.connectedComponentMk s₀⟩
  have hComp_pos : 1 ≤ Fintype.card Comp := Fintype.card_pos
  have hcard_sum : ∑ C : Comp, Fintype.card ↥C.supp = Fintype.card ↥S := by
    rw [Fintype.card_congr Gs.verticesEquivSigmaConnectedComponent, Fintype.card_sigma]
    exact Finset.sum_congr rfl fun C _ ↦ Fintype.card_congr (Equiv.refl _)
  have harc_sum : Ge.arcCount = ∑ C : Comp, (Ge.induce C.supp).arcCount := by
    rw [← Ge.sum_outDegree_eq_arcCount]
    have hcomp_arc : ∀ C : Comp,
        (Ge.induce C.supp).arcCount = ∑ x : ↥C.supp, Ge.outDegree x.1 := by
      intro C
      rw [← (Ge.induce C.supp).sum_outDegree_eq_arcCount]
      exact Finset.sum_congr rfl fun x _ ↦ outDegree_induce_component Ge C x
    simp_rw [hcomp_arc]
    have hsigma : ∑ C : Comp, ∑ x : ↥C.supp, Ge.outDegree x.1 =
        ∑ p : (Σ C : Comp, ↥C), Ge.outDegree p.2.1 := by
      rw [Fintype.sum_sigma]
      exact Finset.sum_congr rfl fun C _ ↦ Finset.sum_congr (by ext; simp) fun _ _ ↦ rfl
    rw [hsigma]
    exact Equiv.sum_comp Gs.verticesEquivSigmaConnectedComponent
      (fun p : Σ C : Comp, ↥C ↦ Ge.outDegree p.2.1)
  have hcomp_min : ∀ C : Comp, (Ge.induce C.supp).IsMinimallyEulerian := by
    intro C
    have hHC_conn : (Ge.induce C.supp).toSimpleGraphInclusive.Connected := by
      rw [toSimpleGraphInclusive_induce]
      exact C.connected_toSimpleGraph
    have hHC_bal : (Ge.induce C.supp).IsBalanced := by
      intro x
      rw [inDegree_induce_component, outDegree_induce_component]
      exact hGeBal x.1
    let TC : Set V := (Subtype.val : ↥S → V) '' C.supp
    let eC : ↥C.supp ≃ ↥TC := Equiv.Set.image (Subtype.val : ↥S → V) C.supp Subtype.val_injective
    let φC : (Ge.induce C.supp).Iso (E.induce TC) :=
      { toEquiv := eC
        map_rel_iff' := by
          intro x y
          simp only [Digraph.induce_adj, E]
          refine ⟨fun ⟨hx, hy, hadj⟩ ↦ ?_, fun hadj ↦ ⟨x.1.2, y.1.2, ?_⟩⟩
          · have hx' : (⟨(eC x).1, hx⟩ : ↥S) = x.1 := Subtype.ext rfl
            have hy' : (⟨(eC y).1, hy⟩ : ↥S) = y.1 := Subtype.ext rfl
            rwa [hx', hy'] at hadj
          · exact hadj }
    have hEC_conn : (E.induce TC).toSimpleGraphInclusive.Connected :=
      connected_toSimpleGraphInclusive_of_iso φC hHC_conn
    have hEC_bal : (E.induce TC).IsBalanced := φC.isBalanced_iff.mp hHC_bal
    exact φC.isMinimallyEulerian_iff.mpr (hD.induce_isMinimallyEulerian hED TC hEC_conn hEC_bal)
  let nC : Comp → ℕ := fun C ↦ Fintype.card ↥C.supp
  have hcomp_le : ∀ C : Comp, ((Ge.induce C.supp).arcCount : ℝ) ≤
      Real.sqrt (2 * ((Fintype.card ↥S : ℝ) - 1)) * (nC C : ℝ) + ((nC C : ℝ) - 1) := by
    intro C
    have hmin := isMinimallyEulerian_arcCount_le (hcomp_min C)
    have hnC_nat : nC C ≤ Fintype.card ↥S := by
      dsimp only [nC]
      convert Fintype.card_subtype_le (fun x : ↥S ↦ x ∈ C.supp)
    have hnC_le : (nC C : ℝ) ≤ (Fintype.card ↥S : ℝ) := by exact_mod_cast hnC_nat
    have hsq : Real.sqrt (2 * ((nC C : ℝ) - 1)) ≤
        Real.sqrt (2 * ((Fintype.card ↥S : ℝ) - 1)) :=
      Real.sqrt_le_sqrt (by linarith)
    have hmul : Real.sqrt (2 * ((nC C : ℝ) - 1)) * (nC C : ℝ) ≤
        Real.sqrt (2 * ((Fintype.card ↥S : ℝ) - 1)) * (nC C : ℝ) :=
      mul_le_mul_of_nonneg_right hsq (Nat.cast_nonneg _)
    linarith
  calc
    (Ge.arcCount : ℝ)
        = ∑ C : Comp, ((Ge.induce C.supp).arcCount : ℝ) := by exact_mod_cast harc_sum
    _ ≤ ∑ C : Comp,
          (Real.sqrt (2 * ((Fintype.card ↥S : ℝ) - 1)) * (nC C : ℝ) + ((nC C : ℝ) - 1)) :=
          Finset.sum_le_sum fun C _ ↦ hcomp_le C
    _ = Real.sqrt (2 * ((Fintype.card ↥S : ℝ) - 1)) * (∑ C : Comp, (nC C : ℝ)) +
          ((∑ C : Comp, (nC C : ℝ)) - (Fintype.card Comp : ℝ)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
          simp
    _ ≤ Real.sqrt (2 * ((Fintype.card ↥S : ℝ) - 1)) * (Fintype.card ↥S : ℝ) +
          ((Fintype.card ↥S : ℝ) - 1) := by
          have hsum_real : ∑ C : Comp, (nC C : ℝ) = (Fintype.card ↥S : ℝ) := by
            exact_mod_cast hcard_sum
          have hcomp_real : (1 : ℝ) ≤ (Fintype.card Comp : ℝ) := by exact_mod_cast hComp_pos
          rw [hsum_real]
          linarith

/-- **Acyclic + Eulerian decomposition size bound**: for any minimally Eulerian digraph `D`,
cyclic dipath decomposition `d`, and nonempty index set `I`, the union subdigraph
`subdigraphOfIndices d I` on vertex set `U = verticesOfIndices d I` has at most
`√(2 * #I) * #U + √(2 * (#U - 1)) * #U + (#U - 1)` arcs. -/
theorem subdigraphOfIndices_arcCount_le {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} (hD : D.IsMinimallyEulerian) (d : CyclicDipathDecomposition D)
    {I : Finset (Fin (Fintype.card V))} (hI : I.Nonempty) :
    let U := verticesOfIndices d I
    ((subdigraphOfIndices d I).arcCount : ℝ) ≤
      Real.sqrt (2 * (#I : ℝ)) * (#U : ℝ) +
        Real.sqrt (2 * ((#U : ℝ) - 1)) * (#U : ℝ) + ((#U : ℝ) - 1) := by
  classical
  let H := subdigraphOfIndices d I
  let U := verticesOfIndices d I
  let S : Set V := (U : Set V)
  obtain ⟨u₀, hu₀⟩ := verticesOfIndices_nonempty d hI
  have hS_ne : Nonempty ↥S := ⟨⟨u₀, hu₀⟩⟩
  have hcardS : Fintype.card ↥S = #U := Fintype.card_coe U
  have hH_mem : ∀ ⦃x y : V⦄, H.Adj x y → x ∈ U ∧ y ∈ U := by
    intro x y hxy
    obtain ⟨e, i, hi, ha⟩ := (subdigraphOfIndices_adj d I).mp hxy
    exact ⟨(mem_verticesOfIndices d I).mpr
        ⟨i, hi, TauCeti.ArrowWalk.source_mem_vertices_of_mem_arrows (d.path i) ha⟩,
      (mem_verticesOfIndices d I).mpr
        ⟨i, hi, target_mem_vertices_of_mem_arrows (d.path i) ha⟩⟩
  let HU : Digraph ↥S := H.induce S
  have harc_HU : HU.arcCount = H.arcCount := arcCount_induce_eq_of_adj_mem H U hH_mem
  have himb_HU : imbalanceCount HU ≤ #I := imbalanceCount_induce_subdigraphOfIndices_le d I
  obtain ⟨Ha, He, hdisj, hsup, hHaAcyc, hHeBal⟩ :=
    exists_acyclic_sup_balanced_aux HU.arcCount HU rfl
  have harc_split : HU.arcCount = Ha.arcCount + He.arcCount := by
    rw [← hsup, ← (Ha ⊔ He).sum_outDegree_eq_arcCount, ← Ha.sum_outDegree_eq_arcCount,
      ← He.sum_outDegree_eq_arcCount, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun w _ ↦ outDegree_sup_disjoint hdisj w
  have himb_Ha : imbalanceCount Ha = imbalanceCount HU := by
    rw [imbalanceCount_eq_sum_pos, imbalanceCount_eq_sum_pos, ← hsup]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hout := outDegree_sup_disjoint hdisj w
    have hin := inDegree_sup_disjoint hdisj w
    have hbal := hHeBal w
    omega
  have hHa_le : (Ha.arcCount : ℝ) ≤ Real.sqrt (2 * (#I : ℝ)) * (#U : ℝ) := by
    have h1 := acyclic_arcCount_le_sqrt_imbalance hHaAcyc
    rw [himb_Ha, hcardS] at h1
    have himb_real : (imbalanceCount HU : ℝ) ≤ (#I : ℝ) := by exact_mod_cast himb_HU
    have hsq : Real.sqrt (2 * (imbalanceCount HU : ℝ)) ≤ Real.sqrt (2 * (#I : ℝ)) :=
      Real.sqrt_le_sqrt (by linarith)
    exact h1.trans (mul_le_mul_of_nonneg_right hsq (Nat.cast_nonneg _))
  have hHe_le : (He.arcCount : ℝ) ≤
      Real.sqrt (2 * ((#U : ℝ) - 1)) * (#U : ℝ) + ((#U : ℝ) - 1) := by
    have hHe_HU : He ≤ HU := hsup ▸ le_sup_right
    have h1 := balanced_subdigraph_arcCount_le hD
      (fun x y hxy ↦ subdigraphOfIndices_le d I (Digraph.induce_adj.mp (hHe_HU hxy))) hHeBal
    simpa only [hcardS] using h1
  have harc_real : (H.arcCount : ℝ) = (Ha.arcCount : ℝ) + (He.arcCount : ℝ) := by
    rw [← harc_HU]
    exact_mod_cast harc_split
  change (H.arcCount : ℝ) ≤
    Real.sqrt (2 * (#I : ℝ)) * (#U : ℝ) +
      Real.sqrt (2 * ((#U : ℝ) - 1)) * (#U : ℝ) + ((#U : ℝ) - 1)
  linarith

end SizeBound

section IterativeLevels

/-- The iterative index-set sequence `I_0 ⊆ I_1 ⊆ ...` in the expansion argument: `I_0 = {j}`,
and `I_{l + 1}` consists of all indices `i` whose dipath `d.path i` starts or ends in
`verticesOfIndices d I_l` and has length at least `m0 / 2 ^ (l + 1)`. -/
noncomputable def levelIndices {V : Type*} [Fintype V] [DecidableEq V] {D : Digraph V}
    (d : CyclicDipathDecomposition D) (j : Fin (Fintype.card V)) (m0 : ℝ) :
    ℕ → Finset (Fin (Fintype.card V))
  | 0 => {j}
  | l + 1 =>
      let U := verticesOfIndices d (levelIndices d j m0 l)
      Finset.univ.filter fun i ↦
        (d.order i ∈ U ∨ d.order (cyclicNext i) ∈ U) ∧
          m0 / (2 : ℝ) ^ (l + 1) ≤ ((d.path i).length : ℝ)

/-- Base level `I_0 = {j}`. -/
@[simp] theorem levelIndices_zero {V : Type*} [Fintype V] [DecidableEq V] {D : Digraph V}
    (d : CyclicDipathDecomposition D) (j : Fin (Fintype.card V)) (m0 : ℝ) :
    levelIndices d j m0 0 = {j} := by
  rfl

/-- Successor unfolding of `levelIndices`. -/
theorem levelIndices_succ {V : Type*} [Fintype V] [DecidableEq V] {D : Digraph V}
    (d : CyclicDipathDecomposition D) (j : Fin (Fintype.card V)) (m0 : ℝ) (l : ℕ) :
    levelIndices d j m0 (l + 1) =
      Finset.univ.filter fun i ↦
        (d.order i ∈ verticesOfIndices d (levelIndices d j m0 l) ∨
          d.order (cyclicNext i) ∈ verticesOfIndices d (levelIndices d j m0 l)) ∧
          m0 / (2 : ℝ) ^ (l + 1) ≤ ((d.path i).length : ℝ) := by
  rfl

/-- Every dipath index `i ∈ levelIndices d j m0 l` has length at least `m0 / 2 ^ l`. -/
theorem mem_levelIndices_length_ge {V : Type*} [Fintype V] [DecidableEq V] {D : Digraph V}
    (d : CyclicDipathDecomposition D) {j : Fin (Fintype.card V)} {m0 : ℝ}
    (hm0 : m0 ≤ ((d.path j).length : ℝ)) {l : ℕ} {i : Fin (Fintype.card V)}
    (hi : i ∈ levelIndices d j m0 l) :
    m0 / (2 : ℝ) ^ l ≤ ((d.path i).length : ℝ) := by
  cases l with
  | zero =>
    rw [levelIndices_zero, Finset.mem_singleton] at hi
    subst hi
    simpa using hm0
  | succ l =>
    rw [levelIndices_succ, Finset.mem_filter] at hi
    exact hi.2.2

/-- The index sets `levelIndices d j m0 l` are monotone in `l` (`I_l ⊆ I_{l + 1}`). -/
theorem levelIndices_subset_succ {V : Type*} [Fintype V] [DecidableEq V] {D : Digraph V}
    (d : CyclicDipathDecomposition D) {j : Fin (Fintype.card V)} {m0 : ℝ}
    (hm0_nn : 0 ≤ m0) (hm0 : m0 ≤ ((d.path j).length : ℝ)) (l : ℕ) :
    levelIndices d j m0 l ⊆ levelIndices d j m0 (l + 1) := by
  intro i hi
  rw [levelIndices_succ, Finset.mem_filter]
  refine ⟨Finset.mem_univ i, .inl ?_, ?_⟩
  · exact (mem_verticesOfIndices d _).mpr ⟨i, hi, start_mem_vertices (d.path i)⟩
  · have hlen := mem_levelIndices_length_ge d hm0 hi
    have hdiv : m0 / (2 : ℝ) ^ (l + 1) ≤ m0 / (2 : ℝ) ^ l := by
      refine div_le_div_of_nonneg_left hm0_nn (by positivity) ?_
      rw [pow_succ]
      linarith [show (0 : ℝ) < (2 : ℝ) ^ l by positivity]
    exact hdiv.trans hlen

/-- The initial index `j` belongs to `levelIndices d j m0 l` for every `l`. -/
theorem mem_levelIndices_self {V : Type*} [Fintype V] [DecidableEq V] {D : Digraph V}
    (d : CyclicDipathDecomposition D) {j : Fin (Fintype.card V)} {m0 : ℝ}
    (hm0_nn : 0 ≤ m0) (hm0 : m0 ≤ ((d.path j).length : ℝ)) (l : ℕ) :
    j ∈ levelIndices d j m0 l := by
  induction l with
  | zero => simp
  | succ l ih => exact levelIndices_subset_succ d hm0_nn hm0 l ih

/-- Every `levelIndices d j m0 l` is nonempty when `0 ≤ m0 ≤ (d.path j).length`. -/
theorem levelIndices_nonempty {V : Type*} [Fintype V] [DecidableEq V] {D : Digraph V}
    (d : CyclicDipathDecomposition D) {j : Fin (Fintype.card V)} {m0 : ℝ}
    (hm0_nn : 0 ≤ m0) (hm0 : m0 ≤ ((d.path j).length : ℝ)) (l : ℕ) :
    (levelIndices d j m0 l).Nonempty :=
  ⟨j, mem_levelIndices_self d hm0_nn hm0 l⟩

/-- Dyadic lower bound on the arc count at level `l`:
`(#I_l * m0) / 2 ^ l ≤ (subdigraphOfIndices d I_l).arcCount`. -/
theorem mul_div_two_pow_le_subdigraphOfIndices_arcCount {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} (d : CyclicDipathDecomposition D) {j : Fin (Fintype.card V)} {m0 : ℝ}
    (hm0 : m0 ≤ ((d.path j).length : ℝ)) (l : ℕ) :
    ((#(levelIndices d j m0 l) : ℝ) * m0) / (2 : ℝ) ^ l ≤
      ((subdigraphOfIndices d (levelIndices d j m0 l)).arcCount : ℝ) := by
  let I := levelIndices d j m0 l
  rw [subdigraphOfIndices_arcCount d I, Nat.cast_sum]
  calc
    ((#I : ℝ) * m0) / (2 : ℝ) ^ l
        = ∑ _i ∈ I, (m0 / (2 : ℝ) ^ l) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_div_assoc]
    _ ≤ ∑ i ∈ I, ((d.path i).length : ℝ) :=
          Finset.sum_le_sum fun i hi ↦ mem_levelIndices_length_ge d hm0 hi

/-- Combined dyadic lower-and-upper arc-count inequality at level `l`. -/
theorem levelIndices_mul_div_two_pow_le {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} (hD : D.IsMinimallyEulerian) (d : CyclicDipathDecomposition D)
    {j : Fin (Fintype.card V)} {m0 : ℝ} (hm0_nn : 0 ≤ m0)
    (hm0 : m0 ≤ ((d.path j).length : ℝ)) (l : ℕ) :
    let I := levelIndices d j m0 l
    let U := verticesOfIndices d I
    ((#I : ℝ) * m0) / (2 : ℝ) ^ l ≤
      Real.sqrt (2 * (#I : ℝ)) * (#U : ℝ) +
        Real.sqrt (2 * ((#U : ℝ) - 1)) * (#U : ℝ) + ((#U : ℝ) - 1) := by
  exact (mul_div_two_pow_le_subdigraphOfIndices_arcCount d hm0 l).trans
    (subdigraphOfIndices_arcCount_le hD d (levelIndices_nonempty d hm0_nn hm0 l))

/-- Endpoint-incidence expansion step: if every vertex of `U_l` is the start or end vertex of
some dipath `d.path r` of length at least `m0 / 2 ^ (l + 1)`, then `#U_l / 2 ≤ #I_{l + 1}`. -/
theorem half_card_vertices_le_card_levelIndices_succ {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} (d : CyclicDipathDecomposition D) (j : Fin (Fintype.card V)) (m0 : ℝ)
    (l : ℕ)
    (hinc : ∀ u ∈ verticesOfIndices d (levelIndices d j m0 l),
      ∃ r : Fin (Fintype.card V),
        (d.order r = u ∨ d.order (cyclicNext r) = u) ∧
          m0 / (2 : ℝ) ^ (l + 1) ≤ ((d.path r).length : ℝ)) :
    (#(verticesOfIndices d (levelIndices d j m0 l)) : ℝ) / 2 ≤
      (#(levelIndices d j m0 (l + 1)) : ℝ) := by
  let U := verticesOfIndices d (levelIndices d j m0 l)
  let I' := levelIndices d j m0 (l + 1)
  have hsub : U ⊆ I'.biUnion fun r ↦ {d.order r, d.order (cyclicNext r)} := by
    intro u hu
    obtain ⟨r, hrend, hrlen⟩ := hinc u hu
    refine Finset.mem_biUnion.mpr ⟨r, ?_, ?_⟩
    · dsimp only [I']
      rw [levelIndices_succ, Finset.mem_filter]
      refine ⟨Finset.mem_univ r, ?_, hrlen⟩
      rcases hrend with h1 | h2
      · exact .inl (h1.symm ▸ hu)
      · exact .inr (h2.symm ▸ hu)
    · rcases hrend with h1 | h2
      · exact Finset.mem_insert.mpr (.inl h1.symm)
      · exact Finset.mem_insert.mpr (.inr (Finset.mem_singleton.mpr h2.symm))
  have hcard : #U ≤ 2 * #I' := calc
    #U ≤ #(I'.biUnion fun r ↦ {d.order r, d.order (cyclicNext r)}) := Finset.card_le_card hsub
    _ ≤ ∑ r ∈ I', #{d.order r, d.order (cyclicNext r)} := Finset.card_biUnion_le
    _ ≤ ∑ _r ∈ I', 2 := Finset.sum_le_sum fun _ _ ↦ Finset.card_le_two
    _ = 2 * #I' := by simp [mul_comm]
  have hreal : (#U : ℝ) ≤ 2 * (#I' : ℝ) := by exact_mod_cast hcard
  linarith

end IterativeLevels

end Papers.arxiv_2210_10259
