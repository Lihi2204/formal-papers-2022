module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hisao Tamaki, "Heuristic computation of
   exact treewidth", arXiv:2202.07793, https://arxiv.org/abs/2202.07793. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_07793.Defs

import PaperLib.Combinatorics.SimpleGraph.Chordal.JunctionTree

/-!
# Tree-Decomposition Edge Separation, Torso Walk Compression, and Component Gluing

This module provides the structural tree-decomposition, torso, and gluing infrastructure used
across Sections 2–4 of Hisao Tamaki, *Heuristic computation of exact treewidth*
(`arXiv:2202.07793`):

## Main definitions

* `treeSide T i j`: the connected component of `i` in `T \ {s(i, j)}` for an edge `T.Adj i j` of a
  tree `T`.
* `glueTree T₁ T₂ s t₂`: the tree obtained by attaching copies of `T₂` indexed by `D` to `T₁` via
  bridge edges `(s d, (d, t₂))`.

## Main results

* `isVertexSep_inter_of_adj`: edge-separation property of tree-decompositions (`main.tex:297-301`).
* `exists_adj_openNeighborSet_subset`: every component of `G \ X i` has its open neighborhood
  contained in `X i ∩ X j` for some neighbor `j` of `i` in `T`.
* `torso_torso_adj_imp_torso_adj` and `torso_torso_adj_of_walk_compl`: sub-torso monotonicity and
  walk compression into nested torsos.
* `isTree_glueTree` and `glue_td_with_components`: treehood of `glueTree` and component-restricted
  tree-decomposition gluing along a clique adhesion.
-/

public section

namespace Papers.arxiv_2202_07793

open SimpleGraph

/-! ### 1. Tree Edge-Splitting and Tree-Decomposition Edge-Separation -/

section TreeSplitting

variable {V I : Type*}

/-- The vertex set of the component of `T \ {s(i, j)}` containing `i`. -/
def treeSide (T : SimpleGraph I) (i j : I) : Set I :=
  {t | (T.deleteEdges {s(i, j)}).Reachable i t}

/-- Membership characterization for `treeSide`. -/
theorem mem_treeSide_iff {T : SimpleGraph I} {i j t : I} :
    t ∈ treeSide T i j ↔ (T.deleteEdges {s(i, j)}).Reachable i t := Iff.rfl

/-- `i` always belongs to `treeSide T i j`. -/
theorem self_mem_treeSide (T : SimpleGraph I) (i j : I) : i ∈ treeSide T i j :=
  .refl i

/-- In a tree `T`, if `T.Adj i j`, then `j ∉ treeSide T i j`. -/
theorem not_mem_treeSide_of_adj {T : SimpleGraph I} (hT : T.IsTree) {i j : I} (hij : T.Adj i j) :
    j ∉ treeSide T i j := by
  classical
  rintro ⟨p⟩
  let q : T.Walk i j := p.toPath.val.map (Hom.ofLE (deleteEdges_le _))
  have hq_path : q.IsPath := p.toPath.property.map Function.injective_id
  have h1_path : (Walk.cons hij Walk.nil).IsPath :=
    Walk.IsPath.cons Walk.IsPath.nil (by simp [hij.ne])
  have heq : q = Walk.cons hij Walk.nil := (hT.existsUnique_path i j).unique hq_path h1_path
  have hedge : s(i, j) ∈ q.edges := by rw [heq]; simp
  have hedge' : s(i, j) ∈ p.toPath.val.edges := by
    have hm : q.edges = List.map (Sym2.map id) p.toPath.val.edges := Walk.edges_map _ _
    rw [hm, Sym2.map_id, List.map_id] at hedge
    exact hedge
  have hmem := Walk.edges_subset_edgeSet p.toPath.val hedge'
  rw [edgeSet_deleteEdges] at hmem
  exact hmem.2 rfl

/-- Lifting a walk that avoids edge `e` into `T.deleteEdges {e}`. -/
theorem walk_lift_deleteEdges {T : SimpleGraph I} {a b : I} {e : Sym2 I}
    (p : T.Walk a b) (he : e ∉ p.edges) :
    (T.deleteEdges {e}).Reachable a b := by
  induction p with
  | nil => exact .refl _
  | @cons x y z hxy q ih =>
    simp only [Walk.edges_cons, List.mem_cons, not_or] at he
    have hxy' : (T.deleteEdges {e}).Adj x y := by
      rw [deleteEdges_adj]
      exact ⟨hxy, fun hmem ↦ he.1 (Set.mem_singleton_iff.mp hmem).symm⟩
    exact hxy'.reachable.trans (ih he.2)

/-- In a tree `T`, removing edge `s(i, j)` partitions `I` into `treeSide T i j` and
`treeSide T j i`. -/
theorem mem_treeSide_or_mem_treeSide_swap {T : SimpleGraph I} (hT : T.IsTree)
    {i j : I} (hij : T.Adj i j) (t : I) :
    t ∈ treeSide T i j ∨ t ∈ treeSide T j i := by
  classical
  obtain ⟨p, hp, -⟩ := hT.existsUnique_path i t
  by_cases hj : j ∈ p.support
  · right
    let q : T.Walk j t := p.dropUntil j hj
    have hi_not : i ∉ q.support := by
      intro hiq
      have htake_drop : (p.takeUntil j hj).append q = p := p.take_spec hj
      have hne_ij : i ≠ j := hij.ne
      have htail : i ∈ q.support.tail := by
        cases hq : q with
        | nil => exact absurd (by simpa [hq] using hiq) hne_ij
        | cons _ _ =>
          rw [hq, Walk.support_cons, List.mem_cons] at hiq
          exact hiq.resolve_left hne_ij
      have hstart : i ∈ (p.takeUntil j hj).support := (p.takeUntil j hj).start_mem_support
      rw [← htake_drop, Walk.isPath_append] at hp
      exact hp.2.2 hstart htail
    have hno_edge : s(j, i) ∉ q.edges := fun hm ↦
      hi_not (Walk.fst_mem_support_of_mem_edges q (Sym2.eq_swap ▸ hm))
    exact walk_lift_deleteEdges q hno_edge
  · left
    have hno_edge : s(i, j) ∉ p.edges := fun hm ↦
      hj (Walk.snd_mem_support_of_mem_edges p hm)
    exact walk_lift_deleteEdges p hno_edge

/-- `treeSide T i j` and `treeSide T j i` are disjoint for any tree edge `T.Adj i j`. -/
theorem disjoint_treeSide {T : SimpleGraph I} (hT : T.IsTree) {i j : I} (hij : T.Adj i j) :
    Disjoint (treeSide T i j) (treeSide T j i) := by
  rw [Set.disjoint_left]
  intro t hti htj
  have hswap : T.deleteEdges {s(j, i)} = T.deleteEdges {s(i, j)} := by
    rw [Sym2.eq_swap]
  rw [treeSide, Set.mem_ofPred_eq, hswap] at htj
  exact not_mem_treeSide_of_adj hT hij (hti.trans htj.symm)

/-- No edge of `T` other than `s(i, j)` connects `treeSide T i j` and `treeSide T j i`. -/
theorem eq_of_adj_mem_treeSide {T : SimpleGraph I} (hT : T.IsTree) {i j a b : I}
    (hij : T.Adj i j) (hab : T.Adj a b)
    (ha : a ∈ treeSide T i j) (hb : b ∈ treeSide T j i) : a = i ∧ b = j := by
  by_contra hne
  have hedge : s(a, b) ≠ s(i, j) := by
    intro hs
    rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hne ⟨rfl, rfl⟩
    · exact Set.disjoint_left.mp (disjoint_treeSide hT hij) ha (self_mem_treeSide T a b)
  have hab' : (T.deleteEdges {s(i, j)}).Adj a b := by
    rw [deleteEdges_adj]
    exact ⟨hab, fun h ↦ hedge (Set.mem_singleton_iff.mp h)⟩
  have hb' : b ∈ treeSide T i j := ha.trans hab'.reachable
  exact Set.disjoint_left.mp (disjoint_treeSide hT hij) hb' hb

/-- Each side `treeSide T i j` induces a tree in `T`. -/
theorem isTree_induce_treeSide {T : SimpleGraph I} (hT : T.IsTree) {i j : I} (_hij : T.Adj i j) :
    (T.induce (treeSide T i j)).IsTree := by
  refine ⟨?_, ?_⟩
  · rw [connected_iff]
    refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_, ⟨⟨i, self_mem_treeSide T i j⟩⟩⟩
    obtain ⟨p⟩ := ha.symm.trans hb
    have hp_mem : ∀ w ∈ p.support, w ∈ treeSide T i j := fun w hw ↦
      ha.trans (Walk.reachable_of_mem_support p.start_mem_support hw)
    let q : T.Walk a b := p.map (Hom.ofLE (deleteEdges_le _))
    have hq_mem : ∀ w ∈ q.support, w ∈ treeSide T i j := fun w hw ↦ by
      have hm : q.support = List.map id p.support := Walk.support_map _ p
      rw [hm, List.map_id] at hw
      exact hp_mem w hw
    exact ⟨q.induce (treeSide T i j) hq_mem⟩
  · intro ⟨a, ha⟩ c hc
    exact hT.isAcyclic (c.map (Embedding.induce (treeSide T i j)).toHom)
      (hc.map Subtype.coe_injective)

/-- Any `T`-walk from `a ∈ treeSide T i j` to `b ∈ treeSide T j i` passes through both `i` and
`j`. -/
theorem mem_support_of_mem_treeSide {T : SimpleGraph I} (hT : T.IsTree)
    {i j a b : I} (hij : T.Adj i j) (ha : a ∈ treeSide T i j) (hb : b ∈ treeSide T j i)
    (p : T.Walk a b) : i ∈ p.support ∧ j ∈ p.support := by
  induction p with
  | nil => exact absurd hb (Set.disjoint_left.mp (disjoint_treeSide hT hij) ha)
  | @cons u v w huv r ih =>
    rcases mem_treeSide_or_mem_treeSide_swap hT hij v with hv | hv
    · obtain ⟨hi, hj⟩ := ih hv hb
      exact ⟨List.mem_cons_of_mem u hi, List.mem_cons_of_mem u hj⟩
    · obtain ⟨rfl, rfl⟩ := eq_of_adj_mem_treeSide hT hij huv ha hv
      exact ⟨by simp, by simp⟩

/-- Running-intersection adhesion intersection for a tree-decomposition edge:
`(⋃ t ∈ treeSide T i j, X t) ∩ (⋃ t ∈ treeSide T j i, X t) = X i ∩ X j`. -/
theorem biUnion_treeSide_inter {G : SimpleGraph V} {T : SimpleGraph I} {X : I → Set V}
    (hTD : G.IsTreeDecomposition T X) {i j : I} (hij : T.Adj i j) :
    (⋃ t ∈ treeSide T i j, X t) ∩ (⋃ t ∈ treeSide T j i, X t) = X i ∩ X j := by
  ext v
  simp only [Set.mem_inter_iff, Set.mem_iUnion]
  constructor
  · rintro ⟨⟨a, ha, hva⟩, ⟨b, hb, hvb⟩⟩
    obtain ⟨p, hp, -⟩ := hTD.isTree.existsUnique_path a b
    obtain ⟨hi, hj⟩ := mem_support_of_mem_treeSide hTD.isTree hij ha hb p
    exact ⟨hTD.inter_subset_of_mem_path hp hi ⟨hva, hvb⟩,
      hTD.inter_subset_of_mem_path hp hj ⟨hva, hvb⟩⟩
  · rintro ⟨hvi, hvj⟩
    exact ⟨⟨i, self_mem_treeSide T i j, hvi⟩, ⟨j, self_mem_treeSide T j i, hvj⟩⟩

/-- Coverage of `V` by the two sides of a tree-decomposition edge. -/
theorem biUnion_treeSide_union {G : SimpleGraph V} {T : SimpleGraph I} {X : I → Set V}
    (hTD : G.IsTreeDecomposition T X) {i j : I} (hij : T.Adj i j) :
    (⋃ t ∈ treeSide T i j, X t) ∪ (⋃ t ∈ treeSide T j i, X t) = Set.univ := by
  ext v
  simp only [Set.mem_union, Set.mem_iUnion, Set.mem_univ, iff_true]
  obtain ⟨t, ht⟩ := hTD.exists_mem_of_vertex v
  rcases mem_treeSide_or_mem_treeSide_swap hTD.isTree hij t with h | h
  · exact Or.inl ⟨t, h, ht⟩
  · exact Or.inr ⟨t, h, ht⟩

/-- No edge of `G` connects `(⋃ t ∈ treeSide T i j, X t) \ (X i ∩ X j)` to
`(⋃ t ∈ treeSide T j i, X t) \ (X i ∩ X j)`. -/
theorem not_adj_across_treeSide {G : SimpleGraph V} {T : SimpleGraph I} {X : I → Set V}
    (hTD : G.IsTreeDecomposition T X) {i j : I} (hij : T.Adj i j)
    {u v : V} (hu : u ∈ (⋃ t ∈ treeSide T i j, X t) \ (X i ∩ X j))
    (hv : v ∈ (⋃ t ∈ treeSide T j i, X t) \ (X i ∩ X j)) : ¬ G.Adj u v := by
  intro hadj
  obtain ⟨t, htu, htv⟩ := hTD.exists_bag_of_adj hadj
  have hinter := biUnion_treeSide_inter hTD hij
  rcases mem_treeSide_or_mem_treeSide_swap hTD.isTree hij t with ht | ht
  · have hv_mem : v ∈ (⋃ s ∈ treeSide T i j, X s) ∩ (⋃ s ∈ treeSide T j i, X s) :=
      ⟨Set.mem_biUnion ht htv, hv.1⟩
    exact hv.2 (hinter ▸ hv_mem)
  · have hu_mem : u ∈ (⋃ s ∈ treeSide T i j, X s) ∩ (⋃ s ∈ treeSide T j i, X s) :=
      ⟨hu.1, Set.mem_biUnion ht htu⟩
    exact hu.2 (hinter ▸ hu_mem)

/-- **Edge-separation theorem for tree-decompositions** (Section 2, `main.tex:297-301`):
for any adjacent pair `T.Adj i j` of a tree-decomposition `(T, X)` of `G`, the adhesion
`X i ∩ X j` separates every vertex strictly on the `i`-side from every vertex strictly on the
`j`-side. -/
theorem isVertexSep_inter_of_adj {G : SimpleGraph V} {T : SimpleGraph I} {X : I → Set V}
    (hTD : G.IsTreeDecomposition T X) {i j : I} (hij : T.Adj i j)
    {u v : V} (hu : u ∈ (⋃ t ∈ treeSide T i j, X t) \ (X i ∩ X j))
    (hv : v ∈ (⋃ t ∈ treeSide T j i, X t) \ (X i ∩ X j)) :
    G.IsVertexSep u v (X i ∩ X j) := by
  refine isVertexSep_iff.mpr ⟨hu.2, hv.2, fun p ↦ ?_⟩
  by_contra! hp
  have hstay : ∀ {a b : V} (q : G.Walk a b),
      a ∈ (⋃ t ∈ treeSide T i j, X t) \ (X i ∩ X j) →
      (∀ w ∈ q.support, w ∉ X i ∩ X j) →
      b ∈ (⋃ t ∈ treeSide T i j, X t) \ (X i ∩ X j) := by
    intro a b q
    induction q with
    | nil => intro ha _; exact ha
    | @cons x y z hxy r ih =>
      intro hx hq
      have hy_notS : y ∉ X i ∩ X j := hq y (by simp)
      have hy_union : y ∈ (⋃ t ∈ treeSide T i j, X t) ∪ (⋃ t ∈ treeSide T j i, X t) := by
        rw [biUnion_treeSide_union hTD hij]; trivial
      have hy_side : y ∈ (⋃ t ∈ treeSide T i j, X t) \ (X i ∩ X j) := by
        rcases hy_union with hyL | hyR
        · exact ⟨hyL, hy_notS⟩
        · exact absurd hxy (not_adj_across_treeSide hTD hij hx ⟨hyR, hy_notS⟩)
      exact ih hy_side fun w hw ↦ hq w (by simp [hw])
  have hvL := hstay p hu hp
  have hv_inter : v ∈ (⋃ t ∈ treeSide T i j, X t) ∩ (⋃ t ∈ treeSide T j i, X t) :=
    ⟨hvL.1, hv.1⟩
  exact hv.2 ((biUnion_treeSide_inter hTD hij) ▸ hv_inter)

/-- Every connected component `C` of `G \ X i` has its open neighborhood `N_G(C)` contained in
`X i ∩ X j` for some neighbor `j` of `i` in `T`. -/
theorem exists_adj_openNeighborSet_subset {G : SimpleGraph V} {T : SimpleGraph I} {X : I → Set V}
    (hTD : G.IsTreeDecomposition T X) (i : I) {C : Set V} (hC : IsComponentOf G (X i)ᶜ C) :
    ∃ j : I, T.Adj i j ∧ openNeighborSet G C ⊆ X i ∩ X j := by
  have hfib_conn : (T.induce (bagFiber X C)).Connected := hTD.connected_bagFiber hC.connected
  obtain ⟨t₀, ht₀⟩ := hTD.bagFiber_nonempty hC.nonempty
  have hi_not : i ∉ bagFiber X C := by
    rintro ⟨c, hci, hcC⟩
    exact hC.subset hcC hci
  have ht₀_ne : t₀ ≠ i := fun h ↦ hi_not (h ▸ ht₀)
  obtain ⟨p, hp, -⟩ := hTD.isTree.existsUnique_path i t₀
  cases p with
  | nil => exact absurd rfl ht₀_ne
  | @cons _ j _ hij q =>
    have hi_not_q : i ∉ q.support := (List.nodup_cons.mp hp.support_nodup).1
    have ht₀_side : t₀ ∈ treeSide T j i := by
      have hno_edge : s(j, i) ∉ q.edges := fun hm ↦
        hi_not_q (Walk.snd_mem_support_of_mem_edges q hm)
      exact walk_lift_deleteEdges q hno_edge
    have hfib_sub : bagFiber X C ⊆ treeSide T j i := by
      intro t ht
      obtain ⟨r⟩ := hfib_conn.preconnected ⟨t₀, ht₀⟩ ⟨t, ht⟩
      have hstay : ∀ {a b : bagFiber X C} (w : (T.induce (bagFiber X C)).Walk a b),
          a.1 ∈ treeSide T j i → b.1 ∈ treeSide T j i := by
        intro a b w
        induction w with
        | nil => exact id
        | @cons x y z hxy s ih =>
          intro hx
          rcases mem_treeSide_or_mem_treeSide_swap hTD.isTree hij y.1 with hyL | hyR
          · have heq := eq_of_adj_mem_treeSide hTD.isTree hij hxy.symm hyL hx
            exact absurd (heq.1 ▸ y.2) hi_not
          · exact ih hyR
      exact hstay r ht₀_side
    refine ⟨j, hij, fun v hv ↦ ⟨hC.openNeighborSet_subset hv, ?_⟩⟩
    obtain ⟨_, c, hcC, hcv⟩ := mem_openNeighborSet_iff.mp hv
    obtain ⟨t, htc, htv⟩ := hTD.exists_bag_of_adj hcv
    have ht_side : t ∈ treeSide T j i := hfib_sub ⟨c, htc, hcC⟩
    have hv_inter : v ∈ (⋃ s ∈ treeSide T i j, X s) ∩ (⋃ s ∈ treeSide T j i, X s) :=
      ⟨Set.mem_biUnion (self_mem_treeSide T i j) (hC.openNeighborSet_subset hv),
        Set.mem_biUnion ht_side htv⟩
    exact ((biUnion_treeSide_inter hTD hij) ▸ hv_inter).2

end TreeSplitting

/-! ### 2. Sub-Torso Monotonicity and Nested Walk Compression -/

section TorsoWalks

variable {V : Type*}

/-- Sub-torso monotonicity: for any `W ⊆ U ⊆ V`, every edge of `torso (torso G U) (val ⁻¹' W)` is
also an edge of `torso G W`. -/
theorem torso_torso_adj_imp_torso_adj {G : SimpleGraph V} {U W : Set V} (hWU : W ⊆ U)
    {x y : (Subtype.val ⁻¹' W : Set U)}
    (hadj : (torso (torso G U) (Subtype.val ⁻¹' W)).Adj x y) :
    (torso G W).Adj ⟨x.1.1, x.2⟩ ⟨y.1.1, y.2⟩ := by
  classical
  have hne : (⟨x.1.1, x.2⟩ : W) ≠ ⟨y.1.1, y.2⟩ := fun h ↦ by
    have hv : x.1.1 = y.1.1 := congrArg (Subtype.val : W → V) h
    exact hadj.ne (Subtype.ext (Subtype.ext hv))
  rcases torso_adj_iff.mp hadj with ⟨-, hGU | ⟨B, hB, hxB, hyB⟩⟩
  · rcases torso_adj_iff.mp hGU with ⟨-, hG | ⟨C, hC, hxC, hyC⟩⟩
    · exact torso_adj_iff.mpr ⟨hne, Or.inl hG⟩
    · obtain ⟨c₀, hc₀⟩ := hC.nonempty
      have hCW : C ⊆ Wᶜ := fun z hz hzW ↦ hC.subset hz (hWU hzW)
      let C' := componentOf G Wᶜ c₀ (hCW hc₀)
      have hC' : IsComponentOf G Wᶜ C' := isComponentOf_componentOf G Wᶜ (hCW hc₀)
      have hCC' : C ⊆ C' :=
        hC'.subset_of_connected hC.connected hCW ⟨c₀, self_mem_componentOf G Wᶜ (hCW hc₀), hc₀⟩
      obtain ⟨_, cx, hcxC, hcx⟩ := mem_openNeighborSet_iff.mp hxC
      obtain ⟨_, cy, hcyC, hcy⟩ := mem_openNeighborSet_iff.mp hyC
      exact torso_adj_iff.mpr ⟨hne, Or.inr ⟨C', hC',
        mem_openNeighborSet_iff.mpr ⟨fun h ↦ hC'.subset h x.2, cx, hCC' hcxC, hcx⟩,
        mem_openNeighborSet_iff.mpr ⟨fun h ↦ hC'.subset h y.2, cy, hCC' hcyC, hcy⟩⟩⟩
  · have hedge_reach : ∀ {a b : U} (ha : a.1 ∈ Wᶜ) (hb : b.1 ∈ Wᶜ), (torso G U).Adj a b →
        (G.induce Wᶜ).Reachable ⟨a.1, ha⟩ ⟨b.1, hb⟩ := by
      intro a b ha hb hab
      rcases torso_adj_iff.mp hab with ⟨-, hG | ⟨C, hC, haC, hbC⟩⟩
      · exact Adj.reachable hG
      · obtain ⟨_, ca, hcaC, hca⟩ := mem_openNeighborSet_iff.mp haC
        obtain ⟨_, cb, hcbC, hcb⟩ := mem_openNeighborSet_iff.mp hbC
        have hCW : C ⊆ Wᶜ := fun z hz hzW ↦ hC.subset hz (hWU hzW)
        obtain ⟨p⟩ := hC.connected.preconnected ⟨ca, hcaC⟩ ⟨cb, hcbC⟩
        let φ : G.induce C →g G.induce Wᶜ := { toFun := fun z ↦ ⟨z.1, hCW z.2⟩, map_rel' := id }
        have hstep1 : (G.induce Wᶜ).Adj ⟨a.1, ha⟩ ⟨ca, hCW hcaC⟩ := hca.symm
        have hstep2 : (G.induce Wᶜ).Adj ⟨cb, hCW hcbC⟩ ⟨b.1, hb⟩ := hcb
        exact hstep1.reachable.trans ((p.map φ).reachable.trans hstep2.reachable)
    have htouch_from_U : ∀ {w : W} {b : U} (hb : b.1 ∈ Wᶜ), (torso G U).Adj ⟨w.1, hWU w.2⟩ b →
        ∃ c : (Wᶜ : Set V), (G.induce Wᶜ).Reachable ⟨b.1, hb⟩ c ∧ G.Adj c.1 w.1 := by
      intro w b hb hwb
      rcases torso_adj_iff.mp hwb with ⟨-, hG | ⟨C, hC, hwC, hbC⟩⟩
      · exact ⟨⟨b.1, hb⟩, .refl _, hG.symm⟩
      · obtain ⟨_, cw, hcwC, hcw⟩ := mem_openNeighborSet_iff.mp hwC
        obtain ⟨_, cb, hcbC, hcb⟩ := mem_openNeighborSet_iff.mp hbC
        have hCW : C ⊆ Wᶜ := fun z hz hzW ↦ hC.subset hz (hWU hzW)
        obtain ⟨p⟩ := hC.connected.preconnected ⟨cb, hcbC⟩ ⟨cw, hcwC⟩
        let φ : G.induce C →g G.induce Wᶜ := { toFun := fun z ↦ ⟨z.1, hCW z.2⟩, map_rel' := id }
        have hstep1 : (G.induce Wᶜ).Adj ⟨b.1, hb⟩ ⟨cb, hCW hcbC⟩ := hcb.symm
        exact ⟨⟨cw, hCW hcwC⟩, hstep1.reachable.trans (p.map φ).reachable, hcw⟩
    obtain ⟨_, bx, hbxB, hbx⟩ := mem_openNeighborSet_iff.mp hxB
    obtain ⟨_, by_, hbyB, hby⟩ := mem_openNeighborSet_iff.mp hyB
    have hbxW : bx.1 ∈ Wᶜ := hB.subset hbxB
    have hbyW : by_.1 ∈ Wᶜ := hB.subset hbyB
    obtain ⟨cx, hcx_reach, hcx_adj⟩ := htouch_from_U (w := ⟨x.1.1, x.2⟩) hbxW hbx.symm
    obtain ⟨cy, hcy_reach, hcy_adj⟩ := htouch_from_U (w := ⟨y.1.1, y.2⟩) hbyW hby.symm
    obtain ⟨p⟩ := hB.connected.preconnected ⟨bx, hbxB⟩ ⟨by_, hbyB⟩
    have hbx_by : (G.induce Wᶜ).Reachable ⟨bx.1, hbxW⟩ ⟨by_.1, hbyW⟩ := by
      have aux : ∀ {a b : B} (q : ((torso G U).induce B).Walk a b),
          (G.induce Wᶜ).Reachable ⟨a.1.1, hB.subset a.2⟩ ⟨b.1.1, hB.subset b.2⟩ := by
        intro a b q
        induction q with
        | nil => exact .refl _
        | @cons u v w huv _ ih =>
          exact (hedge_reach (hB.subset u.2) (hB.subset v.2) huv).trans ih
      exact aux p
    let C' := componentOf G Wᶜ bx.1 hbxW
    have hC' : IsComponentOf G Wᶜ C' := isComponentOf_componentOf G Wᶜ hbxW
    have hcxC' : cx.1 ∈ C' := (mem_componentOf_iff hbxW).mpr ⟨cx.2, hcx_reach⟩
    have hcyC' : cy.1 ∈ C' := (mem_componentOf_iff hbxW).mpr ⟨cy.2, hbx_by.trans hcy_reach⟩
    exact torso_adj_iff.mpr ⟨hne, Or.inr ⟨C', hC',
      mem_openNeighborSet_iff.mpr ⟨fun h ↦ hC'.subset h x.2, cx.1, hcxC', hcx_adj⟩,
      mem_openNeighborSet_iff.mpr ⟨fun h ↦ hC'.subset h y.2, cy.1, hcyC', hcy_adj⟩⟩⟩

private lemma exists_first_mem_in_walk {G : SimpleGraph V} {U : Set V} {a b : V}
    (p : G.Walk a b) (hhit : ∃ w ∈ p.support, w ∈ U) :
    ∃ (z : V) (_ : z ∈ U) (p₁ : G.Walk a z) (p₂ : G.Walk z b),
      p₁.length + p₂.length ≤ p.length ∧
      (∀ w ∈ p₁.support, w ∈ p.support) ∧
      (∀ w ∈ p₂.support, w ∈ p.support) ∧
      (∀ w ∈ p₁.support, w ≠ z → w ∉ U) ∧ p₁.IsPath := by
  classical
  have aux : ∀ {u v : V} (q : G.Walk u v), (∃ w ∈ q.support, w ∈ U) →
      ∃ (z : V) (_ : z ∈ U) (q₁ : G.Walk u z) (q₂ : G.Walk z v),
        q₁.length + q₂.length = q.length ∧
        (∀ w ∈ q₁.support, w ∈ q.support) ∧ (∀ w ∈ q₂.support, w ∈ q.support) ∧
        (∀ w ∈ q₁.support, w ≠ z → w ∉ U) := by
    intro u v q
    induction q with
    | @nil u₀ =>
      rintro ⟨w, hw, hwU⟩
      simp only [Walk.support_nil, List.mem_singleton] at hw
      have hu₀ : u₀ ∈ U := hw ▸ hwU
      refine ⟨u₀, hu₀, .nil, .nil, rfl, fun _ h ↦ h, fun _ h ↦ h, fun x hx hne ↦ ?_⟩
      simp only [Walk.support_nil, List.mem_singleton] at hx
      exact absurd hx hne
    | @cons s t d hst r ih =>
      intro hq
      by_cases hs : s ∈ U
      · refine ⟨s, hs, .nil, .cons hst r, by simp,
          fun x hx ↦ by simp only [Walk.support_nil, List.mem_singleton] at hx; simp [hx],
          fun _ h ↦ h, fun x hx hne ↦ ?_⟩
        simp only [Walk.support_nil, List.mem_singleton] at hx
        exact absurd hx hne
      · have hr : ∃ w ∈ r.support, w ∈ U := by
          rcases hq with ⟨w, hw, hwU⟩
          simp only [Walk.support_cons, List.mem_cons] at hw
          exact ⟨w, hw.resolve_left fun h ↦ hs (h ▸ hwU), hwU⟩
        obtain ⟨z, hz, r₁, r₂, hlen, h1, h2, hav⟩ := ih hr
        refine ⟨z, hz, .cons hst r₁, r₂, by rw [Walk.length_cons, Walk.length_cons]; omega,
          ?_, fun w hw ↦ List.mem_cons_of_mem s (h2 w hw), ?_⟩
        · intro w hw
          simp only [Walk.support_cons, List.mem_cons] at hw ⊢
          exact hw.imp_right (h1 w)
        · intro w hw hne
          simp only [Walk.support_cons, List.mem_cons] at hw
          exact hw.elim (fun h ↦ h ▸ hs) fun h ↦ hav w h hne
  obtain ⟨z, hz, q₁, q₂, hlen, h1, h2, hav⟩ := aux p hhit
  have hble : q₁.bypass.length ≤ q₁.length := q₁.length_bypass_le_length
  exact ⟨z, hz, q₁.bypass, q₂, by omega,
    fun w hw ↦ h1 w (q₁.support_bypass_subset_support hw),
    h2, fun w hw hne ↦ hav w (q₁.support_bypass_subset_support hw) hne, q₁.bypass_isPath⟩

private lemma torso_adj_of_walk_compl {G : SimpleGraph V} {U : Set V} {x y : U} {a b : V}
    (hxy : x ≠ y) (hxa : G.Adj x.1 a) (hby : G.Adj b y.1) (p : G.Walk a b)
    (hcompl : ∀ w ∈ p.support, w ∉ U) : (torso G U).Adj x y := by
  have haU : a ∈ Uᶜ := hcompl a p.start_mem_support
  let E := componentOf G Uᶜ a haU
  have hE : IsComponentOf G Uᶜ E := isComponentOf_componentOf G Uᶜ haU
  have hbE : b ∈ E := (mem_componentOf_iff haU).mpr
    ⟨hcompl b p.end_mem_support, ⟨p.induce Uᶜ hcompl⟩⟩
  exact torso_adj_iff.mpr ⟨hxy, Or.inr ⟨E, hE,
    mem_openNeighborSet_iff.mpr
      ⟨fun h ↦ hE.subset h x.2, a, self_mem_componentOf G Uᶜ haU, hxa.symm⟩,
    mem_openNeighborSet_iff.mpr ⟨fun h ↦ hE.subset h y.2, b, hbE, hby⟩⟩⟩

private lemma torso_adj_of_first_mem_path {G : SimpleGraph V} {U : Set V} {x : U} {a z : V}
    (hzU : z ∈ U) (hne : x ≠ ⟨z, hzU⟩) (hxa : G.Adj x.1 a) (p : G.Walk a z)
    (hpath : p.IsPath) (havoid : ∀ w ∈ p.support, w ≠ z → w ∉ U) :
    (torso G U).Adj x ⟨z, hzU⟩ := by
  have aux : ∀ {w₀ a₀ : V} (r : G.Walk w₀ a₀),
      w₀ = z → a₀ = a → r.IsPath → (∀ w ∈ r.support, w ∈ p.support) →
      (torso G U).Adj x ⟨z, hzU⟩ := by
    intro w₀ a₀ r hw₀ ha₀ hrpath hrsub
    cases r with
    | nil =>
      have haz : a = z := ha₀.symm.trans hw₀
      subst haz
      exact induce_le_torso G U hxa
    | @cons _ d _ hwd q =>
      subst hw₀; subst ha₀
      have hz_not_q : w₀ ∉ q.support := (List.nodup_cons.mp hrpath.support_nodup).1
      refine torso_adj_of_walk_compl hne hxa hwd.symm q.reverse fun w hw ↦ ?_
      rw [Walk.support_reverse, List.mem_reverse] at hw
      have hw_p : w ∈ p.support := hrsub w (List.mem_cons_of_mem w₀ hw)
      exact havoid w hw_p fun hEq ↦ hz_not_q (hEq ▸ hw)
  exact aux p.reverse rfl rfl hpath.reverse fun w hw ↦ by
    rwa [Walk.support_reverse, List.mem_reverse] at hw

private lemma reachable_torso_induce_of_walk_compl {G : SimpleGraph V} {U W : Set V} :
    ∀ n : ℕ, ∀ {a b : U} (ha : a ∈ (Subtype.val ⁻¹' W : Set U)ᶜ)
      (hb : b ∈ (Subtype.val ⁻¹' W : Set U)ᶜ) {u v : V}, a.1 = u → b.1 = v →
      ∀ (p : G.Walk u v), p.length = n → (∀ w ∈ p.support, w ∈ Wᶜ) →
      ((torso G U).induce (Subtype.val ⁻¹' W)ᶜ).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro a b ha hb u v hu hv p hlen hpW
    classical
    cases p with
    | nil =>
      have hab : a = b := Subtype.ext (hu.trans hv.symm)
      subst hab
      exact .refl _
    | @cons _ c _ huc q =>
      have hac : G.Adj a.1 c := hu.symm ▸ huc
      by_cases hcU : c ∈ U
      · have hcW : (⟨c, hcU⟩ : U) ∈ (Subtype.val ⁻¹' W : Set U)ᶜ := hpW c (by simp)
        have hstep : ((torso G U).induce (Subtype.val ⁻¹' W)ᶜ).Adj ⟨a, ha⟩ ⟨⟨c, hcU⟩, hcW⟩ :=
          induce_le_torso G U hac
        have hlen_q : q.length < n := by rw [← hlen, Walk.length_cons]; omega
        exact hstep.reachable.trans (ih q.length hlen_q hcW hb rfl hv q rfl
          fun w hw ↦ hpW w (by simp [hw]))
      · have hhit : ∃ w ∈ q.support, w ∈ U := ⟨v, q.end_mem_support, hv ▸ b.2⟩
        obtain ⟨z, hzU, q₁, q₂, hqlen, _, hsub₂, havoid, hq₁path⟩ := exists_first_mem_in_walk q hhit
        have hzW : (⟨z, hzU⟩ : U) ∈ (Subtype.val ⁻¹' W : Set U)ᶜ :=
          hpW z (by simp [hsub₂ z q₂.start_mem_support])
        have hlen₂ : q₂.length < n := by rw [← hlen, Walk.length_cons]; omega
        have htail := ih q₂.length hlen₂ hzW hb rfl hv q₂ rfl
          fun w hw ↦ hpW w (by simp [hsub₂ w hw])
        by_cases haz : a = ⟨z, hzU⟩
        · subst haz; exact htail
        · have hstep : ((torso G U).induce (Subtype.val ⁻¹' W)ᶜ).Adj ⟨a, ha⟩ ⟨⟨z, hzU⟩, hzW⟩ :=
            torso_adj_of_first_mem_path hzU haz hac q₁ hq₁path havoid
          exact hstep.reachable.trans htail

/-- Walk compression into a nested torso: if `W ⊆ U ⊆ V`, distinct `x, y ∈ W`, and a `G`-walk
connects a neighbor of `x` to a neighbor of `y` inside `Wᶜ`, then `x` and `y` are adjacent in
`torso (torso G U) (val ⁻¹' W)`. -/
theorem torso_torso_adj_of_walk_compl {G : SimpleGraph V} {U W : Set V} (hWU : W ⊆ U)
    {x y : W} (hxy : x ≠ y) {a b : V} (hxa : G.Adj x.1 a) (hby : G.Adj b y.1)
    (p : G.Walk a b) (hpW : ∀ w ∈ p.support, w ∈ Wᶜ) :
    (torso (torso G U) (Subtype.val ⁻¹' W)).Adj
      ⟨⟨x.1, hWU x.2⟩, x.2⟩ ⟨⟨y.1, hWU y.2⟩, y.2⟩ := by
  classical
  have hxyU : (⟨x.1, hWU x.2⟩ : U) ≠ ⟨y.1, hWU y.2⟩ := fun h ↦ by
    have hv : x.1 = y.1 := congrArg (Subtype.val : U → V) h
    exact hxy (Subtype.ext hv)
  have hxyW : (⟨⟨x.1, hWU x.2⟩, x.2⟩ : (Subtype.val ⁻¹' W : Set U)) ≠ ⟨⟨y.1, hWU y.2⟩, y.2⟩ :=
    fun h ↦ hxyU (congrArg Subtype.val h)
  by_cases hhit : ∃ w ∈ p.support, w ∈ U
  · obtain ⟨z₁, hz₁U, p₁, p₂, _, hp₁sub, hp₂sub, hp₁av, hp₁path⟩ := exists_first_mem_in_walk p hhit
    have hhit₂ : ∃ w ∈ p₂.reverse.support, w ∈ U :=
      ⟨z₁, by rw [Walk.support_reverse, List.mem_reverse]; exact p₂.start_mem_support, hz₁U⟩
    obtain ⟨z₂, hz₂U, r₁, r₂, _, hr₁sub, hr₂sub, hr₁av, hr₁path⟩ :=
      exists_first_mem_in_walk p₂.reverse hhit₂
    have hz₁W : (⟨z₁, hz₁U⟩ : U) ∈ (Subtype.val ⁻¹' W : Set U)ᶜ :=
      hpW z₁ (hp₁sub z₁ p₁.end_mem_support)
    have hz₂W : (⟨z₂, hz₂U⟩ : U) ∈ (Subtype.val ⁻¹' W : Set U)ᶜ :=
      hpW z₂ (hp₂sub z₂ (by
        have h1 := hr₁sub z₂ r₁.end_mem_support
        rwa [Walk.support_reverse, List.mem_reverse] at h1))
    have hne_xz₁ : (⟨x.1, hWU x.2⟩ : U) ≠ ⟨z₁, hz₁U⟩ := fun h ↦ by
      have hv : x.1 = z₁ := congrArg Subtype.val h
      exact hz₁W (show z₁ ∈ W from hv ▸ x.2)
    have hne_yz₂ : (⟨y.1, hWU y.2⟩ : U) ≠ ⟨z₂, hz₂U⟩ := fun h ↦ by
      have hv : y.1 = z₂ := congrArg Subtype.val h
      exact hz₂W (show z₂ ∈ W from hv ▸ y.2)
    have hadj_x_z₁ : (torso G U).Adj ⟨x.1, hWU x.2⟩ ⟨z₁, hz₁U⟩ :=
      torso_adj_of_first_mem_path hz₁U hne_xz₁ hxa p₁ hp₁path hp₁av
    have hadj_y_z₂ : (torso G U).Adj ⟨y.1, hWU y.2⟩ ⟨z₂, hz₂U⟩ :=
      torso_adj_of_first_mem_path hz₂U hne_yz₂ hby.symm r₁ hr₁path hr₁av
    have hreach_z : ((torso G U).induce (Subtype.val ⁻¹' W)ᶜ).Reachable
        ⟨⟨z₁, hz₁U⟩, hz₁W⟩ ⟨⟨z₂, hz₂U⟩, hz₂W⟩ := by
      have hsupp_r₂ : ∀ w ∈ r₂.reverse.support, w ∈ Wᶜ := fun w hw ↦ by
        rw [Walk.support_reverse, List.mem_reverse] at hw
        have h1 := hr₂sub w hw
        rw [Walk.support_reverse, List.mem_reverse] at h1
        exact hpW w (hp₂sub w h1)
      exact reachable_torso_induce_of_walk_compl (U := U) (W := W) r₂.reverse.length
        hz₁W hz₂W rfl rfl r₂.reverse rfl hsupp_r₂
    let B := componentOf (torso G U) (Subtype.val ⁻¹' W)ᶜ ⟨z₁, hz₁U⟩ hz₁W
    have hB : IsComponentOf (torso G U) (Subtype.val ⁻¹' W)ᶜ B :=
      isComponentOf_componentOf (torso G U) (Subtype.val ⁻¹' W)ᶜ hz₁W
    have hz₁B : (⟨z₁, hz₁U⟩ : U) ∈ B :=
      self_mem_componentOf (torso G U) (Subtype.val ⁻¹' W)ᶜ hz₁W
    have hz₂B : (⟨z₂, hz₂U⟩ : U) ∈ B :=
      (mem_componentOf_iff hz₁W).mpr ⟨hz₂W, hreach_z⟩
    exact torso_adj_iff.mpr ⟨hxyW, Or.inr ⟨B, hB,
      mem_openNeighborSet_iff.mpr ⟨fun h ↦ hB.subset h x.2, ⟨z₁, hz₁U⟩, hz₁B, hadj_x_z₁.symm⟩,
      mem_openNeighborSet_iff.mpr ⟨fun h ↦ hB.subset h y.2, ⟨z₂, hz₂U⟩, hz₂B, hadj_y_z₂.symm⟩⟩⟩
  · push Not at hhit
    exact torso_adj_iff.mpr ⟨hxyW, Or.inl (torso_adj_of_walk_compl hxyU hxa hby p hhit)⟩

end TorsoWalks

/-! ### 3. Tree Gluing and Component-Restricted Tree-Decomposition Gluing -/

section TreeGluing

variable {V : Type*}

/-- The tree obtained by attaching one copy of `T₂` per index `d : D` onto `T₁` via bridge edges
connecting `Sum.inl (s d)` to `Sum.inr (d, t₂)`. -/
def glueTree {I₁ I₂ D : Type*} (T₁ : SimpleGraph I₁) (T₂ : SimpleGraph I₂)
    (s : D → I₁) (t₂ : I₂) : SimpleGraph (I₁ ⊕ (D × I₂)) where
  Adj
    | .inl a₁, .inl a₂ => T₁.Adj a₁ a₂
    | .inr (d₁, b₁), .inr (d₂, b₂) => d₁ = d₂ ∧ T₂.Adj b₁ b₂
    | .inl a, .inr (d, b) => a = s d ∧ b = t₂
    | .inr (d, b), .inl a => a = s d ∧ b = t₂
  symm := ⟨fun x y ↦ by
    rcases x with a₁ | ⟨d₁, b₁⟩ <;> rcases y with a₂ | ⟨d₂, b₂⟩
    · exact fun h ↦ h.symm
    · exact id
    · exact id
    · rintro ⟨rfl, h⟩; exact ⟨rfl, h.symm⟩⟩
  loopless := ⟨fun x ↦ by
    rcases x with a | ⟨d, b⟩
    · exact T₁.loopless.irrefl a
    · exact fun h ↦ T₂.loopless.irrefl b h.2⟩

/-- Left-side adjacency in `glueTree`. -/
theorem glueTree_adj_inl_inl {I₁ I₂ D : Type*} {T₁ : SimpleGraph I₁} {T₂ : SimpleGraph I₂}
    {s : D → I₁} {t₂ : I₂} {a₁ a₂ : I₁} :
    (glueTree T₁ T₂ s t₂).Adj (Sum.inl a₁) (Sum.inl a₂) ↔ T₁.Adj a₁ a₂ := Iff.rfl

/-- Right-side adjacency in `glueTree`. -/
theorem glueTree_adj_inr_inr {I₁ I₂ D : Type*} {T₁ : SimpleGraph I₁} {T₂ : SimpleGraph I₂}
    {s : D → I₁} {t₂ : I₂} {d₁ d₂ : D} {b₁ b₂ : I₂} :
    (glueTree T₁ T₂ s t₂).Adj (Sum.inr (d₁, b₁)) (Sum.inr (d₂, b₂)) ↔
      d₁ = d₂ ∧ T₂.Adj b₁ b₂ := Iff.rfl

/-- Bridge adjacency in `glueTree`. -/
theorem glueTree_adj_inl_inr {I₁ I₂ D : Type*} {T₁ : SimpleGraph I₁} {T₂ : SimpleGraph I₂}
    {s : D → I₁} {t₂ : I₂} {a : I₁} {d : D} {b : I₂} :
    (glueTree T₁ T₂ s t₂).Adj (Sum.inl a) (Sum.inr (d, b)) ↔ a = s d ∧ b = t₂ := Iff.rfl

/-- `glueTree T₁ T₂ s t₂` is a tree whenever `T₁` and `T₂` are trees. -/
theorem isTree_glueTree {I₁ I₂ D : Type*} {T₁ : SimpleGraph I₁} {T₂ : SimpleGraph I₂}
    (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree) (s : D → I₁) (t₂ : I₂) :
    (glueTree T₁ T₂ s t₂).IsTree := by
  let T := glueTree T₁ T₂ s t₂
  refine ⟨?_, ?_⟩
  · obtain ⟨a₀⟩ := hT₁.connected.nonempty
    let inlHom : T₁ →g T := { toFun := Sum.inl, map_rel' := id }
    let inrHom (d : D) : T₂ →g T :=
      { toFun := fun b ↦ Sum.inr (d, b), map_rel' := fun h ↦ ⟨rfl, h⟩ }
    have hto : ∀ z : I₁ ⊕ (D × I₂), T.Reachable z (Sum.inl a₀) := by
      rintro (a | ⟨d, b⟩)
      · exact (hT₁.connected.preconnected a a₀).map inlHom
      · have h1 : T.Reachable (Sum.inr (d, b)) (Sum.inr (d, t₂)) :=
          (hT₂.connected.preconnected b t₂).map (inrHom d)
        have h2 : T.Adj (Sum.inr (d, t₂)) (Sum.inl (s d)) := ⟨rfl, rfl⟩
        exact h1.trans (h2.reachable.trans ((hT₁.connected.preconnected (s d) a₀).map inlHom))
    exact (connected_iff _).mpr ⟨fun a b ↦ (hto a).trans (hto b).symm, ⟨Sum.inl a₀⟩⟩
  · intro w c hc
    classical
    by_cases hR : ∃ d : D, ∃ b : I₂, Sum.inr (d, b) ∈ c.support
    · rcases hR with ⟨d, b, hmem⟩
      let cr := c.rotate (Sum.inr (d, b)) hmem
      have hcr : cr.IsCycle := hc.rotate hmem
      let S : Set (I₁ ⊕ (D × I₂)) := {z | ∃ y : I₂, z = Sum.inr (d, y)}
      by_cases hall : ∀ z ∈ cr.support, z ∈ S
      · let proj : T.induce S →g T₂ :=
          { toFun := fun z ↦ z.2.choose
            map_rel' := fun {z₁ z₂} hadj ↦ by
              have hTadj : T.Adj z₁.1 z₂.1 := hadj
              rw [z₁.2.choose_spec, z₂.2.choose_spec] at hTadj
              exact hTadj.2 }
        have hproj_inj : Function.Injective proj := fun z₁ z₂ heq ↦ Subtype.ext <| by
          have hchoose : z₁.2.choose = z₂.2.choose := heq
          rw [z₁.2.choose_spec, z₂.2.choose_spec, hchoose]
        have hcS : (cr.induce S hall).IsCycle :=
          Walk.IsCycle.of_map ((Walk.map_induce cr hall).symm ▸ hcr)
        exact hT₂.isAcyclic _ (hcS.map hproj_inj)
      · push Not at hall
        obtain ⟨v, hv_supp, hv_notS⟩ := hall
        let eD : Sym2 (I₁ ⊕ (D × I₂)) := s(Sum.inl (s d), Sum.inr (d, t₂))
        have hcross : ∀ {x y : I₁ ⊕ (D × I₂)} (q : T.Walk x y),
            x ∈ S → y ∉ S → eD ∈ q.edges := by
          intro x y q
          induction q with
          | nil => intro hx hy; exact (hy hx).elim
          | @cons u z _ huz r ih =>
            intro hu hy
            by_cases hzS : z ∈ S
            · exact List.mem_cons_of_mem _ (ih hzS hy)
            · rcases hu with ⟨y₁, rfl⟩
              cases z with
              | inl a =>
                have hpair : a = s d ∧ y₁ = t₂ := huz
                have hmem_e : s(Sum.inr (d, y₁), Sum.inl a) ∈ (Walk.cons huz r).edges :=
                  List.mem_cons_self
                have heq : eD = s(Sum.inr (d, y₁), Sum.inl a) := by
                  simp only [eD, hpair.1, hpair.2, Sym2.eq_swap]
                exact heq ▸ hmem_e
              | inr p =>
                rcases p with ⟨d', y₂⟩
                rcases huz with ⟨rfl, _⟩
                exact absurd ⟨y₂, rfl⟩ hzS
        let q₁ := cr.takeUntil v hv_supp
        let q₂ := cr.dropUntil v hv_supp
        have h1 : eD ∈ q₁.edges := hcross q₁ ⟨b, rfl⟩ hv_notS
        have h2 : eD ∈ q₂.edges := by
          have hr : eD ∈ q₂.reverse.edges := hcross q₂.reverse ⟨b, rfl⟩ hv_notS
          rwa [Walk.edges_reverse, List.mem_reverse] at hr
        have hnodup : (q₁.edges ++ q₂.edges).Nodup := by
          rw [← Walk.edges_append, cr.take_spec hv_supp]
          exact hcr.isTrail.edges_nodup
        exact (List.nodup_append.mp hnodup).2.2 eD h1 eD h2 rfl
    · push Not at hR
      let S₁ : Set (I₁ ⊕ (D × I₂)) := {z | ∃ a : I₁, z = Sum.inl a}
      have hall₁ : ∀ z ∈ c.support, z ∈ S₁ := fun z hz ↦ by
        cases z with
        | inl a => exact ⟨a, rfl⟩
        | inr p => exact (hR p.1 p.2 hz).elim
      let proj₁ : T.induce S₁ →g T₁ :=
        { toFun := fun z ↦ z.2.choose
          map_rel' := fun {z₁ z₂} hadj ↦ by
            have hTadj : T.Adj z₁.1 z₂.1 := hadj
            rw [z₁.2.choose_spec, z₂.2.choose_spec] at hTadj
            exact hTadj }
      have hproj₁_inj : Function.Injective proj₁ := fun z₁ z₂ heq ↦ Subtype.ext <| by
        have hchoose : z₁.2.choose = z₂.2.choose := heq
        rw [z₁.2.choose_spec, z₂.2.choose_spec, hchoose]
      have hcS₁ : (c.induce S₁ hall₁).IsCycle :=
        Walk.IsCycle.of_map ((Walk.map_induce c hall₁).symm ▸ hc)
      exact hT₁.isAcyclic _ (hcS₁.map hproj₁_inj)

/-- Component-restricted gluing of two torso tree-decompositions: if `V = U₁ ∪ U₂` with no edges
between `U₁ \ U₂` and `U₂ \ U₁`, and `U₁ ∩ U₂` is a clique in `torso G U₂`, then width-`≤ k`
tree-decompositions of `torso G U₁` and `torso G U₂` combine into a width-`≤ k`
tree-decomposition of `G` whose bags are subsets of the input bags. -/
theorem glue_td_with_components [Finite V] {G : SimpleGraph V} {U₁ U₂ : Set V} {k : ℕ}
    (hcov : U₁ ∪ U₂ = Set.univ)
    (hsep : ∀ ⦃u : V⦄, u ∈ U₁ \ U₂ → ∀ ⦃v : V⦄, v ∈ U₂ \ U₁ → ¬ G.Adj u v)
    (hcl₂ : (torso G U₂).IsClique (Subtype.val ⁻¹' (U₁ ∩ U₂)))
    {n₁ n₂ : ℕ} {T₁ : SimpleGraph (Fin n₁)} {T₂ : SimpleGraph (Fin n₂)}
    {X₁ : Fin n₁ → Set U₁} {X₂ : Fin n₂ → Set U₂}
    (hW₁ : (torso G U₁).IsTreeDecompositionOfWidthLe T₁ X₁ k)
    (hW₂ : (torso G U₂).IsTreeDecompositionOfWidthLe T₂ X₂ k) :
    ∃ (n : ℕ) (T : SimpleGraph (Fin n)) (X : Fin n → Set V),
      G.IsTreeDecompositionOfWidthLe T X k ∧
      ∀ t : Fin n, (∃ a : Fin n₁, X t ⊆ Subtype.val '' X₁ a) ∨
        (∃ b : Fin n₂, X t ⊆ Subtype.val '' X₂ b) := by
  classical
  have hcomp_sub : ∀ {D : Set V}, IsComponentOf G U₁ᶜ D →
      D ⊆ U₂ \ U₁ ∧ openNeighborSet G D ⊆ U₁ ∩ U₂ := by
    intro D hD
    have hDU₂ : D ⊆ U₂ \ U₁ := fun v hv ↦ by
      have hv1 : v ∉ U₁ := hD.subset hv
      have hvU : v ∈ U₁ ∪ U₂ := hcov ▸ Set.mem_univ v
      exact ⟨hvU.resolve_left hv1, hv1⟩
    refine ⟨hDU₂, fun v hv ↦ ⟨hD.openNeighborSet_subset hv, ?_⟩⟩
    obtain ⟨_, d, hdD, hdv⟩ := mem_openNeighborSet_iff.mp hv
    by_contra hv2
    exact hsep ⟨hD.openNeighborSet_subset hv, hv2⟩ (hDU₂ hdD) hdv.symm
  obtain ⟨t₂, ht₂⟩ := hW₂.1.exists_subset_bag_of_isClique (Set.toFinite _) hcl₂
  let Comp := {D : Set V // IsComponentOf G U₁ᶜ D}
  have : Finite Comp := Subtype.finite
  have hex_s : ∀ D : Comp, ∃ a : Fin n₁, Subtype.val ⁻¹' openNeighborSet G D.1 ⊆ X₁ a :=
    fun D ↦ hW₁.1.exists_subset_bag_of_isClique (Set.toFinite _)
      (isClique_preimage_openNeighborSet_torso D.2)
  let s : Comp → Fin n₁ := fun D ↦ (hex_s D).choose
  have hs : ∀ D : Comp, Subtype.val ⁻¹' openNeighborSet G D.1 ⊆ X₁ (s D) :=
    fun D ↦ (hex_s D).choose_spec
  let T := glueTree T₁ T₂ s t₂
  let X : Fin n₁ ⊕ (Comp × Fin n₂) → Set V := fun
    | .inl a => Subtype.val '' X₁ a
    | .inr (D, b) => (Subtype.val '' X₂ b) ∩ (D.1 ∪ openNeighborSet G D.1)
  have hTD : G.IsTreeDecomposition T X := by
    refine isTreeDecomposition_iff.mpr ⟨isTree_glueTree hW₁.1.isTree hW₂.1.isTree s t₂, ?_, ?_, ?_⟩
    · refine Set.eq_univ_of_forall fun v ↦ Set.mem_iUnion.mpr ?_
      by_cases hv1 : v ∈ U₁
      · obtain ⟨a, ha⟩ := hW₁.1.exists_mem_of_vertex ⟨v, hv1⟩
        exact ⟨Sum.inl a, ⟨⟨v, hv1⟩, ha, rfl⟩⟩
      · let D : Comp := ⟨componentOf G U₁ᶜ v hv1, isComponentOf_componentOf G U₁ᶜ hv1⟩
        have hvD : v ∈ D.1 := self_mem_componentOf G U₁ᶜ hv1
        have hv2 : v ∈ U₂ := ((hcomp_sub D.2).1 hvD).1
        obtain ⟨b, hb⟩ := hW₂.1.exists_mem_of_vertex ⟨v, hv2⟩
        exact ⟨Sum.inr (D, b), ⟨⟨⟨v, hv2⟩, hb, rfl⟩, Or.inl hvD⟩⟩
    · intro x y hxy
      by_cases hx1 : x ∈ U₁
      · by_cases hy1 : y ∈ U₁
        · obtain ⟨a, hax, hay⟩ := hW₁.1.exists_bag_of_adj
            (induce_le_torso G U₁ (show (G.induce U₁).Adj ⟨x, hx1⟩ ⟨y, hy1⟩ from hxy))
          exact ⟨Sum.inl a, ⟨⟨x, hx1⟩, hax, rfl⟩, ⟨⟨y, hy1⟩, hay, rfl⟩⟩
        · let D : Comp := ⟨componentOf G U₁ᶜ y hy1, isComponentOf_componentOf G U₁ᶜ hy1⟩
          have hyD : y ∈ D.1 := self_mem_componentOf G U₁ᶜ hy1
          have hxN : x ∈ openNeighborSet G D.1 :=
            mem_openNeighborSet_iff.mpr ⟨fun h ↦ D.2.subset h hx1, y, hyD, hxy.symm⟩
          have hx2 : x ∈ U₂ := ((hcomp_sub D.2).2 hxN).2
          have hy2 : y ∈ U₂ := ((hcomp_sub D.2).1 hyD).1
          obtain ⟨b, hbx, hby⟩ := hW₂.1.exists_bag_of_adj
            (induce_le_torso G U₂ (show (G.induce U₂).Adj ⟨x, hx2⟩ ⟨y, hy2⟩ from hxy))
          exact ⟨Sum.inr (D, b), ⟨⟨⟨x, hx2⟩, hbx, rfl⟩, Or.inr hxN⟩,
            ⟨⟨⟨y, hy2⟩, hby, rfl⟩, Or.inl hyD⟩⟩
      · let D : Comp := ⟨componentOf G U₁ᶜ x hx1, isComponentOf_componentOf G U₁ᶜ hx1⟩
        have hxD : x ∈ D.1 := self_mem_componentOf G U₁ᶜ hx1
        have hy_mem : y ∈ D.1 ∪ openNeighborSet G D.1 := by
          by_cases hy1 : y ∈ U₁
          · exact Or.inr (mem_openNeighborSet_iff.mpr ⟨fun h ↦ D.2.subset h hy1, x, hxD, hxy⟩)
          · exact Or.inl ((mem_componentOf_iff hx1).mpr ⟨hy1, Adj.reachable hxy⟩)
        have hx2 : x ∈ U₂ := ((hcomp_sub D.2).1 hxD).1
        have hy2 : y ∈ U₂ := hy_mem.elim (fun h ↦ ((hcomp_sub D.2).1 h).1)
          (fun h ↦ ((hcomp_sub D.2).2 h).2)
        obtain ⟨b, hbx, hby⟩ := hW₂.1.exists_bag_of_adj
          (induce_le_torso G U₂ (show (G.induce U₂).Adj ⟨x, hx2⟩ ⟨y, hy2⟩ from hxy))
        exact ⟨Sum.inr (D, b), ⟨⟨⟨x, hx2⟩, hbx, rfl⟩, Or.inl hxD⟩,
          ⟨⟨⟨y, hy2⟩, hby, rfl⟩, hy_mem⟩⟩
    · intro v
      let F : Set (Fin n₁ ⊕ (Comp × Fin n₂)) := {z | v ∈ X z}
      by_cases hv1 : v ∈ U₁
      · obtain ⟨a₀, ha₀⟩ := hW₁.1.exists_mem_of_vertex ⟨v, hv1⟩
        have ha₀F : Sum.inl a₀ ∈ F := ⟨⟨v, hv1⟩, ha₀, rfl⟩
        have hreachL : ∀ {a : Fin n₁} (ha : Sum.inl a ∈ F),
            (T.induce F).Reachable ⟨Sum.inl a, ha⟩ ⟨Sum.inl a₀, ha₀F⟩ := by
          intro a ha
          rcases id ha with ⟨⟨x, hx⟩, hxa, rfl⟩
          let φ₁ : T₁.induce {i | ⟨x, hx⟩ ∈ X₁ i} →g T.induce F :=
            { toFun := fun i ↦ ⟨Sum.inl i.1, ⟨⟨x, hx⟩, i.2, rfl⟩⟩, map_rel' := id }
          exact (hW₁.1.preconnected_fiber ⟨x, hx⟩ ⟨a, hxa⟩ ⟨a₀, ha₀⟩).map φ₁
        have hto : ∀ z : F, (T.induce F).Reachable z ⟨Sum.inl a₀, ha₀F⟩ := by
          rintro ⟨a | ⟨D, b⟩, hz⟩
          · exact hreachL hz
          · rcases id hz with ⟨⟨⟨x, hx2⟩, hxb, rfl⟩, hmemD⟩
            have hvN : x ∈ openNeighborSet G D.1 :=
              hmemD.resolve_left fun h ↦ D.2.subset h hv1
            have hx_inter : x ∈ U₁ ∩ U₂ := (hcomp_sub D.2).2 hvN
            have ht₂_mem : (⟨x, hx2⟩ : U₂) ∈ X₂ t₂ := ht₂ hx_inter
            have hsD_mem : (⟨x, hv1⟩ : U₁) ∈ X₁ (s D) := hs D hvN
            have hbr1 : Sum.inr (D, t₂) ∈ F := ⟨⟨⟨x, hx2⟩, ht₂_mem, rfl⟩, Or.inr hvN⟩
            have hbr2 : Sum.inl (s D) ∈ F := ⟨⟨x, hv1⟩, hsD_mem, rfl⟩
            let φ₂ : T₂.induce {j | ⟨x, hx2⟩ ∈ X₂ j} →g T.induce F :=
              { toFun := fun j ↦ ⟨Sum.inr (D, j.1), ⟨⟨⟨x, hx2⟩, j.2, rfl⟩, Or.inr hvN⟩⟩
                map_rel' := fun h ↦ ⟨rfl, h⟩ }
            have h1 : (T.induce F).Reachable ⟨Sum.inr (D, b), hz⟩ ⟨Sum.inr (D, t₂), hbr1⟩ :=
              (hW₂.1.preconnected_fiber ⟨x, hx2⟩ ⟨b, hxb⟩ ⟨t₂, ht₂_mem⟩).map φ₂
            have hbridge : (T.induce F).Adj ⟨Sum.inr (D, t₂), hbr1⟩ ⟨Sum.inl (s D), hbr2⟩ :=
              ⟨rfl, rfl⟩
            exact h1.trans (hbridge.reachable.trans (hreachL hbr2))
        exact fun z₁ z₂ ↦ (hto z₁).trans (hto z₂).symm
      · rintro ⟨a₁ | ⟨D₁, b₁⟩, h₁⟩ ⟨a₂ | ⟨D₂, b₂⟩, h₂⟩
        · rcases id h₁ with ⟨⟨x, hx⟩, _, rfl⟩; exact absurd hx hv1
        · rcases id h₁ with ⟨⟨x, hx⟩, _, rfl⟩; exact absurd hx hv1
        · rcases id h₂ with ⟨⟨x, hx⟩, _, rfl⟩; exact absurd hx hv1
        · rcases id h₁ with ⟨⟨⟨x, hx2⟩, hxb₁, rfl⟩, hmem₁⟩
          rcases id h₂ with ⟨⟨⟨y, hy2⟩, hyb₂, hyx⟩, hmem₂⟩
          have hxD₁ : x ∈ D₁.1 := hmem₁.resolve_right fun h ↦ hv1 (D₁.2.openNeighborSet_subset h)
          have hxD₂ : x ∈ D₂.1 := hmem₂.resolve_right fun h ↦ hv1 (D₂.2.openNeighborSet_subset h)
          have hDeq : D₁ = D₂ := Subtype.ext (D₁.2.eq_of_mem D₂.2 hxD₁ hxD₂)
          subst hDeq
          have hy2' : (⟨y, hy2⟩ : U₂) = ⟨x, hx2⟩ := Subtype.ext hyx
          have hxb₂ : (⟨x, hx2⟩ : U₂) ∈ X₂ b₂ := hy2' ▸ hyb₂
          let φ₂ : T₂.induce {j | ⟨x, hx2⟩ ∈ X₂ j} →g T.induce F :=
            { toFun := fun j ↦ ⟨Sum.inr (D₁, j.1), ⟨⟨⟨x, hx2⟩, j.2, rfl⟩, Or.inl hxD₁⟩⟩
              map_rel' := fun h ↦ ⟨rfl, h⟩ }
          exact (hW₂.1.preconnected_fiber ⟨x, hx2⟩ ⟨b₁, hxb₁⟩ ⟨b₂, hxb₂⟩).map φ₂
  have hW : G.IsTreeDecompositionOfWidthLe T X k := by
    refine ⟨hTD, ?_⟩
    rintro (a | ⟨D, b⟩)
    · exact ⟨(hW₁.2 a).1.image Subtype.val,
        (Set.ncard_image_le (hW₁.2 a).1).trans (hW₁.2 a).2⟩
    · have hfin : (Subtype.val '' X₂ b).Finite := (hW₂.2 b).1.image Subtype.val
      exact ⟨hfin.subset Set.inter_subset_left,
        (Set.ncard_le_ncard Set.inter_subset_left hfin).trans
          ((Set.ncard_image_le (hW₂.2 b).1).trans (hW₂.2 b).2)⟩
  let _ : Fintype Comp := Fintype.ofFinite Comp
  let e : Fin (Fintype.card (Fin n₁ ⊕ (Comp × Fin n₂))) ≃ Fin n₁ ⊕ (Comp × Fin n₂) :=
    (Fintype.equivFin _).symm
  let iso : T.comap e ≃g T := { toEquiv := e, map_rel_iff' := Iff.rfl }
  refine ⟨_, T.comap e, X ∘ e, ⟨hW.1.comap_treeIso iso, fun t ↦ hW.2 (e t)⟩, fun t ↦ ?_⟩
  cases h : e t with
  | inl a => exact Or.inl ⟨a, by simp [X, h]⟩
  | inr p => exact Or.inr ⟨p.2, by simp [X, h]⟩

end TreeGluing

end Papers.arxiv_2202_07793
