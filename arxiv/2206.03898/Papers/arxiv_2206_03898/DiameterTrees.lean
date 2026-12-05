module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simona Boyadzhiyska, Dennis Clemens,
   Pranshu Gupta, Jonathan Rollin, "Ramsey Equivalence for Asymmetric Pairs of Graphs",
   arXiv:2206.03898, https://arxiv.org/abs/2206.03898, DOI: https://doi.org/10.1137/23m1558239.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.VertexSpan.BridgeMetric
public import Papers.arxiv_2206_03898.Defs

import PaperLib.Combinatorics.SimpleGraph.RootedTree
import Papers.arxiv_2206_03898.TreeGadgets

/-!
# Odd-Diameter Tree Ramsey Non-Equivalence and Structural Helpers

This module provides shared tree-metric and clique helpers together with the odd-diameter
distinguishing graph construction (`T.diam = 2 * r + 1`) for Section 4.1
(`thm:non-equivalent_trees`) of Simona Boyadzhiyska, Dennis Clemens, Pranshu Gupta, and Jonathan
Rollin, *Ramsey equivalence for asymmetric pairs of graphs* (`arXiv:2206.03898`,
DOI `10.1137/23m1558239`, CC BY 4.0), under standard Lean axioms (using the Nešetřil–Rödl
results imported via `TreeGadgets.lean`). The even-diameter construction and main theorems
(`thm_nonEquivalentTrees`, `thm_diameterTrees`, and the literal-statement disproof) live in
`DiameterTreesEven.lean`.

## Main declarations

- `Papers.«arxiv-2206.03898».even_diam_tree_structure`: structural characterization of the unique
  center and longest-path neighbors in any finite tree of even diameter `2 * r` (`1 ≤ r`).
- `Papers.«arxiv-2206.03898».exists_distinguishing_of_odd_diam`: constructs a finite graph `F`
  with `F.IsEdgeRamsey₂ T K_t` and `¬ F.IsEdgeRamsey₂ T (K_t · K_2)` whenever `T.diam = 2 * r + 1`
  and `3 ≤ t`.
- `Papers.«arxiv-2206.03898».labelGraph_adj_iff_get` (`labelGraph_adj_iff_get`): helper
  characterizing adjacency in `C.labelGraph k`.

## Source correspondence

- `paper.tex:687-753` (Theorem 4.1): `even_diam_tree_structure` and
  `exists_distinguishing_of_odd_diam` (`T.diam = 2 * r + 1`).

## Formalization notes

None in this helper and odd-diameter module; see `DiameterTreesEven.lean` and
`README.md#formalization-notes` for
the missing `3 ≤ T.diam` and `H ≄g K_t` hypotheses in Theorem 4.1.
-/

public section

namespace Papers.arxiv_2206_03898

open SimpleGraph

/-! ### 1. General Clique, Edge-Labeling, and Tree-Center Helpers -/

section Helpers

/-- Adjacency in `C.labelGraph k` holds iff the base graph has an edge with label `k`. -/
lemma labelGraph_adj_iff_get {V K : Type*} {G : SimpleGraph V} {C : G.EdgeLabeling K}
    {k : K} {x y : V} : (C.labelGraph k).Adj x y ↔ ∃ H : G.Adj x y, C.get x y H = k := by
  constructor
  · intro h
    exact (EdgeLabeling.labelGraph_adj x y).mp h
  · intro h
    exact (EdgeLabeling.labelGraph_adj x y).mpr h

/-- If `base` is the unique `t`-clique in `B` and has no outgoing edges, then `K_t · K_2 ⋢ B`. -/
lemma not_isContained_kt_k2_of_only_base {V : Type*} {B : SimpleGraph V} {t : ℕ}
    (ht : 1 ≤ t) {base : Finset V}
    (honly : ∀ K : Finset V, B.IsNClique t K → K = base)
    (hno_out : ∀ u ∈ base, ∀ v ∉ base, ¬ B.Adj u v) :
    ¬ (cliqueAttachedCliques t 1 2 ⊑ B) := by
  classical
  rintro ⟨f⟩
  let K : Finset V := Finset.univ.image (fun i : Fin t ↦ f (.inl i))
  have hK_card : K.card = t := by
    have hinj : Function.Injective (fun i : Fin t ↦ f (.inl i)) :=
      fun _ _ h ↦ Sum.inl_injective (f.injective h)
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hK_cl : B.IsClique K := by
    intro x hx y hy hxy
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hy
    exact f.toHom.map_adj (cliqueAttachedCliques_adj_inl_inl.mpr fun h ↦ hxy (by rw [h]))
  have hK_eq : K = base := honly K ⟨hK_cl, hK_card⟩
  let z0 : Fin t := ⟨0, ht⟩
  have hu : f (.inl z0) ∈ base := hK_eq ▸ Finset.mem_image.mpr ⟨z0, Finset.mem_univ _, rfl⟩
  have hv : f (.inr (0, 0)) ∉ base := by
    rw [← hK_eq]
    intro hmem
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hmem
    exact Sum.inl_ne_inr (f.injective hi)
  exact hno_out _ hu _ hv (f.toHom.map_adj (cliqueAttachedCliques_adj_inl_inr.mpr rfl))

/-- Every acyclic graph is `K_3`-free. -/
lemma cliqueFree_three_of_isAcyclic {W : Type*} {T : SimpleGraph W}
    (hT : T.IsAcyclic) : T.CliqueFree 3 := by
  intro K hK
  classical
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by rw [hK.card_eq]; omega)
  obtain ⟨b, hb⟩ := Finset.card_pos.mp
    (by rw [Finset.card_erase_of_mem ha, hK.card_eq]; omega : 0 < (K.erase a).card)
  have hab : a ≠ b := (Finset.ne_of_mem_erase hb).symm
  have hbK : b ∈ K := Finset.mem_of_mem_erase hb
  obtain ⟨c, hc⟩ := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem ha, hK.card_eq]
    omega : 0 < ((K.erase a).erase b).card)
  have hbc : b ≠ c := (Finset.ne_of_mem_erase hc).symm
  have hc' := Finset.mem_of_mem_erase hc
  have hac : a ≠ c := (Finset.ne_of_mem_erase hc').symm
  have hcK : c ∈ K := Finset.mem_of_mem_erase hc'
  let w : T.Walk a a :=
    .cons (hK.isClique ha hbK hab)
      (.cons (hK.isClique hbK hcK hbc)
        (.cons (hK.isClique hcK ha hac.symm) .nil))
  exact hT w (by simp [w, Walk.cons_isCycle_iff, hab, hbc, hac, hab.symm, hac.symm])

/-- Every acyclic graph has clique number at most `2`. -/
lemma cliqueNum_le_two_of_isAcyclic {W : Type*} {T : SimpleGraph W}
    (hT : T.IsAcyclic) : T.cliqueNum ≤ 2 := by
  by_contra! h
  obtain ⟨K, hK⟩ := T.exists_isNClique_cliqueNum
  have h3 : 3 ≤ K.card := by rw [hK.card_eq]; omega
  obtain ⟨S, hSK, hScard⟩ := Finset.exists_subset_card_eq h3
  exact cliqueFree_three_of_isAcyclic hT S ⟨hK.isClique.subset hSK, hScard⟩

/-- Any graph on fewer than `t` vertices is `K_t`-free. -/
lemma cliqueFree_of_card_lt {W : Type*} [Fintype W] {G : SimpleGraph W} {t : ℕ}
    (hcard : Fintype.card W < t) : G.CliqueFree t := fun K hK ↦ by
  have hle : K.card ≤ Fintype.card W := Finset.card_le_univ K
  rw [hK.card_eq] at hle; omega

/-- In a tree, the distance between two vertices equals the length of any simple path between
them. -/
lemma isTree_dist_eq_path_length {W : Type*} {T : SimpleGraph W} (hT : T.IsTree)
    {u v : W} {p : T.Walk u v} (hp : p.IsPath) : T.dist u v = p.length := by
  have heq : p = hT.uniquePath u v :=
    Subtype.ext_iff.mp ((hT.isAcyclic.subsingleton_path u v).elim ⟨p, hp⟩
      ⟨hT.uniquePath u v, hT.uniquePath_isPath u v⟩)
  rw [heq]; exact (hT.uniquePath_length_eq_dist u v).symm

private lemma walk_takeUntil_length {W : Type*} {G : SimpleGraph W} [DecidableEq W]
    {u v : W} (p : G.Walk u v) {k : ℕ} (hk : k ≤ p.length) (hp : p.IsPath) :
    (p.takeUntil (p.getVert k) (Walk.getVert_mem_support p k)).length = k := by
  have hget : ∀ {a b : W} (q : G.Walk a b) (i : ℕ), i ≤ q.length → q.IsPath →
      (q.takeUntil (q.getVert i) (Walk.getVert_mem_support q i)).length = i := by
    intro a b q
    induction q with
    | nil => intro i hi _; simp [Nat.le_zero.mp hi]
    | @cons x y z hxy rest ih =>
      intro i hi hq
      cases i with
      | zero => simp
      | succ i =>
        have hne : rest.getVert i ≠ x := by
          intro heq
          have hmem : x ∈ rest.support := heq ▸ Walk.getVert_mem_support rest i
          exact (Walk.cons_isPath_iff _ _).mp hq |>.2 hmem
        simp only [Walk.getVert_cons_succ,
          Walk.takeUntil_cons (Walk.getVert_mem_support rest i) hne.symm hxy, Walk.length_cons]
        rw [ih i (by simpa using hi) ((Walk.cons_isPath_iff _ _).mp hq).1]
  exact hget p k hk hp

private lemma walk_dropUntil_length {W : Type*} {G : SimpleGraph W} [DecidableEq W]
    {u v : W} (p : G.Walk u v) {k : ℕ} (hk : k ≤ p.length) (hp : p.IsPath) :
    (p.dropUntil (p.getVert k) (Walk.getVert_mem_support p k)).length = p.length - k := by
  have hspec := Walk.take_spec p (Walk.getVert_mem_support p k)
  have hlen := congrArg Walk.length hspec
  rw [Walk.length_append, walk_takeUntil_length p hk hp] at hlen
  omega

/-- Distances from the `k`-th vertex of a simple path `p` in a tree to the endpoints of `p`. -/
lemma isTree_dist_getVert_endpoints {W : Type*} {T : SimpleGraph W} (hT : T.IsTree)
    {a b : W} {p : T.Walk a b} (hp : p.IsPath) {k : ℕ} (hk : k ≤ p.length) :
    T.dist a (p.getVert k) = k ∧ T.dist (p.getVert k) b = p.length - k := by
  classical
  have hmem := Walk.getVert_mem_support p k
  have htake : (p.takeUntil (p.getVert k) hmem).IsPath := hp.takeUntil hmem
  have hdrop : (p.dropUntil (p.getVert k) hmem).IsPath := hp.dropUntil hmem
  exact ⟨(isTree_dist_eq_path_length hT htake).trans (walk_takeUntil_length p hk hp),
    (isTree_dist_eq_path_length hT hdrop).trans (walk_dropUntil_length p hk hp)⟩

/-- The endpoints of a simple path `p` in a tree lie on opposite sides of the bridge
`s(p.getVert k, p.getVert (k + 1))`. -/
lemma isTree_bridgeReachSet_endpoints_of_path {W : Type*} {T : SimpleGraph W}
    (hT : T.IsTree) {a b : W} {p : T.Walk a b} (hp : p.IsPath) {k : ℕ} (hk : k < p.length) :
    a ∈ T.bridgeReachSet (p.getVert k) (p.getVert (k + 1)) ∧
    b ∈ T.bridgeReachSet (p.getVert (k + 1)) (p.getVert k) := by
  classical
  let x := p.getVert k
  let y := p.getVert (k + 1)
  have hxy : T.Adj x y := p.adj_getVert_succ hk
  have hbr : T.IsBridge s(x, y) := isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hxy
  have hda : T.dist a x = k := (isTree_dist_getVert_endpoints hT hp (le_of_lt hk)).1
  have hdb : T.dist y b = p.length - (k + 1) :=
    (isTree_dist_getVert_endpoints hT hp (Nat.succ_le_of_lt hk)).2
  have hda' : T.dist a y = k + 1 := (isTree_dist_getVert_endpoints hT hp (Nat.succ_le_of_lt hk)).1
  have hdb' : T.dist x b = p.length - k := (isTree_dist_getVert_endpoints hT hp (le_of_lt hk)).2
  constructor
  · rcases hT.connected.preconnected.mem_bridgeReachSet_or_swap x y a with ha | ha
    · exact ha
    · have hadd := (Sym2.eq_swap ▸ hbr).dist_eq_add_one_add_of_adj hxy.symm ha
        (T.self_mem_bridgeReachSet x y)
      rw [SimpleGraph.dist_self] at hadd
      omega
  · rcases hT.connected.preconnected.mem_bridgeReachSet_or_swap x y b with hb | hb
    · have hadd := hbr.dist_eq_add_one_add_of_adj hxy hb (T.self_mem_bridgeReachSet y x)
      rw [SimpleGraph.dist_self] at hadd
      rw [SimpleGraph.dist_comm (u := b) (v := y),
        SimpleGraph.dist_comm (u := b) (v := x)] at hadd
      omega
    · exact hb

/-- Every finite tree of odd diameter `2 * r + 1` has a central edge `xy` whose removal leaves
two rooted branches of depth at most `r`. -/
private lemma exists_central_edge_of_odd_diam {W : Type*} [Finite W] {T : SimpleGraph W}
    (hT : T.IsTree) {r : ℕ} (hdiam : T.diam = 2 * r + 1) :
    ∃ x y : W, T.Adj x y ∧
      (∀ z ∈ T.bridgeReachSet x y, T.dist x z ≤ r) ∧
      (∀ z ∈ T.bridgeReachSet y x, T.dist y z ≤ r) := by
  have := hT.connected.nonempty
  have hed : T.ediam ≠ ⊤ := T.connected_iff_ediam_ne_top.mp hT.connected
  obtain ⟨a, b, hab⟩ := T.exists_dist_eq_diam
  let p := hT.uniquePath a b
  have hp : p.IsPath := hT.uniquePath_isPath a b
  have hplen : p.length = 2 * r + 1 := (hT.uniquePath_length_eq_dist a b).trans (hab.trans hdiam)
  have hrlt : r < p.length := by omega
  let x := p.getVert r
  let y := p.getVert (r + 1)
  have hxy : T.Adj x y := p.adj_getVert_succ hrlt
  have hbr : T.IsBridge s(x, y) := isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hxy
  obtain ⟨ha, hb⟩ := isTree_bridgeReachSet_endpoints_of_path hT hp hrlt
  have hda : T.dist a x = r := (isTree_dist_getVert_endpoints hT hp (le_of_lt hrlt)).1
  have hdb : T.dist y b = r := by
    have h := (isTree_dist_getVert_endpoints hT hp (Nat.succ_le_of_lt hrlt)).2
    change T.dist y b = p.length - (r + 1) at h
    omega
  refine ⟨x, y, hxy, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · have hadd := hbr.dist_eq_add_one_add_of_adj hxy hz hb
    have hle : T.dist z b ≤ 2 * r + 1 := hdiam ▸ T.dist_le_diam hed
    rw [SimpleGraph.dist_comm (u := x) (v := z)]
    omega
  · have hadd := hbr.dist_eq_add_one_add_of_adj hxy ha hz
    have hle : T.dist a z ≤ 2 * r + 1 := hdiam ▸ T.dist_le_diam hed
    omega

/-- In a tree, for distinct neighbors `y ≠ z` of `x`, the `y`-branch `bridgeReachSet y x` lies
inside `bridgeReachSet x z`. -/
lemma bridgeReachSet_subset_of_adj_ne {W : Type*} {T : SimpleGraph W} (hT : T.IsTree)
    {x y z : W} (hxy : T.Adj x y) (hxz : T.Adj x z) (hyz : y ≠ z) :
    T.bridgeReachSet y x ⊆ T.bridgeReachSet x z := by
  classical
  have hy_in : y ∈ T.bridgeReachSet x z := by
    have hne : s(x, y) ≠ s(x, z) := by
      intro h
      rcases Sym2.eq_iff.mp h with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
      · exact hyz rfl
      · exact hxy.ne rfl
    exact (hxy.mem_bridgeReachSet_iff hne).mp (T.self_mem_bridgeReachSet x z)
  intro w hw
  obtain ⟨q⟩ := T.reachable_deleteEdges_of_mem_bridgeReachSet (T.self_mem_bridgeReachSet y x) hw
  have hpath := q.toPath
  let p_map := hpath.1.map (Hom.ofLE (deleteEdges_le _))
  have hno_xz : s(x, z) ∉ p_map.edges := by
    intro hmem
    have hx_supp : x ∈ p_map.support :=
      Walk.fst_mem_support_of_mem_edges _ hmem
    rw [Walk.support_map] at hx_supp
    obtain ⟨u, hu_supp, hux⟩ := List.mem_map.mp hx_supp
    have hx_in : x ∈ T.bridgeReachSet y x :=
      Walk.mem_bridgeReachSet_of_mem_support_of_notMem_edges (p := p_map)
        (T.self_mem_bridgeReachSet y x) (by
          intro hsm
          rw [Walk.edges_map] at hsm
          obtain ⟨e, he, hmap⟩ := List.mem_map.mp hsm
          have hdel := hpath.1.edges_subset_edgeSet he
          rw [edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff] at hdel
          exact hdel.2 (by simpa [Sym2.eq_swap] using hmap))
        (by rw [Walk.support_map]; exact List.mem_map.mpr ⟨u, hu_supp, hux⟩)
    exact (isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hxy.symm).notMem_bridgeReachSet hx_in
  exact Walk.mem_bridgeReachSet_of_mem_support_of_notMem_edges hy_in hno_xz
    (Walk.end_mem_support _)

/-- In a tree, distinct neighbors `y ≠ z` of `x` have disjoint branches `bridgeReachSet y x`
and `bridgeReachSet z x`. -/
lemma disjoint_bridgeReachSet_of_adj_ne {W : Type*} {T : SimpleGraph W} (hT : T.IsTree)
    {x y z : W} (hxy : T.Adj x y) (hxz : T.Adj x z) (hyz : y ≠ z) :
    Disjoint (T.bridgeReachSet y x) (T.bridgeReachSet z x) := by
  have hbrz : T.IsBridge s(x, z) := isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hxz
  exact hbrz.disjoint_bridgeReachSet.mono_left (bridgeReachSet_subset_of_adj_ne hT hxy hxz hyz)

/-- Structural characterization of the unique center `x` and longest-path neighbors in any finite
tree of even diameter `2 * r` (`1 ≤ r`). -/
lemma even_diam_tree_structure {W : Type*} [Finite W] {T : SimpleGraph W}
    (hT : T.IsTree) {r : ℕ} (hr : 1 ≤ r) (hdiam : T.diam = 2 * r) :
    ∃ x : W, T.center = {x} ∧
      (∀ z : W, T.dist x z ≤ r) ∧
      (∀ z : W, T.Adj x z →
        (OnLongestPath T z ↔ ∃ w ∈ T.bridgeReachSet z x, T.dist z w = r - 1)) ∧
      (∀ (a b : W) (p : T.Walk a b), p.IsPath → p.length = 2 * r → p.getVert r = x) ∧
      2 ≤ {z : W | T.Adj x z ∧ OnLongestPath T z}.ncard := by
  have := hT.connected.nonempty
  have hed : T.ediam ≠ ⊤ := T.connected_iff_ediam_ne_top.mp hT.connected
  have hed_eq : T.ediam = ((2 * r : ℕ) : ℕ∞) := by
    rw [← hdiam]; exact (T.natCast_diam_eq_ediam_iff.mpr hed).symm
  obtain ⟨a₀, b₀, hab₀⟩ := T.exists_dist_eq_diam
  let p₀ := hT.uniquePath a₀ b₀
  have hp₀ : p₀.IsPath := hT.uniquePath_isPath a₀ b₀
  have hp₀len : p₀.length = 2 * r := (hT.uniquePath_length_eq_dist a₀ b₀).trans (hab₀.trans hdiam)
  let x := p₀.getVert r
  let y₁ := p₀.getVert (r - 1)
  let y₂ := p₀.getVert (r + 1)
  have hxy₁ : T.Adj x y₁ := by
    have hlt : r - 1 < p₀.length := by omega
    have hadj := p₀.adj_getVert_succ hlt
    have hsucc : r - 1 + 1 = r := by omega
    rw [hsucc] at hadj; exact hadj.symm
  have hxy₂ : T.Adj x y₂ := p₀.adj_getVert_succ (by omega)
  have hy₁₂ : y₁ ≠ y₂ := by
    intro heq
    have hda₁ : T.dist a₀ y₁ = r - 1 := (isTree_dist_getVert_endpoints hT hp₀ (by omega)).1
    have hda₂ : T.dist a₀ y₂ = r + 1 := (isTree_dist_getVert_endpoints hT hp₀ (by omega)).1
    rw [heq] at hda₁; omega
  have ha₀_in : a₀ ∈ T.bridgeReachSet y₁ x := by
    have hlt : r - 1 < p₀.length := by omega
    have h := (isTree_bridgeReachSet_endpoints_of_path hT hp₀ hlt).1
    have hsucc : r - 1 + 1 = r := by omega
    simpa only [y₁, x, hsucc] using h
  have hb₀_in : b₀ ∈ T.bridgeReachSet y₂ x :=
    (isTree_bridgeReachSet_endpoints_of_path hT hp₀ (by omega)).2
  have hda₀ : T.dist a₀ y₁ = r - 1 := (isTree_dist_getVert_endpoints hT hp₀ (by omega)).1
  have hdb₀ : T.dist y₂ b₀ = r - 1 := by
    have h := (isTree_dist_getVert_endpoints hT hp₀ (k := r + 1) (by omega)).2
    change T.dist y₂ b₀ = p₀.length - (r + 1) at h
    omega
  have hbr₁ : T.IsBridge s(x, y₁) := isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hxy₁
  have hbr₂ : T.IsBridge s(x, y₂) := isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hxy₂
  have hdisj₁₂ : Disjoint (T.bridgeReachSet y₁ x) (T.bridgeReachSet y₂ x) :=
    disjoint_bridgeReachSet_of_adj_ne hT hxy₁ hxy₂ hy₁₂
  have hdist_le : ∀ z : W, T.dist x z ≤ r := fun z ↦ by
    rcases hT.connected.preconnected.mem_bridgeReachSet_or_swap x y₂ z with hz | hz
    · have hadd := hbr₂.dist_eq_add_one_add_of_adj hxy₂ hz hb₀_in
      have hle : T.dist z b₀ ≤ 2 * r := hdiam ▸ T.dist_le_diam hed
      rw [SimpleGraph.dist_comm (u := x) (v := z)]; omega
    · have hz' : z ∈ T.bridgeReachSet x y₁ :=
        (hT.connected.preconnected.mem_bridgeReachSet_swap_iff_notMem
          (Sym2.eq_swap ▸ hbr₁) z).mpr (Set.disjoint_right.mp hdisj₁₂ hz)
      have hadd := hbr₁.dist_eq_add_one_add_of_adj hxy₁ hz' ha₀_in
      have hle : T.dist z a₀ ≤ 2 * r := hdiam ▸ T.dist_le_diam hed
      rw [SimpleGraph.dist_comm (u := a₀) (v := y₁)] at hda₀
      rw [SimpleGraph.dist_comm (u := x) (v := z)]; omega
  have hecc_x : T.eccent x = (r : ℕ∞) := by
    apply le_antisymm
    · rw [eccent_le_iff]; intro z
      rw [← (hT.connected x z).coe_dist_eq_edist]
      exact_mod_cast hdist_le z
    · have hle := T.ediam_le_two_mul_eccent x
      rw [hed_eq] at hle
      have hne : T.eccent x ≠ ⊤ := by
        intro htop
        have hbot : T.eccent x ≤ (r : ℕ∞) := by
          rw [eccent_le_iff]; intro z
          rw [← (hT.connected x z).coe_dist_eq_edist]
          exact_mod_cast hdist_le z
        rw [htop] at hbot
        exact absurd hbot (by simp)
      obtain ⟨e, he⟩ := ENat.ne_top_iff_exists.mp hne
      rw [← he] at hle ⊢
      have : 2 * r ≤ 2 * e := by exact_mod_cast hle
      exact_mod_cast (by omega : r ≤ e)
  have hrad : T.radius = (r : ℕ∞) := by
    apply le_antisymm
    · exact T.radius_le_eccent.trans hecc_x.le
    · have hle := T.ediam_le_two_mul_radius
      rw [hed_eq] at hle
      have hne : T.radius ≠ ⊤ :=
        ne_top_of_le_ne_top (by rw [hecc_x]; exact ENat.natCast_ne_top _)
          (T.radius_le_eccent (u := x))
      obtain ⟨e, he⟩ := ENat.ne_top_iff_exists.mp hne
      rw [← he] at hle ⊢
      have : 2 * r ≤ 2 * e := by exact_mod_cast hle
      exact_mod_cast (by omega : r ≤ e)
  have hcenter : T.center = {x} := by
    ext u; simp only [mem_center_iff, Set.mem_singleton_iff, hrad]
    refine ⟨fun hu ↦ ?_, fun h ↦ h ▸ hecc_x⟩
    by_contra hux
    have hpos : 1 ≤ T.dist u x := Nat.pos_of_ne_zero fun h0 ↦
      hux ((hT.connected u x).dist_eq_zero_iff.mp h0)
    have hgt : r < T.dist u a₀ ∨ r < T.dist u b₀ := by
      rcases hT.connected.preconnected.mem_bridgeReachSet_or_swap x y₂ u with hu₂ | hu₂
      · right; have hadd := hbr₂.dist_eq_add_one_add_of_adj hxy₂ hu₂ hb₀_in; omega
      · left
        have hu₁ : u ∈ T.bridgeReachSet x y₁ :=
          (hT.connected.preconnected.mem_bridgeReachSet_swap_iff_notMem
            (Sym2.eq_swap ▸ hbr₁) u).mpr (Set.disjoint_right.mp hdisj₁₂ hu₂)
        have hadd := hbr₁.dist_eq_add_one_add_of_adj hxy₁ hu₁ ha₀_in
        rw [SimpleGraph.dist_comm (u := a₀) (v := y₁)] at hda₀; omega
    rcases hgt with hlt | hlt
    · have hle : T.edist u a₀ ≤ (r : ℕ∞) := hu ▸ T.edist_le_eccent
      rw [← (hT.connected u a₀).coe_dist_eq_edist] at hle
      have : T.dist u a₀ ≤ r := by exact_mod_cast hle
      omega
    · have hle : T.edist u b₀ ≤ (r : ℕ∞) := hu ▸ T.edist_le_eccent
      rw [← (hT.connected u b₀).coe_dist_eq_edist] at hle
      have : T.dist u b₀ ≤ r := by exact_mod_cast hle
      omega
  have hon_iff : ∀ z : W, T.Adj x z →
      (OnLongestPath T z ↔ ∃ w ∈ T.bridgeReachSet z x, T.dist z w = r - 1) := by
    intro z hxz
    have hbrz : T.IsBridge s(x, z) := isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hxz
    constructor
    · intro h_on
      rw [onLongestPath_iff] at h_on
      rcases h_on with ⟨a, b, q, hq, hqlen, hz_supp⟩
      have hdist_ab : T.dist a b = 2 * r :=
        (isTree_dist_eq_path_length hT hq).trans (hqlen.trans hdiam)
      have hab_or : a ∈ T.bridgeReachSet z x ∨ b ∈ T.bridgeReachSet z x := by
        by_contra! hnot
        have ha' : a ∈ T.bridgeReachSet x z :=
          (hT.connected.preconnected.mem_bridgeReachSet_swap_iff_notMem
            (Sym2.eq_swap ▸ hbrz) a).mpr hnot.1
        have hb' : b ∈ T.bridgeReachSet x z :=
          (hT.connected.preconnected.mem_bridgeReachSet_swap_iff_notMem
            (Sym2.eq_swap ▸ hbrz) b).mpr hnot.2
        exact hbrz.notMem_bridgeReachSet
          (hbrz.mem_bridgeReachSet_of_mem_support_of_isPath hq ha' hb' hz_supp)
      have hfrom : ∀ w u : W, w ∈ T.bridgeReachSet z x → T.dist w u = 2 * r →
          T.dist z w = r - 1 := by
        intro w u hw hwu
        have htri := hT.connected.dist_triangle (u := w) (v := x) (w := u)
        have hxu := hdist_le u
        have hxw := hdist_le w
        rw [SimpleGraph.dist_comm (u := w) (v := x)] at htri
        have hxw_eq : T.dist x w = r := by omega
        have hadd := hbrz.dist_eq_add_one_add_of_adj hxz (T.self_mem_bridgeReachSet x z) hw
        rw [SimpleGraph.dist_self] at hadd; omega
      rcases hab_or with ha | hb
      · exact ⟨a, ha, hfrom a b ha hdist_ab⟩
      · exact ⟨b, hb, hfrom b a hb (by rw [SimpleGraph.dist_comm]; exact hdist_ab)⟩
    · rintro ⟨w, hw, hzw⟩
      have hother : ∃ c : W, c ∈ T.bridgeReachSet x z ∧ T.dist c x = r := by
        by_cases hzy₁ : z = y₁
        · subst hzy₁
          refine ⟨b₀, bridgeReachSet_subset_of_adj_ne hT hxy₂ hxy₁ hy₁₂.symm hb₀_in, ?_⟩
          have hadd := hbr₂.dist_eq_add_one_add_of_adj hxy₂
            (T.self_mem_bridgeReachSet x y₂) hb₀_in
          rw [SimpleGraph.dist_self, SimpleGraph.dist_comm (u := x) (v := b₀)] at hadd; omega
        · refine ⟨a₀, bridgeReachSet_subset_of_adj_ne hT hxy₁ hxz (Ne.symm hzy₁) ha₀_in, ?_⟩
          have hadd := hbr₁.dist_eq_add_one_add_of_adj hxy₁
            (T.self_mem_bridgeReachSet x y₁) ha₀_in
          rw [SimpleGraph.dist_self] at hadd
          rw [SimpleGraph.dist_comm (u := a₀) (v := y₁)] at hda₀
          rw [SimpleGraph.dist_comm (u := a₀) (v := x)]; omega
      obtain ⟨c, hc, hcx⟩ := hother
      have hcw : T.dist c w = 2 * r := by
        have hadd := hbrz.dist_eq_add_one_add_of_adj hxz hc hw; omega
      let q := hT.uniquePath c w
      have hq : q.IsPath := hT.uniquePath_isPath c w
      have hqlen : q.length = T.diam :=
        (hT.uniquePath_length_eq_dist c w).trans (hcw.trans hdiam.symm)
      have hz_mem : z ∈ q.support := by
        by_contra hnot
        have he : s(x, z) ∉ q.edges := fun hmem ↦
          hnot (Walk.snd_mem_support_of_mem_edges q hmem)
        exact hbrz.notMem_bridgeReachSet (by
          have hw' := Walk.mem_bridgeReachSet_of_mem_support_of_notMem_edges hc he
            (Walk.end_mem_support q)
          exact (Set.disjoint_left.mp hbrz.disjoint_bridgeReachSet hw' hw).elim)
      exact onLongestPath_iff.mpr ⟨c, w, q, hq, hqlen, hz_mem⟩
  have hmid : ∀ (a b : W) (p : T.Walk a b), p.IsPath → p.length = 2 * r → p.getVert r = x := by
    intro a b p hp hplen
    let m := p.getVert r
    have hma : T.dist a m = r := (isTree_dist_getVert_endpoints hT hp (by omega)).1
    have hmb : T.dist m b = r := by
      have h := (isTree_dist_getVert_endpoints hT hp (k := r) (by omega)).2
      change T.dist m b = p.length - r at h
      omega
    have hlt_m : r < p.length := by omega
    let m₁ := p.getVert (r - 1)
    let m₂ := p.getVert (r + 1)
    have hm₁ : T.Adj m m₁ := by
      have h := p.adj_getVert_succ (i := r - 1) (by omega)
      have hs : r - 1 + 1 = r := by omega
      rw [hs] at h; exact h.symm
    have hm₂ : T.Adj m m₂ := p.adj_getVert_succ hlt_m
    have hm₁₂ : m₁ ≠ m₂ := by
      intro heq
      have h1 := (isTree_dist_getVert_endpoints hT hp (k := r - 1) (by omega)).1
      have h2 := (isTree_dist_getVert_endpoints hT hp (k := r + 1) (by omega)).1
      dsimp only [m₁, m₂] at heq
      rw [heq] at h1; omega
    have ha_in : a ∈ T.bridgeReachSet m₁ m := by
      have h := (isTree_bridgeReachSet_endpoints_of_path hT hp (k := r - 1) (by omega)).1
      have hs : r - 1 + 1 = r := by omega
      simpa only [m₁, m, hs] using h
    have hb_in : b ∈ T.bridgeReachSet m₂ m :=
      (isTree_bridgeReachSet_endpoints_of_path hT hp hlt_m).2
    have hda_m : T.dist a m₁ = r - 1 := (isTree_dist_getVert_endpoints hT hp (by omega)).1
    have hdb_m : T.dist m₂ b = r - 1 := by
      have h := (isTree_dist_getVert_endpoints hT hp (k := r + 1) (by omega)).2
      change T.dist m₂ b = p.length - (r + 1) at h
      omega
    have hbrm₁ : T.IsBridge s(m, m₁) := isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hm₁
    have hbrm₂ : T.IsBridge s(m, m₂) := isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hm₂
    have hdisj_m : Disjoint (T.bridgeReachSet m₁ m) (T.bridgeReachSet m₂ m) :=
      disjoint_bridgeReachSet_of_adj_ne hT hm₁ hm₂ hm₁₂
    have hecc_m : T.eccent m ≤ (r : ℕ∞) := by
      rw [eccent_le_iff]; intro z
      rw [← (hT.connected m z).coe_dist_eq_edist]
      suffices T.dist m z ≤ r by exact_mod_cast this
      rcases hT.connected.preconnected.mem_bridgeReachSet_or_swap m m₂ z with hz | hz
      · have hadd := hbrm₂.dist_eq_add_one_add_of_adj hm₂ hz hb_in
        have hle : T.dist z b ≤ 2 * r := hdiam ▸ T.dist_le_diam hed
        rw [SimpleGraph.dist_comm (u := m) (v := z)]; omega
      · have hz' : z ∈ T.bridgeReachSet m m₁ :=
          (hT.connected.preconnected.mem_bridgeReachSet_swap_iff_notMem
            (Sym2.eq_swap ▸ hbrm₁) z).mpr (Set.disjoint_right.mp hdisj_m hz)
        have hadd := hbrm₁.dist_eq_add_one_add_of_adj hm₁ hz' ha_in
        have hle : T.dist z a ≤ 2 * r := hdiam ▸ T.dist_le_diam hed
        rw [SimpleGraph.dist_comm (u := a) (v := m₁)] at hda_m
        rw [SimpleGraph.dist_comm (u := m) (v := z)]; omega
    have hm_cent : m ∈ T.center := by
      rw [mem_center_iff]
      exact le_antisymm (hecc_m.trans (by rw [hrad])) T.radius_le_eccent
    rw [hcenter, Set.mem_singleton_iff] at hm_cent
    exact hm_cent
  have htwo : 2 ≤ {z : W | T.Adj x z ∧ OnLongestPath T z}.ncard := by
    have hsub : ({y₁, y₂} : Set W) ⊆ {z : W | T.Adj x z ∧ OnLongestPath T z} := by
      rintro z (rfl | rfl)
      · exact ⟨hxy₁, (hon_iff y₁ hxy₁).mpr
          ⟨a₀, ha₀_in, by rw [SimpleGraph.dist_comm]; exact hda₀⟩⟩
      · exact ⟨hxy₂, (hon_iff y₂ hxy₂).mpr ⟨b₀, hb₀_in, hdb₀⟩⟩
    rw [← Set.ncard_pair hy₁₂]
    exact Set.ncard_le_ncard hsub
  exact ⟨x, hcenter, hdist_le, hon_iff, hmid, htwo⟩

end Helpers

/-! ### 2. Odd-Diameter Construction (`T.diam = 2 * r + 1`) -/

section OddDiameter

/-- Distinguishing graph for odd-diameter trees: a `t`-clique on `Fin t` with a disjoint copy of
`lambdaGadget d Γ r` rooted at each vertex of the clique. -/
private noncomputable def oddGraph (t : ℕ) {U : Type*} [Fintype U] (d : ℕ)
    (Γ : SimpleGraph U) (r : ℕ) :
    SimpleGraph (Fin t × kAryTreeV (d * Fintype.card U) r) where
  Adj p q :=
    (p.1 ≠ q.1 ∧ p.2 = lambdaRoot d Γ r ∧ q.2 = lambdaRoot d Γ r) ∨
    (p.1 = q.1 ∧ (lambdaGadget d Γ r).Adj p.2 q.2)
  symm := ⟨fun {p q} h ↦ by
    rcases h with ⟨hne, h1, h2⟩ | ⟨heq, hadj⟩
    · exact Or.inl ⟨hne.symm, h2, h1⟩
    · exact Or.inr ⟨heq.symm, hadj.symm⟩⟩
  loopless := ⟨fun p h ↦ by
    rcases h with ⟨hne, -, -⟩ | ⟨-, hadj⟩
    · exact hne rfl
    · exact (lambdaGadget d Γ r).loopless.irrefl p.2 hadj⟩

private noncomputable def oddBranchEmb (t : ℕ) {U : Type*} [Fintype U] (d : ℕ)
    (Γ : SimpleGraph U) (r : ℕ) (u : Fin t) :
    lambdaGadget d Γ r ↪g oddGraph t d Γ r where
  toFun v := (u, v)
  inj' _ _ h := (Prod.mk.inj h).2
  map_rel_iff' := by
    intro v₁ v₂
    change ((u ≠ u ∧ _) ∨ (u = u ∧ (lambdaGadget d Γ r).Adj v₁ v₂)) ↔ _
    simp

private lemma oddGraph_isEdgeRamsey₂ {W U : Type*} [Fintype W] [Fintype U]
    {T : SimpleGraph W} {Γ : SimpleGraph U} {t d r : ℕ}
    (hT : T.IsTree) [DecidableRel T.Adj]
    (hdeg : ∀ w : W, T.degree w ≤ d)
    {x y : W} (hxy : T.Adj x y)
    (hx_dist : ∀ z ∈ T.bridgeReachSet x y, T.dist x z ≤ r)
    (hy_dist : ∀ z ∈ T.bridgeReachSet y x, T.dist y z ≤ r)
    (hΓ : Γ.IsEdgeRamsey₂ T (⊤ : SimpleGraph (Fin (t - 1)))) :
    (oddGraph t d Γ r).IsEdgeRamsey₂ T (⊤ : SimpleGraph (Fin t)) := by
  classical
  rw [isEdgeRamsey₂_iff]
  intro C
  by_contra hnot
  obtain ⟨hNoT, hNoK⟩ := not_or.mp hnot
  have htree : ∀ u : Fin t,
      ∃ f : (kAryTree d r).Copy ((C.pullback (oddBranchEmb t d Γ r u).toHom).labelGraph 0),
        f (kAryTreeRoot d r) = lambdaRoot d Γ r := fun u ↦
    obs_lambdaRamsey hΓ r (C.pullback (oddBranchEmb t d Γ r u).toHom)
      (fun h ↦ hNoT (h.trans
        ((oddBranchEmb t d Γ r u).toCopy.isContained_labelGraph_pullback C 0)))
      (fun h ↦ hNoK (h.trans
        ((oddBranchEmb t d Γ r u).toCopy.isContained_labelGraph_pullback C 1)))
  choose f_u hf_u_root using htree
  have hred_edge : ∃ u v : Fin t, u ≠ v ∧
      (C.labelGraph 0).Adj (u, lambdaRoot d Γ r) (v, lambdaRoot d Γ r) := by
    by_contra! hall
    refine hNoK ⟨⟨⟨fun u ↦ (u, lambdaRoot d Γ r), ?_⟩, fun _ _ h ↦ (Prod.mk.inj h).1⟩⟩
    intro u v huv
    have hadj : (oddGraph t d Γ r).Adj (u, lambdaRoot d Γ r) (v, lambdaRoot d Γ r) :=
      Or.inl ⟨huv, rfl, rfl⟩
    have hne0 : C.get (u, lambdaRoot d Γ r) (v, lambdaRoot d Γ r) hadj ≠ 0 := fun h0 ↦
      hall u v huv (labelGraph_adj_iff_get.mpr ⟨hadj, h0⟩)
    refine labelGraph_adj_iff_get.mpr ⟨hadj, Fin.ext ?_⟩
    have hlt := (C.get (u, lambdaRoot d Γ r) (v, lambdaRoot d Γ r) hadj).isLt
    have hne0' : (C.get (u, lambdaRoot d Γ r) (v, lambdaRoot d Γ r) hadj).val ≠ 0 :=
      fun h ↦ hne0 (Fin.ext h)
    omega
  obtain ⟨u, v, huv, hred_uv⟩ := hred_edge
  obtain ⟨gx, hgx_root⟩ := tree_branch_isContained_kAryTree hT hxy.symm
    (k := d) (i := r) (fun z _ ↦ (hdeg z).trans (Nat.le_succ d)) hx_dist
  obtain ⟨gy, hgy_root⟩ := tree_branch_isContained_kAryTree hT hxy
    (k := d) (i := r) (fun z _ ↦ (hdeg z).trans (Nat.le_succ d)) hy_dist
  have hbr : T.IsBridge s(x, y) := isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hxy
  let φ : W → Fin t × kAryTreeV (d * Fintype.card U) r := fun w ↦
    if hw : w ∈ T.bridgeReachSet x y then
      (u, f_u u (gx ⟨w, hw⟩))
    else
      (v, f_u v (gy ⟨w,
        (hT.connected.preconnected.mem_bridgeReachSet_swap_iff_notMem hbr w).mpr hw⟩))
  have hφ_inj : Function.Injective φ := fun w₁ w₂ heq ↦ by
    by_cases h₁ : w₁ ∈ T.bridgeReachSet x y <;> by_cases h₂ : w₂ ∈ T.bridgeReachSet x y
    · simp only [φ, h₁, h₂, ↓reduceDIte] at heq
      exact congrArg Subtype.val (gx.injective ((f_u u).injective (Prod.mk.inj heq).2))
    · simp only [φ, h₁, h₂, ↓reduceDIte] at heq
      exact (huv (Prod.mk.inj heq).1).elim
    · simp only [φ, h₁, h₂, ↓reduceDIte] at heq
      exact (huv (Prod.mk.inj heq).1.symm).elim
    · simp only [φ, h₁, h₂, ↓reduceDIte] at heq
      exact congrArg Subtype.val (gy.injective ((f_u v).injective (Prod.mk.inj heq).2))
  refine hNoT ⟨⟨⟨φ, fun {w₁ w₂} hw₁₂ ↦ ?_⟩, hφ_inj⟩⟩
  by_cases h₁ : w₁ ∈ T.bridgeReachSet x y <;> by_cases h₂ : w₂ ∈ T.bridgeReachSet x y
  · simp only [φ, h₁, h₂, ↓reduceDIte]
    have hadj := (f_u u).toHom.map_adj
      (gx.toHom.map_adj (v := ⟨w₁, h₁⟩) (w := ⟨w₂, h₂⟩) hw₁₂)
    obtain ⟨hsub, hcol⟩ := labelGraph_adj_iff_get.mp hadj
    exact labelGraph_adj_iff_get.mpr ⟨(oddBranchEmb t d Γ r u).toHom.map_adj hsub, hcol⟩
  · simp only [φ, h₁, h₂, ↓reduceDIte]
    obtain ⟨rfl, rfl⟩ := T.eq_of_mem_bridgeReachSet_of_notMem_of_adj h₁ h₂ hw₁₂
    rw [show (⟨w₁, h₁⟩ : T.bridgeReachSet w₁ w₂) = ⟨w₁, T.self_mem_bridgeReachSet w₁ w₂⟩ from rfl,
      hgx_root, hf_u_root u]
    rw [show (⟨w₂, _⟩ : T.bridgeReachSet w₂ w₁) = ⟨w₂, T.self_mem_bridgeReachSet w₂ w₁⟩ from rfl,
      hgy_root, hf_u_root v]
    exact hred_uv
  · simp only [φ, h₁, h₂, ↓reduceDIte]
    obtain ⟨rfl, rfl⟩ := T.eq_of_mem_bridgeReachSet_of_notMem_of_adj h₂ h₁ hw₁₂.symm
    rw [show (⟨w₂, h₂⟩ : T.bridgeReachSet w₂ w₁) = ⟨w₂, T.self_mem_bridgeReachSet w₂ w₁⟩ from rfl,
      hgx_root, hf_u_root u]
    rw [show (⟨w₁, _⟩ : T.bridgeReachSet w₁ w₂) = ⟨w₁, T.self_mem_bridgeReachSet w₁ w₂⟩ from rfl,
      hgy_root, hf_u_root v]
    exact hred_uv.symm
  · simp only [φ, h₁, h₂, ↓reduceDIte]
    have h₁' := (hT.connected.preconnected.mem_bridgeReachSet_swap_iff_notMem hbr w₁).mpr h₁
    have h₂' := (hT.connected.preconnected.mem_bridgeReachSet_swap_iff_notMem hbr w₂).mpr h₂
    have hadj := (f_u v).toHom.map_adj
      (gy.toHom.map_adj (v := ⟨w₁, h₁'⟩) (w := ⟨w₂, h₂'⟩) hw₁₂)
    obtain ⟨hsub, hcol⟩ := labelGraph_adj_iff_get.mp hadj
    exact labelGraph_adj_iff_get.mpr ⟨(oddBranchEmb t d Γ r v).toHom.map_adj hsub, hcol⟩

private noncomputable def oddPhi (t : ℕ) {U : Type*} [Fintype U] (d : ℕ)
    (Γ : SimpleGraph U) (r : ℕ) : (oddGraph t d Γ r).EdgeLabeling (Fin 2) := by
  classical
  exact EdgeLabeling.mk
    (fun p q _ ↦ if p.1 = q.1 ∧ (kAryTree (d * Fintype.card U) r).Adj p.2 q.2 then 0 else 1)
    (fun p q _ ↦ by simp only [eq_comm, adj_comm])

private lemma oddPhi_get {t : ℕ} {U : Type*} [Fintype U] {d r : ℕ} {Γ : SimpleGraph U}
    {p q : Fin t × kAryTreeV (d * Fintype.card U) r} (hpq : (oddGraph t d Γ r).Adj p q) :
    (oddPhi t d Γ r).get p q hpq =
      if p.1 = q.1 ∧ (kAryTree (d * Fintype.card U) r).Adj p.2 q.2 then 0 else 1 := by
  dsimp only [oddPhi]; exact EdgeLabeling.get_mk _ _ _ _ _

private lemma oddPhi_red_adj_iff {t : ℕ} {U : Type*} [Fintype U] {d r : ℕ} {Γ : SimpleGraph U}
    {p q : Fin t × kAryTreeV (d * Fintype.card U) r} :
    ((oddPhi t d Γ r).labelGraph 0).Adj p q ↔
      p.1 = q.1 ∧ (kAryTree (d * Fintype.card U) r).Adj p.2 q.2 := by
  rw [labelGraph_adj_iff_get]
  constructor
  · rintro ⟨hpq, h0⟩
    rw [oddPhi_get] at h0
    split_ifs at h0 with h
    · exact h
    · exact absurd h0 one_ne_zero
  · rintro ⟨heq, hadj⟩
    have hpq : (oddGraph t d Γ r).Adj p q := Or.inr ⟨heq, kAryTree_le_lambdaGadget d Γ r hadj⟩
    refine ⟨hpq, ?_⟩
    rw [oddPhi_get hpq]; simp [heq, hadj]

private lemma oddPhi_blue_adj_iff {t : ℕ} {U : Type*} [Fintype U] {d r : ℕ} {Γ : SimpleGraph U}
    {p q : Fin t × kAryTreeV (d * Fintype.card U) r} :
    ((oddPhi t d Γ r).labelGraph 1).Adj p q ↔
      (p.1 ≠ q.1 ∧ p.2 = lambdaRoot d Γ r ∧ q.2 = lambdaRoot d Γ r) ∨
      (p.1 = q.1 ∧ ((lambdaPhi d Γ r).labelGraph 1).Adj p.2 q.2) := by
  rw [labelGraph_adj_iff_get]
  constructor
  · rintro ⟨hpq, h1⟩
    rw [oddPhi_get] at h1
    split_ifs at h1 with h
    · exact absurd h1 zero_ne_one
    · rcases hpq with hbase | ⟨heq, hlam⟩
      · exact Or.inl hbase
      · refine Or.inr ⟨heq, lambdaPhi_labelGraph_one_adj_iff.mpr ⟨hlam, fun hk ↦ h ⟨heq, hk⟩⟩⟩
  · rintro (⟨hne, h1, h2⟩ | ⟨heq, hblue⟩)
    · have hpq : (oddGraph t d Γ r).Adj p q := Or.inl ⟨hne, h1, h2⟩
      refine ⟨hpq, ?_⟩
      rw [oddPhi_get hpq]; simp [hne]
    · obtain ⟨hlam, hnotk⟩ := lambdaPhi_labelGraph_one_adj_iff.mp hblue
      have hpq : (oddGraph t d Γ r).Adj p q := Or.inr ⟨heq, hlam⟩
      refine ⟨hpq, ?_⟩
      rw [oddPhi_get hpq]; simp [hnotk]

private lemma oddGraph_not_isEdgeRamsey₂ {W U : Type*} [Fintype U]
    {T : SimpleGraph W} {Γ : SimpleGraph U} {t d r : ℕ}
    (ht : 2 ≤ t) (hT : T.IsTree) (hdiam : T.diam = 2 * r + 1) (hΓ : Γ.CliqueFree t) :
    ¬ (oddGraph t d Γ r).IsEdgeRamsey₂ T (cliqueAttachedCliques t 1 2) := by
  classical
  rw [isEdgeRamsey₂_iff, not_forall]
  refine ⟨oddPhi t d Γ r, not_or.mpr ⟨fun ⟨f⟩ ↦ ?_, ?_⟩⟩
  · obtain ⟨w₀⟩ := hT.connected.nonempty
    let u₀ := (f w₀).1
    have hsame : ∀ w : W, (f w).1 = u₀ := fun w ↦ by
      obtain ⟨p⟩ := hT.connected w₀ w
      have hwalk : ∀ {a b : W} (q : T.Walk a b), (f a).1 = (f b).1 := by
        intro a b q
        induction q with
        | nil => rfl
        | @cons a b c hab _ ih =>
          exact ((oddPhi_red_adj_iff.mp (f.toHom.map_adj hab)).1).trans ih
      exact (hwalk p).symm
    have hT_kAry : T ⊑ kAryTree (d * Fintype.card U) r :=
      ⟨⟨⟨fun w ↦ (f w).2, fun {a b} hab ↦ (oddPhi_red_adj_iff.mp (f.toHom.map_adj hab)).2⟩,
        fun a b heq ↦ f.injective (Prod.ext ((hsame a).trans (hsame b).symm) heq)⟩⟩
    have hle := IsTree.diam_le_of_isContained_isTree hT (isTree_kAryTree _ r) hT_kAry
    have hkd := diam_kAryTree_le (d * Fintype.card U) r
    omega
  · let base : Finset (Fin t × kAryTreeV (d * Fintype.card U) r) :=
      Finset.univ.image (fun u : Fin t ↦ (u, lambdaRoot d Γ r))
    refine not_isContained_kt_k2_of_only_base (t := t) (ht := by omega) (base := base) ?_ ?_
    · intro K hK
      obtain ⟨z₀, hz₀⟩ := Finset.card_pos.mp (by rw [hK.card_eq]; omega)
      by_cases hroot : z₀.2 = lambdaRoot d Γ r
      · have hsub : K ⊆ base := fun z hz ↦ by
          rcases eq_or_ne z z₀ with rfl | hne
          · exact Finset.mem_image.mpr ⟨z.1, Finset.mem_univ _, Prod.ext rfl hroot.symm⟩
          · rcases oddPhi_blue_adj_iff.mp (hK.isClique hz hz₀ hne) with ⟨_, hz2, _⟩ | ⟨_, hblue⟩
            · exact Finset.mem_image.mpr ⟨z.1, Finset.mem_univ _, Prod.ext rfl hz2.symm⟩
            · rw [hroot] at hblue
              exact (lambdaPhi_labelGraph_one_not_adj_root d Γ r z.2 hblue.symm).elim
        refine Finset.eq_of_subset_of_card_le hsub ?_
        rw [hK.card_eq, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1),
          Finset.card_univ, Fintype.card_fin]
      · have hsame_u : ∀ z ∈ K, z.1 = z₀.1 := fun z hz ↦ by
          rcases eq_or_ne z z₀ with rfl | hne
          · rfl
          · rcases oddPhi_blue_adj_iff.mp (hK.isClique hz hz₀ hne) with ⟨_, _, hz0r⟩ | ⟨heq, _⟩
            · exact (hroot hz0r).elim
            · exact heq
        let K' : Finset (kAryTreeV (d * Fintype.card U) r) := K.image Prod.snd
        have hinj : Set.InjOn Prod.snd (K : Set _) := fun a ha b hb h2 ↦
          Prod.ext ((hsame_u a ha).trans (hsame_u b hb).symm) h2
        have hK'_cl : ((lambdaPhi d Γ r).labelGraph 1).IsNClique t K' := by
          refine ⟨fun x hx y hy hxy ↦ ?_, by rw [Finset.card_image_of_injOn hinj, hK.card_eq]⟩
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
          obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
          have hab : a ≠ b := fun h ↦ hxy (by rw [h])
          rcases oddPhi_blue_adj_iff.mp (hK.isClique ha hb hab) with ⟨hne, _, _⟩ | ⟨_, hblue⟩
          · exact (hne ((hsame_u a ha).trans (hsame_u b hb).symm)).elim
          · exact hblue
        exact (lambdaPhi_labelGraph_one_cliqueFree d Γ ht hΓ r K' hK'_cl).elim
    · intro p hp q hq hpq
      obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hp
      rcases oddPhi_blue_adj_iff.mp hpq with ⟨_, _, hqr⟩ | ⟨_, hblue⟩
      · exact hq (Finset.mem_image.mpr ⟨q.1, Finset.mem_univ _, Prod.ext rfl hqr.symm⟩)
      · exact lambdaPhi_labelGraph_one_not_adj_root d Γ r q.2 hblue

/-- Distinguishing graph for any finite tree `T` of odd diameter `2 * r + 1` and `t ≥ 3`. -/
lemma exists_distinguishing_of_odd_diam {W : Type*} [Finite W] {T : SimpleGraph W}
    (hT : T.IsTree) {t r : ℕ} (ht : 3 ≤ t) (hdiam : T.diam = 2 * r + 1) :
    ∃ (V : Type) (_ : Finite V) (F : SimpleGraph V),
      F.IsEdgeRamsey₂ T (⊤ : SimpleGraph (Fin t)) ∧
      ¬ F.IsEdgeRamsey₂ T (cliqueAttachedCliques t 1 2) := by
  classical
  have := Fintype.ofFinite W
  let d := Finset.univ.sup (fun w : W ↦ T.degree w)
  have hdeg : ∀ w : W, T.degree w ≤ d := fun w ↦
    Finset.le_sup (f := fun w : W ↦ T.degree w) (Finset.mem_univ w)
  obtain ⟨x, y, hxy, hx_dist, hy_dist⟩ := exists_central_edge_of_odd_diam hT hdiam
  have hT_free : T.CliqueFree t :=
    (cliqueFree_three_of_isAcyclic hT.isAcyclic).mono ht
  have hKt1_free : (⊤ : SimpleGraph (Fin (t - 1))).CliqueFree t :=
    cliqueFree_of_card_lt (by simp; omega)
  obtain ⟨U, _, Γ, hΓ_free, hΓ_ram⟩ := nr_cliqueFree hT_free hKt1_free
  exact ⟨Fin t × kAryTreeV (d * Fintype.card U) r, inferInstance, oddGraph t d Γ r,
    oddGraph_isEdgeRamsey₂ hT hdeg hxy hx_dist hy_dist hΓ_ram,
    oddGraph_not_isEdgeRamsey₂ (by omega) hT hdiam hΓ_free⟩

end OddDiameter

end Papers.arxiv_2206_03898
