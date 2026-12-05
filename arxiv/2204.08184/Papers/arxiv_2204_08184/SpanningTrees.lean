module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harigovind V R, Pramod P Nair, "On The
   Diameter of Pancake Graphs", arXiv:2204.08184, https://arxiv.org/abs/2204.08184. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
public import Papers.arxiv_2204_08184.Basic

import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases

/-!
# Path-Covering Spanning Trees, Propositions 1--4, and Rigid Counterexample (Erratum 1)

Formalizes the Observations section of Harigovind V R and Pramod P Nair, *On The Diameter of
Pancake Graphs* (`arXiv:2204.08184v1`), covering path-covering collections of spanning trees,
Propositions 1--4, the sharp all-spanning-trees replacement together with positive cycle / `P_3`
witnesses, and the rigid `6`-vertex counterexample to Proposition 1 (and Proposition 2 on that
orbit):

1. **Path-covering spanning tree API**: `IsSpanningTree`, `WalkInSubgraph`,
   `IsPathCoveringOn`, `IsPathCovering`, and automorphism orbits `autOrbit`.
2. **Proposition 1 (valid tree part, sharp repair, and positive witnesses)**: proves that every
   automorphism image of a Hamiltonian path subgraph is a spanning tree
   (`isSpanningTree_autOrbit_hamiltonianPath`), establishes that the collection of all spanning
   trees is path covering (`isPathCovering_allSpanningTrees`), and constructs positive Hamiltonian
   path orbits on `cycleGraph (m + 3)` and `pancakeGraph 3`.
3. **Rigid 6-vertex counterexample (`Erratum 1`)**: exhibits the rigid `6`-vertex Hamiltonian graph
   `rigHamSix` (`Aut = {id}`), refuting both Proposition 1 (`not_isPathCovering_autOrbit_rigHamSix`)
   and Proposition 2 evaluated on that orbit (`not_min_dist_autOrbit_rigHamSix`).
4. **Propositions 2--4**: exact tree-minimization distance identity
   (`exists_dist_eq_of_isPathCoveringOn`, `iInf_dist_eq_dist_of_isPathCoveringOn`,
   `iInf_dist_eq_dist_of_isPathCovering`), identity-rooted diameter realization
   (`exists_dist_one_eq_diam_pancakeGraph`), and diameter monotonicity
   (`diam_pancakeGraph_pred_le`, `diam_pancakeGraph_mono`).

## Main declarations

* `Papers.arxiv_2204_08184.IsSpanningTree`, `Papers.arxiv_2204_08184.WalkInSubgraph`,
  `Papers.arxiv_2204_08184.IsPathCoveringOn`, `Papers.arxiv_2204_08184.IsPathCovering`,
  `Papers.arxiv_2204_08184.autOrbit`.
* `Papers.arxiv_2204_08184.isSpanningTree_autOrbit_hamiltonianPath`,
  `Papers.arxiv_2204_08184.eq_toSubgraph_of_walkInSubgraph_isHamiltonian`,
  `Papers.arxiv_2204_08184.isPathCovering_allSpanningTrees`,
  `Papers.arxiv_2204_08184.isPathCovering_autOrbit_cycleGraph`,
  `Papers.arxiv_2204_08184.exists_hamiltonian_pathCovering_pancakeGraph_three`.
* `Papers.arxiv_2204_08184.rigHamSix`,
  `Papers.arxiv_2204_08184.isHamiltonian_rigHamSix`,
  `Papers.arxiv_2204_08184.subsingleton_rigHamSix_iso`,
  `Papers.arxiv_2204_08184.not_isPathCovering_autOrbit_rigHamSix`,
  `Papers.arxiv_2204_08184.forall_not_isPathCovering_autOrbit_rigHamSix`,
  `Papers.arxiv_2204_08184.not_min_dist_autOrbit_rigHamSix`,
  `Papers.arxiv_2204_08184.forall_not_min_dist_autOrbit_rigHamSix`,
  `Papers.arxiv_2204_08184.not_proposition1_general`.
* `Papers.arxiv_2204_08184.exists_dist_eq_of_isPathCoveringOn`,
  `Papers.arxiv_2204_08184.iInf_dist_eq_dist_of_isPathCoveringOn`,
  `Papers.arxiv_2204_08184.iInf_dist_eq_dist_of_isPathCovering`,
  `Papers.arxiv_2204_08184.exists_dist_one_eq_diam_pancakeGraph`,
  `Papers.arxiv_2204_08184.diam_pancakeGraph_pred_le`,
  `Papers.arxiv_2204_08184.diam_pancakeGraph_mono`.

## Source correspondence

Corresponds to `Harigovind.tex` (`arXiv:2204.08184v1`):
* Observations (lines 65--67): `IsSpanningTree`, `WalkInSubgraph`, `IsPathCoveringOn`,
  `IsPathCovering`, `autOrbit`.
* Proposition 1 (lines 68--86): `isSpanningTree_autOrbit_hamiltonianPath` (valid tree claim),
  `isHamiltonian_rigHamSix`, `not_isPathCovering_autOrbit_rigHamSix`,
  `forall_not_isPathCovering_autOrbit_rigHamSix`, and `not_proposition1_general` (rigid Erratum 1
  counterexample), `isPathCovering_allSpanningTrees` (sharp collection).
* Proposition 2 (lines 88--100): `exists_dist_eq_of_isPathCoveringOn`,
  `iInf_dist_eq_dist_of_isPathCoveringOn`, `iInf_dist_eq_dist_of_isPathCovering`.
* Proposition 3 (lines 102--112): `exists_dist_one_eq_diam_pancakeGraph`.
* Proposition 4 (lines 114--119): `diam_pancakeGraph_pred_le`, `diam_pancakeGraph_mono`.

## Formalization Notes

* **Erratum 1 (Proposition 1, `Harigovind.tex` lines 68--86)**: the automorphism-group orbit of a
  Hamiltonian path in a Hamiltonian graph `G` always consists of spanning trees, but need not be
  path covering. On the rigid `6`-vertex Hamiltonian graph `rigHamSix` (`isHamiltonian_rigHamSix`,
  `Aut = {id}`), no Hamiltonian path has a path-covering automorphism orbit
  (`forall_not_isPathCovering_autOrbit_rigHamSix`, yielding the universal refutation
  `not_proposition1_general`, alongside the explicit path witness
  `not_isPathCovering_autOrbit_rigHamSix`), and evaluating Proposition 2 on the orbit of any
  Hamiltonian path fails to recover graph distance (`forall_not_min_dist_autOrbit_rigHamSix`,
  alongside `not_min_dist_autOrbit_rigHamSix`; for the `P_4` refutation across all Hamiltonian
  paths, see `Papers.arxiv_2204_08184.FourObstruction`).
-/

@[expose] public section

namespace Papers.arxiv_2204_08184

open SimpleGraph Equiv.Perm

/-! ### 1. Spanning Trees, Path-Covering Collections, and Automorphism Orbits -/

section PathCoveringDefs

variable {V : Type*} {G : SimpleGraph V}

/-- A subgraph `T` of `G` is a *spanning tree* if it spans all vertices of `G` and its coerced
graph `T.coe` is a tree. -/
def IsSpanningTree (T : G.Subgraph) : Prop :=
  T.IsSpanning ∧ T.coe.IsTree

/-- Definitional expansion of `IsSpanningTree`. -/
theorem isSpanningTree_def (T : G.Subgraph) :
    IsSpanningTree T = (T.IsSpanning ∧ T.coe.IsTree) := rfl

@[simp, grind =]
theorem isSpanningTree_iff {T : G.Subgraph} :
    IsSpanningTree T ↔ T.IsSpanning ∧ T.coe.IsTree := Iff.rfl

/-- A spanning tree has `T.spanningCoe.IsTree`. -/
theorem IsSpanningTree.spanningCoe_isTree {T : G.Subgraph} (hT : IsSpanningTree T) :
    T.spanningCoe.IsTree :=
  (T.spanningCoeEquivCoeOfSpanning hT.1).isTree_iff.mpr hT.2

/-- A walk `p` in `G` is *contained in* a subgraph `T` when all its vertices and edges belong to
`T` (equivalently, `p.toSubgraph ≤ T`). -/
def WalkInSubgraph (T : G.Subgraph) {u v : V} (p : G.Walk u v) : Prop :=
  (∀ w ∈ p.support, w ∈ T.verts) ∧ ∀ e ∈ p.edges, e ∈ T.edgeSet

/-- Definitional expansion of `WalkInSubgraph`. -/
theorem walkInSubgraph_def (T : G.Subgraph) {u v : V} (p : G.Walk u v) :
    WalkInSubgraph T p = ((∀ w ∈ p.support, w ∈ T.verts) ∧ ∀ e ∈ p.edges, e ∈ T.edgeSet) := rfl

@[simp, grind =]
theorem walkInSubgraph_iff {T : G.Subgraph} {u v : V} {p : G.Walk u v} :
    WalkInSubgraph T p ↔ (∀ w ∈ p.support, w ∈ T.verts) ∧ ∀ e ∈ p.edges, e ∈ T.edgeSet := Iff.rfl

/-- `WalkInSubgraph T p` holds if and only if `p.toSubgraph ≤ T`. -/
theorem walkInSubgraph_iff_toSubgraph_le {T : G.Subgraph} {u v : V} {p : G.Walk u v} :
    WalkInSubgraph T p ↔ p.toSubgraph ≤ T := by
  constructor
  · rintro ⟨hv, he⟩
    refine ⟨fun w hw ↦ hv w (p.mem_verts_toSubgraph.mp hw), fun x y hxy ↦ ?_⟩
    exact he _ (p.adj_toSubgraph_iff_mem_edges.mp hxy)
  · intro hle
    refine ⟨fun w hw ↦ hle.1 (p.mem_verts_toSubgraph.mpr hw), fun e he ↦ ?_⟩
    exact Subgraph.edgeSet_mono hle (p.mem_edges_toSubgraph.mpr he)

/-- A collection `𝒮` of subgraphs of `G` is *path covering on `M`* if every member is a spanning
tree of `G` and every simple path in `G` between vertices of `M` is contained in some tree of
`𝒮`. -/
def IsPathCoveringOn (G : SimpleGraph V) (M : Set V) (𝒮 : Set G.Subgraph) : Prop :=
  (∀ T ∈ 𝒮, IsSpanningTree T) ∧
    ∀ ⦃u v : V⦄, u ∈ M → v ∈ M → ∀ p : G.Walk u v, p.IsPath → ∃ T ∈ 𝒮, WalkInSubgraph T p

/-- Definitional expansion of `IsPathCoveringOn`. -/
theorem isPathCoveringOn_def (G : SimpleGraph V) (M : Set V) (𝒮 : Set G.Subgraph) :
    IsPathCoveringOn G M 𝒮 =
      ((∀ T ∈ 𝒮, IsSpanningTree T) ∧
        ∀ ⦃u v : V⦄, u ∈ M → v ∈ M → ∀ p : G.Walk u v, p.IsPath →
          ∃ T ∈ 𝒮, WalkInSubgraph T p) := rfl

@[simp, grind =]
theorem isPathCoveringOn_iff {G : SimpleGraph V} {M : Set V} {𝒮 : Set G.Subgraph} :
    IsPathCoveringOn G M 𝒮 ↔
      (∀ T ∈ 𝒮, IsSpanningTree T) ∧
        ∀ ⦃u v : V⦄, u ∈ M → v ∈ M → ∀ p : G.Walk u v, p.IsPath →
          ∃ T ∈ 𝒮, WalkInSubgraph T p := Iff.rfl

/-- A collection `𝒮` of subgraphs of `G` is *path covering* (on all of `V`) if every member is a
spanning tree of `G` and every simple path in `G` is contained in some tree of `𝒮`. -/
def IsPathCovering (G : SimpleGraph V) (𝒮 : Set G.Subgraph) : Prop :=
  IsPathCoveringOn G Set.univ 𝒮

/-- Definitional expansion of `IsPathCovering`. -/
theorem isPathCovering_def (G : SimpleGraph V) (𝒮 : Set G.Subgraph) :
    IsPathCovering G 𝒮 = IsPathCoveringOn G Set.univ 𝒮 := rfl

@[simp, grind =]
theorem isPathCovering_iff {G : SimpleGraph V} {𝒮 : Set G.Subgraph} :
    IsPathCovering G 𝒮 ↔
      (∀ T ∈ 𝒮, IsSpanningTree T) ∧
        ∀ ⦃u v : V⦄ (p : G.Walk u v), p.IsPath → ∃ T ∈ 𝒮, WalkInSubgraph T p := by
  simp [IsPathCovering]

/-- Orbit of a subgraph `H` of `G` under the graph automorphism group `G ≃g G`. -/
def autOrbit (G : SimpleGraph V) (H : G.Subgraph) : Set G.Subgraph :=
  {T : G.Subgraph | ∃ φ : G ≃g G, H.map φ.toHom = T}

/-- Definitional expansion of `autOrbit`. -/
theorem autOrbit_def (G : SimpleGraph V) (H : G.Subgraph) :
    autOrbit G H = {T : G.Subgraph | ∃ φ : G ≃g G, H.map φ.toHom = T} := rfl

@[simp, grind =]
theorem mem_autOrbit_iff {G : SimpleGraph V} {H T : G.Subgraph} :
    T ∈ autOrbit G H ↔ ∃ φ : G ≃g G, H.map φ.toHom = T := Iff.rfl

private def subgraphCoeMapIso {T : G.Subgraph} (φ : G ≃g G) :
    T.coe ≃g (T.map φ.toHom).coe where
  toFun v := ⟨φ v.1, Set.mem_image_of_mem φ.toHom v.2⟩
  invFun w := ⟨φ.symm w.1, by
    rcases w.2 with ⟨v, hv, hvw⟩
    rw [← hvw]
    simpa using hv⟩
  left_inv v := Subtype.ext (φ.symm_apply_apply v.1)
  right_inv w := Subtype.ext (φ.apply_symm_apply w.1)
  map_rel_iff' {u v} := by
    simp only [Subgraph.coe_adj, Subgraph.map_adj, Relation.Map]
    constructor
    · rintro ⟨a, b, hab, ha, hb⟩
      exact φ.injective ha ▸ φ.injective hb ▸ hab
    · intro huv
      exact ⟨u.1, v.1, huv, rfl, rfl⟩

/-- Automorphisms preserve `IsSpanningTree`. -/
theorem isSpanningTree_map_iso {T : G.Subgraph} (hT : IsSpanningTree T) (φ : G ≃g G) :
    IsSpanningTree (T.map φ.toHom) := by
  refine ⟨fun v ↦ ?_, (subgraphCoeMapIso φ).isTree_iff.mp hT.2⟩
  rw [Subgraph.map_verts]
  refine ⟨φ.symm v, hT.1 _, ?_⟩
  simp

private lemma isConnected_toSubgraph_coe {u v : V} (p : G.Walk u v) :
    p.toSubgraph.coe.Connected := by
  refine { preconnected := fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_,
           nonempty := ⟨⟨u, p.start_mem_verts_toSubgraph⟩⟩ }
  have hmem (z : V) (hz : z ∈ p.toSubgraph.verts) :
      (⟨z, hz⟩ : p.toSubgraph.verts) ∈ p.mapToSubgraph.support := by
    have hzsupp : z ∈ p.support := p.mem_verts_toSubgraph.mp hz
    have hsup : (p.mapToSubgraph.map p.toSubgraph.hom).support = p.support :=
      congrArg Walk.support p.map_mapToSubgraph_hom
    rw [← hsup, Walk.support_map, List.mem_map] at hzsupp
    obtain ⟨w, hw, hweq⟩ := hzsupp
    have hw' : w = ⟨z, hz⟩ := Subtype.ext hweq
    exact hw' ▸ hw
  exact Walk.reachable_of_mem_support (hmem x hx) (hmem y hy)

private lemma isAcyclic_toSubgraph_of_isPath :
    ∀ {u v : V} {p : G.Walk u v}, p.IsPath → p.toSubgraph.coe.IsAcyclic
  | u, _, .nil, _ => by
    rw [Walk.toSubgraph.eq_def]
    exact (IsTree.coe_singletonSubgraph G u).isAcyclic
  | u, v, .cons hadj q, hp => by
    classical
    have hq : q.IsPath := hp.of_cons
    have ih : q.toSubgraph.coe.IsAcyclic := isAcyclic_toSubgraph_of_isPath hq
    intro x c hc
    by_cases hxu : (⟨u, (Walk.cons hadj q).start_mem_verts_toSubgraph⟩ :
        (Walk.cons hadj q).toSubgraph.verts) ∈ c.support
    · have hcard2 : (c.toSubgraph.neighborSet
          ⟨u, (Walk.cons hadj q).start_mem_verts_toSubgraph⟩).ncard = 2 :=
        hc.ncard_neighborSet_toSubgraph_eq_two hxu
      have hsub : c.toSubgraph.neighborSet ⟨u, (Walk.cons hadj q).start_mem_verts_toSubgraph⟩ ⊆
          (Walk.cons hadj q).toSubgraph.coe.neighborSet
            ⟨u, (Walk.cons hadj q).start_mem_verts_toSubgraph⟩ :=
        fun _ hz ↦ c.toSubgraph.adj_sub hz
      have hsub_sing :
          ((Walk.cons hadj q).toSubgraph.coe.neighborSet
            ⟨u, (Walk.cons hadj q).start_mem_verts_toSubgraph⟩).Subsingleton := by
        have hnb : (Walk.cons hadj q).toSubgraph.neighborSet u = {(Walk.cons hadj q).snd} :=
          hp.neighborSet_toSubgraph_startpoint (by simp)
        intro a ha b hb
        have ha' : a.1 ∈ (Walk.cons hadj q).toSubgraph.neighborSet u := by
          rw [Subgraph.mem_neighborSet]
          exact ha
        have hb' : b.1 ∈ (Walk.cons hadj q).toSubgraph.neighborSet u := by
          rw [Subgraph.mem_neighborSet]
          exact hb
        rw [hnb, Set.mem_singleton_iff] at ha' hb'
        exact Subtype.ext (ha'.trans hb'.symm)
      have hcard_le : (c.toSubgraph.neighborSet
          ⟨u, (Walk.cons hadj q).start_mem_verts_toSubgraph⟩).ncard ≤ 1 := by
        rcases (hsub_sing.anti hsub).eq_empty_or_singleton with he | ⟨y, he⟩
        · rw [he, Set.ncard_empty]
          exact Nat.zero_le 1
        · rw [he, Set.ncard_singleton]
      omega
    · have hc_verts : ∀ z ∈ c.support, z.1 ∈ q.toSubgraph.verts := by
        intro z hz
        have hzmem : z.1 ∈ (Walk.cons hadj q).support :=
          (Walk.cons hadj q).mem_verts_toSubgraph.mp z.2
        have hzne : z.1 ≠ u := fun heq ↦ by
          have hz' : z = ⟨u, (Walk.cons hadj q).start_mem_verts_toSubgraph⟩ := Subtype.ext heq
          exact hxu (hz' ▸ hz)
        rw [Walk.support_cons, List.mem_cons] at hzmem
        exact q.mem_verts_toSubgraph.mpr (hzmem.resolve_left hzne)
      have hc_adj : ∀ a b : (Walk.cons hadj q).toSubgraph.verts,
          a ∈ c.support → b ∈ c.support →
          (Walk.cons hadj q).toSubgraph.coe.Adj a b →
          q.toSubgraph.Adj a.1 b.1 := by
        intro a b ha hb hab
        have hane : a.1 ≠ u := fun heq ↦ by
          have ha' : a = ⟨u, (Walk.cons hadj q).start_mem_verts_toSubgraph⟩ := Subtype.ext heq
          exact hxu (ha' ▸ ha)
        have hbne : b.1 ≠ u := fun heq ↦ by
          have hb' : b = ⟨u, (Walk.cons hadj q).start_mem_verts_toSubgraph⟩ := Subtype.ext heq
          exact hxu (hb' ▸ hb)
        have hab' : (G.subgraphOfAdj hadj ⊔ q.toSubgraph).Adj a.1 b.1 := hab
        rw [Subgraph.sup_adj] at hab'
        rcases hab' with hpair | hqadj
        · exfalso
          rw [subgraphOfAdj_adj, Sym2.eq_iff] at hpair
          rcases hpair with ⟨hua, _⟩ | ⟨hub, _⟩
          · exact hane hua.symm
          · exact hbne hub.symm
        · exact hqadj
      let f : c.toSubgraph.coe →g q.toSubgraph.coe :=
        { toFun := fun z ↦ ⟨z.1.1, hc_verts z.1 (c.mem_verts_toSubgraph.mp z.2)⟩
          map_rel' := fun {a b} hab ↦
            hc_adj a.1 b.1 (c.mem_verts_toSubgraph.mp a.2) (c.mem_verts_toSubgraph.mp b.2)
              (c.toSubgraph.adj_sub hab) }
      have hf_inj : Function.Injective f := fun _ _ hab ↦
        Subtype.ext (Subtype.ext (congrArg (fun z : q.toSubgraph.verts ↦ z.1) hab))
      have hc_map : c.mapToSubgraph.IsCycle :=
        Walk.IsCycle.of_map (c.map_mapToSubgraph_hom.symm ▸ hc)
      exact ih _ (hc_map.map hf_inj)

/-- The subgraph induced by a simple path `p` is a tree on `p.toSubgraph.verts`. -/
theorem isTree_toSubgraph_coe_of_isPath {u v : V} {p : G.Walk u v}
    (hp : p.IsPath) : p.toSubgraph.coe.IsTree :=
  ⟨isConnected_toSubgraph_coe p, isAcyclic_toSubgraph_of_isPath hp⟩

/-- The subgraph of a Hamiltonian path `p` in `G` is a spanning tree of `G`. -/
theorem isSpanningTree_toSubgraph_of_isHamiltonian [DecidableEq V] {u v : V}
    {p : G.Walk u v} (hp : p.IsHamiltonian) : IsSpanningTree p.toSubgraph :=
  ⟨fun w ↦ p.mem_verts_toSubgraph.mpr (hp.mem_support w), isTree_toSubgraph_coe_of_isPath hp.isPath⟩

/-- For every Hamiltonian path `p` in `G`, every element of the automorphism-group orbit
`autOrbit G p.toSubgraph` is a spanning tree of `G`. -/
theorem isSpanningTree_autOrbit_hamiltonianPath [DecidableEq V] {u v : V}
    (p : G.Walk u v) (hp : p.IsHamiltonian) :
    ∀ T ∈ autOrbit G p.toSubgraph, IsSpanningTree T := by
  rintro T ⟨φ, rfl⟩
  exact isSpanningTree_map_iso (isSpanningTree_toSubgraph_of_isHamiltonian hp) φ

/-- A spanning tree `T` containing a Hamiltonian path `p` must coincide with `p.toSubgraph`. -/
theorem eq_toSubgraph_of_walkInSubgraph_isHamiltonian [DecidableEq V] {T : G.Subgraph}
    (hT : IsSpanningTree T) {u v : V} {p : G.Walk u v} (hp : p.IsHamiltonian)
    (hin : WalkInSubgraph T p) : T = p.toSubgraph := by
  have hmin : Minimal SimpleGraph.Connected T.spanningCoe :=
    isTree_iff_minimal_connected.mp hT.spanningCoe_isTree
  have hle : p.toSubgraph.spanningCoe ≤ T.spanningCoe :=
    Subgraph.spanningCoe_le_of_le (walkInSubgraph_iff_toSubgraph_le.mp hin)
  have hpspan : p.toSubgraph.IsSpanning := fun w ↦ p.mem_verts_toSubgraph.mpr (hp.mem_support w)
  have hpconn : p.toSubgraph.spanningCoe.Connected :=
    (p.toSubgraph.spanningCoeEquivCoeOfSpanning hpspan).connected_iff.mpr
      (isConnected_toSubgraph_coe p)
  have heq := (hmin.eq_of_le hpconn hle).symm
  ext x y
  · have hx1 : x ∈ T.verts := hT.1 x
    have hx2 : x ∈ p.toSubgraph.verts := hpspan x
    exact ⟨fun _ ↦ hx2, fun _ ↦ hx1⟩
  · change T.spanningCoe.Adj x y ↔ p.toSubgraph.spanningCoe.Adj x y
    rw [heq]

end PathCoveringDefs

/-! ### 2. Sharp Repair for Proposition 1 and Positive `cycleGraph` / `P_3` Witnesses -/

section PositivePathCovering

private lemma mem_verts_of_walk_spanningCoe_not_nil {V : Type*} {G : SimpleGraph V}
    {H : G.Subgraph} : ∀ {a b : V} (w : H.spanningCoe.Walk a b), ¬w.Nil →
      ∀ z ∈ w.support, z ∈ H.verts
  | _, _, .nil, hnil, _, _ => absurd Walk.Nil.nil hnil
  | _, _, .cons hadj .nil, _, z, hz => by
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hz
    rcases hz with rfl | rfl
    · exact H.edge_vert hadj
    · exact H.edge_vert hadj.symm
  | _, _, .cons hadj (.cons h2 q), _, z, hz => by
    rw [Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact H.edge_vert hadj
    · exact mem_verts_of_walk_spanningCoe_not_nil (.cons h2 q) (by simp) z hz

private lemma isAcyclic_spanningCoe_toSubgraph_of_isPath {V : Type*}
    {G : SimpleGraph V} {u v : V} {p : G.Walk u v} (hp : p.IsPath) :
    p.toSubgraph.spanningCoe.IsAcyclic := by
  intro x c hc
  have hc_verts : ∀ z ∈ c.support, z ∈ p.toSubgraph.verts :=
    mem_verts_of_walk_spanningCoe_not_nil c hc.not_nil
  let f : (p.toSubgraph.spanningCoe.induce p.toSubgraph.verts) →g p.toSubgraph.coe :=
    { toFun := id
      map_rel' := fun h ↦ h }
  have hc_ind : (c.induce p.toSubgraph.verts hc_verts).IsCycle := by
    have hmap : (c.induce p.toSubgraph.verts hc_verts).map
        (Embedding.induce p.toSubgraph.verts).toHom = c := Walk.map_induce c hc_verts
    exact Walk.IsCycle.of_map (hmap.symm ▸ hc)
  have hc_coe : ((c.induce p.toSubgraph.verts hc_verts).map f).IsCycle :=
    hc_ind.map Function.injective_id
  exact (isTree_toSubgraph_coe_of_isPath hp).isAcyclic _ hc_coe

/-- For any connected graph `G`, the collection `{T : G.Subgraph | IsSpanningTree T}` of all
spanning trees of `G` is path covering. -/
theorem isPathCovering_allSpanningTrees {V : Type*} {G : SimpleGraph V}
    (hG : G.Connected) : IsPathCovering G {T : G.Subgraph | IsSpanningTree T} := by
  rw [isPathCovering_iff]
  refine ⟨fun _ hT ↦ hT, fun u v p hp ↦ ?_⟩
  have hle : p.toSubgraph.spanningCoe ≤ G := Subgraph.spanningCoe_le p.toSubgraph
  have hacyc : p.toSubgraph.spanningCoe.IsAcyclic := isAcyclic_spanningCoe_toSubgraph_of_isPath hp
  obtain ⟨T, hpT, hTG, hTtree⟩ := hG.exists_isTree_le_of_le_of_isAcyclic hle hacyc
  have hspan : (G.toSubgraph T hTG).IsSpanning := SimpleGraph.toSubgraph.isSpanning T hTG
  have hcoe_eq : (G.toSubgraph T hTG).spanningCoe = T := by
    ext x y
    simp
  refine ⟨G.toSubgraph T hTG, ⟨hspan, ?_⟩, ?_⟩
  · have hcoe_tree : (G.toSubgraph T hTG).spanningCoe.IsTree := by
      rw [hcoe_eq]
      exact hTtree
    exact (Subgraph.spanningCoeEquivCoeOfSpanning (G.toSubgraph T hTG) hspan).isTree_iff.mp
      hcoe_tree
  · rw [walkInSubgraph_iff_toSubgraph_le]
    refine ⟨fun w _ ↦ Set.mem_univ w, fun a b hab ↦ hpT hab⟩

private def finStep (m i : ℕ) : Fin (m + 3) :=
  ⟨i % (m + 3), Nat.mod_lt i (by omega)⟩

private lemma finStep_zero (m : ℕ) : finStep m 0 = 0 := by
  ext
  simp [finStep]

private lemma finStep_one (m : ℕ) : finStep m 1 = 1 := by
  rw [Fin.ext_iff]
  simp [finStep, Nat.mod_eq_of_lt (by omega : 1 < m + 3)]

private lemma finStep_add_one (m i : ℕ) : finStep m (i + 1) = finStep m i + 1 := by
  ext
  simp [finStep, Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < m + 3), Nat.add_mod]

private lemma finStep_eq_mk {m i : ℕ} (hi : i < m + 3) : finStep m i = ⟨i, hi⟩ := by
  ext
  simp [finStep, Nat.mod_eq_of_lt hi]

private def cyclePrefixWalk (m : ℕ) :
    (k : ℕ) → k < m + 3 → (cycleGraph (m + 3)).Walk 0 (finStep m k)
  | 0, _ => (Walk.nil : (cycleGraph (m + 3)).Walk 0 0).copy rfl (finStep_zero m).symm
  | k + 1, hk =>
    (cyclePrefixWalk m k (by omega)).concat (by
      rw [cycleGraph_adj]
      right
      rw [finStep_add_one, add_sub_cancel_left])

private lemma cyclePrefixWalk_length (m : ℕ) :
    ∀ (k : ℕ) (hk : k < m + 3), (cyclePrefixWalk m k hk).length = k
  | 0, _ => by simp [cyclePrefixWalk]
  | k + 1, hk => by
    rw [cyclePrefixWalk, Walk.length_concat, cyclePrefixWalk_length m k (by omega)]

private lemma getVert_concat_of_le {V : Type*} {G : SimpleGraph V} {u v w : V}
    (p : G.Walk u v) (h : G.Adj v w) :
    ∀ {j : ℕ}, j ≤ p.length → (p.concat h).getVert j = p.getVert j
  | 0, _ => by cases p <;> rfl
  | j + 1, hj => by
    cases p with
    | nil => simp at hj
    | cons _ q => exact getVert_concat_of_le q h (Nat.succ_le_succ_iff.mp hj)

private lemma getVert_cyclePrefixWalk (m : ℕ) :
    ∀ (k : ℕ) (hk : k < m + 3) (j : ℕ), j ≤ k →
      (cyclePrefixWalk m k hk).getVert j = finStep m j
  | 0, _, j, hj => by
    have hj0 : j = 0 := by omega
    subst hj0
    simp [finStep_zero]
  | k + 1, hk, j, hj => by
    by_cases hjk : j = k + 1
    · subst hjk
      simpa [cyclePrefixWalk_length] using Walk.getVert_length (cyclePrefixWalk m (k + 1) hk)
    · have hle : j ≤ (cyclePrefixWalk m k (by omega)).length := by
        rw [cyclePrefixWalk_length]; omega
      change ((cyclePrefixWalk m k (by omega)).concat _).getVert j = finStep m j
      rw [getVert_concat_of_le _ _ hle]
      exact getVert_cyclePrefixWalk m k (by omega) j (by omega)

private lemma mem_support_cyclePrefixWalk (m : ℕ) :
    ∀ (k : ℕ) (hk : k < m + 3) (x : Fin (m + 3)),
      x.val ≤ k → x ∈ (cyclePrefixWalk m k hk).support
  | 0, hk, x, hx => by
    have hx0 : x = 0 := Fin.ext (by simpa using Nat.eq_zero_of_le_zero hx)
    subst hx0
    simp [cyclePrefixWalk]
  | k + 1, hk, x, hx => by
    rw [cyclePrefixWalk, Walk.support_concat, List.mem_append, List.mem_singleton]
    by_cases hxk : x.val = k + 1
    · right
      rw [finStep_eq_mk hk]
      exact Fin.ext hxk
    · left
      exact mem_support_cyclePrefixWalk m k (by omega) x (by omega)

private lemma cyclePrefixWalk_isPath (m : ℕ) :
    ∀ (k : ℕ) (hk : k < m + 3), (cyclePrefixWalk m k hk).IsPath
  | 0, _ => by
    rw [cyclePrefixWalk, Walk.isPath_copy]
    exact Walk.IsPath.nil
  | k + 1, hk => by
    rw [cyclePrefixWalk]
    refine (cyclePrefixWalk_isPath m k (by omega)).concat (fun hmem ↦ ?_) _
    have hlt : ∀ z ∈ (cyclePrefixWalk m k (by omega)).support, z.val ≤ k := by
      clear hmem
      intro z hz
      obtain ⟨j, hjz, hj⟩ := Walk.mem_support_iff_exists_getVert.mp hz
      rw [cyclePrefixWalk_length] at hj
      rw [← hjz, getVert_cyclePrefixWalk m k (by omega) j hj]
      simp only [finStep, Nat.mod_eq_of_lt (by omega : j < m + 3)]
      exact hj
    have hval := hlt (finStep m (k + 1)) hmem
    rw [finStep_eq_mk hk] at hval
    simp only at hval
    omega

private lemma cyclePrefixWalk_isHamiltonian (m : ℕ) :
    (cyclePrefixWalk m (m + 2) (by omega)).IsHamiltonian :=
  (cyclePrefixWalk_isPath m (m + 2) (by omega)).isHamiltonian_of_mem fun x ↦
    mem_support_cyclePrefixWalk m (m + 2) (by omega) x (by have := x.isLt; omega)

private def cycleShiftIso (m : ℕ) (a : Fin (m + 3)) :
    cycleGraph (m + 3) ≃g cycleGraph (m + 3) where
  toFun x := x + a
  invFun x := x - a
  left_inv x := add_sub_cancel_right x a
  right_inv x := sub_add_cancel x a
  map_rel_iff' := by
    intro u v
    simp only [cycleGraph_adj]
    change (u + a) - (v + a) = 1 ∨ (v + a) - (u + a) = 1 ↔ u - v = 1 ∨ v - u = 1
    rw [add_sub_add_right_eq_sub, add_sub_add_right_eq_sub]

private def cycleRevShiftIso (m : ℕ) (a : Fin (m + 3)) :
    cycleGraph (m + 3) ≃g cycleGraph (m + 3) where
  toFun x := a - x
  invFun x := a - x
  left_inv x := by simp
  right_inv x := by simp
  map_rel_iff' := by
    intro u v
    simp only [cycleGraph_adj]
    change (a - u) - (a - v) = 1 ∨ (a - v) - (a - u) = 1 ↔ u - v = 1 ∨ v - u = 1
    rw [sub_sub_sub_cancel_left, sub_sub_sub_cancel_left]
    exact or_comm

private lemma cycleGraph_isPath_getVert_eq (m : ℕ) :
    ∀ {u v : Fin (m + 3)} (p : (cycleGraph (m + 3)).Walk u v), p.IsPath →
      (∀ i, i ≤ p.length → p.getVert i = u + finStep m i) ∨
        (∀ i, i ≤ p.length → p.getVert i = u - finStep m i)
  | u, _, .nil, _ => Or.inl fun i hi ↦ by
    have hi0 : i = 0 := by simpa using hi
    subst hi0
    simp [finStep_zero]
  | u, v, .cons hadj .nil, _ => by
    have hadj' : u - v = 1 ∨ v - u = 1 := (cycleGraph_adj).mp hadj
    rcases hadj' with hsub | hsub
    · right
      intro i hi
      simp only [Walk.length_cons, Walk.length_nil, zero_add] at hi
      have hcases : i = 0 ∨ i = 1 := by omega
      rcases hcases with rfl | rfl
      · simp [finStep_zero]
      · simp [finStep_one, sub_eq_iff_eq_add'.mp hsub]
    · left
      intro i hi
      simp only [Walk.length_cons, Walk.length_nil, zero_add] at hi
      have hcases : i = 0 ∨ i = 1 := by omega
      rcases hcases with rfl | rfl
      · simp [finStep_zero]
      · simp [finStep_one, sub_eq_iff_eq_add.mp hsub, add_comm]
  | u, v, .cons hadj (.cons h2 q), hp => by
    have hq : (Walk.cons h2 q).IsPath := hp.of_cons
    have ih := cycleGraph_isPath_getVert_eq m (Walk.cons h2 q) hq
    have hadj' : u - _ = 1 ∨ _ - u = 1 := (cycleGraph_adj).mp hadj
    have hne : u ≠ (Walk.cons h2 q).getVert 1 := by
      intro heq
      have hmem : u ∈ (Walk.cons h2 q).support := by
        rw [heq]
        exact Walk.getVert_mem_support _ 1
      exact (List.nodup_cons.mp hp.support_nodup).1 hmem
    rcases ih with ih_plus | ih_minus
    · rcases hadj' with hsub | hsub
      · exfalso
        have h0 : (Walk.cons h2 q).getVert 0 = u - 1 := by
          rw [Walk.getVert_zero]
          exact eq_sub_iff_add_eq.mpr (eq_add_of_sub_eq' hsub).symm
        have hstep : (Walk.cons h2 q).getVert 1 = u := by
          rw [ih_plus 1 (by simp), finStep_one, ← Walk.getVert_zero (Walk.cons h2 q), h0,
            sub_add_cancel]
        exact hne hstep.symm
      · have hmid : (Walk.cons h2 q).getVert 0 = u + 1 := by
          rw [Walk.getVert_zero]
          exact eq_add_of_sub_eq' hsub
        left
        intro i hi
        cases i with
        | zero => simp [finStep_zero]
        | succ j =>
          rw [Walk.getVert_cons_succ, ih_plus j (Nat.le_of_succ_le_succ hi)]
          rw [← Walk.getVert_zero (Walk.cons h2 q), hmid, finStep_add_one, add_assoc,
            add_comm (1 : Fin (m + 3))]
    · rcases hadj' with hsub | hsub
      · have hmid : (Walk.cons h2 q).getVert 0 = u - 1 := by
          rw [Walk.getVert_zero]
          exact eq_sub_iff_add_eq.mpr (eq_add_of_sub_eq' hsub).symm
        right
        intro i hi
        cases i with
        | zero => simp [finStep_zero]
        | succ j =>
          rw [Walk.getVert_cons_succ, ih_minus j (Nat.le_of_succ_le_succ hi)]
          rw [← Walk.getVert_zero (Walk.cons h2 q), hmid, finStep_add_one, sub_sub,
            add_comm (1 : Fin (m + 3))]
      · exfalso
        have h0 : (Walk.cons h2 q).getVert 0 = u + 1 := by
          rw [Walk.getVert_zero]
          exact eq_add_of_sub_eq' hsub
        have hstep : (Walk.cons h2 q).getVert 1 = u := by
          rw [ih_minus 1 (by simp), finStep_one, ← Walk.getVert_zero (Walk.cons h2 q), h0,
            add_sub_cancel_right]
        exact hne hstep.symm

private lemma walkInSubgraph_cyclePrefixWalk_of_map {m : ℕ}
    (φ : cycleGraph (m + 3) ≃g cycleGraph (m + 3)) {u v : Fin (m + 3)}
    {p : (cycleGraph (m + 3)).Walk u v} (hlen : p.length ≤ m + 2)
    (hget : ∀ i, i ≤ p.length → p.getVert i = φ (finStep m i)) :
    WalkInSubgraph ((cyclePrefixWalk m (m + 2) (by omega)).toSubgraph.map φ.toHom) p := by
  refine ⟨fun w hw ↦ ?_, fun e he ↦ ?_⟩
  · obtain ⟨i, hiw, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hw
    rw [← hiw, hget i hi, Subgraph.map_verts]
    refine ⟨finStep m i, ?_, rfl⟩
    rw [Walk.mem_verts_toSubgraph]
    refine mem_support_cyclePrefixWalk m (m + 2) (by omega) _ ?_
    simp [finStep, Nat.mod_eq_of_lt (by omega : i < m + 3)]
    omega
  · induction e using Sym2.ind with
    | _ a b =>
      obtain ⟨i, hi, hab⟩ := (Walk.mk_mem_edges_iff_exists p).mp he
      rw [← hab, hget i hi.le, hget (i + 1) hi, Subgraph.mem_edgeSet, Subgraph.map_adj]
      refine ⟨finStep m i, finStep m (i + 1), ?_, rfl, rfl⟩
      rw [← getVert_cyclePrefixWalk m (m + 2) (by omega) i (by omega),
        ← getVert_cyclePrefixWalk m (m + 2) (by omega) (i + 1) (by omega)]
      exact (cyclePrefixWalk m (m + 2) (by omega)).toSubgraph_adj_getVert
        (by rw [cyclePrefixWalk_length]; omega)

/-- On every cycle graph `cycleGraph (m + 3)` (`m + 3 ≥ 3`), the automorphism-group orbit of the
standard Hamiltonian path is path covering. -/
theorem isPathCovering_autOrbit_cycleGraph (m : ℕ) :
    ∃ (u v : Fin (m + 3)) (p : (cycleGraph (m + 3)).Walk u v),
      p.IsHamiltonian ∧ IsPathCovering (cycleGraph (m + 3)) (autOrbit _ p.toSubgraph) := by
  refine ⟨0, finStep m (m + 2), cyclePrefixWalk m (m + 2) (by omega),
    cyclePrefixWalk_isHamiltonian m, ?_⟩
  rw [isPathCovering_iff]
  refine ⟨isSpanningTree_autOrbit_hamiltonianPath _ (cyclePrefixWalk_isHamiltonian m), ?_⟩
  intro u v p hp
  have hlen : p.length ≤ m + 2 := by
    have hnd := hp.support_nodup.length_le_card
    rw [Walk.length_support, Fintype.card_fin] at hnd
    omega
  rcases cycleGraph_isPath_getVert_eq m p hp with hplus | hminus
  · refine ⟨_, ⟨cycleShiftIso m u, rfl⟩, walkInSubgraph_cyclePrefixWalk_of_map _ hlen fun i hi ↦ ?_⟩
    rw [hplus i hi]
    exact add_comm u (finStep m i)
  · refine ⟨_, ⟨cycleRevShiftIso m u, rfl⟩,
      walkInSubgraph_cyclePrefixWalk_of_map _ hlen fun i hi ↦ ?_⟩
    exact hminus i hi

/-- In `pancakeGraph 3` (which is isomorphic to `cycleGraph 6`), there exists a Hamiltonian path
whose automorphism-group orbit is path covering. -/
theorem exists_hamiltonian_pathCovering_pancakeGraph_three :
    ∃ (u v : Equiv.Perm (Fin 3)) (p : (pancakeGraph 3).Walk u v),
      p.IsHamiltonian ∧ IsPathCovering (pancakeGraph 3) (autOrbit _ p.toSubgraph) := by
  obtain ⟨u, v, p, hp, hcov⟩ := isPathCovering_autOrbit_cycleGraph 3
  let e := pancakeGraphThreeIsoCycleGraphSix
  let q := p.map e.symm.toHom
  have hq : q.IsHamiltonian := hp.map e.symm.bijective
  refine ⟨e.symm u, e.symm v, q, hq, ?_⟩
  rw [isPathCovering_iff]
  refine ⟨isSpanningTree_autOrbit_hamiltonianPath q hq, ?_⟩
  intro a b r hr
  obtain ⟨_, ⟨ψ, rfl⟩, hin⟩ := hcov.2 (Set.mem_univ _) (Set.mem_univ _)
    (r.map e.toHom) (hr.map e.injective)
  let φ : pancakeGraph 3 ≃g pancakeGraph 3 := (e.symm.comp ψ).comp e
  refine ⟨q.toSubgraph.map φ.toHom, ⟨φ, rfl⟩, ?_⟩
  have hsub : q.toSubgraph.map φ.toHom = (p.toSubgraph.map ψ.toHom).map e.symm.toHom := by
    have hqsub : q.toSubgraph = p.toSubgraph.map e.symm.toHom := Walk.toSubgraph_map _ _
    rw [hqsub, ← Subgraph.map_comp, ← Subgraph.map_comp]
    congr 1
    ext x
    simp [φ, e]
  rw [hsub]
  refine ⟨fun w hw ↦ ?_, fun ed hed ↦ ?_⟩
  · have hmem : e w ∈ (r.map e.toHom).support := by
      rw [Walk.support_map, List.mem_map]
      exact ⟨w, hw, rfl⟩
    rw [Subgraph.map_verts]
    exact ⟨e w, hin.1 _ hmem, by simp⟩
  · rcases ed with ⟨x, y⟩
    have hed' : s(e x, e y) ∈ (r.map e.toHom).edges := by
      rw [Walk.edges_map, List.mem_map]
      exact ⟨s(x, y), hed, rfl⟩
    have hsub_ed : s(e x, e y) ∈ (p.toSubgraph.map ψ.toHom).edgeSet := hin.2 _ hed'
    rw [Subgraph.mem_edgeSet] at hsub_ed ⊢
    rw [Subgraph.map_adj]
    exact ⟨e x, e y, hsub_ed, by simp, by simp⟩

end PositivePathCovering

/-! ### 3. Minimal Rigid 6-Vertex Counterexample to Propositions 1 and 2 (`Erratum 1`) -/

section RigidCounterexample

/-- Minimal rigid `6`-vertex Hamiltonian graph `C_6 + {0, 2} + {0, 3}` having trivial
automorphism group (`Subsingleton (rigHamSix ≃g rigHamSix)`). -/
def rigHamSix : SimpleGraph (Fin 6) where
  Adj i j :=
    (i != j &&
      (j == i + 1 || i == j + 1 ||
        (i.val == 0 && (j.val == 2 || j.val == 3)) ||
        (j.val == 0 && (i.val == 2 || i.val == 3)))) = true
  symm := ⟨fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> exact h⟩
  loopless := ⟨fun i h ↦ by fin_cases i <;> revert h <;> decide⟩

/-- Adjacency characterization for `rigHamSix`. -/
theorem rigHamSix_adj (i j : Fin 6) :
    rigHamSix.Adj i j ↔
      (i != j &&
        (j == i + 1 || i == j + 1 ||
          (i.val == 0 && (j.val == 2 || j.val == 3)) ||
          (j.val == 0 && (i.val == 2 || i.val == 3)))) = true := Iff.rfl

/-- Decidability of adjacency in `rigHamSix`. -/
instance instDecidableRigHamSixAdj : DecidableRel rigHamSix.Adj :=
  fun i j ↦ decidable_of_iff
    ((i != j &&
      (j == i + 1 || i == j + 1 ||
        (i.val == 0 && (j.val == 2 || j.val == 3)) ||
        (j.val == 0 && (i.val == 2 || i.val == 3)))) = true)
    (rigHamSix_adj i j).symm

private def rigHamSixPathWalk : rigHamSix.Walk 0 5 :=
  Walk.cons (v := 1) (by decide) (Walk.cons (v := 2) (by decide)
    (Walk.cons (v := 3) (by decide)
      (Walk.cons (v := 4) (by decide) (Walk.cons (v := 5) (by decide) Walk.nil))))

private lemma rigHamSixPathWalk_isHamiltonian : rigHamSixPathWalk.IsHamiltonian := by
  have hp : rigHamSixPathWalk.IsPath := by
    rw [Walk.isPath_def]
    decide
  refine hp.isHamiltonian_of_mem fun x ↦ ?_
  fin_cases x <;> decide

private lemma rigHamSix_deg (v : Fin 6) :
    rigHamSix.degree v =
      match v.val with
      | 0 => 4
      | 1 => 2
      | 2 => 3
      | 3 => 3
      | 4 => 2
      | _ => 2 := by
  fin_cases v <;> decide

private lemma fin6_cases (a : Fin 6) : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 := by
  fin_cases a <;> simp

private lemma rigHamSix_iso_eq_id (φ : rigHamSix ≃g rigHamSix) : ∀ x : Fin 6, φ x = x := by
  have h0 : φ 0 = 0 := by
    have hdeg := φ.degree_eq 0
    rw [rigHamSix_deg 0] at hdeg
    rcases fin6_cases (φ 0) with h | h | h | h | h | h <;>
      rw [h, rigHamSix_deg] at hdeg <;> first | exact h | simp at hdeg
  have h1_or_5 : φ 1 = 1 ∨ φ 1 = 5 := by
    have hadj : rigHamSix.Adj 0 (φ 1) := h0 ▸ φ.map_rel_iff.mpr (by decide)
    have hdeg := φ.degree_eq 1
    rw [rigHamSix_deg 1] at hdeg
    rcases fin6_cases (φ 1) with h | h | h | h | h | h <;>
      rw [h] at hadj hdeg <;>
      first
      | exact Or.inl h
      | exact Or.inr h
      | exact absurd hadj (by decide)
      | (rw [rigHamSix_deg] at hdeg; simp at hdeg)
  have h1 : φ 1 = 1 := by
    rcases h1_or_5 with h1 | h15
    · exact h1
    · exfalso
      have hadj12 : rigHamSix.Adj 5 (φ 2) := h15 ▸ φ.map_rel_iff.mpr (by decide)
      have hdeg2 := φ.degree_eq 2
      rw [rigHamSix_deg 2] at hdeg2
      rcases fin6_cases (φ 2) with h | h | h | h | h | h <;>
        rw [h] at hadj12 hdeg2 <;>
        first | exact absurd hadj12 (by decide) | (rw [rigHamSix_deg] at hdeg2; simp at hdeg2)
  have h5 : φ 5 = 5 := by
    have hadj : rigHamSix.Adj 0 (φ 5) := h0 ▸ φ.map_rel_iff.mpr (by decide)
    have hdeg := φ.degree_eq 5
    rw [rigHamSix_deg 5] at hdeg
    have hne : φ 5 ≠ φ 1 := fun heq ↦ absurd (φ.injective heq) (by decide)
    rw [h1] at hne
    rcases fin6_cases (φ 5) with h | h | h | h | h | h <;>
      rw [h] at hadj hdeg hne <;>
      first
      | exact h
      | exact absurd rfl hne
      | exact absurd hadj (by decide)
      | (rw [rigHamSix_deg] at hdeg; simp at hdeg)
  have h4 : φ 4 = 4 := by
    have hadj : rigHamSix.Adj 5 (φ 4) := h5 ▸ φ.map_rel_iff.mpr (by decide)
    have hne : φ 4 ≠ φ 0 := fun heq ↦ absurd (φ.injective heq) (by decide)
    rw [h0] at hne
    rcases fin6_cases (φ 4) with h | h | h | h | h | h <;>
      rw [h] at hadj hne <;>
      first | exact h | exact absurd rfl hne | exact absurd hadj (by decide)
  have h3 : φ 3 = 3 := by
    have hadj : rigHamSix.Adj 4 (φ 3) := h4 ▸ φ.map_rel_iff.mpr (by decide)
    have hne : φ 3 ≠ φ 5 := fun heq ↦ absurd (φ.injective heq) (by decide)
    rw [h5] at hne
    rcases fin6_cases (φ 3) with h | h | h | h | h | h <;>
      rw [h] at hadj hne <;>
      first | exact h | exact absurd rfl hne | exact absurd hadj (by decide)
  have h2 : φ 2 = 2 := by
    have hadj : rigHamSix.Adj 1 (φ 2) := h1 ▸ φ.map_rel_iff.mpr (by decide)
    have hne : φ 2 ≠ φ 0 := fun heq ↦ absurd (φ.injective heq) (by decide)
    rw [h0] at hne
    rcases fin6_cases (φ 2) with h | h | h | h | h | h <;>
      rw [h] at hadj hne <;>
      first | exact h | exact absurd rfl hne | exact absurd hadj (by decide)
  intro x
  rcases fin6_cases x with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

/-- `rigHamSix` has trivial automorphism group (`Subsingleton`). -/
theorem subsingleton_rigHamSix_iso : Subsingleton (rigHamSix ≃g rigHamSix) where
  allEq φ ψ := by
    ext x
    rw [rigHamSix_iso_eq_id φ x, rigHamSix_iso_eq_id ψ x]

/-- The `6`-vertex graph `rigHamSix` admits a Hamiltonian path whose automorphism-group orbit fails
to be path covering. -/
theorem not_isPathCovering_autOrbit_rigHamSix :
    ∃ (u v : Fin 6) (p : rigHamSix.Walk u v),
      p.IsHamiltonian ∧ ¬ IsPathCovering rigHamSix (autOrbit _ p.toSubgraph) := by
  refine ⟨0, 5, rigHamSixPathWalk, rigHamSixPathWalk_isHamiltonian, ?_⟩
  intro hcov
  have hadj02 : rigHamSix.Adj 0 2 := by decide
  let edge02 : rigHamSix.Walk 0 2 := Walk.cons hadj02 Walk.nil
  obtain ⟨T, hTmem, hin⟩ := hcov.2 (Set.mem_univ _) (Set.mem_univ _) edge02
    (Walk.IsPath.cons Walk.IsPath.nil (by simp))
  rcases mem_autOrbit_iff.mp hTmem with ⟨φ, rfl⟩
  have hφ : φ = Iso.refl := @Subsingleton.elim _ subsingleton_rigHamSix_iso φ Iso.refl
  have hmap_eq : rigHamSixPathWalk.toSubgraph.map φ.toHom = rigHamSixPathWalk.toSubgraph := by
    rw [hφ]
    exact Subgraph.map_id _
  rw [hmap_eq] at hin
  have hed : s((0 : Fin 6), 2) ∈ rigHamSixPathWalk.toSubgraph.edgeSet :=
    hin.2 _ (by simp [edge02])
  have hmem_ed : s((0 : Fin 6), 2) ∈ rigHamSixPathWalk.edges :=
    rigHamSixPathWalk.mem_edges_toSubgraph.mp hed
  revert hmem_ed
  decide

/-- Evaluating the minimum spanning-subgraph distance over the automorphism-group orbit of the
Hamiltonian path in `rigHamSix` fails to recover `rigHamSix.dist 0 2`. -/
theorem not_min_dist_autOrbit_rigHamSix :
    ∃ (u v : Fin 6) (p : rigHamSix.Walk u v), p.IsHamiltonian ∧
      ∃ x y : Fin 6,
        sInf {d : ℕ | ∃ S ∈ autOrbit rigHamSix p.toSubgraph, S.spanningCoe.dist x y = d} ≠
          rigHamSix.dist x y := by
  refine ⟨0, 5, rigHamSixPathWalk, rigHamSixPathWalk_isHamiltonian, 0, 2, ?_⟩
  have hdistG : rigHamSix.dist 0 2 = 1 :=
    dist_eq_one_iff_adj.mpr (by decide)
  have hdistT : 2 ≤ rigHamSixPathWalk.toSubgraph.spanningCoe.dist 0 2 := by
    have hnb : ∀ z : Fin 6, rigHamSixPathWalk.toSubgraph.spanningCoe.Adj 0 z → z = 1 := by
      intro z hz
      change rigHamSixPathWalk.toSubgraph.Adj 0 z at hz
      rw [rigHamSixPathWalk.adj_toSubgraph_iff_mem_edges] at hz
      fin_cases z <;> first | rfl | (revert hz; decide)
    by_contra hlt
    have hle1 : rigHamSixPathWalk.toSubgraph.spanningCoe.dist 0 2 ≤ 1 := by omega
    have hconn : rigHamSixPathWalk.toSubgraph.spanningCoe.Connected :=
      (isSpanningTree_toSubgraph_of_isHamiltonian
        rigHamSixPathWalk_isHamiltonian).spanningCoe_isTree.connected
    obtain ⟨w, hw⟩ := (hconn 0 2).exists_walk_length_eq_dist
    have hwle1 : w.length ≤ 1 := hw.symm ▸ hle1
    cases w with
    | @cons _ b _ h0b q =>
      have hb1 : b = 1 := hnb b h0b
      subst hb1
      cases q with
      | cons _ _ => simp at hwle1
  have hsInf :
      sInf {d : ℕ | ∃ S ∈ autOrbit rigHamSix rigHamSixPathWalk.toSubgraph,
          S.spanningCoe.dist 0 2 = d} =
        rigHamSixPathWalk.toSubgraph.spanningCoe.dist 0 2 := by
    have hset :
        {d : ℕ | ∃ S ∈ autOrbit rigHamSix rigHamSixPathWalk.toSubgraph,
            S.spanningCoe.dist 0 2 = d} =
          {rigHamSixPathWalk.toSubgraph.spanningCoe.dist 0 2} := by
      ext d
      simp only [Set.mem_ofPred_eq, mem_autOrbit_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨S, ⟨φ, rfl⟩, rfl⟩
        have hφ : φ = Iso.refl := @Subsingleton.elim _ subsingleton_rigHamSix_iso φ Iso.refl
        rw [hφ]
        change (rigHamSixPathWalk.toSubgraph.map Hom.id).spanningCoe.dist 0 2 = _
        rw [Subgraph.map_id]
      · rintro rfl
        exact ⟨rigHamSixPathWalk.toSubgraph, ⟨Iso.refl, Subgraph.map_id _⟩, rfl⟩
    rw [hset, csInf_singleton]
  omega

private def rigHamSixCycleWalk : rigHamSix.Walk 0 0 :=
  Walk.cons (v := 1) (by decide) (Walk.cons (v := 2) (by decide)
    (Walk.cons (v := 3) (by decide) (Walk.cons (v := 4) (by decide)
      (Walk.cons (v := 5) (by decide) (Walk.cons (v := 0) (by decide) Walk.nil)))))

private lemma rigHamSixCycleWalk_isHamiltonianCycle : rigHamSixCycleWalk.IsHamiltonianCycle := by
  refine Walk.IsHamiltonianCycle.mk ?_ ?_
  · rw [Walk.isCycle_def, Walk.isTrail_def]
    refine ⟨by decide, by simp [rigHamSixCycleWalk], by decide⟩
  · have hp : rigHamSixCycleWalk.tail.IsPath := by
      rw [Walk.isPath_def]
      decide
    refine hp.isHamiltonian_of_mem fun x ↦ ?_
    fin_cases x <;> decide

/-- `rigHamSix` is Hamiltonian, witnessed by the cycle `0 → 1 → 2 → 3 → 4 → 5 → 0`. -/
theorem isHamiltonian_rigHamSix : rigHamSix.IsHamiltonian :=
  fun _ ↦ ⟨0, rigHamSixCycleWalk, rigHamSixCycleWalk_isHamiltonianCycle⟩

private lemma autOrbit_rigHamSix_eq_singleton (H : rigHamSix.Subgraph) :
    autOrbit rigHamSix H = {H} := by
  ext T
  simp only [mem_autOrbit_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨φ, rfl⟩
    have hφ : φ = Iso.refl := @Subsingleton.elim _ subsingleton_rigHamSix_iso φ Iso.refl
    rw [hφ]
    exact Subgraph.map_id _
  · rintro rfl
    exact ⟨Iso.refl, Subgraph.map_id _⟩

private lemma exists_rigHamSix_adj_not_toSubgraph {u v : Fin 6} {p : rigHamSix.Walk u v}
    (hp : p.IsHamiltonian) :
    ∃ x y : Fin 6, rigHamSix.Adj x y ∧ ¬ p.toSubgraph.spanningCoe.Adj x y := by
  by_contra! h
  have h01 : p.toSubgraph.spanningCoe.Adj 0 1 := h 0 1 (by decide)
  have h12 : p.toSubgraph.spanningCoe.Adj 1 2 := h 1 2 (by decide)
  have h20 : p.toSubgraph.spanningCoe.Adj 2 0 := h 2 0 (by decide)
  let c : p.toSubgraph.spanningCoe.Walk 0 0 :=
    Walk.cons h01 (Walk.cons h12 (Walk.cons h20 Walk.nil))
  have htrail : c.IsTrail := by
    rw [Walk.isTrail_def]
    change ([s((0 : Fin 6), 1), s(1, 2), s(2, 0)] : List (Sym2 (Fin 6))).Nodup
    decide
  have hnodup : c.support.tail.Nodup := by
    change ([1, 2, 0] : List (Fin 6)).Nodup
    decide
  have hc : c.IsCycle := by
    rw [Walk.isCycle_def]
    exact ⟨htrail, by simp [c], hnodup⟩
  exact (isSpanningTree_toSubgraph_of_isHamiltonian hp).spanningCoe_isTree.isAcyclic c hc

/-- For every Hamiltonian path `p` in `rigHamSix`, its automorphism-group orbit fails to be
path covering. -/
theorem forall_not_isPathCovering_autOrbit_rigHamSix :
    ∀ ⦃u v : Fin 6⦄ (p : rigHamSix.Walk u v),
      p.IsHamiltonian → ¬ IsPathCovering rigHamSix (autOrbit _ p.toSubgraph) := by
  intro u v p hp hcov
  obtain ⟨x, y, hadj, hnadj⟩ := exists_rigHamSix_adj_not_toSubgraph hp
  let edgeWalk : rigHamSix.Walk x y := Walk.cons hadj Walk.nil
  obtain ⟨T, hTmem, hin⟩ := hcov.2 (Set.mem_univ x) (Set.mem_univ y) edgeWalk
    (Walk.IsPath.cons Walk.IsPath.nil (by simp [hadj.ne]))
  rw [autOrbit_rigHamSix_eq_singleton, Set.mem_singleton_iff] at hTmem
  subst hTmem
  exact hnadj (hin.2 s(x, y) (by simp [edgeWalk]))

/-- For every Hamiltonian path `p` in `rigHamSix`, evaluating the minimum spanning-subgraph
distance over `autOrbit rigHamSix p.toSubgraph` fails to recover `rigHamSix.dist` on at least
one edge of the triangle `0 - 1 - 2 - 0`. -/
theorem forall_not_min_dist_autOrbit_rigHamSix :
    ∀ ⦃u v : Fin 6⦄ (p : rigHamSix.Walk u v), p.IsHamiltonian →
      ∃ x y : Fin 6,
        sInf {d : ℕ | ∃ S ∈ autOrbit rigHamSix p.toSubgraph, S.spanningCoe.dist x y = d} ≠
          rigHamSix.dist x y := by
  intro u v p hp
  obtain ⟨x, y, hadj, hnadj⟩ := exists_rigHamSix_adj_not_toSubgraph hp
  refine ⟨x, y, ?_⟩
  have hdistG : rigHamSix.dist x y = 1 := dist_eq_one_iff_adj.mpr hadj
  have hdistT : 2 ≤ p.toSubgraph.spanningCoe.dist x y := by
    have hconn : p.toSubgraph.spanningCoe.Connected :=
      (isSpanningTree_toSubgraph_of_isHamiltonian hp).spanningCoe_isTree.connected
    have hne0 : p.toSubgraph.spanningCoe.dist x y ≠ 0 :=
      mt (hconn x y).dist_eq_zero_iff.mp hadj.ne
    have hne1 : p.toSubgraph.spanningCoe.dist x y ≠ 1 :=
      mt dist_eq_one_iff_adj.mp hnadj
    omega
  have hsInf :
      sInf {d : ℕ | ∃ S ∈ autOrbit rigHamSix p.toSubgraph, S.spanningCoe.dist x y = d} =
        p.toSubgraph.spanningCoe.dist x y := by
    have hset :
        {d : ℕ | ∃ S ∈ autOrbit rigHamSix p.toSubgraph, S.spanningCoe.dist x y = d} =
          {p.toSubgraph.spanningCoe.dist x y} := by
      ext d
      simp [autOrbit_rigHamSix_eq_singleton, eq_comm]
    rw [hset, csInf_singleton]
  omega

/-- General refutation of Proposition 1 (`Harigovind.tex` lines 68--86): it is false that every
finite Hamiltonian graph `G` admits a Hamiltonian path whose automorphism-group orbit is path
covering. -/
theorem not_proposition1_general :
    ¬ (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      G.IsHamiltonian →
        ∃ (u v : V) (p : G.Walk u v),
          p.IsHamiltonian ∧ IsPathCovering G (autOrbit G p.toSubgraph)) := by
  intro hprop
  obtain ⟨u, v, p, hp, hcov⟩ := hprop (Fin 6) rigHamSix isHamiltonian_rigHamSix
  exact forall_not_isPathCovering_autOrbit_rigHamSix p hp hcov

end RigidCounterexample

/-! ### 4. Propositions 2--4 (`Harigovind.tex` lines 88--119) -/

section Propositions2To4

/-- For any path-covering collection `𝒮` on `M` and vertices `u, v ∈ M`, the graph distance
`G.dist u v` is attained as `S.spanningCoe.dist u v` for some spanning tree `S ∈ 𝒮`. -/
theorem exists_dist_eq_of_isPathCoveringOn {V : Type*} {G : SimpleGraph V} {M : Set V}
    {𝒮 : Set G.Subgraph} (hcov : IsPathCoveringOn G M 𝒮) {u v : V} (hu : u ∈ M) (hv : v ∈ M) :
    ∃ S ∈ 𝒮, S.spanningCoe.dist u v = G.dist u v := by
  have hreach : G.Reachable u v := by
    obtain ⟨S, hS, _⟩ := hcov.2 hu hu Walk.nil Walk.IsPath.nil
    exact ((hcov.1 S hS).spanningCoe_isTree.connected u v).mono (Subgraph.spanningCoe_le S)
  obtain ⟨p, hp, hplen⟩ := hreach.exists_path_of_dist
  obtain ⟨S, hS, hin⟩ := hcov.2 hu hv p hp
  refine ⟨S, hS, le_antisymm ?_ ?_⟩
  · have hle_S : S.spanningCoe.dist u v ≤ p.length := by
      let q : S.spanningCoe.Walk u v :=
        p.transfer S.spanningCoe fun e he ↦ by
          simpa [Subgraph.mem_edgeSet] using hin.2 e he
      have hqlen : q.length = p.length := by simp [q]
      rw [← hqlen]
      exact S.spanningCoe.dist_le q
    exact hle_S.trans hplen.le
  · exact ((hcov.1 S hS).spanningCoe_isTree.connected u v).dist_anti (Subgraph.spanningCoe_le S)

/-- For any path-covering collection `𝒮` on `M` and vertices `u, v ∈ M`, the infimum
`sInf {S.spanningCoe.dist u v | S ∈ 𝒮}` equals `G.dist u v`. -/
theorem iInf_dist_eq_dist_of_isPathCoveringOn {V : Type*} {G : SimpleGraph V} {M : Set V}
    {𝒮 : Set G.Subgraph} (hcov : IsPathCoveringOn G M 𝒮) {u v : V} (hu : u ∈ M) (hv : v ∈ M) :
    sInf {d : ℕ | ∃ S ∈ 𝒮, S.spanningCoe.dist u v = d} = G.dist u v := by
  obtain ⟨S₀, hS₀, hdist₀⟩ := exists_dist_eq_of_isPathCoveringOn hcov hu hv
  apply le_antisymm
  · exact Nat.sInf_le ⟨S₀, hS₀, hdist₀⟩
  · refine le_csInf ⟨G.dist u v, S₀, hS₀, hdist₀⟩ ?_
    rintro d ⟨S, hS, rfl⟩
    exact ((hcov.1 S hS).spanningCoe_isTree.connected u v).dist_anti (Subgraph.spanningCoe_le S)

/-- For any path-covering collection `𝒮` of spanning trees of `G` and all vertices `u, v`,
`sInf {S.spanningCoe.dist u v | S ∈ 𝒮} = G.dist u v`. -/
theorem iInf_dist_eq_dist_of_isPathCovering {V : Type*} {G : SimpleGraph V}
    {𝒮 : Set G.Subgraph} (hcov : IsPathCovering G 𝒮) (u v : V) :
    sInf {d : ℕ | ∃ S ∈ 𝒮, S.spanningCoe.dist u v = d} = G.dist u v :=
  iInf_dist_eq_dist_of_isPathCoveringOn hcov (Set.mem_univ u) (Set.mem_univ v)

/-- For every `n : ℕ`, there exists a permutation `u ∈ S_n` whose distance to `1` in
`pancakeGraph n` equals `(pancakeGraph n).diam`. -/
theorem exists_dist_one_eq_diam_pancakeGraph (n : ℕ) :
    ∃ u : Equiv.Perm (Fin n), (pancakeGraph n).dist u 1 = (pancakeGraph n).diam := by
  obtain ⟨x, y, hxy⟩ := (pancakeGraph n).exists_dist_eq_diam
  refine ⟨x⁻¹ * y, ?_⟩
  rw [dist_comm, ← hxy]
  simpa [mul_inv_cancel_left] using (dist_pancakeGraph_mul_left n x 1 (x⁻¹ * y)).symm

/-- For every `n : ℕ`, `(pancakeGraph (n - 1)).diam ≤ (pancakeGraph n).diam`. -/
theorem diam_pancakeGraph_pred_le (n : ℕ) :
    (pancakeGraph (n - 1)).diam ≤ (pancakeGraph n).diam := by
  cases n with
  | zero => simp
  | succ m => exact diam_pancakeGraph_le_succ m

/-- Monotonicity of pancake graph diameters: `m ≤ n → diam(P_m) ≤ diam(P_n)`. -/
theorem diam_pancakeGraph_mono {m n : ℕ} (h : m ≤ n) :
    (pancakeGraph m).diam ≤ (pancakeGraph n).diam := by
  induction n, h using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => exact ih.trans (diam_pancakeGraph_le_succ k)

end Propositions2To4

end Papers.arxiv_2204_08184
