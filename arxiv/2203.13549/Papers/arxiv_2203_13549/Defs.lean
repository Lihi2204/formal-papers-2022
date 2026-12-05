module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nikolai Karol, "An existence criterion for a cycle such that the vertex set beyond this cycle is
independent", arXiv:2203.13549 (v2), https://arxiv.org/abs/2203.13549. Original paper copyright (c)
2020 Nikolai Karol, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.Combinatorics.SimpleGraph.Operations
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity
import Mathlib.Data.Set.Card
import TauCeti.Combinatorics.SimpleGraph.Connectivity.CommonCycle
import TauCeti.Combinatorics.SimpleGraph.Paths

/-!
# Independent-Complement Cycles, Cycle–Path Decompositions, and Preliminaries

This module introduces the core definitions and preliminary results used in the formalization of
Nikolai Karol's degree criterion for a cycle with independent complement (`arXiv:2203.13549v2`).

## Main declarations

* `HasIndepComplementCycle`: existence of a cycle whose complement vertex set
  is independent, together with definitional/equivalence lemmas, isomorphism invariance,
  edge-addition
  path extraction (`exists_isPath_indepCompl_of_sup_edge`), and maximal counterexample selection
  (`exists_maximal_supergraph_not_hasIndepComplementCycle`).
* `Papers.arxiv_2203_13549.HasCyclePathDecomp`: partition of the vertex set into a cycle of
  prescribed length and a disjoint path, together with support-cardinality lemmas
  (`Walk.IsCycle.ncard_support`, `Walk.IsPath.ncard_support`, `HasCyclePathDecomp.card_eq`).
* `Papers.arxiv_2203_13549.IsVertexConnected.two_le_degree`,
  `Papers.arxiv_2203_13549.IsVertexConnected.two_le_minDegree`,
  `Papers.arxiv_2203_13549.minDegree_mono_of_le`,
  `Papers.arxiv_2203_13549.exists_cycle_of_isVertexConnected_two`: connectivity, degree, and
  cycle-existence helpers for 2-vertex-connected finite graphs.
* `Papers.arxiv_2203_13549.exists_cycle_of_maximal_path`,
  `Papers.arxiv_2203_13549.exists_cycle_length_of_maximal_path`,
  `Papers.arxiv_2203_13549.isHamiltonian_of_hamiltonian_path_deg_sum`: the classical Ore-type
  maximal-path cycle lemma and its Hamiltonian specialization.
* `Papers.arxiv_2203_13549.hasIndepComplementCycle_of_card_lt_six`: resolution of the small-order
  cases `Fintype.card V < 6` for 2-vertex-connected graphs.

## Source correspondence

* Lemma 1 (`publicationeng21.11.tex`, lines 142–143):
  `Papers.arxiv_2203_13549.exists_cycle_of_maximal_path`,
  `Papers.arxiv_2203_13549.exists_cycle_length_of_maximal_path`
* Small-order cases `n < 6` (`publicationeng21.11.tex`, lines 160–171):
  `Papers.arxiv_2203_13549.hasIndepComplementCycle_of_card_lt_six`
* Edge-maximal supergraph reduction (`publicationeng21.11.tex`, lines 173–178):
  `Papers.arxiv_2203_13549.exists_isPath_indepCompl_of_sup_edge`,
  `Papers.arxiv_2203_13549.exists_maximal_supergraph_not_hasIndepComplementCycle`
-/

@[expose] public section

open Finset SimpleGraph

namespace Papers.arxiv_2203_13549

/-! ### Independent sets and support cardinalities -/

/-- Any subsingleton set of vertices is independent in a simple graph. -/
theorem IsIndepSet.of_subsingleton {V : Type*} {G : SimpleGraph V} {s : Set V}
    (hs : s.Subsingleton) : G.IsIndepSet s :=
  fun _ hx _ hy hxy ↦ (hxy (hs hx hy)).elim

/-- The set of vertices in the support of a path has cardinality equal to `p.length + 1`. -/
theorem Walk.IsPath.ncard_support {V : Type*} {G : SimpleGraph V} {u v : V} {p : G.Walk u v}
    (hp : p.IsPath) : ({w : V | w ∈ p.support} : Set V).ncard = p.length + 1 := by
  classical
  have hfin : ({w : V | w ∈ p.support} : Set V).Finite := p.support.finite_toSet
  rw [Set.ncard_eq_toFinset_card _ hfin]
  have hto : hfin.toFinset = p.support.toFinset := by
    ext w
    simp
  rw [hto, List.toFinset_card_of_nodup hp.support_nodup, Walk.length_support]

/-- The set of vertices in the support of a cycle has cardinality equal to `c.length`. -/
theorem Walk.IsCycle.ncard_support {V : Type*} {G : SimpleGraph V} {u : V} {c : G.Walk u u}
    (hc : c.IsCycle) : ({w : V | w ∈ c.support} : Set V).ncard = c.length := by
  classical
  have hset : ({w : V | w ∈ c.support} : Set V) = {w : V | w ∈ c.tail.support} := by
    ext w
    simp only [Set.mem_ofPred_eq]
    rw [← Walk.cons_support_tail hc.not_nil, List.mem_cons]
    refine ⟨fun h ↦ h.elim (fun hw ↦ hw ▸ c.tail.end_mem_support) id, Or.inr⟩
  rw [hset, Walk.IsPath.ncard_support hc.isPath_tail, Walk.length_tail_add_one hc.not_nil]

/-! ### Cycles with independent complement -/

/-- A simple graph `G` satisfies `HasIndepComplementCycle` if it contains a cycle whose complement
vertex set is independent. -/
def HasIndepComplementCycle {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ G.IsIndepSet {v : V | v ∉ c.support}

/-- Definitional expansion of `HasIndepComplementCycle`. -/
theorem hasIndepComplementCycle_def {V : Type*} (G : SimpleGraph V) :
    HasIndepComplementCycle G =
      ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ G.IsIndepSet {v : V | v ∉ c.support} :=
  rfl

/-- Logical characterization of `HasIndepComplementCycle`. -/
@[grind =]
theorem hasIndepComplementCycle_iff {V : Type*} (G : SimpleGraph V) :
    HasIndepComplementCycle G ↔
      ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ G.IsIndepSet {v : V | v ∉ c.support} :=
  Iff.rfl

/-- A cycle on a finite graph covering all but at most one vertex has independent complement. -/
theorem Walk.IsCycle.hasIndepComplementCycle_of_card_sub_one_le_length {V : Type*} [Fintype V]
    {G : SimpleGraph V} {u : V} {c : G.Walk u u} (hc : c.IsCycle)
    (hlen : Fintype.card V - 1 ≤ c.length) : HasIndepComplementCycle G := by
  refine ⟨u, c, hc, IsIndepSet.of_subsingleton ?_⟩
  have hcomp : ({v : V | v ∈ c.support} : Set V)ᶜ = {v : V | v ∉ c.support} := rfl
  have hsum := Set.ncard_add_ncard_compl ({v : V | v ∈ c.support} : Set V)
  rw [hcomp, Walk.IsCycle.ncard_support hc, Nat.card_eq_fintype_card] at hsum
  have hle1 : ({v : V | v ∉ c.support} : Set V).ncard ≤ 1 := by omega
  exact Set.ncard_le_one_iff_subsingleton.mp hle1

/-- Every Hamiltonian finite graph on at least three vertices contains a cycle with independent
complement. -/
theorem IsHamiltonian.hasIndepComplementCycle {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hcard : 3 ≤ Fintype.card V) (hH : G.IsHamiltonian) :
    HasIndepComplementCycle G := by
  obtain ⟨u, c, hc⟩ := hH (by omega)
  exact Walk.IsCycle.hasIndepComplementCycle_of_card_sub_one_le_length hc.isCycle
    (by rw [hc.length_eq]; omega)

private lemma hasIndepComplementCycle_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) (hG : HasIndepComplementCycle G) : HasIndepComplementCycle H := by
  obtain ⟨u, c, hc, hind⟩ := hG
  refine ⟨f u, c.map f.toHom, hc.map f.injective, ?_⟩
  intro x hx y hy hxy hadj
  have hx' : f.symm x ∉ c.support := by
    intro hmem
    apply hx
    rw [Walk.support_map, List.mem_map]
    exact ⟨f.symm x, hmem, f.apply_symm_apply x⟩
  have hy' : f.symm y ∉ c.support := by
    intro hmem
    apply hy
    rw [Walk.support_map, List.mem_map]
    exact ⟨f.symm y, hmem, f.apply_symm_apply y⟩
  exact hind hx' hy' (fun h ↦ hxy (f.symm.injective h)) (f.symm.map_rel_iff.mpr hadj)

/-- Existence of a cycle with independent complement is invariant under graph isomorphism. -/
theorem Iso.hasIndepComplementCycle_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : HasIndepComplementCycle G ↔ HasIndepComplementCycle H :=
  ⟨hasIndepComplementCycle_of_iso e, hasIndepComplementCycle_of_iso e.symm⟩

private lemma edges_subset_of_notMem_edge {V : Type*} {G : SimpleGraph V} {u v x y : V}
    (p : (G ⊔ edge u v).Walk x y) (he : s(u, v) ∉ p.edges) :
    ∀ e ∈ p.edges, e ∈ G.edgeSet := fun e hep ↦ by
  have hsup := p.edges_subset_edgeSet hep
  induction e using Sym2.ind with
  | h a b =>
    rw [mem_edgeSet, sup_adj, edge_adj] at hsup
    rcases hsup with hab | ⟨(⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), _⟩
    · exact hab
    · exact (he hep).elim
    · rw [Sym2.eq_swap] at hep
      exact (he hep).elim

/-- If `G` has no cycle with independent complement, while adding the edge `{u, v}` creates
one, then `G` contains a path from `u` to `v` whose complement vertex set is independent. -/
theorem exists_isPath_indepCompl_of_sup_edge {V : Type*} {G : SimpleGraph V} {u v : V}
    (hG : ¬ HasIndepComplementCycle G)
    (hsup : HasIndepComplementCycle (G ⊔ edge u v)) :
    ∃ p : G.Walk u v, p.IsPath ∧ G.IsIndepSet {w : V | w ∉ p.support} := by
  classical
  obtain ⟨a, c, hc, hind⟩ := hsup
  have hindG : G.IsIndepSet {w : V | w ∉ c.support} :=
    fun x hx y hy hxy hadj ↦ hind hx hy hxy (Or.inl hadj)
  by_cases he : s(u, v) ∈ c.edges
  · have hv_mem : v ∈ c.support := c.snd_mem_support_of_mem_edges he
    let c' := c.rotate v hv_mem
    have hc' : c'.IsCycle := hc.rotate hv_mem
    have hsupp_rot : ∀ w, w ∈ c'.support ↔ w ∈ c.support :=
      fun w ↦ c.mem_support_rotate_iff v hv_mem
    have he' : s(v, u) ∈ c'.edges := by
      rw [Sym2.eq_swap]
      exact (c.rotate_edges v hv_mem).mem_iff.mpr he
    rcases hc'.isPath_dropLast.eq_snd_or_eq_penultimate_of_start_mem_edges he' with hsnd | hpen
    · have hnd := hc'.edges_nodup
      rw [← c'.cons_tail_eq hc'.not_nil, Walk.edges_cons, List.nodup_cons] at hnd
      have hnotmem : s(u, v) ∉ c'.tail.edges :=
        (by rw [← hsnd, Sym2.eq_swap] : s(u, v) = s(v, c'.snd)) ▸ hnd.1
      let p₀ : (G ⊔ edge u v).Walk u v := c'.tail.copy hsnd.symm rfl
      have htr := edges_subset_of_notMem_edge p₀ (by rwa [Walk.edges_copy])
      refine ⟨p₀.transfer G htr, ?_, ?_⟩
      · exact ((Walk.isPath_def p₀).mpr
          (by simpa [p₀] using hc'.isPath_tail.support_nodup)).transfer htr
      · have hset : {w : V | w ∉ (p₀.transfer G htr).support} = {w : V | w ∉ c.support} := by
          ext w
          simp only [Set.mem_ofPred_eq, Walk.support_transfer, p₀, Walk.support_copy]
          rw [← hsupp_rot w]
          refine not_congr ⟨fun hw ↦ List.mem_of_mem_tail
              (Walk.support_tail_of_not_nil c' hc'.not_nil ▸ hw), fun hw ↦ ?_⟩
          rw [← Walk.cons_support_tail hc'.not_nil, List.mem_cons] at hw
          exact hw.elim (fun h ↦ h ▸ c'.tail.end_mem_support) id
        rwa [hset]
    · have hnd := hc'.edges_nodup
      rw [← c'.concat_dropLast (c'.adj_penultimate hc'.not_nil), Walk.edges_concat,
        List.nodup_concat] at hnd
      have hnotmem : s(u, v) ∉ c'.dropLast.edges :=
        (by rw [← hpen] : s(u, v) = s(c'.penultimate, v)) ▸ hnd.1
      let p₀ : (G ⊔ edge u v).Walk u v := c'.dropLast.reverse.copy hpen.symm rfl
      have htr := edges_subset_of_notMem_edge p₀
        (by rwa [Walk.edges_copy, Walk.edges_reverse, List.mem_reverse])
      refine ⟨p₀.transfer G htr, ?_, ?_⟩
      · exact (Walk.isPath_def p₀ |>.mpr
          (by simpa [p₀] using hc'.isPath_dropLast.reverse.support_nodup)).transfer htr
      · have hset : {w : V | w ∉ (p₀.transfer G htr).support} = {w : V | w ∉ c.support} := by
          ext w
          simp only [Set.mem_ofPred_eq, Walk.support_transfer, p₀, Walk.support_copy,
            Walk.support_reverse, List.mem_reverse]
          rw [← hsupp_rot w]
          refine not_congr ?_
          have hperm := c'.support_tail_perm_support_dropLast
          rw [← hperm.mem_iff]
          refine ⟨fun hw ↦ List.mem_of_mem_tail
              (Walk.support_tail_of_not_nil c' hc'.not_nil ▸ hw), fun hw ↦ ?_⟩
          rw [← Walk.cons_support_tail hc'.not_nil, List.mem_cons] at hw
          exact hw.elim (fun h ↦ h ▸ c'.tail.end_mem_support) id
        rwa [hset]
  · exfalso
    have htr := edges_subset_of_notMem_edge c he
    refine hG ⟨a, c.transfer G htr, hc.transfer htr, ?_⟩
    simpa [Walk.support_transfer] using hindG

/-- Any finite graph without a cycle with independent complement extends to an edge-maximal
supergraph without such a cycle; in this supergraph every pair of non-adjacent distinct vertices
is joined by a path with independent complement. -/
theorem exists_maximal_supergraph_not_hasIndepComplementCycle {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : ¬ HasIndepComplementCycle G) :
    ∃ H : SimpleGraph V, G ≤ H ∧ ¬ HasIndepComplementCycle H ∧
      ∀ u v : V, u ≠ v → ¬ H.Adj u v →
        ∃ p : H.Walk u v, p.IsPath ∧ H.IsIndepSet {w : V | w ∉ p.support} := by
  classical
  have := Fintype.ofFinite V
  let S : Set (SimpleGraph V) := {H | G ≤ H ∧ ¬ HasIndepComplementCycle H}
  have hSfin : S.Finite := Set.toFinite S
  have hSne : hSfin.toFinset.Nonempty := ⟨G, hSfin.mem_toFinset.mpr ⟨le_rfl, hG⟩⟩
  obtain ⟨H, hHS, hHmax⟩ :=
    Finset.exists_max_image hSfin.toFinset (fun K : SimpleGraph V ↦ K.edgeSet.ncard) hSne
  rw [Set.Finite.mem_toFinset] at hHS
  refine ⟨H, hHS.1, hHS.2, fun u v huv hnadj ↦ ?_⟩
  refine exists_isPath_indepCompl_of_sup_edge hHS.2 ?_
  by_contra hnot
  have hmem : H ⊔ edge u v ∈ hSfin.toFinset := by
    rw [Set.Finite.mem_toFinset]
    exact ⟨hHS.1.trans le_sup_left, hnot⟩
  have hle := hHmax (H ⊔ edge u v) hmem
  have hss : H.edgeSet ⊂ (H ⊔ edge u v).edgeSet := by
    refine Set.ssubset_iff_subset_ne.mpr ⟨edgeSet_mono le_sup_left, fun heq ↦ ?_⟩
    have hmem_e : s(u, v) ∈ (H ⊔ edge u v).edgeSet := by
      rw [mem_edgeSet, sup_adj, edge_adj]
      exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, huv⟩
    rw [← heq, mem_edgeSet] at hmem_e
    exact hnadj hmem_e
  have hlt : H.edgeSet.ncard < (H ⊔ edge u v).edgeSet.ncard :=
    Set.ncard_lt_ncard hss (Set.toFinite _)
  omega

/-! ### Cycle–path decompositions -/

/-- A simple graph `G` has a cycle–path decomposition of cycle length `r` if its vertices can be
partitioned into a cycle of length `r` and a vertex-disjoint path. -/
def HasCyclePathDecomp {V : Type*} (G : SimpleGraph V) (r : ℕ) : Prop :=
  ∃ (u : V) (c : G.Walk u u) (a b : V) (h : G.Walk a b),
    c.IsCycle ∧ c.length = r ∧ h.IsPath ∧
      (∀ v, v ∈ c.support → v ∉ h.support) ∧ (∀ v, v ∈ c.support ∨ v ∈ h.support)

/-- Definitional expansion of `HasCyclePathDecomp`. -/
theorem hasCyclePathDecomp_def {V : Type*} (G : SimpleGraph V) (r : ℕ) :
    HasCyclePathDecomp G r =
      ∃ (u : V) (c : G.Walk u u) (a b : V) (h : G.Walk a b),
        c.IsCycle ∧ c.length = r ∧ h.IsPath ∧
          (∀ v, v ∈ c.support → v ∉ h.support) ∧ (∀ v, v ∈ c.support ∨ v ∈ h.support) :=
  rfl

/-- Logical characterization of `HasCyclePathDecomp`. -/
@[grind =]
theorem hasCyclePathDecomp_iff {V : Type*} (G : SimpleGraph V) (r : ℕ) :
    HasCyclePathDecomp G r ↔
      ∃ (u : V) (c : G.Walk u u) (a b : V) (h : G.Walk a b),
        c.IsCycle ∧ c.length = r ∧ h.IsPath ∧
          (∀ v, v ∈ c.support → v ∉ h.support) ∧ (∀ v, v ∈ c.support ∨ v ∈ h.support) :=
  Iff.rfl

/-- If a cycle `c` and a path `h` partition the vertex set of a finite graph, then
`c.length + (h.length + 1) = Fintype.card V`. -/
theorem HasCyclePathDecomp.card_eq {V : Type*} [Fintype V] {G : SimpleGraph V} {u a b : V}
    {c : G.Walk u u} {h : G.Walk a b} (hc : c.IsCycle) (hh : h.IsPath)
    (hdisj : ∀ v, v ∈ c.support → v ∉ h.support)
    (hcover : ∀ v, v ∈ c.support ∨ v ∈ h.support) :
    c.length + (h.length + 1) = Fintype.card V := by
  have hdisj' : Disjoint ({v : V | v ∈ c.support} : Set V) {v : V | v ∈ h.support} :=
    Set.disjoint_left.mpr hdisj
  have hunion : ({v : V | v ∈ c.support} : Set V) ∪ {v : V | v ∈ h.support} = Set.univ := by
    ext v
    simp [hcover v]
  have hnc := Set.ncard_union_eq hdisj' (Set.toFinite _) (Set.toFinite _)
  rw [hunion, Set.ncard_univ, Nat.card_eq_fintype_card,
    Walk.IsCycle.ncard_support hc, Walk.IsPath.ncard_support hh] at hnc
  exact hnc.symm

/-! ### Connectivity and degree helpers -/

/-- Every vertex in a 2-vertex-connected finite graph has degree at least `2`. -/
theorem IsVertexConnected.two_le_degree {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.IsVertexConnected 2) (v : V) : 2 ≤ G.degree v := by
  have hcard : 3 ≤ Fintype.card V := by
    have h := hconn.add_one_le_natCard
    rw [Nat.card_eq_fintype_card] at h
    exact h
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hedge : (2 : ℕ∞) ≤ G.edgeConnectivity :=
    isEdgeConnected_iff_le_edgeConnectivity.mp hconn.isEdgeConnected
  have hdeg : (2 : ℕ∞) ≤ G.degree v := hedge.trans (G.edgeConnectivity_le_degree v)
  exact_mod_cast hdeg

/-- Every 2-vertex-connected finite graph has minimum degree at least `2`. -/
theorem IsVertexConnected.two_le_minDegree {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.IsVertexConnected 2) : 2 ≤ G.minDegree := by
  have : Nonempty V := hconn.nonempty
  exact G.le_minDegree_of_forall_le_degree 2 fun v ↦ IsVertexConnected.two_le_degree hconn v

/-- Minimum degree is monotone under subgraph inclusion on a finite vertex type. -/
theorem minDegree_mono_of_le {V : Type*} [Fintype V] {G H : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (hle : G ≤ H) : G.minDegree ≤ H.minDegree :=
  G.minDegree_le_minDegree hle

/-- Every 2-vertex-connected finite graph contains a cycle. -/
theorem exists_cycle_of_isVertexConnected_two {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.IsVertexConnected 2) : ∃ (u : V) (c : G.Walk u u), c.IsCycle := by
  have := Fintype.ofFinite V
  have hcard : 3 ≤ Fintype.card V := by
    have h := hconn.add_one_le_natCard
    rw [Nat.card_eq_fintype_card] at h
    exact h
  have hlt : 1 < Fintype.card V := by omega
  obtain ⟨u, v, huv⟩ := Fintype.one_lt_card_iff.mp hlt
  obtain ⟨c, hc, -⟩ := hconn.exists_isCycle_mem_support huv
  exact ⟨u, c, hc⟩

/-! ### Lemma 1: Cycles from maximal paths -/

/-- Classical Ore-type cycle construction: if `p : G.Walk u v` is a path of length at least `2`
(`2 < p.support.length`) such that every neighbor of `u` and every neighbor of `v` lies on `p`
and `p.support.length ≤ G.degree u + G.degree v`, then `G` contains a cycle on the exact vertex
set of `p`. -/
private theorem exists_cycle_of_path_neighbors_subset {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u v : V} {p : G.Walk u v} (hp : p.IsPath)
    (hm : 2 < p.support.length)
    (hu_sub : ∀ w, G.Adj u w → w ∈ p.support)
    (hv_sub : ∀ w, G.Adj v w → w ∈ p.support)
    (hdeg : p.support.length ≤ G.degree u + G.degree v) :
    ∃ c : G.Walk u u, c.IsCycle ∧ c.length = p.support.length ∧
      ∀ x, x ∈ c.support ↔ x ∈ p.support := by
  classical
  have hlen_supp : p.support.length = p.length + 1 := Walk.length_support p
  let m := p.length
  have hm_ge2 : 2 ≤ m := by omega
  let A : Finset (Fin m) := univ.filter fun i ↦ G.Adj u (p.getVert (i.val + 1))
  let B : Finset (Fin m) := univ.filter fun i ↦ G.Adj (p.getVert i.val) v
  have hcardA : G.degree u = #A := by
    rw [← card_neighborFinset_eq_degree]
    symm
    refine Finset.card_bij (fun i _ ↦ p.getVert (i.val + 1))
      (fun i hi ↦ by rw [mem_neighborFinset]; exact (mem_filter.mp hi).2)
      (fun i _ j _ hij ↦ ?_) fun w hw ↦ ?_
    · have h1 : i.val + 1 ∈ {k | k ≤ p.length} := by dsimp; omega
      have h2 : j.val + 1 ∈ {k | k ≤ p.length} := by dsimp; omega
      exact Fin.ext (by have := hp.getVert_injOn h1 h2 hij; omega)
    · rw [mem_neighborFinset] at hw
      obtain ⟨k, rfl, hk⟩ := Walk.mem_support_iff_exists_getVert.mp (hu_sub w hw)
      have hk0 : k ≠ 0 := by
        rintro rfl
        exact G.irrefl (Walk.getVert_zero p ▸ hw)
      have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
      exact ⟨⟨k - 1, by omega⟩,
        mem_filter.mpr ⟨mem_univ _, by simpa [Nat.sub_add_cancel hk1] using hw⟩,
        by simp [Nat.sub_add_cancel hk1]⟩
  have hcardB : G.degree v = #B := by
    rw [← card_neighborFinset_eq_degree]
    symm
    refine Finset.card_bij (fun i _ ↦ p.getVert i.val)
      (fun i hi ↦ by rw [mem_neighborFinset]; exact ((mem_filter.mp hi).2).symm)
      (fun i _ j _ hij ↦ Fin.ext (hp.getVert_injOn i.isLt.le j.isLt.le hij)) fun w hw ↦ ?_
    rw [mem_neighborFinset] at hw
    obtain ⟨k, rfl, hk⟩ := Walk.mem_support_iff_exists_getVert.mp (hv_sub w hw)
    have hk_lt : k < m := by
      rcases hk.eq_or_lt with rfl | hlt
      · rw [Walk.getVert_length] at hw
        exact (G.irrefl hw).elim
      · exact hlt
    exact ⟨⟨k, hk_lt⟩, mem_filter.mpr ⟨mem_univ _, hw.symm⟩, rfl⟩
  have hinter_pos : 0 < #(A ∩ B) := by
    have hunion : #(A ∪ B) ≤ m := (card_le_univ (A ∪ B)).trans_eq (Fintype.card_fin m)
    have hsum := card_union_add_card_inter A B
    omega
  obtain ⟨i, hiAB⟩ := Finset.card_pos.mp hinter_pos
  rw [mem_inter, mem_filter, mem_filter] at hiAB
  have hi_le : i.val ≤ p.length := i.isLt.le
  have hip1_le : i.val + 1 ≤ p.length := i.isLt
  have hdisj : (p.take i.val).support.Disjoint (p.drop (i.val + 1)).support := by
    have hnd := hp.support_nodup
    rw [← List.take_append_drop (i.val + 1) p.support, List.nodup_append'] at hnd
    intro w hwP hwQ
    rw [Walk.support_take] at hwP
    rw [Walk.drop_support_eq_support_drop_min, Nat.min_eq_left hip1_le] at hwQ
    exact hnd.2.2 hwP hwQ
  have hne_sym : s(u, p.getVert (i.val + 1)) ≠ s(v, p.getVert i.val) := fun hsym ↦ by
    rcases Sym2.eq_iff.mp hsym with ⟨huv_eq, _⟩ | ⟨hu_eq, hv_eq⟩
    · have hu0 : p.getVert 0 = p.getVert p.length := by simpa using huv_eq
      have := hp.getVert_injOn (Nat.zero_le p.length) (Nat.le_refl p.length) hu0
      omega
    · have := (hp.getVert_eq_start_iff hi_le).mp hu_eq.symm
      have := (hp.getVert_eq_end_iff hip1_le).mp hv_eq
      omega
  let cyc : G.Walk u u := Walk.cons hiAB.1.2
    ((p.drop (i.val + 1)).append (Walk.cons hiAB.2.2.symm (p.take i.val).reverse))
  have hcyc : cyc.IsCycle :=
    (hp.take i.val).isCycle_cons_append_cons_reverse (hp.drop (i.val + 1)) hdisj
      hiAB.1.2 hiAB.2.2.symm hne_sym
  have hcyc_len : cyc.length = p.support.length := by
    simp only [cyc, Walk.length_cons, Walk.length_append, Walk.length_reverse,
      Walk.take_length, Walk.drop_length]
    have : i.val ⊓ p.length = i.val := Nat.min_eq_left hi_le
    omega
  refine ⟨cyc, hcyc, hcyc_len, fun x ↦ ?_⟩
  have hpart : p.support = (p.take i.val).support ++ (p.drop (i.val + 1)).support := by
    rw [Walk.support_take, Walk.drop_support_eq_support_drop_min, Nat.min_eq_left hip1_le,
      List.take_append_drop]
  simp only [cyc, Walk.support_cons, Walk.mem_support_append_iff, Walk.support_reverse,
    List.mem_cons, List.mem_reverse, hpart, List.mem_append]
  constructor
  · rintro (rfl | hx | rfl | hx)
    · exact Or.inl (p.take i.val).start_mem_support
    · exact Or.inr hx
    · exact Or.inr (p.drop (i.val + 1)).end_mem_support
    · exact Or.inl hx
  · rintro (hx | hx)
    · exact Or.inr (Or.inr (Or.inr hx))
    · exact Or.inr (Or.inl hx)

/-- If `p : G.Walk u v` is a maximum-length path in a finite simple graph `G` with
`2 < p.support.length` and `p.support.length ≤ G.degree u + G.degree v`, then `G` contains a cycle
of length `p.support.length` passing through the exact same vertices as `p`. -/
theorem exists_cycle_of_maximal_path {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u v : V} {p : G.Walk u v} (hp : p.IsPath)
    (hm : 2 < p.support.length)
    (hmax : ∀ (x y : V) (q : G.Walk x y), q.IsPath → q.length ≤ p.length)
    (hdeg : p.support.length ≤ G.degree u + G.degree v) :
    ∃ c : G.Walk u u, c.IsCycle ∧ c.length = p.support.length ∧
      ∀ x, x ∈ c.support ↔ x ∈ p.support := by
  refine exists_cycle_of_path_neighbors_subset hp hm ?_ ?_ hdeg
  · intro w hw
    by_contra hnot
    have hq : (Walk.cons hw.symm p).IsPath := hp.cons hnot
    have hle := hmax w v (Walk.cons hw.symm p) hq
    simp only [Walk.length_cons] at hle
    omega
  · intro w hw
    by_contra hnot
    have hq : (p.concat hw).IsPath := hp.concat hnot hw
    have hle := hmax u w (p.concat hw) hq
    simp only [Walk.length_concat] at hle
    omega

/-- If `p : G.Walk u v` is a maximum-length path in a finite simple graph `G` with
`2 < p.support.length` and `p.support.length ≤ G.degree u + G.degree v`, then `G` contains a cycle
of length `p.support.length`. -/
theorem exists_cycle_length_of_maximal_path {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u v : V} {p : G.Walk u v} (hp : p.IsPath)
    (hm : 2 < p.support.length)
    (hmax : ∀ (x y : V) (q : G.Walk x y), q.IsPath → q.length ≤ p.length)
    (hdeg : p.support.length ≤ G.degree u + G.degree v) :
    ∃ (w : V) (c : G.Walk w w), c.IsCycle ∧ c.length = p.support.length := by
  obtain ⟨c, hc, hlen, -⟩ := exists_cycle_of_maximal_path hp hm hmax hdeg
  exact ⟨u, c, hc, hlen⟩

/-- If `G` on at least three vertices has a spanning path `p : G.Walk u v` whose endpoint degrees
sum to at least `Fintype.card V`, then `G` has a spanning cycle of length `Fintype.card V`. -/
theorem isHamiltonian_of_hamiltonian_path_deg_sum {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u v : V} {p : G.Walk u v} (hcard : 3 ≤ Fintype.card V)
    (hp : p.IsPath) (hspan : ∀ x, x ∈ p.support)
    (hdeg : Fintype.card V ≤ G.degree u + G.degree v) :
    ∃ c : G.Walk u u, c.IsCycle ∧ c.length = Fintype.card V ∧ ∀ x, x ∈ c.support := by
  have hlen : p.support.length = Fintype.card V := by
    have hset : ({w : V | w ∈ p.support} : Set V) = Set.univ :=
      Set.eq_univ_iff_forall.mpr hspan
    have hnc := Walk.IsPath.ncard_support hp
    rw [hset, Set.ncard_univ, Nat.card_eq_fintype_card, ← Walk.length_support] at hnc
    exact hnc.symm
  obtain ⟨c, hc, hclen, hcsupp⟩ := exists_cycle_of_path_neighbors_subset hp (by omega)
    (fun w _ ↦ hspan w) (fun w _ ↦ hspan w) (by omega)
  exact ⟨c, hc, by omega, fun x ↦ (hcsupp x).mpr (hspan x)⟩

/-! ### Small-order cases `n < 6` -/

/-- Auxiliary 4- or 5-cycle construction in a 5-vertex graph with a triangle `r₁, r₂, r₃`, an
outside edge `r₄r₅`, an edge `r₁r₄`, and an edge from `{r₂, r₃}` to `{r₄, r₅}`. -/
private lemma hasIndepComplementCycle_of_triangle_and_edge {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hcard : Fintype.card V = 5)
    {r₁ r₂ r₃ r₄ r₅ : V}
    (h12 : G.Adj r₁ r₂) (h23 : G.Adj r₂ r₃) (h31 : G.Adj r₃ r₁)
    (h45 : G.Adj r₄ r₅) (h14 : G.Adj r₁ r₄)
    (h14ne : r₁ ≠ r₄) (h15ne : r₁ ≠ r₅) (h24ne : r₂ ≠ r₄) (h25ne : r₂ ≠ r₅)
    (h34ne : r₃ ≠ r₄) (h35ne : r₃ ≠ r₅)
    (hcross : G.Adj r₂ r₄ ∨ G.Adj r₂ r₅) :
    HasIndepComplementCycle G := by
  have h12ne : r₁ ≠ r₂ := h12.ne
  have h23ne : r₂ ≠ r₃ := h23.ne
  have h31ne : r₃ ≠ r₁ := h31.ne
  have h45ne : r₄ ≠ r₅ := h45.ne
  rcases hcross with h24 | h25
  · let c : G.Walk r₁ r₁ :=
      Walk.cons h14 (Walk.cons h24.symm (Walk.cons h23 (Walk.cons h31 Walk.nil)))
    have hc : c.IsCycle := by
      rw [Walk.cons_isCycle_iff]
      refine ⟨?_, ?_⟩
      · rw [Walk.isPath_def]
        simp [h24ne.symm, h34ne.symm, h14ne.symm, h23ne, h12ne.symm, h31ne]
      · simp [h14ne, h12ne, h14ne.symm, h24ne.symm, h34ne.symm, h31ne.symm]
    exact Walk.IsCycle.hasIndepComplementCycle_of_card_sub_one_le_length hc (by simp [c, hcard])
  · let c : G.Walk r₁ r₁ :=
      Walk.cons h14 (Walk.cons h45 (Walk.cons h25.symm (Walk.cons h23 (Walk.cons h31 Walk.nil))))
    have hc : c.IsCycle := by
      rw [Walk.cons_isCycle_iff]
      refine ⟨?_, ?_⟩
      · rw [Walk.isPath_def]
        simp [h45ne, h24ne.symm, h34ne.symm, h14ne.symm, h25ne.symm, h35ne.symm, h15ne.symm,
          h23ne, h12ne.symm, h31ne]
      · simp [h14ne, h15ne, h12ne, h45ne, h14ne.symm, h24ne.symm, h34ne.symm, h31ne.symm]
    exact Walk.IsCycle.hasIndepComplementCycle_of_card_sub_one_le_length hc (by simp [c, hcard])

/-- A walk starting in a set `C` and ending outside `C` crosses `C` along an edge from a vertex
of `C` on the walk to a vertex outside `C`. -/
private lemma exists_cross_edge_of_walk {V : Type*} {G : SimpleGraph V} {C s : Set V}
    {a b : V} (p : G.Walk a b) (ha : a ∈ C) (hb : b ∉ C) (hp : ∀ w ∈ p.support, w ∉ s) :
    ∃ x ∈ C, ∃ y, y ∉ C ∧ x ∉ s ∧ G.Adj x y := by
  induction p with
  | nil => exact (hb ha).elim
  | @cons x y z hxy q ih =>
    by_cases hy : y ∈ C
    · exact ih hy hb (fun w hw ↦ hp w (List.mem_cons_of_mem _ hw))
    · exact ⟨x, ha, y, hy, hp x List.mem_cons_self, hxy⟩

/-- Every 2-vertex-connected finite graph on fewer than `6` vertices contains a cycle whose
complement vertex set is independent. -/
theorem hasIndepComplementCycle_of_card_lt_six {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.IsVertexConnected 2) (hcard : Fintype.card V < 6) :
    HasIndepComplementCycle G := by
  classical
  have hcard_ge : 3 ≤ Fintype.card V := by
    have h := hconn.add_one_le_natCard
    rw [Nat.card_eq_fintype_card] at h
    exact h
  obtain ⟨r₁, c, hc⟩ := exists_cycle_of_isVertexConnected_two hconn
  have hclen_ge3 : 3 ≤ c.length := hc.three_le_length
  by_cases hlong : Fintype.card V - 1 ≤ c.length
  · exact Walk.IsCycle.hasIndepComplementCycle_of_card_sub_one_le_length hc hlong
  have hcard5 : Fintype.card V = 5 := by omega
  have hclen3 : c.length = 3 := by omega
  -- Extract the three vertices of the triangle `c`
  cases hce : c with
  | nil => simp [hce] at hclen3
  | @cons _ r₂ _ h12 w₁ =>
    cases hw₁ : w₁ with
    | nil => simp [hce, hw₁] at hclen3
    | @cons _ r₃ _ h23 w₂ =>
      cases hw₂ : w₂ with
      | nil => simp [hce, hw₁, hw₂] at hclen3
      | @cons _ u' _ h31 w₃ =>
        cases hw₃ : w₃ with
        | cons _ _ => simp [hce, hw₁, hw₂, hw₃] at hclen3
        | nil =>
          have hsupp_c : c.support = [r₁, r₂, r₃, r₁] := by
            rw [hce, hw₁, hw₂, hw₃]
            rfl
          have hmem_c : ∀ x, x ∈ c.support ↔ x = r₁ ∨ x = r₂ ∨ x = r₃ := by
            intro x
            rw [hsupp_c]
            simp [or_left_comm, or_comm]
          -- Find the two vertices outside `c`
          have hcompl_card : ({v : V | v ∉ c.support} : Set V).ncard = 2 := by
            have hsum := Set.ncard_add_ncard_compl ({v : V | v ∈ c.support} : Set V)
            have hcomp : ({v : V | v ∈ c.support} : Set V)ᶜ = {v : V | v ∉ c.support} := rfl
            rw [hcomp, Walk.IsCycle.ncard_support hc, Nat.card_eq_fintype_card, hcard5,
              hclen3] at hsum
            omega
          obtain ⟨r₄, r₅, h45ne, hcompl_eq⟩ := Set.ncard_eq_two.mp hcompl_card
          have hr₄_out : r₄ ∉ c.support := by
            have : r₄ ∈ ({v : V | v ∉ c.support} : Set V) := by rw [hcompl_eq]; simp
            exact this
          have hr₅_out : r₅ ∉ c.support := by
            have : r₅ ∈ ({v : V | v ∉ c.support} : Set V) := by rw [hcompl_eq]; simp
            exact this
          by_cases h45 : G.Adj r₄ r₅
          · have hnot_eq : ∀ {x y}, x ∈ c.support → y ∉ c.support → x ≠ y :=
              fun hx hy h ↦ hy (h ▸ hx)
            have h14ne : r₁ ≠ r₄ := hnot_eq (by rw [hmem_c]; exact Or.inl rfl) hr₄_out
            have h15ne : r₁ ≠ r₅ := hnot_eq (by rw [hmem_c]; exact Or.inl rfl) hr₅_out
            have h24ne : r₂ ≠ r₄ := hnot_eq (by rw [hmem_c]; exact Or.inr (Or.inl rfl)) hr₄_out
            have h25ne : r₂ ≠ r₅ := hnot_eq (by rw [hmem_c]; exact Or.inr (Or.inl rfl)) hr₅_out
            have h34ne : r₃ ≠ r₄ := hnot_eq (by rw [hmem_c]; exact Or.inr (Or.inr rfl)) hr₄_out
            have h35ne : r₃ ≠ r₅ := hnot_eq (by rw [hmem_c]; exact Or.inr (Or.inr rfl)) hr₅_out
            have hmem_out : ∀ x, x ∉ c.support → x = r₄ ∨ x = r₅ := by
              intro x hx
              have : x ∈ ({r₄, r₅} : Set V) := by rw [← hcompl_eq]; exact hx
              exact this
            have hex_cross : ∀ (s : Set V), s.encard < 2 →
                ∀ a, a ∈ c.support → a ∉ s → r₄ ∉ s →
                  ∃ x ∈ c.support, x ∉ s ∧ (G.Adj x r₄ ∨ G.Adj x r₅) := by
              intro s hs a ha has hr4s
              obtain ⟨p, hp⟩ := isVertexReachable_iff_exists_walk.mp
                (hconn.isVertexReachable a r₄) hs has hr4s
              obtain ⟨x, hx, y, hy, hxs, hxy⟩ :=
                exists_cross_edge_of_walk (C := {v : V | v ∈ c.support}) p ha hr₄_out hp
              refine ⟨x, hx, hxs, ?_⟩
              rcases hmem_out y hy with rfl | rfl
              · exact Or.inl hxy
              · exact Or.inr hxy
            -- First edge from `c` to `{r₄, r₅}` (deleting nothing).
            obtain ⟨x₀, hx₀c, -, hx₀adj⟩ := hex_cross ∅ (by simp) r₁
              (by rw [hmem_c]; exact Or.inl rfl) (by simp) (by simp)
            -- Second edge from `c \ {x₀}` to `{r₄, r₅}` (deleting `{x₀}`).
            have hex_other : ∃ y₀ ∈ c.support, y₀ ≠ x₀ := by
              rcases (hmem_c x₀).mp hx₀c with rfl | rfl | rfl
              · exact ⟨r₂, (hmem_c r₂).mpr (Or.inr (Or.inl rfl)), h12.ne'⟩
              · exact ⟨r₁, (hmem_c r₁).mpr (Or.inl rfl), h12.ne⟩
              · exact ⟨r₁, (hmem_c r₁).mpr (Or.inl rfl), h31.ne'⟩
            obtain ⟨a₀, ha₀c, ha₀ne⟩ := hex_other
            have hr4_ne_x0 : r₄ ≠ x₀ := fun h ↦ hr₄_out (h ▸ hx₀c)
            obtain ⟨y₀, hy₀c, hy₀ne, hy₀adj⟩ := hex_cross {x₀} (by simp) a₀ ha₀c ha₀ne hr4_ne_x0
            have hy₀ne' : y₀ ≠ x₀ := hy₀ne
            -- Case split on the pair `(x₀, y₀)` of distinct triangle vertices and on `{r₄, r₅}`.
            rcases (hmem_c x₀).mp hx₀c with rfl | rfl | rfl <;>
              rcases (hmem_c y₀).mp hy₀c with rfl | rfl | rfl
            · exact (hy₀ne' rfl).elim
            · rcases hx₀adj with h14 | h15
              · exact hasIndepComplementCycle_of_triangle_and_edge hcard5 h12 h23 h31 h45 h14
                  h14ne h15ne h24ne h25ne h34ne h35ne hy₀adj
              · exact hasIndepComplementCycle_of_triangle_and_edge hcard5 h12 h23 h31 h45.symm h15
                  h15ne h14ne h25ne h24ne h35ne h34ne hy₀adj.symm
            · rcases hx₀adj with h14 | h15
              · exact hasIndepComplementCycle_of_triangle_and_edge hcard5 h31.symm h23.symm h12.symm
                  h45 h14 h14ne h15ne h34ne h35ne h24ne h25ne hy₀adj
              · exact hasIndepComplementCycle_of_triangle_and_edge hcard5 h31.symm h23.symm h12.symm
                  h45.symm h15 h15ne h14ne h35ne h34ne h25ne h24ne hy₀adj.symm
            · rcases hx₀adj with h24 | h25
              · exact hasIndepComplementCycle_of_triangle_and_edge hcard5 h12.symm h31.symm h23.symm
                  h45 h24 h24ne h25ne h14ne h15ne h34ne h35ne hy₀adj
              · exact hasIndepComplementCycle_of_triangle_and_edge hcard5 h12.symm h31.symm h23.symm
                  h45.symm h25 h25ne h24ne h15ne h14ne h35ne h34ne hy₀adj.symm
            · exact (hy₀ne' rfl).elim
            · rcases hx₀adj with h24 | h25
              · exact hasIndepComplementCycle_of_triangle_and_edge hcard5 h23 h31 h12 h45 h24
                  h24ne h25ne h34ne h35ne h14ne h15ne hy₀adj
              · exact hasIndepComplementCycle_of_triangle_and_edge hcard5 h23 h31 h12 h45.symm h25
                  h25ne h24ne h35ne h34ne h15ne h14ne hy₀adj.symm
            · rcases hx₀adj with h34 | h35
              · exact hasIndepComplementCycle_of_triangle_and_edge hcard5 h31 h12 h23 h45 h34
                  h34ne h35ne h14ne h15ne h24ne h25ne hy₀adj
              · exact hasIndepComplementCycle_of_triangle_and_edge hcard5 h31 h12 h23 h45.symm h35
                  h35ne h34ne h15ne h14ne h25ne h24ne hy₀adj.symm
            · rcases hx₀adj with h34 | h35
              · exact hasIndepComplementCycle_of_triangle_and_edge hcard5 h23.symm h12.symm h31.symm
                  h45 h34 h34ne h35ne h24ne h25ne h14ne h15ne hy₀adj
              · exact hasIndepComplementCycle_of_triangle_and_edge hcard5 h23.symm h12.symm h31.symm
                  h45.symm h35 h35ne h34ne h25ne h24ne h15ne h14ne hy₀adj.symm
            · exact (hy₀ne' rfl).elim
          · refine ⟨r₁, c, hc, ?_⟩
            intro x hx y hy hxy hadj
            have hx' : x ∈ ({r₄, r₅} : Set V) := by rw [← hcompl_eq]; exact hx
            have hy' : y ∈ ({r₄, r₅} : Set V) := by rw [← hcompl_eq]; exact hy
            rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl
            · exact hxy rfl
            · exact h45 hadj
            · exact h45 hadj.symm
            · exact hxy rfl

end Papers.arxiv_2203_13549
