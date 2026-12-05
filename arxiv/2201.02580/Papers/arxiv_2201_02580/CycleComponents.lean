module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan Hessert and Sudipta Mallik,
   "The Inverse of the Incidence Matrix of a Unicyclic Graph", arXiv:2201.02580 (v1),
   https://arxiv.org/abs/2201.02580. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.CycleSpace

import PaperLib.Combinatorics.SimpleGraph.OddGirth

/-!
# Unique Cycle and Edge-Deletion Components of Unicyclic Graphs

This module develops the unique-cycle decomposition and edge-deletion components
`G \ e[C]` and `G \ e(C)` for finite unicyclic graphs, supporting Section 1 and Section 2 of
Ryan Hessert and Sudipta Mallik, *"The Inverse of the Incidence Matrix of a Unicyclic Graph"*
(`arXiv:2201.02580v1`, `main.tex` lines 91–125).

## Main declarations

* `Papers.arxiv_2201_02580.unicyclicCycle`,
  `Papers.arxiv_2201_02580.unicyclicCycle_def`,
  `Papers.arxiv_2201_02580.simpleCycle_eq_unicyclicCycle`,
  `Papers.arxiv_2201_02580.three_le_unicyclicCycle_length`,
  `Papers.arxiv_2201_02580.unicyclicCycleVerts`,
  `Papers.arxiv_2201_02580.unicyclicCycleVerts_def`,
  `Papers.arxiv_2201_02580.mem_unicyclicCycleVerts_iff`,
  `Papers.arxiv_2201_02580.coe_unicyclicCycleVerts`,
  `Papers.arxiv_2201_02580.unicyclicCycleVerts_eq_filter`,
  `Papers.arxiv_2201_02580.mem_unicyclicCycleVerts_of_mem_edges`,
  `Papers.arxiv_2201_02580.unicyclicCycleVerts_nonempty`,
  `Papers.arxiv_2201_02580.mem_support_of_mem_unicyclicCycleVerts`,
  `Papers.arxiv_2201_02580.card_unicyclicCycleVerts_eq_length`,
  `Papers.arxiv_2201_02580.isBipartite_iff_even_unicyclicCycle_length`,
  `Papers.arxiv_2201_02580.not_isBipartite_iff_odd_unicyclicCycle_length`,
  `Papers.arxiv_2201_02580.isBridge_iff_notMem_unicyclicCycle_edges`,
  `Papers.arxiv_2201_02580.unicyclicCycleVerts_reachable_deleteEdges`,
  `Papers.arxiv_2201_02580.unicyclicCycle_chordless`:
  the unique simple cycle `C`, its vertex set, bipartiteness/parity characterizations, and
  bridge/chordlessness laws.
* `Papers.arxiv_2201_02580.cycleCompVerts` (`G \ e[C]`),
  `Papers.arxiv_2201_02580.cycleCompVerts_def`,
  `Papers.arxiv_2201_02580.mem_cycleCompVerts_iff`,
  `Papers.arxiv_2201_02580.nonCycleCompVerts` (`G \ e(C)`),
  `Papers.arxiv_2201_02580.nonCycleCompVerts_def`,
  `Papers.arxiv_2201_02580.mem_nonCycleCompVerts_iff`,
  `Papers.arxiv_2201_02580.nonCycleCompVerts_eq_univ_sdiff`,
  `Papers.arxiv_2201_02580.cycleCompVerts_of_mem`,
  `Papers.arxiv_2201_02580.nonCycleCompVerts_of_mem`,
  `Papers.arxiv_2201_02580.mem_cycleCompVerts_iff_of_notMem`,
  `Papers.arxiv_2201_02580.disjoint_cycleCompVerts_nonCycleCompVerts`,
  `Papers.arxiv_2201_02580.cycleCompVerts_union_nonCycleCompVerts`,
  `Papers.arxiv_2201_02580.card_cycleCompVerts_add_card_nonCycleCompVerts`,
  `Papers.arxiv_2201_02580.unicyclicCycleVerts_subset_cycleCompVerts`,
  `Papers.arxiv_2201_02580.adj_mem_cycleCompVerts_iff_of_ne`,
  `Papers.arxiv_2201_02580.adj_mem_nonCycleCompVerts_iff_of_ne`,
  `Papers.arxiv_2201_02580.endpoints_split_of_notMem`,
  `Papers.arxiv_2201_02580.exists_split_endpoints_of_notMem`,
  `Papers.arxiv_2201_02580.mem_nonCycleCompVerts_of_mem_support`,
  `Papers.arxiv_2201_02580.cycleCompVerts_nonempty`,
  `Papers.arxiv_2201_02580.nonCycleCompVerts_nonempty_of_notMem`,
  `Papers.arxiv_2201_02580.dist_cross_bridge`,
  `Papers.arxiv_2201_02580.reachable_deleteEdges_of_mem_nonCycleCompVerts`,
  `Papers.arxiv_2201_02580.dist_eq_deleteEdges_dist_of_mem_nonCycleCompVerts`:
  edge-deletion components, bridge-splitting identities, and distances across and within
  components.

## Source correspondence

- `main.tex` (Section 2, lines 112–122): definitions of
  $G \setminus e[C]$ (`cycleCompVerts`) and $G \setminus e(C)$ (`nonCycleCompVerts`), together
  with the cycle-parity and bridge-distance properties used throughout Sections 1 and 2.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2201_02580

open SimpleGraph

section WalkHelpers

private lemma exists_mem_edges_of_mem_support {V : Type*} {G : SimpleGraph V} {a b v : V}
    {w : G.Walk a b} (hw : ¬w.Nil) (hv : v ∈ w.support) : ∃ e ∈ w.edges, v ∈ e := by
  induction w with
  | nil => exact (hw .nil).elim
  | @cons x y z hadj q ih =>
    rcases List.mem_cons.mp hv with rfl | hq
    · exact ⟨s(v, y), List.mem_cons_self, Sym2.mem_mk_left v y⟩
    · by_cases hqn : q.Nil
      · cases hqn
        rw [Walk.support_nil, List.mem_singleton] at hq
        subst hq
        exact ⟨s(x, v), List.mem_cons_self, Sym2.mem_mk_right x v⟩
      · obtain ⟨e, he, hve⟩ := ih hqn hq
        exact ⟨e, List.mem_cons_of_mem _ he, hve⟩

end WalkHelpers

/-! ### 1. Unique Cycle and Cycle Vertices -/

section UniqueCycleAndVerts

variable {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]

/-- The unique unoriented simple cycle `C` of a finite unicyclic graph `G`. -/
noncomputable def unicyclicCycle (hU : G.IsUnicyclic) : SimpleCycle G :=
  hU.existsUnique_simpleCycle.choose

/-- Definitional unfolding of `unicyclicCycle`. -/
theorem unicyclicCycle_def (hU : G.IsUnicyclic) :
    unicyclicCycle hU = hU.existsUnique_simpleCycle.choose := by
  unfold unicyclicCycle
  rfl

/-- Every unoriented simple cycle of a unicyclic graph `G` coincides with `unicyclicCycle hU`. -/
theorem simpleCycle_eq_unicyclicCycle (hU : G.IsUnicyclic) (γ : SimpleCycle G) :
    γ = unicyclicCycle hU :=
  hU.existsUnique_simpleCycle.choose_spec.2 γ trivial

/-- The unique cycle of a unicyclic graph has length at least `3`. -/
theorem three_le_unicyclicCycle_length (hU : G.IsUnicyclic) :
    3 ≤ (unicyclicCycle hU).length :=
  (unicyclicCycle hU).three_le_length

/-- The finite set of vertices lying on the unique cycle `unicyclicCycle hU` of a unicyclic
graph `G`. -/
noncomputable def unicyclicCycleVerts (hU : G.IsUnicyclic) : Finset V :=
  (Set.toFinite {v : V | ∃ e ∈ (unicyclicCycle hU).edges, v ∈ e}).toFinset

/-- Definitional unfolding of `unicyclicCycleVerts`. -/
theorem unicyclicCycleVerts_def (hU : G.IsUnicyclic) :
    unicyclicCycleVerts hU =
      (Set.toFinite {v : V | ∃ e ∈ (unicyclicCycle hU).edges, v ∈ e}).toFinset := by
  unfold unicyclicCycleVerts
  rfl

@[simp, grind =]
theorem mem_unicyclicCycleVerts_iff (hU : G.IsUnicyclic) {v : V} :
    v ∈ unicyclicCycleVerts hU ↔ ∃ e ∈ (unicyclicCycle hU).edges, v ∈ e :=
  Set.Finite.mem_toFinset _

@[simp, norm_cast]
theorem coe_unicyclicCycleVerts (hU : G.IsUnicyclic) :
    (unicyclicCycleVerts hU : Set V) = {v : V | ∃ e ∈ (unicyclicCycle hU).edges, v ∈ e} :=
  Set.Finite.coe_toFinset _

/-- Explicit `Finset.filter` representation of `unicyclicCycleVerts hU` when `[DecidableEq V]`
is available. -/
theorem unicyclicCycleVerts_eq_filter [DecidableEq V] (hU : G.IsUnicyclic) :
    unicyclicCycleVerts hU =
      Finset.univ.filter fun v : V ↦ ∃ e ∈ (unicyclicCycle hU).edges, v ∈ e := by
  ext v
  simp

/-- Every endpoint of an edge of `unicyclicCycle hU` belongs to `unicyclicCycleVerts hU`. -/
theorem mem_unicyclicCycleVerts_of_mem_edges (hU : G.IsUnicyclic) {e : Sym2 V} {v : V}
    (he : e ∈ (unicyclicCycle hU).edges) (hv : v ∈ e) :
    v ∈ unicyclicCycleVerts hU :=
  (mem_unicyclicCycleVerts_iff hU).mpr ⟨e, he, hv⟩

/-- The vertex set of the unique cycle of a unicyclic graph is nonempty. -/
theorem unicyclicCycleVerts_nonempty (hU : G.IsUnicyclic) :
    (unicyclicCycleVerts hU).Nonempty := by
  have hlen : 0 < (unicyclicCycle hU).edges.card := by
    rw [← SimpleCycle.length_def]
    have := three_le_unicyclicCycle_length hU
    omega
  obtain ⟨e, he⟩ := Finset.card_pos.mp hlen
  induction e using Sym2.ind with
  | _ a b => exact ⟨a, mem_unicyclicCycleVerts_of_mem_edges hU he (Sym2.mem_mk_left a b)⟩

/-- A vertex belongs to `unicyclicCycleVerts hU` if and only if it lies on the support of any
cycle walk representing `unicyclicCycle hU`. -/
theorem mem_support_of_mem_unicyclicCycleVerts (hU : G.IsUnicyclic) {u v : V}
    {c : G.Walk u u} (hc : c.IsCycle) (hceq : SimpleCycle.ofWalk c hc = unicyclicCycle hU) :
    v ∈ unicyclicCycleVerts hU ↔ v ∈ c.support := by
  rw [mem_unicyclicCycleVerts_iff]
  constructor
  · rintro ⟨e, he, hve⟩
    have hec : e ∈ c.edges := by
      rwa [← hceq, SimpleCycle.mem_edges_ofWalk_iff] at he
    induction e using Sym2.ind with
    | _ a b =>
      rcases Sym2.mem_iff.mp hve with rfl | rfl
      · exact c.fst_mem_support_of_mem_edges hec
      · exact c.snd_mem_support_of_mem_edges hec
  · intro hv
    obtain ⟨e, he, hve⟩ := exists_mem_edges_of_mem_support hc.not_nil hv
    exact ⟨e, by rwa [← hceq, SimpleCycle.mem_edges_ofWalk_iff], hve⟩

/-- The number of vertices on the unique cycle equals the cycle length. -/
theorem card_unicyclicCycleVerts_eq_length (hU : G.IsUnicyclic) :
    (unicyclicCycleVerts hU).card = (unicyclicCycle hU).length := by
  classical
  obtain ⟨u, c, hc, hceq⟩ := (unicyclicCycle hU).exists_ofWalk_eq
  have hmem : ∀ v : V, v ∈ unicyclicCycleVerts hU ↔ v ∈ c.support.tail := by
    intro v
    rw [mem_support_of_mem_unicyclicCycleVerts hU hc hceq]
    constructor
    · intro hv
      have hcons : c.support = u :: c.support.tail := by simp
      rw [hcons, List.mem_cons] at hv
      rcases hv with rfl | hv_tail
      · exact c.end_mem_tail_support hc.not_nil
      · exact hv_tail
    · exact List.mem_of_mem_tail
  have hset : unicyclicCycleVerts hU = c.support.tail.toFinset := by
    ext v
    rw [hmem, List.mem_toFinset]
  rw [hset, List.toFinset_card_of_nodup hc.support_nodup, List.length_tail,
    c.length_support, Nat.add_sub_cancel, ← SimpleCycle.length_ofWalk c hc, hceq]

/-- A finite unicyclic graph is bipartite if and only if its unique cycle has even length. -/
theorem isBipartite_iff_even_unicyclicCycle_length (hU : G.IsUnicyclic) :
    G.IsBipartite ↔ Even (unicyclicCycle hU).length := by
  constructor
  · intro hB
    obtain ⟨u, c, hc, hceq⟩ := (unicyclicCycle hU).exists_ofWalk_eq
    have heven : Even c.length := isBipartite_iff_forall_walk_even.mp hB u c
    rwa [← SimpleCycle.length_ofWalk c hc, hceq] at heven
  · intro heven
    by_contra hnb
    have hodd : Odd (unicyclicCycle hU).length :=
      hU.odd_length_of_not_isBipartite hnb (unicyclicCycle hU)
    exact (Nat.not_odd_iff_even.mpr heven) hodd

/-- A finite unicyclic graph is non-bipartite if and only if its unique cycle has odd length. -/
theorem not_isBipartite_iff_odd_unicyclicCycle_length (hU : G.IsUnicyclic) :
    ¬G.IsBipartite ↔ Odd (unicyclicCycle hU).length := by
  rw [isBipartite_iff_even_unicyclicCycle_length hU, Nat.not_even_iff_odd]

/-- An edge `e ∈ G.edgeSet` of a unicyclic graph `G` is a bridge if and only if `e` does not
belong to the unique cycle `unicyclicCycle hU`. -/
theorem isBridge_iff_notMem_unicyclicCycle_edges (hU : G.IsUnicyclic) {e : Sym2 V}
    (he : e ∈ G.edgeSet) :
    G.IsBridge e ↔ e ∉ (unicyclicCycle hU).edges := by
  rw [isBridge_iff_forall_cycle_notMem he]
  constructor
  · intro hforall hemem
    obtain ⟨u, c, hc, hceq⟩ := (unicyclicCycle hU).exists_ofWalk_eq
    have hec : e ∈ c.edges := by rwa [← hceq, SimpleCycle.mem_edges_ofWalk_iff] at hemem
    exact hforall c hc hec
  · intro hnot u c hc hec
    have heq := simpleCycle_eq_unicyclicCycle hU (SimpleCycle.ofWalk c hc)
    apply hnot
    rw [← heq, SimpleCycle.mem_edges_ofWalk_iff]
    exact hec

/-- Deleting any edge outside `unicyclicCycle hU` leaves all vertices of `unicyclicCycleVerts hU`
mutually reachable. -/
theorem unicyclicCycleVerts_reachable_deleteEdges (hU : G.IsUnicyclic) {e : Sym2 V}
    (he : e ∉ (unicyclicCycle hU).edges) {u v : V}
    (hu : u ∈ unicyclicCycleVerts hU) (hv : v ∈ unicyclicCycleVerts hU) :
    (G.deleteEdges {e}).Reachable u v := by
  obtain ⟨w, c, hc, hceq⟩ := (unicyclicCycle hU).exists_ofWalk_eq
  have hu_supp : u ∈ c.support :=
    (mem_support_of_mem_unicyclicCycleVerts hU hc hceq).mp hu
  have hv_supp : v ∈ c.support :=
    (mem_support_of_mem_unicyclicCycleVerts hU hc hceq).mp hv
  have hnot_c : ∀ e' ∈ c.edges, e' ∉ ({e} : Set (Sym2 V)) := by
    intro e' he' hmem
    rw [Set.mem_singleton_iff] at hmem
    apply he
    rw [← hceq, SimpleCycle.mem_edges_ofWalk_iff]
    exact hmem ▸ he'
  let c' : (G.deleteEdges {e}).Walk w w := c.toDeleteEdges {e} hnot_c
  have hu' : u ∈ c'.support := by simpa [c'] using hu_supp
  have hv' : v ∈ c'.support := by simpa [c'] using hv_supp
  exact Walk.reachable_of_mem_support hu' hv'

/-- The unique cycle of a unicyclic graph is chordless: any edge of `G` whose endpoints both lie
on `unicyclicCycleVerts hU` must belong to `(unicyclicCycle hU).edges`. -/
theorem unicyclicCycle_chordless (hU : G.IsUnicyclic) {u v : V}
    (hu : u ∈ unicyclicCycleVerts hU) (hv : v ∈ unicyclicCycleVerts hU) (hadj : G.Adj u v) :
    s(u, v) ∈ (unicyclicCycle hU).edges := by
  by_contra hnot
  have hreach : (G.deleteEdges {s(u, v)}).Reachable u v :=
    unicyclicCycleVerts_reachable_deleteEdges hU hnot hu hv
  have hnb : ¬G.IsBridge s(u, v) := isBridge_iff.not.mpr (not_not.mpr hreach)
  exact hnb ((isBridge_iff_notMem_unicyclicCycle_edges hU hadj).mpr hnot)

end UniqueCycleAndVerts

/-! ### 2. Edge-Deletion Components (`G \ e[C]` and `G \ e(C)`) -/

section EdgeDeletionComponents

variable {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]

/-- The vertex set of `G \ e[C]`: all vertices when `e` lies on `unicyclicCycle hU`, and the
connected component of `G.deleteEdges {e}` containing the cycle vertices when `e` is not on
`unicyclicCycle hU`. -/
noncomputable def cycleCompVerts (hU : G.IsUnicyclic) (e : Sym2 V) : Finset V :=
  (Set.toFinite {v : V | e ∈ (unicyclicCycle hU).edges ∨
    ∀ u ∈ unicyclicCycleVerts hU, (G.deleteEdges {e}).Reachable u v}).toFinset

/-- Definitional unfolding of `cycleCompVerts`. -/
theorem cycleCompVerts_def (hU : G.IsUnicyclic) (e : Sym2 V) :
    cycleCompVerts hU e =
      (Set.toFinite {v : V | e ∈ (unicyclicCycle hU).edges ∨
        ∀ u ∈ unicyclicCycleVerts hU, (G.deleteEdges {e}).Reachable u v}).toFinset := by
  unfold cycleCompVerts
  rfl

@[simp, grind =]
theorem mem_cycleCompVerts_iff (hU : G.IsUnicyclic) {e : Sym2 V} {v : V} :
    v ∈ cycleCompVerts hU e ↔
      e ∈ (unicyclicCycle hU).edges ∨
        ∀ u ∈ unicyclicCycleVerts hU, (G.deleteEdges {e}).Reachable u v :=
  Set.Finite.mem_toFinset _

/-- The vertex set of `G \ e(C)`: the complement of `cycleCompVerts hU e`. -/
noncomputable def nonCycleCompVerts (hU : G.IsUnicyclic) (e : Sym2 V) : Finset V :=
  (Set.toFinite {v : V | v ∉ cycleCompVerts hU e}).toFinset

/-- Definitional unfolding of `nonCycleCompVerts`. -/
theorem nonCycleCompVerts_def (hU : G.IsUnicyclic) (e : Sym2 V) :
    nonCycleCompVerts hU e = (Set.toFinite {v : V | v ∉ cycleCompVerts hU e}).toFinset := by
  unfold nonCycleCompVerts
  rfl

@[simp, grind =]
theorem mem_nonCycleCompVerts_iff (hU : G.IsUnicyclic) {e : Sym2 V} {v : V} :
    v ∈ nonCycleCompVerts hU e ↔ v ∉ cycleCompVerts hU e :=
  Set.Finite.mem_toFinset _

/-- Complement representation of `nonCycleCompVerts hU e` when `[DecidableEq V]` is
available. -/
theorem nonCycleCompVerts_eq_univ_sdiff [DecidableEq V] (hU : G.IsUnicyclic) (e : Sym2 V) :
    nonCycleCompVerts hU e = Finset.univ \ cycleCompVerts hU e := by
  ext v
  simp

/-- When `e` belongs to `unicyclicCycle hU`, `cycleCompVerts hU e` is all of `Finset.univ`. -/
theorem cycleCompVerts_of_mem (hU : G.IsUnicyclic) {e : Sym2 V}
    (he : e ∈ (unicyclicCycle hU).edges) :
    cycleCompVerts hU e = Finset.univ := by
  ext v
  simp [he]

/-- When `e` belongs to `unicyclicCycle hU`, `nonCycleCompVerts hU e` is empty. -/
theorem nonCycleCompVerts_of_mem (hU : G.IsUnicyclic) {e : Sym2 V}
    (he : e ∈ (unicyclicCycle hU).edges) :
    nonCycleCompVerts hU e = ∅ := by
  ext v
  simp [he]

/-- For an edge `e` outside `unicyclicCycle hU`, a vertex `v` belongs to `cycleCompVerts hU e` if
and only if it is reachable from any cycle vertex `u` in `G.deleteEdges {e}`. -/
theorem mem_cycleCompVerts_iff_of_notMem (hU : G.IsUnicyclic) {e : Sym2 V}
    (he : e ∉ (unicyclicCycle hU).edges) {u : V} (hu : u ∈ unicyclicCycleVerts hU) (v : V) :
    v ∈ cycleCompVerts hU e ↔ (G.deleteEdges {e}).Reachable u v := by
  rw [mem_cycleCompVerts_iff]
  simp only [he, false_or]
  refine ⟨fun h ↦ h u hu, fun huv u' hu' ↦ ?_⟩
  exact (unicyclicCycleVerts_reachable_deleteEdges hU he hu' hu).trans huv

/-- `cycleCompVerts hU e` and `nonCycleCompVerts hU e` are disjoint. -/
theorem disjoint_cycleCompVerts_nonCycleCompVerts (hU : G.IsUnicyclic) (e : Sym2 V) :
    Disjoint (cycleCompVerts hU e) (nonCycleCompVerts hU e) := by
  rw [Finset.disjoint_left]
  intro v hv hnot
  rw [mem_nonCycleCompVerts_iff] at hnot
  exact hnot hv

/-- `cycleCompVerts hU e` and `nonCycleCompVerts hU e` cover `Finset.univ`. -/
theorem cycleCompVerts_union_nonCycleCompVerts [DecidableEq V] (hU : G.IsUnicyclic)
    (e : Sym2 V) :
    cycleCompVerts hU e ∪ nonCycleCompVerts hU e = Finset.univ := by
  ext v
  simp only [Finset.mem_union, mem_nonCycleCompVerts_iff, Finset.mem_univ, iff_true]
  exact em _

/-- The cardinalities of `cycleCompVerts hU e` and `nonCycleCompVerts hU e` sum to `|V|`. -/
theorem card_cycleCompVerts_add_card_nonCycleCompVerts (hU : G.IsUnicyclic) (e : Sym2 V) :
    (cycleCompVerts hU e).card + (nonCycleCompVerts hU e).card = Fintype.card V := by
  classical
  rw [← Finset.card_union_of_disjoint (disjoint_cycleCompVerts_nonCycleCompVerts hU e),
    cycleCompVerts_union_nonCycleCompVerts, Finset.card_univ]

/-- Every vertex on `unicyclicCycle hU` belongs to `cycleCompVerts hU e`. -/
theorem unicyclicCycleVerts_subset_cycleCompVerts (hU : G.IsUnicyclic) (e : Sym2 V) :
    unicyclicCycleVerts hU ⊆ cycleCompVerts hU e := by
  intro v hv
  rw [mem_cycleCompVerts_iff]
  by_cases he : e ∈ (unicyclicCycle hU).edges
  · exact Or.inl he
  · exact Or.inr fun u hu ↦ unicyclicCycleVerts_reachable_deleteEdges hU he hu hv

/-- Adjacent vertices connected by an edge other than `e` agree on membership in
`cycleCompVerts hU e`. -/
theorem adj_mem_cycleCompVerts_iff_of_ne (hU : G.IsUnicyclic) {e : Sym2 V} {u v : V}
    (hadj : G.Adj u v) (hne : s(u, v) ≠ e) :
    u ∈ cycleCompVerts hU e ↔ v ∈ cycleCompVerts hU e := by
  by_cases he : e ∈ (unicyclicCycle hU).edges
  · simp [he]
  · obtain ⟨u₀, hu₀⟩ := unicyclicCycleVerts_nonempty hU
    rw [mem_cycleCompVerts_iff_of_notMem hU he hu₀, mem_cycleCompVerts_iff_of_notMem hU he hu₀]
    have hadj' : (G.deleteEdges {e}).Adj u v := deleteEdges_adj.mpr ⟨hadj, hne⟩
    exact ⟨fun hu ↦ hu.trans hadj'.reachable, fun hv ↦ hv.trans hadj'.symm.reachable⟩

/-- Adjacent vertices connected by an edge other than `e` agree on membership in
`nonCycleCompVerts hU e`. -/
theorem adj_mem_nonCycleCompVerts_iff_of_ne (hU : G.IsUnicyclic) {e : Sym2 V} {u v : V}
    (hadj : G.Adj u v) (hne : s(u, v) ≠ e) :
    u ∈ nonCycleCompVerts hU e ↔ v ∈ nonCycleCompVerts hU e := by
  simp only [mem_nonCycleCompVerts_iff]
  exact not_congr (adj_mem_cycleCompVerts_iff_of_ne hU hadj hne)

/-- Every vertex on the support of a walk in `G.deleteEdges {e}` starting in
`nonCycleCompVerts hU e` remains in `nonCycleCompVerts hU e`. -/
theorem mem_nonCycleCompVerts_of_mem_support (hU : G.IsUnicyclic) {e : Sym2 V}
    {u v : V} (hu : u ∈ nonCycleCompVerts hU e) (p : (G.deleteEdges {e}).Walk u v)
    {x : V} (hx : x ∈ p.support) : x ∈ nonCycleCompVerts hU e := by
  induction p with
  | nil =>
    rw [Walk.support_nil, List.mem_singleton] at hx
    exact hx ▸ hu
  | @cons a b c hadj q ih =>
    rw [Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hxq
    · exact hu
    · have hab := deleteEdges_adj.mp hadj
      exact ih ((adj_mem_nonCycleCompVerts_iff_of_ne hU hab.1 hab.2).mp hu) hxq

/-- Any edge `s(r, s)` of `G` outside `unicyclicCycle hU` separates its endpoints across
`cycleCompVerts hU s(r, s)` and `nonCycleCompVerts hU s(r, s)`. -/
theorem endpoints_split_of_notMem (hU : G.IsUnicyclic) {r s : V}
    (hadj : G.Adj r s) (hnot : s(r, s) ∉ (unicyclicCycle hU).edges) :
    (r ∈ cycleCompVerts hU s(r, s) ∧ s ∈ nonCycleCompVerts hU s(r, s)) ∨
      (r ∈ nonCycleCompVerts hU s(r, s) ∧ s ∈ cycleCompVerts hU s(r, s)) := by
  classical
  obtain ⟨u₀, hu₀⟩ := unicyclicCycleVerts_nonempty hU
  have hbr : G.IsBridge s(r, s) :=
    (isBridge_iff_notMem_unicyclicCycle_edges hU hadj).mpr hnot
  have hnr : ¬(G.deleteEdges {s(r, s)}).Reachable r s := isBridge_iff.mp hbr
  have hor : (G.deleteEdges {s(r, s)}).Reachable u₀ r ∨
      (G.deleteEdges {s(r, s)}).Reachable u₀ s := by
    by_cases hr : (G.deleteEdges {s(r, s)}).Reachable u₀ r
    · exact Or.inl hr
    · obtain ⟨p, hp⟩ := hU.1.exists_isPath u₀ r
      have hedge : s(r, s) ∈ p.edges := p.mem_edges_of_not_reachable_deleteEdges hr
      have hs_supp : s ∈ p.support := p.snd_mem_support_of_mem_edges hedge
      let p₁ : G.Walk u₀ s := p.takeUntil s hs_supp
      have hr_not_supp : r ∉ p₁.support :=
        Walk.endpoint_notMem_support_takeUntil hp hs_supp hadj.ne
      have hedge_not : s(r, s) ∉ p₁.edges := fun hmem ↦
        hr_not_supp (p₁.fst_mem_support_of_mem_edges hmem)
      exact Or.inr ⟨p₁.toDeleteEdge s(r, s) hedge_not⟩
  rcases hor with hr | hs
  · refine Or.inl ⟨(mem_cycleCompVerts_iff_of_notMem hU hnot hu₀ r).mpr hr, ?_⟩
    rw [mem_nonCycleCompVerts_iff, mem_cycleCompVerts_iff_of_notMem hU hnot hu₀ s]
    intro hs
    exact hnr (hr.symm.trans hs)
  · refine Or.inr ⟨?_, (mem_cycleCompVerts_iff_of_notMem hU hnot hu₀ s).mpr hs⟩
    rw [mem_nonCycleCompVerts_iff, mem_cycleCompVerts_iff_of_notMem hU hnot hu₀ r]
    intro hr
    exact hnr (hr.symm.trans hs)

/-- Any edge `e ∈ G.edgeSet` outside `unicyclicCycle hU` can be written as `s(r, s)` with
`r ∈ cycleCompVerts hU e` and `s ∈ nonCycleCompVerts hU e`. -/
theorem exists_split_endpoints_of_notMem (hU : G.IsUnicyclic) {e : Sym2 V}
    (he : e ∈ G.edgeSet) (hnot : e ∉ (unicyclicCycle hU).edges) :
    ∃ r s : V, e = s(r, s) ∧ G.Adj r s ∧
      r ∈ cycleCompVerts hU e ∧ s ∈ nonCycleCompVerts hU e := by
  induction e using Sym2.ind with
  | _ a b =>
    rcases endpoints_split_of_notMem hU he hnot with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact ⟨a, b, rfl, he, ha, hb⟩
    · exact ⟨b, a, Sym2.eq_swap, he.symm, hb, ha⟩

/-- `cycleCompVerts hU e` is nonempty for every `e : Sym2 V`. -/
theorem cycleCompVerts_nonempty (hU : G.IsUnicyclic) (e : Sym2 V) :
    (cycleCompVerts hU e).Nonempty :=
  let ⟨u, hu⟩ := unicyclicCycleVerts_nonempty hU
  ⟨u, unicyclicCycleVerts_subset_cycleCompVerts hU e hu⟩

/-- For any edge `e ∈ G.edgeSet` outside `unicyclicCycle hU`, `nonCycleCompVerts hU e` is
nonempty. -/
theorem nonCycleCompVerts_nonempty_of_notMem (hU : G.IsUnicyclic) {e : Sym2 V}
    (he : e ∈ G.edgeSet) (hnot : e ∉ (unicyclicCycle hU).edges) :
    (nonCycleCompVerts hU e).Nonempty := by
  induction e using Sym2.ind with
  | _ r s =>
    rcases endpoints_split_of_notMem hU he hnot with ⟨_, hs⟩ | ⟨hr, _⟩
    · exact ⟨s, hs⟩
    · exact ⟨r, hr⟩

/-- Distance across a bridge edge `s(r, s)` outside `unicyclicCycle hU`: if `u, r` lie on the
cycle side and `s, v` lie on the non-cycle side, then `G.dist u v = G.dist u r + 1 + G.dist s v`. -/
theorem dist_cross_bridge (hU : G.IsUnicyclic) {r s u v : V}
    (hadj : G.Adj r s)
    (hr : r ∈ cycleCompVerts hU s(r, s)) (hs : s ∈ nonCycleCompVerts hU s(r, s))
    (hu : u ∈ cycleCompVerts hU s(r, s)) (hv : v ∈ nonCycleCompVerts hU s(r, s)) :
    G.dist u v = G.dist u r + 1 + G.dist s v := by
  classical
  have hnot : s(r, s) ∉ (unicyclicCycle hU).edges := fun he ↦ by
    rw [nonCycleCompVerts_of_mem hU he] at hs
    exact Finset.notMem_empty s hs
  have hle : G.dist u v ≤ G.dist u r + 1 + G.dist s v := by
    have h1 : G.dist u v ≤ G.dist u r + G.dist r v := hU.1.dist_triangle
    have h2 : G.dist r v ≤ G.dist r s + G.dist s v := hU.1.dist_triangle
    have hrs : G.dist r s = 1 := dist_eq_one_iff_adj.mpr hadj
    omega
  obtain ⟨u₀, hu₀⟩ := unicyclicCycleVerts_nonempty hU
  have hreach_ur : (G.deleteEdges {s(r, s)}).Reachable u₀ r :=
    (mem_cycleCompVerts_iff_of_notMem hU hnot hu₀ r).mp hr
  have hreach_uu : (G.deleteEdges {s(r, s)}).Reachable u₀ u :=
    (mem_cycleCompVerts_iff_of_notMem hU hnot hu₀ u).mp hu
  have hnot_v : ¬(G.deleteEdges {s(r, s)}).Reachable u₀ v := by
    rw [← mem_cycleCompVerts_iff_of_notMem hU hnot hu₀ v]
    exact (mem_nonCycleCompVerts_iff hU).mp hv
  have hnot_uv : ¬(G.deleteEdges {s(r, s)}).Reachable u v := fun h ↦
    hnot_v (hreach_uu.trans h)
  have hnot_rv : ¬(G.deleteEdges {s(r, s)}).Reachable r v := fun h ↦
    hnot_v (hreach_ur.trans h)
  obtain ⟨p, hp, hplen⟩ := hU.1.exists_path_of_dist u v
  have hed_p : s(r, s) ∈ p.edges := p.mem_edges_of_not_reachable_deleteEdges hnot_uv
  have hr_supp : r ∈ p.support := p.fst_mem_support_of_mem_edges hed_p
  let p₁ : G.Walk u r := p.takeUntil r hr_supp
  let q : G.Walk r v := p.dropUntil r hr_supp
  have hq : q.IsPath := hp.dropUntil hr_supp
  have hed_q : s(r, s) ∈ q.edges := q.mem_edges_of_not_reachable_deleteEdges hnot_rv
  have hs_eq : s = q.snd := hq.eq_snd_of_mem_edges hed_q
  have hrv_ne : r ≠ v := fun heq ↦ hnot_rv (heq ▸ Reachable.rfl)
  have hq_not_nil : ¬q.Nil := Walk.not_nil_of_ne hrv_ne
  have hq_len : q.length = q.tail.length + 1 := (q.length_tail_add_one hq_not_nil).symm
  have hdist_ur : G.dist u r ≤ p₁.length := dist_le p₁
  have hdist_sv : G.dist s v ≤ q.tail.length := by
    rw [hs_eq]
    exact dist_le q.tail
  have hplen_split : p.length = p₁.length + q.length := by
    rw [← Walk.length_append, Walk.take_spec p hr_supp]
  have hge : G.dist u r + 1 + G.dist s v ≤ G.dist u v := by
    rw [← hplen, hplen_split, hq_len]
    omega
  exact le_antisymm hle hge

/-- Any two vertices in `nonCycleCompVerts hU e` remain reachable in `G.deleteEdges {e}`. -/
theorem reachable_deleteEdges_of_mem_nonCycleCompVerts (hU : G.IsUnicyclic) {e : Sym2 V}
    (he : e ∈ G.edgeSet) (hnot : e ∉ (unicyclicCycle hU).edges) {u v : V}
    (hu : u ∈ nonCycleCompVerts hU e) (hv : v ∈ nonCycleCompVerts hU e) :
    (G.deleteEdges {e}).Reachable u v := by
  obtain ⟨r, s, rfl, _, hr, _⟩ := exists_split_endpoints_of_notMem hU he hnot
  obtain ⟨u₀, hu₀⟩ := unicyclicCycleVerts_nonempty hU
  have hreach_r : (G.deleteEdges {s(r, s)}).Reachable u₀ r :=
    (mem_cycleCompVerts_iff_of_notMem hU hnot hu₀ r).mp hr
  have hnot_ur : ¬(G.deleteEdges {s(s, r)}).Reachable u r := by
    rw [Sym2.eq_swap]
    intro h
    have hu_cycle : u ∈ cycleCompVerts hU s(r, s) :=
      (mem_cycleCompVerts_iff_of_notMem hU hnot hu₀ u).mpr (hreach_r.trans h.symm)
    exact (mem_nonCycleCompVerts_iff hU).mp hu hu_cycle
  have hnot_vr : ¬(G.deleteEdges {s(s, r)}).Reachable v r := by
    rw [Sym2.eq_swap]
    intro h
    have hv_cycle : v ∈ cycleCompVerts hU s(r, s) :=
      (mem_cycleCompVerts_iff_of_notMem hU hnot hu₀ v).mpr (hreach_r.trans h.symm)
    exact (mem_nonCycleCompVerts_iff hU).mp hv hv_cycle
  obtain ⟨p, hp⟩ := hU.1.exists_isPath u v
  have hnot_mem : s(r, s) ∉ p.edges := by
    rw [Sym2.eq_swap]
    exact hp.isTrail.notMem_edges_of_not_reachable hnot_ur hnot_vr
  exact ⟨p.toDeleteEdge s(r, s) hnot_mem⟩

/-- For any edge `e` outside `unicyclicCycle hU`, distances between vertices in
`nonCycleCompVerts hU e` are unchanged in `G.deleteEdges {e}`. -/
theorem dist_eq_deleteEdges_dist_of_mem_nonCycleCompVerts (hU : G.IsUnicyclic) {e : Sym2 V}
    (he : e ∈ G.edgeSet) (hnot : e ∉ (unicyclicCycle hU).edges) {u v : V}
    (hu : u ∈ nonCycleCompVerts hU e) (hv : v ∈ nonCycleCompVerts hU e) :
    G.dist u v = (G.deleteEdges {e}).dist u v := by
  have hreach := reachable_deleteEdges_of_mem_nonCycleCompVerts hU he hnot hu hv
  have hle : G.dist u v ≤ (G.deleteEdges {e}).dist u v :=
    hreach.dist_anti (deleteEdges_le {e})
  obtain ⟨r, s, rfl, _, hr, _⟩ := exists_split_endpoints_of_notMem hU he hnot
  obtain ⟨u₀, hu₀⟩ := unicyclicCycleVerts_nonempty hU
  have hreach_r : (G.deleteEdges {s(r, s)}).Reachable u₀ r :=
    (mem_cycleCompVerts_iff_of_notMem hU hnot hu₀ r).mp hr
  have hnot_ur : ¬(G.deleteEdges {s(s, r)}).Reachable u r := by
    rw [Sym2.eq_swap]
    intro h
    exact (mem_nonCycleCompVerts_iff hU).mp hu
      ((mem_cycleCompVerts_iff_of_notMem hU hnot hu₀ u).mpr (hreach_r.trans h.symm))
  have hnot_vr : ¬(G.deleteEdges {s(s, r)}).Reachable v r := by
    rw [Sym2.eq_swap]
    intro h
    exact (mem_nonCycleCompVerts_iff hU).mp hv
      ((mem_cycleCompVerts_iff_of_notMem hU hnot hu₀ v).mpr (hreach_r.trans h.symm))
  obtain ⟨p, hp, hplen⟩ := hU.1.exists_path_of_dist u v
  have hnot_mem : s(r, s) ∉ p.edges := by
    rw [Sym2.eq_swap]
    exact hp.isTrail.notMem_edges_of_not_reachable hnot_ur hnot_vr
  have hge : (G.deleteEdges {s(r, s)}).dist u v ≤ G.dist u v := by
    have hd := dist_le (p.toDeleteEdge s(r, s) hnot_mem)
    rw [Walk.length_transfer, hplen] at hd
    exact hd
  exact le_antisymm hle hge

end EdgeDeletionComponents

end Papers.arxiv_2201_02580
