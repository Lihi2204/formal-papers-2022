module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hortensia Galeana-Sánchez, Carlos
   Vilchis-Alfaro, "Euler dynamic H-trails in edge-colored graphs", arXiv:2207.03623,
   https://arxiv.org/abs/2207.03623. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Combinatorics.SimpleGraph.Tutte
public import PaperLib.Combinatorics.Graph.Eulerian

/-!
# Preliminaries for Euler Dynamic $H$-Trails

This module formalizes the graph-theoretic background used in the study of closed Euler dynamic
$H$-trails (under standard Lean axioms):

1. **Tutte's 1-factor theorem** (`tutte_properSubset`) stated in terms of proper vertex subsets.
2. **Union of disjoint perfect matchings** (`union_perfect_matchings`), decomposing the symmetric
   difference into vertex-disjoint even cycles whose edges alternate between the two matchings.
3. **Complete $k$-partite simple graphs** (`IsCompleteKPartitePartition`, `IsCompleteKPartite`)
   with nonempty independent parts, their equivalence with `SimpleGraph.IsCompleteMultipartite`,
   partition uniqueness up to bijection, and the perfect-matching criterion
   (`completeKPartite_perfectMatching_iff`).
4. **Spanning circuits, supereulerian, and spanning Eulerian multigraphs**
   (`IsSupereulerian`, `IsSpanningEulerian`), together with their relation to
   `Graph.HasEulerianCircuit` (`isSupereulerian_of_isSpanningEulerian`,
   `isSpanningEulerian_iff_hasEulerianCircuit`).

## Main declarations

* `Papers.arxiv_2207_03623.tutte_properSubset`: Tutte's perfect matching criterion over all proper
  subsets of the vertex set.
* `Papers.arxiv_2207_03623.union_perfect_matchings`: decomposition of a finite graph with two
  edge-disjoint perfect matchings into vertex-disjoint alternating even cycles.
* `Papers.arxiv_2207_03623.IsCompleteKPartitePartition`,
  `Papers.arxiv_2207_03623.IsCompleteKPartite`,
  `Papers.arxiv_2207_03623.isCompleteKPartitePartition_def`,
  `Papers.arxiv_2207_03623.isCompleteKPartite_def`,
  `Papers.arxiv_2207_03623.IsCompleteKPartitePartition.nonempty_part`,
  `Papers.arxiv_2207_03623.IsCompleteKPartitePartition.pairwise_disjoint`,
  `Papers.arxiv_2207_03623.IsCompleteKPartitePartition.iUnion_eq_univ`,
  `Papers.arxiv_2207_03623.IsCompleteKPartitePartition.adj_iff`,
  `Papers.arxiv_2207_03623.IsCompleteKPartitePartition.exists_mem`,
  `Papers.arxiv_2207_03623.IsCompleteKPartitePartition.eq_of_mem`,
  `Papers.arxiv_2207_03623.IsCompleteKPartitePartition.existsUnique_mem`,
  `Papers.arxiv_2207_03623.IsCompleteKPartitePartition.adj_iff_ne`,
  `Papers.arxiv_2207_03623.IsCompleteKPartitePartition.not_adj_of_mem`,
  `Papers.arxiv_2207_03623.IsCompleteKPartitePartition.not_adj_iff_exists_mem`,
  `Papers.arxiv_2207_03623.IsCompleteKPartitePartition.connected`,
  `Papers.arxiv_2207_03623.IsCompleteKPartitePartition.isCompleteMultipartite`,
  `Papers.arxiv_2207_03623.IsCompleteKPartite.isCompleteMultipartite`,
  `Papers.arxiv_2207_03623.exists_isCompleteKPartite_of_isCompleteMultipartite`,
  `Papers.arxiv_2207_03623.IsCompleteKPartitePartition.ncard_sum_eq`,
  `Papers.arxiv_2207_03623.IsCompleteKPartitePartition.ncard_compl_eq`,
  `Papers.arxiv_2207_03623.IsCompleteKPartitePartition.exists_equiv`,
  `Papers.arxiv_2207_03623.IsCompleteKPartite.eq_of_isCompleteKPartite`,
  `Papers.arxiv_2207_03623.completeKPartite_perfectMatching_iff`: complete $k$-partite graphs
  and their perfect matching characterization.
* `Papers.arxiv_2207_03623.IsSupereulerian`,
  `Papers.arxiv_2207_03623.IsSpanningEulerian`,
  `Papers.arxiv_2207_03623.isSupereulerian_def`,
  `Papers.arxiv_2207_03623.isSpanningEulerian_def`,
  `Papers.arxiv_2207_03623.isSupereulerian_of_isSpanningEulerian`,
  `Papers.arxiv_2207_03623.isSpanningEulerian_iff_hasEulerianCircuit`: spanning circuits,
  supereulerian, and spanning Eulerian multigraphs.

## Source correspondence

Source file: `main.tex`:

* Section 1 (`\section{Introduction}`, line 52): `IsSupereulerian`, `IsSpanningEulerian`,
  `isSupereulerian_of_isSpanningEulerian`, `isSpanningEulerian_iff_hasEulerianCircuit`.
* Section 2 (`\section{Notation and Terminology}`, line 105):
  `IsCompleteKPartitePartition`, `IsCompleteKPartite`, `IsCompleteKPartite.isCompleteMultipartite`,
  `exists_isCompleteKPartite_of_isCompleteMultipartite`, `IsCompleteKPartitePartition.ncard_sum_eq`,
  `IsCompleteKPartitePartition.exists_equiv`, `IsCompleteKPartite.eq_of_isCompleteKPartite`.
* Section 2 (, line 112): `tutte_properSubset`.
* Section 2 (, line 116): `union_perfect_matchings`.
* Section 3 (Kotzig corollary, Claim 1, lines 925–937): `completeKPartite_perfectMatching_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2207_03623

open scoped Graph Sym2 symmDiff

/-! ### Tutte's Theorem over Proper Subsets -/

section TutteProper

/-- **Tutte's Theorem (Proper-Subset Form)**: a finite simple graph `G` has a perfect matching if
and only if for every proper vertex subset `S ≠ Set.univ`, deleting `S` leaves at most `S.ncard`
odd connected components. -/
theorem tutte_properSubset {V : Type*} [Finite V] (G : SimpleGraph V) :
    (∃ M : G.Subgraph, M.IsPerfectMatching) ↔
      ∀ S : Set V, S ≠ Set.univ →
        ((⊤ : G.Subgraph).deleteVerts S).coe.oddComponents.ncard ≤ S.ncard := by
  rw [SimpleGraph.tutte]
  refine ⟨fun h S _ ↦ not_lt.mp (h S), fun h S ↦ ?_⟩
  rw [SimpleGraph.IsTutteViolator, not_lt]
  by_cases hS : S = Set.univ
  · subst hS
    have : IsEmpty ((⊤ : G.Subgraph).deleteVerts (Set.univ : Set V)).verts :=
      ⟨fun ⟨_, hv⟩ ↦ by simp at hv⟩
    have hemp : ((⊤ : G.Subgraph).deleteVerts (Set.univ : Set V)).coe.oddComponents = ∅ :=
      Set.eq_empty_of_forall_notMem fun c _ ↦ IsEmpty.false c
    simp [hemp]
  · exact h S hS

end TutteProper

/-! ### Union of Edge-Disjoint Perfect Matchings -/

section UnionPerfectMatchings

/-- **Alternating Cycle Decomposition of Two Disjoint Perfect Matchings**: if `M` and `M'` are
edge-disjoint perfect matchings of a finite simple graph `G`, then `V(G)` can be partitioned by the
supports of pairwise vertex-disjoint even cycles whose edges alternate between `M` and `M'`. -/
theorem union_perfect_matchings {V : Type*} [Finite V] (G : SimpleGraph V)
    {M M' : G.Subgraph} (hM : M.IsPerfectMatching) (hM' : M'.IsPerfectMatching)
    (hdisj : Disjoint M.edgeSet M'.edgeSet) :
    ∃ (k : ℕ) (v : Fin k → V) (C : ∀ i, G.Walk (v i) (v i)),
      (∀ i, (C i).IsCycle) ∧
      (∀ i, Even (C i).length) ∧
      (Pairwise fun i j ↦ Disjoint {x | x ∈ (C i).support} {x | x ∈ (C j).support}) ∧
      (∀ x : V, ∃ i, x ∈ (C i).support) ∧
      (∀ i (j : ℕ), j < (C i).length →
        (Even j → s((C i).getVert j, (C i).getVert (j + 1)) ∈ M.edgeSet) ∧
        (Odd j → s((C i).getVert j, (C i).getVert (j + 1)) ∈ M'.edgeSet)) := by
  classical
  let H : SimpleGraph V := M.spanningCoe ∆ M'.spanningCoe
  have hHadjs : ∀ u w : V, H.Adj u w ↔ M.Adj u w ∨ M'.Adj u w := fun u w ↦ by
    simp only [H, symmDiff_def, SimpleGraph.sup_adj, SimpleGraph.sdiff_adj,
      SimpleGraph.Subgraph.spanningCoe_adj]
    constructor
    · rintro (⟨h1, _⟩ | ⟨h2, _⟩)
      exacts [.inl h1, .inr h2]
    · rintro (h1 | h2)
      · exact .inl ⟨h1, fun h2 ↦
          (Set.disjoint_left.mp hdisj) (M.mem_edgeSet.mpr h1) (M'.mem_edgeSet.mpr h2)⟩
      · exact .inr ⟨h2, fun h1 ↦
          (Set.disjoint_left.mp hdisj) (M.mem_edgeSet.mpr h1) (M'.mem_edgeSet.mpr h2)⟩
  have hHG : H ≤ G := fun u w huv ↦ by
    rcases (hHadjs u w).mp huv with h1 | h2
    exacts [M.adj_sub h1, M'.adj_sub h2]
  have hHcyc : H.IsCycles := SimpleGraph.Subgraph.IsPerfectMatching.symmDiff_isCycles hM hM'
  have hHalt : H.IsAlternating M.spanningCoe := hM.isAlternating_symmDiff_left hM'
  have hHne : ∀ x : V, (H.neighborSet x).Nonempty := fun x ↦ by
    obtain ⟨w, hw, -⟩ := SimpleGraph.Subgraph.isPerfectMatching_iff.mp hM x
    exact ⟨w, (hHadjs x w).mpr (.inl hw)⟩
  have hcomp : ∀ c : H.ConnectedComponent, ∃ q : H.Walk c.out c.out,
      q.IsCycle ∧ Even q.length ∧ {x | x ∈ q.support} = c.supp ∧
      ∀ j : ℕ, j < q.length →
        (Even j → s(q.getVert j, q.getVert (j + 1)) ∈ M.edgeSet) ∧
        (Odd j → s(q.getVert j, q.getVert (j + 1)) ∈ M'.edgeSet) := by
    intro c
    obtain ⟨p, hp_cyc, hp_verts⟩ :=
      hHcyc.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp c.out_eq (hHne c.out)
    have hp_supp : {x | x ∈ p.support} = c.supp := by
      simpa [SimpleGraph.Walk.verts_toSubgraph] using hp_verts
    let q : H.Walk c.out c.out := if M.Adj (p.getVert 0) (p.getVert 1) then p else p.reverse
    have hq_cyc : q.IsCycle := by
      dsimp only [q]
      split_ifs
      · exact hp_cyc
      · exact hp_cyc.reverse
    have hq_supp : {x | x ∈ q.support} = c.supp := by
      dsimp only [q]
      split_ifs
      · exact hp_supp
      · rw [← hp_supp]
        ext x
        simp [SimpleGraph.Walk.support_reverse]
    have hq0 : M.Adj (q.getVert 0) (q.getVert 1) := by
      dsimp only [q]
      split_ifs with h0
      · exact h0
      · have hne : p.snd ≠ p.penultimate := hp_cyc.snd_ne_penultimate
        have hadj1 : H.Adj c.out p.snd := p.adj_snd hp_cyc.not_nil
        have hadj2 : H.Adj c.out p.penultimate := (p.adj_penultimate hp_cyc.not_nil).symm
        have hxor := hHalt hne hadj1 hadj2
        simp only [SimpleGraph.Subgraph.spanningCoe_adj] at hxor
        rw [p.getVert_zero] at h0
        simpa [SimpleGraph.Walk.getVert_reverse, SimpleGraph.Walk.snd_reverse] using
          hxor.not_left.mp h0
    have halt : ∀ j : ℕ, j < q.length →
        (Even j → M.Adj (q.getVert j) (q.getVert (j + 1))) ∧
        (Odd j → M'.Adj (q.getVert j) (q.getVert (j + 1))) := by
      intro j
      induction j with
      | zero =>
        intro _
        exact ⟨fun _ ↦ hq0, fun h ↦ absurd h (by decide)⟩
      | succ j ih =>
        intro hj
        have hj' : j < q.length := Nat.lt_of_succ_lt hj
        obtain ⟨ihE, ihO⟩ := ih hj'
        have hne : q.getVert j ≠ q.getVert (j + 2) := by
          simpa using hq_cyc.getVert_sub_one_ne_getVert_add_one (i := j + 1) (le_of_lt hj)
        have hadj1 : H.Adj (q.getVert (j + 1)) (q.getVert j) := (q.adj_getVert_succ hj').symm
        have hadj2 : H.Adj (q.getVert (j + 1)) (q.getVert (j + 2)) := q.adj_getVert_succ hj
        have hxor := hHalt hne hadj1 hadj2
        simp only [SimpleGraph.Subgraph.spanningCoe_adj] at hxor
        constructor
        · intro heven
          have hodd : Odd j := Nat.not_even_iff_odd.mp (Nat.even_add_one.mp heven)
          have hm' : M'.Adj (q.getVert (j + 1)) (q.getVert j) := (ihO hodd).symm
          have hnm : ¬ M.Adj (q.getVert (j + 1)) (q.getVert j) := fun hm ↦
            (Set.disjoint_left.mp hdisj) (M.mem_edgeSet.mpr hm) (M'.mem_edgeSet.mpr hm')
          exact hxor.not_left.mp hnm
        · intro hodd
          have heven : Even j := Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp hodd)
          have hm : M.Adj (q.getVert (j + 1)) (q.getVert j) := (ihE heven).symm
          have hnm : ¬ M.Adj (q.getVert (j + 1)) (q.getVert (j + 2)) := hxor.mp hm
          exact ((hHadjs _ _).mp hadj2).resolve_left hnm
    have hq_even : Even q.length := by
      by_contra hnot
      have hodd : Odd q.length := Nat.not_even_iff_odd.mp hnot
      have hpos : 0 < q.length := lt_of_lt_of_le (by decide) hq_cyc.isCircuit.three_le_length
      have hsub_even : Even (q.length - 1) := by
        obtain ⟨m, hm⟩ := hodd
        rw [hm]
        exact ⟨m, by omega⟩
      have hm_last : M.Adj (q.getVert (q.length - 1)) c.out := by
        have h := (halt (q.length - 1) (Nat.sub_lt hpos zero_lt_one)).1 hsub_even
        rwa [show q.length - 1 + 1 = q.length by omega, q.getVert_length] at h
      have hne : q.snd ≠ q.penultimate := hq_cyc.snd_ne_penultimate
      have hadj1 : H.Adj c.out q.snd := q.adj_snd hq_cyc.not_nil
      have hadj2 : H.Adj c.out q.penultimate := (q.adj_penultimate hq_cyc.not_nil).symm
      have hxor := hHalt hne hadj1 hadj2
      simp only [SimpleGraph.Subgraph.spanningCoe_adj] at hxor
      rw [q.getVert_zero] at hq0
      exact (hxor.mp hq0) hm_last.symm
    refine ⟨q, hq_cyc, hq_even, hq_supp, fun j hj ↦ ?_⟩
    obtain ⟨h1, h2⟩ := halt j hj
    exact ⟨fun he ↦ M.mem_edgeSet.mpr (h1 he), fun ho ↦ M'.mem_edgeSet.mpr (h2 ho)⟩
  have : Fintype H.ConnectedComponent := Fintype.ofFinite _
  let k := Fintype.card H.ConnectedComponent
  let e : H.ConnectedComponent ≃ Fin k := Fintype.equivFin H.ConnectedComponent
  let q : ∀ i : Fin k, H.Walk (e.symm i).out (e.symm i).out := fun i ↦ (hcomp (e.symm i)).choose
  have hq : ∀ i : Fin k,
      (q i).IsCycle ∧ Even (q i).length ∧ {x | x ∈ (q i).support} = (e.symm i).supp ∧
      ∀ j : ℕ, j < (q i).length →
        (Even j → s((q i).getVert j, (q i).getVert (j + 1)) ∈ M.edgeSet) ∧
        (Odd j → s((q i).getVert j, (q i).getVert (j + 1)) ∈ M'.edgeSet) :=
    fun i ↦ (hcomp (e.symm i)).choose_spec
  refine ⟨k, fun i ↦ (e.symm i).out, fun i ↦ (q i).mapLe hHG, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun i ↦ (hq i).1.mapLe hHG
  · exact fun i ↦ (SimpleGraph.Walk.length_mapLe hHG (q i)).symm ▸ (hq i).2.1
  · intro i j hij
    have hsi : {x | x ∈ ((q i).mapLe hHG).support} = (e.symm i).supp := by
      simpa [SimpleGraph.Walk.support_mapLe_eq_support] using (hq i).2.2.1
    have hsj : {x | x ∈ ((q j).mapLe hHG).support} = (e.symm j).supp := by
      simpa [SimpleGraph.Walk.support_mapLe_eq_support] using (hq j).2.2.1
    rw [hsi, hsj]
    exact SimpleGraph.pairwise_disjoint_supp_connectedComponent H (e.symm.injective.ne hij)
  · intro x
    refine ⟨e (H.connectedComponentMk x), ?_⟩
    have hx : x ∈ (e.symm (e (H.connectedComponentMk x))).supp := by simp
    rw [← (hq (e (H.connectedComponentMk x))).2.2.1] at hx
    simpa [SimpleGraph.Walk.support_mapLe_eq_support] using hx
  · intro i j hj
    rw [SimpleGraph.Walk.length_mapLe] at hj
    simpa [SimpleGraph.Walk.getVert_map] using (hq i).2.2.2 j hj

end UnionPerfectMatchings

/-! ### Complete $k$-Partite Graphs and Perfect Matchings -/

section CompleteKPartite

/-- A partition `part : Fin k → Set V` makes `G` a complete `k`-partite simple graph if every part
is nonempty, distinct parts are pairwise disjoint, the parts cover `Set.univ`, and two vertices are
adjacent in `G` if and only if they belong to distinct parts. -/
def IsCompleteKPartitePartition {V : Type*} (G : SimpleGraph V) {k : ℕ}
    (part : Fin k → Set V) : Prop :=
  (∀ i, (part i).Nonempty) ∧
    Pairwise (fun i j ↦ Disjoint (part i) (part j)) ∧
    (⋃ i, part i) = Set.univ ∧
    ∀ u v : V, G.Adj u v ↔ ∃ i j, i ≠ j ∧ u ∈ part i ∧ v ∈ part j

/-- A simple graph `G` is complete `k`-partite if it admits a complete `k`-partite partition into
`k` nonempty independent parts. -/
def IsCompleteKPartite {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ part : Fin k → Set V, IsCompleteKPartitePartition G part

/-- Unfolding characterization of `IsCompleteKPartitePartition`. -/
theorem isCompleteKPartitePartition_def {V : Type*} (G : SimpleGraph V) {k : ℕ}
    (part : Fin k → Set V) :
    IsCompleteKPartitePartition G part ↔
      (∀ i, (part i).Nonempty) ∧
        Pairwise (fun i j ↦ Disjoint (part i) (part j)) ∧
        (⋃ i, part i) = Set.univ ∧
        ∀ u v : V, G.Adj u v ↔ ∃ i j, i ≠ j ∧ u ∈ part i ∧ v ∈ part j :=
  Iff.rfl

/-- Unfolding characterization of `IsCompleteKPartite`. -/
theorem isCompleteKPartite_def {V : Type*} (G : SimpleGraph V) (k : ℕ) :
    IsCompleteKPartite G k ↔ ∃ part : Fin k → Set V, IsCompleteKPartitePartition G part :=
  Iff.rfl

namespace IsCompleteKPartitePartition

variable {V : Type*} {G : SimpleGraph V} {k : ℕ} {part : Fin k → Set V}

/-- Every part in a complete `k`-partite partition is nonempty. -/
theorem nonempty_part (hpart : IsCompleteKPartitePartition G part) (i : Fin k) :
    (part i).Nonempty :=
  hpart.1 i

/-- Distinct parts in a complete `k`-partite partition are disjoint. -/
theorem pairwise_disjoint (hpart : IsCompleteKPartitePartition G part) :
    Pairwise (fun i j ↦ Disjoint (part i) (part j)) :=
  hpart.2.1

/-- The union of all parts in a complete `k`-partite partition is `Set.univ`. -/
theorem iUnion_eq_univ (hpart : IsCompleteKPartitePartition G part) :
    (⋃ i, part i) = Set.univ :=
  hpart.2.2.1

/-- Adjacency characterization for a complete `k`-partite partition. -/
theorem adj_iff (hpart : IsCompleteKPartitePartition G part) (u v : V) :
    G.Adj u v ↔ ∃ i j, i ≠ j ∧ u ∈ part i ∧ v ∈ part j :=
  hpart.2.2.2 u v

/-- Every vertex belongs to at least one part of `part`. -/
theorem exists_mem (hpart : IsCompleteKPartitePartition G part) (v : V) :
    ∃ i, v ∈ part i := by
  have hv : v ∈ ⋃ i, part i := hpart.iUnion_eq_univ.symm ▸ Set.mem_univ v
  exact Set.mem_iUnion.mp hv

/-- Any two part indices containing the same vertex are equal. -/
theorem eq_of_mem (hpart : IsCompleteKPartitePartition G part) {i j : Fin k} {v : V}
    (hi : v ∈ part i) (hj : v ∈ part j) : i = j := by
  by_contra hij
  exact Set.disjoint_left.mp (hpart.pairwise_disjoint hij) hi hj

/-- Every vertex belongs to a unique part of `part`. -/
theorem existsUnique_mem (hpart : IsCompleteKPartitePartition G part) (v : V) :
    ∃! i, v ∈ part i := by
  obtain ⟨i, hi⟩ := hpart.exists_mem v
  exact ⟨i, hi, fun j hj ↦ hpart.eq_of_mem hj hi⟩

/-- Two vertices lying in parts `i` and `j` are adjacent iff `i ≠ j`. -/
theorem adj_iff_ne (hpart : IsCompleteKPartitePartition G part) {i j : Fin k} {u v : V}
    (hu : u ∈ part i) (hv : v ∈ part j) : G.Adj u v ↔ i ≠ j := by
  rw [hpart.adj_iff]
  refine ⟨fun ⟨a, b, hab, hua, hvb⟩ ↦ ?_, fun hij ↦ ⟨i, j, hij, hu, hv⟩⟩
  rw [hpart.eq_of_mem hu hua, hpart.eq_of_mem hv hvb]
  exact hab

/-- Vertices in the same part are non-adjacent. -/
theorem not_adj_of_mem (hpart : IsCompleteKPartitePartition G part) {i : Fin k} {u v : V}
    (hu : u ∈ part i) (hv : v ∈ part i) : ¬ G.Adj u v :=
  fun hadj ↦ (hpart.adj_iff_ne hu hv).mp hadj rfl

/-- Non-adjacency holds iff both vertices belong to a common part. -/
theorem not_adj_iff_exists_mem (hpart : IsCompleteKPartitePartition G part) (u v : V) :
    ¬ G.Adj u v ↔ ∃ i, u ∈ part i ∧ v ∈ part i := by
  obtain ⟨i, hi⟩ := hpart.exists_mem u
  obtain ⟨j, hj⟩ := hpart.exists_mem v
  refine ⟨fun hnot ↦ ?_, fun ⟨a, hua, hva⟩ ↦ hpart.not_adj_of_mem hua hva⟩
  have hij : i = j := not_ne_iff.mp fun hne ↦ hnot ((hpart.adj_iff_ne hi hj).mpr hne)
  exact ⟨i, hi, hij ▸ hj⟩

/-- A complete `k`-partite graph with `2 ≤ k` is connected. -/
theorem connected (hpart : IsCompleteKPartitePartition G part) (hk : 2 ≤ k) : G.Connected := by
  have hk0 : 0 < k := lt_of_lt_of_le (by decide) hk
  obtain ⟨u₀, _⟩ := hpart.nonempty_part ⟨0, hk0⟩
  have : Nonempty V := ⟨u₀⟩
  refine ⟨fun u v ↦ ?_⟩
  obtain ⟨i, hi⟩ := hpart.exists_mem u
  obtain ⟨j, hj⟩ := hpart.exists_mem v
  by_cases hij : i = j
  · subst hij
    have hne : ∃ l : Fin k, l ≠ i :=
      ⟨if i.val = 0 then ⟨1, hk⟩ else ⟨0, hk0⟩, by
        split_ifs with h0
        · intro h; apply_fun Fin.val at h; simp [h0] at h
        · intro h; apply_fun Fin.val at h; exact h0 h.symm⟩
    obtain ⟨l, hli⟩ := hne
    obtain ⟨w, hw⟩ := hpart.nonempty_part l
    exact ((hpart.adj_iff_ne hi hw).mpr hli.symm).reachable.trans
      ((hpart.adj_iff_ne hw hj).mpr hli).reachable
  · exact ((hpart.adj_iff_ne hi hj).mpr hij).reachable

/-- Every graph with a complete `k`-partite partition satisfies
`SimpleGraph.IsCompleteMultipartite`. -/
theorem isCompleteMultipartite (hpart : IsCompleteKPartitePartition G part) :
    G.IsCompleteMultipartite := by
  refine ⟨fun u v w huv hvw ↦ ?_⟩
  obtain ⟨i, hui, hvi⟩ := (hpart.not_adj_iff_exists_mem u v).mp huv
  obtain ⟨j, hvj, hwj⟩ := (hpart.not_adj_iff_exists_mem v w).mp hvw
  have hij : i = j := hpart.eq_of_mem hvi hvj
  exact hpart.not_adj_of_mem hui (hij ▸ hwj)

/-- The sum of the cardinalities of the parts equals `Nat.card V`. -/
theorem ncard_sum_eq [Finite V] (hpart : IsCompleteKPartitePartition G part) :
    ∑ i : Fin k, (part i).ncard = Nat.card V := by
  classical
  cases nonempty_fintype V
  have hbiU : Finset.univ.biUnion (fun i : Fin k ↦ (part i).toFinset) = Finset.univ := by
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_univ, Set.mem_toFinset, true_and]
    exact ⟨fun _ ↦ trivial, fun _ ↦ hpart.exists_mem v⟩
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin k))
      (fun i ↦ (part i).toFinset) :=
    fun i _ j _ hij ↦ Set.disjoint_toFinset.mpr (hpart.pairwise_disjoint hij)
  calc
    ∑ i : Fin k, (part i).ncard = ∑ i : Fin k, (part i).toFinset.card := by
        simp [Set.ncard_eq_toFinset_card']
    _ = (Finset.univ.biUnion (fun i : Fin k ↦ (part i).toFinset)).card :=
        (Finset.card_biUnion hdisj).symm
    _ = Fintype.card V := by rw [hbiU, Finset.card_univ]
    _ = Nat.card V := Nat.card_eq_fintype_card.symm

/-- The cardinality of the complement of `part i` equals the sum of the remaining part
cardinalities. -/
theorem ncard_compl_eq [Finite V] (hpart : IsCompleteKPartitePartition G part) (i : Fin k) :
    (part i)ᶜ.ncard = ∑ j ∈ Finset.univ.erase i, (part j).ncard := by
  have hadd := Set.ncard_add_ncard_compl (part i) (Set.toFinite _)
  have hsum := hpart.ncard_sum_eq
  rw [← Finset.add_sum_erase Finset.univ (fun j ↦ (part j).ncard) (Finset.mem_univ i)] at hsum
  omega

/-- Any two complete `k`-partite partitions of the same simple graph `G` agree up to a bijection
of their index sets. -/
theorem exists_equiv {k₁ k₂ : ℕ} {part₁ : Fin k₁ → Set V} {part₂ : Fin k₂ → Set V}
    (h₁ : IsCompleteKPartitePartition G part₁) (h₂ : IsCompleteKPartitePartition G part₂) :
    ∃ e : Fin k₁ ≃ Fin k₂, ∀ i, part₁ i = part₂ (e i) := by
  have hmatch₁ : ∀ i : Fin k₁, ∃ j : Fin k₂, part₁ i = part₂ j := fun i ↦ by
    obtain ⟨u, hu₁⟩ := h₁.nonempty_part i
    obtain ⟨j, hj₂⟩ := h₂.exists_mem u
    refine ⟨j, Set.ext fun x ↦ ?_⟩
    constructor
    · intro hx₁
      obtain ⟨l, hxl, hul⟩ := (h₂.not_adj_iff_exists_mem x u).mp (h₁.not_adj_of_mem hx₁ hu₁)
      rwa [h₂.eq_of_mem hul hj₂] at hxl
    · intro hx₂
      obtain ⟨l, hxl, hul⟩ := (h₁.not_adj_iff_exists_mem x u).mp (h₂.not_adj_of_mem hx₂ hj₂)
      rwa [h₁.eq_of_mem hul hu₁] at hxl
  have hmatch₂ : ∀ j : Fin k₂, ∃ i : Fin k₁, part₁ i = part₂ j := fun j ↦ by
    obtain ⟨u, hu₂⟩ := h₂.nonempty_part j
    obtain ⟨i, hi₁⟩ := h₁.exists_mem u
    obtain ⟨j', hj'⟩ := hmatch₁ i
    have hu_eq : u ∈ part₂ j' := hj' ▸ hi₁
    exact ⟨i, (h₂.eq_of_mem hu₂ hu_eq).symm ▸ hj'⟩
  let f : Fin k₁ → Fin k₂ := fun i ↦ (hmatch₁ i).choose
  have hf_spec : ∀ i, part₁ i = part₂ (f i) := fun i ↦ (hmatch₁ i).choose_spec
  have hbij : Function.Bijective f := by
    refine ⟨fun a b hab ↦ ?_, fun j ↦ ?_⟩
    · obtain ⟨u, hu⟩ := h₁.nonempty_part a
      have hu' : u ∈ part₁ b := by rw [hf_spec b, ← hab, ← hf_spec a]; exact hu
      exact h₁.eq_of_mem hu hu'
    · obtain ⟨i, hi⟩ := hmatch₂ j
      obtain ⟨u, hu⟩ := h₂.nonempty_part j
      have hu₁ : u ∈ part₁ i := hi.symm ▸ hu
      have hu₂ : u ∈ part₂ (f i) := (hf_spec i) ▸ hu₁
      exact ⟨i, h₂.eq_of_mem hu₂ hu⟩
  exact ⟨Equiv.ofBijective f hbij, fun i ↦ hf_spec i⟩

end IsCompleteKPartitePartition

/-- Every complete `k`-partite simple graph satisfies `SimpleGraph.IsCompleteMultipartite`. -/
theorem IsCompleteKPartite.isCompleteMultipartite {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (hG : IsCompleteKPartite G k) : G.IsCompleteMultipartite :=
  let ⟨_, hpart⟩ := hG
  hpart.isCompleteMultipartite

/-- The number of nonempty parts in a complete `k`-partite simple graph is uniquely determined. -/
theorem IsCompleteKPartite.eq_of_isCompleteKPartite {V : Type*} {G : SimpleGraph V} {k₁ k₂ : ℕ}
    (h₁ : IsCompleteKPartite G k₁) (h₂ : IsCompleteKPartite G k₂) : k₁ = k₂ := by
  obtain ⟨_, hp₁⟩ := h₁
  obtain ⟨_, hp₂⟩ := h₂
  obtain ⟨e, -⟩ := hp₁.exists_equiv hp₂
  simpa using Fintype.card_congr e

/-- Every finite complete multipartite simple graph is complete `k`-partite for some `k : ℕ`
with nonempty parts. -/
theorem exists_isCompleteKPartite_of_isCompleteMultipartite {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.IsCompleteMultipartite) : ∃ k : ℕ, IsCompleteKPartite G k := by
  classical
  let s := hG.setoid
  have : Fintype (Quotient s) := Fintype.ofFinite _
  let k := Fintype.card (Quotient s)
  let e : Fin k ≃ Quotient s := (Fintype.equivFin (Quotient s)).symm
  let part : Fin k → Set V := fun i ↦ {v : V | Quotient.mk s v = e i}
  refine ⟨k, part, ?_, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨v, hv⟩ := Quotient.mk_surjective (e i)
    exact ⟨v, hv⟩
  · intro i j hij
    refine Set.disjoint_left.mpr fun v hvi hvj ↦ hij (e.injective ?_)
    exact hvi.symm.trans hvj
  · ext v
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true, part]
    exact ⟨e.symm (Quotient.mk s v), (e.apply_symm_apply _).symm⟩
  · intro u v
    constructor
    · intro hadj
      refine ⟨e.symm (Quotient.mk s u), e.symm (Quotient.mk s v), ?_,
        (e.apply_symm_apply _).symm, (e.apply_symm_apply _).symm⟩
      intro heq
      have hq : Quotient.mk s u = Quotient.mk s v := by simpa using congrArg e heq
      exact Quotient.exact hq hadj
    · rintro ⟨i, j, hij, hu, hv⟩
      by_contra hnot
      have hq : Quotient.mk s u = Quotient.mk s v := Quotient.sound hnot
      exact hij (e.injective (hu.symm.trans (hq.trans hv)))

/-- **Perfect Matching Criterion for Complete $k$-Partite Graphs**: a finite complete `k`-partite
graph admits a perfect matching if and only if its total number of vertices is even and no part has
strictly more vertices than all other parts combined. -/
theorem completeKPartite_perfectMatching_iff {V : Type*} [Finite V] {G : SimpleGraph V}
    {k : ℕ} {part : Fin k → Set V} (hpart : IsCompleteKPartitePartition G part) :
    (∃ M : G.Subgraph, M.IsPerfectMatching) ↔
      Even (Nat.card V) ∧
        ∀ i : Fin k, (part i).ncard ≤ ∑ j ∈ Finset.univ.erase i, (part j).ncard := by
  classical
  constructor
  · rintro ⟨M, hM⟩
    refine ⟨?_, fun i ↦ ?_⟩
    · cases nonempty_fintype V
      rw [Nat.card_eq_fintype_card]
      exact hM.even_card
    · let S : Set V := (part i)ᶜ
      obtain ⟨u, hu⟩ := hpart.nonempty_part i
      have hS : S ≠ Set.univ := fun heq ↦ by
        have : u ∈ (Set.univ : Set V) := Set.mem_univ u
        rw [← heq] at this
        exact this hu
      have htutte := (tutte_properSubset G).mp ⟨M, hM⟩ S hS
      let H := ((⊤ : G.Subgraph).deleteVerts S).coe
      have hHbot : H = ⊥ := by
        ext ⟨x, hx⟩ ⟨y, hy⟩
        simp only [SimpleGraph.bot_adj, iff_false]
        have hx' : x ∈ part i := by simpa [S] using hx
        have hy' : y ∈ part i := by simpa [S] using hy
        intro hadj
        have hadjG : G.Adj x y := (SimpleGraph.Subgraph.deleteVerts_adj.mp hadj).2.2.2.2
        exact hpart.not_adj_of_mem hx' hy' hadjG
      have hbij : Function.Bijective H.connectedComponentMk := by
        refine ⟨fun a b hab ↦ ?_, Quot.mk_surjective⟩
        rw [SimpleGraph.ConnectedComponent.eq, hHbot, SimpleGraph.reachable_bot] at hab
        exact hab
      have hodd : H.oddComponents = Set.univ := by
        ext c
        simp only [SimpleGraph.oddComponents, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        refine SimpleGraph.ConnectedComponent.ind (fun x ↦ ?_) c
        have hsupp : (H.connectedComponentMk x).supp = {x} := by
          ext y
          simp [SimpleGraph.ConnectedComponent.mem_supp_iff,
            SimpleGraph.ConnectedComponent.eq, hHbot, eq_comm]
        rw [hsupp, Set.ncard_singleton]
        exact odd_one
      have hcardH : H.oddComponents.ncard = (part i).ncard := by
        rw [hodd, Set.ncard_univ, ← Nat.card_congr (Equiv.ofBijective _ hbij)]
        have hverts : ((⊤ : G.Subgraph).deleteVerts S).verts = part i := by
          ext x
          simp [S]
        rw [Nat.card_coe_set_eq, hverts]
      rw [hcardH, hpart.ncard_compl_eq i] at htutte
      exact htutte
  · rintro ⟨hVeven, hpart_le⟩
    rcases Nat.lt_trichotomy k 1 with hk0 | rfl | hk2
    · have hk_eq : k = 0 := Nat.lt_one_iff.mp hk0
      subst hk_eq
      have hemp : IsEmpty V := ⟨fun v ↦ Fin.elim0 (hpart.exists_mem v).choose⟩
      exact ⟨⊤, SimpleGraph.Subgraph.isPerfectMatching_iff.mpr (fun v ↦ isEmptyElim v)⟩
    · have h0 := hpart_le 0
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.erase_singleton,
        Finset.sum_empty, Nat.le_zero] at h0
      have hpos : 0 < (part 0).ncard := (Set.ncard_pos (Set.toFinite _)).mpr (hpart.nonempty_part 0)
      omega
    · rw [tutte_properSubset]
      intro S hS
      let H := ((⊤ : G.Subgraph).deleteVerts S).coe
      change H.oddComponents.ncard ≤ S.ncard
      by_cases htwo : ∃ i j : Fin k, i ≠ j ∧ (part i ∩ Sᶜ).Nonempty ∧ (part j ∩ Sᶜ).Nonempty
      · obtain ⟨i, j, hij, ⟨u, hui, huS⟩, ⟨v, hvj, hvS⟩⟩ := htwo
        have huH : u ∈ ((⊤ : G.Subgraph).deleteVerts S).verts := ⟨Set.mem_univ u, huS⟩
        have hvH : v ∈ ((⊤ : G.Subgraph).deleteVerts S).verts := ⟨Set.mem_univ v, hvS⟩
        have hHadj : ∀ {x y : V} (hx : x ∈ ((⊤ : G.Subgraph).deleteVerts S).verts)
            (hy : y ∈ ((⊤ : G.Subgraph).deleteVerts S).verts), G.Adj x y → H.Adj ⟨x, hx⟩ ⟨y, hy⟩ :=
          fun hx hy hxy ↦ SimpleGraph.Subgraph.deleteVerts_adj.mpr ⟨hx.1, hx.2, hy.1, hy.2, hxy⟩
        have hHconn : H.Connected := by
          have : Nonempty ((⊤ : G.Subgraph).deleteVerts S).verts := ⟨⟨u, huH⟩⟩
          refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_⟩
          obtain ⟨a, hxa⟩ := hpart.exists_mem x
          obtain ⟨b, hyb⟩ := hpart.exists_mem y
          by_cases hab : a = b
          · subst hab
            by_cases hai : a = i
            · subst hai
              have hadj1 : H.Adj ⟨x, hx⟩ ⟨v, hvH⟩ :=
                hHadj hx hvH ((hpart.adj_iff_ne hxa hvj).mpr hij)
              have hadj2 : H.Adj ⟨v, hvH⟩ ⟨y, hy⟩ :=
                hHadj hvH hy ((hpart.adj_iff_ne hvj hyb).mpr hij.symm)
              exact hadj1.reachable.trans hadj2.reachable
            · have hadj1 : H.Adj ⟨x, hx⟩ ⟨u, huH⟩ :=
                hHadj hx huH ((hpart.adj_iff_ne hxa hui).mpr hai)
              have hadj2 : H.Adj ⟨u, huH⟩ ⟨y, hy⟩ :=
                hHadj huH hy ((hpart.adj_iff_ne hui hyb).mpr (Ne.symm hai))
              exact hadj1.reachable.trans hadj2.reachable
          · exact (hHadj hx hy ((hpart.adj_iff_ne hxa hyb).mpr hab)).reachable
        have hcard1 : Nat.card H.ConnectedComponent = 1 :=
          SimpleGraph.card_connectedComponent_eq_one_iff.mpr hHconn
        by_cases hSe : S = ∅
        · subst hSe
          have hodd_empty : H.oddComponents = ∅ := by
            refine Set.eq_empty_of_forall_notMem fun c hc ↦ ?_
            have hsupp : c.supp = Set.univ := by
              ext z
              simp only [SimpleGraph.ConnectedComponent.mem_supp_iff, Set.mem_univ, iff_true]
              obtain ⟨w, rfl⟩ := Quot.mk_surjective c
              exact SimpleGraph.ConnectedComponent.sound (hHconn.preconnected z w)
            have hverts_eq : ((⊤ : G.Subgraph).deleteVerts (∅ : Set V)).verts = Set.univ := by
              ext z; simp
            have hnc : c.supp.ncard = Nat.card V := by
              rw [hsupp, Set.ncard_univ, Nat.card_coe_set_eq, hverts_eq, Set.ncard_univ]
            exact (Nat.not_odd_iff_even.mpr hVeven) (hnc ▸ hc)
          rw [hodd_empty, Set.ncard_empty]
          exact Nat.zero_le _
        · have hSne : S.Nonempty := Set.nonempty_iff_ne_empty.mpr hSe
          have hSpos : 1 ≤ S.ncard := (Set.ncard_pos (Set.toFinite S)).mpr hSne
          have hodd_le : H.oddComponents.ncard ≤ Nat.card H.ConnectedComponent := by
            rw [← Set.ncard_univ]
            exact Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
          omega
      · have hSc_ne : Sᶜ.Nonempty := Set.nonempty_compl.mpr hS
        obtain ⟨u, huS⟩ := hSc_ne
        obtain ⟨i, hui⟩ := hpart.exists_mem u
        have hSc_sub : Sᶜ ⊆ part i := fun w hwS ↦ by
          obtain ⟨j, hwj⟩ := hpart.exists_mem w
          have hij : i = j := by
            by_contra hne
            exact htwo ⟨i, j, hne, ⟨u, hui, huS⟩, ⟨w, hwj, hwS⟩⟩
          exact hij ▸ hwj
        have hcompl_sub : (part i)ᶜ ⊆ S := Set.compl_subset_comm.mp hSc_sub
        have hodd_le : H.oddComponents.ncard ≤ Nat.card H.ConnectedComponent := by
          rw [← Set.ncard_univ]
          exact Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
        have hcomp_le : Nat.card H.ConnectedComponent ≤
            Nat.card ((⊤ : G.Subgraph).deleteVerts S).verts :=
          Nat.card_le_card_of_surjective _ Quot.mk_surjective
        have hverts_eq : Nat.card ((⊤ : G.Subgraph).deleteVerts S).verts = Sᶜ.ncard := by
          rw [Nat.card_coe_set_eq, SimpleGraph.Subgraph.deleteVerts_verts,
            SimpleGraph.Subgraph.verts_top, ← Set.compl_eq_univ_sdiff]
        have h1 : Sᶜ.ncard ≤ (part i).ncard := Set.ncard_le_ncard hSc_sub (Set.toFinite _)
        have h2 := hpart_le i
        have h3 := (hpart.ncard_compl_eq i).symm
        have h4 : (part i)ᶜ.ncard ≤ S.ncard := Set.ncard_le_ncard hcompl_sub (Set.toFinite _)
        omega

end CompleteKPartite

/-! ### Spanning Circuits, Supereulerian, and Spanning Eulerian Multigraphs -/

section Supereulerian

/-- A multigraph `G` is **supereulerian** if it admits a spanning circuit, i.e., a closed trail
starting and ending at an actual vertex `u ∈ V(G)` whose support contains every vertex of `G`. -/
def IsSupereulerian {α β : Type*} (G : Graph α β) : Prop :=
  ∃ u ∈ V(G), ∃ p : G.Walk u u, p.IsTrail ∧ ∀ v ∈ V(G), v ∈ p.support

/-- A multigraph `G` is **spanning Eulerian** if it admits a closed Eulerian trail starting at an
actual vertex `u ∈ V(G)` whose support contains every vertex of `G`. -/
def IsSpanningEulerian {α β : Type*} (G : Graph α β) : Prop :=
  ∃ u ∈ V(G), ∃ p : G.Walk u u, p.IsEulerianTrail ∧ ∀ v ∈ V(G), v ∈ p.support

/-- Unfolding characterization of `IsSupereulerian`. -/
theorem isSupereulerian_def {α β : Type*} (G : Graph α β) :
    IsSupereulerian G ↔
      ∃ u ∈ V(G), ∃ p : G.Walk u u, p.IsTrail ∧ ∀ v ∈ V(G), v ∈ p.support :=
  Iff.rfl

/-- Unfolding characterization of `IsSpanningEulerian`. -/
theorem isSpanningEulerian_def {α β : Type*} (G : Graph α β) :
    IsSpanningEulerian G ↔
      ∃ u ∈ V(G), ∃ p : G.Walk u u, p.IsEulerianTrail ∧ ∀ v ∈ V(G), v ∈ p.support :=
  Iff.rfl

/-- Every spanning Eulerian multigraph is supereulerian. -/
theorem isSupereulerian_of_isSpanningEulerian {α β : Type*} {G : Graph α β}
    (h : IsSpanningEulerian G) : IsSupereulerian G :=
  let ⟨u, hu, p, hp, hsupp⟩ := h
  ⟨u, hu, p, ((Graph.Walk.isEulerianTrail_def p).mp hp).1, hsupp⟩

/-- For a multigraph with no isolated vertices, possessing a spanning Eulerian circuit is
equivalent to `Graph.HasEulerianCircuit`. -/
theorem isSpanningEulerian_iff_hasEulerianCircuit {α β : Type*} {G : Graph α β}
    (hnoiso : ∀ v ∈ V(G), (G.incidenceSet v).Nonempty) :
    IsSpanningEulerian G ↔ G.HasEulerianCircuit := by
  rw [Graph.hasEulerianCircuit_def]
  refine ⟨fun ⟨u, hu, p, hp, _⟩ ↦ ⟨u, hu, p, hp⟩, fun ⟨u, hu, p, hp⟩ ↦ ⟨u, hu, p, hp, ?_⟩⟩
  intro v hv
  obtain ⟨e, w, hlink⟩ := hnoiso v hv
  exact p.mem_support_of_isLink_of_mem_edges hlink
    (((Graph.Walk.isEulerianTrail_def p).mp hp).2 hlink.edge_mem)

end Supereulerian

end Papers.arxiv_2207_03623
