module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jens Walter Fischer, "On sub-graphs of the
   Johnson J(n,k) graph induced by particle systems on simple graphs", arXiv:2210.11985 (v2),
   https://arxiv.org/abs/2210.11985. Original paper copyright (c) 2022 Jens Walter Fischer,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Fragment
public import Mathlib.Algebra.Order.Group.End
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Papers.arxiv_2210_11985.Topology
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

import Mathlib.Tactic.FinCases

/-!
# Vertex Connectivity and Automorphism Group of Token Graphs

This module formalizes, in Lean with standard Lean axioms, the vertex connectivity bounds,
counterexamples, star-graph connectivity formula, and automorphism-group results for
$k$-particle graphs `tokenGraph L k`:

1. **Universal upper bound and neighborhood vertex cut**: `G.vertexConnectivity ≤ G.degree w`
   for each vertex `w` of a finite graph `G`, hence `G.vertexConnectivity ≤ G.minDegree`; when
   `G ≠ ⊤` and `w` attains `G.minDegree`, `G.neighborSet w` is a vertex cutset of size
   `G.minDegree`. Both statements specialize to `tokenGraph L k`.
2. **Connected $3$-regular counterexamples (`bridge10d3`)**: A $10$-vertex connected $3$-regular
   graph with `tokenGraph bridge10d3 k` having vertex connectivity strictly below minimum degree
   at `k = 1` (`≤ 1 < 3`) and `k = 2` (`≤ 3 < 4`).
3. **Star graph vertex connectivity**: `(starGraph r).vertexConnectivity = 1` for `n + 1 ≥ 2`,
   and `(tokenGraph (starGraph r) k).vertexConnectivity = min k (n + 1 - k)` for `1 ≤ k ≤ n`.
4. **Automorphism group and cut-bipartite equivalence**: `tokenGraphAutHom L k` embeds `L ≃g L`
   into `tokenGraph L k ≃g tokenGraph L k` for `1 ≤ k ≤ Fintype.card V - 1`, `cycleGraph 4` at
   `k = 2` witnesses non-surjectivity, and `cutBipartiteEquiv L k` preserves token-graph degree.

## Source correspondence

Corresponds to `arXiv:2210.11985v2`, Section 3.2 (`chapters/kPG_general_prop.tex:119-159, 244-246`):
- Theorem 3.9 upper bound and neighborhood cut repair:
  `vertexConnectivity_tokenGraph_le_minDegree`,
  `isVertexCut_neighborSet_tokenGraph_of_eq_minDegree`.
- Counterexample `bridge10d3` (refuting Theorem 3.9): `bridge10d3_connected`,
  `bridge10d3_isRegularOfDegree`, `vertexConnectivity_tokenGraph_bridge10d3_one_lt`,
  `vertexConnectivity_tokenGraph_bridge10d3_two_lt`,
  `not_forall_vertexConnectivity_tokenGraph_eq_minDegree`.
- Corollary 3.10 (star-graph vertex connectivity): `vertexConnectivity_starGraph`,
  `vertexConnectivity_tokenGraph_starGraph`.
- Theorem 3.11, automorphism group and cut-bipartite
  equivalence: `tokenGraphAutHom`, `injective_tokenGraphAutHom`, `cutBipartiteEquiv`,
  `equivalence_cutBipartiteEquiv`, `not_surjective_tokenGraphAutHom_cycleGraph_four_two`.

## Formalization notes

- In `arXiv:2210.11985v2`, Theorem 3.9, equality
  $\kappa(\mathfrak{L}_k) = \min_{\mathfrak{v}} \mathrm{deg}_k(\mathfrak{v})$ is asserted for
  every connected $\bar{d}$-regular graph $L$ and $k \in \{1, \dots, \bar{n}-1\}$. This is refuted
  under all standing hypotheses by `not_forall_vertexConnectivity_tokenGraph_eq_minDegree` via the
  connected $3$-regular graph `bridge10d3` at both $k = 1$ ($\kappa \le 1 < 3 = \delta$) and
  $k = 2$ ($\kappa \le 3 < 4 = \delta$).
-/

public section

namespace Papers.arxiv_2210_11985

open Finset Function SimpleGraph

/-! ### 1. Vertex Connectivity Upper Bounds and Neighborhood Vertex Cuts -/

section ConnectivityUpperBounds

private lemma isSemifragment_neighborSet_singleton {W : Type*} [Fintype W] (G : SimpleGraph W)
    [DecidableRel G.Adj] {w : W} (hlt : G.degree w + 1 < Fintype.card W) :
    G.IsSemifragment (G.neighborSet w) {w} := by
  classical
  have hcard : (insert w (G.neighborFinset w)).card < (Finset.univ : Finset W).card := by
    rw [Finset.card_insert_of_notMem (G.notMem_neighborFinset_self (v := w)),
      G.card_neighborFinset_eq_degree, Finset.card_univ]
    exact hlt
  obtain ⟨u, -, hu⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  have hu_ne : u ≠ w := fun h ↦ hu (by simp [h])
  have hu_nadj : ¬ G.Adj w u := fun h ↦
    hu (Finset.mem_insert_of_mem ((G.mem_neighborFinset w u).mpr h))
  refine ⟨Set.disjoint_singleton_left.mpr (G.notMem_neighborSet_self (a := w)),
    Set.singleton_nonempty w, ⟨u, ?_⟩, (G.externalNeighborSet_singleton w).subset⟩
  rintro (hN | hW)
  · exact hu_nadj hN
  · exact hu_ne hW

/-- For every vertex `w` of a finite simple graph `G`, `G.vertexConnectivity ≤ G.degree w`. -/
theorem vertexConnectivity_le_degree {W : Type*} [Fintype W] (G : SimpleGraph W)
    [DecidableRel G.Adj] (w : W) :
    G.vertexConnectivity ≤ (G.degree w : ℕ∞) := by
  classical
  by_cases htop : G = ⊤
  · subst htop
    have hdeg : (⊤ : SimpleGraph W).degree w = Fintype.card W - 1 := by simp
    rw [vertexConnectivity_top, hdeg, ENat.card_eq_coe_fintype_card, ENat.natCast_sub]
    simp
  · by_cases hlt : G.degree w + 1 < Fintype.card W
    · exact (isSemifragment_neighborSet_singleton G
        hlt).isVertexCut.vertexConnectivity_le.trans_eq (G.encard_neighborSet w)
    · have hdeg : G.degree w = Fintype.card W - 1 := by
        have := G.degree_lt_card_verts w
        omega
      calc G.vertexConnectivity
          ≤ ENat.card W - 1 := G.vertexConnectivity_le_card_sub_one
        _ = ((Fintype.card W - 1 : ℕ) : ℕ∞) := by
          rw [ENat.card_eq_coe_fintype_card, ENat.natCast_sub]; simp
        _ = (G.degree w : ℕ∞) := by rw [hdeg]

/-- For every finite simple graph `G`, `G.vertexConnectivity ≤ G.minDegree`. -/
theorem vertexConnectivity_le_minDegree {W : Type*} [Fintype W] (G : SimpleGraph W)
    [DecidableRel G.Adj] :
    G.vertexConnectivity ≤ (G.minDegree : ℕ∞) := by
  cases isEmpty_or_nonempty W
  · simp
  · obtain ⟨w, hw⟩ := G.exists_minimal_degree_vertex
    exact (vertexConnectivity_le_degree G w).trans_eq (by rw [hw])

/-- If `G ≠ ⊤` is a finite simple graph and `w` attains `G.minDegree`, then `G.neighborSet w`
is a vertex cutset of `G` with cardinality `G.minDegree`. -/
theorem isVertexCut_neighborSet_of_eq_minDegree {W : Type*} [Fintype W] {G : SimpleGraph W}
    [DecidableRel G.Adj] (hne : G ≠ ⊤) {w : W} (hw : G.degree w = G.minDegree) :
    G.IsVertexCut (G.neighborSet w) ∧ (G.neighborSet w).encard = (G.minDegree : ℕ∞) := by
  classical
  have ⟨a, b, hab, hnadj⟩ : ∃ a b : W, a ≠ b ∧ ¬ G.Adj a b := by
    by_contra! hall
    exact hne (by ext x y; exact ⟨fun h ↦ h.ne, fun h ↦ hall x y h⟩)
  have ha_lt : G.degree a + 1 < Fintype.card W := by
    have hcard : (insert a (G.neighborFinset a)).card < (Finset.univ : Finset W).card := by
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, ?_⟩)
      intro heq
      rcases Finset.mem_insert.mp (heq ▸ Finset.mem_univ b) with rfl | hN
      · exact hab rfl
      · exact hnadj ((G.mem_neighborFinset a b).mp hN)
    rwa [Finset.card_insert_of_notMem (G.notMem_neighborFinset_self (v := a)),
      G.card_neighborFinset_eq_degree, Finset.card_univ] at hcard
  have hw_lt : G.degree w + 1 < Fintype.card W := by
    have := G.minDegree_le_degree a
    omega
  exact ⟨(isSemifragment_neighborSet_singleton G hw_lt).isVertexCut,
    (G.encard_neighborSet w).trans (by rw [hw])⟩

/-- For every `k`-configuration `s`, `(tokenGraph L k).vertexConnectivity` is at most the degree
of `s` in `tokenGraph L k`. -/
theorem vertexConnectivity_tokenGraph_le_degree {V : Type*} [Fintype V] [DecidableEq V]
    (L : SimpleGraph V) [DecidableRel L.Adj] {k : ℕ} (s : {s : Finset V // s.card = k}) :
    (tokenGraph L k).vertexConnectivity ≤ ((tokenGraph L k).degree s : ℕ∞) :=
  vertexConnectivity_le_degree (tokenGraph L k) s

/-- The vertex connectivity of `tokenGraph L k` never exceeds its minimum degree. -/
theorem vertexConnectivity_tokenGraph_le_minDegree {V : Type*} [Fintype V] [DecidableEq V]
    (L : SimpleGraph V) [DecidableRel L.Adj] (k : ℕ) :
    (tokenGraph L k).vertexConnectivity ≤ ((tokenGraph L k).minDegree : ℕ∞) :=
  vertexConnectivity_le_minDegree (tokenGraph L k)

/-- When `tokenGraph L k ≠ ⊤` and `s` attains `(tokenGraph L k).minDegree`, the neighborhood
`(tokenGraph L k).neighborSet s` is a vertex cutset of cardinality `(tokenGraph L k).minDegree`. -/
theorem isVertexCut_neighborSet_tokenGraph_of_eq_minDegree {V : Type*} [Fintype V]
    [DecidableEq V] (L : SimpleGraph V) [DecidableRel L.Adj] {k : ℕ}
    (hne : tokenGraph L k ≠ ⊤) {s : {s : Finset V // s.card = k}}
    (hs : (tokenGraph L k).degree s = (tokenGraph L k).minDegree) :
    (tokenGraph L k).IsVertexCut ((tokenGraph L k).neighborSet s) ∧
      ((tokenGraph L k).neighborSet s).encard = ((tokenGraph L k).minDegree : ℕ∞) :=
  isVertexCut_neighborSet_of_eq_minDegree hne hs

/-- Whenever `tokenGraph L k ≠ ⊤`, there exists a minimum-degree configuration `s` whose
neighborhood is a vertex cutset of cardinality `(tokenGraph L k).minDegree`. -/
theorem exists_isVertexCut_neighborSet_tokenGraph_minDegree {V : Type*} [Fintype V]
    [DecidableEq V] (L : SimpleGraph V) [DecidableRel L.Adj] {k : ℕ}
    (hne : tokenGraph L k ≠ ⊤) :
    ∃ s : {s : Finset V // s.card = k},
      (tokenGraph L k).degree s = (tokenGraph L k).minDegree ∧
        (tokenGraph L k).IsVertexCut ((tokenGraph L k).neighborSet s) ∧
        ((tokenGraph L k).neighborSet s).encard = ((tokenGraph L k).minDegree : ℕ∞) := by
  have : Nonempty {s : Finset V // s.card = k} := by
    by_contra hne_empty
    rw [not_nonempty_iff] at hne_empty
    exact hne (Subsingleton.elim _ _)
  obtain ⟨s, hs⟩ := (tokenGraph L k).exists_minimal_degree_vertex
  obtain ⟨hcut, hcard⟩ := isVertexCut_neighborSet_tokenGraph_of_eq_minDegree L hne hs.symm
  exact ⟨s, hs.symm, hcut, hcard⟩

end ConnectivityUpperBounds

/-! ### 2. Connected 3-Regular Counterexamples (`bridge10d3`) -/

section Bridge10d3Counterexamples

/-- The $10$-vertex connected $3$-regular graph $\mathrm{Bridge}_{10,3}$ formed by joining two
copies of $K_4 \setminus \{e\}$ across a single bridge `(4, 5)`. -/
@[expose] def bridge10d3 : SimpleGraph (Fin 10) where
  Adj u v :=
    let f (a b : Fin 10) : Bool :=
      (a == 0 && (b == 2 || b == 3 || b == 4)) ||
      (a == 1 && (b == 2 || b == 3 || b == 4)) ||
      (a == 2 && b == 3) || (a == 4 && b == 5) ||
      (a == 5 && (b == 6 || b == 7)) ||
      (a == 6 && (b == 8 || b == 9)) ||
      (a == 7 && (b == 8 || b == 9)) ||
      (a == 8 && b == 9)
    (f u v || f v u) = true
  symm.symm _ _ h := by dsimp; rw [Bool.or_comm]; exact h
  loopless := ⟨fun u h ↦ by fin_cases u <;> simp at h⟩

/-- Decidable adjacency for `bridge10d3`. -/
scoped instance instDecidableRelBridge10d3Adj : DecidableRel bridge10d3.Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ = true))

/-- Adjacency characterization of `bridge10d3`. -/
theorem bridge10d3_adj (u v : Fin 10) :
    bridge10d3.Adj u v ↔
      s(u, v) ∈ ({s(0, 2), s(0, 3), s(0, 4), s(1, 2), s(1, 3), s(1, 4), s(2, 3), s(4, 5),
        s(5, 6), s(5, 7), s(6, 8), s(6, 9), s(7, 8), s(7, 9), s(8, 9)} :
        Finset (Sym2 (Fin 10))) := by
  revert u v; decide

/-- `bridge10d3` is connected. -/
theorem bridge10d3_connected : bridge10d3.Connected := by
  have r04 : bridge10d3.Reachable 0 4 := Adj.reachable (by decide)
  have r05 : bridge10d3.Reachable 0 5 := r04.trans (Adj.reachable (by decide))
  have r06 : bridge10d3.Reachable 0 6 := r05.trans (Adj.reachable (by decide))
  have hreach : ∀ u : Fin 10, bridge10d3.Reachable 0 u := fun u ↦ by
    fin_cases u
    · exact .rfl
    · exact (Adj.reachable (by decide : bridge10d3.Adj 0 2)).trans (Adj.reachable (by decide))
    · exact Adj.reachable (by decide)
    · exact Adj.reachable (by decide)
    · exact r04
    · exact r05
    · exact r06
    · exact r05.trans (Adj.reachable (by decide))
    · exact r06.trans (Adj.reachable (by decide))
    · exact r06.trans (Adj.reachable (by decide))
  exact ⟨fun u v ↦ (hreach u).symm.trans (hreach v)⟩

/-- `bridge10d3` is $3$-regular. -/
theorem bridge10d3_isRegularOfDegree : bridge10d3.IsRegularOfDegree 3 := by
  intro u; fin_cases u <;> decide

/-- Deleting the singleton configuration `{4}` disconnects `tokenGraph bridge10d3 1`. -/
theorem isVertexCut_tokenGraph_bridge10d3_one :
    (tokenGraph bridge10d3 1).IsVertexCut {(tokenGraphOneIso bridge10d3).symm 4} := by
  have hsemi : bridge10d3.IsSemifragment ({4} : Set (Fin 10)) ({0, 1, 2, 3} : Set (Fin 10)) := by
    refine ⟨Set.disjoint_left.2 ?_, ⟨0, by simp⟩, ⟨5, by decide⟩, ?_⟩
    · intro x hx; rcases hx with rfl | rfl | rfl | rfl <;> decide
    · rintro w ⟨hwF, v, hvF, hadj⟩
      have hv_lt : v ∈ ({0, 1, 2, 3} : Finset (Fin 10)) := by
        rcases hvF with rfl | rfl | rfl | rfl <;> simp
      have hw_not : w ∉ ({0, 1, 2, 3} : Finset (Fin 10)) := fun h ↦ by
        apply hwF
        rcases (by simpa using h : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3) with rfl | rfl | rfl | rfl <;>
          simp
      have hsub : ∀ v ∈ ({0, 1, 2, 3} : Finset (Fin 10)),
          ∀ w ∉ ({0, 1, 2, 3} : Finset (Fin 10)), bridge10d3.Adj v w → w = 4 := by decide
      exact Set.mem_singleton_iff.mpr (hsub v hv_lt w hw_not hadj)
  have hcut := hsemi.isVertexCut
  rwa [← (tokenGraphOneIso bridge10d3).symm.isVertexCut_iff ({4} : Set (Fin 10)),
    Set.image_singleton] at hcut

/-- The minimum degree of `tokenGraph bridge10d3 1` is `3`. -/
theorem minDegree_tokenGraph_bridge10d3_one : (tokenGraph bridge10d3 1).minDegree = 3 := by
  have : Nonempty {s : Finset (Fin 10) // s.card = 1} := ⟨⟨{0}, by decide⟩⟩
  have hreg : (tokenGraph bridge10d3 1).IsRegularOfDegree 3 := fun s ↦ by
    rw [← (tokenGraphOneIso bridge10d3).degree_eq s]
    exact bridge10d3_isRegularOfDegree _
  exact hreg.minDegree_eq

/-- At `k = 1`, `tokenGraph bridge10d3 1` has vertex connectivity at most `1`, strictly below
its minimum degree `3`. -/
theorem vertexConnectivity_tokenGraph_bridge10d3_one_lt :
    (tokenGraph bridge10d3 1).vertexConnectivity ≤ 1 ∧
      ((1 : ℕ∞) < (tokenGraph bridge10d3 1).minDegree) ∧
      (tokenGraph bridge10d3 1).vertexConnectivity < (tokenGraph bridge10d3 1).minDegree := by
  have hle : (tokenGraph bridge10d3 1).vertexConnectivity ≤ 1 :=
    isVertexCut_tokenGraph_bridge10d3_one.vertexConnectivity_le.trans_eq (Set.encard_singleton _)
  have hlt : (1 : ℕ∞) < (tokenGraph bridge10d3 1).minDegree := by
    rw [minDegree_tokenGraph_bridge10d3_one]; norm_num
  exact ⟨hle, hlt, hle.trans_lt hlt⟩

/-- At `k = 2`, the $3$-element set `{{0, 1}, {2, 4}, {3, 4}}` is a vertex cutset of
`tokenGraph bridge10d3 2`. -/
theorem isVertexCut_tokenGraph_bridge10d3_two :
    (tokenGraph bridge10d3 2).IsVertexCut
      ({⟨{0, 1}, by decide⟩, ⟨{2, 4}, by decide⟩, ⟨{3, 4}, by decide⟩} :
        Set {s : Finset (Fin 10) // s.card = 2}) := by
  let S : Set {s : Finset (Fin 10) // s.card = 2} :=
    {⟨{0, 1}, by decide⟩, ⟨{2, 4}, by decide⟩, ⟨{3, 4}, by decide⟩}
  let F : Set {s : Finset (Fin 10) // s.card = 2} :=
    {s | s.1 ⊆ ({0, 1, 2, 3} : Finset (Fin 10)) ∧ s.1 ≠ {0, 1}}
  have hsemi : (tokenGraph bridge10d3 2).IsSemifragment S F := by
    refine ⟨Set.disjoint_left.2 ?_, ⟨⟨{0, 2}, by decide⟩, by decide⟩,
      ⟨⟨{4, 5}, by decide⟩, ?_⟩, ?_⟩
    · intro s hsF hsS
      rcases hsS with rfl | rfl | rfl
      · exact hsF.2 rfl
      · exact absurd (hsF.1 (by decide : (4 : Fin 10) ∈ ({2, 4} : Finset (Fin 10)))) (by decide)
      · exact absurd (hsF.1 (by decide : (4 : Fin 10) ∈ ({3, 4} : Finset (Fin 10)))) (by decide)
    · rintro (hsS | hsF)
      · rcases hsS with h | h | h <;> exact absurd (congrArg Subtype.val h) (by decide)
      · exact absurd (hsF.1 (by decide : (5 : Fin 10) ∈ ({4, 5} : Finset (Fin 10)))) (by decide)
    · rintro t ⟨htF, s, hsF, hadj⟩
      rw [tokenGraph_adj_iff_exists_mem] at hadj
      obtain ⟨v, hvs, w, hw_out, hadj_vw, ht_eq⟩ := hadj
      have hv_in : v ∈ ({0, 1, 2, 3} : Finset (Fin 10)) := hsF.1 hvs
      by_cases hw_in : w ∈ ({0, 1, 2, 3} : Finset (Fin 10))
      · have ht_sub : t.1 ⊆ ({0, 1, 2, 3} : Finset (Fin 10)) := fun x hx ↦ by
          rw [ht_eq, Finset.mem_insert] at hx
          rcases hx with rfl | hx_e
          · exact hw_in
          · exact hsF.1 (Finset.mem_of_mem_erase hx_e)
        exact Or.inl (Subtype.ext (by_contra fun hne ↦ htF ⟨ht_sub, hne⟩))
      · have hvw_spec : ∀ a ∈ ({0, 1, 2, 3} : Finset (Fin 10)),
            ∀ b ∉ ({0, 1, 2, 3} : Finset (Fin 10)),
              bridge10d3.Adj a b → b = 4 ∧ (a = 0 ∨ a = 1) := by decide
        obtain ⟨rfl, hv01⟩ := hvw_spec v hv_in w hw_in hadj_vw
        obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hvs, s.2])
        have hu_mem : u ∈ s.1 := Finset.mem_of_mem_erase (hu_eq ▸ Finset.mem_singleton_self u)
        have hu_ne : u ≠ v := (Finset.mem_erase.mp (hu_eq ▸ Finset.mem_singleton_self u)).1
        have hu_in : u ∈ ({0, 1, 2, 3} : Finset (Fin 10)) := hsF.1 hu_mem
        have hs_eq : s.1 = {u, v} := by
          rw [← Finset.insert_erase hvs, hu_eq]; ext x; simp [Finset.mem_insert]; tauto
        have hu23 : u = 2 ∨ u = 3 := by
          rcases (by simpa using hu_in : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3) with
            rfl | rfl | rfl | rfl <;> rcases hv01 with rfl | rfl
          · exact absurd rfl hu_ne
          · exact absurd hs_eq hsF.2
          · exact absurd (hs_eq.trans (Finset.pair_comm 1 0)) hsF.2
          · exact absurd rfl hu_ne
          all_goals tauto
        have ht_pair : t.1 = {u, 4} := by
          rw [ht_eq, hu_eq]; ext x; simp [Finset.mem_insert]; tauto
        rcases hu23 with rfl | rfl
        · exact Or.inr (Or.inl (Subtype.ext ht_pair))
        · exact Or.inr (Or.inr (Subtype.ext ht_pair))
  exact hsemi.isVertexCut

/-- The minimum degree of `tokenGraph bridge10d3 2` is `4`. -/
theorem minDegree_tokenGraph_bridge10d3_two : (tokenGraph bridge10d3 2).minDegree = 4 := by
  have : Nonempty {s : Finset (Fin 10) // s.card = 2} := ⟨⟨{0, 2}, by decide⟩⟩
  have hge : ∀ s : {s : Finset (Fin 10) // s.card = 2}, 4 ≤ (tokenGraph bridge10d3 2).degree s := by
    intro s
    have hsum := degree_tokenGraph_add_two_mul_card_induce_edges bridge10d3 s
    have hreg_sum : ∑ v ∈ s.1, bridge10d3.degree v = 6 := by
      rw [Finset.sum_congr rfl (fun v _ ↦ bridge10d3_isRegularOfDegree v), Finset.sum_const, s.2]
      rfl
    have hle_choose : (bridge10d3.induce (s.1 : Set (Fin 10))).edgeFinset.card ≤ 1 := by
      calc (bridge10d3.induce (s.1 : Set (Fin 10))).edgeFinset.card
          ≤ (Fintype.card ↑(s.1 : Set (Fin 10))).choose 2 :=
            (bridge10d3.induce (s.1 : Set (Fin 10))).card_edgeFinset_le_card_choose_two
        _ = 1 := by simp [Fintype.card_coe, s.2]
    omega
  let s₀ : {s : Finset (Fin 10) // s.card = 2} := ⟨{0, 2}, by decide⟩
  have hdeg_s₀ : (tokenGraph bridge10d3 2).degree s₀ = 4 := by
    have hsum := degree_tokenGraph_add_two_mul_card_induce_edges bridge10d3 s₀
    have hreg_sum : ∑ v ∈ s₀.1, bridge10d3.degree v = 6 := by
      rw [Finset.sum_congr rfl (fun v _ ↦ bridge10d3_isRegularOfDegree v),
        Finset.sum_const, s₀.2]
      rfl
    have he_ge : 1 ≤ (bridge10d3.induce (s₀.1 : Set (Fin 10))).edgeFinset.card :=
      Finset.card_pos.mpr ⟨s(⟨0, by decide⟩, ⟨2, by decide⟩), by
        rw [mem_edgeFinset, mem_edgeSet]; exact (by decide : bridge10d3.Adj 0 2)⟩
    have hle4 := hge s₀
    omega
  exact le_antisymm ((minDegree_le_degree _ s₀).trans_eq hdeg_s₀)
    (le_minDegree_of_forall_le_degree _ 4 hge)

/-- At `k = 2`, `tokenGraph bridge10d3 2` has vertex connectivity at most `3`, strictly below
its minimum degree `4`. -/
theorem vertexConnectivity_tokenGraph_bridge10d3_two_lt :
    (tokenGraph bridge10d3 2).vertexConnectivity ≤ 3 ∧
      ((3 : ℕ∞) < (tokenGraph bridge10d3 2).minDegree) ∧
      (tokenGraph bridge10d3 2).vertexConnectivity < (tokenGraph bridge10d3 2).minDegree := by
  have hcard :
      ({⟨{0, 1}, by decide⟩, ⟨{2, 4}, by decide⟩, ⟨{3, 4}, by decide⟩} :
        Set {s : Finset (Fin 10) // s.card = 2}).encard ≤ 3 :=
    (Set.encard_insert_le _ _).trans <| by
      refine (add_le_add (Set.encard_insert_le _ _) le_rfl).trans ?_
      rw [Set.encard_singleton]; norm_num
  have hle : (tokenGraph bridge10d3 2).vertexConnectivity ≤ 3 :=
    isVertexCut_tokenGraph_bridge10d3_two.vertexConnectivity_le.trans hcard
  have hlt : (3 : ℕ∞) < (tokenGraph bridge10d3 2).minDegree := by
    rw [minDegree_tokenGraph_bridge10d3_two]; norm_num
  exact ⟨hle, hlt, hle.trans_lt hlt⟩

/-- Literal refutation of Theorem 3.9 under all standing
and local hypotheses (`L` connected and `d`-regular, `1 ≤ k ≤ Fintype.card V - 1`):
`bridge10d3` at `k = 1` (and `k = 2`) has
`(tokenGraph L k).vertexConnectivity < (tokenGraph L k).minDegree`. -/
theorem not_forall_vertexConnectivity_tokenGraph_eq_minDegree :
    ¬ (∀ (V : Type) [Fintype V] [DecidableEq V] (L : SimpleGraph V) [DecidableRel L.Adj]
        (_ : L.Connected) (d : ℕ) (_ : L.IsRegularOfDegree d) (k : ℕ) (_ : 1 ≤ k)
        (_ : k ≤ Fintype.card V - 1),
        (tokenGraph L k).vertexConnectivity = ((tokenGraph L k).minDegree : ℕ∞)) := by
  intro h
  have heq := h (Fin 10) bridge10d3 bridge10d3_connected 3 bridge10d3_isRegularOfDegree
    1 (by omega) (by decide)
  exact vertexConnectivity_tokenGraph_bridge10d3_one_lt.2.2.ne heq

end Bridge10d3Counterexamples

/-! ### 3. Star Graph Vertex Connectivity -/

section StarGraphConnectivity

/-- A star graph `starGraph r` on at least `2` vertices has vertex connectivity `1`. -/
theorem vertexConnectivity_starGraph {V : Type*} [Fintype V] (r : V)
    (hcard : 2 ≤ Fintype.card V) : (starGraph r).vertexConnectivity = 1 := by
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨v, hv⟩ := exists_ne r
  have hle : (starGraph r).vertexConnectivity ≤ 1 := by
    classical
    have hdeg : (starGraph r).degree v = 1 := degree_starGraph_of_ne_center hv
    exact (vertexConnectivity_le_degree (starGraph r) v).trans_eq (by rw [hdeg, Nat.cast_one])
  have hge : 1 ≤ (starGraph r).vertexConnectivity :=
    (isVertexConnected_iff_le_vertexConnectivity 1).mp
      (isVertexConnected_one.mpr ⟨connected_starGraph r, hnt⟩)
  exact le_antisymm hle hge

/-- Every configuration `s` not containing the star center `r` has degree `k` in
`tokenGraph (starGraph r) k`. -/
theorem degree_tokenGraph_starGraph_of_notMem {V : Type*} [Fintype V] [DecidableEq V] (r : V)
    {k : ℕ} {s : {s : Finset V // s.card = k}} (hr : r ∉ s.1) :
    (tokenGraph (starGraph r) k).degree s = k := by
  rw [degree_tokenGraph_eq_sum]
  have hterm : ∀ v ∈ s.1, ((starGraph r).neighborFinset v \ s.1).card = 1 := by
    intro v hv
    have hvr : v ≠ r := fun h ↦ hr (h ▸ hv)
    have hset : (starGraph r).neighborFinset v \ s.1 = {r} := by
      ext w
      simp only [Finset.mem_sdiff, mem_neighborFinset, starGraph_adj, Finset.mem_singleton]
      exact ⟨fun ⟨⟨_, h⟩, _⟩ ↦ h.resolve_left hvr, by rintro rfl; exact ⟨⟨hvr, Or.inr rfl⟩, hr⟩⟩
    rw [hset, Finset.card_singleton]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, s.2, smul_eq_mul, mul_one]

/-- Every configuration `s` containing the star center `r` has degree `Fintype.card V - k` in
`tokenGraph (starGraph r) k`. -/
theorem degree_tokenGraph_starGraph_of_mem {V : Type*} [Fintype V] [DecidableEq V] (r : V)
    {k : ℕ} {s : {s : Finset V // s.card = k}} (hr : r ∈ s.1) :
    (tokenGraph (starGraph r) k).degree s = Fintype.card V - k := by
  rw [degree_tokenGraph_eq_sum]
  have hterm : ∀ v ∈ s.1,
      ((starGraph r).neighborFinset v \ s.1).card = if v = r then Fintype.card V - k else 0 := by
    intro v _
    split_ifs with hvr
    · rw [hvr]
      have hset : (starGraph r).neighborFinset r \ s.1 = s.1ᶜ := by
        ext w
        simp only [Finset.mem_sdiff, mem_neighborFinset, starGraph_adj_center_iff, Finset.mem_compl]
        exact ⟨fun ⟨_, hws⟩ ↦ hws, fun hws ↦ ⟨fun h ↦ hws (h ▸ hr), hws⟩⟩
      rw [hset, Finset.card_compl, s.2]
    · have hset : (starGraph r).neighborFinset v \ s.1 = ∅ := by
        ext w
        simp only [Finset.mem_sdiff, mem_neighborFinset, starGraph_adj, Finset.notMem_empty,
          iff_false, not_and]
        rintro ⟨_, rfl | rfl⟩ hws
        · exact hvr rfl
        · exact hws hr
      rw [hset, Finset.card_empty]
  simp [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', hr]

private lemma choose_ge_succ_of_two_mul_le :
    ∀ {k N : ℕ}, 1 ≤ k → 2 * k ≤ N → k + 1 ≤ N.choose k
  | 0, _, hk, _ => by omega
  | 1, N, _, h2 => by simpa using h2
  | k + 2, N, _, h2 => by
    have ih := choose_ge_succ_of_two_mul_le (k := k + 1) (N := N) (by omega) (by omega)
    have hrec := Nat.choose_succ_right_eq N (k + 1)
    have hnk : k + 3 ≤ N - (k + 1) := by omega
    have hmul : (k + 3) * (k + 2) ≤ N.choose (k + 2) * (k + 2) := by
      calc (k + 3) * (k + 2)
          ≤ (N - (k + 1)) * N.choose (k + 1) := Nat.mul_le_mul hnk ih
        _ = N.choose (k + 2) * (k + 2) := by rw [mul_comm, ← hrec]
    exact Nat.le_of_mul_le_mul_right hmul (by omega)

private def swapStarCfg {V : Type*} [DecidableEq V] {k : ℕ} (s : {s : Finset V // s.card = k})
    (p q : V) : {s : Finset V // s.card = k} :=
  if h : p ∈ s.1 ∧ q ∉ s.1 then
    ⟨insert q (s.1.erase p), by
      rw [Finset.card_insert_of_notMem (fun h' ↦ h.2 (Finset.mem_of_mem_erase h')),
        Finset.card_erase_add_one h.1, s.2]⟩
  else s

private lemma swapStarCfg_val {V : Type*} [DecidableEq V] {k : ℕ}
    (s : {s : Finset V // s.card = k}) {p q : V} (hp : p ∈ s.1) (hq : q ∉ s.1) :
    (swapStarCfg s p q).1 = insert q (s.1.erase p) := by
  simp [swapStarCfg, hp, hq]

private lemma swapStarCfg_sdiff_left {V : Type*} [DecidableEq V] {k : ℕ}
    (s : {s : Finset V // s.card = k}) {p q : V} (hp : p ∈ s.1) (hq : q ∉ s.1) :
    s.1 \ (swapStarCfg s p q).1 = {p} := by
  rw [swapStarCfg_val s hp hq]
  ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
  grind

private lemma swapStarCfg_sdiff_right {V : Type*} [DecidableEq V] {k : ℕ}
    (s : {s : Finset V // s.card = k}) {p q : V} (hp : p ∈ s.1) (hq : q ∉ s.1) :
    (swapStarCfg s p q).1 \ s.1 = {q} := by
  rw [swapStarCfg_val s hp hq]
  ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
  grind

private lemma swapStarCfg_inter_of_notMem {V : Type*} [DecidableEq V] {k : ℕ}
    (s : {s : Finset V // s.card = k}) {p q : V} {I : Finset V} (hp : p ∉ I) (hq : q ∉ I) :
    (swapStarCfg s p q).1 ∩ I = s.1 ∩ I := by
  by_cases h : p ∈ s.1 ∧ q ∉ s.1
  · rw [swapStarCfg_val s h.1 h.2]
    ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
    grind
  · simp [swapStarCfg, h]

private lemma swapStarCfg_adj {V : Type*} [DecidableEq V] (r : V) {k : ℕ}
    (s : {s : Finset V // s.card = k}) {p q : V} (hp : p ∈ s.1) (hq : q ∉ s.1)
    (hadj : (starGraph r).Adj p q) :
    (tokenGraph (starGraph r) k).Adj s (swapStarCfg s p q) :=
  tokenGraph_adj_iff_exists_mem.mpr ⟨p, hp, q, hq, hadj, swapStarCfg_val s hp hq⟩

private lemma swapStarCfg_injOn {V : Type*} [DecidableEq V] {k : ℕ}
    (s : {s : Finset V // s.card = k}) {P : Finset (V × V)}
    (hP : ∀ p ∈ P, p.1 ∈ s.1 ∧ p.2 ∉ s.1) :
    Set.InjOn (fun p : V × V ↦ swapStarCfg s p.1 p.2) P := by
  intro p₁ hp₁ p₂ hp₂ heq
  obtain ⟨hp₁s, hq₁s⟩ := hP p₁ hp₁
  obtain ⟨hp₂s, hq₂s⟩ := hP p₂ hp₂
  have h1 := swapStarCfg_sdiff_left s hp₁s hq₁s
  have h2 := swapStarCfg_sdiff_left s hp₂s hq₂s
  have h3 := swapStarCfg_sdiff_right s hp₁s hq₁s
  have h4 := swapStarCfg_sdiff_right s hp₂s hq₂s
  exact Prod.ext
    (Finset.singleton_inj.mp (h1.symm.trans ((congrArg (s.1 \ ·.1) heq).trans h2)))
    (Finset.singleton_inj.mp (h3.symm.trans ((congrArg (·.1 \ s.1) heq).trans h4)))

private lemma swapStarCfg_two_sdiff {V : Type*} [DecidableEq V] {k : ℕ}
    (u : {s : Finset V // s.card = k}) {x a b₁ b₂ : V}
    (hxu : x ∈ u.1) (hau : a ∈ u.1) (hb₁u : b₁ ∉ u.1) (hb₂u : b₂ ∉ u.1)
    (hax : a ≠ x) (hb₂b₁ : b₂ ≠ b₁) :
    let u₁ := swapStarCfg u x b₁
    let u₂ := swapStarCfg u₁ a b₂
    a ∈ u₁.1 ∧ b₂ ∉ u₁.1 ∧ u.1 \ u₂.1 = {x, a} ∧ u₂.1 \ u.1 = {b₁, b₂} := by
  intro u₁ u₂
  have h1 : u₁.1 = insert b₁ (u.1.erase x) := swapStarCfg_val u hxu hb₁u
  have ha1 : a ∈ u₁.1 := h1 ▸ Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hax, hau⟩)
  have hb2 : b₂ ∉ u₁.1 := by
    rw [h1, Finset.mem_insert, not_or]
    exact ⟨hb₂b₁, fun h ↦ hb₂u (Finset.mem_of_mem_erase h)⟩
  have h2 : u₂.1 = insert b₂ ((insert b₁ (u.1.erase x)).erase a) :=
    h1 ▸ swapStarCfg_val u₁ ha1 hb2
  refine ⟨ha1, hb2, ?_, ?_⟩
  · ext z; rw [Finset.mem_sdiff, h2]; simp only [Finset.mem_insert, Finset.mem_erase,
      Finset.mem_singleton]; grind
  · ext z; rw [Finset.mem_sdiff, h2]; simp only [Finset.mem_insert, Finset.mem_erase,
      Finset.mem_singleton]; grind

private lemma exists_adj_notMem_starGraph {V : Type*} [Fintype V] [DecidableEq V] (r : V)
    {k : ℕ} (h2k : 2 * k ≤ Fintype.card V) {S : Set {s : Finset V // s.card = k}}
    (hS : S.encard < k) {b : {s : Finset V // s.card = k}} (hbS : b ∉ S) (hrb : r ∈ b.1) :
    ∃ a : {s : Finset V // s.card = k}, ∃ haS : a ∉ S, r ∉ a.1 ∧
      ((tokenGraph (starGraph r) k).induce Sᶜ).Adj ⟨b, hbS⟩ ⟨a, haS⟩ := by
  let f : V → {s : Finset V // s.card = k} := swapStarCfg b r
  have hfinj : Set.InjOn f ((Finset.univ \ b.1 : Finset V) : Set V) := by
    intro w₁ hw₁ w₂ hw₂ hfeq
    simp only [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_univ, true_and] at hw₁ hw₂
    have hs1 := swapStarCfg_sdiff_right b hrb hw₁
    have hs2 := swapStarCfg_sdiff_right b hrb hw₂
    exact Finset.singleton_inj.mp (hs1.symm.trans ((congrArg (·.1 \ b.1) hfeq).trans hs2))
  have hencard : (k : ℕ∞) ≤ (f '' ((Finset.univ \ b.1 : Finset V) : Set V)).encard := by
    rw [hfinj.encard_image, Set.encard_coe_eq_coe_finsetCard,
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, b.2]
    exact_mod_cast (by omega : k ≤ Fintype.card V - k)
  obtain ⟨a, ⟨w, hw, rfl⟩, haS⟩ := Set.not_subset.mp fun hsub ↦
    (hencard.trans (Set.encard_le_encard hsub)).not_gt hS
  simp only [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_univ, true_and] at hw
  have hwr : w ≠ r := fun h ↦ hw (h ▸ hrb)
  refine ⟨f w, haS, ?_, swapStarCfg_adj r b hrb hw (starGraph_center_adj hwr.symm)⟩
  rw [swapStarCfg_val b hrb hw]; simp [hwr.symm]

private lemma reachable_induce_starGraph_of_sdiff_eq_one {V : Type*} [Fintype V] [DecidableEq V]
    (r : V) {k : ℕ} (hk1 : 1 ≤ k) (h2k : 2 * k ≤ Fintype.card V)
    {S : Set {s : Finset V // s.card = k}} (hS : S.encard < k)
    {u v : {s : Finset V // s.card = k}} (hu : u ∉ S) (hv : v ∉ S) (hru : r ∉ u.1)
    (hrv : r ∉ v.1) (hsdiff : (u.1 \ v.1).card = 1) :
    ((tokenGraph (starGraph r) k).induce Sᶜ).Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
  let I := u.1 ∩ v.1
  have hI_card : I.card = k - 1 := by
    have h1 := Finset.card_sdiff_add_card_inter u.1 v.1
    change (u.1 \ v.1).card + I.card = u.1.card at h1
    rw [hsdiff, u.2] at h1; omega
  have hvu_card : (v.1 \ u.1).card = 1 := by
    have h2 := Finset.card_sdiff_add_card_inter v.1 u.1
    rw [Finset.inter_comm] at h2
    change (v.1 \ u.1).card + I.card = v.1.card at h2
    rw [hI_card, v.2] at h2; omega
  obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp hsdiff
  obtain ⟨b, hb_eq⟩ := Finset.card_eq_one.mp hvu_card
  have hau : a ∈ u.1 ∧ a ∉ v.1 := Finset.mem_sdiff.mp (ha_eq ▸ Finset.mem_singleton_self a)
  have hbv : b ∈ v.1 ∧ b ∉ u.1 := Finset.mem_sdiff.mp (hb_eq ▸ Finset.mem_singleton_self b)
  have har : a ≠ r := fun h ↦ hru (h ▸ hau.1)
  have hbr : b ≠ r := fun h ↦ hrv (h ▸ hbv.1)
  have haI : a ∉ I := fun h ↦ hau.2 (Finset.mem_inter.mp h).2
  have hbI : b ∉ I := fun h ↦ hbv.2 (Finset.mem_inter.mp h).1
  have hrI : r ∉ I := fun h ↦ hru (Finset.mem_inter.mp h).1
  have hu_ins : u.1 = insert a I := by
    ext x; simp only [I, Finset.mem_insert, Finset.mem_inter]
    refine ⟨fun hx ↦ if hxv : x ∈ v.1 then Or.inr ⟨hx, hxv⟩ else Or.inl
      (Finset.mem_singleton.mp (ha_eq ▸ Finset.mem_sdiff.mpr ⟨hx, hxv⟩)), ?_⟩
    rintro (rfl | ⟨hx, _⟩) <;> [exact hau.1; exact hx]
  have hv_ins : v.1 = insert b I := by
    ext x; simp only [I, Finset.mem_insert, Finset.mem_inter]
    refine ⟨fun hx ↦ if hxu : x ∈ u.1 then Or.inr ⟨hxu, hx⟩ else Or.inl
      (Finset.mem_singleton.mp (hb_eq ▸ Finset.mem_sdiff.mpr ⟨hx, hxu⟩)), ?_⟩
    rintro (rfl | ⟨_, hx⟩) <;> [exact hbv.1; exact hx]
  let m₀ : {s : Finset V // s.card = k} :=
    ⟨insert r I, by rw [Finset.card_insert_of_notMem hrI, hI_card]; omega⟩
  by_cases hm₀S : m₀ ∉ S
  · have h1 : ((tokenGraph (starGraph r) k).induce Sᶜ).Adj ⟨u, hu⟩ ⟨m₀, hm₀S⟩ := by
      change (tokenGraph (starGraph r) k).Adj u m₀
      exact tokenGraph_adj_iff_exists_mem.mpr ⟨a, hau.1, r, hru, starGraph_center_adj' har.symm,
        by rw [hu_ins, Finset.erase_insert haI]⟩
    have h2 : ((tokenGraph (starGraph r) k).induce Sᶜ).Adj ⟨m₀, hm₀S⟩ ⟨v, hv⟩ := by
      change (tokenGraph (starGraph r) k).Adj m₀ v
      refine tokenGraph_adj_iff_exists_mem.mpr ⟨r, Finset.mem_insert_self r I, b,
        ?_, starGraph_center_adj hbr.symm, by rw [hv_ins, Finset.erase_insert hrI]⟩
      change b ∉ insert r I
      rw [Finset.mem_insert]; rintro (rfl | h) <;> [exact hbr rfl; exact hbI h]
    exact h1.reachable.trans h2.reachable
  rw [not_not] at hm₀S
  have hS_fin : S.Finite := Set.toFinite S
  let Sfin : Finset {s : Finset V // s.card = k} := hS_fin.toFinset
  have hSfin_card : Sfin.card < k := by
    have henc : (Sfin.card : ℕ∞) = S.encard := by
      rw [← Set.encard_coe_eq_coe_finsetCard, Set.Finite.coe_toFinset]
    exact_mod_cast (henc ▸ hS)
  have hk2 : 2 ≤ k := by
    by_contra hklt
    have hm_sub : Sfin.card ≥ 1 := Finset.card_pos.mpr ⟨m₀, hS_fin.mem_toFinset.mpr hm₀S⟩
    omega
  have hZ_ne : (Finset.univ \ insert r u.1 : Finset V).Nonempty := Finset.card_pos.mp <| by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Finset.card_insert_of_notMem hru, u.2]
    omega
  obtain ⟨z₀, hz₀_mem⟩ := hZ_ne
  rw [Finset.mem_sdiff, Finset.mem_insert, not_or] at hz₀_mem
  have hzr : z₀ ≠ r := hz₀_mem.2.1
  have hzu : z₀ ∉ u.1 := hz₀_mem.2.2
  have hzI : z₀ ∉ I := fun h ↦ hzu (Finset.mem_inter.mp h).1
  let w₁ (c : I) := swapStarCfg u c.1 r
  let w₂ (c : I) := swapStarCfg u c.1 z₀
  let w₃ (c : I) := swapStarCfg (w₂ c) a r
  let w₄ (c : I) := swapStarCfg (w₃ c) r b
  let w₅ (c : I) := swapStarCfg v c.1 r
  let T (c : I) : Finset {s : Finset V // s.card = k} :=
    if z₀ = b then {w₁ c, w₂ c, w₅ c} else {w₁ c, w₂ c, w₃ c, w₄ c, w₅ c}
  have hT_inter : ∀ c : I, ∀ x ∈ T c, x.1 ∩ I = I.erase c.1 := by
    intro c x hx
    have hw1 : (w₁ c).1 ∩ I = I.erase c.1 := by
      rw [swapStarCfg_val u (Finset.mem_inter.mp c.2).1 hru]
      ext y; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_erase, hu_ins]; grind
    have hw2 : (w₂ c).1 ∩ I = I.erase c.1 := by
      rw [swapStarCfg_val u (Finset.mem_inter.mp c.2).1 hzu]
      ext y; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_erase, hu_ins]; grind
    have hw5 : (w₅ c).1 ∩ I = I.erase c.1 := by
      rw [swapStarCfg_val v (Finset.mem_inter.mp c.2).2 hrv]
      ext y; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_erase, hv_ins]; grind
    by_cases hzb : z₀ = b
    · simp only [T, ite_eq_left_iff.mpr (fun h ↦ absurd hzb h), Finset.mem_insert,
        Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    · simp only [T, ite_eq_right_iff.mpr (fun h ↦ absurd h hzb), Finset.mem_insert,
        Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact hw1
      · exact hw2
      · rw [swapStarCfg_inter_of_notMem _ haI hrI, hw2]
      · rw [swapStarCfg_inter_of_notMem _ hrI hbI, swapStarCfg_inter_of_notMem _ haI hrI, hw2]
      · exact hw5
  have hex_disj : ∃ c : I, Disjoint (T c) Sfin := by
    by_contra! hall
    choose g hg using fun c : I ↦ Finset.not_disjoint_iff.mp (hall c)
    have hginj : Function.Injective g := fun c₁ c₂ hgeq ↦ by
      have h1 := hT_inter c₁ (g c₁) (hg c₁).1
      have h2 := hT_inter c₂ (g c₂) (hg c₂).1
      rw [hgeq, h2] at h1
      by_contra hne
      have hmem : c₁.1 ∉ I.erase c₂.1 := h1 ▸ Finset.notMem_erase c₁.1 I
      rw [Finset.mem_erase, not_and] at hmem
      exact hmem (fun h ↦ hne (Subtype.ext h)) c₁.2
    have hcard_le : I.card ≤ (Sfin.erase m₀).card := by
      rw [← Fintype.card_coe]
      refine Finset.card_le_card_of_injOn g (fun c _ ↦ Finset.mem_erase.mpr ⟨?_, (hg c).2⟩)
        (fun c₁ _ c₂ _ h ↦ hginj h)
      intro hgm
      have hi := hT_inter c (g c) (hg c).1
      rw [hgm] at hi
      have hm_inter : m₀.1 ∩ I = I := Finset.inter_eq_right.mpr (Finset.subset_insert r I)
      rw [hm_inter] at hi
      exact Finset.notMem_erase c.1 I (hi ▸ c.2)
    have hcard_lt : (hS_fin.toFinset.erase m₀).card < hS_fin.toFinset.card :=
      Finset.card_erase_lt_of_mem (hS_fin.mem_toFinset.mpr hm₀S)
    have hcard_le' : k - 1 ≤ (hS_fin.toFinset.erase m₀).card := by
      rw [← hI_card]; exact hcard_le
    have hSlt' : hS_fin.toFinset.card < k := hSfin_card
    omega
  obtain ⟨c, hdisj⟩ := hex_disj
  have hmem_S : ∀ {x}, x ∈ T c → x ∉ S := fun hx hxS ↦
    Finset.disjoint_left.mp hdisj hx (hS_fin.mem_toFinset.mpr hxS)
  have hcu : c.1 ∈ u.1 := (Finset.mem_inter.mp c.2).1
  have hcv : c.1 ∈ v.1 := (Finset.mem_inter.mp c.2).2
  have hcr : c.1 ≠ r := fun h ↦ hru (h ▸ hcu)
  have hca : c.1 ≠ a := fun h ↦ haI (h ▸ c.2)
  have hw1S : w₁ c ∉ S := hmem_S (by by_cases hzb : z₀ = b <;> simp [T, hzb])
  have hw2S : w₂ c ∉ S := hmem_S (by by_cases hzb : z₀ = b <;> simp [T, hzb])
  have hw5S : w₅ c ∉ S := hmem_S (by by_cases hzb : z₀ = b <;> simp [T, hzb])
  have hu1 : ((tokenGraph (starGraph r) k).induce Sᶜ).Adj ⟨u, hu⟩ ⟨w₁ c, hw1S⟩ :=
    swapStarCfg_adj r u hcu hru (starGraph_center_adj' hcr.symm)
  have h12 : ((tokenGraph (starGraph r) k).induce Sᶜ).Adj ⟨w₁ c, hw1S⟩ ⟨w₂ c, hw2S⟩ := by
    change (tokenGraph (starGraph r) k).Adj (w₁ c) (w₂ c)
    refine tokenGraph_adj_iff_exists_mem.mpr ⟨r, by rw [swapStarCfg_val u hcu hru]; simp,
      z₀, by rw [swapStarCfg_val u hcu hru]; simp [hzr, hzu], starGraph_center_adj hzr.symm, ?_⟩
    rw [swapStarCfg_val u hcu hzu, swapStarCfg_val u hcu hru,
      Finset.erase_insert (fun h ↦ hru (Finset.mem_of_mem_erase h))]
  have h5v : ((tokenGraph (starGraph r) k).induce Sᶜ).Adj ⟨w₅ c, hw5S⟩ ⟨v, hv⟩ := by
    change (tokenGraph (starGraph r) k).Adj (w₅ c) v
    refine tokenGraph_adj_iff_exists_mem.mpr ⟨r, by rw [swapStarCfg_val v hcv hrv]; simp,
      c.1, by rw [swapStarCfg_val v hcv hrv]; simp [hcr], starGraph_center_adj hcr.symm, ?_⟩
    rw [swapStarCfg_val v hcv hrv, Finset.erase_insert (fun h ↦ hrv (Finset.mem_of_mem_erase h)),
      Finset.insert_erase hcv]
  have ha2 : a ∈ (w₂ c).1 := by
    rw [swapStarCfg_val u hcu hzu]
    exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hca.symm, hau.1⟩)
  have hr2 : r ∉ (w₂ c).1 := by
    rw [swapStarCfg_val u hcu hzu]; simp [hzr.symm, hru]
  by_cases hzb : z₀ = b
  · have h25 : ((tokenGraph (starGraph r) k).induce Sᶜ).Adj ⟨w₂ c, hw2S⟩ ⟨w₅ c, hw5S⟩ := by
      change (tokenGraph (starGraph r) k).Adj (w₂ c) (w₅ c)
      refine tokenGraph_adj_iff_exists_mem.mpr
        ⟨a, ha2, r, hr2, starGraph_center_adj' har.symm, ?_⟩
      rw [swapStarCfg_val v hcv hrv, swapStarCfg_val u hcu hzu]
      ext y; simp only [hzb, hu_ins, hv_ins, Finset.mem_insert, Finset.mem_erase]; grind
    exact hu1.reachable.trans (h12.reachable.trans (h25.reachable.trans h5v.reachable))
  · have hw3S : w₃ c ∉ S := hmem_S (by simp [T, hzb])
    have hw4S : w₄ c ∉ S := hmem_S (by simp [T, hzb])
    have h23 : ((tokenGraph (starGraph r) k).induce Sᶜ).Adj ⟨w₂ c, hw2S⟩ ⟨w₃ c, hw3S⟩ :=
      swapStarCfg_adj r (w₂ c) ha2 hr2 (starGraph_center_adj' har.symm)
    have hr3 : r ∈ (w₃ c).1 := by rw [swapStarCfg_val _ ha2 hr2]; exact Finset.mem_insert_self _ _
    have hb3 : b ∉ (w₃ c).1 := by
      rw [swapStarCfg_val _ ha2 hr2, swapStarCfg_val u hcu hzu]; simp [hbr, Ne.symm hzb, hbv.2]
    have h34 : ((tokenGraph (starGraph r) k).induce Sᶜ).Adj ⟨w₃ c, hw3S⟩ ⟨w₄ c, hw4S⟩ :=
      swapStarCfg_adj r (w₃ c) hr3 hb3 (starGraph_center_adj hbr.symm)
    have hz4 : z₀ ∈ (w₄ c).1 := by
      rw [swapStarCfg_val _ hr3 hb3, swapStarCfg_val _ ha2 hr2, swapStarCfg_val u hcu hzu]
      exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hzr,
        Finset.mem_insert_of_mem (Finset.mem_erase.mpr
          ⟨fun h ↦ hzu (h ▸ hau.1), Finset.mem_insert_self _ _⟩)⟩)
    have hr4 : r ∉ (w₄ c).1 := by
      rw [swapStarCfg_val _ hr3 hb3]; simp [hbr.symm]
    have h45 : ((tokenGraph (starGraph r) k).induce Sᶜ).Adj ⟨w₄ c, hw4S⟩ ⟨w₅ c, hw5S⟩ := by
      change (tokenGraph (starGraph r) k).Adj (w₄ c) (w₅ c)
      refine tokenGraph_adj_iff_exists_mem.mpr
        ⟨z₀, hz4, r, hr4, starGraph_center_adj' hzr.symm, ?_⟩
      rw [swapStarCfg_val v hcv hrv, swapStarCfg_val _ hr3 hb3, swapStarCfg_val _ ha2 hr2,
        swapStarCfg_val u hcu hzu]
      ext y; simp only [hu_ins, hv_ins, Finset.mem_insert, Finset.mem_erase]; grind
    exact hu1.reachable.trans (h12.reachable.trans (h23.reachable.trans
      (h34.reachable.trans (h45.reachable.trans h5v.reachable))))

private lemma starGraph_two_step_exists {V : Type*} [DecidableEq V] {k d : ℕ}
    {u v : {s : Finset V // s.card = k}} (hd : (u.1 \ v.1).card = d) (hd2 : 2 ≤ d)
    (hd_le : d ≤ k) {SA : Finset {s : Finset V // s.card = k}} (hSA : SA.card ≤ k - 1)
    (hW₁_in : ((u.1 \ v.1) ×ˢ (v.1 \ u.1)).image (fun p ↦ swapStarCfg u p.1 p.2) ⊆ SA) :
    ∃ x ∈ u.1 ∩ v.1, ∃ b₁ ∈ v.1 \ u.1, ∃ a ∈ u.1 \ v.1, ∃ b₂ ∈ (v.1 \ u.1).erase b₁,
      swapStarCfg u x b₁ ∉ SA ∧ swapStarCfg (swapStarCfg u x b₁) a b₂ ∉ SA := by
  have hvu_card : (v.1 \ u.1).card = d := by
    have h1 := Finset.card_sdiff_add_card_inter u.1 v.1
    have h2 := Finset.card_sdiff_add_card_inter v.1 u.1
    rw [u.2] at h1; rw [v.2, Finset.inter_comm] at h2; omega
  let W₁ : Finset {s : Finset V // s.card = k} :=
    ((u.1 \ v.1) ×ˢ (v.1 \ u.1)).image (fun p ↦ swapStarCfg u p.1 p.2)
  have hW₁_card : W₁.card = d * d := by
    rw [Finset.card_image_of_injOn (swapStarCfg_injOn u fun p hp ↦ by
      obtain ⟨ha, hb⟩ := Finset.mem_product.mp hp
      exact ⟨(Finset.mem_sdiff.mp ha).1, (Finset.mem_sdiff.mp hb).2⟩),
      Finset.card_product, hd, hvu_card]
  have hW₁_sdiff : ∀ w ∈ W₁, (u.1 \ w.1).card = 1 := fun w hw ↦ by
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
    rw [swapStarCfg_sdiff_left u (Finset.mem_sdiff.mp ha).1 (Finset.mem_sdiff.mp hb).2,
      Finset.card_singleton]
  let U₁ : Finset {s : Finset V // s.card = k} :=
    ((u.1 ∩ v.1) ×ˢ (v.1 \ u.1)).image (fun p ↦ swapStarCfg u p.1 p.2)
  have hU₁_card : U₁.card = (k - d) * d := by
    have hinter : (u.1 ∩ v.1).card = k - d := by
      have h1 := Finset.card_sdiff_add_card_inter u.1 v.1
      rw [hd, u.2] at h1; omega
    rw [Finset.card_image_of_injOn (swapStarCfg_injOn u fun p hp ↦ by
      obtain ⟨hx, hb⟩ := Finset.mem_product.mp hp
      exact ⟨(Finset.mem_inter.mp hx).1, (Finset.mem_sdiff.mp hb).2⟩),
      Finset.card_product, hinter, hvu_card]
  have hU₁_sdiff : ∀ w ∈ U₁, (u.1 \ w.1).card = 1 := fun w hw ↦ by
    obtain ⟨⟨x, b⟩, hxb, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨hx, hb⟩ := Finset.mem_product.mp hxb
    rw [swapStarCfg_sdiff_left u (Finset.mem_inter.mp hx).1 (Finset.mem_sdiff.mp hb).2,
      Finset.card_singleton]
  have hU₁_disj_W₁ : Disjoint U₁ W₁ := by
    rw [Finset.disjoint_left]
    intro s hsU₁ hsW₁
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hsU₁
    obtain ⟨q, hq, hs2⟩ := Finset.mem_image.mp hsW₁
    obtain ⟨hx, hb₁⟩ := Finset.mem_product.mp hp
    obtain ⟨ha, hb₂⟩ := Finset.mem_product.mp hq
    have s1 := swapStarCfg_sdiff_left u (Finset.mem_inter.mp hx).1 (Finset.mem_sdiff.mp hb₁).2
    have s2 := swapStarCfg_sdiff_left u (Finset.mem_sdiff.mp ha).1 (Finset.mem_sdiff.mp hb₂).2
    have hxa : p.1 = q.1 :=
      Finset.singleton_inj.mp (s1.symm.trans ((congrArg (u.1 \ ·.1) hs2.symm).trans s2))
    exact (Finset.mem_sdiff.mp ha).2 (hxa ▸ (Finset.mem_inter.mp hx).2)
  let targets (u₁ : {s : Finset V // s.card = k}) : Finset {s : Finset V // s.card = k} :=
    ((u.1 \ v.1) ×ˢ ((v.1 \ u.1) \ (u₁.1 \ u.1))).image (fun p ↦ swapStarCfg u₁ p.1 p.2)
  have htarg_prop : ∀ u₁ ∈ U₁, (targets u₁).card = d * (d - 1) ∧
      ∀ u₂ ∈ targets u₁, (u.1 \ u₂.1).card = 2 ∧
        ∃ x ∈ u.1 ∩ v.1, ∃ b₁ ∈ v.1 \ u.1, u₁ = swapStarCfg u x b₁ ∧
          x ∈ (u.1 \ u₂.1) ∩ v.1 ∧ ((u.1 \ u₂.1) ∩ v.1).card = 1 ∧
          b₁ ∈ u₂.1 \ u.1 ∧ (u₂.1 \ u.1).card = 2 := by
    intro u₁ hu₁
    obtain ⟨⟨x, b₁⟩, hxb, rfl⟩ := Finset.mem_image.mp hu₁
    obtain ⟨hx, hb₁⟩ := Finset.mem_product.mp hxb
    obtain ⟨hxu, hxv⟩ := Finset.mem_inter.mp hx
    obtain ⟨hb₁v, hb₁u⟩ := Finset.mem_sdiff.mp hb₁
    have h1b := swapStarCfg_sdiff_right u hxu hb₁u
    have hrem_eq : (v.1 \ u.1) \ ((swapStarCfg u x b₁).1 \ u.1) = (v.1 \ u.1).erase b₁ := by
      rw [h1b, Finset.sdiff_singleton_eq_erase]
    have hcond : ∀ p ∈ (u.1 \ v.1) ×ˢ ((v.1 \ u.1) \ ((swapStarCfg u x b₁).1 \ u.1)),
        p.1 ∈ (swapStarCfg u x b₁).1 ∧ p.2 ∉ (swapStarCfg u x b₁).1 := by
      intro p hp
      obtain ⟨ha, hb₂⟩ := Finset.mem_product.mp hp
      obtain ⟨hau, hav⟩ := Finset.mem_sdiff.mp ha
      rw [hrem_eq, Finset.mem_erase] at hb₂
      have htwo := swapStarCfg_two_sdiff u hxu hau hb₁u (Finset.mem_sdiff.mp hb₂.2).2
        (fun h ↦ hav (h ▸ hxv)) hb₂.1
      exact ⟨htwo.1, htwo.2.1⟩
    refine ⟨?_, ?_⟩
    · rw [Finset.card_image_of_injOn (swapStarCfg_injOn _ hcond), Finset.card_product,
        hd, hrem_eq, Finset.card_erase_of_mem hb₁, hvu_card]
    · intro u₂ hu₂
      obtain ⟨⟨a, b₂⟩, hp, rfl⟩ := Finset.mem_image.mp hu₂
      obtain ⟨ha, hb₂⟩ := Finset.mem_product.mp hp
      obtain ⟨hau, hav⟩ := Finset.mem_sdiff.mp ha
      rw [hrem_eq, Finset.mem_erase] at hb₂
      obtain ⟨hb₂b₁, hb₂vu⟩ := hb₂
      obtain ⟨hb₂v, hb₂u⟩ := Finset.mem_sdiff.mp hb₂vu
      have hax : a ≠ x := fun h ↦ hav (h ▸ hxv)
      have htwo := swapStarCfg_two_sdiff u hxu hau hb₁u hb₂u hax hb₂b₁
      have hu2_inter : (u.1 \ (swapStarCfg (swapStarCfg u x b₁) a b₂).1) ∩ v.1 = {x} := by
        rw [htwo.2.2.1]; ext z; simp only [Finset.mem_inter, Finset.mem_insert,
          Finset.mem_singleton]; grind
      exact ⟨by rw [htwo.2.2.1, Finset.card_pair hax.symm], x, hx, b₁, hb₁, rfl,
        by rw [hu2_inter]; exact Finset.mem_singleton_self x,
        by rw [hu2_inter, Finset.card_singleton],
        by rw [htwo.2.2.2]; exact Finset.mem_insert_self _ _,
        by rw [htwo.2.2.2, Finset.card_pair hb₂b₁.symm]⟩
  by_contra! hbad
  have hgood : ∀ u₁ ∈ U₁ \ SA, ∀ u₂ ∈ targets u₁, u₂ ∈ SA := by
    intro u₁ hu₁ u₂ hu₂
    obtain ⟨hu₁U, hu₁SA⟩ := Finset.mem_sdiff.mp hu₁
    obtain ⟨⟨x, b₁⟩, hxb, rfl⟩ := Finset.mem_image.mp hu₁U
    obtain ⟨hx, hb₁⟩ := Finset.mem_product.mp hxb
    have h1b := swapStarCfg_sdiff_right u (Finset.mem_inter.mp hx).1 (Finset.mem_sdiff.mp hb₁).2
    obtain ⟨⟨a, b₂⟩, hp, rfl⟩ := Finset.mem_image.mp hu₂
    obtain ⟨ha, hb₂⟩ := Finset.mem_product.mp hp
    rw [h1b, Finset.sdiff_singleton_eq_erase, Finset.mem_erase] at hb₂
    exact hbad x hx b₁ hb₁ a ha b₂ (Finset.mem_erase.mpr hb₂) hu₁SA
  let Srem := SA \ (W₁ ∪ U₁)
  have hsub_Srem : ∀ u₁ ∈ U₁ \ SA, targets u₁ ⊆ Srem := fun u₁ hu₁ u₂ hu₂ ↦ by
    have hc2 := (htarg_prop u₁ (Finset.mem_sdiff.mp hu₁).1).2 u₂ hu₂ |>.1
    refine Finset.mem_sdiff.mpr ⟨hgood u₁ hu₁ u₂ hu₂, fun hmem ↦ ?_⟩
    rcases Finset.mem_union.mp hmem with hw | hu1'
    · exact absurd (hW₁_sdiff u₂ hw) (by omega)
    · exact absurd (hU₁_sdiff u₂ hu1') (by omega)
  have hfiber_le : ∀ u₂ ∈ Srem, ((U₁ \ SA).filter (fun u₁ ↦ u₂ ∈ targets u₁)).card ≤ 2 := by
    intro u₂ _
    let F := (U₁ \ SA).filter (fun u₁ ↦ u₂ ∈ targets u₁)
    change F.card ≤ 2
    rcases F.eq_empty_or_nonempty with hF | ⟨u₁₀, hu₁₀⟩
    · rw [hF, Finset.card_empty]; omega
    · obtain ⟨hu₁₀', hu₂t₀⟩ := Finset.mem_filter.mp hu₁₀
      obtain ⟨_, _, _, _, _, _, _, hcard_x, _, hcard_b⟩ :=
        (htarg_prop _ (Finset.mem_sdiff.mp hu₁₀').1).2 u₂ hu₂t₀
      have hF_sub : F ⊆
          (((u.1 \ u₂.1) ∩ v.1) ×ˢ (u₂.1 \ u.1)).image (fun p ↦ swapStarCfg u p.1 p.2) := by
        intro u₁ hu₁F
        obtain ⟨hu₁', hu₂t⟩ := Finset.mem_filter.mp hu₁F
        obtain ⟨_, x, _, b₁, _, heq, hx_in, _, hb₁_in, _⟩ :=
          (htarg_prop _ (Finset.mem_sdiff.mp hu₁').1).2 u₂ hu₂t
        exact Finset.mem_image.mpr ⟨(x, b₁), Finset.mem_product.mpr ⟨hx_in, hb₁_in⟩, heq.symm⟩
      exact (Finset.card_le_card hF_sub).trans
        (Finset.card_image_le.trans (by rw [Finset.card_product, hcard_x, hcard_b]))
  have hsum1 : 2 * (U₁ \ SA).card ≤ ∑ u₁ ∈ U₁ \ SA, (targets u₁).card := by
    calc 2 * (U₁ \ SA).card = ∑ _u₁ ∈ U₁ \ SA, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ u₁ ∈ U₁ \ SA, (targets u₁).card := Finset.sum_le_sum fun u₁ hu₁ ↦ by
        rw [(htarg_prop u₁ (Finset.mem_sdiff.mp hu₁).1).1]
        have : 1 ≤ d - 1 := by omega
        nlinarith
  have hsum_eq : ∑ u₁ ∈ U₁ \ SA, (targets u₁).card =
      ∑ u₂ ∈ Srem, ((U₁ \ SA).filter (fun u₁ ↦ u₂ ∈ targets u₁)).card := by
    have h1 : ∀ u₁ ∈ U₁ \ SA, (targets u₁).card =
        ∑ u₂ ∈ Srem, if u₂ ∈ targets u₁ then 1 else 0 := fun u₁ hu₁ ↦ by
      rw [← Finset.card_filter, Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.mpr (hsub_Srem u₁ hu₁)]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    exact Finset.sum_congr rfl fun u₂ _ ↦ by rw [Finset.card_filter]
  have hsum2 : ∑ u₂ ∈ Srem, ((U₁ \ SA).filter (fun u₁ ↦ u₂ ∈ targets u₁)).card ≤ 2 * Srem.card :=
    (Finset.sum_le_sum fun u₂ hu₂ ↦ hfiber_le u₂ hu₂).trans
      (by rw [Finset.sum_const, smul_eq_mul, mul_comm])
  have hle_rem : (U₁ \ SA).card ≤ Srem.card := by omega
  have hdisj1 : Disjoint W₁ (U₁ ∩ SA) := hU₁_disj_W₁.symm.mono_right Finset.inter_subset_left
  have hdisj2 : Disjoint (W₁ ∪ (U₁ ∩ SA)) Srem := by
    rw [Finset.disjoint_left]
    intro x hx hrem
    have hnot := (Finset.mem_sdiff.mp hrem).2
    rcases Finset.mem_union.mp hx with hw | hu1
    · exact hnot (Finset.mem_union_left _ hw)
    · exact hnot (Finset.mem_union_right _ (Finset.mem_inter.mp hu1).1)
  have hsub_SA : W₁ ∪ (U₁ ∩ SA) ∪ Srem ⊆ SA := fun x hx ↦ by
    simp only [Finset.mem_union, Finset.mem_inter] at hx
    rcases hx with (hw | ⟨_, huSA⟩) | hrem
    · exact hW₁_in hw
    · exact huSA
    · exact (Finset.mem_sdiff.mp hrem).1
  have hcard_SA : W₁.card + (U₁ ∩ SA).card + Srem.card ≤ SA.card := by
    rw [← Finset.card_union_of_disjoint hdisj1, ← Finset.card_union_of_disjoint hdisj2]
    exact Finset.card_le_card hsub_SA
  have hU₁_split := Finset.card_sdiff_add_card_inter U₁ SA
  have hkd_mul : d * d + (k - d) * d = k * d := by
    rw [← Nat.add_mul, Nat.add_sub_of_le hd_le, mul_comm]
  have hkd_le : k * d ≤ SA.card := by
    linarith [hcard_SA, hle_rem, hU₁_split, hW₁_card, hU₁_card, hkd_mul]
  have h2k_le : 2 * k ≤ k * d := by rw [mul_comm 2 k]; exact Nat.mul_le_mul_left k hd2
  have hk2 : 2 ≤ k := hd2.trans hd_le
  omega

private lemma reachable_induce_starGraph_of_notMem {V : Type*} [Fintype V] [DecidableEq V]
    (r : V) {k : ℕ} (hk1 : 1 ≤ k) (h2k : 2 * k ≤ Fintype.card V)
    {S : Set {s : Finset V // s.card = k}} (hS : S.encard < k) :
    ∀ d : ℕ, ∀ (u v : {s : Finset V // s.card = k}) (hu : u ∉ S) (hv : v ∉ S),
      r ∉ u.1 → r ∉ v.1 → (u.1 \ v.1).card = d →
        ((tokenGraph (starGraph r) k).induce Sᶜ).Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro u v hu hv hru hrv hd
    rcases Nat.lt_trichotomy d 1 with hd0 | rfl | hd2
    · have hsub : u.1 ⊆ v.1 := Finset.sdiff_eq_empty_iff_subset.mp
        (Finset.card_eq_zero.mp (hd.trans (by omega : d = 0)))
      have heq : u = v := Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by rw [u.2, v.2]))
      subst heq; exact .rfl
    · exact reachable_induce_starGraph_of_sdiff_eq_one r hk1 h2k hS hu hv hru hrv hd
    · have hS_fin : S.Finite := Set.toFinite S
      let Sfin : Finset {s : Finset V // s.card = k} := hS_fin.toFinset
      let SA : Finset {s : Finset V // s.card = k} := Sfin.filter (fun s ↦ r ∉ s.1)
      have hSA_card : SA.card ≤ k - 1 := by
        have hlt : Sfin.card < k := by
          have henc : (Sfin.card : ℕ∞) = S.encard := by
            rw [← Set.encard_coe_eq_coe_finsetCard, Set.Finite.coe_toFinset]
          exact_mod_cast (henc ▸ hS)
        exact (Finset.card_filter_le _ _).trans (by omega)
      have hd_le_k : d ≤ k := by
        have hk_eq : k = u.1.card := u.2.symm
        rw [hk_eq, ← hd]; exact Finset.card_le_card Finset.sdiff_subset
      by_cases hW₁_in :
          ((u.1 \ v.1) ×ˢ (v.1 \ u.1)).image (fun p ↦ swapStarCfg u p.1 p.2) ⊆ SA
      · obtain ⟨x, hx, b₁, hb₁, a, ha, b₂, hb₂, hu₁SA, hu₂SA⟩ :=
          starGraph_two_step_exists hd hd2 hd_le_k hSA_card hW₁_in
        obtain ⟨hxu, hxv⟩ := Finset.mem_inter.mp hx
        obtain ⟨hb₁v, hb₁u⟩ := Finset.mem_sdiff.mp hb₁
        obtain ⟨hau, hav⟩ := Finset.mem_sdiff.mp ha
        obtain ⟨hb₂b₁, hb₂vu⟩ := Finset.mem_erase.mp hb₂
        obtain ⟨hb₂v, hb₂u⟩ := Finset.mem_sdiff.mp hb₂vu
        let u₁ := swapStarCfg u x b₁
        let u₂ := swapStarCfg u₁ a b₂
        have hb₁r : r ≠ b₁ := fun h ↦ by subst h; exact hrv hb₁v
        have hb₂r : r ≠ b₂ := fun h ↦ by subst h; exact hrv hb₂v
        have h1r : r ∉ u₁.1 := by
          rw [swapStarCfg_val u hxu hb₁u]; simp [hb₁r, hru]
        have htwo := swapStarCfg_two_sdiff u hxu hau hb₁u hb₂u (fun h ↦ hav (h ▸ hxv)) hb₂b₁
        have h2r : r ∉ u₂.1 := by
          rw [swapStarCfg_val u₁ htwo.1 htwo.2.1]; simp [hb₂r, h1r]
        have hu₁S : u₁ ∉ S := fun h ↦
          hu₁SA (Finset.mem_filter.mpr ⟨hS_fin.mem_toFinset.mpr h, h1r⟩)
        have hu₂S : u₂ ∉ S := fun h ↦
          hu₂SA (Finset.mem_filter.mpr ⟨hS_fin.mem_toFinset.mpr h, h2r⟩)
        have h1u : (u.1 \ u₁.1).card = 1 := by
          rw [swapStarCfg_sdiff_left u hxu hb₁u, Finset.card_singleton]
        have h12 : (u₁.1 \ u₂.1).card = 1 := by
          rw [swapStarCfg_sdiff_left u₁ htwo.1 htwo.2.1, Finset.card_singleton]
        have h2vd : (u₂.1 \ v.1).card = d - 1 := by
          have h2v : u₂.1 \ v.1 = (u.1 \ v.1).erase a := by
            rw [swapStarCfg_val u₁ htwo.1 htwo.2.1, swapStarCfg_val u hxu hb₁u]
            ext z; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]; grind
          rw [h2v, Finset.card_erase_of_mem ha, hd]
        exact (reachable_induce_starGraph_of_sdiff_eq_one r hk1 h2k hS hu hu₁S hru h1r h1u).trans
          ((reachable_induce_starGraph_of_sdiff_eq_one r hk1 h2k hS hu₁S hu₂S h1r h2r h12).trans
            (ih (d - 1) (by omega) u₂ v hu₂S hv h2r hrv h2vd))
      · obtain ⟨w, hwW₁, hwSA⟩ := Finset.not_subset.mp hW₁_in
        obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hwW₁
        dsimp only at hab hwW₁ hwSA
        obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
        obtain ⟨hau, _⟩ := Finset.mem_sdiff.mp ha
        obtain ⟨hbv, hbu⟩ := Finset.mem_sdiff.mp hb
        have hbr : b ≠ r := fun h ↦ hrv (h ▸ hbv)
        have hwr : r ∉ (swapStarCfg u a b).1 := by
          rw [swapStarCfg_val u hau hbu]; simp [hbr.symm, hru]
        have hwS : swapStarCfg u a b ∉ S := fun hwS ↦
          hwSA (Finset.mem_filter.mpr ⟨hS_fin.mem_toFinset.mpr hwS, hwr⟩)
        have huw1 : (u.1 \ (swapStarCfg u a b).1).card = 1 := by
          rw [swapStarCfg_sdiff_left u hau hbu, Finset.card_singleton]
        have hwvd : ((swapStarCfg u a b).1 \ v.1).card = d - 1 := by
          have hws : (swapStarCfg u a b).1 \ v.1 = (u.1 \ v.1).erase a := by
            rw [swapStarCfg_val u hau hbu]
            ext z; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]; grind
          rw [hws, Finset.card_erase_of_mem ha, hd]
        exact (reachable_induce_starGraph_of_sdiff_eq_one r hk1 h2k hS hu hwS hru hwr huw1).trans
          (ih (d - 1) (by omega) _ v hwS hv hwr hrv hwvd)

/-- Corollary 3.10: for a star graph `starGraph r` on `n + 1` vertices and `1 ≤ k ≤ n`,
`(tokenGraph (starGraph r) k).vertexConnectivity = min k (Fintype.card V - k)`. -/
theorem vertexConnectivity_tokenGraph_starGraph {V : Type*} [Fintype V] [DecidableEq V] (r : V)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card V - 1) :
    (tokenGraph (starGraph r) k).vertexConnectivity = (min k (Fintype.card V - k) : ℕ∞) := by
  have hle_N : k ≤ Fintype.card V := by
    have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨r⟩
    omega
  have hupper :
      (tokenGraph (starGraph r) k).vertexConnectivity ≤
        ((min k (Fintype.card V - k) : ℕ) : ℕ∞) := by
    have hrem1 : k ≤ (Finset.univ.erase r : Finset V).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ]; exact hkn
    obtain ⟨A₁, hA₁_sub, hA₁_card⟩ := Finset.exists_subset_card_eq hrem1
    let s₁ : {s : Finset V // s.card = k} := ⟨A₁, hA₁_card⟩
    have hr1 : r ∉ s₁.1 := fun h ↦ Finset.notMem_erase r Finset.univ (hA₁_sub h)
    have hle_k : (tokenGraph (starGraph r) k).vertexConnectivity ≤ (k : ℕ∞) :=
      (vertexConnectivity_tokenGraph_le_degree (starGraph r) s₁).trans_eq
        (by rw [degree_tokenGraph_starGraph_of_notMem r hr1])
    have hrem2 : k - 1 ≤ (Finset.univ.erase r : Finset V).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ]; omega
    obtain ⟨A₂, hA₂_sub, hA₂_card⟩ := Finset.exists_subset_card_eq hrem2
    have hrA₂ : r ∉ A₂ := fun h ↦ Finset.notMem_erase r Finset.univ (hA₂_sub h)
    let s₂ : {s : Finset V // s.card = k} :=
      ⟨insert r A₂, by rw [Finset.card_insert_of_notMem hrA₂, hA₂_card]; omega⟩
    have hle_nk : (tokenGraph (starGraph r) k).vertexConnectivity ≤
        ((Fintype.card V - k : ℕ) : ℕ∞) :=
      (vertexConnectivity_tokenGraph_le_degree (starGraph r) s₂).trans_eq
        (by rw [degree_tokenGraph_starGraph_of_mem r (Finset.mem_insert_self r A₂)])
    rw [Monotone.map_min (fun _ _ h ↦ Nat.cast_le.mpr h)]
    exact le_min hle_k hle_nk
  have hlower_le : ∀ {m : ℕ}, 1 ≤ m → 2 * m ≤ Fintype.card V →
      (m : ℕ∞) ≤ (tokenGraph (starGraph r) m).vertexConnectivity := by
    intro m hm1 h2m
    obtain ⟨s₀, -, hs₀⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset V))
      (by simpa using (by omega : m ≤ Fintype.card V))
    have : Nonempty {s : Finset V // s.card = m} := ⟨⟨s₀, hs₀⟩⟩
    refine (isVertexConnected_iff_le_vertexConnectivity m).mp (isVertexConnected_iff.mpr ⟨?_, ?_⟩)
    · rw [ENat.card_eq_coe_fintype_card, card_finset_card_eq]
      exact_mod_cast choose_ge_succ_of_two_mul_le hm1 h2m
    · intro S hS x y
      have hstep : ∀ z : ↥(Sᶜ : Set {s : Finset V // s.card = m}),
          ∃ z' : {s : Finset V // s.card = m}, ∃ hz' : z' ∉ S, r ∉ z'.1 ∧
            ((tokenGraph (starGraph r) m).induce Sᶜ).Reachable z ⟨z', hz'⟩ := fun z ↦ by
        by_cases hrz : r ∈ z.1.1
        · obtain ⟨a, haS, hra, hadj⟩ := exists_adj_notMem_starGraph r h2m hS z.2 hrz
          exact ⟨a, haS, hra, hadj.reachable⟩
        · exact ⟨z.1, z.2, hrz, .rfl⟩
      obtain ⟨x', hx', hrx', hxx'⟩ := hstep x
      obtain ⟨y', hy', hry', hyy'⟩ := hstep y
      exact hxx'.trans ((reachable_induce_starGraph_of_notMem r hm1 h2m hS _ x' y' hx' hy'
        hrx' hry' rfl).trans hyy'.symm)
  have hlower : ((min k (Fintype.card V - k) : ℕ) : ℕ∞) ≤
      (tokenGraph (starGraph r) k).vertexConnectivity := by
    by_cases h2k : 2 * k ≤ Fintype.card V
    · rw [min_eq_left (by omega : k ≤ Fintype.card V - k)]
      exact hlower_le hk1 h2k
    · have hk'_eq : min k (Fintype.card V - k) = Fintype.card V - k :=
        min_eq_right (by omega : Fintype.card V - k ≤ k)
      rw [hk'_eq, ← (tokenGraphSymmIso (starGraph r) hle_N).vertexConnectivity_eq]
      exact hlower_le (by omega) (by omega)
  exact le_antisymm hupper hlower

end StarGraphConnectivity

/-! ### 4. Automorphism Group Embedding, Strictness Witness, and Cut-Bipartite Equivalence -/

section AutomorphismGroup

/-- The group homomorphism from `L ≃g L` into `tokenGraph L k ≃g tokenGraph L k` induced by
`tokenGraphIso`. -/
@[expose] def tokenGraphAutHom {V : Type*} (L : SimpleGraph V) [DecidableEq V] (k : ℕ) :
    (L ≃g L) →* (tokenGraph L k ≃g tokenGraph L k) where
  toFun e := tokenGraphIso (L₁ := L) (L₂ := L) e k
  map_one' := tokenGraphIso_refl k
  map_mul' e₁ e₂ := by
    rw [RelIso.mul_def, tokenGraphIso_trans, ← RelIso.mul_def]

/-- Evaluation of `tokenGraphAutHom` as `tokenGraphIso`. -/
@[simp, grind =]
theorem tokenGraphAutHom_apply {V : Type*} (L : SimpleGraph V) [DecidableEq V] (k : ℕ)
    (e : L ≃g L) : tokenGraphAutHom L k e = tokenGraphIso e k := rfl

/-- Theorem 3.11: for `1 ≤ k ≤ Fintype.card V - 1`,
`tokenGraphAutHom L k` is injective, realizing `L ≃g L` as a subgroup of
`tokenGraph L k ≃g tokenGraph L k`. -/
theorem injective_tokenGraphAutHom {V : Type*} [Fintype V] [DecidableEq V] (L : SimpleGraph V)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card V - 1) :
    Function.Injective (tokenGraphAutHom L k) := by
  refine (injective_iff_map_eq_one (tokenGraphAutHom L k)).mpr fun e he ↦ ?_
  ext v
  by_contra hne
  have hne' : e v ≠ v := fun h ↦ hne (by simpa using h)
  have hcard_sdiff : k - 1 ≤ (Finset.univ \ ({v, e v} : Finset V)).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Finset.card_pair hne'.symm]
    omega
  obtain ⟨B, hB_sub, hB_card⟩ := Finset.exists_subset_card_eq hcard_sdiff
  have hvB : v ∉ B := fun h ↦ (Finset.mem_sdiff.mp (hB_sub h)).2 (by simp)
  have hevB : e v ∉ B := fun h ↦ (Finset.mem_sdiff.mp (hB_sub h)).2 (by simp)
  let s : {s : Finset V // s.card = k} :=
    ⟨insert v B, by rw [Finset.card_insert_of_notMem hvB, hB_card]; omega⟩
  have he_s : (tokenGraphAutHom L k e s).1 = s.1 := by
    rw [he]; rfl
  have hev_in : e v ∈ (tokenGraphAutHom L k e s).1 := by
    rw [tokenGraphAutHom_apply, tokenGraphIso_apply_val]
    exact Finset.mem_map.mpr ⟨v, Finset.mem_insert_self v B, rfl⟩
  rw [he_s] at hev_in
  rcases Finset.mem_insert.mp hev_in with heq | hB
  · exact hne' heq
  · exact hevB hB

/-- Two $k$-configurations `s` and `t` are cut-bipartite equivalent if `cutBipartiteGraph L s.1`
and `cutBipartiteGraph L t.1` are isomorphic graphs. -/
def cutBipartiteEquiv {V : Type*} (L : SimpleGraph V) {k : ℕ}
    (s t : {s : Finset V // s.card = k}) : Prop :=
  Nonempty (cutBipartiteGraph L s.1 ≃g cutBipartiteGraph L t.1)

/-- Characterization of `cutBipartiteEquiv`. -/
theorem cutBipartiteEquiv_def {V : Type*} (L : SimpleGraph V) {k : ℕ}
    (s t : {s : Finset V // s.card = k}) :
    cutBipartiteEquiv L s t ↔ Nonempty (cutBipartiteGraph L s.1 ≃g cutBipartiteGraph L t.1) :=
  Iff.rfl

/-- `cutBipartiteEquiv L` is an equivalence relation on $k$-configurations. -/
theorem equivalence_cutBipartiteEquiv {V : Type*} (L : SimpleGraph V) (k : ℕ) :
    Equivalence (cutBipartiteEquiv L (k := k)) where
  refl _ := ⟨SimpleGraph.Iso.refl⟩
  symm h := ⟨h.some.symm⟩
  trans h₁ h₂ := ⟨h₁.some.trans h₂.some⟩

/-- Cut-bipartite equivalent configurations have equal degrees in `tokenGraph L k`. -/
theorem degree_eq_of_cutBipartiteEquiv {V : Type*} [Fintype V] [DecidableEq V]
    (L : SimpleGraph V) [DecidableRel L.Adj] {k : ℕ} {s t : {s : Finset V // s.card = k}}
    (h : cutBipartiteEquiv L s t) :
    (tokenGraph L k).degree s = (tokenGraph L k).degree t := by
  obtain ⟨e⟩ := h
  rw [← card_edgeFinset_cutBipartiteGraph, ← card_edgeFinset_cutBipartiteGraph,
    edgeFinset_card, edgeFinset_card]
  exact Fintype.card_congr e.mapEdgeSet

/-- On `cycleGraph 4` at `k = 2`, swapping `{0, 1}` with `{2, 3}` gives an automorphism of
`tokenGraph (cycleGraph 4) 2` outside the image of `tokenGraphAutHom (cycleGraph 4) 2`, so the
homomorphism is not surjective. -/
theorem not_surjective_tokenGraphAutHom_cycleGraph_four_two :
    ¬ Function.Surjective (tokenGraphAutHom (cycleGraph 4) 2) := by
  let s01 : {s : Finset (Fin 4) // s.card = 2} := ⟨{0, 1}, by decide⟩
  let s23 : {s : Finset (Fin 4) // s.card = 2} := ⟨{2, 3}, by decide⟩
  let f : {s : Finset (Fin 4) // s.card = 2} → {s : Finset (Fin 4) // s.card = 2} := fun s ↦
    if s = s01 then s23 else if s = s23 then s01 else s
  have hf_inv : Function.Involutive f := fun s ↦ by
    dsimp [f]
    split_ifs with h1 h2 h3 h4 <;> simp_all [s01, s23]
  have hf_adj : ∀ s t : {s : Finset (Fin 4) // s.card = 2},
      (tokenGraph (cycleGraph 4) 2).Adj (f s) (f t) ↔
        (tokenGraph (cycleGraph 4) 2).Adj s t := by
    decide
  let φ : tokenGraph (cycleGraph 4) 2 ≃g tokenGraph (cycleGraph 4) 2 :=
    { toFun := f
      invFun := f
      left_inv := hf_inv
      right_inv := hf_inv
      map_rel_iff' := @hf_adj }
  intro hsurj
  obtain ⟨e, he⟩ := hsurj φ
  have hfix : ∀ u : {s : Finset (Fin 4) // s.card = 2}, u ≠ s01 → u ≠ s23 →
      (tokenGraphAutHom (cycleGraph 4) 2 e u).1 = u.1 := by
    intro u hu1 hu2
    rw [he]
    change (f u).1 = u.1
    simp [f, hu1, hu2]
  have h02 : (0 : Fin 4) ∈ ({0, 2} : Finset (Fin 4)) := by decide
  have h03 : (0 : Fin 4) ∈ ({0, 3} : Finset (Fin 4)) := by decide
  have he0_02 : e 0 ∈ ({0, 2} : Finset (Fin 4)) := by
    have hmem : e 0 ∈ (tokenGraphAutHom (cycleGraph 4) 2 e ⟨{0, 2}, by decide⟩).1 := by
      rw [tokenGraphAutHom_apply, tokenGraphIso_apply_val]
      exact Finset.mem_map.mpr ⟨0, h02, rfl⟩
    rwa [hfix ⟨{0, 2}, by decide⟩ (by intro h; exact absurd (congrArg Subtype.val h) (by decide))
      (by intro h; exact absurd (congrArg Subtype.val h) (by decide))] at hmem
  have he0_03 : e 0 ∈ ({0, 3} : Finset (Fin 4)) := by
    have hmem : e 0 ∈ (tokenGraphAutHom (cycleGraph 4) 2 e ⟨{0, 3}, by decide⟩).1 := by
      rw [tokenGraphAutHom_apply, tokenGraphIso_apply_val]
      exact Finset.mem_map.mpr ⟨0, h03, rfl⟩
    rwa [hfix ⟨{0, 3}, by decide⟩ (by intro h; exact absurd (congrArg Subtype.val h) (by decide))
      (by intro h; exact absurd (congrArg Subtype.val h) (by decide))] at hmem
  have he0 : e 0 = 0 := by
    generalize hx : e 0 = x at he0_02 he0_03
    fin_cases x <;> simp_all
  have he0_23 : e 0 ∈ ({2, 3} : Finset (Fin 4)) := by
    have hmem : e 0 ∈ (tokenGraphAutHom (cycleGraph 4) 2 e s01).1 := by
      rw [tokenGraphAutHom_apply, tokenGraphIso_apply_val]
      exact Finset.mem_map.mpr ⟨0, by simp [s01], rfl⟩
    rw [he] at hmem
    change e 0 ∈ (f s01).1 at hmem
    simpa [f, s01, s23] using hmem
  rw [he0] at he0_23
  exact absurd he0_23 (by decide)

end AutomorphismGroup

end Papers.arxiv_2210_11985
