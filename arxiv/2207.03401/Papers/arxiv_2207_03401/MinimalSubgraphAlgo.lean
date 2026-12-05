module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raed Jaberi, "Minimum $2$-edge strongly
   biconnected spanning directed subgraph problem", arXiv:2207.03401,
   https://arxiv.org/abs/2207.03401. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_03401.Defs
public import Papers.arxiv_2207_03401.DfsTree
public import Cslib.Algorithms.Lean.TimeM
import Papers.arxiv_2207_03401.MinimalTwoEdgeConnected

/-!
# Constructive `O(n^2 m)` Minimal `2`-Edge-Connected Spanning Subgraph Algorithm

This file implements Lines 1–2 of Algorithm 2.2 in `arXiv:2207.03401` inside the
`Cslib.Algorithms.Lean.TimeM ℕ` cost monad, together with linear-time edge-list/adjacency-list
primitives shared with `Papers.arxiv_2207_03401.AlgorithmTime`:

1. **Graph representation (`GraphRep`) and linear-time primitives**: `digraphOfEdges`,
   `buildAdjM`, `buildRevAdjM`, `buildUndirAdjM`, `filterEdgesM`, `mapSwapM`, `dedupEdgesM`.
2. **Constructive Lovász peeling (`peelOutArbM`, `findTwoOutArbsM`, `findSparse2ECM`)**:
   Given a `2`-edge-connected digraph `G` on `Fin n` with `m` arcs, peels a spanning
   out-arborescence `T₁⁺` from root `r` while preserving reachability from `r` in `G \ T₁⁺`.
   At each of the `n - 1` peeling steps, one DFS computes a spanning out-tree `T'` of `G \ A`;
   any crossing arc not in `T'` is accepted immediately in `O(m)` time, and otherwise at most
   `n - 1` candidate arcs of `T'` are tested with one DFS each (`O(n (n + m))` per step,
   `O(n^2 m)` total). A second DFS extracts `T₂⁺` in `G \ T₁⁺`; repeating on `G^{\mathrm{rev}}`
   produces a `2`-edge-connected spanning subgraph `U₀` with at most `4 (n - 1)` arcs.
3. **Minimal pruning (`pruneToMinimal2ECM`, `findMinimal2ECM`)**:
   Iterates over the `≤ 4 n` arcs of `U₀`, discarding each redundant arc via `O(n^2)`
   `2`-edge-connectivity testing (`O(n^3) ≤ O(n^2 m)` total since `2 n ≤ m`), returning a
   minimal `2`-edge-connected spanning subgraph `H` of `G`.

## Main definitions

* `GraphRep`, `GraphRep.ofDigraph`: adjacency-list + edge-list representation of `Digraph (Fin n)`.
* `digraphOfEdges`: digraph defined by an edge list `List (Fin n × Fin n)`.
* `buildAdjM`, `buildRevAdjM`, `buildUndirAdjM`, `filterEdgesM`, `dedupEdgesM`: `O(|E|)` primitives.
* `findMinimal2ECM`: `O(n^2 m)` minimal `2`-edge-connected spanning subgraph algorithm.

## Main results

* `findMinimal2ECM_spec`: `findMinimal2ECM` returns a deduplicated edge list of length `≤ 4 * n`
  defining a minimal `2`-edge-connected spanning subgraph of `G`.
* `findMinimal2ECM_time_le`: `(findMinimal2ECM E_G r).time ≤ C * n ^ 2 * m` for `3 ≤ n ≤ m`.

## References

* J. Edmonds, *Edge-disjoint branchings*, Combinatorial Algorithms (1972), 91–96.
* L. Lovász, *On two minimax theorems in graph*, J. Combin. Theory Ser. B 21(2) (1976), 96–103.
* J. Cheriyan and R. Thurimella, *Approximating minimum-size k-connected spanning subgraphs via
  matching*, SIAM J. Comput. 30(2) (2000), 528–560.
* Raed Jaberi, *Minimum 2-edge strongly biconnected spanning directed subgraph problem*,
  arXiv:2207.03401 (2022), Section 2.
-/

open Relation TauCeti Cslib.Algorithms.Lean

namespace Papers.arxiv_2207_03401

public section

/-! ### Part 1: Graph Representation and Linear-Time List/Adjacency Primitives -/

/-- Concrete adjacency-list and edge-list representation of a finite digraph `G` on `Fin n`. -/
@[ext]
structure GraphRep {n : ℕ} (G : Digraph (Fin n)) where
  /-- Outgoing adjacency list of each vertex. -/
  adj : Fin n → List (Fin n)
  /-- Deduplicated list of all directed edges `(u, v)` of `G`. -/
  edges : List (Fin n × Fin n)
  /-- `adj` matches `G.Adj`. -/
  adj_spec : ∀ u v : Fin n, v ∈ adj u ↔ G.Adj u v
  /-- Each adjacency list has no duplicates. -/
  adj_nodup : ∀ u : Fin n, (adj u).Nodup
  /-- `edges` has no duplicates. -/
  edges_nodup : edges.Nodup
  /-- `edges` lists exactly the arcs of `G`. -/
  edges_spec : ∀ e : Fin n × Fin n, e ∈ edges ↔ G.Adj e.1 e.2

/-- Every decidable digraph on `Fin n` admits a canonical `GraphRep`. -/
noncomputable def GraphRep.ofDigraph {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj] :
    GraphRep G where
  adj u := (Finset.univ.filter fun v : Fin n ↦ G.Adj u v).toList
  edges := (Finset.univ.filter fun e : Fin n × Fin n ↦ G.Adj e.1 e.2).toList
  adj_spec u v := by simp
  adj_nodup u := Finset.nodup_toList _
  edges_nodup := Finset.nodup_toList _
  edges_spec e := by simp

/-- The length of `rep.edges` equals `arcCount G`. -/
theorem GraphRep.edges_length {n : ℕ} {G : Digraph (Fin n)} (rep : GraphRep G) :
    rep.edges.length = arcCount G := by
  classical
  have hset : { e : Fin n × Fin n | G.Adj e.1 e.2 } = (rep.edges.toFinset : Set (Fin n × Fin n)) :=
    by ext e; simp [rep.edges_spec]
  rw [arcCount_eq_ncard, hset, Set.ncard_coe_finset, List.toFinset_card_of_nodup rep.edges_nodup]

/-- Digraph on `Fin n` whose arcs are the entries of an edge list `E`. -/
def digraphOfEdges {n : ℕ} (E : List (Fin n × Fin n)) : Digraph (Fin n) where
  Adj u v := (u, v) ∈ E

/-- Adjacency in `digraphOfEdges E`. -/
@[simp]
theorem digraphOfEdges_adj {n : ℕ} (E : List (Fin n × Fin n)) (u v : Fin n) :
    (digraphOfEdges E).Adj u v ↔ (u, v) ∈ E := Iff.rfl

/-- Prepending an edge corresponds to `addEdge`. -/
theorem digraphOfEdges_cons {n : ℕ} (e : Fin n × Fin n) (E : List (Fin n × Fin n)) :
    digraphOfEdges (e :: E) = addEdge (digraphOfEdges E) e := by
  ext u v
  simp only [digraphOfEdges_adj, List.mem_cons, addEdge_adj]
  exact or_comm

/-- Filtering out a single edge corresponds to `deleteEdge`. -/
theorem digraphOfEdges_filter_ne {n : ℕ} (E : List (Fin n × Fin n)) (e : Fin n × Fin n) :
    digraphOfEdges (E.filter fun x ↦ decide (x ≠ e)) = deleteEdge (digraphOfEdges E) e := by
  ext u v
  simp [digraphOfEdges_adj, deleteEdge_adj]

/-- Filtering out a finite set of edges corresponds to `deleteEdges`. -/
theorem digraphOfEdges_filter_notMem {n : ℕ} (E : List (Fin n × Fin n))
    (A : Finset (Fin n × Fin n)) :
    digraphOfEdges (E.filter fun x ↦ decide (x ∉ A)) =
      deleteEdges (digraphOfEdges E) (A : Set (Fin n × Fin n)) := by
  ext u v
  simp [digraphOfEdges_adj, deleteEdges_adj]

/-- Swapping endpoints corresponds to `reverseDigraph`. -/
theorem digraphOfEdges_map_swap {n : ℕ} (E : List (Fin n × Fin n)) :
    digraphOfEdges (E.map Prod.swap) = reverseDigraph (digraphOfEdges E) := by
  ext u v
  simp only [digraphOfEdges_adj, List.mem_map, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq,
    reverseDigraph_adj]
  exact ⟨fun ⟨a, b, h, hb, ha⟩ ↦ by subst ha; subst hb; exact h,
    fun h ↦ ⟨v, u, h, rfl, rfl⟩⟩

/-- If `rep : GraphRep G`, then `digraphOfEdges rep.edges = G`. -/
theorem digraphOfEdges_rep_edges {n : ℕ} {G : Digraph (Fin n)} (rep : GraphRep G) :
    digraphOfEdges rep.edges = G := by
  ext u v
  exact rep.edges_spec (u, v)

/-- `arcCount (digraphOfEdges E) = E.length` for any deduplicated edge list `E`. -/
theorem arcCount_digraphOfEdges_of_nodup {n : ℕ} {E : List (Fin n × Fin n)} (hnd : E.Nodup) :
    arcCount (digraphOfEdges E) = E.length := by
  have hset : { e : Fin n × Fin n | (digraphOfEdges E).Adj e.1 e.2 } =
      (E.toFinset : Set (Fin n × Fin n)) := by
    ext ⟨u, v⟩; simp
  rw [arcCount_eq_ncard, hset, Set.ncard_coe_finset, List.toFinset_card_of_nodup hnd]

/-- Helper for building outgoing adjacency lists in `TimeM ℕ`. -/
def buildAdjAuxM {n : ℕ} :
    List (Fin n × Fin n) → (Fin n → List (Fin n)) → TimeM ℕ (Fin n → List (Fin n))
  | [], adj => TimeM.tick 1 >>= fun _ ↦ pure adj
  | (u, v) :: es, adj =>
    TimeM.tick 1 >>= fun _ ↦ buildAdjAuxM es (Function.update adj u (v :: adj u))

/-- Build outgoing adjacency lists from an edge list `E` in `E.length + 1` ticks. -/
def buildAdjM {n : ℕ} (E : List (Fin n × Fin n)) : TimeM ℕ (Fin n → List (Fin n)) :=
  buildAdjAuxM E (fun _ ↦ [])

/-- Exact time of `buildAdjM`. -/
theorem buildAdjM_time {n : ℕ} (E : List (Fin n × Fin n)) :
    (buildAdjM E).time = E.length + 1 := by
  have haux : ∀ (l : List (Fin n × Fin n)) (adj : Fin n → List (Fin n)),
      (buildAdjAuxM l adj).time = l.length + 1 := by
    intro l
    induction l with
    | nil => intro adj; simp [buildAdjAuxM]
    | cons e es ih =>
      rcases e with ⟨u, v⟩
      intro adj
      simp only [buildAdjAuxM, TimeM.time_bind, TimeM.time_tick, List.length_cons, ih]
      omega
  exact haux E _

private theorem outDegreeSum_update_cons {n : ℕ} (f : Fin n → List (Fin n)) (x y : Fin n) :
    outDegreeSum (Function.update f x (y :: f x)) = outDegreeSum f + 1 := by
  rw [outDegreeSum_eq_sum, outDegreeSum_eq_sum]
  have h1 := Finset.sum_update_of_mem (s := Finset.univ)
    (f := fun z : Fin n ↦ (f z).length) (Finset.mem_univ x) ((f x).length + 1)
  have h2 : (fun z : Fin n ↦ (Function.update f x (y :: f x) z).length) =
      Function.update (fun z : Fin n ↦ (f z).length) x ((f x).length + 1) := by
    funext z
    by_cases hzx : z = x
    · subst z; simp
    · simp [Function.update, hzx]
  have hadd := Finset.add_sum_erase Finset.univ (fun z : Fin n ↦ (f z).length) (Finset.mem_univ x)
  rw [h2, h1, Finset.sdiff_singleton_eq_erase, ← hadd]
  omega

/-- Correctness and out-degree sum of `buildAdjM`. -/
theorem buildAdjM_spec {n : ℕ} (E : List (Fin n × Fin n)) :
    (∀ u v : Fin n, v ∈ (buildAdjM E).ret u ↔ (u, v) ∈ E) ∧
    outDegreeSum (buildAdjM E).ret = E.length := by
  have haux : ∀ (l : List (Fin n × Fin n)) (adj : Fin n → List (Fin n)),
      (∀ u v : Fin n, v ∈ (buildAdjAuxM l adj).ret u ↔ (u, v) ∈ l ∨ v ∈ adj u) ∧
      outDegreeSum (buildAdjAuxM l adj).ret = l.length + outDegreeSum adj := by
    intro l
    induction l with
    | nil => intro adj; simp [buildAdjAuxM]
    | cons e es ih =>
      rcases e with ⟨a, b⟩
      intro adj
      simp only [buildAdjAuxM, TimeM.ret_bind]
      obtain ⟨hmem, hsum⟩ := ih (Function.update adj a (b :: adj a))
      refine ⟨fun u v ↦ ?_, ?_⟩
      · rw [hmem u v, List.mem_cons]
        by_cases hua : u = a
        · subst hua
          simp only [Function.update_self, List.mem_cons, Prod.mk.injEq, true_and]
          tauto
        · simp only [Function.update, hua, ↓reduceDIte, Prod.mk.injEq, false_and, false_or]
      · rw [hsum, List.length_cons, outDegreeSum_update_cons]
        omega
  obtain ⟨hmem, hsum⟩ := haux E (fun _ ↦ [])
  dsimp only [buildAdjM]
  refine ⟨fun u v ↦ by simpa using hmem u v, ?_⟩
  rw [hsum, outDegreeSum_eq_sum]
  simp

/-- Helper for building reversed adjacency lists in `TimeM ℕ`. -/
def buildRevAdjAuxM {n : ℕ} :
    List (Fin n × Fin n) → (Fin n → List (Fin n)) → TimeM ℕ (Fin n → List (Fin n))
  | [], adj => TimeM.tick 1 >>= fun _ ↦ pure adj
  | (u, v) :: es, adj =>
    TimeM.tick 1 >>= fun _ ↦ buildRevAdjAuxM es (Function.update adj v (u :: adj v))

/-- Build reversed adjacency lists from an edge list `E` in `E.length + 1` ticks. -/
def buildRevAdjM {n : ℕ} (E : List (Fin n × Fin n)) : TimeM ℕ (Fin n → List (Fin n)) :=
  buildRevAdjAuxM E (fun _ ↦ [])

/-- Exact time of `buildRevAdjM`. -/
theorem buildRevAdjM_time {n : ℕ} (E : List (Fin n × Fin n)) :
    (buildRevAdjM E).time = E.length + 1 := by
  have haux : ∀ (l : List (Fin n × Fin n)) (adj : Fin n → List (Fin n)),
      (buildRevAdjAuxM l adj).time = l.length + 1 := by
    intro l
    induction l with
    | nil => intro adj; simp [buildRevAdjAuxM]
    | cons e es ih =>
      rcases e with ⟨u, v⟩
      intro adj
      simp only [buildRevAdjAuxM, TimeM.time_bind, TimeM.time_tick, List.length_cons, ih]
      omega
  exact haux E _

/-- Correctness and out-degree sum of `buildRevAdjM`. -/
theorem buildRevAdjM_spec {n : ℕ} (E : List (Fin n × Fin n)) :
    (∀ u v : Fin n, v ∈ (buildRevAdjM E).ret u ↔ (v, u) ∈ E) ∧
    outDegreeSum (buildRevAdjM E).ret = E.length := by
  have haux : ∀ (l : List (Fin n × Fin n)) (adj : Fin n → List (Fin n)),
      (∀ u v : Fin n, v ∈ (buildRevAdjAuxM l adj).ret u ↔ (v, u) ∈ l ∨ v ∈ adj u) ∧
      outDegreeSum (buildRevAdjAuxM l adj).ret = l.length + outDegreeSum adj := by
    intro l
    induction l with
    | nil => intro adj; simp [buildRevAdjAuxM]
    | cons e es ih =>
      rcases e with ⟨a, b⟩
      intro adj
      simp only [buildRevAdjAuxM, TimeM.ret_bind]
      obtain ⟨hmem, hsum⟩ := ih (Function.update adj b (a :: adj b))
      refine ⟨fun u v ↦ ?_, ?_⟩
      · rw [hmem u v, List.mem_cons]
        by_cases hub : u = b
        · subst hub
          simp only [Function.update_self, List.mem_cons, Prod.mk.injEq, and_true]
          tauto
        · simp only [Function.update, hub, ↓reduceDIte, Prod.mk.injEq, and_false, false_or]
      · rw [hsum, List.length_cons, outDegreeSum_update_cons]
        omega
  obtain ⟨hmem, hsum⟩ := haux E (fun _ ↦ [])
  dsimp only [buildRevAdjM]
  refine ⟨fun u v ↦ by simpa using hmem u v, ?_⟩
  rw [hsum, outDegreeSum_eq_sum]
  simp

/-- Helper for building symmetric undirected adjacency lists of `toSimpleGraphInclusive`. -/
def buildUndirAdjAuxM {n : ℕ} :
    List (Fin n × Fin n) → (Fin n → List (Fin n)) → TimeM ℕ (Fin n → List (Fin n))
  | [], uadj => TimeM.tick 1 >>= fun _ ↦ pure uadj
  | (u, v) :: es, uadj =>
    TimeM.tick 1 >>= fun _ ↦
      if u = v then
        buildUndirAdjAuxM es uadj
      else
        let uadj1 := Function.update uadj u (v :: uadj u)
        let uadj2 := Function.update uadj1 v (u :: uadj1 v)
        buildUndirAdjAuxM es uadj2

/-- Build symmetric undirected adjacency lists for `(digraphOfEdges E).toSimpleGraphInclusive`
in `E.length + 1` ticks. -/
def buildUndirAdjM {n : ℕ} (E : List (Fin n × Fin n)) : TimeM ℕ (Fin n → List (Fin n)) :=
  buildUndirAdjAuxM E (fun _ ↦ [])

/-- Exact time of `buildUndirAdjM`. -/
theorem buildUndirAdjM_time {n : ℕ} (E : List (Fin n × Fin n)) :
    (buildUndirAdjM E).time = E.length + 1 := by
  have haux : ∀ (l : List (Fin n × Fin n)) (uadj : Fin n → List (Fin n)),
      (buildUndirAdjAuxM l uadj).time = l.length + 1 := by
    intro l
    induction l with
    | nil => intro uadj; simp [buildUndirAdjAuxM]
    | cons e es ih =>
      rcases e with ⟨u, v⟩
      intro uadj
      simp only [buildUndirAdjAuxM, TimeM.time_bind, TimeM.time_tick, List.length_cons]
      split_ifs <;> (rw [ih]; omega)
  exact haux E _

/-- Correctness and degree-sum bound of `buildUndirAdjM`. -/
theorem buildUndirAdjM_spec {n : ℕ} (E : List (Fin n × Fin n)) :
    (∀ a b : Fin n, b ∈ (buildUndirAdjM E).ret a ↔
      (digraphOfEdges E).toSimpleGraphInclusive.Adj a b) ∧
    outDegreeSum (buildUndirAdjM E).ret ≤ 2 * E.length := by
  have haux : ∀ (l : List (Fin n × Fin n)) (uadj : Fin n → List (Fin n)),
      (∀ a b : Fin n, b ∈ (buildUndirAdjAuxM l uadj).ret a ↔
        (a ≠ b ∧ ((a, b) ∈ l ∨ (b, a) ∈ l)) ∨ b ∈ uadj a) ∧
      outDegreeSum (buildUndirAdjAuxM l uadj).ret ≤ 2 * l.length + outDegreeSum uadj := by
    intro l
    induction l with
    | nil => intro uadj; simp [buildUndirAdjAuxM]
    | cons e es ih =>
      rcases e with ⟨u, v⟩
      intro uadj
      simp only [buildUndirAdjAuxM, TimeM.ret_bind, List.length_cons]
      by_cases huv : u = v
      · subst v
        simp only [↓reduceIte]
        obtain ⟨hmem, hsum⟩ := ih uadj
        refine ⟨fun a b ↦ ?_, by omega⟩
        rw [hmem a b, List.mem_cons, List.mem_cons]
        constructor
        · rintro (⟨hab, h1 | h2⟩ | h3)
          · exact Or.inl ⟨hab, Or.inl (Or.inr h1)⟩
          · exact Or.inl ⟨hab, Or.inr (Or.inr h2)⟩
          · exact Or.inr h3
        · rintro (⟨hab, (h1 | h2) | (h3 | h4)⟩ | h5)
          · exact absurd ((Prod.mk.inj h1).1.trans (Prod.mk.inj h1).2.symm) hab
          · exact Or.inl ⟨hab, Or.inl h2⟩
          · exact absurd ((Prod.mk.inj h3).2.trans (Prod.mk.inj h3).1.symm) hab
          · exact Or.inl ⟨hab, Or.inr h4⟩
          · exact Or.inr h5
      · simp only [huv, ↓reduceIte]
        let uadj1 := Function.update uadj u (v :: uadj u)
        let uadj2 := Function.update uadj1 v (u :: uadj1 v)
        obtain ⟨hmem, hsum⟩ := ih uadj2
        refine ⟨fun a b ↦ ?_, ?_⟩
        · rw [hmem a b, List.mem_cons, List.mem_cons]
          have huadj2_mem : b ∈ uadj2 a ↔ (a = u ∧ b = v) ∨ (a = v ∧ b = u) ∨ b ∈ uadj a := by
            by_cases hav : a = v
            · subst a
              simp only [uadj2, Function.update_self, List.mem_cons, uadj1, Function.update,
                Ne.symm huv, ↓reduceDIte, true_and]
              constructor
              · rintro (rfl | h)
                · exact Or.inr (Or.inl rfl)
                · exact Or.inr (Or.inr h)
              · rintro (⟨h1, _⟩ | rfl | h)
                · exact h1.elim
                · exact Or.inl rfl
                · exact Or.inr h
            · simp only [uadj2, Function.update, hav, ↓reduceDIte, false_and, false_or]
              by_cases hau : a = u
              · subst a; simp [uadj1]
              · simp [uadj1, hau]
          rw [huadj2_mem]
          constructor
          · rintro (⟨hab, h1 | h2⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h3)
            · exact Or.inl ⟨hab, Or.inl (Or.inr h1)⟩
            · exact Or.inl ⟨hab, Or.inr (Or.inr h2)⟩
            · exact Or.inl ⟨huv, Or.inl (Or.inl rfl)⟩
            · exact Or.inl ⟨Ne.symm huv, Or.inr (Or.inl rfl)⟩
            · exact Or.inr h3
          · rintro (⟨hab, (h1 | h2) | (h3 | h4)⟩ | h5)
            · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
            · exact Or.inl ⟨hab, Or.inl h2⟩
            · rcases Prod.mk.inj h3 with ⟨rfl, rfl⟩; exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
            · exact Or.inl ⟨hab, Or.inr h4⟩
            · exact Or.inr (Or.inr (Or.inr h5))
        · have hu2 : outDegreeSum uadj2 = outDegreeSum uadj + 2 := by
            rw [outDegreeSum_update_cons uadj1 v u, outDegreeSum_update_cons uadj u v]
          change outDegreeSum (buildUndirAdjAuxM es uadj2).ret ≤ _
          omega
  obtain ⟨hmem, hsum⟩ := haux E (fun _ ↦ [])
  dsimp only [buildUndirAdjM]
  refine ⟨fun a b ↦ ?_, ?_⟩
  · simpa [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj] using hmem a b
  · have hzero : outDegreeSum (fun _ : Fin n ↦ ([] : List (Fin n))) = 0 := by
      rw [outDegreeSum_eq_sum]; simp
    omega

/-- Filter an edge list `E` in `E.length + 1` ticks. -/
def filterEdgesM {α : Type*} (p : α → Bool) : List α → TimeM ℕ (List α)
  | [] => TimeM.tick 1 >>= fun _ ↦ pure []
  | x :: xs =>
    TimeM.tick 1 >>= fun _ ↦
      filterEdgesM p xs >>= fun ys ↦
        pure (if p x then x :: ys else ys)

/-- Exact return value and time of `filterEdgesM`. -/
theorem filterEdgesM_spec {α : Type*} (p : α → Bool) (l : List α) :
    (filterEdgesM p l).ret = l.filter p ∧ (filterEdgesM p l).time = l.length + 1 := by
  induction l with
  | nil => simp [filterEdgesM]
  | cons x xs ih =>
    simp only [filterEdgesM, TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_tick,
      TimeM.time_pure, List.filter_cons, List.length_cons, ih.1, ih.2]
    exact ⟨by cases p x <;> simp, by omega⟩

/-- Map `Prod.swap` across an edge list in `l.length + 1` ticks. -/
def mapSwapM {n : ℕ} : List (Fin n × Fin n) → TimeM ℕ (List (Fin n × Fin n))
  | [] => TimeM.tick 1 >>= fun _ ↦ pure []
  | e :: es =>
    TimeM.tick 1 >>= fun _ ↦
      mapSwapM es >>= fun ys ↦
        pure (e.swap :: ys)

/-- Exact return value and time of `mapSwapM`. -/
theorem mapSwapM_spec {n : ℕ} (l : List (Fin n × Fin n)) :
    (mapSwapM l).ret = l.map Prod.swap ∧ (mapSwapM l).time = l.length + 1 := by
  induction l with
  | nil => simp [mapSwapM]
  | cons e es ih =>
    simp only [mapSwapM, TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_tick,
      TimeM.time_pure, List.map_cons, List.length_cons, ih.1, ih.2]
    exact ⟨trivial, by omega⟩

/-- Helper for linear-time deduplication of an edge list using a `Finset` seen set. -/
def dedupEdgesAuxM {n : ℕ} :
    List (Fin n × Fin n) → Finset (Fin n × Fin n) → List (Fin n × Fin n) →
      TimeM ℕ (List (Fin n × Fin n))
  | [], _, acc => TimeM.tick 1 >>= fun _ ↦ pure acc
  | e :: es, seen, acc =>
    TimeM.tick 1 >>= fun _ ↦
      if e ∈ seen then
        dedupEdgesAuxM es seen acc
      else
        dedupEdgesAuxM es (insert e seen) (e :: acc)

/-- Deduplicate an edge list `E` in `E.length + 1` ticks. -/
def dedupEdgesM {n : ℕ} (E : List (Fin n × Fin n)) : TimeM ℕ (List (Fin n × Fin n)) :=
  dedupEdgesAuxM E ∅ []

/-- Exact spec and time of `dedupEdgesM`. -/
theorem dedupEdgesM_spec {n : ℕ} (E : List (Fin n × Fin n)) :
    (dedupEdgesM E).ret.Nodup ∧
    (dedupEdgesM E).ret.length ≤ E.length ∧
    (∀ e : Fin n × Fin n, e ∈ (dedupEdgesM E).ret ↔ e ∈ E) ∧
    (dedupEdgesM E).time = E.length + 1 := by
  have haux : ∀ (l acc : List (Fin n × Fin n)) (seen : Finset (Fin n × Fin n)),
      acc.Nodup → (∀ x, x ∈ acc ↔ x ∈ seen) →
      (dedupEdgesAuxM l seen acc).ret.Nodup ∧
      (dedupEdgesAuxM l seen acc).ret.length ≤ l.length + acc.length ∧
      (∀ e, e ∈ (dedupEdgesAuxM l seen acc).ret ↔ e ∈ l ∨ e ∈ acc) ∧
      (dedupEdgesAuxM l seen acc).time = l.length + 1 := by
    intro l
    induction l with
    | nil =>
      intro acc seen hnd _
      simp [dedupEdgesAuxM, hnd]
    | cons x xs ih =>
      intro acc seen hnd hseen
      by_cases hx : x ∈ seen
      · simp only [dedupEdgesAuxM, hx, ↓reduceIte, TimeM.ret_bind, TimeM.time_bind,
          TimeM.time_tick, List.length_cons]
        obtain ⟨h1, h2, h3, h4⟩ := ih acc seen hnd hseen
        refine ⟨h1, by omega, fun e ↦ ?_, by omega⟩
        rw [h3 e, List.mem_cons]
        have hxacc : x ∈ acc := (hseen x).mpr hx
        exact ⟨fun h ↦ h.elim (fun hxs ↦ Or.inl (Or.inr hxs)) Or.inr,
          fun h ↦ by
            rcases h with (rfl | hxs) | hacc
            · exact Or.inr hxacc
            · exact Or.inl hxs
            · exact Or.inr hacc⟩
      · simp only [dedupEdgesAuxM, hx, ↓reduceIte, TimeM.ret_bind, TimeM.time_bind,
          TimeM.time_tick, List.length_cons]
        have hxacc : x ∉ acc := fun h ↦ hx ((hseen x).mp h)
        obtain ⟨h1, h2, h3, h4⟩ := ih (x :: acc) (insert x seen)
          (List.nodup_cons.mpr ⟨hxacc, hnd⟩)
          (fun y ↦ by simp [List.mem_cons, Finset.mem_insert, hseen y])
        refine ⟨h1, by simp only [List.length_cons] at h2; omega, fun e ↦ ?_, by omega⟩
        rw [h3 e, List.mem_cons, List.mem_cons]
        tauto
  obtain ⟨h1, h2, h3, h4⟩ := haux E [] ∅ List.nodup_nil (by simp)
  dsimp only [dedupEdgesM]
  exact ⟨h1, by simpa using h2, fun e ↦ by simpa using h3 e, h4⟩

/-! ### Part 2: Constructive `O(n^2 m)` Lovász Peeling for Two Disjoint Out-Arborescences -/

/-- Fast scan of `E'` for a crossing arc `(u, v)` from `R` to `V \ R` that does not belong to the
current spanning out-tree (indicated by `parent v ≠ some u`). -/
def findNonTreeCrossM {n : ℕ} (R : Finset (Fin n)) (parent : Fin n → Option (Fin n)) :
    List (Fin n × Fin n) → TimeM ℕ (Option (Fin n × Fin n))
  | [] => TimeM.tick 1 >>= fun _ ↦ pure none
  | (u, v) :: es =>
    TimeM.tick 1 >>= fun _ ↦
      if u ∈ R ∧ v ∉ R ∧ parent v ≠ some u then
        pure (some (u, v))
      else
        findNonTreeCrossM R parent es

private theorem findNonTreeCrossM_spec {n : ℕ} (R : Finset (Fin n))
    (parent : Fin n → Option (Fin n)) (l : List (Fin n × Fin n)) :
    (findNonTreeCrossM R parent l).time ≤ l.length + 1 ∧
    (∀ e, (findNonTreeCrossM R parent l).ret = some e →
      e ∈ l ∧ e.1 ∈ R ∧ e.2 ∉ R ∧ parent e.2 ≠ some e.1) ∧
    ((findNonTreeCrossM R parent l).ret = none →
      ∀ e ∈ l, e.1 ∈ R → e.2 ∉ R → parent e.2 = some e.1) := by
  induction l with
  | nil => simp [findNonTreeCrossM]
  | cons x xs ih =>
    rcases x with ⟨u, v⟩
    simp only [findNonTreeCrossM, TimeM.time_bind, TimeM.time_tick, TimeM.ret_bind,
      List.length_cons]
    split_ifs with h
    · simp only [TimeM.time_pure, TimeM.ret_pure]
      refine ⟨by omega, fun e he ↦ ?_, fun hnone ↦ by simp at hnone⟩
      rcases Option.some.inj he with rfl
      exact ⟨List.mem_cons_self .., h.1, h.2.1, h.2.2⟩
    · obtain ⟨htime, hsome, hnone⟩ := ih
      refine ⟨by omega, fun e he ↦ ?_, fun hn e he hu hv ↦ ?_⟩
      · obtain ⟨h1, h2, h3, h4⟩ := hsome e he
        exact ⟨List.mem_cons_of_mem _ h1, h2, h3, h4⟩
      · rcases List.mem_cons.mp he with rfl | he'
        · by_contra hne; exact h ⟨hu, hv, hne⟩
        · exact hnone hn e he' hu hv

/-- Fallback scan over the `≤ n - 1` tree arcs `cand`: test each crossing arc `e` by running one
DFS from `r` on `E' \ {e}`. -/
def findTreeCrossM {n : ℕ} (r : Fin n) (R : Finset (Fin n)) (E' : List (Fin n × Fin n)) :
    List (Fin n × Fin n) → TimeM ℕ (Option (Fin n × Fin n))
  | [] => TimeM.tick 1 >>= fun _ ↦ pure none
  | e :: es =>
    TimeM.tick 1 >>= fun _ ↦
      if e.1 ∈ R ∧ e.2 ∉ R then
        filterEdgesM (fun x ↦ decide (x ≠ e)) E' >>= fun E'' ↦
          buildAdjM E'' >>= fun adj'' ↦
            dfsTreeM adj'' r >>= fun s'' ↦
              if s''.visited.card = n then
                pure (some e)
              else
                findTreeCrossM r R E' es
      else
        findTreeCrossM r R E' es

private theorem findTreeCrossM_spec {n : ℕ} (r : Fin n) (R : Finset (Fin n))
    (E' : List (Fin n × Fin n)) (cand : List (Fin n × Fin n)) :
    (findTreeCrossM r R E' cand).time ≤ 1 + cand.length * (4 + 2 * n + 4 * E'.length) ∧
    (∀ e, (findTreeCrossM r R E' cand).ret = some e →
      e ∈ cand ∧ e.1 ∈ R ∧ e.2 ∉ R ∧
      ∀ v : Fin n, ReflTransGen (deleteEdge (digraphOfEdges E') e).Adj r v) ∧
    ((findTreeCrossM r R E' cand).ret = none →
      ∀ e ∈ cand, e.1 ∈ R → e.2 ∉ R →
        ¬ ∀ v : Fin n, ReflTransGen (deleteEdge (digraphOfEdges E') e).Adj r v) := by
  induction cand with
  | nil => simp [findTreeCrossM]
  | cons e es ih =>
    obtain ⟨htime_ih, hsome_ih, hnone_ih⟩ := ih
    simp only [findTreeCrossM, TimeM.time_bind, TimeM.time_tick, TimeM.ret_bind, List.length_cons]
    split_ifs with hcross
    · simp only [TimeM.time_bind, TimeM.ret_bind]
      have hfilt := filterEdgesM_spec (fun x ↦ decide (x ≠ e)) E'
      set E'' := (filterEdgesM (fun x ↦ decide (x ≠ e)) E').ret
      have hE''_len : E''.length ≤ E'.length := hfilt.1 ▸ List.length_filter_le _ _
      have hadj_time := buildAdjM_time E''
      have hadj_spec := buildAdjM_spec E''
      set adj'' := (buildAdjM E'').ret
      have hdg_eq : digraphOfEdges E'' = deleteEdge (digraphOfEdges E') e := by
        rw [show E'' = E'.filter (fun x ↦ decide (x ≠ e)) from hfilt.1,
          digraphOfEdges_filter_ne]
      have hadj_iff : ∀ u v : Fin n, v ∈ adj'' u ↔ (deleteEdge (digraphOfEdges E') e).Adj u v := by
        intro u v; rw [← hdg_eq, digraphOfEdges_adj]; exact hadj_spec.1 u v
      have hdfs_time : (dfsTreeM adj'' r).time ≤ 1 + 2 * n + 2 * E'.length := by
        have h1 := dfsTreeM_time_le adj'' r
        rw [hadj_spec.2] at h1
        omega
      set s'' := (dfsTreeM adj'' r).ret
      have hcard_iff : s''.visited.card = n ↔
          ∀ v : Fin n, ReflTransGen (deleteEdge (digraphOfEdges E') e).Adj r v := by
        constructor
        · intro hc v
          have huniv : s''.visited = Finset.univ :=
            Finset.eq_univ_of_card _ (by rw [Fintype.card_fin]; exact hc)
          exact (dfsTreeM_mem_visited_iff hadj_iff r v).mp (huniv ▸ Finset.mem_univ v)
        · intro hall
          have huniv : s''.visited = Finset.univ := by
            ext v; simp [s'', dfsTreeM_mem_visited_iff hadj_iff r v, hall v]
          rw [huniv, Finset.card_univ, Fintype.card_fin]
      by_cases hcard : s''.visited.card = n
      · simp only [s'', hcard, ↓reduceIte, TimeM.time_pure, TimeM.ret_pure]
        refine ⟨?_, fun e' he' ↦ ?_, fun hn ↦ by simp at hn⟩
        · have hmul : (es.length + 1) * (4 + 2 * n + 4 * E'.length) =
              es.length * (4 + 2 * n + 4 * E'.length) + (4 + 2 * n + 4 * E'.length) := by
            rw [Nat.add_mul, Nat.one_mul]
          omega
        · rcases Option.some.inj he' with rfl
          exact ⟨List.mem_cons_self .., hcross.1, hcross.2, hcard_iff.mp hcard⟩
      · simp only [s'', hcard, ↓reduceIte]
        refine ⟨?_, fun e' he' ↦ ?_, fun hn e' he' hu hv ↦ ?_⟩
        · have hmul : (es.length + 1) * (4 + 2 * n + 4 * E'.length) =
              es.length * (4 + 2 * n + 4 * E'.length) + (4 + 2 * n + 4 * E'.length) := by
            rw [Nat.add_mul, Nat.one_mul]
          omega
        · obtain ⟨h1, h2, h3, h4⟩ := hsome_ih e' he'
          exact ⟨List.mem_cons_of_mem _ h1, h2, h3, h4⟩
        · rcases List.mem_cons.mp he' with rfl | he''
          · exact fun hall ↦ hcard (hcard_iff.mpr hall)
          · exact hnone_ih hn e' he'' hu hv
    · refine ⟨?_, fun e' he' ↦ ?_, fun hn e' he' hu hv ↦ ?_⟩
      · have hmul : (es.length + 1) * (4 + 2 * n + 4 * E'.length) =
            es.length * (4 + 2 * n + 4 * E'.length) + (4 + 2 * n + 4 * E'.length) := by
          rw [Nat.add_mul, Nat.one_mul]
        omega
      · obtain ⟨h1, h2, h3, h4⟩ := hsome_ih e' he'
        exact ⟨List.mem_cons_of_mem _ h1, h2, h3, h4⟩
      · rcases List.mem_cons.mp he' with rfl | he''
        · exact absurd ⟨hu, hv⟩ hcross
        · exact hnone_ih hn e' he'' hu hv

/-- One peeling step of constructive Lovász peeling (`k = 2`): given current partial
out-arborescence `(R, Aset)`, returns a crossing arc `(u, v)` from `R` to `V \ R` in `E_G \ Aset`
whose deletion preserves reachability of every vertex from `r`. -/
def peelOneStepM {n : ℕ} (E_G : List (Fin n × Fin n)) (r : Fin n)
    (R : Finset (Fin n)) (Aset : Finset (Fin n × Fin n)) :
    TimeM ℕ (Option (Fin n × Fin n)) :=
  filterEdgesM (fun e ↦ decide (e ∉ Aset)) E_G >>= fun E' ↦
    buildAdjM E' >>= fun adj' ↦
      dfsTreeM adj' r >>= fun s ↦
        findNonTreeCrossM R s.parent E' >>= fun opt ↦
          match opt with
          | some e => pure (some e)
          | none => findTreeCrossM r R E' s.edges

private theorem peelOneStepM_spec {n : ℕ} {E_G : List (Fin n × Fin n)} {r : Fin n}
    {R : Finset (Fin n)} {Aset : Finset (Fin n × Fin n)}
    (h2ec : IsTwoEdgeConnected (digraphOfEdges E_G))
    (hF : IsPartialOutArborescence (digraphOfEdges E_G) r R Aset)
    (hreach : ∀ v : Fin n,
      ReflTransGen (deleteEdges (digraphOfEdges E_G) (Aset : Set (Fin n × Fin n))).Adj r v)
    (hproper : ∃ w : Fin n, w ∉ R) :
    (peelOneStepM E_G r R Aset).time ≤
      5 + 2 * n + 5 * E_G.length + n * (4 + 2 * n + 4 * E_G.length) ∧
    ∃ e : Fin n × Fin n, (peelOneStepM E_G r R Aset).ret = some e ∧
      e ∈ E_G ∧ e ∉ Aset ∧ e.1 ∈ R ∧ e.2 ∉ R ∧
      ∀ v : Fin n, ReflTransGen
        (deleteEdges (digraphOfEdges E_G) (insert e (Aset : Set (Fin n × Fin n)))).Adj r v := by
  let D := digraphOfEdges E_G
  let D' := deleteEdges D (Aset : Set (Fin n × Fin n))
  simp only [peelOneStepM, TimeM.time_bind, TimeM.ret_bind]
  have hfilt := filterEdgesM_spec (fun e ↦ decide (e ∉ Aset)) E_G
  set E' := (filterEdgesM (fun e ↦ decide (e ∉ Aset)) E_G).ret
  have hE'_eq : E' = E_G.filter (fun e ↦ decide (e ∉ Aset)) := hfilt.1
  have hE'_len : E'.length ≤ E_G.length := hE'_eq ▸ List.length_filter_le _ _
  have hD'_eq : digraphOfEdges E' = D' := hE'_eq ▸ digraphOfEdges_filter_notMem E_G Aset
  have hadj_time := buildAdjM_time E'
  have hadj_spec := buildAdjM_spec E'
  set adj' := (buildAdjM E').ret
  have hadj_iff : ∀ u v : Fin n, v ∈ adj' u ↔ D'.Adj u v := by
    intro u v; rw [← hD'_eq, digraphOfEdges_adj]; exact hadj_spec.1 u v
  have hdfs_time : (dfsTreeM adj' r).time ≤ 1 + 2 * n + 2 * E_G.length := by
    have h1 := dfsTreeM_time_le adj' r; rw [hadj_spec.2] at h1; omega
  obtain ⟨hT_arb, hT_len, hT_par⟩ := dfsTreeM_isSpanningOutArborescence hadj_iff r hreach
  set s := (dfsTreeM adj' r).ret
  obtain ⟨hnt_time, hnt_some, hnt_none⟩ := findNonTreeCrossM_spec R s.parent E'
  have hdel_ins : ∀ e : Fin n × Fin n,
      deleteEdges D (insert e (Aset : Set (Fin n × Fin n))) = deleteEdge D' e := by
    intro e
    ext a b
    simp only [D', deleteEdges_adj, deleteEdge_adj, Set.mem_insert_iff, not_or]
    tauto
  cases hopt : (findNonTreeCrossM R s.parent E').ret with
  | some e =>
    simp only [TimeM.time_pure, TimeM.ret_pure]
    obtain ⟨heE', huR, hvR, hpar_ne⟩ := hnt_some e hopt
    have he_mem : e ∈ E_G ∧ e ∉ Aset := by
      rw [hE'_eq, List.mem_filter] at heE'
      exact ⟨heE'.1, by simpa using heE'.2⟩
    refine ⟨by omega, e, rfl, he_mem.1, he_mem.2, huR, hvR, fun v ↦ ?_⟩
    rw [hdel_ins e]
    have hT_sub : ∀ a b : Fin n, (a, b) ∈ s.edges.toFinset → (deleteEdge D' e).Adj a b := by
      intro a b hab
      have hab' : (a, b) ∈ s.edges := List.mem_toFinset.mp hab
      have hadjD' : D'.Adj a b :=
        (((isSpanningOutArborescence_iff _ _ _).mp hT_arb |>
          (isPartialOutArborescence_iff _ _ _ _).mp).2.1 (a, b) hab).1
      refine (deleteEdge_adj D' e a b).mpr ⟨hadjD', fun heq ↦ ?_⟩
      have hpar := (hT_par a b).mpr hab'
      rcases e with ⟨ea, eb⟩
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      exact hpar_ne hpar
    have hreach_T :=
      ((isPartialOutArborescence_iff _ _ _ _).mp
        ((isSpanningOutArborescence_iff _ _ _).mp hT_arb)).2.2.2 v (Finset.mem_univ v)
    exact ReflTransGen.mono hT_sub r v hreach_T
  | none =>
    obtain ⟨htc_time, htc_some, htc_none⟩ := findTreeCrossM_spec r R E' s.edges
    have htc_bound : (findTreeCrossM r R E' s.edges).time ≤
        1 + n * (4 + 2 * n + 4 * E_G.length) := by
      have h1 : s.edges.length ≤ n := by omega
      have h2 : 4 + 2 * n + 4 * E'.length ≤ 4 + 2 * n + 4 * E_G.length := by omega
      calc (findTreeCrossM r R E' s.edges).time
          ≤ 1 + s.edges.length * (4 + 2 * n + 4 * E'.length) := htc_time
        _ ≤ 1 + n * (4 + 2 * n + 4 * E_G.length) :=
            Nat.add_le_add_left (Nat.mul_le_mul h1 h2) 1
    refine ⟨?_, ?_⟩
    · have hft := hfilt.2
      change (filterEdgesM (fun e ↦ decide (e ∉ Aset)) E_G).time +
        ((buildAdjM E').time + ((dfsTreeM adj' r).time +
          ((findNonTreeCrossM R s.parent E').time + (findTreeCrossM r R E' s.edges).time))) ≤ _
      omega
    cases hres : (findTreeCrossM r R E' s.edges).ret with
    | some e =>
      obtain ⟨heT, huR, hvR, hreach_e⟩ := htc_some e hres
      have heD' : D'.Adj e.1 e.2 :=
        (((isSpanningOutArborescence_iff _ _ _).mp hT_arb |>
          (isPartialOutArborescence_iff _ _ _ _).mp).2.1 e (List.mem_toFinset.mpr heT)).1
      rcases (deleteEdges_adj D (Aset : Set (Fin n × Fin n)) e.1 e.2).mp heD' with ⟨heD, heA⟩
      refine ⟨e, rfl, heD, fun h ↦ heA (Finset.mem_coe.mpr h), huR, hvR, fun v ↦ ?_⟩
      rw [hdel_ins e, ← hD'_eq]
      exact hreach_e v
    | none =>
      exfalso
      -- By `exists_peel_step` (`k = 2`), a valid crossing arc exists, and it must lie in `s.edges`!
      have hD_cut : ∀ S : Finset (Fin n), S.Nonempty → r ∉ S → 2 ≤ cutInDeg D S := fun S hne hrS ↦
        k_le_cutInDeg_of_isKEdgeConnected
          ((isTwoEdgeConnected_iff_isKEdgeConnected_two D).mp h2ec) hne hrS
      have hD'_cut : ∀ S : Finset (Fin n), S.Nonempty → r ∉ S → 1 ≤ cutInDeg D' S :=
        (forall_reachable_from_iff_one_le_cutInDeg D' r).mp hreach
      obtain ⟨u, v, huR, hvR, hDuv, hinv_uv⟩ :=
        exists_peel_step (k := 2) (by omega) hD_cut hF hD'_cut hproper
      have huv_notA : (u, v) ∉ Aset := fun h ↦
        hvR (((isPartialOutArborescence_iff _ _ _ _).mp hF).2.1 (u, v) h).2.2
      have huv_E' : (u, v) ∈ E' := by
        rw [hE'_eq, List.mem_filter]
        exact ⟨hDuv, by simpa using huv_notA⟩
      have huv_par : s.parent v = some u := hnt_none hopt (u, v) huv_E' huR hvR
      have huv_T : (u, v) ∈ s.edges := (hT_par u v).mp huv_par
      have hreach_uv : ∀ w : Fin n,
          ReflTransGen (deleteEdge (digraphOfEdges E') (u, v)).Adj r w := by
        rw [hD'_eq, ← hdel_ins (u, v)]
        exact (forall_reachable_from_iff_one_le_cutInDeg _ r).mpr hinv_uv
      exact htc_none hres (u, v) huv_T huR hvR hreach_uv

/-- Loop executing `steps` steps of `peelOneStepM` to build a spanning out-arborescence. -/
def peelLoopM {n : ℕ} (E_G : List (Fin n × Fin n)) (r : Fin n) :
    ℕ → Finset (Fin n) → List (Fin n × Fin n) → Finset (Fin n × Fin n) →
      TimeM ℕ (List (Fin n × Fin n) × Finset (Fin n × Fin n))
  | 0, _, A, Aset => TimeM.tick 1 >>= fun _ ↦ pure (A, Aset)
  | steps + 1, R, A, Aset =>
    peelOneStepM E_G r R Aset >>= fun opt ↦
      match opt with
      | none => pure (A, Aset)
      | some e => peelLoopM E_G r steps (insert e.2 R) (e :: A) (insert e Aset)

/-- Constructively peel two arc-disjoint spanning out-arborescences `(T₁, T₂)` rooted at `r`
from a `2`-edge-connected digraph given by edge list `E_G`. -/
def findTwoOutArbsM {n : ℕ} (E_G : List (Fin n × Fin n)) (r : Fin n) :
    TimeM ℕ (List (Fin n × Fin n) × List (Fin n × Fin n)) :=
  peelLoopM E_G r (n - 1) {r} [] ∅ >>= fun ⟨T₁, T₁set⟩ ↦
    filterEdgesM (fun e ↦ decide (e ∉ T₁set)) E_G >>= fun E_rem ↦
      buildAdjM E_rem >>= fun adj_rem ↦
        dfsTreeM adj_rem r >>= fun s₂ ↦
          pure (T₁, s₂.edges)

private theorem findTwoOutArbsM_spec {n : ℕ} {E_G : List (Fin n × Fin n)} {r : Fin n}
    (h2ec : IsTwoEdgeConnected (digraphOfEdges E_G)) :
    let res := (findTwoOutArbsM E_G r).ret
    IsSpanningOutArborescence (digraphOfEdges E_G) r res.1.toFinset ∧
    IsSpanningOutArborescence (digraphOfEdges E_G) r res.2.toFinset ∧
    Disjoint res.1.toFinset res.2.toFinset ∧
    res.1.length + 1 = n ∧ res.2.length + 1 = n ∧
    (findTwoOutArbsM E_G r).time ≤
      4 + 2 * n + 4 * E_G.length +
        n * (5 + 2 * n + 5 * E_G.length + n * (4 + 2 * n + 4 * E_G.length)) := by
  let D := digraphOfEdges E_G
  have hloop : ∀ (steps : ℕ) (R : Finset (Fin n)) (A : List (Fin n × Fin n))
      (Aset : Finset (Fin n × Fin n)),
      R.card + steps = n →
      A.toFinset = Aset → A.length = Aset.card →
      IsPartialOutArborescence D r R Aset →
      (∀ v : Fin n, ReflTransGen (deleteEdges D (Aset : Set (Fin n × Fin n))).Adj r v) →
      let out := (peelLoopM E_G r steps R A Aset).ret
      IsSpanningOutArborescence D r out.2 ∧
      out.1.toFinset = out.2 ∧ out.1.length = out.2.card ∧
      (∀ v : Fin n, ReflTransGen (deleteEdges D (out.2 : Set (Fin n × Fin n))).Adj r v) ∧
      (peelLoopM E_G r steps R A Aset).time ≤
        1 + steps * (5 + 2 * n + 5 * E_G.length + n * (4 + 2 * n + 4 * E_G.length)) := by
    intro steps
    induction steps with
    | zero =>
      intro R A Aset hcard hto hlen hF hreach
      simp only [peelLoopM, TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_tick,
        TimeM.time_pure]
      have huniv : R = Finset.univ :=
        Finset.eq_univ_of_card _ (by rw [Fintype.card_fin]; omega)
      subst huniv
      exact ⟨(isSpanningOutArborescence_iff D r Aset).mpr hF, hto, hlen, hreach, by omega⟩
    | succ steps ih =>
      intro R A Aset hcard hto hlen hF hreach
      have hproper : ∃ w : Fin n, w ∉ R := by
        by_contra hall
        push Not at hall
        have huniv : R = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
        rw [huniv, Finset.card_univ, Fintype.card_fin] at hcard
        omega
      obtain ⟨htime1, e, hopt, heD, heA, huR, hvR, hreach'⟩ :=
        peelOneStepM_spec h2ec hF hreach hproper
      simp only [peelLoopM, TimeM.ret_bind, TimeM.time_bind, hopt]
      have hcard' : (insert e.2 R).card + steps = n := by
        rw [Finset.card_insert_of_notMem hvR]; omega
      have hto' : (e :: A).toFinset = insert e Aset := by simp [hto]
      have hlen' : (e :: A).length = (insert e Aset).card := by
        rw [List.length_cons, Finset.card_insert_of_notMem heA, hlen]
      have hF' : IsPartialOutArborescence D r (insert e.2 R) (insert e Aset) :=
        hF.insert_arc huR hvR heD
      have hreach'' : ∀ v : Fin n,
          ReflTransGen (deleteEdges D ((insert e Aset : Finset (Fin n × Fin n)) :
            Set (Fin n × Fin n))).Adj r v := by
        simpa only [Finset.coe_insert] using hreach'
      obtain ⟨hsp, hto_f, hlen_f, hreach_f, htime_ih⟩ :=
        ih (insert e.2 R) (e :: A) (insert e Aset) hcard' hto' hlen' hF' hreach''
      refine ⟨hsp, hto_f, hlen_f, hreach_f, ?_⟩
      have hmul : (steps + 1) * (5 + 2 * n + 5 * E_G.length + n * (4 + 2 * n + 4 * E_G.length)) =
          steps * (5 + 2 * n + 5 * E_G.length + n * (4 + 2 * n + 4 * E_G.length)) +
          (5 + 2 * n + 5 * E_G.length + n * (4 + 2 * n + 4 * E_G.length)) := by
        rw [Nat.add_mul, Nat.one_mul]
      omega
  have hF0 : IsPartialOutArborescence D r {r} ∅ := by
    rw [isPartialOutArborescence_iff]
    exact ⟨Finset.mem_singleton_self r, by simp, by simp, fun v hv ↦ by
      rw [Finset.mem_singleton.mp hv]⟩
  have hreach0 : ∀ v : Fin n,
      ReflTransGen
        (deleteEdges D ((∅ : Finset (Fin n × Fin n)) : Set (Fin n × Fin n))).Adj r v := by
    intro v
    simp only [Finset.coe_empty, deleteEdges_empty]
    exact (isStronglyConnected_iff D).mp ((isTwoEdgeConnected_iff D).mp h2ec).1 r v
  have hn_pos : 1 ≤ n := Nat.pos_of_ne_zero (Fin.pos r).ne'
  obtain ⟨hT1_sp, hT1_to, hT1_len, hT1_reach, hT1_time⟩ :=
    hloop (n - 1) {r} [] ∅ (by simp only [Finset.card_singleton]; omega) (by simp) (by simp)
      hF0 hreach0
  simp only [findTwoOutArbsM, TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_pure]
  set T₁ := (peelLoopM E_G r (n - 1) {r} [] ∅).ret.1
  set T₁set := (peelLoopM E_G r (n - 1) {r} [] ∅).ret.2
  have hfilt := filterEdgesM_spec (fun e ↦ decide (e ∉ T₁set)) E_G
  set E_rem := (filterEdgesM (fun e ↦ decide (e ∉ T₁set)) E_G).ret
  have hErem_eq : E_rem = E_G.filter (fun e ↦ decide (e ∉ T₁set)) := hfilt.1
  have hErem_len : E_rem.length ≤ E_G.length := hErem_eq ▸ List.length_filter_le _ _
  have hDrem_eq : digraphOfEdges E_rem = deleteEdges D (T₁set : Set (Fin n × Fin n)) :=
    hErem_eq ▸ digraphOfEdges_filter_notMem E_G T₁set
  have hadj_time := buildAdjM_time E_rem
  have hadj_spec := buildAdjM_spec E_rem
  set adj_rem := (buildAdjM E_rem).ret
  have hadj_iff : ∀ u v : Fin n, v ∈ adj_rem u ↔
      (deleteEdges D (T₁set : Set (Fin n × Fin n))).Adj u v := by
    intro u v; rw [← hDrem_eq, digraphOfEdges_adj]; exact hadj_spec.1 u v
  have hdfs_time : (dfsTreeM adj_rem r).time ≤ 1 + 2 * n + 2 * E_G.length := by
    have h1 := dfsTreeM_time_le adj_rem r; rw [hadj_spec.2] at h1; omega
  obtain ⟨hT2_del, hT2_len, -⟩ := dfsTreeM_isSpanningOutArborescence hadj_iff r hT1_reach
  set T₂ := (dfsTreeM adj_rem r).ret.edges
  have hT2_sp : IsSpanningOutArborescence D r T₂.toFinset := by
    rcases (isPartialOutArborescence_iff _ _ _ _).mp
      ((isSpanningOutArborescence_iff _ _ _).mp hT2_del) with ⟨hr, hA, hcard, hreach⟩
    rw [isSpanningOutArborescence_iff, isPartialOutArborescence_iff]
    exact ⟨hr, fun e he ↦ ⟨((deleteEdges_adj D _ e.1 e.2).mp (hA e he).1).1, (hA e he).2⟩,
      hcard, hreach⟩
  have hdisj : Disjoint T₁.toFinset T₂.toFinset := by
    rw [hT1_to, Finset.disjoint_left]
    intro e he1 he2
    have hdel_adj :=
      ((isPartialOutArborescence_iff _ _ _ _).mp
        ((isSpanningOutArborescence_iff _ _ _).mp hT2_del)).2.1 e he2 |>.1
    exact ((deleteEdges_adj D _ e.1 e.2).mp hdel_adj).2 (Finset.mem_coe.mpr he1)
  have hT1_len_n : T₁.length + 1 = n := by
    have hc := ((isPartialOutArborescence_iff _ _ _ _).mp
      ((isSpanningOutArborescence_iff _ _ _).mp hT1_sp)).2.2.1
    rw [Finset.card_univ, Fintype.card_fin] at hc
    omega
  have hmul_le : (n - 1) * (5 + 2 * n + 5 * E_G.length + n * (4 + 2 * n + 4 * E_G.length)) ≤
      n * (5 + 2 * n + 5 * E_G.length + n * (4 + 2 * n + 4 * E_G.length)) :=
    Nat.mul_le_mul_right _ (Nat.sub_le n 1)
  refine ⟨hT1_to.symm ▸ hT1_sp, hT2_sp, hdisj, hT1_len_n, hT2_len, by omega⟩

/-- Compute a sparse `2`-edge-connected spanning subgraph edge list `U₀` (`|U₀| ≤ 4 * n`, `Nodup`)
by taking the union of two arc-disjoint out-arborescences and two arc-disjoint in-arborescences. -/
def findSparse2ECM {n : ℕ} (E_G : List (Fin n × Fin n)) (r : Fin n) :
    TimeM ℕ (List (Fin n × Fin n)) :=
  findTwoOutArbsM E_G r >>= fun ⟨T₁p, T₂p⟩ ↦
    mapSwapM E_G >>= fun E_rev ↦
      findTwoOutArbsM E_rev r >>= fun ⟨T₁m, T₂m⟩ ↦
        mapSwapM T₁m >>= fun T₁mr ↦
          mapSwapM T₂m >>= fun T₂mr ↦
            dedupEdgesM (T₁p ++ T₂p ++ T₁mr ++ T₂mr)

private theorem findSparse2ECM_spec {n : ℕ} {E_G : List (Fin n × Fin n)} {r : Fin n}
    (h2ec : IsTwoEdgeConnected (digraphOfEdges E_G)) :
    let U₀ := (findSparse2ECM E_G r).ret
    U₀.Nodup ∧
    U₀.length ≤ 4 * n ∧
    digraphOfEdges U₀ ≤ digraphOfEdges E_G ∧
    IsTwoEdgeConnected (digraphOfEdges U₀) ∧
    (findSparse2ECM E_G r).time ≤
      12 + 12 * n + 9 * E_G.length +
        2 * n * (5 + 2 * n + 5 * E_G.length + n * (4 + 2 * n + 4 * E_G.length)) := by
  let D := digraphOfEdges E_G
  obtain ⟨hT1p, hT2p, hdisj_p, hlen1p, hlen2p, htime_p⟩ := findTwoOutArbsM_spec (r := r) h2ec
  have hswapG := mapSwapM_spec E_G
  set E_rev := (mapSwapM E_G).ret
  have hErev_eq : E_rev = E_G.map Prod.swap := hswapG.1
  have hErev_len : E_rev.length = E_G.length := hErev_eq ▸ List.length_map _
  have h2ec_rev : IsTwoEdgeConnected (digraphOfEdges E_rev) := by
    rw [hErev_eq, digraphOfEdges_map_swap, isTwoEdgeConnected_iff_isKEdgeConnected_two]
    exact isKEdgeConnected_reverse ((isTwoEdgeConnected_iff_isKEdgeConnected_two D).mp h2ec)
  obtain ⟨hT1m, hT2m, hdisj_m, hlen1m, hlen2m, htime_m⟩ := findTwoOutArbsM_spec (r := r) h2ec_rev
  simp only [findSparse2ECM, TimeM.ret_bind, TimeM.time_bind]
  set T₁p := (findTwoOutArbsM E_G r).ret.1
  set T₂p := (findTwoOutArbsM E_G r).ret.2
  set T₁m := (findTwoOutArbsM E_rev r).ret.1
  set T₂m := (findTwoOutArbsM E_rev r).ret.2
  have hsw1 := mapSwapM_spec T₁m
  have hsw2 := mapSwapM_spec T₂m
  set T₁mr := (mapSwapM T₁m).ret
  set T₂mr := (mapSwapM T₂m).ret
  have hT1mr_eq : T₁mr = T₁m.map Prod.swap := hsw1.1
  have hT2mr_eq : T₂mr = T₂m.map Prod.swap := hsw2.1
  have hdedup := dedupEdgesM_spec (T₁p ++ T₂p ++ T₁mr ++ T₂mr)
  set U₀ := (dedupEdgesM (T₁p ++ T₂p ++ T₁mr ++ T₂mr)).ret
  have hconcat_len : (T₁p ++ T₂p ++ T₁mr ++ T₂mr).length ≤ 4 * n := by
    simp only [List.length_append, hT1mr_eq, hT2mr_eq, List.length_map]
    omega
  have hU₀_le : digraphOfEdges U₀ ≤ D := by
    intro u v huv
    rw [digraphOfEdges_adj, hdedup.2.2.1] at huv
    simp only [List.mem_append, hT1mr_eq, hT2mr_eq, List.mem_map] at huv
    rcases huv with ((h1 | h2) | ⟨e, he, heq⟩) | ⟨e, he, heq⟩
    · exact ((isPartialOutArborescence_iff _ _ _ _).mp
        ((isSpanningOutArborescence_iff _ _ _).mp hT1p)).2.1 (u, v) (List.mem_toFinset.mpr h1) |>.1
    · exact ((isPartialOutArborescence_iff _ _ _ _).mp
        ((isSpanningOutArborescence_iff _ _ _).mp hT2p)).2.1 (u, v) (List.mem_toFinset.mpr h2) |>.1
    · have hrev := ((isPartialOutArborescence_iff _ _ _ _).mp
        ((isSpanningOutArborescence_iff _ _ _).mp hT1m)).2.1 e (List.mem_toFinset.mpr he) |>.1
      rw [hErev_eq, digraphOfEdges_map_swap, reverseDigraph_adj] at hrev
      rcases e with ⟨a, b⟩
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      exact hrev
    · have hrev := ((isPartialOutArborescence_iff _ _ _ _).mp
        ((isSpanningOutArborescence_iff _ _ _).mp hT2m)).2.1 e (List.mem_toFinset.mpr he) |>.1
      rw [hErev_eq, digraphOfEdges_map_swap, reverseDigraph_adj] at hrev
      rcases e with ⟨a, b⟩
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      exact hrev
  have hU₀_2ec : IsTwoEdgeConnected (digraphOfEdges U₀) := by
    rw [isTwoEdgeConnected_iff_isKEdgeConnected_two, isKEdgeConnected_iff_deleteEdges]
    intro L hL
    rw [isStronglyConnected_iff]
    intro s t
    have hL_le1 : L.card ≤ 1 := Nat.lt_succ_iff.mp hL
    -- At least one of `T₁p`, `T₂p` is disjoint from `L`.
    have hex_p : (∀ e ∈ T₁p, e ∉ L) ∨ (∀ e ∈ T₂p, e ∉ L) := by
      by_contra h
      push Not at h
      obtain ⟨⟨e₁, h1, he1L⟩, ⟨e₂, h2, he2L⟩⟩ := h
      have hne : e₁ ≠ e₂ := fun heq ↦ Finset.disjoint_left.mp hdisj_p
        (List.mem_toFinset.mpr h1) (heq ▸ List.mem_toFinset.mpr h2)
      have h2c : 2 ≤ L.card := by
        have hsub : ({e₁, e₂} : Finset (Fin n × Fin n)) ⊆ L := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact he1L
          · exact Finset.mem_singleton.mp hx' ▸ he2L
        have := Finset.card_le_card hsub
        rwa [Finset.card_pair hne] at this
      omega
    have hex_m : (∀ e ∈ T₁m, e.swap ∉ L) ∨ (∀ e ∈ T₂m, e.swap ∉ L) := by
      by_contra h
      push Not at h
      obtain ⟨⟨e₁, h1, he1L⟩, ⟨e₂, h2, he2L⟩⟩ := h
      have hne : e₁.swap ≠ e₂.swap := fun heq ↦ Finset.disjoint_left.mp hdisj_m
        (List.mem_toFinset.mpr h1) (Prod.swap_injective heq ▸ List.mem_toFinset.mpr h2)
      have h2c : 2 ≤ L.card := by
        have hsub : ({e₁.swap, e₂.swap} : Finset (Fin n × Fin n)) ⊆ L := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact he1L
          · exact Finset.mem_singleton.mp hx' ▸ he2L
        have := Finset.card_le_card hsub
        rwa [Finset.card_pair hne] at this
      omega
    have hrt :
        ReflTransGen (deleteEdges (digraphOfEdges U₀) (L : Set (Fin n × Fin n))).Adj r t := by
      rcases hex_p with h1 | h2
      · have hreach := ((isPartialOutArborescence_iff _ _ _ _).mp
          ((isSpanningOutArborescence_iff _ _ _).mp hT1p)).2.2.2 t (Finset.mem_univ t)
        refine ReflTransGen.mono (fun a b hab ↦ ?_) r t hreach
        have hab' : (a, b) ∈ T₁p := List.mem_toFinset.mp hab
        rw [deleteEdges_adj, digraphOfEdges_adj, hdedup.2.2.1]
        exact ⟨by simp [hab'], fun hm ↦ h1 (a, b) hab' (Finset.mem_coe.mp hm)⟩
      · have hreach := ((isPartialOutArborescence_iff _ _ _ _).mp
          ((isSpanningOutArborescence_iff _ _ _).mp hT2p)).2.2.2 t (Finset.mem_univ t)
        refine ReflTransGen.mono (fun a b hab ↦ ?_) r t hreach
        have hab' : (a, b) ∈ T₂p := List.mem_toFinset.mp hab
        rw [deleteEdges_adj, digraphOfEdges_adj, hdedup.2.2.1]
        exact ⟨by simp [hab'], fun hm ↦ h2 (a, b) hab' (Finset.mem_coe.mp hm)⟩
    have hsr :
        ReflTransGen (deleteEdges (digraphOfEdges U₀) (L : Set (Fin n × Fin n))).Adj s r := by
      rcases hex_m with h1 | h2
      · have hreach := ((isPartialOutArborescence_iff _ _ _ _).mp
          ((isSpanningOutArborescence_iff _ _ _).mp hT1m)).2.2.2 s (Finset.mem_univ s)
        induction hreach with
        | refl => exact ReflTransGen.refl
        | @tail a b _ hab ih =>
          have hab' : (a, b) ∈ T₁m := List.mem_toFinset.mp hab
          have hstep : (deleteEdges (digraphOfEdges U₀) (L : Set (Fin n × Fin n))).Adj b a := by
            rw [deleteEdges_adj, digraphOfEdges_adj, hdedup.2.2.1]
            refine ⟨by simp [hT1mr_eq, hab'],
              fun hm ↦ h1 (a, b) hab' (Finset.mem_coe.mp hm)⟩
          exact ReflTransGen.head hstep ih
      · have hreach := ((isPartialOutArborescence_iff _ _ _ _).mp
          ((isSpanningOutArborescence_iff _ _ _).mp hT2m)).2.2.2 s (Finset.mem_univ s)
        induction hreach with
        | refl => exact ReflTransGen.refl
        | @tail a b _ hab ih =>
          have hab' : (a, b) ∈ T₂m := List.mem_toFinset.mp hab
          have hstep : (deleteEdges (digraphOfEdges U₀) (L : Set (Fin n × Fin n))).Adj b a := by
            rw [deleteEdges_adj, digraphOfEdges_adj, hdedup.2.2.1]
            refine ⟨by simp [hT2mr_eq, hab'],
              fun hm ↦ h2 (a, b) hab' (Finset.mem_coe.mp hm)⟩
          exact ReflTransGen.head hstep ih
    exact hsr.trans hrt
  refine ⟨hdedup.1, hdedup.2.1.trans hconcat_len, hU₀_le, hU₀_2ec, ?_⟩
  rw [hErev_len] at htime_m
  have h1 := hdedup.2.2.2
  have h2 := hswapG.2
  have h3 := hsw1.2
  have h4 := hsw2.2
  have h5 : 2 * n * (5 + 2 * n + 5 * E_G.length + n * (4 + 2 * n + 4 * E_G.length)) =
      n * (5 + 2 * n + 5 * E_G.length + n * (4 + 2 * n + 4 * E_G.length)) +
      n * (5 + 2 * n + 5 * E_G.length + n * (4 + 2 * n + 4 * E_G.length)) := by
    rw [Nat.mul_assoc, two_mul]
  change (findTwoOutArbsM E_G r).time + ((mapSwapM E_G).time +
    ((findTwoOutArbsM E_rev r).time + ((mapSwapM T₁m).time +
      ((mapSwapM T₂m).time + (dedupEdgesM (T₁p ++ T₂p ++ T₁mr ++ T₂mr)).time)))) ≤ _
  omega

/-! ### Part 3: Minimal `2`-Edge-Connected Pruning (`O(n^3) ≤ O(n^2 m)`) -/

/-- Test whether `digraphOfEdges E` is strongly connected using two DFS calls from `r`. -/
def isStronglyConnectedM {n : ℕ} (E : List (Fin n × Fin n)) (r : Fin n) : TimeM ℕ Bool :=
  buildAdjM E >>= fun adj ↦
    dfsTreeM adj r >>= fun s1 ↦
      buildRevAdjM E >>= fun radj ↦
        dfsTreeM radj r >>= fun s2 ↦
          pure (decide (s1.visited.card = n ∧ s2.visited.card = n))

/-- Exact specification and linear time bound of `isStronglyConnectedM`. -/
theorem isStronglyConnectedM_spec {n : ℕ} (E : List (Fin n × Fin n)) (r : Fin n) :
    ((isStronglyConnectedM E r).ret = true ↔ IsStronglyConnected (digraphOfEdges E)) ∧
    (isStronglyConnectedM E r).time ≤ 4 + 4 * n + 6 * E.length := by
  simp only [isStronglyConnectedM, TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_pure]
  have ha_t := buildAdjM_time E
  have ha_s := buildAdjM_spec E
  have hr_t := buildRevAdjM_time E
  have hr_s := buildRevAdjM_spec E
  set adj := (buildAdjM E).ret
  set radj := (buildRevAdjM E).ret
  have hd1_t := dfsTreeM_time_le adj r
  have hd2_t := dfsTreeM_time_le radj r
  rw [ha_s.2] at hd1_t
  rw [hr_s.2] at hd2_t
  have hadj_iff : ∀ u v : Fin n, v ∈ adj u ↔ (digraphOfEdges E).Adj u v := ha_s.1
  have hradj_iff : ∀ u v : Fin n, v ∈ radj u ↔ (reverseDigraph (digraphOfEdges E)).Adj u v :=
    fun u v ↦ (hr_s.1 u v).trans (reverseDigraph_adj (digraphOfEdges E) u v).symm
  refine ⟨?_, by omega⟩
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨hc1, hc2⟩
    have hu1 : (dfsTreeM adj r).ret.visited = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [Fintype.card_fin]; exact hc1)
    have hu2 : (dfsTreeM radj r).ret.visited = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [Fintype.card_fin]; exact hc2)
    rw [isStronglyConnected_iff]
    intro s t
    have hrt : ReflTransGen (digraphOfEdges E).Adj r t :=
      (dfsTreeM_mem_visited_iff hadj_iff r t).mp (hu1 ▸ Finset.mem_univ t)
    have hrs : ReflTransGen (reverseDigraph (digraphOfEdges E)).Adj r s :=
      (dfsTreeM_mem_visited_iff hradj_iff r s).mp (hu2 ▸ Finset.mem_univ s)
    have hsr : ReflTransGen (digraphOfEdges E).Adj s r := by
      induction hrs with
      | refl => exact ReflTransGen.refl
      | @tail a b _ hab ih =>
        exact ReflTransGen.head ((reverseDigraph_adj (digraphOfEdges E) a b).mp hab) ih
    exact hsr.trans hrt
  · intro hsc
    have hu1 : (dfsTreeM adj r).ret.visited = Finset.univ := by
      ext v; simp [dfsTreeM_mem_visited_iff hadj_iff r v, (isStronglyConnected_iff _).mp hsc r v]
    have hu2 : (dfsTreeM radj r).ret.visited = Finset.univ := by
      have hrev_reach : ∀ {x y : Fin n}, ReflTransGen (digraphOfEdges E).Adj x y →
          ReflTransGen (reverseDigraph (digraphOfEdges E)).Adj y x := by
        intro x y hxy
        induction hxy with
        | refl => exact ReflTransGen.refl
        | @tail a b _ hab ih =>
          exact ReflTransGen.head ((reverseDigraph_adj (digraphOfEdges E) b a).mpr hab) ih
      ext v
      simp only [Finset.mem_univ, iff_true, dfsTreeM_mem_visited_iff hradj_iff r v]
      exact hrev_reach ((isStronglyConnected_iff _).mp hsc v r)
    rw [hu1, hu2, Finset.card_univ, Fintype.card_fin]
    exact ⟨rfl, rfl⟩

/-- Test whether every single-edge deletion `E \ {e}` for `e ∈ rem` remains strongly connected. -/
def checkAllDeletionsSCM {n : ℕ} (E : List (Fin n × Fin n)) (r : Fin n) :
    List (Fin n × Fin n) → TimeM ℕ Bool
  | [] => TimeM.tick 1 >>= fun _ ↦ pure true
  | e :: es =>
    TimeM.tick 1 >>= fun _ ↦
      filterEdgesM (fun x ↦ decide (x ≠ e)) E >>= fun E' ↦
        isStronglyConnectedM E' r >>= fun ok ↦
          if ok then checkAllDeletionsSCM E r es else pure false

/-- Test whether `digraphOfEdges E` is `2`-edge-connected. -/
def isTwoEdgeConnectedM {n : ℕ} (E : List (Fin n × Fin n)) (r : Fin n) : TimeM ℕ Bool :=
  isStronglyConnectedM E r >>= fun ok ↦
    if ok then checkAllDeletionsSCM E r E else pure false

/-- Exact specification and `O(|E| (n + |E|))` time bound of `isTwoEdgeConnectedM`. -/
theorem isTwoEdgeConnectedM_spec {n : ℕ} (E : List (Fin n × Fin n)) (r : Fin n) :
    ((isTwoEdgeConnectedM E r).ret = true ↔ IsTwoEdgeConnected (digraphOfEdges E)) ∧
    (isTwoEdgeConnectedM E r).time ≤
      5 + 4 * n + 6 * E.length + E.length * (6 + 4 * n + 7 * E.length) := by
  have hchk : ∀ rem : List (Fin n × Fin n),
      ((checkAllDeletionsSCM E r rem).ret = true ↔
        ∀ e ∈ rem, IsStronglyConnected (deleteEdge (digraphOfEdges E) e)) ∧
      (checkAllDeletionsSCM E r rem).time ≤
        1 + rem.length * (6 + 4 * n + 7 * E.length) := by
    intro rem
    induction rem with
    | nil => simp [checkAllDeletionsSCM]
    | cons e es ih =>
      simp only [checkAllDeletionsSCM, TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick,
        List.length_cons]
      have hfilt := filterEdgesM_spec (fun x ↦ decide (x ≠ e)) E
      set E' := (filterEdgesM (fun x ↦ decide (x ≠ e)) E).ret
      have hE'_len : E'.length ≤ E.length := hfilt.1 ▸ List.length_filter_le _ _
      have hE'_dg : digraphOfEdges E' = deleteEdge (digraphOfEdges E) e :=
        hfilt.1 ▸ digraphOfEdges_filter_ne E e
      obtain ⟨hsc_iff, hsc_time⟩ := isStronglyConnectedM_spec E' r
      rw [hE'_dg] at hsc_iff
      have hmul : (es.length + 1) * (6 + 4 * n + 7 * E.length) =
          es.length * (6 + 4 * n + 7 * E.length) + (6 + 4 * n + 7 * E.length) := by
        rw [Nat.add_mul, Nat.one_mul]
      cases hok : (isStronglyConnectedM E' r).ret with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, TimeM.ret_pure, TimeM.time_pure]
        refine ⟨⟨fun h ↦ by simp at h, fun hall ↦ ?_⟩, by omega⟩
        have ht : (isStronglyConnectedM E' r).ret = true :=
          hsc_iff.mpr (hall e (List.mem_cons_self ..))
        rw [hok] at ht; simp at ht
      | true =>
        simp only [↓reduceIte]
        refine ⟨?_, by omega⟩
        rw [ih.1]
        constructor
        · intro hall e' he'
          rcases List.mem_cons.mp he' with rfl | he''
          · exact hsc_iff.mp hok
          · exact hall e' he''
        · intro hall e' he'
          exact hall e' (List.mem_cons_of_mem e he')
  obtain ⟨hsc_iff, hsc_time⟩ := isStronglyConnectedM_spec E r
  obtain ⟨hchk_iff, hchk_time⟩ := hchk E
  simp only [isTwoEdgeConnectedM, TimeM.ret_bind, TimeM.time_bind]
  cases hok : (isStronglyConnectedM E r).ret with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, TimeM.ret_pure, TimeM.time_pure]
    refine ⟨⟨fun h ↦ by simp at h, fun h2ec ↦ ?_⟩, by omega⟩
    have ht : (isStronglyConnectedM E r).ret = true :=
      hsc_iff.mpr ((isTwoEdgeConnected_iff _).mp h2ec).1
    rw [hok] at ht; simp at ht
  | true =>
    simp only [↓reduceIte]
    refine ⟨?_, by omega⟩
    rw [hchk_iff, isTwoEdgeConnected_iff]
    exact ⟨fun hall ↦ ⟨hsc_iff.mp hok, fun e he ↦ hall e he⟩, fun ⟨_, hall⟩ e he ↦ hall e he⟩

/-- Iteratively prune redundant edges from `cur` over the candidate list `rem`. -/
def pruneLoopM {n : ℕ} (r : Fin n) :
    List (Fin n × Fin n) → List (Fin n × Fin n) → TimeM ℕ (List (Fin n × Fin n))
  | [], cur => TimeM.tick 1 >>= fun _ ↦ pure cur
  | e :: es, cur =>
    TimeM.tick 1 >>= fun _ ↦
      filterEdgesM (fun x ↦ decide (x ≠ e)) cur >>= fun cur' ↦
        isTwoEdgeConnectedM cur' r >>= fun ok ↦
          if ok then pruneLoopM r es cur' else pruneLoopM r es cur

/-- Full `O(n^2 m)` algorithm computing a minimal `2`-edge-connected spanning subgraph `H`
of a `2`-edge-connected digraph given by edge list `E_G` (Lines 1–2 of Algorithm 2.2). -/
def findMinimal2ECM {n : ℕ} (E_G : List (Fin n × Fin n)) (r : Fin n) :
    TimeM ℕ (List (Fin n × Fin n)) :=
  findSparse2ECM E_G r >>= fun U₀ ↦ pruneLoopM r U₀ U₀

/-- Full correctness and `O(n^2 m)` time bound for `findMinimal2ECM`. -/
theorem findMinimal2ECM_spec {n : ℕ} {E_G : List (Fin n × Fin n)} {r : Fin n}
    (h2ec : IsTwoEdgeConnected (digraphOfEdges E_G))
    (hn : 3 ≤ n) (hm : 2 * n ≤ E_G.length) :
    let H_edges := (findMinimal2ECM E_G r).ret
    H_edges.Nodup ∧
    H_edges.length ≤ 4 * n ∧
    IsMinimalTwoEdgeConnectedSubgraph (digraphOfEdges E_G) (digraphOfEdges H_edges) ∧
    (findMinimal2ECM E_G r).time ≤ 1500 * n ^ 2 * E_G.length := by
  let D := digraphOfEdges E_G
  obtain ⟨hU_nd, hU_len, hU_le, hU_2ec, hU_time⟩ := findSparse2ECM_spec (r := r) h2ec
  set U₀ := (findSparse2ECM E_G r).ret
  have hprune : ∀ (rem cur : List (Fin n × Fin n)),
      cur.Nodup → cur.length ≤ 4 * n →
      digraphOfEdges cur ≤ D →
      IsTwoEdgeConnected (digraphOfEdges cur) →
      (∀ e ∈ cur, e ∉ rem → ¬ IsTwoEdgeConnected (deleteEdge (digraphOfEdges cur) e)) →
      let out := (pruneLoopM r rem cur).ret
      out.Nodup ∧ out.length ≤ 4 * n ∧
      IsMinimalTwoEdgeConnectedSubgraph D (digraphOfEdges out) ∧
      (pruneLoopM r rem cur).time ≤
        1 + rem.length * (7 + 32 * n + 4 * n * (6 + 32 * n)) := by
    intro rem
    induction rem with
    | nil =>
      intro cur hnd hlen hle hcur2 hess
      simp only [pruneLoopM, TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_tick,
        TimeM.time_pure]
      refine ⟨hnd, hlen, ?_, by omega⟩
      rw [isMinimalTwoEdgeConnectedSubgraph_iff, isMinimalKEdgeConnectedSubgraph_iff]
      refine ⟨hle, (isTwoEdgeConnected_iff_isKEdgeConnected_two _).mp hcur2, fun e he hdel ↦ ?_⟩
      exact hess e he (by simp) ((isTwoEdgeConnected_iff_isKEdgeConnected_two _).mpr hdel)
    | cons e es ih =>
      intro cur hnd hlen hle hcur2 hess
      simp only [pruneLoopM, TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick, List.length_cons]
      have hfilt := filterEdgesM_spec (fun x ↦ decide (x ≠ e)) cur
      set cur' := (filterEdgesM (fun x ↦ decide (x ≠ e)) cur).ret
      have hcur'_eq : cur' = cur.filter (fun x ↦ decide (x ≠ e)) := hfilt.1
      have hcur'_nd : cur'.Nodup := hcur'_eq ▸ hnd.filter _
      have hcur'_len : cur'.length ≤ 4 * n := (hcur'_eq ▸ List.length_filter_le _ _).trans hlen
      have hcur'_dg : digraphOfEdges cur' = deleteEdge (digraphOfEdges cur) e :=
        hcur'_eq ▸ digraphOfEdges_filter_ne cur e
      obtain ⟨h2ec_iff, h2ec_time⟩ := isTwoEdgeConnectedM_spec cur' r
      have hstep_time : (filterEdgesM (fun x ↦ decide (x ≠ e)) cur).time +
          (isTwoEdgeConnectedM cur' r).time ≤ 6 + 32 * n + 4 * n * (6 + 32 * n) := by
        have hmul1 : cur'.length * (6 + 4 * n + 7 * cur'.length) ≤ 4 * n * (6 + 32 * n) :=
          Nat.mul_le_mul hcur'_len (by omega)
        omega
      have hmul_step : (es.length + 1) * (7 + 32 * n + 4 * n * (6 + 32 * n)) =
          es.length * (7 + 32 * n + 4 * n * (6 + 32 * n)) +
          (7 + 32 * n + 4 * n * (6 + 32 * n)) := by
        rw [Nat.add_mul, Nat.one_mul]
      cases hok : (isTwoEdgeConnectedM cur' r).ret with
      | true =>
        simp only [↓reduceIte]
        have hcur'_2ec : IsTwoEdgeConnected (digraphOfEdges cur') := h2ec_iff.mp hok
        have hcur'_le : digraphOfEdges cur' ≤ D :=
          (hcur'_dg ▸ deleteEdge_le (digraphOfEdges cur) e).trans hle
        have hess' : ∀ x ∈ cur', x ∉ es →
            ¬ IsTwoEdgeConnected (deleteEdge (digraphOfEdges cur') x) := by
          intro x hx hxes hdel
          rw [hcur'_eq, List.mem_filter] at hx
          have hxne : x ≠ e := by simpa using hx.2
          have hxnot : x ∉ e :: es := by simp [hxne, hxes]
          apply hess x hx.1 hxnot
          exact hdel.mono (deleteEdge_mono (hcur'_dg ▸ deleteEdge_le _ _) x)
        obtain ⟨h1, h2, h3, h4⟩ := ih cur' hcur'_nd hcur'_len hcur'_le hcur'_2ec hess'
        exact ⟨h1, h2, h3, by omega⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hnot2ec : ¬ IsTwoEdgeConnected (deleteEdge (digraphOfEdges cur) e) := by
          intro h2
          have ht : (isTwoEdgeConnectedM cur' r).ret = true := h2ec_iff.mpr (hcur'_dg ▸ h2)
          rw [hok] at ht; simp at ht
        have hess' : ∀ x ∈ cur, x ∉ es →
            ¬ IsTwoEdgeConnected (deleteEdge (digraphOfEdges cur) x) := by
          intro x hx hxes
          by_cases hxe : x = e
          · subst hxe; exact hnot2ec
          · exact hess x hx (by simp [hxe, hxes])
        obtain ⟨h1, h2, h3, h4⟩ := ih cur hnd hlen hle hcur2 hess'
        exact ⟨h1, h2, h3, by omega⟩
  obtain ⟨h1, h2, h3, h4⟩ := hprune U₀ U₀ hU_nd hU_len hU_le hU_2ec (fun _ h hn ↦ absurd h hn)
  simp only [findMinimal2ECM, TimeM.ret_bind, TimeM.time_bind]
  refine ⟨h1, h2, h3, ?_⟩
  set m := E_G.length
  have hprune_bound : (pruneLoopM r U₀ U₀).time ≤
      1 + 4 * n * (7 + 32 * n + 4 * n * (6 + 32 * n)) :=
    h4.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hU_len) 1)
  have hnm : n ^ 2 * m = n * (n * m) := by rw [sq, mul_assoc]
  have hn_pos : 1 ≤ n := by omega
  have hm_pos : 1 ≤ m := by omega
  have hn_le_m : n ≤ m := by omega
  have hn_le_nm : n ≤ n * m := Nat.le_mul_of_pos_right n hm_pos
  have hm_le_nm : m ≤ n * m := Nat.le_mul_of_pos_left m hn_pos
  have h1_le : 1 ≤ n ^ 2 * m := by
    rw [hnm]
    exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (Nat.mul_ne_zero (by omega)
      (by omega)))
  have hn_le : n ≤ n ^ 2 * m := by
    rw [hnm]; exact hn_le_nm.trans (Nat.le_mul_of_pos_left _ hn_pos)
  have hm_le : m ≤ n ^ 2 * m := by
    rw [hnm]; exact hm_le_nm.trans (Nat.le_mul_of_pos_left _ hn_pos)
  have hn2_le : n * n ≤ n ^ 2 * m := by
    rw [hnm]; exact Nat.mul_le_mul_left n hn_le_nm
  have hnm_le : n * m ≤ n ^ 2 * m := by
    rw [hnm]; exact Nat.le_mul_of_pos_left _ hn_pos
  have hn3_le : n * (n * n) ≤ n ^ 2 * m := by
    rw [hnm]; exact Nat.mul_le_mul_left n (Nat.mul_le_mul_left n hn_le_m)
  have hsp_inner : 4 + 2 * n + 4 * m ≤ 10 * m := by omega
  have hsp_mid : n * (4 + 2 * n + 4 * m) ≤ 10 * (n * m) := by
    calc n * (4 + 2 * n + 4 * m) ≤ n * (10 * m) := Nat.mul_le_mul_left n hsp_inner
      _ = 10 * (n * m) := Nat.mul_left_comm _ _ _
  have hsp_outer : 2 * n * (5 + 2 * n + 5 * m + n * (4 + 2 * n + 4 * m)) ≤
      44 * (n ^ 2 * m) := by
    have h1 : 5 + 2 * n + 5 * m + n * (4 + 2 * n + 4 * m) ≤ 22 * (n * m) := by omega
    calc 2 * n * (5 + 2 * n + 5 * m + n * (4 + 2 * n + 4 * m))
        ≤ 2 * n * (22 * (n * m)) := Nat.mul_le_mul_left _ h1
      _ = 44 * (n * (n * m)) := by
          rw [Nat.mul_assoc, Nat.mul_left_comm n 22 (n * m), ← Nat.mul_assoc 2 22]
      _ = 44 * (n ^ 2 * m) := by rw [← hnm]
  have hpr_inner : 7 + 32 * n + 4 * n * (6 + 32 * n) ≤ 191 * (n * n) := by
    have h1 : 6 + 32 * n ≤ 38 * n := by omega
    have h2 : 4 * n * (6 + 32 * n) ≤ 152 * (n * n) := by
      calc 4 * n * (6 + 32 * n) ≤ 4 * n * (38 * n) := Nat.mul_le_mul_left _ h1
        _ = 152 * (n * n) := by
            rw [Nat.mul_assoc, Nat.mul_left_comm n 38 n, ← Nat.mul_assoc 4 38]
    have h3 : n ≤ n * n := Nat.le_mul_of_pos_right n hn_pos
    have h4' : 1 ≤ n * n := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    omega
  have hpr_outer : 4 * n * (7 + 32 * n + 4 * n * (6 + 32 * n)) ≤ 764 * (n ^ 2 * m) := by
    calc 4 * n * (7 + 32 * n + 4 * n * (6 + 32 * n))
        ≤ 4 * n * (191 * (n * n)) := Nat.mul_le_mul_left _ hpr_inner
      _ = 764 * (n * (n * n)) := by
          rw [Nat.mul_assoc, Nat.mul_left_comm n 191 (n * n), ← Nat.mul_assoc 4 191]
      _ ≤ 764 * (n ^ 2 * m) := Nat.mul_le_mul_left 764 hn3_le
  have hmul_assoc : 1500 * n ^ 2 * m = 1500 * (n ^ 2 * m) := Nat.mul_assoc 1500 (n ^ 2) m
  change (findSparse2ECM E_G r).time + (pruneLoopM r U₀ U₀).time ≤ _
  omega

end

end Papers.arxiv_2207_03401
