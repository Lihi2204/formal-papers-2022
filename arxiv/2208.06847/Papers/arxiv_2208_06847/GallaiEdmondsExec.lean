module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fedor V. Fomin, Petr A. Golovach, Tanmay
   Inamdar, Nidhi Purohit, Saket Saurabh, "Exact Exponential Algorithms for Clustering
   Problems", arXiv:2208.06847, https://arxiv.org/abs/2208.06847. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_06847.AuxGraph
public import PaperLib.Combinatorics.SimpleGraph.GallaiEdmonds
public import CslibFrontier.Computability.Complexity.Problems.Graph
public import CslibFrontier.Computability.Complexity.Problems.Graph.Matching.Algorithm
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Complexity.Problems.Graph.Matching.Correctness
import Mathlib.Data.List.GetD

/-!
# Weighted Graphs and Executable Gallai–Edmonds Decomposition

Provides the `WeightedGraph` representation (with Multi-Tape TM encoding `encWeightedGraph`) and
the executable Gallai–Edmonds decomposition (`computeD`, `computeA`, `reachComp`, `computeDComps`)
built directly on `Cslib.Complexity.Graph.maximumMatching`, together with exact equivalence proofs
to `PaperLib.Combinatorics.SimpleGraph.GallaiEdmonds` and factor-criticality of odd components.
-/

public section

namespace Papers.arxiv_2208_06847

open Finset SimpleGraph Cslib.Complexity Turing.MultiTapeTM

/-! ### Weighted Graphs -/

/-- A finite weighted graph on vertex set `{0, ..., numVerts - 1}` represented by an optional
adjacency weight matrix (`none` = non-edge, `some w` = edge of weight `w`). -/
@[ext]
structure WeightedGraph where
  /-- Number of vertices `N`. -/
  numVerts : ℕ
  /-- `N × N` optional edge-weight matrix. -/
  weight : List (List (Option ℕ))
  deriving DecidableEq, Repr, Inhabited

/-- Multi-Tape TM encoding of `WeightedGraph` (`numVerts` in unary, edge weights in binary). -/
enc_structure encWeightedGraph : WeightedGraph where
  numVerts : encUnary,
  weight : (encList (encList (encOption encNat)))

namespace WeightedGraph

/-- Safe lookup of the optional weight of edge `(u, v)`. -/
@[expose] def wEdge (G : WeightedGraph) (u v : ℕ) : Option ℕ :=
  (G.weight.getD u []).getD v none

/-- Lookup formula for `WeightedGraph.wEdge`. -/
theorem wEdge_eq_getD (G : WeightedGraph) (u v : ℕ) :
    G.wEdge u v = (G.weight.getD u []).getD v none :=
  rfl

/-- Well-formedness of a weighted graph: square `N × N` matrix, symmetric, loopless. -/
@[expose] def IsValid (G : WeightedGraph) : Prop :=
  G.weight.length = G.numVerts ∧
  (∀ row ∈ G.weight, row.length = G.numVerts) ∧
  (∀ u v, G.wEdge u v = G.wEdge v u) ∧
  (∀ u, G.wEdge u u = none)

/-- Underlying simple graph on `Fin G.numVerts`. -/
@[expose] def toSimpleGraph (G : WeightedGraph) (hG : G.IsValid) :
    SimpleGraph (Fin G.numVerts) where
  Adj u v := (G.wEdge u.1 v.1).isSome = true
  symm := ⟨fun u v h ↦ by rw [hG.2.2.1 v.1 u.1]; exact h⟩
  loopless := ⟨fun u h ↦ by rw [hG.2.2.2 u.1] at h; cases h⟩

/-- Adjacency characterization of `WeightedGraph.toSimpleGraph`. -/
theorem toSimpleGraph_adj_iff {G : WeightedGraph} (hG : G.IsValid) (u v : Fin G.numVerts) :
    (G.toSimpleGraph hG).Adj u v ↔ (G.wEdge u.1 v.1).isSome = true :=
  Iff.rfl

/-- Symmetric `ℕ`-valued weight function on `Fin G.numVerts` (`0` on non-edges). -/
@[expose] def edgeWeight (G : WeightedGraph) (u v : Fin G.numVerts) : ℕ :=
  (G.wEdge u.1 v.1).getD 0

/-- Default-lookup formula for `WeightedGraph.edgeWeight`. -/
theorem edgeWeight_eq_getD (G : WeightedGraph) (u v : Fin G.numVerts) :
    G.edgeWeight u v = (G.wEdge u.1 v.1).getD 0 :=
  rfl

/-- On an edge with weight `some w`, `edgeWeight` evaluates to `w`. -/
theorem edgeWeight_of_wEdge_eq_some {G : WeightedGraph} {u v : Fin G.numVerts} {w : ℕ}
    (h : G.wEdge u.1 v.1 = some w) : G.edgeWeight u v = w := by
  rw [edgeWeight_eq_getD, h]; rfl

/-- Symmetry of `edgeWeight` on valid graphs. -/
theorem edgeWeight_symm {G : WeightedGraph} (hG : G.IsValid) (u v : Fin G.numVerts) :
    G.edgeWeight u v = G.edgeWeight v u := by
  simp only [edgeWeight, hG.2.2.1 u.1 v.1]

/-- Maximum edge weight occurring in `G.weight` (`0` if empty). -/
@[expose] def maxWeight (G : WeightedGraph) : ℕ :=
  (G.weight.flatMap fun row ↦ row.map fun o ↦ o.getD 0).foldl
    (fun acc x ↦ if decide (acc ≤ x) then x else acc) 0

private theorem foldl_max_ge_init (l : List ℕ) (a : ℕ) :
    a ≤ l.foldl (fun acc x ↦ if decide (acc ≤ x) then x else acc) a := by
  induction l generalizing a with
  | nil => exact le_rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    refine le_trans ?_ (ih _)
    split_ifs with h
    · exact decide_eq_true_eq.mp h
    · exact le_rfl

private theorem le_foldl_max_of_mem {l : List ℕ} {x : ℕ} (hx : x ∈ l) (a : ℕ) :
    x ≤ l.foldl (fun acc y ↦ if decide (acc ≤ y) then y else acc) a := by
  induction l generalizing a with
  | nil => cases hx
  | cons y ys ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hmem
    · refine le_trans ?_ (foldl_max_ge_init ys _)
      split_ifs with h
      · exact le_rfl
      · have : ¬(a ≤ x) := by simpa using h
        omega
    · exact ih hmem _

/-- Every present edge weight in `G` is at most `G.maxWeight`. -/
theorem wEdge_le_maxWeight {G : WeightedGraph} {u v w : ℕ} (h : G.wEdge u v = some w) :
    w ≤ G.maxWeight := by
  unfold wEdge at h
  have hu : u < G.weight.length := by
    by_contra hge
    have h1 : G.weight.getD u [] = [] := List.getD_eq_default G.weight [] (by omega)
    rw [h1] at h
    simp at h
  have hrow : G.weight.getD u [] ∈ G.weight := by
    rw [List.getD_eq_getElem _ _ hu]
    exact List.getElem_mem hu
  have hv : v < (G.weight.getD u []).length := by
    by_contra hge
    have h1 : (G.weight.getD u []).getD v none = none :=
      List.getD_eq_default _ none (by omega)
    rw [h1] at h
    cases h
  have hcell : some w ∈ G.weight.getD u [] := by
    rw [← h, List.getD_eq_getElem _ _ hv]
    exact List.getElem_mem hv
  have hmem : w ∈ G.weight.flatMap fun row ↦ row.map fun o ↦ o.getD 0 :=
    List.mem_flatMap.mpr ⟨G.weight.getD u [], hrow,
      List.mem_map.mpr ⟨some w, hcell, rfl⟩⟩
  exact le_foldl_max_of_mem hmem 0

/-- If `G.wEdge u v = some w` on a valid graph, then `u < G.numVerts` and `v < G.numVerts`. -/
theorem lt_numVerts_of_wEdge {G : WeightedGraph} (hG : G.IsValid) {u v w : ℕ}
    (h : G.wEdge u v = some w) : u < G.numVerts ∧ v < G.numVerts := by
  unfold wEdge at h
  have hu : u < G.weight.length := by
    by_contra hge
    rw [List.getD_eq_default G.weight [] (by omega)] at h
    simp at h
  have hrow_len : (G.weight.getD u []).length = G.numVerts :=
    hG.2.1 _ (by rw [List.getD_eq_getElem _ _ hu]; exact List.getElem_mem hu)
  have hv : v < (G.weight.getD u []).length := by
    by_contra hge
    rw [List.getD_eq_default _ none (by omega)] at h
    cases h
  exact ⟨hG.1 ▸ hu, hrow_len ▸ hv⟩

end WeightedGraph

/-! ### Executable Gallai–Edmonds Bridge -/

private noncomputable def subgraphToMatchOn (H : Graph) (M : H.induced.Subgraph)
    (hM : M.IsMatching) : ℕ → Option ℕ := by
  classical
  exact fun u ↦
    if hu : u ∈ H.vertices then
      if hm : (⟨u, hu⟩ : {v // v ∈ H.vertices}) ∈ M.verts then
        some (hM hm).choose.1
      else none
    else none

private theorem isMatchOn_subgraphToMatchOn (H : Graph) (M : H.induced.Subgraph)
    (hM : M.IsMatching) :
    H.toSimpleGraph.IsMatchOn H.vertices.toFinset (subgraphToMatchOn H M hM) := by
  classical
  refine ⟨fun u v huv ↦ ?_, fun u v huv ↦ ?_⟩
  · unfold subgraphToMatchOn at huv
    split_ifs at huv with hu hm
    cases huv
    have hadj := (hM hm).choose_spec.1
    exact ⟨List.mem_toFinset.mpr hu, List.mem_toFinset.mpr (hM hm).choose.2,
      H.induced_adj.mp (M.adj_sub hadj)⟩
  · unfold subgraphToMatchOn at huv ⊢
    split_ifs at huv with hu hm
    cases huv
    set w := (hM hm).choose
    have hadj : M.Adj ⟨u, hu⟩ w := (hM hm).choose_spec.1
    have hwM : w ∈ M.verts := M.edge_vert hadj.symm
    have huniq : (hM hwM).choose = ⟨u, hu⟩ :=
      ((hM hwM).choose_spec.2 ⟨u, hu⟩ hadj.symm).symm
    simp only [w.2, ↓reduceDIte, hwM, huniq]

private theorem matchedOn_subgraphToMatchOn (H : Graph) (M : H.induced.Subgraph)
    (hM : M.IsMatching) :
    matchedOn H.vertices.toFinset (subgraphToMatchOn H M hM) = 2 * M.edgeSet.ncard := by
  classical
  have hcard_eq : M.verts.ncard = 2 * M.edgeSet.ncard := by
    have hfinV : M.verts.Finite := Set.toFinite _
    have hfinE : M.edgeSet.Finite := Set.toFinite _
    let Vfin : Finset {v // v ∈ H.vertices} := hfinV.toFinset
    let Efin : Finset (Sym2 {v // v ∈ H.vertices}) := hfinE.toFinset
    rw [Set.ncard_eq_toFinset_card M.verts hfinV, Set.ncard_eq_toFinset_card M.edgeSet hfinE]
    let g : {v // v ∈ H.vertices} → Sym2 {v // v ∈ H.vertices} :=
      fun x ↦ if hx : x ∈ M.verts then s(x, (hM hx).choose) else s(x, x)
    have hmaps : ∀ x ∈ Vfin, g x ∈ Efin := fun x hx ↦ by
      have hxM : x ∈ M.verts := hfinV.mem_toFinset.mp hx
      rw [hfinE.mem_toFinset]
      simp only [g, hxM, ↓reduceDIte]
      exact (hM hxM).choose_spec.1
    have hfib : ∀ e ∈ Efin, (Vfin.filter fun x ↦ g x = e).card = 2 := by
      intro e he
      have heM : e ∈ M.edgeSet := hfinE.mem_toFinset.mp he
      induction e using Sym2.ind with
      | _ a b =>
        have hab : M.Adj a b := heM
        have ha : a ∈ M.verts := M.edge_vert hab
        have hb : b ∈ M.verts := M.edge_vert hab.symm
        have haV : a ∈ Vfin := hfinV.mem_toFinset.mpr ha
        have hbV : b ∈ Vfin := hfinV.mem_toFinset.mpr hb
        have hne : a ≠ b := hab.ne
        have hca : (hM ha).choose = b := ((hM ha).choose_spec.2 b hab).symm
        have hcb : (hM hb).choose = a := ((hM hb).choose_spec.2 a hab.symm).symm
        have hset : Vfin.filter (fun x ↦ g x = s(a, b)) = {a, b} := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hxV, hgx⟩
            have hxM : x ∈ M.verts := hfinV.mem_toFinset.mp hxV
            have hgx' : s(x, (hM hxM).choose) = s(a, b) := by
              simpa only [g, hxM, ↓reduceDIte] using hgx
            rcases Sym2.eq_iff.mp hgx' with ⟨hxa, _⟩ | ⟨hxb, _⟩
            · exact Or.inl hxa
            · exact Or.inr hxb
          · rintro (rfl | rfl)
            · refine ⟨haV, ?_⟩
              simp only [g, ha, ↓reduceDIte, hca]
            · refine ⟨hbV, ?_⟩
              simp only [g, hb, ↓reduceDIte, hcb, Sym2.eq_swap]
        rw [hset, Finset.card_pair hne]
    have hsum := Finset.card_eq_sum_card_fiberwise (f := g) hmaps
    rw [hsum, Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [← hcard_eq, matchedOn_def, Set.ncard_eq_toFinset_card M.verts (Set.toFinite _)]
  refine Finset.card_bij (fun (u : ℕ) hu ↦
    ⟨u, List.mem_toFinset.mp (Finset.mem_filter.mp hu).1⟩) ?_ ?_ ?_
  · intro u hu
    obtain ⟨huV, hsome⟩ := Finset.mem_filter.mp hu
    have huH : u ∈ H.vertices := List.mem_toFinset.mp huV
    rw [Set.Finite.mem_toFinset]
    unfold subgraphToMatchOn at hsome
    simp only [huH, ↓reduceDIte] at hsome
    by_contra hnot
    simp [hnot] at hsome
  · intro u₁ _ u₂ _ h
    exact congrArg Subtype.val h
  · intro x hx
    rw [Set.Finite.mem_toFinset] at hx
    refine ⟨x.1, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr x.2, ?_⟩, rfl⟩
    unfold subgraphToMatchOn
    simp [x.2, hx]

private def matchOnToSubgraph (H : Graph) (m : ℕ → Option ℕ)
    (hm : H.toSimpleGraph.IsMatchOn H.vertices.toFinset m) : H.induced.Subgraph where
  verts := {x : {v // v ∈ H.vertices} | (m x.1).isSome}
  Adj u v := m u.1 = some v.1
  adj_sub {u v} h := H.induced_adj.mpr (hm.1 u.1 v.1 h).2.2
  edge_vert {u v} h := by simp [h]
  symm := ⟨fun _ _ h ↦ hm.2 _ _ h⟩

private theorem isMatching_matchOnToSubgraph (H : Graph) (m : ℕ → Option ℕ)
    (hm : H.toSimpleGraph.IsMatchOn H.vertices.toFinset m) :
    (matchOnToSubgraph H m hm).IsMatching := by
  intro x hx
  obtain ⟨y, hxy⟩ := Option.isSome_iff_exists.mp hx
  have hyV : y ∈ H.vertices := List.mem_toFinset.mp (hm.1 x.1 y hxy).2.1
  refine ⟨⟨y, hyV⟩, hxy, fun z hz ↦ ?_⟩
  have hz' : m x.1 = some z.1 := hz
  exact Subtype.ext (Option.some.inj (hz'.symm.trans hxy))

private theorem two_mul_edgeSet_matchOnToSubgraph (H : Graph) (m : ℕ → Option ℕ)
    (hm : H.toSimpleGraph.IsMatchOn H.vertices.toFinset m) :
    2 * (matchOnToSubgraph H m hm).edgeSet.ncard = matchedOn H.vertices.toFinset m := by
  have hM := isMatching_matchOnToSubgraph H m hm
  have h1 := matchedOn_subgraphToMatchOn H (matchOnToSubgraph H m hm) hM
  rw [← h1, matchedOn_def, matchedOn_def]
  congr 1
  ext u
  simp only [Finset.mem_filter, List.mem_toFinset]
  refine ⟨fun ⟨hu, h⟩ ↦ ⟨hu, ?_⟩, fun ⟨hu, h⟩ ↦ ⟨hu, ?_⟩⟩
  · unfold subgraphToMatchOn at h
    simp only [hu, ↓reduceDIte] at h
    by_contra hnot
    have hnot' : (⟨u, hu⟩ : {v // v ∈ H.vertices}) ∉ (matchOnToSubgraph H m hm).verts := by
      simpa [matchOnToSubgraph] using hnot
    simp [hnot'] at h
  · unfold subgraphToMatchOn
    have hmem : (⟨u, hu⟩ : {v // v ∈ H.vertices}) ∈ (matchOnToSubgraph H m hm).verts := h
    simp [hu, hmem]

/-- Twice the cardinality of `Cslib.Complexity.Graph.maximumMatching` equals
`SimpleGraph.maxMatchedOn` on the declared vertex set of `H`. -/
theorem two_mul_length_maximumMatching (H : Graph) :
    2 * H.maximumMatching.length = H.toSimpleGraph.maxMatchedOn H.vertices.toFinset := by
  apply le_antisymm
  · rw [H.length_maximumMatching]
    have hM := H.maximumMatchingSubgraph_isMaximumMatching.isMatching
    rw [← matchedOn_subgraphToMatchOn H H.maximumMatchingSubgraph hM]
    exact matchedOn_le_maxMatchedOn (isMatchOn_subgraphToMatchOn H H.maximumMatchingSubgraph hM)
  · obtain ⟨m, hm, hmax⟩ := H.toSimpleGraph.exists_isMatchOn_maxMatchedOn H.vertices.toFinset
    rw [← hmax, ← two_mul_edgeSet_matchOnToSubgraph H m hm]
    exact Nat.mul_le_mul_left 2
      (H.maximumMatching_cardinality (matchOnToSubgraph H m hm)
        (isMatching_matchOnToSubgraph H m hm))

/-- `H.perfectMatching` succeeds iff `H.toSimpleGraph.maxMatchedOn H.vertices.toFinset` equals the
number of distinct declared vertices. -/
theorem perfectMatching_isSome_iff_maxMatchedOn (H : Graph) :
    H.perfectMatching.isSome = true ↔
      H.toSimpleGraph.maxMatchedOn H.vertices.toFinset = H.vertices.toFinset.card := by
  have h1 : H.perfectMatching.isSome = true ↔
      ∃ M : H.induced.Subgraph, M.IsPerfectMatching := by
    rw [← H.decidePerfectMatching_eq_true]
    unfold Graph.decidePerfectMatching
    cases H.perfectMatching <;> simp
  rw [h1]
  constructor
  · rintro ⟨M, hM⟩
    apply le_antisymm (H.toSimpleGraph.maxMatchedOn_le_card _)
    have hmatch := isMatchOn_subgraphToMatchOn H M hM.1
    have hcard : matchedOn H.vertices.toFinset (subgraphToMatchOn H M hM.1) =
        H.vertices.toFinset.card := by
      rw [matchedOn_def]
      have hfilt : H.vertices.toFinset.filter
          (fun v ↦ (subgraphToMatchOn H M hM.1 v).isSome) = H.vertices.toFinset := by
        ext v
        simp only [Finset.mem_filter, List.mem_toFinset, and_iff_left_iff_imp]
        intro hv
        unfold subgraphToMatchOn
        simp [hv, hM.2 ⟨v, hv⟩]
      rw [hfilt]
    exact hcard ▸ matchedOn_le_maxMatchedOn hmatch
  · intro hmax
    obtain ⟨m, hm, hmmax⟩ := H.toSimpleGraph.exists_isMatchOn_maxMatchedOn H.vertices.toFinset
    refine ⟨matchOnToSubgraph H m hm, isMatching_matchOnToSubgraph H m hm, fun x ↦ ?_⟩
    have hunm := matchedOn_add_unmatchedOn H.vertices.toFinset m
    rw [hmmax, hmax] at hunm
    have h0 : unmatchedOn H.vertices.toFinset m = 0 := by omega
    rw [unmatchedOn_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
    have hne : m x.1 ≠ none := h0 (List.mem_toFinset.mpr x.2)
    exact Option.isSome_iff_ne_none.mpr hne

/-- Executable Gallai–Edmonds set `D(H)`: declared vertices whose deletion preserves the maximum
matching cardinality. -/
@[expose] def computeD (H : Graph) : List ℕ :=
  let nu := H.maximumMatching.length
  H.distinctVertices.filter fun v ↦
    decide ((Graph.mk (H.distinctVertices.filter fun u ↦ decide (u ≠ v))
      H.edges).maximumMatching.length = nu)

/-- Exact membership characterization of `computeD`. -/
theorem mem_computeD_iff (H : Graph) (v : ℕ) :
    v ∈ computeD H ↔ v ∈ H.toSimpleGraph.gallaiEdmondsD H.vertices.toFinset := by
  simp only [computeD, List.mem_filter, Graph.mem_distinctVertices, decide_eq_true_eq,
    mem_gallaiEdmondsD, List.mem_toFinset]
  have hmul : ∀ a b : ℕ, a = b ↔ 2 * a = 2 * b := fun a b ↦ by omega
  rw [hmul, two_mul_length_maximumMatching, two_mul_length_maximumMatching]
  have hS : (H.distinctVertices.filter fun u ↦ decide (u ≠ v)).toFinset =
      H.vertices.toFinset.erase v := by
    ext x
    simp [Graph.mem_distinctVertices, and_comm]
  have hG : (Graph.mk (H.distinctVertices.filter fun u ↦ decide (u ≠ v)) H.edges).toSimpleGraph =
      H.toSimpleGraph := rfl
  rw [hG, hS]
  constructor
  · rintro ⟨hv, hmax⟩
    refine ⟨hv, ?_⟩
    obtain ⟨m, hm, hmmax⟩ :=
      H.toSimpleGraph.exists_isMatchOn_maxMatchedOn (H.vertices.toFinset.erase v)
    refine ⟨m, isMatchOn_mono hm (Finset.erase_subset v _), ?_,
      isMatchOn_none_of_notMem hm (Finset.notMem_erase v _)⟩
    rw [← matchedOn_eq_of_isMatchOn hm (Finset.erase_subset v _), hmmax, hmax]
  · rintro ⟨hv, m, hm, hmmax, hmv⟩
    refine ⟨hv, le_antisymm ?_ ?_⟩
    · obtain ⟨m', hm', hm'max⟩ :=
        H.toSimpleGraph.exists_isMatchOn_maxMatchedOn (H.vertices.toFinset.erase v)
      rw [← hm'max, matchedOn_eq_of_isMatchOn hm' (Finset.erase_subset v _)]
      exact matchedOn_le_maxMatchedOn (isMatchOn_mono hm' (Finset.erase_subset v _))
    · have hm' : H.toSimpleGraph.IsMatchOn (H.vertices.toFinset.erase v) m := by
        refine ⟨fun x y hxy ↦ ?_, hm.2⟩
        have h1 := hm.1 x y hxy
        have hxne : x ≠ v := fun hx ↦ by rw [hx, hmv] at hxy; cases hxy
        have hyne : y ≠ v := fun hy ↦ by
          have := hm.2 x y hxy
          rw [hy, hmv] at this
          cases this
        exact ⟨Finset.mem_erase.mpr ⟨hxne, h1.1⟩, Finset.mem_erase.mpr ⟨hyne, h1.2.1⟩, h1.2.2⟩
      rw [← hmmax, ← matchedOn_eq_of_isMatchOn hm' (Finset.erase_subset v _)]
      exact matchedOn_le_maxMatchedOn hm'

/-- `computeD H` has no duplicates. -/
theorem nodup_computeD (H : Graph) : (computeD H).Nodup :=
  (H.nodup_distinctVertices).filter _

/-- `computeD H` has `toFinset = H.toSimpleGraph.gallaiEdmondsD H.vertices.toFinset`. -/
theorem toFinset_computeD (H : Graph) :
    (computeD H).toFinset = H.toSimpleGraph.gallaiEdmondsD H.vertices.toFinset := by
  ext v; simp [mem_computeD_iff]

/-- Executable Gallai–Edmonds set `A(H)`: vertices outside `D` having a neighbor in `D`. -/
@[expose] def computeA (H : Graph) (D : List ℕ) : List ℕ :=
  (H.distinctVertices.filter fun v ↦ !D.contains v).filter fun v ↦
    D.any fun u ↦ H.adjBool u v

/-- Exact membership characterization of `computeA H (computeD H)`. -/
theorem mem_computeA_iff (H : Graph) (v : ℕ) :
    v ∈ computeA H (computeD H) ↔ v ∈ H.toSimpleGraph.gallaiEdmondsA H.vertices.toFinset := by
  simp only [computeA, List.mem_filter, Graph.mem_distinctVertices, Bool.not_eq_true',
    Bool.eq_false_iff, ne_eq, List.contains_iff_mem, List.any_eq_true, Graph.adjBool_eq_true_iff,
    mem_gallaiEdmondsA, List.mem_toFinset, mem_computeD_iff]
  constructor
  · rintro ⟨⟨hv, hnotD⟩, u, huD, hadj⟩
    exact ⟨hv, hnotD, u, huD, hadj⟩
  · rintro ⟨hv, hnotD, u, huD, hadj⟩
    exact ⟨⟨hv, hnotD⟩, u, huD, hadj⟩

/-- `computeA H D` has no duplicates. -/
theorem nodup_computeA (H : Graph) (D : List ℕ) : (computeA H D).Nodup :=
  ((H.nodup_distinctVertices).filter _).filter _

/-- `computeA H (computeD H)` has `toFinset = gallaiEdmondsA`. -/
theorem toFinset_computeA (H : Graph) :
    (computeA H (computeD H)).toFinset = H.toSimpleGraph.gallaiEdmondsA H.vertices.toFinset := by
  ext v; simp [mem_computeA_iff]

/-- One BFS-expansion step inside `D` preserving the list order of `D`. -/
@[expose] def expandCompStep (H : Graph) (D S : List ℕ) : List ℕ :=
  D.filter fun v ↦ S.contains v || S.any fun w ↦ H.adjBool w v

/-- Connected component of `u` inside `H[D]` (as a sublist of `D`). -/
@[expose] def reachComp (H : Graph) (D : List ℕ) (u : ℕ) : List ℕ :=
  (expandCompStep H D)^[D.length] [u]

/-- Unique connected components of `H[D]` (each represented once by its first vertex in `D`). -/
@[expose] def computeDComps (H : Graph) (D : List ℕ) : List (List ℕ) :=
  (D.filter fun u ↦ decide ((reachComp H D u).head? = some u)).map (reachComp H D)

private theorem walk_last_step {α : Type*} {G : SimpleGraph α} {a b : α} (p : G.Walk a b) :
    (p.length = 0 ∧ a = b) ∨ ∃ c, ∃ q : G.Walk a c, G.Adj c b ∧ q.length + 1 = p.length := by
  induction p with
  | nil => exact Or.inl ⟨rfl, rfl⟩
  | @cons x y z h q ih =>
    rcases ih with ⟨hq0, rfl⟩ | ⟨c, q', hadj, hlen⟩
    · exact Or.inr ⟨x, .nil, h, by simp [hq0]⟩
    · exact Or.inr ⟨c, .cons h q', hadj, by simp [hlen]⟩

private theorem mem_expandCompStep_iter_iff (H : Graph) (D : List ℕ) (u : ℕ) (hu : u ∈ D) :
    ∀ k v, v ∈ (expandCompStep H D)^[k] [u] ↔
      ∃ hv : v ∈ D, ∃ p : (H.toSimpleGraph.induce {x | x ∈ D}).Walk ⟨u, hu⟩ ⟨v, hv⟩,
        p.length ≤ k := by
  intro k
  induction k with
  | zero =>
    intro v
    simp only [Function.iterate_zero, id_eq, List.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨hu, .nil, le_rfl⟩
    · rintro ⟨hv, p, hp⟩
      have hlen : p.length = 0 := Nat.eq_zero_of_le_zero hp
      cases p with
      | nil => rfl
      | cons _ _ => simp at hlen
  | succ k ih =>
    intro v
    rw [Function.iterate_succ_apply']
    simp only [expandCompStep, List.mem_filter, Bool.or_eq_true, List.contains_iff_mem,
      List.any_eq_true, Graph.adjBool_eq_true_iff]
    constructor
    · rintro ⟨hv, hmem | ⟨w, hw, hadj⟩⟩
      · obtain ⟨_, p, hp⟩ := (ih v).mp hmem
        exact ⟨hv, p, by omega⟩
      · obtain ⟨hwD, p, hp⟩ := (ih w).mp hw
        have hadj' : (H.toSimpleGraph.induce {x | x ∈ D}).Adj ⟨w, hwD⟩ ⟨v, hv⟩ := hadj
        refine ⟨hv, p.concat hadj', ?_⟩
        rw [SimpleGraph.Walk.length_concat]; omega
    · rintro ⟨hv, p, hp⟩
      rcases walk_last_step p with ⟨_, heq⟩ | ⟨w, q, hadj, hqlen⟩
      · have huv : u = v := congrArg Subtype.val heq
        subst huv
        exact ⟨hv, Or.inl ((ih u).mpr ⟨hv, .nil, Nat.zero_le k⟩)⟩
      · refine ⟨hv, Or.inr ⟨w.1, (ih w.1).mpr ⟨w.2, q, by omega⟩, hadj⟩⟩

/-- Exact reachability characterization of `reachComp H D u`. -/
theorem mem_reachComp_iff (H : Graph) (D : List ℕ) (u : ℕ) (hu : u ∈ D) (v : ℕ) :
    v ∈ reachComp H D u ↔
      ∃ hv : v ∈ D, (H.toSimpleGraph.induce {x | x ∈ D}).Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
  rw [reachComp, mem_expandCompStep_iter_iff H D u hu D.length v]
  constructor
  · rintro ⟨hv, p, _⟩
    exact ⟨hv, ⟨p⟩⟩
  · rintro ⟨hv, ⟨p⟩⟩
    refine ⟨hv, p.toPath.1, ?_⟩
    have hnodup : p.toPath.1.support.Nodup := p.toPath.2.support_nodup
    have hsub : p.toPath.1.support.map Subtype.val ⊆ D := by
      intro x hx
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
      exact y.2
    have hnodup' : (p.toPath.1.support.map Subtype.val).Nodup :=
      hnodup.map Subtype.val_injective
    have hle : (p.toPath.1.support.map Subtype.val).length ≤ D.length := by
      have h1 : (p.toPath.1.support.map Subtype.val).toFinset.card ≤ D.toFinset.card :=
        Finset.card_le_card (fun x hx ↦ List.mem_toFinset.mpr (hsub (List.mem_toFinset.mp hx)))
      rw [List.toFinset_card_of_nodup hnodup'] at h1
      exact h1.trans D.toFinset_card_le
    rw [List.length_map, SimpleGraph.Walk.length_support] at hle
    omega

/-- `reachComp H D u` is a sublist of `D` (for `D.length ≥ 1`, hence whenever `u ∈ D`). -/
theorem reachComp_eq_filter (H : Graph) (D : List ℕ) (u : ℕ) (hu : u ∈ D) :
    ∃ p : ℕ → Bool, reachComp H D u = D.filter p := by
  have hpos : 0 < D.length := List.length_pos_of_mem hu
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  rw [reachComp, hk, Function.iterate_succ_apply']
  exact ⟨_, rfl⟩

/-- `reachComp H D` is constant across any connected component of `H[D]`. -/
theorem reachComp_eq_of_mem (H : Graph) (D : List ℕ) {u v : ℕ} (hu : u ∈ D)
    (hv : v ∈ reachComp H D u) : reachComp H D v = reachComp H D u := by
  obtain ⟨hvD, hreach⟩ := (mem_reachComp_iff H D u hu v).mp hv
  obtain ⟨pu, hpu⟩ := reachComp_eq_filter H D u hu
  obtain ⟨pv, hpv⟩ := reachComp_eq_filter H D v hvD
  rw [hpu, hpv]
  refine List.filter_congr fun x hx ↦ ?_
  rw [Bool.eq_iff_iff]
  have h1 : pv x = true ↔ x ∈ reachComp H D v := by
    rw [hpv, List.mem_filter]; exact ⟨fun h ↦ ⟨hx, h⟩, fun h ↦ h.2⟩
  have h2 : pu x = true ↔ x ∈ reachComp H D u := by
    rw [hpu, List.mem_filter]; exact ⟨fun h ↦ ⟨hx, h⟩, fun h ↦ h.2⟩
  rw [h1, h2, mem_reachComp_iff H D v hvD x, mem_reachComp_iff H D u hu x]
  exact ⟨fun ⟨hxD, hr⟩ ↦ ⟨hxD, hreach.trans hr⟩, fun ⟨hxD, hr⟩ ↦ ⟨hxD, hreach.symm.trans hr⟩⟩

/-- `u ∈ reachComp H D u` whenever `u ∈ D`. -/
theorem self_mem_reachComp (H : Graph) (D : List ℕ) {u : ℕ} (hu : u ∈ D) :
    u ∈ reachComp H D u :=
  (mem_reachComp_iff H D u hu u).mpr ⟨hu, SimpleGraph.Reachable.refl _⟩

/-- Every component in `computeDComps H D` is nonempty and `Nodup` (when `D.Nodup`). -/
theorem nodup_of_mem_computeDComps {H : Graph} {D C : List ℕ} (hD : D.Nodup)
    (hC : C ∈ computeDComps H D) : C.Nodup ∧ C ≠ [] := by
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hC
  have huD : u ∈ D := (List.mem_filter.mp hu).1
  obtain ⟨p, hp⟩ := reachComp_eq_filter H D u huD
  refine ⟨hp ▸ hD.filter p, fun h ↦ ?_⟩
  have := self_mem_reachComp H D huD
  rw [h] at this
  cases this

private theorem reachComp_iff_gallaiEdmonds_reach (H : Graph) {u : ℕ}
    (huD : u ∈ computeD H) (x : ℕ) :
    x ∈ reachComp H (computeD H) u ↔
      ∃ hu : u ∈ H.toSimpleGraph.gallaiEdmondsD H.vertices.toFinset,
      ∃ hx : x ∈ H.toSimpleGraph.gallaiEdmondsD H.vertices.toFinset,
        (H.toSimpleGraph.induce (H.toSimpleGraph.gallaiEdmondsD H.vertices.toFinset)).Reachable
          ⟨u, hu⟩ ⟨x, hx⟩ := by
  rw [mem_reachComp_iff H (computeD H) u huD x]
  have huGE : u ∈ H.toSimpleGraph.gallaiEdmondsD H.vertices.toFinset :=
    (mem_computeD_iff H u).mp huD
  let f₁ : H.toSimpleGraph.induce {x | x ∈ computeD H} →g
      H.toSimpleGraph.induce (H.toSimpleGraph.gallaiEdmondsD H.vertices.toFinset) :=
    ⟨fun y ↦ ⟨y.1, (mem_computeD_iff H y.1).mp y.2⟩, fun h ↦ h⟩
  let f₂ : H.toSimpleGraph.induce (H.toSimpleGraph.gallaiEdmondsD H.vertices.toFinset) →g
      H.toSimpleGraph.induce {x | x ∈ computeD H} :=
    ⟨fun y ↦ ⟨y.1, (mem_computeD_iff H y.1).mpr y.2⟩, fun h ↦ h⟩
  constructor
  · rintro ⟨hxD, ⟨p⟩⟩
    exact ⟨huGE, (mem_computeD_iff H x).mp hxD, ⟨p.map f₁⟩⟩
  · rintro ⟨_, hxGE, ⟨p⟩⟩
    exact ⟨(mem_computeD_iff H x).mpr hxGE, ⟨p.map f₂⟩⟩

/-- Exact correspondence between `computeDComps H (computeD H)` and `gallaiEdmondsComps`. -/
theorem mem_computeDComps_toFinset_iff (H : Graph) (K : Finset ℕ) :
    K ∈ (computeDComps H (computeD H)).map List.toFinset ↔
      K ∈ H.toSimpleGraph.gallaiEdmondsComps H.vertices.toFinset := by
  rw [mem_gallaiEdmondsComps_iff]
  simp only [List.mem_map, computeDComps, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨_, ⟨u, ⟨huD, _⟩, rfl⟩, rfl⟩
    refine ⟨u, (mem_computeD_iff H u).mp huD, fun x ↦ ?_⟩
    rw [List.mem_toFinset]
    exact reachComp_iff_gallaiEdmonds_reach H huD x
  · rintro ⟨u, huGE, hK⟩
    have huD : u ∈ computeD H := (mem_computeD_iff H u).mpr huGE
    have hne : reachComp H (computeD H) u ≠ [] := fun h ↦ by
      have := self_mem_reachComp H (computeD H) huD; rw [h] at this; cases this
    cases hhead : (reachComp H (computeD H) u).head? with
    | none => exact absurd (List.head?_eq_none_iff.mp hhead) hne
    | some r =>
      have hr : r ∈ reachComp H (computeD H) u := List.mem_of_head? hhead
      have hrD : r ∈ computeD H := ((mem_reachComp_iff H (computeD H) u huD r).mp hr).1
      have hreq : reachComp H (computeD H) r = reachComp H (computeD H) u :=
        reachComp_eq_of_mem H (computeD H) huD hr
      refine ⟨reachComp H (computeD H) r, ⟨r, ⟨hrD, by rw [hreq, hhead]⟩, rfl⟩, ?_⟩
      rw [hreq]
      ext x
      rw [List.mem_toFinset, hK x]
      exact reachComp_iff_gallaiEdmonds_reach H huD x

/-- Distinct elements of `computeDComps H D` have distinct `Finset`s (when `D.Nodup`). -/
theorem nodup_computeDComps_toFinset (H : Graph) (D : List ℕ) (hD : D.Nodup) :
    ((computeDComps H D).map List.toFinset).Nodup := by
  unfold computeDComps
  rw [List.map_map]
  refine (hD.filter _).map_on ?_
  intro u hu v hv hEq
  dsimp only [Function.comp_apply] at hEq
  have huD : u ∈ D := (List.mem_filter.mp hu).1
  have huHead : (reachComp H D u).head? = some u := decide_eq_true_eq.mp (List.mem_filter.mp hu).2
  have hvHead : (reachComp H D v).head? = some v := decide_eq_true_eq.mp (List.mem_filter.mp hv).2
  have hvMem : v ∈ reachComp H D u := by
    have hvSelf : v ∈ (reachComp H D v).toFinset :=
      List.mem_toFinset.mpr (self_mem_reachComp H D (List.mem_filter.mp hv).1)
    exact List.mem_toFinset.mp (hEq.symm ▸ hvSelf)
  have hlistEq : reachComp H D v = reachComp H D u := reachComp_eq_of_mem H D huD hvMem
  rw [hlistEq, huHead] at hvHead
  exact Option.some.inj hvHead

/-- The number of components in `computeDComps H (computeD H)` equals
`(H.toSimpleGraph.gallaiEdmondsComps H.vertices.toFinset).card`. -/
theorem length_computeDComps (H : Graph) :
    (computeDComps H (computeD H)).length =
      (H.toSimpleGraph.gallaiEdmondsComps H.vertices.toFinset).card := by
  have hnodup := nodup_computeDComps_toFinset H (computeD H) (nodup_computeD H)
  have hset : ((computeDComps H (computeD H)).map List.toFinset).toFinset =
      H.toSimpleGraph.gallaiEdmondsComps H.vertices.toFinset := by
    ext K; simp [mem_computeDComps_toFinset_iff]
  rw [← hset, List.toFinset_card_of_nodup hnodup, List.length_map]

/-- Every Gallai–Edmonds odd component `K` is factor-critical: deleting any vertex `c ∈ K`
leaves a graph with a perfect matching on `K \ {c}`. -/
theorem gallaiEdmondsComps_factorCritical {W : Type*} [DecidableEq W]
    {H : SimpleGraph W} {S K : Finset W}
    (hK : K ∈ H.gallaiEdmondsComps S) {c : W} (hc : c ∈ K) :
    H.maxMatchedOn (K.erase c) = (K.erase c).card := by
  have hcD : c ∈ H.gallaiEdmondsD S := ((H.gallaiEdmondsComps_props S).1 K hK).2.1 hc
  obtain ⟨_, m, hm, hmmax, hmc⟩ := mem_gallaiEdmondsD.mp hcD
  have htight := (H.gallai_edmonds_tightness hm hmmax).2 K hK
  have huniq : ∀ x ∈ K, (m x = none ∨ ∃ y, m x = some y ∧ y ∉ K) → x = c := fun x hx hcond ↦ by
    obtain ⟨z, _, hz⟩ := htight
    exact (hz x ⟨hx, hcond⟩).trans (hz c ⟨hc, Or.inl hmc⟩).symm
  let mK : W → Option W := fun x ↦ if x ∈ K.erase c then m x else none
  have hmK_in : ∀ x ∈ K.erase c, ∃ y ∈ K.erase c, m x = some y := fun x hx ↦ by
    obtain ⟨hxc, hxK⟩ := Finset.mem_erase.mp hx
    cases hmx : m x with
    | none => exact absurd (huniq x hxK (Or.inl hmx)) hxc
    | some y =>
      have hyK : y ∈ K := by
        by_contra hnotK
        exact hxc (huniq x hxK (Or.inr ⟨y, hmx, hnotK⟩))
      have hyc : y ≠ c := fun h ↦ by
        have := hm.2 x y hmx
        rw [h, hmc] at this
        cases this
      exact ⟨y, Finset.mem_erase.mpr ⟨hyc, hyK⟩, rfl⟩
  have hmK : H.IsMatchOn (K.erase c) mK := by
    refine ⟨fun x y hxy ↦ ?_, fun x y hxy ↦ ?_⟩
    · simp only [mK] at hxy
      split_ifs at hxy with hx
      obtain ⟨y', hy', hxy'⟩ := hmK_in x hx
      have hy_eq : y = y' := Option.some.inj (hxy.symm.trans hxy')
      exact ⟨hx, hy_eq ▸ hy', (hm.1 x y hxy).2.2⟩
    · simp only [mK] at hxy ⊢
      split_ifs at hxy with hx
      obtain ⟨y', hy', hxy'⟩ := hmK_in x hx
      have hy_eq : y = y' := Option.some.inj (hxy.symm.trans hxy')
      simp [hy_eq ▸ hy', hm.2 x y hxy]
  have hcard : matchedOn (K.erase c) mK = (K.erase c).card := by
    rw [matchedOn_def]
    have hfilt : (K.erase c).filter (fun x ↦ (mK x).isSome) = K.erase c := by
      ext x
      simp only [Finset.mem_filter, and_iff_left_iff_imp]
      intro hx
      obtain ⟨y, _, hxy⟩ := hmK_in x hx
      simp only [mK, hx, ↓reduceIte, hxy, Option.isSome_some]
    rw [hfilt]
  exact le_antisymm (H.maxMatchedOn_le_card _) (hcard ▸ matchedOn_le_maxMatchedOn hmK)

theorem WeightedGraph.maxWeight_eq_zero_or_mem (G : WeightedGraph) :
    G.maxWeight = 0 ∨ ∃ row ∈ G.weight, ∃ w, some w ∈ row ∧ G.maxWeight = w := by
  have hfold_mem : ∀ (l : List ℕ) (a : ℕ),
      l.foldl (fun acc x ↦ if decide (acc ≤ x) then x else acc) a = a ∨
        l.foldl (fun acc x ↦ if decide (acc ≤ x) then x else acc) a ∈ l := by
    intro l; induction l with
    | nil => intro _; exact Or.inl rfl
    | cons x xs ih =>
      intro a; simp only [List.foldl_cons]
      rcases ih (if decide (a ≤ x) then x else a) with h | h
      · rw [h]; split_ifs
        · exact Or.inr (List.mem_cons_self ..)
        · exact Or.inl rfl
      · exact Or.inr (List.mem_cons_of_mem _ h)
  unfold WeightedGraph.maxWeight
  rcases hfold_mem (G.weight.flatMap fun row ↦ row.map fun o ↦ o.getD 0) 0 with h0 | hmem
  · exact Or.inl h0
  · obtain ⟨row, hrow, hmem1⟩ := List.mem_flatMap.mp hmem
    obtain ⟨o, ho, hval⟩ := List.mem_map.mp hmem1
    cases o with
    | none => exact Or.inl hval.symm
    | some w => exact Or.inr ⟨row, hrow, w, ho, hval.symm⟩

end Papers.arxiv_2208_06847
