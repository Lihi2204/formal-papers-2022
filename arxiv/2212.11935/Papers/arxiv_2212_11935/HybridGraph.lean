module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alif Ahmed, Farzana Ahmed Siddique, Kevin
   Skadron, "GraphTango: A Hybrid Representation Format for Efficient Streaming Graph Updates
   and Analysis", arXiv:2212.11935, https://arxiv.org/abs/2212.11935. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.DataStructure.StateTransition.Impl
public import Papers.arxiv_2212_11935.VertexStorage
import Mathlib.Tactic.FinCases

/-!
# GraphTango Multi-Vertex Hybrid Graph and `StateTransitionImpl` Refinement

This module packages the per-vertex three-tier storage from `VertexStorage.lean` into a full
multi-vertex GraphTango streaming graph representation (`HybridGraph`) implementing the abstract
dynamic directed labeled graph specification (`graphSpec`) via
`Cslib.DataStructure.StateTransitionImpl` (Sections 3 and 4 of Alif Ahmed, Farzana Ahmed Siddique,
and Kevin Skadron, *GraphTango: A Hybrid Representation Format for Efficient Streaming Graph Updates
and Analysis*, `arXiv:2212.11935`, `main.tex:265-362`).

## Main definitions

* `Papers.arxiv_2212_11935.GraphState`, `GraphOp`, `graphOutDeg`, `graphNeighbors`, `graphStep`,
  `graphSpec`: deterministic `Cslib.DataStructure.StateTransitionSpec` for streaming directed
  labeled graphs supporting `insertEdge`, `deleteEdge`, `lookupEdge`, `degree`, and `traverse`.
* `Papers.arxiv_2212_11935.HybridGraph`, `HybridGraph.empty`, `HybridGraph.step`,
  `HybridGraph.Rep`, `HybridGraph.exec`, `HybridGraph.impl`: multi-vertex `edgeMeta` array and
  `Cslib.DataStructure.StateTransitionImpl` refinement.

## Main results

* `HybridGraph.traverse_spec`: contiguous edge traversal visits every outgoing edge of `src`
  exactly once (`Nodup`, exact out-degree, exact `Finset` equality) without ever touching Type3
  hash tables (`main.tex:289, 360-361`).
* `HybridGraph.impl`: end-to-end `StateTransitionImpl` soundness across all five operations.
* `paper_hybridGraph_lifecycle_witness`: concrete non-degenerate witness walking a vertex through
  `Type1 → Type2 → Type3` promotion, in-place duplicate update, `Type3` swap-with-last compaction
  deletion, and `Type3 → Type2 → Type1` demotion.
-/

public section

namespace Papers.arxiv_2212_11935

open Cslib.DataStructure

/-- Abstract dynamic directed labeled graph state over `Fin numV` with edge properties in `P`. -/
abbrev GraphState (numV : ℕ) (P : Type) := Fin numV → Fin numV → Option P

/-- Streaming graph operations supported by GraphTango (`main.tex:344-362`): edge insertion,
edge deletion, edge lookup, vertex degree query, and neighborhood traversal. -/
inductive GraphOp (numV : ℕ) (P : Type) where
  /-- Insert or update edge `(src, dst, prop)` (`main.tex:344`). -/
  | insertEdge (src dst : Fin numV) (prop : P)
  /-- Delete edge `(src, dst)` if present (`main.tex:353`). -/
  | deleteEdge (src dst : Fin numV)
  /-- Query edge `(src, dst)` returning `Option P`. -/
  | lookupEdge (src dst : Fin numV)
  /-- Query current out-degree of `src`. -/
  | degree (src : Fin numV)
  /-- Traverse the current outgoing neighborhood of `src` as a set of `(dst, prop)` pairs
  (`main.tex:360`). -/
  | traverse (src : Fin numV)

/-- Return type for each `GraphOp`. -/
abbrev GraphOp.Result {numV : ℕ} {P : Type} : GraphOp numV P → Type
  | .insertEdge _ _ _ => Unit
  | .deleteEdge _ _ => Unit
  | .lookupEdge _ _ => Option P
  | .degree _ => ℕ
  | .traverse _ => Finset (EdgeEntry (Fin numV) P)

/-- Abstract out-degree of `src` in `s`. -/
def graphOutDeg {numV : ℕ} {P : Type} (s : GraphState numV P) (src : Fin numV) : ℕ :=
  ((Finset.univ : Finset (Fin numV)).filter fun dst => (s src dst).isSome = true).card

/-- Abstract outgoing neighborhood of `src` in `s` as a `Finset` of `EdgeEntry`. -/
def graphNeighbors {numV : ℕ} {P : Type} [DecidableEq P]
    (s : GraphState numV P) (src : Fin numV) : Finset (EdgeEntry (Fin numV) P) :=
  (Finset.univ : Finset (Fin numV)).biUnion fun dst =>
    match s src dst with
    | none => ∅
    | some p => {⟨dst, p⟩}

/-- Abstract deterministic transition function for streaming directed labeled graphs. -/
def graphStep {numV : ℕ} {P : Type} [DecidableEq P]
    (s : GraphState numV P) : (o : GraphOp numV P) → GraphState numV P × o.Result
  | .insertEdge src dst prop =>
    (Function.update s src (Function.update (s src) dst (some prop)), ())
  | .deleteEdge src dst =>
    (Function.update s src (Function.update (s src) dst none), ())
  | .lookupEdge src dst => (s, s src dst)
  | .degree src => (s, graphOutDeg s src)
  | .traverse src => (s, graphNeighbors s src)

/-- Deterministic `Cslib.DataStructure.StateTransitionSpec` for streaming directed labeled graphs.
-/
abbrev graphSpec (numV : ℕ) (P : Type) [DecidableEq P] : StateTransitionSpec :=
  StateTransitionSpec.ofFn (graphStep (numV := numV) (P := P)) (fun _ _ => True)

/-- Concrete multi-vertex GraphTango state: an `edgeMeta` array indexed by `Fin numV` storing each
vertex's three-tier `VertexStorage` (`main.tex:268-270`). -/
@[ext]
structure HybridGraph (numV : ℕ) (P : Type) where
  /-- Per-vertex neighborhood metadata and edge storage (`edgeMeta`). -/
  edgeMeta : Fin numV → VertexStorage (Fin numV) P

namespace HybridGraph

/-- Initial empty GraphTango graph (all vertices start as empty `Type1`). -/
def empty (numV : ℕ) (P : Type) : HybridGraph numV P :=
  ⟨fun _ => VertexStorage.empty (Fin numV) P⟩

/-- Execute one `GraphOp` on a concrete `HybridGraph`. -/
def step {numV : ℕ} {P : Type} [DecidableEq P] (cfg : HybridConfig)
    (π : ∀ m, Fin numV → Equiv.Perm (Fin m))
    (g : HybridGraph numV P) : (o : GraphOp numV P) → HybridGraph numV P × o.Result
  | .insertEdge src dst prop =>
    (⟨Function.update g.edgeMeta src ((g.edgeMeta src).insertEdge cfg π dst prop)⟩, ())
  | .deleteEdge src dst =>
    (⟨Function.update g.edgeMeta src ((g.edgeMeta src).deleteEdge cfg π dst)⟩, ())
  | .lookupEdge src dst => (g, (g.edgeMeta src).lookupEdge π dst)
  | .degree src => (g, (g.edgeMeta src).deg)
  | .traverse src => (g, (g.edgeMeta src).edges.toFinset)

/-- Representation relation `Rep cfg π s g`: every vertex satisfies `VertexStorage.WF` and its
concrete `lookupEdge` agrees identically with `s`. -/
structure Rep {numV : ℕ} {P : Type} (cfg : HybridConfig)
    (π : ∀ m, Fin numV → Equiv.Perm (Fin m))
    (s : GraphState numV P) (g : HybridGraph numV P) : Prop where
  /-- Every vertex satisfies the three-tier representation invariant. -/
  wf : ∀ u : Fin numV, (g.edgeMeta u).WF cfg π
  /-- Concrete lookup matches the abstract edge map on every `(src, dst)`. -/
  lookup_eq : ∀ src dst : Fin numV, (g.edgeMeta src).lookupEdge π dst = s src dst

/-- The empty GraphTango graph represents the empty abstract graph. -/
theorem rep_empty {numV : ℕ} {P : Type} (cfg : HybridConfig)
    (π : ∀ m, Fin numV → Equiv.Perm (Fin m)) :
    Rep cfg π (fun _ _ => none) (empty numV P) where
  wf _ := VertexStorage.wf_empty cfg π
  lookup_eq _ dst :=
    (VertexStorage.lookupEdge_eq_none_iff (VertexStorage.wf_empty cfg π) dst).mpr
      fun _ h => by simp [VertexStorage.empty_edges] at h

/-- **Hash-free contiguous edge traversal theorem (`main.tex:289, 360-361`)**:
under `Rep cfg π s g`, the contiguous edge list `(g.edgeMeta src).edges` has zero duplicates,
exact length `graphOutDeg s src`, and `toFinset = graphNeighbors s src`. -/
theorem traverse_spec {numV : ℕ} {P : Type} [DecidableEq P] {cfg : HybridConfig}
    {π : ∀ m, Fin numV → Equiv.Perm (Fin m)} {s : GraphState numV P} {g : HybridGraph numV P}
    (hrep : Rep cfg π s g) (src : Fin numV) :
    (g.edgeMeta src).edges.Nodup ∧
    (g.edgeMeta src).deg = graphOutDeg s src ∧
    (g.edgeMeta src).edges.toFinset = graphNeighbors s src := by
  have hwf := hrep.wf src
  have hnod_dst := hwf.nodup_dst
  have hnod_edges : (g.edgeMeta src).edges.Nodup := List.Nodup.of_map EdgeEntry.dst hnod_dst
  have hmem_iff : ∀ e : EdgeEntry (Fin numV) P,
      e ∈ (g.edgeMeta src).edges ↔ s src e.dst = some e.prop := by
    intro e
    rw [← hrep.lookup_eq src e.dst, VertexStorage.lookupEdge_eq_some_iff hwf e.dst e.prop]
  have htoFinset : (g.edgeMeta src).edges.toFinset = graphNeighbors s src := by
    ext e
    simp only [List.mem_toFinset, graphNeighbors, Finset.mem_biUnion, Finset.mem_univ, true_and]
    rw [hmem_iff e]
    constructor
    · intro hs
      refine ⟨e.dst, ?_⟩
      rw [hs]; simp
    · rintro ⟨d, hd⟩
      cases hsd : s src d with
      | none => simp [hsd] at hd
      | some p =>
        simp only [hsd, Finset.mem_singleton] at hd
        subst hd; exact hsd
  have hdeg : (g.edgeMeta src).deg = graphOutDeg s src := by
    rw [VertexStorage.deg_eq_length]
    dsimp only [graphOutDeg]
    have hmap_len : ((g.edgeMeta src).edges.map EdgeEntry.dst).length =
        (g.edgeMeta src).edges.length := List.length_map _
    rw [← hmap_len, ← List.toFinset_card_of_nodup hnod_dst]
    congr 1
    ext d
    simp only [List.mem_toFinset, List.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨e, he, rfl⟩
      rw [(hmem_iff e).mp he]; rfl
    · intro hsome
      cases hsd : s src d with
      | none => simp [hsd] at hsome
      | some p => exact ⟨⟨d, p⟩, (hmem_iff ⟨d, p⟩).mpr hsd, rfl⟩
  exact ⟨hnod_edges, hdeg, htoFinset⟩

/-- Deterministic `Execution` for `HybridGraph`. -/
def exec {numV : ℕ} {P : Type} [DecidableEq P] (cfg : HybridConfig)
    (π : ∀ m, Fin numV → Equiv.Perm (Fin m)) :
    Execution (graphSpec numV P) (HybridGraph numV P) Unit :=
  fun g o a g' _ => HybridGraph.step cfg π g o = (g', a)

/-- **End-to-End GraphTango `StateTransitionImpl` Correctness Theorem (`main.tex:265-362`)**:
GraphTango faithfully implements the abstract streaming directed labeled graph specification
`graphSpec numV P` across `insertEdge`, `deleteEdge`, `lookupEdge`, `degree`, and `traverse`. -/
def impl {numV : ℕ} {P : Type} [DecidableEq P] (cfg : HybridConfig)
    (π : ∀ m, Fin numV → Equiv.Perm (Fin m)) :
    StateTransitionImpl (graphSpec numV P) (HybridGraph.exec cfg π) :=
  StateTransitionImpl.ofFn (Rep cfg π)
    (fun o _ _ => ⟨(step cfg π _ o).2, (step cfg π _ o).1, (), rfl⟩)
    (fun {s g o a g' _} hrep _ he => by
      dsimp only [exec] at he
      have hst : (step cfg π g o).1 = g' := congrArg Prod.fst he
      have hres : (step cfg π g o).2 = a := congrArg Prod.snd he
      subst hst hres
      cases o with
      | insertEdge src dst prop =>
        refine ⟨rfl, ⟨fun u => ?_, fun u d => ?_⟩⟩
        · dsimp only [step]
          by_cases hu : u = src
          · subst hu; rw [Function.update_self]
            exact VertexStorage.wf_insertEdge (hrep.wf u) dst prop
          · rw [Function.update_of_ne hu]; exact hrep.wf u
        · dsimp only [step, StateTransitionSpec.stepFn, graphStep]
          by_cases hu : u = src
          · subst hu
            rw [Function.update_self, Function.update_self,
              VertexStorage.lookupEdge_insertEdge (hrep.wf u) dst prop d]
            by_cases hd : d = dst
            · subst hd; simp
            · simp [hd, hrep.lookup_eq u d]
          · rw [Function.update_of_ne hu, Function.update_of_ne hu]
            exact hrep.lookup_eq u d
      | deleteEdge src dst =>
        refine ⟨rfl, ⟨fun u => ?_, fun u d => ?_⟩⟩
        · dsimp only [step]
          by_cases hu : u = src
          · subst hu; rw [Function.update_self]
            exact VertexStorage.wf_deleteEdge (hrep.wf u) dst
          · rw [Function.update_of_ne hu]; exact hrep.wf u
        · dsimp only [step, StateTransitionSpec.stepFn, graphStep]
          by_cases hu : u = src
          · subst hu
            rw [Function.update_self, Function.update_self,
              VertexStorage.lookupEdge_deleteEdge (hrep.wf u) dst d]
            by_cases hd : d = dst
            · subst hd; simp
            · simp [hd, hrep.lookup_eq u d]
          · rw [Function.update_of_ne hu, Function.update_of_ne hu]
            exact hrep.lookup_eq u d
      | lookupEdge src dst =>
        exact ⟨hrep.lookup_eq src dst, hrep⟩
      | degree src =>
        exact ⟨(traverse_spec hrep src).2.1, hrep⟩
      | traverse src =>
        exact ⟨(traverse_spec hrep src).2.2, hrep⟩)

end HybridGraph

private theorem deg_eq_filter_card {numV : ℕ} {P : Type}
    {cfg : HybridConfig} {π : ∀ m, Fin numV → Equiv.Perm (Fin m)}
    {v : VertexStorage (Fin numV) P} (hwf : v.WF cfg π) (hpos : 0 < numV) :
    v.deg = ((Finset.univ : Finset (Fin numV)).filter fun d =>
      (v.lookupEdge π d).isSome = true).card := by
  classical
  let u0 : Fin numV := ⟨0, hpos⟩
  have hrep : HybridGraph.Rep cfg π
      (fun u d => if u = u0 then v.lookupEdge π d else none)
      ⟨Function.update (HybridGraph.empty numV P).edgeMeta u0 v⟩ := by
    refine ⟨fun u => ?_, fun u d => ?_⟩
    · dsimp only
      by_cases hu : u = u0
      · subst hu; rw [Function.update_self]; exact hwf
      · rw [Function.update_of_ne hu]; exact VertexStorage.wf_empty cfg π
    · dsimp only
      by_cases hu : u = u0
      · subst hu; simp
      · simp only [Function.update_of_ne hu, hu, ↓reduceIte]
        exact (VertexStorage.lookupEdge_eq_none_iff (VertexStorage.wf_empty cfg π) d).mpr
          fun _ h => by simp [VertexStorage.empty_edges] at h
  have hspec := (HybridGraph.traverse_spec hrep u0).2.1
  dsimp only [graphOutDeg] at hspec
  simp only [Function.update_self, ↓reduceIte] at hspec
  exact hspec

/-- Non-degenerate full-lifecycle witness on a concrete 4-vertex graph with `TH₀ = 1`, `TH₁ = 2`
exercising `Type1 → Type2 → Type3` promotions, in-place duplicate property update, `Type3`
swap-with-last compaction deletion, and `Type3 → Type2 → Type1` demotions. -/
theorem paper_hybridGraph_lifecycle_witness :
    let cfg : HybridConfig := ⟨1, 2, le_refl 1, strictNextPow2_le_two_mul (le_refl 1)⟩
    let π : ∀ m, Fin 4 → Equiv.Perm (Fin m) := fun _ _ => Equiv.refl _
    let v0 : VertexStorage (Fin 4) ℕ := VertexStorage.empty (Fin 4) ℕ
    let v1 := v0.insertEdge cfg π 1 10
    let v2 := v1.insertEdge cfg π 2 20
    let v3 := v2.insertEdge cfg π 3 30
    let v4 := v3.insertEdge cfg π 2 99
    let v5 := v4.deleteEdge cfg π 1
    let v6 := v5.deleteEdge cfg π 3
    v1.vertexType = .type1 ∧
    v2.vertexType = .type2 ∧
    v3.vertexType = .type3 ∧
    v4.lookupEdge π 2 = some 99 ∧
    v5.vertexType = .type2 ∧
    v5.lookupEdge π 1 = none ∧
    v5.lookupEdge π 3 = some 30 ∧
    v6.vertexType = .type1 ∧
    v6.lookupEdge π 2 = some 99 := by
  intro cfg π v0 v1 v2 v3 v4 v5 v6
  have hwf0 := VertexStorage.wf_empty (V := Fin 4) (P := ℕ) cfg π
  have hwf1 := VertexStorage.wf_insertEdge hwf0 1 10
  have hwf2 := VertexStorage.wf_insertEdge hwf1 2 20
  have hwf3 := VertexStorage.wf_insertEdge hwf2 3 30
  have hwf4 := VertexStorage.wf_insertEdge hwf3 2 99
  have hwf5 := VertexStorage.wf_deleteEdge hwf4 1
  have hwf6 := VertexStorage.wf_deleteEdge hwf5 3
  have hl0 : ∀ d : Fin 4, v0.lookupEdge π d = none := fun d =>
    (VertexStorage.lookupEdge_eq_none_iff hwf0 d).mpr fun _ h => by
      simp [VertexStorage.empty_edges] at h
  have hl1 : ∀ d : Fin 4, v1.lookupEdge π d = if d = 1 then some 10 else none := fun d => by
    rw [VertexStorage.lookupEdge_insertEdge hwf0 1 10 d, hl0 d]
  have hl2 : ∀ d : Fin 4, v2.lookupEdge π d =
      if d = 2 then some 20 else if d = 1 then some 10 else none := fun d => by
    rw [VertexStorage.lookupEdge_insertEdge hwf1 2 20 d, hl1 d]
  have hl3 : ∀ d : Fin 4, v3.lookupEdge π d =
      if d = 3 then some 30 else if d = 2 then some 20 else if d = 1 then some 10 else none :=
    fun d => by rw [VertexStorage.lookupEdge_insertEdge hwf2 3 30 d, hl2 d]
  have hl4 : ∀ d : Fin 4, v4.lookupEdge π d =
      if d = 2 then some 99 else if d = 3 then some 30 else if d = 1 then some 10 else none :=
    fun d => by
      rw [VertexStorage.lookupEdge_insertEdge hwf3 2 99 d, hl3 d]
      fin_cases d <;> rfl
  have hl5 : ∀ d : Fin 4, v5.lookupEdge π d =
      if d = 2 then some 99 else if d = 3 then some 30 else none := fun d => by
    rw [VertexStorage.lookupEdge_deleteEdge hwf4 1 d, hl4 d]
    fin_cases d <;> rfl
  have hl6 : ∀ d : Fin 4, v6.lookupEdge π d = if d = 2 then some 99 else none := fun d => by
    rw [VertexStorage.lookupEdge_deleteEdge hwf5 3 d, hl5 d]
    fin_cases d <;> rfl
  have hdeg1 : v1.deg = 1 := by
    rw [deg_eq_filter_card hwf1 (by decide)]
    have : ((Finset.univ : Finset (Fin 4)).filter fun d => (v1.lookupEdge π d).isSome = true) =
        {1} := by ext d; fin_cases d <;> simp [hl1]
    rw [this]; decide
  have hdeg2 : v2.deg = 2 := by
    rw [deg_eq_filter_card hwf2 (by decide)]
    have : ((Finset.univ : Finset (Fin 4)).filter fun d => (v2.lookupEdge π d).isSome = true) =
        {1, 2} := by ext d; fin_cases d <;> simp [hl2]
    rw [this]; decide
  have hdeg3 : v3.deg = 3 := by
    rw [deg_eq_filter_card hwf3 (by decide)]
    have : ((Finset.univ : Finset (Fin 4)).filter fun d => (v3.lookupEdge π d).isSome = true) =
        {1, 2, 3} := by ext d; fin_cases d <;> simp [hl3]
    rw [this]; decide
  have hdeg5 : v5.deg = 2 := by
    rw [deg_eq_filter_card hwf5 (by decide)]
    have : ((Finset.univ : Finset (Fin 4)).filter fun d => (v5.lookupEdge π d).isSome = true) =
        {2, 3} := by ext d; fin_cases d <;> simp [hl5]
    rw [this]; decide
  have hdeg6 : v6.deg = 1 := by
    rw [deg_eq_filter_card hwf6 (by decide)]
    have : ((Finset.univ : Finset (Fin 4)).filter fun d => (v6.lookupEdge π d).isSome = true) =
        {2} := by ext d; fin_cases d <;> simp [hl6]
    rw [this]; decide
  refine ⟨?_, ?_, ?_, by rw [hl4 2]; rfl, ?_, by rw [hl5 1]; rfl, by rw [hl5 3]; rfl, ?_,
    by rw [hl6 2]; rfl⟩
  · rw [hwf1.vertexType_eq, hdeg1]; exact (vertexTypeOf_eq_type1_iff 1 2 1).mpr (by decide)
  · rw [hwf2.vertexType_eq, hdeg2]; exact (vertexTypeOf_eq_type2_iff 1 2 2).mpr (by decide)
  · rw [hwf3.vertexType_eq, hdeg3]
    exact (vertexTypeOf_eq_type3_iff (by decide : 1 ≤ 2)).mpr (by decide)
  · rw [hwf5.vertexType_eq, hdeg5]; exact (vertexTypeOf_eq_type2_iff 1 2 2).mpr (by decide)
  · rw [hwf6.vertexType_eq, hdeg6]; exact (vertexTypeOf_eq_type1_iff 1 2 1).mpr (by decide)

end Papers.arxiv_2212_11935
