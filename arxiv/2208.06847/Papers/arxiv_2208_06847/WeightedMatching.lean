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

public import Papers.arxiv_2208_06847.WeightedMatchingOp3
import CslibFrontier.Computability.Complexity.Problems.Graph.Matching.Correctness
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Edmonds' Minimum-Weight Perfect Matching: Termination, Blossom Lifting, and Optimality

Completes Edmonds' minimum-weight perfect matching algorithm (`edmondsMWPM`):

* `runDualLoop`: iterates `dualStep G` for `dualStepBound G.numVerts` steps; proves termination
  with `done ∈ {1, 2}` (`runDualLoop_spec`) and unconditional dual bit-size / shape bounds
  (`iter_dualStep_maxDualAbs_le`, `iter_dualStep_shape`).
* `LiftState`, `encLiftState`, `initLiftState`, `liftStep`, `liftMatching`: recursively expands
  outermost blossoms using `blossomChildrenGraph` and `Cslib.Complexity.Graph.perfectMatching`
  while preserving edge tightness under the fixed final dual `(st.y, st.blossoms)`.
* `edmondsMWPM`, `matchingWeight`, `edmondsMWPM_spec`: decides existence of a perfect matching
  on any valid `WeightedGraph` and, when one exists, outputs a tight matching achieving exact
  minimum weight `optPMNat (G.toSimpleGraph hG) G.edgeWeight (G.edgeWeight_symm hG)`.
-/

public section

namespace Papers.arxiv_2208_06847

open Finset SimpleGraph Cslib.Complexity Turing.MultiTapeTM

/-! ### Dual Loop Termination and Unconditional Shape Bounds -/

/-- Run Edmonds' primal-dual loop for `dualStepBound G.numVerts` iterations. -/
@[expose] def runDualLoop (G : WeightedGraph) : DualState :=
  (dualStep G)^[dualStepBound G.numVerts] (initDualState G)

/-- `dualStep G` preserves `DualInv G` across any number of iterations. -/
theorem dualInv_iter_dualStep {G : WeightedGraph} (hG : G.IsValid) (k : ℕ) :
    DualInv G ((dualStep G)^[k] (initDualState G)) := by
  induction k with
  | zero => exact dualInv_initDualState G
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (dualStep_spec hG ih).1

/-- If `st_k.done = 0`, then `k ≤ totalPotential G st_k`. -/
theorem iter_dualStep_done_zero_le_potential {G : WeightedGraph} (hG : G.IsValid) (k : ℕ) :
    ((dualStep G)^[k] (initDualState G)).done = 0 →
      k ≤ totalPotential G ((dualStep G)^[k] (initDualState G)) := by
  induction k with
  | zero => intro _; exact Nat.zero_le _
  | succ k ih =>
    intro h0
    rw [Function.iterate_succ_apply'] at h0 ⊢
    set stk := (dualStep G)^[k] (initDualState G)
    have hstk0 : stk.done = 0 := by
      by_contra hne
      rw [dualStep_of_done_ne_zero G hne] at h0
      exact hne h0
    have hle := ih hstk0
    have hlt := (dualStep_spec hG (dualInv_iter_dualStep hG k)).2 hstk0 h0
    change totalPotential G stk < totalPotential G (dualStep G stk) at hlt
    change k + 1 ≤ totalPotential G (dualStep G stk)
    omega

/-- **Dual Loop Termination**: `runDualLoop G` preserves `DualInv G` and terminates in
`done = 1` (optimal tight dual) or `done = 2` (infeasible). -/
theorem runDualLoop_spec {G : WeightedGraph} (hG : G.IsValid) :
    DualInv G (runDualLoop G) ∧ ((runDualLoop G).done = 1 ∨ (runDualLoop G).done = 2) := by
  have hInv := dualInv_iter_dualStep hG (dualStepBound G.numVerts)
  refine ⟨hInv, ?_⟩
  have hle2 : (runDualLoop G).done ≤ 2 := hInv.2.2.2.2.2.2
  have hne0 : (runDualLoop G).done ≠ 0 := by
    intro h0
    have hge := iter_dualStep_done_zero_le_potential hG (dualStepBound G.numVerts) h0
    have hlt := totalPotential_lt_stepBound G (runDualLoop G)
    change dualStepBound G.numVerts ≤ totalPotential G (runDualLoop G) at hge
    omega
  omega

/-- Unconditional bit-size growth bound across `k` iterations of `dualStep G`. -/
theorem iter_dualStep_maxDualAbs_le (G : WeightedGraph) (k : ℕ) :
    max (maxDualAbs ((dualStep G)^[k] (initDualState G))) (2 * G.maxWeight + 1) ≤
      8 ^ k * (2 * G.maxWeight + 1) := by
  induction k with
  | zero =>
    simp only [Function.iterate_zero, id_eq, pow_zero, one_mul, maxDualAbs_initDualState]
    omega
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ']
    calc max (maxDualAbs (dualStep G ((dualStep G)^[k] (initDualState G)))) (2 * G.maxWeight + 1)
        ≤ 8 * max (maxDualAbs ((dualStep G)^[k] (initDualState G))) (2 * G.maxWeight + 1) :=
          dualStep_maxDualAbs_le G _
      _ ≤ 8 * (8 ^ k * (2 * G.maxWeight + 1)) := Nat.mul_le_mul_left 8 ih
      _ = 8 * 8 ^ k * (2 * G.maxWeight + 1) := (Nat.mul_assoc ..).symm

/-- Unconditional shape bounds after `k` iterations of `dualStep G` from `initDualState G`. -/
theorem iter_dualStep_shape (G : WeightedGraph) (k : ℕ) :
    let stk := (dualStep G)^[k] (initDualState G)
    stk.y.length ≤ G.numVerts ∧
    stk.blossoms.length ≤ k ∧
    (∀ bz ∈ stk.blossoms, bz.1.length ≤ G.numVerts ∧ ∀ v ∈ bz.1, v < G.numVerts) ∧
    stk.done ≤ 2 := by
  induction k with
  | zero =>
    simp only [Function.iterate_zero, id_eq, initDualState_y, initDualState_blossoms,
      initDualState_done, List.length_replicate, List.length_nil, le_refl, List.not_mem_nil,
      false_implies, implies_true, Nat.zero_le, and_self]
  | succ k ih =>
    dsimp only at ih ⊢
    rw [Function.iterate_succ_apply']
    have hs := dualStep_shape G ih.1 ih.2.2.1 ih.2.2.2
    exact ⟨hs.1, hs.2.1.trans (Nat.add_le_add_right ih.2.1 1), hs.2.2.1, hs.2.2.2⟩

/-! ### Executable Blossom Lifting and `edmondsMWPM` -/

/-- State of the recursive blossom-expansion pass. -/
@[ext]
structure LiftState where
  /-- Remaining blossoms not yet expanded. -/
  remBlossoms : List (List ℕ × ℤ)
  /-- Accumulated tight matching edges of `G`. -/
  edges : List (ℕ × ℕ)
  deriving DecidableEq, Repr, Inhabited

/-- Multi-Tape TM encoding of `LiftState`. -/
enc_structure encLiftState : LiftState where
  remBlossoms : (encList (encPair (encList encNat) encIntBin)),
  edges : (encList (encPair encNat encNat))

/-- Find a tight edge `(u, v)` of `G` under fixed dual `(y, fixedBlossoms)` whose endpoints lie in
pseudonodes `r₁` and `r₂` of `remBlossoms` (defaulting to `(0, 0)`). -/
@[expose] def findTightEdgeBetween (G : WeightedGraph) (y : List ℤ)
    (fixedBlossoms remBlossoms : List (List ℕ × ℤ)) (r₁ r₂ : ℕ) : ℕ × ℕ :=
  ((List.range G.numVerts).flatMap fun u ↦
    if decide (repNode remBlossoms u = r₁) then
      (List.range G.numVerts).flatMap fun v ↦
        if decide (repNode remBlossoms v = r₂) && isTightEdge G y fixedBlossoms u v then
          [(u, v)]
        else []
    else []).headD (0, 0)

/-- Find a tight edge `(u, v)` inside blossom `B` under fixed dual `(y, fixedBlossoms)` connecting
child pseudonodes `c₁` and `c₂` of `subBlossoms fixedBlossoms B`. -/
@[expose] def findTightEdgeInBlossom (G : WeightedGraph) (y : List ℤ)
    (fixedBlossoms : List (List ℕ × ℤ)) (B : List ℕ) (c₁ c₂ : ℕ) : ℕ × ℕ :=
  let subs := subBlossoms fixedBlossoms B
  (B.flatMap fun u ↦
    if decide (repNode subs u = c₁) then
      B.flatMap fun v ↦
        if decide (repNode subs v = c₂) && isTightEdge G y fixedBlossoms u v then
          [(u, v)]
        else []
    else []).headD (0, 0)

/-- Initial lifting state obtained by lifting the top-level perfect matching on
`contractedTightGraph G st.y st.blossoms`. -/
@[expose] def initLiftState (G : WeightedGraph) (st : DualState) : LiftState :=
  let H := contractedTightGraph G st.y st.blossoms
  let topEdges := (H.perfectMatching.getD []).map fun e ↦
    findTightEdgeBetween G st.y st.blossoms st.blossoms e.1 e.2
  LiftState.mk st.blossoms topEdges

/-- One blossom-expansion step: picks an outermost blossom `B ∈ ls.remBlossoms`, locates its unique
boundary vertex `uExit ∈ B` matched by `ls.edges`, computes a perfect matching on
`blossomChildrenGraph G y fixedBlossoms B \ {cExit}`, and lifts its edges into `G`. -/
@[expose] def liftStep (G : WeightedGraph) (y : List ℤ)
    (fixedBlossoms : List (List ℕ × ℤ)) (ls : LiftState) : LiftState :=
  match (outermostBlossoms ls.remBlossoms).head? with
  | none => ls
  | some bz =>
    let B := bz.1
    let rem' := ls.remBlossoms.filter fun b ↦ decide (b.1 ≠ B)
    let uExit := (B.find? fun u ↦ ls.edges.any fun e ↦ decide (e.1 = u ∨ e.2 = u)).getD 0
    let subs := subBlossoms fixedBlossoms B
    let cExit := repNode subs uExit
    let HB := blossomChildrenGraph G y fixedBlossoms B
    let HBm : Graph := Graph.mk (HB.vertices.filter fun c ↦ decide (c ≠ cExit)) HB.edges
    let childMatch := HBm.perfectMatching.getD []
    let newEdges := childMatch.map fun e ↦ findTightEdgeInBlossom G y fixedBlossoms B e.1 e.2
    LiftState.mk rem' (ls.edges ++ newEdges)

/-- Expand all blossoms in `st` to obtain a tight perfect matching edge list of `G`. -/
@[expose] def liftMatching (G : WeightedGraph) (st : DualState) : List (ℕ × ℕ) :=
  ((liftStep G st.y st.blossoms)^[st.blossoms.length] (initLiftState G st)).edges

/-- Total weight of a matching represented as an edge list. -/
@[expose] def matchingWeight (G : WeightedGraph) (edges : List (ℕ × ℕ)) : ℕ :=
  (edges.map fun e ↦ (G.wEdge e.1 e.2).getD 0).sum

/-- **Edmonds' Minimum-Weight Perfect Matching Algorithm** (executable, polynomial-time):
returns `some edges` achieving minimum weight `optPMNat` when `G` is valid and admits a perfect
matching, and `none` otherwise. -/
@[expose] def edmondsMWPM (G : WeightedGraph) : Option (List (ℕ × ℕ)) :=
  if G.isValidBool then
    let st := runDualLoop G
    if decide (st.done = 1) then
      some (liftMatching G st)
    else none
  else none

/-! ### List & Endpoint Helper Lemmas for Lifting -/

/-- Flattened list of endpoints of an edge list. -/
private def endpts (L : List (ℕ × ℕ)) : List ℕ :=
  L.flatMap fun e ↦ [e.1, e.2]

private theorem endpts_nil : endpts [] = [] := rfl

private theorem endpts_cons (e : ℕ × ℕ) (L : List (ℕ × ℕ)) :
    endpts (e :: L) = e.1 :: e.2 :: endpts L := rfl

private theorem endpts_append (L₁ L₂ : List (ℕ × ℕ)) :
    endpts (L₁ ++ L₂) = endpts L₁ ++ endpts L₂ := by
  simp [endpts, List.flatMap_append]

private theorem length_endpts (L : List (ℕ × ℕ)) : (endpts L).length = 2 * L.length := by
  induction L with
  | nil => rfl
  | cons e es ih => simp only [endpts_cons, List.length_cons, ih]; omega

private theorem mem_endpts_iff (L : List (ℕ × ℕ)) (v : ℕ) :
    v ∈ endpts L ↔ ∃ e ∈ L, v = e.1 ∨ v = e.2 := by
  simp only [endpts, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]

private theorem nodup_of_toFinset_card_eq_length {α : Type*} [DecidableEq α] {l : List α}
    (h : l.toFinset.card = l.length) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    rw [List.toFinset_cons, List.length_cons] at h
    by_cases ha : a ∈ t
    · have hmem : a ∈ t.toFinset := List.mem_toFinset.mpr ha
      rw [Finset.insert_eq_of_mem hmem] at h
      have hle := t.toFinset_card_le
      omega
    · have hnot : a ∉ t.toFinset := fun hm ↦ ha (List.mem_toFinset.mp hm)
      rw [Finset.card_insert_of_notMem hnot] at h
      exact List.nodup_cons.mpr ⟨ha, ih (by omega)⟩

/-- Every list returned by `H.perfectMatching = some M_edges` consists of pairwise disjoint
adjacent edges of `H` covering `H.vertices` exactly once. -/
private theorem perfectMatching_endpts_spec (H : Graph) {M_edges : List (ℕ × ℕ)}
    (h : H.perfectMatching = some M_edges) :
    (∀ e ∈ M_edges, e.1 ∈ H.vertices ∧ e.2 ∈ H.vertices ∧ e.1 ≠ e.2 ∧
      H.toSimpleGraph.Adj e.1 e.2) ∧
    (endpts M_edges).Nodup ∧
    (∀ v, v ∈ endpts M_edges ↔ v ∈ H.vertices) := by
  obtain ⟨hMeq, hMpm⟩ := H.perfectMatching_spec h
  subst hMeq
  have hmem_e : ∀ e ∈ H.maximumMatching, e.1 ∈ H.vertices ∧ e.2 ∈ H.vertices ∧ e.1 ≠ e.2 ∧
      H.toSimpleGraph.Adj e.1 e.2 := fun e he ↦ by
    obtain ⟨_, hne, h1, h2⟩ := H.of_mem_maximumMatching he
    have hadjM : H.maximumMatchingSubgraph.Adj ⟨e.1, h1⟩ ⟨e.2, h2⟩ :=
      (H.maximumMatchingSubgraph_adj_iff ⟨e.1, h1⟩ ⟨e.2, h2⟩).mpr (Or.inl he)
    exact ⟨h1, h2, hne, H.induced_adj.mp (H.maximumMatchingSubgraph.adj_sub hadjM)⟩
  have hcov : ∀ v, v ∈ endpts H.maximumMatching ↔ v ∈ H.vertices := fun v ↦ by
    constructor
    · intro hv
      obtain ⟨e, he, rfl | rfl⟩ := (mem_endpts_iff ..).mp hv
      · exact (hmem_e e he).1
      · exact (hmem_e e he).2.1
    · intro hv
      obtain ⟨w, hadj, _⟩ := hMpm.1 (hMpm.2 ⟨v, hv⟩)
      rcases (H.maximumMatchingSubgraph_adj_iff ⟨v, hv⟩ w).mp hadj with h1 | h2
      · exact (mem_endpts_iff ..).mpr ⟨(v, w.1), h1, Or.inl rfl⟩
      · exact (mem_endpts_iff ..).mpr ⟨(w.1, v), h2, Or.inr rfl⟩
  have hfin : (endpts H.maximumMatching).toFinset = H.vertices.toFinset := by
    ext v; simp only [List.mem_toFinset, hcov]
  have hnod : (endpts H.maximumMatching).Nodup := by
    apply nodup_of_toFinset_card_eq_length
    rw [hfin, length_endpts, two_mul_length_maximumMatching H]
    have hisSome : H.perfectMatching.isSome = true := by rw [h]; rfl
    exact ((perfectMatching_isSome_iff_maxMatchedOn H).mp hisSome).symm
  exact ⟨hmem_e, hnod, hcov⟩

private theorem headD_mem_of_ne_nil {α : Type*} {l : List α} {d : α} (hne : l ≠ []) :
    l.headD d ∈ l := by
  cases l with
  | nil => exact absurd rfl hne
  | cons a _ => exact List.mem_cons_self ..

private theorem findTightEdgeBetween_spec {G : WeightedGraph} {y : List ℤ}
    {fixedBlossoms remBlossoms : List (List ℕ × ℤ)} {r₁ r₂ : ℕ}
    (hex : ∃ u < G.numVerts, ∃ v < G.numVerts,
      repNode remBlossoms u = r₁ ∧ repNode remBlossoms v = r₂ ∧
      isTightEdge G y fixedBlossoms u v = true) :
    let e := findTightEdgeBetween G y fixedBlossoms remBlossoms r₁ r₂
    e.1 < G.numVerts ∧ e.2 < G.numVerts ∧
      repNode remBlossoms e.1 = r₁ ∧ repNode remBlossoms e.2 = r₂ ∧
      isTightEdge G y fixedBlossoms e.1 e.2 = true := by
  obtain ⟨u₀, hu₀, v₀, hv₀, hr₁, hr₂, ht⟩ := hex
  set cands := (List.range G.numVerts).flatMap fun u ↦
    if decide (repNode remBlossoms u = r₁) then
      (List.range G.numVerts).flatMap fun v ↦
        if decide (repNode remBlossoms v = r₂) && isTightEdge G y fixedBlossoms u v then
          [(u, v)]
        else []
    else []
  have hmem0 : (u₀, v₀) ∈ cands := by
    refine List.mem_flatMap.mpr ⟨u₀, List.mem_range.mpr hu₀, ?_⟩
    simp only [decide_eq_true hr₁, ↓reduceIte]
    refine List.mem_flatMap.mpr ⟨v₀, List.mem_range.mpr hv₀, ?_⟩
    simp only [decide_eq_true hr₂, ht, Bool.and_self, ↓reduceIte, List.mem_singleton]
  have hne : cands ≠ [] := fun h ↦ by rw [h] at hmem0; cases hmem0
  have hhd : cands.headD (0, 0) ∈ cands := headD_mem_of_ne_nil hne
  obtain ⟨u, hu, h1⟩ := List.mem_flatMap.mp hhd
  split_ifs at h1 with hru
  · obtain ⟨v, hv, h2⟩ := List.mem_flatMap.mp h1
    split_ifs at h2 with hcond
    · have heq := List.mem_singleton.mp h2
      obtain ⟨hrv, htt⟩ := Bool.and_eq_true _ _ |>.mp hcond
      change (cands.headD (0, 0)).1 < G.numVerts ∧ (cands.headD (0, 0)).2 < G.numVerts ∧
        repNode remBlossoms (cands.headD (0, 0)).1 = r₁ ∧
        repNode remBlossoms (cands.headD (0, 0)).2 = r₂ ∧
        isTightEdge G y fixedBlossoms (cands.headD (0, 0)).1 (cands.headD (0, 0)).2 = true
      rw [heq]
      exact ⟨List.mem_range.mp hu, List.mem_range.mp hv,
        decide_eq_true_eq.mp hru, decide_eq_true_eq.mp hrv, htt⟩
    · cases h2
  · cases h1

private theorem findTightEdgeInBlossom_spec {G : WeightedGraph} {y : List ℤ}
    {fixedBlossoms : List (List ℕ × ℤ)} {B : List ℕ} {c₁ c₂ : ℕ}
    (hex : ∃ u ∈ B, ∃ v ∈ B,
      repNode (subBlossoms fixedBlossoms B) u = c₁ ∧
      repNode (subBlossoms fixedBlossoms B) v = c₂ ∧
      isTightEdge G y fixedBlossoms u v = true) :
    let e := findTightEdgeInBlossom G y fixedBlossoms B c₁ c₂
    e.1 ∈ B ∧ e.2 ∈ B ∧
      repNode (subBlossoms fixedBlossoms B) e.1 = c₁ ∧
      repNode (subBlossoms fixedBlossoms B) e.2 = c₂ ∧
      isTightEdge G y fixedBlossoms e.1 e.2 = true := by
  obtain ⟨u₀, hu₀, v₀, hv₀, hc₁, hc₂, ht⟩ := hex
  set subs := subBlossoms fixedBlossoms B
  set cands := B.flatMap fun u ↦
    if decide (repNode subs u = c₁) then
      B.flatMap fun v ↦
        if decide (repNode subs v = c₂) && isTightEdge G y fixedBlossoms u v then
          [(u, v)]
        else []
    else []
  have hmem0 : (u₀, v₀) ∈ cands := by
    refine List.mem_flatMap.mpr ⟨u₀, hu₀, ?_⟩
    simp only [decide_eq_true hc₁, ↓reduceIte]
    refine List.mem_flatMap.mpr ⟨v₀, hv₀, ?_⟩
    simp only [decide_eq_true hc₂, ht, Bool.and_self, ↓reduceIte, List.mem_singleton]
  have hne : cands ≠ [] := fun h ↦ by rw [h] at hmem0; cases hmem0
  have hhd : cands.headD (0, 0) ∈ cands := headD_mem_of_ne_nil hne
  obtain ⟨u, hu, h1⟩ := List.mem_flatMap.mp hhd
  split_ifs at h1 with hru
  · obtain ⟨v, hv, h2⟩ := List.mem_flatMap.mp h1
    split_ifs at h2 with hcond
    · have heq := List.mem_singleton.mp h2
      obtain ⟨hrv, htt⟩ := Bool.and_eq_true _ _ |>.mp hcond
      change (cands.headD (0, 0)).1 ∈ B ∧ (cands.headD (0, 0)).2 ∈ B ∧
        repNode subs (cands.headD (0, 0)).1 = c₁ ∧
        repNode subs (cands.headD (0, 0)).2 = c₂ ∧
        isTightEdge G y fixedBlossoms (cands.headD (0, 0)).1 (cands.headD (0, 0)).2 = true
      rw [heq]
      exact ⟨hu, hv, decide_eq_true_eq.mp hru, decide_eq_true_eq.mp hrv, htt⟩
    · cases h2
  · cases h1

/-- Every nonempty valid blossom family has at least one outermost blossom. -/
private theorem outermostBlossoms_ne_nil {N : ℕ} {bl : List (List ℕ × ℤ)}
    (hV : BlossomFamilyValid N bl) (hne : bl ≠ []) : outermostBlossoms bl ≠ [] := by
  cases bl with
  | nil => exact absurd rfl hne
  | cons b₀ bs =>
    have hex : ∃ b ∈ b₀ :: bs, ∀ b' ∈ b₀ :: bs, b'.1.length ≤ b.1.length := by
      have hne' : (b₀ :: bs).toFinset.Nonempty :=
        ⟨b₀, List.mem_toFinset.mpr (List.mem_cons_self ..)⟩
      obtain ⟨b, hb, hmax⟩ := Finset.exists_max_image _ (fun x : List ℕ × ℤ ↦ x.1.length) hne'
      exact ⟨b, List.mem_toFinset.mp hb, fun b' hb' ↦ hmax b' (List.mem_toFinset.mpr hb')⟩
    obtain ⟨b, hb, hmax⟩ := hex
    have hbout : b ∈ outermostBlossoms (b₀ :: bs) := by
      refine List.mem_filter.mpr ⟨hb, ?_⟩
      rw [Bool.not_eq_true', List.any_eq_false]
      intro b' hb' hprop
      have hlt : b.1.length < b'.1.length :=
        decide_eq_true_eq.mp (Bool.and_eq_true _ _ |>.mp hprop).2
      have hle := hmax b' hb'
      omega
    intro hnil; rw [hnil] at hbout; cases hbout

/-! ### Blossom Lifting Invariant & Preservation -/

/-- Number of edges in `edges` crossing the boundary of vertex set `B`. -/
private def crossCount (edges : List (ℕ × ℕ)) (B : List ℕ) : ℕ :=
  (edges.filter fun e ↦
    (B.contains e.1 && !B.contains e.2) || (!B.contains e.1 && B.contains e.2)).length

/-- Lifting loop invariant maintained by `liftStep`. -/
private def LiftInv (G : WeightedGraph) (st : DualState) (ls : LiftState) : Prop :=
  (∀ bz ∈ ls.remBlossoms, bz ∈ st.blossoms) ∧
  (ls.remBlossoms.map Prod.fst).Nodup ∧
  (∀ bz ∈ ls.remBlossoms, ∀ b' ∈ st.blossoms,
    b'.1.toFinset ⊂ bz.1.toFinset → b' ∈ ls.remBlossoms) ∧
  (∀ e ∈ ls.edges, e.1 < G.numVerts ∧ e.2 < G.numVerts ∧ e.1 ≠ e.2 ∧
    isTightEdge G st.y st.blossoms e.1 e.2 = true ∧
    repNode ls.remBlossoms e.1 ≠ repNode ls.remBlossoms e.2) ∧
  (endpts ls.edges).Nodup ∧
  (∀ r ∈ vTilde G.numVerts ls.remBlossoms,
    ((endpts ls.edges).filter fun u ↦ decide (repNode ls.remBlossoms u = r)).length = 1) ∧
  (∀ bz ∈ st.blossoms, bz ∉ ls.remBlossoms → crossCount ls.edges bz.1 = 1)

private theorem blossomFamilyValid_of_sub {N : ℕ} {bl₁ bl₂ : List (List ℕ × ℤ)}
    (hV : BlossomFamilyValid N bl₂) (hsub : ∀ b ∈ bl₁, b ∈ bl₂)
    (hnod : (bl₁.map Prod.fst).Nodup) : BlossomFamilyValid N bl₁ :=
  ⟨fun b hb ↦ hV.1 b (hsub b hb), hnod,
   fun b₁ h₁ b₂ h₂ ↦ hV.2.2 b₁ (hsub b₁ h₁) b₂ (hsub b₂ h₂)⟩

/-- Helper: mapping a `Nodup` list via a function `g` satisfying `f (g x) = x` produces a `Nodup`
list where each `r` in the domain hits `f · = r` exactly once. -/
private theorem endpts_map_spec {M_edges : List (ℕ × ℕ)} {lift : ℕ × ℕ → ℕ × ℕ} {f : ℕ → ℕ}
    (hM_nod : (endpts M_edges).Nodup)
    (hlift : ∀ e ∈ M_edges, f (lift e).1 = e.1 ∧ f (lift e).2 = e.2) :
    (endpts (M_edges.map lift)).map f = endpts M_edges ∧
    (endpts (M_edges.map lift)).Nodup := by
  have hmap : (endpts (M_edges.map lift)).map f = endpts M_edges := by
    induction M_edges with
    | nil => rfl
    | cons e es ih =>
      simp only [List.map_cons, endpts_cons, List.map_cons]
      have he := hlift e (List.mem_cons_self ..)
      rw [he.1, he.2, ih (by
        simp only [endpts_cons, List.nodup_cons] at hM_nod; exact hM_nod.2.2)
        (fun e' he' ↦ hlift e' (List.mem_cons_of_mem _ he'))]
  exact ⟨hmap, List.Nodup.of_map f (hmap ▸ hM_nod)⟩

private theorem sorted_eq_of_toFinset_eq {l₁ l₂ : List ℕ}
    (h₁ : l₁.Pairwise (· < ·)) (h₂ : l₂.Pairwise (· < ·))
    (heq : l₁.toFinset = l₂.toFinset) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons b bs =>
      have : b ∈ ([] : List ℕ).toFinset := heq ▸ List.mem_toFinset.mpr (List.mem_cons_self ..)
      simp at this
  | cons a as ih =>
    cases l₂ with
    | nil =>
      have : a ∈ ([] : List ℕ).toFinset := heq.symm ▸ List.mem_toFinset.mpr (List.mem_cons_self ..)
      simp at this
    | cons b bs =>
      rw [List.pairwise_cons] at h₁ h₂
      have ha_in : a ∈ b :: bs :=
        List.mem_toFinset.mp (heq ▸ List.mem_toFinset.mpr (List.mem_cons_self ..))
      have hb_in : b ∈ a :: as :=
        List.mem_toFinset.mp (heq.symm ▸ List.mem_toFinset.mpr (List.mem_cons_self ..))
      have hab : a = b := by
        rcases List.mem_cons.mp ha_in with rfl | ha'
        · rfl
        · rcases List.mem_cons.mp hb_in with rfl | hb'
          · rfl
          · have h1 := h₁.1 b hb'; have h2 := h₂.1 a ha'; omega
      subst hab
      congr 1
      apply ih h₁.2 h₂.2
      ext x
      have hx : x ∈ (a :: as).toFinset ↔ x ∈ (a :: bs).toFinset := by rw [heq]
      simp only [List.mem_toFinset, List.mem_cons] at hx ⊢
      constructor
      · intro hxa
        have hne : x ≠ a := ne_of_gt (h₁.1 x hxa)
        exact (hx.mp (Or.inr hxa)).resolve_left hne
      · intro hxb
        have hne : x ≠ a := ne_of_gt (h₂.1 x hxb)
        exact (hx.mpr (Or.inr hxb)).resolve_left hne

private theorem filter_length_of_map_nodup {L : List ℕ} {f : ℕ → ℕ} {r : ℕ}
    (hmap_nod : (L.map f).Nodup) :
    (L.filter fun u ↦ decide (f u = r)).length = if r ∈ L.map f then 1 else 0 := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [List.map_cons, List.nodup_cons] at hmap_nod
    simp only [List.filter_cons, List.map_cons, List.mem_cons]
    by_cases hfa : f a = r
    · have hnot : r ∉ t.map f := hfa ▸ hmap_nod.1
      subst hfa
      simp only [decide_true, ↓reduceIte, List.length_cons, ih hmap_nod.2, hnot, true_or]
    · simp only [decide_eq_false hfa, Bool.false_eq_true, ↓reduceIte, ih hmap_nod.2,
        Ne.symm hfa, false_or]

/-- `initLiftState G st` satisfies `LiftInv G st` whenever `DualInv G st` and `st.done = 1`. -/
private theorem liftInv_initLiftState {G : WeightedGraph} (hG : G.IsValid) {st : DualState}
    (hInv : DualInv G st) (hdone1 : st.done = 1) :
    LiftInv G st (initLiftState G st) := by
  obtain ⟨hV, _, _, _, hD1, _, _⟩ := hInv
  set H := contractedTightGraph G st.y st.blossoms
  have hDnil : computeD H = [] := hD1 hdone1
  have hmax : H.toSimpleGraph.maxMatchedOn H.vertices.toFinset = H.vertices.toFinset.card := by
    apply le_antisymm (H.toSimpleGraph.maxMatchedOn_le_card _)
    by_contra hlt
    have hlt' : H.toSimpleGraph.maxMatchedOn H.vertices.toFinset < H.vertices.toFinset.card := by
      omega
    obtain ⟨m, hm, hmmax⟩ := H.toSimpleGraph.exists_isMatchOn_maxMatchedOn H.vertices.toFinset
    have hunm := matchedOn_add_unmatchedOn H.vertices.toFinset m
    rw [hmmax] at hunm
    have hpos : 0 < unmatchedOn H.vertices.toFinset m := by omega
    obtain ⟨r, hr⟩ := Finset.card_pos.mp hpos
    obtain ⟨hrS, hmr⟩ := Finset.mem_filter.mp hr
    have hrD : r ∈ computeD H :=
      (mem_computeD_iff H r).mpr (mem_gallaiEdmondsD.mpr ⟨hrS, m, hm, hmmax, hmr⟩)
    rw [hDnil] at hrD; cases hrD
  have hisSome : H.perfectMatching.isSome = true :=
    (perfectMatching_isSome_iff_maxMatchedOn H).mpr hmax
  obtain ⟨M_edges, hM⟩ := Option.isSome_iff_exists.mp hisSome
  obtain ⟨hMe, hMnod, hMcov⟩ := perfectMatching_endpts_spec H hM
  set lift := fun e : ℕ × ℕ ↦ findTightEdgeBetween G st.y st.blossoms st.blossoms e.1 e.2
  have hlift_spec : ∀ e ∈ M_edges,
      (lift e).1 < G.numVerts ∧ (lift e).2 < G.numVerts ∧
      repNode st.blossoms (lift e).1 = e.1 ∧ repNode st.blossoms (lift e).2 = e.2 ∧
      isTightEdge G st.y st.blossoms (lift e).1 (lift e).2 = true := fun e he ↦ by
    have hadj := (hMe e he).2.2.2
    obtain ⟨_, u, hu, v, hv, hru, hrv, ht⟩ := (adj_contractedTightGraph_iff hG ..).mp hadj
    exact findTightEdgeBetween_spec ⟨u, hu, v, hv, hru, hrv, ht⟩
  have hinit_eq : initLiftState G st = LiftState.mk st.blossoms (M_edges.map lift) := by
    unfold initLiftState; dsimp only; rw [hM]; rfl
  rw [hinit_eq]
  obtain ⟨hmap_rep, hnod_e⟩ := endpts_map_spec hMnod
    (fun e he ↦ ⟨(hlift_spec e he).2.2.1, (hlift_spec e he).2.2.2.1⟩)
  refine ⟨fun _ h ↦ h, hV.2.1, fun _ _ _ h _ ↦ h, ?_, hnod_e, ?_, fun _ h1 h2 ↦ absurd h1 h2⟩
  · intro e' he'
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp he'
    obtain ⟨h1, h2, hr1, hr2, ht⟩ := hlift_spec e he
    have hrepne : repNode st.blossoms (lift e).1 ≠ repNode st.blossoms (lift e).2 := by
      rw [hr1, hr2]; exact (hMe e he).2.2.1
    exact ⟨h1, h2, fun h ↦ hrepne (congrArg _ h), ht, hrepne⟩
  · intro r hr
    have hrH : r ∈ H.vertices := hr
    have hrM : r ∈ (endpts (M_edges.map lift)).map (repNode st.blossoms) := by
      rw [hmap_rep]; exact (hMcov r).mpr hrH
    rw [filter_length_of_map_nodup (hmap_rep.symm ▸ hMnod)]
    simp only [hrM, ↓reduceIte]

/-- `liftStep` preserves `LiftInv G st` and strictly decreases `remBlossoms.length` whenever
`ls.remBlossoms ≠ []`. -/
private theorem liftStep_preserves {G : WeightedGraph} (hG : G.IsValid) {st : DualState}
    (hInv : DualInv G st) {ls : LiftState} (hL : LiftInv G st ls) :
    LiftInv G st (liftStep G st.y st.blossoms ls) ∧
      (ls.remBlossoms ≠ [] → (liftStep G st.y st.blossoms ls).remBlossoms.length <
        ls.remBlossoms.length) := by
  obtain ⟨hV, _, hFC, _, _, _, _⟩ := hInv
  obtain ⟨hsub_st, hnod_rem, hdown, hedges, hnod_ep, hcov, hcross⟩ := hL
  have hV_rem : BlossomFamilyValid G.numVerts ls.remBlossoms :=
    blossomFamilyValid_of_sub hV hsub_st hnod_rem
  unfold liftStep; dsimp only
  cases hhd : (outermostBlossoms ls.remBlossoms).head? with
  | none =>
    refine ⟨⟨hsub_st, hnod_rem, hdown, hedges, hnod_ep, hcov, hcross⟩, fun hne ↦ ?_⟩
    have hout_ne := outermostBlossoms_ne_nil hV_rem hne
    cases hEq : outermostBlossoms ls.remBlossoms with
    | nil => exact absurd hEq hout_ne
    | cons _ _ => rw [hEq] at hhd; cases hhd
  | some bz =>
    have hbz_out : bz ∈ outermostBlossoms ls.remBlossoms := List.mem_of_head? hhd
    have hbz_rem : bz ∈ ls.remBlossoms := (List.mem_filter.mp hbz_out).1
    have hbz_st : bz ∈ st.blossoms := hsub_st bz hbz_rem
    set B := bz.1
    set rem' := ls.remBlossoms.filter fun b ↦ decide (b.1 ≠ B)
    have hrem'_sub_rem : ∀ b ∈ rem', b ∈ ls.remBlossoms := fun b hb ↦ (List.mem_filter.mp hb).1
    have hrem'_sub_st : ∀ b ∈ rem', b ∈ st.blossoms := fun b hb ↦ hsub_st b (hrem'_sub_rem b hb)
    have hnod_rem' : (rem'.map Prod.fst).Nodup := by
      have : rem'.map Prod.fst = (ls.remBlossoms.map Prod.fst).filter fun X ↦ decide (X ≠ B) := by
        simp [rem', List.filter_map]; rfl
      rw [this]; exact hnod_rem.filter _
    have hV_rem' : BlossomFamilyValid G.numVerts rem' :=
      blossomFamilyValid_of_sub hV hrem'_sub_st hnod_rem'
    have hdown' : ∀ b ∈ rem', ∀ b' ∈ st.blossoms, b'.1.toFinset ⊂ b.1.toFinset → b' ∈ rem' := by
      intro b hb b' hb' hss
      have hb_rem := hrem'_sub_rem b hb
      have hb'_rem := hdown b hb_rem b' hb' hss
      refine List.mem_filter.mpr ⟨hb'_rem, decide_eq_true fun heq ↦ ?_⟩
      have hnot : ∀ x ∈ ls.remBlossoms, isProperSubList B x.1 = false := by
        simpa [Bool.not_eq_true', List.any_eq_false] using (List.mem_filter.mp hbz_out).2
      have hprop : isProperSubList B b.1 = true :=
        (isProperSubList_iff (pairwise_lt_nodup (hV.1 bz hbz_st).1)
          (pairwise_lt_nodup (hV.1 b (hsub_st b hb_rem)).1)).mpr
            (show B.toFinset ⊂ b.1.toFinset from heq ▸ hss)
      rw [hnot b hb_rem] at hprop; cases hprop
    have hlen_lt : rem'.length < ls.remBlossoms.length := by
      have hnod_l : ls.remBlossoms.Nodup := List.Nodup.of_map Prod.fst hnod_rem
      rw [← List.toFinset_card_of_nodup (hnod_l.filter _), ← List.toFinset_card_of_nodup hnod_l]
      exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨fun x hx ↦ List.mem_toFinset.mpr (List.mem_filter.mp (List.mem_toFinset.mp hx)).1,
         fun heq ↦ by
          have hmem : bz ∈ rem'.toFinset := heq ▸ List.mem_toFinset.mpr hbz_rem
          have hne := decide_eq_true_eq.mp (List.mem_filter.mp (List.mem_toFinset.mp hmem)).2
          exact hne rfl⟩)
    -- Relate `repNode rem'` to `repNode ls.remBlossoms` (outside B) and `repNode subs` (inside B)
    set subs := subBlossoms st.blossoms B
    have hV_subs := blossomFamilyValid_subBlossoms hV B
    have hmem_subs_iff : ∀ b, b ∈ subs ↔ b ∈ rem' ∧ b.1.toFinset ⊂ B.toFinset := fun b ↦ by
      constructor
      · intro hb
        obtain ⟨hb_st, hprop⟩ := List.mem_filter.mp hb
        have hss : b.1.toFinset ⊂ B.toFinset := by
          obtain ⟨hsub_l, hlt⟩ := Bool.and_eq_true _ _ |>.mp hprop
          have hsub_f : b.1.toFinset ⊆ B.toFinset := fun x hx ↦ List.mem_toFinset.mpr
            (List.contains_iff_mem.mp (List.all_eq_true.mp hsub_l x (List.mem_toFinset.mp hx)))
          exact Finset.ssubset_iff_subset_ne.mpr ⟨hsub_f, fun heq ↦ by
            have h1 := List.toFinset_card_of_nodup (pairwise_lt_nodup (hV.1 b hb_st).1)
            have h2 := List.toFinset_card_of_nodup (pairwise_lt_nodup (hV.1 bz hbz_st).1)
            change B.toFinset.card = B.length at h2
            have hlt' := decide_eq_true_eq.mp hlt
            rw [heq] at h1; omega⟩
        have hb_rem := hdown bz hbz_rem b hb_st hss
        exact ⟨List.mem_filter.mpr ⟨hb_rem, decide_eq_true fun heq ↦ hss.2 (by rw [heq])⟩, hss⟩
      · rintro ⟨hb_rem', hss⟩
        exact List.mem_filter.mpr ⟨hrem'_sub_st b hb_rem',
          (isProperSubList_iff (pairwise_lt_nodup (hV.1 b (hrem'_sub_st b hb_rem')).1)
            (pairwise_lt_nodup (hV.1 bz hbz_st).1)).mpr hss⟩
    have hrem'_sub_or_disj : ∀ b ∈ rem',
        b.1.toFinset ⊂ B.toFinset ∨ Disjoint b.1.toFinset B.toFinset := by
      intro b hb
      have hb_rem := hrem'_sub_rem b hb
      have hneB : b.1 ≠ B := decide_eq_true_eq.mp (List.mem_filter.mp hb).2
      rcases hV.2.2 b (hsub_st b hb_rem) bz hbz_st with h1 | h2 | h3
      · left; exact Finset.ssubset_iff_subset_ne.mpr ⟨h1, fun heq ↦
          hneB (sorted_eq_of_toFinset_eq (hV.1 b (hsub_st b hb_rem)).1 (hV.1 bz hbz_st).1 heq)⟩
      · exfalso
        have hss : B.toFinset ⊂ b.1.toFinset := Finset.ssubset_iff_subset_ne.mpr ⟨h2, fun heq ↦
          hneB (sorted_eq_of_toFinset_eq (hV.1 b (hsub_st b hb_rem)).1 (hV.1 bz hbz_st).1 heq.symm)⟩
        have hnot : ∀ x ∈ ls.remBlossoms, isProperSubList B x.1 = false := by
          simpa [Bool.not_eq_true', List.any_eq_false] using (List.mem_filter.mp hbz_out).2
        have hprop : isProperSubList B b.1 = true :=
          (isProperSubList_iff (pairwise_lt_nodup (hV.1 bz hbz_st).1)
            (pairwise_lt_nodup (hV.1 b (hsub_st b hb_rem)).1)).mpr hss
        rw [hnot b hb_rem] at hprop; cases hprop
      · exact Or.inr h3
    have hout_rem'_in_B : ∀ b, b ∈ outermostBlossoms rem' ∧ b.1.toFinset ⊂ B.toFinset ↔
        b ∈ outermostBlossoms subs := fun b ↦ by
      simp only [mem_outermostBlossoms_iff]
      constructor
      · rintro ⟨⟨hb_rem', hmax⟩, hss⟩
        refine ⟨(hmem_subs_iff b).mpr ⟨hb_rem', hss⟩, fun c hc ↦
          hmax c ((hmem_subs_iff c).mp hc).1⟩
      · rintro ⟨hb_subs, hmax⟩
        obtain ⟨hb_rem', hss⟩ := (hmem_subs_iff b).mp hb_subs
        refine ⟨⟨hb_rem', fun c hc ↦ Bool.eq_false_iff.mpr fun hprop ↦ ?_⟩, hss⟩
        rcases hrem'_sub_or_disj c hc with hcss | hcdisj
        · rw [hmax c ((hmem_subs_iff c).mpr ⟨hc, hcss⟩)] at hprop; cases hprop
        · have hbne := (hV.1 b (hrem'_sub_st b hb_rem')).2.2.2.1
          obtain ⟨x, hx⟩ : ∃ x, x ∈ b.1 := by
            cases hEq : b.1 with
            | nil => rw [hEq] at hbne; simp at hbne
            | cons a _ => exact ⟨a, List.mem_cons_self ..⟩
          have hxc : x ∈ c.1 := List.contains_iff_mem.mp
            (List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp hprop).1 x hx)
          exact Finset.disjoint_left.mp hcdisj (List.mem_toFinset.mpr hxc)
            (hss.1 (List.mem_toFinset.mpr hx))
    have hrep_in_B : ∀ u ∈ B, repNode rem' u = repNode subs u := fun u hu ↦ by
      cases ho : outerBlossom subs u with
      | none =>
        have ho' : outerBlossom rem' u = none :=
          (outerBlossom_eq_none_iff hV_rem').mpr fun b hb hub ↦ by
            rcases hrem'_sub_or_disj b hb with hss | hdisj
            · exact (outerBlossom_eq_none_iff hV_subs).mp ho b ((hmem_subs_iff b).mpr ⟨hb, hss⟩) hub
            · exact Finset.disjoint_left.mp hdisj
                (List.mem_toFinset.mpr hub) (List.mem_toFinset.mpr hu)
        exact repNode_eq_of_outerBlossom_eq (ho'.trans ho.symm)
      | some C =>
        obtain ⟨z, hC, huC⟩ := (outerBlossom_eq_some_iff hV_subs).mp ho
        have hC' : (C, z) ∈ outermostBlossoms rem' := ((hout_rem'_in_B (C, z)).mpr hC).1
        rw [repNode_of_mem_outermost hV_rem' hC' huC, repNode_of_mem_outermost hV_subs hC huC]
    have hrep_out_B : ∀ u, u ∉ B → repNode rem' u = repNode ls.remBlossoms u := fun u hu ↦ by
      cases ho : outerBlossom ls.remBlossoms u with
      | none =>
        have ho' : outerBlossom rem' u = none :=
          (outerBlossom_eq_none_iff hV_rem').mpr fun b hb hub ↦
            (outerBlossom_eq_none_iff hV_rem).mp ho b (hrem'_sub_rem b hb) hub
        exact repNode_eq_of_outerBlossom_eq (ho'.trans ho.symm)
      | some C =>
        obtain ⟨z, hC, huC⟩ := (outerBlossom_eq_some_iff hV_rem).mp ho
        have hneB : C ≠ B := fun h ↦ hu (h ▸ huC)
        have hC_rem' : (C, z) ∈ rem' :=
          List.mem_filter.mpr ⟨(List.mem_filter.mp hC).1, decide_eq_true hneB⟩
        have hC_out' : (C, z) ∈ outermostBlossoms rem' := by
          refine List.mem_filter.mpr ⟨hC_rem', ?_⟩
          have hnotC : ∀ x ∈ ls.remBlossoms, isProperSubList C x.1 = false := by
            simpa [Bool.not_eq_true', List.any_eq_false] using (List.mem_filter.mp hC).2
          rw [Bool.not_eq_true', List.any_eq_false]
          intro c hc hprop
          rw [hnotC c (hrem'_sub_rem c hc)] at hprop; cases hprop
        rw [repNode_of_mem_outermost hV_rem' hC_out' huC,
          repNode_of_mem_outermost hV_rem hC huC]
    have hrep_in_B_mem : ∀ u ∈ B, repNode subs u ∈ B := fun u hu ↦ by
      cases ho : outerBlossom subs u with
      | none => rw [repNode_eq_of_outerBlossom_none ho]; exact hu
      | some C =>
        obtain ⟨z, hC, _⟩ := (outerBlossom_eq_some_iff hV_subs).mp ho
        have hC_subs : (C, z) ∈ subs := (List.mem_filter.mp hC).1
        have hss := ((hmem_subs_iff (C, z)).mp hC_subs).2
        have hCne : C ≠ [] := fun h ↦ by
          have := (hV.1 (C, z) (hrem'_sub_st _ ((hmem_subs_iff _).mp hC_subs).1)).2.2.2.1
          rw [h] at this; simp at this
        have hhd_C : C.headD u ∈ C := headD_mem_of_ne_nil hCne
        rw [repNode_eq_of_outerBlossom_some ho]
        exact List.mem_toFinset.mp (hss.1 (List.mem_toFinset.mpr hhd_C))
    -- Unique exit vertex uExit ∈ B ∩ endpts ls.edges
    set rB := B.headD 0
    have hrB_mem : rB ∈ B := headD_mem_of_ne_nil fun h ↦ by
      have h3 : 3 ≤ B.length := (hV.1 bz hbz_st).2.2.2.1
      rw [h] at h3; simp at h3
    have hrB_vT : rB ∈ vTilde G.numVerts ls.remBlossoms := by
      refine List.mem_filter.mpr ⟨List.mem_range.mpr ((hV.1 bz hbz_st).2.1 rB hrB_mem),
        decide_eq_true ?_⟩
      exact repNode_of_mem_outermost hV_rem hbz_out hrB_mem
    have hfib_B : ∀ u < G.numVerts, repNode ls.remBlossoms u = rB ↔ u ∈ B := fun u hu ↦ by
      have h1 := fiberNodes_eq_blossom hV_rem hbz_out
      have h2 : u ∈ fiberNodes G.numVerts ls.remBlossoms rB ↔ u ∈ B := by rw [h1]
      simpa only [mem_fiberNodes_iff, hu, true_and] using h2
    have hfilt_len1 := hcov rB hrB_vT
    have hfilt_eq_B : ((endpts ls.edges).filter fun u ↦ decide (repNode ls.remBlossoms u = rB)) =
        (endpts ls.edges).filter fun u ↦ B.contains u := by
      refine List.filter_congr fun u hu ↦ ?_
      obtain ⟨e, he, rfl | rfl⟩ := (mem_endpts_iff ..).mp hu
      · exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq, List.contains_iff_mem,
          hfib_B e.1 (hedges e he).1])
      · exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq, List.contains_iff_mem,
          hfib_B e.2 (hedges e he).2.1])
    rw [hfilt_eq_B] at hfilt_len1
    obtain ⟨u₀, hu₀_eq⟩ := List.length_eq_one_iff.mp hfilt_len1
    have hu₀_mem : u₀ ∈ (endpts ls.edges).filter fun u ↦ B.contains u := by
      rw [hu₀_eq]; exact List.mem_singleton_self _
    have hu₀_ep : u₀ ∈ endpts ls.edges := (List.mem_filter.mp hu₀_mem).1
    have hu₀_B : u₀ ∈ B := List.contains_iff_mem.mp (List.mem_filter.mp hu₀_mem).2
    have hu₀_uniq : ∀ u ∈ endpts ls.edges, u ∈ B → u = u₀ := fun u hue huB ↦ by
      have hm : u ∈ (endpts ls.edges).filter fun u ↦ B.contains u :=
        List.mem_filter.mpr ⟨hue, List.contains_iff_mem.mpr huB⟩
      rw [hu₀_eq] at hm; exact List.mem_singleton.mp hm
    have hany_iff : ∀ u, (ls.edges.any fun e ↦ decide (e.1 = u ∨ e.2 = u)) = true ↔
        u ∈ endpts ls.edges := fun u ↦ by
      simp only [List.any_eq_true, decide_eq_true_eq, mem_endpts_iff]
      exact ⟨fun ⟨e, he, h⟩ ↦ ⟨e, he, h.imp Eq.symm Eq.symm⟩,
        fun ⟨e, he, h⟩ ↦ ⟨e, he, h.imp Eq.symm Eq.symm⟩⟩
    set uExit := (B.find? fun u ↦ ls.edges.any fun e ↦ decide (e.1 = u ∨ e.2 = u)).getD 0
    have huExit_eq : uExit = u₀ := by
      cases hf : B.find? fun u ↦ ls.edges.any fun e ↦ decide (e.1 = u ∨ e.2 = u) with
      | none =>
        have hfalse := List.find?_eq_none.mp hf u₀ hu₀_B
        exact absurd ((hany_iff u₀).mpr hu₀_ep) hfalse
      | some u' =>
        have hu'B := List.mem_of_find?_eq_some hf
        have hfs := List.find?_some hf
        have hu'ep := (hany_iff u').mp hfs
        have h1 : uExit = u' := by dsimp only [uExit]; rw [hf]; rfl
        rw [h1]; exact hu₀_uniq u' hu'ep hu'B
    -- HBm admits a perfect matching by BlossomFactorCritical
    set cExit := repNode subs uExit
    set HB := blossomChildrenGraph G st.y st.blossoms B
    set HBm : Graph := Graph.mk (HB.vertices.filter fun c ↦ decide (c ≠ cExit)) HB.edges
    have hcExit_mem : cExit ∈ HB.vertices := by
      have huExit_B : uExit ∈ B := huExit_eq ▸ hu₀_B
      have hcB : cExit ∈ B := hrep_in_B_mem uExit huExit_B
      refine List.mem_filter.mpr ⟨List.mem_range.mpr ((hV.1 bz hbz_st).2.1 cExit hcB),
        Bool.and_eq_true _ _ |>.mpr ⟨List.contains_iff_mem.mpr hcB,
          decide_eq_true (repNode_idem hV_subs uExit)⟩⟩
    have hHBm_verts : HBm.vertices.toFinset = HB.vertices.toFinset.erase cExit := by
      ext c
      simp only [HBm, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, Finset.mem_erase,
        and_comm]
    have hHBm_max : HBm.toSimpleGraph.maxMatchedOn HBm.vertices.toFinset =
        HBm.vertices.toFinset.card := by
      rw [hHBm_verts]
      exact hFC bz hbz_st cExit (List.mem_toFinset.mpr hcExit_mem)
    obtain ⟨childMatch, hcm⟩ :=
      Option.isSome_iff_exists.mp ((perfectMatching_isSome_iff_maxMatchedOn HBm).mpr hHBm_max)
    obtain ⟨hcm_e, hcm_nod, hcm_cov⟩ := perfectMatching_endpts_spec HBm hcm
    set liftIn := fun e : ℕ × ℕ ↦ findTightEdgeInBlossom G st.y st.blossoms B e.1 e.2
    have hliftIn_spec : ∀ e ∈ childMatch,
        (liftIn e).1 ∈ B ∧ (liftIn e).2 ∈ B ∧
        repNode subs (liftIn e).1 = e.1 ∧ repNode subs (liftIn e).2 = e.2 ∧
        isTightEdge G st.y st.blossoms (liftIn e).1 (liftIn e).2 = true := fun e he ↦ by
      have hadj : HB.toSimpleGraph.Adj e.1 e.2 := (hcm_e e he).2.2.2
      obtain ⟨_, u, hu, v, hv, hru, hrv, ht⟩ := (adj_blossomChildrenGraph_iff hG ..).mp hadj
      exact findTightEdgeInBlossom_spec ⟨u, hu, v, hv, hru, hrv, ht⟩
    set newEdges := childMatch.map liftIn
    have hnew_eq : (HBm.perfectMatching.getD []).map liftIn = newEdges := by
      rw [hcm]; rfl
    obtain ⟨hnew_map, hnew_nod⟩ := endpts_map_spec hcm_nod
      (fun e he ↦ ⟨(hliftIn_spec e he).2.2.1, (hliftIn_spec e he).2.2.2.1⟩)
    have hnew_in_B : ∀ u ∈ endpts newEdges, u ∈ B := fun u hu ↦ by
      obtain ⟨e', he', rfl | rfl⟩ := (mem_endpts_iff ..).mp hu
      · obtain ⟨e, he, rfl⟩ := List.mem_map.mp he'; exact (hliftIn_spec e he).1
      · obtain ⟨e, he, rfl⟩ := List.mem_map.mp he'; exact (hliftIn_spec e he).2.1
    have hnew_ne_cExit : ∀ u ∈ endpts newEdges, repNode subs u ≠ cExit := fun u hu ↦ by
      have hmem : repNode subs u ∈ endpts childMatch := hnew_map ▸ List.mem_map_of_mem hu
      have hmemV := (hcm_cov _).mp hmem
      exact decide_eq_true_eq.mp (List.mem_filter.mp hmemV).2
    have hdisj_ep : ∀ u ∈ endpts ls.edges, u ∉ endpts newEdges := fun u hu1 hu2 ↦ by
      have huB := hnew_in_B u hu2
      have hueq : u = uExit := (hu₀_uniq u hu1 huB).trans huExit_eq.symm
      exact hnew_ne_cExit u hu2 (by rw [hueq])
    have hnod_ep' : (endpts (ls.edges ++ newEdges)).Nodup := by
      rw [endpts_append, List.nodup_append]
      exact ⟨hnod_ep, hnew_nod, fun a ha b hb hab ↦ hdisj_ep a ha (hab ▸ hb)⟩
    -- All edges in ls.edges ++ newEdges are valid tight edges with distinct repNode rem'
    have hedges' : ∀ e ∈ ls.edges ++ newEdges,
        e.1 < G.numVerts ∧ e.2 < G.numVerts ∧ e.1 ≠ e.2 ∧
        isTightEdge G st.y st.blossoms e.1 e.2 = true ∧
        repNode rem' e.1 ≠ repNode rem' e.2 := by
      intro e he
      rcases List.mem_append.mp he with he1 | he2
      · obtain ⟨h1, h2, hne, ht, hrepne⟩ := hedges e he1
        refine ⟨h1, h2, hne, ht, fun hreq ↦ hrepne ?_⟩
        by_cases h1B : e.1 ∈ B
        · by_cases h2B : e.2 ∈ B
          · exfalso
            have := repNode_of_mem_outermost hV_rem hbz_out h1B
            have := repNode_of_mem_outermost hV_rem hbz_out h2B
            omega
          · have hr1 := hrep_in_B_mem e.1 h1B
            rw [hrep_in_B e.1 h1B, hrep_out_B e.2 h2B] at hreq
            have h2inB : repNode ls.remBlossoms e.2 ∈ B := hreq ▸ hr1
            have : repNode ls.remBlossoms e.2 = rB := by
              rw [← repNode_idem hV_rem e.2]
              exact repNode_of_mem_outermost hV_rem hbz_out h2inB
            exact absurd ((hfib_B e.2 h2).mp this) h2B
        · by_cases h2B : e.2 ∈ B
          · have hr2 := hrep_in_B_mem e.2 h2B
            rw [hrep_out_B e.1 h1B, hrep_in_B e.2 h2B] at hreq
            have h1inB : repNode ls.remBlossoms e.1 ∈ B := hreq.symm ▸ hr2
            have : repNode ls.remBlossoms e.1 = rB := by
              rw [← repNode_idem hV_rem e.1]
              exact repNode_of_mem_outermost hV_rem hbz_out h1inB
            exact absurd ((hfib_B e.1 h1).mp this) h1B
          · rw [hrep_out_B e.1 h1B, hrep_out_B e.2 h2B] at hreq; exact hreq
      · obtain ⟨ec, hec, rfl⟩ := List.mem_map.mp he2
        obtain ⟨h1B, h2B, hc1, hc2, ht⟩ := hliftIn_spec ec hec
        have hrepne : repNode rem' (liftIn ec).1 ≠ repNode rem' (liftIn ec).2 := by
          rw [hrep_in_B _ h1B, hrep_in_B _ h2B, hc1, hc2]; exact (hcm_e ec hec).2.2.1
        exact ⟨(hV.1 bz hbz_st).2.1 _ h1B, (hV.1 bz hbz_st).2.1 _ h2B,
          fun h ↦ hrepne (congrArg _ h), ht, hrepne⟩
    -- Coverage of vTilde G.numVerts rem'
    have hcov' : ∀ r ∈ vTilde G.numVerts rem',
        ((endpts (ls.edges ++ newEdges)).filter
          fun u ↦ decide (repNode rem' u = r)).length = 1 := by
      intro r hr
      rw [endpts_append, List.filter_append, List.length_append]
      by_cases hrB : r ∈ B
      · -- r is a child pseudonode inside B
        have hr_HB : r ∈ HB.vertices := by
          obtain ⟨hrN, hrr⟩ := List.mem_filter.mp hr
          refine List.mem_filter.mpr ⟨hrN, Bool.and_eq_true _ _ |>.mpr
            ⟨List.contains_iff_mem.mpr hrB, decide_eq_true ?_⟩⟩
          rw [← hrep_in_B r hrB]; exact decide_eq_true_eq.mp hrr
        have h1_old : ((endpts ls.edges).filter fun u ↦ decide (repNode rem' u = r)) =
            if cExit = r then [uExit] else [] := by
          have hsub : ∀ u ∈ endpts ls.edges, repNode rem' u = r ↔ u = uExit ∧ cExit = r := by
            intro u hu
            constructor
            · intro hru
              by_cases huB : u ∈ B
              · have hueq : u = uExit := (hu₀_uniq u hu huB).trans huExit_eq.symm
                exact ⟨hueq, by dsimp only [cExit]; rw [← hueq, ← hrep_in_B u huB, hru]⟩
              · exfalso
                rw [hrep_out_B u huB] at hru
                have huN : u < G.numVerts := by
                  obtain ⟨e, he, rfl | rfl⟩ := (mem_endpts_iff ..).mp hu
                  · exact (hedges e he).1
                  · exact (hedges e he).2.1
                have h2 : repNode ls.remBlossoms u = rB := by
                  rw [← repNode_idem hV_rem u, hru]
                  exact repNode_of_mem_outermost hV_rem hbz_out hrB
                exact huB ((hfib_B u huN).mp h2)
            · rintro ⟨rfl, rfl⟩; exact hrep_in_B uExit (huExit_eq ▸ hu₀_B)
          split_ifs with hcr
          · have hfeq : ((endpts ls.edges).filter fun u ↦ decide (repNode rem' u = r)) =
                ((endpts ls.edges).filter fun u ↦ B.contains u) :=
              List.filter_congr fun u hu ↦ Bool.eq_iff_iff.mpr (by
                simp only [decide_eq_true_eq, List.contains_iff_mem, hsub u hu, hcr, and_true]
                exact ⟨fun h ↦ h ▸ (huExit_eq ▸ hu₀_B),
                  fun huB ↦ (hu₀_uniq u hu huB).trans huExit_eq.symm⟩)
            rw [hfeq, hu₀_eq, huExit_eq]
          · rw [List.filter_eq_nil_iff]
            intro u hu hdec
            exact hcr ((hsub u hu).mp (decide_eq_true_eq.mp hdec)).2
        have h2_new : ((endpts newEdges).filter fun u ↦ decide (repNode rem' u = r)).length =
            if r = cExit then 0 else 1 := by
          have hfeq : ((endpts newEdges).filter fun u ↦ decide (repNode rem' u = r)) =
              ((endpts newEdges).filter fun u ↦ decide (repNode subs u = r)) :=
            List.filter_congr fun u hu ↦ by rw [hrep_in_B u (hnew_in_B u hu)]
          rw [hfeq, filter_length_of_map_nodup (hnew_map.symm ▸ hcm_nod)]
          rw [hnew_map]
          by_cases hrc : r = cExit
          · have hnot : r ∉ endpts childMatch := fun hm ↦
              (decide_eq_true_eq.mp (List.mem_filter.mp ((hcm_cov r).mp hm)).2) hrc
            subst hrc; simp only [hnot, ↓reduceIte]
          · have hmem : r ∈ endpts childMatch :=
              (hcm_cov r).mpr (List.mem_filter.mpr ⟨hr_HB, decide_eq_true hrc⟩)
            simp only [hmem, hrc, ↓reduceIte]
        rw [h1_old, h2_new]
        by_cases hrc : r = cExit <;> simp [hrc, Ne.symm]
      · -- r ∉ B: comes exclusively from ls.edges, 0 from newEdges
        have h2_nil : ((endpts newEdges).filter fun u ↦ decide (repNode rem' u = r)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro u hu hdec
          have huB := hnew_in_B u hu
          have hru := decide_eq_true_eq.mp hdec
          rw [hrep_in_B u huB] at hru
          exact hrB (hru ▸ hrep_in_B_mem u huB)
        have hr_vT_old : r ∈ vTilde G.numVerts ls.remBlossoms := by
          obtain ⟨hrN, hrr⟩ := List.mem_filter.mp hr
          refine List.mem_filter.mpr ⟨hrN, decide_eq_true ?_⟩
          rw [← hrep_out_B r hrB]; exact decide_eq_true_eq.mp hrr
        have h1_eq : ((endpts ls.edges).filter fun u ↦ decide (repNode rem' u = r)) =
            ((endpts ls.edges).filter fun u ↦ decide (repNode ls.remBlossoms u = r)) := by
          refine List.filter_congr fun u hu ↦ Bool.eq_iff_iff.mpr ?_
          simp only [decide_eq_true_eq]
          by_cases huB : u ∈ B
          · constructor
            · intro h; rw [hrep_in_B u huB] at h; exact absurd (h ▸ hrep_in_B_mem u huB) hrB
            · intro h
              have := repNode_of_mem_outermost hV_rem hbz_out huB
              exact absurd (h.symm.trans this ▸ hrB_mem) hrB
          · rw [hrep_out_B u huB]
        rw [h1_eq, h2_nil, List.length_nil, add_zero]
        exact hcov r hr_vT_old
    -- Boundary crossCount = 1 for all expanded blossoms
    have hcross' : ∀ b ∈ st.blossoms, b ∉ rem' → crossCount (ls.edges ++ newEdges) b.1 = 1 := by
      intro b hb_st hb_not
      have hnew_zero : ∀ b' ∈ st.blossoms,
          (B.toFinset ⊆ b'.1.toFinset ∨ Disjoint B.toFinset b'.1.toFinset) →
          crossCount (ls.edges ++ newEdges) b'.1 = crossCount ls.edges b'.1 := by
        intro b' _ hrel
        unfold crossCount
        rw [List.filter_append, List.length_append]
        have hnil : (newEdges.filter fun e ↦
            (b'.1.contains e.1 && !b'.1.contains e.2) ||
            (!b'.1.contains e.1 && b'.1.contains e.2)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro e he
          have h1B : e.1 ∈ B := hnew_in_B e.1 ((mem_endpts_iff ..).mpr ⟨e, he, Or.inl rfl⟩)
          have h2B : e.2 ∈ B := hnew_in_B e.2 ((mem_endpts_iff ..).mpr ⟨e, he, Or.inr rfl⟩)
          rcases hrel with hsubB | hdisjB
          · have h1 := List.contains_iff_mem.mpr
              (List.mem_toFinset.mp (hsubB (List.mem_toFinset.mpr h1B)))
            have h2 := List.contains_iff_mem.mpr
              (List.mem_toFinset.mp (hsubB (List.mem_toFinset.mpr h2B)))
            simp only [h1, h2, Bool.not_true, Bool.and_false, Bool.false_and, Bool.or_false,
              Bool.false_eq_true, not_false_eq_true]
          · have h1 : b'.1.contains e.1 = false := Bool.eq_false_iff.mpr fun h ↦
              Finset.disjoint_left.mp hdisjB (List.mem_toFinset.mpr h1B)
                (List.mem_toFinset.mpr (List.contains_iff_mem.mp h))
            have h2 : b'.1.contains e.2 = false := Bool.eq_false_iff.mpr fun h ↦
              Finset.disjoint_left.mp hdisjB (List.mem_toFinset.mpr h2B)
                (List.mem_toFinset.mpr (List.contains_iff_mem.mp h))
            simp only [h1, h2, Bool.not_false, Bool.and_false, Bool.false_and, Bool.or_false,
              Bool.false_eq_true, not_false_eq_true]
        rw [hnil, List.length_nil, add_zero]
      by_cases hb_rem : b ∈ ls.remBlossoms
      · -- b must equal bz (since b ∈ ls.remBlossoms \ rem')
        have hb1 : b.1 = B := by
          by_contra hne
          exact hb_not (List.mem_filter.mpr ⟨hb_rem, decide_eq_true hne⟩)
        rw [hb1, hnew_zero bz hbz_st (Or.inl Finset.Subset.rfl)]
        -- Exactly 1 edge in ls.edges crosses B (the unique edge containing u₀)
        have hcross_eq : ∀ L : List (ℕ × ℕ),
            (∀ e ∈ L, ¬(e.1 ∈ B ∧ e.2 ∈ B)) →
            (L.filter fun e ↦
              (B.contains e.1 && !B.contains e.2) || (!B.contains e.1 && B.contains e.2)).length =
            ((endpts L).filter fun u ↦ B.contains u).length := by
          intro L hno
          induction L with
          | nil => rfl
          | cons e es ih =>
            have he := hno e (List.mem_cons_self ..)
            have ih' := ih fun e' he' ↦ hno e' (List.mem_cons_of_mem _ he')
            rw [List.filter_cons, endpts_cons, List.filter_cons, List.filter_cons]
            by_cases h1 : e.1 ∈ B <;> by_cases h2 : e.2 ∈ B
            · exact absurd ⟨h1, h2⟩ he
            · have hc1 := List.contains_iff_mem.mpr h1
              have hc2 : B.contains e.2 = false :=
                Bool.eq_false_iff.mpr fun h ↦ h2 (List.contains_iff_mem.mp h)
              simp only [hc1, hc2, Bool.not_false, Bool.and_true, Bool.true_or, ↓reduceIte,
                Bool.false_eq_true, List.length_cons, ih']
            · have hc1 : B.contains e.1 = false :=
                Bool.eq_false_iff.mpr fun h ↦ h1 (List.contains_iff_mem.mp h)
              have hc2 := List.contains_iff_mem.mpr h2
              simp only [hc1, hc2, Bool.not_false, Bool.and_true, Bool.false_and, Bool.false_or,
                ↓reduceIte, Bool.false_eq_true, List.length_cons, ih']
            · have hc1 : B.contains e.1 = false :=
                Bool.eq_false_iff.mpr fun h ↦ h1 (List.contains_iff_mem.mp h)
              have hc2 : B.contains e.2 = false :=
                Bool.eq_false_iff.mpr fun h ↦ h2 (List.contains_iff_mem.mp h)
              simp only [hc1, hc2, Bool.false_and, Bool.and_false, Bool.or_false,
                Bool.false_eq_true, ↓reduceIte, ih']
        unfold crossCount
        rw [hcross_eq ls.edges fun e he ⟨h1, h2⟩ ↦ (hedges e he).2.2.2.2
          ((repNode_of_mem_outermost hV_rem hbz_out h1).trans
            (repNode_of_mem_outermost hV_rem hbz_out h2).symm)]
        exact hfilt_len1
      · -- b was already expanded before this step
        have hrel : B.toFinset ⊆ b.1.toFinset ∨ Disjoint B.toFinset b.1.toFinset := by
          rcases hV.2.2 bz hbz_st b hb_st with h1 | h2 | h3
          · exact Or.inl h1
          · exfalso
            have hne : b.1.toFinset ≠ B.toFinset := fun heq ↦ by
              have hbeq : b.1 = B :=
                sorted_eq_of_toFinset_eq (hV.1 b hb_st).1 (hV.1 bz hbz_st).1 heq
              have h1 : ∀ l : List (List ℕ × ℤ), (l.map Prod.fst).Nodup →
                  ∀ x ∈ l, ∀ y ∈ l, x.1 = y.1 → x = y := by
                intro l; induction l with
                | nil => intro _ _ h; cases h
                | cons c cs ihl =>
                  intro hnd x hx y hy hxy
                  rw [List.map_cons, List.nodup_cons] at hnd
                  rcases List.mem_cons.mp hx with rfl | hx' <;>
                    rcases List.mem_cons.mp hy with rfl | hy'
                  · rfl
                  · exact absurd (hxy ▸ List.mem_map.mpr ⟨y, hy', rfl⟩) hnd.1
                  · exact absurd (hxy.symm ▸ List.mem_map.mpr ⟨x, hx', rfl⟩) hnd.1
                  · exact ihl hnd.2 x hx' y hy' hxy
              have heqb := h1 st.blossoms hV.2.1 b hb_st bz hbz_st hbeq
              exact hb_rem (heqb ▸ hbz_rem)
            exact hb_rem (hdown bz hbz_rem b hb_st (Finset.ssubset_iff_subset_ne.mpr ⟨h2, hne⟩))
          · exact Or.inr h3
        rw [hnew_zero b hb_st hrel]
        exact hcross b hb_st hb_rem
    change LiftInv G st (LiftState.mk rem' (ls.edges ++ (HBm.perfectMatching.getD []).map liftIn)) ∧
      (ls.remBlossoms ≠ [] → rem'.length < ls.remBlossoms.length)
    rw [hnew_eq]
    exact ⟨⟨hrem'_sub_st, hnod_rem', hdown', hedges', hnod_ep', hcov', hcross'⟩, fun _ ↦ hlen_lt⟩

/-- After `st.blossoms.length` iterations of `liftStep`, `remBlossoms = []` and `LiftInv` holds. -/
private theorem liftMatching_inv {G : WeightedGraph} (hG : G.IsValid) {st : DualState}
    (hInv : DualInv G st) (hdone1 : st.done = 1) :
    let ls := (liftStep G st.y st.blossoms)^[st.blossoms.length] (initLiftState G st)
    LiftInv G st ls ∧ ls.remBlossoms = [] := by
  have hiter : ∀ k : ℕ,
      let lsk := (liftStep G st.y st.blossoms)^[k] (initLiftState G st)
      LiftInv G st lsk ∧ lsk.remBlossoms.length + k ≤ st.blossoms.length ∨
        LiftInv G st lsk ∧ lsk.remBlossoms = [] := by
    intro k
    induction k with
    | zero =>
      left
      exact ⟨liftInv_initLiftState hG hInv hdone1, by simp [initLiftState]⟩
    | succ k ih =>
      dsimp only at ih ⊢
      rw [Function.iterate_succ_apply']
      set lsk := (liftStep G st.y st.blossoms)^[k] (initLiftState G st)
      rcases ih with ⟨hLk, hlen⟩ | ⟨hLk, hnil⟩
      · obtain ⟨hL', hdrop⟩ := liftStep_preserves hG hInv hLk
        by_cases hne : lsk.remBlossoms = []
        · right
          refine ⟨hL', ?_⟩
          unfold liftStep; dsimp only; rw [hne]
          simp only [outermostBlossoms_nil, List.head?_nil]; exact hne
        · left; exact ⟨hL', by have := hdrop hne; omega⟩
      · right
        obtain ⟨hL', _⟩ := liftStep_preserves hG hInv hLk
        refine ⟨hL', ?_⟩
        unfold liftStep; dsimp only; rw [hnil]
        simp only [outermostBlossoms_nil, List.head?_nil]; exact hnil
  rcases hiter st.blossoms.length with ⟨hL, hle⟩ | ⟨hL, hnil⟩
  · exact ⟨hL, List.eq_nil_of_length_eq_zero (by omega)⟩
  · exact ⟨hL, hnil⟩

/-! ### Converting the Lifted Edge List to `GraphPM` and Proving Exact Optimality -/

private theorem edge_eq_of_shared_endpoint {L : List (ℕ × ℕ)} (hnd : (endpts L).Nodup)
    {a b : ℕ × ℕ} (ha : a ∈ L) (hb : b ∈ L)
    (hdisj : a.1 = b.1 ∨ a.1 = b.2 ∨ a.2 = b.1 ∨ a.2 = b.2) : a = b := by
  induction L with
  | nil => cases ha
  | cons c cs ih =>
    simp only [endpts_cons, List.nodup_cons, List.mem_cons, not_or] at hnd
    obtain ⟨⟨_, hc1⟩, hc2, hcs⟩ := hnd
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · exfalso
      have hb1 : b.1 ∈ endpts cs := (mem_endpts_iff ..).mpr ⟨b, hb', Or.inl rfl⟩
      have hb2 : b.2 ∈ endpts cs := (mem_endpts_iff ..).mpr ⟨b, hb', Or.inr rfl⟩
      rcases hdisj with h | h | h | h
      · exact hc1 (h ▸ hb1)
      · exact hc1 (h ▸ hb2)
      · exact hc2 (h ▸ hb1)
      · exact hc2 (h ▸ hb2)
    · exfalso
      have ha1 : a.1 ∈ endpts cs := (mem_endpts_iff ..).mpr ⟨a, ha', Or.inl rfl⟩
      have ha2 : a.2 ∈ endpts cs := (mem_endpts_iff ..).mpr ⟨a, ha', Or.inr rfl⟩
      rcases hdisj with h | h | h | h
      · exact hc1 (h.symm ▸ ha1)
      · exact hc2 (h.symm ▸ ha1)
      · exact hc1 (h.symm ▸ ha2)
      · exact hc2 (h.symm ▸ ha2)
    · exact ih hcs ha' hb'

/-- Build a `GraphPM (G.toSimpleGraph hG)` from a lifted tight edge list covering `0..N-1`. -/
private def edgesToGraphPM {G : WeightedGraph} (hG : G.IsValid) (edges : List (ℕ × ℕ))
    (hedges : ∀ e ∈ edges, e.1 < G.numVerts ∧ e.2 < G.numVerts ∧ e.1 ≠ e.2 ∧
      (G.wEdge e.1 e.2).isSome = true)
    (hnod : (endpts edges).Nodup)
    (hcov : ∀ v < G.numVerts, v ∈ endpts edges) : GraphPM (G.toSimpleGraph hG) := by
  have hfind : ∀ u : Fin G.numVerts, ∃ e ∈ edges, e.1 = u.1 ∨ e.2 = u.1 := fun u ↦ by
    obtain ⟨e, he, h⟩ := (mem_endpts_iff ..).mp (hcov u.1 u.2)
    exact ⟨e, he, h.imp Eq.symm Eq.symm⟩
  let partnerFn : Fin G.numVerts → Fin G.numVerts := fun u ↦
    match hf : edges.find? fun e ↦ decide (e.1 = u.1 ∨ e.2 = u.1) with
    | some e =>
      have he : e ∈ edges := List.mem_of_find?_eq_some hf
      if e.1 = u.1 then ⟨e.2, (hedges e he).2.1⟩ else ⟨e.1, (hedges e he).1⟩
    | none =>
      False.elim (by
        obtain ⟨e, he, h⟩ := hfind u
        have := List.find?_eq_none.mp hf e he
        simp [h] at this)
  have hpartner_mem : ∀ u : Fin G.numVerts, ∃ e ∈ edges,
      (e.1 = u.1 ∧ e.2 = (partnerFn u).1) ∨ (e.2 = u.1 ∧ e.1 = (partnerFn u).1) := fun u ↦ by
    dsimp only [partnerFn]
    split
    · next e hf =>
      have he := List.mem_of_find?_eq_some hf
      have hfs := List.find?_some hf
      have hp : e.1 = u.1 ∨ e.2 = u.1 := decide_eq_true_eq.mp hfs
      split_ifs with h1
      · exact ⟨e, he, Or.inl ⟨h1, rfl⟩⟩
      · exact ⟨e, he, Or.inr ⟨hp.resolve_left h1, rfl⟩⟩
    · next hf =>
      obtain ⟨e, he, h⟩ := hfind u
      have := List.find?_eq_none.mp hf e he
      simp [h] at this
  exact
    { partner := partnerFn
      involutive := fun u ↦ by
        obtain ⟨e₁, he₁, h₁⟩ := hpartner_mem u
        obtain ⟨e₂, he₂, h₂⟩ := hpartner_mem (partnerFn u)
        have heq : e₁ = e₂ := edge_eq_of_shared_endpoint hnod he₁ he₂ (by
          rcases h₁ with ⟨_, hr⟩ | ⟨_, hr⟩ <;> rcases h₂ with ⟨hl, _⟩ | ⟨hl, _⟩
          · exact Or.inr (Or.inr (Or.inl (hr.trans hl.symm)))
          · exact Or.inr (Or.inr (Or.inr (hr.trans hl.symm)))
          · exact Or.inl (hr.trans hl.symm)
          · exact Or.inr (Or.inl (hr.trans hl.symm)))
        subst heq
        have hne := (hedges e₁ he₁).2.2.1
        ext
        rcases h₁ with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;> rcases h₂ with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
        · exact absurd (h1b.trans h2a.symm).symm hne
        · exact h2b.symm.trans h1a
        · exact h2b.symm.trans h1a
        · exact absurd (h1b.trans h2a.symm) hne
      adj_partner := fun u ↦ by
        obtain ⟨e, he, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hpartner_mem u
        · change (G.wEdge u.1 (partnerFn u).1).isSome = true
          rw [← h1, ← h2]; exact (hedges e he).2.2.2
        · change (G.wEdge u.1 (partnerFn u).1).isSome = true
          rw [← h1, ← h2, hG.2.2.1]; exact (hedges e he).2.2.2 }

private theorem edgesToGraphPM_mem_edges {G : WeightedGraph} (hG : G.IsValid)
    (edges : List (ℕ × ℕ))
    (hedges : ∀ e ∈ edges, e.1 < G.numVerts ∧ e.2 < G.numVerts ∧ e.1 ≠ e.2 ∧
      (G.wEdge e.1 e.2).isSome = true)
    (hnod : (endpts edges).Nodup) (hcov : ∀ v < G.numVerts, v ∈ endpts edges)
    (u : Fin G.numVerts) :
    let M := edgesToGraphPM hG edges hedges hnod hcov
    (u.1, (M.partner u).1) ∈ edges ∨ ((M.partner u).1, u.1) ∈ edges := by
  dsimp only [edgesToGraphPM]
  split
  · next e hf =>
    have he := List.mem_of_find?_eq_some hf
    have hfs := List.find?_some hf
    have hp : e.1 = u.1 ∨ e.2 = u.1 := decide_eq_true_eq.mp hfs
    split_ifs with h1
    · left; change (u.1, e.2) ∈ edges; rw [← h1]; exact he
    · right; change (e.1, u.1) ∈ edges; rw [← hp.resolve_left h1]; exact he
  · next hf =>
    obtain ⟨e, he, h⟩ := (mem_endpts_iff ..).mp (hcov u.1 u.2)
    have h' := h.imp Eq.symm Eq.symm
    have := List.find?_eq_none.mp hf e he
    simp [h'] at this

private theorem edgesToGraphPM_partner_edge {G : WeightedGraph} (hG : G.IsValid)
    (edges : List (ℕ × ℕ))
    (hedges : ∀ e ∈ edges, e.1 < G.numVerts ∧ e.2 < G.numVerts ∧ e.1 ≠ e.2 ∧
      (G.wEdge e.1 e.2).isSome = true)
    (hnod : (endpts edges).Nodup) (hcov : ∀ v < G.numVerts, v ∈ endpts edges)
    {e : ℕ × ℕ} (he : e ∈ edges) (h1 : e.1 < G.numVerts) (h2 : e.2 < G.numVerts) :
    let M := edgesToGraphPM hG edges hedges hnod hcov
    (M.partner ⟨e.1, h1⟩).1 = e.2 ∧ (M.partner ⟨e.2, h2⟩).1 = e.1 := by
  set M := edgesToGraphPM hG edges hedges hnod hcov
  have hne := (hedges e he).2.2.1
  have hp1 : (M.partner ⟨e.1, h1⟩).1 = e.2 := by
    rcases edgesToGraphPM_mem_edges hG edges hedges hnod hcov ⟨e.1, h1⟩ with hmem | hmem
    · exact congrArg Prod.snd (edge_eq_of_shared_endpoint hnod hmem he (Or.inl rfl))
    · exact absurd (congrArg Prod.snd
        (edge_eq_of_shared_endpoint hnod hmem he (Or.inr (Or.inr (Or.inl rfl))))) hne
  have hp2 : (M.partner ⟨e.2, h2⟩).1 = e.1 := by
    have hinv := M.involutive ⟨e.1, h1⟩
    have hpe : M.partner ⟨e.1, h1⟩ = ⟨e.2, h2⟩ := Fin.ext hp1
    rw [hpe] at hinv; exact congrArg Fin.val hinv
  exact ⟨hp1, hp2⟩

/-- On a lifted edge list, `matchingWeight G edges` equals `M.weight G.edgeWeight`. -/
private theorem edgesToGraphPM_weight {G : WeightedGraph} (hG : G.IsValid)
    (edges : List (ℕ × ℕ))
    (hedges : ∀ e ∈ edges, e.1 < G.numVerts ∧ e.2 < G.numVerts ∧ e.1 ≠ e.2 ∧
      (G.wEdge e.1 e.2).isSome = true)
    (hnod : (endpts edges).Nodup) (hcov : ∀ v < G.numVerts, v ∈ endpts edges) :
    matchingWeight G edges =
      (edgesToGraphPM hG edges hedges hnod hcov).weight G.edgeWeight (G.edgeWeight_symm hG) := by
  set M := edgesToGraphPM hG edges hedges hnod hcov
  have h2M := M.two_nsmul_weight G.edgeWeight (G.edgeWeight_symm hG)
  rw [two_nsmul, ← two_mul] at h2M
  have h2w : 2 * matchingWeight G edges =
      ∑ u : Fin G.numVerts, G.edgeWeight u (M.partner u) := by
    have hsum_L : ∀ L : List (ℕ × ℕ), (∀ e ∈ L, e ∈ edges) →
        2 * (L.map fun e ↦ (G.wEdge e.1 e.2).getD 0).sum =
        ((endpts L).map fun v ↦
          if hv : v < G.numVerts then G.edgeWeight ⟨v, hv⟩ (M.partner ⟨v, hv⟩) else 0).sum := by
      intro L hL
      induction L with
      | nil => simp [endpts]
      | cons e es ih =>
        have he := hL e (List.mem_cons_self ..)
        obtain ⟨h1, h2, _, _⟩ := hedges e he
        obtain ⟨hp1, hp2⟩ := edgesToGraphPM_partner_edge hG edges hedges hnod hcov he h1 h2
        change (M.partner ⟨e.1, h1⟩).1 = e.2 at hp1
        change (M.partner ⟨e.2, h2⟩).1 = e.1 at hp2
        rw [List.map_cons, List.sum_cons, endpts_cons, List.map_cons, List.map_cons,
          List.sum_cons, List.sum_cons, mul_add, ih fun e' he' ↦ hL e' (List.mem_cons_of_mem _ he')]
        simp only [h1, h2, ↓reduceDIte, WeightedGraph.edgeWeight_eq_getD, hp1, hp2,
          hG.2.2.1 e.2 e.1]
        omega
    have h1 := hsum_L edges fun _ h ↦ h
    unfold matchingWeight; rw [h1]
    have hfin_eq : (endpts edges).toFinset = Finset.univ.image (Fin.val : Fin G.numVerts → ℕ) := by
      ext v
      simp only [List.mem_toFinset, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · intro hv
        obtain ⟨e, he, rfl | rfl⟩ := (mem_endpts_iff ..).mp hv
        · exact ⟨⟨e.1, (hedges e he).1⟩, rfl⟩
        · exact ⟨⟨e.2, (hedges e he).2.1⟩, rfl⟩
      · rintro ⟨u, rfl⟩; exact hcov u.1 u.2
    rw [← List.sum_toFinset _ hnod, hfin_eq,
      Finset.sum_image (fun _ _ _ _ h ↦ Fin.ext h)]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp [u.2]
  omega

/-- **Main Exact Optimality Theorem for Edmonds' MWPM Algorithm**:
on any valid weighted graph `G`:
1. `edmondsMWPM G = none` iff `G` admits no perfect matching;
2. whenever `edmondsMWPM G = some edges`, there is a perfect matching `M` of `G` whose edges are
   precisely `edges` and whose weight equals `matchingWeight G edges` and the exact optimum
   `optPMNat (G.toSimpleGraph hG) G.edgeWeight (G.edgeWeight_symm hG)`. -/
theorem edmondsMWPM_spec {G : WeightedGraph} (hG : G.IsValid) :
    (edmondsMWPM G = none ↔ ¬ Nonempty (GraphPM (G.toSimpleGraph hG))) ∧
    (∀ edges, edmondsMWPM G = some edges →
      ∃ M : GraphPM (G.toSimpleGraph hG),
        (∀ u : Fin G.numVerts,
          (u.1, (M.partner u).1) ∈ edges ∨ ((M.partner u).1, u.1) ∈ edges) ∧
        matchingWeight G edges = M.weight G.edgeWeight (G.edgeWeight_symm hG) ∧
        M.weight G.edgeWeight (G.edgeWeight_symm hG) =
          optPMNat (G.toSimpleGraph hG) G.edgeWeight (G.edgeWeight_symm hG)) := by
  have hval : G.isValidBool = true := (WeightedGraph.isValidBool_eq_true_iff G).mpr hG
  obtain ⟨hInv, hdone⟩ := runDualLoop_spec hG
  set st := runDualLoop G
  have hed_eq : edmondsMWPM G =
      if decide (st.done = 1) then some (liftMatching G st) else none := by
    unfold edmondsMWPM; dsimp only; simp only [hval, ↓reduceIte]; rfl
  rcases hdone with h1 | h2
  · have hsome : edmondsMWPM G = some (liftMatching G st) := by rw [hed_eq, h1]; rfl
    obtain ⟨hL, hrem_nil⟩ := liftMatching_inv hG hInv h1
    set ls := (liftStep G st.y st.blossoms)^[st.blossoms.length] (initLiftState G st)
    obtain ⟨_, _, _, hedges_tight, hnod_ep, hcov_vT, hcross⟩ := hL
    have hedges_valid : ∀ e ∈ ls.edges, e.1 < G.numVerts ∧ e.2 < G.numVerts ∧ e.1 ≠ e.2 ∧
        (G.wEdge e.1 e.2).isSome = true := fun e he ↦ by
      obtain ⟨h1', h2', hne, ht, _⟩ := hedges_tight e he
      obtain ⟨w, hw, _⟩ := isTightEdge_eq_true_iff.mp ht
      exact ⟨h1', h2', hne, by rw [hw]; rfl⟩
    have hcov_N : ∀ v < G.numVerts, v ∈ endpts ls.edges := fun v hv ↦ by
      have hv_vT : v ∈ vTilde G.numVerts ls.remBlossoms := by
        rw [hrem_nil]
        exact mem_vTilde_iff.mpr ⟨hv, repNode_nil v⟩
      have hlen1 := hcov_vT v hv_vT
      have hne : ((endpts ls.edges).filter fun u ↦ decide (repNode ls.remBlossoms u = v)) ≠ [] :=
        fun h ↦ by rw [h] at hlen1; simp at hlen1
      set w := ((endpts ls.edges).filter fun u ↦ decide (repNode ls.remBlossoms u = v)).headD 0
      have hmem : w ∈ (endpts ls.edges).filter fun u ↦ decide (repNode ls.remBlossoms u = v) :=
        headD_mem_of_ne_nil hne
      obtain ⟨hu_ep, hru⟩ := List.mem_filter.mp hmem
      have hrep_id : repNode ls.remBlossoms w = w := by
        rw [hrem_nil, repNode_nil]
      rw [hrep_id] at hru
      exact (decide_eq_true_eq.mp hru) ▸ hu_ep
    set M := edgesToGraphPM hG ls.edges hedges_valid hnod_ep hcov_N
    have htight_M : ∀ u : Fin G.numVerts,
        isTightEdge G st.y st.blossoms u.1 (M.partner u).1 = true := fun u ↦ by
      rcases edgesToGraphPM_mem_edges hG ls.edges hedges_valid hnod_ep hcov_N u with hm | hm
      · exact (hedges_tight _ hm).2.2.2.1
      · exact (isTightEdge_symm hG ..) ▸ (hedges_tight _ hm).2.2.2.1
    have hsat_M : ∀ bz ∈ st.blossoms,
        (Finset.univ.filter fun u : Fin G.numVerts ↦
          u.1 ∈ bz.1 ∧ (M.partner u).1 ∉ bz.1).card = 1 := fun bz hbz ↦ by
      have hcc := hcross bz hbz (by rw [hrem_nil]; simp)
      -- Each crossing edge in ls.edges contributes exactly 1 vertex u ∈ bz.1 with partner ∉ bz.1
      have hcard_eq : (Finset.univ.filter fun u : Fin G.numVerts ↦
          u.1 ∈ bz.1 ∧ (M.partner u).1 ∉ bz.1).card = crossCount ls.edges bz.1 := by
        have hcount_L : ∀ L : List (ℕ × ℕ), (∀ e ∈ L, e ∈ ls.edges) →
            ((endpts L).filter fun v ↦
              if hv : v < G.numVerts then
                bz.1.contains v && !bz.1.contains (M.partner ⟨v, hv⟩).1
              else false).length = crossCount L bz.1 := by
          intro L hL
          induction L with
          | nil => rfl
          | cons e es ih =>
            have he := hL e (List.mem_cons_self ..)
            obtain ⟨h1', h2', _, _⟩ := hedges_valid e he
            obtain ⟨hp1, hp2⟩ :=
              edgesToGraphPM_partner_edge hG ls.edges hedges_valid hnod_ep hcov_N he h1' h2'
            change (M.partner ⟨e.1, h1'⟩).1 = e.2 at hp1
            change (M.partner ⟨e.2, h2'⟩).1 = e.1 at hp2
            unfold crossCount
            rw [endpts_cons, List.filter_cons, List.filter_cons, List.filter_cons]
            have ih' := ih fun e' he' ↦ hL e' (List.mem_cons_of_mem _ he')
            unfold crossCount at ih'
            simp only [h1', h2', ↓reduceDIte, hp1, hp2]
            cases h1b : bz.1.contains e.1 <;> cases h2b : bz.1.contains e.2 <;>
              simp only [Bool.not_true, Bool.not_false, Bool.and_true, Bool.and_false,
                Bool.or_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
                List.length_cons, ih']
        rw [← hcount_L ls.edges fun _ h ↦ h]
        have hnod_f : ((endpts ls.edges).filter fun v ↦
            if hv : v < G.numVerts then
              bz.1.contains v && !bz.1.contains (M.partner ⟨v, hv⟩).1
            else false).Nodup := hnod_ep.filter _
        rw [← List.toFinset_card_of_nodup hnod_f]
        refine Finset.card_bij (fun (u : Fin G.numVerts) _ ↦ u.1) ?_ ?_ ?_
        · intro u hu
          obtain ⟨_, hu1, hu2⟩ := Finset.mem_filter.mp hu
          refine List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hcov_N u.1 u.2, ?_⟩)
          have hc1 := List.contains_iff_mem.mpr hu1
          have hc2 : bz.1.contains (M.partner u).1 = false :=
            Bool.eq_false_iff.mpr fun h ↦ hu2 (List.contains_iff_mem.mp h)
          simp only [u.2, ↓reduceDIte, hc1, hc2, Bool.not_false, Bool.and_self]
        · intro u₁ _ u₂ _ h; exact Fin.ext h
        · intro v hv
          obtain ⟨hv_ep, hcond⟩ := List.mem_filter.mp (List.mem_toFinset.mp hv)
          have hvN : v < G.numVerts := by
            obtain ⟨e, he, rfl | rfl⟩ := (mem_endpts_iff ..).mp hv_ep
            · exact (hedges_valid e he).1
            · exact (hedges_valid e he).2.1
          simp only [hvN, ↓reduceDIte] at hcond
          obtain ⟨hc1, hc2⟩ := Bool.and_eq_true _ _ |>.mp hcond
          exact ⟨⟨v, hvN⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            List.contains_iff_mem.mp hc1,
            fun h ↦ by rw [List.contains_iff_mem.mpr h] at hc2; cases hc2⟩, rfl⟩
      rw [hcard_eq, hcc]
    have hopt_M : M.weight G.edgeWeight (G.edgeWeight_symm hG) =
        optPMNat (G.toSimpleGraph hG) G.edgeWeight (G.edgeWeight_symm hG) := by
      have heq_dual := dualObj_eq_two_mul_weight hG hInv.1 hInv.2.1 M htight_M hsat_M
      obtain ⟨Mopt, hMopt⟩ := exists_pm_optPMNat (G := G.toSimpleGraph hG)
        (w := G.edgeWeight) (hwsym := G.edgeWeight_symm hG) ⟨M⟩
      have hle_dual := dualObj_le_two_mul_weight hG hInv.1 hInv.2.1 Mopt
      have hle : M.weight G.edgeWeight (G.edgeWeight_symm hG) ≤
          Mopt.weight G.edgeWeight (G.edgeWeight_symm hG) := by omega
      exact le_antisymm (hMopt ▸ hle) (optPMNat_le M)
    refine ⟨⟨(fun h ↦ by rw [hsome] at h; cases h), (fun hne ↦ absurd ⟨M⟩ hne)⟩,
      fun edges hedges ↦ ?_⟩
    rw [hsome] at hedges; cases hedges
    exact ⟨M, edgesToGraphPM_mem_edges hG ls.edges hedges_valid hnod_ep hcov_N,
      edgesToGraphPM_weight hG ls.edges hedges_valid hnod_ep hcov_N, hopt_M⟩
  · have hnone : edmondsMWPM G = none := by rw [hed_eq, h2]; rfl
    have hnoPM : ¬ Nonempty (GraphPM (G.toSimpleGraph hG)) := hInv.2.2.2.2.2.1 h2 hG
    exact ⟨⟨fun _ ↦ hnoPM, fun _ ↦ hnone⟩, fun _ h ↦ by rw [hnone] at h; cases h⟩

/-! ### Semantic API Lemmas for Lifting & MWPM -/

theorem initLiftState_remBlossoms (G : WeightedGraph) (st : DualState) :
    (initLiftState G st).remBlossoms = st.blossoms := rfl

theorem initLiftState_edges (G : WeightedGraph) (st : DualState) :
    (initLiftState G st).edges =
      ((contractedTightGraph G st.y st.blossoms).perfectMatching.getD []).map fun e ↦
        findTightEdgeBetween G st.y st.blossoms st.blossoms e.1 e.2 := rfl

theorem findTightEdgeBetween_le (G : WeightedGraph) (y : List ℤ)
    (fixedBlossoms remBlossoms : List (List ℕ × ℤ)) (r₁ r₂ : ℕ) :
    (findTightEdgeBetween G y fixedBlossoms remBlossoms r₁ r₂).1 ≤ G.numVerts ∧
    (findTightEdgeBetween G y fixedBlossoms remBlossoms r₁ r₂).2 ≤ G.numVerts := by
  unfold findTightEdgeBetween
  set L := (List.range G.numVerts).flatMap fun u ↦
    if decide (repNode remBlossoms u = r₁) then
      (List.range G.numVerts).flatMap fun v ↦
        if decide (repNode remBlossoms v = r₂) && isTightEdge G y fixedBlossoms u v then [(u, v)]
        else []
    else []
  cases hL : L with
  | nil => simp
  | cons a as =>
    have ha : a ∈ L := hL ▸ List.mem_cons_self ..
    obtain ⟨u, hu, h1⟩ := List.mem_flatMap.mp ha
    split_ifs at h1
    · obtain ⟨v, hv, h2⟩ := List.mem_flatMap.mp h1
      split_ifs at h2
      · have haeq := List.mem_singleton.mp h2
        dsimp only [List.headD_cons]; rw [haeq]
        exact ⟨le_of_lt (List.mem_range.mp hu), le_of_lt (List.mem_range.mp hv)⟩
      · cases h2
    · cases h1

theorem findTightEdgeInBlossom_zero_or_mem (G : WeightedGraph) (y : List ℤ)
    (fixedBlossoms : List (List ℕ × ℤ)) (B : List ℕ) (c₁ c₂ : ℕ) :
    findTightEdgeInBlossom G y fixedBlossoms B c₁ c₂ = (0, 0) ∨
      ((findTightEdgeInBlossom G y fixedBlossoms B c₁ c₂).1 ∈ B ∧
        (findTightEdgeInBlossom G y fixedBlossoms B c₁ c₂).2 ∈ B) := by
  unfold findTightEdgeInBlossom; dsimp only
  set L := B.flatMap fun u ↦
    if decide (repNode (subBlossoms fixedBlossoms B) u = c₁) then
      B.flatMap fun v ↦
        if decide (repNode (subBlossoms fixedBlossoms B) v = c₂) &&
            isTightEdge G y fixedBlossoms u v then [(u, v)] else []
    else []
  cases hL : L with
  | nil => exact Or.inl rfl
  | cons a as =>
    have ha : a ∈ L := hL ▸ List.mem_cons_self ..
    obtain ⟨u, hu, h1⟩ := List.mem_flatMap.mp ha
    split_ifs at h1
    · obtain ⟨v, hv, h2⟩ := List.mem_flatMap.mp h1
      split_ifs at h2
      · have haeq := List.mem_singleton.mp h2
        dsimp only [List.headD_cons]; rw [haeq]
        exact Or.inr ⟨hu, hv⟩
      · cases h2
    · cases h1

theorem liftStep_of_head?_none (G : WeightedGraph) (y : List ℤ)
    (fixedBlossoms : List (List ℕ × ℤ)) {ls : LiftState}
    (hhd : (outermostBlossoms ls.remBlossoms).head? = none) :
    liftStep G y fixedBlossoms ls = ls := by
  unfold liftStep; dsimp only; rw [hhd]

theorem liftStep_of_head?_some (G : WeightedGraph) (y : List ℤ)
    (fixedBlossoms : List (List ℕ × ℤ)) {ls : LiftState} {bz : List ℕ × ℤ}
    (hhd : (outermostBlossoms ls.remBlossoms).head? = some bz) :
    liftStep G y fixedBlossoms ls =
      let B := bz.1
      let rem' := ls.remBlossoms.filter fun b ↦ decide (b.1 ≠ B)
      let uExit := (B.find? fun u ↦ ls.edges.any fun e ↦ decide (e.1 = u ∨ e.2 = u)).getD 0
      let subs := subBlossoms fixedBlossoms B
      let cExit := repNode subs uExit
      let HB := blossomChildrenGraph G y fixedBlossoms B
      let HBm : Graph := Graph.mk (HB.vertices.filter fun c ↦ decide (c ≠ cExit)) HB.edges
      let childMatch := HBm.perfectMatching.getD []
      let newEdges := childMatch.map fun e ↦ findTightEdgeInBlossom G y fixedBlossoms B e.1 e.2
      LiftState.mk rem' (ls.edges ++ newEdges) := by
  unfold liftStep; dsimp only; rw [hhd]

theorem edmondsMWPM_isValid_of_some {G : WeightedGraph} {edges : List (ℕ × ℕ)}
    (h : edmondsMWPM G = some edges) : G.IsValid := by
  unfold edmondsMWPM at h
  dsimp only at h
  split_ifs at h with hv _
  exact (WeightedGraph.isValidBool_eq_true_iff G).mp hv

end Papers.arxiv_2208_06847
