module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Domagoj Vrgoč, "Evaluating regular path
   queries under the all-shortest paths semantics", arXiv:2204.11137,
   https://arxiv.org/abs/2204.11137. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_11137.Defs
public import Mathlib.Data.Fintype.Card

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith

/-!
# Unlabelled FIFO-Queue BFS and Shortest-Path Predecessor DAG

Formalizes Algorithm 1 (`alg:bfs`, `main.tex:157-181`) and the BFS DAG construction phase of
Algorithm 2 (`alg:plain`, `main.tex:209-242`) from Domagoj Vrgoč,
*"Evaluating regular path queries under the all-shortest paths semantics"* (`arXiv:2204.11137`):

- `BfsState`, `bfsInit`, `bfsStep`, `bfsRun`: concrete FIFO-queue BFS building the shortest-path
  predecessor DAG `(depth, prevList)` in at most `3 |V| + |E| + 1` atomic RAM steps.
- `bfsRun_visited_iff_reachable`, `bfsRun_dist`, `bfsRun_preds_nodup`, `bfsRun_mem_preds_iff`,
  `bfsRun_reachedList_nodup`, `bfsRun_mem_reachedList_iff`: exact soundness, completeness, and
  uniqueness of the constructed DAG.
- `bfs_early_output_final`: early-output finalization property (`main.tex:220-222`, `main.tex:247`).
- `SingleBfsState`, `singleBfsStep`, `singleBfsRun`, `reconstructSinglePath`, `alg1_correct`:
  Algorithm 1 proved via exact simulation of Algorithm 2's BFS.
-/

public section

namespace Papers.arxiv_2204_11137

/-! ## 1. Concrete FIFO-Queue BFS DAG Builder (Algorithm 2, `main.tex:209-242`) -/

/-- Entry stored in `Visited` for a discovered vertex `n`: its shortest distance `depth`
from the source `v` and its predecessor list `prevList` (`main.tex:201-206`). -/
@[ext]
structure BfsEntry (V : Type*) where
  /-- Shortest-path distance from the source `v`. -/
  depth : ℕ
  /-- Immediate predecessors on shortest paths from `v` (`prevList`). -/
  preds : List V
deriving DecidableEq

/-- Concrete state of the FIFO-queue BFS DAG builder (Algorithm 2). -/
structure BfsState (V : Type*) where
  /-- Backing array for the FIFO queue `Open` (and discovered-vertex order). -/
  qArr : ℕ → V
  /-- Index of the next vertex to dequeue from `Open`. -/
  qHead : ℕ
  /-- Index of the next free queue slot (total number of discovered vertices). -/
  qTail : ℕ
  /-- Visited map assigning each discovered vertex its `(depth, prevList)` entry. -/
  visited : V → Option (BfsEntry V)
  /-- Currently popped vertex being expanded: `(n, depth, remainingNeighbours)`. -/
  expanding : Option (V × ℕ × List V)
  /-- Cumulative atomic RAM steps executed (including `|V|` table-init steps). -/
  steps : ℕ

/-- Initial state of Algorithm 2 on `(G, v)`: initializes the `Visited` array (`|V|` steps)
and pushes `(v, 0, [])` onto `Open` and `Visited` (`1` step). -/
def bfsInit {V : Type*} [Fintype V] [DecidableEq V] (v : V) : BfsState V where
  qArr := fun _ ↦ v
  qHead := 0
  qTail := 1
  visited := fun u ↦ if u = v then some ⟨0, []⟩ else none
  expanding := none
  steps := Fintype.card V + 1

/-- One atomic RAM step of Algorithm 2's FIFO-queue BFS loop. -/
def bfsStep {V : Type*} [DecidableEq V] (G : AdjGraph V) (s : BfsState V) : BfsState V :=
  match s.expanding with
  | none =>
    if s.qHead < s.qTail then
      let u := s.qArr s.qHead
      let d := match s.visited u with | some e => e.depth | none => 0
      { s with
        qHead := s.qHead + 1
        expanding := some (u, d, G.adj u)
        steps := s.steps + 1 }
    else
      s
  | some (_, _, []) =>
    { s with expanding := none, steps := s.steps + 1 }
  | some (u, d, w :: rem) =>
    match s.visited w with
    | none =>
      { qArr := Function.update s.qArr s.qTail w
        qHead := s.qHead
        qTail := s.qTail + 1
        visited := Function.update s.visited w (some ⟨d + 1, [u]⟩)
        expanding := some (u, d, rem)
        steps := s.steps + 1 }
    | some e =>
      let visited' :=
        if e.depth = d + 1 then
          Function.update s.visited w (some ⟨e.depth, u :: e.preds⟩)
        else
          s.visited
      { s with
        visited := visited'
        expanding := some (u, d, rem)
        steps := s.steps + 1 }

/-- Step budget `2 |V| + |E|` guaranteed to drive `bfsStep` to termination. -/
def bfsBudget {V : Type*} [Fintype V] (G : AdjGraph V) : ℕ :=
  2 * Fintype.card V + G.edgeCount

/-- Run Algorithm 2's BFS DAG builder to completion on `(G, v)`. -/
def bfsRun {V : Type*} [Fintype V] [DecidableEq V] (G : AdjGraph V) (v : V) : BfsState V :=
  (bfsStep G)^[bfsBudget G] (bfsInit v)

/-- Vertices discovered by BFS in FIFO discovery order. -/
def bfsReachedList {V : Type*} (s : BfsState V) : List V :=
  (List.range s.qTail).map s.qArr

/-- Predicate stating that `bfsStep` has halted (`Open` empty and no active expansion). -/
def BfsState.Halted {V : Type*} (s : BfsState V) : Prop :=
  s.expanding = none ∧ s.qHead = s.qTail

theorem BfsState.halted_iff {V : Type*} {s : BfsState V} :
    s.Halted ↔ s.expanding = none ∧ s.qHead = s.qTail := by
  rfl

private def finishedCount {V : Type*} (s : BfsState V) : ℕ :=
  if s.expanding.isSome then s.qHead - 1 else s.qHead

private def scannedEdges {V : Type*} (G : AdjGraph V) (s : BfsState V) : ℕ :=
  (∑ i ∈ Finset.range (finishedCount s), (G.adj (s.qArr i)).length) +
    match s.expanding with
    | none => 0
    | some (u, _, rem) => (G.adj u).length - rem.length

private structure BfsInv {V : Type*} [Fintype V] (G : AdjGraph V) (v : V) (s : BfsState V) :
    Prop where
  qHead_le_qTail : s.qHead ≤ s.qTail
  qTail_pos : 0 < s.qTail
  qArr_zero : s.qArr 0 = v
  qArr_inj : ∀ i j, i < s.qTail → j < s.qTail → s.qArr i = s.qArr j → i = j
  visited_iff_in_queue : ∀ u, (s.visited u).isSome ↔ ∃ i < s.qTail, s.qArr i = u
  visited_source : s.visited v = some ⟨0, []⟩
  visited_dist : ∀ u e, s.visited u = some e → HasShortestGDist G.toDigraph v u e.depth
  qArr_mono : ∀ i j, i ≤ j → j < s.qTail → ∀ ei ej,
    s.visited (s.qArr i) = some ei → s.visited (s.qArr j) = some ej → ei.depth ≤ ej.depth
  expanding_spec :
    match s.expanding with
    | none =>
      s.qHead < s.qTail → ∀ j < s.qTail,
        ∀ eHead ej, s.visited (s.qArr s.qHead) = some eHead →
          s.visited (s.qArr j) = some ej → ej.depth ≤ eHead.depth + 1
    | some (u, d, rem) =>
      0 < s.qHead ∧ s.qArr (s.qHead - 1) = u ∧
        (∃ eu, s.visited u = some eu ∧ eu.depth = d) ∧
        (∃ done, G.adj u = done ++ rem) ∧
        (∀ j < s.qTail, ∀ ej, s.visited (s.qArr j) = some ej → ej.depth ≤ d + 1)
  finished_complete : ∀ k < finishedCount s, ∀ w ∈ G.adj (s.qArr k),
    ∃ ew, s.visited w = some ew ∧
      ∀ ek, s.visited (s.qArr k) = some ek → ew.depth = ek.depth + 1 → s.qArr k ∈ ew.preds
  expanding_done_complete : ∀ u d rem done, s.expanding = some (u, d, rem) →
    G.adj u = done ++ rem → ∀ w ∈ done,
      ∃ ew, s.visited w = some ew ∧ (ew.depth = d + 1 → u ∈ ew.preds)
  preds_nodup : ∀ w ew, s.visited w = some ew → ew.preds.Nodup
  preds_nonempty : ∀ w ew, s.visited w = some ew → 0 < ew.depth → ew.preds ≠ []
  preds_sound : ∀ w ew, s.visited w = some ew → ∀ p ∈ ew.preds,
    G.toDigraph.Adj p w ∧
    (∃ ep, s.visited p = some ep ∧ ep.depth + 1 = ew.depth) ∧
    (∃ k < s.qHead, s.qArr k = p ∧
      ∀ u d rem done, s.expanding = some (u, d, rem) → k = s.qHead - 1 →
        G.adj u = done ++ rem → w ∈ done)
  steps_eq : s.steps = Fintype.card V + 1 + s.qHead + finishedCount s + scannedEdges G s

private theorem bfsInv_qTail_le_card {V : Type*} [Fintype V] {G : AdjGraph V} {v : V}
    {s : BfsState V} (h : BfsInv G v s) : s.qTail ≤ Fintype.card V := by
  have hinj : Function.Injective (fun i : Fin s.qTail ↦ s.qArr i.val) := by
    intro i j hij
    exact Fin.ext (h.qArr_inj i.val j.val i.isLt j.isLt hij)
  simpa using Fintype.card_le_of_injective _ hinj

private theorem bfsInv_scannedEdges_le {V : Type*} [Fintype V] {G : AdjGraph V} {v : V}
    {s : BfsState V} (h : BfsInv G v s) : scannedEdges G s ≤ G.edgeCount := by
  classical
  have hfin_le : finishedCount s ≤ s.qTail := by
    unfold finishedCount
    split <;> have := h.qHead_le_qTail <;> omega
  have hsum_fin : ∀ m ≤ s.qTail,
      ∑ i ∈ Finset.range m, (G.adj (s.qArr i)).length ≤ G.edgeCount := by
    intro m hm
    rw [AdjGraph.edgeCount_eq_sum]
    have hinj : ∀ a ∈ Finset.range m, ∀ b ∈ Finset.range m, s.qArr a = s.qArr b → a = b := by
      intro a ha b hb hab
      exact h.qArr_inj a b (lt_of_lt_of_le (Finset.mem_range.mp ha) hm)
        (lt_of_lt_of_le (Finset.mem_range.mp hb) hm) hab
    have hsub : (Finset.range m).image s.qArr ⊆ Finset.univ := Finset.subset_univ _
    calc
      ∑ i ∈ Finset.range m, (G.adj (s.qArr i)).length
          = ∑ x ∈ (Finset.range m).image s.qArr, (G.adj x).length :=
            (Finset.sum_image (f := fun x ↦ (G.adj x).length) hinj).symm
      _ ≤ ∑ x : V, (G.adj x).length :=
            Finset.sum_le_sum_of_subset hsub
  unfold scannedEdges
  cases hexp : s.expanding with
  | none =>
    simpa using hsum_fin (finishedCount s) hfin_le
  | some p =>
    rcases p with ⟨u, d, rem⟩
    have hspec := h.expanding_spec
    rw [hexp] at hspec
    obtain ⟨hqpos, hqu, _, _, _⟩ := hspec
    have hfin : finishedCount s = s.qHead - 1 := by simp [finishedCount, hexp]
    have hle_rem : (G.adj u).length - rem.length ≤ (G.adj u).length := Nat.sub_le _ _
    have hsum_step :
        (∑ i ∈ Finset.range (s.qHead - 1), (G.adj (s.qArr i)).length) + (G.adj u).length =
          ∑ i ∈ Finset.range s.qHead, (G.adj (s.qArr i)).length := by
      have hq : s.qHead = (s.qHead - 1) + 1 := by omega
      conv_rhs => rw [hq, Finset.sum_range_succ, hqu]
    calc
      (∑ i ∈ Finset.range (finishedCount s), (G.adj (s.qArr i)).length) +
          ((G.adj u).length - rem.length)
          ≤ (∑ i ∈ Finset.range (s.qHead - 1), (G.adj (s.qArr i)).length) + (G.adj u).length := by
            rw [hfin]
            exact Nat.add_le_add_left hle_rem _
      _ = ∑ i ∈ Finset.range s.qHead, (G.adj (s.qArr i)).length := hsum_step
      _ ≤ G.edgeCount := hsum_fin s.qHead h.qHead_le_qTail

private theorem bfsInv_steps_le {V : Type*} [Fintype V] {G : AdjGraph V} {v : V}
    {s : BfsState V} (h : BfsInv G v s) :
    s.steps ≤ 3 * Fintype.card V + G.edgeCount + 1 := by
  have hqt := bfsInv_qTail_le_card h
  have hqh : s.qHead ≤ Fintype.card V := le_trans h.qHead_le_qTail hqt
  have hfin : finishedCount s ≤ Fintype.card V := by
    unfold finishedCount
    split <;> omega
  have hsc := bfsInv_scannedEdges_le h
  rw [h.steps_eq]
  omega

private theorem exists_frontier_edge {V : Type*} {G : Digraph V} {vis : V → Prop}
    {v w : V} (p : GPath G v w) (hv : vis v) (hw : ¬ vis w) :
    ∃ (x y : V) (px : GPath G v x), vis x ∧ ¬ vis y ∧ G.Adj x y ∧ px.length < p.length := by
  induction p with
  | nil u => exact absurd hv hw
  | @cons u z t hadj q ih =>
    by_cases hz : vis z
    · obtain ⟨x, y, px, hx, hy, hxy, hlen⟩ := ih hz hw
      exact ⟨x, y, .cons hadj px, hx, hy, hxy, by simp [hlen]⟩
    · exact ⟨u, z, .nil u, hv, hz, hadj, by simp⟩

private theorem bfsInv_init {V : Type*} [Fintype V] [DecidableEq V]
    (G : AdjGraph V) (v : V) : BfsInv G v (bfsInit v) := by
  refine
    { qHead_le_qTail := by simp [bfsInit]
      qTail_pos := by simp [bfsInit]
      qArr_zero := rfl
      qArr_inj := fun i j hi hj _ ↦ by simp [bfsInit] at hi hj; omega
      visited_iff_in_queue := fun u ↦ by
        simp only [bfsInit, Nat.lt_one_iff, exists_eq_left]
        by_cases h : u = v
        · subst h; simp
        · simp [h, Ne.symm h]
      visited_source := by simp [bfsInit]
      visited_dist := fun u e h ↦ by
        simp only [bfsInit] at h
        split_ifs at h with huv
        · subst huv
          cases h
          exact hasShortestGDist_self G.toDigraph u
      qArr_mono := fun i j _ hj ei ej hi hj' ↦ by
        simp only [bfsInit] at hi hj hj'
        have hi0 : i = 0 := by omega
        have hj0 : j = 0 := by omega
        subst hi0 hj0
        rw [hi] at hj'
        cases hj'
        exact le_rfl
      expanding_spec := fun _ j hj eHead ej hHead hj' ↦ by
        simp only [bfsInit] at hHead hj hj'
        have hj0 : j = 0 := by omega
        subst hj0
        rw [hHead] at hj'
        cases hj'
        omega
      finished_complete := fun k hk ↦ by simp [bfsInit, finishedCount] at hk
      expanding_done_complete := fun _ _ _ _ hexp ↦ by simp [bfsInit] at hexp
      preds_nodup := fun w ew hw ↦ by
        simp only [bfsInit] at hw
        split_ifs at hw
        · cases hw; exact List.nodup_nil
      preds_nonempty := fun w ew hw hpos ↦ by
        simp only [bfsInit] at hw
        split_ifs at hw
        · cases hw; simp at hpos
      preds_sound := fun w ew hw p hp ↦ by
        simp only [bfsInit] at hw
        split_ifs at hw
        · cases hw; simp at hp
      steps_eq := by simp [bfsInit, finishedCount, scannedEdges] }

private theorem bfsInv_visited_some_of_lt {V : Type*} [Fintype V] {G : AdjGraph V} {v : V}
    {s : BfsState V} (h : BfsInv G v s) {i : ℕ} (hi : i < s.qTail) :
    ∃ e, s.visited (s.qArr i) = some e := by
  have hsome : (s.visited (s.qArr i)).isSome :=
    (h.visited_iff_in_queue (s.qArr i)).mpr ⟨i, hi, rfl⟩
  exact Option.isSome_iff_exists.mp hsome

private theorem bfsInv_step {V : Type*} [Fintype V] [DecidableEq V] {G : AdjGraph V} {v : V}
    {s : BfsState V} (h : BfsInv G v s) : BfsInv G v (bfsStep G s) := by
  cases hexp : s.expanding with
  | none =>
    by_cases hlt : s.qHead < s.qTail
    · obtain ⟨eu, heu⟩ := bfsInv_visited_some_of_lt h hlt
      have hspec := h.expanding_spec
      rw [hexp] at hspec
      have hstep : bfsStep G s =
          { s with
            qHead := s.qHead + 1
            expanding := some (s.qArr s.qHead, eu.depth, G.adj (s.qArr s.qHead))
            steps := s.steps + 1 } := by
        simp [bfsStep, hexp, hlt, heu]
      rw [hstep]
      refine
        { qHead_le_qTail := by dsimp only; omega
          qTail_pos := h.qTail_pos
          qArr_zero := h.qArr_zero
          qArr_inj := h.qArr_inj
          visited_iff_in_queue := h.visited_iff_in_queue
          visited_source := h.visited_source
          visited_dist := h.visited_dist
          qArr_mono := h.qArr_mono
          expanding_spec := ?_
          finished_complete := ?_
          expanding_done_complete := ?_
          preds_nodup := h.preds_nodup
          preds_nonempty := h.preds_nonempty
          preds_sound := ?_
          steps_eq := ?_ }
      · dsimp only
        refine ⟨by omega, by simp, ⟨eu, heu, rfl⟩, ⟨[], by simp⟩, ?_⟩
        intro j hj ej hej
        exact hspec hlt j hj eu ej heu hej
      · intro k hk w hw
        have hk' : k < finishedCount s := by simpa [finishedCount, hexp] using hk
        exact h.finished_complete k hk' w hw
      · intro u' d' rem' done hEq hdone w hw
        cases hEq
        have hlen := congrArg List.length hdone
        simp only [List.length_append] at hlen
        have hdone_nil : done = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hdone_nil
        simp at hw
      · intro w ew hw p hp
        dsimp only at hw ⊢
        obtain ⟨hadj, hpred, k, hk, hkq, _⟩ := h.preds_sound w ew hw p hp
        refine ⟨hadj, hpred, k, by omega, hkq, ?_⟩
        intro _ _ _ _ _ hkEq
        omega
      · dsimp only
        simp only [finishedCount, scannedEdges, Option.isSome_some, ↓reduceIte,
          Nat.add_sub_cancel, Nat.sub_self, Nat.add_zero]
        have hst := h.steps_eq
        simp only [finishedCount, scannedEdges, hexp, Option.isSome_none, Bool.false_eq_true,
          ↓reduceIte, Nat.add_zero] at hst
        omega
    · have hstep : bfsStep G s = s := by simp [bfsStep, hexp, hlt]
      rw [hstep]
      exact h
  | some p =>
    rcases p with ⟨u, d, rem⟩
    have hspec := h.expanding_spec
    rw [hexp] at hspec
    obtain ⟨hqpos, hqu, ⟨eu, heu, heud⟩, ⟨done, hdone⟩, hdepth_le⟩ := hspec
    cases rem with
    | nil =>
      have hstep : bfsStep G s = { s with expanding := none, steps := s.steps + 1 } := by
        simp [bfsStep, hexp]
      rw [hstep]
      refine
        { qHead_le_qTail := h.qHead_le_qTail
          qTail_pos := h.qTail_pos
          qArr_zero := h.qArr_zero
          qArr_inj := h.qArr_inj
          visited_iff_in_queue := h.visited_iff_in_queue
          visited_source := h.visited_source
          visited_dist := h.visited_dist
          qArr_mono := h.qArr_mono
          expanding_spec := ?_
          finished_complete := ?_
          expanding_done_complete := fun _ _ _ _ h' ↦ by cases h'
          preds_nodup := h.preds_nodup
          preds_nonempty := h.preds_nonempty
          preds_sound := ?_
          steps_eq := ?_ }
      · intro hlt j hj eHead ej heHead hej
        have hle1 : ej.depth ≤ d + 1 := hdepth_le j hj ej hej
        have hle2 : d ≤ eHead.depth := by
          have := h.qArr_mono (s.qHead - 1) s.qHead (by omega) hlt eu eHead
            (by rw [hqu]; exact heu) heHead
          omega
        omega
      · intro k hk w hw
        have hk' : k < s.qHead := by simpa [finishedCount] using hk
        by_cases hkl : k < s.qHead - 1
        · exact h.finished_complete k (by simp [finishedCount, hexp, hkl]) w hw
        · have hkEq : k = s.qHead - 1 := by omega
          subst hkEq
          rw [hqu] at hw ⊢
          have hw_done : w ∈ done := by simpa [hdone] using hw
          obtain ⟨ew, hew, hpred⟩ := h.expanding_done_complete u d [] done hexp hdone w hw_done
          refine ⟨ew, hew, fun ek hek hdep ↦ ?_⟩
          rw [heu, Option.some.injEq] at hek
          subst hek
          exact hpred (heud ▸ hdep)
      · intro w ew hw p hp
        obtain ⟨hadj, hpred, k, hk, hkq, _⟩ := h.preds_sound w ew hw p hp
        exact ⟨hadj, hpred, k, hk, hkq, fun _ _ _ _ h' ↦ by cases h'⟩
      · have hst := h.steps_eq
        simp only [finishedCount, scannedEdges, hexp, Option.isSome_some, Option.isSome_none,
          Bool.false_eq_true, ↓reduceIte, List.length_nil, Nat.sub_zero, Nat.add_zero] at hst ⊢
        have hsum :
            ∑ i ∈ Finset.range s.qHead, (G.adj (s.qArr i)).length =
              (∑ i ∈ Finset.range (s.qHead - 1), (G.adj (s.qArr i)).length) + (G.adj u).length := by
          have hq : s.qHead = (s.qHead - 1) + 1 := by omega
          conv_lhs => rw [hq, Finset.sum_range_succ, hqu]
        rw [hsum]
        omega
    | cons w rem' =>
      have hw_adj : G.toDigraph.Adj u w := by
        rw [AdjGraph.toDigraph_adj, hdone]
        simp
      have hdone' : G.adj u = (done ++ [w]) ++ rem' := by simpa [List.append_assoc] using hdone
      have hw_not_done : w ∉ done := by
        have hnd : (done ++ w :: rem').Nodup := hdone ▸ G.nodup u
        intro hmem
        rw [List.nodup_append] at hnd
        exact hnd.2.2 w hmem w (List.mem_cons_self ..) rfl
      have hrem_lt : rem'.length < (G.adj u).length := by
        have := congrArg List.length hdone
        simp only [List.length_append, List.length_cons] at this
        omega
      cases hvw : s.visited w with
      | none =>
        have hstep : bfsStep G s =
            { qArr := Function.update s.qArr s.qTail w
              qHead := s.qHead
              qTail := s.qTail + 1
              visited := Function.update s.visited w (some ⟨d + 1, [u]⟩)
              expanding := some (u, d, rem')
              steps := s.steps + 1 } := by
          simp [bfsStep, hexp, hvw]
        rw [hstep]
        have hw_ne_v : w ≠ v := by
          intro hEq
          subst hEq
          rw [h.visited_source] at hvw
          cases hvw
        have hw_not_in_q : ∀ i < s.qTail, s.qArr i ≠ w := by
          intro i hi hEq
          have hsome : (s.visited w).isSome :=
            (h.visited_iff_in_queue w).mpr ⟨i, hi, hEq⟩
          simp [hvw] at hsome
        have hdist_u : HasShortestGDist G.toDigraph v u d := heud ▸ h.visited_dist u eu heu
        have hdist_w : HasShortestGDist G.toDigraph v w (d + 1) := by
          rw [hasShortestGDist_iff]
          refine ⟨?_, ?_⟩
          · obtain ⟨pu, hpu⟩ := hdist_u.exists_path
            exact ⟨pu.snoc hw_adj, by simp [hpu]⟩
          · intro pw
            by_contra hlt_pw
            push Not at hlt_pw
            obtain ⟨x, y, px, hxvis, hyvis, hxy, hpx_lt⟩ :=
              exists_frontier_edge (vis := fun z ↦ (s.visited z).isSome) pw
                (by simp [h.visited_source]) (by simp [hvw])
            obtain ⟨ex, hex⟩ := Option.isSome_iff_exists.mp hxvis
            obtain ⟨kx, hkx_lt, hkx_eq⟩ := (h.visited_iff_in_queue x).mp hxvis
            have hdx_le : ex.depth ≤ px.length := (h.visited_dist x ex hex).le_length px
            have hdx_lt_d : ex.depth < d := by omega
            have hkx_lt_pred : kx < s.qHead - 1 := by
              by_contra hge
              push Not at hge
              have hmono := h.qArr_mono (s.qHead - 1) kx hge hkx_lt eu ex
                (by rw [hqu]; exact heu) (by rw [hkx_eq]; exact hex)
              omega
            have hy_adj : y ∈ G.adj (s.qArr kx) := by
              rw [hkx_eq]
              exact (AdjGraph.toDigraph_adj G x y).mp hxy
            obtain ⟨ey, hey, _⟩ :=
              h.finished_complete kx (by simp [finishedCount, hexp, hkx_lt_pred]) y hy_adj
            exact hyvis (by simp [hey])
        have hqArr_upd_lt : ∀ i < s.qTail, Function.update s.qArr s.qTail w i = s.qArr i := by
          intro i hi
          exact Function.update_of_ne (ne_of_lt hi) w s.qArr
        have hvis_upd_ne : ∀ x, x ≠ w →
            Function.update s.visited w (some ⟨d + 1, [u]⟩) x = s.visited x := by
          intro x hx
          exact Function.update_of_ne hx _ s.visited
        refine
          { qHead_le_qTail := by dsimp only; have := h.qHead_le_qTail; omega
            qTail_pos := by dsimp only; omega
            qArr_zero := by dsimp only; rw [hqArr_upd_lt 0 h.qTail_pos, h.qArr_zero]
            qArr_inj := ?_
            visited_iff_in_queue := ?_
            visited_source := by dsimp only; rw [hvis_upd_ne v hw_ne_v.symm, h.visited_source]
            visited_dist := ?_
            qArr_mono := ?_
            expanding_spec := ?_
            finished_complete := ?_
            expanding_done_complete := ?_
            preds_nodup := ?_
            preds_nonempty := ?_
            preds_sound := ?_
            steps_eq := ?_ }
        · intro i j hi hj hij
          dsimp only at hi hj hij
          by_cases hi' : i < s.qTail <;> by_cases hj' : j < s.qTail
          · rw [hqArr_upd_lt i hi', hqArr_upd_lt j hj'] at hij
            exact h.qArr_inj i j hi' hj' hij
          · have hjEq : j = s.qTail := by omega
            subst hjEq
            rw [hqArr_upd_lt i hi', Function.update_self] at hij
            exact absurd hij (hw_not_in_q i hi')
          · have hiEq : i = s.qTail := by omega
            subst hiEq
            rw [Function.update_self, hqArr_upd_lt j hj'] at hij
            exact absurd hij.symm (hw_not_in_q j hj')
          · omega
        · intro x
          dsimp only
          by_cases hxw : x = w
          · subst hxw
            simp only [Function.update_self, Option.isSome_some, true_iff]
            exact ⟨s.qTail, by omega, Function.update_self ..⟩
          · rw [hvis_upd_ne x hxw, h.visited_iff_in_queue x]
            constructor
            · rintro ⟨i, hi, hiEq⟩
              exact ⟨i, by omega, by rw [hqArr_upd_lt i hi, hiEq]⟩
            · rintro ⟨i, hi, hiEq⟩
              by_cases hi' : i < s.qTail
              · rw [hqArr_upd_lt i hi'] at hiEq
                exact ⟨i, hi', hiEq⟩
              · have hiEq' : i = s.qTail := by omega
                subst hiEq'
                rw [Function.update_self] at hiEq
                exact absurd hiEq.symm hxw
        · intro x ex hex
          dsimp only at hex
          by_cases hxw : x = w
          · subst hxw
            rw [Function.update_self, Option.some.injEq] at hex
            subst hex
            exact hdist_w
          · rw [hvis_upd_ne x hxw] at hex
            exact h.visited_dist x ex hex
        · intro i j hij hj ei ej hei hej
          dsimp only at hj hei hej
          by_cases hj' : j < s.qTail
          · have hi' : i < s.qTail := by omega
            rw [hqArr_upd_lt i hi', hvis_upd_ne _ (hw_not_in_q i hi')] at hei
            rw [hqArr_upd_lt j hj', hvis_upd_ne _ (hw_not_in_q j hj')] at hej
            exact h.qArr_mono i j hij hj' ei ej hei hej
          · have hjEq : j = s.qTail := by omega
            subst hjEq
            rw [Function.update_self, Function.update_self, Option.some.injEq] at hej
            subst hej
            by_cases hi' : i < s.qTail
            · rw [hqArr_upd_lt i hi', hvis_upd_ne _ (hw_not_in_q i hi')] at hei
              exact hdepth_le i hi' ei hei
            · have hiEq : i = s.qTail := by omega
              subst hiEq
              rw [Function.update_self, Function.update_self, Option.some.injEq] at hei
              subst hei
              exact le_rfl
        · dsimp only
          have hu_ne_w : u ≠ w := by
            intro hEq
            subst hEq
            rw [hvw] at heu
            cases heu
          refine ⟨hqpos, ?_, ⟨eu, ?_, heud⟩, ⟨done ++ [w], hdone'⟩, ?_⟩
          · rw [hqArr_upd_lt (s.qHead - 1) (by have := h.qHead_le_qTail; omega), hqu]
          · rw [hvis_upd_ne u hu_ne_w, heu]
          · intro j hj ej hej
            by_cases hj' : j < s.qTail
            · rw [hqArr_upd_lt j hj', hvis_upd_ne _ (hw_not_in_q j hj')] at hej
              exact hdepth_le j hj' ej hej
            · have hjEq : j = s.qTail := by omega
              subst hjEq
              rw [Function.update_self, Function.update_self, Option.some.injEq] at hej
              subst hej
              exact le_rfl
        · intro k hk y hy
          dsimp only at hk hy ⊢
          have hk' : k < finishedCount s := by simpa [finishedCount, hexp] using hk
          have hk_lt : k < s.qTail := by
            have := h.qHead_le_qTail
            simp only [finishedCount, hexp, Option.isSome_some, ↓reduceIte] at hk'
            omega
          rw [hqArr_upd_lt k hk_lt] at hy ⊢
          obtain ⟨ey, hey, hpred⟩ := h.finished_complete k hk' y hy
          have hy_ne_w : y ≠ w := by
            intro hEq; subst hEq; rw [hvw] at hey; cases hey
          refine ⟨ey, by rw [hvis_upd_ne y hy_ne_w, hey], fun ek hek hdep ↦ ?_⟩
          rw [hvis_upd_ne _ (hw_not_in_q k hk_lt)] at hek
          exact hpred ek hek hdep
        · intro u' d' rem'' done'' hEq hdone'' y hy
          dsimp only at hEq ⊢
          cases hEq
          have hdone_eq : done'' = done ++ [w] :=
            List.append_cancel_right (hdone''.symm.trans hdone')
          subst hdone_eq
          simp only [List.mem_append, List.mem_singleton] at hy
          rcases hy with hy_done | rfl
          · obtain ⟨ey, hey, hpred⟩ :=
              h.expanding_done_complete u d (w :: rem') done hexp hdone y hy_done
            have hy_ne_w : y ≠ w := by
              intro hEq; subst hEq; rw [hvw] at hey; cases hey
            exact ⟨ey, by rw [hvis_upd_ne y hy_ne_w, hey], hpred⟩
          · exact ⟨⟨d + 1, [u]⟩, Function.update_self .., fun _ ↦ List.mem_cons_self ..⟩
        · intro x ex hex
          dsimp only at hex
          by_cases hxw : x = w
          · subst hxw
            rw [Function.update_self, Option.some.injEq] at hex
            subst hex
            exact List.nodup_singleton u
          · rw [hvis_upd_ne x hxw] at hex
            exact h.preds_nodup x ex hex
        · intro x ex hex hpos
          dsimp only at hex
          by_cases hxw : x = w
          · subst hxw
            rw [Function.update_self, Option.some.injEq] at hex
            subst hex
            exact List.cons_ne_nil u []
          · rw [hvis_upd_ne x hxw] at hex
            exact h.preds_nonempty x ex hex hpos
        · intro x ex hex q hq
          dsimp only at hex ⊢
          by_cases hxw : x = w
          · subst hxw
            rw [Function.update_self, Option.some.injEq] at hex
            subst hex
            simp only [List.mem_singleton] at hq
            subst hq
            have hu_ne_w : q ≠ x := by
              intro hEq; subst hEq; rw [hvw] at heu; cases heu
            refine ⟨hw_adj, ⟨eu, by rw [hvis_upd_ne q hu_ne_w, heu], by dsimp only; omega⟩,
              s.qHead - 1, by omega, ?_, ?_⟩
            · rw [hqArr_upd_lt (s.qHead - 1) (by have := h.qHead_le_qTail; omega), hqu]
            · intro u' d' rem'' done'' hEq _ hdone''
              cases hEq
              have hdone_eq : done'' = done ++ [x] :=
                List.append_cancel_right (hdone''.symm.trans hdone')
              subst hdone_eq
              simp
          · rw [hvis_upd_ne x hxw] at hex
            obtain ⟨hadj, ⟨ep, hep, hdep⟩, k, hk, hkq, hdone_mem⟩ :=
              h.preds_sound x ex hex q hq
            have hq_ne_w : q ≠ w := by
              intro hEq; subst hEq; rw [hvw] at hep; cases hep
            have hk_lt : k < s.qTail := by have := h.qHead_le_qTail; omega
            refine ⟨hadj, ⟨ep, by rw [hvis_upd_ne q hq_ne_w, hep], hdep⟩, k, hk,
              by rw [hqArr_upd_lt k hk_lt, hkq], ?_⟩
            intro u' d' rem'' done'' hEq hkEq hdone''
            cases hEq
            have hdone_eq : done'' = done ++ [w] :=
              List.append_cancel_right (hdone''.symm.trans hdone')
            subst hdone_eq
            exact List.mem_append_left [w] (hdone_mem u d (w :: rem') done hexp hkEq hdone)
        · dsimp only
          have hst := h.steps_eq
          simp only [finishedCount, scannedEdges, hexp, Option.isSome_some, ↓reduceIte,
            List.length_cons] at hst ⊢
          have hsum_eq :
              ∑ i ∈ Finset.range (s.qHead - 1),
                  (G.adj (Function.update s.qArr s.qTail w i)).length =
                ∑ i ∈ Finset.range (s.qHead - 1), (G.adj (s.qArr i)).length := by
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            have hi_lt : i < s.qTail := by
              have := Finset.mem_range.mp hi
              have := h.qHead_le_qTail
              omega
            rw [hqArr_upd_lt i hi_lt]
          rw [hsum_eq]
          omega
      | some ew =>
        let vis' :=
          if ew.depth = d + 1 then
            Function.update s.visited w (some ⟨ew.depth, u :: ew.preds⟩)
          else
            s.visited
        have hstep : bfsStep G s =
            { s with
              visited := vis'
              expanding := some (u, d, rem')
              steps := s.steps + 1 } := by
          simp [bfsStep, hexp, hvw, vis']
        rw [hstep]
        have hvis'_isSome : ∀ x, (vis' x).isSome ↔ (s.visited x).isSome := by
          intro x
          dsimp only [vis']
          split_ifs
          · by_cases hxw : x = w
            · subst hxw; simp [hvw]
            · simp [Function.update_of_ne hxw]
          · rfl
        have hvis'_depth : ∀ x ex', vis' x = some ex' →
            ∃ ex, s.visited x = some ex ∧ ex'.depth = ex.depth ∧
              (∀ p ∈ ex.preds, p ∈ ex'.preds) ∧
              (∀ p ∈ ex'.preds, p ∈ ex.preds ∨ (x = w ∧ ew.depth = d + 1 ∧ p = u)) := by
          intro x ex' hex'
          dsimp only [vis'] at hex'
          split_ifs at hex' with hdep
          · by_cases hxw : x = w
            · subst hxw
              rw [Function.update_self, Option.some.injEq] at hex'
              subst hex'
              exact ⟨ew, hvw, rfl, fun p hp ↦ List.mem_cons_of_mem u hp, fun p hp ↦ by
                simp only [List.mem_cons] at hp
                rcases hp with rfl | hp
                · exact Or.inr ⟨rfl, hdep, rfl⟩
                · exact Or.inl hp⟩
            · rw [Function.update_of_ne hxw] at hex'
              exact ⟨ex', hex', rfl, fun _ hp ↦ hp, fun _ hp ↦ Or.inl hp⟩
          · exact ⟨ex', hex', rfl, fun _ hp ↦ hp, fun _ hp ↦ Or.inl hp⟩
        have hvis'_of_some : ∀ x ex, s.visited x = some ex →
            ∃ ex', vis' x = some ex' ∧ ex'.depth = ex.depth ∧
              (∀ p ∈ ex.preds, p ∈ ex'.preds) := by
          intro x ex hex
          obtain ⟨ex', hex'⟩ := Option.isSome_iff_exists.mp ((hvis'_isSome x).mpr (by simp [hex]))
          obtain ⟨ex₀, hex₀, hdep, hsub, _⟩ := hvis'_depth x ex' hex'
          rw [hex, Option.some.injEq] at hex₀
          subst hex₀
          exact ⟨ex', hex', hdep, hsub⟩
        have hu_not_in_ew_preds : u ∉ ew.preds := by
          intro hu_in
          obtain ⟨_, _, k, hk, hkq, hdone_mem⟩ := h.preds_sound w ew hvw u hu_in
          have hk_eq : k = s.qHead - 1 :=
            h.qArr_inj k (s.qHead - 1) (by have := h.qHead_le_qTail; omega)
              (by have := h.qHead_le_qTail; omega) (hkq.trans hqu.symm)
          exact hw_not_done (hdone_mem u d (w :: rem') done hexp hk_eq hdone)
        refine
          { qHead_le_qTail := h.qHead_le_qTail
            qTail_pos := h.qTail_pos
            qArr_zero := h.qArr_zero
            qArr_inj := h.qArr_inj
            visited_iff_in_queue := fun x ↦ (hvis'_isSome x).trans (h.visited_iff_in_queue x)
            visited_source := ?_
            visited_dist := ?_
            qArr_mono := ?_
            expanding_spec := ?_
            finished_complete := ?_
            expanding_done_complete := ?_
            preds_nodup := ?_
            preds_nonempty := ?_
            preds_sound := ?_
            steps_eq := ?_ }
        · dsimp only [vis']
          split_ifs with hdep
          · have hv_ne_w : v ≠ w := by
              intro hEq; subst hEq
              rw [h.visited_source, Option.some.injEq] at hvw
              subst hvw
              simp at hdep
            rw [Function.update_of_ne hv_ne_w, h.visited_source]
          · exact h.visited_source
        · intro x ex' hex'
          obtain ⟨ex, hex, hdep, _, _⟩ := hvis'_depth x ex' hex'
          rw [hdep]
          exact h.visited_dist x ex hex
        · intro i j hij hj ei' ej' hei' hej'
          obtain ⟨ei, hei, hdi, _, _⟩ := hvis'_depth _ ei' hei'
          obtain ⟨ej, hej, hdj, _, _⟩ := hvis'_depth _ ej' hej'
          rw [hdi, hdj]
          exact h.qArr_mono i j hij hj ei ej hei hej
        · obtain ⟨eu', heu', hdu', _⟩ := hvis'_of_some u eu heu
          refine ⟨hqpos, hqu, ⟨eu', heu', hdu'.trans heud⟩, ⟨done ++ [w], hdone'⟩, ?_⟩
          intro j hj ej' hej'
          obtain ⟨ej, hej, hdj, _, _⟩ := hvis'_depth _ ej' hej'
          rw [hdj]
          exact hdepth_le j hj ej hej
        · intro k hk y hy
          have hk' : k < finishedCount s := by simpa [finishedCount, hexp] using hk
          obtain ⟨ey, hey, hpred⟩ := h.finished_complete k hk' y hy
          obtain ⟨ey', hey', hdy', hsub⟩ := hvis'_of_some y ey hey
          refine ⟨ey', hey', fun ek' hek' hdep ↦ ?_⟩
          obtain ⟨ek, hek, hdk, _, _⟩ := hvis'_depth _ ek' hek'
          exact hsub _ (hpred ek hek (by omega))
        · intro u' d' rem'' done'' hEq hdone'' y hy
          cases hEq
          have hdone_eq : done'' = done ++ [w] :=
            List.append_cancel_right (hdone''.symm.trans hdone')
          subst hdone_eq
          simp only [List.mem_append, List.mem_singleton] at hy
          rcases hy with hy_done | rfl
          · obtain ⟨ey, hey, hpred⟩ :=
              h.expanding_done_complete u d (w :: rem') done hexp hdone y hy_done
            obtain ⟨ey', hey', hdy', hsub⟩ := hvis'_of_some y ey hey
            exact ⟨ey', hey', fun hdep ↦ hsub _ (hpred (by omega))⟩
          · by_cases hdep : ew.depth = d + 1
            · refine ⟨⟨ew.depth, u :: ew.preds⟩, ?_, fun _ ↦ List.mem_cons_self ..⟩
              simp [vis', hdep]
            · refine ⟨ew, ?_, fun hEq' ↦ absurd hEq' hdep⟩
              simp [vis', hdep, hvw]
        · intro x ex' hex'
          dsimp only [vis'] at hex'
          split_ifs at hex' with hdep
          · by_cases hxw : x = w
            · subst hxw
              rw [Function.update_self, Option.some.injEq] at hex'
              subst hex'
              exact List.nodup_cons.mpr ⟨hu_not_in_ew_preds, h.preds_nodup x ew hvw⟩
            · rw [Function.update_of_ne hxw] at hex'
              exact h.preds_nodup x ex' hex'
          · exact h.preds_nodup x ex' hex'
        · intro x ex' hex' hpos
          dsimp only [vis'] at hex'
          split_ifs at hex' with hdep
          · by_cases hxw : x = w
            · subst hxw
              rw [Function.update_self, Option.some.injEq] at hex'
              subst hex'
              exact List.cons_ne_nil u ew.preds
            · rw [Function.update_of_ne hxw] at hex'
              exact h.preds_nonempty x ex' hex' hpos
          · exact h.preds_nonempty x ex' hex' hpos
        · intro x ex' hex' q hq
          obtain ⟨ex, hex, hdx, _, hcase⟩ := hvis'_depth x ex' hex'
          rcases hcase q hq with hq_old | ⟨rfl, hdep, rfl⟩
          · obtain ⟨hadj, ⟨ep, hep, hdp⟩, k, hk, hkq, hdone_mem⟩ :=
              h.preds_sound x ex hex q hq_old
            obtain ⟨ep', hep', hdp', _⟩ := hvis'_of_some q ep hep
            refine ⟨hadj, ⟨ep', hep', by omega⟩, k, hk, hkq, ?_⟩
            intro u' d' rem'' done'' hEq hkEq hdone''
            cases hEq
            have hdone_eq : done'' = done ++ [w] :=
              List.append_cancel_right (hdone''.symm.trans hdone')
            subst hdone_eq
            exact List.mem_append_left [w] (hdone_mem u d (w :: rem') done hexp hkEq hdone)
          · dsimp only
            obtain ⟨eu', heu', hdu', _⟩ := hvis'_of_some q eu heu
            rw [hvw, Option.some.injEq] at hex
            subst hex
            refine ⟨hw_adj, ⟨eu', heu', by omega⟩, s.qHead - 1, by omega, hqu, ?_⟩
            intro u' d' rem'' done'' hEq _ hdone''
            cases hEq
            have hdone_eq : done'' = done ++ [x] :=
              List.append_cancel_right (hdone''.symm.trans hdone')
            subst hdone_eq
            simp
        · dsimp only
          have hst := h.steps_eq
          simp only [finishedCount, scannedEdges, hexp, Option.isSome_some, ↓reduceIte,
            List.length_cons] at hst ⊢
          omega

private theorem bfsInv_steps_inc_of_not_halted {V : Type*} [Fintype V] [DecidableEq V]
    {G : AdjGraph V} {v : V} {s : BfsState V} (hinv : BfsInv G v s) (h : ¬ s.Halted) :
    (bfsStep G s).steps = s.steps + 1 := by
  rw [BfsState.halted_iff] at h
  cases hexp : s.expanding with
  | none =>
    simp only [hexp, true_and] at h
    have hlt : s.qHead < s.qTail := lt_of_le_of_ne hinv.qHead_le_qTail h
    simp [bfsStep, hexp, hlt]
  | some p =>
    rcases p with ⟨u, d, rem⟩
    cases rem with
    | nil => simp [bfsStep, hexp]
    | cons w rem' =>
      cases hvw : s.visited w <;> simp [bfsStep, hexp, hvw]

private theorem bfsStep_of_halted {V : Type*} [DecidableEq V] {G : AdjGraph V} {s : BfsState V}
    (h : s.Halted) : bfsStep G s = s := by
  rw [BfsState.halted_iff] at h
  rcases h with ⟨hexp, hq⟩
  simp [bfsStep, hexp, hq]

private theorem bfsInv_iterate {V : Type*} [Fintype V] [DecidableEq V]
    (G : AdjGraph V) (v : V) (n : ℕ) :
    BfsInv G v ((bfsStep G)^[n] (bfsInit v)) := by
  induction n with
  | zero => exact bfsInv_init G v
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact bfsInv_step ih

private theorem bfsInv_halted_at_budget {V : Type*} [Fintype V] [DecidableEq V]
    (G : AdjGraph V) (v : V) : (bfsRun G v).Halted := by
  by_contra hnh
  have hsteps_ge : ∀ n ≤ bfsBudget G,
      ¬ ((bfsStep G)^[n] (bfsInit v)).Halted →
        ((bfsStep G)^[n] (bfsInit v)).steps = Fintype.card V + 1 + n := by
    intro n
    induction n with
    | zero =>
      intro _ _
      simp [bfsInit]
    | succ k ih =>
      intro hle hnk
      have hprev : ¬ ((bfsStep G)^[k] (bfsInit v)).Halted := by
        intro hhalt
        apply hnk
        rw [Function.iterate_succ_apply', bfsStep_of_halted hhalt]
        exact hhalt
      have hih := ih (by omega) hprev
      rw [Function.iterate_succ_apply',
        bfsInv_steps_inc_of_not_halted (bfsInv_iterate G v k) hprev, hih]
      omega
  have hnh' : ¬ ((bfsStep G)^[bfsBudget G] (bfsInit v)).Halted := hnh
  have hval := hsteps_ge (bfsBudget G) le_rfl hnh'
  have hinc := bfsInv_steps_inc_of_not_halted (bfsInv_iterate G v (bfsBudget G)) hnh'
  have hle' := bfsInv_steps_le (bfsInv_step (bfsInv_iterate G v (bfsBudget G)))
  have hbud : bfsBudget G = 2 * Fintype.card V + G.edgeCount := rfl
  omega

/-- Step-count bound for Algorithm 2's BFS preprocessing phase: `≤ 3 |V| + |E| + 1`. -/
theorem bfsRun_steps_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : AdjGraph V) (v : V) :
    (bfsRun G v).steps ≤ 3 * Fintype.card V + G.edgeCount + 1 :=
  bfsInv_steps_le (bfsInv_iterate G v (bfsBudget G))

/-- Algorithm 2's BFS halts within the `2 |V| + |E|` iteration budget. -/
theorem bfsRun_halted {V : Type*} [Fintype V] [DecidableEq V]
    (G : AdjGraph V) (v : V) : (bfsRun G v).Halted :=
  bfsInv_halted_at_budget G v

/-- A vertex `w` is visited by `bfsRun G v` iff it is reachable from `v` in `G`. -/
theorem bfsRun_visited_iff_reachable {V : Type*} [Fintype V] [DecidableEq V]
    (G : AdjGraph V) (v w : V) :
    ((bfsRun G v).visited w).isSome ↔ GReachable G.toDigraph v w := by
  have hinv : BfsInv G v (bfsRun G v) := bfsInv_iterate G v (bfsBudget G)
  have hhalt := BfsState.halted_iff.mp (bfsInv_halted_at_budget G v)
  rw [gReachable_iff]
  constructor
  · intro hsome
    obtain ⟨ew, hew⟩ := Option.isSome_iff_exists.mp hsome
    obtain ⟨p, _⟩ := (hinv.visited_dist w ew hew).exists_path
    exact ⟨p⟩
  · rintro ⟨p⟩
    suffices ∀ {a b : V}, GPath G.toDigraph a b →
        ((bfsRun G v).visited a).isSome → ((bfsRun G v).visited b).isSome from
      this p (by simp [hinv.visited_source])
    intro a b pab ha
    induction pab with
    | nil _ => exact ha
    | @cons x y z hxy q' ih' =>
      apply ih'
      obtain ⟨k, hk, hkx⟩ := (hinv.visited_iff_in_queue x).mp ha
      have hfin : finishedCount (bfsRun G v) = (bfsRun G v).qTail := by
        simp [finishedCount, hhalt.1, hhalt.2]
      have hy_adj : y ∈ G.adj ((bfsRun G v).qArr k) := by
        rw [hkx]
        exact (AdjGraph.toDigraph_adj G x y).mp hxy
      obtain ⟨ey, hey, _⟩ := hinv.finished_complete k (hfin ▸ hk) y hy_adj
      simp [hey]

/-- Every visited entry of `bfsRun G v` records the exact shortest-path distance from `v`. -/
theorem bfsRun_dist {V : Type*} [Fintype V] [DecidableEq V]
    (G : AdjGraph V) (v w : V) (ew : BfsEntry V) (h : (bfsRun G v).visited w = some ew) :
    HasShortestGDist G.toDigraph v w ew.depth :=
  (bfsInv_iterate G v (bfsBudget G)).visited_dist w ew h

/-- The source vertex `v` is visited at depth `0` with empty predecessor list. -/
theorem bfsRun_visited_source {V : Type*} [Fintype V] [DecidableEq V]
    (G : AdjGraph V) (v : V) : (bfsRun G v).visited v = some ⟨0, []⟩ :=
  (bfsInv_iterate G v (bfsBudget G)).visited_source

/-- Every predecessor list built by `bfsRun G v` has no duplicates. -/
theorem bfsRun_preds_nodup {V : Type*} [Fintype V] [DecidableEq V]
    (G : AdjGraph V) (v w : V) (ew : BfsEntry V) (h : (bfsRun G v).visited w = some ew) :
    ew.preds.Nodup :=
  (bfsInv_iterate G v (bfsBudget G)).preds_nodup w ew h

/-- Exact characterization of `prevList` built by Algorithm 2: `p ∈ ew.preds` iff
`(p, w) ∈ E` and `dist(v, p) = dist(v, w) - 1` (with `dist(v, w) > 0`). -/
theorem bfsRun_mem_preds_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : AdjGraph V) (v w : V) (ew : BfsEntry V) (h : (bfsRun G v).visited w = some ew)
    (p : V) :
    p ∈ ew.preds ↔
      G.toDigraph.Adj p w ∧ 0 < ew.depth ∧ HasShortestGDist G.toDigraph v p (ew.depth - 1) := by
  have hinv : BfsInv G v (bfsRun G v) := bfsInv_iterate G v (bfsBudget G)
  have hhalt := BfsState.halted_iff.mp (bfsInv_halted_at_budget G v)
  constructor
  · intro hp
    obtain ⟨hadj, ⟨ep, hep, hdep⟩, _⟩ := hinv.preds_sound w ew h p hp
    have hdist_p := hinv.visited_dist p ep hep
    refine ⟨hadj, by omega, ?_⟩
    have : ep.depth = ew.depth - 1 := by omega
    exact this ▸ hdist_p
  · rintro ⟨hadj, hpos, hdist_p⟩
    obtain ⟨pp, _⟩ := hdist_p.exists_path
    have hp_vis : ((bfsRun G v).visited p).isSome :=
      (bfsRun_visited_iff_reachable G v p).mpr (gReachable_iff.mpr ⟨pp⟩)
    obtain ⟨ep, hep⟩ := Option.isSome_iff_exists.mp hp_vis
    obtain ⟨k, hk, hkp⟩ := (hinv.visited_iff_in_queue p).mp hp_vis
    have hfin : finishedCount (bfsRun G v) = (bfsRun G v).qTail := by
      simp [finishedCount, hhalt.1, hhalt.2]
    have hw_adj : w ∈ G.adj ((bfsRun G v).qArr k) := by
      rw [hkp]
      exact (AdjGraph.toDigraph_adj G p w).mp hadj
    obtain ⟨ew', hew', hcomp⟩ := hinv.finished_complete k (hfin ▸ hk) w hw_adj
    rw [h, Option.some.injEq] at hew'
    subst hew'
    have hdp_eq : ep.depth = ew.depth - 1 :=
      hasShortestGDist_unique (hinv.visited_dist p ep hep) hdist_p
    have hmem := hcomp ep (by rw [hkp]; exact hep) (by omega)
    rwa [hkp] at hmem

/-- `bfsReachedList (bfsRun G v)` has no duplicate vertices. -/
theorem bfsRun_reachedList_nodup {V : Type*} [Fintype V] [DecidableEq V]
    (G : AdjGraph V) (v : V) : (bfsReachedList (bfsRun G v)).Nodup := by
  have hinv : BfsInv G v (bfsRun G v) := bfsInv_iterate G v (bfsBudget G)
  unfold bfsReachedList
  rw [List.nodup_map_iff_inj_on List.nodup_range]
  intro i hi j hj hij
  rw [List.mem_range] at hi hj
  exact hinv.qArr_inj i j hi hj hij

/-- `bfsReachedList (bfsRun G v)` contains precisely the vertices reachable from `v`. -/
theorem bfsRun_mem_reachedList_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : AdjGraph V) (v w : V) :
    w ∈ bfsReachedList (bfsRun G v) ↔ GReachable G.toDigraph v w := by
  have hinv : BfsInv G v (bfsRun G v) := bfsInv_iterate G v (bfsBudget G)
  rw [← bfsRun_visited_iff_reachable, hinv.visited_iff_in_queue]
  simp [bfsReachedList]

/-- **Early-output finalization** (`main.tex:220-222`, `main.tex:247`): at the moment a vertex
`u = s.qArr s.qHead` is popped from `Open` at step `t`, every vertex `x` at distance `≤ dist(v, u)`
is already visited with its exact final predecessor list `preds`, identical to the final DAG
of `bfsRun G v`. -/
theorem bfs_early_output_final {V : Type*} [Fintype V] [DecidableEq V]
    (G : AdjGraph V) (v : V) (t : ℕ) (hpop : ((bfsStep G)^[t] (bfsInit v)).expanding = none)
    (hlt : ((bfsStep G)^[t] (bfsInit v)).qHead < ((bfsStep G)^[t] (bfsInit v)).qTail)
    {d_u : ℕ} (hdu : HasShortestGDist G.toDigraph v
      (((bfsStep G)^[t] (bfsInit v)).qArr ((bfsStep G)^[t] (bfsInit v)).qHead) d_u)
    {x : V} {dx : ℕ} (hdx : HasShortestGDist G.toDigraph v x dx) (hle : dx ≤ d_u) :
    ∃ ex, ((bfsStep G)^[t] (bfsInit v)).visited x = some ex ∧
      ex.depth = dx ∧
      ex.preds.Nodup ∧
      ∀ p, p ∈ ex.preds ↔
        G.toDigraph.Adj p x ∧ 0 < dx ∧ HasShortestGDist G.toDigraph v p (dx - 1) := by
  set s := (bfsStep G)^[t] (bfsInit v)
  have hinv : BfsInv G v s := bfsInv_iterate G v t
  obtain ⟨eu, heu⟩ := bfsInv_visited_some_of_lt hinv hlt
  have hdu_eq : eu.depth = d_u := hasShortestGDist_unique (hinv.visited_dist _ eu heu) hdu
  have hvis_of_le : ∀ {y : V} {dy : ℕ}, HasShortestGDist G.toDigraph v y dy → dy ≤ d_u →
      (s.visited y).isSome := by
    intro y dy hdy hdy_le
    by_contra hnot
    obtain ⟨py, hpy⟩ := hdy.exists_path
    obtain ⟨a, b, pa, havis, hbvis, hab, hpa_lt⟩ :=
      exists_frontier_edge (vis := fun z ↦ (s.visited z).isSome) py
        (by simp [hinv.visited_source]) hnot
    obtain ⟨ea, hea⟩ := Option.isSome_iff_exists.mp havis
    obtain ⟨ka, hka_lt, hka_eq⟩ := (hinv.visited_iff_in_queue a).mp havis
    have hda_lt : ea.depth < d_u := by
      have := (hinv.visited_dist a ea hea).le_length pa
      omega
    have hka_lt_head : ka < s.qHead := by
      by_contra hge
      push Not at hge
      have hmono := hinv.qArr_mono s.qHead ka hge hka_lt eu ea heu (by rw [hka_eq]; exact hea)
      omega
    have hb_adj : b ∈ G.adj (s.qArr ka) := by
      rw [hka_eq]
      exact (AdjGraph.toDigraph_adj G a b).mp hab
    obtain ⟨eb, heb, _⟩ :=
      hinv.finished_complete ka (by simp [finishedCount, hpop, hka_lt_head]) b hb_adj
    exact hbvis (by simp [heb])
  have hx_vis : (s.visited x).isSome := hvis_of_le hdx hle
  obtain ⟨ex, hex⟩ := Option.isSome_iff_exists.mp hx_vis
  have hdx_eq : ex.depth = dx := hasShortestGDist_unique (hinv.visited_dist x ex hex) hdx
  refine ⟨ex, hex, hdx_eq, hinv.preds_nodup x ex hex, fun p ↦ ?_⟩
  constructor
  · intro hp
    obtain ⟨hadj, ⟨ep, hep, hdep⟩, _⟩ := hinv.preds_sound x ex hex p hp
    have hdist_p := hinv.visited_dist p ep hep
    refine ⟨hadj, by omega, ?_⟩
    have : ep.depth = dx - 1 := by omega
    exact this ▸ hdist_p
  · rintro ⟨hadj, hpos, hdist_p⟩
    have hp_vis : (s.visited p).isSome := hvis_of_le hdist_p (by omega)
    obtain ⟨ep, hep⟩ := Option.isSome_iff_exists.mp hp_vis
    obtain ⟨kp, hkp_lt, hkp_eq⟩ := (hinv.visited_iff_in_queue p).mp hp_vis
    have hdp_eq : ep.depth = dx - 1 := hasShortestGDist_unique (hinv.visited_dist p ep hep) hdist_p
    have hkp_lt_head : kp < s.qHead := by
      by_contra hge
      push Not at hge
      have hmono := hinv.qArr_mono s.qHead kp hge hkp_lt eu ep heu (by rw [hkp_eq]; exact hep)
      omega
    have hx_adj : x ∈ G.adj (s.qArr kp) := by
      rw [hkp_eq]
      exact (AdjGraph.toDigraph_adj G p x).mp hadj
    obtain ⟨ex', hex', hcomp⟩ :=
      hinv.finished_complete kp (by simp [finishedCount, hpop, hkp_lt_head]) x hx_adj
    rw [hex, Option.some.injEq] at hex'
    subst hex'
    have hmem := hcomp ep (by rw [hkp_eq]; exact hep) (by omega)
    rwa [hkp_eq] at hmem

/-! ## 2. Algorithm 1: Single Shortest Path BFS (`alg:bfs`, `main.tex:157-181`) -/

/-- State of Algorithm 1 (`alg:bfs`), storing a single predecessor pointer `prev : Option V`
per visited vertex instead of `prevList`. -/
structure SingleBfsState (V : Type*) where
  /-- FIFO queue backing array (`Open`). -/
  qArr : ℕ → V
  /-- Queue head index. -/
  qHead : ℕ
  /-- Queue tail index. -/
  qTail : ℕ
  /-- Visited map storing `(depth, firstPredecessor)` for each visited vertex. -/
  visited : V → Option (ℕ × Option V)
  /-- Currently expanding `(node, depth, remainingNeighbours)`. -/
  expanding : Option (V × ℕ × List V)
  /-- Cumulative atomic RAM steps executed. -/
  steps : ℕ

/-- Initial state of Algorithm 1 on `(G, v)`. -/
def singleBfsInit {V : Type*} [Fintype V] [DecidableEq V] (v : V) : SingleBfsState V where
  qArr := fun _ ↦ v
  qHead := 0
  qTail := 1
  visited := fun u ↦ if u = v then some (0, none) else none
  expanding := none
  steps := Fintype.card V + 1

/-- One atomic RAM step of Algorithm 1 (`alg:bfs`). -/
def singleBfsStep {V : Type*} [DecidableEq V] (G : AdjGraph V) (s : SingleBfsState V) :
    SingleBfsState V :=
  match s.expanding with
  | none =>
    if s.qHead < s.qTail then
      let u := s.qArr s.qHead
      let d := match s.visited u with | some e => e.1 | none => 0
      { s with
        qHead := s.qHead + 1
        expanding := some (u, d, G.adj u)
        steps := s.steps + 1 }
    else
      s
  | some (_, _, []) =>
    { s with expanding := none, steps := s.steps + 1 }
  | some (u, d, w :: rem) =>
    match s.visited w with
    | none =>
      { qArr := Function.update s.qArr s.qTail w
        qHead := s.qHead
        qTail := s.qTail + 1
        visited := Function.update s.visited w (some (d + 1, some u))
        expanding := some (u, d, rem)
        steps := s.steps + 1 }
    | some _ =>
      { s with expanding := some (u, d, rem), steps := s.steps + 1 }

/-- Run Algorithm 1 to completion on `(G, v)`. -/
def singleBfsRun {V : Type*} [Fintype V] [DecidableEq V] (G : AdjGraph V) (v : V) :
    SingleBfsState V :=
  (singleBfsStep G)^[bfsBudget G] (singleBfsInit v)

/-- Reconstruct a single shortest path from `v` to `u` by following `prev` pointers
in `Visited` (`ReconstructPath`, `main.tex:170`, `main.tex:183`). -/
def reconstructSinglePath {V : Type*} (visited : V → Option (ℕ × Option V)) :
    ℕ → V → List V → List V
  | 0, u, acc => u :: acc
  | k + 1, u, acc =>
    match visited u with
    | some (_, some p) => reconstructSinglePath visited k p (u :: acc)
    | _ => u :: acc

private def projBfsState {V : Type*} (s : BfsState V) : SingleBfsState V where
  qArr := s.qArr
  qHead := s.qHead
  qTail := s.qTail
  visited := fun u ↦ (s.visited u).map fun e ↦ (e.depth, e.preds.getLast?)
  expanding := s.expanding
  steps := s.steps

private theorem projBfsState_init {V : Type*} [Fintype V] [DecidableEq V] (v : V) :
    projBfsState (bfsInit v) = singleBfsInit v := by
  unfold projBfsState bfsInit singleBfsInit
  congr 1
  funext u
  dsimp only
  split_ifs <;> rfl

private theorem projBfsState_step_of_inv {V : Type*} [Fintype V] [DecidableEq V]
    {G : AdjGraph V} {v : V} {s : BfsState V} (hinv : BfsInv G v s) :
    projBfsState (bfsStep G s) = singleBfsStep G (projBfsState s) := by
  cases hexp : s.expanding with
  | none =>
    by_cases hlt : s.qHead < s.qTail
    · cases hvu : s.visited (s.qArr s.qHead) <;>
        simp [projBfsState, bfsStep, singleBfsStep, hexp, hlt, hvu]
    · simp [projBfsState, bfsStep, singleBfsStep, hexp, hlt]
  | some p =>
    rcases p with ⟨u, d, rem⟩
    cases rem with
    | nil => simp [projBfsState, bfsStep, singleBfsStep, hexp]
    | cons w rem' =>
      cases hvw : s.visited w with
      | none =>
        simp only [projBfsState, bfsStep, singleBfsStep, hexp, hvw, Option.map_none]
        congr 1
        funext x
        by_cases hxw : x = w
        · subst hxw; simp
        · simp [Function.update_of_ne hxw]
      | some e =>
        simp only [projBfsState, bfsStep, singleBfsStep, hexp, hvw, Option.map_some]
        congr 1
        funext x
        split_ifs with hdep
        · by_cases hxw : x = w
          · subst hxw
            simp only [Function.update_self, Option.map_some, hvw]
            have hne : e.preds ≠ [] := hinv.preds_nonempty x e hvw (by omega)
            cases hps : e.preds with
            | nil => exact absurd hps hne
            | cons a as => simp [List.getLast?_cons_cons]
          · simp [Function.update_of_ne hxw]
        · rfl

private theorem projBfsState_iterate {V : Type*} [Fintype V] [DecidableEq V]
    (G : AdjGraph V) (v : V) (n : ℕ) :
    projBfsState ((bfsStep G)^[n] (bfsInit v)) = (singleBfsStep G)^[n] (singleBfsInit v) := by
  induction n with
  | zero => exact projBfsState_init v
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      projBfsState_step_of_inv (bfsInv_iterate G v k), ih]

/-- **Correctness and complexity of Algorithm 1 (`alg:bfs`, `main.tex:157-183`)**:
Algorithm 1 visits precisely the vertices reachable from `v`, runs in `≤ 3 |V| + |E| + 1` steps,
and `reconstructSinglePath` recovers a shortest path from `v` to every reachable vertex `w`. -/
theorem alg1_correct {V : Type*} [Fintype V] [DecidableEq V] (G : AdjGraph V) (v : V) :
    (singleBfsRun G v).steps ≤ 3 * Fintype.card V + G.edgeCount + 1 ∧
    (∀ w, ((singleBfsRun G v).visited w).isSome ↔ GReachable G.toDigraph v w) ∧
    (∀ w d prev, (singleBfsRun G v).visited w = some (d, prev) →
      ∃ p : GPath G.toDigraph v w, IsShortestGPath G.toDigraph p ∧ p.length = d ∧
        reconstructSinglePath (singleBfsRun G v).visited d w [] = p.nodes) := by
  have hsim : projBfsState (bfsRun G v) = singleBfsRun G v :=
    projBfsState_iterate G v (bfsBudget G)
  refine ⟨?_, ?_, ?_⟩
  · rw [← hsim]
    exact bfsRun_steps_le G v
  · intro w
    rw [← hsim]
    simpa [projBfsState] using bfsRun_visited_iff_reachable G v w
  · intro w d prev hw
    suffices ∀ (d : ℕ) (w : V) (prev : Option V) (acc : List V),
        (singleBfsRun G v).visited w = some (d, prev) →
        ∃ p : GPath G.toDigraph v w, IsShortestGPath G.toDigraph p ∧ p.length = d ∧
          reconstructSinglePath (singleBfsRun G v).visited d w acc = p.nodes ++ acc by
      obtain ⟨p, hsp, hlen, hrec⟩ := this d w prev [] hw
      exact ⟨p, hsp, hlen, by simpa using hrec⟩
    intro d
    induction d with
    | zero =>
      intro w prev acc hw
      rw [← hsim] at hw
      simp only [projBfsState, Option.map_eq_some_iff] at hw
      obtain ⟨ew, hew, hpair⟩ := hw
      have hdep0 : ew.depth = 0 := by simpa using congrArg Prod.fst hpair
      have hdist := bfsRun_dist G v w ew hew
      rw [hdep0, hasShortestGDist_zero_iff] at hdist
      subst hdist
      exact ⟨.nil w, isShortestGPath_iff.mpr fun _ ↦ by simp, GPath.length_nil w,
        by simp [reconstructSinglePath]⟩
    | succ k ih =>
      intro w prev acc hw
      have hw_copy := hw
      rw [← hsim] at hw
      simp only [projBfsState, Option.map_eq_some_iff] at hw
      obtain ⟨ew, hew, hpair⟩ := hw
      have hdep : ew.depth = k + 1 := by simpa using congrArg Prod.fst hpair
      have hprev_eq : ew.preds.getLast? = prev := by simpa using congrArg Prod.snd hpair
      have hne : ew.preds ≠ [] :=
        (bfsInv_iterate G v (bfsBudget G)).preds_nonempty w ew hew (by omega)
      obtain ⟨u, hu_last⟩ := Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr hne)
      have hu_mem : u ∈ ew.preds := List.mem_of_getLast? hu_last
      have hprev_some : prev = some u := hprev_eq.symm.trans hu_last
      obtain ⟨hadj, _, hdist_u⟩ := (bfsRun_mem_preds_iff G v w ew hew u).mp hu_mem
      have hdist_u' : HasShortestGDist G.toDigraph v u k := by simpa [hdep] using hdist_u
      obtain ⟨pu, _⟩ := hdist_u'.exists_path
      have hu_vis : ((bfsRun G v).visited u).isSome :=
        (bfsRun_visited_iff_reachable G v u).mpr (gReachable_iff.mpr ⟨pu⟩)
      obtain ⟨eu, heu⟩ := Option.isSome_iff_exists.mp hu_vis
      have hdu : eu.depth = k := hasShortestGDist_unique (bfsRun_dist G v u eu heu) hdist_u'
      have hu_single : (singleBfsRun G v).visited u = some (k, eu.preds.getLast?) := by
        rw [← hsim]
        simp [projBfsState, heu, hdu]
      obtain ⟨p, hsp, hlen, hrec⟩ := ih u eu.preds.getLast? (w :: acc) hu_single
      refine ⟨p.snoc hadj, isShortestGPath_snoc_of_dist hlen (hdep ▸ bfsRun_dist G v w ew hew) hadj,
        by simp [hlen], ?_⟩
      simp only [reconstructSinglePath, hw_copy, hprev_some, hrec, GPath.nodes_snoc,
        List.append_assoc, List.singleton_append]

end Papers.arxiv_2204_11137

end
