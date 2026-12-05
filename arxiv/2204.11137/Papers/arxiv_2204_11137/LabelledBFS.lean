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
# Edge-Labelled BFS, Single-Path Reconstruction, and Counting BFS

Generalizes `UnlabelledBFS.lean` to finite edge-labelled graphs (`GraphDB V α`), preserving
distinct parallel edges with different labels `(u, a, w) ∈ E`:

- `LBfsState`, `lBfsStep`, `lBfsRun`: concrete FIFO-queue BFS constructing the labelled
  shortest-path predecessor DAG `(depth, prevList : List (α × V), numPaths)` in at most
  `3 |V| + |E| + 1` atomic RAM steps.
- `lBfsRun_visited_iff_reachable`, `lBfsRun_dist`, `lBfsRun_preds_nodup`,
  `lBfsRun_mem_preds_iff`, `lBfsRun_numPaths_eq_sum`: exact DAG and path-count invariants.
- `lBfs_early_output_final`: early-output finalization property (`main.tex:400-403`,
  `main.tex:493-495`).
- `LSingleBfsState`, `lSingleBfsRun`, `reconstructSingleLPath`, `lSingleBfs_correct`: single
  shortest labelled path BFS (engine for Algorithm 3, `alg:search`).
- `LCountBfsState`, `lCountBfsRun`, `lCountBfs_correct`: counting BFS storing only
  `(depth, numPaths)` without `prevList` (engine for Algorithm 5, `alg:count`).
-/

public section

namespace Papers.arxiv_2204_11137

/-! ## 1. Concrete Edge-Labelled FIFO-Queue BFS DAG Builder -/

/-- Entry stored in `Visited` for a discovered vertex `n` in an edge-labelled graph:
its shortest distance `depth`, its labelled predecessor edges `preds : List (α × V)`,
and the count `numPaths` of shortest labelled paths from `v` to `n`. -/
@[ext]
structure LBfsEntry (V : Type*) (α : Type*) where
  /-- Shortest labelled-path distance from the source `v`. -/
  depth : ℕ
  /-- Incoming labelled edges `(a, p)` with `(p, a, n) ∈ E` and `dist(v, p) = depth - 1`. -/
  preds : List (α × V)
  /-- Number of shortest labelled paths from `v` to `n`. -/
  numPaths : ℕ
deriving DecidableEq

/-- Concrete state of the edge-labelled FIFO-queue BFS DAG builder. -/
structure LBfsState (V : Type*) (α : Type*) where
  /-- Backing array for the FIFO queue `Open`. -/
  qArr : ℕ → V
  /-- Queue head index. -/
  qHead : ℕ
  /-- Queue tail index (total discovered vertices). -/
  qTail : ℕ
  /-- Visited table mapping each discovered vertex to its `LBfsEntry`. -/
  visited : V → Option (LBfsEntry V α)
  /-- Currently expanding `(node, depth, numPaths, remainingOutEdges)`. -/
  expanding : Option (V × ℕ × ℕ × List (α × V))
  /-- Cumulative atomic RAM steps executed. -/
  steps : ℕ

/-- Initial state of edge-labelled BFS on `(G, v)`. -/
def lBfsInit {V α : Type*} [Fintype V] [DecidableEq V] (v : V) : LBfsState V α where
  qArr := fun _ ↦ v
  qHead := 0
  qTail := 1
  visited := fun u ↦ if u = v then some ⟨0, [], 1⟩ else none
  expanding := none
  steps := Fintype.card V + 1

/-- One atomic RAM step of the edge-labelled FIFO-queue BFS loop. -/
def lBfsStep {V α : Type*} [DecidableEq V] (G : GraphDB V α) (s : LBfsState V α) :
    LBfsState V α :=
  match s.expanding with
  | none =>
    if s.qHead < s.qTail then
      let u := s.qArr s.qHead
      let (d, cnt) := match s.visited u with | some e => (e.depth, e.numPaths) | none => (0, 0)
      { s with
        qHead := s.qHead + 1
        expanding := some (u, d, cnt, G.adj u)
        steps := s.steps + 1 }
    else
      s
  | some (_, _, _, []) =>
    { s with expanding := none, steps := s.steps + 1 }
  | some (u, d, cnt, (a, w) :: rem) =>
    match s.visited w with
    | none =>
      { qArr := Function.update s.qArr s.qTail w
        qHead := s.qHead
        qTail := s.qTail + 1
        visited := Function.update s.visited w (some ⟨d + 1, [(a, u)], cnt⟩)
        expanding := some (u, d, cnt, rem)
        steps := s.steps + 1 }
    | some e =>
      let visited' :=
        if e.depth = d + 1 then
          Function.update s.visited w (some ⟨e.depth, (a, u) :: e.preds, e.numPaths + cnt⟩)
        else
          s.visited
      { s with
        visited := visited'
        expanding := some (u, d, cnt, rem)
        steps := s.steps + 1 }

/-- Step budget `2 |V| + |E|` guaranteed to drive `lBfsStep` to termination. -/
def lBfsBudget {V α : Type*} [Fintype V] (G : GraphDB V α) : ℕ :=
  2 * Fintype.card V + G.edgeCount

/-- Run edge-labelled BFS to completion on `(G, v)`. -/
def lBfsRun {V α : Type*} [Fintype V] [DecidableEq V] (G : GraphDB V α) (v : V) :
    LBfsState V α :=
  (lBfsStep G)^[lBfsBudget G] (lBfsInit v)

/-- Vertices discovered by edge-labelled BFS in FIFO discovery order. -/
def lBfsReachedList {V α : Type*} (s : LBfsState V α) : List V :=
  (List.range s.qTail).map s.qArr

theorem lBfsReachedList_eq_map {V α : Type*} (s : LBfsState V α) :
    lBfsReachedList s = (List.range s.qTail).map s.qArr := by
  rfl

/-- Predicate stating that `lBfsStep` has halted. -/
def LBfsState.Halted {V α : Type*} (s : LBfsState V α) : Prop :=
  s.expanding = none ∧ s.qHead = s.qTail

theorem LBfsState.halted_iff {V α : Type*} {s : LBfsState V α} :
    s.Halted ↔ s.expanding = none ∧ s.qHead = s.qTail := by
  rfl

private def lFinishedCount {V α : Type*} (s : LBfsState V α) : ℕ :=
  if s.expanding.isSome then s.qHead - 1 else s.qHead

private def lScannedEdges {V α : Type*} (G : GraphDB V α) (s : LBfsState V α) : ℕ :=
  (∑ i ∈ Finset.range (lFinishedCount s), (G.adj (s.qArr i)).length) +
    match s.expanding with
    | none => 0
    | some (u, _, _, rem) => (G.adj u).length - rem.length

private def numPathsOf {V α : Type*} (vis : V → Option (LBfsEntry V α)) (u : V) : ℕ :=
  match vis u with
  | some e => e.numPaths
  | none => 0

private structure LBfsInv {V α : Type*} [Fintype V] (G : GraphDB V α) (v : V)
    (s : LBfsState V α) : Prop where
  qHead_le_qTail : s.qHead ≤ s.qTail
  qTail_pos : 0 < s.qTail
  qArr_zero : s.qArr 0 = v
  qArr_inj : ∀ i j, i < s.qTail → j < s.qTail → s.qArr i = s.qArr j → i = j
  visited_iff_in_queue : ∀ u, (s.visited u).isSome ↔ ∃ i < s.qTail, s.qArr i = u
  visited_source : s.visited v = some ⟨0, [], 1⟩
  visited_dist : ∀ u e, s.visited u = some e → HasShortestLDist G.toLTS v u e.depth
  qArr_mono : ∀ i j, i ≤ j → j < s.qTail → ∀ ei ej,
    s.visited (s.qArr i) = some ei → s.visited (s.qArr j) = some ej → ei.depth ≤ ej.depth
  expanding_spec :
    match s.expanding with
    | none =>
      s.qHead < s.qTail → ∀ j < s.qTail,
        ∀ eHead ej, s.visited (s.qArr s.qHead) = some eHead →
          s.visited (s.qArr j) = some ej → ej.depth ≤ eHead.depth + 1
    | some (u, d, cnt, rem) =>
      0 < s.qHead ∧ s.qArr (s.qHead - 1) = u ∧
        (∃ eu, s.visited u = some eu ∧ eu.depth = d ∧ eu.numPaths = cnt) ∧
        (∃ done, G.adj u = done ++ rem) ∧
        (∀ j < s.qTail, ∀ ej, s.visited (s.qArr j) = some ej → ej.depth ≤ d + 1)
  finished_complete : ∀ k < lFinishedCount s, ∀ e ∈ G.adj (s.qArr k),
    ∃ ew, s.visited e.2 = some ew ∧
      ∀ ek, s.visited (s.qArr k) = some ek → ew.depth = ek.depth + 1 → (e.1, s.qArr k) ∈ ew.preds
  expanding_done_complete : ∀ u d cnt rem done, s.expanding = some (u, d, cnt, rem) →
    G.adj u = done ++ rem → ∀ e ∈ done,
      ∃ ew, s.visited e.2 = some ew ∧ (ew.depth = d + 1 → (e.1, u) ∈ ew.preds)
  preds_nodup : ∀ w ew, s.visited w = some ew → ew.preds.Nodup
  preds_nonempty : ∀ w ew, s.visited w = some ew → 0 < ew.depth → ew.preds ≠ []
  preds_sound : ∀ w ew, s.visited w = some ew → ∀ e ∈ ew.preds,
    G.toLTS.Tr e.2 e.1 w ∧
    (∃ ep, s.visited e.2 = some ep ∧ ep.depth + 1 = ew.depth) ∧
    (∃ k < s.qHead, s.qArr k = e.2 ∧
      ∀ u d cnt rem done, s.expanding = some (u, d, cnt, rem) → k = s.qHead - 1 →
        G.adj u = done ++ rem → (e.1, w) ∈ done)
  numPaths_eq : ∀ w ew, s.visited w = some ew → 0 < ew.depth →
    ew.numPaths = (ew.preds.map fun e ↦ numPathsOf s.visited e.2).sum
  steps_eq : s.steps = Fintype.card V + 1 + s.qHead + lFinishedCount s + lScannedEdges G s

private theorem lBfsInv_qTail_le_card {V α : Type*} [Fintype V] {G : GraphDB V α} {v : V}
    {s : LBfsState V α} (h : LBfsInv G v s) : s.qTail ≤ Fintype.card V := by
  have hinj : Function.Injective (fun i : Fin s.qTail ↦ s.qArr i.val) := by
    intro i j hij
    exact Fin.ext (h.qArr_inj i.val j.val i.isLt j.isLt hij)
  simpa using Fintype.card_le_of_injective _ hinj

private theorem lBfsInv_scannedEdges_le {V α : Type*} [Fintype V] {G : GraphDB V α} {v : V}
    {s : LBfsState V α} (h : LBfsInv G v s) : lScannedEdges G s ≤ G.edgeCount := by
  classical
  have hfin_le : lFinishedCount s ≤ s.qTail := by
    unfold lFinishedCount
    split <;> have := h.qHead_le_qTail <;> omega
  have hsum_fin : ∀ m ≤ s.qTail,
      ∑ i ∈ Finset.range m, (G.adj (s.qArr i)).length ≤ G.edgeCount := by
    intro m hm
    rw [GraphDB.edgeCount_eq_sum]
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
  unfold lScannedEdges
  cases hexp : s.expanding with
  | none =>
    simpa using hsum_fin (lFinishedCount s) hfin_le
  | some p =>
    rcases p with ⟨u, d, cnt, rem⟩
    have hspec := h.expanding_spec
    rw [hexp] at hspec
    obtain ⟨hqpos, hqu, _, _, _⟩ := hspec
    have hfin : lFinishedCount s = s.qHead - 1 := by simp [lFinishedCount, hexp]
    have hle_rem : (G.adj u).length - rem.length ≤ (G.adj u).length := Nat.sub_le _ _
    have hsum_step :
        (∑ i ∈ Finset.range (s.qHead - 1), (G.adj (s.qArr i)).length) + (G.adj u).length =
          ∑ i ∈ Finset.range s.qHead, (G.adj (s.qArr i)).length := by
      have hq : s.qHead = (s.qHead - 1) + 1 := by omega
      conv_rhs => rw [hq, Finset.sum_range_succ, hqu]
    calc
      (∑ i ∈ Finset.range (lFinishedCount s), (G.adj (s.qArr i)).length) +
          ((G.adj u).length - rem.length)
          ≤ (∑ i ∈ Finset.range (s.qHead - 1), (G.adj (s.qArr i)).length) + (G.adj u).length := by
            rw [hfin]
            exact Nat.add_le_add_left hle_rem _
      _ = ∑ i ∈ Finset.range s.qHead, (G.adj (s.qArr i)).length := hsum_step
      _ ≤ G.edgeCount := hsum_fin s.qHead h.qHead_le_qTail

private theorem lBfsInv_steps_le {V α : Type*} [Fintype V] {G : GraphDB V α} {v : V}
    {s : LBfsState V α} (h : LBfsInv G v s) :
    s.steps ≤ 3 * Fintype.card V + G.edgeCount + 1 := by
  have hqt := lBfsInv_qTail_le_card h
  have hqh : s.qHead ≤ Fintype.card V := le_trans h.qHead_le_qTail hqt
  have hfin : lFinishedCount s ≤ Fintype.card V := by
    unfold lFinishedCount
    split <;> omega
  have hsc := lBfsInv_scannedEdges_le h
  rw [h.steps_eq]
  omega

private theorem exists_lFrontier_edge {V α : Type*} {G : Cslib.LTS V α} {vis : V → Prop}
    {v w : V} (p : LPath G v w) (hv : vis v) (hw : ¬ vis w) :
    ∃ (x y : V) (a : α) (px : LPath G v x),
      vis x ∧ ¬ vis y ∧ G.Tr x a y ∧ px.length < p.length := by
  induction p with
  | nil u => exact absurd hv hw
  | @cons u z t a htr q ih =>
    by_cases hz : vis z
    · obtain ⟨x, y, b, px, hx, hy, hxy, hlen⟩ := ih hz hw
      exact ⟨x, y, b, .cons a htr px, hx, hy, hxy, by simp [hlen]⟩
    · exact ⟨u, z, a, .nil u, hv, hz, htr, by simp⟩

private theorem lBfsInv_init {V α : Type*} [Fintype V] [DecidableEq V]
    (G : GraphDB V α) (v : V) : LBfsInv G v (lBfsInit v) := by
  refine
    { qHead_le_qTail := by simp [lBfsInit]
      qTail_pos := by simp [lBfsInit]
      qArr_zero := rfl
      qArr_inj := fun i j hi hj _ ↦ by simp [lBfsInit] at hi hj; omega
      visited_iff_in_queue := fun u ↦ by
        simp only [lBfsInit, Nat.lt_one_iff, exists_eq_left]
        by_cases h : u = v
        · subst h; simp
        · simp [h, Ne.symm h]
      visited_source := by simp [lBfsInit]
      visited_dist := fun u e h ↦ by
        simp only [lBfsInit] at h
        split_ifs at h with huv
        · subst huv
          cases h
          exact hasShortestLDist_self G.toLTS u
      qArr_mono := fun i j _ hj ei ej hi hj' ↦ by
        simp only [lBfsInit] at hi hj hj'
        have hi0 : i = 0 := by omega
        have hj0 : j = 0 := by omega
        subst hi0 hj0
        rw [hi] at hj'
        cases hj'
        exact le_rfl
      expanding_spec := fun _ j hj eHead ej hHead hj' ↦ by
        simp only [lBfsInit] at hHead hj hj'
        have hj0 : j = 0 := by omega
        subst hj0
        rw [hHead] at hj'
        cases hj'
        omega
      finished_complete := fun k hk ↦ by simp [lBfsInit, lFinishedCount] at hk
      expanding_done_complete := fun _ _ _ _ _ hexp ↦ by simp [lBfsInit] at hexp
      preds_nodup := fun w ew hw ↦ by
        simp only [lBfsInit] at hw
        split_ifs at hw
        · cases hw; exact List.nodup_nil
      preds_nonempty := fun w ew hw hpos ↦ by
        simp only [lBfsInit] at hw
        split_ifs at hw
        · cases hw; simp at hpos
      preds_sound := fun w ew hw e he ↦ by
        simp only [lBfsInit] at hw
        split_ifs at hw
        · cases hw; simp at he
      numPaths_eq := fun w ew hw hpos ↦ by
        simp only [lBfsInit] at hw
        split_ifs at hw
        · cases hw; simp at hpos
      steps_eq := by simp [lBfsInit, lFinishedCount, lScannedEdges] }

private theorem lBfsInv_visited_some_of_lt {V α : Type*} [Fintype V] {G : GraphDB V α} {v : V}
    {s : LBfsState V α} (h : LBfsInv G v s) {i : ℕ} (hi : i < s.qTail) :
    ∃ e, s.visited (s.qArr i) = some e := by
  have hsome : (s.visited (s.qArr i)).isSome :=
    (h.visited_iff_in_queue (s.qArr i)).mpr ⟨i, hi, rfl⟩
  exact Option.isSome_iff_exists.mp hsome

private theorem lBfsInv_step {V α : Type*} [Fintype V] [DecidableEq V] {G : GraphDB V α} {v : V}
    {s : LBfsState V α} (h : LBfsInv G v s) : LBfsInv G v (lBfsStep G s) := by
  cases hexp : s.expanding with
  | none =>
    by_cases hlt : s.qHead < s.qTail
    · obtain ⟨eu, heu⟩ := lBfsInv_visited_some_of_lt h hlt
      have hspec := h.expanding_spec
      rw [hexp] at hspec
      have hstep : lBfsStep G s =
          { s with
            qHead := s.qHead + 1
            expanding := some (s.qArr s.qHead, eu.depth, eu.numPaths, G.adj (s.qArr s.qHead))
            steps := s.steps + 1 } := by
        simp [lBfsStep, hexp, hlt, heu]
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
          numPaths_eq := h.numPaths_eq
          steps_eq := ?_ }
      · dsimp only
        refine ⟨by omega, by simp, ⟨eu, heu, rfl, rfl⟩, ⟨[], by simp⟩, ?_⟩
        intro j hj ej hej
        exact hspec hlt j hj eu ej heu hej
      · intro k hk e he
        have hk' : k < lFinishedCount s := by simpa [lFinishedCount, hexp] using hk
        exact h.finished_complete k hk' e he
      · intro u' d' cnt' rem' done hEq hdone e he
        cases hEq
        have hlen := congrArg List.length hdone
        simp only [List.length_append] at hlen
        have hdone_nil : done = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hdone_nil
        simp at he
      · intro w ew hw e he
        dsimp only at hw ⊢
        obtain ⟨htr, hpred, k, hk, hkq, _⟩ := h.preds_sound w ew hw e he
        refine ⟨htr, hpred, k, by omega, hkq, ?_⟩
        intro _ _ _ _ _ _ hkEq
        omega
      · dsimp only
        simp only [lFinishedCount, lScannedEdges, Option.isSome_some, ↓reduceIte,
          Nat.add_sub_cancel, Nat.sub_self, Nat.add_zero]
        have hst := h.steps_eq
        simp only [lFinishedCount, lScannedEdges, hexp, Option.isSome_none, Bool.false_eq_true,
          ↓reduceIte, Nat.add_zero] at hst
        omega
    · have hstep : lBfsStep G s = s := by simp [lBfsStep, hexp, hlt]
      rw [hstep]
      exact h
  | some p =>
    rcases p with ⟨u, d, cnt, rem⟩
    have hspec := h.expanding_spec
    rw [hexp] at hspec
    obtain ⟨hqpos, hqu, ⟨eu, heu, heud, heucnt⟩, ⟨done, hdone⟩, hdepth_le⟩ := hspec
    cases rem with
    | nil =>
      have hstep : lBfsStep G s = { s with expanding := none, steps := s.steps + 1 } := by
        simp [lBfsStep, hexp]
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
          expanding_done_complete := fun _ _ _ _ _ h' ↦ by cases h'
          preds_nodup := h.preds_nodup
          preds_nonempty := h.preds_nonempty
          preds_sound := ?_
          numPaths_eq := h.numPaths_eq
          steps_eq := ?_ }
      · intro hlt j hj eHead ej heHead hej
        have hle1 : ej.depth ≤ d + 1 := hdepth_le j hj ej hej
        have hle2 : d ≤ eHead.depth := by
          have := h.qArr_mono (s.qHead - 1) s.qHead (by omega) hlt eu eHead
            (by rw [hqu]; exact heu) heHead
          omega
        omega
      · intro k hk e he
        have hk' : k < s.qHead := by simpa [lFinishedCount] using hk
        by_cases hkl : k < s.qHead - 1
        · exact h.finished_complete k (by simp [lFinishedCount, hexp, hkl]) e he
        · have hkEq : k = s.qHead - 1 := by omega
          subst hkEq
          rw [hqu] at he ⊢
          have he_done : e ∈ done := by simpa [hdone] using he
          obtain ⟨ew, hew, hpred⟩ :=
            h.expanding_done_complete u d cnt [] done hexp hdone e he_done
          refine ⟨ew, hew, fun ek hek hdep ↦ ?_⟩
          rw [heu, Option.some.injEq] at hek
          subst hek
          exact hpred (heud ▸ hdep)
      · intro w ew hw e he
        obtain ⟨htr, hpred, k, hk, hkq, _⟩ := h.preds_sound w ew hw e he
        exact ⟨htr, hpred, k, hk, hkq, fun _ _ _ _ _ h' ↦ by cases h'⟩
      · have hst := h.steps_eq
        simp only [lFinishedCount, lScannedEdges, hexp, Option.isSome_some, Option.isSome_none,
          Bool.false_eq_true, ↓reduceIte, List.length_nil, Nat.sub_zero, Nat.add_zero] at hst ⊢
        have hsum :
            ∑ i ∈ Finset.range s.qHead, (G.adj (s.qArr i)).length =
              (∑ i ∈ Finset.range (s.qHead - 1), (G.adj (s.qArr i)).length) + (G.adj u).length := by
          have hq : s.qHead = (s.qHead - 1) + 1 := by omega
          conv_lhs => rw [hq, Finset.sum_range_succ, hqu]
        rw [hsum]
        omega
    | cons edge rem' =>
      rcases edge with ⟨a, w⟩
      have hw_tr : G.toLTS.Tr u a w := by
        rw [GraphDB.toLTS_tr, hdone]
        simp
      have hdone' : G.adj u = (done ++ [(a, w)]) ++ rem' := by
        simpa [List.append_assoc] using hdone
      have hw_not_done : (a, w) ∉ done := by
        have hnd : (done ++ (a, w) :: rem').Nodup := hdone ▸ G.nodup u
        intro hmem
        rw [List.nodup_append] at hnd
        exact hnd.2.2 (a, w) hmem (a, w) (List.mem_cons_self ..) rfl
      have hrem_lt : rem'.length < (G.adj u).length := by
        have := congrArg List.length hdone
        simp only [List.length_append, List.length_cons] at this
        omega
      cases hvw : s.visited w with
      | none =>
        have hstep : lBfsStep G s =
            { qArr := Function.update s.qArr s.qTail w
              qHead := s.qHead
              qTail := s.qTail + 1
              visited := Function.update s.visited w (some ⟨d + 1, [(a, u)], cnt⟩)
              expanding := some (u, d, cnt, rem')
              steps := s.steps + 1 } := by
          simp [lBfsStep, hexp, hvw]
        rw [hstep]
        have hw_ne_v : w ≠ v := by
          intro hEq; subst hEq; rw [h.visited_source] at hvw; cases hvw
        have hu_ne_w : u ≠ w := by
          intro hEq; subst hEq; rw [hvw] at heu; cases heu
        have hw_not_in_q : ∀ i < s.qTail, s.qArr i ≠ w := by
          intro i hi hEq
          have hsome : (s.visited w).isSome :=
            (h.visited_iff_in_queue w).mpr ⟨i, hi, hEq⟩
          simp [hvw] at hsome
        have hdist_u : HasShortestLDist G.toLTS v u d := heud ▸ h.visited_dist u eu heu
        have hdist_w : HasShortestLDist G.toLTS v w (d + 1) := by
          rw [hasShortestLDist_iff]
          refine ⟨?_, ?_⟩
          · obtain ⟨pu, hpu⟩ := hdist_u.exists_path
            exact ⟨pu.snoc a hw_tr, by simp [hpu]⟩
          · intro pw
            by_contra hlt_pw
            push Not at hlt_pw
            obtain ⟨x, y, b, px, hxvis, hyvis, hxy, hpx_lt⟩ :=
              exists_lFrontier_edge (vis := fun z ↦ (s.visited z).isSome) pw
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
            have hy_adj : (b, y) ∈ G.adj (s.qArr kx) := by
              rw [hkx_eq]
              exact (GraphDB.toLTS_tr G x b y).mp hxy
            obtain ⟨ey, hey, _⟩ :=
              h.finished_complete kx (by simp [lFinishedCount, hexp, hkx_lt_pred]) (b, y) hy_adj
            exact hyvis (by simp [hey])
        have hqArr_upd_lt : ∀ i < s.qTail, Function.update s.qArr s.qTail w i = s.qArr i := by
          intro i hi
          exact Function.update_of_ne (ne_of_lt hi) w s.qArr
        have hvis_upd_ne : ∀ x, x ≠ w →
            Function.update s.visited w (some ⟨d + 1, [(a, u)], cnt⟩) x = s.visited x := by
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
            numPaths_eq := ?_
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
          refine ⟨hqpos, ?_, ⟨eu, ?_, heud, heucnt⟩, ⟨done ++ [(a, w)], hdone'⟩, ?_⟩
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
        · intro k hk e he
          dsimp only at hk he ⊢
          have hk' : k < lFinishedCount s := by simpa [lFinishedCount, hexp] using hk
          have hk_lt : k < s.qTail := by
            have := h.qHead_le_qTail
            simp only [lFinishedCount, hexp, Option.isSome_some, ↓reduceIte] at hk'
            omega
          rw [hqArr_upd_lt k hk_lt] at he ⊢
          obtain ⟨ey, hey, hpred⟩ := h.finished_complete k hk' e he
          have hy_ne_w : e.2 ≠ w := by
            intro hEq; rw [hEq, hvw] at hey; cases hey
          refine ⟨ey, by rw [hvis_upd_ne e.2 hy_ne_w, hey], fun ek hek hdep ↦ ?_⟩
          rw [hvis_upd_ne _ (hw_not_in_q k hk_lt)] at hek
          exact hpred ek hek hdep
        · intro u' d' cnt' rem'' done'' hEq hdone'' e he
          dsimp only at hEq ⊢
          cases hEq
          have hdone_eq : done'' = done ++ [(a, w)] :=
            List.append_cancel_right (hdone''.symm.trans hdone')
          subst hdone_eq
          simp only [List.mem_append, List.mem_singleton] at he
          rcases he with he_done | rfl
          · obtain ⟨ey, hey, hpred⟩ :=
              h.expanding_done_complete u d cnt ((a, w) :: rem') done hexp hdone e he_done
            have hy_ne_w : e.2 ≠ w := by
              intro hEq; rw [hEq, hvw] at hey; cases hey
            exact ⟨ey, by rw [hvis_upd_ne e.2 hy_ne_w, hey], hpred⟩
          · exact ⟨⟨d + 1, [(a, u)], cnt⟩, Function.update_self .., fun _ ↦ List.mem_cons_self ..⟩
        · intro x ex hex
          dsimp only at hex
          by_cases hxw : x = w
          · subst hxw
            rw [Function.update_self, Option.some.injEq] at hex
            subst hex
            exact List.nodup_singleton (a, u)
          · rw [hvis_upd_ne x hxw] at hex
            exact h.preds_nodup x ex hex
        · intro x ex hex hpos
          dsimp only at hex
          by_cases hxw : x = w
          · subst hxw
            rw [Function.update_self, Option.some.injEq] at hex
            subst hex
            exact List.cons_ne_nil (a, u) []
          · rw [hvis_upd_ne x hxw] at hex
            exact h.preds_nonempty x ex hex hpos
        · intro x ex hex e he
          dsimp only at hex ⊢
          by_cases hxw : x = w
          · subst hxw
            rw [Function.update_self, Option.some.injEq] at hex
            subst hex
            simp only [List.mem_singleton] at he
            subst he
            refine ⟨hw_tr, ⟨eu, by rw [hvis_upd_ne u hu_ne_w, heu], by dsimp only; omega⟩,
              s.qHead - 1, by omega, ?_, ?_⟩
            · rw [hqArr_upd_lt (s.qHead - 1) (by have := h.qHead_le_qTail; omega), hqu]
            · intro u' d' cnt' rem'' done'' hEq _ hdone''
              cases hEq
              have hdone_eq : done'' = done ++ [(a, x)] :=
                List.append_cancel_right (hdone''.symm.trans hdone')
              subst hdone_eq
              simp
          · rw [hvis_upd_ne x hxw] at hex
            obtain ⟨htr, ⟨ep, hep, hdep⟩, k, hk, hkq, hdone_mem⟩ :=
              h.preds_sound x ex hex e he
            have hq_ne_w : e.2 ≠ w := by
              intro hEq; rw [hEq, hvw] at hep; cases hep
            have hk_lt : k < s.qTail := by have := h.qHead_le_qTail; omega
            refine ⟨htr, ⟨ep, by rw [hvis_upd_ne e.2 hq_ne_w, hep], hdep⟩, k, hk,
              by rw [hqArr_upd_lt k hk_lt, hkq], ?_⟩
            intro u' d' cnt' rem'' done'' hEq hkEq hdone''
            cases hEq
            have hdone_eq : done'' = done ++ [(a, w)] :=
              List.append_cancel_right (hdone''.symm.trans hdone')
            subst hdone_eq
            exact List.mem_append_left [(a, w)]
              (hdone_mem u d cnt ((a, w) :: rem') done hexp hkEq hdone)
        · intro x ex hex hpos
          dsimp only at hex ⊢
          by_cases hxw : x = w
          · subst hxw
            rw [Function.update_self, Option.some.injEq] at hex
            subst hex
            simp [numPathsOf, hvis_upd_ne u hu_ne_w, heu, heucnt]
          · rw [hvis_upd_ne x hxw] at hex
            rw [h.numPaths_eq x ex hex hpos]
            congr 1
            refine List.map_congr_left fun e he ↦ ?_
            obtain ⟨_, ⟨ep, hep, _⟩, _⟩ := h.preds_sound x ex hex e he
            have hne : e.2 ≠ w := by intro hEq; rw [hEq, hvw] at hep; cases hep
            simp [numPathsOf, hvis_upd_ne e.2 hne]
        · dsimp only
          have hst := h.steps_eq
          simp only [lFinishedCount, lScannedEdges, hexp, Option.isSome_some, ↓reduceIte,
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
            Function.update s.visited w (some ⟨ew.depth, (a, u) :: ew.preds, ew.numPaths + cnt⟩)
          else
            s.visited
        have hstep : lBfsStep G s =
            { s with
              visited := vis'
              expanding := some (u, d, cnt, rem')
              steps := s.steps + 1 } := by
          simp [lBfsStep, hexp, hvw, vis']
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
              (∀ e ∈ ex.preds, e ∈ ex'.preds) ∧
              (∀ e ∈ ex'.preds, e ∈ ex.preds ∨ (x = w ∧ ew.depth = d + 1 ∧ e = (a, u))) := by
          intro x ex' hex'
          dsimp only [vis'] at hex'
          split_ifs at hex' with hdep
          · by_cases hxw : x = w
            · subst hxw
              rw [Function.update_self, Option.some.injEq] at hex'
              subst hex'
              exact ⟨ew, hvw, rfl, fun e he ↦ List.mem_cons_of_mem (a, u) he, fun e he ↦ by
                simp only [List.mem_cons] at he
                rcases he with rfl | he
                · exact Or.inr ⟨rfl, hdep, rfl⟩
                · exact Or.inl he⟩
            · rw [Function.update_of_ne hxw] at hex'
              exact ⟨ex', hex', rfl, fun _ he ↦ he, fun _ he ↦ Or.inl he⟩
          · exact ⟨ex', hex', rfl, fun _ he ↦ he, fun _ he ↦ Or.inl he⟩
        have hvis'_of_some : ∀ x ex, s.visited x = some ex →
            ∃ ex', vis' x = some ex' ∧ ex'.depth = ex.depth ∧
              (∀ e ∈ ex.preds, e ∈ ex'.preds) := by
          intro x ex hex
          obtain ⟨ex', hex'⟩ := Option.isSome_iff_exists.mp ((hvis'_isSome x).mpr (by simp [hex]))
          obtain ⟨ex₀, hex₀, hdep, hsub, _⟩ := hvis'_depth x ex' hex'
          rw [hex, Option.some.injEq] at hex₀
          subst hex₀
          exact ⟨ex', hex', hdep, hsub⟩
        -- Crucial: for any `x` with `s.visited x = some ex` and `ex.depth ≤ d`,
        -- `vis' x = s.visited x` (so `numPaths` of vertices at depth `≤ d` never changes!).
        have hvis'_eq_of_depth_le : ∀ x ex, s.visited x = some ex → ex.depth ≤ d →
            vis' x = s.visited x := by
          intro x ex hex hle
          dsimp only [vis']
          split_ifs with hdep
          · have hxw : x ≠ w := by
              intro hEq; subst hEq
              rw [hvw, Option.some.injEq] at hex
              subst hex
              omega
            exact Function.update_of_ne hxw _ s.visited
          · rfl
        have hau_not_in_ew_preds : (a, u) ∉ ew.preds := by
          intro hau_in
          obtain ⟨_, _, k, hk, hkq, hdone_mem⟩ := h.preds_sound w ew hvw (a, u) hau_in
          have hk_eq : k = s.qHead - 1 :=
            h.qArr_inj k (s.qHead - 1) (by have := h.qHead_le_qTail; omega)
              (by have := h.qHead_le_qTail; omega) (hkq.trans hqu.symm)
          exact hw_not_done (hdone_mem u d cnt ((a, w) :: rem') done hexp hk_eq hdone)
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
            numPaths_eq := ?_
            steps_eq := ?_ }
        · dsimp only
          rw [hvis'_eq_of_depth_le v ⟨0, [], 1⟩ h.visited_source (Nat.zero_le d), h.visited_source]
        · intro x ex' hex'
          obtain ⟨ex, hex, hdep, _, _⟩ := hvis'_depth x ex' hex'
          rw [hdep]
          exact h.visited_dist x ex hex
        · intro i j hij hj ei' ej' hei' hej'
          obtain ⟨ei, hei, hdi, _, _⟩ := hvis'_depth _ ei' hei'
          obtain ⟨ej, hej, hdj, _, _⟩ := hvis'_depth _ ej' hej'
          rw [hdi, hdj]
          exact h.qArr_mono i j hij hj ei ej hei hej
        · dsimp only
          have heu_unch : vis' u = some eu := by
            rw [hvis'_eq_of_depth_le u eu heu (by omega), heu]
          refine ⟨hqpos, hqu, ⟨eu, heu_unch, heud, heucnt⟩, ⟨done ++ [(a, w)], hdone'⟩, ?_⟩
          intro j hj ej' hej'
          obtain ⟨ej, hej, hdj, _, _⟩ := hvis'_depth _ ej' hej'
          rw [hdj]
          exact hdepth_le j hj ej hej
        · intro k hk e he
          have hk' : k < lFinishedCount s := by simpa [lFinishedCount, hexp] using hk
          obtain ⟨ey, hey, hpred⟩ := h.finished_complete k hk' e he
          obtain ⟨ey', hey', hdy', hsub⟩ := hvis'_of_some e.2 ey hey
          refine ⟨ey', hey', fun ek' hek' hdep ↦ ?_⟩
          obtain ⟨ek, hek, hdk, _, _⟩ := hvis'_depth _ ek' hek'
          exact hsub _ (hpred ek hek (by omega))
        · intro u' d' cnt' rem'' done'' hEq hdone'' e he
          cases hEq
          have hdone_eq : done'' = done ++ [(a, w)] :=
            List.append_cancel_right (hdone''.symm.trans hdone')
          subst hdone_eq
          simp only [List.mem_append, List.mem_singleton] at he
          rcases he with he_done | rfl
          · obtain ⟨ey, hey, hpred⟩ :=
              h.expanding_done_complete u d cnt ((a, w) :: rem') done hexp hdone e he_done
            obtain ⟨ey', hey', hdy', hsub⟩ := hvis'_of_some e.2 ey hey
            exact ⟨ey', hey', fun hdep ↦ hsub _ (hpred (by omega))⟩
          · by_cases hdep : ew.depth = d + 1
            · refine ⟨⟨ew.depth, (a, u) :: ew.preds, ew.numPaths + cnt⟩, ?_,
                fun _ ↦ List.mem_cons_self ..⟩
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
              exact List.nodup_cons.mpr ⟨hau_not_in_ew_preds, h.preds_nodup x ew hvw⟩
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
              exact List.cons_ne_nil (a, u) ew.preds
            · rw [Function.update_of_ne hxw] at hex'
              exact h.preds_nonempty x ex' hex' hpos
          · exact h.preds_nonempty x ex' hex' hpos
        · intro x ex' hex' e he
          dsimp only at hex' ⊢
          obtain ⟨ex, hex, hdx, _, hcase⟩ := hvis'_depth x ex' hex'
          rcases hcase e he with he_old | ⟨rfl, hdep, rfl⟩
          · obtain ⟨htr, ⟨ep, hep, hdp⟩, k, hk, hkq, hdone_mem⟩ :=
              h.preds_sound x ex hex e he_old
            obtain ⟨ep', hep', hdp', _⟩ := hvis'_of_some e.2 ep hep
            refine ⟨htr, ⟨ep', hep', by omega⟩, k, hk, hkq, ?_⟩
            intro u' d' cnt' rem'' done'' hEq hkEq hdone''
            cases hEq
            have hdone_eq : done'' = done ++ [(a, w)] :=
              List.append_cancel_right (hdone''.symm.trans hdone')
            subst hdone_eq
            exact List.mem_append_left [(a, w)]
              (hdone_mem u d cnt ((a, w) :: rem') done hexp hkEq hdone)
          · obtain ⟨eu', heu', hdu', _⟩ := hvis'_of_some u eu heu
            rw [hvw, Option.some.injEq] at hex
            subst hex
            refine ⟨hw_tr, ⟨eu', heu', by omega⟩, s.qHead - 1, by omega, hqu, ?_⟩
            intro u' d' cnt' rem'' done'' hEq _ hdone''
            cases hEq
            have hdone_eq : done'' = done ++ [(a, x)] :=
              List.append_cancel_right (hdone''.symm.trans hdone')
            subst hdone_eq
            simp
        · intro x ex' hex' hpos
          dsimp only at hex' ⊢
          have hpred_unch : ∀ y ey, s.visited y = some ey →
              ∀ e ∈ ey.preds, numPathsOf vis' e.2 = numPathsOf s.visited e.2 := by
            intro y ey hey e he
            obtain ⟨_, ⟨ep, hep, hdp⟩, k, hk, hkq, _⟩ := h.preds_sound y ey hey e he
            have hy_le : ey.depth ≤ d + 1 := by
              obtain ⟨ky, hky_lt, hky_eq⟩ := (h.visited_iff_in_queue y).mp (by simp [hey])
              exact hdepth_le ky hky_lt ey (by rw [hky_eq]; exact hey)
            have hpe_le : ep.depth ≤ d := by omega
            simp only [numPathsOf, hvis'_eq_of_depth_le e.2 ep hep hpe_le]
          dsimp only [vis'] at hex'
          split_ifs at hex' with hdep
          · by_cases hxw : x = w
            · subst hxw
              rw [Function.update_self, Option.some.injEq] at hex'
              subst hex'
              have heu_unch : vis' u = some eu := by
                rw [hvis'_eq_of_depth_le u eu heu (by omega), heu]
              have hcongr : (ew.preds.map fun e ↦ numPathsOf vis' e.2) =
                  ew.preds.map fun e ↦ numPathsOf s.visited e.2 :=
                List.map_congr_left (hpred_unch x ew hvw)
              simp only [List.map_cons, List.sum_cons, hcongr,
                ← h.numPaths_eq x ew hvw (by omega)]
              simp only [numPathsOf, heu_unch, heucnt]
              omega
            · rw [Function.update_of_ne hxw] at hex'
              have hcongr : (ex'.preds.map fun e ↦ numPathsOf vis' e.2) =
                  ex'.preds.map fun e ↦ numPathsOf s.visited e.2 :=
                List.map_congr_left (hpred_unch x ex' hex')
              rw [hcongr]
              exact h.numPaths_eq x ex' hex' hpos
          · have hcongr : (ex'.preds.map fun e ↦ numPathsOf vis' e.2) =
                ex'.preds.map fun e ↦ numPathsOf s.visited e.2 :=
              List.map_congr_left (hpred_unch x ex' hex')
            rw [hcongr]
            exact h.numPaths_eq x ex' hex' hpos
        · dsimp only
          have hst := h.steps_eq
          simp only [lFinishedCount, lScannedEdges, hexp, Option.isSome_some, ↓reduceIte,
            List.length_cons] at hst ⊢
          omega

private theorem lBfsInv_steps_inc_of_not_halted {V α : Type*} [Fintype V] [DecidableEq V]
    {G : GraphDB V α} {v : V} {s : LBfsState V α} (hinv : LBfsInv G v s) (h : ¬ s.Halted) :
    (lBfsStep G s).steps = s.steps + 1 := by
  rw [LBfsState.halted_iff] at h
  cases hexp : s.expanding with
  | none =>
    simp only [hexp, true_and] at h
    have hlt : s.qHead < s.qTail := lt_of_le_of_ne hinv.qHead_le_qTail h
    simp [lBfsStep, hexp, hlt]
  | some p =>
    rcases p with ⟨u, d, cnt, rem⟩
    cases rem with
    | nil => simp [lBfsStep, hexp]
    | cons e rem' =>
      rcases e with ⟨a, w⟩
      cases hvw : s.visited w <;> simp [lBfsStep, hexp, hvw]

private theorem lBfsStep_of_halted {V α : Type*} [DecidableEq V] {G : GraphDB V α}
    {s : LBfsState V α} (h : s.Halted) : lBfsStep G s = s := by
  rw [LBfsState.halted_iff] at h
  rcases h with ⟨hexp, hq⟩
  simp [lBfsStep, hexp, hq]

private theorem lBfsInv_iterate {V α : Type*} [Fintype V] [DecidableEq V]
    (G : GraphDB V α) (v : V) (n : ℕ) :
    LBfsInv G v ((lBfsStep G)^[n] (lBfsInit v)) := by
  induction n with
  | zero => exact lBfsInv_init G v
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact lBfsInv_step ih

private theorem lBfsInv_halted_at_budget {V α : Type*} [Fintype V] [DecidableEq V]
    (G : GraphDB V α) (v : V) : (lBfsRun G v).Halted := by
  by_contra hnh
  have hsteps_ge : ∀ n ≤ lBfsBudget G,
      ¬ ((lBfsStep G)^[n] (lBfsInit v)).Halted →
        ((lBfsStep G)^[n] (lBfsInit v)).steps = Fintype.card V + 1 + n := by
    intro n
    induction n with
    | zero =>
      intro _ _
      simp [lBfsInit]
    | succ k ih =>
      intro hle hnk
      have hprev : ¬ ((lBfsStep G)^[k] (lBfsInit v)).Halted := by
        intro hhalt
        apply hnk
        rw [Function.iterate_succ_apply', lBfsStep_of_halted hhalt]
        exact hhalt
      have hih := ih (by omega) hprev
      rw [Function.iterate_succ_apply',
        lBfsInv_steps_inc_of_not_halted (lBfsInv_iterate G v k) hprev, hih]
      omega
  have hnh' : ¬ ((lBfsStep G)^[lBfsBudget G] (lBfsInit v)).Halted := hnh
  have hval := hsteps_ge (lBfsBudget G) le_rfl hnh'
  have hinc := lBfsInv_steps_inc_of_not_halted (lBfsInv_iterate G v (lBfsBudget G)) hnh'
  have hle' := lBfsInv_steps_le (lBfsInv_step (lBfsInv_iterate G v (lBfsBudget G)))
  have hbud : lBfsBudget G = 2 * Fintype.card V + G.edgeCount := rfl
  omega

/-- Step-count bound for edge-labelled BFS: `≤ 3 |V| + |E| + 1`. -/
theorem lBfsRun_steps_le {V α : Type*} [Fintype V] [DecidableEq V]
    (G : GraphDB V α) (v : V) :
    (lBfsRun G v).steps ≤ 3 * Fintype.card V + G.edgeCount + 1 :=
  lBfsInv_steps_le (lBfsInv_iterate G v (lBfsBudget G))

/-- Edge-labelled BFS halts within the `2 |V| + |E|` iteration budget. -/
theorem lBfsRun_halted {V α : Type*} [Fintype V] [DecidableEq V]
    (G : GraphDB V α) (v : V) : (lBfsRun G v).Halted :=
  lBfsInv_halted_at_budget G v

/-- A vertex `w` is visited by `lBfsRun G v` iff it is reachable from `v` in `G`. -/
theorem lBfsRun_visited_iff_reachable {V α : Type*} [Fintype V] [DecidableEq V]
    (G : GraphDB V α) (v w : V) :
    ((lBfsRun G v).visited w).isSome ↔ LReachable G.toLTS v w := by
  have hinv : LBfsInv G v (lBfsRun G v) := lBfsInv_iterate G v (lBfsBudget G)
  have hhalt := LBfsState.halted_iff.mp (lBfsInv_halted_at_budget G v)
  rw [lReachable_iff]
  constructor
  · intro hsome
    obtain ⟨ew, hew⟩ := Option.isSome_iff_exists.mp hsome
    obtain ⟨p, _⟩ := (hinv.visited_dist w ew hew).exists_path
    exact ⟨p⟩
  · rintro ⟨p⟩
    suffices ∀ {a b : V}, LPath G.toLTS a b →
        ((lBfsRun G v).visited a).isSome → ((lBfsRun G v).visited b).isSome from
      this p (by simp [hinv.visited_source])
    intro a b pab ha
    induction pab with
    | nil _ => exact ha
    | @cons x y z c hxy q' ih' =>
      apply ih'
      obtain ⟨k, hk, hkx⟩ := (hinv.visited_iff_in_queue x).mp ha
      have hfin : lFinishedCount (lBfsRun G v) = (lBfsRun G v).qTail := by
        simp [lFinishedCount, hhalt.1, hhalt.2]
      have hy_adj : (c, y) ∈ G.adj ((lBfsRun G v).qArr k) := by
        rw [hkx]
        exact (GraphDB.toLTS_tr G x c y).mp hxy
      obtain ⟨ey, hey, _⟩ := hinv.finished_complete k (hfin ▸ hk) (c, y) hy_adj
      simp [hey]

/-- Every visited entry of `lBfsRun G v` records the exact shortest-path distance from `v`. -/
theorem lBfsRun_dist {V α : Type*} [Fintype V] [DecidableEq V]
    (G : GraphDB V α) (v w : V) (ew : LBfsEntry V α) (h : (lBfsRun G v).visited w = some ew) :
    HasShortestLDist G.toLTS v w ew.depth :=
  (lBfsInv_iterate G v (lBfsBudget G)).visited_dist w ew h

/-- The source vertex `v` is visited at depth `0` with empty `preds` and `numPaths = 1`. -/
theorem lBfsRun_visited_source {V α : Type*} [Fintype V] [DecidableEq V]
    (G : GraphDB V α) (v : V) : (lBfsRun G v).visited v = some ⟨0, [], 1⟩ :=
  (lBfsInv_iterate G v (lBfsBudget G)).visited_source

/-- Every predecessor list built by `lBfsRun G v` has no duplicates. -/
theorem lBfsRun_preds_nodup {V α : Type*} [Fintype V] [DecidableEq V]
    (G : GraphDB V α) (v w : V) (ew : LBfsEntry V α) (h : (lBfsRun G v).visited w = some ew) :
    ew.preds.Nodup :=
  (lBfsInv_iterate G v (lBfsBudget G)).preds_nodup w ew h

/-- Exact characterization of labelled `prevList` built by `lBfsRun`: `(a, p) ∈ ew.preds` iff
`(p, a, w) ∈ E` and `dist(v, p) = dist(v, w) - 1`. -/
theorem lBfsRun_mem_preds_iff {V α : Type*} [Fintype V] [DecidableEq V]
    (G : GraphDB V α) (v w : V) (ew : LBfsEntry V α) (h : (lBfsRun G v).visited w = some ew)
    (a : α) (p : V) :
    (a, p) ∈ ew.preds ↔
      G.toLTS.Tr p a w ∧ 0 < ew.depth ∧ HasShortestLDist G.toLTS v p (ew.depth - 1) := by
  have hinv : LBfsInv G v (lBfsRun G v) := lBfsInv_iterate G v (lBfsBudget G)
  have hhalt := LBfsState.halted_iff.mp (lBfsInv_halted_at_budget G v)
  constructor
  · intro hp
    obtain ⟨htr, ⟨ep, hep, hdep⟩, _⟩ := hinv.preds_sound w ew h (a, p) hp
    have hdist_p := hinv.visited_dist p ep hep
    refine ⟨htr, by omega, ?_⟩
    have : ep.depth = ew.depth - 1 := by omega
    exact this ▸ hdist_p
  · rintro ⟨htr, hpos, hdist_p⟩
    obtain ⟨pp, _⟩ := hdist_p.exists_path
    have hp_vis : ((lBfsRun G v).visited p).isSome :=
      (lBfsRun_visited_iff_reachable G v p).mpr (lReachable_iff.mpr ⟨pp⟩)
    obtain ⟨ep, hep⟩ := Option.isSome_iff_exists.mp hp_vis
    obtain ⟨k, hk, hkp⟩ := (hinv.visited_iff_in_queue p).mp hp_vis
    have hfin : lFinishedCount (lBfsRun G v) = (lBfsRun G v).qTail := by
      simp [lFinishedCount, hhalt.1, hhalt.2]
    have hw_adj : (a, w) ∈ G.adj ((lBfsRun G v).qArr k) := by
      rw [hkp]
      exact (GraphDB.toLTS_tr G p a w).mp htr
    obtain ⟨ew', hew', hcomp⟩ := hinv.finished_complete k (hfin ▸ hk) (a, w) hw_adj
    rw [h, Option.some.injEq] at hew'
    subst hew'
    have hdp_eq : ep.depth = ew.depth - 1 :=
      hasShortestLDist_unique (hinv.visited_dist p ep hep) hdist_p
    have hmem := hcomp ep (by rw [hkp]; exact hep) (by omega)
    rwa [hkp] at hmem

/-- `numPaths` recurrence for `lBfsRun G v`: for every vertex `w` at positive distance,
`ew.numPaths` equals the sum of `numPaths` over all incoming labelled shortest-path edges. -/
theorem lBfsRun_numPaths_eq_sum {V α : Type*} [Fintype V] [DecidableEq V]
    (G : GraphDB V α) (v w : V) (ew : LBfsEntry V α)
    (h : (lBfsRun G v).visited w = some ew) (hpos : 0 < ew.depth) :
    ew.numPaths = (ew.preds.map fun e ↦
      match (lBfsRun G v).visited e.2 with | some ep => ep.numPaths | none => 0).sum :=
  (lBfsInv_iterate G v (lBfsBudget G)).numPaths_eq w ew h hpos

/-- `lBfsReachedList (lBfsRun G v)` has no duplicate vertices. -/
theorem lBfsRun_reachedList_nodup {V α : Type*} [Fintype V] [DecidableEq V]
    (G : GraphDB V α) (v : V) : (lBfsReachedList (lBfsRun G v)).Nodup := by
  have hinv : LBfsInv G v (lBfsRun G v) := lBfsInv_iterate G v (lBfsBudget G)
  unfold lBfsReachedList
  rw [List.nodup_map_iff_inj_on List.nodup_range]
  intro i hi j hj hij
  rw [List.mem_range] at hi hj
  exact hinv.qArr_inj i j hi hj hij

/-- `lBfsReachedList (lBfsRun G v)` contains precisely the vertices reachable from `v`. -/
theorem lBfsRun_mem_reachedList_iff {V α : Type*} [Fintype V] [DecidableEq V]
    (G : GraphDB V α) (v w : V) :
    w ∈ lBfsReachedList (lBfsRun G v) ↔ LReachable G.toLTS v w := by
  have hinv : LBfsInv G v (lBfsRun G v) := lBfsInv_iterate G v (lBfsBudget G)
  rw [← lBfsRun_visited_iff_reachable, hinv.visited_iff_in_queue]
  simp [lBfsReachedList]

/-- FIFO distance monotonicity of `lBfsReachedList (lBfsRun G v)` (needed for the multi-accept
`bestDist` dictionary on `main.tex:454`). -/
theorem lBfsRun_reachedList_mono {V α : Type*} [Fintype V] [DecidableEq V]
    (G : GraphDB V α) (v : V) (i j : ℕ) (hij : i ≤ j)
    (hj : j < (lBfsReachedList (lBfsRun G v)).length)
    (ei ej : LBfsEntry V α)
    (hei : (lBfsRun G v).visited ((lBfsReachedList (lBfsRun G v))[i]'(by omega)) = some ei)
    (hej : (lBfsRun G v).visited ((lBfsReachedList (lBfsRun G v))[j]'hj) = some ej) :
    ei.depth ≤ ej.depth := by
  have hinv : LBfsInv G v (lBfsRun G v) := lBfsInv_iterate G v (lBfsBudget G)
  simp only [lBfsReachedList, List.length_map, List.length_range] at hj
  simp only [lBfsReachedList, List.getElem_map, List.getElem_range] at hei hej
  exact hinv.qArr_mono i j hij hj ei ej hei hej

/-! ## 2. Edge-Labelled Single-Path BFS (Engine for Algorithm 3, `alg:search`) -/

/-- State of single-predecessor edge-labelled BFS storing `(depth, Option (α × V))`. -/
structure LSingleBfsState (V : Type*) (α : Type*) where
  /-- FIFO queue backing array (`Open`). -/
  qArr : ℕ → V
  /-- Queue head index. -/
  qHead : ℕ
  /-- Queue tail index. -/
  qTail : ℕ
  /-- Visited map storing `(depth, firstIncomingLabelledEdge)`. -/
  visited : V → Option (ℕ × Option (α × V))
  /-- Currently expanding `(node, depth, remainingOutEdges)`. -/
  expanding : Option (V × ℕ × List (α × V))
  /-- Cumulative atomic RAM steps executed. -/
  steps : ℕ

/-- Initial state of single-predecessor edge-labelled BFS. -/
def lSingleBfsInit {V α : Type*} [Fintype V] [DecidableEq V] (v : V) :
    LSingleBfsState V α where
  qArr := fun _ ↦ v
  qHead := 0
  qTail := 1
  visited := fun u ↦ if u = v then some (0, none) else none
  expanding := none
  steps := Fintype.card V + 1

/-- One atomic RAM step of single-predecessor edge-labelled BFS. -/
def lSingleBfsStep {V α : Type*} [DecidableEq V] (G : GraphDB V α)
    (s : LSingleBfsState V α) : LSingleBfsState V α :=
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
  | some (u, d, (a, w) :: rem) =>
    match s.visited w with
    | none =>
      { qArr := Function.update s.qArr s.qTail w
        qHead := s.qHead
        qTail := s.qTail + 1
        visited := Function.update s.visited w (some (d + 1, some (a, u)))
        expanding := some (u, d, rem)
        steps := s.steps + 1 }
    | some _ =>
      { s with expanding := some (u, d, rem), steps := s.steps + 1 }

/-- Run single-predecessor edge-labelled BFS to completion. -/
def lSingleBfsRun {V α : Type*} [Fintype V] [DecidableEq V] (G : GraphDB V α) (v : V) :
    LSingleBfsState V α :=
  (lSingleBfsStep G)^[lBfsBudget G] (lSingleBfsInit v)

/-- Reconstruct a single shortest labelled path from `v` to `u` by following stored
`(label, pred)` pointers. -/
def reconstructSingleLPath {V α : Type*} (visited : V → Option (ℕ × Option (α × V))) :
    ℕ → V → List (α × V) → LPathSeq V α
  | 0, u, stepsAcc => ⟨u, stepsAcc⟩
  | k + 1, u, stepsAcc =>
    match visited u with
    | some (_, some (a, p)) => reconstructSingleLPath visited k p ((a, u) :: stepsAcc)
    | _ => ⟨u, stepsAcc⟩

private def projLSingle {V α : Type*} (s : LBfsState V α) : LSingleBfsState V α where
  qArr := s.qArr
  qHead := s.qHead
  qTail := s.qTail
  visited := fun u ↦ (s.visited u).map fun e ↦ (e.depth, e.preds.getLast?)
  expanding := s.expanding.map fun ⟨u, d, _, rem⟩ ↦ (u, d, rem)
  steps := s.steps

private theorem projLSingle_init {V α : Type*} [Fintype V] [DecidableEq V] (v : V) :
    projLSingle (α := α) (lBfsInit v) = lSingleBfsInit v := by
  unfold projLSingle lBfsInit lSingleBfsInit
  congr 1
  funext u
  dsimp only
  split_ifs <;> rfl

private theorem projLSingle_step_of_inv {V α : Type*} [Fintype V] [DecidableEq V]
    {G : GraphDB V α} {v : V} {s : LBfsState V α} (hinv : LBfsInv G v s) :
    projLSingle (lBfsStep G s) = lSingleBfsStep G (projLSingle s) := by
  cases hexp : s.expanding with
  | none =>
    by_cases hlt : s.qHead < s.qTail
    · cases hvu : s.visited (s.qArr s.qHead) <;>
        simp [projLSingle, lBfsStep, lSingleBfsStep, hexp, hlt, hvu]
    · simp [projLSingle, lBfsStep, lSingleBfsStep, hexp, hlt]
  | some p =>
    rcases p with ⟨u, d, cnt, rem⟩
    cases rem with
    | nil => simp [projLSingle, lBfsStep, lSingleBfsStep, hexp]
    | cons edge rem' =>
      rcases edge with ⟨a, w⟩
      cases hvw : s.visited w with
      | none =>
        simp only [projLSingle, lBfsStep, lSingleBfsStep, hexp, hvw, Option.map_none,
          Option.map_some]
        congr 1
        funext x
        by_cases hxw : x = w
        · subst hxw; simp
        · simp [Function.update_of_ne hxw]
      | some e =>
        simp only [projLSingle, lBfsStep, lSingleBfsStep, hexp, hvw, Option.map_some]
        congr 1
        funext x
        split_ifs with hdep
        · by_cases hxw : x = w
          · subst hxw
            simp only [Function.update_self, Option.map_some, hvw]
            have hne : e.preds ≠ [] := hinv.preds_nonempty x e hvw (by omega)
            cases hps : e.preds with
            | nil => exact absurd hps hne
            | cons b bs => simp [List.getLast?_cons_cons]
          · simp [Function.update_of_ne hxw]
        · rfl

private theorem projLSingle_iterate {V α : Type*} [Fintype V] [DecidableEq V]
    (G : GraphDB V α) (v : V) (n : ℕ) :
    projLSingle ((lBfsStep G)^[n] (lBfsInit v)) = (lSingleBfsStep G)^[n] (lSingleBfsInit v) := by
  induction n with
  | zero => exact projLSingle_init v
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      projLSingle_step_of_inv (lBfsInv_iterate G v k), ih]

/-- Correctness and complexity of edge-labelled single-path BFS. -/
theorem lSingleBfs_correct {V α : Type*} [Fintype V] [DecidableEq V]
    (G : GraphDB V α) (v : V) :
    (lSingleBfsRun G v).steps ≤ 3 * Fintype.card V + G.edgeCount + 1 ∧
    (∀ w, ((lSingleBfsRun G v).visited w).isSome ↔ LReachable G.toLTS v w) ∧
    (∀ w d prev, (lSingleBfsRun G v).visited w = some (d, prev) →
      ∃ p : LPath G.toLTS v w, IsShortestLPath G.toLTS p ∧ p.length = d ∧
        reconstructSingleLPath (lSingleBfsRun G v).visited d w [] = p.toSeq) := by
  have hsim : projLSingle (lBfsRun G v) = lSingleBfsRun G v :=
    projLSingle_iterate G v (lBfsBudget G)
  refine ⟨?_, ?_, ?_⟩
  · rw [← hsim]
    exact lBfsRun_steps_le G v
  · intro w
    rw [← hsim]
    simpa [projLSingle] using lBfsRun_visited_iff_reachable G v w
  · intro w d prev hw
    suffices ∀ (d : ℕ) (w : V) (prev : Option (α × V)) (acc : List (α × V)),
        (lSingleBfsRun G v).visited w = some (d, prev) →
        ∃ p : LPath G.toLTS v w, IsShortestLPath G.toLTS p ∧ p.length = d ∧
          reconstructSingleLPath (lSingleBfsRun G v).visited d w acc =
            ⟨v, p.toSeq.steps ++ acc⟩ by
      obtain ⟨p, hsp, hlen, hrec⟩ := this d w prev [] hw
      refine ⟨p, hsp, hlen, ?_⟩
      simpa [LPathSeq.ext_iff] using hrec
    intro d
    induction d with
    | zero =>
      intro w prev acc hw
      rw [← hsim] at hw
      simp only [projLSingle, Option.map_eq_some_iff] at hw
      obtain ⟨ew, hew, hpair⟩ := hw
      have hdep0 : ew.depth = 0 := by simpa using congrArg Prod.fst hpair
      have hdist := lBfsRun_dist G v w ew hew
      rw [hdep0, hasShortestLDist_zero_iff] at hdist
      subst hdist
      exact ⟨.nil w, isShortestLPath_iff.mpr fun _ ↦ by simp, LPath.length_nil w,
        by simp [reconstructSingleLPath]⟩
    | succ k ih =>
      intro w prev acc hw
      have hw_copy := hw
      rw [← hsim] at hw
      simp only [projLSingle, Option.map_eq_some_iff] at hw
      obtain ⟨ew, hew, hpair⟩ := hw
      have hdep : ew.depth = k + 1 := by simpa using congrArg Prod.fst hpair
      have hprev_eq : ew.preds.getLast? = prev := by simpa using congrArg Prod.snd hpair
      have hne : ew.preds ≠ [] :=
        (lBfsInv_iterate G v (lBfsBudget G)).preds_nonempty w ew hew (by omega)
      obtain ⟨⟨a, u⟩, hau_last⟩ := Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr hne)
      have hau_mem : (a, u) ∈ ew.preds := List.mem_of_getLast? hau_last
      have hprev_some : prev = some (a, u) := hprev_eq.symm.trans hau_last
      obtain ⟨htr, _, hdist_u⟩ := (lBfsRun_mem_preds_iff G v w ew hew a u).mp hau_mem
      have hdist_u' : HasShortestLDist G.toLTS v u k := by simpa [hdep] using hdist_u
      obtain ⟨pu, _⟩ := hdist_u'.exists_path
      have hu_vis : ((lBfsRun G v).visited u).isSome :=
        (lBfsRun_visited_iff_reachable G v u).mpr (lReachable_iff.mpr ⟨pu⟩)
      obtain ⟨eu, heu⟩ := Option.isSome_iff_exists.mp hu_vis
      have hdu : eu.depth = k := hasShortestLDist_unique (lBfsRun_dist G v u eu heu) hdist_u'
      have hu_single : (lSingleBfsRun G v).visited u = some (k, eu.preds.getLast?) := by
        rw [← hsim]
        simp [projLSingle, heu, hdu]
      obtain ⟨p, hsp, hlen, hrec⟩ := ih u eu.preds.getLast? ((a, w) :: acc) hu_single
      refine ⟨p.snoc a htr,
        isShortestLPath_snoc_of_dist hlen (hdep ▸ lBfsRun_dist G v w ew hew) htr,
        by simp [hlen], ?_⟩
      simp only [reconstructSingleLPath, hw_copy, hprev_some, hrec, LPath.toSeq_snoc,
        List.append_assoc, List.singleton_append]

/-! ## 3. Edge-Labelled Counting BFS (Engine for Algorithm 5, `alg:count`, `main.tex:478-514`) -/

/-- Low-memory state of the counting BFS algorithm (`alg:count`), storing only `(depth, numPaths)`
without any `prevList` (`main.tex:516`). -/
structure LCountBfsState (V : Type*) (α : Type*) where
  /-- FIFO queue backing array (`Open`). -/
  qArr : ℕ → V
  /-- Queue head index. -/
  qHead : ℕ
  /-- Queue tail index. -/
  qTail : ℕ
  /-- Visited map storing `(depth, numPaths)` for each visited vertex. -/
  visited : V → Option (ℕ × ℕ)
  /-- Currently expanding `(node, depth, numPaths, remainingOutEdges)`. -/
  expanding : Option (V × ℕ × ℕ × List (α × V))
  /-- Cumulative atomic RAM steps executed. -/
  steps : ℕ

/-- Initial state of counting BFS on `(G, v)` with `(v, 0, 1)`. -/
def lCountBfsInit {V α : Type*} [Fintype V] [DecidableEq V] (v : V) :
    LCountBfsState V α where
  qArr := fun _ ↦ v
  qHead := 0
  qTail := 1
  visited := fun u ↦ if u = v then some (0, 1) else none
  expanding := none
  steps := Fintype.card V + 1

/-- One atomic RAM step of counting BFS (`alg:count`). -/
def lCountBfsStep {V α : Type*} [DecidableEq V] (G : GraphDB V α)
    (s : LCountBfsState V α) : LCountBfsState V α :=
  match s.expanding with
  | none =>
    if s.qHead < s.qTail then
      let u := s.qArr s.qHead
      let (d, cnt) := match s.visited u with | some e => e | none => (0, 0)
      { s with
        qHead := s.qHead + 1
        expanding := some (u, d, cnt, G.adj u)
        steps := s.steps + 1 }
    else
      s
  | some (_, _, _, []) =>
    { s with expanding := none, steps := s.steps + 1 }
  | some (u, d, cnt, (_, w) :: rem) =>
    match s.visited w with
    | none =>
      { qArr := Function.update s.qArr s.qTail w
        qHead := s.qHead
        qTail := s.qTail + 1
        visited := Function.update s.visited w (some (d + 1, cnt))
        expanding := some (u, d, cnt, rem)
        steps := s.steps + 1 }
    | some (d', cnt') =>
      let visited' :=
        if d' = d + 1 then
          Function.update s.visited w (some (d', cnt' + cnt))
        else
          s.visited
      { s with
        visited := visited'
        expanding := some (u, d, cnt, rem)
        steps := s.steps + 1 }

/-- Run counting BFS to completion on `(G, v)`. -/
def lCountBfsRun {V α : Type*} [Fintype V] [DecidableEq V] (G : GraphDB V α) (v : V) :
    LCountBfsState V α :=
  (lCountBfsStep G)^[lBfsBudget G] (lCountBfsInit v)

private def projLCount {V α : Type*} (s : LBfsState V α) : LCountBfsState V α where
  qArr := s.qArr
  qHead := s.qHead
  qTail := s.qTail
  visited := fun u ↦ (s.visited u).map fun e ↦ (e.depth, e.numPaths)
  expanding := s.expanding
  steps := s.steps

private theorem projLCount_init {V α : Type*} [Fintype V] [DecidableEq V] (v : V) :
    projLCount (α := α) (lBfsInit v) = lCountBfsInit v := by
  unfold projLCount lBfsInit lCountBfsInit
  congr 1
  funext u
  dsimp only
  split_ifs <;> rfl

private theorem projLCount_step {V α : Type*} [DecidableEq V]
    (G : GraphDB V α) (s : LBfsState V α) :
    projLCount (lBfsStep G s) = lCountBfsStep G (projLCount s) := by
  cases hexp : s.expanding with
  | none =>
    by_cases hlt : s.qHead < s.qTail
    · cases hvu : s.visited (s.qArr s.qHead) <;>
        simp [projLCount, lBfsStep, lCountBfsStep, hexp, hlt, hvu]
    · simp [projLCount, lBfsStep, lCountBfsStep, hexp, hlt]
  | some p =>
    rcases p with ⟨u, d, cnt, rem⟩
    cases rem with
    | nil => simp [projLCount, lBfsStep, lCountBfsStep, hexp]
    | cons edge rem' =>
      rcases edge with ⟨a, w⟩
      cases hvw : s.visited w with
      | none =>
        simp only [projLCount, lBfsStep, lCountBfsStep, hexp, hvw, Option.map_none]
        congr 1
        funext x
        by_cases hxw : x = w
        · subst hxw; simp
        · simp [Function.update_of_ne hxw]
      | some e =>
        simp only [projLCount, lBfsStep, lCountBfsStep, hexp, hvw, Option.map_some]
        congr 1
        funext x
        split_ifs with hdep
        · by_cases hxw : x = w
          · subst hxw; simp
          · simp [Function.update_of_ne hxw]
        · rfl

private theorem projLCount_iterate {V α : Type*} [Fintype V] [DecidableEq V]
    (G : GraphDB V α) (v : V) (n : ℕ) :
    projLCount ((lBfsStep G)^[n] (lBfsInit v)) = (lCountBfsStep G)^[n] (lCountBfsInit v) := by
  induction n with
  | zero => exact projLCount_init v
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', projLCount_step, ih]

/-- Exact simulation of counting BFS by `lBfsRun`: `lCountBfsRun` computes the exact same
`(depth, numPaths)` values and runs in `≤ 3 |V| + |E| + 1` atomic operations. -/
theorem lCountBfsRun_eq_proj {V α : Type*} [Fintype V] [DecidableEq V]
    (G : GraphDB V α) (v : V) :
    (lCountBfsRun G v).steps ≤ 3 * Fintype.card V + G.edgeCount + 1 ∧
    (lCountBfsRun G v).qArr = (lBfsRun G v).qArr ∧
    (lCountBfsRun G v).qTail = (lBfsRun G v).qTail ∧
    ∀ u, (lCountBfsRun G v).visited u =
      ((lBfsRun G v).visited u).map fun e ↦ (e.depth, e.numPaths) := by
  have hsim : projLCount (lBfsRun G v) = lCountBfsRun G v :=
    projLCount_iterate G v (lBfsBudget G)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← hsim]; exact lBfsRun_steps_le G v
  · rw [← hsim]; rfl
  · rw [← hsim]; rfl
  · intro u; rw [← hsim]; rfl

end Papers.arxiv_2204_11137

end
