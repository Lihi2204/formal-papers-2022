module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Meiburg, "Reduction Rules and ILP Are
   All You Need: Minimal Directed Feedback Vertex Set", arXiv:2208.01119,
   https://arxiv.org/abs/2208.01119. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_01119.Defs

import Mathlib.Data.Fin.Basic
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Rotate

/-!
# Depth-First Chordless Cycle Enumeration (Section 3.2 Rule 9 & Appendix B)

This module formalizes Algorithm 1 (*Depth-First Chordless Cycle Enumeration*, `EnumChordlessCycles`
and `CycleHelper`, `main.tex:127, 177-241`) of Alex Meiburg, *Reduction Rules and ILP Are All You
Need: Minimal Directed Feedback Vertex Set* (`arXiv:2208.01119`).

## Main definitions

* `Papers.arxiv_2208_01119.outEdges`: out-neighbor list `Edges(v)` on `Fin n`.
* `Papers.arxiv_2208_01119.deltaBlock`, `Papers.arxiv_2208_01119.updateBlocks`: exact
  block-array increment/decrement update (`main.tex:206-214, 229-237`).
* `Papers.arxiv_2208_01119.cycleHelper`, `Papers.arxiv_2208_01119.enumChordlessCycles`:
  executable block-counting DFS enumerator without node cutoff (`main.tex:182-239`).
* `Papers.arxiv_2208_01119.cycleHelperBudgeted`,
  `Papers.arxiv_2208_01119.enumChordlessCyclesBudgeted`: exact `NodeCount`-budgeted enumerator
  returning `(completed, cycles)` (`main.tex:182-239`, with `budget = 10^7` in the paper).

## Main results

* `updateBlocks_restore`: backtracking restores the `Blocks` array identically.
* `enumChordlessCycles_sound`: on any loopless finite digraph `G : Digraph (Fin n)`, every cycle
  emitted by `enumChordlessCycles G` is a genuine chordless directed cycle rooted at its unique
  minimum vertex.
* `enumChordlessCycles_complete`, `enumChordlessCycles_complete_rotated`: every chordless directed
  cycle of a loopless finite digraph `G` is emitted (at its unique minimum-vertex rotation).
* `enumChordlessCycles_nodup`: no canonical chordless cycle is emitted twice.
* `enumChordlessCyclesBudgeted_spec`: the budgeted algorithm is always sound (even on early abort),
  and when it returns `completed = true` its output equals `enumChordlessCycles G`.
* `enumChordlessCycles_chorded_four_cycle_witness`: concrete executable verification on a 4-vertex
  digraph with a chord.
-/

public section

namespace Papers.arxiv_2208_01119

variable {n : ℕ}

/-! ### Executable Algorithm 1 (`main.tex:179-241`) -/

/-- Out-neighbor list `Edges(v)` of `v` in a decidable digraph on `Fin n`. -/
def outEdges (G : Digraph (Fin n)) [DecidableRel G.Adj] (v : Fin n) : List (Fin n) :=
  (List.finRange n).filter fun c ↦ decide (G.Adj v c)

theorem mem_outEdges_iff {G : Digraph (Fin n)} [DecidableRel G.Adj] {v c : Fin n} :
    c ∈ outEdges G v ↔ G.Adj v c := by
  simp [outEdges]

theorem nodup_outEdges (G : Digraph (Fin n)) [DecidableRel G.Adj] (v : Fin n) :
    (outEdges G v).Nodup :=
  (List.nodup_finRange n).filter _

/-- Pointwise change to `Blocks[u]` when entering (`+1`) or leaving (`-1`) vertex `v`
(`main.tex:206-214, 229-237`):
- if `nonEmpty` (`Length(Path) > 0`), `+1` on `v` itself and on every `p ∈ BackEdges(v)`;
- always `+1` on every `c ∈ Edges(v)`. -/
def deltaBlock (G : Digraph (Fin n)) [DecidableRel G.Adj] (nonEmpty : Bool) (v u : Fin n) : ℤ :=
  (if nonEmpty && decide (u = v) then 1 else 0) +
  (if nonEmpty && decide (G.Adj u v) then 1 else 0) +
  (if decide (G.Adj v u) then 1 else 0)

/-- Apply `sign * deltaBlock` (`sign = 1` on entry, `sign = -1` on exit) to the `Blocks` array. -/
def updateBlocks (G : Digraph (Fin n)) [DecidableRel G.Adj] (nonEmpty : Bool) (v : Fin n)
    (sign : ℤ) (blocks : Fin n → ℤ) : Fin n → ℤ :=
  fun u ↦ blocks u + sign * deltaBlock G nonEmpty v u

/-- Backtracking restoration invariant (`main.tex:229-237`): decrementing cancels incrementing. -/
theorem updateBlocks_restore (G : Digraph (Fin n)) [DecidableRel G.Adj] (nonEmpty : Bool)
    (v : Fin n) (blocks : Fin n → ℤ) :
    updateBlocks G nonEmpty v (-1) (updateBlocks G nonEmpty v 1 blocks) = blocks := by
  funext u
  simp [updateBlocks]

/-- Initial `Blocks` array at iteration `start` of `EnumChordlessCycles` (`main.tex:185-191`):
`1` for vertices `< start` already processed, `-3 * n` for `start`, `0` for vertices `> start`. -/
def initBlocks (n : ℕ) (start : Fin n) : Fin n → ℤ :=
  fun u ↦ if u < start then 1 else if u = start then -3 * (n : ℤ) else 0

/-- Recursive DFS subroutine `CycleHelper` (`main.tex:198-239`), structurally terminating on
depth fuel `fuel` (initialized to `n + 1`, which strictly exceeds the maximum path length `n`). -/
def cycleHelper (G : Digraph (Fin n)) [DecidableRel G.Adj] :
    ℕ → List (Fin n) → (Fin n → ℤ) → Fin n → List (List (Fin n))
  | 0, _, _, _ => []
  | fuel + 1, path, blocks, v =>
    match path with
    | [] =>
      let blocks' := updateBlocks G false v 1 blocks
      let path' := [v]
      if decide (G.Adj v v) then
        cycleHelper G fuel path' blocks' v
      else
        (outEdges G v).flatMap fun c ↦
          if blocks' c ≤ 1 then cycleHelper G fuel path' blocks' c else []
    | s :: _ =>
      if v = s then
        [path]
      else
        let blocks' := updateBlocks G true v 1 blocks
        let path' := path ++ [v]
        if decide (G.Adj v s) then
          cycleHelper G fuel path' blocks' s
        else
          (outEdges G v).flatMap fun c ↦
            if blocks' c ≤ 1 then cycleHelper G fuel path' blocks' c else []

/-- Unbounded `EnumChordlessCycles` (`main.tex:182-197`): runs `cycleHelper` from each
`start ∈ Fin n` with `initBlocks n start` and depth fuel `n + 1`. -/
def enumChordlessCycles (G : Digraph (Fin n)) [DecidableRel G.Adj] : List (List (Fin n)) :=
  (List.finRange n).flatMap fun start ↦ cycleHelper G (n + 1) [] (initBlocks n start) start

/-! ### Exact `NodeCount`-Budgeted Version (`main.tex:182-239`, cutoff `10^7`) -/

/-- State threaded through the budgeted DFS: current `nodeCount`, `blocks` array, and accumulated
output cycles (in reverse order). -/
structure EnumState (n : ℕ) where
  /-- Number of recursive `CycleHelper` invocations executed so far. -/
  nodeCount : ℕ
  /-- Current `Blocks` counter array. -/
  blocks : Fin n → ℤ
  /-- Emitted chordless cycles. -/
  cycles : List (List (Fin n))

/-- Budgeted `CycleHelper` matching `main.tex:198-239` with early exit on `nodeCount > budget`. -/
def cycleHelperBudgeted (G : Digraph (Fin n)) [DecidableRel G.Adj] (budget : ℕ) :
    ℕ → List (Fin n) → Fin n → EnumState n → EnumState n
  | 0, _, _, st => st
  | fuel + 1, path, v, st =>
    let st1 := { st with nodeCount := st.nodeCount + 1 }
    if st1.nodeCount > budget then
      st1
    else
      match path with
      | [] =>
        let st2 := { st1 with blocks := updateBlocks G false v 1 st1.blocks }
        let path' := [v]
        let st3 :=
          if decide (G.Adj v v) then
            cycleHelperBudgeted G budget fuel path' v st2
          else
            (outEdges G v).foldl (fun acc c ↦
              if acc.nodeCount > budget then acc
              else if acc.blocks c ≤ 1 then
                cycleHelperBudgeted G budget fuel path' c acc
              else acc) st2
        if st3.nodeCount > budget then st3
        else { st3 with blocks := updateBlocks G false v (-1) st3.blocks }
      | s :: _ =>
        if v = s then
          { st1 with cycles := st1.cycles ++ [path] }
        else
          let st2 := { st1 with blocks := updateBlocks G true v 1 st1.blocks }
          let path' := path ++ [v]
          let st3 :=
            if decide (G.Adj v s) then
              cycleHelperBudgeted G budget fuel path' s st2
            else
              (outEdges G v).foldl (fun acc c ↦
                if acc.nodeCount > budget then acc
                else if acc.blocks c ≤ 1 then
                  cycleHelperBudgeted G budget fuel path' c acc
                else acc) st2
          if st3.nodeCount > budget then st3
          else { st3 with blocks := updateBlocks G true v (-1) st3.blocks }

/-- Exact budgeted `EnumChordlessCycles` (`main.tex:182-197`), returning `(completed, cycles)`
where `completed = true` iff `nodeCount ≤ budget` throughout. -/
def enumChordlessCyclesBudgeted (G : Digraph (Fin n)) [DecidableRel G.Adj] (budget : ℕ) :
    Bool × List (List (Fin n)) :=
  let init : EnumState n := ⟨0, fun _ ↦ 0, []⟩
  let final := (List.finRange n).foldl (fun st start ↦
    if st.nodeCount > budget then st
    else
      let st0 := { st with blocks := Function.update st.blocks start (-3 * (n : ℤ)) }
      let st1 := cycleHelperBudgeted G budget (n + 1) [] start st0
      if st1.nodeCount > budget then st1
      else { st1 with blocks := Function.update st1.blocks start 1 }) init
  (decide (final.nodeCount ≤ budget), final.cycles)

/-! ### Closed-Form Block-Count Invariant and Path Invariant -/

/-- Exact closed-form block count contributed by `path` to vertex `u`. -/
private def pathBlockSum (G : Digraph (Fin n)) [DecidableRel G.Adj] :
    List (Fin n) → Fin n → ℤ
  | [], _ => 0
  | s :: rest, u =>
    (if decide (G.Adj s u) then 1 else 0) +
    (rest.map fun w ↦
      (if decide (u = w) then 1 else 0) +
      (if decide (G.Adj u w) then 1 else 0) +
      (if decide (G.Adj w u) then 1 else 0)).sum

/-- Closed-form invariant value of `blocks u` for all `u ≠ start`. -/
private def expectedBlocks (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (start : Fin n) (path : List (Fin n)) (u : Fin n) : ℤ :=
  (if u < start then 1 else 0) + pathBlockSum G path u

private lemma int_list_sum_nonneg {l : List ℤ} (h : ∀ x ∈ l, 0 ≤ x) : 0 ≤ l.sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ha := h a List.mem_cons_self
    have ht := ih fun x hx ↦ h x (List.mem_cons_of_mem a hx)
    simp only [List.sum_cons]
    omega

private lemma triple_ite_zero_iff (p q r : Prop) [Decidable p] [Decidable q] [Decidable r] :
    (if decide p then (1 : ℤ) else 0) + (if decide q then 1 else 0) +
    (if decide r then 1 else 0) = 0 ↔ ¬ p ∧ ¬ q ∧ ¬ r := by
  by_cases hp : p <;> by_cases hq : q <;> by_cases hr : r <;> simp [hp, hq, hr]

private lemma expectedBlocks_init (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (start u : Fin n) (hu : u ≠ start) :
    initBlocks n start u = expectedBlocks G start [] u := by
  simp [initBlocks, expectedBlocks, pathBlockSum, hu]

private lemma expectedBlocks_step_nil (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (start u : Fin n) :
    updateBlocks G false start 1 (expectedBlocks G start []) u =
      expectedBlocks G start [start] u := by
  simp [updateBlocks, deltaBlock, expectedBlocks, pathBlockSum]

private lemma expectedBlocks_step_cons (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (start v u : Fin n) (rest : List (Fin n)) :
    updateBlocks G true v 1 (expectedBlocks G start (start :: rest)) u =
      expectedBlocks G start (start :: rest ++ [v]) u := by
  simp only [updateBlocks, deltaBlock, expectedBlocks, pathBlockSum, Bool.true_and,
    List.cons_append, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
    one_mul]
  omega

/-- Valid DFS prefix invariant: `path` starts at `start`, is nonempty and `Nodup`, every element
after `start` is `> start`, consecutive elements are adjacent in `G`, no chords exist inside
`path`, and no proper non-last vertex after `start` has an arc back to `start`. -/
private structure ValidPrefix (G : Digraph (Fin n)) (start : Fin n) (path : List (Fin n)) :
    Prop where
  ne_nil : path ≠ []
  head_eq : path.head? = some start
  nodup : path.Nodup
  min_start : ∀ i : Fin path.length, i.val ≠ 0 → start < path[i]
  chain : path.IsChain G.Adj
  no_fwd_chord : ∀ i j : Fin path.length, i.val + 2 ≤ j.val → ¬ G.Adj path[i] path[j]
  no_back_chord : ∀ i j : Fin path.length, 0 < j.val → j.val ≤ i.val → ¬ G.Adj path[i] path[j]
  no_early_return : ∀ i : Fin path.length, i.val + 1 < path.length → ¬ G.Adj path[i] start

private lemma validPrefix_singleton (G : Digraph (Fin n)) (start : Fin n) :
    ValidPrefix G start [start] := by
  refine ⟨List.cons_ne_nil _ _, rfl, List.nodup_singleton _, ?_, List.isChain_singleton _,
    ?_, ?_, ?_⟩
  · intro i hi; have hlt : i.val < 1 := i.isLt; omega
  · intro i j hij; have hlt : j.val < 1 := j.isLt; omega
  · intro i j hj0 hji; have hlt : i.val < 1 := i.isLt; omega
  · intro i hi; simp at hi

private lemma sum_eq_zero_of_nonneg_le_zero {l : List ℤ} (hnn : ∀ x ∈ l, 0 ≤ x)
    (hle : l.sum ≤ 0) : ∀ x ∈ l, x = 0 := by
  induction l with
  | nil => intro x hx; cases hx
  | cons a t ih =>
    simp only [List.sum_cons] at hle
    have ha : 0 ≤ a := hnn a List.mem_cons_self
    have ht_nn : ∀ x ∈ t, 0 ≤ x := fun x hx ↦ hnn x (List.mem_cons_of_mem a hx)
    have ht_sum : 0 ≤ t.sum := int_list_sum_nonneg ht_nn
    have ha0 : a = 0 := by omega
    have ht0 : t.sum ≤ 0 := by omega
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hxt
    · exact ha0
    · exact ih ht_nn ht0 x hxt

/-- Key characterization of `expectedBlocks G start (start :: rest) c ≤ 1` when `c ≠ start` and
`G.Adj last c` (`last` is the final vertex of `start :: rest`). -/
private lemma expectedBlocks_le_one_iff (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (start : Fin n) (rest : List (Fin n)) (c : Fin n) (hcs : c ≠ start)
    (hlast : G.Adj ((start :: rest).getLast (List.cons_ne_nil _ _)) c) :
    expectedBlocks G start (start :: rest) c ≤ 1 ↔
      start < c ∧
      (∀ w ∈ rest, c ≠ w ∧ ¬ G.Adj c w) ∧
      (rest = [] ∨
        (¬ G.Adj start c ∧
          ∀ i : Fin rest.length, i.val + 1 < rest.length → ¬ G.Adj rest[i] c)) := by
  cases rest using List.reverseRecOn with
  | nil =>
    simp only [List.getLast_singleton] at hlast
    simp only [expectedBlocks, pathBlockSum, hlast, decide_true, ↓reduceIte, List.map_nil,
      List.sum_nil, add_zero, List.not_mem_nil, IsEmpty.forall_iff, implies_true, true_or,
      and_true]
    constructor
    · intro hle
      have hnotlt : ¬ c < start := by
        intro hlt
        simp [hlt] at hle
      exact lt_of_le_of_ne (le_of_not_gt hnotlt) hcs.symm
    · intro hlt
      have hnotlt : ¬ c < start := not_lt_of_gt hlt
      simp [hnotlt]
  | append_singleton mid last =>
    simp only [← List.cons_append, List.getLast_append_singleton] at hlast
    simp only [expectedBlocks, pathBlockSum, List.map_append, List.map_singleton, List.sum_append,
      List.sum_singleton, hlast, decide_true, ↓reduceIte]
    have hmid_nn : ∀ x ∈ mid.map (fun w ↦
        (if decide (c = w) then (1 : ℤ) else 0) +
        (if decide (G.Adj c w) then 1 else 0) +
        (if decide (G.Adj w c) then 1 else 0)), 0 ≤ x := by
      intro x hx
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hx
      split_ifs <;> omega
    have hmid_sum_nn : 0 ≤ (mid.map fun w ↦
        (if decide (c = w) then (1 : ℤ) else 0) +
        (if decide (G.Adj c w) then 1 else 0) +
        (if decide (G.Adj w c) then 1 else 0)).sum := int_list_sum_nonneg hmid_nn
    have h1_nn : (0 : ℤ) ≤ if c < start then 1 else 0 := by split_ifs <;> omega
    have h2_nn : (0 : ℤ) ≤ if decide (G.Adj start c) then 1 else 0 := by split_ifs <;> omega
    have h3_nn : (0 : ℤ) ≤ if decide (c = last) then 1 else 0 := by split_ifs <;> omega
    have h4_nn : (0 : ℤ) ≤ if decide (G.Adj c last) then 1 else 0 := by split_ifs <;> omega
    constructor
    · intro hle
      have hlt_zero : (if c < start then (1 : ℤ) else 0) = 0 := by omega
      have hsc : start < c := by
        have hnotlt : ¬ c < start := fun hlt ↦ by simp [hlt] at hlt_zero
        exact lt_of_le_of_ne (le_of_not_gt hnotlt) hcs.symm
      have hstart_c : ¬ G.Adj start c := by
        intro hadj
        have h2 : (if decide (G.Adj start c) then (1 : ℤ) else 0) = 1 := by simp [hadj]
        omega
      have hc_last : c ≠ last ∧ ¬ G.Adj c last := by
        refine ⟨fun heq ↦ ?_, fun hadj ↦ ?_⟩
        · have h3 : (if decide (c = last) then (1 : ℤ) else 0) = 1 := by simp [heq]
          omega
        · have h4 : (if decide (G.Adj c last) then (1 : ℤ) else 0) = 1 := by simp [hadj]
          omega
      have hmid_le : (mid.map fun w ↦
          (if decide (c = w) then (1 : ℤ) else 0) +
          (if decide (G.Adj c w) then 1 else 0) +
          (if decide (G.Adj w c) then 1 else 0)).sum ≤ 0 := by omega
      have hmid_zero := sum_eq_zero_of_nonneg_le_zero hmid_nn hmid_le
      have hmid_all : ∀ w ∈ mid, c ≠ w ∧ ¬ G.Adj c w ∧ ¬ G.Adj w c := by
        intro w hwm
        exact (triple_ite_zero_iff (c = w) (G.Adj c w) (G.Adj w c)).mp
          (hmid_zero _ (List.mem_map_of_mem hwm))
      refine ⟨hsc, ?_, Or.inr ⟨hstart_c, ?_⟩⟩
      · intro w hw
        rcases List.mem_append.mp hw with hwm | hwl
        · exact ⟨(hmid_all w hwm).1, (hmid_all w hwm).2.1⟩
        · have rfl_eq : w = last := List.mem_singleton.mp hwl
          exact rfl_eq ▸ hc_last
      · intro i hi
        have hlt_mid : i.val < mid.length := by simp at hi; omega
        have hget : (mid ++ [last])[i] = mid[i.val] := by
          rw [Fin.getElem_fin, List.getElem_append_left hlt_mid]
        rw [hget]
        exact (hmid_all _ (List.getElem_mem hlt_mid)).2.2
    · rintro ⟨hsc, hrest, hnil | ⟨hstart_c, hmid_no⟩⟩
      · simp at hnil
      · have hnotlt : ¬ c < start := not_lt_of_gt hsc
        have hlast_prop := hrest last (List.mem_append_right _ List.mem_cons_self)
        have hmid_zero : (mid.map fun w ↦
            (if decide (c = w) then (1 : ℤ) else 0) +
            (if decide (G.Adj c w) then 1 else 0) +
            (if decide (G.Adj w c) then 1 else 0)).sum = 0 := by
          refine List.sum_eq_zero fun x hx ↦ ?_
          obtain ⟨w, hwm, rfl⟩ := List.mem_map.mp hx
          have h1 := hrest w (List.mem_append_left _ hwm)
          obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hwm
          have hk' : k < (mid ++ [last]).length := by simp; omega
          have h2 : ¬ G.Adj mid[k] c := by
            have h := hmid_no ⟨k, hk'⟩ (by simp; omega)
            rwa [Fin.getElem_fin, List.getElem_append_left hk] at h
          simp [h1.1, h1.2, h2]
        rw [hmid_zero]
        simp [hnotlt, hstart_c, hlast_prop.1, hlast_prop.2]

/-- Extending a `ValidPrefix` by a valid next vertex `c` (when `¬ G.Adj last start` and
`expectedBlocks ≤ 1`) produces a `ValidPrefix`! -/
private lemma validPrefix_extend {G : Digraph (Fin n)} [DecidableRel G.Adj]
    (hnoloop : ∀ x, ¬ G.Adj x x)
    {start : Fin n} {path : List (Fin n)} (hp : ValidPrefix G start path)
    {c : Fin n} (hcs : c ≠ start)
    (hlast : G.Adj (path.getLast hp.ne_nil) c)
    (hno_ret : ¬ G.Adj (path.getLast hp.ne_nil) start)
    (hblk : expectedBlocks G start path c ≤ 1) :
    ValidPrefix G start (path ++ [c]) := by
  cases path with
  | nil => exact (hp.ne_nil rfl).elim
  | cons a rest =>
    have has : a = start := by simpa using hp.head_eq
    subst a
    obtain ⟨hsc, hrest_prop, hfwd_cases⟩ :=
      (expectedBlocks_le_one_iff G start rest c hcs hlast).mp hblk
    have hc_not_mem : c ∉ start :: rest := by
      intro hm
      rcases List.mem_cons.mp hm with rfl | hmr
      · exact hcs rfl
      · exact (hrest_prop c hmr).1 rfl
    refine ⟨List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _), by simp, ?_, ?_, ?_, ?_,
      ?_, ?_⟩
    · exact List.nodup_append.mpr ⟨hp.nodup, List.nodup_singleton c,
        fun x hx y hy hxy ↦ by subst hxy; exact hc_not_mem (List.mem_singleton.mp hy ▸ hx)⟩
    · intro i hi0
      by_cases hilast : i.val = (start :: rest).length
      · have hget : (start :: rest ++ [c])[i] = c := by
          rw [Fin.getElem_fin, List.getElem_append_right (Nat.le_of_eq hilast.symm)]
          simp [hilast]
        rw [hget]
        exact hsc
      · have hilt : i.val < (start :: rest).length := by
          have hi_lt : i.val < (start :: rest).length + 1 := by
            simpa [List.length_append] using i.isLt
          omega
        have hget : (start :: rest ++ [c])[i] = (start :: rest)[i.val] := by
          rw [Fin.getElem_fin, List.getElem_append_left hilt]
        rw [hget]
        exact hp.min_start ⟨i.val, hilt⟩ hi0
    · rw [List.isChain_append]
      refine ⟨hp.chain, List.isChain_singleton c, fun x hx y hy ↦ ?_⟩
      have hx_last : x = (start :: rest).getLast (List.cons_ne_nil _ _) := by
        rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)] at hx
        exact (Option.some_injective _ hx).symm
      have hy_c : y = c := (by simpa using hy : c = y).symm
      rw [hx_last, hy_c]
      exact hlast
    · intro i j hij
      by_cases hjlast : j.val = (start :: rest).length
      · have hilt : i.val < (start :: rest).length := by omega
        have hgj : (start :: rest ++ [c])[j] = c := by
          rw [Fin.getElem_fin, List.getElem_append_right (Nat.le_of_eq hjlast.symm)]
          simp [hjlast]
        have hgi : (start :: rest ++ [c])[i] = (start :: rest)[i.val] := by
          rw [Fin.getElem_fin, List.getElem_append_left hilt]
        rw [hgi, hgj]
        rcases hfwd_cases with rfl | ⟨hstart_c, hmid_no⟩
        · simp at hjlast; omega
        · by_cases hi0 : i.val = 0
          · simpa [hi0] using hstart_c
          · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hi0
            have hk_lt : k + 1 < rest.length := by
              have hlen : j.val = rest.length + 1 := by simpa using hjlast
              omega
            have hstep := hmid_no ⟨k, by omega⟩ hk_lt
            have hget_k : (start :: rest)[i.val]'hilt = rest[k]'(by omega) := by
              simp [hk]
            rwa [hget_k]
      · have hjlt : j.val < (start :: rest).length := by
          have hj_lt : j.val < (start :: rest).length + 1 := by
            simpa [List.length_append] using j.isLt
          omega
        have hilt : i.val < (start :: rest).length := by omega
        rw [Fin.getElem_fin, Fin.getElem_fin, List.getElem_append_left hilt,
          List.getElem_append_left hjlt]
        exact hp.no_fwd_chord ⟨i.val, hilt⟩ ⟨j.val, hjlt⟩ hij
    · intro i j hj0 hji
      by_cases hilast : i.val = (start :: rest).length
      · have hgi : (start :: rest ++ [c])[i] = c := by
          rw [Fin.getElem_fin, List.getElem_append_right (Nat.le_of_eq hilast.symm)]
          simp [hilast]
        rw [hgi]
        by_cases hjlast : j.val = (start :: rest).length
        · have hgj : (start :: rest ++ [c])[j] = c := by
            rw [Fin.getElem_fin, List.getElem_append_right (Nat.le_of_eq hjlast.symm)]
            simp [hjlast]
          rw [hgj]
          exact hnoloop c
        · have hjlt : j.val < (start :: rest).length := by
            have hj_lt : j.val < (start :: rest).length + 1 := by
              simpa [List.length_append] using j.isLt
            omega
          have hgj : (start :: rest ++ [c])[j] = (start :: rest)[j.val] := by
            rw [Fin.getElem_fin, List.getElem_append_left hjlt]
          rw [hgj]
          obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj0)
          have hk_lt : k < rest.length := by
            have hlt : j.val < rest.length + 1 := by simpa using hjlt
            omega
          have hget_k : (start :: rest)[j.val]'hjlt = rest[k]'hk_lt := by simp [hk]
          rw [hget_k]
          exact (hrest_prop rest[k] (List.getElem_mem hk_lt)).2
      · have hilt : i.val < (start :: rest).length := by
          have hi_lt : i.val < (start :: rest).length + 1 := by
            simpa [List.length_append] using i.isLt
          omega
        have hjlt : j.val < (start :: rest).length := by omega
        rw [Fin.getElem_fin, Fin.getElem_fin, List.getElem_append_left hilt,
          List.getElem_append_left hjlt]
        exact hp.no_back_chord ⟨i.val, hilt⟩ ⟨j.val, hjlt⟩ hj0 hji
    · intro i hi
      have hilt : i.val < (start :: rest).length := by
        have hi_lt : i.val + 1 < (start :: rest).length + 1 := by
          simpa [List.length_append] using hi
        omega
      rw [Fin.getElem_fin, List.getElem_append_left hilt]
      by_cases hilast : i.val + 1 = (start :: rest).length
      · have hget : (start :: rest)[i.val] = (start :: rest).getLast (List.cons_ne_nil _ _) := by
          rw [List.getLast_eq_getElem]
          congr 1; omega
        rw [hget]
        exact hno_ret
      · exact hp.no_early_return ⟨i.val, hilt⟩ (Nat.lt_of_le_of_ne hilt hilast)

/-- Closing a `ValidPrefix` with an arc `(path.getLast, start)` yields a genuine chordless directed
cycle rooted at its minimum vertex `start`! -/
private lemma isChordlessCycle_of_validPrefix {G : Digraph (Fin n)}
    {start : Fin n} {path : List (Fin n)} (hp : ValidPrefix G start path)
    (hclose : G.Adj (path.getLast hp.ne_nil) start) :
    IsChordlessCycle G path ∧ ∀ x ∈ path, start ≤ x := by
  have hpos : 0 < path.length := List.length_pos_iff.mpr hp.ne_nil
  have hhead0 : path[0] = start := by
    cases path with
    | nil => exact (hp.ne_nil rfl).elim
    | cons a l => simpa using hp.head_eq
  have hchain : (path : Cycle (Fin n)).Chain G.Adj := by
    cases path with
    | nil => exact (hp.ne_nil rfl).elim
    | cons a l =>
      have has : a = start := by simpa using hp.head_eq
      subst a
      rw [Cycle.chain_coe_cons, ← List.cons_append, List.isChain_append]
      refine ⟨hp.chain, List.isChain_singleton start, fun x hx y hy ↦ ?_⟩
      have hx_last : x = (start :: l).getLast (List.cons_ne_nil _ _) := by
        rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)] at hx
        exact (Option.some_injective _ hx).symm
      have hy_s : y = start := (by simpa using hy : start = y).symm
      rw [hx_last, hy_s]
      exact hclose
  refine ⟨IsChordlessCycle.mk (IsDirCycle.mk hp.ne_nil hp.nodup hchain) ?_, ?_⟩
  · intro hch
    obtain ⟨i, j, hadj, hneq⟩ := hasChord_iff.mp hch
    by_cases hj0 : j.val = 0
    · have hgj : path[j] = start := by simpa [hj0] using hhead0
      rw [hgj] at hadj
      by_cases hlast : i.val + 1 = path.length
      · have hmod : (i.val + 1) % path.length = 0 := by rw [hlast, Nat.mod_self]
        exact hneq (hj0.trans hmod.symm)
      · exact hp.no_early_return i (Nat.lt_of_le_of_ne i.isLt hlast) hadj
    · by_cases hji : j.val ≤ i.val
      · exact hp.no_back_chord i j (Nat.pos_of_ne_zero hj0) hji hadj
      · by_cases hsucc : j.val = i.val + 1
        · have hmod : (i.val + 1) % path.length = i.val + 1 := Nat.mod_eq_of_lt (by omega)
          exact hneq (hsucc.trans hmod.symm)
        · exact hp.no_fwd_chord i j (by omega) hadj
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    by_cases hi0 : i = 0
    · simp [hi0, hhead0]
    · exact le_of_lt (hp.min_start ⟨i, hi⟩ hi0)

/-! ### Soundness, Completeness, and Duplicate-Freeness of `enumChordlessCycles` -/

/-- Helper: `cycleHelper` depends only on `blocks u` for `u ≠ start`. -/
private lemma cycleHelper_congr_blocks {G : Digraph (Fin n)} [DecidableRel G.Adj]
    (fuel : ℕ) (start : Fin n) :
    ∀ (path : List (Fin n)) (b₁ b₂ : Fin n → ℤ) (v : Fin n),
      (path = [] ∧ v = start ∨ path.head? = some start) →
      (∀ u, u ≠ start → b₁ u = b₂ u) →
      cycleHelper G fuel path b₁ v = cycleHelper G fuel path b₂ v := by
  induction fuel with
  | zero => intros; rfl
  | succ fuel ih =>
    intro path b₁ b₂ v hstart hagree
    cases path with
    | nil =>
      have hvs : v = start := by
        rcases hstart with ⟨_, rfl⟩ | h
        · rfl
        · simp at h
      subst v
      simp only [cycleHelper]
      split_ifs with hloop
      · exact ih [start] _ _ start (Or.inr rfl) fun u hu ↦ by
          simp [updateBlocks, hagree u hu]
      · refine List.flatMap_congr fun c hc ↦ ?_
        have hcs : c ≠ start := by
          rintro rfl
          exact hloop (decide_eq_true (mem_outEdges_iff.mp hc))
        have hupd : updateBlocks G false start 1 b₁ c = updateBlocks G false start 1 b₂ c := by
          simp [updateBlocks, hagree c hcs]
        rw [hupd]
        split_ifs with hle
        · exact ih [start] _ _ c (Or.inr rfl) fun u hu ↦ by
            simp [updateBlocks, hagree u hu]
        · rfl
    | cons s rest =>
      have hss : s = start := by
        rcases hstart with ⟨h, _⟩ | h
        · cases h
        · simpa using h
      subst s
      simp only [cycleHelper]
      split_ifs with hvs hret
      · rfl
      · exact ih (start :: rest ++ [v]) _ _ start (Or.inr (by simp)) fun u hu ↦ by
          simp [updateBlocks, hagree u hu]
      · refine List.flatMap_congr fun c hc ↦ ?_
        have hcs : c ≠ start := by
          rintro rfl
          exact hret (decide_eq_true (mem_outEdges_iff.mp hc))
        have hupd : updateBlocks G true v 1 b₁ c = updateBlocks G true v 1 b₂ c := by
          simp [updateBlocks, hagree c hcs]
        rw [hupd]
        split_ifs with hle
        · exact ih (start :: rest ++ [v]) _ _ c (Or.inr (by simp)) fun u hu ↦ by
            simp [updateBlocks, hagree u hu]
        · rfl

private lemma cycleHelper_step_nil_eq {G : Digraph (Fin n)} [DecidableRel G.Adj]
    (fuel : ℕ) (start w : Fin n) :
    cycleHelper G fuel [start] (updateBlocks G false start 1 (expectedBlocks G start [])) w =
      cycleHelper G fuel [start] (expectedBlocks G start [start]) w :=
  cycleHelper_congr_blocks fuel start [start] _ _ w (Or.inr rfl) fun u _ ↦
    expectedBlocks_step_nil G start u

private lemma cycleHelper_step_cons_eq {G : Digraph (Fin n)} [DecidableRel G.Adj]
    (fuel : ℕ) (start v w : Fin n) (rest : List (Fin n)) :
    cycleHelper G fuel (start :: rest ++ [v])
        (updateBlocks G true v 1 (expectedBlocks G start (start :: rest))) w =
      cycleHelper G fuel (start :: rest ++ [v])
        (expectedBlocks G start (start :: rest ++ [v])) w :=
  cycleHelper_congr_blocks fuel start _ _ _ w (Or.inr (by simp)) fun u _ ↦
    expectedBlocks_step_cons G start v u rest

private lemma cycleHelper_sound_aux {G : Digraph (Fin n)} [DecidableRel G.Adj]
    (hnoloop : ∀ x, ¬ G.Adj x x) :
    ∀ (fuel : ℕ) (start : Fin n) (path : List (Fin n)) (v : Fin n),
      (∀ hp : ValidPrefix G start path,
        (v = start → G.Adj (path.getLast hp.ne_nil) start) →
        (v ≠ start →
          G.Adj (path.getLast hp.ne_nil) v ∧
          ¬ G.Adj (path.getLast hp.ne_nil) start ∧
          expectedBlocks G start path v ≤ 1) →
        ∀ cyc ∈ cycleHelper G fuel path (expectedBlocks G start path) v,
          IsChordlessCycle G cyc ∧ (∀ x ∈ cyc, start ≤ x) ∧ cyc.head? = some start ∧
          path <+: cyc) := by
  intro fuel
  induction fuel with
  | zero =>
    intro _ _ _ _ _ _ cyc hcyc
    simp [cycleHelper] at hcyc
  | succ fuel ih =>
    intro start path v hp hret hext cyc hcyc
    cases path with
    | nil => exact (hp.ne_nil rfl).elim
    | cons s rest =>
      have hss : s = start := by simpa using hp.head_eq
      subst s
      simp only [cycleHelper] at hcyc
      split_ifs at hcyc with hvs hclose
      · have hcyc_eq : cyc = start :: rest := List.mem_singleton.mp hcyc
        subst hcyc_eq
        obtain ⟨hcl, hmin⟩ := isChordlessCycle_of_validPrefix hp (hret hvs)
        exact ⟨hcl, hmin, rfl, List.prefix_rfl⟩
      · obtain ⟨hlast, hno_ret, hblk⟩ := hext hvs
        have hp' : ValidPrefix G start (start :: rest ++ [v]) :=
          validPrefix_extend hnoloop hp hvs hlast hno_ret hblk
        rw [cycleHelper_step_cons_eq] at hcyc
        have hclose' : G.Adj ((start :: rest ++ [v]).getLast hp'.ne_nil) start := by
          simpa using hclose
        obtain ⟨hcl, hmin, hhd, hpref⟩ :=
          ih start (start :: rest ++ [v]) start hp' (fun _ ↦ hclose') (fun h ↦ (h rfl).elim) cyc
            hcyc
        exact ⟨hcl, hmin, hhd, (List.prefix_append _ _).trans hpref⟩
      · obtain ⟨hlast, hno_ret, hblk⟩ := hext hvs
        have hp' : ValidPrefix G start (start :: rest ++ [v]) :=
          validPrefix_extend hnoloop hp hvs hlast hno_ret hblk
        obtain ⟨c, hc_mem, hcyc_c⟩ := List.mem_flatMap.mp hcyc
        have hvc : G.Adj v c := mem_outEdges_iff.mp hc_mem
        have hcs : c ≠ start := fun h ↦ hclose (decide_eq_true (h ▸ hvc))
        have hblk_c : expectedBlocks G start (start :: rest ++ [v]) c ≤ 1 := by
          split_ifs at hcyc_c with hle
          · rwa [expectedBlocks_step_cons] at hle
          · simp at hcyc_c
        split_ifs at hcyc_c with hle
        · rw [cycleHelper_step_cons_eq] at hcyc_c
          have hlast' : G.Adj ((start :: rest ++ [v]).getLast hp'.ne_nil) c := by
            simpa using hvc
          have hno_ret' : ¬ G.Adj ((start :: rest ++ [v]).getLast hp'.ne_nil) start := by
            simpa using hclose
          obtain ⟨hcl, hmin, hhd, hpref⟩ :=
            ih start (start :: rest ++ [v]) c hp' (fun h ↦ (hcs h).elim)
              (fun _ ↦ ⟨hlast', hno_ret', hblk_c⟩) cyc hcyc_c
          exact ⟨hcl, hmin, hhd, (List.prefix_append _ _).trans hpref⟩
        · simp at hcyc_c

private lemma cycleHelper_init_sound {G : Digraph (Fin n)} [DecidableRel G.Adj]
    (hnoloop : ∀ x, ¬ G.Adj x x) {start : Fin n} {cyc : List (Fin n)}
    (hcyc_s : cyc ∈ cycleHelper G (n + 1) [] (initBlocks n start) start) :
    IsChordlessCycle G cyc ∧ cyc.head? = some start ∧ ∀ x ∈ cyc, start ≤ x := by
  have hcongr : cycleHelper G (n + 1) [] (initBlocks n start) start =
      cycleHelper G (n + 1) [] (expectedBlocks G start []) start :=
    cycleHelper_congr_blocks (n + 1) start [] _ _ start (Or.inl ⟨rfl, rfl⟩)
      (expectedBlocks_init G start)
  rw [hcongr] at hcyc_s
  simp only [cycleHelper, hnoloop start, decide_false, Bool.false_eq_true, ↓reduceIte] at hcyc_s
  obtain ⟨c, hc_mem, hcyc_c⟩ := List.mem_flatMap.mp hcyc_s
  have hsc : G.Adj start c := mem_outEdges_iff.mp hc_mem
  have hcs : c ≠ start := fun h ↦ hnoloop start (h ▸ hsc)
  split_ifs at hcyc_c with hle
  · have hblk_c : expectedBlocks G start [start] c ≤ 1 := by
      rwa [expectedBlocks_step_nil] at hle
    rw [cycleHelper_step_nil_eq] at hcyc_c
    obtain ⟨hcl, hmin, hhd, _⟩ :=
      cycleHelper_sound_aux hnoloop n start [start] c (validPrefix_singleton G start)
        (fun h ↦ (hcs h).elim)
        (fun _ ↦ ⟨by simpa using hsc, by simpa using hnoloop start, hblk_c⟩) cyc hcyc_c
    exact ⟨hcl, hhd, hmin⟩
  · simp at hcyc_c

/-- **Algorithm 1 Soundness (`main.tex:179-241`)**: on any loopless finite digraph `G`, every list
emitted by `enumChordlessCycles G` is a chordless directed cycle rooted at its unique minimum
vertex. -/
theorem enumChordlessCycles_sound {G : Digraph (Fin n)} [DecidableRel G.Adj]
    (hnoloop : ∀ x, ¬ G.Adj x x) {cyc : List (Fin n)} (hcyc : cyc ∈ enumChordlessCycles G) :
    IsChordlessCycle G cyc ∧ ∃ s : Fin n, cyc.head? = some s ∧ ∀ x ∈ cyc, s ≤ x := by
  obtain ⟨start, _, hcyc_s⟩ := List.mem_flatMap.mp hcyc
  obtain ⟨hcl, hhd, hmin⟩ := cycleHelper_init_sound hnoloop hcyc_s
  exact ⟨hcl, start, hhd, hmin⟩

/-- Helper for completeness: if `cyc = start :: tail` is a chordless cycle rooted at its minimum
vertex `start` and `path = cyc.take k` (`1 ≤ k ≤ cyc.length`), then `cycleHelper` emits `cyc` when
given sufficient fuel `cyc.length - k + 1`. -/
private lemma cycleHelper_complete_aux {G : Digraph (Fin n)} [DecidableRel G.Adj]
    {start : Fin n} {cyc : List (Fin n)} (hcl : IsChordlessCycle G cyc)
    (hhead : cyc.head? = some start) (hmin : ∀ x ∈ cyc, start ≤ x) :
    ∀ (r : ℕ) (k : ℕ), 1 ≤ k → k ≤ cyc.length → cyc.length - k = r →
      ∀ (fuel : ℕ), r + 1 ≤ fuel →
      cyc ∈ cycleHelper G fuel (cyc.take k) (expectedBlocks G start (cyc.take k))
        (if hlt : k < cyc.length then cyc[k] else start) := by
  have hch := (cycle_chain_iff_forall_idx hcl.isDirCycle.ne_nil).mp hcl.isDirCycle.chain
  have hcyc0 : cyc[0]'(List.length_pos_iff.mpr hcl.isDirCycle.ne_nil) = start := by
    cases cyc with
    | nil => exact (hcl.isDirCycle.ne_nil rfl).elim
    | cons a l => simpa using hhead
  have hmin_strict : ∀ i : Fin cyc.length, i.val ≠ 0 → start < cyc[i] := by
    intro i hi0
    have hle := hmin cyc[i] (List.getElem_mem _)
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    have h0 : cyc[i] = cyc[(⟨0, List.length_pos_iff.mpr hcl.isDirCycle.ne_nil⟩ :
        Fin cyc.length)] := by
      rw [Fin.getElem_fin, Fin.getElem_fin, hcyc0]
      exact heq.symm
    have hi_eq_0 := (List.nodup_iff_injective_getElem.mp hcl.isDirCycle.nodup) h0
    exact hi0 (congrArg Fin.val hi_eq_0)
  intro r
  induction r with
  | zero =>
    intro k hk1 hkle hr fuel hfuel
    have hkeq : k = cyc.length := by omega
    have htake : cyc.take k = cyc := List.take_of_length_le hkeq.ge
    have hnotlt : ¬ k < cyc.length := by omega
    cases fuel with
    | zero => omega
    | succ fuel' =>
      rw [htake]
      simp only [hnotlt, ↓reduceDIte]
      cases hcyc_eq : cyc with
      | nil => exact (hcl.isDirCycle.ne_nil hcyc_eq).elim
      | cons a l =>
        have has : a = start := by simpa [hcyc_eq] using hhead
        subst a
        simp [cycleHelper]
  | succ r ih =>
    intro k hk1 hkle hr fuel hfuel
    have hklt : k < cyc.length := by omega
    cases fuel with
    | zero => omega
    | succ fuel' =>
      -- `cyc.take k` is `start :: rest` where `rest` has length `k - 1`.
      have htake_ne : cyc.take k ≠ [] := by
        intro h0; have := congrArg List.length h0; simp [Nat.min_eq_left hkle] at this; omega
      cases htk : cyc.take k with
      | nil => exact (htake_ne htk).elim
      | cons a rest =>
        have has : a = start := by
          have h0 : (cyc.take k)[0]'(List.length_pos_iff.mpr htake_ne) = a := by simp [htk]
          rw [List.getElem_take] at h0
          exact h0.symm.trans hcyc0
        subst a
        have hstep_append : start :: rest ++ [cyc[k]] = cyc.take (k + 1) := by
          rw [← htk, List.take_succ_eq_append_getElem hklt]
        have hck_ne_start : cyc[k] ≠ start :=
          ne_of_gt (hmin_strict ⟨k, hklt⟩ (Nat.ne_of_gt hk1))
        simp only [hklt, ↓reduceDIte, cycleHelper, hck_ne_start, ↓reduceIte]
        have hcongr : ∀ w : Fin n,
            cycleHelper G fuel' (start :: rest ++ [cyc[k]])
              (updateBlocks G true cyc[k] 1 (expectedBlocks G start (start :: rest))) w =
            cycleHelper G fuel' (cyc.take (k + 1))
              (expectedBlocks G start (cyc.take (k + 1))) w := by
          intro w
          rw [hstep_append]
          refine cycleHelper_congr_blocks fuel' start _ _ _ w (Or.inr ?_) fun u _ ↦ ?_
          · rw [← hstep_append]; simp
          · rw [expectedBlocks_step_cons, hstep_append]
        by_cases hlast : k + 1 = cyc.length
        · -- `cyc[k]` is the final vertex of `cyc`, so `G.Adj cyc[k] start` holds!
          have hadj_close : G.Adj cyc[k] start := by
            have h := hch ⟨k, hklt⟩
            have hmod : (k + 1) % cyc.length = 0 := by rw [hlast, Nat.mod_self]
            have hget : cyc[(⟨(k + 1) % cyc.length, Nat.mod_lt _ (Nat.zero_lt_of_lt hklt)⟩ :
                Fin cyc.length)] = start := by
              rw [Fin.getElem_fin]; simpa [hmod] using hcyc0
            rwa [Fin.getElem_fin, hget] at h
          simp only [hadj_close, decide_true, ↓reduceIte, hcongr start]
          have hrec := ih (k + 1) (by omega) (by omega) (by omega) fuel' (by omega)
          have hnotlt' : ¬ k + 1 < cyc.length := by omega
          simpa [hnotlt'] using hrec
        · -- `k + 1 < cyc.length`, so `¬ G.Adj cyc[k] start` (by chordlessness), and we recurse
          -- to `cyc[k + 1]` which has `expectedBlocks ≤ 1`!
          have hk1lt : k + 1 < cyc.length := by omega
          have hno_close : ¬ G.Adj cyc[k] start := by
            intro hadj
            have h0 : G.Adj cyc[(⟨k, hklt⟩ : Fin cyc.length)]
                cyc[(⟨0, List.length_pos_iff.mpr hcl.isDirCycle.ne_nil⟩ : Fin cyc.length)] := by
              simpa [hcyc0] using hadj
            have hneq : 0 ≠ (k + 1) % cyc.length := by
              rw [Nat.mod_eq_of_lt hk1lt]; omega
            exact hcl.not_hasChord (hasChord_iff.mpr ⟨⟨k, hklt⟩, ⟨0, _⟩, h0, hneq⟩)
          simp only [hno_close, decide_false, Bool.false_eq_true, ↓reduceIte]
          refine List.mem_flatMap.mpr ⟨cyc[k + 1], ?_, ?_⟩
          · rw [mem_outEdges_iff]
            have h := hch ⟨k, hklt⟩
            have hmod : (k + 1) % cyc.length = k + 1 := Nat.mod_eq_of_lt hk1lt
            simpa [hmod] using h
          · -- Verify `updateBlocks ... cyc[k + 1] ≤ 1` using `expectedBlocks_le_one_iff`!
            have hblk1 : updateBlocks G true cyc[k] 1 (expectedBlocks G start (start :: rest))
                cyc[k + 1] ≤ 1 := by
              rw [expectedBlocks_step_cons, hstep_append]
              have htake1 : cyc.take (k + 1) = start :: (rest ++ [cyc[k]]) := by
                rw [← hstep_append]; rfl
              rw [htake1]
              have hlast1 : G.Adj ((start :: (rest ++ [cyc[k]])).getLast (List.cons_ne_nil _ _))
                  cyc[k + 1] := by
                simp only [← List.cons_append, List.getLast_append_singleton]
                have h := hch ⟨k, hklt⟩
                have hmod : (k + 1) % cyc.length = k + 1 := Nat.mod_eq_of_lt hk1lt
                simpa [hmod] using h
              have hc1_ne_s : cyc[k + 1] ≠ start :=
                ne_of_gt (hmin_strict ⟨k + 1, hk1lt⟩ (Nat.succ_ne_zero k))
              rw [expectedBlocks_le_one_iff G start (rest ++ [cyc[k]]) cyc[k + 1] hc1_ne_s hlast1]
              refine ⟨hmin_strict ⟨k + 1, hk1lt⟩ (Nat.succ_ne_zero k), ?_, Or.inr ⟨?_, ?_⟩⟩
              · -- For `w ∈ rest ++ [cyc[k]]` (`1 ≤ j ≤ k`), `cyc[k+1] ≠ w` & `¬ G.Adj cyc[k+1] w`.
                intro w hwm
                have hwm' : w ∈ cyc.take (k + 1) := by
                  rw [htake1]; exact List.mem_cons_of_mem start hwm
                obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hwm
                have hjlen : j + 1 < k + 1 := by
                  have hlen_eq : (start :: (rest ++ [cyc[k]])).length = k + 1 := by
                    rw [← htake1, List.length_take, Nat.min_eq_left (by omega)]
                  have hj' : j < rest.length + 1 := by simpa using hj
                  simp at hlen_eq; omega
                have hjcyc : (rest ++ [cyc[k]])[j] = cyc[j + 1]'(by omega) := by
                  have hget : (start :: (rest ++ [cyc[k]]))[j + 1]'(by
                      rw [List.length_cons]; exact Nat.succ_lt_succ hj) =
                      (cyc.take (k + 1))[j + 1]'(by rw [List.length_take]; omega) := by
                    simp [htake1]
                  simpa [List.getElem_take] using hget
                rw [hjcyc]
                refine ⟨?_, ?_⟩
                · intro heq
                  have hidx := (List.nodup_iff_injective_getElem.mp hcl.isDirCycle.nodup)
                    (show cyc[(⟨k + 1, hk1lt⟩ : Fin cyc.length)] =
                      cyc[(⟨j + 1, by omega⟩ : Fin cyc.length)] from heq)
                  have hval : k + 1 = j + 1 := congrArg Fin.val hidx
                  omega
                · intro hadj
                  have hneq : j + 1 ≠ (k + 1 + 1) % cyc.length := by
                    by_cases hwrap : k + 2 = cyc.length
                    · rw [show k + 1 + 1 = cyc.length by omega, Nat.mod_self]; omega
                    · rw [Nat.mod_eq_of_lt (by omega)]; omega
                  exact hcl.not_hasChord
                    (hasChord_iff.mpr ⟨⟨k + 1, hk1lt⟩, ⟨j + 1, by omega⟩, hadj, hneq⟩)
              · -- `¬ G.Adj start cyc[k + 1]` since `k + 1 ≥ 2`.
                intro hadj
                have h0 : G.Adj cyc[(⟨0, List.length_pos_iff.mpr hcl.isDirCycle.ne_nil⟩ :
                    Fin cyc.length)] cyc[(⟨k + 1, hk1lt⟩ : Fin cyc.length)] := by
                  simpa [hcyc0] using hadj
                have hneq : k + 1 ≠ (0 + 1) % cyc.length := by
                  rw [Nat.mod_eq_of_lt (by omega)]; omega
                exact hcl.not_hasChord (hasChord_iff.mpr ⟨⟨0, _⟩, ⟨k + 1, hk1lt⟩, h0, hneq⟩)
              · -- For all `j < k - 1`, `¬ G.Adj (rest ++ [cyc[k]])[j] cyc[k + 1]`.
                intro j hj
                have hjlen : j.val + 1 < k := by
                  have hlen_eq : (start :: (rest ++ [cyc[k]])).length = k + 1 := by
                    rw [← htake1, List.length_take, Nat.min_eq_left (by omega)]
                  have hj' : j.val + 1 < rest.length + 1 := by simpa using hj
                  simp at hlen_eq; omega
                have hjcyc : (rest ++ [cyc[k]])[j] = cyc[j.val + 1]'(by omega) := by
                  have hget : (start :: (rest ++ [cyc[k]]))[j.val + 1]'(by
                      rw [List.length_cons]; exact Nat.succ_lt_succ j.isLt) =
                      (cyc.take (k + 1))[j.val + 1]'(by rw [List.length_take]; omega) := by
                    simp [htake1]
                  simpa [List.getElem_take] using hget
                rw [hjcyc]
                intro hadj
                have hneq : k + 1 ≠ (j.val + 1 + 1) % cyc.length := by
                  rw [Nat.mod_eq_of_lt (by omega)]; omega
                exact hcl.not_hasChord
                  (hasChord_iff.mpr ⟨⟨j.val + 1, by omega⟩, ⟨k + 1, hk1lt⟩, hadj, hneq⟩)
            simp only [hblk1, ↓reduceIte, hcongr cyc[k + 1]]
            have hrec := ih (k + 1) (by omega) (by omega) (by omega) fuel' (by omega)
            simpa [hk1lt] using hrec

/-- **Algorithm 1 Completeness (`main.tex:179-241`)**: on any loopless finite digraph `G`, every
chordless directed cycle rooted at its minimum vertex is emitted by `enumChordlessCycles G`. -/
theorem enumChordlessCycles_complete {G : Digraph (Fin n)} [DecidableRel G.Adj]
    (hnoloop : ∀ x, ¬ G.Adj x x) {cyc : List (Fin n)} (hcl : IsChordlessCycle G cyc)
    {start : Fin n} (hhead : cyc.head? = some start) (hmin : ∀ x ∈ cyc, start ≤ x) :
    cyc ∈ enumChordlessCycles G := by
  refine List.mem_flatMap.mpr ⟨start, List.mem_finRange start, ?_⟩
  have hcongr : cycleHelper G (n + 1) [] (initBlocks n start) start =
      cycleHelper G (n + 1) [] (expectedBlocks G start []) start :=
    cycleHelper_congr_blocks (n + 1) start [] _ _ start (Or.inl ⟨rfl, rfl⟩)
      (expectedBlocks_init G start)
  rw [hcongr]
  simp only [cycleHelper, hnoloop start, decide_false, Bool.false_eq_true, ↓reduceIte]
  have hlen_ge2 : 2 ≤ cyc.length := by
    have hpos : 0 < cyc.length := List.length_pos_iff.mpr hcl.isDirCycle.ne_nil
    by_contra hlt
    have hlen1 : cyc.length = 1 := by omega
    have hch := (cycle_chain_iff_forall_idx hcl.isDirCycle.ne_nil).mp hcl.isDirCycle.chain
    have h0 := hch ⟨0, hpos⟩
    have hmod : (0 + 1) % cyc.length = 0 := by rw [hlen1]
    have hloop : G.Adj cyc[0] cyc[0] := by simpa [hmod] using h0
    exact hnoloop _ hloop
  have hlen_le_n : cyc.length ≤ n := by
    simpa [Fintype.card_fin] using hcl.isDirCycle.nodup.length_le_card
  have hcyc0 : cyc[0]'(by omega) = start := by
    cases cyc with
    | nil => exact (hcl.isDirCycle.ne_nil rfl).elim
    | cons a l => simpa using hhead
  have hch := (cycle_chain_iff_forall_idx hcl.isDirCycle.ne_nil).mp hcl.isDirCycle.chain
  have h01 : G.Adj start cyc[1] := by
    have h := hch ⟨0, by omega⟩
    have hmod : (0 + 1) % cyc.length = 1 := Nat.mod_eq_of_lt (by omega)
    simpa [hcyc0, hmod] using h
  have hc1_gt : start < cyc[1] := by
    refine lt_of_le_of_ne (hmin cyc[1] (List.getElem_mem _)) fun heq ↦ ?_
    have hidx := (List.nodup_iff_injective_getElem.mp hcl.isDirCycle.nodup)
      (show cyc[(⟨0, by omega⟩ : Fin cyc.length)] = cyc[(⟨1, by omega⟩ : Fin cyc.length)] from
        hcyc0.trans heq)
    exact absurd (congrArg Fin.val hidx) (by simp)
  refine List.mem_flatMap.mpr ⟨cyc[1], mem_outEdges_iff.mpr h01, ?_⟩
  have hblk1 : updateBlocks G false start 1 (expectedBlocks G start []) cyc[1] ≤ 1 := by
    rw [expectedBlocks_step_nil]
    have hnotlt : ¬ cyc[1] < start := not_lt_of_gt hc1_gt
    simp [expectedBlocks, pathBlockSum, hnotlt, h01]
  simp only [hblk1, ↓reduceIte]
  have hcongr' : cycleHelper G n [start]
      (updateBlocks G false start 1 (expectedBlocks G start [])) cyc[1] =
      cycleHelper G n [start] (expectedBlocks G start [start]) cyc[1] :=
    cycleHelper_congr_blocks n start [start] _ _ cyc[1] (Or.inr rfl) fun u _ ↦
      expectedBlocks_step_nil G start u
  rw [hcongr']
  have htake1 : cyc.take 1 = [start] := by
    cases cyc with
    | nil => exact (hcl.isDirCycle.ne_nil rfl).elim
    | cons a l =>
      have has : a = start := by simpa using hhead
      simp [has]
  have haux := cycleHelper_complete_aux hcl hhead hmin (cyc.length - 1) 1 le_rfl (by omega) rfl
    n (by omega)
  have h1lt : 1 < cyc.length := by omega
  simpa [htake1, h1lt] using haux

private lemma exists_min_mem (l : List (Fin n)) (hne : l ≠ []) :
    ∃ s ∈ l, ∀ x ∈ l, s ≤ x := by
  induction l with
  | nil => exact (hne rfl).elim
  | cons a t ih =>
    cases t with
    | nil => exact ⟨a, List.mem_cons_self, fun x hx ↦ by rw [List.mem_singleton.mp hx]⟩
    | cons b u =>
      obtain ⟨s, hs, hmin⟩ := ih (List.cons_ne_nil _ _)
      by_cases has : a ≤ s
      · refine ⟨a, List.mem_cons_self, fun x hx ↦ ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact le_rfl
        · exact has.trans (hmin x hx')
      · refine ⟨s, List.mem_cons_of_mem a hs, fun x hx ↦ ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact le_of_lt (lt_of_not_ge has)
        · exact hmin x hx'

/-- **Algorithm 1 Completeness up to Rotation (`main.tex:179-241`)**: every chordless directed
cycle `cyc` of a loopless finite digraph `G` has a cyclic rotation emitted by
`enumChordlessCycles G`. -/
theorem enumChordlessCycles_complete_rotated {G : Digraph (Fin n)} [DecidableRel G.Adj]
    (hnoloop : ∀ x, ¬ G.Adj x x) {cyc : List (Fin n)} (hcl : IsChordlessCycle G cyc) :
    ∃ cyc' ∈ enumChordlessCycles G, cyc.IsRotated cyc' := by
  have hne : cyc ≠ [] := hcl.isDirCycle.ne_nil
  have hpos : 0 < cyc.length := List.length_pos_iff.mpr hne
  obtain ⟨start, hstart_mem, hstart_min⟩ := exists_min_mem cyc hne
  obtain ⟨m, hm, hcm⟩ := List.getElem_of_mem hstart_mem
  let cyc' := cyc.rotate m
  have hrot : cyc.IsRotated cyc' := ⟨m, rfl⟩
  have hlen' : cyc'.length = cyc.length := List.length_rotate cyc m
  have hne' : cyc' ≠ [] :=
    fun h0 ↦ hne (List.eq_nil_of_length_eq_zero (hlen' ▸ congrArg List.length h0))
  have hdir' : IsDirCycle G cyc' := by
    refine IsDirCycle.mk hne' (hrot.nodup_iff.mp hcl.isDirCycle.nodup) ?_
    have hq : (cyc' : Cycle (Fin n)) = (cyc : Cycle (Fin n)) := (Quotient.sound hrot).symm
    rw [hq]
    exact hcl.isDirCycle.chain
  have hcl' : IsChordlessCycle G cyc' := by
    refine IsChordlessCycle.mk hdir' fun hch ↦ hcl.not_hasChord ?_
    obtain ⟨i, j, hadj, hneq⟩ := hasChord_iff.mp hch
    have hget : ∀ k : Fin cyc'.length,
        cyc'[k] = cyc[(⟨(k.val + m) % cyc.length, Nat.mod_lt _ hpos⟩ : Fin cyc.length)] := by
      intro k
      rw [Fin.getElem_fin, Fin.getElem_fin]
      exact List.getElem_rotate cyc m k.val k.isLt
    rw [hget i, hget j] at hadj
    refine hasChord_iff.mpr ⟨⟨(i.val + m) % cyc.length, Nat.mod_lt _ hpos⟩,
      ⟨(j.val + m) % cyc.length, Nat.mod_lt _ hpos⟩, hadj, ?_⟩
    intro heq
    apply hneq
    dsimp only at heq
    have h1 : ((i.val + m) % cyc.length + 1) % cyc.length = (i.val + 1 + m) % cyc.length := by
      rw [Nat.mod_add_mod]; congr 1; omega
    rw [h1] at heq
    have hsub : (j.val + m) % cyc.length = ((i.val + 1) % cyc.length + m) % cyc.length := by
      rwa [Nat.mod_add_mod]
    have hi1 : (i.val + 1) % cyc.length < cyc.length := Nat.mod_lt _ hpos
    have hj_lt : j.val < cyc.length := hlen' ▸ j.isLt
    have h2 : j.val % cyc.length = ((i.val + 1) % cyc.length) % cyc.length := by
      have hL : ((j.val + m) % cyc.length + (cyc.length - m)) % cyc.length =
          j.val % cyc.length := by
        rw [Nat.mod_add_mod, add_assoc, Nat.add_sub_of_le (le_of_lt hm), Nat.add_mod_right]
      have hR : (((i.val + 1) % cyc.length + m) % cyc.length + (cyc.length - m)) % cyc.length =
          ((i.val + 1) % cyc.length) % cyc.length := by
        rw [Nat.mod_add_mod, add_assoc, Nat.add_sub_of_le (le_of_lt hm), Nat.add_mod_right]
      rw [← hL, ← hR, hsub]
    rw [Nat.mod_eq_of_lt hj_lt, Nat.mod_eq_of_lt hi1] at h2
    exact h2.trans (congrArg ((i.val + 1) % ·) hlen'.symm)
  have hhead' : cyc'.head? = some start := by
    rw [List.head?_rotate hm, List.getElem?_eq_getElem hm, hcm]
  have hmin' : ∀ x ∈ cyc', start ≤ x := fun x hx ↦ hstart_min x (hrot.mem_iff.mpr hx)
  exact ⟨cyc', enumChordlessCycles_complete hnoloop hcl' hhead' hmin', hrot⟩

/-- Helper: when visiting `c ≠ start` from a `ValidPrefix G start path`, every cycle emitted by
`cycleHelper` has `path ++ [c]` as a prefix. -/
private lemma cycleHelper_prefix_of_mem {G : Digraph (Fin n)} [DecidableRel G.Adj]
    (hnoloop : ∀ x, ¬ G.Adj x x) {fuel : ℕ} {start : Fin n} {path : List (Fin n)}
    (hp : ValidPrefix G start path) {c : Fin n} (hcs : c ≠ start)
    (hlast : G.Adj (path.getLast hp.ne_nil) c) (hno_ret : ¬ G.Adj (path.getLast hp.ne_nil) start)
    (hblk : expectedBlocks G start path c ≤ 1) {cyc : List (Fin n)}
    (hmem : cyc ∈ cycleHelper G fuel path (expectedBlocks G start path) c) :
    path ++ [c] <+: cyc := by
  cases path with
  | nil => exact (hp.ne_nil rfl).elim
  | cons s rest =>
    have hss : s = start := by simpa using hp.head_eq
    subst s
    cases fuel with
    | zero => simp [cycleHelper] at hmem
    | succ fuel' =>
      simp only [cycleHelper, hcs, ↓reduceIte] at hmem
      have hp' := validPrefix_extend hnoloop hp hcs hlast hno_ret hblk
      split_ifs at hmem with hret_c
      · rw [cycleHelper_step_cons_eq] at hmem
        exact (cycleHelper_sound_aux hnoloop fuel' start _ start hp'
          (fun _ ↦ by simpa using hret_c) (fun h ↦ (h rfl).elim) cyc hmem).2.2.2
      · obtain ⟨d, hd_mem, hmem_d⟩ := List.mem_flatMap.mp hmem
        have hcd : G.Adj c d := mem_outEdges_iff.mp hd_mem
        have hds : d ≠ start := fun h ↦ hret_c (decide_eq_true (h ▸ hcd))
        split_ifs at hmem_d with hle_d
        · have hblk_d : expectedBlocks G start (start :: rest ++ [c]) d ≤ 1 := by
            rwa [expectedBlocks_step_cons] at hle_d
          rw [cycleHelper_step_cons_eq] at hmem_d
          exact (cycleHelper_sound_aux hnoloop fuel' start _ d hp'
            (fun h ↦ (hds h).elim)
            (fun _ ↦ ⟨by simpa using hcd, by simpa using hret_c, hblk_d⟩)
            cyc hmem_d).2.2.2
        · simp at hmem_d

/-- Helper: every cycle emitted by `cycleHelper` extends `path ++ [v]` (when `v ≠ start`), yielding
duplicate-freeness of `enumChordlessCycles`. -/
private lemma cycleHelper_nodup_aux {G : Digraph (Fin n)} [DecidableRel G.Adj]
    (hnoloop : ∀ x, ¬ G.Adj x x) :
    ∀ (fuel : ℕ) (start : Fin n) (path : List (Fin n)) (v : Fin n)
      (hp : ValidPrefix G start path),
      (v = start → G.Adj (path.getLast hp.ne_nil) start) →
      (v ≠ start →
        G.Adj (path.getLast hp.ne_nil) v ∧
        ¬ G.Adj (path.getLast hp.ne_nil) start ∧
        expectedBlocks G start path v ≤ 1) →
      (cycleHelper G fuel path (expectedBlocks G start path) v).Nodup := by
  intro fuel
  induction fuel with
  | zero => intros; simp [cycleHelper]
  | succ fuel ih =>
    intro start path v hp hret hext
    cases path with
    | nil => exact (hp.ne_nil rfl).elim
    | cons s rest =>
      have hss : s = start := by simpa using hp.head_eq
      subst s
      simp only [cycleHelper]
      split_ifs with hvs hclose
      · exact List.nodup_singleton _
      · obtain ⟨hlast, hno_ret, hblk⟩ := hext hvs
        have hp' := validPrefix_extend hnoloop hp hvs hlast hno_ret hblk
        rw [cycleHelper_step_cons_eq]
        exact ih start (start :: rest ++ [v]) start hp' (fun _ ↦ by simpa using hclose)
          (fun h ↦ (h rfl).elim)
      · obtain ⟨hlast, hno_ret, hblk⟩ := hext hvs
        have hp' := validPrefix_extend hnoloop hp hvs hlast hno_ret hblk
        rw [List.nodup_flatMap]
        refine ⟨fun c hc ↦ ?_, ?_⟩
        · split_ifs with hle
          · have hvc : G.Adj v c := mem_outEdges_iff.mp hc
            have hcs : c ≠ start := fun h ↦ hclose (decide_eq_true (h ▸ hvc))
            have hblk_c : expectedBlocks G start (start :: rest ++ [v]) c ≤ 1 := by
              rwa [expectedBlocks_step_cons] at hle
            rw [cycleHelper_step_cons_eq]
            exact ih start (start :: rest ++ [v]) c hp' (fun h ↦ (hcs h).elim)
              (fun _ ↦ ⟨by simpa using hvc, by simpa using hclose, hblk_c⟩)
          · exact List.nodup_nil
        · refine (nodup_outEdges G v).imp_of_mem fun {c₁ c₂} hc₁ hc₂ hne cyc hmem1 hmem2 ↦ ?_
          dsimp only at hmem1 hmem2
          split_ifs at hmem1 with hle1
          · split_ifs at hmem2 with hle2
            · have hpref : ∀ c, c ∈ outEdges G v →
                  updateBlocks G true v 1 (expectedBlocks G start (start :: rest)) c ≤ 1 →
                  cyc ∈ cycleHelper G fuel (start :: rest ++ [v])
                    (updateBlocks G true v 1 (expectedBlocks G start (start :: rest))) c →
                  (start :: rest ++ [v]) ++ [c] <+: cyc := by
                intro c hc hle hmem
                have hvc : G.Adj v c := mem_outEdges_iff.mp hc
                have hcs : c ≠ start := fun h ↦ hclose (decide_eq_true (h ▸ hvc))
                have hblk_c : expectedBlocks G start (start :: rest ++ [v]) c ≤ 1 := by
                  rwa [expectedBlocks_step_cons] at hle
                rw [cycleHelper_step_cons_eq] at hmem
                exact cycleHelper_prefix_of_mem hnoloop hp' hcs (by simpa using hvc)
                  (by simpa using hclose) hblk_c hmem
              obtain ⟨t₁, ht₁⟩ := hpref c₁ hc₁ hle1 hmem1
              obtain ⟨t₂, ht₂⟩ := hpref c₂ hc₂ hle2 hmem2
              have heq := ht₁.trans ht₂.symm
              simp only [List.append_assoc, List.append_cancel_left_eq,
                List.singleton_append] at heq
              exact hne (List.cons.inj (List.cons.inj heq).2).1
            · simp at hmem2
          · simp at hmem1

/-- **Algorithm 1 Duplicate-Freeness (`main.tex:179-241`)**: `enumChordlessCycles G` emits each
canonical chordless cycle at most once. -/
theorem enumChordlessCycles_nodup {G : Digraph (Fin n)} [DecidableRel G.Adj]
    (hnoloop : ∀ x, ¬ G.Adj x x) :
    (enumChordlessCycles G).Nodup := by
  rw [enumChordlessCycles, List.nodup_flatMap]
  refine ⟨fun start _ ↦ ?_, ?_⟩
  · have hcongr : cycleHelper G (n + 1) [] (initBlocks n start) start =
        cycleHelper G (n + 1) [] (expectedBlocks G start []) start :=
      cycleHelper_congr_blocks (n + 1) start [] _ _ start (Or.inl ⟨rfl, rfl⟩)
        (expectedBlocks_init G start)
    rw [hcongr]
    simp only [cycleHelper, hnoloop start, decide_false, Bool.false_eq_true, ↓reduceIte,
      List.nodup_flatMap]
    have hp0 : ValidPrefix G start [start] := validPrefix_singleton G start
    refine ⟨fun c hc ↦ ?_, ?_⟩
    · split_ifs with hle
      · have hsc : G.Adj start c := mem_outEdges_iff.mp hc
        have hcs : c ≠ start := fun h ↦ hnoloop start (h ▸ hsc)
        have hblk_c : expectedBlocks G start [start] c ≤ 1 := by
          rwa [expectedBlocks_step_nil] at hle
        rw [cycleHelper_step_nil_eq]
        exact cycleHelper_nodup_aux hnoloop n start [start] c hp0 (fun h ↦ (hcs h).elim)
          (fun _ ↦ ⟨by simpa using hsc, by simpa using hnoloop start, hblk_c⟩)
      · exact List.nodup_nil
    · refine (nodup_outEdges G start).imp_of_mem fun {c₁ c₂} hc₁ hc₂ hne cyc hmem1 hmem2 ↦ ?_
      dsimp only at hmem1 hmem2
      split_ifs at hmem1 with hle1
      · split_ifs at hmem2 with hle2
        · have hpref : ∀ c, c ∈ outEdges G start →
              updateBlocks G false start 1 (expectedBlocks G start []) c ≤ 1 →
              cyc ∈ cycleHelper G n [start]
                (updateBlocks G false start 1 (expectedBlocks G start [])) c →
              [start, c] <+: cyc := by
            intro c hc hle hmem
            have hsc : G.Adj start c := mem_outEdges_iff.mp hc
            have hcs : c ≠ start := fun h ↦ hnoloop start (h ▸ hsc)
            have hblk_c : expectedBlocks G start [start] c ≤ 1 := by
              rwa [expectedBlocks_step_nil] at hle
            rw [cycleHelper_step_nil_eq] at hmem
            exact cycleHelper_prefix_of_mem hnoloop hp0 hcs (by simpa using hsc)
              (by simpa using hnoloop start) hblk_c hmem
          obtain ⟨t₁, ht₁⟩ := hpref c₁ hc₁ hle1 hmem1
          obtain ⟨t₂, ht₂⟩ := hpref c₂ hc₂ hle2 hmem2
          have heq := ht₁.trans ht₂.symm
          simp only [List.cons_append, List.cons.injEq] at heq
          exact hne heq.2.1
        · simp at hmem2
      · simp at hmem1
  · refine (List.nodup_finRange n).imp_of_mem fun {s₁ s₂} _ _ hne cyc hm1 hm2 ↦ ?_
    have h1 := (cycleHelper_init_sound hnoloop hm1).2.1
    have h2 := (cycleHelper_init_sound hnoloop hm2).2.1
    exact hne (Option.some_injective _ (h1.symm.trans h2))

/-! ### Budgeted-Algorithm Equivalence & Concrete Execution Witness -/

private lemma cycleHelperBudgeted_foldl_noop {G : Digraph (Fin n)} [DecidableRel G.Adj]
    (budget fuel : ℕ) (path' : List (Fin n)) (m : List (Fin n)) (s : EnumState n)
    (hs : s.nodeCount > budget) :
    m.foldl (fun acc d ↦
      if acc.nodeCount > budget then acc
      else if acc.blocks d ≤ 1 then cycleHelperBudgeted G budget fuel path' d acc
      else acc) s = s := by
  induction m with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.foldl_cons, hs, ↓reduceIte]
    exact ih

private lemma cycleHelperBudgeted_foldl_spec {G : Digraph (Fin n)} [DecidableRel G.Adj]
    (budget fuel : ℕ) (path' : List (Fin n))
    (hstep : ∀ (v : Fin n) (st : EnumState n),
      let res := cycleHelperBudgeted G budget fuel path' v st
      (res.nodeCount ≤ budget →
        res.blocks = st.blocks ∧
        res.cycles = st.cycles ++ cycleHelper G fuel path' st.blocks v) ∧
      (∀ cyc ∈ res.cycles, cyc ∈ st.cycles ∨ cyc ∈ cycleHelper G fuel path' st.blocks v))
    (l : List (Fin n)) (st0 : EnumState n) :
    let res := l.foldl (fun acc c ↦
      if acc.nodeCount > budget then acc
      else if acc.blocks c ≤ 1 then
        cycleHelperBudgeted G budget fuel path' c acc
      else acc) st0
    (res.nodeCount ≤ budget →
      res.blocks = st0.blocks ∧
      res.cycles = st0.cycles ++ l.flatMap fun c ↦
        if st0.blocks c ≤ 1 then cycleHelper G fuel path' st0.blocks c else []) ∧
    (∀ cyc ∈ res.cycles, cyc ∈ st0.cycles ∨
      cyc ∈ l.flatMap fun c ↦
        if st0.blocks c ≤ 1 then cycleHelper G fuel path' st0.blocks c else []) := by
  induction l generalizing st0 with
  | nil => simp
  | cons c cs ih_l =>
    simp only [List.foldl_cons, List.flatMap_cons]
    by_cases h0 : st0.nodeCount > budget
    · simp only [h0, ↓reduceIte, cycleHelperBudgeted_foldl_noop budget fuel path' cs st0 h0]
      exact ⟨fun hle ↦ by omega, fun cyc hcyc ↦ Or.inl hcyc⟩
    · simp only [h0, ↓reduceIte]
      by_cases hle_c : st0.blocks c ≤ 1
      · simp only [hle_c, ↓reduceIte]
        have hc_spec := hstep c st0
        dsimp only at hc_spec
        set st1 := cycleHelperBudgeted G budget fuel path' c st0
        by_cases h1 : st1.nodeCount > budget
        · rw [cycleHelperBudgeted_foldl_noop budget fuel path' cs st1 h1]
          refine ⟨fun hle ↦ by omega, fun cyc hcyc ↦ ?_⟩
          rcases hc_spec.2 cyc hcyc with h | h
          · exact Or.inl h
          · exact Or.inr (List.mem_append_left _ h)
        · obtain ⟨hblk1, hcyc1⟩ := hc_spec.1 (Nat.le_of_not_lt h1)
          have hrest := ih_l st1
          dsimp only at hrest
          refine ⟨fun hle ↦ ?_, fun cyc hcyc ↦ ?_⟩
          · obtain ⟨hblk2, hcyc2⟩ := hrest.1 hle
            exact ⟨hblk2.trans hblk1, by rw [hcyc2, hcyc1, hblk1, List.append_assoc]⟩
          · rcases hrest.2 cyc hcyc with h1' | h2'
            · rcases hc_spec.2 cyc h1' with h0' | hc'
              · exact Or.inl h0'
              · exact Or.inr (List.mem_append_left _ hc')
            · rw [hblk1] at h2'
              exact Or.inr (List.mem_append_right _ h2')
      · simp only [hle_c, ↓reduceIte, List.nil_append]
        exact ih_l st0

/-- Exact relation between `cycleHelperBudgeted` and `cycleHelper`: whenever the node budget is
not exceeded (`res.nodeCount ≤ budget`), `cycleHelperBudgeted` restores `blocks` and appends
precisely `cycleHelper G fuel path st.blocks v` to `st.cycles`. -/
private lemma cycleHelperBudgeted_spec {G : Digraph (Fin n)} [DecidableRel G.Adj] (budget : ℕ) :
    ∀ (fuel : ℕ) (path : List (Fin n)) (v : Fin n) (st : EnumState n),
      let res := cycleHelperBudgeted G budget fuel path v st
      (res.nodeCount ≤ budget →
        res.blocks = st.blocks ∧
        res.cycles = st.cycles ++ cycleHelper G fuel path st.blocks v) ∧
      (∀ cyc ∈ res.cycles, cyc ∈ st.cycles ∨ cyc ∈ cycleHelper G fuel path st.blocks v) := by
  intro fuel
  induction fuel with
  | zero =>
    intro path v st
    simp [cycleHelperBudgeted, cycleHelper]
  | succ fuel ih =>
    intro path v st
    dsimp only [cycleHelperBudgeted, cycleHelper]
    by_cases hover : st.nodeCount + 1 > budget
    · simp only [hover, ↓reduceIte]
      exact ⟨fun hle ↦ by omega, fun cyc hcyc ↦ Or.inl hcyc⟩
    · simp only [hover, ↓reduceIte]
      cases path with
      | nil =>
        dsimp only
        by_cases hloop : G.Adj v v
        · simp only [hloop, decide_true, ↓reduceIte]
          have hsub := ih [v] v ⟨st.nodeCount + 1, updateBlocks G false v 1 st.blocks, st.cycles⟩
          dsimp only at hsub
          by_cases hover3 :
              (cycleHelperBudgeted G budget fuel [v] v
                ⟨st.nodeCount + 1, updateBlocks G false v 1 st.blocks, st.cycles⟩).nodeCount >
                budget
          · simp only [hover3, ↓reduceIte]
            exact ⟨fun hle ↦ by omega, fun cyc hcyc ↦ hsub.2 cyc hcyc⟩
          · simp only [hover3, ↓reduceIte]
            refine ⟨fun _ ↦ ?_, fun cyc hcyc ↦ hsub.2 cyc hcyc⟩
            obtain ⟨hblk, hcyc_eq⟩ := hsub.1 (Nat.le_of_not_lt hover3)
            exact ⟨by rw [hblk, updateBlocks_restore], hcyc_eq⟩
        · simp only [hloop, decide_false, Bool.false_eq_true, ↓reduceIte]
          have hf := cycleHelperBudgeted_foldl_spec budget fuel [v] (ih [v]) (outEdges G v)
            ⟨st.nodeCount + 1, updateBlocks G false v 1 st.blocks, st.cycles⟩
          dsimp only at hf
          split_ifs with hover3
          · exact ⟨fun hle ↦ by omega, fun cyc hcyc ↦ hf.2 cyc hcyc⟩
          · refine ⟨fun _ ↦ ?_, fun cyc hcyc ↦ hf.2 cyc hcyc⟩
            obtain ⟨hblk, hcyc_eq⟩ := hf.1 (by omega)
            exact ⟨by rw [hblk, updateBlocks_restore], hcyc_eq⟩
      | cons s rest =>
        dsimp only
        by_cases hvs : v = s
        · simp only [hvs, ↓reduceIte]
          exact ⟨fun _ ↦ ⟨trivial, trivial⟩, fun cyc hcyc ↦ List.mem_append.mp hcyc⟩
        · simp only [hvs, ↓reduceIte]
          by_cases hret : G.Adj v s
          · simp only [hret, decide_true, ↓reduceIte]
            have hsub := ih (s :: rest ++ [v]) s
              ⟨st.nodeCount + 1, updateBlocks G true v 1 st.blocks, st.cycles⟩
            dsimp only at hsub
            split_ifs with hover3
            · exact ⟨fun hle ↦ by omega, fun cyc hcyc ↦ hsub.2 cyc hcyc⟩
            · refine ⟨fun _ ↦ ?_, fun cyc hcyc ↦ hsub.2 cyc hcyc⟩
              obtain ⟨hblk, hcyc_eq⟩ := hsub.1 (by omega)
              exact ⟨by rw [hblk, updateBlocks_restore], hcyc_eq⟩
          · simp only [hret, decide_false, Bool.false_eq_true, ↓reduceIte]
            have hf := cycleHelperBudgeted_foldl_spec budget fuel (s :: rest ++ [v])
              (ih (s :: rest ++ [v])) (outEdges G v)
              ⟨st.nodeCount + 1, updateBlocks G true v 1 st.blocks, st.cycles⟩
            dsimp only at hf
            split_ifs with hover3
            · exact ⟨fun hle ↦ by omega, fun cyc hcyc ↦ hf.2 cyc hcyc⟩
            · refine ⟨fun _ ↦ ?_, fun cyc hcyc ↦ hf.2 cyc hcyc⟩
              obtain ⟨hblk, hcyc_eq⟩ := hf.1 (by omega)
              exact ⟨by rw [hblk, updateBlocks_restore], hcyc_eq⟩

/-- **Algorithm 1 Budgeted Correctness (`main.tex:182-197`)**:
(1) every cycle emitted by `enumChordlessCyclesBudgeted G budget` is a genuine chordless cycle
(even when the node budget is exceeded);
(2) whenever `enumChordlessCyclesBudgeted G budget` returns `completed = true`, its output equals
`enumChordlessCycles G` (hence is complete and duplicate-free). -/
theorem enumChordlessCyclesBudgeted_spec {G : Digraph (Fin n)} [DecidableRel G.Adj]
    (hnoloop : ∀ x, ¬ G.Adj x x) (budget : ℕ) :
    (∀ cyc ∈ (enumChordlessCyclesBudgeted G budget).2, IsChordlessCycle G cyc) ∧
    ((enumChordlessCyclesBudgeted G budget).1 = true →
      (enumChordlessCyclesBudgeted G budget).2 = enumChordlessCycles G) := by
  -- Prove invariant over prefixes `(List.finRange n).take k`.
  have hprefix : ∀ k : ℕ, k ≤ n →
      let l := (List.finRange n).take k
      let res := l.foldl (fun st start ↦
        if st.nodeCount > budget then st
        else
          let st0 := { st with blocks := Function.update st.blocks start (-3 * (n : ℤ)) }
          let st1 := cycleHelperBudgeted G budget (n + 1) [] start st0
          if st1.nodeCount > budget then st1
          else { st1 with blocks := Function.update st1.blocks start 1 }) ⟨0, fun _ ↦ 0, []⟩
      (res.nodeCount ≤ budget →
        (∀ u : Fin n, res.blocks u = if u.val < k then 1 else 0) ∧
        res.cycles = l.flatMap fun start ↦ cycleHelper G (n + 1) [] (initBlocks n start) start) ∧
      (∀ cyc ∈ res.cycles,
        cyc ∈ l.flatMap fun start ↦ cycleHelper G (n + 1) [] (initBlocks n start) start) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp
    | succ k ih =>
      intro hk
      have htake : (List.finRange n).take (k + 1) =
          (List.finRange n).take k ++ [⟨k, hk⟩] := by
        rw [List.take_succ_eq_append_getElem (by simp; omega)]
        simp
      dsimp only
      rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil,
        List.flatMap_append, List.flatMap_singleton]
      have hprev := ih (by omega)
      dsimp only at hprev
      set st := ((List.finRange n).take k).foldl (fun st start ↦
        if st.nodeCount > budget then st
        else
          let st0 := { st with blocks := Function.update st.blocks start (-3 * (n : ℤ)) }
          let st1 := cycleHelperBudgeted G budget (n + 1) [] start st0
          if st1.nodeCount > budget then st1
          else { st1 with blocks := Function.update st1.blocks start 1 }) ⟨0, fun _ ↦ 0, []⟩
      by_cases h0 : st.nodeCount > budget
      · simp only [h0, ↓reduceIte]
        exact ⟨fun hle ↦ by omega, fun cyc hcyc ↦ List.mem_append_left _ (hprev.2 cyc hcyc)⟩
      · simp only [h0, ↓reduceIte]
        obtain ⟨hblk_st, hcyc_st⟩ := hprev.1 (by omega)
        set s : Fin n := ⟨k, hk⟩
        have hupd_eq : Function.update st.blocks s (-3 * (n : ℤ)) = initBlocks n s := by
          funext u
          by_cases hus : u = s
          · subst hus; simp [initBlocks]
          · simp only [Function.update_of_ne hus, hblk_st u, initBlocks, hus, ↓reduceIte]
            have hlt_iff : u < s ↔ u.val < k := Iff.rfl
            simp [hlt_iff]
        have hstep := cycleHelperBudgeted_spec (G := G) budget (n + 1) [] s
          ⟨st.nodeCount, initBlocks n s, st.cycles⟩
        dsimp only at hstep
        rw [hupd_eq]
        split_ifs with h1
        · refine ⟨fun hle ↦ by omega, fun cyc hcyc ↦ ?_⟩
          rcases hstep.2 cyc hcyc with h | h
          · exact List.mem_append_left _ (hprev.2 cyc h)
          · exact List.mem_append_right _ h
        · obtain ⟨hblk1, hcyc1⟩ := hstep.1 (Nat.le_of_not_lt h1)
          refine ⟨fun _ ↦ ⟨?_, ?_⟩, fun cyc hcyc ↦ ?_⟩
          · intro u
            by_cases hus : u = s
            · subst hus; simp [s]
            · dsimp only
              rw [Function.update_of_ne hus, hblk1]
              have hne_val : u.val ≠ k := fun h ↦ hus (Fin.ext h)
              have hlt_iff : u.val < k + 1 ↔ u.val < k := by omega
              simp [initBlocks, hus, hlt_iff, Fin.lt_def, s]
          · dsimp only
            rw [hcyc1, hcyc_st]
          · dsimp only at hcyc
            rcases hstep.2 cyc hcyc with h | h
            · exact List.mem_append_left _ (hprev.2 cyc h)
            · exact List.mem_append_right _ h
  have hfull := hprefix n le_rfl
  have htake_n : (List.finRange n).take n = List.finRange n :=
    List.take_of_length_le (by simp)
  dsimp only at hfull
  rw [htake_n] at hfull
  refine ⟨fun cyc hcyc ↦ ?_, fun hcomp ↦ ?_⟩
  · exact (enumChordlessCycles_sound hnoloop (hfull.2 cyc hcyc)).1
  · have hle : ((List.finRange n).foldl (fun st start ↦
        if st.nodeCount > budget then st
        else
          let st0 := { st with blocks := Function.update st.blocks start (-3 * (n : ℤ)) }
          let st1 := cycleHelperBudgeted G budget (n + 1) [] start st0
          if st1.nodeCount > budget then st1
          else { st1 with blocks := Function.update st1.blocks start 1 })
        ⟨0, fun _ ↦ 0, []⟩).nodeCount ≤ budget := by
      simpa [enumChordlessCyclesBudgeted] using hcomp
    exact (hfull.1 hle).2

/-- Concrete executable witness: on the 4-cycle `0 → 1 → 2 → 3 → 0` with chord `0 → 2`,
`enumChordlessCycles` emits solely the unique chordless cycle `[[0, 2, 3]]` (skipping the chorded
4-cycle `[0, 1, 2, 3]`), and `enumChordlessCyclesBudgeted` with budget `100` succeeds with the
exact same output. -/
theorem enumChordlessCycles_chorded_four_cycle_witness :
    let adj : Fin 4 → Fin 4 → Bool := fun u v ↦
      (u == 0 && v == 1) || (u == 1 && v == 2) || (u == 2 && v == 3) ||
      (u == 3 && v == 0) || (u == 0 && v == 2)
    let G : Digraph (Fin 4) := ⟨fun u v ↦ adj u v = true⟩
    let dec : DecidableRel G.Adj := fun u v ↦ inferInstanceAs (Decidable (adj u v = true))
    @enumChordlessCycles 4 G dec = [[0, 2, 3]] ∧
    @enumChordlessCyclesBudgeted 4 G dec 100 = (true, [[0, 2, 3]]) := by
  decide

end Papers.arxiv_2208_01119
