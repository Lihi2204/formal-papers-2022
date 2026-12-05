module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jishnu Roychoudhury, Jatin Yadav,
   "Efficient Algorithms for Sorting in Trees", arXiv:2205.15912,
   https://arxiv.org/abs/2205.15912. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Papers.arxiv_2205_15912.Defs

import Mathlib.Tactic.Linarith

/-!
# DFS Interval Representation and Constant-Time Comparison Queries (`arXiv:2205.15912`)

This module formalizes Stage 2 of the tree-sorting pipeline from Section 2 (L149–L153) and
Appendix B (`CONSTRUCT-REPRESENTATION`, `DFS`, `COMPARISON-QUERY`, L618–L681) of
*Efficient Algorithms for Sorting in Trees* (`arXiv:2205.15912`):

- `DFSState`, `dfsVisit`, and `constructRepresentation`: `TimeM ℕ`-instrumented depth-first
  search recording discovery (`startTime`) and finish (`endTime`) timestamps in `O(|H|)` time.
- `dfsVisit_spec` and `constructRepresentation_spec`: the parenthesis/interval theorem showing
  that for all `u, v ∈ H`, `v ≤ u ↔ s u ≤ s v ∧ e v ≤ e u` and
  `v < u ↔ s u < s v ∧ e v < e u`, with exact linear time bound `≤ 3 * |H|`.
- `comparisonQueryRepaired` and `comparisonQueryLiteral`: constant-time comparison query
  answering (`CompDataStructure`), including the exact agreement of `comparisonQueryRepaired`
  on all pairs `H × H`, agreement of `comparisonQueryLiteral` on all distinct pairs `u ≠ v`,
  and the compiling witness `comparisonQueryLiteral_self_ne_oracle` documenting the diagonal
  `u = v` boundary discrepancy in Section 2 (L151) and Appendix B (L672–L677).
-/

public section

namespace Papers.arxiv_2205_15912

open Cslib.Algorithms.Lean

/-! ## 1. DFS State and Instrumented Traversal (Appendix B, L622–L658) -/

/-- State maintained by `DFS` (Appendix B, L645): global clock `t`, discovery-time map `s`,
finish-time map `e`, and visited vertex set `V`. -/
@[ext]
structure DFSState (T : Type*) where
  /-- Current DFS clock value (initialized to `1`). -/
  clock : ℕ
  /-- Discovery time `s_v` of each vertex. -/
  startTime : T → ℕ
  /-- Finish time `e_v` of each vertex. -/
  endTime : T → ℕ
  /-- Set of visited vertices `V`. -/
  visited : Finset T

/-- Initial state of `CONSTRUCT-REPRESENTATION` (Appendix B, L630–L633): clock `t = 1`, zero
start/end arrays, empty visited set. -/
@[expose] def DFSState.init (T : Type*) : DFSState T where
  clock := 1
  startTime := fun _ ↦ 0
  endTime := fun _ ↦ 0
  visited := ∅

/-- `TimeM ℕ`-instrumented `DFS` traversal (Appendix B, L639–L658) with structural recursion
budget `fuel`. Charges 1 tick for entry, 1 tick per outgoing adjacency entry checked, and 1 tick
for exit. -/
@[expose] def dfsVisit {T : Type*} [DecidableEq T] (adj : T → List T) :
    ℕ → T → DFSState T → TimeM ℕ (DFSState T)
  | 0, _, st => pure st
  | fuel + 1, r, st =>
    if r ∈ st.visited then
      pure st
    else do
      TimeM.tick 1
      let st₁ : DFSState T :=
        { clock := st.clock + 1
          startTime := Function.update st.startTime r st.clock
          endTime := st.endTime
          visited := insert r st.visited }
      let st₂ ← (adj r).foldlM (fun acc a ↦ do
          TimeM.tick 1
          if a ∈ acc.visited then pure acc else dfsVisit adj fuel a acc) st₁
      TimeM.tick 1
      pure
        { clock := st₂.clock + 1
          startTime := st₂.startTime
          endTime := Function.update st₂.endTime r st₂.clock
          visited := st₂.visited }

/-- **Algorithm `CONSTRUCT-REPRESENTATION` (Appendix B, L622–L637)**: given vertex set `H`,
root `r`, and children adjacency lists `adj`, runs `DFS` from `r` with budget `H.card` and
returns `(startTime, endTime)` in `TimeM ℕ`. -/
@[expose] def constructRepresentation {T : Type*} [DecidableEq T] (H : Finset T) (r : T)
    (adj : T → List T) : TimeM ℕ ((T → ℕ) × (T → ℕ)) := do
  let st ← dfsVisit adj H.card r (DFSState.init T)
  pure (st.startTime, st.endTime)

/-- Children adjacency list validity on `H`: for every `u ∈ H`, `adj u` is duplicate-free and
contains precisely the children of `u` in `H`. -/
@[expose] def IsChildrenAdj {T : Type*} [PartialOrder T] (H : Finset T) (adj : T → List T) :
    Prop :=
  ∀ u ∈ H, (adj u).Nodup ∧ ∀ v, v ∈ adj u ↔ IsChildIn H u v

/-! ## 2. Correctness and Linear Time Complexity of `DFS` -/

section DFSProof

variable {T : Type*} [PartialOrder T] [DecidableEq T]

/-- Postcondition invariant of a completed `dfsVisit` on the subtree of `u`. -/
private structure SubtreeDFSSpec (H : Finset T) (u : T) (st st' : DFSState T) (t : ℕ) : Prop where
  visited_eq : st'.visited = st.visited ∪ subtree H u
  clock_eq : st'.clock = st.clock + 2 * (subtree H u).card
  start_outside : ∀ z, z ∉ subtree H u → st'.startTime z = st.startTime z
  end_outside : ∀ z, z ∉ subtree H u → st'.endTime z = st.endTime z
  bounds : ∀ v ∈ subtree H u,
    st.clock ≤ st'.startTime v ∧ st'.startTime v < st'.endTime v ∧ st'.endTime v < st'.clock
  start_root : st'.startTime u = st.clock
  end_root : st'.endTime u + 1 = st'.clock
  le_iff : ∀ v ∈ subtree H u, ∀ w ∈ subtree H u,
    w ≤ v ↔ st'.startTime v ≤ st'.startTime w ∧ st'.endTime w ≤ st'.endTime v
  lt_iff : ∀ v ∈ subtree H u, ∀ w ∈ subtree H u,
    w < v ↔ st'.startTime v < st'.startTime w ∧ st'.endTime w < st'.endTime v
  time_le : t ≤ 3 * (subtree H u).card - 1

/-- Auxiliary invariant across the child-list fold inside `dfsVisit`. -/
private structure ChildrenFoldSpec (H : Finset T) (cs : List T) (st₀ st : DFSState T)
    (t : ℕ) : Prop where
  visited_eq : st.visited = st₀.visited ∪ cs.toFinset.biUnion (subtree H)
  clock_eq : st.clock = st₀.clock + 2 * (cs.toFinset.biUnion (subtree H)).card
  start_outside : ∀ z, z ∉ cs.toFinset.biUnion (subtree H) → st.startTime z = st₀.startTime z
  end_outside : ∀ z, z ∉ cs.toFinset.biUnion (subtree H) → st.endTime z = st₀.endTime z
  bounds : ∀ v ∈ cs.toFinset.biUnion (subtree H),
    st₀.clock ≤ st.startTime v ∧ st.startTime v < st.endTime v ∧ st.endTime v < st.clock
  le_iff : ∀ v ∈ cs.toFinset.biUnion (subtree H), ∀ w ∈ cs.toFinset.biUnion (subtree H),
    w ≤ v ↔ st.startTime v ≤ st.startTime w ∧ st.endTime w ≤ st.endTime v
  lt_iff : ∀ v ∈ cs.toFinset.biUnion (subtree H), ∀ w ∈ cs.toFinset.biUnion (subtree H),
    w < v ↔ st.startTime v < st.startTime w ∧ st.endTime w < st.endTime v
  time_le : t ≤ 3 * (cs.toFinset.biUnion (subtree H)).card

private theorem foldlM_children_spec (hT : IsTreePoset T) {H : Finset T} {adj : T → List T}
    {u : T} {fuel : ℕ}
    (ih : ∀ c ∈ children H u, ∀ st : DFSState T,
      Disjoint (subtree H c) st.visited →
      SubtreeDFSSpec H c st (dfsVisit adj fuel c st).ret (dfsVisit adj fuel c st).time)
    (cs : List T) (hnd : cs.Nodup) (hcs : ∀ c ∈ cs, IsChildIn H u c)
    (st₀ : DFSState T) (hdisj : Disjoint (cs.toFinset.biUnion (subtree H)) st₀.visited) :
    let res := cs.foldlM (fun (acc : DFSState T) (a : T) ↦ do
      TimeM.tick 1
      if a ∈ acc.visited then pure acc else dfsVisit adj fuel a acc) st₀
    ChildrenFoldSpec H cs st₀ res.ret res.time := by
  induction cs generalizing st₀ with
  | nil =>
    refine ⟨by simp, by simp, fun _ _ ↦ rfl, fun _ _ ↦ rfl, by simp, by simp, by simp, by simp⟩
  | cons c cs ihcs =>
    rw [List.nodup_cons] at hnd
    obtain ⟨hc_notMem, hcs_nd⟩ := hnd
    have hc_child : IsChildIn H u c := hcs c (List.mem_cons_self ..)
    have hcs_child : ∀ c' ∈ cs, IsChildIn H u c' :=
      fun c' hc' ↦ hcs c' (List.mem_cons_of_mem c hc')
    have hU_eq : (c :: cs).toFinset.biUnion (subtree H) =
        subtree H c ∪ cs.toFinset.biUnion (subtree H) := by
      simp [List.toFinset_cons, Finset.biUnion_insert]
    have hdisj_c_cs : Disjoint (subtree H c) (cs.toFinset.biUnion (subtree H)) := by
      rw [Finset.disjoint_biUnion_right]
      intro c' hc'
      have hc'mem : c' ∈ cs := List.mem_toFinset.mp hc'
      have hne : c ≠ c' := fun heq ↦ hc_notMem (heq ▸ hc'mem)
      exact hT.disjoint_subtree_of_children hc_child (hcs_child c' hc'mem) hne
    have hdisj_c_st₀ : Disjoint (subtree H c) st₀.visited := by
      rw [hU_eq, Finset.disjoint_union_left] at hdisj
      exact hdisj.1
    have hdisj_cs_st₀ : Disjoint (cs.toFinset.biUnion (subtree H)) st₀.visited := by
      rw [hU_eq, Finset.disjoint_union_left] at hdisj
      exact hdisj.2
    have hc_not_vis : c ∉ st₀.visited :=
      Finset.disjoint_left.mp hdisj_c_st₀ (self_mem_subtree hc_child.2.1)
    have hspec_c := ih c (mem_children_iff.mpr hc_child) st₀ hdisj_c_st₀
    set st₁ := (dfsVisit adj fuel c st₀).ret
    have hdisj_cs_st₁ : Disjoint (cs.toFinset.biUnion (subtree H)) st₁.visited := by
      rw [hspec_c.visited_eq, Finset.disjoint_union_right]
      exact ⟨hdisj_cs_st₀, hdisj_c_cs.symm⟩
    have hspec_cs := ihcs hcs_nd hcs_child st₁ hdisj_cs_st₁
    -- Unfold one step of foldlM:
    have hstep_ret :
        ((c :: cs).foldlM (fun (acc : DFSState T) (a : T) ↦ do
          TimeM.tick 1
          if a ∈ acc.visited then pure acc else dfsVisit adj fuel a acc) st₀).ret =
        (cs.foldlM (fun (acc : DFSState T) (a : T) ↦ do
          TimeM.tick 1
          if a ∈ acc.visited then pure acc else dfsVisit adj fuel a acc) st₁).ret := by
      simp [List.foldlM_cons, hc_not_vis, st₁]
    have hstep_time :
        ((c :: cs).foldlM (fun (acc : DFSState T) (a : T) ↦ do
          TimeM.tick 1
          if a ∈ acc.visited then pure acc else dfsVisit adj fuel a acc) st₀).time =
        1 + (dfsVisit adj fuel c st₀).time +
        (cs.foldlM (fun (acc : DFSState T) (a : T) ↦ do
          TimeM.tick 1
          if a ∈ acc.visited then pure acc else dfsVisit adj fuel a acc) st₁).time := by
      simp [List.foldlM_cons, hc_not_vis, st₁, add_assoc]
    dsimp only
    rw [hstep_ret, hstep_time]
    set res₂ := cs.foldlM (fun (acc : DFSState T) (a : T) ↦ do
      TimeM.tick 1
      if a ∈ acc.visited then pure acc else dfsVisit adj fuel a acc) st₁
    have hcard_union : ((c :: cs).toFinset.biUnion (subtree H)).card =
        (subtree H c).card + (cs.toFinset.biUnion (subtree H)).card := by
      rw [hU_eq, Finset.card_union_of_disjoint hdisj_c_cs]
    -- Helper: elements of `subtree H c` and `cs.biUnion` are incomparable:
    have hincomp : ∀ v ∈ subtree H c, ∀ w ∈ cs.toFinset.biUnion (subtree H),
        ¬ (v ≤ w) ∧ ¬ (w ≤ v) := by
      intro v hv w hw
      obtain ⟨c', hc'mem, hw'⟩ := Finset.mem_biUnion.mp hw
      have hc' : c' ∈ cs := List.mem_toFinset.mp hc'mem
      have hne : c ≠ c' := fun heq ↦ hc_notMem (heq ▸ hc')
      have hdisj_cc' := hT.disjoint_subtree_of_children hc_child (hcs_child c' hc') hne
      constructor
      · intro hvw
        have hvc' : v ∈ subtree H c' :=
          mem_subtree.mpr ⟨(mem_subtree.mp hv).1, le_trans hvw (mem_subtree.mp hw').2⟩
        exact Finset.disjoint_left.mp hdisj_cc' hv hvc'
      · intro hwv
        have hwc : w ∈ subtree H c :=
          mem_subtree.mpr ⟨(mem_subtree.mp hw').1, le_trans hwv (mem_subtree.mp hv).2⟩
        exact Finset.disjoint_left.mp hdisj_cc' hwc hw'
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hspec_cs.visited_eq, hspec_c.visited_eq, hU_eq, Finset.union_assoc]
    · rw [hspec_cs.clock_eq, hspec_c.clock_eq, hcard_union]
      omega
    · intro z hz
      rw [hU_eq, Finset.mem_union, not_or] at hz
      rw [hspec_cs.start_outside z hz.2, hspec_c.start_outside z hz.1]
    · intro z hz
      rw [hU_eq, Finset.mem_union, not_or] at hz
      rw [hspec_cs.end_outside z hz.2, hspec_c.end_outside z hz.1]
    · intro v hv
      rw [hU_eq, Finset.mem_union] at hv
      have hclk1 : st₁.clock = st₀.clock + 2 * (subtree H c).card := hspec_c.clock_eq
      have hclk2 : res₂.ret.clock = st₁.clock + 2 * (cs.toFinset.biUnion (subtree H)).card :=
        hspec_cs.clock_eq
      rcases hv with hvc | hvcs
      · have hnotcs : v ∉ cs.toFinset.biUnion (subtree H) :=
          Finset.disjoint_left.mp hdisj_c_cs hvc
        rw [hspec_cs.start_outside v hnotcs, hspec_cs.end_outside v hnotcs]
        have hb : st₀.clock ≤ st₁.startTime v ∧ st₁.startTime v < st₁.endTime v ∧
            st₁.endTime v < st₁.clock := hspec_c.bounds v hvc
        omega
      · have hb : st₁.clock ≤ res₂.ret.startTime v ∧ res₂.ret.startTime v < res₂.ret.endTime v ∧
            res₂.ret.endTime v < res₂.ret.clock := hspec_cs.bounds v hvcs
        omega
    · intro v hv w hw
      rw [hU_eq, Finset.mem_union] at hv hw
      rcases hv with hvc | hvcs <;> rcases hw with hwc | hwcs
      · have hvn : v ∉ cs.toFinset.biUnion (subtree H) := Finset.disjoint_left.mp hdisj_c_cs hvc
        have hwn : w ∉ cs.toFinset.biUnion (subtree H) := Finset.disjoint_left.mp hdisj_c_cs hwc
        rw [hspec_cs.start_outside v hvn, hspec_cs.end_outside v hvn,
          hspec_cs.start_outside w hwn, hspec_cs.end_outside w hwn]
        exact hspec_c.le_iff v hvc w hwc
      · have hvn : v ∉ cs.toFinset.biUnion (subtree H) := Finset.disjoint_left.mp hdisj_c_cs hvc
        rw [hspec_cs.start_outside v hvn, hspec_cs.end_outside v hvn]
        have hbv := hspec_c.bounds v hvc
        have hbw := hspec_cs.bounds w hwcs
        have hi := (hincomp v hvc w hwcs).2
        constructor
        · intro h; exact absurd h hi
        · rintro ⟨_, h2⟩; omega
      · have hwn : w ∉ cs.toFinset.biUnion (subtree H) := Finset.disjoint_left.mp hdisj_c_cs hwc
        rw [hspec_cs.start_outside w hwn, hspec_cs.end_outside w hwn]
        have hbv := hspec_cs.bounds v hvcs
        have hbw := hspec_c.bounds w hwc
        have hi := (hincomp w hwc v hvcs).1
        constructor
        · intro h; exact absurd h hi
        · rintro ⟨h1, _⟩; omega
      · exact hspec_cs.le_iff v hvcs w hwcs
    · intro v hv w hw
      rw [hU_eq, Finset.mem_union] at hv hw
      rcases hv with hvc | hvcs <;> rcases hw with hwc | hwcs
      · have hvn : v ∉ cs.toFinset.biUnion (subtree H) := Finset.disjoint_left.mp hdisj_c_cs hvc
        have hwn : w ∉ cs.toFinset.biUnion (subtree H) := Finset.disjoint_left.mp hdisj_c_cs hwc
        rw [hspec_cs.start_outside v hvn, hspec_cs.end_outside v hvn,
          hspec_cs.start_outside w hwn, hspec_cs.end_outside w hwn]
        exact hspec_c.lt_iff v hvc w hwc
      · have hvn : v ∉ cs.toFinset.biUnion (subtree H) := Finset.disjoint_left.mp hdisj_c_cs hvc
        rw [hspec_cs.start_outside v hvn, hspec_cs.end_outside v hvn]
        have hbv := hspec_c.bounds v hvc
        have hbw := hspec_cs.bounds w hwcs
        have hi := (hincomp v hvc w hwcs).2
        constructor
        · intro h; exact absurd (le_of_lt h) hi
        · rintro ⟨_, h2⟩; omega
      · have hwn : w ∉ cs.toFinset.biUnion (subtree H) := Finset.disjoint_left.mp hdisj_c_cs hwc
        rw [hspec_cs.start_outside w hwn, hspec_cs.end_outside w hwn]
        have hbv := hspec_cs.bounds v hvcs
        have hbw := hspec_c.bounds w hwc
        have hi := (hincomp w hwc v hvcs).1
        constructor
        · intro h; exact absurd (le_of_lt h) hi
        · rintro ⟨h1, _⟩; omega
      · exact hspec_cs.lt_iff v hvcs w hwcs
    · have ht1 := hspec_c.time_le
      have ht2 := hspec_cs.time_le
      have hcpos : 0 < (subtree H c).card := Finset.card_pos.mpr ⟨c, self_mem_subtree hc_child.2.1⟩
      omega

private theorem dfsVisit_spec_aux (hT : IsTreePoset T) {H : Finset T} {adj : T → List T}
    (hadj : IsChildrenAdj H adj) :
    ∀ (fuel : ℕ) (u : T), u ∈ H → (subtree H u).card ≤ fuel →
      ∀ (st : DFSState T), Disjoint (subtree H u) st.visited →
        SubtreeDFSSpec H u st (dfsVisit adj fuel u st).ret (dfsVisit adj fuel u st).time
  | 0, u, hu, hfuel, _, _ => by
    have hpos : 0 < (subtree H u).card := Finset.card_pos.mpr ⟨u, self_mem_subtree hu⟩
    omega
  | fuel + 1, u, hu, hfuel, st, hdisj => by
    have hu_not_vis : u ∉ st.visited :=
      Finset.disjoint_left.mp hdisj (self_mem_subtree hu)
    have hadj_u := hadj u hu
    have htoFinset : (adj u).toFinset = children H u := by
      ext v
      simp only [List.mem_toFinset, mem_children_iff]
      exact hadj_u.2 v
    have hbiUnion : (adj u).toFinset.biUnion (subtree H) = descendants H u := by
      rw [htoFinset, hT.descendants_eq_biUnion_children hu]
    let st₁ : DFSState T :=
      { clock := st.clock + 1
        startTime := Function.update st.startTime u st.clock
        endTime := st.endTime
        visited := insert u st.visited }
    have hdisj_desc : Disjoint ((adj u).toFinset.biUnion (subtree H)) st₁.visited := by
      rw [hbiUnion, Finset.disjoint_insert_right]
      refine ⟨by simp, Finset.disjoint_of_subset_left ?_ hdisj⟩
      intro z hz
      exact mem_subtree.mpr ⟨(mem_descendants.mp hz).1, le_of_lt (mem_descendants.mp hz).2⟩
    have hih : ∀ c ∈ children H u, ∀ st' : DFSState T,
        Disjoint (subtree H c) st'.visited →
        SubtreeDFSSpec H c st' (dfsVisit adj fuel c st').ret (dfsVisit adj fuel c st').time := by
      intro c hc st' hdisj'
      have hcc := mem_children_iff.mp hc
      have hlt : (subtree H c).card < (subtree H u).card := card_subtree_lt_of_lt hu hcc.2.2.1
      exact dfsVisit_spec_aux hT hadj fuel c hcc.2.1 (by omega) st' hdisj'
    have hfold := foldlM_children_spec hT hih (adj u) hadj_u.1
      (fun c hc ↦ (hadj_u.2 c).mp hc) st₁ hdisj_desc
    set foldRes := (adj u).foldlM (fun acc a ↦ do
      TimeM.tick 1
      if a ∈ acc.visited then pure acc else dfsVisit adj fuel a acc) st₁
    have hret : (dfsVisit adj (fuel + 1) u st).ret =
        { clock := foldRes.ret.clock + 1
          startTime := foldRes.ret.startTime
          endTime := Function.update foldRes.ret.endTime u foldRes.ret.clock
          visited := foldRes.ret.visited } := by
      simp [dfsVisit, hu_not_vis, st₁, foldRes]
    have htime : (dfsVisit adj (fuel + 1) u st).time = 1 + foldRes.time + 1 := by
      simp [dfsVisit, hu_not_vis, st₁, foldRes, add_assoc]
    have hsub_eq : subtree H u = insert u (descendants H u) := subtree_eq_insert_descendants hu
    have hcard_sub : (subtree H u).card = 1 + (descendants H u).card := by
      rw [hsub_eq, Finset.card_insert_of_notMem (by simp)]
      omega
    have hlen_le : (adj u).length ≤ (descendants H u).card := by
      have hlen_eq : (adj u).length = (children H u).card := by
        rw [← htoFinset, List.toFinset_card_of_nodup hadj_u.1]
      rw [hlen_eq]
      refine Finset.card_le_card fun c hc ↦ ?_
      have hcc := mem_children_iff.mp hc
      exact mem_descendants.mpr ⟨hcc.2.1, hcc.2.2.1⟩
    have hu_not_desc : u ∉ (adj u).toFinset.biUnion (subtree H) := by
      rw [hbiUnion]; simp
    have hstart_u : foldRes.ret.startTime u = st.clock := by
      rw [hfold.start_outside u hu_not_desc]
      simp [st₁]
    rw [hret, htime]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only
      rw [hfold.visited_eq, hbiUnion, hsub_eq]
      ext z
      simp only [st₁, Finset.mem_union, Finset.mem_insert]
      tauto
    · dsimp only
      rw [hfold.clock_eq, hbiUnion]
      dsimp only [st₁]
      omega
    · intro z hz
      dsimp only
      have hz_ne : z ≠ u := fun heq ↦ hz (heq.symm ▸ self_mem_subtree hu)
      have hz_nd : z ∉ (adj u).toFinset.biUnion (subtree H) := by
        rw [hbiUnion]
        intro hzd
        exact hz (mem_subtree.mpr ⟨(mem_descendants.mp hzd).1, le_of_lt (mem_descendants.mp hzd).2⟩)
      rw [hfold.start_outside z hz_nd]
      simp [st₁, hz_ne]
    · intro z hz
      dsimp only
      have hz_ne : z ≠ u := fun heq ↦ hz (heq.symm ▸ self_mem_subtree hu)
      have hz_nd : z ∉ (adj u).toFinset.biUnion (subtree H) := by
        rw [hbiUnion]
        intro hzd
        exact hz (mem_subtree.mpr ⟨(mem_descendants.mp hzd).1, le_of_lt (mem_descendants.mp hzd).2⟩)
      rw [Function.update_of_ne hz_ne, hfold.end_outside z hz_nd]
    · intro v hv
      dsimp only
      rw [hsub_eq, Finset.mem_insert] at hv
      rcases hv with rfl | hvd
      · rw [hstart_u, Function.update_self]
        have hclk := hfold.clock_eq
        dsimp only [st₁] at hclk
        omega
      · have hv_ne : v ≠ u := ne_of_lt (mem_descendants.mp hvd).2
        rw [Function.update_of_ne hv_ne]
        have hb := hfold.bounds v (hbiUnion ▸ hvd)
        dsimp only [st₁] at hb
        omega
    · exact hstart_u
    · dsimp only
      rw [Function.update_self]
    · intro v hv w hw
      dsimp only
      rw [hsub_eq, Finset.mem_insert] at hv hw
      rcases hv with hvu | hvd <;> rcases hw with hwu | hwd
      · subst hvu; subst hwu; simp
      · subst hvu
        have hw_ne : w ≠ v := ne_of_lt (mem_descendants.mp hwd).2
        rw [hstart_u, Function.update_self, Function.update_of_ne hw_ne]
        have hbw := hfold.bounds w (hbiUnion ▸ hwd)
        dsimp only [st₁] at hbw
        exact ⟨fun _ ↦ ⟨by omega, by omega⟩, fun _ ↦ le_of_lt (mem_descendants.mp hwd).2⟩
      · subst hwu
        have hv_ne : v ≠ w := ne_of_lt (mem_descendants.mp hvd).2
        rw [hstart_u, Function.update_self, Function.update_of_ne hv_ne]
        have hbv := hfold.bounds v (hbiUnion ▸ hvd)
        dsimp only [st₁] at hbv
        constructor
        · intro huv
          exact absurd huv (not_le_of_gt (mem_descendants.mp hvd).2)
        · rintro ⟨h1, _⟩
          omega
      · have hv_ne : v ≠ u := ne_of_lt (mem_descendants.mp hvd).2
        have hw_ne : w ≠ u := ne_of_lt (mem_descendants.mp hwd).2
        rw [Function.update_of_ne hv_ne, Function.update_of_ne hw_ne]
        exact hfold.le_iff v (hbiUnion ▸ hvd) w (hbiUnion ▸ hwd)
    · intro v hv w hw
      dsimp only
      rw [hsub_eq, Finset.mem_insert] at hv hw
      rcases hv with hvu | hvd <;> rcases hw with hwu | hwd
      · subst hvu; subst hwu; simp
      · subst hvu
        have hw_ne : w ≠ v := ne_of_lt (mem_descendants.mp hwd).2
        rw [hstart_u, Function.update_self, Function.update_of_ne hw_ne]
        have hbw := hfold.bounds w (hbiUnion ▸ hwd)
        dsimp only [st₁] at hbw
        exact ⟨fun _ ↦ ⟨by omega, by omega⟩, fun _ ↦ (mem_descendants.mp hwd).2⟩
      · subst hwu
        have hv_ne : v ≠ w := ne_of_lt (mem_descendants.mp hvd).2
        rw [hstart_u, Function.update_self, Function.update_of_ne hv_ne]
        have hbv := hfold.bounds v (hbiUnion ▸ hvd)
        dsimp only [st₁] at hbv
        constructor
        · intro huv
          exact absurd huv (lt_asymm (mem_descendants.mp hvd).2)
        · rintro ⟨h1, _⟩
          omega
      · have hv_ne : v ≠ u := ne_of_lt (mem_descendants.mp hvd).2
        have hw_ne : w ≠ u := ne_of_lt (mem_descendants.mp hwd).2
        rw [Function.update_of_ne hv_ne, Function.update_of_ne hw_ne]
        exact hfold.lt_iff v (hbiUnion ▸ hvd) w (hbiUnion ▸ hwd)
    · have hft := hfold.time_le
      rw [hbiUnion] at hft
      omega

/-- **Correctness and `O(n)` time complexity of `CONSTRUCT-REPRESENTATION` (Section 2, L149–L153;
Appendix B, L622–L658)**: for a single-rooted tree `H` with root `r` and children adjacency
lists `adj`, `constructRepresentation H r adj` finishes in at most `3 * |H|` steps and produces
interval timestamps `(s, e)` characterizing both `≤` and `<` on `H`. -/
theorem constructRepresentation_spec (hT : IsTreePoset T) {H : Finset T} {r : T}
    (hr : IsMaximalIn H r) (hsingle : SingleRooted H) {adj : T → List T}
    (hadj : IsChildrenAdj H adj) :
    let res := constructRepresentation H r adj
    let s := res.ret.1
    let e := res.ret.2
    res.time ≤ 3 * H.card ∧
    (∀ u ∈ H, s u < e u) ∧
    (∀ u ∈ H, ∀ v ∈ H, v ≤ u ↔ s u ≤ s v ∧ e v ≤ e u) ∧
    (∀ u ∈ H, ∀ v ∈ H, v < u ↔ s u < s v ∧ e v < e u) := by
  have hsub_all : subtree H r = H := by
    obtain ⟨r', hr', htop⟩ := singleRooted_iff_exists_top.mp hsingle
    have hrr' : r = r' := hsingle.unique hr ⟨hr', fun y hy hry ↦ not_le_of_gt hry (htop y hy)⟩
    subst hrr'
    ext x
    simp only [mem_subtree]
    exact ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, htop x hx⟩⟩
  have hspec := dfsVisit_spec_aux hT hadj H.card r hr.1 (by rw [hsub_all])
    (DFSState.init T) (by simp [DFSState.init])
  have hret_eq : (constructRepresentation H r adj).ret =
      ((dfsVisit adj H.card r (DFSState.init T)).ret.startTime,
       (dfsVisit adj H.card r (DFSState.init T)).ret.endTime) := by
    simp [constructRepresentation]
  have htime_eq : (constructRepresentation H r adj).time =
      (dfsVisit adj H.card r (DFSState.init T)).time := by
    simp [constructRepresentation]
  dsimp only
  rw [hret_eq, htime_eq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have ht := hspec.time_le
    rw [hsub_all] at ht
    omega
  · intro u hu
    have hu' : u ∈ subtree H r := by rwa [hsub_all]
    exact (hspec.bounds u hu').2.1
  · intro u hu v hv
    have hu' : u ∈ subtree H r := by rwa [hsub_all]
    have hv' : v ∈ subtree H r := by rwa [hsub_all]
    exact hspec.le_iff u hu' v hv'
  · intro u hu v hv
    have hu' : u ∈ subtree H r := by rwa [hsub_all]
    have hv' : v ∈ subtree H r := by rwa [hsub_all]
    exact hspec.lt_iff u hu' v hv'

end DFSProof

/-! ## 3. Constant-Time Comparison Queries and Formalization Note (Appendix B, L662–L681) -/

/-- **Repaired `COMPARISON-QUERY` (Appendix B, L662–L681)**: answers comparison queries in `O(1)`
time (at most 4 integer comparisons) using strict interval containment `s u < s v ∧ e v < e u`,
matching the irreflexive oracle `compOracleFn` on ALL pairs `(u, v) ∈ H × H` including `u = v`. -/
@[expose] def comparisonQueryRepaired {T : Type*} (s e : T → ℕ) : CompDataStructure T where
  query u v :=
    if s u < s v ∧ e v < e u then .gt
    else if s v < s u ∧ e u < e v then .lt
    else .incomp

/-- **Literal `COMPARISON-QUERY` as printed in Section 2 (L151) and Appendix B (L672–L680)**:
uses non-strict inequalities `s u ≤ s v ∧ e v ≤ e u`. Agrees with `compOracleFn` for all
distinct pairs `u ≠ v`, but returns `.gt` instead of `.incomp` on the diagonal `u = v`. -/
@[expose] def comparisonQueryLiteral {T : Type*} (s e : T → ℕ) : CompDataStructure T where
  query u v :=
    if s u ≤ s v ∧ e v ≤ e u then .gt
    else if s v ≤ s u ∧ e u ≤ e v then .lt
    else .incomp

/-- `comparisonQueryRepaired` produced by `constructRepresentation` is valid on all pairs
`(u, v) ∈ H × H` (exact agreement with `compOracleFn`). -/
theorem comparisonQueryRepaired_valid {T : Type*} [PartialOrder T] [DecidableEq T] [DecidableLT T]
    (hT : IsTreePoset T) {H : Finset T} {r : T} (hr : IsMaximalIn H r) (hsingle : SingleRooted H)
    {adj : T → List T} (hadj : IsChildrenAdj H adj) :
    let res := constructRepresentation H r adj
    (comparisonQueryRepaired res.ret.1 res.ret.2).ValidOn H := by
  obtain ⟨_, _, _, hlt⟩ := constructRepresentation_spec hT hr hsingle hadj
  dsimp only
  intro u hu v hv
  unfold comparisonQueryRepaired
  dsimp only
  exact compOracleFn_eq_ite_lt u v (hlt u hu v hv).symm (hlt v hv u hu).symm

/-- `comparisonQueryLiteral` agrees with `compOracleFn` on every pair of distinct elements
`u ≠ v` in `H`. -/
theorem comparisonQueryLiteral_eq_of_ne {T : Type*} [PartialOrder T] [DecidableEq T]
    [DecidableLT T] (hT : IsTreePoset T) {H : Finset T} {r : T} (hr : IsMaximalIn H r)
    (hsingle : SingleRooted H) {adj : T → List T} (hadj : IsChildrenAdj H adj)
    {u v : T} (hu : u ∈ H) (hv : v ∈ H) (hne : u ≠ v) :
    let res := constructRepresentation H r adj
    (comparisonQueryLiteral res.ret.1 res.ret.2).query u v = compOracleFn u v := by
  obtain ⟨_, _, hle, _⟩ := constructRepresentation_spec hT hr hsingle hadj
  unfold comparisonQueryLiteral
  dsimp only
  have h1 : (v ≤ u) ↔ (v < u) := ⟨fun h ↦ lt_of_le_of_ne h hne.symm, le_of_lt⟩
  have h2 : (u ≤ v) ↔ (u < v) := ⟨fun h ↦ lt_of_le_of_ne h hne, le_of_lt⟩
  exact compOracleFn_eq_ite_lt u v ((hle u hu v hv).symm.trans h1)
    ((hle v hv u hu).symm.trans h2)

/-- **Formalization Note witness (Section 2, L151; Appendix B, L672–L677)**: on the diagonal
`u = v`, the literal non-strict test `s u ≤ s v ∧ e v ≤ e u` returns `.gt` (`≻`), whereas the
irreflexive comparison oracle (Section 2, L121–L134) returns `.incomp` (`∥`). -/
theorem comparisonQueryLiteral_self_ne_oracle {T : Type*} [PartialOrder T] [DecidableLT T]
    (s e : T → ℕ) (u : T) :
    (comparisonQueryLiteral s e).query u u ≠ compOracleFn u u := by
  simp [comparisonQueryLiteral]

/-- Build children adjacency lists from the edge set `E` and vertex list `nodes` in
`O(|nodes| * |E|)` (or using `List` grouping). For a single-rooted tree, `buildAdjFromEdges`
constructs a valid `IsChildrenAdj H` whenever `E = treeEdges H`. -/
@[expose] def buildAdjFromEdges {T : Type*} [DecidableEq T] (nodes : List T)
    (edges : Finset (T × T)) (u : T) : List T :=
  nodes.filter (fun v ↦ (u, v) ∈ edges)

/-- When `edges = treeEdges H` and `nodes` is a duplicate-free enumeration of `H`,
`buildAdjFromEdges nodes edges` is a valid children adjacency list for `H`. -/
theorem isChildrenAdj_buildAdjFromEdges {T : Type*} [PartialOrder T] [DecidableEq T]
    {H : Finset T} {nodes : List T} (hnd : nodes.Nodup) (hmem : ∀ x, x ∈ nodes ↔ x ∈ H) :
    IsChildrenAdj H (buildAdjFromEdges nodes (treeEdges H)) := by
  intro u _
  refine ⟨hnd.filter _, fun v ↦ ?_⟩
  simp only [buildAdjFromEdges, List.mem_filter, decide_eq_true_eq, mem_treeEdges_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨(hmem v).mpr h.2.1, h⟩⟩

/-- **O(|H|)-time `bucketAdj`**: builds children adjacency lists from a list of edges
`edgeList : List (T × T)` in a single linear pass of length `edgeList.length`, charging 1 tick
per edge. -/
@[expose] def bucketAdj {T : Type*} [DecidableEq T] (edgeList : List (T × T)) :
    TimeM ℕ (T → List T) :=
  edgeList.foldlM (fun (adj : T → List T) (e : T × T) ↦ do
    TimeM.tick 1
    pure (Function.update adj e.1 (e.2 :: adj e.1))) (fun _ ↦ [])

theorem bucketAdj_time {T : Type*} [DecidableEq T] (edgeList : List (T × T)) :
    (bucketAdj edgeList).time = edgeList.length := by
  have hgen : ∀ (l : List (T × T)) (init : T → List T),
      (l.foldlM (fun (adj : T → List T) (e : T × T) ↦ do
        TimeM.tick 1
        pure (Function.update adj e.1 (e.2 :: adj e.1))) init).time = l.length := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons e l ih =>
      intro init
      simp only [List.foldlM_cons, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero,
        TimeM.ret_bind, TimeM.ret_pure, List.length_cons]
      rw [ih]
      omega
  exact hgen edgeList (fun _ ↦ [])

theorem mem_bucketAdj_ret {T : Type*} [DecidableEq T] (edgeList : List (T × T)) (u v : T) :
    v ∈ (bucketAdj edgeList).ret u ↔ (u, v) ∈ edgeList := by
  have hgen : ∀ (l : List (T × T)) (init : T → List T) (u v : T),
      v ∈ (l.foldlM (fun (adj : T → List T) (e : T × T) ↦ do
        TimeM.tick 1
        pure (Function.update adj e.1 (e.2 :: adj e.1))) init).ret u ↔
      (u, v) ∈ l ∨ v ∈ init u := by
    intro l
    induction l with
    | nil => intro _ _ _; simp
    | cons e l ih =>
      rcases e with ⟨e1, e2⟩
      intro init u v
      simp only [List.foldlM_cons, TimeM.ret_bind, TimeM.ret_pure, ih, List.mem_cons]
      by_cases hu : u = e1
      · subst hu
        simp only [Function.update_self, List.mem_cons, Prod.mk.injEq, true_and]
        tauto
      · rw [Function.update_of_ne hu]
        have hne : (u, v) ≠ (e1, e2) := fun heq ↦ hu (congrArg Prod.fst heq)
        simp [hne]
  simpa [bucketAdj] using hgen edgeList (fun _ ↦ []) u v

theorem nodup_bucketAdj_ret {T : Type*} [DecidableEq T] {edgeList : List (T × T)}
    (hnd : edgeList.Nodup) (u : T) :
    ((bucketAdj edgeList).ret u).Nodup := by
  have hgen : ∀ (l : List (T × T)) (init : T → List T),
      l.Nodup → (∀ u, (init u).Nodup) → (∀ u v, v ∈ init u → (u, v) ∉ l) →
      ∀ u, ((l.foldlM (fun (adj : T → List T) (e : T × T) ↦ do
        TimeM.tick 1
        pure (Function.update adj e.1 (e.2 :: adj e.1))) init).ret u).Nodup := by
    intro l
    induction l with
    | nil => intro init _ hinit _ u; simpa using hinit u
    | cons e l ih =>
      intro init hnd hinit hdisj u
      rw [List.nodup_cons] at hnd
      simp only [List.foldlM_cons, TimeM.ret_bind, TimeM.ret_pure]
      refine ih _ hnd.2 ?_ ?_ u
      · intro w
        by_cases hw : w = e.1
        · subst hw
          rw [Function.update_self, List.nodup_cons]
          exact ⟨fun hmem ↦ hdisj e.1 e.2 hmem (List.mem_cons_self ..), hinit e.1⟩
        · rw [Function.update_of_ne hw]
          exact hinit w
      · intro w v hv hmem
        by_cases hw : w = e.1
        · subst hw
          rw [Function.update_self, List.mem_cons] at hv
          rcases hv with rfl | hv'
          · exact hnd.1 hmem
          · exact hdisj e.1 v hv' (List.mem_cons_of_mem e hmem)
        · rw [Function.update_of_ne hw] at hv
          exact hdisj w v hv (List.mem_cons_of_mem e hmem)
  exact hgen edgeList (fun _ ↦ []) hnd (fun _ ↦ List.nodup_nil) (fun _ _ h ↦ nomatch h) u

/-- If `edgeList` is a duplicate-free list of `treeEdges H`, then `(bucketAdj edgeList).ret`
is a valid `IsChildrenAdj H` built in exact time `edgeList.length = |H| - 1`. -/
theorem isChildrenAdj_bucketAdj {T : Type*} [PartialOrder T] [DecidableEq T] {H : Finset T}
    {edgeList : List (T × T)} (hnd : edgeList.Nodup)
    (hmem : ∀ e, e ∈ edgeList ↔ e ∈ treeEdges H) :
    IsChildrenAdj H (bucketAdj edgeList).ret := by
  intro u _
  refine ⟨nodup_bucketAdj_ret hnd u, fun v ↦ ?_⟩
  rw [mem_bucketAdj_ret, hmem, mem_treeEdges_iff]

end Papers.arxiv_2205_15912
