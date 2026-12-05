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

/-!
# Tarjan Lowlink Definitions and Linear-Time Complexity Bound

This file defines the data structures, executable `Cslib.Algorithms.Lean.TimeM ℕ` implementation
`findCutSepM`, and linear-time bound `findCutSepM_time_le` for Tarjan's single-pass lowlink DFS
on `Fin n`. The correctness proofs live in `Papers.arxiv_2207_03401.TarjanLowlink`.

## Cost Model (`Cslib.Algorithms.Lean.TimeM ℕ`)

Every recursive call entry, every adjacency-list iteration step, and every loop/call exit charges
`1` tick (`TimeM.tick 1`). Array-style reads/updates on `Fin n` and scalar comparisons are
accounted inside each charged step (`O(1)` unit-cost RAM).

## Main definitions

* `CutSep`, `CutSep.memSide`, `CutSep.isCrossing`: cut-vertex separation certificate and `O(1)`
  crossing-arc test.
* `TarjanState`, `tarjanLoopM`, `tarjanVisitM`, `findCutSepM`: linear-time Tarjan lowlink DFS.

## Main results

* `findCutSepM_time_le`: `(findCutSepM uadj r).time ≤ 1 + 3 * n + 2 * outDegreeSum uadj`.
* `tarjanVisitM_visited_subset`, `tarjanVisitM_nonroot_preserves_rc_and_low`: structural lemmas
  used by `TarjanLowlink`.

## References

* R. E. Tarjan, *Depth-first search and linear graph algorithms*, SIAM J. Comput. 1(2) (1972),
  146–160.
* Raed Jaberi, *Minimum 2-edge strongly biconnected spanning directed subgraph problem*,
  arXiv:2207.03401 (2022), Section 2.
-/

open Cslib.Algorithms.Lean

namespace Papers.arxiv_2207_03401

public section

/-- A cut-vertex separation certificate produced by `findCutSepM`: removing `cutVertex` separates
the nonempty DFS-subtree interval `{ x | lo ≤ disc x ∧ disc x ≤ hi }` from its nonempty exterior. -/
@[ext]
structure CutSep (n : ℕ) where
  /-- The separating cut vertex. -/
  cutVertex : Fin n
  /-- Lower endpoint of the DFS discovery-time interval for the separated subtree. -/
  lo : ℕ
  /-- Upper endpoint of the DFS discovery-time interval for the separated subtree. -/
  hi : ℕ
  /-- Discovery time assigned to each vertex. -/
  disc : Fin n → ℕ

/-- Constant-time membership test for the separated DFS-subtree side of a `CutSep`. -/
def CutSep.memSide {n : ℕ} (sep : CutSep n) (x : Fin n) : Bool :=
  decide (sep.lo ≤ sep.disc x ∧ sep.disc x ≤ sep.hi)

/-- Characterization of `CutSep.memSide`. -/
theorem CutSep.memSide_eq_true_iff {n : ℕ} (sep : CutSep n) (x : Fin n) :
    sep.memSide x = true ↔ sep.lo ≤ sep.disc x ∧ sep.disc x ≤ sep.hi := by
  simp [CutSep.memSide]

/-- Constant-time test whether an arc `(u, v)` crosses between the separated subtree side of `sep`
and its exterior outside `sep.cutVertex`. -/
def CutSep.isCrossing {n : ℕ} (sep : CutSep n) (u v : Fin n) : Bool :=
  (sep.memSide u && !sep.memSide v && decide (v ≠ sep.cutVertex)) ||
  (sep.memSide v && !sep.memSide u && decide (u ≠ sep.cutVertex))

/-- Characterization of `CutSep.isCrossing`. -/
theorem CutSep.isCrossing_eq_true_iff {n : ℕ} (sep : CutSep n) (u v : Fin n) :
    sep.isCrossing u v = true ↔
      (sep.memSide u = true ∧ sep.memSide v = false ∧ v ≠ sep.cutVertex) ∨
      (sep.memSide v = true ∧ sep.memSide u = false ∧ u ≠ sep.cutVertex) := by
  simp [CutSep.isCrossing, and_assoc]

/-- State of Tarjan's single-pass lowlink DFS on `Fin n`. -/
@[ext]
structure TarjanState (n : ℕ) where
  /-- Discovered vertices. -/
  visited : Finset (Fin n)
  /-- Next discovery timestamp (invariant: `timer = visited.card`). -/
  timer : ℕ
  /-- Discovery time of each vertex. -/
  disc : Fin n → ℕ
  /-- Finishing time (maximum discovery time in the DFS subtree) of each vertex. -/
  fin : Fin n → ℕ
  /-- Lowlink value of each vertex. -/
  low : Fin n → ℕ
  /-- DFS tree parent pointer. -/
  parent : Fin n → Option (Fin n)
  /-- Number of DFS children of the root. -/
  rootChildren : ℕ
  /-- Witness `(cutVertex, child)` found during DFS, if any. -/
  cutWitness : Option (Fin n × Fin n)

/-- Neighbor loop of Tarjan's lowlink DFS, charging `1` tick per neighbor. -/
def tarjanLoopM {n : ℕ} (visit : Fin n → TarjanState n → TimeM ℕ (TarjanState n))
    (p : Option (Fin n)) (u : Fin n) (du : ℕ) :
    List (Fin n) → TarjanState n → TimeM ℕ (TarjanState n)
  | [], s => TimeM.tick 1 >>= fun _ ↦ pure s
  | v :: vs, s =>
    TimeM.tick 1 >>= fun _ ↦
      if v ∈ s.visited then
        let s' :=
          if some v ≠ p then
            { s with low := Function.update s.low u (min (s.low u) (s.disc v)) }
          else s
        tarjanLoopM visit p u du vs s'
      else
        visit v s >>= fun s1 ↦
          let low' := Function.update s1.low u (min (s1.low u) (s1.low v))
          let s2 :=
            match p with
            | none =>
              let rc' := s1.rootChildren + 1
              let cw' := if 2 ≤ rc' then some (u, v) else s1.cutWitness
              { s1 with low := low', rootChildren := rc', cutWitness := cw' }
            | some _ =>
              let cw' := if du ≤ s1.low v then some (u, v) else s1.cutWitness
              { s1 with low := low', cutWitness := cw' }
          tarjanLoopM visit p u du vs s2

/-- Structural recursion for Tarjan's lowlink DFS with fuel `k`. -/
def tarjanVisitM {n : ℕ} (uadj : Fin n → List (Fin n)) :
    ℕ → Option (Fin n) → Fin n → TarjanState n → TimeM ℕ (TarjanState n)
  | 0, _, _, s => TimeM.tick 1 >>= fun _ ↦ pure s
  | k + 1, p, u, s =>
    TimeM.tick 1 >>= fun _ ↦
      if u ∈ s.visited then
        pure s
      else
        let d := s.timer
        let s0 : TarjanState n :=
          { s with
            visited := insert u s.visited
            timer := d + 1
            disc := Function.update s.disc u d
            low := Function.update s.low u d
            parent := Function.update s.parent u p }
        tarjanLoopM (tarjanVisitM uadj k (some u)) p u d (uadj u) s0 >>= fun s1 ↦
          TimeM.tick 1 >>= fun _ ↦
            pure { s1 with fin := Function.update s1.fin u (s1.timer - 1) }

/-- Run Tarjan's lowlink DFS from root `r` on an undirected adjacency list `uadj`, returning
`none` if the graph is biconnected or `some sep` with a cut-vertex separation certificate. -/
def findCutSepM {n : ℕ} (uadj : Fin n → List (Fin n)) (r : Fin n) : TimeM ℕ (Option (CutSep n)) :=
  tarjanVisitM uadj n none r
      ⟨∅, 0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ none, 0, none⟩ >>= fun s ↦
    pure <| match s.cutWitness with
      | none => none
      | some (c, w) => some ⟨c, s.disc w, s.fin w, s.disc⟩

/-- Return value equation for `tarjanLoopM` on the empty list. -/
theorem tarjanLoopM_nil_ret {n : ℕ} (visit : Fin n → TarjanState n → TimeM ℕ (TarjanState n))
    (p : Option (Fin n)) (u : Fin n) (du : ℕ) (s : TarjanState n) :
    (tarjanLoopM visit p u du [] s).ret = s := by
  simp [tarjanLoopM]

/-- Return value equation for `tarjanLoopM` when the next neighbor is already visited. -/
theorem tarjanLoopM_cons_mem_ret {n : ℕ} (visit : Fin n → TarjanState n → TimeM ℕ (TarjanState n))
    (p : Option (Fin n)) (u : Fin n) (du : ℕ) {v : Fin n} (vs : List (Fin n))
    {s : TarjanState n} (hv : v ∈ s.visited) :
    (tarjanLoopM visit p u du (v :: vs) s).ret =
      (tarjanLoopM visit p u du vs
        (if some v ≠ p then
          { s with low := Function.update s.low u (min (s.low u) (s.disc v)) }
        else s)).ret := by
  simp [tarjanLoopM, hv]

/-- Return value equation for `tarjanLoopM` when the next neighbor is unvisited. -/
theorem tarjanLoopM_cons_notMem_ret {n : ℕ}
    (visit : Fin n → TarjanState n → TimeM ℕ (TarjanState n))
    (p : Option (Fin n)) (u : Fin n) (du : ℕ) {v : Fin n} (vs : List (Fin n))
    {s : TarjanState n} (hv : v ∉ s.visited) :
    (tarjanLoopM visit p u du (v :: vs) s).ret =
      let s1 := (visit v s).ret
      let low' := Function.update s1.low u (min (s1.low u) (s1.low v))
      let s2 :=
        match p with
        | none =>
          let rc' := s1.rootChildren + 1
          let cw' := if 2 ≤ rc' then some (u, v) else s1.cutWitness
          { s1 with low := low', rootChildren := rc', cutWitness := cw' }
        | some _ =>
          let cw' := if du ≤ s1.low v then some (u, v) else s1.cutWitness
          { s1 with low := low', cutWitness := cw' }
      (tarjanLoopM visit p u du vs s2).ret := by
  simp only [tarjanLoopM, hv, ↓reduceIte, TimeM.ret_bind]
  rfl

/-- Return value equation for `tarjanVisitM` with zero fuel. -/
theorem tarjanVisitM_zero_ret {n : ℕ} (uadj : Fin n → List (Fin n)) (p : Option (Fin n))
    (u : Fin n) (s : TarjanState n) :
    (tarjanVisitM uadj 0 p u s).ret = s := by
  simp [tarjanVisitM]

/-- Return value equation for `tarjanVisitM` on an already visited vertex. -/
theorem tarjanVisitM_succ_mem_ret {n : ℕ} (uadj : Fin n → List (Fin n)) (k : ℕ)
    (p : Option (Fin n)) {u : Fin n} {s : TarjanState n} (hu : u ∈ s.visited) :
    (tarjanVisitM uadj (k + 1) p u s).ret = s := by
  simp [tarjanVisitM, hu]

/-- Return value equation for `tarjanVisitM` on an unvisited vertex. -/
theorem tarjanVisitM_succ_notMem_ret {n : ℕ} (uadj : Fin n → List (Fin n)) (k : ℕ)
    (p : Option (Fin n)) {u : Fin n} {s : TarjanState n} (hu : u ∉ s.visited) :
    (tarjanVisitM uadj (k + 1) p u s).ret =
      let d := s.timer
      let s0 : TarjanState n :=
        { s with
          visited := insert u s.visited
          timer := d + 1
          disc := Function.update s.disc u d
          low := Function.update s.low u d
          parent := Function.update s.parent u p }
      let s1 := (tarjanLoopM (tarjanVisitM uadj k (some u)) p u d (uadj u) s0).ret
      { s1 with fin := Function.update s1.fin u (s1.timer - 1) } := by
  simp only [tarjanVisitM, hu, ↓reduceIte, TimeM.ret_bind, TimeM.ret_pure]

/-- Return value equation for `findCutSepM`. -/
theorem findCutSepM_ret {n : ℕ} (uadj : Fin n → List (Fin n)) (r : Fin n) :
    (findCutSepM uadj r).ret =
      let s := (tarjanVisitM uadj n none r
        ⟨∅, 0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ none, 0, none⟩).ret
      match s.cutWitness with
      | none => none
      | some (c, w) => some ⟨c, s.disc w, s.fin w, s.disc⟩ := by
  simp only [findCutSepM, TimeM.ret_bind, TimeM.ret_pure]
  rfl

/-- `tarjanVisitM` never removes vertices from `visited`. -/
theorem tarjanVisitM_visited_subset {n : ℕ} (uadj : Fin n → List (Fin n)) :
    ∀ (k : ℕ) (p : Option (Fin n)) (u : Fin n) (s : TarjanState n),
      s.visited ⊆ (tarjanVisitM uadj k p u s).ret.visited
  | 0, _, _, _ => Finset.Subset.refl _
  | k + 1, p, u, s => by
    by_cases hu : u ∈ s.visited
    · rw [tarjanVisitM_succ_mem_ret uadj k p hu]
    · rw [tarjanVisitM_succ_notMem_ret uadj k p hu]
      have hloop : ∀ (l : List (Fin n)) (t : TarjanState n),
          t.visited ⊆
            (tarjanLoopM (tarjanVisitM uadj k (some u)) p u s.timer l t).ret.visited := by
        intro l
        induction l with
        | nil => intro t; rw [tarjanLoopM_nil_ret]
        | cons v vs ih =>
          intro t
          by_cases hv : v ∈ t.visited
          · rw [tarjanLoopM_cons_mem_ret _ _ _ _ _ hv]
            set t' := if some v ≠ p then
              { t with low := Function.update t.low u (min (t.low u) (t.disc v)) } else t
            have hvt : t'.visited = t.visited := by dsimp [t']; split_ifs <;> rfl
            exact hvt ▸ ih t'
          · rw [tarjanLoopM_cons_notMem_ret _ _ _ _ _ hv]
            dsimp only
            have hsub1 := tarjanVisitM_visited_subset uadj k (some u) v t
            set s1 := (tarjanVisitM uadj k (some u) v t).ret
            cases p with
            | none => exact hsub1.trans (ih { s1 with
                low := Function.update s1.low u (min (s1.low u) (s1.low v))
                rootChildren := s1.rootChildren + 1
                cutWitness := if 2 ≤ s1.rootChildren + 1 then some (u, v) else s1.cutWitness })
            | some _ => exact hsub1.trans (ih { s1 with
                low := Function.update s1.low u (min (s1.low u) (s1.low v))
                cutWitness := if s.timer ≤ s1.low v then some (u, v) else s1.cutWitness })
      dsimp only
      exact (Finset.subset_insert u s.visited).trans (hloop (uadj u)
        { s with
          visited := insert u s.visited
          timer := s.timer + 1
          disc := Function.update s.disc u s.timer
          low := Function.update s.low u s.timer
          parent := Function.update s.parent u p })

private theorem tarjanVisitM_time_bound {n : ℕ} (uadj : Fin n → List (Fin n)) :
    ∀ (k : ℕ) (p : Option (Fin n)) (u : Fin n) (s : TarjanState n),
      (tarjanVisitM uadj k p u s).time ≤
        1 + ∑ x ∈ (tarjanVisitM uadj k p u s).ret.visited \ s.visited,
          (3 + 2 * (uadj x).length)
  | 0, _, _, _ => by simp [tarjanVisitM]
  | k + 1, p, u, s => by
    by_cases hu : u ∈ s.visited
    · simp [tarjanVisitM, hu]
    · simp only [tarjanVisitM, hu, ↓reduceIte, TimeM.time_bind, TimeM.ret_bind, TimeM.time_tick,
        TimeM.time_pure, TimeM.ret_pure]
      let s0 : TarjanState n :=
        { s with
          visited := insert u s.visited
          timer := s.timer + 1
          disc := Function.update s.disc u s.timer
          low := Function.update s.low u s.timer
          parent := Function.update s.parent u p }
      have hloop : ∀ (l : List (Fin n)) (t : TarjanState n),
          t.visited ⊆
            (tarjanLoopM (tarjanVisitM uadj k (some u)) p u s.timer l t).ret.visited ∧
          (tarjanLoopM (tarjanVisitM uadj k (some u)) p u s.timer l t).time ≤
            1 + 2 * l.length +
              ∑ x ∈ (tarjanLoopM (tarjanVisitM uadj k (some u)) p u s.timer l t).ret.visited \
                  t.visited,
                (3 + 2 * (uadj x).length) := by
        intro l
        induction l with
        | nil => intro t; simp [tarjanLoopM]
        | cons v vs ih =>
          intro t
          by_cases hv : v ∈ t.visited
          · simp only [tarjanLoopM, hv, ↓reduceIte, TimeM.time_bind, TimeM.ret_bind,
              TimeM.time_tick, List.length_cons]
            set t' := if some v ≠ p then
              { t with low := Function.update t.low u (min (t.low u) (t.disc v)) } else t
            have hvt : t'.visited = t.visited := by dsimp [t']; split_ifs <;> rfl
            obtain ⟨hsub, htime⟩ := ih t'
            rw [hvt] at hsub htime
            exact ⟨hsub, by omega⟩
          · simp only [tarjanLoopM, hv, ↓reduceIte, TimeM.time_bind, TimeM.ret_bind,
              TimeM.time_tick, List.length_cons]
            have hsub1 := tarjanVisitM_visited_subset uadj k (some u) v t
            have htime1 := tarjanVisitM_time_bound uadj k (some u) v t
            set s1 := (tarjanVisitM uadj k (some u) v t).ret
            set s2 := match p with
              | none =>
                let rc' := s1.rootChildren + 1
                let cw' := if 2 ≤ rc' then some (u, v) else s1.cutWitness
                { s1 with
                  low := Function.update s1.low u (min (s1.low u) (s1.low v))
                  rootChildren := rc'
                  cutWitness := cw' }
              | some _ =>
                let cw' := if s.timer ≤ s1.low v then some (u, v) else s1.cutWitness
                { s1 with
                  low := Function.update s1.low u (min (s1.low u) (s1.low v))
                  cutWitness := cw' }
            have hvs2 : s2.visited = s1.visited := by cases p <;> rfl
            obtain ⟨hsub2, htime2⟩ := ih s2
            rw [hvs2] at hsub2 htime2
            refine ⟨hsub1.trans hsub2, ?_⟩
            set s3 := (tarjanLoopM (tarjanVisitM uadj k (some u)) p u s.timer vs s2).ret
            have hunion : s3.visited \ t.visited =
                (s1.visited \ t.visited) ∪ (s3.visited \ s1.visited) := by
              ext x
              simp only [Finset.mem_sdiff, Finset.mem_union]
              constructor
              · intro ⟨hx3, hxt⟩
                by_cases hx1 : x ∈ s1.visited
                · exact Or.inl ⟨hx1, hxt⟩
                · exact Or.inr ⟨hx3, hx1⟩
              · rintro (⟨hx1, hxt⟩ | ⟨hx3, hx1⟩)
                · exact ⟨hsub2 hx1, hxt⟩
                · exact ⟨hx3, fun hxt ↦ hx1 (hsub1 hxt)⟩
            have hdisj : Disjoint (s1.visited \ t.visited) (s3.visited \ s1.visited) := by
              rw [Finset.disjoint_left]
              intro x hx1 hx2
              exact (Finset.mem_sdiff.mp hx2).2 (Finset.mem_sdiff.mp hx1).1
            rw [hunion, Finset.sum_union hdisj]
            omega
      obtain ⟨hsub0, htime0⟩ := hloop (uadj u) s0
      set s1 := (tarjanLoopM (tarjanVisitM uadj k (some u)) p u s.timer (uadj u) s0).ret
      have hsplit : s1.visited \ s.visited = insert u (s1.visited \ s0.visited) := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_insert, s0]
        constructor
        · intro ⟨hx1, hxs⟩
          by_cases hxu : x = u
          · exact Or.inl hxu
          · exact Or.inr ⟨hx1, by simp [hxu, hxs]⟩
        · intro h
          rcases h with rfl | ⟨hx1, hxs0⟩
          · exact ⟨hsub0 (Finset.mem_insert_self _ _), hu⟩
          · exact ⟨hx1, fun hxs ↦ hxs0 (Or.inr hxs)⟩
      have hunot : u ∉ s1.visited \ s0.visited := by simp [s0]
      change 1 + ((tarjanLoopM (tarjanVisitM uadj k (some u)) p u s.timer (uadj u) s0).time +
        (1 + 0)) ≤ 1 + ∑ x ∈ s1.visited \ s.visited, (3 + 2 * (uadj x).length)
      rw [hsplit, Finset.sum_insert hunot]
      omega

/-- Linear time bound for `findCutSepM`: `≤ 1 + 3 * n + 2 * outDegreeSum uadj`. -/
theorem findCutSepM_time_le {n : ℕ} (uadj : Fin n → List (Fin n)) (r : Fin n) :
    (findCutSepM uadj r).time ≤ 1 + 3 * n + 2 * outDegreeSum uadj := by
  simp only [findCutSepM, TimeM.time_bind, TimeM.time_pure, add_zero]
  have h1 := tarjanVisitM_time_bound uadj n none r
    ⟨∅, 0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ none, 0, none⟩
  have h2 : ∑ x ∈ (tarjanVisitM uadj n none r
      ⟨∅, 0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ none, 0, none⟩).ret.visited \ ∅,
      (3 + 2 * (uadj x).length) ≤
      ∑ x : Fin n, (3 + 2 * (uadj x).length) :=
    Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ Nat.zero_le _)
  have hsum : ∑ x : Fin n, (3 + 2 * (uadj x).length) = 3 * n + 2 * outDegreeSum uadj := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_comm n 3, ← Finset.mul_sum, outDegreeSum_eq_sum]
  exact h1.trans (by
    change 1 + ∑ x ∈ (tarjanVisitM uadj n none r
      ⟨∅, 0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ none, 0, none⟩).ret.visited \ ∅,
      (3 + 2 * (uadj x).length) ≤ _
    rw [add_assoc, ← hsum]
    omega)

/-- Non-root recursive calls of `tarjanVisitM` preserve `rootChildren` and never overwrite `low`
at already-visited vertices. -/
theorem tarjanVisitM_nonroot_preserves_rc_and_low {n : ℕ} (uadj : Fin n → List (Fin n)) :
    ∀ (k : ℕ) (pu u : Fin n) (s : TarjanState n),
      (tarjanVisitM uadj k (some pu) u s).ret.rootChildren = s.rootChildren ∧
      ∀ a ∈ s.visited, (tarjanVisitM uadj k (some pu) u s).ret.low a = s.low a
  | 0, _, _, _ => ⟨rfl, fun _ _ ↦ rfl⟩
  | k + 1, pu, u, s => by
    by_cases hu : u ∈ s.visited
    · rw [tarjanVisitM_succ_mem_ret uadj k (some pu) hu]
      exact ⟨rfl, fun _ _ ↦ rfl⟩
    · rw [tarjanVisitM_succ_notMem_ret uadj k (some pu) hu]
      let s0 : TarjanState n :=
        { s with
          visited := insert u s.visited
          timer := s.timer + 1
          disc := Function.update s.disc u s.timer
          low := Function.update s.low u s.timer
          parent := Function.update s.parent u (some pu) }
      have hloop : ∀ (l : List (Fin n)) (t : TarjanState n),
          s.visited ⊆ t.visited → u ∉ s.visited →
          (tarjanLoopM (tarjanVisitM uadj k (some u)) (some pu) u s.timer l t).ret.rootChildren =
            t.rootChildren ∧
          ∀ a ∈ s.visited,
            (tarjanLoopM (tarjanVisitM uadj k (some u)) (some pu) u s.timer l t).ret.low a =
              t.low a := by
        intro l
        induction l with
        | nil => intro t _ _; rw [tarjanLoopM_nil_ret]; exact ⟨rfl, fun _ _ ↦ rfl⟩
        | cons v vs ih =>
          intro t hsub hnu
          by_cases hv : v ∈ t.visited
          · rw [tarjanLoopM_cons_mem_ret _ _ _ _ _ hv]
            set t' := if some v ≠ some pu then
              { t with low := Function.update t.low u (min (t.low u) (t.disc v)) } else t
            have hvt : t'.visited = t.visited := by dsimp [t']; split_ifs <;> rfl
            have hrc : t'.rootChildren = t.rootChildren := by dsimp [t']; split_ifs <;> rfl
            have hlow : ∀ a ∈ s.visited, t'.low a = t.low a := by
              intro a ha
              have hau : a ≠ u := fun h ↦ hnu (h ▸ ha)
              dsimp [t']
              split_ifs
              · rfl
              · simp [Function.update, hau]
            obtain ⟨h1, h2⟩ := ih t' (hvt.symm ▸ hsub) hnu
            exact ⟨h1.trans hrc, fun a ha ↦ (h2 a ha).trans (hlow a ha)⟩
          · rw [tarjanLoopM_cons_notMem_ret _ _ _ _ _ hv]
            obtain ⟨hrc1, hlow1⟩ := tarjanVisitM_nonroot_preserves_rc_and_low uadj k u v t
            have hsub1 := tarjanVisitM_visited_subset uadj k (some u) v t
            set s1 := (tarjanVisitM uadj k (some u) v t).ret
            set s2 : TarjanState n :=
              { s1 with
                low := Function.update s1.low u (min (s1.low u) (s1.low v))
                cutWitness := if s.timer ≤ s1.low v then some (u, v) else s1.cutWitness }
            obtain ⟨h1, h2⟩ := ih s2 (hsub.trans hsub1) hnu
            refine ⟨h1.trans hrc1, fun a ha ↦ ?_⟩
            have hau : a ≠ u := fun h ↦ hnu (h ▸ ha)
            exact (h2 a ha).trans (by
              simp only [s2, Function.update, hau, ↓reduceDIte]
              exact hlow1 a (hsub ha))
      obtain ⟨hrc, hlow⟩ := hloop (uadj u) s0 (Finset.subset_insert u s.visited) hu
      refine ⟨hrc, fun a ha ↦ ?_⟩
      have hau : a ≠ u := fun h ↦ hu (h ▸ ha)
      exact (hlow a ha).trans (by simp [s0, Function.update, hau])

end

end Papers.arxiv_2207_03401
