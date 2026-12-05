module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eiichiro Sato, "Improved Combinatorial
   Approximation Algorithms for MAX CUT in Sparse Graphs", arXiv:2202.13727,
   https://arxiv.org/abs/2202.13727. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_13727.DFS
public import Papers.arxiv_2202_13727.GraphStructure
import Mathlib.Tactic.Linarith

/-!
# Linear-Time Spanning-Tree Coloring and Bipartite / Odd-Cycle Detection

This module builds computable, unit-cost `TimeM ℕ` graph primitives on top of `runDFS`:

## Main definitions

* `spanningTreeColoring`: `O(n + m)`-time DFS-depth parity 2-coloring, cutting at least `n - 1`
  edges on any connected graph and cutting all edges when the graph is bipartite.
* `BipartiteResult` and `bipartiteOrOddCycle`: `O(n + m)`-time bipartiteness tester that returns
  either a proper 2-coloring or the edge list of a simple odd cycle of length at most `n`.

## Main results

* `spanningTreeColoring_time_le`, `spanningTreeColoring_cut_ge_sub_one`, and
  `spanningTreeColoring_isProper_of_isBipartite`.
* `bipartiteOrOddCycle_time_le` and `bipartiteOrOddCycle_spec`.
-/

public section

namespace Papers.arxiv_2202_13727

open Cslib.Algorithms.Lean

private theorem vec_get_set_eq {α : Type*} {n : ℕ} (v : Vector α n) (i : Fin n) (x : α) :
    (v.set i x)[i] = x := by
  change (v.set i.val x)[i.val] = x
  simp

private theorem vec_get_set_ne {α : Type*} {n : ℕ} (v : Vector α n) {i j : Fin n} (h : j ≠ i)
    (x : α) :
    (v.set i x)[j] = v[j] := by
  change (v.set i.val x)[j.val] = v[j.val]
  have hne : i.val ≠ j.val := fun heq => h (Fin.ext heq.symm)
  simp [hne]

/-- On a connected graph with `0 < n`, running `runDFS` from `List.finRange n` visits every
vertex in a single tree rooted at `⟨0, hn⟩`. -/
theorem runDFS_connected_finRange {n : ℕ} {G : SimpleGraph (Fin n)} (A : AdjList G)
    (hconn : G.Connected) (hn : 0 < n) :
    (runDFS A.adj (List.finRange n)).ret = (runDFS A.adj [⟨0, hn⟩]).ret := by
  have hcons : ∃ rest : List (Fin n), List.finRange n = ⟨0, hn⟩ :: rest := by
    cases hfr : List.finRange n with
    | nil =>
      have := congrArg List.length hfr
      simp at this
      omega
    | cons x xs =>
      have hx0 : x = ⟨0, hn⟩ := by
        have hget : (List.finRange n)[0]'(by rw [List.length_finRange]; exact hn) = ⟨0, hn⟩ := by
          simp
        rw [← hget]
        simp [hfr]
      exact ⟨xs, hx0 ▸ rfl⟩
  obtain ⟨rest, hfr⟩ := hcons
  have hsz_fuel : ∀ (rs : List (Fin n)) (st : DFSState n) (fuel : ℕ),
      (∀ v : Fin n, st.visited[v] = true) →
      (listFoldM rs st fun s r => dfsFromRoot A.adj fuel s r).ret = st := by
    intro rs
    induction rs with
    | nil => intro st _ _; simp
    | cons r rs ih =>
      intro st fuel hall
      simp only [listFoldM_cons_ret]
      have hnoop : (dfsFromRoot A.adj fuel st r).ret = st :=
        dfsFromRoot_ret_of_visited A.adj fuel st r (hall r)
      rw [hnoop]
      exact ih st fuel hall
  have hall0 : ∀ v : Fin n, (runDFS A.adj [⟨0, hn⟩]).ret.visited[v] = true :=
    (runDFS_connected_single_root A hconn ⟨0, hn⟩).1
  change (listFoldM (List.finRange n) (initDFSState n).ret
      fun s r => dfsFromRoot A.adj _ s r).ret =
    (listFoldM [⟨0, hn⟩] (initDFSState n).ret fun s r => dfsFromRoot A.adj _ s r).ret
  rw [hfr]
  simp only [listFoldM_cons_ret]
  have h1 : (dfsFromRoot A.adj (2 * n + (computeAdjSize A.adj).ret + 1)
      (initDFSState n).ret ⟨0, hn⟩).ret = (runDFS A.adj [⟨0, hn⟩]).ret := by
    change (dfsFromRoot A.adj (2 * n + (computeAdjSize A.adj).ret + 1)
      (initDFSState n).ret ⟨0, hn⟩).ret =
      (listFoldM [⟨0, hn⟩] (initDFSState n).ret
        fun s r => dfsFromRoot A.adj (2 * n + (computeAdjSize A.adj).ret + 1) s r).ret
    simp
  rw [h1]
  exact hsz_fuel rest _ _ hall0

/-- Computes a 2-coloring from DFS depths (`depth[v] % 2 == 1`) in `O(n + m)` ticks. -/
def depthParityColoring {n : ℕ} (depth : Vector ℕ n) : TimeM ℕ (Vector Bool n) := do
  let col0 ← vinit n false
  finFoldM n col0 fun col v => do
    let d ← vget depth v
    vset col v (decide (d % 2 = 1))

private theorem depthParityColoring_spec {n : ℕ} (depth : Vector ℕ n) :
    (∀ v : Fin n, (depthParityColoring depth).ret[v] = decide (depth[v] % 2 = 1)) ∧
    (depthParityColoring depth).time ≤ 4 * n + 2 := by
  have hfold : ∀ (L : List (Fin n)) (col : Vector Bool n) (v : Fin n),
      (listFoldM L col fun c u => do
        let d ← vget depth u
        vset c u (decide (d % 2 = 1))).ret[v] =
      if v ∈ L then decide (depth[v] % 2 = 1) else col[v] := by
    intro L
    induction L with
    | nil => intro col v; simp
    | cons u us ih =>
      intro col v
      simp only [listFoldM_cons_ret, TimeM.ret_bind]
      rw [ih]
      by_cases hv : v ∈ us
      · simp [hv]
      · by_cases hvu : v = u
        · subst hvu
          simp only [hv, ↓reduceIte, List.mem_cons_self]
          exact vec_get_set_eq col v _
        · simp only [hv, ↓reduceIte, List.mem_cons, hvu, false_or]
          exact vec_get_set_ne col hvu _
  constructor
  · intro v
    simp only [depthParityColoring, finFoldM_ret_eq, TimeM.ret_bind]
    rw [hfold]
    simp [List.mem_finRange]
  · simp only [depthParityColoring, vinit_ret, vinit_time, TimeM.time_bind]
    have ht := finFoldM_time_le n (Vector.replicate n false)
      (fun col v => do let d ← vget depth v; vset col v (decide (d % 2 = 1))) 2
      (fun col v => by simp)
    omega

/-- Linear-time spanning-forest 2-coloring via `runDFS`. -/
def spanningTreeColoring {n : ℕ} (adj : Vector (List (Fin n)) n) : TimeM ℕ (Vector Bool n) := do
  let st ← runDFS adj (List.finRange n)
  depthParityColoring st.depth

/-- Linear `O(n + m)` time bound for `spanningTreeColoring`. -/
theorem spanningTreeColoring_time_le {n : ℕ} (adj : Vector (List (Fin n)) n) :
    (spanningTreeColoring adj).time ≤ 15 * adjListSize adj + 46 * n + 12 := by
  simp only [spanningTreeColoring, TimeM.time_bind]
  have h1 := runDFS_time_le adj (List.finRange n)
  rw [List.length_finRange] at h1
  have h2 := (depthParityColoring_spec (runDFS adj (List.finRange n)).ret.depth).2
  omega

/-- On any connected graph `G`, `spanningTreeColoring` cuts at least `n - 1` edges. -/
theorem spanningTreeColoring_cut_ge_sub_one {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (A : AdjList G) (hconn : G.Connected) :
    n - 1 ≤ cutSizeBool G (fun v => (spanningTreeColoring A.adj).ret[v]) := by
  classical
  by_cases hn : n = 0
  · subst hn; omega
  have hpos : 0 < n := Nat.pos_of_ne_zero hn
  let r₀ : Fin n := ⟨0, hpos⟩
  let st := (runDFS A.adj (List.finRange n)).ret
  have hst_eq : st = (runDFS A.adj [r₀]).ret := runDFS_connected_finRange A hconn hpos
  obtain ⟨hinv, _, _⟩ := runDFS_spec A (List.finRange n)
  have hall : ∀ v : Fin n, st.visited[v] = true := runDFS_finRange_visited A
  have hroot : ∀ v : Fin n, st.parent[v] = v ↔ v = r₀ := by
    rw [hst_eq]; exact (runDFS_connected_single_root A hconn r₀).2.2
  have hcol : ∀ v : Fin n,
      (spanningTreeColoring A.adj).ret[v] = decide (st.depth[v] % 2 = 1) :=
    (depthParityColoring_spec st.depth).1
  let nonRoots : Finset (Fin n) := Finset.univ.erase r₀
  let f : Fin n → Sym2 (Fin n) := fun v => s(v, st.parent[v])
  let pred : Sym2 (Fin n) → Bool := Sym2.lift ⟨fun a b =>
    decide ((spanningTreeColoring A.adj).ret[a] ≠ (spanningTreeColoring A.adj).ret[b]),
    fun _ _ => by simp [ne_comm]⟩
  have hmem : ∀ v ∈ nonRoots, f v ∈ G.edgeFinset.filter (fun e => pred e = true) := by
    intro v hv
    have hne : v ≠ r₀ := (Finset.mem_erase.mp hv).1
    have hnp : v ≠ st.parent[v] := fun h => hne ((hroot v).mp h.symm)
    obtain ⟨_, hadj, hdep, _⟩ := hinv.parent_props v (hall v) hnp
    rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset]
    refine ⟨hadj, ?_⟩
    change decide ((spanningTreeColoring A.adj).ret[v] ≠
      (spanningTreeColoring A.adj).ret[st.parent[v]]) = true
    rw [decide_eq_true_eq, hcol v, hcol st.parent[v], hdep]
    intro heq
    have : (st.depth[st.parent[v]] + 1) % 2 = 1 ↔ st.depth[st.parent[v]] % 2 = 1 := by
      simpa using congrArg (· = true) heq
    omega
  have hinj : Set.InjOn f (nonRoots : Set (Fin n)) := by
    intro u hu v hv heq
    have hnu : u ≠ st.parent[u] := fun h => (Finset.mem_erase.mp hu).1 ((hroot u).mp h.symm)
    have hnv : v ≠ st.parent[v] := fun h => (Finset.mem_erase.mp hv).1 ((hroot v).mp h.symm)
    have hdu := (hinv.parent_props u (hall u) hnu).2.2.1
    have hdv := (hinv.parent_props v (hall v) hnv).2.2.1
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, _⟩ | ⟨h1, h2⟩
    · rfl
    · exfalso
      have hd1 := congrArg (fun k : Fin n => st.depth[k]) h1
      have hd2 := congrArg (fun k : Fin n => st.depth[k]) h2
      dsimp only [st] at hd1 hd2
      omega
  have hcard : nonRoots.card ≤ (G.edgeFinset.filter (fun e => pred e = true)).card :=
    Finset.card_le_card_of_injOn f (fun v hv => hmem v hv) hinj
  rw [cutSizeBool_eq_card_filter]
  have hnr : nonRoots.card = n - 1 := by
    dsimp only [nonRoots]
    rw [Finset.card_erase_of_mem (Finset.mem_univ r₀), Finset.card_univ, Fintype.card_fin]
  have hfeq : (G.edgeFinset.filter (fun e => pred e = true)).card =
      (G.edgeFinset.filter (fun e => Sym2.lift ⟨fun u v =>
        decide ((spanningTreeColoring A.adj).ret[u] ≠ (spanningTreeColoring A.adj).ret[v]),
        fun _ _ => by simp [ne_comm]⟩ e = true)).card := rfl
  omega

/-- Result of `bipartiteOrOddCycle`: either a proper 2-coloring or an odd-cycle edge list. -/
inductive BipartiteResult (n : ℕ) where
  /-- Proper 2-coloring witnessing bipartiteness. -/
  | coloring (col : Vector Bool n)
  /-- List of edges `(a, b)` forming a simple odd cycle of length at most `n`. -/
  | oddCycle (edges : List (Fin n × Fin n))

/-- Walks `k` steps up `parent` starting at `cur`, recording each directed tree edge `(cur, p)`. -/
def climbParent {n : ℕ} (parent : Vector (Fin n) n) :
    ℕ → Fin n → List (Fin n × Fin n) → TimeM ℕ (List (Fin n × Fin n))
  | 0, _, acc => do
    TimeM.tick 1
    pure acc
  | k + 1, cur, acc => do
    TimeM.tick 1
    let p ← vget parent cur
    climbParent parent k p ((cur, p) :: acc)

private theorem climbParent_time_le {n : ℕ} (parent : Vector (Fin n) n) :
    ∀ (k : ℕ) (cur : Fin n) (acc : List (Fin n × Fin n)),
      (climbParent parent k cur acc).time ≤ 2 * k + 1 := by
  intro k
  induction k with
  | zero => intro cur acc; simp [climbParent]
  | succ k ih =>
    intro cur acc
    simp only [climbParent, vget_bind, TimeM.time_bind, TimeM.time_tick]
    have := ih parent[cur] ((cur, parent[cur]) :: acc)
    omega

/-- Scans all edges for an edge `(u, w)` whose endpoints share the same DFS depth parity. -/
def findSameParityEdge {n : ℕ} (adj : Vector (List (Fin n)) n) (depth : Vector ℕ n) :
    TimeM ℕ (Option (Fin n × Fin n)) :=
  finFoldM n none fun found u =>
    match found with
    | some e => do TimeM.tick 1; pure (some e)
    | none => do
      let du ← vget depth u
      let nbrs ← vget adj u
      listFoldM nbrs none fun found' w =>
        match found' with
        | some e => do TimeM.tick 1; pure (some e)
        | none => do
          let dw ← vget depth w
          if du % 2 == dw % 2 then pure (some (u, w)) else pure none

private theorem findSameParityEdge_time_le {n : ℕ} (adj : Vector (List (Fin n)) n)
    (depth : Vector ℕ n) :
    (findSameParityEdge adj depth).time ≤ 2 * adjListSize adj + 4 * n + 1 := by
  have hinner : ∀ (u : Fin n) (du : ℕ) (l : List (Fin n)) (acc : Option (Fin n × Fin n)),
      (listFoldM l acc fun found' w =>
        match found' with
        | some e => do TimeM.tick 1; pure (some e)
        | none => do
          let dw ← vget depth w
          if du % 2 == dw % 2 then pure (some (u, w)) else pure none).time ≤
      2 * l.length + 1 := by
    intro u du l acc
    have h := listFoldM_time_le l acc
      (fun found' w =>
        match found' with
        | some e => do TimeM.tick 1; pure (some e)
        | none => do
          let dw ← vget depth w
          if du % 2 == dw % 2 then pure (some (u, w)) else pure none) 1
      (fun b w => by
        cases b with
        | some e => simp
        | none =>
          simp only [vget_bind]
          split_ifs <;> simp)
    omega
  have houter := finFoldM_time_le_sum n (none : Option (Fin n × Fin n))
    (fun found u =>
      match found with
      | some e => do TimeM.tick 1; pure (some e)
      | none => do
        let du ← vget depth u
        let nbrs ← vget adj u
        listFoldM nbrs none fun found' w =>
          match found' with
          | some e => do TimeM.tick 1; pure (some e)
          | none => do
            let dw ← vget depth w
            if du % 2 == dw % 2 then pure (some (u, w)) else pure none)
    (fun u => 2 * (adj[u]).length + 3)
    (fun b u => by
      cases b with
      | some e => simp
      | none =>
        simp only [TimeM.time_bind]
        have hv1 : (vget depth u).time = 1 := rfl
        have hv2 : (vget adj u).time = 1 := rfl
        have hr1 : (vget depth u).ret = depth[u] := rfl
        have hr2 : (vget adj u).ret = adj[u] := rfl
        rw [hv1, hv2, hr1, hr2]
        have := hinner u depth[u] adj[u] none
        omega)
  have hsum : (∑ u : Fin n, (2 * (adj[u]).length + 3)) = 2 * adjListSize adj + 3 * n :=
    sum_mul_adj_length_add_const adj 2 3
  rw [findSameParityEdge]
  omega

private theorem findSameParityEdge_spec {n : ℕ} (adj : Vector (List (Fin n)) n)
    (depth : Vector ℕ n) :
    match (findSameParityEdge adj depth).ret with
    | none => ∀ u : Fin n, ∀ w ∈ adj[u], depth[u] % 2 ≠ depth[w] % 2
    | some (u, w) => w ∈ adj[u] ∧ depth[u] % 2 = depth[w] % 2 := by
  have hinner_some : ∀ (u : Fin n) (du : ℕ) (l : List (Fin n)) (e : Fin n × Fin n),
      (listFoldM l (some e) fun found' w =>
        match found' with
        | some e => do TimeM.tick 1; pure (some e)
        | none => do
          let dw ← vget depth w
          if du % 2 == dw % 2 then pure (some (u, w)) else pure none).ret = some e := by
    intro u du l
    induction l with
    | nil => intro e; simp
    | cons w ws ih =>
      intro e
      simp only [listFoldM_cons_ret, TimeM.ret_bind, TimeM.ret_pure]
      exact ih e
  have hinner_none : ∀ (u : Fin n) (l : List (Fin n)),
      match (listFoldM l none fun found' w =>
        match found' with
        | some e => do TimeM.tick 1; pure (some e)
        | none => do
          let dw ← vget depth w
          if depth[u] % 2 == dw % 2 then pure (some (u, w)) else pure none).ret with
      | none => ∀ w ∈ l, depth[u] % 2 ≠ depth[w] % 2
      | some (a, b) => a = u ∧ b ∈ l ∧ depth[a] % 2 = depth[b] % 2 := by
    intro u l
    induction l with
    | nil => simp
    | cons w ws ih =>
      simp only [listFoldM_cons_ret, TimeM.ret_bind]
      have hv : (vget depth w).ret = depth[w] := rfl
      rw [hv]
      by_cases hpar : depth[u] % 2 = depth[w] % 2
      · have hb : (depth[u] % 2 == depth[w] % 2) = true := beq_iff_eq.mpr hpar
        simp only [hb, ↓reduceIte, TimeM.ret_pure]
        rw [hinner_some]
        exact ⟨rfl, List.mem_cons_self, hpar⟩
      · have hb : (depth[u] % 2 == depth[w] % 2) = false := beq_false_of_ne hpar
        simp only [hb, Bool.false_eq_true, ↓reduceIte, TimeM.ret_pure]
        cases hres : (listFoldM ws none fun found' w =>
          match found' with
          | some e => do TimeM.tick 1; pure (some e)
          | none => do
            let dw ← vget depth w
            if depth[u] % 2 == dw % 2 then pure (some (u, w)) else pure none).ret with
        | none =>
          rw [hres] at ih
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact hpar
          · exact ih x hx'
        | some p =>
          rw [hres] at ih
          rcases p with ⟨a, b⟩
          exact ⟨ih.1, List.mem_cons_of_mem w ih.2.1, ih.2.2⟩
  have houter_some : ∀ (L : List (Fin n)) (e : Fin n × Fin n),
      (listFoldM L (some e) fun found u =>
        match found with
        | some e => do TimeM.tick 1; pure (some e)
        | none => do
          let du ← vget depth u
          let nbrs ← vget adj u
          listFoldM nbrs none fun found' w =>
            match found' with
            | some e => do TimeM.tick 1; pure (some e)
            | none => do
              let dw ← vget depth w
              if du % 2 == dw % 2 then pure (some (u, w)) else pure none).ret = some e := by
    intro L
    induction L with
    | nil => intro e; simp
    | cons u us ih =>
      intro e
      simp only [listFoldM_cons_ret, TimeM.ret_bind, TimeM.ret_pure]
      exact ih e
  have houter_none : ∀ (L : List (Fin n)),
      match (listFoldM L none fun found u =>
        match found with
        | some e => do TimeM.tick 1; pure (some e)
        | none => do
          let du ← vget depth u
          let nbrs ← vget adj u
          listFoldM nbrs none fun found' w =>
            match found' with
            | some e => do TimeM.tick 1; pure (some e)
            | none => do
              let dw ← vget depth w
              if du % 2 == dw % 2 then pure (some (u, w)) else pure none).ret with
      | none => ∀ u ∈ L, ∀ w ∈ adj[u], depth[u] % 2 ≠ depth[w] % 2
      | some (a, b) => b ∈ adj[a] ∧ depth[a] % 2 = depth[b] % 2 := by
    intro L
    induction L with
    | nil => simp
    | cons u us ih =>
      simp only [listFoldM_cons_ret, TimeM.ret_bind]
      have hv1 : (vget depth u).ret = depth[u] := rfl
      have hv2 : (vget adj u).ret = adj[u] := rfl
      rw [hv1, hv2]
      have hi := hinner_none u adj[u]
      cases hres : (listFoldM adj[u] none fun found' w =>
        match found' with
        | some e => do TimeM.tick 1; pure (some e)
        | none => do
          let dw ← vget depth w
          if depth[u] % 2 == dw % 2 then pure (some (u, w)) else pure none).ret with
      | none =>
        rw [hres] at hi
        cases hres2 : (listFoldM us none fun found u =>
          match found with
          | some e => do TimeM.tick 1; pure (some e)
          | none => do
            let du ← vget depth u
            let nbrs ← vget adj u
            listFoldM nbrs none fun found' w =>
              match found' with
              | some e => do TimeM.tick 1; pure (some e)
              | none => do
                let dw ← vget depth w
                if du % 2 == dw % 2 then pure (some (u, w)) else pure none).ret with
        | none =>
          rw [hres2] at ih
          intro x hx w hw
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact hi w hw
          · exact ih x hx' w hw
        | some p =>
          rw [hres2] at ih
          exact ih
      | some p =>
        rw [hres] at hi
        rw [houter_some]
        rcases p with ⟨a, b⟩
        rcases hi with ⟨rfl, hb, hpar⟩
        exact ⟨hb, hpar⟩
  have hfin := houter_none (List.finRange n)
  rw [findSameParityEdge, finFoldM_ret_eq]
  cases hres : (listFoldM (List.finRange n) none _).ret with
  | none =>
    rw [hres] at hfin
    intro u w hw
    exact hfin u (List.mem_finRange u) w hw
  | some p =>
    rw [hres] at hfin
    exact hfin

/-- Linear-time bipartiteness decision and odd-cycle extractor. -/
def bipartiteOrOddCycle {n : ℕ} (adj : Vector (List (Fin n)) n) :
    TimeM ℕ (BipartiteResult n) := do
  let st ← runDFS adj (List.finRange n)
  let bad ← findSameParityEdge adj st.depth
  match bad with
  | none =>
    let col ← depthParityColoring st.depth
    pure (.coloring col)
  | some (u, w) =>
    let du ← vget st.depth u
    let dw ← vget st.depth w
    if dw ≤ du then
      let treeEdges ← climbParent st.parent (du - dw) u []
      pure (.oddCycle ((w, u) :: treeEdges))
    else
      let treeEdges ← climbParent st.parent (dw - du) w []
      pure (.oddCycle ((u, w) :: treeEdges))

/-- Linear `O(n + m)` time bound for `bipartiteOrOddCycle` on any graph adjacency list. -/
theorem bipartiteOrOddCycle_time_le {n : ℕ} {G : SimpleGraph (Fin n)} (A : AdjList G) :
    (bipartiteOrOddCycle A.adj).time ≤ 17 * adjListSize A.adj + 52 * n + 20 := by
  obtain ⟨hinv, _, _⟩ := runDFS_spec A (List.finRange n)
  have hall : ∀ v : Fin n, (runDFS A.adj (List.finRange n)).ret.visited[v] = true :=
    runDFS_finRange_visited A
  -- Depth of any vertex in a DFS forest on `Fin n` is `< n` (since `parent` climbs through
  -- distinct visited vertices).
  have hdepth_lt : ∀ (st : DFSState n), DFSInv G A st [] →
      (∀ v : Fin n, st.visited[v] = true) →
      ∀ v : Fin n, st.depth[v] < n := by
    intro st hs hv v
    have hanc_list : ∀ (d : ℕ) (x : Fin n), st.depth[x] = d →
        ∃ L : List (Fin n), L.Nodup ∧ L.length = d + 1 ∧
          ∀ y ∈ L, st.depth[y] ≤ d := by
      intro d
      induction d with
      | zero =>
        intro x hdx
        exact ⟨[x], List.nodup_singleton x, rfl, fun y hy => by
          rw [List.mem_singleton] at hy; subst hy; omega⟩
      | succ d ih =>
        intro x hdx
        have hnp : x ≠ st.parent[x] := fun h => by
          have := (hs.depth_zero_iff x (hv x)).mpr h.symm; omega
        have hdp := (hs.parent_props x (hv x) hnp).2.2.1
        obtain ⟨L, hnd, hlen, hle⟩ := ih st.parent[x] (by omega)
        refine ⟨x :: L, List.nodup_cons.mpr ⟨fun hx => ?_, hnd⟩, by simp [hlen], fun y hy => ?_⟩
        · have := hle x hx; omega
        · rcases List.mem_cons.mp hy with rfl | hy'
          · omega
          · have := hle y hy'; omega
    obtain ⟨L, hnd, hlen, _⟩ := hanc_list st.depth[v] v rfl
    have hcard : L.length ≤ Fintype.card (Fin n) := by
      rw [← List.toFinset_card_of_nodup hnd]
      exact Finset.card_le_univ L.toFinset
    rw [Fintype.card_fin] at hcard
    omega
  simp only [bipartiteOrOddCycle, TimeM.time_bind]
  have h1 := runDFS_time_le A.adj (List.finRange n)
  rw [List.length_finRange] at h1
  have h2 := findSameParityEdge_time_le A.adj (runDFS A.adj (List.finRange n)).ret.depth
  cases hbad : (findSameParityEdge A.adj (runDFS A.adj (List.finRange n)).ret.depth).ret with
  | none =>
    simp only [TimeM.time_bind, TimeM.time_pure]
    have h3 := (depthParityColoring_spec (runDFS A.adj (List.finRange n)).ret.depth).2
    omega
  | some p =>
    rcases p with ⟨u, w⟩
    simp only [vget_bind]
    have hdu := hdepth_lt _ hinv hall u
    have hdw := hdepth_lt _ hinv hall w
    split_ifs with hle
    · simp only [TimeM.time_bind, TimeM.time_pure]
      have h3 := climbParent_time_le (runDFS A.adj (List.finRange n)).ret.parent
        ((runDFS A.adj (List.finRange n)).ret.depth[u] -
          (runDFS A.adj (List.finRange n)).ret.depth[w]) u []
      omega
    · simp only [TimeM.time_bind, TimeM.time_pure]
      have h3 := climbParent_time_le (runDFS A.adj (List.finRange n)).ret.parent
        ((runDFS A.adj (List.finRange n)).ret.depth[w] -
          (runDFS A.adj (List.finRange n)).ret.depth[u]) w []
      omega

/-- Helper building the tree path from a descendant `bot` up to its ancestor `top` together with
its exact edge correspondence to `climbParent`. -/
private theorem climbParent_walk {n : ℕ} {G : SimpleGraph (Fin n)} {A : AdjList G}
    {st : DFSState n} (hinv : DFSInv G A st []) (hall : ∀ v : Fin n, st.visited[v] = true) :
    ∀ (k : ℕ) (bot top : Fin n) (acc : List (Fin n × Fin n)),
      IsAnc st.parent top bot →
      st.depth[bot] = st.depth[top] + k →
      ∃ p : G.Walk bot top,
        p.IsPath ∧
        p.length = k ∧
        (∀ w ∈ p.support, st.depth[w] ≤ st.depth[bot]) ∧
        (∀ e ∈ p.edges, ∃ a b : Fin n, e = s(a, b) ∧ st.depth[a] = st.depth[b] + 1) ∧
        (climbParent st.parent k bot acc).ret.length = k + acc.length ∧
        (∀ x ∈ (climbParent st.parent k bot acc).ret,
          (x ∈ acc) ∨ (G.Adj x.1 x.2 ∧ s(x.1, x.2) ∈ p.edges)) ∧
        (∀ e ∈ p.edges, ∃ x ∈ (climbParent st.parent k bot acc).ret, e = s(x.1, x.2)) := by
  intro k
  induction k with
  | zero =>
    intro bot top acc hanc hdep
    have hstep : ∀ v : Fin n, v ≠ st.parent[v] → st.depth[v] = st.depth[st.parent[v]] + 1 :=
      fun v hne => (hinv.parent_props v (hall v) hne).2.2.1
    have heq : top = bot :=
      IsAnc.eq_of_depth_eq hstep hanc (IsAnc.refl st.parent bot) (by omega)
    subst heq
    refine ⟨SimpleGraph.Walk.nil, SimpleGraph.Walk.IsPath.nil, rfl,
      fun w hw => by
        simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw
        subst hw; exact le_rfl,
      by simp, ?_, ?_, by simp⟩
    · simp [climbParent]
    · intro x hx
      have hx' : x ∈ acc := by simpa [climbParent] using hx
      exact Or.inl hx'
  | succ k ih =>
    intro bot top acc hanc hdep
    have hne : top ≠ bot := fun h => by simp only [h] at hdep; omega
    obtain ⟨hnp, hanc'⟩ := hanc.to_parent_of_ne hne
    obtain ⟨_, hadj, hdp, _⟩ := hinv.parent_props bot (hall bot) hnp
    have hdep' : st.depth[st.parent[bot]] = st.depth[top] + k := by omega
    obtain ⟨p', hp'_path, hp'_len, hp'_supp, hp'_dep, hcl_len, hcl_mem, hcl_cov⟩ :=
      ih st.parent[bot] top ((bot, st.parent[bot]) :: acc) hanc' hdep'
    have hbot_not_supp : bot ∉ p'.support := fun hmem => by
      have := hp'_supp bot hmem
      omega
    have hcl_eq : (climbParent st.parent (k + 1) bot acc).ret =
        (climbParent st.parent k st.parent[bot] ((bot, st.parent[bot]) :: acc)).ret := by
      simp [climbParent]
    have hstep_mem : (bot, st.parent[bot]) ∈
        (climbParent st.parent k st.parent[bot] ((bot, st.parent[bot]) :: acc)).ret := by
      have hacc_sub : ∀ (m : ℕ) (c : Fin n) (a : List (Fin n × Fin n)) (x : Fin n × Fin n),
          x ∈ a → x ∈ (climbParent st.parent m c a).ret := by
        intro m
        induction m with
        | zero => intro c a x hx; simpa [climbParent] using hx
        | succ m ihm =>
          intro c a x hx
          simp only [climbParent, vget_bind, TimeM.ret_bind]
          exact ihm st.parent[c] ((c, st.parent[c]) :: a) x (List.mem_cons_of_mem _ hx)
      exact hacc_sub k st.parent[bot] ((bot, st.parent[bot]) :: acc) (bot, st.parent[bot])
        List.mem_cons_self
    refine ⟨SimpleGraph.Walk.cons hadj p',
      SimpleGraph.Walk.IsPath.cons hp'_path hbot_not_supp,
      by simp [hp'_len],
      fun w hw => ?_,
      fun e he => ?_,
      ?_, ?_, ?_⟩
    · simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hw
      rcases hw with rfl | hw'
      · exact le_rfl
      · have := hp'_supp w hw'; omega
    · simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
      rcases he with rfl | he'
      · exact ⟨bot, st.parent[bot], rfl, hdp⟩
      · exact hp'_dep e he'
    · rw [hcl_eq, hcl_len, List.length_cons]; omega
    · intro x hx
      rw [hcl_eq] at hx
      rcases hcl_mem x hx with hxacc | ⟨hxa, hxe⟩
      · rcases List.mem_cons.mp hxacc with rfl | hx'
        · exact Or.inr ⟨hadj, by simp⟩
        · exact Or.inl hx'
      · exact Or.inr ⟨hxa, List.mem_cons_of_mem _ hxe⟩
    · intro e he
      simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
      rcases he with rfl | he'
      · exact ⟨(bot, st.parent[bot]), hcl_eq ▸ hstep_mem, rfl⟩
      · obtain ⟨x, hx, hxe⟩ := hcl_cov e he'
        exact ⟨x, hcl_eq ▸ hx, hxe⟩

/-- Full correctness theorem for `bipartiteOrOddCycle`. -/
theorem bipartiteOrOddCycle_spec {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (A : AdjList G) :
    match (bipartiteOrOddCycle A.adj).ret with
    | .coloring col =>
      (∀ u v : Fin n, G.Adj u v → col[u] ≠ col[v]) ∧
      G.IsBipartite ∧
      cutSizeBool G (fun v => col[v]) = G.edgeFinset.card
    | .oddCycle edges =>
      edges.length ≤ n ∧
      Odd edges.length ∧
      (∀ e ∈ edges, G.Adj e.1 e.2) ∧
      (∃ (top : Fin n) (p : G.Walk top top),
        p.IsCycle ∧ p.length = edges.length ∧
        ∀ e : Sym2 (Fin n), e ∈ p.edges ↔ ∃ x ∈ edges, e = s(x.1, x.2)) ∧
      (∀ c : Fin n → Bool, ∃ e ∈ edges, c e.1 = c e.2) ∧
      ¬ G.IsBipartite := by
  classical
  set st := (runDFS A.adj (List.finRange n)).ret
  obtain ⟨hinv, _, _⟩ := runDFS_spec A (List.finRange n)
  have hall : ∀ v : Fin n, st.visited[v] = true := runDFS_finRange_visited A
  have hstep : ∀ v : Fin n, v ≠ st.parent[v] → st.depth[v] = st.depth[st.parent[v]] + 1 :=
    fun v hne => (hinv.parent_props v (hall v) hne).2.2.1
  have hfind := findSameParityEdge_spec A.adj st.depth
  have hret_eq : (bipartiteOrOddCycle A.adj).ret =
      match (findSameParityEdge A.adj st.depth).ret with
      | none => .coloring (depthParityColoring st.depth).ret
      | some (u, w) =>
        if st.depth[w] ≤ st.depth[u] then
          .oddCycle ((w, u) :: (climbParent st.parent (st.depth[u] - st.depth[w]) u []).ret)
        else
          .oddCycle ((u, w) :: (climbParent st.parent (st.depth[w] - st.depth[u]) w []).ret) := by
    simp only [bipartiteOrOddCycle, st, TimeM.ret_bind]
    cases (findSameParityEdge A.adj (runDFS A.adj (List.finRange n)).ret.depth).ret with
    | none => simp
    | some p =>
      rcases p with ⟨u, w⟩
      simp only [vget_bind]
      split_ifs <;> simp
  rw [hret_eq]
  cases hbad : (findSameParityEdge A.adj st.depth).ret with
  | none =>
    rw [hbad] at hfind
    have hprop : ∀ u v : Fin n, G.Adj u v →
        (depthParityColoring st.depth).ret[u] ≠ (depthParityColoring st.depth).ret[v] := by
      intro u v huv
      have hne_par := hfind u v ((A.mem_iff u v).mpr huv)
      rw [(depthParityColoring_spec st.depth).1 u, (depthParityColoring_spec st.depth).1 v]
      intro heq
      have hiff : (st.depth[u] % 2 = 1) ↔ (st.depth[v] % 2 = 1) := by
        simpa using congrArg (· = true) heq
      omega
    have hbip : G.IsBipartite :=
      ⟨⟨fun v => if (depthParityColoring st.depth).ret[v] then (1 : Fin 2) else 0, by
        intro u v huv
        have hne := hprop u v huv
        cases h1 : (depthParityColoring st.depth).ret[u] <;>
          cases h2 : (depthParityColoring st.depth).ret[v] <;> simp_all⟩⟩
    have hcut : cutSizeBool G (fun v => (depthParityColoring st.depth).ret[v]) =
        G.edgeFinset.card :=
      cutSizeBool_eq_card_edgeFinset_iff.mpr fun u v huv => hprop u v huv
    exact ⟨hprop, hbip, hcut⟩
  | some p =>
    rcases p with ⟨u, w⟩
    rw [hbad] at hfind
    obtain ⟨hwu_mem, hpar⟩ := hfind
    have huw : G.Adj u w := (A.mem_iff u w).mp hwu_mem
    have hbuild : ∀ (top bot : Fin n),
        G.Adj top bot → IsAnc st.parent top bot → st.depth[top] % 2 = st.depth[bot] % 2 →
        let edges := (top, bot) ::
          (climbParent st.parent (st.depth[bot] - st.depth[top]) bot []).ret
        edges.length ≤ n ∧
        Odd edges.length ∧
        (∀ e ∈ edges, G.Adj e.1 e.2) ∧
        (∃ (t : Fin n) (cyc : G.Walk t t),
          cyc.IsCycle ∧ cyc.length = edges.length ∧
          ∀ e : Sym2 (Fin n), e ∈ cyc.edges ↔ ∃ x ∈ edges, e = s(x.1, x.2)) ∧
        (∀ c : Fin n → Bool, ∃ e ∈ edges, c e.1 = c e.2) ∧
        ¬ G.IsBipartite := by
      intro top bot hadj hanc hpar_tb
      have hne_tb : top ≠ bot := G.ne_of_adj hadj
      have hlt_tb : st.depth[top] < st.depth[bot] := hanc.depth_lt_of_ne hstep hne_tb
      set k := st.depth[bot] - st.depth[top]
      have hk_ge2 : 2 ≤ k := by omega
      have hk_even : Even k := ⟨k / 2, by omega⟩
      have hdep_k : (runDFS A.adj (List.finRange n)).ret.depth[bot] =
          (runDFS A.adj (List.finRange n)).ret.depth[top] + k := by
        dsimp only [k, st] at hlt_tb ⊢; omega
      obtain ⟨q, hq_path, hq_len, _, hq_dep, hcl_len, hcl_mem, hcl_cov⟩ :=
        climbParent_walk hinv hall k bot top [] hanc hdep_k
      have hnot_mem : s(top, bot) ∉ q.edges := by
        intro hmem
        obtain ⟨a, b, heq, hdep_ab⟩ := hq_dep s(top, bot) hmem
        dsimp only [st] at hlt_tb hpar_tb hk_ge2 hdep_k
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
      let cyc : G.Walk top top := SimpleGraph.Walk.cons hadj q
      have hcyc_is : cyc.IsCycle :=
        ⟨⟨⟨List.nodup_cons.mpr ⟨hnot_mem, hq_path.isTrail.edges_nodup⟩⟩, by simp [cyc]⟩,
          by simpa [cyc] using hq_path.support_nodup⟩
      have hcyc_len : cyc.length = k + 1 := by simp [cyc, hq_len]
      have hcyc_odd : Odd cyc.length := by
        rcases hk_even with ⟨m, hm⟩
        exact ⟨m, by omega⟩
      have hedges_len : ((top, bot) :: (climbParent st.parent k bot []).ret).length = k + 1 := by
        rw [List.length_cons, hcl_len]; simp
      have hlen_le : ((top, bot) :: (climbParent st.parent k bot []).ret).length ≤ n := by
        have hnd : cyc.support.tail.Nodup := hcyc_is.support_nodup
        have hcard : cyc.support.tail.length ≤ Fintype.card (Fin n) := by
          rw [← List.toFinset_card_of_nodup hnd]
          exact Finset.card_le_univ cyc.support.tail.toFinset
        have htail_len : cyc.support.tail.length = cyc.length := by
          simp [SimpleGraph.Walk.length_support]
        rw [Fintype.card_fin] at hcard
        omega
      have hall_adj :
          ∀ e ∈ ((top, bot) :: (climbParent st.parent k bot []).ret), G.Adj e.1 e.2 := by
        intro e he
        rcases List.mem_cons.mp he with rfl | he'
        · exact hadj
        · rcases hcl_mem e he' with hnil | ⟨ha, _⟩
          · cases hnil
          · exact ha
      have hcov_iff : ∀ e : Sym2 (Fin n),
          e ∈ cyc.edges ↔ ∃ x ∈ ((top, bot) :: (climbParent st.parent k bot []).ret),
            e = s(x.1, x.2) := by
        intro e
        constructor
        · intro he
          simp only [cyc, SimpleGraph.Walk.edges_cons, List.mem_cons] at he
          rcases he with rfl | he'
          · exact ⟨(top, bot), List.mem_cons_self, rfl⟩
          · obtain ⟨x, hx, hxe⟩ := hcl_cov e he'
            exact ⟨x, List.mem_cons_of_mem _ hx, hxe⟩
        · rintro ⟨x, hx, rfl⟩
          simp only [cyc, SimpleGraph.Walk.edges_cons, List.mem_cons]
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact Or.inl rfl
          · rcases hcl_mem x hx' with hnil | ⟨_, hxe⟩
            · cases hnil
            · exact Or.inr hxe
      have huncut : ∀ c : Fin n → Bool,
          ∃ e ∈ ((top, bot) :: (climbParent st.parent k bot []).ret), c e.1 = c e.2 := by
        intro c
        obtain ⟨a, b, he_mem, hcab⟩ := exists_uncut_edge_of_odd_walk cyc hcyc_odd c
        obtain ⟨x, hx, hxe⟩ := (hcov_iff s(a, b)).mp he_mem
        rw [Sym2.eq_iff] at hxe
        rcases hxe with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨x, hx, hcab.2⟩
        · exact ⟨x, hx, hcab.2.symm⟩
      have hnot_bip : ¬ G.IsBipartite := by
        rw [← hasOddCycle_iff_not_isBipartite, hasOddCycle_iff]
        exact ⟨top, cyc, hcyc_is, hcyc_odd⟩
      refine ⟨hlen_le, by rwa [hedges_len, ← hcyc_len], hall_adj,
        ⟨top, cyc, hcyc_is, by omega, hcov_iff⟩, huncut, hnot_bip⟩
    rcases hinv.no_cross u w (hall u) (hall w) huw with hanc | hanc
    · have hlt : st.depth[u] < st.depth[w] := hanc.depth_lt_of_ne hstep (G.ne_of_adj huw)
      have hnot_le : ¬ st.depth[w] ≤ st.depth[u] := by omega
      simp only [hnot_le, ↓reduceIte]
      exact hbuild u w huw hanc hpar
    · have hlt : st.depth[w] < st.depth[u] := hanc.depth_lt_of_ne hstep (G.ne_of_adj huw).symm
      have hle : st.depth[w] ≤ st.depth[u] := by omega
      simp only [hle, ↓reduceIte]
      exact hbuild w u huw.symm hanc hpar.symm

/-- On any bipartite graph `G`, `spanningTreeColoring` returns a proper 2-coloring. -/
theorem spanningTreeColoring_isProper_of_isBipartite {n : ℕ} {G : SimpleGraph (Fin n)}
    (A : AdjList G) (hbip : G.IsBipartite) :
    ∀ u v : Fin n, G.Adj u v →
      (spanningTreeColoring A.adj).ret[u] ≠ (spanningTreeColoring A.adj).ret[v] := by
  classical
  have hspec := bipartiteOrOddCycle_spec A
  let st := (runDFS A.adj (List.finRange n)).ret
  have hret_eq : (bipartiteOrOddCycle A.adj).ret =
      match (findSameParityEdge A.adj st.depth).ret with
      | none => .coloring (depthParityColoring st.depth).ret
      | some (u, w) =>
        if st.depth[w] ≤ st.depth[u] then
          .oddCycle ((w, u) :: (climbParent st.parent (st.depth[u] - st.depth[w]) u []).ret)
        else
          .oddCycle ((u, w) :: (climbParent st.parent (st.depth[w] - st.depth[u]) w []).ret) := by
    simp only [bipartiteOrOddCycle, st, TimeM.ret_bind]
    cases (findSameParityEdge A.adj (runDFS A.adj (List.finRange n)).ret.depth).ret with
    | none => simp
    | some p =>
      rcases p with ⟨u, w⟩
      simp only [vget_bind]
      split_ifs <;> simp
  rw [hret_eq] at hspec
  cases hbad : (findSameParityEdge A.adj st.depth).ret with
  | none =>
    rw [hbad] at hspec
    exact hspec.1
  | some p =>
    rcases p with ⟨u, w⟩
    rw [hbad] at hspec
    dsimp only at hspec
    split_ifs at hspec
    · exact absurd hbip hspec.2.2.2.2.2
    · exact absurd hbip hspec.2.2.2.2.2

end Papers.arxiv_2202_13727
