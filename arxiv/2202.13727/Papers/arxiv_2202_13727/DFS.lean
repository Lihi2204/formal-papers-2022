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

public import Papers.arxiv_2202_13727.Defs
public import Mathlib.Logic.Relation
import Mathlib.Tactic.Linarith

/-!
# Linear-Time Iterative Depth-First Search Engine

This module provides a 100% computable, unit-cost `TimeM ℕ` iterative depth-first search
(`runDFS`) on adjacency-list graphs `AdjList G` over `Fin n`, together with its full correctness
and `O(n + m)` time-complexity proofs.

## Main definitions

* `DFSState`: visited flags, parent array, tree depths, child lists, descending preorder list,
  and component roots.
* `IsAnc`: ancestor relation defined by following non-root `parent` links.
* `runDFS`: linear-time iterative DFS over a list of candidate roots.

## Main results

* `runDFS_time_le`: linear `O(n + m)` tick bound (`15 * adjListSize adj + 34 * n + ...`).
* `runDFS_spec`: proves full coverage (from `List.finRange n`, or from `[r₀]` when `G.Connected`),
  tree structure (`parent`, `depth`, `children`), descending preorder ordering, and the
  undirected DFS **no-cross-edges** property (`G.Adj u v → IsAnc parent u v ∨ IsAnc parent v u`).
-/

public section

namespace Papers.arxiv_2202_13727

open Cslib.Algorithms.Lean

/-- State maintained by the linear-time iterative DFS on `Fin n`. -/
structure DFSState (n : ℕ) where
  /-- Whether vertex `v` has been discovered. -/
  visited : Vector Bool n
  /-- Tree parent of `v` (`parent[v] = v` for roots). -/
  parent : Vector (Fin n) n
  /-- Depth of `v` in its DFS tree (`0` for roots). -/
  depth : Vector ℕ n
  /-- List of DFS-tree children of `v`. -/
  children : Vector (List (Fin n)) n
  /-- Discovered vertices in descending order of discovery (children appear before parents). -/
  preorder : List (Fin n)
  /-- Root of the DFS tree containing `v`. -/
  compRoot : Vector (Fin n) n

/-- Ancestor relation for a parent array: `IsAnc parent u v` holds when following non-root
`parent` edges from `v` reaches `u`. -/
def IsAnc {n : ℕ} (parent : Vector (Fin n) n) (u v : Fin n) : Prop :=
  Relation.ReflTransGen (fun x y => x ≠ parent[x] ∧ parent[x] = y) v u

/-- `IsAnc` is reflexive. -/
theorem IsAnc.refl {n : ℕ} (parent : Vector (Fin n) n) (u : Fin n) : IsAnc parent u u :=
  Relation.ReflTransGen.refl

/-- `IsAnc` is transitive. -/
theorem IsAnc.trans {n : ℕ} {parent : Vector (Fin n) n} {u v w : Fin n}
    (h1 : IsAnc parent u v) (h2 : IsAnc parent v w) :
    IsAnc parent u w :=
  Relation.ReflTransGen.trans h2 h1

/-- A non-root parent is an ancestor of its child. -/
theorem IsAnc.of_parent {n : ℕ} {parent : Vector (Fin n) n} {v : Fin n} (h : v ≠ parent[v]) :
    IsAnc parent parent[v] v :=
  Relation.ReflTransGen.single ⟨h, rfl⟩

/-- `IsAnc` implies depth monotonicity (`depth[u] ≤ depth[v]`). -/
theorem IsAnc.depth_le {n : ℕ} {parent : Vector (Fin n) n} {depth : Vector ℕ n}
    (hstep : ∀ v : Fin n, v ≠ parent[v] → depth[v] = depth[parent[v]] + 1)
    {u v : Fin n} (h : IsAnc parent u v) :
    depth[u] ≤ depth[v] := by
  induction h with
  | refl => exact le_rfl
  | @tail b c _ hbc ih =>
    have hd := hstep b hbc.1
    simp only [hbc.2] at hd
    omega

/-- Two ancestors of the same vertex with equal depth must be equal. -/
theorem IsAnc.eq_of_depth_eq {n : ℕ} {parent : Vector (Fin n) n} {depth : Vector ℕ n}
    (hstep : ∀ v : Fin n, v ≠ parent[v] → depth[v] = depth[parent[v]] + 1)
    {u₁ u₂ v : Fin n} (h1 : IsAnc parent u₁ v) (h2 : IsAnc parent u₂ v)
    (hdeq : depth[u₁] = depth[u₂]) :
    u₁ = u₂ := by
  have hiter : ∀ {a b : Fin n}, IsAnc parent a b →
      (fun x => parent[x])^[depth[b] - depth[a]] b = a := by
    intro a b hab
    induction hab with
    | refl => simp
    | @tail x y hbx hxy ih =>
      have hdx := hstep x hxy.1
      simp only [hxy.2] at hdx
      have hle_bx : depth[x] ≤ depth[b] := IsAnc.depth_le hstep hbx
      have hsub : depth[b] - depth[y] = (depth[b] - depth[x]) + 1 := by omega
      rw [hsub, Function.iterate_succ_apply', ih, hxy.2]
  rw [← hiter h1, ← hiter h2, hdeq]

/-- Strict ancestor relation implies strictly smaller depth. -/
theorem IsAnc.depth_lt_of_ne {n : ℕ} {parent : Vector (Fin n) n} {depth : Vector ℕ n}
    (hstep : ∀ v : Fin n, v ≠ parent[v] → depth[v] = depth[parent[v]] + 1)
    {u v : Fin n} (h : IsAnc parent u v) (hne : u ≠ v) :
    depth[u] < depth[v] := by
  have hle := h.depth_le hstep
  have hne_d : depth[u] ≠ depth[v] := fun heq =>
    hne (IsAnc.eq_of_depth_eq hstep h (IsAnc.refl parent v) heq)
  omega

/-- If `u` is an ancestor of `v`, then `u` and `v` are comparable in `IsAnc` via `parent[v]` when
`u ≠ v`. -/
theorem IsAnc.to_parent_of_ne {n : ℕ} {parent : Vector (Fin n) n} {u v : Fin n}
    (h : IsAnc parent u v) (hne : u ≠ v) :
    v ≠ parent[v] ∧ IsAnc parent u parent[v] := by
  cases h using Relation.ReflTransGen.head_induction_on with
  | refl => exact absurd rfl hne
  | @head a b hab hbu =>
    exact ⟨hab.1, hab.2 ▸ hbu⟩

/-- Initialize an empty `DFSState` on `Fin n` in `O(n)` ticks. -/
@[expose] def initDFSState (n : ℕ) : TimeM ℕ (DFSState n) := do
  let vis ← vinit n false
  let par : Vector (Fin n) n := Vector.ofFn id
  TimeM.tick (n + 1)
  let dep ← vinit n 0
  let ch ← vinit n []
  let cr : Vector (Fin n) n := Vector.ofFn id
  TimeM.tick (n + 1)
  pure ⟨vis, par, dep, ch, [], cr⟩

/-- One step of the iterative DFS stack loop (`≤ 15` ticks). -/
@[expose] def dfsStackStep {n : ℕ} (adj : Vector (List (Fin n)) n)
    (st : DFSState n) (stk : List (Fin n × List (Fin n))) :
    TimeM ℕ (DFSState n × List (Fin n × List (Fin n))) :=
  match stk with
  | [] => do
    TimeM.tick 1
    pure (st, [])
  | (_, []) :: rest => do
    TimeM.tick 1
    pure (st, rest)
  | (u, w :: ws) :: rest => do
    let visW ← vget st.visited w
    if visW then
      TimeM.tick 1
      pure (st, (u, ws) :: rest)
    else do
      let du ← vget st.depth u
      let ru ← vget st.compRoot u
      let chU ← vget st.children u
      let adjW ← vget adj w
      let vis' ← vset st.visited w true
      let par' ← vset st.parent w u
      let dep' ← vset st.depth w (du + 1)
      let cr' ← vset st.compRoot w ru
      let ch' ← vset st.children u (w :: chU)
      TimeM.tick 1
      pure (⟨vis', par', dep', ch', w :: st.preorder, cr'⟩, (w, adjW) :: (u, ws) :: rest)

/-- Drain the DFS stack for up to `fuel` steps. -/
@[expose] def dfsDrain {n : ℕ} (adj : Vector (List (Fin n)) n) :
    ℕ → DFSState n → List (Fin n × List (Fin n)) →
      TimeM ℕ (DFSState n × List (Fin n × List (Fin n)))
  | 0, st, stk => do
    TimeM.tick 1
    pure (st, stk)
  | _ + 1, st, [] => do
    TimeM.tick 1
    pure (st, [])
  | fuel + 1, st, stk => do
    TimeM.tick 1
    let (st', stk') ← dfsStackStep adj st stk
    dfsDrain adj fuel st' stk'

/-- Visit a single root `r` if unvisited, draining its entire connected component. -/
@[expose] def dfsFromRoot {n : ℕ} (adj : Vector (List (Fin n)) n) (fuel : ℕ)
    (st : DFSState n) (r : Fin n) : TimeM ℕ (DFSState n) := do
  let visR ← vget st.visited r
  if visR then
    TimeM.tick 1
    pure st
  else do
    let adjR ← vget adj r
    let vis' ← vset st.visited r true
    let par' ← vset st.parent r r
    let dep' ← vset st.depth r 0
    let cr' ← vset st.compRoot r r
    let st1 : DFSState n := ⟨vis', par', dep', st.children, r :: st.preorder, cr'⟩
    let (st2, _) ← dfsDrain adj fuel st1 [(r, adjR)]
    pure st2

/-- If vertex `r` is already visited, `dfsFromRoot` leaves the DFS state unchanged. -/
theorem dfsFromRoot_ret_of_visited {n : ℕ} (adj : Vector (List (Fin n)) n) (fuel : ℕ)
    (st : DFSState n) (r : Fin n) (h : st.visited[r] = true) :
    (dfsFromRoot adj fuel st r).ret = st := by
  simp [dfsFromRoot, h]

/-- Compute `adjListSize adj` in `O(n + m)` ticks (scanning each adjacency list once). -/
@[expose] def computeAdjSize {n : ℕ} (adj : Vector (List (Fin n)) n) : TimeM ℕ ℕ :=
  finFoldM n 0 fun acc v => do
    let nbrs ← vget adj v
    listFoldM nbrs acc fun s _ => do
      TimeM.tick 1
      pure (s + 1)

/-- Linear-time iterative depth-first search starting from candidate roots `roots`. -/
@[expose] def runDFS {n : ℕ} (adj : Vector (List (Fin n)) n) (roots : List (Fin n)) :
    TimeM ℕ (DFSState n) := do
  let totalDeg ← computeAdjSize adj
  let fuel := 2 * n + totalDeg + 1
  let st0 ← initDFSState n
  listFoldM roots st0 fun st r => dfsFromRoot adj fuel st r

/-- Potential function bounding remaining DFS stack work. -/
private def dfsPot {n : ℕ} (adj : Vector (List (Fin n)) n)
    (st : DFSState n) (stk : List (Fin n × List (Fin n))) : ℕ :=
  (∑ v : Fin n, if st.visited[v] then 0 else 2 + (adj[v]).length) +
    (stk.map fun p => p.2.length + 1).sum

private theorem dfsStackStep_time_le {n : ℕ} (adj : Vector (List (Fin n)) n)
    (st : DFSState n) (stk : List (Fin n × List (Fin n))) :
    (dfsStackStep adj st stk).time ≤ 11 := by
  cases stk with
  | nil => simp [dfsStackStep]
  | cons p rest =>
    rcases p with ⟨u, ws⟩
    cases ws with
    | nil => simp [dfsStackStep]
    | cons w ws' =>
      simp only [dfsStackStep, vget_ret, vget_time, TimeM.time_bind]
      by_cases h : st.visited[w] = true <;> simp [h]

private theorem sum_unvisited_set_true {n : ℕ} (adj : Vector (List (Fin n)) n)
    (vis : Vector Bool n) (w : Fin n) (hw : vis[w] = false) :
    (∑ v : Fin n, if (vis.set w true)[v] then 0 else 2 + (adj[v]).length) +
        (2 + (adj[w]).length) =
      ∑ v : Fin n, if vis[v] then 0 else 2 + (adj[v]).length := by
  have h1 : ∀ v : Fin n, (if (vis.set w true)[v] then 0 else 2 + (adj[v]).length) +
      (if v = w then 2 + (adj[w]).length else 0) =
      if vis[v] then 0 else 2 + (adj[v]).length := by
    intro v
    by_cases hvw : v = w
    · subst hvw
      have hset : (vis.set v true)[v] = true := by
        change (vis.set v.val true)[v.val] = true
        simp
      simp [hset, hw]
    · have hne : w.val ≠ v.val := fun h => hvw (Fin.ext h.symm)
      have hset : (vis.set w true)[v] = vis[v] := by
        change (vis.set w.val true)[v.val] = vis[v.val]
        simp [hne]
      simp [hvw, hset]
  calc (∑ v : Fin n, if (vis.set w true)[v] then 0 else 2 + (adj[v]).length) +
        (2 + (adj[w]).length)
      = (∑ v : Fin n, if (vis.set w true)[v] then 0 else 2 + (adj[v]).length) +
          ∑ v : Fin n, (if v = w then 2 + (adj[w]).length else 0) := by simp
    _ = ∑ v : Fin n, ((if (vis.set w true)[v] then 0 else 2 + (adj[v]).length) +
          if v = w then 2 + (adj[w]).length else 0) := (Finset.sum_add_distrib).symm
    _ = ∑ v : Fin n, if vis[v] then 0 else 2 + (adj[v]).length :=
          Finset.sum_congr rfl fun v _ => h1 v

private theorem dfsStackStep_pot_lt {n : ℕ} (adj : Vector (List (Fin n)) n)
    (st : DFSState n) (stk : List (Fin n × List (Fin n))) (hne : stk ≠ []) :
    dfsPot adj (dfsStackStep adj st stk).ret.1 (dfsStackStep adj st stk).ret.2 + 1 ≤
      dfsPot adj st stk := by
  cases stk with
  | nil => exact absurd rfl hne
  | cons p rest =>
    rcases p with ⟨u, ws⟩
    cases ws with
    | nil =>
      simp [dfsStackStep, dfsPot]
    | cons w ws' =>
      cases hvw : st.visited[w]
      · simp only [dfsStackStep, vget_ret, vset_ret, TimeM.ret_bind, TimeM.ret_pure, hvw,
        Bool.false_eq_true, ↓reduceIte, dfsPot, List.map_cons, List.sum_cons, List.length_cons]
        have hsum := sum_unvisited_set_true adj st.visited w hvw
        omega
      · simp [dfsStackStep, hvw, dfsPot]

private theorem dfsDrain_spec_time_and_empty {n : ℕ} (adj : Vector (List (Fin n)) n) :
    ∀ (fuel : ℕ) (st : DFSState n) (stk : List (Fin n × List (Fin n))),
      dfsPot adj st stk ≤ fuel →
      (dfsDrain adj fuel st stk).ret.2 = [] ∧
      (dfsDrain adj fuel st stk).time + 12 * dfsPot adj (dfsDrain adj fuel st stk).ret.1 [] ≤
        12 * dfsPot adj st stk + 1 := by
  intro fuel
  induction fuel with
  | zero =>
    intro st stk hle
    cases stk with
    | nil =>
      simp [dfsDrain]; omega
    | cons p rest =>
      simp [dfsPot] at hle
  | succ fuel ih =>
    intro st stk hle
    cases stk with
    | nil =>
      simp [dfsDrain]; omega
    | cons p rest =>
      have hne : p :: rest ≠ [] := List.cons_ne_nil p rest
      have hpot := dfsStackStep_pot_lt adj st (p :: rest) hne
      have hstep_t := dfsStackStep_time_le adj st (p :: rest)
      have hle' : dfsPot adj (dfsStackStep adj st (p :: rest)).ret.1
          (dfsStackStep adj st (p :: rest)).ret.2 ≤ fuel := by omega
      obtain ⟨hemp, ht⟩ := ih _ _ hle'
      refine ⟨?_, ?_⟩
      · simpa [dfsDrain] using hemp
      · simp only [dfsDrain, TimeM.time_bind, TimeM.ret_bind, TimeM.time_tick]
        omega

private theorem computeAdjSize_spec {n : ℕ} (adj : Vector (List (Fin n)) n) :
    (computeAdjSize adj).ret = adjListSize adj ∧
    (computeAdjSize adj).time ≤ 3 * adjListSize adj + 3 * n + 1 := by
  have hinner : ∀ (l : List (Fin n)) (acc : ℕ),
      (listFoldM l acc fun s _ => do TimeM.tick 1; pure (s + 1)).ret = acc + l.length ∧
      (listFoldM l acc fun s _ => do TimeM.tick 1; pure (s + 1)).time ≤ 2 * l.length + 1 := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons a as ih =>
      intro acc
      obtain ⟨hr, ht⟩ := ih (acc + 1)
      constructor
      · simp only [listFoldM_cons_ret, TimeM.ret_bind, TimeM.ret_pure, List.length_cons]
        rw [hr]; omega
      · simp only [listFoldM_cons_time, TimeM.time_bind, TimeM.time_tick,
        TimeM.time_pure, TimeM.ret_bind, TimeM.ret_pure, List.length_cons]
        omega
  constructor
  · have hfold : ∀ (L : List (Fin n)) (acc : ℕ),
        (listFoldM L acc fun acc v => do
          let nbrs ← vget adj v
          listFoldM nbrs acc fun s _ => do TimeM.tick 1; pure (s + 1)).ret =
        acc + (L.map fun v => (adj[v]).length).sum := by
      intro L
      induction L with
      | nil => intro acc; simp
      | cons v vs ih =>
        intro acc
        simp only [listFoldM_cons_ret, TimeM.ret_bind, List.map_cons, List.sum_cons]
        have hvget : (vget adj v).ret = adj[v] := rfl
        rw [hvget, ih, (hinner adj[v] acc).1]
        omega
    rw [computeAdjSize, finFoldM_ret_eq, hfold, Nat.zero_add, finRange_map_adj_length_sum]
  · have ht := finFoldM_time_le_sum n 0
      (fun acc v => do
        let nbrs ← vget adj v
        listFoldM nbrs acc fun s _ => do TimeM.tick 1; pure (s + 1))
      (fun v => 2 * (adj[v]).length + 2)
      (fun b v => by
        simp only [vget_ret, vget_time, TimeM.time_bind]
        have := (hinner adj[v] b).2
        omega)
    have hsum : (∑ i : Fin n, (2 * (adj[i]).length + 2)) = 2 * adjListSize adj + 2 * n :=
      sum_mul_adj_length_add_const adj 2 2
    rw [computeAdjSize]
    omega

private theorem dfsPot_le_init {n : ℕ} (adj : Vector (List (Fin n)) n) (st : DFSState n) :
    dfsPot adj st [] ≤ 2 * n + adjListSize adj := by
  simp only [dfsPot, List.map_nil, List.sum_nil, Nat.add_zero]
  calc (∑ v : Fin n, if st.visited[v] then 0 else 2 + (adj[v]).length)
      ≤ ∑ v : Fin n, (1 * (adj[v]).length + 2) :=
        Finset.sum_le_sum fun v _ => by cases st.visited[v] <;> simp; omega
    _ = 2 * n + adjListSize adj := by
        rw [sum_mul_adj_length_add_const adj 1 2, one_mul, Nat.add_comm]

/-- Linear `O(n + m)` time bound for `runDFS`. -/
theorem runDFS_time_le {n : ℕ} (adj : Vector (List (Fin n)) n) (roots : List (Fin n)) :
    (runDFS adj roots).time ≤ 15 * adjListSize adj + 34 * n + 8 * roots.length + 10 := by
  obtain ⟨hsz_ret, hsz_t⟩ := computeAdjSize_spec adj
  let fuel := 2 * n + (computeAdjSize adj).ret + 1
  -- Amortized potential bound over the root fold.
  have hroots : ∀ (rs : List (Fin n)) (st : DFSState n),
      (listFoldM rs st fun s r => dfsFromRoot adj fuel s r).time +
          12 * dfsPot adj (listFoldM rs st fun s r => dfsFromRoot adj fuel s r).ret [] ≤
        12 * dfsPot adj st [] + 8 * rs.length + 1 := by
    intro rs
    induction rs with
    | nil =>
      intro st
      simp only [listFoldM_nil_ret, listFoldM_nil_time]; omega
    | cons r rs ih =>
      intro st
      simp only [listFoldM_cons_ret, listFoldM_cons_time, List.length_cons]
      have hrec := ih (dfsFromRoot adj fuel st r).ret
      have hstep : (dfsFromRoot adj fuel st r).time +
          12 * dfsPot adj (dfsFromRoot adj fuel st r).ret [] ≤ 12 * dfsPot adj st [] + 7 := by
        cases hvr : st.visited[r]
        · simp only [dfsFromRoot, vget_ret, vget_time, vset_ret, vset_time, hvr,
          Bool.false_eq_true, ↓reduceIte, TimeM.time_bind, TimeM.ret_bind, TimeM.time_pure,
          TimeM.ret_pure]
          let st1 : DFSState n :=
            ⟨st.visited.set r true, st.parent.set r r, st.depth.set r 0, st.children,
             r :: st.preorder, st.compRoot.set r r⟩
          have hpot1 : dfsPot adj st1 [(r, adj[r])] + 1 = dfsPot adj st [] := by
            simp only [dfsPot, st1, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
              Nat.add_zero]
            have hsum := sum_unvisited_set_true adj st.visited r hvr
            omega
          have hle_fuel : dfsPot adj st1 [(r, adj[r])] ≤ fuel := by
            have := dfsPot_le_init adj st
            omega
          obtain ⟨hemp, ht⟩ := dfsDrain_spec_time_and_empty adj fuel st1 [(r, adj[r])] hle_fuel
          change 1 + (1 + (1 + (1 + (1 + (1 + ((dfsDrain adj fuel st1 [(r, adj[r])]).time +
            0)))))) + 12 * dfsPot adj (dfsDrain adj fuel st1 [(r, adj[r])]).ret.1 [] ≤
            12 * dfsPot adj st [] + 7
          omega
        · simp only [dfsFromRoot, vget_ret, vget_time, hvr, ↓reduceIte, TimeM.time_bind,
          TimeM.ret_bind, TimeM.time_tick, TimeM.time_pure, TimeM.ret_pure]
          omega
      omega
  have hinit_t : (initDFSState n).time = 5 * n + 5 := by
    simp [initDFSState]
    omega
  have hpot0 : dfsPot adj (initDFSState n).ret [] ≤ 2 * n + adjListSize adj :=
    dfsPot_le_init adj _
  simp only [runDFS, TimeM.time_bind]
  have hr := hroots roots (initDFSState n).ret
  dsimp only [fuel] at hr
  omega

/-- Predicate asserting that consecutive frames on the DFS stack follow non-root `parent` edges. -/
def IsParentChain {n : ℕ} (parent : Vector (Fin n) n) :
    List (Fin n × List (Fin n)) → Prop
  | [] => True
  | [_] => True
  | top :: below :: rest =>
    top.1 ≠ parent[top.1] ∧ parent[top.1] = below.1 ∧ IsParentChain parent (below :: rest)

/-- Full correctness invariant maintained throughout iterative DFS on an undirected graph `G`. -/
structure DFSInv {n : ℕ} (G : SimpleGraph (Fin n)) (A : AdjList G)
    (st : DFSState n) (stk : List (Fin n × List (Fin n))) : Prop where
  /-- `preorder` contains no duplicates. -/
  preorder_nodup : st.preorder.Nodup
  /-- `preorder` contains exactly the visited vertices. -/
  mem_preorder_iff : ∀ v : Fin n, v ∈ st.preorder ↔ st.visited[v] = true
  /-- A visited vertex is a root (`parent[v] = v`) iff `compRoot[v] = v`. -/
  root_iff : ∀ v : Fin n, st.visited[v] = true → (st.parent[v] = v ↔ st.compRoot[v] = v)
  /-- A visited vertex is a root iff its depth is `0`. -/
  depth_zero_iff : ∀ v : Fin n, st.visited[v] = true → (st.depth[v] = 0 ↔ st.parent[v] = v)
  /-- Non-root tree edge properties. -/
  parent_props : ∀ v : Fin n, st.visited[v] = true → v ≠ st.parent[v] →
    st.visited[st.parent[v]] = true ∧
      G.Adj v st.parent[v] ∧
      st.depth[v] = st.depth[st.parent[v]] + 1 ∧
      st.compRoot[v] = st.compRoot[st.parent[v]]
  /-- Every non-root child appears strictly before its parent in `preorder`. -/
  preorder_order : ∀ v : Fin n, st.visited[v] = true → v ≠ st.parent[v] →
    st.preorder.idxOf v < st.preorder.idxOf st.parent[v]
  /-- Each child list has no duplicates. -/
  children_nodup : ∀ u : Fin n, (st.children[u]).Nodup
  /-- Exact characterization of `children[u]`. -/
  mem_children_iff : ∀ u w : Fin n, w ∈ st.children[u] ↔
    st.visited[w] = true ∧ w ≠ st.parent[w] ∧ st.parent[w] = u
  /-- Every frame on the stack belongs to a visited vertex. -/
  stk_visited : ∀ p ∈ stk, st.visited[p.1] = true
  /-- No vertex appears twice on the stack. -/
  stk_nodup : (stk.map Prod.fst).Nodup
  /-- Consecutive stack frames are child-to-parent edges in the DFS tree. -/
  stk_chain : IsParentChain st.parent stk
  /-- Remaining neighbor lists on the stack are subsets of `A.adj`. -/
  stk_rem_sub : ∀ p ∈ stk, ∀ w ∈ p.2, w ∈ A.adj[p.1]
  /-- Every already-scanned neighbor of a stacked vertex is visited. -/
  stk_rem_seen : ∀ p ∈ stk, ∀ w ∈ A.adj[p.1], w ∉ p.2 → st.visited[w] = true
  /-- Every neighbor of a finished (visited, non-stacked) vertex is visited. -/
  finished_closed : ∀ u : Fin n, st.visited[u] = true → u ∉ stk.map Prod.fst →
    ∀ w : Fin n, G.Adj u w → st.visited[w] = true
  /-- Undirected DFS **no-cross-edges** property among all visited vertices. -/
  no_cross : ∀ u v : Fin n, st.visited[u] = true → st.visited[v] = true → G.Adj u v →
    IsAnc st.parent u v ∨ IsAnc st.parent v u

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

private theorem isAnc_of_stk_chain {n : ℕ} {parent : Vector (Fin n) n} :
    ∀ {u : Fin n} {ws : List (Fin n)} {rest : List (Fin n × List (Fin n))},
      IsParentChain parent ((u, ws) :: rest) →
      ∀ x ∈ ((u, ws) :: rest).map Prod.fst, IsAnc parent x u := by
  intro u ws rest hch x hx
  induction rest generalizing u ws with
  | nil =>
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hx
    exact hx ▸ IsAnc.refl parent u
  | cons q rest' ih =>
    simp only [List.map_cons, List.mem_cons] at hx
    rcases hx with rfl | hrest
    · exact IsAnc.refl parent x
    · obtain ⟨hne, hpar, hch'⟩ := hch
      have hstep : IsAnc parent q.1 u := hpar ▸ IsAnc.of_parent hne
      have hih := ih hch' (by simpa [List.map_cons, List.mem_cons] using hrest)
      exact hih.trans hstep

private theorem isAnc_set_unvisited {n : ℕ} {vis : Vector Bool n} {parent : Vector (Fin n) n}
    (hclosed : ∀ v : Fin n, vis[v] = true → v ≠ parent[v] → vis[parent[v]] = true)
    {w u : Fin n} (hw : vis[w] = false) {a b : Fin n} (hb : vis[b] = true)
    (h : IsAnc parent a b) :
    IsAnc (parent.set w u) a b := by
  induction h with
  | refl => exact IsAnc.refl _ _
  | @tail x y hbx hxy ih =>
    have hx_vis : vis[x] = true := by
      clear hxy ih
      induction hbx with
      | refl => exact hb
      | @tail c d _ hcd ihc => exact hcd.2 ▸ hclosed c ihc hcd.1
    have hxw : x ≠ w := fun heq => by rw [heq, hw] at hx_vis; cases hx_vis
    have hpar_eq : (parent.set w u)[x] = parent[x] := vec_get_set_ne parent hxw u
    exact Relation.ReflTransGen.tail ih
      ⟨by rw [hpar_eq]; exact hxy.1, by rw [hpar_eq]; exact hxy.2⟩

private theorem dfsInv_init {n : ℕ} (G : SimpleGraph (Fin n)) (A : AdjList G) :
    DFSInv G A (initDFSState n).ret [] := by
  have hvis : ∀ v : Fin n, (initDFSState n).ret.visited[v] = false := fun v => by
    change (Vector.replicate n false)[v.val] = false; simp
  have hch : ∀ u : Fin n, (initDFSState n).ret.children[u] = [] := fun u => by
    change (Vector.replicate n ([] : List (Fin n)))[u.val] = []; simp
  refine
    { preorder_nodup := by simp [initDFSState]
      mem_preorder_iff := fun v => by simp [initDFSState]
      root_iff := fun v hv => by rw [hvis v] at hv; cases hv
      depth_zero_iff := fun v hv => by rw [hvis v] at hv; cases hv
      parent_props := fun v hv => by rw [hvis v] at hv; cases hv
      preorder_order := fun v hv => by rw [hvis v] at hv; cases hv
      children_nodup := fun u => by rw [hch u]; exact List.nodup_nil
      mem_children_iff := fun u w => by rw [hch u, hvis w]; simp
      stk_visited := by simp
      stk_nodup := List.nodup_nil
      stk_chain := trivial
      stk_rem_sub := by simp
      stk_rem_seen := by simp
      finished_closed := fun u hu => by rw [hvis u] at hu; cases hu
      no_cross := fun u _ hu => by rw [hvis u] at hu; cases hu }

private theorem dfsInv_step {n : ℕ} {G : SimpleGraph (Fin n)} {A : AdjList G}
    {st : DFSState n} {stk : List (Fin n × List (Fin n))} (hinv : DFSInv G A st stk) :
    DFSInv G A (dfsStackStep A.adj st stk).ret.1 (dfsStackStep A.adj st stk).ret.2 := by
  cases stk with
  | nil => simpa [dfsStackStep] using hinv
  | cons p rest =>
    rcases p with ⟨u, ws⟩
    cases ws with
    | nil =>
      -- Popping `(u, [])` finishes `u`!
      have hstep_eq : (dfsStackStep A.adj st ((u, []) :: rest)).ret = (st, rest) := by
        simp [dfsStackStep]
      rw [hstep_eq]; dsimp only
      have hch' : IsParentChain st.parent rest := by
        cases rest with
        | nil => trivial
        | cons _ _ => exact hinv.stk_chain.2.2
      have hnd' : (rest.map Prod.fst).Nodup := (List.nodup_cons.mp hinv.stk_nodup).2
      refine
        { preorder_nodup := hinv.preorder_nodup
          mem_preorder_iff := hinv.mem_preorder_iff
          root_iff := hinv.root_iff
          depth_zero_iff := hinv.depth_zero_iff
          parent_props := hinv.parent_props
          preorder_order := hinv.preorder_order
          children_nodup := hinv.children_nodup
          mem_children_iff := hinv.mem_children_iff
          stk_visited := fun q hq => hinv.stk_visited q (List.mem_cons_of_mem _ hq)
          stk_nodup := hnd'
          stk_chain := hch'
          stk_rem_sub := fun q hq => hinv.stk_rem_sub q (List.mem_cons_of_mem _ hq)
          stk_rem_seen := fun q hq => hinv.stk_rem_seen q (List.mem_cons_of_mem _ hq)
          finished_closed := fun x hx hx_not w hxw => by
            by_cases hxu : x = u
            · subst hxu
              exact hinv.stk_rem_seen (x, []) List.mem_cons_self w ((A.mem_iff x w).mpr hxw)
                (by simp)
            · exact hinv.finished_closed x hx (by simp [hxu, hx_not]) w hxw
          no_cross := hinv.no_cross }
    | cons w ws' =>
      cases hvw : st.visited[w]
      · -- Discovering new vertex `w` from `u`!
        have hu_vis : st.visited[u] = true := hinv.stk_visited (u, w :: ws') List.mem_cons_self
        have huw : G.Adj u w :=
          (A.mem_iff u w).mp
            (hinv.stk_rem_sub (u, w :: ws') List.mem_cons_self w List.mem_cons_self)
        have hwu : w ≠ u := (G.ne_of_adj huw).symm
        have hw_not_pre : w ∉ st.preorder := fun h => by
          have := (hinv.mem_preorder_iff w).mp h
          rw [hvw] at this; cases this
        have hw_not_stk : w ∉ ((u, w :: ws') :: rest).map Prod.fst := fun h => by
          rw [List.mem_map] at h
          obtain ⟨q, hq, rfl⟩ := h
          have := hinv.stk_visited q hq
          rw [hvw] at this; cases this
        let st' : DFSState n :=
          ⟨st.visited.set w true, st.parent.set w u, st.depth.set w (st.depth[u] + 1),
           st.children.set u (w :: st.children[u]), w :: st.preorder,
           st.compRoot.set w st.compRoot[u]⟩
        let stk' := (w, A.adj[w]) :: (u, ws') :: rest
        have hstep_eq : (dfsStackStep A.adj st ((u, w :: ws') :: rest)).ret = (st', stk') := by
          simp [dfsStackStep, hvw, st', stk']
        rw [hstep_eq]; dsimp only
        have hvis_iff : ∀ v : Fin n, st'.visited[v] = true ↔ v = w ∨ st.visited[v] = true := by
          intro v
          by_cases hv : v = w
          · subst hv; simp [st']
          · simp [st', vec_get_set_ne _ hv, hv]
        have hpar_eq : ∀ v : Fin n, v ≠ w → st'.parent[v] = st.parent[v] := fun v hv =>
          vec_get_set_ne _ hv _
        have hdep_eq : ∀ v : Fin n, v ≠ w → st'.depth[v] = st.depth[v] := fun v hv =>
          vec_get_set_ne _ hv _
        have hcr_eq : ∀ v : Fin n, v ≠ w → st'.compRoot[v] = st.compRoot[v] := fun v hv =>
          vec_get_set_ne _ hv _
        have hpar_w : st'.parent[w] = u := vec_get_set_eq _ _ _
        have hdep_w : st'.depth[w] = st.depth[u] + 1 := vec_get_set_eq _ _ _
        have hcr_w : st'.compRoot[w] = st.compRoot[u] := vec_get_set_eq _ _ _
        have hcr_u_ne_w : st.compRoot[u] ≠ w := by
          intro heq
          have hvis_cr : ∀ (d : ℕ) (v : Fin n), st.visited[v] = true → st.depth[v] = d →
              st.visited[st.compRoot[v]] = true := by
            intro d
            induction d with
            | zero =>
              intro v hv hd0
              have hpv := (hinv.depth_zero_iff v hv).mp hd0
              have hcv := (hinv.root_iff v hv).mp hpv
              simp only [hcv, hv]
            | succ d ih =>
              intro v hv hds
              have hne : v ≠ st.parent[v] := fun hp => by
                have := (hinv.depth_zero_iff v hv).mpr hp.symm
                omega
              obtain ⟨hpv, _, hdp, hcp⟩ := hinv.parent_props v hv hne
              simp only [hcp]
              exact ih st.parent[v] hpv (by omega)
          have hvu := hvis_cr st.depth[u] u hu_vis rfl
          simp only [heq, hvw] at hvu
          cases hvu
        have hparent_closed : ∀ v : Fin n, st.visited[v] = true → v ≠ st.parent[v] →
            st.visited[st.parent[v]] = true := fun v hv hne => (hinv.parent_props v hv hne).1
        refine
          { preorder_nodup := List.nodup_cons.mpr ⟨hw_not_pre, hinv.preorder_nodup⟩
            mem_preorder_iff := fun v => by
              simp only [st', List.mem_cons, hinv.mem_preorder_iff]
              exact (hvis_iff v).symm
            root_iff := fun v hv => by
              rcases (hvis_iff v).mp hv with hvw_eq | hv_old
              · subst hvw_eq
                rw [hpar_w, hcr_w]
                exact ⟨fun h => absurd h.symm hwu, fun h => absurd h hcr_u_ne_w⟩
              · have hvw_ne : v ≠ w := fun h => by simp only [h, hvw] at hv_old; cases hv_old
                rw [hpar_eq v hvw_ne, hcr_eq v hvw_ne]
                exact hinv.root_iff v hv_old
            depth_zero_iff := fun v hv => by
              rcases (hvis_iff v).mp hv with hvw_eq | hv_old
              · subst hvw_eq
                rw [hdep_w, hpar_w]
                exact ⟨fun h => by omega, fun h => absurd h.symm hwu⟩
              · have hvw_ne : v ≠ w := fun h => by simp only [h, hvw] at hv_old; cases hv_old
                rw [hdep_eq v hvw_ne, hpar_eq v hvw_ne]
                exact hinv.depth_zero_iff v hv_old
            parent_props := fun v hv hne => by
              rcases (hvis_iff v).mp hv with hvw_eq | hv_old
              · subst hvw_eq
                simp only [hpar_w, hdep_w, hcr_w, hdep_eq u hwu.symm, hcr_eq u hwu.symm]
                exact ⟨(hvis_iff u).mpr (Or.inr hu_vis), huw.symm, trivial, trivial⟩
              · have hvw_ne : v ≠ w := fun h => by simp only [h, hvw] at hv_old; cases hv_old
                simp only [hpar_eq v hvw_ne] at hne ⊢
                obtain ⟨hpv, hadj, hdp, hcp⟩ := hinv.parent_props v hv_old hne
                have hpw_ne : st.parent[v] ≠ w := fun h => by simp only [h, hvw] at hpv; cases hpv
                rw [hdep_eq v hvw_ne, hdep_eq _ hpw_ne, hcr_eq v hvw_ne, hcr_eq _ hpw_ne]
                exact ⟨(hvis_iff _).mpr (Or.inr hpv), hadj, hdp, hcp⟩
            preorder_order := fun v hv hne => by
              rcases (hvis_iff v).mp hv with hvw_eq | hv_old
              · subst hvw_eq
                rw [hpar_w]
                change (v :: st.preorder).idxOf v < (v :: st.preorder).idxOf u
                rw [List.idxOf_cons_self, List.idxOf_cons_ne _ hwu]
                exact Nat.zero_lt_succ _
              · have hvw_ne : v ≠ w := fun h => by simp only [h, hvw] at hv_old; cases hv_old
                rw [hpar_eq v hvw_ne] at hne ⊢
                have hpv := (hinv.parent_props v hv_old hne).1
                have hpw_ne : st.parent[v] ≠ w := fun h => by simp only [h, hvw] at hpv; cases hpv
                change (w :: st.preorder).idxOf v < (w :: st.preorder).idxOf st.parent[v]
                rw [List.idxOf_cons_ne _ hvw_ne.symm, List.idxOf_cons_ne _ hpw_ne.symm]
                exact Nat.succ_lt_succ (hinv.preorder_order v hv_old hne)
            children_nodup := fun x => by
              by_cases hxu : x = u
              · subst hxu
                have hch_x : st'.children[x] = w :: st.children[x] := vec_get_set_eq _ _ _
                rw [hch_x]
                refine List.nodup_cons.mpr ⟨?_, hinv.children_nodup x⟩
                intro hmem
                have := ((hinv.mem_children_iff x w).mp hmem).1
                rw [hvw] at this; cases this
              · have hch_x : st'.children[x] = st.children[x] := vec_get_set_ne _ hxu _
                rw [hch_x]
                exact hinv.children_nodup x
            mem_children_iff := fun x y => by
              by_cases hxu : x = u
              · subst hxu
                have hch_x : st'.children[x] = w :: st.children[x] := vec_get_set_eq _ _ _
                rw [hch_x, List.mem_cons, hinv.mem_children_iff]
                by_cases hyw : y = w
                · subst hyw
                  rw [hvis_iff, hpar_w]
                  simp [hwu]
                · rw [hvis_iff, hpar_eq y hyw]
                  simp [hyw]
              · have hch_x : st'.children[x] = st.children[x] := vec_get_set_ne _ hxu _
                rw [hch_x, hinv.mem_children_iff]
                by_cases hyw : y = w
                · subst hyw
                  simp [hvw, hpar_w, Ne.symm hxu]
                · rw [hvis_iff, hpar_eq y hyw]
                  simp [hyw]
            stk_visited := fun q hq => by
              simp only [stk', List.mem_cons] at hq
              rcases hq with rfl | rfl | hr
              · exact (hvis_iff w).mpr (Or.inl rfl)
              · exact (hvis_iff u).mpr (Or.inr hu_vis)
              · exact (hvis_iff q.1).mpr (Or.inr (hinv.stk_visited q (List.mem_cons_of_mem _ hr)))
            stk_nodup := by
              have hmap : stk'.map Prod.fst = w :: ((u, w :: ws') :: rest).map Prod.fst := rfl
              rw [hmap]
              exact List.nodup_cons.mpr ⟨hw_not_stk, hinv.stk_nodup⟩
            stk_chain := by
              have hch_tail : IsParentChain st'.parent ((u, ws') :: rest) := by
                have hbase := hinv.stk_chain
                have hconv : ∀ (L : List (Fin n × List (Fin n))),
                    (∀ q ∈ L, q.1 ≠ w) →
                    IsParentChain st.parent L → IsParentChain st'.parent L := by
                  intro L
                  induction L with
                  | nil => intro _ _; trivial
                  | cons a as ih =>
                    cases as with
                    | nil => intro _ _; trivial
                    | cons b bs =>
                      intro hneL hL
                      obtain ⟨h1, h2, h3⟩ := hL
                      refine ⟨?_, ?_, ih (fun q hq => hneL q (List.mem_cons_of_mem a hq)) h3⟩
                      · rw [hpar_eq a.1 (hneL a List.mem_cons_self)]; exact h1
                      · rw [hpar_eq a.1 (hneL a List.mem_cons_self)]; exact h2
                apply hconv ((u, ws') :: rest)
                · intro q hq heq
                  apply hw_not_stk
                  simp only [List.mem_cons] at hq
                  rcases hq with rfl | hr
                  · exact heq ▸ List.mem_cons_self
                  · exact List.mem_cons_of_mem u (List.mem_map.mpr ⟨q, hr, heq⟩)
                · cases rest with
                  | nil => trivial
                  | cons q rest' => exact hbase
              exact ⟨by rw [hpar_w]; exact hwu, hpar_w, hch_tail⟩
            stk_rem_sub := fun q hq x hx => by
              simp only [stk', List.mem_cons] at hq
              rcases hq with rfl | rfl | hr
              · exact hx
              · exact hinv.stk_rem_sub (u, w :: ws') List.mem_cons_self x
                  (List.mem_cons_of_mem w hx)
              · exact hinv.stk_rem_sub q (List.mem_cons_of_mem _ hr) x hx
            stk_rem_seen := fun q hq x hx hxnot => by
              simp only [stk', List.mem_cons] at hq
              rcases hq with rfl | rfl | hr
              · exact absurd hx hxnot
              · by_cases hxw : x = w
                · exact (hvis_iff x).mpr (Or.inl hxw)
                · exact (hvis_iff x).mpr (Or.inr (hinv.stk_rem_seen (u, w :: ws') List.mem_cons_self
                    x hx (by simp [hxw, hxnot])))
              · exact (hvis_iff x).mpr (Or.inr (hinv.stk_rem_seen q (List.mem_cons_of_mem _ hr)
                  x hx hxnot))
            finished_closed := fun x hx hxnot y hxy => by
              have hxw : x ≠ w := fun h => hxnot (h ▸ List.mem_cons_self)
              have hx_old : st.visited[x] = true := ((hvis_iff x).mp hx).resolve_left hxw
              have hxnot_old : x ∉ ((u, w :: ws') :: rest).map Prod.fst := fun h =>
                hxnot (List.mem_cons_of_mem w h)
              exact (hvis_iff y).mpr (Or.inr (hinv.finished_closed x hx_old hxnot_old y hxy))
            no_cross := fun a b ha hb hab => by
              have hlift : ∀ x y : Fin n, st.visited[y] = true → IsAnc st.parent x y →
                  IsAnc st'.parent x y := fun x y hy h =>
                isAnc_set_unvisited hparent_closed hvw hy h
              have hanc_stk : ∀ x ∈ ((u, w :: ws') :: rest).map Prod.fst, IsAnc st'.parent x w := by
                intro x hx
                have hxu : IsAnc st.parent x u := isAnc_of_stk_chain hinv.stk_chain x hx
                exact (hlift x u hu_vis hxu).trans (hpar_w ▸ IsAnc.of_parent (hpar_w.symm ▸ hwu))
              rcases (hvis_iff a).mp ha with haw | ha_old <;>
                rcases (hvis_iff b).mp hb with hbw | hb_old
              · rw [haw, hbw] at hab; exact absurd hab (G.loopless.irrefl w)
              · right
                rw [haw]
                have hb_stk : b ∈ ((u, w :: ws') :: rest).map Prod.fst := by
                  by_contra hnot
                  have := hinv.finished_closed b hb_old hnot w (haw ▸ hab.symm)
                  rw [hvw] at this; cases this
                exact hanc_stk b hb_stk
              · left
                rw [hbw]
                have ha_stk : a ∈ ((u, w :: ws') :: rest).map Prod.fst := by
                  by_contra hnot
                  have := hinv.finished_closed a ha_old hnot w (hbw ▸ hab)
                  rw [hvw] at this; cases this
                exact hanc_stk a ha_stk
              · rcases hinv.no_cross a b ha_old hb_old hab with h1 | h2
                · exact Or.inl (hlift a b hb_old h1)
                · exact Or.inr (hlift b a ha_old h2) }
      · -- `w` is already visited: skip `w`!
        have hstep_eq : (dfsStackStep A.adj st ((u, w :: ws') :: rest)).ret =
            (st, (u, ws') :: rest) := by
          simp [dfsStackStep, hvw]
        rw [hstep_eq]; dsimp only
        refine
          { preorder_nodup := hinv.preorder_nodup
            mem_preorder_iff := hinv.mem_preorder_iff
            root_iff := hinv.root_iff
            depth_zero_iff := hinv.depth_zero_iff
            parent_props := hinv.parent_props
            preorder_order := hinv.preorder_order
            children_nodup := hinv.children_nodup
            mem_children_iff := hinv.mem_children_iff
            stk_visited := fun q hq => by
              simp only [List.mem_cons] at hq
              rcases hq with rfl | hr
              · exact hinv.stk_visited (u, w :: ws') List.mem_cons_self
              · exact hinv.stk_visited q (List.mem_cons_of_mem _ hr)
            stk_nodup := hinv.stk_nodup
            stk_chain := by
              have hbase := hinv.stk_chain
              cases rest with
              | nil => trivial
              | cons q rest' => exact hbase
            stk_rem_sub := fun q hq x hx => by
              simp only [List.mem_cons] at hq
              rcases hq with rfl | hr
              · exact hinv.stk_rem_sub (u, w :: ws') List.mem_cons_self x
                  (List.mem_cons_of_mem w hx)
              · exact hinv.stk_rem_sub q (List.mem_cons_of_mem _ hr) x hx
            stk_rem_seen := fun q hq x hx hxnot => by
              simp only [List.mem_cons] at hq
              rcases hq with rfl | hr
              · by_cases hxw : x = w
                · exact hxw ▸ hvw
                · exact hinv.stk_rem_seen (u, w :: ws') List.mem_cons_self x hx
                    (by simp [hxw, hxnot])
              · exact hinv.stk_rem_seen q (List.mem_cons_of_mem _ hr) x hx hxnot
            finished_closed := hinv.finished_closed
            no_cross := hinv.no_cross }

private theorem dfsInv_drain {n : ℕ} {G : SimpleGraph (Fin n)} {A : AdjList G} :
    ∀ (fuel : ℕ) (st : DFSState n) (stk : List (Fin n × List (Fin n))),
      DFSInv G A st stk →
      DFSInv G A (dfsDrain A.adj fuel st stk).ret.1 (dfsDrain A.adj fuel st stk).ret.2 := by
  intro fuel
  induction fuel with
  | zero => intro st stk hinv; simpa [dfsDrain] using hinv
  | succ fuel ih =>
    intro st stk hinv
    cases stk with
    | nil => simpa [dfsDrain] using hinv
    | cons p rest =>
      simp only [dfsDrain, TimeM.ret_bind]
      exact ih _ _ (dfsInv_step hinv)

private theorem dfsStackStep_visited_mono {n : ℕ} (adj : Vector (List (Fin n)) n)
    (st : DFSState n) (stk : List (Fin n × List (Fin n))) (v : Fin n)
    (hv : st.visited[v] = true) :
    (dfsStackStep adj st stk).ret.1.visited[v] = true := by
  cases stk with
  | nil => simpa [dfsStackStep] using hv
  | cons p rest =>
    rcases p with ⟨u, ws⟩
    cases ws with
    | nil => simpa [dfsStackStep] using hv
    | cons w ws' =>
      cases hvw : st.visited[w]
      · simp only [dfsStackStep, vget_ret, vset_ret, hvw, Bool.false_eq_true, ↓reduceIte,
        TimeM.ret_bind, TimeM.ret_pure]
        by_cases hvw' : v = w
        · subst hvw'; exact vec_get_set_eq _ _ _
        · rw [vec_get_set_ne _ hvw']; exact hv
      · simpa [dfsStackStep, hvw] using hv

private theorem dfsDrain_visited_mono {n : ℕ} (adj : Vector (List (Fin n)) n) :
    ∀ (fuel : ℕ) (st : DFSState n) (stk : List (Fin n × List (Fin n))) (v : Fin n),
      st.visited[v] = true → (dfsDrain adj fuel st stk).ret.1.visited[v] = true := by
  intro fuel
  induction fuel with
  | zero => intro st stk v hv; simpa [dfsDrain] using hv
  | succ fuel ih =>
    intro st stk v hv
    cases stk with
    | nil => simpa [dfsDrain] using hv
    | cons p rest =>
      simp only [dfsDrain, TimeM.ret_bind]
      exact ih _ _ v (dfsStackStep_visited_mono adj st (p :: rest) v hv)

private theorem dfsInv_fromRoot {n : ℕ} {G : SimpleGraph (Fin n)} {A : AdjList G}
    {fuel : ℕ} {st : DFSState n} (hinv : DFSInv G A st []) (r : Fin n)
    (hfuel : 2 * n + adjListSize A.adj ≤ fuel) :
    DFSInv G A (dfsFromRoot A.adj fuel st r).ret [] ∧
      (dfsFromRoot A.adj fuel st r).ret.visited[r] = true ∧
      ∀ v : Fin n, st.visited[v] = true → (dfsFromRoot A.adj fuel st r).ret.visited[v] = true := by
  cases hvr : st.visited[r]
  · have hr_not_pre : r ∉ st.preorder := fun h => by
      have := (hinv.mem_preorder_iff r).mp h
      rw [hvr] at this; cases this
    let st1 : DFSState n :=
      ⟨st.visited.set r true, st.parent.set r r, st.depth.set r 0, st.children,
       r :: st.preorder, st.compRoot.set r r⟩
    have hvis1 : ∀ v : Fin n, st1.visited[v] = true ↔ v = r ∨ st.visited[v] = true := by
      intro v
      by_cases hv : v = r
      · subst hv; simp [st1]
      · simp [st1, vec_get_set_ne _ hv, hv]
    have hparent_closed : ∀ v : Fin n, st.visited[v] = true → v ≠ st.parent[v] →
        st.visited[st.parent[v]] = true := fun v hv hne => (hinv.parent_props v hv hne).1
    have hinv1 : DFSInv G A st1 [(r, A.adj[r])] :=
      { preorder_nodup := List.nodup_cons.mpr ⟨hr_not_pre, hinv.preorder_nodup⟩
        mem_preorder_iff := fun v => by
          simp only [st1, List.mem_cons, hinv.mem_preorder_iff]
          exact (hvis1 v).symm
        root_iff := fun v hv => by
          rcases (hvis1 v).mp hv with rfl | hv_old
          · simp [st1]
          · have hvr_ne : v ≠ r := fun h => by simp only [h, hvr] at hv_old; cases hv_old
            simp only [st1, vec_get_set_ne _ hvr_ne]
            exact hinv.root_iff v hv_old
        depth_zero_iff := fun v hv => by
          rcases (hvis1 v).mp hv with rfl | hv_old
          · simp [st1]
          · have hvr_ne : v ≠ r := fun h => by simp only [h, hvr] at hv_old; cases hv_old
            simp only [st1, vec_get_set_ne _ hvr_ne]
            exact hinv.depth_zero_iff v hv_old
        parent_props := fun v hv hne => by
          rcases (hvis1 v).mp hv with rfl | hv_old
          · exact absurd (vec_get_set_eq st.parent v v).symm hne
          · have hvr_ne : v ≠ r := fun h => by simp only [h, hvr] at hv_old; cases hv_old
            simp only [st1, vec_get_set_ne _ hvr_ne] at hne ⊢
            obtain ⟨hpv, hadj, hdp, hcp⟩ := hinv.parent_props v hv_old hne
            have hpr_ne : st.parent[v] ≠ r := fun h => by simp only [h, hvr] at hpv; cases hpv
            simp only [vec_get_set_ne _ hpr_ne]
            exact ⟨hpv, hadj, hdp, hcp⟩
        preorder_order := fun v hv hne => by
          rcases (hvis1 v).mp hv with rfl | hv_old
          · exact absurd (vec_get_set_eq st.parent v v).symm hne
          · have hvr_ne : v ≠ r := fun h => by simp only [h, hvr] at hv_old; cases hv_old
            simp only [st1, vec_get_set_ne _ hvr_ne] at hne ⊢
            have hpv := (hinv.parent_props v hv_old hne).1
            have hpr_ne : st.parent[v] ≠ r := fun h => by simp only [h, hvr] at hpv; cases hpv
            rw [List.idxOf_cons_ne _ hvr_ne.symm, List.idxOf_cons_ne _ hpr_ne.symm]
            exact Nat.succ_lt_succ (hinv.preorder_order v hv_old hne)
        children_nodup := hinv.children_nodup
        mem_children_iff := fun x y => by
          rw [show st1.children[x] = st.children[x] from rfl, hinv.mem_children_iff]
          by_cases hyr : y = r
          · subst hyr
            simp [hvr, st1]
          · simp [st1, vec_get_set_ne _ hyr]
        stk_visited := fun q hq => by
          rw [List.mem_singleton] at hq
          subst hq
          exact (hvis1 r).mpr (Or.inl rfl)
        stk_nodup := by simp
        stk_chain := trivial
        stk_rem_sub := fun q hq w hw => by
          rw [List.mem_singleton] at hq; subst hq; exact hw
        stk_rem_seen := fun q hq w hw hwnot => by
          rw [List.mem_singleton] at hq; subst hq; exact absurd hw hwnot
        finished_closed := fun x hx hxnot y hxy => by
          have hxr : x ≠ r := fun h => hxnot (by simp [h])
          have hx_old : st.visited[x] = true := ((hvis1 x).mp hx).resolve_left hxr
          exact (hvis1 y).mpr (Or.inr (hinv.finished_closed x hx_old (by simp) y hxy))
        no_cross := fun a b ha hb hab => by
          have hlift : ∀ x y : Fin n, st.visited[y] = true → IsAnc st.parent x y →
              IsAnc st1.parent x y := fun x y hy h =>
            isAnc_set_unvisited hparent_closed hvr hy h
          rcases (hvis1 a).mp ha with har | ha_old <;>
            rcases (hvis1 b).mp hb with hbr | hb_old
          · rw [har, hbr] at hab; exact absurd hab (G.loopless.irrefl r)
          · exfalso
            have := hinv.finished_closed b hb_old (by simp) r (har ▸ hab.symm)
            rw [hvr] at this; cases this
          · exfalso
            have := hinv.finished_closed a ha_old (by simp) r (hbr ▸ hab)
            rw [hvr] at this; cases this
          · rcases hinv.no_cross a b ha_old hb_old hab with h1 | h2
            · exact Or.inl (hlift a b hb_old h1)
            · exact Or.inr (hlift b a ha_old h2) }
    have hpot1 : dfsPot A.adj st1 [(r, A.adj[r])] ≤ fuel := by
      have hsum := sum_unvisited_set_true A.adj st.visited r hvr
      have hle := dfsPot_le_init A.adj st
      simp only [dfsPot, st1, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Nat.add_zero] at hle ⊢
      omega
    have hemp := (dfsDrain_spec_time_and_empty A.adj fuel st1 [(r, A.adj[r])] hpot1).1
    have hinv_end := dfsInv_drain fuel st1 [(r, A.adj[r])] hinv1
    rw [hemp] at hinv_end
    have hret : (dfsFromRoot A.adj fuel st r).ret =
        (dfsDrain A.adj fuel st1 [(r, A.adj[r])]).ret.1 := by
      simp [dfsFromRoot, hvr, st1]
    rw [hret]
    refine ⟨hinv_end,
      dfsDrain_visited_mono A.adj fuel st1 [(r, A.adj[r])] r ((hvis1 r).mpr (Or.inl rfl)),
      fun v hv => dfsDrain_visited_mono A.adj fuel st1 [(r, A.adj[r])] v
        ((hvis1 v).mpr (Or.inr hv))⟩
  · have hret : (dfsFromRoot A.adj fuel st r).ret = st := by
      simp [dfsFromRoot, hvr]
    rw [hret]
    exact ⟨hinv, hvr, fun _ hv => hv⟩

/-- Master correctness theorem for `runDFS`: the resulting `DFSState` satisfies `DFSInv G A st []`,
visits every root in `roots`, and visits every vertex reachable from a root in `roots`. -/
theorem runDFS_spec {n : ℕ} {G : SimpleGraph (Fin n)} (A : AdjList G) (roots : List (Fin n)) :
    let st := (runDFS A.adj roots).ret
    DFSInv G A st [] ∧
      (∀ r ∈ roots, st.visited[r] = true) ∧
      (∀ u v : Fin n, st.visited[u] = true → G.Reachable u v → st.visited[v] = true) := by
  have hsz := (computeAdjSize_spec A.adj).1
  let fuel := 2 * n + (computeAdjSize A.adj).ret + 1
  have hfuel : 2 * n + adjListSize A.adj ≤ fuel := by omega
  have hfold : ∀ (rs : List (Fin n)) (st : DFSState n), DFSInv G A st [] →
      let st' := (listFoldM rs st fun s r => dfsFromRoot A.adj fuel s r).ret
      DFSInv G A st' [] ∧
        (∀ v : Fin n, st.visited[v] = true → st'.visited[v] = true) ∧
        (∀ r ∈ rs, st'.visited[r] = true) := by
    intro rs
    induction rs with
    | nil =>
      intro st hinv
      exact ⟨hinv, fun _ hv => hv, by simp⟩
    | cons r rs ih =>
      intro st hinv
      obtain ⟨hinv1, hr1, hmono1⟩ := dfsInv_fromRoot hinv r hfuel
      obtain ⟨hinv2, hmono2, hrs2⟩ := ih _ hinv1
      simp only [listFoldM_cons_ret]
      refine ⟨hinv2, fun v hv => hmono2 v (hmono1 v hv), fun x hx => ?_⟩
      rw [List.mem_cons] at hx
      rcases hx with rfl | hx'
      · exact hmono2 x hr1
      · exact hrs2 x hx'
  obtain ⟨hinv_end, _, hroots_vis⟩ := hfold roots (initDFSState n).ret (dfsInv_init G A)
  have hrun_eq : (runDFS A.adj roots).ret =
      (listFoldM roots (initDFSState n).ret fun s r => dfsFromRoot A.adj fuel s r).ret := rfl
  rw [hrun_eq]
  refine ⟨hinv_end, hroots_vis, fun u v hu hreach => ?_⟩
  obtain ⟨w⟩ := hreach
  induction w with
  | nil => exact hu
  | @cons a b c hab _ ih =>
    exact ih (hinv_end.finished_closed a hu (by simp) b hab)

/-- Running `runDFS` from `List.finRange n` visits every vertex of `Fin n`. -/
theorem runDFS_finRange_visited {n : ℕ} {G : SimpleGraph (Fin n)} (A : AdjList G) (v : Fin n) :
    (runDFS A.adj (List.finRange n)).ret.visited[v] = true :=
  (runDFS_spec A (List.finRange n)).2.1 v (List.mem_finRange v)

/-- Running `runDFS` from `[r₀]` on a connected graph visits every vertex and assigns every
vertex the single component root `r₀`. -/
theorem runDFS_connected_single_root {n : ℕ} {G : SimpleGraph (Fin n)} (A : AdjList G)
    (hconn : G.Connected) (r₀ : Fin n) :
    let st := (runDFS A.adj [r₀]).ret
    (∀ v : Fin n, st.visited[v] = true) ∧
      (∀ v : Fin n, st.compRoot[v] = r₀) ∧
      (∀ v : Fin n, st.parent[v] = v ↔ v = r₀) := by
  obtain ⟨hinv, hroots, hreach⟩ := runDFS_spec A [r₀]
  have hr0 : (runDFS A.adj [r₀]).ret.visited[r₀] = true := hroots r₀ List.mem_cons_self
  have hall : ∀ v : Fin n, (runDFS A.adj [r₀]).ret.visited[v] = true := fun v =>
    hreach r₀ v hr0 (hconn r₀ v)
  have hcr_eq : ∀ v : Fin n, (runDFS A.adj [r₀]).ret.compRoot[v] = r₀ := by
    let st := (runDFS A.adj [r₀]).ret
    have hstep : ∀ {a b : Fin n}, G.Adj a b → st.compRoot[a] = st.compRoot[b] := by
      intro a b hab
      have hanc_cr : ∀ {x y : Fin n}, IsAnc st.parent x y → st.compRoot[y] = st.compRoot[x] := by
        intro x y h
        induction h with
        | refl => rfl
        | @tail c d _ hcd ih =>
          dsimp only [st] at ih ⊢
          rw [ih, (hinv.parent_props c (hall c) hcd.1).2.2.2]
          have hpar : (runDFS A.adj [r₀]).ret.parent[c] = d := hcd.2
          simp only [hpar]
      rcases hinv.no_cross a b (hall a) (hall b) hab with h1 | h2
      · exact (hanc_cr h1).symm
      · exact hanc_cr h2
    -- Wait: check `st.compRoot[r₀] = r₀`!
    -- Since `r₀` is the first root, `r₀` is the ONLY vertex with `parent[v] = v`?
    -- Actually, prove `st.compRoot[r₀] = r₀` directly from `dfsFromRoot`!
    have hr0_cr : st.compRoot[r₀] = r₀ := by
      -- Since `st.preorder` ends at `r₀`? Even simpler: any vertex with `compRoot = c` has
      -- `depth[c] = 0`, and `r₀` was discovered first (`depth = 0`)! Wait: `dfsStackStep` NEVER
      -- modifies `compRoot[r₀]` once `visited[r₀] = true`!
      have hconst : ∀ (fuel : ℕ) (s : DFSState n) (stk : List (Fin n × List (Fin n))) (v : Fin n),
          s.visited[v] = true → (dfsDrain A.adj fuel s stk).ret.1.compRoot[v] = s.compRoot[v] := by
        intro fuel
        induction fuel with
        | zero => intro s stk v _; simp [dfsDrain]
        | succ fuel ih =>
          intro s stk v hv
          cases stk with
          | nil => simp [dfsDrain]
          | cons p rest =>
            simp only [dfsDrain, TimeM.ret_bind]
            have hstep_cr :
                (dfsStackStep A.adj s (p :: rest)).ret.1.compRoot[v] = s.compRoot[v] := by
              rcases p with ⟨u, ws⟩
              cases ws with
              | nil => simp [dfsStackStep]
              | cons w ws' =>
                cases hvw : s.visited[w]
                · have hvw_ne : v ≠ w := fun h => by rw [h, hvw] at hv; cases hv
                  simp [dfsStackStep, hvw, vec_get_set_ne _ hvw_ne]
                · simp [dfsStackStep, hvw]
            rw [ih _ _ v (dfsStackStep_visited_mono A.adj s (p :: rest) v hv), hstep_cr]
      have hinit_f : (initDFSState n).ret.visited[r₀] = false := by
        change (Vector.replicate n false)[r₀.val] = false; simp
      change (listFoldM [r₀] (initDFSState n).ret _).ret.compRoot[r₀] = r₀
      simp only [listFoldM_cons_ret, listFoldM_nil_ret, TimeM.ret_bind, dfsFromRoot, vget_ret,
        vset_ret, hinit_f, Bool.false_eq_true, ↓reduceIte, TimeM.ret_pure]
      rw [hconst]
      · exact vec_get_set_eq _ _ _
      · exact vec_get_set_eq _ _ _
    intro v
    obtain ⟨w⟩ := hconn r₀ v
    have hwalk : ∀ {a b : Fin n} (p : G.Walk a b), st.compRoot[a] = st.compRoot[b] := by
      intro a b p
      induction p with
      | nil => rfl
      | cons hab _ ih => exact (hstep hab).trans ih
    exact (hwalk w).symm.trans hr0_cr
  refine ⟨hall, hcr_eq, fun v => ?_⟩
  rw [hinv.root_iff v (hall v), hcr_eq v]
  exact eq_comm

end Papers.arxiv_2202_13727
