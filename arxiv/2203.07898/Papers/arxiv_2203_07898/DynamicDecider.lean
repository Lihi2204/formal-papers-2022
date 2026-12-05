module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karl Bringmann, Sándor Kisfaludi-Bak,
   Marvin Künnemann, Dániel Marx, André Nusser, "Dynamic Time Warping Under Translation:
   Approximation Guided by Space-Filling Curves", arXiv:2203.07898,
   https://arxiv.org/abs/2203.07898. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_07898.DenseBoxes
public import Papers.arxiv_2203_07898.ParallelDFS
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Log

/-!
# Dynamic Shortest-Path Grid Interface and Space-Filling Approximate Decider

This module formalizes the offline dynamic directed-grid shortest-path interface on `G_DTW^E`
(`main.tex:457-460`), constructs an unconditional exact DP inhabitant `dpGridSPSolver`, and
combines `DenseBoxes` (`lem:correctness`) with `ParallelDFS` (`lem:few_updates`,
`lem:explicit_updates`) to obtain the dynamic approximate decision procedure for DTW under
translation in `(ℝ^d, L_p)` (`main.tex:535-541`).

## Main definitions

* `Papers.arxiv_2203_07898.GridSPOp`, `Papers.arxiv_2203_07898.evalGridSPOps`:
  offline sequence of edge-weight updates and `s`-`t` shortest-path queries on `G_DTW^E`.
* `Papers.arxiv_2203_07898.DynamicGridSPSolver`:
  operational specification of a dynamic `(1 + ε_ds)`-approximate `s`-`t` shortest-path data
  structure on `G_DTW^E` with update time `U(N)` and query time `Q(N)`.
* `Papers.arxiv_2203_07898.dpGridSPSolver`:
  unconditional exact (`ε_ds = 0`) inhabitant using edge-weighted DAG DP (`U(N) = 1`,
  `Q(N) = 3N + 1`).
* `Papers.arxiv_2203_07898.mergeUpdatesAndQueries`:
  linear-time merge of z-sorted node-weight updates and z-sorted candidate translation queries.
* `Papers.arxiv_2203_07898.dynamicApproxDecider`:
  the dynamic `(1 + ε)`-approximate decider for DTW under translation in `(ℝ^d, L_p)`.

## Main results

* `Papers.arxiv_2203_07898.dynamicApproxDecider_spec`:
  if `dynamicApproxDecider` returns `true`, then `d_DTW^T(π, σ) ≤ (1 + ε) δ`;
  if it returns `false`, then `δ < d_DTW^T(π, σ)`.
* `Papers.arxiv_2203_07898.dynamicApproxDecider_time_le`:
  running time `O_d(U(nm) (nm / ε^d) log (n / ε) + Q(nm) (m / ε^d))` (`main.tex:537`).
-/

public section

namespace Papers.arxiv_2203_07898

open Cslib.Algorithms.Lean (TimeM)
open scoped ENNReal

/-! ### Offline dynamic shortest-path operations on `G_DTW^E` (`main.tex:457-460`) -/

/-- Decidable equality on directed edges of `G_DTW^E`. -/
instance instDecidableEqGridEdge {n m : ℕ} : DecidableEq (GridEdge n m) := fun e₁ e₂ =>
  decidable_of_iff (e₁.src = e₂.src ∧ e₁.dst = e₂.dst)
    ⟨fun ⟨h1, h2⟩ => GridEdge.ext h1 h2, fun h => by subst h; exact ⟨rfl, rfl⟩⟩

/-- An offline operation on the directed edge-weighted grid graph `G_DTW^E`. -/
inductive GridSPOp (n m : ℕ) where
  /-- Update the weight of directed edge `e` to `w`. -/
  | updateEdge (e : GridEdge n m) (w : ℝ) : GridSPOp n m
  /-- Query the `s`-`t` shortest-path distance in `G_DTW^E`. -/
  | query : GridSPOp n m

/-- Number of edge-weight updates in an operation trace. -/
def numUpdates {n m : ℕ} : List (GridSPOp n m) → ℕ
  | [] => 0
  | .updateEdge _ _ :: rest => 1 + numUpdates rest
  | .query :: rest => numUpdates rest

/-- Number of `s`-`t` distance queries in an operation trace. -/
def numQueries {n m : ℕ} : List (GridSPOp n m) → ℕ
  | [] => 0
  | .updateEdge _ _ :: rest => numQueries rest
  | .query :: rest => 1 + numQueries rest

/-- Additivity of `numUpdates` over list concatenation. -/
theorem numUpdates_append {n m : ℕ} (l₁ l₂ : List (GridSPOp n m)) :
    numUpdates (l₁ ++ l₂) = numUpdates l₁ + numUpdates l₂ := by
  induction l₁ with
  | nil => simp [numUpdates]
  | cons op rest ih =>
    cases op with
    | updateEdge _ _ => simp only [List.cons_append, numUpdates, ih]; omega
    | query => simp only [List.cons_append, numUpdates, ih]

/-- Additivity of `numQueries` over list concatenation. -/
theorem numQueries_append {n m : ℕ} (l₁ l₂ : List (GridSPOp n m)) :
    numQueries (l₁ ++ l₂) = numQueries l₁ + numQueries l₂ := by
  induction l₁ with
  | nil => simp [numQueries]
  | cons op rest ih =>
    cases op with
    | updateEdge _ _ => simp only [List.cons_append, numQueries, ih]
    | query => simp only [List.cons_append, numQueries, ih]; omega

/-- Exact reference semantics of an offline operation trace on `G_DTW^E`: returns the list of
exact `s`-`t` shortest-path distances at every `query` operation. -/
noncomputable def evalGridSPOps {n m : ℕ} (init : GridEdge n m → ℝ) :
    List (GridSPOp n m) → List ℝ
  | [] => []
  | .updateEdge e w :: rest => evalGridSPOps (Function.update init e w) rest
  | .query :: rest => gridEdgeDist init :: evalGridSPOps init rest

/-- The output of `evalGridSPOps` has one entry per `query` operation. -/
theorem length_evalGridSPOps {n m : ℕ} (init : GridEdge n m → ℝ) (ops : List (GridSPOp n m)) :
    (evalGridSPOps init ops).length = numQueries ops := by
  induction ops generalizing init with
  | nil => simp [evalGridSPOps, numQueries]
  | cons op rest ih =>
    cases op with
    | updateEdge e w => simp [evalGridSPOps, numQueries, ih]
    | query => simp [evalGridSPOps, numQueries, ih]; omega

/-- Predicate that all initial and updated edge weights in an operation trace are non-negative. -/
@[expose] def AllNonnegWeights {n m : ℕ} (init : GridEdge n m → ℝ)
    (ops : List (GridSPOp n m)) : Prop :=
  (∀ e, 0 ≤ init e) ∧ ∀ e w, GridSPOp.updateEdge e w ∈ ops → 0 ≤ w

/-- Operational specification of a dynamic `(1 + approxErr)`-approximate `s`-`t` shortest-path
data structure on directed grid graphs `G_DTW^E` (`main.tex:457-460`). -/
structure DynamicGridSPSolver where
  /-- Update time bound `U(N)` on an `N`-vertex directed grid graph (`N = n * m`). -/
  updateTime : ℕ → ℝ
  /-- Query time bound `Q(N)` on an `N`-vertex directed grid graph (`N = n * m`). -/
  queryTime : ℕ → ℝ
  /-- Multiplicative query approximation error `ε_ds ≥ 0` (`0` for exact solvers). -/
  approxErr : ℝ
  /-- Non-negativity of query approximation error. -/
  approxErr_nonneg : 0 ≤ approxErr
  /-- Unit lower bound on update time. -/
  updateTime_ge_one : ∀ N, 1 ≤ updateTime N
  /-- Unit lower bound on query time. -/
  queryTime_ge_one : ∀ N, 1 ≤ queryTime N
  /-- Execution of an offline operation sequence on `G_DTW^E`, returning approximate answers and
  total time cost in `TimeM ℝ`. -/
  run : ∀ {n m : ℕ}, 0 < n → 0 < m → (GridEdge n m → ℝ) → List (GridSPOp n m) →
    TimeM ℝ (List ℝ)
  /-- Soundness: on non-negative weights, every query output is a `(1 + approxErr)`-approximation
  to the exact `s`-`t` shortest-path distance in `G_DTW^E`. -/
  run_spec : ∀ {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (init : GridEdge n m → ℝ) (ops : List (GridSPOp n m)),
    AllNonnegWeights init ops →
    let res := (run hn hm init ops).ret
    let exact := evalGridSPOps init ops
    ∃ hlen : res.length = exact.length,
      ∀ (i : ℕ) (hi : i < exact.length),
        exact[i] ≤ res[i]'(hlen.symm ▸ hi) ∧
        res[i]'(hlen.symm ▸ hi) ≤ (1 + approxErr) * exact[i]
  /-- Running-time bound: at most `U(nm) * #updates + Q(nm) * #queries`. -/
  run_time : ∀ {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (init : GridEdge n m → ℝ) (ops : List (GridSPOp n m)),
    AllNonnegWeights init ops →
    (run hn hm init ops).time ≤
      (numUpdates ops : ℝ) * updateTime (n * m) + (numQueries ops : ℝ) * queryTime (n * m)

/-! ### Unconditional exact edge-weighted DP solver (`dpGridSPSolver`) -/

private noncomputable def dpRunOps {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (ew : GridEdge n m → ℝ) : List (GridSPOp n m) → TimeM ℝ (List ℝ)
  | [] => ⟨[], 0⟩
  | .updateEdge e w :: rest =>
    let r := dpRunOps hn hm (Function.update ew e w) rest
    ⟨r.ret, 1 + r.time⟩
  | .query :: rest =>
    let r := dpRunOps hn hm ew rest
    ⟨gridEdgeDP hn hm ew :: r.ret, (3 * ((n * m : ℕ) : ℝ) + 1) + r.time⟩

private theorem dpRunOps_ret {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (ew : GridEdge n m → ℝ) (ops : List (GridSPOp n m)) :
    (dpRunOps hn hm ew ops).ret = evalGridSPOps ew ops := by
  induction ops generalizing ew with
  | nil => rfl
  | cons op rest ih =>
    cases op with
    | updateEdge e w => exact ih (Function.update ew e w)
    | query =>
      simp only [dpRunOps, evalGridSPOps, ih, gridEdgeDP_eq_gridEdgeDist hn hm ew]

private theorem dpRunOps_time {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (ew : GridEdge n m → ℝ) (ops : List (GridSPOp n m)) :
    (dpRunOps hn hm ew ops).time =
      (numUpdates ops : ℝ) * 1 + (numQueries ops : ℝ) * (3 * ((n * m : ℕ) : ℝ) + 1) := by
  induction ops generalizing ew with
  | nil => simp [dpRunOps, numUpdates, numQueries]
  | cons op rest ih =>
    cases op with
    | updateEdge e w =>
      simp only [dpRunOps, numUpdates, numQueries, Nat.cast_add, Nat.cast_one,
        ih (Function.update ew e w)]
      ring
    | query =>
      simp only [dpRunOps, numUpdates, numQueries, Nat.cast_add, Nat.cast_one, ih ew]
      ring

/-- Unconditional exact (`approxErr = 0`) dynamic grid shortest-path solver backed by `gridEdgeDP`,
with `U(N) = 1` and `Q(N) = 3N + 1`. -/
noncomputable def dpGridSPSolver : DynamicGridSPSolver where
  updateTime := fun _ => 1
  queryTime := fun N => 3 * (N : ℝ) + 1
  approxErr := 0
  approxErr_nonneg := le_rfl
  updateTime_ge_one := fun _ => le_rfl
  queryTime_ge_one := fun N => by linarith [Nat.cast_nonneg (α := ℝ) N]
  run := fun hn hm init ops => dpRunOps hn hm init ops
  run_spec := fun hn hm init ops _ => by
    have hret := dpRunOps_ret hn hm init ops
    refine ⟨by rw [hret], fun i hi => ?_⟩
    simp only [hret, add_zero, one_mul, le_rfl, and_self]
  run_time := fun hn hm init ops _ => (dpRunOps_time hn hm init ops).le

/-- Exactness (`approxErr = 0`) of `dpGridSPSolver`. -/
theorem dpGridSPSolver_approxErr : dpGridSPSolver.approxErr = 0 := by
  unfold dpGridSPSolver; rfl

/-- Update-time projection (`U(N) = 1`) of `dpGridSPSolver`. -/
theorem dpGridSPSolver_updateTime (N : ℕ) : dpGridSPSolver.updateTime N = 1 := by
  unfold dpGridSPSolver; rfl

/-- Query-time projection (`Q(N) = 3N + 1`) of `dpGridSPSolver`. -/
theorem dpGridSPSolver_queryTime (N : ℕ) :
    dpGridSPSolver.queryTime N = 3 * (N : ℝ) + 1 := by
  unfold dpGridSPSolver; rfl

/-! ### Merging z-sorted node updates and candidate queries -/

/-- Translate a single node-weight update `(z, v, w)` into `≤ 3` edge-weight updates on all
incoming edges of `v` in `G_DTW^E`. -/
def emitNodeUpdate {n m : ℕ} (u : ScheduledUpdate n m) : List (GridSPOp n m) :=
  (incomingEdges u.node).map fun e => GridSPOp.updateEdge e u.weight

/-- Apply a list of scheduled node-weight updates sequentially to a node-weight table `w`. -/
def applyNodeUpdates {n m : ℕ} (w : Fin n × Fin m → ℝ) :
    List (ScheduledUpdate n m) → (Fin n × Fin m → ℝ)
  | [] => w
  | u :: rest => applyNodeUpdates (Function.update w u.node u.weight) rest

/-- Linear-time merge of a z-sorted list of node-weight updates `us` and a sorted list of query
z-indices `qs` into an offline operation sequence on `G_DTW^E`. -/
def mergeUpdatesAndQueries {n m : ℕ} :
    List (ScheduledUpdate n m) → List ℕ → List (GridSPOp n m)
  | [], qs => qs.map fun _ => GridSPOp.query
  | us, [] => us.flatMap emitNodeUpdate
  | u :: us, q :: qs =>
    if u.zIdx ≤ q then
      emitNodeUpdate u ++ mergeUpdatesAndQueries us (q :: qs)
    else
      GridSPOp.query :: mergeUpdatesAndQueries (u :: us) qs
termination_by us qs => us.length + qs.length

private theorem numUpdates_map_updateEdge {n m : ℕ} (es : List (GridEdge n m)) (w : ℝ) :
    numUpdates (es.map fun e => GridSPOp.updateEdge e w) = es.length := by
  induction es with
  | nil => rfl
  | cons e rest ih => simp [numUpdates, ih]; omega

private theorem numQueries_map_updateEdge {n m : ℕ} (es : List (GridEdge n m)) (w : ℝ) :
    numQueries (es.map fun e => GridSPOp.updateEdge e w) = 0 := by
  induction es with
  | nil => rfl
  | cons e rest ih => simp [numQueries, ih]

private theorem numUpdates_emitNodeUpdate_le {n m : ℕ} (u : ScheduledUpdate n m) :
    numUpdates (emitNodeUpdate u) ≤ 3 := by
  unfold emitNodeUpdate
  rw [numUpdates_map_updateEdge]
  exact incomingEdges_length_le_three u.node

private theorem numQueries_emitNodeUpdate {n m : ℕ} (u : ScheduledUpdate n m) :
    numQueries (emitNodeUpdate u) = 0 := by
  unfold emitNodeUpdate
  exact numQueries_map_updateEdge _ _

private theorem numUpdates_flatMap_emitNodeUpdate_le {n m : ℕ}
    (us : List (ScheduledUpdate n m)) :
    numUpdates (us.flatMap emitNodeUpdate) ≤ 3 * us.length := by
  induction us with
  | nil => simp [numUpdates]
  | cons u rest ih =>
    simp only [List.flatMap_cons, numUpdates_append, List.length_cons]
    have hu := numUpdates_emitNodeUpdate_le u
    omega

private theorem numQueries_flatMap_emitNodeUpdate {n m : ℕ}
    (us : List (ScheduledUpdate n m)) :
    numQueries (us.flatMap emitNodeUpdate) = 0 := by
  induction us with
  | nil => rfl
  | cons u rest ih =>
    simp only [List.flatMap_cons, numQueries_append, numQueries_emitNodeUpdate, zero_add, ih]

/-- Each scheduled node update produces at most `3` edge updates in `mergeUpdatesAndQueries`. -/
theorem numUpdates_mergeUpdatesAndQueries_le {n m : ℕ}
    (us : List (ScheduledUpdate n m)) (qs : List ℕ) :
    numUpdates (mergeUpdatesAndQueries us qs) ≤ 3 * us.length := by
  fun_induction mergeUpdatesAndQueries us qs with
  | case1 qs =>
    simp only [List.length_nil, mul_zero]
    have h0 : ∀ l : List ℕ, numUpdates (l.map fun _ => (GridSPOp.query : GridSPOp n m)) = 0 := by
      intro l
      induction l with
      | nil => rfl
      | cons _ t ih => simp only [List.map_cons, numUpdates, ih]
    rw [h0]
  | case2 us =>
    exact numUpdates_flatMap_emitNodeUpdate_le us
  | case3 u us q qs hle ih =>
    rw [numUpdates_append]
    have hu := numUpdates_emitNodeUpdate_le u
    simp only [List.length_cons]
    omega
  | case4 u us q qs hgt ih =>
    simp only [numUpdates]
    exact ih

/-- `mergeUpdatesAndQueries us qs` contains exactly `qs.length` queries. -/
theorem numQueries_mergeUpdatesAndQueries {n m : ℕ}
    (us : List (ScheduledUpdate n m)) (qs : List ℕ) :
    numQueries (mergeUpdatesAndQueries us qs) = qs.length := by
  fun_induction mergeUpdatesAndQueries us qs with
  | case1 qs =>
    induction qs with
    | nil => rfl
    | cons _ t ih => simp only [List.map_cons, numQueries, ih, List.length_cons]; omega
  | case2 us =>
    exact numQueries_flatMap_emitNodeUpdate us
  | case3 u us q qs hle ih =>
    rw [numQueries_append, numQueries_emitNodeUpdate, zero_add, ih]
  | case4 u us q qs hgt ih =>
    simp only [numQueries, ih, List.length_cons]; omega

/-- Non-negativity of all initial and updated edge weights in `mergeUpdatesAndQueries`. -/
theorem allNonnegWeights_mergeUpdatesAndQueries {n m : ℕ}
    (w₀ : Fin n × Fin m → ℝ) (hw₀ : ∀ v, 0 ≤ w₀ v)
    (us : List (ScheduledUpdate n m)) (hus : ∀ u ∈ us, 0 ≤ u.weight) (qs : List ℕ) :
    AllNonnegWeights (nodeToEdgeWeights w₀) (mergeUpdatesAndQueries us qs) := by
  refine ⟨fun e => ?_, ?_⟩
  · cases hdst : e.dst with
    | none => rw [nodeToEdgeWeights_none _ hdst]
    | some v => rw [nodeToEdgeWeights_some _ hdst]; exact hw₀ v
  · have hmem : ∀ (l₁ : List (ScheduledUpdate n m)) (l₂ : List ℕ)
        (e : GridEdge n m) (w : ℝ),
        GridSPOp.updateEdge e w ∈ mergeUpdatesAndQueries l₁ l₂ →
        ∃ u ∈ l₁, u.weight = w := by
      intro l₁ l₂
      fun_induction mergeUpdatesAndQueries l₁ l₂ with
      | case1 qs' =>
        intro e w h
        rcases List.mem_map.mp h with ⟨_, _, hcon⟩
        cases hcon
      | case2 us' =>
        intro e w h
        rcases List.mem_flatMap.mp h with ⟨u, hu, he⟩
        unfold emitNodeUpdate at he
        rcases List.mem_map.mp he with ⟨_, _, hEq⟩
        cases hEq
        exact ⟨u, hu, rfl⟩
      | case3 u us' q qs' hle ih =>
        intro e w h
        rcases List.mem_append.mp h with he | hrest
        · unfold emitNodeUpdate at he
          rcases List.mem_map.mp he with ⟨_, _, hEq⟩
          cases hEq
          exact ⟨u, List.mem_cons_self .., rfl⟩
        · obtain ⟨u', hu', hw'⟩ := ih e w hrest
          exact ⟨u', List.mem_cons_of_mem _ hu', hw'⟩
      | case4 u us' q qs' hgt ih =>
        intro e w h
        rcases List.mem_cons.mp h with hcon | hrest
        · cases hcon
        · exact ih e w hrest
    intro e w hew
    obtain ⟨u, hu, rfl⟩ := hmem us qs e w hew
    exact hus u hu

private theorem evalGridSPOps_map_updateEdge {n m : ℕ} (ew : GridEdge n m → ℝ)
    (es : List (GridEdge n m)) (val : ℝ) (rest : List (GridSPOp n m)) :
    evalGridSPOps ew (es.map (fun e => GridSPOp.updateEdge e val) ++ rest) =
      evalGridSPOps (fun e => if e ∈ es then val else ew e) rest := by
  induction es generalizing ew with
  | nil => simp
  | cons e₀ es' ih =>
    simp only [List.map_cons, List.cons_append, evalGridSPOps]
    rw [ih (Function.update ew e₀ val)]
    congr 1
    funext e
    by_cases hmem : e ∈ es'
    · simp [hmem]
    · by_cases heq : e = e₀
      · subst heq; simp [hmem]
      · simp [hmem, heq]

private theorem evalGridSPOps_emitNodeUpdate {n m : ℕ} (w : Fin n × Fin m → ℝ)
    (u : ScheduledUpdate n m) (rest : List (GridSPOp n m)) :
    evalGridSPOps (nodeToEdgeWeights w) (emitNodeUpdate u ++ rest) =
      evalGridSPOps (nodeToEdgeWeights (Function.update w u.node u.weight)) rest := by
  unfold emitNodeUpdate
  rw [evalGridSPOps_map_updateEdge]
  congr 1
  funext e
  have hiff : e ∈ incomingEdges u.node ↔ e.dst = some u.node :=
    ⟨incomingEdges_dst u.node, mem_incomingEdges_of_dst u.node e⟩
  cases hdst : e.dst with
  | none =>
    have hnot : e ∉ incomingEdges u.node := by rw [hiff, hdst]; simp
    simp [hnot, nodeToEdgeWeights_none _ hdst]
  | some v =>
    rw [nodeToEdgeWeights_some _ hdst, nodeToEdgeWeights_some _ hdst]
    by_cases hv : v = u.node
    · subst hv
      have hin : e ∈ incomingEdges u.node := hiff.mpr hdst
      simp [hin]
    · have hnot : e ∉ incomingEdges u.node := by rw [hiff, hdst]; simpa using hv
      simp [hnot, hv]

/-- Exact semantics of `mergeUpdatesAndQueries`: when `us` and `qs` are sorted in non-decreasing
z-order, the `i`-th query evaluates `gridGraphDist` on the node weights obtained by applying all
updates in `us` with `u.zIdx ≤ qs[i]`. -/
theorem evalGridSPOps_mergeUpdatesAndQueries {n m : ℕ}
    (w : Fin n × Fin m → ℝ)
    (us : List (ScheduledUpdate n m)) (qs : List ℕ)
    (hus : us.Pairwise (fun u₁ u₂ => u₁.zIdx ≤ u₂.zIdx))
    (hqs : qs.Pairwise (· ≤ ·)) :
    evalGridSPOps (nodeToEdgeWeights w) (mergeUpdatesAndQueries us qs) =
      qs.map fun q => gridGraphDist (applyNodeUpdates w (us.filter fun u => u.zIdx ≤ q)) := by
  fun_induction mergeUpdatesAndQueries us qs generalizing w with
  | case1 qs' =>
    clear hus hqs
    induction qs' with
    | nil => rfl
    | cons q rest ih =>
      simp only [List.map_cons, evalGridSPOps, gridEdgeDist_eq_gridGraphDist, List.filter_nil,
        applyNodeUpdates, ih]
  | case2 us' =>
    have hlen : (evalGridSPOps (nodeToEdgeWeights w) (us'.flatMap emitNodeUpdate)).length = 0 := by
      rw [length_evalGridSPOps, numQueries_flatMap_emitNodeUpdate]
    simp [List.eq_nil_of_length_eq_zero hlen]
  | case3 u us' q qs' hle ih =>
    rw [evalGridSPOps_emitNodeUpdate]
    rw [ih (Function.update w u.node u.weight) (List.pairwise_cons.mp hus).2 hqs]
    refine List.map_congr_left fun q' hq' => ?_
    have hle' : u.zIdx ≤ q' := by
      rcases List.mem_cons.mp hq' with rfl | hmem
      · exact hle
      · exact le_trans hle ((List.pairwise_cons.mp hqs).1 q' hmem)
    simp only [List.filter_cons, decide_eq_true hle', ↓reduceIte, applyNodeUpdates]
  | case4 u us' q qs' hgt ih =>
    simp only [evalGridSPOps, gridEdgeDist_eq_gridGraphDist, List.map_cons]
    have hfilt_nil : ((u :: us').filter fun u' => decide (u'.zIdx ≤ q)) = [] := by
      refine List.filter_eq_nil_iff.mpr fun u' hu' => ?_
      simp only [decide_eq_true_eq]
      rcases List.mem_cons.mp hu' with rfl | hmem
      · exact hgt
      · have hle_u := (List.pairwise_cons.mp hus).1 u' hmem
        omega
    rw [hfilt_nil, applyNodeUpdates]
    congr 1
    exact ih w hus (List.pairwise_cons.mp hqs).2

private theorem applyNodeUpdates_eq_last {n m : ℕ} (w : Fin n × Fin m → ℝ)
    (us : List (ScheduledUpdate n m)) (v : Fin n × Fin m) :
    applyNodeUpdates w us v =
      ((us.filter fun u => u.node = v).getLast?).elim (w v) ScheduledUpdate.weight := by
  induction us generalizing w with
  | nil => simp [applyNodeUpdates]
  | cons u rest ih =>
    simp only [applyNodeUpdates, ih]
    by_cases hv : u.node = v
    · subst hv
      simp only [Function.update_self, List.filter_cons, decide_true]
      cases h : rest.filter fun x => decide (x.node = u.node) with
      | nil => simp
      | cons a as =>
        simp [List.getLast?_cons_cons, List.getLast?_eq_some_getLast (List.cons_ne_nil a as)]
    · have hne : v ≠ u.node := fun h => hv h.symm
      simp [Function.update_of_ne hne, hv]

private theorem applyNodeUpdates_filter_eq_maintainedWeight {n m : ℕ}
    (w₀ : Fin n × Fin m → ℝ) (us : List (ScheduledUpdate n m)) (z : ℕ) (v : Fin n × Fin m)
    (hex : ∃ u ∈ us, u.node = v ∧ u.zIdx ≤ z) :
    applyNodeUpdates w₀ (us.filter fun u => u.zIdx ≤ z) v = maintainedWeight us z v := by
  rw [applyNodeUpdates_eq_last, maintainedWeight_eq_getLast]
  have hfilt : (us.filter fun u => decide (u.zIdx ≤ z)).filter (fun u => decide (u.node = v)) =
      us.filter fun u => decide (u.node = v ∧ u.zIdx ≤ z) := by
    rw [List.filter_filter]
    refine List.filter_congr fun u _ => ?_
    simp
  rw [hfilt]
  obtain ⟨u, hu, hnode, hz⟩ := hex
  have hne : (us.filter fun u => decide (u.node = v ∧ u.zIdx ≤ z)) ≠ [] := by
    intro hemp
    have : u ∈ us.filter fun u => decide (u.node = v ∧ u.zIdx ≤ z) :=
      List.mem_filter.mpr ⟨hu, decide_eq_true ⟨hnode, hz⟩⟩
    rw [hemp] at this; simp at this
  rw [List.getLast?_eq_some_getLast hne]
  rfl

private theorem applyNodeUpdates_filter_eq_init_of_none {n m : ℕ}
    (w₀ : Fin n × Fin m → ℝ) (us : List (ScheduledUpdate n m)) (z : ℕ) (v : Fin n × Fin m)
    (hnone : ∀ u ∈ us, u.node ≠ v) :
    applyNodeUpdates w₀ (us.filter fun u => u.zIdx ≤ z) v = w₀ v := by
  rw [applyNodeUpdates_eq_last]
  have hemp : ((us.filter fun u => decide (u.zIdx ≤ z)).filter fun u => decide (u.node = v)) =
      [] := by
    refine List.filter_eq_nil_iff.mpr fun u hu => ?_
    have hu' := (List.mem_filter.mp hu).1
    simp [hnone u hu']
  rw [hemp]; rfl

/-! ### Dynamic space-filling approximate decider (`main.tex:535-541`) -/

private theorem round_intCast_eq (z : ℤ) : round (z : ℝ) = z := by
  have h := abs_sub_round (z : ℝ)
  have hlt : |(z : ℝ) - (round (z : ℝ) : ℝ)| < 1 := by linarith
  have hint : |z - round (z : ℝ)| < 1 := by exact_mod_cast hlt
  have hbounds := abs_lt.mp hint
  omega

/-- Constant factor `C_dec(d)` in the running-time bound of `dynamicApproxDecider`. -/
@[expose] noncomputable def deciderTimeConst (d : ℕ) : ℝ :=
  let cQ : ℝ := 2 * 9 ^ d * (4 * (d : ℝ) + 1) ^ d * 16 ^ d
  let cDFS : ℝ := (2 + (32 * (276 * (d : ℝ) ^ 2 + 1) + 5) * shellCountConst d) * 16 ^ d
  let cK : ℝ := 2 * (69 * (d : ℝ) + 1) + 1
  let cLogQ : ℝ := cQ + 1 + (d : ℝ)
  1 + cQ * (cK + cLogQ + 1) + 6 * cDFS + 2 * cQ

/-- Non-negativity of `deciderTimeConst d`. -/
theorem deciderTimeConst_nonneg (d : ℕ) : 0 ≤ deciderTimeConst d := by
  unfold deciderTimeConst
  have hsc : 0 ≤ shellCountConst d := shellCountConst_nonneg d
  positivity

/-- The dynamic `(1 + ε)`-approximate decider for DTW under translation in `(ℝ^d, L_p)`
(`main.tex:535-541`). Rounds the input curves to spacing `R = δ' ε₁ / (2 d n)` (with
`ε₁ = ε / 16` and `δ' = (1 + 2 ε₁) δ`), computes the globally z-sorted node-weight update stream
via `parallelDFSActive`, merges it with the z-sorted candidate translation set `Q`, and evaluates
all queries via the dynamic shortest-path solver `ds` on `G_DTW^E`. -/
noncomputable def dynamicApproxDecider {d n m : ℕ} {p : ℝ≥0∞}
    (hn : 0 < n) (hm : 0 < m) (ds : DynamicGridSPSolver) (δ ε : ℝ)
    (π : Curve (LpPoint d p) n) (σ : Curve (LpPoint d p) m) : TimeM ℝ Bool := by
  classical
  let ε₁ : ℝ := ε / 16
  let δ' : ℝ := (1 + 2 * ε₁) * δ
  let R : ℝ := δ' * ε₁ / (2 * (d : ℝ) * (n : ℝ))
  let π' := roundCurve R π
  let σ' := roundCurve R σ
  let τ₀ := tauStart hn hm π' σ'
  let τ₀Int : Fin d → ℤ := fun k => round (π ⟨0, hn⟩ k / R) - round (σ ⟨0, hm⟩ k / R)
  let sHalf : ℕ := Nat.ceil (δ' / R) + 1
  let K : ℕ := Nat.log 2 (2 * sHalf + 1) + 1
  let originInt : Fin d → ℤ := fun k => τ₀Int k - (sHalf : ℤ)
  let origin : LpPoint d p := WithLp.toLp p fun k => (originInt k : ℝ) * R
  let diffInt : Fin n × Fin m → Fin d → ℤ := fun ij k =>
    (round (π ij.1 k / R) - round (σ ij.2 k / R)) - originInt k
  let allPairs : List (Fin n × Fin m) :=
    (List.finRange n).flatMap fun i => (List.finRange m).map fun j => (i, j)
  let active : List (Fin n × Fin m) :=
    allPairs.filter fun ij =>
      decide (∀ k : Fin d, -(2 ^ K : ℤ) ≤ diffInt ij k ∧ diffInt ij k ≤ 2 * (2 ^ K : ℤ))
  let root : DyadicCell d := ⟨K, fun _ => 0⟩
  let Q := candidateTranslations R δ' hn π' σ' τ₀
  let qZIdx : LpPoint d p → ℕ := fun q =>
    root.points.idxOf (fun k => (round (q k / R) - originInt k).toNat)
  let qs : List ℕ := (Q.image qZIdx).sort (· ≤ ·)
  let dfsRes := parallelDFSActive p R ε₁ diffInt K active
  let w₀ : Fin n × Fin m → ℝ := fun _ => 2 * δ'
  let ops := mergeUpdatesAndQueries dfsRes.ret qs
  let dsRes := ds.run hn hm (nodeToEdgeWeights w₀) ops
  let thresh : ℝ := (1 + ε₁) ^ 3 * δ'
  let verdict : Bool := decide (∃ ans ∈ dsRes.ret, ans ≤ thresh)
  let totalTime : ℝ :=
    (n * m : ℝ) +
    (Q.card : ℝ) * ((K : ℝ) + Real.log ((Q.card : ℝ) + 1) + 1) +
    (dfsRes.time : ℝ) +
    (dfsRes.ret.length : ℝ) +
    (qs.length : ℝ) +
    dsRes.time
  exact ⟨verdict, totalTime⟩

/-- Soundness of `dynamicApproxDecider` (`main.tex:535-541`): for `d ≥ 1`, `0 < m ≤ n`, `δ > 0`,
`0 < ε ≤ 1`, and any dynamic grid shortest-path solver `ds` with `ds.approxErr ≤ ε / 16`:
* if `dynamicApproxDecider` returns `true`, then `d_DTW^T(π, σ) ≤ (1 + ε) δ`;
* if `dynamicApproxDecider` returns `false`, then `δ < d_DTW^T(π, σ)`. -/
theorem dynamicApproxDecider_spec {d n m : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hd : 0 < d) (hn : 0 < n) (hm : 0 < m) (hmn : m ≤ n)
    (ds : DynamicGridSPSolver) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hds : ds.approxErr ≤ ε / 16)
    (π : Curve (LpPoint d p) n) (σ : Curve (LpPoint d p) m) :
    ((dynamicApproxDecider hn hm ds δ ε π σ).ret = true → dtwt π σ ≤ (1 + ε) * δ) ∧
    ((dynamicApproxDecider hn hm ds δ ε π σ).ret = false → δ < dtwt π σ) := by
  classical
  unfold dynamicApproxDecider
  dsimp only
  set ε₁ : ℝ := ε / 16
  set δ' : ℝ := (1 + 2 * ε₁) * δ
  set R : ℝ := δ' * ε₁ / (2 * (d : ℝ) * (n : ℝ))
  set π' := roundCurve R π
  set σ' := roundCurve R σ
  set τ₀ := tauStart hn hm π' σ'
  set τ₀Int : Fin d → ℤ := fun k => round (π ⟨0, hn⟩ k / R) - round (σ ⟨0, hm⟩ k / R)
  set sHalf : ℕ := Nat.ceil (δ' / R) + 1
  set K : ℕ := Nat.log 2 (2 * sHalf + 1) + 1
  set originInt : Fin d → ℤ := fun k => τ₀Int k - (sHalf : ℤ)
  set origin : LpPoint d p := WithLp.toLp p fun k => (originInt k : ℝ) * R
  set diffInt : Fin n × Fin m → Fin d → ℤ := fun ij k =>
    (round (π ij.1 k / R) - round (σ ij.2 k / R)) - originInt k
  set allPairs : List (Fin n × Fin m) :=
    (List.finRange n).flatMap fun i => (List.finRange m).map fun j => (i, j)
  set active : List (Fin n × Fin m) :=
    allPairs.filter fun ij =>
      decide (∀ k : Fin d, -(2 ^ K : ℤ) ≤ diffInt ij k ∧ diffInt ij k ≤ 2 * (2 ^ K : ℤ))
  set root : DyadicCell d := ⟨K, fun _ => 0⟩
  set Q := candidateTranslations R δ' hn π' σ' τ₀
  set qZIdx : LpPoint d p → ℕ := fun q =>
    root.points.idxOf (fun k => (round (q k / R) - originInt k).toNat)
  set qs : List ℕ := (Q.image qZIdx).sort (· ≤ ·)
  set dfsRes := parallelDFSActive p R ε₁ diffInt K active
  set w₀ : Fin n × Fin m → ℝ := fun _ => 2 * δ'
  set ops := mergeUpdatesAndQueries dfsRes.ret qs
  set dsRes := ds.run hn hm (nodeToEdgeWeights w₀) ops
  set thresh : ℝ := (1 + ε₁) ^ 3 * δ'
  -- Basic positivity and parameter bounds.
  have hε₁ : 0 < ε₁ := by dsimp [ε₁]; linarith
  have hε₁_le : ε₁ ≤ 1 / 16 := by dsimp [ε₁]; linarith
  have hδ' : 0 < δ' := by dsimp [δ']; positivity
  have hR : 0 < R := by dsimp [R]; positivity
  have hsHalf_gt : δ' / R < (sHalf : ℝ) := by
    have h1 : δ' / R ≤ (Nat.ceil (δ' / R) : ℝ) := Nat.le_ceil _
    dsimp [sHalf]; push_cast; linarith
  have hpowK_gt : 2 * sHalf < 2 ^ K := by
    have hlt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (2 * sHalf + 1)
    dsimp [K]; omega
  -- Coordinate identities for `τ₀` and `diffInt`.
  have hτ₀_eq : ∀ k : Fin d, τ₀ k = (τ₀Int k : ℝ) * R := fun k => by
    dsimp [τ₀, π', σ', τ₀Int]
    rw [tauStart_eq, PiLp.sub_apply, roundCurve_apply, roundCurve_apply, roundToGrid_apply,
      roundToGrid_apply]
    push_cast; ring
  have hdiff_eq : ∀ ij : Fin n × Fin m,
      gridPointInt R origin (diffInt ij) = π' ij.1 - σ' ij.2 := fun ij => by
    ext k
    rw [gridPointInt_apply, PiLp.sub_apply]
    dsimp [origin, diffInt, π', σ']
    rw [roundCurve_apply, roundCurve_apply, roundToGrid_apply, roundToGrid_apply]
    push_cast; ring
  -- Rounding error bound: `(n + m - 1) * d * R ≤ 2 * ε₁ * δ`.
  have hround_err : ((n + m - 1 : ℕ) : ℝ) * ((d : ℝ) * R) ≤ 2 * ε₁ * δ := by
    have hnm : ((n + m - 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast (show n + m - 1 ≤ 2 * n by
      omega)
    have h2ndR : 2 * (n : ℝ) * ((d : ℝ) * R) = ε₁ * δ' := by
      dsimp [R]
      have hd' : (d : ℝ) ≠ 0 := by positivity
      have hn' : (n : ℝ) ≠ 0 := by positivity
      field_simp [hd', hn']
    have hstep : ((n + m - 1 : ℕ) : ℝ) * ((d : ℝ) * R) ≤ ε₁ * δ' := by
      calc ((n + m - 1 : ℕ) : ℝ) * ((d : ℝ) * R)
          ≤ 2 * (n : ℝ) * ((d : ℝ) * R) := mul_le_mul_of_nonneg_right hnm (by positivity)
        _ = ε₁ * δ' := h2ndR
    have hle : ε₁ * δ' ≤ 2 * ε₁ * δ := by
      have h1 : 1 + 2 * ε₁ ≤ 2 := by linarith
      have h2 : ε₁ * δ' = (1 + 2 * ε₁) * (ε₁ * δ) := by dsimp [δ']; ring
      rw [h2, mul_assoc]
      exact mul_le_mul_of_nonneg_right h1 (by positivity)
    exact hstep.trans hle
  -- Every `q ∈ Q` has a unique z-index `< (2^d)^K` recovering `q`.
  have hq_embed : ∀ q ∈ Q,
      qZIdx q < (2 ^ d) ^ K ∧
      ∀ hlt : qZIdx q < root.points.length,
        gridPoint R origin (root.points[qZIdx q]'hlt) = q := by
    intro q hq
    obtain ⟨hbox, hgrid⟩ := mem_candidateTranslations_props hR hδ' hn π' σ' τ₀ hq
    let x : Fin d → ℕ := fun k => (round (q k / R) - originInt k).toNat
    have hx_props : ∀ k : Fin d, x k < 2 ^ K ∧ (x k : ℤ) = round (q k / R) - originInt k := by
      intro k
      obtain ⟨z, hz⟩ := hgrid k
      have hdiv : q k / R = (z : ℝ) := by rw [hz, mul_div_cancel_right₀ _ hR.ne']
      have hrnd : round (q k / R) = z := by rw [hdiv]; exact round_intCast_eq z
      have habs : |((z : ℝ) - (τ₀Int k : ℝ)) * R| ≤ δ' := by
        have := hbox k
        rw [hz, hτ₀_eq k] at this
        simpa [sub_mul] using this
      rw [abs_mul, abs_of_pos hR] at habs
      have hlt_real : |(z : ℝ) - (τ₀Int k : ℝ)| < (sHalf : ℝ) := by
        have : |(z : ℝ) - (τ₀Int k : ℝ)| ≤ δ' / R := (le_div_iff₀ hR).mpr habs
        exact this.trans_lt hsHalf_gt
      have hlt_int : |z - τ₀Int k| < (sHalf : ℤ) := by exact_mod_cast hlt_real
      have hlo : 0 ≤ z - originInt k := by
        dsimp [originInt]; linarith [(abs_lt.mp hlt_int).1]
      have hhi : z - originInt k < ((2 ^ K : ℕ) : ℤ) := by
        have hpow_z : (2 * sHalf : ℤ) < ((2 ^ K : ℕ) : ℤ) := by exact_mod_cast hpowK_gt
        dsimp [originInt]; linarith [(abs_lt.mp hlt_int).2]
      have hto : ((z - originInt k).toNat : ℤ) = z - originInt k := Int.toNat_of_nonneg hlo
      have hnat_lt : (z - originInt k).toNat < 2 ^ K := by
        have : (((z - originInt k).toNat : ℕ) : ℤ) < ((2 ^ K : ℕ) : ℤ) := by linarith
        exact_mod_cast this
      dsimp [x]
      rw [hrnd]
      exact ⟨hnat_lt, hto⟩
    have hx_in : x ∈ root.points := (DyadicCell.mem_points_iff root x).mpr fun k => by
      dsimp [root]; simp only [zero_mul, one_mul]; exact ⟨Nat.zero_le _, (hx_props k).1⟩
    have hidx_lt : root.points.idxOf x < root.points.length := List.idxOf_lt_length_iff.mpr hx_in
    refine ⟨by simpa [qZIdx, root, DyadicCell.length_points] using hidx_lt, fun hlt => ?_⟩
    have hget : root.points[qZIdx q]'hlt = x := List.getElem_idxOf hlt
    rw [hget]
    ext k
    obtain ⟨z, hz⟩ := hgrid k
    have hdiv : q k / R = (z : ℝ) := by rw [hz, mul_div_cancel_right₀ _ hR.ne']
    have hrnd : round (q k / R) = z := by rw [hdiv]; exact round_intCast_eq z
    have hxk : ((x k : ℕ) : ℝ) = ((z - originInt k : ℤ) : ℝ) := by
      have := (hx_props k).2; rw [hrnd] at this; exact_mod_cast this
    rw [gridPoint_apply]
    dsimp [origin]
    rw [hxk, hz]; push_cast; ring
  -- Non-negativity of `ops` and exact semantics of `dsRes`.
  have hall_nn : AllNonnegWeights (nodeToEdgeWeights w₀) ops :=
    allNonnegWeights_mergeUpdatesAndQueries w₀ (fun _ => by dsimp [w₀]; positivity)
      dfsRes.ret (parallelDFSActive_weight_nonneg p R hε₁.le diffInt K active) qs
  have hus_sorted := parallelDFSActive_sorted p R ε₁ diffInt K active
  have hqs_sorted : qs.Pairwise (· ≤ ·) := Finset.pairwise_sort (Q.image qZIdx) (· ≤ ·)
  have heval : evalGridSPOps (nodeToEdgeWeights w₀) ops =
      qs.map fun z => gridGraphDist (applyNodeUpdates w₀ (dfsRes.ret.filter fun u => u.zIdx ≤ z)) :=
    evalGridSPOps_mergeUpdatesAndQueries w₀ dfsRes.ret qs hus_sorted hqs_sorted
  obtain ⟨hds_len, hds_approx⟩ := ds.run_spec hn hm (nodeToEdgeWeights w₀) ops hall_nn
  change dsRes.ret.length = (evalGridSPOps (nodeToEdgeWeights w₀) ops).length at hds_len
  -- Per-query weight comparison at any `z < (2^d)^K`.
  have hw_props : ∀ (z : ℕ) (hz : z < (2 ^ d) ^ K),
      let wz := applyNodeUpdates w₀ (dfsRes.ret.filter fun u => u.zIdx ≤ z)
      let x := root.points[z]'(by simpa [root, DyadicCell.length_points] using hz)
      let q := gridPoint R origin x
      (∀ ij, 0 ≤ wz ij) ∧
      gridGraphDist wz ≤ (1 + ε₁) * dtw π' (translateCurve σ' q) ∧
      (gridGraphDist wz < 2 * δ' → dtw π' (translateCurve σ' q) ≤ (1 + ε₁) * gridGraphDist wz) := by
    intro z hz
    dsimp only
    set wz := applyNodeUpdates w₀ (dfsRes.ret.filter fun u => u.zIdx ≤ z)
    set x := root.points[z]'(by simpa [root, DyadicCell.length_points] using hz)
    set q := gridPoint R origin x
    have hx_lt : ∀ k : Fin d, x k < 2 ^ K := fun k => by
      have hc := (DyadicCell.mem_points_iff root x).mp (List.getElem_mem _) k
      simpa [root] using hc.2
    have hdist_eq : ∀ ij : Fin n × Fin m,
        ‖π' ij.1 - translateCurve σ' q ij.2‖ =
          ‖gridPoint R origin x - gridPointInt R origin (diffInt ij)‖ := fun ij => by
      rw [hdiff_eq ij, translateCurve_apply, norm_sub_rev]
      congr 1; abel
    have hw_active : ∀ ij, ij ∈ active →
        ‖π' ij.1 - translateCurve σ' q ij.2‖ / (1 + ε₁) ≤ wz ij ∧
        wz ij ≤ (1 + ε₁) * ‖π' ij.1 - translateCurve σ' q ij.2‖ := by
      intro ij hij
      obtain ⟨u, hu, hnode, hz0⟩ :=
        parallelDFSActive_exists_zIdx_eq_zero p R ε₁ diffInt K active hij
      have heq : wz ij = maintainedWeight dfsRes.ret z ij :=
        applyNodeUpdates_filter_eq_maintainedWeight w₀ dfsRes.ret z ij
          ⟨u, hu, hnode, hz0 ▸ Nat.zero_le z⟩
      rw [heq, hdist_eq ij]
      exact parallelDFSActive_maintains_approx hR hε₁ origin diffInt K active hij z hz
    have hw_inactive : ∀ ij, ij ∉ active →
        wz ij = 2 * δ' ∧ 2 * δ' < ‖π' ij.1 - translateCurve σ' q ij.2‖ := by
      intro ij hij
      have hnone : ∀ u ∈ dfsRes.ret, u.node ≠ ij := fun u hu heq =>
        hij (heq ▸ parallelDFSActive_node_mem p R ε₁ diffInt K active u hu)
      have hw_eq : wz ij = 2 * δ' :=
        applyNodeUpdates_filter_eq_init_of_none w₀ dfsRes.ret z ij hnone
      refine ⟨hw_eq, ?_⟩
      have hin_all : ij ∈ allPairs := by
        dsimp [allPairs]
        exact List.mem_flatMap.mpr ⟨ij.1, List.mem_finRange _,
          List.mem_map.mpr ⟨ij.2, List.mem_finRange _, rfl⟩⟩
      have hnot_cond : ¬ (∀ k : Fin d,
          -(2 ^ K : ℤ) ≤ diffInt ij k ∧ diffInt ij k ≤ 2 * (2 ^ K : ℤ)) := fun hcond =>
        hij (List.mem_filter.mpr ⟨hin_all, decide_eq_true hcond⟩)
      push Not at hnot_cond
      obtain ⟨k, hk⟩ := hnot_cond
      have hgap : (2 * sHalf : ℝ) < |(x k : ℝ) - (diffInt ij k : ℝ)| := by
        have hx_k : (x k : ℝ) < ((2 ^ K : ℕ) : ℝ) := by exact_mod_cast hx_lt k
        have hpow_r : (2 * (sHalf : ℝ)) < ((2 ^ K : ℕ) : ℝ) := by exact_mod_cast hpowK_gt
        by_cases hlt1 : diffInt ij k < -(2 ^ K : ℤ)
        · have h1 : (diffInt ij k : ℝ) < -((2 ^ K : ℕ) : ℝ) := by exact_mod_cast hlt1
          have h2 : ((2 ^ K : ℕ) : ℝ) < (x k : ℝ) - (diffInt ij k : ℝ) := by
            have : (0 : ℝ) ≤ (x k : ℝ) := Nat.cast_nonneg _
            linarith
          have h3 : 2 * (sHalf : ℝ) < (x k : ℝ) - (diffInt ij k : ℝ) := by linarith
          exact h3.trans_le (le_abs_self _)
        · have hgt2 : 2 * (2 ^ K : ℤ) < diffInt ij k := hk (not_lt.mp hlt1)
          have h1 : 2 * ((2 ^ K : ℕ) : ℝ) < (diffInt ij k : ℝ) := by exact_mod_cast hgt2
          have h2 : ((2 ^ K : ℕ) : ℝ) < (diffInt ij k : ℝ) - (x k : ℝ) := by linarith
          have h3 : 2 * (sHalf : ℝ) < (diffInt ij k : ℝ) - (x k : ℝ) := by linarith
          exact h3.trans_le (by rw [abs_sub_comm]; exact le_abs_self _)
      rw [hdist_eq ij, norm_gridPoint_sub_gridPointInt hR.le]
      have hcoord_le : |(x k : ℝ) - (diffInt ij k : ℝ)| ≤
          ‖(WithLp.toLp p fun j : Fin d => (x j : ℝ) - (diffInt ij j : ℝ) : LpPoint d p)‖ := by
        simpa using abs_apply_le_norm_lp
          (WithLp.toLp p fun j : Fin d => (x j : ℝ) - (diffInt ij j : ℝ) : LpPoint d p) k
      have h1 : 2 * δ' < R * (2 * (sHalf : ℝ)) := by
        have := (div_lt_iff₀ hR).mp hsHalf_gt; linarith
      calc 2 * δ' < R * (2 * (sHalf : ℝ)) := h1
        _ < R * |(x k : ℝ) - (diffInt ij k : ℝ)| := mul_lt_mul_of_pos_left hgap hR
        _ ≤ R * ‖(WithLp.toLp p fun j : Fin d => (x j : ℝ) - (diffInt ij j : ℝ) : LpPoint d p)‖ :=
            mul_le_mul_of_nonneg_left hcoord_le hR.le
    have hw_nn : ∀ ij, 0 ≤ wz ij := fun ij => by
      by_cases hij : ij ∈ active
      · exact le_trans (div_nonneg (norm_nonneg _) (by linarith)) (hw_active ij hij).1
      · rw [(hw_inactive ij hij).1]; positivity
    have hupper : gridGraphDist wz ≤ (1 + ε₁) * dtw π' (translateCurve σ' q) := by
      rw [← gridGraphDist_eq_dtw π' (translateCurve σ' q),
        ← gridGraphDist_smul hn hm _ (by linarith)]
      refine gridGraphDist_mono hn hm fun ij => ?_
      by_cases hij : ij ∈ active
      · exact (hw_active ij hij).2
      · obtain ⟨heq, hlt⟩ := hw_inactive ij hij
        rw [heq]
        nlinarith [norm_nonneg (π' ij.1 - translateCurve σ' q ij.2)]
    have hlower : gridGraphDist wz < 2 * δ' →
        dtw π' (translateCurve σ' q) ≤ (1 + ε₁) * gridGraphDist wz := by
      intro hlt_dist
      obtain ⟨T, hT⟩ := exists_optimal_gridPath hn hm wz
      have hall_act : ∀ ij ∈ T.cells, ij ∈ active := by
        intro ij hij
        by_contra hnot
        have hcell_le : wz ij ≤ nodePathCost wz T := by
          rw [nodePathCost_eq_sum]
          exact List.single_le_sum (fun x hx => by
            rcases List.mem_map.mp hx with ⟨v, _, rfl⟩; exact hw_nn v)
            _ (List.mem_map.mpr ⟨ij, hij, rfl⟩)
        rw [(hw_inactive ij hnot).1, hT] at hcell_le
        linarith
      have hcost_le : traversalCost π' (translateCurve σ' q) T ≤ (1 + ε₁) * nodePathCost wz T := by
        rw [traversalCost_eq_sum, nodePathCost_eq_sum]
        have hlist : ∀ l : List (Fin n × Fin m), (∀ ij ∈ l, ij ∈ active) →
            (l.map fun ij => ‖π' ij.1 - translateCurve σ' q ij.2‖).sum ≤
              (1 + ε₁) * (l.map wz).sum := by
          intro l hl
          induction l with
          | nil => simp
          | cons ij rest ih =>
            simp only [List.map_cons, List.sum_cons, mul_add]
            have h1 := (div_le_iff₀ (by linarith : 0 < 1 + ε₁)).mp
              (hw_active ij (hl ij (List.mem_cons_self ..))).1
            have h2 := ih fun v hv => hl v (List.mem_cons_of_mem _ hv)
            linarith
        exact hlist T.cells hall_act
      rw [hT] at hcost_le
      exact (dtw_le_traversalCost π' (translateCurve σ' q) T).trans hcost_le
    exact ⟨hw_nn, hupper, hlower⟩
  -- Main soundness dichotomy.
  constructor
  · intro ht
    obtain ⟨ans, hans_mem, hans_le⟩ := of_decide_eq_true ht
    rw [List.mem_iff_getElem] at hans_mem
    obtain ⟨i, hi_ds, rfl⟩ := hans_mem
    have hi_ex : i < (evalGridSPOps (nodeToEdgeWeights w₀) ops).length := by omega
    have hex_le : (evalGridSPOps (nodeToEdgeWeights w₀) ops)[i]'hi_ex ≤ thresh :=
      (hds_approx i hi_ex).1.trans hans_le
    have hi_qs : i < qs.length := by
      have : (evalGridSPOps (nodeToEdgeWeights w₀) ops).length = qs.length := by
        rw [heval, List.length_map]
      omega
    set z := qs[i]'hi_qs
    have hz_in_img : z ∈ Q.image qZIdx := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hi_qs)
    obtain ⟨q, hq_mem, hqz⟩ := Finset.mem_image.mp hz_in_img
    have hz_lt : z < (2 ^ d) ^ K := hqz ▸ (hq_embed q hq_mem).1
    have hq_rec : gridPoint R origin (root.points[z]'(by
        simpa [root, DyadicCell.length_points] using hz_lt)) = q := by
      have hrec := (hq_embed q hq_mem).2
        (by rw [hqz]; simpa [root, DyadicCell.length_points] using hz_lt)
      simpa only [hqz] using hrec
    have hex_eq : (evalGridSPOps (nodeToEdgeWeights w₀) ops)[i]'hi_ex =
        gridGraphDist (applyNodeUpdates w₀ (dfsRes.ret.filter fun u => u.zIdx ≤ z)) := by
      simp only [heval, List.getElem_map]; rfl
    rw [hex_eq] at hex_le
    have hthresh_lt : thresh < 2 * δ' := by
      dsimp [thresh]
      have hcube : (1 + ε₁) ^ 3 < 2 := by
        have h1 : 1 + ε₁ ≤ 17 / 16 := by linarith
        have h2 : (1 + ε₁) ^ 3 ≤ (17 / 16 : ℝ) ^ 3 := pow_le_pow_left₀ (by linarith) h1 3
        linarith [show ((17 / 16 : ℝ) ^ 3) < 2 by norm_num]
      exact mul_lt_mul_of_pos_right hcube hδ'
    have hdtw'_le : dtw π' (translateCurve σ' q) ≤ (1 + ε₁) ^ 4 * δ' := by
      have hlow := (hw_props z hz_lt).2.2 (hex_le.trans_lt hthresh_lt)
      rw [hq_rec] at hlow
      have hle2 : (1 + ε₁) * gridGraphDist (applyNodeUpdates w₀
          (dfsRes.ret.filter fun u => u.zIdx ≤ z)) ≤ (1 + ε₁) * thresh :=
        mul_le_mul_of_nonneg_left hex_le (by linarith)
      have heq4 : (1 + ε₁) * thresh = (1 + ε₁) ^ 4 * δ' := by dsimp [thresh]; ring
      linarith
    have hround_q := (abs_le.mp (abs_dtw_roundCurve_sub_le hn hm hR π σ q)).1
    have hpoly : (1 + ε₁) ^ 4 * (1 + 2 * ε₁) + 2 * ε₁ ≤ 1 + 16 * ε₁ := by
      have hsq : ε₁ ^ 2 ≤ ε₁ / 16 := by
        calc ε₁ ^ 2 = ε₁ * ε₁ := sq ε₁
          _ ≤ ε₁ * (1 / 16) := mul_le_mul_of_nonneg_left hε₁_le hε₁.le
          _ = ε₁ / 16 := by ring
      have hcube : ε₁ ^ 3 ≤ ε₁ / 16 := by
        calc ε₁ ^ 3 = ε₁ ^ 2 * ε₁ := by ring
          _ ≤ (ε₁ / 16) * 1 := mul_le_mul hsq (by linarith) hε₁.le (by positivity)
          _ = ε₁ / 16 := mul_one _
      have hquad : ε₁ ^ 4 ≤ ε₁ / 16 := by
        calc ε₁ ^ 4 = ε₁ ^ 3 * ε₁ := by ring
          _ ≤ (ε₁ / 16) * 1 := mul_le_mul hcube (by linarith) hε₁.le (by positivity)
          _ = ε₁ / 16 := mul_one _
      have h4 : (1 + ε₁) ^ 4 ≤ 1 + 5 * ε₁ := by
        have hexp : (1 + ε₁) ^ 4 = 1 + 4 * ε₁ + 6 * ε₁ ^ 2 + 4 * ε₁ ^ 3 + ε₁ ^ 4 := by ring
        linarith
      have hprod : (1 + ε₁) ^ 4 * (1 + 2 * ε₁) ≤ (1 + 5 * ε₁) * (1 + 2 * ε₁) :=
        mul_le_mul_of_nonneg_right h4 (by positivity)
      have hexp2 : (1 + 5 * ε₁) * (1 + 2 * ε₁) = 1 + 7 * ε₁ + 10 * ε₁ ^ 2 := by ring
      linarith
    have h16 : 16 * ε₁ = ε := by dsimp [ε₁]; ring
    calc dtwt π σ ≤ dtw π (translateCurve σ q) := dtwt_le_dtw hn hm π σ q
      _ ≤ dtw π' (translateCurve σ' q) + ((n + m - 1 : ℕ) : ℝ) * ((d : ℝ) * R) := by linarith
      _ ≤ (1 + ε₁) ^ 4 * δ' + 2 * ε₁ * δ := add_le_add hdtw'_le hround_err
      _ = ((1 + ε₁) ^ 4 * (1 + 2 * ε₁) + 2 * ε₁) * δ := by dsimp [δ']; ring
      _ ≤ (1 + 16 * ε₁) * δ := mul_le_mul_of_nonneg_right hpoly hδ.le
      _ = (1 + ε) * δ := by rw [h16]
  · intro hf
    have hnot := of_decide_eq_false hf
    push Not at hnot
    have hQ_gt : ∀ q ∈ Q, (1 + ε₁) * δ' < dtw π' (translateCurve σ' q) := by
      intro q hq
      have hqz_mem : qZIdx q ∈ qs :=
        (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_image_of_mem qZIdx hq)
      obtain ⟨i, hi_qs, hi_eq⟩ := List.mem_iff_getElem.mp hqz_mem
      have hi_ex : i < (evalGridSPOps (nodeToEdgeWeights w₀) ops).length := by
        rw [heval, List.length_map]; exact hi_qs
      have hi_ds : i < dsRes.ret.length := by omega
      have hgt_ans : thresh < dsRes.ret[i]'hi_ds := hnot _ (List.getElem_mem hi_ds)
      have hds_ub := (hds_approx i hi_ex).2
      have hz_lt : qZIdx q < (2 ^ d) ^ K := (hq_embed q hq).1
      have hq_rec : gridPoint R origin (root.points[qZIdx q]'(by
          simpa [root, DyadicCell.length_points] using hz_lt)) = q := (hq_embed q hq).2 _
      have hex_eq : (evalGridSPOps (nodeToEdgeWeights w₀) ops)[i]'hi_ex =
          gridGraphDist (applyNodeUpdates w₀ (dfsRes.ret.filter fun u => u.zIdx ≤ qZIdx q)) := by
        simp only [heval, List.getElem_map, hi_eq]
      rw [hex_eq] at hds_ub
      have hwp := hw_props (qZIdx q) hz_lt
      have hdist_nn : 0 ≤ gridGraphDist (applyNodeUpdates w₀
          (dfsRes.ret.filter fun u => u.zIdx ≤ qZIdx q)) := by
        obtain ⟨T, hT⟩ := exists_optimal_gridPath hn hm
          (applyNodeUpdates w₀ (dfsRes.ret.filter fun u => u.zIdx ≤ qZIdx q))
        rw [← hT, nodePathCost_eq_sum]
        exact List.sum_nonneg fun x hx => by
          rcases List.mem_map.mp hx with ⟨v, _, rfl⟩; exact hwp.1 v
      have hupper := hwp.2.1
      rw [hq_rec] at hupper
      have hds_le_e1 : ds.approxErr ≤ ε₁ := hds
      have hchain : thresh < (1 + ε₁) ^ 2 * dtw π' (translateCurve σ' q) := by
        calc thresh < dsRes.ret[i]'hi_ds := hgt_ans
          _ ≤ (1 + ds.approxErr) * gridGraphDist _ := hds_ub
          _ ≤ (1 + ε₁) * gridGraphDist _ := mul_le_mul_of_nonneg_right (by linarith) hdist_nn
          _ ≤ (1 + ε₁) * ((1 + ε₁) * dtw π' (translateCurve σ' q)) :=
              mul_le_mul_of_nonneg_left hupper (by linarith)
          _ = (1 + ε₁) ^ 2 * dtw π' (translateCurve σ' q) := by ring
      have hsq_pos : 0 < (1 + ε₁) ^ 2 := by positivity
      have : (1 + ε₁) ^ 2 * ((1 + ε₁) * δ') < (1 + ε₁) ^ 2 * dtw π' (translateCurve σ' q) := by
        calc (1 + ε₁) ^ 2 * ((1 + ε₁) * δ') = thresh := by dsimp [thresh]; ring
          _ < (1 + ε₁) ^ 2 * dtw π' (translateCurve σ' q) := hchain
      exact lt_of_mul_lt_mul_left this hsq_pos.le
    have hε₁_le4d : ε₁ ≤ 4 * (d : ℝ) := by
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith
    have hdtwt' : δ' < dtwt π' σ' :=
      dtwt_gt_of_forall_candidate_gt hd hn hm hmn hδ' hε₁ hε₁_le4d π' σ' hQ_gt
    have hround_t := (abs_le.mp (abs_dtwt_roundCurve_sub_le hn hm hR π σ)).2
    have : (1 + 2 * ε₁) * δ < dtwt π σ + 2 * ε₁ * δ := by linarith
    linarith

/-- Running-time bound for `dynamicApproxDecider` (`main.tex:537`):
`O_d(U(nm) (nm / ε^d) (log (n / ε) + 1) + Q(nm) (m / ε^d))`. -/
theorem dynamicApproxDecider_time_le {d n m : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hd : 0 < d) (hn : 0 < n) (hm : 0 < m) (hmn : m ≤ n)
    (ds : DynamicGridSPSolver) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (π : Curve (LpPoint d p) n) (σ : Curve (LpPoint d p) m) :
    (dynamicApproxDecider hn hm ds δ ε π σ).time ≤
      deciderTimeConst d *
        (ds.updateTime (n * m) * (((n * m : ℕ) : ℝ) / ε ^ d) * (Real.log ((n : ℝ) / ε) + 1) +
         ds.queryTime (n * m) * ((m : ℝ) / ε ^ d)) := by
  classical
  unfold dynamicApproxDecider
  dsimp only
  set ε₁ : ℝ := ε / 16
  set δ' : ℝ := (1 + 2 * ε₁) * δ
  set R : ℝ := δ' * ε₁ / (2 * (d : ℝ) * (n : ℝ))
  set π' := roundCurve R π
  set σ' := roundCurve R σ
  set τ₀ := tauStart hn hm π' σ'
  set τ₀Int : Fin d → ℤ := fun k => round (π ⟨0, hn⟩ k / R) - round (σ ⟨0, hm⟩ k / R)
  set sHalf : ℕ := Nat.ceil (δ' / R) + 1
  set K : ℕ := Nat.log 2 (2 * sHalf + 1) + 1
  set originInt : Fin d → ℤ := fun k => τ₀Int k - (sHalf : ℤ)
  set diffInt : Fin n × Fin m → Fin d → ℤ := fun ij k =>
    (round (π ij.1 k / R) - round (σ ij.2 k / R)) - originInt k
  set allPairs : List (Fin n × Fin m) :=
    (List.finRange n).flatMap fun i => (List.finRange m).map fun j => (i, j)
  set active : List (Fin n × Fin m) :=
    allPairs.filter fun ij =>
      decide (∀ k : Fin d, -(2 ^ K : ℤ) ≤ diffInt ij k ∧ diffInt ij k ≤ 2 * (2 ^ K : ℤ))
  set root : DyadicCell d := ⟨K, fun _ => 0⟩
  set Q := candidateTranslations R δ' hn π' σ' τ₀
  set qZIdx : LpPoint d p → ℕ := fun q =>
    root.points.idxOf (fun k => (round (q k / R) - originInt k).toNat)
  set qs : List ℕ := (Q.image qZIdx).sort (· ≤ ·)
  set dfsRes := parallelDFSActive p R ε₁ diffInt K active
  set w₀ : Fin n × Fin m → ℝ := fun _ => 2 * δ'
  set ops := mergeUpdatesAndQueries dfsRes.ret qs
  set dsRes := ds.run hn hm (nodeToEdgeWeights w₀) ops
  set L : ℝ := Real.log ((n : ℝ) / ε) + 1
  set T₁ : ℝ := ds.updateTime (n * m) * (((n * m : ℕ) : ℝ) / ε ^ d) * L
  set T₂ : ℝ := ds.queryTime (n * m) * ((m : ℝ) / ε ^ d)
  have hε₁ : 0 < ε₁ := by dsimp [ε₁]; linarith
  have hε₁1 : ε₁ ≤ 1 := by dsimp [ε₁]; linarith
  have hδ' : 0 < δ' := by dsimp [δ']; positivity
  have hR : 0 < R := by dsimp [R]; positivity
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hmn_r : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
  have hne_ge1 : 1 ≤ (n : ℝ) / ε := (one_le_div hε).mpr (by linarith)
  have hlog_nn : 0 ≤ Real.log ((n : ℝ) / ε) := Real.log_nonneg hne_ge1
  have hL_ge1 : 1 ≤ L := by dsimp [L]; linarith
  have hU_ge1 : 1 ≤ ds.updateTime (n * m) := ds.updateTime_ge_one (n * m)
  have hQ_ge1 : 1 ≤ ds.queryTime (n * m) := ds.queryTime_ge_one (n * m)
  have hεd_le1 : ε ^ d ≤ 1 := pow_le_one₀ hε.le hε1
  have hinv_ge1 : 1 ≤ 1 / ε ^ d := (one_le_div (by positivity)).mpr hεd_le1
  have hT1_nn : 0 ≤ T₁ := by dsimp [T₁]; positivity
  have hT2_nn : 0 ≤ T₂ := by dsimp [T₂]; positivity
  -- Bound `δ' / R`, `sHalf`, `2 ^ K`, and `K`.
  have hratio : δ' / R = 32 * (d : ℝ) * (n : ℝ) / ε := by
    dsimp [R, ε₁]
    have hd' : (d : ℝ) ≠ 0 := by positivity
    have hn' : (n : ℝ) ≠ 0 := by positivity
    field_simp [hδ'.ne', hε.ne', hd', hn']
    ring
  have hsHalf_le : (sHalf : ℝ) ≤ 32 * (d : ℝ) * (n : ℝ) / ε + 2 := by
    have h1 : (Nat.ceil (δ' / R) : ℝ) < δ' / R + 1 := Nat.ceil_lt_add_one (by positivity)
    dsimp [sHalf]; push_cast; linarith
  have h2sHalf1_le : (2 * sHalf + 1 : ℝ) ≤ 69 * (d : ℝ) * ((n : ℝ) / ε) := by
    have hdne : 1 ≤ (d : ℝ) * ((n : ℝ) / ε) := one_le_mul_of_one_le_of_one_le hd1 hne_ge1
    have : 2 * (sHalf : ℝ) + 1 ≤ 64 * (d : ℝ) * ((n : ℝ) / ε) + 5 := by
      have : 32 * (d : ℝ) * (n : ℝ) / ε = 32 * (d : ℝ) * ((n : ℝ) / ε) := by ring
      linarith
    linarith
  have hpowK_le : ((2 ^ K : ℕ) : ℝ) ≤ 138 * (d : ℝ) * ((n : ℝ) / ε) := by
    have hnat : 2 ^ (Nat.log 2 (2 * sHalf + 1)) ≤ 2 * sHalf + 1 :=
      Nat.pow_log_le_self 2 (by omega)
    have hnat2 : 2 ^ K ≤ 2 * (2 * sHalf + 1) := by
      dsimp [K]; rw [pow_succ]; omega
    have hreal : ((2 ^ K : ℕ) : ℝ) ≤ 2 * (2 * (sHalf : ℝ) + 1) := by exact_mod_cast hnat2
    linarith
  have hlog2_ge : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have h := half_mul_le_log_one_add (ε := 1) (by norm_num) (by norm_num)
    norm_num at h; exact h
  have hK_le : (K : ℝ) ≤ (2 * (69 * (d : ℝ) + 1) + 1) * L := by
    set m0 := Nat.log 2 (2 * sHalf + 1)
    have hpow_le : (2 : ℝ) ^ m0 ≤ 69 * (d : ℝ) * ((n : ℝ) / ε) := by
      have h1 : ((2 ^ m0 : ℕ) : ℝ) ≤ (2 * sHalf + 1 : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega : 2 * sHalf + 1 ≠ 0)
      simpa using h1.trans h2sHalf1_le
    have hlog_pow : (m0 : ℝ) * Real.log 2 ≤ Real.log (69 * (d : ℝ) * ((n : ℝ) / ε)) := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by positivity) hpow_le
    have hlog_split : Real.log (69 * (d : ℝ) * ((n : ℝ) / ε)) ≤ (69 * (d : ℝ) + 1) * L := by
      rw [Real.log_mul (by positivity) (by positivity)]
      have h1 : Real.log (69 * (d : ℝ)) ≤ 69 * (d : ℝ) := by
        linarith [Real.log_le_sub_one_of_pos (show 0 < 69 * (d : ℝ) by positivity)]
      have h2 : 0 ≤ 69 * (d : ℝ) * Real.log ((n : ℝ) / ε) := mul_nonneg (by positivity) hlog_nn
      dsimp [L]; linarith
    have hm0_le : (m0 : ℝ) ≤ 2 * ((69 * (d : ℝ) + 1) * L) := by
      have h1 : (m0 : ℝ) * (1 / 2) ≤ (m0 : ℝ) * Real.log 2 :=
        mul_le_mul_of_nonneg_left hlog2_ge (Nat.cast_nonneg _)
      linarith
    have hKe : (K : ℝ) = (m0 : ℝ) + 1 := by dsimp [K, m0]; push_cast; rfl
    linarith
  -- Bound `Q.card` and `qs.length`.
  set cQ : ℝ := 2 * 9 ^ d * (4 * (d : ℝ) + 1) ^ d * 16 ^ d
  have hcQ_nn : 0 ≤ cQ := by dsimp [cQ]; positivity
  have hQ_card : (Q.card : ℝ) ≤ cQ * ((m : ℝ) / ε ^ d) := by
    have h1 := card_candidateTranslations_le hd hn hδ' hε₁ hε₁1 π' σ' τ₀
    have hε₁_pow : ε₁ ^ d = ε ^ d / 16 ^ d := by dsimp [ε₁]; rw [div_pow]
    rw [hε₁_pow] at h1
    calc (Q.card : ℝ) ≤ (2 * 9 ^ d * (4 * (d : ℝ) + 1) ^ d) * (m : ℝ) / (ε ^ d / 16 ^ d) := h1
      _ = cQ * ((m : ℝ) / ε ^ d) := by dsimp [cQ]; field_simp
  have hqs_le : (qs.length : ℝ) ≤ (Q.card : ℝ) := by
    have h1 : qs.length = (Q.image qZIdx).card := Finset.length_sort (· ≤ ·)
    exact_mod_cast h1.le.trans Finset.card_image_le
  have hlogQ_le : Real.log ((Q.card : ℝ) + 1) ≤ (cQ + 1 + (d : ℝ)) * L := by
    have hmd : (m : ℝ) / ε ^ d ≤ ((n : ℝ) / ε) ^ d := by
      rw [div_pow]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      calc (m : ℝ) ≤ (n : ℝ) := hmn_r
        _ = (n : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (n : ℝ) ^ d := pow_le_pow_right₀ hn1 hd
    have hQ1 : (Q.card : ℝ) + 1 ≤ (cQ + 1) * ((n : ℝ) / ε) ^ d := by
      have hpow_ge1 : 1 ≤ ((n : ℝ) / ε) ^ d := one_le_pow₀ hne_ge1
      have hcm : cQ * ((m : ℝ) / ε ^ d) ≤ cQ * ((n : ℝ) / ε) ^ d :=
        mul_le_mul_of_nonneg_left hmd hcQ_nn
      linarith
    calc Real.log ((Q.card : ℝ) + 1)
        ≤ Real.log ((cQ + 1) * ((n : ℝ) / ε) ^ d) := Real.log_le_log (by positivity) hQ1
      _ = Real.log (cQ + 1) + (d : ℝ) * Real.log ((n : ℝ) / ε) := by
          rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
      _ ≤ (cQ + 1) + (d : ℝ) * Real.log ((n : ℝ) / ε) := by
          linarith [Real.log_le_sub_one_of_pos (show 0 < cQ + 1 by linarith)]
      _ ≤ (cQ + 1 + (d : ℝ)) * L := by
          have h1 : 0 ≤ (cQ + 1) * Real.log ((n : ℝ) / ε) := mul_nonneg (by linarith) hlog_nn
          have h2 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg _
          dsimp [L]; linarith
  -- Bound `dfsRes.time` and `dfsRes.ret.length`.
  set cDFS : ℝ := (2 + (32 * (276 * (d : ℝ) ^ 2 + 1) + 5) * shellCountConst d) * 16 ^ d
  have hcDFS_nn : 0 ≤ cDFS := by
    dsimp [cDFS]
    have hsc : 0 ≤ shellCountConst d := shellCountConst_nonneg d
    positivity
  have hactive_len : (active.length : ℝ) ≤ ((n * m : ℕ) : ℝ) := by
    have hall : allPairs.length = n * m := by
      dsimp [allPairs]; simp [List.length_flatMap, List.sum_replicate]
    exact_mod_cast (List.length_filter_le _ allPairs).trans hall.le
  have hactive_pts : ∀ ij ∈ active,
      ∀ k : Fin d, -(2 ^ K : ℤ) ≤ diffInt ij k ∧ diffInt ij k ≤ 2 * (2 ^ K : ℤ) := fun ij hij =>
    of_decide_eq_true (List.mem_filter.mp hij).2
  obtain ⟨hdfs_time, hdfs_len⟩ :=
    parallelDFSActive_time_le hd (p := p) hR hε₁ hε₁1 diffInt K active hactive_pts
  have hlog2dK : Real.log (2 * (d : ℝ) * ((2 ^ K : ℕ) : ℝ)) ≤ (276 * (d : ℝ) ^ 2 + 1) * L := by
    have hmul : 2 * (d : ℝ) * ((2 ^ K : ℕ) : ℝ) ≤ (276 * (d : ℝ) ^ 2) * ((n : ℝ) / ε) := by
      calc 2 * (d : ℝ) * ((2 ^ K : ℕ) : ℝ)
          ≤ 2 * (d : ℝ) * (138 * (d : ℝ) * ((n : ℝ) / ε)) :=
            mul_le_mul_of_nonneg_left hpowK_le (by positivity)
        _ = (276 * (d : ℝ) ^ 2) * ((n : ℝ) / ε) := by ring
    calc Real.log (2 * (d : ℝ) * ((2 ^ K : ℕ) : ℝ))
        ≤ Real.log ((276 * (d : ℝ) ^ 2) * ((n : ℝ) / ε)) :=
          Real.log_le_log (by positivity) hmul
      _ = Real.log (276 * (d : ℝ) ^ 2) + Real.log ((n : ℝ) / ε) :=
          Real.log_mul (by positivity) (by positivity)
      _ ≤ 276 * (d : ℝ) ^ 2 + Real.log ((n : ℝ) / ε) := by
          linarith [Real.log_le_sub_one_of_pos (show 0 < 276 * (d : ℝ) ^ 2 by positivity)]
      _ ≤ (276 * (d : ℝ) ^ 2 + 1) * L := by
          have h1 : 0 ≤ 276 * (d : ℝ) ^ 2 * Real.log ((n : ℝ) / ε) :=
            mul_nonneg (by positivity) hlog_nn
          dsimp [L]; linarith
  have hB_le :
      2 + (2 / ε₁ * Real.log (2 * (d : ℝ) * ((2 ^ K : ℕ) : ℝ)) + 5) *
        (shellCountConst d / ε₁ ^ (d - 1)) ≤ cDFS * (L / ε ^ d) := by
    have hsc : 0 ≤ shellCountConst d := shellCountConst_nonneg d
    have hpow_comb : ε₁ * ε₁ ^ (d - 1) = ε₁ ^ d := by
      conv_rhs => rw [show d = (d - 1) + 1 by omega, pow_succ']
    have h1 : (2 / ε₁ * Real.log (2 * (d : ℝ) * ((2 ^ K : ℕ) : ℝ)) + 5) *
        (shellCountConst d / ε₁ ^ (d - 1)) ≤
        ((32 * (276 * (d : ℝ) ^ 2 + 1) + 5) * shellCountConst d) * (L / ε₁ ^ d) := by
      have hterm1 : 2 / ε₁ * Real.log (2 * (d : ℝ) * ((2 ^ K : ℕ) : ℝ)) ≤
          32 * (276 * (d : ℝ) ^ 2 + 1) * (L / ε) := by
        have h2e : 2 / ε₁ = 32 / ε := by dsimp [ε₁]; field_simp; ring
        rw [h2e]
        calc 32 / ε * Real.log (2 * (d : ℝ) * ((2 ^ K : ℕ) : ℝ))
            ≤ 32 / ε * ((276 * (d : ℝ) ^ 2 + 1) * L) :=
              mul_le_mul_of_nonneg_left hlog2dK (by positivity)
          _ = 32 * (276 * (d : ℝ) ^ 2 + 1) * (L / ε) := by ring
      have h5 : (5 : ℝ) ≤ 5 * (L / ε) := by
        have : 1 ≤ L / ε := (one_le_div hε).mpr (by linarith)
        linarith
      have hbr : 2 / ε₁ * Real.log (2 * (d : ℝ) * ((2 ^ K : ℕ) : ℝ)) + 5 ≤
          (32 * (276 * (d : ℝ) ^ 2 + 1) + 5) * (L / ε₁) := by
        have hle_e : L / ε ≤ L / ε₁ := by
          dsimp [ε₁]; rw [div_le_div_iff₀ hε (by linarith)]
          have : 0 ≤ L * ε := by positivity
          linarith
        have hmul : (32 * (276 * (d : ℝ) ^ 2 + 1) + 5) * (L / ε) ≤
            (32 * (276 * (d : ℝ) ^ 2 + 1) + 5) * (L / ε₁) :=
          mul_le_mul_of_nonneg_left hle_e (by positivity)
        linarith
      calc (2 / ε₁ * Real.log (2 * (d : ℝ) * ((2 ^ K : ℕ) : ℝ)) + 5) *
            (shellCountConst d / ε₁ ^ (d - 1))
          ≤ ((32 * (276 * (d : ℝ) ^ 2 + 1) + 5) * (L / ε₁)) *
              (shellCountConst d / ε₁ ^ (d - 1)) :=
            mul_le_mul_of_nonneg_right hbr (by positivity)
        _ = ((32 * (276 * (d : ℝ) ^ 2 + 1) + 5) * shellCountConst d) *
              (L / (ε₁ * ε₁ ^ (d - 1))) := by ring
        _ = ((32 * (276 * (d : ℝ) ^ 2 + 1) + 5) * shellCountConst d) * (L / ε₁ ^ d) := by
            rw [hpow_comb]
    have hL_div : 1 ≤ L / ε₁ ^ d := by
      have hε₁d : ε₁ ^ d ≤ 1 := pow_le_one₀ hε₁.le hε₁1
      have : 1 ≤ 1 / ε₁ ^ d := (one_le_div (by positivity)).mpr hε₁d
      calc (1 : ℝ) ≤ 1 / ε₁ ^ d := this
        _ ≤ L / ε₁ ^ d := div_le_div_of_nonneg_right hL_ge1 (by positivity)
    have hdiv16 : L / ε₁ ^ d = 16 ^ d * (L / ε ^ d) := by
      dsimp [ε₁]; rw [div_pow]; field_simp
    calc 2 + (2 / ε₁ * Real.log (2 * (d : ℝ) * ((2 ^ K : ℕ) : ℝ)) + 5) *
          (shellCountConst d / ε₁ ^ (d - 1))
        ≤ 2 * (L / ε₁ ^ d) +
          ((32 * (276 * (d : ℝ) ^ 2 + 1) + 5) * shellCountConst d) * (L / ε₁ ^ d) := by
          linarith
      _ = (2 + (32 * (276 * (d : ℝ) ^ 2 + 1) + 5) * shellCountConst d) * (L / ε₁ ^ d) := by ring
      _ = cDFS * (L / ε ^ d) := by rw [hdiv16]; dsimp [cDFS]; ring
  have hdfs_len_le : (dfsRes.ret.length : ℝ) ≤ cDFS * (((n * m : ℕ) : ℝ) / ε ^ d) * L := by
    calc (dfsRes.ret.length : ℝ)
        ≤ (active.length : ℝ) * (cDFS * (L / ε ^ d)) :=
          hdfs_len.trans (mul_le_mul_of_nonneg_left hB_le (Nat.cast_nonneg _))
      _ ≤ ((n * m : ℕ) : ℝ) * (cDFS * (L / ε ^ d)) :=
          mul_le_mul_of_nonneg_right hactive_len (by positivity)
      _ = cDFS * (((n * m : ℕ) : ℝ) / ε ^ d) * L := by ring
  have hdfs_time_le : (dfsRes.time : ℝ) ≤ 2 * cDFS * (((n * m : ℕ) : ℝ) / ε ^ d) * L := by
    calc (dfsRes.time : ℝ)
        ≤ (active.length : ℝ) * (2 * (cDFS * (L / ε ^ d))) :=
          hdfs_time.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))
      _ ≤ ((n * m : ℕ) : ℝ) * (2 * (cDFS * (L / ε ^ d))) :=
          mul_le_mul_of_nonneg_right hactive_len (by positivity)
      _ = 2 * cDFS * (((n * m : ℕ) : ℝ) / ε ^ d) * L := by ring
  -- Bound `dsRes.time`.
  have hall_nn : AllNonnegWeights (nodeToEdgeWeights w₀) ops :=
    allNonnegWeights_mergeUpdatesAndQueries w₀ (fun _ => by dsimp [w₀]; positivity)
      dfsRes.ret (parallelDFSActive_weight_nonneg p R hε₁.le diffInt K active) qs
  have hds_time := ds.run_time hn hm (nodeToEdgeWeights w₀) ops hall_nn
  have hnumU : (numUpdates ops : ℝ) ≤ 3 * (dfsRes.ret.length : ℝ) := by
    exact_mod_cast numUpdates_mergeUpdatesAndQueries_le dfsRes.ret qs
  have hnumQ : (numQueries ops : ℝ) = (qs.length : ℝ) := by
    exact_mod_cast numQueries_mergeUpdatesAndQueries dfsRes.ret qs
  have hds_le : dsRes.time ≤ 3 * cDFS * T₁ + cQ * T₂ := by
    calc dsRes.time
        ≤ (numUpdates ops : ℝ) * ds.updateTime (n * m) +
          (numQueries ops : ℝ) * ds.queryTime (n * m) := hds_time
      _ ≤ (3 * (dfsRes.ret.length : ℝ)) * ds.updateTime (n * m) +
          (qs.length : ℝ) * ds.queryTime (n * m) := by
          rw [hnumQ]
          exact add_le_add
            (mul_le_mul_of_nonneg_right hnumU (by linarith)) le_rfl
      _ ≤ (3 * (cDFS * (((n * m : ℕ) : ℝ) / ε ^ d) * L)) * ds.updateTime (n * m) +
          (cQ * ((m : ℝ) / ε ^ d)) * ds.queryTime (n * m) :=
          add_le_add
            (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
            (mul_le_mul_of_nonneg_right (hqs_le.trans hQ_card) (by linarith))
      _ = 3 * cDFS * T₁ + cQ * T₂ := by dsimp [T₁, T₂]; ring
  -- Combine all six terms into `deciderTimeConst d * (T₁ + T₂)`.
  have hnm_le_T1 : (n * m : ℝ) ≤ T₁ := by
    have hnm_eq : ((n * m : ℕ) : ℝ) = (n : ℝ) * (m : ℝ) := Nat.cast_mul n m
    have h1 : (n * m : ℝ) ≤ ((n * m : ℕ) : ℝ) / ε ^ d := by
      rw [hnm_eq, div_eq_mul_one_div]
      exact le_mul_of_one_le_right (by positivity) hinv_ge1
    have h2 : ((n * m : ℕ) : ℝ) / ε ^ d ≤ ds.updateTime (n * m) * (((n * m : ℕ) : ℝ) / ε ^ d) :=
      le_mul_of_one_le_left (by positivity) hU_ge1
    have h3 : ds.updateTime (n * m) * (((n * m : ℕ) : ℝ) / ε ^ d) ≤ T₁ :=
      le_mul_of_one_le_right (by positivity) hL_ge1
    exact h1.trans (h2.trans h3)
  have hbase_le_T1 : (((n * m : ℕ) : ℝ) / ε ^ d) * L ≤ T₁ := by
    dsimp [T₁]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity) hU_ge1) (by linarith)
  have hm_div_le : ((m : ℝ) / ε ^ d) * L ≤ T₁ := by
    have hm_le_nm : (m : ℝ) ≤ ((n * m : ℕ) : ℝ) := by
      rw [Nat.cast_mul]; exact le_mul_of_one_le_left (by positivity) hn1
    exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hm_le_nm (by positivity))
      (by linarith)).trans hbase_le_T1
  set cK : ℝ := 2 * (69 * (d : ℝ) + 1) + 1
  set cLogQ : ℝ := cQ + 1 + (d : ℝ)
  have hQterm : (Q.card : ℝ) * ((K : ℝ) + Real.log ((Q.card : ℝ) + 1) + 1) ≤
      cQ * (cK + cLogQ + 1) * T₁ := by
    have hsum : (K : ℝ) + Real.log ((Q.card : ℝ) + 1) + 1 ≤ (cK + cLogQ + 1) * L := by
      have hK' : (K : ℝ) ≤ cK * L := hK_le
      have hLQ' : Real.log ((Q.card : ℝ) + 1) ≤ cLogQ * L := hlogQ_le
      linarith
    calc (Q.card : ℝ) * ((K : ℝ) + Real.log ((Q.card : ℝ) + 1) + 1)
        ≤ (cQ * ((m : ℝ) / ε ^ d)) * ((cK + cLogQ + 1) * L) :=
          mul_le_mul hQ_card hsum (by
            have : 0 ≤ Real.log ((Q.card : ℝ) + 1) :=
              Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) Q.card])
            positivity) (by positivity)
      _ = cQ * (cK + cLogQ + 1) * (((m : ℝ) / ε ^ d) * L) := by ring
      _ ≤ cQ * (cK + cLogQ + 1) * T₁ :=
          mul_le_mul_of_nonneg_left hm_div_le (by dsimp [cK, cLogQ]; positivity)
  have hqs_T2 : (qs.length : ℝ) ≤ cQ * T₂ := by
    calc (qs.length : ℝ) ≤ cQ * ((m : ℝ) / ε ^ d) := hqs_le.trans hQ_card
      _ ≤ cQ * T₂ := mul_le_mul_of_nonneg_left
          (le_mul_of_one_le_left (by positivity) hQ_ge1) hcQ_nn
  have htot :
      (n * m : ℝ) + (Q.card : ℝ) * ((K : ℝ) + Real.log ((Q.card : ℝ) + 1) + 1) +
        (dfsRes.time : ℝ) + (dfsRes.ret.length : ℝ) + (qs.length : ℝ) + dsRes.time ≤
      (1 + cQ * (cK + cLogQ + 1) + 6 * cDFS) * T₁ + (2 * cQ) * T₂ := by
    have h1 : (dfsRes.time : ℝ) ≤ 2 * cDFS * T₁ := by
      calc (dfsRes.time : ℝ) ≤ 2 * cDFS * (((n * m : ℕ) : ℝ) / ε ^ d) * L := hdfs_time_le
        _ = 2 * cDFS * ((((n * m : ℕ) : ℝ) / ε ^ d) * L) := by ring
        _ ≤ 2 * cDFS * T₁ := mul_le_mul_of_nonneg_left hbase_le_T1 (by positivity)
    have h2 : (dfsRes.ret.length : ℝ) ≤ cDFS * T₁ := by
      calc (dfsRes.ret.length : ℝ) ≤ cDFS * (((n * m : ℕ) : ℝ) / ε ^ d) * L := hdfs_len_le
        _ = cDFS * ((((n * m : ℕ) : ℝ) / ε ^ d) * L) := by ring
        _ ≤ cDFS * T₁ := mul_le_mul_of_nonneg_left hbase_le_T1 hcDFS_nn
    linarith
  have hdec_eq : deciderTimeConst d =
      1 + cQ * (cK + cLogQ + 1) + 6 * cDFS + 2 * cQ := rfl
  rw [hdec_eq]
  have hck_nn : 0 ≤ cK := by dsimp [cK]; positivity
  have hclog_nn : 0 ≤ cLogQ := by dsimp [cLogQ]; positivity
  have hx1 : 0 ≤ (2 * cQ) * T₁ := by positivity
  have hx2 : 0 ≤ (1 + cQ * (cK + cLogQ + 1) + 6 * cDFS) * T₂ := by positivity
  linarith

end Papers.arxiv_2203_07898
