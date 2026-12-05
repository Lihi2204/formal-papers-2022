module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeev Nutov, "An $2\sqrt{k}$-approximation
   algorithm for minimum power $k$ edge disjoint $st$ -paths", arXiv:2208.09373,
   https://arxiv.org/abs/2208.09373. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_09373.PowerBound

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Concrete `Min-Power k-EDP` Instances and Bellman–Ford Shortest Augmenting Paths

Defines the concrete finite simple-graph representation `MinPowerKEDPInstance` with non-negative
integer edge weights, the executable Successive Shortest Path (SSP) algorithm `minPowerKEDPAlgo`
used for **Theorem `t2`** (`main.tex:138-140, 159-166`) of Zeev Nutov, *A
$2\sqrt{2k}$-approximation algorithm for minimum power $k$ edge disjoint $st$-paths*
(`arXiv:2208.09373`), and the Bellman–Ford layered dynamic-programming and minimum-hop
backtracking specifications.

## Main definitions

* `MinPowerKEDPInstance`: concrete finite simple graph with `numVerts` vertices, non-negative
  integer weighted edges, terminals `s`, `t`, and path requirement `k`.
* `MinPowerKEDPInstance.toGraph`, `MinPowerKEDPInstance.edgeWeight`,
  `MinPowerKEDPInstance.subgraphOf`, `MinPowerKEDPInstance.IsValid`,
  `MinPowerKEDPInstance.Feasible`, `MinPowerKEDPInstance.optPower`.
* `bellmanFordLayers`, `backtrackStep`, `augmentFlow`, `sspAugmentStep`, `sspFlow`,
  `extractEdges`, `minPowerKEDPAlgo`: executable SSP minimum-edge-cost $k$-EDP algorithm.

## Main results

* `exists_nodup_effWalk_le`: cycle elimination under non-negative reduced costs.
* `dpAt_sound`, `dpAt_complete`: soundness and completeness of layered Bellman–Ford distances.
* `backtrack_spec`: minimum-hop shortest-path extraction invariant.
-/

public section

namespace Papers.arxiv_2208_09373

open Finset

/-! ### Part 1: Concrete `Min-Power k-EDP` instances -/

/-- A concrete instance of `Min-Power k-EDP` on vertices `0, ..., numVerts - 1` with non-negative
integer edge weights `edges`, source `s`, sink `t`, and path count `k` (`main.tex:61-74`). -/
@[ext]
structure MinPowerKEDPInstance where
  /-- Number of vertices `n` (`V = Fin n`). -/
  numVerts : ℕ
  /-- Weighted undirected edge list `((u, v), cost)` with non-negative integer costs. -/
  edges : List ((ℕ × ℕ) × ℕ)
  /-- Source terminal `s`. -/
  s : ℕ
  /-- Sink terminal `t`. -/
  t : ℕ
  /-- Required number `k` of edge-disjoint `s`-`t` paths. -/
  k : ℕ
  deriving DecidableEq, Repr

/-- Boolean adjacency test on raw vertex indices `u, v : ℕ` (ignoring self-loops). -/
@[expose] def adjBool (I : MinPowerKEDPInstance) (u v : ℕ) : Bool :=
  (u != v) &&
    I.edges.any fun e ↦ (e.1.1 == u && e.1.2 == v) || (e.1.1 == v && e.1.2 == u)

/-- Non-negative integer edge weight lookup for `{u, v}` (`0` if absent). -/
@[expose] def findEdgeCost (I : MinPowerKEDPInstance) (u v : ℕ) : ℕ :=
  (I.edges.find? fun e ↦ (e.1.1 == u && e.1.2 == v) || (e.1.1 == v && e.1.2 == u)).elim 0
    (fun e ↦ e.2)

theorem adjBool_symm (I : MinPowerKEDPInstance) (u v : ℕ) :
    adjBool I u v = adjBool I v u := by
  unfold adjBool
  have hne : (u != v) = (v != u) := by
    simp [bne, eq_comm]
  have hpred : (fun e : (ℕ × ℕ) × ℕ ↦
      (e.1.1 == u && e.1.2 == v) || (e.1.1 == v && e.1.2 == u)) =
      (fun e : (ℕ × ℕ) × ℕ ↦
      (e.1.1 == v && e.1.2 == u) || (e.1.1 == u && e.1.2 == v)) := by
    funext e
    exact Bool.or_comm _ _
  rw [hne, hpred]

theorem adjBool_self (I : MinPowerKEDPInstance) (u : ℕ) : adjBool I u u = false := by
  simp [adjBool]

theorem findEdgeCost_symm (I : MinPowerKEDPInstance) (u v : ℕ) :
    findEdgeCost I u v = findEdgeCost I v u := by
  unfold findEdgeCost
  have hpred : (fun e : (ℕ × ℕ) × ℕ ↦
      (e.1.1 == u && e.1.2 == v) || (e.1.1 == v && e.1.2 == u)) =
      (fun e : (ℕ × ℕ) × ℕ ↦
      (e.1.1 == v && e.1.2 == u) || (e.1.1 == u && e.1.2 == v)) := by
    funext e
    exact Bool.or_comm _ _
  rw [hpred]

theorem findEdgeCost_eq_zero_or_mem (I : MinPowerKEDPInstance) (u v : ℕ) :
    findEdgeCost I u v = 0 ∨ ∃ e ∈ I.edges, e.2 = findEdgeCost I u v := by
  unfold findEdgeCost
  cases h : I.edges.find? (fun e ↦ (e.1.1 == u && e.1.2 == v) || (e.1.1 == v && e.1.2 == u)) with
  | none => exact Or.inl rfl
  | some e => exact Or.inr ⟨e, List.mem_of_find?_eq_some h, rfl⟩

/-- Simple undirected graph `G` represented by `I : MinPowerKEDPInstance`. -/
def MinPowerKEDPInstance.toGraph (I : MinPowerKEDPInstance) : SimpleGraph (Fin I.numVerts) where
  Adj u v := adjBool I u.val v.val = true
  symm := ⟨fun _ _ h ↦ by rwa [adjBool_symm]⟩
  loopless := ⟨fun u h ↦ by simp [adjBool_self] at h⟩

theorem MinPowerKEDPInstance.toGraph_adj (I : MinPowerKEDPInstance)
    (u v : Fin I.numVerts) :
    I.toGraph.Adj u v ↔ adjBool I u.val v.val = true := by rfl

instance instDecidableAdjToGraph (I : MinPowerKEDPInstance) : DecidableRel I.toGraph.Adj :=
  fun u v ↦ decidable_of_iff (adjBool I u.val v.val = true) (I.toGraph_adj u v).symm

/-- Real-valued edge-cost function on unordered pairs `Sym2 (Fin I.numVerts)`. -/
noncomputable def MinPowerKEDPInstance.edgeWeight (I : MinPowerKEDPInstance) :
    Sym2 (Fin I.numVerts) → ℝ :=
  Sym2.lift ⟨fun u v ↦ (findEdgeCost I u.val v.val : ℝ),
    fun u v ↦ congrArg Nat.cast (findEdgeCost_symm I u.val v.val)⟩

theorem MinPowerKEDPInstance.edgeWeight_mk (I : MinPowerKEDPInstance)
    (u v : Fin I.numVerts) :
    I.edgeWeight s(u, v) = (findEdgeCost I u.val v.val : ℝ) := by
  simp [MinPowerKEDPInstance.edgeWeight]

theorem MinPowerKEDPInstance.edgeWeight_nonneg (I : MinPowerKEDPInstance)
    (e : Sym2 (Fin I.numVerts)) :
    0 ≤ I.edgeWeight e := by
  induction e using Sym2.ind with
  | _ u v =>
    rw [MinPowerKEDPInstance.edgeWeight_mk]
    exact Nat.cast_nonneg _

/-- Spanning subgraph of `I.toGraph` formed by the edges listed in `L : List (ℕ × ℕ)`. -/
def MinPowerKEDPInstance.subgraphOf (I : MinPowerKEDPInstance) (L : List (ℕ × ℕ)) :
    SimpleGraph (Fin I.numVerts) where
  Adj u v :=
    I.toGraph.Adj u v ∧
      (L.any fun e ↦ (e.1 == u.val && e.2 == v.val) || (e.1 == v.val && e.2 == u.val)) = true
  symm := ⟨fun u v h ↦ by
    refine ⟨I.toGraph.symm.symm u v h.1, ?_⟩
    have hpred : (fun e : ℕ × ℕ ↦ (e.1 == u.val && e.2 == v.val) ||
        (e.1 == v.val && e.2 == u.val)) =
        (fun e : ℕ × ℕ ↦ (e.1 == v.val && e.2 == u.val) ||
        (e.1 == u.val && e.2 == v.val)) := by
      funext e; exact Bool.or_comm _ _
    rw [← hpred]
    exact h.2⟩
  loopless := ⟨fun u h ↦ I.toGraph.loopless.irrefl u h.1⟩

theorem MinPowerKEDPInstance.subgraphOf_adj (I : MinPowerKEDPInstance) (L : List (ℕ × ℕ))
    (u v : Fin I.numVerts) :
    (I.subgraphOf L).Adj u v ↔
      I.toGraph.Adj u v ∧
      (L.any fun e ↦ (e.1 == u.val && e.2 == v.val) || (e.1 == v.val && e.2 == u.val)) = true := by
  rfl

theorem MinPowerKEDPInstance.subgraphOf_le (I : MinPowerKEDPInstance) (L : List (ℕ × ℕ)) :
    I.subgraphOf L ≤ I.toGraph :=
  fun _ _ h ↦ h.1

private theorem exists_list_subgraphOf_eq (I : MinPowerKEDPInstance)
    {H : SimpleGraph (Fin I.numVerts)} (hHG : H ≤ I.toGraph) :
    ∃ L : List (ℕ × ℕ), I.subgraphOf L = H := by
  classical
  let L : List (ℕ × ℕ) :=
    ((Finset.univ : Finset (Fin I.numVerts × Fin I.numVerts)).filter
      fun p ↦ H.Adj p.1 p.2).toList.map fun p ↦ (p.1.val, p.2.val)
  refine ⟨L, ?_⟩
  ext u v
  rw [MinPowerKEDPInstance.subgraphOf_adj]
  constructor
  · rintro ⟨_, hmem⟩
    rw [List.any_eq_true] at hmem
    obtain ⟨e, heL, heq⟩ := hmem
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp heL
    rw [Finset.mem_toList, Finset.mem_filter] at hp
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at heq
    rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact (Fin.ext h1 : p.1 = u) ▸ (Fin.ext h2 : p.2 = v) ▸ hp.2
    · exact H.symm.symm _ _ ((Fin.ext h1 : p.1 = v) ▸ (Fin.ext h2 : p.2 = u) ▸ hp.2)
  · intro huv
    refine ⟨hHG huv, List.any_eq_true.mpr ?_⟩
    refine ⟨(u.val, v.val), List.mem_map.mpr ⟨(u, v),
      Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩), rfl⟩, by simp⟩

/-- Validity of a `Min-Power k-EDP` instance: `s` and `t` are valid vertices and `I.toGraph`
contains `k` edge-disjoint `s`-`t` paths. -/
def MinPowerKEDPInstance.IsValid (I : MinPowerKEDPInstance) : Prop :=
  ∃ (hs : I.s < I.numVerts) (ht : I.t < I.numVerts),
    HasEdgeDisjointPaths I.toGraph ⟨I.s, hs⟩ ⟨I.t, ht⟩ I.k

theorem MinPowerKEDPInstance.isValid_iff (I : MinPowerKEDPInstance) :
    I.IsValid ↔
      ∃ (hs : I.s < I.numVerts) (ht : I.t < I.numVerts),
        HasEdgeDisjointPaths I.toGraph ⟨I.s, hs⟩ ⟨I.t, ht⟩ I.k := by rfl

/-- Feasibility of a candidate edge list `L : List (ℕ × ℕ)` for `I`. -/
def MinPowerKEDPInstance.Feasible (I : MinPowerKEDPInstance) (L : List (ℕ × ℕ)) : Prop :=
  ∃ (hs : I.s < I.numVerts) (ht : I.t < I.numVerts),
    HasEdgeDisjointPaths (I.subgraphOf L) ⟨I.s, hs⟩ ⟨I.t, ht⟩ I.k

theorem MinPowerKEDPInstance.feasible_iff (I : MinPowerKEDPInstance) (L : List (ℕ × ℕ)) :
    I.Feasible L ↔
      ∃ (hs : I.s < I.numVerts) (ht : I.t < I.numVerts),
        HasEdgeDisjointPaths (I.subgraphOf L) ⟨I.s, hs⟩ ⟨I.t, ht⟩ I.k := by rfl

/-- Minimum achievable power cost among all `k`-`st`-edge-connected spanning subgraphs of
`I.toGraph` (`0` on invalid instances). -/
noncomputable def MinPowerKEDPInstance.optPower (I : MinPowerKEDPInstance) : ℝ := by
  classical
  exact if h : I.IsValid then
    let feas : Finset (SimpleGraph (Fin I.numVerts)) :=
      Finset.univ.filter fun H ↦ H ≤ I.toGraph ∧
        ∃ (hs : I.s < I.numVerts) (ht : I.t < I.numVerts),
          HasEdgeDisjointPaths H ⟨I.s, hs⟩ ⟨I.t, ht⟩ I.k
    have hne : feas.Nonempty := ⟨I.toGraph, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, h⟩⟩
    (feas.image fun H ↦ powerCost H I.edgeWeight).min' (hne.image _)
  else 0

/-- Every feasible edge list `L` on a valid instance `I` has power cost at least `I.optPower`. -/
theorem MinPowerKEDPInstance.optPower_le {I : MinPowerKEDPInstance} {L : List (ℕ × ℕ)}
    (hval : I.IsValid) (hfeas : I.Feasible L) :
    I.optPower ≤ powerCost (I.subgraphOf L) I.edgeWeight := by
  classical
  unfold MinPowerKEDPInstance.optPower
  simp only [hval, ↓reduceDIte]
  refine Finset.min'_le _ _ (Finset.mem_image.mpr ⟨I.subgraphOf L, ?_, rfl⟩)
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, I.subgraphOf_le L, hfeas⟩

/-- Every valid instance `I` admits a feasible edge list `L` attaining `I.optPower`. -/
theorem MinPowerKEDPInstance.exists_optPower {I : MinPowerKEDPInstance} (hval : I.IsValid) :
    ∃ L : List (ℕ × ℕ), I.Feasible L ∧ powerCost (I.subgraphOf L) I.edgeWeight = I.optPower := by
  classical
  unfold MinPowerKEDPInstance.optPower
  simp only [hval, ↓reduceDIte]
  set feas : Finset (SimpleGraph (Fin I.numVerts)) :=
    Finset.univ.filter fun H ↦ H ≤ I.toGraph ∧
      ∃ (hs : I.s < I.numVerts) (ht : I.t < I.numVerts),
        HasEdgeDisjointPaths H ⟨I.s, hs⟩ ⟨I.t, ht⟩ I.k
  have hne : feas.Nonempty :=
    ⟨I.toGraph, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hval⟩⟩
  have hmem := Finset.min'_mem (feas.image fun H ↦ powerCost H I.edgeWeight) (hne.image _)
  obtain ⟨H, hH, hHcost⟩ := Finset.mem_image.mp hmem
  obtain ⟨-, hHG, hHfeas⟩ := Finset.mem_filter.mp hH
  obtain ⟨L, hL⟩ := exists_list_subgraphOf_eq I hHG
  exact ⟨L, by rw [MinPowerKEDPInstance.feasible_iff, hL]; exact hHfeas, by rw [hL, hHcost]⟩

/-! ### Part 2: Executable Successive Shortest Path (SSP) algorithm -/

/-- Read entry `(u, v)` from an `n × n` Boolean flow matrix stored in row-major order. -/
@[expose] def flowGet (n : ℕ) (f : List Bool) (u v : ℕ) : Bool :=
  f.getD (u * n + v) false

/-- Whether directed arc `(u, v)` is available in the effective residual network of `f`:
`(u, v)` is an edge of `G` and currently carries zero forward flow (`f u v = 0`). -/
@[expose] def resAvail (I : MinPowerKEDPInstance) (f : List Bool) (u v : ℕ) : Bool :=
  adjBool I u v && !(flowGet I.numVerts f u v)

/-- Effective residual weight of arc `(u, v)` under antiparallel-free `f`: `-c(u, v)` if reverse
arc `(v, u)` carries flow (canceling it), and `+c(u, v)` otherwise (pushing forward). -/
@[expose] def resWeight (I : MinPowerKEDPInstance) (f : List Bool) (u v : ℕ) : ℤ :=
  if flowGet I.numVerts f v u then -(findEdgeCost I u v : ℤ) else (findEdgeCost I u v : ℤ)

/-- Minimum of two `Option ℤ` distances (`none` represents `+∞`). -/
@[expose] def optMin (a b : Option ℤ) : Option ℤ :=
  match a, b with
  | none, y => y
  | some x, none => some x
  | some x, some y => if decide (x ≤ y) then some x else some y

/-- One Bellman–Ford relaxation of target vertex `v` from layer `prev`. -/
@[expose] def relaxVertex (I : MinPowerKEDPInstance) (f : List Bool)
    (prev : List (Option ℤ)) (v : ℕ) : Option ℤ :=
  (List.range I.numVerts).foldl
    (fun best u ↦
      if resAvail I f u v then
        (prev.getD u none).elim best (fun du ↦ optMin best (some (du + resWeight I f u v)))
      else best)
    (prev.getD v none)

/-- Initial Bellman–Ford layer (`0` at `s`, `+∞` elsewhere). -/
@[expose] def initLayer (n s : ℕ) : List (Option ℤ) :=
  (List.range n).map fun v ↦ if v == s then some 0 else none

/-- One full Bellman–Ford relaxation pass over all `n` vertices. -/
@[expose] def relaxLayer (I : MinPowerKEDPInstance) (f : List Bool)
    (prev : List (Option ℤ)) : List (Option ℤ) :=
  (List.range I.numVerts).map fun v ↦ relaxVertex I f prev v

/-- Prepend the next Bellman–Ford layer onto the accumulated layer history. -/
@[expose] def bellmanFordStep (I : MinPowerKEDPInstance) (f : List Bool)
    (layers : List (List (Option ℤ))) : List (List (Option ℤ)) :=
  relaxLayer I f (layers.headD []) :: layers

/-- Compute all `n` Bellman–Ford distance layers `dp[0], ..., dp[n - 1]` from `s`. -/
@[expose] def bellmanFordLayers (I : MinPowerKEDPInstance) (f : List Bool) :
    List (List (Option ℤ)) :=
  let sU := min I.numVerts I.s
  ((bellmanFordStep I f)^[I.numVerts - 1] [initLayer I.numVerts sU]).reverse

/-- Find the first predecessor `u < n` attaining distance `dCur` at `cur` from `prevLayer`. -/
@[expose] def findPred (I : MinPowerKEDPInstance) (f : List Bool)
    (prevLayer : List (Option ℤ)) (cur : ℕ) (dCur : ℤ) : ℕ :=
  ((List.range I.numVerts).find? fun u ↦
    resAvail I f u cur &&
      (prevLayer.getD u none).elim false
        (fun du ↦ decide (du + resWeight I f u cur = dCur))).getD 0

/-- One backtracking step from layer `j` and vertex `cur` to layer `j - 1`. -/
@[expose] def backtrackStep (I : MinPowerKEDPInstance) (f : List Bool)
    (layers : List (List (Option ℤ))) (st : (ℕ × ℕ) × List (ℕ × ℕ)) :
    (ℕ × ℕ) × List (ℕ × ℕ) :=
  let j := st.1.1
  let cur := st.1.2
  let path := st.2
  if j == 0 then st
  else
    ((layers.getD j []).getD cur none).elim st (fun dCur ↦
      let u := findPred I f (layers.getD (j - 1) []) cur dCur
      ((j - 1, u), (u, cur) :: path))

/-- Augment an antiparallel-free `n × n` Boolean flow matrix `f` by one unit along a simple
residual arc list `path : List (ℕ × ℕ)`. -/
@[expose] def augmentFlow (n : ℕ) (f : List Bool) (path : List (ℕ × ℕ)) : List Bool :=
  (List.range n).flatMap fun u ↦
    (List.range n).map fun v ↦
      if path.any (fun e ↦ e.1 == u && e.2 == v) then
        !(flowGet n f v u)
      else if path.any (fun e ↦ e.1 == v && e.2 == u) then
        false
      else
        flowGet n f u v

/-- One Successive Shortest Path augmentation step: run Bellman–Ford, backtrack the minimum-hop
shortest `s`-`t` residual path, and augment `f` along it. -/
@[expose] def sspAugmentStep (I : MinPowerKEDPInstance) (f : List Bool) : List Bool :=
  let tU := min I.numVerts I.t
  let layers := bellmanFordLayers I f
  ((layers.getD (I.numVerts - 1) []).getD tU none).elim f (fun dStar ↦
    let j0 := ((List.range I.numVerts).find? fun j ↦
      ((layers.getD j []).getD tU none).elim false (fun d ↦ decide (d = dStar))).getD 0
    let path := ((backtrackStep I f layers)^[j0] ((j0, tU), [])).2
    augmentFlow I.numVerts f path)

/-- Run `min n k` iterations of Successive Shortest Path from the zero flow. -/
@[expose] def sspFlow (I : MinPowerKEDPInstance) : List Bool :=
  (sspAugmentStep I)^[min I.numVerts I.k] (List.replicate (I.numVerts * I.numVerts) false)

/-- Extract the undirected support edges `{(u, v) : u < v}` carrying flow in `f`. -/
@[expose] def extractEdges (n : ℕ) (f : List Bool) : List (ℕ × ℕ) :=
  (List.range n).flatMap fun u ↦
    ((List.range n).filter fun v ↦
      decide (u < v) && (flowGet n f u v || flowGet n f v u)).map fun v ↦ (u, v)

/-- **Executable $2\sqrt{2k}$-approximation algorithm for `Min-Power k-EDP`** (`main.tex:159-166`):
when `s = t`, return the empty edge set; otherwise compute a minimum-edge-cost $k$-flow via
Successive Shortest Path and return its undirected support edges. -/
@[expose] def minPowerKEDPAlgo (I : MinPowerKEDPInstance) : List (ℕ × ℕ) :=
  if I.s == I.t then []
  else extractEdges I.numVerts (sspFlow I)

/-! ### Part 3: Effective residual walks and Bellman–Ford invariants -/

/-- Order on `Option ℤ` with `none` acting as `+∞`. -/
@[expose] def optLe : Option ℤ → Option ℤ → Prop
  | _, none => True
  | none, some _ => False
  | some x, some y => x ≤ y

theorem optLe_some_some (x y : ℤ) : optLe (some x) (some y) ↔ x ≤ y := Iff.rfl

theorem resAvail_eq_true_iff (I : MinPowerKEDPInstance) (f : List Bool) (u v : ℕ) :
    resAvail I f u v = true ↔ adjBool I u v = true ∧ flowGet I.numVerts f u v = false := by
  simp [resAvail]

theorem resWeight_of_rev_true (I : MinPowerKEDPInstance) (f : List Bool) {u v : ℕ}
    (h : flowGet I.numVerts f v u = true) :
    resWeight I f u v = -(findEdgeCost I u v : ℤ) := by
  simp [resWeight, h]

theorem resWeight_of_rev_false (I : MinPowerKEDPInstance) (f : List Bool) {u v : ℕ}
    (h : flowGet I.numVerts f v u = false) :
    resWeight I f u v = (findEdgeCost I u v : ℤ) := by
  simp [resWeight, h]

theorem resWeight_le_findEdgeCost (I : MinPowerKEDPInstance) (f : List Bool) (u v : ℕ) :
    resWeight I f u v ≤ (findEdgeCost I u v : ℤ) := by
  unfold resWeight
  split_ifs <;> linarith [Int.natCast_nonneg (findEdgeCost I u v)]

theorem resWeight_natAbs (I : MinPowerKEDPInstance) (f : List Bool) (u v : ℕ) :
    (resWeight I f u v).natAbs = findEdgeCost I u v := by
  unfold resWeight
  split_ifs <;> simp

theorem sspAugmentStep_eq_augmentFlow {I : MinPowerKEDPInstance} {f : List Bool}
    {dStar : ℤ} {j0 : ℕ} (ht : I.t < I.numVerts)
    (hdStar : ((bellmanFordLayers I f).getD (I.numVerts - 1) []).getD I.t none = some dStar)
    (hj0 : (List.range I.numVerts).find? (fun j ↦
      ((bellmanFordLayers I f).getD j []).getD I.t none |>.elim false
        (fun d ↦ decide (d = dStar))) = some j0) :
    sspAugmentStep I f =
      augmentFlow I.numVerts f
        (((backtrackStep I f (bellmanFordLayers I f))^[j0] ((j0, I.t), [])).2) := by
  unfold sspAugmentStep
  have htU : min I.numVerts I.t = I.t := Nat.min_eq_right (Nat.le_of_lt ht)
  simp only [htU, hdStar, Option.elim_some, hj0, Option.getD_some]

theorem sspFlow_eq_iterate_of_le (I : MinPowerKEDPInstance) (hk : I.k ≤ I.numVerts) :
    sspFlow I = (sspAugmentStep I)^[I.k] (List.replicate (I.numVerts * I.numVerts) false) := by
  unfold sspFlow
  rw [Nat.min_eq_right hk]

theorem mem_extractEdges_iff (n : ℕ) (f : List Bool) (a b : ℕ) :
    (a, b) ∈ extractEdges n f ↔
      a < n ∧ b < n ∧ a < b ∧ (flowGet n f a b = true ∨ flowGet n f b a = true) := by
  unfold extractEdges
  simp only [List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter, Prod.mk.injEq,
    Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨x, hx, y, ⟨hy, hlt, hfl⟩, rfl, rfl⟩
    exact ⟨hx, hy, hlt, hfl⟩
  · rintro ⟨ha, hb, hlt, hfl⟩
    exact ⟨a, ha, b, ⟨hb, hlt, hfl⟩, rfl, rfl⟩

theorem minPowerKEDPAlgo_of_eq (I : MinPowerKEDPInstance) (h : I.s = I.t) :
    minPowerKEDPAlgo I = [] := by
  simp [minPowerKEDPAlgo, h]

theorem minPowerKEDPAlgo_of_ne (I : MinPowerKEDPInstance) (h : I.s ≠ I.t) :
    minPowerKEDPAlgo I = extractEdges I.numVerts (sspFlow I) := by
  simp [minPowerKEDPAlgo, h]

theorem optLe_refl (a : Option ℤ) : optLe a a := by
  cases a <;> simp [optLe]

theorem optLe_trans {a b c : Option ℤ} (h1 : optLe a b) (h2 : optLe b c) :
    optLe a c := by
  cases a <;> cases b <;> cases c <;> simp only [optLe] at h1 h2 ⊢
  exact le_trans h1 h2

theorem optMin_le_left (a b : Option ℤ) : optLe (optMin a b) a := by
  cases a <;> cases b <;> simp only [optMin, optLe]
  · trivial
  · split_ifs with h
    · exact le_rfl
    · simp only [decide_eq_true_eq, not_le] at h; omega

theorem optMin_le_right (a b : Option ℤ) : optLe (optMin a b) b := by
  cases a <;> cases b <;> simp only [optMin, optLe]
  · trivial
  · split_ifs with h
    · simp only [decide_eq_true_eq] at h; exact h
    · exact le_rfl

theorem optMin_eq_left_or_right (a b : Option ℤ) :
    optMin a b = a ∨ optMin a b = b := by
  cases a with
  | none => simp [optMin]
  | some x =>
    cases b with
    | none => simp [optMin]
    | some y => dsimp only [optMin]; split_ifs <;> simp

theorem length_augmentFlow (n : ℕ) (f : List Bool) (path : List (ℕ × ℕ)) :
    (augmentFlow n f path).length = n * n := by
  unfold augmentFlow
  rw [List.length_flatMap]
  simp only [List.length_map, List.length_range, List.map_const', List.sum_replicate,
    smul_eq_mul]

theorem flowGet_augmentFlow {n : ℕ} (f : List Bool) (path : List (ℕ × ℕ))
    {u v : ℕ} (hu : u < n) (hv : v < n) :
    flowGet n (augmentFlow n f path) u v =
      if path.any (fun e ↦ e.1 == u && e.2 == v) then
        !(flowGet n f v u)
      else if path.any (fun e ↦ e.1 == v && e.2 == u) then
        false
      else
        flowGet n f u v := by
  have hrow_get : ∀ {α : Type} (g : ℕ → ℕ → α) (m : ℕ) (d : α) (a b : ℕ),
      a < m → b < n →
      (((List.range m).flatMap fun x ↦ (List.range n).map fun y ↦ g x y)).getD (a * n + b) d =
        g a b := by
    intro α g m d a b ha hb
    induction m generalizing a with
    | zero => omega
    | succ m ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil]
      have hlen : ((List.range m).flatMap fun x ↦ (List.range n).map fun y ↦ g x y).length =
          m * n := by
        rw [List.length_flatMap]
        simp only [List.length_map, List.length_range, List.map_const', List.sum_replicate,
          smul_eq_mul]
      by_cases ham : a < m
      · have hlt : a * n + b < m * n := by nlinarith
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
          ← List.getD_eq_getElem?_getD]
        exact ih a ham
      · have hameq : a = m := by omega
        subst hameq
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen,
          Nat.add_sub_cancel_left]
        rw [List.getElem?_map, List.getElem?_range hb]
        rfl
  exact hrow_get (fun u v ↦
    if path.any (fun e ↦ e.1 == u && e.2 == v) then
      !(flowGet n f v u)
    else if path.any (fun e ↦ e.1 == v && e.2 == u) then
      false
    else
      flowGet n f u v) n false u v hu hv

theorem flowGet_replicate_false (n u v : ℕ) :
    flowGet n (List.replicate (n * n) false) u v = false := by
  unfold flowGet
  rw [List.getD_eq_getElem?_getD]
  by_cases h : u * n + v < n * n <;> simp [h]

/-- Residual walk in the effective residual graph `(resAvail I f, resWeight I f)`. -/
@[expose] def IsEffWalk (I : MinPowerKEDPInstance) (f : List Bool) :
    ℕ → ℕ → List ℕ → Prop
  | _, _, [] => False
  | u, v, [x] => u = x ∧ x = v ∧ x < I.numVerts
  | u, v, x :: y :: rest =>
      u = x ∧ x < I.numVerts ∧ resAvail I f x y = true ∧ IsEffWalk I f y v (y :: rest)

/-- Total residual weight of a walk `p` in the effective residual graph. -/
@[expose] def effWalkWeight (I : MinPowerKEDPInstance) (f : List Bool) : List ℕ → ℤ
  | [] => 0
  | [_] => 0
  | x :: y :: rest => resWeight I f x y + effWalkWeight I f (y :: rest)

theorem isEffWalk_end_lt {I : MinPowerKEDPInstance} {f : List Bool} {u v : ℕ} :
    ∀ {p : List ℕ}, IsEffWalk I f u v p → v < I.numVerts
  | [], h => h.elim
  | [_], ⟨_, rfl, hv⟩ => hv
  | _ :: _ :: _, ⟨_, _, _, hrest⟩ => isEffWalk_end_lt hrest

theorem isEffWalk_start_lt {I : MinPowerKEDPInstance} {f : List Bool} {u v : ℕ} :
    ∀ {p : List ℕ}, IsEffWalk I f u v p → u < I.numVerts
  | [], h => h.elim
  | [_], ⟨rfl, _, hu⟩ => hu
  | _ :: _ :: _, ⟨rfl, hu, _, _⟩ => hu

theorem isEffWalk_head {I : MinPowerKEDPInstance} {f : List Bool} {u v : ℕ} :
    ∀ {p : List ℕ}, IsEffWalk I f u v p → p.head? = some u
  | [], h => h.elim
  | [_], ⟨rfl, _, _⟩ => rfl
  | _ :: _ :: _, ⟨rfl, _, _, _⟩ => rfl

theorem isEffWalk_getLast {I : MinPowerKEDPInstance} {f : List Bool} {u v : ℕ} :
    ∀ {p : List ℕ}, IsEffWalk I f u v p → p.getLast? = some v
  | [], h => h.elim
  | [_], ⟨_, rfl, _⟩ => rfl
  | _ :: _ :: _, ⟨_, _, _, hrest⟩ => by
      have ih := isEffWalk_getLast hrest
      simpa using ih

theorem isEffWalk_mem_lt {I : MinPowerKEDPInstance} {f : List Bool} {u v : ℕ} :
    ∀ {p : List ℕ}, IsEffWalk I f u v p → ∀ x ∈ p, x < I.numVerts
  | [], h, _, _ => h.elim
  | [_], ⟨_, _, hx⟩, _, hmem => by
      rw [List.mem_singleton.mp hmem]; exact hx
  | _ :: _ :: _, ⟨_, hx, _, hrest⟩, z, hmem => by
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · exact hx
      · exact isEffWalk_mem_lt hrest z hmem'

theorem isEffWalk_append {I : MinPowerKEDPInstance} {f : List Bool} {u w v : ℕ} :
    ∀ {p q : List ℕ}, IsEffWalk I f u w p → IsEffWalk I f w v (w :: q) →
      IsEffWalk I f u v (p ++ q)
  | [], _, h, _ => h.elim
  | [_], _, ⟨rfl, hxw, _⟩, hq => by subst hxw; exact hq
  | _ :: _ :: _, _, ⟨rfl, hx, hxy, hrest⟩, hq =>
      ⟨rfl, hx, hxy, isEffWalk_append hrest hq⟩

theorem effWalkWeight_append {I : MinPowerKEDPInstance} {f : List Bool} {u w v : ℕ} :
    ∀ {p q : List ℕ}, IsEffWalk I f u w p → IsEffWalk I f w v (w :: q) →
      effWalkWeight I f (p ++ q) = effWalkWeight I f p + effWalkWeight I f (w :: q)
  | [], _, h, _ => h.elim
  | [_], _, ⟨rfl, hxw, _⟩, _ => by subst hxw; simp [effWalkWeight]
  | _ :: _ :: _, _, ⟨_, _, _, hrest⟩, hq => by
      have ih := effWalkWeight_append hrest hq
      simp only [List.cons_append, effWalkWeight] at ih ⊢
      linarith

theorem isEffWalk_snoc {I : MinPowerKEDPInstance} {f : List Bool} {u w v : ℕ}
    {p : List ℕ} (hp : IsEffWalk I f u w p) (hwv : resAvail I f w v = true)
    (hv : v < I.numVerts) :
    IsEffWalk I f u v (p ++ [v]) :=
  isEffWalk_append hp (show IsEffWalk I f w v [w, v] from
    ⟨rfl, isEffWalk_end_lt hp, hwv, rfl, rfl, hv⟩)

theorem effWalkWeight_snoc {I : MinPowerKEDPInstance} {f : List Bool} {u w v : ℕ}
    {p : List ℕ} (hp : IsEffWalk I f u w p) (hwv : resAvail I f w v = true)
    (hv : v < I.numVerts) :
    effWalkWeight I f (p ++ [v]) = effWalkWeight I f p + resWeight I f w v := by
  have h2 : IsEffWalk I f w v [w, v] := ⟨rfl, isEffWalk_end_lt hp, hwv, rfl, rfl, hv⟩
  rw [effWalkWeight_append hp h2]
  simp [effWalkWeight]

/-- Split an effective residual walk at an interior vertex `z`. -/
theorem isEffWalk_split_mid {I : MinPowerKEDPInstance} {f : List Bool} :
    ∀ {a b : ℕ} (L₁ L₂ : List ℕ) (z : ℕ),
      IsEffWalk I f a b (L₁ ++ z :: L₂) →
      IsEffWalk I f a z (L₁ ++ [z]) ∧ IsEffWalk I f z b (z :: L₂) ∧
      effWalkWeight I f (L₁ ++ z :: L₂) =
        effWalkWeight I f (L₁ ++ [z]) + effWalkWeight I f (z :: L₂) := by
  intro a b L₁
  induction L₁ generalizing a with
  | nil =>
    intro L₂ z hw
    have haz : a = z := (Option.some.inj (isEffWalk_head hw)).symm
    subst haz
    exact ⟨⟨rfl, rfl, isEffWalk_start_lt hw⟩, hw, by simp [effWalkWeight]⟩
  | cons c rest ihL =>
    intro L₂ z hw
    cases rest with
    | nil =>
      obtain ⟨rfl, hc, hcz, hrest⟩ := hw
      exact ⟨⟨rfl, hc, hcz, rfl, rfl, isEffWalk_start_lt hrest⟩, hrest,
        by simp [effWalkWeight]⟩
    | cons d rest' =>
      obtain ⟨rfl, hc, hcd, hrest⟩ := hw
      obtain ⟨h1, h2, h3⟩ := ihL L₂ z hrest
      refine ⟨⟨rfl, hc, hcd, h1⟩, h2, ?_⟩
      simp only [List.cons_append] at h3 ⊢
      simp only [effWalkWeight]
      linarith

/-- Split the last step off an effective residual walk of length `≥ 2`. -/
theorem isEffWalk_split_last {I : MinPowerKEDPInstance} {f : List Bool} :
    ∀ {u v : ℕ} {a b : ℕ} {rest : List ℕ},
      IsEffWalk I f u v (a :: b :: rest) →
      ∃ (pref : List ℕ) (w : ℕ),
        a :: b :: rest = pref ++ [v] ∧
        IsEffWalk I f u w pref ∧ resAvail I f w v = true ∧
        effWalkWeight I f (a :: b :: rest) = effWalkWeight I f pref + resWeight I f w v := by
  intro u v a b rest
  induction rest generalizing u a b with
  | nil =>
    rintro ⟨rfl, hu, hab, _, rfl, _⟩
    exact ⟨[u], u, rfl, ⟨rfl, rfl, hu⟩, hab, by simp [effWalkWeight]⟩
  | cons c rest' ih =>
    rintro ⟨rfl, ha, hab, hrest⟩
    obtain ⟨pref, w, heq, hpref, hav, hwt⟩ := ih hrest
    refine ⟨u :: pref, w, by simp [heq], ?_, hav, ?_⟩
    · cases pref with
      | nil => simp at heq
      | cons d pref' =>
        have hdb : d = b := (Option.some.inj (congrArg List.head? heq)).symm
        subst hdb
        exact ⟨rfl, ha, hab, hpref⟩
    · cases pref with
      | nil => simp at heq
      | cons d pref' =>
        have hdb : d = b := (Option.some.inj (congrArg List.head? heq)).symm
        subst hdb
        simp only [effWalkWeight] at hwt ⊢
        linarith

/-- Under any potential `π` with non-negative reduced effective residual costs, every effective
residual walk satisfies `effWalkWeight I f p + π u - π v ≥ 0`. -/
theorem effWalkWeight_telescoping {I : MinPowerKEDPInstance} {f : List Bool}
    (π : Fin I.numVerts → ℤ)
    (hπ : ∀ u v : Fin I.numVerts, resAvail I f u.val v.val = true →
      0 ≤ resWeight I f u.val v.val + π u - π v) :
    ∀ {u v : ℕ} {p : List ℕ} (hp : IsEffWalk I f u v p),
      0 ≤ effWalkWeight I f p + π ⟨u, isEffWalk_start_lt hp⟩ - π ⟨v, isEffWalk_end_lt hp⟩
  | _, _, [], h => h.elim
  | _, _, [_], ⟨rfl, rfl, _⟩ => by simp [effWalkWeight]
  | _, _, x :: y :: rest, ⟨rfl, hx, hxy, hrest⟩ => by
      have hy : y < I.numVerts := isEffWalk_start_lt hrest
      have h1 := hπ ⟨x, hx⟩ ⟨y, hy⟩ hxy
      have h2 := effWalkWeight_telescoping π hπ hrest
      simp only [effWalkWeight]
      linarith

/-- Cycle elimination: under non-negative reduced costs, every effective residual walk `p` can be
shortened to a `Nodup` walk of weight `≤ effWalkWeight I f p` (strictly shorter if `¬ p.Nodup`). -/
theorem exists_nodup_effWalk_le {I : MinPowerKEDPInstance} {f : List Bool}
    (π : Fin I.numVerts → ℤ)
    (hπ : ∀ u v : Fin I.numVerts, resAvail I f u.val v.val = true →
      0 ≤ resWeight I f u.val v.val + π u - π v) :
    ∀ {u v : ℕ} {p : List ℕ}, IsEffWalk I f u v p →
      ∃ q : List ℕ, IsEffWalk I f u v q ∧ q.Nodup ∧
        effWalkWeight I f q ≤ effWalkWeight I f p ∧
        q.length ≤ p.length ∧ (¬ p.Nodup → q.length < p.length) := by
  intro u v p
  induction hlen : p.length using Nat.strong_induction_on generalizing u v p with
  | ind m ih =>
    intro hp
    by_cases hnd : p.Nodup
    · exact ⟨p, hp, hnd, le_rfl, le_of_eq hlen, fun h ↦ absurd hnd h⟩
    · have hsplit : ∃ (p₁ p₂ p₃ : List ℕ) (x : ℕ), p = p₁ ++ x :: p₂ ++ x :: p₃ := by
        clear ih hlen hp
        induction p with
        | nil => exact absurd List.nodup_nil hnd
        | cons a rest ihp =>
          rw [List.nodup_cons] at hnd
          by_cases ha : a ∈ rest
          · obtain ⟨p₂, p₃, rfl⟩ := List.append_of_mem ha
            exact ⟨[], p₂, p₃, a, by simp⟩
          · obtain ⟨p₁, p₂, p₃, x, rfl⟩ := ihp (fun h ↦ hnd ⟨ha, h⟩)
            exact ⟨a :: p₁, p₂, p₃, x, by simp⟩
      obtain ⟨p₁, p₂, p₃, x, hp_eq⟩ := hsplit
      have hp' : IsEffWalk I f u v (p₁ ++ x :: (p₂ ++ x :: p₃)) := by
        simpa [hp_eq, List.append_assoc] using hp
      obtain ⟨hw1, hw23, hwt1⟩ := isEffWalk_split_mid p₁ (p₂ ++ x :: p₃) x hp'
      obtain ⟨hw2, hw3, hwt2⟩ := isEffWalk_split_mid (x :: p₂) p₃ x (by simpa using hw23)
      have hcyc : 0 ≤ effWalkWeight I f ((x :: p₂) ++ [x]) := by
        have h := effWalkWeight_telescoping π hπ hw2
        linarith
      let p' : List ℕ := p₁ ++ x :: p₃
      have hp'_walk : IsEffWalk I f u v p' := by
        simpa [p', List.append_assoc] using isEffWalk_append hw1 hw3
      have hp'_wt : effWalkWeight I f p' ≤ effWalkWeight I f p := by
        have heq1 : effWalkWeight I f p' =
            effWalkWeight I f (p₁ ++ [x]) + effWalkWeight I f (x :: p₃) := by
          simpa [p', List.append_assoc] using effWalkWeight_append hw1 hw3
        have hpeq : effWalkWeight I f p = effWalkWeight I f (p₁ ++ x :: (p₂ ++ x :: p₃)) := by
          simp [hp_eq, List.append_assoc]
        simp only [List.cons_append] at hwt1 hwt2 hpeq hcyc
        linarith
      have hp'_len : p'.length < p.length := by
        simp [p', hp_eq]
      obtain ⟨q, hq, hqnd, hqwt, hqlen, -⟩ := ih p'.length (by omega) rfl hp'_walk
      exact ⟨q, hq, hqnd, hqwt.trans hp'_wt, by omega, fun _ ↦ by omega⟩

theorem nodup_effWalk_length_le {I : MinPowerKEDPInstance} {f : List Bool} {u v : ℕ}
    {p : List ℕ} (hp : IsEffWalk I f u v p) (hnd : p.Nodup) :
    p.length ≤ I.numVerts := by
  have hsub : p.toFinset ⊆ Finset.range I.numVerts := fun x hx ↦
    Finset.mem_range.mpr (isEffWalk_mem_lt hp x (List.mem_toFinset.mp hx))
  calc p.length = p.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
    _ ≤ (Finset.range I.numVerts).card := Finset.card_le_card hsub
    _ = I.numVerts := Finset.card_range I.numVerts

/-! ### Part 4: Bellman–Ford DP and minimum-hop backtracking specifications -/

theorem foldl_relax_spec (I : MinPowerKEDPInstance) (f : List Bool)
    (prev : List (Option ℤ)) (v : ℕ) (L : List ℕ) (init : Option ℤ) :
    let res := L.foldl
      (fun best u ↦
        if resAvail I f u v then
          (prev.getD u none).elim best (fun du ↦ optMin best (some (du + resWeight I f u v)))
        else best) init
    optLe res init ∧
    (∀ u ∈ L, resAvail I f u v = true → ∀ du : ℤ, prev.getD u none = some du →
      optLe res (some (du + resWeight I f u v))) ∧
    (res = init ∨ ∃ u ∈ L, resAvail I f u v = true ∧
      ∃ du : ℤ, prev.getD u none = some du ∧ res = some (du + resWeight I f u v)) := by
  induction L generalizing init with
  | nil => exact ⟨optLe_refl _, fun _ h ↦ by simp at h, Or.inl rfl⟩
  | cons a rest ih =>
    simp only [List.foldl_cons]
    set init' :=
      if resAvail I f a v then
        (prev.getD a none).elim init (fun da ↦ optMin init (some (da + resWeight I f a v)))
      else init
    obtain ⟨h1, h2, h3⟩ := ih init'
    have hinit'_le : optLe init' init := by
      dsimp [init']
      split_ifs
      · cases prev.getD a none with
        | none => exact optLe_refl _
        | some da => exact optMin_le_left _ _
      · exact optLe_refl _
    refine ⟨optLe_trans h1 hinit'_le, fun u hu hav du hdu ↦ ?_, ?_⟩
    · rcases List.mem_cons.mp hu with rfl | hu'
      · have hstep : optLe init' (some (du + resWeight I f u v)) := by
          dsimp [init']
          simp only [hav, ↓reduceIte, hdu, Option.elim_some]
          exact optMin_le_right _ _
        exact optLe_trans h1 hstep
      · exact h2 u hu' hav du hdu
    · rcases h3 with heq | ⟨u, hu, hav, du, hdu, heq⟩
      · by_cases hav : resAvail I f a v = true
        · cases hda : prev.getD a none with
          | none =>
            have hi : init' = init := by simp only [init', hav, ↓reduceIte, hda, Option.elim_none]
            exact Or.inl (heq.trans hi)
          | some da =>
            have hi : init' = optMin init (some (da + resWeight I f a v)) := by
              simp only [init', hav, ↓reduceIte, hda, Option.elim_some]
            rcases optMin_eq_left_or_right init (some (da + resWeight I f a v)) with hL | hR
            · exact Or.inl (heq.trans (hi.trans hL))
            · exact Or.inr ⟨a, List.mem_cons_self, hav, da, hda, heq.trans (hi.trans hR)⟩
        · have hi : init' = init := by simp [init', hav]
          exact Or.inl (heq.trans hi)
      · exact Or.inr ⟨u, List.mem_cons_of_mem a hu, hav, du, hdu, heq⟩

theorem relaxVertex_spec (I : MinPowerKEDPInstance) (f : List Bool)
    (prev : List (Option ℤ)) (v : ℕ) :
    optLe (relaxVertex I f prev v) (prev.getD v none) ∧
    (∀ u < I.numVerts, resAvail I f u v = true → ∀ du : ℤ, prev.getD u none = some du →
      optLe (relaxVertex I f prev v) (some (du + resWeight I f u v))) ∧
    (relaxVertex I f prev v = prev.getD v none ∨
      ∃ u < I.numVerts, resAvail I f u v = true ∧
        ∃ du : ℤ, prev.getD u none = some du ∧
          relaxVertex I f prev v = some (du + resWeight I f u v)) := by
  obtain ⟨h1, h2, h3⟩ := foldl_relax_spec I f prev v (List.range I.numVerts) (prev.getD v none)
  refine ⟨h1, fun u hu ↦ h2 u (List.mem_range.mpr hu), ?_⟩
  rcases h3 with heq | ⟨u, hu, rest⟩
  · exact Or.inl heq
  · exact Or.inr ⟨u, List.mem_range.mp hu, rest⟩

theorem length_initLayer (n s : ℕ) : (initLayer n s).length = n := by
  simp [initLayer]

theorem mem_initLayer_iff (n s : ℕ) (x : Option ℤ) :
    x ∈ initLayer n s ↔ ∃ v < n, x = if v = s then some 0 else none := by
  unfold initLayer
  simp only [List.mem_map, List.mem_range, beq_iff_eq]
  exact ⟨fun ⟨v, hv, h⟩ ↦ ⟨v, hv, h.symm⟩, fun ⟨v, hv, h⟩ ↦ ⟨v, hv, h.symm⟩⟩

theorem initLayer_getD {n s v : ℕ} (hv : v < n) :
    (initLayer n s).getD v none = if v = s then some 0 else none := by
  unfold initLayer
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hv]
  by_cases h : v = s <;> simp [h]

theorem length_relaxLayer (I : MinPowerKEDPInstance) (f : List Bool)
    (prev : List (Option ℤ)) : (relaxLayer I f prev).length = I.numVerts := by
  simp [relaxLayer]

theorem mem_relaxLayer_iff (I : MinPowerKEDPInstance) (f : List Bool)
    (prev : List (Option ℤ)) (x : Option ℤ) :
    x ∈ relaxLayer I f prev ↔ ∃ v < I.numVerts, x = relaxVertex I f prev v := by
  unfold relaxLayer
  simp only [List.mem_map, List.mem_range]
  exact ⟨fun ⟨v, hv, h⟩ ↦ ⟨v, hv, h.symm⟩, fun ⟨v, hv, h⟩ ↦ ⟨v, hv, h.symm⟩⟩

theorem relaxLayer_getD (I : MinPowerKEDPInstance) (f : List Bool)
    (prev : List (Option ℤ)) {v : ℕ} (hv : v < I.numVerts) :
    (relaxLayer I f prev).getD v none = relaxVertex I f prev v := by
  unfold relaxLayer
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hv]
  rfl

theorem bellmanFordStep_iterate_eq (I : MinPowerKEDPInstance) (f : List Bool)
    (base : List (Option ℤ)) (r : ℕ) :
    ((bellmanFordStep I f)^[r] [base]).reverse =
      (List.range (r + 1)).map fun j ↦ (relaxLayer I f)^[j] base := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    have hhead : (((bellmanFordStep I f)^[r] [base]).headD []) = (relaxLayer I f)^[r] base := by
      have hrev := congrArg List.getLast? ih
      rw [List.getLast?_reverse, List.range_succ, List.map_append, List.map_singleton,
        List.getLast?_concat] at hrev
      rw [List.headD_eq_head?_getD, hrev]
      rfl
    change (relaxLayer I f (((bellmanFordStep I f)^[r] [base]).headD []) ::
      ((bellmanFordStep I f)^[r] [base])).reverse = _
    rw [hhead, List.reverse_cons, ih, List.range_succ (n := r + 1), List.map_append,
      List.map_singleton, Function.iterate_succ_apply']

theorem bellmanFordLayers_getD (I : MinPowerKEDPInstance) (f : List Bool)
    {j : ℕ} (hj : j < I.numVerts) :
    (bellmanFordLayers I f).getD j [] =
      (relaxLayer I f)^[j] (initLayer I.numVerts (min I.numVerts I.s)) := by
  unfold bellmanFordLayers
  rw [bellmanFordStep_iterate_eq]
  have hlen : I.numVerts - 1 + 1 = I.numVerts := by omega
  rw [hlen, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]
  rfl

/-- Bellman–Ford DP entry at hop layer `j` and vertex `v`. -/
@[expose] def dpAt (I : MinPowerKEDPInstance) (f : List Bool) (j v : ℕ) : Option ℤ :=
  ((relaxLayer I f)^[j] (initLayer I.numVerts (min I.numVerts I.s))).getD v none

theorem dpAt_eq_getD (I : MinPowerKEDPInstance) (f : List Bool) (j v : ℕ) :
    dpAt I f j v =
      ((relaxLayer I f)^[j] (initLayer I.numVerts (min I.numVerts I.s))).getD v none := by rfl

theorem dpAt_zero (I : MinPowerKEDPInstance) (f : List Bool) {v : ℕ}
    (hv : v < I.numVerts) :
    dpAt I f 0 v = if v = min I.numVerts I.s then some 0 else none := by
  simpa [dpAt] using initLayer_getD hv

theorem dpAt_succ (I : MinPowerKEDPInstance) (f : List Bool) (j : ℕ)
    {v : ℕ} (hv : v < I.numVerts) :
    dpAt I f (j + 1) v =
      relaxVertex I f ((relaxLayer I f)^[j] (initLayer I.numVerts (min I.numVerts I.s))) v := by
  simp only [dpAt, Function.iterate_succ_apply']
  exact relaxLayer_getD I f _ hv

theorem dpAt_antitone (I : MinPowerKEDPInstance) (f : List Bool)
    {j₁ j₂ v : ℕ} (hj : j₁ ≤ j₂) (hv : v < I.numVerts) :
    optLe (dpAt I f j₂ v) (dpAt I f j₁ v) := by
  induction hj with
  | refl => exact optLe_refl _
  | @step m _ ih =>
    rw [dpAt_succ I f m hv]
    exact optLe_trans (relaxVertex_spec I f _ v).1 ih

/-- Soundness of `dpAt`: every finite entry `dpAt I f j v = some d` is realized by an effective
residual walk from `s` to `v` of length `≤ j + 1`. -/
theorem dpAt_sound {I : MinPowerKEDPInstance} {f : List Bool}
    (hs : I.s < I.numVerts) :
    ∀ (j : ℕ) {v : ℕ} (_hv : v < I.numVerts) {d : ℤ},
      dpAt I f j v = some d →
      ∃ p : List ℕ, IsEffWalk I f I.s v p ∧ p.length ≤ j + 1 ∧ effWalkWeight I f p = d := by
  have hsU : min I.numVerts I.s = I.s := Nat.min_eq_right (Nat.le_of_lt hs)
  intro j
  induction j with
  | zero =>
    intro v hv d hd
    rw [dpAt_zero I f hv, hsU] at hd
    by_cases hvs : v = I.s
    · subst hvs
      simp only [↓reduceIte, Option.some.injEq] at hd
      exact ⟨[I.s], ⟨rfl, rfl, hs⟩, le_rfl, hd⟩
    · simp [hvs] at hd
  | succ j ih =>
    intro v hv d hd
    rw [dpAt_succ I f j hv] at hd
    rcases (relaxVertex_spec I f _ v).2.2 with hsame | ⟨u, hu, hav, du, hdu, heq⟩
    · obtain ⟨p, hp, hlen, hwt⟩ := ih hv (hsame.symm.trans hd)
      exact ⟨p, hp, by omega, hwt⟩
    · obtain ⟨p, hp, hlen, hwt⟩ := ih hu hdu
      refine ⟨p ++ [v], isEffWalk_snoc hp hav hv, by simp; omega, ?_⟩
      rw [effWalkWeight_snoc hp hav hv, hwt]
      exact Option.some.inj (heq.symm.trans hd)

/-- Completeness of `dpAt`: for every effective residual walk `p` from `s` to `v` of length
`≤ j + 1`, `dpAt I f j v ≤ some (effWalkWeight I f p)`. -/
theorem dpAt_complete {I : MinPowerKEDPInstance} {f : List Bool}
    (hs : I.s < I.numVerts) :
    ∀ {v : ℕ} {p : List ℕ}, IsEffWalk I f I.s v p →
      ∀ j : ℕ, p.length ≤ j + 1 →
      optLe (dpAt I f j v) (some (effWalkWeight I f p)) := by
  have hsU : min I.numVerts I.s = I.s := Nat.min_eq_right (Nat.le_of_lt hs)
  intro v p
  induction hlen : p.length using Nat.strong_induction_on generalizing v p with
  | ind m ih =>
    intro hp j hj
    cases p with
    | nil => exact hp.elim
    | cons a rest =>
      cases rest with
      | nil =>
        obtain ⟨rfl, rfl, _⟩ := hp
        have h0 : dpAt I f 0 I.s = some 0 := by rw [dpAt_zero I f hs, hsU]; simp
        have hant := dpAt_antitone I f (Nat.zero_le j) hs
        rw [h0] at hant
        simpa [effWalkWeight] using hant
      | cons b rest' =>
        obtain ⟨pref, w, heq, hpref, hav, hwt⟩ := isEffWalk_split_last hp
        have hplen : pref.length + 1 = (a :: b :: rest').length := by
          have := congrArg List.length heq; simpa using this.symm
        have hjpos : 1 ≤ j := by
          have : 1 ≤ pref.length := by
            cases pref with
            | nil => exact hpref.elim
            | cons _ _ => simp
          omega
        obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
        have hprev := ih pref.length (by omega) rfl hpref j' (by omega)
        cases hdw : dpAt I f j' w with
        | none =>
          rw [hdw] at hprev
          exact hprev.elim
        | some dw =>
          rw [hdw] at hprev
          have hstep := (relaxVertex_spec I f _ v).2.1 w (isEffWalk_end_lt hpref) hav dw hdw
          rw [← dpAt_succ I f j' (isEffWalk_end_lt hp)] at hstep
          have hle : optLe (some (dw + resWeight I f w v))
              (some (effWalkWeight I f (a :: b :: rest'))) := by
            simp only [optLe] at hprev ⊢
            linarith
          exact optLe_trans hstep hle

/-- Exact backtracking invariant: starting from `(j, cur)` where `dpAt I f j cur = some dCur`
and no earlier layer `j' < j` achieves `≤ dCur`, iterating `backtrackStep` `j` times produces an
effective residual walk `p` from `s` to `cur` of length `j + 1` and exact weight `dCur` whose
consecutive pairs equal the extracted arc list. -/
theorem backtrack_spec {I : MinPowerKEDPInstance} {f : List Bool}
    (hs : I.s < I.numVerts) :
    ∀ (j cur : ℕ) (dCur : ℤ) (acc : List (ℕ × ℕ)),
      j < I.numVerts → cur < I.numVerts →
      dpAt I f j cur = some dCur →
      (∀ j' < j, ∀ d', dpAt I f j' cur = some d' → dCur < d') →
      ∃ p : List ℕ, IsEffWalk I f I.s cur p ∧ p.length = j + 1 ∧
        effWalkWeight I f p = dCur ∧
        ((backtrackStep I f (bellmanFordLayers I f))^[j] ((j, cur), acc)).2 =
          p.zip p.tail ++ acc := by
  have hsU : min I.numVerts I.s = I.s := Nat.min_eq_right (Nat.le_of_lt hs)
  intro j
  induction j with
  | zero =>
    intro cur dCur acc _ hcur hdp _
    rw [dpAt_zero I f hcur, hsU] at hdp
    by_cases hcs : cur = I.s
    · subst hcs
      simp only [↓reduceIte, Option.some.injEq] at hdp
      exact ⟨[I.s], ⟨rfl, rfl, hs⟩, rfl, hdp, by simp⟩
    · simp [hcs] at hdp
  | succ j ih =>
    intro cur dCur acc hj hcur hdp hmin
    rw [Function.iterate_succ_apply]
    have hlay_j : (bellmanFordLayers I f).getD (j + 1) [] =
        (relaxLayer I f)^[j + 1] (initLayer I.numVerts (min I.numVerts I.s)) :=
      bellmanFordLayers_getD I f hj
    have hlay_jm : (bellmanFordLayers I f).getD j [] =
        (relaxLayer I f)^[j] (initLayer I.numVerts (min I.numVerts I.s)) :=
      bellmanFordLayers_getD I f (by omega)
    have hne_prev : dpAt I f (j + 1) cur ≠ dpAt I f j cur := by
      intro heq
      have h1 := hmin j (Nat.lt_succ_self j) dCur (heq.symm.trans hdp)
      omega
    have hdp' := hdp
    rw [dpAt_succ I f j hcur] at hdp'
    have hex : ∃ u < I.numVerts, resAvail I f u cur = true ∧
        ∃ du : ℤ, dpAt I f j u = some du ∧ du + resWeight I f u cur = dCur := by
      rcases (relaxVertex_spec I f _ cur).2.2 with hsame | ⟨u, hu, hav, du, hdu, heq⟩
      · exact absurd (by rw [dpAt_succ I f j hcur]; exact hsame) hne_prev
      · exact ⟨u, hu, hav, du, hdu, Option.some.inj (heq.symm.trans hdp')⟩
    set predFn : ℕ → Bool := fun u ↦
      resAvail I f u cur &&
        (((relaxLayer I f)^[j] (initLayer I.numVerts (min I.numVerts I.s))).getD u none).elim false
          (fun du ↦ decide (du + resWeight I f u cur = dCur))
    have hex_find : ∃ u ∈ List.range I.numVerts, predFn u = true := by
      obtain ⟨u, hu, hav, du, hdu, heq⟩ := hex
      refine ⟨u, List.mem_range.mpr hu, ?_⟩
      dsimp only [predFn]
      rw [hav, Bool.true_and]
      unfold dpAt at hdu
      rw [hdu]
      simpa using heq
    obtain ⟨u, hfind⟩ : ∃ u, (List.range I.numVerts).find? predFn = some u := by
      cases hf : (List.range I.numVerts).find? predFn with
      | none =>
        obtain ⟨u, hu, hpu⟩ := hex_find
        exact absurd (List.find?_eq_none.mp hf u hu) (by simp [hpu])
      | some u => exact ⟨u, rfl⟩
    have hu_lt : u < I.numVerts := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
    have hu_pred : predFn u = true := List.find?_some hfind
    simp only [predFn, Bool.and_eq_true] at hu_pred
    obtain ⟨hu_av, hu_match⟩ := hu_pred
    cases hdu : dpAt I f j u with
    | none =>
      simp only [dpAt] at hdu; rw [hdu] at hu_match; simp at hu_match
    | some du =>
      have hdu_eq : du + resWeight I f u cur = dCur := by
        simp only [dpAt] at hdu; rw [hdu] at hu_match
        exact of_decide_eq_true hu_match
      have hu_min : ∀ j' < j, ∀ du', dpAt I f j' u = some du' → du < du' := by
        intro j' hj' du' hdu'
        by_contra hle
        push Not at hle
        have hstep := (relaxVertex_spec I f _ cur).2.1 u hu_lt hu_av du' hdu'
        rw [← dpAt_succ I f j' hcur] at hstep
        cases hnext : dpAt I f (j' + 1) cur with
        | none => rw [hnext] at hstep; exact hstep.elim
        | some dnext =>
          rw [hnext] at hstep
          have hlt := hmin (j' + 1) (by omega) dnext hnext
          simp only [optLe] at hstep
          linarith
      have hstep_eq : backtrackStep I f (bellmanFordLayers I f) ((j + 1, cur), acc) =
          ((j, u), (u, cur) :: acc) := by
        unfold backtrackStep findPred
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, beq_iff_eq, ↓reduceIte,
          hlay_j, hlay_jm, Nat.add_sub_cancel]
        change (dpAt I f (j + 1) cur).elim ((j + 1, cur), acc) (fun dCur ↦
          let u' := ((List.range I.numVerts).find? fun x ↦
            resAvail I f x cur &&
              (((relaxLayer I f)^[j]
                (initLayer I.numVerts (min I.numVerts I.s))).getD x none).elim false
                (fun du ↦ decide (du + resWeight I f x cur = dCur))).getD 0
          ((j, u'), (u', cur) :: acc)) = _
        rw [hdp]
        change ((j, ((List.range I.numVerts).find? predFn).getD 0),
          (((List.range I.numVerts).find? predFn).getD 0, cur) :: acc) = _
        rw [hfind]
        rfl
      rw [hstep_eq]
      obtain ⟨p, hp, hplen, hpwt, hpzip⟩ := ih u du ((u, cur) :: acc) (by omega) hu_lt hdu hu_min
      refine ⟨p ++ [cur], isEffWalk_snoc hp hu_av hcur, by simp [hplen], ?_, ?_⟩
      · rw [effWalkWeight_snoc hp hu_av hcur, hpwt, hdu_eq]
      · rw [hpzip]
        have hzip_snoc : ∀ {a b : ℕ} (q : List ℕ) (c : ℕ),
            IsEffWalk I f a b q →
            (q ++ [c]).zip (q ++ [c]).tail = q.zip q.tail ++ [(b, c)] := by
          intro a b q c
          induction q generalizing a with
          | nil => intro h; exact h.elim
          | cons x rest ihq =>
            cases rest with
            | nil => rintro ⟨_, rfl, _⟩; simp
            | cons y rest' =>
              rintro ⟨_, _, _, hrest⟩
              have h1 := ihq hrest
              simp only [List.cons_append, List.tail_cons, List.zip_cons_cons] at h1 ⊢
              rw [h1]
        rw [hzip_snoc p cur hp, List.append_assoc, List.singleton_append]

theorem findPred_le_numVerts (I : MinPowerKEDPInstance) (f : List Bool)
    (prevLayer : List (Option ℤ)) (cur : ℕ) (dCur : ℤ) :
    findPred I f prevLayer cur dCur ≤ I.numVerts := by
  unfold findPred
  cases hf : (List.range I.numVerts).find? _ with
  | none => simp
  | some u =>
    have hu : u < I.numVerts := List.mem_range.mp (List.mem_of_find?_eq_some hf)
    simp only [Option.getD_some]
    omega

theorem backtrackStep_iter_bound (I : MinPowerKEDPInstance) (f : List Bool)
    (layers : List (List (Option ℤ))) (j0 tU : ℕ) (hj0 : j0 ≤ I.numVerts) (htU : tU ≤ I.numVerts) :
    ∀ i : ℕ,
      let st := (backtrackStep I f layers)^[i] ((j0, tU), [])
      st.1.1 ≤ I.numVerts ∧ st.1.2 ≤ I.numVerts ∧ st.2.length ≤ i ∧
        ∀ e ∈ st.2, e.1 ≤ I.numVerts ∧ e.2 ≤ I.numVerts := by
  intro i
  induction i with
  | zero => exact ⟨hj0, htU, le_rfl, fun _ h ↦ by simp at h⟩
  | succ i ih =>
    obtain ⟨hj, hc, hlen, hmem⟩ := ih
    rw [Function.iterate_succ_apply']
    set st := (backtrackStep I f layers)^[i] ((j0, tU), [])
    unfold backtrackStep
    by_cases h0 : (st.1.1 == 0) = true
    · simp only [h0, ↓reduceIte]
      exact ⟨hj, hc, by omega, hmem⟩
    · simp only [h0, Bool.false_eq_true, ↓reduceIte]
      cases (layers.getD st.1.1 []).getD st.1.2 none with
      | none =>
        dsimp only [Option.elim_none]
        exact ⟨hj, hc, by omega, hmem⟩
      | some dCur =>
        dsimp only [Option.elim_some]
        have hu := findPred_le_numVerts I f (layers.getD (st.1.1 - 1) []) st.1.2 dCur
        refine ⟨by omega, hu, by simp; omega, fun e he ↦ ?_⟩
        rcases List.mem_cons.mp he with rfl | he'
        · exact ⟨hu, hc⟩
        · exact hmem e he'

theorem length_sspAugmentStep (I : MinPowerKEDPInstance) (f : List Bool)
    (hf : f.length = I.numVerts * I.numVerts) :
    (sspAugmentStep I f).length = I.numVerts * I.numVerts := by
  unfold sspAugmentStep
  dsimp only
  cases ((bellmanFordLayers I f).getD (I.numVerts - 1) []).getD (min I.numVerts I.t) none with
  | none => exact hf
  | some dStar => exact length_augmentFlow I.numVerts f _

end Papers.arxiv_2208_09373
