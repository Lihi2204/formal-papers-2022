module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iiro Kumpulainen, Nikolaj Tatti, "Dense
   subgraphs induced by edge labels", arXiv:2210.10583, https://arxiv.org/abs/2210.10583.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_10583.GreedyAnd
public import Papers.arxiv_2210_10583.DynamicHull
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Disjunctive Greedy Algorithm Using Dynamic Convex Hull (`GreedyOr`, `arXiv:2210.10583`)

This module implements and verifies **Algorithm 2 (`GreedyOr`, `main.tex:415-452`)** and
**Theorem 5 (`main.tex:564-573`)** of Kumpulainen and Tatti (2022) wired directly to the
Overmars–van Leeuwen dynamic lower-right convex hull (`DynamicHull`):

* At step 1 (`m = 0, n = 0`), selects an exact maximizer `k₀` of `m_ℓ / n_ℓ` in `O(|L|)` time
  (returning `∅` immediately when the graph has no edges, since every label set has density `0`).
* At every subsequent step (`n > 0`), queries `DynamicHull.queryBest m n` in `O(log |L|)` time to
  find an exact maximizer of `(m + m_ℓ) / (n + n_ℓ)` over all remaining labels `ℓ ∈ L \ A`, then
  updates affected counters and dynamic-hull points in `O(log² |L|)` per `(edge, label)` or
  `(vertex, label)` event.
* Proves exact per-step greedy optimality, density at least `∅` and every singleton `{ℓ}`,
  unconditional `O((p + |L|) log²(|L| + 1) + |V| + |E|)` running time (`greedyOr_spec`), and
  **Theorem 5**: `O(p log²(|L| + 1) + |V| + |E|)` under active labels `|L| ≤ p`
  (`greedyOr_time_of_activeLabels`).
-/

public section

namespace Papers.arxiv_2210_10583

section DisjunctiveGreedy

variable {V L : Type*} [Fintype V] [LinearOrder V] [Fintype L] [LinearOrder L]

/-- Map a label `ℓ` with additional counts `(mCnt, nCnt)` to its point `(mCnt, nCnt, ℓ)` in the
dynamic lower-right convex hull (`main.tex:460`). -/
@[expose] def labelHullPoint (mCnt nCnt : ℕ) (ℓ : L) : HullPoint L :=
  ⟨(mCnt : ℚ), (nCnt : ℚ), ℓ⟩

/-- Helper: `log₂ (n + 2) ≤ log₂ (n + 1) + 1` for all `n : ℕ`. -/
private lemma log2_add_two_le (n : ℕ) : Nat.log 2 (n + 2) ≤ Nat.log 2 (n + 1) + 1 := by
  cases n with
  | zero => decide
  | succ k =>
    have hle : k + 3 ≤ (k + 2) * 2 := by omega
    calc Nat.log 2 (k + 3)
        ≤ Nat.log 2 ((k + 2) * 2) := Nat.log_mono_right hle
      _ = Nat.log 2 (k + 2) + 1 := Nat.log_mul_base (by decide) (by omega)

/-- Helper: `(log₂ (n + 2) + 1)^2 ≤ 4 * (log₂ (n + 1) + 1)^2`. -/
private lemma log2_add_two_sq_le (n : ℕ) :
    (Nat.log 2 (n + 2) + 1) ^ 2 ≤ 4 * (Nat.log 2 (n + 1) + 1) ^ 2 := by
  have h := log2_add_two_le n
  have h1 : Nat.log 2 (n + 2) + 1 ≤ 2 * (Nat.log 2 (n + 1) + 1) := by omega
  calc (Nat.log 2 (n + 2) + 1) ^ 2
      ≤ (2 * (Nat.log 2 (n + 1) + 1)) ^ 2 := Nat.pow_le_pow_left h1 2
    _ = 4 * (Nat.log 2 (n + 1) + 1) ^ 2 := by ring

omit [Fintype L] in
/-- Helper: image update for `DynamicHull.points.toFinset` when one label's point changes. -/
private lemma image_hullPoint_update (remL : Finset L) (f g : L → ℕ × ℕ) (ℓ : L)
    (hℓ : ℓ ∈ remL) (hother : ∀ k ∈ remL, k ≠ ℓ → g k = f k) :
    Insert.insert (labelHullPoint (g ℓ).1 (g ℓ).2 ℓ)
        ((remL.image fun k ↦ labelHullPoint (f k).1 (f k).2 k).erase
          (labelHullPoint (f ℓ).1 (f ℓ).2 ℓ)) =
      remL.image fun k ↦ labelHullPoint (g k).1 (g k).2 k := by
  ext x
  simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_image]
  constructor
  · rintro (rfl | ⟨hne, k, hk, rfl⟩)
    · exact ⟨ℓ, hℓ, rfl⟩
    · have hk_ne : k ≠ ℓ := fun heq ↦ hne (by subst heq; rfl)
      exact ⟨k, hk, by rw [hother k hk hk_ne]⟩
  · rintro ⟨k, hk, rfl⟩
    by_cases hkl : k = ℓ
    · subst hkl; exact Or.inl rfl
    · right
      refine ⟨fun heq ↦ hkl (congrArg HullPoint.tag heq), k, hk, ?_⟩
      rw [hother k hk hkl]

/-- Build an initial `DynamicHull` from a list of labels. -/
@[expose] def buildDynamicHull (mCnt nCnt : L → ℕ) : List L → DynamicHull L × ℕ
  | [] => (.empty, 0)
  | ℓ :: ls =>
      let res := buildDynamicHull mCnt nCnt ls
      let ins := DynamicHull.insert (labelHullPoint (mCnt ℓ) (nCnt ℓ) ℓ) res.1
      (ins.1, res.2 + ins.2 + 1)

/-- Contract of `buildDynamicHull`. -/
theorem buildDynamicHull_spec (mCnt nCnt : L → ℕ) (ls : List L) :
    let res := buildDynamicHull mCnt nCnt ls
    let C := 400 * (Nat.log 2 (Fintype.card L + 2) + 1) ^ 2 + 1
    res.1.Valid ∧
      res.1.points.toFinset = ls.toFinset.image (fun ℓ ↦ labelHullPoint (mCnt ℓ) (nCnt ℓ) ℓ) ∧
      res.2 ≤ ls.length * C := by
  induction ls with
  | nil =>
    exact ⟨DynamicHull.valid_empty, by simp [buildDynamicHull, DynamicHull.points_empty],
      by simp [buildDynamicHull]⟩
  | cons ℓ ls ih =>
    obtain ⟨hV, hPts, hVis⟩ := ih
    dsimp only [buildDynamicHull]
    obtain ⟨hV', hPts', _, hIns⟩ :=
      DynamicHull.insert_spec (labelHullPoint (mCnt ℓ) (nCnt ℓ) ℓ) hV
    have hEl' : (DynamicHull.insert (labelHullPoint (mCnt ℓ) (nCnt ℓ) ℓ)
        (buildDynamicHull mCnt nCnt ls).1).1.points.toFinset =
        (ℓ :: ls).toFinset.image (fun x ↦ labelHullPoint (mCnt x) (nCnt x) x) := by
      rw [hPts', hPts, List.toFinset_cons, Finset.image_insert]
    have hsz : (buildDynamicHull mCnt nCnt ls).1.size ≤ Fintype.card L := by
      rw [hV.size_eq_card_toFinset, hPts]
      exact (Finset.card_image_le).trans (Finset.card_le_univ _)
    have hlog : Nat.log 2 ((buildDynamicHull mCnt nCnt ls).1.size + 2) ≤
        Nat.log 2 (Fintype.card L + 2) := Nat.log_mono_right (by omega)
    have hsq : (Nat.log 2 ((buildDynamicHull mCnt nCnt ls).1.size + 2) + 1) ^ 2 ≤
        (Nat.log 2 (Fintype.card L + 2) + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    refine ⟨hV', hEl', ?_⟩
    simp only [List.length_cons]
    set C := 400 * (Nat.log 2 (Fintype.card L + 2) + 1) ^ 2 + 1
    have hmul : (ls.length + 1) * C = ls.length * C + C := Nat.succ_mul _ _
    omega

/-- Linear scan over a list of labels returning a label maximizing `f : L → ℚ`. -/
@[expose] def argmaxList (f : L → ℚ) : List L → Option L
  | [] => none
  | ℓ :: ls =>
      match argmaxList f ls with
      | none => some ℓ
      | some best => if f best < f ℓ then some ℓ else some best

omit [Fintype L] [LinearOrder L] in
/-- Specification of `argmaxList`: on a nonempty list, returns `some k` with `k ∈ ls` maximizing
`f` over all `ℓ ∈ ls`. -/
private lemma argmaxList_spec (f : L → ℚ) (ls : List L) (hne : ls ≠ []) :
    ∃ k ∈ ls, argmaxList f ls = some k ∧ ∀ ℓ ∈ ls, f ℓ ≤ f k := by
  induction ls with
  | nil => exact absurd rfl hne
  | cons a rest ih =>
    cases rest with
    | nil =>
      exact ⟨a, List.mem_cons_self .., by simp [argmaxList],
        fun ℓ hℓ ↦ by simp only [List.mem_singleton] at hℓ; subst hℓ; exact le_rfl⟩
    | cons b bs =>
      obtain ⟨k, hk_mem, hk_eq, hk_max⟩ := ih (List.cons_ne_nil b bs)
      have hstep : argmaxList f (a :: b :: bs) =
          match argmaxList f (b :: bs) with
          | none => some a
          | some best => if f best < f a then some a else some best := rfl
      rw [hstep, hk_eq]
      dsimp only
      split_ifs with hlt
      · refine ⟨a, List.mem_cons_self .., rfl, fun ℓ hℓ ↦ ?_⟩
        rcases List.mem_cons.mp hℓ with rfl | hrest
        · exact le_rfl
        · exact (hk_max ℓ hrest).trans (le_of_lt hlt)
      · refine ⟨k, List.mem_cons_of_mem _ hk_mem, rfl, fun ℓ hℓ ↦ ?_⟩
        rcases List.mem_cons.mp hℓ with rfl | hrest
        · exact le_of_not_gt hlt
        · exact hk_max ℓ hrest

/-- Execution state of Algorithm 2 (`GreedyOr`, `main.tex:415-452`). -/
structure DisjState (V L : Type*) where
  /-- Current label prefix `A_i`. -/
  A : Finset L
  /-- Remaining candidate labels `L \ A_i`. -/
  remLabels : Finset L
  /-- Remaining uncovered edges `E \ E_OR(A_i)`. -/
  remEdges : List (V × V)
  /-- Already covered vertices `V_OR(A_i)`. -/
  visVerts : Finset V
  /-- Current covered edge count `m = |E_OR(A_i)|`. -/
  m : ℕ
  /-- Current covered vertex count `n = |V_OR(A_i)|`. -/
  n : ℕ
  /-- Additional edge count `m_ℓ = |E(ℓ) \ E_OR(A_i)|`. -/
  mCnt : L → ℕ
  /-- Additional vertex count `n_ℓ = |V(ℓ) \ V_OR(A_i)|`. -/
  nCnt : L → ℕ
  /-- Overmars–van Leeuwen dynamic lower-right convex hull storing `(m_ℓ, n_ℓ, ℓ)` for
  all `ℓ ∈ remLabels`. -/
  hull : DynamicHull L
  /-- Best prefix seen among `A_0, ..., A_i`. -/
  bestA : Finset L
  /-- Density of `bestA`. -/
  bestScore : ℚ
  /-- Accumulated elementary work counter. -/
  work : ℕ

/-- Decrement `mCnt ℓ` by `1` and update `DynamicHull` if `ℓ ∈ remLabels`. -/
@[expose] def disjDecM (st : DisjState V L) (ℓ : L) : DisjState V L :=
  let oldP := labelHullPoint (st.mCnt ℓ) (st.nCnt ℓ) ℓ
  let m' := st.mCnt ℓ - 1
  let newP := labelHullPoint m' (st.nCnt ℓ) ℓ
  let mCnt' := Function.update st.mCnt ℓ m'
  if ℓ ∈ st.remLabels then
    let upd := DynamicHull.update oldP newP st.hull
    { st with mCnt := mCnt', hull := upd.1, work := st.work + upd.2 + 1 }
  else
    { st with mCnt := mCnt', work := st.work + 1 }

/-- Decrement `nCnt ℓ` by `1` and update `DynamicHull` if `ℓ ∈ remLabels`. -/
@[expose] def disjDecN (st : DisjState V L) (ℓ : L) : DisjState V L :=
  let oldP := labelHullPoint (st.mCnt ℓ) (st.nCnt ℓ) ℓ
  let n' := st.nCnt ℓ - 1
  let newP := labelHullPoint (st.mCnt ℓ) n' ℓ
  let nCnt' := Function.update st.nCnt ℓ n'
  if ℓ ∈ st.remLabels then
    let upd := DynamicHull.update oldP newP st.hull
    { st with nCnt := nCnt', hull := upd.1, work := st.work + upd.2 + 1 }
  else
    { st with nCnt := nCnt', work := st.work + 1 }

/-- Mark vertex `v` as visited (`r_v ← 1`), incrementing `n` and decrementing `n_ℓ` for all
`ℓ ∈ S_v` (`main.tex:437-445`). -/
@[expose] def disjVisitVertex (G : EdgeLabeledGraph V L) [DecidableRel G.graph.Adj]
    (st : DisjState V L) (v : V) : DisjState V L :=
  if v ∈ st.visVerts then
    { st with work := st.work + 1 }
  else
    let ls := (G.incidentLabels v).sort (· ≤ ·)
    let st' := ls.foldl disjDecN st
    { st' with visVerts := insert v st'.visVerts, n := st'.n + 1, work := st'.work + 1 }

/-- Process one newly covered edge `e = (u, v)` (`main.tex:431-449`). -/
@[expose] def disjAddEdge (G : EdgeLabeledGraph V L) [DecidableRel G.graph.Adj]
    (st : DisjState V L) (e : V × V) : DisjState V L :=
  let ls := (G.lab s(e.1, e.2)).sort (· ≤ ·)
  let st1 := ls.foldl disjDecM st
  let st2 := { st1 with m := st1.m + 1, work := st1.work + 1 }
  let st3 := disjVisitVertex G st2 e.1
  disjVisitVertex G st3 e.2

/-- Apply the selection of label `k` (erasing `k`'s hull point and adding newly covered edges of
`k`) to `st`, charging `extraWork` for the query step that selected `k`. -/
@[expose] def disjSelectLabel (G : EdgeLabeledGraph V L) [DecidableRel G.graph.Adj]
    (st : DisjState V L) (k : L) (extraWork : ℕ) : DisjState V L :=
  let oldP := labelHullPoint (st.mCnt k) (st.nCnt k) k
  let er := DynamicHull.erase oldP st.hull
  let A' := insert k st.A
  let remL' := st.remLabels.erase k
  let newScore := ratDensity (st.m + st.mCnt k) (st.n + st.nCnt k)
  let add := st.remEdges.filter fun e ↦ decide (k ∈ G.lab s(e.1, e.2))
  let keep := st.remEdges.filter fun e ↦ decide (k ∉ G.lab s(e.1, e.2))
  let st0 : DisjState V L :=
    { st with
        A := A', remLabels := remL', remEdges := keep, hull := er.1,
        bestA := if st.bestScore < newScore then A' else st.bestA,
        bestScore := max st.bestScore newScore,
        work := st.work + extraWork + er.2 + 1 }
  add.foldl (disjAddEdge G) st0

/-- One iteration of Algorithm 2 (`GreedyOr`, `main.tex:427-450`) when `n > 0`, querying the
Overmars–van Leeuwen dynamic lower-right convex hull in `O(log |L|)` time. -/
@[expose] def disjStep (G : EdgeLabeledGraph V L) [DecidableRel G.graph.Adj]
    (st : DisjState V L) : DisjState V L :=
  let q := DynamicHull.queryBest (st.m : ℚ) (st.n : ℚ) st.hull
  match q.1 with
  | none => { st with work := st.work + q.2 + 1 }
  | some pStar => disjSelectLabel G st pStar.tag q.2

/-- Initial state of `GreedyOr` (`main.tex:419-426`). -/
@[expose] def disjInit (G : EdgeLabeledGraph V L) [DecidableRel G.graph.Adj] : DisjState V L :=
  let edges := G.sortedEdges
  let mCnt : L → ℕ := fun ℓ ↦ (G.edgesOfLabel ℓ).card
  let nCnt : L → ℕ := fun ℓ ↦ (G.verticesOfLabel ℓ).card
  let allL := (Finset.univ : Finset L).sort (· ≤ ·)
  let initHull := buildDynamicHull mCnt nCnt allL
  { A := ∅, remLabels := Finset.univ, remEdges := edges, visVerts := ∅,
    m := 0, n := 0, mCnt := mCnt, nCnt := nCnt, hull := initHull.1,
    bestA := ∅, bestScore := 0,
    work := Fintype.card V + edges.length + Fintype.card L + initHull.2 }

/-- Run `steps` iterations of `disjStep`. -/
@[expose] def disjLoop (G : EdgeLabeledGraph V L) [DecidableRel G.graph.Adj] :
    ℕ → DisjState V L → DisjState V L
  | 0, st => st
  | n + 1, st => disjLoop G n (disjStep G st)

/-- **Algorithm 2 (`GreedyOr`, `main.tex:415-452`)**: executable disjunctive greedy search for `LD`
using the Overmars–van Leeuwen dynamic lower-right convex hull (`DynamicHull`), returning the best
prefix label set `A_i` and its total work count. -/
@[expose] def greedyOr (G : EdgeLabeledGraph V L) [DecidableRel G.graph.Adj] : Finset L × ℕ :=
  let st0 := disjInit G
  let allL := (Finset.univ : Finset L).sort (· ≤ ·)
  let f0 : L → ℚ := fun ℓ ↦ ratDensity (st0.mCnt ℓ) (st0.nCnt ℓ)
  match argmaxList f0 allL with
  | none => (st0.bestA, st0.work + 1)
  | some k0 =>
      if st0.mCnt k0 = 0 then
        -- Every label induces `0` edges, so `∅` is already globally optimal (density `0`).
        (st0.bestA, st0.work + allL.length + 1)
      else
        let st1 := disjSelectLabel G st0 k0 allL.length
        let fin := disjLoop G (Fintype.card L - 1) st1
        (fin.bestA, fin.work)

/-! ### Invariants and Verification of `GreedyOr` -/

/-- Micro-step invariant for `DisjState` tracking covered edges `E_cov`. -/
private def DisjMicroInv (G : EdgeLabeledGraph V L) [DecidableRel G.graph.Adj]
    (E_cov : Finset (Sym2 V)) (st : DisjState V L) : Prop :=
  E_cov ⊆ G.graph.edgeFinset ∧
  st.m = E_cov.card ∧
  st.visVerts = incidentVertices E_cov ∧
  st.n = st.visVerts.card ∧
  (∀ ℓ, st.mCnt ℓ = (G.edgesOfLabel ℓ \ E_cov).card) ∧
  (∀ ℓ, st.nCnt ℓ = (G.verticesOfLabel ℓ \ st.visVerts).card) ∧
  st.hull.Valid ∧
  st.hull.points.toFinset =
    st.remLabels.image (fun ℓ ↦ labelHullPoint (st.mCnt ℓ) (st.nCnt ℓ) ℓ)

/-- Outer-loop invariant for `DisjState`. -/
private def DisjInv (G : EdgeLabeledGraph V L) [DecidableRel G.graph.Adj]
    (st : DisjState V L) : Prop :=
  let B := 800 * (Nat.log 2 (Fintype.card L + 2) + 1) ^ 2 + 1
  st.remLabels = Finset.univ \ st.A ∧
  (∀ p ∈ st.remEdges, p.1 < p.2 ∧ G.graph.Adj p.1 p.2) ∧
  (st.remEdges.map fun p ↦ s(p.1, p.2)).Nodup ∧
  edgeListSet st.remEdges = G.graph.edgeFinset \ G.inducedEdges indOr st.A ∧
  DisjMicroInv G (G.inducedEdges indOr st.A) st ∧
  st.bestScore = ratDensity (G.inducedEdges indOr st.bestA).card
    (G.inducedVertices indOr st.bestA).card ∧
  0 ≤ st.bestScore ∧
  ratDensity (G.inducedEdges indOr st.A).card (G.inducedVertices indOr st.A).card ≤ st.bestScore ∧
  st.work ≤ Fintype.card V + G.graph.edgeFinset.card +
    Fintype.card L * (B + 2) +
    (B + 2 * Nat.log 2 (Fintype.card L + 2) + 1) * st.A.card +
    3 * (G.inducedEdges indOr st.A).card +
    B * (∑ e ∈ G.inducedEdges indOr st.A, (G.lab e).card) +
    B * (∑ v ∈ st.visVerts, (G.incidentLabels v).card)

/-- `disjVisitVertex` preserves the `nCnt`/`DynamicHull` invariants and visits `S_v` only on a
newly visited vertex `v`. -/
private lemma disjVisitVertex_spec (G : EdgeLabeledGraph V L) [DecidableRel G.graph.Adj]
    {st : DisjState V L} (v : V)
    (hV : st.hull.Valid)
    (hPts : st.hull.points.toFinset =
      st.remLabels.image (fun ℓ ↦ labelHullPoint (st.mCnt ℓ) (st.nCnt ℓ) ℓ))
    (hn : st.n = st.visVerts.card)
    (hnCnt : ∀ ℓ, st.nCnt ℓ = (G.verticesOfLabel ℓ \ st.visVerts).card) :
    let st' := disjVisitVertex G st v
    let B := 800 * (Nat.log 2 (Fintype.card L + 2) + 1) ^ 2 + 1
    st'.A = st.A ∧ st'.remLabels = st.remLabels ∧ st'.remEdges = st.remEdges ∧
      st'.m = st.m ∧ st'.mCnt = st.mCnt ∧ st'.bestA = st.bestA ∧ st'.bestScore = st.bestScore ∧
      st'.visVerts = insert v st.visVerts ∧
      st'.n = st'.visVerts.card ∧
      (∀ ℓ, st'.nCnt ℓ = (G.verticesOfLabel ℓ \ st'.visVerts).card) ∧
      st'.hull.Valid ∧
      st'.hull.points.toFinset =
        st'.remLabels.image (fun ℓ ↦ labelHullPoint (st'.mCnt ℓ) (st'.nCnt ℓ) ℓ) ∧
      st'.work ≤ st.work + 1 + (if v ∈ st.visVerts then 0 else B * (G.incidentLabels v).card) := by
  set B := 800 * (Nat.log 2 (Fintype.card L + 2) + 1) ^ 2 + 1
  unfold disjVisitVertex
  split_ifs with hv
  · refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, (Finset.insert_eq_of_mem hv).symm,
      hn, hnCnt, hV, hPts, by dsimp only; omega⟩
  · have hfold : ∀ (ls : List L) (done : Finset L) (cur : DisjState V L),
        ls.Nodup →
        (∀ ℓ ∈ ls, ℓ ∈ G.incidentLabels v) →
        (∀ ℓ ∈ ls, ℓ ∉ done) →
        cur.A = st.A → cur.remLabels = st.remLabels → cur.remEdges = st.remEdges →
        cur.visVerts = st.visVerts → cur.m = st.m → cur.n = st.n → cur.mCnt = st.mCnt →
        cur.bestA = st.bestA → cur.bestScore = st.bestScore →
        (∀ ℓ, cur.nCnt ℓ =
          (G.verticesOfLabel ℓ \ (if ℓ ∈ done then insert v st.visVerts else st.visVerts)).card) →
        cur.hull.Valid →
        cur.hull.points.toFinset =
          cur.remLabels.image (fun ℓ ↦ labelHullPoint (cur.mCnt ℓ) (cur.nCnt ℓ) ℓ) →
        let res := ls.foldl disjDecN cur
        res.A = st.A ∧ res.remLabels = st.remLabels ∧ res.remEdges = st.remEdges ∧
          res.visVerts = st.visVerts ∧ res.m = st.m ∧ res.n = st.n ∧ res.mCnt = st.mCnt ∧
          res.bestA = st.bestA ∧ res.bestScore = st.bestScore ∧
          (∀ ℓ, res.nCnt ℓ = (G.verticesOfLabel ℓ \
            (if ℓ ∈ done ∪ ls.toFinset then insert v st.visVerts else st.visVerts)).card) ∧
          res.hull.Valid ∧
          res.hull.points.toFinset =
            res.remLabels.image (fun ℓ ↦ labelHullPoint (res.mCnt ℓ) (res.nCnt ℓ) ℓ) ∧
          res.work ≤ cur.work + B * ls.length := by
      intro ls
      induction ls with
      | nil =>
        intro done cur _ _ _ hA hR hE hVis hm' hn' hmC hBA hBS hnC hV' hEl'
        dsimp only [List.foldl_nil]
        refine ⟨hA, hR, hE, hVis, hm', hn', hmC, hBA, hBS, ?_, hV', hEl', by simp⟩
        intro ℓ; simpa using hnC ℓ
      | cons ℓ rest ih =>
        intro done cur hnd hinc hnot hA hR hE hVis hm' hn' hmC hBA hBS hnC hV' hEl'
        obtain ⟨hℓ_not_rest, hnd_rest⟩ := List.nodup_cons.mp hnd
        have hℓ_not_done : ℓ ∉ done := hnot ℓ (List.mem_cons_self ..)
        have hv_in_Vℓ : v ∈ G.verticesOfLabel ℓ :=
          G.mem_incidentLabels_iff.mp (hinc ℓ (List.mem_cons_self ..))
        have hn_dec : cur.nCnt ℓ - 1 = (G.verticesOfLabel ℓ \ insert v st.visVerts).card := by
          have hnℓ := hnC ℓ; simp only [hℓ_not_done, ↓reduceIte] at hnℓ
          have hsd : G.verticesOfLabel ℓ \ insert v st.visVerts =
              (G.verticesOfLabel ℓ \ st.visVerts).erase v := by
            ext w; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]; tauto
          rw [hnℓ, hsd, Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨hv_in_Vℓ, hv⟩)]
        let cur1 := disjDecN cur ℓ
        have hcur1_hull : cur1.hull.Valid ∧
            cur1.hull.points.toFinset =
              cur1.remLabels.image (fun k ↦ labelHullPoint (cur1.mCnt k) (cur1.nCnt k) k) ∧
            cur1.work ≤ cur.work + B := by
          by_cases hmem : ℓ ∈ cur.remLabels
          · simp only [cur1, disjDecN, hmem, ↓reduceIte]
            have hsz : cur.hull.size ≤ Fintype.card L := by
              rw [hV'.size_eq_card_toFinset, hEl']
              exact (Finset.card_image_le).trans (Finset.card_le_univ _)
            obtain ⟨hV1, hEl1, _, hVis1⟩ := DynamicHull.update_spec
              (labelHullPoint (cur.mCnt ℓ) (cur.nCnt ℓ) ℓ)
              (labelHullPoint (cur.mCnt ℓ) (cur.nCnt ℓ - 1) ℓ) hV'
            have hsq : (Nat.log 2 (cur.hull.size + 2) + 1) ^ 2 ≤
                (Nat.log 2 (Fintype.card L + 2) + 1) ^ 2 :=
              Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1) 2
            refine ⟨hV1, ?_, by omega⟩
            rw [hEl1, hEl']
            simpa only [Function.update_self] using image_hullPoint_update cur.remLabels
              (fun k ↦ (cur.mCnt k, cur.nCnt k))
              (fun k ↦ (cur.mCnt k, Function.update cur.nCnt ℓ (cur.nCnt ℓ - 1) k))
              ℓ hmem (fun k _ hne ↦ by simp [Function.update_of_ne hne])
          · simp only [cur1, disjDecN, hmem, ↓reduceIte]
            refine ⟨hV', ?_, by omega⟩
            rw [hEl']
            refine Finset.image_congr fun k hk ↦ ?_
            have hne : k ≠ ℓ := fun heq ↦ hmem (heq ▸ hk)
            simp [Function.update_of_ne hne]
        have hrec := ih (insert ℓ done) cur1 hnd_rest
          (fun x hx ↦ hinc x (List.mem_cons_of_mem _ hx))
          (fun x hx ↦ by
            rw [Finset.mem_insert, not_or]
            exact ⟨fun heq ↦ hℓ_not_rest (heq ▸ hx), hnot x (List.mem_cons_of_mem _ hx)⟩)
          (by by_cases hmem : ℓ ∈ cur.remLabels <;>
            simp only [cur1, disjDecN, hmem, ↓reduceIte] <;> exact hA)
          (by by_cases hmem : ℓ ∈ cur.remLabels <;>
            simp only [cur1, disjDecN, hmem, ↓reduceIte] <;> exact hR)
          (by by_cases hmem : ℓ ∈ cur.remLabels <;>
            simp only [cur1, disjDecN, hmem, ↓reduceIte] <;> exact hE)
          (by by_cases hmem : ℓ ∈ cur.remLabels <;>
            simp only [cur1, disjDecN, hmem, ↓reduceIte] <;> exact hVis)
          (by by_cases hmem : ℓ ∈ cur.remLabels <;>
            simp only [cur1, disjDecN, hmem, ↓reduceIte] <;> exact hm')
          (by by_cases hmem : ℓ ∈ cur.remLabels <;>
            simp only [cur1, disjDecN, hmem, ↓reduceIte] <;> exact hn')
          (by by_cases hmem : ℓ ∈ cur.remLabels <;>
            simp only [cur1, disjDecN, hmem, ↓reduceIte] <;> exact hmC)
          (by by_cases hmem : ℓ ∈ cur.remLabels <;>
            simp only [cur1, disjDecN, hmem, ↓reduceIte] <;> exact hBA)
          (by by_cases hmem : ℓ ∈ cur.remLabels <;>
            simp only [cur1, disjDecN, hmem, ↓reduceIte] <;> exact hBS)
          (fun k ↦ by
            have hupd : cur1.nCnt k = Function.update cur.nCnt ℓ (cur.nCnt ℓ - 1) k := by
              by_cases hmem : ℓ ∈ cur.remLabels <;> simp only [cur1, disjDecN, hmem, ↓reduceIte]
            rw [hupd]
            by_cases hkℓ : k = ℓ
            · subst hkℓ; simp [hn_dec]
            · have hmem_k : (k ∈ insert ℓ done) ↔ (k ∈ done) := by simp [hkℓ]
              simp only [Function.update_of_ne hkℓ, hmem_k]
              exact hnC k)
          hcur1_hull.1 hcur1_hull.2.1
        have hunion : insert ℓ done ∪ rest.toFinset = done ∪ (ℓ :: rest).toFinset := by
          ext x; simp only [Finset.mem_union, Finset.mem_insert, List.toFinset_cons]; tauto
        rw [hunion] at hrec
        obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, rnC, rV, rEl, rW⟩ := hrec
        refine ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, rnC, rV, rEl, ?_⟩
        simp only [List.foldl_cons, List.length_cons]
        have hmul : B * (rest.length + 1) = B * rest.length + B := Nat.mul_succ _ _
        have := hcur1_hull.2.2
        change (rest.foldl disjDecN cur1).work ≤ _
        omega
    have hmain := hfold ((G.incidentLabels v).sort (· ≤ ·)) ∅ st
      (Finset.sort_nodup _ _) (fun ℓ hℓ ↦ (Finset.mem_sort _).mp hℓ)
      (fun _ _ ↦ Finset.notMem_empty _) rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (fun ℓ ↦ by simpa using hnCnt ℓ) hV hPts
    obtain ⟨rA, rR, rE, rVis, rm, rn, rmC, rBA, rBS, rnC, rV, rEl, rW⟩ := hmain
    have htoFin : ∅ ∪ ((G.incidentLabels v).sort (· ≤ ·)).toFinset = G.incidentLabels v := by
      rw [Finset.empty_union, Finset.sort_toFinset]
    rw [htoFin] at rnC
    rw [Finset.length_sort] at rW
    dsimp only
    refine ⟨rA, rR, rE, rm, rmC, rBA, rBS, by simp [rVis],
      by rw [rVis, Finset.card_insert_of_notMem hv, rn, hn], ?_, rV, rEl, by omega⟩
    intro ℓ
    rw [rnC ℓ, rVis]
    split_ifs with hℓ
    · rfl
    · have hv_not : v ∉ G.verticesOfLabel ℓ := fun h ↦ hℓ (G.mem_incidentLabels_iff.mpr h)
      congr 1; ext w; simp only [Finset.mem_sdiff, Finset.mem_insert]
      exact ⟨fun ⟨hw, hnv⟩ ↦ ⟨hw, fun h ↦ h.elim (fun heq ↦ hv_not (heq ▸ hw)) hnv⟩,
        fun ⟨hw, hnv⟩ ↦ ⟨hw, fun h ↦ hnv (Or.inr h)⟩⟩

/-- Processing one newly covered edge `e = (u, v)` updates `DisjMicroInv` from `E_cov` to
`insert s(u, v) E_cov`. -/
private lemma disjAddEdge_spec (G : EdgeLabeledGraph V L) [DecidableRel G.graph.Adj]
    {E_cov : Finset (Sym2 V)} {st : DisjState V L}
    (hinv : DisjMicroInv G E_cov st) {p : V × V}
    (hp_edge : s(p.1, p.2) ∈ G.graph.edgeFinset) (hp_not : s(p.1, p.2) ∉ E_cov) :
    let st' := disjAddEdge G st p
    let B := 800 * (Nat.log 2 (Fintype.card L + 2) + 1) ^ 2 + 1
    st'.A = st.A ∧ st'.remLabels = st.remLabels ∧ st'.remEdges = st.remEdges ∧
      st'.bestA = st.bestA ∧ st'.bestScore = st.bestScore ∧
      DisjMicroInv G (insert s(p.1, p.2) E_cov) st' ∧
      st'.work ≤ st.work + 3 +
        B * (G.lab s(p.1, p.2)).card +
        B * (∑ v ∈ (st'.visVerts \ st.visVerts), (G.incidentLabels v).card) := by
  set B := 800 * (Nat.log 2 (Fintype.card L + 2) + 1) ^ 2 + 1
  set u := p.1
  set v := p.2
  have hfold : ∀ (ls : List L) (done : Finset L) (cur : DisjState V L),
      ls.Nodup →
      (∀ ℓ ∈ ls, ℓ ∈ G.lab s(u, v)) →
      (∀ ℓ ∈ ls, ℓ ∉ done) →
      cur.A = st.A → cur.remLabels = st.remLabels → cur.remEdges = st.remEdges →
      cur.visVerts = st.visVerts → cur.m = st.m → cur.n = st.n → cur.nCnt = st.nCnt →
      cur.bestA = st.bestA → cur.bestScore = st.bestScore →
      (∀ ℓ, cur.mCnt ℓ =
        (G.edgesOfLabel ℓ \ (if ℓ ∈ done then insert s(u, v) E_cov else E_cov)).card) →
      cur.hull.Valid →
      cur.hull.points.toFinset =
        cur.remLabels.image (fun ℓ ↦ labelHullPoint (cur.mCnt ℓ) (cur.nCnt ℓ) ℓ) →
      let res := ls.foldl disjDecM cur
      res.A = st.A ∧ res.remLabels = st.remLabels ∧ res.remEdges = st.remEdges ∧
        res.visVerts = st.visVerts ∧ res.m = st.m ∧ res.n = st.n ∧ res.nCnt = st.nCnt ∧
        res.bestA = st.bestA ∧ res.bestScore = st.bestScore ∧
        (∀ ℓ, res.mCnt ℓ = (G.edgesOfLabel ℓ \
          (if ℓ ∈ done ∪ ls.toFinset then insert s(u, v) E_cov else E_cov)).card) ∧
        res.hull.Valid ∧
        res.hull.points.toFinset =
          res.remLabels.image (fun ℓ ↦ labelHullPoint (res.mCnt ℓ) (res.nCnt ℓ) ℓ) ∧
        res.work ≤ cur.work + B * ls.length := by
    intro ls
    induction ls with
    | nil =>
      intro done cur _ _ _ hA hR hE hVis hm hn hnC hBA hBS hmC hV hEl
      dsimp only [List.foldl_nil]
      refine ⟨hA, hR, hE, hVis, hm, hn, hnC, hBA, hBS, ?_, hV, hEl, by simp⟩
      intro ℓ; simpa using hmC ℓ
    | cons ℓ rest ih =>
      intro done cur hnd hlab hnot hA hR hE hVis hm hn hnC hBA hBS hmC hV hEl
      obtain ⟨hℓ_not_rest, hnd_rest⟩ := List.nodup_cons.mp hnd
      have hℓ_not_done : ℓ ∉ done := hnot ℓ (List.mem_cons_self ..)
      have he_in : s(u, v) ∈ G.edgesOfLabel ℓ :=
        Finset.mem_filter.mpr ⟨hp_edge, hlab ℓ (List.mem_cons_self ..)⟩
      have hm_dec : cur.mCnt ℓ - 1 = (G.edgesOfLabel ℓ \ insert s(u, v) E_cov).card := by
        have hmℓ := hmC ℓ; simp only [hℓ_not_done, ↓reduceIte] at hmℓ
        have hsd : G.edgesOfLabel ℓ \ insert s(u, v) E_cov =
            (G.edgesOfLabel ℓ \ E_cov).erase s(u, v) := by
          ext e; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]; tauto
        rw [hmℓ, hsd, Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨he_in, hp_not⟩)]
      let cur1 := disjDecM cur ℓ
      have hcur1_hull : cur1.hull.Valid ∧
          cur1.hull.points.toFinset =
            cur1.remLabels.image (fun k ↦ labelHullPoint (cur1.mCnt k) (cur1.nCnt k) k) ∧
          cur1.work ≤ cur.work + B := by
        by_cases hmem : ℓ ∈ cur.remLabels
        · simp only [cur1, disjDecM, hmem, ↓reduceIte]
          have hsz : cur.hull.size ≤ Fintype.card L := by
            rw [hV.size_eq_card_toFinset, hEl]
            exact (Finset.card_image_le).trans (Finset.card_le_univ _)
          obtain ⟨hV1, hEl1, _, hVis1⟩ := DynamicHull.update_spec
            (labelHullPoint (cur.mCnt ℓ) (cur.nCnt ℓ) ℓ)
            (labelHullPoint (cur.mCnt ℓ - 1) (cur.nCnt ℓ) ℓ) hV
          have hsq : (Nat.log 2 (cur.hull.size + 2) + 1) ^ 2 ≤
              (Nat.log 2 (Fintype.card L + 2) + 1) ^ 2 :=
            Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1) 2
          refine ⟨hV1, ?_, by omega⟩
          rw [hEl1, hEl]
          simpa only [Function.update_self] using image_hullPoint_update cur.remLabels
            (fun k ↦ (cur.mCnt k, cur.nCnt k))
            (fun k ↦ (Function.update cur.mCnt ℓ (cur.mCnt ℓ - 1) k, cur.nCnt k))
            ℓ hmem (fun k _ hne ↦ by simp [Function.update_of_ne hne])
        · simp only [cur1, disjDecM, hmem, ↓reduceIte]
          refine ⟨hV, ?_, by omega⟩
          rw [hEl]
          refine Finset.image_congr fun k hk ↦ ?_
          have hne : k ≠ ℓ := fun heq ↦ hmem (heq ▸ hk)
          simp [Function.update_of_ne hne]
      have hrec := ih (insert ℓ done) cur1 hnd_rest
        (fun x hx ↦ hlab x (List.mem_cons_of_mem _ hx))
        (fun x hx ↦ by
          rw [Finset.mem_insert, not_or]
          exact ⟨fun heq ↦ hℓ_not_rest (heq ▸ hx), hnot x (List.mem_cons_of_mem _ hx)⟩)
        (by by_cases hmem : ℓ ∈ cur.remLabels <;>
          simp only [cur1, disjDecM, hmem, ↓reduceIte] <;> exact hA)
        (by by_cases hmem : ℓ ∈ cur.remLabels <;>
          simp only [cur1, disjDecM, hmem, ↓reduceIte] <;> exact hR)
        (by by_cases hmem : ℓ ∈ cur.remLabels <;>
          simp only [cur1, disjDecM, hmem, ↓reduceIte] <;> exact hE)
        (by by_cases hmem : ℓ ∈ cur.remLabels <;>
          simp only [cur1, disjDecM, hmem, ↓reduceIte] <;> exact hVis)
        (by by_cases hmem : ℓ ∈ cur.remLabels <;>
          simp only [cur1, disjDecM, hmem, ↓reduceIte] <;> exact hm)
        (by by_cases hmem : ℓ ∈ cur.remLabels <;>
          simp only [cur1, disjDecM, hmem, ↓reduceIte] <;> exact hn)
        (by by_cases hmem : ℓ ∈ cur.remLabels <;>
          simp only [cur1, disjDecM, hmem, ↓reduceIte] <;> exact hnC)
        (by by_cases hmem : ℓ ∈ cur.remLabels <;>
          simp only [cur1, disjDecM, hmem, ↓reduceIte] <;> exact hBA)
        (by by_cases hmem : ℓ ∈ cur.remLabels <;>
          simp only [cur1, disjDecM, hmem, ↓reduceIte] <;> exact hBS)
        (fun k ↦ by
          have hupd : cur1.mCnt k = Function.update cur.mCnt ℓ (cur.mCnt ℓ - 1) k := by
            by_cases hmem : ℓ ∈ cur.remLabels <;> simp only [cur1, disjDecM, hmem, ↓reduceIte]
          rw [hupd]
          by_cases hkℓ : k = ℓ
          · subst hkℓ; simp [hm_dec]
          · have hmem_k : (k ∈ insert ℓ done) ↔ (k ∈ done) := by simp [hkℓ]
            simp only [Function.update_of_ne hkℓ, hmem_k]
            exact hmC k)
        hcur1_hull.1 hcur1_hull.2.1
      have hunion : insert ℓ done ∪ rest.toFinset = done ∪ (ℓ :: rest).toFinset := by
        ext x; simp only [Finset.mem_union, Finset.mem_insert, List.toFinset_cons]; tauto
      rw [hunion] at hrec
      obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, rmC, rV, rEl, rW⟩ := hrec
      refine ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, rmC, rV, rEl, ?_⟩
      simp only [List.foldl_cons, List.length_cons]
      have hmul : B * (rest.length + 1) = B * rest.length + B := Nat.mul_succ _ _
      have := hcur1_hull.2.2
      change (rest.foldl disjDecM cur1).work ≤ _
      omega
  have h1 := hfold ((G.lab s(u, v)).sort (· ≤ ·)) ∅ st (Finset.sort_nodup _ _)
    (fun ℓ hℓ ↦ (Finset.mem_sort _).mp hℓ) (fun _ _ ↦ Finset.notMem_empty _)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun ℓ ↦ by simpa using hinv.2.2.2.2.1 ℓ)
    hinv.2.2.2.2.2.2.1 hinv.2.2.2.2.2.2.2
  obtain ⟨rA, rR, rE, rVis, rm, rn, rnC, rBA, rBS, rmC, rV, rEl, rW⟩ := h1
  have htoFin : ∅ ∪ ((G.lab s(u, v)).sort (· ≤ ·)).toFinset = G.lab s(u, v) := by
    rw [Finset.empty_union, Finset.sort_toFinset]
  rw [htoFin] at rmC
  rw [Finset.length_sort] at rW
  let st1 := ((G.lab s(u, v)).sort (· ≤ ·)).foldl disjDecM st
  let st2 : DisjState V L := { st1 with m := st1.m + 1, work := st1.work + 1 }
  have h2 := disjVisitVertex_spec G (st := st2) u rV rEl
    (by rw [rn, rVis]; exact hinv.2.2.2.1)
    (fun ℓ ↦ by change st1.nCnt ℓ = _; rw [rnC, rVis]; exact hinv.2.2.2.2.2.1 ℓ)
  obtain ⟨h2A, h2R, h2E, h2m, h2mC, h2BA, h2BS, h2Vis, h2n, h2nC, h2V, h2El, h2W⟩ := h2
  let st3 := disjVisitVertex G st2 u
  have h3 := disjVisitVertex_spec G (st := st3) v h2V h2El h2n h2nC
  obtain ⟨h3A, h3R, h3E, h3m, h3mC, h3BA, h3BS, h3Vis, h3n, h3nC, h3V, h3El, h3W⟩ := h3
  have hvis_eq : (disjVisitVertex G st3 v).visVerts =
      incidentVertices (insert s(u, v) E_cov) := by
    rw [h3Vis, h2Vis]
    change insert v (insert u st1.visVerts) = _
    rw [rVis, hinv.2.2.1]
    ext w
    simp only [Finset.mem_insert, mem_incidentVertices]
    constructor
    · rintro (rfl | rfl | ⟨e, he, hwe⟩)
      · exact ⟨s(u, v), Or.inl rfl, by simp⟩
      · exact ⟨s(u, v), Or.inl rfl, by simp⟩
      · exact ⟨e, Or.inr he, hwe⟩
    · rintro ⟨e, rfl | he, hwe⟩
      · rcases Sym2.mem_iff.mp hwe with rfl | rfl <;> simp
      · exact Or.inr (Or.inr ⟨e, he, hwe⟩)
  have hmCnt_eq : ∀ ℓ, (disjVisitVertex G st3 v).mCnt ℓ =
      (G.edgesOfLabel ℓ \ insert s(u, v) E_cov).card := fun ℓ ↦ by
    rw [h3mC, h2mC]
    change st1.mCnt ℓ = _
    rw [rmC ℓ]
    split_ifs with hℓ
    · rfl
    · have hnot : s(u, v) ∉ G.edgesOfLabel ℓ := fun h ↦ hℓ (Finset.mem_filter.mp h).2
      congr 1; ext e; simp only [Finset.mem_sdiff, Finset.mem_insert]
      exact ⟨fun ⟨he, hne⟩ ↦ ⟨he, fun h ↦ h.elim (fun heq ↦ hnot (heq ▸ he)) hne⟩,
        fun ⟨he, hne⟩ ↦ ⟨he, fun h ↦ hne (Or.inr h)⟩⟩
  have hsum_vis :
      (if u ∈ st2.visVerts then 0 else B * (G.incidentLabels u).card) +
      (if v ∈ st3.visVerts then 0 else B * (G.incidentLabels v).card) =
      B * (∑ w ∈ ((disjVisitVertex G st3 v).visVerts \ st.visVerts),
        (G.incidentLabels w).card) := by
    have hst2V : st2.visVerts = st.visVerts := rVis
    have hst3V : st3.visVerts = insert u st.visVerts := by rw [h2Vis, hst2V]
    have hst4V : (disjVisitVertex G st3 v).visVerts = insert v (insert u st.visVerts) := by
      rw [h3Vis, hst3V]
    rw [hst2V, hst3V, hst4V]
    by_cases hu : u ∈ st.visVerts <;> by_cases hv : v ∈ insert u st.visVerts
    · have hdiff : insert v (insert u st.visVerts) \ st.visVerts = ∅ := by
        rw [Finset.insert_eq_of_mem hv, Finset.insert_eq_of_mem hu, Finset.sdiff_self]
      simp only [hu, hv, ↓reduceIte, hdiff, Finset.sum_empty, add_zero, mul_zero]
    · have hdiff : insert v (insert u st.visVerts) \ st.visVerts = {v} := by
        rw [Finset.insert_eq_of_mem hu]; ext w
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | h, hn⟩
          · rfl
          · exact absurd h hn
        · rintro rfl; exact ⟨Or.inl rfl, fun h ↦ hv (Finset.mem_insert_of_mem h)⟩
      simp only [hu, hv, ↓reduceIte, hdiff, Finset.sum_singleton, zero_add]
    · have hdiff : insert v (insert u st.visVerts) \ st.visVerts = {u} := by
        rw [Finset.insert_eq_of_mem hv]; ext w
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | h, hn⟩
          · rfl
          · exact absurd h hn
        · rintro rfl; exact ⟨Or.inl rfl, hu⟩
      simp only [hu, hv, ↓reduceIte, hdiff, Finset.sum_singleton, add_zero]
    · have huv : v ≠ u := fun hEq ↦ hv (Finset.mem_insert.mpr (Or.inl hEq))
      have hv_not : v ∉ st.visVerts := fun h ↦ hv (Finset.mem_insert_of_mem h)
      have hdiff : insert v (insert u st.visVerts) \ st.visVerts = {v, u} := by
        ext w; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | h, hn⟩
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact absurd h hn
        · rintro (rfl | rfl)
          · exact ⟨Or.inl rfl, hv_not⟩
          · exact ⟨Or.inr (Or.inl rfl), hu⟩
      rw [hdiff, Finset.sum_pair huv]
      simp only [hu, hv, ↓reduceIte, Nat.mul_add]
      ring
  dsimp only [disjAddEdge]
  refine ⟨h3A.trans (h2A.trans rA), h3R.trans (h2R.trans rR), h3E.trans (h2E.trans rE),
    h3BA.trans (h2BA.trans rBA), h3BS.trans (h2BS.trans rBS),
    ⟨Finset.insert_subset hp_edge hinv.1, ?_, hvis_eq, h3n, hmCnt_eq, h3nC, h3V, h3El⟩, ?_⟩
  · rw [h3m, h2m]; change st1.m + 1 = _; rw [rm, hinv.2.1, Finset.card_insert_of_notMem hp_not]
  · change (disjVisitVertex G st3 v).work ≤
        st.work + 3 + B * (G.lab s(u, v)).card +
        B * (∑ w ∈ ((disjVisitVertex G st3 v).visVerts \ st.visVerts),
          (G.incidentLabels w).card)
    have hst2W : st2.work = st1.work + 1 := rfl
    have hst1W : st1.work ≤ st.work + B * (G.lab s(u, v)).card := rW
    have hst3V : (disjVisitVertex G st3 v).work ≤ st3.work + 1 +
        (if v ∈ st3.visVerts then 0 else B * (G.incidentLabels v).card) := h3W
    have hst2V : st3.work ≤ st2.work + 1 +
        (if u ∈ st2.visVerts then 0 else B * (G.incidentLabels u).card) := h2W
    omega

/-- Folding `disjAddEdge` over a duplicate-free list of disjoint edges updates `DisjMicroInv` and
accounts for total edge-label and newly-visited-vertex work. -/
private lemma disjAddEdges_spec (G : EdgeLabeledGraph V L) [DecidableRel G.graph.Adj]
    (ds : List (V × V)) (E_cur : Finset (Sym2 V)) (cur : DisjState V L)
    (hnd : (ds.map fun p ↦ s(p.1, p.2)).Nodup)
    (hmem : ∀ p ∈ ds, s(p.1, p.2) ∈ G.graph.edgeFinset)
    (hdisj : Disjoint (edgeListSet ds) E_cur)
    (hM : DisjMicroInv G E_cur cur) :
    let res := ds.foldl (disjAddEdge G) cur
    let B := 800 * (Nat.log 2 (Fintype.card L + 2) + 1) ^ 2 + 1
    res.A = cur.A ∧ res.remLabels = cur.remLabels ∧ res.remEdges = cur.remEdges ∧
      res.bestA = cur.bestA ∧ res.bestScore = cur.bestScore ∧
      cur.visVerts ⊆ res.visVerts ∧
      DisjMicroInv G (E_cur ∪ edgeListSet ds) res ∧
      res.work ≤ cur.work + 3 * ds.length +
        B * (∑ e ∈ edgeListSet ds, (G.lab e).card) +
        B * (∑ v ∈ (res.visVerts \ cur.visVerts), (G.incidentLabels v).card) := by
  set B := 800 * (Nat.log 2 (Fintype.card L + 2) + 1) ^ 2 + 1
  induction ds generalizing E_cur cur with
  | nil => simp [edgeListSet_nil, hM]
  | cons d rest ih =>
    dsimp only [List.foldl_cons]
    obtain ⟨hd_not, hnd_rest⟩ := List.nodup_cons.mp hnd
    have hd_not_cur : s(d.1, d.2) ∉ E_cur :=
      Finset.disjoint_left.mp hdisj (by simp [edgeListSet_cons])
    have h1 := disjAddEdge_spec G hM (hmem d (List.mem_cons_self ..)) hd_not_cur
    obtain ⟨h1A, h1R, h1E, h1BA, h1BS, h1M, h1W⟩ := h1
    have hdisj_rest : Disjoint (edgeListSet rest) (insert s(d.1, d.2) E_cur) := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      rcases Finset.mem_insert.mp he2 with rfl | heE
      · exact hd_not (List.mem_toFinset.mp he1)
      · exact Finset.disjoint_left.mp hdisj (by
          simp only [edgeListSet_cons, Finset.mem_insert]
          exact Or.inr he1) heE
    have hrec := ih (insert s(d.1, d.2) E_cur) (disjAddEdge G cur d)
      hnd_rest (fun p hp ↦ hmem p (List.mem_cons_of_mem _ hp)) hdisj_rest h1M
    obtain ⟨rA, rR, rE, rBA, rBS, rVis_sub, rM, rW⟩ := hrec
    have hcur_sub1 : cur.visVerts ⊆ (disjAddEdge G cur d).visVerts := by
      rw [hM.2.2.1, h1M.2.2.1]
      exact incidentVertices_mono (Finset.subset_insert _ _)
    have hunion_eq : insert s(d.1, d.2) E_cur ∪ edgeListSet rest =
        E_cur ∪ edgeListSet (d :: rest) := by
      ext e; simp only [edgeListSet_cons, Finset.mem_insert,
        Finset.mem_union]; tauto
    have hsum_e : ∑ e ∈ edgeListSet (d :: rest), (G.lab e).card =
        (G.lab s(d.1, d.2)).card + ∑ e ∈ edgeListSet rest, (G.lab e).card := by
      have hnot_fin : s(d.1, d.2) ∉ edgeListSet rest := fun h ↦ hd_not (List.mem_toFinset.mp h)
      have hcons : edgeListSet (d :: rest) = insert s(d.1, d.2) (edgeListSet rest) := by
        simp [edgeListSet_cons]
      rw [hcons, Finset.sum_insert hnot_fin]
    have hvis_disj : Disjoint ((disjAddEdge G cur d).visVerts \ cur.visVerts)
        ((rest.foldl (disjAddEdge G) (disjAddEdge G cur d)).visVerts \
          (disjAddEdge G cur d).visVerts) := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      exact (Finset.mem_sdiff.mp hv2).2 (Finset.mem_sdiff.mp hv1).1
    have hvis_u : ((disjAddEdge G cur d).visVerts \ cur.visVerts) ∪
        ((rest.foldl (disjAddEdge G) (disjAddEdge G cur d)).visVerts \
          (disjAddEdge G cur d).visVerts) =
        (rest.foldl (disjAddEdge G) (disjAddEdge G cur d)).visVerts \ cur.visVerts := by
      ext v; simp only [Finset.mem_union, Finset.mem_sdiff]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨rVis_sub h1, h2⟩
        · exact ⟨h1, fun hc ↦ h2 (hcur_sub1 hc)⟩
      · rintro ⟨hr, hnc⟩
        by_cases h1 : v ∈ (disjAddEdge G cur d).visVerts
        · exact Or.inl ⟨h1, hnc⟩
        · exact Or.inr ⟨hr, h1⟩
    have hsum_v :
        ∑ v ∈ ((rest.foldl (disjAddEdge G) (disjAddEdge G cur d)).visVerts \ cur.visVerts),
          (G.incidentLabels v).card =
        (∑ v ∈ ((disjAddEdge G cur d).visVerts \ cur.visVerts), (G.incidentLabels v).card) +
        (∑ v ∈ ((rest.foldl (disjAddEdge G) (disjAddEdge G cur d)).visVerts \
          (disjAddEdge G cur d).visVerts), (G.incidentLabels v).card) := by
      rw [← hvis_u, Finset.sum_union hvis_disj]
    rw [hunion_eq] at rM
    refine ⟨rA.trans h1A, rR.trans h1R, rE.trans h1E, rBA.trans h1BA, rBS.trans h1BS,
      hcur_sub1.trans rVis_sub, rM, ?_⟩
    rw [hsum_e, hsum_v, List.length_cons]
    have hm1 : B * ((G.lab s(d.1, d.2)).card + ∑ e ∈ edgeListSet rest, (G.lab e).card) =
        B * (G.lab s(d.1, d.2)).card + B * (∑ e ∈ edgeListSet rest, (G.lab e).card) :=
      Nat.mul_add _ _ _
    have hm2 : B * ((∑ v ∈ (disjAddEdge G cur d).visVerts \ cur.visVerts,
          (G.incidentLabels v).card) +
        ∑ v ∈ (rest.foldl (disjAddEdge G) (disjAddEdge G cur d)).visVerts \
          (disjAddEdge G cur d).visVerts, (G.incidentLabels v).card) =
        B * (∑ v ∈ (disjAddEdge G cur d).visVerts \ cur.visVerts, (G.incidentLabels v).card) +
        B * (∑ v ∈ (rest.foldl (disjAddEdge G) (disjAddEdge G cur d)).visVerts \
          (disjAddEdge G cur d).visVerts, (G.incidentLabels v).card) := Nat.mul_add _ _ _
    dsimp only [B] at *
    omega

/-- Initial state `disjInit` satisfies `DisjInv`. -/
private lemma disjInit_inv (G : EdgeLabeledGraph V L) [DecidableRel G.graph.Adj] :
    DisjInv G (disjInit G) := by
  unfold DisjInv disjInit
  dsimp only
  obtain ⟨hV, hPts, hVis⟩ := buildDynamicHull_spec
    (fun ℓ ↦ (G.edgesOfLabel ℓ).card) (fun ℓ ↦ (G.verticesOfLabel ℓ).card)
    ((Finset.univ : Finset L).sort (· ≤ ·))
  have hLlen : ((Finset.univ : Finset L).sort (· ≤ ·)).length = Fintype.card L := by
    rw [Finset.length_sort, Finset.card_univ]
  rw [hLlen] at hVis
  refine ⟨by simp, fun p hp ↦ G.mem_sortedEdges_iff.mp hp, G.nodup_map_mk_sortedEdges,
    by simp [edgeListSet_eq_toFinset, G.toFinset_map_mk_sortedEdges],
    ⟨G.inducedEdges_subset _ _, by simp, by simp [incidentVertices_empty], by simp,
     fun ℓ ↦ by simp, fun ℓ ↦ by simp, hV, by simpa [Finset.sort_toFinset] using hPts⟩,
    by simp [ratDensity_eq_ite, EdgeLabeledGraph.inducedVertices_eq_incidentVertices,
      incidentVertices_empty],
    le_rfl, by simp [ratDensity_eq_ite, EdgeLabeledGraph.inducedVertices_eq_incidentVertices,
      incidentVertices_empty], ?_⟩
  rw [G.length_sortedEdges]
  simp only [Finset.card_empty, mul_zero, Finset.sum_empty,
    EdgeLabeledGraph.inducedEdges_indOr_empty, add_zero]
  set C := 400 * (Nat.log 2 (Fintype.card L + 2) + 1) ^ 2 + 1
  set B := 800 * (Nat.log 2 (Fintype.card L + 2) + 1) ^ 2 + 1
  have hCB : C + 1 ≤ B + 2 := by omega
  have h1 : Fintype.card L + Fintype.card L * C = Fintype.card L * (C + 1) := by ring
  have h2 : Fintype.card L * (C + 1) ≤ Fintype.card L * (B + 2) := Nat.mul_le_mul_left _ hCB
  omega

/-- Helper: `disjSelectLabel` preserves `DisjInv` (with an extra work budget `extraBudget` for
the query step), shrinks `remLabels` by `1`, and preserves `st.n ≤ st'.n` and
`st.bestScore ≤ st'.bestScore`. -/
private lemma disjSelectLabel_spec (G : EdgeLabeledGraph V L) [DecidableRel G.graph.Adj]
    {st : DisjState V L} (hinv : DisjInv G st) {k : L} (hk_rem : k ∈ st.remLabels)
    (extraWork : ℕ) (hextra : extraWork ≤ 2 * Nat.log 2 (Fintype.card L + 2)) :
    let st' := disjSelectLabel G st k extraWork
    DisjInv G st' ∧
      st'.remLabels.card + 1 = st.remLabels.card ∧
      st'.A = insert k st.A ∧
      st.n ≤ st'.n ∧
      st.bestScore ≤ st'.bestScore := by
  set B := 800 * (Nat.log 2 (Fintype.card L + 2) + 1) ^ 2 + 1
  obtain ⟨hremL, hEdgesAdj, hEdgesNd, hEdgesEq, hMicro, hBestEq, hBest0, hBestA, hWork⟩ := hinv
  have hk_notA : k ∉ st.A := by
    rw [hremL] at hk_rem; exact (Finset.mem_sdiff.mp hk_rem).2
  have hE_or : ∀ ℓ : L, G.inducedEdges indOr (insert ℓ st.A) =
      G.inducedEdges indOr st.A ∪ (G.edgesOfLabel ℓ \ G.inducedEdges indOr st.A) := fun ℓ ↦ by
    ext e
    simp only [EdgeLabeledGraph.mem_inducedEdges, EdgeLabeledGraph.mem_edgesOfLabel,
      Finset.mem_union, Finset.mem_sdiff, indOr_eq_true_iff, Finset.Nonempty, Finset.mem_inter,
      Finset.mem_insert]
    constructor
    · rintro ⟨he, x, rfl | hxA, hxL⟩
      · by_cases h : e ∈ G.graph.edgeFinset ∧ ∃ y, y ∈ st.A ∧ y ∈ G.lab e
        · exact Or.inl h
        · exact Or.inr ⟨⟨he, hxL⟩, h⟩
      · exact Or.inl ⟨he, x, hxA, hxL⟩
    · rintro (⟨he, x, hxA, hxL⟩ | ⟨⟨he, hℓ⟩, _⟩)
      · exact ⟨he, x, Or.inr hxA, hxL⟩
      · exact ⟨he, ℓ, Or.inl rfl, hℓ⟩
  have hcnt_or : ∀ ℓ : L,
      st.m + st.mCnt ℓ = (G.inducedEdges indOr (insert ℓ st.A)).card ∧
      st.n + st.nCnt ℓ = (G.inducedVertices indOr (insert ℓ st.A)).card := fun ℓ ↦ by
    constructor
    · rw [hMicro.2.1, hMicro.2.2.2.2.1 ℓ, hE_or ℓ,
        Finset.card_union_of_disjoint Finset.disjoint_sdiff]
    · rw [hMicro.2.2.2.1, hMicro.2.2.2.2.2.1 ℓ, hMicro.2.2.1]
      have hV_or : G.inducedVertices indOr (insert ℓ st.A) =
          incidentVertices (G.inducedEdges indOr st.A) ∪
            (G.verticesOfLabel ℓ \ incidentVertices (G.inducedEdges indOr st.A)) := by
        rw [EdgeLabeledGraph.inducedVertices_eq_incidentVertices,
          EdgeLabeledGraph.verticesOfLabel_eq_incidentVertices]
        have hE_u : G.inducedEdges indOr (insert ℓ st.A) =
            G.inducedEdges indOr st.A ∪ G.edgesOfLabel ℓ := by
          rw [hE_or ℓ, Finset.union_sdiff_self_eq_union]
        rw [hE_u, incidentVertices_union, Finset.union_sdiff_self_eq_union]
      rw [hV_or, Finset.card_union_of_disjoint Finset.disjoint_sdiff]
  set add := st.remEdges.filter fun e ↦ decide (k ∈ G.lab s(e.1, e.2))
  set keep := st.remEdges.filter fun e ↦ decide (k ∉ G.lab s(e.1, e.2))
  have hadd_nd : (add.map fun p ↦ s(p.1, p.2)).Nodup :=
    hEdgesNd.sublist (List.Sublist.map _ (List.filter_sublist))
  have hkeep_nd : (keep.map fun p ↦ s(p.1, p.2)).Nodup :=
    hEdgesNd.sublist (List.Sublist.map _ (List.filter_sublist))
  have hadd_set : edgeListSet add = G.edgesOfLabel k \ G.inducedEdges indOr st.A := by
    ext e
    simp only [mem_edgeListSet, add, EdgeLabeledGraph.mem_edgesOfLabel,
      List.mem_filter, decide_eq_true_eq, Finset.mem_sdiff]
    constructor
    · rintro ⟨p, ⟨hp, hkp⟩, rfl⟩
      have hmem : s(p.1, p.2) ∈ G.graph.edgeFinset \ G.inducedEdges indOr st.A := by
        rw [← hEdgesEq]; exact List.mem_toFinset.mpr (List.mem_map_of_mem hp)
      obtain ⟨he, hnot⟩ := Finset.mem_sdiff.mp hmem
      exact ⟨⟨he, hkp⟩, hnot⟩
    · rintro ⟨⟨he, hkp⟩, hnot⟩
      have hmem : e ∈ edgeListSet st.remEdges := by
        rw [hEdgesEq]; exact Finset.mem_sdiff.mpr ⟨he, hnot⟩
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hmem)
      exact ⟨p, ⟨hp, hkp⟩, rfl⟩
  have hkeep_set : edgeListSet keep =
      G.graph.edgeFinset \ G.inducedEdges indOr (insert k st.A) := by
    ext e
    simp only [mem_edgeListSet, keep, List.mem_filter,
      decide_eq_true_eq, Finset.mem_sdiff, hE_or k, Finset.mem_union,
      EdgeLabeledGraph.mem_edgesOfLabel]
    constructor
    · rintro ⟨p, ⟨hp, hkp⟩, rfl⟩
      have hmem : s(p.1, p.2) ∈ G.graph.edgeFinset \ G.inducedEdges indOr st.A := by
        rw [← hEdgesEq]; exact List.mem_toFinset.mpr (List.mem_map_of_mem hp)
      obtain ⟨he, hnot⟩ := Finset.mem_sdiff.mp hmem
      exact ⟨he, fun h ↦ h.elim (fun h1 ↦ hnot h1) (fun h2 ↦ hkp h2.1.2)⟩
    · rintro ⟨he, hnot⟩
      have hnotA : e ∉ G.inducedEdges indOr st.A := fun h ↦ hnot (Or.inl h)
      have hmem : e ∈ edgeListSet st.remEdges := by
        rw [hEdgesEq]; exact Finset.mem_sdiff.mpr ⟨he, hnotA⟩
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hmem)
      exact ⟨p, ⟨hp, fun hk' ↦ hnot (Or.inr ⟨⟨he, hk'⟩, hnotA⟩)⟩, rfl⟩
  let oldP := labelHullPoint (st.mCnt k) (st.nCnt k) k
  obtain ⟨herV, herPts, _, herVis⟩ := DynamicHull.erase_spec oldP hMicro.2.2.2.2.2.2.1
  have hhull_sz : st.hull.size ≤ Fintype.card L := by
    rw [hMicro.2.2.2.2.2.2.1.size_eq_card_toFinset, hMicro.2.2.2.2.2.2.2]
    exact (Finset.card_image_le).trans (Finset.card_le_univ _)
  have herVis_B : (DynamicHull.erase oldP st.hull).2 + 1 ≤ B := by
    have hsq : (Nat.log 2 (st.hull.size + 1) + 1) ^ 2 ≤
        (Nat.log 2 (Fintype.card L + 2) + 1) ^ 2 :=
      Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1) 2
    omega
  have herPts_eq : (DynamicHull.erase oldP st.hull).1.points.toFinset =
      (st.remLabels.erase k).image (fun ℓ ↦ labelHullPoint (st.mCnt ℓ) (st.nCnt ℓ) ℓ) := by
    rw [herPts, hMicro.2.2.2.2.2.2.2]
    ext x
    simp only [Finset.mem_erase, Finset.mem_image]
    constructor
    · rintro ⟨hne, ℓ, hℓ, rfl⟩
      exact ⟨ℓ, ⟨fun hEq ↦ hne (by subst hEq; rfl), hℓ⟩, rfl⟩
    · rintro ⟨ℓ, ⟨hne, hℓ⟩, rfl⟩
      exact ⟨fun hEq ↦ hne (congrArg HullPoint.tag hEq), ℓ, hℓ, rfl⟩
  let newScore := ratDensity (st.m + st.mCnt k) (st.n + st.nCnt k)
  let st0 : DisjState V L :=
    { st with
        A := insert k st.A, remLabels := st.remLabels.erase k, remEdges := keep,
        hull := (DynamicHull.erase oldP st.hull).1,
        bestA := if st.bestScore < newScore then insert k st.A else st.bestA,
        bestScore := max st.bestScore newScore,
        work := st.work + extraWork + (DynamicHull.erase oldP st.hull).2 + 1 }
  have hst0_micro : DisjMicroInv G (G.inducedEdges indOr st.A) st0 :=
    ⟨hMicro.1, hMicro.2.1, hMicro.2.2.1, hMicro.2.2.2.1, hMicro.2.2.2.2.1, hMicro.2.2.2.2.2.1,
      herV, herPts_eq⟩
  have hdisj_add : Disjoint (edgeListSet add) (G.inducedEdges indOr st.A) := by
    rw [hadd_set]; exact Finset.sdiff_disjoint
  have hfd := disjAddEdges_spec G add (G.inducedEdges indOr st.A) st0 hadd_nd
    (fun p hp ↦ SimpleGraph.mem_edgeFinset.mpr (hEdgesAdj p (List.mem_filter.mp hp).1).2)
    hdisj_add hst0_micro
  obtain ⟨fA, fR, fE, fBA, fBS, fVis_sub, fM, fW⟩ := hfd
  rw [hadd_set, ← hE_or k] at fM
  have hA_card : (insert k st.A).card = st.A.card + 1 := Finset.card_insert_of_notMem hk_notA
  have hrem_card : (st.remLabels.erase k).card + 1 = st.remLabels.card :=
    Finset.card_erase_add_one hk_rem
  have hadd_len : add.length = (edgeListSet add).card := by
    rw [edgeListSet_eq_toFinset, List.toFinset_card_of_nodup hadd_nd, List.length_map]
  have hsel_eq : disjSelectLabel G st k extraWork = add.foldl (disjAddEdge G) st0 := rfl
  rw [hsel_eq]
  have hn_mono : st.n ≤ (add.foldl (disjAddEdge G) st0).n := by
    rw [hMicro.2.2.2.1, fM.2.2.2.1]
    exact Finset.card_le_card fVis_sub
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, by rw [fR]; exact hrem_card, fA, hn_mono,
    by rw [fBS]; exact le_max_left _ _⟩
  · rw [fR, fA]; dsimp only [st0]; rw [hremL]
    ext x; simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_insert]; tauto
  · rw [fE]; exact fun p hp ↦ hEdgesAdj p (List.mem_filter.mp hp).1
  · rw [fE]; exact hkeep_nd
  · rw [fE, fA]; exact hkeep_set
  · rw [fA]; exact fM
  · rw [fBA, fBS]; dsimp only [st0]
    split_ifs with hlt
    · rw [max_eq_right (le_of_lt hlt)]
      simp only [newScore, (hcnt_or k).1, (hcnt_or k).2]
    · rw [max_eq_left (le_of_not_gt hlt)]; exact hBestEq
  · rw [fBS]; exact le_trans hBest0 (le_max_left _ _)
  · rw [fBS, fA]; dsimp only [st0]
    rw [← (hcnt_or k).1, ← (hcnt_or k).2]
    exact le_max_right _ _
  · rw [fA]
    have hcard_u : (G.inducedEdges indOr (insert k st.A)).card =
        (G.inducedEdges indOr st.A).card + (edgeListSet add).card := by
      rw [hE_or k, ← hadd_set, Finset.card_union_of_disjoint hdisj_add.symm]
    have hsum_e : ∑ e ∈ G.inducedEdges indOr (insert k st.A), (G.lab e).card =
        (∑ e ∈ G.inducedEdges indOr st.A, (G.lab e).card) +
        (∑ e ∈ edgeListSet add, (G.lab e).card) := by
      rw [hE_or k, ← hadd_set, Finset.sum_union hdisj_add.symm]
    have hsum_v :
        ∑ v ∈ (add.foldl (disjAddEdge G) st0).visVerts, (G.incidentLabels v).card =
        (∑ v ∈ st.visVerts, (G.incidentLabels v).card) +
        (∑ v ∈ ((add.foldl (disjAddEdge G) st0).visVerts \ st.visVerts),
          (G.incidentLabels v).card) := by
      have hdisj_v : Disjoint st.visVerts
          ((add.foldl (disjAddEdge G) st0).visVerts \ st.visVerts) := Finset.disjoint_sdiff
      rw [← Finset.sum_union hdisj_v, Finset.union_sdiff_of_subset fVis_sub]
    rw [hA_card, hcard_u, hsum_e, hsum_v]
    have hmul1 : (B + 2 * Nat.log 2 (Fintype.card L + 2) + 1) * (st.A.card + 1) =
        (B + 2 * Nat.log 2 (Fintype.card L + 2) + 1) * st.A.card +
          (B + 2 * Nat.log 2 (Fintype.card L + 2) + 1) := Nat.mul_succ _ _
    have hmul2 : B * ((∑ e ∈ G.inducedEdges indOr st.A, (G.lab e).card) +
         ∑ e ∈ edgeListSet add, (G.lab e).card) =
        B * (∑ e ∈ G.inducedEdges indOr st.A, (G.lab e).card) +
        B * (∑ e ∈ edgeListSet add, (G.lab e).card) := Nat.mul_add _ _ _
    have hmul3 : B * ((∑ v ∈ st.visVerts, (G.incidentLabels v).card) +
         ∑ v ∈ ((add.foldl (disjAddEdge G) st0).visVerts \ st.visVerts),
           (G.incidentLabels v).card) =
        B * (∑ v ∈ st.visVerts, (G.incidentLabels v).card) +
        B * (∑ v ∈ ((add.foldl (disjAddEdge G) st0).visVerts \ st.visVerts),
          (G.incidentLabels v).card) := Nat.mul_add _ _ _
    have hst0V : st0.visVerts = st.visVerts := rfl
    rw [hst0V] at fW
    have hst0W : st0.work = st.work + extraWork + (DynamicHull.erase oldP st.hull).2 + 1 := rfl
    dsimp only [B] at hmul1 hmul2 hmul3
    omega

/-- One iteration `disjStep` (with `0 < st.n`) preserves `DisjInv` and `0 < st'.n`, shrinks
`remLabels` by `1`, and selects an exact maximizer `k ∈ st.remLabels` of
`G.inducedDensity indOr (insert ℓ st.A)` via `DynamicHull.queryBest`. -/
private lemma disjStep_spec (G : EdgeLabeledGraph V L) [DecidableRel G.graph.Adj]
    {st : DisjState V L} (hinv : DisjInv G st) (hne : st.remLabels.Nonempty) (hn_pos : 0 < st.n) :
    let st' := disjStep G st
    DisjInv G st' ∧
      st'.remLabels.card + 1 = st.remLabels.card ∧
      0 < st'.n ∧
      st.bestScore ≤ st'.bestScore ∧
      ∃ k ∈ st.remLabels,
        st'.A = insert k st.A ∧
        ∀ ℓ ∈ st.remLabels,
          G.inducedDensity indOr (insert ℓ st.A) ≤ G.inducedDensity indOr (insert k st.A) := by
  have hMicro := hinv.2.2.2.2.1
  have hpts_ne : st.hull.points ≠ [] := by
    intro hemp
    obtain ⟨ℓ₀, hℓ₀⟩ := hne
    have hmem : labelHullPoint (st.mCnt ℓ₀) (st.nCnt ℓ₀) ℓ₀ ∈ st.hull.points.toFinset := by
      rw [hMicro.2.2.2.2.2.2.2]; exact Finset.mem_image_of_mem _ hℓ₀
    rw [hemp] at hmem; simp at hmem
  have hnonneg : ∀ p ∈ st.hull.points, (0 : ℝ) ≤ (p.y : ℝ) := by
    intro p hp
    have hmem : p ∈ st.hull.points.toFinset := List.mem_toFinset.mpr hp
    rw [hMicro.2.2.2.2.2.2.2] at hmem
    obtain ⟨ℓ, _, rfl⟩ := Finset.mem_image.mp hmem
    simp [labelHullPoint]
  have hnum : ∀ p ∈ st.hull.points, (0 : ℝ) ≤ ((st.m : ℚ) : ℝ) + (p.x : ℝ) := by
    intro p hp
    have hmem : p ∈ st.hull.points.toFinset := List.mem_toFinset.mpr hp
    rw [hMicro.2.2.2.2.2.2.2] at hmem
    obtain ⟨ℓ, _, rfl⟩ := Finset.mem_image.mp hmem
    have hx : (0 : ℝ) ≤ ((labelHullPoint (st.mCnt ℓ) (st.nCnt ℓ) ℓ).x : ℝ) := by
      simp [labelHullPoint]
    have hm0 : (0 : ℝ) ≤ ((st.m : ℚ) : ℝ) := by exact_mod_cast Nat.zero_le st.m
    linarith
  have hden : ∀ p ∈ st.hull.points, (0 : ℝ) < ((st.n : ℚ) : ℝ) + (p.y : ℝ) := fun p hp ↦ by
    have h1 : (0 : ℝ) < ((st.n : ℚ) : ℝ) := by exact_mod_cast hn_pos
    linarith [hnonneg p hp]
  obtain ⟨pStar, hpStar_mem, hq_eq, hq_opt, hq_vis⟩ :=
    DynamicHull.queryBest_spec hMicro.2.2.2.2.2.2.1 hpts_ne (m := (st.m : ℚ)) (n := (st.n : ℚ))
      (by exact_mod_cast Nat.zero_le st.n) hnonneg hnum hden
  have hpStar_in : pStar ∈ st.hull.points.toFinset := List.mem_toFinset.mpr hpStar_mem
  rw [hMicro.2.2.2.2.2.2.2] at hpStar_in
  obtain ⟨k, hk_rem, hk_eq⟩ := Finset.mem_image.mp hpStar_in
  have hk_tag : pStar.tag = k := by rw [← hk_eq]; rfl
  have hsz : st.hull.size ≤ Fintype.card L := by
    rw [hMicro.2.2.2.2.2.2.1.size_eq_card_toFinset, hMicro.2.2.2.2.2.2.2]
    exact (Finset.card_image_le).trans (Finset.card_le_univ _)
  have hq_vis_le : (DynamicHull.queryBest (st.m : ℚ) (st.n : ℚ) st.hull).2 ≤
      2 * Nat.log 2 (Fintype.card L + 2) :=
    hq_vis.trans (Nat.mul_le_mul_left 2 (Nat.log_mono_right (by omega)))
  have hsel := disjSelectLabel_spec G hinv hk_rem
    (DynamicHull.queryBest (st.m : ℚ) (st.n : ℚ) st.hull).2 hq_vis_le
  have hstep_eq : disjStep G st =
      disjSelectLabel G st k (DynamicHull.queryBest (st.m : ℚ) (st.n : ℚ) st.hull).2 := by
    unfold disjStep
    dsimp only
    rw [hq_eq]
    dsimp only
    rw [hk_tag]
  rw [hstep_eq]
  refine ⟨hsel.1, hsel.2.1, lt_of_lt_of_le hn_pos hsel.2.2.2.1, hsel.2.2.2.2, k, hk_rem, hsel.2.2.1,
    fun ℓ hℓ ↦ ?_⟩
  -- Compare densities using `hq_opt`:
  have hℓ_mem : labelHullPoint (st.mCnt ℓ) (st.nCnt ℓ) ℓ ∈ st.hull.points := by
    rw [← List.mem_toFinset, hMicro.2.2.2.2.2.2.2]; exact Finset.mem_image_of_mem _ hℓ
  have hopt := hq_opt _ hℓ_mem
  rw [← hk_eq] at hopt
  have hE_or : ∀ x : L, G.inducedEdges indOr (insert x st.A) =
      G.inducedEdges indOr st.A ∪ (G.edgesOfLabel x \ G.inducedEdges indOr st.A) := fun x ↦ by
    ext e
    simp only [EdgeLabeledGraph.mem_inducedEdges, EdgeLabeledGraph.mem_edgesOfLabel,
      Finset.mem_union, Finset.mem_sdiff, indOr_eq_true_iff, Finset.Nonempty, Finset.mem_inter,
      Finset.mem_insert]
    constructor
    · rintro ⟨he, y, rfl | hyA, hyL⟩
      · by_cases h : e ∈ G.graph.edgeFinset ∧ ∃ z, z ∈ st.A ∧ z ∈ G.lab e
        · exact Or.inl h
        · exact Or.inr ⟨⟨he, hyL⟩, h⟩
      · exact Or.inl ⟨he, y, hyA, hyL⟩
    · rintro (⟨he, y, hyA, hyL⟩ | ⟨⟨he, hx⟩, _⟩)
      · exact ⟨he, y, Or.inr hyA, hyL⟩
      · exact ⟨he, x, Or.inl rfl, hx⟩
  have hcnt : ∀ x : L,
      st.m + st.mCnt x = (G.inducedEdges indOr (insert x st.A)).card ∧
      st.n + st.nCnt x = (G.inducedVertices indOr (insert x st.A)).card := fun x ↦ by
    constructor
    · rw [hMicro.2.1, hMicro.2.2.2.2.1 x, hE_or x,
        Finset.card_union_of_disjoint Finset.disjoint_sdiff]
    · rw [hMicro.2.2.2.1, hMicro.2.2.2.2.2.1 x, hMicro.2.2.1]
      have hV_or : G.inducedVertices indOr (insert x st.A) =
          incidentVertices (G.inducedEdges indOr st.A) ∪
            (G.verticesOfLabel x \ incidentVertices (G.inducedEdges indOr st.A)) := by
        rw [EdgeLabeledGraph.inducedVertices_eq_incidentVertices,
          EdgeLabeledGraph.verticesOfLabel_eq_incidentVertices]
        have hE_u : G.inducedEdges indOr (insert x st.A) =
            G.inducedEdges indOr st.A ∪ G.edgesOfLabel x := by
          rw [hE_or x, Finset.union_sdiff_self_eq_union]
        rw [hE_u, incidentVertices_union, Finset.union_sdiff_self_eq_union]
      rw [hV_or, Finset.card_union_of_disjoint Finset.disjoint_sdiff]
  have hdens : ∀ x : L, G.inducedDensity indOr (insert x st.A) =
      (((st.m : ℚ) : ℝ) + ((labelHullPoint (st.mCnt x) (st.nCnt x) x).x : ℝ)) /
        (((st.n : ℚ) : ℝ) + ((labelHullPoint (st.mCnt x) (st.nCnt x) x).y : ℝ)) := fun x ↦ by
    rw [EdgeLabeledGraph.inducedDensity_eq_edgeDensity, edgeDensity_eq_div]
    have hV_eq : (incidentVertices (G.inducedEdges indOr (insert x st.A))).card =
        st.n + st.nCnt x := (hcnt x).2.symm
    have hE_eq : (G.inducedEdges indOr (insert x st.A)).card = st.m + st.mCnt x := (hcnt x).1.symm
    simp only [hE_eq, hV_eq, labelHullPoint]
    push_cast
    rfl
  rw [hdens ℓ, hdens k]
  exact hopt

omit [LinearOrder V] [Fintype L] in
/-- Helper: for a singleton label `{ℓ}`, `G.inducedEdges indOr {ℓ} = G.edgesOfLabel ℓ`. -/
private lemma inducedEdges_indOr_singleton (G : EdgeLabeledGraph V L) [DecidableRel G.graph.Adj]
    (ℓ : L) : G.inducedEdges indOr {ℓ} = G.edgesOfLabel ℓ := by
  ext e
  simp only [EdgeLabeledGraph.mem_inducedEdges, EdgeLabeledGraph.mem_edgesOfLabel,
    indOr_eq_true_iff, Finset.Nonempty, Finset.mem_inter, Finset.mem_singleton]
  exact ⟨fun ⟨he, _, hx, hxl⟩ ↦ ⟨he, hx ▸ hxl⟩, fun ⟨he, hℓ⟩ ↦ ⟨he, ℓ, rfl, hℓ⟩⟩

/-- **Theorem 5 (`main.tex:564-573`, unconditional form)**: `GreedyOr` returns a label subset with
density at least `0` (`∅`) and every singleton `{ℓ}`, in
`O((p + |L|) log²(|L| + 1) + |V| + |E|)` time. -/
theorem greedyOr_spec (G : EdgeLabeledGraph V L) [DecidableRel G.graph.Adj] :
    let res := greedyOr G
    let logL := Nat.log 2 (Fintype.card L + 1)
    0 ≤ G.inducedDensity indOr res.1 ∧
      (∀ ℓ : L, G.inducedDensity indOr {ℓ} ≤ G.inducedDensity indOr res.1) ∧
      res.2 ≤ Fintype.card V + 4 * G.graph.edgeFinset.card +
        (6420 * (logL + 1) ^ 2) * Fintype.card L +
        (9604 * (logL + 1) ^ 2) * G.edgeLabelPairs + 2 := by
  set B := 800 * (Nat.log 2 (Fintype.card L + 2) + 1) ^ 2 + 1
  set logL := Nat.log 2 (Fintype.card L + 1)
  have hsq4 : (Nat.log 2 (Fintype.card L + 2) + 1) ^ 2 ≤ 4 * (logL + 1) ^ 2 :=
    log2_add_two_sq_le (Fintype.card L)
  have hB_le : B ≤ 3201 * (logL + 1) ^ 2 := by
    have h1 : 1 ≤ (logL + 1) ^ 2 := Nat.one_le_pow 2 _ (Nat.succ_pos _)
    omega
  have hlog2_le : 2 * Nat.log 2 (Fintype.card L + 2) ≤ 4 * (logL + 1) ^ 2 := by
    have h1 : Nat.log 2 (Fintype.card L + 2) ≤ 2 * (logL + 1) := by
      have := log2_add_two_le (Fintype.card L); omega
    have h2 : logL + 1 ≤ (logL + 1) ^ 2 := Nat.le_self_pow (by decide) _
    omega
  -- Prove by induction on `steps` that `disjLoop` preserves `DisjInv` and `0 < n`:
  have hloop : ∀ (steps : ℕ) (st : DisjState V L),
      DisjInv G st → st.remLabels.card = steps → 0 < st.n →
      let fin := disjLoop G steps st
      DisjInv G fin ∧ fin.remLabels = ∅ ∧ st.bestScore ≤ fin.bestScore := by
    intro steps
    induction steps with
    | zero =>
      intro st hinv hcard _
      exact ⟨hinv, Finset.card_eq_zero.mp hcard, le_rfl⟩
    | succ m ih =>
      intro st hinv hcard hn_pos
      have hne : st.remLabels.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨hinv1, hcard1, hn1, hbest1, _, _, _⟩ := disjStep_spec G hinv hne hn_pos
      obtain ⟨hfin, hemp, hle⟩ := ih (disjStep G st) hinv1 (by omega) hn1
      exact ⟨hfin, hemp, le_trans hbest1 hle⟩
  unfold greedyOr
  dsimp only
  set st0 := disjInit G
  set allL := (Finset.univ : Finset L).sort (· ≤ ·)
  set f0 : L → ℚ := fun ℓ ↦ ratDensity (st0.mCnt ℓ) (st0.nCnt ℓ)
  have hinit := disjInit_inv G
  have hallL_len : allL.length = Fintype.card L := by rw [Finset.length_sort, Finset.card_univ]
  cases harg : argmaxList f0 allL with
  | none =>
    have hL0 : Fintype.card L = 0 := by
      by_contra hne
      have hall_ne : allL ≠ [] := fun h ↦ hne (by rw [← hallL_len, h]; rfl)
      obtain ⟨k, _, hk, _⟩ := argmaxList_spec f0 allL hall_ne
      rw [harg] at hk; cases hk
    have hwork0 := hinit.2.2.2.2.2.2.2.2
    simp only [st0, disjInit, Finset.card_empty, mul_zero, Finset.sum_empty,
      EdgeLabeledGraph.inducedEdges_indOr_empty, add_zero] at hwork0 ⊢
    refine ⟨by simp [EdgeLabeledGraph.inducedDensity_eq_edgeDensity, edgeDensity_eq_div,
        incidentVertices_empty],
      fun ℓ ↦ absurd (Fintype.card_pos_iff.mpr ⟨ℓ⟩) (by omega), ?_⟩
    have hL0_eq : Fintype.card L = 0 := hL0
    rw [hL0_eq] at hwork0
    omega
  | some k0 =>
    have hall_ne : allL ≠ [] := by
      intro hemp; rw [hemp] at harg; simp [argmaxList] at harg
    obtain ⟨k', _, hk'_eq, hk'_max⟩ := argmaxList_spec f0 allL hall_ne
    rw [harg] at hk'_eq
    have hk0_eq : k' = k0 := Option.some.inj hk'_eq.symm
    subst hk0_eq
    dsimp only
    split_ifs with hm0
    · -- Every label induces 0 edges!
      have hall0 : ∀ ℓ : L, (G.edgesOfLabel ℓ).card = 0 := fun ℓ ↦ by
        by_contra hne0
        have hpos : 0 < (G.edgesOfLabel ℓ).card := Nat.pos_of_ne_zero hne0
        have hVpos : 0 < (G.verticesOfLabel ℓ).card :=
          card_incidentVertices_pos (Finset.card_pos.mp hpos)
        have hf_pos : (0 : ℚ) < f0 ℓ := by
          simp only [f0, st0, disjInit, ratDensity_eq_ite, Nat.ne_of_gt hVpos, ↓reduceIte]
          exact div_pos (by exact_mod_cast hpos) (by exact_mod_cast hVpos)
        have hle := hk'_max ℓ (by simp [allL])
        have hfk0 : f0 k' = 0 := by
          simp only [f0, ratDensity_eq_ite, hm0, Nat.cast_zero, zero_div, ite_self]
        linarith
      have hwork0 := hinit.2.2.2.2.2.2.2.2
      simp only [disjInit, Finset.card_empty, mul_zero, Finset.sum_empty,
        EdgeLabeledGraph.inducedEdges_indOr_empty, add_zero] at hwork0
      refine ⟨by simp [st0, disjInit, EdgeLabeledGraph.inducedDensity_eq_edgeDensity,
          edgeDensity_eq_div, incidentVertices_empty], fun ℓ ↦ ?_, ?_⟩
      · have hE0 : G.inducedEdges indOr {ℓ} = ∅ := by
          rw [inducedEdges_indOr_singleton]
          exact Finset.card_eq_zero.mp (hall0 ℓ)
        simp [st0, disjInit, EdgeLabeledGraph.inducedDensity_eq_edgeDensity, hE0,
          edgeDensity_eq_div, incidentVertices_empty]
      · have h1 : (B + 2) + 1 ≤ 6420 * (logL + 1) ^ 2 := by
          have : 1 ≤ (logL + 1) ^ 2 := Nat.one_le_pow 2 _ (Nat.succ_pos _)
          omega
        have h2 : Fintype.card L * (B + 2) + allL.length = Fintype.card L * (B + 3) := by
          rw [hallL_len]; ring
        have h3 : Fintype.card L * (B + 3) ≤ (6420 * (logL + 1) ^ 2) * Fintype.card L := by
          rw [mul_comm]; exact Nat.mul_le_mul_right _ (by omega)
        change (disjInit G).work + allL.length + 1 ≤ _
        dsimp only [B, disjInit] at h2 h3 ⊢
        omega
    · -- `0 < st0.mCnt k'`, so `st1` has `0 < st1.n`!
      have hLpos : 0 < Fintype.card L := Fintype.card_pos_iff.mpr ⟨k'⟩
      have hst0_extra : st0.work + allL.length ≤ Fintype.card V + G.graph.edgeFinset.card +
          Fintype.card L * (B + 2) := by
        -- `buildDynamicHull_spec` bounds `st0.work ≤ |V| + |E| + |L| + |L| * C`, with `C ≤ B`.
        obtain ⟨_, _, hVis⟩ := buildDynamicHull_spec
          (fun ℓ ↦ (G.edgesOfLabel ℓ).card) (fun ℓ ↦ (G.verticesOfLabel ℓ).card) allL
        rw [hallL_len] at hVis
        have hElen : G.sortedEdges.length = G.graph.edgeFinset.card := G.length_sortedEdges
        set C := 400 * (Nat.log 2 (Fintype.card L + 2) + 1) ^ 2 + 1
        have h1 : Fintype.card L + Fintype.card L * C + Fintype.card L =
            Fintype.card L * (C + 2) := by ring
        have h2 : Fintype.card L * (C + 2) ≤ Fintype.card L * (B + 2) :=
          Nat.mul_le_mul_left _ (by omega)
        change (disjInit G).work + allL.length ≤ _
        unfold disjInit
        dsimp only
        rw [hElen, hallL_len]
        dsimp only [C, B, allL] at h1 h2 hVis ⊢
        omega
      -- Use a clean adjusted initial state `st0'` absorbing `allL.length` into `st0.work`:
      have hinv_k0 : DisjInv G { st0 with work := st0.work + allL.length } := by
        refine ⟨hinit.1, hinit.2.1, hinit.2.2.1, hinit.2.2.2.1, hinit.2.2.2.2.1,
          hinit.2.2.2.2.2.1, hinit.2.2.2.2.2.2.1, hinit.2.2.2.2.2.2.2.1, ?_⟩
        dsimp only
        simp only [st0, disjInit, Finset.card_empty, mul_zero, Finset.sum_empty,
          EdgeLabeledGraph.inducedEdges_indOr_empty, add_zero]
        exact hst0_extra
      have hsel_eq : disjSelectLabel G st0 k' allL.length =
          disjSelectLabel G { st0 with work := st0.work + allL.length } k' 0 := by
        unfold disjSelectLabel; simp only [add_zero]
      rw [hsel_eq]
      obtain ⟨hinv1, hcard1, hA1, _, _⟩ := disjSelectLabel_spec G hinv_k0
        (by simp [st0, disjInit]) 0 (Nat.zero_le _)
      set st1 := disjSelectLabel G { st0 with work := st0.work + allL.length } k' 0
      have hA1_sing : st1.A = {k'} := by
        rw [hA1]; rfl
      have hn1_pos : 0 < st1.n := by
        have hM1 := hinv1.2.2.2.2.1
        rw [hM1.2.2.2.1, hM1.2.2.1, hA1_sing, inducedEdges_indOr_singleton]
        exact card_incidentVertices_pos (Finset.card_pos.mp (Nat.pos_of_ne_zero hm0))
      have hrem1_card : st1.remLabels.card = Fintype.card L - 1 := by
        have h0 : ({ st0 with work := st0.work + allL.length } : DisjState V L).remLabels.card =
            Fintype.card L := by simp [st0, disjInit]
        omega
      obtain ⟨hfin, _, hle_fin⟩ := hloop (Fintype.card L - 1) st1 hinv1 hrem1_card hn1_pos
      obtain ⟨_, _, _, _, _, hBestEq, hBest0, _, hWork⟩ := hfin
      set fin := disjLoop G (Fintype.card L - 1) st1
      have hsing : ∀ ℓ : L,
          ratDensity (G.inducedEdges indOr {ℓ}).card (G.inducedVertices indOr {ℓ}).card ≤
            fin.bestScore := fun ℓ ↦ by
        have h1 : f0 ℓ ≤ f0 k' := hk'_max ℓ (by simp [allL])
        have hf_eq : ∀ x : L, f0 x =
            ratDensity (G.inducedEdges indOr {x}).card (G.inducedVertices indOr {x}).card :=
          fun x ↦ by
            simp only [f0, st0, disjInit, inducedEdges_indOr_singleton,
              EdgeLabeledGraph.inducedVertices_eq_incidentVertices,
              EdgeLabeledGraph.verticesOfLabel_eq_incidentVertices]
        have h2 : ratDensity (G.inducedEdges indOr {k'}).card
            (G.inducedVertices indOr {k'}).card ≤ st1.bestScore := by
          have := hinv1.2.2.2.2.2.2.2.1
          rwa [hA1_sing] at this
        rw [hf_eq ℓ, hf_eq k'] at h1
        exact (h1.trans h2).trans hle_fin
      have hA_le : fin.A.card ≤ Fintype.card L := Finset.card_le_univ _
      have hE_le : (G.inducedEdges indOr fin.A).card ≤ G.graph.edgeFinset.card :=
        Finset.card_le_card (G.inducedEdges_subset _ _)
      have hp_le : ∑ e ∈ G.inducedEdges indOr fin.A, (G.lab e).card ≤ G.edgeLabelPairs :=
        Finset.sum_le_sum_of_subset (G.inducedEdges_subset _ _)
      have hv_le : ∑ v ∈ fin.visVerts, (G.incidentLabels v).card ≤ 2 * G.edgeLabelPairs :=
        (Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans G.sum_card_incidentLabels_le
      refine ⟨?_, fun ℓ ↦ ?_, ?_⟩
      · have h : (0 : ℝ) ≤ (ratDensity (G.inducedEdges indOr fin.bestA).card
            (G.inducedVertices indOr fin.bestA).card : ℝ) := by
          exact_mod_cast (hBestEq ▸ hBest0)
        simpa only [EdgeLabeledGraph.inducedDensity_eq_edgeDensity,
          EdgeLabeledGraph.inducedVertices_eq_incidentVertices, ratDensity_cast] using h
      · have h : (ratDensity (G.inducedEdges indOr {ℓ}).card
            (G.inducedVertices indOr {ℓ}).card : ℝ) ≤
            (ratDensity (G.inducedEdges indOr fin.bestA).card
              (G.inducedVertices indOr fin.bestA).card : ℝ) := by
          exact_mod_cast (hBestEq ▸ hsing ℓ)
        simpa only [EdgeLabeledGraph.inducedDensity_eq_edgeDensity,
          EdgeLabeledGraph.inducedVertices_eq_incidentVertices, ratDensity_cast] using h
      · have hL_coef : (B + 2) + (B + 2 * Nat.log 2 (Fintype.card L + 2) + 1) ≤
            6420 * (logL + 1) ^ 2 := by
          have : 1 ≤ (logL + 1) ^ 2 := Nat.one_le_pow 2 _ (Nat.succ_pos _)
          omega
        have h1 : Fintype.card L * (B + 2) +
            (B + 2 * Nat.log 2 (Fintype.card L + 2) + 1) * fin.A.card ≤
            (6420 * (logL + 1) ^ 2) * Fintype.card L := by
          have h1a : (B + 2 * Nat.log 2 (Fintype.card L + 2) + 1) * fin.A.card ≤
              (B + 2 * Nat.log 2 (Fintype.card L + 2) + 1) * Fintype.card L :=
            Nat.mul_le_mul_left _ hA_le
          have h1b : Fintype.card L * (B + 2) +
              (B + 2 * Nat.log 2 (Fintype.card L + 2) + 1) * Fintype.card L =
              ((B + 2) + (B + 2 * Nat.log 2 (Fintype.card L + 2) + 1)) * Fintype.card L := by
            ring
          have h1c := Nat.mul_le_mul_right (Fintype.card L) hL_coef
          omega
        have h2 : B * (∑ e ∈ G.inducedEdges indOr fin.A, (G.lab e).card) +
            B * (∑ v ∈ fin.visVerts, (G.incidentLabels v).card) ≤
            (9604 * (logL + 1) ^ 2) * G.edgeLabelPairs := by
          have h2a := Nat.mul_le_mul_left B hp_le
          have h2b := Nat.mul_le_mul_left B hv_le
          have h2c : B * G.edgeLabelPairs + B * (2 * G.edgeLabelPairs) =
              (3 * B) * G.edgeLabelPairs := by ring
          have h2d := Nat.mul_le_mul_right G.edgeLabelPairs (show 3 * B ≤ 9604 * (logL + 1) ^ 2 by
            omega)
          omega
        dsimp only [B] at h1 h2
        omega

/-- **Theorem 5 (`main.tex:564-573`)**: when every label appears on at least one edge (`|L| ≤ p`),
`GreedyOr` runs in `O(p log²(|L| + 1) + |V| + |E|)` time. -/
theorem greedyOr_time_of_activeLabels (G : EdgeLabeledGraph V L) [DecidableRel G.graph.Adj]
    (hactive : ∀ ℓ : L, (G.edgesOfLabel ℓ).Nonempty) :
    (greedyOr G).2 ≤
      16024 * (G.edgeLabelPairs * (Nat.log 2 (Fintype.card L + 1) + 1) ^ 2 +
        Fintype.card V + G.graph.edgeFinset.card) + 2 := by
  have hwork := (greedyOr_spec G).2.2
  have hLp := G.card_labels_le_edgeLabelPairs hactive
  set logL := Nat.log 2 (Fintype.card L + 1)
  have h1 : (6420 * (logL + 1) ^ 2) * Fintype.card L ≤
      (6420 * (logL + 1) ^ 2) * G.edgeLabelPairs := Nat.mul_le_mul_left _ hLp
  have h2 : (6420 * (logL + 1) ^ 2) * G.edgeLabelPairs +
      (9604 * (logL + 1) ^ 2) * G.edgeLabelPairs =
      16024 * (G.edgeLabelPairs * (logL + 1) ^ 2) := by ring
  omega

end DisjunctiveGreedy

end Papers.arxiv_2210_10583
