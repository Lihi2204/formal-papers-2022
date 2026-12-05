module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: You Peng, Xuemin Lin, Michael Yu, Wenjie
   Zhang, Lu Qin, "TDB: Breaking All Hop-Constrained Cycles in Billion-Scale Directed Graphs",
   arXiv:2209.05909, https://arxiv.org/abs/2209.05909. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.FeedbackVertexSet
public import CslibFrontier.Computability.PCP.Approximation.IndependentSet
public import CslibFrontier.Computability.PCP.Approximation.SetCover.ApproxReduction
public import Papers.arxiv_2209_05909.Defs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-!
# NP-Hardness and Vertex-Cover Approximation Reduction for Hop-Constrained Cycle Cover

This module formalizes **Theorem 2 (`the:np_opt`, `main.tex:785-796`)** of Peng, Lin, Yu, Zhang,
and Qin, *"TDB: Breaking All Hop-Constrained Cycles in Billion-Scale Directed Graphs"*
(`arXiv:2209.05909`), together with the exact approximation-preserving and gap-problem reductions
from `VertexCover` to Hop-Constrained Cycle Cover (covering the `k = 3` inapproximability case and
yielding unconditional PCP-based `APX`-hardness for every `k ≥ 3`):

## Main definitions

* `Papers.arxiv_2209_05909.graphToDigraph`: bridge from `Cslib.Complexity.Graph` to `Digraph ℕ`.
* `Papers.arxiv_2209_05909.IsBoundedCycleCover`, `Papers.arxiv_2209_05909.optCycleCoverSize`:
  bounded-length cycle covers and optimal cover size on encoded directed graphs.
* `Papers.arxiv_2209_05909.HopConstrainedCycleCover`: fixed-`k` decision problem (`3 ≤ |c| ≤ k`).
* `Papers.arxiv_2209_05909.GapHopConstrainedCycleCover`,
  `Papers.arxiv_2209_05909.GapBoundedCycleFVS`,
  `Papers.arxiv_2209_05909.GapAllBoundedCycleFVS`: gap promise problems.
* `Papers.arxiv_2209_05909.minVertexCover`,
  `Papers.arxiv_2209_05909.minHopConstrainedCycleCover`,
  `Papers.arxiv_2209_05909.minBoundedCycleFVS`,
  `Papers.arxiv_2209_05909.minAllBoundedCycleFVS`: `MinOptProblem` views.
* `Papers.arxiv_2209_05909.triangleSubdivide`, `Papers.arxiv_2209_05909.vertexCoverToHCC`:
  the virtual-vertex edge-subdivision reduction (`main.tex:790-796`).

## Main results

* `Papers.arxiv_2209_05909.optCycleCoverSize_triangleSubdivide`: exact optimum preservation
  `optCycleCoverSize 3 k (triangleSubdivide G) = G.vertexCoverNum` for every `k ≥ 3`.
* `Papers.arxiv_2209_05909.hopConstrainedCycleCover_npHard`: **Theorem 2 (`the:np_opt`,
  `main.tex:785-796`)**, `HopConstrainedCycleCover k` is `NP`-hard for every `k ≥ 3`.
* `Papers.arxiv_2209_05909.approxPreservingReducible_vertexCover_hopConstrained`: exact `ρ ↦ ρ`
  approximation-preserving reduction from `VertexCover` to `HopConstrainedCycleCover k` (`k ≥ 3`).
* `Papers.arxiv_2209_05909.gapHopConstrainedCycleCover_npHard`: unconditional PCP-based
  `APX`-hardness from `Cslib.Complexity.GapVertexCover_npHard` for every `k ≥ 3`.
-/

public section

namespace Papers.arxiv_2209_05909

open Cslib.Complexity Cslib.Complexity.Graph Turing.MultiTapeTM ComputableInPolyTime

/-! ### Bridge between `Cslib.Complexity.Graph` and `Digraph ℕ` -/

/-- Interpret an encoded `Cslib.Complexity.Graph` as a `Digraph ℕ` via its declared arc relation
`DirAdj`. -/
@[expose]
def graphToDigraph (G : Cslib.Complexity.Graph) : Digraph ℕ where
  Adj := G.DirAdj

theorem isSimpleCycle_graphToDigraph_iff {G : Cslib.Complexity.Graph} {c : List ℕ} :
    IsSimpleCycle (graphToDigraph G) c ↔ G.IsDirCycle c := by
  rw [isSimpleCycle_iff, isDirCycle_iff]
  rfl

theorem graphToDigraph_deleteVerts (G : Cslib.Complexity.Graph) (R : Finset ℕ) :
    graphToDigraph (G.deleteVerts R) = deleteVerts (graphToDigraph G) (R : Set ℕ) := by
  ext u v
  rw [deleteVerts_adj]
  simp only [graphToDigraph, dirAdj_deleteVerts, Finset.mem_coe]

/-- A finite set `R` of declared vertices of `G` hitting every simple directed cycle of length
between `lo` and `hi` (inclusive). -/
def IsBoundedCycleCover (G : Cslib.Complexity.Graph) (lo hi : ℕ) (R : Finset ℕ) : Prop :=
  (∀ v ∈ R, v ∈ G.vertices) ∧
    ∀ c, G.IsDirCycle c → lo ≤ c.length → c.length ≤ hi → ∃ v ∈ c, v ∈ R

theorem isBoundedCycleCover_iff {G : Cslib.Complexity.Graph} {lo hi : ℕ} {R : Finset ℕ} :
    IsBoundedCycleCover G lo hi R ↔
      (∀ v ∈ R, v ∈ G.vertices) ∧
        ∀ c, G.IsDirCycle c → lo ≤ c.length → c.length ≤ hi → ∃ v ∈ c, v ∈ R :=
  Iff.rfl

theorem isBoundedCycleCover_vertices (G : Cslib.Complexity.Graph) (lo hi : ℕ) :
    IsBoundedCycleCover G lo hi G.vertices.toFinset := by
  refine ⟨fun v hv => List.mem_toFinset.1 hv, fun c hc _ _ => ?_⟩
  obtain ⟨v, hvc⟩ := List.exists_mem_of_ne_nil c hc.1
  exact ⟨v, hvc, List.mem_toFinset.2 (hc.2.2.1 v hvc)⟩

theorem isBoundedCycleCover_iff_hopCover {G : Cslib.Complexity.Graph} {k : ℕ} {R : Finset ℕ} :
    IsBoundedCycleCover G 3 k R ↔
      (∀ v ∈ R, v ∈ G.vertices) ∧ IsHopConstrainedCycleCover (graphToDigraph G) k (R : Set ℕ) := by
  rw [isBoundedCycleCover_iff, isHopConstrainedCycleCover_iff]
  simp only [isConstrainedCycle_iff, isSimpleCycle_graphToDigraph_iff, Finset.mem_coe, and_imp]

/-- Minimum cardinality of a bounded-cycle cover of `G` for cycles of length in `[lo, hi]`. -/
noncomputable def optCycleCoverSize (lo hi : ℕ) (G : Cslib.Complexity.Graph) : ℕ := by
  classical
  exact Nat.find (⟨G.vertices.toFinset.card, G.vertices.toFinset,
    isBoundedCycleCover_vertices G lo hi, le_rfl⟩ :
      ∃ n, ∃ R : Finset ℕ, IsBoundedCycleCover G lo hi R ∧ R.card ≤ n)

theorem exists_optCycleCoverSize (lo hi : ℕ) (G : Cslib.Complexity.Graph) :
    ∃ R : Finset ℕ, IsBoundedCycleCover G lo hi R ∧ R.card = optCycleCoverSize lo hi G := by
  classical
  have hspec := Nat.find_spec (⟨G.vertices.toFinset.card, G.vertices.toFinset,
    isBoundedCycleCover_vertices G lo hi, le_rfl⟩ :
      ∃ n, ∃ R : Finset ℕ, IsBoundedCycleCover G lo hi R ∧ R.card ≤ n)
  obtain ⟨R, hR, hcard⟩ := hspec
  have hge : optCycleCoverSize lo hi G ≤ R.card := Nat.find_min' _ ⟨R, hR, le_rfl⟩
  exact ⟨R, hR, le_antisymm hcard hge⟩

theorem optCycleCoverSize_le {lo hi : ℕ} {G : Cslib.Complexity.Graph} {R : Finset ℕ}
    (hR : IsBoundedCycleCover G lo hi R) : optCycleCoverSize lo hi G ≤ R.card := by
  classical
  exact Nat.find_min' _ ⟨R, hR, le_rfl⟩

theorem optCycleCoverSize_le_iff {lo hi : ℕ} {G : Cslib.Complexity.Graph} {s : ℕ} :
    optCycleCoverSize lo hi G ≤ s ↔
      ∃ R : Finset ℕ, IsBoundedCycleCover G lo hi R ∧ R.card ≤ s := by
  constructor
  · intro h
    obtain ⟨R, hR, hcard⟩ := exists_optCycleCoverSize lo hi G
    exact ⟨R, hR, hcard ▸ h⟩
  · rintro ⟨R, hR, hcard⟩
    exact (optCycleCoverSize_le hR).trans hcard

/-- The fixed-`k` decision problem **Hop-Constrained Cycle Cover** (`main.tex:785-789`):
directed graphs `(G, s)` admitting a hop-constrained cycle cover (`3 ≤ |c| ≤ k`) of size at most
`s`. -/
@[expose]
def HopConstrainedCycleCover (k : ℕ) : Set FeedbackVertexSetInstance :=
  {x | ∃ R : Finset ℕ, IsBoundedCycleCover x.graph 3 k R ∧ R.card ≤ x.bound}

theorem mem_hopConstrainedCycleCover_iff {k : ℕ} {G : Cslib.Complexity.Graph} {s : ℕ} :
    (⟨G, s⟩ : FeedbackVertexSetInstance) ∈ HopConstrainedCycleCover k ↔
      optCycleCoverSize 3 k G ≤ s :=
  optCycleCoverSize_le_iff.symm

/-- Gap promise problem for **Hop-Constrained Cycle Cover** (`3 ≤ |c| ≤ k`) with ratio `r`. -/
@[expose]
noncomputable def GapHopConstrainedCycleCover (k : ℕ) (r : ℝ) :
    PromiseProblem FeedbackVertexSetInstance :=
  PromiseProblem.gapMin (fun x => (optCycleCoverSize 3 k x.graph : ℝ))
    (fun x => (x.bound : ℝ)) (fun x => r * (x.bound : ℝ))

/-- Gap promise problem for **Bounded-Cycle Feedback Vertex Set** (`2 ≤ |c| ≤ k`) with ratio
`r`. -/
@[expose]
noncomputable def GapBoundedCycleFVS (k : ℕ) (r : ℝ) :
    PromiseProblem FeedbackVertexSetInstance :=
  PromiseProblem.gapMin (fun x => (optCycleCoverSize 2 k x.graph : ℝ))
    (fun x => (x.bound : ℝ)) (fun x => r * (x.bound : ℝ))

/-- Gap promise problem for **All-Bounded-Cycle Feedback Vertex Set** (`1 ≤ |c| ≤ k`) with ratio
`r`. -/
@[expose]
noncomputable def GapAllBoundedCycleFVS (k : ℕ) (r : ℝ) :
    PromiseProblem FeedbackVertexSetInstance :=
  PromiseProblem.gapMin (fun x => (optCycleCoverSize 1 k x.graph : ℝ))
    (fun x => (x.bound : ℝ)) (fun x => r * (x.bound : ℝ))

theorem mem_yes_gapHopConstrainedCycleCover_iff {k : ℕ} {r : ℝ} {x : FeedbackVertexSetInstance} :
    x ∈ (GapHopConstrainedCycleCover k r).yes ↔
      (optCycleCoverSize 3 k x.graph : ℝ) ≤ (x.bound : ℝ) :=
  PromiseProblem.mem_yes_gapMin

theorem mem_no_gapHopConstrainedCycleCover_iff {k : ℕ} {r : ℝ} {x : FeedbackVertexSetInstance} :
    x ∈ (GapHopConstrainedCycleCover k r).no ↔
      r * (x.bound : ℝ) ≤ (optCycleCoverSize 3 k x.graph : ℝ) ∧
        (x.bound : ℝ) < r * (x.bound : ℝ) :=
  PromiseProblem.mem_no_gapMin

theorem mem_yes_gapBoundedCycleFVS_iff {k : ℕ} {r : ℝ} {x : FeedbackVertexSetInstance} :
    x ∈ (GapBoundedCycleFVS k r).yes ↔
      (optCycleCoverSize 2 k x.graph : ℝ) ≤ (x.bound : ℝ) :=
  PromiseProblem.mem_yes_gapMin

theorem mem_no_gapBoundedCycleFVS_iff {k : ℕ} {r : ℝ} {x : FeedbackVertexSetInstance} :
    x ∈ (GapBoundedCycleFVS k r).no ↔
      r * (x.bound : ℝ) ≤ (optCycleCoverSize 2 k x.graph : ℝ) ∧
        (x.bound : ℝ) < r * (x.bound : ℝ) :=
  PromiseProblem.mem_no_gapMin

/-- Minimization problem view of **Vertex Cover** on encoded graphs. -/
@[expose]
noncomputable def minVertexCover : MinOptProblem Cslib.Complexity.Graph (List ℕ) where
  IsValid _ := True
  Feasible G C :=
    ∀ u ∈ G.vertices, ∀ v ∈ G.vertices, G.toSimpleGraph.Adj u v → u ∈ C ∨ v ∈ C
  cost G C := ((C.filter fun v => decide (v ∈ G.vertices)).toFinset.card : ℝ)
  opt G := (G.vertexCoverNum : ℝ)
  opt_le G C _ hC := by
    norm_cast
    let S := (C.filter fun v => decide (v ∈ G.vertices)).toFinset
    have hmem : (⟨G, S.card⟩ : VertexCoverInstance) ∈ Cslib.Complexity.VertexCover := by
      refine mem_VertexCover_iff_mk.2 ⟨S, ?_, ?_, rfl⟩
      · intro v hv
        exact of_decide_eq_true (List.mem_filter.1 (List.mem_toFinset.1 hv)).2
      · intro u hu v hv huv
        rcases hC u hu v hv huv with huC | hvC
        · exact Or.inl (List.mem_toFinset.2 (List.mem_filter.2 ⟨huC, decide_eq_true hu⟩))
        · exact Or.inr (List.mem_toFinset.2 (List.mem_filter.2 ⟨hvC, decide_eq_true hv⟩))
    exact Graph.vertexCoverNum_le_of_mem_VertexCover hmem
  exists_opt G _ := by
    obtain ⟨S, hSV, hS, hcard⟩ := mem_VertexCover_iff_mk.1 G.vertexCoverNum_mem_VertexCover
    refine ⟨S.toList, fun u hu v hv huv => by
        simpa only [Finset.mem_toList] using hS u hu v hv huv, ?_⟩
    norm_cast
    have hfilt : (S.toList.filter fun v => decide (v ∈ G.vertices)).toFinset = S := by
      ext v
      simp only [List.mem_toFinset, List.mem_filter, Finset.mem_toList, decide_eq_true_eq]
      exact ⟨fun h => h.1, fun hv => ⟨hv, hSV v hv⟩⟩
    rw [hfilt, hcard]

/-- Minimization problem view of covering all simple directed cycles of length in `[lo, hi]`. -/
@[expose]
noncomputable def minCycleCover (lo hi : ℕ) : MinOptProblem Cslib.Complexity.Graph (List ℕ) where
  IsValid _ := True
  Feasible G C :=
    IsBoundedCycleCover G lo hi (C.filter fun v => decide (v ∈ G.vertices)).toFinset
  cost G C := ((C.filter fun v => decide (v ∈ G.vertices)).toFinset.card : ℝ)
  opt G := (optCycleCoverSize lo hi G : ℝ)
  opt_le _ _ _ hC := by
    norm_cast
    exact optCycleCoverSize_le hC
  exists_opt G _ := by
    obtain ⟨R, hR, hcard⟩ := exists_optCycleCoverSize lo hi G
    have hfilt : (R.toList.filter fun v => decide (v ∈ G.vertices)).toFinset = R := by
      ext v
      simp only [List.mem_toFinset, List.mem_filter, Finset.mem_toList, decide_eq_true_eq]
      exact ⟨fun h => h.1, fun hv => ⟨hv, hR.1 v hv⟩⟩
    refine ⟨R.toList, ?_, ?_⟩
    · simpa only [hfilt] using hR
    · norm_cast
      rw [hfilt, hcard]

/-- Minimization problem for **Hop-Constrained Cycle Cover** (`3 ≤ |c| ≤ k`). -/
@[expose]
noncomputable def minHopConstrainedCycleCover (k : ℕ) :
    MinOptProblem Cslib.Complexity.Graph (List ℕ) :=
  minCycleCover 3 k

/-- Minimization problem for **Bounded-Cycle FVS** (`2 ≤ |c| ≤ k`). -/
@[expose]
noncomputable def minBoundedCycleFVS (k : ℕ) : MinOptProblem Cslib.Complexity.Graph (List ℕ) :=
  minCycleCover 2 k

/-- Minimization problem for **All-Bounded-Cycle FVS** (`1 ≤ |c| ≤ k`). -/
@[expose]
noncomputable def minAllBoundedCycleFVS (k : ℕ) : MinOptProblem Cslib.Complexity.Graph (List ℕ) :=
  minCycleCover 1 k

/-! ### Theorem 2 (`the:np_opt`, `main.tex:785-796`): Edge-subdivision reduction -/

/-- Declared non-loop edges of `G`: edges `(u, v) ∈ G.edges` with `u, v ∈ G.vertices` and
`u ≠ v`. -/
@[expose]
def declaredNonLoopEdges (G : Cslib.Complexity.Graph) : List (ℕ × ℕ) :=
  G.edges.filter fun e =>
    decide (e.1 ∈ G.vertices) && decide (e.2 ∈ G.vertices) && decide (e.1 ≠ e.2)

theorem mem_declaredNonLoopEdges {G : Cslib.Complexity.Graph} {e : ℕ × ℕ} :
    e ∈ declaredNonLoopEdges G ↔
      e ∈ G.edges ∧ e.1 ∈ G.vertices ∧ e.2 ∈ G.vertices ∧ e.1 ≠ e.2 := by
  simp only [declaredNonLoopEdges, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, and_assoc]

/-- **Triangle-subdivision gadget (`main.tex:790-796`)**: encode each original vertex `v` as even
vertex `2 * v` and each declared non-loop edge `eᵢ = (u, v)` as odd virtual vertex `2 * i + 1`,
adding bidirectional edges between `2 * u`, `2 * v`, and `2 * i + 1`. -/
@[expose]
def triangleSubdivide (G : Cslib.Complexity.Graph) : Cslib.Complexity.Graph :=
  let es := (declaredNonLoopEdges G).zipIdx
  ⟨G.vertices.map (fun v => 2 * v) ++ es.map (fun p => 2 * p.2 + 1),
    es.flatMap fun p =>
      let u := 2 * p.1.1
      let v := 2 * p.1.2
      let w := 2 * p.2 + 1
      [(u, v), (v, u), (u, w), (w, u), (v, w), (w, v)]⟩

private theorem mem_triangleSubdivide_vertices_even {G : Cslib.Complexity.Graph} {u : ℕ} :
    2 * u ∈ (triangleSubdivide G).vertices ↔ u ∈ G.vertices := by
  simp only [triangleSubdivide, List.mem_append, List.mem_map]
  constructor
  · rintro (⟨v, hv, heq⟩ | ⟨p, _, heq⟩)
    · have : v = u := by omega
      rwa [← this]
    · omega
  · intro hu
    exact Or.inl ⟨u, hu, rfl⟩

private theorem mem_triangleSubdivide_vertices_odd {G : Cslib.Complexity.Graph} {i : ℕ} :
    2 * i + 1 ∈ (triangleSubdivide G).vertices ↔ i < (declaredNonLoopEdges G).length := by
  simp only [triangleSubdivide, List.mem_append, List.mem_map]
  constructor
  · rintro (⟨v, _, heq⟩ | ⟨p, hp, heq⟩)
    · omega
    · have hi : p.2 = i := by omega
      have hget := List.mem_zipIdx_iff_getElem?.1 hp
      rw [hi] at hget
      exact (List.getElem?_eq_some_iff.1 hget).1
  · intro hi
    refine Or.inr ⟨((declaredNonLoopEdges G)[i], i), ?_, rfl⟩
    exact List.mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem hi)

private theorem dirAdj_triangleSubdivide_of_edge {G : Cslib.Complexity.Graph} {i : ℕ}
    (hi : i < (declaredNonLoopEdges G).length) :
    let e := (declaredNonLoopEdges G)[i]
    (triangleSubdivide G).DirAdj (2 * e.1) (2 * e.2) ∧
    (triangleSubdivide G).DirAdj (2 * e.2) (2 * i + 1) ∧
    (triangleSubdivide G).DirAdj (2 * i + 1) (2 * e.1) := by
  intro e
  have he : e ∈ declaredNonLoopEdges G := List.getElem_mem hi
  obtain ⟨_, hu, hv, _⟩ := mem_declaredNonLoopEdges.1 he
  have hpair : (e, i) ∈ (declaredNonLoopEdges G).zipIdx :=
    List.mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem hi)
  have h1 : 2 * e.1 ∈ (triangleSubdivide G).vertices := mem_triangleSubdivide_vertices_even.2 hu
  have h2 : 2 * e.2 ∈ (triangleSubdivide G).vertices := mem_triangleSubdivide_vertices_even.2 hv
  have h3 : 2 * i + 1 ∈ (triangleSubdivide G).vertices := mem_triangleSubdivide_vertices_odd.2 hi
  refine ⟨⟨h1, h2, ?_⟩, ⟨h2, h3, ?_⟩, ⟨h3, h1, ?_⟩⟩ <;>
    exact List.mem_flatMap.2 ⟨(e, i), hpair, by simp⟩

private theorem dirAdj_triangleSubdivide_cases {G : Cslib.Complexity.Graph} {x y : ℕ}
    (h : (triangleSubdivide G).DirAdj x y) :
    (∃ u v, x = 2 * u ∧ y = 2 * v ∧ u ∈ G.vertices ∧ v ∈ G.vertices ∧ G.toSimpleGraph.Adj u v) ∨
    (∃ (i : ℕ) (hi : i < (declaredNonLoopEdges G).length),
      let e := (declaredNonLoopEdges G)[i]
      (x = 2 * i + 1 ∧ (y = 2 * e.1 ∨ y = 2 * e.2)) ∨
      (y = 2 * i + 1 ∧ (x = 2 * e.1 ∨ x = 2 * e.2))) := by
  obtain ⟨_, _, hedge⟩ := h
  obtain ⟨⟨e, i⟩, hmem, hcase⟩ := List.mem_flatMap.1 hedge
  obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 hmem)
  have he_eq : e = (declaredNonLoopEdges G)[i] := hget.symm
  have hdecl := mem_declaredNonLoopEdges.1 (he_eq ▸ List.getElem_mem hi)
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hcase
  rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨e.1, e.2, rfl, rfl, he_eq ▸ hdecl.2.1, he_eq ▸ hdecl.2.2.1,
      toSimpleGraph_adj.2 ⟨he_eq ▸ hdecl.2.2.2, Or.inl (he_eq ▸ hdecl.1)⟩⟩
  · exact Or.inl ⟨e.2, e.1, rfl, rfl, he_eq ▸ hdecl.2.2.1, he_eq ▸ hdecl.2.1,
      toSimpleGraph_adj.2 ⟨(he_eq ▸ hdecl.2.2.2).symm, Or.inr (he_eq ▸ hdecl.1)⟩⟩
  · exact Or.inr ⟨i, hi, Or.inr ⟨rfl, Or.inl (by rw [he_eq])⟩⟩
  · exact Or.inr ⟨i, hi, Or.inl ⟨rfl, Or.inl (by rw [he_eq])⟩⟩
  · exact Or.inr ⟨i, hi, Or.inr ⟨rfl, Or.inr (by rw [he_eq])⟩⟩
  · exact Or.inr ⟨i, hi, Or.inl ⟨rfl, Or.inr (by rw [he_eq])⟩⟩

/-- Lift any vertex cover `S` of `G` into a hop-constrained cycle cover of `triangleSubdivide G`
for every `k ≥ 3`. -/
theorem triangleSubdivide_isBoundedCycleCover_of_vc {G : Cslib.Complexity.Graph} {k : ℕ}
    {S : Finset ℕ} (hSV : ∀ v ∈ S, v ∈ G.vertices)
    (hS : ∀ u ∈ G.vertices, ∀ v ∈ G.vertices, G.toSimpleGraph.Adj u v → u ∈ S ∨ v ∈ S) :
    IsBoundedCycleCover (triangleSubdivide G) 3 k (S.image (2 * ·)) := by
  refine ⟨fun x hx => ?_, fun c hc h3 _ => ?_⟩
  · obtain ⟨v, hvS, rfl⟩ := Finset.mem_image.1 hx
    exact mem_triangleSubdivide_vertices_even.2 (hSV v hvS)
  · obtain ⟨hne, hnd, hch⟩ := isDirCycle_iff.1 hc
    cases c with
    | nil => exact (hne rfl).elim
    | cons a l =>
      rw [Cycle.chain_coe_cons] at hch
      have hlen_ge : 3 ≤ (a :: l).length := h3
      have hl_ge : 2 ≤ l.length := by simp at hlen_ge; omega
      have hadj0 : (triangleSubdivide G).DirAdj ((a :: l)[0]'(by omega))
          ((a :: l)[1]'(by omega)) := by
        have := List.isChain_iff_getElem.1 hch 0 (by simp)
        cases l with
        | nil => simp at hl_ge
        | cons b l' => exact this
      rcases dirAdj_triangleSubdivide_cases hadj0 with
        ⟨u, v, h0, h1, hu, hv, huv⟩ | ⟨i, hi, ⟨h0, h1⟩ | ⟨h1, h0⟩⟩
      · rcases hS u hu v hv huv with huS | hvS
        · exact ⟨2 * u, h0 ▸ List.getElem_mem (by omega), Finset.mem_image_of_mem _ huS⟩
        · exact ⟨2 * v, h1 ▸ List.getElem_mem (by omega), Finset.mem_image_of_mem _ hvS⟩
      · have hpred_adj : (triangleSubdivide G).DirAdj ((a :: l)[l.length]'(by simp))
            (2 * i + 1) := by
          have := List.isChain_iff_getElem.1 hch l.length (by simp)
          have hl1 : (a :: (l ++ [a]))[l.length]'(by simp) = (a :: l)[l.length]'(by simp) := by
            cases l with
            | nil => simp at hl_ge
            | cons b l' =>
              simp only [List.length_cons, List.getElem_cons_succ]
              exact List.getElem_append_left (by simp)
          have hl2 : (a :: (l ++ [a]))[l.length + 1]'(by simp) = a := by
            simp only [List.getElem_cons_succ]
            rw [List.getElem_append_right le_rfl]
            simp
          rw [hl1, hl2] at this
          exact h0 ▸ this
        have hpred_ne_succ : (a :: l)[l.length]'(by simp) ≠ (a :: l)[1]'(by omega) := by
          intro heq
          have hinj := List.nodup_iff_injective_getElem.1 hnd
          have hfin : (⟨l.length, by simp⟩ : Fin (a :: l).length) = ⟨1, by omega⟩ := hinj heq
          simp only [Fin.mk.injEq] at hfin
          omega
        have hpred_mem : (a :: l)[l.length]'(by simp) = 2 * (declaredNonLoopEdges G)[i].1 ∨
            (a :: l)[l.length]'(by simp) = 2 * (declaredNonLoopEdges G)[i].2 := by
          rcases dirAdj_triangleSubdivide_cases hpred_adj with
            ⟨_, _, _, hodd, _, _, _⟩ | ⟨j, _, ⟨hodd, _⟩ | ⟨heq_odd, hxy⟩⟩
          · omega
          · omega
          · have hij : j = i := by omega
            subst hij
            exact hxy
        have hdecl := mem_declaredNonLoopEdges.1 (List.getElem_mem hi)
        have huv : G.toSimpleGraph.Adj (declaredNonLoopEdges G)[i].1
            (declaredNonLoopEdges G)[i].2 :=
          toSimpleGraph_adj.2 ⟨hdecl.2.2.2, Or.inl hdecl.1⟩
        rcases hS _ hdecl.2.1 _ hdecl.2.2.1 huv with huS | hvS
        · rcases h1 with h1 | h1
          · exact ⟨_, h1 ▸ List.getElem_mem (by omega), Finset.mem_image_of_mem _ huS⟩
          · rcases hpred_mem with hp | hp
            · exact ⟨_, hp ▸ List.getElem_mem (by simp), Finset.mem_image_of_mem _ huS⟩
            · exact (hpred_ne_succ (hp.trans h1.symm)).elim
        · rcases h1 with h1 | h1
          · rcases hpred_mem with hp | hp
            · exact (hpred_ne_succ (hp.trans h1.symm)).elim
            · exact ⟨_, hp ▸ List.getElem_mem (by simp), Finset.mem_image_of_mem _ hvS⟩
          · exact ⟨_, h1 ▸ List.getElem_mem (by omega), Finset.mem_image_of_mem _ hvS⟩
      · have hsucc_adj : (triangleSubdivide G).DirAdj (2 * i + 1)
            ((a :: l)[2]'(by omega)) := by
          have := List.isChain_iff_getElem.1 hch 1 (by simp; omega)
          have h2a : (a :: (l ++ [a]))[1]'(by simp) = (a :: l)[1]'(by omega) := by
            simp only [List.getElem_cons_succ]
            exact List.getElem_append_left (by omega)
          have h2b : (a :: (l ++ [a]))[2]'(by simp; omega) = (a :: l)[2]'(by omega) := by
            simp only [List.getElem_cons_succ]
            exact List.getElem_append_left (by omega)
          rw [h2a, h2b, h1] at this
          exact this
        have hne02 : (a :: l)[0]'(by omega) ≠ (a :: l)[2]'(by omega) := by
          intro heq
          have hinj := List.nodup_iff_injective_getElem.1 hnd
          have hfin : (⟨0, by omega⟩ : Fin (a :: l).length) = ⟨2, by omega⟩ := hinj heq
          simp at hfin
        have hsucc_mem : (a :: l)[2]'(by omega) = 2 * (declaredNonLoopEdges G)[i].1 ∨
            (a :: l)[2]'(by omega) = 2 * (declaredNonLoopEdges G)[i].2 := by
          rcases dirAdj_triangleSubdivide_cases hsucc_adj with
            ⟨_, _, hodd, _, _, _, _⟩ | ⟨j, _, ⟨heq_odd, hxy⟩ | ⟨hodd, _⟩⟩
          · omega
          · have hij : j = i := by omega
            subst hij
            exact hxy
          · omega
        have hdecl := mem_declaredNonLoopEdges.1 (List.getElem_mem hi)
        have huv : G.toSimpleGraph.Adj (declaredNonLoopEdges G)[i].1
            (declaredNonLoopEdges G)[i].2 :=
          toSimpleGraph_adj.2 ⟨hdecl.2.2.2, Or.inl hdecl.1⟩
        rcases hS _ hdecl.2.1 _ hdecl.2.2.1 huv with huS | hvS
        · rcases h0 with h0 | h0
          · exact ⟨_, h0 ▸ List.getElem_mem (by omega), Finset.mem_image_of_mem _ huS⟩
          · rcases hsucc_mem with hs | hs
            · exact ⟨_, hs ▸ List.getElem_mem (by omega), Finset.mem_image_of_mem _ huS⟩
            · exact (hne02 (h0.trans hs.symm)).elim
        · rcases h0 with h0 | h0
          · rcases hsucc_mem with hs | hs
            · exact (hne02 (h0.trans hs.symm)).elim
            · exact ⟨_, hs ▸ List.getElem_mem (by omega), Finset.mem_image_of_mem _ hvS⟩
          · exact ⟨_, h0 ▸ List.getElem_mem (by omega), Finset.mem_image_of_mem _ hvS⟩

/-- Map a single vertex of `triangleSubdivide G` back to zero or one original vertex of `G`: even
`2 * v` maps to `[v]` (when `v ∈ G.vertices`), and odd `2 * i + 1` maps to `[u]` where `(u, v)` is
the `i`-th declared non-loop edge. -/
@[expose]
def liftTriangleVertexList (G : Cslib.Complexity.Graph) (x : ℕ) : List ℕ :=
  if decide (x % 2 = 0) then
    if decide (x / 2 ∈ G.vertices) then [x / 2] else []
  else
    ((declaredNonLoopEdges G).zipIdx.filter fun p => decide (2 * p.2 + 1 = x)).map fun p => p.1.1

/-- Lift a cycle cover list of `triangleSubdivide G` back to a vertex cover of `G`. -/
@[expose]
def liftTriangleCover (G : Cslib.Complexity.Graph) (R : List ℕ) : List ℕ :=
  R.flatMap (liftTriangleVertexList G)

private theorem length_liftTriangleVertexList_le (G : Cslib.Complexity.Graph) (x : ℕ) :
    (liftTriangleVertexList G x).length ≤ 1 := by
  unfold liftTriangleVertexList
  by_cases hpar : x % 2 = 0
  · rw [ite_eq_left (decide_eq_true hpar)]
    split_ifs <;> simp
  · rw [ite_eq_right (by simpa using hpar)]
    rw [List.length_map]
    set l := (declaredNonLoopEdges G).zipIdx.filter fun p => decide (2 * p.2 + 1 = x)
    have hnd_zip : (declaredNonLoopEdges G).zipIdx.Nodup := by
      rw [List.nodup_iff_injective_getElem]
      intro i j hij
      have h2 := congrArg Prod.snd hij
      simp only [List.getElem_zipIdx] at h2
      exact Fin.ext (by omega)
    have hnd : l.Nodup := hnd_zip.filter _
    cases hl : l with
    | nil => simp
    | cons a rest =>
      cases hrest : rest with
      | nil => simp
      | cons b rest' =>
        have ha : a ∈ l := hl ▸ List.mem_cons_self ..
        have hb : b ∈ l := hl ▸ hrest ▸ List.mem_cons_of_mem a (List.mem_cons_self ..)
        have ha_eq := of_decide_eq_true (List.mem_filter.1 ha).2
        have hb_eq := of_decide_eq_true (List.mem_filter.1 hb).2
        have hp2 : a.2 = b.2 := by omega
        have ha_g := List.mem_zipIdx_iff_getElem?.1 (List.mem_filter.1 ha).1
        have hb_g := List.mem_zipIdx_iff_getElem?.1 (List.mem_filter.1 hb).1
        rw [hp2] at ha_g
        have hp1 : a.1 = b.1 := Option.some.inj (ha_g.symm.trans hb_g)
        have hab : a = b := Prod.ext hp1 hp2
        rw [hl, hrest, List.nodup_cons] at hnd
        exact (hnd.1 (hab ▸ List.mem_cons_self ..)).elim

private theorem mem_liftTriangleVertexList_mem_vertices {G : Cslib.Complexity.Graph} {x v : ℕ}
    (h : v ∈ liftTriangleVertexList G x) :
    v ∈ G.vertices ∧ x ∈ (triangleSubdivide G).vertices := by
  unfold liftTriangleVertexList at h
  by_cases hpar : x % 2 = 0
  · rw [ite_eq_left (decide_eq_true hpar)] at h
    by_cases hv : x / 2 ∈ G.vertices
    · rw [ite_eq_left (decide_eq_true hv)] at h
      simp only [List.mem_singleton] at h
      subst h
      have hx : x = 2 * (x / 2) := by omega
      exact ⟨hv, hx ▸ mem_triangleSubdivide_vertices_even.2 hv⟩
    · rw [ite_eq_right (by simpa using hv)] at h
      simp at h
  · rw [ite_eq_right (by simpa using hpar)] at h
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h
    obtain ⟨hp_zip, hp_eq⟩ := List.mem_filter.1 hp
    have hpeq := of_decide_eq_true hp_eq
    obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 hp_zip)
    have hmem : p.1 ∈ declaredNonLoopEdges G := hget ▸ List.getElem_mem hi
    exact ⟨(mem_declaredNonLoopEdges.1 hmem).2.1, hpeq ▸ mem_triangleSubdivide_vertices_odd.2 hi⟩

private theorem length_liftTriangleCover_le (G : Cslib.Complexity.Graph) (R : List ℕ) :
    (liftTriangleCover G R).length ≤ R.length := by
  induction R with
  | nil => simp [liftTriangleCover]
  | cons x xs ih =>
    simp only [liftTriangleCover, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
    have h1 := length_liftTriangleVertexList_le G x
    omega

private theorem triangleSubdivide_vc_of_cover_edge {G : Cslib.Complexity.Graph} {k : ℕ} (hk : 3 ≤ k)
    {R : Finset ℕ} (hR : IsBoundedCycleCover (triangleSubdivide G) 3 k R)
    {a b : ℕ} (hab : (a, b) ∈ declaredNonLoopEdges G) :
    a ∈ (liftTriangleCover G R.toList).toFinset ∨ b ∈ (liftTriangleCover G R.toList).toFinset := by
  obtain ⟨_, ha, hb, hne⟩ := mem_declaredNonLoopEdges.1 hab
  obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.1 hab
  have ⟨h12, h23, h31⟩ := dirAdj_triangleSubdivide_of_edge hi
  rw [hget] at h12 h23 h31
  have hcyc : (triangleSubdivide G).IsDirCycle [2 * a, 2 * b, 2 * i + 1] := by
    refine isDirCycle_iff.2 ⟨List.cons_ne_nil _ _, ?_, ?_⟩
    · simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, List.nodup_nil,
        not_false_eq_true, and_true, not_or]
      exact ⟨⟨by omega, by omega⟩, by omega⟩
    · rw [Cycle.chain_coe_cons]
      simp only [List.cons_append, List.nil_append, List.isChain_cons_cons,
        List.isChain_singleton, and_true]
      exact ⟨h12, h23, h31⟩
  obtain ⟨x, hxc, hxR⟩ := hR.2 [2 * a, 2 * b, 2 * i + 1] hcyc (by simp) (by simpa using hk)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxc
  rcases hxc with rfl | rfl | rfl
  · refine Or.inl (List.mem_toFinset.2 (List.mem_flatMap.2 ⟨2 * a, Finset.mem_toList.2 hxR, ?_⟩))
    simp [liftTriangleVertexList, ha]
  · refine Or.inr (List.mem_toFinset.2 (List.mem_flatMap.2 ⟨2 * b, Finset.mem_toList.2 hxR, ?_⟩))
    simp [liftTriangleVertexList, hb]
  · refine Or.inl (List.mem_toFinset.2 (List.mem_flatMap.2
      ⟨2 * i + 1, Finset.mem_toList.2 hxR, ?_⟩))
    unfold liftTriangleVertexList
    rw [ite_eq_right (by simp)]
    refine List.mem_map.2 ⟨((a, b), i), List.mem_filter.2 ⟨?_, decide_eq_true rfl⟩, rfl⟩
    exact List.mem_zipIdx_iff_getElem?.2 (by rw [List.getElem?_eq_getElem hi, hget])

private theorem triangleSubdivide_vc_of_cover {G : Cslib.Complexity.Graph} {k : ℕ} (hk : 3 ≤ k)
    {R : Finset ℕ} (hR : IsBoundedCycleCover (triangleSubdivide G) 3 k R) :
    let S := (liftTriangleCover G R.toList).toFinset
    (∀ v ∈ S, v ∈ G.vertices) ∧
      (∀ u ∈ G.vertices, ∀ v ∈ G.vertices, G.toSimpleGraph.Adj u v → u ∈ S ∨ v ∈ S) ∧
      S.card ≤ R.card := by
  intro S
  have hSV : ∀ v ∈ S, v ∈ G.vertices := by
    intro v hv
    obtain ⟨x, _, hx⟩ := List.mem_flatMap.1 (List.mem_toFinset.1 hv)
    exact (mem_liftTriangleVertexList_mem_vertices hx).1
  have hcard : S.card ≤ R.card :=
    (List.toFinset_card_le _).trans
      ((length_liftTriangleCover_le G R.toList).trans (le_of_eq (Finset.length_toList R)))
  refine ⟨hSV, fun u hu v hv huv => ?_, hcard⟩
  obtain ⟨hne, he | he⟩ := toSimpleGraph_adj.1 huv
  · exact triangleSubdivide_vc_of_cover_edge hk hR (mem_declaredNonLoopEdges.2 ⟨he, hu, hv, hne⟩)
  · exact (triangleSubdivide_vc_of_cover_edge hk hR
      (mem_declaredNonLoopEdges.2 ⟨he, hv, hu, hne.symm⟩)).symm

/-- Exact optimum preservation of the triangle-subdivision gadget: for every `k ≥ 3`,
`optCycleCoverSize 3 k (triangleSubdivide G) = G.vertexCoverNum`. -/
theorem optCycleCoverSize_triangleSubdivide {k : ℕ} (hk : 3 ≤ k) (G : Cslib.Complexity.Graph) :
    optCycleCoverSize 3 k (triangleSubdivide G) = G.vertexCoverNum := by
  apply le_antisymm
  · obtain ⟨S, hSV, hS, hcard⟩ := mem_VertexCover_iff_mk.1 G.vertexCoverNum_mem_VertexCover
    have hcov := triangleSubdivide_isBoundedCycleCover_of_vc (k := k) hSV hS
    exact (optCycleCoverSize_le hcov).trans (Finset.card_image_le.trans (le_of_eq hcard))
  · obtain ⟨R, hR, hcard⟩ := exists_optCycleCoverSize 3 k (triangleSubdivide G)
    obtain ⟨hSV, hS, hle⟩ := triangleSubdivide_vc_of_cover hk hR
    have hmem : (⟨G, (liftTriangleCover G R.toList).toFinset.card⟩ : VertexCoverInstance) ∈
        Cslib.Complexity.VertexCover :=
      mem_VertexCover_iff_mk.2 ⟨_, hSV, hS, rfl⟩
    exact (Graph.vertexCoverNum_le_of_mem_VertexCover hmem).trans (hle.trans (le_of_eq hcard))

/-- Karp reduction from `VertexCover` to `HopConstrainedCycleCover k` (`main.tex:790-796`). -/
@[expose]
def vertexCoverToHCC (x : VertexCoverInstance) : FeedbackVertexSetInstance :=
  if x.k ≤ x.graph.vertices.toFinset.card then
    ⟨triangleSubdivide x.graph, x.k⟩
  else
    ⟨⟨[0, 1, 2], [(0, 1), (1, 2), (2, 0)]⟩, 0⟩

theorem vertexCoverToHCC_mem_iff {k : ℕ} (hk : 3 ≤ k) (x : VertexCoverInstance) :
    vertexCoverToHCC x ∈ HopConstrainedCycleCover k ↔ x ∈ Cslib.Complexity.VertexCover := by
  obtain ⟨G, s⟩ := x
  rw [vertexCoverToHCC, mem_VertexCover_iff_exists_card_le_mk]
  split_ifs with hs
  · rw [mem_hopConstrainedCycleCover_iff, optCycleCoverSize_triangleSubdivide hk]
    constructor
    · intro hle
      obtain ⟨S, hSV, hS, hcard⟩ := mem_VertexCover_iff_mk.1 G.vertexCoverNum_mem_VertexCover
      exact ⟨hs, S, hSV, hS, hcard ▸ hle⟩
    · rintro ⟨-, S, hSV, hS, hcard⟩
      have hmem : (⟨G, S.card⟩ : VertexCoverInstance) ∈ Cslib.Complexity.VertexCover :=
        mem_VertexCover_iff_mk.2 ⟨S, hSV, hS, rfl⟩
      exact (Graph.vertexCoverNum_le_of_mem_VertexCover hmem).trans hcard
  · constructor
    · intro hmem
      obtain ⟨R, hR, hcard⟩ := hmem
      obtain rfl := Finset.card_eq_zero.1 (Nat.le_zero.1 hcard)
      have hcyc : ({ vertices := [0, 1, 2], edges := [(0, 1), (1, 2), (2, 0)] } :
          Cslib.Complexity.Graph).IsDirCycle [0, 1, 2] := by
        refine isDirCycle_iff.2 ⟨by decide, by decide, ?_⟩
        rw [Cycle.chain_coe_cons]
        simp [DirAdj]
      obtain ⟨v, _, hv⟩ := hR.2 [0, 1, 2] hcyc (by decide) (by simpa using hk)
      exact (Finset.notMem_empty v hv).elim
    · rintro ⟨hs', _⟩
      exact (hs hs').elim

/-! ### Polynomial-time computability of the triangle-subdivision reduction -/

private theorem computableInPolyTime_declaredNonLoopEdges :
    ComputableInPolyTime declaredNonLoopEdges encGraph (encList (encPair encNat encNat)) := by
  unfold declaredNonLoopEdges
  fun_prop

private theorem computableInPolyTime_twoMul :
    ComputableInPolyTime (fun n : ℕ => 2 * n) encNat encNat :=
  binary_mul.comp ((const 2).prod id')

private theorem computableInPolyTime_twoMulAddOne :
    ComputableInPolyTime (fun n : ℕ => 2 * n + 1) encUnary encNat :=
  binary_add' (computableInPolyTime_twoMul.comp unary_to_binary) (const 1)

private theorem computableInPolyTime_triangleEdges :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × ℕ =>
        let u := 2 * p.1.1
        let v := 2 * p.1.2
        let w := 2 * p.2 + 1
        [(u, v), (v, u), (u, w), (w, u), (v, w), (w, v)])
      (encPair (encPair encNat encNat) encUnary)
      (encList (encPair encNat encNat)) := by
  let encIn := encPair (encPair encNat encNat) encUnary
  have hu : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => 2 * p.1.1) encIn encNat :=
    computableInPolyTime_twoMul.comp ((fst encNat encNat).comp (fst _ _))
  have hv : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => 2 * p.1.2) encIn encNat :=
    computableInPolyTime_twoMul.comp ((snd encNat encNat).comp (fst _ _))
  have hw : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => 2 * p.2 + 1) encIn encNat :=
    computableInPolyTime_twoMulAddOne.comp (snd _ _)
  let f : ((ℕ × ℕ) × ℕ) → Fin 6 → ℕ × ℕ := fun p i =>
    match i with
    | ⟨0, _⟩ => (2 * p.1.1, 2 * p.1.2)
    | ⟨1, _⟩ => (2 * p.1.2, 2 * p.1.1)
    | ⟨2, _⟩ => (2 * p.1.1, 2 * p.2 + 1)
    | ⟨3, _⟩ => (2 * p.2 + 1, 2 * p.1.1)
    | ⟨4, _⟩ => (2 * p.1.2, 2 * p.2 + 1)
    | ⟨5, _⟩ => (2 * p.2 + 1, 2 * p.1.2)
  have hf : ∀ i ∈ ([0, 1, 2, 3, 4, 5] : List (Fin 6)),
      ComputableInPolyTime (fun p => f p i) encIn (encPair encNat encNat) := by
    intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hu.prod hv
    · exact hv.prod hu
    · exact hu.prod hw
    · exact hw.prod hu
    · exact hv.prod hw
    · exact hw.prod hv
  exact mapConst [0, 1, 2, 3, 4, 5] hf

private theorem computableInPolyTime_triangleSubdivide :
    ComputableInPolyTime triangleSubdivide encGraph encGraph := by
  have hes : ComputableInPolyTime (fun G : Cslib.Complexity.Graph =>
      (declaredNonLoopEdges G).zipIdx) encGraph
      (encList (encPair (encPair encNat encNat) encUnary)) :=
    (zipIdx (encPair encNat encNat)).comp computableInPolyTime_declaredNonLoopEdges
  have hverts1 : ComputableInPolyTime (fun G : Cslib.Complexity.Graph =>
      G.vertices.map (fun v => 2 * v)) encGraph (encList encNat) :=
    mapWithInput (by fun_prop) (computableInPolyTime_twoMul.comp (snd encGraph encNat))
  have hverts2 : ComputableInPolyTime (fun G : Cslib.Complexity.Graph =>
      ((declaredNonLoopEdges G).zipIdx).map (fun p => 2 * p.2 + 1)) encGraph (encList encNat) :=
    mapWithInput hes (computableInPolyTime_twoMulAddOne.comp
      ((snd (encPair encNat encNat) encUnary).comp (snd encGraph _)))
  have hverts : ComputableInPolyTime (fun G : Cslib.Complexity.Graph =>
      (triangleSubdivide G).vertices) encGraph (encList encNat) :=
    (listAppend encNat).comp (hverts1.prod hverts2)
  have hedges : ComputableInPolyTime (fun G : Cslib.Complexity.Graph =>
      (triangleSubdivide G).edges) encGraph (encList (encPair encNat encNat)) :=
    flatMapWithInput hes (computableInPolyTime_triangleEdges.comp (snd encGraph _))
  exact encGraph_mk_polyTime hverts hedges

theorem computableInPolyTime_vertexCoverToHCC :
    ComputableInPolyTime vertexCoverToHCC encVertexCoverInstance encFeedbackVertexSet := by
  have hn : ComputableInPolyTime
      (fun x : VertexCoverInstance => x.graph.vertices.toFinset.card)
      encVertexCoverInstance encUnary := by
    simp_rw [← Graph.length_distinctVertices]
    exact (length_list encNat).comp (Graph.computableInPolyTime_distinctVertices.comp (by fun_prop))
  have ht : ComputableInPolyTime (fun x : VertexCoverInstance => triangleSubdivide x.graph)
      encVertexCoverInstance encGraph :=
    computableInPolyTime_triangleSubdivide.comp (by fun_prop)
  have heq : vertexCoverToHCC = fun x : VertexCoverInstance =>
      if decide (x.k ≤ x.graph.vertices.toFinset.card) then ⟨triangleSubdivide x.graph, x.k⟩
      else ⟨⟨[0, 1, 2], [(0, 1), (1, 2), (2, 0)]⟩, 0⟩ := by
    funext x
    simp only [vertexCoverToHCC, decide_eq_true_eq]
  rw [heq]
  exact ite' (binary_le' (by fun_prop) (unary_to_binary.comp hn))
    (encFeedbackVertexSet_mk_polyTime ht (by fun_prop)) (const _)

/-- `VertexCover` reduces in polynomial time to `HopConstrainedCycleCover k` for every `k ≥ 3`. -/
theorem polyTimeReducible_vertexCover_hopConstrainedCycleCover {k : ℕ} (hk : 3 ≤ k) :
    PolyTimeReducible encVertexCoverInstance encFeedbackVertexSet
      Cslib.Complexity.VertexCover (HopConstrainedCycleCover k) :=
  ⟨vertexCoverToHCC, computableInPolyTime_vertexCoverToHCC,
    fun x => (vertexCoverToHCC_mem_iff hk x).symm⟩

/-- **Theorem 2 (`the:np_opt`, `main.tex:785-796`)**: deciding whether a directed graph admits a
hop-constrained cycle cover (`3 ≤ |c| ≤ k`) of size at most `s` is `NP`-hard for every `k ≥ 3`. -/
theorem hopConstrainedCycleCover_npHard {k : ℕ} (hk : 3 ≤ k) :
    NPHard encFeedbackVertexSet (HopConstrainedCycleCover k) :=
  VertexCover_npHard.trans (polyTimeReducible_vertexCover_hopConstrainedCycleCover hk)

/-! ### Exact `ρ ↦ ρ` approximation & gap reductions from `VertexCover` (covers `k = 3` and APX) -/

private theorem computableInPolyTime_liftTriangleCover :
    ComputableInPolyTime (fun p : Cslib.Complexity.Graph × List ℕ => liftTriangleCover p.1 p.2)
      (encPair encGraph (encList encNat)) (encList encNat) := by
  unfold liftTriangleCover
  refine flatMapWithInput (snd encGraph (encList encNat)) ?_
  let encQ := encPair (encPair encGraph (encList encNat)) encNat
  have hG : ComputableInPolyTime (fun q : (Cslib.Complexity.Graph × List ℕ) × ℕ => q.1.1)
      encQ encGraph :=
    (fst encGraph (encList encNat)).comp (fst _ _)
  have hx : ComputableInPolyTime (fun q : (Cslib.Complexity.Graph × List ℕ) × ℕ => q.2)
      encQ encNat :=
    snd _ _
  have hmod : ComputableInPolyTime
      (fun q : (Cslib.Complexity.Graph × List ℕ) × ℕ => decide (q.2 % 2 = 0)) encQ encBool := by
    have heq0 : ComputableInPolyTime (fun n : ℕ => decide (n = 0)) encNat encBool := by
      have := binary_le' id' (const 0)
      simpa [Nat.le_zero] using this
    exact heq0.comp (binary_mod' hx (const 2))
  have hdiv : ComputableInPolyTime
      (fun q : (Cslib.Complexity.Graph × List ℕ) × ℕ => q.2 / 2) encQ encNat :=
    binary_div' hx (const 2)
  have hthen : ComputableInPolyTime
      (fun q : (Cslib.Complexity.Graph × List ℕ) × ℕ =>
        if decide (q.2 / 2 ∈ q.1.1.vertices) then [q.2 / 2] else []) encQ (encList encNat) :=
    ite' (decide_mem (encGraph_vertices_polyTime hG) hdiv)
      ((cons encNat).comp (hdiv.prod (const []))) (const [])
  have hfilt : ComputableInPolyTime
      (fun q : (Cslib.Complexity.Graph × List ℕ) × ℕ =>
        ((declaredNonLoopEdges q.1.1).zipIdx).filter fun r => decide (2 * r.2 + 1 = q.2))
      encQ (encList (encPair (encPair encNat encNat) encUnary)) := by
    refine filterWithInput
      ((zipIdx (encPair encNat encNat)).comp
        (computableInPolyTime_declaredNonLoopEdges.comp hG)) ?_
    let encS := encPair encQ (encPair (encPair encNat encNat) encUnary)
    have hlhs : ComputableInPolyTime
        (fun s : ((Cslib.Complexity.Graph × List ℕ) × ℕ) × ((ℕ × ℕ) × ℕ) => 2 * s.2.2 + 1)
        encS encNat :=
      computableInPolyTime_twoMulAddOne.comp ((snd (encPair encNat encNat) encUnary).comp (snd _ _))
    have hrhs : ComputableInPolyTime
        (fun s : ((Cslib.Complexity.Graph × List ℕ) × ℕ) × ((ℕ × ℕ) × ℕ) => s.1.2)
        encS encNat :=
      hx.comp (fst _ _)
    have heq' : (fun s : ((Cslib.Complexity.Graph × List ℕ) × ℕ) × ((ℕ × ℕ) × ℕ) =>
        decide (2 * s.2.2 + 1 = s.1.2)) =
        fun s => decide (2 * s.2.2 + 1 ≤ s.1.2) && decide (s.1.2 ≤ 2 * s.2.2 + 1) := by
      funext s
      by_cases h : 2 * s.2.2 + 1 = s.1.2
      · simp [h]
      · simp [h]; omega
    rw [heq']
    exact bool_and.comp ((binary_le' hlhs hrhs).prod (binary_le' hrhs hlhs))
  have helse : ComputableInPolyTime
      (fun q : (Cslib.Complexity.Graph × List ℕ) × ℕ =>
        (((declaredNonLoopEdges q.1.1).zipIdx).filter fun r => decide (2 * r.2 + 1 = q.2)).map
          fun r => r.1.1) encQ (encList encNat) :=
    mapWithInput hfilt ((fst encNat encNat).comp
      ((fst (encPair encNat encNat) encUnary).comp (snd _ _)))
  exact ite' hmod hthen helse

/-- **Exact approximation-preserving reduction from `VertexCover` to `HopConstrainedCycleCover k`**
for every `k ≥ 3` (ratio transformer `ρ ↦ ρ`, covering the `k = 3` `(2 - ε)` case). -/
theorem approxPreservingReducible_vertexCover_hopConstrained {k : ℕ} (hk : 3 ≤ k) :
    ApproxPreservingReducible minVertexCover (minHopConstrainedCycleCover k)
      encGraph encGraph (encList encNat) (encList encNat) (fun _ ρ => ρ) := by
  refine ⟨triangleSubdivide, liftTriangleCover,
    computableInPolyTime_triangleSubdivide, computableInPolyTime_liftTriangleCover,
    fun _ _ => trivial, ?_, ?_⟩
  · intro G R _ hR
    let Rf := (R.filter fun v => decide (v ∈ (triangleSubdivide G).vertices)).toFinset
    obtain ⟨_, hS, _⟩ := triangleSubdivide_vc_of_cover hk (R := Rf) hR
    intro u hu v hv huv
    rcases hS u hu v hv huv with huS | hvS
    · obtain ⟨x, hxR, hx⟩ := List.mem_flatMap.1 (List.mem_toFinset.1 huS)
      have hx_in : x ∈ R := (List.mem_filter.1 (List.mem_toFinset.1 (Finset.mem_toList.1 hxR))).1
      exact Or.inl (List.mem_flatMap.2 ⟨x, hx_in, hx⟩)
    · obtain ⟨x, hxR, hx⟩ := List.mem_flatMap.1 (List.mem_toFinset.1 hvS)
      have hx_in : x ∈ R := (List.mem_filter.1 (List.mem_toFinset.1 (Finset.mem_toList.1 hxR))).1
      exact Or.inr (List.mem_flatMap.2 ⟨x, hx_in, hx⟩)
  · intro G ρ R _ hR hcost
    change (((liftTriangleCover G R).filter fun v => decide (v ∈ G.vertices)).toFinset.card : ℝ) ≤
      ρ * (G.vertexCoverNum : ℝ)
    change (((R.filter fun v => decide (v ∈ (triangleSubdivide G).vertices)).toFinset.card : ℝ)) ≤
      ρ * (optCycleCoverSize 3 k (triangleSubdivide G) : ℝ) at hcost
    rw [optCycleCoverSize_triangleSubdivide hk] at hcost
    have hcard_le : ((liftTriangleCover G R).filter fun v =>
        decide (v ∈ G.vertices)).toFinset.card ≤
        (R.filter fun v => decide (v ∈ (triangleSubdivide G).vertices)).toFinset.card := by
      let Rf := (R.filter fun v => decide (v ∈ (triangleSubdivide G).vertices)).toFinset
      have hsub : ((liftTriangleCover G R).filter fun v =>
          decide (v ∈ G.vertices)).toFinset ⊆ (liftTriangleCover G Rf.toList).toFinset := by
        intro v hv
        have hv1 := (List.mem_filter.1 (List.mem_toFinset.1 hv)).1
        obtain ⟨x, hxR, hxv⟩ := List.mem_flatMap.1 hv1
        have hxV : x ∈ (triangleSubdivide G).vertices :=
          (mem_liftTriangleVertexList_mem_vertices hxv).2
        have hxRf : x ∈ Rf.toList :=
          Finset.mem_toList.2 (List.mem_toFinset.2 (List.mem_filter.2 ⟨hxR, decide_eq_true hxV⟩))
        exact List.mem_toFinset.2 (List.mem_flatMap.2 ⟨x, hxRf, hxv⟩)
      exact (Finset.card_le_card hsub).trans
        ((List.toFinset_card_le _).trans
          ((length_liftTriangleCover_le G Rf.toList).trans (le_of_eq (Finset.length_toList Rf))))
    exact le_trans (by exact_mod_cast hcard_le) hcost

/-- Exact gap promise problem reduction from `GapVertexCover r` to
`GapHopConstrainedCycleCover k r` for every `k ≥ 3`. -/
theorem polyTimeReducible_gapVertexCover_gapHopConstrained {k : ℕ} (hk : 3 ≤ k) (r : ℝ) :
    PromiseProblem.PolyTimeReducible encVertexCoverInstance encFeedbackVertexSet
      (GapVertexCover r) (GapHopConstrainedCycleCover k r) := by
  refine ⟨fun x => ⟨triangleSubdivide x.graph, x.k⟩,
    encFeedbackVertexSet_mk_polyTime (computableInPolyTime_triangleSubdivide.comp (by fun_prop))
      (by fun_prop), ?_, ?_⟩
  · intro x hx
    simp only [GapVertexCover, GapHopConstrainedCycleCover, PromiseProblem.mem_yes_gapMin] at hx ⊢
    rwa [optCycleCoverSize_triangleSubdivide hk]
  · intro x hx
    simp only [GapVertexCover, GapHopConstrainedCycleCover, PromiseProblem.mem_no_gapMin] at hx ⊢
    rwa [optCycleCoverSize_triangleSubdivide hk]

/-- **Unconditional PCP-based `APX`-hardness of Hop-Constrained Cycle Cover** for every `k ≥ 3`,
derived directly from `Cslib.Complexity.GapVertexCover_npHard` under standard Lean axioms. -/
theorem gapHopConstrainedCycleCover_npHard {k : ℕ} (hk : 3 ≤ k) :
    PromiseProblem.NPHard encFeedbackVertexSet
      (GapHopConstrainedCycleCover k (1 + 1 / (3 * 2 ^ 78))) :=
  GapVertexCover_npHard.trans (polyTimeReducible_gapVertexCover_gapHopConstrained hk _)

end Papers.arxiv_2209_05909
