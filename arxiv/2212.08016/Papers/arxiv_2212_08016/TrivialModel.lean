module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nina Lebedeva, Anton Petrunin, "Graph
   comparison meets Alexandrov", arXiv:2212.08016, https://arxiv.org/abs/2212.08016, DOI:
   https://doi.org/10.1134/S0037446623030102. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Topology.MetricSpace.GraphComparison.Basic
public import Papers.arxiv_2212_08016.MultipathDefs
public import Papers.arxiv_2212_08016.VertexFusion

import Mathlib.Order.ConditionallyCompleteLattice.Group

/-!
# Vertex-Fusion Comparison Monotonicity and Real-Line Multipath Models (`arXiv:2212.08016`)

This module formalizes the metric comparison side of vertex fusion and the real-line comparison
model construction for multipaths with trivial level sequences from Nina Lebedeva and Anton
Petrunin, *Graph comparison meets Alexandrov* (`arXiv:2212.08016v1`,
`graph-alexandrov-en.tex`, lines 217–231 and 393–417):

1. **Vertex-fusion monotonicity of graph comparison
(`Papers.arxiv_2212_08016.MeetsComparison.fuseVertices`,
   `Papers.arxiv_2212_08016.VertexFusesTo.meetsComparison`)**: fusing two adjacent vertices `v₁`
   and `v₂` in `G`
   under any valid neighborhood predicate `S` preserves `MeetsComparison X`, by evaluating the
   `G`-comparison condition on configurations sending `v₁` and `v₂` to the same point of `X` so that
   their Hilbert model images coincide. Iterating along adjacent fusion chains yields that `H ≺ G`
   implies `G.MeetsComparison X → H.MeetsComparison X`.
2. **Induced walk distance $\|v - w\|_\Gamma$ (`SimpleGraph.Walk.distWeight`,
   `Papers.arxiv_2212_08016.weightedWalkDist`)**: given a vertex configuration `x : V → X` in
   a pseudometric
   space, each edge carries weight `dist (x a) (x b)`, extending additively along walks via
   `Walk.distWeight` (shortening weakly under `Walk.bypass` and `Walk.toPath`) and inducing the
   minimal total walk weight `(weightedWalkDist G) x u v = ⨅ p : G.Walk u v, Walk.distWeight x p`.
   On a
   connected graph, `(weightedWalkDist G) x` is symmetric, nonnegative, vanishes on the diagonal,
   dominates `dist (x u) (x v)`, agrees with `dist (x u) (x v)` on edges, satisfies the triangle
   inequality, and is additive across unique-fiber multipath cut-vertices.
3. **Trivial comparison for multipaths and attached path-clique graphs
   (`Papers.arxiv_2212_08016.meetsComparison_multipathOfSeq_of_isTrivialMultipathSeq`,
   `Papers.arxiv_2212_08016.meetsComparison_of_isMultipathWithSeq_of_isTrivialMultipathSeq`,
   `Papers.arxiv_2212_08016.meetsComparison_attachedPathCliqueGraph`,
   `Papers.arxiv_2212_08016.meetsComparison_pathGraph`)**: every multipath whose level
   sequence satisfies
   `IsTrivialMultipathSeq` meets graph comparison in every pseudometric space via explicit signed
   walk-distance coordinates `± ‖w - v‖_Γ` on `ℝ` relative to a suitably chosen unique-level anchor
   vertex `w`. Consequently, every valid 5-array attached path-clique graph and every path graph
   `pathGraph n` meets comparison in every pseudometric space.

## Main declarations

* `Papers.arxiv_2212_08016.MeetsComparison.fuseVertices`,
  `Papers.arxiv_2212_08016.FusesChain.meetsComparison`,
  `Papers.arxiv_2212_08016.VertexFusesTo.meetsComparison`
* `SimpleGraph.Walk.distWeight`, `SimpleGraph.Walk.dist_le_distWeight`,
  `SimpleGraph.Walk.distWeight_bypass_le`, `SimpleGraph.Walk.distWeight_toPath_le`
* `Papers.arxiv_2212_08016.weightedWalkDist`,
  `Papers.arxiv_2212_08016.dist_le_weightedWalkDist`,
  `Papers.arxiv_2212_08016.weightedWalkDist_le_dist_of_adj`,
  `Papers.arxiv_2212_08016.weightedWalkDist_eq_dist_of_adj`,
  `Papers.arxiv_2212_08016.weightedWalkDist_triangle`,
  `Papers.arxiv_2212_08016.IsMultipathLevel.weightedWalkDist_eq_add_of_unique_level`
* `Papers.arxiv_2212_08016.meetsComparison_multipathOfSeq_of_isTrivialMultipathSeq`,
  `Papers.arxiv_2212_08016.meetsComparison_of_isMultipathWithSeq_of_isTrivialMultipathSeq`,
  `Papers.arxiv_2212_08016.meetsComparison_attachedPathCliqueGraph`,
  `Papers.arxiv_2212_08016.meetsComparison_pathGraph`

## Source correspondence

* One-step vertex-fusion comparison claim (`Γ`-comparison implies `Γ'`-comparison) —
  `graph-alexandrov-en.tex`, lines 217–222:
  `Papers.arxiv_2212_08016.MeetsComparison.fuseVertices`.
* Multi-step vertex-fusion comparison monotonicity (`Δ ≺ Γ` implies `Γ`-comparison `→`
  `Δ`-comparison) — `graph-alexandrov-en.tex`, line 230:
  `Papers.arxiv_2212_08016.FusesChain.meetsComparison`,
  `Papers.arxiv_2212_08016.VertexFusesTo.meetsComparison`.
* Edge weights and induced walk distance `‖v - w‖_Γ` — `graph-alexandrov-en.tex`, lines 396–400:
  `SimpleGraph.Walk.distWeight`, `SimpleGraph.Walk.dist_le_distWeight`,
  `SimpleGraph.Walk.distWeight_toPath_le`, `Papers.arxiv_2212_08016.weightedWalkDist`,
  `Papers.arxiv_2212_08016.dist_le_weightedWalkDist`,
  `Papers.arxiv_2212_08016.weightedWalkDist_triangle`.
* Real-line comparison model `ṽ_i = ± ‖w - v_i‖_Γ` for trivial multipath sequences and 5-array
  graphs — `graph-alexandrov-en.tex`, lines 188–195 and 393–416:
  `Papers.arxiv_2212_08016.meetsComparison_multipathOfSeq_of_isTrivialMultipathSeq`,
  `Papers.arxiv_2212_08016.meetsComparison_of_isMultipathWithSeq_of_isTrivialMultipathSeq`,
  `Papers.arxiv_2212_08016.meetsComparison_attachedPathCliqueGraph`,
  `Papers.arxiv_2212_08016.meetsComparison_pathGraph`.

## Formalization Notes

* As noted in `Papers/arxiv_2212_08016/VertexFusion.lean` and `README.md#formalization-notes`, the
  one-step vertex
  fusion Claim (`graph-alexandrov-en.tex`, lines 217–222) requires that the fused vertices `v₁` and
  `v₂` be adjacent (`G.Adj v₁ v₂`), so that assigning `x v₁ = x v₂` in `X` forces `y v₁ = y v₂` in
  the Hilbert comparison model via the edge non-expansion inequality `Dist.dist (y v₁) (y v₂) ≤
  Dist.dist (x v₁) (x v₂) = 0`.
-/

public section

universe u

namespace Papers.arxiv_2212_08016

open SimpleGraph

/-! ### Section 1: Vertex-Fusion Comparison Monotonicity -/

section VertexFusionComparison

/-- Fusing two adjacent vertices `v₁` and `v₂` in `G` under a valid neighborhood predicate `S`
preserves `MeetsComparison X`: any configuration on the fused graph pulls back to `G` by sending
both `v₁` and `v₂` to the image of the fused vertex `none`, forcing their Hilbert comparison model
points to coincide (`graph-alexandrov-en.tex`, lines 217–222). -/
theorem MeetsComparison.fuseVertices {V X : Type*} [PseudoMetricSpace X] {G : SimpleGraph V}
    {v₁ v₂ : V} (hadj : G.Adj v₁ v₂) {S : {u : V // u ≠ v₁ ∧ u ≠ v₂} → Prop}
    (hS : (IsValidFusionPred G) v₁ v₂ S) (hG : G.MeetsComparison X) :
    ((fuseVertices G) v₁ v₂ S).MeetsComparison X := by
  classical
  rw [meetsComparison_iff] at hG ⊢
  intro x'
  let x : V → X := fun u ↦
    if h : u ≠ v₁ ∧ u ≠ v₂ then x' (some ⟨u, h⟩) else x' none
  have hx₁ : x v₁ = x' none := by simp [x]
  have hx₂ : x v₂ = x' none := by simp [x]
  have hx_some : ∀ u : {u : V // u ≠ v₁ ∧ u ≠ v₂}, x u.1 = x' (some u) := fun u ↦ by
    simp [x, u.2]
  obtain ⟨y, hy⟩ := hG x
  have hy_eq : y v₁ = y v₂ := by
    refine dist_le_zero.mp ?_
    have hle := hy.dist_le_of_adj hadj
    rwa [hx₁, hx₂, _root_.dist_self] at hle
  let y' : Option {u : V // u ≠ v₁ ∧ u ≠ v₂} → lp (fun _ : ℕ ↦ ℝ) 2 := fun
    | none => y v₁
    | some u => y u.1
  refine ⟨y', isComparisonModel_iff.mpr ⟨?_, ?_⟩⟩
  · rintro (none | u₁) (none | u₂) hadj'
    · exact False.elim (fuseVertices_adj_none_none.mp hadj')
    · have hSu₂ : S u₂ := fuseVertices_adj_none_some.mp hadj'
      have hor : G.Adj u₂.1 v₁ ∨ G.Adj u₂.1 v₂ := by
        by_contra hnor
        push Not at hnor
        exact (isValidFusionPred_iff.mp hS u₂).2 hnor hSu₂
      rcases hor with ha₁ | ha₂
      · simpa only [y', hx₁, hx_some u₂] using hy.dist_le_of_adj ha₁.symm
      · simpa only [y', hy_eq, hx₂, hx_some u₂] using hy.dist_le_of_adj ha₂.symm
    · have hSu₁ : S u₁ := fuseVertices_adj_some_none.mp hadj'
      have hor : G.Adj u₁.1 v₁ ∨ G.Adj u₁.1 v₂ := by
        by_contra hnor
        push Not at hnor
        exact (isValidFusionPred_iff.mp hS u₁).2 hnor hSu₁
      rcases hor with ha₁ | ha₂
      · simpa only [y', hx₁, hx_some u₁] using hy.dist_le_of_adj ha₁
      · simpa only [y', hy_eq, hx₂, hx_some u₁] using hy.dist_le_of_adj ha₂
    · have ha : G.Adj u₁.1 u₂.1 := fuseVertices_adj_some_some.mp hadj'
      simpa only [y', hx_some u₁, hx_some u₂] using hy.dist_le_of_adj ha
  · rintro (none | u₁) (none | u₂) hnadj'
    · simp [y']
    · have hnSu₂ : ¬ S u₂ := mt fuseVertices_adj_none_some.mpr hnadj'
      have hnand : ¬ (G.Adj u₂.1 v₁ ∧ G.Adj u₂.1 v₂) :=
        mt (isValidFusionPred_iff.mp hS u₂).1 hnSu₂
      by_cases ha₁ : G.Adj u₂.1 v₁
      · have hna₂ : ¬ G.Adj v₂ u₂.1 := fun h ↦ hnand ⟨ha₁, h.symm⟩
        simpa only [y', hy_eq, hx₂, hx_some u₂] using hy.dist_le_of_not_adj hna₂
      · have hna₁ : ¬ G.Adj v₁ u₂.1 := fun h ↦ ha₁ h.symm
        simpa only [y', hx₁, hx_some u₂] using hy.dist_le_of_not_adj hna₁
    · have hnSu₁ : ¬ S u₁ := mt fuseVertices_adj_some_none.mpr hnadj'
      have hnand : ¬ (G.Adj u₁.1 v₁ ∧ G.Adj u₁.1 v₂) :=
        mt (isValidFusionPred_iff.mp hS u₁).1 hnSu₁
      by_cases ha₁ : G.Adj u₁.1 v₁
      · have hna₂ : ¬ G.Adj u₁.1 v₂ := fun h ↦ hnand ⟨ha₁, h⟩
        simpa only [y', hy_eq, hx₂, hx_some u₁] using hy.dist_le_of_not_adj hna₂
      · simpa only [y', hx₁, hx_some u₁] using hy.dist_le_of_not_adj ha₁
    · have hna : ¬ G.Adj u₁.1 u₂.1 := mt fuseVertices_adj_some_some.mpr hnadj'
      simpa only [y', hx_some u₁, hx_some u₂] using hy.dist_le_of_not_adj hna

/-- Same-universe multi-step adjacent vertex fusion chains preserve `MeetsComparison X`. -/
theorem FusesChain.meetsComparison {A B : Type u} {X : Type*} [PseudoMetricSpace X]
    {G₁ : SimpleGraph A} {G₂ : SimpleGraph B} (hc : FusesChain G₁ G₂)
    (hG₂ : G₂.MeetsComparison X) : G₁.MeetsComparison X := by
  induction hc with
  | refl => exact hG₂
  | step hadj hS _ ih => exact ih (MeetsComparison.fuseVertices hadj hS hG₂)

/-- Multi-step adjacent vertex fusion is monotone for graph comparison: if `H ≺ G` and `X` meets
`G`-comparison, then `X` meets `H`-comparison (`graph-alexandrov-en.tex`, line 230). -/
theorem VertexFusesTo.meetsComparison {W V X : Type*} [PseudoMetricSpace X]
    {H : SimpleGraph W} {G : SimpleGraph V} (h : (VertexFusesTo H) G)
    (hG : G.MeetsComparison X) : H.MeetsComparison X := by
  obtain ⟨_, _, ⟨e⟩, hc⟩ := vertexFusesTo_iff.mp h
  exact ((FusesChain.meetsComparison hc) hG).of_iso e

end VertexFusionComparison

/-! ### Section 2: Induced Walk Weights and Walk Distance -/

namespace Walk

open SimpleGraph.Walk

section DistWeight

variable {V X : Type*} [Dist X] {G : SimpleGraph V}

/-- Total metric weight of a walk `p : G.Walk u v` under a vertex configuration `x : V → X`,
summing `Dist.dist (x a) (x b)` over the edges of `p` (`graph-alexandrov-en.tex`, line 396). -/
def distWeight (x : V → X) : {u v : V} → G.Walk u v → ℝ
  | _, _, .nil => 0
  | u, _, @SimpleGraph.Walk.cons _ _ _ b _ _ p => Dist.dist (x u) (x b) + distWeight x p

/-- Explicit recursive unfolding of `Papers.arxiv_2212_08016.Walk.distWeight`. -/
theorem distWeight_def (x : V → X) {u v : V} (p : G.Walk u v) :
    distWeight x p =
      match p with
      | .nil => 0
      | @SimpleGraph.Walk.cons _ _ a b _ _ q => Dist.dist (x a) (x b) + distWeight x q := by
  cases p <;> rfl

@[simp, grind =]
theorem distWeight_nil (x : V → X) {u : V} : distWeight x (.nil : G.Walk u u) = 0 := by
  rfl

@[simp, grind =]
theorem distWeight_cons (x : V → X) {u b v : V} (h : G.Adj u b) (p : G.Walk b v) :
    distWeight x (.cons h p) = Dist.dist (x u) (x b) + distWeight x p := by
  rfl

@[simp, grind =]
theorem distWeight_copy (x : V → X) {u v u' v' : V} (p : G.Walk u v) (hu : u = u')
    (hv : v = v') : distWeight x (p.copy hu hv) = distWeight x p := by
  subst hu hv
  rfl

@[simp, grind =]
theorem distWeight_append (x : V → X) {u v w : V} (p : G.Walk u v) (q : G.Walk v w) :
    distWeight x (p.append q) = distWeight x p + distWeight x q := by
  induction p with
  | nil => simp
  | cons _ _ ih => simp [ih, add_assoc]

/-- Splitting a walk `p` at an intermediate vertex `w ∈ p.support` decomposes its total edge weight
additively into `takeUntil` and `dropUntil`. -/
theorem distWeight_takeUntil_add_dropUntil [DecidableEq V] (x : V → X) {u v w : V}
    (p : G.Walk u v) (hw : w ∈ p.support) :
    distWeight x (p.takeUntil w hw) + distWeight x (p.dropUntil w hw) = distWeight x p := by
  rw [← distWeight_append, take_spec]

end DistWeight

section DistWeightPseudoMetric

variable {V X : Type*} [PseudoMetricSpace X] {G : SimpleGraph V}

/-- Walk weight is nonnegative for every walk. -/
theorem distWeight_nonneg (x : V → X) {u v : V} (p : G.Walk u v) : 0 ≤ distWeight x p := by
  induction p with
  | nil => simp
  | cons _ _ ih => exact add_nonneg _root_.dist_nonneg ih

@[simp, grind =]
theorem distWeight_reverse (x : V → X) {u v : V} (p : G.Walk u v) :
    distWeight x p.reverse = distWeight x p := by
  induction p with
  | nil => simp
  | cons _ _ ih =>
    simp only [reverse_cons, distWeight_append, ih, distWeight_cons, distWeight_nil, add_zero,
      _root_.dist_comm]
    ring

/-- Triangle inequality along a walk: the distance in `X` between the endpoints of `p` is at most
the total edge weight `distWeight x p`. -/
theorem dist_le_distWeight (x : V → X) {u v : V} (p : G.Walk u v) :
    Dist.dist (x u) (x v) ≤ distWeight x p := by
  induction p with
  | nil => simp
  | @cons a b c _ q ih =>
    exact (_root_.dist_triangle (x a) (x b) (x c)).trans (by simp only [distWeight_cons]; linarith)

/-- Dropping an initial prefix of a walk via `Walk.dropUntil` does not increase `distWeight`. -/
theorem distWeight_dropUntil_le [DecidableEq V] (x : V → X) {u v w : V} (p : G.Walk u v)
    (hw : w ∈ p.support) :
    distWeight x (p.dropUntil w hw) ≤ distWeight x p := by
  linarith [distWeight_takeUntil_add_dropUntil x p hw, distWeight_nonneg x (p.takeUntil w hw)]

/-- Loop-erasure via `Walk.bypass` does not increase total walk weight. -/
theorem distWeight_bypass_le [DecidableEq V] (x : V → X) {u v : V} (p : G.Walk u v) :
    distWeight x p.bypass ≤ distWeight x p := by
  induction p with
  | nil => simp [bypass]
  | cons _ q ih =>
    simp only [bypass]
    split_ifs with hs
    · exact (distWeight_dropUntil_le x q.bypass hs).trans
        (ih.trans (le_add_of_nonneg_left _root_.dist_nonneg))
    · simp only [distWeight_cons]
      linarith

/-- Shortening a walk `p` to the simple path `p.toPath` does not increase total walk weight. -/
theorem distWeight_toPath_le [DecidableEq V] (x : V → X) {u v : V} (p : G.Walk u v) :
    distWeight x (p.toPath : G.Walk u v) ≤ distWeight x p :=
  distWeight_bypass_le x p

end DistWeightPseudoMetric

end Walk

section WeightedWalkDistDef

variable {V X : Type*} [Dist X]

/-- The induced walk distance $\|u - v\|_G$ on `G` associated with `x : V → X`, defined as the
infimum of total edge weights `Walk.distWeight x p` over all walks `p : G.Walk u v`
(`graph-alexandrov-en.tex`, line 397). -/
noncomputable def weightedWalkDist (G : SimpleGraph V) (x : V → X) (u v : V) : ℝ :=
  ⨅ p : G.Walk u v, Walk.distWeight x p

/-- Explicit unfolding of `Papers.arxiv_2212_08016.weightedWalkDist`. -/
theorem weightedWalkDist_def (G : SimpleGraph V) (x : V → X) (u v : V) :
    weightedWalkDist G x u v = ⨅ p : G.Walk u v, Walk.distWeight x p := by
  rfl

end WeightedWalkDistDef

section WeightedWalkDist

variable {V X : Type*} [PseudoMetricSpace X]

private lemma bddBelow_range_distWeight (G : SimpleGraph V) (x : V → X) (u v : V) :
    BddBelow (Set.range fun p : G.Walk u v ↦ Walk.distWeight x p) :=
  ⟨0, by rintro _ ⟨p, rfl⟩; exact Walk.distWeight_nonneg x p⟩

/-- Every walk from `u` to `v` has weight at least `(weightedWalkDist G) x u v`. -/
theorem weightedWalkDist_le_distWeight {G : SimpleGraph V} (x : V → X) {u v : V}
    (p : G.Walk u v) : (weightedWalkDist G) x u v ≤ Walk.distWeight x p :=
  ciInf_le (bddBelow_range_distWeight G x u v) p

/-- On a graph where `u` and `v` are reachable, `(weightedWalkDist G) x u v` equals the infimum of
weights over simple paths `q : G.Path u v`. -/
theorem weightedWalkDist_eq_iInf_path {G : SimpleGraph V} (x : V → X) {u v : V}
    (hreach : G.Reachable u v) :
    (weightedWalkDist G) x u v = ⨅ q : G.Path u v, Walk.distWeight x (q : G.Walk u v) := by
  classical
  have hne_walk : Nonempty (G.Walk u v) := hreach
  have hne_path : Nonempty (G.Path u v) := ⟨hreach.some.toPath⟩
  have hbdd_path : BddBelow (Set.range fun q : G.Path u v ↦ Walk.distWeight x (q : G.Walk u v)) :=
    ⟨0, by rintro _ ⟨q, rfl⟩; exact Walk.distWeight_nonneg x (q : G.Walk u v)⟩
  refine le_antisymm ?_ ?_
  · exact le_ciInf fun q ↦ weightedWalkDist_le_distWeight x (q : G.Walk u v)
  · exact le_ciInf fun p ↦ (ciInf_le hbdd_path p.toPath).trans (Walk.distWeight_toPath_le x p)

/-- Walk distance is nonnegative. -/
theorem weightedWalkDist_nonneg (G : SimpleGraph V) (x : V → X) (u v : V) :
    0 ≤ (weightedWalkDist G) x u v := by
  rw [weightedWalkDist_def]
  exact Real.iInf_nonneg fun p ↦ Walk.distWeight_nonneg x p

@[simp, grind =]
theorem weightedWalkDist_self (G : SimpleGraph V) (x : V → X) (u : V) :
    (weightedWalkDist G) x u u = 0 :=
  le_antisymm
    (by simpa using weightedWalkDist_le_distWeight (G := G) x (SimpleGraph.Walk.nil : G.Walk u u))
    ((weightedWalkDist_nonneg G) x u u)

/-- Symmetry of the induced walk distance. -/
theorem weightedWalkDist_comm (G : SimpleGraph V) (x : V → X) (u v : V) :
    (weightedWalkDist G) x u v = (weightedWalkDist G) x v u := by
  by_cases hreach : G.Reachable u v
  · have hne₁ : Nonempty (G.Walk u v) := hreach
    have hne₂ : Nonempty (G.Walk v u) := hreach.symm
    refine le_antisymm ?_ ?_
    · exact le_ciInf fun p ↦
        (weightedWalkDist_le_distWeight x p.reverse).trans (Walk.distWeight_reverse x p).le
    · exact le_ciInf fun p ↦
        (weightedWalkDist_le_distWeight x p.reverse).trans (Walk.distWeight_reverse x p).le
  · have h₁ : IsEmpty (G.Walk u v) := ⟨fun p ↦ hreach ⟨p⟩⟩
    have h₂ : IsEmpty (G.Walk v u) := ⟨fun p ↦ hreach ⟨p.reverse⟩⟩
    simp [weightedWalkDist_def]

/-- When `u` and `v` lie in the same connected component (`G.Reachable u v`), the induced walk
distance dominates `Dist.dist (x u) (x v)` (`graph-alexandrov-en.tex`, lines 398–400). -/
theorem dist_le_weightedWalkDist {G : SimpleGraph V} (x : V → X) {u v : V}
    (hreach : G.Reachable u v) :
    Dist.dist (x u) (x v) ≤ (weightedWalkDist G) x u v := by
  have : Nonempty (G.Walk u v) := hreach
  exact le_ciInf fun (p : G.Walk u v) ↦ Walk.dist_le_distWeight x p

/-- For adjacent vertices `u` and `v`, the induced walk distance is at most
`Dist.dist (x u) (x v)`. -/
theorem weightedWalkDist_le_dist_of_adj {G : SimpleGraph V} (x : V → X) {u v : V}
    (hadj : G.Adj u v) : (weightedWalkDist G) x u v ≤ Dist.dist (x u) (x v) := by
  simpa using weightedWalkDist_le_distWeight x hadj.toWalk

/-- For adjacent vertices `u` and `v`, the induced walk distance equals `Dist.dist (x u) (x v)`. -/
theorem weightedWalkDist_eq_dist_of_adj {G : SimpleGraph V} (x : V → X) {u v : V}
    (hadj : G.Adj u v) : (weightedWalkDist G) x u v = Dist.dist (x u) (x v) :=
  le_antisymm (weightedWalkDist_le_dist_of_adj x hadj) (dist_le_weightedWalkDist x hadj.reachable)

/-- Triangle inequality for the induced walk distance on a connected graph. -/
theorem weightedWalkDist_triangle {G : SimpleGraph V} (hconn : G.Connected) (x : V → X)
    (u v w : V) :
    (weightedWalkDist G) x u w ≤ (weightedWalkDist G) x u v + (weightedWalkDist G) x v w := by
  have hne₁ : Nonempty (G.Walk u v) := hconn u v
  have hne₂ : Nonempty (G.Walk v w) := hconn v w
  rw [weightedWalkDist_def G x u v, weightedWalkDist_def G x v w]
  refine le_ciInf_add_ciInf fun p q ↦ ?_
  simpa [Walk.distWeight_append] using weightedWalkDist_le_distWeight x (p.append q)

/-- Cut-vertex additivity of the induced walk distance on a connected graph with multipath level
function `ℓ`: if `u₀` is the unique vertex at level `ℓ u₀` and `ℓ u₀` lies between `ℓ w` and
`ℓ v`, then every walk between `w` and `v` passes through `u₀`, so
`(weightedWalkDist G) x w v = (weightedWalkDist G) x w u₀ + (weightedWalkDist G) x u₀ v`. -/
theorem IsMultipathLevel.weightedWalkDist_eq_add_of_unique_level {G : SimpleGraph V}
    {ℓ : V → ℤ} (hℓ : (IsMultipathLevel G) ℓ) (hconn : G.Connected) (x : V → X)
    {w u₀ v : V} (huniq : ∀ z, ℓ z = ℓ u₀ → z = u₀)
    (hmin : min (ℓ w) (ℓ v) ≤ ℓ u₀) (hmax : ℓ u₀ ≤ max (ℓ w) (ℓ v)) :
    (weightedWalkDist G) x w v = (weightedWalkDist G) x w u₀ + (weightedWalkDist G) x u₀ v := by
  classical
  refine le_antisymm (weightedWalkDist_triangle hconn x w u₀ v) ?_
  have hne : Nonempty (G.Walk w v) := hconn w v
  refine le_ciInf fun p ↦ ?_
  obtain ⟨z, hz_mem, hz_eq⟩ := hℓ.exists_mem_support_eq_of_between p hmin hmax
  obtain rfl : z = u₀ := huniq z hz_eq
  rw [← Walk.distWeight_takeUntil_add_dropUntil x p hz_mem]
  exact add_le_add (weightedWalkDist_le_distWeight x (p.takeUntil z hz_mem))
    (weightedWalkDist_le_distWeight x (p.dropUntil z hz_mem))

end WeightedWalkDist

/-! ### Section 3: Real-Line Comparison Models for Trivial Multipath Sequences -/

section MultipathComparison

private lemma eq_of_level_eq_of_card_one {m : ℕ} {k : Fin (m + 1) → ℕ} {s : Fin (m + 1)}
    (hks : k s = 1) {a b : Σ i : Fin (m + 1), Fin (k i)} (ha : a.1 = s) (hb : b.1 = s) :
    a = b := by
  rcases a with ⟨i, ja⟩
  rcases b with ⟨i', jb⟩
  dsimp at ha hb
  subst ha hb
  congr 1
  exact Fin.ext (by omega)

/-- Core real-line comparison model construction (`graph-alexandrov-en.tex`, lines 406–415): if a
positive multipath sequence `k` admits an anchor level `s` with `k s = 1`, `s ≤ 2`, and `k i = 1`
at every level `i > s` that sits at least `2` levels below `m`, then `multipathOfSeq k` meets
comparison in every pseudometric space via `y a = ± ‖w - a‖_Γ`. -/
private lemma meetsComparison_multipathOfSeq_of_anchor {m : ℕ} {k : Fin (m + 1) → ℕ}
    (hk_pos : ∀ i, 0 < k i) (s : Fin (m + 1)) (hks : k s = 1) (hs_le : s.val ≤ 2)
    (hright : ∀ i : Fin (m + 1), s.val < i.val → i.val + 2 ≤ m → k i = 1)
    (X : Type*) [PseudoMetricSpace X] :
    (multipathOfSeq k).MeetsComparison X := by
  have hconn := connected_multipathOfSeq hk_pos
  have hℓ := isMultipathLevel_multipathOfSeq k
  let w : Σ i : Fin (m + 1), Fin (k i) := ⟨s, ⟨0, by omega⟩⟩
  refine meetsComparison_of_real_models fun x ↦ ?_
  let d := (weightedWalkDist (multipathOfSeq k)) x
  let y : (Σ i : Fin (m + 1), Fin (k i)) → ℝ := fun a ↦
    if s.val < a.1.val then d w a else -d w a
  have hy_w : y w = 0 := by simp [y, d, w]
  have hadj_ineq : ∀ a b, (multipathOfSeq k).Adj a b →
      Dist.dist (y a) (y b) ≤ Dist.dist (x a) (x b) := by
    intro a b hadj
    have hab_le : d a b ≤ Dist.dist (x a) (x b) := weightedWalkDist_le_dist_of_adj x hadj
    have htri₁ : d w a ≤ d w b + d b a := weightedWalkDist_triangle hconn x w b a
    have htri₂ : d w b ≤ d w a + d a b := weightedWalkDist_triangle hconn x w a b
    have hcomm : d b a = d a b := weightedWalkDist_comm (multipathOfSeq k) x b a
    have hstep : |(a.1.val : ℤ) - (b.1.val : ℤ)| ≤ 1 := (multipathOfSeq_adj.mp hadj).2
    rw [abs_le] at hstep
    rw [Real.dist_eq]
    by_cases ha : s.val < a.1.val <;> by_cases hb : s.val < b.1.val
    · simp only [y, ha, hb, ↓reduceIte, abs_le]
      exact ⟨by linarith, by linarith⟩
    · have hbs : b.1 = s := Fin.ext (by omega)
      have hbw : b = w := eq_of_level_eq_of_card_one hks hbs rfl
      subst hbw
      have hdwa_nonneg : 0 ≤ d w a := (weightedWalkDist_nonneg (multipathOfSeq k)) x w a
      simp only [hy_w, sub_zero]
      simp only [y, ha, ↓reduceIte, abs_of_nonneg hdwa_nonneg]
      rwa [hcomm]
    · have has : a.1 = s := Fin.ext (by omega)
      have haw : a = w := eq_of_level_eq_of_card_one hks has rfl
      subst haw
      have hdwb_nonneg : 0 ≤ d w b := (weightedWalkDist_nonneg (multipathOfSeq k)) x w b
      simp only [hy_w, zero_sub, abs_neg]
      simp only [y, hb, ↓reduceIte, abs_of_nonneg hdwb_nonneg]
      exact hab_le
    · simp only [y, ha, hb, ↓reduceIte, abs_le]
      exact ⟨by linarith, by linarith⟩
  have hnadj_ordered : ∀ a b, a.1.val + 2 ≤ b.1.val →
      Dist.dist (x a) (x b) ≤ Dist.dist (y a) (y b) := by
    intro a b hab2
    have hdist_le : Dist.dist (x a) (x b) ≤ d a b := dist_le_weightedWalkDist x (hconn a b)
    rw [Real.dist_eq]
    by_cases hb : b.1.val ≤ s.val
    · have hbs : b.1 = s := Fin.ext (by omega)
      have hbw : b = w := eq_of_level_eq_of_card_one hks hbs rfl
      subst hbw
      have ha_nlt : ¬ s.val < a.1.val := by omega
      have hdwa_nonneg : 0 ≤ d w a := (weightedWalkDist_nonneg (multipathOfSeq k)) x w a
      rw [hy_w, sub_zero]
      simp only [y, ha_nlt, ↓reduceIte, abs_neg, abs_of_nonneg hdwa_nonneg]
      have hcomm : d a w = d w a := weightedWalkDist_comm (multipathOfSeq k) x a w
      rwa [hcomm] at hdist_le
    · by_cases ha : a.1.val ≤ s.val
      · have ha_nlt : ¬ s.val < a.1.val := by omega
        have hb_lt : s.val < b.1.val := by omega
        have htri : d a b ≤ d a w + d w b := weightedWalkDist_triangle hconn x a w b
        have hcomm : d a w = d w a := weightedWalkDist_comm (multipathOfSeq k) x a w
        have hdwa : 0 ≤ d w a := (weightedWalkDist_nonneg (multipathOfSeq k)) x w a
        have hdwb : 0 ≤ d w b := (weightedWalkDist_nonneg (multipathOfSeq k)) x w b
        simp only [y, ha_nlt, hb_lt, ↓reduceIte]
        have heq : |-d w a - d w b| = d w a + d w b := by
          rw [show -d w a - d w b = -(d w a + d w b) by ring, abs_neg,
            abs_of_nonneg (add_nonneg hdwa hdwb)]
        linarith
      · have ha_lt : s.val < a.1.val := by omega
        have hb_lt : s.val < b.1.val := by omega
        have hbm : b.1.val ≤ m := Nat.le_of_lt_succ b.1.isLt
        have hka : k a.1 = 1 := hright a.1 ha_lt (by omega)
        have hadd : d w b = d w a + d a b :=
          hℓ.weightedWalkDist_eq_add_of_unique_level hconn x
            (fun z hz ↦ eq_of_level_eq_of_card_one hka (Fin.ext (by omega)) rfl)
            (by change min (s.val : ℤ) (b.1.val : ℤ) ≤ (a.1.val : ℤ); rw [min_le_iff]; omega)
            (by change (a.1.val : ℤ) ≤ max (s.val : ℤ) (b.1.val : ℤ); rw [le_max_iff]; omega)
        have hdab : 0 ≤ d a b := (weightedWalkDist_nonneg (multipathOfSeq k)) x a b
        simp only [y, ha_lt, hb_lt, ↓reduceIte]
        have heq : |d w a - d w b| = d a b := by
          rw [show d w a - d w b = -d a b by linarith, abs_neg, abs_of_nonneg hdab]
        linarith
  refine ⟨y, isComparisonModel_iff_ne.mpr ⟨hadj_ineq, fun a b hne hnadj ↦ ?_⟩⟩
  have hlev_gt : 1 < |(a.1.val : ℤ) - (b.1.val : ℤ)| := by
    by_contra hle
    push Not at hle
    exact hnadj (multipathOfSeq_adj.mpr ⟨hne, hle⟩)
  rcases lt_or_gt_of_ne (by
      intro heq
      rw [heq, sub_self, abs_zero] at hlev_gt
      omega : (a.1.val : ℤ) ≠ (b.1.val : ℤ)) with hlt | hgt
  · exact hnadj_ordered a b (by
      rw [abs_of_neg (sub_neg.mpr hlt)] at hlev_gt
      omega)
  · rw [_root_.dist_comm (x a) (x b), _root_.dist_comm (y a) (y b)]
    exact hnadj_ordered b a (by
      rw [abs_of_pos (sub_pos.mpr hgt)] at hlev_gt
      omega)

/-- Every positive multipath sequence `k` satisfying `IsTrivialMultipathSeq k` yields a multipath
`multipathOfSeq k` whose graph comparison holds in every pseudometric space `X`
(`graph-alexandrov-en.tex`, lines 393–416). -/
theorem meetsComparison_multipathOfSeq_of_isTrivialMultipathSeq {m : ℕ} {k : Fin (m + 1) → ℕ}
    (hk_pos : ∀ i, 0 < k i) (htriv : IsTrivialMultipathSeq k)
    (X : Type*) [PseudoMetricSpace X] :
    (multipathOfSeq k).MeetsComparison X := by
  by_cases hm1 : m ≤ 1
  · have htop : multipathOfSeq k = ⊤ := by
      ext a b
      simp only [multipathOfSeq_adj, top_adj, and_iff_left_iff_imp]
      intro _
      have ha := a.1.isLt
      have hb := b.1.isLt
      rw [abs_le]
      omega
    rw [htop]
    exact meetsComparison_top
  · obtain ⟨hm4, hm3, hm2⟩ := isTrivialMultipathSeq_iff.mp htriv
    by_cases h2 : m = 2
    · rcases hm2 h2 with hk0 | hk1 | hk2
      · exact meetsComparison_multipathOfSeq_of_anchor hk_pos ⟨0, by omega⟩ hk0 (by simp)
          (fun i hi₁ hi₂ ↦ by exfalso; dsimp at hi₁; omega) X
      · exact meetsComparison_multipathOfSeq_of_anchor hk_pos ⟨1, by omega⟩ hk1 (by simp)
          (fun i hi₁ hi₂ ↦ by exfalso; dsimp at hi₁; omega) X
      · exact meetsComparison_multipathOfSeq_of_anchor hk_pos ⟨2, by omega⟩ hk2 (by simp)
          (fun i hi₁ hi₂ ↦ by exfalso; dsimp at hi₁; omega) X
    · by_cases h3 : m = 3
      · rcases hm3 h3 with hk1 | hk2
        · exact meetsComparison_multipathOfSeq_of_anchor hk_pos ⟨1, by omega⟩ hk1 (by simp)
            (fun i hi₁ hi₂ ↦ by exfalso; dsimp at hi₁; omega) X
        · exact meetsComparison_multipathOfSeq_of_anchor hk_pos ⟨2, by omega⟩ hk2 (by simp)
            (fun i hi₁ hi₂ ↦ by exfalso; dsimp at hi₁; omega) X
      · have hm_ge4 : 4 ≤ m := by omega
        exact meetsComparison_multipathOfSeq_of_anchor hk_pos ⟨2, by omega⟩
          (hm4 hm_ge4 ⟨2, by omega⟩ (by simp) (by dsimp; omega)) (by simp)
          (fun i hi₁ hi₂ ↦ hm4 hm_ge4 i (by dsimp at hi₁; omega) (by omega)) X

/-- Any graph `G` isomorphic to a multipath with a trivial positive level sequence satisfies
`G.MeetsComparison X` in every pseudometric space `X`. -/
theorem meetsComparison_of_isMultipathWithSeq_of_isTrivialMultipathSeq {V : Type*}
    {G : SimpleGraph V} {m : ℕ} {k : Fin (m + 1) → ℕ}
    (hG : (IsMultipathWithSeq G) k) (htriv : IsTrivialMultipathSeq k)
    (X : Type*) [PseudoMetricSpace X] :
    G.MeetsComparison X := by
  obtain ⟨hk_pos, ⟨e⟩⟩ := isMultipathWithSeq_iff.mp hG
  exact (meetsComparison_multipathOfSeq_of_isTrivialMultipathSeq hk_pos htriv X).of_iso e

/-- Every valid 5-array attached path-clique graph `attachedPathCliqueGraph m₁ k₁ ℓ k₂ m₂` meets
graph comparison in every pseudometric space `X` (`graph-alexandrov-en.tex`, lines 188–195 and
393–416). -/
theorem meetsComparison_attachedPathCliqueGraph {m₁ k₁ ℓ k₂ m₂ : ℕ}
    (h : IsValidPathCliqueParams m₁ k₁ ℓ k₂ m₂)
    (X : Type*) [PseudoMetricSpace X] :
    (attachedPathCliqueGraph m₁ k₁ ℓ k₂ m₂).MeetsComparison X := by
  obtain ⟨_, k, hseq, htriv⟩ := exists_isTrivialMultipathSeq_attachedPathCliqueGraph h
  exact meetsComparison_of_isMultipathWithSeq_of_isTrivialMultipathSeq hseq htriv X

/-- Every path graph `pathGraph n` meets graph comparison in every pseudometric space `X`. -/
theorem meetsComparison_pathGraph {n : ℕ} {X : Type*} [PseudoMetricSpace X] :
    (pathGraph n).MeetsComparison X := by
  cases n with
  | zero => exact meetsComparison_of_subsingleton_verts
  | succ ℓ =>
    let e : pathGraph (ℓ + 1) ≃g attachedPathCliqueGraph 0 0 ℓ 0 0 :=
      { toFun := fun i ↦ Sum.inr (Sum.inl i)
        invFun := fun
          | Sum.inl a => a.elim0
          | Sum.inr (Sum.inl i) => i
          | Sum.inr (Sum.inr b) => b.elim0
        left_inv := fun _ ↦ rfl
        right_inv := fun
          | Sum.inl a => a.elim0
          | Sum.inr (Sum.inl _) => rfl
          | Sum.inr (Sum.inr b) => b.elim0
        map_rel_iff' := attachedPathCliqueGraph_adj_inr_inl_inr_inl }
    have hvalid : IsValidPathCliqueParams 0 0 ℓ 0 0 :=
      isValidPathCliqueParams_iff.mpr ⟨le_rfl, le_rfl, fun h ↦ h, fun h ↦ h⟩
    exact (meetsComparison_attachedPathCliqueGraph hvalid X).of_iso e

end MultipathComparison

end Papers.arxiv_2212_08016
