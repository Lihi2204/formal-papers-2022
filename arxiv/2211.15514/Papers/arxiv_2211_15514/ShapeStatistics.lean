module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aditi Basu Bal, Xiaoyang Guo, Tom Needham,
   Anuj Srivastava, "Statistical Shape Analysis of Shape Graphs with Applications to Retinal
   Blood-Vessel Networks", arXiv:2211.15514 (v1), https://arxiv.org/abs/2211.15514. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Papers.arxiv_2211_15514.MultiscaleAndStatistics
public import Papers.arxiv_2211_15514.Registration
public import Papers.arxiv_2211_15514.SRVF

/-!
# Nonlinear Quotient Statistics, Extended-Node Fréchet Means, and Aligned $L^2$-SRVF TPCA

This module complements `Papers.arxiv_2211_15514.MultiscaleAndStatistics` for Section 4.1
(`main.tex` lines 528–602) of Aditi Basu Bal, Xiaoyang Guo, Tom Needham, and Anuj Srivastava,
*Statistical Shape Analysis of Shape Graphs with Applications to Retinal Blood-Vessel Networks*
(`arXiv:2211.15514v1`).

While `MultiscaleAndStatistics.lean` develops Algorithm 1's linear averaging step and TPCA Gram
matrix over abstract `[InnerProductSpace ℝ]` coordinate spaces, this module formalizes:

* **Divergence-polymorphic Algorithm 1 objective (`algoMeanObjectiveDiv`)**: alternating
  registration and componentwise Fréchet mean descent for arbitrary pseudometric edge spaces `X`
  and arbitrary node divergences `D : Y → Y → ℝ` (without requiring `[PseudoMetricSpace Y]`).
* **Exact closed-form node Fréchet mean on `(ExtendedPlanarPoint, extendedNodeDist E)`**:
  `frechetMeanExtendedNode E F` minimizes $\sum_i D_{\mathrm{ext}}(y, F_i)^2$ globally over
  $y \in \mathbb{R}^2 \cup \{\star\}$, and coincides with `some (centroid F)` whenever all nodes
  are real and their within-cluster sum of squares is at most $m E^2$.
* **Direct nonlinear-quotient alternating Fréchet descent**:
  `algoMeanObjectiveDiv_nonlinearFrechetStep_le` and
  `shapeGraphFrechetObjective_nonlinearAlgoMeanStep_le` directly on
  `NodeAttributedGraph V (WeightedShapeWith η SRVFShape) ExtendedPlanarPoint` with
  `extendedNodeDist E`.
* **Apex-regime separation witness**: `weightedShape_srvfShape_weightAvg_not_frechetMean`
  constructively proves that for edge pairs with large SRV separation $d_{\mathrm{SRV}} \ge 4$ at
  unit weights, NO weight-$1$ weighted shape `(q, 1)` can minimize $\sum d_1^2$—the zero-weight
  apex `([0], 0)` strictly beats every `(q, 1)`—so Algorithm 1's coordinate average in Step 3 is
  exact in the aligned $L^2$-SRVF tangent model rather than a global $d_\eta^2$ minimizer in the
  apex regime.
* **Concrete $L^2$-SRVF + planar instantiation**: `AlignedWeightedEdge`, `alignedSampleMeanGraph`,
  `alignedShapeGraph_algoMeanStep_le`, `alignedTPCAGramMatrix`, and
  `weightedShapeDist_le_dist_alignedWeightedEdge` connecting aligned `L2SRVF × ℝ` coordinates
  to `WeightedShapeWith η SRVFShape`.
-/

public section

namespace Papers.arxiv_2211_15514

open Set PaperLib
open scoped BigOperators

/-! ### Divergence-polymorphic alternating Algorithm 1 objective -/

/-- Divergence-polymorphic joint registration-and-template objective
$\sum_{i} \mathrm{cost}_\lambda(D; G_\mu, G^i, \sigma_i)^2$ for alternating Fréchet mean
estimation over arbitrary edge pseudometric spaces `[PseudoMetricSpace X]` and node divergences
`D : Y → Y → ℝ`. -/
noncomputable def algoMeanObjectiveDiv {ι V X Y : Type*} [Fintype ι] [Fintype V]
    [PseudoMetricSpace X] (lam : ℝ) (D : Y → Y → ℝ)
    (sample : ι → NodeAttributedGraph V X Y) (σ : ι → Equiv.Perm V)
    (Gμ : NodeAttributedGraph V X Y) : ℝ :=
  ∑ i : ι, graphMatchCost lam D Gμ (sample i) (σ i) ^ 2

theorem algoMeanObjectiveDiv_def {ι V X Y : Type*} [Fintype ι] [Fintype V]
    [PseudoMetricSpace X] (lam : ℝ) (D : Y → Y → ℝ)
    (sample : ι → NodeAttributedGraph V X Y) (σ : ι → Equiv.Perm V)
    (Gμ : NodeAttributedGraph V X Y) :
    algoMeanObjectiveDiv lam D sample σ Gμ =
      ∑ i : ι, graphMatchCost lam D Gμ (sample i) (σ i) ^ 2 := by
  rfl

/-- `shapeGraphFrechetObjective` is bounded above by `algoMeanObjectiveDiv` for any divergence `D`
and any node alignment `σ`. -/
theorem shapeGraphFrechetObjective_le_algoMeanObjectiveDiv
    {ι V X Y : Type*} [Fintype ι] [Fintype V] [DecidableEq V] [PseudoMetricSpace X]
    (lam : ℝ) (D : Y → Y → ℝ) (sample : ι → NodeAttributedGraph V X Y)
    (σ : ι → Equiv.Perm V) (Gμ : NodeAttributedGraph V X Y) :
    shapeGraphFrechetObjective lam D sample Gμ ≤ algoMeanObjectiveDiv lam D sample σ Gμ := by
  rw [shapeGraphFrechetObjective_def, algoMeanObjectiveDiv_def]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  exact sq_le_sq'
    (by linarith [dGraph_nonneg lam D Gμ (sample i),
      graphMatchCost_nonneg lam D Gμ (sample i) (σ i)])
    (dGraph_le_graphMatchCost lam D Gμ (sample i) (σ i))

/-- Registration update descent for arbitrary divergence `D`: matching each sample graph $G^i$ to
$G_\mu$ by an optimal permutation $\sigma_i^* \in S_V$ never increases `algoMeanObjectiveDiv`. -/
theorem algoMeanObjectiveDiv_registrationStep_le
    {ι V X Y : Type*} [Fintype ι] [Fintype V] [DecidableEq V] [PseudoMetricSpace X]
    (lam : ℝ) (D : Y → Y → ℝ) (sample : ι → NodeAttributedGraph V X Y)
    (σ σStar : ι → Equiv.Perm V) (Gμ : NodeAttributedGraph V X Y)
    (hStar : ∀ i : ι, dGraph lam D Gμ (sample i) =
      graphMatchCost lam D Gμ (sample i) (σStar i)) :
    algoMeanObjectiveDiv lam D sample σStar Gμ ≤ algoMeanObjectiveDiv lam D sample σ Gμ := by
  have hEq : algoMeanObjectiveDiv lam D sample σStar Gμ =
      shapeGraphFrechetObjective lam D sample Gμ := by
    rw [algoMeanObjectiveDiv_def, shapeGraphFrechetObjective_def]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hStar i]
  rw [hEq]
  exact shapeGraphFrechetObjective_le_algoMeanObjectiveDiv lam D sample σ Gμ

/-- Componentwise sum-of-squares decomposition of `algoMeanObjectiveDiv` when
$\lambda \in [0, 1]$. -/
theorem algoMeanObjectiveDiv_eq_sum_components
    {ι V X Y : Type*} [Fintype ι] [Fintype V] [PseudoMetricSpace X]
    {lam : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1) (D : Y → Y → ℝ)
    (sample : ι → NodeAttributedGraph V X Y) (σ : ι → Equiv.Perm V)
    (G : NodeAttributedGraph V X Y) :
    algoMeanObjectiveDiv lam D sample σ G =
      lam * (∑ p : V × V, ∑ i : ι,
        dist (G.adj p) ((alignNodeAttributedGraph (σ i) (sample i)).adj p) ^ 2) +
      (1 - lam) * (∑ v : V, ∑ i : ι,
        D (G.nodeFeat v) ((alignNodeAttributedGraph (σ i) (sample i)).nodeFeat v) ^ 2) := by
  rw [algoMeanObjectiveDiv_def]
  have hterm : ∀ i : ι, graphMatchCost lam D G (sample i) (σ i) ^ 2 =
      lam * (∑ j : V, ∑ k : V,
        dist (G.adj (k, j)) ((alignNodeAttributedGraph (σ i) (sample i)).adj (k, j)) ^ 2) +
      (1 - lam) * (∑ v : V,
        D (G.nodeFeat v) ((alignNodeAttributedGraph (σ i) (sample i)).nodeFeat v) ^ 2) := by
    intro i
    simp only [alignNodeAttributedGraph_adj, alignNodeAttributedGraph_nodeFeat]
    exact graphMatchCost_sq hlam D G (sample i) (σ i)
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1
  · congr 1
    rw [Finset.sum_comm]
    have hprod :
        ∑ j : V, ∑ i : ι, ∑ k : V,
            dist (G.adj (k, j)) ((alignNodeAttributedGraph (σ i) (sample i)).adj (k, j)) ^ 2 =
          ∑ p : V × V, ∑ i : ι,
            dist (G.adj p) ((alignNodeAttributedGraph (σ i) (sample i)).adj p) ^ 2 := by
      rw [Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_comm]
    exact hprod
  · congr 1
    rw [Finset.sum_comm]

/-- Componentwise Fréchet update optimality for `algoMeanObjectiveDiv`: if `Gμ'` minimizes the
edge-slot sum of squared distances and node-slot sum of squared divergences relative to the aligned
graphs, then `algoMeanObjectiveDiv lam D sample σ Gμ' ≤ algoMeanObjectiveDiv lam D sample σ G`. -/
theorem algoMeanObjectiveDiv_frechetMeanStep_le
    {ι V X Y : Type*} [Fintype ι] [Fintype V] [PseudoMetricSpace X]
    {lam : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1) (D : Y → Y → ℝ)
    (sample : ι → NodeAttributedGraph V X Y) (σ : ι → Equiv.Perm V)
    (Gμ' G : NodeAttributedGraph V X Y)
    (hadj : ∀ p : V × V,
      ∑ i : ι, dist (Gμ'.adj p) ((alignNodeAttributedGraph (σ i) (sample i)).adj p) ^ 2 ≤
        ∑ i : ι, dist (G.adj p) ((alignNodeAttributedGraph (σ i) (sample i)).adj p) ^ 2)
    (hnode : ∀ v : V,
      ∑ i : ι, D (Gμ'.nodeFeat v) ((alignNodeAttributedGraph (σ i) (sample i)).nodeFeat v) ^ 2 ≤
        ∑ i : ι, D (G.nodeFeat v) ((alignNodeAttributedGraph (σ i) (sample i)).nodeFeat v) ^ 2) :
    algoMeanObjectiveDiv lam D sample σ Gμ' ≤ algoMeanObjectiveDiv lam D sample σ G := by
  rw [algoMeanObjectiveDiv_eq_sum_components hlam, algoMeanObjectiveDiv_eq_sum_components hlam]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ ↦ hadj p) hlam.1)
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _ ↦ hnode v) (sub_nonneg.mpr hlam.2))

/-- Full alternating Fréchet-step descent for `shapeGraphFrechetObjective` over arbitrary edge
pseudometric spaces `X` and node divergences `D`. -/
theorem shapeGraphFrechetObjective_algoMeanFrechetStep_le
    {ι V X Y : Type*} [Fintype ι] [Fintype V] [DecidableEq V] [PseudoMetricSpace X]
    {lam : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1) (D : Y → Y → ℝ)
    (sample : ι → NodeAttributedGraph V X Y) (σ : ι → Equiv.Perm V)
    (Gμ Gμ' : NodeAttributedGraph V X Y)
    (hStar : ∀ i : ι, dGraph lam D Gμ (sample i) =
      graphMatchCost lam D Gμ (sample i) (σ i))
    (hadj : ∀ p : V × V,
      ∑ i : ι, dist (Gμ'.adj p) ((alignNodeAttributedGraph (σ i) (sample i)).adj p) ^ 2 ≤
        ∑ i : ι, dist (Gμ.adj p) ((alignNodeAttributedGraph (σ i) (sample i)).adj p) ^ 2)
    (hnode : ∀ v : V,
      ∑ i : ι, D (Gμ'.nodeFeat v) ((alignNodeAttributedGraph (σ i) (sample i)).nodeFeat v) ^ 2 ≤
        ∑ i : ι, D (Gμ.nodeFeat v) ((alignNodeAttributedGraph (σ i) (sample i)).nodeFeat v) ^ 2) :
    shapeGraphFrechetObjective lam D sample Gμ' ≤ shapeGraphFrechetObjective lam D sample Gμ := by
  calc
    shapeGraphFrechetObjective lam D sample Gμ'
        ≤ algoMeanObjectiveDiv lam D sample σ Gμ' :=
      shapeGraphFrechetObjective_le_algoMeanObjectiveDiv lam D sample σ Gμ'
    _ ≤ algoMeanObjectiveDiv lam D sample σ Gμ :=
      algoMeanObjectiveDiv_frechetMeanStep_le hlam D sample σ Gμ' Gμ hadj hnode
    _ = shapeGraphFrechetObjective lam D sample Gμ := by
      rw [algoMeanObjectiveDiv_def, shapeGraphFrechetObjective_def]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hStar i]

/-! ### Exact closed-form Fréchet mean on `(ExtendedPlanarPoint, extendedNodeDist E)` -/

section ExtendedNodeFrechetMean

/-- Subset of indices whose extended planar node feature is a real point `some x` in `ℝ²`. -/
def realNodeIndices {ι : Type*} [Fintype ι] (F : ι → ExtendedPlanarPoint) : Finset ι :=
  Finset.univ.filter fun i ↦ (F i).isSome

/-- Subset of indices whose extended planar node feature is the null point `none` ($\star$). -/
def nullNodeIndices {ι : Type*} [Fintype ι] (F : ι → ExtendedPlanarPoint) : Finset ι :=
  Finset.univ.filter fun i ↦ (F i).isNone

/-- Euclidean coordinate of an extended node feature (defaulting to `0` at `none`). -/
def realNodeCoord (x : ExtendedPlanarPoint) : PlanarPoint :=
  x.getD 0

/-- Euclidean centroid of the real-valued entries of `F : ι → ExtendedPlanarPoint`. -/
noncomputable def realNodeCentroid {ι : Type*} [Fintype ι] (F : ι → ExtendedPlanarPoint) :
    PlanarPoint :=
  (realNodeIndices F).centroid ℝ (fun i ↦ realNodeCoord (F i))

theorem realNodeIndices_def {ι : Type*} [Fintype ι] (F : ι → ExtendedPlanarPoint) :
    realNodeIndices F = Finset.univ.filter fun i ↦ (F i).isSome := by rfl

theorem nullNodeIndices_def {ι : Type*} [Fintype ι] (F : ι → ExtendedPlanarPoint) :
    nullNodeIndices F = Finset.univ.filter fun i ↦ (F i).isNone := by rfl

theorem realNodeCoord_def (x : ExtendedPlanarPoint) : realNodeCoord x = x.getD 0 := by rfl

theorem realNodeCentroid_def {ι : Type*} [Fintype ι] (F : ι → ExtendedPlanarPoint) :
    realNodeCentroid F = (realNodeIndices F).centroid ℝ (fun i ↦ realNodeCoord (F i)) := by rfl

theorem sum_extendedNodeDist_sq_none {ι : Type*} [Fintype ι] (E : ℝ)
    (F : ι → ExtendedPlanarPoint) :
    ∑ i : ι, extendedNodeDist E none (F i) ^ 2 = ((realNodeIndices F).card : ℝ) * E ^ 2 := by
  classical
  have hsplit :
      (Finset.univ : Finset ι) = realNodeIndices F ∪ nullNodeIndices F := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_union, realNodeIndices, nullNodeIndices,
      Finset.mem_filter, true_and, true_iff]
    cases F i <;> simp
  have hdisj : Disjoint (realNodeIndices F) (nullNodeIndices F) := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    simp only [realNodeIndices, nullNodeIndices, Finset.mem_filter, Finset.mem_univ, true_and,
      Option.isSome_iff_exists, Option.isNone_iff_eq_none] at h1 h2
    rcases h1 with ⟨p, hp⟩
    rw [hp] at h2
    cases h2
  rw [hsplit, Finset.sum_union hdisj]
  have hnone : ∑ i ∈ nullNodeIndices F, extendedNodeDist E none (F i) ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    simp only [nullNodeIndices, Finset.mem_filter, Option.isNone_iff_eq_none] at hi
    rw [hi.2, extendedNodeDist_none_none]
    norm_num
  have hreal : ∑ i ∈ realNodeIndices F, extendedNodeDist E none (F i) ^ 2 =
      ((realNodeIndices F).card : ℝ) * E ^ 2 := by
    have hconst : ∀ i ∈ realNodeIndices F, extendedNodeDist E none (F i) ^ 2 = E ^ 2 := by
      intro i hi
      simp only [realNodeIndices, Finset.mem_filter, Option.isSome_iff_exists] at hi
      rcases hi.2 with ⟨p, hp⟩
      rw [hp, extendedNodeDist_none_some]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  rw [hreal, hnone, add_zero]

theorem sum_extendedNodeDist_sq_some {ι : Type*} [Fintype ι] (E : ℝ)
    (F : ι → ExtendedPlanarPoint) (z : PlanarPoint) :
    ∑ i : ι, extendedNodeDist E (some z) (F i) ^ 2 =
      ((nullNodeIndices F).card : ℝ) * E ^ 2 +
        ∑ i ∈ realNodeIndices F, ‖z - realNodeCoord (F i)‖ ^ 2 := by
  classical
  have hdisj : Disjoint (realNodeIndices F) (nullNodeIndices F) := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    simp only [realNodeIndices, nullNodeIndices, Finset.mem_filter, Finset.mem_univ, true_and,
      Option.isSome_iff_exists, Option.isNone_iff_eq_none] at h1 h2
    rcases h1 with ⟨p, hp⟩
    rw [hp] at h2
    cases h2
  have huniv : realNodeIndices F ∪ nullNodeIndices F = Finset.univ := by
    ext i
    simp only [Finset.mem_union, realNodeIndices, nullNodeIndices, Finset.mem_filter,
      Finset.mem_univ, true_and, iff_true]
    cases F i <;> simp
  have hsum :
      ∑ i : ι, extendedNodeDist E (some z) (F i) ^ 2 =
        ∑ i ∈ realNodeIndices F, extendedNodeDist E (some z) (F i) ^ 2 +
          ∑ i ∈ nullNodeIndices F, extendedNodeDist E (some z) (F i) ^ 2 := by
    rw [← huniv, Finset.sum_union hdisj]
  rw [hsum, add_comm]
  congr 1
  · have hconst : ∀ i ∈ nullNodeIndices F, extendedNodeDist E (some z) (F i) ^ 2 = E ^ 2 := by
      intro i hi
      simp only [nullNodeIndices, Finset.mem_filter, Option.isNone_iff_eq_none] at hi
      rw [hi.2, extendedNodeDist_some_none]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp only [realNodeIndices, Finset.mem_filter, Option.isSome_iff_exists] at hi
    rcases hi.2 with ⟨p, hp⟩
    rw [hp, realNodeCoord, Option.getD_some, extendedNodeDist_some_some_eq_norm]

/-- Exact closed-form Fréchet mean on `(ExtendedPlanarPoint, extendedNodeDist E)`: compares the
null point `none` ($\star$, squared cost $|R| E^2$) against the Euclidean centroid of real nodes
`some (realNodeCentroid F)` (squared cost $|N| E^2 + \sum_{i \in R} \| \bar{x}_R - x_i \|^2$),
breaking ties in favor of the real centroid. -/
noncomputable def frechetMeanExtendedNode {ι : Type*} [Fintype ι] (E : ℝ)
    (F : ι → ExtendedPlanarPoint) : ExtendedPlanarPoint :=
  if ((realNodeIndices F).card : ℝ) * E ^ 2 <
      ((nullNodeIndices F).card : ℝ) * E ^ 2 +
        ∑ i ∈ realNodeIndices F, ‖realNodeCentroid F - realNodeCoord (F i)‖ ^ 2
  then none
  else some (realNodeCentroid F)

/-- Global optimality of `frechetMeanExtendedNode E F` over all $y \in \mathbb{R}^2 \cup \{\star\}$
with respect to `extendedNodeDist E`. -/
theorem sum_extendedNodeDist_sq_frechetMeanExtendedNode_le {ι : Type*} [Fintype ι] (E : ℝ)
    (F : ι → ExtendedPlanarPoint) (y : ExtendedPlanarPoint) :
    ∑ i : ι, extendedNodeDist E (frechetMeanExtendedNode E F) (F i) ^ 2 ≤
      ∑ i : ι, extendedNodeDist E y (F i) ^ 2 := by
  have hcent : ∀ z : PlanarPoint,
      ∑ i ∈ realNodeIndices F, ‖realNodeCentroid F - realNodeCoord (F i)‖ ^ 2 ≤
        ∑ i ∈ realNodeIndices F, ‖z - realNodeCoord (F i)‖ ^ 2 := fun z ↦ by
    have h := ProbabilityTheory.clusterWCSS_centroid_le (realNodeIndices F)
      (fun i ↦ realNodeCoord (F i)) z
    simpa [ProbabilityTheory.clusterWCSS_apply, realNodeCentroid, norm_sub_rev] using h
  unfold frechetMeanExtendedNode
  split_ifs with hlt
  · cases y with
    | none =>
      exact le_rfl
    | some z =>
      rw [sum_extendedNodeDist_sq_none, sum_extendedNodeDist_sq_some]
      linarith [hcent z]
  · cases y with
    | none =>
      rw [sum_extendedNodeDist_sq_some, sum_extendedNodeDist_sq_none]
      exact not_lt.mp hlt
    | some z =>
      rw [sum_extendedNodeDist_sq_some, sum_extendedNodeDist_sq_some]
      linarith [hcent z]

/-- When all aligned node features are real (`∃ p, F i = some p`) and their Euclidean WCSS around
the sample centroid does not exceed `m * E^2`, `frechetMeanExtendedNode E F` equals the ordinary
Euclidean centroid `some ((Finset.univ : Finset ι).centroid ℝ _)`. -/
theorem frechetMeanExtendedNode_eq_some_centroid_of_wcss_le {ι : Type*} [Fintype ι]
    (E : ℝ) (F : ι → ExtendedPlanarPoint) (x : ι → PlanarPoint)
    (hreal : ∀ i : ι, F i = some (x i))
    (hwcss : ∑ i : ι, ‖(Finset.univ : Finset ι).centroid ℝ x - x i‖ ^ 2 ≤
      (Fintype.card ι : ℝ) * E ^ 2) :
    frechetMeanExtendedNode E F = some ((Finset.univ : Finset ι).centroid ℝ x) := by
  have hR : realNodeIndices F = Finset.univ := by
    ext i
    simp [realNodeIndices, hreal i]
  have hN : nullNodeIndices F = ∅ := by
    ext i
    simp [nullNodeIndices, hreal i]
  have hcent : realNodeCentroid F = (Finset.univ : Finset ι).centroid ℝ x := by
    unfold realNodeCentroid
    rw [hR]
    refine congrArg (Finset.univ.centroid ℝ) ?_
    ext i
    simp [realNodeCoord, hreal i]
  have hsum :
      ∑ i ∈ realNodeIndices F, ‖realNodeCentroid F - realNodeCoord (F i)‖ ^ 2 =
        ∑ i : ι, ‖(Finset.univ : Finset ι).centroid ℝ x - x i‖ ^ 2 := by
    rw [hR, hcent]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [realNodeCoord, hreal i]
  unfold frechetMeanExtendedNode
  have hcardR : (realNodeIndices F).card = Fintype.card ι := by rw [hR, Finset.card_univ]
  have hcardN : (nullNodeIndices F).card = 0 := by rw [hN, Finset.card_empty]
  have hnot : ¬ ((realNodeIndices F).card : ℝ) * E ^ 2 <
      ((nullNodeIndices F).card : ℝ) * E ^ 2 +
        ∑ i ∈ realNodeIndices F, ‖realNodeCentroid F - realNodeCoord (F i)‖ ^ 2 := by
    rw [hcardR, hcardN, hsum]
    simp [hwcss]
  simp only [hnot, ↓reduceIte]
  exact congrArg some hcent

end ExtendedNodeFrechetMean

/-! ### Direct nonlinear-quotient alternating Fréchet descent and apex-regime separation -/

/-- Exact template update on the nonlinear quotient space
`NodeAttributedGraph V (WeightedShapeWith η SRVFShape) ExtendedPlanarPoint`: combines edgewise
Fréchet minimizers `Aμ` in `WeightedShapeWith η SRVFShape` with exact `extendedNodeDist E`
minimizers `frechetMeanExtendedNode E` at every vertex. -/
noncomputable def nonlinearFrechetTemplate {ι V : Type*} [Fintype ι]
    (η E : ℝ)
    (aligned : ι → NodeAttributedGraph V (WeightedShapeWith η SRVFShape) ExtendedPlanarPoint)
    (Aμ : V × V → WeightedShapeWith η SRVFShape) :
    NodeAttributedGraph V (WeightedShapeWith η SRVFShape) ExtendedPlanarPoint where
  adj := Aμ
  nodeFeat v := frechetMeanExtendedNode E fun i ↦ (aligned i).nodeFeat v

@[simp]
theorem nonlinearFrechetTemplate_adj {ι V : Type*} [Fintype ι]
    (η E : ℝ)
    (aligned : ι → NodeAttributedGraph V (WeightedShapeWith η SRVFShape) ExtendedPlanarPoint)
    (Aμ : V × V → WeightedShapeWith η SRVFShape) :
    (nonlinearFrechetTemplate η E aligned Aμ).adj = Aμ := by rfl

@[simp]
theorem nonlinearFrechetTemplate_nodeFeat {ι V : Type*} [Fintype ι]
    (η E : ℝ)
    (aligned : ι → NodeAttributedGraph V (WeightedShapeWith η SRVFShape) ExtendedPlanarPoint)
    (Aμ : V × V → WeightedShapeWith η SRVFShape) (v : V) :
    (nonlinearFrechetTemplate η E aligned Aμ).nodeFeat v =
      frechetMeanExtendedNode E fun i ↦ (aligned i).nodeFeat v := by rfl

/-- Predicate asserting that `Aμ p` belongs to the empirical Fréchet mean set of the aligned
weighted edge shapes `(aligned i).adj p` in `WeightedShapeWith η SRVFShape` for every edge slot
`p : V × V`. -/
def IsEdgeWeightedShapeFrechetMean {ι V : Type*} [Fintype ι]
    (η : ℝ) [Fact (0 < η)]
    (aligned : ι → NodeAttributedGraph V (WeightedShapeWith η SRVFShape) ExtendedPlanarPoint)
    (Aμ : V × V → WeightedShapeWith η SRVFShape) : Prop :=
  ∀ p : V × V, Aμ p ∈ PaperLib.ProbabilityTheory.empiricalFrechetMeanSet
    (fun i ↦ (aligned i).adj p)

theorem isEdgeWeightedShapeFrechetMean_def {ι V : Type*} [Fintype ι]
    (η : ℝ) [Fact (0 < η)]
    (aligned : ι → NodeAttributedGraph V (WeightedShapeWith η SRVFShape) ExtendedPlanarPoint)
    (Aμ : V × V → WeightedShapeWith η SRVFShape) :
    IsEdgeWeightedShapeFrechetMean η aligned Aμ ↔
      ∀ p : V × V, Aμ p ∈ PaperLib.ProbabilityTheory.empiricalFrechetMeanSet
        (fun i ↦ (aligned i).adj p) := by rfl

theorem algoMeanObjectiveDiv_nonlinearFrechetStep_le
    {ι V : Type*} [Fintype ι] [Nonempty ι] [Fintype V] (η E : ℝ) [Fact (0 < η)]
    {lam : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1)
    (sample : ι → NodeAttributedGraph V (WeightedShapeWith η SRVFShape) ExtendedPlanarPoint)
    (σ : ι → Equiv.Perm V)
    (Aμ : V × V → WeightedShapeWith η SRVFShape)
    (hAμ : IsEdgeWeightedShapeFrechetMean η (fun i ↦ alignNodeAttributedGraph (σ i) (sample i)) Aμ)
    (G : NodeAttributedGraph V (WeightedShapeWith η SRVFShape) ExtendedPlanarPoint) :
    algoMeanObjectiveDiv lam (extendedNodeDist E) sample σ
        (nonlinearFrechetTemplate η E (fun i ↦ alignNodeAttributedGraph (σ i) (sample i)) Aμ) ≤
      algoMeanObjectiveDiv lam (extendedNodeDist E) sample σ G := by
  refine algoMeanObjectiveDiv_frechetMeanStep_le hlam (extendedNodeDist E) sample σ _ G ?_ ?_
  · intro p
    have hmem := hAμ p
    rw [PaperLib.ProbabilityTheory.mem_empiricalFrechetMeanSet_iff_sum_le] at hmem
    exact hmem (G.adj p)
  · intro v
    exact sum_extendedNodeDist_sq_frechetMeanExtendedNode_le E
      (fun i ↦ (alignNodeAttributedGraph (σ i) (sample i)).nodeFeat v) (G.nodeFeat v)

/-- Alternating descent of the sample shape-graph Fréchet objective directly on the nonlinear
quotient space `WeightedShapeGraph` (`NodeAttributedGraph V (WeightedShapeWith η SRVFShape)
ExtendedPlanarPoint`) endowed with `extendedNodeDist E` (without any inner-product assumption on
edges or nodes). -/
theorem shapeGraphFrechetObjective_nonlinearAlgoMeanStep_le
    {ι V : Type*} [Fintype ι] [Nonempty ι] [Fintype V] [DecidableEq V]
    (η E : ℝ) [Fact (0 < η)] {lam : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1)
    (sample : ι → NodeAttributedGraph V (WeightedShapeWith η SRVFShape) ExtendedPlanarPoint)
    (σ : ι → Equiv.Perm V)
    (Gμ : NodeAttributedGraph V (WeightedShapeWith η SRVFShape) ExtendedPlanarPoint)
    (hStar : ∀ i : ι, dGraph lam (extendedNodeDist E) Gμ (sample i) =
      graphMatchCost lam (extendedNodeDist E) Gμ (sample i) (σ i))
    (Aμ : V × V → WeightedShapeWith η SRVFShape)
    (hAμ : IsEdgeWeightedShapeFrechetMean η
      (fun i ↦ alignNodeAttributedGraph (σ i) (sample i)) Aμ) :
    shapeGraphFrechetObjective lam (extendedNodeDist E) sample
        (nonlinearFrechetTemplate η E (fun i ↦ alignNodeAttributedGraph (σ i) (sample i)) Aμ) ≤
      shapeGraphFrechetObjective lam (extendedNodeDist E) sample Gμ := by
  let Gμ' := nonlinearFrechetTemplate η E (fun i ↦ alignNodeAttributedGraph (σ i) (sample i)) Aμ
  calc
    shapeGraphFrechetObjective lam (extendedNodeDist E) sample Gμ'
        ≤ algoMeanObjectiveDiv lam (extendedNodeDist E) sample σ Gμ' :=
      shapeGraphFrechetObjective_le_algoMeanObjectiveDiv lam (extendedNodeDist E) sample σ Gμ'
    _ ≤ algoMeanObjectiveDiv lam (extendedNodeDist E) sample σ Gμ :=
      algoMeanObjectiveDiv_nonlinearFrechetStep_le η E hlam sample σ Aμ hAμ Gμ
    _ = shapeGraphFrechetObjective lam (extendedNodeDist E) sample Gμ := by
      rw [algoMeanObjectiveDiv_def, shapeGraphFrechetObjective_def]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hStar i]

private theorem norm_planarPt_sixteen_zero : ‖planarPt 16 0 - planarPt 0 0‖ = 16 := by
  rw [PiLp.norm_eq_of_L2]
  simp [Fin.sum_univ_two]

/-- Apex-regime separation witness in `WeightedShapeWith 1 SRVFShape`: taking `e₀ = ([0], 1)` and
`e₁ = ([q_C], 1)` for a straight segment `C` of length `16` (so `d_SRV([q_C], [0]) = 4`), NO
weight-`1` element `toWeightedShapeWith 1 (mkWeightedShape q 1)` (including any linear average of
weights `(1 + 1) / 2 = 1`) can minimize $\sum d_1^2$; the zero-weight apex `([0], 0)` achieves
strictly smaller objective `2` against `≥ 4` for every `(q, 1)`. -/
theorem weightedShape_srvfShape_weightAvg_not_frechetMean :
    let C := segmentPlanarCurveEdge (planarPt 0 0) (planarPt 16 0) (by
      intro h
      have h0 : (planarPt 0 0).ofLp 0 = (planarPt 16 0).ofLp 0 := congrArg (fun p ↦ p.ofLp 0) h
      norm_num at h0)
    let e₀ : WeightedShapeWith 1 SRVFShape :=
      toWeightedShapeWith 1 (mkWeightedShape SRVFShape.zero 1)
    let e₁ : WeightedShapeWith 1 SRVFShape :=
      toWeightedShapeWith 1 (mkWeightedShape C.toSRVFShape 1)
    let apex : WeightedShapeWith 1 SRVFShape :=
      toWeightedShapeWith 1 (mkWeightedShape SRVFShape.zero 0)
    ∀ q : SRVFShape,
      dist apex e₀ ^ 2 + dist apex e₁ ^ 2 <
        dist (toWeightedShapeWith 1 (mkWeightedShape q 1)) e₀ ^ 2 +
          dist (toWeightedShapeWith 1 (mkWeightedShape q 1)) e₁ ^ 2 := by
  intro C e₀ e₁ apex q
  have hC_len : C.arcLength = 16 := by
    dsimp only [C]
    rw [segmentPlanarCurveEdge_arcLength, norm_planarPt_sixteen_zero]
  have hC_dist : dist C.toSRVFShape SRVFShape.zero = 4 := by
    rw [C.dist_toSRVFShape_zero, hC_len, show (16 : ℝ) = 4 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hzero0 : dist apex e₀ = 1 := by
    dsimp only [apex, e₀]
    rw [dist_weightedShapeWith_mk]
    simp
  have hzero1 : dist apex e₁ = 1 := by
    dsimp only [apex, e₁]
    rw [dist_weightedShapeWith_mk]
    simp
  have htri : 4 ≤ dist SRVFShape.zero q + dist q C.toSRVFShape := by
    rw [dist_comm C.toSRVFShape SRVFShape.zero] at hC_dist
    linarith [dist_triangle SRVFShape.zero q C.toSRVFShape]
  have hge_two : 2 ≤ dist q SRVFShape.zero ∨ 2 ≤ dist q C.toSRVFShape := by
    rw [dist_comm SRVFShape.zero q] at htri
    by_contra hlt
    push Not at hlt
    linarith
  have hd₀_eq :
      dist (toWeightedShapeWith 1 (mkWeightedShape q 1)) e₀ =
        min (dist q SRVFShape.zero) 2 := by
    dsimp only [e₀]
    rw [dist_weightedShapeWith_mk]
    simp [sub_self, abs_zero]
    norm_num
  have hd₁_eq :
      dist (toWeightedShapeWith 1 (mkWeightedShape q 1)) e₁ =
        min (dist q C.toSRVFShape) 2 := by
    dsimp only [e₁]
    rw [dist_weightedShapeWith_mk]
    simp [sub_self, abs_zero]
    norm_num
  have hge4 :
      (4 : ℝ) ≤ dist (toWeightedShapeWith 1 (mkWeightedShape q 1)) e₀ ^ 2 +
        dist (toWeightedShapeWith 1 (mkWeightedShape q 1)) e₁ ^ 2 := by
    rcases hge_two with h0 | h1
    · have hm : dist (toWeightedShapeWith 1 (mkWeightedShape q 1)) e₀ = 2 := by
        rw [hd₀_eq, min_eq_right h0]
      nlinarith [sq_nonneg (dist (toWeightedShapeWith 1 (mkWeightedShape q 1)) e₁)]
    · have hm : dist (toWeightedShapeWith 1 (mkWeightedShape q 1)) e₁ = 2 := by
        rw [hd₁_eq, min_eq_right h1]
      nlinarith [sq_nonneg (dist (toWeightedShapeWith 1 (mkWeightedShape q 1)) e₀)]
  rw [hzero0, hzero1]
  linarith

/-! ### Aligned $L^2$-SRVF + planar instantiation of Algorithm 1 Step 3 and TPCA -/

/-- The real Hilbert space `WithLp 2 (L2SRVF × ℝ)` modeling aligned edge attributes
`(q, η * w) ∈ L²([0, 1], ℝ²) × ℝ` after dynamic-programming reparameterization alignment. -/
abbrev AlignedWeightedEdge : Type :=
  WithLp 2 (L2SRVF × ℝ)

/-- Embed an aligned `(q, w)` edge pair into `AlignedWeightedEdge` scaled by `η`. -/
noncomputable def toAlignedWeightedEdge (η : ℝ) (q : L2SRVF) (w : NNReal) :
    AlignedWeightedEdge :=
  WithLp.toLp 2 (q, η * (w : ℝ))

theorem toAlignedWeightedEdge_def (η : ℝ) (q : L2SRVF) (w : NNReal) :
    toAlignedWeightedEdge η q w = WithLp.toLp 2 (q, η * (w : ℝ)) := by rfl

/-- Project an `L2SRVF` representative and nonnegative weight `w` to the quotient
`WeightedShapeWith η SRVFShape`. -/
noncomputable def toWeightedSRVFShape (η : ℝ) (q : L2SRVF) (w : NNReal) :
    WeightedShapeWith η SRVFShape :=
  toWeightedShapeWith η (mkWeightedShape (toSRVFShape ⟨q⟩) w)

theorem toWeightedSRVFShape_def (η : ℝ) (q : L2SRVF) (w : NNReal) :
    toWeightedSRVFShape η q w = toWeightedShapeWith η (mkWeightedShape (toSRVFShape ⟨q⟩) w) := by
  rfl

/-- Quotient projection bound: the weighted shape metric $d_\eta(([q_1], w_1), ([q_2], w_2))$ is
bounded above by the aligned Hilbert distance in `AlignedWeightedEdge = WithLp 2 (L2SRVF × ℝ)`
(up to the factor $\sqrt{2}$). -/
theorem weightedShapeDist_le_dist_alignedWeightedEdge {η : ℝ} [Fact (0 < η)]
    (q₁ q₂ : L2SRVF) (w₁ w₂ : NNReal) :
    dist (toWeightedSRVFShape η q₁ w₁) (toWeightedSRVFShape η q₂ w₂) ≤
      Real.sqrt 2 * dist (toAlignedWeightedEdge η q₁ w₁) (toAlignedWeightedEdge η q₂ w₂) := by
  have hη : 0 < η := Fact.out
  have hd_srv : dist (toSRVFShape ⟨q₁⟩) (toSRVFShape ⟨q₂⟩) ≤ dist q₁ q₂ := by
    rw [dist_toSRVFShape, SRVF.dist_eq]
    simpa [srvfActionL2_id] using srvfDistL2_le q₁ q₂ UnitIntervalDiffeo.id
  have hlin :
      dist (toWeightedSRVFShape η q₁ w₁) (toWeightedSRVFShape η q₂ w₂) ≤
        dist q₁ q₂ + η * |(w₁ : ℝ) - (w₂ : ℝ)| := by
    rw [toWeightedSRVFShape, toWeightedSRVFShape, dist_weightedShapeWith_mk]
    exact (min_le_left _ _).trans (add_le_add hd_srv le_rfl)
  have hsq :
      (dist q₁ q₂ + η * |(w₁ : ℝ) - (w₂ : ℝ)|) ^ 2 ≤
        2 * dist (toAlignedWeightedEdge η q₁ w₁) (toAlignedWeightedEdge η q₂ w₂) ^ 2 := by
    have hprod_sq :
        dist (toAlignedWeightedEdge η q₁ w₁) (toAlignedWeightedEdge η q₂ w₂) ^ 2 =
          dist q₁ q₂ ^ 2 + (η * |(w₁ : ℝ) - (w₂ : ℝ)|) ^ 2 := by
      rw [dist_eq_norm, WithLp.prod_norm_sq_eq_of_L2]
      change ‖q₁ - q₂‖ ^ 2 + ‖η * (w₁ : ℝ) - η * (w₂ : ℝ)‖ ^ 2 =
        dist q₁ q₂ ^ 2 + (η * |(w₁ : ℝ) - (w₂ : ℝ)|) ^ 2
      rw [← dist_eq_norm q₁ q₂, Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_pos hη]
    nlinarith [sq_nonneg (dist q₁ q₂ - η * |(w₁ : ℝ) - (w₂ : ℝ)|)]
  have hle_sqrt :
      dist q₁ q₂ + η * |(w₁ : ℝ) - (w₂ : ℝ)| ≤
        Real.sqrt (2 * dist (toAlignedWeightedEdge η q₁ w₁) (toAlignedWeightedEdge η q₂ w₂) ^ 2) :=
    Real.le_sqrt_of_sq_le hsq
  have hsqrt :
      Real.sqrt (2 * dist (toAlignedWeightedEdge η q₁ w₁) (toAlignedWeightedEdge η q₂ w₂) ^ 2) =
        Real.sqrt 2 * dist (toAlignedWeightedEdge η q₁ w₁) (toAlignedWeightedEdge η q₂ w₂) := by
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq dist_nonneg]
  exact hlin.trans (hle_sqrt.trans_eq hsqrt)

/-- Aligned shape graph in `L²([0, 1], ℝ²) × ℝ` edge coordinates and `ℝ²` node coordinates. -/
abbrev AlignedShapeGraph (V : Type) : Type :=
  NodeAttributedGraph V AlignedWeightedEdge PlanarPoint

/-- Algorithm 1 Step 3 mean update instantiated on `AlignedShapeGraph V`: averages aligned
$L^2$-SRVFs, scaled edge weights, and planar node coordinates. -/
noncomputable def alignedSampleMeanGraph {ι : Type*} {V : Type} [Fintype ι]
    (aligned : ι → AlignedShapeGraph V) : AlignedShapeGraph V :=
  sampleMeanAlignedGraph aligned

theorem alignedSampleMeanGraph_def {ι : Type*} {V : Type} [Fintype ι]
    (aligned : ι → AlignedShapeGraph V) :
    alignedSampleMeanGraph aligned = sampleMeanAlignedGraph aligned := by rfl

/-- Full alternating Algorithm 1 descent instantiated directly on `AlignedShapeGraph V`
(with `E_edge = L2SRVF ×₂ ℝ` and `E_node = ℝ²`). -/
theorem alignedShapeGraph_algoMeanStep_le {ι : Type*} {V : Type}
    [Fintype ι] [Fintype V] [DecidableEq V]
    {lam : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1)
    (sample : ι → AlignedShapeGraph V) (σ : ι → Equiv.Perm V) (Gμ : AlignedShapeGraph V)
    (hStar : ∀ i : ι, dGraph lam dist Gμ (sample i) =
      graphMatchCost lam dist Gμ (sample i) (σ i)) :
    shapeGraphFrechetObjective lam dist sample
        (alignedSampleMeanGraph (fun i ↦ alignNodeAttributedGraph (σ i) (sample i))) ≤
      shapeGraphFrechetObjective lam dist sample Gμ :=
  shapeGraphFrechetObjective_algoMeanStep_le hlam sample σ Gμ hStar

/-- Sample Tangent PCA Gram matrix instantiated directly on `AlignedShapeGraph V`. -/
noncomputable def alignedTPCAGramMatrix {ι : Type*} {V : Type} [Fintype ι] [Fintype V]
    (lam : ℝ) (aligned : ι → AlignedShapeGraph V) : Matrix ι ι ℝ :=
  tpcaGramMatrix lam aligned

theorem alignedTPCAGramMatrix_def {ι : Type*} {V : Type} [Fintype ι] [Fintype V]
    (lam : ℝ) (aligned : ι → AlignedShapeGraph V) :
    alignedTPCAGramMatrix lam aligned = tpcaGramMatrix lam aligned := by rfl

theorem alignedTPCAGramMatrix_psd {ι : Type*} {V : Type} [Fintype ι] [Fintype V]
    {lam : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1)
    (aligned : ι → AlignedShapeGraph V) (c : ι → ℝ) :
    0 ≤ dotProduct c ((alignedTPCAGramMatrix lam aligned).mulVec c) :=
  tpcaGramMatrix_psd hlam aligned c

theorem alignedTPCAGramMatrix_trace_eq {ι : Type*} {V : Type} [Fintype ι] [Fintype V]
    {lam : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1)
    (sample : ι → AlignedShapeGraph V) (σ : ι → Equiv.Perm V) :
    let aligned : ι → AlignedShapeGraph V := fun i ↦ alignNodeAttributedGraph (σ i) (sample i)
    Matrix.trace (alignedTPCAGramMatrix lam aligned) =
      algoMeanObjective lam sample σ (alignedSampleMeanGraph aligned) :=
  tpcaGramMatrix_trace_eq_algoMeanObjective hlam sample σ

/-! ### Non-vacuity witnesses for nonlinear node Fréchet means and aligned $L^2$-SRVF TPCA -/

/-- Non-vacuity witness for `frechetMeanExtendedNode`: for `E = 1`, `F 0 = some (0, 0)`,
`F 1 = some (2, 0)`, the exact Fréchet mean selects `some (1, 0)` (WCSS = 2 ≤ 2 · 1²), whereas
for `E = 1 / 2`, the null point `none` ($\star$) strictly beats `some (1, 0)` (1/2 < 2). -/
theorem frechetMeanExtendedNode_twoPoint_witness :
    let F : Fin 2 → ExtendedPlanarPoint := ![some (planarPt 0 0), some (planarPt 2 0)]
    frechetMeanExtendedNode 1 F = some (planarPt 1 0) ∧
      frechetMeanExtendedNode (1 / 2) F = none := by
  intro F
  have hreal : ∀ i : Fin 2, F i = some ((![planarPt 0 0, planarPt 2 0]) i) := by
    intro i; fin_cases i <;> rfl
  have hcent : (Finset.univ : Finset (Fin 2)).centroid ℝ (![planarPt 0 0, planarPt 2 0]) =
      planarPt 1 0 := by
    rw [Finset.centroid_def, Finset.affineCombination_eq_linear_combination _ _ _
      (Finset.sum_centroidWeights_eq_one_of_nonempty ℝ _ Finset.univ_nonempty)]
    ext k
    fin_cases k <;> simp [Fin.sum_univ_two, Finset.centroidWeights_apply]
  have hwcss : ∑ i : Fin 2, ‖(Finset.univ : Finset (Fin 2)).centroid ℝ
      (![planarPt 0 0, planarPt 2 0]) - (![planarPt 0 0, planarPt 2 0]) i‖ ^ 2 = 2 := by
    rw [hcent, Fin.sum_univ_two]
    have h0 : ‖planarPt 1 0 - planarPt 0 0‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2]; simp [Fin.sum_univ_two]
    have h1 : ‖planarPt 1 0 - planarPt 2 0‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2]; simp [Fin.sum_univ_two]; norm_num
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, h0, h1]
    norm_num
  refine ⟨?_, ?_⟩
  · exact (frechetMeanExtendedNode_eq_some_centroid_of_wcss_le 1 F _ hreal
      (by rw [hwcss]; norm_num)).trans (congrArg some hcent)
  · have hR : realNodeIndices F = Finset.univ := by
      ext i; simp [realNodeIndices, hreal i]
    have hN : nullNodeIndices F = ∅ := by
      ext i; simp [nullNodeIndices, hreal i]
    have hrc : realNodeCentroid F = planarPt 1 0 := by
      unfold realNodeCentroid
      rw [hR]
      convert hcent using 2
      ext i; simp [realNodeCoord, hreal i]
    have hsum_rc : ∑ i : Fin 2, ‖realNodeCentroid F - realNodeCoord (F i)‖ ^ 2 = 2 := by
      rw [hrc]
      convert hwcss using 2
      rw [hcent]
      simp [realNodeCoord, hreal _]
    have hlt : ((realNodeIndices F).card : ℝ) * (1 / 2 : ℝ) ^ 2 <
        ((nullNodeIndices F).card : ℝ) * (1 / 2 : ℝ) ^ 2 +
          ∑ i ∈ realNodeIndices F, ‖realNodeCentroid F - realNodeCoord (F i)‖ ^ 2 := by
      rw [hR, Finset.card_univ, Fintype.card_fin, hN, Finset.card_empty, hsum_rc]
      norm_num
    unfold frechetMeanExtendedNode
    simp only [hlt, ↓reduceIte]

end Papers.arxiv_2211_15514
