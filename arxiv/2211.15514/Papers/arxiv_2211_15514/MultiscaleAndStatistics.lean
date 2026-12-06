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

public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Trace
public import PaperLib.Statistics.Clustering.KMeans
public import PaperLib.Statistics.Estimation.FrechetMean.Basic
public import PaperLib.Statistics.Hierarchical.Basic
public import Papers.arxiv_2211_15514.AttributedGraph
public import Papers.arxiv_2211_15514.WeightedShapeSpace
public import Papers.arxiv_2211_15514.InternalMetrics

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Multiscale Representation, Resolution Matching, and Shape Graph Statistics

This module formalizes Section 3.4 ("Multiscale Representation and Matching", `main.tex`
lines 471–515) and Section 4 ("Shape Statistics": Fréchet mean, Algorithm 1 alternating
registration and averaging with Tangent PCA shooting vectors and Gram matrix, and pairwise distance
matrices for mode clustering, `main.tex` lines 520–616) of Aditi Basu Bal, Xiaoyang Guo, Tom
Needham, and Anuj Srivastava, *Statistical Shape Analysis of Shape Graphs with Applications to
Retinal Blood-Vessel Networks* (`arXiv:2211.15514v1`). All results are proved under standard Lean
axioms.

The three internal node metrics of Sections 3.1–3.3 ($d^G_{\mathrm{euc}}$, $d^G_{\mathrm{geo}}$,
and $d^G_{\mathrm{eff}}$) are imported from `Papers.arxiv_2211_15514.InternalMetrics`.
Complete-linkage inter-cluster distance, hierarchical dendrograms, and scale-threshold cuts are
imported directly from `PaperLib.Statistics.Hierarchical.Basic`
(`ProbabilityTheory.completeLinkageDist`, `ProbabilityTheory.LinkageTree`, and
`ProbabilityTheory.cutClusters`).

## Main definitions and results

* **Section 3.4 — Complete-linkage dendrogram cuts, multiscale representation
  $G^h = (V^h, A^h, F^h)$, endpoint-aligning 2D similarity, and resolution matching (`main.tex`
  lines 471–515)**:
  `dendrogramCluster`, `dendrogramCluster_isClusterPartition`, `dendrogramCluster_diam_le`,
  `dendrogramCluster_refinement`, `multiscaleNodeFeat`, `multiscaleNodeFeat_clusterWCSS_le`,
  `multiscaleNodeFeat_partitionWCSS_le`, `multiscaleNodeFeat_singleton`,
  `interclusterNodePairs`, `interclusterFrechetObjective`, `IsInterclusterKarcherMean`,
  `interclusterFrechetObjective_congr_default`,
  `isInterclusterKarcherMean_iff_mem_empiricalFrechetMeanSet`,
  `isInterclusterKarcherMean_singleton`, `planarSimilarity`, `planarSimilarity_start`,
  `planarSimilarity_end`, `norm_planarSimilarity_sub`, `PlanarCurveEdge.alignEndpoints`,
  `PlanarCurveEdge.alignEndpoints_startPoint`, `PlanarCurveEdge.alignEndpoints_endPoint`,
  `PlanarCurveEdge.alignEndpoints_arcLength`, `multiscaleAdj`, `IsKarcherMultiscaleAdj`,
  `multiscaleWeightedShapeGraph`, `dendrogramMultiscaleNodeFeat`,
  `dendrogramMultiscaleNodeFeat_partitionWCSS_le`, `dendrogramMultiscaleAdj`,
  `dendrogramMultiscaleWeightedShapeGraph`, `resolutionMatchedDist`,
  `exists_optimal_resolution_scale`, and `resolutionMatchedDist_le_fullResolution`.
* **Section 4 — Fréchet mean, Algorithm 1, TPCA Gram matrix, and mode
  clustering (`main.tex` lines 520–616)**:
  `shapeGraphFrechetObjective`, `IsShapeGraphFrechetMean`, `nodeAttributedGraphPseudoMetricSpace`,
  `isShapeGraphFrechetMean_iff_mem_empiricalFrechetMeanSet`, `algoMeanObjective`,
  `algoMeanObjective_registrationStep_le`, `sampleMeanAlignedGraph`, `shootingVectorAdj`,
  `shootingVectorNode`, `sum_shootingVectorAdj_eq_zero`, `sum_shootingVectorNode_eq_zero`,
  `algoMeanObjective_eq_weighted_clusterWCSS`, `algoMeanObjective_meanStep_le`,
  `shapeGraphFrechetObjective_algoMeanStep_le`, `tpcaGramMatrix`, `tpcaGramMatrix_transpose`,
  `tpcaGramMatrix_psd`, `tpcaGramMatrix_row_sum`, `tpcaGramMatrix_trace_eq_algoMeanObjective`,
  `pairwiseGraphDistMatrix`, and concrete non-vacuity witnesses
  `alignEndpoints_unitSegment_witness`, `multiscaleNodeFeat_twoBranch_witness`, and
  `dendrogramMultiscale_twoBranch_witness`.
-/

public section

namespace Papers.arxiv_2211_15514

open Set PaperLib
open scoped BigOperators ContDiff

/-! ### Section 3.4: Complete-linkage dendrogram cuts and multiscale representation $G^h$ -/

section DendrogramClusters

open ProbabilityTheory

/-- Cluster indexed by `i` in the scale-`h` horizontal cut `ProbabilityTheory.cutClusters t h`
of a hierarchical linkage tree `t` on vertex set `V`. -/
noncomputable def dendrogramCluster {V : Type*} [DecidableEq V]
    (t : LinkageTree V) (h : ℝ) (i : Fin (cutClusters t h).length) : Finset V :=
  (cutClusters t h).get i

theorem dendrogramCluster_def {V : Type*} [DecidableEq V]
    (t : LinkageTree V) (h : ℝ) (i : Fin (cutClusters t h).length) :
    dendrogramCluster t h i = (cutClusters t h).get i := by rfl

/-- Cutting any dendrogram `t` at threshold `h` produces a valid cluster partition of
`t.leaves`. -/
theorem dendrogramCluster_isClusterPartition {V : Type*} [DecidableEq V]
    {t : LinkageTree V} (ht : t.IsDendrogram) (h : ℝ) :
    IsClusterPartition t.leaves Finset.univ (dendrogramCluster t h) :=
  isClusterPartition_cutClusters ht h

/-- Complete-linkage diameter bound at cut scale `h ≥ 0`: any two vertices in the same cluster of
a complete-linkage tree `t` for a symmetric zero-diagonal internal node metric `d` have distance
at most `h`. -/
theorem dendrogramCluster_diam_le {V : Type*} [DecidableEq V] {d : V → V → ℝ}
    (hdiag : ∀ x, d x x = 0) (hsym : ∀ x y, d x y = d y x)
    {t : LinkageTree V} (ht : t.IsCompleteLinkageTree d) {h : ℝ} (hh : 0 ≤ h)
    (i : Fin (cutClusters t h).length) {u v : V}
    (hu : u ∈ dendrogramCluster t h i) (hv : v ∈ dendrogramCluster t h i) : d u v ≤ h :=
  mem_cutClusters_diam_le hdiag hsym ht hh (List.get_mem _ i) u hu v hv

/-- Multiscale coarsening refinement: whenever `h₁ ≤ h₂`, every cluster at scale `h₁` is contained
in a cluster at scale `h₂`. -/
theorem dendrogramCluster_refinement {V : Type*} [DecidableEq V]
    (t : LinkageTree V) {h₁ h₂ : ℝ} (hle : h₁ ≤ h₂) (i : Fin (cutClusters t h₁).length) :
    ∃ j : Fin (cutClusters t h₂).length, dendrogramCluster t h₁ i ⊆ dendrogramCluster t h₂ j := by
  obtain ⟨C', hC', hsub⟩ :=
    cutClusters_refinement t hle (dendrogramCluster t h₁ i) (List.get_mem _ i)
  obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hC'
  exact ⟨j, hsub⟩

end DendrogramClusters

/-! #### Multiscale node features $F^h$ -/

/-- Multiscale node feature function $F^h : V^h \to \mathbb{R}^2$, mapping each cluster
$c \in V^h$ to the Euclidean centroid of the node positions in $K(c) \subseteq V$. -/
noncomputable def multiscaleNodeFeat {V Vh : Type*}
    (K : Vh → Finset V) (F : V → PlanarPoint) (c : Vh) : PlanarPoint :=
  (K c).centroid ℝ F

theorem multiscaleNodeFeat_def {V Vh : Type*}
    (K : Vh → Finset V) (F : V → PlanarPoint) (c : Vh) :
    multiscaleNodeFeat K F c = (K c).centroid ℝ F := by
  rfl

/-- `multiscaleNodeFeat K F c` minimizes `ProbabilityTheory.clusterWCSS (K c) F`. -/
theorem multiscaleNodeFeat_clusterWCSS_le {V Vh : Type*}
    (K : Vh → Finset V) (F : V → PlanarPoint) (c : Vh) (μ : PlanarPoint) :
    ProbabilityTheory.clusterWCSS (K c) F (multiscaleNodeFeat K F c) ≤
      ProbabilityTheory.clusterWCSS (K c) F μ :=
  ProbabilityTheory.clusterWCSS_centroid_le (K c) F μ

/-- `multiscaleNodeFeat K F` minimizes `ProbabilityTheory.partitionWCSS C K F`. -/
theorem multiscaleNodeFeat_partitionWCSS_le {V Vh : Type*}
    (C : Finset Vh) (K : Vh → Finset V) (F : V → PlanarPoint) (μ : Vh → PlanarPoint) :
    ProbabilityTheory.partitionWCSS C K F (multiscaleNodeFeat K F) ≤
      ProbabilityTheory.partitionWCSS C K F μ :=
  ProbabilityTheory.partitionWCSS_centroid_le C K F μ

/-- At full resolution, singleton clusters recover the original node positions. -/
@[simp]
theorem multiscaleNodeFeat_singleton {V Vh : Type*}
    (e : Vh → V) (F : V → PlanarPoint) (c : Vh) :
    multiscaleNodeFeat (fun c ↦ {e c}) F c = F (e c) :=
  Finset.centroid_singleton ℝ F (e c)

/-! #### Intercluster Karcher mean in shape space $\mathcal{S}$ -/

/-- Active intercluster node pairs $(u, v) \in K(c_1) \times K(c_2)$ joined by an edge of positive
weight. -/
noncomputable def interclusterNodePairs {V Vh S : Type*}
    (A : V × V → WeightedShape S) (K : Vh → Finset V) (c₁ c₂ : Vh) : Finset (V × V) :=
  (K c₁ ×ˢ K c₂).filter (fun p ↦ 0 < (A p).weight)

@[simp]
theorem mem_interclusterNodePairs_iff {V Vh S : Type*}
    (A : V × V → WeightedShape S) (K : Vh → Finset V) (c₁ c₂ : Vh) (p : V × V) :
    p ∈ interclusterNodePairs A K c₁ c₂ ↔
      p.1 ∈ K c₁ ∧ p.2 ∈ K c₂ ∧ 0 < (A p).weight := by
  simp [interclusterNodePairs, and_assoc]

/-- Sum-of-squared-distances Fréchet (Karcher) objective over the active intercluster edges
joining clusters `c₁` and `c₂` in shape space `S`. -/
noncomputable def interclusterFrechetObjective {V Vh S : Type*} [PseudoMetricSpace S]
    (A : V × V → WeightedShape S) (K : Vh → Finset V) (q₀ : S) (c₁ c₂ : Vh) (q : S) : ℝ :=
  ∑ p ∈ interclusterNodePairs A K c₁ c₂, dist q ((A p).shapeOrDefault q₀) ^ 2

theorem interclusterFrechetObjective_def {V Vh S : Type*} [PseudoMetricSpace S]
    (A : V × V → WeightedShape S) (K : Vh → Finset V) (q₀ : S) (c₁ c₂ : Vh) (q : S) :
    interclusterFrechetObjective A K q₀ c₁ c₂ q =
      ∑ p ∈ interclusterNodePairs A K c₁ c₂, dist q ((A p).shapeOrDefault q₀) ^ 2 := by
  rfl

/-- Predicate asserting that `qStar : S` is a Karcher (Fréchet) mean of the active intercluster
edge shapes between clusters `c₁` and `c₂`. -/
def IsInterclusterKarcherMean {V Vh S : Type*} [PseudoMetricSpace S]
    (A : V × V → WeightedShape S) (K : Vh → Finset V) (q₀ : S) (c₁ c₂ : Vh) (qStar : S) : Prop :=
  ∀ q : S,
    interclusterFrechetObjective A K q₀ c₁ c₂ qStar ≤
      interclusterFrechetObjective A K q₀ c₁ c₂ q

private theorem shapeOrDefault_congr_of_pos {S : Type*} (q₀ q₁ : S) {x : WeightedShape S}
    (hx : 0 < x.weight) :
    x.shapeOrDefault q₀ = x.shapeOrDefault q₁ := by
  conv_rhs => rw [← WeightedShape.mkWeightedShape_shapeOrDefault q₀ x]
  exact (WeightedShape.shapeOrDefault_mk_of_pos q₁ (x.shapeOrDefault q₀) hx).symm

/-- `interclusterFrechetObjective` is independent of the dummy fallback shape `q₀`, because every
pair in `interclusterNodePairs A K c₁ c₂` carries strictly positive edge weight. -/
theorem interclusterFrechetObjective_congr_default {V Vh S : Type*} [PseudoMetricSpace S]
    (A : V × V → WeightedShape S) (K : Vh → Finset V) (q₀ q₁ : S) (c₁ c₂ : Vh) (q : S) :
    interclusterFrechetObjective A K q₀ c₁ c₂ q =
      interclusterFrechetObjective A K q₁ c₁ c₂ q := by
  rw [interclusterFrechetObjective_def, interclusterFrechetObjective_def]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hw : 0 < (A p).weight := ((mem_interclusterNodePairs_iff A K c₁ c₂ p).mp hp).2.2
  rw [shapeOrDefault_congr_of_pos q₀ q₁ hw]

/-- When at least one active intercluster edge joins `c₁` and `c₂`, `IsInterclusterKarcherMean`
coincides with membership in `ProbabilityTheory.empiricalFrechetMeanSet` over the active
intercluster edge subtype. -/
theorem isInterclusterKarcherMean_iff_mem_empiricalFrechetMeanSet {V Vh S : Type*}
    [PseudoMetricSpace S] (A : V × V → WeightedShape S) (K : Vh → Finset V) (q₀ : S)
    (c₁ c₂ : Vh) (hne : (interclusterNodePairs A K c₁ c₂).Nonempty) (qStar : S) :
    IsInterclusterKarcherMean A K q₀ c₁ c₂ qStar ↔
      qStar ∈ ProbabilityTheory.empiricalFrechetMeanSet
        (fun p : Subtype (· ∈ interclusterNodePairs A K c₁ c₂) ↦
          (A p.1).shapeOrDefault q₀) := by
  have : Nonempty (Subtype (· ∈ interclusterNodePairs A K c₁ c₂)) :=
    let ⟨p, hp⟩ := hne
    ⟨⟨p, hp⟩⟩
  rw [ProbabilityTheory.mem_empiricalFrechetMeanSet_iff_sum_le]
  have hsum : ∀ q : S,
      (∑ p : Subtype (· ∈ interclusterNodePairs A K c₁ c₂),
        dist q ((A p.1).shapeOrDefault q₀) ^ 2) =
      interclusterFrechetObjective A K q₀ c₁ c₂ q := fun q ↦ by
    rw [interclusterFrechetObjective_def]
    exact Finset.sum_coe_sort (interclusterNodePairs A K c₁ c₂)
      (fun p ↦ dist q ((A p).shapeOrDefault q₀) ^ 2)
  simp_rw [hsum]
  rfl

/-- For singleton clusters `K c₁ = {u}` and `K c₂ = {v}` joined by a positive-weight edge
`A (u, v)`, the edge's own shape is an intercluster Karcher mean. -/
theorem isInterclusterKarcherMean_singleton {V Vh S : Type*} [PseudoMetricSpace S]
    (A : V × V → WeightedShape S) (K : Vh → Finset V) (q₀ : S) {c₁ c₂ : Vh} {u v : V}
    (h₁ : K c₁ = {u}) (h₂ : K c₂ = {v}) (hw : 0 < (A (u, v)).weight) :
    IsInterclusterKarcherMean A K q₀ c₁ c₂ ((A (u, v)).shapeOrDefault q₀) := by
  have hpairs : interclusterNodePairs A K c₁ c₂ = {(u, v)} := by
    ext ⟨a, b⟩
    simp only [mem_interclusterNodePairs_iff, h₁, h₂, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl, -⟩
      exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨rfl, rfl, hw⟩
  intro q
  simp [interclusterFrechetObjective_def, hpairs]

/-! #### Orientation-preserving 2D similarity aligning curve endpoints -/

section PlanarSimilarity

private def planarSimLM (a b : ℝ) : PlanarPoint →ₗ[ℝ] PlanarPoint where
  toFun w := planarPt (a * w.ofLp 0 - b * w.ofLp 1) (b * w.ofLp 0 + a * w.ofLp 1)
  map_add' x y := by
    ext i
    fin_cases i <;> simp [planarPt_apply_zero, planarPt_apply_one] <;> ring
  map_smul' c x := by
    ext i
    fin_cases i <;> simp [planarPt_apply_zero, planarPt_apply_one] <;> ring

private noncomputable def planarSimCLM (a b : ℝ) : PlanarPoint →L[ℝ] PlanarPoint :=
  (planarSimLM a b).toContinuousLinearMap

private theorem planarSimCLM_apply (a b : ℝ) (w : PlanarPoint) :
    planarSimCLM a b w =
      planarPt (a * w.ofLp 0 - b * w.ofLp 1) (b * w.ofLp 0 + a * w.ofLp 1) := by
  rfl

private theorem norm_sq_planarPoint (w : PlanarPoint) :
    ‖w‖ ^ 2 = w.ofLp 0 ^ 2 + w.ofLp 1 ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private theorem norm_planarSimCLM_sq (a b : ℝ) (w : PlanarPoint) :
    ‖planarSimCLM a b w‖ ^ 2 = (a ^ 2 + b ^ 2) * ‖w‖ ^ 2 := by
  rw [norm_sq_planarPoint, norm_sq_planarPoint, planarSimCLM_apply,
    planarPt_apply_zero, planarPt_apply_one]
  ring

/-- Orientation-preserving 2D similarity transform mapping `s₀ ↦ t₀` and `s₁ ↦ t₁` by rotating and
uniformly rescaling the displacement `x - s₀` around `s₀`. -/
noncomputable def planarSimilarity (s₀ s₁ t₀ t₁ x : PlanarPoint) : PlanarPoint :=
  let u := s₁ - s₀
  let v := t₁ - t₀
  let r := ‖u‖ ^ 2
  let a := (u.ofLp 0 * v.ofLp 0 + u.ofLp 1 * v.ofLp 1) / r
  let b := (u.ofLp 0 * v.ofLp 1 - u.ofLp 1 * v.ofLp 0) / r
  t₀ + planarPt
    (a * (x - s₀).ofLp 0 - b * (x - s₀).ofLp 1)
    (b * (x - s₀).ofLp 0 + a * (x - s₀).ofLp 1)

theorem planarSimilarity_def (s₀ s₁ t₀ t₁ x : PlanarPoint) :
    planarSimilarity s₀ s₁ t₀ t₁ x =
      let u := s₁ - s₀
      let v := t₁ - t₀
      let r := ‖u‖ ^ 2
      let a := (u.ofLp 0 * v.ofLp 0 + u.ofLp 1 * v.ofLp 1) / r
      let b := (u.ofLp 0 * v.ofLp 1 - u.ofLp 1 * v.ofLp 0) / r
      t₀ + planarPt
        (a * (x - s₀).ofLp 0 - b * (x - s₀).ofLp 1)
        (b * (x - s₀).ofLp 0 + a * (x - s₀).ofLp 1) := by
  rfl

private theorem planarSimilarity_eq_add_clm (s₀ s₁ t₀ t₁ x : PlanarPoint) :
    let u := s₁ - s₀
    let v := t₁ - t₀
    let r := ‖u‖ ^ 2
    let a := (u.ofLp 0 * v.ofLp 0 + u.ofLp 1 * v.ofLp 1) / r
    let b := (u.ofLp 0 * v.ofLp 1 - u.ofLp 1 * v.ofLp 0) / r
    planarSimilarity s₀ s₁ t₀ t₁ x = t₀ + planarSimCLM a b (x - s₀) := by
  rfl

private theorem planarSim_coeff_sq_sum {s₀ s₁ t₀ t₁ : PlanarPoint} (hs : s₀ ≠ s₁) :
    let u := s₁ - s₀
    let v := t₁ - t₀
    let r := ‖u‖ ^ 2
    let a := (u.ofLp 0 * v.ofLp 0 + u.ofLp 1 * v.ofLp 1) / r
    let b := (u.ofLp 0 * v.ofLp 1 - u.ofLp 1 * v.ofLp 0) / r
    a ^ 2 + b ^ 2 = (‖v‖ / ‖u‖) ^ 2 := by
  intro u v r a b
  have hu_ne : u ≠ 0 := sub_ne_zero.mpr hs.symm
  have hnorm_ne : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu_ne
  dsimp only [a, b, r]
  rw [div_pow]
  field_simp [hnorm_ne]
  rw [norm_sq_planarPoint u, norm_sq_planarPoint v]
  ring

private theorem norm_planarSimCLM_of_endpoints {s₀ s₁ t₀ t₁ : PlanarPoint} (hs : s₀ ≠ s₁)
    (w : PlanarPoint) :
    let u := s₁ - s₀
    let v := t₁ - t₀
    let r := ‖u‖ ^ 2
    let a := (u.ofLp 0 * v.ofLp 0 + u.ofLp 1 * v.ofLp 1) / r
    let b := (u.ofLp 0 * v.ofLp 1 - u.ofLp 1 * v.ofLp 0) / r
    ‖planarSimCLM a b w‖ = (‖t₁ - t₀‖ / ‖s₁ - s₀‖) * ‖w‖ := by
  intro u v r a b
  have hsq : ‖planarSimCLM a b w‖ ^ 2 = ((‖v‖ / ‖u‖) * ‖w‖) ^ 2 := by
    rw [norm_planarSimCLM_sq, planarSim_coeff_sq_sum hs, mul_pow]
  have hnonneg : 0 ≤ (‖v‖ / ‖u‖) * ‖w‖ :=
    mul_nonneg (div_nonneg (norm_nonneg v) (norm_nonneg u)) (norm_nonneg w)
  have h := congrArg Real.sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hnonneg] at h

/-- `planarSimilarity s₀ s₁ t₀ t₁` maps the starting endpoint `s₀` to `t₀`. -/
@[simp]
theorem planarSimilarity_start (s₀ s₁ t₀ t₁ : PlanarPoint) :
    planarSimilarity s₀ s₁ t₀ t₁ s₀ = t₀ := by
  rw [planarSimilarity_eq_add_clm, sub_self, map_zero, add_zero]

/-- For distinct source endpoints `s₀ ≠ s₁`, `planarSimilarity s₀ s₁ t₀ t₁` maps `s₁` to `t₁`. -/
theorem planarSimilarity_end {s₀ s₁ : PlanarPoint} (hs : s₀ ≠ s₁) (t₀ t₁ : PlanarPoint) :
    planarSimilarity s₀ s₁ t₀ t₁ s₁ = t₁ := by
  set u := s₁ - s₀
  set v := t₁ - t₀
  set r := ‖u‖ ^ 2
  have hr : r ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hs.symm))
  have hu2 : u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2 = r := (norm_sq_planarPoint u).symm
  rw [planarSimilarity_def]
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, WithLp.ofLp_add, Pi.add_apply, planarPt_apply_zero]
    have h0 :
        (u.ofLp 0 * v.ofLp 0 + u.ofLp 1 * v.ofLp 1) / r * u.ofLp 0 -
          (u.ofLp 0 * v.ofLp 1 - u.ofLp 1 * v.ofLp 0) / r * u.ofLp 1 = v.ofLp 0 := by
      field_simp [hr]
      linear_combination v.ofLp 0 * hu2
    rw [h0]
    simp [v]
  · simp only [Fin.mk_one, WithLp.ofLp_add, Pi.add_apply, planarPt_apply_one]
    have h1 :
        (u.ofLp 0 * v.ofLp 1 - u.ofLp 1 * v.ofLp 0) / r * u.ofLp 0 +
          (u.ofLp 0 * v.ofLp 0 + u.ofLp 1 * v.ofLp 1) / r * u.ofLp 1 = v.ofLp 1 := by
      field_simp [hr]
      linear_combination v.ofLp 1 * hu2
    rw [h1]
    simp [v]

/-- `planarSimilarity s₀ s₁ t₀ t₁` uniformly scales Euclidean distances by
`‖t₁ - t₀‖ / ‖s₁ - s₀‖`. -/
theorem norm_planarSimilarity_sub {s₀ s₁ : PlanarPoint} (hs : s₀ ≠ s₁)
    (t₀ t₁ x y : PlanarPoint) :
    ‖planarSimilarity s₀ s₁ t₀ t₁ x - planarSimilarity s₀ s₁ t₀ t₁ y‖ =
      (‖t₁ - t₀‖ / ‖s₁ - s₀‖) * ‖x - y‖ := by
  set u := s₁ - s₀
  set v := t₁ - t₀
  set r := ‖u‖ ^ 2
  set a := (u.ofLp 0 * v.ofLp 0 + u.ofLp 1 * v.ofLp 1) / r
  set b := (u.ofLp 0 * v.ofLp 1 - u.ofLp 1 * v.ofLp 0) / r
  have hsub :
      planarSimilarity s₀ s₁ t₀ t₁ x - planarSimilarity s₀ s₁ t₀ t₁ y =
        planarSimCLM a b (x - y) := by
    rw [planarSimilarity_eq_add_clm, planarSimilarity_eq_add_clm, add_sub_add_left_eq_sub,
      ← map_sub, sub_sub_sub_cancel_right]
  rw [hsub]
  exact norm_planarSimCLM_of_endpoints hs (x - y)

private theorem hasDerivAt_planarSimilarity_comp (C : PlanarCurveEdge) (t₀ t₁ : PlanarPoint)
    {t : ℝ} (ht_mem : t ∈ Icc (0 : ℝ) 1) :
    let u := C.endPoint - C.startPoint
    let v := t₁ - t₀
    let r := ‖u‖ ^ 2
    let a := (u.ofLp 0 * v.ofLp 0 + u.ofLp 1 * v.ofLp 1) / r
    let b := (u.ofLp 0 * v.ofLp 1 - u.ofLp 1 * v.ofLp 0) / r
    HasDerivAt (fun τ ↦ planarSimilarity C.startPoint C.endPoint t₀ t₁ (C.curve τ))
      (planarSimCLM a b (deriv C.curve t)) t := by
  intro u v r a b
  have hcurve : HasDerivAt C.curve (deriv C.curve t) t :=
    (C.differentiableAt ht_mem).hasDerivAt
  have hsub : HasDerivAt (fun τ ↦ C.curve τ - C.startPoint) (deriv C.curve t) t :=
    hcurve.sub_const C.startPoint
  have hlin : HasDerivAt (fun τ ↦ planarSimCLM a b (C.curve τ - C.startPoint))
      (planarSimCLM a b (deriv C.curve t)) t :=
    (planarSimCLM a b).hasFDerivAt.comp_hasDerivAt t hsub
  have hadd : HasDerivAt (fun τ ↦ t₀ + planarSimCLM a b (C.curve τ - C.startPoint))
      (planarSimCLM a b (deriv C.curve t)) t :=
    hlin.const_add t₀
  exact hadd

/-- Rotate and uniformly rescale a plane curve edge `C` with distinct endpoints
`C.startPoint ≠ C.endPoint` so that its endpoints match prescribed distinct target points
`t₀ ≠ t₁`. -/
noncomputable def PlanarCurveEdge.alignEndpoints (C : PlanarCurveEdge) (t₀ t₁ : PlanarPoint)
    (hC : C.startPoint ≠ C.endPoint) (ht : t₀ ≠ t₁) : PlanarCurveEdge where
  curve t := planarSimilarity C.startPoint C.endPoint t₀ t₁ (C.curve t)
  contDiffAt t ht_mem := by
    let u := C.endPoint - C.startPoint
    let v := t₁ - t₀
    let r := ‖u‖ ^ 2
    let a := (u.ofLp 0 * v.ofLp 0 + u.ofLp 1 * v.ofLp 1) / r
    let b := (u.ofLp 0 * v.ofLp 1 - u.ofLp 1 * v.ofLp 0) / r
    have hfun : (fun τ ↦ planarSimilarity C.startPoint C.endPoint t₀ t₁ (C.curve τ)) =
        fun τ ↦ t₀ + planarSimCLM a b (C.curve τ - C.startPoint) := rfl
    rw [hfun]
    exact contDiffAt_const.add
      ((planarSimCLM a b).contDiff.contDiffAt.comp t
        ((C.contDiffAt t ht_mem).sub contDiffAt_const))
  deriv_ne_zero t ht_mem := by
    rw [(hasDerivAt_planarSimilarity_comp C t₀ t₁ ht_mem).deriv]
    intro h0
    have hnorm := norm_planarSimCLM_of_endpoints (t₀ := t₀) (t₁ := t₁) hC (deriv C.curve t)
    dsimp only at hnorm
    rw [h0, norm_zero] at hnorm
    have hscale : 0 < ‖t₁ - t₀‖ / ‖C.endPoint - C.startPoint‖ :=
      div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr ht.symm))
        (norm_pos_iff.mpr (sub_ne_zero.mpr hC.symm))
    have hderiv : 0 < ‖deriv C.curve t‖ := norm_pos_iff.mpr (C.deriv_ne_zero t ht_mem)
    linarith [mul_pos hscale hderiv]
  injOn_except_endpoints s t hs ht_mem hst := by
    have hnorm := norm_planarSimilarity_sub hC t₀ t₁ (C.curve s) (C.curve t)
    rw [hst, sub_self, norm_zero] at hnorm
    have hscale : ‖t₁ - t₀‖ / ‖C.endPoint - C.startPoint‖ ≠ 0 :=
      (div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr ht.symm))
        (norm_pos_iff.mpr (sub_ne_zero.mpr hC.symm))).ne'
    have h0 : ‖C.curve s - C.curve t‖ = 0 :=
      (mul_eq_zero.mp hnorm.symm).resolve_left hscale
    exact C.injOn_except_endpoints hs ht_mem (sub_eq_zero.mp (norm_eq_zero.mp h0))

@[simp]
theorem PlanarCurveEdge.alignEndpoints_curve (C : PlanarCurveEdge) (t₀ t₁ : PlanarPoint)
    (hC : C.startPoint ≠ C.endPoint) (ht : t₀ ≠ t₁) (t : ℝ) :
    (C.alignEndpoints t₀ t₁ hC ht).curve t =
      planarSimilarity C.startPoint C.endPoint t₀ t₁ (C.curve t) := by rfl

/-- `C.alignEndpoints t₀ t₁ hC ht` starts at `t₀`. -/
theorem PlanarCurveEdge.alignEndpoints_startPoint (C : PlanarCurveEdge) (t₀ t₁ : PlanarPoint)
    (hC : C.startPoint ≠ C.endPoint) (ht : t₀ ≠ t₁) :
    (C.alignEndpoints t₀ t₁ hC ht).startPoint = t₀ := by
  rw [PlanarCurveEdge.startPoint_def, PlanarCurveEdge.alignEndpoints_curve,
    ← PlanarCurveEdge.startPoint_def, planarSimilarity_start]

/-- `C.alignEndpoints t₀ t₁ hC ht` ends at `t₁`. -/
theorem PlanarCurveEdge.alignEndpoints_endPoint (C : PlanarCurveEdge) (t₀ t₁ : PlanarPoint)
    (hC : C.startPoint ≠ C.endPoint) (ht : t₀ ≠ t₁) :
    (C.alignEndpoints t₀ t₁ hC ht).endPoint = t₁ := by
  rw [PlanarCurveEdge.endPoint_def, PlanarCurveEdge.alignEndpoints_curve,
    ← PlanarCurveEdge.endPoint_def, planarSimilarity_end hC]

/-- Endpoint alignment uniformly scales the arc length of `C` by
`‖t₁ - t₀‖ / ‖C.endPoint - C.startPoint‖`. -/
theorem PlanarCurveEdge.alignEndpoints_arcLength (C : PlanarCurveEdge) (t₀ t₁ : PlanarPoint)
    (hC : C.startPoint ≠ C.endPoint) (ht : t₀ ≠ t₁) :
    (C.alignEndpoints t₀ t₁ hC ht).arcLength =
      (‖t₁ - t₀‖ / ‖C.endPoint - C.startPoint‖) * C.arcLength := by
  rw [PlanarCurveEdge.arcLength_def, PlanarCurveEdge.arcLength_def,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t ht_mem ↦ ?_
  rw [uIcc_of_le zero_le_one] at ht_mem
  have hfun : (C.alignEndpoints t₀ t₁ hC ht).curve =
      fun τ ↦ planarSimilarity C.startPoint C.endPoint t₀ t₁ (C.curve τ) := rfl
  rw [hfun, (hasDerivAt_planarSimilarity_comp C t₀ t₁ ht_mem).deriv]
  exact norm_planarSimCLM_of_endpoints (t₀ := t₀) (t₁ := t₁) hC (deriv C.curve t)

end PlanarSimilarity

/-! #### Multiscale adjacency $A^h$ and resolution matching -/

/-- Multiscale adjacency function $A^h : V^h \times V^h \to \mathcal{W}$: assigns $(\mathbf{0}, 0)$
when no intercluster edge exists, and `mkWeightedShape (meanShape c₁ c₂) (meanWeight c₁ c₂)`
otherwise. -/
noncomputable def multiscaleAdj {V Vh S : Type*} [DecidableEq V]
    (A : V × V → WeightedShape S) (K : Vh → Finset V) (q₀ : S)
    (meanShape : Vh → Vh → S) (meanWeight : Vh → Vh → NNReal)
    (p : Vh × Vh) : WeightedShape S :=
  if interclusterNodePairs A K p.1 p.2 = ∅ then mkWeightedShape q₀ 0
  else mkWeightedShape (meanShape p.1 p.2) (meanWeight p.1 p.2)

theorem multiscaleAdj_def {V Vh S : Type*} [DecidableEq V]
    (A : V × V → WeightedShape S) (K : Vh → Finset V) (q₀ : S)
    (meanShape : Vh → Vh → S) (meanWeight : Vh → Vh → NNReal)
    (p : Vh × Vh) :
    multiscaleAdj A K q₀ meanShape meanWeight p =
      if interclusterNodePairs A K p.1 p.2 = ∅ then mkWeightedShape q₀ 0
      else mkWeightedShape (meanShape p.1 p.2) (meanWeight p.1 p.2) := by
  rfl

/-- `multiscaleAdj` is independent of the dummy shape `q₀` representing $(\mathbf{0}, 0)$. -/
theorem multiscaleAdj_congr_dummy {V Vh S : Type*} [DecidableEq V]
    (A : V × V → WeightedShape S) (K : Vh → Finset V) (q₀ q₁ : S)
    (meanShape : Vh → Vh → S) (meanWeight : Vh → Vh → NNReal) (p : Vh × Vh) :
    multiscaleAdj A K q₀ meanShape meanWeight p =
      multiscaleAdj A K q₁ meanShape meanWeight p := by
  rw [multiscaleAdj_def, multiscaleAdj_def]
  split_ifs
  · exact mkWeightedShape_zero_eq q₀ q₁
  · rfl

/-- When no active edge connects `c₁` to `c₂`, `multiscaleAdj` assigns the zero-weight class. -/
theorem multiscaleAdj_of_interclusterNodePairs_empty {V Vh S : Type*} [DecidableEq V]
    (A : V × V → WeightedShape S) (K : Vh → Finset V) (q₀ : S)
    (meanShape : Vh → Vh → S) (meanWeight : Vh → Vh → NNReal) {c₁ c₂ : Vh}
    (hemp : interclusterNodePairs A K c₁ c₂ = ∅) :
    multiscaleAdj A K q₀ meanShape meanWeight (c₁, c₂) = mkWeightedShape q₀ 0 := by
  simp [multiscaleAdj_def, hemp]

@[simp]
theorem multiscaleAdj_weight_of_interclusterNodePairs_empty {V Vh S : Type*} [DecidableEq V]
    (A : V × V → WeightedShape S) (K : Vh → Finset V) (q₀ : S)
    (meanShape : Vh → Vh → S) (meanWeight : Vh → Vh → NNReal) {c₁ c₂ : Vh}
    (hemp : interclusterNodePairs A K c₁ c₂ = ∅) :
    (multiscaleAdj A K q₀ meanShape meanWeight (c₁, c₂)).weight = 0 := by
  rw [multiscaleAdj_of_interclusterNodePairs_empty A K q₀ meanShape meanWeight hemp,
    WeightedShape.weight_mk]

/-- When an active edge connects `c₁` to `c₂`, `multiscaleAdj` assigns the Karcher mean shape. -/
theorem multiscaleAdj_of_interclusterNodePairs_nonempty {V Vh S : Type*} [DecidableEq V]
    (A : V × V → WeightedShape S) (K : Vh → Finset V) (q₀ : S)
    (meanShape : Vh → Vh → S) (meanWeight : Vh → Vh → NNReal) {c₁ c₂ : Vh}
    (hne : (interclusterNodePairs A K c₁ c₂).Nonempty) :
    multiscaleAdj A K q₀ meanShape meanWeight (c₁, c₂) =
      mkWeightedShape (meanShape c₁ c₂) (meanWeight c₁ c₂) := by
  simp [multiscaleAdj_def, hne.ne_empty]

/-- Predicate asserting that `meanShape c₁ c₂` is an intercluster Karcher mean in `S` for every
cluster pair `(c₁, c₂)` with at least one active intercluster edge. -/
def IsKarcherMultiscaleAdj {V Vh S : Type*} [PseudoMetricSpace S]
    (A : V × V → WeightedShape S) (K : Vh → Finset V) (q₀ : S)
    (meanShape : Vh → Vh → S) : Prop :=
  ∀ c₁ c₂ : Vh, (interclusterNodePairs A K c₁ c₂).Nonempty →
    IsInterclusterKarcherMean A K q₀ c₁ c₂ (meanShape c₁ c₂)

/-- `IsKarcherMultiscaleAdj` is independent of the dummy fallback shape `q₀`. -/
theorem isKarcherMultiscaleAdj_congr_default {V Vh S : Type*} [PseudoMetricSpace S]
    (A : V × V → WeightedShape S) (K : Vh → Finset V) (q₀ q₁ : S)
    (meanShape : Vh → Vh → S) :
    IsKarcherMultiscaleAdj A K q₀ meanShape ↔ IsKarcherMultiscaleAdj A K q₁ meanShape := by
  refine forall_congr' fun c₁ ↦ forall_congr' fun c₂ ↦ imp_congr_right fun _ ↦
    forall_congr' fun q ↦ ?_
  rw [interclusterFrechetObjective_congr_default A K q₀ q₁,
    interclusterFrechetObjective_congr_default A K q₀ q₁]

/-- Multiscale weighted shape graph $G^h = (A^h, F^h)$ over $V^h$. -/
noncomputable def multiscaleWeightedShapeGraph {V Vh S : Type*} [DecidableEq V]
    (G : WeightedShapeGraph V S) (K : Vh → Finset V) (q₀ : S)
    (meanShape : Vh → Vh → S) (meanWeight : Vh → Vh → NNReal) :
    WeightedShapeGraph Vh S where
  adj := multiscaleAdj G.adj K q₀ meanShape meanWeight
  nodeFeat := multiscaleNodeFeat K G.nodeFeat

section DendrogramMultiscale

open ProbabilityTheory

/-- Multiscale node feature function $F^h$ obtained directly from the scale-`h` dendrogram cut
`dendrogramCluster t h`. -/
noncomputable def dendrogramMultiscaleNodeFeat {V : Type*} [DecidableEq V]
    (t : LinkageTree V) (h : ℝ) (F : V → PlanarPoint)
    (i : Fin (cutClusters t h).length) : PlanarPoint :=
  multiscaleNodeFeat (dendrogramCluster t h) F i

theorem dendrogramMultiscaleNodeFeat_def {V : Type*} [DecidableEq V]
    (t : LinkageTree V) (h : ℝ) (F : V → PlanarPoint)
    (i : Fin (cutClusters t h).length) :
    dendrogramMultiscaleNodeFeat t h F i = multiscaleNodeFeat (dendrogramCluster t h) F i := by
  rfl

/-- `dendrogramMultiscaleNodeFeat t h F` minimizes the partition within-cluster sum of squares
over the scale-`h` dendrogram cut `dendrogramCluster t h`. -/
theorem dendrogramMultiscaleNodeFeat_partitionWCSS_le {V : Type*} [DecidableEq V]
    (t : LinkageTree V) (h : ℝ) (F : V → PlanarPoint)
    (μ : Fin (cutClusters t h).length → PlanarPoint) :
    partitionWCSS Finset.univ (dendrogramCluster t h) F (dendrogramMultiscaleNodeFeat t h F) ≤
      partitionWCSS Finset.univ (dendrogramCluster t h) F μ :=
  multiscaleNodeFeat_partitionWCSS_le Finset.univ (dendrogramCluster t h) F μ

/-- Multiscale adjacency function $A^h$ obtained directly from the scale-`h` dendrogram cut
`dendrogramCluster t h`. -/
noncomputable def dendrogramMultiscaleAdj {V S : Type*} [DecidableEq V]
    (A : V × V → WeightedShape S) (t : LinkageTree V) (h : ℝ) (q₀ : S)
    (meanShape : Fin (cutClusters t h).length → Fin (cutClusters t h).length → S)
    (meanWeight : Fin (cutClusters t h).length → Fin (cutClusters t h).length → NNReal)
    (p : Fin (cutClusters t h).length × Fin (cutClusters t h).length) : WeightedShape S :=
  multiscaleAdj A (dendrogramCluster t h) q₀ meanShape meanWeight p

theorem dendrogramMultiscaleAdj_def {V S : Type*} [DecidableEq V]
    (A : V × V → WeightedShape S) (t : LinkageTree V) (h : ℝ) (q₀ : S)
    (meanShape : Fin (cutClusters t h).length → Fin (cutClusters t h).length → S)
    (meanWeight : Fin (cutClusters t h).length → Fin (cutClusters t h).length → NNReal)
    (p : Fin (cutClusters t h).length × Fin (cutClusters t h).length) :
    dendrogramMultiscaleAdj A t h q₀ meanShape meanWeight p =
      multiscaleAdj A (dendrogramCluster t h) q₀ meanShape meanWeight p := by
  rfl

/-- Multiscale weighted shape graph $G^h = (A^h, F^h)$ indexed by the clusters of the scale-`h`
dendrogram cut `ProbabilityTheory.cutClusters t h`. -/
noncomputable def dendrogramMultiscaleWeightedShapeGraph {V S : Type*} [DecidableEq V]
    (G : WeightedShapeGraph V S) (t : LinkageTree V) (h : ℝ) (q₀ : S)
    (meanShape : Fin (cutClusters t h).length → Fin (cutClusters t h).length → S)
    (meanWeight : Fin (cutClusters t h).length → Fin (cutClusters t h).length → NNReal) :
    WeightedShapeGraph (Fin (cutClusters t h).length) S :=
  multiscaleWeightedShapeGraph G (dendrogramCluster t h) q₀ meanShape meanWeight

@[simp]
theorem dendrogramMultiscaleWeightedShapeGraph_adj {V S : Type*} [DecidableEq V]
    (G : WeightedShapeGraph V S) (t : LinkageTree V) (h : ℝ) (q₀ : S)
    (meanShape : Fin (cutClusters t h).length → Fin (cutClusters t h).length → S)
    (meanWeight : Fin (cutClusters t h).length → Fin (cutClusters t h).length → NNReal)
    (p : Fin (cutClusters t h).length × Fin (cutClusters t h).length) :
    (dendrogramMultiscaleWeightedShapeGraph G t h q₀ meanShape meanWeight).adj p =
      dendrogramMultiscaleAdj G.adj t h q₀ meanShape meanWeight p := by rfl

@[simp]
theorem dendrogramMultiscaleWeightedShapeGraph_nodeFeat {V S : Type*} [DecidableEq V]
    (G : WeightedShapeGraph V S) (t : LinkageTree V) (h : ℝ) (q₀ : S)
    (meanShape : Fin (cutClusters t h).length → Fin (cutClusters t h).length → S)
    (meanWeight : Fin (cutClusters t h).length → Fin (cutClusters t h).length → NNReal)
    (i : Fin (cutClusters t h).length) :
    (dendrogramMultiscaleWeightedShapeGraph G t h q₀ meanShape meanWeight).nodeFeat i =
      dendrogramMultiscaleNodeFeat t h G.nodeFeat i := by rfl

end DendrogramMultiscale

/-- Resolution-matched graph distance $\min_{h \in H} d_{\mathrm{graph}}(G_1, G_2^h)$ across
candidate resolution scales $H$. -/
noncomputable def resolutionMatchedDist {V X Y Scale : Type*}
    [Fintype V] [DecidableEq V] [PseudoMetricSpace X]
    (lam : ℝ) (D : Y → Y → ℝ) (G₁ : NodeAttributedGraph V X Y)
    (H : Finset Scale) (hH : H.Nonempty) (G₂ : Scale → NodeAttributedGraph V X Y) : ℝ :=
  H.inf' hH (fun h ↦ dGraph lam D G₁ (G₂ h))

/-- Existence of an optimal resolution scale $h^* \in H$ attaining `resolutionMatchedDist`. -/
theorem exists_optimal_resolution_scale {V X Y Scale : Type*}
    [Fintype V] [DecidableEq V] [PseudoMetricSpace X]
    (lam : ℝ) (D : Y → Y → ℝ) (G₁ : NodeAttributedGraph V X Y)
    (H : Finset Scale) (hH : H.Nonempty) (G₂ : Scale → NodeAttributedGraph V X Y) :
    ∃ hStar ∈ H, resolutionMatchedDist lam D G₁ H hH G₂ = dGraph lam D G₁ (G₂ hStar) :=
  Finset.exists_mem_eq_inf' hH (fun h ↦ dGraph lam D G₁ (G₂ h))

/-- `resolutionMatchedDist` is bounded above by $d_{\mathrm{graph}}(G_1, G_2^h)$ for any
$h \in H$. -/
theorem resolutionMatchedDist_le {V X Y Scale : Type*}
    [Fintype V] [DecidableEq V] [PseudoMetricSpace X]
    (lam : ℝ) (D : Y → Y → ℝ) (G₁ : NodeAttributedGraph V X Y)
    (H : Finset Scale) (hH : H.Nonempty)
    (G₂ : Scale → NodeAttributedGraph V X Y) {h : Scale} (hh : h ∈ H) :
    resolutionMatchedDist lam D G₁ H hH G₂ ≤ dGraph lam D G₁ (G₂ h) :=
  Finset.inf'_le (fun s ↦ dGraph lam D G₁ (G₂ s)) hh

/-- Nonnegativity of `resolutionMatchedDist`. -/
theorem resolutionMatchedDist_nonneg {V X Y Scale : Type*}
    [Fintype V] [DecidableEq V] [PseudoMetricSpace X]
    (lam : ℝ) (D : Y → Y → ℝ) (G₁ : NodeAttributedGraph V X Y)
    (H : Finset Scale) (hH : H.Nonempty) (G₂ : Scale → NodeAttributedGraph V X Y) :
    0 ≤ resolutionMatchedDist lam D G₁ H hH G₂ := by
  obtain ⟨hStar, -, hEq⟩ := exists_optimal_resolution_scale lam D G₁ H hH G₂
  rw [hEq]
  exact dGraph_nonneg lam D G₁ (G₂ hStar)

/-- Whenever $h_{\mathrm{full}} \in H$ satisfies $G_2(h_{\mathrm{full}}) = G_2^{\mathrm{orig}}$,
$d_{\mathrm{graph}}(G_1, G_2^{h^*}) \le d_{\mathrm{graph}}(G_1, G_2^{\mathrm{orig}})$. -/
theorem resolutionMatchedDist_le_fullResolution {V X Y Scale : Type*}
    [Fintype V] [DecidableEq V] [PseudoMetricSpace X]
    (lam : ℝ) (D : Y → Y → ℝ) (G₁ G₂orig : NodeAttributedGraph V X Y)
    (H : Finset Scale) (hH : H.Nonempty) (G₂ : Scale → NodeAttributedGraph V X Y)
    {hFull : Scale} (hhFull : hFull ∈ H) (hOrig : G₂ hFull = G₂orig) :
    resolutionMatchedDist lam D G₁ H hH G₂ ≤ dGraph lam D G₁ G₂orig := by
  rw [← hOrig]
  exact resolutionMatchedDist_le lam D G₁ H hH G₂ hhFull

/-! ### Section 4.1: Fréchet Mean, Algorithm 1, and Tangent PCA -/

/-- Sample Fréchet (Karcher) mean objective $\sum_{i \in \iota} d_{\mathrm{graph}}(G, G^i)^2$. -/
noncomputable def shapeGraphFrechetObjective {ι V X Y : Type*}
    [Fintype ι] [Fintype V] [DecidableEq V] [PseudoMetricSpace X]
    (lam : ℝ) (D : Y → Y → ℝ)
    (sample : ι → NodeAttributedGraph V X Y) (G : NodeAttributedGraph V X Y) : ℝ :=
  ∑ i : ι, dGraph lam D G (sample i) ^ 2

theorem shapeGraphFrechetObjective_def {ι V X Y : Type*}
    [Fintype ι] [Fintype V] [DecidableEq V] [PseudoMetricSpace X]
    (lam : ℝ) (D : Y → Y → ℝ)
    (sample : ι → NodeAttributedGraph V X Y) (G : NodeAttributedGraph V X Y) :
    shapeGraphFrechetObjective lam D sample G = ∑ i : ι, dGraph lam D G (sample i) ^ 2 := by rfl

theorem shapeGraphFrechetObjective_nonneg {ι V X Y : Type*}
    [Fintype ι] [Fintype V] [DecidableEq V] [PseudoMetricSpace X]
    (lam : ℝ) (D : Y → Y → ℝ)
    (sample : ι → NodeAttributedGraph V X Y) (G : NodeAttributedGraph V X Y) :
    0 ≤ shapeGraphFrechetObjective lam D sample G :=
  Finset.sum_nonneg fun i _ ↦ sq_nonneg (dGraph lam D G (sample i))

/-- Predicate asserting that $G_\mu$ minimizes `shapeGraphFrechetObjective`. -/
def IsShapeGraphFrechetMean {ι V X Y : Type*}
    [Fintype ι] [Fintype V] [DecidableEq V] [PseudoMetricSpace X]
    (lam : ℝ) (D : Y → Y → ℝ)
    (sample : ι → NodeAttributedGraph V X Y) (Gμ : NodeAttributedGraph V X Y) : Prop :=
  ∀ G : NodeAttributedGraph V X Y,
    shapeGraphFrechetObjective lam D sample Gμ ≤ shapeGraphFrechetObjective lam D sample G

/-- Pseudometric space structure on `NodeAttributedGraph V X Y` induced by `dGraph lam dist`. -/
@[instance_reducible]
noncomputable def nodeAttributedGraphPseudoMetricSpace {V X Y : Type*}
    [Fintype V] [DecidableEq V] [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {lam : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1) :
    PseudoMetricSpace (NodeAttributedGraph V X Y) where
  dist := dGraph lam dist
  dist_self := dGraph_self lam dist dist_self
  dist_comm := dGraph_comm lam dist dist_comm
  dist_triangle := dGraph_triangle hlam (fun _ _ ↦ dist_nonneg) dist_triangle

/-- Bridge between `IsShapeGraphFrechetMean` and `ProbabilityTheory.empiricalFrechetMeanSet` from
`PaperLib.Statistics.FrechetMean.Basic`. -/
theorem isShapeGraphFrechetMean_iff_mem_empiricalFrechetMeanSet
    {ι V X Y : Type*} [Fintype ι] [Nonempty ι] [Fintype V] [DecidableEq V]
    [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {lam : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1)
    (sample : ι → NodeAttributedGraph V X Y) (Gμ : NodeAttributedGraph V X Y) :
    IsShapeGraphFrechetMean lam dist sample Gμ ↔
      Gμ ∈ @ProbabilityTheory.empiricalFrechetMeanSet ι (NodeAttributedGraph V X Y) _
        (nodeAttributedGraphPseudoMetricSpace hlam) sample := by
  let _ : PseudoMetricSpace (NodeAttributedGraph V X Y) :=
    nodeAttributedGraphPseudoMetricSpace hlam
  exact (ProbabilityTheory.mem_empiricalFrechetMeanSet_iff_sum_le (x := sample) (y := Gμ)).symm

/-- Re-index a node-attributed graph `G = (A, F)` along `σ : Equiv.Perm V`. -/
def alignNodeAttributedGraph {V X Y : Type*} (σ : Equiv.Perm V)
    (G : NodeAttributedGraph V X Y) : NodeAttributedGraph V X Y where
  adj p := G.adj (σ p.1, σ p.2)
  nodeFeat v := G.nodeFeat (σ v)

@[simp]
theorem alignNodeAttributedGraph_adj {V X Y : Type*} (σ : Equiv.Perm V)
    (G : NodeAttributedGraph V X Y) (p : V × V) :
    (alignNodeAttributedGraph σ G).adj p = G.adj (σ p.1, σ p.2) := by rfl

@[simp]
theorem alignNodeAttributedGraph_nodeFeat {V X Y : Type*} (σ : Equiv.Perm V)
    (G : NodeAttributedGraph V X Y) (v : V) :
    (alignNodeAttributedGraph σ G).nodeFeat v = G.nodeFeat (σ v) := by rfl

/-- Matching `G₀` against `G₁` under `σ` equals comparing `G₀` directly against
`alignNodeAttributedGraph σ G₁`. -/
theorem graphMatchCost_eq_refl_alignNodeAttributedGraph {V X Y : Type*}
    [Fintype V] [PseudoMetricSpace X] (lam : ℝ) (D : Y → Y → ℝ)
    (G₀ G₁ : NodeAttributedGraph V X Y) (σ : Equiv.Perm V) :
    graphMatchCost lam D G₀ G₁ σ =
      graphMatchCost lam D G₀ (alignNodeAttributedGraph σ G₁) (Equiv.refl V) := by
  rw [graphMatchCost_def, graphMatchCost_def]
  rfl

/-- Squared form of `graphMatchCost` when $\lambda \in [0, 1]$. -/
theorem graphMatchCost_sq {V₀ V₁ X Y : Type*} [Fintype V₀] [PseudoMetricSpace X]
    {lam : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1) (D : Y → Y → ℝ)
    (G₀ : NodeAttributedGraph V₀ X Y) (G₁ : NodeAttributedGraph V₁ X Y) (σ : V₀ ≃ V₁) :
    graphMatchCost lam D G₀ G₁ σ ^ 2 =
      lam * (∑ j : V₀, ∑ i : V₀, dist (G₀.adj (i, j)) (G₁.adj (σ i, σ j)) ^ 2) +
        (1 - lam) * (∑ i : V₀, D (G₀.nodeFeat i) (G₁.nodeFeat (σ i)) ^ 2) := by
  rw [graphMatchCost_def]
  exact Real.sq_sqrt (add_nonneg
    (mul_nonneg hlam.1 (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    (mul_nonneg (sub_nonneg.mpr hlam.2) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))

/-- Joint registration-and-template objective for alternating mean estimation. -/
noncomputable def algoMeanObjective {ι V E_edge E_node : Type*}
    [Fintype ι] [Fintype V] [PseudoMetricSpace E_edge] [PseudoMetricSpace E_node]
    (lam : ℝ) (sample : ι → NodeAttributedGraph V E_edge E_node)
    (σ : ι → Equiv.Perm V) (Gμ : NodeAttributedGraph V E_edge E_node) : ℝ :=
  ∑ i : ι, graphMatchCost lam dist Gμ (sample i) (σ i) ^ 2

/-- `shapeGraphFrechetObjective` is bounded above by `algoMeanObjective`. -/
theorem shapeGraphFrechetObjective_le_algoMeanObjective
    {ι V E_edge E_node : Type*} [Fintype ι] [Fintype V] [DecidableEq V]
    [PseudoMetricSpace E_edge] [PseudoMetricSpace E_node]
    (lam : ℝ) (sample : ι → NodeAttributedGraph V E_edge E_node)
    (σ : ι → Equiv.Perm V) (Gμ : NodeAttributedGraph V E_edge E_node) :
    shapeGraphFrechetObjective lam dist sample Gμ ≤ algoMeanObjective lam sample σ Gμ := by
  refine Finset.sum_le_sum fun i _ ↦ ?_
  exact sq_le_sq'
    (by linarith [dGraph_nonneg lam dist Gμ (sample i),
      graphMatchCost_nonneg lam dist Gμ (sample i) (σ i)])
    (dGraph_le_graphMatchCost lam dist Gμ (sample i) (σ i))

/-- Registration update descent: matching each sample graph $G^i$ to $G_\mu$ by an optimal
permutation $\sigma_i^* \in S_V$ never increases `algoMeanObjective`. -/
theorem algoMeanObjective_registrationStep_le
    {ι V E_edge E_node : Type*} [Fintype ι] [Fintype V] [DecidableEq V]
    [PseudoMetricSpace E_edge] [PseudoMetricSpace E_node]
    (lam : ℝ) (sample : ι → NodeAttributedGraph V E_edge E_node)
    (σ σStar : ι → Equiv.Perm V) (Gμ : NodeAttributedGraph V E_edge E_node)
    (hStar : ∀ i : ι, dGraph lam dist Gμ (sample i) =
      graphMatchCost lam dist Gμ (sample i) (σStar i)) :
    algoMeanObjective lam sample σStar Gμ ≤ algoMeanObjective lam sample σ Gμ := by
  have hEq : algoMeanObjective lam sample σStar Gμ =
      shapeGraphFrechetObjective lam dist sample Gμ := by
    unfold algoMeanObjective shapeGraphFrechetObjective
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hStar i]
  rw [hEq]
  exact shapeGraphFrechetObjective_le_algoMeanObjective lam sample σ Gμ

/-- Sample mean adjacency matrix $A_\mu = \frac{1}{m} \sum_{i=1}^m A^{i*}$. -/
noncomputable def sampleMeanAlignedAdj {ι V E_edge : Type*} [Fintype ι]
    [AddCommGroup E_edge] [Module ℝ E_edge]
    (A : ι → V × V → E_edge) (p : V × V) : E_edge :=
  (Finset.univ : Finset ι).centroid ℝ (fun i ↦ A i p)

/-- Sample mean node template $F_\mu = \frac{1}{m} \sum_{i=1}^m F^{i*}$. -/
noncomputable def sampleMeanAlignedNodeFeat {ι V E_node : Type*} [Fintype ι]
    [AddCommGroup E_node] [Module ℝ E_node]
    (F : ι → V → E_node) (v : V) : E_node :=
  (Finset.univ : Finset ι).centroid ℝ (fun i ↦ F i v)

/-- Sample mean template graph $G_\mu = (A_\mu, F_\mu)$ formed from aligned sample graphs. -/
noncomputable def sampleMeanAlignedGraph {ι V E_edge E_node : Type*} [Fintype ι]
    [AddCommGroup E_edge] [Module ℝ E_edge] [AddCommGroup E_node] [Module ℝ E_node]
    (aligned : ι → NodeAttributedGraph V E_edge E_node) :
    NodeAttributedGraph V E_edge E_node where
  adj := sampleMeanAlignedAdj (fun i ↦ (aligned i).adj)
  nodeFeat := sampleMeanAlignedNodeFeat (fun i ↦ (aligned i).nodeFeat)

@[simp]
theorem sampleMeanAlignedGraph_adj {ι V E_edge E_node : Type*} [Fintype ι]
    [AddCommGroup E_edge] [Module ℝ E_edge] [AddCommGroup E_node] [Module ℝ E_node]
    (aligned : ι → NodeAttributedGraph V E_edge E_node) (p : V × V) :
    (sampleMeanAlignedGraph aligned).adj p =
      (Finset.univ : Finset ι).centroid ℝ (fun i ↦ (aligned i).adj p) := by
  rfl

@[simp]
theorem sampleMeanAlignedGraph_nodeFeat {ι V E_edge E_node : Type*} [Fintype ι]
    [AddCommGroup E_edge] [Module ℝ E_edge] [AddCommGroup E_node] [Module ℝ E_node]
    (aligned : ι → NodeAttributedGraph V E_edge E_node) (v : V) :
    (sampleMeanAlignedGraph aligned).nodeFeat v =
      (Finset.univ : Finset ι).centroid ℝ (fun i ↦ (aligned i).nodeFeat v) := by
  rfl

/-- Edge component $A^{i*} - A_\mu$ of the Tangent PCA shooting vector $v_i$. -/
noncomputable def shootingVectorAdj {ι V E_edge E_node : Type*} [Fintype ι]
    [AddCommGroup E_edge] [Module ℝ E_edge]
    (aligned : ι → NodeAttributedGraph V E_edge E_node) (i : ι) (p : V × V) : E_edge :=
  (aligned i).adj p - sampleMeanAlignedAdj (fun j ↦ (aligned j).adj) p

/-- Node component $F^{i*} - F_\mu$ of the Tangent PCA shooting vector $v_i$. -/
noncomputable def shootingVectorNode {ι V E_edge E_node : Type*} [Fintype ι]
    [AddCommGroup E_node] [Module ℝ E_node]
    (aligned : ι → NodeAttributedGraph V E_edge E_node) (i : ι) (v : V) : E_node :=
  (aligned i).nodeFeat v - sampleMeanAlignedNodeFeat (fun j ↦ (aligned j).nodeFeat) v

/-- The edge TPCA shooting vectors $A^{i*} - A_\mu$ sum to zero across the sample. -/
theorem sum_shootingVectorAdj_eq_zero {ι V E_edge E_node : Type*} [Fintype ι] [Nonempty ι]
    [AddCommGroup E_edge] [Module ℝ E_edge]
    (aligned : ι → NodeAttributedGraph V E_edge E_node) (p : V × V) :
    ∑ i : ι, shootingVectorAdj aligned i p = 0 :=
  Finset.sum_sub_centroid ℝ Finset.univ_nonempty (fun i ↦ (aligned i).adj p)

/-- The node TPCA shooting vectors $F^{i*} - F_\mu$ sum to zero across the sample. -/
theorem sum_shootingVectorNode_eq_zero {ι V E_edge E_node : Type*} [Fintype ι] [Nonempty ι]
    [AddCommGroup E_node] [Module ℝ E_node]
    (aligned : ι → NodeAttributedGraph V E_edge E_node) (v : V) :
    ∑ i : ι, shootingVectorNode aligned i v = 0 :=
  Finset.sum_sub_centroid ℝ Finset.univ_nonempty (fun i ↦ (aligned i).nodeFeat v)

/-- Expression of `algoMeanObjective` in terms of componentwise `ProbabilityTheory.clusterWCSS`. -/
theorem algoMeanObjective_eq_weighted_clusterWCSS
    {ι V E_edge E_node : Type*} [Fintype ι] [Fintype V]
    [NormedAddCommGroup E_edge] [NormedAddCommGroup E_node]
    {lam : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1)
    (sample : ι → NodeAttributedGraph V E_edge E_node)
    (σ : ι → Equiv.Perm V) (G : NodeAttributedGraph V E_edge E_node) :
    algoMeanObjective lam sample σ G =
      lam * (∑ j : V, ∑ k : V,
        ProbabilityTheory.clusterWCSS (Finset.univ : Finset ι)
          (fun i ↦ (alignNodeAttributedGraph (σ i) (sample i)).adj (k, j)) (G.adj (k, j))) +
      (1 - lam) * (∑ k : V,
        ProbabilityTheory.clusterWCSS (Finset.univ : Finset ι)
          (fun i ↦ (alignNodeAttributedGraph (σ i) (sample i)).nodeFeat k) (G.nodeFeat k)) := by
  have hterm : ∀ i : ι, graphMatchCost lam dist G (sample i) (σ i) ^ 2 =
      lam * (∑ j : V, ∑ k : V,
        ‖(alignNodeAttributedGraph (σ i) (sample i)).adj (k, j) - G.adj (k, j)‖ ^ 2) +
      (1 - lam) * (∑ k : V,
        ‖(alignNodeAttributedGraph (σ i) (sample i)).nodeFeat k - G.nodeFeat k‖ ^ 2) := fun i ↦ by
    rw [graphMatchCost_sq hlam]
    congr 1
    · congr 1
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      rw [dist_comm, dist_eq_norm]
      rfl
    · congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [dist_comm, dist_eq_norm]
      rfl
  unfold algoMeanObjective
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ProbabilityTheory.clusterWCSS_apply]
  congr 1
  · congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]
  · congr 1
    rw [Finset.sum_comm]

/-- Mean update optimality: updating the template graph to `sampleMeanAlignedGraph` minimizes
`algoMeanObjective` for fixed node permutations $\sigma_i$. -/
theorem algoMeanObjective_meanStep_le
    {ι V E_edge E_node : Type*} [Fintype ι] [Fintype V]
    [NormedAddCommGroup E_edge] [InnerProductSpace ℝ E_edge]
    [NormedAddCommGroup E_node] [InnerProductSpace ℝ E_node]
    {lam : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1)
    (sample : ι → NodeAttributedGraph V E_edge E_node)
    (σ : ι → Equiv.Perm V) (G : NodeAttributedGraph V E_edge E_node) :
    algoMeanObjective lam sample σ
        (sampleMeanAlignedGraph (fun i ↦ alignNodeAttributedGraph (σ i) (sample i))) ≤
      algoMeanObjective lam sample σ G := by
  rw [algoMeanObjective_eq_weighted_clusterWCSS hlam,
    algoMeanObjective_eq_weighted_clusterWCSS hlam]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ hlam.1)
    (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr hlam.2))
  · refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
    exact ProbabilityTheory.clusterWCSS_centroid_le Finset.univ
      (fun i ↦ (alignNodeAttributedGraph (σ i) (sample i)).adj (k, j)) (G.adj (k, j))
  · refine Finset.sum_le_sum fun k _ ↦ ?_
    exact ProbabilityTheory.clusterWCSS_centroid_le Finset.univ
      (fun i ↦ (alignNodeAttributedGraph (σ i) (sample i)).nodeFeat k) (G.nodeFeat k)

/-- Full alternating step descent: performing a template mean update followed by an optimal
registration update monotonically decreases (or preserves) `shapeGraphFrechetObjective`. -/
theorem shapeGraphFrechetObjective_algoMeanStep_le
    {ι V E_edge E_node : Type*} [Fintype ι] [Fintype V] [DecidableEq V]
    [NormedAddCommGroup E_edge] [InnerProductSpace ℝ E_edge]
    [NormedAddCommGroup E_node] [InnerProductSpace ℝ E_node]
    {lam : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1)
    (sample : ι → NodeAttributedGraph V E_edge E_node)
    (σ : ι → Equiv.Perm V) (Gμ : NodeAttributedGraph V E_edge E_node)
    (hStar : ∀ i : ι, dGraph lam dist Gμ (sample i) =
      graphMatchCost lam dist Gμ (sample i) (σ i)) :
    shapeGraphFrechetObjective lam dist sample
        (sampleMeanAlignedGraph (fun i ↦ alignNodeAttributedGraph (σ i) (sample i))) ≤
      shapeGraphFrechetObjective lam dist sample Gμ := by
  let Gμ' := sampleMeanAlignedGraph (fun i ↦ alignNodeAttributedGraph (σ i) (sample i))
  calc
    shapeGraphFrechetObjective lam dist sample Gμ'
        ≤ algoMeanObjective lam sample σ Gμ' :=
      shapeGraphFrechetObjective_le_algoMeanObjective lam sample σ Gμ'
    _ ≤ algoMeanObjective lam sample σ Gμ :=
      algoMeanObjective_meanStep_le hlam sample σ Gμ
    _ = shapeGraphFrechetObjective lam dist sample Gμ := by
      unfold algoMeanObjective shapeGraphFrechetObjective
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hStar i]

/-! #### Tangent PCA sample Gram matrix -/

section TPCAGram

/-- Sample Tangent PCA Gram matrix over the aligned sample shooting vectors
$v_i = (A^{i*} - A_\mu, F^{i*} - F_\mu)$ with weighted product inner product
$\lambda \langle \cdot, \cdot \rangle_{\mathrm{edge}} +
(1 - \lambda) \langle \cdot, \cdot \rangle_{\mathrm{node}}$. -/
noncomputable def tpcaGramMatrix {ι V E_edge E_node : Type*}
    [Fintype ι] [Fintype V]
    [NormedAddCommGroup E_edge] [InnerProductSpace ℝ E_edge]
    [NormedAddCommGroup E_node] [InnerProductSpace ℝ E_node]
    (lam : ℝ) (aligned : ι → NodeAttributedGraph V E_edge E_node) : Matrix ι ι ℝ :=
  fun i j ↦
    lam * ∑ p : V × V,
        inner ℝ (shootingVectorAdj aligned i p) (shootingVectorAdj aligned j p) +
      (1 - lam) * ∑ v : V,
        inner ℝ (shootingVectorNode aligned i v) (shootingVectorNode aligned j v)

@[simp]
theorem tpcaGramMatrix_apply {ι V E_edge E_node : Type*}
    [Fintype ι] [Fintype V]
    [NormedAddCommGroup E_edge] [InnerProductSpace ℝ E_edge]
    [NormedAddCommGroup E_node] [InnerProductSpace ℝ E_node]
    (lam : ℝ) (aligned : ι → NodeAttributedGraph V E_edge E_node) (i j : ι) :
    tpcaGramMatrix lam aligned i j =
      lam * ∑ p : V × V,
          inner ℝ (shootingVectorAdj aligned i p) (shootingVectorAdj aligned j p) +
        (1 - lam) * ∑ v : V,
          inner ℝ (shootingVectorNode aligned i v) (shootingVectorNode aligned j v) := by
  rfl

/-- The TPCA sample Gram matrix is symmetric. -/
theorem tpcaGramMatrix_transpose {ι V E_edge E_node : Type*}
    [Fintype ι] [Fintype V]
    [NormedAddCommGroup E_edge] [InnerProductSpace ℝ E_edge]
    [NormedAddCommGroup E_node] [InnerProductSpace ℝ E_node]
    (lam : ℝ) (aligned : ι → NodeAttributedGraph V E_edge E_node) :
    (tpcaGramMatrix lam aligned).transpose = tpcaGramMatrix lam aligned := by
  ext i j
  simp only [Matrix.transpose_apply, tpcaGramMatrix_apply]
  congr 1
  · congr 1
    exact Finset.sum_congr rfl fun p _ ↦ real_inner_comm _ _
  · congr 1
    exact Finset.sum_congr rfl fun v _ ↦ real_inner_comm _ _

private theorem sum_weighted_inner_eq_norm_sq {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c : ι → ℝ) (u : ι → E) :
    ∑ i : ι, c i * ∑ j : ι, inner ℝ (u i) (u j) * c j = ‖∑ i : ι, c i • u i‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [real_inner_smul_left, real_inner_smul_right]
  ring

private theorem sum_weighted_inner_prod_eq {ι κ E : Type*} [Fintype ι] [Fintype κ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (w : ℝ) (c : ι → ℝ) (u : ι → κ → E) :
    (∑ i : ι, c i * ∑ j : ι, w * (∑ k : κ, inner ℝ (u i k) (u j k)) * c j) =
      w * ∑ k : κ, ‖∑ i : ι, c i • u i k‖ ^ 2 := by
  simp_rw [mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
  calc
    ∑ i : ι, c i * (w * ∑ j : ι, ∑ k : κ, inner ℝ (u i k) (u j k) * c j)
        = ∑ i : ι, w * (c i * ∑ k : κ, ∑ j : ι, inner ℝ (u i k) (u j k) * c j) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_comm]
          ring
    _ = w * ∑ i : ι, ∑ k : κ, c i * ∑ j : ι, inner ℝ (u i k) (u j k) * c j := by
          rw [← Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
    _ = w * ∑ k : κ, ∑ i : ι, c i * ∑ j : ι, inner ℝ (u i k) (u j k) * c j := by
          rw [Finset.sum_comm]
    _ = w * ∑ k : κ, ‖∑ i : ι, c i • u i k‖ ^ 2 := by
          congr 1
          refine Finset.sum_congr rfl fun k _ ↦ sum_weighted_inner_eq_norm_sq c (fun i ↦ u i k)

/-- The TPCA sample Gram matrix is positive semidefinite for $\lambda \in [0, 1]$. -/
theorem tpcaGramMatrix_psd {ι V E_edge E_node : Type*}
    [Fintype ι] [Fintype V]
    [NormedAddCommGroup E_edge] [InnerProductSpace ℝ E_edge]
    [NormedAddCommGroup E_node] [InnerProductSpace ℝ E_node]
    {lam : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1)
    (aligned : ι → NodeAttributedGraph V E_edge E_node) (c : ι → ℝ) :
    0 ≤ dotProduct c ((tpcaGramMatrix lam aligned).mulVec c) := by
  have hquad :
      dotProduct c ((tpcaGramMatrix lam aligned).mulVec c) =
        lam * ∑ p : V × V, ‖∑ i : ι, c i • shootingVectorAdj aligned i p‖ ^ 2 +
          (1 - lam) * ∑ v : V, ‖∑ i : ι, c i • shootingVectorNode aligned i v‖ ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, tpcaGramMatrix_apply, add_mul, Finset.sum_add_distrib,
      mul_add]
    rw [sum_weighted_inner_prod_eq lam c (shootingVectorAdj aligned),
      sum_weighted_inner_prod_eq (1 - lam) c (shootingVectorNode aligned)]
  rw [hquad]
  exact add_nonneg
    (mul_nonneg hlam.1 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    (mul_nonneg (sub_nonneg.mpr hlam.2) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

/-- Every row of the TPCA sample Gram matrix sums to zero when the sample is nonempty. -/
theorem tpcaGramMatrix_row_sum {ι V E_edge E_node : Type*}
    [Fintype ι] [Nonempty ι] [Fintype V]
    [NormedAddCommGroup E_edge] [InnerProductSpace ℝ E_edge]
    [NormedAddCommGroup E_node] [InnerProductSpace ℝ E_node]
    (lam : ℝ) (aligned : ι → NodeAttributedGraph V E_edge E_node) (i : ι) :
    ∑ j : ι, tpcaGramMatrix lam aligned i j = 0 := by
  simp only [tpcaGramMatrix_apply, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hadj :
      (∑ j : ι, ∑ p : V × V,
        inner ℝ (shootingVectorAdj aligned i p) (shootingVectorAdj aligned j p)) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    rw [← inner_sum, sum_shootingVectorAdj_eq_zero, inner_zero_right]
  have hnode :
      (∑ j : ι, ∑ v : V,
        inner ℝ (shootingVectorNode aligned i v) (shootingVectorNode aligned j v)) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    rw [← inner_sum, sum_shootingVectorNode_eq_zero, inner_zero_right]
  rw [hadj, hnode, mul_zero, mul_zero, add_zero]

/-- The trace of the TPCA sample Gram matrix equals the total sample variance
`algoMeanObjective lam sample σ (sampleMeanAlignedGraph aligned)` around the aligned mean graph. -/
theorem tpcaGramMatrix_trace_eq_algoMeanObjective {ι V E_edge E_node : Type*}
    [Fintype ι] [Fintype V]
    [NormedAddCommGroup E_edge] [InnerProductSpace ℝ E_edge]
    [NormedAddCommGroup E_node] [InnerProductSpace ℝ E_node]
    {lam : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1)
    (sample : ι → NodeAttributedGraph V E_edge E_node) (σ : ι → Equiv.Perm V) :
    let aligned : ι → NodeAttributedGraph V E_edge E_node :=
      fun i ↦ alignNodeAttributedGraph (σ i) (sample i)
    Matrix.trace (tpcaGramMatrix lam aligned) =
      algoMeanObjective lam sample σ (sampleMeanAlignedGraph aligned) := by
  intro aligned
  rw [algoMeanObjective_eq_weighted_clusterWCSS hlam sample σ (sampleMeanAlignedGraph aligned),
    Matrix.trace]
  simp only [Matrix.diag_apply, tpcaGramMatrix_apply, real_inner_self_eq_norm_sq,
    Finset.sum_add_distrib, ← Finset.mul_sum, ProbabilityTheory.clusterWCSS_apply]
  congr 1
  · congr 1
    simp_rw [Fintype.sum_prod_type_right]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rfl
  · congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rfl

end TPCAGram

/-! ### Section 4.2: Pairwise graph distance matrix for mode clustering -/

/-- The $m \times m$ matrix of pairwise shape-graph distances
$D_{ij} = d_{\mathrm{graph}}(G_i, G_j)$. -/
noncomputable def pairwiseGraphDistMatrix {ι V X Y : Type*}
    [Fintype V] [DecidableEq V] [PseudoMetricSpace X]
    (lam : ℝ) (D : Y → Y → ℝ) (G : ι → NodeAttributedGraph V X Y) : Matrix ι ι ℝ :=
  fun i j ↦ dGraph lam D (G i) (G j)

@[simp]
theorem pairwiseGraphDistMatrix_apply {ι V X Y : Type*}
    [Fintype V] [DecidableEq V] [PseudoMetricSpace X]
    (lam : ℝ) (D : Y → Y → ℝ) (G : ι → NodeAttributedGraph V X Y) (i j : ι) :
    pairwiseGraphDistMatrix lam D G i j = dGraph lam D (G i) (G j) := by
  rfl

/-- Diagonal entries of `pairwiseGraphDistMatrix` vanish when $D(y, y) = 0$. -/
theorem pairwiseGraphDistMatrix_diag_eq_zero {ι V X Y : Type*}
    [Fintype V] [DecidableEq V] [PseudoMetricSpace X]
    (lam : ℝ) (D : Y → Y → ℝ) (hD : ∀ y : Y, D y y = 0)
    (G : ι → NodeAttributedGraph V X Y) (i : ι) :
    pairwiseGraphDistMatrix lam D G i i = 0 :=
  dGraph_self lam D hD (G i)

/-- `pairwiseGraphDistMatrix` is symmetric when the node distance $D$ is symmetric. -/
theorem pairwiseGraphDistMatrix_transpose_eq_self {ι V X Y : Type*}
    [Fintype V] [DecidableEq V] [PseudoMetricSpace X]
    (lam : ℝ) (D : Y → Y → ℝ) (hDsym : ∀ y₁ y₂ : Y, D y₁ y₂ = D y₂ y₁)
    (G : ι → NodeAttributedGraph V X Y) :
    (pairwiseGraphDistMatrix lam D G).transpose = pairwiseGraphDistMatrix lam D G := by
  ext i j
  exact dGraph_comm lam D hDsym (G j) (G i)

/-- Every entry of `pairwiseGraphDistMatrix` is nonnegative. -/
theorem pairwiseGraphDistMatrix_nonneg {ι V X Y : Type*}
    [Fintype V] [DecidableEq V] [PseudoMetricSpace X]
    (lam : ℝ) (D : Y → Y → ℝ) (G : ι → NodeAttributedGraph V X Y) (i j : ι) :
    0 ≤ pairwiseGraphDistMatrix lam D G i j :=
  dGraph_nonneg lam D (G i) (G j)

/-- Entrywise triangle inequality for `pairwiseGraphDistMatrix` when $\lambda \in [0, 1]$ and $D$
is nonnegative and satisfies the triangle inequality. -/
theorem pairwiseGraphDistMatrix_triangle {ι V X Y : Type*}
    [Fintype V] [DecidableEq V] [PseudoMetricSpace X]
    {lam : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1) {D : Y → Y → ℝ}
    (hD_nonneg : ∀ y₁ y₂ : Y, 0 ≤ D y₁ y₂)
    (hD_tri : ∀ y₁ y₂ y₃ : Y, D y₁ y₃ ≤ D y₁ y₂ + D y₂ y₃)
    (G : ι → NodeAttributedGraph V X Y) (i j k : ι) :
    pairwiseGraphDistMatrix lam D G i k ≤
      pairwiseGraphDistMatrix lam D G i j + pairwiseGraphDistMatrix lam D G j k :=
  dGraph_triangle hlam hD_nonneg hD_tri (G i) (G j) (G k)

/-! ### Concrete Non-Vacuity Witnesses -/

section Witnesses

private theorem norm_planarPt_sub_eq (x₁ y₁ x₂ y₂ : ℝ) :
    ‖planarPt x₁ y₁ - planarPt x₂ y₂‖ = Real.sqrt ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_two, planarPt_apply_zero, planarPt_apply_one, Real.norm_eq_abs, sq_abs]

/-- Concrete witness for `PlanarCurveEdge.alignEndpoints`: aligning the unit horizontal segment
`(0, 0) → (1, 0)` onto `(1, 1) → (1, 3)` produces a smooth curve edge with `startPoint = (1, 1)`,
`endPoint = (1, 3)`, and `arcLength = 2`. -/
theorem alignEndpoints_unitSegment_witness :
    let C := segmentPlanarCurveEdge (planarPt 0 0) (planarPt 1 0) planarPt_zero_ne_one_zero
    have hC : C.startPoint ≠ C.endPoint := by
      simpa [C] using planarPt_zero_ne_one_zero
    have ht : planarPt 1 1 ≠ planarPt 1 3 := by
      intro h
      have h1 : (planarPt 1 1).ofLp 1 = (planarPt 1 3).ofLp 1 := congrArg (fun p ↦ p.ofLp 1) h
      norm_num at h1
    let C' := C.alignEndpoints (planarPt 1 1) (planarPt 1 3) hC ht
    C'.startPoint = planarPt 1 1 ∧
      C'.endPoint = planarPt 1 3 ∧
      C'.arcLength = 2 := by
  intro C hC ht C'
  refine ⟨C.alignEndpoints_startPoint (planarPt 1 1) (planarPt 1 3) hC ht,
    C.alignEndpoints_endPoint (planarPt 1 1) (planarPt 1 3) hC ht, ?_⟩
  rw [C.alignEndpoints_arcLength (planarPt 1 1) (planarPt 1 3) hC ht]
  simp only [C, segmentPlanarCurveEdge_startPoint, segmentPlanarCurveEdge_endPoint,
    segmentPlanarCurveEdge_arcLength, norm_planarPt_sub_eq]
  norm_num
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- Concrete witness for `multiscaleNodeFeat` on `twoBranchPlanarShapeGraph`: coarsening nodes
`{0, 1}` into cluster `0` and keeping `{2}` as cluster `1` places cluster centroids at
`(1 / 2, 0)` and `(0, 1)`. -/
theorem multiscaleNodeFeat_twoBranch_witness :
    let K : Fin 2 → Finset (Fin 3) := ![{0, 1}, {2}]
    multiscaleNodeFeat K twoBranchPlanarShapeGraph.nodePos 0 = planarPt (1 / 2) 0 ∧
      multiscaleNodeFeat K twoBranchPlanarShapeGraph.nodePos 1 = planarPt 0 1 := by
  intro K
  constructor
  · rw [multiscaleNodeFeat_def]
    have hK0 : K 0 = ({0, 1} : Finset (Fin 3)) := rfl
    rw [hK0, Finset.centroid_def,
      Finset.affineCombination_eq_linear_combination _ _ _
        (Finset.sum_centroidWeights_eq_one_of_nonempty ℝ _ (by simp))]
    ext i
    fin_cases i <;> simp [Finset.centroidWeights_apply, twoBranchPlanarShapeGraph_nodePos]
  · rw [multiscaleNodeFeat_def]
    have hK1 : K 1 = ({2} : Finset (Fin 3)) := rfl
    rw [hK1, Finset.centroid_singleton, twoBranchPlanarShapeGraph_nodePos]
    rfl

open ProbabilityTheory in
/-- End-to-end witness for complete-linkage dendrogram multiscale coarsening on
`twoBranchPlanarShapeGraph` under `internalEffectiveResistance` ($d_{\mathrm{eff}}(0, 1) = 1$,
$d_{\mathrm{eff}}(0, 2) = 1$, $d_{\mathrm{eff}}(1, 2) = 2$): the explicit complete-linkage tree
`t = .merge 2 (.merge 1 (.leaf 0) (.leaf 1)) (.leaf 2)` spans all vertices, satisfies
`t.IsCompleteLinkageTree (internalEffectiveResistance N)`, cuts at scale `h = 1` into clusters
`{0, 1}` and `{2}`, and produces `dendrogramMultiscaleNodeFeat` centroids `(1 / 2, 0)` and
`(0, 1)`. -/
theorem dendrogramMultiscale_twoBranch_witness :
    let G := twoBranchPlanarShapeGraph
    let N := shapeResistorNetwork G.simpleGraph G.edgeArcLength
      G.edgeArcLength_symm G.edgeArcLength_nonneg
    let t : LinkageTree (Fin 3) := .merge 2 (.merge 1 (.leaf 0) (.leaf 1)) (.leaf 2)
    t.leaves = Finset.univ ∧
      t.IsCompleteLinkageTree (internalEffectiveResistance N) ∧
      ∃ hcut : cutClusters t 1 = [{0, 1}, {2}],
        have h0 : 0 < (cutClusters t 1).length := by simp [hcut]
        have h1 : 1 < (cutClusters t 1).length := by simp [hcut]
        dendrogramCluster t 1 ⟨0, h0⟩ = {0, 1} ∧
          dendrogramCluster t 1 ⟨1, h1⟩ = {2} ∧
          dendrogramMultiscaleNodeFeat t 1 G.nodePos ⟨0, h0⟩ = planarPt (1 / 2) 0 ∧
          dendrogramMultiscaleNodeFeat t 1 G.nodePos ⟨1, h1⟩ = planarPt 0 1 := by
  intro G N t
  have he0 : G.src 0 = 0 ∧ G.dst 0 = 1 :=
    ⟨by simp [G, twoBranchPlanarShapeGraph_src], by simp [G, twoBranchPlanarShapeGraph_dst]⟩
  have he1 : G.src 1 = 0 ∧ G.dst 1 = 2 :=
    ⟨by simp [G, twoBranchPlanarShapeGraph_src], by simp [G, twoBranchPlanarShapeGraph_dst]⟩
  have h01_adj : G.simpleGraph.Adj 0 1 :=
    (PlanarShapeGraph.simpleGraph_adj G 0 1).mpr ⟨by decide, 0, Or.inl he0⟩
  have h02_adj : G.simpleGraph.Adj 0 2 :=
    (PlanarShapeGraph.simpleGraph_adj G 0 2).mpr ⟨by decide, 1, Or.inl he1⟩
  have h1 : ∀ e : Fin 2, (G.edgeCurve e).arcLength = 1 := fun e ↦ by
    rw [show G.edgeCurve = twoBranchPlanarShapeGraph.edgeCurve from rfl,
      twoBranchPlanarShapeGraph_edgeCurve]
    fin_cases e <;>
      simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        segmentPlanarCurveEdge_arcLength, norm_planarPt_sub_eq] <;> norm_num
  have hlen_pos : ∀ a b, G.simpleGraph.Adj a b → 0 < G.edgeArcLength a b :=
    fun _ _ h ↦ G.edgeArcLength_pos_of_adj h
  have hd01_le : internalEffectiveResistance N 0 1 ≤ 1 :=
    (internalEffectiveResistance_le_walkLength G.edgeArcLength_symm G.edgeArcLength_nonneg hlen_pos
      (SimpleGraph.Walk.cons h01_adj .nil)).trans (by
      rw [walkLength_cons, walkLength_nil, add_zero]
      exact (G.edgeArcLength_le_of_edge (by decide) 0 (Or.inl he0)).trans_eq (h1 0))
  have hd02_le : internalEffectiveResistance N 0 2 ≤ 1 :=
    (internalEffectiveResistance_le_walkLength G.edgeArcLength_symm G.edgeArcLength_nonneg hlen_pos
      (SimpleGraph.Walk.cons h02_adj .nil)).trans (by
      rw [walkLength_cons, walkLength_nil, add_zero]
      exact (G.edgeArcLength_le_of_edge (by decide) 1 (Or.inl he1)).trans_eq (h1 1))
  have hsup : N.supportGraph = G.simpleGraph :=
    shapeResistorNetwork_supportGraph G.edgeArcLength_symm G.edgeArcLength_nonneg hlen_pos
  have htri := internalEffectiveResistance_triangle (N := N) (u := 1) (v := 0) (w := 2)
    (by rw [hsup]; exact ⟨SimpleGraph.Walk.cons h01_adj.symm .nil⟩)
    (by rw [hsup]; exact ⟨SimpleGraph.Walk.cons h02_adj .nil⟩)
  rw [internalEffectiveResistance_comm N 1 0] at htri
  have hd12 : internalEffectiveResistance N 1 2 = 2 :=
    twoBranchPlanarShapeGraph_metrics_witness.2.2.1
  have hd01 : internalEffectiveResistance N 0 1 = 1 := by linarith
  have hd02 : internalEffectiveResistance N 0 2 = 1 := by linarith
  have hleaves : t.leaves = Finset.univ := by
    simp only [t, LinkageTree.leaves_merge, LinkageTree.leaves_leaf]; decide
  have hcl : t.IsCompleteLinkageTree (internalEffectiveResistance N) := by
    rw [LinkageTree.isCompleteLinkageTree_merge_iff]
    refine ⟨by simp [LinkageTree.leaves_merge], by norm_num, by simp [LinkageTree.nodeHeight_merge],
      by simp [LinkageTree.nodeHeight_leaf], ?_, ?_, LinkageTree.isCompleteLinkageTree_leaf _ 2⟩
    · simp only [LinkageTree.leaves_merge, LinkageTree.leaves_leaf]
      rw [completeLinkageDist_union_left _ (Finset.singleton_nonempty 0)
        (Finset.singleton_nonempty 1) (Finset.singleton_nonempty 2),
        completeLinkageDist_singleton, completeLinkageDist_singleton, hd02, hd12]
      norm_num
    · rw [LinkageTree.isCompleteLinkageTree_merge_iff]
      exact ⟨by simp, by norm_num, by simp, by simp,
        by simp [completeLinkageDist_singleton, hd01],
        LinkageTree.isCompleteLinkageTree_leaf _ 0, LinkageTree.isCompleteLinkageTree_leaf _ 1⟩
  have hcut : cutClusters t 1 = [{0, 1}, {2}] := by
    simp only [t]
    rw [cutClusters_merge_of_lt _ _ (by norm_num : (1 : ℝ) < 2),
      cutClusters_of_le (by simp), cutClusters_leaf]
    simp [LinkageTree.leaves_merge]
  refine ⟨hleaves, hcl, hcut, ?_⟩
  have h0 : 0 < (cutClusters t 1).length := by simp [hcut]
  have h1' : 1 < (cutClusters t 1).length := by simp [hcut]
  have hc0 : dendrogramCluster t 1 ⟨0, h0⟩ = ({0, 1} : Finset (Fin 3)) := by
    simp [dendrogramCluster_def, List.get_eq_getElem, hcut]
  have hc1 : dendrogramCluster t 1 ⟨1, h1'⟩ = ({2} : Finset (Fin 3)) := by
    simp [dendrogramCluster_def, List.get_eq_getElem, hcut]
  exact ⟨hc0, hc1,
    (by rw [dendrogramMultiscaleNodeFeat_def, multiscaleNodeFeat_def, hc0]
        exact multiscaleNodeFeat_twoBranch_witness.1),
    (by rw [dendrogramMultiscaleNodeFeat_def, multiscaleNodeFeat_def, hc1]
        exact multiscaleNodeFeat_twoBranch_witness.2)⟩

end Witnesses

end Papers.arxiv_2211_15514
