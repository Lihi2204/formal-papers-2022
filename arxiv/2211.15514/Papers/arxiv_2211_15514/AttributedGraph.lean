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

public import PaperLib.Geometry.Euclidean.ElasticCurve.SquareRootVelocity
public import Papers.arxiv_2211_15514.Defs
public import TauCeti.Topology.MetricSpace.Length

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Metric Space of Attributed Graphs and SRVF Shape Graph Model

This module formalizes Section 2.1 ("Metric Space of Attributed Graphs", equations (1)–(3)) and
Section 2.2 ("Previous Shape Graph Model", SRVF reparameterization group, $L^2$-isometry, elastic
SRVF pseudometric $d_{\mathrm{SRV}}$, metric quotient $\mathcal{S}$, and unweighted null-curve
deletion sensitivity) of Aditi Basu Bal, Xiaoyang Guo, Tom Needham, and Anuj Srivastava,
*Statistical Shape Analysis of Shape Graphs with Applications to Retinal Blood-Vessel Networks*
(`arXiv:2211.15514v1`). All results are proven under standard Lean axioms.

## Main definitions and results

* **Product metric and geodesic lifting (Section 2.1, Eq. 1)**: `dist_adjacencyFun_eq`,
  `dist_adjacencyFun_sq_eq`, `isGeodesicSegment_adjacencyFun`, `isGeodesicSpace_adjacencyFun`,
  and the scoped instance `instIsGeodesicSpaceAdjacencyFun`.
* **Edge-only graph matching (Section 2.1, Eq. 2)**: `edgeMatchCost`, `edgeGraphMatchDist`,
  `edgeMatchCost_eq_dist_adjacencyFun`, and pseudometric axioms (`edgeGraphMatchDist_nonneg`,
  `edgeGraphMatchDist_self`, `edgeGraphMatchDist_comm`, `edgeGraphMatchDist_triangle`,
  `edgeGraphMatchDist_perm_right`).
* **Node-attributed graph matching (Section 2.1, Eq. 3)**: `graphMatchCost`, `dGraph`,
  `dGraph_one_eq_edgeGraphMatchDist`, and pseudometric axioms (`dGraph_nonneg`, `dGraph_self`,
  `dGraph_comm`, `dGraph_triangle`).
* **SRVF, reparameterization group $\Gamma$, and $d_{\mathrm{SRV}}$ (Section 2.2)**: transparent
  reuse of `InnerProductGeometry.srvVector` / `InnerProductGeometry.srvCurve` (`srvfFromVelocity`,
  `srvf`, `norm_srvf_sq`, `srvf_add_const`), smooth orientation-preserving diffeomorphism group
  `UnitIntervalDiffeo` (with identity, inverse, composition, and non-identity witness
  `quadUnitIntervalDiffeo`), right action `srvfAction`, reparameterization equivariance
  `srvf_comp_eq_srvfAction`, $L^2$-isometry `integral_norm_srvfAction_sub_sq` and
  `srvfL2Dist_srvfAction`, elastic pseudometric `srvfDist` (`srvfDist_nonneg`, `srvfDist_self`,
  `srvfDist_comm`, `srvfDist_triangle`, `srvfDist_srvf_zero_eq_sqrt_arcLength`), continuous SRVF
  submodel `ContinuousSRVF` / `ContinuousSRVFShape` (extended to all of
  $L^2([0, 1], \mathbb{R}^2) // \Gamma$ by `SRVF` / `SRVFShape` in `Papers.arxiv_2211_15514.SRVF`),
  and null-curve deletion sensitivity `dist_adjacencyFun_singleEdge_delete` and
  `dist_adjacencyFun_singleEdge_delete_planarCurveEdge`.
-/

public section

namespace Papers.arxiv_2211_15514

open Set MeasureTheory PaperLib
open scoped BigOperators ContDiff

/-! ### Section 2.1: Product metric and geodesic space structure on `AdjacencyFun V X` -/

/-- The `ℓ₂` product distance on `X`-attributed adjacency functions
`(∑_{(v, w) ∈ V × V} d(A₀(v, w), A₁(v, w))²)^{1/2}`. -/
theorem dist_adjacencyFun_eq {V X : Type*} [Fintype V] [PseudoMetricSpace X]
    (A₀ A₁ : AdjacencyFun V X) :
    dist A₀ A₁ =
      Real.sqrt (∑ p : V × V, dist (ofAdjacencyFun A₀ p) (ofAdjacencyFun A₁ p) ^ 2) := by
  rw [PiLp.dist_eq_sum (p := 2) (by norm_num), Real.sqrt_eq_rpow]
  simp [ofAdjacencyFun_def]

/-- Squared form of the `ℓ₂` product distance on `AdjacencyFun V X`, expanded as a double sum
over `v, w ∈ V`. -/
theorem dist_adjacencyFun_sq_eq {V X : Type*} [Fintype V] [PseudoMetricSpace X]
    (A₀ A₁ : AdjacencyFun V X) :
    dist A₀ A₁ ^ 2 =
      ∑ v : V, ∑ w : V, dist (ofAdjacencyFun A₀ (v, w)) (ofAdjacencyFun A₁ (v, w)) ^ 2 := by
  rw [dist_adjacencyFun_eq,
    Real.sq_sqrt (Finset.sum_nonneg fun p _ ↦ sq_nonneg _),
    Fintype.sum_prod_type]

/-- Componentwise geodesics in `X` assemble into a geodesic segment in the `ℓ₂` product space
`AdjacencyFun V X`. -/
theorem isGeodesicSegment_adjacencyFun {V X : Type*} [Fintype V] [PseudoMetricSpace X]
    {A₀ A₁ : AdjacencyFun V X} {γ : V × V → ℝ → X}
    (hγ :
      ∀ p : V × V,
        TauCeti.IsGeodesicSegment (γ p) (ofAdjacencyFun A₀ p) (ofAdjacencyFun A₁ p)) :
    TauCeti.IsGeodesicSegment (fun u : ℝ ↦ toAdjacencyFun (fun p ↦ γ p u)) A₀ A₁ where
  source := by
    have h0 : (fun p : V × V ↦ γ p 0) = ofAdjacencyFun A₀ :=
      funext fun p ↦ (hγ p).source
    rw [h0, toAdjacencyFun_ofAdjacencyFun]
  target := by
    have h1 : (fun p : V × V ↦ γ p 1) = ofAdjacencyFun A₁ :=
      funext fun p ↦ (hγ p).target
    rw [h1, toAdjacencyFun_ofAdjacencyFun]
  dist_eq s hs t ht := by
    rw [dist_adjacencyFun_eq, dist_adjacencyFun_eq]
    have hsum :
        (∑ p : V × V, dist (γ p s) (γ p t) ^ 2) =
          |s - t| ^ 2 *
            ∑ p : V × V, dist (ofAdjacencyFun A₀ p) (ofAdjacencyFun A₁ p) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [(hγ p).dist_eq s hs t ht, mul_pow]
    rw [ofAdjacencyFun_toAdjacencyFun, ofAdjacencyFun_toAdjacencyFun, hsum,
      Real.sqrt_mul (sq_nonneg |s - t|), Real.sqrt_sq (abs_nonneg (s - t))]

/-- If `(X, d)` is a geodesic metric space, then the space `AdjacencyFun V X` of `X`-attributed
graphs over a finite node set `V` is also a geodesic metric space. -/
theorem isGeodesicSpace_adjacencyFun {V X : Type*} [Fintype V] [PseudoMetricSpace X]
    [TauCeti.IsGeodesicSpace X] : TauCeti.IsGeodesicSpace (AdjacencyFun V X) where
  exists_isGeodesicSegment A₀ A₁ := by
    have hseg :
        ∀ p : V × V, ∃ γ : ℝ → X,
          TauCeti.IsGeodesicSegment γ (ofAdjacencyFun A₀ p) (ofAdjacencyFun A₁ p) :=
      fun p ↦ TauCeti.IsGeodesicSpace.exists_isGeodesicSegment
        (ofAdjacencyFun A₀ p) (ofAdjacencyFun A₁ p)
    choose γ hγ using hseg
    refine ⟨fun u ↦ toAdjacencyFun (fun p ↦ γ p u), ?_⟩
    exact isGeodesicSegment_adjacencyFun hγ

/-- Scoped geodesic space instance on `AdjacencyFun V X`, avoiding an orphan global instance on
`PiLp`. -/
scoped instance instIsGeodesicSpaceAdjacencyFun {V X : Type*} [Fintype V] [PseudoMetricSpace X]
    [TauCeti.IsGeodesicSpace X] : TauCeti.IsGeodesicSpace (AdjacencyFun V X) :=
  isGeodesicSpace_adjacencyFun

/-! ### Section 2.1: Edge-attributed graph matching distance -/

/-- The edge matching distortion objective under a node bijection `σ : V₀ ≃ V₁`:
`(∑_{j ∈ V₀} ∑_{i ∈ V₀} d(A₀(i, j), A₁(σ(i), σ(j)))²)^{1/2}`. -/
noncomputable def edgeMatchCost {V₀ V₁ X : Type*} [Fintype V₀] [PseudoMetricSpace X]
    (A₀ : V₀ × V₀ → X) (A₁ : V₁ × V₁ → X) (σ : V₀ ≃ V₁) : ℝ :=
  Real.sqrt (∑ j : V₀, ∑ i : V₀, dist (A₀ (i, j)) (A₁ (σ i, σ j)) ^ 2)

theorem edgeMatchCost_def {V₀ V₁ X : Type*} [Fintype V₀] [PseudoMetricSpace X]
    (A₀ : V₀ × V₀ → X) (A₁ : V₁ × V₁ → X) (σ : V₀ ≃ V₁) :
    edgeMatchCost A₀ A₁ σ =
      Real.sqrt (∑ j : V₀, ∑ i : V₀, dist (A₀ (i, j)) (A₁ (σ i, σ j)) ^ 2) := by
  rfl

/-- The edge matching cost under `σ : V₀ ≃ V₁` equals the `AdjacencyFun V₀ X` product distance
between `A₀` and the pulled-back adjacency function `(i, j) ↦ A₁(σ i, σ j)`. -/
theorem edgeMatchCost_eq_dist_adjacencyFun {V₀ V₁ X : Type*} [Fintype V₀] [PseudoMetricSpace X]
    (A₀ : V₀ × V₀ → X) (A₁ : V₁ × V₁ → X) (σ : V₀ ≃ V₁) :
    edgeMatchCost A₀ A₁ σ =
      dist (toAdjacencyFun A₀) (toAdjacencyFun (fun p : V₀ × V₀ ↦ A₁ (σ p.1, σ p.2))) := by
  rw [edgeMatchCost_def, dist_adjacencyFun_eq, Fintype.sum_prod_type_right]
  simp only [ofAdjacencyFun_toAdjacencyFun_apply]

theorem edgeMatchCost_nonneg {V₀ V₁ X : Type*} [Fintype V₀] [PseudoMetricSpace X]
    (A₀ : V₀ × V₀ → X) (A₁ : V₁ × V₁ → X) (σ : V₀ ≃ V₁) :
    0 ≤ edgeMatchCost A₀ A₁ σ :=
  Real.sqrt_nonneg _

theorem edgeMatchCost_sq {V₀ V₁ X : Type*} [Fintype V₀] [PseudoMetricSpace X]
    (A₀ : V₀ × V₀ → X) (A₁ : V₁ × V₁ → X) (σ : V₀ ≃ V₁) :
    edgeMatchCost A₀ A₁ σ ^ 2 =
      ∑ j : V₀, ∑ i : V₀, dist (A₀ (i, j)) (A₁ (σ i, σ j)) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

@[simp]
theorem edgeMatchCost_refl {V X : Type*} [Fintype V] [PseudoMetricSpace X]
    (A : V × V → X) :
    edgeMatchCost A A (Equiv.refl V) = 0 := by
  simp [edgeMatchCost_def]

theorem edgeMatchCost_symm {V₀ V₁ X : Type*} [Fintype V₀] [Fintype V₁] [PseudoMetricSpace X]
    (A₀ : V₀ × V₀ → X) (A₁ : V₁ × V₁ → X) (σ : V₀ ≃ V₁) :
    edgeMatchCost A₁ A₀ σ.symm = edgeMatchCost A₀ A₁ σ := by
  rw [edgeMatchCost_def, edgeMatchCost_def]
  congr 1
  rw [← σ.sum_comp]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← σ.sum_comp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [σ.symm_apply_apply, σ.symm_apply_apply, dist_comm]

theorem edgeMatchCost_triangle {V₀ V₁ V₂ X : Type*} [Fintype V₀] [Fintype V₁]
    [PseudoMetricSpace X] (A₀ : V₀ × V₀ → X) (A₁ : V₁ × V₁ → X) (A₂ : V₂ × V₂ → X)
    (σ₀₁ : V₀ ≃ V₁) (σ₁₂ : V₁ ≃ V₂) :
    edgeMatchCost A₀ A₂ (σ₀₁.trans σ₁₂) ≤
      edgeMatchCost A₀ A₁ σ₀₁ + edgeMatchCost A₁ A₂ σ₁₂ := by
  have h₁₂ :
      edgeMatchCost A₁ A₂ σ₁₂ =
        dist (toAdjacencyFun (fun p : V₀ × V₀ ↦ A₁ (σ₀₁ p.1, σ₀₁ p.2)))
          (toAdjacencyFun (fun p : V₀ × V₀ ↦ A₂ (σ₁₂ (σ₀₁ p.1), σ₁₂ (σ₀₁ p.2)))) := by
    rw [edgeMatchCost_def, dist_adjacencyFun_eq, Fintype.sum_prod_type_right]
    simp only [ofAdjacencyFun_toAdjacencyFun_apply]
    congr 1
    rw [← σ₀₁.sum_comp]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← σ₀₁.sum_comp]
  rw [edgeMatchCost_eq_dist_adjacencyFun, edgeMatchCost_eq_dist_adjacencyFun, h₁₂]
  exact dist_triangle _ _ _

/-- The edge-only graph matching distance between two `X`-attributed graphs
`A₀, A₁ : V × V → X` over a finite node set `V`, defined as the minimum of
`edgeMatchCost A₀ A₁ σ` over all permutations `σ : Equiv.Perm V`. -/
noncomputable def edgeGraphMatchDist {V X : Type*} [Fintype V] [DecidableEq V]
    [PseudoMetricSpace X] (A₀ A₁ : V × V → X) : ℝ :=
  (Finset.univ : Finset (Equiv.Perm V)).inf' Finset.univ_nonempty (edgeMatchCost A₀ A₁)

theorem edgeGraphMatchDist_def {V X : Type*} [Fintype V] [DecidableEq V]
    [PseudoMetricSpace X] (A₀ A₁ : V × V → X) :
    edgeGraphMatchDist A₀ A₁ =
      (Finset.univ : Finset (Equiv.Perm V)).inf' Finset.univ_nonempty (edgeMatchCost A₀ A₁) := by
  rfl

theorem exists_perm_edgeGraphMatchDist_eq {V X : Type*} [Fintype V] [DecidableEq V]
    [PseudoMetricSpace X] (A₀ A₁ : V × V → X) :
    ∃ σ : Equiv.Perm V, edgeGraphMatchDist A₀ A₁ = edgeMatchCost A₀ A₁ σ := by
  obtain ⟨σ, -, hσ⟩ :=
    Finset.exists_mem_eq_inf' Finset.univ_nonempty (edgeMatchCost A₀ A₁)
  exact ⟨σ, hσ⟩

theorem edgeGraphMatchDist_le_edgeMatchCost {V X : Type*} [Fintype V] [DecidableEq V]
    [PseudoMetricSpace X] (A₀ A₁ : V × V → X) (σ : Equiv.Perm V) :
    edgeGraphMatchDist A₀ A₁ ≤ edgeMatchCost A₀ A₁ σ :=
  Finset.inf'_le (edgeMatchCost A₀ A₁) (Finset.mem_univ σ)

theorem edgeGraphMatchDist_nonneg {V X : Type*} [Fintype V] [DecidableEq V]
    [PseudoMetricSpace X] (A₀ A₁ : V × V → X) :
    0 ≤ edgeGraphMatchDist A₀ A₁ := by
  obtain ⟨σ, hσ⟩ := exists_perm_edgeGraphMatchDist_eq A₀ A₁
  rw [hσ]
  exact edgeMatchCost_nonneg A₀ A₁ σ

@[simp]
theorem edgeGraphMatchDist_self {V X : Type*} [Fintype V] [DecidableEq V]
    [PseudoMetricSpace X] (A : V × V → X) :
    edgeGraphMatchDist A A = 0 := by
  refine le_antisymm ?_ (edgeGraphMatchDist_nonneg A A)
  calc
    edgeGraphMatchDist A A ≤ edgeMatchCost A A (Equiv.refl V) :=
      edgeGraphMatchDist_le_edgeMatchCost A A (Equiv.refl V)
    _ = 0 := edgeMatchCost_refl A

theorem edgeGraphMatchDist_comm {V X : Type*} [Fintype V] [DecidableEq V]
    [PseudoMetricSpace X] (A₀ A₁ : V × V → X) :
    edgeGraphMatchDist A₀ A₁ = edgeGraphMatchDist A₁ A₀ := by
  have hle : ∀ B₀ B₁ : V × V → X, edgeGraphMatchDist B₀ B₁ ≤ edgeGraphMatchDist B₁ B₀ := by
    intro B₀ B₁
    obtain ⟨σ, hσ⟩ := exists_perm_edgeGraphMatchDist_eq B₁ B₀
    rw [hσ, ← edgeMatchCost_symm B₁ B₀ σ]
    exact edgeGraphMatchDist_le_edgeMatchCost B₀ B₁ σ.symm
  exact le_antisymm (hle A₀ A₁) (hle A₁ A₀)

theorem edgeGraphMatchDist_triangle {V X : Type*} [Fintype V] [DecidableEq V]
    [PseudoMetricSpace X] (A₀ A₁ A₂ : V × V → X) :
    edgeGraphMatchDist A₀ A₂ ≤ edgeGraphMatchDist A₀ A₁ + edgeGraphMatchDist A₁ A₂ := by
  obtain ⟨σ₀₁, h₀₁⟩ := exists_perm_edgeGraphMatchDist_eq A₀ A₁
  obtain ⟨σ₁₂, h₁₂⟩ := exists_perm_edgeGraphMatchDist_eq A₁ A₂
  rw [h₀₁, h₁₂]
  exact (edgeGraphMatchDist_le_edgeMatchCost A₀ A₂ (σ₀₁.trans σ₁₂)).trans
    (edgeMatchCost_triangle A₀ A₁ A₂ σ₀₁ σ₁₂)

@[simp]
theorem edgeGraphMatchDist_perm_right {V X : Type*} [Fintype V] [DecidableEq V]
    [PseudoMetricSpace X] (A₀ A₁ : V × V → X) (τ : Equiv.Perm V) :
    edgeGraphMatchDist A₀ (fun p : V × V ↦ A₁ (τ p.1, τ p.2)) =
      edgeGraphMatchDist A₀ A₁ := by
  refine le_antisymm ?_ ?_
  · obtain ⟨σ, hσ⟩ := exists_perm_edgeGraphMatchDist_eq A₀ A₁
    rw [hσ]
    have hcost :
        edgeMatchCost A₀ (fun p : V × V ↦ A₁ (τ p.1, τ p.2)) (σ.trans τ.symm) =
          edgeMatchCost A₀ A₁ σ := by
      simp [edgeMatchCost_def]
    rw [← hcost]
    exact edgeGraphMatchDist_le_edgeMatchCost _ _ (σ.trans τ.symm)
  · obtain ⟨σ, hσ⟩ :=
      exists_perm_edgeGraphMatchDist_eq A₀ (fun p : V × V ↦ A₁ (τ p.1, τ p.2))
    rw [hσ]
    have hcost :
        edgeMatchCost A₀ (fun p : V × V ↦ A₁ (τ p.1, τ p.2)) σ =
          edgeMatchCost A₀ A₁ (σ.trans τ) := by
      simp [edgeMatchCost_def]
    rw [hcost]
    exact edgeGraphMatchDist_le_edgeMatchCost A₀ A₁ (σ.trans τ)

/-! ### Section 2.1: Node-attributed graph matching distance `d_graph` -/

/-- The node-attributed graph matching cost under a bijection `σ : V₀ ≃ V₁`:
`(λ ∑_{j, i} d(A₀(i, j), A₁(σ(i), σ(j)))² + (1 - λ) ∑_i D(F₀(i), F₁(σ(i)))²)^{1/2}`. -/
noncomputable def graphMatchCost {V₀ V₁ X Y : Type*} [Fintype V₀] [PseudoMetricSpace X]
    (lam : ℝ) (D : Y → Y → ℝ)
    (G₀ : NodeAttributedGraph V₀ X Y) (G₁ : NodeAttributedGraph V₁ X Y) (σ : V₀ ≃ V₁) : ℝ :=
  Real.sqrt
    (lam * ∑ j : V₀, ∑ i : V₀, dist (G₀.adj (i, j)) (G₁.adj (σ i, σ j)) ^ 2 +
      (1 - lam) * ∑ i : V₀, D (G₀.nodeFeat i) (G₁.nodeFeat (σ i)) ^ 2)

theorem graphMatchCost_def {V₀ V₁ X Y : Type*} [Fintype V₀] [PseudoMetricSpace X]
    (lam : ℝ) (D : Y → Y → ℝ)
    (G₀ : NodeAttributedGraph V₀ X Y) (G₁ : NodeAttributedGraph V₁ X Y) (σ : V₀ ≃ V₁) :
    graphMatchCost lam D G₀ G₁ σ =
      Real.sqrt
        (lam * ∑ j : V₀, ∑ i : V₀, dist (G₀.adj (i, j)) (G₁.adj (σ i, σ j)) ^ 2 +
          (1 - lam) * ∑ i : V₀, D (G₀.nodeFeat i) (G₁.nodeFeat (σ i)) ^ 2) := by
  rfl

theorem graphMatchCost_nonneg {V₀ V₁ X Y : Type*} [Fintype V₀] [PseudoMetricSpace X]
    (lam : ℝ) (D : Y → Y → ℝ)
    (G₀ : NodeAttributedGraph V₀ X Y) (G₁ : NodeAttributedGraph V₁ X Y) (σ : V₀ ≃ V₁) :
    0 ≤ graphMatchCost lam D G₀ G₁ σ :=
  Real.sqrt_nonneg _

@[simp]
theorem graphMatchCost_one_eq_edgeMatchCost {V₀ V₁ X Y : Type*} [Fintype V₀]
    [PseudoMetricSpace X] (D : Y → Y → ℝ)
    (G₀ : NodeAttributedGraph V₀ X Y) (G₁ : NodeAttributedGraph V₁ X Y) (σ : V₀ ≃ V₁) :
    graphMatchCost 1 D G₀ G₁ σ = edgeMatchCost G₀.adj G₁.adj σ := by
  simp [graphMatchCost_def, edgeMatchCost_def]

@[simp]
theorem graphMatchCost_refl {V X Y : Type*} [Fintype V] [PseudoMetricSpace X]
    (lam : ℝ) (D : Y → Y → ℝ) (hD : ∀ y : Y, D y y = 0)
    (G : NodeAttributedGraph V X Y) :
    graphMatchCost lam D G G (Equiv.refl V) = 0 := by
  have hnode : ∀ i : V, D (G.nodeFeat i) (G.nodeFeat i) = 0 := fun i ↦ hD (G.nodeFeat i)
  simp [graphMatchCost_def, hnode]

theorem graphMatchCost_symm {V₀ V₁ X Y : Type*} [Fintype V₀] [Fintype V₁]
    [PseudoMetricSpace X] (lam : ℝ) (D : Y → Y → ℝ) (hDsym : ∀ y₁ y₂ : Y, D y₁ y₂ = D y₂ y₁)
    (G₀ : NodeAttributedGraph V₀ X Y) (G₁ : NodeAttributedGraph V₁ X Y) (σ : V₀ ≃ V₁) :
    graphMatchCost lam D G₁ G₀ σ.symm = graphMatchCost lam D G₀ G₁ σ := by
  rw [graphMatchCost_def, graphMatchCost_def]
  congr 1
  congr 1
  · congr 1
    rw [← σ.sum_comp]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← σ.sum_comp]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [σ.symm_apply_apply, σ.symm_apply_apply, dist_comm]
  · congr 1
    rw [← σ.sum_comp]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [σ.symm_apply_apply, hDsym]

private theorem sqrt_weighted_add_le {lam A₀ A₁ A₂ B₀ B₁ B₂ : ℝ}
    (hlam : lam ∈ Icc (0 : ℝ) 1)
    (hA₀ : 0 ≤ A₀) (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) (hA : A₂ ≤ A₀ + A₁)
    (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) (hB : B₂ ≤ B₀ + B₁) :
    Real.sqrt (lam * A₂ ^ 2 + (1 - lam) * B₂ ^ 2) ≤
      Real.sqrt (lam * A₀ ^ 2 + (1 - lam) * B₀ ^ 2) +
        Real.sqrt (lam * A₁ ^ 2 + (1 - lam) * B₁ ^ 2) := by
  have hlam0 : 0 ≤ lam := hlam.1
  have hlam1 : 0 ≤ 1 - lam := sub_nonneg.mpr hlam.2
  have hU₀ : 0 ≤ lam * A₀ ^ 2 + (1 - lam) * B₀ ^ 2 :=
    add_nonneg (mul_nonneg hlam0 (sq_nonneg _)) (mul_nonneg hlam1 (sq_nonneg _))
  have hU₁ : 0 ≤ lam * A₁ ^ 2 + (1 - lam) * B₁ ^ 2 :=
    add_nonneg (mul_nonneg hlam0 (sq_nonneg _)) (mul_nonneg hlam1 (sq_nonneg _))
  have hA_sq : A₂ ^ 2 ≤ (A₀ + A₁) ^ 2 := by nlinarith
  have hB_sq : B₂ ^ 2 ≤ (B₀ + B₁) ^ 2 := by nlinarith
  have hcs_sq :
      (lam * A₀ * A₁ + (1 - lam) * B₀ * B₁) ^ 2 ≤
        (lam * A₀ ^ 2 + (1 - lam) * B₀ ^ 2) * (lam * A₁ ^ 2 + (1 - lam) * B₁ ^ 2) := by
    nlinarith [mul_nonneg (mul_nonneg hlam0 hlam1) (sq_nonneg (A₀ * B₁ - B₀ * A₁))]
  have hcs :
      lam * A₀ * A₁ + (1 - lam) * B₀ * B₁ ≤
        Real.sqrt (lam * A₀ ^ 2 + (1 - lam) * B₀ ^ 2) *
          Real.sqrt (lam * A₁ ^ 2 + (1 - lam) * B₁ ^ 2) := by
    rw [← Real.sqrt_mul hU₀]
    exact Real.le_sqrt_of_sq_le hcs_sq
  have htot :
      lam * A₂ ^ 2 + (1 - lam) * B₂ ^ 2 ≤
        (Real.sqrt (lam * A₀ ^ 2 + (1 - lam) * B₀ ^ 2) +
          Real.sqrt (lam * A₁ ^ 2 + (1 - lam) * B₁ ^ 2)) ^ 2 := by
    have hsq0 : Real.sqrt (lam * A₀ ^ 2 + (1 - lam) * B₀ ^ 2) ^ 2 =
        lam * A₀ ^ 2 + (1 - lam) * B₀ ^ 2 := Real.sq_sqrt hU₀
    have hsq1 : Real.sqrt (lam * A₁ ^ 2 + (1 - lam) * B₁ ^ 2) ^ 2 =
        lam * A₁ ^ 2 + (1 - lam) * B₁ ^ 2 := Real.sq_sqrt hU₁
    nlinarith [mul_le_mul_of_nonneg_left hA_sq hlam0, mul_le_mul_of_nonneg_left hB_sq hlam1]
  exact Real.sqrt_le_iff.mpr ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), htot⟩

theorem graphMatchCost_triangle {V₀ V₁ V₂ X Y : Type*} [Fintype V₀] [Fintype V₁]
    [PseudoMetricSpace X] {lam : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1) {D : Y → Y → ℝ}
    (hD_nonneg : ∀ y₁ y₂ : Y, 0 ≤ D y₁ y₂)
    (hD_tri : ∀ y₁ y₂ y₃ : Y, D y₁ y₃ ≤ D y₁ y₂ + D y₂ y₃)
    (G₀ : NodeAttributedGraph V₀ X Y) (G₁ : NodeAttributedGraph V₁ X Y)
    (G₂ : NodeAttributedGraph V₂ X Y) (σ₀₁ : V₀ ≃ V₁) (σ₁₂ : V₁ ≃ V₂) :
    graphMatchCost lam D G₀ G₂ (σ₀₁.trans σ₁₂) ≤
      graphMatchCost lam D G₀ G₁ σ₀₁ + graphMatchCost lam D G₁ G₂ σ₁₂ := by
  let u : PiLp 2 (fun _ : V₀ ↦ ℝ) :=
    WithLp.toLp 2 (fun i : V₀ ↦ D (G₀.nodeFeat i) (G₁.nodeFeat (σ₀₁ i)))
  let v : PiLp 2 (fun _ : V₀ ↦ ℝ) :=
    WithLp.toLp 2 (fun i : V₀ ↦ D (G₁.nodeFeat (σ₀₁ i)) (G₂.nodeFeat (σ₁₂ (σ₀₁ i))))
  let w : PiLp 2 (fun _ : V₀ ↦ ℝ) :=
    WithLp.toLp 2 (fun i : V₀ ↦ D (G₀.nodeFeat i) (G₂.nodeFeat (σ₁₂ (σ₀₁ i))))
  have hu_sq : ‖u‖ ^ 2 = ∑ i : V₀, D (G₀.nodeFeat i) (G₁.nodeFeat (σ₀₁ i)) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp [u]
  have hv_sq : ‖v‖ ^ 2 = ∑ j : V₁, D (G₁.nodeFeat j) (G₂.nodeFeat (σ₁₂ j)) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, ← σ₀₁.sum_comp]
    simp [v]
  have hw_sq :
      ‖w‖ ^ 2 = ∑ i : V₀, D (G₀.nodeFeat i) (G₂.nodeFeat ((σ₀₁.trans σ₁₂) i)) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp [w]
  have hw_le_uv : ‖w‖ ≤ ‖u‖ + ‖v‖ := by
    have hsum_le : ‖w‖ ^ 2 ≤ ‖u + v‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      simp only [w, u, v, WithLp.ofLp_add, Pi.add_apply, Real.norm_eq_abs]
      have h0 : 0 ≤ D (G₀.nodeFeat i) (G₂.nodeFeat (σ₁₂ (σ₀₁ i))) := hD_nonneg _ _
      have h1 :
          D (G₀.nodeFeat i) (G₂.nodeFeat (σ₁₂ (σ₀₁ i))) ≤
            D (G₀.nodeFeat i) (G₁.nodeFeat (σ₀₁ i)) +
              D (G₁.nodeFeat (σ₀₁ i)) (G₂.nodeFeat (σ₁₂ (σ₀₁ i))) :=
        hD_tri _ _ _
      rw [sq_abs, sq_abs]
      nlinarith
    have hnorm_le : ‖w‖ ≤ ‖u + v‖ := by
      rw [← Real.sqrt_sq (norm_nonneg w), ← Real.sqrt_sq (norm_nonneg (u + v))]
      exact Real.sqrt_le_sqrt hsum_le
    exact hnorm_le.trans (norm_add_le u v)
  have hcost₀₁ :
      graphMatchCost lam D G₀ G₁ σ₀₁ =
        Real.sqrt (lam * edgeMatchCost G₀.adj G₁.adj σ₀₁ ^ 2 + (1 - lam) * ‖u‖ ^ 2) := by
    rw [graphMatchCost_def, edgeMatchCost_sq, hu_sq]
  have hcost₁₂ :
      graphMatchCost lam D G₁ G₂ σ₁₂ =
        Real.sqrt (lam * edgeMatchCost G₁.adj G₂.adj σ₁₂ ^ 2 + (1 - lam) * ‖v‖ ^ 2) := by
    rw [graphMatchCost_def, edgeMatchCost_sq, hv_sq]
  have hcost₀₂ :
      graphMatchCost lam D G₀ G₂ (σ₀₁.trans σ₁₂) =
        Real.sqrt
          (lam * edgeMatchCost G₀.adj G₂.adj (σ₀₁.trans σ₁₂) ^ 2 + (1 - lam) * ‖w‖ ^ 2) := by
    rw [graphMatchCost_def, edgeMatchCost_sq, hw_sq]
  rw [hcost₀₂, hcost₀₁, hcost₁₂]
  exact sqrt_weighted_add_le hlam
    (edgeMatchCost_nonneg _ _ _) (edgeMatchCost_nonneg _ _ _) (edgeMatchCost_nonneg _ _ _)
    (edgeMatchCost_triangle G₀.adj G₁.adj G₂.adj σ₀₁ σ₁₂)
    (norm_nonneg u) (norm_nonneg v) (norm_nonneg w) hw_le_uv

/-- The node-attributed graph matching distance `d_graph(G⁰, G¹)` between two node-attributed
graphs over a finite node set `V`, minimizing `graphMatchCost lam D G₀ G₁ σ` over
`σ : Equiv.Perm V`. -/
noncomputable def dGraph {V X Y : Type*} [Fintype V] [DecidableEq V] [PseudoMetricSpace X]
    (lam : ℝ) (D : Y → Y → ℝ)
    (G₀ G₁ : NodeAttributedGraph V X Y) : ℝ :=
  (Finset.univ : Finset (Equiv.Perm V)).inf' Finset.univ_nonempty (graphMatchCost lam D G₀ G₁)

theorem dGraph_def {V X Y : Type*} [Fintype V] [DecidableEq V] [PseudoMetricSpace X]
    (lam : ℝ) (D : Y → Y → ℝ)
    (G₀ G₁ : NodeAttributedGraph V X Y) :
    dGraph lam D G₀ G₁ =
      (Finset.univ : Finset (Equiv.Perm V)).inf' Finset.univ_nonempty
        (graphMatchCost lam D G₀ G₁) := by
  rfl

theorem exists_perm_dGraph_eq {V X Y : Type*} [Fintype V] [DecidableEq V] [PseudoMetricSpace X]
    (lam : ℝ) (D : Y → Y → ℝ) (G₀ G₁ : NodeAttributedGraph V X Y) :
    ∃ σ : Equiv.Perm V, dGraph lam D G₀ G₁ = graphMatchCost lam D G₀ G₁ σ := by
  obtain ⟨σ, -, hσ⟩ :=
    Finset.exists_mem_eq_inf' Finset.univ_nonempty (graphMatchCost lam D G₀ G₁)
  exact ⟨σ, hσ⟩

theorem dGraph_le_graphMatchCost {V X Y : Type*} [Fintype V] [DecidableEq V]
    [PseudoMetricSpace X] (lam : ℝ) (D : Y → Y → ℝ)
    (G₀ G₁ : NodeAttributedGraph V X Y) (σ : Equiv.Perm V) :
    dGraph lam D G₀ G₁ ≤ graphMatchCost lam D G₀ G₁ σ :=
  Finset.inf'_le (graphMatchCost lam D G₀ G₁) (Finset.mem_univ σ)

@[simp]
theorem dGraph_one_eq_edgeGraphMatchDist {V X Y : Type*} [Fintype V] [DecidableEq V]
    [PseudoMetricSpace X] (D : Y → Y → ℝ) (G₀ G₁ : NodeAttributedGraph V X Y) :
    dGraph 1 D G₀ G₁ = edgeGraphMatchDist G₀.adj G₁.adj := by
  rw [dGraph_def, edgeGraphMatchDist_def]
  congr 1
  ext σ
  exact graphMatchCost_one_eq_edgeMatchCost D G₀ G₁ σ

theorem dGraph_nonneg {V X Y : Type*} [Fintype V] [DecidableEq V] [PseudoMetricSpace X]
    (lam : ℝ) (D : Y → Y → ℝ) (G₀ G₁ : NodeAttributedGraph V X Y) :
    0 ≤ dGraph lam D G₀ G₁ := by
  obtain ⟨σ, hσ⟩ := exists_perm_dGraph_eq lam D G₀ G₁
  rw [hσ]
  exact graphMatchCost_nonneg lam D G₀ G₁ σ

@[simp]
theorem dGraph_self {V X Y : Type*} [Fintype V] [DecidableEq V] [PseudoMetricSpace X]
    (lam : ℝ) (D : Y → Y → ℝ) (hD : ∀ y : Y, D y y = 0)
    (G : NodeAttributedGraph V X Y) :
    dGraph lam D G G = 0 := by
  refine le_antisymm ?_ (dGraph_nonneg lam D G G)
  calc
    dGraph lam D G G ≤ graphMatchCost lam D G G (Equiv.refl V) :=
      dGraph_le_graphMatchCost lam D G G (Equiv.refl V)
    _ = 0 := graphMatchCost_refl lam D hD G

theorem dGraph_comm {V X Y : Type*} [Fintype V] [DecidableEq V] [PseudoMetricSpace X]
    (lam : ℝ) (D : Y → Y → ℝ) (hDsym : ∀ y₁ y₂ : Y, D y₁ y₂ = D y₂ y₁)
    (G₀ G₁ : NodeAttributedGraph V X Y) :
    dGraph lam D G₀ G₁ = dGraph lam D G₁ G₀ := by
  have hle :
      ∀ H₀ H₁ : NodeAttributedGraph V X Y, dGraph lam D H₀ H₁ ≤ dGraph lam D H₁ H₀ := by
    intro H₀ H₁
    obtain ⟨σ, hσ⟩ := exists_perm_dGraph_eq lam D H₁ H₀
    rw [hσ, ← graphMatchCost_symm lam D hDsym H₁ H₀ σ]
    exact dGraph_le_graphMatchCost lam D H₀ H₁ σ.symm
  exact le_antisymm (hle G₀ G₁) (hle G₁ G₀)

theorem dGraph_triangle {V X Y : Type*} [Fintype V] [DecidableEq V] [PseudoMetricSpace X]
    {lam : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1) {D : Y → Y → ℝ}
    (hD_nonneg : ∀ y₁ y₂ : Y, 0 ≤ D y₁ y₂)
    (hD_tri : ∀ y₁ y₂ y₃ : Y, D y₁ y₃ ≤ D y₁ y₂ + D y₂ y₃)
    (G₀ G₁ G₂ : NodeAttributedGraph V X Y) :
    dGraph lam D G₀ G₂ ≤ dGraph lam D G₀ G₁ + dGraph lam D G₁ G₂ := by
  obtain ⟨σ₀₁, h₀₁⟩ := exists_perm_dGraph_eq lam D G₀ G₁
  obtain ⟨σ₁₂, h₁₂⟩ := exists_perm_dGraph_eq lam D G₁ G₂
  rw [h₀₁, h₁₂]
  exact (dGraph_le_graphMatchCost lam D G₀ G₂ (σ₀₁.trans σ₁₂)).trans
    (graphMatchCost_triangle hlam hD_nonneg hD_tri G₀ G₁ G₂ σ₀₁ σ₁₂)

/-! ### Section 2.2: SRVF representation, reparameterization group `Γ`, and `d_SRV` -/

/-- The point-wise Square-Root Velocity Function map `v ↦ v / √‖v‖` on `ℝ²`, reusing
`InnerProductGeometry.srvVector`. -/
noncomputable abbrev srvfFromVelocity (v : PlanarPoint) : PlanarPoint :=
  InnerProductGeometry.srvVector v

/-- The Square-Root Velocity Function `q(t) = β'(t) / √‖β'(t)‖` of a parameterized plane curve
`β : ℝ → ℝ²`, reusing `InnerProductGeometry.srvCurve`. -/
noncomputable abbrev srvf (β : ℝ → PlanarPoint) (t : ℝ) : PlanarPoint :=
  InnerProductGeometry.srvCurve β t

/-- At every parameter `t`, the squared norm `‖q(t)‖²` of the SRVF `q = srvf β` equals the
instantaneous curve speed `‖β'(t)‖`. -/
theorem norm_srvf_sq (β : ℝ → PlanarPoint) (t : ℝ) :
    ‖srvf β t‖ ^ 2 = ‖deriv β t‖ :=
  InnerProductGeometry.norm_srvCurve_sq β t

/-- Rigid-translation invariance of the SRVF representation: `srvf (β + z) = srvf β` for any
constant translation vector `z ∈ ℝ²`. -/
theorem srvf_add_const (β : ℝ → PlanarPoint) (z : PlanarPoint) :
    srvf (fun t ↦ β t + z) = srvf β :=
  InnerProductGeometry.srvCurve_add_const β z

/-- The right action `(q, γ) ↦ (q ∘ γ) √(γ')` of a reparameterization `γ : ℝ → ℝ` on an SRVF
`q : ℝ → ℝ²`. -/
noncomputable def srvfAction (q : ℝ → PlanarPoint) (γ : ℝ → ℝ) (t : ℝ) : PlanarPoint :=
  Real.sqrt (deriv γ t) • q (γ t)

theorem srvfAction_def (q : ℝ → PlanarPoint) (γ : ℝ → ℝ) (t : ℝ) :
    srvfAction q γ t = Real.sqrt (deriv γ t) • q (γ t) := by
  rfl

@[simp]
theorem srvfAction_zero (γ : ℝ → ℝ) (t : ℝ) :
    srvfAction 0 γ t = 0 := by
  simp [srvfAction_def]

@[simp]
theorem srvfAction_id (q : ℝ → PlanarPoint) (t : ℝ) :
    srvfAction q id t = q t := by
  simp [srvfAction_def]

/-- Reparameterization equivariance of the SRVF map: for any curve `β : ℝ → ℝ²` differentiable
at `γ(t)` and orientation-preserving reparameterization `γ : ℝ → ℝ` differentiable at `t` with
`0 ≤ γ'(t)`, `srvf (β ∘ γ) t = srvfAction (srvf β) γ t`. -/
theorem srvf_comp_eq_srvfAction {β : ℝ → PlanarPoint} {γ : ℝ → ℝ} {t : ℝ}
    (hβ : DifferentiableAt ℝ β (γ t)) (hγ : DifferentiableAt ℝ γ t)
    (hγ' : 0 ≤ deriv γ t) :
    srvf (β ∘ γ) t = srvfAction (srvf β) γ t :=
  InnerProductGeometry.srvCurve_comp hβ hγ hγ'

/-- An orientation-preserving smooth diffeomorphism `γ : [0, 1] → [0, 1]` fixing `0` and `1`,
representing an element of the reparameterization group `Γ`. -/
structure UnitIntervalDiffeo where
  /-- Forward reparameterization map `γ : ℝ → ℝ`, read on `[0, 1]`. -/
  toFun : ℝ → ℝ
  /-- Inverse reparameterization map `γ⁻¹ : ℝ → ℝ`, read on `[0, 1]`. -/
  invFun : ℝ → ℝ
  /-- Smoothness of `toFun` on an open neighborhood of every point in `[0, 1]`. -/
  contDiffAt_toFun : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ⊤ toFun t
  /-- Smoothness of `invFun` on an open neighborhood of every point in `[0, 1]`. -/
  contDiffAt_invFun : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ⊤ invFun t
  /-- Strict positivity of `γ'` on `[0, 1]`. -/
  deriv_toFun_pos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < deriv toFun t
  /-- Strict positivity of `(γ⁻¹)'` on `[0, 1]`. -/
  deriv_invFun_pos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < deriv invFun t
  /-- Endpoint condition `γ(0) = 0`. -/
  map_zero : toFun 0 = 0
  /-- Endpoint condition `γ(1) = 1`. -/
  map_one : toFun 1 = 1
  /-- Inverse endpoint condition `γ⁻¹(0) = 0`. -/
  invFun_zero : invFun 0 = 0
  /-- Inverse endpoint condition `γ⁻¹(1) = 1`. -/
  invFun_one : invFun 1 = 1
  /-- Left inverse identity `γ⁻¹(γ(t)) = t` on `[0, 1]`. -/
  left_inv : ∀ t ∈ Icc (0 : ℝ) 1, invFun (toFun t) = t
  /-- Right inverse identity `γ(γ⁻¹(t)) = t` on `[0, 1]`. -/
  right_inv : ∀ t ∈ Icc (0 : ℝ) 1, toFun (invFun t) = t

theorem UnitIntervalDiffeo.differentiableAt_toFun (γ : UnitIntervalDiffeo)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : DifferentiableAt ℝ γ.toFun t :=
  (γ.contDiffAt_toFun t ht).differentiableAt (by simp)

theorem UnitIntervalDiffeo.differentiableAt_invFun (γ : UnitIntervalDiffeo)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : DifferentiableAt ℝ γ.invFun t :=
  (γ.contDiffAt_invFun t ht).differentiableAt (by simp)

theorem UnitIntervalDiffeo.continuousOn_toFun (γ : UnitIntervalDiffeo) :
    ContinuousOn γ.toFun (Icc 0 1) :=
  fun t ht ↦ (γ.contDiffAt_toFun t ht).continuousAt.continuousWithinAt

theorem UnitIntervalDiffeo.continuousOn_deriv_toFun (γ : UnitIntervalDiffeo) :
    ContinuousOn (deriv γ.toFun) (Icc 0 1) := by
  intro t ht
  have h1 : ContDiffAt ℝ 1 γ.toFun t := (γ.contDiffAt_toFun t ht).of_le le_top
  exact (h1.derivWithin (m := 0) (by simp)).continuousAt.continuousWithinAt

theorem UnitIntervalDiffeo.strictMonoOn_toFun (γ : UnitIntervalDiffeo) :
    StrictMonoOn γ.toFun (Icc 0 1) :=
  strictMonoOn_of_deriv_pos (convex_Icc 0 1) γ.continuousOn_toFun fun t ht ↦
    γ.deriv_toFun_pos t (interior_subset ht)

theorem UnitIntervalDiffeo.mapsTo_Icc (γ : UnitIntervalDiffeo) :
    MapsTo γ.toFun (Icc 0 1) (Icc 0 1) := by
  intro t ht
  have hmono := γ.strictMonoOn_toFun.monotoneOn
  refine ⟨?_, ?_⟩
  · rw [← γ.map_zero]
    exact hmono (left_mem_Icc.mpr zero_le_one) ht ht.1
  · rw [← γ.map_one]
    exact hmono ht (right_mem_Icc.mpr zero_le_one) ht.2

/-- The identity reparameterization `id ∈ Γ`. -/
def UnitIntervalDiffeo.id : UnitIntervalDiffeo where
  toFun := _root_.id
  invFun := _root_.id
  contDiffAt_toFun _ _ := contDiffAt_id
  contDiffAt_invFun _ _ := contDiffAt_id
  deriv_toFun_pos _ _ := by simp
  deriv_invFun_pos _ _ := by simp
  map_zero := rfl
  map_one := rfl
  invFun_zero := rfl
  invFun_one := rfl
  left_inv _ _ := rfl
  right_inv _ _ := rfl

@[simp]
theorem UnitIntervalDiffeo.id_toFun : UnitIntervalDiffeo.id.toFun = _root_.id := by
  rfl

@[simp]
theorem UnitIntervalDiffeo.id_invFun : UnitIntervalDiffeo.id.invFun = _root_.id := by
  rfl

instance instNonemptyUnitIntervalDiffeo : Nonempty UnitIntervalDiffeo :=
  ⟨UnitIntervalDiffeo.id⟩

/-- The inverse diffeomorphism `γ⁻¹ ∈ Γ`. -/
def UnitIntervalDiffeo.symm (γ : UnitIntervalDiffeo) : UnitIntervalDiffeo where
  toFun := γ.invFun
  invFun := γ.toFun
  contDiffAt_toFun := γ.contDiffAt_invFun
  contDiffAt_invFun := γ.contDiffAt_toFun
  deriv_toFun_pos := γ.deriv_invFun_pos
  deriv_invFun_pos := γ.deriv_toFun_pos
  map_zero := γ.invFun_zero
  map_one := γ.invFun_one
  invFun_zero := γ.map_zero
  invFun_one := γ.map_one
  left_inv := γ.right_inv
  right_inv := γ.left_inv

@[simp]
theorem UnitIntervalDiffeo.symm_toFun (γ : UnitIntervalDiffeo) : γ.symm.toFun = γ.invFun := by
  rfl

@[simp]
theorem UnitIntervalDiffeo.symm_invFun (γ : UnitIntervalDiffeo) : γ.symm.invFun = γ.toFun := by
  rfl

/-- Composition `γ₁ ∘ γ₂ ∈ Γ` of two orientation-preserving diffeomorphisms of `[0, 1]`. -/
def UnitIntervalDiffeo.comp (γ₁ γ₂ : UnitIntervalDiffeo) : UnitIntervalDiffeo where
  toFun := γ₁.toFun ∘ γ₂.toFun
  invFun := γ₂.invFun ∘ γ₁.invFun
  contDiffAt_toFun t ht :=
    (γ₁.contDiffAt_toFun (γ₂.toFun t) (γ₂.mapsTo_Icc ht)).comp t (γ₂.contDiffAt_toFun t ht)
  contDiffAt_invFun t ht :=
    (γ₂.contDiffAt_invFun (γ₁.invFun t) (γ₁.symm.mapsTo_Icc ht)).comp t
      (γ₁.contDiffAt_invFun t ht)
  deriv_toFun_pos t ht := by
    have h1 := γ₁.differentiableAt_toFun (γ₂.mapsTo_Icc ht)
    have h2 := γ₂.differentiableAt_toFun ht
    rw [deriv_comp t h1 h2]
    exact mul_pos (γ₁.deriv_toFun_pos _ (γ₂.mapsTo_Icc ht)) (γ₂.deriv_toFun_pos t ht)
  deriv_invFun_pos t ht := by
    have hmem : γ₁.invFun t ∈ Icc (0 : ℝ) 1 := γ₁.symm.mapsTo_Icc ht
    have h2 := γ₂.differentiableAt_invFun hmem
    have h1 := γ₁.differentiableAt_invFun ht
    rw [deriv_comp t h2 h1]
    exact mul_pos (γ₂.deriv_invFun_pos _ hmem) (γ₁.deriv_invFun_pos t ht)
  map_zero := by simp [γ₂.map_zero, γ₁.map_zero]
  map_one := by simp [γ₂.map_one, γ₁.map_one]
  invFun_zero := by simp [γ₁.invFun_zero, γ₂.invFun_zero]
  invFun_one := by simp [γ₁.invFun_one, γ₂.invFun_one]
  left_inv t ht := by
    simp [γ₁.left_inv (γ₂.toFun t) (γ₂.mapsTo_Icc ht), γ₂.left_inv t ht]
  right_inv t ht := by
    simp [γ₂.right_inv (γ₁.invFun t) (γ₁.symm.mapsTo_Icc ht), γ₁.right_inv t ht]

@[simp]
theorem UnitIntervalDiffeo.comp_toFun (γ₁ γ₂ : UnitIntervalDiffeo) :
    (γ₁.comp γ₂).toFun = γ₁.toFun ∘ γ₂.toFun := by
  rfl

@[simp]
theorem UnitIntervalDiffeo.comp_invFun (γ₁ γ₂ : UnitIntervalDiffeo) :
    (γ₁.comp γ₂).invFun = γ₂.invFun ∘ γ₁.invFun := by
  rfl

private theorem deriv_quad_diffeo (t : ℝ) :
    deriv (fun s : ℝ ↦ (s + s ^ 2) / 2) t = (1 + 2 * t) / 2 := by
  have hd : HasDerivAt (fun s : ℝ ↦ (s + s ^ 2) / 2) ((1 + 2 * t ^ (2 - 1)) / 2) t :=
    ((hasDerivAt_id t).add (hasDerivAt_pow 2 t)).div_const 2
  rw [hd.deriv]
  simp

private theorem hasDerivAt_quad_diffeo_inv {y : ℝ} (hy : 0 < 1 + 8 * y) :
    HasDerivAt (fun s : ℝ ↦ (-1 + Real.sqrt (1 + 8 * s)) / 2)
      (2 / Real.sqrt (1 + 8 * y)) y := by
  have hlin : HasDerivAt (fun s : ℝ ↦ 1 + 8 * s) 8 y := by
    simpa [one_mul] using ((hasDerivAt_id y).const_mul (8 : ℝ)).const_add (1 : ℝ)
  have hsq : HasDerivAt (fun s : ℝ ↦ Real.sqrt (1 + 8 * s))
      (1 / (2 * Real.sqrt (1 + 8 * y)) * 8) y :=
    (Real.hasDerivAt_sqrt hy.ne').comp y hlin
  have htot : HasDerivAt (fun s : ℝ ↦ (-1 + Real.sqrt (1 + 8 * s)) / 2)
      ((1 / (2 * Real.sqrt (1 + 8 * y)) * 8) / 2) y :=
    (hsq.const_add (-1 : ℝ)).div_const 2
  convert htot using 1
  have hpos : Real.sqrt (1 + 8 * y) ≠ 0 := (Real.sqrt_pos.mpr hy).ne'
  field_simp [hpos]
  ring

/-- Concrete non-identity witness in `UnitIntervalDiffeo`: the smooth quadratic reparameterization
`γ(t) = (t + t²) / 2` with inverse `γ⁻¹(y) = (-1 + √(1 + 8 y)) / 2`. -/
noncomputable def quadUnitIntervalDiffeo : UnitIntervalDiffeo where
  toFun := fun t ↦ (t + t ^ 2) / 2
  invFun := fun y ↦ (-1 + Real.sqrt (1 + 8 * y)) / 2
  contDiffAt_toFun _ _ :=
    (contDiffAt_id.add (contDiffAt_id.pow 2)).div_const 2
  contDiffAt_invFun y hy := by
    have hpos : (1 : ℝ) + 8 * y ≠ 0 := by linarith [hy.1]
    have hlin : ContDiffAt ℝ ⊤ (fun s : ℝ ↦ 1 + 8 * s) y :=
      contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)
    have hsq : ContDiffAt ℝ ⊤ (fun s : ℝ ↦ Real.sqrt (1 + 8 * s)) y :=
      (Real.contDiffAt_sqrt hpos).comp y hlin
    exact (contDiffAt_const.add hsq).div_const 2
  deriv_toFun_pos t ht := by
    rw [deriv_quad_diffeo]
    linarith [ht.1]
  deriv_invFun_pos y hy := by
    have hpos : 0 < 1 + 8 * y := by linarith [hy.1]
    rw [(hasDerivAt_quad_diffeo_inv hpos).deriv]
    exact div_pos two_pos (Real.sqrt_pos.mpr hpos)
  map_zero := by norm_num
  map_one := by norm_num
  invFun_zero := by norm_num
  invFun_one := by
    have h9 : Real.sqrt (9 : ℝ) = 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num [h9]
  left_inv t ht := by
    have hsq : 1 + 8 * ((t + t ^ 2) / 2) = (1 + 2 * t) ^ 2 := by ring
    rw [hsq, Real.sqrt_sq (by linarith [ht.1])]
    ring
  right_inv y hy := by
    have hpos : 0 ≤ 1 + 8 * y := by linarith [hy.1]
    have hsq : Real.sqrt (1 + 8 * y) ^ 2 = 1 + 8 * y := Real.sq_sqrt hpos
    nlinarith

theorem quadUnitIntervalDiffeo_ne_id : quadUnitIntervalDiffeo ≠ UnitIntervalDiffeo.id := by
  intro h
  have hval : quadUnitIntervalDiffeo.toFun (1 / 2) = UnitIntervalDiffeo.id.toFun (1 / 2) :=
    congrArg (fun γ ↦ γ.toFun (1 / 2)) h
  change ((1 / 2 : ℝ) + (1 / 2 : ℝ) ^ 2) / 2 = 1 / 2 at hval
  norm_num at hval

/-- Associativity of the right action of `UnitIntervalDiffeo` on SRVFs on `[0, 1]`. -/
theorem srvfAction_comp (q : ℝ → PlanarPoint) (γ₁ γ₂ : UnitIntervalDiffeo)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    srvfAction (srvfAction q γ₁.toFun) γ₂.toFun t = srvfAction q (γ₁.comp γ₂).toFun t := by
  have h1 := γ₁.differentiableAt_toFun (γ₂.mapsTo_Icc ht)
  have h2 := γ₂.differentiableAt_toFun ht
  have hd1 : 0 ≤ deriv γ₁.toFun (γ₂.toFun t) := (γ₁.deriv_toFun_pos _ (γ₂.mapsTo_Icc ht)).le
  have hd2 : 0 ≤ deriv γ₂.toFun t := (γ₂.deriv_toFun_pos t ht).le
  rw [srvfAction_def, srvfAction_def, srvfAction_def, UnitIntervalDiffeo.comp_toFun,
    Function.comp_apply, deriv_comp t h1 h2, Real.sqrt_mul hd1, smul_smul, mul_comm]

/-- Product of derivatives of `γ` and `γ⁻¹` equals `1` everywhere on `[0, 1]`. -/
theorem UnitIntervalDiffeo.deriv_toFun_mul_deriv_invFun (γ : UnitIntervalDiffeo)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    deriv γ.toFun (γ.invFun t) * deriv γ.invFun t = 1 := by
  have hcomp : HasDerivAt (γ.toFun ∘ γ.invFun)
      (deriv γ.toFun (γ.invFun t) * deriv γ.invFun t) t :=
    (γ.differentiableAt_toFun (γ.symm.mapsTo_Icc ht)).hasDerivAt.comp t
      (γ.differentiableAt_invFun ht).hasDerivAt
  have hid : HasDerivWithinAt (γ.toFun ∘ γ.invFun) 1 (Icc 0 1) t :=
    (hasDerivWithinAt_id t (Icc 0 1)).congr (fun s hs ↦ γ.right_inv s hs) (γ.right_inv t ht)
  exact (uniqueDiffOn_Icc zero_lt_one t ht).eq_deriv _ hcomp.hasDerivWithinAt hid

/-- Acting by `γ` followed by `γ.symm` recovers the original SRVF on `[0, 1]`. -/
theorem srvfAction_symm (q : ℝ → PlanarPoint) (γ : UnitIntervalDiffeo)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    srvfAction (srvfAction q γ.toFun) γ.symm.toFun t = q t := by
  have hd1 : 0 ≤ deriv γ.toFun (γ.invFun t) := (γ.deriv_toFun_pos _ (γ.symm.mapsTo_Icc ht)).le
  rw [srvfAction_def, srvfAction_def, UnitIntervalDiffeo.symm_toFun, smul_smul, mul_comm,
    ← Real.sqrt_mul hd1, γ.deriv_toFun_mul_deriv_invFun ht, Real.sqrt_one, one_smul,
    γ.right_inv t ht]

theorem continuousOn_srvfAction {q : ℝ → PlanarPoint} (hq : ContinuousOn q (Icc 0 1))
    (γ : UnitIntervalDiffeo) :
    ContinuousOn (srvfAction q γ.toFun) (Icc 0 1) := by
  have hfun : srvfAction q γ.toFun = fun t ↦ Real.sqrt (deriv γ.toFun t) • q (γ.toFun t) := rfl
  rw [hfun]
  exact γ.continuousOn_deriv_toFun.sqrt.smul (hq.comp γ.continuousOn_toFun γ.mapsTo_Icc)

/-- $L^2$-isometry of the `Γ`-action on SRVFs: reparameterizing both SRVFs by the same
`γ : UnitIntervalDiffeo` preserves the squared `L²([0, 1])` distance. -/
theorem integral_norm_srvfAction_sub_sq {q₁ q₂ : ℝ → PlanarPoint}
    (hq₁ : ContinuousOn q₁ (Icc 0 1)) (hq₂ : ContinuousOn q₂ (Icc 0 1))
    (γ : UnitIntervalDiffeo) :
    ∫ t in (0 : ℝ)..1, ‖srvfAction q₁ γ.toFun t - srvfAction q₂ γ.toFun t‖ ^ 2 =
      ∫ s in (0 : ℝ)..1, ‖q₁ s - q₂ s‖ ^ 2 := by
  have hcongr :
      ∫ t in (0 : ℝ)..1, ‖srvfAction q₁ γ.toFun t - srvfAction q₂ γ.toFun t‖ ^ 2 =
        ∫ t in (0 : ℝ)..1, ‖q₁ (γ.toFun t) - q₂ (γ.toFun t)‖ ^ 2 * deriv γ.toFun t := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    have ht' : t ∈ Icc (0 : ℝ) 1 := by simpa [uIcc_of_le zero_le_one] using ht
    have hpos : 0 ≤ deriv γ.toFun t := (γ.deriv_toFun_pos t ht').le
    rw [srvfAction_def, srvfAction_def, ← smul_sub, norm_smul,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hpos, mul_comm]
  rw [hcongr]
  have hcont : ContinuousOn (fun s : ℝ ↦ ‖q₁ s - q₂ s‖ ^ 2) (γ.toFun '' uIcc 0 1) := by
    refine ((hq₁.sub hq₂).norm.pow 2).mono ?_
    rw [uIcc_of_le zero_le_one]
    exact γ.mapsTo_Icc.image_subset
  have hsub := intervalIntegral.integral_comp_mul_deriv'
    (a := (0 : ℝ)) (b := 1) (f := γ.toFun) (f' := deriv γ.toFun)
    (g := fun s ↦ ‖q₁ s - q₂ s‖ ^ 2)
    (fun t ht ↦ (γ.differentiableAt_toFun (by simpa [uIcc_of_le zero_le_one] using ht)).hasDerivAt)
    (by simpa [uIcc_of_le zero_le_one] using γ.continuousOn_deriv_toFun)
    hcont
  simpa [γ.map_zero, γ.map_one] using hsub

/-- The `L²([0, 1])` distance between two SRVFs `q₁, q₂ : ℝ → ℝ²`. -/
noncomputable def srvfL2Dist (q₁ q₂ : ℝ → PlanarPoint) : ℝ :=
  Real.sqrt (∫ t in (0 : ℝ)..1, ‖q₁ t - q₂ t‖ ^ 2)

theorem srvfL2Dist_def (q₁ q₂ : ℝ → PlanarPoint) :
    srvfL2Dist q₁ q₂ = Real.sqrt (∫ t in (0 : ℝ)..1, ‖q₁ t - q₂ t‖ ^ 2) := by
  rfl

theorem srvfL2Dist_nonneg (q₁ q₂ : ℝ → PlanarPoint) : 0 ≤ srvfL2Dist q₁ q₂ :=
  Real.sqrt_nonneg _

@[simp]
theorem srvfL2Dist_self (q : ℝ → PlanarPoint) : srvfL2Dist q q = 0 := by
  simp [srvfL2Dist_def]

theorem srvfL2Dist_comm (q₁ q₂ : ℝ → PlanarPoint) : srvfL2Dist q₁ q₂ = srvfL2Dist q₂ q₁ := by
  rw [srvfL2Dist_def, srvfL2Dist_def]
  congr 1
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [norm_sub_rev]

theorem srvfL2Dist_congr {q₁ q₁' q₂ q₂' : ℝ → PlanarPoint}
    (h₁ : ∀ t ∈ Icc (0 : ℝ) 1, q₁ t = q₁' t) (h₂ : ∀ t ∈ Icc (0 : ℝ) 1, q₂ t = q₂' t) :
    srvfL2Dist q₁ q₂ = srvfL2Dist q₁' q₂' := by
  rw [srvfL2Dist_def, srvfL2Dist_def]
  congr 1
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  have ht' : t ∈ Icc (0 : ℝ) 1 := by simpa [uIcc_of_le zero_le_one] using ht
  rw [h₁ t ht', h₂ t ht']

/-- $L^2$-isometry of `srvfAction` in terms of `srvfL2Dist`. -/
theorem srvfL2Dist_srvfAction {q₁ q₂ : ℝ → PlanarPoint}
    (hq₁ : ContinuousOn q₁ (Icc 0 1)) (hq₂ : ContinuousOn q₂ (Icc 0 1))
    (γ : UnitIntervalDiffeo) :
    srvfL2Dist (srvfAction q₁ γ.toFun) (srvfAction q₂ γ.toFun) = srvfL2Dist q₁ q₂ := by
  rw [srvfL2Dist_def, srvfL2Dist_def, integral_norm_srvfAction_sub_sq hq₁ hq₂ γ]

private theorem intervalIntegral_mul_le_sqrt_mul_sqrt {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1)) :
    ∫ t in (0 : ℝ)..1, f t * g t ≤
      Real.sqrt (∫ t in (0 : ℝ)..1, f t ^ 2) * Real.sqrt (∫ t in (0 : ℝ)..1, g t ^ 2) := by
  set I := ∫ t in (0 : ℝ)..1, f t ^ 2
  set J := ∫ t in (0 : ℝ)..1, g t ^ 2
  set K := ∫ t in (0 : ℝ)..1, f t * g t
  have hI : 0 ≤ I := intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
  have hJ : 0 ≤ J := intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
  have hf2 : IntervalIntegrable (fun t ↦ f t ^ 2) volume (0 : ℝ) 1 :=
    (hf.pow 2).intervalIntegrable_of_Icc zero_le_one
  have hg2 : IntervalIntegrable (fun t ↦ g t ^ 2) volume (0 : ℝ) 1 :=
    (hg.pow 2).intervalIntegrable_of_Icc zero_le_one
  have hfg : IntervalIntegrable (fun t ↦ f t * g t) volume (0 : ℝ) 1 :=
    (hf.mul hg).intervalIntegrable_of_Icc zero_le_one
  have hquad : ∀ c : ℝ, 0 ≤ c ^ 2 * I - 2 * c * K + J := by
    intro c
    have h0 : 0 ≤ ∫ t in (0 : ℝ)..1, (c * f t - g t) ^ 2 :=
      intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
    have hexp :
        ∫ t in (0 : ℝ)..1, (c * f t - g t) ^ 2 = c ^ 2 * I - 2 * c * K + J := by
      have hpoint :
          (fun t ↦ (c * f t - g t) ^ 2) =
            fun t ↦ c ^ 2 * f t ^ 2 - (2 * c) * (f t * g t) + g t ^ 2 := by
        ext t
        ring
      rw [hpoint,
        intervalIntegral.integral_add ((hf2.const_mul (c ^ 2)).sub (hfg.const_mul (2 * c))) hg2,
        intervalIntegral.integral_sub (hf2.const_mul (c ^ 2)) (hfg.const_mul (2 * c)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    linarith
  rcases hI.eq_or_lt with hI0 | hIpos
  · have hK : K ≤ 0 := by
      by_contra hKpos
      push Not at hKpos
      have hc := hquad ((J + 1) / (2 * K))
      have hcancel : 2 * ((J + 1) / (2 * K)) * K = J + 1 := by
        have hKne : K ≠ 0 := hKpos.ne'
        field_simp [hKne]
      rw [← hI0] at hc
      linarith
    exact hK.trans (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  · have hKsq : K ^ 2 ≤ I * J := by
      have hc := hquad (K / I)
      have hmul := mul_nonneg hIpos.le hc
      have hIne : I ≠ 0 := hIpos.ne'
      have halg : I * ((K / I) ^ 2 * I - 2 * (K / I) * K + J) = I * J - K ^ 2 := by
        field_simp [hIne]
        ring
      linarith
    rw [← Real.sqrt_mul hI]
    exact Real.le_sqrt_of_sq_le hKsq

/-- Minkowski triangle inequality for the `L²([0, 1])` SRVF distance. -/
theorem srvfL2Dist_triangle {q₁ q₂ q₃ : ℝ → PlanarPoint}
    (hq₁ : ContinuousOn q₁ (Icc 0 1)) (hq₂ : ContinuousOn q₂ (Icc 0 1))
    (hq₃ : ContinuousOn q₃ (Icc 0 1)) :
    srvfL2Dist q₁ q₃ ≤ srvfL2Dist q₁ q₂ + srvfL2Dist q₂ q₃ := by
  let f : ℝ → ℝ := fun t ↦ ‖q₁ t - q₂ t‖
  let g : ℝ → ℝ := fun t ↦ ‖q₂ t - q₃ t‖
  let h : ℝ → ℝ := fun t ↦ ‖q₁ t - q₃ t‖
  have hf : ContinuousOn f (Icc 0 1) := (hq₁.sub hq₂).norm
  have hg : ContinuousOn g (Icc 0 1) := (hq₂.sub hq₃).norm
  have hh : ContinuousOn h (Icc 0 1) := (hq₁.sub hq₃).norm
  have hf2 : IntervalIntegrable (fun t ↦ f t ^ 2) volume (0 : ℝ) 1 :=
    (hf.pow 2).intervalIntegrable_of_Icc zero_le_one
  have hg2 : IntervalIntegrable (fun t ↦ g t ^ 2) volume (0 : ℝ) 1 :=
    (hg.pow 2).intervalIntegrable_of_Icc zero_le_one
  have hfg : IntervalIntegrable (fun t ↦ f t * g t) volume (0 : ℝ) 1 :=
    (hf.mul hg).intervalIntegrable_of_Icc zero_le_one
  have hh2 : IntervalIntegrable (fun t ↦ h t ^ 2) volume (0 : ℝ) 1 :=
    (hh.pow 2).intervalIntegrable_of_Icc zero_le_one
  have hle :
      ∫ t in (0 : ℝ)..1, h t ^ 2 ≤
        (∫ t in (0 : ℝ)..1, f t ^ 2) + 2 * (∫ t in (0 : ℝ)..1, f t * g t) +
          (∫ t in (0 : ℝ)..1, g t ^ 2) := by
    have hpt :
        ∫ t in (0 : ℝ)..1, h t ^ 2 ≤
          ∫ t in (0 : ℝ)..1, (f t ^ 2 + 2 * (f t * g t) + g t ^ 2) := by
      refine intervalIntegral.integral_mono_on zero_le_one hh2
        ((hf2.add (hfg.const_mul 2)).add hg2) fun t _ ↦ ?_
      have htri : h t ≤ f t + g t := norm_sub_le_norm_sub_add_norm_sub (q₁ t) (q₂ t) (q₃ t)
      have hh0 : 0 ≤ h t := norm_nonneg _
      nlinarith
    have hexp :
        ∫ t in (0 : ℝ)..1, (f t ^ 2 + 2 * (f t * g t) + g t ^ 2) =
          (∫ t in (0 : ℝ)..1, f t ^ 2) + 2 * (∫ t in (0 : ℝ)..1, f t * g t) +
            (∫ t in (0 : ℝ)..1, g t ^ 2) := by
      rw [intervalIntegral.integral_add (hf2.add (hfg.const_mul 2)) hg2,
        intervalIntegral.integral_add hf2 (hfg.const_mul 2),
        intervalIntegral.integral_const_mul]
    linarith
  have hcs := intervalIntegral_mul_le_sqrt_mul_sqrt hf hg
  have hI : 0 ≤ ∫ t in (0 : ℝ)..1, f t ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
  have hJ : 0 ≤ ∫ t in (0 : ℝ)..1, g t ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
  have hsq :
      ∫ t in (0 : ℝ)..1, h t ^ 2 ≤
        (Real.sqrt (∫ t in (0 : ℝ)..1, f t ^ 2) +
          Real.sqrt (∫ t in (0 : ℝ)..1, g t ^ 2)) ^ 2 := by
    have hsqf : Real.sqrt (∫ t in (0 : ℝ)..1, f t ^ 2) ^ 2 = ∫ t in (0 : ℝ)..1, f t ^ 2 :=
      Real.sq_sqrt hI
    have hsqg : Real.sqrt (∫ t in (0 : ℝ)..1, g t ^ 2) ^ 2 = ∫ t in (0 : ℝ)..1, g t ^ 2 :=
      Real.sq_sqrt hJ
    nlinarith
  rw [srvfL2Dist_def, srvfL2Dist_def, srvfL2Dist_def]
  exact Real.sqrt_le_iff.mpr ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), hsq⟩

/-- The elastic SRV pseudometric
`d_SRV([q₁], [q₂]) = inf_{γ ∈ Γ} ‖q₁ - (q₂ ∘ γ) √(γ')‖_{L²}` on SRVFs. -/
noncomputable def srvfDist (q₁ q₂ : ℝ → PlanarPoint) : ℝ :=
  ⨅ γ : UnitIntervalDiffeo, srvfL2Dist q₁ (srvfAction q₂ γ.toFun)

theorem srvfDist_def (q₁ q₂ : ℝ → PlanarPoint) :
    srvfDist q₁ q₂ = ⨅ γ : UnitIntervalDiffeo, srvfL2Dist q₁ (srvfAction q₂ γ.toFun) := by
  rfl

theorem srvfDist_nonneg (q₁ q₂ : ℝ → PlanarPoint) : 0 ≤ srvfDist q₁ q₂ :=
  Real.iInf_nonneg fun γ ↦ srvfL2Dist_nonneg q₁ (srvfAction q₂ γ.toFun)

theorem srvfDist_le_srvfL2Dist_action (q₁ q₂ : ℝ → PlanarPoint) (γ : UnitIntervalDiffeo) :
    srvfDist q₁ q₂ ≤ srvfL2Dist q₁ (srvfAction q₂ γ.toFun) :=
  ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ ↦ srvfL2Dist_nonneg _ _⟩ γ

theorem srvfDist_le_srvfL2Dist (q₁ q₂ : ℝ → PlanarPoint) :
    srvfDist q₁ q₂ ≤ srvfL2Dist q₁ q₂ := by
  have hid : srvfAction q₂ UnitIntervalDiffeo.id.toFun = q₂ := by
    ext t i
    simp
  have hle := srvfDist_le_srvfL2Dist_action q₁ q₂ UnitIntervalDiffeo.id
  rw [hid] at hle
  exact hle

@[simp]
theorem srvfDist_self (q : ℝ → PlanarPoint) : srvfDist q q = 0 :=
  le_antisymm ((srvfDist_le_srvfL2Dist q q).trans_eq (srvfL2Dist_self q)) (srvfDist_nonneg q q)

/-- Symmetry of the elastic SRV pseudometric `d_SRV` on continuous SRVFs. -/
theorem srvfDist_comm {q₁ q₂ : ℝ → PlanarPoint}
    (hq₁ : ContinuousOn q₁ (Icc 0 1)) (hq₂ : ContinuousOn q₂ (Icc 0 1)) :
    srvfDist q₁ q₂ = srvfDist q₂ q₁ := by
  have hle : ∀ {p₁ p₂ : ℝ → PlanarPoint},
      ContinuousOn p₁ (Icc 0 1) → ContinuousOn p₂ (Icc 0 1) →
        srvfDist p₂ p₁ ≤ srvfDist p₁ p₂ := by
    intro p₁ p₂ hp₁ hp₂
    rw [srvfDist_def]
    refine le_ciInf fun γ ↦ ?_
    have hact : ContinuousOn (srvfAction p₂ γ.toFun) (Icc 0 1) :=
      continuousOn_srvfAction hp₂ γ
    have hiso := srvfL2Dist_srvfAction hp₁ hact γ.symm
    have hsym :
        srvfL2Dist (srvfAction p₁ γ.symm.toFun)
            (srvfAction (srvfAction p₂ γ.toFun) γ.symm.toFun) =
          srvfL2Dist p₂ (srvfAction p₁ γ.symm.toFun) := by
      rw [srvfL2Dist_comm]
      exact srvfL2Dist_congr (fun t ht ↦ srvfAction_symm p₂ γ ht) (fun _ _ ↦ rfl)
    rw [← hiso, hsym]
    exact srvfDist_le_srvfL2Dist_action p₂ p₁ γ.symm
  exact le_antisymm (hle hq₂ hq₁) (hle hq₁ hq₂)

/-- Triangle inequality for the elastic SRV pseudometric `d_SRV` on continuous SRVFs. -/
theorem srvfDist_triangle {q₁ q₂ q₃ : ℝ → PlanarPoint}
    (hq₁ : ContinuousOn q₁ (Icc 0 1)) (hq₂ : ContinuousOn q₂ (Icc 0 1))
    (hq₃ : ContinuousOn q₃ (Icc 0 1)) :
    srvfDist q₁ q₃ ≤ srvfDist q₁ q₂ + srvfDist q₂ q₃ := by
  have hstep : ∀ γ₁ γ₂ : UnitIntervalDiffeo,
      srvfDist q₁ q₃ - srvfL2Dist q₁ (srvfAction q₂ γ₁.toFun) ≤
        srvfL2Dist q₂ (srvfAction q₃ γ₂.toFun) := by
    intro γ₁ γ₂
    have hact₂ : ContinuousOn (srvfAction q₂ γ₁.toFun) (Icc 0 1) :=
      continuousOn_srvfAction hq₂ γ₁
    have hact₃ : ContinuousOn (srvfAction q₃ γ₂.toFun) (Icc 0 1) :=
      continuousOn_srvfAction hq₃ γ₂
    have hact₃₁ : ContinuousOn (srvfAction (srvfAction q₃ γ₂.toFun) γ₁.toFun) (Icc 0 1) :=
      continuousOn_srvfAction hact₃ γ₁
    have hle₁ :
        srvfDist q₁ q₃ ≤ srvfL2Dist q₁ (srvfAction (srvfAction q₃ γ₂.toFun) γ₁.toFun) := by
      calc
        srvfDist q₁ q₃ ≤ srvfL2Dist q₁ (srvfAction q₃ (γ₂.comp γ₁).toFun) :=
          srvfDist_le_srvfL2Dist_action q₁ q₃ (γ₂.comp γ₁)
        _ = srvfL2Dist q₁ (srvfAction (srvfAction q₃ γ₂.toFun) γ₁.toFun) :=
          srvfL2Dist_congr (fun _ _ ↦ rfl) fun t ht ↦ (srvfAction_comp q₃ γ₂ γ₁ ht).symm
    have htri := srvfL2Dist_triangle hq₁ hact₂ hact₃₁
    have hiso := srvfL2Dist_srvfAction hq₂ hact₃ γ₁
    linarith
  have h1 : ∀ γ₁ : UnitIntervalDiffeo,
      srvfDist q₁ q₃ - srvfDist q₂ q₃ ≤ srvfL2Dist q₁ (srvfAction q₂ γ₁.toFun) := by
    intro γ₁
    have hinf : srvfDist q₁ q₃ - srvfL2Dist q₁ (srvfAction q₂ γ₁.toFun) ≤ srvfDist q₂ q₃ := by
      rw [srvfDist_def]
      exact le_ciInf (hstep γ₁)
    linarith
  have h2 : srvfDist q₁ q₃ - srvfDist q₂ q₃ ≤ srvfDist q₁ q₂ := by
    rw [srvfDist_def]
    exact le_ciInf h1
  linarith

/-- Right invariance of `srvfDist` under the reparameterization group `Γ`. -/
theorem srvfDist_srvfAction_right (q₁ q₂ : ℝ → PlanarPoint) (γ₀ : UnitIntervalDiffeo) :
    srvfDist q₁ (srvfAction q₂ γ₀.toFun) = srvfDist q₁ q₂ := by
  refine le_antisymm ?_ ?_
  · rw [srvfDist_def]
    refine le_ciInf fun γ ↦ ?_
    have heq :
        srvfL2Dist q₁ (srvfAction (srvfAction q₂ γ₀.toFun) (γ₀.symm.comp γ).toFun) =
          srvfL2Dist q₁ (srvfAction q₂ γ.toFun) := by
      refine srvfL2Dist_congr (fun _ _ ↦ rfl) fun t ht ↦ ?_
      rw [← srvfAction_comp (srvfAction q₂ γ₀.toFun) γ₀.symm γ ht,
        srvfAction_def, srvfAction_symm q₂ γ₀ (γ.mapsTo_Icc ht), ← srvfAction_def]
    rw [← heq]
    exact srvfDist_le_srvfL2Dist_action q₁ (srvfAction q₂ γ₀.toFun) (γ₀.symm.comp γ)
  · rw [srvfDist_def]
    refine le_ciInf fun γ ↦ ?_
    have heq :
        srvfL2Dist q₁ (srvfAction q₂ (γ₀.comp γ).toFun) =
          srvfL2Dist q₁ (srvfAction (srvfAction q₂ γ₀.toFun) γ.toFun) :=
      srvfL2Dist_congr (fun _ _ ↦ rfl) fun t ht ↦ (srvfAction_comp q₂ γ₀ γ ht).symm
    rw [← heq]
    exact srvfDist_le_srvfL2Dist_action q₁ q₂ (γ₀.comp γ)

/-- Left invariance of `srvfDist` under the reparameterization group `Γ`. -/
theorem srvfDist_srvfAction_left {q₁ q₂ : ℝ → PlanarPoint}
    (hq₁ : ContinuousOn q₁ (Icc 0 1)) (hq₂ : ContinuousOn q₂ (Icc 0 1))
    (γ₀ : UnitIntervalDiffeo) :
    srvfDist (srvfAction q₁ γ₀.toFun) q₂ = srvfDist q₁ q₂ := by
  rw [srvfDist_comm (continuousOn_srvfAction hq₁ γ₀) hq₂,
    srvfDist_srvfAction_right q₂ q₁ γ₀, srvfDist_comm hq₂ hq₁]

/-- Distance from a smooth immersed plane curve's SRVF to the null curve `0` equals the square
root of its Euclidean arc length: `d_SRV([q], [0]) = √(length(β))`. -/
theorem srvfDist_srvf_zero_eq_sqrt_arcLength (C : PlanarCurveEdge) :
    srvfDist (InnerProductGeometry.srvCurve C.curve) 0 = Real.sqrt C.arcLength := by
  rw [srvfDist_def]
  have hconst : ∀ γ : UnitIntervalDiffeo,
      srvfL2Dist (InnerProductGeometry.srvCurve C.curve) (srvfAction 0 γ.toFun) =
        Real.sqrt C.arcLength := by
    intro γ
    rw [srvfL2Dist_def, C.arcLength_eq_integral_norm_srvCurve_sq]
    congr 1
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp
  simp [hconst]

/-- A continuous SRVF `q : [0, 1] → ℝ²`, forming a canonical pseudometric space under the
elastic SRV pseudometric `srvfDist`. -/
@[ext]
structure ContinuousSRVF where
  /-- Underlying SRVF map `q : ℝ → ℝ²`, read on `[0, 1]`. -/
  toFun : ℝ → PlanarPoint
  /-- Continuity of `q` on `[0, 1]`. -/
  continuousOn : ContinuousOn toFun (Icc 0 1)

/-- The null SRVF constantly equal to `0 ∈ ℝ²`. -/
def ContinuousSRVF.zero : ContinuousSRVF where
  toFun := 0
  continuousOn := continuousOn_const

@[simp]
theorem ContinuousSRVF.zero_toFun : ContinuousSRVF.zero.toFun = 0 := by
  rfl

/-- Canonical elastic SRV pseudometric space structure on `ContinuousSRVF`. -/
noncomputable instance instPseudoMetricSpaceContinuousSRVF :
    PseudoMetricSpace ContinuousSRVF where
  dist q₁ q₂ := srvfDist q₁.toFun q₂.toFun
  dist_self q := srvfDist_self q.toFun
  dist_comm q₁ q₂ := srvfDist_comm q₁.continuousOn q₂.continuousOn
  dist_triangle q₁ q₂ q₃ := srvfDist_triangle q₁.continuousOn q₂.continuousOn q₃.continuousOn

theorem ContinuousSRVF.dist_eq (q₁ q₂ : ContinuousSRVF) :
    dist q₁ q₂ = srvfDist q₁.toFun q₂.toFun := by
  rfl

/-- Every smooth immersed `PlanarCurveEdge` induces a `ContinuousSRVF` via
`InnerProductGeometry.srvCurve`. -/
noncomputable def PlanarCurveEdge.toContinuousSRVF (C : PlanarCurveEdge) : ContinuousSRVF where
  toFun := InnerProductGeometry.srvCurve C.curve
  continuousOn := by
    have hfun : InnerProductGeometry.srvCurve C.curve =
        InnerProductGeometry.srvVector ∘ deriv C.curve :=
      funext fun t ↦ InnerProductGeometry.srvCurve_def C.curve t
    rw [hfun]
    exact InnerProductGeometry.continuous_srvVector.comp_continuousOn C.continuousOn_deriv

@[simp]
theorem PlanarCurveEdge.toContinuousSRVF_toFun (C : PlanarCurveEdge) :
    C.toContinuousSRVF.toFun = InnerProductGeometry.srvCurve C.curve := by rfl

/-- Distance in `ContinuousSRVF` from a curve edge to the null curve equals `√C.arcLength`. -/
theorem PlanarCurveEdge.dist_toContinuousSRVF_zero (C : PlanarCurveEdge) :
    dist C.toContinuousSRVF ContinuousSRVF.zero = Real.sqrt C.arcLength :=
  srvfDist_srvf_zero_eq_sqrt_arcLength C

/-- The continuous-SRVF submodel of the elastic shape space, realized as the canonical Mathlib
`MetricSpace` separation quotient of `ContinuousSRVF` modulo zero elastic SRV pseudodistance
`d_SRV`. -/
abbrev ContinuousSRVFShape : Type :=
  SeparationQuotient ContinuousSRVF

/-- Quotient projection `q ↦ [q]` from `ContinuousSRVF` to `ContinuousSRVFShape`. -/
noncomputable def toContinuousSRVFShape (q : ContinuousSRVF) : ContinuousSRVFShape :=
  SeparationQuotient.mk q

theorem toContinuousSRVFShape_def (q : ContinuousSRVF) :
    toContinuousSRVFShape q = SeparationQuotient.mk q := by
  rfl

@[simp]
theorem dist_toContinuousSRVFShape (q₁ q₂ : ContinuousSRVF) :
    dist (toContinuousSRVFShape q₁) (toContinuousSRVFShape q₂) = dist q₁ q₂ := by
  rw [toContinuousSRVFShape_def, toContinuousSRVFShape_def, SeparationQuotient.dist_mk]

/-- The null curve shape `[0] ∈ ContinuousSRVFShape`. -/
noncomputable def ContinuousSRVFShape.zero : ContinuousSRVFShape :=
  toContinuousSRVFShape ContinuousSRVF.zero

theorem ContinuousSRVFShape.zero_def :
    ContinuousSRVFShape.zero = toContinuousSRVFShape ContinuousSRVF.zero := by
  rfl

/-- Elastic shape class `[q_C] ∈ ContinuousSRVFShape` of a smooth immersed `PlanarCurveEdge`. -/
noncomputable def PlanarCurveEdge.toContinuousSRVFShape (C : PlanarCurveEdge) :
    ContinuousSRVFShape :=
  Papers.arxiv_2211_15514.toContinuousSRVFShape C.toContinuousSRVF

theorem PlanarCurveEdge.toContinuousSRVFShape_def (C : PlanarCurveEdge) :
    C.toContinuousSRVFShape =
      Papers.arxiv_2211_15514.toContinuousSRVFShape C.toContinuousSRVF := by rfl

/-- Reparameterization invariance in `ContinuousSRVFShape`: acting by any `γ ∈ Γ` preserves the
shape equivalence class `[q]`. -/
@[simp]
theorem toContinuousSRVFShape_srvfAction (q : ContinuousSRVF) (γ : UnitIntervalDiffeo) :
    toContinuousSRVFShape ⟨srvfAction q.toFun γ.toFun, continuousOn_srvfAction q.continuousOn γ⟩ =
      toContinuousSRVFShape q := by
  rw [← dist_eq_zero, dist_toContinuousSRVFShape, ContinuousSRVF.dist_eq,
    srvfDist_srvfAction_left q.continuousOn q.continuousOn γ, srvfDist_self]

/-- Distance in `ContinuousSRVFShape` from a smooth immersed curve edge to the null curve shape
`[0]` equals `√C.arcLength`. -/
theorem PlanarCurveEdge.dist_toContinuousSRVFShape_zero (C : PlanarCurveEdge) :
    dist C.toContinuousSRVFShape ContinuousSRVFShape.zero = Real.sqrt C.arcLength := by
  rw [PlanarCurveEdge.toContinuousSRVFShape_def, ContinuousSRVFShape.zero_def,
    dist_toContinuousSRVFShape, C.dist_toContinuousSRVF_zero]

/-- Sensitivity of the unweighted shape-graph model: when absent edges in an `S`-attributed
graph are represented by a distinguished `nullCurve : S`, deleting a single edge `(v₀, w₀)` of
shape `q` (replacing `A(v₀, w₀) = q` with `nullCurve`) changes the `AdjacencyFun` product metric
by exactly `dist q nullCurve`. -/
theorem dist_adjacencyFun_singleEdge_delete {V S : Type*} [Fintype V] [DecidableEq V]
    [PseudoMetricSpace S] (A : V × V → S) (v₀ w₀ : V) (q nullCurve : S)
    (hA : A (v₀, w₀) = q) :
    dist (toAdjacencyFun A) (toAdjacencyFun (Function.update A (v₀, w₀) nullCurve)) =
      dist q nullCurve := by
  rw [dist_adjacencyFun_eq]
  have hsum :
      (∑ p : V × V,
          dist (ofAdjacencyFun (toAdjacencyFun A) p)
            (ofAdjacencyFun (toAdjacencyFun (Function.update A (v₀, w₀) nullCurve)) p) ^ 2) =
        dist q nullCurve ^ 2 := by
    rw [Finset.sum_eq_single (v₀, w₀)]
    · simp [hA]
    · intro p _ hp
      simp [Function.update_of_ne hp]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))
  rw [hsum, Real.sqrt_sq dist_nonneg]

/-- Instantiation of single-edge null-curve deletion sensitivity on `PlanarCurveEdge` in the
elastic SRV pseudometric space `ContinuousSRVF`: deleting an edge `C` changes the product graph
distance by exactly `√C.arcLength`, which can be made arbitrarily small for a short curve
despite changing the graph topology. -/
theorem dist_adjacencyFun_singleEdge_delete_planarCurveEdge {V : Type*} [Fintype V]
    [DecidableEq V] (A : V × V → ContinuousSRVF) (v₀ w₀ : V) (C : PlanarCurveEdge)
    (hA : A (v₀, w₀) = C.toContinuousSRVF) :
    dist (toAdjacencyFun A)
        (toAdjacencyFun (Function.update A (v₀, w₀) ContinuousSRVF.zero)) =
      Real.sqrt C.arcLength := by
  rw [dist_adjacencyFun_singleEdge_delete A v₀ w₀ C.toContinuousSRVF ContinuousSRVF.zero hA,
    C.dist_toContinuousSRVF_zero]

end Papers.arxiv_2211_15514
