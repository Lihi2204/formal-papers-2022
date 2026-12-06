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

public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Papers.arxiv_2211_15514.AttributedGraph
public import Papers.arxiv_2211_15514.SRVF
public import Papers.arxiv_2211_15514.WeightedShapeSpace

/-!
# Computing Geodesics and Solving the Shape Graph Registration Problem

This module formalizes Section 2.4 ("Computing Geodesics",
`main.tex` lines 345–435) of Aditi Basu Bal, Xiaoyang Guo, Tom Needham, and Anuj Srivastava,
*Statistical Shape Analysis of Shape Graphs with Applications to Retinal Blood-Vessel Networks*
(`arXiv:2211.15514v1`).

## Main definitions and results

* `padWeightedAdjSum`, `padNodeFeatSum`, `padWeightedShapeGraphSum`, `padWeightedAdjSubset`,
  `padNodeFeatSubset`, `padWeightedShapeGraphSubset`:
  Section 2.4.1 (`main.tex` lines 349–362), padding weighted
  shape graphs with null nodes of edge attribute `([0], 0)` and node feature `⋆` (`none`) in
  `ExtendedPlanarPoint` (defined in `Defs.lean`).
* `extendedNodeDist`, `extendedNodeDist_triangle_of_dist_le_two_mul`,
  `extendedNodeDist_not_triangle_of_two_mul_lt`, `weightedShapeGraphMatchCost`,
  `weightedShapeGraphDist`, `weightedShapeGraphDist_triangle`:
  Section 2.4.3 (`main.tex` lines 384–385), the extended node divergence `D` on `ℝ² ∪ {⋆}` with
  real-to-null penalty `E > 0`, conditional triangle inequality, triangle violation when
  `2 * E < dist a c`, and final shape distance `d_graph`.
* `vecMatrix`, `qapObjective`, `qapObjective_permMatrix_eq_sum`, `maxPairwiseEdgeDist`,
  `edgeAffinityEntry`, `edgeAffinityMatrix`, `canonicalEdgeAffinityMatrix`:
  Section 2.4.2 (`main.tex` lines 368–380), the QAP objective `vec(P)ᵀ K vec(P)` over Mathlib
  permutation matrices `Equiv.Perm.permMatrix` and the edge affinity matrix `k_{ajbk}` with
  loopless vanishing diagonal, `[0, λ]` bounds, and monotonicity.
* `nodeAffinityDiag`, `realNodePairs`, `meanRealNodeDist`, `maxPairwiseNodeDist`,
  `augmentedAffinityMatrix`, `canonicalAugmentedAffinityMatrix`,
  `qapObjective_canonicalAugmentedAffinityMatrix_eq_edge_add_node_of_no_selfLoops`:
  Section 2.4.3 (`main.tex` lines 387–399), diagonal node-matching affinities using mean real-node
  distance `M(V₀, V₁)` and QAP decomposition into edge and node affinities.
* `binaryEdgeWeight`, `lengthEdgeWeight`, `PlanarShapeGraph.hasEdgeBetween`,
  `PlanarShapeGraph.toBinaryWeightedShapeGraph`, `PlanarShapeGraph.toLengthWeightedShapeGraph`,
  `twoBranchPlanarShapeGraph_weighted_witness`,
  `weightedShapeWith_continuousSRVFShape_dist_eq_zero_iff`, `affinityConstructOps`, `fgmIterOps`,
  `totalGraphMatchOps`, `totalGraphMatchOps_sparse_le`:
  Sections 2.4.4 & 2.4.6 (`main.tex` lines 408–435),
  binary and curve-length edge weightings on `PlanarShapeGraph` valued in the reparameterization-
  invariant elastic shape metric space `SRVFShape` (and `ContinuousSRVFShape`), and
  `O(t n³ + n² ℓ²)` sparse graph matching complexity bounds.
-/

public section

namespace Papers.arxiv_2211_15514

open Set
open scoped BigOperators

/-! ### Section 2.4.1: Different node cardinalities and null-node padding -/

/-- Disjoint-union null-node padding of a weighted shape adjacency function
$A : V \times V \to \mathcal{W}$ onto $V \oplus V_{\mathrm{null}}$,
keeping $A(v, w)$ on original node pairs and assigning the zero-weight null edge $([q_0], 0)$
whenever either endpoint is a null node. -/
def padWeightedAdjSum {V NullV S : Type*} (q₀ : S) (A : V × V → WeightedShape S) :
    (V ⊕ NullV) × (V ⊕ NullV) → WeightedShape S
  | (Sum.inl v, Sum.inl w) => A (v, w)
  | (Sum.inl _, Sum.inr _) => mkWeightedShape q₀ 0
  | (Sum.inr _, Sum.inl _) => mkWeightedShape q₀ 0
  | (Sum.inr _, Sum.inr _) => mkWeightedShape q₀ 0

@[simp] theorem padWeightedAdjSum_inl_inl {V NullV S : Type*} (q₀ : S)
    (A : V × V → WeightedShape S) (v w : V) :
    padWeightedAdjSum (NullV := NullV) q₀ A (Sum.inl v, Sum.inl w) = A (v, w) := by rfl
@[simp] theorem padWeightedAdjSum_inl_inr {V NullV S : Type*} (q₀ : S)
    (A : V × V → WeightedShape S) (v : V) (u : NullV) :
    padWeightedAdjSum q₀ A (Sum.inl v, Sum.inr u) = mkWeightedShape q₀ 0 := by rfl
@[simp] theorem padWeightedAdjSum_inr_inl {V NullV S : Type*} (q₀ : S)
    (A : V × V → WeightedShape S) (u : NullV) (w : V) :
    padWeightedAdjSum q₀ A (Sum.inr u, Sum.inl w) = mkWeightedShape q₀ 0 := by rfl
@[simp] theorem padWeightedAdjSum_inr_inr {V NullV S : Type*} (q₀ : S)
    (A : V × V → WeightedShape S) (u₁ u₂ : NullV) :
    padWeightedAdjSum (V := V) q₀ A (Sum.inr u₁, Sum.inr u₂) = mkWeightedShape q₀ 0 := by rfl

/-- Because all zero-weight pairs $([q], 0)$ are identified in the quotient space
$\mathcal{W} = (\mathcal{S} \times \mathbb{R}_+) / (\mathcal{S} \times \{0\})$,
`padWeightedAdjSum` is independent of the dummy representative shape `q₀`. -/
theorem padWeightedAdjSum_congr_nullShape {V NullV S : Type*} (q₀ q₁ : S)
    (A : V × V → WeightedShape S) :
    padWeightedAdjSum (NullV := NullV) q₀ A = padWeightedAdjSum (NullV := NullV) q₁ A := by
  ext ⟨x, y⟩
  cases x <;> cases y <;> first | rfl | exact mkWeightedShape_zero_eq q₀ q₁

/-- Disjoint-union null-node padding of a planar node feature function $F : V \to \mathbb{R}^2$
onto $V \oplus V_{\mathrm{null}}$, mapping original nodes `Sum.inl v`
to `some (F v)` and null nodes `Sum.inr u` to `none` ($\star$). -/
def padNodeFeatSum {V NullV : Type*} (F : V → PlanarPoint) : V ⊕ NullV → ExtendedPlanarPoint
  | Sum.inl v => some (F v)
  | Sum.inr _ => none

@[simp] theorem padNodeFeatSum_inl {V NullV : Type*} (F : V → PlanarPoint) (v : V) :
    padNodeFeatSum (NullV := NullV) F (Sum.inl v) = some (F v) := by rfl
@[simp] theorem padNodeFeatSum_inr {V NullV : Type*} (F : V → PlanarPoint) (u : NullV) :
    padNodeFeatSum (V := V) F (Sum.inr u) = none := by rfl
@[simp] theorem padNodeFeatSum_isSome_iff {V NullV : Type*} (F : V → PlanarPoint)
    (x : V ⊕ NullV) : (padNodeFeatSum F x).isSome ↔ x.isLeft := by cases x <;> rfl

/-- Null-node padded weighted shape graph on $V \oplus V_{\mathrm{null}}$ obtained from a
`WeightedShapeGraph V S`. -/
def padWeightedShapeGraphSum {V NullV S : Type*} (q₀ : S) (G : WeightedShapeGraph V S) :
    NodeAttributedGraph (V ⊕ NullV) (WeightedShape S) ExtendedPlanarPoint where
  adj := padWeightedAdjSum q₀ G.adj
  nodeFeat := padNodeFeatSum G.nodeFeat

@[simp] theorem padWeightedShapeGraphSum_adj {V NullV S : Type*} (q₀ : S)
    (G : WeightedShapeGraph V S) :
    (padWeightedShapeGraphSum (NullV := NullV) q₀ G).adj = padWeightedAdjSum q₀ G.adj := by rfl
@[simp] theorem padWeightedShapeGraphSum_nodeFeat {V NullV S : Type*} (q₀ : S)
    (G : WeightedShapeGraph V S) :
    (padWeightedShapeGraphSum (NullV := NullV) q₀ G).nodeFeat = padNodeFeatSum G.nodeFeat := by rfl

/-- Subset-inclusion null-node padding $\widetilde{A}_i : U \times U \to \mathcal{W}$ of a
weighted shape adjacency function $A_i : V_i \times V_i \to \mathcal{W}$ from a subset
$V_i \subseteq U$ to an ambient node set $U$ (such as $\widetilde{V} = V_0 \cup V_1$). -/
def padWeightedAdjSubset {U S : Type*} (q₀ : S) (V_i : Set U) [DecidablePred (· ∈ V_i)]
    (A_i : V_i × V_i → WeightedShape S) (p : U × U) : WeightedShape S :=
  if h : p.1 ∈ V_i ∧ p.2 ∈ V_i then A_i (⟨p.1, h.1⟩, ⟨p.2, h.2⟩) else mkWeightedShape q₀ 0

@[simp] theorem padWeightedAdjSubset_of_mem {U S : Type*} (q₀ : S) (V_i : Set U)
    [DecidablePred (· ∈ V_i)] (A_i : V_i × V_i → WeightedShape S) {u v : U}
    (hu : u ∈ V_i) (hv : v ∈ V_i) :
    padWeightedAdjSubset q₀ V_i A_i (u, v) = A_i (⟨u, hu⟩, ⟨v, hv⟩) := by
  have h : u ∈ V_i ∧ v ∈ V_i := ⟨hu, hv⟩; simp [padWeightedAdjSubset, h]
@[simp] theorem padWeightedAdjSubset_of_not_mem_left {U S : Type*} (q₀ : S) (V_i : Set U)
    [DecidablePred (· ∈ V_i)] (A_i : V_i × V_i → WeightedShape S) {u v : U} (hu : u ∉ V_i) :
    padWeightedAdjSubset q₀ V_i A_i (u, v) = mkWeightedShape q₀ 0 := by
  simp [padWeightedAdjSubset, hu]
@[simp] theorem padWeightedAdjSubset_of_not_mem_right {U S : Type*} (q₀ : S) (V_i : Set U)
    [DecidablePred (· ∈ V_i)] (A_i : V_i × V_i → WeightedShape S) {u v : U} (hv : v ∉ V_i) :
    padWeightedAdjSubset q₀ V_i A_i (u, v) = mkWeightedShape q₀ 0 := by
  simp [padWeightedAdjSubset, hv]
theorem padWeightedAdjSubset_weight_eq_zero_of_not_mem {U S : Type*} (q₀ : S) (V_i : Set U)
    [DecidablePred (· ∈ V_i)] (A_i : V_i × V_i → WeightedShape S) {p : U × U}
    (hp : ¬(p.1 ∈ V_i ∧ p.2 ∈ V_i)) :
    (padWeightedAdjSubset q₀ V_i A_i p).weight = 0 := by simp [padWeightedAdjSubset, hp]
theorem padWeightedAdjSubset_congr_nullShape {U S : Type*} (q₀ q₁ : S) (V_i : Set U)
    [DecidablePred (· ∈ V_i)] (A_i : V_i × V_i → WeightedShape S) :
    padWeightedAdjSubset q₀ V_i A_i = padWeightedAdjSubset q₁ V_i A_i := by
  ext p
  by_cases h : p.1 ∈ V_i ∧ p.2 ∈ V_i
  · simp [padWeightedAdjSubset, h]
  · simp [padWeightedAdjSubset, h, mkWeightedShape_zero_eq q₀ q₁]

/-- Subset-inclusion null-node padding $\widetilde{F}_i : U \to \mathbb{R}^2 \cup \{\star\}$ of a
planar node feature function $F_i : V_i \to \mathbb{R}^2$. -/
def padNodeFeatSubset {U : Type*} (V_i : Set U) [DecidablePred (· ∈ V_i)]
    (F_i : V_i → PlanarPoint) (u : U) : ExtendedPlanarPoint :=
  if h : u ∈ V_i then some (F_i ⟨u, h⟩) else none

@[simp] theorem padNodeFeatSubset_of_mem {U : Type*} (V_i : Set U) [DecidablePred (· ∈ V_i)]
    (F_i : V_i → PlanarPoint) {u : U} (hu : u ∈ V_i) :
    padNodeFeatSubset V_i F_i u = some (F_i ⟨u, hu⟩) := by simp [padNodeFeatSubset, hu]
@[simp] theorem padNodeFeatSubset_of_not_mem {U : Type*} (V_i : Set U) [DecidablePred (· ∈ V_i)]
    (F_i : V_i → PlanarPoint) {u : U} (hu : u ∉ V_i) :
    padNodeFeatSubset V_i F_i u = none := by simp [padNodeFeatSubset, hu]
@[simp] theorem padNodeFeatSubset_isSome_iff {U : Type*} (V_i : Set U) [DecidablePred (· ∈ V_i)]
    (F_i : V_i → PlanarPoint) (u : U) :
    (padNodeFeatSubset V_i F_i u).isSome ↔ u ∈ V_i := by
  by_cases hu : u ∈ V_i <;> simp [padNodeFeatSubset, hu]

/-- Subset-padded weighted shape graph $(\widetilde{A}_i, \widetilde{F}_i)$ over an ambient node
set $U$. -/
def padWeightedShapeGraphSubset {U S : Type*} (q₀ : S) (V_i : Set U) [DecidablePred (· ∈ V_i)]
    (G_i : WeightedShapeGraph V_i S) :
    NodeAttributedGraph U (WeightedShape S) ExtendedPlanarPoint where
  adj := padWeightedAdjSubset q₀ V_i G_i.adj
  nodeFeat := padNodeFeatSubset V_i G_i.nodeFeat

@[simp] theorem padWeightedShapeGraphSubset_adj {U S : Type*} (q₀ : S) (V_i : Set U)
    [DecidablePred (· ∈ V_i)] (G_i : WeightedShapeGraph V_i S) :
    (padWeightedShapeGraphSubset q₀ V_i G_i).adj = padWeightedAdjSubset q₀ V_i G_i.adj := by rfl
@[simp] theorem padWeightedShapeGraphSubset_nodeFeat {U S : Type*} (q₀ : S) (V_i : Set U)
    [DecidablePred (· ∈ V_i)] (G_i : WeightedShapeGraph V_i S) :
    (padWeightedShapeGraphSubset q₀ V_i G_i).nodeFeat = padNodeFeatSubset V_i G_i.nodeFeat := by rfl

/-! ### Section 2.4.3: Extended Euclidean divergence $D$ on $\mathbb{R}^2 \cup \{\star\}$ -/

/-- The extended node attribute divergence $D$ on $\mathbb{R}^2 \cup \{\star\}$:
$D(x, y) = \|x - y\|$ for real nodes $x, y \in \mathbb{R}^2$,
$D(\star, \star) = 0$, and $D(x, \star) = D(\star, x) = E$ for $x \in \mathbb{R}^2$. -/
noncomputable def extendedNodeDist (E : ℝ) : Option PlanarPoint → Option PlanarPoint → ℝ
  | some x, some y => dist x y
  | none, none => 0
  | some _, none => E
  | none, some _ => E

@[simp] theorem extendedNodeDist_some_some (E : ℝ) (x y : PlanarPoint) :
    extendedNodeDist E (some x) (some y) = dist x y := by rfl
theorem extendedNodeDist_some_some_eq_norm (E : ℝ) (x y : PlanarPoint) :
    extendedNodeDist E (some x) (some y) = ‖x - y‖ := by
  rw [extendedNodeDist_some_some, dist_eq_norm]
theorem extendedNodeDist_none_none (E : ℝ) : extendedNodeDist E none none = 0 := by rfl
@[simp] theorem extendedNodeDist_some_none (E : ℝ) (x : PlanarPoint) :
    extendedNodeDist E (some x) none = E := by rfl
@[simp] theorem extendedNodeDist_none_some (E : ℝ) (y : PlanarPoint) :
    extendedNodeDist E none (some y) = E := by rfl
@[simp] theorem extendedNodeDist_self (E : ℝ) (x : Option PlanarPoint) :
    extendedNodeDist E x x = 0 := by cases x <;> simp [extendedNodeDist_none_none]

theorem extendedNodeDist_comm (E : ℝ) (x y : Option PlanarPoint) :
    extendedNodeDist E x y = extendedNodeDist E y x := by
  cases x <;> cases y <;> simp [extendedNodeDist, dist_comm]

theorem extendedNodeDist_nonneg {E : ℝ} (hE : 0 ≤ E) (x y : Option PlanarPoint) :
    0 ≤ extendedNodeDist E x y := by
  cases x <;> cases y <;> simp [extendedNodeDist, dist_nonneg, hE]

theorem extendedNodeDist_eq_zero_iff {E : ℝ} (hE : 0 < E) (x y : Option PlanarPoint) :
    extendedNodeDist E x y = 0 ↔ x = y := by
  cases x <;> cases y <;> simp [hE.ne', dist_eq_zero]

/-- Triangle inequality for `extendedNodeDist E` on any triple `(x, y, z)` satisfying the bound
`dist a b ≤ 2 * E` when `x = some a`, `y = none`, and `z = some b`. -/
theorem extendedNodeDist_triangle_of_dist_le_two_mul {E : ℝ} (hE : 0 ≤ E)
    {x y z : Option PlanarPoint}
    (h : ∀ a b : PlanarPoint, x = some a → y = none → z = some b → dist a b ≤ 2 * E) :
    extendedNodeDist E x z ≤ extendedNodeDist E x y + extendedNodeDist E y z := by
  cases x with
  | none =>
    cases y with
    | none => cases z <;> simp
    | some b =>
      cases z with
      | none => simp only [extendedNodeDist]; linarith
      | some c => simp only [extendedNodeDist]; linarith [dist_nonneg (x := b) (y := c)]
  | some a =>
    cases y with
    | none =>
      cases z with
      | none => simp only [extendedNodeDist]; linarith
      | some c =>
        have hac : dist a c ≤ 2 * E := h a c rfl rfl rfl
        simp only [extendedNodeDist]; linarith
    | some b =>
      cases z with
      | none => simp only [extendedNodeDist]; linarith [dist_nonneg (x := a) (y := b)]
      | some c => exact dist_triangle a b c

/-- When `2 * E < dist a c`, the extended node divergence `extendedNodeDist E` violates the
triangle inequality through the null point `none` ($\star$), showing why $D$ is a divergence
rather than a metric in general. -/
theorem extendedNodeDist_not_triangle_of_two_mul_lt {E : ℝ} {a c : PlanarPoint}
    (h : 2 * E < dist a c) :
    extendedNodeDist E (some a) none + extendedNodeDist E none (some c) <
      extendedNodeDist E (some a) (some c) := by
  simp only [extendedNodeDist_some_none, extendedNodeDist_none_some, extendedNodeDist_some_some]
  linarith

/-- The final shape graph matching cost under a node bijection $\sigma : V_0 \simeq V_1$,
combining the weighted shape metric $d_\eta$ on edges with the extended Euclidean divergence
`extendedNodeDist E` on $\mathbb{R}^2 \cup \{\star\}$. -/
noncomputable def weightedShapeGraphMatchCost {V₀ V₁ S : Type*} [Fintype V₀]
    [PseudoMetricSpace S] (η : ℝ) [Fact (0 < η)] (lam E : ℝ)
    (G₀ : NodeAttributedGraph V₀ (WeightedShapeWith η S) (Option PlanarPoint))
    (G₁ : NodeAttributedGraph V₁ (WeightedShapeWith η S) (Option PlanarPoint))
    (σ : V₀ ≃ V₁) : ℝ :=
  graphMatchCost lam (extendedNodeDist E) G₀ G₁ σ

theorem weightedShapeGraphMatchCost_def {V₀ V₁ S : Type*} [Fintype V₀]
    [PseudoMetricSpace S] (η : ℝ) [Fact (0 < η)] (lam E : ℝ)
    (G₀ : NodeAttributedGraph V₀ (WeightedShapeWith η S) (Option PlanarPoint))
    (G₁ : NodeAttributedGraph V₁ (WeightedShapeWith η S) (Option PlanarPoint))
    (σ : V₀ ≃ V₁) :
    weightedShapeGraphMatchCost η lam E G₀ G₁ σ =
      graphMatchCost lam (extendedNodeDist E) G₀ G₁ σ := by rfl

/-- The final shape graph distance $d_{\mathrm{graph}}$ on null-padded weighted shape graphs over a
finite node set $V$. -/
noncomputable def weightedShapeGraphDist {V S : Type*} [Fintype V] [DecidableEq V]
    [PseudoMetricSpace S] (η : ℝ) [Fact (0 < η)] (lam E : ℝ)
    (G₀ G₁ : NodeAttributedGraph V (WeightedShapeWith η S) (Option PlanarPoint)) : ℝ :=
  dGraph lam (extendedNodeDist E) G₀ G₁

theorem weightedShapeGraphDist_def {V S : Type*} [Fintype V] [DecidableEq V]
    [PseudoMetricSpace S] (η : ℝ) [Fact (0 < η)] (lam E : ℝ)
    (G₀ G₁ : NodeAttributedGraph V (WeightedShapeWith η S) (Option PlanarPoint)) :
    weightedShapeGraphDist η lam E G₀ G₁ = dGraph lam (extendedNodeDist E) G₀ G₁ := by rfl

theorem weightedShapeGraphDist_nonneg {V S : Type*} [Fintype V] [DecidableEq V]
    [PseudoMetricSpace S] (η : ℝ) [Fact (0 < η)] (lam E : ℝ)
    (G₀ G₁ : NodeAttributedGraph V (WeightedShapeWith η S) (Option PlanarPoint)) :
    0 ≤ weightedShapeGraphDist η lam E G₀ G₁ := by
  rw [weightedShapeGraphDist_def]; exact dGraph_nonneg lam (extendedNodeDist E) G₀ G₁
@[simp] theorem weightedShapeGraphDist_self {V S : Type*} [Fintype V] [DecidableEq V]
    [PseudoMetricSpace S] (η : ℝ) [Fact (0 < η)] (lam E : ℝ)
    (G : NodeAttributedGraph V (WeightedShapeWith η S) (Option PlanarPoint)) :
    weightedShapeGraphDist η lam E G G = 0 := by
  rw [weightedShapeGraphDist_def]
  exact dGraph_self lam (extendedNodeDist E) (extendedNodeDist_self E) G
theorem weightedShapeGraphDist_comm {V S : Type*} [Fintype V] [DecidableEq V]
    [PseudoMetricSpace S] (η : ℝ) [Fact (0 < η)] (lam E : ℝ)
    (G₀ G₁ : NodeAttributedGraph V (WeightedShapeWith η S) (Option PlanarPoint)) :
    weightedShapeGraphDist η lam E G₀ G₁ = weightedShapeGraphDist η lam E G₁ G₀ := by
  rw [weightedShapeGraphDist_def, weightedShapeGraphDist_def]
  exact dGraph_comm lam (extendedNodeDist E) (extendedNodeDist_comm E) G₀ G₁
@[simp] theorem weightedShapeGraphDist_one_eq_edgeGraphMatchDist {V S : Type*} [Fintype V]
    [DecidableEq V] [PseudoMetricSpace S] (η : ℝ) [Fact (0 < η)] (E : ℝ)
    (G₀ G₁ : NodeAttributedGraph V (WeightedShapeWith η S) (Option PlanarPoint)) :
    weightedShapeGraphDist η 1 E G₀ G₁ = edgeGraphMatchDist G₀.adj G₁.adj := by
  rw [weightedShapeGraphDist_def]
  exact dGraph_one_eq_edgeGraphMatchDist (extendedNodeDist E) G₀ G₁

private theorem sqrt_weighted_add_le_aux {lam A₀ A₁ A₂ B₀ B₁ B₂ : ℝ}
    (hlam : lam ∈ Icc (0 : ℝ) 1)
    (hA₀ : 0 ≤ A₀) (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) (hA : A₂ ≤ A₀ + A₁)
    (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) (hB : B₂ ≤ B₀ + B₁) :
    Real.sqrt (lam * A₂ ^ 2 + (1 - lam) * B₂ ^ 2) ≤
      Real.sqrt (lam * A₀ ^ 2 + (1 - lam) * B₀ ^ 2) +
        Real.sqrt (lam * A₁ ^ 2 + (1 - lam) * B₁ ^ 2) := by
  have h0 : 0 ≤ lam := hlam.1
  have h1 : 0 ≤ 1 - lam := sub_nonneg.mpr hlam.2
  have hU₀ : 0 ≤ lam * A₀ ^ 2 + (1 - lam) * B₀ ^ 2 := by positivity
  have hU₁ : 0 ≤ lam * A₁ ^ 2 + (1 - lam) * B₁ ^ 2 := by positivity
  have hcs : lam * A₀ * A₁ + (1 - lam) * B₀ * B₁ ≤
      Real.sqrt (lam * A₀ ^ 2 + (1 - lam) * B₀ ^ 2) *
        Real.sqrt (lam * A₁ ^ 2 + (1 - lam) * B₁ ^ 2) := by
    rw [← Real.sqrt_mul hU₀]
    exact Real.le_sqrt_of_sq_le
      (by nlinarith [mul_nonneg (mul_nonneg h0 h1) (sq_nonneg (A₀ * B₁ - B₀ * A₁))])
  refine Real.sqrt_le_iff.mpr ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
  nlinarith [Real.sq_sqrt hU₀, Real.sq_sqrt hU₁,
    mul_le_mul_of_nonneg_left (show A₂ ^ 2 ≤ (A₀ + A₁) ^ 2 by nlinarith) h0,
    mul_le_mul_of_nonneg_left (show B₂ ^ 2 ≤ (B₀ + B₁) ^ 2 by nlinarith) h1]

private theorem weightedShapeGraphMatchCost_triangle {V S : Type*} [Fintype V]
    [PseudoMetricSpace S] (η : ℝ) [Fact (0 < η)] {lam E : ℝ}
    (hlam : lam ∈ Icc (0 : ℝ) 1) (hE : 0 ≤ E)
    (G₀ G₁ G₂ : NodeAttributedGraph V (WeightedShapeWith η S) (Option PlanarPoint))
    (hbound : ∀ i k : V, ∀ a c : PlanarPoint,
      G₀.nodeFeat i = some a → G₂.nodeFeat k = some c → dist a c ≤ 2 * E)
    (σ₀₁ σ₁₂ : Equiv.Perm V) :
    graphMatchCost lam (extendedNodeDist E) G₀ G₂ (σ₀₁.trans σ₁₂) ≤
      graphMatchCost lam (extendedNodeDist E) G₀ G₁ σ₀₁ +
        graphMatchCost lam (extendedNodeDist E) G₁ G₂ σ₁₂ := by
  let u : PiLp 2 (fun _ : V ↦ ℝ) :=
    WithLp.toLp 2 (fun i : V ↦ extendedNodeDist E (G₀.nodeFeat i) (G₁.nodeFeat (σ₀₁ i)))
  let v : PiLp 2 (fun _ : V ↦ ℝ) :=
    WithLp.toLp 2
      (fun i : V ↦ extendedNodeDist E (G₁.nodeFeat (σ₀₁ i)) (G₂.nodeFeat (σ₁₂ (σ₀₁ i))))
  let w : PiLp 2 (fun _ : V ↦ ℝ) :=
    WithLp.toLp 2 (fun i : V ↦ extendedNodeDist E (G₀.nodeFeat i) (G₂.nodeFeat (σ₁₂ (σ₀₁ i))))
  have hu_sq :
      ‖u‖ ^ 2 = ∑ i : V, extendedNodeDist E (G₀.nodeFeat i) (G₁.nodeFeat (σ₀₁ i)) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]; simp [u]
  have hv_sq :
      ‖v‖ ^ 2 = ∑ j : V, extendedNodeDist E (G₁.nodeFeat j) (G₂.nodeFeat (σ₁₂ j)) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simpa [v] using
      Equiv.sum_comp σ₀₁ (fun j ↦ extendedNodeDist E (G₁.nodeFeat j) (G₂.nodeFeat (σ₁₂ j)) ^ 2)
  have hw_sq :
      ‖w‖ ^ 2 =
        ∑ i : V, extendedNodeDist E (G₀.nodeFeat i) (G₂.nodeFeat ((σ₀₁.trans σ₁₂) i)) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]; simp [w]
  have hw_le_uv : ‖w‖ ≤ ‖u‖ + ‖v‖ := by
    have hsum_le : ‖w‖ ^ 2 ≤ ‖u + v‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      simp only [w, u, v, WithLp.ofLp_add, Pi.add_apply, Real.norm_eq_abs, sq_abs]
      have h0 : 0 ≤ extendedNodeDist E (G₀.nodeFeat i) (G₂.nodeFeat (σ₁₂ (σ₀₁ i))) :=
        extendedNodeDist_nonneg hE _ _
      have h1 := extendedNodeDist_triangle_of_dist_le_two_mul hE
        (x := G₀.nodeFeat i) (y := G₁.nodeFeat (σ₀₁ i)) (z := G₂.nodeFeat (σ₁₂ (σ₀₁ i)))
        fun a c ha _ hc ↦ hbound i (σ₁₂ (σ₀₁ i)) a c ha hc
      nlinarith
    have hnorm_le : ‖w‖ ≤ ‖u + v‖ := by
      rw [← Real.sqrt_sq (norm_nonneg w), ← Real.sqrt_sq (norm_nonneg (u + v))]
      exact Real.sqrt_le_sqrt hsum_le
    exact hnorm_le.trans (norm_add_le u v)
  rw [graphMatchCost_def, graphMatchCost_def, graphMatchCost_def,
    ← edgeMatchCost_sq, ← edgeMatchCost_sq, ← edgeMatchCost_sq, ← hu_sq, ← hv_sq, ← hw_sq]
  exact sqrt_weighted_add_le_aux hlam
    (edgeMatchCost_nonneg _ _ _) (edgeMatchCost_nonneg _ _ _) (edgeMatchCost_nonneg _ _ _)
    (edgeMatchCost_triangle G₀.adj G₁.adj G₂.adj σ₀₁ σ₁₂)
    (norm_nonneg u) (norm_nonneg v) (norm_nonneg w) hw_le_uv

/-- Conditional triangle inequality for `weightedShapeGraphDist`: when `lam ∈ [0, 1]`, `0 ≤ E`,
and every pair of real node features across `G₀` and `G₂` satisfies `dist a c ≤ 2 * E`,
`weightedShapeGraphDist η lam E` satisfies the triangle inequality across `(G₀, G₁, G₂)`. -/
theorem weightedShapeGraphDist_triangle {V S : Type*} [Fintype V] [DecidableEq V]
    [PseudoMetricSpace S] (η : ℝ) [Fact (0 < η)] {lam E : ℝ}
    (hlam : lam ∈ Icc (0 : ℝ) 1) (hE : 0 ≤ E)
    (G₀ G₁ G₂ : NodeAttributedGraph V (WeightedShapeWith η S) (Option PlanarPoint))
    (hbound : ∀ i k : V, ∀ a c : PlanarPoint,
      G₀.nodeFeat i = some a → G₂.nodeFeat k = some c → dist a c ≤ 2 * E) :
    weightedShapeGraphDist η lam E G₀ G₂ ≤
      weightedShapeGraphDist η lam E G₀ G₁ + weightedShapeGraphDist η lam E G₁ G₂ := by
  rw [weightedShapeGraphDist_def, weightedShapeGraphDist_def, weightedShapeGraphDist_def]
  obtain ⟨σ₀₁, h₀₁⟩ := exists_perm_dGraph_eq lam (extendedNodeDist E) G₀ G₁
  obtain ⟨σ₁₂, h₁₂⟩ := exists_perm_dGraph_eq lam (extendedNodeDist E) G₁ G₂
  rw [h₀₁, h₁₂]
  exact (dGraph_le_graphMatchCost lam (extendedNodeDist E) G₀ G₂ (σ₀₁.trans σ₁₂)).trans
    (weightedShapeGraphMatchCost_triangle η hlam hE G₀ G₁ G₂ hbound σ₀₁ σ₁₂)

/-- Right-relabeling invariance of `weightedShapeGraphDist` under any node permutation
$\tau \in S_V$. -/
@[simp] theorem weightedShapeGraphDist_perm_right {V S : Type*} [Fintype V] [DecidableEq V]
    [PseudoMetricSpace S] (η : ℝ) [Fact (0 < η)] (lam E : ℝ)
    (G₀ G₁ : NodeAttributedGraph V (WeightedShapeWith η S) (Option PlanarPoint))
    (τ : Equiv.Perm V) :
    weightedShapeGraphDist η lam E G₀
        ⟨fun p : V × V ↦ G₁.adj (τ p.1, τ p.2), fun i : V ↦ G₁.nodeFeat (τ i)⟩ =
      weightedShapeGraphDist η lam E G₀ G₁ := by
  rw [weightedShapeGraphDist_def, weightedShapeGraphDist_def]
  let G₁τ : NodeAttributedGraph V (WeightedShapeWith η S) (Option PlanarPoint) :=
    ⟨fun p : V × V ↦ G₁.adj (τ p.1, τ p.2), fun i : V ↦ G₁.nodeFeat (τ i)⟩
  have hcost (σ : Equiv.Perm V) :
      graphMatchCost lam (extendedNodeDist E) G₀ G₁τ σ =
        graphMatchCost lam (extendedNodeDist E) G₀ G₁ (σ.trans τ) := by
    rw [graphMatchCost_def, graphMatchCost_def]; rfl
  change dGraph lam (extendedNodeDist E) G₀ G₁τ = dGraph lam (extendedNodeDist E) G₀ G₁
  refine le_antisymm ?_ ?_
  · obtain ⟨σ, hσ⟩ := exists_perm_dGraph_eq lam (extendedNodeDist E) G₀ G₁
    have hστ : (σ.trans τ.symm).trans τ = σ := by ext x; simp
    rw [hσ, ← hστ, ← hcost (σ.trans τ.symm)]
    exact dGraph_le_graphMatchCost lam (extendedNodeDist E) G₀ G₁τ (σ.trans τ.symm)
  · obtain ⟨σ, hσ⟩ := exists_perm_dGraph_eq lam (extendedNodeDist E) G₀ G₁τ
    rw [hσ, hcost σ]
    exact dGraph_le_graphMatchCost lam (extendedNodeDist E) G₀ G₁ (σ.trans τ)

/-! ### Section 2.4.2: Quadratic assignment formulation and edge affinity matrix $K$ -/

/-- Vectorization $\mathrm{vec}(P) : V_0 \times V_1 \to \mathbb{R}$ of a matching matrix
$P \in \mathbb{R}^{V_0 \times V_1}$, indexed by node pairs $(a, j) \in V_0 \times V_1$. -/
def vecMatrix {V₀ V₁ : Type*} (P : Matrix V₀ V₁ ℝ) : V₀ × V₁ → ℝ := fun p ↦ P p.1 p.2

@[simp] theorem vecMatrix_apply {V₀ V₁ : Type*} (P : Matrix V₀ V₁ ℝ) (p : V₀ × V₁) :
    vecMatrix P p = P p.1 p.2 := by rfl

/-- The Quadratic Assignment Problem (QAP) objective $\mathrm{vec}(P)^T K \, \mathrm{vec}(P)$ of
Equation (5) (`main.tex` line 370). -/
def qapObjective {V : Type*} [Fintype V] (K : Matrix (V × V) (V × V) ℝ) (P : Matrix V V ℝ) :
    ℝ :=
  ∑ p : V × V, ∑ q : V × V, vecMatrix P p * K p q * vecMatrix P q

/-- `qapObjective K P` is equal to the standard matrix-vector bilinear form
$\mathrm{vec}(P) \cdot (K \, \mathrm{vec}(P))$. -/
theorem qapObjective_eq_dotProduct_mulVec {V : Type*} [Fintype V]
    (K : Matrix (V × V) (V × V) ℝ) (P : Matrix V V ℝ) :
    qapObjective K P = dotProduct (vecMatrix P) (K.mulVec (vecMatrix P)) := by
  simp only [qapObjective, dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  ring

/-- Evaluating the QAP objective (5) at a Mathlib permutation matrix `σ.permMatrix ℝ`
collapses the $n^4$-term sum over $(V \times V)^2$ to the $n^2$-term sum of affinities over matched
node pairs $(a, \sigma(a))$ and $(b, \sigma(b))$. -/
theorem qapObjective_permMatrix_eq_sum {V : Type*} [Fintype V] [DecidableEq V]
    (K : Matrix (V × V) (V × V) ℝ) (σ : Equiv.Perm V) :
    qapObjective K (σ.permMatrix ℝ) = ∑ a : V, ∑ b : V, K (a, σ a) (b, σ b) := by
  unfold qapObjective
  simp_rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_eq_single (σ a)]
  · refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.sum_eq_single (σ b)]
    · simp [vecMatrix, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]
    · intro k _ hk; simp [vecMatrix, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, hk.symm]
    · intro h; exact False.elim (h (Finset.mem_univ (σ b)))
  · intro j _ hj
    refine Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
    simp [vecMatrix, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, hj.symm]
  · intro h; exact False.elim (h (Finset.mem_univ (σ a)))

/-- Decomposition of the QAP objective at a permutation matrix `σ.permMatrix ℝ` into off-diagonal
edge pair affinities ($a \neq b$) and diagonal node pair affinities ($a = b$). -/
theorem qapObjective_permMatrix_eq_offDiag_add_diag {V : Type*} [Fintype V] [DecidableEq V]
    (K : Matrix (V × V) (V × V) ℝ) (σ : Equiv.Perm V) :
    qapObjective K (σ.permMatrix ℝ) =
      (∑ a : V, ∑ b ∈ Finset.univ.erase a, K (a, σ a) (b, σ b)) +
        ∑ a : V, K (a, σ a) (a, σ a) := by
  rw [qapObjective_permMatrix_eq_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  exact (Finset.sum_erase_add Finset.univ (fun b ↦ K (a, σ a) (b, σ b)) (Finset.mem_univ a)).symm

/-- The maximum pairwise weighted shape distance
$\max_{c, \ell, d, m} d_\eta(([q^0_{cd}], w^0_{cd}), ([q^1_{\ell m}], w^1_{\ell m}))$ appearing in
the denominator of the edge affinity formula. -/
noncomputable def maxPairwiseEdgeDist {V S : Type*} [Fintype V] [Nonempty V]
    [PseudoMetricSpace S] (η : ℝ) (A₀ A₁ : V × V → WeightedShape S) : ℝ :=
  (Finset.univ : Finset ((V × V) × (V × V))).sup' Finset.univ_nonempty
    (fun p ↦ weightedShapeDist η (A₀ p.1) (A₁ p.2))

theorem maxPairwiseEdgeDist_def {V S : Type*} [Fintype V] [Nonempty V]
    [PseudoMetricSpace S] (η : ℝ) (A₀ A₁ : V × V → WeightedShape S) :
    maxPairwiseEdgeDist η A₀ A₁ =
      (Finset.univ : Finset ((V × V) × (V × V))).sup' Finset.univ_nonempty
        (fun p ↦ weightedShapeDist η (A₀ p.1) (A₁ p.2)) := by rfl

theorem weightedShapeDist_le_maxPairwiseEdgeDist {V S : Type*} [Fintype V] [Nonempty V]
    [PseudoMetricSpace S] (η : ℝ) (A₀ A₁ : V × V → WeightedShape S) (p q : V × V) :
    weightedShapeDist η (A₀ p) (A₁ q) ≤ maxPairwiseEdgeDist η A₀ A₁ := by
  rw [maxPairwiseEdgeDist_def]
  exact Finset.le_sup' (f := fun r : (V × V) × (V × V) ↦ weightedShapeDist η (A₀ r.1) (A₁ r.2))
    (Finset.mem_univ (p, q))

theorem maxPairwiseEdgeDist_nonneg {V S : Type*} [Fintype V] [Nonempty V]
    [PseudoMetricSpace S] {η : ℝ} (hη : 0 < η) (A₀ A₁ : V × V → WeightedShape S) :
    0 ≤ maxPairwiseEdgeDist η A₀ A₁ := by
  inhabit V
  exact (weightedShapeDist_nonneg hη (A₀ (default, default)) (A₁ (default, default))).trans
    (weightedShapeDist_le_maxPairwiseEdgeDist η A₀ A₁ (default, default) (default, default))

/-- Edge affinity entry $k_{ajbk}$ for $p = (a, j)$ and $q = (b, k)$:
equals $\lambda \left(1 - d_\eta(A_0(a, b), A_1(j, k)) / d_{\max}\right)$ when both
$w^0_{ab} > 0$ and $w^1_{jk} > 0$ (real edges), and $0$ otherwise. -/
noncomputable def edgeAffinityEntry {V S : Type*} [PseudoMetricSpace S]
    (lam η dMax : ℝ) (A₀ A₁ : V × V → WeightedShape S) (p q : V × V) : ℝ :=
  if 0 < (A₀ (p.1, q.1)).weight ∧ 0 < (A₁ (p.2, q.2)).weight then
    lam * (1 - weightedShapeDist η (A₀ (p.1, q.1)) (A₁ (p.2, q.2)) / dMax)
  else 0

/-- The edge affinity matrix $K = (k_{ajbk}) \in \mathbb{R}^{(V \times V) \times (V \times V)}$
with normalization denominator `dMax`. -/
noncomputable def edgeAffinityMatrix {V S : Type*} [PseudoMetricSpace S]
    (lam η dMax : ℝ) (A₀ A₁ : V × V → WeightedShape S) : Matrix (V × V) (V × V) ℝ :=
  edgeAffinityEntry lam η dMax A₀ A₁

theorem edgeAffinityMatrix_def {V S : Type*} [PseudoMetricSpace S]
    (lam η dMax : ℝ) (A₀ A₁ : V × V → WeightedShape S) :
    edgeAffinityMatrix lam η dMax A₀ A₁ = edgeAffinityEntry lam η dMax A₀ A₁ := by rfl

@[simp] theorem edgeAffinityMatrix_apply {V S : Type*} [PseudoMetricSpace S]
    (lam η dMax : ℝ) (A₀ A₁ : V × V → WeightedShape S) (p q : V × V) :
    edgeAffinityMatrix lam η dMax A₀ A₁ p q = edgeAffinityEntry lam η dMax A₀ A₁ p q := by rfl

@[simp] theorem edgeAffinityEntry_of_pos_weights {V S : Type*} [PseudoMetricSpace S]
    (lam η dMax : ℝ) (A₀ A₁ : V × V → WeightedShape S) {a j b k : V}
    (hw₀ : 0 < (A₀ (a, b)).weight) (hw₁ : 0 < (A₁ (j, k)).weight) :
    edgeAffinityEntry lam η dMax A₀ A₁ (a, j) (b, k) =
      lam * (1 - weightedShapeDist η (A₀ (a, b)) (A₁ (j, k)) / dMax) := by
  simp [edgeAffinityEntry, hw₀, hw₁]
@[simp] theorem edgeAffinityEntry_of_weight_left_eq_zero {V S : Type*} [PseudoMetricSpace S]
    (lam η dMax : ℝ) (A₀ A₁ : V × V → WeightedShape S) {a j b k : V}
    (hw₀ : (A₀ (a, b)).weight = 0) :
    edgeAffinityEntry lam η dMax A₀ A₁ (a, j) (b, k) = 0 := by simp [edgeAffinityEntry, hw₀]
@[simp] theorem edgeAffinityEntry_of_weight_right_eq_zero {V S : Type*} [PseudoMetricSpace S]
    (lam η dMax : ℝ) (A₀ A₁ : V × V → WeightedShape S) {a j b k : V}
    (hw₁ : (A₁ (j, k)).weight = 0) :
    edgeAffinityEntry lam η dMax A₀ A₁ (a, j) (b, k) = 0 := by simp [edgeAffinityEntry, hw₁]

/-- If $A_0$ (or $A_1$) has no self-loops ($(A_0(a, a)).\mathrm{weight} = 0$), then the edge
affinity matrix $K$ has zeros along its diagonal: $k_{ajaj} = 0$. -/
theorem edgeAffinityEntry_diag_of_no_selfLoops {V S : Type*} [PseudoMetricSpace S]
    (lam η dMax : ℝ) (A₀ A₁ : V × V → WeightedShape S)
    (hloop : (∀ a : V, (A₀ (a, a)).weight = 0) ∨ (∀ j : V, (A₁ (j, j)).weight = 0))
    (p : V × V) : edgeAffinityEntry lam η dMax A₀ A₁ p p = 0 := by
  rcases p with ⟨a, j⟩
  rcases hloop with h₀ | h₁
  · exact edgeAffinityEntry_of_weight_left_eq_zero lam η dMax A₀ A₁ (h₀ a)
  · exact edgeAffinityEntry_of_weight_right_eq_zero lam η dMax A₀ A₁ (h₁ j)

/-- Nonnegativity of `edgeAffinityEntry` when `0 ≤ lam`, `0 < dMax`, and the edge distance does not
exceed `dMax`. -/
theorem edgeAffinityEntry_nonneg {V S : Type*} [PseudoMetricSpace S]
    {lam η dMax : ℝ} (hlam : 0 ≤ lam) (hdMax : 0 < dMax)
    (A₀ A₁ : V × V → WeightedShape S) (p q : V × V)
    (hdist : weightedShapeDist η (A₀ (p.1, q.1)) (A₁ (p.2, q.2)) ≤ dMax) :
    0 ≤ edgeAffinityEntry lam η dMax A₀ A₁ p q := by
  unfold edgeAffinityEntry
  split_ifs with h
  · exact mul_nonneg hlam (sub_nonneg.mpr ((div_le_one hdMax).mpr hdist))
  · exact le_rfl

/-- Upper bound `edgeAffinityEntry ≤ lam` when `0 ≤ lam`, `0 < η`, and `0 ≤ dMax`. -/
theorem edgeAffinityEntry_le_lam {V S : Type*} [PseudoMetricSpace S]
    {lam η dMax : ℝ} (hlam : 0 ≤ lam) (hη : 0 < η) (hdMax : 0 ≤ dMax)
    (A₀ A₁ : V × V → WeightedShape S) (p q : V × V) :
    edgeAffinityEntry lam η dMax A₀ A₁ p q ≤ lam := by
  unfold edgeAffinityEntry
  split_ifs with h
  · have hdiv : 0 ≤ weightedShapeDist η (A₀ (p.1, q.1)) (A₁ (p.2, q.2)) / dMax :=
      div_nonneg (weightedShapeDist_nonneg hη _ _) hdMax
    nlinarith
  · exact hlam

/-- Anti-monotonicity of `edgeAffinityEntry` in the weighted shape distance:
smaller edge distance yields larger or equal matching affinity. -/
theorem edgeAffinityEntry_le_edgeAffinityEntry_of_dist_le {V S : Type*} [PseudoMetricSpace S]
    {lam η dMax : ℝ} (hlam : 0 ≤ lam) (hdMax : 0 < dMax)
    (A₀ A₁ : V × V → WeightedShape S) {p₁ q₁ p₂ q₂ : V × V}
    (hw₁ : 0 < (A₀ (p₁.1, q₁.1)).weight ∧ 0 < (A₁ (p₁.2, q₁.2)).weight)
    (hw₂ : 0 < (A₀ (p₂.1, q₂.1)).weight ∧ 0 < (A₁ (p₂.2, q₂.2)).weight)
    (hdist :
      weightedShapeDist η (A₀ (p₁.1, q₁.1)) (A₁ (p₁.2, q₁.2)) ≤
        weightedShapeDist η (A₀ (p₂.1, q₂.1)) (A₁ (p₂.2, q₂.2))) :
    edgeAffinityEntry lam η dMax A₀ A₁ p₂ q₂ ≤
      edgeAffinityEntry lam η dMax A₀ A₁ p₁ q₁ := by
  simp only [edgeAffinityEntry, hw₁, hw₂, and_self, ↓reduceIte]
  have hdiv := div_le_div_of_nonneg_right hdist hdMax.le
  nlinarith

/-- For real edges at distance zero, `edgeAffinityEntry` attains its maximum value `lam`. -/
theorem edgeAffinityEntry_eq_lam_of_dist_eq_zero {V S : Type*} [PseudoMetricSpace S]
    (lam η dMax : ℝ) (A₀ A₁ : V × V → WeightedShape S) {p q : V × V}
    (hw : 0 < (A₀ (p.1, q.1)).weight ∧ 0 < (A₁ (p.2, q.2)).weight)
    (hdist : weightedShapeDist η (A₀ (p.1, q.1)) (A₁ (p.2, q.2)) = 0) :
    edgeAffinityEntry lam η dMax A₀ A₁ p q = lam := by simp [edgeAffinityEntry, hw, hdist]

/-- For real edges whose distance equals `dMax ≠ 0`, `edgeAffinityEntry` vanishes. -/
theorem edgeAffinityEntry_eq_zero_of_dist_eq_dMax {V S : Type*} [PseudoMetricSpace S]
    (lam η : ℝ) {dMax : ℝ} (hdMax : dMax ≠ 0)
    (A₀ A₁ : V × V → WeightedShape S) {p q : V × V}
    (hw : 0 < (A₀ (p.1, q.1)).weight ∧ 0 < (A₁ (p.2, q.2)).weight)
    (hdist : weightedShapeDist η (A₀ (p.1, q.1)) (A₁ (p.2, q.2)) = dMax) :
    edgeAffinityEntry lam η dMax A₀ A₁ p q = 0 := by
  simp [edgeAffinityEntry, hw, hdist, div_self hdMax]

/-- Canonical edge affinity matrix $K \in \mathbb{R}^{(V \times V) \times (V \times V)}$,
normalizing pairwise weighted shape distances by `maxPairwiseEdgeDist η A₀ A₁`. -/
noncomputable def canonicalEdgeAffinityMatrix {V S : Type*} [Fintype V] [Nonempty V]
    [PseudoMetricSpace S] (lam η : ℝ) (A₀ A₁ : V × V → WeightedShape S) :
    Matrix (V × V) (V × V) ℝ :=
  edgeAffinityMatrix lam η (maxPairwiseEdgeDist η A₀ A₁) A₀ A₁

theorem canonicalEdgeAffinityMatrix_def {V S : Type*} [Fintype V] [Nonempty V]
    [PseudoMetricSpace S] (lam η : ℝ) (A₀ A₁ : V × V → WeightedShape S) :
    canonicalEdgeAffinityMatrix lam η A₀ A₁ =
      edgeAffinityMatrix lam η (maxPairwiseEdgeDist η A₀ A₁) A₀ A₁ := by rfl

@[simp] theorem canonicalEdgeAffinityMatrix_apply {V S : Type*} [Fintype V] [Nonempty V]
    [PseudoMetricSpace S] (lam η : ℝ) (A₀ A₁ : V × V → WeightedShape S) (p q : V × V) :
    canonicalEdgeAffinityMatrix lam η A₀ A₁ p q =
      edgeAffinityEntry lam η (maxPairwiseEdgeDist η A₀ A₁) A₀ A₁ p q := by rfl

/-- Entries of `canonicalEdgeAffinityMatrix` are nonnegative whenever `0 ≤ lam` and
`0 < maxPairwiseEdgeDist η A₀ A₁`. -/
theorem canonicalEdgeAffinityMatrix_nonneg {V S : Type*} [Fintype V] [Nonempty V]
    [PseudoMetricSpace S] {lam η : ℝ} (hlam : 0 ≤ lam)
    (A₀ A₁ : V × V → WeightedShape S) (hdMax : 0 < maxPairwiseEdgeDist η A₀ A₁)
    (p q : V × V) :
    0 ≤ canonicalEdgeAffinityMatrix lam η A₀ A₁ p q := by
  rw [canonicalEdgeAffinityMatrix_apply]
  exact edgeAffinityEntry_nonneg hlam hdMax A₀ A₁ p q
    (weightedShapeDist_le_maxPairwiseEdgeDist η A₀ A₁ (p.1, q.1) (p.2, q.2))

/-- Entries of `canonicalEdgeAffinityMatrix` never exceed `lam` when `0 ≤ lam` and `0 < η`. -/
theorem canonicalEdgeAffinityMatrix_le_lam {V S : Type*} [Fintype V] [Nonempty V]
    [PseudoMetricSpace S] {lam η : ℝ} (hlam : 0 ≤ lam) (hη : 0 < η)
    (A₀ A₁ : V × V → WeightedShape S) (p q : V × V) :
    canonicalEdgeAffinityMatrix lam η A₀ A₁ p q ≤ lam := by
  rw [canonicalEdgeAffinityMatrix_apply]
  exact edgeAffinityEntry_le_lam hlam hη (maxPairwiseEdgeDist_nonneg hη A₀ A₁) A₀ A₁ p q

/-- If $A_0$ or $A_1$ has no self-loops, `canonicalEdgeAffinityMatrix` vanishes along its
diagonal. -/
theorem canonicalEdgeAffinityMatrix_diag_of_no_selfLoops {V S : Type*} [Fintype V] [Nonempty V]
    [PseudoMetricSpace S] (lam η : ℝ) (A₀ A₁ : V × V → WeightedShape S)
    (hloop : (∀ a : V, (A₀ (a, a)).weight = 0) ∨ (∀ j : V, (A₁ (j, j)).weight = 0))
    (p : V × V) :
    canonicalEdgeAffinityMatrix lam η A₀ A₁ p p = 0 := by
  rw [canonicalEdgeAffinityMatrix_apply]
  exact edgeAffinityEntry_diag_of_no_selfLoops lam η (maxPairwiseEdgeDist η A₀ A₁) A₀ A₁ hloop p

/-! ### Section 2.4.3: Node-attributed graph matching and augmented affinity matrix -/

/-- Diagonal node-matching affinity $k_{ajaj}$:
* $(1 - \lambda)$ if both $v^0_a$ and $v^1_j$ are null nodes (`none`);
* $(1 - \lambda)\left(1 - \|x - y\| / D_{\max}\right)$ if both $v^0_a$ and $v^1_j$ are real nodes
  with positions $x, y \in \mathbb{R}^2$;
* $(1 - \lambda)\left(1 - e \cdot M / D_{\max}\right)$ if one is a real node and the other is a
  null node. -/
noncomputable def nodeAffinityDiag {V : Type*} (lam e M nodeDMax : ℝ)
    (F₀ F₁ : V → Option PlanarPoint) (a j : V) : ℝ :=
  match F₀ a, F₁ j with
  | none, none => 1 - lam
  | some x, some y => (1 - lam) * (1 - dist x y / nodeDMax)
  | some _, none => (1 - lam) * (1 - e * M / nodeDMax)
  | none, some _ => (1 - lam) * (1 - e * M / nodeDMax)

@[simp] theorem nodeAffinityDiag_of_none_none {V : Type*} (lam e M nodeDMax : ℝ)
    (F₀ F₁ : V → Option PlanarPoint) {a j : V} (ha : F₀ a = none) (hj : F₁ j = none) :
    nodeAffinityDiag lam e M nodeDMax F₀ F₁ a j = 1 - lam := by simp [nodeAffinityDiag, ha, hj]
@[simp] theorem nodeAffinityDiag_of_some_some {V : Type*} (lam e M nodeDMax : ℝ)
    (F₀ F₁ : V → Option PlanarPoint) {a j : V} {x y : PlanarPoint}
    (ha : F₀ a = some x) (hj : F₁ j = some y) :
    nodeAffinityDiag lam e M nodeDMax F₀ F₁ a j = (1 - lam) * (1 - dist x y / nodeDMax) := by
  simp [nodeAffinityDiag, ha, hj]
@[simp] theorem nodeAffinityDiag_of_some_none {V : Type*} (lam e M nodeDMax : ℝ)
    (F₀ F₁ : V → Option PlanarPoint) {a j : V} {x : PlanarPoint}
    (ha : F₀ a = some x) (hj : F₁ j = none) :
    nodeAffinityDiag lam e M nodeDMax F₀ F₁ a j = (1 - lam) * (1 - e * M / nodeDMax) := by
  simp [nodeAffinityDiag, ha, hj]
@[simp] theorem nodeAffinityDiag_of_none_some {V : Type*} (lam e M nodeDMax : ℝ)
    (F₀ F₁ : V → Option PlanarPoint) {a j : V} {y : PlanarPoint}
    (ha : F₀ a = none) (hj : F₁ j = some y) :
    nodeAffinityDiag lam e M nodeDMax F₀ F₁ a j = (1 - lam) * (1 - e * M / nodeDMax) := by
  simp [nodeAffinityDiag, ha, hj]

/-- Anti-monotonicity of `nodeAffinityDiag` in the Euclidean distance between real nodes:
closer real node positions yield higher matching affinity. -/
theorem nodeAffinityDiag_le_of_dist_le {V : Type*} {lam : ℝ} (hlam : lam ≤ 1)
    (e M : ℝ) {nodeDMax : ℝ} (hDMax : 0 < nodeDMax)
    (F₀ F₁ : V → Option PlanarPoint) {a₁ j₁ a₂ j₂ : V} {x₁ y₁ x₂ y₂ : PlanarPoint}
    (ha₁ : F₀ a₁ = some x₁) (hj₁ : F₁ j₁ = some y₁)
    (ha₂ : F₀ a₂ = some x₂) (hj₂ : F₁ j₂ = some y₂)
    (hdist : dist x₁ y₁ ≤ dist x₂ y₂) :
    nodeAffinityDiag lam e M nodeDMax F₀ F₁ a₂ j₂ ≤
      nodeAffinityDiag lam e M nodeDMax F₀ F₁ a₁ j₁ := by
  rw [nodeAffinityDiag_of_some_some _ _ _ _ _ _ ha₁ hj₁,
    nodeAffinityDiag_of_some_some _ _ _ _ _ _ ha₂ hj₂]
  have h1 : 0 ≤ 1 - lam := sub_nonneg.mpr hlam
  have hdiv := div_le_div_of_nonneg_right hdist hDMax.le
  nlinarith

/-- The finite set of real-node pairs $(a, j) \in V \times V$ for which both $\widetilde{F}_0(a)$
and $\widetilde{F}_1(j)$ are real nodes (`isSome`). -/
def realNodePairs {V : Type*} [Fintype V] (F₀ F₁ : V → Option PlanarPoint) : Finset (V × V) :=
  Finset.univ.filter (fun p : V × V ↦ (F₀ p.1).isSome ∧ (F₁ p.2).isSome)

@[simp] theorem mem_realNodePairs_iff {V : Type*} [Fintype V] (F₀ F₁ : V → Option PlanarPoint)
    (p : V × V) : p ∈ realNodePairs F₀ F₁ ↔ (F₀ p.1).isSome ∧ (F₁ p.2).isSome := by
  simp [realNodePairs]

/-- The sample mean Euclidean distance $M = M(V_0, V_1)$ between real nodes of the two shape
graphs. -/
noncomputable def meanRealNodeDist {V : Type*} [Fintype V]
    (F₀ F₁ : V → Option PlanarPoint) : ℝ :=
  (∑ p ∈ realNodePairs F₀ F₁, extendedNodeDist 0 (F₀ p.1) (F₁ p.2)) /
    (realNodePairs F₀ F₁).card

theorem meanRealNodeDist_def {V : Type*} [Fintype V] (F₀ F₁ : V → Option PlanarPoint) :
    meanRealNodeDist F₀ F₁ =
      (∑ p ∈ realNodePairs F₀ F₁, extendedNodeDist 0 (F₀ p.1) (F₁ p.2)) /
        (realNodePairs F₀ F₁).card := by rfl

theorem meanRealNodeDist_nonneg {V : Type*} [Fintype V] (F₀ F₁ : V → Option PlanarPoint) :
    0 ≤ meanRealNodeDist F₀ F₁ := by
  rw [meanRealNodeDist_def]
  exact div_nonneg (Finset.sum_nonneg fun p _ ↦ extendedNodeDist_nonneg le_rfl (F₀ p.1) (F₁ p.2))
    (Nat.cast_nonneg _)

/-- Maximum pairwise extended node divergence
$\max_{b, k} D(\widetilde{F}_0(b), \widetilde{F}_1(k))$ appearing in the denominator of the diagonal
node affinity formulas. -/
noncomputable def maxPairwiseNodeDist {V : Type*} [Fintype V] [Nonempty V]
    (E : ℝ) (F₀ F₁ : V → Option PlanarPoint) : ℝ :=
  (Finset.univ : Finset (V × V)).sup' Finset.univ_nonempty
    (fun p ↦ extendedNodeDist E (F₀ p.1) (F₁ p.2))

theorem maxPairwiseNodeDist_def {V : Type*} [Fintype V] [Nonempty V]
    (E : ℝ) (F₀ F₁ : V → Option PlanarPoint) :
    maxPairwiseNodeDist E F₀ F₁ =
      (Finset.univ : Finset (V × V)).sup' Finset.univ_nonempty
        (fun p ↦ extendedNodeDist E (F₀ p.1) (F₁ p.2)) := by rfl

theorem extendedNodeDist_le_maxPairwiseNodeDist {V : Type*} [Fintype V] [Nonempty V]
    (E : ℝ) (F₀ F₁ : V → Option PlanarPoint) (a j : V) :
    extendedNodeDist E (F₀ a) (F₁ j) ≤ maxPairwiseNodeDist E F₀ F₁ := by
  rw [maxPairwiseNodeDist_def]
  exact Finset.le_sup' (f := fun p : V × V ↦ extendedNodeDist E (F₀ p.1) (F₁ p.2))
    (Finset.mem_univ (a, j))

/-- The augmented affinity matrix $K \in \mathbb{R}^{(V \times V) \times (V \times V)}$ for
node-attributed shape graph matching, placing `nodeAffinityDiag` along the diagonal $p = q$
($k_{ajaj}$) and `edgeAffinityEntry` off the diagonal $p \neq q$ ($k_{ajbk}$). -/
noncomputable def augmentedAffinityMatrix {V S : Type*} [DecidableEq V] [PseudoMetricSpace S]
    (lam η edgeDMax e M nodeDMax : ℝ)
    (A₀ A₁ : V × V → WeightedShape S) (F₀ F₁ : V → Option PlanarPoint) :
    Matrix (V × V) (V × V) ℝ :=
  fun p q ↦
    if p = q then nodeAffinityDiag lam e M nodeDMax F₀ F₁ p.1 p.2
    else edgeAffinityEntry lam η edgeDMax A₀ A₁ p q

@[simp] theorem augmentedAffinityMatrix_diag {V S : Type*} [DecidableEq V] [PseudoMetricSpace S]
    (lam η edgeDMax e M nodeDMax : ℝ)
    (A₀ A₁ : V × V → WeightedShape S) (F₀ F₁ : V → Option PlanarPoint) (p : V × V) :
    augmentedAffinityMatrix lam η edgeDMax e M nodeDMax A₀ A₁ F₀ F₁ p p =
      nodeAffinityDiag lam e M nodeDMax F₀ F₁ p.1 p.2 := by simp [augmentedAffinityMatrix]

theorem augmentedAffinityMatrix_offDiag {V S : Type*} [DecidableEq V] [PseudoMetricSpace S]
    (lam η edgeDMax e M nodeDMax : ℝ)
    (A₀ A₁ : V × V → WeightedShape S) (F₀ F₁ : V → Option PlanarPoint)
    {p q : V × V} (hpq : p ≠ q) :
    augmentedAffinityMatrix lam η edgeDMax e M nodeDMax A₀ A₁ F₀ F₁ p q =
      edgeAffinityEntry lam η edgeDMax A₀ A₁ p q := by simp [augmentedAffinityMatrix, hpq]

/-- For loopless shape graphs (`(A₀ (a, a)).weight = 0` or `(A₁ (j, j)).weight = 0`), the
augmented affinity matrix is the sum of the edge affinity matrix and the diagonal matrix of
node affinities. -/
theorem augmentedAffinityMatrix_eq_add_diagonal_of_no_selfLoops {V S : Type*} [DecidableEq V]
    [PseudoMetricSpace S] (lam η edgeDMax e M nodeDMax : ℝ)
    (A₀ A₁ : V × V → WeightedShape S) (F₀ F₁ : V → Option PlanarPoint)
    (hloop : (∀ a : V, (A₀ (a, a)).weight = 0) ∨ (∀ j : V, (A₁ (j, j)).weight = 0)) :
    augmentedAffinityMatrix lam η edgeDMax e M nodeDMax A₀ A₁ F₀ F₁ =
      edgeAffinityMatrix lam η edgeDMax A₀ A₁ +
        Matrix.diagonal (fun p : V × V ↦ nodeAffinityDiag lam e M nodeDMax F₀ F₁ p.1 p.2) := by
  ext p q
  rw [Matrix.add_apply]
  by_cases hpq : p = q
  · subst hpq
    rw [augmentedAffinityMatrix_diag, Matrix.diagonal_apply_eq, edgeAffinityMatrix_apply,
      edgeAffinityEntry_diag_of_no_selfLoops lam η edgeDMax A₀ A₁ hloop p, zero_add]
  · rw [augmentedAffinityMatrix_offDiag _ _ _ _ _ _ _ _ _ _ hpq,
      Matrix.diagonal_apply_ne _ hpq, add_zero, edgeAffinityMatrix_apply]

/-- Evaluating the QAP objective of `augmentedAffinityMatrix` at a Mathlib permutation matrix
`σ.permMatrix ℝ` splits into the off-diagonal edge-pair affinity sum ($a \neq b$) plus the diagonal
node-pair affinity sum $\sum_a k_{a,\sigma(a),a,\sigma(a)}$. -/
theorem qapObjective_augmentedAffinityMatrix_permMatrix {V S : Type*} [Fintype V]
    [DecidableEq V] [PseudoMetricSpace S]
    (lam η edgeDMax e M nodeDMax : ℝ)
    (A₀ A₁ : V × V → WeightedShape S) (F₀ F₁ : V → Option PlanarPoint)
    (σ : Equiv.Perm V) :
    qapObjective (augmentedAffinityMatrix lam η edgeDMax e M nodeDMax A₀ A₁ F₀ F₁)
        (σ.permMatrix ℝ) =
      (∑ a : V, ∑ b ∈ Finset.univ.erase a,
        edgeAffinityEntry lam η edgeDMax A₀ A₁ (a, σ a) (b, σ b)) +
        ∑ a : V, nodeAffinityDiag lam e M nodeDMax F₀ F₁ a (σ a) := by
  rw [qapObjective_permMatrix_eq_offDiag_add_diag]
  congr 1
  · refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b hb ↦ ?_
    have hab : a ≠ b := (Finset.ne_of_mem_erase hb).symm
    have hpq : (a, σ a) ≠ (b, σ b) := fun h ↦ hab (Prod.ext_iff.mp h).1
    exact augmentedAffinityMatrix_offDiag lam η edgeDMax e M nodeDMax A₀ A₁ F₀ F₁ hpq
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    exact augmentedAffinityMatrix_diag lam η edgeDMax e M nodeDMax A₀ A₁ F₀ F₁ (a, σ a)

/-- When the shape graphs have no self-loops, the QAP objective of `augmentedAffinityMatrix` at
`σ.permMatrix ℝ` equals the QAP objective of `edgeAffinityMatrix` at `σ.permMatrix ℝ` plus the
matched node affinity sum. -/
theorem qapObjective_augmentedAffinityMatrix_eq_edge_add_node_of_no_selfLoops {V S : Type*}
    [Fintype V] [DecidableEq V] [PseudoMetricSpace S]
    (lam η edgeDMax e M nodeDMax : ℝ)
    (A₀ A₁ : V × V → WeightedShape S) (F₀ F₁ : V → Option PlanarPoint)
    (hloop : (∀ a : V, (A₀ (a, a)).weight = 0) ∨ (∀ j : V, (A₁ (j, j)).weight = 0))
    (σ : Equiv.Perm V) :
    qapObjective (augmentedAffinityMatrix lam η edgeDMax e M nodeDMax A₀ A₁ F₀ F₁)
        (σ.permMatrix ℝ) =
      qapObjective (edgeAffinityMatrix lam η edgeDMax A₀ A₁) (σ.permMatrix ℝ) +
        ∑ a : V, nodeAffinityDiag lam e M nodeDMax F₀ F₁ a (σ a) := by
  rw [qapObjective_augmentedAffinityMatrix_permMatrix,
    qapObjective_permMatrix_eq_offDiag_add_diag (edgeAffinityMatrix lam η edgeDMax A₀ A₁) σ]
  have hdiag :
      ∑ a : V, edgeAffinityMatrix lam η edgeDMax A₀ A₁ (a, σ a) (a, σ a) = 0 :=
    Finset.sum_eq_zero fun a _ ↦ by
      rw [edgeAffinityMatrix_apply]
      exact edgeAffinityEntry_diag_of_no_selfLoops lam η edgeDMax A₀ A₁ hloop (a, σ a)
  rw [hdiag, add_zero]; rfl

/-- Canonical augmented affinity matrix $K \in \mathbb{R}^{(V \times V) \times (V \times V)}$
instantiating `augmentedAffinityMatrix` with `maxPairwiseEdgeDist η A₀ A₁`,
`meanRealNodeDist F₀ F₁`, and `maxPairwiseNodeDist E F₀ F₁`. -/
noncomputable def canonicalAugmentedAffinityMatrix {V S : Type*} [Fintype V] [Nonempty V]
    [DecidableEq V] [PseudoMetricSpace S] (lam η e E : ℝ)
    (A₀ A₁ : V × V → WeightedShape S) (F₀ F₁ : V → Option PlanarPoint) :
    Matrix (V × V) (V × V) ℝ :=
  augmentedAffinityMatrix lam η (maxPairwiseEdgeDist η A₀ A₁) e (meanRealNodeDist F₀ F₁)
    (maxPairwiseNodeDist E F₀ F₁) A₀ A₁ F₀ F₁

theorem canonicalAugmentedAffinityMatrix_def {V S : Type*} [Fintype V] [Nonempty V]
    [DecidableEq V] [PseudoMetricSpace S] (lam η e E : ℝ)
    (A₀ A₁ : V × V → WeightedShape S) (F₀ F₁ : V → Option PlanarPoint) :
    canonicalAugmentedAffinityMatrix lam η e E A₀ A₁ F₀ F₁ =
      augmentedAffinityMatrix lam η (maxPairwiseEdgeDist η A₀ A₁) e (meanRealNodeDist F₀ F₁)
        (maxPairwiseNodeDist E F₀ F₁) A₀ A₁ F₀ F₁ := by rfl

@[simp] theorem canonicalAugmentedAffinityMatrix_diag {V S : Type*} [Fintype V] [Nonempty V]
    [DecidableEq V] [PseudoMetricSpace S] (lam η e E : ℝ)
    (A₀ A₁ : V × V → WeightedShape S) (F₀ F₁ : V → Option PlanarPoint) (p : V × V) :
    canonicalAugmentedAffinityMatrix lam η e E A₀ A₁ F₀ F₁ p p =
      nodeAffinityDiag lam e (meanRealNodeDist F₀ F₁) (maxPairwiseNodeDist E F₀ F₁)
        F₀ F₁ p.1 p.2 := by
  rw [canonicalAugmentedAffinityMatrix_def, augmentedAffinityMatrix_diag]

theorem canonicalAugmentedAffinityMatrix_offDiag {V S : Type*} [Fintype V] [Nonempty V]
    [DecidableEq V] [PseudoMetricSpace S] (lam η e E : ℝ)
    (A₀ A₁ : V × V → WeightedShape S) (F₀ F₁ : V → Option PlanarPoint)
    {p q : V × V} (hpq : p ≠ q) :
    canonicalAugmentedAffinityMatrix lam η e E A₀ A₁ F₀ F₁ p q =
      edgeAffinityEntry lam η (maxPairwiseEdgeDist η A₀ A₁) A₀ A₁ p q := by
  rw [canonicalAugmentedAffinityMatrix_def, augmentedAffinityMatrix_offDiag _ _ _ _ _ _ _ _ _ _ hpq]

/-- For loopless shape graphs, evaluating the QAP objective of `canonicalAugmentedAffinityMatrix`
at a Mathlib permutation matrix `σ.permMatrix ℝ` equals the QAP objective of
`canonicalEdgeAffinityMatrix` plus the sum of canonical diagonal node affinities. -/
theorem qapObjective_canonicalAugmentedAffinityMatrix_eq_edge_add_node_of_no_selfLoops
    {V S : Type*} [Fintype V] [Nonempty V] [DecidableEq V] [PseudoMetricSpace S]
    (lam η e E : ℝ) (A₀ A₁ : V × V → WeightedShape S) (F₀ F₁ : V → Option PlanarPoint)
    (hloop : (∀ a : V, (A₀ (a, a)).weight = 0) ∨ (∀ j : V, (A₁ (j, j)).weight = 0))
    (σ : Equiv.Perm V) :
    qapObjective (canonicalAugmentedAffinityMatrix lam η e E A₀ A₁ F₀ F₁) (σ.permMatrix ℝ) =
      qapObjective (canonicalEdgeAffinityMatrix lam η A₀ A₁) (σ.permMatrix ℝ) +
        ∑ a : V,
          nodeAffinityDiag lam e (meanRealNodeDist F₀ F₁) (maxPairwiseNodeDist E F₀ F₁)
            F₀ F₁ a (σ a) := by
  rw [canonicalAugmentedAffinityMatrix_def, canonicalEdgeAffinityMatrix_def]
  exact qapObjective_augmentedAffinityMatrix_eq_edge_add_node_of_no_selfLoops
    lam η (maxPairwiseEdgeDist η A₀ A₁) e (meanRealNodeDist F₀ F₁) (maxPairwiseNodeDist E F₀ F₁)
    A₀ A₁ F₀ F₁ hloop σ

/-! ### Sections 2.4.4 & 2.4.6: Edge-weighting schemes and computational complexity -/

/-- Binary edge-weighting scheme: real edges receive weight `1` and null edges receive
weight `0`. -/
def binaryEdgeWeight (hasEdge : Bool) : NNReal := if hasEdge then 1 else 0

/-- Curve-length edge-weighting scheme: real edges receive weight equal to their curve length
`len` and null edges receive weight `0`. -/
def lengthEdgeWeight (hasEdge : Bool) (len : NNReal) : NNReal := if hasEdge then len else 0

@[simp] theorem binaryEdgeWeight_true : binaryEdgeWeight true = 1 := by rfl
@[simp] theorem binaryEdgeWeight_false : binaryEdgeWeight false = 0 := by rfl
@[simp] theorem lengthEdgeWeight_true (len : NNReal) : lengthEdgeWeight true len = len := by rfl
@[simp] theorem lengthEdgeWeight_false (len : NNReal) : lengthEdgeWeight false len = 0 := by rfl

theorem lengthEdgeWeight_one_eq_binaryEdgeWeight (hasEdge : Bool) :
    lengthEdgeWeight hasEdge 1 = binaryEdgeWeight hasEdge := by rfl
theorem binaryEdgeWeight_pos_iff (hasEdge : Bool) :
    0 < binaryEdgeWeight hasEdge ↔ hasEdge = true := by cases hasEdge <;> simp
theorem binaryEdgeWeight_eq_zero_iff (hasEdge : Bool) :
    binaryEdgeWeight hasEdge = 0 ↔ hasEdge = false := by cases hasEdge <;> simp
theorem lengthEdgeWeight_pos_iff {len : NNReal} (hlen : 0 < len) (hasEdge : Bool) :
    0 < lengthEdgeWeight hasEdge len ↔ hasEdge = true := by cases hasEdge <;> simp [hlen]
theorem lengthEdgeWeight_eq_zero_iff {len : NNReal} (hlen : 0 < len) (hasEdge : Bool) :
    lengthEdgeWeight hasEdge len = 0 ↔ hasEdge = false := by cases hasEdge <;> simp [hlen.ne']

/-- Predicate asserting that a planar shape graph `G` has an edge connecting `u` and `v`
(in either orientation). -/
def PlanarShapeGraph.hasEdgeBetween {V E : Type*} (G : PlanarShapeGraph V E) (u v : V) : Prop :=
  ∃ e : E, (G.src e = u ∧ G.dst e = v) ∨ (G.src e = v ∧ G.dst e = u)

theorem PlanarShapeGraph.hasEdgeBetween_def {V E : Type*} (G : PlanarShapeGraph V E) (u v : V) :
    G.hasEdgeBetween u v ↔
      ∃ e : E, (G.src e = u ∧ G.dst e = v) ∨ (G.src e = v ∧ G.dst e = u) := by rfl

/-- Binary-weighted shape graph induced by a `PlanarShapeGraph`: every adjacent pair `(u, v)`
receives the reparameterization-invariant elastic shape class `[q]` in `SRVFShape` of a
connecting edge with weight `1`, and every non-adjacent pair receives the zero-weight null shape
`mkWeightedShape SRVFShape.zero 0`. -/
noncomputable def PlanarShapeGraph.toBinaryWeightedShapeGraph {V E : Type*}
    (G : PlanarShapeGraph V E) : WeightedShapeGraph V SRVFShape where
  adj p :=
    @dite _ (G.hasEdgeBetween p.1 p.2) (Classical.propDecidable _)
      (fun h ↦
        mkWeightedShape
          (G.edgeCurve ((G.hasEdgeBetween_def p.1 p.2).mp h).choose).toSRVFShape 1)
      (fun _ ↦ mkWeightedShape SRVFShape.zero 0)
  nodeFeat := G.canonicalNodeFeature

/-- Curve-length-weighted shape graph induced by a `PlanarShapeGraph`: every adjacent pair
`(u, v)` receives the reparameterization-invariant elastic shape class `[q]` in
`SRVFShape` of a connecting edge weighted by its Euclidean arc length, and every
non-adjacent pair receives `mkWeightedShape SRVFShape.zero 0`. -/
noncomputable def PlanarShapeGraph.toLengthWeightedShapeGraph {V E : Type*}
    (G : PlanarShapeGraph V E) : WeightedShapeGraph V SRVFShape where
  adj p :=
    @dite _ (G.hasEdgeBetween p.1 p.2) (Classical.propDecidable _)
      (fun h ↦
        let e := ((G.hasEdgeBetween_def p.1 p.2).mp h).choose
        mkWeightedShape (G.edgeCurve e).toSRVFShape
          ⟨(G.edgeCurve e).arcLength, (G.edgeCurve e).arcLength_nonneg⟩)
      (fun _ ↦ mkWeightedShape SRVFShape.zero 0)
  nodeFeat := G.canonicalNodeFeature

@[simp] theorem PlanarShapeGraph.toBinaryWeightedShapeGraph_nodeFeat {V E : Type*}
    (G : PlanarShapeGraph V E) :
    G.toBinaryWeightedShapeGraph.nodeFeat = G.canonicalNodeFeature := by rfl
@[simp] theorem PlanarShapeGraph.toLengthWeightedShapeGraph_nodeFeat {V E : Type*}
    (G : PlanarShapeGraph V E) :
    G.toLengthWeightedShapeGraph.nodeFeat = G.canonicalNodeFeature := by rfl

theorem PlanarShapeGraph.toBinaryWeightedShapeGraph_adj_weight_of_hasEdgeBetween {V E : Type*}
    (G : PlanarShapeGraph V E) {u v : V} (h : G.hasEdgeBetween u v) :
    (G.toBinaryWeightedShapeGraph.adj (u, v)).weight = 1 := by
  have hG : G.hasEdgeBetween u v := h
  simp [toBinaryWeightedShapeGraph, hG]
theorem PlanarShapeGraph.toBinaryWeightedShapeGraph_adj_weight_of_not_hasEdgeBetween {V E : Type*}
    (G : PlanarShapeGraph V E) {u v : V} (h : ¬G.hasEdgeBetween u v) :
    (G.toBinaryWeightedShapeGraph.adj (u, v)).weight = 0 := by
  have hG : ¬G.hasEdgeBetween u v := h
  simp [toBinaryWeightedShapeGraph, hG]
theorem PlanarShapeGraph.toBinaryWeightedShapeGraph_adj_weight {V E : Type*}
    (G : PlanarShapeGraph V E) (u v : V) [Decidable (G.hasEdgeBetween u v)] :
    (G.toBinaryWeightedShapeGraph.adj (u, v)).weight =
      if G.hasEdgeBetween u v then 1 else 0 := by
  split_ifs with h
  · exact G.toBinaryWeightedShapeGraph_adj_weight_of_hasEdgeBetween h
  · exact G.toBinaryWeightedShapeGraph_adj_weight_of_not_hasEdgeBetween h

theorem PlanarShapeGraph.toLengthWeightedShapeGraph_adj_weight_of_not_hasEdgeBetween {V E : Type*}
    (G : PlanarShapeGraph V E) {u v : V} (h : ¬G.hasEdgeBetween u v) :
    (G.toLengthWeightedShapeGraph.adj (u, v)).weight = 0 := by
  have hG : ¬G.hasEdgeBetween u v := h
  simp [toLengthWeightedShapeGraph, hG]

/-- In `G.toLengthWeightedShapeGraph`, a pair `(u, v)` has strictly positive edge weight if and
only if `G.hasEdgeBetween u v`. -/
theorem PlanarShapeGraph.toLengthWeightedShapeGraph_adj_weight_pos_iff {V E : Type*}
    (G : PlanarShapeGraph V E) (u v : V) :
    0 < (G.toLengthWeightedShapeGraph.adj (u, v)).weight ↔ G.hasEdgeBetween u v := by
  dsimp only [toLengthWeightedShapeGraph]
  split_ifs with h
  · let e := ((G.hasEdgeBetween_def u v).mp h).choose
    have hw :
        (mkWeightedShape (G.edgeCurve e).toSRVFShape
          (⟨(G.edgeCurve e).arcLength, (G.edgeCurve e).arcLength_nonneg⟩ : NNReal)).weight =
          ⟨(G.edgeCurve e).arcLength, (G.edgeCurve e).arcLength_nonneg⟩ :=
      WeightedShape.weight_mk _ _
    exact ⟨fun _ ↦ h, fun _ ↦ hw.symm ▸ NNReal.coe_pos.mp (G.edgeCurve e).arcLength_pos⟩
  · rw [WeightedShape.weight_mk]
    exact ⟨fun h0 ↦ False.elim (lt_irrefl (0 : NNReal) h0), fun h' ↦ False.elim (h h')⟩

private theorem PlanarShapeGraph.toLengthWeightedShapeGraph_adj_weight_eq_of_unique {V E : Type*}
    (G : PlanarShapeGraph V E) {u v : V} (e : E)
    (he : (G.src e = u ∧ G.dst e = v) ∨ (G.src e = v ∧ G.dst e = u))
    (huniq : ∀ e' : E, ((G.src e' = u ∧ G.dst e' = v) ∨ (G.src e' = v ∧ G.dst e' = u)) → e' = e) :
    (G.toLengthWeightedShapeGraph.adj (u, v)).weight =
      ⟨(G.edgeCurve e).arcLength, (G.edgeCurve e).arcLength_nonneg⟩ := by
  dsimp only [toLengthWeightedShapeGraph]
  split_ifs with h
  · have hch : ((G.hasEdgeBetween_def u v).mp h).choose = e :=
      huniq _ ((G.hasEdgeBetween_def u v).mp h).choose_spec
    exact (WeightedShape.weight_mk _ _).trans (by ext; simp [hch])
  · exact False.elim (h ⟨e, he⟩)

private theorem norm_planarPt_unit_x : ‖planarPt 1 0‖ = 1 := by
  rw [PiLp.norm_eq_of_L2]; simp [Fin.sum_univ_two]
private theorem norm_planarPt_unit_y : ‖planarPt 0 1‖ = 1 := by
  rw [PiLp.norm_eq_of_L2]; simp [Fin.sum_univ_two]

/-- Concrete witness on `twoBranchPlanarShapeGraph`: both the binary and curve-length weighted
shape graphs in `WeightedShapeGraph (Fin 3) SRVFShape` assign weight `1` to the two
unit-length edges `(0, 1)` and `(0, 2)`, weight `0` to the non-edge `(1, 2)`, and weight `0` to
every diagonal pair `(v, v)` (no self-loops). -/
theorem twoBranchPlanarShapeGraph_weighted_witness :
    (twoBranchPlanarShapeGraph.toBinaryWeightedShapeGraph.adj (0, 1)).weight = 1 ∧
    (twoBranchPlanarShapeGraph.toBinaryWeightedShapeGraph.adj (0, 2)).weight = 1 ∧
    (twoBranchPlanarShapeGraph.toBinaryWeightedShapeGraph.adj (1, 2)).weight = 0 ∧
    (∀ v : Fin 3, (twoBranchPlanarShapeGraph.toBinaryWeightedShapeGraph.adj (v, v)).weight = 0) ∧
    (twoBranchPlanarShapeGraph.toLengthWeightedShapeGraph.adj (0, 1)).weight = 1 ∧
    (twoBranchPlanarShapeGraph.toLengthWeightedShapeGraph.adj (0, 2)).weight = 1 ∧
    (twoBranchPlanarShapeGraph.toLengthWeightedShapeGraph.adj (1, 2)).weight = 0 ∧
    (∀ v : Fin 3,
      (twoBranchPlanarShapeGraph.toLengthWeightedShapeGraph.adj (v, v)).weight = 0) := by
  have h01 : twoBranchPlanarShapeGraph.hasEdgeBetween 0 1 := ⟨0, Or.inl ⟨by simp, by simp⟩⟩
  have h02 : twoBranchPlanarShapeGraph.hasEdgeBetween 0 2 := ⟨1, Or.inl ⟨by simp, by simp⟩⟩
  have h12 : ¬twoBranchPlanarShapeGraph.hasEdgeBetween 1 2 := by
    rintro ⟨e, h | h⟩ <;> fin_cases e <;> simp at h
  have hdiag : ∀ v : Fin 3, ¬twoBranchPlanarShapeGraph.hasEdgeBetween v v := fun v ↦ by
    rintro ⟨e, h | h⟩ <;> fin_cases e <;> fin_cases v <;> simp at h
  have hlen0 : (twoBranchPlanarShapeGraph.edgeCurve 0).arcLength = 1 := by
    simp [norm_planarPt_unit_x]
  have hlen1 : (twoBranchPlanarShapeGraph.edgeCurve 1).arcLength = 1 := by
    simp [norm_planarPt_unit_y]
  refine ⟨twoBranchPlanarShapeGraph.toBinaryWeightedShapeGraph_adj_weight_of_hasEdgeBetween h01,
    twoBranchPlanarShapeGraph.toBinaryWeightedShapeGraph_adj_weight_of_hasEdgeBetween h02,
    twoBranchPlanarShapeGraph.toBinaryWeightedShapeGraph_adj_weight_of_not_hasEdgeBetween h12,
    fun v ↦
      twoBranchPlanarShapeGraph.toBinaryWeightedShapeGraph_adj_weight_of_not_hasEdgeBetween
        (hdiag v),
    ?_, ?_,
    twoBranchPlanarShapeGraph.toLengthWeightedShapeGraph_adj_weight_of_not_hasEdgeBetween h12,
    fun v ↦
      twoBranchPlanarShapeGraph.toLengthWeightedShapeGraph_adj_weight_of_not_hasEdgeBetween
        (hdiag v)⟩
  · have hw := twoBranchPlanarShapeGraph.toLengthWeightedShapeGraph_adj_weight_eq_of_unique
      (u := 0) (v := 1) 0 (Or.inl ⟨by simp, by simp⟩)
      (by intro e' he'; fin_cases e' <;> simp at he' ⊢)
    rw [hw]; ext; exact hlen0
  · have hw := twoBranchPlanarShapeGraph.toLengthWeightedShapeGraph_adj_weight_eq_of_unique
      (u := 0) (v := 2) 1 (Or.inl ⟨by simp, by simp⟩)
      (by intro e' he'; fin_cases e' <;> simp at he' ⊢)
    rw [hw]; ext; exact hlen1

/-- Because `SRVFShape` is a genuine `MetricSpace`, Theorem 1
(`instMetricSpaceWeightedShapeWith`) equips `WeightedShapeWith η SRVFShape` with a
genuine `MetricSpace` structure for every `η > 0`, so vanishing weighted shape distance implies
equality of weighted elastic curve shapes. -/
theorem weightedShapeWith_srvfShape_dist_eq_zero_iff (η : ℝ) [Fact (0 < η)]
    (x y : WeightedShapeWith η SRVFShape) :
    dist x y = 0 ↔ x = y :=
  dist_eq_zero

/-- Typeclass witness confirming that `WeightedShapeWith η SRVFShape` carries a genuine
`MetricSpace` instance for every `η > 0` (in particular for `η = 1`). -/
theorem weightedShapeWith_srvfShape_metricSpace_witness (η : ℝ) [Fact (0 < η)] :
    Nonempty (MetricSpace (WeightedShapeWith η SRVFShape)) :=
  ⟨inferInstance⟩

/-- Because `ContinuousSRVFShape` is a genuine `MetricSpace`, Theorem 1
(`instMetricSpaceWeightedShapeWith`) equips `WeightedShapeWith η ContinuousSRVFShape` with a
genuine `MetricSpace` structure for every `η > 0`, so vanishing weighted shape distance implies
equality of weighted elastic curve shapes. -/
theorem weightedShapeWith_continuousSRVFShape_dist_eq_zero_iff (η : ℝ) [Fact (0 < η)]
    (x y : WeightedShapeWith η ContinuousSRVFShape) :
    dist x y = 0 ↔ x = y :=
  dist_eq_zero

/-- Typeclass witness confirming that `WeightedShapeWith η ContinuousSRVFShape` carries a genuine
`MetricSpace` instance for every `η > 0` (in particular for `η = 1`). -/
theorem weightedShapeWith_continuousSRVFShape_metricSpace_witness (η : ℝ) [Fact (0 < η)] :
    Nonempty (MetricSpace (WeightedShapeWith η ContinuousSRVFShape)) :=
  ⟨inferInstance⟩

/-- Operation count $(m_1^2 + m_2^2) \ell^2$ for constructing the affinity matrix $K$ via dynamic
programming SRV distance computations with $\ell$ sample points per edge curve. -/
def affinityConstructOps (m₁ m₂ ℓ : ℕ) : ℕ := (m₁ ^ 2 + m₂ ^ 2) * ℓ ^ 2

/-- Operation count $t (n^3 + n (m_1 + m_2) + m_1 m_2) + (n + m_1) (n + m_2)^2$ for $t$
iterations of the Factorized Graph Matching (FGM) algorithm on two $n$-node graphs with $m_1$ and
$m_2$ edges. -/
def fgmIterOps (t n m₁ m₂ : ℕ) : ℕ :=
  t * (n ^ 3 + n * (m₁ + m₂) + m₁ * m₂) + (n + m₁) * (n + m₂) ^ 2

/-- Total operation count for matching two shape graphs:
$t (n^3 + n (m_1 + m_2) + m_1 m_2) + (n + m_1) (n + m_2)^2 + (m_1^2 + m_2^2) \ell^2$. -/
def totalGraphMatchOps (t n m₁ m₂ ℓ : ℕ) : ℕ :=
  fgmIterOps t n m₁ m₂ + affinityConstructOps m₁ m₂ ℓ

theorem totalGraphMatchOps_def (t n m₁ m₂ ℓ : ℕ) :
    totalGraphMatchOps t n m₁ m₂ ℓ =
      fgmIterOps t n m₁ m₂ + affinityConstructOps m₁ m₂ ℓ := by rfl

/-- For sparse graphs with $m_1, m_2 \le c n$, the affinity matrix construction cost
$(m_1^2 + m_2^2) \ell^2$ is bounded by $2 c^2 n^2 \ell^2$. -/
theorem affinityConstructOps_sparse_le {m₁ m₂ c n ℓ : ℕ}
    (hm₁ : m₁ ≤ c * n) (hm₂ : m₂ ≤ c * n) :
    affinityConstructOps m₁ m₂ ℓ ≤ 2 * c ^ 2 * n ^ 2 * ℓ ^ 2 := by
  unfold affinityConstructOps
  have h1 : m₁ ^ 2 ≤ (c * n) ^ 2 := Nat.pow_le_pow_left hm₁ 2
  have h2 : m₂ ^ 2 ≤ (c * n) ^ 2 := Nat.pow_le_pow_left hm₂ 2
  have hsum : m₁ ^ 2 + m₂ ^ 2 ≤ 2 * c ^ 2 * n ^ 2 := by
    calc
      m₁ ^ 2 + m₂ ^ 2 ≤ (c * n) ^ 2 + (c * n) ^ 2 := Nat.add_le_add h1 h2
      _ = 2 * c ^ 2 * n ^ 2 := by ring
  exact Nat.mul_le_mul_right (ℓ ^ 2) hsum

private theorem sq_le_cube_nat (n : ℕ) : n ^ 2 ≤ n ^ 3 := by
  cases n with
  | zero => decide
  | succ k =>
    calc
      (k + 1) ^ 2 = (k + 1) ^ 2 * 1 := (Nat.mul_one _).symm
      _ ≤ (k + 1) ^ 2 * (k + 1) := Nat.mul_le_mul_left _ (Nat.succ_pos k)
      _ = (k + 1) ^ 3 := by ring

/-- For sparse graphs with $m_1, m_2 \le c n$ and $t \ge 1$ FGM iterations, `fgmIterOps t n m₁ m₂`
scales as $O(t n^3)$ with explicit constant $(1 + 2 c + c^2 + (1 + c)^3)$. -/
theorem fgmIterOps_sparse_le {t n m₁ m₂ c : ℕ}
    (ht : 1 ≤ t) (hm₁ : m₁ ≤ c * n) (hm₂ : m₂ ≤ c * n) :
    fgmIterOps t n m₁ m₂ ≤ (1 + 2 * c + c ^ 2 + (1 + c) ^ 3) * t * n ^ 3 := by
  unfold fgmIterOps
  have h_inner : n ^ 3 + n * (m₁ + m₂) + m₁ * m₂ ≤ (1 + 2 * c + c ^ 2) * n ^ 3 := by
    have hm12 : n * (m₁ + m₂) ≤ n * (c * n + c * n) :=
      Nat.mul_le_mul_left n (Nat.add_le_add hm₁ hm₂)
    have hprod : m₁ * m₂ ≤ (c * n) * (c * n) := Nat.mul_le_mul hm₁ hm₂
    have hn23 : (2 * c + c ^ 2) * n ^ 2 ≤ (2 * c + c ^ 2) * n ^ 3 :=
      Nat.mul_le_mul_left (2 * c + c ^ 2) (sq_le_cube_nat n)
    calc
      n ^ 3 + n * (m₁ + m₂) + m₁ * m₂ ≤
          n ^ 3 + n * (c * n + c * n) + (c * n) * (c * n) :=
        Nat.add_le_add (Nat.add_le_add le_rfl hm12) hprod
      _ = n ^ 3 + (2 * c + c ^ 2) * n ^ 2 := by ring
      _ ≤ n ^ 3 + (2 * c + c ^ 2) * n ^ 3 := Nat.add_le_add_left hn23 (n ^ 3)
      _ = (1 + 2 * c + c ^ 2) * n ^ 3 := by ring
  have h_outer : (n + m₁) * (n + m₂) ^ 2 ≤ (1 + c) ^ 3 * t * n ^ 3 := by
    have hnm₁ : n + m₁ ≤ n + c * n := Nat.add_le_add_left hm₁ n
    have hnm₂ : (n + m₂) ^ 2 ≤ (n + c * n) ^ 2 :=
      Nat.pow_le_pow_left (Nat.add_le_add_left hm₂ n) 2
    calc
      (n + m₁) * (n + m₂) ^ 2 ≤ (n + c * n) * (n + c * n) ^ 2 := Nat.mul_le_mul hnm₁ hnm₂
      _ = (1 + c) ^ 3 * 1 * n ^ 3 := by ring
      _ ≤ (1 + c) ^ 3 * t * n ^ 3 :=
        Nat.mul_le_mul_right (n ^ 3) (Nat.mul_le_mul_left ((1 + c) ^ 3) ht)
  calc
    t * (n ^ 3 + n * (m₁ + m₂) + m₁ * m₂) + (n + m₁) * (n + m₂) ^ 2 ≤
        t * ((1 + 2 * c + c ^ 2) * n ^ 3) + (1 + c) ^ 3 * t * n ^ 3 :=
      Nat.add_le_add (Nat.mul_le_mul_left t h_inner) h_outer
    _ = (1 + 2 * c + c ^ 2 + (1 + c) ^ 3) * t * n ^ 3 := by ring

/-- Sparse tree-like graph complexity bound: when $m_1, m_2 \le c n$ and $t \ge 1$,
`totalGraphMatchOps t n m₁ m₂ ℓ` is bounded by $O(t n^3 + n^2 \ell^2)$. -/
theorem totalGraphMatchOps_sparse_le {t n m₁ m₂ ℓ c : ℕ}
    (ht : 1 ≤ t) (hm₁ : m₁ ≤ c * n) (hm₂ : m₂ ≤ c * n) :
    totalGraphMatchOps t n m₁ m₂ ℓ ≤
      (1 + 2 * c + c ^ 2 + (1 + c) ^ 3) * t * n ^ 3 + 2 * c ^ 2 * n ^ 2 * ℓ ^ 2 := by
  rw [totalGraphMatchOps_def]
  exact Nat.add_le_add (fgmIterOps_sparse_le ht hm₁ hm₂) (affinityConstructOps_sparse_le hm₁ hm₂)

end Papers.arxiv_2211_15514
