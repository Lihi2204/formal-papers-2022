module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothy McLennan-Smith, Alexander
   Kalloniatis, Simon Watt, Zlatko Jovanoski, Harvinder Sidhu, Dale Roberts, Isaac Towers,
   "Mathematical modelling of decision cycles in a competitive environment with neutral
   parties", arXiv:2212.07029 (v2), https://arxiv.org/abs/2212.07029. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.Topology.Algebra.Module.FiniteDimension

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Two-Cluster Lanchester–Kuramoto Competition Model and Centroid Reduction

This module formalizes the two-population coupled Lanchester–Kuramoto competition model, its
block-matrix graph formulation and bridge to Mathlib's `SimpleGraph.lapMatrix`, the two-cluster
synchronisation reduction and first-order Fréchet Taylor linearisation, and the analytical
Weierstrass–Riccati solution and fixed-point criterion of the phase-centroid difference equation
under standard Lean axioms.

## Main declarations

* **Network averages, block matrices, and Lanchester–Kuramoto vector field**:
  `avgOver`, `intraAdj₁`, `intraAdj₂`, `interAdj₁₂`, `interAdj₂₁`, `onesBlock`,
  `twoPopWeightMatrix`, `twoPopFrustrationMatrix`, `intraDegree₁`, `intraDegree₂`,
  `crossDegree₁₂`, `crossDegree₂₁`, `totalCrossDegree₁₂`, `totalCrossDegree₂₁`,
  `totalCrossDegree₂₁_eq_totalCrossDegree₁₂`, `intraDegMatrix₁`, `intraDegMatrix₂`,
  `crossDegMatrix₁₂`, `crossDegMatrix₂₁`, `intraLaplacian₁`, `intraLaplacian₂`,
  `intraLaplacian₁_def`, `intraLaplacian₂_def`, `intraLaplacian₁_eq_lapMatrix`,
  `intraLaplacian₂_eq_lapMatrix`, `meanFreq₁`, `meanFreq₂`, `freqDiff`, `phaseCentroid₁`,
  `phaseCentroid₂`, `centroidDiff`, `simplePop₁RHS`, `simplePop₁RHS_def`, `simplePop₂RHS`,
  `simplePop₂RHS_def`, and `simplePhaseRHS`.
* **Two-cluster reduction and Fréchet Taylor linearisation**:
  `stress₁`, `stress₂`, `effCoupling₁`, `effCoupling₁_def`, `effCoupling₂`, `effCoupling₂_def`,
  `centroidCosCoeff`, `centroidSinCoeff`, `centroidODE`, `twoClusterPhase`,
  `sum_intraAdj₁_mul_sin_sub_eq_zero`,
  `sum_intraAdj₂_mul_sin_sub_eq_zero`, `twoClusterOmega`, `twoClusterProj`,
  `simplePhaseRHS_twoClusterPhase_eq_twoClusterOmega`, `dotProduct_twoClusterProj_twoClusterOmega`,
  `hasDerivAt_centroidDiff_of_twoCluster`, `intraLaplacian₁_mulVec_const`,
  `intraLaplacian₂_mulVec_const`, `twoClusterLinMatrix`, and
  `hasFDerivAt_simplePhaseRHS_twoCluster`.
* **Weierstrass–Riccati solution and centroid fixed-point criterion**:
  `centroidDiscriminant`, `centroidSol`, `centroidFixedPoint`,
  `hasDerivAt_two_mul_arctan_of_riccati`, `hasDerivAt_centroidSol`,
  `exists_centroidODE_eq_zero_iff`, `centroidODE_centroidFixedPoint`, `tendsto_centroidSol_atTop`,
  `neg_sin_mul_sub_cos_mul_centroidFixedPoint`, and
  `centroidFixedPoint_equilibrium_tendsto_and_deriv_neg`.

## Source correspondence

* `main.tex` (arXiv:2212.07029v2):
  * Section 1, equations `\eqref{eq:modelsimple1}`–`\eqref{eq:modelsimple3}`:
    `simplePop₁RHS`, `simplePop₂RHS`, `simplePhaseRHS`, `phaseCentroid₁`, `phaseCentroid₂`.
  * Section 3, equations `\eqref{eq:matrices_2pop}` and `\eqref{eq:networkproperties_2pop}`:
    `intraAdj₁`, `intraAdj₂`, `interAdj₁₂`, `interAdj₂₁`, `onesBlock`, `twoPopWeightMatrix`,
    `twoPopFrustrationMatrix`, `meanFreq₁`, `meanFreq₂`, `freqDiff`, `intraDegree₁`,
    `intraDegree₂`, `crossDegree₁₂`, `crossDegree₂₁`, `totalCrossDegree₁₂`, `totalCrossDegree₂₁`.
    (In Proposition 3.1 line 126, the shorthand $d_T^{(\cdot)} = \sum_{i \in V_1} d_i^{(\cdot)}$
    denotes $d_T^{(12)} = \sum_{i \in V_1} d_i^{(12)}$ and
    $d_T^{(21)} = \sum_{j \in V_2} d_j^{(21)}$, which coincide for every undirected graph by
    `totalCrossDegree₂₁_eq_totalCrossDegree₁₂`.)
  * Proposition 3.1 (`\label{theorem:twocluster}`) and `\eqref{eq:simplecentroidODE}`:
    `centroidCosCoeff`, `centroidSinCoeff`, `centroidODE`,
    `hasDerivAt_centroidDiff_of_twoCluster`.
  * Proposition 3.2 (`\label{prop:centroiddynamics}`), `\eqref{eq:Deltasol}`,
    `\eqref{eq:special-K}`, and `\eqref{eq:delta0}`:
    `centroidDiscriminant`, `centroidSol`, `centroidFixedPoint`, `hasDerivAt_centroidSol`,
    `exists_centroidODE_eq_zero_iff`, `tendsto_centroidSol_atTop`.
* `supplement.tex` (arXiv:2212.07029v2):
  * Section 1.1, equations `\eqref{eq:linearsys}`–`\eqref{eq:projection}` (where $\xi_1, \xi_3$
    denote $\xi_{12}, \xi_{21}$ as written on lines 117–118): `twoClusterOmega`,
    `twoClusterLinMatrix`, `twoClusterProj`, `intraLaplacian₁_eq_lapMatrix`,
    `intraLaplacian₂_eq_lapMatrix`, `intraLaplacian₁_mulVec_const`,
    `intraLaplacian₂_mulVec_const`, `hasFDerivAt_simplePhaseRHS_twoCluster`,
    `dotProduct_twoClusterProj_twoClusterOmega`.
  * Section 1.2, Weierstrass Riccati reduction and `\eqref{eq:appDeltasol}`:
    `hasDerivAt_two_mul_arctan_of_riccati`, `hasDerivAt_centroidSol`,
    `neg_sin_mul_sub_cos_mul_centroidFixedPoint`.

## Formalization notes

None in the declarations of this module; stability-section discrepancies for Section 3 are
documented and disproved in `TwoClusterStability.lean` and `README.md#formalization-notes`.
-/

public section

open Filter Matrix Set Topology

namespace Papers.arxiv_2212_07029

/-! ### 1. Finite Vertex Averages and Two-Population Network Matrices -/

/-- Arithmetic average `(Fintype.card V : ℝ)⁻¹ * ∑ i : V, f i` of a real-valued vertex function on
a finite vertex type `V`. -/
noncomputable def avgOver (V : Type*) [Fintype V] (f : V → ℝ) : ℝ :=
  (Fintype.card V : ℝ)⁻¹ * ∑ i : V, f i

/-- Definitional unfolding of `avgOver`. -/
theorem avgOver_def (V : Type*) [Fintype V] (f : V → ℝ) :
    avgOver V f = (Fintype.card V : ℝ)⁻¹ * ∑ i : V, f i := by rfl

/-- The vertex average of a constant function on a nonempty finite vertex set equals that
constant. -/
@[simp]
theorem avgOver_const (V : Type*) [Fintype V] [Nonempty V] (c : ℝ) :
    avgOver V (fun _ ↦ c) = c := by
  have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [avgOver, hcard]

/-- The vertex average of a sum equals the sum of the vertex averages. -/
@[simp]
theorem avgOver_add (V : Type*) [Fintype V] (f g : V → ℝ) :
    avgOver V (fun i ↦ f i + g i) = avgOver V f + avgOver V g := by
  simp [avgOver, Finset.sum_add_distrib, mul_add]

/-- The vertex average of a difference equals the difference of the vertex averages. -/
@[simp]
theorem avgOver_sub (V : Type*) [Fintype V] (f g : V → ℝ) :
    avgOver V (fun i ↦ f i - g i) = avgOver V f - avgOver V g := by
  simp [avgOver, Finset.sum_sub_distrib, mul_sub]

/-- Scalar multiplication commutes with `avgOver`. -/
@[simp]
theorem avgOver_smul (V : Type*) [Fintype V] (c : ℝ) (f : V → ℝ) :
    avgOver V (fun i ↦ c * f i) = c * avgOver V f := by
  rw [avgOver, avgOver, ← Finset.mul_sum]
  ring

/-- Intra-population real adjacency matrix $A^{(11)}$ on `V₁` induced by a combined graph
`G : SimpleGraph (V₁ ⊕ V₂)`. -/
noncomputable def intraAdj₁ {V₁ V₂ : Type*} (G : SimpleGraph (V₁ ⊕ V₂)) : Matrix V₁ V₁ ℝ :=
  by classical exact Matrix.of fun i j ↦ if G.Adj (Sum.inl i) (Sum.inl j) then 1 else 0

/-- Intra-population real adjacency matrix $A^{(22)}$ on `V₂` induced by a combined graph
`G : SimpleGraph (V₁ ⊕ V₂)`. -/
noncomputable def intraAdj₂ {V₁ V₂ : Type*} (G : SimpleGraph (V₁ ⊕ V₂)) : Matrix V₂ V₂ ℝ :=
  by classical exact Matrix.of fun i j ↦ if G.Adj (Sum.inr i) (Sum.inr j) then 1 else 0

/-- Inter-population real adjacency block $A^{(12)}$ from `V₁` to `V₂` in `G`. -/
noncomputable def interAdj₁₂ {V₁ V₂ : Type*} (G : SimpleGraph (V₁ ⊕ V₂)) : Matrix V₁ V₂ ℝ :=
  by classical exact Matrix.of fun i j ↦ if G.Adj (Sum.inl i) (Sum.inr j) then 1 else 0

/-- Inter-population real adjacency block $A^{(21)}$ from `V₂` to `V₁` in `G`. -/
noncomputable def interAdj₂₁ {V₁ V₂ : Type*} (G : SimpleGraph (V₁ ⊕ V₂)) : Matrix V₂ V₁ ℝ :=
  by classical exact Matrix.of fun i j ↦ if G.Adj (Sum.inr i) (Sum.inl j) then 1 else 0

/-- All-ones real rectangular block $J^{(ij)}$ indexed by `V₁ × V₂`. -/
def onesBlock (V₁ V₂ : Type*) : Matrix V₁ V₂ ℝ :=
  Matrix.of fun _ _ ↦ 1

/-- Entrywise evaluation of `onesBlock`. -/
@[simp, grind =]
theorem onesBlock_apply (V₁ V₂ : Type*) (i : V₁) (j : V₂) : onesBlock V₁ V₂ i j = 1 := by rfl

/-- Transpose symmetry of `onesBlock`. -/
@[simp, grind =]
theorem transpose_onesBlock (V₁ V₂ : Type*) : (onesBlock V₁ V₂)ᵀ = onesBlock V₂ V₁ := by rfl

/-- Entrywise evaluation of `intraAdj₁` when adjacency is decidable. -/
@[simp, grind =]
theorem intraAdj₁_apply {V₁ V₂ : Type*} (G : SimpleGraph (V₁ ⊕ V₂)) [DecidableRel G.Adj]
    (i j : V₁) :
    intraAdj₁ G i j = if G.Adj (Sum.inl i) (Sum.inl j) then 1 else 0 := by
  simp only [intraAdj₁, Matrix.of_apply]
  congr 1

/-- Entrywise evaluation of `intraAdj₂` when adjacency is decidable. -/
@[simp, grind =]
theorem intraAdj₂_apply {V₁ V₂ : Type*} (G : SimpleGraph (V₁ ⊕ V₂)) [DecidableRel G.Adj]
    (i j : V₂) :
    intraAdj₂ G i j = if G.Adj (Sum.inr i) (Sum.inr j) then 1 else 0 := by
  simp only [intraAdj₂, Matrix.of_apply]
  congr 1

/-- Entrywise evaluation of `interAdj₁₂` when adjacency is decidable. -/
@[simp, grind =]
theorem interAdj₁₂_apply {V₁ V₂ : Type*} (G : SimpleGraph (V₁ ⊕ V₂)) [DecidableRel G.Adj]
    (i : V₁) (j : V₂) :
    interAdj₁₂ G i j = if G.Adj (Sum.inl i) (Sum.inr j) then 1 else 0 := by
  simp only [interAdj₁₂, Matrix.of_apply]
  congr 1

/-- Entrywise evaluation of `interAdj₂₁` when adjacency is decidable. -/
@[simp, grind =]
theorem interAdj₂₁_apply {V₁ V₂ : Type*} (G : SimpleGraph (V₁ ⊕ V₂)) [DecidableRel G.Adj]
    (j : V₂) (i : V₁) :
    interAdj₂₁ G j i = if G.Adj (Sum.inr j) (Sum.inl i) then 1 else 0 := by
  simp only [interAdj₂₁, Matrix.of_apply]
  congr 1

/-- Looplessness of `G` makes diagonal entries of `intraAdj₁` vanish. -/
@[simp, grind =]
theorem intraAdj₁_diag {V₁ V₂ : Type*} (G : SimpleGraph (V₁ ⊕ V₂)) (i : V₁) :
    intraAdj₁ G i i = 0 := by
  classical
  simp

/-- Looplessness of `G` makes diagonal entries of `intraAdj₂` vanish. -/
@[simp, grind =]
theorem intraAdj₂_diag {V₁ V₂ : Type*} (G : SimpleGraph (V₁ ⊕ V₂)) (j : V₂) :
    intraAdj₂ G j j = 0 := by
  classical
  simp

/-- Symmetry of the intra-population adjacency block `intraAdj₁`. -/
theorem intraAdj₁_symm {V₁ V₂ : Type*} (G : SimpleGraph (V₁ ⊕ V₂)) (i j : V₁) :
    intraAdj₁ G i j = intraAdj₁ G j i := by
  classical
  simp [G.adj_comm]

/-- Symmetry of the intra-population adjacency block `intraAdj₂`. -/
theorem intraAdj₂_symm {V₁ V₂ : Type*} (G : SimpleGraph (V₁ ⊕ V₂)) (i j : V₂) :
    intraAdj₂ G i j = intraAdj₂ G j i := by
  classical
  simp [G.adj_comm]

/-- Matrix symmetry `(intraAdj₁ G)ᵀ = intraAdj₁ G`. -/
@[simp, grind =]
theorem transpose_intraAdj₁ {V₁ V₂ : Type*} (G : SimpleGraph (V₁ ⊕ V₂)) :
    (intraAdj₁ G)ᵀ = intraAdj₁ G := by
  ext i j
  exact intraAdj₁_symm G j i

/-- `Matrix.IsSymm` predicate for `intraAdj₁ G`. -/
theorem isSymm_intraAdj₁ {V₁ V₂ : Type*} (G : SimpleGraph (V₁ ⊕ V₂)) :
    (intraAdj₁ G).IsSymm :=
  transpose_intraAdj₁ G

/-- Matrix symmetry `(intraAdj₂ G)ᵀ = intraAdj₂ G`. -/
@[simp, grind =]
theorem transpose_intraAdj₂ {V₁ V₂ : Type*} (G : SimpleGraph (V₁ ⊕ V₂)) :
    (intraAdj₂ G)ᵀ = intraAdj₂ G := by
  ext i j
  exact intraAdj₂_symm G j i

/-- `Matrix.IsSymm` predicate for `intraAdj₂ G`. -/
theorem isSymm_intraAdj₂ {V₁ V₂ : Type*} (G : SimpleGraph (V₁ ⊕ V₂)) :
    (intraAdj₂ G).IsSymm :=
  transpose_intraAdj₂ G

/-- Entrywise transpose relation between `interAdj₁₂` and `interAdj₂₁`. -/
theorem interAdj₁₂_eq_interAdj₂₁ {V₁ V₂ : Type*} (G : SimpleGraph (V₁ ⊕ V₂)) (i : V₁) (j : V₂) :
    interAdj₁₂ G i j = interAdj₂₁ G j i := by
  classical
  simp [G.adj_comm]

/-- The transpose of `interAdj₁₂ G` is `interAdj₂₁ G`. -/
@[simp, grind =]
theorem transpose_interAdj₁₂ {V₁ V₂ : Type*} (G : SimpleGraph (V₁ ⊕ V₂)) :
    (interAdj₁₂ G)ᵀ = interAdj₂₁ G := by
  ext j i
  exact interAdj₁₂_eq_interAdj₂₁ G i j

/-- The transpose of `interAdj₂₁ G` is `interAdj₁₂ G`. -/
@[simp, grind =]
theorem transpose_interAdj₂₁ {V₁ V₂ : Type*} (G : SimpleGraph (V₁ ⊕ V₂)) :
    (interAdj₂₁ G)ᵀ = interAdj₁₂ G := by
  rw [← transpose_interAdj₁₂, transpose_transpose]

/-- Two-population block weighted adjacency matrix
`Matrix.fromBlocks (σ₁ • intraAdj₁ G) (ξ₁₂ • interAdj₁₂ G) (ξ₂₁ • interAdj₂₁ G)
(σ₂ • intraAdj₂ G)`. -/
noncomputable def twoPopWeightMatrix {V₁ V₂ : Type*} (G : SimpleGraph (V₁ ⊕ V₂))
    (σ₁ σ₂ ξ₁₂ ξ₂₁ : ℝ) : Matrix (V₁ ⊕ V₂) (V₁ ⊕ V₂) ℝ :=
  Matrix.fromBlocks (σ₁ • intraAdj₁ G) (ξ₁₂ • interAdj₁₂ G)
    (ξ₂₁ • interAdj₂₁ G) (σ₂ • intraAdj₂ G)

/-- Definitional unfolding of `twoPopWeightMatrix`. -/
theorem twoPopWeightMatrix_def {V₁ V₂ : Type*} (G : SimpleGraph (V₁ ⊕ V₂))
    (σ₁ σ₂ ξ₁₂ ξ₂₁ : ℝ) :
    twoPopWeightMatrix G σ₁ σ₂ ξ₁₂ ξ₂₁ =
      Matrix.fromBlocks (σ₁ • intraAdj₁ G) (ξ₁₂ • interAdj₁₂ G)
        (ξ₂₁ • interAdj₂₁ G) (σ₂ • intraAdj₂ G) := by rfl

/-- Two-population block frustration matrix
`Matrix.fromBlocks 0 (φ • onesBlock V₁ V₂) (ψ • onesBlock V₂ V₁) 0`. -/
def twoPopFrustrationMatrix (V₁ V₂ : Type*) (φ ψ : ℝ) : Matrix (V₁ ⊕ V₂) (V₁ ⊕ V₂) ℝ :=
  Matrix.fromBlocks 0 (φ • onesBlock V₁ V₂) (ψ • onesBlock V₂ V₁) 0

/-- Definitional unfolding of `twoPopFrustrationMatrix`. -/
theorem twoPopFrustrationMatrix_def (V₁ V₂ : Type*) (φ ψ : ℝ) :
    twoPopFrustrationMatrix V₁ V₂ φ ψ =
      Matrix.fromBlocks 0 (φ • onesBlock V₁ V₂) (ψ • onesBlock V₂ V₁) 0 := by rfl

/-- Intra-population degree $d_i^{(11)} = \sum_{j \in V_1} A^{(11)}_{ij}$ of node `i : V₁`. -/
noncomputable def intraDegree₁ {V₁ V₂ : Type*} [Fintype V₁] (G : SimpleGraph (V₁ ⊕ V₂))
    (i : V₁) : ℝ :=
  ∑ j : V₁, intraAdj₁ G i j

/-- Intra-population degree $d_j^{(22)} = \sum_{k \in V_2} A^{(22)}_{jk}$ of node `j : V₂`. -/
noncomputable def intraDegree₂ {V₁ V₂ : Type*} [Fintype V₂] (G : SimpleGraph (V₁ ⊕ V₂))
    (j : V₂) : ℝ :=
  ∑ k : V₂, intraAdj₂ G j k

/-- Cross-population degree $d_i^{(12)} = \sum_{j \in V_2} A^{(12)}_{ij}$ of node `i : V₁`. -/
noncomputable def crossDegree₁₂ {V₁ V₂ : Type*} [Fintype V₂] (G : SimpleGraph (V₁ ⊕ V₂))
    (i : V₁) : ℝ :=
  ∑ j : V₂, interAdj₁₂ G i j

/-- Cross-population degree $d_j^{(21)} = \sum_{i \in V_1} A^{(21)}_{ji}$ of node `j : V₂`. -/
noncomputable def crossDegree₂₁ {V₁ V₂ : Type*} [Fintype V₁] (G : SimpleGraph (V₁ ⊕ V₂))
    (j : V₂) : ℝ :=
  ∑ i : V₁, interAdj₂₁ G j i

/-- Total cross-edge count $d_T^{(12)} = \sum_{i \in V_1} d_i^{(12)}$ from `V₁` to `V₂`. -/
noncomputable def totalCrossDegree₁₂ {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G : SimpleGraph (V₁ ⊕ V₂)) : ℝ :=
  ∑ i : V₁, crossDegree₁₂ G i

/-- Total cross-edge count $d_T^{(21)} = \sum_{j \in V_2} d_j^{(21)}$ from `V₂` to `V₁`. -/
noncomputable def totalCrossDegree₂₁ {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G : SimpleGraph (V₁ ⊕ V₂)) : ℝ :=
  ∑ j : V₂, crossDegree₂₁ G j

/-- Undirected edge-sum symmetry $d_T^{(21)} = d_T^{(12)}$ across the bipartite cut `(V₁, V₂)`. -/
theorem totalCrossDegree₂₁_eq_totalCrossDegree₁₂ {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G : SimpleGraph (V₁ ⊕ V₂)) :
    totalCrossDegree₂₁ G = totalCrossDegree₁₂ G := by
  calc
    totalCrossDegree₂₁ G = ∑ j : V₂, ∑ i : V₁, interAdj₂₁ G j i := by rfl
    _ = ∑ i : V₁, ∑ j : V₂, interAdj₂₁ G j i := Finset.sum_comm
    _ = ∑ i : V₁, ∑ j : V₂, interAdj₁₂ G i j :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
          (interAdj₁₂_eq_interAdj₂₁ G i j).symm
    _ = totalCrossDegree₁₂ G := by rfl

/-- Diagonal intra-population degree matrix $D^{(11)}$ on `V₁`. -/
noncomputable def intraDegMatrix₁ {V₁ V₂ : Type*} [Fintype V₁]
    (G : SimpleGraph (V₁ ⊕ V₂)) : Matrix V₁ V₁ ℝ :=
  by classical exact Matrix.diagonal (intraDegree₁ G)

/-- Diagonal intra-population degree matrix $D^{(22)}$ on `V₂`. -/
noncomputable def intraDegMatrix₂ {V₁ V₂ : Type*} [Fintype V₂]
    (G : SimpleGraph (V₁ ⊕ V₂)) : Matrix V₂ V₂ ℝ :=
  by classical exact Matrix.diagonal (intraDegree₂ G)

/-- Diagonal cross-population degree matrix $D^{(12)}$ on `V₁`. -/
noncomputable def crossDegMatrix₁₂ {V₁ V₂ : Type*} [Fintype V₂]
    (G : SimpleGraph (V₁ ⊕ V₂)) : Matrix V₁ V₁ ℝ :=
  by classical exact Matrix.diagonal (crossDegree₁₂ G)

/-- Diagonal cross-population degree matrix $D^{(21)}$ on `V₂`. -/
noncomputable def crossDegMatrix₂₁ {V₁ V₂ : Type*} [Fintype V₁]
    (G : SimpleGraph (V₁ ⊕ V₂)) : Matrix V₂ V₂ ℝ :=
  by classical exact Matrix.diagonal (crossDegree₂₁ G)

/-- Intra-population graph Laplacian $L^{(11)} = D^{(11)} - A^{(11)}$ on `V₁`. -/
noncomputable def intraLaplacian₁ {V₁ V₂ : Type*} [Fintype V₁]
    (G : SimpleGraph (V₁ ⊕ V₂)) : Matrix V₁ V₁ ℝ :=
  intraDegMatrix₁ G - intraAdj₁ G

/-- Intra-population graph Laplacian $L^{(22)} = D^{(22)} - A^{(22)}$ on `V₂`. -/
noncomputable def intraLaplacian₂ {V₁ V₂ : Type*} [Fintype V₂]
    (G : SimpleGraph (V₁ ⊕ V₂)) : Matrix V₂ V₂ ℝ :=
  intraDegMatrix₂ G - intraAdj₂ G

/-- Definitional unfolding of `intraLaplacian₁`. -/
theorem intraLaplacian₁_def {V₁ V₂ : Type*} [Fintype V₁] (G : SimpleGraph (V₁ ⊕ V₂)) :
    intraLaplacian₁ G = intraDegMatrix₁ G - intraAdj₁ G := by rfl

/-- Definitional unfolding of `intraLaplacian₂`. -/
theorem intraLaplacian₂_def {V₁ V₂ : Type*} [Fintype V₂] (G : SimpleGraph (V₁ ⊕ V₂)) :
    intraLaplacian₂ G = intraDegMatrix₂ G - intraAdj₂ G := by rfl

/-- Bridge to Mathlib's canonical `SimpleGraph.lapMatrix`: `intraLaplacian₁ G` coincides with the
real Laplacian matrix of the induced subgraph `G.comap Sum.inl` on `V₁`. -/
theorem intraLaplacian₁_eq_lapMatrix {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    (G : SimpleGraph (V₁ ⊕ V₂)) [DecidableRel (G.comap Sum.inl).Adj] :
    intraLaplacian₁ G = (G.comap Sum.inl).lapMatrix ℝ := by
  have hadj : ∀ x y : V₁, intraAdj₁ G x y = if (G.comap Sum.inl).Adj x y then 1 else 0 := by
    intro x y
    unfold intraAdj₁
    simp only [Matrix.of_apply]
    split_ifs <;> simp_all [SimpleGraph.comap_adj]
  ext i j
  rw [intraLaplacian₁_def, Matrix.sub_apply, SimpleGraph.lapMatrix,
    Matrix.sub_apply, SimpleGraph.degMatrix, SimpleGraph.adjMatrix_apply,
    Matrix.diagonal_apply]
  have hdiag : intraDegMatrix₁ G i j = if i = j then intraDegree₁ G i else 0 := by
    unfold intraDegMatrix₁
    classical
    simp [Matrix.diagonal_apply]
  rw [hdiag]
  by_cases hij : i = j
  · subst hij
    have hdeg : intraDegree₁ G i = ((G.comap Sum.inl).degree i : ℝ) := by
      rw [intraDegree₁, ← SimpleGraph.card_neighborFinset_eq_degree,
        Finset.card_eq_sum_ones, Nat.cast_sum]
      simp only [Nat.cast_one]
      symm
      rw [← Finset.sum_subset (Finset.subset_univ _)]
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hmem : G.Adj (Sum.inl i) (Sum.inl k) := by simpa [SimpleGraph.comap_adj] using hk
        simp [hadj i k, hmem]
      · intro k _ hk
        have hmem : ¬ G.Adj (Sum.inl i) (Sum.inl k) := by simpa [SimpleGraph.comap_adj] using hk
        simp [hadj i k, hmem]
    simp [hdeg, intraAdj₁_diag]
  · simp [hij, hadj]

/-- Bridge to Mathlib's canonical `SimpleGraph.lapMatrix`: `intraLaplacian₂ G` coincides with the
real Laplacian matrix of the induced subgraph `G.comap Sum.inr` on `V₂`. -/
theorem intraLaplacian₂_eq_lapMatrix {V₁ V₂ : Type*} [Fintype V₂] [DecidableEq V₂]
    (G : SimpleGraph (V₁ ⊕ V₂)) [DecidableRel (G.comap Sum.inr).Adj] :
    intraLaplacian₂ G = (G.comap Sum.inr).lapMatrix ℝ := by
  have hadj : ∀ x y : V₂, intraAdj₂ G x y = if (G.comap Sum.inr).Adj x y then 1 else 0 := by
    intro x y
    unfold intraAdj₂
    simp only [Matrix.of_apply]
    split_ifs <;> simp_all [SimpleGraph.comap_adj]
  ext i j
  rw [intraLaplacian₂_def, Matrix.sub_apply, SimpleGraph.lapMatrix,
    Matrix.sub_apply, SimpleGraph.degMatrix, SimpleGraph.adjMatrix_apply,
    Matrix.diagonal_apply]
  have hdiag : intraDegMatrix₂ G i j = if i = j then intraDegree₂ G i else 0 := by
    unfold intraDegMatrix₂
    classical
    simp [Matrix.diagonal_apply]
  rw [hdiag]
  by_cases hij : i = j
  · subst hij
    have hdeg : intraDegree₂ G i = ((G.comap Sum.inr).degree i : ℝ) := by
      rw [intraDegree₂, ← SimpleGraph.card_neighborFinset_eq_degree,
        Finset.card_eq_sum_ones, Nat.cast_sum]
      simp only [Nat.cast_one]
      symm
      rw [← Finset.sum_subset (Finset.subset_univ _)]
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hmem : G.Adj (Sum.inr i) (Sum.inr k) := by simpa [SimpleGraph.comap_adj] using hk
        simp [hadj i k, hmem]
      · intro k _ hk
        have hmem : ¬ G.Adj (Sum.inr i) (Sum.inr k) := by simpa [SimpleGraph.comap_adj] using hk
        simp [hadj i k, hmem]
    simp [hdeg, intraAdj₂_diag]
  · simp [hij, hadj]

private lemma classical_diagonal_mulVec_apply {ι : Type*} [Fintype ι] (d v : ι → ℝ) (i : ι) :
    ((by classical exact Matrix.diagonal d : Matrix ι ι ℝ) *ᵥ v) i = d i * v i := by
  classical
  have hdiag : (by classical exact Matrix.diagonal d : Matrix ι ι ℝ) = Matrix.diagonal d := by
    ext a b
    simp only [Matrix.diagonal_apply]
  rw [hdiag, Matrix.mulVec_diagonal]

/-- Mean native frequency $\overline{\omega}_1 = \frac{1}{N_1} \sum_{i \in V_1} \omega_i$ of
population `V₁`. -/
noncomputable def meanFreq₁ {V₁ V₂ : Type*} [Fintype V₁] (ω : V₁ ⊕ V₂ → ℝ) : ℝ :=
  avgOver V₁ (fun i ↦ ω (Sum.inl i))

/-- Mean native frequency $\overline{\omega}_2 = \frac{1}{N_2} \sum_{j \in V_2} \omega_j$ of
population `V₂`. -/
noncomputable def meanFreq₂ {V₁ V₂ : Type*} [Fintype V₂] (ω : V₁ ⊕ V₂ → ℝ) : ℝ :=
  avgOver V₂ (fun j ↦ ω (Sum.inr j))

/-- Difference $\mu = \overline{\omega}_1 - \overline{\omega}_2$ of mean native frequencies. -/
noncomputable def freqDiff {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] (ω : V₁ ⊕ V₂ → ℝ) : ℝ :=
  meanFreq₁ ω - meanFreq₂ ω

/-- Definitional unfolding of `freqDiff`. -/
theorem freqDiff_def {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] (ω : V₁ ⊕ V₂ → ℝ) :
    freqDiff ω = meanFreq₁ ω - meanFreq₂ ω := by rfl

/-- Phase centroid $\overline{\theta}_1 = \frac{1}{N_1} \sum_{i \in V_1} \theta_i$ of `V₁`. -/
noncomputable def phaseCentroid₁ {V₁ V₂ : Type*} [Fintype V₁] (θ : V₁ ⊕ V₂ → ℝ) : ℝ :=
  avgOver V₁ (fun i ↦ θ (Sum.inl i))

/-- Phase centroid $\overline{\theta}_2 = \frac{1}{N_2} \sum_{j \in V_2} \theta_j$ of `V₂`. -/
noncomputable def phaseCentroid₂ {V₁ V₂ : Type*} [Fintype V₂] (θ : V₁ ⊕ V₂ → ℝ) : ℝ :=
  avgOver V₂ (fun j ↦ θ (Sum.inr j))

/-- Phase-centroid difference $\Delta = \overline{\theta}_1 - \overline{\theta}_2$. -/
noncomputable def centroidDiff {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] (θ : V₁ ⊕ V₂ → ℝ) : ℝ :=
  phaseCentroid₁ θ - phaseCentroid₂ θ

/-- Definitional unfolding of `centroidDiff`. -/
theorem centroidDiff_def {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] (θ : V₁ ⊕ V₂ → ℝ) :
    centroidDiff θ = phaseCentroid₁ θ - phaseCentroid₂ θ := by rfl

/-- Resource right-hand side
$r_1 P_1 (1 - P_1) - \beta_2 P_1 P_2 (\sin(\overline{\theta}_2 - \overline{\theta}_1) + 2) / 2$ for
population `1` in the two-population Lanchester–Kuramoto model. -/
noncomputable def simplePop₁RHS (r₁ β₂ P₁ P₂ θbar₁ θbar₂ : ℝ) : ℝ :=
  r₁ * P₁ * (1 - P₁) - β₂ * P₁ * P₂ * (Real.sin (θbar₂ - θbar₁) + 2) / 2

/-- Definitional unfolding of `simplePop₁RHS`. -/
theorem simplePop₁RHS_def (r₁ β₂ P₁ P₂ θbar₁ θbar₂ : ℝ) :
    simplePop₁RHS r₁ β₂ P₁ P₂ θbar₁ θbar₂ =
      r₁ * P₁ * (1 - P₁) - β₂ * P₁ * P₂ * (Real.sin (θbar₂ - θbar₁) + 2) / 2 := by rfl

/-- Resource right-hand side
$r_2 P_2 (1 - P_2) - \beta_1 P_2 P_1 (\sin(\overline{\theta}_1 - \overline{\theta}_2) + 2) / 2$ for
population `2` in the two-population Lanchester–Kuramoto model. -/
noncomputable def simplePop₂RHS (r₂ β₁ P₁ P₂ θbar₁ θbar₂ : ℝ) : ℝ :=
  r₂ * P₂ * (1 - P₂) - β₁ * P₂ * P₁ * (Real.sin (θbar₁ - θbar₂) + 2) / 2

/-- Definitional unfolding of `simplePop₂RHS`. -/
theorem simplePop₂RHS_def (r₂ β₁ P₁ P₂ θbar₁ θbar₂ : ℝ) :
    simplePop₂RHS r₂ β₁ P₁ P₂ θbar₁ θbar₂ =
      r₂ * P₂ * (1 - P₂) - β₁ * P₂ * P₁ * (Real.sin (θbar₁ - θbar₂) + 2) / 2 := by rfl

/-- Kuramoto–Sakaguchi phase right-hand side
$\omega_k + (1 - P_2 \mathbf{1}_{k \in V_1} - P_1 \mathbf{1}_{k \in V_2}) \sum_{l \in V} W_{kl}
\sin(\theta_l - \theta_k + \Phi_{kl})$ for agent `k : V₁ ⊕ V₂`. -/
noncomputable def simplePhaseRHS {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (W Φ : Matrix (V₁ ⊕ V₂) (V₁ ⊕ V₂) ℝ) (ω : V₁ ⊕ V₂ → ℝ) (P₁ P₂ : ℝ)
    (θ : V₁ ⊕ V₂ → ℝ) (k : V₁ ⊕ V₂) : ℝ :=
  ω k + (Sum.casesOn k (fun _ ↦ 1 - P₂) (fun _ ↦ 1 - P₁)) *
    ∑ l : V₁ ⊕ V₂, W k l * Real.sin (θ l - θ k + Φ k l)

/-- Evaluation of `simplePhaseRHS` on an agent `Sum.inl i` of population `V₁`. -/
@[simp, grind =]
theorem simplePhaseRHS_inl {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (W Φ : Matrix (V₁ ⊕ V₂) (V₁ ⊕ V₂) ℝ) (ω : V₁ ⊕ V₂ → ℝ) (P₁ P₂ : ℝ)
    (θ : V₁ ⊕ V₂ → ℝ) (i : V₁) :
    simplePhaseRHS W Φ ω P₁ P₂ θ (Sum.inl i) =
      ω (Sum.inl i) + (1 - P₂) *
        ∑ l : V₁ ⊕ V₂, W (Sum.inl i) l * Real.sin (θ l - θ (Sum.inl i) + Φ (Sum.inl i) l) := by rfl

/-- Evaluation of `simplePhaseRHS` on an agent `Sum.inr j` of population `V₂`. -/
@[simp, grind =]
theorem simplePhaseRHS_inr {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (W Φ : Matrix (V₁ ⊕ V₂) (V₁ ⊕ V₂) ℝ) (ω : V₁ ⊕ V₂ → ℝ) (P₁ P₂ : ℝ)
    (θ : V₁ ⊕ V₂ → ℝ) (j : V₂) :
    simplePhaseRHS W Φ ω P₁ P₂ θ (Sum.inr j) =
      ω (Sum.inr j) + (1 - P₁) *
        ∑ l : V₁ ⊕ V₂, W (Sum.inr j) l * Real.sin (θ l - θ (Sum.inr j) + Φ (Sum.inr j) l) := by rfl

/-! ### 2. Synchronised Two-Cluster Reduction and First-Order Fréchet Linearisation -/

/-- Coupling-modulation factor $H_1 = 1 - P_2$ for agents in `V₁`. -/
def stress₁ (P₂ : ℝ) : ℝ := 1 - P₂

/-- Definitional unfolding of `stress₁`. -/
@[simp, grind =]
theorem stress₁_apply (P₂ : ℝ) : stress₁ P₂ = 1 - P₂ := by rfl

/-- Coupling-modulation factor $H_2 = 1 - P_1$ for agents in `V₂`. -/
def stress₂ (P₁ : ℝ) : ℝ := 1 - P₁

/-- Definitional unfolding of `stress₂`. -/
@[simp, grind =]
theorem stress₂_apply (P₁ : ℝ) : stress₂ P₁ = 1 - P₁ := by rfl

/-- Effective cross-population coupling $\gamma_1 = d_T^{(12)} \xi_{12} / N_1$ acting on `V₁`. -/
noncomputable def effCoupling₁ {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G : SimpleGraph (V₁ ⊕ V₂)) (ξ₁₂ : ℝ) : ℝ :=
  totalCrossDegree₁₂ G * ξ₁₂ / (Fintype.card V₁ : ℝ)

/-- Definitional unfolding of `effCoupling₁`. -/
theorem effCoupling₁_def {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G : SimpleGraph (V₁ ⊕ V₂)) (ξ₁₂ : ℝ) :
    effCoupling₁ G ξ₁₂ = totalCrossDegree₁₂ G * ξ₁₂ / (Fintype.card V₁ : ℝ) := by rfl

/-- Effective cross-population coupling $\gamma_2 = d_T^{(21)} \xi_{21} / N_2$ acting on `V₂`. -/
noncomputable def effCoupling₂ {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G : SimpleGraph (V₁ ⊕ V₂)) (ξ₂₁ : ℝ) : ℝ :=
  totalCrossDegree₂₁ G * ξ₂₁ / (Fintype.card V₂ : ℝ)

/-- Definitional unfolding of `effCoupling₂`. -/
theorem effCoupling₂_def {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G : SimpleGraph (V₁ ⊕ V₂)) (ξ₂₁ : ℝ) :
    effCoupling₂ G ξ₂₁ = totalCrossDegree₂₁ G * ξ₂₁ / (Fintype.card V₂ : ℝ) := by rfl

/-- Cosine coupling coefficient $C = \gamma_1 H_1 \cos \phi + \gamma_2 H_2 \cos \psi$ of the
reduced centroid dynamics. -/
noncomputable def centroidCosCoeff (γ₁ γ₂ φ ψ P₁ P₂ : ℝ) : ℝ :=
  γ₁ * stress₁ P₂ * Real.cos φ + γ₂ * stress₂ P₁ * Real.cos ψ

/-- Definitional unfolding of `centroidCosCoeff`. -/
theorem centroidCosCoeff_def (γ₁ γ₂ φ ψ P₁ P₂ : ℝ) :
    centroidCosCoeff γ₁ γ₂ φ ψ P₁ P₂ =
      γ₁ * stress₁ P₂ * Real.cos φ + γ₂ * stress₂ P₁ * Real.cos ψ := by rfl

/-- Sine coupling coefficient $S = \gamma_1 H_1 \sin \phi - \gamma_2 H_2 \sin \psi$ of the reduced
centroid dynamics. -/
noncomputable def centroidSinCoeff (γ₁ γ₂ φ ψ P₁ P₂ : ℝ) : ℝ :=
  γ₁ * stress₁ P₂ * Real.sin φ - γ₂ * stress₂ P₁ * Real.sin ψ

/-- Definitional unfolding of `centroidSinCoeff`. -/
theorem centroidSinCoeff_def (γ₁ γ₂ φ ψ P₁ P₂ : ℝ) :
    centroidSinCoeff γ₁ γ₂ φ ψ P₁ P₂ =
      γ₁ * stress₁ P₂ * Real.sin φ - γ₂ * stress₂ P₁ * Real.sin ψ := by rfl

/-- Reduced scalar centroid-difference right-hand side $\mu + S \cos \Delta - C \sin \Delta$. -/
noncomputable def centroidODE (μ C S Δ : ℝ) : ℝ :=
  μ + S * Real.cos Δ - C * Real.sin Δ

/-- Definitional unfolding of `centroidODE`. -/
theorem centroidODE_def (μ C S Δ : ℝ) :
    centroidODE μ C S Δ = μ + S * Real.cos Δ - C * Real.sin Δ := by rfl

/-- Exact two-cluster phase profile taking constant value `θbar₁` on `V₁` and `θbar₂` on `V₂`. -/
def twoClusterPhase {V₁ V₂ : Type*} (θbar₁ θbar₂ : ℝ) : V₁ ⊕ V₂ → ℝ :=
  Sum.elim (fun _ ↦ θbar₁) (fun _ ↦ θbar₂)

/-- Evaluation of `twoClusterPhase` on `Sum.inl i`. -/
@[simp, grind =]
theorem twoClusterPhase_inl {V₁ V₂ : Type*} (θbar₁ θbar₂ : ℝ) (i : V₁) :
    twoClusterPhase (V₁ := V₁) (V₂ := V₂) θbar₁ θbar₂ (Sum.inl i) = θbar₁ := by rfl

/-- Evaluation of `twoClusterPhase` on `Sum.inr j`. -/
@[simp, grind =]
theorem twoClusterPhase_inr {V₁ V₂ : Type*} (θbar₁ θbar₂ : ℝ) (j : V₂) :
    twoClusterPhase (V₁ := V₁) (V₂ := V₂) θbar₁ θbar₂ (Sum.inr j) = θbar₂ := by rfl

/-- On a nonempty population `V₁`, the first phase centroid of `twoClusterPhase θbar₁ θbar₂` is
`θbar₁`. -/
@[simp, grind =]
theorem phaseCentroid₁_twoClusterPhase {V₁ V₂ : Type*} [Fintype V₁] [Nonempty V₁]
    (θbar₁ θbar₂ : ℝ) :
    phaseCentroid₁ (twoClusterPhase (V₁ := V₁) (V₂ := V₂) θbar₁ θbar₂) = θbar₁ := by
  simp [phaseCentroid₁]

/-- On a nonempty population `V₂`, the second phase centroid of `twoClusterPhase θbar₁ θbar₂` is
`θbar₂`. -/
@[simp, grind =]
theorem phaseCentroid₂_twoClusterPhase {V₁ V₂ : Type*} [Fintype V₂] [Nonempty V₂]
    (θbar₁ θbar₂ : ℝ) :
    phaseCentroid₂ (twoClusterPhase (V₁ := V₁) (V₂ := V₂) θbar₁ θbar₂) = θbar₂ := by
  simp [phaseCentroid₂]

/-- On nonempty populations `V₁` and `V₂`, the centroid difference of `twoClusterPhase θbar₁ θbar₂`
is `θbar₁ - θbar₂`. -/
@[simp, grind =]
theorem centroidDiff_twoClusterPhase {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [Nonempty V₁] [Nonempty V₂] (θbar₁ θbar₂ : ℝ) :
    centroidDiff (twoClusterPhase (V₁ := V₁) (V₂ := V₂) θbar₁ θbar₂) = θbar₁ - θbar₂ := by
  simp [centroidDiff]

/-- Skew-symmetry of `sin (θ₁ j - θ₁ i)` against the symmetric adjacency block `intraAdj₁ G` causes
all unfrustrated intra-population Kuramoto interactions in `V₁` to sum to zero for every phase
vector `θ₁ : V₁ → ℝ`. -/
theorem sum_intraAdj₁_mul_sin_sub_eq_zero {V₁ V₂ : Type*} [Fintype V₁]
    (G : SimpleGraph (V₁ ⊕ V₂)) (θ₁ : V₁ → ℝ) :
    (∑ i : V₁, ∑ j : V₁, intraAdj₁ G i j * Real.sin (θ₁ j - θ₁ i)) = 0 := by
  set S := ∑ i : V₁, ∑ j : V₁, intraAdj₁ G i j * Real.sin (θ₁ j - θ₁ i)
  have hneg : S = -S := by
    calc
      S = ∑ j : V₁, ∑ i : V₁, intraAdj₁ G i j * Real.sin (θ₁ j - θ₁ i) := Finset.sum_comm
      _ = ∑ i : V₁, ∑ j : V₁, -(intraAdj₁ G i j * Real.sin (θ₁ j - θ₁ i)) := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            rw [intraAdj₁_symm G j i, show θ₁ i - θ₁ j = -(θ₁ j - θ₁ i) by ring, Real.sin_neg]
            ring
      _ = -S := by simp [S, Finset.sum_neg_distrib]
  linarith

/-- Skew-symmetry of `sin (θ₂ k - θ₂ j)` against `intraAdj₂ G` causes all unfrustrated
intra-population Kuramoto interactions in `V₂` to sum to zero for every phase vector `θ₂ : V₂ → ℝ`.
-/
theorem sum_intraAdj₂_mul_sin_sub_eq_zero {V₁ V₂ : Type*} [Fintype V₂]
    (G : SimpleGraph (V₁ ⊕ V₂)) (θ₂ : V₂ → ℝ) :
    (∑ j : V₂, ∑ k : V₂, intraAdj₂ G j k * Real.sin (θ₂ k - θ₂ j)) = 0 := by
  set S := ∑ j : V₂, ∑ k : V₂, intraAdj₂ G j k * Real.sin (θ₂ k - θ₂ j)
  have hneg : S = -S := by
    calc
      S = ∑ k : V₂, ∑ j : V₂, intraAdj₂ G j k * Real.sin (θ₂ k - θ₂ j) := Finset.sum_comm
      _ = ∑ j : V₂, ∑ k : V₂, -(intraAdj₂ G j k * Real.sin (θ₂ k - θ₂ j)) := by
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
            rw [intraAdj₂_symm G k j, show θ₂ j - θ₂ k = -(θ₂ k - θ₂ j) by ring, Real.sin_neg]
            ring
      _ = -S := by simp [S, Finset.sum_neg_distrib]
  linarith

/-- Zeroth-order cluster drift vector $\mathbf{\Omega}$ in the first-order Taylor expansion around
an internally synchronised two-cluster state with centroid difference `Δ`. -/
noncomputable def twoClusterOmega {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G : SimpleGraph (V₁ ⊕ V₂)) (ω : V₁ ⊕ V₂ → ℝ) (ξ₁₂ ξ₂₁ φ ψ P₁ P₂ Δ : ℝ) : V₁ ⊕ V₂ → ℝ :=
  Sum.elim
    (fun i ↦ ω (Sum.inl i) + ξ₁₂ * stress₁ P₂ * Real.sin (φ - Δ) * crossDegree₁₂ G i)
    (fun j ↦ ω (Sum.inr j) + ξ₂₁ * stress₂ P₁ * Real.sin (ψ + Δ) * crossDegree₂₁ G j)

/-- Evaluation of `twoClusterOmega` on `Sum.inl i`. -/
@[simp, grind =]
theorem twoClusterOmega_inl {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G : SimpleGraph (V₁ ⊕ V₂)) (ω : V₁ ⊕ V₂ → ℝ) (ξ₁₂ ξ₂₁ φ ψ P₁ P₂ Δ : ℝ) (i : V₁) :
    twoClusterOmega G ω ξ₁₂ ξ₂₁ φ ψ P₁ P₂ Δ (Sum.inl i) =
      ω (Sum.inl i) + ξ₁₂ * stress₁ P₂ * Real.sin (φ - Δ) * crossDegree₁₂ G i := by rfl

/-- Evaluation of `twoClusterOmega` on `Sum.inr j`. -/
@[simp, grind =]
theorem twoClusterOmega_inr {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G : SimpleGraph (V₁ ⊕ V₂)) (ω : V₁ ⊕ V₂ → ℝ) (ξ₁₂ ξ₂₁ φ ψ P₁ P₂ Δ : ℝ) (j : V₂) :
    twoClusterOmega G ω ξ₁₂ ξ₂₁ φ ψ P₁ P₂ Δ (Sum.inr j) =
      ω (Sum.inr j) + ξ₂₁ * stress₂ P₁ * Real.sin (ψ + Δ) * crossDegree₂₁ G j := by rfl

/-- Evaluating `simplePhaseRHS` at the synchronised two-cluster profile
`twoClusterPhase θbar₁ θbar₂` yields `twoClusterOmega` at `Δ = θbar₁ - θbar₂`. -/
theorem simplePhaseRHS_twoClusterPhase_eq_twoClusterOmega {V₁ V₂ : Type*}
    [Fintype V₁] [Fintype V₂] (G : SimpleGraph (V₁ ⊕ V₂)) (σ₁ σ₂ ξ₁₂ ξ₂₁ φ ψ : ℝ)
    (ω : V₁ ⊕ V₂ → ℝ) (P₁ P₂ θbar₁ θbar₂ : ℝ) (k : V₁ ⊕ V₂) :
    simplePhaseRHS (twoPopWeightMatrix G σ₁ σ₂ ξ₁₂ ξ₂₁) (twoPopFrustrationMatrix V₁ V₂ φ ψ)
        ω P₁ P₂ (twoClusterPhase θbar₁ θbar₂) k =
      twoClusterOmega G ω ξ₁₂ ξ₂₁ φ ψ P₁ P₂ (θbar₁ - θbar₂) k := by
  cases k with
  | inl i =>
    simp only [simplePhaseRHS_inl, twoClusterOmega_inl, Fintype.sum_sum_type,
      twoPopWeightMatrix, twoPopFrustrationMatrix, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
      Matrix.smul_apply, Matrix.zero_apply, onesBlock_apply, smul_eq_mul, mul_one,
      twoClusterPhase_inl, twoClusterPhase_inr, sub_self, add_zero, Real.sin_zero, mul_zero,
      Finset.sum_const_zero, zero_add, stress₁, crossDegree₁₂]
    have harg : θbar₂ - θbar₁ + φ = φ - (θbar₁ - θbar₂) := by ring
    simp_rw [harg, ← Finset.sum_mul, ← Finset.mul_sum]
    ring
  | inr j =>
    simp only [simplePhaseRHS_inr, twoClusterOmega_inr, Fintype.sum_sum_type,
      twoPopWeightMatrix, twoPopFrustrationMatrix, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
      Matrix.smul_apply, Matrix.zero_apply, onesBlock_apply, smul_eq_mul, mul_one,
      twoClusterPhase_inl, twoClusterPhase_inr, sub_self, add_zero, Real.sin_zero, mul_zero,
      Finset.sum_const_zero, add_zero, stress₂, crossDegree₂₁]
    have harg : θbar₁ - θbar₂ + ψ = ψ + (θbar₁ - θbar₂) := by ring
    simp_rw [harg, ← Finset.sum_mul, ← Finset.mul_sum]
    ring

/-- Zero-mode difference projection vector $\mathbf{\Pi} = (N_1^{-1} \mathbf{1}_{V_1},
-N_2^{-1} \mathbf{1}_{V_2})^\top$. -/
noncomputable def twoClusterProj (V₁ V₂ : Type*) [Fintype V₁] [Fintype V₂] : V₁ ⊕ V₂ → ℝ :=
  Sum.elim (fun _ ↦ (Fintype.card V₁ : ℝ)⁻¹) (fun _ ↦ -(Fintype.card V₂ : ℝ)⁻¹)

/-- Taking the dot product with `twoClusterProj V₁ V₂` computes `centroidDiff` on every phase
vector `θ : V₁ ⊕ V₂ → ℝ`. -/
@[simp, grind =]
theorem dotProduct_twoClusterProj_eq_centroidDiff {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (θ : V₁ ⊕ V₂ → ℝ) :
    dotProduct (twoClusterProj V₁ V₂) θ = centroidDiff θ := by
  simp [dotProduct, Fintype.sum_sum_type, twoClusterProj, centroidDiff, phaseCentroid₁,
    phaseCentroid₂, avgOver, ← Finset.mul_sum, sub_eq_add_neg]

/-- Zero-mode projection identity $\mathbf{\Pi} \cdot \mathbf{\Omega} = \mu + S \cos \Delta -
C \sin \Delta$. -/
theorem dotProduct_twoClusterProj_twoClusterOmega {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G : SimpleGraph (V₁ ⊕ V₂)) (ω : V₁ ⊕ V₂ → ℝ) (ξ₁₂ ξ₂₁ φ ψ P₁ P₂ Δ : ℝ) :
    dotProduct (twoClusterProj V₁ V₂) (twoClusterOmega G ω ξ₁₂ ξ₂₁ φ ψ P₁ P₂ Δ) =
      centroidODE (freqDiff ω)
        (centroidCosCoeff (effCoupling₁ G ξ₁₂) (effCoupling₂ G ξ₂₁) φ ψ P₁ P₂)
        (centroidSinCoeff (effCoupling₁ G ξ₁₂) (effCoupling₂ G ξ₂₁) φ ψ P₁ P₂) Δ := by
  rw [dotProduct_twoClusterProj_eq_centroidDiff]
  simp only [centroidDiff, phaseCentroid₁, phaseCentroid₂, twoClusterOmega_inl,
    twoClusterOmega_inr, avgOver_add]
  have h1 :
      avgOver V₁ (fun i ↦ ξ₁₂ * stress₁ P₂ * Real.sin (φ - Δ) * crossDegree₁₂ G i) =
        effCoupling₁ G ξ₁₂ * stress₁ P₂ * Real.sin (φ - Δ) := by
    simp only [avgOver, effCoupling₁, totalCrossDegree₁₂, ← Finset.mul_sum, div_eq_mul_inv]
    ring
  have h2 :
      avgOver V₂ (fun j ↦ ξ₂₁ * stress₂ P₁ * Real.sin (ψ + Δ) * crossDegree₂₁ G j) =
        effCoupling₂ G ξ₂₁ * stress₂ P₁ * Real.sin (ψ + Δ) := by
    simp only [avgOver, effCoupling₂, totalCrossDegree₂₁, ← Finset.mul_sum, div_eq_mul_inv]
    ring
  rw [h1, h2]
  simp only [centroidODE, freqDiff, meanFreq₁, meanFreq₂, centroidCosCoeff, centroidSinCoeff,
    Real.sin_sub, Real.sin_add]
  ring

/-- Along any differentiable phase trajectory `θ : ℝ → V₁ ⊕ V₂ → ℝ` satisfying the coupled
Kuramoto–Sakaguchi phase equation at time `t` with synchronised state
`θ t = twoClusterPhase θbar₁ θbar₂` on nonempty populations `V₁` and `V₂`, the centroid difference
`s ↦ centroidDiff (θ s)` has exact derivative `centroidODE (freqDiff ω) C S (θbar₁ - θbar₂)`
at `t`. -/
theorem hasDerivAt_centroidDiff_of_twoCluster {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [Nonempty V₁] [Nonempty V₂] (G : SimpleGraph (V₁ ⊕ V₂)) (σ₁ σ₂ ξ₁₂ ξ₂₁ φ ψ : ℝ)
    (ω : V₁ ⊕ V₂ → ℝ) (P₁ P₂ : ℝ → ℝ) (θ : ℝ → V₁ ⊕ V₂ → ℝ) (θbar₁ θbar₂ t : ℝ)
    (hderiv : ∀ k : V₁ ⊕ V₂,
      HasDerivAt (fun s ↦ θ s k)
        (simplePhaseRHS (twoPopWeightMatrix G σ₁ σ₂ ξ₁₂ ξ₂₁) (twoPopFrustrationMatrix V₁ V₂ φ ψ)
          ω (P₁ t) (P₂ t) (θ t) k) t)
    (hsync : θ t = twoClusterPhase θbar₁ θbar₂) :
    centroidDiff (θ t) = θbar₁ - θbar₂ ∧
      HasDerivAt (fun s ↦ centroidDiff (θ s))
        (centroidODE (freqDiff ω)
          (centroidCosCoeff (effCoupling₁ G ξ₁₂) (effCoupling₂ G ξ₂₁) φ ψ (P₁ t) (P₂ t))
          (centroidSinCoeff (effCoupling₁ G ξ₁₂) (effCoupling₂ G ξ₂₁) φ ψ (P₁ t) (P₂ t))
          (θbar₁ - θbar₂)) t := by
  refine ⟨by rw [hsync, centroidDiff_twoClusterPhase], ?_⟩
  have hproj : (fun s ↦ centroidDiff (θ s)) =
      fun s ↦ ∑ k : V₁ ⊕ V₂, twoClusterProj V₁ V₂ k * θ s k :=
    funext fun s ↦ (dotProduct_twoClusterProj_eq_centroidDiff (θ s)).symm
  rw [hproj, ← dotProduct_twoClusterProj_twoClusterOmega]
  exact HasDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) ↦ by
    have hk := (hderiv k).const_mul (twoClusterProj V₁ V₂ k)
    rwa [hsync, simplePhaseRHS_twoClusterPhase_eq_twoClusterOmega] at hk

/-- Constant vectors on `V₁` lie in the kernel of the intra-population Laplacian
`intraLaplacian₁ G`. -/
@[simp]
theorem intraLaplacian₁_mulVec_const {V₁ V₂ : Type*} [Fintype V₁] (G : SimpleGraph (V₁ ⊕ V₂))
    (c : ℝ) :
    intraLaplacian₁ G *ᵥ (fun _ ↦ c) = 0 := by
  ext i
  rw [intraLaplacian₁, Matrix.sub_mulVec, Pi.sub_apply, Pi.zero_apply, intraDegMatrix₁,
    classical_diagonal_mulVec_apply]
  simp [Matrix.mulVec, dotProduct, intraDegree₁, ← Finset.sum_mul]

/-- Constant vectors on `V₂` lie in the kernel of the intra-population Laplacian
`intraLaplacian₂ G`. -/
@[simp]
theorem intraLaplacian₂_mulVec_const {V₁ V₂ : Type*} [Fintype V₂] (G : SimpleGraph (V₁ ⊕ V₂))
    (c : ℝ) :
    intraLaplacian₂ G *ᵥ (fun _ ↦ c) = 0 := by
  ext j
  rw [intraLaplacian₂, Matrix.sub_mulVec, Pi.sub_apply, Pi.zero_apply, intraDegMatrix₂,
    classical_diagonal_mulVec_apply]
  simp [Matrix.mulVec, dotProduct, intraDegree₂, ← Finset.sum_mul]

/-- $2 \times 2$ block cluster-fluctuation linearisation operator $\mathcal{L}$ around a
two-cluster phase state with centroid difference `Δ`. -/
noncomputable def twoClusterLinMatrix {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G : SimpleGraph (V₁ ⊕ V₂)) (σ₁ σ₂ ξ₁₂ ξ₂₁ φ ψ P₁ P₂ Δ : ℝ) :
    Matrix (V₁ ⊕ V₂) (V₁ ⊕ V₂) ℝ :=
  Matrix.fromBlocks
    ((σ₁ * stress₁ P₂) • intraLaplacian₁ G +
      (ξ₁₂ * stress₁ P₂ * Real.cos (φ - Δ)) • crossDegMatrix₁₂ G)
    (-(ξ₁₂ * stress₁ P₂ * Real.cos (φ - Δ)) • interAdj₁₂ G)
    (-(ξ₂₁ * stress₂ P₁ * Real.cos (ψ + Δ)) • interAdj₂₁ G)
    ((σ₂ * stress₂ P₁) • intraLaplacian₂ G +
      (ξ₂₁ * stress₂ P₁ * Real.cos (ψ + Δ)) • crossDegMatrix₂₁ G)

/-- Exact first-order Taylor linearisation (`HasFDerivAt`) of the full Kuramoto–Sakaguchi phase
vector field around `twoClusterPhase θbar₁ θbar₂`: at zero fluctuation `v = 0`, the vector field
evaluates to `twoClusterOmega` and its Fréchet derivative is
`-LinearMap.toContinuousLinearMap (twoClusterLinMatrix ... (θbar₁ - θbar₂)).mulVecLin`. -/
theorem hasFDerivAt_simplePhaseRHS_twoCluster {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G : SimpleGraph (V₁ ⊕ V₂)) (σ₁ σ₂ ξ₁₂ ξ₂₁ φ ψ : ℝ) (ω : V₁ ⊕ V₂ → ℝ)
    (P₁ P₂ θbar₁ θbar₂ : ℝ) :
    let W := twoPopWeightMatrix G σ₁ σ₂ ξ₁₂ ξ₂₁
    let Φ := twoPopFrustrationMatrix V₁ V₂ φ ψ
    let θ₀ := twoClusterPhase (V₁ := V₁) (V₂ := V₂) θbar₁ θbar₂
    let Δ := θbar₁ - θbar₂
    simplePhaseRHS W Φ ω P₁ P₂ (θ₀ + 0) = twoClusterOmega G ω ξ₁₂ ξ₂₁ φ ψ P₁ P₂ Δ ∧
      HasFDerivAt (fun v : V₁ ⊕ V₂ → ℝ ↦ simplePhaseRHS W Φ ω P₁ P₂ (θ₀ + v))
        (-LinearMap.toContinuousLinearMap
          (twoClusterLinMatrix G σ₁ σ₂ ξ₁₂ ξ₂₁ φ ψ P₁ P₂ Δ).mulVecLin) 0 := by
  intro W Φ θ₀ Δ
  refine ⟨funext fun k ↦ by
    rw [add_zero]
    exact simplePhaseRHS_twoClusterPhase_eq_twoClusterOmega G σ₁ σ₂ ξ₁₂ ξ₂₁ φ ψ ω P₁ P₂ θbar₁
      θbar₂ k, ?_⟩
  let hFactor : V₁ ⊕ V₂ → ℝ := fun k ↦ Sum.casesOn k (fun _ ↦ 1 - P₂) (fun _ ↦ 1 - P₁)
  let proj : (V₁ ⊕ V₂) → ((V₁ ⊕ V₂ → ℝ) →L[ℝ] ℝ) := fun l ↦ ContinuousLinearMap.proj l
  let φk : (V₁ ⊕ V₂) → ((V₁ ⊕ V₂ → ℝ) →L[ℝ] ℝ) := fun k ↦
    hFactor k • ∑ l : V₁ ⊕ V₂,
      (W k l * Real.cos (θ₀ l - θ₀ k + Φ k l)) • (proj l - proj k)
  have hcoord : ∀ k : V₁ ⊕ V₂,
      HasFDerivAt (fun v : V₁ ⊕ V₂ → ℝ ↦ simplePhaseRHS W Φ ω P₁ P₂ (θ₀ + v) k) (φk k) 0 := by
    intro k
    have hterm : ∀ l ∈ (Finset.univ : Finset (V₁ ⊕ V₂)),
        HasFDerivAt (fun v : V₁ ⊕ V₂ → ℝ ↦ W k l * Real.sin ((θ₀ + v) l - (θ₀ + v) k + Φ k l))
          ((W k l * Real.cos (θ₀ l - θ₀ k + Φ k l)) • (proj l - proj k)) 0 := by
      intro l _
      let c₀ : ℝ := θ₀ l - θ₀ k + Φ k l
      have harg_eq : ∀ v : V₁ ⊕ V₂ → ℝ,
          (θ₀ + v) l - (θ₀ + v) k + Φ k l = c₀ + (proj l - proj k) v := fun v ↦ by
        simp [c₀, proj]
        ring
      simp_rw [harg_eq]
      have hlin : HasFDerivAt (fun v : V₁ ⊕ V₂ → ℝ ↦ c₀ + (proj l - proj k) v)
          (proj l - proj k) 0 := by
        simpa using (hasFDerivAt_const c₀ (0 : V₁ ⊕ V₂ → ℝ)).fun_add (proj l - proj k).hasFDerivAt
      have hsin : HasFDerivAt (fun v : V₁ ⊕ V₂ → ℝ ↦ Real.sin (c₀ + (proj l - proj k) v))
          (Real.cos c₀ • (proj l - proj k)) 0 := by
        have hcomp := (Real.hasDerivAt_sin (c₀ + (proj l - proj k) 0)).hasFDerivAt.comp 0 hlin
        refine hcomp.congr_fderiv ?_
        ext v
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
          smul_apply, sub_apply, smul_eq_mul, map_zero, add_zero]
        ring
      simpa only [smul_smul, mul_assoc] using hsin.const_mul (W k l)
    have hsum := HasFDerivAt.fun_sum hterm
    have hmul := hsum.const_mul (hFactor k)
    have hadd := (hasFDerivAt_const (ω k) (0 : V₁ ⊕ V₂ → ℝ)).fun_add hmul
    simpa only [simplePhaseRHS, hFactor, φk, zero_add] using hadd
  have hpi : HasFDerivAt (fun v : V₁ ⊕ V₂ → ℝ ↦ simplePhaseRHS W Φ ω P₁ P₂ (θ₀ + v))
      (ContinuousLinearMap.pi φk) 0 :=
    hasFDerivAt_pi.mpr hcoord
  refine hpi.congr_fderiv (ContinuousLinearMap.ext fun v ↦ funext fun k ↦ ?_)
  cases k with
  | inl i =>
    simp only [ContinuousLinearMap.pi_apply, neg_apply,
      LinearMap.coe_toContinuousLinearMap', mulVecLin_apply, Pi.neg_apply, φk, hFactor, W, Φ, θ₀,
      smul_apply, add_apply, sum_apply, sub_apply, proj, ContinuousLinearMap.proj_apply,
      Fintype.sum_sum_type, twoPopWeightMatrix, twoPopFrustrationMatrix, fromBlocks_apply₁₁,
      fromBlocks_apply₁₂, Matrix.smul_apply, Matrix.zero_apply, onesBlock_apply, smul_eq_mul,
      mul_one, twoClusterPhase_inl, twoClusterPhase_inr, sub_self, add_zero, Real.cos_zero,
      twoClusterLinMatrix, fromBlocks_mulVec, Sum.elim_inl, Pi.add_apply, add_mulVec, smul_mulVec,
      Pi.smul_apply, intraLaplacian₁, sub_mulVec, Pi.sub_apply, intraDegMatrix₁, crossDegMatrix₁₂,
      classical_diagonal_mulVec_apply, neg_smul, neg_mulVec]
    simp only [Matrix.mulVec, dotProduct, intraDegree₁, crossDegree₁₂, stress₁, Δ, mul_sub,
      Finset.sum_sub_distrib, ← Finset.sum_mul, Function.comp_apply,
      show θbar₂ - θbar₁ + φ = φ - (θbar₁ - θbar₂) by ring]
    have hs1 : ∑ x : V₁, σ₁ * intraAdj₁ G i x * v (Sum.inl x) =
        σ₁ * ∑ x : V₁, intraAdj₁ G i x * v (Sum.inl x) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hs2 : ∑ x : V₂, ξ₁₂ * interAdj₁₂ G i x * Real.cos (φ - (θbar₁ - θbar₂)) * v (Sum.inr x) =
        ξ₁₂ * Real.cos (φ - (θbar₁ - θbar₂)) * ∑ x : V₂, interAdj₁₂ G i x * v (Sum.inr x) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hs1, hs2, ← Finset.mul_sum, ← Finset.mul_sum]
    ring
  | inr j =>
    simp only [ContinuousLinearMap.pi_apply, neg_apply,
      LinearMap.coe_toContinuousLinearMap', mulVecLin_apply, Pi.neg_apply, φk, hFactor, W, Φ, θ₀,
      smul_apply, add_apply, sum_apply, sub_apply, proj, ContinuousLinearMap.proj_apply,
      Fintype.sum_sum_type, twoPopWeightMatrix, twoPopFrustrationMatrix, fromBlocks_apply₂₁,
      fromBlocks_apply₂₂, Matrix.smul_apply, Matrix.zero_apply, onesBlock_apply, smul_eq_mul,
      mul_one, twoClusterPhase_inl, twoClusterPhase_inr, sub_self, add_zero, Real.cos_zero,
      twoClusterLinMatrix, fromBlocks_mulVec, Sum.elim_inr, Pi.add_apply, add_mulVec, smul_mulVec,
      Pi.smul_apply, intraLaplacian₂, sub_mulVec, Pi.sub_apply, intraDegMatrix₂, crossDegMatrix₂₁,
      classical_diagonal_mulVec_apply, neg_smul, neg_mulVec]
    simp only [Matrix.mulVec, dotProduct, intraDegree₂, crossDegree₂₁, stress₂, Δ, mul_sub,
      Finset.sum_sub_distrib, ← Finset.sum_mul, Function.comp_apply,
      show θbar₁ - θbar₂ + ψ = ψ + (θbar₁ - θbar₂) by ring]
    have hs1 : ∑ x : V₁, ξ₂₁ * interAdj₂₁ G j x * Real.cos (ψ + (θbar₁ - θbar₂)) * v (Sum.inl x) =
        ξ₂₁ * Real.cos (ψ + (θbar₁ - θbar₂)) * ∑ x : V₁, interAdj₂₁ G j x * v (Sum.inl x) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hs2 : ∑ x : V₂, σ₂ * intraAdj₂ G j x * v (Sum.inr x) =
        σ₂ * ∑ x : V₂, intraAdj₂ G j x * v (Sum.inr x) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hs1, hs2, ← Finset.mul_sum, ← Finset.mul_sum]
    ring

/-! ### 3. Weierstrass–Riccati Solution and Centroid Fixed-Point Dynamics -/

/-- Centroid discriminant $\mathcal{K} = C^2 + S^2 - \mu^2$ governing fixed points vs. periodic
drift of the reduced centroid ODE. -/
def centroidDiscriminant (μ C S : ℝ) : ℝ :=
  C ^ 2 + S ^ 2 - μ ^ 2

/-- Definitional unfolding of `centroidDiscriminant`. -/
theorem centroidDiscriminant_def (μ C S : ℝ) :
    centroidDiscriminant μ C S = C ^ 2 + S ^ 2 - μ ^ 2 := by rfl

/-- Closed-form Weierstrass–Riccati solution
`2 * Real.arctan ((C - √K * Real.tanh (√K * (t + c₀) / 2)) / (μ - S))` of the centroid-difference
ODE for `μ ≠ S` and `0 ≤ K`. -/
noncomputable def centroidSol (μ C S c₀ t : ℝ) : ℝ :=
  2 * Real.arctan
    ((C - Real.sqrt (centroidDiscriminant μ C S) *
      Real.tanh (Real.sqrt (centroidDiscriminant μ C S) * (t + c₀) / 2)) / (μ - S))

/-- Asymptotic fixed point `2 * Real.arctan ((C - √K) / (μ - S))` of the centroid-difference ODE.
-/
noncomputable def centroidFixedPoint (μ C S : ℝ) : ℝ :=
  2 * Real.arctan ((C - Real.sqrt (centroidDiscriminant μ C S)) / (μ - S))

/-- Definitional unfolding of `centroidFixedPoint`. -/
theorem centroidFixedPoint_def (μ C S : ℝ) :
    centroidFixedPoint μ C S =
      2 * Real.arctan ((C - Real.sqrt (centroidDiscriminant μ C S)) / (μ - S)) := by rfl

private lemma sin_two_mul_arctan (x : ℝ) :
    Real.sin (2 * Real.arctan x) = 2 * x / (1 + x ^ 2) := by
  have hpos : 0 < 1 + x ^ 2 := by positivity
  rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
  have hsq : Real.sqrt (1 + x ^ 2) * Real.sqrt (1 + x ^ 2) = 1 + x ^ 2 :=
    Real.mul_self_sqrt hpos.le
  calc
    2 * (x / Real.sqrt (1 + x ^ 2)) * (1 / Real.sqrt (1 + x ^ 2))
      = 2 * x / (Real.sqrt (1 + x ^ 2) * Real.sqrt (1 + x ^ 2)) := by ring
    _ = 2 * x / (1 + x ^ 2) := by rw [hsq]

private lemma cos_two_mul_arctan (x : ℝ) :
    Real.cos (2 * Real.arctan x) = (1 - x ^ 2) / (1 + x ^ 2) := by
  have hpos : 0 < 1 + x ^ 2 := by positivity
  rw [Real.cos_two_mul, Real.cos_arctan, div_pow, one_pow, Real.sq_sqrt hpos.le]
  field_simp [hpos.ne']
  ring

private lemma centroidODE_two_mul_arctan (μ C S x : ℝ) :
    centroidODE μ C S (2 * Real.arctan x) =
      2 * ((μ - S) / 2 * x ^ 2 - C * x + (μ + S) / 2) / (1 + x ^ 2) := by
  have hpos : (1 + x ^ 2 : ℝ) ≠ 0 := by positivity
  rw [centroidODE, cos_two_mul_arctan, sin_two_mul_arctan]
  field_simp [hpos]
  ring

/-- **Weierstrass–Riccati equivalence**: if `η : ℝ → ℝ` satisfies the scalar Riccati derivative
`((μ - S) / 2) * η t ^ 2 - C * η t + (μ + S) / 2` at `t`, then `s ↦ 2 * Real.arctan (η s)`
satisfies the centroid ODE `centroidODE μ C S` at `t`. -/
theorem hasDerivAt_two_mul_arctan_of_riccati {μ C S t : ℝ} {η : ℝ → ℝ}
    (hη : HasDerivAt η ((μ - S) / 2 * η t ^ 2 - C * η t + (μ + S) / 2) t) :
    HasDerivAt (fun s ↦ 2 * Real.arctan (η s)) (centroidODE μ C S (2 * Real.arctan (η t))) t := by
  rw [centroidODE_two_mul_arctan]
  exact (hη.arctan.const_mul 2).congr_deriv (by ring)

/-- For `μ ≠ S` and `0 ≤ centroidDiscriminant μ C S`, the Weierstrass–Riccati profile
`centroidSol μ C S c₀` solves `Δ'(t) = centroidODE μ C S (Δ(t))` globally on `ℝ`. -/
theorem hasDerivAt_centroidSol {μ C S : ℝ} (c₀ : ℝ) (hμS : μ ≠ S)
    (hK : 0 ≤ centroidDiscriminant μ C S) (t : ℝ) :
    HasDerivAt (centroidSol μ C S c₀) (centroidODE μ C S (centroidSol μ C S c₀ t)) t := by
  set k := Real.sqrt (centroidDiscriminant μ C S)
  have hk_sq : k ^ 2 = C ^ 2 + S ^ 2 - μ ^ 2 := Real.sq_sqrt hK
  have hsub_ne : μ - S ≠ 0 := sub_ne_zero.mpr hμS
  let u : ℝ → ℝ := fun s ↦ k * (s + c₀) / 2
  let η : ℝ → ℝ := fun s ↦ (C - k * Real.tanh (u s)) / (μ - S)
  have hu : HasDerivAt u (k / 2) t := by
    have hshift : HasDerivAt (fun s ↦ s + c₀) 1 t := (hasDerivAt_id t).add_const c₀
    simpa [u, div_eq_mul_inv] using (hshift.const_mul k).mul_const (2 : ℝ)⁻¹
  have htanh : HasDerivAt (fun s ↦ Real.tanh (u s)) ((1 - Real.tanh (u t) ^ 2) * (k / 2)) t := by
    have h1 := (Real.hasDerivAt_tanh (u t)).comp t hu
    rwa [← Real.one_sub_tanh_sq] at h1
  have hη : HasDerivAt η ((μ - S) / 2 * η t ^ 2 - C * η t + (μ + S) / 2) t := by
    have hd := ((hasDerivAt_const t C).fun_sub (htanh.const_mul k)).div_const (μ - S)
    refine hd.congr_deriv ?_
    simp only [η]
    field_simp [hsub_ne]
    linear_combination -hk_sq
  exact hasDerivAt_two_mul_arctan_of_riccati hη

/-- Evaluating `centroidODE μ C S` at `centroidFixedPoint μ C S` yields `0` whenever `μ ≠ S` and
`0 ≤ centroidDiscriminant μ C S`. -/
theorem centroidODE_centroidFixedPoint {μ C S : ℝ} (hμS : μ ≠ S)
    (hK : 0 ≤ centroidDiscriminant μ C S) :
    centroidODE μ C S (centroidFixedPoint μ C S) = 0 := by
  set k := Real.sqrt (centroidDiscriminant μ C S)
  have hk_sq : k ^ 2 = C ^ 2 + S ^ 2 - μ ^ 2 := Real.sq_sqrt hK
  have hsub_ne : μ - S ≠ 0 := sub_ne_zero.mpr hμS
  rw [centroidFixedPoint, centroidODE_two_mul_arctan]
  suffices hnum :
      (μ - S) / 2 * ((C - k) / (μ - S)) ^ 2 - C * ((C - k) / (μ - S)) + (μ + S) / 2 = 0 by
    rw [hnum, mul_zero, zero_div]
  field_simp [hsub_ne]
  linear_combination hk_sq

/-- **Necessary and sufficient criterion for centroid equilibria**: the reduced centroid equation
`centroidODE μ C S Δ = 0` admits a real fixed point `Δ` if and only if `μ ^ 2 ≤ C ^ 2 + S ^ 2`. -/
theorem exists_centroidODE_eq_zero_iff (μ C S : ℝ) :
    (∃ Δ : ℝ, centroidODE μ C S Δ = 0) ↔ μ ^ 2 ≤ C ^ 2 + S ^ 2 := by
  constructor
  · rintro ⟨Δ, hΔ⟩
    have hμ : μ = C * Real.sin Δ - S * Real.cos Δ := by
      simp only [centroidODE] at hΔ
      linarith
    have hcs := Real.sin_sq_add_cos_sq Δ
    have hsq : (C * Real.sin Δ - S * Real.cos Δ) ^ 2 + (C * Real.cos Δ + S * Real.sin Δ) ^ 2 =
        C ^ 2 + S ^ 2 := by
      linear_combination (C ^ 2 + S ^ 2) * hcs
    have hnn : 0 ≤ (C * Real.cos Δ + S * Real.sin Δ) ^ 2 := sq_nonneg _
    rw [hμ]
    linarith
  · intro hle
    by_cases hμS : μ = S
    · refine ⟨Real.pi, ?_⟩
      simp [centroidODE, hμS]
    · exact ⟨centroidFixedPoint μ C S, centroidODE_centroidFixedPoint hμS (by
        simp [centroidDiscriminant]; linarith)⟩

/-- For strictly positive discriminant `0 < centroidDiscriminant μ C S`, every Weierstrass–Riccati
trajectory `centroidSol μ C S c₀` converges to `centroidFixedPoint μ C S` as `t → +∞`. -/
theorem tendsto_centroidSol_atTop {μ C S : ℝ} (c₀ : ℝ)
    (hK : 0 < centroidDiscriminant μ C S) :
    Tendsto (centroidSol μ C S c₀) atTop (nhds (centroidFixedPoint μ C S)) := by
  set k := Real.sqrt (centroidDiscriminant μ C S)
  have hk : 0 < k := Real.sqrt_pos.mpr hK
  have hu : Tendsto (fun t : ℝ ↦ k * (t + c₀) / 2) atTop atTop := by
    have h1 : Tendsto (fun t : ℝ ↦ t + c₀) atTop atTop :=
      tendsto_atTop_add_const_right atTop c₀ tendsto_id
    have h2 : Tendsto (fun t : ℝ ↦ (k / 2) * (t + c₀)) atTop atTop :=
      Tendsto.const_mul_atTop (half_pos hk) h1
    exact h2.congr fun t ↦ by ring
  have htanh : Tendsto (fun t : ℝ ↦ Real.tanh (k * (t + c₀) / 2)) atTop (nhds 1) :=
    Real.tendsto_tanh_atTop.comp hu
  have harg : Tendsto (fun t : ℝ ↦ (C - k * Real.tanh (k * (t + c₀) / 2)) / (μ - S)) atTop
      (nhds ((C - k) / (μ - S))) := by
    simpa [mul_one, div_eq_mul_inv] using
      (tendsto_const_nhds.sub (htanh.const_mul k)).mul_const (μ - S)⁻¹
  exact (Real.continuous_arctan.tendsto _).comp harg |>.const_mul 2

/-- Linearised derivative identity at `centroidFixedPoint μ C S`: for `μ ≠ S` and
`0 ≤ centroidDiscriminant μ C S`,
`-S * Real.sin (centroidFixedPoint μ C S) - C * Real.cos (centroidFixedPoint μ C S) =
-Real.sqrt (centroidDiscriminant μ C S)`. -/
theorem neg_sin_mul_sub_cos_mul_centroidFixedPoint {μ C S : ℝ} (hμS : μ ≠ S)
    (hK : 0 ≤ centroidDiscriminant μ C S) :
    -S * Real.sin (centroidFixedPoint μ C S) - C * Real.cos (centroidFixedPoint μ C S) =
      -Real.sqrt (centroidDiscriminant μ C S) := by
  set k := Real.sqrt (centroidDiscriminant μ C S)
  have hk_sq : k ^ 2 = C ^ 2 + S ^ 2 - μ ^ 2 := Real.sq_sqrt hK
  have hsub_ne : μ - S ≠ 0 := sub_ne_zero.mpr hμS
  set η := (C - k) / (μ - S)
  have hpos_one : (1 + η ^ 2 : ℝ) ≠ 0 := by positivity
  rw [centroidFixedPoint, sin_two_mul_arctan, cos_two_mul_arctan]
  have hstep : -S * (2 * η / (1 + η ^ 2)) - C * ((1 - η ^ 2) / (1 + η ^ 2)) =
      (-2 * S * η - C * (1 - η ^ 2)) / (1 + η ^ 2) := by ring
  rw [hstep, div_eq_iff hpos_one]
  simp only [η]
  field_simp [hsub_ne]
  linear_combination (k - C) * hk_sq

/-- Combined equilibrium, global asymptotic convergence, and strict linearised decay-rate package
for `centroidFixedPoint μ C S` when `μ ≠ S` and `0 < centroidDiscriminant μ C S`. -/
theorem centroidFixedPoint_equilibrium_tendsto_and_deriv_neg {μ C S : ℝ} (c₀ : ℝ)
    (hμS : μ ≠ S) (hK : 0 < centroidDiscriminant μ C S) :
    centroidODE μ C S (centroidFixedPoint μ C S) = 0 ∧
      Tendsto (centroidSol μ C S c₀) atTop (nhds (centroidFixedPoint μ C S)) ∧
      -S * Real.sin (centroidFixedPoint μ C S) - C * Real.cos (centroidFixedPoint μ C S) =
        -Real.sqrt (centroidDiscriminant μ C S) ∧
      -S * Real.sin (centroidFixedPoint μ C S) - C * Real.cos (centroidFixedPoint μ C S) < 0 := by
  refine ⟨centroidODE_centroidFixedPoint hμS hK.le, tendsto_centroidSol_atTop c₀ hK,
    neg_sin_mul_sub_cos_mul_centroidFixedPoint hμS hK.le, ?_⟩
  rw [neg_sin_mul_sub_cos_mul_centroidFixedPoint hμS hK.le]
  exact neg_lt_zero.mpr (Real.sqrt_pos.mpr hK)

end Papers.arxiv_2212_07029
