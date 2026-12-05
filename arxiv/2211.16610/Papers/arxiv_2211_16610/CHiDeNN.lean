module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sourav Saha, Chanwook Park,
   Stefan Knapik, Jiachen Guo, Owen Huang, and Wing Kam Liu, "Deep Learning
   Discrete Calculus (DLDC): A Family of Discrete Numerical Methods by Universal
   Approximation for STEM Education to Frontier Research", arXiv:2211.16610 (v1),
   https://arxiv.org/abs/2211.16610. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied.
   See README.md. -/

public import PaperLib.NumericalAnalysis.Interpolation.MovingKriging
public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Topology.Algebra.Polynomial

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.ContinuousMap.Polynomial

/-!
# Convolution Hierarchical Deep-learning Neural Network (C-HiDeNN)

Formalization of the Convolution Hierarchical Deep-learning Neural Network (C-HiDeNN) interpolation
theory from Section 3.1.1 of Sourav Saha, Chanwook Park, Stefan Knapik, Jiachen Guo, Owen Huang,
and Wing Kam Liu, *Deep Learning Discrete Calculus (DLDC): A Family of Discrete Numerical Methods by
Universal Approximation for STEM Education to Frontier Research*, `arXiv:2211.16610v1`
(`DLDC_paper_new.tex`, lines 314–351, 386–391), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

* **Isoparametric mapping, patch union, double interpolation, and C-HiDeNN shape functions**:
  `Papers.arxiv_2211_16610.chidennCoordMap`,
  `Papers.arxiv_2211_16610.chidennElemPatch`,
  `Papers.arxiv_2211_16610.chidennDoubleInterp`,
  `Papers.arxiv_2211_16610.chidennShapeFun`,
  `Papers.arxiv_2211_16610.chidennDoubleInterp_eq_sum_chidennShapeFun`.
* **Four C-HiDeNN shape-function properties over local physical domain `physDom`**:
  `Papers.arxiv_2211_16610.IsCHiDeNNElementBasis`,
  `Papers.arxiv_2211_16610.IsCHiDeNNPatchFamily`,
  `Papers.arxiv_2211_16610.chidennCoordMap_nodal_mem_image`,
  `Papers.arxiv_2211_16610.support_chidennShapeFun_subset`,
  `Papers.arxiv_2211_16610.hasCompactSupport_chidennShapeFun`,
  `Papers.arxiv_2211_16610.sum_chidennShapeFun_eq_one`,
  `Papers.arxiv_2211_16610.chidennShapeFun_nodal`,
  `Papers.arxiv_2211_16610.chidennDoubleInterp_nodal`,
  `Papers.arxiv_2211_16610.sum_chidennShapeFun_mul_eval_eq`,
  `Papers.arxiv_2211_16610.sum_chidennShapeFun_mul_coord_eq`.
* **Concrete 1D linear-element / Lagrange-patch instantiation and `s ≥ p` sharpness**:
  `Papers.arxiv_2211_16610.elemNodes1D`,
  `Papers.arxiv_2211_16610.elemRefNode1D`,
  `Papers.arxiv_2211_16610.refLinearShape1D`,
  `Papers.arxiv_2211_16610.nodalPatch1D`,
  `Papers.arxiv_2211_16610.lagrangePatchWeight1D`,
  `Papers.arxiv_2211_16610.chidennShapeFun1D`,
  `Papers.arxiv_2211_16610.isCHiDeNNElementBasis_refLinearShape1D`,
  `Papers.arxiv_2211_16610.isCHiDeNNPatchFamily_lagrangePatchWeight1D`,
  `Papers.arxiv_2211_16610.chidenn1D_reproduces_poly_on_linear_elem`,
  `Papers.arxiv_2211_16610.chidenn1D_cubic_on_linear_mesh_witness`,
  `Papers.arxiv_2211_16610.patch_size_ge_order_of_reproducing_at_zero`.
* **Compactly-supported 1D Gaussian-RBF RPIM patch bridge (`Matrix.rpiShapeVec`)**:
  `Papers.arxiv_2211_16610.rpimPlateauCutoff`,
  `Papers.arxiv_2211_16610.rpimRawWeight`,
  `Papers.arxiv_2211_16610.rpimPatchWeight`,
  `Papers.arxiv_2211_16610.rpimPatchWeight_nodal`,
  `Papers.arxiv_2211_16610.sum_rpimPatchWeight_mul_eval_eq`,
  `Papers.arxiv_2211_16610.hasCompactSupport_rpimPatchWeight`,
  `Papers.arxiv_2211_16610.isCHiDeNNPatchFamily_rpim`,
  `Papers.arxiv_2211_16610.rpimPatchWeight1D`,
  `Papers.arxiv_2211_16610.chidenn1D_rpim_reproduces_poly`,
  `Papers.arxiv_2211_16610.chidenn1D_rpim_witness`.
* **Neural-network readout bridge (`NeuralNetwork.ANN`)**:
  `Papers.arxiv_2211_16610.chidennReadoutANN`,
  `Papers.arxiv_2211_16610.chidennShapeVec`,
  `Papers.arxiv_2211_16610.hasPosDims_chidennReadoutANN`,
  `Papers.arxiv_2211_16610.realize_chidennReadoutANN_eq_chidennDoubleInterp`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2211_16610

open Polynomial Set
open scoped BigOperators Matrix

namespace Matrix
export PaperLib.MovingKriging (rpiShapeVec)
end Matrix

/-! ### C-HiDeNN Coordinate Mapping, Patch Union, and Double-to-Single Interpolation -/

section AbstractInterpolation

variable {ι : Type*}

/-- Elementwise isoparametric coordinate map `ξ ↦ ∑ i ∈ elemNodes, N i ξ * xNode i`. -/
def chidennCoordMap (elemNodes : Finset ι) (N : ι → ℝ → ℝ) (xNode : ι → ℝ) (ξ : ℝ) : ℝ :=
  ∑ i ∈ elemNodes, N i ξ * xNode i
theorem chidennCoordMap_def (elemNodes : Finset ι) (N : ι → ℝ → ℝ) (xNode : ι → ℝ) (ξ : ℝ) :
    chidennCoordMap elemNodes N xNode ξ = ∑ i ∈ elemNodes, N i ξ * xNode i := by rfl
@[simp, grind =] theorem chidennCoordMap_empty (N : ι → ℝ → ℝ) (xNode : ι → ℝ) (ξ : ℝ) :
    chidennCoordMap ∅ N xNode ξ = 0 := by simp [chidennCoordMap_def]

/-- Continuity of `chidennCoordMap` when element shape functions on `elemNodes` are continuous. -/
theorem continuous_chidennCoordMap {elemNodes : Finset ι} {N : ι → ℝ → ℝ} (xNode : ι → ℝ)
    (hN : ∀ i ∈ elemNodes, Continuous (N i)) :
    Continuous (chidennCoordMap elemNodes N xNode) := by
  have heq : chidennCoordMap elemNodes N xNode = fun ξ ↦ ∑ i ∈ elemNodes, N i ξ * xNode i :=
    funext (chidennCoordMap_def elemNodes N xNode)
  rw [heq]
  exact continuous_finsetSum elemNodes fun i hi ↦ (hN i hi).mul continuous_const

/-- Double-summation C-HiDeNN interpolant combining element basis functions `N` over `elemNodes`
with convolution patch functions `W i j` at `chidennCoordMap elemNodes N xNode ξ`. -/
def chidennDoubleInterp (elemNodes : Finset ι) (patch : ι → Finset ι) (N : ι → ℝ → ℝ)
    (W : ι → ι → ℝ → ℝ) (xNode u : ι → ℝ) (ξ : ℝ) : ℝ :=
  ∑ i ∈ elemNodes, N i ξ * ∑ j ∈ patch i, W i j (chidennCoordMap elemNodes N xNode ξ) * u j
theorem chidennDoubleInterp_def (elemNodes : Finset ι) (patch : ι → Finset ι) (N : ι → ℝ → ℝ)
    (W : ι → ι → ℝ → ℝ) (xNode u : ι → ℝ) (ξ : ℝ) :
    chidennDoubleInterp elemNodes patch N W xNode u ξ =
      ∑ i ∈ elemNodes, N i ξ *
        ∑ j ∈ patch i, W i j (chidennCoordMap elemNodes N xNode ξ) * u j := by rfl
@[simp, grind =] theorem chidennDoubleInterp_empty (patch : ι → Finset ι) (N : ι → ℝ → ℝ)
    (W : ι → ι → ℝ → ℝ) (xNode u : ι → ℝ) (ξ : ℝ) :
    chidennDoubleInterp ∅ patch N W xNode u ξ = 0 := by simp [chidennDoubleInterp_def]
@[simp, grind =] theorem chidennDoubleInterp_zero_right (elemNodes : Finset ι)
    (patch : ι → Finset ι) (N : ι → ℝ → ℝ) (W : ι → ι → ℝ → ℝ) (xNode : ι → ℝ) (ξ : ℝ) :
    chidennDoubleInterp elemNodes patch N W xNode 0 ξ = 0 := by simp [chidennDoubleInterp_def]

section DecidableIndex

variable [DecidableEq ι]

/-- Elemental patch domain `elemNodes.biUnion patch` uniting nodal patches over `elemNodes`. -/
def chidennElemPatch (elemNodes : Finset ι) (patch : ι → Finset ι) : Finset ι :=
  elemNodes.biUnion patch
theorem chidennElemPatch_def (elemNodes : Finset ι) (patch : ι → Finset ι) :
    chidennElemPatch elemNodes patch = elemNodes.biUnion patch := by rfl
@[simp, grind =] theorem mem_chidennElemPatch_iff {elemNodes : Finset ι} {patch : ι → Finset ι}
    {k : ι} : k ∈ chidennElemPatch elemNodes patch ↔ ∃ i ∈ elemNodes, k ∈ patch i := by
  rw [chidennElemPatch_def, Finset.mem_biUnion]
@[simp, grind =] theorem chidennElemPatch_empty (patch : ι → Finset ι) :
    chidennElemPatch (∅ : Finset ι) patch = ∅ := by simp [chidennElemPatch_def]

/-- Every nodal patch `patch i` (`i ∈ elemNodes`) is a subset of `chidennElemPatch`. -/
theorem subset_chidennElemPatch_of_mem {elemNodes : Finset ι} {patch : ι → Finset ι} {i : ι}
    (hi : i ∈ elemNodes) : patch i ⊆ chidennElemPatch elemNodes patch :=
  fun _ hk ↦ mem_chidennElemPatch_iff.mpr ⟨i, hi, hk⟩

/-- Assembled C-HiDeNN convolution shape function `Ñ_k(ξ)` associated with patch node `k`. -/
def chidennShapeFun (elemNodes : Finset ι) (patch : ι → Finset ι) (N : ι → ℝ → ℝ)
    (W : ι → ι → ℝ → ℝ) (xNode : ι → ℝ) (k : ι) (ξ : ℝ) : ℝ :=
  ∑ i ∈ elemNodes with k ∈ patch i, N i ξ * W i k (chidennCoordMap elemNodes N xNode ξ)
theorem chidennShapeFun_def (elemNodes : Finset ι) (patch : ι → Finset ι) (N : ι → ℝ → ℝ)
    (W : ι → ι → ℝ → ℝ) (xNode : ι → ℝ) (k : ι) (ξ : ℝ) :
    chidennShapeFun elemNodes patch N W xNode k ξ =
      ∑ i ∈ elemNodes with k ∈ patch i,
        N i ξ * W i k (chidennCoordMap elemNodes N xNode ξ) := by rfl
@[simp, grind =] theorem chidennShapeFun_empty (patch : ι → Finset ι) (N : ι → ℝ → ℝ)
    (W : ι → ι → ℝ → ℝ) (xNode : ι → ℝ) (k : ι) (ξ : ℝ) :
    chidennShapeFun ∅ patch N W xNode k ξ = 0 := by simp [chidennShapeFun_def]

/-- Continuity of `chidennShapeFun` from continuity of `N` and `W` on `elemNodes`. -/
theorem continuous_chidennShapeFun {elemNodes : Finset ι} {patch : ι → Finset ι}
    {N : ι → ℝ → ℝ} {W : ι → ι → ℝ → ℝ} (xNode : ι → ℝ) (k : ι)
    (hN : ∀ i ∈ elemNodes, Continuous (N i))
    (hW : ∀ i ∈ elemNodes, k ∈ patch i → Continuous (W i k)) :
    Continuous (chidennShapeFun elemNodes patch N W xNode k) := by
  have hcoord := continuous_chidennCoordMap xNode hN
  have heq : chidennShapeFun elemNodes patch N W xNode k = fun ξ ↦
      ∑ i ∈ elemNodes with k ∈ patch i, N i ξ * W i k (chidennCoordMap elemNodes N xNode ξ) :=
    funext (chidennShapeFun_def elemNodes patch N W xNode k)
  rw [heq]
  refine continuous_finsetSum _ fun i hi ↦ ?_
  rw [Finset.mem_filter] at hi; exact (hN i hi.1).mul ((hW i hi.1 hi.2).comp hcoord)

/-- Double-to-single summation identity reducing `chidennDoubleInterp` to a single sum of
`chidennShapeFun ... k ξ * u k` over `chidennElemPatch elemNodes patch`. -/
theorem chidennDoubleInterp_eq_sum_chidennShapeFun (elemNodes : Finset ι) (patch : ι → Finset ι)
    (N : ι → ℝ → ℝ) (W : ι → ι → ℝ → ℝ) (xNode u : ι → ℝ) (ξ : ℝ) :
    chidennDoubleInterp elemNodes patch N W xNode u ξ =
      ∑ k ∈ chidennElemPatch elemNodes patch,
        chidennShapeFun elemNodes patch N W xNode k ξ * u k := by
  rw [chidennDoubleInterp_def]
  have hinner : ∀ i ∈ elemNodes,
      N i ξ * (∑ j ∈ patch i, W i j (chidennCoordMap elemNodes N xNode ξ) * u j) =
        ∑ k ∈ chidennElemPatch elemNodes patch,
          (if k ∈ patch i then
            N i ξ * W i k (chidennCoordMap elemNodes N xNode ξ) else 0) * u k := fun i hi ↦ by
    rw [Finset.mul_sum, ← Finset.sum_subset (subset_chidennElemPatch_of_mem hi)]
    · exact Finset.sum_congr rfl fun k hk ↦ by simp [hk, mul_assoc]
    · exact fun k _ hk ↦ by simp [hk]
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_mul, chidennShapeFun_def, Finset.sum_filter]

end DecidableIndex

end AbstractInterpolation

/-! ### Four Fundamental Properties of C-HiDeNN Shape Functions -/

section CHiDeNNProperties

variable {ι : Type*} [DecidableEq ι]

/-- Element-level finite element basis hypotheses on `elemNodes` over `elemDom`: reference nodes
in `elemDom`, partition of unity on `elemDom`, Kronecker delta, and compact support on `ℝ`. -/
structure IsCHiDeNNElementBasis (elemNodes : Finset ι) (elemDom : Set ℝ)
    (ξNode : ι → ℝ) (N : ι → ℝ → ℝ) : Prop where
  /-- Every element reference node lies in the reference element domain `elemDom`. -/
  mem_elemDom : ∀ r ∈ elemNodes, ξNode r ∈ elemDom
  /-- Partition of unity on `elemDom`: `∑ i ∈ elemNodes, N i ξ = 1` for all `ξ ∈ elemDom`. -/
  sum_eq_one : ∀ ξ ∈ elemDom, ∑ i ∈ elemNodes, N i ξ = 1
  /-- Nodal Kronecker delta at element reference nodes: `N i (ξNode r) = δ_{i, r}`. -/
  kronecker : ∀ i ∈ elemNodes, ∀ r ∈ elemNodes, N i (ξNode r) = if i = r then 1 else 0
  /-- Every element shape function `N i` (`i ∈ elemNodes`) has compact support on `ℝ`. -/
  compactSupport : ∀ i ∈ elemNodes, HasCompactSupport (N i)
theorem isCHiDeNNElementBasis_def (elemNodes : Finset ι) (elemDom : Set ℝ)
    (ξNode : ι → ℝ) (N : ι → ℝ → ℝ) :
    IsCHiDeNNElementBasis elemNodes elemDom ξNode N ↔
      (∀ r ∈ elemNodes, ξNode r ∈ elemDom) ∧ (∀ ξ ∈ elemDom, ∑ i ∈ elemNodes, N i ξ = 1) ∧
      (∀ i ∈ elemNodes, ∀ r ∈ elemNodes, N i (ξNode r) = if i = r then 1 else 0) ∧
      (∀ i ∈ elemNodes, HasCompactSupport (N i)) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩
@[simp, grind =] theorem isCHiDeNNElementBasis_iff (elemNodes : Finset ι) (elemDom : Set ℝ)
    (ξNode : ι → ℝ) (N : ι → ℝ → ℝ) :
    IsCHiDeNNElementBasis elemNodes elemDom ξNode N ↔
      (∀ r ∈ elemNodes, ξNode r ∈ elemDom) ∧ (∀ ξ ∈ elemDom, ∑ i ∈ elemNodes, N i ξ = 1) ∧
      (∀ i ∈ elemNodes, ∀ r ∈ elemNodes, N i (ξNode r) = if i = r then 1 else 0) ∧
      (∀ i ∈ elemNodes, HasCompactSupport (N i)) :=
  isCHiDeNNElementBasis_def elemNodes elemDom ξNode N

/-- Convolution nodal-patch interpolation hypotheses of polynomial reproducing order `p` over
physical domain `physDom`: self-membership `i ∈ patch i`, nodal Kronecker delta on `patch i`, and
degree-`p` polynomial reproduction on `physDom`. -/
structure IsCHiDeNNPatchFamily (elemNodes : Finset ι) (patch : ι → Finset ι)
    (physDom : Set ℝ) (xNode : ι → ℝ) (p : ℕ) (W : ι → ι → ℝ → ℝ) : Prop where
  /-- Every element node belongs to its own nodal patch (`i ∈ patch i`). -/
  self_mem_patch : ∀ i ∈ elemNodes, i ∈ patch i
  /-- Nodal Kronecker delta on `patch i`: `W i k (xNode j) = δ_{k, j}` for `k, j ∈ patch i`. -/
  kronecker : ∀ i ∈ elemNodes, ∀ k ∈ patch i, ∀ j ∈ patch i,
    W i k (xNode j) = if k = j then 1 else 0
  /-- Degree-`p` polynomial reproduction on `physDom`:
  `∑ j ∈ patch i, W i j x * P.eval (xNode j) = P.eval x` for all `x ∈ physDom`. -/
  reproduce_poly : ∀ i ∈ elemNodes, ∀ P : ℝ[X], P.natDegree ≤ p → ∀ x ∈ physDom,
    ∑ j ∈ patch i, W i j x * P.eval (xNode j) = P.eval x
theorem isCHiDeNNPatchFamily_def (elemNodes : Finset ι) (patch : ι → Finset ι)
    (physDom : Set ℝ) (xNode : ι → ℝ) (p : ℕ) (W : ι → ι → ℝ → ℝ) :
    IsCHiDeNNPatchFamily elemNodes patch physDom xNode p W ↔
      (∀ i ∈ elemNodes, i ∈ patch i) ∧
      (∀ i ∈ elemNodes, ∀ k ∈ patch i, ∀ j ∈ patch i, W i k (xNode j) = if k = j then 1 else 0) ∧
      (∀ i ∈ elemNodes, ∀ P : ℝ[X], P.natDegree ≤ p → ∀ x ∈ physDom,
        ∑ j ∈ patch i, W i j x * P.eval (xNode j) = P.eval x) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩
@[simp, grind =] theorem isCHiDeNNPatchFamily_iff (elemNodes : Finset ι) (patch : ι → Finset ι)
    (physDom : Set ℝ) (xNode : ι → ℝ) (p : ℕ) (W : ι → ι → ℝ → ℝ) :
    IsCHiDeNNPatchFamily elemNodes patch physDom xNode p W ↔
      (∀ i ∈ elemNodes, i ∈ patch i) ∧
      (∀ i ∈ elemNodes, ∀ k ∈ patch i, ∀ j ∈ patch i, W i k (xNode j) = if k = j then 1 else 0) ∧
      (∀ i ∈ elemNodes, ∀ P : ℝ[X], P.natDegree ≤ p → ∀ x ∈ physDom,
        ∑ j ∈ patch i, W i j x * P.eval (xNode j) = P.eval x) :=
  isCHiDeNNPatchFamily_def elemNodes patch physDom xNode p W

section WithBasisAndPatch

variable {elemNodes : Finset ι} {elemDom physDom : Set ℝ} {patch : ι → Finset ι}
  {ξNode xNode : ι → ℝ} {N : ι → ℝ → ℝ} {W : ι → ι → ℝ → ℝ} {p : ℕ}

/-- At an element reference node `ξNode r` (`r ∈ elemNodes`), `chidennCoordMap` equals `xNode r`. -/
theorem chidennCoordMap_nodal (hN : IsCHiDeNNElementBasis elemNodes elemDom ξNode N)
    (xNode : ι → ℝ) {r : ι} (hr : r ∈ elemNodes) :
    chidennCoordMap elemNodes N xNode (ξNode r) = xNode r := by
  rw [chidennCoordMap_def]
  have hcongr : ∀ i ∈ elemNodes, N i (ξNode r) * xNode i = if i = r then xNode r else 0 := by
    intro i hi; rw [hN.kronecker i hi r hr]; by_cases hir : i = r <;> simp [hir]
  rw [Finset.sum_congr rfl hcongr, Finset.sum_ite_eq' elemNodes r]; simp [hr]

/-- Every physical node `xNode r` (`r ∈ elemNodes`) belongs to `chidennCoordMap '' elemDom`. -/
theorem chidennCoordMap_nodal_mem_image (hN : IsCHiDeNNElementBasis elemNodes elemDom ξNode N)
    (xNode : ι → ℝ) {r : ι} (hr : r ∈ elemNodes) :
    xNode r ∈ chidennCoordMap elemNodes N xNode '' elemDom :=
  ⟨ξNode r, hN.mem_elemDom r hr, chidennCoordMap_nodal hN xNode hr⟩

/-- **Support containment**: `support (chidennShapeFun ... k) ⊆ ⋃ i ∈ elemNodes, support (N i)`. -/
theorem support_chidennShapeFun_subset (elemNodes : Finset ι) (patch : ι → Finset ι)
    (N : ι → ℝ → ℝ) (W : ι → ι → ℝ → ℝ) (xNode : ι → ℝ) (k : ι) :
    Function.support (chidennShapeFun elemNodes patch N W xNode k) ⊆
      ⋃ i ∈ elemNodes, Function.support (N i) := by
  intro ξ hξ; rw [Function.mem_support, chidennShapeFun_def] at hξ
  obtain ⟨i, hi, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hξ; rw [Finset.mem_filter] at hi
  exact mem_iUnion₂.mpr ⟨i, hi.1, Function.mem_support.mpr (left_ne_zero_of_mul hterm)⟩

/-- **Compact support**: `chidennShapeFun` has compact support when every `N i` (`i ∈ elemNodes`)
has compact support on `ℝ`. -/
theorem hasCompactSupport_chidennShapeFun (patch : ι → Finset ι) (W : ι → ι → ℝ → ℝ)
    (xNode : ι → ℝ) (k : ι) (hN : ∀ i ∈ elemNodes, HasCompactSupport (N i)) :
    HasCompactSupport (chidennShapeFun elemNodes patch N W xNode k) := by
  rw [show chidennShapeFun elemNodes patch N W xNode k =
    ∑ i ∈ elemNodes with k ∈ patch i,
      fun ξ ↦ N i ξ * W i k (chidennCoordMap elemNodes N xNode ξ) from
    funext fun ξ ↦ by simp [chidennShapeFun_def]]
  refine HasCompactSupport.finset_sum fun i hi ↦ ?_
  rw [Finset.mem_filter] at hi; exact (hN i hi.1).mul_right

/-- **Degree-`p` physical polynomial reproduction**: for `P.natDegree ≤ p`, `ξ ∈ elemDom`, and
`chidennCoordMap elemNodes N xNode ξ ∈ physDom`, `chidennShapeFun` reproduces `P`. -/
theorem sum_chidennShapeFun_mul_eval_eq (hN : IsCHiDeNNElementBasis elemNodes elemDom ξNode N)
    (hW : IsCHiDeNNPatchFamily elemNodes patch physDom xNode p W)
    {P : ℝ[X]} (hP : P.natDegree ≤ p) {ξ : ℝ} (hξ : ξ ∈ elemDom)
    (hx : chidennCoordMap elemNodes N xNode ξ ∈ physDom) :
    ∑ k ∈ chidennElemPatch elemNodes patch,
      chidennShapeFun elemNodes patch N W xNode k ξ * P.eval (xNode k) =
        P.eval (chidennCoordMap elemNodes N xNode ξ) := by
  rw [← chidennDoubleInterp_eq_sum_chidennShapeFun, chidennDoubleInterp_def]
  have hcongr : ∀ i ∈ elemNodes,
      N i ξ * (∑ j ∈ patch i, W i j (chidennCoordMap elemNodes N xNode ξ) * P.eval (xNode j)) =
        N i ξ * P.eval (chidennCoordMap elemNodes N xNode ξ) :=
    fun i hi ↦ by rw [hW.reproduce_poly i hi P hP _ hx]
  rw [Finset.sum_congr rfl hcongr, ← Finset.sum_mul, hN.sum_eq_one ξ hξ, one_mul]

/-- **Partition of unity**: for `ξ ∈ elemDom` with `chidennCoordMap ... ξ ∈ physDom`,
`chidennShapeFun` sums to `1` over `chidennElemPatch`. -/
theorem sum_chidennShapeFun_eq_one (hN : IsCHiDeNNElementBasis elemNodes elemDom ξNode N)
    (hW : IsCHiDeNNPatchFamily elemNodes patch physDom xNode p W) {ξ : ℝ} (hξ : ξ ∈ elemDom)
    (hx : chidennCoordMap elemNodes N xNode ξ ∈ physDom) :
    ∑ k ∈ chidennElemPatch elemNodes patch, chidennShapeFun elemNodes patch N W xNode k ξ = 1 := by
  simpa using sum_chidennShapeFun_mul_eval_eq hN hW (P := 1) (by simp) hξ hx

/-- **Linear physical-coordinate consistency** (`1 ≤ p`, `ξ ∈ elemDom`, and
`chidennCoordMap ... ξ ∈ physDom`). -/
theorem sum_chidennShapeFun_mul_coord_eq (hN : IsCHiDeNNElementBasis elemNodes elemDom ξNode N)
    (hW : IsCHiDeNNPatchFamily elemNodes patch physDom xNode p W)
    (hp : 1 ≤ p) {ξ : ℝ} (hξ : ξ ∈ elemDom)
    (hx : chidennCoordMap elemNodes N xNode ξ ∈ physDom) :
    ∑ k ∈ chidennElemPatch elemNodes patch,
      chidennShapeFun elemNodes patch N W xNode k ξ * xNode k =
        chidennCoordMap elemNodes N xNode ξ := by
  simpa using sum_chidennShapeFun_mul_eval_eq hN hW (P := Polynomial.X) (by simpa using hp) hξ hx

/-- **Nodal partition of unity**: at `ξNode r` (`r ∈ elemNodes`) with `xNode r ∈ physDom`,
`chidennShapeFun` sums to `1` over `chidennElemPatch`. -/
theorem sum_chidennShapeFun_eq_one_nodal (hN : IsCHiDeNNElementBasis elemNodes elemDom ξNode N)
    (hW : IsCHiDeNNPatchFamily elemNodes patch physDom xNode p W)
    {r : ι} (hr : r ∈ elemNodes) (hxr : xNode r ∈ physDom) :
    ∑ k ∈ chidennElemPatch elemNodes patch,
      chidennShapeFun elemNodes patch N W xNode k (ξNode r) = 1 :=
  sum_chidennShapeFun_eq_one hN hW (hN.mem_elemDom r hr) (chidennCoordMap_nodal hN xNode hr ▸ hxr)

/-- **Nodal polynomial reproduction**: at `ξNode r` (`r ∈ elemNodes`) with `xNode r ∈ physDom`,
`chidennShapeFun` reproduces degree-`≤ p` polynomials at `xNode r`. -/
theorem sum_chidennShapeFun_mul_eval_eq_nodal
    (hN : IsCHiDeNNElementBasis elemNodes elemDom ξNode N)
    (hW : IsCHiDeNNPatchFamily elemNodes patch physDom xNode p W)
    {P : ℝ[X]} (hP : P.natDegree ≤ p) {r : ι} (hr : r ∈ elemNodes) (hxr : xNode r ∈ physDom) :
    ∑ k ∈ chidennElemPatch elemNodes patch,
      chidennShapeFun elemNodes patch N W xNode k (ξNode r) * P.eval (xNode k) =
        P.eval (xNode r) := by
  simpa [chidennCoordMap_nodal hN xNode hr] using
    sum_chidennShapeFun_mul_eval_eq hN hW hP (hN.mem_elemDom r hr)
      (chidennCoordMap_nodal hN xNode hr ▸ hxr)

/-- **Nodal Kronecker delta**: for every `r ∈ elemNodes` and `k : ι`,
`chidennShapeFun elemNodes patch N W xNode k (ξNode r) = if k = r then 1 else 0`. -/
theorem chidennShapeFun_nodal (hN : IsCHiDeNNElementBasis elemNodes elemDom ξNode N)
    (hW : IsCHiDeNNPatchFamily elemNodes patch physDom xNode p W) {r : ι} (hr : r ∈ elemNodes)
    (k : ι) :
    chidennShapeFun elemNodes patch N W xNode k (ξNode r) = if k = r then 1 else 0 := by
  rw [chidennShapeFun_def, chidennCoordMap_nodal hN xNode hr]
  by_cases hkr_mem : k ∈ patch r
  · have hmem : r ∈ elemNodes.filter (fun i ↦ k ∈ patch i) := Finset.mem_filter.mpr ⟨hr, hkr_mem⟩
    have hcongr : ∀ i ∈ elemNodes.filter (fun i ↦ k ∈ patch i),
        N i (ξNode r) * W i k (xNode r) = if i = r then W r k (xNode r) else 0 := by
      intro i hi; rw [Finset.mem_filter] at hi
      rw [hN.kronecker i hi.1 r hr]; by_cases hir : i = r <;> simp [hir]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_ite_eq' _ r]; simp only [hmem, ↓reduceIte]
    exact hW.kronecker r hr k hkr_mem r (hW.self_mem_patch r hr)
  · have hk_ne_r : k ≠ r := fun h ↦ hkr_mem (h ▸ hW.self_mem_patch r hr)
    simp only [hk_ne_r, ↓reduceIte]; refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Finset.mem_filter] at hi
    rw [hN.kronecker i hi.1 r hr]; simp [show i ≠ r from fun h ↦ hkr_mem (h ▸ hi.2)]

/-- **Exact nodal interpolation**: at `ξNode r` (`r ∈ elemNodes`), `chidennDoubleInterp`
evaluates to `u r`. -/
theorem chidennDoubleInterp_nodal (hN : IsCHiDeNNElementBasis elemNodes elemDom ξNode N)
    (hW : IsCHiDeNNPatchFamily elemNodes patch physDom xNode p W) (u : ι → ℝ) {r : ι}
    (hr : r ∈ elemNodes) : chidennDoubleInterp elemNodes patch N W xNode u (ξNode r) = u r := by
  rw [chidennDoubleInterp_eq_sum_chidennShapeFun]
  have hr_patch : r ∈ chidennElemPatch elemNodes patch :=
    mem_chidennElemPatch_iff.mpr ⟨r, hr, hW.self_mem_patch r hr⟩
  have hcongr : ∀ k ∈ chidennElemPatch elemNodes patch,
      chidennShapeFun elemNodes patch N W xNode k (ξNode r) * u k =
        if k = r then u r else 0 := by
    intro k _; rw [chidennShapeFun_nodal hN hW hr k]; by_cases hkr : k = r <;> simp [hkr]
  rw [Finset.sum_congr rfl hcongr, Finset.sum_ite_eq' _ r]; simp [hr_patch]

end WithBasisAndPatch

end CHiDeNNProperties

/-! ### Concrete 1D Linear Mesh Instantiation and Sharp `s ≥ p` Patch-Size Necessity -/

section Mesh1D

/-- Two-node element index set `{e.castSucc, e.succ}` of element `e : Fin M` in a 1D mesh. -/
def elemNodes1D {M : ℕ} (e : Fin M) : Finset (Fin (M + 1)) := {e.castSucc, e.succ}
theorem elemNodes1D_def {M : ℕ} (e : Fin M) : elemNodes1D e = {e.castSucc, e.succ} := by rfl
@[simp, grind =] theorem mem_elemNodes1D_iff {M : ℕ} {e : Fin M} {i : Fin (M + 1)} :
    i ∈ elemNodes1D e ↔ i = e.castSucc ∨ i = e.succ := by simp [elemNodes1D_def]

private lemma castSucc_ne_succ_1D {M : ℕ} (e : Fin M) : e.castSucc ≠ e.succ := by
  intro h; have hval := congrArg Fin.val h
  simp only [Fin.val_castSucc, Fin.val_succ] at hval; omega

@[simp, grind =] theorem card_elemNodes1D {M : ℕ} (e : Fin M) : (elemNodes1D e).card = 2 := by
  rw [elemNodes1D_def]; exact Finset.card_pair (castSucc_ne_succ_1D e)

/-- Reference natural coordinates `-1` and `1` for the endpoints of 1D linear element `e`. -/
def elemRefNode1D {M : ℕ} (e : Fin M) (i : Fin (M + 1)) : ℝ := if i = e.castSucc then -1 else 1
theorem elemRefNode1D_def {M : ℕ} (e : Fin M) (i : Fin (M + 1)) :
    elemRefNode1D e i = if i = e.castSucc then -1 else 1 := by rfl
@[simp, grind =] theorem elemRefNode1D_castSucc {M : ℕ} (e : Fin M) :
    elemRefNode1D e e.castSucc = -1 := by simp [elemRefNode1D_def]
@[simp, grind =] theorem elemRefNode1D_succ {M : ℕ} (e : Fin M) :
    elemRefNode1D e e.succ = 1 := by rw [elemRefNode1D_def]; simp [(castSucc_ne_succ_1D e).symm]

/-- Compactly supported, globally continuous 1D linear reference tent shape functions for element
`e : Fin M`, coinciding with `(1 - ξ) / 2` and `(1 + ξ) / 2` on `[-1, 1]`. -/
noncomputable def refLinearShape1D {M : ℕ} (e : Fin M) (i : Fin (M + 1)) (ξ : ℝ) : ℝ :=
  if i = e.castSucc then max 0 (1 - |ξ + 1| / 2)
  else if i = e.succ then max 0 (1 - |ξ - 1| / 2) else 0
theorem refLinearShape1D_def {M : ℕ} (e : Fin M) (i : Fin (M + 1)) (ξ : ℝ) :
    refLinearShape1D e i ξ = if i = e.castSucc then max 0 (1 - |ξ + 1| / 2)
      else if i = e.succ then max 0 (1 - |ξ - 1| / 2) else 0 := by rfl

/-- Global continuity of `refLinearShape1D e i` on `ℝ`. -/
theorem continuous_refLinearShape1D {M : ℕ} (e : Fin M) (i : Fin (M + 1)) :
    Continuous (refLinearShape1D e i) := by
  have heq : refLinearShape1D e i = fun ξ ↦ if i = e.castSucc then max 0 (1 - |ξ + 1| / 2)
      else if i = e.succ then max 0 (1 - |ξ - 1| / 2) else 0 :=
    funext (refLinearShape1D_def e i)
  rw [heq]
  split_ifs <;> fun_prop

/-- On `Set.Icc (-1 : ℝ) 1`, the left linear shape function equals `(1 - ξ) / 2`. -/
theorem refLinearShape1D_castSucc_of_mem_Icc {M : ℕ} (e : Fin M) {ξ : ℝ}
    (hξ : ξ ∈ Icc (-1 : ℝ) 1) : refLinearShape1D e e.castSucc ξ = (1 - ξ) / 2 := by
  rw [refLinearShape1D_def]; simp only [↓reduceIte, abs_of_nonneg (by linarith [hξ.1] : 0 ≤ ξ + 1)]
  rw [show 1 - (ξ + 1) / 2 = (1 - ξ) / 2 by ring]; exact max_eq_right (by linarith [hξ.2])

/-- On `Set.Icc (-1 : ℝ) 1`, the right linear shape function equals `(1 + ξ) / 2`. -/
theorem refLinearShape1D_succ_of_mem_Icc {M : ℕ} (e : Fin M) {ξ : ℝ}
    (hξ : ξ ∈ Icc (-1 : ℝ) 1) : refLinearShape1D e e.succ ξ = (1 + ξ) / 2 := by
  rw [refLinearShape1D_def]
  simp only [(castSucc_ne_succ_1D e).symm, ↓reduceIte,
    abs_of_nonpos (by linarith [hξ.2] : ξ - 1 ≤ 0)]
  rw [show 1 - -(ξ - 1) / 2 = (1 + ξ) / 2 by ring]; exact max_eq_right (by linarith [hξ.1])

/-- Compact support of `refLinearShape1D e i` on `ℝ` (supported within `[-3, 3]`). -/
theorem hasCompactSupport_refLinearShape1D {M : ℕ} (e : Fin M) (i : Fin (M + 1)) :
    HasCompactSupport (refLinearShape1D e i) := by
  refine HasCompactSupport.of_support_subset_isCompact (K := Icc (-3 : ℝ) 3) isCompact_Icc ?_
  intro ξ hξ; rw [Function.mem_support] at hξ; by_contra hnot; refine hξ ?_
  have htent : ∀ c ∈ Icc (-1 : ℝ) 1, max 0 (1 - |ξ - c| / 2) = 0 := fun c hc ↦ by
    rw [max_eq_left_iff]; rcases lt_or_ge ξ (-3) with hlt | hge
    · rw [abs_of_neg (by linarith [hc.1])]; linarith [hc.1]
    · have hgt : 3 < ξ := lt_of_not_ge fun hle ↦ hnot ⟨hge, hle⟩
      rw [abs_of_pos (by linarith [hc.2])]; linarith [hc.2]
  rw [refLinearShape1D_def]; split_ifs
  · simpa [sub_neg_eq_add] using htent (-1) ⟨by norm_num, by norm_num⟩
  · exact htent 1 ⟨by norm_num, by norm_num⟩
  · rfl

/-- Every 1D linear reference element satisfies `IsCHiDeNNElementBasis` on `[-1, 1]`. -/
theorem isCHiDeNNElementBasis_refLinearShape1D {M : ℕ} (e : Fin M) :
    IsCHiDeNNElementBasis (elemNodes1D e) (Icc (-1 : ℝ) 1) (elemRefNode1D e)
      (refLinearShape1D e) where
  mem_elemDom r hr := by rcases mem_elemNodes1D_iff.mp hr with rfl | rfl <;> norm_num
  sum_eq_one ξ hξ := by
    rw [elemNodes1D_def, Finset.sum_pair (castSucc_ne_succ_1D e),
      refLinearShape1D_castSucc_of_mem_Icc e hξ, refLinearShape1D_succ_of_mem_Icc e hξ]; ring
  kronecker i hi r hr := by
    rcases mem_elemNodes1D_iff.mp hi with rfl | rfl <;>
      rcases mem_elemNodes1D_iff.mp hr with rfl | rfl <;>
      simp [refLinearShape1D_def, castSucc_ne_succ_1D e, (castSucc_ne_succ_1D e).symm] <;> norm_num
  compactSupport i _ := hasCompactSupport_refLinearShape1D e i

/-- Affine isoparametric coordinate mapping on 1D element `e` for `ξ ∈ [-1, 1]`. -/
theorem chidennCoordMap_refLinearShape1D_eq {M : ℕ} (e : Fin M) (xNode : Fin (M + 1) → ℝ)
    {ξ : ℝ} (hξ : ξ ∈ Icc (-1 : ℝ) 1) :
    chidennCoordMap (elemNodes1D e) (refLinearShape1D e) xNode ξ =
      (1 - ξ) / 2 * xNode e.castSucc + (1 + ξ) / 2 * xNode e.succ := by
  rw [chidennCoordMap_def, elemNodes1D_def, Finset.sum_pair (castSucc_ne_succ_1D e),
    refLinearShape1D_castSucc_of_mem_Icc e hξ, refLinearShape1D_succ_of_mem_Icc e hξ]

/-- Image of `[-1, 1]` under the 1D linear isoparametric coordinate map lies in `[x_e, x_{e+1}]`. -/
theorem chidennCoordMap_refLinearShape1D_mem_Icc {M : ℕ} (e : Fin M)
    {xNode : Fin (M + 1) → ℝ} (hle : xNode e.castSucc ≤ xNode e.succ)
    {ξ : ℝ} (hξ : ξ ∈ Icc (-1 : ℝ) 1) :
    chidennCoordMap (elemNodes1D e) (refLinearShape1D e) xNode ξ ∈
      Icc (xNode e.castSucc) (xNode e.succ) := by
  rw [chidennCoordMap_refLinearShape1D_eq e xNode hξ]
  have h1 : 0 ≤ (1 - ξ) / 2 := by linarith [hξ.2]
  have h2 : 0 ≤ (1 + ξ) / 2 := by linarith [hξ.1]
  constructor
  · nlinarith
  · nlinarith

/-- One-dimensional `s`-layer nodal patch `A^i_s` around node `i : Fin (M + 1)`. -/
def nodalPatch1D (M s : ℕ) (i : Fin (M + 1)) : Finset (Fin (M + 1)) :=
  Finset.univ.filter fun j : Fin (M + 1) ↦ (i : ℕ) ≤ (j : ℕ) + s ∧ (j : ℕ) ≤ (i : ℕ) + s
theorem nodalPatch1D_def (M s : ℕ) (i : Fin (M + 1)) :
    nodalPatch1D M s i = Finset.univ.filter
      fun j : Fin (M + 1) ↦ (i : ℕ) ≤ (j : ℕ) + s ∧ (j : ℕ) ≤ (i : ℕ) + s := by rfl
@[simp, grind =] theorem mem_nodalPatch1D_iff {M s : ℕ} {i j : Fin (M + 1)} :
    j ∈ nodalPatch1D M s i ↔ (i : ℕ) ≤ (j : ℕ) + s ∧ (j : ℕ) ≤ (i : ℕ) + s := by
  simp [nodalPatch1D_def]
/-- Every mesh node `i` belongs to its own `s`-layer nodal patch `nodalPatch1D M s i`. -/
theorem self_mem_nodalPatch1D (M s : ℕ) (i : Fin (M + 1)) : i ∈ nodalPatch1D M s i := by
  simp

/-- Concrete two-layer (`s = 2`) interior patch window `[I - 2, I + 2]` at node `x_I`. -/
theorem mem_nodalPatch1D_two_left {M I : ℕ} (hI_lo : 2 ≤ I) (hI_hi : I + 3 ≤ M)
    (j : Fin (M + 1)) :
    j ∈ nodalPatch1D M 2 ⟨I, by omega⟩ ↔ I - 2 ≤ (j : ℕ) ∧ (j : ℕ) ≤ I + 2 := by
  simp only [mem_nodalPatch1D_iff]; omega

/-- Concrete two-layer (`s = 2`) interior patch window `[I - 1, I + 3]` at node `x_{I + 1}`. -/
theorem mem_nodalPatch1D_two_right {M I : ℕ} (hI_lo : 2 ≤ I) (hI_hi : I + 3 ≤ M)
    (j : Fin (M + 1)) :
    j ∈ nodalPatch1D M 2 ⟨I + 1, by omega⟩ ↔ I - 1 ≤ (j : ℕ) ∧ (j : ℕ) ≤ I + 3 := by
  simp only [mem_nodalPatch1D_iff]; omega

/-- Elemental `s = 2` patch union `[I - 2, I + 3]` on interior element `{x_I, x_{I+1}}`. -/
theorem mem_chidennElemPatch_two_1D {M I : ℕ} (hI_lo : 2 ≤ I) (hI_hi : I + 3 ≤ M)
    (j : Fin (M + 1)) :
    j ∈ chidennElemPatch (elemNodes1D (⟨I, by omega⟩ : Fin M)) (nodalPatch1D M 2) ↔
      I - 2 ≤ (j : ℕ) ∧ (j : ℕ) ≤ I + 3 := by
  rw [mem_chidennElemPatch_iff]
  refine ⟨fun ⟨i, hi, hj⟩ ↦ ?_, fun ⟨hlo, hhi⟩ ↦ ?_⟩
  · rcases mem_elemNodes1D_iff.mp hi with rfl | rfl
    · have hj' := (mem_nodalPatch1D_two_left hI_lo hI_hi j).mp hj; omega
    · have hj' := (mem_nodalPatch1D_two_right hI_lo hI_hi j).mp hj; omega
  · by_cases hj2 : (j : ℕ) ≤ I + 2
    · exact ⟨⟨I, by omega⟩, mem_elemNodes1D_iff.mpr (Or.inl rfl),
        (mem_nodalPatch1D_two_left hI_lo hI_hi j).mpr ⟨hlo, hj2⟩⟩
    · exact ⟨⟨I + 1, by omega⟩, mem_elemNodes1D_iff.mpr (Or.inr rfl),
        (mem_nodalPatch1D_two_right hI_lo hI_hi j).mpr ⟨by omega, hhi⟩⟩

/-- **Patch-cardinality lower bound**: for `s ≤ M`, `s + 1 ≤ (nodalPatch1D M s i).card`. -/
theorem card_nodalPatch1D_ge {M s : ℕ} (hsM : s ≤ M) (i : Fin (M + 1)) :
    s + 1 ≤ (nodalPatch1D M s i).card := by
  let emb : Fin (s + 1) ↪ Fin (M + 1) :=
    ⟨fun t ↦ ⟨min (i : ℕ) (M - s) + t.1, by omega⟩, fun t₁ t₂ h ↦ Fin.ext (by
      have hv : min (i : ℕ) (M - s) + t₁.1 = min (i : ℕ) (M - s) + t₂.1 := congrArg Fin.val h
      omega)⟩
  have hsub : Finset.univ.map emb ⊆ nodalPatch1D M s i := by
    intro j hj; rcases Finset.mem_map.mp hj with ⟨t, -, rfl⟩; rw [mem_nodalPatch1D_iff]
    have hval : ((emb t : Fin (M + 1)) : ℕ) = min (i : ℕ) (M - s) + t.1 := rfl
    rw [hval]; omega
  simpa using Finset.card_le_card hsub

/-- **Boundary patch cardinality**: at node `0 : Fin (M + 1)` (`s ≤ M`), card equals `s + 1`. -/
theorem card_nodalPatch1D_zero {M s : ℕ} (hsM : s ≤ M) :
    (nodalPatch1D M s 0).card = s + 1 := by
  let emb : Fin (s + 1) ↪ Fin (M + 1) :=
    ⟨fun t ↦ ⟨t.1, by omega⟩, fun t₁ t₂ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
  have heq : nodalPatch1D M s 0 = Finset.univ.map emb := by
    ext j; simp only [mem_nodalPatch1D_iff, Fin.val_zero, zero_le, zero_add, true_and,
      Finset.mem_map, Finset.mem_univ, emb]
    exact ⟨fun hj ↦ ⟨⟨j.1, by omega⟩, Fin.ext rfl⟩, fun ⟨t, ht⟩ ↦ by
      have hv : j.1 = t.1 := (congrArg Fin.val ht).symm; omega⟩
  rw [heq, Finset.card_map, Finset.card_fin]

/-- Explicit 1D Lagrange patch weight `(Lagrange.basis (nodalPatch1D M s i) xNode k).eval x`. -/
noncomputable def lagrangePatchWeight1D (M s : ℕ) (xNode : Fin (M + 1) → ℝ)
    (i k : Fin (M + 1)) (x : ℝ) : ℝ :=
  (Lagrange.basis (nodalPatch1D M s i) xNode k).eval x
theorem lagrangePatchWeight1D_def (M s : ℕ) (xNode : Fin (M + 1) → ℝ)
    (i k : Fin (M + 1)) (x : ℝ) : lagrangePatchWeight1D M s xNode i k x =
      (Lagrange.basis (nodalPatch1D M s i) xNode k).eval x := by rfl

/-- Global continuity of `lagrangePatchWeight1D M s xNode i k`. -/
theorem continuous_lagrangePatchWeight1D (M s : ℕ) (xNode : Fin (M + 1) → ℝ)
    (i k : Fin (M + 1)) : Continuous (lagrangePatchWeight1D M s xNode i k) := by
  have heq : lagrangePatchWeight1D M s xNode i k =
      fun x ↦ (Lagrange.basis (nodalPatch1D M s i) xNode k).eval x :=
    funext (lagrangePatchWeight1D_def M s xNode i k)
  rw [heq]
  exact (Lagrange.basis (nodalPatch1D M s i) xNode k).continuous

/-- **1D patch-family instantiation**: for `StrictMono xNode`, `p ≤ s ≤ M`, and any physical
domain `physDom : Set ℝ` (e.g. `Set.univ`), `lagrangePatchWeight1D M s xNode` satisfies
`IsCHiDeNNPatchFamily` of order `p`. -/
theorem isCHiDeNNPatchFamily_lagrangePatchWeight1D {M p s : ℕ} (e : Fin M) (physDom : Set ℝ)
    {xNode : Fin (M + 1) → ℝ} (hx : StrictMono xNode) (hps : p ≤ s) (hsM : s ≤ M) :
    IsCHiDeNNPatchFamily (elemNodes1D e) (nodalPatch1D M s) physDom xNode p
      (lagrangePatchWeight1D M s xNode) where
  self_mem_patch i _ := self_mem_nodalPatch1D M s i
  kronecker i _ k hk j hj := by
    rw [lagrangePatchWeight1D_def]
    have hInj : Set.InjOn xNode (nodalPatch1D M s i) := hx.injective.injOn
    by_cases hkj : k = j
    · subst hkj; simp [Lagrange.eval_basis_self hInj hk]
    · simp [hkj, Lagrange.eval_basis_of_ne hkj hj]
  reproduce_poly i _ P hP x _ := by
    have hInj : Set.InjOn xNode (nodalPatch1D M s i) := hx.injective.injOn
    have hcard := (Nat.add_le_add_right hps 1).trans (card_nodalPatch1D_ge hsM i)
    have hdeg : P.degree < ((nodalPatch1D M s i).card : WithBot ℕ) := by
      rcases eq_or_ne P 0 with rfl | hP0
      · rw [Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
      · rw [Polynomial.degree_eq_natDegree hP0]; exact Nat.cast_lt.mpr (by omega)
    conv_rhs => rw [Lagrange.eq_interpolate hInj hdeg]
    rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [Polynomial.eval_mul, Polynomial.eval_C, mul_comm, lagrangePatchWeight1D_def]

/-- Assembled 1D C-HiDeNN convolution shape function on linear element `e : Fin M`. -/
noncomputable def chidennShapeFun1D (M s : ℕ) (xNode : Fin (M + 1) → ℝ) (e : Fin M)
    (k : Fin (M + 1)) (ξ : ℝ) : ℝ :=
  chidennShapeFun (elemNodes1D e) (nodalPatch1D M s) (refLinearShape1D e)
    (lagrangePatchWeight1D M s xNode) xNode k ξ
theorem chidennShapeFun1D_def (M s : ℕ) (xNode : Fin (M + 1) → ℝ) (e : Fin M)
    (k : Fin (M + 1)) (ξ : ℝ) : chidennShapeFun1D M s xNode e k ξ =
      chidennShapeFun (elemNodes1D e) (nodalPatch1D M s) (refLinearShape1D e)
        (lagrangePatchWeight1D M s xNode) xNode k ξ := by rfl

/-- **Arbitrary-order `p ≤ s` reproduction on 1D linear elements** while global nodal degrees of
freedom `Fin (M + 1) → ℝ` retain dimension `M + 1`. -/
theorem chidenn1D_reproduces_poly_on_linear_elem {M p s : ℕ} (e : Fin M)
    {xNode : Fin (M + 1) → ℝ} (hx : StrictMono xNode) (hps : p ≤ s) (hsM : s ≤ M) :
    Module.finrank ℝ (Fin (M + 1) → ℝ) = M + 1 ∧
      (∀ k : Fin (M + 1), Continuous (chidennShapeFun1D M s xNode e k) ∧
        HasCompactSupport (chidennShapeFun1D M s xNode e k)) ∧
      (∀ ξ ∈ Icc (-1 : ℝ) 1,
        ∑ k ∈ chidennElemPatch (elemNodes1D e) (nodalPatch1D M s),
          chidennShapeFun1D M s xNode e k ξ = 1) ∧
      (∀ k : Fin (M + 1),
        chidennShapeFun1D M s xNode e k (-1) = (if k = e.castSucc then 1 else 0) ∧
        chidennShapeFun1D M s xNode e k 1 = (if k = e.succ then 1 else 0)) ∧
      (∀ P : ℝ[X], P.natDegree ≤ p → ∀ ξ ∈ Icc (-1 : ℝ) 1,
        ∑ k ∈ chidennElemPatch (elemNodes1D e) (nodalPatch1D M s),
          chidennShapeFun1D M s xNode e k ξ * P.eval (xNode k) =
            P.eval ((1 - ξ) / 2 * xNode e.castSucc + (1 + ξ) / 2 * xNode e.succ)) := by
  have hN := isCHiDeNNElementBasis_refLinearShape1D e
  have hW := isCHiDeNNPatchFamily_lagrangePatchWeight1D e Set.univ hx hps hsM
  refine ⟨by simp, fun k ↦ ⟨?_, ?_⟩, fun ξ hξ ↦ ?_, fun k ↦ ⟨?_, ?_⟩, fun P hP ξ hξ ↦ ?_⟩
  · have heq : chidennShapeFun1D M s xNode e k = chidennShapeFun (elemNodes1D e) (nodalPatch1D M s)
        (refLinearShape1D e) (lagrangePatchWeight1D M s xNode) xNode k :=
      funext (chidennShapeFun1D_def M s xNode e k)
    rw [heq]
    exact continuous_chidennShapeFun xNode k (fun i _ ↦ continuous_refLinearShape1D e i)
      (fun i _ _ ↦ continuous_lagrangePatchWeight1D M s xNode i k)
  · have heq : chidennShapeFun1D M s xNode e k = chidennShapeFun (elemNodes1D e) (nodalPatch1D M s)
        (refLinearShape1D e) (lagrangePatchWeight1D M s xNode) xNode k :=
      funext (chidennShapeFun1D_def M s xNode e k)
    rw [heq]
    exact hasCompactSupport_chidennShapeFun _ _ xNode k hN.compactSupport
  · simpa [chidennShapeFun1D_def] using sum_chidennShapeFun_eq_one hN hW hξ (Set.mem_univ _)
  · simpa [chidennShapeFun1D_def] using
      chidennShapeFun_nodal hN hW (mem_elemNodes1D_iff.mpr (Or.inl rfl)) k
  · simpa [chidennShapeFun1D_def] using
      chidennShapeFun_nodal hN hW (mem_elemNodes1D_iff.mpr (Or.inr rfl)) k
  · simpa [chidennShapeFun1D_def, chidennCoordMap_refLinearShape1D_eq e xNode hξ] using
      sum_chidennShapeFun_mul_eval_eq hN hW hP hξ (Set.mem_univ _)

/-- **Concrete cubic (`p = 3, s = 3`) C-HiDeNN witness on linear 2-node elements** (`M = 4`,
5 global nodal DOFs): every linear element `e : Fin 4` reproduces all cubics on `[-1, 1]`. -/
theorem chidenn1D_cubic_on_linear_mesh_witness (e : Fin 4) {P : ℝ[X]} (hP : P.natDegree ≤ 3)
    {ξ : ℝ} (hξ : ξ ∈ Icc (-1 : ℝ) 1) :
    ∑ k ∈ chidennElemPatch (elemNodes1D e) (nodalPatch1D 4 3),
      chidennShapeFun1D 4 3 (fun i : Fin 5 ↦ (i : ℝ)) e k ξ * P.eval (k : ℝ) =
        P.eval ((1 - ξ) / 2 * (e.castSucc : ℝ) + (1 + ξ) / 2 * (e.succ : ℝ)) := by
  have hx : StrictMono (fun i : Fin 5 ↦ (i : ℝ)) := fun _ _ hab ↦ Nat.cast_lt.mpr hab
  exact (chidenn1D_reproduces_poly_on_linear_elem (p := 3) e hx (by omega) (by omega)).2.2.2.2
    P hP ξ hξ

/-- **Sharp `s ≥ p` necessity (impossibility when `s < p`)**: at boundary node `0` (`s ≤ M`), if
`s < p`, no weights on `nodalPatch1D M s 0` reproduce degree-`p` polynomials off-node. -/
theorem not_exists_reproducing_weights_nodalPatch1D_zero_of_lt {M s p : ℕ} (hsM : s ≤ M)
    (hsp : s < p) (xNode : Fin (M + 1) → ℝ) {xStar : ℝ}
    (hxStar : ∀ j ∈ nodalPatch1D M s 0, xStar ≠ xNode j) :
    ¬ ∃ w : Fin (M + 1) → ℝ, ∀ P : ℝ[X], P.natDegree ≤ p →
      ∑ j ∈ nodalPatch1D M s 0, w j * P.eval (xNode j) = P.eval xStar := by
  rintro ⟨w, hw⟩
  let S := nodalPatch1D M s 0
  let Q : ℝ[X] := ∏ j ∈ S, (Polynomial.X - Polynomial.C (xNode j))
  have hdegQ : Q.natDegree ≤ p := by
    rw [Polynomial.natDegree_prod_of_monic S _ fun j _ ↦ Polynomial.monic_X_sub_C (xNode j)]
    have hsum : (∑ j ∈ S, (Polynomial.X - Polynomial.C (xNode j)).natDegree) = S.card := by simp
    rw [hsum, card_nodalPatch1D_zero hsM]; omega
  have hlhs : ∑ j ∈ S, w j * Q.eval (xNode j) = 0 := Finset.sum_eq_zero fun j hj ↦ by
    rw [Polynomial.eval_prod, Finset.prod_eq_zero hj (by simp), mul_zero]
  have hrhs : Q.eval xStar ≠ 0 := by
    rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff]; intro j hj
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    exact sub_ne_zero.mpr (hxStar j hj)
  exact hrhs ((hw Q hdegQ).symm.trans hlhs)

/-- **Patch-size lower bound `p ≤ s`**: on a strictly monotone mesh (`1 ≤ M`, `s ≤ M`), reproducing
degree-`p` polynomials on `nodalPatch1D M s 0` at `xStar ∈ (xNode 0, xNode 1)` forces `p ≤ s`. -/
theorem patch_size_ge_order_of_reproducing_at_zero {M s p : ℕ} (hM : 1 ≤ M) (hsM : s ≤ M)
    {xNode : Fin (M + 1) → ℝ} (hx : StrictMono xNode) {xStar : ℝ}
    (hxStar : xStar ∈ Ioo (xNode 0) (xNode ⟨1, by omega⟩))
    (hrep : ∃ w : Fin (M + 1) → ℝ, ∀ P : ℝ[X], P.natDegree ≤ p →
      ∑ j ∈ nodalPatch1D M s 0, w j * P.eval (xNode j) = P.eval xStar) : p ≤ s := by
  by_contra hlt; push Not at hlt
  refine not_exists_reproducing_weights_nodalPatch1D_zero_of_lt hsM hlt xNode (fun j _ ↦ ?_) hrep
  by_cases hj0 : j = 0
  · subst hj0; exact hxStar.1.ne'
  · have hj1 : (⟨1, by omega⟩ : Fin (M + 1)) ≤ j := Nat.pos_of_ne_zero fun h0 ↦ hj0 (Fin.ext h0)
    exact (hxStar.2.trans_le (hx.monotone hj1)).ne

end Mesh1D

/-! ### Compactly-Supported 1D Gaussian-RBF RPIM Patch Family (`Matrix.rpiShapeVec`) -/

section RPIMBridge

/-- Continuous compactly-supported plateau cutoff equal to `1` on `[xLo, xHi]` and `0` outside
`[xLo - 1, xHi + 1]`. -/
def rpimPlateauCutoff (xLo xHi x : ℝ) : ℝ :=
  max 0 (min 1 (min (x - (xLo - 1)) ((xHi + 1) - x)))
theorem rpimPlateauCutoff_def (xLo xHi x : ℝ) :
    rpimPlateauCutoff xLo xHi x = max 0 (min 1 (min (x - (xLo - 1)) ((xHi + 1) - x))) := by rfl

/-- Global continuity of `rpimPlateauCutoff xLo xHi`. -/
theorem continuous_rpimPlateauCutoff (xLo xHi : ℝ) : Continuous (rpimPlateauCutoff xLo xHi) := by
  have heq : rpimPlateauCutoff xLo xHi =
      fun x ↦ max 0 (min 1 (min (x - (xLo - 1)) ((xHi + 1) - x))) :=
    funext (rpimPlateauCutoff_def xLo xHi)
  rw [heq]
  fun_prop

/-- `rpimPlateauCutoff xLo xHi` equals `1` on `[xLo, xHi]`. -/
theorem rpimPlateauCutoff_eq_one_of_mem_Icc {xLo xHi x : ℝ} (hx : x ∈ Icc xLo xHi) :
    rpimPlateauCutoff xLo xHi x = 1 := by
  rw [rpimPlateauCutoff_def]
  have hmin : 1 ≤ min (x - (xLo - 1)) ((xHi + 1) - x) :=
    le_min (by linarith [hx.1]) (by linarith [hx.2])
  rw [min_eq_left hmin, max_eq_right zero_le_one]

/-- `rpimPlateauCutoff xLo xHi` vanishes outside `[xLo - 1, xHi + 1]`. -/
theorem rpimPlateauCutoff_eq_zero_of_notMem_Icc {xLo xHi x : ℝ}
    (hx : x ∉ Icc (xLo - 1) (xHi + 1)) : rpimPlateauCutoff xLo xHi x = 0 := by
  rw [rpimPlateauCutoff_def, max_eq_left_iff]
  refine min_le_of_right_le ?_
  rcases lt_or_ge x (xLo - 1) with hlt | hge
  · exact min_le_of_left_le (by linarith)
  · have hgt : xHi + 1 < x := lt_of_not_ge fun hle ↦ hx ⟨hge, hle⟩
    exact min_le_of_right_le (by linarith)

/-- Support of `rpimPlateauCutoff xLo xHi` lies inside `[xLo - 1, xHi + 1]`. -/
theorem support_rpimPlateauCutoff_subset (xLo xHi : ℝ) :
    Function.support (rpimPlateauCutoff xLo xHi) ⊆ Icc (xLo - 1) (xHi + 1) := by
  intro x hx; by_contra hnot
  exact hx (rpimPlateauCutoff_eq_zero_of_notMem_Icc hnot)

/-- `rpimPlateauCutoff xLo xHi` has compact support on `ℝ`. -/
theorem hasCompactSupport_rpimPlateauCutoff (xLo xHi : ℝ) :
    HasCompactSupport (rpimPlateauCutoff xLo xHi) :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    (support_rpimPlateauCutoff_subset xLo xHi)

/-- Kernel matrix `R_{i,j} = exp(-((x_i - x_j)/a)^2)` on finite node set `S`. -/
noncomputable def rpimKernelMatrix {ι : Type*} (S : Finset ι) (xNode : ι → ℝ)
    (a : ℝ) : Matrix S S ℝ :=
  Matrix.of fun i j : S ↦ Real.exp (-((xNode i.1 - xNode j.1) / a) ^ 2)
theorem rpimKernelMatrix_def {ι : Type*} (S : Finset ι) (xNode : ι → ℝ) (a : ℝ) :
    rpimKernelMatrix S xNode a =
      Matrix.of fun i j : S ↦ Real.exp (-((xNode i.1 - xNode j.1) / a) ^ 2) := by rfl

/-- Univariate monomial Vandermonde matrix `P_{i,m} = x_i^m` (`0 ≤ m ≤ p`) on `S`. -/
noncomputable def rpimPolyMatrix {ι : Type*} (S : Finset ι) (xNode : ι → ℝ)
    (p : ℕ) : Matrix S (Fin (p + 1)) ℝ :=
  Matrix.of fun i (k : Fin (p + 1)) ↦ (xNode i.1) ^ (k : ℕ)
theorem rpimPolyMatrix_def {ι : Type*} (S : Finset ι) (xNode : ι → ℝ) (p : ℕ) :
    rpimPolyMatrix S xNode p =
      Matrix.of fun i (k : Fin (p + 1)) ↦ (xNode i.1) ^ (k : ℕ) := by rfl

private lemma posDef_rpimKernelMatrix {ι : Type*} {S : Finset ι} {xNode : ι → ℝ}
    (hx : Set.InjOn xNode S) {a : ℝ} (ha : 0 < a) :
    (rpimKernelMatrix S xNode a).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun c hc ↦ ?_
  · ext i j
    simp only [Matrix.conjTranspose_apply, rpimKernelMatrix_def, Matrix.of_apply, star_trivial]
    ring_nf
  · obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hc
    obtain ⟨N, hN⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos_iff.mpr ⟨i₀⟩).ne'
    let e : Fin (N + 1) ≃ S := (Fintype.equivFinOfCardEq hN).symm
    let pt : S → EuclideanSpace ℝ (Fin 1) := fun i ↦ WithLp.toLp 2 ![xNode i.1]
    have hpt : Function.Injective pt := fun i j hij ↦ Subtype.ext (hx i.2 j.2 (by
      simpa [pt] using congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) hij))
    have hc' : c ∘ e ≠ 0 := fun h0 ↦ hi₀ (by simpa using congrFun h0 (e.symm i₀))
    have hker_eq : ∀ i j : S, rpimKernelMatrix S xNode a i j =
        RadialBasis.gaussianKernel (a⁻¹ ^ 2) (pt i) (pt j) := fun i j ↦ by
      have hnorm : ‖pt i - pt j‖ ^ 2 = (xNode i.1 - xNode j.1) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [pt, Real.norm_eq_abs, sq_abs]
      simp only [rpimKernelMatrix_def, Matrix.of_apply, RadialBasis.gaussianKernel_def, hnorm]
      congr 1; ring
    have hpos := (Matrix.isStrictlyCPD_iff.mp (RadialBasis.isStrictlyCPD_bot_gaussianKernel
      (V := EuclideanSpace ℝ (Fin 1)) (t := a⁻¹ ^ 2) (by positivity))).2
      N (pt ∘ e) (hpt.comp e.injective) (c ∘ e) hc' (by simp)
    have hquad : (∑ j : Fin (N + 1), ∑ k : Fin (N + 1),
        (c ∘ e) j * (c ∘ e) k * RadialBasis.gaussianKernel (a⁻¹ ^ 2) (pt (e j)) (pt (e k))) =
        star c ⬝ᵥ (rpimKernelMatrix S xNode a *ᵥ c) := by
      rw [Fintype.sum_equiv e
        (fun j ↦ ∑ k : Fin (N + 1),
          (c ∘ e) j * (c ∘ e) k * RadialBasis.gaussianKernel (a⁻¹ ^ 2) (pt (e j)) (pt (e k)))
        (fun i : S ↦ ∑ k : Fin (N + 1),
          c i * c (e k) * RadialBasis.gaussianKernel (a⁻¹ ^ 2) (pt i) (pt (e k)))
        (fun _ ↦ rfl)]
      trans ∑ i : S, ∑ j : S, c i * c j * rpimKernelMatrix S xNode a i j
      · refine Finset.sum_congr rfl fun i _ ↦ Fintype.sum_equiv e
          (fun k ↦ c i * c (e k) * RadialBasis.gaussianKernel (a⁻¹ ^ 2) (pt i) (pt (e k)))
          (fun j : S ↦ c i * c j * rpimKernelMatrix S xNode a i j)
          (fun k ↦ by rw [hker_eq i (e k)])
      · simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    exact hquad ▸ hpos

private lemma injective_rpimPolyMatrix_mulVec {ι : Type*} {S : Finset ι} {xNode : ι → ℝ}
    (hx : Set.InjOn xNode S) {p : ℕ} (hp : p + 1 ≤ S.card) :
    Function.Injective (rpimPolyMatrix S xNode p).mulVec := by
  change Function.Injective (rpimPolyMatrix S xNode p).mulVecLin
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro β hβ
  have hPβ : rpimPolyMatrix S xNode p *ᵥ β = 0 := LinearMap.mem_ker.mp hβ
  let Q : ℝ[X] := ∑ k : Fin (p + 1), Polynomial.C (β k) * Polynomial.X ^ (k : ℕ)
  have hQ0 : Q = 0 := by
    by_contra hne
    have hdeg : Q.natDegree ≤ p := by
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ ↦ ?_
      exact (Polynomial.natDegree_C_mul_X_pow_le (β k) k.1).trans (Nat.lt_succ_iff.mp k.2)
    have hsub : Finset.univ.image (fun i : S ↦ xNode i.1) ⊆ Q.roots.toFinset := by
      intro x hx_img
      rcases Finset.mem_image.mp hx_img with ⟨i, -, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def]
      have hi : ∑ k : Fin (p + 1), (xNode i.1) ^ (k : ℕ) * β k = 0 := by
        simpa [Matrix.mulVec, dotProduct, rpimPolyMatrix_def] using congrFun hPβ i
      simp only [Q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      rw [Finset.sum_congr rfl fun m _ ↦ mul_comm _ _]
      exact hi
    have hinj : Function.Injective (fun i : S ↦ xNode i.1) :=
      fun i j h ↦ Subtype.ext (hx i.2 j.2 h)
    have hcard_le : p + 1 ≤ Q.natDegree := calc
      p + 1 ≤ S.card := hp
      _ = Fintype.card S := (Fintype.card_coe S).symm
      _ = (Finset.univ.image (fun i : S ↦ xNode i.1)).card :=
        (Finset.card_image_of_injective Finset.univ hinj).symm
      _ ≤ Q.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ Q.roots.card := Multiset.toFinset_card_le _
      _ ≤ Q.natDegree := Polynomial.card_roots' Q
    omega
  ext k
  have hk := congrArg (fun R : ℝ[X] ↦ R.coeff (k : ℕ)) hQ0
  have hk' : (∑ m : Fin (p + 1), if k = m then β m else 0) = 0 := by
    simpa [Q, ← Fin.ext_iff] using hk
  simpa using hk'

private lemma isUnit_rpiSaddleMatrix_rpim {ι : Type*} [DecidableEq ι] {S : Finset ι}
    {xNode : ι → ℝ} (hx : Set.InjOn xNode S) {p : ℕ} (hp : p + 1 ≤ S.card)
    {a : ℝ} (ha : 0 < a) :
    IsUnit (PaperLib.MovingKriging.rpiSaddleMatrix
      (rpimKernelMatrix S xNode a) (rpimPolyMatrix S xNode p)) := by
  have hpos := posDef_rpimKernelMatrix hx ha
  refine PaperLib.MovingKriging.isUnit_rpiSaddleMatrix_of_ker_anisotropic
    (by ext i j; simp [rpimKernelMatrix_def]; ring_nf)
    (injective_rpimPolyMatrix_mulVec hx hp) fun c hc _ ↦ ?_
  exact (by simpa using hpos.dotProduct_mulVec_pos hc :
    0 < c ⬝ᵥ (rpimKernelMatrix S xNode a *ᵥ c)).ne'

/-- Uncutoff 1D Radial Point Interpolation Method (RPIM) shape weight `w_k(x)` over patch `S`
with Gaussian RBF kernel of dilation `a > 0` and degree-`p` polynomial basis, constructed via
`Matrix.rpiShapeVec`. -/
noncomputable def rpimRawWeight {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (xNode : ι → ℝ) (p : ℕ) (a : ℝ) (k : ι) (x : ℝ) : ℝ :=
  if hk : k ∈ S then
    Matrix.rpiShapeVec (rpimKernelMatrix S xNode a) (rpimPolyMatrix S xNode p)
      (fun j : S ↦ Real.exp (-((x - xNode j.1) / a) ^ 2))
      (fun m : Fin (p + 1) ↦ x ^ (m : ℕ)) ⟨k, hk⟩
  else 0
theorem rpimRawWeight_def {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (xNode : ι → ℝ) (p : ℕ) (a : ℝ) (k : ι) (x : ℝ) :
    rpimRawWeight S xNode p a k x =
      if hk : k ∈ S then
        Matrix.rpiShapeVec (rpimKernelMatrix S xNode a) (rpimPolyMatrix S xNode p)
          (fun j : S ↦ Real.exp (-((x - xNode j.1) / a) ^ 2))
          (fun m : Fin (p + 1) ↦ x ^ (m : ℕ)) ⟨k, hk⟩
      else 0 := by rfl

/-- Global continuity of `rpimRawWeight S xNode p a k`. -/
theorem continuous_rpimRawWeight {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (xNode : ι → ℝ) (p : ℕ) (a : ℝ) (k : ι) :
    Continuous (rpimRawWeight S xNode p a k) := by
  by_cases hk : k ∈ S
  · have heq : rpimRawWeight S xNode p a k = fun x ↦
        Matrix.rpiShapeVec (rpimKernelMatrix S xNode a) (rpimPolyMatrix S xNode p)
          (fun j : S ↦ Real.exp (-((x - xNode j.1) / a) ^ 2))
          (fun m : Fin (p + 1) ↦ x ^ (m : ℕ)) ⟨k, hk⟩ :=
      funext fun x ↦ by simp only [rpimRawWeight_def, hk, ↓reduceDIte]
    rw [heq]
    exact (PaperLib.MovingKriging.contDiff_rpiShapeVec
      (rpimKernelMatrix S xNode a) (rpimPolyMatrix S xNode p)
      (ν := ⊤) (fun j ↦ by fun_prop) (fun m ↦ by fun_prop) ⟨k, hk⟩).continuous
  · have heq : rpimRawWeight S xNode p a k = 0 :=
      funext fun x ↦ by simp only [rpimRawWeight_def, hk, ↓reduceDIte]; rfl
    rw [heq]
    exact continuous_zero

/-- Nodal Kronecker delta of `rpimRawWeight` proved via `Matrix.rpiShapeVec_row`. -/
theorem rpimRawWeight_nodal {ι : Type*} [DecidableEq ι] {S : Finset ι}
    {xNode : ι → ℝ} (hx : Set.InjOn xNode S) {p : ℕ} (hp : p + 1 ≤ S.card)
    {a : ℝ} (ha : 0 < a) {k j : ι} (hk : k ∈ S) (hj : j ∈ S) :
    rpimRawWeight S xNode p a k (xNode j) = if k = j then 1 else 0 := by
  simp only [rpimRawWeight_def, hk, ↓reduceDIte]
  have hrow := PaperLib.MovingKriging.rpiShapeVec_row
    (isUnit_rpiSaddleMatrix_rpim hx hp ha) ⟨j, hj⟩
  have h1 : (fun i : S ↦ Real.exp (-((xNode j - xNode i.1) / a) ^ 2)) =
      rpimKernelMatrix S xNode a ⟨j, hj⟩ := rfl
  have h2 : (fun m : Fin (p + 1) ↦ (xNode j) ^ (m : ℕ)) =
      rpimPolyMatrix S xNode p ⟨j, hj⟩ := rfl
  rw [h1, h2, hrow, Pi.single_apply]
  by_cases hkj : k = j
  · subst hkj; simp
  · have hne : (⟨k, hk⟩ : S) ≠ ⟨j, hj⟩ := fun h ↦ hkj (congrArg Subtype.val h)
    simp [hkj, hne]

/-- Exact degree-`p` polynomial reproduction of `rpimRawWeight` via
`Matrix.rpiShapeVec_dotProduct_mulVec`. -/
theorem sum_rpimRawWeight_mul_eval_eq {ι : Type*} [DecidableEq ι] {S : Finset ι}
    {xNode : ι → ℝ} (hx : Set.InjOn xNode S) {p : ℕ} (hp : p + 1 ≤ S.card)
    {a : ℝ} (ha : 0 < a) {P : ℝ[X]} (hP : P.natDegree ≤ p) (x : ℝ) :
    ∑ j ∈ S, rpimRawWeight S xNode p a j x * P.eval (xNode j) = P.eval x := by
  let β : Fin (p + 1) → ℝ := fun m ↦ P.coeff (m : ℕ)
  have hunit := isUnit_rpiSaddleMatrix_rpim hx hp ha
  have hdot := PaperLib.MovingKriging.rpiShapeVec_dotProduct_mulVec hunit
    (fun j : S ↦ Real.exp (-((x - xNode j.1) / a) ^ 2))
    (fun m : Fin (p + 1) ↦ x ^ (m : ℕ)) β
  have hsum_eq : ∑ j ∈ S, rpimRawWeight S xNode p a j x * P.eval (xNode j) =
      Matrix.rpiShapeVec (rpimKernelMatrix S xNode a) (rpimPolyMatrix S xNode p)
        (fun j : S ↦ Real.exp (-((x - xNode j.1) / a) ^ 2))
        (fun m : Fin (p + 1) ↦ x ^ (m : ℕ)) ⬝ᵥ (rpimPolyMatrix S xNode p *ᵥ β) := by
    rw [← Finset.sum_coe_sort S]
    simp only [dotProduct, Matrix.mulVec, rpimPolyMatrix_def, Matrix.of_apply, β]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [rpimRawWeight_def, j.2, ↓reduceDIte]
    congr 1
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hP), ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun m _ ↦ by ring
  rw [hsum_eq, hdot]
  simp only [dotProduct, β]
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hP), ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun m _ ↦ by ring

/-- Compactly-supported 1D RPIM patch weight multiplying `rpimRawWeight` by `rpimPlateauCutoff`. -/
noncomputable def rpimPatchWeight {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (xNode : ι → ℝ) (p : ℕ) (a xLo xHi : ℝ) (k : ι) (x : ℝ) : ℝ :=
  rpimPlateauCutoff xLo xHi x * rpimRawWeight S xNode p a k x
theorem rpimPatchWeight_def {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (xNode : ι → ℝ) (p : ℕ) (a xLo xHi : ℝ) (k : ι) (x : ℝ) :
    rpimPatchWeight S xNode p a xLo xHi k x =
      rpimPlateauCutoff xLo xHi x * rpimRawWeight S xNode p a k x := by rfl

/-- Global continuity of `rpimPatchWeight`. -/
theorem continuous_rpimPatchWeight {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (xNode : ι → ℝ) (p : ℕ) (a xLo xHi : ℝ) (k : ι) :
    Continuous (rpimPatchWeight S xNode p a xLo xHi k) := by
  have heq : rpimPatchWeight S xNode p a xLo xHi k =
      fun x ↦ rpimPlateauCutoff xLo xHi x * rpimRawWeight S xNode p a k x :=
    funext (rpimPatchWeight_def S xNode p a xLo xHi k)
  rw [heq]
  exact (continuous_rpimPlateauCutoff xLo xHi).mul (continuous_rpimRawWeight S xNode p a k)

/-- Compact support of `rpimPatchWeight` on `ℝ` (supported inside `[xLo - 1, xHi + 1]`). -/
theorem hasCompactSupport_rpimPatchWeight {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (xNode : ι → ℝ) (p : ℕ) (a xLo xHi : ℝ) (k : ι) :
    HasCompactSupport (rpimPatchWeight S xNode p a xLo xHi k) := by
  have heq : rpimPatchWeight S xNode p a xLo xHi k =
      fun x ↦ rpimPlateauCutoff xLo xHi x * rpimRawWeight S xNode p a k x :=
    funext (rpimPatchWeight_def S xNode p a xLo xHi k)
  rw [heq]
  exact (hasCompactSupport_rpimPlateauCutoff xLo xHi).mul_right

/-- Nodal Kronecker delta of `rpimPatchWeight` at patch nodes in `[xLo, xHi]`. -/
theorem rpimPatchWeight_nodal {ι : Type*} [DecidableEq ι] {S : Finset ι}
    {xNode : ι → ℝ} (hx : Set.InjOn xNode S) {p : ℕ} (hp : p + 1 ≤ S.card)
    {a xLo xHi : ℝ} (ha : 0 < a) {k j : ι} (hk : k ∈ S) (hj : j ∈ S)
    (hxj : xNode j ∈ Icc xLo xHi) :
    rpimPatchWeight S xNode p a xLo xHi k (xNode j) = if k = j then 1 else 0 := by
  rw [rpimPatchWeight_def, rpimPlateauCutoff_eq_one_of_mem_Icc hxj, one_mul]
  exact rpimRawWeight_nodal hx hp ha hk hj

/-- Exact degree-`p` polynomial reproduction of `rpimPatchWeight` on `[xLo, xHi]`. -/
theorem sum_rpimPatchWeight_mul_eval_eq {ι : Type*} [DecidableEq ι] {S : Finset ι}
    {xNode : ι → ℝ} (hx : Set.InjOn xNode S) {p : ℕ} (hp : p + 1 ≤ S.card)
    {a xLo xHi : ℝ} (ha : 0 < a) {P : ℝ[X]} (hP : P.natDegree ≤ p)
    {x : ℝ} (hxdom : x ∈ Icc xLo xHi) :
    ∑ j ∈ S, rpimPatchWeight S xNode p a xLo xHi j x * P.eval (xNode j) = P.eval x := by
  have hcongr : ∀ j ∈ S, rpimPatchWeight S xNode p a xLo xHi j x * P.eval (xNode j) =
      rpimRawWeight S xNode p a j x * P.eval (xNode j) := fun j _ ↦ by
    rw [rpimPatchWeight_def, rpimPlateauCutoff_eq_one_of_mem_Icc hxdom, one_mul]
  rw [Finset.sum_congr rfl hcongr]
  exact sum_rpimRawWeight_mul_eval_eq hx hp ha hP x

/-- **General RPIM instantiation of `IsCHiDeNNPatchFamily`**: compactly supported Gaussian-RBF
RPIM patch weights satisfy `IsCHiDeNNPatchFamily` on any physical domain `physDom` contained in
the cutoff plateaus `[xLo i, xHi i]`. -/
theorem isCHiDeNNPatchFamily_rpim {ι : Type*} [DecidableEq ι]
    (elemNodes : Finset ι) (patch : ι → Finset ι) (physDom : Set ℝ)
    (xNode : ι → ℝ) (p : ℕ) {a : ℝ} (ha : 0 < a) (xLo xHi : ι → ℝ)
    (hself : ∀ i ∈ elemNodes, i ∈ patch i)
    (hinj : ∀ i ∈ elemNodes, Set.InjOn xNode (patch i))
    (hcard : ∀ i ∈ elemNodes, p + 1 ≤ (patch i).card)
    (hnodes : ∀ i ∈ elemNodes, ∀ j ∈ patch i, xNode j ∈ Icc (xLo i) (xHi i))
    (hdom : ∀ i ∈ elemNodes, physDom ⊆ Icc (xLo i) (xHi i)) :
    IsCHiDeNNPatchFamily elemNodes patch physDom xNode p
      (fun i k x ↦ rpimPatchWeight (patch i) xNode p a (xLo i) (xHi i) k x) where
  self_mem_patch := hself
  kronecker i hi _ hk _ hj :=
    rpimPatchWeight_nodal (hinj i hi) (hcard i hi) ha hk hj (hnodes i hi _ hj)
  reproduce_poly i hi _ hP _ hx :=
    sum_rpimPatchWeight_mul_eval_eq (hinj i hi) (hcard i hi) ha hP (hdom i hi hx)

/-- Compactly supported 1D Gaussian-RBF RPIM patch weight on mesh `xNode : Fin (M + 1) → ℝ`. -/
noncomputable def rpimPatchWeight1D (M s : ℕ) (xNode : Fin (M + 1) → ℝ) (p : ℕ) (a : ℝ)
    (i k : Fin (M + 1)) (x : ℝ) : ℝ :=
  rpimPatchWeight (nodalPatch1D M s i) xNode p a (xNode 0) (xNode ⟨M, Nat.lt_succ_self M⟩) k x
theorem rpimPatchWeight1D_def (M s : ℕ) (xNode : Fin (M + 1) → ℝ) (p : ℕ) (a : ℝ)
    (i k : Fin (M + 1)) (x : ℝ) :
    rpimPatchWeight1D M s xNode p a i k x =
      rpimPatchWeight (nodalPatch1D M s i) xNode p a
        (xNode 0) (xNode ⟨M, Nat.lt_succ_self M⟩) k x := by rfl

/-- Compact support of `rpimPatchWeight1D`. -/
theorem hasCompactSupport_rpimPatchWeight1D (M s : ℕ) (xNode : Fin (M + 1) → ℝ) (p : ℕ) (a : ℝ)
    (i k : Fin (M + 1)) : HasCompactSupport (rpimPatchWeight1D M s xNode p a i k) :=
  hasCompactSupport_rpimPatchWeight _ _ _ _ _ _ _

/-- **1D RPIM patch family on physical element `[x_e, x_{e+1}]`**: for `StrictMono xNode`,
`p ≤ s ≤ M`, and dilation `a > 0`, `rpimPatchWeight1D M s xNode p a` satisfies
`IsCHiDeNNPatchFamily` on `Icc (xNode e.castSucc) (xNode e.succ)`. -/
theorem isCHiDeNNPatchFamily_rpim1D {M p s : ℕ} (e : Fin M)
    {xNode : Fin (M + 1) → ℝ} (hx : StrictMono xNode) (hps : p ≤ s) (hsM : s ≤ M)
    {a : ℝ} (ha : 0 < a) :
    IsCHiDeNNPatchFamily (elemNodes1D e) (nodalPatch1D M s)
      (Icc (xNode e.castSucc) (xNode e.succ)) xNode p (rpimPatchWeight1D M s xNode p a) := by
  refine isCHiDeNNPatchFamily_rpim (elemNodes1D e) (nodalPatch1D M s)
    (Icc (xNode e.castSucc) (xNode e.succ)) xNode p ha
    (fun _ ↦ xNode 0) (fun _ ↦ xNode ⟨M, Nat.lt_succ_self M⟩)
    (fun i _ ↦ self_mem_nodalPatch1D M s i)
    (fun _ _ ↦ hx.injective.injOn)
    (fun i _ ↦ (Nat.add_le_add_right hps 1).trans (card_nodalPatch1D_ge hsM i))
    (fun _ _ j _ ↦ ⟨hx.monotone (Fin.zero_le j),
      hx.monotone (Fin.le_iff_val_le_val.mpr (Nat.lt_succ_iff.mp j.2))⟩)
    (fun _ _ x hxe ↦ ⟨(hx.monotone (Fin.zero_le e.castSucc)).trans hxe.1,
      hxe.2.trans (hx.monotone (Fin.le_iff_val_le_val.mpr (Nat.lt_succ_iff.mp e.succ.2)))⟩)

/-- **Full C-HiDeNN properties with compactly supported 1D Gaussian-RBF RPIM patch weights** on
linear element `e : Fin M` (`p ≤ s ≤ M`, `a > 0`). -/
theorem chidenn1D_rpim_reproduces_poly {M p s : ℕ} (e : Fin M)
    {xNode : Fin (M + 1) → ℝ} (hx : StrictMono xNode) (hps : p ≤ s) (hsM : s ≤ M)
    {a : ℝ} (ha : 0 < a) :
    let W := rpimPatchWeight1D M s xNode p a
    let Ntilde := chidennShapeFun (elemNodes1D e) (nodalPatch1D M s) (refLinearShape1D e) W xNode
    (∀ i k, HasCompactSupport (W i k)) ∧
      (∀ k, Continuous (Ntilde k) ∧ HasCompactSupport (Ntilde k)) ∧
      (∀ ξ ∈ Icc (-1 : ℝ) 1,
        ∑ k ∈ chidennElemPatch (elemNodes1D e) (nodalPatch1D M s), Ntilde k ξ = 1) ∧
      (∀ k : Fin (M + 1),
        Ntilde k (-1) = (if k = e.castSucc then 1 else 0) ∧
        Ntilde k 1 = (if k = e.succ then 1 else 0)) ∧
      (∀ P : ℝ[X], P.natDegree ≤ p → ∀ ξ ∈ Icc (-1 : ℝ) 1,
        ∑ k ∈ chidennElemPatch (elemNodes1D e) (nodalPatch1D M s), Ntilde k ξ * P.eval (xNode k) =
          P.eval ((1 - ξ) / 2 * xNode e.castSucc + (1 + ξ) / 2 * xNode e.succ)) := by
  intro W Ntilde
  have hN := isCHiDeNNElementBasis_refLinearShape1D e
  have hW := isCHiDeNNPatchFamily_rpim1D e hx hps hsM ha
  have hle : xNode e.castSucc ≤ xNode e.succ := hx.monotone (Fin.castSucc_le_succ e)
  refine ⟨fun i k ↦ hasCompactSupport_rpimPatchWeight1D M s xNode p a i k,
    fun k ↦ ⟨continuous_chidennShapeFun xNode k (fun i _ ↦ continuous_refLinearShape1D e i)
      (fun i _ _ ↦ continuous_rpimPatchWeight _ _ _ _ _ _ k),
      hasCompactSupport_chidennShapeFun _ _ xNode k hN.compactSupport⟩,
    fun ξ hξ ↦ sum_chidennShapeFun_eq_one hN hW hξ
      (chidennCoordMap_refLinearShape1D_mem_Icc e hle hξ),
    fun k ↦ ⟨by simpa using chidennShapeFun_nodal hN hW (mem_elemNodes1D_iff.mpr (Or.inl rfl)) k,
      by simpa using chidennShapeFun_nodal hN hW (mem_elemNodes1D_iff.mpr (Or.inr rfl)) k⟩,
    fun P hP ξ hξ ↦ ?_⟩
  simpa [chidennCoordMap_refLinearShape1D_eq e xNode hξ] using
    sum_chidennShapeFun_mul_eval_eq hN hW hP hξ (chidennCoordMap_refLinearShape1D_mem_Icc e hle hξ)

/-- **Concrete non-vacuous RPIM-on-C-HiDeNN witness**: 1D linear element `0 : Fin 2` on nodes
`(0, 1, 2)` with dilation `a = 1`, reproducing order `p = 1`, and patch size `s = 1` satisfies
`IsCHiDeNNPatchFamily` on `[0, 1]`, compact support of `chidennShapeFun`, partition of unity,
nodal Kronecker delta, and exact linear polynomial reproduction. -/
theorem chidenn1D_rpim_witness :
    let xNode : Fin 3 → ℝ := fun i ↦ (i : ℝ)
    let W := rpimPatchWeight1D 2 1 xNode 1 1
    let Ntilde := chidennShapeFun (elemNodes1D (0 : Fin 2)) (nodalPatch1D 2 1)
      (refLinearShape1D (0 : Fin 2)) W xNode
    IsCHiDeNNPatchFamily (elemNodes1D (0 : Fin 2)) (nodalPatch1D 2 1)
        (Icc (0 : ℝ) 1) xNode 1 W ∧
      (∀ k, HasCompactSupport (Ntilde k)) ∧
      (∀ ξ ∈ Icc (-1 : ℝ) 1,
        ∑ k ∈ chidennElemPatch (elemNodes1D (0 : Fin 2)) (nodalPatch1D 2 1), Ntilde k ξ = 1) ∧
      (∀ k : Fin 3,
        Ntilde k (-1) = (if k = 0 then 1 else 0) ∧
        Ntilde k 1 = (if k = 1 then 1 else 0)) ∧
      (∀ P : ℝ[X], P.natDegree ≤ 1 → ∀ ξ ∈ Icc (-1 : ℝ) 1,
        ∑ k ∈ chidennElemPatch (elemNodes1D (0 : Fin 2)) (nodalPatch1D 2 1),
          Ntilde k ξ * P.eval (k : ℝ) = P.eval ((1 + ξ) / 2)) := by
  intro xNode W Ntilde
  have hx : StrictMono xNode := fun _ _ hab ↦ Nat.cast_lt.mpr hab
  have hc0 : (0 : Fin 2).castSucc = (0 : Fin 3) := rfl
  have hc1 : (0 : Fin 2).succ = (1 : Fin 3) := rfl
  have hx0 : xNode (0 : Fin 2).castSucc = 0 := by simp [xNode]
  have hx1 : xNode (0 : Fin 2).succ = 1 := by simp [xNode]
  have hfam : IsCHiDeNNPatchFamily (elemNodes1D (0 : Fin 2)) (nodalPatch1D 2 1)
      (Icc (0 : ℝ) 1) xNode 1 W := by
    have h := isCHiDeNNPatchFamily_rpim1D (M := 2) (p := 1) (s := 1) 0 hx
      le_rfl (by omega) zero_lt_one
    rwa [hx0, hx1] at h
  have hfull := chidenn1D_rpim_reproduces_poly (M := 2) (p := 1) (s := 1) 0 hx
    le_rfl (by omega) zero_lt_one
  refine ⟨hfam, fun k ↦ (hfull.2.1 k).2, hfull.2.2.1, fun k ↦ ?_, fun P hP ξ hξ ↦ ?_⟩
  · have hk := hfull.2.2.2.1 k
    rwa [hc0, hc1] at hk
  · have harg : (1 - ξ) / 2 * xNode (0 : Fin 2).castSucc +
        (1 + ξ) / 2 * xNode (0 : Fin 2).succ = (1 + ξ) / 2 := by
      rw [hx0, hx1]; ring
    have hres := hfull.2.2.2.2 P hP ξ hξ
    rwa [harg] at hres

end RPIMBridge

/-! ### Neural-Network Readout Bridge (`NeuralNetwork.ANN`, Fig. 8(b)) -/

section ANNBridge

/-- Single-layer linear-readout neural network `NeuralNetwork.ANN` with architecture
`[(chidennElemPatch elemNodes patch).card, 1]`, weights `u_k` over `chidennElemPatch`, and zero
bias (Eq. C-HiDeNN 1 / Fig. 8(b)). -/
@[expose] noncomputable def chidennReadoutANN {ι : Type*} [DecidableEq ι]
    (elemNodes : Finset ι) (patch : ι → Finset ι) (u : ι → ℝ) : NeuralNetwork.ANN :=
  NeuralNetwork.ANN.single
    (⟨Matrix.of fun _ (j : Fin (chidennElemPatch elemNodes patch).card) ↦
        u ((chidennElemPatch elemNodes patch).equivFin.symm j).1,
      fun _ ↦ 0⟩ : NeuralNetwork.AffineLayer (chidennElemPatch elemNodes patch).card 1)

theorem chidennReadoutANN_def {ι : Type*} [DecidableEq ι]
    (elemNodes : Finset ι) (patch : ι → Finset ι) (u : ι → ℝ) :
    chidennReadoutANN elemNodes patch u =
      NeuralNetwork.ANN.single
        (⟨Matrix.of fun _ (j : Fin (chidennElemPatch elemNodes patch).card) ↦
            u ((chidennElemPatch elemNodes patch).equivFin.symm j).1,
          fun _ ↦ 0⟩ : NeuralNetwork.AffineLayer (chidennElemPatch elemNodes patch).card 1) := by
            rfl

@[simp, grind =] theorem inDim_chidennReadoutANN {ι : Type*} [DecidableEq ι]
    (elemNodes : Finset ι) (patch : ι → Finset ι) (u : ι → ℝ) :
    (chidennReadoutANN elemNodes patch u).inDim = (chidennElemPatch elemNodes patch).card := rfl

@[simp, grind =] theorem outDim_chidennReadoutANN {ι : Type*} [DecidableEq ι]
    (elemNodes : Finset ι) (patch : ι → Finset ι) (u : ι → ℝ) :
    (chidennReadoutANN elemNodes patch u).outDim = 1 := rfl

@[simp, grind =] theorem dims_chidennReadoutANN {ι : Type*} [DecidableEq ι]
    (elemNodes : Finset ι) (patch : ι → Finset ι) (u : ι → ℝ) :
    (chidennReadoutANN elemNodes patch u).dims = [(chidennElemPatch elemNodes patch).card, 1] := by
  rw [chidennReadoutANN_def, NeuralNetwork.ANN.dims_single]

@[simp, grind =] theorem paramCount_chidennReadoutANN {ι : Type*} [DecidableEq ι]
    (elemNodes : Finset ι) (patch : ι → Finset ι) (u : ι → ℝ) :
    (chidennReadoutANN elemNodes patch u).paramCount =
      (chidennElemPatch elemNodes patch).card + 1 := by
  rw [chidennReadoutANN_def, NeuralNetwork.ANN.paramCount_single, one_mul]

/-- Positivity of network layer dimensions for `chidennReadoutANN` over any nonempty patch. -/
theorem hasPosDims_chidennReadoutANN {ι : Type*} [DecidableEq ι]
    (elemNodes : Finset ι) (patch : ι → Finset ι) (u : ι → ℝ)
    (hne : (chidennElemPatch elemNodes patch).Nonempty) :
    (chidennReadoutANN elemNodes patch u).HasPosDims := by
  rw [chidennReadoutANN_def, NeuralNetwork.ANN.hasPosDims_single]
  exact ⟨hne.card_pos, Nat.one_pos⟩

@[simp, grind =] theorem realize_chidennReadoutANN {ι : Type*} [DecidableEq ι]
    (elemNodes : Finset ι) (patch : ι → Finset ι) (u : ι → ℝ) (act : ℝ → ℝ)
    (x : Fin (chidennElemPatch elemNodes patch).card → ℝ) (i : Fin 1) :
    (chidennReadoutANN elemNodes patch u).realize act x i =
      ∑ j : Fin (chidennElemPatch elemNodes patch).card,
        u ((chidennElemPatch elemNodes patch).equivFin.symm j).1 * x j := by
  dsimp only [chidennReadoutANN]
  rw [NeuralNetwork.ANN.realize_single]
  simp [NeuralNetwork.AffineLayer.eval_apply, Matrix.mulVec, dotProduct]

/-- Assembled vector `(Ñ_k(ξ))_{k ∈ A^e_s}` of C-HiDeNN shape-function activations ordered by
`(chidennElemPatch elemNodes patch).equivFin`. -/
noncomputable def chidennShapeVec {ι : Type*} [DecidableEq ι] (elemNodes : Finset ι)
    (patch : ι → Finset ι) (N : ι → ℝ → ℝ) (W : ι → ι → ℝ → ℝ) (xNode : ι → ℝ)
    (ξ : ℝ) : Fin (chidennElemPatch elemNodes patch).card → ℝ :=
  fun j ↦ chidennShapeFun elemNodes patch N W xNode
    ((chidennElemPatch elemNodes patch).equivFin.symm j).1 ξ

theorem chidennShapeVec_def {ι : Type*} [DecidableEq ι] (elemNodes : Finset ι)
    (patch : ι → Finset ι) (N : ι → ℝ → ℝ) (W : ι → ι → ℝ → ℝ) (xNode : ι → ℝ)
    (ξ : ℝ) :
    chidennShapeVec elemNodes patch N W xNode ξ =
      fun j ↦ chidennShapeFun elemNodes patch N W xNode
        ((chidennElemPatch elemNodes patch).equivFin.symm j).1 ξ := by rfl

@[simp, grind =] theorem chidennShapeVec_apply {ι : Type*} [DecidableEq ι] (elemNodes : Finset ι)
    (patch : ι → Finset ι) (N : ι → ℝ → ℝ) (W : ι → ι → ℝ → ℝ) (xNode : ι → ℝ)
    (ξ : ℝ) (j : Fin (chidennElemPatch elemNodes patch).card) :
    chidennShapeVec elemNodes patch N W xNode ξ j =
      chidennShapeFun elemNodes patch N W xNode
        ((chidennElemPatch elemNodes patch).equivFin.symm j).1 ξ := by rfl

/-- **Neural-network readout equivalence for C-HiDeNN** (Eq. C-HiDeNN 1 / Fig. 8(b)): realizing
`chidennReadoutANN elemNodes patch u` on `chidennShapeVec elemNodes patch N W xNode ξ` recovers
`chidennDoubleInterp elemNodes patch N W xNode u ξ`. -/
theorem realize_chidennReadoutANN_eq_chidennDoubleInterp {ι : Type*} [DecidableEq ι]
    (elemNodes : Finset ι) (patch : ι → Finset ι) (N : ι → ℝ → ℝ)
    (W : ι → ι → ℝ → ℝ) (xNode u : ι → ℝ) (act : ℝ → ℝ) (ξ : ℝ) :
    (chidennReadoutANN elemNodes patch u).realize act
        (chidennShapeVec elemNodes patch N W xNode ξ) (0 : Fin 1) =
      chidennDoubleInterp elemNodes patch N W xNode u ξ := by
  let A := chidennElemPatch elemNodes patch
  rw [realize_chidennReadoutANN, chidennDoubleInterp_eq_sum_chidennShapeFun,
    ← Finset.sum_coe_sort A]
  refine Fintype.sum_equiv A.equivFin.symm
    (fun j ↦ u (A.equivFin.symm j).1 *
      chidennShapeVec elemNodes patch N W xNode ξ j)
    (fun k : A ↦ chidennShapeFun elemNodes patch N W xNode k.1 ξ * u k.1)
    fun j ↦ by rw [chidennShapeVec_apply, mul_comm]

end ANNBridge

end Papers.arxiv_2211_16610
