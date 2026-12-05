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
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.PiLp

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Core Definitions for Statistical Shape Analysis of Shape Graphs

This module defines the shared mathematical carriers and foundational structures used throughout
the formalization of Aditi Basu Bal, Xiaoyang Guo, Tom Needham, and Anuj Srivastava,
*Statistical Shape Analysis of Shape Graphs with Applications to Retinal Blood-Vessel Networks*
(`arXiv:2211.15514v1`):

* `PlanarPoint`, `planarPt`, `PlanarCurveEdge` (smooth immersion $[0, 1] \to \mathbb{R}^2$
  injective except potentially at endpoints $\{0, 1\}$, together with its arc length
  `PlanarCurveEdge.arcLength`, positivity, chord-length inequality, and SRVF $L^2$-norm identity),
  `PlanarShapeGraph`, `segmentPlanarCurveEdge`, and `twoBranchPlanarShapeGraph` (Section 2,
  `main.tex` line 245).
* `AdjacencyFun`, `toAdjacencyFun`, `ofAdjacencyFun`, and `NodeAttributedGraph` (Section 2.1,
  `main.tex` lines 251–271).
* `subsetQuotientRel`, `subsetQuotientSetoid`, `SubsetQuotient`, `toSubsetQuotient`,
  `RawWeightedShape`, `zeroWeightSlice`, `WeightedShape`, `mkWeightedShape`,
  `WeightedShape.weight`, `WeightedShape.shapeOrDefault`, `WeightedShapeGraph`, and
  `ExtendedPlanarPoint` (Sections 2.3–2.4 and Appendix A, `main.tex` lines 289–362).
-/

public section

namespace Papers.arxiv_2211_15514

open Set MeasureTheory PaperLib
open scoped ContDiff

/-! ### Section 2: Planar shape graphs in `ℝ²` -/

/-- The Euclidean plane `ℝ²`, modeled on the canonical `Mathlib` carrier
`EuclideanSpace ℝ (Fin 2)`. -/
abbrev PlanarPoint : Type := EuclideanSpace ℝ (Fin 2)

/-- Point `(x, y)` in `PlanarPoint = EuclideanSpace ℝ (Fin 2)`. -/
def planarPt (x y : ℝ) : PlanarPoint :=
  WithLp.toLp 2 ![x, y]

theorem planarPt_def (x y : ℝ) : planarPt x y = WithLp.toLp 2 ![x, y] := by
  rfl

@[simp]
theorem planarPt_zero_zero : planarPt 0 0 = 0 := by
  ext i
  fin_cases i <;> rfl

@[simp]
theorem planarPt_apply_zero (x y : ℝ) : (planarPt x y).ofLp 0 = x := by
  rfl

@[simp]
theorem planarPt_apply_one (x y : ℝ) : (planarPt x y).ofLp 1 = y := by
  rfl

theorem planarPt_zero_ne_one_zero : planarPt 0 0 ≠ planarPt 1 0 := by
  intro h
  have h0 : (planarPt 0 0).ofLp 0 = (planarPt 1 0).ofLp 0 := congrArg (fun p ↦ p.ofLp 0) h
  norm_num at h0

theorem planarPt_zero_ne_zero_one : planarPt 0 0 ≠ planarPt 0 1 := by
  intro h
  have h1 : (planarPt 0 0).ofLp 1 = (planarPt 0 1).ofLp 1 := congrArg (fun p ↦ p.ofLp 1) h
  norm_num at h1

/-- A simple compact plane curve edge `C : [0, 1] → ℝ²` of a shape graph (`main.tex` line 245):
a smooth immersion on `[0, 1]` (`ContDiffAt ℝ ⊤` with nonvanishing derivative at every point of
`[0, 1]`) that is injective except potentially at its endpoints `{0, 1}`. -/
@[ext]
structure PlanarCurveEdge where
  /-- Parameterized plane curve `C : ℝ → ℝ²`, read on `[0, 1]`. -/
  curve : ℝ → PlanarPoint
  /-- Smoothness of the curve on an open neighborhood of every point in `[0, 1]`. -/
  contDiffAt : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ⊤ curve t
  /-- Immersion condition: the velocity `deriv curve t` never vanishes on `[0, 1]`. -/
  deriv_ne_zero : ∀ t ∈ Icc (0 : ℝ) 1, deriv curve t ≠ 0
  /-- Injectivity on `[0, 1]` except potentially at the two endpoints `{0, 1}`. -/
  injOn_except_endpoints :
    ∀ ⦃s t : ℝ⦄, s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 → curve s = curve t →
      s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0)

/-- The starting endpoint `C(0) ∈ ℝ²` of a plane curve edge. -/
def PlanarCurveEdge.startPoint (C : PlanarCurveEdge) : PlanarPoint :=
  C.curve 0

/-- The ending endpoint `C(1) ∈ ℝ²` of a plane curve edge. -/
def PlanarCurveEdge.endPoint (C : PlanarCurveEdge) : PlanarPoint :=
  C.curve 1

/-- The two-element (or singleton loop) endpoint set `{C(0), C(1)} ⊆ ℝ²` of a plane curve edge. -/
def PlanarCurveEdge.endpoints (C : PlanarCurveEdge) : Set PlanarPoint :=
  {C.startPoint, C.endPoint}

/-- The geometric trace `C([0, 1]) ⊆ ℝ²` of a plane curve edge. -/
def PlanarCurveEdge.trace (C : PlanarCurveEdge) : Set PlanarPoint :=
  C.curve '' Icc 0 1

/-- The Euclidean arc length `∫ t in 0..1, ‖C'(t)‖` of a smooth plane curve edge. -/
noncomputable def PlanarCurveEdge.arcLength (C : PlanarCurveEdge) : ℝ :=
  ∫ t in (0 : ℝ)..1, ‖deriv C.curve t‖

@[simp]
theorem PlanarCurveEdge.startPoint_def (C : PlanarCurveEdge) :
    C.startPoint = C.curve 0 := by
  rfl

@[simp]
theorem PlanarCurveEdge.endPoint_def (C : PlanarCurveEdge) :
    C.endPoint = C.curve 1 := by
  rfl

theorem PlanarCurveEdge.endpoints_def (C : PlanarCurveEdge) :
    C.endpoints = {C.startPoint, C.endPoint} := by
  rfl

theorem PlanarCurveEdge.trace_def (C : PlanarCurveEdge) :
    C.trace = C.curve '' Icc 0 1 := by
  rfl

theorem PlanarCurveEdge.arcLength_def (C : PlanarCurveEdge) :
    C.arcLength = ∫ t in (0 : ℝ)..1, ‖deriv C.curve t‖ := by
  rfl

theorem PlanarCurveEdge.differentiableAt (C : PlanarCurveEdge) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    DifferentiableAt ℝ C.curve t :=
  (C.contDiffAt t ht).differentiableAt (by simp)

theorem PlanarCurveEdge.continuousOn (C : PlanarCurveEdge) :
    ContinuousOn C.curve (Icc 0 1) :=
  fun t ht ↦ (C.contDiffAt t ht).continuousAt.continuousWithinAt

theorem PlanarCurveEdge.continuousOn_deriv (C : PlanarCurveEdge) :
    ContinuousOn (deriv C.curve) (Icc 0 1) := by
  intro t ht
  have h1 : ContDiffAt ℝ 1 C.curve t := (C.contDiffAt t ht).of_le le_top
  exact (h1.derivWithin (m := 0) (by simp)).continuousAt.continuousWithinAt

theorem PlanarCurveEdge.injOn_Ioo (C : PlanarCurveEdge) :
    InjOn C.curve (Ioo 0 1) := by
  intro s hs t ht hst
  rcases C.injOn_except_endpoints (Ioo_subset_Icc_self hs) (Ioo_subset_Icc_self ht) hst with
    rfl | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · rfl
  · exact False.elim (lt_irrefl (0 : ℝ) hs.1)
  · exact False.elim (lt_irrefl (1 : ℝ) hs.2)

theorem PlanarCurveEdge.startPoint_mem_trace (C : PlanarCurveEdge) :
    C.startPoint ∈ C.trace :=
  ⟨0, left_mem_Icc.mpr zero_le_one, rfl⟩

theorem PlanarCurveEdge.endPoint_mem_trace (C : PlanarCurveEdge) :
    C.endPoint ∈ C.trace :=
  ⟨1, right_mem_Icc.mpr zero_le_one, rfl⟩

theorem PlanarCurveEdge.endpoints_subset_trace (C : PlanarCurveEdge) :
    C.endpoints ⊆ C.trace := by
  intro x hx
  rcases hx with rfl | rfl
  · exact C.startPoint_mem_trace
  · exact C.endPoint_mem_trace

/-- Every smooth immersed curve edge has strictly positive arc length. -/
theorem PlanarCurveEdge.arcLength_pos (C : PlanarCurveEdge) : 0 < C.arcLength := by
  rw [PlanarCurveEdge.arcLength_def]
  refine intervalIntegral.integral_pos zero_lt_one C.continuousOn_deriv.norm
    (fun t _ ↦ norm_nonneg _) ⟨0, left_mem_Icc.mpr zero_le_one, ?_⟩
  exact norm_pos_iff.mpr (C.deriv_ne_zero 0 (left_mem_Icc.mpr zero_le_one))

theorem PlanarCurveEdge.arcLength_nonneg (C : PlanarCurveEdge) : 0 ≤ C.arcLength :=
  C.arcLength_pos.le

/-- Chord-length inequality for a smooth immersed plane curve edge: the Euclidean distance between
its endpoints does not exceed its arc length. -/
theorem PlanarCurveEdge.norm_endPoint_sub_startPoint_le_arcLength (C : PlanarCurveEdge) :
    ‖C.endPoint - C.startPoint‖ ≤ C.arcLength := by
  have hint : IntervalIntegrable (deriv C.curve) volume (0 : ℝ) 1 :=
    C.continuousOn_deriv.intervalIntegrable_of_Icc zero_le_one
  have hftc : ∫ t in (0 : ℝ)..1, deriv C.curve t = C.endPoint - C.startPoint :=
    intervalIntegral.integral_deriv_eq_sub
      (fun t ht ↦ C.differentiableAt (by simpa [uIcc_of_le zero_le_one] using ht)) hint
  rw [← hftc, PlanarCurveEdge.arcLength_def]
  exact intervalIntegral.norm_integral_le_integral_norm zero_le_one

/-- Arc length of a smooth immersed plane curve edge equals the squared `L²([0, 1])` norm of its
Square-Root Velocity Function `InnerProductGeometry.srvCurve C.curve` (`main.tex` line 280). -/
theorem PlanarCurveEdge.arcLength_eq_integral_norm_srvCurve_sq (C : PlanarCurveEdge) :
    C.arcLength = ∫ t in (0 : ℝ)..1, ‖InnerProductGeometry.srvCurve C.curve t‖ ^ 2 := by
  rw [PlanarCurveEdge.arcLength_def]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  exact (InnerProductGeometry.norm_srvCurve_sq C.curve t).symm

/-- A planar shape graph `(V, E)` in `ℝ²` (`main.tex` line 245): a collection of simple smooth
immersed plane curve edges `E` connecting node locations `nodePos : V → ℝ²` such that any two
distinct edges intersect at most at their common endpoints. -/
@[ext]
structure PlanarShapeGraph (V E : Type*) where
  /-- Planar positions of the nodes `V` in `ℝ²`. -/
  nodePos : V → PlanarPoint
  /-- Parameterized plane curves for each edge `e ∈ E`. -/
  edgeCurve : E → PlanarCurveEdge
  /-- Source node of each edge. -/
  src : E → V
  /-- Target node of each edge. -/
  dst : E → V
  /-- Each edge starts at its source node's position. -/
  startPoint_eq : ∀ e : E, (edgeCurve e).startPoint = nodePos (src e)
  /-- Each edge ends at its target node's position. -/
  endPoint_eq : ∀ e : E, (edgeCurve e).endPoint = nodePos (dst e)
  /-- Distinct edges intersect only at shared endpoints
  (`C_i ∩ C_j ⊆ endpoints(C_i) ∩ endpoints(C_j)`). -/
  trace_inter_subset_endpoints :
    ∀ ⦃e₁ e₂ : E⦄, e₁ ≠ e₂ →
      (edgeCurve e₁).trace ∩ (edgeCurve e₂).trace ⊆
        (edgeCurve e₁).endpoints ∩ (edgeCurve e₂).endpoints

/-- The canonical node feature function `F : V → ℝ²` of a planar shape graph (`main.tex` line 278),
mapping each node label `v ∈ V` to its Euclidean location in `ℝ²`. -/
def PlanarShapeGraph.canonicalNodeFeature {V E : Type*} (G : PlanarShapeGraph V E) :
    V → PlanarPoint :=
  G.nodePos

theorem PlanarShapeGraph.canonicalNodeFeature_def {V E : Type*} (G : PlanarShapeGraph V E) :
    G.canonicalNodeFeature = G.nodePos := by
  rfl

@[simp]
theorem PlanarShapeGraph.canonicalNodeFeature_apply {V E : Type*}
    (G : PlanarShapeGraph V E) (v : V) :
    G.canonicalNodeFeature v = G.nodePos v := by
  rfl

private theorem lineMap_eq_smul_add (p q : PlanarPoint) :
    (AffineMap.lineMap p q : ℝ → PlanarPoint) = fun s ↦ s • (q - p) + p := by
  ext s i
  simp [AffineMap.lineMap_apply_module]
  ring

private theorem deriv_lineMap_eq (p q : PlanarPoint) (t : ℝ) :
    deriv (AffineMap.lineMap p q : ℝ → PlanarPoint) t = q - p := by
  rw [lineMap_eq_smul_add]
  have hd : HasDerivAt (fun s : ℝ ↦ s • (q - p) + p) ((1 : ℝ) • (q - p)) t :=
    ((hasDerivAt_id t).smul_const (q - p)).add_const p
  simpa using hd.deriv

/-- Straight line segment in `ℝ²` between distinct points `p ≠ q`, parameterized affinely on
`[0, 1]` as a smooth immersed `PlanarCurveEdge`. -/
noncomputable def segmentPlanarCurveEdge (p q : PlanarPoint) (hpq : p ≠ q) : PlanarCurveEdge where
  curve := AffineMap.lineMap p q
  contDiffAt t _ := by
    rw [lineMap_eq_smul_add]
    exact ((contDiffAt_id.smul contDiffAt_const).add contDiffAt_const)
  deriv_ne_zero t _ := by
    rw [deriv_lineMap_eq]
    exact sub_ne_zero.mpr hpq.symm
  injOn_except_endpoints _ _ _ _ h := Or.inl (AffineMap.lineMap_injective ℝ hpq h)

@[simp]
theorem segmentPlanarCurveEdge_curve (p q : PlanarPoint) (hpq : p ≠ q) (t : ℝ) :
    (segmentPlanarCurveEdge p q hpq).curve t = AffineMap.lineMap p q t := by
  rfl

theorem segmentPlanarCurveEdge_startPoint (p q : PlanarPoint) (hpq : p ≠ q) :
    (segmentPlanarCurveEdge p q hpq).startPoint = p := by
  simp [PlanarCurveEdge.startPoint_def, segmentPlanarCurveEdge_curve]

theorem segmentPlanarCurveEdge_endPoint (p q : PlanarPoint) (hpq : p ≠ q) :
    (segmentPlanarCurveEdge p q hpq).endPoint = q := by
  simp [PlanarCurveEdge.endPoint_def, segmentPlanarCurveEdge_curve]

/-- The arc length of a straight segment edge from `p` to `q` equals `‖q - p‖`. -/
@[simp]
theorem segmentPlanarCurveEdge_arcLength (p q : PlanarPoint) (hpq : p ≠ q) :
    (segmentPlanarCurveEdge p q hpq).arcLength = ‖q - p‖ := by
  rw [PlanarCurveEdge.arcLength_def]
  have hd : ∀ t : ℝ, deriv (segmentPlanarCurveEdge p q hpq).curve t = q - p := fun t ↦ by
    change deriv (AffineMap.lineMap p q : ℝ → PlanarPoint) t = q - p
    exact deriv_lineMap_eq p q t
  simp [hd]

/-- Concrete non-degenerate two-edge planar shape graph in `ℝ²` with three vertices
`v₀ = (0, 0)`, `v₁ = (1, 0)`, `v₂ = (0, 1)` and two orthogonal unit-length line-segment edges
meeting at the common branch node `v₀ = (0, 0)`. -/
noncomputable def twoBranchPlanarShapeGraph : PlanarShapeGraph (Fin 3) (Fin 2) where
  nodePos := ![planarPt 0 0, planarPt 1 0, planarPt 0 1]
  edgeCurve :=
    ![segmentPlanarCurveEdge (planarPt 0 0) (planarPt 1 0) planarPt_zero_ne_one_zero,
      segmentPlanarCurveEdge (planarPt 0 0) (planarPt 0 1) planarPt_zero_ne_zero_one]
  src := ![0, 0]
  dst := ![1, 2]
  startPoint_eq e := by
    fin_cases e <;> simp
  endPoint_eq e := by
    fin_cases e <;> simp
  trace_inter_subset_endpoints e₁ e₂ hne x hx := by
    have hcases : (e₁ = 0 ∧ e₂ = 1) ∨ (e₁ = 1 ∧ e₂ = 0) := by
      fin_cases e₁ <;> fin_cases e₂
      · exact False.elim (hne rfl)
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact False.elim (hne rfl)
    have hx_zero :
        ∀ {s t : ℝ},
          AffineMap.lineMap (planarPt 0 0) (planarPt 1 0) s = x →
          AffineMap.lineMap (planarPt 0 0) (planarPt 0 1) t = x →
          x = planarPt 0 0 := by
      intro s t hs ht
      have hs0 : x.ofLp 1 = 0 := by
        rw [← hs]
        simp [AffineMap.lineMap_apply_module, planarPt_def]
      have ht0 : x.ofLp 0 = 0 := by
        rw [← ht]
        simp [AffineMap.lineMap_apply_module, planarPt_def]
      ext i
      fin_cases i
      · exact ht0
      · exact hs0
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases hx.1 with ⟨s, -, hs⟩
      rcases hx.2 with ⟨t, -, ht⟩
      have hx0 : x = planarPt 0 0 := hx_zero hs ht
      rw [hx0]
      simp [PlanarCurveEdge.endpoints_def]
    · rcases hx.1 with ⟨t, -, ht⟩
      rcases hx.2 with ⟨s, -, hs⟩
      have hx0 : x = planarPt 0 0 := hx_zero hs ht
      rw [hx0]
      simp [PlanarCurveEdge.endpoints_def]

@[simp]
theorem twoBranchPlanarShapeGraph_nodePos :
    twoBranchPlanarShapeGraph.nodePos = ![planarPt 0 0, planarPt 1 0, planarPt 0 1] := by
  rfl

@[simp]
theorem twoBranchPlanarShapeGraph_edgeCurve :
    twoBranchPlanarShapeGraph.edgeCurve =
      ![segmentPlanarCurveEdge (planarPt 0 0) (planarPt 1 0) planarPt_zero_ne_one_zero,
        segmentPlanarCurveEdge (planarPt 0 0) (planarPt 0 1) planarPt_zero_ne_zero_one] := by
  rfl

@[simp]
theorem twoBranchPlanarShapeGraph_src :
    twoBranchPlanarShapeGraph.src = ![0, 0] := by
  rfl

@[simp]
theorem twoBranchPlanarShapeGraph_dst :
    twoBranchPlanarShapeGraph.dst = ![1, 2] := by
  rfl

/-! ### Section 2.1: Attributed graph carriers -/

/-- The space of `X`-attributed graphs (adjacency functions `A : V × V → X`) endowed with the
standard `ℓ₂` product metric (`main.tex` equation (1), ). -/
abbrev AdjacencyFun (V X : Type*) : Type _ :=
  PiLp 2 (fun _ : V × V ↦ X)

/-- Wrap a raw adjacency function `A : V × V → X` as an element of the `ℓ₂` product metric space
`AdjacencyFun V X`. -/
def toAdjacencyFun {V X : Type*} (A : V × V → X) : AdjacencyFun V X :=
  WithLp.toLp 2 A

/-- Extract the underlying function `V × V → X` from `A : AdjacencyFun V X`. -/
def ofAdjacencyFun {V X : Type*} (A : AdjacencyFun V X) : V × V → X :=
  WithLp.ofLp A

theorem toAdjacencyFun_def {V X : Type*} (A : V × V → X) :
    toAdjacencyFun A = WithLp.toLp 2 A := by
  rfl

theorem ofAdjacencyFun_def {V X : Type*} (A : AdjacencyFun V X) :
    ofAdjacencyFun A = WithLp.ofLp A := by
  rfl

@[simp]
theorem ofAdjacencyFun_toAdjacencyFun {V X : Type*} (A : V × V → X) :
    ofAdjacencyFun (toAdjacencyFun A) = A := by
  rfl

@[simp]
theorem toAdjacencyFun_ofAdjacencyFun {V X : Type*} (A : AdjacencyFun V X) :
    toAdjacencyFun (ofAdjacencyFun A) = A := by
  rfl

@[simp]
theorem ofAdjacencyFun_toAdjacencyFun_apply {V X : Type*} (A : V × V → X) (p : V × V) :
    ofAdjacencyFun (toAdjacencyFun A) p = A p := by
  rfl

/-- A node-attributed graph `G = (A, F)` over node set `V` (`main.tex` line 265), consisting of
an `X`-valued adjacency function `adj : V × V → X` and a `Y`-valued node feature function
`nodeFeat : V → Y`. -/
@[ext]
structure NodeAttributedGraph (V X Y : Type*) where
  /-- Edge attribute / adjacency function `A : V × V → X`. -/
  adj : V × V → X
  /-- Node feature function `F : V → Y`. -/
  nodeFeat : V → Y

/-! ### Sections 2.3–2.4 & Appendix A: Subset quotients and weighted shapes -/

/-- Equivalence relation on `X` identifying all points of a subset `Y : Set X` with one another
and leaving points outside `Y` distinct. -/
def subsetQuotientRel {X : Type*} (Y : Set X) (x x' : X) : Prop :=
  x = x' ∨ (x ∈ Y ∧ x' ∈ Y)

theorem subsetQuotientRel_def {X : Type*} (Y : Set X) (x x' : X) :
    subsetQuotientRel Y x x' ↔ x = x' ∨ (x ∈ Y ∧ x' ∈ Y) := by
  rfl

/-- `subsetQuotientRel Y` is an equivalence relation on `X`. -/
theorem subsetQuotientRel_equivalence {X : Type*} (Y : Set X) :
    Equivalence (subsetQuotientRel Y) where
  refl _ := Or.inl rfl
  symm := by
    rintro _ _ (rfl | ⟨hx, hx'⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨hx', hx⟩
  trans := by
    rintro _ _ _ (rfl | ⟨hx, hy⟩) (rfl | ⟨hy', hz⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨hy', hz⟩
    · exact Or.inr ⟨hx, hy⟩
    · exact Or.inr ⟨hx, hz⟩

/-- Setoid on `X` induced by collapsing a subset `Y : Set X` to a single equivalence class. -/
def subsetQuotientSetoid {X : Type*} (Y : Set X) : Setoid X where
  r := subsetQuotientRel Y
  iseqv := subsetQuotientRel_equivalence Y

/-- Quotient space `X / Y` obtained by collapsing a subset `Y : Set X` to a point. -/
abbrev SubsetQuotient {X : Type*} (Y : Set X) : Type _ :=
  Quotient (subsetQuotientSetoid Y)

/-- Canonical quotient projection `X → X / Y`. -/
def toSubsetQuotient {X : Type*} (Y : Set X) (x : X) : SubsetQuotient Y :=
  Quotient.mk (subsetQuotientSetoid Y) x

theorem toSubsetQuotient_def {X : Type*} (Y : Set X) (x : X) :
    toSubsetQuotient Y x = Quotient.mk (subsetQuotientSetoid Y) x := by
  rfl

/-- Two elements of `X` have the same image in `X / Y` if and only if they are equal or both
belong to `Y`. -/
theorem toSubsetQuotient_eq_iff {X : Type*} {Y : Set X} {x x' : X} :
    toSubsetQuotient Y x = toSubsetQuotient Y x' ↔ x = x' ∨ (x ∈ Y ∧ x' ∈ Y) :=
  Quotient.eq

/-- Raw product type $\mathcal{S} \times \mathbb{R}_+$ of pairs `(q, w)` consisting of a shape
`q : S` and a nonnegative weight `w : ℝ≥0`. -/
abbrev RawWeightedShape (S : Type*) : Type _ :=
  S × NNReal

/-- The zero-weight slice $\mathcal{S} \times \{0\} \subseteq \mathcal{S} \times \mathbb{R}_+$. -/
def zeroWeightSlice (S : Type*) : Set (RawWeightedShape S) :=
  {p | p.2 = 0}

@[simp]
theorem mem_zeroWeightSlice_iff {S : Type*} {p : RawWeightedShape S} :
    p ∈ zeroWeightSlice S ↔ p.2 = 0 := by
  rfl

/-- The space of weighted shapes
$\mathcal{W} = (\mathcal{S} \times \mathbb{R}_+) / (\mathcal{S} \times \{0\})$, identifying all
zero-weight pairs `(q, 0)` (`main.tex` line 291). -/
abbrev WeightedShape (S : Type*) : Type _ :=
  SubsetQuotient (zeroWeightSlice S)

/-- Equivalence class `([q], w) ∈ 𝒲` of a shape `q : S` and a nonnegative weight `w : ℝ≥0`. -/
def mkWeightedShape {S : Type*} (q : S) (w : NNReal) : WeightedShape S :=
  toSubsetQuotient (zeroWeightSlice S) (q, w)

theorem mkWeightedShape_def {S : Type*} (q : S) (w : NNReal) :
    mkWeightedShape q w = toSubsetQuotient (zeroWeightSlice S) (q, w) := by
  rfl

/-- Any two shapes with weight zero are identified in `WeightedShape S`. -/
theorem mkWeightedShape_zero_eq {S : Type*} (q₀ q₁ : S) :
    mkWeightedShape q₀ 0 = mkWeightedShape q₁ 0 :=
  toSubsetQuotient_eq_iff.mpr (Or.inr ⟨rfl, rfl⟩)

/-- Two weighted shapes are equal in `WeightedShape S` if and only if they have the same shape and
weight, or both weights vanish. -/
theorem mkWeightedShape_eq_iff {S : Type*} {q₀ q₁ : S} {w₀ w₁ : NNReal} :
    mkWeightedShape q₀ w₀ = mkWeightedShape q₁ w₁ ↔
      (q₀ = q₁ ∧ w₀ = w₁) ∨ (w₀ = 0 ∧ w₁ = 0) := by
  rw [mkWeightedShape_def, mkWeightedShape_def, toSubsetQuotient_eq_iff, Prod.mk.injEq,
    mem_zeroWeightSlice_iff, mem_zeroWeightSlice_iff]

/-- The weight `w : ℝ≥0` of a weighted shape is well-defined on the quotient `WeightedShape S`. -/
def WeightedShape.weight {S : Type*} (x : WeightedShape S) : NNReal :=
  Quotient.lift (fun p : RawWeightedShape S ↦ p.2)
    (by
      rintro ⟨q₀, w₀⟩ ⟨q₁, w₁⟩ (h | ⟨hw₀, hw₁⟩)
      · exact congrArg Prod.snd h
      · exact hw₀.trans hw₁.symm) x

@[simp]
theorem WeightedShape.weight_mk {S : Type*} (q : S) (w : NNReal) :
    (mkWeightedShape q w).weight = w := by
  rfl

/-- Extract the uniquely determined underlying shape `q : S` of a weighted shape `x` with positive
weight `0 < x.weight`, falling back to `q₀` when `x.weight = 0`. -/
noncomputable def WeightedShape.shapeOrDefault {S : Type*} (q₀ : S) (x : WeightedShape S) : S :=
  Quotient.lift (fun p : RawWeightedShape S ↦ if p.2 = 0 then q₀ else p.1)
    (by
      rintro ⟨q₁, w₁⟩ ⟨q₂, w₂⟩ (h | ⟨hw₁, hw₂⟩)
      · cases h; rfl
      · have h1 : w₁ = 0 := hw₁
        have h2 : w₂ = 0 := hw₂
        simp [h1, h2]) x

@[simp]
theorem WeightedShape.shapeOrDefault_mk_zero {S : Type*} (q₀ q : S) :
    (mkWeightedShape q 0).shapeOrDefault q₀ = q₀ := by
  change (if (0 : NNReal) = 0 then q₀ else q) = q₀
  simp

theorem WeightedShape.shapeOrDefault_mk_of_pos {S : Type*} (q₀ q : S) {w : NNReal} (hw : 0 < w) :
    (mkWeightedShape q w).shapeOrDefault q₀ = q := by
  change (if w = 0 then q₀ else q) = q
  simp [hw.ne']

/-- Every weighted shape `x` is recovered by pairing `x.shapeOrDefault q₀` with `x.weight`. -/
theorem WeightedShape.mkWeightedShape_shapeOrDefault {S : Type*} (q₀ : S) (x : WeightedShape S) :
    mkWeightedShape (x.shapeOrDefault q₀) x.weight = x := by
  refine Quotient.inductionOn x fun ⟨q, w⟩ ↦ ?_
  change mkWeightedShape ((mkWeightedShape q w).shapeOrDefault q₀) (mkWeightedShape q w).weight =
    mkWeightedShape q w
  by_cases hw : w = 0
  · subst hw
    simp [mkWeightedShape_zero_eq q₀ q]
  · rw [WeightedShape.shapeOrDefault_mk_of_pos q₀ q (pos_iff_ne_zero.mpr hw),
      WeightedShape.weight_mk]

/-- A weighted shape graph over node set `V` and shape space `S`, represented by a
`WeightedShape S`-valued adjacency function `adj : V × V → WeightedShape S` and an `ℝ²`-valued node
feature function `nodeFeat : V → ℝ²` (`main.tex` line 294). -/
@[ext]
structure WeightedShapeGraph (V S : Type*) where
  /-- The `WeightedShape S`-valued adjacency function $A : V \times V \to \mathcal{W}$. -/
  adj : V × V → WeightedShape S
  /-- The $\mathbb{R}^2$-valued node feature function $F : V \to \mathbb{R}^2$. -/
  nodeFeat : V → PlanarPoint

/-- The extended node feature codomain $\mathbb{R}^2 \cup \{\star\}$ (`main.tex` line 349),
modeled as `Option PlanarPoint`, where `some x` represents a physical node position
$x \in \mathbb{R}^2$ and `none` represents the appended abstract point $\star$ assigned to null
nodes. -/
abbrev ExtendedPlanarPoint : Type := Option PlanarPoint

end Papers.arxiv_2211_15514
