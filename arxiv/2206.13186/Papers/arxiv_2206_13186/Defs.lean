module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vishal Agrawal, Megha Pandey, Tanmoy Som,
   "Box Dimension and Fractional Integrals of Multivariate Fractal Interpolation Functions",
   arXiv:2206.13186, https://arxiv.org/abs/2206.13186. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import PaperLib.Topology.MetricSpace.BoxDimension
public import PaperLib.Topology.MetricSpace.LowerBoxDimension
public import PaperLib.Dynamics.IteratedFunctionSystem.Hutchinson

/-!
# Core Definitions for Multivariate Fractal Interpolation Functions

This module defines the shared geometric, grid, contraction, oscillation, and IFS structures
for the formalization of Agrawal, Pandey, and Som (2022), *Box Dimension and Fractional
Integrals of Multivariate Fractal Interpolation Functions* (`arXiv:2206.13186`).

## Main definitions
* `UnitCube q`: the unit hypercube `[0, 1]^q ⊆ EuclideanSpace ℝ (Fin q)` with Euclidean metric.
* `graph f`: the graph `{(x, f x) | x ∈ [0, 1]^q} ⊆ EuclideanSpace ℝ (Fin q) × ℝ`, together
  with the continuous linear equivalence `graphEquiv` to `EuclideanSpace ℝ (Fin (q + 1))`.
* `GridPartition`, `uniformPartition`, `GridNet`: partitions and rectangular nets `Δ` on `[0, 1]^q`.
* `ContractionMap`, `ContractionNet`, `affineMap`: coordinate contractions `u_{k, i_k}` and
  repaired affine contractions from Note 3.2.
* `oscillation`: the oscillation `Osc_f[A] = sup_{x, y ∈ A} |f x - f y|` (Section 4).
* `MultivariateFIFData`, `AlphaFractalData`: data structures for Theorem 3.1 and Section 3.2.
-/

namespace Papers.arxiv_2206_13186

open scoped NNReal ENNReal
open Set Metric ContinuousMap

/-! ### Unit Hypercube and Graph -/

/-- The unit hypercube `I^q = [0, 1]^q` as a subtype of `EuclideanSpace ℝ (Fin q)`, inheriting
the Euclidean metric `d_{I^q}(x, y) = √(∑ (x_k - y_k)^2)`. -/
public abbrev UnitCube (q : ℕ) : Type :=
  {x : EuclideanSpace ℝ (Fin q) // ∀ k : Fin q, x k ∈ Icc (0 : ℝ) 1}

public section

/-- The unit hypercube as a subset of `EuclideanSpace ℝ (Fin q)`. -/
def unitCubeSet (q : ℕ) : Set (EuclideanSpace ℝ (Fin q)) :=
  {x | ∀ k : Fin q, x k ∈ Icc (0 : ℝ) 1}

lemma unitCubeSet_def (q : ℕ) :
    unitCubeSet q = {x : EuclideanSpace ℝ (Fin q) | ∀ k : Fin q, x k ∈ Icc (0 : ℝ) 1} := by
  rfl

@[simp] lemma mem_unitCubeSet_iff {q : ℕ} {x : EuclideanSpace ℝ (Fin q)} :
    x ∈ unitCubeSet q ↔ ∀ k : Fin q, x k ∈ Icc (0 : ℝ) 1 := by
  rfl

/-- Constructor for points of `UnitCube q` from a coordinate function `Fin q → ℝ`. -/
def UnitCube.ofFn {q : ℕ} (x : Fin q → ℝ) (hx : ∀ k, x k ∈ Icc (0 : ℝ) 1) : UnitCube q :=
  ⟨WithLp.toLp 2 x, hx⟩

@[simp] lemma UnitCube.ofFn_apply {q : ℕ} (x : Fin q → ℝ)
    (hx : ∀ k, x k ∈ Icc (0 : ℝ) 1) (k : Fin q) :
    (UnitCube.ofFn x hx).1 k = x k := by
  rfl

/-- The origin `(0, ..., 0)` in `UnitCube q`. -/
def UnitCube.origin (q : ℕ) : UnitCube q :=
  UnitCube.ofFn (fun _ => 0) (fun _ => ⟨le_rfl, zero_le_one⟩)

@[simp] lemma UnitCube.origin_apply (q : ℕ) (k : Fin q) :
    (UnitCube.origin q).1 k = 0 := by
  rfl

scoped instance instNonemptyUnitCube (q : ℕ) : Nonempty (UnitCube q) := ⟨UnitCube.origin q⟩

lemma isCompact_unitCubeSet (q : ℕ) : IsCompact (unitCubeSet q) := by
  have hpi : IsCompact (Set.univ.pi (fun _ : Fin q => Icc (0 : ℝ) 1)) :=
    isCompact_univ_pi (fun _ => isCompact_Icc)
  have heq : unitCubeSet q =
      (WithLp.linearEquiv 2 ℝ (Fin q → ℝ)).symm ''
        (Set.univ.pi (fun _ : Fin q => Icc (0 : ℝ) 1)) := by
    ext x
    simp only [mem_unitCubeSet_iff, mem_image, mem_univ_pi]
    constructor
    · intro hx
      refine ⟨x.ofLp, hx, ?_⟩
      rfl
    · rintro ⟨y, hy, rfl⟩ k
      exact hy k
  rw [heq]
  exact hpi.image (WithLp.linearEquiv 2 ℝ (Fin q → ℝ)).symm.continuous_of_finiteDimensional

scoped instance instCompactSpaceUnitCube (q : ℕ) : CompactSpace (UnitCube q) :=
  isCompact_iff_compactSpace.mp (isCompact_unitCubeSet q)

lemma UnitCube.dist_eq {q : ℕ} (x y : UnitCube q) :
    dist x y = √(∑ k : Fin q, (x.1 k - y.1 k) ^ 2) := by
  change dist x.1 y.1 = _
  rw [EuclideanSpace.dist_eq]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Real.dist_eq, sq_abs]

lemma UnitCube.abs_sub_le_dist {q : ℕ} (x y : UnitCube q) (k : Fin q) :
    |x.1 k - y.1 k| ≤ dist x y := by
  rw [UnitCube.dist_eq, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt
    (Finset.single_le_sum (f := fun j : Fin q => (x.1 j - y.1 j) ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ k))

lemma UnitCube.dist_le_sqrt {q : ℕ} (x y : UnitCube q) :
    dist x y ≤ √(q : ℝ) := by
  rw [UnitCube.dist_eq]
  apply Real.sqrt_le_sqrt
  calc ∑ k : Fin q, (x.1 k - y.1 k) ^ 2
      ≤ ∑ _k : Fin q, (1 : ℝ) := by
        refine Finset.sum_le_sum fun k _ => ?_
        have hx := x.2 k
        have hy := y.2 k
        have habs : |x.1 k - y.1 k| ≤ 1 := abs_sub_le_iff.mpr ⟨by linarith [hx.2, hy.1],
          by linarith [hy.2, hx.1]⟩
        nlinarith [sq_abs (x.1 k - y.1 k), abs_nonneg (x.1 k - y.1 k)]
    _ = (q : ℝ) := by simp

/-- The graph `𝒢(f) = {(x, f x) | x ∈ I^q}` inside `EuclideanSpace ℝ (Fin q) × ℝ`. -/
def graph {q : ℕ} (f : UnitCube q → ℝ) : Set (EuclideanSpace ℝ (Fin q) × ℝ) :=
  {p | ∃ x : UnitCube q, p = (x.1, f x)}

lemma graph_def {q : ℕ} (f : UnitCube q → ℝ) :
    graph f = {p | ∃ x : UnitCube q, p = (x.1, f x)} := by
  rfl

@[simp] lemma mem_graph_iff {q : ℕ} {f : UnitCube q → ℝ}
    {p : EuclideanSpace ℝ (Fin q) × ℝ} :
    p ∈ graph f ↔ ∃ x : UnitCube q, p = (x.1, f x) := by
  rfl

lemma mk_mem_graph {q : ℕ} (f : UnitCube q → ℝ) (x : UnitCube q) :
    (x.1, f x) ∈ graph f := ⟨x, rfl⟩

lemma graph_nonempty {q : ℕ} (f : UnitCube q → ℝ) : (graph f).Nonempty :=
  ⟨((UnitCube.origin q).1, f (UnitCube.origin q)), mk_mem_graph f _⟩

lemma isCompact_graph {q : ℕ} {f : UnitCube q → ℝ} (hf : Continuous f) :
    IsCompact (graph f) := by
  have heq : graph f = (fun x : UnitCube q => (x.1, f x)) '' Set.univ := by
    ext p
    simp [mem_graph_iff, eq_comm]
  rw [heq]
  exact isCompact_univ.image (continuous_subtype_val.prodMk hf)

lemma isBounded_graph {q : ℕ} {f : UnitCube q → ℝ} (hf : Continuous f) :
    Bornology.IsBounded (graph f) :=
  (isCompact_graph hf).isBounded

/-- Canonical continuous linear equivalence between `EuclideanSpace ℝ (Fin q) × ℝ` and
`EuclideanSpace ℝ (Fin (q + 1))`, appending the vertical coordinate as the last entry. -/
noncomputable def graphEquiv (q : ℕ) :
    (EuclideanSpace ℝ (Fin q) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (q + 1)) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => WithLp.toLp 2 (Fin.snoc p.1.ofLp p.2)
      invFun := fun v => (WithLp.toLp 2 (Fin.init v.ofLp), v (Fin.last q))
      map_add' := fun p₁ p₂ => by
        ext k
        refine Fin.lastCases ?_ (fun i => ?_) k
        · simp [Fin.snoc_last]
        · simp [Fin.snoc_castSucc]
      map_smul' := fun c p => by
        ext k
        refine Fin.lastCases ?_ (fun i => ?_) k
        · simp [Fin.snoc_last]
        · simp [Fin.snoc_castSucc]
      left_inv := fun p => by
        ext k
        · simp [Fin.init, Fin.snoc_castSucc]
        · simp [Fin.snoc_last]
      right_inv := fun v => by
        ext k
        refine Fin.lastCases ?_ (fun i => ?_) k
        · simp [Fin.snoc_last]
        · simp [Fin.snoc_castSucc, Fin.init] }

lemma graphEquiv_biLipschitz (q : ℕ) :
    ∃ K₁ K₂ : ℝ≥0, BiLipschitzOnWith K₁ K₂ (graphEquiv q) Set.univ := by
  have hlip : LipschitzWith ‖(graphEquiv q).toContinuousLinearMap‖₊ (graphEquiv q) :=
    (graphEquiv q).toContinuousLinearMap.lipschitzWith
  have hanti : AntilipschitzWith ‖(graphEquiv q).symm.toContinuousLinearMap‖₊ (graphEquiv q) :=
    (graphEquiv q).antilipschitzWith
  exact ⟨_, _, hanti.antilipschitzOnWith, hlip.lipschitzOnWith⟩

lemma dimH_graphEquiv_image {q : ℕ} (A : Set (EuclideanSpace ℝ (Fin q) × ℝ)) :
    dimH (graphEquiv q '' A) = dimH A :=
  (graphEquiv q).dimH_image A

lemma lowerBoxDim_graphEquiv_image {q : ℕ} (A : Set (EuclideanSpace ℝ (Fin q) × ℝ)) :
    Metric.lowerBoxDim (graphEquiv q '' A) = Metric.lowerBoxDim A := by
  obtain ⟨K₁, K₂, hbi⟩ := graphEquiv_biLipschitz q
  exact (hbi.mono (subset_univ A)).lowerBoxDim_image

lemma upperBoxDim_graphEquiv_image {q : ℕ} (A : Set (EuclideanSpace ℝ (Fin q) × ℝ)) :
    Metric.upperBoxDim (graphEquiv q '' A) = Metric.upperBoxDim A := by
  obtain ⟨K₁, K₂, hbi⟩ := graphEquiv_biLipschitz q
  exact (hbi.mono (subset_univ A)).upperBoxDim_image

/-! ### Grid Partitions and Rectangular Nets -/

/-- A partition `0 = x_0 < x_1 < ... < x_M = 1` of the unit interval `[0, 1]` into `M ≥ 2`
subintervals. -/
structure GridPartition (M : ℕ) where
  two_le : 2 ≤ M
  /-- The strictly increasing grid nodes `0 = x_0 < x_1 < ... < x_M = 1`. -/
  node : Fin (M + 1) → ℝ
  strictMono : StrictMono node
  zero_eq : node 0 = 0
  last_eq : node ⟨M, Nat.lt_succ_self M⟩ = 1

lemma GridPartition.pos_M {M : ℕ} (P : GridPartition M) : 0 < M :=
  lt_of_lt_of_le (by norm_num) P.two_le

lemma GridPartition.node_mem_Icc {M : ℕ} (P : GridPartition M) (j : Fin (M + 1)) :
    P.node j ∈ Icc (0 : ℝ) 1 := by
  constructor
  · rw [← P.zero_eq]
    exact P.strictMono.monotone (Fin.zero_le j)
  · rw [← P.last_eq]
    exact P.strictMono.monotone (Nat.le_of_lt_succ j.isLt)

/-- The `i`-th closed subinterval `I_{k, i+1} = [x_i, x_{i+1}]` for `i : Fin M`.
Zero-based `i : Fin M` represents the paper's 1-based index `i_k = i.val + 1 ∈ {1, ..., M}`. -/
def GridPartition.subinterval {M : ℕ} (P : GridPartition M) (i : Fin M) : Set ℝ :=
  Icc (P.node i.castSucc) (P.node i.succ)

lemma GridPartition.subinterval_def {M : ℕ} (P : GridPartition M) (i : Fin M) :
    P.subinterval i = Icc (P.node i.castSucc) (P.node i.succ) := by
  rfl

@[simp] lemma GridPartition.mem_subinterval_iff {M : ℕ} (P : GridPartition M) (i : Fin M)
    {x : ℝ} :
    x ∈ P.subinterval i ↔ P.node i.castSucc ≤ x ∧ x ≤ P.node i.succ := by
  rfl

/-- Width `x_{i+1} - x_i` of the `i`-th subinterval. -/
def GridPartition.width {M : ℕ} (P : GridPartition M) (i : Fin M) : ℝ :=
  P.node i.succ - P.node i.castSucc

lemma GridPartition.width_def {M : ℕ} (P : GridPartition M) (i : Fin M) :
    P.width i = P.node i.succ - P.node i.castSucc := by
  rfl

lemma GridPartition.width_pos {M : ℕ} (P : GridPartition M) (i : Fin M) :
    0 < P.width i :=
  sub_pos.mpr (P.strictMono Fin.castSucc_lt_succ)

lemma GridPartition.width_lt_one {M : ℕ} (P : GridPartition M) (i : Fin M) :
    P.width i < 1 := by
  have hM : 2 ≤ M := P.two_le
  by_cases hi : i.val = 0
  · have hlt : i.succ < ⟨M, Nat.lt_succ_self M⟩ := by
      change i.val + 1 < M
      omega
    have h1 : P.node i.succ < 1 := by
      rw [← P.last_eq]
      exact P.strictMono hlt
    have h0 : 0 ≤ P.node i.castSucc := (P.node_mem_Icc i.castSucc).1
    linarith [P.width_def i]
  · have hgt : (0 : Fin (M + 1)) < i.castSucc := by
      change 0 < i.val
      omega
    have h0 : 0 < P.node i.castSucc := by
      rw [← P.zero_eq]
      exact P.strictMono hgt
    have h1 : P.node i.succ ≤ 1 := (P.node_mem_Icc i.succ).2
    linarith [P.width_def i]

lemma GridPartition.exists_subinterval_mem {M : ℕ} (P : GridPartition M)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ∃ i : Fin M, x ∈ P.subinterval i := by
  have hfin : (Finset.univ.filter fun j : Fin (M + 1) => P.node j ≤ x).Nonempty :=
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [P.zero_eq]; exact hx.1⟩⟩
  let j₀ := (Finset.univ.filter fun j : Fin (M + 1) => P.node j ≤ x).max' hfin
  have hj₀_le : P.node j₀ ≤ x := (Finset.mem_filter.mp (Finset.max'_mem _ hfin)).2
  by_cases hlast : j₀.val = M
  · refine ⟨⟨M - 1, Nat.sub_lt P.pos_M Nat.one_pos⟩, ?_, ?_⟩
    · have hle : (⟨M - 1, Nat.sub_lt P.pos_M Nat.one_pos⟩ : Fin M).castSucc ≤ j₀ := by
        change M - 1 ≤ j₀.val
        omega
      exact le_trans (P.strictMono.monotone hle) hj₀_le
    · have heq : (⟨M - 1, Nat.sub_lt P.pos_M Nat.one_pos⟩ : Fin M).succ =
          ⟨M, Nat.lt_succ_self M⟩ := by
        ext; change M - 1 + 1 = M; have := P.pos_M; omega
      rw [heq, P.last_eq]
      exact hx.2
  · have hj₀_lt : j₀.val < M := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ j₀.isLt) hlast
    refine ⟨⟨j₀.val, hj₀_lt⟩, ?_, ?_⟩
    · exact hj₀_le
    · by_contra hgt
      push Not at hgt
      have hmem : (⟨j₀.val, hj₀_lt⟩ : Fin M).succ ∈
          Finset.univ.filter fun j : Fin (M + 1) => P.node j ≤ x :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_lt hgt⟩
      have hle := Finset.le_max' _ _ hmem
      have hlt : j₀ < (⟨j₀.val, hj₀_lt⟩ : Fin M).succ := by
        change j₀.val < j₀.val + 1
        omega
      exact not_lt_of_ge hle hlt

/-- The uniform partition `x_j = j / M` of `[0, 1]` for `M ≥ 2`. -/
noncomputable def uniformPartition (M : ℕ) (hM : 2 ≤ M) : GridPartition M where
  two_le := hM
  node j := (j.val : ℝ) / (M : ℝ)
  strictMono := by
    intro a b hab
    have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
    exact div_lt_div_of_pos_right (Nat.cast_lt.mpr hab) hMpos
  zero_eq := by simp
  last_eq := by
    have hMne : (M : ℝ) ≠ 0 := by positivity
    exact div_self hMne

@[simp] lemma uniformPartition_node (M : ℕ) (hM : 2 ≤ M) (j : Fin (M + 1)) :
    (uniformPartition M hM).node j = (j.val : ℝ) / (M : ℝ) := by
  rfl

lemma uniformPartition_width (M : ℕ) (hM : 2 ≤ M) (i : Fin M) :
    (uniformPartition M hM).width i = 1 / (M : ℝ) := by
  simp only [GridPartition.width_def, uniformPartition_node, Fin.val_succ, Fin.val_castSucc,
    Nat.cast_add, Nat.cast_one]
  ring

/-- A rectangular net `Δ` on `I^q` consisting of a `GridPartition (M k)` in each coordinate
`k : Fin q`. -/
structure GridNet (q : ℕ) (M : Fin q → ℕ) where
  /-- Coordinate-wise partition of `[0, 1]` along each axis `k : Fin q`. -/
  part : ∀ k : Fin q, GridPartition (M k)

/-- Multi-index `(i_1, ..., i_q) ∈ ∏_k {0, ..., M_k - 1}` indexing the sub-cells of `Δ`. -/
public abbrev MultiIdx {q : ℕ} (M : Fin q → ℕ) : Type :=
  ∀ k : Fin q, Fin (M k)

/-- Node multi-index `(j_1, ..., j_q) ∈ ∏_k {0, ..., M_k}` indexing all grid points of `Δ`. -/
public abbrev NodeIdx {q : ℕ} (M : Fin q → ℕ) : Type :=
  ∀ k : Fin q, Fin (M k + 1)

/-- Predicate expressing that a node multi-index lies in `∏_k ∂Σ_{M_k, 0} = ∏_k {0, M_k}`. -/
def IsCornerIdx {q : ℕ} {M : Fin q → ℕ} (j : NodeIdx M) : Prop :=
  ∀ k : Fin q, (j k).val = 0 ∨ (j k).val = M k

lemma isCornerIdx_def {q : ℕ} {M : Fin q → ℕ} (j : NodeIdx M) :
    IsCornerIdx j = ∀ k : Fin q, (j k).val = 0 ∨ (j k).val = M k := by
  rfl

/-- The grid point `(x_{1, j_1}, ..., x_{q, j_q}) ∈ I^q` for a node multi-index `j`. -/
def GridNet.gridPoint {q : ℕ} {M : Fin q → ℕ} (Δ : GridNet q M) (j : NodeIdx M) : UnitCube q :=
  UnitCube.ofFn (fun k => (Δ.part k).node (j k)) (fun k => (Δ.part k).node_mem_Icc (j k))

@[simp] lemma GridNet.gridPoint_apply {q : ℕ} {M : Fin q → ℕ} (Δ : GridNet q M)
    (j : NodeIdx M) (k : Fin q) :
    (Δ.gridPoint j).1 k = (Δ.part k).node (j k) := by
  rfl

/-- The sub-cell `∏_k I_{k, i_k} ⊆ I^q` indexed by `i : MultiIdx M`. -/
def GridNet.cellBox {q : ℕ} {M : Fin q → ℕ} (Δ : GridNet q M) (i : MultiIdx M) :
    Set (UnitCube q) :=
  {x | ∀ k : Fin q, x.1 k ∈ (Δ.part k).subinterval (i k)}

lemma GridNet.cellBox_def {q : ℕ} {M : Fin q → ℕ} (Δ : GridNet q M) (i : MultiIdx M) :
    Δ.cellBox i = {x | ∀ k : Fin q, x.1 k ∈ (Δ.part k).subinterval (i k)} := by
  rfl

@[simp] lemma GridNet.mem_cellBox_iff {q : ℕ} {M : Fin q → ℕ} (Δ : GridNet q M)
    (i : MultiIdx M) {x : UnitCube q} :
    x ∈ Δ.cellBox i ↔ ∀ k : Fin q, x.1 k ∈ (Δ.part k).subinterval (i k) := by
  rfl

lemma GridNet.exists_cellBox_mem {q : ℕ} {M : Fin q → ℕ} (Δ : GridNet q M) (x : UnitCube q) :
    ∃ i : MultiIdx M, x ∈ Δ.cellBox i := by
  have h : ∀ k : Fin q, ∃ i : Fin (M k), x.1 k ∈ (Δ.part k).subinterval i :=
    fun k => (Δ.part k).exists_subinterval_mem (x.2 k)
  choose i hi using h
  exact ⟨i, hi⟩

/-- The alternating parity endpoint map `η(i, j)` mapping boundary indices `{0, M}` to
endpoints of subinterval `i`: `Even i.val` maps `0 ↦ i, M ↦ i + 1`, and `Odd i.val` maps
`0 ↦ i + 1, M ↦ i`. -/
def etaParity {M : ℕ} (i : Fin M) (j : Fin (M + 1)) : Fin (M + 1) :=
  if j.val = 0 then
    if Even i.val then i.castSucc else i.succ
  else
    if Even i.val then i.succ else i.castSucc

lemma etaParity_zero_of_even {M : ℕ} {i : Fin M} (hi : Even i.val) :
    etaParity i 0 = i.castSucc := by
  simp [etaParity, hi]

lemma etaParity_last_of_even {M : ℕ} {i : Fin M} (hM : 0 < M) (hi : Even i.val) :
    etaParity i ⟨M, Nat.lt_succ_self M⟩ = i.succ := by
  have hne : M ≠ 0 := Nat.ne_of_gt hM
  simp [etaParity, hne, hi]

lemma etaParity_zero_of_odd {M : ℕ} {i : Fin M} (hi : Odd i.val) :
    etaParity i 0 = i.succ := by
  have hne : ¬ Even i.val := Nat.not_even_iff_odd.mpr hi
  simp [etaParity, hne]

lemma etaParity_last_of_odd {M : ℕ} {i : Fin M} (hM : 0 < M) (hi : Odd i.val) :
    etaParity i ⟨M, Nat.lt_succ_self M⟩ = i.castSucc := by
  have hne : M ≠ 0 := Nat.ne_of_gt hM
  have hneE : ¬ Even i.val := Nat.not_even_iff_odd.mpr hi
  simp [etaParity, hne, hneE]

/-! ### Coordinate Contractions and Repaired Affine Maps -/

/-- A coordinate contraction homeomorphism `u_{k, i_k} : [0, 1] → [x_i, x_{i+1}]` with
alternating endpoint orientation. -/
structure ContractionMap {M : ℕ} (P : GridPartition M) (i : Fin M) where
  /-- The forward contraction `u_{k, i_k} : [0, 1] → I_{k, i_k}`. -/
  toFun : ℝ → ℝ
  /-- The inverse homeomorphism `u_{k, i_k}^{-1} : I_{k, i_k} → [0, 1]`. -/
  invFun : ℝ → ℝ
  mapsTo : MapsTo toFun (Icc (0 : ℝ) 1) (P.subinterval i)
  inv_mapsTo : MapsTo invFun (P.subinterval i) (Icc (0 : ℝ) 1)
  left_inv : ∀ x ∈ Icc (0 : ℝ) 1, invFun (toFun x) = x
  right_inv : ∀ y ∈ P.subinterval i, toFun (invFun y) = y
  continuousOn : ContinuousOn toFun (Icc (0 : ℝ) 1)
  inv_continuousOn : ContinuousOn invFun (P.subinterval i)
  zero_eq : toFun 0 = P.node (etaParity i 0)
  one_eq : toFun 1 = P.node (etaParity i ⟨M, Nat.lt_succ_self M⟩)
  /-- Contraction factor `μ_{k, i_k} ∈ (0, 1)`. -/
  rate : ℝ
  rate_pos : 0 < rate
  rate_lt_one : rate < 1
  lipschitz : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
    |toFun x - toFun y| ≤ rate * |x - y|

/-- A family of coordinate contractions `u_{k, i_k}` on a net `Δ`. -/
structure ContractionNet {q : ℕ} {M : Fin q → ℕ} (Δ : GridNet q M) where
  /-- The contraction map `u_{k, i_k}` on coordinate `k` and subinterval `i`. -/
  coord : ∀ (k : Fin q) (i : Fin (M k)), ContractionMap (Δ.part k) i

/-- The product contraction `u_{i_1...i_q} : I^q → D_{i_1...i_q} ⊆ I^q`. -/
def ContractionNet.mapBox {q : ℕ} {M : Fin q → ℕ} {Δ : GridNet q M}
    (U : ContractionNet Δ) (i : MultiIdx M) (x : UnitCube q) : UnitCube q :=
  UnitCube.ofFn (fun k => (U.coord k (i k)).toFun (x.1 k)) fun k => by
    have hmem := (U.coord k (i k)).mapsTo (x.2 k)
    exact ⟨le_trans ((Δ.part k).node_mem_Icc _).1 hmem.1,
      le_trans hmem.2 ((Δ.part k).node_mem_Icc _).2⟩

@[simp] lemma ContractionNet.mapBox_apply {q : ℕ} {M : Fin q → ℕ} {Δ : GridNet q M}
    (U : ContractionNet Δ) (i : MultiIdx M) (x : UnitCube q) (k : Fin q) :
    (U.mapBox i x).1 k = (U.coord k (i k)).toFun (x.1 k) := by
  rfl

lemma ContractionNet.mapBox_mem_cellBox {q : ℕ} {M : Fin q → ℕ} {Δ : GridNet q M}
    (U : ContractionNet Δ) (i : MultiIdx M) (x : UnitCube q) :
    U.mapBox i x ∈ Δ.cellBox i :=
  fun k => (U.coord k (i k)).mapsTo (x.2 k)

/-- The inverse map `Q_{i_1...i_q}(x) = (u_{1, i_1}^{-1}(x_1), ..., u_{q, i_q}^{-1}(x_q))`
defined on `D_{i_1...i_q}` (and extended by clamping outside). -/
def ContractionNet.invBox {q : ℕ} {M : Fin q → ℕ} {Δ : GridNet q M}
    (U : ContractionNet Δ) (i : MultiIdx M) (x : UnitCube q) : UnitCube q :=
  UnitCube.ofFn (fun k => max 0 (min 1 ((U.coord k (i k)).invFun (x.1 k)))) fun k => by
    constructor
    · exact le_max_left _ _
    · exact max_le zero_le_one (min_le_left _ _)

lemma ContractionNet.invBox_apply_of_mem {q : ℕ} {M : Fin q → ℕ} {Δ : GridNet q M}
    (U : ContractionNet Δ) {i : MultiIdx M} {x : UnitCube q}
    (hx : x ∈ Δ.cellBox i) (k : Fin q) :
    (U.invBox i x).1 k = (U.coord k (i k)).invFun (x.1 k) := by
  have hmem := (U.coord k (i k)).inv_mapsTo (hx k)
  change max 0 (min 1 ((U.coord k (i k)).invFun (x.1 k))) = _
  rw [min_eq_right hmem.2, max_eq_right hmem.1]

lemma ContractionNet.invBox_mapBox {q : ℕ} {M : Fin q → ℕ} {Δ : GridNet q M}
    (U : ContractionNet Δ) (i : MultiIdx M) (x : UnitCube q) :
    U.invBox i (U.mapBox i x) = x := by
  ext k
  rw [U.invBox_apply_of_mem (U.mapBox_mem_cellBox i x) k, U.mapBox_apply]
  exact (U.coord k (i k)).left_inv (x.1 k) (x.2 k)

lemma ContractionNet.mapBox_invBox {q : ℕ} {M : Fin q → ℕ} {Δ : GridNet q M}
    (U : ContractionNet Δ) {i : MultiIdx M} {x : UnitCube q} (hx : x ∈ Δ.cellBox i) :
    U.mapBox i (U.invBox i x) = x := by
  ext k
  rw [U.mapBox_apply, U.invBox_apply_of_mem hx k]
  exact (U.coord k (i k)).right_inv (x.1 k) (hx k)

/-- Alternating affine slope `a_{k, i_k}`: positive `x_{i+1} - x_i` when `Even i.val`,
and negative `x_i - x_{i+1}` when `Odd i.val`. -/
def affineSlope {M : ℕ} (P : GridPartition M) (i : Fin M) : ℝ :=
  if Even i.val then P.node i.succ - P.node i.castSucc
  else P.node i.castSucc - P.node i.succ

/-- Alternating affine intercept `b_{k, i_k}` mapping `0` to `x_i` when `Even i.val` and to
`x_{i+1}` when `Odd i.val`. -/
def affineIntercept {M : ℕ} (P : GridPartition M) (i : Fin M) : ℝ :=
  if Even i.val then P.node i.castSucc else P.node i.succ

/-- The affine map `u_{k, i_k}(x) = a_{k, i_k} * x + b_{k, i_k}` on `[0, 1]`. -/
def affineMap {M : ℕ} (P : GridPartition M) (i : Fin M) (x : ℝ) : ℝ :=
  affineSlope P i * x + affineIntercept P i

lemma affineSlope_def {M : ℕ} (P : GridPartition M) (i : Fin M) :
    affineSlope P i =
      if Even i.val then P.node i.succ - P.node i.castSucc
      else P.node i.castSucc - P.node i.succ := by
  rfl

lemma affineIntercept_def {M : ℕ} (P : GridPartition M) (i : Fin M) :
    affineIntercept P i = if Even i.val then P.node i.castSucc else P.node i.succ := by
  rfl

@[simp] lemma affineMap_apply {M : ℕ} (P : GridPartition M) (i : Fin M) (x : ℝ) :
    affineMap P i x = affineSlope P i * x + affineIntercept P i := by
  rfl

lemma abs_affineSlope {M : ℕ} (P : GridPartition M) (i : Fin M) :
    |affineSlope P i| = P.width i := by
  have hw := P.width_pos i
  rw [GridPartition.width_def] at hw ⊢
  rw [affineSlope_def]
  split_ifs
  · exact abs_of_pos hw
  · rw [show P.node i.castSucc - P.node i.succ = -(P.node i.succ - P.node i.castSucc) by ring,
      abs_neg, abs_of_pos hw]

lemma affineSlope_ne_zero {M : ℕ} (P : GridPartition M) (i : Fin M) :
    affineSlope P i ≠ 0 := by
  intro h
  have := abs_affineSlope P i
  rw [h, abs_zero] at this
  linarith [P.width_pos i]

/-! ### Oscillation of a Function on a Set -/

/-- The oscillation `Osc_f[A] = sup_{x, y ∈ A} |f x - f y|` of a real-valued function on a
subset `A`. -/
noncomputable def oscillation {X : Type*} (f : X → ℝ) (A : Set X) : ℝ :=
  sSup {r : ℝ | ∃ x ∈ A, ∃ y ∈ A, r = |f x - f y|}

lemma oscillation_def {X : Type*} (f : X → ℝ) (A : Set X) :
    oscillation f A = sSup {r : ℝ | ∃ x ∈ A, ∃ y ∈ A, r = |f x - f y|} := by
  rfl

lemma oscillation_nonneg {X : Type*} (f : X → ℝ) (A : Set X) :
    0 ≤ oscillation f A := by
  rw [oscillation_def]
  by_cases hne : A.Nonempty
  · obtain ⟨x, hx⟩ := hne
    by_cases hbdd : BddAbove {r : ℝ | ∃ x ∈ A, ∃ y ∈ A, r = |f x - f y|}
    · refine le_csSup hbdd ⟨x, hx, x, hx, ?_⟩
      simp
    · rw [Real.sSup_of_not_bddAbove hbdd]
  · have hemp : {r : ℝ | ∃ x ∈ A, ∃ y ∈ A, r = |f x - f y|} = ∅ := by
      ext r; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro ⟨x, hx, _⟩; exact hne ⟨x, hx⟩
    rw [hemp, Real.sSup_empty]

lemma bddAbove_oscillation_set_of_bounded {X : Type*} {f : X → ℝ} {A : Set X}
    {B : ℝ} (hB : ∀ x ∈ A, |f x| ≤ B) :
    BddAbove {r : ℝ | ∃ x ∈ A, ∃ y ∈ A, r = |f x - f y|} := by
  refine ⟨2 * B, ?_⟩
  rintro r ⟨x, hx, y, hy, rfl⟩
  calc |f x - f y| ≤ |f x| + |f y| := abs_sub _ _
    _ ≤ B + B := add_le_add (hB x hx) (hB y hy)
    _ = 2 * B := by ring

lemma bddAbove_oscillation_set_of_continuous {q : ℕ} {f : UnitCube q → ℝ}
    (hf : Continuous f) (A : Set (UnitCube q)) :
    BddAbove {r : ℝ | ∃ x ∈ A, ∃ y ∈ A, r = |f x - f y|} := by
  obtain ⟨B, hB⟩ := (isCompact_univ.image hf.norm).bddAbove
  refine bddAbove_oscillation_set_of_bounded (B := B) fun x _ => ?_
  exact hB ⟨x, mem_univ _, rfl⟩

lemma abs_sub_le_oscillation {X : Type*} {f : X → ℝ} {A : Set X}
    (hbdd : BddAbove {r : ℝ | ∃ x ∈ A, ∃ y ∈ A, r = |f x - f y|})
    {x y : X} (hx : x ∈ A) (hy : y ∈ A) :
    |f x - f y| ≤ oscillation f A :=
  le_csSup hbdd ⟨x, hx, y, hy, rfl⟩

lemma oscillation_le {X : Type*} {f : X → ℝ} {A : Set X} {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ x ∈ A, ∀ y ∈ A, |f x - f y| ≤ C) :
    oscillation f A ≤ C := by
  rw [oscillation_def]
  by_cases hne : A.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    refine csSup_le ⟨|f x₀ - f x₀|, x₀, hx₀, x₀, hx₀, rfl⟩ ?_
    rintro r ⟨x, hx, y, hy, rfl⟩
    exact h x hx y hy
  · have hemp : {r : ℝ | ∃ x ∈ A, ∃ y ∈ A, r = |f x - f y|} = ∅ := by
      ext r; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro ⟨x, hx, _⟩; exact hne ⟨x, hx⟩
    rw [hemp, Real.sSup_empty]
    exact hC

lemma oscillation_mono {X : Type*} {f : X → ℝ} {A B : Set X} (hAB : A ⊆ B)
    (hbdd : BddAbove {r : ℝ | ∃ x ∈ B, ∃ y ∈ B, r = |f x - f y|}) :
    oscillation f A ≤ oscillation f B :=
  oscillation_le (oscillation_nonneg f B) fun _ hx _ hy =>
    abs_sub_le_oscillation hbdd (hAB hx) (hAB hy)

/-! ### Multivariate FIF and α-Fractal Data Structures -/

/-- Data for a multivariate fractal interpolation IFS: continuous vertical maps
`F_{i_1...i_q} : I^q × ℝ → ℝ` that are contractive in the vertical variable, satisfy the corner
interpolation condition, and agree on shared cell faces. -/
structure MultivariateFIFData {q : ℕ} {M : Fin q → ℕ} {Δ : GridNet q M}
    (U : ContractionNet Δ) where
  /-- Prescribed interpolation heights `z_{(1, j_1), ..., (q, j_q)}` at every grid node. -/
  zData : NodeIdx M → ℝ
  /-- Continuous vertical maps `F_{i_1...i_q} : I^q × ℝ → ℝ`. -/
  F : MultiIdx M → UnitCube q × ℝ → ℝ
  continuous_F : ∀ i, Continuous (F i)
  /-- Vertical contraction factors `γ_{i_1...i_q} ∈ (0, 1)`. -/
  gamma : MultiIdx M → ℝ
  gamma_pos : ∀ i, 0 < gamma i
  gamma_lt_one : ∀ i, gamma i < 1
  vertical_contraction : ∀ i (x : UnitCube q) (z₁ z₂ : ℝ),
    |F i (x, z₁) - F i (x, z₂)| ≤ gamma i * |z₁ - z₂|
  vertex_cond : ∀ (i : MultiIdx M) (j : NodeIdx M), IsCornerIdx j →
    F i (Δ.gridPoint j, zData j) = zData (fun k => etaParity (i k) (j k))
  matching_cond : ∀ (i : MultiIdx M) (k : Fin q) (hk : (i k).val + 1 < M k)
    (x : UnitCube q) (z : ℝ),
    x.1 k = (U.coord k (i k)).invFun ((Δ.part k).node (i k).succ) →
    F i (x, z) = F (Function.update i k ⟨(i k).val + 1, hk⟩) (x, z)

/-- The IFS map `Ω_{i_1...i_q} : I^q × ℝ → I^q × ℝ` acting on graphs over `I^q`. -/
noncomputable def MultivariateFIFData.ifsMap {q : ℕ} {M : Fin q → ℕ} {Δ : GridNet q M}
    {U : ContractionNet Δ} (D : MultivariateFIFData U) (i : MultiIdx M)
    (p : EuclideanSpace ℝ (Fin q) × ℝ) : EuclideanSpace ℝ (Fin q) × ℝ := by
  classical
  exact if h : p.1 ∈ unitCubeSet q then
    ((U.mapBox i ⟨p.1, h⟩).1, D.F i (⟨p.1, h⟩, p.2))
  else p

lemma MultivariateFIFData.ifsMap_apply_of_mem {q : ℕ} {M : Fin q → ℕ} {Δ : GridNet q M}
    {U : ContractionNet Δ} (D : MultivariateFIFData U) (i : MultiIdx M)
    (x : UnitCube q) (z : ℝ) :
    D.ifsMap i (x.1, z) = ((U.mapBox i x).1, D.F i (x, z)) := by
  classical
  have hx : x.1 ∈ unitCubeSet q := x.2
  simp [MultivariateFIFData.ifsMap, hx]

/-- Data `(f, α, s)` for a multivariate `α`-fractal function: continuous germ `f`,
scaling function `α` with `‖α‖_∞ < 1`, and base function `s` agreeing with `f` on corners. -/
structure AlphaFractalData {q : ℕ} {M : Fin q → ℕ} {Δ : GridNet q M}
    (U : ContractionNet Δ) where
  /-- Continuous germ function `f ∈ C(I^q)`. -/
  f : C(UnitCube q, ℝ)
  /-- Continuous scaling function `α ∈ C(I^q)` with `‖α‖_∞ < 1`. -/
  alpha : C(UnitCube q, ℝ)
  /-- Continuous base function `s ∈ C(I^q)` matching `f` on the corners of `I^q`. -/
  s : C(UnitCube q, ℝ)
  norm_alpha_lt_one : ‖alpha‖ < 1
  s_eq_f_on_corners : ∀ j : NodeIdx M, IsCornerIdx j →
    s (Δ.gridPoint j) = f (Δ.gridPoint j)

/-- The vertical map `ℋ_{i_1...i_q}(y, z) = f(u_i(y)) + α(u_i(y))(z - s(y))`. -/
def AlphaFractalData.alphaH {q : ℕ} {M : Fin q → ℕ} {Δ : GridNet q M}
    {U : ContractionNet Δ} (A : AlphaFractalData U) (i : MultiIdx M)
    (p : UnitCube q × ℝ) : ℝ :=
  A.f (U.mapBox i p.1) + A.alpha (U.mapBox i p.1) * (p.2 - A.s p.1)

@[simp] lemma AlphaFractalData.alphaH_apply {q : ℕ} {M : Fin q → ℕ} {Δ : GridNet q M}
    {U : ContractionNet Δ} (A : AlphaFractalData U) (i : MultiIdx M)
    (y : UnitCube q) (z : ℝ) :
    A.alphaH i (y, z) = A.f (U.mapBox i y) + A.alpha (U.mapBox i y) * (z - A.s y) := by
  rfl

end

end Papers.arxiv_2206_13186
