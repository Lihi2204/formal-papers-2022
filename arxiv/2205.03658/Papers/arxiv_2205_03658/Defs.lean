module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikhail Nevskii, "On Some Estimate for the
   Norm of an Interpolation Projector", arXiv:2205.03658, https://arxiv.org/abs/2205.03658, DOI:
   https://doi.org/10.18255/1818-1015-2022-2-92-103. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.DifferenceBody
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Volume.Basic
public import Mathlib.LinearAlgebra.Matrix.HadamardMatrix
public import Mathlib.Topology.ContinuousMap.Compact

import Mathlib.Analysis.Convex.Hull
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Core Definitions and Barycentric Coordinates (`arxiv-2205.03658`)

This module defines the geometric objects and basic Lagrange polynomials for
Mikhail Nevskii, *On Some Estimate for the Norm of an Interpolation Projector*
(`arXiv:2205.03658`):

- The unit cube $Q_n = [0, 1]^n$, symmetric cube $Q_n' = [-1, 1]^n$, their vertex sets,
  the Euclidean unit ball $B_n$, and convex bodies in $\mathbb{R}^n$.
- Nondegenerate $n$-simplices (`Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n`), their
  vertex matrices $\mathbf{S}$, basic Lagrange polynomials $\lambda_j$ (barycentric
  coordinates), and Cramer's rule $\lambda_j(x) = \Delta_j(x) / \Delta$.
- Hadamard numbers, regular simplices, maximum $0/1$ determinants $h_n$, maximum simplex
  volumes $\nu_n$, homothetic simplices $\sigma S$, absorption index $\xi(K; S)$, and the
  ball-interpolation function $\psi(t)$ and index $a$.
-/

namespace Papers.arxiv_2205_03658

public section

open scoped BigOperators Matrix

/-! ### Cubes, Balls, and Convex Bodies -/

/-- The $n$-dimensional unit cube $Q_n = [0, 1]^n \subset \mathbb{R}^n$. -/
def unitCube (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i : Fin n, x i ∈ Set.Icc (0 : ℝ) 1}

theorem unitCube_def (n : ℕ) :
    unitCube n = {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, x i ∈ Set.Icc (0 : ℝ) 1} := by
  rfl

@[simp]
theorem mem_unitCube_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ unitCube n ↔ ∀ i : Fin n, 0 ≤ x i ∧ x i ≤ 1 := by
  simp [unitCube]

/-- The vertex set $\mathrm{ver}(Q_n) = \{0, 1\}^n$ of the unit cube. -/
noncomputable def unitCubeVertices (n : ℕ) : Finset (EuclideanSpace ℝ (Fin n)) :=
  Finset.univ.image fun b : Fin n → Bool ↦
    WithLp.toLp 2 (fun i : Fin n ↦ if b i then (1 : ℝ) else 0)

theorem unitCubeVertices_def (n : ℕ) :
    unitCubeVertices n =
      Finset.univ.image (fun b : Fin n → Bool ↦
        WithLp.toLp 2 (fun i : Fin n ↦ if b i then (1 : ℝ) else 0)) := by
  rfl

@[simp]
theorem mem_unitCubeVertices_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ unitCubeVertices n ↔ ∀ i : Fin n, x i = 0 ∨ x i = 1 := by
  simp only [unitCubeVertices, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨b, rfl⟩ i
    cases hb : b i <;> simp
  · intro hx
    refine ⟨fun i ↦ decide (x i = 1), ?_⟩
    ext i
    rcases hx i with h0 | h1
    · simp [h0]
    · simp [h1]

theorem unitCubeVertices_subset_unitCube (n : ℕ) :
    (unitCubeVertices n : Set (EuclideanSpace ℝ (Fin n))) ⊆ unitCube n := by
  intro x hx
  rw [Finset.mem_coe, mem_unitCubeVertices_iff] at hx
  rw [mem_unitCube_iff]
  intro i
  rcases hx i with h | h <;> simp [h]

theorem zero_mem_unitCubeVertices (n : ℕ) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ unitCubeVertices n := by
  rw [mem_unitCubeVertices_iff]
  intro i
  left
  rfl

theorem unitCubeVertices_nonempty (n : ℕ) : (unitCubeVertices n).Nonempty :=
  ⟨0, zero_mem_unitCubeVertices n⟩

/-- The $n$-dimensional symmetric cube $Q_n' = [-1, 1]^n \subset \mathbb{R}^n$. -/
def symmCube (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i : Fin n, x i ∈ Set.Icc (-1 : ℝ) 1}

theorem symmCube_def (n : ℕ) :
    symmCube n = {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, x i ∈ Set.Icc (-1 : ℝ) 1} := by
  rfl

@[simp]
theorem mem_symmCube_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ symmCube n ↔ ∀ i : Fin n, -1 ≤ x i ∧ x i ≤ 1 := by
  simp [symmCube]

/-- The vertex set $\mathrm{ver}(Q_n') = \{-1, 1\}^n$ of the symmetric cube. -/
noncomputable def symmCubeVertices (n : ℕ) : Finset (EuclideanSpace ℝ (Fin n)) :=
  Finset.univ.image fun b : Fin n → Bool ↦
    WithLp.toLp 2 (fun i : Fin n ↦ if b i then (1 : ℝ) else -1)

theorem symmCubeVertices_def (n : ℕ) :
    symmCubeVertices n =
      Finset.univ.image (fun b : Fin n → Bool ↦
        WithLp.toLp 2 (fun i : Fin n ↦ if b i then (1 : ℝ) else -1)) := by
  rfl

@[simp]
theorem mem_symmCubeVertices_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ symmCubeVertices n ↔ ∀ i : Fin n, x i = 1 ∨ x i = -1 := by
  simp only [symmCubeVertices, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨b, rfl⟩ i
    cases hb : b i <;> simp [hb]
  · intro hx
    refine ⟨fun i ↦ decide (x i = 1), ?_⟩
    ext i
    rcases hx i with h1 | hm1
    · simp [h1]
    · simp [hm1, show (-1 : ℝ) ≠ 1 by norm_num]

theorem symmCubeVertices_subset_symmCube (n : ℕ) :
    (symmCubeVertices n : Set (EuclideanSpace ℝ (Fin n))) ⊆ symmCube n := by
  intro x hx
  rw [Finset.mem_coe, mem_symmCubeVertices_iff] at hx
  rw [mem_symmCube_iff]
  intro i
  rcases hx i with h | h <;> simp [h]

theorem symmCubeVertices_nonempty (n : ℕ) : (symmCubeVertices n).Nonempty := by
  refine ⟨WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ)), ?_⟩
  rw [mem_symmCubeVertices_iff]
  intro i
  left
  rfl

/-- The $n$-dimensional Euclidean unit ball $B_n = B(0; 1) \subset \mathbb{R}^n$. -/
noncomputable def unitBall (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1

theorem unitBall_def (n : ℕ) :
    unitBall n = Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := by
  rfl

@[simp]
theorem mem_unitBall_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ unitBall n ↔ ‖x‖ ≤ 1 := by
  simp [unitBall, Metric.mem_closedBall, dist_zero_right]

theorem isCompact_unitCube (n : ℕ) : IsCompact (unitCube n) := by
  have hpi : IsCompact (Set.univ.pi fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have heq : unitCube n =
      (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm ''
        (Set.univ.pi fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1) := by
    ext x
    simp only [mem_unitCube_iff, Set.mem_image, Set.mem_pi, Set.mem_univ, Set.mem_Icc,
      true_implies]
    constructor
    · intro hx; exact ⟨WithLp.ofLp x, hx, rfl⟩
    · rintro ⟨y, hy, rfl⟩; exact hy
  rw [heq]
  exact hpi.image (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toContinuousLinearEquiv.continuous

instance instCompactSpaceUnitCube (n : ℕ) : CompactSpace (unitCube n) :=
  isCompact_iff_compactSpace.mp (isCompact_unitCube n)

theorem convex_unitCube (n : ℕ) : Convex ℝ (unitCube n) := by
  intro x hx y hy a b ha hb hab
  rw [mem_unitCube_iff] at hx hy ⊢
  intro i
  have hxi := hx i
  have hyi := hy i
  constructor
  · exact add_nonneg (mul_nonneg ha hxi.1) (mul_nonneg hb hyi.1)
  · calc a * x i + b * y i ≤ a * 1 + b * 1 := by
          gcongr
          · exact hxi.2
          · exact hyi.2
      _ = 1 := by linarith

theorem isConvexBody_unitCube (n : ℕ) : Convex.IsConvexBody (unitCube n) := by
  rw [Convex.isConvexBody_iff]
  refine ⟨convex_unitCube n, isCompact_unitCube n, ?_⟩
  refine ⟨WithLp.toLp 2 (fun _ : Fin n ↦ (1 / 2 : ℝ)), ?_⟩
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  refine ⟨1 / 4, by norm_num, fun y hy ↦ ?_⟩
  rw [mem_unitCube_iff]
  intro i
  have hcoord : |y i - (1 / 2 : ℝ)| < 1 / 4 := by
    calc |y i - (1 / 2 : ℝ)| = ‖(y - WithLp.toLp 2 (fun _ : Fin n ↦ (1 / 2 : ℝ))) i‖ := by
          simp [Real.norm_eq_abs]
      _ ≤ ‖y - WithLp.toLp 2 (fun _ : Fin n ↦ (1 / 2 : ℝ))‖ := PiLp.norm_apply_le _ i
      _ = dist y (WithLp.toLp 2 (fun _ : Fin n ↦ (1 / 2 : ℝ))) := (dist_eq_norm _ _).symm
      _ < 1 / 4 := Metric.mem_ball.mp hy
  rw [abs_lt] at hcoord
  constructor <;> linarith

/-- The affine bijection $x \mapsto 2x - (1, \dots, 1)$ mapping $Q_n$ onto $Q_n'$. -/
noncomputable def unitToSymmCubeEquiv (n : ℕ) :
    EuclideanSpace ℝ (Fin n) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun x := WithLp.toLp 2 fun i : Fin n ↦ 2 * x i - 1
  invFun y := WithLp.toLp 2 fun i : Fin n ↦ (y i + 1) / 2
  left_inv x := by ext i; simp
  right_inv y := by ext i; simp; ring
  linear :=
    { toFun := fun v ↦ WithLp.toLp 2 fun i : Fin n ↦ 2 * v i
      invFun := fun v ↦ WithLp.toLp 2 fun i : Fin n ↦ v i / 2
      left_inv := fun v ↦ by ext i; simp
      right_inv := fun v ↦ by ext i; simp; ring
      map_add' := fun u v ↦ by ext i; simp; ring
      map_smul' := fun r v ↦ by ext i; simp; ring }
  map_vadd' p v := by ext i; simp [vadd_eq_add]; ring

@[simp]
theorem unitToSymmCubeEquiv_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    unitToSymmCubeEquiv n x i = 2 * x i - 1 := by
  rfl

@[simp]
theorem unitToSymmCubeEquiv_symm_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (unitToSymmCubeEquiv n).symm x i = (x i + 1) / 2 := by
  rfl

theorem unitToSymmCubeEquiv_image_unitCube (n : ℕ) :
    unitToSymmCubeEquiv n '' unitCube n = symmCube n := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_symmCube_iff]
    intro i
    have hxi := (mem_unitCube_iff.mp hx) i
    rw [unitToSymmCubeEquiv_apply]
    constructor <;> linarith
  · intro hy
    refine ⟨(unitToSymmCubeEquiv n).symm y, ?_, AffineEquiv.apply_symm_apply _ _⟩
    rw [mem_unitCube_iff]
    intro i
    have hyi := (mem_symmCube_iff.mp hy) i
    rw [unitToSymmCubeEquiv_symm_apply]
    constructor <;> linarith

theorem unitToSymmCubeEquiv_image_vertices (n : ℕ) :
    unitToSymmCubeEquiv n '' (unitCubeVertices n : Set _) = (symmCubeVertices n : Set _) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [Finset.mem_coe, mem_symmCubeVertices_iff]
    rw [Finset.mem_coe, mem_unitCubeVertices_iff] at hx
    intro i
    rw [unitToSymmCubeEquiv_apply]
    rcases hx i with h | h
    · right; linarith
    · left; linarith
  · intro hy
    refine ⟨(unitToSymmCubeEquiv n).symm y, ?_, AffineEquiv.apply_symm_apply _ _⟩
    rw [Finset.mem_coe, mem_unitCubeVertices_iff]
    rw [Finset.mem_coe, mem_symmCubeVertices_iff] at hy
    intro i
    rw [unitToSymmCubeEquiv_symm_apply]
    rcases hy i with h | h
    · right; linarith
    · left; linarith

theorem isCompact_symmCube (n : ℕ) : IsCompact (symmCube n) := by
  rw [← unitToSymmCubeEquiv_image_unitCube]
  exact (isCompact_unitCube n).image
    (unitToSymmCubeEquiv n).toAffineMap.continuous_of_finiteDimensional

instance instCompactSpaceSymmCube (n : ℕ) : CompactSpace (symmCube n) :=
  isCompact_iff_compactSpace.mp (isCompact_symmCube n)

theorem convex_symmCube (n : ℕ) : Convex ℝ (symmCube n) := by
  rw [← unitToSymmCubeEquiv_image_unitCube]
  exact (convex_unitCube n).affine_image (unitToSymmCubeEquiv n).toAffineMap

theorem isConvexBody_symmCube (n : ℕ) : Convex.IsConvexBody (symmCube n) := by
  rw [Convex.isConvexBody_iff]
  refine ⟨convex_symmCube n, isCompact_symmCube n, ⟨0, ?_⟩⟩
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  refine ⟨1 / 2, by norm_num, fun y hy ↦ ?_⟩
  rw [mem_symmCube_iff]
  intro i
  have hcoord : |y i| < 1 / 2 := by
    calc |y i| = ‖y i‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖y‖ := PiLp.norm_apply_le y i
      _ = dist y 0 := (dist_zero_right y).symm
      _ < 1 / 2 := Metric.mem_ball.mp hy
  rw [abs_lt] at hcoord
  constructor <;> linarith

/-- Convex hull of the vertices of $Q_n$ equals $Q_n$. -/
theorem convexHull_unitCubeVertices (n : ℕ) :
    convexHull ℝ (unitCubeVertices n : Set (EuclideanSpace ℝ (Fin n))) = unitCube n := by
  apply Set.Subset.antisymm
  · exact convexHull_min (unitCubeVertices_subset_unitCube n) (convex_unitCube n)
  · intro x hx
    rw [mem_unitCube_iff] at hx
    let w : (Fin n → Bool) → ℝ :=
      fun b ↦ ∏ i : Fin n, if b i then x i else 1 - x i
    let v : (Fin n → Bool) → EuclideanSpace ℝ (Fin n) :=
      fun b ↦ WithLp.toLp 2 (fun i : Fin n ↦ if b i then (1 : ℝ) else 0)
    have hw_nonneg : ∀ b ∈ (Finset.univ : Finset (Fin n → Bool)), 0 ≤ w b := by
      intro b _
      refine Finset.prod_nonneg fun i _ ↦ ?_
      cases hb : b i <;> simp [(hx i).1, sub_nonneg.mpr (hx i).2]
    have hw_sum : ∑ b : Fin n → Bool, w b = 1 := by
      have h := (Fintype.prod_sum fun i (c : Bool) ↦ if c then x i else 1 - x i).symm
      simpa [w, Fintype.sum_bool] using h
    have hx_eq : ∑ b : Fin n → Bool, w b • v b = x := by
      ext i
      rw [WithLp.ofLp_sum, Finset.sum_apply]
      have hterm : ∀ b : Fin n → Bool,
          (w b • v b).ofLp i =
            ∏ j : Fin n, if b j then x j else if j = i then 0 else 1 - x j := by
        intro b
        change w b * (if b i then (1 : ℝ) else 0) = _
        dsimp only [w]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
        have hrest : ∏ j ∈ Finset.univ.erase i, (if b j then x j else 1 - x j) =
            ∏ j ∈ Finset.univ.erase i, (if b j then x j else if j = i then 0 else 1 - x j) := by
          refine Finset.prod_congr rfl fun j hj ↦ ?_
          have hji : j ≠ i := Finset.ne_of_mem_erase hj
          simp [hji]
        rw [hrest]
        cases hb : b i <;> simp
      simp_rw [hterm]
      rw [← Fintype.prod_sum (fun j (c : Bool) ↦
          if c then x j else if j = i then (0 : ℝ) else 1 - x j),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      have hi : ∑ c : Bool, (if c then x i else if i = i then (0 : ℝ) else 1 - x i) = x i := by
        simp
      have hother : ∏ j ∈ Finset.univ.erase i,
          ∑ c : Bool, (if c then x j else if j = i then (0 : ℝ) else 1 - x j) = 1 := by
        refine Finset.prod_eq_one fun j hj ↦ ?_
        have hji : j ≠ i := Finset.ne_of_mem_erase hj
        simp [hji]
      rw [hi, hother, mul_one]
    have hcm : Finset.univ.centerMass w v = x := by
      rw [Finset.centerMass_eq_of_sum_1 _ v hw_sum]
      exact hx_eq
    rw [← hcm]
    refine Finset.centerMass_mem_convexHull _ hw_nonneg (by linarith) fun b _ ↦ ?_
    rw [Finset.mem_coe, mem_unitCubeVertices_iff]
    intro i
    cases hb : b i <;> simp [v]

/-- Convex hull of the vertices of $Q_n'$ equals $Q_n'$. -/
theorem convexHull_symmCubeVertices (n : ℕ) :
    convexHull ℝ (symmCubeVertices n : Set (EuclideanSpace ℝ (Fin n))) = symmCube n := by
  rw [← unitToSymmCubeEquiv_image_vertices]
  change convexHull ℝ ((unitToSymmCubeEquiv n).toAffineMap '' (unitCubeVertices n : Set _)) = _
  rw [← AffineMap.image_convexHull, convexHull_unitCubeVertices]
  exact unitToSymmCubeEquiv_image_unitCube n

/-! ### Augmented Vectors, Vertex Matrix, and Basic Lagrange Polynomials -/

/-- Augment $x \in \mathbb{R}^n$ with a trailing coordinate $1$: $(x_1, \dots, x_n, 1)$. -/
def augVec {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : Fin (n + 1) → ℝ :=
  Fin.lastCases (1 : ℝ) (fun i : Fin n ↦ x i)

theorem augVec_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    augVec x = Fin.lastCases (1 : ℝ) (fun i : Fin n ↦ x i) := by
  rfl

@[simp]
theorem augVec_castSucc {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    augVec x i.castSucc = x i := by
  simp [augVec]

@[simp]
theorem augVec_last {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    augVec x (Fin.last n) = 1 := by
  simp [augVec]

/-- The vertex matrix $\mathbf{S}$ of an $n$-simplex $S$ in $\mathbb{R}^n$:
row $j$ is $(x^{(j)}_1, \dots, x^{(j)}_n, 1)$. -/
def vertexMatrix {n : ℕ} (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun j c ↦ augVec (s.points j) c

theorem vertexMatrix_def {n : ℕ} (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n) :
    vertexMatrix s = Matrix.of (fun j c ↦ augVec (s.points j) c) := by
  rfl

@[simp]
theorem vertexMatrix_apply {n : ℕ} (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
    (j c : Fin (n + 1)) :
    vertexMatrix s j c = augVec (s.points j) c := by
  rfl

/-- The determinant $\Delta_j(x)$ obtained from $\det(\mathbf{S})$ by replacing row $j$
with $(x_1, \dots, x_n, 1)$. -/
def detReplaceRow {n : ℕ} (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
    (j : Fin (n + 1)) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ((vertexMatrix s).updateRow j (augVec x)).det

theorem detReplaceRow_def {n : ℕ} (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
    (j : Fin (n + 1)) (x : EuclideanSpace ℝ (Fin n)) :
    detReplaceRow s j x = ((vertexMatrix s).updateRow j (augVec x)).det := by
  rfl

/-- The vertex matrix of a nondegenerate $n$-simplex has nonzero determinant. -/
theorem vertexMatrix_det_ne_zero {n : ℕ} (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n) :
    (vertexMatrix s).det ≠ 0 := by
  intro hdet
  have hex : ∃ w : Fin (n + 1) → ℝ, w ≠ 0 ∧ w ᵥ* vertexMatrix s = 0 := by
    have hdet' : (vertexMatrix s)ᵀ.det = 0 := by rwa [Matrix.det_transpose]
    rcases Matrix.exists_mulVec_eq_zero_iff.mpr hdet' with ⟨w, hw0, hw⟩
    refine ⟨w, hw0, ?_⟩
    ext c
    have hc := congr_fun hw c
    simpa [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm] using hc
  rcases hex with ⟨w, hw0, hw⟩
  have hsum_zero : ∑ j : Fin (n + 1), w j = 0 := by
    have hc := congr_fun hw (Fin.last n)
    simpa [Matrix.vecMul, dotProduct] using hc
  have hcomb : Finset.univ.weightedVSub s.points w = 0 := by
    rw [Finset.univ.weightedVSub_eq_linear_combination hsum_zero]
    ext i
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    have hc := congr_fun hw i.castSucc
    simpa [Matrix.vecMul, dotProduct] using hc
  have hall : ∀ j : Fin (n + 1), w j = 0 :=
    (affineIndependent_iff_of_fintype (k := ℝ) (p := s.points)).mp s.independent w hsum_zero hcomb
  exact hw0 (funext hall)

theorem vertexMatrix_mul_inv {n : ℕ} (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n) :
    vertexMatrix s * (vertexMatrix s)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (vertexMatrix_det_ne_zero s))

theorem vertexMatrix_inv_mul {n : ℕ} (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n) :
    (vertexMatrix s)⁻¹ * vertexMatrix s = 1 :=
  Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (vertexMatrix_det_ne_zero s))

/-- The $j$-th basic Lagrange polynomial $\lambda_j \in \Pi_1(\mathbb{R}^n)$ corresponding
to simplex $S$: $\lambda_j(x) = \sum_{i=1}^n l_{ij} x_i + l_{n+1, j}$ where
$\mathbf{S}^{-1} = (l_{ij})$. -/
noncomputable def lagrangePoly {n : ℕ} (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
    (j : Fin (n + 1)) : EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] ℝ where
  toFun x := (∑ i : Fin n, (vertexMatrix s)⁻¹ i.castSucc j * x i) +
    (vertexMatrix s)⁻¹ (Fin.last n) j
  linear :=
    { toFun := fun v ↦ ∑ i : Fin n, (vertexMatrix s)⁻¹ i.castSucc j * v i
      map_add' := fun u v ↦ by
        simp only [PiLp.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun r v ↦ by
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring }
  map_vadd' p v := by
    simp only [vadd_eq_add, PiLp.add_apply, mul_add, Finset.sum_add_distrib, LinearMap.coe_mk,
      AddHom.coe_mk]
    ring

theorem lagrangePoly_apply {n : ℕ} (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
    (j : Fin (n + 1)) (x : EuclideanSpace ℝ (Fin n)) :
    lagrangePoly s j x =
      (∑ i : Fin n, (vertexMatrix s)⁻¹ i.castSucc j * x i) +
        (vertexMatrix s)⁻¹ (Fin.last n) j := by
  rfl

theorem lagrangePoly_eq_vecMul {n : ℕ} (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
    (j : Fin (n + 1)) (x : EuclideanSpace ℝ (Fin n)) :
    lagrangePoly s j x = (augVec x ᵥ* (vertexMatrix s)⁻¹) j := by
  rw [lagrangePoly_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_castSucc]
  simp only [augVec_castSucc, augVec_last, one_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Kronecker delta property $\lambda_j(x^{(k)}) = \delta_j^k$. -/
@[simp]
theorem lagrangePoly_vertex {n : ℕ} (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
    (j k : Fin (n + 1)) :
    lagrangePoly s j (s.points k) = if k = j then 1 else 0 := by
  rw [lagrangePoly_eq_vecMul]
  have h := congr_fun (congr_fun (vertexMatrix_mul_inv s) k) j
  simpa [Matrix.mul_apply, Matrix.vecMul, dotProduct, Matrix.one_apply] using h

/-- Partition of unity: $\sum_{j=1}^{n+1} \lambda_j(x) = 1$ for every $x \in \mathbb{R}^n$. -/
theorem sum_lagrangePoly_eq_one {n : ℕ} (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∑ j : Fin (n + 1), lagrangePoly s j x = 1 := by
  have hmul : ∀ c : Fin (n + 1),
      ∑ j : Fin (n + 1), (vertexMatrix s)⁻¹ c j = if c = Fin.last n then 1 else 0 := by
    intro c
    have h := congr_fun (congr_fun (vertexMatrix_inv_mul s) c) (Fin.last n)
    simpa [Matrix.mul_apply, Matrix.one_apply] using h
  simp_rw [lagrangePoly_eq_vecMul, Matrix.vecMul, dotProduct]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, hmul]
  simp

/-- Barycentric reproduction: $x = \sum_{j=1}^{n+1} \lambda_j(x) x^{(j)}$. -/
theorem sum_lagrangePoly_smul_points {n : ℕ} (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∑ j : Fin (n + 1), lagrangePoly s j x • s.points j = x := by
  ext i
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  have hstep : ∀ j : Fin (n + 1),
      (lagrangePoly s j x • s.points j).ofLp i =
        ∑ c : Fin (n + 1), augVec x c * (vertexMatrix s)⁻¹ c j * s.points j i := by
    intro j
    change lagrangePoly s j x * s.points j i = _
    rw [lagrangePoly_eq_vecMul, Matrix.vecMul, dotProduct, Finset.sum_mul]
  simp_rw [hstep]
  rw [Finset.sum_comm]
  have hmul : ∀ c : Fin (n + 1),
      ∑ j : Fin (n + 1), augVec x c * (vertexMatrix s)⁻¹ c j * s.points j i =
        augVec x c * (if c = i.castSucc then 1 else 0) := by
    intro c
    have h := congr_fun (congr_fun (vertexMatrix_inv_mul s) c) i.castSucc
    have h' : ∑ j : Fin (n + 1), (vertexMatrix s)⁻¹ c j * s.points j i =
        if c = i.castSucc then 1 else 0 := by
      simpa [Matrix.mul_apply, Matrix.one_apply] using h
    calc ∑ j : Fin (n + 1), augVec x c * (vertexMatrix s)⁻¹ c j * s.points j i
        = augVec x c * ∑ j : Fin (n + 1), (vertexMatrix s)⁻¹ c j * s.points j i := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = augVec x c * (if c = i.castSucc then 1 else 0) := by rw [h']
  simp_rw [hmul]
  simp

/-- Uniqueness of affine interpolation on the vertices of a nondegenerate simplex:
any affine functional $L \in \Pi_1(\mathbb{R}^n)$ satisfies
$L(x) = \sum_{j=1}^{n+1} L(x^{(j)}) \lambda_j(x)$. -/
theorem affineMap_eq_sum_lagrangePoly {n : ℕ} (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
    (L : EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    L x = ∑ j : Fin (n + 1), L (s.points j) * lagrangePoly s j x := by
  have hsum := sum_lagrangePoly_eq_one s x
  have hcomb : Finset.univ.affineCombination ℝ s.points (fun j ↦ lagrangePoly s j x) = x := by
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hsum]
    exact sum_lagrangePoly_smul_points s x
  conv_lhs => rw [← hcomb]
  rw [Finset.map_affineCombination _ _ _ hsum,
    Finset.affineCombination_eq_linear_combination _ _ _ hsum]
  refine Finset.sum_congr rfl fun j _ ↦ by rw [smul_eq_mul, mul_comm]; rfl

private lemma det_updateRow_finset_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (j : ι) {κ : Type*} (t : Finset κ) (f : κ → ι → ℝ) :
    (A.updateRow j (∑ k ∈ t, f k)).det = ∑ k ∈ t, (A.updateRow j (f k)).det := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    have h0 : A.updateRow j 0 = A.updateRow j ((0 : ℝ) • (0 : ι → ℝ)) := by simp
    rw [h0, Matrix.det_updateRow_smul, zero_mul]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Matrix.det_updateRow_add, ih, Finset.sum_insert ha]

/-- Cramer's rule: $\lambda_j(x) = \Delta_j(x) / \Delta$. -/
theorem lagrangePoly_eq_div_det {n : ℕ} (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
    (j : Fin (n + 1)) (x : EuclideanSpace ℝ (Fin n)) :
    lagrangePoly s j x = detReplaceRow s j x / (vertexMatrix s).det := by
  have hdet : (vertexMatrix s).det ≠ 0 := vertexMatrix_det_ne_zero s
  rw [eq_div_iff hdet]
  have hupd : detReplaceRow s j x =
      ∑ c : Fin (n + 1), augVec x c * (vertexMatrix s).adjugate c j := by
    rw [detReplaceRow_def]
    have hv : augVec x = ∑ c : Fin (n + 1), augVec x c • Pi.single c (1 : ℝ) := by
      ext k
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv]
    rw [det_updateRow_finset_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Matrix.det_updateRow_smul]
    congr 1
    have hcr : ((vertexMatrix s)ᵀ.updateCol j (Pi.single c (1 : ℝ))).det =
        (vertexMatrix s).adjugate c j := by
      have h1 := congr_fun (Matrix.cramer_eq_adjugate_mulVec (vertexMatrix s)ᵀ
        (Pi.single c (1 : ℝ))) j
      have htr : (vertexMatrix s)ᵀ.adjugate = (vertexMatrix s).adjugateᵀ :=
        (Matrix.adjugate_transpose (vertexMatrix s)).symm
      rw [Matrix.cramer_apply, htr] at h1
      simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using h1
    rw [← hcr, ← Matrix.det_transpose ((vertexMatrix s).updateRow j (Pi.single c (1 : ℝ)))]
    congr 1
    ext r k
    by_cases hk : k = j
    · subst hk; simp [Matrix.transpose_apply, Matrix.updateRow_apply]
    · simp [Matrix.transpose_apply, Matrix.updateRow_apply, hk]
  have hinv_adj : (vertexMatrix s)⁻¹ = (vertexMatrix s).det⁻¹ • (vertexMatrix s).adjugate := by
    calc (vertexMatrix s)⁻¹
        = (vertexMatrix s)⁻¹ *
            (vertexMatrix s * ((vertexMatrix s).det⁻¹ • (vertexMatrix s).adjugate)) := by
            rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ hdet,
              one_smul, mul_one]
      _ = (vertexMatrix s).det⁻¹ • (vertexMatrix s).adjugate := by
            rw [← Matrix.mul_assoc, vertexMatrix_inv_mul, one_mul]
  rw [hupd, lagrangePoly_eq_vecMul, hinv_adj, Matrix.vecMul, dotProduct]
  simp only [Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hinv : (vertexMatrix s).det⁻¹ * (vertexMatrix s).det = 1 := inv_mul_cancel₀ hdet
  calc augVec x c * ((vertexMatrix s).det⁻¹ * (vertexMatrix s).adjugate c j) *
          (vertexMatrix s).det
      = augVec x c * (vertexMatrix s).adjugate c j *
          ((vertexMatrix s).det⁻¹ * (vertexMatrix s).det) := by ring
    _ = augVec x c * (vertexMatrix s).adjugate c j := by rw [hinv, mul_one]

/-! ### Hadamard Numbers, Regular Simplices, $h_n$, $\nu_n$, $\xi$, and $\psi$ -/

/-- An integer $m$ is an *Hadamard number* if there exists a real Hadamard matrix of order $m$. -/
def IsHadamardNumber (m : ℕ) : Prop :=
  ∃ H : Matrix (Fin m) (Fin m) ℝ, H.IsHadamard

theorem isHadamardNumber_def (m : ℕ) :
    IsHadamardNumber m = ∃ H : Matrix (Fin m) (Fin m) ℝ, H.IsHadamard := by
  rfl

/-- An $n$-simplex $S$ in $\mathbb{R}^n$ is *regular* if all pairs of distinct vertices lie at
the same positive Euclidean distance. -/
def IsRegularSimplex {n : ℕ} (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n) : Prop :=
  ∃ d : ℝ, 0 < d ∧ ∀ j k : Fin (n + 1), j ≠ k → dist (s.points j) (s.points k) = d

theorem isRegularSimplex_def {n : ℕ} (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n) :
    IsRegularSimplex s =
      ∃ d : ℝ, 0 < d ∧ ∀ j k : Fin (n + 1), j ≠ k → dist (s.points j) (s.points k) = d := by
  rfl

/-- Convert a Boolean matrix to a $\{0, 1\}$-valued real matrix. -/
def zeroOneMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) Bool) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if A i j then (1 : ℝ) else 0

@[simp]
theorem zeroOneMatrix_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) Bool) (i j : Fin n) :
    zeroOneMatrix A i j = if A i j then (1 : ℝ) else 0 := by
  rfl

/-- The Hadamard $0/1$ maximum determinant $h_n$: the maximum absolute value of the determinant
of an $n \times n$ matrix with entries in $\{0, 1\}$. -/
noncomputable def maxZeroOneDet (n : ℕ) : ℝ :=
  (Finset.univ : Finset (Matrix (Fin n) (Fin n) Bool)).sup' Finset.univ_nonempty
    (fun A ↦ |(zeroOneMatrix A).det|)

theorem maxZeroOneDet_def (n : ℕ) :
    maxZeroOneDet n =
      (Finset.univ : Finset (Matrix (Fin n) (Fin n) Bool)).sup' Finset.univ_nonempty
        (fun A ↦ |(zeroOneMatrix A).det|) := by
  rfl

theorem abs_det_zeroOneMatrix_le (n : ℕ) (A : Matrix (Fin n) (Fin n) Bool) :
    |(zeroOneMatrix A).det| ≤ maxZeroOneDet n :=
  Finset.le_sup' (f := fun B : Matrix (Fin n) (Fin n) Bool ↦ |(zeroOneMatrix B).det|)
    (Finset.mem_univ A)

theorem exists_zeroOneMatrix_abs_det_eq (n : ℕ) :
    ∃ A : Matrix (Fin n) (Fin n) Bool, |(zeroOneMatrix A).det| = maxZeroOneDet n := by
  rcases Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun B : Matrix (Fin n) (Fin n) Bool ↦ |(zeroOneMatrix B).det|) with ⟨A, _, hA⟩
  exact ⟨A, hA.symm⟩

theorem one_le_maxZeroOneDet (n : ℕ) : 1 ≤ maxZeroOneDet n := by
  let I : Matrix (Fin n) (Fin n) Bool := Matrix.of fun i j ↦ decide (i = j)
  have hI : zeroOneMatrix I = (1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext i j
    by_cases h : i = j <;> simp [I, h, Matrix.one_apply]
  have hle := abs_det_zeroOneMatrix_le n I
  simpa [hI] using hle

theorem maxZeroOneDet_pos (n : ℕ) : 0 < maxZeroOneDet n :=
  lt_of_lt_of_le zero_lt_one (one_le_maxZeroOneDet n)

/-- The standard corner simplex in $Q_n$: vertices $e_1, \dots, e_n, 0$. -/
noncomputable def stdCornerSimplex (n : ℕ) : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n where
  points := Fin.lastCases (0 : EuclideanSpace ℝ (Fin n))
    (fun i : Fin n ↦ EuclideanSpace.single i (1 : ℝ))
  independent := by
    rw [affineIndependent_iff_of_fintype]
    intro w hw hcomb i
    have hcomb_eq : ∑ j : Fin (n + 1), w j •
        (Fin.lastCases (motive := fun _ ↦ EuclideanSpace ℝ (Fin n)) 0
          (fun k : Fin n ↦ EuclideanSpace.single k (1 : ℝ)) j) = 0 := by
      simpa [Finset.univ.weightedVSub_eq_linear_combination hw] using hcomb
    have hcast : ∀ k : Fin n, w k.castSucc = 0 := by
      intro k
      have hcoord := congr_arg (fun v : EuclideanSpace ℝ (Fin n) ↦ v k) hcomb_eq
      rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single k.castSucc] at hcoord
      · simpa [EuclideanSpace.single] using hcoord
      · intro j _ hjk
        revert hjk
        refine Fin.lastCases ?_ ?_ j
        · intro _; simp
        · intro m hjk
          have hmk : m ≠ k := fun hc ↦ hjk (congrArg Fin.castSucc hc)
          simp [EuclideanSpace.single, hmk.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    refine Fin.lastCases ?_ hcast i
    have hsum : w (Fin.last n) = ∑ j : Fin (n + 1), w j := by
      rw [Finset.sum_eq_single (Fin.last n)]
      · intro j _ hne
        revert hne
        refine Fin.lastCases ?_ (fun k _ ↦ hcast k) j
        intro hne
        exact absurd rfl hne
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum, hw]

theorem stdCornerSimplex_points_castSucc {n : ℕ} (i : Fin n) :
    (stdCornerSimplex n).points i.castSucc = EuclideanSpace.single i (1 : ℝ) := by
  change Fin.lastCases (motive := fun _ ↦ EuclideanSpace ℝ (Fin n)) 0
    (fun k : Fin n ↦ EuclideanSpace.single k (1 : ℝ)) i.castSucc = _
  simp

theorem stdCornerSimplex_points_last (n : ℕ) :
    (stdCornerSimplex n).points (Fin.last n) = 0 := by
  change Fin.lastCases (motive := fun _ ↦ EuclideanSpace ℝ (Fin n)) 0
    (fun k : Fin n ↦ EuclideanSpace.single k (1 : ℝ)) (Fin.last n) = 0
  simp

theorem stdCornerSimplex_mem_unitCube (n : ℕ) (j : Fin (n + 1)) :
    (stdCornerSimplex n).points j ∈ unitCube n := by
  rw [mem_unitCube_iff]
  intro i
  cases j using Fin.lastCases with
  | last => simp [stdCornerSimplex_points_last]
  | cast k =>
    rw [stdCornerSimplex_points_castSucc]
    by_cases h : i = k
    · subst h; simp [EuclideanSpace.single]
    · simp [EuclideanSpace.single, h]

/-- The maximum volume $\nu_n$ of an $n$-dimensional simplex contained in $Q_n$. -/
noncomputable def maxSimplexVol (n : ℕ) : ℝ :=
  sSup {v : ℝ | ∃ s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n,
    (∀ j, s.points j ∈ unitCube n) ∧ s.volume = v}

theorem maxSimplexVol_def (n : ℕ) :
    maxSimplexVol n =
      sSup {v : ℝ | ∃ s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n,
        (∀ j, s.points j ∈ unitCube n) ∧ s.volume = v} := by
  rfl

/-- The homothetic copy $\sigma S$ of simplex $S$ centered at its centroid with ratio $\sigma$. -/
noncomputable def homotheticSimplex {n : ℕ}
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n) (σ : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  let c := Finset.univ.centroid ℝ s.points
  {y | ∃ z ∈ s.closedInterior, y = c + σ • (z - c)}

theorem homotheticSimplex_def {n : ℕ}
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n) (σ : ℝ) :
    homotheticSimplex s σ =
      {y | ∃ z ∈ s.closedInterior,
        y = Finset.univ.centroid ℝ s.points + σ • (z - Finset.univ.centroid ℝ s.points)} := by
  rfl

/-- Characterization of $s.\mathrm{closedInterior}$ in terms of basic Lagrange polynomials:
$x \in \mathrm{conv}(S) \iff \forall j,\, 0 \le \lambda_j(x)$. -/
theorem mem_closedInterior_iff_lagrangePoly_nonneg {n : ℕ}
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n) (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ s.closedInterior ↔ ∀ j : Fin (n + 1), 0 ≤ lagrangePoly s j x := by
  have hsum := sum_lagrangePoly_eq_one s x
  have hcomb : Finset.univ.affineCombination ℝ s.points (fun j ↦ lagrangePoly s j x) = x := by
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hsum]
    exact sum_lagrangePoly_smul_points s x
  conv_lhs => rw [← hcomb]
  rw [Affine.Simplex.affineCombination_mem_closedInterior_iff hsum]
  constructor
  · intro h j; exact (h j).1
  · intro h j
    refine ⟨h j, ?_⟩
    have hle : lagrangePoly s j x ≤ ∑ k : Fin (n + 1), lagrangePoly s k x :=
      Finset.single_le_sum (fun k _ ↦ h k) (Finset.mem_univ j)
    linarith

/-- Barycentric characterization of $\sigma S$ for $\sigma > 0$:
$y \in \sigma S \iff \forall j,\, \frac{1 - \sigma}{n + 1} \le \lambda_j(y)$. -/
theorem mem_homotheticSimplex_iff {n : ℕ}
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n) {σ : ℝ} (hσ : 0 < σ)
    (y : EuclideanSpace ℝ (Fin n)) :
    y ∈ homotheticSimplex s σ ↔
      ∀ j : Fin (n + 1), (1 - σ) / (n + 1 : ℝ) ≤ lagrangePoly s j y := by
  have hcent : ∀ j : Fin (n + 1),
      lagrangePoly s j (Finset.univ.centroid ℝ s.points) = 1 / (n + 1 : ℝ) := by
    intro j
    rw [Finset.centroid_def,
      Finset.map_affineCombination Finset.univ s.points _
        (Finset.sum_centroidWeights_eq_one_of_nonempty ℝ _ Finset.univ_nonempty) (lagrangePoly s j),
      Finset.affineCombination_eq_linear_combination _ _ _
        (Finset.sum_centroidWeights_eq_one_of_nonempty ℝ _ Finset.univ_nonempty)]
    simp [Finset.centroidWeights_apply]
  have hn1 : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have haff_formula : ∀ (t : ℝ) (u : EuclideanSpace ℝ (Fin n)) (j : Fin (n + 1)),
      lagrangePoly s j (Finset.univ.centroid ℝ s.points +
          t • (u - Finset.univ.centroid ℝ s.points)) =
        (1 - t) / (n + 1 : ℝ) + t * lagrangePoly s j u := by
    intro t u j
    let c := Finset.univ.centroid ℝ s.points
    have hmap : lagrangePoly s j (t • (u - c) + c) =
        (lagrangePoly s j).linear (t • (u - c)) + lagrangePoly s j c := by
      simpa [vadd_eq_add] using (lagrangePoly s j).map_vadd c (t • (u - c))
    have hlin : (lagrangePoly s j).linear (u - c) = lagrangePoly s j u - lagrangePoly s j c := by
      have h := (lagrangePoly s j).map_vadd c (u - c)
      simp only [vadd_eq_add, sub_add_cancel] at h
      linarith
    rw [add_comm c, hmap, map_smul, smul_eq_mul, hlin, hcent]
    ring
  constructor
  · rintro ⟨z, hz, rfl⟩ j
    have hzj : 0 ≤ lagrangePoly s j z :=
      (mem_closedInterior_iff_lagrangePoly_nonneg s z).mp hz j
    rw [haff_formula σ z j]
    nlinarith
  · intro hy
    let c := Finset.univ.centroid ℝ s.points
    let z := c + σ⁻¹ • (y - c)
    refine ⟨z, ?_, ?_⟩
    · rw [mem_closedInterior_iff_lagrangePoly_nonneg]
      intro j
      rw [haff_formula σ⁻¹ y j]
      have h1 : (1 - σ) / (n + 1 : ℝ) ≤ lagrangePoly s j y := hy j
      have hmul : σ⁻¹ * ((1 - σ) / (n + 1 : ℝ)) ≤ σ⁻¹ * lagrangePoly s j y :=
        mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hσ.le)
      have hcalc : (1 - σ⁻¹) / (n + 1 : ℝ) + σ⁻¹ * ((1 - σ) / (n + 1 : ℝ)) = 0 := by
        field_simp [hσ.ne', hn1.ne']
        ring
      linarith
    · change y = c + σ • (c + σ⁻¹ • (y - c) - c)
      rw [add_sub_cancel_left, smul_smul, mul_inv_cancel₀ hσ.ne', one_smul, add_sub_cancel]

/-- The absorption index $\xi(K; S) = \inf \{\sigma \ge 1 : K \subseteq \sigma S\}$. -/
noncomputable def absorptionIndex {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n)))
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n) : ℝ :=
  sInf {σ : ℝ | 1 ≤ σ ∧ K ⊆ homotheticSimplex s σ}

theorem absorptionIndex_def {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n)))
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n) :
    absorptionIndex K s = sInf {σ : ℝ | 1 ≤ σ ∧ K ⊆ homotheticSimplex s σ} := by
  rfl

/-- The function $\psi(t)$ governing the interpolation projector norm on a Euclidean ball
(Section 4, Equation 13):
$\psi(t) = \frac{2\sqrt{n}}{n+1}\sqrt{t(n+1-t)} + \left|1 - \frac{2t}{n+1}\right|$. -/
noncomputable def ballPsi (n : ℕ) (t : ℝ) : ℝ :=
  (2 * Real.sqrt n / (n + 1 : ℝ)) * Real.sqrt (t * ((n + 1 : ℝ) - t)) +
    |1 - 2 * t / (n + 1 : ℝ)|

theorem ballPsi_def (n : ℕ) (t : ℝ) :
    ballPsi n t =
      (2 * Real.sqrt n / (n + 1 : ℝ)) * Real.sqrt (t * ((n + 1 : ℝ) - t)) +
        |1 - 2 * t / (n + 1 : ℝ)| := by
  rfl

/-- The integer index $a = \left\lfloor \frac{n+1}{2} - \frac{\sqrt{n+1}}{2} \right\rfloor$
from Section 4 (line 655). -/
noncomputable def ballOptimalIndex (n : ℕ) : ℕ :=
  Nat.floor (((n + 1 : ℝ) / 2) - Real.sqrt (n + 1 : ℝ) / 2)

theorem ballOptimalIndex_def (n : ℕ) :
    ballOptimalIndex n = Nat.floor (((n + 1 : ℝ) / 2) - Real.sqrt (n + 1 : ℝ) / 2) := by
  rfl

end

end Papers.arxiv_2205_03658
