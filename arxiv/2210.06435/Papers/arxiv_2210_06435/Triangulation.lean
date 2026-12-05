module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aparna M P, P Paramanathan, "Bivariate
   fractal interpolation functions on triangular domain for numerical integration and
   approximation", arXiv:2210.06435 (v1), https://arxiv.org/abs/2210.06435. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Triangular Domain Partition and Chromatic Number

This module formalizes Section 2.1 (and Figure 1) of Aparna M P and P Paramanathan,
`arXiv:2210.06435v1`:
- Planar non-degenerate triangles $D = \mathrm{convexHull}\ \mathbb{R}\ \{A, B, C\}$ in
  $\mathbb{R}^2$ (`EuclideanSpace ℝ (Fin 2)`).
- The $d$-level horizontal-strip subdivision of $D$ into $d^2 + d + 1$ vertices and
  $2d^2 - 2d + 3$ subtriangles.
- The induced partition graph and proof that when $d = 3n + 1$, the partition graph has
  chromatic number equal to $3$.

## Main declarations

- `Papers.arxiv_2210_06435.Point2`: Canonical planar point carrier `EuclideanSpace ℝ (Fin 2)`.
- `Papers.arxiv_2210_06435.Triangle2.centroid`: Centroid of a non-degenerate triangle.
- `Papers.arxiv_2210_06435.PartitionVertex`: Vertices of the $d$-level partition of $D$.
- `Papers.arxiv_2210_06435.PartitionSubtriangle`: The $2d^2 - 2d + 3$ subtriangles of $D$.
- `Papers.arxiv_2210_06435.PartitionSubtriangle.twiceSignedArea_ne_zero`: Non-degeneracy of all
  subtriangles for $d \ge 3$.
- `Papers.arxiv_2210_06435.PartitionSubtriangle.cover_domain`: The $2d^2 - 2d + 3$ subtriangles
  cover $D$ for $d \ge 2$.
- `Papers.arxiv_2210_06435.partitionGraph`: Simple graph formed by the partition edges.
- `Papers.arxiv_2210_06435.card_partitionVertex`: Vertex count $d^2 + d + 1$.
- `Papers.arxiv_2210_06435.card_partitionSubtriangle`: Subtriangle count $2d^2 - 2d + 3$.
- `Papers.arxiv_2210_06435.partitionColoring_outer_vertices`: Outer vertices $A, B, C$ receive
  colors $0, 1, 2$.
- `Papers.arxiv_2210_06435.partitionGraph_chromaticNumber`: Chromatic number $3$ for $d = 3n + 1$.

## Source correspondence

- `main.tex`, Section 2.1, Figure 1 (`Partition.png`), Lemma 2.1
  (`enumlemma`), and Lemma 2.2.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2210_06435

public section

/-- Canonical planar Euclidean carrier $\mathbb{R}^2$. -/
abbrev Point2 := EuclideanSpace ℝ (Fin 2)

/-- First ($x$) coordinate of a planar point. -/
@[expose] def xCoord (p : Point2) : ℝ := p 0

theorem xCoord_def (p : Point2) : xCoord p = p 0 := rfl

/-- Second ($y$) coordinate of a planar point. -/
@[expose] def yCoord (p : Point2) : ℝ := p 1

theorem yCoord_def (p : Point2) : yCoord p = p 1 := rfl

/-- Construct a planar point from $(x, y)$ coordinates. -/
@[expose] noncomputable def mkPoint2 (x y : ℝ) : Point2 := !₂[x, y]

theorem mkPoint2_def (x y : ℝ) : mkPoint2 x y = !₂[x, y] := rfl

@[simp]
theorem xCoord_mkPoint2 (x y : ℝ) : xCoord (mkPoint2 x y) = x := by
  simp [xCoord, mkPoint2]

@[simp]
theorem yCoord_mkPoint2 (x y : ℝ) : yCoord (mkPoint2 x y) = y := by
  simp [yCoord, mkPoint2]

theorem point2_ext {p q : Point2} (hx : xCoord p = xCoord q) (hy : yCoord p = yCoord q) :
    p = q := by
  ext i
  fin_cases i
  · exact hx
  · exact hy

/-- Twice the signed area of the ordered triple $(p_1, p_2, p_3)$ in $\mathbb{R}^2$. -/
@[expose] def twiceSignedArea (p₁ p₂ p₃ : Point2) : ℝ :=
  (xCoord p₁ - xCoord p₂) * (yCoord p₁ - yCoord p₃) -
    (xCoord p₁ - xCoord p₃) * (yCoord p₁ - yCoord p₂)

theorem twiceSignedArea_def (p₁ p₂ p₃ : Point2) :
    twiceSignedArea p₁ p₂ p₃ =
      (xCoord p₁ - xCoord p₂) * (yCoord p₁ - yCoord p₃) -
        (xCoord p₁ - xCoord p₃) * (yCoord p₁ - yCoord p₂) := rfl

/-- A non-degenerate triangle in $\mathbb{R}^2$ specified by three non-collinear vertices. -/
@[ext]
structure Triangle2 where
  /-- First vertex $A(x_1, y_1)$ (assigned color 1). -/
  v₁ : Point2
  /-- Second vertex $B(x_2, y_2)$ (assigned color 2). -/
  v₂ : Point2
  /-- Third vertex $C(x_3, y_3)$ (assigned color 3). -/
  v₃ : Point2
  /-- Non-degeneracy: the three vertices are not collinear. -/
  area_ne_zero : twiceSignedArea v₁ v₂ v₃ ≠ 0

/-- Access the $j$-th vertex ($j \in \{0, 1, 2\}$ corresponding to colors $1, 2, 3$) of a
non-degenerate triangle. -/
@[expose] def Triangle2.vertex (T : Triangle2) : Fin 3 → Point2
  | 0 => T.v₁
  | 1 => T.v₂
  | 2 => T.v₃

theorem Triangle2.vertex_def (T : Triangle2) (j : Fin 3) :
    T.vertex j = match j with
      | 0 => T.v₁
      | 1 => T.v₂
      | 2 => T.v₃ := rfl

@[simp]
theorem Triangle2.vertex_zero (T : Triangle2) : T.vertex 0 = T.v₁ := rfl

@[simp]
theorem Triangle2.vertex_one (T : Triangle2) : T.vertex 1 = T.v₂ := rfl

@[simp]
theorem Triangle2.vertex_two (T : Triangle2) : T.vertex 2 = T.v₃ := rfl

/-- The closed triangular region $D = \mathrm{convexHull}\ \mathbb{R}\ \{v_1, v_2, v_3\}$. -/
@[expose] def Triangle2.domain (T : Triangle2) : Set Point2 :=
  convexHull ℝ ({T.v₁, T.v₂, T.v₃} : Set Point2)

theorem Triangle2.domain_def (T : Triangle2) :
    T.domain = convexHull ℝ ({T.v₁, T.v₂, T.v₃} : Set Point2) := rfl

/-- Membership of the three vertices of `T` in `T.domain`. -/
theorem Triangle2.vertex_mem_domain (T : Triangle2) (j : Fin 3) : T.vertex j ∈ T.domain := by
  fin_cases j
  · exact subset_convexHull ℝ _ (by simp [Triangle2.vertex_def])
  · exact subset_convexHull ℝ _ (by simp [Triangle2.vertex_def])
  · exact subset_convexHull ℝ _ (by simp [Triangle2.vertex_def])

/-- Compactness of the closed triangular domain
$D = \mathrm{convexHull}\ \mathbb{R}\ \{v_1, v_2, v_3\}$. -/
theorem Triangle2.isCompact_domain (T : Triangle2) : IsCompact T.domain := by
  have hfin : ({T.v₁, T.v₂, T.v₃} : Set Point2).Finite := by simp
  exact Set.Finite.isCompact_convexHull (𝕜 := ℝ) hfin

instance Triangle2.instCompactSpaceDomain (T : Triangle2) : CompactSpace T.domain :=
  isCompact_iff_compactSpace.mp T.isCompact_domain

/-- Centroid $\frac{1}{3}(v_1 + v_2 + v_3)$ of a non-degenerate triangle $T$. -/
@[expose] noncomputable def Triangle2.centroid (T : Triangle2) : Point2 :=
  ((1 : ℝ) / 3) • (T.v₁ + T.v₂ + T.v₃)

theorem Triangle2.centroid_def (T : Triangle2) :
    T.centroid = ((1 : ℝ) / 3) • (T.v₁ + T.v₂ + T.v₃) := rfl

/-- The centroid of a non-degenerate triangle belongs to its closed triangular domain. -/
theorem Triangle2.centroid_mem_domain (T : Triangle2) : T.centroid ∈ T.domain := by
  have h1 : T.v₁ ∈ T.domain := T.vertex_mem_domain 0
  have h2 : T.v₂ ∈ T.domain := T.vertex_mem_domain 1
  have h3 : T.v₃ ∈ T.domain := T.vertex_mem_domain 2
  have h12 : ((1 : ℝ) / 2) • T.v₁ + ((1 : ℝ) / 2) • T.v₂ ∈ T.domain :=
    convex_convexHull ℝ _ h1 h2 (by norm_num) (by norm_num) (by norm_num)
  have h123 : ((2 : ℝ) / 3) • (((1 : ℝ) / 2) • T.v₁ + ((1 : ℝ) / 2) • T.v₂) +
      ((1 : ℝ) / 3) • T.v₃ ∈ T.domain :=
    convex_convexHull ℝ _ h12 h3 (by norm_num) (by norm_num) (by norm_num)
  convert h123 using 1
  apply point2_ext <;>
    simp [Triangle2.centroid, xCoord_def, yCoord_def, PiLp.add_apply, PiLp.smul_apply] <;>
    ring

/-- Vertices of the $d$-level horizontal-strip partition of a triangle ($d \ge 1$):
$d$ horizontal levels $j \in \{0, \dots, d-1\}$ each carrying $d + 1$ points
$i \in \{0, \dots, d\}$, together with the top apex $C$. -/
inductive PartitionVertex (d : ℕ) : Type
  | grid (j : Fin d) (i : Fin (d + 1)) : PartitionVertex d
  | apex : PartitionVertex d
  deriving DecidableEq

/-- Explicit equivalence between `PartitionVertex d` and `(Fin d × Fin (d + 1)) ⊕ Unit`. -/
def partitionVertexEquiv (d : ℕ) : PartitionVertex d ≃ (Fin d × Fin (d + 1)) ⊕ Unit where
  toFun
    | .grid j i => Sum.inl (j, i)
    | .apex => Sum.inr ()
  invFun
    | Sum.inl (j, i) => .grid j i
    | Sum.inr () => .apex
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨j, i⟩ | ⟨⟩ <;> rfl

instance (d : ℕ) : Fintype (PartitionVertex d) :=
  Fintype.ofEquiv _ (partitionVertexEquiv d).symm

/-- Lemma 2.1(ii): The $d$-level partition has $d^2 + d + 1$ vertices. -/
theorem card_partitionVertex (d : ℕ) :
    Fintype.card (PartitionVertex d) = d ^ 2 + d + 1 := by
  rw [Fintype.card_congr (partitionVertexEquiv d)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  ring

/-- Geometric embedding of `PartitionVertex d` into the triangular domain $D$:
level $j \in \{0, \dots, d-1\}$ sits at height fraction $j/d$ from base $AB$ to apex $C$,
with $i \in \{0, \dots, d\}$ dividing the horizontal slice into $d$ equal parts. -/
noncomputable def PartitionVertex.point (T : Triangle2) (d : ℕ) :
    PartitionVertex d → Point2
  | .grid j i =>
    let s : ℝ := (j : ℝ) / (d : ℝ)
    let t : ℝ := (i : ℝ) / (d : ℝ)
    (1 - s) • ((1 - t) • T.v₁ + t • T.v₂) + s • T.v₃
  | .apex => T.v₃

theorem PartitionVertex.point_grid (T : Triangle2) (d : ℕ) (j : Fin d) (i : Fin (d + 1)) :
    (PartitionVertex.grid j i).point T d =
      (1 - (j : ℝ) / (d : ℝ)) •
        ((1 - (i : ℝ) / (d : ℝ)) • T.v₁ + ((i : ℝ) / (d : ℝ)) • T.v₂) +
        ((j : ℝ) / (d : ℝ)) • T.v₃ := by
  unfold PartitionVertex.point
  rfl

@[simp]
theorem PartitionVertex.point_apex (T : Triangle2) (d : ℕ) :
    (PartitionVertex.apex : PartitionVertex d).point T d = T.v₃ := by
  unfold PartitionVertex.point
  rfl

theorem PartitionVertex.point_mem_domain (T : Triangle2) {d : ℕ} (hd : 1 ≤ d)
    (v : PartitionVertex d) : v.point T d ∈ T.domain := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hd)
  cases v with
  | apex =>
    exact subset_convexHull ℝ _ (by simp [PartitionVertex.point])
  | grid j i =>
    dsimp [PartitionVertex.point, Triangle2.domain]
    have hj_nonneg : (0 : ℝ) ≤ (j : ℝ) / (d : ℝ) := div_nonneg (Nat.cast_nonneg _) hd_pos.le
    have hj_le_one : (j : ℝ) / (d : ℝ) ≤ 1 := by
      rw [div_le_one hd_pos]
      exact Nat.cast_le.mpr (Nat.le_of_lt j.2)
    have hi_nonneg : (0 : ℝ) ≤ (i : ℝ) / (d : ℝ) := div_nonneg (Nat.cast_nonneg _) hd_pos.le
    have hi_le_one : (i : ℝ) / (d : ℝ) ≤ 1 := by
      rw [div_le_one hd_pos]
      exact Nat.cast_le.mpr (Nat.le_of_lt_succ i.2)
    have h1 : T.v₁ ∈ convexHull ℝ ({T.v₁, T.v₂, T.v₃} : Set Point2) :=
      subset_convexHull ℝ _ (by simp)
    have h2 : T.v₂ ∈ convexHull ℝ ({T.v₁, T.v₂, T.v₃} : Set Point2) :=
      subset_convexHull ℝ _ (by simp)
    have h3 : T.v₃ ∈ convexHull ℝ ({T.v₁, T.v₂, T.v₃} : Set Point2) :=
      subset_convexHull ℝ _ (by simp)
    have h12 : (1 - (i : ℝ) / (d : ℝ)) • T.v₁ + ((i : ℝ) / (d : ℝ)) • T.v₂ ∈
        convexHull ℝ ({T.v₁, T.v₂, T.v₃} : Set Point2) :=
      convex_convexHull ℝ _ h1 h2
        (sub_nonneg.mpr hi_le_one) hi_nonneg (sub_add_cancel _ _)
    exact convex_convexHull ℝ _ h12 h3
      (sub_nonneg.mpr hj_le_one) hj_nonneg (sub_add_cancel _ _)

/-- The $2d^2 - 2d + 3$ subtriangles in the $d$-level partition of $D$ (Figure 1):
- `stripUp j k`: normal (upward) subtriangle in strip $j \in \{0, \dots, d-2\}$, column $k$;
- `stripDown j k`: inverted (downward) subtriangle in strip $j \in \{0, \dots, d-2\}$, column $k$;
- `topLeft`, `topMiddle`, `topRight`: the three top subtriangles meeting at `apex`. -/
inductive PartitionSubtriangle (d : ℕ) : Type
  | stripUp (j : Fin (d - 1)) (k : Fin d) : PartitionSubtriangle d
  | stripDown (j : Fin (d - 1)) (k : Fin d) : PartitionSubtriangle d
  | topLeft : PartitionSubtriangle d
  | topMiddle : PartitionSubtriangle d
  | topRight : PartitionSubtriangle d
  deriving DecidableEq

/-- Explicit equivalence counting `PartitionSubtriangle d`. -/
def partitionSubtriangleEquiv (d : ℕ) :
    PartitionSubtriangle d ≃
      ((Fin (d - 1) × Fin d) ⊕ (Fin (d - 1) × Fin d)) ⊕ Fin 3 where
  toFun
    | .stripUp j k => Sum.inl (Sum.inl (j, k))
    | .stripDown j k => Sum.inl (Sum.inr (j, k))
    | .topLeft => Sum.inr 0
    | .topMiddle => Sum.inr 1
    | .topRight => Sum.inr 2
  invFun
    | Sum.inl (Sum.inl (j, k)) => .stripUp j k
    | Sum.inl (Sum.inr (j, k)) => .stripDown j k
    | Sum.inr 0 => .topLeft
    | Sum.inr 1 => .topMiddle
    | Sum.inr 2 => .topRight
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with (⟨j, k⟩ | ⟨j, k⟩) | r
    · rfl
    · rfl
    · fin_cases r <;> rfl

instance (d : ℕ) : Fintype (PartitionSubtriangle d) :=
  Fintype.ofEquiv _ (partitionSubtriangleEquiv d).symm

/-- Lemma 2.1(i): For $d \ge 1$, the partition contains $2d^2 - 2d + 3$ subtriangles. -/
theorem card_partitionSubtriangle {d : ℕ} (hd : 1 ≤ d) :
    Fintype.card (PartitionSubtriangle d) = 2 * d ^ 2 - 2 * d + 3 := by
  rw [Fintype.card_congr (partitionSubtriangleEquiv d)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  cases d with
  | zero => omega
  | succ m =>
    simp only [Nat.add_sub_cancel]
    have hsq : 2 * (m + 1) ^ 2 = 2 * m ^ 2 + 4 * m + 2 := by ring
    have hprod : m * (m + 1) + m * (m + 1) = 2 * m ^ 2 + 2 * m := by ring
    omega

/-- The three vertices of each subtriangle in `PartitionSubtriangle d` (for $d \ge 1$). -/
@[expose] def PartitionSubtriangle.vertices {d : ℕ} (hd : 1 ≤ d) :
    PartitionSubtriangle d → Fin 3 → PartitionVertex d
  | .stripUp j k, 0 =>
    .grid ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le d 1)⟩ ⟨k.1, Nat.lt_succ_of_lt k.2⟩
  | .stripUp j k, 1 =>
    .grid ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le d 1)⟩ ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩
  | .stripUp j k, 2 =>
    .grid ⟨j.1 + 1, Nat.lt_sub_iff_add_lt.mp j.2⟩ ⟨k.1, Nat.lt_succ_of_lt k.2⟩
  | .stripDown j k, 0 =>
    .grid ⟨j.1 + 1, Nat.lt_sub_iff_add_lt.mp j.2⟩ ⟨k.1, Nat.lt_succ_of_lt k.2⟩
  | .stripDown j k, 1 =>
    .grid ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le d 1)⟩ ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩
  | .stripDown j k, 2 =>
    .grid ⟨j.1 + 1, Nat.lt_sub_iff_add_lt.mp j.2⟩ ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩
  | .topLeft, 0 => .grid ⟨d - 1, Nat.sub_lt hd Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_succ d⟩
  | .topLeft, 1 => .grid ⟨d - 1, Nat.sub_lt hd Nat.zero_lt_one⟩ ⟨1, Nat.succ_lt_succ hd⟩
  | .topLeft, 2 => .apex
  | .topMiddle, 0 => .grid ⟨d - 1, Nat.sub_lt hd Nat.zero_lt_one⟩ ⟨1, Nat.succ_lt_succ hd⟩
  | .topMiddle, 1 =>
    .grid ⟨d - 1, Nat.sub_lt hd Nat.zero_lt_one⟩ ⟨d - 1, Nat.lt_succ_of_le (Nat.sub_le d 1)⟩
  | .topMiddle, 2 => .apex
  | .topRight, 0 =>
    .grid ⟨d - 1, Nat.sub_lt hd Nat.zero_lt_one⟩ ⟨d - 1, Nat.lt_succ_of_le (Nat.sub_le d 1)⟩
  | .topRight, 1 => .grid ⟨d - 1, Nat.sub_lt hd Nat.zero_lt_one⟩ ⟨d, Nat.lt_succ_self d⟩
  | .topRight, 2 => .apex

private noncomputable def affineTriPt (T : Triangle2) (s t : ℝ) : Point2 :=
  (1 - s) • ((1 - t) • T.v₁ + t • T.v₂) + s • T.v₃

private theorem twiceSignedArea_affineTriPt (T : Triangle2) (s₀ t₀ s₁ t₁ s₂ t₂ : ℝ) :
    twiceSignedArea (affineTriPt T s₀ t₀) (affineTriPt T s₁ t₁) (affineTriPt T s₂ t₂) =
      (((1 - s₁) * t₁ - (1 - s₀) * t₀) * (s₂ - s₀) -
        ((1 - s₂) * t₂ - (1 - s₀) * t₀) * (s₁ - s₀)) *
        twiceSignedArea T.v₁ T.v₂ T.v₃ := by
  simp only [twiceSignedArea_def, affineTriPt, xCoord_def, yCoord_def,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

private theorem twiceSignedArea_up_ne_zero (T : Triangle2)
    {s₀ t₀ t₁ s₂ t₂ : ℝ} (h1 : 1 - s₀ ≠ 0) (ht : t₁ - t₀ ≠ 0) (hs : s₂ - s₀ ≠ 0) :
    twiceSignedArea (affineTriPt T s₀ t₀) (affineTriPt T s₀ t₁) (affineTriPt T s₂ t₂) ≠ 0 := by
  rw [twiceSignedArea_affineTriPt]
  have hfac : ((1 - s₀) * t₁ - (1 - s₀) * t₀) * (s₂ - s₀) -
      ((1 - s₂) * t₂ - (1 - s₀) * t₀) * (s₀ - s₀) =
      (1 - s₀) * (t₁ - t₀) * (s₂ - s₀) := by ring
  rw [hfac]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero h1 ht) hs) T.area_ne_zero

private theorem twiceSignedArea_down_ne_zero (T : Triangle2)
    {s₀ t₀ s₁ t₁ t₂ : ℝ} (h1 : 1 - s₀ ≠ 0) (ht : t₂ - t₀ ≠ 0) (hs : s₀ - s₁ ≠ 0) :
    twiceSignedArea (affineTriPt T s₀ t₀) (affineTriPt T s₁ t₁) (affineTriPt T s₀ t₂) ≠ 0 := by
  rw [twiceSignedArea_affineTriPt]
  have hfac : ((1 - s₁) * t₁ - (1 - s₀) * t₀) * (s₀ - s₀) -
      ((1 - s₀) * t₂ - (1 - s₀) * t₀) * (s₁ - s₀) =
      (1 - s₀) * (t₂ - t₀) * (s₀ - s₁) := by ring
  rw [hfac]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero h1 ht) hs) T.area_ne_zero

private theorem apex_eq_affineTriPt (T : Triangle2) : T.v₃ = affineTriPt T 1 0 := by
  apply point2_ext <;>
    simp [affineTriPt, xCoord_def, yCoord_def]

private theorem succ_div_sub_div (m d : ℕ) (hd0 : (d : ℝ) ≠ 0) :
    (((m + 1 : ℕ) : ℝ) / d - (m : ℝ) / d) ≠ 0 := by
  push_cast
  rw [show ((m : ℝ) + 1) / d - (m : ℝ) / d = 1 / d by field_simp; ring]
  exact one_div_ne_zero hd0

private theorem one_sub_div_ne_zero {j d : ℕ} (hj : j < d) (hd0 : (d : ℝ) ≠ 0) :
    1 - (j : ℝ) / d ≠ 0 := by
  have hnum : (d : ℝ) - (j : ℝ) ≠ 0 := by
    have hjr : (j : ℝ) < (d : ℝ) := by exact_mod_cast hj
    linarith
  rw [show (1 : ℝ) - (j : ℝ) / d = ((d : ℝ) - j) / d by field_simp]
  exact div_ne_zero hnum hd0

private theorem twiceSignedArea_top_ne_zero (T : Triangle2) {d : ℕ} (hd : 1 ≤ d)
    {t₀ t₁ : ℝ} (ht : t₁ - t₀ ≠ 0) :
    twiceSignedArea (affineTriPt T (((d - 1 : ℕ) : ℝ) / d) t₀)
      (affineTriPt T (((d - 1 : ℕ) : ℝ) / d) t₁) T.v₃ ≠ 0 := by
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  have h1s : 1 - (((d - 1 : ℕ) : ℝ) / d) ≠ 0 :=
    one_sub_div_ne_zero (Nat.sub_lt hd Nat.zero_lt_one) hd0
  rw [apex_eq_affineTriPt]
  exact twiceSignedArea_up_ne_zero T h1s ht h1s

/-- Every subtriangle in the $d$-level partition of a non-degenerate triangle is geometrically
non-degenerate for $d \ge 3$ (covering all $d = 3n + 1$, $n \ge 1$). -/
theorem PartitionSubtriangle.twiceSignedArea_ne_zero (T : Triangle2) {d : ℕ} (hd : 3 ≤ d)
    (s : PartitionSubtriangle d) :
    twiceSignedArea ((s.vertices (by omega) 0).point T d)
      ((s.vertices (by omega) 1).point T d)
      ((s.vertices (by omega) 2).point T d) ≠ 0 := by
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  cases s with
  | stripUp j k =>
    exact twiceSignedArea_up_ne_zero T
      (one_sub_div_ne_zero (by have := j.2; omega) hd0)
      (succ_div_sub_div k.1 d hd0) (succ_div_sub_div j.1 d hd0)
  | stripDown j k =>
    exact twiceSignedArea_down_ne_zero T
      (one_sub_div_ne_zero (by have := j.2; omega) hd0)
      (succ_div_sub_div k.1 d hd0) (succ_div_sub_div j.1 d hd0)
  | topLeft =>
    exact twiceSignedArea_top_ne_zero T (by omega) (succ_div_sub_div 0 d hd0)
  | topMiddle =>
    change twiceSignedArea
      (affineTriPt T (((d - 1 : ℕ) : ℝ) / d) ((1 : ℕ) / d))
      (affineTriPt T (((d - 1 : ℕ) : ℝ) / d) (((d - 1 : ℕ) : ℝ) / d)) T.v₃ ≠ 0
    refine twiceSignedArea_top_ne_zero T (by omega) ?_
    rw [Nat.cast_sub (show 1 ≤ d by omega)]
    push_cast
    have hnum : (d : ℝ) - 2 ≠ 0 := by
      have hd2 : (2 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 2 < d)
      linarith
    rw [show ((d : ℝ) - 1) / d - 1 / d = ((d : ℝ) - 2) / d by field_simp; ring]
    exact div_ne_zero hnum hd0
  | topRight =>
    change twiceSignedArea
      (affineTriPt T (((d - 1 : ℕ) : ℝ) / d) (((d - 1 : ℕ) : ℝ) / d))
      (affineTriPt T (((d - 1 : ℕ) : ℝ) / d) ((d : ℕ) / d)) T.v₃ ≠ 0
    have hdd : (d : ℝ) / d - ((d - 1 : ℕ) : ℝ) / d ≠ 0 := by
      simpa [show d - 1 + 1 = d by omega] using succ_div_sub_div (d - 1) d hd0
    exact twiceSignedArea_top_ne_zero T (by omega) hdd

private theorem mem_convexHull_range_fin3 {p : Point2} {v : Fin 3 → Point2} {w₀ w₁ w₂ : ℝ}
    (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hsum : w₀ + w₁ + w₂ = 1)
    (hp : p = w₀ • v 0 + w₁ • v 1 + w₂ • v 2) :
    p ∈ convexHull ℝ (Set.range v) := by
  subst hp
  have h0 : v 0 ∈ convexHull ℝ (Set.range v) := subset_convexHull ℝ _ ⟨0, rfl⟩
  have h1 : v 1 ∈ convexHull ℝ (Set.range v) := subset_convexHull ℝ _ ⟨1, rfl⟩
  have h2 : v 2 ∈ convexHull ℝ (Set.range v) := subset_convexHull ℝ _ ⟨2, rfl⟩
  have hconv : Convex ℝ (convexHull ℝ (Set.range v)) := convex_convexHull ℝ _
  by_cases h01 : w₀ + w₁ = 0
  · have hw0' : w₀ = 0 := by linarith
    have hw1' : w₁ = 0 := by linarith
    have hw2' : w₂ = 1 := by linarith
    rw [hw0', hw1', hw2', zero_smul, zero_smul, one_smul, zero_add, zero_add]
    exact h2
  · have h01_pos : 0 < w₀ + w₁ := lt_of_le_of_ne (add_nonneg hw₀ hw₁) (Ne.symm h01)
    have hq : (w₀ / (w₀ + w₁)) • v 0 + (w₁ / (w₀ + w₁)) • v 1 ∈
        convexHull ℝ (Set.range v) := by
      refine hconv h0 h1 (div_nonneg hw₀ h01_pos.le) (div_nonneg hw₁ h01_pos.le) ?_
      rw [← add_div, div_self h01]
    have hp' : (w₀ + w₁) • ((w₀ / (w₀ + w₁)) • v 0 + (w₁ / (w₀ + w₁)) • v 1) + w₂ • v 2 ∈
        convexHull ℝ (Set.range v) :=
      hconv hq h2 h01_pos.le hw₂ hsum
    convert hp' using 1
    apply point2_ext <;>
      simp only [xCoord_def, yCoord_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;>
      field_simp

private theorem affineTriPt_eq_combo (T : Triangle2)
    {s t s₀ t₀ s₁ t₁ s₂ t₂ w₀ w₁ w₂ : ℝ}
    (hsum : w₀ + w₁ + w₂ = 1)
    (hs : w₀ * s₀ + w₁ * s₁ + w₂ * s₂ = s)
    (hst : w₀ * ((1 - s₀) * t₀) + w₁ * ((1 - s₁) * t₁) + w₂ * ((1 - s₂) * t₂) = (1 - s) * t) :
    affineTriPt T s t =
      w₀ • affineTriPt T s₀ t₀ + w₁ • affineTriPt T s₁ t₁ + w₂ • affineTriPt T s₂ t₂ := by
  apply point2_ext <;>
    simp only [affineTriPt, xCoord_def, yCoord_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  · linear_combination (T.v₁ 0 - T.v₂ 0) * hst + (T.v₁ 0 - T.v₃ 0) * hs - T.v₁ 0 * hsum
  · linear_combination (T.v₁ 1 - T.v₂ 1) * hst + (T.v₁ 1 - T.v₃ 1) * hs - T.v₁ 1 * hsum

private theorem mem_domain_exists_convexCombo (T : Triangle2) {p : Point2} (hp : p ∈ T.domain) :
    ∃ s t : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ 0 ≤ t ∧ t ≤ 1 ∧ p = affineTriPt T s t := by
  let S : Set Point2 := {q | ∃ s t : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ 0 ≤ t ∧ t ≤ 1 ∧ q = affineTriPt T s t}
  change p ∈ S
  refine convexHull_min ?_ ?_ hp
  · intro q hq
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
    rcases hq with rfl | rfl | rfl
    · refine ⟨0, 0, le_rfl, zero_le_one, le_rfl, zero_le_one, ?_⟩
      apply point2_ext <;> simp [affineTriPt, xCoord_def, yCoord_def]
    · refine ⟨0, 1, le_rfl, zero_le_one, zero_le_one, le_rfl, ?_⟩
      apply point2_ext <;> simp [affineTriPt, xCoord_def, yCoord_def]
    · exact ⟨1, 0, zero_le_one, le_rfl, le_rfl, zero_le_one, apex_eq_affineTriPt T⟩
  · intro p₁ hp₁ p₂ hp₂ a b ha hb hab
    rcases hp₁ with ⟨s₁, t₁, hs₁0, hs₁1, ht₁0, ht₁1, rfl⟩
    rcases hp₂ with ⟨s₂, t₂, hs₂0, hs₂1, ht₂0, ht₂1, rfl⟩
    set s : ℝ := a * s₁ + b * s₂
    have hs0 : 0 ≤ s := add_nonneg (mul_nonneg ha hs₁0) (mul_nonneg hb hs₂0)
    have hs1 : s ≤ 1 := by nlinarith
    have h1s_eq : 1 - s = a * (1 - s₁) + b * (1 - s₂) := by linear_combination -hab
    by_cases h1s : 1 - s = 0
    · refine ⟨s, 0, hs0, hs1, le_rfl, zero_le_one, ?_⟩
      have ha1 : a * (1 - s₁) = 0 := by nlinarith [mul_nonneg ha (sub_nonneg.mpr hs₁1)]
      have hb1 : b * (1 - s₂) = 0 := by nlinarith [mul_nonneg hb (sub_nonneg.mpr hs₂1)]
      apply point2_ext <;>
        simp only [affineTriPt, xCoord_def, yCoord_def, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul]
      · linear_combination (T.v₁ 0 * (1 - t₁) + T.v₂ 0 * t₁) * ha1 +
          (T.v₁ 0 * (1 - t₂) + T.v₂ 0 * t₂) * hb1 - T.v₁ 0 * h1s
      · linear_combination (T.v₁ 1 * (1 - t₁) + T.v₂ 1 * t₁) * ha1 +
          (T.v₁ 1 * (1 - t₂) + T.v₂ 1 * t₂) * hb1 - T.v₁ 1 * h1s
    · have h1s_pos : 0 < 1 - s := lt_of_le_of_ne (sub_nonneg.mpr hs1) (Ne.symm h1s)
      set t : ℝ := (a * (1 - s₁) * t₁ + b * (1 - s₂) * t₂) / (1 - s)
      have ht0 : 0 ≤ t := by
        refine div_nonneg ?_ h1s_pos.le
        exact add_nonneg (mul_nonneg (mul_nonneg ha (sub_nonneg.mpr hs₁1)) ht₁0)
          (mul_nonneg (mul_nonneg hb (sub_nonneg.mpr hs₂1)) ht₂0)
      have ht1 : t ≤ 1 := by
        rw [div_le_one h1s_pos]
        have h_le1 : a * (1 - s₁) * t₁ ≤ a * (1 - s₁) :=
          mul_le_of_le_one_right (mul_nonneg ha (sub_nonneg.mpr hs₁1)) ht₁1
        have h_le2 : b * (1 - s₂) * t₂ ≤ b * (1 - s₂) :=
          mul_le_of_le_one_right (mul_nonneg hb (sub_nonneg.mpr hs₂1)) ht₂1
        linarith
      refine ⟨s, t, hs0, hs1, ht0, ht1, ?_⟩
      have hst : (1 - s) * t = a * (1 - s₁) * t₁ + b * (1 - s₂) * t₂ :=
        mul_div_cancel₀ _ h1s
      apply point2_ext <;>
        simp only [affineTriPt, xCoord_def, yCoord_def, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul]
      · linear_combination (T.v₁ 0 - T.v₂ 0) * hst - T.v₁ 0 * h1s_eq
      · linear_combination (T.v₁ 1 - T.v₂ 1) * hst - T.v₁ 1 * h1s_eq

private theorem exists_fin_div_bounds {d m : ℕ} (hd : 0 < d) (hm : 1 ≤ m) {x : ℝ}
    (hx0 : 0 ≤ x) (hxm : x ≤ (m : ℝ) / (d : ℝ)) :
    ∃ idx : Fin m, (idx.1 : ℝ) / (d : ℝ) ≤ x ∧ x ≤ ((idx.1 + 1 : ℕ) : ℝ) / (d : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  set n := Nat.floor (x * (d : ℝ))
  have hxd0 : 0 ≤ x * (d : ℝ) := mul_nonneg hx0 hd_pos.le
  have hxdm : x * (d : ℝ) ≤ (m : ℝ) := (le_div_iff₀ hd_pos).mp hxm
  have hn_le : n ≤ m := Nat.floor_le_of_le hxdm
  by_cases hnm : n < m
  · refine ⟨⟨n, hnm⟩, ?_, ?_⟩
    · exact (div_le_iff₀ hd_pos).mpr (Nat.floor_le hxd0)
    · refine (le_div_iff₀ hd_pos).mpr ?_
      push_cast
      exact (Nat.lt_floor_add_one (x * (d : ℝ))).le
  · have hnm_eq : n = m := by omega
    have hxm_eq : x * (d : ℝ) = (m : ℝ) := by
      have h1 : (n : ℝ) ≤ x * (d : ℝ) := Nat.floor_le hxd0
      rw [hnm_eq] at h1
      linarith
    have hx_eq : x = (m : ℝ) / (d : ℝ) := (eq_div_iff hd_pos.ne').mpr hxm_eq
    refine ⟨⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩, ?_, ?_⟩
    · rw [hx_eq, div_le_div_iff_of_pos_right hd_pos]
      exact Nat.cast_le.mpr (Nat.sub_le m 1)
    · have hm1 : m - 1 + 1 = m := Nat.sub_add_cancel hm
      rw [hm1, hx_eq]

private theorem stripUp_subtriangle_mem (T : Triangle2) {d : ℕ} (hd : 2 ≤ d)
    (j : Fin (d - 1)) (k : Fin d) {s t : ℝ}
    (hs_lo : (j.1 : ℝ) / (d : ℝ) ≤ s) (hs_hi : s ≤ ((j.1 + 1 : ℕ) : ℝ) / (d : ℝ))
    (ht_lo : (k.1 : ℝ) / (d : ℝ) ≤ t)
    (hdiag : (1 - s) * t ≤
      (1 - ((d : ℝ) * s - (j.1 : ℝ))) *
        ((1 - (j.1 : ℝ) / (d : ℝ)) * (((k.1 + 1 : ℕ) : ℝ) / (d : ℝ))) +
      ((d : ℝ) * s - (j.1 : ℝ)) *
        ((1 - ((j.1 + 1 : ℕ) : ℝ) / (d : ℝ)) * ((k.1 : ℝ) / (d : ℝ)))) :
    affineTriPt T s t ∈
      convexHull ℝ (Set.range fun i : Fin 3 =>
        ((PartitionSubtriangle.stripUp j k).vertices (by omega) i).point T d) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
  set s_lo : ℝ := (j.1 : ℝ) / (d : ℝ)
  set s_hi : ℝ := ((j.1 + 1 : ℕ) : ℝ) / (d : ℝ)
  set t_lo : ℝ := (k.1 : ℝ) / (d : ℝ)
  set t_hi : ℝ := ((k.1 + 1 : ℕ) : ℝ) / (d : ℝ)
  set lam : ℝ := (d : ℝ) * s - (j.1 : ℝ)
  have hj_lt : (j.1 : ℝ) < (d : ℝ) := Nat.cast_lt.mpr (by omega)
  have hs_lo1 : 0 < 1 - s_lo := sub_pos.mpr ((div_lt_one hd_pos).mpr hj_lt)
  have hs_lo1_ne : 1 - (j.1 : ℝ) / (d : ℝ) ≠ 0 := hs_lo1.ne'
  have hj1_le : ((j.1 + 1 : ℕ) : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr (by omega)
  have hs1 : 0 ≤ 1 - s := sub_nonneg.mpr (hs_hi.trans ((div_le_one hd_pos).mpr hj1_le))
  have hlam0 : 0 ≤ lam := by
    have h : (j.1 : ℝ) ≤ s * (d : ℝ) := (div_le_iff₀ hd_pos).mp hs_lo
    linarith
  have hlam1 : lam ≤ 1 := by
    have h : s * (d : ℝ) ≤ ((j.1 + 1 : ℕ) : ℝ) := (le_div_iff₀ hd_pos).mp hs_hi
    push_cast at h
    linarith
  set w₁ : ℝ := (d : ℝ) * (1 - s) * (t - t_lo) / (1 - s_lo)
  set w₀ : ℝ := (1 - lam) - w₁
  set w₂ : ℝ := lam
  have hw₁ : 0 ≤ w₁ :=
    div_nonneg (mul_nonneg (mul_nonneg hd_pos.le hs1) (sub_nonneg.mpr ht_lo)) hs_lo1.le
  have hw₀ : 0 ≤ w₀ := by
    refine sub_nonneg.mpr ((div_le_iff₀ hs_lo1).mpr ?_)
    have hid : (1 - lam) * (1 - s_lo) - (d : ℝ) * (1 - s) * (t - t_lo) =
        (d : ℝ) * ((1 - lam) * ((1 - s_lo) * t_hi) + lam * ((1 - s_hi) * t_lo) -
          (1 - s) * t) := by
      dsimp only [s_lo, s_hi, t_lo, t_hi, lam]
      push_cast
      field_simp
      ring
    have hnonneg : 0 ≤ (d : ℝ) * ((1 - lam) * ((1 - s_lo) * t_hi) +
        lam * ((1 - s_hi) * t_lo) - (1 - s) * t) :=
      mul_nonneg hd_pos.le (sub_nonneg.mpr hdiag)
    linarith
  refine mem_convexHull_range_fin3 hw₀ hw₁ hlam0 (by ring) ?_
  have hv0 : ((PartitionSubtriangle.stripUp j k).vertices (by omega) 0).point T d =
      affineTriPt T s_lo t_lo := rfl
  have hv1 : ((PartitionSubtriangle.stripUp j k).vertices (by omega) 1).point T d =
      affineTriPt T s_lo t_hi := rfl
  have hv2 : ((PartitionSubtriangle.stripUp j k).vertices (by omega) 2).point T d =
      affineTriPt T s_hi t_lo := rfl
  rw [hv0, hv1, hv2]
  refine affineTriPt_eq_combo T (by ring) ?_ ?_
  · dsimp only [w₀, w₁, w₂, s_lo, s_hi, lam]
    push_cast
    field_simp
    ring
  · dsimp only [w₀, w₁, w₂, s_lo, s_hi, t_lo, t_hi, lam]
    push_cast
    field_simp
    ring

private theorem stripDown_subtriangle_mem (T : Triangle2) {d : ℕ} (hd : 2 ≤ d)
    (j : Fin (d - 1)) (k : Fin d) {s t : ℝ}
    (hs_lo : (j.1 : ℝ) / (d : ℝ) ≤ s) (hs_hi : s ≤ ((j.1 + 1 : ℕ) : ℝ) / (d : ℝ))
    (ht_hi : t ≤ ((k.1 + 1 : ℕ) : ℝ) / (d : ℝ))
    (hdiag : (1 - ((d : ℝ) * s - (j.1 : ℝ))) *
        ((1 - (j.1 : ℝ) / (d : ℝ)) * (((k.1 + 1 : ℕ) : ℝ) / (d : ℝ))) +
      ((d : ℝ) * s - (j.1 : ℝ)) *
        ((1 - ((j.1 + 1 : ℕ) : ℝ) / (d : ℝ)) * ((k.1 : ℝ) / (d : ℝ))) ≤ (1 - s) * t) :
    affineTriPt T s t ∈
      convexHull ℝ (Set.range fun i : Fin 3 =>
        ((PartitionSubtriangle.stripDown j k).vertices (by omega) i).point T d) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
  set s_lo : ℝ := (j.1 : ℝ) / (d : ℝ)
  set s_hi : ℝ := ((j.1 + 1 : ℕ) : ℝ) / (d : ℝ)
  set t_lo : ℝ := (k.1 : ℝ) / (d : ℝ)
  set t_hi : ℝ := ((k.1 + 1 : ℕ) : ℝ) / (d : ℝ)
  set lam : ℝ := (d : ℝ) * s - (j.1 : ℝ)
  have hj1_lt : ((j.1 + 1 : ℕ) : ℝ) < (d : ℝ) := Nat.cast_lt.mpr (by omega)
  have hs_hi1 : 0 < 1 - s_hi := sub_pos.mpr ((div_lt_one hd_pos).mpr hj1_lt)
  have hs1 : 0 ≤ 1 - s := sub_nonneg.mpr (hs_hi.trans ((div_lt_one hd_pos).mpr hj1_lt).le)
  have hlam0 : 0 ≤ lam := by
    have h : (j.1 : ℝ) ≤ s * (d : ℝ) := (div_le_iff₀ hd_pos).mp hs_lo
    linarith
  have hlam1 : lam ≤ 1 := by
    have h : s * (d : ℝ) ≤ ((j.1 + 1 : ℕ) : ℝ) := (le_div_iff₀ hd_pos).mp hs_hi
    push_cast at h
    linarith
  set w₀ : ℝ := (d : ℝ) * (1 - s) * (t_hi - t) / (1 - s_hi)
  set w₁ : ℝ := 1 - lam
  set w₂ : ℝ := lam - w₀
  have hw₀ : 0 ≤ w₀ :=
    div_nonneg (mul_nonneg (mul_nonneg hd_pos.le hs1) (sub_nonneg.mpr ht_hi)) hs_hi1.le
  have hw₂ : 0 ≤ w₂ := by
    refine sub_nonneg.mpr ((div_le_iff₀ hs_hi1).mpr ?_)
    have hid : lam * (1 - s_hi) - (d : ℝ) * (1 - s) * (t_hi - t) =
        (d : ℝ) * ((1 - s) * t -
          ((1 - lam) * ((1 - s_lo) * t_hi) + lam * ((1 - s_hi) * t_lo))) := by
      dsimp only [s_lo, s_hi, t_lo, t_hi, lam]
      push_cast
      field_simp
      ring
    have hnonneg : 0 ≤ (d : ℝ) * ((1 - s) * t -
        ((1 - lam) * ((1 - s_lo) * t_hi) + lam * ((1 - s_hi) * t_lo))) :=
      mul_nonneg hd_pos.le (sub_nonneg.mpr hdiag)
    linarith
  refine mem_convexHull_range_fin3 hw₀ (sub_nonneg.mpr hlam1) hw₂ (by ring) ?_
  have hv0 : ((PartitionSubtriangle.stripDown j k).vertices (by omega) 0).point T d =
      affineTriPt T s_hi t_lo := rfl
  have hv1 : ((PartitionSubtriangle.stripDown j k).vertices (by omega) 1).point T d =
      affineTriPt T s_lo t_hi := rfl
  have hv2 : ((PartitionSubtriangle.stripDown j k).vertices (by omega) 2).point T d =
      affineTriPt T s_hi t_hi := rfl
  have hw0_mul : w₀ * (1 - s_hi) = (d : ℝ) * (1 - s) * (t_hi - t) :=
    div_mul_cancel₀ _ hs_hi1.ne'
  rw [hv0, hv1, hv2]
  refine affineTriPt_eq_combo T (by ring) ?_ ?_
  · have h_eq : w₀ * s_hi + w₁ * s_lo + w₂ * s_hi = (1 - lam) * s_lo + lam * s_hi := by
      dsimp only [w₁, w₂]
      ring
    rw [h_eq]
    dsimp only [s_lo, s_hi, lam]
    push_cast
    field_simp
    ring
  · have h_eq : w₀ * ((1 - s_hi) * t_lo) + w₁ * ((1 - s_lo) * t_hi) +
        w₂ * ((1 - s_hi) * t_hi) =
        w₀ * (1 - s_hi) * (t_lo - t_hi) + (1 - lam) * ((1 - s_lo) * t_hi) +
          lam * ((1 - s_hi) * t_hi) := by
      dsimp only [w₁, w₂]
      ring
    rw [h_eq, hw0_mul]
    dsimp only [s_lo, s_hi, t_lo, t_hi, lam]
    push_cast
    field_simp
    ring

private theorem top_subtriangle_mem (T : Triangle2) {d : ℕ} (hd : 1 ≤ d)
    {s t a b : ℝ} (hs_lo : ((d - 1 : ℕ) : ℝ) / (d : ℝ) ≤ s) (hs_hi : s ≤ 1)
    (ht_lo : a ≤ t) (ht_hi : t ≤ b) (hab : a ≤ b)
    (sub : PartitionSubtriangle d)
    (hv0 : (sub.vertices hd 0).point T d = affineTriPt T (((d - 1 : ℕ) : ℝ) / (d : ℝ)) a)
    (hv1 : (sub.vertices hd 1).point T d = affineTriPt T (((d - 1 : ℕ) : ℝ) / (d : ℝ)) b)
    (hv2 : (sub.vertices hd 2).point T d = affineTriPt T 1 0) :
    affineTriPt T s t ∈
      convexHull ℝ (Set.range fun i : Fin 3 => (sub.vertices hd i).point T d) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
  have hd1_cast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub hd, Nat.cast_one]
  set s_top : ℝ := ((d - 1 : ℕ) : ℝ) / (d : ℝ)
  set lam : ℝ := (d : ℝ) * s - ((d - 1 : ℕ) : ℝ)
  have hlam0 : 0 ≤ lam := by
    have h : ((d - 1 : ℕ) : ℝ) ≤ s * (d : ℝ) := (div_le_iff₀ hd_pos).mp hs_lo
    linarith
  have hlam1 : lam ≤ 1 := by
    have h : s * (d : ℝ) ≤ (d : ℝ) := by nlinarith
    linarith
  by_cases hba : b - a = 0
  · have hta : t = a := by linarith
    refine mem_convexHull_range_fin3 (sub_nonneg.mpr hlam1) le_rfl hlam0 (by ring) ?_
    rw [hv0, hv1, hv2]
    refine affineTriPt_eq_combo T (by ring) ?_ ?_
    · dsimp only [s_top, lam]
      rw [hd1_cast]
      field_simp
      ring
    · rw [hta]
      dsimp only [s_top, lam]
      rw [hd1_cast]
      field_simp
      ring
  · have hba_pos : 0 < b - a := lt_of_le_of_ne (sub_nonneg.mpr hab) (Ne.symm hba)
    set w₀ : ℝ := (1 - lam) * (b - t) / (b - a)
    set w₁ : ℝ := (1 - lam) * (t - a) / (b - a)
    set w₂ : ℝ := lam
    have hw₀ : 0 ≤ w₀ :=
      div_nonneg (mul_nonneg (sub_nonneg.mpr hlam1) (sub_nonneg.mpr ht_hi)) hba_pos.le
    have hw₁ : 0 ≤ w₁ :=
      div_nonneg (mul_nonneg (sub_nonneg.mpr hlam1) (sub_nonneg.mpr ht_lo)) hba_pos.le
    have hsum : w₀ + w₁ + w₂ = 1 := by
      dsimp only [w₀, w₁, w₂]
      field_simp
      ring
    refine mem_convexHull_range_fin3 hw₀ hw₁ hlam0 hsum ?_
    rw [hv0, hv1, hv2]
    refine affineTriPt_eq_combo T hsum ?_ ?_
    · dsimp only [w₀, w₁, w₂, s_top, lam]
      rw [hd1_cast]
      field_simp
      ring
    · dsimp only [w₀, w₁, w₂, s_top, lam]
      rw [hd1_cast]
      field_simp
      ring

/-- Geometric covering property of the $d$-level partition ($d \ge 2$): the union of the
closed subtriangles in `PartitionSubtriangle d` equals the triangular domain $D$. -/
theorem PartitionSubtriangle.cover_domain (T : Triangle2) {d : ℕ} (hd : 2 ≤ d) :
    T.domain = ⋃ s : PartitionSubtriangle d,
      convexHull ℝ (Set.range fun j : Fin 3 => (s.vertices (by omega) j).point T d) := by
  refine Set.Subset.antisymm ?_ ?_
  · intro p hp
    rcases mem_domain_exists_convexCombo T hp with ⟨s, t, hs0, hs1, ht0, ht1, rfl⟩
    have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
    by_cases hs_strip : s ≤ ((d - 1 : ℕ) : ℝ) / (d : ℝ)
    · obtain ⟨j, hj_lo, hj_hi⟩ :=
        exists_fin_div_bounds (by omega : 0 < d) (by omega : 1 ≤ d - 1) hs0 hs_strip
      have ht_d : t ≤ (d : ℝ) / (d : ℝ) := by
        rw [div_self hd_pos.ne']
        exact ht1
      obtain ⟨k, hk_lo, hk_hi⟩ :=
        exists_fin_div_bounds (by omega : 0 < d) (by omega : 1 ≤ d) ht0 ht_d
      set mid : ℝ :=
        (1 - ((d : ℝ) * s - (j.1 : ℝ))) *
          ((1 - (j.1 : ℝ) / (d : ℝ)) * (((k.1 + 1 : ℕ) : ℝ) / (d : ℝ))) +
        ((d : ℝ) * s - (j.1 : ℝ)) *
          ((1 - ((j.1 + 1 : ℕ) : ℝ) / (d : ℝ)) * ((k.1 : ℝ) / (d : ℝ)))
      by_cases hdiag : (1 - s) * t ≤ mid
      · exact Set.mem_iUnion.mpr
          ⟨.stripUp j k, stripUp_subtriangle_mem T hd j k hj_lo hj_hi hk_lo hdiag⟩
      · exact Set.mem_iUnion.mpr
          ⟨.stripDown j k,
            stripDown_subtriangle_mem T hd j k hj_lo hj_hi hk_hi (le_of_not_ge hdiag)⟩
    · have hs_top : ((d - 1 : ℕ) : ℝ) / (d : ℝ) ≤ s := le_of_not_ge hs_strip
      by_cases ht_left : t ≤ 1 / (d : ℝ)
      · refine Set.mem_iUnion.mpr ⟨.topLeft, ?_⟩
        refine top_subtriangle_mem T (by omega) hs_top hs1 ht0 ht_left (by positivity)
          .topLeft ?_ ?_ (apex_eq_affineTriPt T)
        · change affineTriPt T (((d - 1 : ℕ) : ℝ) / (d : ℝ)) ((0 : ℕ) / (d : ℝ)) =
            affineTriPt T (((d - 1 : ℕ) : ℝ) / (d : ℝ)) 0
          simp
        · change affineTriPt T (((d - 1 : ℕ) : ℝ) / (d : ℝ)) ((1 : ℕ) / (d : ℝ)) =
            affineTriPt T (((d - 1 : ℕ) : ℝ) / (d : ℝ)) (1 / (d : ℝ))
          simp
      · have ht_left' : 1 / (d : ℝ) ≤ t := le_of_not_ge ht_left
        by_cases ht_mid : t ≤ ((d - 1 : ℕ) : ℝ) / (d : ℝ)
        · refine Set.mem_iUnion.mpr ⟨.topMiddle, ?_⟩
          have hab : 1 / (d : ℝ) ≤ ((d - 1 : ℕ) : ℝ) / (d : ℝ) := by
            refine div_le_div_of_nonneg_right ?_ hd_pos.le
            exact_mod_cast (by omega : 1 ≤ d - 1)
          refine top_subtriangle_mem T (by omega) hs_top hs1 ht_left' ht_mid hab
            .topMiddle ?_ rfl (apex_eq_affineTriPt T)
          change affineTriPt T (((d - 1 : ℕ) : ℝ) / (d : ℝ)) ((1 : ℕ) / (d : ℝ)) =
            affineTriPt T (((d - 1 : ℕ) : ℝ) / (d : ℝ)) (1 / (d : ℝ))
          simp
        · have ht_right : ((d - 1 : ℕ) : ℝ) / (d : ℝ) ≤ t := le_of_not_ge ht_mid
          refine Set.mem_iUnion.mpr ⟨.topRight, ?_⟩
          have hab : ((d - 1 : ℕ) : ℝ) / (d : ℝ) ≤ 1 := by
            rw [div_le_one hd_pos]
            exact_mod_cast (by omega : d - 1 ≤ d)
          refine top_subtriangle_mem T (by omega) hs_top hs1 ht_right ht1 hab
            .topRight rfl ?_ (apex_eq_affineTriPt T)
          change affineTriPt T (((d - 1 : ℕ) : ℝ) / (d : ℝ)) ((d : ℝ) / (d : ℝ)) =
            affineTriPt T (((d - 1 : ℕ) : ℝ) / (d : ℝ)) 1
          rw [div_self hd_pos.ne']
  · refine Set.iUnion_subset fun s => ?_
    refine convexHull_min ?_ (convex_convexHull ℝ _)
    rintro _ ⟨j, rfl⟩
    exact PartitionVertex.point_mem_domain T (by omega) (s.vertices (by omega) j)

/-- The simple graph of the $d$-level partition of $D$: two distinct vertices are adjacent
iff they belong to a common subtriangle of the partition. -/
@[expose] def partitionGraph {d : ℕ} (hd : 1 ≤ d) : SimpleGraph (PartitionVertex d) where
  Adj u v := u ≠ v ∧ ∃ (s : PartitionSubtriangle d) (a b : Fin 3),
    s.vertices hd a = u ∧ s.vertices hd b = v
  symm := ⟨fun _ _ ⟨hne, s, a, b, ha, hb⟩ => ⟨hne.symm, s, b, a, hb, ha⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

/-- Explicit 3-coloring of `partitionGraph (3 * n + 1)` using colors `0, 1, 2 : Fin 3`
(corresponding to colors 1, 2, 3 in Figure 1): vertex `(j, i)` receives color
`(i + 2 * j) mod 3`, and `apex` receives color `2`. -/
def partitionColoring (n : ℕ) :
    (partitionGraph (Nat.succ_le_succ (Nat.zero_le (3 * n)))).Coloring (Fin 3) :=
  SimpleGraph.Coloring.mk
    (fun v => match v with
      | .grid j i => ⟨(i.1 + 2 * j.1) % 3, Nat.mod_lt _ (by omega)⟩
      | .apex => 2)
    (by
      intro u v ⟨hne, s, a, b, ha, hb⟩
      subst ha hb
      have hab : a ≠ b := fun h => hne (congrArg _ h)
      cases s <;>
        (fin_cases a <;> fin_cases b <;>
          simp_all [PartitionSubtriangle.vertices, Fin.ext_iff] <;> omega))

/-- The three outer vertices $A, B, C$ receive distinct colors $0, 1, 2$ (colors 1, 2, 3) under
`partitionColoring n`. -/
theorem partitionColoring_outer_vertices (n : ℕ) :
    partitionColoring n (.grid ⟨0, by omega⟩ ⟨0, by omega⟩) = 0 ∧
    partitionColoring n (.grid ⟨0, by omega⟩ ⟨3 * n + 1, by omega⟩) = 1 ∧
    partitionColoring n .apex = 2 := by
  refine ⟨?_, ?_, rfl⟩
  · apply Fin.ext
    change (0 + 2 * 0) % 3 = 0
    decide
  · apply Fin.ext
    change (3 * n + 1 + 2 * 0) % 3 = 1
    omega

/-- Lemma 2.2: If $d = 3n + 1$, the graph of the partition has chromatic number $3$. -/
theorem partitionGraph_chromaticNumber (n : ℕ) :
    (partitionGraph (Nat.succ_le_succ (Nat.zero_le (3 * n)))).chromaticNumber = 3 := by
  set d := 3 * n + 1
  have hd : 1 ≤ d := by omega
  let G := partitionGraph hd
  have hle : G.chromaticNumber ≤ 3 :=
    (partitionColoring n).colorable.chromaticNumber_le
  have hge : (3 : ℕ∞) ≤ G.chromaticNumber := by
    let f : Fin 3 → PartitionVertex d := (PartitionSubtriangle.topLeft).vertices hd
    have hcard : 3 ≤ Nat.card (Fin 3) := by simp
    refine SimpleGraph.le_chromaticNumber_of_pairwise_adj hcard f ?_
    intro a b hab
    refine ⟨?_, .topLeft, a, b, rfl, rfl⟩
    fin_cases a <;> fin_cases b <;>
      simp_all [f, PartitionSubtriangle.vertices, Fin.ext_iff]
  exact le_antisymm hle hge

/-- Intended-domain verification on Figure 1 ($d = 4$, i.e., $n = 1$):
$21$ vertices, $27$ subtriangles, and chromatic number $3$. -/
theorem figure1_d4_verification :
    Fintype.card (PartitionVertex 4) = 21 ∧
    Fintype.card (PartitionSubtriangle 4) = 27 ∧
    (partitionGraph (Nat.succ_le_succ (Nat.zero_le (3 * 1)))).chromaticNumber = 3 := by
  refine ⟨?_, ?_, partitionGraph_chromaticNumber 1⟩
  · rw [card_partitionVertex]
    decide
  · rw [card_partitionSubtriangle (by omega)]
    decide

/-- Intended-domain covering verification on Figure 1 ($d = 4$): the $27$ subtriangles of
`PartitionSubtriangle 4` cover `T.domain`. -/
theorem figure1_d4_cover (T : Triangle2) :
    T.domain = ⋃ s : PartitionSubtriangle 4,
      convexHull ℝ (Set.range fun j : Fin 3 => (s.vertices (by omega) j).point T 4) :=
  PartitionSubtriangle.cover_domain T (by omega : 2 ≤ 4)

end

end Papers.arxiv_2210_06435
