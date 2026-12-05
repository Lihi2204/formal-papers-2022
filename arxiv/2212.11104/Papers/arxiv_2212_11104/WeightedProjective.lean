module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fiammetta Battaglia, Elisa Prato,
   "Generalized Laurent monomials in nonrational toric geometry", arXiv:2212.11104,
   https://arxiv.org/abs/2212.11104, DOI: https://doi.org/10.1090/conm/794/15927. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_11104.CanonicalAtlas
public import Papers.arxiv_2212_11104.HRepPolytope

import Mathlib.Analysis.Convex.Combination
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Generalized Weighted Projective Space `ℂP²_{(1, 1, a)}`

Section 3.2 of Battaglia–Prato (`arXiv:2212.11104`): for any positive real number `a > 0`, the
right triangle `T_a` with vertices `(0, 0)`, `(a, 0)`, `(0, 1)` is rational with respect to
`ℤ (1, 0) + ℤ (0, a)`, yet admits the nonrational choice of inward facet normals `X_1 = (1, 0)`,
`X_2 = (-1, -a)`, `X_3 = (0, 1)` spanning the quasilattice `Q_a = ℤ × (ℤ + a ℤ) ⊇ ℤ²`.

## Main declarations

- `Papers.arxiv_2212_11104.triangleVerts`, `triangleRays`, `triangleBounds`, `rightTriangle`,
  `rightTriangle_eq_convexHull`, `isPolytope_rightTriangle`, `interior_nonempty_rightTriangle`,
  `isSimplePolytope_rightTriangle`, `triangleRationalLattice`, `isRationalPolytope_rightTriangle`.
- `Papers.arxiv_2212_11104.weightedQuasilattice`, `mem_weightedQuasilattice_iff`,
  `stdLattice_le_weightedQuasilattice`, `isQuasilattice_weightedQuasilattice`,
  `weightedProjectiveTriple`, `GeneralizedWeightedProjective`.
- `Papers.arxiv_2212_11104.sigma13`, `sigma23`, `sigma12`,
  `mem_maximalCones_weightedProjectiveTriple_iff`, `card_maximalCones_weightedProjectiveTriple`,
  `openFanSet_weightedProjectiveTriple`, `mem_complexKernel_weightedProjectiveTriple_iff`,
  `weightedPeriodSubgroup`, `weightedQuasitorusEquiv`.
- `Papers.arxiv_2212_11104.fixedPoint_sigma23`, `fixedPoint_sigma13`, `fixedPoint_sigma12`,
  `indexEquiv23`, `indexEquiv13`, `mem_localConeGroup_sigma23_iff`,
  `mem_localConeGroup_sigma13_iff`, `chartDomain_sigma23`, `chartDomain_sigma13`,
  `chartMap_sigma23`, `chartMap_sigma13`, `chartTransition_sigma23_sigma13`,
  `chartTransition_sigma23_sigma13_chosenLog`.

## Source correspondence

Compiled source: `laurent.tex` (`arXiv:2212.11104`),
Section 3.2 (lines 677–736, Figure 1 / `triangle.pdf` and `trianglefan.pdf`).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2212_11104

open Convex Convex.PolyhedralFan
open scoped InnerProductSpace

/-! ### 1. The Right Triangle `T_a` and Its Rationality -/

section RightTriangle

/-- Vertices `(0, 0)`, `(a, 0)`, `(0, 1)` of the right triangle `T_a ⊂ ℝ²`. -/
noncomputable def triangleVerts (a : ℝ) : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![a, 0], WithLp.toLp 2 ![0, 1]]

/-- Definitional unfolding of `triangleVerts`. -/
theorem triangleVerts_def (a : ℝ) :
    triangleVerts a = ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![a, 0], WithLp.toLp 2 ![0, 1]] := by
  rfl

/-- Vertex `0` of `T_a` is `(0, 0)`. -/
@[simp]
theorem triangleVerts_zero (a : ℝ) : triangleVerts a 0 = WithLp.toLp 2 ![0, 0] := by rfl

/-- Vertex `1` of `T_a` is `(a, 0)`. -/
@[simp]
theorem triangleVerts_one (a : ℝ) : triangleVerts a 1 = WithLp.toLp 2 ![a, 0] := by rfl

/-- Vertex `2` of `T_a` is `(0, 1)`. -/
@[simp]
theorem triangleVerts_two (a : ℝ) : triangleVerts a 2 = WithLp.toLp 2 ![0, 1] := by rfl

/-- Chosen inward facet normals `X_1 = (1, 0)`, `X_2 = (-1, -a)`, `X_3 = (0, 1)` of `T_a`. -/
noncomputable def triangleRays (a : ℝ) : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![-1, -a], WithLp.toLp 2 ![0, 1]]

/-- Definitional unfolding of `triangleRays`. -/
theorem triangleRays_def (a : ℝ) :
    triangleRays a = ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![-1, -a], WithLp.toLp 2 ![0, 1]] := by
  rfl

/-- Ray generator `X_1 = (1, 0)`. -/
@[simp]
theorem triangleRays_zero (a : ℝ) : triangleRays a 0 = WithLp.toLp 2 ![1, 0] := by rfl

/-- Ray generator `X_2 = (-1, -a)`. -/
@[simp]
theorem triangleRays_one (a : ℝ) : triangleRays a 1 = WithLp.toLp 2 ![-1, -a] := by rfl

/-- Ray generator `X_3 = (0, 1)`. -/
@[simp]
theorem triangleRays_two (a : ℝ) : triangleRays a 2 = WithLp.toLp 2 ![0, 1] := by rfl

/-- Half-space lower bounds `b = (0, -a, 0)` for the H-representation of `T_a`. -/
def triangleBounds (a : ℝ) : Fin 3 → ℝ :=
  ![0, -a, 0]

/-- Definitional unfolding of `triangleBounds`. -/
theorem triangleBounds_def (a : ℝ) : triangleBounds a = ![0, -a, 0] := by rfl

/-- Lower bound `b_0 = 0`. -/
@[simp]
theorem triangleBounds_zero (a : ℝ) : triangleBounds a 0 = 0 := by rfl

/-- Lower bound `b_1 = -a`. -/
@[simp]
theorem triangleBounds_one (a : ℝ) : triangleBounds a 1 = -a := by rfl

/-- Lower bound `b_2 = 0`. -/
@[simp]
theorem triangleBounds_two (a : ℝ) : triangleBounds a 2 = 0 := by rfl

/-- The right triangle `T_a = {x ∈ ℝ² | 0 ≤ x_0, x_0 + a x_1 ≤ a, 0 ≤ x_1}`. -/
def rightTriangle (a : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | ∀ j : Fin 3, triangleBounds a j ≤ ⟪x, triangleRays a j⟫_ℝ}

/-- Definitional unfolding of `rightTriangle`. -/
theorem rightTriangle_def (a : ℝ) :
    rightTriangle a = {x | ∀ j : Fin 3, triangleBounds a j ≤ ⟪x, triangleRays a j⟫_ℝ} := by rfl

/-- Membership in `rightTriangle a`. -/
@[simp]
theorem mem_rightTriangle_iff (a : ℝ) {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ rightTriangle a ↔ ∀ j : Fin 3, triangleBounds a j ≤ ⟪x, triangleRays a j⟫_ℝ := by rfl

private theorem inner_triangleRays_zero (a : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, triangleRays a 0⟫_ℝ = x 0 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two]

private theorem inner_triangleRays_one (a : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, triangleRays a 1⟫_ℝ = -x 0 - a * x 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two]
  ring

private theorem inner_triangleRays_two (a : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, triangleRays a 2⟫_ℝ = x 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two]

/-- Coordinate inequalities characterizing `rightTriangle a`. -/
theorem mem_rightTriangle_coords_iff (a : ℝ) {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ rightTriangle a ↔ 0 ≤ x 0 ∧ x 0 + a * x 1 ≤ a ∧ 0 ≤ x 1 := by
  rw [mem_rightTriangle_iff]
  constructor
  · intro h
    have h0 := h 0; rw [inner_triangleRays_zero, triangleBounds_zero] at h0
    have h1 := h 1; rw [inner_triangleRays_one, triangleBounds_one] at h1
    have h2 := h 2; rw [inner_triangleRays_two, triangleBounds_two] at h2
    exact ⟨h0, by linarith, h2⟩
  · rintro ⟨h0, h1, h2⟩ j
    match j with
    | 0 => rw [inner_triangleRays_zero, triangleBounds_zero]; exact h0
    | 1 => rw [inner_triangleRays_one, triangleBounds_one]; linarith
    | 2 => rw [inner_triangleRays_two, triangleBounds_two]; exact h2

/-- The H-representation `rightTriangle a` coincides with the convex hull of its three vertices
`(0, 0)`, `(a, 0)`, `(0, 1)` for every `a > 0`. -/
theorem rightTriangle_eq_convexHull {a : ℝ} (ha : 0 < a) :
    rightTriangle a = convexHull ℝ (Set.range (triangleVerts a)) := by
  refine Set.Subset.antisymm ?_ ?_
  · intro x hx
    rw [mem_rightTriangle_coords_iff] at hx
    rcases hx with ⟨hx0, hx1, hx2⟩
    let w : Fin 3 → ℝ := ![1 - x 0 / a - x 1, x 0 / a, x 1]
    have hw_nn : ∀ i ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ w i := by
      intro i _
      fin_cases i
      · change 0 ≤ 1 - x 0 / a - x 1
        have hdiv : x 0 / a + x 1 ≤ 1 := by
          rw [div_add' _ _ _ ha.ne', div_le_one ha]
          linarith
        linarith
      · exact div_nonneg hx0 ha.le
      · exact hx2
    have hw_sum : ∑ i : Fin 3, w i = 1 := by
      simp [w, Fin.sum_univ_three]
      ring
    have hcm : (Finset.univ : Finset (Fin 3)).centerMass w (triangleVerts a) ∈
        convexHull ℝ (Set.range (triangleVerts a)) :=
      Finset.centerMass_mem_convexHull _ hw_nn (by rw [hw_sum]; exact zero_lt_one)
        fun i _ ↦ ⟨i, rfl⟩
    have hcm_eq : (Finset.univ : Finset (Fin 3)).centerMass w (triangleVerts a) = x := by
      rw [Finset.centerMass_eq_of_sum_1 _ _ hw_sum]
      ext k
      fin_cases k
      · simp [w, Fin.sum_univ_three, div_mul_cancel₀ _ ha.ne']
      · simp [w, Fin.sum_univ_three]
    rwa [← hcm_eq]
  · refine convexHull_min ?_ ?_
    · rintro _ ⟨i, rfl⟩
      rw [mem_rightTriangle_coords_iff]
      fin_cases i
      · simp [ha.le]
      · simp [ha.le]
      · simp
    · intro x hx y hy c d hc hd hcd
      rw [mem_rightTriangle_iff] at hx hy ⊢
      intro j
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
      have h1 : c * triangleBounds a j ≤ c * ⟪x, triangleRays a j⟫_ℝ :=
        mul_le_mul_of_nonneg_left (hx j) hc
      have h2 : d * triangleBounds a j ≤ d * ⟪y, triangleRays a j⟫_ℝ :=
        mul_le_mul_of_nonneg_left (hy j) hd
      calc triangleBounds a j
          = (c + d) * triangleBounds a j := by rw [hcd, one_mul]
        _ = c * triangleBounds a j + d * triangleBounds a j := add_mul c d _
        _ ≤ c * ⟪x, triangleRays a j⟫_ℝ + d * ⟪y, triangleRays a j⟫_ℝ := add_le_add h1 h2

/-- The right triangle `T_a` is a convex polytope. -/
theorem isPolytope_rightTriangle {a : ℝ} (ha : 0 < a) :
    Convex.IsPolytope (rightTriangle a) :=
  isPolytope_of_eq_convexHull_range (rightTriangle_eq_convexHull ha)

/-- `(a / 3, 1 / 3)` satisfies all three defining inequalities of `T_a` strictly. -/
theorem rightTriangle_exists_strict {a : ℝ} (ha : 0 < a) :
    ∃ x₀ : EuclideanSpace ℝ (Fin 2),
      ∀ j : Fin 3, triangleBounds a j < ⟪x₀, triangleRays a j⟫_ℝ := by
  refine ⟨WithLp.toLp 2 ![a / 3, 1 / 3], fun j ↦ ?_⟩
  match j with
  | 0 => rw [inner_triangleRays_zero, triangleBounds_zero]; simp; linarith
  | 1 => rw [inner_triangleRays_one, triangleBounds_one]; simp; linarith
  | 2 => rw [inner_triangleRays_two, triangleBounds_two]; simp

/-- The right triangle `T_a` has nonempty interior. -/
theorem interior_nonempty_rightTriangle {a : ℝ} (ha : 0 < a) :
    (interior (rightTriangle a)).Nonempty :=
  interior_nonempty_of_strict_ineq (rightTriangle_def a) (rightTriangle_exists_strict ha)

/-- Every facet of `T_a` has a point (its midpoint) where that facet inequality is
uniquely tight. -/
theorem rightTriangle_tight {a : ℝ} (ha : 0 < a) :
    ∀ j : Fin 3, ∃ p ∈ rightTriangle a,
      ⟪p, triangleRays a j⟫_ℝ = triangleBounds a j ∧
        ∀ k ≠ j, triangleBounds a k < ⟪p, triangleRays a k⟫_ℝ := by
  intro j
  match j with
  | 0 =>
    refine ⟨WithLp.toLp 2 ![0, 1 / 2], ?_, ?_, ?_⟩
    · rw [mem_rightTriangle_coords_iff]; simp; linarith
    · rw [inner_triangleRays_zero, triangleBounds_zero]; simp
    · intro k hk
      match k with
      | 0 => exact absurd rfl hk
      | 1 => rw [inner_triangleRays_one, triangleBounds_one]; simp; linarith
      | 2 => rw [inner_triangleRays_two, triangleBounds_two]; simp
  | 1 =>
    refine ⟨WithLp.toLp 2 ![a / 2, 1 / 2], ?_, ?_, ?_⟩
    · rw [mem_rightTriangle_coords_iff]; simp; constructor <;> linarith
    · rw [inner_triangleRays_one, triangleBounds_one]; simp; ring
    · intro k hk
      match k with
      | 0 => rw [inner_triangleRays_zero, triangleBounds_zero]; simp; linarith
      | 1 => exact absurd rfl hk
      | 2 => rw [inner_triangleRays_two, triangleBounds_two]; simp
  | 2 =>
    refine ⟨WithLp.toLp 2 ![a / 2, 0], ?_, ?_, ?_⟩
    · rw [mem_rightTriangle_coords_iff]; simp; constructor <;> linarith
    · rw [inner_triangleRays_two, triangleBounds_two]; simp
    · intro k hk
      match k with
      | 0 => rw [inner_triangleRays_zero, triangleBounds_zero]; simp; linarith
      | 1 => rw [inner_triangleRays_one, triangleBounds_one]; simp; linarith
      | 2 => exact absurd rfl hk

private theorem rightTriangle_tightSet_zero {a : ℝ} (ha : 0 < a) :
    Finset.univ.filter (fun j : Fin 3 ↦
      ⟪triangleVerts a 0, triangleRays a j⟫_ℝ = triangleBounds a j) = {0, 2} := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  match j with
  | 0 => rw [inner_triangleRays_zero]; simp
  | 1 => rw [inner_triangleRays_one]; simp [ha.ne']
  | 2 => rw [inner_triangleRays_two]; simp

private theorem rightTriangle_tightSet_one {a : ℝ} (ha : 0 < a) :
    Finset.univ.filter (fun j : Fin 3 ↦
      ⟪triangleVerts a 1, triangleRays a j⟫_ℝ = triangleBounds a j) = {1, 2} := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  match j with
  | 0 => rw [inner_triangleRays_zero]; simp [ha.ne']
  | 1 => rw [inner_triangleRays_one]; simp
  | 2 => rw [inner_triangleRays_two]; simp

private theorem rightTriangle_tightSet_two {a : ℝ} :
    Finset.univ.filter (fun j : Fin 3 ↦
      ⟪triangleVerts a 2, triangleRays a j⟫_ℝ = triangleBounds a j) = {0, 1} := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  match j with
  | 0 => rw [inner_triangleRays_zero]; simp
  | 1 => rw [inner_triangleRays_one]; simp
  | 2 => rw [inner_triangleRays_two]; simp

/-- At each vertex of `T_a`, exactly two facets meet and their inward normals are linearly
independent. -/
theorem rightTriangle_vert {a : ℝ} (ha : 0 < a) :
    ∀ i : Fin 3,
      let I := Finset.univ.filter (fun j : Fin 3 ↦
        ⟪triangleVerts a i, triangleRays a j⟫_ℝ = triangleBounds a j)
      I.card = 2 ∧ LinearIndependent ℝ (fun j : I ↦ triangleRays a j.1) := by
  intro i
  match i with
  | 0 =>
    dsimp only
    rw [rightTriangle_tightSet_zero ha]
    refine ⟨by decide, Fintype.linearIndependent_iff.mpr fun c hc j ↦ ?_⟩
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hc
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hc
    have hsum : ∀ k : Fin 2, (∑ x : ({0, 2} : Finset (Fin 3)), c x • triangleRays a x.1) k =
        c ⟨0, by decide⟩ * (triangleRays a 0) k + c ⟨2, by decide⟩ * (triangleRays a 2) k := by
      intro k
      have huniv : (Finset.univ : Finset ({0, 2} : Finset (Fin 3))) =
          {⟨0, by decide⟩, ⟨2, by decide⟩} := by decide
      rw [huniv, Finset.sum_pair (by decide)]
      simp
    rw [hsum 0] at h0
    rw [hsum 1] at h1
    simp only [triangleRays_zero, triangleRays_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      PiLp.toLp_apply, PiLp.zero_apply, mul_one, mul_zero, add_zero, zero_add] at h0 h1
    rcases j with ⟨j, hj⟩
    fin_cases j
    · exact h0
    · exact absurd hj (by decide)
    · exact h1
  | 1 =>
    dsimp only
    rw [rightTriangle_tightSet_one ha]
    refine ⟨by decide, Fintype.linearIndependent_iff.mpr fun c hc j ↦ ?_⟩
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hc
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hc
    have hsum : ∀ k : Fin 2, (∑ x : ({1, 2} : Finset (Fin 3)), c x • triangleRays a x.1) k =
        c ⟨1, by decide⟩ * (triangleRays a 1) k + c ⟨2, by decide⟩ * (triangleRays a 2) k := by
      intro k
      have huniv : (Finset.univ : Finset ({1, 2} : Finset (Fin 3))) =
          {⟨1, by decide⟩, ⟨2, by decide⟩} := by decide
      rw [huniv, Finset.sum_pair (by decide)]
      simp
    rw [hsum 0] at h0
    rw [hsum 1] at h1
    simp only [triangleRays_one, triangleRays_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      PiLp.toLp_apply, PiLp.zero_apply, mul_neg, mul_one, mul_zero, add_zero] at h0 h1
    have hc1 : c ⟨1, by decide⟩ = 0 := by linarith
    have hc2 : c ⟨2, by decide⟩ = 0 := by rw [hc1, zero_mul, neg_zero, zero_add] at h1; exact h1
    rcases j with ⟨j, hj⟩
    fin_cases j
    · exact absurd hj (by decide)
    · exact hc1
    · exact hc2
  | 2 =>
    dsimp only
    rw [rightTriangle_tightSet_two]
    refine ⟨by decide, Fintype.linearIndependent_iff.mpr fun c hc j ↦ ?_⟩
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hc
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hc
    have hsum : ∀ k : Fin 2, (∑ x : ({0, 1} : Finset (Fin 3)), c x • triangleRays a x.1) k =
        c ⟨0, by decide⟩ * (triangleRays a 0) k + c ⟨1, by decide⟩ * (triangleRays a 1) k := by
      intro k
      have huniv : (Finset.univ : Finset ({0, 1} : Finset (Fin 3))) =
          {⟨0, by decide⟩, ⟨1, by decide⟩} := by decide
      rw [huniv, Finset.sum_pair (by decide)]
      simp
    rw [hsum 0] at h0
    rw [hsum 1] at h1
    simp only [triangleRays_zero, triangleRays_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      PiLp.toLp_apply, PiLp.zero_apply, mul_neg, mul_one, mul_zero, zero_add] at h0 h1
    have hc1 : c ⟨1, by decide⟩ = 0 := by
      have hmul : c ⟨1, by decide⟩ * a = 0 := by linarith
      exact (mul_eq_zero.mp hmul).resolve_right ha.ne'
    have hc0 : c ⟨0, by decide⟩ = 0 := by linarith
    rcases j with ⟨j, hj⟩
    fin_cases j
    · exact hc0
    · exact hc1
    · exact absurd hj (by decide)

/-- The right triangle `T_a` is a simple polytope. -/
theorem isSimplePolytope_rightTriangle {a : ℝ} (ha : 0 < a) :
    Convex.IsSimplePolytope (rightTriangle a) :=
  isSimplePolytope_of_hrep (rightTriangle_eq_convexHull ha) (rightTriangle_def a)
    (rightTriangle_exists_strict ha) (rightTriangle_tight ha) (rightTriangle_vert ha)

/-- The lattice `L_a = ℤ (1, 0) + ℤ (0, a)` with respect to which `T_a` is rational. -/
noncomputable def triangleRationalLattice (a : ℝ) : Submodule ℤ (EuclideanSpace ℝ (Fin 2)) :=
  Submodule.span ℤ ({WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, a]} : Set (EuclideanSpace ℝ (Fin 2)))

/-- Definitional unfolding of `triangleRationalLattice`. -/
theorem triangleRationalLattice_def (a : ℝ) :
    triangleRationalLattice a =
      Submodule.span ℤ
        ({WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, a]} : Set (EuclideanSpace ℝ (Fin 2))) := by rfl

private noncomputable def triangleRationalBasis {a : ℝ} (ha : 0 < a) :
    Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
  Module.Basis.mk
    (v := ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, a]])
    (Fintype.linearIndependent_iff.mpr fun c hc i ↦ by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hc
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hc
      simp only [Fin.sum_univ_two, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.zero_apply,
        mul_one, mul_zero, add_zero, zero_add] at h0 h1
      fin_cases i
      · exact h0
      · exact (mul_eq_zero.mp h1).resolve_right ha.ne')
    (by
      intro x _
      have hx : x = x 0 • WithLp.toLp 2 ![1, 0] + (x 1 / a) • WithLp.toLp 2 ![0, a] := by
        ext k
        fin_cases k
        · simp
        · simp [div_mul_cancel₀ _ ha.ne']
      rw [hx]
      refine Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))

private theorem triangleRationalLattice_eq_span_basis {a : ℝ} (ha : 0 < a) :
    triangleRationalLattice a = Submodule.span ℤ (Set.range (triangleRationalBasis ha)) := by
  rw [triangleRationalLattice_def]
  congr 1
  ext v
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, triangleRationalBasis,
    Module.Basis.coe_mk]
  constructor
  · rintro (rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  · rintro ⟨i, rfl⟩
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr rfl

/-- The right triangle `T_a` is rational with respect to the lattice spanned by `(1, 0)` and
`(0, a)`. -/
theorem isRationalPolytope_rightTriangle {a : ℝ} (ha : 0 < a) :
    IsRationalPolytope (isPolytope_rightTriangle ha) (interior_nonempty_rightTriangle ha) := by
  rw [isRationalPolytope_iff, isRationalFan_iff]
  let B := triangleRationalBasis ha
  have hB0 : B 0 = WithLp.toLp 2 ![1, 0] := by simp [B, triangleRationalBasis]
  have hB1 : B 1 = WithLp.toLp 2 ![0, a] := by simp [B, triangleRationalBasis]
  refine ⟨Submodule.span ℤ (Set.range B), inferInstance, inferInstance, ?_⟩
  have hSimp := inwardNormalFan_isSimplicial_of_hrep (rightTriangle_eq_convexHull ha)
    (rightTriangle_def a) (rightTriangle_exists_strict ha) (rightTriangle_tight ha)
    (rightTriangle_vert ha)
  have hRay := inwardNormalFan_hasRayGenerators_of_hrep (rightTriangle_eq_convexHull ha)
    (rightTriangle_def a) (rightTriangle_exists_strict ha) (rightTriangle_tight ha)
    (rightTriangle_vert ha)
  intro ρ hρ
  rw [generatingRays_eq_range hSimp hRay] at hρ
  obtain ⟨j, rfl⟩ := hρ
  fin_cases j
  · refine ⟨triangleRays a 0, ?_, PointedCone.subset_hull rfl, fun h ↦ by
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h⟩
    rw [triangleRays_zero, ← hB0]
    exact Submodule.subset_span ⟨0, rfl⟩
  · refine ⟨triangleRays a 1, ?_, PointedCone.subset_hull rfl, fun h ↦ by
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h⟩
    have hX1 : triangleRays a 1 = -B 0 - B 1 := by
      ext k; fin_cases k <;> simp [hB0, hB1]
    rw [hX1]
    exact Submodule.sub_mem _ (Submodule.neg_mem _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.subset_span ⟨1, rfl⟩)
  · refine ⟨a • triangleRays a 2, ?_, ?_, fun h ↦ by
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
      exact ha.ne' (by simpa using h1)⟩
    · have hX2 : a • triangleRays a 2 = B 1 := by
        ext k; fin_cases k <;> simp [hB1]
      rw [hX2]
      exact Submodule.subset_span ⟨1, rfl⟩
    · rw [PointedCone.mem_hull_singleton]
      exact ⟨a, ha.le, rfl⟩

end RightTriangle

/-! ### 2. Quasilattice `ℤ × (ℤ + a ℤ)` and Fundamental Triple -/

section QuasilatticeAndTriple

/-- The quasilattice `Q_a = span_ℤ {X_1, X_2, X_3} = ℤ × (ℤ + a ℤ) ⊆ ℝ²`. -/
noncomputable def weightedQuasilattice (a : ℝ) : Submodule ℤ (EuclideanSpace ℝ (Fin 2)) :=
  Submodule.span ℤ (Set.range (triangleRays a))

/-- Definitional unfolding of `weightedQuasilattice`. -/
theorem weightedQuasilattice_def (a : ℝ) :
    weightedQuasilattice a = Submodule.span ℤ (Set.range (triangleRays a)) := by rfl

/-- Exact identification `Q_a = ℤ × (ℤ + a ℤ)`. -/
theorem mem_weightedQuasilattice_iff (a : ℝ) {v : EuclideanSpace ℝ (Fin 2)} :
    v ∈ weightedQuasilattice a ↔ (∃ m : ℤ, v 0 = m) ∧ (∃ k h : ℤ, v 1 = k + h * a) := by
  rw [weightedQuasilattice_def, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨⟨c 0 - c 1, ?_⟩, ⟨c 2, -c 1, ?_⟩⟩
    · simp [Fin.sum_univ_three]
      ring
    · simp [Fin.sum_univ_three]
      ring
  · rintro ⟨⟨m, hm⟩, ⟨k, h, hkh⟩⟩
    refine ⟨![m - h, -h, k], ?_⟩
    ext i
    fin_cases i
    · simp [Fin.sum_univ_three, hm]
    · simp [Fin.sum_univ_three, hkh]
      ring

/-- Every integer vector in `ℤ²` belongs to `Q_a = ℤ × (ℤ + a ℤ)`. -/
theorem mem_weightedQuasilattice_of_int (a : ℝ) {v : EuclideanSpace ℝ (Fin 2)}
    (hv : ∀ i : Fin 2, ∃ m : ℤ, v i = m) : v ∈ weightedQuasilattice a := by
  rw [mem_weightedQuasilattice_iff]
  obtain ⟨k, hk⟩ := hv 1
  exact ⟨hv 0, ⟨k, 0, by simp [hk]⟩⟩

/-- Inclusion `ℤ² ⊆ ℤ × (ℤ + a ℤ)`. -/
theorem stdLattice_le_weightedQuasilattice (a : ℝ) :
    Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin 2) ℝ)) ≤ weightedQuasilattice a := by
  rw [Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  refine mem_weightedQuasilattice_of_int a fun j ↦ ?_
  fin_cases i <;> fin_cases j
  · exact ⟨1, by simp⟩
  · exact ⟨0, by simp⟩
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩

/-- `Q_a = ℤ × (ℤ + a ℤ)` is a quasilattice in `ℝ²`. -/
theorem isQuasilattice_weightedQuasilattice (a : ℝ) :
    IsQuasilattice (weightedQuasilattice a) := by
  rw [isQuasilattice_iff]
  refine ⟨?_, top_unique fun x _ ↦ ?_⟩
  · rw [weightedQuasilattice_def]
    exact Submodule.fg_span (Set.finite_range _)
  · have hx : x = x 0 • triangleRays a 0 + x 1 • triangleRays a 2 := by
      ext k; fin_cases k <;> simp
    rw [hx]
    refine Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (Submodule.subset_span ⟨0, rfl⟩)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Submodule.subset_span ⟨2, rfl⟩)))

private theorem triangleRays_mem_weightedQuasilattice (a : ℝ) (j : Fin 3) :
    triangleRays a j ∈ weightedQuasilattice a :=
  Submodule.subset_span ⟨j, rfl⟩

/-- The fundamental triple `(Σ_{T_a}, ℤ × (ℤ + a ℤ), {X_1, X_2, X_3})` defining
`ℂP²_{(1, 1, a)}`. -/
noncomputable def weightedProjectiveTriple (a : ℝ) (ha : 0 < a) : FundamentalTriple 2 3 :=
  fundamentalTripleOfHRep (rightTriangle_eq_convexHull ha) (rightTriangle_def a)
    (rightTriangle_exists_strict ha) (rightTriangle_tight ha) (rightTriangle_vert ha)
    (weightedQuasilattice a) (isQuasilattice_weightedQuasilattice a)
    (triangleRays_mem_weightedQuasilattice a)

/-- The fan of `weightedProjectiveTriple a ha` is the inward normal fan of `T_a`. -/
@[simp]
theorem weightedProjectiveTriple_fan {a : ℝ} (ha : 0 < a) :
    (weightedProjectiveTriple a ha).fan =
      inwardNormalFan (isPolytope_rightTriangle ha) (interior_nonempty_rightTriangle ha) :=
  fundamentalTripleOfHRep_fan ..

/-- The quasilattice of `weightedProjectiveTriple a ha` is `weightedQuasilattice a`. -/
@[simp]
theorem weightedProjectiveTriple_quasilattice {a : ℝ} (ha : 0 < a) :
    (weightedProjectiveTriple a ha).quasilattice = weightedQuasilattice a :=
  fundamentalTripleOfHRep_quasilattice ..

/-- The ray generators of `weightedProjectiveTriple a ha` are `triangleRays a`. -/
@[simp]
theorem weightedProjectiveTriple_rays {a : ℝ} (ha : 0 < a) :
    (weightedProjectiveTriple a ha).rays = triangleRays a :=
  fundamentalTripleOfHRep_rays ..

/-- The right triangle `T_a` is quasirational with respect to `Q_a = ℤ × (ℤ + a ℤ)`. -/
theorem isQuasirationalPolytope_rightTriangle {a : ℝ} (ha : 0 < a) :
    IsQuasirationalPolytope (isPolytope_rightTriangle ha) (interior_nonempty_rightTriangle ha)
      (weightedQuasilattice a) :=
  fundamentalTripleOfHRep_isQuasirationalPolytope (rightTriangle_eq_convexHull ha)
    (rightTriangle_def a) (rightTriangle_exists_strict ha) (rightTriangle_tight ha)
    (rightTriangle_vert ha) (weightedQuasilattice a) (isQuasilattice_weightedQuasilattice a)
    (triangleRays_mem_weightedQuasilattice a)

/-- The **generalized weighted projective space** `ℂP²_{(1, 1, a)}`. -/
abbrev GeneralizedWeightedProjective (a : ℝ) (ha : 0 < a) : Type :=
  ToricQuasifold (weightedProjectiveTriple a ha)

end QuasilatticeAndTriple

/-! ### 3. Maximal Cones, `U_Σ`, `N_ℂ`, Quasitorus Splitting, and Fixed Points -/

section GlobalStructure

private theorem triangleVerts_mem_rightTriangle {a : ℝ} (ha : 0 < a) (i : Fin 3) :
    {triangleVerts a i} ⊆ rightTriangle a :=
  Set.singleton_subset_iff.mpr
    ((rightTriangle_eq_convexHull ha).symm ▸ subset_convexHull ℝ (Set.range (triangleVerts a))
      ⟨i, rfl⟩)

/-- Maximal cone `σ_{13}` at vertex `(0, 0)`, spanned by `X_1 = (1, 0)` and `X_3 = (0, 1)`. -/
noncomputable def sigma13 (a : ℝ) (ha : 0 < a) : PointedCone ℝ (EuclideanSpace ℝ (Fin 2)) :=
  inwardNormalPointedCone (rightTriangle a) {triangleVerts a 0}
    (triangleVerts_mem_rightTriangle ha 0)

/-- Maximal cone `σ_{23}` at vertex `(a, 0)`, spanned by `X_2 = (-1, -a)` and `X_3 = (0, 1)`. -/
noncomputable def sigma23 (a : ℝ) (ha : 0 < a) : PointedCone ℝ (EuclideanSpace ℝ (Fin 2)) :=
  inwardNormalPointedCone (rightTriangle a) {triangleVerts a 1}
    (triangleVerts_mem_rightTriangle ha 1)

/-- Maximal cone `σ_{12}` at vertex `(0, 1)`, spanned by `X_1 = (1, 0)` and `X_2 = (-1, -a)`. -/
noncomputable def sigma12 (a : ℝ) (ha : 0 < a) : PointedCone ℝ (EuclideanSpace ℝ (Fin 2)) :=
  inwardNormalPointedCone (rightTriangle a) {triangleVerts a 2}
    (triangleVerts_mem_rightTriangle ha 2)

/-- `σ_{13}` is a maximal cone of `Σ_{T_a}`. -/
theorem sigma13_mem_maximalCones {a : ℝ} (ha : 0 < a) :
    sigma13 a ha ∈ maximalCones (weightedProjectiveTriple a ha).fan :=
  (fundamentalTripleOfHRep_mem_maximalCones_iff (rightTriangle_eq_convexHull ha)
    (rightTriangle_def a) (rightTriangle_exists_strict ha) (rightTriangle_tight ha)
    (rightTriangle_vert ha) (weightedQuasilattice a) (isQuasilattice_weightedQuasilattice a)
    (triangleRays_mem_weightedQuasilattice a)).mpr ⟨0, rfl⟩

/-- `σ_{23}` is a maximal cone of `Σ_{T_a}`. -/
theorem sigma23_mem_maximalCones {a : ℝ} (ha : 0 < a) :
    sigma23 a ha ∈ maximalCones (weightedProjectiveTriple a ha).fan :=
  (fundamentalTripleOfHRep_mem_maximalCones_iff (rightTriangle_eq_convexHull ha)
    (rightTriangle_def a) (rightTriangle_exists_strict ha) (rightTriangle_tight ha)
    (rightTriangle_vert ha) (weightedQuasilattice a) (isQuasilattice_weightedQuasilattice a)
    (triangleRays_mem_weightedQuasilattice a)).mpr ⟨1, rfl⟩

/-- `σ_{12}` is a maximal cone of `Σ_{T_a}`. -/
theorem sigma12_mem_maximalCones {a : ℝ} (ha : 0 < a) :
    sigma12 a ha ∈ maximalCones (weightedProjectiveTriple a ha).fan :=
  (fundamentalTripleOfHRep_mem_maximalCones_iff (rightTriangle_eq_convexHull ha)
    (rightTriangle_def a) (rightTriangle_exists_strict ha) (rightTriangle_tight ha)
    (rightTriangle_vert ha) (weightedQuasilattice a) (isQuasilattice_weightedQuasilattice a)
    (triangleRays_mem_weightedQuasilattice a)).mpr ⟨2, rfl⟩

/-- The maximal cones of `Σ_{T_a}` are precisely `σ_{13}`, `σ_{23}`, and `σ_{12}`. -/
theorem mem_maximalCones_weightedProjectiveTriple_iff {a : ℝ} (ha : 0 < a)
    {σ : PointedCone ℝ (EuclideanSpace ℝ (Fin 2))} :
    σ ∈ maximalCones (weightedProjectiveTriple a ha).fan ↔
      σ = sigma13 a ha ∨ σ = sigma23 a ha ∨ σ = sigma12 a ha := by
  rw [weightedProjectiveTriple, fundamentalTripleOfHRep_mem_maximalCones_iff]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩

/-- Active ray indices of `σ_{13}` are `{0, 2}` (`X_1, X_3`). -/
@[simp]
theorem indexSet_sigma13 {a : ℝ} (ha : 0 < a) :
    (weightedProjectiveTriple a ha).indexSet (sigma13 a ha) = {0, 2} := by
  rw [weightedProjectiveTriple, sigma13, fundamentalTripleOfHRep_indexSet_vertex]
  exact rightTriangle_tightSet_zero ha

/-- Active ray indices of `σ_{23}` are `{1, 2}` (`X_2, X_3`). -/
@[simp]
theorem indexSet_sigma23 {a : ℝ} (ha : 0 < a) :
    (weightedProjectiveTriple a ha).indexSet (sigma23 a ha) = {1, 2} := by
  rw [weightedProjectiveTriple, sigma23, fundamentalTripleOfHRep_indexSet_vertex]
  exact rightTriangle_tightSet_one ha

/-- Active ray indices of `σ_{12}` are `{0, 1}` (`X_1, X_2`). -/
@[simp]
theorem indexSet_sigma12 {a : ℝ} (ha : 0 < a) :
    (weightedProjectiveTriple a ha).indexSet (sigma12 a ha) = {0, 1} := by
  rw [weightedProjectiveTriple, sigma12, fundamentalTripleOfHRep_indexSet_vertex]
  exact rightTriangle_tightSet_two

/-- `σ_{13} ≠ σ_{23}`. -/
theorem sigma13_ne_sigma23 {a : ℝ} (ha : 0 < a) : sigma13 a ha ≠ sigma23 a ha := by
  intro h
  have hidx := congrArg (weightedProjectiveTriple a ha).indexSet h
  rw [indexSet_sigma13 ha, indexSet_sigma23 ha] at hidx
  exact absurd hidx (by decide)

/-- `σ_{13} ≠ σ_{12}`. -/
theorem sigma13_ne_sigma12 {a : ℝ} (ha : 0 < a) : sigma13 a ha ≠ sigma12 a ha := by
  intro h
  have hidx := congrArg (weightedProjectiveTriple a ha).indexSet h
  rw [indexSet_sigma13 ha, indexSet_sigma12 ha] at hidx
  exact absurd hidx (by decide)

/-- `σ_{23} ≠ σ_{12}`. -/
theorem sigma23_ne_sigma12 {a : ℝ} (ha : 0 < a) : sigma23 a ha ≠ sigma12 a ha := by
  intro h
  have hidx := congrArg (weightedProjectiveTriple a ha).indexSet h
  rw [indexSet_sigma23 ha, indexSet_sigma12 ha] at hidx
  exact absurd hidx (by decide)

/-- The canonical atlas of `ℂP²_{(1, 1, a)}` has exactly 3 charts (corresponding to its 3 maximal
cones). -/
theorem card_maximalCones_weightedProjectiveTriple {a : ℝ} (ha : 0 < a) :
    Nat.card (maximalCones (weightedProjectiveTriple a ha).fan) = 3 := by
  let f : Fin 3 → maximalCones (weightedProjectiveTriple a ha).fan :=
    ![⟨sigma13 a ha, sigma13_mem_maximalCones ha⟩,
      ⟨sigma23 a ha, sigma23_mem_maximalCones ha⟩,
      ⟨sigma12 a ha, sigma12_mem_maximalCones ha⟩]
  have hbij : Function.Bijective f := by
    refine ⟨fun i j hij ↦ ?_, fun ⟨σ, hσ⟩ ↦ ?_⟩
    · fin_cases i <;> fin_cases j
      · rfl
      · exact absurd (congrArg Subtype.val hij) (sigma13_ne_sigma23 ha)
      · exact absurd (congrArg Subtype.val hij) (sigma13_ne_sigma12 ha)
      · exact absurd (congrArg Subtype.val hij).symm (sigma13_ne_sigma23 ha)
      · rfl
      · exact absurd (congrArg Subtype.val hij) (sigma23_ne_sigma12 ha)
      · exact absurd (congrArg Subtype.val hij).symm (sigma13_ne_sigma12 ha)
      · exact absurd (congrArg Subtype.val hij).symm (sigma23_ne_sigma12 ha)
      · rfl
    · rcases (mem_maximalCones_weightedProjectiveTriple_iff ha).mp hσ with rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Explicit open fan set: `U_Σ = ℂ³ \ {0}`. -/
theorem openFanSet_weightedProjectiveTriple {a : ℝ} (ha : 0 < a) :
    (weightedProjectiveTriple a ha).openFanSet = {z : Fin 3 → ℂ | z ≠ 0} := by
  ext z
  rw [FundamentalTriple.mem_openFanSet_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨σ, hσ, hzσ⟩ hz0
    rw [FundamentalTriple.mem_openConeSet_iff] at hzσ
    rcases (mem_maximalCones_weightedProjectiveTriple_iff ha).mp hσ with rfl | rfl | rfl
    · exact hzσ 1 (by rw [indexSet_sigma13 ha]; decide) (by simp [hz0])
    · exact hzσ 0 (by rw [indexSet_sigma23 ha]; decide) (by simp [hz0])
    · exact hzσ 2 (by rw [indexSet_sigma12 ha]; decide) (by simp [hz0])
  · intro hz
    have hex : ∃ j : Fin 3, z j ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hz (funext hall)
    obtain ⟨j, hj⟩ := hex
    fin_cases j
    · refine ⟨sigma23 a ha, sigma23_mem_maximalCones ha, ?_⟩
      rw [FundamentalTriple.mem_openConeSet_iff, indexSet_sigma23 ha]
      intro k hk
      fin_cases k
      · exact hj
      · exact absurd (by decide : (1 : Fin 3) ∈ ({1, 2} : Finset (Fin 3))) hk
      · exact absurd (by decide : (2 : Fin 3) ∈ ({1, 2} : Finset (Fin 3))) hk
    · refine ⟨sigma13 a ha, sigma13_mem_maximalCones ha, ?_⟩
      rw [FundamentalTriple.mem_openConeSet_iff, indexSet_sigma13 ha]
      intro k hk
      fin_cases k
      · exact absurd (by decide : (0 : Fin 3) ∈ ({0, 2} : Finset (Fin 3))) hk
      · exact hj
      · exact absurd (by decide : (2 : Fin 3) ∈ ({0, 2} : Finset (Fin 3))) hk
    · refine ⟨sigma12 a ha, sigma12_mem_maximalCones ha, ?_⟩
      rw [FundamentalTriple.mem_openConeSet_iff, indexSet_sigma12 ha]
      intro k hk
      fin_cases k
      · exact absurd (by decide : (0 : Fin 3) ∈ ({0, 1} : Finset (Fin 3))) hk
      · exact absurd (by decide : (1 : Fin 3) ∈ ({0, 1} : Finset (Fin 3))) hk
      · exact hj

/-- Explicit complex kernel: `N_ℂ = {(e^{2πi v}, e^{2πi v}, e^{2πi a v}) | v ∈ ℂ}`. -/
theorem mem_complexKernel_weightedProjectiveTriple_iff {a : ℝ} (ha : 0 < a) {u : (Fin 3 → ℂ)ˣ} :
    u ∈ (weightedProjectiveTriple a ha).complexKernel ↔
      ∃ v : ℂ, u = torusExp ![v, v, (a : ℂ) * v] := by
  have hker : (weightedProjectiveTriple a ha).complexKernel =
      (weightedProjectiveTriple a ha).expComplexLieAlg :=
    (weightedProjectiveTriple a ha).complexKernel_eq_expComplexLieAlg_of_span_rays <| by
      rw [weightedProjectiveTriple_quasilattice, weightedProjectiveTriple_rays,
        weightedQuasilattice_def]
  rw [hker, FundamentalTriple.mem_expComplexLieAlg_iff]
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [FundamentalTriple.mem_complexLieAlg_iff, FundamentalTriple.rayLinearMapComplex_apply] at hz
    have h0 := congrFun hz 0
    have h1 := congrFun hz 1
    simp only [Fin.sum_univ_three, weightedProjectiveTriple_rays, triangleRays_zero,
      triangleRays_one, triangleRays_two, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      ofRealVec_apply, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Complex.ofReal_one, Complex.ofReal_zero, Complex.ofReal_neg, mul_one, mul_zero,
      mul_neg, add_zero, zero_add, Pi.zero_apply] at h0 h1
    have hz0 : z 0 = z 1 := sub_eq_zero.mp (by linear_combination h0)
    have hz2 : z 2 = (a : ℂ) * z 1 := by linear_combination h1
    refine ⟨z 1, congrArg torusExp ?_⟩
    ext j
    fin_cases j
    · exact hz0
    · rfl
    · exact hz2
  · rintro ⟨v, rfl⟩
    refine ⟨![v, v, (a : ℂ) * v], ?_, rfl⟩
    rw [FundamentalTriple.mem_complexLieAlg_iff, FundamentalTriple.rayLinearMapComplex_apply]
    ext k
    fin_cases k
    · simp [Fin.sum_univ_three]
    · simp [Fin.sum_univ_three]
      ring

/-- For `a = 1`, `N_ℂ` is the diagonal `ℂ*`-action yielding ordinary `ℂP²`. -/
theorem mem_complexKernel_weightedProjectiveTriple_one_iff {u : (Fin 3 → ℂ)ˣ} :
    u ∈ (weightedProjectiveTriple 1 zero_lt_one).complexKernel ↔
      ∃ c : ℂˣ, (u : Fin 3 → ℂ) = ![(c : ℂ), (c : ℂ), (c : ℂ)] := by
  rw [mem_complexKernel_weightedProjectiveTriple_iff zero_lt_one]
  constructor
  · rintro ⟨v, rfl⟩
    refine ⟨Units.mk0 (Complex.exp (2 * ↑Real.pi * Complex.I * v)) (Complex.exp_ne_zero _), ?_⟩
    ext j
    fin_cases j <;> simp
  · rintro ⟨c, hc⟩
    refine ⟨chosenLog (c : ℂ), ?_⟩
    ext j
    rw [hc]
    fin_cases j <;> simp [exp_chosenLog c.ne_zero]

/-- For a positive integer `a = n`, `N_ℂ` is the `(1, 1, n)`-weighted `ℂ*`-action yielding
`ℂP²_{(1, 1, n)}`. -/
theorem mem_complexKernel_weightedProjectiveTriple_nat_iff {n : ℕ} (hn : 0 < n)
    {u : (Fin 3 → ℂ)ˣ} :
    u ∈ (weightedProjectiveTriple (n : ℝ) (Nat.cast_pos.mpr hn)).complexKernel ↔
      ∃ c : ℂˣ, (u : Fin 3 → ℂ) = ![(c : ℂ), (c : ℂ), (c : ℂ) ^ n] := by
  rw [mem_complexKernel_weightedProjectiveTriple_iff (Nat.cast_pos.mpr hn)]
  constructor
  · rintro ⟨v, rfl⟩
    refine ⟨Units.mk0 (Complex.exp (2 * ↑Real.pi * Complex.I * v)) (Complex.exp_ne_zero _), ?_⟩
    ext j
    match j with
    | 0 => simp
    | 1 => simp
    | 2 =>
      simp only [torusExp_coe_apply, Units.val_mk0]
      change Complex.exp (2 * ↑Real.pi * Complex.I * (((n : ℝ) : ℂ) * v)) =
        Complex.exp (2 * ↑Real.pi * Complex.I * v) ^ n
      rw [← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
  · rintro ⟨c, hc⟩
    refine ⟨chosenLog (c : ℂ), ?_⟩
    ext j
    rw [hc]
    match j with
    | 0 => simp [exp_chosenLog c.ne_zero]
    | 1 => simp [exp_chosenLog c.ne_zero]
    | 2 =>
      simp only [torusExp_coe_apply]
      change (c : ℂ) ^ n =
        Complex.exp (2 * ↑Real.pi * Complex.I * (((n : ℝ) : ℂ) * chosenLog (c : ℂ)))
      have harg : 2 * ↑Real.pi * Complex.I * (((n : ℝ) : ℂ) * chosenLog (c : ℂ)) =
          (n : ℂ) * (2 * ↑Real.pi * Complex.I * chosenLog (c : ℂ)) := by
        push_cast; ring
      rw [harg, Complex.exp_nat_mul, exp_chosenLog c.ne_zero]

/-- The complex subgroup `ℤ + a ℤ ⊆ ℂ` generated by `1` and `a`. -/
def weightedPeriodSubgroup (a : ℝ) : AddSubgroup ℂ :=
  (Submodule.span ℤ ({(1 : ℂ), (a : ℂ)} : Set ℂ)).toAddSubgroup

/-- Definitional unfolding of `weightedPeriodSubgroup`. -/
theorem weightedPeriodSubgroup_def (a : ℝ) :
    weightedPeriodSubgroup a = (Submodule.span ℤ ({(1 : ℂ), (a : ℂ)} : Set ℂ)).toAddSubgroup := by
  rfl

/-- Elementwise characterization of `weightedPeriodSubgroup a = ℤ + a ℤ`. -/
theorem mem_weightedPeriodSubgroup_iff (a : ℝ) {w : ℂ} :
    w ∈ weightedPeriodSubgroup a ↔ ∃ k h : ℤ, w = (k : ℂ) + (h : ℂ) * (a : ℂ) := by
  rw [weightedPeriodSubgroup_def, Submodule.mem_toAddSubgroup, Submodule.mem_span_pair]
  simp only [zsmul_eq_mul, mul_one]
  exact ⟨fun ⟨k, h, hkh⟩ ↦ ⟨k, h, hkh.symm⟩, fun ⟨k, h, hkh⟩ ↦ ⟨k, h, hkh.symm⟩⟩

private noncomputable def weightedQuasitorusSplitHom (a : ℝ) :
    Multiplicative (Fin 2 → ℂ) →* ℂˣ × Multiplicative (ℂ ⧸ weightedPeriodSubgroup a) where
  toFun z :=
    (Units.mk0 (Complex.exp (2 * ↑Real.pi * Complex.I * Multiplicative.toAdd z 0))
        (Complex.exp_ne_zero _),
      Multiplicative.ofAdd (QuotientAddGroup.mk (Multiplicative.toAdd z 1)))
  map_one' := by
    apply Prod.ext
    · ext; simp
    · rfl
  map_mul' z w := by
    apply Prod.ext
    · ext; simp [mul_add, Complex.exp_add]
    · rfl

private theorem weightedQuasitorusSplitHom_surjective (a : ℝ) :
    Function.Surjective (weightedQuasitorusSplitHom a) := by
  rintro ⟨c, q⟩
  obtain ⟨w₁, hw₁⟩ := QuotientAddGroup.mk'_surjective (weightedPeriodSubgroup a)
    (Multiplicative.toAdd q)
  refine ⟨Multiplicative.ofAdd ![chosenLog (c : ℂ), w₁], ?_⟩
  apply Prod.ext
  · ext
    simp [weightedQuasitorusSplitHom, exp_chosenLog c.ne_zero]
  · change Multiplicative.ofAdd (QuotientAddGroup.mk w₁) = q
    rw [show QuotientAddGroup.mk w₁ = Multiplicative.toAdd q from hw₁]
    rfl

private theorem ker_weightedQuasitorusSplitHom (a : ℝ) :
    (weightedQuasitorusSplitHom a).ker =
      (complexifyQuasilattice (weightedQuasilattice a)).toSubgroup := by
  ext z
  change weightedQuasitorusSplitHom a z = 1 ↔
    Multiplicative.toAdd z ∈ complexifyQuasilattice (weightedQuasilattice a)
  rw [Prod.ext_iff, Units.ext_iff, mem_complexifyQuasilattice_iff]
  simp only [weightedQuasitorusSplitHom, MonoidHom.coe_mk, OneHom.coe_mk, Prod.fst_one,
    Prod.snd_one, Units.val_mk0, Units.val_one]
  have h2piI : (2 * ↑Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  constructor
  · rintro ⟨h0, h1⟩
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h0
    have hz0 : Multiplicative.toAdd z 0 = (m : ℂ) :=
      mul_left_cancel₀ h2piI (by rw [hm]; ring)
    have h1' : (QuotientAddGroup.mk (Multiplicative.toAdd z 1) :
        ℂ ⧸ weightedPeriodSubgroup a) = 0 := h1
    rw [QuotientAddGroup.eq_zero_iff, mem_weightedPeriodSubgroup_iff] at h1'
    obtain ⟨k, h, hkh⟩ := h1'
    refine ⟨WithLp.toLp 2 ![(m : ℝ), (k : ℝ) + (h : ℝ) * a], ?_, ?_⟩
    · rw [mem_weightedQuasilattice_iff]
      exact ⟨⟨m, by simp⟩, ⟨k, h, by simp⟩⟩
    · ext i
      fin_cases i
      · simp [hz0]
      · simp [hkh]
  · rintro ⟨v, hv, hvz⟩
    rw [mem_weightedQuasilattice_iff] at hv
    obtain ⟨⟨m, hm⟩, ⟨k, h, hkh⟩⟩ := hv
    have hz0 : Multiplicative.toAdd z 0 = (m : ℂ) := by
      have := congrFun hvz 0; simpa [hm] using this.symm
    have hz1 : Multiplicative.toAdd z 1 = (k : ℂ) + (h : ℂ) * (a : ℂ) := by
      have := congrFun hvz 1; simpa [hkh] using this.symm
    refine ⟨?_, ?_⟩
    · rw [hz0, Complex.exp_eq_one_iff]
      exact ⟨m, by ring⟩
    · change Multiplicative.ofAdd (QuotientAddGroup.mk (Multiplicative.toAdd z 1)) = 1
      change (QuotientAddGroup.mk (Multiplicative.toAdd z 1) : ℂ ⧸ weightedPeriodSubgroup a) = 0
      rw [QuotientAddGroup.eq_zero_iff, mem_weightedPeriodSubgroup_iff]
      exact ⟨k, h, hz1⟩

/-- Explicit splitting of the complex quasitorus:
`ℂ² / [ℤ × (ℤ + a ℤ)] ≃* ℂ* × (ℂ / (ℤ + a ℤ))`. -/
noncomputable def weightedQuasitorusEquiv (a : ℝ) :
    Multiplicative (ComplexQuasitorus (weightedQuasilattice a)) ≃*
      ℂˣ × Multiplicative (ℂ ⧸ weightedPeriodSubgroup a) :=
  (QuotientGroup.quotientMulEquivOfEq (ker_weightedQuasitorusSplitHom a).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (weightedQuasitorusSplitHom a)
      (weightedQuasitorusSplitHom_surjective a))

/-- Formula for `weightedQuasitorusEquiv` on coset representatives. -/
@[simp]
theorem weightedQuasitorusEquiv_mk (a : ℝ) (z : Fin 2 → ℂ) :
    weightedQuasitorusEquiv a (Multiplicative.ofAdd (QuotientAddGroup.mk z)) =
      (Units.mk0 (Complex.exp (2 * ↑Real.pi * Complex.I * z 0)) (Complex.exp_ne_zero _),
        Multiplicative.ofAdd (QuotientAddGroup.mk (z 1))) := by rfl

/-- The fixed point associated to `σ_{23}` is `[1 : 0 : 0]`. -/
theorem fixedPoint_sigma23 {a : ℝ} (ha : 0 < a) :
    (weightedProjectiveTriple a ha).fixedPoint (sigma23_mem_maximalCones ha) =
      (weightedProjectiveTriple a ha).toricMk
        ⟨![1, 0, 0], by
          rw [openFanSet_weightedProjectiveTriple ha]
          intro h; simpa using congrFun h 0⟩ := by
  rw [FundamentalTriple.fixedPoint_def]
  congr 1
  ext j
  rw [FundamentalTriple.coneOrbitRep_coe_apply, indexSet_sigma23 ha]
  fin_cases j <;> simp

/-- The fixed point associated to `σ_{13}` is `[0 : 1 : 0]`. -/
theorem fixedPoint_sigma13 {a : ℝ} (ha : 0 < a) :
    (weightedProjectiveTriple a ha).fixedPoint (sigma13_mem_maximalCones ha) =
      (weightedProjectiveTriple a ha).toricMk
        ⟨![0, 1, 0], by
          rw [openFanSet_weightedProjectiveTriple ha]
          intro h; simpa using congrFun h 1⟩ := by
  rw [FundamentalTriple.fixedPoint_def]
  congr 1
  ext j
  rw [FundamentalTriple.coneOrbitRep_coe_apply, indexSet_sigma13 ha]
  fin_cases j <;> simp

/-- The fixed point associated to `σ_{12}` is `[0 : 0 : 1]`. -/
theorem fixedPoint_sigma12 {a : ℝ} (ha : 0 < a) :
    (weightedProjectiveTriple a ha).fixedPoint (sigma12_mem_maximalCones ha) =
      (weightedProjectiveTriple a ha).toricMk
        ⟨![0, 0, 1], by
          rw [openFanSet_weightedProjectiveTriple ha]
          intro h; simpa using congrFun h 2⟩ := by
  rw [FundamentalTriple.fixedPoint_def]
  congr 1
  ext j
  rw [FundamentalTriple.coneOrbitRep_coe_apply, indexSet_sigma12 ha]
  fin_cases j <;> simp

end GlobalStructure

/-! ### 4. Explicit Charts `V_{23}`, `V_{13}` and Generalized Laurent Transition -/

section ExplicitChartsAndTransition

/-- Ordered renumbering `Fin 2 ≃ I_{σ_{23}}` sending `0 ↦ 1` (`X_2`) and `1 ↦ 2` (`X_3`). -/
noncomputable def indexEquiv23 (a : ℝ) (ha : 0 < a) :
    Fin 2 ≃ (weightedProjectiveTriple a ha).indexSet (sigma23 a ha) where
  toFun
    | ⟨0, _⟩ => ⟨1, by rw [indexSet_sigma23 ha]; decide⟩
    | ⟨1, _⟩ => ⟨2, by rw [indexSet_sigma23 ha]; decide⟩
  invFun i :=
    if i.1 = 1 then 0 else 1
  left_inv k := by fin_cases k <;> rfl
  right_inv i := by
    rcases i with ⟨j, hj⟩
    rw [indexSet_sigma23 ha] at hj
    fin_cases j
    · exact absurd hj (by decide)
    · rfl
    · rfl

/-- `indexEquiv23 a ha 0` has underlying ray index `1`. -/
@[simp]
theorem indexEquiv23_zero {a : ℝ} (ha : 0 < a) :
    (indexEquiv23 a ha 0).1 = 1 := by rfl

/-- `indexEquiv23 a ha 1` has underlying ray index `2`. -/
@[simp]
theorem indexEquiv23_one {a : ℝ} (ha : 0 < a) :
    (indexEquiv23 a ha 1).1 = 2 := by rfl

/-- Ordered renumbering `Fin 2 ≃ I_{σ_{13}}` sending `0 ↦ 0` (`X_1`) and `1 ↦ 2` (`X_3`). -/
noncomputable def indexEquiv13 (a : ℝ) (ha : 0 < a) :
    Fin 2 ≃ (weightedProjectiveTriple a ha).indexSet (sigma13 a ha) where
  toFun
    | ⟨0, _⟩ => ⟨0, by rw [indexSet_sigma13 ha]; decide⟩
    | ⟨1, _⟩ => ⟨2, by rw [indexSet_sigma13 ha]; decide⟩
  invFun i :=
    if i.1 = 0 then 0 else 1
  left_inv k := by fin_cases k <;> rfl
  right_inv i := by
    rcases i with ⟨j, hj⟩
    rw [indexSet_sigma13 ha] at hj
    fin_cases j
    · rfl
    · exact absurd hj (by decide)
    · rfl

/-- `indexEquiv13 a ha 0` has underlying ray index `0`. -/
@[simp]
theorem indexEquiv13_zero {a : ℝ} (ha : 0 < a) :
    (indexEquiv13 a ha 0).1 = 0 := by rfl

/-- `indexEquiv13 a ha 1` has underlying ray index `2`. -/
@[simp]
theorem indexEquiv13_one {a : ℝ} (ha : 0 < a) :
    (indexEquiv13 a ha 1).1 = 2 := by rfl

private theorem piRestricted_indexEquiv23 {a : ℝ} (ha : 0 < a) (x : Fin 2 → ℝ) :
    (weightedProjectiveTriple a ha).piRestricted (sigma23_mem_maximalCones ha)
        (x ∘ (indexEquiv23 a ha).symm) =
      WithLp.toLp 2 ![-x 0, -a * x 0 + x 1] := by
  rw [FundamentalTriple.piRestricted_apply]
  have hsum := Fintype.sum_equiv (indexEquiv23 a ha)
    (fun k : Fin 2 ↦ x k • triangleRays a (indexEquiv23 a ha k).1)
    (fun i ↦ (x ∘ (indexEquiv23 a ha).symm) i • (weightedProjectiveTriple a ha).rays i.1)
    (fun k ↦ by simp)
  rw [← hsum, Fin.sum_univ_two]
  ext j
  fin_cases j
  · simp [indexEquiv23_zero ha, indexEquiv23_one ha]
  · simp [indexEquiv23_zero ha, indexEquiv23_one ha]
    ring

private theorem piRestricted_indexEquiv13 {a : ℝ} (ha : 0 < a) (x : Fin 2 → ℝ) :
    (weightedProjectiveTriple a ha).piRestricted (sigma13_mem_maximalCones ha)
        (x ∘ (indexEquiv13 a ha).symm) =
      WithLp.toLp 2 ![x 0, x 1] := by
  rw [FundamentalTriple.piRestricted_apply]
  have hsum := Fintype.sum_equiv (indexEquiv13 a ha)
    (fun k : Fin 2 ↦ x k • triangleRays a (indexEquiv13 a ha k).1)
    (fun i ↦ (x ∘ (indexEquiv13 a ha).symm) i • (weightedProjectiveTriple a ha).rays i.1)
    (fun k ↦ by simp)
  rw [← hsum, Fin.sum_univ_two]
  ext j
  fin_cases j <;> simp [indexEquiv13_zero ha, indexEquiv13_one ha]

/-- Explicit local cone group `Γ_{23} = {(1, e^{2πi a h}) | h ∈ ℤ}`. -/
theorem mem_localConeGroup_sigma23_iff {a : ℝ} (ha : 0 < a) {u : (Fin 2 → ℂ)ˣ} :
    u ∈ (weightedProjectiveTriple a ha).reindexLocalConeGroup
        (sigma23_mem_maximalCones ha) (indexEquiv23 a ha) ↔
      ∃ h : ℤ, u = realTorusExp ![0, a * (h : ℝ)] := by
  rw [FundamentalTriple.mem_reindexLocalConeGroup_iff]
  constructor
  · rintro ⟨x, hxq, rfl⟩
    rw [piRestricted_indexEquiv23 ha, weightedProjectiveTriple_quasilattice,
      mem_weightedQuasilattice_iff] at hxq
    obtain ⟨⟨m, hm⟩, ⟨k, h, hkh⟩⟩ := hxq
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hm hkh
    have hx0 : x 0 = ((-m : ℤ) : ℝ) := by push_cast; linarith
    have hx1 : x 1 = (k : ℝ) + ((h - m : ℤ) : ℝ) * a := by
      push_cast; rw [hx0] at hkh; push_cast at hkh; linarith
    refine ⟨h - m, ?_⟩
    ext j
    match j with
    | 0 =>
      simp only [realTorusExp_coe_apply, Matrix.cons_val_zero, Complex.ofReal_zero, mul_zero,
        Complex.exp_zero, hx0, Complex.ofReal_intCast]
      rw [Complex.exp_eq_one_iff]
      exact ⟨-m, by ring⟩
    | 1 =>
      simp only [realTorusExp_coe_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one, hx1,
        Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_intCast]
      rw [mul_add, Complex.exp_add]
      have h1 : Complex.exp (2 * ↑Real.pi * Complex.I * (k : ℂ)) = 1 :=
        Complex.exp_eq_one_iff.mpr ⟨k, by ring⟩
      rw [h1, one_mul]
      congr 1
      ring
  · rintro ⟨h, rfl⟩
    refine ⟨![0, a * (h : ℝ)], ?_, rfl⟩
    rw [piRestricted_indexEquiv23 ha, weightedProjectiveTriple_quasilattice,
      mem_weightedQuasilattice_iff]
    exact ⟨⟨0, by simp⟩, ⟨0, h, by simp [mul_comm]⟩⟩

/-- Explicit local cone group `Γ_{13} = {(1, e^{2πi a h}) | h ∈ ℤ}`. -/
theorem mem_localConeGroup_sigma13_iff {a : ℝ} (ha : 0 < a) {u : (Fin 2 → ℂ)ˣ} :
    u ∈ (weightedProjectiveTriple a ha).reindexLocalConeGroup
        (sigma13_mem_maximalCones ha) (indexEquiv13 a ha) ↔
      ∃ h : ℤ, u = realTorusExp ![0, a * (h : ℝ)] := by
  rw [FundamentalTriple.mem_reindexLocalConeGroup_iff]
  constructor
  · rintro ⟨x, hxq, rfl⟩
    rw [piRestricted_indexEquiv13 ha, weightedProjectiveTriple_quasilattice,
      mem_weightedQuasilattice_iff] at hxq
    obtain ⟨⟨m, hm⟩, ⟨k, h, hkh⟩⟩ := hxq
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hm hkh
    refine ⟨h, ?_⟩
    ext j
    match j with
    | 0 =>
      simp only [realTorusExp_coe_apply, Matrix.cons_val_zero, Complex.ofReal_zero, mul_zero,
        Complex.exp_zero, hm, Complex.ofReal_intCast]
      rw [Complex.exp_eq_one_iff]
      exact ⟨m, by ring⟩
    | 1 =>
      simp only [realTorusExp_coe_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one, hkh,
        Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_intCast]
      rw [mul_add, Complex.exp_add]
      have h1 : Complex.exp (2 * ↑Real.pi * Complex.I * (k : ℂ)) = 1 :=
        Complex.exp_eq_one_iff.mpr ⟨k, by ring⟩
      rw [h1, one_mul]
      congr 1
      ring
  · rintro ⟨h, rfl⟩
    refine ⟨![0, a * (h : ℝ)], ?_, rfl⟩
    rw [piRestricted_indexEquiv13 ha, weightedProjectiveTriple_quasilattice,
      mem_weightedQuasilattice_iff]
    exact ⟨⟨0, by simp⟩, ⟨0, h, by simp [mul_comm]⟩⟩

/-- The two local cone groups `Γ_{23}` and `Γ_{13}` coincide as subgroups of `(ℂ*)²`. -/
theorem localConeGroup_sigma23_eq_sigma13 {a : ℝ} (ha : 0 < a) :
    (weightedProjectiveTriple a ha).reindexLocalConeGroup
        (sigma23_mem_maximalCones ha) (indexEquiv23 a ha) =
      (weightedProjectiveTriple a ha).reindexLocalConeGroup
        (sigma13_mem_maximalCones ha) (indexEquiv13 a ha) := by
  ext u
  rw [mem_localConeGroup_sigma23_iff ha, mem_localConeGroup_sigma13_iff ha]

/-- Membership in `V_{23}`: `[z_1 : z_2 : z_3] ∈ V_{23} ↔ z_1 ≠ 0`. -/
theorem toricMk_mem_chartDomain_sigma23_iff {a : ℝ} (ha : 0 < a)
    (z : (weightedProjectiveTriple a ha).openFanSet) :
    (weightedProjectiveTriple a ha).toricMk z ∈
        (weightedProjectiveTriple a ha).chartDomain (sigma23_mem_maximalCones ha) ↔
      (z : Fin 3 → ℂ) 0 ≠ 0 := by
  rw [FundamentalTriple.toricMk_mem_chartDomain_iff, FundamentalTriple.mem_openConeSet_iff,
    indexSet_sigma23 ha]
  constructor
  · intro h; exact h 0 (by decide)
  · intro h0 j hj
    fin_cases j
    · exact h0
    · exact absurd (by decide : (1 : Fin 3) ∈ ({1, 2} : Finset (Fin 3))) hj
    · exact absurd (by decide : (2 : Fin 3) ∈ ({1, 2} : Finset (Fin 3))) hj

/-- Explicit chart domain `V_{23} = {[z_1 : z_2 : z_3] ∈ ℂP²_{(1, 1, a)} | z_1 ≠ 0}`. -/
theorem chartDomain_sigma23 {a : ℝ} (ha : 0 < a) :
    (weightedProjectiveTriple a ha).chartDomain (sigma23_mem_maximalCones ha) =
      {x | ∃ z : (weightedProjectiveTriple a ha).openFanSet,
        (z : Fin 3 → ℂ) 0 ≠ 0 ∧ (weightedProjectiveTriple a ha).toricMk z = x} := by
  ext x
  obtain ⟨z, rfl⟩ := (weightedProjectiveTriple a ha).toricMk_surjective x
  rw [toricMk_mem_chartDomain_sigma23_iff ha, Set.mem_ofPred_eq]
  constructor
  · intro h0; exact ⟨z, h0, rfl⟩
  · rintro ⟨w, hw0, hwz⟩
    have hmem : (weightedProjectiveTriple a ha).toricMk w ∈
        (weightedProjectiveTriple a ha).chartDomain (sigma23_mem_maximalCones ha) :=
      (toricMk_mem_chartDomain_sigma23_iff ha w).mpr hw0
    rw [hwz] at hmem
    exact (toricMk_mem_chartDomain_sigma23_iff ha z).mp hmem

/-- Membership in `V_{13}`: `[w_1 : w_2 : w_3] ∈ V_{13} ↔ w_2 ≠ 0`. -/
theorem toricMk_mem_chartDomain_sigma13_iff {a : ℝ} (ha : 0 < a)
    (w : (weightedProjectiveTriple a ha).openFanSet) :
    (weightedProjectiveTriple a ha).toricMk w ∈
        (weightedProjectiveTriple a ha).chartDomain (sigma13_mem_maximalCones ha) ↔
      (w : Fin 3 → ℂ) 1 ≠ 0 := by
  rw [FundamentalTriple.toricMk_mem_chartDomain_iff, FundamentalTriple.mem_openConeSet_iff,
    indexSet_sigma13 ha]
  constructor
  · intro h; exact h 1 (by decide)
  · intro h1 j hj
    fin_cases j
    · exact absurd (by decide : (0 : Fin 3) ∈ ({0, 2} : Finset (Fin 3))) hj
    · exact h1
    · exact absurd (by decide : (2 : Fin 3) ∈ ({0, 2} : Finset (Fin 3))) hj

/-- Explicit chart domain `V_{13} = {[w_1 : w_2 : w_3] ∈ ℂP²_{(1, 1, a)} | w_2 ≠ 0}`. -/
theorem chartDomain_sigma13 {a : ℝ} (ha : 0 < a) :
    (weightedProjectiveTriple a ha).chartDomain (sigma13_mem_maximalCones ha) =
      {x | ∃ w : (weightedProjectiveTriple a ha).openFanSet,
        (w : Fin 3 → ℂ) 1 ≠ 0 ∧ (weightedProjectiveTriple a ha).toricMk w = x} := by
  ext x
  obtain ⟨z, rfl⟩ := (weightedProjectiveTriple a ha).toricMk_surjective x
  rw [toricMk_mem_chartDomain_sigma13_iff ha, Set.mem_ofPred_eq]
  constructor
  · intro h1; exact ⟨z, h1, rfl⟩
  · rintro ⟨w, hw1, hwz⟩
    have hmem : (weightedProjectiveTriple a ha).toricMk w ∈
        (weightedProjectiveTriple a ha).chartDomain (sigma13_mem_maximalCones ha) :=
      (toricMk_mem_chartDomain_sigma13_iff ha w).mpr hw1
    rw [hwz] at hmem
    exact (toricMk_mem_chartDomain_sigma13_iff ha z).mp hmem

/-- Explicit formula for `η_{23}`: `η_{23}([z_2 : z_3]) = [1 : z_2 : z_3]`. -/
theorem chartMap_sigma23 {a : ℝ} (ha : 0 < a) (z₂ z₃ : ℂ) :
    (weightedProjectiveTriple a ha).chartMap (sigma23_mem_maximalCones ha) (indexEquiv23 a ha)
        (localQuasifoldMk _ ![z₂, z₃]) =
      (weightedProjectiveTriple a ha).toricMk
        ⟨![1, z₂, z₃], by
          rw [openFanSet_weightedProjectiveTriple ha]
          intro h; simpa using congrFun h 0⟩ := by
  rw [FundamentalTriple.chartMap_mk]
  congr 1
  ext j
  fin_cases j
  · rw [FundamentalTriple.chartLift_coe_of_notMem _ _ _ _ (by rw [indexSet_sigma23 ha]; decide)]
    rfl
  · exact (weightedProjectiveTriple a ha).chartLift_coe_equiv
      (sigma23_mem_maximalCones ha) (indexEquiv23 a ha) ![z₂, z₃] 0
  · exact (weightedProjectiveTriple a ha).chartLift_coe_equiv
      (sigma23_mem_maximalCones ha) (indexEquiv23 a ha) ![z₂, z₃] 1

/-- Explicit formula for `η_{13}`: `η_{13}([w_1 : w_3]) = [w_1 : 1 : w_3]`. -/
theorem chartMap_sigma13 {a : ℝ} (ha : 0 < a) (w₁ w₃ : ℂ) :
    (weightedProjectiveTriple a ha).chartMap (sigma13_mem_maximalCones ha) (indexEquiv13 a ha)
        (localQuasifoldMk _ ![w₁, w₃]) =
      (weightedProjectiveTriple a ha).toricMk
        ⟨![w₁, 1, w₃], by
          rw [openFanSet_weightedProjectiveTriple ha]
          intro h; simpa using congrFun h 1⟩ := by
  rw [FundamentalTriple.chartMap_mk]
  congr 1
  ext j
  fin_cases j
  · exact (weightedProjectiveTriple a ha).chartLift_coe_equiv
      (sigma13_mem_maximalCones ha) (indexEquiv13 a ha) ![w₁, w₃] 0
  · rw [FundamentalTriple.chartLift_coe_of_notMem _ _ _ _ (by rw [indexSet_sigma13 ha]; decide)]
    rfl
  · exact (weightedProjectiveTriple a ha).chartLift_coe_equiv
      (sigma13_mem_maximalCones ha) (indexEquiv13 a ha) ![w₁, w₃] 1

/-- Overlap domain `η_{23}⁻¹(V_{23} ∩ V_{13})`: `[z_2 : z_3]` lies in the overlap iff `z_2 ≠ 0`. -/
theorem mem_chartOverlap_sigma23_sigma13_iff {a : ℝ} (ha : 0 < a) (z₂ z₃ : ℂ) :
    localQuasifoldMk _ ![z₂, z₃] ∈
        (weightedProjectiveTriple a ha).chartOverlap
          (sigma23_mem_maximalCones ha) (indexEquiv23 a ha) (sigma13_mem_maximalCones ha) ↔
      z₂ ≠ 0 := by
  rw [FundamentalTriple.mem_chartOverlap_iff, indexSet_sigma13 ha]
  constructor
  · intro h
    exact h 0 (by simp [indexEquiv23_zero ha])
  · intro hz₂ l hl
    fin_cases l
    · exact hz₂
    · exact absurd (by simp [indexEquiv23_one ha]) hl

/-- **Generalized Laurent chart transition** `η_{13}⁻¹ ∘ η_{23}` on `ℂP²_{(1, 1, a)}`:
for any logarithm branch `w₂` of `z₂ ≠ 0` (`exp(2πi w₂) = z₂`),
`[z_2 : z_3] ↦ [z_2⁻¹ : z_2^{-a} z_3]`. -/
theorem chartTransition_sigma23_sigma13 {a : ℝ} (ha : 0 < a) {z₂ z₃ w₂ : ℂ}
    (hz₂ : z₂ ≠ 0) (hw₂ : Complex.exp (2 * ↑Real.pi * Complex.I * w₂) = z₂) :
    ((weightedProjectiveTriple a ha).chartTransition
        (sigma23_mem_maximalCones ha) (indexEquiv23 a ha)
        (sigma13_mem_maximalCones ha) (indexEquiv13 a ha)
        ⟨localQuasifoldMk _ ![z₂, z₃],
          (mem_chartOverlap_sigma23_sigma13_iff ha z₂ z₃).mpr hz₂⟩).1 =
      localQuasifoldMk _ ![z₂⁻¹, expRealPower (-a) w₂ * z₃] := by
  apply (weightedProjectiveTriple a ha).chartMap_injective
    (sigma13_mem_maximalCones ha) (indexEquiv13 a ha)
  rw [FundamentalTriple.chartMap_chartTransition, chartMap_sigma23 ha, chartMap_sigma13 ha,
    FundamentalTriple.toricMk_eq_iff]
  refine ⟨torusExp ![w₂, w₂, (a : ℂ) * w₂],
    (mem_complexKernel_weightedProjectiveTriple_iff ha).mpr ⟨w₂, rfl⟩, ?_⟩
  ext j
  match j with
  | 0 =>
    simp only [Pi.mul_apply, torusExp_coe_apply, Matrix.cons_val_zero, hw₂]
    exact mul_inv_cancel₀ hz₂
  | 1 =>
    simp only [Pi.mul_apply, torusExp_coe_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
      mul_one, hw₂]
  | 2 =>
    simp only [Pi.mul_apply, torusExp_coe_apply]
    change Complex.exp (2 * ↑Real.pi * Complex.I * ((a : ℂ) * w₂)) *
        (expRealPower (-a) w₂ * z₃) = z₃
    rw [expRealPower_def, ← mul_assoc, ← Complex.exp_add]
    have hzero : 2 * ↑Real.pi * Complex.I * ((a : ℂ) * w₂) +
        2 * ↑Real.pi * Complex.I * ((-a : ℝ) : ℂ) * w₂ = 0 := by
      push_cast; ring
    rw [hzero, Complex.exp_zero, one_mul]

/-- Principal-branch specialization of `chartTransition_sigma23_sigma13` using `chosenLog z₂`. -/
theorem chartTransition_sigma23_sigma13_chosenLog {a : ℝ} (ha : 0 < a) {z₂ z₃ : ℂ}
    (hz₂ : z₂ ≠ 0) :
    ((weightedProjectiveTriple a ha).chartTransition
        (sigma23_mem_maximalCones ha) (indexEquiv23 a ha)
        (sigma13_mem_maximalCones ha) (indexEquiv13 a ha)
        ⟨localQuasifoldMk _ ![z₂, z₃],
          (mem_chartOverlap_sigma23_sigma13_iff ha z₂ z₃).mpr hz₂⟩).1 =
      localQuasifoldMk _ ![z₂⁻¹, expRealPower (-a) (chosenLog z₂) * z₃] :=
  chartTransition_sigma23_sigma13 ha hz₂ (exp_chosenLog hz₂)

end ExplicitChartsAndTransition

end Papers.arxiv_2212_11104
