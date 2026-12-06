module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nasser Heydari, Kazuo Muroi, "Bisection of
   Trapezoids in Elamite Mathematics", arXiv:2211.11139 (v1), https://arxiv.org/abs/2211.11139.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_11139.PlaneBisection
public import Mathlib.Geometry.Polygon.Basic
public import Mathlib.LinearAlgebra.AffineSpace.Simplex.Basic
public import Mathlib.LinearAlgebra.AffineSpace.Midpoint
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.Analysis.Convex.Hull

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Polygon Area Bisectors (Triangles and Parallelograms)

This module formalizes the polygon bisection results from Section 2 of Heydari and Muroi in
`EuclideanSpace ℝ (Fin 2)` using `Polygon`, `Affine.Triangle`, `convexHull`, and 2-dimensional
Lebesgue measure (`MeasureTheory.volume`), strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Triangles (`EuclideanTriangle`)**: bridges to `Affine.Triangle` and `Polygon _ 3`, exact
   Lebesgue area of the convex hull `T.region`, Apollonius's median formula and area bisection,
   and the `↔` characterization and existence of the parallel area-bisecting transversal of length
   `√2 * c / 2`.
2. **Parallelograms (`EuclideanParallelogram`)**: bridges to `Polygon _ 4` and `PlaneFigure`,
   exact Lebesgue area `baseLength * height` of the convex hull `P.region`, the theorem that every
   line through the centroid bisects the Lebesgue area of `P.region`, and the long and short
   diagonal length formulas.
-/

public section

noncomputable section

namespace Papers.arxiv_2211_11139

open MeasureTheory Set

/-! ### Planar Affine Measure Helpers -/

private def vecLinMap (u v : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := x 0 • u + x 1 • v
  map_add' x y := by
    simp only [WithLp.ofLp_add, Pi.add_apply, add_smul]
    abel
  map_smul' r x := by
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add,
      mul_smul]

private theorem det_vecLinMap (u v : EuclideanSpace ℝ (Fin 2)) :
    LinearMap.det (vecLinMap u v) = u 0 * v 1 - u 1 * v 0 := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
  have hcol : ∀ i j : Fin 2,
      LinearMap.toMatrix b b (vecLinMap u v) i j = if j = 0 then u i else v i := by
    intro i j
    rw [LinearMap.toMatrix_apply]
    fin_cases j <;> simp [b, vecLinMap, EuclideanSpace.basisFun_apply]
  simp only [hcol, ↓reduceIte, one_ne_zero]
  ring

private theorem volume_affine_image (A u v : EuclideanSpace ℝ (Fin 2))
    (S : Set (EuclideanSpace ℝ (Fin 2))) :
    volume ((fun x : EuclideanSpace ℝ (Fin 2) => A + x 0 • u + x 1 • v) '' S) =
      ENNReal.ofReal |u 0 * v 1 - u 1 * v 0| * volume S := by
  have hcomp :
      (fun x : EuclideanSpace ℝ (Fin 2) => A + x 0 • u + x 1 • v) '' S =
        (fun y : EuclideanSpace ℝ (Fin 2) => A + y) '' (vecLinMap u v '' S) := by
    ext z
    simp only [Set.mem_image, vecLinMap, LinearMap.coe_mk, AddHom.coe_mk]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x 0 • u + x 1 • v, ⟨x, hx, rfl⟩, by abel⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, by abel⟩
  have htrans : ∀ T : Set (EuclideanSpace ℝ (Fin 2)),
      volume ((fun y : EuclideanSpace ℝ (Fin 2) => A + y) '' T) = volume T := by
    intro T
    have heq : (fun y : EuclideanSpace ℝ (Fin 2) => A + y) '' T =
        (fun y : EuclideanSpace ℝ (Fin 2) => -A + y) ⁻¹' T := by
      ext z
      simp only [Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨y, hy, rfl⟩
        simpa [add_assoc] using hy
      · intro hz
        exact ⟨-A + z, hz, by abel⟩
    rw [heq, MeasureTheory.measure_preimage_add volume (-A) T]
  rw [hcomp, htrans, MeasureTheory.Measure.addHaar_image_linearMap, det_vecLinMap]

private theorem volume_unitSquare_carrier :
    volume PlaneFigure.unitSquare.carrier = 1 := by
  have hne : volume PlaneFigure.unitSquare.carrier ≠ ⊤ := PlaneFigure.unitSquare.volume_ne_top
  rw [← ENNReal.ofReal_toReal hne, ← PlaneFigure.area_def, PlaneFigure.unitSquare_area,
    ENNReal.ofReal_one]

private theorem measurePreserving_sub_left_plane (v : EuclideanSpace ℝ (Fin 2)) :
    MeasurePreserving (fun x : EuclideanSpace ℝ (Fin 2) => v - x) volume volume := by
  have hadd : MeasurePreserving (fun y : EuclideanSpace ℝ (Fin 2) => v + y) volume volume :=
    ⟨measurable_const_add v, by
      ext s hs
      rw [Measure.map_apply (measurable_const_add v) hs,
        MeasureTheory.measure_preimage_add volume v s]⟩
  have hneg : MeasurePreserving (fun x : EuclideanSpace ℝ (Fin 2) => -x) volume volume :=
    (LinearIsometryEquiv.neg ℝ : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] _).measurePreserving
  simpa [Function.comp_def, sub_eq_add_neg] using hadd.comp hneg

private def stdTriangleSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1}

private theorem volume_stdTriangleSet :
    volume stdTriangleSet = ENNReal.ofReal (1 / 2) := by
  let Q := PlaneFigure.unitSquare.carrier
  let T₁ : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 ≤ 1 ∧ x 1 ≤ 1 ∧ 1 ≤ x 0 + x 1}
  let oneVec : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  have hQ_iff : ∀ x : EuclideanSpace ℝ (Fin 2),
      x ∈ Q ↔ 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1 :=
    fun _ => PlaneFigure.mem_unitSquare_iff
  have hmeas0 : MeasurableSet stdTriangleSet := by
    have hc0 : Continuous fun x : EuclideanSpace ℝ (Fin 2) => x 0 :=
      (continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)
    have hc1 : Continuous fun x : EuclideanSpace ℝ (Fin 2) => x 1 :=
      (continuous_apply 1).comp (PiLp.continuous_ofLp 2 _)
    exact (isClosed_le continuous_const hc0).measurableSet.inter
      ((isClosed_le continuous_const hc1).measurableSet.inter
        (isClosed_le (hc0.add hc1) continuous_const).measurableSet)
  have hmeas1 : MeasurableSet T₁ := by
    have hc0 : Continuous fun x : EuclideanSpace ℝ (Fin 2) => x 0 :=
      (continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)
    have hc1 : Continuous fun x : EuclideanSpace ℝ (Fin 2) => x 1 :=
      (continuous_apply 1).comp (PiLp.continuous_ofLp 2 _)
    exact (isClosed_le hc0 continuous_const).measurableSet.inter
      ((isClosed_le hc1 continuous_const).measurableSet.inter
        (isClosed_le continuous_const (hc0.add hc1)).measurableSet)
  have hpre : (fun x : EuclideanSpace ℝ (Fin 2) => oneVec - x) ⁻¹' stdTriangleSet = T₁ := by
    ext x
    simp only [Set.mem_preimage, stdTriangleSet, T₁, Set.mem_ofPred_eq, WithLp.ofLp_sub,
      Pi.sub_apply, oneVec, Matrix.cons_val_zero, Matrix.cons_val_one]
    constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨by linarith, by linarith, by linarith⟩
  have hmp := measurePreserving_sub_left_plane oneVec
  have hvol_eq : volume T₁ = volume stdTriangleSet := by
    rw [← hpre, hmp.measure_preimage hmeas0.nullMeasurableSet]
  have hunion : stdTriangleSet ∪ T₁ = Q := by
    ext x
    rw [hQ_iff]
    simp only [Set.mem_union, stdTriangleSet, T₁, Set.mem_ofPred_eq]
    constructor
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) <;>
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · rintro ⟨h0, h1, h2, h3⟩
      rcases le_total (x 0 + x 1) 1 with h | h
      · exact Or.inl ⟨h0, h2, h⟩
      · exact Or.inr ⟨h1, h3, h⟩
  let u : EuclideanSpace ℝ (Fin 2) := (Real.sqrt 2)⁻¹ • oneVec
  have hu : ‖u‖ = 1 := by
    have hone : ‖oneVec‖ = Real.sqrt 2 := by
      rw [EuclideanSpace.norm_eq]
      simp only [Fin.sum_univ_two, oneVec, Matrix.cons_val_zero, Matrix.cons_val_one,
        Real.norm_eq_abs]
      norm_num
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)), hone,
      inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (by norm_num))]
  have hinter : stdTriangleSet ∩ T₁ = Q ∩ {x | inner ℝ x u = (Real.sqrt 2)⁻¹} := by
    ext x
    have hinner : inner ℝ x u = (Real.sqrt 2)⁻¹ * (x 0 + x 1) := by
      simp only [u, inner_smul_right, PiLp.inner_apply, Fin.sum_univ_two, oneVec,
        Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]
      ring
    have hinv_ne : (Real.sqrt 2)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num))
    simp only [Set.mem_inter_iff, stdTriangleSet, T₁, Set.mem_ofPred_eq, hQ_iff, hinner]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, ⟨h4, h5, h6⟩⟩
      have hsum : x 0 + x 1 = 1 := le_antisymm h3 h6
      exact ⟨⟨h1, h4, h2, h5⟩, by rw [hsum, mul_one]⟩
    · rintro ⟨⟨h0, h1, h2, h3⟩, hmul⟩
      have hsum : x 0 + x 1 = 1 := mul_left_cancel₀ hinv_ne (by simpa using hmul)
      exact ⟨⟨h0, h2, hsum.le⟩, ⟨h1, h3, hsum.ge⟩⟩
  have hadd : volume Q = volume stdTriangleSet + volume T₁ := by
    have h := measure_union_add_inter stdTriangleSet hmeas1 (μ := volume)
    rw [hunion, hinter, volume_inter_hyperplane_eq_zero PlaneFigure.unitSquare hu _, add_zero] at h
    exact h
  have hfin : volume stdTriangleSet ≠ ⊤ := by
    have hsub : stdTriangleSet ⊆ Q := by rw [← hunion]; exact Set.subset_union_left
    exact ne_top_of_le_ne_top PlaneFigure.unitSquare.volume_ne_top (measure_mono hsub)
  have hsum : (1 : ℝ) = (volume stdTriangleSet).toReal + (volume stdTriangleSet).toReal := by
    have h1 := congrArg ENNReal.toReal hadd
    rw [volume_unitSquare_carrier, ENNReal.toReal_one, hvol_eq,
      ENNReal.toReal_add hfin hfin] at h1
    exact h1
  rw [← ENNReal.ofReal_toReal hfin]
  congr 1
  linarith

/-! ### Triangle Median, Convex-Hull Area, and Parallel Transversal Bisector -/

/-- A non-degenerate triangle in `EuclideanSpace ℝ (Fin 2)` with vertices `A`, `B`, `C`. -/
@[ext]
structure EuclideanTriangle where
  /-- First base vertex. -/
  A : EuclideanSpace ℝ (Fin 2)
  /-- Second base vertex. -/
  B : EuclideanSpace ℝ (Fin 2)
  /-- Apex vertex opposite the base `AB`. -/
  C : EuclideanSpace ℝ (Fin 2)
  /-- Non-degeneracy: the triangle has strictly positive planar area. -/
  pos_area : 0 < (1 / 2 : ℝ) * |((B - A) 0 * (C - A) 1 - (B - A) 1 * (C - A) 0)|

/-- Side length `a = dist B C` opposite vertex `A`. -/
@[expose] def EuclideanTriangle.sideA (T : EuclideanTriangle) : ℝ := dist T.B T.C

/-- Side length `b = dist A C` opposite vertex `B`. -/
@[expose] def EuclideanTriangle.sideB (T : EuclideanTriangle) : ℝ := dist T.A T.C

/-- Side length `c = dist A B` opposite vertex `C`. -/
@[expose] def EuclideanTriangle.sideC (T : EuclideanTriangle) : ℝ := dist T.A T.B

/-- The Euclidean area `(1 / 2) |det(B - A, C - A)|` of the triangle. -/
@[expose] def EuclideanTriangle.area (T : EuclideanTriangle) : ℝ :=
  (1 / 2 : ℝ) * |((T.B - T.A) 0 * (T.C - T.A) 1 - (T.B - T.A) 1 * (T.C - T.A) 0)|

/-- The canonical `Affine.Triangle` associated with a non-degenerate `EuclideanTriangle`. -/
@[expose] def EuclideanTriangle.toAffineTriangle (T : EuclideanTriangle) :
    Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) where
  points := ![T.A, T.B, T.C]
  independent := by
    rw [affineIndependent_iff_linearIndependent_vsub ℝ ![T.A, T.B, T.C] (0 : Fin 3)]
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hdet_ne :
        (T.B - T.A) 0 * (T.C - T.A) 1 - (T.B - T.A) 1 * (T.C - T.A) 0 ≠ 0 := by
      have hpos : 0 < |((T.B - T.A) 0 * (T.C - T.A) 1 - (T.B - T.A) 1 * (T.C - T.A) 0)| := by
        linarith [T.pos_area]
      exact abs_pos.mp hpos
    let i₁ : {x : Fin 3 // x ≠ 0} := ⟨1, by decide⟩
    let i₂ : {x : Fin 3 // x ≠ 0} := ⟨2, by decide⟩
    have huniv : (Finset.univ : Finset {x : Fin 3 // x ≠ 0}) = {i₁, i₂} := by
      ext ⟨x, hx⟩
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      fin_cases x
      · exact (hx rfl).elim
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hsum : c i₁ • (T.B - T.A) + c i₂ • (T.C - T.A) = 0 := by
      rw [huniv, Finset.sum_pair (by decide : i₁ ≠ i₂)] at hc
      simpa [i₁, i₂, vsub_eq_sub] using hc
    have h0 : c i₁ * (T.B - T.A) 0 + c i₂ * (T.C - T.A) 0 = 0 := by
      have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) hsum
      simpa using this
    have h1 : c i₁ * (T.B - T.A) 1 + c i₂ * (T.C - T.A) 1 = 0 := by
      have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) hsum
      simpa using this
    have hc1 : c i₁ = 0 := by
      have hmul :
          c i₁ * ((T.B - T.A) 0 * (T.C - T.A) 1 - (T.B - T.A) 1 * (T.C - T.A) 0) = 0 := by
        linear_combination (T.C - T.A) 1 * h0 - (T.C - T.A) 0 * h1
      exact (mul_eq_zero.mp hmul).resolve_right hdet_ne
    have hc2 : c i₂ = 0 := by
      have hmul :
          c i₂ * ((T.B - T.A) 0 * (T.C - T.A) 1 - (T.B - T.A) 1 * (T.C - T.A) 0) = 0 := by
        linear_combination (T.B - T.A) 0 * h1 - (T.B - T.A) 1 * h0
      exact (mul_eq_zero.mp hmul).resolve_right hdet_ne
    rcases i with ⟨x, hx⟩
    fin_cases x
    · exact (hx rfl).elim
    · exact hc1
    · exact hc2

/-- The 3-vertex `Polygon` associated with a non-degenerate `EuclideanTriangle`. -/
@[expose] def EuclideanTriangle.toPolygon (T : EuclideanTriangle) :
    Polygon (EuclideanSpace ℝ (Fin 2)) 3 :=
  T.toAffineTriangle.toPolygon

/-- The filled planar region of a triangle, defined as the convex hull of its three vertices. -/
@[expose] def EuclideanTriangle.region (T : EuclideanTriangle) : Set (EuclideanSpace ℝ (Fin 2)) :=
  convexHull ℝ ({T.A, T.B, T.C} : Set (EuclideanSpace ℝ (Fin 2)))

/-- Barycentric parameterization of the convex-hull region of a triangle. -/
theorem EuclideanTriangle.region_eq_affineSimplex (T : EuclideanTriangle) :
    T.region =
      {x | ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ s + t ≤ 1 ∧
        x = T.A + s • (T.B - T.A) + t • (T.C - T.A)} := by
  let S : Set (EuclideanSpace ℝ (Fin 2)) :=
    {x | ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ s + t ≤ 1 ∧ x = T.A + s • (T.B - T.A) + t • (T.C - T.A)}
  apply Set.Subset.antisymm
  · refine convexHull_min ?_ ?_
    · intro x hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨0, 0, le_rfl, le_rfl, by norm_num, by module⟩
      · exact ⟨1, 0, by norm_num, le_rfl, by norm_num, by module⟩
      · exact ⟨0, 1, le_rfl, by norm_num, by norm_num, by module⟩
    · intro x hx y hy a b ha hb hab
      rcases hx with ⟨s₁, t₁, hs₁, ht₁, hst₁, rfl⟩
      rcases hy with ⟨s₂, t₂, hs₂, ht₂, hst₂, rfl⟩
      refine ⟨a * s₁ + b * s₂, a * t₁ + b * t₂, by positivity, by positivity, ?_, ?_⟩
      · nlinarith
      · have h1 : a • T.A + b • T.A = T.A := by rw [← add_smul, hab, one_smul]
        calc
          a • (T.A + s₁ • (T.B - T.A) + t₁ • (T.C - T.A)) +
              b • (T.A + s₂ • (T.B - T.A) + t₂ • (T.C - T.A))
            = (a • T.A + b • T.A) + (a * s₁ + b * s₂) • (T.B - T.A) +
                (a * t₁ + b * t₂) • (T.C - T.A) := by module
          _ = T.A + (a * s₁ + b * s₂) • (T.B - T.A) + (a * t₁ + b * t₂) • (T.C - T.A) := by
            rw [h1]
  · rintro x ⟨s, t, hs, ht, hst, rfl⟩
    have hA : T.A ∈ T.region := subset_convexHull ℝ _ (by simp)
    have hB : T.B ∈ T.region := subset_convexHull ℝ _ (by simp)
    have hC : T.C ∈ T.region := subset_convexHull ℝ _ (by simp)
    by_cases hzero : s + t = 0
    · have hs0 : s = 0 := by linarith
      have ht0 : t = 0 := by linarith
      simpa [hs0, ht0] using hA
    · have hpos : 0 < s + t := lt_of_le_of_ne (by linarith) (Ne.symm hzero)
      let M := (s / (s + t)) • T.B + (t / (s + t)) • T.C
      have hM : M ∈ T.region :=
        (convex_convexHull ℝ _) hB hC (div_nonneg hs hpos.le) (div_nonneg ht hpos.le)
          (by rw [← add_div, div_self hpos.ne'])
      have hx_eq : T.A + s • (T.B - T.A) + t • (T.C - T.A) =
          (1 - (s + t)) • T.A + (s + t) • M := by
        simp only [M, smul_add, smul_smul, mul_div_cancel₀ _ hpos.ne']
        module
      rw [hx_eq]
      exact (convex_convexHull ℝ _) hA hM (by linarith) hpos.le (by ring)

/-- The 2-dimensional Lebesgue area of the convex hull of a triangle equals `T.area`. -/
theorem EuclideanTriangle.volume_region_eq_area (T : EuclideanTriangle) :
    (MeasureTheory.volume T.region).toReal = T.area := by
  have himg :
      T.region =
        (fun x : EuclideanSpace ℝ (Fin 2) =>
          T.A + x 0 • (T.B - T.A) + x 1 • (T.C - T.A)) '' stdTriangleSet := by
    rw [T.region_eq_affineSimplex]
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_image, stdTriangleSet]
    constructor
    · rintro ⟨s, t, hs, ht, hst, rfl⟩
      exact ⟨WithLp.toLp 2 ![s, t], ⟨hs, ht, hst⟩, rfl⟩
    · rintro ⟨x, ⟨h0, h1, h01⟩, rfl⟩
      exact ⟨x 0, x 1, h0, h1, h01, rfl⟩
  rw [himg, volume_affine_image, volume_stdTriangleSet, ← ENNReal.ofReal_mul (abs_nonneg _),
    ENNReal.toReal_ofReal (by positivity), EuclideanTriangle.area]
  ring

/-- The midpoint `M` of side `AB`. -/
@[expose] def EuclideanTriangle.medianMidpoint (T : EuclideanTriangle) :
    EuclideanSpace ℝ (Fin 2) :=
  midpoint ℝ T.A T.B

/-- The length `m = dist C M` of the median from `C` to side `AB`. -/
@[expose] def EuclideanTriangle.medianLength (T : EuclideanTriangle) : ℝ :=
  dist T.C T.medianMidpoint

/-- The endpoint on side `CA` of the transversal parallel to `AB` at scale `t` from `C`. -/
@[expose] def EuclideanTriangle.transversalLeft (T : EuclideanTriangle) (t : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  AffineMap.lineMap T.C T.A t

/-- The endpoint on side `CB` of the transversal parallel to `AB` at scale `t` from `C`. -/
@[expose] def EuclideanTriangle.transversalRight (T : EuclideanTriangle) (t : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  AffineMap.lineMap T.C T.B t

/-- The length `d` of the parallel transversal segment at scale `t` from `C`. -/
@[expose] def EuclideanTriangle.transversalLength (T : EuclideanTriangle) (t : ℝ) : ℝ :=
  dist (T.transversalLeft t) (T.transversalRight t)

/-- The similar subtriangle cut off at apex `C` by the parallel transversal at scale `t > 0`. -/
@[expose] def EuclideanTriangle.subtriangle (T : EuclideanTriangle) {t : ℝ} (ht : 0 < t) :
    EuclideanTriangle where
  A := T.transversalLeft t
  B := T.transversalRight t
  C := T.C
  pos_area := by
    have hvec1 : T.transversalRight t - T.transversalLeft t = t • (T.B - T.A) := by
      simp only [EuclideanTriangle.transversalRight, EuclideanTriangle.transversalLeft,
        AffineMap.lineMap_apply_module]
      module
    have hvec2 : T.C - T.transversalLeft t = (-t) • (T.A - T.C) := by
      simp only [EuclideanTriangle.transversalLeft, AffineMap.lineMap_apply_module]
      module
    have hdet :
        (T.transversalRight t - T.transversalLeft t) 0 * (T.C - T.transversalLeft t) 1 -
          (T.transversalRight t - T.transversalLeft t) 1 * (T.C - T.transversalLeft t) 0 =
        t ^ 2 * ((T.B - T.A) 0 * (T.C - T.A) 1 - (T.B - T.A) 1 * (T.C - T.A) 0) := by
      rw [hvec1, hvec2]
      simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_sub, Pi.sub_apply]
      ring
    rw [hdet, abs_mul, abs_of_pos (sq_pos_of_pos ht)]
    have hA := T.pos_area
    nlinarith [sq_pos_of_pos ht]

/-- Apollonius's median formula: the median bisecting side `c` of a triangle with sides `a, b, c`
has length `m = √(2a² + 2b² - c²) / 2`. -/
theorem triangle_median_length (T : EuclideanTriangle) :
    T.medianLength =
      Real.sqrt (2 * T.sideA ^ 2 + 2 * T.sideB ^ 2 - T.sideC ^ 2) / 2 := by
  have hu : ‖T.A - T.C‖ = T.sideB := by
    rw [EuclideanTriangle.sideB, dist_eq_norm]
  have hv : ‖T.B - T.C‖ = T.sideA := by
    rw [EuclideanTriangle.sideA, dist_eq_norm]
  have huv_sub : ‖(T.B - T.C) - (T.A - T.C)‖ = T.sideC := by
    have h : (T.B - T.C) - (T.A - T.C) = T.B - T.A := by module
    rw [h, EuclideanTriangle.sideC, dist_comm, dist_eq_norm]
  have huv_add : ‖(T.A - T.C) + (T.B - T.C)‖ = 2 * T.medianLength := by
    have hmid : T.medianMidpoint - T.C = (1 / 2 : ℝ) • ((T.A - T.C) + (T.B - T.C)) := by
      rw [EuclideanTriangle.medianMidpoint, midpoint_eq_smul_add]
      norm_num
      module
    rw [EuclideanTriangle.medianLength, dist_comm, dist_eq_norm, hmid, norm_smul,
      Real.norm_of_nonneg (by norm_num)]
    ring
  have hpar :
      ‖(T.A - T.C) + (T.B - T.C)‖ ^ 2 + ‖(T.B - T.C) - (T.A - T.C)‖ ^ 2 =
        2 * ‖T.A - T.C‖ ^ 2 + 2 * ‖T.B - T.C‖ ^ 2 := by
    rw [norm_add_sq_real (T.A - T.C) (T.B - T.C), norm_sub_sq_real (T.B - T.C) (T.A - T.C),
      real_inner_comm (T.B - T.C) (T.A - T.C)]
    ring
  rw [hu, hv, huv_sub, huv_add] at hpar
  have hsq : (2 * T.medianLength) ^ 2 = 2 * T.sideA ^ 2 + 2 * T.sideB ^ 2 - T.sideC ^ 2 := by
    linarith
  have hm_nonneg : 0 ≤ 2 * T.medianLength := by
    rw [EuclideanTriangle.medianLength]
    exact mul_nonneg (by norm_num) dist_nonneg
  have hsqrt : 2 * T.medianLength =
      Real.sqrt (2 * T.sideA ^ 2 + 2 * T.sideB ^ 2 - T.sideC ^ 2) := by
    rw [← hsq, Real.sqrt_sq hm_nonneg]
  linarith

/-- The median `CM` divides triangle `ABC` into two subtriangles `AMC` and `MBC` of equal area
`(1 / 2) * T.area`. -/
theorem triangle_median_bisects_area (T : EuclideanTriangle) :
    (1 / 2 : ℝ) *
        |((T.medianMidpoint - T.A) 0 * (T.C - T.A) 1 -
          (T.medianMidpoint - T.A) 1 * (T.C - T.A) 0)| =
      (1 / 2) * T.area ∧
    (1 / 2 : ℝ) *
        |((T.B - T.medianMidpoint) 0 * (T.C - T.medianMidpoint) 1 -
          (T.B - T.medianMidpoint) 1 * (T.C - T.medianMidpoint) 0)| =
      (1 / 2) * T.area := by
  have hmA : T.medianMidpoint - T.A = (1 / 2 : ℝ) • (T.B - T.A) := by
    rw [EuclideanTriangle.medianMidpoint, midpoint_eq_smul_add]
    norm_num
    module
  have hBm : T.B - T.medianMidpoint = (1 / 2 : ℝ) • (T.B - T.A) := by
    rw [EuclideanTriangle.medianMidpoint, midpoint_eq_smul_add]
    norm_num
    module
  have hCm : T.C - T.medianMidpoint = (T.C - T.A) - (1 / 2 : ℝ) • (T.B - T.A) := by
    rw [← hmA]
    module
  constructor
  · rw [hmA]
    simp only [EuclideanTriangle.area, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    have hdet :
        1 / 2 * (T.B - T.A) 0 * (T.C - T.A) 1 - 1 / 2 * (T.B - T.A) 1 * (T.C - T.A) 0 =
        (1 / 2 : ℝ) * ((T.B - T.A) 0 * (T.C - T.A) 1 - (T.B - T.A) 1 * (T.C - T.A) 0) := by
      ring
    rw [hdet, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  · rw [hBm, hCm]
    have hdet :
        ((1 / 2 : ℝ) • (T.B - T.A)) 0 * ((T.C - T.A) - (1 / 2 : ℝ) • (T.B - T.A)) 1 -
          ((1 / 2 : ℝ) • (T.B - T.A)) 1 * ((T.C - T.A) - (1 / 2 : ℝ) • (T.B - T.A)) 0 =
        (1 / 2 : ℝ) * ((T.B - T.A) 0 * (T.C - T.A) 1 - (T.B - T.A) 1 * (T.C - T.A) 0) := by
      simp only [WithLp.ofLp_smul, WithLp.ofLp_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      ring
    rw [EuclideanTriangle.area, hdet, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]

theorem triangle_transversalLength_eq (T : EuclideanTriangle) {t : ℝ} (ht : 0 ≤ t) :
    T.transversalLength t = t * T.sideC := by
  have hvec : T.transversalRight t - T.transversalLeft t = t • (T.B - T.A) := by
    simp only [EuclideanTriangle.transversalRight, EuclideanTriangle.transversalLeft,
      AffineMap.lineMap_apply_module]
    module
  rw [EuclideanTriangle.transversalLength, dist_comm, dist_eq_norm, hvec, norm_smul,
    Real.norm_of_nonneg ht, EuclideanTriangle.sideC, dist_comm, dist_eq_norm]

theorem triangle_subtriangle_area (T : EuclideanTriangle) {t : ℝ} (ht : 0 < t) :
    (T.subtriangle ht).area = t ^ 2 * T.area := by
  have hvec1 : T.transversalRight t - T.transversalLeft t = t • (T.B - T.A) := by
    simp only [EuclideanTriangle.transversalRight, EuclideanTriangle.transversalLeft,
      AffineMap.lineMap_apply_module]
    module
  have hvec2 : T.C - T.transversalLeft t = (-t) • (T.A - T.C) := by
    simp only [EuclideanTriangle.transversalLeft, AffineMap.lineMap_apply_module]
    module
  simp only [EuclideanTriangle.area, EuclideanTriangle.subtriangle]
  have hdet :
      (T.transversalRight t - T.transversalLeft t) 0 * (T.C - T.transversalLeft t) 1 -
        (T.transversalRight t - T.transversalLeft t) 1 * (T.C - T.transversalLeft t) 0 =
      t ^ 2 * ((T.B - T.A) 0 * (T.C - T.A) 1 - (T.B - T.A) 1 * (T.C - T.A) 0) := by
    rw [hvec1, hvec2]
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_sub, Pi.sub_apply]
    ring
  rw [hdet, abs_mul, abs_of_pos (sq_pos_of_pos ht)]
  ring

/-- A parallel transversal at positive scale `t` bisects the triangle's area if and only if
`t = √2 / 2`. -/
theorem triangle_parallel_bisector_iff (T : EuclideanTriangle) {t : ℝ} (ht : 0 < t) :
    (T.subtriangle ht).area = (1 / 2) * T.area ↔ t = Real.sqrt 2 / 2 := by
  rw [triangle_subtriangle_area]
  have hA : T.area ≠ 0 := T.pos_area.ne'
  have hsq2 : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  constructor
  · intro hbisect
    have ht2 : t ^ 2 = (Real.sqrt 2 / 2) ^ 2 := by
      rw [hsq2]
      exact mul_right_cancel₀ hA (by linarith)
    nlinarith [Real.sqrt_nonneg 2]
  · intro hteq
    rw [hteq, hsq2]

/-- A transversal parallel to side `c` of a triangle that cuts off a subtriangle of half the
area has length `d = √2 * c / 2`. -/
theorem triangle_parallel_bisector_length (T : EuclideanTriangle) {t : ℝ} (ht : 0 < t)
    (hbisect : (T.subtriangle ht).area = (1 / 2) * T.area) :
    T.transversalLength t = Real.sqrt 2 * T.sideC / 2 := by
  have ht_eq : t = Real.sqrt 2 / 2 := (triangle_parallel_bisector_iff T ht).mp hbisect
  rw [triangle_transversalLength_eq T ht.le, ht_eq]
  ring

/-- Existence of a parallel area-bisecting transversal inside any triangle, at scale
`t = √2 / 2 ∈ (0, 1)`, with length `√2 * c / 2`. -/
theorem exists_triangle_parallel_bisector (T : EuclideanTriangle) :
    ∃ t : ℝ, ∃ ht : t ∈ Set.Ioo (0 : ℝ) 1,
      (T.subtriangle ht.1).area = (1 / 2) * T.area ∧
      T.transversalLength t = Real.sqrt 2 * T.sideC / 2 := by
  have hpos : (0 : ℝ) < Real.sqrt 2 / 2 := by positivity
  have hlt : Real.sqrt 2 / 2 < 1 := by
    have hsq : Real.sqrt 2 < 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  refine ⟨Real.sqrt 2 / 2, ⟨hpos, hlt⟩, ?_, ?_⟩
  · exact (triangle_parallel_bisector_iff T hpos).mpr rfl
  · rw [triangle_transversalLength_eq T hpos.le]
    ring

/-- A concrete non-degenerate right triangle with legs `4` and `3` and hypotenuse `5`. -/
@[expose] def rightTriangle345 : EuclideanTriangle where
  A := WithLp.toLp 2 ![0, 0]
  B := WithLp.toLp 2 ![4, 0]
  C := WithLp.toLp 2 ![0, 3]
  pos_area := by norm_num

theorem rightTriangle345_area : rightTriangle345.area = 6 := by
  simp only [EuclideanTriangle.area, rightTriangle345, WithLp.ofLp_sub, Pi.sub_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

/-! ### Parallelogram Area, Centroid Bisection, and Diagonal Length Formulas -/

/-- A non-degenerate parallelogram `ABCD` in `EuclideanSpace ℝ (Fin 2)` with base `AB` of length
`b`, slant side `AD` of length `a`, acute angle at `A`, and positive height `h`. -/
@[ext]
structure EuclideanParallelogram where
  /-- Base vertex with acute or right interior angle. -/
  A : EuclideanSpace ℝ (Fin 2)
  /-- Base vertex with obtuse or right interior angle. -/
  B : EuclideanSpace ℝ (Fin 2)
  /-- Top vertex opposite `A`. -/
  C : EuclideanSpace ℝ (Fin 2)
  /-- Top vertex opposite `B`. -/
  D : EuclideanSpace ℝ (Fin 2)
  /-- Parallelogram opposite-side vector identity `C - B = D - A`. -/
  parallelogram_eq : C - B = D - A
  /-- Strictly positive base length `b = dist A B`. -/
  base_pos : 0 < dist A B
  /-- Strictly positive slant side length `a = dist A D`. -/
  side_pos : 0 < dist A D
  /-- Acute or right angle at `A` so `AC` is the long diagonal. -/
  acute_angle : 0 ≤ inner ℝ (D - A) (B - A)
  /-- Non-degeneracy: strictly positive area `|det(B - A, D - A)| > 0`. -/
  pos_area : 0 < |((B - A) 0 * (D - A) 1 - (B - A) 1 * (D - A) 0)|

/-- Base length `b = dist A B` of the parallelogram. -/
@[expose] def EuclideanParallelogram.baseLength (P : EuclideanParallelogram) : ℝ := dist P.A P.B

/-- Slant side length `a = dist A D` of the parallelogram. -/
@[expose] def EuclideanParallelogram.sideLength (P : EuclideanParallelogram) : ℝ := dist P.A P.D

/-- Unit vector along the base `AB`. -/
@[expose] def EuclideanParallelogram.baseUnitVec (P : EuclideanParallelogram) :
    EuclideanSpace ℝ (Fin 2) :=
  P.baseLength⁻¹ • (P.B - P.A)

/-- Unit normal vector perpendicular to the base `AB`. -/
@[expose] def EuclideanParallelogram.heightUnitVec (P : EuclideanParallelogram) :
    EuclideanSpace ℝ (Fin 2) :=
  orthoVec P.baseUnitVec

/-- Altitude `h` of the parallelogram perpendicular to the base `AB`. -/
@[expose] def EuclideanParallelogram.height (P : EuclideanParallelogram) : ℝ :=
  |inner ℝ (P.D - P.A) P.heightUnitVec|

/-- Length `D = dist A C` of the long diagonal joining the acute corners `A` and `C`. -/
@[expose] def EuclideanParallelogram.longDiagonalLength (P : EuclideanParallelogram) : ℝ :=
  dist P.A P.C

/-- Length `dist B D` of the short diagonal joining `B` and `D`. -/
@[expose] def EuclideanParallelogram.shortDiagonalLength (P : EuclideanParallelogram) : ℝ :=
  dist P.B P.D

/-- The centroid `midpoint ℝ A C` of the parallelogram. -/
@[expose] def EuclideanParallelogram.centroid (P : EuclideanParallelogram) :
    EuclideanSpace ℝ (Fin 2) :=
  midpoint ℝ P.A P.C

/-- The 4-vertex `Polygon` associated with a non-degenerate `EuclideanParallelogram`. -/
@[expose] def EuclideanParallelogram.toPolygon (P : EuclideanParallelogram) :
    Polygon (EuclideanSpace ℝ (Fin 2)) 4 :=
  ⟨![P.A, P.B, P.C, P.D]⟩

/-- The filled planar region of a parallelogram, defined as the convex hull of its vertices. -/
@[expose] def EuclideanParallelogram.region (P : EuclideanParallelogram) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  convexHull ℝ ({P.A, P.B, P.C, P.D} : Set (EuclideanSpace ℝ (Fin 2)))

/-- Affine-box parameterization of the convex-hull region of a parallelogram. -/
theorem EuclideanParallelogram.region_eq_affineBox (P : EuclideanParallelogram) :
    P.region =
      {x | ∃ s ∈ Set.Icc (0 : ℝ) 1, ∃ t ∈ Set.Icc (0 : ℝ) 1,
        x = P.A + s • (P.B - P.A) + t • (P.D - P.A)} := by
  have hC : P.C = P.A + (P.B - P.A) + (P.D - P.A) := by
    have h := P.parallelogram_eq
    rw [← h]
    abel
  let S : Set (EuclideanSpace ℝ (Fin 2)) :=
    {x | ∃ s ∈ Set.Icc (0 : ℝ) 1, ∃ t ∈ Set.Icc (0 : ℝ) 1,
      x = P.A + s • (P.B - P.A) + t • (P.D - P.A)}
  apply Set.Subset.antisymm
  · refine convexHull_min ?_ ?_
    · intro x hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact ⟨0, ⟨le_rfl, zero_le_one⟩, 0, ⟨le_rfl, zero_le_one⟩, by module⟩
      · exact ⟨1, ⟨zero_le_one, le_rfl⟩, 0, ⟨le_rfl, zero_le_one⟩, by module⟩
      · exact ⟨1, ⟨zero_le_one, le_rfl⟩, 1, ⟨zero_le_one, le_rfl⟩, by rw [hC]; module⟩
      · exact ⟨0, ⟨le_rfl, zero_le_one⟩, 1, ⟨zero_le_one, le_rfl⟩, by module⟩
    · intro x hx y hy a b ha hb hab
      rcases hx with ⟨s₁, hs₁, t₁, ht₁, rfl⟩
      rcases hy with ⟨s₂, hs₂, t₂, ht₂, rfl⟩
      refine ⟨a * s₁ + b * s₂, ⟨by nlinarith [hs₁.1, hs₂.1], by nlinarith [hs₁.2, hs₂.2]⟩,
        a * t₁ + b * t₂, ⟨by nlinarith [ht₁.1, ht₂.1], by nlinarith [ht₁.2, ht₂.2]⟩, ?_⟩
      have h1 : a • P.A + b • P.A = P.A := by rw [← add_smul, hab, one_smul]
      calc
        a • (P.A + s₁ • (P.B - P.A) + t₁ • (P.D - P.A)) +
            b • (P.A + s₂ • (P.B - P.A) + t₂ • (P.D - P.A))
          = (a • P.A + b • P.A) + (a * s₁ + b * s₂) • (P.B - P.A) +
              (a * t₁ + b * t₂) • (P.D - P.A) := by module
        _ = P.A + (a * s₁ + b * s₂) • (P.B - P.A) + (a * t₁ + b * t₂) • (P.D - P.A) := by
          rw [h1]
  · rintro x ⟨s, hs, t, ht, rfl⟩
    have hA : P.A ∈ P.region := subset_convexHull ℝ _ (by simp)
    have hB : P.B ∈ P.region := subset_convexHull ℝ _ (by simp)
    have hC' : P.C ∈ P.region := subset_convexHull ℝ _ (by simp)
    have hD : P.D ∈ P.region := subset_convexHull ℝ _ (by simp)
    let p := (1 - s) • P.A + s • P.B
    let q := (1 - s) • P.D + s • P.C
    have hp : p ∈ P.region :=
      (convex_convexHull ℝ _) hA hB (by linarith [hs.2]) hs.1 (by ring)
    have hq : q ∈ P.region :=
      (convex_convexHull ℝ _) hD hC' (by linarith [hs.2]) hs.1 (by ring)
    have hcomb : P.A + s • (P.B - P.A) + t • (P.D - P.A) = (1 - t) • p + t • q := by
      simp only [p, q, hC]
      module
    rw [hcomb]
    exact (convex_convexHull ℝ _) hp hq (by linarith [ht.2]) ht.1 (by ring)

theorem parallelogram_norm_baseUnitVec (P : EuclideanParallelogram) :
    ‖P.baseUnitVec‖ = 1 := by
  have hb : 0 < P.baseLength := P.base_pos
  have hBA : ‖P.B - P.A‖ = P.baseLength := by
    rw [EuclideanParallelogram.baseLength, dist_comm, dist_eq_norm]
  rw [EuclideanParallelogram.baseUnitVec, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hb.le),
    hBA, inv_mul_cancel₀ hb.ne']

theorem EuclideanParallelogram.baseLength_mul_height (P : EuclideanParallelogram) :
    P.baseLength * P.height =
      |((P.B - P.A) 0 * (P.D - P.A) 1 - (P.B - P.A) 1 * (P.D - P.A) 0)| := by
  have hb : 0 < P.baseLength := P.base_pos
  have hinner :
      inner ℝ (P.D - P.A) P.heightUnitVec =
        P.baseLength⁻¹ * ((P.B - P.A) 0 * (P.D - P.A) 1 - (P.B - P.A) 1 * (P.D - P.A) 0) := by
    simp only [EuclideanParallelogram.heightUnitVec, EuclideanParallelogram.baseUnitVec,
      PiLp.inner_apply, Fin.sum_univ_two, orthoVec_apply_zero, orthoVec_apply_one,
      WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RCLike.inner_apply, conj_trivial]
    ring
  rw [EuclideanParallelogram.height, hinner, abs_mul, abs_of_pos (inv_pos.mpr hb),
    ← mul_assoc, mul_inv_cancel₀ hb.ne', one_mul]

theorem parallelogram_height_pos (P : EuclideanParallelogram) :
    0 < P.height := by
  have hmul : 0 < P.baseLength * P.height := by
    rw [P.baseLength_mul_height]
    exact P.pos_area
  exact pos_of_mul_pos_right hmul P.base_pos.le

theorem parallelogram_height_le_side (P : EuclideanParallelogram) :
    P.height ≤ P.sideLength := by
  have hnorm_n : ‖P.heightUnitVec‖ = 1 := norm_orthoVec (parallelogram_norm_baseUnitVec P)
  have hDA : ‖P.D - P.A‖ = P.sideLength := by
    rw [EuclideanParallelogram.sideLength, dist_comm, dist_eq_norm]
  calc
    P.height = |inner ℝ (P.D - P.A) P.heightUnitVec| := rfl
    _ ≤ ‖P.D - P.A‖ * ‖P.heightUnitVec‖ := abs_real_inner_le_norm _ _
    _ = P.sideLength := by rw [hDA, hnorm_n, mul_one]

/-- The 2-dimensional Lebesgue area of a parallelogram equals `|det(B - A, D - A)|`. -/
theorem EuclideanParallelogram.volume_region_eq_det (P : EuclideanParallelogram) :
    (MeasureTheory.volume P.region).toReal =
      |((P.B - P.A) 0 * (P.D - P.A) 1 - (P.B - P.A) 1 * (P.D - P.A) 0)| := by
  have himg :
      P.region =
        (fun x : EuclideanSpace ℝ (Fin 2) =>
          P.A + x 0 • (P.B - P.A) + x 1 • (P.D - P.A)) '' PlaneFigure.unitSquare.carrier := by
    rw [P.region_eq_affineBox]
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_image, PlaneFigure.mem_unitSquare_iff]
    constructor
    · rintro ⟨s, hs, t, ht, rfl⟩
      exact ⟨WithLp.toLp 2 ![s, t], ⟨hs.1, hs.2, ht.1, ht.2⟩, rfl⟩
    · rintro ⟨x, ⟨h0, h1, h2, h3⟩, rfl⟩
      exact ⟨x 0, ⟨h0, h1⟩, x 1, ⟨h2, h3⟩, rfl⟩
  rw [himg, volume_affine_image, volume_unitSquare_carrier, mul_one,
    ENNReal.toReal_ofReal (abs_nonneg _)]

/-- The 2-dimensional Lebesgue area of a parallelogram equals `baseLength * height`. -/
theorem EuclideanParallelogram.volume_region_eq_area (P : EuclideanParallelogram) :
    (MeasureTheory.volume P.region).toReal = P.baseLength * P.height := by
  rw [P.volume_region_eq_det, P.baseLength_mul_height]

/-- The filled planar region of a parallelogram is compact. -/
theorem EuclideanParallelogram.isCompact_region (P : EuclideanParallelogram) :
    IsCompact P.region := by
  have himg :
      P.region =
        (fun p : Fin 2 → ℝ =>
          P.A + p 0 • (P.B - P.A) + p 1 • (P.D - P.A)) '' Set.Icc ![0, 0] ![1, 1] := by
    rw [P.region_eq_affineBox]
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_Icc]
    constructor
    · rintro ⟨s, hs, t, ht, rfl⟩
      refine ⟨![s, t], ⟨fun i => ?_, fun i => ?_⟩, rfl⟩ <;>
        fin_cases i <;>
        simpa using (by first | exact hs.1 | exact hs.2 | exact ht.1 | exact ht.2)
    · rintro ⟨p, ⟨hlo, hhi⟩, rfl⟩
      exact ⟨p 0, ⟨by simpa using hlo 0, by simpa using hhi 0⟩,
        p 1, ⟨by simpa using hlo 1, by simpa using hhi 1⟩, rfl⟩
  rw [himg]
  have hcont : Continuous fun p : Fin 2 → ℝ =>
      P.A + p 0 • (P.B - P.A) + p 1 • (P.D - P.A) :=
    (continuous_const.add ((continuous_apply 0).smul continuous_const)).add
      ((continuous_apply 1).smul continuous_const)
  exact isCompact_Icc.image hcont

/-- View a non-degenerate `EuclideanParallelogram` as a bounded measurable `PlaneFigure`. -/
@[expose] def EuclideanParallelogram.toPlaneFigure (P : EuclideanParallelogram) : PlaneFigure where
  carrier := P.region
  measurableSet := P.isCompact_region.isClosed.measurableSet
  bounded := P.isCompact_region.isBounded
  pos_area := by
    rw [P.volume_region_eq_det]
    exact P.pos_area

/-- Any line passing through the centroid of a parallelogram bisects its 2-dimensional Lebesgue
area into two halves of equal measure. -/
theorem parallelogram_line_through_centroid_bisects (P : EuclideanParallelogram)
    {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) :
    (MeasureTheory.volume (P.region ∩ {x | inner ℝ (x - P.centroid) u ≤ 0})).toReal =
      (1 / 2) * (MeasureTheory.volume P.region).toReal ∧
    (MeasureTheory.volume (P.region ∩ {x | 0 ≤ inner ℝ (x - P.centroid) u})).toReal =
      (1 / 2) * (MeasureTheory.volume P.region).toReal := by
  let H₁ := P.region ∩ {x | inner ℝ (x - P.centroid) u ≤ 0}
  let H₂ := P.region ∩ {x | 0 ≤ inner ℝ (x - P.centroid) u}
  let ρ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x => (2 : ℝ) • P.centroid - x
  have h2G : (2 : ℝ) • P.centroid = P.A + P.C := by
    rw [EuclideanParallelogram.centroid, midpoint_eq_smul_add, smul_smul]
    norm_num
  have hC : P.C = P.A + (P.B - P.A) + (P.D - P.A) := by
    have h := P.parallelogram_eq
    rw [← h]
    abel
  have hρ_mem : ∀ x, ρ x ∈ P.region ↔ x ∈ P.region := by
    intro x
    rw [P.region_eq_affineBox]
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨s, hs, t, ht, hρx⟩
      refine ⟨1 - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩,
        1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩
      have hx : x = (2 : ℝ) • P.centroid - ρ x := by dsimp only [ρ]; abel
      rw [hx, hρx, h2G, hC]
      module
    · rintro ⟨s, hs, t, ht, rfl⟩
      refine ⟨1 - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩,
        1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩
      dsimp only [ρ]
      rw [h2G, hC]
      module
  have hpre : ρ ⁻¹' H₁ = H₂ := by
    ext x
    simp only [Set.mem_preimage, H₁, H₂, Set.mem_inter_iff, Set.mem_ofPred_eq, hρ_mem]
    have hsub : ρ x - P.centroid = -(x - P.centroid) := by dsimp only [ρ]; module
    rw [hsub, inner_neg_left, neg_nonpos]
  have hcont : Continuous fun x : EuclideanSpace ℝ (Fin 2) => inner ℝ (x - P.centroid) u :=
    (continuous_id.sub continuous_const).inner continuous_const
  have hH₁_meas : MeasurableSet H₁ :=
    P.toPlaneFigure.measurableSet.inter (isClosed_le hcont continuous_const).measurableSet
  have hH₂_meas : MeasurableSet H₂ :=
    P.toPlaneFigure.measurableSet.inter (isClosed_le continuous_const hcont).measurableSet
  have hmp := measurePreserving_sub_left_plane ((2 : ℝ) • P.centroid)
  have hvol_eq : volume H₂ = volume H₁ := by
    rw [← hpre, hmp.measure_preimage hH₁_meas.nullMeasurableSet]
  have hunion : H₁ ∪ H₂ = P.region := by
    ext x
    simp only [H₁, H₂, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    · intro hx
      rcases le_total (inner ℝ (x - P.centroid) u) 0 with h | h
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨hx, h⟩
  have hinter : H₁ ∩ H₂ = P.region ∩ {x | inner ℝ x u = inner ℝ P.centroid u} := by
    ext x
    simp only [H₁, H₂, Set.mem_inter_iff, Set.mem_ofPred_eq, inner_sub_left, sub_nonpos,
      sub_nonneg]
    constructor
    · rintro ⟨⟨hx, h1⟩, ⟨_, h2⟩⟩
      exact ⟨hx, le_antisymm h1 h2⟩
    · rintro ⟨hx, h⟩
      exact ⟨⟨hx, h.le⟩, ⟨hx, h.ge⟩⟩
  have hzero : volume (P.region ∩ {x | inner ℝ x u = inner ℝ P.centroid u}) = 0 :=
    volume_inter_hyperplane_eq_zero P.toPlaneFigure hu (inner ℝ P.centroid u)
  have hadd : volume P.region = volume H₁ + volume H₂ := by
    have h := measure_union_add_inter H₁ hH₂_meas (μ := volume)
    rw [hunion, hinter, hzero, add_zero] at h
    exact h
  have hH₁_fin : volume H₁ ≠ ⊤ :=
    ne_top_of_le_ne_top P.toPlaneFigure.volume_ne_top (measure_mono Set.inter_subset_left)
  have hsum : (volume P.region).toReal = (volume H₁).toReal + (volume H₁).toReal := by
    rw [hadd, hvol_eq, ENNReal.toReal_add hH₁_fin hH₁_fin]
  have heq_real : (volume H₂).toReal = (volume H₁).toReal := congrArg ENNReal.toReal hvol_eq
  constructor <;> linarith

private theorem parallelogram_proj_base (P : EuclideanParallelogram) :
    inner ℝ (P.D - P.A) P.baseUnitVec = Real.sqrt (P.sideLength ^ 2 - P.height ^ 2) := by
  let e₁ := P.baseUnitVec
  let e₂ := P.heightUnitVec
  let w := P.D - P.A
  have he₁ : ‖e₁‖ = 1 := parallelogram_norm_baseUnitVec P
  have hb : 0 < P.baseLength := P.base_pos
  have hBA_eq : P.B - P.A = P.baseLength • e₁ := by
    simp [e₁, EuclideanParallelogram.baseUnitVec, smul_smul, mul_inv_cancel₀ hb.ne']
  have hw_norm : ‖w‖ ^ 2 = inner ℝ w e₁ ^ 2 + inner ℝ w e₂ ^ 2 := by
    dsimp only [e₂, EuclideanParallelogram.heightUnitVec]
    rw [← real_inner_self_eq_norm_sq, inner_ortho_expansion he₁ w w, sq, sq]
  have ha2 : ‖w‖ ^ 2 = P.sideLength ^ 2 := by
    rw [EuclideanParallelogram.sideLength, dist_comm, dist_eq_norm]
  have hh2 : inner ℝ w e₂ ^ 2 = P.height ^ 2 := by
    simp [EuclideanParallelogram.height, e₂, w, sq_abs]
  have hproj_nonneg : 0 ≤ inner ℝ w e₁ := by
    have hmul : 0 ≤ P.baseLength * inner ℝ w e₁ := by
      have h : inner ℝ w (P.B - P.A) = P.baseLength * inner ℝ w e₁ := by
        rw [hBA_eq, inner_smul_right]
      rw [← h]
      exact P.acute_angle
    exact nonneg_of_mul_nonneg_right hmul hb
  have hsub : P.sideLength ^ 2 - P.height ^ 2 = inner ℝ w e₁ ^ 2 := by
    linarith [ha2, hw_norm, hh2]
  rw [hsub, Real.sqrt_sq hproj_nonneg]

/-- The long diagonal `D` of a parallelogram with sides `a, b` and height `h` satisfies
`D = √(a² + b² + 2b√(a² - h²))`. -/
theorem parallelogram_diagonal_length (P : EuclideanParallelogram) :
    P.longDiagonalLength =
      Real.sqrt
        (P.sideLength ^ 2 + P.baseLength ^ 2 +
          2 * P.baseLength * Real.sqrt (P.sideLength ^ 2 - P.height ^ 2)) := by
  have he₁ : ‖P.baseUnitVec‖ = 1 := parallelogram_norm_baseUnitVec P
  have hb : 0 < P.baseLength := P.base_pos
  have hBA_eq : P.B - P.A = P.baseLength • P.baseUnitVec := by
    simp [EuclideanParallelogram.baseUnitVec, smul_smul, mul_inv_cancel₀ hb.ne']
  have hCA_eq : P.C - P.A = P.baseLength • P.baseUnitVec + (P.D - P.A) := by
    have h1 : P.C - P.A = (P.B - P.A) + (P.C - P.B) := by module
    rw [h1, P.parallelogram_eq, hBA_eq]
  have ha2 : ‖P.D - P.A‖ ^ 2 = P.sideLength ^ 2 := by
    rw [EuclideanParallelogram.sideLength, dist_comm, dist_eq_norm]
  have hD_sq :
      P.longDiagonalLength ^ 2 =
        P.sideLength ^ 2 + P.baseLength ^ 2 +
          2 * P.baseLength * Real.sqrt (P.sideLength ^ 2 - P.height ^ 2) := by
    rw [EuclideanParallelogram.longDiagonalLength, dist_comm, dist_eq_norm, hCA_eq,
      norm_add_sq_real, norm_smul, Real.norm_of_nonneg hb.le, he₁, mul_one, ha2,
      inner_smul_left, RCLike.conj_to_real, real_inner_comm, parallelogram_proj_base]
    ring
  have hD_nonneg : 0 ≤ P.longDiagonalLength := dist_nonneg
  rw [← Real.sqrt_sq hD_nonneg, hD_sq]

/-- The short diagonal of a parallelogram with sides `a, b` and height `h` satisfies
`dist B D = √(a² + b² - 2b√(a² - h²))`. -/
theorem parallelogram_short_diagonal_length (P : EuclideanParallelogram) :
    P.shortDiagonalLength =
      Real.sqrt
        (P.sideLength ^ 2 + P.baseLength ^ 2 -
          2 * P.baseLength * Real.sqrt (P.sideLength ^ 2 - P.height ^ 2)) := by
  have he₁ : ‖P.baseUnitVec‖ = 1 := parallelogram_norm_baseUnitVec P
  have hb : 0 < P.baseLength := P.base_pos
  have hBA_eq : P.B - P.A = P.baseLength • P.baseUnitVec := by
    simp [EuclideanParallelogram.baseUnitVec, smul_smul, mul_inv_cancel₀ hb.ne']
  have hDB_eq : P.D - P.B = (P.D - P.A) - P.baseLength • P.baseUnitVec := by
    have h1 : P.D - P.B = (P.D - P.A) - (P.B - P.A) := by module
    rw [h1, hBA_eq]
  have ha2 : ‖P.D - P.A‖ ^ 2 = P.sideLength ^ 2 := by
    rw [EuclideanParallelogram.sideLength, dist_comm, dist_eq_norm]
  have hD_sq :
      P.shortDiagonalLength ^ 2 =
        P.sideLength ^ 2 + P.baseLength ^ 2 -
          2 * P.baseLength * Real.sqrt (P.sideLength ^ 2 - P.height ^ 2) := by
    rw [EuclideanParallelogram.shortDiagonalLength, dist_comm, dist_eq_norm, hDB_eq,
      norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hb.le, he₁, mul_one, ha2,
      inner_smul_right, parallelogram_proj_base]
    ring
  have hD_nonneg : 0 ≤ P.shortDiagonalLength := dist_nonneg
  rw [← Real.sqrt_sq hD_nonneg, hD_sq]

/-- The two diagonals `AC` and `BD` of a parallelogram bisect each other at the centroid. -/
theorem parallelogram_centroid_eq_midpoints (P : EuclideanParallelogram) :
    P.centroid = midpoint ℝ P.B P.D := by
  have hAC : P.C = P.B + (P.D - P.A) := by
    have h := P.parallelogram_eq
    rw [← h]
    abel
  rw [EuclideanParallelogram.centroid, midpoint_eq_smul_add, midpoint_eq_smul_add, hAC]
  congr 1
  abel

/-- A concrete non-degenerate parallelogram with base `b = 5`, slant side `a = 5`,
height `h = 4`, area `20`, and long diagonal `D = √80`. -/
@[expose] def standardParallelogram : EuclideanParallelogram where
  A := WithLp.toLp 2 ![0, 0]
  B := WithLp.toLp 2 ![5, 0]
  C := WithLp.toLp 2 ![8, 4]
  D := WithLp.toLp 2 ![3, 4]
  parallelogram_eq := by
    ext i
    fin_cases i <;> norm_num
  base_pos := by
    rw [dist_comm, dist_eq_norm, EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_two, WithLp.ofLp_sub, Pi.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Real.norm_eq_abs]
    norm_num
  side_pos := by
    rw [dist_comm, dist_eq_norm, EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_two, WithLp.ofLp_sub, Pi.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Real.norm_eq_abs]
    norm_num
  acute_angle := by
    simp only [PiLp.inner_apply, Fin.sum_univ_two, WithLp.ofLp_sub, Pi.sub_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]
    norm_num
  pos_area := by norm_num

/-- Non-vacuity witness: `standardParallelogram` has 2-dimensional Lebesgue area `20`. -/
theorem standardParallelogram_area :
    (MeasureTheory.volume standardParallelogram.region).toReal = 20 := by
  rw [standardParallelogram.volume_region_eq_det]
  simp only [standardParallelogram, WithLp.ofLp_sub, Pi.sub_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  norm_num

end Papers.arxiv_2211_11139
