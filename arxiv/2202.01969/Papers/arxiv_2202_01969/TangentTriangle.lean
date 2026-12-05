module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seyed Amir Tafrishi, Ankit A. Ravankar,
   Jose Salazar, Yasuhisa Hirata, "A Novel Assistive Controller Based on Differential Geometry
   for Users of the Differential-Drive Wheeled Mobile Robots", arXiv:2202.01969 (v1),
   https://arxiv.org/abs/2202.01969. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Geometry.Euclidean.Incenter.Basic
public import Mathlib.Geometry.Euclidean.Volume.Def
public import Papers.arxiv_2202_01969.Defs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Geometry.Euclidean.Volume.Triangle

/-!
# Canonical Tangent Isosceles Triangle and Incircle Radius

This module constructs the planar tangent isosceles triangle associated with virtual wheel radius
$R_v > 0$ and steering angle $\theta \in (0, \pi/2)$ as an `Affine.Triangle` in
`EuclideanSpace ℝ (Fin 2)`, computes its exact `Affine.Simplex.inradius`, and identifies it with
both the Heron radical in `curvatureRadiusRi` and the trigonometric ratio
$R_v \sin\theta / (1 + \sin\theta)$.

## Main declarations

* `Papers.arxiv_2202_01969.tangentTriangle`: the tangent isosceles `Affine.Triangle` in
  `EuclideanSpace ℝ (Fin 2)` with apex $(0, R_v)$ and base vertices $(\pm R_v \tan\theta, 0)$.
* `Papers.arxiv_2202_01969.tangentTriangle_inradius_eq`,
  `Papers.arxiv_2202_01969.tangentTriangle_inradius_eq_heron`,
  `Papers.arxiv_2202_01969.curvatureRadiusRi_eq_div_add_inradius`,
  `Papers.arxiv_2202_01969.curvatureRadiusRi_eq_sin_div`: identification of the Euclidean
  simplex inradius with $R_v \sin\theta / (1 + \sin\theta)$ and closed-form formula for
  `curvatureRadiusRi`.

## Source correspondence

* `Motion_Dar_Differential_Arxiv.tex` (`arXiv:2202.01969v1`), Section IV,
  , , and
  .

## Formalization Notes

* None in the positive-angle Euclidean triangle construction (`0 < θ < π / 2`); negative-angle
  symmetry and corner regularity at `0` are analyzed in `IncircleGeometry`.
-/

public section

noncomputable section

namespace Papers.arxiv_2202_01969

open scoped RealInnerProductSpace

/-! ### Canonical Tangent Isosceles Triangle and Incircle Radius -/

private theorem tangentTriangle_affineIndependent {R_v θ : ℝ} (hR : 0 < R_v) (hθ₀ : 0 < θ)
    (hθ₁ : θ < Real.pi / 2) :
    AffineIndependent ℝ
      (fun i : Fin 3 ↦
        match i with
        | 0 => (WithLp.toLp 2 ![0, R_v] : EuclideanSpace ℝ (Fin 2))
        | 1 => WithLp.toLp 2 ![-R_v * Real.tan θ, 0]
        | 2 => WithLp.toLp 2 ![R_v * Real.tan θ, 0]) := by
  rw [affineIndependent_iff_of_fintype]
  intro w hw hsum
  have htan : 0 < Real.tan θ := Real.tan_pos_of_pos_of_lt_pi_div_two hθ₀ hθ₁
  have hrtan : 0 < R_v * Real.tan θ := mul_pos hR htan
  have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hsum
  have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hsum
  simp only [Fin.sum_univ_three,
    Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hw
      (WithLp.toLp 2 ![0, R_v] : EuclideanSpace ℝ (Fin 2)),
    Finset.weightedVSubOfPoint_apply, vsub_eq_sub, PiLp.add_apply, PiLp.smul_apply,
    PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul,
    PiLp.zero_apply] at h0 h1
  have hw_eq : w 1 = w 2 := by
    have hmul : (w 2 - w 1) * (R_v * Real.tan θ) = 0 := by linarith
    rcases mul_eq_zero.mp hmul with hsub | hpos
    · linarith
    · linarith
  have hw12 : w 1 + w 2 = 0 := by
    have hmul : (w 1 + w 2) * R_v = 0 := by linarith
    rcases mul_eq_zero.mp hmul with hadd | _
    · exact hadd
    · linarith
  have hw1 : w 1 = 0 := by linarith
  have hw2 : w 2 = 0 := by linarith
  have hw0 : w 0 = 0 := by
    rw [Fin.sum_univ_three] at hw
    linarith
  intro i
  fin_cases i <;> assumption

/-- Canonical tangent isosceles triangle in `EuclideanSpace ℝ (Fin 2)` with apex $(0, R_v)$ and
base vertices $(\pm R_v \tan\theta, 0)$ for $R_v > 0$ and $\theta \in (0, \pi/2)$. -/
def tangentTriangle {R_v θ : ℝ} (hR : 0 < R_v) (hθ₀ : 0 < θ) (hθ₁ : θ < Real.pi / 2) :
    Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) where
  points
    | 0 => WithLp.toLp 2 ![0, R_v]
    | 1 => WithLp.toLp 2 ![-R_v * Real.tan θ, 0]
    | 2 => WithLp.toLp 2 ![R_v * Real.tan θ, 0]
  independent := tangentTriangle_affineIndependent hR hθ₀ hθ₁

@[simp]
theorem tangentTriangle_points_zero {R_v θ : ℝ} (hR : 0 < R_v) (hθ₀ : 0 < θ)
    (hθ₁ : θ < Real.pi / 2) :
    (tangentTriangle hR hθ₀ hθ₁).points 0 = WithLp.toLp 2 ![0, R_v] := by
  rfl

@[simp]
theorem tangentTriangle_points_one {R_v θ : ℝ} (hR : 0 < R_v) (hθ₀ : 0 < θ)
    (hθ₁ : θ < Real.pi / 2) :
    (tangentTriangle hR hθ₀ hθ₁).points 1 = WithLp.toLp 2 ![-R_v * Real.tan θ, 0] := by
  rfl

@[simp]
theorem tangentTriangle_points_two {R_v θ : ℝ} (hR : 0 < R_v) (hθ₀ : 0 < θ)
    (hθ₁ : θ < Real.pi / 2) :
    (tangentTriangle hR hθ₀ hθ₁).points 2 = WithLp.toLp 2 ![R_v * Real.tan θ, 0] := by
  rfl

private theorem dist_euclid2_eq_sqrt (a b : EuclideanSpace ℝ (Fin 2)) :
    dist a b = Real.sqrt ((a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

/-- Slant side length $r_i = R_v / \cos\theta$ between the apex and the left base vertex of
`tangentTriangle`. -/
theorem tangentTriangle_dist_zero_one {R_v θ : ℝ} (hR : 0 < R_v) (hθ₀ : 0 < θ)
    (hθ₁ : θ < Real.pi / 2) :
    dist ((tangentTriangle hR hθ₀ hθ₁).points 0) ((tangentTriangle hR hθ₀ hθ₁).points 1) =
      R_v / Real.cos θ := by
  have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ₁⟩
  rw [dist_euclid2_eq_sqrt]
  simp only [tangentTriangle_points_zero, tangentTriangle_points_one, Matrix.cons_val_zero,
    Matrix.cons_val_one, sub_zero, zero_sub, neg_mul, neg_neg]
  have hid : (R_v * Real.tan θ) ^ 2 + R_v ^ 2 = (R_v / Real.cos θ) ^ 2 := by
    rw [Real.tan_eq_sin_div_cos]
    have hpyth := Real.sin_sq_add_cos_sq θ
    field_simp
    nlinarith
  rw [hid, Real.sqrt_sq (by positivity)]

/-- Slant side length $r_i = R_v / \cos\theta$ between the apex and the right base vertex of
`tangentTriangle`. -/
theorem tangentTriangle_dist_zero_two {R_v θ : ℝ} (hR : 0 < R_v) (hθ₀ : 0 < θ)
    (hθ₁ : θ < Real.pi / 2) :
    dist ((tangentTriangle hR hθ₀ hθ₁).points 0) ((tangentTriangle hR hθ₀ hθ₁).points 2) =
      R_v / Real.cos θ := by
  have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ₁⟩
  rw [dist_euclid2_eq_sqrt]
  simp only [tangentTriangle_points_zero, tangentTriangle_points_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, sub_zero, zero_sub, even_two, Even.neg_pow]
  have hid : (R_v * Real.tan θ) ^ 2 + R_v ^ 2 = (R_v / Real.cos θ) ^ 2 := by
    rw [Real.tan_eq_sin_div_cos]
    have hpyth := Real.sin_sq_add_cos_sq θ
    field_simp
    nlinarith
  rw [hid, Real.sqrt_sq (by positivity)]

/-- Base length $l_i = 2 R_v \tan\theta$ between the two base vertices of `tangentTriangle`. -/
theorem tangentTriangle_dist_one_two {R_v θ : ℝ} (hR : 0 < R_v) (hθ₀ : 0 < θ)
    (hθ₁ : θ < Real.pi / 2) :
    dist ((tangentTriangle hR hθ₀ hθ₁).points 1) ((tangentTriangle hR hθ₀ hθ₁).points 2) =
      2 * R_v * Real.tan θ := by
  have htan : 0 < Real.tan θ := Real.tan_pos_of_pos_of_lt_pi_div_two hθ₀ hθ₁
  rw [dist_euclid2_eq_sqrt]
  simp only [tangentTriangle_points_one, tangentTriangle_points_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    add_zero]
  have hid : (-R_v * Real.tan θ - R_v * Real.tan θ) ^ 2 = (2 * R_v * Real.tan θ) ^ 2 := by ring
  rw [hid, Real.sqrt_sq (by positivity)]

/-- Half the perimeter of `tangentTriangle` equals `incircleSemiperimeter R_v θ`. -/
theorem tangentTriangle_semiperimeter_eq {R_v θ : ℝ} (hR : 0 < R_v) (hθ₀ : 0 < θ)
    (hθ₁ : θ < Real.pi / 2) :
    (dist ((tangentTriangle hR hθ₀ hθ₁).points 0) ((tangentTriangle hR hθ₀ hθ₁).points 1) +
      dist ((tangentTriangle hR hθ₀ hθ₁).points 0) ((tangentTriangle hR hθ₀ hθ₁).points 2) +
      dist ((tangentTriangle hR hθ₀ hθ₁).points 1) ((tangentTriangle hR hθ₀ hθ₁).points 2)) / 2 =
      incircleSemiperimeter R_v θ := by
  rw [tangentTriangle_dist_zero_one, tangentTriangle_dist_zero_two, tangentTriangle_dist_one_two,
    incircleSemiperimeter_def, abs_of_pos hθ₀]
  ring

/-- The altitude foot from the apex of `tangentTriangle` onto its horizontal base is the origin
$(0, 0)$. -/
theorem tangentTriangle_altitudeFoot_zero {R_v θ : ℝ} (hR : 0 < R_v) (hθ₀ : 0 < θ)
    (hθ₁ : θ < Real.pi / 2) :
    (tangentTriangle hR hθ₀ hθ₁).altitudeFoot 0 = WithLp.toLp 2 ![0, 0] := by
  set t := tangentTriangle hR hθ₀ hθ₁
  set q : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
  have hf0 : (t.faceOpposite 0).points ⟨0, by decide⟩ = t.points 1 :=
    t.faceOpposite_point_eq_point_succAbove 0 0
  have hf1 : (t.faceOpposite 0).points ⟨1, by decide⟩ = t.points 2 :=
    t.faceOpposite_point_eq_point_succAbove 0 1
  have hm0 : t.points 1 ∈ affineSpan ℝ (Set.range (t.faceOpposite 0).points) := by
    rw [← hf0]
    exact mem_affineSpan ℝ (Set.mem_range_self _)
  have hm1 : t.points 2 ∈ affineSpan ℝ (Set.range (t.faceOpposite 0).points) := by
    rw [← hf1]
    exact mem_affineSpan ℝ (Set.mem_range_self _)
  have hq_eq : q = (1 / 2 : ℝ) • (t.points 2 -ᵥ t.points 1) +ᵥ t.points 1 := by
    ext i
    fin_cases i <;>
      simp [q, t, vsub_eq_sub, Matrix.cons_val_zero, Matrix.cons_val_one];
      ring
  have hq_mem : q ∈ affineSpan ℝ (Set.range (t.faceOpposite 0).points) := by
    rw [hq_eq]
    exact AffineSubspace.vadd_mem_of_mem_direction
      (Submodule.smul_mem (affineSpan ℝ (Set.range (t.faceOpposite 0).points)).direction
        (1 / 2 : ℝ) (AffineSubspace.vsub_mem_direction hm1 hm0)) hm0
  have hspan_le :
      (affineSpan ℝ (Set.range (t.faceOpposite 0).points)).direction ≤
        Submodule.span ℝ {t.points 2 -ᵥ t.points 1} := by
    rw [direction_affineSpan, vectorSpan_def, Submodule.span_le]
    rintro v ⟨a, ha, b, hb, rfl⟩
    rcases ha with ⟨i, rfl⟩
    rcases hb with ⟨j, rfl⟩
    fin_cases i <;> fin_cases j
    · simp
    · dsimp only
      rw [hf0, hf1]
      rw [← neg_vsub_eq_vsub_rev (t.points 2) (t.points 1)]
      exact Submodule.neg_mem (Submodule.span ℝ {t.points 2 -ᵥ t.points 1})
        (Submodule.subset_span (Set.mem_singleton _))
    · dsimp only
      rw [hf0, hf1]
      exact Submodule.subset_span (Set.mem_singleton _)
    · simp
  have hortho :
      t.points 0 -ᵥ q ∈ (affineSpan ℝ (Set.range (t.faceOpposite 0).points)).directionᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    rcases Submodule.mem_span_singleton.mp (hspan_le hu) with ⟨c, rfl⟩
    rw [real_inner_smul_left, PiLp.inner_apply, Fin.sum_univ_two]
    simp [t, q, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [Affine.Simplex.altitudeFoot, Affine.Simplex.orthogonalProjectionSpan,
    EuclideanGeometry.coe_orthogonalProjection_eq_iff_mem]
  exact ⟨hq_mem, hortho⟩

/-- The altitude length from the apex of `tangentTriangle` to its base is $R_v$. -/
theorem tangentTriangle_height_zero {R_v θ : ℝ} (hR : 0 < R_v) (hθ₀ : 0 < θ)
    (hθ₁ : θ < Real.pi / 2) :
    (tangentTriangle hR hθ₀ hθ₁).height 0 = R_v := by
  rw [Affine.Simplex.height, tangentTriangle_altitudeFoot_zero, dist_euclid2_eq_sqrt]
  simp only [tangentTriangle_points_zero, Matrix.cons_val_zero, Matrix.cons_val_one, sub_self,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, zero_add]
  exact Real.sqrt_sq hR.le

/-- The Euclidean area (`Affine.Simplex.volume`) of `tangentTriangle` is $R_v^2 \tan\theta$. -/
theorem tangentTriangle_volume_eq {R_v θ : ℝ} (hR : 0 < R_v) (hθ₀ : 0 < θ)
    (hθ₁ : θ < Real.pi / 2) :
    (tangentTriangle hR hθ₀ hθ₁).volume = R_v ^ 2 * Real.tan θ := by
  rw [(tangentTriangle hR hθ₀ hθ₁).volume_eq_height_mul (i₁ := 0) (i₂ := 1) (i₃ := 2)
    (by decide) (by decide) (by decide),
    tangentTriangle_height_zero, tangentTriangle_dist_one_two]
  ring

/-- The altitude length from vertex 1 of `tangentTriangle` to the opposite slant side is
$2 R_v \sin\theta$. -/
theorem tangentTriangle_height_one {R_v θ : ℝ} (hR : 0 < R_v) (hθ₀ : 0 < θ)
    (hθ₁ : θ < Real.pi / 2) :
    (tangentTriangle hR hθ₀ hθ₁).height 1 = 2 * R_v * Real.sin θ := by
  have hcos : Real.cos θ ≠ 0 := (Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ₁⟩).ne'
  have hvol := (tangentTriangle hR hθ₀ hθ₁).volume_eq_height_mul (i₁ := 1) (i₂ := 0) (i₃ := 2)
    (by decide) (by decide) (by decide)
  rw [tangentTriangle_volume_eq, tangentTriangle_dist_zero_two, Real.tan_eq_sin_div_cos] at hvol
  have hRne : R_v ≠ 0 := hR.ne'
  field_simp at hvol
  linarith

/-- The altitude length from vertex 2 of `tangentTriangle` to the opposite slant side is
$2 R_v \sin\theta$. -/
theorem tangentTriangle_height_two {R_v θ : ℝ} (hR : 0 < R_v) (hθ₀ : 0 < θ)
    (hθ₁ : θ < Real.pi / 2) :
    (tangentTriangle hR hθ₀ hθ₁).height 2 = 2 * R_v * Real.sin θ := by
  have hcos : Real.cos θ ≠ 0 := (Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ₁⟩).ne'
  have hvol := (tangentTriangle hR hθ₀ hθ₁).volume_eq_height_mul (i₁ := 2) (i₂ := 0) (i₃ := 1)
    (by decide) (by decide) (by decide)
  rw [tangentTriangle_volume_eq, tangentTriangle_dist_zero_one, Real.tan_eq_sin_div_cos] at hvol
  have hRne : R_v ≠ 0 := hR.ne'
  field_simp at hvol
  linarith

/-- The canonical Mathlib incircle radius (`Affine.Simplex.inradius`) of `tangentTriangle` equals
$R_v \sin\theta / (1 + \sin\theta)$. -/
theorem tangentTriangle_inradius_eq {R_v θ : ℝ} (hR : 0 < R_v) (hθ₀ : 0 < θ)
    (hθ₁ : θ < Real.pi / 2) :
    (tangentTriangle hR hθ₀ hθ₁).inradius = R_v * Real.sin θ / (1 + Real.sin θ) := by
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ₀ (by linarith [Real.pi_pos])
  rw [Affine.Simplex.inradius_eq_abs_inv_sum, Fin.sum_univ_three]
  simp only [Affine.Simplex.excenterWeightsUnnorm_empty_apply, tangentTriangle_height_zero,
    tangentTriangle_height_one, tangentTriangle_height_two]
  have hsum :
      R_v⁻¹ + (2 * R_v * Real.sin θ)⁻¹ + (2 * R_v * Real.sin θ)⁻¹ =
        (1 + Real.sin θ) / (R_v * Real.sin θ) := by
    field_simp
    ring
  rw [hsum, inv_div, abs_of_pos (by positivity)]

private theorem herons_incircle_radical_eq {R_v x : ℝ} (hR : 0 ≤ R_v) (hx₀ : 0 ≤ x)
    (hx₁ : x < Real.pi / 2) :
    let r_i := R_v / Real.cos x
    let l_i := 2 * R_v * Real.tan x
    let s_i := (2 * r_i + l_i) / 2
    Real.sqrt ((s_i - r_i) ^ 2 * (s_i - l_i) / s_i) = R_v * Real.sin x / (1 + Real.sin x) := by
  intro r_i l_i s_i
  have hcos : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith, hx₁⟩
  have hsin₀ : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi hx₀ (by linarith [Real.pi_pos])
  have hpi2 : Real.pi / 2 ≤ Real.pi / 2 := le_rfl
  have hsin₁ : Real.sin x < 1 := by
    rw [← Real.sin_pi_div_two]
    exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) hpi2 hx₁
  have h1s : 0 < 1 + Real.sin x := by linarith
  have hcos2 : Real.cos x ^ 2 = 1 - Real.sin x ^ 2 := by linarith [Real.sin_sq_add_cos_sq x]
  have hrad :
      (s_i - r_i) ^ 2 * (s_i - l_i) / s_i = (R_v * Real.sin x / (1 + Real.sin x)) ^ 2 := by
    dsimp only [s_i, r_i, l_i]
    rw [Real.tan_eq_sin_div_cos]
    field_simp
    rw [hcos2]
    ring
  rw [hrad, Real.sqrt_sq (by positivity)]

/-- Heron-formula identification of the incircle radius of `tangentTriangle`. -/
theorem tangentTriangle_inradius_eq_heron {R_v θ : ℝ} (hR : 0 < R_v) (hθ₀ : 0 < θ)
    (hθ₁ : θ < Real.pi / 2) :
    (tangentTriangle hR hθ₀ hθ₁).inradius =
      Real.sqrt
        ((incircleSemiperimeter R_v θ - R_v / Real.cos |θ|) ^ 2 *
          (incircleSemiperimeter R_v θ - 2 * R_v * Real.tan |θ|) /
            incircleSemiperimeter R_v θ) := by
  rw [tangentTriangle_inradius_eq, incircleSemiperimeter_def, abs_of_pos hθ₀,
    herons_incircle_radical_eq hR.le hθ₀.le hθ₁]

/-- For $\theta \in (0, \pi/2)$, `curvatureRadiusRi R_v μ_r θ` decomposes as $R_v / \mu_r$ plus the
Euclidean incircle radius of `tangentTriangle`. -/
theorem curvatureRadiusRi_eq_div_add_inradius {R_v μ_r θ : ℝ} (hR : 0 < R_v) (hθ₀ : 0 < θ)
    (hθ₁ : θ < Real.pi / 2) :
    curvatureRadiusRi R_v μ_r θ = R_v / μ_r + (tangentTriangle hR hθ₀ hθ₁).inradius := by
  rw [curvatureRadiusRi_def, tangentTriangle_inradius_eq_heron]

/-! ### Closed-Form Formula, Symmetry, Monotonicity, and Sharp Bounds -/

/-- Closed-form trigonometric identity $R_i(\varphi) = R_v / \mu_r + R_v \sin|\varphi| /
(1 + \sin|\varphi|)$ for $R_v \ge 0$ and $|\varphi| < \pi/2$. -/
theorem curvatureRadiusRi_eq_sin_div {R_v μ_r φ : ℝ} (hR : 0 ≤ R_v) (hφ : |φ| < Real.pi / 2) :
    curvatureRadiusRi R_v μ_r φ = R_v / μ_r + R_v * Real.sin |φ| / (1 + Real.sin |φ|) := by
  rw [curvatureRadiusRi_def, incircleSemiperimeter_def,
    herons_incircle_radical_eq hR (abs_nonneg φ) hφ]


end Papers.arxiv_2202_01969

end
