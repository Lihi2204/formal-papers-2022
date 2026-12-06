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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Geometry.Polygon.Basic
public import Mathlib.LinearAlgebra.AffineSpace.Midpoint
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Order.Interval.Set.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Transversal and Midpoint Bisectors of Trapezoids in Babylonian Mathematics

This module formalizes the geometric constructions and algebraic bisection theorems for trapezoids
in the Babylonian vertical-base orientation, using planar coordinates in
`EuclideanSpace ℝ (Fin 2)`, four-vertex `Polygon (EuclideanSpace ℝ (Fin 2)) 4`, and two-dimensional
Lebesgue measure `MeasureTheory.volume`:

- **`EuclideanTrapezoid` and `RightTrapezoid`**: planar trapezoids `ABCD` with parallel vertical
  bases `AD` (left, at `x = 0`, of length `a > 0`) and `BC` (right, at `x = h`, of length `b > 0`),
  together with the closed planar region `region` and proof that its two-dimensional Lebesgue
  measure equals `(a + b) * h / 2`.
- **Transversal bisector formula**: for a transversal segment `EF` parallel to the bases at
  horizontal distance `h₂ = x` from `AD` and `h₁ = h - x` from `BC`, equal-area bisection yields
  the height ratios `h₂ / h = (a + b) / (2 * (a + d))` and `h₁ / h = (a + b) / (2 * (b + d))`,
  from which `h₁ / h + h₂ / h = 1` implies the Babylonian formula `d = √((a² + b²) / 2)`.
- **Midpoint-joining bisector**: for a right trapezoid with oblique side `c`, joining the
  midpoints of the two parallel bases produces two sub-trapezoids of equal area `(h / 4) * (a + b)`
  and a dividing segment of length `d = √(h² + ((a - b) / 2)²) = √(c² - 3 * ((a - b) / 2)²)`.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2211_11139

open MeasureTheory Set

/-- Construct a point in the Euclidean plane `EuclideanSpace ℝ (Fin 2)` from Cartesian coordinates
`(x, y)`. -/
@[expose] def mkPoint (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x, y]

@[simp]
theorem mkPoint_zero (x y : ℝ) : mkPoint x y 0 = x := rfl

@[simp]
theorem mkPoint_one (x y : ℝ) : mkPoint x y 1 = y := rfl

/-- A planar trapezoid `ABCD` in Babylonian orientation (`EuclideanSpace ℝ (Fin 2)`), with
vertical left base `AD` at `x = 0` of length `baseLeft` and vertical right base `BC` at
`x = height` of length `baseRight`. -/
@[ext]
structure EuclideanTrapezoid where
  /-- Length `a` of the left vertical base `AD` at `x = 0`. -/
  baseLeft : ℝ
  /-- Length `b` of the right vertical base `BC` at `x = height`. -/
  baseRight : ℝ
  /-- Horizontal distance `h` between the two parallel vertical bases. -/
  height : ℝ
  /-- Vertical coordinate of the bottom-left vertex `A`. -/
  yA : ℝ
  /-- Vertical coordinate of the bottom-right vertex `B`. -/
  yB : ℝ
  /-- Positivity of the left base length. -/
  baseLeft_pos : 0 < baseLeft
  /-- Positivity of the right base length. -/
  baseRight_pos : 0 < baseRight
  /-- Positivity of the horizontal height. -/
  height_pos : 0 < height

namespace EuclideanTrapezoid

/-- Bottom-left vertex `A = (0, yA)`. -/
@[expose] def vertexA (T : EuclideanTrapezoid) : EuclideanSpace ℝ (Fin 2) :=
  mkPoint 0 T.yA

/-- Bottom-right vertex `B = (height, yB)`. -/
@[expose] def vertexB (T : EuclideanTrapezoid) : EuclideanSpace ℝ (Fin 2) :=
  mkPoint T.height T.yB

/-- Top-right vertex `C = (height, yB + baseRight)`. -/
@[expose] def vertexC (T : EuclideanTrapezoid) : EuclideanSpace ℝ (Fin 2) :=
  mkPoint T.height (T.yB + T.baseRight)

/-- Top-left vertex `D = (0, yA + baseLeft)`. -/
@[expose] def vertexD (T : EuclideanTrapezoid) : EuclideanSpace ℝ (Fin 2) :=
  mkPoint 0 (T.yA + T.baseLeft)

/-- Representation of the trapezoid `ABCD` as a four-vertex polygon in
`EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def toPolygon (T : EuclideanTrapezoid) : Polygon (EuclideanSpace ℝ (Fin 2)) 4 where
  vertices := ![T.vertexA, T.vertexB, T.vertexC, T.vertexD]

@[simp]
theorem toPolygon_zero (T : EuclideanTrapezoid) : T.toPolygon 0 = T.vertexA := rfl

@[simp]
theorem toPolygon_one (T : EuclideanTrapezoid) : T.toPolygon 1 = T.vertexB := rfl

@[simp]
theorem toPolygon_two (T : EuclideanTrapezoid) : T.toPolygon 2 = T.vertexC := rfl

@[simp]
theorem toPolygon_three (T : EuclideanTrapezoid) : T.toPolygon 3 = T.vertexD := rfl

/-- The four edges of `T.toPolygon` connect distinct consecutive vertices. -/
theorem toPolygon_hasNondegenerateEdges (T : EuclideanTrapezoid) :
    T.toPolygon.HasNondegenerateEdges := by
  intro i
  fin_cases i <;> intro h
  · have h0 := congr_arg (fun p : EuclideanSpace ℝ (Fin 2) => p 0) h
    simp [toPolygon, vertexA, vertexB] at h0
    linarith [T.height_pos]
  · have h1 := congr_arg (fun p : EuclideanSpace ℝ (Fin 2) => p 1) h
    simp [toPolygon, vertexB, vertexC] at h1
    linarith [T.baseRight_pos]
  · have h0 := congr_arg (fun p : EuclideanSpace ℝ (Fin 2) => p 0) h
    simp [toPolygon, vertexC, vertexD] at h0
    linarith [T.height_pos]
  · have h1 := congr_arg (fun p : EuclideanSpace ℝ (Fin 2) => p 1) h
    simp [toPolygon, vertexD, vertexA] at h1
    linarith [T.baseLeft_pos]

/-- Linear ordinate along the bottom edge `AB` at horizontal coordinate `x`. -/
@[expose] def lowerEdge (T : EuclideanTrapezoid) (x : ℝ) : ℝ :=
  (1 - x / T.height) * T.yA + (x / T.height) * T.yB

/-- Linear ordinate along the top edge `DC` at horizontal coordinate `x`. -/
@[expose] def upperEdge (T : EuclideanTrapezoid) (x : ℝ) : ℝ :=
  (1 - x / T.height) * (T.yA + T.baseLeft) + (x / T.height) * (T.yB + T.baseRight)

@[simp]
theorem lowerEdge_zero (T : EuclideanTrapezoid) : T.lowerEdge 0 = T.yA := by
  change (1 - 0 / T.height) * T.yA + (0 / T.height) * T.yB = T.yA
  simp

@[simp]
theorem lowerEdge_height (T : EuclideanTrapezoid) : T.lowerEdge T.height = T.yB := by
  have hh : T.height ≠ 0 := ne_of_gt T.height_pos
  simp [lowerEdge, div_self hh]

@[simp]
theorem upperEdge_zero (T : EuclideanTrapezoid) : T.upperEdge 0 = T.yA + T.baseLeft := by
  change (1 - 0 / T.height) * (T.yA + T.baseLeft) + (0 / T.height) * (T.yB + T.baseRight) =
    T.yA + T.baseLeft
  simp

@[simp]
theorem upperEdge_height (T : EuclideanTrapezoid) :
    T.upperEdge T.height = T.yB + T.baseRight := by
  have hh : T.height ≠ 0 := ne_of_gt T.height_pos
  simp [upperEdge, div_self hh]

/-- Closed planar region bounded by the vertical bases `AD`, `BC` and the oblique edges
`AB`, `DC`. -/
@[expose] def region (T : EuclideanTrapezoid) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | 0 ≤ p 0 ∧ p 0 ≤ T.height ∧ T.lowerEdge (p 0) ≤ p 1 ∧ p 1 ≤ T.upperEdge (p 0)}

/-- Classical trapezoid area `(a + b) * h / 2`. -/
@[expose] def area (T : EuclideanTrapezoid) : ℝ :=
  (T.baseLeft + T.baseRight) * T.height / 2

theorem area_pos (T : EuclideanTrapezoid) : 0 < T.area := by
  unfold area
  have ha : 0 < T.baseLeft + T.baseRight := add_pos T.baseLeft_pos T.baseRight_pos
  have hh : 0 < T.height := T.height_pos
  positivity

/-- Length of a vertical transversal segment parallel to the bases at distance `x` from `AD`. -/
@[expose] def transversalLength (T : EuclideanTrapezoid) (x : ℝ) : ℝ :=
  (1 - x / T.height) * T.baseLeft + (x / T.height) * T.baseRight

/-- Explicit affine formula for `T.transversalLength x`. -/
theorem transversalLength_eq (T : EuclideanTrapezoid) (x : ℝ) :
    T.transversalLength x =
      (1 - x / T.height) * T.baseLeft + (x / T.height) * T.baseRight :=
  rfl

@[simp]
theorem transversalLength_zero (T : EuclideanTrapezoid) :
    T.transversalLength 0 = T.baseLeft := by
  change (1 - 0 / T.height) * T.baseLeft + (0 / T.height) * T.baseRight = T.baseLeft
  simp

@[simp]
theorem transversalLength_height (T : EuclideanTrapezoid) :
    T.transversalLength T.height = T.baseRight := by
  have hh : T.height ≠ 0 := ne_of_gt T.height_pos
  simp [transversalLength, div_self hh]

theorem upperEdge_sub_lowerEdge (T : EuclideanTrapezoid) (x : ℝ) :
    T.upperEdge x - T.lowerEdge x = T.transversalLength x := by
  change ((1 - x / T.height) * (T.yA + T.baseLeft) + (x / T.height) * (T.yB + T.baseRight)) -
      ((1 - x / T.height) * T.yA + (x / T.height) * T.yB) =
    (1 - x / T.height) * T.baseLeft + (x / T.height) * T.baseRight
  ring

theorem transversalLength_pos (T : EuclideanTrapezoid) {x : ℝ} (hx0 : 0 ≤ x) (hxh : x ≤ T.height) :
    0 < T.transversalLength x := by
  unfold transversalLength
  have hh : 0 < T.height := T.height_pos
  have h1 : 0 ≤ x / T.height := div_nonneg hx0 (le_of_lt hh)
  have h2 : x / T.height ≤ 1 := (div_le_one hh).mpr hxh
  have h3 : 0 ≤ 1 - x / T.height := sub_nonneg.mpr h2
  rcases eq_or_lt_of_le hx0 with rfl | hxpos
  · simp [T.baseLeft_pos]
  · have h4 : 0 < (x / T.height) * T.baseRight :=
      mul_pos (div_pos hxpos hh) T.baseRight_pos
    have h5 : 0 ≤ (1 - x / T.height) * T.baseLeft :=
      mul_nonneg h3 (le_of_lt T.baseLeft_pos)
    linarith

/-- Lower endpoint `E` of the vertical transversal at horizontal coordinate `x`. -/
@[expose] def transversalBottom (T : EuclideanTrapezoid) (x : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  mkPoint x (T.lowerEdge x)

/-- Upper endpoint `F` of the vertical transversal at horizontal coordinate `x`. -/
@[expose] def transversalTop (T : EuclideanTrapezoid) (x : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  mkPoint x (T.upperEdge x)

/-- The Euclidean distance between the transversal endpoints `E` and `F` equals
`T.transversalLength x`. -/
theorem dist_transversalEndpoints_eq (T : EuclideanTrapezoid) {x : ℝ}
    (hx0 : 0 ≤ x) (hxh : x ≤ T.height) :
    dist (T.transversalBottom x) (T.transversalTop x) = T.transversalLength x := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [transversalBottom, transversalTop, mkPoint_zero, mkPoint_one, dist_self, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add, Real.dist_eq, sq_abs]
  have hsub : T.lowerEdge x - T.upperEdge x = -T.transversalLength x := by
    linarith [T.upperEdge_sub_lowerEdge x]
  rw [hsub, neg_sq, Real.sqrt_sq (le_of_lt (T.transversalLength_pos hx0 hxh))]

/-- Two-dimensional Lebesgue measure of `T.region` equals the classical trapezoid area
`(a + b) * h / 2`. -/
theorem volume_region_eq_area (T : EuclideanTrapezoid) :
    (MeasureTheory.volume T.region).toReal = T.area := by
  let e : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
  have he : MeasurePreserving e volume volume :=
    (MeasureTheory.volume_preserving_finTwoArrow ℝ).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))
  let S : Set (ℝ × ℝ) :=
    {q | q.1 ∈ Icc 0 T.height ∧ T.lowerEdge q.1 ≤ q.2 ∧ q.2 ≤ T.upperEdge q.1}
  have hpre : e ⁻¹' S = T.region := by
    ext p
    simp [e, S, region, MeasurableEquiv.finTwoArrow, and_assoc]
  have hflow : Measurable T.lowerEdge := by
    unfold lowerEdge
    fun_prop
  have hfupp : Measurable T.upperEdge := by
    unfold upperEdge
    fun_prop
  have hS_meas : MeasurableSet S :=
    measurableSet_region_between_cc hflow hfupp measurableSet_Icc
  have hvol_eq : (volume : Measure (EuclideanSpace ℝ (Fin 2))) T.region =
      (volume.prod volume) S := by
    rw [← hpre, he.measure_preimage hS_meas.nullMeasurableSet, Measure.volume_eq_prod]
  rw [hvol_eq, Measure.prod_apply hS_meas]
  have hslice : ∀ x : ℝ, volume (Prod.mk x ⁻¹' S) =
      (Icc 0 T.height).indicator (fun t => ENNReal.ofReal (T.transversalLength t)) x := by
    intro x
    rw [indicator_apply]
    split_ifs with hx
    · have hset : Prod.mk x ⁻¹' S = Icc (T.lowerEdge x) (T.upperEdge x) := by
        ext y
        simp [S, hx.1, hx.2]
      rw [hset, Real.volume_Icc, T.upperEdge_sub_lowerEdge x]
    · have hset : Prod.mk x ⁻¹' S = ∅ := by
        ext y
        simp only [S, mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
        intro h1
        exact False.elim (hx h1)
      rw [hset, measure_empty]
  simp_rw [hslice]
  rw [lintegral_indicator measurableSet_Icc]
  have hcont : ContinuousOn T.transversalLength (Icc 0 T.height) := by
    unfold transversalLength
    fun_prop
  have hint : IntegrableOn T.transversalLength (Icc 0 T.height) :=
    hcont.integrableOn_Icc
  have hint_iv : IntervalIntegrable T.transversalLength volume 0 T.height := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_lt T.height_pos)]
    exact hint.mono_set Ioc_subset_Icc_self
  have hnonneg : ∀ x ∈ Icc 0 T.height, 0 ≤ T.transversalLength x :=
    fun x hx => le_of_lt (T.transversalLength_pos hx.1 hx.2)
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    ((ae_restrict_iff' measurableSet_Icc).mpr (Filter.Eventually.of_forall hnonneg))]
  rw [ENNReal.toReal_ofReal (integral_nonneg_of_ae
    ((ae_restrict_iff' measurableSet_Icc).mpr (Filter.Eventually.of_forall hnonneg)))]
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (le_of_lt T.height_pos)]
  let F : ℝ → ℝ := fun x =>
    x * T.baseLeft + (x ^ 2 / (2 * T.height)) * (T.baseRight - T.baseLeft)
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) T.height,
      HasDerivAt F (T.transversalLength x) x := by
    intro x _
    have hh : T.height ≠ 0 := ne_of_gt T.height_pos
    have hd1 : HasDerivAt (fun t : ℝ => t * T.baseLeft) T.baseLeft x := by
      simpa using _root_.HasDerivAt.mul_const (hasDerivAt_id' x) T.baseLeft
    have hd2 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
      convert _root_.HasDerivAt.pow (hasDerivAt_id' x) 2 using 1
      ring
    have hd3 : HasDerivAt (fun t : ℝ => (t ^ 2 / (2 * T.height)) * (T.baseRight - T.baseLeft))
        (((2 * x) / (2 * T.height)) * (T.baseRight - T.baseLeft)) x :=
      _root_.HasDerivAt.mul_const (_root_.HasDerivAt.div_const hd2 (2 * T.height))
        (T.baseRight - T.baseLeft)
    convert hd1.add hd3 using 1
    unfold transversalLength
    field_simp [hh]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_iv]
  have hh : T.height ≠ 0 := ne_of_gt T.height_pos
  simp only [F, area]
  field_simp [hh]
  ring

/-- Left sub-trapezoid `AEFD` of height `h₂ = x` and bases `a` and `d = T.transversalLength x`. -/
@[expose] def leftSubTrapezoid (T : EuclideanTrapezoid) (x : ℝ) (hx0 : 0 < x)
    (hxh : x < T.height) : EuclideanTrapezoid where
  baseLeft := T.baseLeft
  baseRight := T.transversalLength x
  height := x
  yA := T.yA
  yB := T.lowerEdge x
  baseLeft_pos := T.baseLeft_pos
  baseRight_pos := T.transversalLength_pos (le_of_lt hx0) (le_of_lt hxh)
  height_pos := hx0

/-- Explicit area formula for `T.leftSubTrapezoid x hx0 hxh`. -/
theorem leftSubTrapezoid_area (T : EuclideanTrapezoid) (x : ℝ)
    (hx0 : 0 < x) (hxh : x < T.height) :
    (T.leftSubTrapezoid x hx0 hxh).area =
      (T.baseLeft + T.transversalLength x) * x / 2 :=
  rfl

/-- Right sub-trapezoid `EBCF` of height `h₁ = h - x` and bases `d = T.transversalLength x`
and `b`. -/
@[expose] def rightSubTrapezoid (T : EuclideanTrapezoid) (x : ℝ) (hx0 : 0 < x)
    (hxh : x < T.height) : EuclideanTrapezoid where
  baseLeft := T.transversalLength x
  baseRight := T.baseRight
  height := T.height - x
  yA := T.lowerEdge x
  yB := T.yB
  baseLeft_pos := T.transversalLength_pos (le_of_lt hx0) (le_of_lt hxh)
  baseRight_pos := T.baseRight_pos
  height_pos := sub_pos.mpr hxh

/-- The planar region of the left sub-trapezoid `AEFD` coincides with `{p ∈ T.region | p 0 ≤ x}`. -/
theorem leftSubTrapezoid_region_eq (T : EuclideanTrapezoid) {x : ℝ}
    (hx0 : 0 < x) (hxh : x < T.height) :
    (T.leftSubTrapezoid x hx0 hxh).region = {p ∈ T.region | p 0 ≤ x} := by
  have hx : x ≠ 0 := ne_of_gt hx0
  have hh : T.height ≠ 0 := ne_of_gt T.height_pos
  have hlow : ∀ t, (T.leftSubTrapezoid x hx0 hxh).lowerEdge t = T.lowerEdge t := fun t => by
    simp only [leftSubTrapezoid, lowerEdge]; field_simp [hx, hh]; ring
  have hupp : ∀ t, (T.leftSubTrapezoid x hx0 hxh).upperEdge t = T.upperEdge t := fun t => by
    simp only [leftSubTrapezoid, upperEdge, lowerEdge, transversalLength]
    field_simp [hx, hh]; ring
  ext p
  simp only [region, mem_ofPred_eq, hlow, hupp]
  simp only [leftSubTrapezoid]
  exact ⟨fun ⟨h0, h1, h2, h3⟩ => ⟨⟨h0, le_trans h1 (le_of_lt hxh), h2, h3⟩, h1⟩,
    fun ⟨⟨h0, _, h2, h3⟩, h1⟩ => ⟨h0, h1, h2, h3⟩⟩

/-- Two-dimensional Lebesgue measure of the left cut `{p ∈ T.region | p 0 ≤ x}` equals the area
of `T.leftSubTrapezoid x hx0 hxh`. -/
theorem volume_leftHalf_eq_area (T : EuclideanTrapezoid) {x : ℝ}
    (hx0 : 0 < x) (hxh : x < T.height) :
    (MeasureTheory.volume {p ∈ T.region | p 0 ≤ x}).toReal =
      (T.leftSubTrapezoid x hx0 hxh).area := by
  rw [← T.leftSubTrapezoid_region_eq hx0 hxh, (T.leftSubTrapezoid x hx0 hxh).volume_region_eq_area]

/-- Two-dimensional Lebesgue measure of the right cut `{p ∈ T.region | x ≤ p 0}` equals the area
of `T.rightSubTrapezoid x hx0 hxh`. -/
theorem volume_rightHalf_eq_area (T : EuclideanTrapezoid) {x : ℝ}
    (hx0 : 0 < x) (hxh : x < T.height) :
    (MeasureTheory.volume {p ∈ T.region | x ≤ p 0}).toReal =
      (T.rightSubTrapezoid x hx0 hxh).area := by
  have hh : T.height ≠ 0 := ne_of_gt T.height_pos
  have hhx : T.height - x ≠ 0 := sub_ne_zero.mpr (ne_of_gt hxh)
  have hlow : ∀ t, (T.rightSubTrapezoid x hx0 hxh).lowerEdge (t - x) = T.lowerEdge t :=
    fun t => by simp only [rightSubTrapezoid, lowerEdge]; field_simp [hh, hhx]; ring
  have hupp : ∀ t, (T.rightSubTrapezoid x hx0 hxh).upperEdge (t - x) = T.upperEdge t :=
    fun t => by
      simp only [rightSubTrapezoid, upperEdge, lowerEdge, transversalLength]
      field_simp [hh, hhx]; ring
  have hpre : {p ∈ T.region | x ≤ p 0} =
      (fun p => p + mkPoint (-x) 0) ⁻¹' (T.rightSubTrapezoid x hx0 hxh).region := by
    ext p
    have hp0 : (p + mkPoint (-x) 0) 0 = p 0 - x := by simp [PiLp.add_apply, sub_eq_add_neg]
    have hp1 : (p + mkPoint (-x) 0) 1 = p 1 := by simp [PiLp.add_apply]
    simp only [mem_preimage, region, mem_ofPred_eq, hp0, hp1, hlow, hupp]
    simp only [rightSubTrapezoid]
    exact ⟨fun ⟨⟨_, h1, h2, h3⟩, h4⟩ => ⟨by linarith, by linarith, h2, h3⟩,
      fun ⟨h0, h1, h2, h3⟩ => ⟨⟨by linarith, by linarith, h2, h3⟩, by linarith⟩⟩
  rw [hpre, MeasureTheory.measure_preimage_add_right,
    (T.rightSubTrapezoid x hx0 hxh).volume_region_eq_area]

/-- Area additivity under vertical transversal subdivision:
`S_{AEFD} + S_{EBCF} = S_{ABCD}`. -/
theorem area_leftSubTrapezoid_add_rightSubTrapezoid (T : EuclideanTrapezoid) {x : ℝ}
    (hx0 : 0 < x) (hxh : x < T.height) :
    (T.leftSubTrapezoid x hx0 hxh).area + (T.rightSubTrapezoid x hx0 hxh).area = T.area := by
  have hh : T.height ≠ 0 := ne_of_gt T.height_pos
  simp only [leftSubTrapezoid, rightSubTrapezoid, area, transversalLength]
  field_simp [hh]
  ring

/-- Equal-area bisection holds for the left sub-trapezoid if and only if it holds for the right
sub-trapezoid. -/
theorem left_area_eq_half_iff_right_area_eq_half (T : EuclideanTrapezoid) {x : ℝ}
    (hx0 : 0 < x) (hxh : x < T.height) :
    (T.leftSubTrapezoid x hx0 hxh).area = T.area / 2 ↔
      (T.rightSubTrapezoid x hx0 hxh).area = T.area / 2 := by
  have hsum := T.area_leftSubTrapezoid_add_rightSubTrapezoid hx0 hxh
  constructor <;> intro h <;> linarith

/-- Height ratio `h₂ / h = (a + b) / (2 * (a + d))` for the left sub-trapezoid of an equal-area
transversal bisector. -/
theorem left_height_ratio_of_bisection (T : EuclideanTrapezoid) {x : ℝ}
    (hx0 : 0 < x) (hxh : x < T.height)
    (hbisect : (T.leftSubTrapezoid x hx0 hxh).area = T.area / 2) :
    x / T.height = (T.baseLeft + T.baseRight) / (2 * (T.baseLeft + T.transversalLength x)) := by
  have hh : T.height ≠ 0 := ne_of_gt T.height_pos
  have hd : 0 < T.transversalLength x := T.transversalLength_pos (le_of_lt hx0) (le_of_lt hxh)
  have had : 2 * (T.baseLeft + T.transversalLength x) ≠ 0 := by linarith [T.baseLeft_pos]
  simp only [leftSubTrapezoid, area] at hbisect
  rw [div_eq_div_iff hh had]
  linarith

/-- Height ratio `h₁ / h = (a + b) / (2 * (b + d))` for the right sub-trapezoid of an equal-area
transversal bisector. -/
theorem right_height_ratio_of_bisection (T : EuclideanTrapezoid) {x : ℝ}
    (hx0 : 0 < x) (hxh : x < T.height)
    (hbisect : (T.rightSubTrapezoid x hx0 hxh).area = T.area / 2) :
    (T.height - x) / T.height =
      (T.baseLeft + T.baseRight) / (2 * (T.baseRight + T.transversalLength x)) := by
  have hh : T.height ≠ 0 := ne_of_gt T.height_pos
  have hd : 0 < T.transversalLength x := T.transversalLength_pos (le_of_lt hx0) (le_of_lt hxh)
  have hbd : 2 * (T.baseRight + T.transversalLength x) ≠ 0 := by linarith [T.baseRight_pos]
  simp only [rightSubTrapezoid, area] at hbisect
  rw [div_eq_div_iff hh hbd]
  linarith

/-- Core algebraic equivalence of the Babylonian derivation: for positive reals `a, b, d`,
`(a + b) / (2 * (b + d)) + (a + b) / (2 * (a + d)) = 1 ↔ d = √((a² + b²) / 2)`. -/
theorem babylonian_algebraic_identity {a b d : ℝ} (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) :
    (a + b) / (2 * (b + d)) + (a + b) / (2 * (a + d)) = 1 ↔
      d = Real.sqrt ((a ^ 2 + b ^ 2) / 2) := by
  have hbd : 2 * (b + d) ≠ 0 := by linarith
  have had : 2 * (a + d) ≠ 0 := by linarith
  have hsq : d = Real.sqrt ((a ^ 2 + b ^ 2) / 2) ↔ 2 * d ^ 2 = a ^ 2 + b ^ 2 := by
    constructor
    · intro h
      have h0 : 0 ≤ (a ^ 2 + b ^ 2) / 2 := by positivity
      have hsq' : d ^ 2 = (a ^ 2 + b ^ 2) / 2 := by
        rw [h, Real.sq_sqrt h0]
      linarith
    · intro h
      have hsq' : (a ^ 2 + b ^ 2) / 2 = d ^ 2 := by linarith
      rw [hsq', Real.sqrt_sq (le_of_lt hd)]
  rw [hsq]
  constructor
  · intro h
    have hclear : (a + b) * (2 * (a + d)) + (a + b) * (2 * (b + d)) =
        2 * (b + d) * (2 * (a + d)) := by
      field_simp [hbd, had] at h
      linarith
    linarith
  · intro h
    field_simp [hbd, had]
    linarith

/-- Forward Babylonian transversal bisector formula: if the transversal at `x ∈ (0, h)` bisects
the trapezoid area, then its length satisfies `d = √((a² + b²) / 2)`. -/
theorem transversalLength_eq_of_bisection (T : EuclideanTrapezoid) {x : ℝ}
    (hx0 : 0 < x) (hxh : x < T.height)
    (hbisect : (T.leftSubTrapezoid x hx0 hxh).area = T.area / 2) :
    T.transversalLength x = Real.sqrt ((T.baseLeft ^ 2 + T.baseRight ^ 2) / 2) := by
  have hright : (T.rightSubTrapezoid x hx0 hxh).area = T.area / 2 :=
    (T.left_area_eq_half_iff_right_area_eq_half hx0 hxh).mp hbisect
  have hc := T.left_height_ratio_of_bisection hx0 hxh hbisect
  have hd_ratio := T.right_height_ratio_of_bisection hx0 hxh hright
  have hh : T.height ≠ 0 := ne_of_gt T.height_pos
  have hsum : (T.height - x) / T.height + x / T.height = 1 := by
    field_simp [hh]
    ring
  rw [hd_ratio, hc] at hsum
  exact (babylonian_algebraic_identity T.baseLeft_pos T.baseRight_pos
    (T.transversalLength_pos (le_of_lt hx0) (le_of_lt hxh))).mp hsum

/-- Babylonian transversal bisector theorem (`d = √((a² + b²) / 2)`): for a trapezoid with
distinct bases `a ≠ b`, a transversal at `x ∈ (0, h)` bisects the area if and only if its length
equals `√((a² + b²) / 2)`. -/
theorem babylonian_transversal_bisector (T : EuclideanTrapezoid) (hab : T.baseLeft ≠ T.baseRight)
    {x : ℝ} (hx0 : 0 < x) (hxh : x < T.height) :
    (T.leftSubTrapezoid x hx0 hxh).area = T.area / 2 ↔
      T.transversalLength x = Real.sqrt ((T.baseLeft ^ 2 + T.baseRight ^ 2) / 2) := by
  refine ⟨T.transversalLength_eq_of_bisection hx0 hxh, fun hlen => ?_⟩
  have hd : 0 < T.transversalLength x := T.transversalLength_pos (le_of_lt hx0) (le_of_lt hxh)
  have hba : T.baseRight - T.baseLeft ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
  have hh : T.height ≠ 0 := ne_of_gt T.height_pos
  have h1 : (T.transversalLength x - T.baseLeft) =
      (x / T.height) * (T.baseRight - T.baseLeft) := by
    unfold transversalLength
    ring
  have h2 : (T.transversalLength x - T.baseLeft) *
      (2 * (T.baseLeft + T.transversalLength x)) =
      (T.baseLeft + T.baseRight) * (T.baseRight - T.baseLeft) := by
    have hsq : T.transversalLength x ^ 2 = (T.baseLeft ^ 2 + T.baseRight ^ 2) / 2 := by
      rw [hlen, Real.sq_sqrt (by positivity)]
    linarith
  have h3 : (x / T.height) * (2 * (T.baseLeft + T.transversalLength x)) =
      T.baseLeft + T.baseRight := by
    apply mul_right_cancel₀ hba
    calc
      (x / T.height) * (2 * (T.baseLeft + T.transversalLength x)) *
          (T.baseRight - T.baseLeft)
          = ((x / T.height) * (T.baseRight - T.baseLeft)) *
              (2 * (T.baseLeft + T.transversalLength x)) := by ring
      _ = (T.transversalLength x - T.baseLeft) *
            (2 * (T.baseLeft + T.transversalLength x)) := by rw [h1]
      _ = (T.baseLeft + T.baseRight) * (T.baseRight - T.baseLeft) := h2
  have hx_mul : x * (2 * (T.baseLeft + T.transversalLength x)) =
      (T.baseLeft + T.baseRight) * T.height := by
    field_simp [hh] at h3
    linarith
  simp only [leftSubTrapezoid, area]
  linarith

/-- Existence and uniqueness of the bisecting transversal position `x ∈ (0, h)` when the two
parallel bases have unequal lengths `a ≠ b`. -/
theorem existsUnique_transversal_bisector_of_ne (T : EuclideanTrapezoid)
    (hab : T.baseLeft ≠ T.baseRight) :
    ∃! x : ℝ, ∃ (hx0 : 0 < x) (hxh : x < T.height),
      (T.leftSubTrapezoid x hx0 hxh).area = T.area / 2 := by
  let d : ℝ := Real.sqrt ((T.baseLeft ^ 2 + T.baseRight ^ 2) / 2)
  let x₀ : ℝ := T.height * ((d - T.baseLeft) / (T.baseRight - T.baseLeft))
  have hd_pos : 0 < d := Real.sqrt_pos.mpr (by positivity [T.baseLeft_pos, T.baseRight_pos])
  have hd_sq : d ^ 2 = (T.baseLeft ^ 2 + T.baseRight ^ 2) / 2 :=
    Real.sq_sqrt (by positivity)
  have hba : T.baseRight - T.baseLeft ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
  have hbetween : (T.baseLeft < d ∧ d < T.baseRight) ∨ (T.baseRight < d ∧ d < T.baseLeft) := by
    have hdiff_sq : 0 < (T.baseLeft - T.baseRight) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hab)
    rcases lt_trichotomy T.baseLeft T.baseRight with hlt | heq | hgt
    · left
      refine ⟨?_, ?_⟩
      · nlinarith [T.baseLeft_pos, T.baseRight_pos]
      · nlinarith [T.baseLeft_pos, T.baseRight_pos]
    · exact False.elim (hab heq)
    · right
      refine ⟨?_, ?_⟩
      · nlinarith [T.baseLeft_pos, T.baseRight_pos]
      · nlinarith [T.baseLeft_pos, T.baseRight_pos]
  have hratio_pos : 0 < (d - T.baseLeft) / (T.baseRight - T.baseLeft) := by
    rcases hbetween with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact div_pos (sub_pos.mpr h1) (sub_pos.mpr (by linarith))
    · exact div_pos_of_neg_of_neg (sub_neg.mpr h2) (sub_neg.mpr (by linarith))
  have hratio_lt_one : (d - T.baseLeft) / (T.baseRight - T.baseLeft) < 1 := by
    rcases hbetween with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact (div_lt_one (sub_pos.mpr (by linarith))).mpr (sub_lt_sub_right h2 _)
    · rw [div_lt_one_of_neg (sub_neg.mpr (by linarith))]
      linarith
  have hx0_pos : 0 < x₀ := mul_pos T.height_pos hratio_pos
  have hx0_lt : x₀ < T.height := by
    simpa [x₀] using mul_lt_of_lt_one_right T.height_pos hratio_lt_one
  have hx₀_len : T.transversalLength x₀ = d := by
    have hh : T.height ≠ 0 := ne_of_gt T.height_pos
    simp only [x₀, transversalLength]
    field_simp [hh, hba]
    ring
  refine ⟨x₀, ⟨hx0_pos, hx0_lt,
    (T.babylonian_transversal_bisector hab hx0_pos hx0_lt).mpr hx₀_len⟩, ?_⟩
  rintro x ⟨hx0, hxh, hbisect⟩
  have hx_len := (T.babylonian_transversal_bisector hab hx0 hxh).mp hbisect
  have hh : T.height ≠ 0 := ne_of_gt T.height_pos
  have h1 : (x / T.height) * (T.baseRight - T.baseLeft) = d - T.baseLeft := by
    have : T.transversalLength x - T.baseLeft = d - T.baseLeft := by rw [hx_len]
    unfold transversalLength at this
    linarith
  simp only [x₀]
  field_simp [hh, hba] at h1 ⊢
  linarith

/-- When the two bases are equal (`a = b`), the transversal bisects the trapezoid area if and
only if it sits at the midpoint `x = h / 2`. -/
theorem transversal_bisector_iff_half_of_eq (T : EuclideanTrapezoid)
    (hab : T.baseLeft = T.baseRight) {x : ℝ} (hx0 : 0 < x) (hxh : x < T.height) :
    (T.leftSubTrapezoid x hx0 hxh).area = T.area / 2 ↔ x = T.height / 2 := by
  have hlen : T.transversalLength x = T.baseLeft := by
    simp only [transversalLength, hab]
    ring
  simp only [leftSubTrapezoid, area, hlen, hab]
  constructor
  · intro h
    have hmul : T.baseRight * x = T.baseRight * (T.height / 2) := by linarith
    exact mul_left_cancel₀ (ne_of_gt T.baseRight_pos) hmul
  · intro hx
    subst hx
    ring

/-- Existence and uniqueness of the bisecting transversal position `x = h / 2 ∈ (0, h)` when
the two parallel bases have equal length `a = b`. -/
theorem existsUnique_transversal_bisector_of_eq (T : EuclideanTrapezoid)
    (hab : T.baseLeft = T.baseRight) :
    ∃! x : ℝ, ∃ (hx0 : 0 < x) (hxh : x < T.height),
      (T.leftSubTrapezoid x hx0 hxh).area = T.area / 2 := by
  have hx0 : 0 < T.height / 2 := half_pos T.height_pos
  have hxh : T.height / 2 < T.height := half_lt_self T.height_pos
  refine ⟨T.height / 2, ⟨hx0, hxh, (T.transversal_bisector_iff_half_of_eq hab hx0 hxh).mpr rfl⟩,
    ?_⟩
  rintro x ⟨hx0', hxh', hbisect⟩
  exact (T.transversal_bisector_iff_half_of_eq hab hx0' hxh').mp hbisect

/-- Existence and uniqueness of the bisecting transversal position `x ∈ (0, h)` for any
trapezoid. -/
theorem existsUnique_transversal_bisector (T : EuclideanTrapezoid) :
    ∃! x : ℝ, ∃ (hx0 : 0 < x) (hxh : x < T.height),
      (T.leftSubTrapezoid x hx0 hxh).area = T.area / 2 := by
  by_cases hab : T.baseLeft = T.baseRight
  · exact T.existsUnique_transversal_bisector_of_eq hab
  · exact T.existsUnique_transversal_bisector_of_ne hab

/-- Upper sub-trapezoid `Λ₁` formed above the segment connecting the midpoints of the two parallel
bases of an arbitrary trapezoid. -/
@[expose] def topMidpointSubTrapezoid (T : EuclideanTrapezoid) : EuclideanTrapezoid :=
  { baseLeft := T.baseLeft / 2, baseRight := T.baseRight / 2, height := T.height,
    yA := T.yA + T.baseLeft / 2, yB := T.yB + T.baseRight / 2,
    baseLeft_pos := half_pos T.baseLeft_pos, baseRight_pos := half_pos T.baseRight_pos,
    height_pos := T.height_pos }

/-- Lower sub-trapezoid `Λ₂` formed below the segment connecting the midpoints of the two parallel
bases of an arbitrary trapezoid. -/
@[expose] def bottomMidpointSubTrapezoid (T : EuclideanTrapezoid) : EuclideanTrapezoid :=
  { baseLeft := T.baseLeft / 2, baseRight := T.baseRight / 2, height := T.height,
    yA := T.yA, yB := T.yB, baseLeft_pos := half_pos T.baseLeft_pos,
    baseRight_pos := half_pos T.baseRight_pos, height_pos := T.height_pos }

/-- Joining the midpoints of the two parallel bases divides any trapezoid into two sub-trapezoids
each of area `(h / 4) * (a + b) = T.area / 2`. -/
theorem midpointBisector_equal_areas (T : EuclideanTrapezoid) :
    T.topMidpointSubTrapezoid.area = (T.height / 4) * (T.baseLeft + T.baseRight) ∧
      T.bottomMidpointSubTrapezoid.area = (T.height / 4) * (T.baseLeft + T.baseRight) ∧
      T.topMidpointSubTrapezoid.area = T.area / 2 ∧
      T.bottomMidpointSubTrapezoid.area = T.area / 2 := by
  simp only [topMidpointSubTrapezoid, bottomMidpointSubTrapezoid, area]
  exact ⟨by ring, by ring, by ring, by ring⟩

end EuclideanTrapezoid

/-- A right trapezoid `ABCD` in Babylonian orientation (`EuclideanSpace ℝ (Fin 2)`), with top
horizontal side `DC` along `y = 0` perpendicular to both vertical bases `AD` (of length `a`) and
`BC` (of length `b`). -/
@[ext]
structure RightTrapezoid where
  /-- Length `a` of the left vertical base `AD` at `x = 0`. -/
  baseLeft : ℝ
  /-- Length `b` of the right vertical base `BC` at `x = height`. -/
  baseRight : ℝ
  /-- Horizontal length `h` of the perpendicular top side `DC`. -/
  height : ℝ
  /-- Positivity of the left base length. -/
  baseLeft_pos : 0 < baseLeft
  /-- Positivity of the right base length. -/
  baseRight_pos : 0 < baseRight
  /-- Positivity of the horizontal height. -/
  height_pos : 0 < height

namespace RightTrapezoid

/-- View a `RightTrapezoid` as a `EuclideanTrapezoid` with top edge `DC` along `y = 0`
(`yA = -a`, `yB = -b`). -/
@[expose] def toEuclideanTrapezoid (T : RightTrapezoid) : EuclideanTrapezoid where
  baseLeft := T.baseLeft
  baseRight := T.baseRight
  height := T.height
  yA := -T.baseLeft
  yB := -T.baseRight
  baseLeft_pos := T.baseLeft_pos
  baseRight_pos := T.baseRight_pos
  height_pos := T.height_pos

/-- Right angle at `D`: the top side `DC` is orthogonal to the left base `AD`. -/
theorem inner_topEdge_leftBase_eq_zero (T : RightTrapezoid) :
    inner ℝ (T.toEuclideanTrapezoid.vertexC - T.toEuclideanTrapezoid.vertexD)
      (T.toEuclideanTrapezoid.vertexA - T.toEuclideanTrapezoid.vertexD) = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [toEuclideanTrapezoid, EuclideanTrapezoid.vertexA, EuclideanTrapezoid.vertexC,
    EuclideanTrapezoid.vertexD, PiLp.sub_apply, mkPoint_zero, mkPoint_one, RCLike.inner_apply,
    conj_trivial]
  change (0 - 0) * (T.height - 0) +
      (-T.baseLeft - (-T.baseLeft + T.baseLeft)) *
        (-T.baseRight + T.baseRight - (-T.baseLeft + T.baseLeft)) = 0
  ring

/-- Right angle at `C`: the top side `DC` is orthogonal to the right base `BC`. -/
theorem inner_topEdge_rightBase_eq_zero (T : RightTrapezoid) :
    inner ℝ (T.toEuclideanTrapezoid.vertexC - T.toEuclideanTrapezoid.vertexD)
      (T.toEuclideanTrapezoid.vertexB - T.toEuclideanTrapezoid.vertexC) = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [toEuclideanTrapezoid, EuclideanTrapezoid.vertexB, EuclideanTrapezoid.vertexC,
    EuclideanTrapezoid.vertexD, PiLp.sub_apply, mkPoint_zero, mkPoint_one, RCLike.inner_apply,
    conj_trivial]
  change (T.height - T.height) * (T.height - 0) +
      (-T.baseRight - (-T.baseRight + T.baseRight)) *
        (-T.baseRight + T.baseRight - (-T.baseLeft + T.baseLeft)) = 0
  ring

/-- Length `c` of the oblique side `AB`. -/
@[expose] def obliqueSide (T : RightTrapezoid) : ℝ :=
  dist T.toEuclideanTrapezoid.vertexA T.toEuclideanTrapezoid.vertexB

/-- Pythagorean formula `c = √(h² + (a - b)²)` for the oblique side of a right trapezoid. -/
theorem obliqueSide_eq (T : RightTrapezoid) :
    T.obliqueSide = Real.sqrt (T.height ^ 2 + (T.baseLeft - T.baseRight) ^ 2) := by
  change dist (mkPoint 0 (-T.baseLeft)) (mkPoint T.height (-T.baseRight)) =
    Real.sqrt (T.height ^ 2 + (T.baseLeft - T.baseRight) ^ 2)
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [mkPoint_zero, mkPoint_one, Real.dist_eq, zero_sub, neg_sub_neg, sq_abs]
  congr 1
  ring

/-- Midpoint of the left vertical base `AD`. -/
@[expose] def baseLeftMidpoint (T : RightTrapezoid) : EuclideanSpace ℝ (Fin 2) :=
  midpoint ℝ T.toEuclideanTrapezoid.vertexA T.toEuclideanTrapezoid.vertexD

/-- Midpoint of the right vertical base `BC`. -/
@[expose] def baseRightMidpoint (T : RightTrapezoid) : EuclideanSpace ℝ (Fin 2) :=
  midpoint ℝ T.toEuclideanTrapezoid.vertexB T.toEuclideanTrapezoid.vertexC

/-- Length `d` of the segment joining the midpoints of the two parallel bases. -/
@[expose] def midpointBisectorLength (T : RightTrapezoid) : ℝ :=
  dist T.baseLeftMidpoint T.baseRightMidpoint

/-- Upper sub-trapezoid `Λ₁` formed above the segment connecting the base midpoints. -/
@[expose] def topMidpointSubTrapezoid (T : RightTrapezoid) : EuclideanTrapezoid where
  baseLeft := T.baseLeft / 2
  baseRight := T.baseRight / 2
  height := T.height
  yA := -T.baseLeft / 2
  yB := -T.baseRight / 2
  baseLeft_pos := half_pos T.baseLeft_pos
  baseRight_pos := half_pos T.baseRight_pos
  height_pos := T.height_pos

/-- Lower sub-trapezoid `Λ₂` formed below the segment connecting the base midpoints. -/
@[expose] def bottomMidpointSubTrapezoid (T : RightTrapezoid) : EuclideanTrapezoid where
  baseLeft := T.baseLeft / 2
  baseRight := T.baseRight / 2
  height := T.height
  yA := -T.baseLeft
  yB := -T.baseRight
  baseLeft_pos := half_pos T.baseLeft_pos
  baseRight_pos := half_pos T.baseRight_pos
  height_pos := T.height_pos

/-- Joining the midpoints of the two parallel bases divides the right trapezoid into two
sub-trapezoids `Λ₁` and `Λ₂` each of area `(h / 4) * (a + b)`. -/
theorem midpointBisector_equal_areas (T : RightTrapezoid) :
    T.topMidpointSubTrapezoid.area =
        (T.toEuclideanTrapezoid.height / 4) *
          (T.toEuclideanTrapezoid.baseLeft + T.toEuclideanTrapezoid.baseRight) ∧
      T.bottomMidpointSubTrapezoid.area =
        (T.toEuclideanTrapezoid.height / 4) *
          (T.toEuclideanTrapezoid.baseLeft + T.toEuclideanTrapezoid.baseRight) := by
  change (T.baseLeft / 2 + T.baseRight / 2) * T.height / 2 =
      (T.height / 4) * (T.baseLeft + T.baseRight) ∧
    (T.baseLeft / 2 + T.baseRight / 2) * T.height / 2 =
      (T.height / 4) * (T.baseLeft + T.baseRight)
  constructor <;> ring

/-- Length of the midpoint-joining bisector in terms of `(h, a, b)` and `(c, a, b)`:
`d = √(h² + ((a - b) / 2)²) = √(c² - 3 * ((a - b) / 2)²)`. -/
theorem midpointBisectorLength_eq (T : RightTrapezoid) :
    T.midpointBisectorLength =
        Real.sqrt (T.toEuclideanTrapezoid.height ^ 2 +
          ((T.toEuclideanTrapezoid.baseLeft - T.toEuclideanTrapezoid.baseRight) / 2) ^ 2) ∧
      T.midpointBisectorLength =
        Real.sqrt (T.obliqueSide ^ 2 -
          3 * ((T.toEuclideanTrapezoid.baseLeft - T.toEuclideanTrapezoid.baseRight) / 2) ^ 2) := by
  have hlen : T.midpointBisectorLength =
      Real.sqrt (T.height ^ 2 + ((T.baseLeft - T.baseRight) / 2) ^ 2) := by
    unfold midpointBisectorLength baseLeftMidpoint baseRightMidpoint
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, midpoint_eq_smul_add, midpoint_eq_smul_add]
    simp only [toEuclideanTrapezoid, EuclideanTrapezoid.vertexA, EuclideanTrapezoid.vertexB,
      EuclideanTrapezoid.vertexC, EuclideanTrapezoid.vertexD, PiLp.smul_apply, PiLp.add_apply,
      mkPoint_zero, mkPoint_one, smul_eq_mul, invOf_eq_inv, Real.dist_eq, sq_abs]
    congr 1
    ring
  refine ⟨hlen, ?_⟩
  rw [hlen, T.obliqueSide_eq, Real.sq_sqrt (by positivity)]
  simp only [toEuclideanTrapezoid]
  congr 1
  ring

/-- Left sub-trapezoid of a right trapezoid under a vertical transversal cut at `x ∈ (0, h)`,
which is again a right trapezoid. -/
@[expose] def leftSubRightTrapezoid (T : RightTrapezoid) (x : ℝ) (hx0 : 0 < x)
    (hxh : x < T.height) : RightTrapezoid :=
  { baseLeft := T.baseLeft, baseRight := T.toEuclideanTrapezoid.transversalLength x, height := x,
    baseLeft_pos := T.baseLeft_pos,
    baseRight_pos := T.toEuclideanTrapezoid.transversalLength_pos (le_of_lt hx0) (le_of_lt hxh),
    height_pos := hx0 }

/-- Right sub-trapezoid of a right trapezoid under a vertical transversal cut at `x ∈ (0, h)`,
which is again a right trapezoid. -/
@[expose] def rightSubRightTrapezoid (T : RightTrapezoid) (x : ℝ) (hx0 : 0 < x)
    (hxh : x < T.height) : RightTrapezoid :=
  { baseLeft := T.toEuclideanTrapezoid.transversalLength x, baseRight := T.baseRight,
    height := T.height - x,
    baseLeft_pos := T.toEuclideanTrapezoid.transversalLength_pos (le_of_lt hx0) (le_of_lt hxh),
    baseRight_pos := T.baseRight_pos, height_pos := sub_pos.mpr hxh }

/-- The left sub-right-trapezoid agrees as a planar trapezoid with the left transversal
sub-trapezoid of `T`. -/
theorem leftSubRightTrapezoid_toEuclideanTrapezoid (T : RightTrapezoid) {x : ℝ}
    (hx0 : 0 < x) (hxh : x < T.height) :
    (T.leftSubRightTrapezoid x hx0 hxh).toEuclideanTrapezoid =
      T.toEuclideanTrapezoid.leftSubTrapezoid x hx0 hxh := by
  ext
  · rfl
  · rfl
  · rfl
  · rfl
  · change -T.toEuclideanTrapezoid.transversalLength x =
      (1 - x / T.height) * (-T.baseLeft) + (x / T.height) * (-T.baseRight)
    simp only [toEuclideanTrapezoid, EuclideanTrapezoid.transversalLength]
    ring

/-- The right sub-right-trapezoid agrees as a planar trapezoid with the right transversal
sub-trapezoid of `T`. -/
theorem rightSubRightTrapezoid_toEuclideanTrapezoid (T : RightTrapezoid) {x : ℝ}
    (hx0 : 0 < x) (hxh : x < T.height) :
    (T.rightSubRightTrapezoid x hx0 hxh).toEuclideanTrapezoid =
      T.toEuclideanTrapezoid.rightSubTrapezoid x hx0 hxh := by
  ext
  · rfl
  · rfl
  · rfl
  · change -T.toEuclideanTrapezoid.transversalLength x =
      (1 - x / T.height) * (-T.baseLeft) + (x / T.height) * (-T.baseRight)
    simp only [toEuclideanTrapezoid, EuclideanTrapezoid.transversalLength]
    ring
  · rfl

/-- When `a ≠ b`, the lower midpoint sub-trapezoid `Λ₂` fails to preserve the right-trapezoid
shape: neither its top edge `DC` nor its bottom edge `AB` is orthogonal to the left base `AD`. -/
theorem bottomMidpointSubTrapezoid_not_orthogonal_of_ne (T : RightTrapezoid)
    (hab : T.baseLeft ≠ T.baseRight) :
    inner ℝ (T.bottomMidpointSubTrapezoid.vertexC - T.bottomMidpointSubTrapezoid.vertexD)
        (T.bottomMidpointSubTrapezoid.vertexD - T.bottomMidpointSubTrapezoid.vertexA) ≠ 0 ∧
      inner ℝ (T.bottomMidpointSubTrapezoid.vertexB - T.bottomMidpointSubTrapezoid.vertexA)
        (T.bottomMidpointSubTrapezoid.vertexD - T.bottomMidpointSubTrapezoid.vertexA) ≠ 0 := by
  have hsub : T.baseLeft - T.baseRight ≠ 0 := sub_ne_zero.mpr hab
  have ha : T.baseLeft ≠ 0 := ne_of_gt T.baseLeft_pos
  constructor <;>
  · rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [bottomMidpointSubTrapezoid, EuclideanTrapezoid.vertexA, EuclideanTrapezoid.vertexB,
      EuclideanTrapezoid.vertexC, EuclideanTrapezoid.vertexD, PiLp.sub_apply, mkPoint_zero,
      mkPoint_one, RCLike.inner_apply, conj_trivial]
    intro h
    ring_nf at h
    have hmul : T.baseLeft * (T.baseLeft - T.baseRight) = 0 := by linarith
    exact mul_ne_zero ha hsub hmul

end RightTrapezoid

/-- Concrete non-degenerate oblique trapezoid (`a = 7`, `b = 1`, `h = 4`, `yA = 1`, `yB = 3`),
where the Babylonian transversal bisector has exact length `5` at `x = 4 / 3`. -/
@[expose] def sampleTrapezoid : EuclideanTrapezoid where
  baseLeft := 7
  baseRight := 1
  height := 4
  yA := 1
  yB := 3
  baseLeft_pos := by norm_num
  baseRight_pos := by norm_num
  height_pos := by norm_num

/-- Concrete non-degenerate right trapezoid (`a = 7`, `b = 1`, `h = 4`) illustrating both
bisection formulas. -/
@[expose] def sampleRightTrapezoid : RightTrapezoid where
  baseLeft := 7
  baseRight := 1
  height := 4
  baseLeft_pos := by norm_num
  baseRight_pos := by norm_num
  height_pos := by norm_num

theorem sampleTrapezoid_area :
    sampleTrapezoid.area = 16 := by
  norm_num [sampleTrapezoid, EuclideanTrapezoid.area]

theorem sampleTrapezoid_volume :
    (MeasureTheory.volume sampleTrapezoid.region).toReal = 16 := by
  rw [sampleTrapezoid.volume_region_eq_area, sampleTrapezoid_area]

theorem sampleTrapezoid_bisector_length :
    sampleTrapezoid.transversalLength (4 / 3) = 5 := by
  norm_num [sampleTrapezoid, EuclideanTrapezoid.transversalLength]

theorem sampleRightTrapezoid_midpointBisector_length :
    sampleRightTrapezoid.midpointBisectorLength = 5 := by
  rw [(sampleRightTrapezoid.midpointBisectorLength_eq).1]
  have h25 : (4 : ℝ) ^ 2 + ((7 - 1) / 2) ^ 2 = (5 : ℝ) ^ 2 := by norm_num
  simp only [RightTrapezoid.toEuclideanTrapezoid, sampleRightTrapezoid, h25]
  exact Real.sqrt_sq (by norm_num)

end Papers.arxiv_2211_11139
