module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Meijer, Tillmann Miltzow, "Sometimes
   Two Irrational Guards are Needed", arXiv:2212.01211, https://arxiv.org/abs/2212.01211, DOI:
   https://doi.org/10.46298/dmtcs.11563. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_01211.Defs

import Mathlib.Analysis.Convex.Segment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Bounded

/-!
# X-Monotone Slab Geometry and Convex Portal Visibility

Reusable planar geometry infrastructure for `Papers.arxiv_2212_01211`:

1. **Affine and vertical segment characterizations**: exact coordinate characterizations of
   `affineSegment ℝ` for non-vertical affine segments and vertical segments in
   `EuclideanSpace ℝ (Fin 2)`.
2. **X-monotone slab chains (`Slab`, `SlabChain`)**: unions of consecutive closed vertical
   trapezoids with overlapping vertical ranges at every interior join. Every slab chain defines
   a compact region with nonempty interior, convex (hence preconnected) vertical slices, an
   explicit frontier upper bound (`SlabChain.frontier_region_subset`), and escaping rays from
   every exterior point (`SlabChain.exists_escaping_ray_of_notMem`).
3. **Convex portal visibility lemmas**: two-region and three-region visibility criteria for
   segments crossing convex portal interfaces (`sees_union_of_crossing`,
   `sees_union₃_of_crossings`).
-/

public section

namespace Papers.arxiv_2212_01211

open Set

/-! ### Coordinate characterizations of planar segments -/

/-- Coordinate characterization of a non-vertical affine segment between `(a, m*a + c)` and
`(b, m*b + c)` with `a < b`. -/
theorem mem_affineSegment_affine {a b m c : ℝ} (hab : a < b) {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ affineSegment ℝ (pt a (m * a + c)) (pt b (m * b + c)) ↔
      a ≤ p 0 ∧ p 0 ≤ b ∧ p 1 = m * p 0 + c := by
  rw [affineSegment_eq_segment, segment_eq_image_lineMap]
  constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    have h0 : AffineMap.lineMap (pt a (m * a + c)) (pt b (m * b + c)) t 0 =
        (1 - t) * a + t * b := by simp [lineMap_zero]
    have h1 : AffineMap.lineMap (pt a (m * a + c)) (pt b (m * b + c)) t 1 =
        (1 - t) * (m * a + c) + t * (m * b + c) := by simp [lineMap_one]
    rw [h0, h1]
    refine ⟨by nlinarith, by nlinarith, by ring⟩
  · rintro ⟨ha, hb, hy⟩
    refine ⟨(p 0 - a) / (b - a), ⟨div_nonneg (by linarith) (by linarith),
      (div_le_one (by linarith)).mpr (by linarith)⟩, ?_⟩
    have hne : b - a ≠ 0 := by linarith
    apply plane_ext
    · rw [lineMap_zero]
      simp only [pt_zero]
      field_simp [hne]
      ring
    · rw [lineMap_one]
      simp only [pt_one]
      rw [hy]
      field_simp [hne]
      ring

/-- Coordinate characterization of a vertical segment between `(x, y₁)` and `(x, y₂)` with
`y₁ ≤ y₂`. -/
theorem mem_affineSegment_vertical {x y₁ y₂ : ℝ} (hy : y₁ ≤ y₂) {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ affineSegment ℝ (pt x y₁) (pt x y₂) ↔ p 0 = x ∧ y₁ ≤ p 1 ∧ p 1 ≤ y₂ := by
  rw [affineSegment_eq_segment, segment_eq_image_lineMap]
  constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    have h0 : AffineMap.lineMap (pt x y₁) (pt x y₂) t 0 = x := by
      rw [lineMap_zero]; simp; ring
    have h1 : AffineMap.lineMap (pt x y₁) (pt x y₂) t 1 = (1 - t) * y₁ + t * y₂ := by
      rw [lineMap_one]; simp
    rw [h0, h1]
    exact ⟨rfl, by nlinarith, by nlinarith⟩
  · rintro ⟨hx, hlo, hhi⟩
    by_cases heq : y₁ = y₂
    · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      apply plane_ext
      · rw [lineMap_zero]; simp [hx]
      · rw [lineMap_one]; simp; linarith
    · have hlt : y₁ < y₂ := lt_of_le_of_ne hy heq
      have hne : y₂ - y₁ ≠ 0 := by linarith
      refine ⟨(p 1 - y₁) / (y₂ - y₁), ⟨div_nonneg (by linarith) (by linarith),
        (div_le_one (by linarith)).mpr (by linarith)⟩, ?_⟩
      apply plane_ext
      · rw [lineMap_zero]; simp [hx]; ring
      · rw [lineMap_one]; simp only [pt_one]; field_simp [hne]; ring

/-! ### X-monotone slabs and slab chains -/

/-- A closed vertical trapezoid `{ (x, y) | a ≤ x ≤ b ∧ lo x ≤ y ≤ hi x }` with affine lower and
upper edges `lo` and `hi` that are strictly separated on `(a, b)`. -/
structure Slab where
  /-- Left x-coordinate. -/
  a : ℝ
  /-- Right x-coordinate. -/
  b : ℝ
  /-- The slab has positive width. -/
  hab : a < b
  /-- Slope of the lower edge. -/
  mLo : ℝ
  /-- Intercept of the lower edge. -/
  cLo : ℝ
  /-- Slope of the upper edge. -/
  mHi : ℝ
  /-- Intercept of the upper edge. -/
  cHi : ℝ
  /-- Lower edge does not exceed upper edge at the left endpoint. -/
  lo_le_hi_left : mLo * a + cLo ≤ mHi * a + cHi
  /-- Lower edge does not exceed upper edge at the right endpoint. -/
  lo_le_hi_right : mLo * b + cLo ≤ mHi * b + cHi
  /-- Strict separation at least at one endpoint (hence throughout `(a, b)`). -/
  lo_lt_hi_end : mLo * a + cLo < mHi * a + cHi ∨ mLo * b + cLo < mHi * b + cHi

namespace Slab

/-- Lower bounding affine function of a slab. -/
def lo (s : Slab) (x : ℝ) : ℝ := s.mLo * x + s.cLo

/-- Upper bounding affine function of a slab. -/
def hi (s : Slab) (x : ℝ) : ℝ := s.mHi * x + s.cHi

/-- The closed trapezoid region of a slab in `ℝ²`. -/
def region (s : Slab) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | s.a ≤ p 0 ∧ p 0 ≤ s.b ∧ s.lo (p 0) ≤ p 1 ∧ p 1 ≤ s.hi (p 0)}

/-- Evaluation formula for `Slab.lo`. -/
theorem lo_eq (s : Slab) (x : ℝ) : s.lo x = s.mLo * x + s.cLo := by rfl

/-- Evaluation formula for `Slab.hi`. -/
theorem hi_eq (s : Slab) (x : ℝ) : s.hi x = s.mHi * x + s.cHi := by rfl

/-- Membership characterization for `Slab.region`. -/
theorem mem_region_iff {s : Slab} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ s.region ↔ s.a ≤ p 0 ∧ p 0 ≤ s.b ∧ s.lo (p 0) ≤ p 1 ∧ p 1 ≤ s.hi (p 0) := by rfl

/-- Lower bound is at most upper bound throughout `[a, b]`. -/
theorem lo_le_hi (s : Slab) {x : ℝ} (hxa : s.a ≤ x) (hxb : x ≤ s.b) : s.lo x ≤ s.hi x := by
  have hba : 0 < s.b - s.a := sub_pos.mpr s.hab
  have h1 : s.lo s.a ≤ s.hi s.a := s.lo_le_hi_left
  have h2 : s.lo s.b ≤ s.hi s.b := s.lo_le_hi_right
  have ht0 : 0 ≤ (x - s.a) / (s.b - s.a) := div_nonneg (by linarith) hba.le
  have ht1 : 0 ≤ (s.b - x) / (s.b - s.a) := div_nonneg (by linarith) hba.le
  have hlin : s.hi x - s.lo x =
      ((s.b - x) / (s.b - s.a)) * (s.hi s.a - s.lo s.a) +
      ((x - s.a) / (s.b - s.a)) * (s.hi s.b - s.lo s.b) := by
    simp only [lo, hi]; field_simp [hba.ne']; ring
  linarith [mul_nonneg ht1 (sub_nonneg.mpr h1), mul_nonneg ht0 (sub_nonneg.mpr h2)]

/-- Lower bound is strictly below upper bound throughout `(a, b)`. -/
theorem lo_lt_hi (s : Slab) {x : ℝ} (hxa : s.a < x) (hxb : x < s.b) : s.lo x < s.hi x := by
  have hba : 0 < s.b - s.a := sub_pos.mpr s.hab
  have h1 : s.lo s.a ≤ s.hi s.a := s.lo_le_hi_left
  have h2 : s.lo s.b ≤ s.hi s.b := s.lo_le_hi_right
  have ht0 : 0 < (x - s.a) / (s.b - s.a) := div_pos (by linarith) hba
  have ht1 : 0 < (s.b - x) / (s.b - s.a) := div_pos (by linarith) hba
  have hlin : s.hi x - s.lo x =
      ((s.b - x) / (s.b - s.a)) * (s.hi s.a - s.lo s.a) +
      ((x - s.a) / (s.b - s.a)) * (s.hi s.b - s.lo s.b) := by
    simp only [lo, hi]; field_simp [hba.ne']; ring
  rcases s.lo_lt_hi_end with hlt | hlt
  · have hA : 0 < ((s.b - x) / (s.b - s.a)) * (s.hi s.a - s.lo s.a) :=
      mul_pos ht1 (by unfold lo hi; linarith)
    have hB : 0 ≤ ((x - s.a) / (s.b - s.a)) * (s.hi s.b - s.lo s.b) :=
      mul_nonneg ht0.le (sub_nonneg.mpr h2)
    linarith
  · have hA : 0 ≤ ((s.b - x) / (s.b - s.a)) * (s.hi s.a - s.lo s.a) :=
      mul_nonneg ht1.le (sub_nonneg.mpr h1)
    have hB : 0 < ((x - s.a) / (s.b - s.a)) * (s.hi s.b - s.lo s.b) :=
      mul_pos ht0 (by unfold lo hi; linarith)
    linarith

/-- Continuity of the `k`-th coordinate projection on `EuclideanSpace ℝ (Fin 2)`. -/
private lemma continuous_coord (i : Fin 2) :
    Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ p i) :=
  (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i)

/-- Every slab region is closed. -/
theorem isClosed_region (s : Slab) : IsClosed s.region := by
  have hc0 := continuous_coord 0
  have hc1 := continuous_coord 1
  have hlo_cont : Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ s.lo (p 0)) :=
    (continuous_const.mul hc0).add continuous_const
  have hhi_cont : Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ s.hi (p 0)) :=
    (continuous_const.mul hc0).add continuous_const
  have h1 : IsClosed {p : EuclideanSpace ℝ (Fin 2) | s.a ≤ p 0} := isClosed_le continuous_const hc0
  have h2 : IsClosed {p : EuclideanSpace ℝ (Fin 2) | p 0 ≤ s.b} := isClosed_le hc0 continuous_const
  have h3 : IsClosed {p : EuclideanSpace ℝ (Fin 2) | s.lo (p 0) ≤ p 1} := isClosed_le hlo_cont hc1
  have h4 : IsClosed {p : EuclideanSpace ℝ (Fin 2) | p 1 ≤ s.hi (p 0)} := isClosed_le hc1 hhi_cont
  have hEq : s.region = {p | s.a ≤ p 0} ∩ {p | p 0 ≤ s.b} ∩
      {p | s.lo (p 0) ≤ p 1} ∩ {p | p 1 ≤ s.hi (p 0)} := by
    ext p; simp [region, and_assoc]
  rw [hEq]
  exact ((h1.inter h2).inter h3).inter h4

/-- Every slab region is compact. -/
theorem isCompact_region (s : Slab) : IsCompact s.region := by
  rw [Metric.isCompact_iff_isClosed_bounded]
  refine ⟨s.isClosed_region, ?_⟩
  let M : ℝ := max (max |s.a| |s.b|)
    (max (max |s.lo s.a| |s.lo s.b|) (max |s.hi s.a| |s.hi s.b|))
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨2 * M + 1, fun p hp ↦ ?_⟩
  rcases hp with ⟨hxa, hxb, hlo, hhi⟩
  have hM0 : 0 ≤ M := le_trans (abs_nonneg s.a) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hxabs : |p 0| ≤ M := by
    rw [abs_le]
    have haM : |s.a| ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
    have hbM : |s.b| ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
    constructor <;> linarith [(abs_le.mp haM).1, (abs_le.mp hbM).2]
  have hyabs : |p 1| ≤ M := by
    have hba : 0 < s.b - s.a := sub_pos.mpr s.hab
    have hlo_ge : min (s.lo s.a) (s.lo s.b) ≤ s.lo (p 0) := by
      have hlin : s.lo (p 0) = ((s.b - p 0) / (s.b - s.a)) * s.lo s.a +
          ((p 0 - s.a) / (s.b - s.a)) * s.lo s.b := by
        simp only [lo]; field_simp [hba.ne']; ring
      have ht0 : 0 ≤ (p 0 - s.a) / (s.b - s.a) := div_nonneg (by linarith) hba.le
      have ht1 : 0 ≤ (s.b - p 0) / (s.b - s.a) := div_nonneg (by linarith) hba.le
      have hsum : (s.b - p 0) / (s.b - s.a) + (p 0 - s.a) / (s.b - s.a) = 1 := by
        field_simp [hba.ne']; ring
      have hm1 : ((s.b - p 0) / (s.b - s.a)) * min (s.lo s.a) (s.lo s.b) ≤
          ((s.b - p 0) / (s.b - s.a)) * s.lo s.a :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) ht1
      have hm2 : ((p 0 - s.a) / (s.b - s.a)) * min (s.lo s.a) (s.lo s.b) ≤
          ((p 0 - s.a) / (s.b - s.a)) * s.lo s.b :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) ht0
      have hcomb : ((s.b - p 0) / (s.b - s.a)) * min (s.lo s.a) (s.lo s.b) +
          ((p 0 - s.a) / (s.b - s.a)) * min (s.lo s.a) (s.lo s.b) =
          min (s.lo s.a) (s.lo s.b) := by
        rw [← add_mul, hsum, one_mul]
      linarith
    have hhi_le : s.hi (p 0) ≤ max (s.hi s.a) (s.hi s.b) := by
      have hlin : s.hi (p 0) = ((s.b - p 0) / (s.b - s.a)) * s.hi s.a +
          ((p 0 - s.a) / (s.b - s.a)) * s.hi s.b := by
        simp only [hi]; field_simp [hba.ne']; ring
      have ht0 : 0 ≤ (p 0 - s.a) / (s.b - s.a) := div_nonneg (by linarith) hba.le
      have ht1 : 0 ≤ (s.b - p 0) / (s.b - s.a) := div_nonneg (by linarith) hba.le
      have hsum : (s.b - p 0) / (s.b - s.a) + (p 0 - s.a) / (s.b - s.a) = 1 := by
        field_simp [hba.ne']; ring
      have hm1 : ((s.b - p 0) / (s.b - s.a)) * s.hi s.a ≤
          ((s.b - p 0) / (s.b - s.a)) * max (s.hi s.a) (s.hi s.b) :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) ht1
      have hm2 : ((p 0 - s.a) / (s.b - s.a)) * s.hi s.b ≤
          ((p 0 - s.a) / (s.b - s.a)) * max (s.hi s.a) (s.hi s.b) :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) ht0
      have hcomb : ((s.b - p 0) / (s.b - s.a)) * max (s.hi s.a) (s.hi s.b) +
          ((p 0 - s.a) / (s.b - s.a)) * max (s.hi s.a) (s.hi s.b) =
          max (s.hi s.a) (s.hi s.b) := by
        rw [← add_mul, hsum, one_mul]
      linarith
    have hloa : |s.lo s.a| ≤ M :=
      le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
    have hlob : |s.lo s.b| ≤ M :=
      le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
    have hhia : |s.hi s.a| ≤ M :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    have hhib : |s.hi s.b| ≤ M :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    rw [abs_le]
    constructor
    · have : -M ≤ min (s.lo s.a) (s.lo s.b) :=
        le_min (abs_le.mp hloa).1 (abs_le.mp hlob).1
      linarith
    · have : max (s.hi s.a) (s.hi s.b) ≤ M :=
        max_le (abs_le.mp hhia).2 (abs_le.mp hhib).2
      linarith
  rw [Metric.mem_closedBall, dist_zero_right]
  have hnorm : ‖p‖ ≤ |p 0| + |p 1| := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    have hsq : ‖p 0‖ ^ 2 + ‖p 1‖ ^ 2 ≤ (|p 0| + |p 1|) ^ 2 := by
      simp only [Real.norm_eq_abs]
      nlinarith [abs_nonneg (p 0), abs_nonneg (p 1)]
    exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩
  linarith

/-- Every slab region is convex. -/
theorem convex_region (s : Slab) : Convex ℝ s.region := by
  intro p hp q hq a b ha hb hab
  have h0 : (a • p + b • q) 0 = a * p 0 + b * q 0 := by simp
  have h1 : (a • p + b • q) 1 = a * p 1 + b * q 1 := by simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h0]
    have h1' := mul_le_mul_of_nonneg_left hp.1 ha
    have h2' := mul_le_mul_of_nonneg_left hq.1 hb
    have hs : a * s.a + b * s.a = s.a := by rw [← add_mul, hab, one_mul]
    linarith
  · rw [h0]
    have h1' := mul_le_mul_of_nonneg_left hp.2.1 ha
    have h2' := mul_le_mul_of_nonneg_left hq.2.1 hb
    have hs : a * s.b + b * s.b = s.b := by rw [← add_mul, hab, one_mul]
    linarith
  · rw [h0, h1]
    simp only [lo]
    have h1' := mul_le_mul_of_nonneg_left hp.2.2.1 ha
    have h2' := mul_le_mul_of_nonneg_left hq.2.2.1 hb
    simp only [lo] at h1' h2'
    have hlin : s.mLo * (a * p 0 + b * q 0) + s.cLo =
        a * (s.mLo * p 0 + s.cLo) + b * (s.mLo * q 0 + s.cLo) := by
      have : s.cLo = (a + b) * s.cLo := by rw [hab, one_mul]
      linarith
    linarith
  · rw [h0, h1]
    simp only [hi]
    have h1' := mul_le_mul_of_nonneg_left hp.2.2.2 ha
    have h2' := mul_le_mul_of_nonneg_left hq.2.2.2 hb
    simp only [hi] at h1' h2'
    have hlin : s.mHi * (a * p 0 + b * q 0) + s.cHi =
        a * (s.mHi * p 0 + s.cHi) + b * (s.mHi * q 0 + s.cHi) := by
      have : s.cHi = (a + b) * s.cHi := by rw [hab, one_mul]
      linarith
    linarith

/-- Every slab region has nonempty interior. -/
theorem interior_region_nonempty (s : Slab) : (interior s.region).Nonempty := by
  let xm : ℝ := (s.a + s.b) / 2
  have hxm_a : s.a < xm := by simp only [xm]; linarith [s.hab]
  have hxm_b : xm < s.b := by simp only [xm]; linarith [s.hab]
  have hlt : s.lo xm < s.hi xm := s.lo_lt_hi hxm_a hxm_b
  let ym : ℝ := (s.lo xm + s.hi xm) / 2
  let U : Set (EuclideanSpace ℝ (Fin 2)) :=
    {p | s.a < p 0 ∧ p 0 < s.b ∧ s.lo (p 0) < p 1 ∧ p 1 < s.hi (p 0)}
  have hc0 := continuous_coord 0
  have hc1 := continuous_coord 1
  have hlo_cont : Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ s.lo (p 0)) :=
    (continuous_const.mul hc0).add continuous_const
  have hhi_cont : Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ s.hi (p 0)) :=
    (continuous_const.mul hc0).add continuous_const
  have hUeq : U = {p | s.a < p 0} ∩ {p | p 0 < s.b} ∩
      {p | s.lo (p 0) < p 1} ∩ {p | p 1 < s.hi (p 0)} := by
    ext p; simp [U, and_assoc]
  have hUopen : IsOpen U := by
    rw [hUeq]
    exact (((isOpen_lt continuous_const hc0).inter (isOpen_lt hc0 continuous_const)).inter
      (isOpen_lt hlo_cont hc1)).inter (isOpen_lt hc1 hhi_cont)
  have hUsub : U ⊆ s.region := fun p ⟨h1, h2, h3, h4⟩ ↦ ⟨h1.le, h2.le, h3.le, h4.le⟩
  refine ⟨pt xm ym, mem_interior.mpr ⟨U, hUsub, hUopen, ?_⟩⟩
  simp only [U, mem_ofPred_eq, pt_zero, pt_one, ym]
  exact ⟨hxm_a, hxm_b, by linarith, by linarith⟩

end Slab

/-- A chain of `n ≥ 1` consecutive vertical slabs with strictly overlapping vertical ranges at
every interior junction. -/
structure SlabChain (n : ℕ) where
  /-- The chain is nonempty. -/
  hn : 0 < n
  /-- The `n` slabs in left-to-right order. -/
  slabs : Fin n → Slab
  /-- Consecutive slabs meet along the same vertical line. -/
  join_eq : ∀ (k : ℕ) (hk : k + 1 < n),
    (slabs ⟨k, by omega⟩).b = (slabs ⟨k + 1, hk⟩).a
  /-- Adjacent slabs strictly overlap vertically at every interior junction. -/
  join_overlap : ∀ (k : ℕ) (hk : k + 1 < n),
    max ((slabs ⟨k, by omega⟩).lo (slabs ⟨k, by omega⟩).b)
        ((slabs ⟨k + 1, hk⟩).lo (slabs ⟨k + 1, hk⟩).a) <
    min ((slabs ⟨k, by omega⟩).hi (slabs ⟨k, by omega⟩).b)
        ((slabs ⟨k + 1, hk⟩).hi (slabs ⟨k + 1, hk⟩).a)

namespace SlabChain

variable {n : ℕ} (C : SlabChain n)

/-- The union of all slab regions in the chain. -/
def region : Set (EuclideanSpace ℝ (Fin 2)) :=
  ⋃ k : Fin n, (C.slabs k).region

/-- Membership characterization for `SlabChain.region`. -/
theorem mem_region_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ C.region ↔ ∃ k : Fin n, p ∈ (C.slabs k).region := by
  simp only [region, mem_iUnion]

/-- Left endpoint of the chain. -/
def xMin : ℝ := (C.slabs ⟨0, C.hn⟩).a

/-- Right endpoint of the chain. -/
def xMax : ℝ := (C.slabs ⟨n - 1, Nat.sub_lt C.hn Nat.zero_lt_one⟩).b

/-- Monotonicity of slab left/right endpoints along the chain. -/
theorem b_le_a_of_lt {i j : Fin n} (hij : i < j) : (C.slabs i).b ≤ (C.slabs j).a := by
  have hstep : ∀ d : ℕ, ∀ (k : ℕ) (hk : k + d < n),
      (C.slabs ⟨k, by omega⟩).a ≤ (C.slabs ⟨k + d, hk⟩).a := by
    intro d
    induction d with
    | zero => intro k hk; exact le_rfl
    | succ d ih =>
      intro k hk
      have h1 : (C.slabs ⟨k, by omega⟩).a ≤ (C.slabs ⟨k + d, by omega⟩).a :=
        ih k (by omega)
      have h2 : (C.slabs ⟨k + d, by omega⟩).a < (C.slabs ⟨k + d, by omega⟩).b :=
        (C.slabs ⟨k + d, by omega⟩).hab
      have h3 : (C.slabs ⟨k + d, by omega⟩).b = (C.slabs ⟨k + d + 1, hk⟩).a :=
        C.join_eq (k + d) hk
      have hfin : (⟨k + d + 1, hk⟩ : Fin n) = ⟨k + (d + 1), hk⟩ := by
        ext; simp; omega
      rw [hfin] at h3
      linarith
  have hi1 : i.val + 1 < n := by omega
  have hjoin : (C.slabs i).b = (C.slabs ⟨i.val + 1, hi1⟩).a := by
    simpa [Fin.eta] using C.join_eq i.val hi1
  have hrest := hstep (j.val - (i.val + 1)) (i.val + 1) (by omega)
  have hj : (⟨i.val + 1 + (j.val - (i.val + 1)), by omega⟩ : Fin n) = j := by
    ext; simp; omega
  rw [hj] at hrest
  linarith

/-- Non-adjacent slabs are strictly separated in `x`. -/
theorem b_lt_a_of_succ_lt {i j : Fin n} (hij : i.val + 1 < j.val) :
    (C.slabs i).b < (C.slabs j).a := by
  have hi1 : i.val + 1 < n := by omega
  have hjoin : (C.slabs i).b = (C.slabs ⟨i.val + 1, hi1⟩).a := by
    simpa [Fin.eta] using C.join_eq i.val hi1
  have hhab : (C.slabs ⟨i.val + 1, hi1⟩).a < (C.slabs ⟨i.val + 1, hi1⟩).b :=
    (C.slabs ⟨i.val + 1, hi1⟩).hab
  have hle : (C.slabs ⟨i.val + 1, hi1⟩).b ≤ (C.slabs j).a :=
    C.b_le_a_of_lt (by exact Fin.mk_lt_mk.mpr hij)
  linarith

/-- Every point in `C.region` satisfies `C.xMin ≤ p 0 ≤ C.xMax`. -/
theorem x_bounds_of_mem {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ C.region) :
    C.xMin ≤ p 0 ∧ p 0 ≤ C.xMax := by
  rw [region, mem_iUnion] at hp
  obtain ⟨k, hxa, hxb, -, -⟩ := hp
  constructor
  · by_cases hk : k.val = 0
    · have hk0 : k = ⟨0, C.hn⟩ := Fin.ext hk
      rw [hk0] at hxa
      exact hxa
    · have hlt : (⟨0, C.hn⟩ : Fin n) < k := Fin.mk_lt_mk.mpr (by omega)
      have := C.b_le_a_of_lt hlt
      have := (C.slabs ⟨0, C.hn⟩).hab
      unfold xMin; linarith
  · by_cases hk : k.val = n - 1
    · have hkl : k = ⟨n - 1, Nat.sub_lt C.hn Nat.zero_lt_one⟩ := Fin.ext hk
      rw [hkl] at hxb
      exact hxb
    · have hlt : k < (⟨n - 1, Nat.sub_lt C.hn Nat.zero_lt_one⟩ : Fin n) :=
        Fin.mk_lt_mk.mpr (by omega)
      have := C.b_le_a_of_lt hlt
      have := (C.slabs ⟨n - 1, Nat.sub_lt C.hn Nat.zero_lt_one⟩).hab
      unfold xMax; linarith

/-- A point strictly inside slab `k`'s x-interval can only belong to slab `k`. -/
theorem eq_of_mem_of_Ioo {k j : Fin n} {p : EuclideanSpace ℝ (Fin 2)}
    (hxa : (C.slabs k).a < p 0) (hxb : p 0 < (C.slabs k).b)
    (hp : p ∈ (C.slabs j).region) : j = k := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := C.b_le_a_of_lt hlt
    linarith [hp.2.1]
  · have := C.b_le_a_of_lt hgt
    linarith [hp.1]

/-- The slab chain region is compact. -/
theorem isCompact_region : IsCompact C.region :=
  isCompact_iUnion fun k ↦ (C.slabs k).isCompact_region

/-- The slab chain region is closed. -/
theorem isClosed_region : IsClosed C.region :=
  C.isCompact_region.isClosed

/-- The slab chain region has nonempty interior. -/
theorem interior_region_nonempty : (interior C.region).Nonempty := by
  obtain ⟨p, hp⟩ := (C.slabs ⟨0, C.hn⟩).interior_region_nonempty
  exact ⟨p, interior_mono (subset_iUnion (fun k ↦ (C.slabs k).region) ⟨0, C.hn⟩) hp⟩

/-- Every vertical slice of a slab chain region is convex (hence preconnected). -/
theorem convex_verticalSlice (c : ℝ) :
    Convex ℝ (C.region ∩ {p | p 0 = c}) := by
  intro p ⟨hpR, hpc⟩ q ⟨hqR, hqc⟩ a b ha hb hab
  rw [mem_ofPred_eq] at hpc hqc
  have hcomb0 : (a • p + b • q) 0 = c := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hpc, hqc]
    rw [← add_mul, hab, one_mul]
  refine ⟨?_, hcomb0⟩
  rw [region, mem_iUnion] at hpR hqR
  obtain ⟨i, hi⟩ := hpR
  obtain ⟨j, hj⟩ := hqR
  by_cases hij : i = j
  · subst hij
    rw [region, mem_iUnion]
    have hp1_lo : (C.slabs i).lo c ≤ p 1 := by rw [← hpc]; exact hi.2.2.1
    have hq1_lo : (C.slabs i).lo c ≤ q 1 := by rw [← hqc]; exact hj.2.2.1
    have hp1_hi : p 1 ≤ (C.slabs i).hi c := by rw [← hpc]; exact hi.2.2.2
    have hq1_hi : q 1 ≤ (C.slabs i).hi c := by rw [← hqc]; exact hj.2.2.2
    refine ⟨i, by rw [hcomb0, ← hpc]; exact hi.1, by rw [hcomb0, ← hpc]; exact hi.2.1, ?_, ?_⟩
    · rw [hcomb0]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have hm1 := mul_le_mul_of_nonneg_left hp1_lo ha
      have hm2 := mul_le_mul_of_nonneg_left hq1_lo hb
      have hs : a * (C.slabs i).lo c + b * (C.slabs i).lo c = (C.slabs i).lo c := by
        rw [← add_mul, hab, one_mul]
      linarith
    · rw [hcomb0]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have hm1 := mul_le_mul_of_nonneg_left hp1_hi ha
      have hm2 := mul_le_mul_of_nonneg_left hq1_hi hb
      have hs : a * (C.slabs i).hi c + b * (C.slabs i).hi c = (C.slabs i).hi c := by
        rw [← add_mul, hab, one_mul]
      linarith
  · have hadj : ∀ {u v : Fin n}, u < v → c ∈ Icc (C.slabs u).a (C.slabs u).b →
        c ∈ Icc (C.slabs v).a (C.slabs v).b →
        v.val = u.val + 1 ∧ (C.slabs u).b = c ∧ (C.slabs v).a = c := by
      intro u v huv hu hv
      have hbu : (C.slabs u).b ≤ (C.slabs v).a := C.b_le_a_of_lt huv
      have heq1 : (C.slabs u).b = c := le_antisymm (by linarith [hv.1, hu.2]) hu.2
      have heq2 : (C.slabs v).a = c := le_antisymm hv.1 (by linarith [hu.2])
      have hv1 : v.val = u.val + 1 := by
        by_contra hne
        have hlt2 : u.val + 1 < v.val := by omega
        have := C.b_lt_a_of_succ_lt hlt2
        linarith
      exact ⟨hv1, heq1, heq2⟩
    have hcase : ∀ {u v : Fin n} (p' q' : EuclideanSpace ℝ (Fin 2)) (a' b' : ℝ),
        u < v → 0 ≤ a' → 0 ≤ b' → a' + b' = 1 →
        p' ∈ (C.slabs u).region → p' 0 = c →
        q' ∈ (C.slabs v).region → q' 0 = c →
        a' • p' + b' • q' ∈ C.region := by
      intro u v p' q' a' b' huv ha' hb' hab' hp' hpc' hq' hqc'
      obtain ⟨hv1, hbu, hav⟩ := hadj huv ⟨by linarith [hp'.1], by linarith [hp'.2.1]⟩
        ⟨by linarith [hq'.1], by linarith [hq'.2.1]⟩
      have hu1 : u.val + 1 < n := by omega
      have hv_eq : v = ⟨u.val + 1, hu1⟩ := Fin.ext hv1
      have hov := C.join_overlap u.val hu1
      have hu_eq : (⟨u.val, by omega⟩ : Fin n) = u := Fin.eta u _
      rw [hu_eq, ← hv_eq, hbu, hav] at hov
      have h0 : (a' • p' + b' • q') 0 = c := by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hpc', hqc']
        rw [← add_mul, hab', one_mul]
      set y := (a' • p' + b' • q') 1
      have hy_min : min ((C.slabs u).lo c) ((C.slabs v).lo c) ≤ y := by
        have hp1 : min ((C.slabs u).lo c) ((C.slabs v).lo c) ≤ p' 1 :=
          le_trans (min_le_left _ _) (by rw [← hpc']; exact hp'.2.2.1)
        have hq1 : min ((C.slabs u).lo c) ((C.slabs v).lo c) ≤ q' 1 :=
          le_trans (min_le_right _ _) (by rw [← hqc']; exact hq'.2.2.1)
        simp only [y, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        have hm1 := mul_le_mul_of_nonneg_left hp1 ha'
        have hm2 := mul_le_mul_of_nonneg_left hq1 hb'
        have hs : a' * min ((C.slabs u).lo c) ((C.slabs v).lo c) +
            b' * min ((C.slabs u).lo c) ((C.slabs v).lo c) =
            min ((C.slabs u).lo c) ((C.slabs v).lo c) := by
          rw [← add_mul, hab', one_mul]
        linarith
      have hy_max : y ≤ max ((C.slabs u).hi c) ((C.slabs v).hi c) := by
        have hp1 : p' 1 ≤ max ((C.slabs u).hi c) ((C.slabs v).hi c) :=
          le_trans (by rw [← hpc']; exact hp'.2.2.2) (le_max_left _ _)
        have hq1 : q' 1 ≤ max ((C.slabs u).hi c) ((C.slabs v).hi c) :=
          le_trans (by rw [← hqc']; exact hq'.2.2.2) (le_max_right _ _)
        simp only [y, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        have hm1 := mul_le_mul_of_nonneg_left hp1 ha'
        have hm2 := mul_le_mul_of_nonneg_left hq1 hb'
        have hs : a' * max ((C.slabs u).hi c) ((C.slabs v).hi c) +
            b' * max ((C.slabs u).hi c) ((C.slabs v).hi c) =
            max ((C.slabs u).hi c) ((C.slabs v).hi c) := by
          rw [← add_mul, hab', one_mul]
        linarith
      have hlo_u_lt_hi_v : (C.slabs u).lo c < (C.slabs v).hi c :=
        lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hov (min_le_right _ _))
      have hlo_v_lt_hi_u : (C.slabs v).lo c < (C.slabs u).hi c :=
        lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hov (min_le_left _ _))
      by_cases hyu : (C.slabs u).lo c ≤ y ∧ y ≤ (C.slabs u).hi c
      · rw [region, mem_iUnion]
        exact ⟨u, by linarith [(C.slabs u).hab], by linarith, by rw [h0]; exact hyu.1,
          by rw [h0]; exact hyu.2⟩
      · rw [region, mem_iUnion]
        refine ⟨v, by linarith, by linarith [(C.slabs v).hab], ?_, ?_⟩
        · rw [h0]
          rcases not_and_or.mp hyu with h1 | h2
          · push Not at h1
            rcases min_cases ((C.slabs u).lo c) ((C.slabs v).lo c) with ⟨heq, _⟩ | ⟨heq, _⟩ <;>
              linarith
          · push Not at h2; linarith
        · rw [h0]
          rcases not_and_or.mp hyu with h1 | h2
          · push Not at h1; linarith
          · push Not at h2
            rcases max_cases ((C.slabs u).hi c) ((C.slabs v).hi c) with ⟨heq, _⟩ | ⟨heq, _⟩ <;>
              linarith
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hcase p q a b hlt ha hb hab hi hpc hj hqc
    · rw [add_comm]
      exact hcase q p b a hgt hb ha (by linarith) hj hqc hi hpc

/-- Every vertical slice of a slab chain region is preconnected. -/
theorem isPreconnected_verticalSlice (c : ℝ) :
    IsPreconnected (C.region ∩ {p | p 0 = c}) :=
  (C.convex_verticalSlice c).isPreconnected

/-- Explicit boundary set of a slab chain: the bottom and top affine segments of every slab,
the left and right end vertical segments, and the bottom and top vertical step segments at every
interior junction. -/
noncomputable def boundarySet : Set (EuclideanSpace ℝ (Fin 2)) :=
  (⋃ k : Fin n,
    let s := C.slabs k
    affineSegment ℝ (pt s.a (s.lo s.a)) (pt s.b (s.lo s.b)) ∪
    affineSegment ℝ (pt s.a (s.hi s.a)) (pt s.b (s.hi s.b))) ∪
  (let s₀ := C.slabs ⟨0, C.hn⟩
   affineSegment ℝ (pt s₀.a (s₀.lo s₀.a)) (pt s₀.a (s₀.hi s₀.a))) ∪
  (let sL := C.slabs ⟨n - 1, Nat.sub_lt C.hn Nat.zero_lt_one⟩
   affineSegment ℝ (pt sL.b (sL.lo sL.b)) (pt sL.b (sL.hi sL.b))) ∪
  (⋃ (k : ℕ) (hk : k + 1 < n),
    let s₁ := C.slabs ⟨k, by omega⟩
    let s₂ := C.slabs ⟨k + 1, hk⟩
    let x := s₁.b
    affineSegment ℝ (pt x (min (s₁.lo x) (s₂.lo x))) (pt x (max (s₁.lo x) (s₂.lo x))) ∪
    affineSegment ℝ (pt x (min (s₁.hi x) (s₂.hi x))) (pt x (max (s₁.hi x) (s₂.hi x))))

/-- Membership characterization for `SlabChain.boundarySet`. -/
theorem mem_boundarySet_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ C.boundarySet ↔
      (∃ k : Fin n,
        let s := C.slabs k
        p ∈ affineSegment ℝ (pt s.a (s.lo s.a)) (pt s.b (s.lo s.b)) ∨
        p ∈ affineSegment ℝ (pt s.a (s.hi s.a)) (pt s.b (s.hi s.b))) ∨
      (let s₀ := C.slabs ⟨0, C.hn⟩
       p ∈ affineSegment ℝ (pt s₀.a (s₀.lo s₀.a)) (pt s₀.a (s₀.hi s₀.a))) ∨
      (let sL := C.slabs ⟨n - 1, Nat.sub_lt C.hn Nat.zero_lt_one⟩
       p ∈ affineSegment ℝ (pt sL.b (sL.lo sL.b)) (pt sL.b (sL.hi sL.b))) ∨
      (∃ (k : ℕ) (hk : k + 1 < n),
        let s₁ := C.slabs ⟨k, by omega⟩
        let s₂ := C.slabs ⟨k + 1, hk⟩
        let x := s₁.b
        p ∈ affineSegment ℝ (pt x (min (s₁.lo x) (s₂.lo x))) (pt x (max (s₁.lo x) (s₂.lo x))) ∨
        p ∈ affineSegment ℝ (pt x (min (s₁.hi x) (s₂.hi x))) (pt x (max (s₁.hi x) (s₂.hi x)))) := by
  simp only [boundarySet, mem_union, mem_iUnion, or_assoc]

/-- Every point of `C.boundarySet` lies in `C.region`. -/
theorem boundarySet_subset_region : C.boundarySet ⊆ C.region := by
  intro p hp
  simp only [boundarySet, mem_union, mem_iUnion] at hp
  rcases hp with (((⟨k, hbot | htop⟩ | hleft) | hright) | ⟨k, hk, hstep⟩)
  · dsimp only [Slab.lo] at hbot
    rw [mem_affineSegment_affine (C.slabs k).hab] at hbot
    exact mem_iUnion.mpr ⟨k, hbot.1, hbot.2.1, hbot.2.2.ge,
      by rw [hbot.2.2]; exact (C.slabs k).lo_le_hi hbot.1 hbot.2.1⟩
  · dsimp only [Slab.hi] at htop
    rw [mem_affineSegment_affine (C.slabs k).hab] at htop
    exact mem_iUnion.mpr ⟨k, htop.1, htop.2.1,
      by rw [htop.2.2]; exact (C.slabs k).lo_le_hi htop.1 htop.2.1, htop.2.2.le⟩
  · let s₀ := C.slabs ⟨0, C.hn⟩
    have hle0 : s₀.lo s₀.a ≤ s₀.hi s₀.a := s₀.lo_le_hi_left
    rw [mem_affineSegment_vertical hle0] at hleft
    exact mem_iUnion.mpr ⟨⟨0, C.hn⟩, hleft.1.ge,
      by rw [hleft.1]; exact s₀.hab.le, by rw [hleft.1]; exact hleft.2.1,
      by rw [hleft.1]; exact hleft.2.2⟩
  · let sL := C.slabs ⟨n - 1, Nat.sub_lt C.hn Nat.zero_lt_one⟩
    have hleL : sL.lo sL.b ≤ sL.hi sL.b := sL.lo_le_hi_right
    rw [mem_affineSegment_vertical hleL] at hright
    exact mem_iUnion.mpr ⟨⟨n - 1, Nat.sub_lt C.hn Nat.zero_lt_one⟩,
      by rw [hright.1]; exact sL.hab.le, hright.1.le, by rw [hright.1]; exact hright.2.1,
      by rw [hright.1]; exact hright.2.2⟩
  · let s₁ := C.slabs ⟨k, by omega⟩
    let s₂ := C.slabs ⟨k + 1, hk⟩
    have hj : s₁.b = s₂.a := C.join_eq k hk
    have hov := C.join_overlap k hk
    rcases hstep with hbot | htop
    · rw [mem_affineSegment_vertical (min_le_max)] at hbot
      rcases le_total (s₁.lo s₁.b) (s₂.lo s₁.b) with hle | hle
      · rw [min_eq_left hle, max_eq_right hle] at hbot
        refine mem_iUnion.mpr ⟨⟨k, by omega⟩, by linarith [s₁.hab], hbot.1.le,
          by rw [hbot.1]; exact hbot.2.1, ?_⟩
        rw [hbot.1]
        have h2 : s₂.lo s₂.a < s₁.hi s₁.b :=
          lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hov (min_le_left _ _))
        rw [← hj] at h2
        linarith [hbot.2.2]
      · rw [min_eq_right hle, max_eq_left hle] at hbot
        refine mem_iUnion.mpr ⟨⟨k + 1, hk⟩, by linarith, by linarith [s₂.hab],
          by rw [hbot.1]; exact hbot.2.1, ?_⟩
        rw [hbot.1]
        have h1 : s₁.lo s₁.b < s₂.hi s₂.a :=
          lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hov (min_le_right _ _))
        rw [← hj] at h1
        linarith [hbot.2.2]
    · rw [mem_affineSegment_vertical (min_le_max)] at htop
      rcases le_total (s₁.hi s₁.b) (s₂.hi s₁.b) with hle | hle
      · rw [min_eq_left hle, max_eq_right hle] at htop
        refine mem_iUnion.mpr ⟨⟨k + 1, hk⟩, by linarith, by linarith [s₂.hab], ?_,
          by rw [htop.1]; exact htop.2.2⟩
        rw [htop.1]
        have h1 : s₂.lo s₂.a < s₁.hi s₁.b :=
          lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hov (min_le_left _ _))
        rw [← hj] at h1
        linarith [htop.2.1]
      · rw [min_eq_right hle, max_eq_left hle] at htop
        refine mem_iUnion.mpr ⟨⟨k, by omega⟩, by linarith [s₁.hab], htop.1.le, ?_,
          by rw [htop.1]; exact htop.2.2⟩
        rw [htop.1]
        have h2 : s₁.lo s₁.b < s₂.hi s₂.a :=
          lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hov (min_le_right _ _))
        rw [← hj] at h2
        linarith [htop.2.1]

/-- **Frontier inclusion of a slab chain**: `frontier C.region ⊆ C.boundarySet`. -/
theorem frontier_region_subset : frontier C.region ⊆ C.boundarySet := by
  rw [C.isClosed_region.frontier_eq]
  intro p ⟨hpR, hpNotInt⟩
  by_contra hpNotB
  apply hpNotInt
  rw [region, mem_iUnion] at hpR
  obtain ⟨k, hxa, hxb, hlo, hhi⟩ := hpR
  have hc0 : Continuous (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
  have hc1 : Continuous (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1) :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
  by_cases hstrict : (C.slabs k).a < p 0 ∧ p 0 < (C.slabs k).b
  · have hlo_lt : (C.slabs k).lo (p 0) < p 1 := by
      refine lt_of_le_of_ne hlo fun heq ↦ hpNotB ?_
      refine Or.inl (Or.inl (Or.inl (mem_iUnion.mpr ⟨k, Or.inl ?_⟩)))
      exact (mem_affineSegment_affine (C.slabs k).hab).mpr ⟨hxa, hxb, heq.symm⟩
    have hhi_lt : p 1 < (C.slabs k).hi (p 0) := by
      refine lt_of_le_of_ne hhi fun heq ↦ hpNotB ?_
      refine Or.inl (Or.inl (Or.inl (mem_iUnion.mpr ⟨k, Or.inr ?_⟩)))
      exact (mem_affineSegment_affine (C.slabs k).hab).mpr ⟨hxa, hxb, heq⟩
    let s := C.slabs k
    let U : Set (EuclideanSpace ℝ (Fin 2)) :=
      {q | s.a < q 0 ∧ q 0 < s.b ∧ s.lo (q 0) < q 1 ∧ q 1 < s.hi (q 0)}
    have hlo_cont : Continuous (fun q : EuclideanSpace ℝ (Fin 2) ↦ s.lo (q 0)) :=
      (continuous_const.mul hc0).add continuous_const
    have hhi_cont : Continuous (fun q : EuclideanSpace ℝ (Fin 2) ↦ s.hi (q 0)) :=
      (continuous_const.mul hc0).add continuous_const
    have hUeq : U = {q | s.a < q 0} ∩ {q | q 0 < s.b} ∩
        {q | s.lo (q 0) < q 1} ∩ {q | q 1 < s.hi (q 0)} := by
      ext q; simp [U, and_assoc]
    have hUopen : IsOpen U := by
      rw [hUeq]
      exact (((isOpen_lt continuous_const hc0).inter (isOpen_lt hc0 continuous_const)).inter
        (isOpen_lt hlo_cont hc1)).inter (isOpen_lt hc1 hhi_cont)
    have hUsub : U ⊆ C.region := fun q hq ↦
      mem_iUnion.mpr ⟨k, hq.1.le, hq.2.1.le, hq.2.2.1.le, hq.2.2.2.le⟩
    exact mem_interior.mpr ⟨U, hUsub, hUopen, ⟨hstrict.1, hstrict.2, hlo_lt, hhi_lt⟩⟩
  · have hend : p 0 = (C.slabs k).a ∨ p 0 = (C.slabs k).b := by
      push Not at hstrict
      by_cases h1 : (C.slabs k).a < p 0
      · exact Or.inr (le_antisymm hxb (hstrict h1))
      · exact Or.inl (le_antisymm (not_lt.mp h1) hxa)
    have hjoin_int : ∀ (m : ℕ) (hm : m + 1 < n), p 0 = (C.slabs ⟨m, by omega⟩).b →
        p ∈ interior C.region := by
      intro m hm hpx
      let s₁ := C.slabs ⟨m, by omega⟩
      let s₂ := C.slabs ⟨m + 1, hm⟩
      have hjeq : s₁.b = s₂.a := C.join_eq m hm
      have hpx2 : p 0 = s₂.a := by linarith
      have hnotBotStep : ¬ (min (s₁.lo s₁.b) (s₂.lo s₁.b) ≤ p 1 ∧
          p 1 ≤ max (s₁.lo s₁.b) (s₂.lo s₁.b)) := by
        intro hstep
        apply hpNotB
        refine Or.inr (mem_iUnion.mpr ⟨m, mem_iUnion.mpr ⟨hm, Or.inl ?_⟩⟩)
        exact (mem_affineSegment_vertical min_le_max).mpr ⟨hpx, hstep.1, hstep.2⟩
      have hnotTopStep : ¬ (min (s₁.hi s₁.b) (s₂.hi s₁.b) ≤ p 1 ∧
          p 1 ≤ max (s₁.hi s₁.b) (s₂.hi s₁.b)) := by
        intro hstep
        apply hpNotB
        refine Or.inr (mem_iUnion.mpr ⟨m, mem_iUnion.mpr ⟨hm, Or.inr ?_⟩⟩)
        exact (mem_affineSegment_vertical min_le_max).mpr ⟨hpx, hstep.1, hstep.2⟩
      have hk_or : k = ⟨m, by omega⟩ ∨ k = ⟨m + 1, hm⟩ := by
        by_contra hneither
        push Not at hneither
        rcases lt_or_gt_of_ne hneither.1 with hlt | hgt
        · have : (C.slabs k).b < (C.slabs ⟨m + 1, hm⟩).a := by
            have h1 := C.b_le_a_of_lt hlt
            linarith [s₁.hab]
          linarith
        · have hgt_val : m < k.val := hgt
          have hne_val : k.val ≠ m + 1 := fun heq ↦ hneither.2 (Fin.ext heq)
          have hlt2 : (⟨m + 1, hm⟩ : Fin n) < k := Fin.mk_lt_mk.mpr (by omega)
          have := C.b_le_a_of_lt hlt2
          linarith [s₂.hab]
      have hy_min : min (s₁.lo s₁.b) (s₂.lo s₁.b) ≤ p 1 := by
        rcases hk_or with rfl | rfl
        · exact le_trans (min_le_left _ _) (by simpa [hpx] using hlo)
        · exact le_trans (min_le_right _ _) (by simpa [hpx] using hlo)
      have hy_max : p 1 ≤ max (s₁.hi s₁.b) (s₂.hi s₁.b) := by
        rcases hk_or with rfl | rfl
        · exact le_trans (by simpa [hpx] using hhi) (le_max_left _ _)
        · exact le_trans (by simpa [hpx] using hhi) (le_max_right _ _)
      have hlo_both : max (s₁.lo s₁.b) (s₂.lo s₁.b) < p 1 := by
        by_contra hle
        exact hnotBotStep ⟨hy_min, not_lt.mp hle⟩
      have hhi_both : p 1 < min (s₁.hi s₁.b) (s₂.hi s₁.b) := by
        by_contra hle
        exact hnotTopStep ⟨not_lt.mp hle, hy_max⟩
      let U : Set (EuclideanSpace ℝ (Fin 2)) :=
        {q | s₁.a < q 0 ∧ q 0 < s₂.b ∧
             s₁.lo (q 0) < q 1 ∧ q 1 < s₁.hi (q 0) ∧
             s₂.lo (q 0) < q 1 ∧ q 1 < s₂.hi (q 0)}
      have hlo1_cont : Continuous (fun q : EuclideanSpace ℝ (Fin 2) ↦ s₁.lo (q 0)) :=
        (continuous_const.mul hc0).add continuous_const
      have hhi1_cont : Continuous (fun q : EuclideanSpace ℝ (Fin 2) ↦ s₁.hi (q 0)) :=
        (continuous_const.mul hc0).add continuous_const
      have hlo2_cont : Continuous (fun q : EuclideanSpace ℝ (Fin 2) ↦ s₂.lo (q 0)) :=
        (continuous_const.mul hc0).add continuous_const
      have hhi2_cont : Continuous (fun q : EuclideanSpace ℝ (Fin 2) ↦ s₂.hi (q 0)) :=
        (continuous_const.mul hc0).add continuous_const
      have hUeq : U = {q | s₁.a < q 0} ∩ {q | q 0 < s₂.b} ∩
          {q | s₁.lo (q 0) < q 1} ∩ {q | q 1 < s₁.hi (q 0)} ∩
          {q | s₂.lo (q 0) < q 1} ∩ {q | q 1 < s₂.hi (q 0)} := by
        ext q; simp [U, and_assoc]
      have hUopen : IsOpen U := by
        rw [hUeq]
        exact (((((isOpen_lt continuous_const hc0).inter (isOpen_lt hc0 continuous_const)).inter
          (isOpen_lt hlo1_cont hc1)).inter (isOpen_lt hc1 hhi1_cont)).inter
          (isOpen_lt hlo2_cont hc1)).inter (isOpen_lt hc1 hhi2_cont)
      have hUsub : U ⊆ C.region := by
        intro q ⟨hq1, hq2, hq3, hq4, hq5, hq6⟩
        by_cases hqx : q 0 ≤ s₁.b
        · exact mem_iUnion.mpr ⟨⟨m, by omega⟩, hq1.le, hqx, hq3.le, hq4.le⟩
        · exact mem_iUnion.mpr ⟨⟨m + 1, hm⟩, by linarith, hq2.le, hq5.le, hq6.le⟩
      refine mem_interior.mpr ⟨U, hUsub, hUopen, ?_⟩
      refine ⟨by linarith [s₁.hab], by linarith [s₂.hab], ?_, ?_, ?_, ?_⟩
      · rw [hpx]; exact lt_of_le_of_lt (le_max_left _ _) hlo_both
      · rw [hpx]; exact lt_of_lt_of_le hhi_both (min_le_left _ _)
      · rw [hpx]; exact lt_of_le_of_lt (le_max_right _ _) hlo_both
      · rw [hpx]; exact lt_of_lt_of_le hhi_both (min_le_right _ _)
    rcases hend with hleft | hright
    · by_cases hk0 : k.val = 0
      · exfalso
        apply hpNotB
        refine Or.inl (Or.inl (Or.inr ?_))
        have hk_eq : k = ⟨0, C.hn⟩ := Fin.ext hk0
        rw [hk_eq] at hleft hlo hhi
        have hle0 : (C.slabs ⟨0, C.hn⟩).lo (C.slabs ⟨0, C.hn⟩).a ≤
            (C.slabs ⟨0, C.hn⟩).hi (C.slabs ⟨0, C.hn⟩).a := (C.slabs ⟨0, C.hn⟩).lo_le_hi_left
        exact (mem_affineSegment_vertical hle0).mpr ⟨hleft, by rwa [← hleft], by rwa [← hleft]⟩
      · have hm : k.val - 1 + 1 < n := by omega
        have hjeq := C.join_eq (k.val - 1) hm
        have hk_eq : (⟨k.val - 1 + 1, hm⟩ : Fin n) = k := by ext; simp; omega
        rw [hk_eq] at hjeq
        exact hjoin_int (k.val - 1) hm (by linarith)
    · by_cases hkl : k.val = n - 1
      · exfalso
        apply hpNotB
        refine Or.inl (Or.inr ?_)
        have hk_eq : k = ⟨n - 1, Nat.sub_lt C.hn Nat.zero_lt_one⟩ := Fin.ext hkl
        rw [hk_eq] at hright hlo hhi
        have hleL : (C.slabs ⟨n - 1, Nat.sub_lt C.hn Nat.zero_lt_one⟩).lo
            (C.slabs ⟨n - 1, Nat.sub_lt C.hn Nat.zero_lt_one⟩).b ≤
            (C.slabs ⟨n - 1, Nat.sub_lt C.hn Nat.zero_lt_one⟩).hi
            (C.slabs ⟨n - 1, Nat.sub_lt C.hn Nat.zero_lt_one⟩).b :=
          (C.slabs ⟨n - 1, Nat.sub_lt C.hn Nat.zero_lt_one⟩).lo_le_hi_right
        exact (mem_affineSegment_vertical hleL).mpr ⟨hright, by rwa [← hright], by rwa [← hright]⟩
      · have hm : k.val + 1 < n := by omega
        exact hjoin_int k.val hm (by simpa [Fin.eta] using hright)

/-- Every point outside `C.region` escapes to infinity along a horizontal or vertical ray disjoint
from `C.region`. -/
theorem exists_escaping_ray_of_notMem {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∉ C.region) :
    ∃ v : EuclideanSpace ℝ (Fin 2), v ≠ 0 ∧ ∀ t : ℝ, 0 ≤ t → x + t • v ∉ C.region := by
  by_cases hlt : x 0 < C.xMin
  · refine ⟨pt (-1) 0, fun h ↦ by simpa using congrArg (fun p ↦ p 0) h, fun t ht hmem ↦ ?_⟩
    have hxb := (C.x_bounds_of_mem hmem).1
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt_zero] at hxb
    linarith
  · push Not at hlt
    by_cases hgt : C.xMax < x 0
    · refine ⟨pt 1 0, fun h ↦ by simpa using congrArg (fun p ↦ p 0) h, fun t ht hmem ↦ ?_⟩
      have hxb := (C.x_bounds_of_mem hmem).2
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt_zero] at hxb
      linarith
    · push Not at hgt
      -- `C.xMin ≤ x 0 ≤ C.xMax`, so the vertical slice at `x 0` is nonempty and convex!
      have hslice_ne : ∃ y₀ : ℝ, pt (x 0) y₀ ∈ C.region := by
        -- Find a slab `k` covering `x 0` by induction on `n`
        have hex : ∀ m (hm : m < n), (C.slabs ⟨0, C.hn⟩).a ≤ x 0 →
            x 0 ≤ (C.slabs ⟨m, hm⟩).b →
            ∃ k : Fin n, (C.slabs k).a ≤ x 0 ∧ x 0 ≤ (C.slabs k).b := by
          intro m
          induction m with
          | zero =>
            intro hm ha hb
            exact ⟨⟨0, C.hn⟩, ha, hb⟩
          | succ m ih =>
            intro hm ha hb
            by_cases hle : x 0 ≤ (C.slabs ⟨m, by omega⟩).b
            · exact ih (by omega) ha hle
            · push Not at hle
              have hjeq := C.join_eq m hm
              exact ⟨⟨m + 1, hm⟩, by linarith, hb⟩
        obtain ⟨k, hka, hkb⟩ := hex (n - 1) (Nat.sub_lt C.hn Nat.zero_lt_one) hlt hgt
        refine ⟨(C.slabs k).lo (x 0), mem_iUnion.mpr ⟨k, ?_⟩⟩
        simp only [Slab.region, mem_ofPred_eq, pt_zero, pt_one]
        exact ⟨hka, hkb, le_rfl, (C.slabs k).lo_le_hi hka hkb⟩
      obtain ⟨y₀, hy₀⟩ := hslice_ne
      by_cases hbelow : x 1 < y₀
      · -- Shoot downward ray `(0, -1)`
        refine ⟨pt 0 (-1), fun h ↦ by simpa using congrArg (fun p ↦ p 1) h, fun t ht hmem ↦ ?_⟩
        have hconv := C.convex_verticalSlice (x 0)
        have hq : x + t • pt 0 (-1) ∈ C.region ∩ {p | p 0 = x 0} :=
          ⟨hmem, by simp⟩
        have hp0 : pt (x 0) y₀ ∈ C.region ∩ {p | p 0 = x 0} := ⟨hy₀, by simp⟩
        have hden : 0 < y₀ - (x 1 - t) := by linarith
        let s : ℝ := (y₀ - x 1) / (y₀ - (x 1 - t))
        have hs0 : 0 ≤ s := div_nonneg (by linarith) hden.le
        have hs1 : s ≤ 1 := (div_le_one hden).mpr (by linarith)
        have hxmem := hconv.lineMap_mem hp0 hq ⟨hs0, hs1⟩
        have hxeq : AffineMap.lineMap (pt (x 0) y₀) (x + t • pt 0 (-1)) s = x := by
          apply plane_ext
          · rw [lineMap_zero]; simp; ring
          · rw [lineMap_one]
            simp only [pt_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, s]
            field_simp [hden.ne']
            ring
        rw [hxeq] at hxmem
        exact hx hxmem.1
      · -- Shoot upward ray `(0, 1)`
        push Not at hbelow
        have habove : y₀ < x 1 := by
          refine lt_of_le_of_ne hbelow fun heq ↦ hx ?_
          have : pt (x 0) y₀ = x := by apply plane_ext <;> simp [heq]
          rwa [← this]
        refine ⟨pt 0 1, fun h ↦ by simpa using congrArg (fun p ↦ p 1) h, fun t ht hmem ↦ ?_⟩
        have hconv := C.convex_verticalSlice (x 0)
        have hq : x + t • pt 0 1 ∈ C.region ∩ {p | p 0 = x 0} :=
          ⟨hmem, by simp⟩
        have hp0 : pt (x 0) y₀ ∈ C.region ∩ {p | p 0 = x 0} := ⟨hy₀, by simp⟩
        have hden : 0 < x 1 + t - y₀ := by linarith
        let s : ℝ := (x 1 - y₀) / (x 1 + t - y₀)
        have hs0 : 0 ≤ s := div_nonneg (by linarith) hden.le
        have hs1 : s ≤ 1 := (div_le_one hden).mpr (by linarith)
        have hxmem := hconv.lineMap_mem hp0 hq ⟨hs0, hs1⟩
        have hxeq : AffineMap.lineMap (pt (x 0) y₀) (x + t • pt 0 1) s = x := by
          apply plane_ext
          · rw [lineMap_zero]; simp; ring
          · rw [lineMap_one]
            simp only [pt_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, s]
            field_simp [hden.ne']
            ring
        rw [hxeq] at hxmem
        exact hx hxmem.1

/-- If a planar simple polygon `P` has boundary equal to `C.boundarySet`, then its closed polygonal
region `polygonRegion P` equals `C.region`, and `P` is a monotone polygon! -/
theorem polygonRegion_eq_of_boundarySet
    (P : TauCeti.SimplePolygon ℝ (EuclideanSpace ℝ (Fin 2)))
    (hsub₁ : C.boundarySet ⊆ P.toPolygon.boundary ℝ)
    (hsub₂ : P.toPolygon.boundary ℝ ⊆ C.region) :
    polygonRegion P = C.region := by
  refine polygonRegion_eq_of_frontier_and_ray P C.isCompact_region.isBounded ?_ ?_
  · exact C.frontier_region_subset.trans hsub₁
  · intro x hx
    obtain ⟨v, hv, hray⟩ := C.exists_escaping_ray_of_notMem hx
    exact ⟨v, hv, fun t ht hmem ↦ hray t ht (hsub₂ hmem)⟩

/-- Every simple polygon whose region equals a slab chain region is monotone (along the x-axis). -/
theorem isMonotonePolygon_of_polygonRegion_eq
    (P : TauCeti.SimplePolygon ℝ (EuclideanSpace ℝ (Fin 2)))
    (hreg : polygonRegion P = C.region) :
    IsMonotonePolygon P := by
  refine isMonotonePolygon_of_direction (u := pt 1 0)
    (fun h ↦ by simpa using congrArg (fun p ↦ p 0) h) (fun c ↦ ?_)
  rw [hreg]
  have hset : {p : EuclideanSpace ℝ (Fin 2) | inner ℝ p (pt 1 0) = c} = {p | p 0 = c} := by
    ext p
    simp [inner_plane]
  rw [hset]
  exact C.isPreconnected_verticalSlice c

end SlabChain

/-! ### Convex portal visibility helpers -/

/-- Visibility is monotone in the ambient region. -/
theorem Sees.mono {S₁ S₂ : Set (EuclideanSpace ℝ (Fin 2))} (hsub : S₁ ⊆ S₂)
    {g p : EuclideanSpace ℝ (Fin 2)} (h : Sees S₁ g p) : Sees S₂ g p :=
  sees_iff_subset.mpr ((sees_iff_subset.mp h).trans hsub)

/-- Any two points in a convex set see each other in that set. -/
theorem sees_of_convex {A : Set (EuclideanSpace ℝ (Fin 2))} (hA : Convex ℝ A)
    {g p : EuclideanSpace ℝ (Fin 2)} (hg : g ∈ A) (hp : p ∈ A) : Sees A g p :=
  sees_iff_subset.mpr (hA.segment_subset hg hp)

/-- **Two-region portal visibility**: if `A` and `B` are convex, `g ∈ A`, `p ∈ B`, and the segment
`gp` meets `A ∩ B`, then `g` sees `p` in `A ∪ B`. -/
theorem sees_union_of_crossing {A B : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : Convex ℝ A) (hB : Convex ℝ B) {g p : EuclideanSpace ℝ (Fin 2)}
    (hg : g ∈ A) (hp : p ∈ B)
    {t : ℝ} (ht0 : 0 ≤ t)
    (hqA : AffineMap.lineMap g p t ∈ A) (hqB : AffineMap.lineMap g p t ∈ B) :
    Sees (A ∪ B) g p := by
  rw [sees_iff_lineMap]
  intro s ⟨hs0, hs1⟩
  let q := AffineMap.lineMap g p t
  by_cases hst : s ≤ t
  · left
    by_cases htzero : t = 0
    · have hs_zero : s = 0 := by linarith
      simpa [hs_zero] using hg
    · have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm htzero)
      have heq : AffineMap.lineMap g p s = AffineMap.lineMap g q (s / t) := by
        apply plane_ext
        · rw [lineMap_zero, lineMap_zero, lineMap_zero]; field_simp [htpos.ne']; ring
        · rw [lineMap_one, lineMap_one, lineMap_one]; field_simp [htpos.ne']; ring
      rw [heq]
      exact hA.lineMap_mem hg hqA ⟨div_nonneg hs0 htpos.le, (div_le_one htpos).mpr hst⟩
  · right
    push Not at hst
    have htlt : t < 1 := lt_of_lt_of_le hst hs1
    have h1mt : 0 < 1 - t := sub_pos.mpr htlt
    have heq : AffineMap.lineMap g p s = AffineMap.lineMap q p ((s - t) / (1 - t)) := by
      apply plane_ext
      · rw [lineMap_zero, lineMap_zero, lineMap_zero]; field_simp [h1mt.ne']; ring
      · rw [lineMap_one, lineMap_one, lineMap_one]; field_simp [h1mt.ne']; ring
    rw [heq]
    exact hB.lineMap_mem hqB hp
      ⟨div_nonneg (by linarith) h1mt.le, (div_le_one h1mt).mpr (by linarith)⟩

/-- **Three-region portal visibility**: if `A`, `B`, `C` are convex, `g ∈ A`, `p ∈ C`, and
`lineMap g p` crosses `A ∩ B` at `t₁` and `B ∩ C` at `t₂` with `0 ≤ t₁`, then
`g` sees `p` in `A ∪ B ∪ C`. -/
theorem sees_union₃_of_crossings {A B C : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : Convex ℝ A) (hB : Convex ℝ B) (hC : Convex ℝ C)
    {g p : EuclideanSpace ℝ (Fin 2)} (hg : g ∈ A) (hp : p ∈ C)
    {t₁ t₂ : ℝ} (ht₁0 : 0 ≤ t₁)
    (hq₁A : AffineMap.lineMap g p t₁ ∈ A) (hq₁B : AffineMap.lineMap g p t₁ ∈ B)
    (hq₂B : AffineMap.lineMap g p t₂ ∈ B) (hq₂C : AffineMap.lineMap g p t₂ ∈ C) :
    Sees (A ∪ B ∪ C) g p := by
  rw [sees_iff_lineMap]
  intro s ⟨hs0, hs1⟩
  let q₁ := AffineMap.lineMap g p t₁
  let q₂ := AffineMap.lineMap g p t₂
  by_cases hs1' : s ≤ t₁
  · left; left
    by_cases htzero : t₁ = 0
    · have : s = 0 := by linarith
      simpa [this] using hg
    · have htpos : 0 < t₁ := lt_of_le_of_ne ht₁0 (Ne.symm htzero)
      have heq : AffineMap.lineMap g p s = AffineMap.lineMap g q₁ (s / t₁) := by
        apply plane_ext
        · rw [lineMap_zero, lineMap_zero, lineMap_zero]; field_simp [htpos.ne']; ring
        · rw [lineMap_one, lineMap_one, lineMap_one]; field_simp [htpos.ne']; ring
      rw [heq]
      exact hA.lineMap_mem hg hq₁A ⟨div_nonneg hs0 htpos.le, (div_le_one htpos).mpr hs1'⟩
  · push Not at hs1'
    by_cases hs2' : s ≤ t₂
    · left; right
      have hdpos : 0 < t₂ - t₁ := by linarith
      have heq : AffineMap.lineMap g p s = AffineMap.lineMap q₁ q₂ ((s - t₁) / (t₂ - t₁)) := by
        apply plane_ext
        · rw [lineMap_zero, lineMap_zero, lineMap_zero, lineMap_zero]
          field_simp [hdpos.ne']; ring
        · rw [lineMap_one, lineMap_one, lineMap_one, lineMap_one]
          field_simp [hdpos.ne']; ring
      rw [heq]
      exact hB.lineMap_mem hq₁B hq₂B
        ⟨div_nonneg (by linarith) hdpos.le, (div_le_one hdpos).mpr (by linarith)⟩
    · right
      push Not at hs2'
      have h1mt : 0 < 1 - t₂ := by linarith
      have heq : AffineMap.lineMap g p s = AffineMap.lineMap q₂ p ((s - t₂) / (1 - t₂)) := by
        apply plane_ext
        · rw [lineMap_zero, lineMap_zero, lineMap_zero]; field_simp [h1mt.ne']; ring
        · rw [lineMap_one, lineMap_one, lineMap_one]; field_simp [h1mt.ne']; ring
      rw [heq]
      exact hC.lineMap_mem hq₂C hp
        ⟨div_nonneg (by linarith) h1mt.le, (div_le_one h1mt).mpr (by linarith)⟩


end Papers.arxiv_2212_01211
