module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joachim Gudmundsson, Zijin Huang, Sampson
   Wong, "Approximating the lambda-low-density value", arXiv:2211.07039,
   https://arxiv.org/abs/2211.07039. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.NNReal.Basic
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Low-Density Definitions, Basic Properties, and 25-Approximation (`arXiv:2211.07039`)

Core geometric definitions and Section 2.1 results from Gudmundsson, Huang, and Wong,
*Approximating the $\lambda$-low-density value* (`arXiv:2211.07039`,
`main.tex`).

## Main definitions

- `Papers.arxiv_2211_07039.Point`: points in `ℝ²` (`EuclideanSpace ℝ (Fin 2)`).
- `Papers.arxiv_2211_07039.Segment`: line segments in `ℝ²` with canonical `segment ℝ` point set,
  length, midpoint, and positive-similarity transformation.
- `Papers.arxiv_2211_07039.Ball`: closed Euclidean balls in `ℝ²` with nonnegative radius.
- `Papers.arxiv_2211_07039.IsLowDensity` and `Papers.arxiv_2211_07039.lowDensityValue`:
  Definition `def:low_density` (`main.tex:195-198`).
- `Papers.arxiv_2211_07039.stadium`, `Papers.arxiv_2211_07039.squareQs`,
  `Papers.arxiv_2211_07039.balls25`, and `Papers.arxiv_2211_07039.alg25Approx`:
  stadium `P_s`, covering square `Q_s`, 25-ball grid, and Algorithm 1 (`alg:25-approximation`).

## Main results

- `Papers.arxiv_2211_07039.lemma_same_size`: Lemma `lemma:same_size` (`main.tex:209-214`).
- `Papers.arxiv_2211_07039.cor_o_lambda_Qs`: Corollary `lemma:o_lambda` (`main.tex:259-262`).
- `Papers.arxiv_2211_07039.cor_o_lambda_rect`: Corollary `cor:o_lambda` (`main.tex:476-479`).
- `Papers.arxiv_2211_07039.obs_minkowski_sum`: Observation `obs:minkowski_sum`
  (`main.tex:288-291`).
- `Papers.arxiv_2211_07039.alg25Approx_correct` and `Papers.arxiv_2211_07039.alg25Approx_time`:
  25-approximation correctness and `O(n²)` time complexity of Algorithm 1.
- `Papers.arxiv_2211_07039.unitSquare_endpoints_Qs_not_subset` and
  `Papers.arxiv_2211_07039.exists_scaling_Qs_subset_openUnitSquare`: scaling analysis for
  Section 3.1 (`main.tex:357`).
-/

public section

namespace Papers.arxiv_2211_07039

open Cslib.Algorithms.Lean
open scoped Pointwise NNReal

/-- A point in the Euclidean plane `ℝ²`. -/
abbrev Point := EuclideanSpace ℝ (Fin 2)

/-- Construct a point in the Euclidean plane `ℝ²` from Cartesian coordinates `(x, y)`. -/
noncomputable def mkPoint (x y : ℝ) : Point :=
  WithLp.toLp 2 ![x, y]

@[simp]
lemma mkPoint_zero (x y : ℝ) : mkPoint x y 0 = x := by
  simp [mkPoint]

@[simp]
lemma mkPoint_one (x y : ℝ) : mkPoint x y 1 = y := by
  simp [mkPoint]

lemma point_ext {p q : Point} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

lemma dist_sq_eq (p q : Point) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp [Real.dist_eq]

lemma dist_le_of_sq_le {p q : Point} {r : ℝ} (hr : 0 ≤ r)
    (h : (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 ≤ r ^ 2) : dist p q ≤ r := by
  have hsq : dist p q ^ 2 ≤ r ^ 2 := by
    rw [dist_sq_eq]
    exact h
  nlinarith [dist_nonneg (x := p) (y := q)]

lemma abs_sub_le_dist_zero (p q : Point) : |p 0 - q 0| ≤ dist p q := by
  have h : (p 0 - q 0) ^ 2 ≤ dist p q ^ 2 := by
    rw [dist_sq_eq]
    nlinarith [sq_nonneg (p 1 - q 1)]
  have h1 : |p 0 - q 0| ^ 2 ≤ dist p q ^ 2 := by
    simpa [sq_abs] using h
  nlinarith [abs_nonneg (p 0 - q 0), dist_nonneg (x := p) (y := q)]

lemma abs_sub_le_dist_one (p q : Point) : |p 1 - q 1| ≤ dist p q := by
  have h : (p 1 - q 1) ^ 2 ≤ dist p q ^ 2 := by
    rw [dist_sq_eq]
    nlinarith [sq_nonneg (p 0 - q 0)]
  have h1 : |p 1 - q 1| ^ 2 ≤ dist p q ^ 2 := by
    simpa [sq_abs] using h
  nlinarith [abs_nonneg (p 1 - q 1), dist_nonneg (x := p) (y := q)]

/-- A closed line segment in `ℝ²` specified by its two endpoints. -/
@[ext]
structure Segment where
  /-- First endpoint of the segment. -/
  p : Point
  /-- Second endpoint of the segment. -/
  q : Point

/-- The closed point set of a line segment in `ℝ²`, using Mathlib's `segment ℝ`. -/
def Segment.points (s : Segment) : Set Point :=
  segment ℝ s.p s.q

/-- The Euclidean length `|s|` of a segment. -/
noncomputable def Segment.length (s : Segment) : ℝ :=
  dist s.p s.q

lemma Segment.length_eq_dist (s : Segment) : s.length = dist s.p s.q := by
  rfl

/-- A segment is non-degenerate if its length is strictly positive. -/
def Segment.IsNonDegenerate (s : Segment) : Prop :=
  0 < s.length

lemma Segment.isNonDegenerate_iff (s : Segment) : s.IsNonDegenerate ↔ 0 < s.length := by
  rfl

/-- The midpoint of a segment. -/
noncomputable def Segment.midpoint (s : Segment) : Point :=
  _root_.midpoint ℝ s.p s.q

/-- Nonnegative length of a segment as an element of `ℝ≥0`. -/
noncomputable def Segment.nnlength (s : Segment) : ℝ≥0 :=
  ⟨s.length, dist_nonneg⟩

lemma Segment.length_nonneg (s : Segment) : 0 ≤ s.length :=
  dist_nonneg

@[simp]
lemma Segment.coe_nnlength (s : Segment) : (s.nnlength : ℝ) = s.length := by
  rfl

lemma Segment.left_mem_points (s : Segment) : s.p ∈ s.points :=
  left_mem_segment ℝ s.p s.q

lemma Segment.right_mem_points (s : Segment) : s.q ∈ s.points :=
  right_mem_segment ℝ s.p s.q

lemma Segment.midpoint_mem_points (s : Segment) : s.midpoint ∈ s.points :=
  midpoint_mem_segment s.p s.q

lemma Segment.midpoint_coord (s : Segment) (i : Fin 2) :
    s.midpoint i = (s.p i + s.q i) / 2 := by
  simp [Segment.midpoint, _root_.midpoint_eq_smul_add, invOf_eq_inv]
  ring

lemma Segment.dist_midpoint_le {s : Segment} {x : Point} (hx : x ∈ s.points) :
    dist x s.midpoint ≤ s.length / 2 := by
  rw [Segment.points, segment_eq_image] at hx
  rcases hx with ⟨θ, ⟨h0, h1⟩, rfl⟩
  have hsub : ((1 - θ) • s.p + θ • s.q) - s.midpoint = (θ - 1 / 2) • (s.q - s.p) := by
    ext i
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Segment.midpoint_coord]
    ring
  rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, ← dist_eq_norm, dist_comm, Segment.length]
  have habs : |θ - 1 / 2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hdn : 0 ≤ dist s.p s.q := dist_nonneg
  calc |θ - 1 / 2| * dist s.p s.q
      ≤ (1 / 2) * dist s.p s.q := mul_le_mul_of_nonneg_right habs hdn
    _ = dist s.p s.q / 2 := by ring

/-- Positive similarity transformation `x ↦ α • x + t` acting on a segment. -/
noncomputable def Segment.scaleTranslate (α : ℝ) (t : Point) (s : Segment) : Segment where
  p := α • s.p + t
  q := α • s.q + t

lemma Segment.scaleTranslate_injective {α : ℝ} (hα : 0 < α) (t : Point) :
    Function.Injective (Segment.scaleTranslate α t) := by
  intro s₁ s₂ h
  have hp : α • s₁.p + t = α • s₂.p + t := congrArg Segment.p h
  have hq : α • s₁.q + t = α • s₂.q + t := congrArg Segment.q h
  exact Segment.ext (smul_right_injective Point hα.ne' (add_right_cancel hp))
    (smul_right_injective Point hα.ne' (add_right_cancel hq))

lemma Segment.length_scaleTranslate {α : ℝ} (hα : 0 < α) (t : Point) (s : Segment) :
    (s.scaleTranslate α t).length = α * s.length := by
  simp only [Segment.length, Segment.scaleTranslate, dist_eq_norm]
  have hsub : (α • s.p + t) - (α • s.q + t) = α • (s.p - s.q) := by
    ext i
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [hsub, norm_smul, Real.norm_of_nonneg hα.le]

lemma Segment.points_scaleTranslate (α : ℝ) (t : Point) (s : Segment) :
    (s.scaleTranslate α t).points = (fun x : Point ↦ α • x + t) '' s.points := by
  ext y
  simp only [Segment.points, Segment.scaleTranslate, Set.mem_image, segment_eq_image]
  constructor
  · rintro ⟨θ, hθ, rfl⟩
    refine ⟨(1 - θ) • s.p + θ • s.q, ⟨θ, hθ, rfl⟩, ?_⟩
    ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  · rintro ⟨x, ⟨θ, hθ, rfl⟩, rfl⟩
    refine ⟨θ, hθ, ?_⟩
    ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring

/-- The finite set of elements in a list of segments. -/
noncomputable def segmentListToFinset (L : List Segment) : Finset Segment := by
  classical
  exact L.toFinset

lemma mem_segmentListToFinset {L : List Segment} {s : Segment} :
    s ∈ segmentListToFinset L ↔ s ∈ L := by
  classical
  simp [segmentListToFinset]

lemma segmentListToFinset_card_nodup {L : List Segment} (hnd : L.Nodup) :
    (segmentListToFinset L).card = L.length := by
  classical
  simp [segmentListToFinset, List.toFinset_card_of_nodup hnd]

/-- The image of a finite set of segments under `x ↦ α • x + t`. -/
noncomputable def imageScaleTranslate (S : Finset Segment) (α : ℝ) (t : Point) :
    Finset Segment := by
  classical
  exact S.image (Segment.scaleTranslate α t)

lemma mem_imageScaleTranslate {S : Finset Segment} {α : ℝ} {t : Point} {s' : Segment} :
    s' ∈ imageScaleTranslate S α t ↔ ∃ s ∈ S, s.scaleTranslate α t = s' := by
  classical
  simp [imageScaleTranslate]

/-- A closed Euclidean ball in `ℝ²` specified by center and nonnegative radius. -/
@[ext]
structure Ball where
  /-- Center of the ball. -/
  center : Point
  /-- Nonnegative radius of the ball. -/
  radius : ℝ≥0

/-- The closed Euclidean point set of a ball. -/
noncomputable def Ball.toSet (B : Ball) : Set Point :=
  Metric.closedBall B.center (B.radius : ℝ)

lemma Ball.toSet_eq_closedBall (B : Ball) :
    B.toSet = Metric.closedBall B.center (B.radius : ℝ) := by
  rfl

lemma Ball.mem_toSet_iff (B : Ball) (x : Point) :
    x ∈ B.toSet ↔ dist x B.center ≤ (B.radius : ℝ) :=
  Metric.mem_closedBall

lemma Ball.center_mem_toSet (B : Ball) : B.center ∈ B.toSet :=
  Metric.mem_closedBall_self B.radius.coe_nonneg

/-- Positive similarity transformation `x ↦ α • x + t` acting on a ball. -/
noncomputable def Ball.scaleTranslate {α : ℝ} (hα : 0 < α) (t : Point) (B : Ball) : Ball where
  center := α • B.center + t
  radius := ⟨α, hα.le⟩ * B.radius

lemma Ball.coe_radius_scaleTranslate {α : ℝ} (hα : 0 < α) (t : Point) (B : Ball) :
    ((B.scaleTranslate hα t).radius : ℝ) = α * (B.radius : ℝ) := by
  rfl

lemma Ball.toSet_scaleTranslate {α : ℝ} (hα : 0 < α) (t : Point) (B : Ball) :
    (B.scaleTranslate hα t).toSet = (fun x : Point ↦ α • x + t) '' B.toSet := by
  ext y
  simp only [Ball.toSet, Metric.mem_closedBall, Set.mem_image]
  rw [Ball.coe_radius_scaleTranslate]
  change dist y (α • B.center + t) ≤ α * (B.radius : ℝ) ↔
    ∃ x, dist x B.center ≤ (B.radius : ℝ) ∧ α • x + t = y
  constructor
  · intro hy
    refine ⟨α⁻¹ • (y - t), ?_, ?_⟩
    · have hsub : α⁻¹ • (y - t) - B.center = α⁻¹ • (y - (α • B.center + t)) := by
        ext i
        simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        field_simp [hα.ne']
        ring
      rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hα.le)]
      have hhy : ‖y - (α • B.center + t)‖ ≤ α * (B.radius : ℝ) := by
        rwa [dist_eq_norm] at hy
      calc α⁻¹ * ‖y - (α • B.center + t)‖
          ≤ α⁻¹ * (α * (B.radius : ℝ)) :=
            mul_le_mul_of_nonneg_left hhy (inv_nonneg.mpr hα.le)
        _ = (B.radius : ℝ) := by field_simp [hα.ne']
    · ext i
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [hα.ne']
      ring
  · rintro ⟨x, hx, rfl⟩
    have hsub : (α • x + t) - (α • B.center + t) = α • (x - B.center) := by
      ext i
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg hα.le]
    rw [dist_eq_norm] at hx
    exact mul_le_mul_of_nonneg_left hx hα.le

/-- Low-density intersection relation (`main.tex:200`): segment `s` intersects ball `B` if and only
if `|s| ≥ radius(B)` and `s ∩ B ≠ ∅`. -/
def Segment.densityIntersects (s : Segment) (B : Ball) : Prop :=
  (B.radius : ℝ) ≤ s.length ∧ (s.points ∩ B.toSet).Nonempty

lemma Segment.densityIntersects_iff (s : Segment) (B : Ball) :
    s.densityIntersects B ↔ (B.radius : ℝ) ≤ s.length ∧ (s.points ∩ B.toSet).Nonempty := by
  rfl

/-- A segment `s` touches a ball `B` (`main.tex:200`) if `s` density-intersects `B` at a unique
point. -/
def Segment.touches (s : Segment) (B : Ball) : Prop :=
  (B.radius : ℝ) ≤ s.length ∧ ∃! x, x ∈ s.points ∩ B.toSet

lemma Segment.densityIntersects_scaleTranslate {α : ℝ} (hα : 0 < α) (t : Point)
    (s : Segment) (B : Ball) :
    (s.scaleTranslate α t).densityIntersects (B.scaleTranslate hα t) ↔
      s.densityIntersects B := by
  unfold Segment.densityIntersects
  rw [Segment.length_scaleTranslate hα, Segment.points_scaleTranslate,
    Ball.toSet_scaleTranslate hα, Ball.coe_radius_scaleTranslate]
  have hinj : Function.Injective (fun x : Point ↦ α • x + t) := by
    intro x y hxy
    have h1 : α • x = α • y := add_right_cancel hxy
    exact smul_right_injective Point hα.ne' h1
  rw [← Set.image_inter hinj, Set.image_nonempty]
  constructor
  · rintro ⟨hlen, hne⟩
    exact ⟨le_of_mul_le_mul_left hlen hα, hne⟩
  · rintro ⟨hlen, hne⟩
    exact ⟨mul_le_mul_of_nonneg_left hlen hα.le, hne⟩

/-- The set of segments in `S` that density-intersect ball `B`. -/
noncomputable def intersectingSegments (S : Finset Segment) (B : Ball) : Finset Segment := by
  classical
  exact S.filter (fun s ↦ s.densityIntersects B)

lemma mem_intersectingSegments {S : Finset Segment} {B : Ball} {s : Segment} :
    s ∈ intersectingSegments S B ↔ s ∈ S ∧ s.densityIntersects B := by
  classical
  simp [intersectingSegments]

lemma card_intersectingSegments_le_card (S : Finset Segment) (B : Ball) :
    (intersectingSegments S B).card ≤ S.card := by
  classical
  exact Finset.card_filter_le S _

/-- Segments in `S` of length at least `r` whose point sets intersect `U`. -/
noncomputable def segmentsIntersectingSet (S : Finset Segment) (r : ℝ) (U : Set Point) :
    Finset Segment := by
  classical
  exact S.filter (fun s' ↦ r ≤ s'.length ∧ (s'.points ∩ U).Nonempty)

lemma mem_segmentsIntersectingSet {S : Finset Segment} {r : ℝ} {U : Set Point} {s' : Segment} :
    s' ∈ segmentsIntersectingSet S r U ↔
      s' ∈ S ∧ r ≤ s'.length ∧ (s'.points ∩ U).Nonempty := by
  classical
  simp [segmentsIntersectingSet]

/-- Definition `def:low_density` (`main.tex:195-198`): a finite set `S` of segments in `ℝ²` is
`λ`-low-density if every ball `B` density-intersects at most `λ` segments in `S`. -/
def IsLowDensity (S : Finset Segment) (lam : ℕ) : Prop :=
  ∀ B : Ball, (intersectingSegments S B).card ≤ lam

lemma IsLowDensity.card_le {S : Finset Segment} {lam : ℕ} (h : IsLowDensity S lam) (B : Ball) :
    (intersectingSegments S B).card ≤ lam :=
  h B

lemma isLowDensity_card (S : Finset Segment) : IsLowDensity S S.card :=
  fun B ↦ card_intersectingSegments_le_card S B

lemma IsLowDensity.mono {S : Finset Segment} {lam₁ lam₂ : ℕ}
    (h : IsLowDensity S lam₁) (hle : lam₁ ≤ lam₂) : IsLowDensity S lam₂ :=
  fun B ↦ (h B).trans hle

lemma IsLowDensity.subset {S₁ S₂ : Finset Segment} {lam : ℕ}
    (h : IsLowDensity S₂ lam) (hsub : S₁ ⊆ S₂) : IsLowDensity S₁ lam := by
  intro B
  have hle : intersectingSegments S₁ B ⊆ intersectingSegments S₂ B := by
    intro s hs
    rw [mem_intersectingSegments] at hs ⊢
    exact ⟨hsub hs.1, hs.2⟩
  exact (Finset.card_le_card hle).trans (h B)

/-- The exact `λ`-low-density value of a finite set `S` of segments: the minimum `λ : ℕ` such
that `S` is `λ`-low-density. -/
noncomputable def lowDensityValue (S : Finset Segment) : ℕ := by
  classical
  exact Nat.find (⟨S.card, isLowDensity_card S⟩ : ∃ lam, IsLowDensity S lam)

lemma isLowDensity_lowDensityValue (S : Finset Segment) :
    IsLowDensity S (lowDensityValue S) := by
  classical
  exact Nat.find_spec (⟨S.card, isLowDensity_card S⟩ : ∃ lam, IsLowDensity S lam)

lemma lowDensityValue_le_of_isLowDensity {S : Finset Segment} {lam : ℕ}
    (h : IsLowDensity S lam) : lowDensityValue S ≤ lam := by
  classical
  exact Nat.find_min' (⟨S.card, isLowDensity_card S⟩ : ∃ lam, IsLowDensity S lam) h

lemma lowDensityValue_le_iff {S : Finset Segment} {lam : ℕ} :
    lowDensityValue S ≤ lam ↔ IsLowDensity S lam :=
  ⟨fun h ↦ (isLowDensity_lowDensityValue S).mono h, lowDensityValue_le_of_isLowDensity⟩

lemma lowDensityValue_mono {S₁ S₂ : Finset Segment} (hsub : S₁ ⊆ S₂) :
    lowDensityValue S₁ ≤ lowDensityValue S₂ :=
  lowDensityValue_le_of_isLowDensity ((isLowDensity_lowDensityValue S₂).subset hsub)

@[simp]
lemma lowDensityValue_empty : lowDensityValue ∅ = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply lowDensityValue_le_of_isLowDensity
  intro B
  simp [intersectingSegments]

lemma lowDensityValue_pos_of_nonempty {S : Finset Segment} (hS : S.Nonempty) :
    0 < lowDensityValue S := by
  rcases hS with ⟨s, hs⟩
  let B : Ball := ⟨s.p, s.nnlength⟩
  have hmem : s ∈ intersectingSegments S B := by
    rw [mem_intersectingSegments]
    exact ⟨hs, le_rfl, ⟨s.p, s.left_mem_points, B.center_mem_toSet⟩⟩
  have hpos : 0 < (intersectingSegments S B).card := Finset.card_pos.mpr ⟨s, hmem⟩
  exact lt_of_lt_of_le hpos (isLowDensity_lowDensityValue S B)

/-- Optimal ball (`main.tex:200`): `B` is optimal for `S` and `lam` if `S` is `lam`-low-density
and `B` density-intersects exactly `lam` segments in `S`. -/
def IsOptimalBall (S : Finset Segment) (lam : ℕ) (B : Ball) : Prop :=
  IsLowDensity S lam ∧ (intersectingSegments S B).card = lam

lemma isOptimalBall_iff (S : Finset Segment) (lam : ℕ) (B : Ball) :
    IsOptimalBall S lam B ↔ IsLowDensity S lam ∧ (intersectingSegments S B).card = lam := by
  rfl

lemma exists_optimalBall (S : Finset Segment) :
    ∃ B : Ball, IsOptimalBall S (lowDensityValue S) B := by
  by_cases h0 : lowDensityValue S = 0
  · refine ⟨⟨mkPoint 0 0, 0⟩, isLowDensity_lowDensityValue S, ?_⟩
    have hle := isLowDensity_lowDensityValue S ⟨mkPoint 0 0, 0⟩
    omega
  · have hnot : ¬ IsLowDensity S (lowDensityValue S - 1) := by
      intro hle
      have := lowDensityValue_le_of_isLowDensity hle
      omega
    unfold IsLowDensity at hnot
    push Not at hnot
    rcases hnot with ⟨B, hB⟩
    refine ⟨B, isLowDensity_lowDensityValue S, ?_⟩
    have hle := isLowDensity_lowDensityValue S B
    omega

lemma lowDensityValue_eq_of_isOptimalBall {S : Finset Segment} {lam : ℕ} {B : Ball}
    (hB : IsOptimalBall S lam B) : lowDensityValue S = lam := by
  have h1 : lowDensityValue S ≤ lam := lowDensityValue_le_of_isLowDensity hB.1
  have h2 : lam ≤ lowDensityValue S := by
    rw [← hB.2]
    exact isLowDensity_lowDensityValue S B
  omega

/-- A value `est` is a `c`-approximation of the low-density value of `S` if
`λ(S) / c ≤ est ≤ λ(S)` (equivalently `λ(S) ≤ c * est ∧ est ≤ λ(S)` for natural `c`). -/
def IsApproxLowDensity (c : ℕ) (S : Finset Segment) (est : ℕ) : Prop :=
  lowDensityValue S ≤ c * est ∧ est ≤ lowDensityValue S

lemma isApproxLowDensity_iff (c : ℕ) (S : Finset Segment) (est : ℕ) :
    IsApproxLowDensity c S est ↔ lowDensityValue S ≤ c * est ∧ est ≤ lowDensityValue S := by
  rfl

/-- Exact invariance of the `λ`-low-density value under positive similarities `x ↦ α • x + t`. -/
theorem lowDensityValue_image_scaleTranslate (S : Finset Segment) {α : ℝ} (hα : 0 < α)
    (t : Point) :
    lowDensityValue (imageScaleTranslate S α t) = lowDensityValue S := by
  classical
  have hinj : Function.Injective (Segment.scaleTranslate α t) := by
    intro s₁ s₂ h
    have hp : α • s₁.p + t = α • s₂.p + t := congrArg Segment.p h
    have hq : α • s₁.q + t = α • s₂.q + t := congrArg Segment.q h
    ext i
    · exact congrFun (congrArg WithLp.ofLp
        (smul_right_injective Point hα.ne' (add_right_cancel hp))) i
    · exact congrFun (congrArg WithLp.ofLp
        (smul_right_injective Point hα.ne' (add_right_cancel hq))) i
  have hinv : ∀ B : Ball,
      (intersectingSegments (imageScaleTranslate S α t) B).card =
        (intersectingSegments S (B.scaleTranslate (inv_pos.mpr hα) (-(α⁻¹ • t)))).card := by
    intro B
    let B₀ : Ball := B.scaleTranslate (inv_pos.mpr hα) (-(α⁻¹ • t))
    have hB : B₀.scaleTranslate hα t = B := by
      ext i
      · simp only [B₀, Ball.scaleTranslate, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply,
          smul_eq_mul]
        field_simp [hα.ne']
        ring
      · rw [Ball.coe_radius_scaleTranslate, Ball.coe_radius_scaleTranslate]
        field_simp [hα.ne']
    have heq : intersectingSegments (imageScaleTranslate S α t) B =
        (intersectingSegments S B₀).image (Segment.scaleTranslate α t) := by
      ext s'
      simp only [mem_intersectingSegments, mem_imageScaleTranslate, Finset.mem_image]
      constructor
      · rintro ⟨⟨s, hs, rfl⟩, hinter⟩
        refine ⟨s, ⟨hs, ?_⟩, rfl⟩
        rw [← hB] at hinter
        exact (Segment.densityIntersects_scaleTranslate hα t s B₀).mp hinter
      · rintro ⟨s, ⟨hs, hinter⟩, rfl⟩
        refine ⟨⟨s, hs, rfl⟩, ?_⟩
        rw [← hB]
        exact (Segment.densityIntersects_scaleTranslate hα t s B₀).mpr hinter
    rw [heq, Finset.card_image_of_injective _ hinj]
  apply le_antisymm
  · rw [lowDensityValue_le_iff]
    intro B
    rw [hinv B]
    exact isLowDensity_lowDensityValue S _
  · rw [lowDensityValue_le_iff]
    intro B
    let B' : Ball := B.scaleTranslate hα t
    have hB0 : B'.scaleTranslate (inv_pos.mpr hα) (-(α⁻¹ • t)) = B := by
      ext i
      · simp only [B', Ball.scaleTranslate, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply,
          smul_eq_mul]
        field_simp [hα.ne']
        ring
      · rw [Ball.coe_radius_scaleTranslate, Ball.coe_radius_scaleTranslate]
        field_simp [hα.ne']
    have hcard := isLowDensity_lowDensityValue (imageScaleTranslate S α t) B'
    rw [hinv B', hB0] at hcard
    exact hcard

/-- Lemma `lemma:same_size` (`main.tex:209-214`): for a nonempty finite set `S` of segments with
exact low-density value `lam`, there exist an optimal ball `B` and a segment `s ∈ S` intersecting
`B` such that `|s| = radius(B)` and `s` is a shortest segment in `S` intersecting `B`. -/
theorem lemma_same_size (S : Finset Segment) (hS : S.Nonempty) :
    ∃ B : Ball, IsOptimalBall S (lowDensityValue S) B ∧
      ∃ s ∈ S, s.densityIntersects B ∧ s.length = (B.radius : ℝ) ∧
        ∀ s' ∈ S, s'.densityIntersects B → s.length ≤ s'.length := by
  classical
  rcases exists_optimalBall S with ⟨B, hB⟩
  have hpos : 0 < (intersectingSegments S B).card := by
    rw [hB.2]
    exact lowDensityValue_pos_of_nonempty hS
  have hne : (intersectingSegments S B).Nonempty := Finset.card_pos.mp hpos
  obtain ⟨s, hs, hmin⟩ := Finset.exists_min_image (intersectingSegments S B) Segment.length hne
  rw [mem_intersectingSegments] at hs
  let B' : Ball := ⟨B.center, s.nnlength⟩
  have hsub : intersectingSegments S B ⊆ intersectingSegments S B' := by
    intro s' hs'
    have hs'len : s.length ≤ s'.length := hmin s' hs'
    rw [mem_intersectingSegments] at hs' ⊢
    refine ⟨hs'.1, ?_, ?_⟩
    · exact hs'len
    · rcases hs'.2.2 with ⟨x, hxs', hxB⟩
      refine ⟨x, hxs', ?_⟩
      rw [Ball.mem_toSet_iff] at hxB ⊢
      exact hxB.trans hs.2.1
  have hcard_ge : lowDensityValue S ≤ (intersectingSegments S B').card := by
    rw [← hB.2]
    exact Finset.card_le_card hsub
  have hcard_le : (intersectingSegments S B').card ≤ lowDensityValue S :=
    isLowDensity_lowDensityValue S B'
  refine ⟨B', ⟨isLowDensity_lowDensityValue S, le_antisymm hcard_le hcard_ge⟩, s, hs.1, ?_, rfl, ?_⟩
  · have hmem : s ∈ intersectingSegments S B' := hsub (mem_intersectingSegments.mpr hs)
    exact (mem_intersectingSegments.mp hmem).2
  · intro s' _ hs'
    exact hs'.1

/-- The stadium `P_s` around segment `s` (`main.tex:216`): all points within Euclidean distance
`2 |s|` of some point on `s`. -/
def stadium (s : Segment) : Set Point :=
  {x : Point | ∃ p ∈ s.points, dist x p ≤ 2 * s.length}

/-- The `5|s| × 5|s|` axis-aligned closed square `Q_s` centered at the midpoint of `s`
(`main.tex:235`). -/
def squareQs (s : Segment) : Set Point :=
  {x : Point | |x 0 - s.midpoint 0| ≤ (5 / 2 : ℝ) * s.length ∧
    |x 1 - s.midpoint 1| ≤ (5 / 2 : ℝ) * s.length}

lemma mem_squareQs_iff (s : Segment) (x : Point) :
    x ∈ squareQs s ↔
      |x 0 - s.midpoint 0| ≤ (5 / 2 : ℝ) * s.length ∧
        |x 1 - s.midpoint 1| ≤ (5 / 2 : ℝ) * s.length := by
  rfl

lemma optimalBall_subset_stadium {s : Segment} {B : Ball}
    (hinter : s.densityIntersects B) (hrad : (B.radius : ℝ) = s.length) :
    B.toSet ⊆ stadium s := by
  intro x hx
  rcases hinter.2 with ⟨p, hps, hpB⟩
  refine ⟨p, hps, ?_⟩
  rw [Ball.mem_toSet_iff, hrad] at hx hpB
  calc dist x p ≤ dist x B.center + dist B.center p := dist_triangle x B.center p
    _ = dist x B.center + dist p B.center := by rw [dist_comm B.center p]
    _ ≤ s.length + s.length := add_le_add hx hpB
    _ = 2 * s.length := by ring

lemma stadium_subset_squareQs (s : Segment) : stadium s ⊆ squareQs s := by
  intro x ⟨p, hps, hxp⟩
  have hpm : dist p s.midpoint ≤ s.length / 2 := Segment.dist_midpoint_le hps
  have hxm : dist x s.midpoint ≤ (5 / 2 : ℝ) * s.length := by
    calc dist x s.midpoint ≤ dist x p + dist p s.midpoint := dist_triangle x p s.midpoint
      _ ≤ 2 * s.length + s.length / 2 := add_le_add hxp hpm
      _ = (5 / 2 : ℝ) * s.length := by ring
  exact ⟨(abs_sub_le_dist_zero x s.midpoint).trans hxm,
    (abs_sub_le_dist_one x s.midpoint).trans hxm⟩

lemma segment_points_subset_stadium (s : Segment) : s.points ⊆ stadium s := by
  intro x hx
  exact ⟨x, hx, by rw [dist_self]; linarith [s.length_nonneg]⟩

lemma segment_points_subset_squareQs (s : Segment) : s.points ⊆ squareQs s :=
  (segment_points_subset_stadium s).trans (stadium_subset_squareQs s)

/-- Observation `obs:minkowski_sum` (`main.tex:288-291`): in `ℝ^d`, if a closed ball `B` of
radius `r` has center in `Q`, then `B ⊆ Q + closedBall 0 r`. -/
theorem obs_minkowski_sum {d : ℕ} {Q : Set (EuclideanSpace ℝ (Fin d))}
    {c : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hc : c ∈ Q) :
    Metric.closedBall c r ⊆ Q + Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r := by
  intro x hx
  have hxc : x - c ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hx
  have heq : c + (x - c) = x := add_sub_cancel c x
  rw [← heq]
  exact Set.add_mem_add hc hxc

/-- The 25 balls of radius `|s|` covering `Q_s` (`main.tex:235`, Algorithm 1). -/
noncomputable def balls25 (s : Segment) : List Ball :=
  (List.finRange 5).flatMap fun i ↦
    (List.finRange 5).map fun j ↦
      ⟨mkPoint (s.midpoint 0 + ((i.val : ℝ) - 2) * s.length)
        (s.midpoint 1 + ((j.val : ℝ) - 2) * s.length), s.nnlength⟩

lemma balls25_length (s : Segment) : (balls25 s).length = 25 := by
  simp [balls25, List.length_flatMap]

lemma balls25_radius {s : Segment} {B : Ball} (hB : B ∈ balls25 s) :
    B.radius = s.nnlength := by
  simp only [balls25, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hB
  rcases hB with ⟨_, _, rfl⟩
  rfl

private lemma exists_fin5_center {u r : ℝ} (hu : |u| ≤ (5 / 2 : ℝ) * r) :
    ∃ i : Fin 5, |u - ((i.val : ℝ) - 2) * r| ≤ r / 2 := by
  rw [abs_le] at hu
  rcases hu with ⟨hlo, hhi⟩
  by_cases h1 : u ≤ -(3 / 2 : ℝ) * r
  · exact ⟨0, abs_le.mpr ⟨by simp; linarith, by simp; linarith⟩⟩
  · by_cases h2 : u ≤ -(1 / 2 : ℝ) * r
    · exact ⟨1, abs_le.mpr ⟨by simp; linarith, by simp; linarith⟩⟩
    · by_cases h3 : u ≤ (1 / 2 : ℝ) * r
      · exact ⟨2, abs_le.mpr ⟨by simp; linarith, by simp; linarith⟩⟩
      · by_cases h4 : u ≤ (3 / 2 : ℝ) * r
        · exact ⟨3, abs_le.mpr ⟨by simp; linarith, by simp; linarith⟩⟩
        · exact ⟨4, abs_le.mpr ⟨by simp; linarith, by simp; linarith⟩⟩

lemma squareQs_subset_union_balls25 (s : Segment) :
    squareQs s ⊆ ⋃ B ∈ balls25 s, B.toSet := by
  intro x hx
  rcases exists_fin5_center hx.1 with ⟨i, hi⟩
  rcases exists_fin5_center hx.2 with ⟨j, hj⟩
  let B : Ball := ⟨mkPoint (s.midpoint 0 + ((i.val : ℝ) - 2) * s.length)
    (s.midpoint 1 + ((j.val : ℝ) - 2) * s.length), s.nnlength⟩
  refine Set.mem_iUnion₂.mpr ⟨B, ?_, ?_⟩
  · simp only [balls25, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
    exact ⟨i, j, rfl⟩
  · rw [Ball.mem_toSet_iff]
    apply dist_le_of_sq_le s.length_nonneg
    simp only [B, mkPoint_zero, mkPoint_one]
    have h0 : (x 0 - (s.midpoint 0 + ((i.val : ℝ) - 2) * s.length)) ^ 2 ≤ (s.length / 2) ^ 2 := by
      have hab : |x 0 - (s.midpoint 0 + ((i.val : ℝ) - 2) * s.length)| ≤ s.length / 2 := by
        simpa [sub_add_eq_sub_sub] using hi
      nlinarith [sq_abs (x 0 - (s.midpoint 0 + ((i.val : ℝ) - 2) * s.length)),
        abs_nonneg (x 0 - (s.midpoint 0 + ((i.val : ℝ) - 2) * s.length)), s.length_nonneg]
    have h1 : (x 1 - (s.midpoint 1 + ((j.val : ℝ) - 2) * s.length)) ^ 2 ≤ (s.length / 2) ^ 2 := by
      have hab : |x 1 - (s.midpoint 1 + ((j.val : ℝ) - 2) * s.length)| ≤ s.length / 2 := by
        simpa [sub_add_eq_sub_sub] using hj
      nlinarith [sq_abs (x 1 - (s.midpoint 1 + ((j.val : ℝ) - 2) * s.length)),
        abs_nonneg (x 1 - (s.midpoint 1 + ((j.val : ℝ) - 2) * s.length)), s.length_nonneg]
    nlinarith [s.length_nonneg]

/-- Corollary `lemma:o_lambda` (`main.tex:259-262`): if `S` is `lam`-low-density, then for any
segment `s`, at most `25 * lam` segments in `S` of length `≥ |s|` intersect `Q_s`. -/
theorem cor_o_lambda_Qs {S : Finset Segment} {lam : ℕ} (hS : IsLowDensity S lam) (s : Segment) :
    (segmentsIntersectingSet S s.length (squareQs s)).card ≤ 25 * lam := by
  classical
  have hcov : ∀ s' ∈ segmentsIntersectingSet S s.length (squareQs s),
      ∃ B ∈ balls25 s, s' ∈ intersectingSegments S B := by
    intro s' hs'
    rw [mem_segmentsIntersectingSet] at hs'
    rcases hs'.2.2 with ⟨x, hxs', hxQ⟩
    rcases Set.mem_iUnion₂.mp (squareQs_subset_union_balls25 s hxQ) with ⟨B, hB, hxB⟩
    refine ⟨B, hB, mem_intersectingSegments.mpr ⟨hs'.1, ?_, ⟨x, hxs', hxB⟩⟩⟩
    rw [balls25_radius hB, Segment.coe_nnlength]
    exact hs'.2.1
  have hsub : segmentsIntersectingSet S s.length (squareQs s) ⊆
      (Finset.univ : Finset (Fin (balls25 s).length)).biUnion
        (fun idx ↦ intersectingSegments S ((balls25 s)[idx.val])) := by
    intro s' hs'
    rcases hcov s' hs' with ⟨B, hB, hmem⟩
    rcases List.mem_iff_getElem.mp hB with ⟨k, hk, rfl⟩
    exact Finset.mem_biUnion.mpr ⟨⟨k, hk⟩, Finset.mem_univ _, hmem⟩
  calc (segmentsIntersectingSet S s.length (squareQs s)).card
      ≤ ((Finset.univ : Finset (Fin (balls25 s).length)).biUnion
          (fun idx ↦ intersectingSegments S ((balls25 s)[idx.val]))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ idx : Fin (balls25 s).length,
          (intersectingSegments S ((balls25 s)[idx.val])).card := Finset.card_biUnion_le
    _ ≤ ∑ _idx : Fin (balls25 s).length, lam := Finset.sum_le_sum (fun idx _ ↦ hS _)
    _ = (balls25 s).length * lam := by simp
    _ = 25 * lam := by rw [balls25_length]

/-- An axis-aligned closed rectangle `[x₀, x₀ + w] × [y₀, y₀ + h]` in `ℝ²`. -/
def axisRect (x₀ y₀ w h : ℝ) : Set Point :=
  {p : Point | x₀ ≤ p 0 ∧ p 0 ≤ x₀ + w ∧ y₀ ≤ p 1 ∧ p 1 ≤ y₀ + h}

lemma mem_axisRect_iff (x₀ y₀ w h : ℝ) (p : Point) :
    p ∈ axisRect x₀ y₀ w h ↔ x₀ ≤ p 0 ∧ p 0 ≤ x₀ + w ∧ y₀ ≤ p 1 ∧ p 1 ≤ y₀ + h := by
  rfl

private lemma exists_grid_cell {u w r : ℝ} (hr : 0 < r) (hu0 : 0 ≤ u) (huw : u ≤ w) :
    ∃ i : Fin (Nat.ceil (w / r) + 1), |u - ((i.val : ℝ) + 1 / 2) * r| ≤ r / 2 := by
  let k : ℕ := Nat.floor (u / r)
  have hk_le : (k : ℝ) ≤ u / r := Nat.floor_le (div_nonneg hu0 hr.le)
  have hlt_k : u / r < (k : ℝ) + 1 := Nat.lt_floor_add_one (u / r)
  have hk_bound : k < Nat.ceil (w / r) + 1 := by
    have h1 : (k : ℝ) ≤ w / r := hk_le.trans (div_le_div_of_nonneg_right huw hr.le)
    have h2 : (k : ℝ) ≤ (Nat.ceil (w / r) : ℝ) := h1.trans (Nat.le_ceil (w / r))
    have h3 : k ≤ Nat.ceil (w / r) := Nat.cast_le.mp h2
    omega
  refine ⟨⟨k, hk_bound⟩, abs_le.mpr ⟨?_, ?_⟩⟩
  · have hmul : (k : ℝ) * r ≤ u := (le_div_iff₀ hr).mp hk_le
    linarith
  · have hmul : u < ((k : ℝ) + 1) * r := (div_lt_iff₀ hr).mp hlt_k
    linarith

/-- Corollary `cor:o_lambda` (`main.tex:476-479`): for any `lam`-low-density set `S` of segments,
any segment `s`, and any axis-aligned `a|s| × b|s|` rectangle `Q`, the number of segments in `S`
of length `≥ |s|` intersecting `Q` is at most `(⌈a⌉₊ + 1)(⌈b⌉₊ + 1) * lam = O(lam)`. -/
theorem cor_o_lambda_rect {S : Finset Segment} {lam : ℕ} (hS : IsLowDensity S lam)
    (s : Segment) (x₀ y₀ a b : ℝ) :
    (segmentsIntersectingSet S s.length (axisRect x₀ y₀ (a * s.length) (b * s.length))).card ≤
      (Nat.ceil a + 1) * (Nat.ceil b + 1) * lam := by
  classical
  let T := segmentsIntersectingSet S s.length (axisRect x₀ y₀ (a * s.length) (b * s.length))
  by_cases hs0 : s.length = 0
  · let B : Ball := ⟨mkPoint x₀ y₀, 0⟩
    have hsub : T ⊆ intersectingSegments S B := by
      intro s' hs'
      rw [mem_segmentsIntersectingSet] at hs'
      rw [mem_intersectingSegments]
      refine ⟨hs'.1, ?_, ?_⟩
      · simpa [B] using s'.length_nonneg
      · rcases hs'.2.2 with ⟨p, hps', hpR⟩
        refine ⟨p, hps', ?_⟩
        simp only [axisRect, Set.mem_ofPred_eq, hs0, mul_zero, add_zero] at hpR
        have hp0 : p 0 = x₀ := le_antisymm hpR.2.1 hpR.1
        have hp1 : p 1 = y₀ := le_antisymm hpR.2.2.2 hpR.2.2.1
        have hpeq : p = mkPoint x₀ y₀ := point_ext (by simpa using hp0) (by simpa using hp1)
        rw [hpeq]
        exact B.center_mem_toSet
    calc T.card ≤ (intersectingSegments S B).card := Finset.card_le_card hsub
      _ ≤ lam := hS B
      _ = 1 * lam := (one_mul lam).symm
      _ ≤ (Nat.ceil a + 1) * (Nat.ceil b + 1) * lam :=
        Nat.mul_le_mul_right lam (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
  · have hpos : 0 < s.length := lt_of_le_of_ne s.length_nonneg (Ne.symm hs0)
    let nx := Nat.ceil a + 1
    let ny := Nat.ceil b + 1
    let grid : Finset (Fin nx × Fin ny) := Finset.univ
    let ballOf : Fin nx × Fin ny → Ball := fun ij ↦
      ⟨mkPoint (x₀ + ((ij.1.val : ℝ) + 1 / 2) * s.length)
        (y₀ + ((ij.2.val : ℝ) + 1 / 2) * s.length), s.nnlength⟩
    have hdiva : a * s.length / s.length = a := mul_div_cancel_right₀ a hpos.ne'
    have hdivb : b * s.length / s.length = b := mul_div_cancel_right₀ b hpos.ne'
    have hsub : T ⊆ grid.biUnion (fun ij ↦ intersectingSegments S (ballOf ij)) := by
      intro s' hs'
      rw [mem_segmentsIntersectingSet] at hs'
      rcases hs'.2.2 with ⟨p, hps', hpR⟩
      simp only [axisRect, Set.mem_ofPred_eq] at hpR
      have hi := exists_grid_cell hpos (sub_nonneg.mpr hpR.1) (sub_le_iff_le_add'.mpr hpR.2.1)
      have hj := exists_grid_cell hpos (sub_nonneg.mpr hpR.2.2.1) (sub_le_iff_le_add'.mpr hpR.2.2.2)
      rw [hdiva] at hi
      rw [hdivb] at hj
      rcases hi with ⟨i, hi⟩
      rcases hj with ⟨j, hj⟩
      rw [Finset.mem_biUnion]
      refine ⟨(i, j), Finset.mem_univ _, ?_⟩
      rw [mem_intersectingSegments]
      refine ⟨hs'.1, hs'.2.1, ⟨p, hps', ?_⟩⟩
      rw [Ball.mem_toSet_iff]
      apply dist_le_of_sq_le hpos.le
      simp only [ballOf, mkPoint_zero, mkPoint_one]
      have h0 : (p 0 - (x₀ + ((i.val : ℝ) + 1 / 2) * s.length)) ^ 2 ≤ (s.length / 2) ^ 2 := by
        have hab : |p 0 - (x₀ + ((i.val : ℝ) + 1 / 2) * s.length)| ≤ s.length / 2 := by
          simpa [sub_add_eq_sub_sub] using hi
        nlinarith [sq_abs (p 0 - (x₀ + ((i.val : ℝ) + 1 / 2) * s.length)),
          abs_nonneg (p 0 - (x₀ + ((i.val : ℝ) + 1 / 2) * s.length)), hpos.le]
      have h1 : (p 1 - (y₀ + ((j.val : ℝ) + 1 / 2) * s.length)) ^ 2 ≤ (s.length / 2) ^ 2 := by
        have hab : |p 1 - (y₀ + ((j.val : ℝ) + 1 / 2) * s.length)| ≤ s.length / 2 := by
          simpa [sub_add_eq_sub_sub] using hj
        nlinarith [sq_abs (p 1 - (y₀ + ((j.val : ℝ) + 1 / 2) * s.length)),
          abs_nonneg (p 1 - (y₀ + ((j.val : ℝ) + 1 / 2) * s.length)), hpos.le]
      nlinarith [hpos.le]
    calc T.card
        ≤ (grid.biUnion (fun ij ↦ intersectingSegments S (ballOf ij))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ ij ∈ grid, (intersectingSegments S (ballOf ij)).card := Finset.card_biUnion_le
      _ ≤ ∑ _ij ∈ grid, lam := Finset.sum_le_sum (fun ij _ ↦ hS (ballOf ij))
      _ = nx * ny * lam := by simp [grid, nx, ny]

/-- Boolean decision oracle for `Segment.densityIntersects`. -/
noncomputable def densityIntersectsBool (s : Segment) (B : Ball) : Bool := by
  classical
  exact decide (s.densityIntersects B)

lemma densityIntersectsBool_eq_true (s : Segment) (B : Ball) :
    densityIntersectsBool s B = true ↔ s.densityIntersects B := by
  classical
  simp [densityIntersectsBool]

/-- Count how many segments in a list `L` density-intersect ball `B`, charging 1 step per
segment intersection test in `TimeM ℕ`. -/
noncomputable def countIntersectingTime (L : List Segment) (B : Ball) : TimeM ℕ ℕ :=
  match L with
  | [] => pure 0
  | s :: rest => do
      TimeM.tick 1
      let c ← countIntersectingTime rest B
      pure (if densityIntersectsBool s B then c + 1 else c)

lemma countIntersectingTime_time (L : List Segment) (B : Ball) :
    (countIntersectingTime L B).time = L.length := by
  induction L with
  | nil => simp [countIntersectingTime]
  | cons s rest ih =>
    simp [countIntersectingTime, TimeM.time_bind, TimeM.time_tick, ih]
    omega

lemma countIntersectingTime_ret (L : List Segment) (B : Ball) :
    (countIntersectingTime L B).ret = (L.filter (fun s ↦ densityIntersectsBool s B)).length := by
  induction L with
  | nil => simp [countIntersectingTime]
  | cons s rest ih =>
    simp only [countIntersectingTime, TimeM.ret_bind, TimeM.ret_pure, ih, List.filter_cons]
    cases densityIntersectsBool s B <;> simp

lemma countIntersectingTime_ret_nodup {L : List Segment} (hnd : L.Nodup) (B : Ball) :
    (countIntersectingTime L B).ret = (intersectingSegments (segmentListToFinset L) B).card := by
  classical
  rw [countIntersectingTime_ret]
  have h1 : (L.filter (fun s ↦ densityIntersectsBool s B)).toFinset =
      intersectingSegments (segmentListToFinset L) B := by
    ext s
    simp [mem_intersectingSegments, mem_segmentListToFinset, densityIntersectsBool_eq_true]
  rw [← h1, List.toFinset_card_of_nodup (hnd.filter _)]

/-- Evaluate the maximum intersection count over a list of candidate balls `balls` against a list
of segments `S'`, taking `O(|balls| * |S'|)` steps in `TimeM ℕ`. -/
noncomputable def maxBallCountTime (S' : List Segment) (balls : List Ball) : TimeM ℕ ℕ :=
  match balls with
  | [] => pure 0
  | B :: rest => do
      let c ← countIntersectingTime S' B
      let m ← maxBallCountTime S' rest
      TimeM.tick 1
      pure (max c m)

lemma maxBallCountTime_time (S' : List Segment) (balls : List Ball) :
    (maxBallCountTime S' balls).time = balls.length * (S'.length + 1) := by
  induction balls with
  | nil => simp [maxBallCountTime]
  | cons B rest ih =>
    simp [maxBallCountTime, TimeM.time_bind, TimeM.time_tick, countIntersectingTime_time, ih]
    ring

lemma maxBallCountTime_ret_ge {S' : List Segment} {balls : List Ball} {B : Ball}
    (hB : B ∈ balls) :
    (countIntersectingTime S' B).ret ≤ (maxBallCountTime S' balls).ret := by
  induction balls with
  | nil => cases hB
  | cons B₀ rest ih =>
    simp only [maxBallCountTime, TimeM.ret_bind, TimeM.ret_pure]
    rcases List.mem_cons.mp hB with rfl | hmem
    · exact le_max_left _ _
    · exact (ih hmem).trans (le_max_right _ _)

lemma maxBallCountTime_ret_le {S' : List Segment} {balls : List Ball} {k : ℕ}
    (hk : ∀ B ∈ balls, (countIntersectingTime S' B).ret ≤ k) :
    (maxBallCountTime S' balls).ret ≤ k := by
  induction balls with
  | nil => simp [maxBallCountTime]
  | cons B₀ rest ih =>
    simp only [maxBallCountTime, TimeM.ret_bind, TimeM.ret_pure]
    exact max_le (hk B₀ (List.mem_cons_self ..))
      (ih fun B hB ↦ hk B (List.mem_cons_of_mem B₀ hB))

/-- Helper iterating a candidate-ball generator over all segments `S`. -/
noncomputable def maxOverSegmentsBallsTime (allS : List Segment) (ballGen : Segment → List Ball) :
    List Segment → TimeM ℕ ℕ
  | [] => pure 0
  | s :: rest => do
      let m₁ ← maxBallCountTime allS (ballGen s)
      let m₂ ← maxOverSegmentsBallsTime allS ballGen rest
      TimeM.tick 1
      pure (max m₁ m₂)

lemma maxOverSegmentsBallsTime_time (allS : List Segment) (ballGen : Segment → List Ball)
    (k : ℕ) (hk : ∀ s, (ballGen s).length ≤ k) (L : List Segment) :
    (maxOverSegmentsBallsTime allS ballGen L).time ≤ L.length * (k * (allS.length + 1) + 1) := by
  induction L with
  | nil => simp [maxOverSegmentsBallsTime]
  | cons s rest ih =>
    simp only [maxOverSegmentsBallsTime, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure,
      maxBallCountTime_time, List.length_cons]
    have hs : (ballGen s).length * (allS.length + 1) ≤ k * (allS.length + 1) :=
      Nat.mul_le_mul_right _ (hk s)
    calc (ballGen s).length * (allS.length + 1) +
            ((maxOverSegmentsBallsTime allS ballGen rest).time + 1)
        ≤ k * (allS.length + 1) +
            (rest.length * (k * (allS.length + 1) + 1) + 1) := by omega
      _ = (rest.length + 1) * (k * (allS.length + 1) + 1) := by ring

lemma maxOverSegmentsBallsTime_ret_ge {allS L : List Segment} {ballGen : Segment → List Ball}
    {s : Segment} {B : Ball} (hs : s ∈ L) (hB : B ∈ ballGen s) :
    (countIntersectingTime allS B).ret ≤ (maxOverSegmentsBallsTime allS ballGen L).ret := by
  induction L with
  | nil => cases hs
  | cons s₀ rest ih =>
    simp only [maxOverSegmentsBallsTime, TimeM.ret_bind, TimeM.ret_pure]
    rcases List.mem_cons.mp hs with rfl | hmem
    · exact (maxBallCountTime_ret_ge hB).trans (le_max_left _ _)
    · exact (ih hmem).trans (le_max_right _ _)

lemma maxOverSegmentsBallsTime_ret_le {allS L : List Segment} {ballGen : Segment → List Ball}
    {k : ℕ} (hk : ∀ s ∈ L, ∀ B ∈ ballGen s, (countIntersectingTime allS B).ret ≤ k) :
    (maxOverSegmentsBallsTime allS ballGen L).ret ≤ k := by
  induction L with
  | nil => simp [maxOverSegmentsBallsTime]
  | cons s₀ rest ih =>
    simp only [maxOverSegmentsBallsTime, TimeM.ret_bind, TimeM.ret_pure]
    exact max_le (maxBallCountTime_ret_le (hk s₀ (List.mem_cons_self ..)))
      (ih fun s hs ↦ hk s (List.mem_cons_of_mem s₀ hs))

/-- Algorithm 1 (`alg:25-approximation`, `main.tex:240-254`): a quadratic-time 25-approximation
algorithm for the `λ`-low-density value of a list of segments. -/
noncomputable def alg25Approx (S : List Segment) : TimeM ℕ ℕ :=
  maxOverSegmentsBallsTime S balls25 S

/-- Algorithm 1 (`alg:25-approximation`) computes a 25-approximation of the `λ`-low-density value
of any duplicate-free list `S` of segments. -/
theorem alg25Approx_correct {S : List Segment} (hnd : S.Nodup) :
    IsApproxLowDensity 25 (segmentListToFinset S) (alg25Approx S).ret := by
  classical
  let Sf := segmentListToFinset S
  constructor
  · by_cases hne : Sf.Nonempty
    · rcases lemma_same_size Sf hne with ⟨Bopt, hopt, s, hs, hinter, hlen, _⟩
      have hsub_cov : intersectingSegments Sf Bopt ⊆
          (Finset.univ : Finset (Fin (balls25 s).length)).biUnion
            (fun idx ↦ intersectingSegments Sf ((balls25 s)[idx.val])) := by
        intro s' hs'
        rw [mem_intersectingSegments] at hs'
        rcases hs'.2.2 with ⟨x, hxs', hxBopt⟩
        have hxQ : x ∈ squareQs s :=
          stadium_subset_squareQs s (optimalBall_subset_stadium hinter hlen.symm hxBopt)
        rcases Set.mem_iUnion₂.mp (squareQs_subset_union_balls25 s hxQ) with ⟨B, hB, hxB⟩
        rcases List.mem_iff_getElem.mp hB with ⟨k, hk, rfl⟩
        refine Finset.mem_biUnion.mpr ⟨⟨k, hk⟩, Finset.mem_univ _, ?_⟩
        rw [mem_intersectingSegments]
        refine ⟨hs'.1, ?_, ⟨x, hxs', hxB⟩⟩
        rw [balls25_radius hB, Segment.coe_nnlength, hlen]
        exact hs'.2.1
      have hcard : lowDensityValue Sf ≤
          ∑ idx : Fin (balls25 s).length,
            (intersectingSegments Sf ((balls25 s)[idx.val])).card := by
        rw [← hopt.2]
        exact (Finset.card_le_card hsub_cov).trans Finset.card_biUnion_le
      have hterm : ∀ idx : Fin (balls25 s).length,
          (intersectingSegments Sf ((balls25 s)[idx.val])).card ≤ (alg25Approx S).ret := by
        intro idx
        rw [← countIntersectingTime_ret_nodup hnd _]
        exact maxOverSegmentsBallsTime_ret_ge (mem_segmentListToFinset.mp hs)
          (List.getElem_mem idx.isLt)
      calc lowDensityValue Sf
          ≤ ∑ idx : Fin (balls25 s).length,
              (intersectingSegments Sf ((balls25 s)[idx.val])).card := hcard
        _ ≤ ∑ _idx : Fin (balls25 s).length, (alg25Approx S).ret :=
            Finset.sum_le_sum (fun idx _ ↦ hterm idx)
        _ = (balls25 s).length * (alg25Approx S).ret := by simp
        _ = 25 * (alg25Approx S).ret := by rw [balls25_length]
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      change lowDensityValue Sf ≤ 25 * (alg25Approx S).ret
      rw [hne, lowDensityValue_empty]
      exact Nat.zero_le _
  · apply maxOverSegmentsBallsTime_ret_le
    intro _ _ B _
    rw [countIntersectingTime_ret_nodup hnd B]
    exact isLowDensity_lowDensityValue Sf B

/-- Algorithm 1 (`alg:25-approximation`) runs in `O(n²)` time (`≤ 25 n² + 26 n`). -/
theorem alg25Approx_time (S : List Segment) :
    (alg25Approx S).time ≤ 25 * S.length ^ 2 + 26 * S.length := by
  have h := maxOverSegmentsBallsTime_time S balls25 25 (fun s ↦ (balls25_length s).le) S
  calc (alg25Approx S).time
      ≤ S.length * (25 * (S.length + 1) + 1) := h
    _ = 25 * S.length ^ 2 + 26 * S.length := by ring

/-- Formalization note witness (`main.tex:357`): scaling segment endpoints merely into `[0, 1]²`
does not ensure `Q_s ⊆ [0, 1]²`, as witnessed by the unit horizontal segment `[(0, 0), (1, 0)]`. -/
theorem unitSquare_endpoints_Qs_not_subset :
    let s : Segment := ⟨mkPoint 0 0, mkPoint 1 0⟩
    s.IsNonDegenerate ∧
      (0 ≤ s.p 0 ∧ s.p 0 ≤ 1 ∧ 0 ≤ s.p 1 ∧ s.p 1 ≤ 1) ∧
      (0 ≤ s.q 0 ∧ s.q 0 ≤ 1 ∧ 0 ≤ s.q 1 ∧ s.q 1 ≤ 1) ∧
      ¬ (squareQs s ⊆ {p : Point | 0 ≤ p 0 ∧ p 0 ≤ 1 ∧ 0 ≤ p 1 ∧ p 1 ≤ 1}) := by
  dsimp only
  let s : Segment := ⟨mkPoint 0 0, mkPoint 1 0⟩
  have hlen : s.length = 1 := by
    have hsq : s.length ^ 2 = 1 := by
      simp [Segment.length, s, dist_sq_eq]
    nlinarith [s.length_nonneg]
  refine ⟨by rw [Segment.IsNonDegenerate, hlen]; norm_num, by simp, by simp, ?_⟩
  intro hsub
  have hmem : mkPoint (-1) 0 ∈ squareQs s := by
    have hm0 : s.midpoint 0 = 1 / 2 := by
      rw [Segment.midpoint_coord]
      simp [s]
    have hm1 : s.midpoint 1 = 0 := by
      rw [Segment.midpoint_coord]
      simp [s]
    refine ⟨?_, ?_⟩
    · rw [mkPoint_zero, hm0, hlen]
      norm_num
    · rw [mkPoint_one, hm1, hlen]
      norm_num
  have hunit := hsub hmem
  simp only [Set.mem_ofPred_eq, mkPoint_zero] at hunit
  linarith

/-- Repaired scaling for Section 3.1 (`main.tex:357`): any finite set `S` of segments in `ℝ²` can
be uniformly scaled and translated so that for every transformed segment `s'`, the entire
`5|s'| × 5|s'|` square `Q_{s'}` lies strictly inside `(0, 1)²`, while preserving the exact
`λ`-low-density value. -/
theorem exists_scaling_Qs_subset_openUnitSquare (S : Finset Segment) :
    ∃ (α : ℝ), 0 < α ∧ ∃ (t : Point),
      (∀ s ∈ S, squareQs (s.scaleTranslate α t) ⊆
        {p : Point | 0 < p 0 ∧ p 0 < 1 ∧ 0 < p 1 ∧ p 1 < 1}) ∧
      lowDensityValue (imageScaleTranslate S α t) = lowDensityValue S := by
  classical
  let M : ℝ := 1 + ∑ s ∈ S, (|s.p 0| + |s.p 1| + |s.q 0| + |s.q 1|)
  have hM_pos : 0 < M := by
    have hsum : 0 ≤ ∑ s ∈ S, (|s.p 0| + |s.p 1| + |s.q 0| + |s.q 1|) :=
      Finset.sum_nonneg fun s _ ↦ by positivity
    linarith
  let α : ℝ := 1 / (32 * M)
  have hα : 0 < α := by positivity
  let t : Point := mkPoint (1 / 2) (1 / 2)
  refine ⟨α, hα, t, ?_, lowDensityValue_image_scaleTranslate S hα t⟩
  intro s hs x hx
  have hterm : |s.p 0| + |s.p 1| + |s.q 0| + |s.q 1| ≤ M := by
    have hle := Finset.single_le_sum
      (f := fun u : Segment ↦ |u.p 0| + |u.p 1| + |u.q 0| + |u.q 1|)
      (fun u _ ↦ by positivity) hs
    linarith
  have hp0 : |s.p 0| ≤ M := by linarith [abs_nonneg (s.p 1), abs_nonneg (s.q 0), abs_nonneg (s.q 1)]
  have hp1 : |s.p 1| ≤ M := by linarith [abs_nonneg (s.p 0), abs_nonneg (s.q 0), abs_nonneg (s.q 1)]
  have hq0 : |s.q 0| ≤ M := by linarith [abs_nonneg (s.p 0), abs_nonneg (s.p 1), abs_nonneg (s.q 1)]
  have hq1 : |s.q 1| ≤ M := by linarith [abs_nonneg (s.p 0), abs_nonneg (s.p 1), abs_nonneg (s.q 0)]
  have hlen_le : s.length ≤ 4 * M := by
    have hsq : s.length ^ 2 ≤ (4 * M) ^ 2 := by
      rw [Segment.length, dist_sq_eq]
      have h0 : |s.p 0 - s.q 0| ≤ 2 * M :=
        (abs_sub (s.p 0) (s.q 0)).trans (by linarith)
      have h1 : |s.p 1 - s.q 1| ≤ 2 * M :=
        (abs_sub (s.p 1) (s.q 1)).trans (by linarith)
      nlinarith [sq_abs (s.p 0 - s.q 0), sq_abs (s.p 1 - s.q 1),
        abs_nonneg (s.p 0 - s.q 0), abs_nonneg (s.p 1 - s.q 1), hM_pos]
    nlinarith [s.length_nonneg, hM_pos]
  have hlen' : (s.scaleTranslate α t).length ≤ 1 / 8 := by
    rw [Segment.length_scaleTranslate hα]
    have h1 : α * s.length ≤ α * (4 * M) := mul_le_mul_of_nonneg_left hlen_le hα.le
    have h2 : α * (4 * M) = 1 / 8 := by
      dsimp only [α]
      field_simp [hM_pos.ne']
      ring
    linarith
  have hm0 : |(s.scaleTranslate α t).midpoint 0 - 1 / 2| ≤ 1 / 32 := by
    rw [Segment.midpoint_coord]
    simp only [Segment.scaleTranslate, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      t, mkPoint_zero]
    have hrew : (α * s.p 0 + 1 / 2 + (α * s.q 0 + 1 / 2)) / 2 - 1 / 2 =
        α * ((s.p 0 + s.q 0) / 2) := by ring
    rw [hrew, abs_mul, abs_of_pos hα]
    have hsum0 : |s.p 0 + s.q 0| ≤ 2 * M := (abs_add_le (s.p 0) (s.q 0)).trans (by linarith)
    have hab : |(s.p 0 + s.q 0) / 2| ≤ M := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have h2 : α * M = 1 / 32 := by
      dsimp only [α]
      field_simp [hM_pos.ne']
    nlinarith [mul_le_mul_of_nonneg_left hab hα.le]
  have hm1 : |(s.scaleTranslate α t).midpoint 1 - 1 / 2| ≤ 1 / 32 := by
    rw [Segment.midpoint_coord]
    simp only [Segment.scaleTranslate, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      t, mkPoint_one]
    have hrew : (α * s.p 1 + 1 / 2 + (α * s.q 1 + 1 / 2)) / 2 - 1 / 2 =
        α * ((s.p 1 + s.q 1) / 2) := by ring
    rw [hrew, abs_mul, abs_of_pos hα]
    have hsum1 : |s.p 1 + s.q 1| ≤ 2 * M := (abs_add_le (s.p 1) (s.q 1)).trans (by linarith)
    have hab : |(s.p 1 + s.q 1) / 2| ≤ M := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have h2 : α * M = 1 / 32 := by
      dsimp only [α]
      field_simp [hM_pos.ne']
    nlinarith [mul_le_mul_of_nonneg_left hab hα.le]
  have hx0 := abs_le.mp hx.1
  have hx1 := abs_le.mp hx.2
  have hmb0 := abs_le.mp hm0
  have hmb1 := abs_le.mp hm1
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

end Papers.arxiv_2211_07039
