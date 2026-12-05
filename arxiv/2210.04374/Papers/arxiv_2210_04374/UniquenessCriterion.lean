module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. A. Ilyukhin, "The Fermat-Torricelli
   problem in the case of three-point sets in normed planes", arXiv:2210.04374,
   https://arxiv.org/abs/2210.04374. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Extreme
public import Papers.arxiv_2210_04374.PlanarCones

import Mathlib.Data.Finset.Sort

/-!
# Uniqueness Criterion for Three-Point Fermat--Torricelli Sets in Normed Planes

Characterization of two-dimensional real normed spaces in which every three-point set admits a
unique Fermat--Torricelli point, formalized under standard Lean axioms:

- **Unit-sphere classification and consistent triples**: first-type and zero-type elements of the
  unit sphere (`IsFirstTypeElement`, `IsZeroTypeElement`), equivalence with extreme points of the
  closed unit ball (`isZeroTypeElement_iff_mem_extremePoints`), consistent triples
  (`IsConsistentTriple`), and the three non-uniqueness conditions (`FirstNonUniquenessCond`,
  `SecondNonUniquenessCond`, `ThirdNonUniquenessCond`).
- **Necessary cone conditions**: all cones are nondegenerate angles when `ftSet A` is a
  nondegenerate polygon, and at least one is when `A.card` is odd and `ftSet A` is a segment.
- **Planar first-type geometry**: unit-slice segment characterization, unique norming functional,
  and `0 ∈ interior (ftCone u φ)` for first-type elements `u`.
- **Sufficiency and uniqueness criterion**: three-point non-unique configurations under each
  condition and the full uniqueness criterion (`subsingleton_ftSet_three_points_iff`,
  `unique_ftSet_three_points_iff`).

## Main declarations

- `IsFirstTypeElement`, `isFirstTypeElement_def`, `isFirstTypeElement_iff`,
  `IsFirstTypeElement.mem_sphere`, `IsFirstTypeElement.not_isZeroTypeElement`,
  `IsFirstTypeElement.neg`
- `IsZeroTypeElement`, `isZeroTypeElement_def`, `isZeroTypeElement_iff`,
  `IsZeroTypeElement.mem_sphere`, `IsZeroTypeElement.not_isFirstTypeElement`,
  `isFirstTypeElement_or_isZeroTypeElement`, `IsZeroTypeElement.neg`,
  `isZeroTypeElement_iff_mem_extremePoints`, `isFirstTypeElement_of_mem_openSegment_unitSlice`,
  `IsZeroTypeElement.of_unitSlice_eq_singleton`
- `IsConsistentTriple`, `isConsistentTriple_def`, `IsConsistentTriple.pairwise_ne`,
  `IsConsistentTriple.swap₁₂`, `IsConsistentTriple.swap₂₃`, `IsConsistentTriple.cycle`,
  `IsConsistentTriple.neg`
- `FirstNonUniquenessCond`, `firstNonUniquenessCond_def`, `SecondNonUniquenessCond`,
  `secondNonUniquenessCond_def`, `ThirdNonUniquenessCond`, `thirdNonUniquenessCond_def`
- `isNondegenerateAngle_of_isNondegenerateConvexPolygon_ftSet`,
  `exists_isNondegenerateAngle_of_isNondegenerateSegment_ftSet`,
  `exists_isNondegenerateAngle_of_isNondegenerateSegment_ftSet_card_three`
- `IsFirstTypeElement.mem_openSegment_unitSlice`, `IsFirstTypeElement.unique_normingFunctional`,
  `IsFirstTypeElement.zero_mem_interior_ftCone`
- `exists_three_points_polygon_of_firstNonUniquenessCond`,
  `exists_three_points_segment_of_secondNonUniquenessCond`,
  `exists_three_points_segment_of_thirdNonUniquenessCond`
- `subsingleton_ftSet_three_points_iff`, `unique_ftSet_three_points_iff`

## Source correspondence

Formalizes Section 3 (Propositions 3.1, 3.2, 3.5, 3.6, 3.7, Definitions 3.3, 3.4, 3.8, and
Theorem 3.9) of `main.tex` (`arXiv:2210.04374`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_04374

open Affine Metric Set
open scoped NNReal

section SphereClassificationAndConditions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An element of the unit sphere is of the first type if it lies in the open line segment between
two distinct points whose closed segment is contained in the unit sphere. -/
def IsFirstTypeElement (u : E) : Prop :=
  u ∈ Metric.sphere (0 : E) 1 ∧
    ∃ a b : E, a ≠ b ∧ segment ℝ a b ⊆ Metric.sphere (0 : E) 1 ∧ u ∈ openSegment ℝ a b

/-- Definitional unfolding of `IsFirstTypeElement`. -/
theorem isFirstTypeElement_def (u : E) :
    IsFirstTypeElement u ↔
      u ∈ Metric.sphere (0 : E) 1 ∧
        ∃ a b : E, a ≠ b ∧ segment ℝ a b ⊆ Metric.sphere (0 : E) 1 ∧ u ∈ openSegment ℝ a b :=
  Iff.rfl

/-- Characterization of `IsFirstTypeElement`. -/
theorem isFirstTypeElement_iff {u : E} :
    IsFirstTypeElement u ↔
      u ∈ Metric.sphere (0 : E) 1 ∧
        ∃ a b : E, a ≠ b ∧ segment ℝ a b ⊆ Metric.sphere (0 : E) 1 ∧ u ∈ openSegment ℝ a b :=
  Iff.rfl

/-- An element of the unit sphere is of the zero type if it is not of the first type. -/
def IsZeroTypeElement (u : E) : Prop :=
  u ∈ Metric.sphere (0 : E) 1 ∧ ¬ IsFirstTypeElement u

/-- Definitional unfolding of `IsZeroTypeElement`. -/
theorem isZeroTypeElement_def (u : E) :
    IsZeroTypeElement u ↔ u ∈ Metric.sphere (0 : E) 1 ∧ ¬ IsFirstTypeElement u :=
  Iff.rfl

/-- Characterization of `IsZeroTypeElement`. -/
theorem isZeroTypeElement_iff {u : E} :
    IsZeroTypeElement u ↔ u ∈ Metric.sphere (0 : E) 1 ∧ ¬ IsFirstTypeElement u :=
  Iff.rfl

/-- Every first-type element lies on the unit sphere. -/
theorem IsFirstTypeElement.mem_sphere {u : E} (hu : IsFirstTypeElement u) :
    u ∈ Metric.sphere (0 : E) 1 :=
  hu.1

/-- Every zero-type element lies on the unit sphere. -/
theorem IsZeroTypeElement.mem_sphere {u : E} (hu : IsZeroTypeElement u) :
    u ∈ Metric.sphere (0 : E) 1 :=
  hu.1

/-- A first-type element is not a zero-type element. -/
theorem IsFirstTypeElement.not_isZeroTypeElement {u : E} (hu : IsFirstTypeElement u) :
    ¬ IsZeroTypeElement u :=
  fun h ↦ h.2 hu

/-- A zero-type element is not a first-type element. -/
theorem IsZeroTypeElement.not_isFirstTypeElement {u : E} (hu : IsZeroTypeElement u) :
    ¬ IsFirstTypeElement u :=
  hu.2

/-- Every element of the unit sphere is either of the first type or of the zero type. -/
theorem isFirstTypeElement_or_isZeroTypeElement {u : E} (hu : u ∈ Metric.sphere (0 : E) 1) :
    IsFirstTypeElement u ∨ IsZeroTypeElement u :=
  (em (IsFirstTypeElement u)).imp id fun h ↦ ⟨hu, h⟩

/-- The negation of a first-type element is again a first-type element. -/
theorem IsFirstTypeElement.neg {u : E} (hu : IsFirstTypeElement u) :
    IsFirstTypeElement (-u) := by
  rcases hu with ⟨hu_sph, a, b, hab, hseg, r, s, hr, hs, hrs, hu_eq⟩
  refine ⟨by simpa [mem_sphere_zero_iff_norm] using hu_sph, -a, -b,
    fun h ↦ hab (neg_injective h), ?_, r, s, hr, hs, hrs, ?_⟩
  · rintro _ ⟨p, q, hp, hq, hpq, rfl⟩
    have hmem := hseg ⟨p, q, hp, hq, hpq, rfl⟩
    rw [smul_neg, smul_neg, ← neg_add, mem_sphere_zero_iff_norm, norm_neg]
    exact mem_sphere_zero_iff_norm.mp hmem
  · rw [smul_neg, smul_neg, ← neg_add, hu_eq]

/-- The negation of a zero-type element is again a zero-type element. -/
theorem IsZeroTypeElement.neg {u : E} (hu : IsZeroTypeElement u) :
    IsZeroTypeElement (-u) :=
  ⟨by simpa [mem_sphere_zero_iff_norm] using hu.1, fun hneg ↦ hu.2 (by simpa using hneg.neg)⟩

private theorem ends_mem_unitSlice_of_mem_openSegment {φ : StrongDual ℝ E} {u a b : E}
    (hφ : IsNormingFunctional φ u) (hu_norm : ‖u‖ = 1) (ha_norm : ‖a‖ ≤ 1) (hb_norm : ‖b‖ ≤ 1)
    (hu_open : u ∈ openSegment ℝ a b) :
    a ∈ unitSlice φ ∧ b ∈ unitSlice φ := by
  rcases hu_open with ⟨r, s, hr, hs, hrs, hcomb⟩
  have hφa_le : φ a ≤ 1 := (hφ.apply_le_norm a).trans ha_norm
  have hφb_le : φ b ≤ 1 := (hφ.apply_le_norm b).trans hb_norm
  have hlin : r * φ a + s * φ b = 1 := by
    have h := congrArg φ hcomb
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hφ.2, hu_norm] at h
    exact h
  have hφa_eq : φ a = 1 := by nlinarith
  have hφb_eq : φ b = 1 := by nlinarith
  exact ⟨mem_unitSlice_iff.mpr ⟨le_antisymm ha_norm (hφa_eq ▸ hφ.apply_le_norm a), hφa_eq⟩,
    mem_unitSlice_iff.mpr ⟨le_antisymm hb_norm (hφb_eq ▸ hφ.apply_le_norm b), hφb_eq⟩⟩

/-- In a nontrivial real normed space, the zero-type elements of the unit sphere are precisely the
extreme points of the closed unit ball. -/
theorem isZeroTypeElement_iff_mem_extremePoints [Nontrivial E] {u : E} :
    IsZeroTypeElement u ↔ u ∈ (Metric.closedBall (0 : E) 1).extremePoints ℝ := by
  constructor
  · rintro ⟨hu_sph, hnot⟩
    have hu_norm : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu_sph
    have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu_norm]; norm_num)
    refine mem_extremePoints.mpr
      ⟨by rw [mem_closedBall_zero_iff, hu_norm], fun a ha b hb huo ↦ ?_⟩
    obtain ⟨φ, hφ⟩ := exists_normingFunctional hu_ne
    obtain ⟨ha_sl, hb_sl⟩ := ends_mem_unitSlice_of_mem_openSegment hφ hu_norm
      (mem_closedBall_zero_iff.mp ha) (mem_closedBall_zero_iff.mp hb) huo
    have hab : a = b := by
      by_contra hne
      have hseg : segment ℝ a b ⊆ Metric.sphere (0 : E) 1 := fun z hz ↦
        ((convex_unitSlice_of_norm_eq_one hφ.1).segment_subset ha_sl hb_sl hz).1
      exact hnot ⟨hu_sph, a, b, hne, hseg, huo⟩
    subst hab
    rcases huo with ⟨r, s, _, _, hrs, hcomb⟩
    have hau : a = u := by rw [← hcomb, ← add_smul, hrs, one_smul]
    exact ⟨hau, hau⟩
  · intro hu_ext
    have hu_ball : ‖u‖ ≤ 1 := mem_closedBall_zero_iff.mp (extremePoints_subset hu_ext)
    have hu_norm : ‖u‖ = 1 := by
      by_contra hne
      have hlt : ‖u‖ < 1 := lt_of_le_of_ne hu_ball hne
      obtain ⟨v, hv⟩ := exists_ne (0 : E)
      have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      let ε : ℝ := (1 - ‖u‖) / (2 * ‖v‖)
      have hε_pos : 0 < ε := div_pos (sub_pos.mpr hlt) (by positivity)
      have hεv : ε * ‖v‖ = (1 - ‖u‖) / 2 := by dsimp [ε]; field_simp [hv_pos.ne']
      have ha_ball : u + ε • v ∈ Metric.closedBall (0 : E) 1 := by
        rw [mem_closedBall_zero_iff]
        have htri := norm_add_le u (ε • v)
        rw [norm_smul, Real.norm_of_nonneg hε_pos.le, hεv] at htri
        linarith
      have hb_ball : u - ε • v ∈ Metric.closedBall (0 : E) 1 := by
        rw [mem_closedBall_zero_iff]
        have htri := norm_sub_le u (ε • v)
        rw [norm_smul, Real.norm_of_nonneg hε_pos.le, hεv] at htri
        linarith
      have hu_open : u ∈ openSegment ℝ (u + ε • v) (u - ε • v) :=
        ⟨2⁻¹, 2⁻¹, by norm_num, by norm_num, by norm_num, by module⟩
      have heq := (mem_extremePoints.mp hu_ext).2 (u + ε • v) ha_ball (u - ε • v) hb_ball hu_open
      rcases smul_eq_zero.mp (add_eq_left.mp heq.1) with hε0 | hv0
      · exact hε_pos.ne' hε0
      · exact hv hv0
    refine ⟨mem_sphere_zero_iff_norm.mpr hu_norm, ?_⟩
    rintro ⟨_, a, b, hab, hseg, hu_open⟩
    have heq := (mem_extremePoints.mp hu_ext).2 a
      (sphere_subset_closedBall (hseg (left_mem_segment ℝ a b))) b
      (sphere_subset_closedBall (hseg (right_mem_segment ℝ a b))) hu_open
    exact hab (heq.1.trans heq.2.symm)

/-- Any point in the open segment between two distinct elements of a unit-sphere slice is a
first-type element normed by that functional. -/
theorem isFirstTypeElement_of_mem_openSegment_unitSlice {φ : StrongDual ℝ E} (hφ : ‖φ‖ = 1)
    {a b u : E} (hab : a ≠ b) (ha : a ∈ unitSlice φ) (hb : b ∈ unitSlice φ)
    (hu : u ∈ openSegment ℝ a b) :
    IsFirstTypeElement u ∧ IsNormingFunctional φ u := by
  have hseg_sl : segment ℝ a b ⊆ unitSlice φ :=
    (convex_unitSlice_of_norm_eq_one hφ).segment_subset ha hb
  have hu_sl : u ∈ unitSlice φ := hseg_sl (openSegment_subset_segment ℝ a b hu)
  exact ⟨⟨hu_sl.1, a, b, hab, fun z hz ↦ (hseg_sl hz).1, hu⟩,
    ⟨hφ, (mem_unitSlice_iff.mp hu_sl).2.trans (mem_unitSlice_iff.mp hu_sl).1.symm⟩⟩

/-- If the unit-sphere slice of a unit-norm functional is a singleton `{u}`, then `u` is a
zero-type element. -/
theorem IsZeroTypeElement.of_unitSlice_eq_singleton {φ : StrongDual ℝ E} (hφ : ‖φ‖ = 1)
    {u : E} (hu : unitSlice φ = {u}) : IsZeroTypeElement u := by
  have hu_sl : u ∈ unitSlice φ := hu ▸ Set.mem_singleton u
  have hu_norm : ‖u‖ = 1 := (mem_unitSlice_iff.mp hu_sl).1
  have hφu : IsNormingFunctional φ u := ⟨hφ, (mem_unitSlice_iff.mp hu_sl).2.trans hu_norm.symm⟩
  refine ⟨hu_sl.1, ?_⟩
  rintro ⟨_, a, b, hab, hseg, hu_open⟩
  obtain ⟨ha_sl, hb_sl⟩ := ends_mem_unitSlice_of_mem_openSegment hφu hu_norm
    (mem_sphere_zero_iff_norm.mp (hseg (left_mem_segment ℝ a b))).le
    (mem_sphere_zero_iff_norm.mp (hseg (right_mem_segment ℝ a b))).le hu_open
  rw [hu, Set.mem_singleton_iff] at ha_sl hb_sl
  exact hab (ha_sl.trans hb_sl.symm)

private theorem mem_ftCone_iff_of_unitSlice_eq_singleton {φ : StrongDual ℝ E}
    {u : E} (hu : unitSlice φ = {u}) (x y : E) :
    y ∈ ftCone x φ ↔ ∃ t : ℝ, 0 ≤ t ∧ y = x - t • u := by
  have hu_sl : u ∈ unitSlice φ := hu ▸ Set.mem_singleton u
  constructor
  · intro hy
    rw [mem_ftCone_iff] at hy
    by_cases hxy : x - y = 0
    · exact ⟨0, le_rfl, by rw [zero_smul, sub_zero]; exact (sub_eq_zero.mp hxy).symm⟩
    · have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr hxy
      have hv_sl : ‖x - y‖⁻¹ • (x - y) ∈ unitSlice φ := by
        rw [mem_unitSlice_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
          inv_mul_cancel₀ hpos.ne', map_smul, smul_eq_mul, hy, inv_mul_cancel₀ hpos.ne']
        exact ⟨rfl, rfl⟩
      rw [hu, Set.mem_singleton_iff] at hv_sl
      have hsub : x - y = ‖x - y‖ • u := by rw [← hv_sl, smul_inv_smul₀ hpos.ne']
      exact ⟨‖x - y‖, hpos.le, by rw [← hsub, sub_sub_cancel]⟩
  · rintro ⟨t, ht, rfl⟩
    rw [mem_ftCone_iff, sub_sub_cancel, map_smul, smul_eq_mul, (mem_unitSlice_iff.mp hu_sl).2,
      mul_one, norm_smul, Real.norm_of_nonneg ht, (mem_unitSlice_iff.mp hu_sl).1, mul_one]

/-- Three elements `u₁, u₂, u₃` of the unit sphere form a consistent triple if they admit norming
functionals `φ₁, φ₂, φ₃` summing to `0` such that each zero-type element has singleton slice. -/
def IsConsistentTriple (u₁ u₂ u₃ : E) : Prop :=
  u₁ ∈ Metric.sphere (0 : E) 1 ∧
  u₂ ∈ Metric.sphere (0 : E) 1 ∧
  u₃ ∈ Metric.sphere (0 : E) 1 ∧
  ∃ φ₁ φ₂ φ₃ : StrongDual ℝ E,
    IsNormingFunctional φ₁ u₁ ∧
    IsNormingFunctional φ₂ u₂ ∧
    IsNormingFunctional φ₃ u₃ ∧
    (IsZeroTypeElement u₁ → unitSlice φ₁ = {u₁}) ∧
    (IsZeroTypeElement u₂ → unitSlice φ₂ = {u₂}) ∧
    (IsZeroTypeElement u₃ → unitSlice φ₃ = {u₃}) ∧
    φ₁ + φ₂ + φ₃ = 0

/-- Definitional unfolding of `IsConsistentTriple`. -/
theorem isConsistentTriple_def (u₁ u₂ u₃ : E) :
    IsConsistentTriple u₁ u₂ u₃ ↔
      u₁ ∈ Metric.sphere (0 : E) 1 ∧
      u₂ ∈ Metric.sphere (0 : E) 1 ∧
      u₃ ∈ Metric.sphere (0 : E) 1 ∧
      ∃ φ₁ φ₂ φ₃ : StrongDual ℝ E,
        IsNormingFunctional φ₁ u₁ ∧
        IsNormingFunctional φ₂ u₂ ∧
        IsNormingFunctional φ₃ u₃ ∧
        (IsZeroTypeElement u₁ → unitSlice φ₁ = {u₁}) ∧
        (IsZeroTypeElement u₂ → unitSlice φ₂ = {u₂}) ∧
        (IsZeroTypeElement u₃ → unitSlice φ₃ = {u₃}) ∧
        φ₁ + φ₂ + φ₃ = 0 :=
  Iff.rfl

private theorem ne_of_balanced_norming {u v : E} {φ₁ φ₂ φ₃ : StrongDual ℝ E}
    (hu : ‖u‖ = 1) (hφ₁ : IsNormingFunctional φ₁ u) (hφ₂ : IsNormingFunctional φ₂ v)
    (hφ₃ : ‖φ₃‖ = 1) (hsum : φ₁ + φ₂ + φ₃ = 0) : u ≠ v := by
  rintro rfl
  have h0 : (φ₁ + φ₂ + φ₃) u = 0 := by rw [hsum, zero_apply]
  simp only [add_apply, hφ₁.2, hφ₂.2, hu] at h0
  have hle : φ₃ (-u) ≤ ‖-u‖ :=
    (le_abs_self _).trans ((φ₃.le_opNorm _).trans_eq (by rw [hφ₃, one_mul]))
  rw [map_neg, norm_neg, hu] at hle
  linarith

/-- The three vectors in a consistent triple are pairwise distinct. -/
theorem IsConsistentTriple.pairwise_ne {u₁ u₂ u₃ : E} (h : IsConsistentTriple u₁ u₂ u₃) :
    u₁ ≠ u₂ ∧ u₂ ≠ u₃ ∧ u₁ ≠ u₃ := by
  rcases h with ⟨hu₁, hu₂, _, φ₁, φ₂, φ₃, hφ₁, hφ₂, hφ₃, _, _, _, hsum⟩
  refine ⟨ne_of_balanced_norming (mem_sphere_zero_iff_norm.mp hu₁) hφ₁ hφ₂ hφ₃.1 hsum,
    ne_of_balanced_norming (mem_sphere_zero_iff_norm.mp hu₂) hφ₂ hφ₃ hφ₁.1
      (by abel_nf at hsum ⊢; exact hsum),
    ne_of_balanced_norming (mem_sphere_zero_iff_norm.mp hu₁) hφ₁ hφ₃ hφ₂.1
      (by abel_nf at hsum ⊢; exact hsum)⟩

/-- Consistency of a triple is invariant under swapping the first two elements. -/
theorem IsConsistentTriple.swap₁₂ {u₁ u₂ u₃ : E} (h : IsConsistentTriple u₁ u₂ u₃) :
    IsConsistentTriple u₂ u₁ u₃ := by
  rcases h with ⟨hu₁, hu₂, hu₃, φ₁, φ₂, φ₃, hφ₁, hφ₂, hφ₃, hz₁, hz₂, hz₃, hsum⟩
  exact ⟨hu₂, hu₁, hu₃, φ₂, φ₁, φ₃, hφ₂, hφ₁, hφ₃, hz₂, hz₁, hz₃,
    by rw [add_comm φ₂ φ₁]; exact hsum⟩

/-- Consistency of a triple is invariant under swapping the last two elements. -/
theorem IsConsistentTriple.swap₂₃ {u₁ u₂ u₃ : E} (h : IsConsistentTriple u₁ u₂ u₃) :
    IsConsistentTriple u₁ u₃ u₂ := by
  rcases h with ⟨hu₁, hu₂, hu₃, φ₁, φ₂, φ₃, hφ₁, hφ₂, hφ₃, hz₁, hz₂, hz₃, hsum⟩
  exact ⟨hu₁, hu₃, hu₂, φ₁, φ₃, φ₂, hφ₁, hφ₃, hφ₂, hz₁, hz₃, hz₂,
    by rw [add_right_comm]; exact hsum⟩

/-- Consistency of a triple is invariant under cyclic permutation. -/
theorem IsConsistentTriple.cycle {u₁ u₂ u₃ : E} (h : IsConsistentTriple u₁ u₂ u₃) :
    IsConsistentTriple u₂ u₃ u₁ :=
  h.swap₁₂.swap₂₃

/-- Negating all three elements of a consistent triple yields a consistent triple. -/
theorem IsConsistentTriple.neg {u₁ u₂ u₃ : E} (h : IsConsistentTriple u₁ u₂ u₃) :
    IsConsistentTriple (-u₁) (-u₂) (-u₃) := by
  rcases h with ⟨hu₁, hu₂, hu₃, φ₁, φ₂, φ₃, hφ₁, hφ₂, hφ₃, hz₁, hz₂, hz₃, hsum⟩
  have hnorm_neg : ∀ {φ : StrongDual ℝ E} {u : E},
      IsNormingFunctional φ u → IsNormingFunctional (-φ) (-u) :=
    fun hφ ↦ ⟨by simpa using hφ.1, by simp [hφ.2]⟩
  have hslice_neg : ∀ {φ : StrongDual ℝ E} {u : E},
      unitSlice φ = {u} → unitSlice (-φ) = {-u} := fun {φ u} hsing ↦ by
    ext v
    simp only [mem_unitSlice_iff, neg_apply, Set.mem_singleton_iff]
    refine ⟨fun ⟨hv, hφv⟩ ↦ ?_, ?_⟩
    · have hneg : -v ∈ unitSlice φ := by
        rw [mem_unitSlice_iff, norm_neg, map_neg]; exact ⟨hv, by linarith⟩
      exact neg_eq_iff_eq_neg.mp (Set.mem_singleton_iff.mp (hsing ▸ hneg))
    · rintro rfl
      have hu_sl : u ∈ unitSlice φ := hsing ▸ Set.mem_singleton u
      exact ⟨by simpa using (mem_unitSlice_iff.mp hu_sl).1,
        by simp [(mem_unitSlice_iff.mp hu_sl).2]⟩
  exact ⟨by simpa [mem_sphere_zero_iff_norm] using hu₁,
    by simpa [mem_sphere_zero_iff_norm] using hu₂,
    by simpa [mem_sphere_zero_iff_norm] using hu₃,
    -φ₁, -φ₂, -φ₃, hnorm_neg hφ₁, hnorm_neg hφ₂, hnorm_neg hφ₃,
    fun h ↦ hslice_neg (hz₁ (by simpa using h.neg)),
    fun h ↦ hslice_neg (hz₂ (by simpa using h.neg)),
    fun h ↦ hslice_neg (hz₃ (by simpa using h.neg)),
    by rw [← neg_add, ← neg_add, hsum, neg_zero]⟩

end SphereClassificationAndConditions

section NonUniquenessConditions

/-- The first non-uniqueness condition: there exists a consistent triple of three first-type
elements on the unit sphere of `E`. -/
def FirstNonUniquenessCond (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  ∃ u₁ u₂ u₃ : E,
    IsFirstTypeElement u₁ ∧ IsFirstTypeElement u₂ ∧ IsFirstTypeElement u₃ ∧
      IsConsistentTriple u₁ u₂ u₃

/-- Definitional unfolding of `FirstNonUniquenessCond`. -/
theorem firstNonUniquenessCond_def (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    FirstNonUniquenessCond E ↔
      ∃ u₁ u₂ u₃ : E,
        IsFirstTypeElement u₁ ∧ IsFirstTypeElement u₂ ∧ IsFirstTypeElement u₃ ∧
          IsConsistentTriple u₁ u₂ u₃ :=
  Iff.rfl

/-- The second non-uniqueness condition: there exists a consistent triple consisting of two
first-type elements and one zero-type element on the unit sphere of `E`. -/
def SecondNonUniquenessCond (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  ∃ u₁ u₂ u₃ : E,
    IsFirstTypeElement u₁ ∧ IsFirstTypeElement u₂ ∧ IsZeroTypeElement u₃ ∧
      IsConsistentTriple u₁ u₂ u₃

/-- Definitional unfolding of `SecondNonUniquenessCond`. -/
theorem secondNonUniquenessCond_def (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    SecondNonUniquenessCond E ↔
      ∃ u₁ u₂ u₃ : E,
        IsFirstTypeElement u₁ ∧ IsFirstTypeElement u₂ ∧ IsZeroTypeElement u₃ ∧
          IsConsistentTriple u₁ u₂ u₃ :=
  Iff.rfl

/-- The third non-uniqueness condition: there exists a consistent triple consisting of one
first-type element and two opposite zero-type elements on the unit sphere of `E`. -/
def ThirdNonUniquenessCond (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  ∃ u₁ u₂ u₃ : E,
    IsFirstTypeElement u₁ ∧ IsZeroTypeElement u₂ ∧ IsZeroTypeElement u₃ ∧
      u₃ = -u₂ ∧ IsConsistentTriple u₁ u₂ u₃

/-- Definitional unfolding of `ThirdNonUniquenessCond`. -/
theorem thirdNonUniquenessCond_def (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ThirdNonUniquenessCond E ↔
      ∃ u₁ u₂ u₃ : E,
        IsFirstTypeElement u₁ ∧ IsZeroTypeElement u₂ ∧ IsZeroTypeElement u₃ ∧
          u₃ = -u₂ ∧ IsConsistentTriple u₁ u₂ u₃ :=
  Iff.rfl

end NonUniquenessConditions

section PlanarNecessaryConditions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]

/-- If the Fermat--Torricelli solution set `ftSet A` in a normed plane is a nondegenerate convex
polygon, then every supporting cone in its cone-intersection representation is a nondegenerate
angle. -/
theorem isNondegenerateAngle_of_isNondegenerateConvexPolygon_ftSet
    {A : Finset E} {p : E} (hp : p ∈ ftSet A) {φ : A → StrongDual ℝ E}
    (hnorm : ∀ x : A, IsNormingFunctional (φ x) ((x : E) - p))
    (hsum : ∑ x : A, φ x = 0)
    (hpoly : IsNondegenerateConvexPolygon (ftSet A)) :
    ∀ x : A, IsNondegenerateAngle (ftCone (x : E) (φ x)) := by
  intro x
  have hsub : ftSet A ⊆ ftCone (x : E) (φ x) :=
    (ftSet_eq_iInter_ftCone hp hnorm hsum) ▸ Set.iInter_subset _ x
  obtain ⟨y, hy⟩ := hpoly.2
  exact (isNondegenerateAngle_iff_nonempty_interior (x : E) (hnorm x).1).mpr
    ⟨y, interior_mono hsub hy⟩

/-- If `A` has odd cardinality and `ftSet A` in a normed plane is a nondegenerate segment, then at
least one supporting cone in its cone-intersection representation is a nondegenerate angle. -/
theorem exists_isNondegenerateAngle_of_isNondegenerateSegment_ftSet
    {A : Finset E} (hodd : Odd A.card) {p : E} (hp : p ∈ ftSet A)
    {φ : A → StrongDual ℝ E}
    (hnorm : ∀ x : A, IsNormingFunctional (φ x) ((x : E) - p))
    (hsum : ∑ x : A, φ x = 0)
    (hseg : IsNondegenerateSegment (ftSet A)) :
    ∃ x : A, IsNondegenerateAngle (ftCone (x : E) (φ x)) := by
  classical
  by_contra! hno
  have hlocus : ftSet A = ⋂ y : A, ftCone (y : E) (φ y) := ftSet_eq_iInter_ftCone hp hnorm hsum
  rcases hseg with ⟨a, b, hab, hft_eq⟩
  have hba_ne : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have h_on_line : ∀ x ∈ A, ∃ r : ℝ, x = a + r • (b - a) := by
    intro x hx
    let x' : A := ⟨x, hx⟩
    have hray : IsRayCone (ftCone (x' : E) (φ x')) :=
      (ftCone_dichotomy (x' : E) (hnorm x').1).resolve_right (hno x')
    have hsub : segment ℝ a b ⊆ ftCone (x' : E) (φ x') := by
      rw [← hft_eq, hlocus]; exact Set.iInter_subset _ x'
    obtain ⟨v, hv⟩ := (collinear_iff_of_mem (hsub (left_mem_segment ℝ a b))).mp hray.collinear
    obtain ⟨rb, hrb⟩ := hv b (hsub (right_mem_segment ℝ a b))
    obtain ⟨rx, hrx⟩ := hv x (self_mem_ftCone x (φ x'))
    rw [vadd_eq_add] at hrb hrx
    have hba : b - a = rb • v := by rw [hrb]; abel
    have hrb_ne : rb ≠ 0 := fun h0 ↦ hba_ne (by rw [hba, h0, zero_smul])
    refine ⟨rx / rb, ?_⟩
    rw [hrx, hba, smul_smul, div_mul_cancel₀ _ hrb_ne, add_comm]
  let coord : E → ℝ := fun x ↦ if hx : x ∈ A then (h_on_line x hx).choose else 0
  have hcoord_eq : ∀ x ∈ A, x = a + coord x • (b - a) := fun x hx ↦ by
    dsimp [coord]; split_ifs; exact (h_on_line x hx).choose_spec
  have hcoord_inj : Set.InjOn coord (A : Set E) := fun x₁ hx₁ x₂ hx₂ h_eq ↦ by
    rw [hcoord_eq x₁ hx₁, hcoord_eq x₂ hx₂, h_eq]
  let T : Finset ℝ := A.image coord
  have hT_card : T.card = A.card := Finset.card_image_of_injOn hcoord_inj
  rcases hodd with ⟨k, hk⟩
  let e : Fin (2 * k + 1) ≃o T := T.orderIsoOfFin (by rw [hT_card, hk])
  let t : Fin (2 * k + 1) → ℝ := fun i ↦ (e i : ℝ)
  have ht : StrictMono t := fun i j hij ↦ e.strictMono hij
  let f : Fin (2 * k + 1) → E := fun i ↦ a + t i • (b - a)
  have himg : Finset.univ.image f = A := by
    ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      obtain ⟨x, hxA, hcx⟩ := Finset.mem_image.mp (e i).2
      have hfy : f i = x := by dsimp [f, t]; rw [← hcx, ← hcoord_eq x hxA]
      rwa [hfy]
    · intro hyA
      have hcy : coord y ∈ T := Finset.mem_image_of_mem coord hyA
      refine ⟨e.symm ⟨coord y, hcy⟩, ?_⟩
      have hti : t (e.symm ⟨coord y, hcy⟩) = coord y :=
        congrArg Subtype.val (e.apply_symm_apply ⟨coord y, hcy⟩)
      dsimp [f]; rw [hti, ← hcoord_eq y hyA]
  have hsing_img : ftSet (Finset.univ.image f) = {f ⟨k, by omega⟩} :=
    ftSet_odd_collinear a (b - a) hba_ne t ht (fun _ ↦ rfl)
  exact (IsNondegenerateSegment.not_singleton ⟨a, b, hab, hft_eq⟩)
    ⟨f ⟨k, by omega⟩, by simpa only [himg] using hsing_img⟩

/-- Three-point specialization: if `A` has cardinality `3` and `ftSet A` in a normed plane is a
nondegenerate segment, then at least one supporting cone is a nondegenerate angle. -/
theorem exists_isNondegenerateAngle_of_isNondegenerateSegment_ftSet_card_three
    {A : Finset E} (hcard : A.card = 3) {p : E} (hp : p ∈ ftSet A)
    {φ : A → StrongDual ℝ E}
    (hnorm : ∀ x : A, IsNormingFunctional (φ x) ((x : E) - p))
    (hsum : ∑ x : A, φ x = 0)
    (hseg : IsNondegenerateSegment (ftSet A)) :
    ∃ x : A, IsNondegenerateAngle (ftCone (x : E) (φ x)) :=
  exists_isNondegenerateAngle_of_isNondegenerateSegment_ftSet ⟨1, by omega⟩ hp hnorm hsum hseg

end PlanarNecessaryConditions

section PlanarFirstTypeElements

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]

omit [Fact (Module.finrank ℝ E = 2)] in
private theorem linearIndependent_of_ne_unitSlice {φ : StrongDual ℝ E} {u₁ u₂ : E}
    (hne : u₁ ≠ u₂) (hu₁ : u₁ ∈ unitSlice φ) (hu₂ : u₂ ∈ unitSlice φ) :
    LinearIndependent ℝ ![u₁, u₂] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [Fin.sum_univ_two] at hc
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hc
  have hsum : c 0 + c 1 = 0 := by
    have h0 := congrArg φ hc
    rwa [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, map_zero,
      (mem_unitSlice_iff.mp hu₁).2, (mem_unitSlice_iff.mp hu₂).2, mul_one, mul_one] at h0
  have hc1 : c 1 = -c 0 := eq_neg_of_add_eq_zero_right hsum
  have hdiff : c 0 • (u₁ - u₂) = 0 := by
    rw [smul_sub, sub_eq_add_neg, ← neg_smul, ← hc1]
    exact hc
  have hc0 : c 0 = 0 := (smul_eq_zero.mp hdiff).resolve_right (sub_ne_zero.mpr hne)
  rw [hc0, neg_zero] at hc1
  exact Fin.forall_fin_two.mpr ⟨hc0, hc1⟩

private noncomputable def pairEquivOfLinearIndependent {u₁ u₂ : E}
    (hli : LinearIndependent ℝ ![u₁, u₂]) : (ℝ × ℝ) ≃L[ℝ] E := by
  have : FiniteDimensional ℝ E := .of_finrank_eq_succ (Fact.out : Module.finrank ℝ E = 2)
  let f : (ℝ × ℝ) →ₗ[ℝ] E :=
    { toFun := fun p ↦ p.1 • u₁ + p.2 • u₂
      map_add' := fun p q ↦ by simp only [Prod.fst_add, Prod.snd_add, add_smul]; abel
      map_smul' := fun r p ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply, smul_add,
          smul_smul] }
  have hinj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    have h0 := Fintype.linearIndependent_iff.mp hli ![p.1, p.2]
      (by rw [Fin.sum_univ_two]; exact hp)
    exact Prod.ext (h0 0) (h0 1)
  have hfinrank : Module.finrank ℝ (ℝ × ℝ) = Module.finrank ℝ E := by
    rw [Module.finrank_prod, Module.finrank_self, (Fact.out : Module.finrank ℝ E = 2)]
  exact (LinearEquiv.ofBijective f
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfinrank).mp hinj⟩
    ).toContinuousLinearEquiv

/-- In a normed plane, for any norming functional `φ` of a first-type element `u`, the unit-sphere
slice `unitSlice φ` is a nondegenerate closed segment containing `u` in its open segment. -/
theorem IsFirstTypeElement.mem_openSegment_unitSlice {u : E} (hu : IsFirstTypeElement u)
    {φ : StrongDual ℝ E} (hφ : IsNormingFunctional φ u) :
    ∃ a b : E, a ≠ b ∧ unitSlice φ = segment ℝ a b ∧ u ∈ openSegment ℝ a b := by
  rcases hu with ⟨hu_sph, a₀, b₀, hab₀, hseg₀, hu_open₀⟩
  obtain ⟨ha₀_sl, hb₀_sl⟩ := ends_mem_unitSlice_of_mem_openSegment hφ
    (mem_sphere_zero_iff_norm.mp hu_sph)
    (mem_sphere_zero_iff_norm.mp (hseg₀ (left_mem_segment ℝ a₀ b₀))).le
    (mem_sphere_zero_iff_norm.mp (hseg₀ (right_mem_segment ℝ a₀ b₀))).le hu_open₀
  rcases unitSlice_singleton_or_segment hφ.1 with
    ⟨u₀, _, hsing⟩ | ⟨a, b, hab, _, _, hseg⟩
  · rw [hsing, Set.mem_singleton_iff] at ha₀_sl hb₀_sl
    exact False.elim (hab₀ (ha₀_sl.trans hb₀_sl.symm))
  · refine ⟨a, b, hab, hseg, ?_⟩
    rw [hseg] at ha₀_sl hb₀_sl
    rcases ha₀_sl with ⟨p₀, q₀, hp₀, hq₀, hpq₀, ha₀_eq⟩
    rcases hb₀_sl with ⟨p₁, q₁, hp₁, hq₁, hpq₁, hb₀_eq⟩
    rcases hu_open₀ with ⟨r, s, hr, hs, hrs, hu_eq⟩
    have hq_ne : q₀ ≠ q₁ := fun hq ↦ hab₀ (by rw [← ha₀_eq, ← hb₀_eq, hq]; congr 2; linarith)
    have hp_ne : p₀ ≠ p₁ := fun hp ↦ hq_ne (by linarith)
    refine ⟨r * p₀ + s * p₁, r * q₀ + s * q₁,
      by rcases lt_or_gt_of_ne hp_ne with h | h <;> nlinarith,
      by rcases lt_or_gt_of_ne hq_ne with h | h <;> nlinarith,
      by linear_combination r * hpq₀ + s * hpq₁ + hrs, ?_⟩
    rw [← hu_eq, ← ha₀_eq, ← hb₀_eq]
    module

/-- In a normed plane, every first-type element admits at most one norming functional. -/
theorem IsFirstTypeElement.unique_normingFunctional {u : E} (hu : IsFirstTypeElement u)
    {φ₁ φ₂ : StrongDual ℝ E} (hφ₁ : IsNormingFunctional φ₁ u) (hφ₂ : IsNormingFunctional φ₂ u) :
    φ₁ = φ₂ := by
  rcases hu with ⟨hu_sph, a₀, b₀, hab₀, hseg₀, hu_open₀⟩
  have hu_norm : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu_sph
  have ha₀_le : ‖a₀‖ ≤ 1 := (mem_sphere_zero_iff_norm.mp (hseg₀ (left_mem_segment ℝ a₀ b₀))).le
  have hb₀_le : ‖b₀‖ ≤ 1 := (mem_sphere_zero_iff_norm.mp (hseg₀ (right_mem_segment ℝ a₀ b₀))).le
  obtain ⟨ha₁, hb₁⟩ := ends_mem_unitSlice_of_mem_openSegment hφ₁ hu_norm ha₀_le hb₀_le hu_open₀
  obtain ⟨ha₂, hb₂⟩ := ends_mem_unitSlice_of_mem_openSegment hφ₂ hu_norm ha₀_le hb₀_le hu_open₀
  let e := pairEquivOfLinearIndependent (linearIndependent_of_ne_unitSlice hab₀ ha₁ hb₁)
  ext z
  have hz : z = (e.symm z).1 • a₀ + (e.symm z).2 • b₀ := (e.apply_symm_apply z).symm
  rw [hz]
  simp only [map_add, map_smul, smul_eq_mul,
    (mem_unitSlice_iff.mp ha₁).2, (mem_unitSlice_iff.mp hb₁).2,
    (mem_unitSlice_iff.mp ha₂).2, (mem_unitSlice_iff.mp hb₂).2]

/-- In a normed plane, the supporting cone `ftCone u φ` of a first-type element `u` with norming
functional `φ` contains `0` in its interior. -/
theorem IsFirstTypeElement.zero_mem_interior_ftCone {u : E} (hu : IsFirstTypeElement u)
    {φ : StrongDual ℝ E} (hφ : IsNormingFunctional φ u) :
    (0 : E) ∈ interior (ftCone u φ) := by
  obtain ⟨a, b, hab, hseg, r, s, hr, hs, _, hu_eq⟩ := hu.mem_openSegment_unitSlice hφ
  have ha : a ∈ unitSlice φ := hseg ▸ left_mem_segment ℝ a b
  have hb : b ∈ unitSlice φ := hseg ▸ right_mem_segment ℝ a b
  let e := pairEquivOfLinearIndependent (linearIndependent_of_ne_unitSlice hab ha hb)
  let Φ : (ℝ × ℝ) ≃ₜ E := e.toHomeomorph.trans (Homeomorph.subLeft u)
  have hsub : Φ '' (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) ⊆ ftCone u φ := by
    rintro _ ⟨⟨t₁, t₂⟩, ⟨ht₁, ht₂⟩, rfl⟩
    change u - (t₁ • a + t₂ • b) ∈ ftCone u φ
    rw [mem_ftCone_iff, sub_sub_cancel]
    have hval : φ (t₁ • a + t₂ • b) = t₁ + t₂ := by
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
        (mem_unitSlice_iff.mp ha).2, (mem_unitSlice_iff.mp hb).2, mul_one, mul_one]
    have hnorm_le : ‖t₁ • a + t₂ • b‖ ≤ t₁ + t₂ := by
      have htri := norm_add_le (t₁ • a) (t₂ • b)
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (Set.mem_Ioi.mp ht₁).le,
        Real.norm_of_nonneg (Set.mem_Ioi.mp ht₂).le,
        (mem_unitSlice_iff.mp ha).1, (mem_unitSlice_iff.mp hb).1, mul_one, mul_one] at htri
      exact htri
    exact le_antisymm (hφ.apply_le_norm _) (hnorm_le.trans hval.symm.le)
  exact mem_interior.mpr ⟨_, hsub, Φ.isOpenMap _ (isOpen_Ioi.prod isOpen_Ioi),
    ⟨(r, s), ⟨hr, hs⟩, by change u - (r • a + s • b) = 0; rw [hu_eq, sub_self]⟩⟩

end PlanarFirstTypeElements

section UniquenessCriterion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]

omit [Fact (Module.finrank ℝ E = 2)] in
private theorem exists_three_points_of_consistent_witness {u₁ u₂ u₃ : E}
    (hu₁ : u₁ ∈ Metric.sphere (0 : E) 1) (hu₂ : u₂ ∈ Metric.sphere (0 : E) 1)
    (hu₃ : u₃ ∈ Metric.sphere (0 : E) 1)
    (h12 : u₁ ≠ u₂) (h23 : u₂ ≠ u₃) (h13 : u₁ ≠ u₃)
    {φ₁ φ₂ φ₃ : StrongDual ℝ E}
    (hφ₁ : IsNormingFunctional φ₁ u₁) (hφ₂ : IsNormingFunctional φ₂ u₂)
    (hφ₃ : IsNormingFunctional φ₃ u₃) (hsum : φ₁ + φ₂ + φ₃ = 0) :
    ∃ A : Finset E, A.card = 3 ∧ (0 : E) ∈ ftSet A ∧
      ftSet A = ftCone u₁ φ₁ ∩ ftCone u₂ φ₂ ∩ ftCone u₃ φ₃ := by
  classical
  let x : Fin 3 → E := ![u₁, u₂, u₃]
  let ψ : Fin 3 → StrongDual ℝ E := ![φ₁, φ₂, φ₃]
  have hx_inj : Function.Injective x := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;>
      simp [x, h12, h13, h23, h12.symm, h13.symm, h23.symm] at hij ⊢
  have hx_ne0 : ∀ i : Fin 3, (0 : E) ≠ x i := fun i hi ↦ by
    have hnorm1 : ‖x i‖ = 1 := by
      fin_cases i
      · exact mem_sphere_zero_iff_norm.mp hu₁
      · exact mem_sphere_zero_iff_norm.mp hu₂
      · exact mem_sphere_zero_iff_norm.mp hu₃
    rw [← hi, norm_zero] at hnorm1
    norm_num at hnorm1
  have hnorm_i : ∀ i : Fin 3, IsNormingFunctional (ψ i) (x i - 0) := fun i ↦ by
    rw [sub_zero]; fin_cases i <;> assumption
  have hsum_i : ∑ i : Fin 3, ψ i = 0 := by rw [Fin.sum_univ_three]; exact hsum
  let A : Finset E := Finset.univ.image x
  have h0_mem : (0 : E) ∈ ftSet A :=
    (mem_ftSet_image_iff_exists_normingFunctional hx_inj hx_ne0).mpr ⟨ψ, hnorm_i, hsum_i⟩
  refine ⟨A, by rw [Finset.card_image_of_injective _ hx_inj, Finset.card_fin], h0_mem, ?_⟩
  rw [ftSet_image_eq_iInter_ftCone hx_inj h0_mem hnorm_i hsum_i]
  ext y
  simp only [Set.mem_iInter, Set.mem_inter_iff]
  exact ⟨fun hy ↦ ⟨⟨hy 0, hy 1⟩, hy 2⟩, fun ⟨⟨h0, h1⟩, h2⟩ i ↦ by fin_cases i <;> assumption⟩

private theorem isNondegenerateSegment_of_zero_and_ray {A : Finset E} (hA_ne : A.Nonempty)
    (h0_mem : (0 : E) ∈ ftSet A) {p u : E} (hp_mem : p ∈ ftSet A) (hp_ne0 : p ≠ 0)
    {φ : StrongDual ℝ E} (hφ : ‖φ‖ = 1) (hsing : unitSlice φ = {u})
    (hsub : ftSet A ⊆ ftCone u φ) : IsNondegenerateSegment (ftSet A) := by
  have hnot_poly : ¬ IsNondegenerateConvexPolygon (ftSet A) := by
    intro hpoly
    obtain ⟨y, hy⟩ := hpoly.2
    have hang : IsNondegenerateAngle (ftCone u φ) :=
      (isNondegenerateAngle_iff_nonempty_interior u hφ).mpr ⟨y, interior_mono hsub hy⟩
    obtain ⟨a, b, hab, ha, hb⟩ := (isNondegenerateAngle_iff_exists_ne_unitSlice u hφ).mp hang
    rw [hsing, Set.mem_singleton_iff] at ha hb
    exact hab (ha.trans hb.symm)
  rcases ftSet_trichotomy hA_ne with hpoly | hseg | ⟨q, hq⟩
  · exact False.elim (hnot_poly hpoly)
  · exact hseg
  · exact False.elim (hp_ne0 ((Set.mem_singleton_iff.mp (hq ▸ hp_mem)).trans
      (Set.mem_singleton_iff.mp (hq ▸ h0_mem)).symm))

/-- Under the first non-uniqueness condition, there exists a three-point set in the normed plane
whose Fermat--Torricelli solution set is a nondegenerate convex polygon. -/
theorem exists_three_points_polygon_of_firstNonUniquenessCond
    (h : FirstNonUniquenessCond E) :
    ∃ A : Finset E, A.card = 3 ∧ IsNondegenerateConvexPolygon (ftSet A) := by
  rcases h with ⟨u₁, u₂, u₃, h₁, h₂, h₃, hcons⟩
  have ⟨h12, h23, h13⟩ := hcons.pairwise_ne
  rcases hcons with ⟨hu₁, hu₂, hu₃, φ₁, φ₂, φ₃, hφ₁, hφ₂, hφ₃, _, _, _, hsum⟩
  obtain ⟨A, hcard, _, hlocus⟩ :=
    exists_three_points_of_consistent_witness hu₁ hu₂ hu₃ h12 h23 h13 hφ₁ hφ₂ hφ₃ hsum
  have h0_int : (0 : E) ∈ interior (ftSet A) := by
    rw [hlocus, interior_inter, interior_inter]
    exact ⟨⟨h₁.zero_mem_interior_ftCone hφ₁, h₂.zero_mem_interior_ftCone hφ₂⟩,
      h₃.zero_mem_interior_ftCone hφ₃⟩
  exact ⟨A, hcard, isConvexPolygon_ftSet (Finset.card_pos.mp (by omega)), ⟨0, h0_int⟩⟩

omit [Fact (Module.finrank ℝ E = 2)] in
private theorem exists_small_smul_mem_ftCone {u : E} (hu : u ∈ Metric.sphere (0 : E) 1)
    {φ : StrongDual ℝ E} (hφ : IsNormingFunctional φ u) {S : Set E} (h0 : (0 : E) ∈ interior S) :
    ∃ ε : ℝ, 0 < ε ∧ ε • u ∈ S ∧ ε • u ∈ ftCone u φ ∧ ε • u ≠ 0 := by
  obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior 0 h0
  let ε : ℝ := min (r / 2) (1 / 2)
  have hε_pos : 0 < ε := lt_min (half_pos hr_pos) (by norm_num)
  have hε_lt_r : ε < r := (min_le_left _ _).trans_lt (half_lt_self hr_pos)
  have hε_le : ε ≤ 1 / 2 := min_le_right _ _
  have hu_norm : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
  refine ⟨ε, hε_pos, interior_subset (hball ?_), ?_, fun h0' ↦ ?_⟩
  · rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hε_pos.le, hu_norm,
      mul_one]
    exact hε_lt_r
  · rw [mem_ftCone_iff, show u - ε • u = (1 - ε) • u by rw [sub_smul, one_smul],
      map_smul, smul_eq_mul, hφ.2, norm_smul, Real.norm_of_nonneg (by linarith)]
  · have h := congrArg norm h0'
    rw [norm_smul, Real.norm_of_nonneg hε_pos.le, hu_norm, mul_one, norm_zero] at h
    exact hε_pos.ne' h

/-- Under the second non-uniqueness condition, there exists a three-point set in the normed plane
whose Fermat--Torricelli solution set is a nondegenerate segment. -/
theorem exists_three_points_segment_of_secondNonUniquenessCond
    (h : SecondNonUniquenessCond E) :
    ∃ A : Finset E, A.card = 3 ∧ IsNondegenerateSegment (ftSet A) := by
  rcases h with ⟨u₁, u₂, u₃, h₁, h₂, h₃, hcons⟩
  have ⟨h12, h23, h13⟩ := hcons.pairwise_ne
  rcases hcons with ⟨hu₁, hu₂, hu₃, φ₁, φ₂, φ₃, hφ₁, hφ₂, hφ₃, _, _, hz₃, hsum⟩
  obtain ⟨A, hcard, h0_mem, hlocus⟩ :=
    exists_three_points_of_consistent_witness hu₁ hu₂ hu₃ h12 h23 h13 hφ₁ hφ₂ hφ₃ hsum
  have h0_int : (0 : E) ∈ interior (ftCone u₁ φ₁ ∩ ftCone u₂ φ₂) := by
    rw [interior_inter]
    exact ⟨h₁.zero_mem_interior_ftCone hφ₁, h₂.zero_mem_interior_ftCone hφ₂⟩
  obtain ⟨ε, _, hp12, hp3, hp_ne0⟩ := exists_small_smul_mem_ftCone hu₃ hφ₃ h0_int
  exact ⟨A, hcard, isNondegenerateSegment_of_zero_and_ray (Finset.card_pos.mp (by omega))
    h0_mem (hlocus ▸ ⟨hp12, hp3⟩) hp_ne0 hφ₃.1 (hz₃ h₃) (hlocus ▸ Set.inter_subset_right)⟩

/-- Under the third non-uniqueness condition, there exists a three-point set in the normed plane
whose Fermat--Torricelli solution set is a nondegenerate segment. -/
theorem exists_three_points_segment_of_thirdNonUniquenessCond
    (h : ThirdNonUniquenessCond E) :
    ∃ A : Finset E, A.card = 3 ∧ IsNondegenerateSegment (ftSet A) := by
  rcases h with ⟨u₁, u₂, u₃, h₁, h₂, _, hneg, hcons⟩
  have ⟨h12, h23, h13⟩ := hcons.pairwise_ne
  rcases hcons with ⟨hu₁, hu₂, hu₃, φ₁, φ₂, φ₃, hφ₁, hφ₂, hφ₃, _, hz₂, _, hsum⟩
  obtain ⟨A, hcard, h0_mem, hlocus⟩ :=
    exists_three_points_of_consistent_witness hu₁ hu₂ hu₃ h12 h23 h13 hφ₁ hφ₂ hφ₃ hsum
  obtain ⟨ε, hε_pos, hp1, hp2, hp_ne0⟩ :=
    exists_small_smul_mem_ftCone hu₂ hφ₂ (h₁.zero_mem_interior_ftCone hφ₁)
  have hp3 : ε • u₂ ∈ ftCone u₃ φ₃ := by
    have hsub : u₃ - ε • u₂ = (1 + ε) • u₃ := by rw [hneg, add_smul, one_smul, smul_neg]; abel
    rw [mem_ftCone_iff, hsub, map_smul, smul_eq_mul, hφ₃.2, norm_smul,
      Real.norm_of_nonneg (by linarith)]
  exact ⟨A, hcard, isNondegenerateSegment_of_zero_and_ray (Finset.card_pos.mp (by omega))
    h0_mem (hlocus ▸ ⟨⟨hp1, hp2⟩, hp3⟩) hp_ne0 hφ₂.1 (hz₂ h₂)
    (hlocus ▸ Set.inter_subset_left.trans Set.inter_subset_right)⟩

private theorem exists_unit_of_cone (x : E) {ψ : StrongDual ℝ E} (hψ : ‖ψ‖ = 1) :
    ∃ u : E, u ∈ Metric.sphere (0 : E) 1 ∧ IsNormingFunctional ψ u ∧
      (IsZeroTypeElement u → unitSlice ψ = {u}) ∧
      ((IsNondegenerateAngle (ftCone x ψ) ∧ IsFirstTypeElement u) ∨
        (¬ IsNondegenerateAngle (ftCone x ψ) ∧ IsZeroTypeElement u ∧ unitSlice ψ = {u})) := by
  by_cases hang : IsNondegenerateAngle (ftCone x ψ)
  · obtain ⟨a, b, hab, ha, hb⟩ := (isNondegenerateAngle_iff_exists_ne_unitSlice x hψ).mp hang
    obtain ⟨hu_first, hnorm⟩ := isFirstTypeElement_of_mem_openSegment_unitSlice hψ hab ha hb
      ⟨2⁻¹, 2⁻¹, by norm_num, by norm_num, by norm_num, rfl⟩
    exact ⟨_, hu_first.1, hnorm, fun hz ↦ absurd hz hu_first.not_isZeroTypeElement,
      Or.inl ⟨hang, hu_first⟩⟩
  · rcases unitSlice_singleton_or_segment hψ with
      ⟨u, _, hsing⟩ | ⟨a, b, hab, _, _, hseg⟩
    · have hu_sl : u ∈ unitSlice ψ := hsing ▸ Set.mem_singleton u
      have hu_zero := IsZeroTypeElement.of_unitSlice_eq_singleton hψ hsing
      have hnorm : IsNormingFunctional ψ u :=
        ⟨hψ, (mem_unitSlice_iff.mp hu_sl).2.trans (mem_unitSlice_iff.mp hu_sl).1.symm⟩
      exact ⟨u, hu_sl.1, hnorm, fun _ ↦ hsing, Or.inr ⟨hang, hu_zero, hsing⟩⟩
    · exact False.elim (hang ((isNondegenerateAngle_iff_exists_ne_unitSlice x hψ).mpr
        ⟨a, b, hab, hseg ▸ left_mem_segment ℝ a b, hseg ▸ right_mem_segment ℝ a b⟩))

omit [Fact (Module.finrank ℝ E = 2)] in
private theorem thirdNonUniquenessCond_of_one_angle_two_rays
    {x₁ x₂ : E} {ψ₁ ψ₂ : StrongDual ℝ E} {u₀ u₁ u₂ : E}
    (hu₀ : IsFirstTypeElement u₀) (hu₁ : IsZeroTypeElement u₁) (hu₂ : IsZeroTypeElement u₂)
    (hsing₁ : unitSlice ψ₁ = {u₁}) (hsing₂ : unitSlice ψ₂ = {u₂})
    (hcons : IsConsistentTriple u₀ u₁ u₂)
    {q₁ q₂ : E} (hq₁₂ : q₁ ≠ q₂)
    (hq₁ : q₁ ∈ ftCone x₁ ψ₁ ∩ ftCone x₂ ψ₂) (hq₂ : q₂ ∈ ftCone x₁ ψ₁ ∩ ftCone x₂ ψ₂) :
    ThirdNonUniquenessCond E := by
  obtain ⟨s₁, _, hq₁_1⟩ := (mem_ftCone_iff_of_unitSlice_eq_singleton hsing₁ x₁ q₁).mp hq₁.1
  obtain ⟨s₂, _, hq₂_1⟩ := (mem_ftCone_iff_of_unitSlice_eq_singleton hsing₁ x₁ q₂).mp hq₂.1
  obtain ⟨t₁, _, hq₁_2⟩ := (mem_ftCone_iff_of_unitSlice_eq_singleton hsing₂ x₂ q₁).mp hq₁.2
  obtain ⟨t₂, _, hq₂_2⟩ := (mem_ftCone_iff_of_unitSlice_eq_singleton hsing₂ x₂ q₂).mp hq₂.2
  have hdiff1 : q₁ - q₂ = (s₂ - s₁) • u₁ := by rw [hq₁_1, hq₂_1, sub_smul]; abel
  have hdiff2 : q₁ - q₂ = (t₂ - t₁) • u₂ := by rw [hq₁_2, hq₂_2, sub_smul]; abel
  have hpar : (s₂ - s₁) • u₁ = (t₂ - t₁) • u₂ := hdiff1.symm.trans hdiff2
  have hs_ne : s₂ - s₁ ≠ 0 := fun h0 ↦ hq₁₂ (sub_eq_zero.mp (by rw [hdiff1, h0, zero_smul]))
  have habs_eq : |s₂ - s₁| = |t₂ - t₁| := by
    have h := congrArg norm hpar
    rwa [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      mem_sphere_zero_iff_norm.mp hu₁.1, mem_sphere_zero_iff_norm.mp hu₂.1, mul_one, mul_one] at h
  have hneg : u₂ = -u₁ := by
    rcases abs_eq_abs.mp habs_eq with hpos | hneg_sc
    · rw [← hpos] at hpar
      exact False.elim (hcons.pairwise_ne.2.1 (smul_right_injective E hs_ne hpar))
    · have hpar' : (s₂ - s₁) • u₁ = (s₂ - s₁) • (-u₂) := by
        rw [hpar, hneg_sc, neg_smul, smul_neg, neg_neg]
      rw [smul_right_injective E hs_ne hpar', neg_neg]
  exact ⟨u₀, u₁, u₂, hu₀, hu₁, hu₂, hneg, hcons⟩

private theorem exists_nonUniquenessCond_of_not_subsingleton_ftSet
    {A : Finset E} (hcard : A.card = 3) (hnot : ¬ (ftSet A).Subsingleton) :
    FirstNonUniquenessCond E ∨ SecondNonUniquenessCond E ∨ ThirdNonUniquenessCond E := by
  have hA_ne : A.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨p, hp, hpA⟩ := exists_mem_ftSet_sdiff hA_ne hnot
  obtain ⟨φ, hnorm, hsum⟩ := (mem_ftSet_iff_exists_normingFunctional hpA).mp hp
  have hlocus : ftSet A = ⋂ x : A, ftCone (x : E) (φ x) := ftSet_eq_iInter_ftCone hp hnorm hsum
  have h_one_ang : ∃ x : A, IsNondegenerateAngle (ftCone (x : E) (φ x)) := by
    rcases ftSet_trichotomy hA_ne with hpoly | hseg | ⟨q, hq⟩
    · obtain ⟨x, hx⟩ := hA_ne
      exact ⟨⟨x, hx⟩, isNondegenerateAngle_of_isNondegenerateConvexPolygon_ftSet
        hp hnorm hsum hpoly ⟨x, hx⟩⟩
    · exact exists_isNondegenerateAngle_of_isNondegenerateSegment_ftSet_card_three
        hcard hp hnorm hsum hseg
    · exact False.elim (hnot (hq ▸ Set.subsingleton_singleton))
  let e : Fin 3 ≃ A := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard])).symm
  let x₀ : E := (e 0 : E); let x₁ : E := (e 1 : E); let x₂ : E := (e 2 : E)
  let ψ₀ : StrongDual ℝ E := φ (e 0); let ψ₁ : StrongDual ℝ E := φ (e 1)
  let ψ₂ : StrongDual ℝ E := φ (e 2)
  have hsum3 : ψ₀ + ψ₁ + ψ₂ = 0 := by
    have hsum_e : ∑ i : Fin 3, φ (e i) = 0 := by
      rw [Fintype.sum_equiv e (fun i ↦ φ (e i)) φ (fun _ ↦ rfl)]; exact hsum
    rwa [Fin.sum_univ_three] at hsum_e
  have h_some_ang : IsNondegenerateAngle (ftCone x₀ ψ₀) ∨
      IsNondegenerateAngle (ftCone x₁ ψ₁) ∨ IsNondegenerateAngle (ftCone x₂ ψ₂) := by
    rcases h_one_ang with ⟨a, ha⟩
    have hi : e (e.symm a) = a := e.apply_symm_apply a
    generalize e.symm a = i at hi
    rw [← hi] at ha
    fin_cases i
    · exact Or.inl ha
    · exact Or.inr (Or.inl ha)
    · exact Or.inr (Or.inr ha)
  obtain ⟨q₁, hq₁, q₂, hq₂, hq₁₂⟩ := Set.not_subsingleton_iff.mp hnot
  rw [hlocus, Set.mem_iInter] at hq₁ hq₂
  obtain ⟨u₀, hu₀_sph, hψ₀, hz₀, hc₀⟩ := exists_unit_of_cone x₀ (hnorm (e 0)).1
  obtain ⟨u₁, hu₁_sph, hψ₁, hz₁, hc₁⟩ := exists_unit_of_cone x₁ (hnorm (e 1)).1
  obtain ⟨u₂, hu₂_sph, hψ₂, hz₂, hc₂⟩ := exists_unit_of_cone x₂ (hnorm (e 2)).1
  have hcons : IsConsistentTriple u₀ u₁ u₂ :=
    ⟨hu₀_sph, hu₁_sph, hu₂_sph, ψ₀, ψ₁, ψ₂, hψ₀, hψ₁, hψ₂, hz₀, hz₁, hz₂, hsum3⟩
  rcases hc₀ with ⟨_, hf₀⟩ | ⟨hno0, hz0, hs0⟩
  · rcases hc₁ with ⟨_, hf₁⟩ | ⟨_, hz1, hs1⟩
    · rcases hc₂ with ⟨_, hf₂⟩ | ⟨_, hz2, _⟩
      · exact Or.inl ⟨u₀, u₁, u₂, hf₀, hf₁, hf₂, hcons⟩
      · exact Or.inr (Or.inl ⟨u₀, u₁, u₂, hf₀, hf₁, hz2, hcons⟩)
    · rcases hc₂ with ⟨_, hf₂⟩ | ⟨_, hz2, hs2⟩
      · exact Or.inr (Or.inl ⟨u₀, u₂, u₁, hf₀, hf₂, hz1, hcons.swap₂₃⟩)
      · exact Or.inr (Or.inr (thirdNonUniquenessCond_of_one_angle_two_rays
          hf₀ hz1 hz2 hs1 hs2 hcons hq₁₂ ⟨hq₁ (e 1), hq₁ (e 2)⟩ ⟨hq₂ (e 1), hq₂ (e 2)⟩))
  · rcases hc₁ with ⟨_, hf₁⟩ | ⟨hno1, hz1, hs1⟩
    · rcases hc₂ with ⟨_, hf₂⟩ | ⟨_, hz2, hs2⟩
      · exact Or.inr (Or.inl ⟨u₁, u₂, u₀, hf₁, hf₂, hz0, hcons.cycle⟩)
      · exact Or.inr (Or.inr (thirdNonUniquenessCond_of_one_angle_two_rays
          hf₁ hz0 hz2 hs0 hs2 hcons.swap₁₂ hq₁₂ ⟨hq₁ (e 0), hq₁ (e 2)⟩ ⟨hq₂ (e 0), hq₂ (e 2)⟩))
    · rcases hc₂ with ⟨_, hf₂⟩ | ⟨hno2, _, _⟩
      · exact Or.inr (Or.inr (thirdNonUniquenessCond_of_one_angle_two_rays
          hf₂ hz0 hz1 hs0 hs1 hcons.cycle.cycle hq₁₂
          ⟨hq₁ (e 0), hq₁ (e 1)⟩ ⟨hq₂ (e 0), hq₂ (e 1)⟩))
      · exact False.elim (h_some_ang.elim hno0 fun h ↦ h.elim hno1 hno2)

/-- Uniqueness criterion for three-point sets in a normed plane (subsingleton form): every
three-point set has at most one Fermat--Torricelli point if and only if none of the three
non-uniqueness conditions holds. -/
theorem subsingleton_ftSet_three_points_iff :
    (∀ A : Finset E, A.card = 3 → (ftSet A).Subsingleton) ↔
      ¬ FirstNonUniquenessCond E ∧ ¬ SecondNonUniquenessCond E ∧ ¬ ThirdNonUniquenessCond E := by
  constructor
  · intro huniq
    refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_, fun h3 ↦ ?_⟩
    · obtain ⟨A, hcard, hpoly⟩ := exists_three_points_polygon_of_firstNonUniquenessCond h1
      exact hpoly.not_subsingleton (huniq A hcard)
    · obtain ⟨A, hcard, hseg⟩ := exists_three_points_segment_of_secondNonUniquenessCond h2
      exact hseg.not_subsingleton (huniq A hcard)
    · obtain ⟨A, hcard, hseg⟩ := exists_three_points_segment_of_thirdNonUniquenessCond h3
      exact hseg.not_subsingleton (huniq A hcard)
  · rintro ⟨h1, h2, h3⟩ A hcard
    by_contra hnot
    exact (exists_nonUniquenessCond_of_not_subsingleton_ftSet hcard hnot).elim h1
      fun h ↦ h.elim h2 h3

/-- Uniqueness criterion for three-point sets in a normed plane (unique-existence form): every
three-point set has a unique Fermat--Torricelli point if and only if none of the three
non-uniqueness conditions holds. -/
theorem unique_ftSet_three_points_iff :
    (∀ A : Finset E, A.card = 3 → ∃! p : E, p ∈ ftSet A) ↔
      ¬ FirstNonUniquenessCond E ∧ ¬ SecondNonUniquenessCond E ∧ ¬ ThirdNonUniquenessCond E := by
  have : FiniteDimensional ℝ E := .of_finrank_eq_succ (Fact.out : Module.finrank ℝ E = 2)
  rw [← subsingleton_ftSet_three_points_iff]
  refine forall_congr' fun A ↦ imp_congr_right fun hcard ↦ ?_
  obtain ⟨p₀, hp₀⟩ := nonempty_ftSet (Finset.card_pos.mp (by omega) : A.Nonempty)
  exact ⟨fun ⟨_, _, hp⟩ x hx y hy ↦ (hp x hx).trans (hp y hy).symm,
    fun hsub ↦ ⟨p₀, hp₀, fun y hy ↦ hsub hy hp₀⟩⟩

end UniquenessCriterion

end Papers.arxiv_2210_04374
