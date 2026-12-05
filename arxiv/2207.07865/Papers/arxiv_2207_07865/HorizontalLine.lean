module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Emily Frost, Dylan Helliwell, and Suki Shergill, "A new perspective on taxicab conic sections",
arXiv:2207.07865, https://arxiv.org/abs/2207.07865. Original paper copyright (c) 2022 Emily
Frost, Dylan Helliwell, and Suki Shergill, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2207_07865.AuxiliaryPoints
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.FinCases

/-!
# Section 5: Conic Sections When `ℓ` Is Horizontal

This module formalizes Section 5 of
*A new perspective on taxicab conic sections* (`arXiv:2207.07865`), covering vertices on `ρ^3`,
horizontal auxiliary points on `P^S`, ray construction of horizontal conic sections, the
characterization that every horizontal conic section is a hyperbola, and the limit realization of
horizontal vertices and auxiliary points from non-horizontal defining lines.

## Main declarations

* `horizontalVertexParam`, `horizontalVertex`, `horizontal_vertices_eq`: Theorem
  `\label{horizontalverticesthm}` (vertices `v^{3±}` on the unique active reference line `ρ^3`).
* `horizAuxPointI`, `horizAuxPointII`, `horizAuxPointI_mem_planeSliceLine`,
  `horizAuxPointII_mem_planeSliceLine`, `horizontalVertex_add_eq_horizAuxPointI_add`,
  `horizontalVertex_add_eq_horizAuxPointII_add`: horizontal auxiliary points `w^{I±}` and
  `w^{II±}` on `P^S`, their defining line intersections, and the parallelogram property.
* `horizAuxPointI_eq_horizAuxPointII_not_of_eq`, `horizAuxPointI_eq_horizAuxPointII_of_eq_neg`,
  `horizAuxPointI_pair_eq_horizAuxPointII_pair`,
  `horizAuxPointI_ne_horizAuxPointII_not_counterexample`: sharp sign repair and counterexample for
  the `|a₁| = |a₂|` remark.
* `horizActiveAuxPoint`, `taxicabCone_inter_slicingPlane_eq_horizontal`: Theorem
  `\label{auxsectionconstructionthm}` in the horizontal case.
* `coneLinearVal_horizontalVertex`, `oppositeSidesOfSlicePlane_horizontalVertices`,
  `isHyperbolaSection_of_isHorizontalLine`: Theorem `\label{horizontalconiccharacterizationthm}`
  (every horizontal conic section is a hyperbola).
* `nonhorizApprox`, `tendsto_nonhorizontalVertex_horizontalVertex`,
  `tendsto_auxPoint12_horizAuxPointI`, `tendsto_auxPoint02_horizAuxPointII`: limit realization of
  horizontal vertices and auxiliary points as `t → ∞`.

## Source correspondence

* Section 5.1: `horizontalVertexParam`, `horizontalVertex`,
  `infDist_taxicabLine_horizontal_on_refLine`, `horizontal_vertices_eq`.
* Section 5.2.1 (Horizontal auxiliary points): `horizAuxPointI`, `horizAuxPointII`,
  `horizAuxPointI_mem_planeSliceLine`, `horizAuxPointII_mem_planeSliceLine`,
  `horizAuxPointI_line_eq`, `horizAuxPointII_line_eq`,
  `horizontalVertex_add_eq_horizAuxPointI_add`, `horizontalVertex_add_eq_horizAuxPointII_add`,
  `horizAuxPointI_eq_horizAuxPointII_not_of_eq`, `horizAuxPointI_eq_horizAuxPointII_of_eq_neg`,
  `horizAuxPointI_pair_eq_horizAuxPointII_pair`,
  `horizAuxPointI_ne_horizAuxPointII_not_counterexample`.
* Section 5.2.2 (`\label{auxsectionconstructionthm}` horizontal): `horizActiveAuxPoint`,
  `taxicabCone_inter_slicingPlane_eq_horizontal`.
* Section 5.3: `coneLinearVal_horizontalVertex`,
  `oppositeSidesOfSlicePlane_horizontalVertices`, `isHyperbolaSection_of_isHorizontalLine`.
* Section 5.3.1 (Vertices and auxiliary points as limits): `nonhorizApprox`,
  `eventually_isActiveRefLine_two_nonhorizApprox`, `eventually_isFiniteVertex_two_nonhorizApprox`,
  `tendsto_nonhorizontalVertex_horizontalVertex`,
  `eventually_isActiveAuxPoint_one_two_nonhorizApprox`,
  `eventually_isActiveAuxPoint_zero_two_nonhorizApprox`, `tendsto_auxPoint12_horizAuxPointI`,
  `tendsto_auxPoint02_horizAuxPointII`, `tendsto_auxPoint12_horizActiveAuxPoint`,
  `tendsto_auxPoint02_horizActiveAuxPoint`,
  `eventually_isIntermediateLine_nonhorizApprox_of_abs_eq`,
  `eventually_active_finite_auxPoints_of_abs_eq`, `tendsto_auxPoint12_and_auxPoint02_of_abs_eq`,
  `horizontal_fig14_witness`.

## Formalization notes

* Line 1066 of `taxicab-conic-sections.tex` (`arXiv:2207.07865`) claims that if `|a₁| = |a₂|`
  then `w^{I±} = w^{II∓}`. This holds when `a₁ = a₂`, whereas when `a₁ = -a₂` the signs match
  (`w^{I±} = w^{II±}`); in general the unordered pairs `{w^{I+}, w^{I-}}` and
  `{w^{II+}, w^{II-}}` coincide. Both the counterexample and the sharp repairs are proved below.
-/

public section

namespace Papers.arxiv_2207_07865

open Metric Set Filter

private lemma fin3_eq_of {x y : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) : x = y := by
  ext m
  fin_cases m
  · exact h0
  · exact h1
  · exact h2

section HorizontalVertices

private lemma horizontal_dot_ne_zero {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (hh : IsHorizontalLine a) (hdeg : IsNondegenerateCone A a) :
    A 0 * a 0 + A 1 * a 1 ≠ 0 := by
  have h := (isNondegenerateCone_def A a).mp hdeg
  rw [hh.2, mul_zero, add_zero] at h
  exact h

private lemma horizontal_coord0_ne_zero {a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (hh : IsHorizontalLine a) (hle : |a 1| ≤ |a 0|) : a 0 ≠ 0 := by
  intro h0
  rw [h0, abs_zero] at hle
  have h1 : a 1 = 0 := abs_nonpos_iff.mp hle
  apply hh.1
  ext m
  fin_cases m
  · exact h0
  · exact h1
  · exact hh.2

private lemma horizontal_coord1_ne_zero {a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (hh : IsHorizontalLine a) (hle : |a 0| ≤ |a 1|) : a 1 ≠ 0 := by
  intro h1
  rw [h1, abs_zero] at hle
  have h0 : a 0 = 0 := abs_nonpos_iff.mp hle
  apply hh.1
  ext m
  fin_cases m
  · exact h0
  · exact h1
  · exact hh.2

private lemma horizontal_dom_zero {a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (hh : IsHorizontalLine a) (hle : |a 1| ≤ |a 0|) :
    Dominates a 0 ∨ TransitionallyDominates a 0 := by
  have hf0 : Finset.univ.erase (0 : Fin 3) = {1, 2} := by decide
  rw [dominates_def, transitionallyDominates_def, hf0, Finset.sum_pair (by decide), hh.2,
    abs_zero, add_zero]
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact Or.inl hlt
  · exact Or.inr heq.symm

private lemma horizontal_dom_one {a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (hh : IsHorizontalLine a) (hle : |a 0| ≤ |a 1|) :
    Dominates a 1 ∨ TransitionallyDominates a 1 := by
  have hf1 : Finset.univ.erase (1 : Fin 3) = {0, 2} := by decide
  rw [dominates_def, transitionallyDominates_def, hf1, Finset.sum_pair (by decide), hh.2,
    abs_zero, add_zero]
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact Or.inl hlt
  · exact Or.inr heq.symm

/-- Distance from a point `x ∈ S` to a horizontal defining line `ℓ_a` when `|a 1| ≤ |a 0|`. -/
theorem infDist_taxicabLine_horizontal_of_abs_le {a x : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (hh : IsHorizontalLine a) (hle : |a 1| ≤ |a 0|) (hx : x ∈ slicingPlane) :
    Metric.infDist x (taxicabLine a) = |x 1 - (a 1 / a 0) * x 0| + 1 := by
  have hres := infDist_taxicabLine_of_dominates_or_transitionallyDominates hh.1
    (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2) (by decide : (1 : Fin 3) ≠ 2)
    (horizontal_dom_zero hh hle) x
  rw [hres.2.2.1, hh.2, zero_div, zero_mul, sub_zero, mem_slicingPlane_iff.mp hx, abs_one]

/-- Distance from a point `x ∈ S` to a horizontal defining line `ℓ_a` when `|a 0| ≤ |a 1|`. -/
theorem infDist_taxicabLine_horizontal_of_abs_le' {a x : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (hh : IsHorizontalLine a) (hle : |a 0| ≤ |a 1|) (hx : x ∈ slicingPlane) :
    Metric.infDist x (taxicabLine a) = |x 0 - (a 0 / a 1) * x 1| + 1 := by
  have hres := infDist_taxicabLine_of_dominates_or_transitionallyDominates hh.1
    (by decide : (1 : Fin 3) ≠ 0) (by decide : (1 : Fin 3) ≠ 2) (by decide : (0 : Fin 3) ≠ 2)
    (horizontal_dom_one hh hle) x
  rw [hres.2.2.1, hh.2, zero_div, zero_mul, sub_zero, mem_slicingPlane_iff.mp hx, abs_one]

/-- Every point on the reference line `ρ^3` above a horizontal defining line `ℓ_a` has taxicab
distance `1` to `ℓ_a`. -/
theorem infDist_taxicabLine_horizontal_on_refLine {a x : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (hh : IsHorizontalLine a) (hx : x ∈ refLine a 2) :
    Metric.infDist x (taxicabLine a) = 1 := by
  have hx' := mem_refLine_two_iff.mp hx
  have hxS : x ∈ slicingPlane := mem_slicingPlane_iff.mpr hx'.2
  rcases le_total (|a 1|) (|a 0|) with hle | hle
  · have ha0 : a 0 ≠ 0 := horizontal_coord0_ne_zero hh hle
    rw [infDist_taxicabLine_horizontal_of_abs_le hh hle hxS]
    have hzero : x 1 - (a 1 / a 0) * x 0 = 0 := by
      field_simp [ha0]
      linarith [hx'.1]
    rw [hzero, abs_zero, zero_add]
  · have ha1 : a 1 ≠ 0 := horizontal_coord1_ne_zero hh hle
    rw [infDist_taxicabLine_horizontal_of_abs_le' hh hle hxS]
    have hzero : x 0 - (a 0 / a 1) * x 1 = 0 := by
      field_simp [ha1]
      linarith [hx'.1]
    rw [hzero, abs_zero, zero_add]

/-- Scalar parameter `r^± = 1 + (±(M / κ) + A₀ a₀ + A₁ a₁ + A₂) / (-(A₀ a₀ + A₁ a₁))` locating
the vertices `v^{3±}` on `ρ^3` for a horizontal defining line `ℓ_a`. -/
noncomputable def horizontalVertexParam (a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (κ : ℝ)
    (s : Bool) : ℝ :=
  1 + (signReal s * (planeMaxNorm A / κ) + A 0 * a 0 + A 1 * a 1 + A 2) /
    (-(A 0 * a 0 + A 1 * a 1))

theorem horizontalVertexParam_def (a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (κ : ℝ) (s : Bool) :
    horizontalVertexParam a A κ s =
      1 + (signReal s * (planeMaxNorm A / κ) + A 0 * a 0 + A 1 * a 1 + A 2) /
        (-(A 0 * a 0 + A 1 * a 1)) := by
  rfl

/-- Simplified quotient form `r^± = (A₂ ± M / κ) / (-(A₀ a₀ + A₁ a₁))` when `A₀ a₀ + A₁ a₁ ≠ 0`.
-/
theorem horizontalVertexParam_eq_div {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (hd : A 0 * a 0 + A 1 * a 1 ≠ 0) (κ : ℝ) (s : Bool) :
    horizontalVertexParam a A κ s =
      (A 2 + signReal s * (planeMaxNorm A / κ)) / (-(A 0 * a 0 + A 1 * a 1)) := by
  rw [horizontalVertexParam_def, one_add_div (neg_ne_zero.mpr hd)]
  congr 1
  ring

/-- Expression for `horizontalVertexParam` using `planeDelta A` when `A ∈ planeAltParamSpace`. -/
theorem horizontalVertexParam_eq_planeDelta {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (hA : A ∈ planeAltParamSpace) (κ : ℝ) (s : Bool) :
    horizontalVertexParam a A κ s =
      1 + (signReal s * (planeMaxNorm A / κ) + A 0 * a 0 + A 1 * a 1 + planeDelta A) /
        (-(A 0 * a 0 + A 1 * a 1)) := by
  rw [horizontalVertexParam_def, planeDelta_eq_of_mem_altParamSpace hA]

/-- The vertex `v^{3±} = (r^± a₀, r^± a₁, 1)` on `ρ^3` for a horizontal defining line `ℓ_a`. -/
noncomputable def horizontalVertex (a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (κ : ℝ) (s : Bool) :
    PiLp 1 (fun _ : Fin 3 ↦ ℝ) :=
  mkVec3 (horizontalVertexParam a A κ s * a 0) (horizontalVertexParam a A κ s * a 1) 1

theorem horizontalVertex_def (a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (κ : ℝ) (s : Bool) :
    horizontalVertex a A κ s =
      mkVec3 (horizontalVertexParam a A κ s * a 0) (horizontalVertexParam a A κ s * a 1) 1 := by
  rfl

@[simp]
theorem horizontalVertex_zero (a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (κ : ℝ) (s : Bool) :
    horizontalVertex a A κ s 0 = horizontalVertexParam a A κ s * a 0 := by
  rfl

@[simp]
theorem horizontalVertex_one (a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (κ : ℝ) (s : Bool) :
    horizontalVertex a A κ s 1 = horizontalVertexParam a A κ s * a 1 := by
  rfl

@[simp]
theorem horizontalVertex_two (a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (κ : ℝ) (s : Bool) :
    horizontalVertex a A κ s 2 = 1 := by
  rfl

theorem horizontalVertex_mem_slicingPlane (a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (κ : ℝ) (s : Bool) :
    horizontalVertex a A κ s ∈ slicingPlane := by
  rw [mem_slicingPlane_iff, horizontalVertex_two]

theorem horizontalVertex_mem_refLine (a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (κ : ℝ) (s : Bool) :
    horizontalVertex a A κ s ∈ refLine a 2 := by
  rw [mem_refLine_two_iff]
  refine ⟨?_, horizontalVertex_two a A κ s⟩
  simp only [horizontalVertex_zero, horizontalVertex_one]
  ring

/-- The defining linear functional of `P_A` evaluates at `v^{3±}` to `∓(M / κ)`. -/
theorem coneLinearVal_horizontalVertex {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (hh : IsHorizontalLine a) (hdeg : IsNondegenerateCone A a) (κ : ℝ) (s : Bool) :
    coneLinearVal A (horizontalVertex a A κ s) = -(signReal s) * (planeMaxNorm A / κ) := by
  have hd : A 0 * a 0 + A 1 * a 1 ≠ 0 := horizontal_dot_ne_zero hh hdeg
  rw [coneLinearVal_def, horizontalVertex_zero, horizontalVertex_one, horizontalVertex_two,
    horizontalVertexParam_eq_div hd]
  field_simp [hd]
  ring

theorem horizontalVertex_ne_opp {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (hh : IsHorizontalLine a)
    (hA : A ≠ 0) {κ : ℝ} (hκ : 0 < κ) (hdeg : IsNondegenerateCone A a) :
    horizontalVertex a A κ true ≠ horizontalVertex a A κ false := by
  intro heq
  have h1 := coneLinearVal_horizontalVertex hh hdeg κ true
  have h2 := coneLinearVal_horizontalVertex hh hdeg κ false
  rw [heq] at h1
  have hq : 0 < planeMaxNorm A / κ := div_pos ((planeMaxNorm_pos_iff A).mpr hA) hκ
  simp only [signReal_true, signReal_false] at h1 h2
  linarith

theorem horizontalVertex_mem_taxicabCone {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (hh : IsHorizontalLine a) (hA : A ≠ 0) {κ : ℝ} (hκ : 0 < κ)
    (hdeg : IsNondegenerateCone A a) (s : Bool) :
    horizontalVertex a A κ s ∈ taxicabCone a A κ := by
  have hM : 0 < planeMaxNorm A := (planeMaxNorm_pos_iff A).mpr hA
  rw [mem_taxicabCone_iff,
    infDist_taxicabLine_horizontal_on_refLine hh (horizontalVertex_mem_refLine a A κ s),
    infDist_taxicabPlane_eq_div_planeMaxNorm hA, coneLinearVal_horizontalVertex hh hdeg κ s,
    abs_mul, abs_neg, abs_signReal, one_mul, abs_of_pos (div_pos hM hκ)]
  field_simp [hM.ne', hκ.ne']

/-- Characterization of the active reference line and vertices when `ℓ_a` is horizontal: `ρ^3` is
the unique active reference line, and `C(ℓ_a, P_A, κ) ∩ ρ^3 = {v^{3+}, v^{3-}}`. -/
theorem horizontal_vertices_eq {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (hh : IsHorizontalLine a) (hA : A ≠ 0) {κ : ℝ} (hκ : 0 < κ)
    (hdeg : IsNondegenerateCone A a) :
    IsActiveRefLine a 2 ∧ ¬ IsActiveRefLine a 0 ∧ ¬ IsActiveRefLine a 1 ∧
      taxicabCone a A κ ∩ refLine a 2 =
        {horizontalVertex a A κ true, horizontalVertex a A κ false} := by
  have hd : A 0 * a 0 + A 1 * a 1 ≠ 0 := horizontal_dot_ne_zero hh hdeg
  have hM : 0 < planeMaxNorm A := (planeMaxNorm_pos_iff A).mpr hA
  refine ⟨(isActiveRefLine_of_horizontal hh 2).mpr rfl,
    fun h0 ↦ absurd ((isActiveRefLine_of_horizontal hh 0).mp h0) (by decide),
    fun h1 ↦ absurd ((isActiveRefLine_of_horizontal hh 1).mp h1) (by decide), ?_⟩
  ext x
  simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨hxcone, hxref⟩
    have hx' := mem_refLine_two_iff.mp hxref
    have hparam : ∃ r : ℝ, x = mkVec3 (r * a 0) (r * a 1) 1 := by
      rcases le_total (|a 1|) (|a 0|) with hle | hle
      · have ha0 : a 0 ≠ 0 := horizontal_coord0_ne_zero hh hle
        refine ⟨x 0 / a 0, fin3_eq_of ?_ ?_ ?_⟩
        · rw [mkVec3_zero]; field_simp [ha0]
        · rw [mkVec3_one]; field_simp [ha0]; linarith [hx'.1]
        · rw [mkVec3_two]; exact hx'.2
      · have ha1 : a 1 ≠ 0 := horizontal_coord1_ne_zero hh hle
        refine ⟨x 1 / a 1, fin3_eq_of ?_ ?_ ?_⟩
        · rw [mkVec3_zero]; field_simp [ha1]; linarith [hx'.1]
        · rw [mkVec3_one]; field_simp [ha1]
        · rw [mkVec3_two]; exact hx'.2
    obtain ⟨r, rfl⟩ := hparam
    rw [mem_taxicabCone_iff, infDist_taxicabLine_horizontal_on_refLine hh hxref,
      infDist_taxicabPlane_eq_div_planeMaxNorm hA, coneLinearVal_def] at hxcone
    simp only [mkVec3_zero, mkVec3_one, mkVec3_two, mul_one] at hxcone
    have habs : |A 0 * (r * a 0) + A 1 * (r * a 1) + A 2| = planeMaxNorm A / κ := by
      have hmul : planeMaxNorm A / κ =
          (planeMaxNorm A / κ) *
            (κ * (|A 0 * (r * a 0) + A 1 * (r * a 1) + A 2| / planeMaxNorm A)) := by
        rw [← hxcone, mul_one]
      have hsimp : (planeMaxNorm A / κ) *
            (κ * (|A 0 * (r * a 0) + A 1 * (r * a 1) + A 2| / planeMaxNorm A)) =
          |A 0 * (r * a 0) + A 1 * (r * a 1) + A 2| := by
        field_simp [hM.ne', hκ.ne']
      linarith
    rcases eq_or_eq_neg_of_abs_eq habs with hpos | hneg
    · right
      have hr : r = horizontalVertexParam a A κ false := by
        rw [horizontalVertexParam_eq_div hd, signReal_false, eq_div_iff (neg_ne_zero.mpr hd)]
        linarith
      rw [hr, horizontalVertex_def]
    · left
      have hr : r = horizontalVertexParam a A κ true := by
        rw [horizontalVertexParam_eq_div hd, signReal_true, eq_div_iff (neg_ne_zero.mpr hd)]
        linarith
      rw [hr, horizontalVertex_def]
  · rintro (rfl | rfl)
    · exact ⟨horizontalVertex_mem_taxicabCone hh hA hκ hdeg true,
        horizontalVertex_mem_refLine a A κ true⟩
    · exact ⟨horizontalVertex_mem_taxicabCone hh hA hκ hdeg false,
        horizontalVertex_mem_refLine a A κ false⟩

end HorizontalVertices

section HorizontalAuxPoints

/-- Auxiliary point `w^{I±}` on `P^S` active when `|a 0| ≥ |a 1|` for a horizontal defining line.
-/
noncomputable def horizAuxPointI (a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (s : Bool) :
    PiLp 1 (fun _ : Fin 3 ↦ ℝ) :=
  mkVec3 ((signReal s * A 1 * a 0 - A 2 * a 0) / (A 0 * a 0 + A 1 * a 1))
    (-(signReal s * A 0 * a 0 + A 2 * a 1) / (A 0 * a 0 + A 1 * a 1)) 1

theorem horizAuxPointI_def (a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (s : Bool) :
    horizAuxPointI a A s =
      mkVec3 ((signReal s * A 1 * a 0 - A 2 * a 0) / (A 0 * a 0 + A 1 * a 1))
        (-(signReal s * A 0 * a 0 + A 2 * a 1) / (A 0 * a 0 + A 1 * a 1)) 1 := by
  rfl

@[simp]
theorem horizAuxPointI_zero (a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (s : Bool) :
    horizAuxPointI a A s 0 =
      (signReal s * A 1 * a 0 - A 2 * a 0) / (A 0 * a 0 + A 1 * a 1) := by
  rfl

@[simp]
theorem horizAuxPointI_one (a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (s : Bool) :
    horizAuxPointI a A s 1 =
      -(signReal s * A 0 * a 0 + A 2 * a 1) / (A 0 * a 0 + A 1 * a 1) := by
  rfl

@[simp]
theorem horizAuxPointI_two (a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (s : Bool) :
    horizAuxPointI a A s 2 = 1 := by
  rfl

theorem horizAuxPointI_eq_planeDelta {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (hA : A ∈ planeAltParamSpace) (s : Bool) :
    horizAuxPointI a A s =
      mkVec3 ((signReal s * A 1 * a 0 - planeDelta A * a 0) / (A 0 * a 0 + A 1 * a 1))
        (-(signReal s * A 0 * a 0 + planeDelta A * a 1) / (A 0 * a 0 + A 1 * a 1)) 1 := by
  rw [horizAuxPointI_def, planeDelta_eq_of_mem_altParamSpace hA]

/-- Auxiliary point `w^{II±}` on `P^S` active when `|a 1| ≥ |a 0|` for a horizontal defining line.
-/
noncomputable def horizAuxPointII (a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (s : Bool) :
    PiLp 1 (fun _ : Fin 3 ↦ ℝ) :=
  mkVec3 (-(signReal s * A 1 * a 1 + A 2 * a 0) / (A 0 * a 0 + A 1 * a 1))
    ((signReal s * A 0 * a 1 - A 2 * a 1) / (A 0 * a 0 + A 1 * a 1)) 1

theorem horizAuxPointII_def (a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (s : Bool) :
    horizAuxPointII a A s =
      mkVec3 (-(signReal s * A 1 * a 1 + A 2 * a 0) / (A 0 * a 0 + A 1 * a 1))
        ((signReal s * A 0 * a 1 - A 2 * a 1) / (A 0 * a 0 + A 1 * a 1)) 1 := by
  rfl

@[simp]
theorem horizAuxPointII_zero (a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (s : Bool) :
    horizAuxPointII a A s 0 =
      -(signReal s * A 1 * a 1 + A 2 * a 0) / (A 0 * a 0 + A 1 * a 1) := by
  rfl

@[simp]
theorem horizAuxPointII_one (a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (s : Bool) :
    horizAuxPointII a A s 1 =
      (signReal s * A 0 * a 1 - A 2 * a 1) / (A 0 * a 0 + A 1 * a 1) := by
  rfl

@[simp]
theorem horizAuxPointII_two (a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (s : Bool) :
    horizAuxPointII a A s 2 = 1 := by
  rfl

theorem horizAuxPointII_eq_planeDelta {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (hA : A ∈ planeAltParamSpace) (s : Bool) :
    horizAuxPointII a A s =
      mkVec3 (-(signReal s * A 1 * a 1 + planeDelta A * a 0) / (A 0 * a 0 + A 1 * a 1))
        ((signReal s * A 0 * a 1 - planeDelta A * a 1) / (A 0 * a 0 + A 1 * a 1)) 1 := by
  rw [horizAuxPointII_def, planeDelta_eq_of_mem_altParamSpace hA]

theorem coneLinearVal_horizAuxPointI {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (hd : A 0 * a 0 + A 1 * a 1 ≠ 0) (s : Bool) :
    coneLinearVal A (horizAuxPointI a A s) = 0 := by
  rw [coneLinearVal_def, horizAuxPointI_zero, horizAuxPointI_one, horizAuxPointI_two]
  field_simp [hd]
  ring

theorem coneLinearVal_horizAuxPointII {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (hd : A 0 * a 0 + A 1 * a 1 ≠ 0) (s : Bool) :
    coneLinearVal A (horizAuxPointII a A s) = 0 := by
  rw [coneLinearVal_def, horizAuxPointII_zero, horizAuxPointII_one, horizAuxPointII_two]
  field_simp [hd]
  ring

theorem horizAuxPointI_mem_planeSliceLine {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (hd : A 0 * a 0 + A 1 * a 1 ≠ 0) (s : Bool) :
    horizAuxPointI a A s ∈ planeSliceLine A :=
  (coneLinearVal_eq_zero_iff_mem_planeSliceLine
    (mem_slicingPlane_iff.mpr (horizAuxPointI_two a A s))).mp
    (coneLinearVal_horizAuxPointI hd s)

theorem horizAuxPointII_mem_planeSliceLine {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (hd : A 0 * a 0 + A 1 * a 1 ≠ 0) (s : Bool) :
    horizAuxPointII a A s ∈ planeSliceLine A :=
  (coneLinearVal_eq_zero_iff_mem_planeSliceLine
    (mem_slicingPlane_iff.mpr (horizAuxPointII_two a A s))).mp
    (coneLinearVal_horizAuxPointII hd s)

theorem horizAuxPointI_affine_val {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (ha0 : a 0 ≠ 0) (hd : A 0 * a 0 + A 1 * a 1 ≠ 0) (s : Bool) :
    horizAuxPointI a A s 1 - (a 1 / a 0) * horizAuxPointI a A s 0 = -signReal s := by
  rw [horizAuxPointI_zero, horizAuxPointI_one]
  have hterm : a 1 / a 0 * ((signReal s * A 1 * a 0 - A 2 * a 0) / (A 0 * a 0 + A 1 * a 1)) =
      (a 1 * (signReal s * A 1 - A 2)) / (A 0 * a 0 + A 1 * a 1) := by
    rw [show signReal s * A 1 * a 0 - A 2 * a 0 = a 0 * (signReal s * A 1 - A 2) by ring,
      ← mul_div_mul_comm, mul_left_comm (a 1), mul_div_mul_left _ _ ha0]
  rw [hterm, ← sub_div, div_eq_iff hd]
  ring

theorem horizAuxPointI_line_eq {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (ha0 : a 0 ≠ 0) (hd : A 0 * a 0 + A 1 * a 1 ≠ 0) (s : Bool) :
    signReal s * (horizAuxPointI a A s 1 - (a 1 / a 0) * horizAuxPointI a A s 0) + 1 = 0 := by
  rw [horizAuxPointI_affine_val ha0 hd s, mul_neg, signReal_mul_self, neg_add_cancel]

theorem horizAuxPointII_affine_val {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (ha1 : a 1 ≠ 0) (hd : A 0 * a 0 + A 1 * a 1 ≠ 0) (s : Bool) :
    horizAuxPointII a A s 0 - (a 0 / a 1) * horizAuxPointII a A s 1 = -signReal s := by
  rw [horizAuxPointII_zero, horizAuxPointII_one]
  have hterm : a 0 / a 1 * ((signReal s * A 0 * a 1 - A 2 * a 1) / (A 0 * a 0 + A 1 * a 1)) =
      (a 0 * (signReal s * A 0 - A 2)) / (A 0 * a 0 + A 1 * a 1) := by
    rw [show signReal s * A 0 * a 1 - A 2 * a 1 = a 1 * (signReal s * A 0 - A 2) by ring,
      ← mul_div_mul_comm, mul_left_comm (a 0), mul_div_mul_left _ _ ha1]
  rw [hterm, ← sub_div, div_eq_iff hd]
  ring

theorem horizAuxPointII_line_eq {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (ha1 : a 1 ≠ 0) (hd : A 0 * a 0 + A 1 * a 1 ≠ 0) (s : Bool) :
    signReal s * (horizAuxPointII a A s 0 - (a 0 / a 1) * horizAuxPointII a A s 1) + 1 = 0 := by
  rw [horizAuxPointII_affine_val ha1 hd s, mul_neg, signReal_mul_self, neg_add_cancel]

/-- Uniqueness of `w^{I s}` as the intersection of `P^S` and
`signReal s * (x 1 - (a 1 / a 0) * x 0) + 1 = 0`. -/
theorem eq_horizAuxPointI_of_mem_planeSliceLine_and_line {a A x : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (ha0 : a 0 ≠ 0) (hd : A 0 * a 0 + A 1 * a 1 ≠ 0) (s : Bool)
    (hxP : x ∈ planeSliceLine A)
    (hxL : signReal s * (x 1 - (a 1 / a 0) * x 0) + 1 = 0) :
    x = horizAuxPointI a A s := by
  have hx01 : x 1 - (a 1 / a 0) * x 0 = -signReal s := by
    cases s <;> simp only [signReal_true, signReal_false] at hxL ⊢ <;> linarith
  have hxA : A 0 * x 0 + A 1 * x 1 + A 2 = 0 := by
    have h := (mem_planeSliceLine_iff.mp hxP).1
    rwa [(mem_planeSliceLine_iff.mp hxP).2, mul_one] at h
  have hlin : a 0 * x 1 - a 1 * x 0 = -signReal s * a 0 := by
    have h := congrArg (fun t ↦ a 0 * t) hx01
    field_simp [ha0] at h
    linarith
  have hx0 : x 0 = (signReal s * A 1 * a 0 - A 2 * a 0) / (A 0 * a 0 + A 1 * a 1) := by
    rw [eq_div_iff hd]
    linear_combination a 0 * hxA - A 1 * hlin
  have hx1 : x 1 = -(signReal s * A 0 * a 0 + A 2 * a 1) / (A 0 * a 0 + A 1 * a 1) := by
    rw [eq_div_iff hd]
    linear_combination a 1 * hxA + A 0 * hlin
  exact fin3_eq_of hx0 hx1 (mem_planeSliceLine_iff.mp hxP).2

/-- Uniqueness of `w^{II s}` as the intersection of `P^S` and
`signReal s * (x 0 - (a 0 / a 1) * x 1) + 1 = 0`. -/
theorem eq_horizAuxPointII_of_mem_planeSliceLine_and_line {a A x : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (ha1 : a 1 ≠ 0) (hd : A 0 * a 0 + A 1 * a 1 ≠ 0) (s : Bool)
    (hxP : x ∈ planeSliceLine A)
    (hxL : signReal s * (x 0 - (a 0 / a 1) * x 1) + 1 = 0) :
    x = horizAuxPointII a A s := by
  have hx10 : x 0 - (a 0 / a 1) * x 1 = -signReal s := by
    cases s <;> simp only [signReal_true, signReal_false] at hxL ⊢ <;> linarith
  have hxA : A 0 * x 0 + A 1 * x 1 + A 2 = 0 := by
    have h := (mem_planeSliceLine_iff.mp hxP).1
    rwa [(mem_planeSliceLine_iff.mp hxP).2, mul_one] at h
  have hlin : a 1 * x 0 - a 0 * x 1 = -signReal s * a 1 := by
    have h := congrArg (fun t ↦ a 1 * t) hx10
    field_simp [ha1] at h
    linarith
  have hx0 : x 0 = -(signReal s * A 1 * a 1 + A 2 * a 0) / (A 0 * a 0 + A 1 * a 1) := by
    rw [eq_div_iff hd]
    linear_combination a 0 * hxA + A 1 * hlin
  have hx1 : x 1 = (signReal s * A 0 * a 1 - A 2 * a 1) / (A 0 * a 0 + A 1 * a 1) := by
    rw [eq_div_iff hd]
    linear_combination a 1 * hxA - A 0 * hlin
  exact fin3_eq_of hx0 hx1 (mem_planeSliceLine_iff.mp hxP).2

/-- Parallelogram midpoint identity: `{v^{3+}, v^{3-}, w^{I+}, w^{I-}}` form a parallelogram. -/
theorem horizontalVertex_add_eq_horizAuxPointI_add {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (hd : A 0 * a 0 + A 1 * a 1 ≠ 0) (κ : ℝ) :
    horizontalVertex a A κ true + horizontalVertex a A κ false =
      horizAuxPointI a A true + horizAuxPointI a A false := by
  refine fin3_eq_of ?_ ?_ (by simp)
  · simp only [PiLp.add_apply, horizontalVertex_zero, horizAuxPointI_zero,
      horizontalVertexParam_eq_div hd, signReal_true, signReal_false, div_neg]
    ring
  · simp only [PiLp.add_apply, horizontalVertex_one, horizAuxPointI_one,
      horizontalVertexParam_eq_div hd, signReal_true, signReal_false, div_neg]
    ring

/-- Opposite edge vectors of the parallelogram `{v^{3+}, v^{3-}, w^{I+}, w^{I-}}` are equal. -/
theorem horizontalVertex_sub_horizAuxPointI_eq {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (hd : A 0 * a 0 + A 1 * a 1 ≠ 0) (κ : ℝ) (s : Bool) :
    horizontalVertex a A κ true - horizAuxPointI a A s =
      horizAuxPointI a A (!s) - horizontalVertex a A κ false := by
  have h := horizontalVertex_add_eq_horizAuxPointI_add hd κ
  cases s
  · rw [Bool.not_false]
    exact sub_eq_sub_iff_add_eq_add.mpr h
  · rw [Bool.not_true]
    exact sub_eq_sub_iff_add_eq_add.mpr (h.trans (add_comm _ _))

/-- Parallelogram midpoint identity: `{v^{3+}, v^{3-}, w^{II+}, w^{II-}}` form a parallelogram. -/
theorem horizontalVertex_add_eq_horizAuxPointII_add {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (hd : A 0 * a 0 + A 1 * a 1 ≠ 0) (κ : ℝ) :
    horizontalVertex a A κ true + horizontalVertex a A κ false =
      horizAuxPointII a A true + horizAuxPointII a A false := by
  refine fin3_eq_of ?_ ?_ (by simp)
  · simp only [PiLp.add_apply, horizontalVertex_zero, horizAuxPointII_zero,
      horizontalVertexParam_eq_div hd, signReal_true, signReal_false, div_neg]
    ring
  · simp only [PiLp.add_apply, horizontalVertex_one, horizAuxPointII_one,
      horizontalVertexParam_eq_div hd, signReal_true, signReal_false, div_neg]
    ring

/-- Opposite edge vectors of the parallelogram `{v^{3+}, v^{3-}, w^{II+}, w^{II-}}` are equal. -/
theorem horizontalVertex_sub_horizAuxPointII_eq {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (hd : A 0 * a 0 + A 1 * a 1 ≠ 0) (κ : ℝ) (s : Bool) :
    horizontalVertex a A κ true - horizAuxPointII a A s =
      horizAuxPointII a A (!s) - horizontalVertex a A κ false := by
  have h := horizontalVertex_add_eq_horizAuxPointII_add hd κ
  cases s
  · rw [Bool.not_false]
    exact sub_eq_sub_iff_add_eq_add.mpr h
  · rw [Bool.not_true]
    exact sub_eq_sub_iff_add_eq_add.mpr (h.trans (add_comm _ _))

/-- Sharp sign relation when `a 0 = a 1`: `w^{I s} = w^{II (!s)}`. -/
theorem horizAuxPointI_eq_horizAuxPointII_not_of_eq {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (h01 : a 0 = a 1) (s : Bool) :
    horizAuxPointI a A s = horizAuxPointII a A (!s) := by
  refine fin3_eq_of ?_ ?_ rfl
  · simp only [horizAuxPointI_zero, horizAuxPointII_zero, signReal_not, h01]
    ring
  · simp only [horizAuxPointI_one, horizAuxPointII_one, signReal_not, h01]
    ring

/-- Sharp sign relation when `a 0 = -a 1`: `w^{I s} = w^{II s}`. -/
theorem horizAuxPointI_eq_horizAuxPointII_of_eq_neg {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (h01 : a 0 = -a 1) (s : Bool) :
    horizAuxPointI a A s = horizAuxPointII a A s := by
  refine fin3_eq_of ?_ ?_ rfl
  · simp only [horizAuxPointI_zero, horizAuxPointII_zero, h01]
    ring
  · simp only [horizAuxPointI_one, horizAuxPointII_one, h01]
    ring

/-- When `|a 0| = |a 1|`, the unordered pairs `{w^{I+}, w^{I-}}` and `{w^{II+}, w^{II-}}`
coincide. -/
theorem horizAuxPointI_pair_eq_horizAuxPointII_pair {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (habs : |a 0| = |a 1|) :
    ({horizAuxPointI a A true, horizAuxPointI a A false} :
      Set (PiLp 1 (fun _ : Fin 3 ↦ ℝ))) =
      {horizAuxPointII a A true, horizAuxPointII a A false} := by
  rcases abs_eq_abs.mp habs with hpos | hneg
  · rw [horizAuxPointI_eq_horizAuxPointII_not_of_eq hpos true,
      horizAuxPointI_eq_horizAuxPointII_not_of_eq hpos false, Bool.not_true, Bool.not_false,
      Set.pair_comm]
  · rw [horizAuxPointI_eq_horizAuxPointII_of_eq_neg hneg true,
      horizAuxPointI_eq_horizAuxPointII_of_eq_neg hneg false]

/-- Counterexample showing that `|a 0| = |a 1|` does not imply `w^{I+} = w^{II-}` under all
standing nondegeneracy and parameter-space hypotheses (`a = (1, -1, 0)`, `A = (1, 0, 1)`, `κ = 1`).
-/
theorem horizAuxPointI_ne_horizAuxPointII_not_counterexample :
    let a := mkVec3 1 (-1) 0
    let A := mkVec3 1 0 1
    let κ : ℝ := 1
    IsHorizontalLine a ∧ A ∈ planeAltParamSpace ∧ A ≠ 0 ∧ 0 < κ ∧
      IsNondegenerateCone A a ∧ |a 0| = |a 1| ∧
      horizAuxPointI a A true ≠ horizAuxPointII a A false := by
  dsimp only
  refine ⟨⟨?_, rfl⟩, Or.inl rfl, ?_, zero_lt_one, ?_, ?_, ?_⟩
  · intro hz
    have h0 := congrArg (· 0) hz
    simp at h0
  · intro hz
    have h0 := congrArg (· 0) hz
    simp at h0
  · rw [isNondegenerateCone_def]
    norm_num
  · norm_num
  · intro heq
    have h1 := congrArg (· 1) heq
    simp only [horizAuxPointI_one, horizAuxPointII_one, mkVec3_zero, mkVec3_one, mkVec3_two,
      signReal_true, signReal_false] at h1
    norm_num at h1

/-- Universal negation of the literal sign claim `|a 0| = |a 1| → w^{I+} = w^{II-}` under all
standing hypotheses. -/
theorem not_forall_horizAuxPointI_eq_horizAuxPointII_not :
    ¬ ∀ (a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (κ : ℝ),
      IsHorizontalLine a → A ∈ planeAltParamSpace → A ≠ 0 → 0 < κ →
      IsNondegenerateCone A a → |a 0| = |a 1| →
      horizAuxPointI a A true = horizAuxPointII a A false := by
  intro hall
  obtain ⟨hh, hAalt, hA, hκ, hdeg, habs, hne⟩ :=
    horizAuxPointI_ne_horizAuxPointII_not_counterexample
  exact hne (hall (mkVec3 1 (-1) 0) (mkVec3 1 0 1) 1 hh hAalt hA hκ hdeg habs)

end HorizontalAuxPoints

section HorizontalSectionConstruction

/-- The active auxiliary point on `P^S` for a horizontal defining line `ℓ_a`, selecting
`horizAuxPointI` when `|a 1| ≤ |a 0|` and `horizAuxPointII` otherwise. -/
noncomputable def horizActiveAuxPoint (a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (t : Bool) :
    PiLp 1 (fun _ : Fin 3 ↦ ℝ) :=
  if |a 1| ≤ |a 0| then horizAuxPointI a A t else horizAuxPointII a A t

theorem horizActiveAuxPoint_def (a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (t : Bool) :
    horizActiveAuxPoint a A t =
      if |a 1| ≤ |a 0| then horizAuxPointI a A t else horizAuxPointII a A t := by
  rfl

theorem horizActiveAuxPoint_eq_I {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (hle : |a 1| ≤ |a 0|)
    (t : Bool) : horizActiveAuxPoint a A t = horizAuxPointI a A t := by
  rw [horizActiveAuxPoint_def]
  exact ite_eq_left_iff.mpr (fun h ↦ absurd hle h)

theorem horizActiveAuxPoint_eq_II {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (hlt : |a 0| < |a 1|)
    (t : Bool) : horizActiveAuxPoint a A t = horizAuxPointII a A t := by
  rw [horizActiveAuxPoint_def]
  exact ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hlt))

theorem horizActiveAuxPoint_mem_planeSliceLine {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (hh : IsHorizontalLine a) (hdeg : IsNondegenerateCone A a) (t : Bool) :
    horizActiveAuxPoint a A t ∈ planeSliceLine A := by
  have hd := horizontal_dot_ne_zero hh hdeg
  rw [horizActiveAuxPoint_def]
  split_ifs
  · exact horizAuxPointI_mem_planeSliceLine hd t
  · exact horizAuxPointII_mem_planeSliceLine hd t

theorem coneLinearVal_horizActiveAuxPoint {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (hh : IsHorizontalLine a) (hdeg : IsNondegenerateCone A a) (t : Bool) :
    coneLinearVal A (horizActiveAuxPoint a A t) = 0 := by
  have hd := horizontal_dot_ne_zero hh hdeg
  rw [horizActiveAuxPoint_def]
  split_ifs
  · exact coneLinearVal_horizAuxPointI hd t
  · exact coneLinearVal_horizAuxPointII hd t

theorem horizActiveAuxPoint_notMem_taxicabCone {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (hh : IsHorizontalLine a) (hA : A ≠ 0) {κ : ℝ} (hdeg : IsNondegenerateCone A a) (t : Bool) :
    horizActiveAuxPoint a A t ∉ taxicabCone a A κ := by
  intro hmem
  rw [mem_taxicabCone_iff, infDist_taxicabPlane_eq_div_planeMaxNorm hA,
    coneLinearVal_horizActiveAuxPoint hh hdeg t, abs_zero, zero_div, mul_zero] at hmem
  have hS : horizActiveAuxPoint a A t ∈ slicingPlane :=
    (horizActiveAuxPoint_mem_planeSliceLine hh hdeg t).2
  rcases le_total (|a 1|) (|a 0|) with hle | hle
  · rw [infDist_taxicabLine_horizontal_of_abs_le hh hle hS] at hmem
    linarith [abs_nonneg (horizActiveAuxPoint a A t 1 -
      a 1 / a 0 * horizActiveAuxPoint a A t 0)]
  · rw [infDist_taxicabLine_horizontal_of_abs_le' hh hle hS] at hmem
    linarith [abs_nonneg (horizActiveAuxPoint a A t 0 -
      a 0 / a 1 * horizActiveAuxPoint a A t 1)]

theorem horizontalVertex_sub_horizActiveAuxPoint_ne_zero {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (hh : IsHorizontalLine a) (hA : A ≠ 0) {κ : ℝ} (hκ : 0 < κ)
    (hdeg : IsNondegenerateCone A a) (s t : Bool) :
    horizontalVertex a A κ s - horizActiveAuxPoint a A t ≠ 0 := by
  intro hz
  have heq : horizontalVertex a A κ s = horizActiveAuxPoint a A t := sub_eq_zero.mp hz
  have h1 := coneLinearVal_horizontalVertex hh hdeg κ s
  rw [heq, coneLinearVal_horizActiveAuxPoint hh hdeg t] at h1
  have hM : 0 < planeMaxNorm A := (planeMaxNorm_pos_iff A).mpr hA
  have hne : -(signReal s) * (planeMaxNorm A / κ) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr (signReal_ne_zero s)) (div_pos hM hκ).ne'
  exact hne h1.symm

private lemma horizontal_section_eq_biUnion_aux {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (hA : A ≠ 0) {κ : ℝ} (hκ : 0 < κ)
    (c₀ c₁ : ℝ) (hdet : A 0 * c₁ - A 1 * c₀ ≠ 0)
    (v w : Bool → PiLp 1 (fun _ : Fin 3 ↦ ℝ))
    (hdist : ∀ x ∈ slicingPlane, Metric.infDist x (taxicabLine a) = |c₀ * x 0 + c₁ * x 1| + 1)
    (hvS : ∀ s, v s ∈ slicingPlane)
    (hvφ : ∀ s, c₀ * v s 0 + c₁ * v s 1 = 0)
    (hvψ : ∀ s, coneLinearVal A (v s) = -(signReal s) * (planeMaxNorm A / κ))
    (hwS : ∀ t, w t ∈ slicingPlane)
    (hwφ : ∀ t, c₀ * w t 0 + c₁ * w t 1 = -signReal t)
    (hwψ : ∀ t, coneLinearVal A (w t) = 0) :
    taxicabCone a A κ ∩ slicingPlane =
      ⋃ s : Bool, ⋃ t : Bool, closedRay (v s) (v s - w t) := by
  have hM : 0 < planeMaxNorm A := (planeMaxNorm_pos_iff A).mpr hA
  have hq : 0 < planeMaxNorm A / κ := div_pos hM hκ
  have hrayS : ∀ s t (u : ℝ), v s + u • (v s - w t) ∈ slicingPlane := by
    intro s t u
    rw [mem_slicingPlane_iff]
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
      mem_slicingPlane_iff.mp (hvS s), mem_slicingPlane_iff.mp (hwS t)]
    ring
  have hrayφ : ∀ s t (u : ℝ),
      c₀ * (v s + u • (v s - w t)) 0 + c₁ * (v s + u • (v s - w t)) 1 = u * signReal t := by
    intro s t u
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    linear_combination (1 + u) * hvφ s - u * hwφ t
  have hrayψ : ∀ s t (u : ℝ),
      coneLinearVal A (v s + u • (v s - w t)) =
        (1 + u) * (-(signReal s) * (planeMaxNorm A / κ)) := by
    intro s t u
    rw [coneLinearVal_add, coneLinearVal_smul, show v s - w t = v s + (-1 : ℝ) • w t by module,
      coneLinearVal_add, coneLinearVal_smul, hvψ s, hwψ t]
    ring
  have hinj : ∀ x y : PiLp 1 (fun _ : Fin 3 ↦ ℝ),
      x ∈ slicingPlane → y ∈ slicingPlane →
      c₀ * x 0 + c₁ * x 1 = c₀ * y 0 + c₁ * y 1 →
      coneLinearVal A x = coneLinearVal A y → x = y := by
    intro x y hxS hyS hφ hψ
    rw [coneLinearVal_def, coneLinearVal_def, mem_slicingPlane_iff.mp hxS,
      mem_slicingPlane_iff.mp hyS] at hψ
    have h0 : (A 0 * c₁ - A 1 * c₀) * (x 0 - y 0) = 0 := by
      linear_combination c₁ * hψ - A 1 * hφ
    have h1 : (A 0 * c₁ - A 1 * c₀) * (x 1 - y 1) = 0 := by
      linear_combination A 0 * hφ - c₀ * hψ
    refine fin3_eq_of ?_ ?_ ?_
    · exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hdet)
    · exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hdet)
    · rw [mem_slicingPlane_iff.mp hxS, mem_slicingPlane_iff.mp hyS]
  ext x
  simp only [mem_inter_iff, mem_iUnion, mem_closedRay_iff]
  constructor
  · rintro ⟨hxcone, hxS⟩
    rw [mem_taxicabCone_iff, hdist x hxS, infDist_taxicabPlane_eq_div_planeMaxNorm hA] at hxcone
    have habs : |coneLinearVal A x| = (planeMaxNorm A / κ) * (|c₀ * x 0 + c₁ * x 1| + 1) := by
      have hmul : (planeMaxNorm A / κ) * (|c₀ * x 0 + c₁ * x 1| + 1) =
          (planeMaxNorm A / κ) * (κ * (|coneLinearVal A x| / planeMaxNorm A)) := by
        rw [hxcone]
      have hsimp : (planeMaxNorm A / κ) * (κ * (|coneLinearVal A x| / planeMaxNorm A)) =
          |coneLinearVal A x| := by
        field_simp [hM.ne', hκ.ne']
      linarith
    let u := |c₀ * x 0 + c₁ * x 1|
    let s : Bool := decide (coneLinearVal A x < 0)
    let t : Bool := decide (0 ≤ c₀ * x 0 + c₁ * x 1)
    have hφx : c₀ * x 0 + c₁ * x 1 = u * signReal t := by
      dsimp only [u, t]
      by_cases hnn : 0 ≤ c₀ * x 0 + c₁ * x 1
      · simp [hnn, abs_of_nonneg hnn]
      · simp [hnn, abs_of_neg (not_le.mp hnn)]
    have hψx : coneLinearVal A x = (1 + u) * (-(signReal s) * (planeMaxNorm A / κ)) := by
      dsimp only [u, s]
      by_cases hneg : coneLinearVal A x < 0
      · have hpos : |coneLinearVal A x| = -coneLinearVal A x := abs_of_neg hneg
        simp only [decide_eq_true_eq.mpr hneg, signReal_true]
        linarith
      · have hpos : |coneLinearVal A x| = coneLinearVal A x := abs_of_nonneg (not_lt.mp hneg)
        simp only [decide_eq_false hneg, signReal_false]
        linarith
    refine ⟨s, t, u, abs_nonneg _, ?_⟩
    exact hinj x (v s + u • (v s - w t)) hxS (hrayS s t u) (hφx.trans (hrayφ s t u).symm)
      (hψx.trans (hrayψ s t u).symm)
  · rintro ⟨s, t, u, hu, rfl⟩
    refine ⟨?_, hrayS s t u⟩
    rw [mem_taxicabCone_iff, hdist _ (hrayS s t u), hrayφ s t u,
      infDist_taxicabPlane_eq_div_planeMaxNorm hA, hrayψ s t u, abs_mul, abs_signReal, mul_one,
      abs_of_nonneg hu, abs_mul, abs_of_pos (by linarith : 0 < 1 + u), abs_mul, abs_neg,
      abs_signReal, one_mul, abs_of_pos hq]
    field_simp [hM.ne', hκ.ne']
    ring

/-- Ray construction of a horizontal conic section using `w^{I±}` when `|a 1| ≤ |a 0|`. -/
theorem taxicabCone_inter_slicingPlane_eq_horizontal_I {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    {κ : ℝ} (hh : IsHorizontalLine a) (hA : A ≠ 0) (hκ : 0 < κ)
    (hdeg : IsNondegenerateCone A a) (hle : |a 1| ≤ |a 0|) :
    taxicabCone a A κ ∩ slicingPlane =
      ⋃ s : Bool, ⋃ t : Bool,
        closedRay (horizontalVertex a A κ s)
          (horizontalVertex a A κ s - horizAuxPointI a A t) := by
  have ha0 : a 0 ≠ 0 := horizontal_coord0_ne_zero hh hle
  have hd : A 0 * a 0 + A 1 * a 1 ≠ 0 := horizontal_dot_ne_zero hh hdeg
  have hdet : A 0 * 1 - A 1 * (-(a 1 / a 0)) ≠ 0 := by
    have heq : A 0 * 1 - A 1 * (-(a 1 / a 0)) = (A 0 * a 0 + A 1 * a 1) / a 0 := by
      field_simp [ha0]; ring
    rw [heq]
    exact div_ne_zero hd ha0
  refine horizontal_section_eq_biUnion_aux hA hκ (-(a 1 / a 0)) 1 hdet
    (horizontalVertex a A κ) (horizAuxPointI a A) ?_
    (horizontalVertex_mem_slicingPlane a A κ) ?_
    (coneLinearVal_horizontalVertex hh hdeg κ)
    (fun t ↦ mem_slicingPlane_iff.mpr (horizAuxPointI_two a A t)) ?_
    (coneLinearVal_horizAuxPointI hd)
  · intro x hx
    rw [infDist_taxicabLine_horizontal_of_abs_le hh hle hx]
    congr 2; ring
  · intro s
    simp only [horizontalVertex_zero, horizontalVertex_one]
    field_simp [ha0]; ring
  · intro t
    have h := horizAuxPointI_affine_val ha0 hd t
    linarith

/-- Ray construction of a horizontal conic section using `w^{II±}` when `|a 0| ≤ |a 1|`. -/
theorem taxicabCone_inter_slicingPlane_eq_horizontal_II {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    {κ : ℝ} (hh : IsHorizontalLine a) (hA : A ≠ 0) (hκ : 0 < κ)
    (hdeg : IsNondegenerateCone A a) (hle : |a 0| ≤ |a 1|) :
    taxicabCone a A κ ∩ slicingPlane =
      ⋃ s : Bool, ⋃ t : Bool,
        closedRay (horizontalVertex a A κ s)
          (horizontalVertex a A κ s - horizAuxPointII a A t) := by
  have ha1 : a 1 ≠ 0 := horizontal_coord1_ne_zero hh hle
  have hd : A 0 * a 0 + A 1 * a 1 ≠ 0 := horizontal_dot_ne_zero hh hdeg
  have hdet : A 0 * (-(a 0 / a 1)) - A 1 * 1 ≠ 0 := by
    have heq : A 0 * (-(a 0 / a 1)) - A 1 * 1 = -((A 0 * a 0 + A 1 * a 1) / a 1) := by
      field_simp [ha1]; ring
    rw [heq]
    exact neg_ne_zero.mpr (div_ne_zero hd ha1)
  refine horizontal_section_eq_biUnion_aux hA hκ 1 (-(a 0 / a 1)) hdet
    (horizontalVertex a A κ) (horizAuxPointII a A) ?_
    (horizontalVertex_mem_slicingPlane a A κ) ?_
    (coneLinearVal_horizontalVertex hh hdeg κ)
    (fun t ↦ mem_slicingPlane_iff.mpr (horizAuxPointII_two a A t)) ?_
    (coneLinearVal_horizAuxPointII hd)
  · intro x hx
    rw [infDist_taxicabLine_horizontal_of_abs_le' hh hle hx]
    congr 2; ring
  · intro s
    simp only [horizontalVertex_zero, horizontalVertex_one]
    field_simp [ha1]; ring
  · intro t
    have h := horizAuxPointII_affine_val ha1 hd t
    linarith

/-- Auxiliary-point ray construction of the conic section `C(ℓ_a, P_A, κ) ∩ S` when `ℓ_a` is
horizontal: the section is the union of the four rays starting at each vertex `v^{3 s}` and
pointing away from each active auxiliary point `w^t`. -/
theorem taxicabCone_inter_slicingPlane_eq_horizontal {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    {κ : ℝ} (hh : IsHorizontalLine a) (hA : A ≠ 0) (hκ : 0 < κ)
    (hdeg : IsNondegenerateCone A a) :
    taxicabCone a A κ ∩ slicingPlane =
      ⋃ s : Bool, ⋃ t : Bool,
        closedRay (horizontalVertex a A κ s)
          (horizontalVertex a A κ s - horizActiveAuxPoint a A t) := by
  by_cases hle : |a 1| ≤ |a 0|
  · simp_rw [horizActiveAuxPoint_eq_I hle]
    exact taxicabCone_inter_slicingPlane_eq_horizontal_I hh hA hκ hdeg hle
  · have hlt : |a 0| < |a 1| := not_le.mp hle
    simp_rw [horizActiveAuxPoint_eq_II hlt]
    exact taxicabCone_inter_slicingPlane_eq_horizontal_II hh hA hκ hdeg hlt.le

end HorizontalSectionConstruction

section HorizontalCharacterization

/-- The two vertices `v^{3+}` and `v^{3-}` of a horizontal conic section always lie on opposite
sides of `P^S`. -/
theorem oppositeSidesOfSlicePlane_horizontalVertices {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (hh : IsHorizontalLine a) (hA : A ≠ 0) {κ : ℝ} (hκ : 0 < κ)
    (hdeg : IsNondegenerateCone A a) :
    OppositeSidesOfSlicePlane A (horizontalVertex a A κ true) (horizontalVertex a A κ false) := by
  rw [oppositeSidesOfSlicePlane_def, coneLinearVal_horizontalVertex hh hdeg κ true,
    coneLinearVal_horizontalVertex hh hdeg κ false]
  have hq : 0 < planeMaxNorm A / κ := div_pos ((planeMaxNorm_pos_iff A).mpr hA) hκ
  simp only [signReal_true, signReal_false]
  nlinarith

private lemma isConnected_closedRay (p v : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :
    IsConnected (closedRay p v) := by
  have heq : closedRay p v = (fun t : ℝ ↦ p + t • v) '' Set.Ici (0 : ℝ) := by
    ext x
    simp only [mem_closedRay_iff, mem_image, mem_Ici]
    exact ⟨fun ⟨t, ht, hx⟩ ↦ ⟨t, ht, hx.symm⟩, fun ⟨t, ht, hx⟩ ↦ ⟨t, ht, hx.symm⟩⟩
  rw [heq]
  exact isConnected_Ici.image _ (by fun_prop)

private lemma not_isBounded_closedRay_of_ne_zero {p v : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (hv : v ≠ 0) : ¬ Bornology.IsBounded (closedRay p v) := by
  intro hbd
  rw [Metric.isBounded_iff] at hbd
  obtain ⟨C, hC⟩ := hbd
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let t : ℝ := max 0 ((C + 1) / ‖v‖)
  have ht : 0 ≤ t := le_max_left _ _
  have hle := hC (left_mem_closedRay p v) ⟨t, ht, rfl⟩
  have hdist : dist p (p + t • v) = t * ‖v‖ := by
    rw [dist_eq_norm, show p - (p + t • v) = -(t • v) by module, norm_neg, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg ht]
  rw [hdist] at hle
  have hge : C + 1 ≤ t * ‖v‖ := by
    calc C + 1 = (C + 1) / ‖v‖ * ‖v‖ := by field_simp [hvpos.ne']
      _ ≤ t * ‖v‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) hvpos.le
  linarith

private lemma continuous_coneLinearVal (A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :
    Continuous (coneLinearVal A) := by
  have h : coneLinearVal A = fun x ↦ A 0 * x 0 + A 1 * x 1 + A 2 * x 2 := by
    ext x; exact coneLinearVal_def A x
  rw [h]
  fun_prop

private lemma coneLinearVal_of_mem_horizontal_ray {a A x : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (hh : IsHorizontalLine a) (hdeg : IsNondegenerateCone A a) (κ : ℝ) (s t : Bool)
    (hx : x ∈ closedRay (horizontalVertex a A κ s)
      (horizontalVertex a A κ s - horizActiveAuxPoint a A t)) :
    ∃ u : ℝ, 0 ≤ u ∧ coneLinearVal A x = (1 + u) * (-(signReal s) * (planeMaxNorm A / κ)) := by
  obtain ⟨u, hu, rfl⟩ := hx
  refine ⟨u, hu, ?_⟩
  rw [coneLinearVal_add, coneLinearVal_smul,
    show horizontalVertex a A κ s - horizActiveAuxPoint a A t =
      horizontalVertex a A κ s + (-1 : ℝ) • horizActiveAuxPoint a A t by module,
    coneLinearVal_add, coneLinearVal_smul, coneLinearVal_horizontalVertex hh hdeg κ s,
    coneLinearVal_horizActiveAuxPoint hh hdeg t]
  ring

/-- Every conic section arising from a horizontal defining line is a hyperbola (unbounded with
exactly two connected components, separated by `P^S`). -/
theorem isHyperbolaSection_of_isHorizontalLine {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    {κ : ℝ} (hh : IsHorizontalLine a) (hA : A ≠ 0) (hκ : 0 < κ)
    (hdeg : IsNondegenerateCone A a) :
    IsHyperbolaSection (taxicabCone a A κ ∩ slicingPlane) := by
  have hsec := taxicabCone_inter_slicingPlane_eq_horizontal hh hA hκ hdeg
  have hq : 0 < planeMaxNorm A / κ := div_pos ((planeMaxNorm_pos_iff A).mpr hA) hκ
  let v := horizontalVertex a A κ
  let w := horizActiveAuxPoint a A
  let C₁ : Set (PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :=
    closedRay (v true) (v true - w true) ∪ closedRay (v true) (v true - w false)
  let C₂ : Set (PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :=
    closedRay (v false) (v false - w true) ∪ closedRay (v false) (v false - w false)
  have hU : taxicabCone a A κ ∩ slicingPlane = C₁ ∪ C₂ := by
    rw [hsec]
    ext x
    simp only [mem_iUnion, mem_union, Bool.exists_bool, C₁, C₂, v, w]
    tauto
  refine ⟨?_, ?_⟩
  · intro hbd
    have hsub : closedRay (v true) (v true - w true) ⊆ taxicabCone a A κ ∩ slicingPlane := by
      rw [hU]
      exact Set.subset_union_left.trans Set.subset_union_left
    exact not_isBounded_closedRay_of_ne_zero
      (horizontalVertex_sub_horizActiveAuxPoint_ne_zero hh hA hκ hdeg true true)
      (hbd.subset hsub)
  · have hC₁ : IsConnected C₁ :=
      IsConnected.union ⟨v true, left_mem_closedRay _ _, left_mem_closedRay _ _⟩
        (isConnected_closedRay _ _) (isConnected_closedRay _ _)
    have hC₂ : IsConnected C₂ :=
      IsConnected.union ⟨v false, left_mem_closedRay _ _, left_mem_closedRay _ _⟩
        (isConnected_closedRay _ _) (isConnected_closedRay _ _)
    refine nonempty_connectedComponents_equiv_fin2_of_union hU hC₁ hC₂
      ⟨{x | coneLinearVal A x < 0}, {x | 0 < coneLinearVal A x},
        isOpen_lt (continuous_coneLinearVal A) continuous_const,
        isOpen_lt continuous_const (continuous_coneLinearVal A), ?_, ?_, ?_⟩
    · rintro x (hx | hx)
      · obtain ⟨u, hu, hval⟩ := coneLinearVal_of_mem_horizontal_ray hh hdeg κ true true hx
        change coneLinearVal A x < 0
        rw [hval, signReal_true]
        nlinarith
      · obtain ⟨u, hu, hval⟩ := coneLinearVal_of_mem_horizontal_ray hh hdeg κ true false hx
        change coneLinearVal A x < 0
        rw [hval, signReal_true]
        nlinarith
    · rintro x (hx | hx)
      · obtain ⟨u, hu, hval⟩ := coneLinearVal_of_mem_horizontal_ray hh hdeg κ false true hx
        change 0 < coneLinearVal A x
        rw [hval, signReal_false]
        nlinarith
      · obtain ⟨u, hu, hval⟩ := coneLinearVal_of_mem_horizontal_ray hh hdeg κ false false hx
        change 0 < coneLinearVal A x
        rw [hval, signReal_false]
        nlinarith
    · rw [Set.disjoint_left]
      intro x hx1 hx2
      change coneLinearVal A x < 0 at hx1
      change 0 < coneLinearVal A x at hx2
      linarith

end HorizontalCharacterization

section HorizontalLimits

/-- One-parameter family `a(t) = (t a₀, t a₁, 1)` of non-horizontal defining line parameters in
`ℒ'` approximating a horizontal defining line `ℓ_a` as `t → ∞`. -/
def nonhorizApprox (a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (t : ℝ) : PiLp 1 (fun _ : Fin 3 ↦ ℝ) :=
  mkVec3 (t * a 0) (t * a 1) 1

theorem nonhorizApprox_def (a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (t : ℝ) :
    nonhorizApprox a t = mkVec3 (t * a 0) (t * a 1) 1 := by
  rfl

@[simp]
theorem nonhorizApprox_zero (a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (t : ℝ) :
    nonhorizApprox a t 0 = t * a 0 := by
  rfl

@[simp]
theorem nonhorizApprox_one (a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (t : ℝ) :
    nonhorizApprox a t 1 = t * a 1 := by
  rfl

@[simp]
theorem nonhorizApprox_two (a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (t : ℝ) :
    nonhorizApprox a t 2 = 1 := by
  rfl

private lemma tendsto_mkVec3 {α : Type*} {l : Filter α} {f₀ f₁ f₂ : α → ℝ} {c₀ c₁ c₂ : ℝ}
    (h₀ : Tendsto f₀ l (nhds c₀)) (h₁ : Tendsto f₁ l (nhds c₁))
    (h₂ : Tendsto f₂ l (nhds c₂)) :
    Tendsto (fun t ↦ mkVec3 (f₀ t) (f₁ t) (f₂ t)) l (nhds (mkVec3 c₀ c₁ c₂)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε3 : 0 < ε / 3 := by linarith
  have e₀ : ∀ᶠ t in l, dist (f₀ t) c₀ < ε / 3 := (Metric.tendsto_nhds.mp h₀) (ε / 3) hε3
  have e₁ : ∀ᶠ t in l, dist (f₁ t) c₁ < ε / 3 := (Metric.tendsto_nhds.mp h₁) (ε / 3) hε3
  have e₂ : ∀ᶠ t in l, dist (f₂ t) c₂ < ε / 3 := (Metric.tendsto_nhds.mp h₂) (ε / 3) hε3
  filter_upwards [e₀, e₁, e₂] with t ht₀ ht₁ ht₂
  rw [dist_taxicab_fin3]
  simp only [mkVec3_zero, mkVec3_one, mkVec3_two]
  rw [Real.dist_eq] at ht₀ ht₁ ht₂
  linarith

private lemma tendsto_linear_frac_atTop (c d e f : ℝ) (he : e ≠ 0) :
    Tendsto (fun t : ℝ ↦ (c * t + d) / (e * t + f)) atTop (nhds (c / e)) := by
  have hnum : Tendsto (fun t : ℝ ↦ c + d * t⁻¹) atTop (nhds c) := by
    simpa [add_zero] using (tendsto_inv_atTop_zero.const_mul d).const_add c
  have hden : Tendsto (fun t : ℝ ↦ e + f * t⁻¹) atTop (nhds e) := by
    simpa [add_zero] using (tendsto_inv_atTop_zero.const_mul f).const_add e
  refine (hnum.div hden he).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have htne : t ≠ 0 := ht.ne'
  change (c + d * t⁻¹) / (e + f * t⁻¹) = (c * t + d) / (e * t + f)
  have h1 : c + d * t⁻¹ = (c * t + d) / t := by field_simp [htne]
  have h2 : e + f * t⁻¹ = (e * t + f) / t := by field_simp [htne]
  rw [h1, h2, div_div_div_cancel_right₀ htne]

/-- For every horizontal defining line `ℓ_a`, the reference line `ρ^3` is eventually active for
`nonhorizApprox a t` as `t → ∞`. -/
theorem eventually_isActiveRefLine_two_nonhorizApprox {a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (hh : IsHorizontalLine a) :
    ∀ᶠ t : ℝ in atTop, IsActiveRefLine (nonhorizApprox a t) 2 := by
  have hsum : 0 < |a 0| + |a 1| := by
    by_contra hle
    push Not at hle
    apply hh.1
    refine fin3_eq_of ?_ ?_ ?_
    · exact abs_nonpos_iff.mp (by linarith [abs_nonneg (a 1)])
    · exact abs_nonpos_iff.mp (by linarith [abs_nonneg (a 0)])
    · exact hh.2
  have hf2 : Finset.univ.erase (2 : Fin 3) = {0, 1} := by decide
  filter_upwards [eventually_gt_atTop (1 / (|a 0| + |a 1|))] with t ht
  have htpos : 0 < t := lt_trans (by positivity) ht
  rw [isActiveRefLine_of_z_eq_one_iff (nonhorizApprox_two a t)]
  intro k hk heq
  subst heq
  have hdom := dominates_or_transitionallyDominates_of_hasActiveDistCoord hk
  rw [dominates_def, transitionallyDominates_def, hf2, Finset.sum_pair (by decide),
    nonhorizApprox_zero, nonhorizApprox_one, nonhorizApprox_two, abs_one, abs_mul, abs_mul,
    abs_of_pos htpos] at hdom
  have hgt : 1 < t * (|a 0| + |a 1|) := by
    have hmul := mul_lt_mul_of_pos_right ht hsum
    rwa [div_mul_cancel₀ _ hsum.ne'] at hmul
  rcases hdom with h | h <;> linarith

/-- The vertex `v^{3 s}` of `nonhorizApprox a t` is eventually finite as `t → ∞`. -/
theorem eventually_isFiniteVertex_two_nonhorizApprox {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (hh : IsHorizontalLine a) (hdeg : IsNondegenerateCone A a) (κ : ℝ) (s : Bool) :
    ∀ᶠ t : ℝ in atTop, IsFiniteVertex (nonhorizApprox a t) A κ 2 s := by
  have hd : A 0 * a 0 + A 1 * a 1 ≠ 0 := horizontal_dot_ne_zero hh hdeg
  let q := signReal s * (planeMaxNorm A / κ)
  filter_upwards [eventually_gt_atTop (|q / (A 0 * a 0 + A 1 * a 1)|)] with t ht
  rw [isFiniteVertex_def, vertexDenom_two, nonhorizApprox_zero, nonhorizApprox_one]
  intro hz
  have ht_eq : t = q / (A 0 * a 0 + A 1 * a 1) := by
    field_simp [hd]
    dsimp [q] at hz ⊢
    linarith
  linarith [le_abs_self (q / (A 0 * a 0 + A 1 * a 1))]

/-- As `t → ∞`, the non-horizontal vertices `v^{3 s}` of `nonhorizApprox a t` converge to the
horizontal vertices `horizontalVertex a A κ s`. -/
theorem tendsto_nonhorizontalVertex_horizontalVertex {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (hh : IsHorizontalLine a) (hdeg : IsNondegenerateCone A a) (κ : ℝ) (s : Bool) :
    Tendsto (fun t : ℝ ↦ nonhorizontalVertex (nonhorizApprox a t) A κ 2 s) atTop
      (nhds (horizontalVertex a A κ s)) := by
  have hd : A 0 * a 0 + A 1 * a 1 ≠ 0 := horizontal_dot_ne_zero hh hdeg
  let D := A 0 * a 0 + A 1 * a 1
  let q := signReal s * (planeMaxNorm A / κ)
  have hD : -D ≠ 0 := neg_ne_zero.mpr hd
  have hcoord : ∀ (c : ℝ),
      Tendsto (fun t : ℝ ↦
          t * c + (A 0 * (t * a 0) + A 1 * (t * a 1) + A 2 * 1) /
            (q - (A 0 * (t * a 0) + A 1 * (t * a 1))) * (t * c))
        atTop (nhds (horizontalVertexParam a A κ s * c)) := by
    intro c
    have hlim := tendsto_linear_frac_atTop ((A 2 + q) * c) 0 (-D) q hD
    have hval : ((A 2 + q) * c) / (-D) = horizontalVertexParam a A κ s * c := by
      rw [horizontalVertexParam_eq_div hd]
      dsimp [D, q]
      ring
    rw [hval] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_isFiniteVertex_two_nonhorizApprox hh hdeg κ s] with t hfin
    have hden : q - (A 0 * (t * a 0) + A 1 * (t * a 1)) ≠ 0 := by
      simpa [isFiniteVertex_def, vertexDenom_two, q] using hfin
    have heq : -D * t + q = q - (A 0 * (t * a 0) + A 1 * (t * a 1)) := by
      dsimp [D]
      ring
    rw [heq]
    apply mul_right_cancel₀ hden
    rw [div_mul_cancel₀ _ hden, add_mul (t * c), mul_right_comm (_ / _), div_mul_cancel₀ _ hden]
    ring
  have hpt : ∀ t : ℝ,
      nonhorizontalVertex (nonhorizApprox a t) A κ 2 s =
        mkVec3
          (t * a 0 + (A 0 * (t * a 0) + A 1 * (t * a 1) + A 2 * 1) /
            (q - (A 0 * (t * a 0) + A 1 * (t * a 1))) * (t * a 0))
          (t * a 1 + (A 0 * (t * a 0) + A 1 * (t * a 1) + A 2 * 1) /
            (q - (A 0 * (t * a 0) + A 1 * (t * a 1))) * (t * a 1)) 1 := by
    intro t
    refine fin3_eq_of ?_ ?_ ?_
    · simp only [nonhorizontalVertex_def, coneLinearVal_def, vertexDenom_two,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, refDirection_two, nonhorizApprox_zero,
        nonhorizApprox_one, nonhorizApprox_two, mkVec3_zero, q]
    · simp only [nonhorizontalVertex_def, coneLinearVal_def, vertexDenom_two,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, refDirection_two, nonhorizApprox_zero,
        nonhorizApprox_one, nonhorizApprox_two, mkVec3_one, q]
    · simp only [nonhorizontalVertex_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        refDirection_two, nonhorizApprox_two, mkVec3_two, mul_zero, add_zero]
  simp_rw [hpt]
  rw [horizontalVertex_def]
  exact tendsto_mkVec3 (hcoord (a 0)) (hcoord (a 1)) tendsto_const_nhds

/-- When `|a 1| < |a 0|`, the auxiliary points `w^{2,3±}` (`auxPoint12`) of `nonhorizApprox a t`
are eventually active and finite as `t → ∞`. -/
theorem eventually_isActiveAuxPoint_one_two_nonhorizApprox {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (hh : IsHorizontalLine a) (hdeg : IsNondegenerateCone A a)
    (hlt : |a 1| < |a 0|) (s : Bool) :
    ∀ᶠ t : ℝ in atTop,
      IsActiveAuxPoint (nonhorizApprox a t) 1 2 s ∧
        IsFiniteAuxPoint (nonhorizApprox a t) A 1 2 s := by
  have hd : A 0 * a 0 + A 1 * a 1 ≠ 0 := horizontal_dot_ne_zero hh hdeg
  have hdiff : 0 < |a 0| - |a 1| := sub_pos.mpr hlt
  have hf0 : Finset.univ.erase (0 : Fin 3) = {1, 2} := by decide
  have hf2 : Finset.univ.erase (2 : Fin 3) = {0, 1} := by decide
  let B := max (1 / (|a 0| - |a 1|)) (|signReal s * A 1 / (A 0 * a 0 + A 1 * a 1)|)
  filter_upwards [eventually_gt_atTop B] with t ht
  have ht1 : 1 / (|a 0| - |a 1|) < t := lt_of_le_of_lt (le_max_left _ _) ht
  have ht2 : |signReal s * A 1 / (A 0 * a 0 + A 1 * a 1)| < t :=
    lt_of_le_of_lt (le_max_right _ _) ht
  have htpos : 0 < t := lt_trans (by positivity) ht1
  have hdom0 : Dominates (nonhorizApprox a t) 0 := by
    rw [dominates_def, hf0, Finset.sum_pair (by decide), nonhorizApprox_zero, nonhorizApprox_one,
      nonhorizApprox_two, abs_one, abs_mul, abs_mul, abs_of_pos htpos]
    have hmul := mul_lt_mul_of_pos_right ht1 hdiff
    rw [div_mul_cancel₀ _ hdiff.ne'] at hmul
    linarith
  have hnot2 : ¬ (Dominates (nonhorizApprox a t) 2 ∨
      TransitionallyDominates (nonhorizApprox a t) 2) := by
    rintro (hd2 | htd2)
    · exact not_dominates_of_dominates_ne hdom0 (by decide : (2 : Fin 3) ≠ 0) hd2
    · exact not_transitionallyDominates_of_dominates hdom0 htd2
  have hk0 : HasActiveDistCoord (nonhorizApprox a t) 0 := ⟨hnot2, Or.inl hdom0⟩
  have hadj : ∀ d₁ d₂ : Bool, AreAdjacentRays (nonhorizApprox a t) 1 d₁ 2 d₂ :=
    fun d₁ d₂ ↦ areAdjacentRays_of_nonintermediate (nonhorizApprox_two a t) hk0 d₁ d₂
  refine ⟨?_, ?_⟩
  · rw [isActiveAuxPoint_iff]
    refine ⟨by decide,
      (isActiveRefLine_of_hasActiveDistCoord (nonhorizApprox_two a t) hk0 1).mpr (by decide),
      (isActiveRefLine_of_hasActiveDistCoord (nonhorizApprox_two a t) hk0 2).mpr (by decide),
      true, !s, hadj true (!s), by simp⟩
  · rw [isFiniteAuxPoint_iff, auxPointDenom_one_two, auxPoint12Denom_def,
      nonhorizApprox_zero, nonhorizApprox_one]
    intro hz
    have ht_eq : t = -(signReal s * A 1 / (A 0 * a 0 + A 1 * a 1)) := by
      field_simp [hd]
      linarith
    have hneg_le : -(signReal s * A 1 / (A 0 * a 0 + A 1 * a 1)) ≤
        |signReal s * A 1 / (A 0 * a 0 + A 1 * a 1)| := neg_le_abs _
    linarith

/-- When `|a 0| < |a 1|`, the auxiliary points `w^{1,3±}` (`auxPoint02`) of `nonhorizApprox a t`
are eventually active and finite as `t → ∞`. -/
theorem eventually_isActiveAuxPoint_zero_two_nonhorizApprox {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (hh : IsHorizontalLine a) (hdeg : IsNondegenerateCone A a)
    (hlt : |a 0| < |a 1|) (s : Bool) :
    ∀ᶠ t : ℝ in atTop,
      IsActiveAuxPoint (nonhorizApprox a t) 0 2 s ∧
        IsFiniteAuxPoint (nonhorizApprox a t) A 0 2 s := by
  have hd : A 0 * a 0 + A 1 * a 1 ≠ 0 := horizontal_dot_ne_zero hh hdeg
  have hdiff : 0 < |a 1| - |a 0| := sub_pos.mpr hlt
  have hf1 : Finset.univ.erase (1 : Fin 3) = {0, 2} := by decide
  let B := max (1 / (|a 1| - |a 0|)) (|signReal s * A 0 / (A 0 * a 0 + A 1 * a 1)|)
  filter_upwards [eventually_gt_atTop B] with t ht
  have ht1 : 1 / (|a 1| - |a 0|) < t := lt_of_le_of_lt (le_max_left _ _) ht
  have ht2 : |signReal s * A 0 / (A 0 * a 0 + A 1 * a 1)| < t :=
    lt_of_le_of_lt (le_max_right _ _) ht
  have htpos : 0 < t := lt_trans (by positivity) ht1
  have hdom1 : Dominates (nonhorizApprox a t) 1 := by
    rw [dominates_def, hf1, Finset.sum_pair (by decide), nonhorizApprox_zero, nonhorizApprox_one,
      nonhorizApprox_two, abs_one, abs_mul, abs_mul, abs_of_pos htpos]
    have hmul := mul_lt_mul_of_pos_right ht1 hdiff
    rw [div_mul_cancel₀ _ hdiff.ne'] at hmul
    linarith
  have hnot2 : ¬ (Dominates (nonhorizApprox a t) 2 ∨
      TransitionallyDominates (nonhorizApprox a t) 2) := by
    rintro (hd2 | htd2)
    · exact not_dominates_of_dominates_ne hdom1 (by decide : (2 : Fin 3) ≠ 1) hd2
    · exact not_transitionallyDominates_of_dominates hdom1 htd2
  have hnot0 : ¬ (Dominates (nonhorizApprox a t) 0 ∨
      TransitionallyDominates (nonhorizApprox a t) 0) := by
    rintro (hd0 | htd0)
    · exact not_dominates_of_dominates_ne hdom1 (by decide : (0 : Fin 3) ≠ 1) hd0
    · exact not_transitionallyDominates_of_dominates hdom1 htd0
  have hk1 : HasActiveDistCoord (nonhorizApprox a t) 1 := ⟨hnot2, hnot0, Or.inl hdom1⟩
  have hadj : ∀ d₁ d₂ : Bool, AreAdjacentRays (nonhorizApprox a t) 0 d₁ 2 d₂ :=
    fun d₁ d₂ ↦ areAdjacentRays_of_nonintermediate (nonhorizApprox_two a t) hk1 d₁ d₂
  refine ⟨?_, ?_⟩
  · rw [isActiveAuxPoint_iff]
    refine ⟨by decide,
      (isActiveRefLine_of_hasActiveDistCoord (nonhorizApprox_two a t) hk1 0).mpr (by decide),
      (isActiveRefLine_of_hasActiveDistCoord (nonhorizApprox_two a t) hk1 2).mpr (by decide),
      true, !s, hadj true (!s), by simp⟩
  · rw [isFiniteAuxPoint_iff, auxPointDenom_zero_two, auxPoint02Denom_def,
      nonhorizApprox_zero, nonhorizApprox_one]
    intro hz
    have ht_eq : t = -(signReal s * A 0 / (A 0 * a 0 + A 1 * a 1)) := by
      field_simp [hd]
      linarith
    have hneg_le : -(signReal s * A 0 / (A 0 * a 0 + A 1 * a 1)) ≤
        |signReal s * A 0 / (A 0 * a 0 + A 1 * a 1)| := neg_le_abs _
    linarith

/-- As `t → ∞`, the non-horizontal auxiliary points `w^{2,3 s}` (`auxPoint12`) of
`nonhorizApprox a t` converge to `horizAuxPointI a A s`. -/
theorem tendsto_auxPoint12_horizAuxPointI {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (hh : IsHorizontalLine a) (hA : A ∈ planeAltParamSpace)
    (hdeg : IsNondegenerateCone A a) (s : Bool) :
    Tendsto (fun t : ℝ ↦ auxPoint12 (nonhorizApprox a t) A s) atTop
      (nhds (horizAuxPointI a A s)) := by
  have hd : A 0 * a 0 + A 1 * a 1 ≠ 0 := horizontal_dot_ne_zero hh hdeg
  have hδ : planeDelta A = A 2 := planeDelta_eq_of_mem_altParamSpace hA
  have h0 : Tendsto (fun t : ℝ ↦ auxPoint12 (nonhorizApprox a t) A s 0) atTop
      (nhds ((signReal s * A 1 * a 0 - A 2 * a 0) / (A 0 * a 0 + A 1 * a 1))) := by
    refine (tendsto_linear_frac_atTop (signReal s * A 1 * a 0 - A 2 * a 0) 0
      (A 0 * a 0 + A 1 * a 1) (signReal s * A 1) hd).congr fun t ↦ ?_
    rw [auxPoint12_zero, auxPoint12Denom_def, nonhorizApprox_zero, nonhorizApprox_one, hδ]
    congr 1 <;> ring
  have h1 : Tendsto (fun t : ℝ ↦ auxPoint12 (nonhorizApprox a t) A s 1) atTop
      (nhds (-(signReal s * A 0 * a 0 + A 2 * a 1) / (A 0 * a 0 + A 1 * a 1))) := by
    refine (tendsto_linear_frac_atTop (-(signReal s * A 0 * a 0 + A 2 * a 1))
      (-(signReal s * A 2)) (A 0 * a 0 + A 1 * a 1) (signReal s * A 1) hd).congr fun t ↦ ?_
    rw [auxPoint12_one, auxPoint12Denom_def, nonhorizApprox_zero, nonhorizApprox_one, hδ]
    congr 1 <;> ring
  have hpt : ∀ t : ℝ, auxPoint12 (nonhorizApprox a t) A s =
      mkVec3 (auxPoint12 (nonhorizApprox a t) A s 0) (auxPoint12 (nonhorizApprox a t) A s 1) 1 := by
    intro t
    exact fin3_eq_of rfl rfl (auxPoint12_two _ _ _)
  rw [horizAuxPointI_def]
  exact (tendsto_mkVec3 h0 h1 tendsto_const_nhds).congr fun t ↦ (hpt t).symm

/-- As `t → ∞`, the non-horizontal auxiliary points `w^{1,3 s}` (`auxPoint02`) of
`nonhorizApprox a t` converge to `horizAuxPointII a A s`. -/
theorem tendsto_auxPoint02_horizAuxPointII {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (hh : IsHorizontalLine a) (hA : A ∈ planeAltParamSpace)
    (hdeg : IsNondegenerateCone A a) (s : Bool) :
    Tendsto (fun t : ℝ ↦ auxPoint02 (nonhorizApprox a t) A s) atTop
      (nhds (horizAuxPointII a A s)) := by
  have hd : A 0 * a 0 + A 1 * a 1 ≠ 0 := horizontal_dot_ne_zero hh hdeg
  have hδ : planeDelta A = A 2 := planeDelta_eq_of_mem_altParamSpace hA
  have h0 : Tendsto (fun t : ℝ ↦ auxPoint02 (nonhorizApprox a t) A s 0) atTop
      (nhds (-(signReal s * A 1 * a 1 + A 2 * a 0) / (A 0 * a 0 + A 1 * a 1))) := by
    refine (tendsto_linear_frac_atTop (-(signReal s * A 1 * a 1 + A 2 * a 0))
      (-(signReal s * A 2)) (A 0 * a 0 + A 1 * a 1) (signReal s * A 0) hd).congr fun t ↦ ?_
    rw [auxPoint02_zero, auxPoint02Denom_def, nonhorizApprox_zero, nonhorizApprox_one, hδ]
    congr 1 <;> ring
  have h1 : Tendsto (fun t : ℝ ↦ auxPoint02 (nonhorizApprox a t) A s 1) atTop
      (nhds ((signReal s * A 0 * a 1 - A 2 * a 1) / (A 0 * a 0 + A 1 * a 1))) := by
    refine (tendsto_linear_frac_atTop (signReal s * A 0 * a 1 - A 2 * a 1) 0
      (A 0 * a 0 + A 1 * a 1) (signReal s * A 0) hd).congr fun t ↦ ?_
    rw [auxPoint02_one, auxPoint02Denom_def, nonhorizApprox_zero, nonhorizApprox_one, hδ]
    congr 1 <;> ring
  have hpt : ∀ t : ℝ, auxPoint02 (nonhorizApprox a t) A s =
      mkVec3 (auxPoint02 (nonhorizApprox a t) A s 0) (auxPoint02 (nonhorizApprox a t) A s 1) 1 := by
    intro t
    exact fin3_eq_of rfl rfl (auxPoint02_two _ _ _)
  rw [horizAuxPointII_def]
  exact (tendsto_mkVec3 h0 h1 tendsto_const_nhds).congr fun t ↦ (hpt t).symm

/-- When `|a 1| < |a 0|`, the eventually active auxiliary points `auxPoint12` of
`nonhorizApprox a t` converge to `horizActiveAuxPoint a A s`. -/
theorem tendsto_auxPoint12_horizActiveAuxPoint {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (hh : IsHorizontalLine a) (hA : A ∈ planeAltParamSpace)
    (hdeg : IsNondegenerateCone A a) (hlt : |a 1| < |a 0|) (s : Bool) :
    Tendsto (fun t : ℝ ↦ auxPoint12 (nonhorizApprox a t) A s) atTop
      (nhds (horizActiveAuxPoint a A s)) := by
  rw [horizActiveAuxPoint_eq_I hlt.le]
  exact tendsto_auxPoint12_horizAuxPointI hh hA hdeg s

/-- When `|a 0| < |a 1|`, the eventually active auxiliary points `auxPoint02` of
`nonhorizApprox a t` converge to `horizActiveAuxPoint a A s`. -/
theorem tendsto_auxPoint02_horizActiveAuxPoint {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (hh : IsHorizontalLine a) (hA : A ∈ planeAltParamSpace)
    (hdeg : IsNondegenerateCone A a) (hlt : |a 0| < |a 1|) (s : Bool) :
    Tendsto (fun t : ℝ ↦ auxPoint02 (nonhorizApprox a t) A s) atTop
      (nhds (horizActiveAuxPoint a A s)) := by
  rw [horizActiveAuxPoint_eq_II hlt]
  exact tendsto_auxPoint02_horizAuxPointII hh hA hdeg s

/-- When `ℓ_a` is horizontal and `|a 0| = |a 1|`, `nonhorizApprox a t` is eventually
intermediate as `t → ∞`. -/
theorem eventually_isIntermediateLine_nonhorizApprox_of_abs_eq
    {a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (hh : IsHorizontalLine a) (habs : |a 0| = |a 1|) :
    ∀ᶠ t : ℝ in atTop, IsIntermediateLine (nonhorizApprox a t) := by
  have ha0 : a 0 ≠ 0 := horizontal_coord0_ne_zero hh habs.ge
  have ha0_pos : 0 < |a 0| := abs_pos.mpr ha0
  filter_upwards [eventually_gt_atTop (1 / (2 * |a 0|))] with t ht
  have htpos : 0 < t := lt_trans (by positivity) ht
  rw [isIntermediateLine_iff_of_z_eq_one (nonhorizApprox_two a t),
    nonhorizApprox_zero, nonhorizApprox_one, abs_mul, abs_mul, abs_of_pos htpos, habs]
  have hmul : 1 < 2 * (t * |a 1|) := by
    have h1 := mul_lt_mul_of_pos_right ht (by positivity : 0 < 2 * |a 0|)
    rw [div_mul_cancel₀ _ (by positivity), habs] at h1
    linarith
  exact ⟨by linarith, by linarith, by linarith⟩

/-- When `|a 0| = |a 1|`, `nonhorizApprox a t` is eventually intermediate, `(1, 2, s₁)` and
`(0, 2, s₀)` (`s₁ = decide (a 1 < 0)`, `s₀ = decide (a 0 < 0)`) are eventually active auxiliary
points, and `auxPoint12` and `auxPoint02` are eventually finite for every sign `s : Bool`. -/
theorem eventually_active_finite_auxPoints_of_abs_eq
    {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (hh : IsHorizontalLine a)
    (hdeg : IsNondegenerateCone A a) (habs : |a 0| = |a 1|) :
    ∀ᶠ t : ℝ in atTop,
      IsIntermediateLine (nonhorizApprox a t) ∧
        IsActiveAuxPoint (nonhorizApprox a t) 1 2 (decide (a 1 < 0)) ∧
        IsActiveAuxPoint (nonhorizApprox a t) 0 2 (decide (a 0 < 0)) ∧
        (∀ s : Bool,
          IsFiniteAuxPoint (nonhorizApprox a t) A 1 2 s ∧
            IsFiniteAuxPoint (nonhorizApprox a t) A 0 2 s) := by
  have hd : A 0 * a 0 + A 1 * a 1 ≠ 0 := horizontal_dot_ne_zero hh hdeg
  have ha0 : a 0 ≠ 0 := horizontal_coord0_ne_zero hh habs.ge
  have ha1 : a 1 ≠ 0 := horizontal_coord1_ne_zero hh habs.le
  let B := max (max (|A 0 / (A 0 * a 0 + A 1 * a 1)|) (|A 1 / (A 0 * a 0 + A 1 * a 1)|)) 0
  filter_upwards [eventually_isIntermediateLine_nonhorizApprox_of_abs_eq hh habs,
    eventually_gt_atTop B] with t hinter ht
  have htpos : 0 < t := lt_of_le_of_lt (le_max_right _ _) ht
  have ht0 := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) ht
  have ht1 := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) ht
  refine ⟨hinter, ?_, ?_, fun s ↦ ⟨?_, ?_⟩⟩
  · have hadj : AreAdjacentRays (nonhorizApprox a t) 1 true 2 (!decide (a 1 < 0)) := by
      rw [areAdjacentRays_intermediate_one_two (nonhorizApprox_two a t) hinter,
        nonhorizApprox_one, signReal_true, one_mul, signReal_not]
      rcases lt_or_gt_of_ne ha1 with h | h <;> [simp [h]; simp [not_lt.mpr h.le]] <;> nlinarith
    exact (isActiveAuxPoint_iff _ _ _ _).mpr
      ⟨by decide, hadj.1, hadj.2.1, true, !decide (a 1 < 0), hadj, by simp⟩
  · have hadj : AreAdjacentRays (nonhorizApprox a t) 0 true 2 (!decide (a 0 < 0)) := by
      rw [areAdjacentRays_intermediate_zero_two (nonhorizApprox_two a t) hinter,
        nonhorizApprox_zero, signReal_true, one_mul, signReal_not]
      rcases lt_or_gt_of_ne ha0 with h | h <;> [simp [h]; simp [not_lt.mpr h.le]] <;> nlinarith
    exact (isActiveAuxPoint_iff _ _ _ _).mpr
      ⟨by decide, hadj.1, hadj.2.1, true, !decide (a 0 < 0), hadj, by simp⟩
  · rw [isFiniteAuxPoint_iff, auxPointDenom_one_two, auxPoint12Denom_def,
      nonhorizApprox_zero, nonhorizApprox_one]
    intro hz
    have heq : t = -(signReal s * A 1 / (A 0 * a 0 + A 1 * a 1)) := by field_simp [hd]; linarith
    linarith [(le_abs_self _).trans_eq
      (by rw [abs_neg, mul_div_assoc, abs_mul, abs_signReal, one_mul] :
        |-(signReal s * A 1 / (A 0 * a 0 + A 1 * a 1))| = |A 1 / (A 0 * a 0 + A 1 * a 1)|)]
  · rw [isFiniteAuxPoint_iff, auxPointDenom_zero_two, auxPoint02Denom_def,
      nonhorizApprox_zero, nonhorizApprox_one]
    intro hz
    have heq : t = -(signReal s * A 0 / (A 0 * a 0 + A 1 * a 1)) := by field_simp [hd]; linarith
    linarith [(le_abs_self _).trans_eq
      (by rw [abs_neg, mul_div_assoc, abs_mul, abs_signReal, one_mul] :
        |-(signReal s * A 0 / (A 0 * a 0 + A 1 * a 1))| = |A 0 / (A 0 * a 0 + A 1 * a 1)|)]

/-- When `|a 0| = |a 1|`, `auxPoint12` and `auxPoint02` of `nonhorizApprox a t` converge to
`horizAuxPointI` and `horizAuxPointII` for every `s`, their unordered pairs agree with
`{horizActiveAuxPoint a A true, horizActiveAuxPoint a A false}`, and the two active limits
`w^{I, decide (a 1 < 0)}` and `w^{II, decide (a 0 < 0)}` span that same pair. -/
theorem tendsto_auxPoint12_and_auxPoint02_of_abs_eq
    {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (hh : IsHorizontalLine a)
    (hA : A ∈ planeAltParamSpace) (hdeg : IsNondegenerateCone A a) (habs : |a 0| = |a 1|) :
    (∀ s : Bool,
      Tendsto (fun t : ℝ ↦ auxPoint12 (nonhorizApprox a t) A s) atTop
        (nhds (horizAuxPointI a A s)) ∧
      Tendsto (fun t : ℝ ↦ auxPoint02 (nonhorizApprox a t) A s) atTop
        (nhds (horizAuxPointII a A s))) ∧
    ({horizAuxPointI a A true, horizAuxPointI a A false} :
        Set (PiLp 1 (fun _ : Fin 3 ↦ ℝ))) =
      {horizAuxPointII a A true, horizAuxPointII a A false} ∧
    ({horizAuxPointI a A true, horizAuxPointI a A false} :
        Set (PiLp 1 (fun _ : Fin 3 ↦ ℝ))) =
      {horizActiveAuxPoint a A true, horizActiveAuxPoint a A false} ∧
    ({horizAuxPointI a A (decide (a 1 < 0)), horizAuxPointII a A (decide (a 0 < 0))} :
        Set (PiLp 1 (fun _ : Fin 3 ↦ ℝ))) =
      {horizActiveAuxPoint a A true, horizActiveAuxPoint a A false} := by
  have hact_eq : ∀ s, horizActiveAuxPoint a A s = horizAuxPointI a A s :=
    fun s ↦ horizActiveAuxPoint_eq_I habs.ge s
  refine ⟨fun s ↦ ⟨tendsto_auxPoint12_horizAuxPointI hh hA hdeg s,
      tendsto_auxPoint02_horizAuxPointII hh hA hdeg s⟩,
    horizAuxPointI_pair_eq_horizAuxPointII_pair habs, by simp_rw [hact_eq], ?_⟩
  simp_rw [hact_eq]
  rcases abs_eq_abs.mp habs with hpos | hneg
  · rw [hpos, show horizAuxPointII a A (decide (a 1 < 0)) =
        horizAuxPointI a A (!(decide (a 1 < 0))) by
      rw [horizAuxPointI_eq_horizAuxPointII_not_of_eq hpos, Bool.not_not]]
    cases decide (a 1 < 0) <;> simp [Set.pair_comm]
  · have hdec : decide (a 0 < 0) = !(decide (a 1 < 0)) := by
      rw [hneg]
      rcases lt_or_gt_of_ne (horizontal_coord1_ne_zero hh habs.le) with h | h <;> simp [h, h.le]
    rw [hdec, ← horizAuxPointI_eq_horizAuxPointII_of_eq_neg hneg (!(decide (a 1 < 0)))]
    cases decide (a 1 < 0) <;> simp [Set.pair_comm]

end HorizontalLimits

section Section5Witness

/-- Concrete Figure 14 non-vacuity witness for Section 5: `A = (1/2, 1/3, 1)`, `a = (3, 1, 0)`,
`κ = 1` defines a horizontal line, a nondegenerate cone whose section is a hyperbola, and active
auxiliary points `w^{I+} = (-12/11, -15/11, 1)` and `w^{I-} = (-24/11, 3/11, 1)`. -/
theorem horizontal_fig14_witness :
    let A := mkVec3 (1 / 2 : ℝ) (1 / 3) 1
    let a := mkVec3 (3 : ℝ) 1 0
    let κ : ℝ := 1
    IsHorizontalLine a ∧ A ∈ planeAltParamSpace ∧ 0 < κ ∧ IsNondegenerateCone A a ∧
      IsHyperbolaSection (taxicabCone a A κ ∩ slicingPlane) ∧
      horizActiveAuxPoint a A true = mkVec3 (-12 / 11 : ℝ) (-15 / 11) 1 ∧
      horizActiveAuxPoint a A false = mkVec3 (-24 / 11 : ℝ) (3 / 11) 1 := by
  dsimp only
  have ha : IsHorizontalLine (mkVec3 (3 : ℝ) 1 0) :=
    ⟨fun hz ↦ by have h0 := congrArg (· 0) hz; simp at h0, rfl⟩
  have hA : mkVec3 (1 / 2 : ℝ) (1 / 3) 1 ≠ 0 := fun hz ↦ by
    have h2 := congrArg (· 2) hz; simp at h2
  have hdeg : IsNondegenerateCone (mkVec3 (1 / 2 : ℝ) (1 / 3) 1) (mkVec3 (3 : ℝ) 1 0) := by
    rw [isNondegenerateCone_def]; norm_num
  have hle : |(mkVec3 (3 : ℝ) 1 0) 1| ≤ |(mkVec3 (3 : ℝ) 1 0) 0| := by norm_num
  refine ⟨ha, Or.inl rfl, zero_lt_one, hdeg,
    isHyperbolaSection_of_isHorizontalLine ha hA zero_lt_one hdeg, ?_, ?_⟩ <;>
    · rw [horizActiveAuxPoint_eq_I hle]
      ext m; fin_cases m <;> simp <;> norm_num

end Section5Witness

end Papers.arxiv_2207_07865
