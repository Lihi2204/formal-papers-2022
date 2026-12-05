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

public import Papers.arxiv_2210_04374.LambdaGeometry
public import Papers.arxiv_2210_04374.PlanarCones
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine

/-!
# Torricelli Points and Three-Point Solution Sets on $\lambda$-Normed Planes

This module formalizes the planar Torricelli-point theory and the solution-set classification for
three-point configurations on $\lambda$-normed planes with $3 \mid \lambda$, proved under standard
Lean axioms:

* **Torricelli points (`IsTorricelliPoint`)**: planar $120^\circ$ equiangular point predicate,
  automatic separation from vertices (`ne_left`, `ne_mid`, `ne_right`), unit-vector equilibrium
  (`sum_unit_eq_zero`, `isTorricelliPoint_of_sum_unit_eq_zero`), pairwise distinctness
  (`pairwise_ne`), non-collinearity (`not_collinear`), and strict upper bound `< 2 * π / 3` on all
  three triangle angles (`triangle_angles_lt`).
* **Unit-vector normalization (`unitVec`)**: normalized direction `‖x‖⁻¹ • x`, unit-sphere
  membership (`norm_unitVec`, `unitVec_mem_sphere`), and preservation of norming functionals
  (`isNormingFunctional_unitVec_iff`).
* **Three-point Fermat--Torricelli locus when $3 \mid \lambda$**: $2\pi/3$ rotational symmetry of
  `regular2LamPolygon`, simultaneous vertex alignment (`torricelliPoint_vertex_iff_all_vertex`),
  nondegenerate convex polygon locus when normalized displacements avoid vertices
  (`ftSet_lambdaNormedPlane_of_torricelliPoint_not_vertex`), singleton locus `{p}` when they hit
  vertices (`ftSet_lambdaNormedPlane_of_torricelliPoint_vertex`), and the combined dichotomy
  (`ftSet_lambdaNormedPlane_of_torricelliPoint`).
* **Concrete equilateral-triangle examples**: general $3 \mid \lambda$ witnesses and concrete
  regular hexagonal (`lam = 3, r = 1, θ₀ = 0`) equilateral-triangle examples realizing both a
  nondegenerate convex polygon (`exists_three_points_polygon_hexagonal`) and a singleton `{0}`
  (`exists_three_points_singleton_hexagonal`).

## Main declarations

* `Papers.arxiv_2210_04374.IsTorricelliPoint`,
  `Papers.arxiv_2210_04374.isTorricelliPoint_def`,
  `Papers.arxiv_2210_04374.isTorricelliPoint_iff`,
  `Papers.arxiv_2210_04374.IsTorricelliPoint.ne_left`,
  `Papers.arxiv_2210_04374.IsTorricelliPoint.ne_mid`,
  `Papers.arxiv_2210_04374.IsTorricelliPoint.ne_right`,
  `Papers.arxiv_2210_04374.IsTorricelliPoint.sum_unit_eq_zero`,
  `Papers.arxiv_2210_04374.IsTorricelliPoint.pairwise_ne`,
  `Papers.arxiv_2210_04374.IsTorricelliPoint.not_collinear`,
  `Papers.arxiv_2210_04374.IsTorricelliPoint.triangle_angles_lt`,
  `Papers.arxiv_2210_04374.isTorricelliPoint_of_sum_unit_eq_zero`.
* `Papers.arxiv_2210_04374.unitVec`,
  `Papers.arxiv_2210_04374.unitVec_def`,
  `Papers.arxiv_2210_04374.norm_unitVec`,
  `Papers.arxiv_2210_04374.unitVec_mem_sphere`,
  `Papers.arxiv_2210_04374.isNormingFunctional_unitVec_iff`.
* `Papers.arxiv_2210_04374.torricelliPoint_vertex_iff_all_vertex`,
  `Papers.arxiv_2210_04374.ftSet_lambdaNormedPlane_of_torricelliPoint_not_vertex`,
  `Papers.arxiv_2210_04374.ftSet_lambdaNormedPlane_of_torricelliPoint_vertex`,
  `Papers.arxiv_2210_04374.ftSet_lambdaNormedPlane_of_torricelliPoint`.
* `Papers.arxiv_2210_04374.exists_three_points_polygon_of_three_dvd`,
  `Papers.arxiv_2210_04374.exists_three_points_singleton_of_three_dvd`,
  `Papers.arxiv_2210_04374.exists_three_points_polygon_hexagonal`,
  `Papers.arxiv_2210_04374.exists_three_points_singleton_hexagonal`.

## Source correspondence

Formalizes Section 4 (Definition 4.6, Remark 4.7, Proposition 4.8, and regular hexagonal examples)
of `main.tex` (`arXiv:2210.04374`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_04374

open Metric Set
open scoped Real RealInnerProductSpace EuclideanGeometry Pointwise

/-! ### Torricelli points in the Euclidean plane -/

section TorricelliPoint

/-- A point `T` in the Euclidean plane is the Torricelli point of `A, B, C` if the three angles
`∠ A T B`, `∠ B T C`, and `∠ C T A` each equal `2 * π / 3`. -/
def IsTorricelliPoint (A B C T : EuclideanSpace ℝ (Fin 2)) : Prop :=
  EuclideanGeometry.angle A T B = 2 * Real.pi / 3 ∧
    EuclideanGeometry.angle B T C = 2 * Real.pi / 3 ∧
    EuclideanGeometry.angle C T A = 2 * Real.pi / 3

/-- Definitional unfolding of `IsTorricelliPoint`. -/
theorem isTorricelliPoint_def (A B C T : EuclideanSpace ℝ (Fin 2)) :
    IsTorricelliPoint A B C T ↔
      EuclideanGeometry.angle A T B = 2 * Real.pi / 3 ∧
        EuclideanGeometry.angle B T C = 2 * Real.pi / 3 ∧
        EuclideanGeometry.angle C T A = 2 * Real.pi / 3 :=
  Iff.rfl

/-- Characterization of `IsTorricelliPoint` by the three `2 * π / 3` angles at `T`. -/
@[simp, grind =]
theorem isTorricelliPoint_iff {A B C T : EuclideanSpace ℝ (Fin 2)} :
    IsTorricelliPoint A B C T ↔
      EuclideanGeometry.angle A T B = 2 * Real.pi / 3 ∧
        EuclideanGeometry.angle B T C = 2 * Real.pi / 3 ∧
        EuclideanGeometry.angle C T A = 2 * Real.pi / 3 :=
  Iff.rfl

private lemma cos_two_pi_div_three : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]

private lemma sin_two_pi_div_three : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]

private lemma cos_four_pi_div_three : Real.cos (4 * Real.pi / 3) = -(1 / 2) := by
  rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.cos_add_pi, Real.cos_pi_div_three]

private lemma sin_four_pi_div_three : Real.sin (4 * Real.pi / 3) = -(Real.sqrt 3 / 2) := by
  rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.sin_add_pi, Real.sin_pi_div_three]

private lemma areaForm_self (v : EuclideanSpace ℝ (Fin 2)) :
    EuclideanGeometry.stdPlaneOrientation.areaForm v v = 0 := by
  rw [EuclideanGeometry.stdPlaneOrientation_areaForm_apply]; ring

private lemma inner_finTwo_eq (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

private lemma lagrange_areaForm_inner (u v : EuclideanSpace ℝ (Fin 2)) :
    EuclideanGeometry.stdPlaneOrientation.areaForm u v ^ 2 + ⟪u, v⟫ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
  rw [EuclideanGeometry.stdPlaneOrientation_areaForm_apply, inner_finTwo_eq,
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]; ring

private lemma IsTorricelliPoint.rotate {A B C T : EuclideanSpace ℝ (Fin 2)}
    (hT : IsTorricelliPoint A B C T) : IsTorricelliPoint B C A T :=
  ⟨hT.2.1, hT.2.2, hT.1⟩

private lemma IsTorricelliPoint.swap_right {A B C T : EuclideanSpace ℝ (Fin 2)}
    (hT : IsTorricelliPoint A B C T) : IsTorricelliPoint A C B T :=
  ⟨by rw [EuclideanGeometry.angle_comm]; exact hT.2.2,
    by rw [EuclideanGeometry.angle_comm]; exact hT.2.1,
    by rw [EuclideanGeometry.angle_comm]; exact hT.1⟩

/-- The Torricelli point `T` is distinct from `A`. -/
theorem IsTorricelliPoint.ne_left {A B C T : EuclideanSpace ℝ (Fin 2)}
    (hT : IsTorricelliPoint A B C T) : A ≠ T := by
  rintro rfl
  linarith [EuclideanGeometry.angle_self_left A B, hT.1, Real.pi_pos]

/-- The Torricelli point `T` is distinct from `B`. -/
theorem IsTorricelliPoint.ne_mid {A B C T : EuclideanSpace ℝ (Fin 2)}
    (hT : IsTorricelliPoint A B C T) : B ≠ T :=
  hT.rotate.ne_left

/-- The Torricelli point `T` is distinct from `C`. -/
theorem IsTorricelliPoint.ne_right {A B C T : EuclideanSpace ℝ (Fin 2)}
    (hT : IsTorricelliPoint A B C T) : C ≠ T :=
  hT.rotate.rotate.ne_left

private lemma inner_unit_eq_neg_half {X Y T : EuclideanSpace ℝ (Fin 2)}
    (hX : X ≠ T) (hY : Y ≠ T) (hang : EuclideanGeometry.angle X T Y = 2 * Real.pi / 3) :
    ⟪‖X - T‖⁻¹ • (X - T), ‖Y - T‖⁻¹ • (Y - T)⟫ = -(1 / 2) := by
  have hXpos : 0 < ‖X - T‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hX)
  have hYpos : 0 < ‖Y - T‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hY)
  have hcos : ⟪X - T, Y - T⟫ / (‖X - T‖ * ‖Y - T‖) = -(1 / 2) := by
    rw [← InnerProductGeometry.cos_angle]
    have h_eq : InnerProductGeometry.angle (X - T) (Y - T) = 2 * Real.pi / 3 := by
      simpa [EuclideanGeometry.angle, vsub_eq_sub] using hang
    rw [h_eq, cos_two_pi_div_three]
  rw [real_inner_smul_left, real_inner_smul_right]
  calc ‖X - T‖⁻¹ * (‖Y - T‖⁻¹ * ⟪X - T, Y - T⟫)
      = ⟪X - T, Y - T⟫ / (‖X - T‖ * ‖Y - T‖) := by field_simp [hXpos.ne', hYpos.ne']
    _ = -(1 / 2) := hcos

private lemma norm_inv_smul_self {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {v : V} (hv : v ≠ 0) : ‖‖v‖⁻¹ • v‖ = 1 := by
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

/-- At a Torricelli point `T` of `A, B, C`, the three Euclidean unit displacement vectors
`‖A - T‖⁻¹ • (A - T)`, `‖B - T‖⁻¹ • (B - T)`, and `‖C - T‖⁻¹ • (C - T)` sum to zero. -/
theorem IsTorricelliPoint.sum_unit_eq_zero {A B C T : EuclideanSpace ℝ (Fin 2)}
    (hT : IsTorricelliPoint A B C T) :
    ‖A - T‖⁻¹ • (A - T) + ‖B - T‖⁻¹ • (B - T) + ‖C - T‖⁻¹ • (C - T) = 0 := by
  have hu₁ := norm_inv_smul_self (sub_ne_zero.mpr hT.ne_left)
  have hu₂ := norm_inv_smul_self (sub_ne_zero.mpr hT.ne_mid)
  have hu₃ := norm_inv_smul_self (sub_ne_zero.mpr hT.ne_right)
  have h12 := inner_unit_eq_neg_half hT.ne_left hT.ne_mid hT.1
  have h23 := inner_unit_eq_neg_half hT.ne_mid hT.ne_right hT.2.1
  have h13 : ⟪‖A - T‖⁻¹ • (A - T), ‖C - T‖⁻¹ • (C - T)⟫ = -(1 / 2) := by
    rw [real_inner_comm]; exact inner_unit_eq_neg_half hT.ne_right hT.ne_left hT.2.2
  have hsq : ‖‖A - T‖⁻¹ • (A - T) + ‖B - T‖⁻¹ • (B - T) + ‖C - T‖⁻¹ • (C - T)‖ ^ 2 = 0 := by
    rw [norm_add_sq_real, norm_add_sq_real, inner_add_left, hu₁, hu₂, hu₃, h12, h13, h23]
    norm_num
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)

/-- Conversely, if `A, B, C` are all distinct from `T` and the three unit displacement vectors
from `T` sum to zero, then `T` is a Torricelli point for `A, B, C`. -/
theorem isTorricelliPoint_of_sum_unit_eq_zero {A B C T : EuclideanSpace ℝ (Fin 2)}
    (hA : A ≠ T) (hB : B ≠ T) (hC : C ≠ T)
    (hsum : ‖A - T‖⁻¹ • (A - T) + ‖B - T‖⁻¹ • (B - T) + ‖C - T‖⁻¹ • (C - T) = 0) :
    IsTorricelliPoint A B C T := by
  have hu₁ := norm_inv_smul_self (sub_ne_zero.mpr hA)
  have hu₂ := norm_inv_smul_self (sub_ne_zero.mpr hB)
  have hu₃ := norm_inv_smul_self (sub_ne_zero.mpr hC)
  have hang : ∀ {X Y : EuclideanSpace ℝ (Fin 2)} (hX : X ≠ T) (hY : Y ≠ T),
      InnerProductGeometry.angle (‖X - T‖⁻¹ • (X - T)) (‖Y - T‖⁻¹ • (Y - T)) = 2 * Real.pi / 3 →
        EuclideanGeometry.angle X T Y = 2 * Real.pi / 3 := by
    intro X Y hX hY h
    change InnerProductGeometry.angle (X - T) (Y - T) = 2 * Real.pi / 3
    rwa [InnerProductGeometry.angle_smul_left_of_pos _ _
        (inv_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr hX))),
      InnerProductGeometry.angle_smul_right_of_pos _ _
        (inv_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr hY)))] at h
  refine ⟨hang hA hB ?_, hang hB hC ?_, hang hC hA ?_⟩
  · exact angle_eq_two_pi_div_three_of_equal_norm_sum_eq_zero hu₁ hu₂ hu₃ zero_lt_one hsum
  · exact angle_eq_two_pi_div_three_of_equal_norm_sum_eq_zero hu₂ hu₃ hu₁ zero_lt_one
      (by calc _ = ‖A - T‖⁻¹ • (A - T) + ‖B - T‖⁻¹ • (B - T) + ‖C - T‖⁻¹ • (C - T) := by abel
        _ = 0 := hsum)
  · exact angle_eq_two_pi_div_three_of_equal_norm_sum_eq_zero hu₃ hu₁ hu₂ zero_lt_one
      (by calc _ = ‖A - T‖⁻¹ • (A - T) + ‖B - T‖⁻¹ • (B - T) + ‖C - T‖⁻¹ • (C - T) := by abel
        _ = 0 := hsum)

/-- The vertices `A, B, C` admitting a Torricelli point are pairwise distinct. -/
theorem IsTorricelliPoint.pairwise_ne {A B C T : EuclideanSpace ℝ (Fin 2)}
    (hT : IsTorricelliPoint A B C T) : A ≠ B ∧ B ≠ C ∧ A ≠ C :=
  ⟨fun h ↦ by
      subst h; linarith [EuclideanGeometry.angle_self_of_ne hT.ne_left, hT.1, Real.pi_pos],
   fun h ↦ by
      subst h; linarith [EuclideanGeometry.angle_self_of_ne hT.ne_mid, hT.2.1, Real.pi_pos],
   fun h ↦ by
      subst h; linarith [EuclideanGeometry.angle_self_of_ne hT.ne_left, hT.2.2, Real.pi_pos]⟩

/-- Three points admitting a Torricelli point are not collinear. -/
theorem IsTorricelliPoint.not_collinear {A B C T : EuclideanSpace ℝ (Fin 2)}
    (hT : IsTorricelliPoint A B C T) :
    ¬ Collinear ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2))) := by
  have ha : 0 < ‖A - T‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hT.ne_left)
  have hb : 0 < ‖B - T‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hT.ne_mid)
  have hc : 0 < ‖C - T‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hT.ne_right)
  generalize hu₁ : ‖A - T‖⁻¹ • (A - T) = u₁, hu₂ : ‖B - T‖⁻¹ • (B - T) = u₂,
    hu₃ : ‖C - T‖⁻¹ • (C - T) = u₃
  have hnu₁ : ‖u₁‖ = 1 := hu₁ ▸ norm_inv_smul_self (sub_ne_zero.mpr hT.ne_left)
  have hnu₂ : ‖u₂‖ = 1 := hu₂ ▸ norm_inv_smul_self (sub_ne_zero.mpr hT.ne_mid)
  have h12 : ⟪u₁, u₂⟫ = -(1 / 2) := hu₁ ▸ hu₂ ▸ inner_unit_eq_neg_half hT.ne_left hT.ne_mid hT.1
  have hsum : u₁ + u₂ + u₃ = 0 := hu₁ ▸ hu₂ ▸ hu₃ ▸ hT.sum_unit_eq_zero
  have hBA : B - A = ‖B - T‖ • u₂ - ‖A - T‖ • u₁ := by
    rw [← hu₁, ← hu₂, smul_inv_smul₀ ha.ne', smul_inv_smul₀ hb.ne', sub_sub_sub_cancel_right]
  have hCA : C - A = -(‖A - T‖ + ‖C - T‖) • u₁ - ‖C - T‖ • u₂ := by
    have hAT : A - T = ‖A - T‖ • u₁ := by rw [← hu₁, smul_inv_smul₀ ha.ne']
    have hCT : C - T = ‖C - T‖ • (-(u₁ + u₂)) := by
      rw [← eq_neg_of_add_eq_zero_right hsum, ← hu₃, smul_inv_smul₀ hc.ne']
    calc C - A = (C - T) - (A - T) := (sub_sub_sub_cancel_right C A T).symm
      _ = ‖C - T‖ • (-(u₁ + u₂)) - ‖A - T‖ • u₁ := by conv_lhs => rw [hCT, hAT]
      _ = -(‖A - T‖ + ‖C - T‖) • u₁ - ‖C - T‖ • u₂ := by module
  have harea_u : EuclideanGeometry.stdPlaneOrientation.areaForm u₁ u₂ ≠ 0 := fun h0 ↦ by
    have hlag := lagrange_areaForm_inner u₁ u₂; rw [h0, h12, hnu₁, hnu₂] at hlag; norm_num at hlag
  have harea_ne : EuclideanGeometry.stdPlaneOrientation.areaForm (B - A) (C - A) ≠ 0 := by
    have htri : EuclideanGeometry.stdPlaneOrientation.areaForm (B - A) (C - A) =
        (‖A - T‖ * ‖B - T‖ + ‖B - T‖ * ‖C - T‖ + ‖C - T‖ * ‖A - T‖) *
          EuclideanGeometry.stdPlaneOrientation.areaForm u₁ u₂ := by
      rw [hBA, hCA]
      simp only [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
        areaForm_self, Orientation.areaForm_swap EuclideanGeometry.stdPlaneOrientation u₂ u₁]
      ring
    rw [htri]; exact mul_ne_zero (by positivity) harea_u
  intro hcol
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem (by simp : A ∈ ({A, B, C} : Set _))).mp hcol
  obtain ⟨r₁, hr₁⟩ := hv B (by simp)
  obtain ⟨r₂, hr₂⟩ := hv C (by simp)
  rw [show B - A = r₁ • v by rw [hr₁, vadd_eq_add, add_sub_cancel_right],
    show C - A = r₂ • v by rw [hr₂, vadd_eq_add, add_sub_cancel_right], map_smul, map_smul,
    LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, areaForm_self, mul_zero, mul_zero] at harea_ne
  exact harea_ne rfl

private lemma angle_left_lt_aux {a b c : ℝ} {u₁ u₂ u₃ : EuclideanSpace ℝ (Fin 2)}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1) (hu₃ : ‖u₃‖ = 1)
    (h12 : ⟪u₁, u₂⟫ = -(1 / 2)) (h23 : ⟪u₂, u₃⟫ = -(1 / 2)) (h31 : ⟪u₃, u₁⟫ = -(1 / 2)) :
    InnerProductGeometry.angle (b • u₂ - a • u₁) (c • u₃ - a • u₁) < 2 * Real.pi / 3 := by
  have h21 : ⟪u₂, u₁⟫ = -(1 / 2) := by rw [real_inner_comm, h12]
  have h13 : ⟪u₁, u₃⟫ = -(1 / 2) := by rw [real_inner_comm, h31]
  have hBA_sq : ‖b • u₂ - a • u₁‖ ^ 2 = a ^ 2 + a * b + b ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha.le,
      Real.norm_of_nonneg hb.le, hu₁, hu₂, real_inner_smul_left, real_inner_smul_right, h21]; ring
  have hCA_sq : ‖c • u₃ - a • u₁‖ ^ 2 = a ^ 2 + a * c + c ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha.le,
      Real.norm_of_nonneg hc.le, hu₁, hu₃, real_inner_smul_left, real_inner_smul_right, h31]; ring
  have hinner : 2 * ⟪b • u₂ - a • u₁, c • u₃ - a • u₁⟫ = 2 * a ^ 2 + a * b + a * c - b * c := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hu₁, h23, h21, h13]; ring
  have hprod_pos : 0 < ‖b • u₂ - a • u₁‖ * ‖c • u₃ - a • u₁‖ :=
    mul_pos ((norm_nonneg _).lt_of_ne' (sq_pos_iff.mp (by rw [hBA_sq]; positivity)))
      ((norm_nonneg _).lt_of_ne' (sq_pos_iff.mp (by rw [hCA_sq]; positivity)))
  have hstrict : -(‖b • u₂ - a • u₁‖ * ‖c • u₃ - a • u₁‖) <
      2 * ⟪b • u₂ - a • u₁, c • u₃ - a • u₁⟫ := by
    by_cases hsign : 0 ≤ 2 * a ^ 2 + a * b + a * c - b * c
    · linarith
    · push Not at hsign
      have hsq_diff : (‖b • u₂ - a • u₁‖ * ‖c • u₃ - a • u₁‖) ^ 2 -
          (b * c - (2 * a ^ 2 + a * b + a * c)) ^ 2 = 3 * a * (a + b + c) * (b * c - a ^ 2) := by
        rw [mul_pow, hBA_sq, hCA_sq]; ring
      have hpos : 0 < 3 * a * (a + b + c) * (b * c - a ^ 2) := by
        have : 0 < b * c - a ^ 2 := by nlinarith
        positivity
      have hlt : b * c - (2 * a ^ 2 + a * b + a * c) < ‖b • u₂ - a • u₁‖ * ‖c • u₃ - a • u₁‖ := by
        by_contra! hge; linarith [pow_le_pow_left₀ hprod_pos.le hge 2]
      linarith
  have hcos_lt : Real.cos (2 * Real.pi / 3) <
      Real.cos (InnerProductGeometry.angle (b • u₂ - a • u₁) (c • u₃ - a • u₁)) := by
    rw [cos_two_pi_div_three, InnerProductGeometry.cos_angle, lt_div_iff₀ hprod_pos]; linarith
  by_contra! hge
  linarith [Real.strictAntiOn_cos.antitoneOn ⟨by positivity, by linarith [Real.pi_pos]⟩
    ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩ hge]

private lemma IsTorricelliPoint.angle_left_lt {A B C T : EuclideanSpace ℝ (Fin 2)}
    (hT : IsTorricelliPoint A B C T) : EuclideanGeometry.angle B A C < 2 * Real.pi / 3 := by
  have ha : 0 < ‖A - T‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hT.ne_left)
  have hb : 0 < ‖B - T‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hT.ne_mid)
  have hc : 0 < ‖C - T‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hT.ne_right)
  change InnerProductGeometry.angle (B - A) (C - A) < 2 * Real.pi / 3
  rw [show B - A = ‖B - T‖ • (‖B - T‖⁻¹ • (B - T)) - ‖A - T‖ • (‖A - T‖⁻¹ • (A - T)) by
      rw [smul_inv_smul₀ hb.ne', smul_inv_smul₀ ha.ne', sub_sub_sub_cancel_right],
    show C - A = ‖C - T‖ • (‖C - T‖⁻¹ • (C - T)) - ‖A - T‖ • (‖A - T‖⁻¹ • (A - T)) by
      rw [smul_inv_smul₀ hc.ne', smul_inv_smul₀ ha.ne', sub_sub_sub_cancel_right]]
  exact angle_left_lt_aux ha hb hc
    (norm_inv_smul_self (sub_ne_zero.mpr hT.ne_left))
    (norm_inv_smul_self (sub_ne_zero.mpr hT.ne_mid))
    (norm_inv_smul_self (sub_ne_zero.mpr hT.ne_right))
    (inner_unit_eq_neg_half hT.ne_left hT.ne_mid hT.1)
    (inner_unit_eq_neg_half hT.ne_mid hT.ne_right hT.2.1)
    (inner_unit_eq_neg_half hT.ne_right hT.ne_left hT.2.2)

/-- All three interior angles of a triangle admitting a Torricelli point are strictly less than
`2 * π / 3`. -/
theorem IsTorricelliPoint.triangle_angles_lt {A B C T : EuclideanSpace ℝ (Fin 2)}
    (hT : IsTorricelliPoint A B C T) :
    EuclideanGeometry.angle B A C < 2 * Real.pi / 3 ∧
      EuclideanGeometry.angle C B A < 2 * Real.pi / 3 ∧
      EuclideanGeometry.angle A C B < 2 * Real.pi / 3 :=
  ⟨hT.angle_left_lt, hT.rotate.angle_left_lt, hT.rotate.rotate.angle_left_lt⟩

end TorricelliPoint

/-! ### Unit-vector normalization -/

section UnitVector

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Normalized direction `‖x‖⁻¹ • x` of a vector `x` in a real normed space. -/
noncomputable def unitVec (x : E) : E :=
  ‖x‖⁻¹ • x

/-- Definitional unfolding of `unitVec`. -/
theorem unitVec_def (x : E) : unitVec x = ‖x‖⁻¹ • x :=
  rfl

/-- Every nonzero vector `x` normalizes to a vector of norm `1`. -/
theorem norm_unitVec {x : E} (hx : x ≠ 0) : ‖unitVec x‖ = 1 := by
  rw [unitVec_def, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

/-- Every nonzero vector `x` normalizes into the unit sphere `Metric.sphere 0 1`. -/
theorem unitVec_mem_sphere {x : E} (hx : x ≠ 0) : unitVec x ∈ Metric.sphere (0 : E) 1 := by
  rw [mem_sphere_zero_iff_norm]
  exact norm_unitVec hx

/-- A continuous linear functional is norming for `unitVec x` if and only if it is norming for
the nonzero vector `x`. -/
theorem isNormingFunctional_unitVec_iff {φ : StrongDual ℝ E} {x : E} (hx : x ≠ 0) :
    IsNormingFunctional φ (unitVec x) ↔ IsNormingFunctional φ x := by
  rw [unitVec_def]
  exact isNormingFunctional_smul_pos (inv_pos.mpr (norm_pos_iff.mpr hx))

end UnitVector

/-! ### Planar $2\pi/3$-rotation symmetry and supporting-cone geometry -/

section RotationAndConeHelpers

private noncomputable def rot2D (φ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  !₂[Real.cos φ * v 0 - Real.sin φ * v 1, Real.sin φ * v 0 + Real.cos φ * v 1]

private lemma rot2D_add (φ : ℝ) (u v : EuclideanSpace ℝ (Fin 2)) :
    rot2D φ (u + v) = rot2D φ u + rot2D φ v := by
  ext i; fin_cases i <;> dsimp [rot2D] <;> ring

private lemma rot2D_smul (φ c : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    rot2D φ (c • v) = c • rot2D φ v := by
  ext i; fin_cases i <;> dsimp [rot2D] <;> ring

private lemma rot2D_add_angle (φ ψ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    rot2D (φ + ψ) v = rot2D φ (rot2D ψ v) := by
  ext i; fin_cases i
  · dsimp [rot2D]; rw [Real.cos_add, Real.sin_add]; ring
  · dsimp [rot2D]; rw [Real.cos_add, Real.sin_add]; ring

private lemma rot2D_polar (φ R α : ℝ) :
    rot2D φ !₂[R * Real.cos α, R * Real.sin α] =
      !₂[R * Real.cos (α + φ), R * Real.sin (α + φ)] := by
  ext i; fin_cases i
  · dsimp [rot2D]; rw [Real.cos_add]; ring
  · dsimp [rot2D]; rw [Real.sin_add]; ring

private lemma rot2D_sum_third (v : EuclideanSpace ℝ (Fin 2)) :
    v + rot2D (2 * Real.pi / 3) v + rot2D (4 * Real.pi / 3) v = 0 := by
  ext i; fin_cases i <;> dsimp [rot2D] <;>
    rw [cos_two_pi_div_three, sin_two_pi_div_three, cos_four_pi_div_three,
      sin_four_pi_div_three] <;> ring

private lemma rot2D_four_pi_div_three_eq (v : EuclideanSpace ℝ (Fin 2)) :
    rot2D (4 * Real.pi / 3) v = rot2D (2 * Real.pi / 3) (rot2D (2 * Real.pi / 3) v) := by
  rw [← rot2D_add_angle]; congr 1; ring

private lemma rot2D_triple (v : EuclideanSpace ℝ (Fin 2)) :
    rot2D (2 * Real.pi / 3) (rot2D (2 * Real.pi / 3) (rot2D (2 * Real.pi / 3) v)) = v := by
  rw [← rot2D_add_angle, ← rot2D_add_angle,
    show 2 * Real.pi / 3 + 2 * Real.pi / 3 + 2 * Real.pi / 3 = 2 * Real.pi by ring]
  ext i; fin_cases i <;> simp [rot2D]

private lemma areaForm_self_rot2D_two_pi_div_three (v : EuclideanSpace ℝ (Fin 2)) :
    EuclideanGeometry.stdPlaneOrientation.areaForm v (rot2D (2 * Real.pi / 3) v) =
      (Real.sqrt 3 / 2) * ‖v‖ ^ 2 := by
  rw [EuclideanGeometry.stdPlaneOrientation_areaForm_apply, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_two]
  dsimp [rot2D]; rw [cos_two_pi_div_three, sin_two_pi_div_three]; simp only [sq_abs]; ring

private lemma unit_sum_zero_rot2D {u₁ u₂ u₃ : EuclideanSpace ℝ (Fin 2)}
    (h1 : ‖u₁‖ = 1) (h2 : ‖u₂‖ = 1) (h3 : ‖u₃‖ = 1) (hsum : u₁ + u₂ + u₃ = 0) :
    (u₂ = rot2D (2 * Real.pi / 3) u₁ ∧ u₃ = rot2D (4 * Real.pi / 3) u₁) ∨
      (u₂ = rot2D (4 * Real.pi / 3) u₁ ∧ u₃ = rot2D (2 * Real.pi / 3) u₁) := by
  have hin : ⟪u₁, u₂⟫ = -(1 / 2) := by
    simpa using inner_eq_neg_half_mul_sq_of_equal_norm_sum_eq_zero h1 h2 h3 hsum
  set s : ℝ := EuclideanGeometry.stdPlaneOrientation.areaForm u₁ u₂
  have hs_sq : s ^ 2 = (Real.sqrt 3 / 2) ^ 2 := by
    have hlag := lagrange_areaForm_inner u₁ u₂
    rw [hin, h1, h2] at hlag; rw [div_pow, Real.sq_sqrt (by norm_num)]; linarith
  have hu₁_sq : u₁ 0 ^ 2 + u₁ 1 ^ 2 = 1 := by
    have hsq : ‖u₁‖ ^ 2 = 1 := by rw [h1, one_pow]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hsq
    simpa [Real.norm_eq_abs, sq_abs] using hsq
  have hdot : u₁ 0 * u₂ 0 + u₁ 1 * u₂ 1 = -(1 / 2) := by rwa [inner_finTwo_eq] at hin
  have hdet : u₁ 0 * u₂ 1 - u₁ 1 * u₂ 0 = s :=
    (EuclideanGeometry.stdPlaneOrientation_areaForm_apply u₁ u₂).symm
  have h0 : u₂ 0 = -(1 / 2) * u₁ 0 - s * u₁ 1 := by
    linear_combination -u₂ 0 * hu₁_sq + u₁ 0 * hdot - u₁ 1 * hdet
  have h1' : u₂ 1 = s * u₁ 0 + -(1 / 2) * u₁ 1 := by
    linear_combination -u₂ 1 * hu₁_sq + u₁ 0 * hdet + u₁ 1 * hdot
  have hu₃_eq : u₃ = -(u₁ + u₂) := eq_neg_of_add_eq_zero_right hsum
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs_sq with hs | hs
  · left
    have h2' : u₂ = rot2D (2 * Real.pi / 3) u₁ := by
      ext i; fin_cases i
      · dsimp [rot2D]; rw [h0, hs, cos_two_pi_div_three, sin_two_pi_div_three]
      · dsimp [rot2D]; rw [h1', hs, cos_two_pi_div_three, sin_two_pi_div_three]
    have hrot := rot2D_sum_third u₁; rw [← h2'] at hrot
    exact ⟨h2', hu₃_eq.trans (eq_neg_of_add_eq_zero_right hrot).symm⟩
  · right
    have h2' : u₂ = rot2D (4 * Real.pi / 3) u₁ := by
      ext i; fin_cases i
      · dsimp [rot2D]; rw [h0, hs, cos_four_pi_div_three, sin_four_pi_div_three]
      · dsimp [rot2D]; rw [h1', hs, cos_four_pi_div_three, sin_four_pi_div_three]
    have hrot := rot2D_sum_third u₁; rw [← h2'] at hrot
    have hrot' : u₁ + u₂ + rot2D (2 * Real.pi / 3) u₁ = 0 := by
      rw [add_assoc, add_comm u₂, ← add_assoc]; exact hrot
    exact ⟨h2', hu₃_eq.trans (eq_neg_of_add_eq_zero_right hrot').symm⟩

private def shift3 {lam : ℕ} (hlam : 2 ≤ lam) (k : Fin (2 * lam)) : Fin (2 * lam) :=
  k + ⟨2 * lam / 3, by omega⟩

private lemma cos_sin_shift3 {lam : ℕ} (hlam : 2 ≤ lam) (hdiv : 3 ∣ lam) (c : ℝ)
    (k : Fin (2 * lam)) :
    Real.cos (c + 2 * Real.pi * ((shift3 hlam k : ℕ) : ℝ) / (2 * (lam : ℝ))) =
        Real.cos (c + 2 * Real.pi * (k : ℕ) / (2 * (lam : ℝ)) + 2 * Real.pi / 3) ∧
      Real.sin (c + 2 * Real.pi * ((shift3 hlam k : ℕ) : ℝ) / (2 * (lam : ℝ))) =
        Real.sin (c + 2 * Real.pi * (k : ℕ) / (2 * (lam : ℝ)) + 2 * Real.pi / 3) := by
  obtain ⟨q, hq⟩ := hdiv
  have hlam_r : (lam : ℝ) = 3 * (q : ℝ) := by exact_mod_cast hq
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlt := k.isLt
  by_cases hsum : (k : ℕ) + 2 * lam / 3 < 2 * lam
  · have hval : (shift3 hlam k : ℕ) = (k : ℕ) + 2 * q := by
      change ((k : ℕ) + 2 * lam / 3) % (2 * lam) = _; rw [Nat.mod_eq_of_lt hsum]; omega
    have hang : c + 2 * Real.pi * ((shift3 hlam k : ℕ) : ℝ) / (2 * (lam : ℝ)) =
        c + 2 * Real.pi * (k : ℕ) / (2 * (lam : ℝ)) + 2 * Real.pi / 3 := by
      rw [hval, hlam_r]; push_cast; field_simp [hq_ne]; ring
    rw [hang]; exact ⟨rfl, rfl⟩
  · have hval : (shift3 hlam k : ℕ) + 6 * q = (k : ℕ) + 2 * q := by
      have hge : 2 * lam ≤ (k : ℕ) + 2 * lam / 3 := Nat.le_of_not_lt hsum
      have hmod : ((k : ℕ) + 2 * lam / 3) % (2 * lam) = (k : ℕ) + 2 * lam / 3 - 2 * lam := by
        rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
      change ((k : ℕ) + 2 * lam / 3) % (2 * lam) + 6 * q = _; omega
    have hval_r : ((shift3 hlam k : ℕ) : ℝ) = (k : ℝ) + 2 * (q : ℝ) - 6 * (q : ℝ) := by
      have : ((shift3 hlam k : ℕ) : ℝ) + 6 * (q : ℝ) = (k : ℝ) + 2 * (q : ℝ) := by
        exact_mod_cast hval
      linarith
    have hang : c + 2 * Real.pi * ((shift3 hlam k : ℕ) : ℝ) / (2 * (lam : ℝ)) =
        (c + 2 * Real.pi * (k : ℕ) / (2 * (lam : ℝ)) + 2 * Real.pi / 3) - 2 * Real.pi := by
      rw [hval_r, hlam_r]; field_simp [hq_ne]; ring
    rw [hang, Real.cos_sub_two_pi, Real.sin_sub_two_pi]; exact ⟨rfl, rfl⟩

private lemma rot2D_regular2LamPolygon {lam : ℕ} (hlam : 2 ≤ lam) (hdiv : 3 ∣ lam)
    (r θ₀ : ℝ) (k : Fin (2 * lam)) :
    rot2D (2 * Real.pi / 3) (regular2LamPolygon lam r θ₀ k) =
      regular2LamPolygon lam r θ₀ (shift3 hlam k) := by
  have hpol : ∀ j : Fin (2 * lam), regular2LamPolygon lam r θ₀ j =
      !₂[r / Real.cos (Real.pi / (2 * lam)) * Real.cos (θ₀ + 2 * Real.pi * (j : ℕ) / (2 * lam)),
         r / Real.cos (Real.pi / (2 * lam)) * Real.sin (θ₀ + 2 * Real.pi * (j : ℕ) / (2 * lam))] :=
    fun j ↦ by ext i; fin_cases i <;> simp [regular2LamPolygon_apply]
  obtain ⟨hcos, hsin⟩ := cos_sin_shift3 hlam hdiv θ₀ k
  rw [hpol k, rot2D_polar, hpol (shift3 hlam k), hcos, hsin]

private lemma rot2D_edgeOutwardNormal {lam : ℕ} (hlam : 2 ≤ lam) (hdiv : 3 ∣ lam)
    (θ₀ : ℝ) (k : Fin (2 * lam)) :
    rot2D (2 * Real.pi / 3) (edgeOutwardNormal lam θ₀ k) =
      edgeOutwardNormal lam θ₀ (shift3 hlam k) := by
  have hpol : ∀ j : Fin (2 * lam), edgeOutwardNormal lam θ₀ j =
      !₂[1 * Real.cos (θ₀ + Real.pi / (2 * lam) + 2 * Real.pi * (j : ℕ) / (2 * lam)),
         1 * Real.sin (θ₀ + Real.pi / (2 * lam) + 2 * Real.pi * (j : ℕ) / (2 * lam))] :=
    fun j ↦ by ext i; fin_cases i <;> simp [edgeOutwardNormal_apply]
  obtain ⟨hcos, hsin⟩ := cos_sin_shift3 hlam hdiv (θ₀ + Real.pi / (2 * (lam : ℝ))) k
  rw [hpol k, rot2D_polar, hpol (shift3 hlam k), hcos, hsin]

private lemma sum_shift3_regular2LamPolygon {lam : ℕ} (hlam : 2 ≤ lam) (hdiv : 3 ∣ lam)
    (r θ₀ : ℝ) (k : Fin (2 * lam)) :
    regular2LamPolygon lam r θ₀ k + regular2LamPolygon lam r θ₀ (shift3 hlam k) +
      regular2LamPolygon lam r θ₀ (shift3 hlam (shift3 hlam k)) = 0 := by
  rw [← rot2D_regular2LamPolygon hlam hdiv r θ₀ k,
    ← rot2D_regular2LamPolygon hlam hdiv r θ₀ (shift3 hlam k),
    ← rot2D_regular2LamPolygon hlam hdiv r θ₀ k, ← rot2D_four_pi_div_three_eq]
  exact rot2D_sum_third _

private lemma sum_shift3_edgeOutwardNormal {lam : ℕ} (hlam : 2 ≤ lam) (hdiv : 3 ∣ lam)
    (θ₀ : ℝ) (k : Fin (2 * lam)) :
    edgeOutwardNormal lam θ₀ k + edgeOutwardNormal lam θ₀ (shift3 hlam k) +
      edgeOutwardNormal lam θ₀ (shift3 hlam (shift3 hlam k)) = 0 := by
  rw [← rot2D_edgeOutwardNormal hlam hdiv θ₀ k,
    ← rot2D_edgeOutwardNormal hlam hdiv θ₀ (shift3 hlam k),
    ← rot2D_edgeOutwardNormal hlam hdiv θ₀ k, ← rot2D_four_pi_div_three_eq]
  exact rot2D_sum_third _

private lemma shift3_finRotate {lam : ℕ} (hlam : 2 ≤ lam) (k : Fin (2 * lam)) :
    shift3 hlam (finRotate (2 * lam) k) = finRotate (2 * lam) (shift3 hlam k) := by
  have h1 : ∀ j : Fin (2 * lam), (finRotate (2 * lam) j : ℕ) = ((j : ℕ) + 1) % (2 * lam) := by
    intro j; rw [Fin.coe_finRotate_eq_ite]
    split_ifs with hj
    · rw [hj, Nat.mod_self]
    · have := j.isLt; exact (Nat.mod_eq_of_lt (by omega)).symm
  ext
  change (((finRotate (2 * lam) k : ℕ) + 2 * lam / 3) % (2 * lam)) =
    (finRotate (2 * lam) (shift3 hlam k) : ℕ)
  rw [h1 k, h1 (shift3 hlam k)]
  change ((((k : ℕ) + 1) % (2 * lam) + 2 * lam / 3) % (2 * lam)) =
    (((k : ℕ) + 2 * lam / 3) % (2 * lam) + 1) % (2 * lam)
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  conv_rhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  congr 1; omega

private lemma edgeSupportDual_sum_shift3 {lam : ℕ} (hlam : 2 ≤ lam) (hdiv : 3 ∣ lam)
    {r : ℝ} (hr : 0 < r) (θ₀ : ℝ) (k : Fin (2 * lam)) :
    edgeSupportDual hlam hr θ₀ k + edgeSupportDual hlam hr θ₀ (shift3 hlam k) +
      edgeSupportDual hlam hr θ₀ (shift3 hlam (shift3 hlam k)) = 0 := by
  ext x
  simp only [add_apply, zero_apply, edgeSupportDual_apply]
  rw [← mul_add, ← mul_add, ← inner_add_left, ← inner_add_left,
    sum_shift3_edgeOutwardNormal hlam hdiv θ₀ k, inner_zero_left, mul_zero]

private lemma rot2D_mem_lambdaNormBall {lam : ℕ} (hlam : 2 ≤ lam) (hdiv : 3 ∣ lam)
    (r θ₀ : ℝ) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ lambdaNormBall lam r θ₀) :
    rot2D (2 * Real.pi / 3) x ∈ lambdaNormBall lam r θ₀ := by
  have hsub : (regular2LamPolygon lam r θ₀).hull ℝ ⊆
      {y | rot2D (2 * Real.pi / 3) y ∈ (regular2LamPolygon lam r θ₀).hull ℝ} := by
    rw [Polygon.hull_def]
    refine convexHull_min ?_ fun u hu v hv a b ha hb hab ↦ ?_
    · rintro _ ⟨k, rfl⟩
      change rot2D (2 * Real.pi / 3) (regular2LamPolygon lam r θ₀ k) ∈
        (regular2LamPolygon lam r θ₀).hull ℝ
      rw [rot2D_regular2LamPolygon hlam hdiv r θ₀ k]
      exact (regular2LamPolygon lam r θ₀).apply_mem_hull ℝ (shift3 hlam k)
    · change rot2D (2 * Real.pi / 3) (a • u + b • v) ∈ (regular2LamPolygon lam r θ₀).hull ℝ
      rw [rot2D_add, rot2D_smul, rot2D_smul]
      exact ((regular2LamPolygon lam r θ₀).convex_hull ℝ) hu hv ha hb hab
  exact hsub hx

private lemma gauge_rot2D_two_pi_div_three {lam : ℕ} (hlam : 2 ≤ lam) (hdiv : 3 ∣ lam)
    (r θ₀ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    gauge (lambdaNormBall lam r θ₀) (rot2D (2 * Real.pi / 3) x) =
      gauge (lambdaNormBall lam r θ₀) x := by
  have hrot := fun {y} hy ↦ rot2D_mem_lambdaNormBall hlam hdiv r θ₀ (x := y) hy
  have hset : {t : ℝ | 0 < t ∧ rot2D (2 * Real.pi / 3) x ∈ t • lambdaNormBall lam r θ₀} =
      {t : ℝ | 0 < t ∧ x ∈ t • lambdaNormBall lam r θ₀} := by
    ext t; simp only [Set.mem_ofPred_eq, Set.mem_smul_set]
    refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
    · rintro ⟨k, hk, hkx⟩
      exact ⟨rot2D (2 * Real.pi / 3) (rot2D (2 * Real.pi / 3) k), hrot (hrot hk), by
        rw [← rot2D_smul, ← rot2D_smul, hkx, rot2D_triple]⟩
    · rintro ⟨k, hk, hkx⟩
      exact ⟨rot2D (2 * Real.pi / 3) k, hrot hk, by rw [← rot2D_smul, hkx]⟩
  simp only [gauge, hset]

private lemma unitVec_rot2D_of_unit {lam : ℕ} (hlam : 2 ≤ lam) (hdiv : 3 ∣ lam)
    {r : ℝ} (hr : 0 < r) (θ₀ : ℝ) {x y : LambdaNormedPlane lam hlam r hr θ₀}
    (hx : x.ofMinkowski ≠ 0) (hy : y.ofMinkowski ≠ 0)
    (hrot : ‖y.ofMinkowski‖⁻¹ • y.ofMinkowski =
      rot2D (2 * Real.pi / 3) (‖x.ofMinkowski‖⁻¹ • x.ofMinkowski)) :
    (unitVec y).ofMinkowski = rot2D (2 * Real.pi / 3) (unitVec x).ofMinkowski := by
  have hx_e : 0 < ‖x.ofMinkowski‖ := norm_pos_iff.mpr hx
  have hy_e : 0 < ‖y.ofMinkowski‖ := norm_pos_iff.mpr hy
  have hc : 0 < ‖y.ofMinkowski‖ / ‖x.ofMinkowski‖ := div_pos hy_e hx_e
  have hraw : y.ofMinkowski =
      (‖y.ofMinkowski‖ / ‖x.ofMinkowski‖) • rot2D (2 * Real.pi / 3) x.ofMinkowski := by
    calc y.ofMinkowski = ‖y.ofMinkowski‖ • (‖y.ofMinkowski‖⁻¹ • y.ofMinkowski) :=
          (smul_inv_smul₀ hy_e.ne' _).symm
      _ = ‖y.ofMinkowski‖ • rot2D (2 * Real.pi / 3) (‖x.ofMinkowski‖⁻¹ • x.ofMinkowski) := by
          rw [hrot]
      _ = (‖y.ofMinkowski‖ / ‖x.ofMinkowski‖) • rot2D (2 * Real.pi / 3) x.ofMinkowski := by
          rw [rot2D_smul, smul_smul, ← div_eq_mul_inv]
  generalize ‖y.ofMinkowski‖ / ‖x.ofMinkowski‖ = c at hc hraw
  have hny : ‖y‖ = c * ‖x‖ := by
    rw [Convex.MinkowskiNormedSpace.norm_eq_gauge, hraw,
      (isCenteredSymmetricConvexBody_lambdaNormBall hlam hr θ₀).gauge_smul, abs_of_pos hc,
      gauge_rot2D_two_pi_div_three hlam hdiv r θ₀, ← Convex.MinkowskiNormedSpace.norm_eq_gauge]
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr (fun h ↦ hx (by simp [h]))
  rw [unitVec_def, unitVec_def, Convex.MinkowskiNormedSpace.ofMinkowski_smul,
    Convex.MinkowskiNormedSpace.ofMinkowski_smul, hny, hraw, smul_smul, rot2D_smul]
  congr 1; field_simp [hc.ne', hx_pos.ne']

private lemma torricelliPoint_unitVec_rot2D {lam : ℕ} (hlam : 2 ≤ lam) (hdiv : 3 ∣ lam)
    {r : ℝ} (hr : 0 < r) (θ₀ : ℝ) {x₁ x₂ x₃ p : LambdaNormedPlane lam hlam r hr θ₀}
    (hT : IsTorricelliPoint x₁.ofMinkowski x₂.ofMinkowski x₃.ofMinkowski p.ofMinkowski) :
    ((unitVec (x₂ - p)).ofMinkowski = rot2D (2 * Real.pi / 3) (unitVec (x₁ - p)).ofMinkowski ∧
      (unitVec (x₃ - p)).ofMinkowski = rot2D (4 * Real.pi / 3) (unitVec (x₁ - p)).ofMinkowski) ∨
    ((unitVec (x₂ - p)).ofMinkowski = rot2D (4 * Real.pi / 3) (unitVec (x₁ - p)).ofMinkowski ∧
      (unitVec (x₃ - p)).ofMinkowski = rot2D (2 * Real.pi / 3) (unitVec (x₁ - p)).ofMinkowski) := by
  have hx₁ : (x₁ - p).ofMinkowski ≠ 0 := sub_ne_zero.mpr hT.ne_left
  have hx₂ : (x₂ - p).ofMinkowski ≠ 0 := sub_ne_zero.mpr hT.ne_mid
  have hx₃ : (x₃ - p).ofMinkowski ≠ 0 := sub_ne_zero.mpr hT.ne_right
  rcases unit_sum_zero_rot2D (norm_inv_smul_self hx₁) (norm_inv_smul_self hx₂)
      (norm_inv_smul_self hx₃) hT.sum_unit_eq_zero with ⟨h2, h3⟩ | ⟨h2, h3⟩
  · left
    have hu₂ := unitVec_rot2D_of_unit hlam hdiv hr θ₀ hx₁ hx₂ h2
    have hu₃ := unitVec_rot2D_of_unit hlam hdiv hr θ₀ hx₂ hx₃
      (by rw [h3, rot2D_four_pi_div_three_eq, ← h2])
    exact ⟨hu₂, by rw [hu₃, hu₂, ← rot2D_four_pi_div_three_eq]⟩
  · right
    have hu₃ := unitVec_rot2D_of_unit hlam hdiv hr θ₀ hx₁ hx₃ h3
    have hu₂ := unitVec_rot2D_of_unit hlam hdiv hr θ₀ hx₃ hx₂
      (by rw [h2, rot2D_four_pi_div_three_eq, ← h3])
    exact ⟨by rw [hu₂, hu₃, ← rot2D_four_pi_div_three_eq], hu₃⟩

private lemma torricelliPoint_minkowski_ne {lam : ℕ} (hlam : 2 ≤ lam) {r : ℝ} (hr : 0 < r)
    (θ₀ : ℝ) {x₁ x₂ x₃ p : LambdaNormedPlane lam hlam r hr θ₀}
    (hT : IsTorricelliPoint x₁.ofMinkowski x₂.ofMinkowski x₃.ofMinkowski p.ofMinkowski) :
    (x₁ ≠ p ∧ x₂ ≠ p ∧ x₃ ≠ p) ∧ (x₁ ≠ x₂ ∧ x₂ ≠ x₃ ∧ x₁ ≠ x₃) :=
  ⟨⟨fun h ↦ hT.ne_left (congrArg Convex.MinkowskiNormedSpace.ofMinkowski h),
    fun h ↦ hT.ne_mid (congrArg Convex.MinkowskiNormedSpace.ofMinkowski h),
    fun h ↦ hT.ne_right (congrArg Convex.MinkowskiNormedSpace.ofMinkowski h)⟩,
   ⟨fun h ↦ hT.pairwise_ne.1 (congrArg Convex.MinkowskiNormedSpace.ofMinkowski h),
    fun h ↦ hT.pairwise_ne.2.1 (congrArg Convex.MinkowskiNormedSpace.ofMinkowski h),
    fun h ↦ hT.pairwise_ne.2.2 (congrArg Convex.MinkowskiNormedSpace.ofMinkowski h)⟩⟩

private lemma cramer_finTwo (a b w : EuclideanSpace ℝ (Fin 2)) :
    EuclideanGeometry.stdPlaneOrientation.areaForm a b • w =
      EuclideanGeometry.stdPlaneOrientation.areaForm w b • a +
        EuclideanGeometry.stdPlaneOrientation.areaForm a w • b := by
  ext i; fin_cases i <;>
    simp [EuclideanGeometry.stdPlaneOrientation_areaForm_apply] <;> ring

private lemma areaForm_vertex_finRotate_pos {lam : ℕ} (hlam : 2 ≤ lam) {r : ℝ} (hr : 0 < r)
    (θ₀ : ℝ) (k : Fin (2 * lam)) :
    0 < EuclideanGeometry.stdPlaneOrientation.areaForm
      (regular2LamPolygon lam r θ₀ k)
      (regular2LamPolygon lam r θ₀ (finRotate (2 * lam) k)) := by
  have h := areaForm_edgeVec_regular2LamPolygon_eq hlam r θ₀ k 0
  rw [Polygon.edgeVec_def, vsub_eq_sub, vsub_eq_sub, zero_sub, inner_zero_right, sub_zero,
    map_sub, LinearMap.sub_apply, map_neg, map_neg, areaForm_self, neg_zero, sub_zero,
    Orientation.areaForm_swap EuclideanGeometry.stdPlaneOrientation
      (regular2LamPolygon lam r θ₀ (finRotate (2 * lam) k))
      (regular2LamPolygon lam r θ₀ k), neg_neg] at h
  rw [h]
  have hn : (4 : ℝ) ≤ 2 * (lam : ℝ) := by exact_mod_cast (by omega : 4 ≤ 2 * lam)
  have htan : 0 < Real.tan (Real.pi / (2 * (lam : ℝ))) :=
    Real.tan_pos_of_pos_of_lt_pi_div_two (div_pos Real.pi_pos (by linarith))
      ((div_lt_div_iff₀ (by linarith) two_pos).mpr (by nlinarith [Real.pi_pos]))
  positivity

private lemma mem_ftCone_edgeSupportDual_iff {lam : ℕ} (hlam : 2 ≤ lam) {r : ℝ} (hr : 0 < r)
    (θ₀ : ℝ) (k : Fin (2 * lam)) (x y : LambdaNormedPlane lam hlam r hr θ₀) :
    y ∈ ftCone x (edgeSupportDual hlam hr θ₀ k) ↔
      0 ≤ EuclideanGeometry.stdPlaneOrientation.areaForm (x - y).ofMinkowski
            (regular2LamPolygon lam r θ₀ (finRotate (2 * lam) k)) ∧
        0 ≤ EuclideanGeometry.stdPlaneOrientation.areaForm
            (regular2LamPolygon lam r θ₀ k) (x - y).ofMinkowski := by
  set v₁ := regular2LamPolygon lam r θ₀ k
  set v₂ := regular2LamPolygon lam r θ₀ (finRotate (2 * lam) k)
  set D : ℝ := EuclideanGeometry.stdPlaneOrientation.areaForm v₁ v₂
  have hD : 0 < D := areaForm_vertex_finRotate_pos hlam hr θ₀ k
  set φ := edgeSupportDual hlam hr θ₀ k
  have hφ_norm : ‖φ‖ = 1 := norm_edgeSupportDual hlam hr θ₀ k
  constructor
  · intro hy; rw [mem_ftCone_iff] at hy
    by_cases hxy : x - y = 0
    · rw [hxy, Convex.MinkowskiNormedSpace.ofMinkowski_zero, map_zero, LinearMap.zero_apply,
        map_zero]; exact ⟨le_rfl, le_rfl⟩
    · have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr hxy
      have hφu : φ (unitVec (x - y)) = 1 := by
        rw [unitVec_def, map_smul, smul_eq_mul, hy, inv_mul_cancel₀ hpos.ne']
      obtain ⟨a, b, ha, hb, _, hcomb⟩ :=
        (edgeSupportDual_apply_eq_one_iff hlam hr θ₀ k (unitVec_mem_sphere hxy)).mp hφu
      have hw : (x - y).ofMinkowski = (‖x - y‖ * a) • v₁ + (‖x - y‖ * b) • v₂ := by
        conv_lhs => rw [show x - y = ‖x - y‖ • unitVec (x - y) by
          rw [unitVec_def, smul_inv_smul₀ hpos.ne']]
        rw [Convex.MinkowskiNormedSpace.ofMinkowski_smul, ← hcomb, smul_add, smul_smul, smul_smul]
      rw [hw]
      simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
        areaForm_self, mul_zero, add_zero, zero_add]
      exact ⟨mul_nonneg (mul_nonneg hpos.le ha) hD.le, mul_nonneg (mul_nonneg hpos.le hb) hD.le⟩
  · rintro ⟨h1, h2⟩; rw [mem_ftCone_iff]
    set t₁ : ℝ := EuclideanGeometry.stdPlaneOrientation.areaForm (x - y).ofMinkowski v₂ / D
    set t₂ : ℝ := EuclideanGeometry.stdPlaneOrientation.areaForm v₁ (x - y).ofMinkowski / D
    have ht₁ : 0 ≤ t₁ := div_nonneg h1 hD.le
    have ht₂ : 0 ≤ t₂ := div_nonneg h2 hD.le
    have hw : (x - y).ofMinkowski = t₁ • v₁ + t₂ • v₂ := by
      have hsc := congrArg (D⁻¹ • ·) (cramer_finTwo v₁ v₂ (x - y).ofMinkowski)
      rwa [inv_smul_smul₀ hD.ne', smul_add, smul_smul, smul_smul, inv_mul_eq_div,
        inv_mul_eq_div] at hsc
    let u₁ : LambdaNormedPlane lam hlam r hr θ₀ := Convex.MinkowskiNormedSpace.toMinkowski _ _ v₁
    let u₂ : LambdaNormedPlane lam hlam r hr θ₀ := Convex.MinkowskiNormedSpace.toMinkowski _ _ v₂
    have hu₁_sph : u₁ ∈ Metric.sphere (0 : LambdaNormedPlane lam hlam r hr θ₀) 1 := by
      rw [sphere_lambdaNormedPlane_eq]; exact (regular2LamPolygon lam r θ₀).apply_mem_boundary ℝ k
    have hu₂_sph : u₂ ∈ Metric.sphere (0 : LambdaNormedPlane lam hlam r hr θ₀) 1 := by
      rw [sphere_lambdaNormedPlane_eq]
      exact (regular2LamPolygon lam r θ₀).apply_mem_boundary ℝ (finRotate (2 * lam) k)
    have hxy_eq : x - y = t₁ • u₁ + t₂ • u₂ := Convex.MinkowskiNormedSpace.ext hw
    have hφ_val : φ (x - y) = t₁ + t₂ := by
      rw [hxy_eq, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
        (edgeSupportDual_apply_eq_one_iff hlam hr θ₀ k hu₁_sph).mpr (left_mem_segment ℝ v₁ v₂),
        (edgeSupportDual_apply_eq_one_iff hlam hr θ₀ k hu₂_sph).mpr (right_mem_segment ℝ v₁ v₂),
        mul_one, mul_one]
    have hnorm_le : ‖x - y‖ ≤ t₁ + t₂ := by
      rw [hxy_eq]
      calc ‖t₁ • u₁ + t₂ • u₂‖ ≤ ‖t₁ • u₁‖ + ‖t₂ • u₂‖ := norm_add_le _ _
        _ = t₁ * ‖u₁‖ + t₂ * ‖u₂‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ht₁, Real.norm_of_nonneg ht₂]
        _ = t₁ + t₂ := by
          rw [mem_sphere_zero_iff_norm.mp hu₁_sph, mem_sphere_zero_iff_norm.mp hu₂_sph, mul_one,
            mul_one]
    have hle_norm : φ (x - y) ≤ ‖x - y‖ :=
      (le_abs_self _).trans ((φ.le_opNorm _).trans (by rw [hφ_norm, one_mul]))
    linarith

private lemma mem_interior_ftCone_of_mem_openSegment {lam : ℕ} (hlam : 2 ≤ lam) {r : ℝ}
    (hr : 0 < r) (θ₀ : ℝ) {k : Fin (2 * lam)}
    {x p : LambdaNormedPlane lam hlam r hr θ₀} (hxp : x ≠ p)
    (hseg : (unitVec (x - p)).ofMinkowski ∈ openSegment ℝ (regular2LamPolygon lam r θ₀ k)
      (regular2LamPolygon lam r θ₀ (finRotate (2 * lam) k))) :
    p ∈ interior (ftCone x (edgeSupportDual hlam hr θ₀ k)) := by
  set v₁ := regular2LamPolygon lam r θ₀ k
  set v₂ := regular2LamPolygon lam r θ₀ (finRotate (2 * lam) k)
  have hD : 0 < EuclideanGeometry.stdPlaneOrientation.areaForm v₁ v₂ :=
    areaForm_vertex_finRotate_pos hlam hr θ₀ k
  have hof : Continuous (fun z : LambdaNormedPlane lam hlam r hr θ₀ ↦ (x - z).ofMinkowski) :=
    (Convex.MinkowskiNormedSpace.continuousLinearEquiv (lambdaNormBall lam r θ₀)
      (isCenteredSymmetricConvexBody_lambdaNormBall hlam hr θ₀)).continuous.comp
      (continuous_const.sub continuous_id)
  let f₁ : LambdaNormedPlane lam hlam r hr θ₀ → ℝ :=
    fun z ↦ EuclideanGeometry.stdPlaneOrientation.areaForm (x - z).ofMinkowski v₂
  let f₂ : LambdaNormedPlane lam hlam r hr θ₀ → ℝ :=
    fun z ↦ EuclideanGeometry.stdPlaneOrientation.areaForm v₁ (x - z).ofMinkowski
  have hf₁ : Continuous f₁ := by
    have : f₁ = fun z ↦ (x - z).ofMinkowski 0 * v₂ 1 - (x - z).ofMinkowski 1 * v₂ 0 :=
      funext fun _ ↦ EuclideanGeometry.stdPlaneOrientation_areaForm_apply _ _
    rw [this]
    exact (((EuclideanSpace.proj 0).continuous.comp hof).mul continuous_const).sub
      (((EuclideanSpace.proj 1).continuous.comp hof).mul continuous_const)
  have hf₂ : Continuous f₂ := by
    have : f₂ = fun z ↦ v₁ 0 * (x - z).ofMinkowski 1 - v₁ 1 * (x - z).ofMinkowski 0 :=
      funext fun _ ↦ EuclideanGeometry.stdPlaneOrientation_areaForm_apply _ _
    rw [this]
    exact (continuous_const.mul ((EuclideanSpace.proj 1).continuous.comp hof)).sub
      (continuous_const.mul ((EuclideanSpace.proj 0).continuous.comp hof))
  refine mem_interior.mpr ⟨f₁ ⁻¹' Set.Ioi 0 ∩ f₂ ⁻¹' Set.Ioi 0,
    fun z hz ↦ (mem_ftCone_edgeSupportDual_iff hlam hr θ₀ k x z).mpr ⟨hz.1.le, hz.2.le⟩,
    (isOpen_Ioi.preimage hf₁).inter (isOpen_Ioi.preimage hf₂), ?_⟩
  obtain ⟨a, b, ha, hb, _, hcomb⟩ := hseg
  have hpos : 0 < ‖x - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxp)
  have hw : (x - p).ofMinkowski = (‖x - p‖ * a) • v₁ + (‖x - p‖ * b) • v₂ := by
    conv_lhs => rw [show x - p = ‖x - p‖ • unitVec (x - p) by
      rw [unitVec_def, smul_inv_smul₀ hpos.ne']]
    rw [Convex.MinkowskiNormedSpace.ofMinkowski_smul, ← hcomb, smul_add, smul_smul, smul_smul]
  refine ⟨?_, ?_⟩
  · change 0 < EuclideanGeometry.stdPlaneOrientation.areaForm (x - p).ofMinkowski v₂; rw [hw]
    simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      areaForm_self, mul_zero, add_zero]
    exact mul_pos (mul_pos hpos ha) hD
  · change 0 < EuclideanGeometry.stdPlaneOrientation.areaForm v₁ (x - p).ofMinkowski; rw [hw]
    simp only [map_add, map_smul, smul_eq_mul, areaForm_self, mul_zero, zero_add]
    exact mul_pos (mul_pos hpos hb) hD

private lemma ftSet_three_eq_inter {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : Finset E} {x₁ x₂ x₃ p : E} (hA : (A : Set E) = {x₁, x₂, x₃})
    (h12 : x₁ ≠ x₂) (h23 : x₂ ≠ x₃) (h13 : x₁ ≠ x₃)
    (hp1 : x₁ ≠ p) (hp2 : x₂ ≠ p) (hp3 : x₃ ≠ p) {φ₁ φ₂ φ₃ : StrongDual ℝ E}
    (hn1 : IsNormingFunctional φ₁ (x₁ - p)) (hn2 : IsNormingFunctional φ₂ (x₂ - p))
    (hn3 : IsNormingFunctional φ₃ (x₃ - p)) (hsum : φ₁ + φ₂ + φ₃ = 0) :
    p ∈ ftSet A ∧ ftSet A = ftCone x₁ φ₁ ∩ ftCone x₂ φ₂ ∩ ftCone x₃ φ₃ := by
  classical
  let x : Fin 3 → E := ![x₁, x₂, x₃]
  let φ : Fin 3 → StrongDual ℝ E := ![φ₁, φ₂, φ₃]
  have hx_inj : Function.Injective x := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> dsimp [x] at hij ⊢
    · exact absurd hij h12
    · exact absurd hij h13
    · exact absurd hij.symm h12
    · exact absurd hij h23
    · exact absurd hij.symm h13
    · exact absurd hij.symm h23
  have hA_eq : A = Finset.univ.image x := by
    apply Finset.coe_injective; rw [hA]; ext y
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨by rintro (rfl | rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩],
      by rintro ⟨i, rfl⟩; fin_cases i <;> simp [x]⟩
  have hp_ne : ∀ i : Fin 3, p ≠ x i := fun i ↦ by
    fin_cases i <;> [exact hp1.symm; exact hp2.symm; exact hp3.symm]
  have hnorm_all : ∀ i : Fin 3, IsNormingFunctional (φ i) (x i - p) := fun i ↦ by
    fin_cases i <;> [exact hn1; exact hn2; exact hn3]
  have hsum_all : ∑ i : Fin 3, φ i = 0 := by rw [Fin.sum_univ_three]; exact hsum
  rw [hA_eq]
  have hp : p ∈ ftSet (Finset.univ.image x) :=
    (mem_ftSet_image_iff_exists_normingFunctional hx_inj hp_ne).mpr ⟨φ, hnorm_all, hsum_all⟩
  refine ⟨hp, ?_⟩
  rw [ftSet_image_eq_iInter_ftCone hx_inj hp hnorm_all hsum_all]
  ext y; simp only [Set.mem_iInter, Set.mem_inter_iff]
  exact ⟨fun h ↦ ⟨⟨h 0, h 1⟩, h 2⟩,
    fun ⟨⟨h0, h1⟩, h2⟩ i ↦ by fin_cases i <;> [exact h0; exact h1; exact h2]⟩

end RotationAndConeHelpers

/-! ### Three-point Fermat--Torricelli locus when $3 \mid \lambda$ -/

section Proposition48

/-- When `3 ∣ lam` and `p` is the Torricelli point of `x₁, x₂, x₃` on a $\lambda$-normed plane,
`(unitVec (x₁ - p)).ofMinkowski` is a polygon vertex if and only if all three normalized
displacements `(unitVec (xᵢ - p)).ofMinkowski` are polygon vertices. -/
theorem torricelliPoint_vertex_iff_all_vertex {lam : ℕ} (hlam : 2 ≤ lam) (hdiv : 3 ∣ lam)
    {r : ℝ} (hr : 0 < r) (θ₀ : ℝ)
    {x₁ x₂ x₃ p : LambdaNormedPlane lam hlam r hr θ₀}
    (hT : IsTorricelliPoint x₁.ofMinkowski x₂.ofMinkowski x₃.ofMinkowski p.ofMinkowski) :
    (unitVec (x₁ - p)).ofMinkowski ∈ (regular2LamPolygon lam r θ₀).vertexSet ↔
      (unitVec (x₁ - p)).ofMinkowski ∈ (regular2LamPolygon lam r θ₀).vertexSet ∧
        (unitVec (x₂ - p)).ofMinkowski ∈ (regular2LamPolygon lam r θ₀).vertexSet ∧
        (unitVec (x₃ - p)).ofMinkowski ∈ (regular2LamPolygon lam r θ₀).vertexSet := by
  refine ⟨fun ⟨m, hm⟩ ↦ ⟨⟨m, hm⟩, ?_⟩, fun h ↦ h.1⟩
  rcases torricelliPoint_unitVec_rot2D hlam hdiv hr θ₀ hT with ⟨h2, h3⟩ | ⟨h2, h3⟩
  · exact ⟨⟨shift3 hlam m, by rw [← rot2D_regular2LamPolygon hlam hdiv r θ₀ m, hm, h2]⟩,
      ⟨shift3 hlam (shift3 hlam m), by
        rw [← rot2D_regular2LamPolygon hlam hdiv r θ₀ (shift3 hlam m),
          ← rot2D_regular2LamPolygon hlam hdiv r θ₀ m, ← rot2D_four_pi_div_three_eq, hm, h3]⟩⟩
  · exact ⟨⟨shift3 hlam (shift3 hlam m), by
        rw [← rot2D_regular2LamPolygon hlam hdiv r θ₀ (shift3 hlam m),
          ← rot2D_regular2LamPolygon hlam hdiv r θ₀ m, ← rot2D_four_pi_div_three_eq, hm, h2]⟩,
      ⟨shift3 hlam m, by rw [← rot2D_regular2LamPolygon hlam hdiv r θ₀ m, hm, h3]⟩⟩

private lemma ftSet_not_vertex_oriented {lam : ℕ} (hlam : 2 ≤ lam) (hdiv : 3 ∣ lam)
    {r : ℝ} (hr : 0 < r) (θ₀ : ℝ)
    {A : Finset (LambdaNormedPlane lam hlam r hr θ₀)}
    {x₁ x₂ x₃ p : LambdaNormedPlane lam hlam r hr θ₀}
    (hA : (A : Set (LambdaNormedPlane lam hlam r hr θ₀)) = {x₁, x₂, x₃})
    (hT : IsTorricelliPoint x₁.ofMinkowski x₂.ofMinkowski x₃.ofMinkowski p.ofMinkowski)
    (hnot : (unitVec (x₁ - p)).ofMinkowski ∉ (regular2LamPolygon lam r θ₀).vertexSet)
    (h2 : (unitVec (x₂ - p)).ofMinkowski = rot2D (2 * Real.pi / 3) (unitVec (x₁ - p)).ofMinkowski)
    (h3 : (unitVec (x₃ - p)).ofMinkowski =
      rot2D (4 * Real.pi / 3) (unitVec (x₁ - p)).ofMinkowski) :
    IsNondegenerateConvexPolygon (ftSet A) := by
  obtain ⟨⟨hp1, hp2, hp3⟩, ⟨h12, h23, h13⟩⟩ := torricelliPoint_minkowski_ne hlam hr θ₀ hT
  obtain ⟨k₁, hk₁⟩ : ∃ k₁ : Fin (2 * lam),
      (unitVec (x₁ - p)).ofMinkowski ∈ openSegment ℝ (regular2LamPolygon lam r θ₀ k₁)
        (regular2LamPolygon lam r θ₀ (finRotate (2 * lam) k₁)) :=
    (mem_openSegment_or_vertex_of_mem_sphere hlam hr θ₀
      (unitVec_mem_sphere (sub_ne_zero.mpr hp1))).resolve_left fun ⟨m, hm⟩ ↦ hnot ⟨m, hm.symm⟩
  have hseg_rot : ∀ {j : Fin (2 * lam)} {w : EuclideanSpace ℝ (Fin 2)},
      w ∈ openSegment ℝ (regular2LamPolygon lam r θ₀ j)
        (regular2LamPolygon lam r θ₀ (finRotate (2 * lam) j)) →
      rot2D (2 * Real.pi / 3) w ∈ openSegment ℝ (regular2LamPolygon lam r θ₀ (shift3 hlam j))
        (regular2LamPolygon lam r θ₀ (finRotate (2 * lam) (shift3 hlam j))) := by
    rintro j w ⟨a, b, ha, hb, hab, rfl⟩
    exact ⟨a, b, ha, hb, hab, by
      rw [rot2D_add, rot2D_smul, rot2D_smul, rot2D_regular2LamPolygon hlam hdiv r θ₀ j,
        rot2D_regular2LamPolygon hlam hdiv r θ₀ (finRotate (2 * lam) j), shift3_finRotate]⟩
  have hk₂ := h2.symm ▸ hseg_rot hk₁
  have hk₃ := (h3.trans (rot2D_four_pi_div_three_eq _)).symm ▸ hseg_rot (hseg_rot hk₁)
  have hnorm_seg : ∀ {x : LambdaNormedPlane lam hlam r hr θ₀} (hx : x ≠ p) {k : Fin (2 * lam)},
      (unitVec (x - p)).ofMinkowski ∈ openSegment ℝ (regular2LamPolygon lam r θ₀ k)
        (regular2LamPolygon lam r θ₀ (finRotate (2 * lam) k)) →
      IsNormingFunctional (edgeSupportDual hlam hr θ₀ k) (x - p) := by
    intro x hx k hseg
    rw [← isNormingFunctional_unitVec_iff (sub_ne_zero.mpr hx), isNormingFunctional_iff]
    refine ⟨norm_edgeSupportDual hlam hr θ₀ k, ?_⟩
    rw [norm_unitVec (sub_ne_zero.mpr hx),
      edgeSupportDual_apply_eq_one_iff hlam hr θ₀ k (unitVec_mem_sphere (sub_ne_zero.mpr hx))]
    exact openSegment_subset_segment ℝ _ _ hseg
  have hlocus := (ftSet_three_eq_inter hA h12 h23 h13 hp1 hp2 hp3
    (hnorm_seg hp1 hk₁) (hnorm_seg hp2 hk₂) (hnorm_seg hp3 hk₃)
    (edgeSupportDual_sum_shift3 hlam hdiv hr θ₀ k₁)).2
  have hp_int : p ∈ interior (ftSet A) := by
    rw [hlocus, interior_inter, interior_inter]
    exact ⟨⟨mem_interior_ftCone_of_mem_openSegment hlam hr θ₀ hp1 hk₁,
      mem_interior_ftCone_of_mem_openSegment hlam hr θ₀ hp2 hk₂⟩,
      mem_interior_ftCone_of_mem_openSegment hlam hr θ₀ hp3 hk₃⟩
  exact ⟨isConvexPolygon_ftSet ⟨x₁, by rw [← Finset.mem_coe, hA]; simp⟩, ⟨p, hp_int⟩⟩

/-- When `3 ∣ lam`, `p` is the Torricelli point of `A = {x₁, x₂, x₃}`, and
`(unitVec (x₁ - p)).ofMinkowski` is not a vertex of the unit regular $2\lambda$-gon, the
Fermat--Torricelli solution set `ftSet A` is a nondegenerate convex polygon. -/
theorem ftSet_lambdaNormedPlane_of_torricelliPoint_not_vertex
    {lam : ℕ} (hlam : 2 ≤ lam) (hdiv : 3 ∣ lam) {r : ℝ} (hr : 0 < r) (θ₀ : ℝ)
    {A : Finset (LambdaNormedPlane lam hlam r hr θ₀)}
    {x₁ x₂ x₃ p : LambdaNormedPlane lam hlam r hr θ₀}
    (hA : (A : Set (LambdaNormedPlane lam hlam r hr θ₀)) = {x₁, x₂, x₃})
    (hT : IsTorricelliPoint x₁.ofMinkowski x₂.ofMinkowski x₃.ofMinkowski p.ofMinkowski)
    (hnot : (unitVec (x₁ - p)).ofMinkowski ∉ (regular2LamPolygon lam r θ₀).vertexSet) :
    IsNondegenerateConvexPolygon (ftSet A) := by
  rcases torricelliPoint_unitVec_rot2D hlam hdiv hr θ₀ hT with ⟨h2, h3⟩ | ⟨h2, h3⟩
  · exact ftSet_not_vertex_oriented hlam hdiv hr θ₀ hA hT hnot h2 h3
  · have hA' : (A : Set (LambdaNormedPlane lam hlam r hr θ₀)) = {x₁, x₃, x₂} := by
      rw [hA]; ext y; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    exact ftSet_not_vertex_oriented hlam hdiv hr θ₀ hA' hT.swap_right hnot h3 h2

private lemma ftSet_vertex_oriented {lam : ℕ} (hlam : 2 ≤ lam) (hdiv : 3 ∣ lam)
    {r : ℝ} (hr : 0 < r) (θ₀ : ℝ)
    {A : Finset (LambdaNormedPlane lam hlam r hr θ₀)}
    {x₁ x₂ x₃ p : LambdaNormedPlane lam hlam r hr θ₀}
    (hA : (A : Set (LambdaNormedPlane lam hlam r hr θ₀)) = {x₁, x₂, x₃})
    (hT : IsTorricelliPoint x₁.ofMinkowski x₂.ofMinkowski x₃.ofMinkowski p.ofMinkowski)
    (hvert : (unitVec (x₁ - p)).ofMinkowski ∈ (regular2LamPolygon lam r θ₀).vertexSet)
    (h2 : (unitVec (x₂ - p)).ofMinkowski = rot2D (2 * Real.pi / 3) (unitVec (x₁ - p)).ofMinkowski)
    (h3 : (unitVec (x₃ - p)).ofMinkowski =
      rot2D (4 * Real.pi / 3) (unitVec (x₁ - p)).ofMinkowski) :
    ftSet A = {p} := by
  obtain ⟨⟨hp1, hp2, hp3⟩, ⟨h12, h23, h13⟩⟩ := torricelliPoint_minkowski_ne hlam hr θ₀ hT
  obtain ⟨m₁, hm₁_raw⟩ := hvert
  have hm₁ : (unitVec (x₁ - p)).ofMinkowski = regular2LamPolygon lam r θ₀ m₁ := hm₁_raw.symm
  have hm₂ : (unitVec (x₂ - p)).ofMinkowski = regular2LamPolygon lam r θ₀ (shift3 hlam m₁) := by
    rw [h2, hm₁, rot2D_regular2LamPolygon hlam hdiv r θ₀ m₁]
  have hm₃ : (unitVec (x₃ - p)).ofMinkowski =
      regular2LamPolygon lam r θ₀ (shift3 hlam (shift3 hlam m₁)) := by
    rw [h3, hm₁, rot2D_four_pi_div_three_eq, rot2D_regular2LamPolygon hlam hdiv r θ₀ m₁,
      rot2D_regular2LamPolygon hlam hdiv r θ₀ (shift3 hlam m₁)]
  have hnorm_v : ∀ {x : LambdaNormedPlane lam hlam r hr θ₀} (hx : x ≠ p) {m : Fin (2 * lam)},
      (unitVec (x - p)).ofMinkowski = regular2LamPolygon lam r θ₀ m →
      IsNormingFunctional (edgeSupportDual hlam hr θ₀ m) (x - p) := by
    intro x hx m hm
    rw [← isNormingFunctional_unitVec_iff (sub_ne_zero.mpr hx), isNormingFunctional_iff]
    refine ⟨norm_edgeSupportDual hlam hr θ₀ m, ?_⟩
    rw [norm_unitVec (sub_ne_zero.mpr hx),
      edgeSupportDual_apply_eq_one_iff hlam hr θ₀ m (unitVec_mem_sphere (sub_ne_zero.mpr hx)), hm]
    exact left_mem_segment ℝ _ _
  obtain ⟨hp_mem, hlocus⟩ := ftSet_three_eq_inter hA h12 h23 h13 hp1 hp2 hp3
    (hnorm_v hp1 hm₁) (hnorm_v hp2 hm₂) (hnorm_v hp3 hm₃)
    (edgeSupportDual_sum_shift3 hlam hdiv hr θ₀ m₁)
  refine Subset.antisymm (fun q hq ↦ ?_) (Set.singleton_subset_iff.mpr hp_mem)
  rw [hlocus] at hq
  have hge : ∀ {x : LambdaNormedPlane lam hlam r hr θ₀} (hx : x ≠ p) {m : Fin (2 * lam)},
      (unitVec (x - p)).ofMinkowski = regular2LamPolygon lam r θ₀ m →
      q ∈ ftCone x (edgeSupportDual hlam hr θ₀ m) →
      0 ≤ EuclideanGeometry.stdPlaneOrientation.areaForm
        (regular2LamPolygon lam r θ₀ m) (p - q).ofMinkowski := by
    intro x hx m hm hq_cone
    have hge' := ((mem_ftCone_edgeSupportDual_iff hlam hr θ₀ m x q).mp hq_cone).2
    have hdecomp : (x - q).ofMinkowski =
        ‖x - p‖ • regular2LamPolygon lam r θ₀ m + (p - q).ofMinkowski := by
      have hx_sub : x - q = ‖x - p‖ • unitVec (x - p) + (p - q) := by
        rw [unitVec_def, smul_inv_smul₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx))]; abel
      rw [hx_sub, Convex.MinkowskiNormedSpace.ofMinkowski_add,
        Convex.MinkowskiNormedSpace.ofMinkowski_smul, hm]
    rwa [hdecomp, map_add, map_smul, smul_eq_mul, areaForm_self, mul_zero, zero_add] at hge'
  have h1 := hge hp1 hm₁ hq.1.1
  have h2' := hge hp2 hm₂ hq.1.2
  have h3' := hge hp3 hm₃ hq.2
  have hsum_area :
      EuclideanGeometry.stdPlaneOrientation.areaForm (regular2LamPolygon lam r θ₀ m₁)
          (p - q).ofMinkowski +
        EuclideanGeometry.stdPlaneOrientation.areaForm
          (regular2LamPolygon lam r θ₀ (shift3 hlam m₁)) (p - q).ofMinkowski +
        EuclideanGeometry.stdPlaneOrientation.areaForm
          (regular2LamPolygon lam r θ₀ (shift3 hlam (shift3 hlam m₁)))
          (p - q).ofMinkowski = 0 := by
    rw [← LinearMap.add_apply, ← LinearMap.add_apply, ← map_add, ← map_add,
      sum_shift3_regular2LamPolygon hlam hdiv r θ₀ m₁, map_zero, LinearMap.zero_apply]
  have harea_ne : EuclideanGeometry.stdPlaneOrientation.areaForm (regular2LamPolygon lam r θ₀ m₁)
      (regular2LamPolygon lam r θ₀ (shift3 hlam m₁)) ≠ 0 := by
    have hv₁_ne : regular2LamPolygon lam r θ₀ m₁ ≠ 0 := fun h0 ↦ by
      have h1 := norm_unitVec (sub_ne_zero.mpr hp1)
      rw [show unitVec (x₁ - p) = 0 from Convex.MinkowskiNormedSpace.ext (hm₁.trans h0),
        norm_zero] at h1
      norm_num at h1
    rw [← rot2D_regular2LamPolygon hlam hdiv r θ₀ m₁, areaForm_self_rot2D_two_pi_div_three]
    exact (mul_pos (div_pos (Real.sqrt_pos.mpr (by norm_num)) two_pos)
      (sq_pos_of_pos (norm_pos_iff.mpr hv₁_ne))).ne'
  have hc := cramer_finTwo (regular2LamPolygon lam r θ₀ m₁)
    (regular2LamPolygon lam r θ₀ (shift3 hlam m₁)) (p - q).ofMinkowski
  rw [Orientation.areaForm_swap EuclideanGeometry.stdPlaneOrientation (p - q).ofMinkowski
    (regular2LamPolygon lam r θ₀ (shift3 hlam m₁)),
    show EuclideanGeometry.stdPlaneOrientation.areaForm
      (regular2LamPolygon lam r θ₀ (shift3 hlam m₁)) (p - q).ofMinkowski = 0 by linarith,
    neg_zero, show EuclideanGeometry.stdPlaneOrientation.areaForm (regular2LamPolygon lam r θ₀ m₁)
      (p - q).ofMinkowski = 0 by linarith, zero_smul, zero_smul, add_zero] at hc
  have hpq : p - q = 0 :=
    Convex.MinkowskiNormedSpace.ext ((smul_eq_zero.mp hc).resolve_left harea_ne)
  exact Set.mem_singleton_iff.mpr (sub_eq_zero.mp hpq).symm

/-- When `3 ∣ lam`, `p` is the Torricelli point of `A = {x₁, x₂, x₃}`, and
`(unitVec (x₁ - p)).ofMinkowski` is a vertex of the unit regular $2\lambda$-gon, the
Fermat--Torricelli solution set `ftSet A` equals `{p}`. -/
theorem ftSet_lambdaNormedPlane_of_torricelliPoint_vertex
    {lam : ℕ} (hlam : 2 ≤ lam) (hdiv : 3 ∣ lam) {r : ℝ} (hr : 0 < r) (θ₀ : ℝ)
    {A : Finset (LambdaNormedPlane lam hlam r hr θ₀)}
    {x₁ x₂ x₃ p : LambdaNormedPlane lam hlam r hr θ₀}
    (hA : (A : Set (LambdaNormedPlane lam hlam r hr θ₀)) = {x₁, x₂, x₃})
    (hT : IsTorricelliPoint x₁.ofMinkowski x₂.ofMinkowski x₃.ofMinkowski p.ofMinkowski)
    (hvert : (unitVec (x₁ - p)).ofMinkowski ∈ (regular2LamPolygon lam r θ₀).vertexSet) :
    ftSet A = {p} := by
  rcases torricelliPoint_unitVec_rot2D hlam hdiv hr θ₀ hT with ⟨h2, h3⟩ | ⟨h2, h3⟩
  · exact ftSet_vertex_oriented hlam hdiv hr θ₀ hA hT hvert h2 h3
  · have hA' : (A : Set (LambdaNormedPlane lam hlam r hr θ₀)) = {x₁, x₃, x₂} := by
      rw [hA]; ext y; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    exact ftSet_vertex_oriented hlam hdiv hr θ₀ hA' hT.swap_right hvert h3 h2

/-- Classification of the Fermat--Torricelli locus of a three-point set `A = {x₁, x₂, x₃}` with
Torricelli point `p` on a $\lambda$-normed plane satisfying `3 ∣ lam`: `ftSet A` is a nondegenerate
convex polygon when the normalized displacements avoid the unit-polygon vertices, and `{p}`
otherwise. -/
theorem ftSet_lambdaNormedPlane_of_torricelliPoint
    {lam : ℕ} (hlam : 2 ≤ lam) (hdiv : 3 ∣ lam) {r : ℝ} (hr : 0 < r) (θ₀ : ℝ)
    {A : Finset (LambdaNormedPlane lam hlam r hr θ₀)}
    {x₁ x₂ x₃ p : LambdaNormedPlane lam hlam r hr θ₀}
    (hA : (A : Set (LambdaNormedPlane lam hlam r hr θ₀)) = {x₁, x₂, x₃})
    (hT : IsTorricelliPoint x₁.ofMinkowski x₂.ofMinkowski x₃.ofMinkowski p.ofMinkowski) :
    ((unitVec (x₁ - p)).ofMinkowski ∉ (regular2LamPolygon lam r θ₀).vertexSet →
        IsNondegenerateConvexPolygon (ftSet A)) ∧
      ((unitVec (x₁ - p)).ofMinkowski ∈ (regular2LamPolygon lam r θ₀).vertexSet →
        ftSet A = {p}) :=
  ⟨ftSet_lambdaNormedPlane_of_torricelliPoint_not_vertex hlam hdiv hr θ₀ hA hT,
    ftSet_lambdaNormedPlane_of_torricelliPoint_vertex hlam hdiv hr θ₀ hA hT⟩

end Proposition48

/-! ### General $3 \mid \lambda$ witnesses and concrete hexagonal examples -/

section HexagonalExamples

private lemma cos_pi_div_two_mul_pos {lam : ℕ} (hlam : 2 ≤ lam) :
    0 < Real.cos (Real.pi / (2 * (lam : ℝ))) :=
  Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.pi_pos, div_pos Real.pi_pos (by positivity : (0 : ℝ) < 2 * lam)],
      (div_lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * lam) two_pos).mpr
        (by have hn : (4 : ℝ) ≤ 2 * (lam : ℝ) := by exact_mod_cast (by omega : 4 ≤ 2 * lam)
            nlinarith [Real.pi_pos])⟩

private lemma edge_zero_midpoint_eq {lam : ℕ} (hlam : 2 ≤ lam) (r θ₀ : ℝ) :
    r • edgeOutwardNormal lam θ₀ ⟨0, by omega⟩ =
      (1 / 2 : ℝ) • regular2LamPolygon lam r θ₀ ⟨0, by omega⟩ +
        (1 / 2 : ℝ) • regular2LamPolygon lam r θ₀ (finRotate (2 * lam) ⟨0, by omega⟩) := by
  set δ : ℝ := Real.pi / (2 * (lam : ℝ))
  have hne : Real.cos δ ≠ 0 := (cos_pi_div_two_mul_pos hlam).ne'
  have hrot0 : (finRotate (2 * lam) ⟨0, by omega⟩ : ℕ) = 1 := by
    rw [Fin.coe_finRotate_eq_ite]; split_ifs with h; · dsimp at h; omega
    · rfl
  have hcos : Real.cos θ₀ + Real.cos (θ₀ + 2 * Real.pi / (2 * (lam : ℝ))) =
      2 * Real.cos (θ₀ + δ) * Real.cos δ := by
    rw [show Real.cos θ₀ = Real.cos (θ₀ + δ) * Real.cos δ + Real.sin (θ₀ + δ) * Real.sin δ by
        rw [← Real.cos_sub]; congr 1; ring,
      show Real.cos (θ₀ + 2 * Real.pi / (2 * (lam : ℝ))) =
          Real.cos (θ₀ + δ) * Real.cos δ - Real.sin (θ₀ + δ) * Real.sin δ by
        rw [← Real.cos_add]; congr 1; dsimp [δ]; ring]
    ring
  have hsin : Real.sin θ₀ + Real.sin (θ₀ + 2 * Real.pi / (2 * (lam : ℝ))) =
      2 * Real.sin (θ₀ + δ) * Real.cos δ := by
    rw [show Real.sin θ₀ = Real.sin (θ₀ + δ) * Real.cos δ - Real.cos (θ₀ + δ) * Real.sin δ by
        rw [← Real.sin_sub]; congr 1; ring,
      show Real.sin (θ₀ + 2 * Real.pi / (2 * (lam : ℝ))) =
          Real.sin (θ₀ + δ) * Real.cos δ + Real.cos (θ₀ + δ) * Real.sin δ by
        rw [← Real.sin_add]; congr 1; dsimp [δ]; ring]
    ring
  ext i; fin_cases i
  · dsimp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [edgeOutwardNormal_apply, regular2LamPolygon_apply, regular2LamPolygon_apply]
    simp only [Fin.zero_eta, ↓reduceIte, hrot0, Nat.cast_zero, mul_zero, zero_div, add_zero,
      Nat.cast_one, mul_one]
    change r * Real.cos (θ₀ + δ) = 1 / 2 * (r / Real.cos δ * Real.cos θ₀) +
      1 / 2 * (r / Real.cos δ * Real.cos (θ₀ + 2 * Real.pi / (2 * (lam : ℝ))))
    calc r * Real.cos (θ₀ + δ) = 1 / 2 * (r / Real.cos δ * (2 * Real.cos (θ₀ + δ) * Real.cos δ)) :=
          by field_simp [hne]
      _ = _ := by rw [← hcos]; ring
  · dsimp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [edgeOutwardNormal_apply, regular2LamPolygon_apply, regular2LamPolygon_apply]
    simp only [Fin.mk_one, Fin.reduceEq, ↓reduceIte, hrot0, Nat.cast_zero, mul_zero, zero_div,
      add_zero, Nat.cast_one, mul_one]
    change r * Real.sin (θ₀ + δ) = 1 / 2 * (r / Real.cos δ * Real.sin θ₀) +
      1 / 2 * (r / Real.cos δ * Real.sin (θ₀ + 2 * Real.pi / (2 * (lam : ℝ))))
    calc r * Real.sin (θ₀ + δ) = 1 / 2 * (r / Real.cos δ * (2 * Real.sin (θ₀ + δ) * Real.cos δ)) :=
          by field_simp [hne]
      _ = _ := by rw [← hsin]; ring

private lemma exists_finset_three_of_torricelliPoint {lam : ℕ} (hlam : 2 ≤ lam) {r : ℝ}
    (hr : 0 < r) (θ₀ : ℝ) {x₁ x₂ x₃ : LambdaNormedPlane lam hlam r hr θ₀}
    (hT : IsTorricelliPoint x₁.ofMinkowski x₂.ofMinkowski x₃.ofMinkowski 0) :
    ∃ A : Finset (LambdaNormedPlane lam hlam r hr θ₀),
      (A : Set (LambdaNormedPlane lam hlam r hr θ₀)) = {x₁, x₂, x₃} ∧ A.card = 3 := by
  classical
  obtain ⟨_, h12, h23, h13⟩ := torricelliPoint_minkowski_ne hlam hr θ₀ (p := 0) hT
  refine ⟨{x₁, x₂, x₃}, by simp, ?_⟩
  rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
    Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]

/-- For any $\lambda$-normed plane with `3 ∣ lam`, there exists an equilateral three-point set
centered at `0` (formed by the midpoints of edges `0`, `2λ/3`, `4λ/3`) with Torricelli point `0`
whose Fermat--Torricelli solution set is a nondegenerate convex polygon. -/
theorem exists_three_points_polygon_of_three_dvd {lam : ℕ} (hlam : 2 ≤ lam) (hdiv : 3 ∣ lam)
    {r : ℝ} (hr : 0 < r) (θ₀ : ℝ) :
    ∃ (A : Finset (LambdaNormedPlane lam hlam r hr θ₀))
      (x₁ x₂ x₃ : LambdaNormedPlane lam hlam r hr θ₀),
      (A : Set (LambdaNormedPlane lam hlam r hr θ₀)) = {x₁, x₂, x₃} ∧
        A.card = 3 ∧
        IsTorricelliPoint x₁.ofMinkowski x₂.ofMinkowski x₃.ofMinkowski 0 ∧
        IsNondegenerateConvexPolygon (ftSet A) := by
  let k₀ : Fin (2 * lam) := ⟨0, by omega⟩
  let mk : Fin (2 * lam) → LambdaNormedPlane lam hlam r hr θ₀ := fun k ↦
    Convex.MinkowskiNormedSpace.toMinkowski _ _ (r • edgeOutwardNormal lam θ₀ k)
  let x₁ := mk k₀
  let x₂ := mk (shift3 hlam k₀)
  let x₃ := mk (shift3 hlam (shift3 hlam k₀))
  have hnorm : ∀ k : Fin (2 * lam), ‖(mk k).ofMinkowski‖ = r := fun k ↦ by
    rw [Convex.MinkowskiNormedSpace.ofMinkowski_toMinkowski, norm_smul, Real.norm_of_nonneg hr.le,
      norm_edgeOutwardNormal, mul_one]
  have hne : ∀ k : Fin (2 * lam), (mk k).ofMinkowski ≠ 0 := fun k ↦
    norm_ne_zero_iff.mp (by rw [hnorm]; exact hr.ne')
  have hT : IsTorricelliPoint x₁.ofMinkowski x₂.ofMinkowski x₃.ofMinkowski 0 := by
    refine isTorricelliPoint_of_sum_unit_eq_zero (hne k₀) (hne (shift3 hlam k₀))
      (hne (shift3 hlam (shift3 hlam k₀))) ?_
    simp only [sub_zero, x₁, x₂, x₃, hnorm]
    simp only [mk, Convex.MinkowskiNormedSpace.ofMinkowski_toMinkowski, inv_smul_smul₀ hr.ne']
    exact sum_shift3_edgeOutwardNormal hlam hdiv θ₀ k₀
  have hmid : x₁.ofMinkowski ∈ openSegment ℝ (regular2LamPolygon lam r θ₀ k₀)
      (regular2LamPolygon lam r θ₀ (finRotate (2 * lam) k₀)) :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, (edge_zero_midpoint_eq hlam r θ₀).symm⟩
  have hx₁_norm : ‖x₁‖ = 1 := by
    rw [← mem_sphere_zero_iff_norm, sphere_lambdaNormedPlane_eq, mem_preimage,
      Polygon.mem_boundary_iff]
    refine ⟨k₀, 1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    change AffineMap.lineMap (regular2LamPolygon lam r θ₀ k₀)
      (regular2LamPolygon lam r θ₀ (finRotate (2 * lam) k₀)) (1 / 2) = x₁.ofMinkowski
    rw [AffineMap.lineMap_apply_module, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
    exact (edge_zero_midpoint_eq hlam r θ₀).symm
  have hnot_vert : (unitVec (x₁ - 0)).ofMinkowski ∉ (regular2LamPolygon lam r θ₀).vertexSet := by
    rw [sub_zero, unitVec_def, hx₁_norm, inv_one, one_smul]
    rintro ⟨j, hj⟩
    exact vertex_not_mem_openSegment_edge hlam hr θ₀ j k₀ (hj.symm ▸ hmid)
  obtain ⟨A, hA, hcard⟩ := exists_finset_three_of_torricelliPoint hlam hr θ₀ hT
  exact ⟨A, x₁, x₂, x₃, hA, hcard, hT,
    ftSet_lambdaNormedPlane_of_torricelliPoint_not_vertex hlam hdiv hr θ₀ hA hT hnot_vert⟩

/-- For any $\lambda$-normed plane with `3 ∣ lam`, there exists an equilateral three-point set
centered at `0` (formed by vertices `0`, `2λ/3`, `4λ/3`) with Torricelli point `0` whose
Fermat--Torricelli solution set is `{0}`. -/
theorem exists_three_points_singleton_of_three_dvd {lam : ℕ} (hlam : 2 ≤ lam) (hdiv : 3 ∣ lam)
    {r : ℝ} (hr : 0 < r) (θ₀ : ℝ) :
    ∃ (A : Finset (LambdaNormedPlane lam hlam r hr θ₀))
      (x₁ x₂ x₃ : LambdaNormedPlane lam hlam r hr θ₀),
      (A : Set (LambdaNormedPlane lam hlam r hr θ₀)) = {x₁, x₂, x₃} ∧
        A.card = 3 ∧
        IsTorricelliPoint x₁.ofMinkowski x₂.ofMinkowski x₃.ofMinkowski 0 ∧
        ftSet A = {0} := by
  let k₀ : Fin (2 * lam) := ⟨0, by omega⟩
  let mk : Fin (2 * lam) → LambdaNormedPlane lam hlam r hr θ₀ := fun k ↦
    Convex.MinkowskiNormedSpace.toMinkowski _ _ (regular2LamPolygon lam r θ₀ k)
  let x₁ := mk k₀
  let x₂ := mk (shift3 hlam k₀)
  let x₃ := mk (shift3 hlam (shift3 hlam k₀))
  set R : ℝ := r / Real.cos (Real.pi / (2 * (lam : ℝ)))
  have hR_pos : 0 < R := div_pos hr (cos_pi_div_two_mul_pos hlam)
  have hv_norm : ∀ k : Fin (2 * lam), ‖(mk k).ofMinkowski‖ = R := fun k ↦ by
    rw [Convex.MinkowskiNormedSpace.ofMinkowski_toMinkowski]
    refine (sq_eq_sq₀ (norm_nonneg _) hR_pos.le).mp ?_
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [regular2LamPolygon_apply, ↓reduceIte, Fin.reduceEq, Real.norm_eq_abs, sq_abs]
    calc (R * Real.cos (θ₀ + 2 * Real.pi * (k : ℕ) / (2 * (lam : ℝ)))) ^ 2 +
          (R * Real.sin (θ₀ + 2 * Real.pi * (k : ℕ) / (2 * (lam : ℝ)))) ^ 2
        = R ^ 2 * (Real.cos (θ₀ + 2 * Real.pi * (k : ℕ) / (2 * (lam : ℝ))) ^ 2 +
            Real.sin (θ₀ + 2 * Real.pi * (k : ℕ) / (2 * (lam : ℝ))) ^ 2) := by ring
      _ = R ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  have hne : ∀ k : Fin (2 * lam), (mk k).ofMinkowski ≠ 0 := fun k ↦
    norm_ne_zero_iff.mp (by rw [hv_norm]; exact hR_pos.ne')
  have hT : IsTorricelliPoint x₁.ofMinkowski x₂.ofMinkowski x₃.ofMinkowski 0 := by
    refine isTorricelliPoint_of_sum_unit_eq_zero (hne k₀) (hne (shift3 hlam k₀))
      (hne (shift3 hlam (shift3 hlam k₀))) ?_
    simp only [sub_zero, x₁, x₂, x₃, hv_norm]
    simp only [mk, Convex.MinkowskiNormedSpace.ofMinkowski_toMinkowski, ← smul_add,
      sum_shift3_regular2LamPolygon hlam hdiv r θ₀ k₀, smul_zero]
  have hx₁_norm : ‖x₁‖ = 1 := by
    rw [← mem_sphere_zero_iff_norm, sphere_lambdaNormedPlane_eq]
    exact (regular2LamPolygon lam r θ₀).apply_mem_boundary ℝ k₀
  have hvert : (unitVec (x₁ - 0)).ofMinkowski ∈ (regular2LamPolygon lam r θ₀).vertexSet := by
    rw [sub_zero, unitVec_def, hx₁_norm, inv_one, one_smul]
    exact (regular2LamPolygon lam r θ₀).apply_mem_vertexSet k₀
  obtain ⟨A, hA, hcard⟩ := exists_finset_three_of_torricelliPoint hlam hr θ₀ hT
  exact ⟨A, x₁, x₂, x₃, hA, hcard, hT,
    ftSet_lambdaNormedPlane_of_torricelliPoint_vertex hlam hdiv hr θ₀ hA hT hvert⟩

/-- Concrete hexagonal example (`lam = 3, r = 1, θ₀ = 0`): the equilateral triangle at the
midpoints of edges `0, 2, 4` has Torricelli point `0` and its Fermat--Torricelli solution set is a
nondegenerate convex polygon. -/
theorem exists_three_points_polygon_hexagonal :
    ∃ (A : Finset (LambdaNormedPlane 3 (by decide) 1 zero_lt_one 0))
      (x₁ x₂ x₃ : LambdaNormedPlane 3 (by decide) 1 zero_lt_one 0),
      (A : Set (LambdaNormedPlane 3 (by decide) 1 zero_lt_one 0)) = {x₁, x₂, x₃} ∧
        A.card = 3 ∧
        IsTorricelliPoint x₁.ofMinkowski x₂.ofMinkowski x₃.ofMinkowski 0 ∧
        IsNondegenerateConvexPolygon (ftSet A) :=
  exists_three_points_polygon_of_three_dvd (by decide) ⟨1, rfl⟩ zero_lt_one 0

/-- Concrete hexagonal example (`lam = 3, r = 1, θ₀ = 0`): the equilateral triangle at vertices
`0, 2, 4` has Torricelli point `0` and its Fermat--Torricelli solution set is the singleton `{0}`.
-/
theorem exists_three_points_singleton_hexagonal :
    ∃ (A : Finset (LambdaNormedPlane 3 (by decide) 1 zero_lt_one 0))
      (x₁ x₂ x₃ : LambdaNormedPlane 3 (by decide) 1 zero_lt_one 0),
      (A : Set (LambdaNormedPlane 3 (by decide) 1 zero_lt_one 0)) = {x₁, x₂, x₃} ∧
        A.card = 3 ∧
        IsTorricelliPoint x₁.ofMinkowski x₂.ofMinkowski x₃.ofMinkowski 0 ∧
        ftSet A = {0} :=
  exists_three_points_singleton_of_three_dvd (by decide) ⟨1, rfl⟩ zero_lt_one 0

end HexagonalExamples

end Papers.arxiv_2210_04374
