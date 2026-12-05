module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard Friedberg, "Rodrigues, Olinde: "Des
   lois g\'{e}om\'{e}triques qui r\'{e}gissent les d\'{e}placements d'un syst\`{e}me solide...",
   translation and commentary", arXiv:2211.07787 (v1), https://arxiv.org/abs/2211.07787. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import Papers.arxiv_2211_07787.Defs

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import TauCeti.LinearAlgebra.Matrix.DotProduct

/-!
# Geometric Foundations of Rigid Motions in Euclidean 3-Space

This module formalizes the geometric foundations of rigid-body displacements in three-dimensional
Euclidean space from Olinde Rodrigues's 1840 memoir as translated and annotated by Richard
Friedberg (`arXiv:2211.07787v1`, Sections 1–6), proved under standard Lean axioms.

## Main results

* **Rigid placement, rotations, and distant-axis limit**: uniqueness from three noncollinear
  points (`eq_of_eq_on_three_noncollinear`), improper reflection witness
  (`reflection_fixes_three_noncollinear_and_det_neg_one`), reduction of two-fixed-point motions
  to axis rotations (`eq_axisRotation_of_fixes_two_points`), complementary and commuting
  coaxial rotations (`axisRotation_complementary`, `axisRotation_comm_same_axis`), translation
  as the distant-axis limit (`tendsto_axisRotation_distant_axis`), and parallel transport of a
  rotation axis (`axisRotation_parallel_transport`).
* **Translations and polygon law**: characterization of pure translations by constant
  displacement (`eq_translation_iff_const_displacement`), order-independent composition
  (`list_prod_translation`, `list_prod_translation_perm`), and coordinate projection
  decomposition (`list_prod_translation_eq_iff_orthonormalBasis`).
* **Euler's fixed-point theorem and Rodrigues's pyramid proof**: congruent-pyramid proof of
  the fixed axis (`rodrigues_pyramid_axis_fixed`), singular coincident-bisector case
  (`rodrigues_fixed_point_singular_case`), Euler's fixed-point theorem
  (`euler_fixed_point_theorem`), and its parallel-axis generalization
  (`euler_fixed_point_parallel_axis`).
* **Fundamental theorem and Chasles's screw theorem**: arbitrary-origin rotation-translation
  decomposition (`fundamental_theorem_decomp_at_origin`), invariance and uniqueness of the
  axial projection (`displacement_inner_axis_const`, `unique_const_projection_direction`),
  minimality of absolute translation (`abs_translation_le_norm_displacement`), Chasles's
  screw theorem (`chasles_screw_theorem`), and pure-rotation criterion
  (`pure_rotation_of_zero_translation`).
* **Locating the central axis**: Rodrigues's isosceles-triangle construction
  (`rodrigues_central_axis_construction`), planar-motion pure-rotation corollary
  (`pure_rotation_of_parallel_planes`), and Lévy's midpoint-perpendicular and two-pair
  plane-intersection construction (`levy_midpoint_perp`, `levy_central_axis_construction`).
* **Principal corollaries (a)–(f)**: constant axial projection (`consequence_a_const_projection`),
  Friedberg's chord proof of the line-rotation sine law
  (`consequence_b_line_angular_displacement`), parallel and orthogonal line cases
  (`consequence_c_parallel_and_normal_lines`), normal-plane translation
  (`consequence_d_normal_plane_translation`), midpoint minimality of distance to the central
  axis (`consequence_e_midpoint_closest_to_central_axis`), and the midpoint plane and symmetric
  correspondant theorem (`consequence_f_midpoint_plane`).

## Source correspondence

From `RF.tex` (`arXiv:2211.07787v1`):
* Sections 1 and 1.1: rigid placement, rotations, infinitesimal distant-axis limit, and parallel
  transport of a rotation axis.
* Sections 2 and 2.1: pure translations and the polygon law of translations.
* Section 3: Euler's fixed-point theorem via Rodrigues's congruent-pyramid argument.
* Sections 4 and 4.1: the fundamental theorem of rigid displacements and Chasles's screw theorem.
* Section 5: Rodrigues's and Lévy's constructions of the central axis.
* Section 6: Consequences (a)–(f) of the fundamental theorem.

## Formalization Notes

None in these sections.
-/

public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2211_07787

/-! ### Private geometric and algebraic helpers -/

private theorem linear_sub_apply (f : E3 ≃ᵃⁱ[ℝ] E3) (x p : E3) :
    f.linearIsometryEquiv (x - p) = f x - f p := by
  simpa [vsub_eq_sub] using f.map_vsub x p

private theorem affine_apply_eq_linear_sub (f : E3 ≃ᵃⁱ[ℝ] E3) (x p : E3) :
    f x = f.linearIsometryEquiv (x - p) + f p :=
  eq_add_of_sub_eq (linear_sub_apply f x p).symm

private theorem one_sub_cos_eq (θ : ℝ) : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
  have h := Real.cos_two_mul' (θ / 2)
  rw [mul_div_cancel₀ θ two_ne_zero] at h
  linarith [Real.sin_sq_add_cos_sq (θ / 2)]

private theorem sin_eq_two_mul_half (θ : ℝ) :
    Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
  have h := Real.sin_two_mul (θ / 2)
  rwa [mul_div_cancel₀ θ two_ne_zero] at h

private theorem linearIndependent_vsub_of_affineIndependent {p₀ p₁ p₂ : E3}
    (h : AffineIndependent ℝ ![p₀, p₁, p₂]) : LinearIndependent ℝ ![p₁ - p₀, p₂ - p₀] := by
  have hv := (affineIndependent_iff_linearIndependent_vsub ℝ ![p₀, p₁, p₂] (0 : Fin 3)).mp h
  let g : Fin 2 → {x : Fin 3 // x ≠ 0} := fun i ↦
    if i = 0 then ⟨1, by decide⟩ else ⟨2, by decide⟩
  have hg : Function.Injective g := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp [g] at hij ⊢
  convert hv.comp g hg using 1
  ext i j; fin_cases i <;> rfl

private theorem affineIndependent_of_crossE_ne_zero {p₀ p₁ p₂ : E3}
    (h : crossE (p₁ - p₀) (p₂ - p₀) ≠ 0) : AffineIndependent ℝ ![p₀, p₁, p₂] := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ ![p₀, p₁, p₂] (0 : Fin 3)]
  have hli := crossE_ne_zero_iff_linearIndependent.mp h
  let e : {x : Fin 3 // x ≠ 0} → Fin 2 := fun i ↦ if i.1 = 1 then 0 else 1
  have he : Function.Injective e := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ hab; fin_cases a <;> fin_cases b <;> simp [e] at ha hb hab ⊢
  convert hli.comp e he using 1
  ext ⟨i, hi⟩ j; fin_cases i
  · exact absurd rfl hi
  · rfl
  · rfl

private theorem eq_smul_crossE_of_inner_eq_zero {u v x : E3} (huv : crossE u v ≠ 0)
    (hu : ⟪x, u⟫_ℝ = 0) (hv : ⟪x, v⟫_ℝ = 0) :
    x = (⟪crossE u v, x⟫_ℝ / ‖crossE u v‖ ^ 2) • crossE u v := by
  have hcx : crossE x (crossE u v) = 0 := by
    rw [crossE_crossE, hv, hu, zero_smul, zero_smul, sub_self]
  have hzero : crossE (crossE u v) (crossE (crossE u v) x) = 0 := by
    rw [crossE_anticomm (crossE u v) x, hcx, neg_zero, crossE_zero_right]
  rw [crossE_crossE, real_inner_self_eq_norm_sq, sub_eq_zero] at hzero
  have hnorm : ‖crossE u v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr huv)
  calc
    x = (‖crossE u v‖ ^ 2)⁻¹ • (‖crossE u v‖ ^ 2 • x) := by
      rw [smul_smul, inv_mul_cancel₀ hnorm, one_smul]
    _ = (‖crossE u v‖ ^ 2)⁻¹ • (⟪crossE u v, x⟫_ℝ • crossE u v) := by rw [← hzero]
    _ = (⟪crossE u v, x⟫_ℝ / ‖crossE u v‖ ^ 2) • crossE u v := by
      rw [smul_smul, div_eq_inv_mul]

private theorem exists_smul_of_perp_two {u v x y : E3} (huv : crossE u v ≠ 0)
    (hx0 : x ≠ 0) (hxu : ⟪x, u⟫_ℝ = 0) (hxv : ⟪x, v⟫_ℝ = 0)
    (hyu : ⟪y, u⟫_ℝ = 0) (hyv : ⟪y, v⟫_ℝ = 0) : ∃ c : ℝ, y = c • x := by
  set a : ℝ := ⟪crossE u v, x⟫_ℝ / ‖crossE u v‖ ^ 2
  set b : ℝ := ⟪crossE u v, y⟫_ℝ / ‖crossE u v‖ ^ 2
  have hx : x = a • crossE u v := eq_smul_crossE_of_inner_eq_zero huv hxu hxv
  have hy : y = b • crossE u v := eq_smul_crossE_of_inner_eq_zero huv hyu hyv
  have ha : a ≠ 0 := fun h0 ↦ hx0 (by rw [hx, h0, zero_smul])
  exact ⟨b / a, by rw [hx, hy, smul_smul, div_mul_cancel₀ _ ha]⟩

private theorem eq_zero_of_inner_three_eq_zero {u v x : E3} (huv : crossE u v ≠ 0)
    (hu : ⟪x, u⟫_ℝ = 0) (hv : ⟪x, v⟫_ℝ = 0) (hw : ⟪x, crossE u v⟫_ℝ = 0) : x = 0 := by
  rw [eq_smul_crossE_of_inner_eq_zero huv hu hv, real_inner_comm, hw, zero_div, zero_smul]

private theorem exists_unit_perp {u : E3} (hu : ‖u‖ = 1) :
    ∃ e₁ : E3, ‖e₁‖ = 1 ∧ ⟪u, e₁⟫_ℝ = 0 := by
  let ex : E3 := toE3 ![1, 0, 0]
  let ey : E3 := toE3 ![0, 1, 0]
  by_cases hx : crossE u ex ≠ 0
  · refine ⟨‖crossE u ex‖⁻¹ • crossE u ex, ?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
    · rw [inner_smul_right, inner_self_crossE, mul_zero]
  · push Not at hx
    have hy : crossE u ey ≠ 0 := by
      intro h0
      have hx' : ofE3 u ⨯₃ ![1, 0, 0] = 0 := by simpa [ex] using congrArg ofE3 hx
      have hy' : ofE3 u ⨯₃ ![0, 1, 0] = 0 := by simpa [ey] using congrArg ofE3 h0
      have h1 : ofE3 u 1 = 0 := by simpa [crossProduct] using congrFun hx' 2
      have h2 : ofE3 u 2 = 0 := by simpa [crossProduct] using congrFun hx' 1
      have h0' : ofE3 u 0 = 0 := by simpa [crossProduct] using congrFun hy' 2
      have hnorm := norm_eq_one_iff_dotProduct_self.mp hu
      simp only [dotProduct, Fin.sum_univ_three, h0', h1, h2] at hnorm
      norm_num at hnorm
    refine ⟨‖crossE u ey‖⁻¹ • crossE u ey, ?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]
    · rw [inner_smul_right, inner_self_crossE, mul_zero]

private theorem exists_angle_cos_sin {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ < 2 * Real.pi ∧ Real.cos θ = c ∧ Real.sin θ = s := by
  have hc1 : -1 ≤ c := by nlinarith [sq_nonneg s]
  have hc2 : c ≤ 1 := by nlinarith [sq_nonneg s]
  have hsqrt : √(1 - c ^ 2) = |s| := by
    rw [show 1 - c ^ 2 = s ^ 2 by linarith, Real.sqrt_sq_eq_abs]
  by_cases hs : 0 ≤ s
  · refine ⟨Real.arccos c, Real.arccos_nonneg c,
      lt_of_le_of_lt (Real.arccos_le_pi c) (by linarith [Real.pi_pos]),
      Real.cos_arccos hc1 hc2, ?_⟩
    rw [Real.sin_arccos, hsqrt, abs_of_nonneg hs]
  · push Not at hs
    have hpos : 0 < Real.arccos c := Real.arccos_pos.mpr (by nlinarith)
    refine ⟨2 * Real.pi - Real.arccos c, by linarith [Real.arccos_le_pi c, Real.pi_pos],
      by linarith, by rw [Real.cos_two_pi_sub, Real.cos_arccos hc1 hc2], ?_⟩
    rw [Real.sin_two_pi_sub, Real.sin_arccos, hsqrt, abs_of_neg hs, neg_neg]

private theorem norm_rotLinear_sub_self_sq {u : E3} (hu : ‖u‖ = 1) (θ : ℝ) (w : E3) :
    ‖rotLinear u θ w - w‖ ^ 2 = 2 * (1 - Real.cos θ) * ‖w - ⟪w, u⟫_ℝ • u‖ ^ 2 := by
  set w_perp : E3 := w - ⟪w, u⟫_ℝ • u
  have hperp : ⟪u, w_perp⟫_ℝ = 0 := by
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hu, one_pow, mul_one,
      real_inner_comm u w, sub_self]
  have hdiff : rotLinear u θ w - w =
      (Real.cos θ - 1) • w_perp + Real.sin θ • crossE u w_perp := by
    conv_lhs => rw [show w = w_perp + ⟪w, u⟫_ℝ • u by simp [w_perp]]
    rw [map_add, map_smul, rotLinear_self hu θ, rotLinear_apply hu θ w_perp, hperp, mul_zero,
      zero_smul, add_zero]
    module
  have hncross : ‖crossE u w_perp‖ ^ 2 = ‖w_perp‖ ^ 2 := by
    rw [norm_crossE_sq, hu, one_pow, one_mul, hperp, zero_pow two_ne_zero, sub_zero]
  rw [hdiff, norm_add_sq_real, norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs,
    Real.norm_eq_abs, sq_abs, sq_abs, hncross, inner_smul_left, inner_smul_right,
    inner_crossE_self]
  have hsc := Real.sin_sq_add_cos_sq θ
  simp only [mul_zero, add_zero]
  nlinarith

private theorem rotLinear_ne_refl_imp_sin_half_ne_zero {u : E3} (hu : ‖u‖ = 1) {θ : ℝ}
    (hne : rotLinear u θ ≠ LinearIsometryEquiv.refl ℝ E3) : Real.sin (θ / 2) ≠ 0 := by
  intro hs
  apply hne
  have hsq : Real.sin (θ / 2) ^ 2 = 0 := by rw [hs, zero_pow two_ne_zero]
  have hcos : Real.cos θ = 1 := by linarith [one_sub_cos_eq θ]
  have hsin : Real.sin θ = 0 := by rw [sin_eq_two_mul_half, hs]; ring
  apply LinearIsometryEquiv.ext; intro x
  rw [rotLinear_apply hu θ x, hcos, hsin]; simp

private theorem rotLinear_fix_iff {u : E3} (hu : ‖u‖ = 1) {θ : ℝ}
    (hne : rotLinear u θ ≠ LinearIsometryEquiv.refl ℝ E3) (w : E3) :
    rotLinear u θ w = w ↔ ∃ s : ℝ, w = s • u := by
  constructor
  · intro hfix
    have hsin : Real.sin (θ / 2) ≠ 0 := rotLinear_ne_refl_imp_sin_half_ne_zero hu hne
    have h1mc : 0 < 1 - Real.cos θ := by rw [one_sub_cos_eq]; positivity
    have hsq := norm_rotLinear_sub_self_sq hu θ w
    rw [hfix, sub_self, norm_zero, zero_pow two_ne_zero] at hsq
    have hzero : w - ⟪w, u⟫_ℝ • u = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith : ‖w - ⟪w, u⟫_ℝ • u‖ ^ 2 = 0))
    exact ⟨⟪w, u⟫_ℝ, sub_eq_zero.mp hzero⟩
  · rintro ⟨s, rfl⟩; rw [map_smul, rotLinear_self hu θ]

private theorem exists_fixed_nonzero_of_det_one {L : E3 ≃ₗᵢ[ℝ] E3}
    (hL : LinearMap.det L.toLinearMap = 1) : ∃ u : E3, u ≠ 0 ∧ L u = u := by
  set R : Matrix (Fin 3) (Fin 3) ℝ := linearToMatrix L
  have hSO : R ∈ Matrix.orthogonalGroup (Fin 3) ℝ ∧ R.det = 1 :=
    Matrix.mem_specialOrthogonalGroup_iff.mp
      ((linearToMatrix_mem_specialOrthogonalGroup_iff L).mpr hL)
  have hdet : (R - 1).det = 0 := by
    have h1 : (R - 1).det = (1 - Rᵀ).det := by
      have hm : R - 1 = R * (1 - Rᵀ) := by
        rw [Matrix.mul_sub, Matrix.mul_one, (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).1 hSO.1]
      rw [hm, Matrix.det_mul, hSO.2, one_mul]
    rw [← Matrix.det_transpose (1 - Rᵀ), Matrix.transpose_sub, Matrix.transpose_one,
      Matrix.transpose_transpose] at h1
    have h2 : (1 - R).det = -(R - 1).det := by
      rw [show (1 - R : Matrix (Fin 3) (Fin 3) ℝ) = -(R - 1) by abel, Matrix.det_neg,
        Fintype.card_fin]
      norm_num
    linarith
  rcases Matrix.exists_mulVec_eq_zero_iff.mpr hdet with ⟨v, hv0, hv⟩
  refine ⟨toE3 v, fun h0 ↦ hv0 (by simpa using congrArg ofE3 h0), ?_⟩
  apply ofE3.injective
  rw [ofE3_linear_apply, ofE3_toE3]
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hv
  exact hv

private theorem mem_span_pair_iff_inner_crossE_eq_zero {a b x : E3} (hab : crossE a b ≠ 0) :
    x ∈ Submodule.span ℝ ({a, b} : Set E3) ↔ ⟪x, crossE a b⟫_ℝ = 0 := by
  set n : E3 := crossE a b
  constructor
  · intro hx
    refine Submodule.span_induction ?_ (by simp) (fun y z _ _ hy hz ↦ by
      rw [inner_add_left, hy, hz, add_zero]) (fun c y _ hy ↦ by
      rw [inner_smul_left, hy, mul_zero]) hx
    rintro y (hy | hy)
    · rw [hy]; exact inner_self_crossE a b
    · rw [hy]; exact inner_crossE_self a b
  · intro hxn
    have hbn_a : ⟪a, crossE b n⟫_ℝ = ‖n‖ ^ 2 := by
      rw [triple_product_crossE, triple_product_crossE, real_inner_self_eq_norm_sq]
    have hna_b : ⟪b, crossE n a⟫_ℝ = ‖n‖ ^ 2 := by
      rw [triple_product_crossE, real_inner_self_eq_norm_sq]
    have hcross_bn_na : crossE (crossE b n) (crossE n a) = ‖n‖ ^ 2 • n := by
      rw [crossE_crossE, real_inner_comm a (crossE b n), hbn_a, inner_crossE_right, zero_smul,
        sub_zero]
    have hne_bn_na : crossE (crossE b n) (crossE n a) ≠ 0 := by
      rw [hcross_bn_na]
      exact smul_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.mpr hab)) hab
    set z : E3 := ‖n‖ ^ 2 • x - ⟪x, crossE b n⟫_ℝ • a - ⟪x, crossE n a⟫_ℝ • b
    have hz1 : ⟪z, crossE b n⟫_ℝ = 0 := by
      simp only [z, inner_sub_left, inner_smul_left, RCLike.conj_to_real, hbn_a,
        inner_self_crossE, mul_zero, sub_zero]; ring
    have hz2 : ⟪z, crossE n a⟫_ℝ = 0 := by
      simp only [z, inner_sub_left, inner_smul_left, RCLike.conj_to_real, hna_b,
        inner_crossE_self, mul_zero, sub_zero]; ring
    have hz3 : ⟪z, crossE (crossE b n) (crossE n a)⟫_ℝ = 0 := by
      rw [hcross_bn_na, inner_smul_right]
      simp only [z, inner_sub_left, inner_smul_left, RCLike.conj_to_real, hxn]
      simp [n]
    have hz0 : z = 0 := eq_zero_of_inner_three_eq_zero hne_bn_na hz1 hz2 hz3
    have hnorm : ‖n‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hab)
    have hx_eq : x = (⟪x, crossE b n⟫_ℝ / ‖n‖ ^ 2) • a + (⟪x, crossE n a⟫_ℝ / ‖n‖ ^ 2) • b := by
      have h1 : ‖n‖ ^ 2 • x = ⟪x, crossE b n⟫_ℝ • a + ⟪x, crossE n a⟫_ℝ • b :=
        sub_eq_zero.mp (by simpa [z, sub_sub] using hz0)
      calc
        x = (‖n‖ ^ 2)⁻¹ • (‖n‖ ^ 2 • x) := by rw [smul_smul, inv_mul_cancel₀ hnorm, one_smul]
        _ = (‖n‖ ^ 2)⁻¹ • (⟪x, crossE b n⟫_ℝ • a + ⟪x, crossE n a⟫_ℝ • b) := by rw [h1]
        _ = _ := by rw [smul_add, smul_smul, smul_smul, div_eq_inv_mul, div_eq_inv_mul]
    rw [hx_eq]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

/-! ### Section 1: Placement, Fixed-Axis Rotations, and Distant-Axis Limit -/

/-- Two proper rigid motions agreeing on three noncollinear points are equal. -/
theorem eq_of_eq_on_three_noncollinear {f g : E3 ≃ᵃⁱ[ℝ] E3}
    (hf : IsProperRigidMotion f) (hg : IsProperRigidMotion g)
    {p₀ p₁ p₂ : E3} (hind : AffineIndependent ℝ ![p₀, p₁, p₂])
    (h0 : f p₀ = g p₀) (h1 : f p₁ = g p₁) (h2 : f p₂ = g p₂) : f = g := by
  set u₁ : E3 := p₁ - p₀
  set u₂ : E3 := p₂ - p₀
  have hcross : crossE u₁ u₂ ≠ 0 :=
    crossE_ne_zero_iff_linearIndependent.mpr (linearIndependent_vsub_of_affineIndependent hind)
  set L₁ : E3 ≃ₗᵢ[ℝ] E3 := f.linearIsometryEquiv
  set L₂ : E3 ≃ₗᵢ[ℝ] E3 := g.linearIsometryEquiv
  have hdet₁ : LinearMap.det L₁.toLinearMap = 1 := by
    simpa [L₁, isProperRigidMotion_iff, AffineIsometryEquiv.linear_eq_linear_isometry] using hf
  have hdet₂ : LinearMap.det L₂.toLinearMap = 1 := by
    simpa [L₂, isProperRigidMotion_iff, AffineIsometryEquiv.linear_eq_linear_isometry] using hg
  have hL₁ : L₁ u₁ = L₂ u₁ := by rw [linear_sub_apply, linear_sub_apply, h1, h0]
  have hL₂ : L₁ u₂ = L₂ u₂ := by rw [linear_sub_apply, linear_sub_apply, h2, h0]
  have hLw : L₁ (crossE u₁ u₂) = L₂ (crossE u₁ u₂) := by
    rw [linearIsometryEquiv_crossE hdet₁, linearIsometryEquiv_crossE hdet₂, hL₁, hL₂]
  have hLeq : L₁ = L₂ := by
    apply LinearIsometryEquiv.ext; intro x
    have hsub0 : L₁.symm (L₂ x) - x = 0 := by
      refine eq_zero_of_inner_three_eq_zero hcross ?_ ?_ ?_
      · rw [inner_sub_left, ← L₁.inner_map_map, L₁.apply_symm_apply, hL₁, L₂.inner_map_map,
          sub_self]
      · rw [inner_sub_left, ← L₁.inner_map_map, L₁.apply_symm_apply, hL₂, L₂.inner_map_map,
          sub_self]
      · rw [inner_sub_left, ← L₁.inner_map_map, L₁.apply_symm_apply, hLw, L₂.inner_map_map,
          sub_self]
    calc
      L₁ x = L₁ (L₁.symm (L₂ x)) := by rw [sub_eq_zero.mp hsub0]
      _ = L₂ x := L₁.apply_symm_apply (L₂ x)
  apply AffineIsometryEquiv.ext; intro x
  rw [affine_apply_eq_linear_sub f x p₀, affine_apply_eq_linear_sub g x p₀]
  change L₁ (x - p₀) + f p₀ = L₂ (x - p₀) + g p₀
  rw [hLeq, h0]

/-- A proper rigid motion fixing three noncollinear points is the identity. -/
theorem eq_one_of_fixes_three_noncollinear {f : E3 ≃ᵃⁱ[ℝ] E3} (hf : IsProperRigidMotion f)
    {p₀ p₁ p₂ : E3} (hind : AffineIndependent ℝ ![p₀, p₁, p₂])
    (h0 : f p₀ = p₀) (h1 : f p₁ = p₁) (h2 : f p₂ = p₂) : f = 1 :=
  eq_of_eq_on_three_noncollinear hf isProperRigidMotion_one hind h0 h1 h2

/-- Reflection across the horizontal coordinate plane fixes three noncollinear points while
having determinant `-1` and being distinct from the identity. -/
theorem reflection_fixes_three_noncollinear_and_det_neg_one :
    ∃ (f : E3 ≃ᵃⁱ[ℝ] E3) (p₀ p₁ p₂ : E3),
      AffineIndependent ℝ ![p₀, p₁, p₂] ∧ f p₀ = p₀ ∧ f p₁ = p₁ ∧ f p₂ = p₂ ∧
      LinearMap.det f.linear.toLinearMap = -1 ∧ f ≠ 1 := by
  let R : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![(1 : ℝ), 1, -1]
  have hR : R ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    ext i j; fin_cases i <;> fin_cases j <;> simp [R, Matrix.mul_apply, Fin.sum_univ_three]
  let f : E3 ≃ᵃⁱ[ℝ] E3 := rigidOfMatrix R hR 0
  let p₀ : E3 := 0
  let p₁ : E3 := toE3 ![1, 0, 0]
  let p₂ : E3 := toE3 ![0, 1, 0]
  refine ⟨f, p₀, p₁, p₂, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply affineIndependent_of_crossE_ne_zero
    intro h0
    have h' : (![1, 0, 0] : Fin 3 → ℝ) ⨯₃ ![0, 1, 0] = 0 := by
      simpa [p₀, p₁, p₂] using congrArg ofE3 h0
    have h2 := congrFun h' 2
    simp [crossProduct] at h2
  · apply ofE3.injective; ext i; fin_cases i <;> simp [f, R, p₀]
  · apply ofE3.injective; ext i
    fin_cases i <;> simp [f, R, p₁, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · apply ofE3.injective; ext i
    fin_cases i <;> simp [f, R, p₂, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · rw [AffineIsometryEquiv.linear_eq_linear_isometry, rigidOfMatrix_linear, det_matrixToLinear]
    simp [R, Matrix.det_diagonal, Fin.prod_univ_three]
  · intro hf1
    have hval := congrArg (fun g : E3 ≃ᵃⁱ[ℝ] E3 ↦ ofE3 (g (toE3 ![0, 0, 1])) 2) hf1
    simp [f, R, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at hval
    norm_num at hval

/-- Any proper rigid motion fixing two distinct points fixes every point of the line through
them and reduces to a rotation about that line. -/
theorem eq_axisRotation_of_fixes_two_points {f : E3 ≃ᵃⁱ[ℝ] E3} (hf : IsProperRigidMotion f)
    {p₀ p₁ : E3} (hne : p₀ ≠ p₁) (h0 : f p₀ = p₀) (h1 : f p₁ = p₁) :
    (∀ s : ℝ, f (p₀ + s • (p₁ - p₀)) = p₀ + s • (p₁ - p₀)) ∧
      ∃ θ : ℝ, 0 ≤ θ ∧ θ < 2 * Real.pi ∧
        f = axisRotation p₀ (‖p₁ - p₀‖⁻¹ • (p₁ - p₀)) θ := by
  set L : E3 ≃ₗᵢ[ℝ] E3 := f.linearIsometryEquiv
  have hsub_ne : p₁ - p₀ ≠ 0 := sub_ne_zero.mpr hne.symm
  have hLp : L (p₁ - p₀) = p₁ - p₀ := by rw [linear_sub_apply, h1, h0]
  refine ⟨fun s ↦ by
    rw [affine_apply_eq_linear_sub f (p₀ + s • (p₁ - p₀)) p₀, add_sub_cancel_left, map_smul,
      hLp, h0, add_comm], ?_⟩
  set u : E3 := ‖p₁ - p₀‖⁻¹ • (p₁ - p₀)
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hsub_ne)]
  have hLu : L u = u := by simp [u, hLp]
  rcases exists_unit_perp hu with ⟨e₁, he₁, hue₁⟩
  set e₂ : E3 := crossE u e₁
  have he₂ : ‖e₂‖ = 1 := by
    have hsq : ‖e₂‖ ^ 2 = 1 := by rw [norm_crossE_sq, hu, he₁, hue₁]; norm_num
    nlinarith [norm_nonneg e₂]
  have hLe₁_u : ⟪L e₁, u⟫_ℝ = 0 := by rw [← hLu, L.inner_map_map, real_inner_comm, hue₁]
  set c : ℝ := ⟪L e₁, e₁⟫_ℝ
  set s : ℝ := ⟪L e₁, e₂⟫_ℝ
  have hce : crossE e₁ e₂ = u := by
    rw [crossE_crossE, real_inner_comm u e₁, hue₁, real_inner_self_eq_norm_sq, he₁]; simp
  have hLe₁_decomp : L e₁ = c • e₁ + s • e₂ := by
    have hne12 : crossE e₁ e₂ ≠ 0 := by
      rw [hce]; exact norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
    refine sub_eq_zero.mp (eq_zero_of_inner_three_eq_zero hne12 ?_ ?_ ?_)
    · rw [inner_sub_left, inner_add_left, inner_smul_left, inner_smul_left,
        real_inner_self_eq_norm_sq, he₁, inner_crossE_right]; simp [c]
    · rw [inner_sub_left, inner_add_left, inner_smul_left, inner_smul_left,
        real_inner_self_eq_norm_sq, he₂, inner_crossE_self]; simp [s]
    · rw [hce, inner_sub_left, inner_add_left, inner_smul_left, inner_smul_left,
        hLe₁_u, real_inner_comm u e₁, hue₁, inner_crossE_left]; simp
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    have hnorm : ‖L e₁‖ ^ 2 = 1 := by rw [L.norm_map, he₁, one_pow]
    rw [hLe₁_decomp, norm_add_sq_real, norm_smul, norm_smul, he₁, he₂, mul_one, mul_one,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, inner_smul_left, inner_smul_right,
      inner_crossE_self] at hnorm
    linarith
  rcases exists_angle_cos_sin hcs with ⟨θ, hθ0, hθ2pi, hcos, hsin⟩
  refine ⟨θ, hθ0, hθ2pi, ?_⟩
  have hind : AffineIndependent ℝ ![p₀, p₀ + u, p₀ + e₁] := by
    apply affineIndependent_of_crossE_ne_zero
    simp only [add_sub_cancel_left]
    exact norm_ne_zero_iff.mp (by rw [he₂]; exact one_ne_zero)
  refine eq_of_eq_on_three_noncollinear hf (isProperRigidMotion_axisRotation p₀ u θ) hind ?_ ?_ ?_
  · rw [h0, axisRotation_apply, sub_self, map_zero, zero_add]
  · rw [affine_apply_eq_linear_sub f (p₀ + u) p₀, add_sub_cancel_left, hLu, h0,
      axisRotation_apply, add_sub_cancel_left, rotLinear_self hu θ]
  · rw [affine_apply_eq_linear_sub f (p₀ + e₁) p₀, add_sub_cancel_left, hLe₁_decomp, h0,
      axisRotation_apply, add_sub_cancel_left, rotLinear_apply hu θ e₁, hue₁, hcos, hsin]
    simp [e₂]

/-- Reversing the oriented axis and replacing the angle by its complement to `2π` yields the
same axis rotation. -/
theorem axisRotation_complementary (p₀ : E3) {u : E3} (hu : ‖u‖ = 1) (θ : ℝ) :
    axisRotation p₀ (-u) (2 * Real.pi - θ) = axisRotation p₀ u θ := by
  rw [axisRotation_neg_axis, neg_sub]
  calc
    axisRotation p₀ u (θ - 2 * Real.pi) =
        axisRotation p₀ u (θ - 2 * Real.pi + 2 * Real.pi) :=
      (axisRotation_add_two_pi p₀ hu (θ - 2 * Real.pi)).symm
    _ = axisRotation p₀ u θ := by ring_nf

/-- Rotations about the same axis commute. -/
theorem axisRotation_comm_same_axis (p₀ u : E3) (θ₁ θ₂ : ℝ) :
    axisRotation p₀ u θ₁ * axisRotation p₀ u θ₂ =
      axisRotation p₀ u θ₂ * axisRotation p₀ u θ₁ := by
  rw [axisRotation_add, axisRotation_add, add_comm]

/-- A translation by `v` is the limit of rotations of angle `‖v‖ / R` about an axis orthogonal
to `v` at distance `R → +∞`. -/
theorem tendsto_axisRotation_distant_axis {u v : E3} (hu : ‖u‖ = 1) (hv : v ≠ 0)
    (huv : ⟪u, v⟫_ℝ = 0) (x : E3) :
    Filter.Tendsto
      (fun R : ℝ ↦ axisRotation (R • (‖v‖⁻¹ • crossE u v)) u (‖v‖ / R) x)
      Filter.atTop (nhds (x + v)) := by
  have hvnorm : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  have ht_zero : Filter.Tendsto (fun R : ℝ ↦ ‖v‖ / R) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop Filter.tendsto_id
  have ht_nhdsWithin : Filter.Tendsto (fun R : ℝ ↦ ‖v‖ / R) Filter.atTop (nhdsWithin 0 {0}ᶜ) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht_zero,
      (Filter.eventually_gt_atTop (0 : ℝ)).mono fun R hR ↦
        Set.mem_compl_singleton_iff.mpr (div_ne_zero hvnorm (ne_of_gt hR))⟩
  have hsin_div : Filter.Tendsto (fun R : ℝ ↦ Real.sin (‖v‖ / R) / (‖v‖ / R))
      Filter.atTop (nhds 1) := by
    have h0 := (hasDerivAt_iff_tendsto_slope_zero.mp (Real.hasDerivAt_sin 0)).comp ht_nhdsWithin
    simpa [Function.comp_def, div_eq_inv_mul] using h0
  have hcos_div : Filter.Tendsto (fun R : ℝ ↦ (1 - Real.cos (‖v‖ / R)) / (‖v‖ / R))
      Filter.atTop (nhds 0) := by
    have h0 := ((hasDerivAt_iff_tendsto_slope_zero.mp (Real.hasDerivAt_cos 0)).comp
      ht_nhdsWithin).neg
    refine h0.congr' (Filter.Eventually.of_forall fun R ↦ ?_) |>.trans (by simp)
    simp only [Function.comp_def, zero_add, Real.cos_zero, smul_eq_mul]
    ring
  have hcos_lim : Filter.Tendsto (fun R : ℝ ↦ Real.cos (‖v‖ / R)) Filter.atTop (nhds 1) := by
    simpa [Function.comp_def] using (Real.continuous_cos.tendsto 0).comp ht_zero
  have hsin_lim : Filter.Tendsto (fun R : ℝ ↦ Real.sin (‖v‖ / R)) Filter.atTop (nhds 0) := by
    simpa [Function.comp_def] using (Real.continuous_sin.tendsto 0).comp ht_zero
  have hmain : Filter.Tendsto
      (fun R : ℝ ↦
        (Real.cos (‖v‖ / R) • x + Real.sin (‖v‖ / R) • crossE u x +
          ((1 - Real.cos (‖v‖ / R)) * ⟪u, x⟫_ℝ) • u) +
        ((1 - Real.cos (‖v‖ / R)) / (‖v‖ / R)) • crossE u v +
        (Real.sin (‖v‖ / R) / (‖v‖ / R)) • v)
      Filter.atTop (nhds (x + v)) := by
    have h1 := hcos_lim.smul_const x
    have h2 := hsin_lim.smul_const (crossE u x)
    have h3 := (((tendsto_const_nhds (x := (1 : ℝ))).sub hcos_lim).mul_const
      ⟪u, x⟫_ℝ).smul_const u
    simpa using (((h1.add h2).add h3).add (hcos_div.smul_const (crossE u v))).add
      (hsin_div.smul_const v)
  refine hmain.congr' ((Filter.eventually_gt_atTop (0 : ℝ)).mono fun R hR ↦ ?_)
  dsimp only
  set p : E3 := R • (‖v‖⁻¹ • crossE u v)
  have hp_u : ⟪u, p⟫_ℝ = 0 := by simp [p, inner_smul_right]
  have hup : crossE u p = -(R * ‖v‖⁻¹) • v := by
    simp only [p, crossE_smul_right, crossE_crossE, huv, zero_smul, zero_sub,
      real_inner_self_eq_norm_sq, hu, one_pow, one_smul, smul_neg, smul_smul, neg_smul]
  have hRp : rotLinear u (‖v‖ / R) p =
      Real.cos (‖v‖ / R) • p - (Real.sin (‖v‖ / R) * (R * ‖v‖⁻¹)) • v := by
    rw [rotLinear_apply hu, hp_u, mul_zero, zero_smul, add_zero, hup, smul_smul]
    module
  have hinv : R * ‖v‖⁻¹ = (‖v‖ / R)⁻¹ := by field_simp [hvnorm, ne_of_gt hR]
  rw [axisRotation_apply, map_sub, rotLinear_apply hu, hRp,
    show (1 - Real.cos (‖v‖ / R)) / (‖v‖ / R) = (1 - Real.cos (‖v‖ / R)) * (R * ‖v‖⁻¹) by
      rw [div_eq_mul_inv, hinv],
    show Real.sin (‖v‖ / R) / (‖v‖ / R) = Real.sin (‖v‖ / R) * (R * ‖v‖⁻¹) by
      rw [div_eq_mul_inv, hinv]]
  simp only [p, smul_smul]
  module

/-! ### Subsection 1.1: Parallel Transport of a Rotation Axis -/

/-- Replacing a rotation axis by a parallel axis produces the same rotation followed by a
translation equal to the chord of the second axis about the first (equivalently, the opposite
of the chord of the first axis about the second). -/
theorem axisRotation_parallel_transport (p₁ p₂ u : E3) (θ : ℝ) :
    axisRotation p₁ u θ =
      translation (axisRotation p₁ u θ p₂ - p₂) * axisRotation p₂ u θ ∧
    axisRotation p₁ u θ p₂ - p₂ = p₁ - axisRotation p₂ u θ p₁ := by
  constructor
  · apply AffineIsometryEquiv.ext; intro x
    simp only [AffineIsometryEquiv.coe_mul, Function.comp_apply, translation_apply,
      axisRotation_apply]
    calc
      rotLinear u θ (x - p₁) + p₁ = rotLinear u θ ((x - p₂) + (p₂ - p₁)) + p₁ := by
        rw [show (x - p₂) + (p₂ - p₁) = x - p₁ by abel]
      _ = rotLinear u θ (x - p₂) + rotLinear u θ (p₂ - p₁) + p₁ := by rw [map_add, add_assoc]
      _ = rotLinear u θ (x - p₂) + p₂ + (rotLinear u θ (p₂ - p₁) + p₁ - p₂) := by abel
  · simp only [axisRotation_apply]
    rw [show p₁ - p₂ = -(p₂ - p₁) by abel, map_neg]; abel

/-! ### Section 2 & 2.1: Translations and the Polygon Law -/

/-- An affine isometry is a pure translation if and only if all points undergo the same
displacement. -/
theorem eq_translation_iff_const_displacement (f : E3 ≃ᵃⁱ[ℝ] E3) :
    (∃ v : E3, f = translation v) ↔ ∀ x y : E3, displacement f x = displacement f y := by
  constructor
  · rintro ⟨v, rfl⟩ x y; simp [displacement_apply]
  · intro h
    refine ⟨f 0, AffineIsometryEquiv.ext fun x ↦ ?_⟩
    have hx := h x 0
    simp only [displacement_apply, sub_zero] at hx
    rw [translation_apply, add_comm]
    exact eq_add_of_sub_eq hx

/-- Successive translations compose to the translation by the vector sum of their steps. -/
theorem list_prod_translation (vs : List E3) :
    (vs.map translation).prod = translation vs.sum := by
  induction vs with
  | nil => simp
  | cons v vs ih => rw [List.map_cons, List.prod_cons, ih, List.sum_cons, translation_add]

/-- The resultant of successive translations is independent of their order. -/
theorem list_prod_translation_perm {vs ws : List E3} (h : vs.Perm ws) :
    (vs.map translation).prod = (ws.map translation).prod := by
  rw [list_prod_translation, list_prod_translation, h.sum_eq]

/-- Two translation vectors agree if and only if their projections onto every direction agree. -/
theorem eq_iff_forall_inner (v w : E3) : v = w ↔ ∀ d : E3, ⟪v, d⟫_ℝ = ⟪w, d⟫_ℝ :=
  ⟨fun h _ ↦ h ▸ rfl, fun h ↦ ext_inner_right ℝ h⟩

/-- A sequence of translations composes to a target translation if and only if the sums of
their projections along any orthonormal triad equal the target projections. -/
theorem list_prod_translation_eq_iff_orthonormalBasis (b : OrthonormalBasis (Fin 3) ℝ E3)
    (vs : List E3) (w : E3) :
    (vs.map translation).prod = translation w ↔
      ∀ i : Fin 3, (vs.map fun v ↦ ⟪v, b i⟫_ℝ).sum = ⟪w, b i⟫_ℝ := by
  have hsum_inner : ∀ d : E3, (vs.map fun v ↦ ⟪v, d⟫_ℝ).sum = ⟪vs.sum, d⟫_ℝ := by
    intro d
    induction vs with
    | nil => simp
    | cons v vs ih => simp [ih, inner_add_left]
  rw [list_prod_translation]
  constructor
  · intro h i
    have hv : vs.sum = w := by simpa using congrArg (fun g : E3 ≃ᵃⁱ[ℝ] E3 ↦ g 0) h
    rw [hsum_inner, hv]
  · intro h
    have hv : vs.sum = w :=
      InnerProductSpace.ext_inner_right_basis b.toBasis fun i ↦ by simpa [hsum_inner] using h i
    rw [hv]

/-! ### Section 3: Euler's Fixed-Point Theorem and Rodrigues's Pyramid Proof -/

/-- Rodrigues's congruent-pyramid step: for a proper rigid motion fixing `O` and noncollinear
`O, A, B` whose displacements `f A - A` and `f B - B` are linearly independent, any point `S`
on the intersection of the two angle-bisecting planes `N_a` and `N_b` is fixed by `f`. -/
theorem rodrigues_pyramid_axis_fixed {f : E3 ≃ᵃⁱ[ℝ] E3} (hf : IsProperRigidMotion f)
    {O A B S : E3} (hO : f O = O) (hAB : AffineIndependent ℝ ![O, A, B])
    (hSA : ⟪S - O, f A - A⟫_ℝ = 0) (hSB : ⟪S - O, f B - B⟫_ℝ = 0)
    (hli : LinearIndependent ℝ ![f A - A, f B - B]) :
    dist S A = dist S (f A) ∧ dist S B = dist S (f B) ∧ f S = S := by
  set L : E3 ≃ₗᵢ[ℝ] E3 := f.linearIsometryEquiv
  have hdet : LinearMap.det L.toLinearMap = 1 := by
    simpa [L, isProperRigidMotion_iff, AffineIsometryEquiv.linear_eq_linear_isometry] using hf
  set a : E3 := A - O
  set b : E3 := B - O
  set s : E3 := S - O
  have hLa : L a = f A - O := by rw [linear_sub_apply, hO]
  have hLb : L b = f B - O := by rw [linear_sub_apply, hO]
  have hLs : L s = f S - O := by rw [linear_sub_apply, hO]
  have hsubA : L a - a = f A - A := by rw [hLa]; simp only [a]; abel
  have hsubB : L b - b = f B - B := by rw [hLb]; simp only [b]; abel
  have hinnerA : ⟪s, L a⟫_ℝ = ⟪s, a⟫_ℝ := by
    rw [← hsubA, inner_sub_right] at hSA; linarith
  have hinnerB : ⟪s, L b⟫_ℝ = ⟪s, b⟫_ℝ := by
    rw [← hsubB, inner_sub_right] at hSB; linarith
  have hdistA : dist S A = dist S (f A) := by
    rw [dist_eq_norm, dist_eq_norm]
    have hsq : ‖S - A‖ ^ 2 = ‖S - f A‖ ^ 2 := by
      rw [show S - A = s - a by simp [s, a], show S - f A = s - L a by rw [hLa]; simp [s],
        norm_sub_sq_real s a, norm_sub_sq_real s (L a), L.norm_map, hinnerA]
    nlinarith [norm_nonneg (S - A), norm_nonneg (S - f A)]
  have hdistB : dist S B = dist S (f B) := by
    rw [dist_eq_norm, dist_eq_norm]
    have hsq : ‖S - B‖ ^ 2 = ‖S - f B‖ ^ 2 := by
      rw [show S - B = s - b by simp [s, b], show S - f B = s - L b by rw [hLb]; simp [s],
        norm_sub_sq_real s b, norm_sub_sq_real s (L b), L.norm_map, hinnerB]
    nlinarith [norm_nonneg (S - B), norm_nonneg (S - f B)]
  refine ⟨hdistA, hdistB, ?_⟩
  rcases exists_fixed_nonzero_of_det_one hdet with ⟨u, hu0, hLu⟩
  have huA : ⟪u, f A - A⟫_ℝ = 0 := by
    rw [← hsubA, inner_sub_right, ← hLu, L.inner_map_map, hLu, sub_self]
  have huB : ⟪u, f B - B⟫_ℝ = 0 := by
    rw [← hsubB, inner_sub_right, ← hLu, L.inner_map_map, hLu, sub_self]
  rcases exists_smul_of_perp_two (crossE_ne_zero_iff_linearIndependent.mpr hli) hu0 huA huB hSA hSB
    with ⟨c, hsc⟩
  have hcross_ab : crossE (L a) (L b) ≠ 0 := by
    rw [← linearIsometryEquiv_crossE hdet]
    have hab : crossE a b ≠ 0 :=
      crossE_ne_zero_iff_linearIndependent.mpr (linearIndependent_vsub_of_affineIndependent hAB)
    exact fun h0 ↦ hab (L.injective (by simpa using h0))
  have hLseq : L s = s := sub_eq_zero.mp (eq_zero_of_inner_three_eq_zero hcross_ab
    (by rw [inner_sub_left, L.inner_map_map, hinnerA, sub_self])
    (by rw [inner_sub_left, L.inner_map_map, hinnerB, sub_self])
    (by rw [hsc, map_smul, hLu, sub_self, inner_zero_left]))
  rw [hLs] at hLseq
  exact sub_left_inj.mp hLseq

/-- Singular case of Rodrigues's proof: when the bisecting planes `N_a` and `N_b` coincide
(linearly dependent displacements) while the planes `OAB` and `OA'B'` are distinct, their line
of intersection is nontrivial and fixed pointwise by `f`. -/
theorem rodrigues_fixed_point_singular_case {f : E3 ≃ᵃⁱ[ℝ] E3}
    {O A B : E3} (hO : f O = O) (hAB : AffineIndependent ℝ ![O, A, B])
    (hdep : ¬ LinearIndependent ℝ ![f A - A, f B - B])
    (hQ : Submodule.span ℝ ({A - O, B - O} : Set E3) ≠
      Submodule.span ℝ ({f A - O, f B - O} : Set E3)) :
    (∃ v : E3, v ≠ 0 ∧ v ∈ Submodule.span ℝ ({A - O, B - O} : Set E3) ⊓
      Submodule.span ℝ ({f A - O, f B - O} : Set E3)) ∧
    ∀ S : E3, S - O ∈ Submodule.span ℝ ({A - O, B - O} : Set E3) ⊓
      Submodule.span ℝ ({f A - O, f B - O} : Set E3) → f S = S := by
  set L : E3 ≃ₗᵢ[ℝ] E3 := f.linearIsometryEquiv
  set a : E3 := A - O
  set b : E3 := B - O
  have hLa : L a = f A - O := by rw [linear_sub_apply, hO]
  have hLb : L b = f B - O := by rw [linear_sub_apply, hO]
  have hli_ab : LinearIndependent ℝ ![a, b] := linearIndependent_vsub_of_affineIndependent hAB
  have hab : crossE a b ≠ 0 := crossE_ne_zero_iff_linearIndependent.mpr hli_ab
  have hab' : crossE (L a) (L b) ≠ 0 := by
    rw [crossE_ne_zero_iff_linearIndependent]
    rw [show ![L a, L b] = L.toLinearMap ∘ ![a, b] by ext i j; fin_cases i <;> rfl]
    exact hli_ab.map' L.toLinearMap (LinearMap.ker_eq_bot.mpr L.injective)
  have hex : ∃ c₁ c₂ : ℝ, (c₁ ≠ 0 ∨ c₂ ≠ 0) ∧ c₁ • (f A - A) + c₂ • (f B - B) = 0 := by
    rw [Fintype.linearIndependent_iff] at hdep
    push Not at hdep
    rcases hdep with ⟨g, hgsum, i, hgi⟩
    refine ⟨g 0, g 1, ?_, by simpa [Fin.sum_univ_two] using hgsum⟩
    fin_cases i
    · exact Or.inl hgi
    · exact Or.inr hgi
  rcases hex with ⟨c₁, c₂, hcne, hcsum⟩
  set v : E3 := c₁ • a + c₂ • b
  have hv0 : v ≠ 0 := by
    intro h0
    have hzero := Fintype.linearIndependent_iff.mp hli_ab ![c₁, c₂]
      (by simpa [Fin.sum_univ_two, v] using h0)
    rcases hcne with h1 | h2
    · exact h1 (hzero 0)
    · exact h2 (hzero 1)
  have hLv : L v = v := by
    have hdiff : L v - v = c₁ • (f A - A) + c₂ • (f B - B) := by
      simp only [v, map_add, map_smul, hLa, hLb]
      rw [show f A - A = f A - O - a by simp [a], show f B - B = f B - O - b by simp [b]]
      module
    exact sub_eq_zero.mp (hdiff.trans hcsum)
  have hv_mem : v ∈ Submodule.span ℝ ({a, b} : Set E3) ⊓
      Submodule.span ℝ ({f A - O, f B - O} : Set E3) := by
    refine ⟨Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))), ?_⟩
    rw [show v = c₁ • (f A - O) + c₂ • (f B - O) by rw [← hLv]; simp [v, hLa, hLb]]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  refine ⟨⟨v, hv0, hv_mem⟩, ?_⟩
  set n : E3 := crossE a b
  set n' : E3 := crossE (L a) (L b)
  have hcross_nn' : crossE n n' ≠ 0 := by
    intro h0
    apply hQ
    have hcol : n' = (⟪n, n'⟫_ℝ / ‖n‖ ^ 2) • n := by
      have hcc := crossE_crossE n n n'
      rw [h0, crossE_zero_right, real_inner_self_eq_norm_sq] at hcc
      have hsub := sub_eq_zero.mp hcc.symm
      have hnn : ‖n‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hab)
      calc
        n' = (‖n‖ ^ 2)⁻¹ • (‖n‖ ^ 2 • n') := by rw [smul_smul, inv_mul_cancel₀ hnn, one_smul]
        _ = (‖n‖ ^ 2)⁻¹ • (⟪n, n'⟫_ℝ • n) := by rw [← hsub]
        _ = (⟪n, n'⟫_ℝ / ‖n‖ ^ 2) • n := by rw [smul_smul, div_eq_inv_mul]
    have hcoef : ⟪n, n'⟫_ℝ / ‖n‖ ^ 2 ≠ 0 := fun hc ↦ hab' (by rw [hcol, hc, zero_smul])
    ext x
    rw [← hLa, ← hLb, mem_span_pair_iff_inner_crossE_eq_zero hab,
      mem_span_pair_iff_inner_crossE_eq_zero hab']
    change ⟪x, n⟫_ℝ = 0 ↔ ⟪x, n'⟫_ℝ = 0
    rw [hcol, inner_smul_right, mul_eq_zero]; simp [hcoef]
  intro S hS
  rcases exists_smul_of_perp_two hcross_nn' hv0
    ((mem_span_pair_iff_inner_crossE_eq_zero hab).mp hv_mem.1)
    ((mem_span_pair_iff_inner_crossE_eq_zero hab').mp (by simpa [hLa, hLb] using hv_mem.2))
    ((mem_span_pair_iff_inner_crossE_eq_zero hab).mp hS.1)
    ((mem_span_pair_iff_inner_crossE_eq_zero hab').mp (by simpa [hLa, hLb] using hS.2))
    with ⟨c, hSc⟩
  rw [affine_apply_eq_linear_sub f S O, hSc, map_smul, hLv, ← hSc, hO, sub_add_cancel]

/-- Euler's fixed-point theorem: every proper rigid motion fixing a point `O` is a rotation by
an angle `θ ∈ [0, π]` about a unit axis through `O`. -/
theorem euler_fixed_point_theorem {f : E3 ≃ᵃⁱ[ℝ] E3} (hf : IsProperRigidMotion f)
    {O : E3} (hO : f O = O) :
    ∃ (u : E3) (θ : ℝ), ‖u‖ = 1 ∧ 0 ≤ θ ∧ θ ≤ Real.pi ∧ f = axisRotation O u θ := by
  have hdet : LinearMap.det f.linearIsometryEquiv.toLinearMap = 1 := by
    simpa [isProperRigidMotion_iff, AffineIsometryEquiv.linear_eq_linear_isometry] using hf
  have hSO := (linearToMatrix_mem_specialOrthogonalGroup_iff f.linearIsometryEquiv).mpr hdet
  rcases Matrix.exists_exp_crossProductMatrix_eq_of_mem_specialOrthogonalGroup hSO with
    ⟨n, θ, hn, hθ0, hθpi, hexp⟩
  refine ⟨toE3 n, θ, norm_eq_one_iff_dotProduct_self.mpr hn, hθ0, hθpi, ?_⟩
  apply AffineIsometryEquiv.ext; intro x
  rw [affine_apply_eq_linear_sub f x O, hO, axisRotation_apply]
  congr 1
  apply ofE3.injective
  rw [ofE3_linear_apply, rotLinear_def, ofE3_matrixToLinear, rotMatrix_def, ofE3_toE3, hexp]

/-- Parallel-axis generalization of Euler's fixed-point theorem: a proper rigid motion fixing
`O` can be written as a rotation about any parallel axis through `O'` followed by the opposite
of the chord described by `O` under that rotation. -/
theorem euler_fixed_point_parallel_axis {f : E3 ≃ᵃⁱ[ℝ] E3} (hf : IsProperRigidMotion f)
    {O : E3} (hO : f O = O) (O' : E3) :
    ∃ (u : E3) (θ : ℝ), ‖u‖ = 1 ∧ 0 ≤ θ ∧ θ ≤ Real.pi ∧
      f = translation (O - axisRotation O' u θ O) * axisRotation O' u θ := by
  rcases euler_fixed_point_theorem hf hO with ⟨u, θ, hu, hθ0, hθpi, hrot⟩
  rcases axisRotation_parallel_transport O O' u θ with ⟨hpar, hchord⟩
  exact ⟨u, θ, hu, hθ0, hθpi, by rw [hrot, hpar, hchord]⟩

/-! ### Section 4 & 4.1: Fundamental Theorem and Chasles's Screw Theorem -/

/-- Fundamental theorem of rigid displacements: every proper rigid motion has a fixed rotation
axis direction `u` and angle `θ ∈ [0, π]` such that, for any chosen origin `O₁`, the motion
decomposes as a rotation about `O₁` followed by translation by `f O₁ - O₁`, or equivalently as
that translation followed by the same rotation about `f O₁`. -/
theorem fundamental_theorem_decomp_at_origin {f : E3 ≃ᵃⁱ[ℝ] E3} (hf : IsProperRigidMotion f) :
    ∃ (u : E3) (θ : ℝ), ‖u‖ = 1 ∧ 0 ≤ θ ∧ θ ≤ Real.pi ∧
      ∀ O₁ : E3,
        f = translation (f O₁ - O₁) * axisRotation O₁ u θ ∧
        f = axisRotation (f O₁) u θ * translation (f O₁ - O₁) := by
  let g : E3 ≃ᵃⁱ[ℝ] E3 := translation (-f 0) * f
  have hg_prop : IsProperRigidMotion g := (isProperRigidMotion_translation _).mul hf
  have hg0 : g 0 = 0 := by simp [g]
  rcases euler_fixed_point_theorem hg_prop hg0 with ⟨u, θ, hu, hθ0, hθpi, hrot⟩
  have hlin : f.linearIsometryEquiv = rotLinear u θ := by
    apply LinearIsometryEquiv.ext; intro x
    have hgx : g x = rotLinear u θ x := by simp [hrot, axisRotation_apply]
    have hfx : f x = f.linearIsometryEquiv x + f 0 := by
      simpa using affine_apply_eq_linear_sub f x 0
    have hga : g x = f x + (-f 0) := by simp [g]
    rw [hga, hfx] at hgx
    simpa [add_assoc] using hgx
  refine ⟨u, θ, hu, hθ0, hθpi, fun O₁ ↦ ⟨?_, ?_⟩⟩
  · apply AffineIsometryEquiv.ext; intro x
    simp only [AffineIsometryEquiv.coe_mul, Function.comp_apply, translation_apply,
      axisRotation_apply]
    rw [affine_apply_eq_linear_sub f x O₁, hlin]; abel
  · apply AffineIsometryEquiv.ext; intro x
    simp only [AffineIsometryEquiv.coe_mul, Function.comp_apply, translation_apply,
      axisRotation_apply]
    rw [affine_apply_eq_linear_sub f x O₁, hlin, show x + (f O₁ - O₁) - f O₁ = x - O₁ by abel]

/-- All point displacements of a proper rigid motion have the same projection onto the rotation
axis direction. -/
theorem displacement_inner_axis_const {f : E3 ≃ᵃⁱ[ℝ] E3} {u : E3} {θ : ℝ}
    (hu : ‖u‖ = 1) (hlin : f.linearIsometryEquiv = rotLinear u θ) (x y : E3) :
    ⟪displacement f x, u⟫_ℝ = ⟪displacement f y, u⟫_ℝ := by
  have hdiff : displacement f x - displacement f y = rotLinear u θ (x - y) - (x - y) := by
    rw [displacement_apply, displacement_apply, affine_apply_eq_linear_sub f x y, hlin]; abel
  have h0 : ⟪displacement f x - displacement f y, u⟫_ℝ = 0 := by
    rw [hdiff, inner_sub_left, rotLinear_inner_axis hu θ, sub_self]
  rw [inner_sub_left] at h0; linarith

/-- For a non-translational rigid motion, the rotation axis direction `±u` is the unique unit
direction onto which the point displacement has constant projection. -/
theorem unique_const_projection_direction {f : E3 ≃ᵃⁱ[ℝ] E3} {u w : E3} {θ : ℝ}
    (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) (hlin : f.linearIsometryEquiv = rotLinear u θ)
    (hne : rotLinear u θ ≠ LinearIsometryEquiv.refl ℝ E3)
    (hconst : ∀ x y : E3, ⟪displacement f x, w⟫_ℝ = ⟪displacement f y, w⟫_ℝ) :
    w = u ∨ w = -u := by
  have hfix_symm : (rotLinear u θ).symm w = w := by
    apply ext_inner_left ℝ; intro z
    have hdiff : displacement f z - displacement f 0 = rotLinear u θ z - z := by
      rw [displacement_apply, displacement_apply, affine_apply_eq_linear_sub f z 0, sub_zero, hlin]
      abel
    have hinner : ⟪rotLinear u θ z - z, w⟫_ℝ = 0 := by
      rw [← hdiff, inner_sub_left, hconst z 0, sub_self]
    rw [inner_sub_left] at hinner
    have hsymm : ⟪z, (rotLinear u θ).symm w⟫_ℝ = ⟪rotLinear u θ z, w⟫_ℝ := by
      rw [← (rotLinear u θ).inner_map_map, (rotLinear u θ).apply_symm_apply]
    linarith
  have hfix : rotLinear u θ w = w := by
    calc
      rotLinear u θ w = rotLinear u θ ((rotLinear u θ).symm w) := by rw [hfix_symm]
      _ = w := (rotLinear u θ).apply_symm_apply w
  rcases (rotLinear_fix_iff hu hne w).mp hfix with ⟨s, rfl⟩
  have hs : |s| = 1 := by simpa [norm_smul, hu, Real.norm_eq_abs] using hw
  rcases eq_or_eq_neg_of_abs_eq hs with rfl | rfl
  · exact Or.inl (one_smul ℝ u)
  · exact Or.inr (neg_one_smul ℝ u)

/-- The magnitude of the axial projection of `displacement f x` never exceeds `‖displacement f x‖`,
with equality precisely on the central axis. -/
theorem abs_translation_le_norm_displacement (f : E3 ≃ᵃⁱ[ℝ] E3) {u : E3} (hu : ‖u‖ = 1) (x : E3) :
    |⟪displacement f x, u⟫_ℝ| ≤ ‖displacement f x‖ ∧
      (|⟪displacement f x, u⟫_ℝ| = ‖displacement f x‖ ↔
        IsCentralAxisPoint f u ⟪displacement f x, u⟫_ℝ x) := by
  set d : E3 := displacement f x
  set t : ℝ := ⟪d, u⟫_ℝ
  have hpyth : ‖d‖ ^ 2 = ‖d - t • u‖ ^ 2 + t ^ 2 := by
    have horth : ⟪d - t • u, t • u⟫_ℝ = 0 := by
      rw [inner_smul_right, inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, hu]
      simp [t]
    conv_lhs => rw [show d = (d - t • u) + t • u by abel]
    rw [norm_add_sq_real, horth, mul_zero, add_zero, norm_smul, hu, mul_one, Real.norm_eq_abs,
      sq_abs]
  have hle : |t| ≤ ‖d‖ := by
    have hsq : |t| ^ 2 ≤ ‖d‖ ^ 2 := by rw [sq_abs]; nlinarith [sq_nonneg ‖d - t • u‖]
    nlinarith [abs_nonneg t, norm_nonneg d]
  refine ⟨hle, ?_⟩
  rw [isCentralAxisPoint_iff]
  constructor
  · intro heq
    have hsq : t ^ 2 = ‖d‖ ^ 2 := by rw [← sq_abs, heq]
    have h0 : ‖d - t • u‖ ^ 2 = 0 := by linarith
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
  · intro hd
    change d = t • u at hd
    rw [hd, norm_smul, hu, mul_one, Real.norm_eq_abs]

/-! ### Section 5: Locating the Central Axis -/

/-- Rodrigues's isosceles-triangle construction of a point on the central axis: given a rigid
motion with linear part `rotLinear u θ` (`sin (θ / 2) ≠ 0`) and any base point `A`, setting
`t = ⟪displacement f A, u⟫`, `Z = f A - t • u`, and erecting the isosceles triangle `AZV`
with vertex angle `θ` in the plane normal to `u` produces a central-axis point `V` whose
rotation sends `A` to `Z` (and fixes `V` when `t = 0`). -/
theorem rodrigues_central_axis_construction {f : E3 ≃ᵃⁱ[ℝ] E3} {u : E3} {θ : ℝ}
    (hu : ‖u‖ = 1) (hlin : f.linearIsometryEquiv = rotLinear u θ)
    (hsin : Real.sin (θ / 2) ≠ 0) (A : E3) :
    let t := ⟪displacement f A, u⟫_ℝ
    let Z := f A - t • u
    let V := midpoint ℝ A Z + ((1 / 2 : ℝ) * Real.cot (θ / 2)) • crossE u (Z - A)
    ‖V - A‖ = ‖V - Z‖ ∧ IsCentralAxisPoint f u t V ∧ axisRotation V u θ A = Z ∧
      (t = 0 → f V = V) := by
  intro t Z V
  set w : E3 := Z - A
  have hwu : ⟪u, w⟫_ℝ = 0 := by
    rw [show w = displacement f A - t • u by simp [w, Z, displacement_apply]; abel,
      inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hu, one_pow, mul_one,
      real_inner_comm (displacement f A) u, sub_self]
  have hVA : V - A = (1 / 2 : ℝ) • w + ((1 / 2 : ℝ) * Real.cot (θ / 2)) • crossE u w := by
    have hm : midpoint ℝ A Z - A = (1 / 2 : ℝ) • w := by
      rw [midpoint_eq_smul_add, invOf_eq_inv]; simp only [w]; module
    rw [← hm]; simp only [V, w]; abel
  have hVZ : V - Z = -(1 / 2 : ℝ) • w + ((1 / 2 : ℝ) * Real.cot (θ / 2)) • crossE u w := by
    rw [show V - Z = (V - A) - w by simp [w], hVA]; module
  have hisosc : ‖V - A‖ = ‖V - Z‖ := by
    have hsq : ‖V - A‖ ^ 2 = ‖V - Z‖ ^ 2 := by
      rw [hVA, hVZ, norm_add_sq_real, norm_add_sq_real, inner_smul_left, inner_smul_right,
        inner_smul_left, inner_smul_right, inner_crossE_self, norm_smul, norm_smul]
      simp [Real.norm_eq_abs, norm_smul]
    nlinarith [norm_nonneg (V - A), norm_nonneg (V - Z)]
  have hrot_VA : rotLinear u θ (V - A) - (V - A) = -w := by
    have hVA_u : ⟪u, V - A⟫_ℝ = 0 := by
      rw [hVA, inner_add_right, inner_smul_right, inner_smul_right, hwu, inner_self_crossE]; simp
    have hcross_uVA : crossE u (V - A) =
        (1 / 2 : ℝ) • crossE u w - ((1 / 2 : ℝ) * Real.cot (θ / 2)) • w := by
      rw [hVA, crossE_add_right, crossE_smul_right, crossE_smul_right, crossE_crossE, hwu,
        zero_smul, zero_sub, real_inner_self_eq_norm_sq, hu, one_pow, one_smul, smul_neg,
        ← sub_eq_add_neg]
    rw [rotLinear_apply hu θ (V - A), hVA_u, mul_zero, zero_smul, add_zero,
      show Real.cos θ • (V - A) + Real.sin θ • crossE u (V - A) - (V - A) =
        (Real.cos θ - 1) • (V - A) + Real.sin θ • crossE u (V - A) by module,
      hcross_uVA, hVA, show Real.cos θ - 1 = -2 * Real.sin (θ / 2) ^ 2 by
        linarith [one_sub_cos_eq θ],
      sin_eq_two_mul_half θ, Real.cot_eq_cos_div_sin]
    have hcw : (-2 * Real.sin (θ / 2) ^ 2) * (1 / 2 : ℝ) -
        (2 * Real.sin (θ / 2) * Real.cos (θ / 2)) *
          ((1 / 2 : ℝ) * (Real.cos (θ / 2) / Real.sin (θ / 2))) = -1 := by
      have hsc := Real.sin_sq_add_cos_sq (θ / 2); field_simp [hsin]; linarith
    have hcc : (-2 * Real.sin (θ / 2) ^ 2) *
          ((1 / 2 : ℝ) * (Real.cos (θ / 2) / Real.sin (θ / 2))) +
        (2 * Real.sin (θ / 2) * Real.cos (θ / 2)) * (1 / 2 : ℝ) = 0 := by
      field_simp [hsin]; ring
    calc
      (-2 * Real.sin (θ / 2) ^ 2) •
            ((1 / 2 : ℝ) • w + ((1 / 2 : ℝ) * (Real.cos (θ / 2) / Real.sin (θ / 2))) •
              crossE u w) +
          (2 * Real.sin (θ / 2) * Real.cos (θ / 2)) •
            ((1 / 2 : ℝ) • crossE u w -
              ((1 / 2 : ℝ) * (Real.cos (θ / 2) / Real.sin (θ / 2))) • w)
          = ((-2 * Real.sin (θ / 2) ^ 2) * (1 / 2 : ℝ) -
              (2 * Real.sin (θ / 2) * Real.cos (θ / 2)) *
                ((1 / 2 : ℝ) * (Real.cos (θ / 2) / Real.sin (θ / 2)))) • w +
            ((-2 * Real.sin (θ / 2) ^ 2) *
                ((1 / 2 : ℝ) * (Real.cos (θ / 2) / Real.sin (θ / 2))) +
              (2 * Real.sin (θ / 2) * Real.cos (θ / 2)) * (1 / 2 : ℝ)) • crossE u w := by module
      _ = (-1 : ℝ) • w + (0 : ℝ) • crossE u w := by rw [hcw, hcc]
      _ = -w := by simp
  have hcentral : IsCentralAxisPoint f u t V := by
    rw [isCentralAxisPoint_iff, displacement_apply, affine_apply_eq_linear_sub f V A, hlin,
      show rotLinear u θ (V - A) + f A - V = (rotLinear u θ (V - A) - (V - A)) + (f A - A) by
        abel, hrot_VA]
    simp [w, Z]
  have hrotA : axisRotation V u θ A = Z := by
    rw [axisRotation_apply, show A - V = -(V - A) by abel, map_neg,
      show rotLinear u θ (V - A) = (V - A) - w by
        rw [← sub_add_cancel (rotLinear u θ (V - A)) (V - A), hrot_VA]; abel]
    simp [w]
  refine ⟨hisosc, hcentral, hrotA, fun ht0 ↦ ?_⟩
  rw [isCentralAxisPoint_iff, displacement_apply, ht0, zero_smul] at hcentral
  exact sub_eq_zero.mp hcentral

/-- Chasles's screw theorem: every non-translational proper rigid motion decomposes as a
commuting rotation about a unique central axis `p₀ + ℝ • u` (with `0 < θ ≤ π`) and translation
along that axis. -/
theorem chasles_screw_theorem {f : E3 ≃ᵃⁱ[ℝ] E3} (hf : IsProperRigidMotion f)
    (hne : f.linearIsometryEquiv ≠ LinearIsometryEquiv.refl ℝ E3) :
    ∃ (u : E3) (θ t : ℝ) (p₀ : E3),
      ‖u‖ = 1 ∧ 0 < θ ∧ θ ≤ Real.pi ∧
      f = translation (t • u) * axisRotation p₀ u θ ∧
      f = axisRotation p₀ u θ * translation (t • u) ∧
      ∀ x : E3, IsCentralAxisPoint f u t x ↔ ∃ s : ℝ, x = p₀ + s • u := by
  rcases fundamental_theorem_decomp_at_origin hf with ⟨u, θ, hu, hθ0, hθpi, hdecomp⟩
  have hlin : f.linearIsometryEquiv = rotLinear u θ := by
    rcases hdecomp 0 with ⟨h1, _⟩
    apply LinearIsometryEquiv.ext; intro x
    have hv := linear_sub_apply f x 0
    rw [sub_zero] at hv
    rw [hv, h1]
    simp only [AffineIsometryEquiv.coe_mul, Function.comp_apply, translation_apply,
      axisRotation_apply, sub_zero, map_zero, zero_add]
    abel
  have hne_rot : rotLinear u θ ≠ LinearIsometryEquiv.refl ℝ E3 := hlin ▸ hne
  have hθpos : 0 < θ := lt_of_le_of_ne hθ0 fun h0 ↦ hne_rot (by rw [← h0, rotLinear_zero])
  have hsin : Real.sin (θ / 2) ≠ 0 := rotLinear_ne_refl_imp_sin_half_ne_zero hu hne_rot
  set t : ℝ := ⟪displacement f 0, u⟫_ℝ
  set Z : E3 := f 0 - t • u
  set p₀ : E3 := midpoint ℝ 0 Z + ((1 / 2 : ℝ) * Real.cot (θ / 2)) • crossE u (Z - 0)
  have hfp₀ : f p₀ - p₀ = t • u := (rodrigues_central_axis_construction hu hlin hsin 0).2.1
  rcases hdecomp p₀ with ⟨hfd1, hfd2⟩
  rw [hfp₀] at hfd1 hfd2
  have hfd2' : f = axisRotation p₀ u θ * translation (t • u) := by
    rw [show f p₀ = p₀ + t • u by rw [← hfp₀]; abel, axisRotation_shift_origin p₀ hu θ t] at hfd2
    exact hfd2
  refine ⟨u, θ, t, p₀, hu, hθpos, hθpi, hfd1, hfd2', fun x ↦ ?_⟩
  rw [isCentralAxisPoint_iff, displacement_apply]
  have hiff : f x - x = t • u ↔ rotLinear u θ (x - p₀) = x - p₀ := by
    rw [affine_apply_eq_linear_sub f x p₀, hlin,
      show rotLinear u θ (x - p₀) + f p₀ - x =
        (rotLinear u θ (x - p₀) - (x - p₀)) + (f p₀ - p₀) by abel, hfp₀]
    exact ⟨fun h ↦ sub_eq_zero.mp (add_right_cancel (h.trans (zero_add (t • u)).symm)),
      fun h ↦ by rw [h, sub_self, zero_add]⟩
  rw [hiff, rotLinear_fix_iff hu hne_rot]
  exact ⟨fun ⟨s, hs⟩ ↦ ⟨s, by rw [← hs]; abel⟩, fun ⟨s, h⟩ ↦ ⟨s, by rw [h]; abel⟩⟩

/-- If the axial translation component vanishes, a non-translational proper rigid motion
reduces to a pure rotation about its central axis. -/
theorem pure_rotation_of_zero_translation {f : E3 ≃ᵃⁱ[ℝ] E3} {u : E3} {θ : ℝ}
    (hu : ‖u‖ = 1) (hlin : f.linearIsometryEquiv = rotLinear u θ)
    (hne : rotLinear u θ ≠ LinearIsometryEquiv.refl ℝ E3)
    {A : E3} (ht : ⟪displacement f A, u⟫_ℝ = 0) :
    ∃ p₀ : E3, f = axisRotation p₀ u θ := by
  have hsin : Real.sin (θ / 2) ≠ 0 := rotLinear_ne_refl_imp_sin_half_ne_zero hu hne
  rcases rodrigues_central_axis_construction hu hlin hsin A with ⟨_, _, _, hfix⟩
  set Z := f A - ⟪displacement f A, u⟫_ℝ • u
  set V := midpoint ℝ A Z + ((1 / 2 : ℝ) * Real.cot (θ / 2)) • crossE u (Z - A)
  refine ⟨V, AffineIsometryEquiv.ext fun x ↦ ?_⟩
  rw [affine_apply_eq_linear_sub f x V, hlin, hfix ht, axisRotation_apply]

/-- A non-translational proper rigid motion keeping every point in a plane normal to `u`
reduces to a pure rotation about an axis parallel to `u`. -/
theorem pure_rotation_of_parallel_planes {f : E3 ≃ᵃⁱ[ℝ] E3} (hf : IsProperRigidMotion f)
    (hne : f.linearIsometryEquiv ≠ LinearIsometryEquiv.refl ℝ E3)
    {u : E3} (hu : ‖u‖ = 1) (hplane : ∀ x : E3, ⟪displacement f x, u⟫_ℝ = 0) :
    ∃ (p₀ : E3) (θ : ℝ), 0 < θ ∧ θ < 2 * Real.pi ∧ f = axisRotation p₀ u θ := by
  rcases chasles_screw_theorem hf hne with ⟨v, φ, t, p₀, hv, hφ0, hφpi, hfd, _, _⟩
  have hlin : f.linearIsometryEquiv = rotLinear v φ := by
    apply LinearIsometryEquiv.ext; intro x
    have h0 := linear_sub_apply f x 0
    rw [sub_zero] at h0
    rw [h0, hfd]
    simp only [AffineIsometryEquiv.coe_mul, Function.comp_apply, translation_apply,
      axisRotation_apply, zero_sub, map_sub, map_neg]
    abel
  have hne_v : rotLinear v φ ≠ LinearIsometryEquiv.refl ℝ E3 := hlin ▸ hne
  have huv : u = v ∨ u = -v :=
    unique_const_projection_direction hv hu hlin hne_v (fun x y ↦ by rw [hplane x, hplane y])
  have ht0 : t = 0 := by
    have h0 := hplane p₀
    rw [show displacement f p₀ = t • v by rw [displacement_apply, hfd]; simp [axisRotation_apply]]
      at h0
    rcases huv with rfl | rfl
    · simpa [inner_smul_left, real_inner_self_eq_norm_sq, hu] using h0
    · simpa [inner_smul_left, inner_neg_right, real_inner_self_eq_norm_sq, hv] using h0
  rw [ht0, zero_smul, translation_zero, one_mul] at hfd
  rcases huv with rfl | rfl
  · exact ⟨p₀, φ, hφ0, lt_of_le_of_lt hφpi (by linarith [Real.pi_pos]), hfd⟩
  · refine ⟨p₀, 2 * Real.pi - φ, by linarith [Real.pi_pos], by linarith, ?_⟩
    rw [hfd, ← axisRotation_complementary p₀ hv φ]

/-- Lévy's midpoint perpendicularity lemma: for any point `A` and its orthogonal projections `C`
and `C'` onto the central axis, the segment joining the midpoints `C_m` and `A_m` is orthogonal
to both the displacement `f A - A` and the central-axis direction `u`. -/
theorem levy_midpoint_perp {f : E3 ≃ᵃⁱ[ℝ] E3} {p₀ u : E3} {θ t : ℝ} (hu : ‖u‖ = 1)
    (hf : f = translation (t • u) * axisRotation p₀ u θ) (A : E3) :
    let C := p₀ + ⟪A - p₀, u⟫_ℝ • u
    let C' := p₀ + ⟪f A - p₀, u⟫_ℝ • u
    let C_m := midpoint ℝ C C'
    let A_m := dispMidpoint f A
    ⟪A_m - C_m, displacement f A⟫_ℝ = 0 ∧ ⟪A_m - C_m, u⟫_ℝ = 0 := by
  intro C C' C_m A_m
  set r : E3 := A - C
  have hru : ⟪r, u⟫_ℝ = 0 := by
    rw [show r = (A - p₀) - ⟪A - p₀, u⟫_ℝ • u by simp only [r, C]; abel,
      inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, hu]; simp
  have hfA : f A = rotLinear u θ (A - p₀) + p₀ + t • u := by rw [hf]; simp [axisRotation_apply]
  have hinner_fA : ⟪f A - p₀, u⟫_ℝ = ⟪A - p₀, u⟫_ℝ + t := by
    rw [show f A - p₀ = rotLinear u θ (A - p₀) + t • u by rw [hfA]; abel, inner_add_left,
      rotLinear_inner_axis hu θ, inner_smul_left, real_inner_self_eq_norm_sq, hu]; simp
  have hC' : C' = C + t • u := by simp only [C', C, hinner_fA, add_smul, add_assoc]
  set r' : E3 := rotLinear u θ r
  have hfA_C' : f A - C' = r' := by
    rw [hfA, hC', show A - p₀ = r + ⟪A - p₀, u⟫_ℝ • u by simp only [r, C]; abel,
      map_add, map_smul, rotLinear_self hu θ]
    simp only [C, r']; abel
  have hr'u : ⟪r', u⟫_ℝ = 0 := by rw [← hru]; exact rotLinear_inner_axis hu θ r
  have hr_eq : A = C + r := by simp [r]
  have hr'_eq : f A = C' + r' := by rw [← hfA_C']; abel
  have hAmCm : A_m - C_m = (1 / 2 : ℝ) • (r + r') := by
    dsimp only [A_m, C_m]
    rw [dispMidpoint_def, midpoint_eq_smul_add, midpoint_eq_smul_add, invOf_eq_inv, hr'_eq, hr_eq]
    module
  have hdisp : displacement f A = (r' - r) + t • u := by
    rw [displacement_apply, hr'_eq, hr_eq, hC']; abel
  have horth_u : ⟪A_m - C_m, u⟫_ℝ = 0 := by
    rw [hAmCm, inner_smul_left, inner_add_left, hru, hr'u, add_zero, mul_zero]
  refine ⟨?_, horth_u⟩
  have hnorm : ‖r'‖ = ‖r‖ := (rotLinear u θ).norm_map r
  rw [hdisp, inner_add_right, inner_smul_right, horth_u, mul_zero, add_zero, hAmCm,
    inner_smul_left, inner_add_left, inner_sub_right r r' r, inner_sub_right r' r' r,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm r r', hnorm]
  ring

/-- Lévy's two-pair plane-intersection construction of the central axis: given two points whose
transverse displacements are linearly independent, a point `X` lies on the intersection of the
two associated planes if and only if `X` lies on the central axis. -/
theorem levy_central_axis_construction {f : E3 ≃ᵃⁱ[ℝ] E3} {u : E3} {θ t : ℝ}
    (hu : ‖u‖ = 1) (hlin : f.linearIsometryEquiv = rotLinear u θ)
    {A B : E3} (ht : ⟪displacement f A, u⟫_ℝ = t)
    (hli : LinearIndependent ℝ ![displacement f A - t • u, displacement f B - t • u]) (X : E3) :
    (⟪X - dispMidpoint f A, displacement f A - t • u⟫_ℝ = 0 ∧
      ⟪X - dispMidpoint f B, displacement f B - t • u⟫_ℝ = 0) ↔
    IsCentralAxisPoint f u t X := by
  set wA : E3 := displacement f A - t • u
  set wB : E3 := displacement f B - t • u
  have hne_rot : rotLinear u θ ≠ LinearIsometryEquiv.refl ℝ E3 := by
    intro h1
    have hconst : displacement f A = displacement f B := by
      have hAB := affine_apply_eq_linear_sub f A B
      rw [hlin, h1] at hAB
      change f A = (A - B) + f B at hAB
      rw [displacement_apply, displacement_apply, hAB]; abel
    have hsum : ∑ i : Fin 2, ![(1 : ℝ), -1] i • ![wA, wB] i = 0 := by
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_smul,
        neg_smul, wA, wB, hconst, add_neg_cancel]
    have h0 := Fintype.linearIndependent_iff.mp hli ![(1 : ℝ), -1] hsum 0
    norm_num at h0
  have hsin : Real.sin (θ / 2) ≠ 0 := rotLinear_ne_refl_imp_sin_half_ne_zero hu hne_rot
  set Z := f A - ⟪displacement f A, u⟫_ℝ • u
  set p₀ := midpoint ℝ A Z + ((1 / 2 : ℝ) * Real.cot (θ / 2)) • crossE u (Z - A)
  have hp₀_ca : IsCentralAxisPoint f u t p₀ := by
    rw [← ht]; exact (rodrigues_central_axis_construction hu hlin hsin A).2.1
  have hf_screw : f = translation (t • u) * axisRotation p₀ u θ := by
    apply AffineIsometryEquiv.ext; intro y
    simp only [AffineIsometryEquiv.coe_mul, Function.comp_apply, translation_apply,
      axisRotation_apply]
    rw [affine_apply_eq_linear_sub f y p₀, hlin,
      show f p₀ = p₀ + t • u by rw [← (isCentralAxisPoint_iff.mp hp₀_ca), displacement_apply]; abel]
    abel
  have hwA_u : ⟪wA, u⟫_ℝ = 0 := by
    rw [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, hu, ht]; simp
  have hwB_u : ⟪wB, u⟫_ℝ = 0 := by
    have htB : ⟪displacement f B, u⟫_ℝ = t := by
      rw [← ht]; exact displacement_inner_axis_const hu hlin B A
    rw [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, hu, htB]; simp
  have hplane_of_axis : ∀ (P : E3) (s : ℝ),
      ⟪(p₀ + s • u) - dispMidpoint f P, displacement f P - t • u⟫_ℝ = 0 := by
    intro P s
    rcases levy_midpoint_perp hu hf_screw P with ⟨h1, h2⟩
    set C := p₀ + ⟪P - p₀, u⟫_ℝ • u
    set C' := p₀ + ⟪f P - p₀, u⟫_ℝ • u
    set C_m := midpoint ℝ C C'
    have hr : C_m = p₀ + ((⟪P - p₀, u⟫_ℝ + ⟪f P - p₀, u⟫_ℝ) / 2) • u := by
      simp only [C_m, C, C', midpoint_eq_smul_add, invOf_eq_inv]; module
    have hwP_u : ⟪displacement f P - t • u, u⟫_ℝ = 0 := by
      have htP : ⟪displacement f P, u⟫_ℝ = t := by
        rw [← ht]; exact displacement_inner_axis_const hu hlin P A
      rw [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, hu, htP]; simp
    rw [show (p₀ + s • u) - dispMidpoint f P =
        (s - (⟪P - p₀, u⟫_ℝ + ⟪f P - p₀, u⟫_ℝ) / 2) • u - (dispMidpoint f P - C_m) by
        rw [hr]; module,
      inner_sub_left, inner_smul_left, real_inner_comm (displacement f P - t • u) u, hwP_u,
      mul_zero, zero_sub, inner_sub_right, inner_smul_right, h1, h2, mul_zero, sub_self, neg_zero]
  have hca_iff : ∀ y : E3, IsCentralAxisPoint f u t y ↔ ∃ s : ℝ, y = p₀ + s • u := by
    intro y
    rw [isCentralAxisPoint_iff, displacement_apply, hf_screw]
    simp only [AffineIsometryEquiv.coe_mul, Function.comp_apply, translation_apply,
      axisRotation_apply]
    have hiff : rotLinear u θ (y - p₀) + p₀ + t • u - y = t • u ↔
        rotLinear u θ (y - p₀) = y - p₀ := by
      rw [show rotLinear u θ (y - p₀) + p₀ + t • u - y =
          (rotLinear u θ (y - p₀) - (y - p₀)) + t • u by abel]
      exact ⟨fun h ↦ sub_eq_zero.mp (add_right_cancel (h.trans (zero_add (t • u)).symm)),
        fun h ↦ by rw [h, sub_self, zero_add]⟩
    rw [hiff, rotLinear_fix_iff hu hne_rot]
    exact ⟨fun ⟨s, hs⟩ ↦ ⟨s, by rw [← hs]; abel⟩, fun ⟨s, h⟩ ↦ ⟨s, by rw [h]; abel⟩⟩
  rw [hca_iff]
  constructor
  · rintro ⟨hXA, hXB⟩
    have hpA : ⟪p₀ - dispMidpoint f A, wA⟫_ℝ = 0 := by
      simpa only [zero_smul, add_zero] using hplane_of_axis A 0
    have hpB : ⟪p₀ - dispMidpoint f B, wB⟫_ℝ = 0 := by
      simpa only [zero_smul, add_zero] using hplane_of_axis B 0
    have hXpA : ⟪X - p₀, wA⟫_ℝ = 0 := by
      rw [show X - p₀ = (X - dispMidpoint f A) - (p₀ - dispMidpoint f A) by abel,
        inner_sub_left, hXA, hpA, sub_self]
    have hXpB : ⟪X - p₀, wB⟫_ℝ = 0 := by
      rw [show X - p₀ = (X - dispMidpoint f B) - (p₀ - dispMidpoint f B) by abel,
        inner_sub_left, hXB, hpB, sub_self]
    have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
    rcases exists_smul_of_perp_two (crossE_ne_zero_iff_linearIndependent.mpr hli) hu0
      (by rwa [real_inner_comm]) (by rwa [real_inner_comm]) hXpA hXpB with ⟨s, hs⟩
    exact ⟨s, by rw [← hs]; abel⟩
  · rintro ⟨s, rfl⟩; exact ⟨hplane_of_axis A s, hplane_of_axis B s⟩

/-! ### Section 6: Consequences (a)–(f) of the Fundamental Theorem -/

/-- Consequence (a): every point displacement projects to the absolute translation `t` along
the central-axis direction `u`. -/
theorem consequence_a_const_projection {f : E3 ≃ᵃⁱ[ℝ] E3} {p₀ u : E3} {θ t : ℝ} (hu : ‖u‖ = 1)
    (hf : f = translation (t • u) * axisRotation p₀ u θ) (x : E3) :
    ⟪displacement f x, u⟫_ℝ = t := by
  rw [displacement_apply, hf]
  simp only [AffineIsometryEquiv.coe_mul, Function.comp_apply, translation_apply,
    axisRotation_apply]
  rw [show rotLinear u θ (x - p₀) + p₀ + t • u - x =
      (rotLinear u θ (x - p₀) - (x - p₀)) + t • u by abel,
    inner_add_left, inner_sub_left, rotLinear_inner_axis hu θ, sub_self, zero_add,
    inner_smul_left, real_inner_self_eq_norm_sq, hu]
  simp

/-- Consequence (b): the sine of half the angular displacement of a nonzero direction `v`
under rotation by `φ` about unit axis `u` equals `|sin (φ / 2)| * sin χ`, where `χ` is the
angle between `v` and `u` (proved via Friedberg's spherical chord identity). -/
theorem consequence_b_line_angular_displacement {u v : E3} (hu : ‖u‖ = 1) (hv : v ≠ 0) (φ : ℝ) :
    Real.sin (InnerProductGeometry.angle v (rotLinear u φ v) / 2) =
      |Real.sin (φ / 2)| * Real.sin (InnerProductGeometry.angle v u) := by
  set v' : E3 := rotLinear u φ v
  set θ : ℝ := InnerProductGeometry.angle v v'
  set χ : ℝ := InnerProductGeometry.angle v u
  have hr : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hv'_norm : ‖v'‖ = ‖v‖ := (rotLinear u φ).norm_map v
  have hθ_sin_nn : 0 ≤ Real.sin (θ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi
      (by linarith [InnerProductGeometry.angle_nonneg v v'])
      (by linarith [InnerProductGeometry.angle_le_pi v v', Real.pi_pos])
  have hχ_sin_nn : 0 ≤ Real.sin χ := InnerProductGeometry.sin_angle_nonneg v u
  -- Great-circle chord: ‖v' - v‖ = 2 * ‖v‖ * sin (θ / 2)
  have hchord_great : ‖v' - v‖ = 2 * ‖v‖ * Real.sin (θ / 2) := by
    have hsq : ‖v' - v‖ ^ 2 = (2 * ‖v‖ * Real.sin (θ / 2)) ^ 2 := by
      have hinner : ⟪v', v⟫_ℝ = ‖v‖ ^ 2 * Real.cos θ := by
        rw [real_inner_comm, ← InnerProductGeometry.cos_angle_mul_norm_mul_norm v v', hv'_norm]
        ring
      rw [norm_sub_sq_real, hv'_norm, hinner]
      nlinarith [one_sub_cos_eq θ]
    nlinarith [norm_nonneg (v' - v), mul_nonneg (by positivity : 0 ≤ 2 * ‖v‖) hθ_sin_nn]
  -- Latitude circle radius: ρ = ‖v - ⟪v, u⟫ • u‖ = ‖v‖ * sin χ
  set v_perp : E3 := v - ⟪v, u⟫_ℝ • u
  have hrad : ‖v_perp‖ = ‖v‖ * Real.sin χ := by
    have hsq : ‖v_perp‖ ^ 2 = (‖v‖ * Real.sin χ) ^ 2 := by
      have hinner : ⟪v, u⟫_ℝ = ‖v‖ * Real.cos χ := by
        rw [← InnerProductGeometry.cos_angle_mul_norm_mul_norm v u, hu, mul_one]; ring
      have hpyth : ‖v_perp‖ ^ 2 = ‖v‖ ^ 2 - ⟪v, u⟫_ℝ ^ 2 := by
        rw [norm_sub_sq_real, inner_smul_right, norm_smul, hu, mul_one, Real.norm_eq_abs, sq_abs]
        ring
      rw [hpyth, hinner]
      nlinarith [Real.sin_sq_add_cos_sq χ]
    nlinarith [norm_nonneg v_perp, mul_nonneg (le_of_lt hr) hχ_sin_nn]
  -- Small-circle chord: ‖v' - v‖ = 2 * ‖v_perp‖ * |sin (φ / 2)|
  have hchord_small : ‖v' - v‖ = 2 * ‖v_perp‖ * |Real.sin (φ / 2)| := by
    have hsq : ‖v' - v‖ ^ 2 = (2 * ‖v_perp‖ * |Real.sin (φ / 2)|) ^ 2 := by
      rw [norm_rotLinear_sub_self_sq hu φ v, one_sub_cos_eq φ]
      nlinarith [sq_abs (Real.sin (φ / 2))]
    nlinarith [norm_nonneg (v' - v),
      mul_nonneg (by positivity : 0 ≤ 2 * ‖v_perp‖) (abs_nonneg (Real.sin (φ / 2)))]
  have hcmp : 2 * ‖v‖ * Real.sin (θ / 2) = 2 * ‖v‖ * (|Real.sin (φ / 2)| * Real.sin χ) := by
    rw [← hchord_great, hchord_small, hrad]; ring
  exact mul_left_cancel₀ (by positivity : (2 : ℝ) * ‖v‖ ≠ 0) hcmp

/-- Consequence (b) in the unsigned range `0 ≤ φ ≤ 2π`:
`sin (θ / 2) = sin (φ / 2) * sin χ`. -/
theorem consequence_b_line_angular_displacement_of_nonneg {u v : E3} (hu : ‖u‖ = 1) (hv : v ≠ 0)
    {φ : ℝ} (hφ0 : 0 ≤ φ) (hφ2pi : φ ≤ 2 * Real.pi) :
    Real.sin (InnerProductGeometry.angle v (rotLinear u φ v) / 2) =
      Real.sin (φ / 2) * Real.sin (InnerProductGeometry.angle v u) := by
  rw [consequence_b_line_angular_displacement hu hv φ,
    abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))]

/-- Consequence (c): lines parallel to the axis undergo zero angular displacement, while lines
normal to the axis undergo angular displacement equal to `φ` (for `0 ≤ φ ≤ π`). -/
theorem consequence_c_parallel_and_normal_lines {u : E3} (hu : ‖u‖ = 1) (φ : ℝ) :
    (∀ c : ℝ, c ≠ 0 →
      InnerProductGeometry.angle (c • u) (rotLinear u φ (c • u)) = 0) ∧
    (∀ v : E3, v ≠ 0 → ⟪v, u⟫_ℝ = 0 → 0 ≤ φ → φ ≤ Real.pi →
      InnerProductGeometry.angle v (rotLinear u φ v) = φ) := by
  constructor
  · intro c hc
    rw [map_smul, rotLinear_self hu φ]
    exact InnerProductGeometry.angle_self (smul_ne_zero hc (norm_ne_zero_iff.mp (by rw [hu]; simp)))
  · intro v hv hperp hφ0 hφpi
    have hinner : ⟪v, rotLinear u φ v⟫_ℝ = Real.cos φ * (‖v‖ * ‖v‖) := by
      rw [rotLinear_apply hu φ v, real_inner_comm v u, hperp, mul_zero, zero_smul, add_zero,
        inner_add_right, inner_smul_right, inner_smul_right, inner_crossE_self, mul_zero, add_zero,
        real_inner_self_eq_norm_sq, sq]
    rw [InnerProductGeometry.angle, (rotLinear u φ).norm_map v, hinner,
      mul_div_cancel_right₀ _ (mul_ne_zero (norm_ne_zero_iff.mpr hv) (norm_ne_zero_iff.mpr hv)),
      Real.arccos_cos hφ0 hφpi]

/-- Consequence (d): every plane normal to the central axis is transported into a parallel
plane shifted by the absolute translation `t`. -/
theorem consequence_d_normal_plane_translation {f : E3 ≃ᵃⁱ[ℝ] E3} {p₀ u : E3} {θ t : ℝ}
    (hu : ‖u‖ = 1) (hf : f = translation (t • u) * axisRotation p₀ u θ) (c : ℝ) (x : E3) :
    ⟪x, u⟫_ℝ = c ↔ ⟪f x, u⟫_ℝ = c + t := by
  have h := consequence_a_const_projection hu hf x
  rw [displacement_apply, inner_sub_left] at h
  exact ⟨fun hx ↦ by linarith, fun hfx ↦ by linarith⟩

/-- Consequence (e): along the line joining `A` and `f A`, the squared transverse distance to
the central axis (and indeed the squared Euclidean distance to every point on the central axis)
is minimized at the chord midpoint `dispMidpoint f A`. -/
theorem consequence_e_midpoint_closest_to_central_axis {f : E3 ≃ᵃⁱ[ℝ] E3} {p₀ u : E3} {θ t : ℝ}
    (hu : ‖u‖ = 1) (hf : f = translation (t • u) * axisRotation p₀ u θ) (A : E3) (s : ℝ) :
    let perp : E3 → E3 := fun P ↦ (P - p₀) - ⟪P - p₀, u⟫_ℝ • u
    let P_line : E3 := dispMidpoint f A + s • displacement f A
    ‖perp P_line‖ ^ 2 = ‖perp (dispMidpoint f A)‖ ^ 2 +
      s ^ 2 * ‖displacement f A - t • u‖ ^ 2 ∧
    ‖perp (dispMidpoint f A)‖ ^ 2 ≤ ‖perp P_line‖ ^ 2 ∧
    ∀ r : ℝ, ‖perp (dispMidpoint f A)‖ ^ 2 ≤ ‖P_line - (p₀ + r • u)‖ ^ 2 := by
  intro perp P_line
  rcases levy_midpoint_perp hu hf A with ⟨hperp_d, hperp_u⟩
  set C := p₀ + ⟪A - p₀, u⟫_ℝ • u
  set C' := p₀ + ⟪f A - p₀, u⟫_ℝ • u
  set C_m := midpoint ℝ C C'
  have hAm_proj : C_m = p₀ + ⟪dispMidpoint f A - p₀, u⟫_ℝ • u := by
    have hinner : ⟪dispMidpoint f A - p₀, u⟫_ℝ = (⟪A - p₀, u⟫_ℝ + ⟪f A - p₀, u⟫_ℝ) / 2 := by
      rw [show dispMidpoint f A - p₀ = (1 / 2 : ℝ) • ((A - p₀) + (f A - p₀)) by
        rw [dispMidpoint_def, midpoint_eq_smul_add, invOf_eq_inv]; module,
        inner_smul_left, inner_add_left]
      simp only [RCLike.conj_to_real]; ring
    rw [hinner]; simp only [C_m, C, C', midpoint_eq_smul_add, invOf_eq_inv]; module
  have hperp_Am : perp (dispMidpoint f A) = dispMidpoint f A - C_m := by
    simp only [perp, hAm_proj]; abel
  have hdisp_u : ⟪displacement f A, u⟫_ℝ = t := consequence_a_const_projection hu hf A
  have hperp_P : perp P_line = perp (dispMidpoint f A) + s • (displacement f A - t • u) := by
    have h1 : ⟪P_line - p₀, u⟫_ℝ = ⟪dispMidpoint f A - p₀, u⟫_ℝ + s * t := by
      rw [show P_line - p₀ = (dispMidpoint f A - p₀) + s • displacement f A by simp [P_line]; abel,
        inner_add_left, inner_smul_left, hdisp_u]; simp
    simp only [perp, P_line, h1]; module
  have horth_Am_w : ⟪perp (dispMidpoint f A), displacement f A - t • u⟫_ℝ = 0 := by
    rw [hperp_Am, inner_sub_right, inner_smul_right, hperp_d, hperp_u, mul_zero, sub_self]
  have hpyth : ‖perp P_line‖ ^ 2 =
      ‖perp (dispMidpoint f A)‖ ^ 2 + s ^ 2 * ‖displacement f A - t • u‖ ^ 2 := by
    rw [hperp_P, norm_add_sq_real, inner_smul_right, horth_Am_w, mul_zero, mul_zero, add_zero,
      norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  refine ⟨hpyth, by nlinarith [sq_nonneg s, sq_nonneg ‖displacement f A - t • u‖], fun r ↦ ?_⟩
  have horth_u : ⟪perp P_line, (⟪P_line - p₀, u⟫_ℝ - r) • u⟫_ℝ = 0 := by
    rw [inner_smul_right]
    have h0 : ⟪perp P_line, u⟫_ℝ = 0 := by
      simp only [perp, inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, hu]; simp
    rw [h0, mul_zero]
  rw [show P_line - (p₀ + r • u) = perp P_line + (⟪P_line - p₀, u⟫_ℝ - r) • u by
      simp only [perp]; module,
    norm_add_sq_real, horth_u, mul_zero, add_zero, hpyth]
  nlinarith [sq_nonneg s, sq_nonneg ‖displacement f A - t • u‖,
    sq_nonneg ‖(⟪P_line - p₀, u⟫_ℝ - r) • u‖]

/-- Consequence (f): for any proper rigid motion and any plane `Π = {x | ⟪n, x⟫ = c}`
(`‖n‖ = 1`), there is a midpoint plane `Π_m = {y | ⟪n_m, y⟫ = c_m}` (`‖n_m‖ = 1`) containing all
midpoints `dispMidpoint f x` for `x ∈ Π`, all midpoints of exterior points with their symmetric
correspondants, making equal angles with `Π` and `f(Π)`, and making equal (up to sign) angles with
corresponding in-plane and symmetrically inclined directions. -/
theorem consequence_f_midpoint_plane {f : E3 ≃ᵃⁱ[ℝ] E3} (hf : IsProperRigidMotion f)
    {n : E3} (hn : ‖n‖ = 1) (c : ℝ) :
    ∃ (n_m : E3) (c_m : ℝ), ‖n_m‖ = 1 ∧
      c_m = c * ⟪n_m, n⟫_ℝ + ⟪n_m, f 0⟫_ℝ / 2 ∧
      (∀ x : E3, ⟪n, x⟫_ℝ = c → ⟪n_m, dispMidpoint f x⟫_ℝ = c_m) ∧
      ⟪n_m, f.linearIsometryEquiv n⟫_ℝ = ⟪n_m, n⟫_ℝ ∧
      (∀ P : E3,
        let P_sym := P - (2 * (⟪n, P⟫_ℝ - c)) • n
        ⟪n_m, midpoint ℝ P (f P_sym)⟫_ℝ = c_m) ∧
      (∀ v : E3, ⟪n, v⟫_ℝ = 0 →
        |⟪n_m, f.linearIsometryEquiv v⟫_ℝ| = |⟪n_m, v⟫_ℝ|) ∧
      (∀ w : E3,
        let w_sym := w - (2 * ⟪n, w⟫_ℝ) • n
        |⟪n_m, f.linearIsometryEquiv w_sym⟫_ℝ| = |⟪n_m, w⟫_ℝ|) := by
  set L : E3 ≃ₗᵢ[ℝ] E3 := f.linearIsometryEquiv
  have hdet : LinearMap.det L.toLinearMap = 1 := by
    simpa [L, isProperRigidMotion_iff, AffineIsometryEquiv.linear_eq_linear_isometry] using hf
  have hSO := (linearToMatrix_mem_specialOrthogonalGroup_iff L).mpr hdet
  rcases Matrix.exists_exp_crossProductMatrix_eq_of_mem_specialOrthogonalGroup hSO with
    ⟨u₀, θ, hu₀, _, _, hexp⟩
  set u : E3 := toE3 u₀
  have hu : ‖u‖ = 1 := norm_eq_one_iff_dotProduct_self.mpr hu₀
  have hL : L = rotLinear u θ := by
    apply LinearIsometryEquiv.ext; intro x; apply ofE3.injective
    rw [ofE3_linear_apply, rotLinear_def, ofE3_matrixToLinear, rotMatrix_def, ofE3_toE3, hexp]
  have hLsymm : ∀ x : E3, L.symm x = rotLinear u (-θ) x := fun x ↦ by
    apply L.injective
    rw [L.apply_symm_apply, hL, ← LinearIsometryEquiv.trans_apply, ← rotLinear_add,
      add_neg_cancel, rotLinear_zero]; rfl
  have hexists_nm : ∃ n_m : E3, ‖n_m‖ = 1 ∧ n_m + L.symm n_m = (2 * ⟪n_m, n⟫_ℝ) • n := by
    set n₀ : E3 := Real.cos (θ / 2) • n + Real.sin (θ / 2) • crossE u n
    have hn₀_inner : ⟪n₀, n⟫_ℝ = Real.cos (θ / 2) := by
      simp only [n₀, inner_add_left, inner_smul_left, RCLike.conj_to_real,
        real_inner_self_eq_norm_sq, hn, one_pow, mul_one, inner_crossE_right, mul_zero, add_zero]
    have hLsymm_n₀ : L.symm n₀ = Real.cos (θ / 2) • n - Real.sin (θ / 2) • crossE u n := by
      have h1 : rotLinear u (-θ) n =
          Real.cos θ • n - Real.sin θ • crossE u n + ((1 - Real.cos θ) * ⟪u, n⟫_ℝ) • u := by
        rw [rotLinear_apply hu (-θ) n, Real.cos_neg, Real.sin_neg, neg_smul, ← sub_eq_add_neg]
      have h2 : rotLinear u (-θ) (crossE u n) =
          Real.cos θ • crossE u n - Real.sin θ • (⟪u, n⟫_ℝ • u - n) := by
        rw [rotLinear_apply hu (-θ) (crossE u n), Real.cos_neg, Real.sin_neg, neg_smul,
          inner_self_crossE, mul_zero, zero_smul, add_zero, ← sub_eq_add_neg, crossE_crossE,
          real_inner_self_eq_norm_sq, hu, one_pow, one_smul]
      have hcos_id : Real.cos (θ / 2) * Real.cos θ + Real.sin (θ / 2) * Real.sin θ =
          Real.cos (θ / 2) := by
        have h := Real.cos_sub θ (θ / 2); rw [show θ - θ / 2 = θ / 2 by ring] at h; linarith
      have hsin_id : Real.sin (θ / 2) * Real.cos θ - Real.cos (θ / 2) * Real.sin θ =
          -Real.sin (θ / 2) := by
        have h := Real.sin_sub (θ / 2) θ
        rw [show θ / 2 - θ = -(θ / 2) by ring, Real.sin_neg] at h; linarith
      have hu_id : Real.cos (θ / 2) * ((1 - Real.cos θ) * ⟪u, n⟫_ℝ) -
          Real.sin (θ / 2) * (Real.sin θ * ⟪u, n⟫_ℝ) = 0 := by
        linear_combination -⟪u, n⟫_ℝ * hcos_id
      rw [hLsymm, map_add, map_smul, map_smul, h1, h2]
      calc
        Real.cos (θ / 2) • (Real.cos θ • n - Real.sin θ • crossE u n +
              ((1 - Real.cos θ) * ⟪u, n⟫_ℝ) • u) +
            Real.sin (θ / 2) • (Real.cos θ • crossE u n - Real.sin θ • (⟪u, n⟫_ℝ • u - n)) =
            (Real.cos (θ / 2) * Real.cos θ + Real.sin (θ / 2) * Real.sin θ) • n +
            (Real.sin (θ / 2) * Real.cos θ - Real.cos (θ / 2) * Real.sin θ) • crossE u n +
            (Real.cos (θ / 2) * ((1 - Real.cos θ) * ⟪u, n⟫_ℝ) -
              Real.sin (θ / 2) * (Real.sin θ * ⟪u, n⟫_ℝ)) • u := by module
        _ = Real.cos (θ / 2) • n - Real.sin (θ / 2) • crossE u n := by
            rw [hcos_id, hsin_id, hu_id, zero_smul, add_zero, neg_smul, ← sub_eq_add_neg]
    have hsum_n₀ : n₀ + L.symm n₀ = (2 * ⟪n₀, n⟫_ℝ) • n := by
      rw [hLsymm_n₀, hn₀_inner]; simp only [n₀]; module
    by_cases hn₀ : n₀ = 0
    · have hcos0 : Real.cos (θ / 2) = 0 := by rw [← hn₀_inner, hn₀, inner_zero_left]
      have hsin_ne : Real.sin (θ / 2) ≠ 0 := by
        intro hs; have := Real.sin_sq_add_cos_sq (θ / 2); rw [hs, hcos0] at this; norm_num at this
      have hcross0 : crossE u n = 0 :=
        (smul_eq_zero.mp (by simpa [n₀, hcos0] using hn₀)).resolve_left hsin_ne
      have hcos_θ : Real.cos θ = -1 := by
        have h := Real.cos_two_mul (θ / 2); rw [show 2 * (θ / 2) = θ by ring, hcos0] at h; linarith
      have hsin_θ : Real.sin θ = 0 := by
        have h := Real.sin_two_mul (θ / 2); rw [show 2 * (θ / 2) = θ by ring, hcos0] at h; linarith
      have hun_eq : ⟪u, n⟫_ℝ • u = n := by
        have hsq := norm_crossE_sq u n
        rw [hcross0, norm_zero, zero_pow two_ne_zero, hu, hn] at hsq
        have hdiff : ‖n - ⟪u, n⟫_ℝ • u‖ ^ 2 = 0 := by
          rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, hu, mul_one,
            sq_abs, hn, real_inner_comm u n]; nlinarith
        exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff))).symm
      refine ⟨n, hn, ?_⟩
      rw [hLsymm, rotLinear_apply hu (-θ) n, Real.cos_neg, Real.sin_neg, hcos_θ, hsin_θ,
        real_inner_self_eq_norm_sq, hn, one_pow, mul_one]
      have h2u : ((1 - (-1 : ℝ)) * ⟪u, n⟫_ℝ) • u = (2 : ℝ) • n := by
        rw [show (1 - (-1 : ℝ)) * ⟪u, n⟫_ℝ = 2 * ⟪u, n⟫_ℝ by ring, mul_smul, hun_eq]
      rw [h2u]; module
    · refine ⟨‖n₀‖⁻¹ • n₀, ?_, ?_⟩
      · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (norm_pos_iff.mpr hn₀),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn₀)]
      · rw [map_smul, ← smul_add, hsum_n₀, inner_smul_left, RCLike.conj_to_real, smul_smul]
        congr 1; ring
  rcases hexists_nm with ⟨n_m, hnm_norm, hsum_nm⟩
  set c_m : ℝ := c * ⟪n_m, n⟫_ℝ + ⟪n_m, f 0⟫_ℝ / 2
  have hcomb : ∀ y : E3, ⟪n_m, y⟫_ℝ + ⟪n_m, L y⟫_ℝ = 2 * ⟪n_m, n⟫_ℝ * ⟪n, y⟫_ℝ := fun y ↦ by
    rw [← L.symm.inner_map_map n_m (L y), L.symm_apply_apply, ← inner_add_left, hsum_nm,
      inner_smul_left, RCLike.conj_to_real]
  have hangle : ⟪n_m, L n⟫_ℝ = ⟪n_m, n⟫_ℝ := by
    have h := hcomb n; rw [real_inner_self_eq_norm_sq, hn, one_pow, mul_one] at h; linarith
  have hfx : ∀ y : E3, f y = L y + f 0 := fun y ↦ by
    simpa [L] using affine_apply_eq_linear_sub f y 0
  refine ⟨n_m, c_m, hnm_norm, rfl, ?_, hangle, ?_, ?_, ?_⟩
  · intro x hx
    have h := hcomb x; rw [hx] at h
    rw [dispMidpoint_def, midpoint_eq_smul_add, invOf_eq_inv, inner_smul_right, hfx x,
      inner_add_right, inner_add_right]
    simp only [c_m]; linarith
  · intro P; dsimp only
    have h := hcomb P
    rw [midpoint_eq_smul_add, invOf_eq_inv, inner_smul_right, hfx, map_sub, map_smul,
      inner_add_right, inner_add_right, inner_sub_right, inner_smul_right, hangle]
    simp only [c_m]; linarith
  · intro v hv
    have h := hcomb v; rw [hv, mul_zero] at h
    have hneg : ⟪n_m, L v⟫_ℝ = -⟪n_m, v⟫_ℝ := by linarith
    rw [hneg, abs_neg]
  · intro w; dsimp only
    have hneg : ⟪n_m, L (w - (2 * ⟪n, w⟫_ℝ) • n)⟫_ℝ = -⟪n_m, w⟫_ℝ := by
      rw [map_sub, map_smul, inner_sub_right, inner_smul_right, hangle]; linarith [hcomb w]
    rw [hneg, abs_neg]

end Papers.arxiv_2211_07787
