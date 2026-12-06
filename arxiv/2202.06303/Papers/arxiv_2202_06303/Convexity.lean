module

/- Source paper attribution (adapted work):
   Adapted from: Shaofeng Lu, Minling Feng, and Kunpeng Wu, "On the Exactness of an
   Energy-efficient Train Control model based on Convex Optimization", arXiv:2202.06303 (v1),
   https://arxiv.org/abs/2202.06303. Copyright (c) 2022 Shaofeng Lu, Minling Feng, Kunpeng Wu;
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (CC BY 4.0
   Section 5). Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original authors is implied.
-/

public import PaperLib.Optimization.Conic.SecondOrderCone
public import Mathlib.Analysis.Calculus.FDeriv.Basic

import Mathlib.Analysis.Calculus.FDeriv.Pow
import TauCeti.Analysis.Convex.Strong

/-!
# Second-Order Conic and First-Order Quadratic Convexity Analysis

Formalization of Subsection 2.3 of Shaofeng Lu, Minling Feng, and Kunpeng Wu, *On the Exactness of
an Energy-efficient Train Control model based on Convex Optimization* (`arXiv:2202.06303v1`):

1. **Second-order conic program (SOCP) transformation of the reciprocal speed constraint**
   (Equations (18)–(20)): coordinate functions `Papers.arxiv_2202_06303.socpX`,
   `Papers.arxiv_2202_06303.socpY`, and `Papers.arxiv_2202_06303.socpZ`, the bundled affine lift
   `Papers.arxiv_2202_06303.socpAffineLift` into `WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))`, the
   step-by-step algebraic equivalence chain between `1 / v ≤ α`, `1 ≤ α * v`,
   `2 ^ 2 + (α - v) ^ 2 ≤ α ^ 2 + v ^ 2 + 2 * α * v`, `√(2 ^ 2 + (α - v) ^ 2) ≤ α + v`, and
   membership in `ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))`, convexity of the
   hyperbolic constraint sets via affine pullback of `ProperCone.secondOrderCone`, and concrete
   boundary, interior, exterior, and negative-orthant benchmarks.
2. **First-order convexity analysis of the quadratic speed-squared relaxation**
   (Equations (21)–(23)): the quadratic relaxation function `Papers.arxiv_2202_06303.quadRelaxFun`
   and its Euclidean gradient `Papers.arxiv_2202_06303.quadRelaxGrad` on
   `EuclideanSpace ℝ (Fin 2)`, Fréchet differentiability via `innerSL`, the exact Bregman square
   identity `(y 0 - x 0) ^ 2`, general first-order characterizations of `ConvexOn` on real normed
   and inner product spaces, convexity of the nonnegative quadrant and of `quadRelaxFun`, and
   convexity of the parabolic epigraph sets `{p : ℝ × ℝ | p.1 ^ 2 ≤ p.2}` and
   `{p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 ^ 2 ≤ p.2}` alongside concrete strict-convexity and
   epigraph benchmarks.

## Main declarations

All declarations reside in `namespace Papers.arxiv_2202_06303`:
- SOCP coordinates and affine lift: `Papers.arxiv_2202_06303.socpX`,
  `Papers.arxiv_2202_06303.socpX_def`, `Papers.arxiv_2202_06303.socpY`,
  `Papers.arxiv_2202_06303.socpY_def`, `Papers.arxiv_2202_06303.socpY_apply`,
  `Papers.arxiv_2202_06303.socpZ`, `Papers.arxiv_2202_06303.socpZ_def`,
  `Papers.arxiv_2202_06303.socpZ_apply`, `Papers.arxiv_2202_06303.socpAffineLift`,
  `Papers.arxiv_2202_06303.socpAffineLift_def`, `Papers.arxiv_2202_06303.socpAffineLift_mk_def`,
  `Papers.arxiv_2202_06303.socpAffineLift_fst`, `Papers.arxiv_2202_06303.socpAffineLift_snd`,
  `Papers.arxiv_2202_06303.norm_socpAffineLift_snd`.
- SOCP equivalences, hyperbolic convexity, and benchmarks:
  `Papers.arxiv_2202_06303.inv_le_iff_one_le_mul`,
  `Papers.arxiv_2202_06303.one_le_mul_iff_sq_sum_le`,
  `Papers.arxiv_2202_06303.one_le_mul_iff_sqrt_le_add`, `Papers.arxiv_2202_06303.socp_ineq_iff`,
  `Papers.arxiv_2202_06303.mem_secondOrderCone_socpAffineLift_iff`,
  `Papers.arxiv_2202_06303.pos_and_inv_le_iff_mem_secondOrderCone`,
  `Papers.arxiv_2202_06303.inv_le_iff_mem_secondOrderCone`,
  `Papers.arxiv_2202_06303.convex_hyperbolicProductSet`,
  `Papers.arxiv_2202_06303.convex_posHyperbolicEpigraph`,
  `Papers.arxiv_2202_06303.mem_secondOrderCone_socpAffineLift_boundary`,
  `Papers.arxiv_2202_06303.not_mem_interior_secondOrderCone_socpAffineLift_boundary`,
  `Papers.arxiv_2202_06303.mem_interior_secondOrderCone_socpAffineLift_interior`,
  `Papers.arxiv_2202_06303.not_mem_secondOrderCone_socpAffineLift_exterior`,
  `Papers.arxiv_2202_06303.not_mem_secondOrderCone_socpAffineLift_neg_pair`.
- Quadratic relaxation, gradient calculus, and first-order convexity:
  `Papers.arxiv_2202_06303.quadRelaxFun`, `Papers.arxiv_2202_06303.quadRelaxFun_def`,
  `Papers.arxiv_2202_06303.quadRelaxFun_apply`, `Papers.arxiv_2202_06303.quadRelaxGrad`,
  `Papers.arxiv_2202_06303.quadRelaxGrad_def`, `Papers.arxiv_2202_06303.quadRelaxGrad_apply`,
  `Papers.arxiv_2202_06303.quadRelaxGrad_zero`, `Papers.arxiv_2202_06303.quadRelaxGrad_one`,
  `Papers.arxiv_2202_06303.hasFDerivAt_quadRelaxFun`,
  `Papers.arxiv_2202_06303.differentiable_quadRelaxFun`,
  `Papers.arxiv_2202_06303.fderiv_quadRelaxFun_apply`,
  `Papers.arxiv_2202_06303.quadRelaxFun_bregman_eq_sq`,
  `Papers.arxiv_2202_06303.quadRelaxFun_first_order_le`,
  `Papers.arxiv_2202_06303.convexOn_iff_first_order_of_hasFDerivWithinAt`,
  `Papers.arxiv_2202_06303.convexOn_iff_first_order_of_differentiableAt`,
  `Papers.arxiv_2202_06303.convexOn_iff_first_order_of_differentiable`,
  `Papers.arxiv_2202_06303.convexOn_iff_first_order_grad`,
  `Papers.arxiv_2202_06303.convex_nonnegQuadrant2`,
  `Papers.arxiv_2202_06303.convexOn_quadRelaxFun_univ`,
  `Papers.arxiv_2202_06303.convexOn_quadRelaxFun_nonnegQuadrant`,
  `Papers.arxiv_2202_06303.convex_sqLeEpigraph`,
  `Papers.arxiv_2202_06303.convex_nonnegSqLeEpigraph`,
  `Papers.arxiv_2202_06303.not_strictConvexOn_quadRelaxFun_nonnegQuadrant`,
  `Papers.arxiv_2202_06303.sqLeEpigraph_benchmarks`.

## Source correspondence

Anchored to `arXiv:2202.06303v1` (Subsection 2.3):
- Equation (18): `Papers.arxiv_2202_06303.inv_le_iff_one_le_mul`,
  `Papers.arxiv_2202_06303.one_le_mul_iff_sq_sum_le`,
  `Papers.arxiv_2202_06303.one_le_mul_iff_sqrt_le_add`.
- Equation (19): `Papers.arxiv_2202_06303.socpX`, `Papers.arxiv_2202_06303.socpY`,
  `Papers.arxiv_2202_06303.socpZ`, `Papers.arxiv_2202_06303.socpAffineLift`,
  `Papers.arxiv_2202_06303.norm_socpAffineLift_snd`.
- Equation (20) and SOCP pullback convexity: `Papers.arxiv_2202_06303.socp_ineq_iff`,
  `Papers.arxiv_2202_06303.mem_secondOrderCone_socpAffineLift_iff`,
  `Papers.arxiv_2202_06303.pos_and_inv_le_iff_mem_secondOrderCone`,
  `Papers.arxiv_2202_06303.inv_le_iff_mem_secondOrderCone`,
  `Papers.arxiv_2202_06303.convex_hyperbolicProductSet`,
  `Papers.arxiv_2202_06303.convex_posHyperbolicEpigraph`.
- Equation (21): `Papers.arxiv_2202_06303.quadRelaxFun`, `Papers.arxiv_2202_06303.quadRelaxGrad`,
  `Papers.arxiv_2202_06303.hasFDerivAt_quadRelaxFun`,
  `Papers.arxiv_2202_06303.differentiable_quadRelaxFun`,
  `Papers.arxiv_2202_06303.fderiv_quadRelaxFun_apply`.
- Equations (22)–(23) and algebraic convexity deduction:
  `Papers.arxiv_2202_06303.convexOn_iff_first_order_of_hasFDerivWithinAt`,
  `Papers.arxiv_2202_06303.convexOn_iff_first_order_of_differentiableAt`,
  `Papers.arxiv_2202_06303.convexOn_iff_first_order_of_differentiable`,
  `Papers.arxiv_2202_06303.convexOn_iff_first_order_grad`,
  `Papers.arxiv_2202_06303.convex_nonnegQuadrant2`,
  `Papers.arxiv_2202_06303.quadRelaxFun_bregman_eq_sq`,
  `Papers.arxiv_2202_06303.quadRelaxFun_first_order_le`,
  `Papers.arxiv_2202_06303.convexOn_quadRelaxFun_univ`,
  `Papers.arxiv_2202_06303.convexOn_quadRelaxFun_nonnegQuadrant`,
  `Papers.arxiv_2202_06303.convex_sqLeEpigraph`,
  `Papers.arxiv_2202_06303.convex_nonnegSqLeEpigraph`.
-/

public section

open scoped InnerProductSpace

namespace Papers.arxiv_2202_06303

/-! ### 1. Second-Order Conic Program (SOCP) Transformation -/

/-- Constant first spatial coordinate `x = 2` in the second-order cone reformulation of the
reciprocal speed constraint `1 / v ≤ α`. -/
noncomputable def socpX : ℝ := 2

/-- Definitional value `socpX = 2`. -/
lemma socpX_def : socpX = 2 := by rfl

/-- Second spatial coordinate `y(v, α) = α - v` in the second-order cone reformulation of
`1 / v ≤ α`. -/
noncomputable def socpY (v α : ℝ) : ℝ := α - v

/-- Definitional function equality for `Papers.arxiv_2202_06303.socpY`. -/
lemma socpY_def : socpY = fun v α ↦ α - v := by rfl

/-- Evaluation formula `socpY v α = α - v`. -/
@[simp, grind =] lemma socpY_apply (v α : ℝ) : socpY v α = α - v := by rfl

/-- Scalar epigraph coordinate `z(v, α) = α + v` in the second-order cone reformulation of
`1 / v ≤ α`. -/
noncomputable def socpZ (v α : ℝ) : ℝ := α + v

/-- Definitional function equality for `Papers.arxiv_2202_06303.socpZ`. -/
lemma socpZ_def : socpZ = fun v α ↦ α + v := by rfl

/-- Evaluation formula `socpZ v α = α + v`. -/
@[simp, grind =] lemma socpZ_apply (v α : ℝ) : socpZ v α = α + v := by rfl

private lemma prodLp2_ext {x y : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))}
    (h₁ : x.fst = y.fst) (h₂ : x.snd = y.snd) : x = y :=
  (WithLp.equiv 2 (ℝ × EuclideanSpace ℝ (Fin 2))).injective (Prod.ext h₁ h₂)

private lemma euclid2_ext {x y : EuclideanSpace ℝ (Fin 2)}
    (h₀ : x 0 = y 0) (h₁ : x 1 = y 1) : x = y := by
  ext i
  fin_cases i
  · exact h₀
  · exact h₁

/-- Bundled real affine map sending `(v, α) : ℝ × ℝ` to the Lorentz vector
`(α + v, !₂[2, α - v])` in `WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))`. -/
noncomputable def socpAffineLift :
    (ℝ × ℝ) →ᵃ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) where
  toFun p := WithLp.toLp 2 (p.2 + p.1, !₂[2, p.2 - p.1])
  linear :=
    { toFun d := WithLp.toLp 2 (d.2 + d.1, !₂[0, d.2 - d.1])
      map_add' d₁ d₂ := by
        refine prodLp2_ext ?_ (euclid2_ext ?_ ?_)
        · simp only [Prod.snd_add, Prod.fst_add, WithLp.toLp_fst, WithLp.add_fst]
          ring
        · simp [WithLp.toLp_snd]
        · simp only [Prod.snd_add, Prod.fst_add, WithLp.toLp_snd, WithLp.add_snd, PiLp.add_apply,
            PiLp.toLp_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
          ring
      map_smul' c d := by
        refine prodLp2_ext ?_ (euclid2_ext ?_ ?_)
        · simp only [Prod.smul_snd, Prod.smul_fst, smul_eq_mul, WithLp.toLp_fst, RingHom.id_apply,
            WithLp.smul_fst]
          ring
        · simp [WithLp.toLp_snd]
        · simp only [Prod.smul_snd, Prod.smul_fst, smul_eq_mul, WithLp.toLp_snd, RingHom.id_apply,
            WithLp.smul_snd, PiLp.smul_apply, PiLp.toLp_apply, Matrix.cons_val_one,
            Matrix.cons_val_zero]
          ring }
  map_vadd' p d := by
    refine prodLp2_ext ?_ (euclid2_ext ?_ ?_)
    · simp only [vadd_eq_add, Prod.snd_add, Prod.fst_add, WithLp.toLp_fst, LinearMap.coe_mk,
        AddHom.coe_mk, WithLp.add_fst]
      ring
    · simp [vadd_eq_add, WithLp.toLp_snd]
    · simp only [vadd_eq_add, Prod.snd_add, Prod.fst_add, WithLp.toLp_snd, LinearMap.coe_mk,
        AddHom.coe_mk, WithLp.add_snd, PiLp.add_apply, PiLp.toLp_apply, Matrix.cons_val_one,
        Matrix.cons_val_zero]
      ring

/-- Definitional formula for `Papers.arxiv_2202_06303.socpAffineLift` on arbitrary pairs `p : ℝ ×
ℝ`. -/
lemma socpAffineLift_def (p : ℝ × ℝ) :
    socpAffineLift p = WithLp.toLp 2 (p.2 + p.1, !₂[2, p.2 - p.1]) := by rfl

/-- Definitional formula for `Papers.arxiv_2202_06303.socpAffineLift` on explicit pairs `(v, α)`.
-/
lemma socpAffineLift_mk_def (v α : ℝ) :
    socpAffineLift (v, α) = WithLp.toLp 2 (α + v, !₂[2, α - v]) := by rfl

/-- Scalar coordinate of `Papers.arxiv_2202_06303.socpAffineLift p`. -/
@[simp, grind =] lemma socpAffineLift_fst (p : ℝ × ℝ) :
    (socpAffineLift p).fst = p.2 + p.1 := by rfl

/-- Spatial `EuclideanSpace ℝ (Fin 2)` coordinate of `Papers.arxiv_2202_06303.socpAffineLift p`.
-/
@[simp, grind =] lemma socpAffineLift_snd (p : ℝ × ℝ) :
    (socpAffineLift p).snd = !₂[2, p.2 - p.1] := by rfl

/-- Euclidean norm of the spatial component `(socpAffineLift (v, α)).snd`. -/
theorem norm_socpAffineLift_snd (v α : ℝ) :
    ‖(socpAffineLift (v, α)).snd‖ = √(2 ^ 2 + (α - v) ^ 2) := by
  rw [socpAffineLift_snd, PiLp.norm_eq_of_L2, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

/-- For strictly positive speed `0 < v`, the reciprocal bound `1 / v ≤ α` is equivalent to the
bilinear product bound `1 ≤ α * v`. -/
theorem inv_le_iff_one_le_mul {v α : ℝ} (hv : 0 < v) :
    1 / v ≤ α ↔ 1 ≤ α * v := by
  rw [one_div, inv_le_iff_one_le_mul₀ hv]

/-- Algebraic sum-of-squares reformulation `1 ≤ α * v ↔ 2 ^ 2 + (α - v) ^ 2 ≤ α ^ 2 + v ^ 2 +
2 * α * v` valid for all real `v` and `α`. -/
theorem one_le_mul_iff_sq_sum_le {v α : ℝ} :
    1 ≤ α * v ↔ 2 ^ 2 + (α - v) ^ 2 ≤ α ^ 2 + v ^ 2 + 2 * α * v := by
  constructor <;> intro h <;> linarith

/-- Under `0 ≤ v` and `0 ≤ α`, the product inequality `1 ≤ α * v` is equivalent to the square-root
inequality `√(2 ^ 2 + (α - v) ^ 2) ≤ α + v`. -/
theorem one_le_mul_iff_sqrt_le_add {v α : ℝ} (hv : 0 ≤ v) (hα : 0 ≤ α) :
    1 ≤ α * v ↔ √(2 ^ 2 + (α - v) ^ 2) ≤ α + v := by
  have hsum_nonneg : 0 ≤ α + v := add_nonneg hα hv
  rw [Real.sqrt_le_left hsum_nonneg, one_le_mul_iff_sq_sum_le]
  constructor <;> intro h <;> linarith

/-- The standard second-order cone inequality `√(socpX ^ 2 + (socpY v α) ^ 2) ≤ socpZ v α` is
equivalent to membership of `socpAffineLift (v, α)` in
`ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))`. -/
theorem socp_ineq_iff {v α : ℝ} :
    √(socpX ^ 2 + (socpY v α) ^ 2) ≤ socpZ v α ↔
      socpAffineLift (v, α) ∈ ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2)) := by
  rw [ProperCone.mem_secondOrderCone_iff, norm_socpAffineLift_snd, socpX_def, socpY_apply,
    socpZ_apply, socpAffineLift_fst]

/-- Complete preimage characterization of `ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))`
under `Papers.arxiv_2202_06303.socpAffineLift`: `socpAffineLift (v, α)` lies in the second-order
cone if and
only if `0 ≤ v`, `0 ≤ α`, and `1 ≤ α * v`. -/
theorem mem_secondOrderCone_socpAffineLift_iff {v α : ℝ} :
    socpAffineLift (v, α) ∈ ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2)) ↔
      0 ≤ v ∧ 0 ≤ α ∧ 1 ≤ α * v := by
  rw [← socp_ineq_iff, socpX_def, socpY_apply, socpZ_apply]
  refine ⟨fun h ↦ ?_, fun ⟨hv, hα, hmul⟩ ↦ (one_le_mul_iff_sqrt_le_add hv hα).mp hmul⟩
  have hrad_pos : (0 : ℝ) < 2 ^ 2 + (α - v) ^ 2 := by positivity
  have hsqrt_pos : 0 < √(2 ^ 2 + (α - v) ^ 2) := Real.sqrt_pos.mpr hrad_pos
  have hsum_pos : 0 < α + v := hsqrt_pos.trans_le h
  have hsq : 2 ^ 2 + (α - v) ^ 2 ≤ (α + v) ^ 2 := by
    calc
      2 ^ 2 + (α - v) ^ 2 = √(2 ^ 2 + (α - v) ^ 2) ^ 2 := (Real.sq_sqrt hrad_pos.le).symm
      _ ≤ (α + v) ^ 2 := pow_le_pow_left₀ hsqrt_pos.le h 2
  have hmul : 1 ≤ α * v := by linarith
  have hv_pos : 0 < v := by
    by_contra hv_le
    push Not at hv_le
    have hα_pos : 0 < α := by linarith
    have hprod_nonpos : α * v ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hα_pos.le hv_le
    linarith
  have hα_pos : 0 < α := by
    by_contra hα_le
    push Not at hα_le
    have hprod_nonpos : α * v ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hα_le hv_pos.le
    linarith
  exact ⟨hv_pos.le, hα_pos.le, hmul⟩

/-- Unconditional equivalence between `0 < v ∧ 1 / v ≤ α` and membership of
`socpAffineLift (v, α)` in `ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))`. -/
theorem pos_and_inv_le_iff_mem_secondOrderCone {v α : ℝ} :
    0 < v ∧ 1 / v ≤ α ↔
      socpAffineLift (v, α) ∈ ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2)) := by
  rw [mem_secondOrderCone_socpAffineLift_iff]
  refine ⟨fun ⟨hv, hinv⟩ ↦ ?_, fun ⟨hv, _, hmul⟩ ↦ ?_⟩
  · have hmul : 1 ≤ α * v := (inv_le_iff_one_le_mul hv).mp hinv
    have hα : 0 ≤ α := (by positivity : (0 : ℝ) ≤ 1 / v).trans hinv
    exact ⟨hv.le, hα, hmul⟩
  · have hv_pos : 0 < v := lt_of_le_of_ne hv fun hv0 ↦ by subst hv0; linarith
    exact ⟨hv_pos, (inv_le_iff_one_le_mul hv_pos).mpr hmul⟩

/-- For strictly positive speed `0 < v`, the reciprocal inequality `1 / v ≤ α` holds if and only if
`socpAffineLift (v, α)` belongs to `ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))` (without
requiring `0 ≤ α` as a separate hypothesis). -/
theorem inv_le_iff_mem_secondOrderCone {v α : ℝ} (hv : 0 < v) :
    1 / v ≤ α ↔
      socpAffineLift (v, α) ∈ ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2)) := by
  rw [← pos_and_inv_le_iff_mem_secondOrderCone]
  exact ⟨fun h ↦ ⟨hv, h⟩, And.right⟩

/-- Convexity of the nonnegative hyperbolic product constraint set
`{p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ 1 ≤ p.2 * p.1}`, obtained as the affine preimage of
`ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))` under
`Papers.arxiv_2202_06303.socpAffineLift`. -/
theorem convex_hyperbolicProductSet :
    Convex ℝ {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ 1 ≤ p.2 * p.1} := by
  have hpre : {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ 1 ≤ p.2 * p.1} =
      socpAffineLift ⁻¹' (ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2)) : Set _) := by
    ext ⟨v, α⟩
    exact mem_secondOrderCone_socpAffineLift_iff.symm
  rw [hpre]
  exact (ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))).convex.affine_preimage
    socpAffineLift

/-- Convexity of the positive reciprocal-speed epigraph `{p : ℝ × ℝ | 0 < p.1 ∧ 1 / p.1 ≤ p.2}`,
obtained as the affine preimage of `ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))` under
`Papers.arxiv_2202_06303.socpAffineLift`. -/
theorem convex_posHyperbolicEpigraph :
    Convex ℝ {p : ℝ × ℝ | 0 < p.1 ∧ 1 / p.1 ≤ p.2} := by
  have hpre : {p : ℝ × ℝ | 0 < p.1 ∧ 1 / p.1 ≤ p.2} =
      socpAffineLift ⁻¹' (ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2)) : Set _) := by
    ext ⟨v, α⟩
    exact pos_and_inv_le_iff_mem_secondOrderCone
  rw [hpre]
  exact (ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))).convex.affine_preimage
    socpAffineLift

/-- Boundary benchmark: `(2, 1 / 2)` satisfies `1 / v = α` and lifts into
`ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))`. -/
theorem mem_secondOrderCone_socpAffineLift_boundary :
    socpAffineLift (2, 1 / 2) ∈ ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2)) := by
  rw [mem_secondOrderCone_socpAffineLift_iff]
  norm_num

/-- Boundary benchmark: `socpAffineLift (2, 1 / 2)` lies on the boundary (outside the topological
interior) of `ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))`. -/
theorem not_mem_interior_secondOrderCone_socpAffineLift_boundary :
    socpAffineLift (2, 1 / 2) ∉
      interior (ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2)) : Set _) := by
  rw [ProperCone.mem_interior_secondOrderCone_iff, norm_socpAffineLift_snd, socpAffineLift_fst]
  have hnorm : √(2 ^ 2 + (1 / 2 - (2 : ℝ)) ^ 2) = 5 / 2 := by
    rw [show (2 : ℝ) ^ 2 + (1 / 2 - 2) ^ 2 = (5 / 2) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  linarith

/-- Interior benchmark: `(2, 1)` satisfies strict slack `1 / 2 < 1` and lifts into the topological
interior of `ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))`. -/
theorem mem_interior_secondOrderCone_socpAffineLift_interior :
    socpAffineLift (2, 1) ∈
      interior (ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2)) : Set _) := by
  rw [ProperCone.mem_interior_secondOrderCone_iff, norm_socpAffineLift_snd, socpAffineLift_fst]
  have hlt : √(2 ^ 2 + (1 - (2 : ℝ)) ^ 2) < 1 + 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  simpa using hlt

/-- Exterior benchmark: `(1, 1 / 2)` violates `1 / v ≤ α` and lifts outside
`ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))`. -/
theorem not_mem_secondOrderCone_socpAffineLift_exterior :
    socpAffineLift (1, 1 / 2) ∉ ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2)) := by
  rw [mem_secondOrderCone_socpAffineLift_iff]
  norm_num

/-- Orthant-sharpness benchmark: `(-2, -1)` satisfies `1 ≤ α * v` (`1 ≤ 2`), yet lies outside
`ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))` because `v` and `α` are negative. -/
theorem not_mem_secondOrderCone_socpAffineLift_neg_pair :
    (1 : ℝ) ≤ (-1) * (-2) ∧
      socpAffineLift (-2, -1) ∉ ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2)) := by
  rw [mem_secondOrderCone_socpAffineLift_iff]
  norm_num

/-! ### 2. Quadratic Relaxation and First-Order Convexity Condition -/

/-- Quadratic relaxation function `f(x) = x₀ ^ 2 - x₁` on `EuclideanSpace ℝ (Fin 2)` representing
the relaxed speed-squared inequality `v ^ 2 ≤ β` via its `0`-sublevel set. -/
noncomputable def quadRelaxFun (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (x 0) ^ 2 - x 1

/-- Definitional function equality for `Papers.arxiv_2202_06303.quadRelaxFun`. -/
lemma quadRelaxFun_def : quadRelaxFun = fun x ↦ (x 0) ^ 2 - x 1 := by rfl

/-- Evaluation formula `quadRelaxFun x = (x 0) ^ 2 - x 1`. -/
@[simp, grind =] lemma quadRelaxFun_apply (x : EuclideanSpace ℝ (Fin 2)) :
    quadRelaxFun x = (x 0) ^ 2 - x 1 := by rfl

/-- Euclidean gradient vector `∇f(x) = !₂[2 * x₀, -1]` of `Papers.arxiv_2202_06303.quadRelaxFun`.
-/
noncomputable def quadRelaxGrad (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[2 * x 0, -1]

/-- Definitional function equality for `Papers.arxiv_2202_06303.quadRelaxGrad`. -/
lemma quadRelaxGrad_def : quadRelaxGrad = fun x ↦ !₂[2 * x 0, -1] := by rfl

/-- Explicit vector formula for `Papers.arxiv_2202_06303.quadRelaxGrad x`. -/
lemma quadRelaxGrad_apply (x : EuclideanSpace ℝ (Fin 2)) :
    quadRelaxGrad x = !₂[2 * x 0, -1] := by rfl

/-- First coordinate `(quadRelaxGrad x) 0 = 2 * x 0`. -/
@[simp, grind =] lemma quadRelaxGrad_zero (x : EuclideanSpace ℝ (Fin 2)) :
    quadRelaxGrad x 0 = 2 * x 0 := by rfl

/-- Second coordinate `(quadRelaxGrad x) 1 = -1`. -/
@[simp, grind =] lemma quadRelaxGrad_one (x : EuclideanSpace ℝ (Fin 2)) :
    quadRelaxGrad x 1 = -1 := by rfl

private lemma inner_quadRelaxGrad_eq (x v : EuclideanSpace ℝ (Fin 2)) :
    ⟪quadRelaxGrad x, v⟫_ℝ = 2 * x 0 * v 0 - v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, quadRelaxGrad_zero, quadRelaxGrad_one]
  ring

private lemma hasFDerivAt_coord_zero (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0)
      (innerSL ℝ (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))) x := by
  have heq : (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) =
      ⇑(innerSL ℝ (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))) := by
    ext z
    rw [innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_two]
    simp
  rw [heq]
  exact (innerSL ℝ (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))).hasFDerivAt

private lemma hasFDerivAt_coord_one (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1)
      (innerSL ℝ (!₂[0, 1] : EuclideanSpace ℝ (Fin 2))) x := by
  have heq : (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) =
      ⇑(innerSL ℝ (!₂[0, 1] : EuclideanSpace ℝ (Fin 2))) := by
    ext z
    rw [innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_two]
    simp
  rw [heq]
  exact (innerSL ℝ (!₂[0, 1] : EuclideanSpace ℝ (Fin 2))).hasFDerivAt

/-- Fréchet derivative of `Papers.arxiv_2202_06303.quadRelaxFun` at `x` represented via Riesz
pairing with `Papers.arxiv_2202_06303.quadRelaxGrad x`. -/
theorem hasFDerivAt_quadRelaxFun (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt quadRelaxFun (innerSL ℝ (quadRelaxGrad x)) x := by
  have hsq := (hasFDerivAt_coord_zero x).pow 2
  have hsub := hsq.sub (hasFDerivAt_coord_one x)
  refine hsub.congr_fderiv ?_
  ext v
  simp only [sub_apply, smul_apply, innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat,
    Nat.add_one_sub_one, pow_one, smul_eq_mul, inner_quadRelaxGrad_eq]
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Global Fréchet differentiability of `Papers.arxiv_2202_06303.quadRelaxFun` on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem differentiable_quadRelaxFun : Differentiable ℝ quadRelaxFun :=
  fun x ↦ (hasFDerivAt_quadRelaxFun x).differentiableAt

/-- Directional evaluation of `fderiv ℝ quadRelaxFun x` at `y` equals the Euclidean inner product
`⟪quadRelaxGrad x, y⟫_ℝ`. -/
theorem fderiv_quadRelaxFun_apply (x y : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ quadRelaxFun x y = ⟪quadRelaxGrad x, y⟫_ℝ := by
  rw [(hasFDerivAt_quadRelaxFun x).fderiv, innerSL_apply_apply]

/-- Exact Bregman first-order Taylor remainder identity for
`Papers.arxiv_2202_06303.quadRelaxFun`:
`quadRelaxFun y - (quadRelaxFun x + ⟪quadRelaxGrad x, y - x⟫_ℝ) = (y 0 - x 0) ^ 2`. -/
theorem quadRelaxFun_bregman_eq_sq (x y : EuclideanSpace ℝ (Fin 2)) :
    quadRelaxFun y - (quadRelaxFun x + ⟪quadRelaxGrad x, y - x⟫_ℝ) = (y 0 - x 0) ^ 2 := by
  rw [quadRelaxFun_apply, quadRelaxFun_apply, inner_quadRelaxGrad_eq]
  simp only [PiLp.sub_apply]
  ring

/-- Global first-order supporting-hyperplane inequality for
`Papers.arxiv_2202_06303.quadRelaxFun`:
`quadRelaxFun x + ⟪quadRelaxGrad x, y - x⟫_ℝ ≤ quadRelaxFun y` for all `x, y`. -/
theorem quadRelaxFun_first_order_le (x y : EuclideanSpace ℝ (Fin 2)) :
    quadRelaxFun x + ⟪quadRelaxGrad x, y - x⟫_ℝ ≤ quadRelaxFun y := by
  have hsq : 0 ≤ (y 0 - x 0) ^ 2 := sq_nonneg (y 0 - x 0)
  linarith [quadRelaxFun_bregman_eq_sq x y]

/-- First-order characterization of convexity for functions with Fréchet derivative `f'` within a
convex subset `D` of a real normed space `E`: `ConvexOn ℝ D f` holds if and only if
`f x + f' x (y - x) ≤ f y` for all `x, y ∈ D`. -/
theorem convexOn_iff_first_order_of_hasFDerivWithinAt {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {D : Set E} (hD : Convex ℝ D)
    {f : E → ℝ} {f' : E → E →L[ℝ] ℝ} (hf' : ∀ x ∈ D, HasFDerivWithinAt f (f' x) D x) :
    ConvexOn ℝ D f ↔ ∀ x ∈ D, ∀ y ∈ D, f x + f' x (y - x) ≤ f y := by
  refine ⟨fun hconv x hx y hy ↦ ?_, fun htan ↦ ⟨hD, fun x hx y hy a b ha hb hab ↦ ?_⟩⟩
  · have hstrong : StrongConvexOn D 0 f := (strongConvexOn_zero).mpr hconv
    simpa using hstrong.add_add_le_of_hasFDerivWithinAt hx hy (hf' x hx)
  · set z := a • x + b • y
    have hz : z ∈ D := hD hx hy ha hb hab
    have hxz : x - z = b • (x - y) := by
      have ha' : 1 - a = b := by linarith
      calc
        x - (a • x + b • y) = (1 - a) • x - b • y := by module
        _ = b • (x - y) := by rw [ha', smul_sub]
    have hyz : y - z = (-a) • (x - y) := by
      have hb' : 1 - b = a := by linarith
      calc
        y - (a • x + b • y) = -a • x + (1 - b) • y := by module
        _ = (-a) • (x - y) := by rw [hb']; module
    have h1 := htan z hz x hx
    have h2 := htan z hz y hy
    rw [hxz, map_smul, smul_eq_mul] at h1
    rw [hyz, map_smul, smul_eq_mul] at h2
    have hmul1 : a * (f z + b * (f' z) (x - y)) ≤ a * f x := mul_le_mul_of_nonneg_left h1 ha
    have hmul2 : b * (f z + -a * (f' z) (x - y)) ≤ b * f y := mul_le_mul_of_nonneg_left h2 hb
    simp only [smul_eq_mul]
    have hcomb : (a + b) * f z ≤ a * f x + b * f y := by linarith
    rwa [hab, one_mul] at hcomb

/-- First-order characterization of convexity on a convex subset `D` of a real normed space `E` for
functions Fréchet differentiable at every point of `D`: `ConvexOn ℝ D f` holds if and only if
`f x + fderiv ℝ f x (y - x) ≤ f y` for all `x, y ∈ D`. -/
theorem convexOn_iff_first_order_of_differentiableAt {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {D : Set E} (hD : Convex ℝ D)
    {f : E → ℝ} (hf : ∀ x ∈ D, DifferentiableAt ℝ f x) :
    ConvexOn ℝ D f ↔ ∀ x ∈ D, ∀ y ∈ D, f x + fderiv ℝ f x (y - x) ≤ f y :=
  convexOn_iff_first_order_of_hasFDerivWithinAt hD
    (fun x hx ↦ (hf x hx).hasFDerivAt.hasFDerivWithinAt)

/-- First-order characterization of `ConvexOn ℝ D f` for a globally Fréchet differentiable function
`f : E → ℝ` on an arbitrary subset `D : Set E`: `f` is convex on `D` if and only if `D` is convex
and `f x + fderiv ℝ f x (y - x) ≤ f y` holds for all `x, y ∈ D`. -/
theorem convexOn_iff_first_order_of_differentiable {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {D : Set E} {f : E → ℝ}
    (hf : Differentiable ℝ f) :
    ConvexOn ℝ D f ↔ Convex ℝ D ∧ ∀ x ∈ D, ∀ y ∈ D, f x + fderiv ℝ f x (y - x) ≤ f y := by
  refine ⟨fun hconv ↦ ⟨hconv.1, ?_⟩, fun ⟨hD, hle⟩ ↦ ?_⟩
  · exact (convexOn_iff_first_order_of_differentiableAt hconv.1 (fun x _ ↦ hf x)).mp hconv
  · exact (convexOn_iff_first_order_of_differentiableAt hD (fun x _ ↦ hf x)).mpr hle

/-- Inner-product gradient form of the first-order convexity characterization: if `f : H → ℝ` has
Fréchet derivative `innerSL ℝ (g x)` at every `x : H`, then `ConvexOn ℝ D f` holds if and only if
`D` is convex and `f x + ⟪g x, y - x⟫_ℝ ≤ f y` holds for all `x, y ∈ D`. -/
theorem convexOn_iff_first_order_grad {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {D : Set H} {f : H → ℝ} {g : H → H}
    (hg : ∀ x, HasFDerivAt f (innerSL ℝ (g x)) x) :
    ConvexOn ℝ D f ↔ Convex ℝ D ∧ ∀ x ∈ D, ∀ y ∈ D, f x + ⟪g x, y - x⟫_ℝ ≤ f y := by
  rw [convexOn_iff_first_order_of_differentiable (fun x ↦ (hg x).differentiableAt)]
  refine and_congr_right' (forall₂_congr fun x _ ↦ forall₂_congr fun y _ ↦ ?_)
  rw [(hg x).fderiv, innerSL_apply_apply]

/-- Convexity of the nonnegative quadrant `{x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0 ∧ 0 ≤ x 1}`
established directly from the convex-combination definition. -/
theorem convex_nonnegQuadrant2 :
    Convex ℝ {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0 ∧ 0 ≤ x 1} := by
  intro x hx y hy a b ha hb _
  refine ⟨?_, ?_⟩
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1)
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha hx.2) (mul_nonneg hb hy.2)

/-- Convexity of `Papers.arxiv_2202_06303.quadRelaxFun` on `Set.univ` deduced from the first-order
condition. -/
theorem convexOn_quadRelaxFun_univ :
    ConvexOn ℝ Set.univ quadRelaxFun := by
  rw [convexOn_iff_first_order_grad hasFDerivAt_quadRelaxFun]
  exact ⟨convex_univ, fun x _ y _ ↦ quadRelaxFun_first_order_le x y⟩

/-- Convexity of `Papers.arxiv_2202_06303.quadRelaxFun` on the nonnegative quadrant
`{x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0 ∧ 0 ≤ x 1}` deduced from `convex_nonnegQuadrant2` and the
first-order inequality `quadRelaxFun_first_order_le`. -/
theorem convexOn_quadRelaxFun_nonnegQuadrant :
    ConvexOn ℝ {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0 ∧ 0 ≤ x 1} quadRelaxFun := by
  rw [convexOn_iff_first_order_grad hasFDerivAt_quadRelaxFun]
  exact ⟨convex_nonnegQuadrant2, fun x _ y _ ↦ quadRelaxFun_first_order_le x y⟩

private noncomputable def pairToEuclid2 : (ℝ × ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun p := !₂[p.1, p.2]
  map_add' p₁ p₂ := euclid2_ext (by simp) (by simp)
  map_smul' c p := euclid2_ext (by simp) (by simp)

/-- Convexity of the parabolic epigraph `{p : ℝ × ℝ | p.1 ^ 2 ≤ p.2}`, realized as the affine
pullback of the `0`-sublevel set `{x | quadRelaxFun x ≤ 0}`. -/
theorem convex_sqLeEpigraph :
    Convex ℝ {p : ℝ × ℝ | p.1 ^ 2 ≤ p.2} := by
  have hsub : Convex ℝ {x : EuclideanSpace ℝ (Fin 2) | x ∈ (Set.univ : Set _) ∧
      quadRelaxFun x ≤ 0} :=
    convexOn_quadRelaxFun_univ.convex_le 0
  have hpre : {p : ℝ × ℝ | p.1 ^ 2 ≤ p.2} =
      pairToEuclid2.toAffineMap ⁻¹' {x : EuclideanSpace ℝ (Fin 2) | x ∈ (Set.univ : Set _) ∧
        quadRelaxFun x ≤ 0} := by
    ext ⟨v, β⟩
    simp [pairToEuclid2]
  rw [hpre]
  exact hsub.affine_preimage pairToEuclid2.toAffineMap

/-- Convexity of the nonnegative parabolic epigraph
`{p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 ^ 2 ≤ p.2}`, realized as the affine pullback of the
`0`-sublevel set of `Papers.arxiv_2202_06303.quadRelaxFun` on the nonnegative quadrant. -/
theorem convex_nonnegSqLeEpigraph :
    Convex ℝ {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 ^ 2 ≤ p.2} := by
  let D : Set (EuclideanSpace ℝ (Fin 2)) := {x | 0 ≤ x 0 ∧ 0 ≤ x 1}
  have hsub : Convex ℝ {x : EuclideanSpace ℝ (Fin 2) | x ∈ D ∧ quadRelaxFun x ≤ 0} :=
    convexOn_quadRelaxFun_nonnegQuadrant.convex_le 0
  have hpre : {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 ^ 2 ≤ p.2} =
      pairToEuclid2.toAffineMap ⁻¹' {x : EuclideanSpace ℝ (Fin 2) | x ∈ D ∧
        quadRelaxFun x ≤ 0} := by
    ext ⟨v, β⟩
    simp [pairToEuclid2, D, and_assoc]
  rw [hpre]
  exact hsub.affine_preimage pairToEuclid2.toAffineMap

/-- Non-strictness benchmark: `Papers.arxiv_2202_06303.quadRelaxFun` is convex on the nonnegative
quadrant, yet NOT strictly convex there because it is affine along the second coordinate
(`!₂[1, 1]` vs `!₂[1, 3]`). -/
theorem not_strictConvexOn_quadRelaxFun_nonnegQuadrant :
    ¬ StrictConvexOn ℝ {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0 ∧ 0 ≤ x 1} quadRelaxFun := by
  intro hstrict
  let x : EuclideanSpace ℝ (Fin 2) := !₂[1, 1]
  let y : EuclideanSpace ℝ (Fin 2) := !₂[1, 3]
  have hx : x ∈ {z : EuclideanSpace ℝ (Fin 2) | 0 ≤ z 0 ∧ 0 ≤ z 1} := by simp [x]
  have hy : y ∈ {z : EuclideanSpace ℝ (Fin 2) | 0 ≤ z 0 ∧ 0 ≤ z 1} := by simp [y]
  have hxy : x ≠ y := by
    intro heq
    have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) heq
    simp [x, y] at h1
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  have hsum : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  have hlt := hstrict.2 hx hy hxy hhalf hhalf hsum
  simp only [quadRelaxFun_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, x, y,
    Matrix.cons_val_zero, Matrix.cons_val_one] at hlt
  norm_num at hlt

/-- Concrete boundary, interior, and exterior membership checks for the nonnegative quadratic
epigraph `{p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 ^ 2 ≤ p.2}`. -/
theorem sqLeEpigraph_benchmarks :
    (2, 4) ∈ {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 ^ 2 ≤ p.2} ∧
      (2, 5) ∈ {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 ^ 2 ≤ p.2} ∧
      (2, 3) ∉ {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 ^ 2 ≤ p.2} := by
  norm_num

end Papers.arxiv_2202_06303
