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

public import PaperLib.Dynamics.RigidBody.EulerAngles
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2211_07787.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.LinearAlgebra.Matrix.DotProduct

/-!
# Analytic Displacement Formulas, Central Axis Equations, and Composition (Sections 15–21)

This module formalizes the analytic core of Olinde Rodrigues's 1840 memoir as translated and
annotated by Richard Friedberg (`RF.tex`, `arXiv:2211.07787v1`),
covering Sections 15 through 21 under standard Lean axioms.

## Main declarations

* Section 15 (`displacement_eq_midpoint_formula`, `displacement_inner_and_norm_sq`,
  `displacement_origin_eq`, `displacement_origin_closed_form`,
  `displacement_eq_origin_midpoint_formula`, `displacement_left_handed_components`):
  midpoint-displacement algebra, norm-square decomposition, closed-form origin displacement,
  origin-referenced displacement, and Rodrigues's left-handed coordinate array.
* Sections 16 & 16.1 (`central_axis_eq_cross_eq_t`, `r0_eq_half_t_add_U`,
  `central_axis_iff_cross_r_sub_r0_eq_zero`, `central_axis_iff_forall_dir`):
  characterizations of the central axis, its midpoint `r₀`, cotangent representation, and
  direction-cosine projection equation.
* Section 17 (`hasDerivAt_displacement_infinitesimal`, `infinitesimal_central_axis_iff`,
  `infinitesimal_central_axis_iff_inv`):
  first-order derivative of a one-parameter rigid motion and the infinitesimal central axis.
* Sections 18, 18.1, & 18.2 (`displacement_sub_origin_norm_sq_and_perp`,
  `displacement_self_substitution_eq`, `displacement_rational_formula`,
  `rodriguesRationalMatrix_decomp_three_parts`, `rodriguesRationalMatrix_trig_reduction`):
  self-substitution derivation of the Rodrigues formula, rational displacement formula, three-part
  decomposition of `(M)`, and trigonometric reduction.
* Section 19 (`rodrigues_vec_composition`, `rodrigues_perfect_square_identity`,
  `euler_rodrigues_half_angle_composition`, `euler_rodrigues_half_angle_composition_lh`,
  `adapted_frame_composition_identities`):
  analytic composition of two intersecting rotations via midpoint elimination, matrix identity,
  Euler–Rodrigues half-angle quaternion composition, and adapted-frame identities.
* Section 20 (`skew_origin_displacement_adapted`, `skew_abs_translation_adapted`,
  `skew_infinitesimal_central_axis_limit`):
  composition of two skew rotations in the adapted frame, absolute translation formula, and the
  infinitesimal limit locating the resultant central axis.
* Section 21 (`three_orthogonal_rotations_half_angle`,
  `three_orthogonal_rotations_infinitesimal`):
  exact half-angle quaternion composition of three orthogonal rotations (including the repaired
  `sin² H` numerator) and their infinitesimal generator.

## Source correspondence

From `RF.tex` (`arXiv:2211.07787v1`):
* Section 15 (L1516–1858): `\eqref{Deldef}`–`\eqref{Deldelmodq}`.
* Sections 16 & 16.1 (L1859–1972): `\eqref{talone}`–`\eqref{Deltabc}`.
* Section 17 (L1973–1993): `\eqref{ddelorig}`–`\eqref{centd}`.
* Sections 18, 18.1, 18.2 (L1994–2214): `\eqref{18mod}`–`\eqref{RRot}`, with the repaired
  denominator `(1 + (1/4) q²)⁻¹` in `\eqref{Deldelq}`.
* Section 19 (L2215–2617): `\eqref{elimompr}`–`\eqref{sp4}`, with the repaired factor `1/2` in
  `\eqref{Delqq}` and `u'' × u'` in `\eqref{sTH/2}`.
* Section 20 (L2618–2796): `\eqref{alphbetgammnonint}`–`\eqref{nonintsmcent}`.
* Section 21 (L2797–2825): `\eqref{xyzTh}`–`\eqref{xyzinftes}`, with the repaired cross term
  `sin θ sin θ' sin θ''` in `\eqref{xyzGHL}`.
-/

public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2211_07787

/-! ### Private trigonometric, coordinate, and derivative helpers -/

private lemma two_mul_sin_half_cos_half (θ : ℝ) :
    2 * Real.sin (θ / 2) * Real.cos (θ / 2) = Real.sin θ := by
  have h := Real.sin_two_mul (θ / 2); rw [show 2 * (θ / 2) = θ by ring] at h; linarith

private lemma two_mul_sin_half_sq (θ : ℝ) :
    2 * Real.sin (θ / 2) ^ 2 = 1 - Real.cos θ := by
  have h := Real.cos_two_mul' (θ / 2); rw [show 2 * (θ / 2) = θ by ring] at h
  linarith [Real.cos_sq_add_sin_sq (θ / 2)]

private lemma two_mul_cos_half_sq (θ : ℝ) :
    2 * Real.cos (θ / 2) ^ 2 = 1 + Real.cos θ := by
  have h := Real.cos_two_mul' (θ / 2); rw [show 2 * (θ / 2) = θ by ring] at h
  linarith [Real.cos_sq_add_sin_sq (θ / 2)]

private lemma cos_eq_cos_half_sq_sub_sin_half_sq (θ : ℝ) :
    Real.cos θ = Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 := by
  have h := Real.cos_two_mul' (θ / 2); rwa [show 2 * (θ / 2) = θ by ring] at h

private lemma one_add_tan_half_sq {θ : ℝ} (hcos : Real.cos (θ / 2) ≠ 0) :
    1 + Real.tan (θ / 2) ^ 2 = (Real.cos (θ / 2) ^ 2)⁻¹ := by
  rw [Real.tan_eq_sin_div_cos, div_pow]
  have hsc := Real.sin_sq_add_cos_sq (θ / 2); field_simp [hcos]; linarith

private lemma dot_vec3 (a b c d e f : ℝ) :
    (![a, b, c] : Fin 3 → ℝ) ⬝ᵥ ![d, e, f] = a * d + b * e + c * f := by
  simp [dotProduct, Fin.sum_univ_three]

private lemma cross_vec3 (a b c d e f : ℝ) :
    (![a, b, c] : Fin 3 → ℝ) ⨯₃ ![d, e, f] = ![b * f - c * e, c * d - a * f, a * e - b * d] := by
  ext i; fin_cases i <;> simp

private lemma cross_apply_zero (u v : Fin 3 → ℝ) : (u ⨯₃ v) 0 = u 1 * v 2 - u 2 * v 1 := rfl
private lemma cross_apply_one (u v : Fin 3 → ℝ) : (u ⨯₃ v) 1 = u 2 * v 0 - u 0 * v 2 := rfl
private lemma cross_apply_two (u v : Fin 3 → ℝ) : (u ⨯₃ v) 2 = u 0 * v 1 - u 1 * v 0 := rfl

private lemma crossE_apply_zero (u v : E3) : crossE u v 0 = u 1 * v 2 - u 2 * v 1 := rfl
private lemma crossE_apply_one (u v : E3) : crossE u v 1 = u 2 * v 0 - u 0 * v 2 := rfl
private lemma crossE_apply_two (u v : E3) : crossE u v 2 = u 0 * v 1 - u 1 * v 0 := rfl

private lemma E3_ext_iff (x y : E3) : x = y ↔ x 0 = y 0 ∧ x 1 = y 1 ∧ x 2 = y 2 := by
  constructor
  · intro h; rw [h]; exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨h0, h1, h2⟩; ext i; fin_cases i
    · exact h0
    · exact h1
    · exact h2

private lemma rotLinear_sub_self_eq_tan_cross {u : E3} (hu : ‖u‖ = 1) {θ : ℝ}
    (hcos : Real.cos (θ / 2) ≠ 0) (y : E3) :
    rotLinear u θ y - y = Real.tan (θ / 2) • crossE u (rotLinear u θ y + y) := by
  have hsum : rotLinear u θ y + y =
      (1 + Real.cos θ) • y + Real.sin θ • crossE u y + ((1 - Real.cos θ) * ⟪u, y⟫_ℝ) • u := by
    rw [rotLinear_apply hu θ y]; module
  have hcross : crossE u (rotLinear u θ y + y) =
      (1 + Real.cos θ) • crossE u y + Real.sin θ • (⟪u, y⟫_ℝ • u - y) := by
    rw [hsum, crossE_add_right, crossE_add_right, crossE_smul_right, crossE_smul_right,
      crossE_smul_right, crossE_self, smul_zero, add_zero, crossE_crossE,
      real_inner_self_eq_norm_sq, hu, one_pow, one_smul]
  have hc1 : Real.tan (θ / 2) * (1 + Real.cos θ) = Real.sin θ := by
    rw [← two_mul_cos_half_sq, ← two_mul_sin_half_cos_half, Real.tan_eq_sin_div_cos]
    field_simp [hcos]
  have hc2 : Real.tan (θ / 2) * Real.sin θ = 1 - Real.cos θ := by
    rw [← two_mul_sin_half_cos_half, ← two_mul_sin_half_sq, Real.tan_eq_sin_div_cos]
    field_simp [hcos]
  rw [hcross, smul_add, smul_smul, smul_smul, hc1, hc2, rotLinear_apply hu θ y]; module

open scoped Matrix.Norms.Operator in
private lemma hasDerivAt_exp_smul_mulVec (A : Matrix (Fin 3) (Fin 3) ℝ) (v : E3) :
    HasDerivAt (fun ε : ℝ ↦ toE3 (NormedSpace.exp (ε • A) *ᵥ ofE3 v))
      (toE3 (A *ᵥ ofE3 v)) 0 := by
  let L : Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] E3 :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ toE3 (M *ᵥ ofE3 v)
        map_add' := fun M N ↦ by rw [Matrix.add_mulVec, map_add]
        map_smul' := fun c M ↦ by simp [Matrix.smul_mulVec] }
  have hexp := hasDerivAt_exp_smul_const (𝕂 := ℝ) A 0
  have hcomp := L.hasFDerivAt.comp_hasDerivAt 0 hexp
  have hval : L (NormedSpace.exp ((0 : ℝ) • A) * A) = toE3 (A *ᵥ ofE3 v) := by
    simp [L]
  exact hcomp.congr_deriv hval

open scoped Matrix.Norms.Operator in
private lemma hasDerivAt_exp_smul_mul_exp_smul_mulVec (A B : Matrix (Fin 3) (Fin 3) ℝ) (v : E3) :
    HasDerivAt (fun ε : ℝ ↦ toE3 ((NormedSpace.exp (ε • A) * NormedSpace.exp (ε • B)) *ᵥ ofE3 v))
      (toE3 ((A + B) *ᵥ ofE3 v)) 0 := by
  let L : Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] E3 :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ toE3 (M *ᵥ ofE3 v)
        map_add' := fun M N ↦ by rw [Matrix.add_mulVec, map_add]
        map_smul' := fun c M ↦ by simp [Matrix.smul_mulVec] }
  have hprod := (hasDerivAt_exp_smul_const (𝕂 := ℝ) A 0).mul
    (hasDerivAt_exp_smul_const (𝕂 := ℝ) B 0)
  have hcomp := L.hasFDerivAt.comp_hasDerivAt 0 hprod
  have hval : L ((NormedSpace.exp ((0 : ℝ) • A) * A) * NormedSpace.exp ((0 : ℝ) • B) +
      NormedSpace.exp ((0 : ℝ) • A) * (NormedSpace.exp ((0 : ℝ) • B) * B)) =
      toE3 ((A + B) *ᵥ ofE3 v) := by
    simp [L]
  exact hcomp.congr_deriv hval

private lemma hasDerivAt_matrix_mul {F G : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {F' G' : Matrix (Fin 3) (Fin 3) ℝ} (hF : HasDerivAt F F' 0) (hG : HasDerivAt G G' 0) :
    HasDerivAt (fun ε ↦ F ε * G ε) (F' * G 0 + F 0 * G') 0 :=
  hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ by
    have hFij : ∀ k, HasDerivAt (fun ε ↦ F ε i k) (F' i k) 0 := fun k ↦
      hasDerivAt_pi.mp (hasDerivAt_pi.mp hF i) k
    have hGkj : ∀ k, HasDerivAt (fun ε ↦ G ε k j) (G' k j) 0 := fun k ↦
      hasDerivAt_pi.mp (hasDerivAt_pi.mp hG k) j
    have hsum : HasDerivAt (fun ε ↦ ∑ k : Fin 3, F ε i k * G ε k j)
        (∑ k : Fin 3, (F' i k * G 0 k j + F 0 i k * G' k j)) 0 :=
      HasDerivAt.fun_sum fun k _ ↦ (hFij k).mul (hGkj k)
    simpa only [Matrix.mul_apply, Matrix.add_apply, Finset.sum_add_distrib] using hsum

/-! ### Section 15: Midpoint-displacement algebraic formulas -/

/-- For a screw displacement `f = translation (t • u) * axisRotation W u θ` (`‖u‖ = 1`,
`cos(θ / 2) ≠ 0`), the displacement equals `t • u + (2 tan(θ / 2)) • (u × (ω - W))` and
`Γ + q × ω` where `q = (2 tan(θ / 2)) • u` and `Γ = t • u + W × q`. -/
theorem displacement_eq_midpoint_formula (W : E3) {u : E3} (hu : ‖u‖ = 1) (t : ℝ) {θ : ℝ}
    (hcos : Real.cos (θ / 2) ≠ 0) (r : E3) :
    let f := translation (t • u) * axisRotation W u θ
    let q := (2 * Real.tan (θ / 2)) • u
    let Γ := t • u + crossE W q
    displacement f r = t • u + (2 * Real.tan (θ / 2)) • crossE u (dispMidpoint f r - W) ∧
      displacement f r = Γ + crossE q (dispMidpoint f r) := by
  intro f q Γ
  have hdisp : displacement f r = t • u + (rotLinear u θ (r - W) - (r - W)) := by
    simp only [f, displacement_apply, AffineIsometryEquiv.coe_mul, Function.comp_apply,
      translation_apply, axisRotation_apply]; abel
  have hmid : dispMidpoint f r - W =
      (1 / 2 : ℝ) • (t • u) + (1 / 2 : ℝ) • (rotLinear u θ (r - W) + (r - W)) := by
    rw [dispMidpoint_eq_add_half, hdisp]; module
  have h1 : displacement f r =
      t • u + (2 * Real.tan (θ / 2)) • crossE u (dispMidpoint f r - W) := by
    rw [hmid, crossE_add_right, crossE_smul_right, crossE_smul_right, crossE_smul_right,
      crossE_self, smul_zero, smul_zero, zero_add, smul_smul,
      show 2 * Real.tan (θ / 2) * (1 / 2 : ℝ) = Real.tan (θ / 2) by ring,
      ← rotLinear_sub_self_eq_tan_cross hu hcos (r - W), hdisp]
  refine ⟨h1, ?_⟩
  rw [h1]; dsimp only [Γ, q]
  rw [crossE_smul_left, crossE_sub_right, crossE_anticomm W ((2 * Real.tan (θ / 2)) • u),
    crossE_smul_left]; module

/-- Projection onto the axis and squared norm of the displacement vector of a screw motion. -/
theorem displacement_inner_and_norm_sq (W : E3) {u : E3} (hu : ‖u‖ = 1) (t : ℝ) {θ : ℝ}
    (hcos : Real.cos (θ / 2) ≠ 0) (r : E3) :
    let f := translation (t • u) * axisRotation W u θ
    ⟪displacement f r, u⟫_ℝ = t ∧
      ‖displacement f r‖ ^ 2 =
        t ^ 2 + 4 * Real.tan (θ / 2) ^ 2 * ‖crossE u (dispMidpoint f r - W)‖ ^ 2 := by
  intro f
  have h1 := (displacement_eq_midpoint_formula W hu t hcos r).1
  set v : E3 := crossE u (dispMidpoint f r - W)
  have hv : ⟪u, v⟫_ℝ = 0 := inner_self_crossE u _
  constructor
  · rw [h1, inner_add_left, inner_smul_left, inner_smul_left, real_inner_self_eq_norm_sq, hu,
      one_pow, mul_one, real_inner_comm, hv, mul_zero, add_zero]; simp
  · rw [h1, norm_add_sq_real, inner_smul_left, inner_smul_right, hv, mul_zero, mul_zero, mul_zero,
      add_zero, norm_smul, norm_smul, hu, Real.norm_eq_abs, Real.norm_eq_abs, mul_one, mul_pow,
      sq_abs, sq_abs]; ring

/-- The origin displacement `δ = displacement f 0` satisfies the self-referential cross-product
relation `δ = Γ + (1 / 2) • (q × δ)`. -/
theorem displacement_origin_eq (W : E3) {u : E3} (hu : ‖u‖ = 1) (t : ℝ) {θ : ℝ}
    (hcos : Real.cos (θ / 2) ≠ 0) :
    let f := translation (t • u) * axisRotation W u θ
    let q := (2 * Real.tan (θ / 2)) • u
    let Γ := t • u + crossE W q
    let δ := displacement f 0
    δ = Γ + (1 / 2 : ℝ) • crossE q δ := by
  intro f q Γ δ
  have h : δ = Γ + crossE q (dispMidpoint f 0) :=
    (displacement_eq_midpoint_formula W hu t hcos 0).2
  have hmid : dispMidpoint f 0 = (1 / 2 : ℝ) • δ := by rw [dispMidpoint_eq_add_half, zero_add]
  calc
    δ = Γ + crossE q (dispMidpoint f 0) := h
    _ = Γ + (1 / 2 : ℝ) • crossE q δ := by rw [hmid, crossE_smul_right]

/-- Closed-form origin displacement and projections on the orthogonal frame `(u, U, u × U)`,
where `U = W - ⟪W, u⟫ • u` is the point on the central axis closest to the origin. -/
theorem displacement_origin_closed_form (W : E3) {u : E3} (hu : ‖u‖ = 1) (t θ : ℝ) :
    let f := translation (t • u) * axisRotation W u θ
    let δ := displacement f 0
    let U := W - ⟪W, u⟫_ℝ • u
    ⟪δ, u⟫_ℝ = t ∧
      ⟪δ, U⟫_ℝ = (1 - Real.cos θ) * ‖U‖ ^ 2 ∧
      ⟪δ, crossE u U⟫_ℝ = -Real.sin θ * ‖U‖ ^ 2 ∧
      δ = t • u + U - Real.cos θ • U - Real.sin θ • crossE u U := by
  intro f δ U
  have hUu : ⟪U, u⟫_ℝ = 0 := by
    simp only [U, inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, hu, one_pow,
      mul_one, RCLike.conj_to_real, sub_self]
  have huU : ⟪u, U⟫_ℝ = 0 := by rw [real_inner_comm, hUu]
  have hshift : axisRotation W u θ = axisRotation U u θ := by
    have hW : W = U + ⟪W, u⟫_ℝ • u := by simp only [U]; abel
    conv_lhs => rw [hW]
    exact axisRotation_shift_origin U hu θ ⟪W, u⟫_ℝ
  have hδ : δ = t • u + U - Real.cos θ • U - Real.sin θ • crossE u U := by
    simp only [δ, f, hshift, displacement_apply, AffineIsometryEquiv.coe_mul, Function.comp_apply,
      translation_apply, axisRotation_apply, zero_sub, map_neg, sub_zero, rotLinear_apply hu θ U,
      huU, mul_zero, zero_smul, add_zero]; abel
  have hVnorm : ‖crossE u U‖ ^ 2 = ‖U‖ ^ 2 := by
    rw [norm_crossE_sq, hu, one_pow, one_mul, huU, zero_pow two_ne_zero, sub_zero]
  refine ⟨?_, ?_, ?_, hδ⟩
  · rw [hδ, inner_sub_left, inner_sub_left, inner_add_left, inner_smul_left, inner_smul_left,
      inner_smul_left, real_inner_self_eq_norm_sq, hu, one_pow, mul_one, hUu, inner_crossE_left]
    simp
  · rw [hδ, inner_sub_left, inner_sub_left, inner_add_left, inner_smul_left, inner_smul_left,
      inner_smul_left, huU, real_inner_self_eq_norm_sq, inner_crossE_right]
    simp only [RCLike.conj_to_real, mul_zero, zero_add, sub_zero]; ring
  · rw [hδ, inner_sub_left, inner_sub_left, inner_add_left, inner_smul_left, inner_smul_left,
      inner_smul_left, inner_self_crossE, inner_crossE_self, real_inner_self_eq_norm_sq, hVnorm]
    simp only [RCLike.conj_to_real, mul_zero, add_zero, sub_zero, zero_sub]; ring

/-- Origin-referenced midpoint formula `Δ = δ + q × (ω - (1 / 2) • δ)`. -/
theorem displacement_eq_origin_midpoint_formula (W : E3) {u : E3} (hu : ‖u‖ = 1) (t : ℝ) {θ : ℝ}
    (hcos : Real.cos (θ / 2) ≠ 0) (r : E3) :
    let f := translation (t • u) * axisRotation W u θ
    let q := (2 * Real.tan (θ / 2)) • u
    let δ := displacement f 0
    displacement f r = δ + crossE q (dispMidpoint f r - (1 / 2 : ℝ) • δ) := by
  intro f q δ
  have hmid := (displacement_eq_midpoint_formula W hu t hcos r).2
  have hδ := displacement_origin_eq W hu t hcos
  dsimp only at hmid hδ
  have hΓ : t • u + crossE W q = δ - (1 / 2 : ℝ) • crossE q δ := eq_sub_of_add_eq hδ.symm
  dsimp only [f, q, δ]
  rw [hmid, hΓ, crossE_sub_right, crossE_smul_right]; abel

/-- Left-handed coordinate array bridge for a left-handed screw `f = translation (t • u) *
axisRotation W u (-θ)` with `qRod = (2 tan(θ / 2)) • u = (m, n, p)`,
`Γ = t • u + qRod × W = (A, B, C)`, `ω = (ξ, η, ζ)`, and `δ = (α, β, γ)`:
`Δ = Γ + ω × qRod`, reproducing Rodrigues's component formulas for `Δ`, `Γ`, and `δ`. -/
theorem displacement_left_handed_components (W : E3) {u : E3} (hu : ‖u‖ = 1) (t : ℝ) {θ : ℝ}
    (hcos : Real.cos (θ / 2) ≠ 0) (r : E3) :
    let f := translation (t • u) * axisRotation W u (-θ)
    let qRod := (2 * Real.tan (θ / 2)) • u
    let Γ := t • u + crossE qRod W
    let ω := dispMidpoint f r
    let Δ := displacement f r
    let δ := displacement f 0
    (Δ = Γ + crossE ω qRod) ∧
      (Δ 0 = Γ 0 + qRod 2 * ω 1 - qRod 1 * ω 2 ∧
        Δ 1 = Γ 1 + qRod 0 * ω 2 - qRod 2 * ω 0 ∧
        Δ 2 = Γ 2 + qRod 1 * ω 0 - qRod 0 * ω 1) ∧
      (Γ 0 = t * u 0 + 2 * Real.tan (θ / 2) * (W 2 * u 1 - W 1 * u 2) ∧
        Γ 1 = t * u 1 + 2 * Real.tan (θ / 2) * (W 0 * u 2 - W 2 * u 0) ∧
        Γ 2 = t * u 2 + 2 * Real.tan (θ / 2) * (W 1 * u 0 - W 0 * u 1)) ∧
      (δ 0 = Γ 0 + (1 / 2 : ℝ) * (qRod 2 * δ 1 - qRod 1 * δ 2) ∧
        δ 1 = Γ 1 + (1 / 2 : ℝ) * (qRod 0 * δ 2 - qRod 2 * δ 0) ∧
        δ 2 = Γ 2 + (1 / 2 : ℝ) * (qRod 1 * δ 0 - qRod 0 * δ 1)) := by
  intro f qRod Γ ω Δ δ
  have hcos_neg : Real.cos (-θ / 2) ≠ 0 := by rwa [neg_div, Real.cos_neg]
  have hqneg : (2 * Real.tan (-θ / 2)) • u = -qRod := by
    rw [neg_div, Real.tan_neg]; simp only [qRod, mul_neg, neg_smul]
  have hΓeq : t • u + crossE W ((2 * Real.tan (-θ / 2)) • u) = Γ := by
    rw [hqneg, crossE_neg_right, crossE_anticomm W qRod, neg_neg]
  have hmain : Δ = Γ + crossE ω qRod := by
    have h := (displacement_eq_midpoint_formula W hu t hcos_neg r).2
    rw [hΓeq, hqneg, crossE_neg_left, crossE_anticomm qRod ω, neg_neg] at h
    exact h
  have hδmain : δ = Γ + (1 / 2 : ℝ) • crossE δ qRod := by
    have h := displacement_origin_eq W hu t hcos_neg
    dsimp only at h
    rw [hΓeq, hqneg, crossE_neg_left, crossE_anticomm qRod δ, neg_neg] at h
    exact h
  refine ⟨hmain, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · have := congrArg (fun x : E3 ↦ x 0) hmain
    simp only [PiLp.add_apply, crossE_apply_zero] at this; linarith
  · have := congrArg (fun x : E3 ↦ x 1) hmain
    simp only [PiLp.add_apply, crossE_apply_one] at this; linarith
  · have := congrArg (fun x : E3 ↦ x 2) hmain
    simp only [PiLp.add_apply, crossE_apply_two] at this; linarith
  · simp only [Γ, qRod, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, crossE_apply_zero]; ring
  · simp only [Γ, qRod, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, crossE_apply_one]; ring
  · simp only [Γ, qRod, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, crossE_apply_two]; ring
  · have := congrArg (fun x : E3 ↦ x 0) hδmain
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, crossE_apply_zero] at this; linarith
  · have := congrArg (fun x : E3 ↦ x 1) hδmain
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, crossE_apply_one] at this; linarith
  · have := congrArg (fun x : E3 ↦ x 2) hδmain
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, crossE_apply_two] at this; linarith

/-! ### Sections 16 & 16.1: Equations of the central axis -/

/-- Algebraic central-axis characterization `Γ + q × r = t • u` and projection identities for
`t • u` in terms of `Γ` and `δ`. -/
theorem central_axis_eq_cross_eq_t (W : E3) {u : E3} (hu : ‖u‖ = 1) (t : ℝ) {θ : ℝ}
    (hsin : Real.sin (θ / 2) ≠ 0) (hcos : Real.cos (θ / 2) ≠ 0) (r : E3) :
    let f := translation (t • u) * axisRotation W u θ
    let q := (2 * Real.tan (θ / 2)) • u
    let Γ := t • u + crossE W q
    let δ := displacement f 0
    (IsCentralAxisPoint f u t r ↔ Γ + crossE q r = t • u) ∧
      t • u = (⟪Γ, q⟫_ℝ / ‖q‖ ^ 2) • q ∧
      t • u = (⟪δ, q⟫_ℝ / ‖q‖ ^ 2) • q := by
  intro f q Γ δ
  have h2tan : 2 * Real.tan (θ / 2) ≠ 0 :=
    mul_ne_zero two_ne_zero (by rw [Real.tan_eq_sin_div_cos]; exact div_ne_zero hsin hcos)
  have hqnorm : ‖q‖ ^ 2 = (2 * Real.tan (θ / 2)) ^ 2 := by
    simp only [q, norm_smul, hu, Real.norm_eq_abs, mul_one, sq_abs]
  have hΓq : ⟪Γ, q⟫_ℝ = t * (2 * Real.tan (θ / 2)) := by
    rw [show Γ = t • u + crossE W q from rfl, inner_add_left, inner_crossE_right, add_zero,
      show q = (2 * Real.tan (θ / 2)) • u from rfl, inner_smul_left, inner_smul_right,
      real_inner_self_eq_norm_sq, hu, one_pow, mul_one, RCLike.conj_to_real]
  have hδq : ⟪δ, q⟫_ℝ = ⟪Γ, q⟫_ℝ := by
    have hδ := displacement_origin_eq W hu t hcos
    dsimp only at hδ
    rw [show δ = Γ + (1 / 2 : ℝ) • crossE q δ from hδ, inner_add_left, inner_smul_left,
      inner_crossE_left, mul_zero, add_zero]
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro hca
      have hmid : dispMidpoint f r = r + (1 / 2 : ℝ) • (t • u) := by
        rw [dispMidpoint_eq_add_half, isCentralAxisPoint_iff.mp hca]
      have hform := (displacement_eq_midpoint_formula W hu t hcos r).2
      have hqu : crossE q u = 0 := by simp only [q, crossE_smul_left, crossE_self, smul_zero]
      have hform' : displacement f r = Γ + crossE q (dispMidpoint f r) := hform
      rw [isCentralAxisPoint_iff.mp hca, hmid, crossE_add_right, crossE_smul_right,
        crossE_smul_right, hqu, smul_zero, smul_zero, add_zero] at hform'
      exact hform'.symm
    · intro hcross
      have hqsub : crossE q (r - W) = 0 := by
        have h1 : Γ + crossE q r - t • u = 0 := sub_eq_zero.mpr hcross
        have h2 : Γ + crossE q r - t • u = crossE q (r - W) := by
          simp only [Γ]; rw [crossE_sub_right, crossE_anticomm W q]; abel
        rwa [← h2]
      have husub : crossE u (r - W) = 0 := by
        rw [show q = (2 * Real.tan (θ / 2)) • u from rfl, crossE_smul_left] at hqsub
        exact (smul_eq_zero.mp hqsub).resolve_left h2tan
      have hpar : r - W = ⟪u, r - W⟫_ℝ • u := by
        have hcc := crossE_crossE u u (r - W)
        rw [husub, crossE_zero_right, real_inner_self_eq_norm_sq, hu, one_pow, one_smul] at hcc
        exact (sub_eq_zero.mp hcc.symm).symm
      rw [isCentralAxisPoint_iff, displacement_apply, AffineIsometryEquiv.coe_mul,
        Function.comp_apply, translation_apply, axisRotation_apply, hpar, map_smul,
        rotLinear_self hu θ, ← hpar]; abel
  · rw [hΓq, hqnorm]; simp only [q, smul_smul]; congr 1
    rw [sq, mul_div_mul_right t _ h2tan, div_mul_cancel₀ t h2tan]
  · rw [hδq, hΓq, hqnorm]; simp only [q, smul_smul]; congr 1
    rw [sq, mul_div_mul_right t _ h2tan, div_mul_cancel₀ t h2tan]

/-- The central-axis anchor `r₀ = (1 / 2) • δ - ‖q‖⁻² • (δ × q)` equals `(1 / 2) • (t • u) + U`,
the midpoint of `U` and `f U`, and lies on the central axis. -/
theorem r0_eq_half_t_add_U (W : E3) {u : E3} (hu : ‖u‖ = 1) (t : ℝ) {θ : ℝ}
    (hsin : Real.sin (θ / 2) ≠ 0) (hcos : Real.cos (θ / 2) ≠ 0) :
    let f := translation (t • u) * axisRotation W u θ
    let q := (2 * Real.tan (θ / 2)) • u
    let δ := displacement f 0
    let U := W - ⟪W, u⟫_ℝ • u
    let r₀ := (1 / 2 : ℝ) • δ - (‖q‖ ^ 2)⁻¹ • crossE δ q
    r₀ = (1 / 2 : ℝ) • (t • u) + U ∧ r₀ = midpoint ℝ U (f U) ∧ IsCentralAxisPoint f u t r₀ := by
  intro f q δ U r₀
  have hqnorm : ‖q‖ ^ 2 = (2 * Real.tan (θ / 2)) ^ 2 := by
    simp only [q, norm_smul, hu, Real.norm_eq_abs, mul_one, sq_abs]
  have hUu : ⟪U, u⟫_ℝ = 0 := by
    simp only [U, inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, hu, one_pow,
      mul_one, RCLike.conj_to_real, sub_self]
  have hδ := (displacement_origin_closed_form W hu t θ).2.2.2
  have hδ_half : δ = t • u + (2 * Real.sin (θ / 2) ^ 2) • U -
      (2 * Real.sin (θ / 2) * Real.cos (θ / 2)) • crossE u U := by
    change displacement f 0 = _
    rw [hδ, two_mul_sin_half_sq, two_mul_sin_half_cos_half]; dsimp only [U]; module
  have hcross_u : crossE δ u = -(2 * Real.sin (θ / 2) ^ 2) • crossE u U -
      (2 * Real.sin (θ / 2) * Real.cos (θ / 2)) • U := by
    rw [hδ_half, crossE_sub_left, crossE_add_left, crossE_smul_left, crossE_self, smul_zero,
      zero_add, crossE_smul_left, crossE_smul_left, crossE_anticomm U u, smul_neg,
      crossE_crossE_left, real_inner_self_eq_norm_sq, hu, one_pow, one_smul, hUu, zero_smul,
      sub_zero, neg_smul]
  have hterm : (‖q‖ ^ 2)⁻¹ • crossE δ q =
      -(Real.sin (θ / 2) * Real.cos (θ / 2)) • crossE u U - Real.cos (θ / 2) ^ 2 • U := by
    rw [hqnorm, show q = (2 * Real.tan (θ / 2)) • u from rfl, crossE_smul_right, smul_smul,
      hcross_u, smul_sub, smul_smul, smul_smul]
    have hc1 : ((2 * Real.tan (θ / 2)) ^ 2)⁻¹ * (2 * Real.tan (θ / 2)) *
        -(2 * Real.sin (θ / 2) ^ 2) = -(Real.sin (θ / 2) * Real.cos (θ / 2)) := by
      rw [Real.tan_eq_sin_div_cos]; field_simp [hsin, hcos]
    have hc2 : ((2 * Real.tan (θ / 2)) ^ 2)⁻¹ * (2 * Real.tan (θ / 2)) *
        (2 * Real.sin (θ / 2) * Real.cos (θ / 2)) = Real.cos (θ / 2) ^ 2 := by
      rw [Real.tan_eq_sin_div_cos]; field_simp [hsin, hcos]
    rw [hc1, hc2]
  have hr₀ : r₀ = (1 / 2 : ℝ) • (t • u) + U := by
    have hUcoeff : (1 / 2 : ℝ) * (2 * Real.sin (θ / 2) ^ 2) + Real.cos (θ / 2) ^ 2 = 1 := by
      linarith [Real.sin_sq_add_cos_sq (θ / 2)]
    calc
      r₀ = (1 / 2 : ℝ) • δ - (‖q‖ ^ 2)⁻¹ • crossE δ q := rfl
      _ = (1 / 2 : ℝ) • (t • u + (2 * Real.sin (θ / 2) ^ 2) • U -
            (2 * Real.sin (θ / 2) * Real.cos (θ / 2)) • crossE u U) -
          (-(Real.sin (θ / 2) * Real.cos (θ / 2)) • crossE u U - Real.cos (θ / 2) ^ 2 • U) := by
            rw [hterm, hδ_half]
      _ = (1 / 2 : ℝ) • (t • u) +
            ((1 / 2 : ℝ) * (2 * Real.sin (θ / 2) ^ 2) + Real.cos (θ / 2) ^ 2) • U := by module
      _ = (1 / 2 : ℝ) • (t • u) + U := by rw [hUcoeff, one_smul]
  have hfU : f U = U + t • u := by
    have hshift : axisRotation W u θ = axisRotation U u θ := by
      conv_lhs => rw [show W = U + ⟪W, u⟫_ℝ • u by simp only [U]; abel]
      exact axisRotation_shift_origin U hu θ ⟪W, u⟫_ℝ
    simp only [f, hshift, AffineIsometryEquiv.coe_mul, Function.comp_apply, translation_apply,
      axisRotation_apply, sub_self, map_zero, zero_add]
  refine ⟨hr₀, by rw [hr₀, hfU, midpoint_eq_smul_add, invOf_eq_inv]; module, ?_⟩
  rw [hr₀, isCentralAxisPoint_iff, displacement_apply, AffineIsometryEquiv.coe_mul,
    Function.comp_apply, translation_apply, axisRotation_apply]
  have hsub : (1 / 2 : ℝ) • (t • u) + U - W = ((1 / 2 : ℝ) * t - ⟪W, u⟫_ℝ) • u := by
    simp only [U]; module
  rw [hsub, map_smul, rotLinear_self hu θ, ← hsub]; abel

/-- Symmetric central-axis equation `(r - r₀) × q = 0` and cotangent form of `r₀`. -/
theorem central_axis_iff_cross_r_sub_r0_eq_zero (W : E3) {u : E3} (hu : ‖u‖ = 1) (t : ℝ) {θ : ℝ}
    (hsin : Real.sin (θ / 2) ≠ 0) (hcos : Real.cos (θ / 2) ≠ 0) (r : E3) :
    let f := translation (t • u) * axisRotation W u θ
    let q := (2 * Real.tan (θ / 2)) • u
    let δ := displacement f 0
    let r₀ := (1 / 2 : ℝ) • δ - (‖q‖ ^ 2)⁻¹ • crossE δ q
    (IsCentralAxisPoint f u t r ↔ crossE (r - r₀) q = 0) ∧
      r₀ = (1 / 2 : ℝ) • δ - ((1 / 2 : ℝ) * Real.cot (θ / 2)) • crossE δ u := by
  intro f q δ r₀
  have htan : Real.tan (θ / 2) ≠ 0 := by
    rw [Real.tan_eq_sin_div_cos]; exact div_ne_zero hsin hcos
  have hr₀ : r₀ = (1 / 2 : ℝ) • (t • u) + (W - ⟪W, u⟫_ℝ • u) :=
    (r0_eq_half_t_add_U W hu t hsin hcos).1
  have hcross_eq : crossE r₀ q = crossE W q := by
    have h0 : crossE (r₀ - W) q = 0 := by
      rw [show r₀ - W = ((1 / 2 : ℝ) * t - ⟪W, u⟫_ℝ) • u by rw [hr₀]; module,
        show q = (2 * Real.tan (θ / 2)) • u from rfl, crossE_smul_left, crossE_smul_right,
        crossE_self, smul_zero, smul_zero]
    rw [crossE_sub_left] at h0; exact sub_eq_zero.mp h0
  constructor
  · have hca := (central_axis_eq_cross_eq_t W hu t hsin hcos r).1
    rw [hca]
    have hrew : t • u + crossE W q + crossE q r = t • u - crossE (r - r₀) q := by
      rw [← hcross_eq, crossE_sub_left r r₀ q, crossE_anticomm q r]; abel
    rw [hrew]
    exact ⟨fun h ↦ neg_eq_zero.mp (by simpa [sub_eq_add_neg] using congrArg (· - t • u) h),
      fun h ↦ by rw [h, sub_zero]⟩
  · have hqnorm : ‖q‖ ^ 2 = (2 * Real.tan (θ / 2)) ^ 2 := by
      simp only [q, norm_smul, hu, Real.norm_eq_abs, mul_one, sq_abs]
    change (1 / 2 : ℝ) • δ - (‖q‖ ^ 2)⁻¹ • crossE δ q = _
    rw [hqnorm, show q = (2 * Real.tan (θ / 2)) • u from rfl, crossE_smul_right, smul_smul]
    congr 2
    rw [← Real.cot_inv_eq_tan]
    have hcot : Real.cot (θ / 2) ≠ 0 := fun h0 ↦
      htan (by rw [← Real.cot_inv_eq_tan, h0, inv_zero])
    field_simp [hcot]

/-- General direction-projection equation of the central axis: `r` lies on the central axis if
and only if `⟪displacement f r, d⟫ = t * ⟪u, d⟫` for every direction `d : E3`. -/
theorem central_axis_iff_forall_dir (f : E3 ≃ᵃⁱ[ℝ] E3) (u : E3) (t : ℝ) (r : E3) :
    IsCentralAxisPoint f u t r ↔ ∀ d : E3, ⟪displacement f r, d⟫_ℝ = t * ⟪u, d⟫_ℝ := by
  rw [isCentralAxisPoint_iff]
  refine ⟨fun h d ↦ by rw [h, inner_smul_left, RCLike.conj_to_real], fun h ↦ ?_⟩
  have h0 : ⟪displacement f r - t • u, displacement f r - t • u⟫_ℝ = 0 := by
    rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, h _, sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)

/-! ### Section 17: Infinitesimal displacement and central axis -/

/-- Infinitesimal displacement formula: for `f ε = translation (ε • δ) * axisRotation 0 u (ε * θ)`,
the derivative of `ε ↦ displacement (f ε) r` at `0` is `δ + (θ • u) × r`. -/
theorem hasDerivAt_displacement_infinitesimal (δ u : E3) (θ : ℝ) (r : E3) :
    HasDerivAt
      (fun ε : ℝ ↦ displacement (translation (ε • δ) * axisRotation 0 u (ε * θ)) r)
      (δ + crossE (θ • u) r) 0 := by
  have h1 : HasDerivAt (fun ε : ℝ ↦ ε • δ) ((1 : ℝ) • δ) 0 :=
    (hasDerivAt_id (0 : ℝ)).smul_const δ
  have h2 : HasDerivAt (fun ε : ℝ ↦ rotLinear u (ε * θ) r) (crossE (θ • u) r) 0 := by
    have h := hasDerivAt_exp_smul_mulVec (θ • TauCeti.crossProductMatrix ℝ (ofE3 u)) r
    have hfun : (fun ε : ℝ ↦ toE3 (NormedSpace.exp (ε • (θ •
        TauCeti.crossProductMatrix ℝ (ofE3 u))) *ᵥ ofE3 r)) =
        fun ε : ℝ ↦ rotLinear u (ε * θ) r := by
      ext ε i; simp only [rotLinear_def, matrixToLinear_apply, rotMatrix_def, smul_smul]
    have hval : toE3 ((θ • TauCeti.crossProductMatrix ℝ (ofE3 u)) *ᵥ ofE3 r) =
        crossE (θ • u) r := by
      apply ofE3.injective
      simp only [ofE3_toE3, ofE3_crossE, Matrix.smul_mulVec, TauCeti.crossProductMatrix_mulVec,
        map_smul, LinearMap.smul_apply]
    rwa [hfun, hval] at h
  have hsum := (h1.fun_add h2).sub_const r
  have hfun : (fun ε : ℝ ↦ ε • δ + rotLinear u (ε * θ) r - r) =
      fun ε : ℝ ↦ displacement (translation (ε • δ) * axisRotation 0 u (ε * θ)) r := by
    ext ε
    simp only [displacement_apply, AffineIsometryEquiv.coe_mul, Function.comp_apply,
      translation_apply, axisRotation_apply, sub_zero, add_zero]
    rw [add_comm (ε • δ)]
  simpa only [one_smul, hfun] using hsum

/-- Infinitesimal central-axis condition: for unit `u`, the infinitesimal velocity `δ + (θ • u) × r`
is parallel to `u` if and only if `θ • r - u × δ` is parallel to `u`. -/
theorem infinitesimal_central_axis_iff {u : E3} (hu : ‖u‖ = 1) (δ r : E3) (θ : ℝ) :
    crossE (δ + crossE (θ • u) r) u = 0 ↔ crossE (θ • r - crossE u δ) u = 0 := by
  have heq : crossE (δ + crossE (θ • u) r) u = (θ • r - crossE u δ) - (θ * ⟪r, u⟫_ℝ) • u := by
    rw [crossE_add_left, crossE_smul_left, crossE_smul_left, crossE_crossE_left,
      real_inner_self_eq_norm_sq, hu, one_pow, one_smul, crossE_anticomm δ u, smul_sub, smul_smul]
    abel
  have hcc : crossE (crossE (δ + crossE (θ • u) r) u) u = crossE (θ • r - crossE u δ) u := by
    rw [heq, crossE_sub_left, crossE_smul_left, crossE_self, smul_zero, sub_zero]
  constructor
  · intro h; rw [← hcc, h, crossE_zero_left]
  · intro h
    rw [← hcc] at h
    have hback := crossE_crossE_left (crossE (δ + crossE (θ • u) r) u) u u
    rw [h, crossE_zero_left, inner_crossE_right, zero_smul, real_inner_self_eq_norm_sq, hu,
      one_pow, one_smul, zero_sub] at hback
    exact neg_eq_zero.mp hback.symm

/-- When `θ ≠ 0`, the infinitesimal central-axis condition states that `r - θ⁻¹ • (u × δ)` is
parallel to `u`. -/
theorem infinitesimal_central_axis_iff_inv {u : E3} (hu : ‖u‖ = 1) (δ r : E3) {θ : ℝ}
    (hθ : θ ≠ 0) :
    crossE (δ + crossE (θ • u) r) u = 0 ↔ crossE (r - θ⁻¹ • crossE u δ) u = 0 := by
  rw [infinitesimal_central_axis_iff hu δ r θ,
    show θ • r - crossE u δ = θ • (r - θ⁻¹ • crossE u δ) by
      rw [smul_sub, smul_smul, mul_inv_cancel₀ hθ, one_smul],
    crossE_smul_left, smul_eq_zero]
  exact ⟨fun h ↦ h.resolve_left hθ, Or.inr⟩

/-! ### Sections 18, 18.1, & 18.2: Self-substitution Rodrigues formula and rational matrix -/

/-- Squared norm and orthogonality relations for `Δ - δ` relative to `u` and
`ω' = dispMidpoint f r - (1 / 2) • δ`. -/
theorem displacement_sub_origin_norm_sq_and_perp (W : E3) {u : E3} (hu : ‖u‖ = 1) (t : ℝ) {θ : ℝ}
    (hcos : Real.cos (θ / 2) ≠ 0) (r : E3) :
    let f := translation (t • u) * axisRotation W u θ
    let δ := displacement f 0
    let ω' := dispMidpoint f r - (1 / 2 : ℝ) • δ
    ‖displacement f r - δ‖ ^ 2 = 4 * Real.tan (θ / 2) ^ 2 * (‖ω'‖ ^ 2 - ⟪ω', u⟫_ℝ ^ 2) ∧
      ⟪displacement f r - δ, u⟫_ℝ = 0 ∧
      ⟪displacement f r - δ, ω'⟫_ℝ = 0 := by
  intro f δ ω'
  have hdiff : displacement f r - δ = (2 * Real.tan (θ / 2)) • crossE u ω' := by
    have h := displacement_eq_origin_midpoint_formula W hu t hcos r
    dsimp only at h
    rw [crossE_smul_left] at h
    exact sub_eq_of_eq_add' h
  refine ⟨?_, ?_, ?_⟩
  · rw [hdiff, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_crossE_sq, hu, one_pow,
      one_mul, real_inner_comm u ω']; ring
  · rw [hdiff, inner_smul_left, inner_crossE_left, mul_zero]
  · rw [hdiff, inner_smul_left, inner_crossE_right, mul_zero]

/-- Self-substitution derivation of the finite displacement formula:
(1) `Δ - δ = (2 tan(θ / 2)) • (u × r) + tan(θ / 2) • (u × (Δ - δ))`,
(2) `Δ = δ + sin θ • (u × r) + (2 sin²(θ / 2)) • (⟪r, u⟫ • u - r)`. -/
theorem displacement_self_substitution_eq (W : E3) {u : E3} (hu : ‖u‖ = 1) (t : ℝ) {θ : ℝ}
    (hcos : Real.cos (θ / 2) ≠ 0) (r : E3) :
    let f := translation (t • u) * axisRotation W u θ
    let δ := displacement f 0
    displacement f r - δ =
        (2 * Real.tan (θ / 2)) • crossE u r +
          Real.tan (θ / 2) • crossE u (displacement f r - δ) ∧
      displacement f r =
        δ + Real.sin θ • crossE u r + (2 * Real.sin (θ / 2) ^ 2) • (⟪r, u⟫_ℝ • u - r) := by
  intro f δ
  have h1 : displacement f r - δ =
      (2 * Real.tan (θ / 2)) • crossE u r +
        Real.tan (θ / 2) • crossE u (displacement f r - δ) := by
    have h := displacement_eq_origin_midpoint_formula W hu t hcos r
    dsimp only at h
    have hmid : dispMidpoint f r - (1 / 2 : ℝ) • δ = r + (1 / 2 : ℝ) • (displacement f r - δ) := by
      rw [dispMidpoint_eq_add_half]; module
    have h' : displacement f r = δ + crossE ((2 * Real.tan (θ / 2)) • u)
        (dispMidpoint f r - (1 / 2 : ℝ) • δ) := h
    rw [hmid, crossE_smul_left, crossE_add_right, crossE_smul_right, smul_add, smul_smul,
      show 2 * Real.tan (θ / 2) * (1 / 2 : ℝ) = Real.tan (θ / 2) by ring] at h'
    exact sub_eq_of_eq_add' h'
  refine ⟨h1, ?_⟩
  have hperp : ⟪u, displacement f r - δ⟫_ℝ = 0 := by
    have hp := (displacement_sub_origin_norm_sq_and_perp W hu t hcos r).2.1
    rw [real_inner_comm]; exact hp
  have hcross : crossE u (displacement f r - δ) =
      (2 * Real.tan (θ / 2)) • (⟪r, u⟫_ℝ • u - r) -
        Real.tan (θ / 2) • (displacement f r - δ) := by
    conv_lhs => rw [h1]
    rw [crossE_add_right, crossE_smul_right, crossE_smul_right, crossE_crossE, crossE_crossE,
      real_inner_self_eq_norm_sq, hu, one_pow, one_smul, hperp, zero_smul, zero_sub, smul_neg,
      real_inner_comm u r]; module
  have hcomb : (1 + Real.tan (θ / 2) ^ 2) • (displacement f r - δ) =
      (2 * Real.tan (θ / 2)) • crossE u r +
        (2 * Real.tan (θ / 2) ^ 2) • (⟪r, u⟫_ℝ • u - r) := by
    have hsub := h1
    rw [hcross, smul_sub, smul_smul, smul_smul] at hsub
    have hadd : (displacement f r - δ) +
        (Real.tan (θ / 2) * Real.tan (θ / 2)) • (displacement f r - δ) =
        (2 * Real.tan (θ / 2)) • crossE u r +
          (Real.tan (θ / 2) * (2 * Real.tan (θ / 2))) • (⟪r, u⟫_ℝ • u - r) := by
      conv_lhs => arg 1; rw [hsub]
      abel
    simpa only [← sq, show Real.tan (θ / 2) * (2 * Real.tan (θ / 2)) =
      2 * Real.tan (θ / 2) ^ 2 by ring, add_smul, one_smul] using hadd
  have hscale := congrArg (fun v : E3 ↦ Real.cos (θ / 2) ^ 2 • v) hcomb
  rw [smul_smul, one_add_tan_half_sq hcos, mul_inv_cancel₀ (pow_ne_zero 2 hcos), one_smul,
    smul_add, smul_smul, smul_smul] at hscale
  have hc1 : Real.cos (θ / 2) ^ 2 * (2 * Real.tan (θ / 2)) = Real.sin θ := by
    rw [← two_mul_sin_half_cos_half, Real.tan_eq_sin_div_cos]; field_simp [hcos]
  have hc2 : Real.cos (θ / 2) ^ 2 * (2 * Real.tan (θ / 2) ^ 2) = 2 * Real.sin (θ / 2) ^ 2 := by
    rw [Real.tan_eq_sin_div_cos, div_pow]; field_simp [hcos]
  rw [hc1, hc2] at hscale
  rw [add_assoc]
  exact eq_add_of_sub_eq' hscale

/-- Rational displacement formula in terms of `δ` and `q = (2 tan(θ / 2)) • u` (with the inverse
denominator `(1 + (1 / 4) * ‖q‖²)⁻¹`). -/
theorem displacement_rational_formula (W : E3) {u : E3} (hu : ‖u‖ = 1) (t : ℝ) {θ : ℝ}
    (hcos : Real.cos (θ / 2) ≠ 0) (r : E3) :
    let f := translation (t • u) * axisRotation W u θ
    let q := (2 * Real.tan (θ / 2)) • u
    let δ := displacement f 0
    displacement f r =
      δ + (1 + (1 / 4 : ℝ) * ‖q‖ ^ 2)⁻¹ •
        (crossE q r + (1 / 2 : ℝ) • (⟪q, r⟫_ℝ • q - ‖q‖ ^ 2 • r)) := by
  intro f q δ
  have h2 := (displacement_self_substitution_eq W hu t hcos r).2
  have hqnorm : ‖q‖ ^ 2 = 4 * Real.tan (θ / 2) ^ 2 := by
    simp only [q, norm_smul, hu, Real.norm_eq_abs, mul_one, mul_pow, sq_abs]; ring
  have hden : (1 + (1 / 4 : ℝ) * ‖q‖ ^ 2)⁻¹ = Real.cos (θ / 2) ^ 2 := by
    rw [hqnorm, show 1 + (1 / 4 : ℝ) * (4 * Real.tan (θ / 2) ^ 2) =
      1 + Real.tan (θ / 2) ^ 2 by ring, one_add_tan_half_sq hcos, inv_inv]
  have hproj : ⟪q, r⟫_ℝ • q - (4 * Real.tan (θ / 2) ^ 2) • r =
      (4 * Real.tan (θ / 2) ^ 2) • (⟪r, u⟫_ℝ • u - r) := by
    simp only [q, inner_smul_left, RCLike.conj_to_real, real_inner_comm u r]; module
  have hc1 : Real.cos (θ / 2) ^ 2 * (2 * Real.tan (θ / 2)) = Real.sin θ := by
    rw [← two_mul_sin_half_cos_half, Real.tan_eq_sin_div_cos]; field_simp [hcos]
  have hc2 : Real.cos (θ / 2) ^ 2 * (1 / 2 : ℝ) * (4 * Real.tan (θ / 2) ^ 2) =
      2 * Real.sin (θ / 2) ^ 2 := by
    rw [Real.tan_eq_sin_div_cos, div_pow]; field_simp [hcos]; ring
  change displacement f r = _
  rw [h2, hden, hqnorm, show crossE q r = (2 * Real.tan (θ / 2)) • crossE u r by
      simp only [q, crossE_smul_left], hproj, smul_add, smul_smul, smul_smul, smul_smul,
    hc1, hc2, add_assoc]

/-- Three-part decomposition `M = M₁ + M₂ + M₃` of Rodrigues's rational rotation matrix and its
explicit nine-entry formula in terms of `q = (m, n, p)`. -/
theorem rodriguesRationalMatrix_decomp_three_parts (q : Fin 3 → ℝ) :
    let m := q 0
    let n := q 1
    let p := q 2
    let D := 1 + (q ⬝ᵥ q) / 4
    let M₁ : Matrix (Fin 3) (Fin 3) ℝ := ((1 - (q ⬝ᵥ q) / 4) / D) • (1 : Matrix (Fin 3) (Fin 3) ℝ)
    let M₂ : Matrix (Fin 3) (Fin 3) ℝ := D⁻¹ • ((1 / 2 : ℝ) • Matrix.vecMulVec q q)
    let M₃ : Matrix (Fin 3) (Fin 3) ℝ := D⁻¹ • TauCeti.crossProductMatrix ℝ q
    rodriguesRationalMatrix q = M₁ + M₂ + M₃ ∧
      rodriguesRationalMatrix q =
        (1 + (m ^ 2 + n ^ 2 + p ^ 2) / 4)⁻¹ •
          !![1 + (m ^ 2 - n ^ 2 - p ^ 2) / 4, m * n / 2 - p, p * m / 2 + n;
             m * n / 2 + p, 1 + (n ^ 2 - p ^ 2 - m ^ 2) / 4, n * p / 2 - m;
             p * m / 2 - n, n * p / 2 + m, 1 + (p ^ 2 - m ^ 2 - n ^ 2) / 4] := by
  intro m n p D M₁ M₂ M₃
  constructor
  · rw [rodriguesRationalMatrix_def, smul_add, smul_add, smul_smul]
    simp only [M₁, M₂, M₃, D, div_eq_inv_mul]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rodriguesRationalMatrix_def, m, n, p, dotProduct, Fin.sum_univ_three,
        Matrix.vecMulVec_apply, TauCeti.crossProductMatrix_apply] <;>
      ring

/-- Trigonometric identities reducing the three coefficients of Rodrigues's rational matrix for
`q = (2 tan(θ / 2)) • u` (`‖u‖ = 1`, `cos(θ / 2) ≠ 0`) to Rodrigues's rotation formula. -/
theorem rodriguesRationalMatrix_trig_reduction {u : E3} (hu : ‖u‖ = 1) {θ : ℝ}
    (hcos : Real.cos (θ / 2) ≠ 0) (r : E3) :
    let q := (2 * Real.tan (θ / 2)) • u
    (1 - ‖q‖ ^ 2 / 4) / (1 + ‖q‖ ^ 2 / 4) = Real.cos θ ∧
      (1 / 2 : ℝ) * ‖q‖ ^ 2 / (1 + ‖q‖ ^ 2 / 4) = 1 - Real.cos θ ∧
      (1 + ‖q‖ ^ 2 / 4)⁻¹ • q = Real.sin θ • u ∧
      toE3 (rodriguesRationalMatrix (ofE3 q) *ᵥ ofE3 r) =
        Real.cos θ • r + ((1 - Real.cos θ) * ⟪u, r⟫_ℝ) • u + Real.sin θ • crossE u r := by
  intro q
  have hqnorm : ‖q‖ ^ 2 / 4 = Real.tan (θ / 2) ^ 2 := by
    simp only [q, norm_smul, hu, Real.norm_eq_abs, mul_one, mul_pow, sq_abs]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hqnorm, one_add_tan_half_sq hcos, Real.tan_eq_sin_div_cos, div_pow,
      cos_eq_cos_half_sq_sub_sin_half_sq θ]; field_simp [hcos]
  · rw [hqnorm, show (1 / 2 : ℝ) * ‖q‖ ^ 2 = 2 * Real.tan (θ / 2) ^ 2 by linarith,
      one_add_tan_half_sq hcos, Real.tan_eq_sin_div_cos, div_pow, ← two_mul_sin_half_sq]
    field_simp [hcos]
  · rw [hqnorm, one_add_tan_half_sq hcos, inv_inv]; simp only [q, smul_smul]; congr 1
    rw [← two_mul_sin_half_cos_half, Real.tan_eq_sin_div_cos]; field_simp [hcos]
  · have hu' : ofE3 u ⬝ᵥ ofE3 u = 1 := norm_eq_one_iff_dotProduct_self.mp hu
    rw [show ofE3 q = (2 * Real.tan (θ / 2)) • ofE3 u from map_smul ofE3 _ u,
      rodriguesRationalMatrix_two_tan_half hu' hcos]
    apply ofE3.injective
    rw [ofE3_toE3, rotMatrix_mulVec_of_unit hu' θ (ofE3 r), map_add, map_add, map_smul, map_smul,
      map_smul, ofE3_crossE, inner_eq_dotProduct]; abel

/-! ### Section 19: Analytic composition of two intersecting rotations -/

private lemma rodriguesRationalMatrix_midpoint_iff (q r r' : Fin 3 → ℝ) :
    r' = rodriguesRationalMatrix q *ᵥ r ↔ r' - r = q ⨯₃ ((1 / 2 : ℝ) • (r + r')) := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := -(1 / 2 : ℝ) • TauCeti.crossProductMatrix ℝ q
  have hU : IsUnit (1 + A) := Matrix.isUnit_one_add_of_mem_skewAdjoint (by
    rw [Matrix.mem_skewAdjoint_matrix_iff]
    simp [A, Matrix.transpose_smul, TauCeti.transpose_crossProductMatrix])
  have hmul : (1 + A) * rodriguesRationalMatrix q = 1 - A := by
    have hden : 1 + (q ⬝ᵥ q) / 4 ≠ 0 := ne_of_gt (one_add_dotProduct_div_four_pos q)
    ext i j
    simp only [rodriguesRationalMatrix_def, A, Matrix.mul_apply, Matrix.smul_apply,
      Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.vecMulVec_apply,
      TauCeti.crossProductMatrix_apply, dotProduct, Fin.sum_univ_three, smul_eq_mul]
    fin_cases i <;> fin_cases j <;> simp <;> field_simp [hden] <;> ring
  have hlin : (1 + A) *ᵥ r' = (1 - A) *ᵥ r ↔ r' - r = q ⨯₃ ((1 / 2 : ℝ) • (r + r')) := by
    have hA : ∀ v : Fin 3 → ℝ, A *ᵥ v = -((1 / 2 : ℝ) • (q ⨯₃ v)) := fun v ↦ by
      simp [A, Matrix.neg_mulVec, Matrix.smul_mulVec, TauCeti.crossProductMatrix_mulVec]
    rw [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.one_mulVec, hA r', hA r,
      map_smul, map_add, smul_add]
    constructor
    · intro h; ext i; have hi := congrFun h i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
      linarith
    · intro h; ext i; have hi := congrFun h i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
      linarith
  rw [← hlin]
  refine ⟨fun h ↦ by rw [h, Matrix.mulVec_mulVec, hmul], fun h ↦ ?_⟩
  have hinv : (1 + A)⁻¹ * (1 + A) = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hU)
  have h1 := congrArg (fun v ↦ (1 + A)⁻¹ *ᵥ v) h
  have h2 : (1 + A)⁻¹ * (1 - A) = rodriguesRationalMatrix q := by
    rw [← hmul, ← Matrix.mul_assoc, hinv, Matrix.one_mul]
  rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec, h2] at h1

/-- Rodrigues's vector composition law for two intersecting rotations:
(1) midpoint elimination yields `Δ = Q ⨯₃ ω` directly from `Δ' = q' ⨯₃ ω'`, `Δ'' = q'' ⨯₃ ω''`,
`ω' = ω - (1 / 2) • Δ''`, `ω'' = ω + (1 / 2) • Δ'`, and `Δ = Δ' + Δ''`;
(2) exact matrix product identity `rodriguesRationalMatrix Q =
rodriguesRationalMatrix q'' * rodriguesRationalMatrix q'`. -/
theorem rodrigues_vec_composition (q' q'' : Fin 3 → ℝ)
    (hden : 1 - (1 / 4 : ℝ) * (q' ⬝ᵥ q'') ≠ 0) :
    let Q := (1 - (1 / 4 : ℝ) * (q' ⬝ᵥ q''))⁻¹ • (q' + q'' + (1 / 2 : ℝ) • (q'' ⨯₃ q'))
    (∀ ω ω' ω'' Δ' Δ'' Δ : Fin 3 → ℝ,
      Δ' = q' ⨯₃ ω' → Δ'' = q'' ⨯₃ ω'' →
      ω' = ω - (1 / 2 : ℝ) • Δ'' → ω'' = ω + (1 / 2 : ℝ) • Δ' →
      Δ = Δ' + Δ'' → Δ = Q ⨯₃ ω) ∧
      rodriguesRationalMatrix Q = rodriguesRationalMatrix q'' * rodriguesRationalMatrix q' := by
  intro Q
  have hstep : ∀ ω ω' ω'' Δ' Δ'' Δ : Fin 3 → ℝ,
      Δ' = q' ⨯₃ ω' → Δ'' = q'' ⨯₃ ω'' →
      ω' = ω - (1 / 2 : ℝ) • Δ'' → ω'' = ω + (1 / 2 : ℝ) • Δ' →
      Δ = Δ' + Δ'' → Δ = Q ⨯₃ ω := by
    intro ω ω' ω'' Δ' Δ'' Δ hΔ' hΔ'' hω' hω'' hΔ
    have hq'Δ' : q' ⬝ᵥ Δ' = 0 := by rw [hΔ', dot_self_cross]
    have hq''Δ'' : q'' ⬝ᵥ Δ'' = 0 := by rw [hΔ'', dot_self_cross]
    have h1 : Δ' = q' ⨯₃ ω - (1 / 2 : ℝ) • (q' ⨯₃ Δ'') := by
      rw [hΔ', hω', map_sub, map_smul]
    have h2 : Δ'' = q'' ⨯₃ ω + (1 / 2 : ℝ) • (q'' ⨯₃ Δ') := by
      rw [hΔ'', hω'', map_add, map_smul]
    have hcc1 : q' ⨯₃ (q'' ⨯₃ Δ') = -(q' ⬝ᵥ q'') • Δ' := by
      rw [cross_cross_eq_smul_sub_smul', hq'Δ', zero_smul, zero_sub, dotProduct_comm, neg_smul]
    have hcc2 : q'' ⨯₃ (q' ⨯₃ Δ'') = -(q' ⬝ᵥ q'') • Δ'' := by
      rw [cross_cross_eq_smul_sub_smul', hq''Δ'', zero_smul, zero_sub, neg_smul]
    have hs1 : Δ' = q' ⨯₃ ω - (1 / 2 : ℝ) • (q' ⨯₃ (q'' ⨯₃ ω)) +
        ((1 / 4 : ℝ) * (q' ⬝ᵥ q'')) • Δ' := by
      conv_lhs => rw [h1, h2]
      rw [map_add, map_smul, hcc1]; module
    have hs2 : Δ'' = q'' ⨯₃ ω + (1 / 2 : ℝ) • (q'' ⨯₃ (q' ⨯₃ ω)) +
        ((1 / 4 : ℝ) * (q' ⬝ᵥ q'')) • Δ'' := by
      conv_lhs => rw [h2, h1]
      rw [map_sub, map_smul, hcc2]; module
    have hjac : q'' ⨯₃ (q' ⨯₃ ω) - q' ⨯₃ (q'' ⨯₃ ω) = (q'' ⨯₃ q') ⨯₃ ω := by
      have hj := jacobi_cross q'' q' ω
      have ha1 : ω ⨯₃ q'' = -(q'' ⨯₃ ω) := (cross_anticomm q'' ω).symm
      have ha2 : ω ⨯₃ (q'' ⨯₃ q') = -((q'' ⨯₃ q') ⨯₃ ω) := (cross_anticomm (q'' ⨯₃ q') ω).symm
      rw [ha1, map_neg, ha2] at hj
      exact eq_of_sub_eq_zero (by rw [← hj]; abel)
    have hsum : (1 - (1 / 4 : ℝ) * (q' ⬝ᵥ q'')) • Δ =
        (q' + q'' + (1 / 2 : ℝ) • (q'' ⨯₃ q')) ⨯₃ ω := by
      have hadd : Δ = (q' ⨯₃ ω + q'' ⨯₃ ω) + (1 / 2 : ℝ) • ((q'' ⨯₃ q') ⨯₃ ω) +
          ((1 / 4 : ℝ) * (q' ⬝ᵥ q'')) • Δ := by
        rw [← hjac]
        calc
          Δ = Δ' + Δ'' := hΔ
          _ = (q' ⨯₃ ω - (1 / 2 : ℝ) • (q' ⨯₃ (q'' ⨯₃ ω)) + ((1 / 4 : ℝ) * (q' ⬝ᵥ q'')) • Δ') +
              (q'' ⨯₃ ω + (1 / 2 : ℝ) • (q'' ⨯₃ (q' ⨯₃ ω)) +
                ((1 / 4 : ℝ) * (q' ⬝ᵥ q'')) • Δ'') := by rw [← hs1, ← hs2]
          _ = _ := by rw [hΔ]; module
      have hcross_lhs : (q' + q'' + (1 / 2 : ℝ) • (q'' ⨯₃ q')) ⨯₃ ω =
          (q' ⨯₃ ω + q'' ⨯₃ ω) + (1 / 2 : ℝ) • ((q'' ⨯₃ q') ⨯₃ ω) := by simp [map_add, map_smul]
      rw [hcross_lhs]
      calc
        (1 - (1 / 4 : ℝ) * (q' ⬝ᵥ q'')) • Δ = Δ - ((1 / 4 : ℝ) * (q' ⬝ᵥ q'')) • Δ := by module
        _ = (q' ⨯₃ ω + q'' ⨯₃ ω) + (1 / 2 : ℝ) • ((q'' ⨯₃ q') ⨯₃ ω) := by
            conv_lhs => arg 1; rw [hadd]
            abel
    have hmul := congrArg (fun v : Fin 3 → ℝ ↦ (1 - (1 / 4 : ℝ) * (q' ⬝ᵥ q''))⁻¹ • v) hsum
    rw [smul_smul, inv_mul_cancel₀ hden, one_smul] at hmul
    simpa only [Q, LinearMap.smul_apply, map_smul] using hmul
  refine ⟨hstep, Matrix.ext_of_mulVec_single fun j ↦ ?_⟩
  let r : Fin 3 → ℝ := Pi.single j 1
  let r₁ := rodriguesRationalMatrix q' *ᵥ r
  let r₂ := rodriguesRationalMatrix q'' *ᵥ r₁
  have hmid : r₂ - r = Q ⨯₃ ((1 / 2 : ℝ) • (r + r₂)) :=
    hstep ((1 / 2 : ℝ) • (r + r₂)) ((1 / 2 : ℝ) • (r + r₁)) ((1 / 2 : ℝ) • (r₁ + r₂))
      (r₁ - r) (r₂ - r₁) (r₂ - r)
      ((rodriguesRationalMatrix_midpoint_iff q' r r₁).mp rfl)
      ((rodriguesRationalMatrix_midpoint_iff q'' r₁ r₂).mp rfl)
      (by module) (by module) (by abel)
  simpa only [r₂, r₁, Matrix.mulVec_mulVec] using
    ((rodriguesRationalMatrix_midpoint_iff Q r r₂).mpr hmid).symm

/-- Perfect-square identity `‖N‖² + D² = (cos²(θ' / 2) cos²(θ'' / 2))⁻¹` eliminating radicals in
the composition of two rotations. -/
theorem rodrigues_perfect_square_identity {u' u'' : E3} (hu' : ‖u'‖ = 1) (hu'' : ‖u''‖ = 1)
    {θ' θ'' : ℝ} (hcos' : Real.cos (θ' / 2) ≠ 0) (hcos'' : Real.cos (θ'' / 2) ≠ 0) :
    let t' := Real.tan (θ' / 2)
    let t'' := Real.tan (θ'' / 2)
    let N := t' • u' + t'' • u'' + (t' * t'') • crossE u'' u'
    let D := 1 - t' * t'' * ⟪u', u''⟫_ℝ
    ‖N‖ ^ 2 + D ^ 2 = (Real.cos (θ' / 2) ^ 2 * Real.cos (θ'' / 2) ^ 2)⁻¹ := by
  intro t' t'' N D
  have horth : ⟪t' • u' + t'' • u'', (t' * t'') • crossE u'' u'⟫_ℝ = 0 := by
    rw [inner_add_left, inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right,
      inner_crossE_self, inner_self_crossE]; simp
  have hNsq : ‖N‖ ^ 2 = t' ^ 2 + t'' ^ 2 + 2 * t' * t'' * ⟪u', u''⟫_ℝ +
      t' ^ 2 * t'' ^ 2 * (1 - ⟪u', u''⟫_ℝ ^ 2) := by
    simp only [N]
    rw [norm_add_sq_real, horth, mul_zero, add_zero, norm_add_sq_real, norm_smul, norm_smul,
      norm_smul, hu', hu'', Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, mul_one, mul_one,
      mul_pow, sq_abs, sq_abs, sq_abs, inner_smul_left, inner_smul_right, norm_crossE_sq, hu',
      hu'', one_pow, mul_one, real_inner_comm u'' u']
    simp only [RCLike.conj_to_real]; ring
  rw [hNsq]; dsimp only [D]
  rw [show (t' ^ 2 + t'' ^ 2 + 2 * t' * t'' * ⟪u', u''⟫_ℝ +
      t' ^ 2 * t'' ^ 2 * (1 - ⟪u', u''⟫_ℝ ^ 2)) + (1 - t' * t'' * ⟪u', u''⟫_ℝ) ^ 2 =
      (1 + t' ^ 2) * (1 + t'' ^ 2) by ring,
    one_add_tan_half_sq hcos', one_add_tan_half_sq hcos'', mul_inv]

/-- Euler–Rodrigues half-angle quaternion composition law for arbitrary unit axes `u', u''` and
arbitrary angles `θ', θ''` (right-handed convention). -/
theorem euler_rodrigues_half_angle_composition {u' u'' : Fin 3 → ℝ} (hu' : u' ⬝ᵥ u' = 1)
    (hu'' : u'' ⬝ᵥ u'' = 1) (θ' θ'' : ℝ) :
    let c := Real.cos (θ' / 2) * Real.cos (θ'' / 2) -
      Real.sin (θ' / 2) * Real.sin (θ'' / 2) * (u' ⬝ᵥ u'')
    let v := (Real.sin (θ' / 2) * Real.cos (θ'' / 2)) • u' +
      (Real.cos (θ' / 2) * Real.sin (θ'' / 2)) • u'' +
      (Real.sin (θ' / 2) * Real.sin (θ'' / 2)) • (u'' ⨯₃ u')
    c ^ 2 + v ⬝ᵥ v = 1 ∧
      rotMatrix u'' θ'' * rotMatrix u' θ' = Quaternion.toSO3 (star ⟨c, v 0, v 1, v 2⟩) := by
  intro c v
  let p₁ : Quaternion ℝ := ⟨Real.cos (θ' / 2), Real.sin (θ' / 2) * u' 0,
    Real.sin (θ' / 2) * u' 1, Real.sin (θ' / 2) * u' 2⟩
  let p₂ : Quaternion ℝ := ⟨Real.cos (θ'' / 2), Real.sin (θ'' / 2) * u'' 0,
    Real.sin (θ'' / 2) * u'' 1, Real.sin (θ'' / 2) * u'' 2⟩
  have hp₁ : p₁.normSq = 1 := by
    rw [Quaternion.normSq_def']
    have hdot : u' 0 * u' 0 + u' 1 * u' 1 + u' 2 * u' 2 = 1 := by
      simpa [dotProduct, Fin.sum_univ_three] using hu'
    simp only [p₁]; nlinarith [Real.cos_sq_add_sin_sq (θ' / 2)]
  have hp₂ : p₂.normSq = 1 := by
    rw [Quaternion.normSq_def']
    have hdot : u'' 0 * u'' 0 + u'' 1 * u'' 1 + u'' 2 * u'' 2 = 1 := by
      simpa [dotProduct, Fin.sum_univ_three] using hu''
    simp only [p₂]; nlinarith [Real.cos_sq_add_sin_sq (θ'' / 2)]
  have hprod : p₂ * p₁ = ⟨c, v 0, v 1, v 2⟩ := by
    ext <;> simp [p₁, p₂, c, v, dotProduct, Fin.sum_univ_three] <;> ring
  have hnorm : c ^ 2 + v ⬝ᵥ v = 1 := by
    have h1 : (p₂ * p₁).normSq = 1 := by rw [map_mul, hp₂, hp₁, mul_one]
    rw [hprod, Quaternion.normSq_eq_re_sq_add_dotProduct_imVec] at h1
    simpa only [show Quaternion.imVec (⟨c, v 0, v 1, v 2⟩ : Quaternion ℝ) = v by
      ext i; fin_cases i <;> rfl] using h1
  refine ⟨hnorm, ?_⟩
  have hrot₁ : Quaternion.toSO3 (star p₁) = rotMatrix u' θ' := by
    rw [Quaternion.toSO3_star, Quaternion.toSO3_cos_sin_half hu' θ', ← neg_smul, ← rotMatrix_def,
      rotMatrix_neg, Matrix.transpose_transpose]
  have hrot₂ : Quaternion.toSO3 (star p₂) = rotMatrix u'' θ'' := by
    rw [Quaternion.toSO3_star, Quaternion.toSO3_cos_sin_half hu'' θ'', ← neg_smul, ← rotMatrix_def,
      rotMatrix_neg, Matrix.transpose_transpose]
  rw [← hprod, star_mul, Quaternion.toSO3_mul_of_normSq_eq_one
    (by rw [Quaternion.normSq_star, hp₁]) (by rw [Quaternion.normSq_star, hp₂]), hrot₁, hrot₂]

/-- Left-handed Euler–Rodrigues half-angle quaternion composition law matching Rodrigues's
left-handed rotation convention (`rotMatrix u'' (-θ'') * rotMatrix u' (-θ')`). -/
theorem euler_rodrigues_half_angle_composition_lh {u' u'' : Fin 3 → ℝ} (hu' : u' ⬝ᵥ u' = 1)
    (hu'' : u'' ⬝ᵥ u'' = 1) (θ' θ'' : ℝ) :
    let c := Real.cos (θ' / 2) * Real.cos (θ'' / 2) -
      Real.sin (θ' / 2) * Real.sin (θ'' / 2) * (u' ⬝ᵥ u'')
    let v := (Real.sin (θ' / 2) * Real.cos (θ'' / 2)) • u' +
      (Real.cos (θ' / 2) * Real.sin (θ'' / 2)) • u'' +
      (Real.sin (θ' / 2) * Real.sin (θ'' / 2)) • (u' ⨯₃ u'')
    c ^ 2 + v ⬝ᵥ v = 1 ∧
      rotMatrix u'' (-θ'') * rotMatrix u' (-θ') = Quaternion.toSO3 ⟨c, v 0, v 1, v 2⟩ := by
  intro c v
  have h := euler_rodrigues_half_angle_composition hu' hu'' (-θ') (-θ'')
  dsimp only at h
  have hc : Real.cos (-θ' / 2) * Real.cos (-θ'' / 2) -
      Real.sin (-θ' / 2) * Real.sin (-θ'' / 2) * (u' ⬝ᵥ u'') = c := by
    simp [c, neg_div]
  have hv : (Real.sin (-θ' / 2) * Real.cos (-θ'' / 2)) • u' +
      (Real.cos (-θ' / 2) * Real.sin (-θ'' / 2)) • u'' +
      (Real.sin (-θ' / 2) * Real.sin (-θ'' / 2)) • (u'' ⨯₃ u') = -v := by
    have hanti : u'' ⨯₃ u' = -(u' ⨯₃ u'') := (cross_anticomm u' u'').symm
    simp only [v, neg_div, Real.cos_neg, Real.sin_neg, neg_mul, mul_neg, neg_neg, hanti, smul_neg]
    module
  rw [hc, hv] at h
  refine ⟨by simpa only [dotProduct_neg, neg_dotProduct, neg_neg] using h.1, ?_⟩
  rw [h.2]; congr 1; ext <;> simp

/-- Adapted-frame composition identities for `u' = ![1, 0, 0]` and `u'' = ![cos ν, sin ν, 0]`:
component formulas, inner product with `u''`, both symmetric expansions of `v ⬝ᵥ v = 1 - c²`,
and the half-angle sine-law squared identities. -/
theorem adapted_frame_composition_identities (θ' θ'' ν : ℝ) :
    let u' : Fin 3 → ℝ := ![1, 0, 0]
    let u'' : Fin 3 → ℝ := ![Real.cos ν, Real.sin ν, 0]
    let c := Real.cos (θ' / 2) * Real.cos (θ'' / 2) -
      Real.sin (θ' / 2) * Real.sin (θ'' / 2) * (u' ⬝ᵥ u'')
    let v := (Real.sin (θ' / 2) * Real.cos (θ'' / 2)) • u' +
      (Real.cos (θ' / 2) * Real.sin (θ'' / 2)) • u'' +
      (Real.sin (θ' / 2) * Real.sin (θ'' / 2)) • (u'' ⨯₃ u')
    let vLH := (Real.sin (θ' / 2) * Real.cos (θ'' / 2)) • u' +
      (Real.cos (θ' / 2) * Real.sin (θ'' / 2)) • u'' +
      (Real.sin (θ' / 2) * Real.sin (θ'' / 2)) • (u' ⨯₃ u'')
    (v 0 = Real.sin (θ' / 2) * Real.cos (θ'' / 2) +
        Real.cos (θ' / 2) * Real.sin (θ'' / 2) * Real.cos ν ∧
      v 1 = Real.cos (θ' / 2) * Real.sin (θ'' / 2) * Real.sin ν ∧
      v 2 = -(Real.sin (θ' / 2) * Real.sin (θ'' / 2) * Real.sin ν) ∧
      vLH 2 = Real.sin (θ' / 2) * Real.sin (θ'' / 2) * Real.sin ν) ∧
      v ⬝ᵥ u'' = Real.cos (θ' / 2) * Real.sin (θ'' / 2) +
        Real.sin (θ' / 2) * Real.cos (θ'' / 2) * Real.cos ν ∧
      (v ⬝ᵥ v = 1 - c ^ 2 ∧
        v ⬝ᵥ v = Real.sin (θ' / 2) ^ 2 * Real.sin ν ^ 2 +
          (Real.sin (θ'' / 2) * Real.cos (θ' / 2) +
            Real.sin (θ' / 2) * Real.cos (θ'' / 2) * Real.cos ν) ^ 2 ∧
        v ⬝ᵥ v = Real.sin (θ'' / 2) ^ 2 * Real.sin ν ^ 2 +
          (Real.sin (θ' / 2) * Real.cos (θ'' / 2) +
            Real.sin (θ'' / 2) * Real.cos (θ' / 2) * Real.cos ν) ^ 2) ∧
      (v 1 ^ 2 + v 2 ^ 2 = Real.sin (θ'' / 2) ^ 2 * Real.sin ν ^ 2 ∧
        v ⬝ᵥ v - (v ⬝ᵥ u'') ^ 2 = Real.sin (θ' / 2) ^ 2 * Real.sin ν ^ 2) := by
  intro u' u'' c v vLH
  have hu' : u' ⬝ᵥ u' = 1 := by simp [u']
  have hu'' : u'' ⬝ᵥ u'' = 1 := by
    rw [show u'' ⬝ᵥ u'' = Real.cos ν * Real.cos ν + Real.sin ν * Real.sin ν + 0 * 0 from
      dot_vec3 _ _ _ _ _ _]
    linear_combination Real.cos_sq_add_sin_sq ν
  have hv0 : v 0 = Real.sin (θ' / 2) * Real.cos (θ'' / 2) +
      Real.cos (θ' / 2) * Real.sin (θ'' / 2) * Real.cos ν := by
    simp [v, u', u'', cross_vec3]
  have hv1 : v 1 = Real.cos (θ' / 2) * Real.sin (θ'' / 2) * Real.sin ν := by
    simp [v, u', u'', cross_vec3]
  have hv2 : v 2 = -(Real.sin (θ' / 2) * Real.sin (θ'' / 2) * Real.sin ν) := by
    simp [v, u', u'', cross_vec3]
  have hvLH2 : vLH 2 = Real.sin (θ' / 2) * Real.sin (θ'' / 2) * Real.sin ν := by
    simp [vLH, u', u'', cross_vec3]
  have hvu'' : v ⬝ᵥ u'' = Real.cos (θ' / 2) * Real.sin (θ'' / 2) +
      Real.sin (θ' / 2) * Real.cos (θ'' / 2) * Real.cos ν := by
    rw [dotProduct, Fin.sum_univ_three, hv0, hv1, hv2]
    simp only [u'', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    linear_combination Real.cos (θ' / 2) * Real.sin (θ'' / 2) * Real.cos_sq_add_sin_sq ν
  have hvv1 : v ⬝ᵥ v = 1 - c ^ 2 := by
    have hnorm := (euler_rodrigues_half_angle_composition hu' hu'' θ' θ'').1
    linarith
  have hv12 : v 1 ^ 2 + v 2 ^ 2 = Real.sin (θ'' / 2) ^ 2 * Real.sin ν ^ 2 := by
    rw [hv1, hv2]
    linear_combination Real.sin (θ'' / 2) ^ 2 * Real.sin ν ^ 2 * Real.cos_sq_add_sin_sq (θ' / 2)
  have hvv_exp2 : v ⬝ᵥ v = Real.sin (θ'' / 2) ^ 2 * Real.sin ν ^ 2 +
      (Real.sin (θ' / 2) * Real.cos (θ'' / 2) +
        Real.sin (θ'' / 2) * Real.cos (θ' / 2) * Real.cos ν) ^ 2 := by
    rw [show v ⬝ᵥ v = v 0 ^ 2 + (v 1 ^ 2 + v 2 ^ 2) by simp [dotProduct, Fin.sum_univ_three]; ring,
      hv12, hv0]; ring
  have hvv_exp1 : v ⬝ᵥ v = Real.sin (θ' / 2) ^ 2 * Real.sin ν ^ 2 +
      (Real.sin (θ'' / 2) * Real.cos (θ' / 2) +
        Real.sin (θ' / 2) * Real.cos (θ'' / 2) * Real.cos ν) ^ 2 := by
    rw [hvv_exp2]
    linear_combination
      (Real.sin (θ'' / 2) ^ 2 - Real.sin (θ' / 2) ^ 2) * Real.cos_sq_add_sin_sq ν +
      Real.sin (θ' / 2) ^ 2 * (1 - Real.cos ν ^ 2) * Real.cos_sq_add_sin_sq (θ'' / 2) -
      Real.sin (θ'' / 2) ^ 2 * (1 - Real.cos ν ^ 2) * Real.cos_sq_add_sin_sq (θ' / 2)
  exact ⟨⟨hv0, hv1, hv2, hvLH2⟩, hvu'', ⟨hvv1, hvv_exp1, hvv_exp2⟩,
    ⟨hv12, by rw [hvv_exp1, hvu'']; ring⟩⟩

/-! ### Section 20: Analytic composition of two skew rotations -/

/-- Origin displacement for two skew rotations in the adapted frame (`e_x` through `0`, and `u''`
at angle `ν` through `(0, 0, u)`), in both Rodrigues's left-handed and right-handed conventions. -/
theorem skew_origin_displacement_adapted (u ν θ' θ'' : ℝ) :
    let e_x : E3 := toE3 ![1, 0, 0]
    let p₂ : E3 := toE3 ![0, 0, u]
    let u'' : E3 := toE3 ![Real.cos ν, Real.sin ν, 0]
    ofE3 (displacement (axisRotation p₂ u'' (-θ'') * axisRotation 0 e_x (-θ')) 0) =
        ![u * Real.sin ν * Real.sin θ'', -u * Real.cos ν * Real.sin θ'',
          2 * u * Real.sin (θ'' / 2) ^ 2] ∧
      ofE3 (displacement (axisRotation p₂ u'' θ'' * axisRotation 0 e_x θ') 0) =
        ![-u * Real.sin ν * Real.sin θ'', u * Real.cos ν * Real.sin θ'',
          2 * u * Real.sin (θ'' / 2) ^ 2] := by
  intro e_x p₂ u''
  have hu'' : ‖u''‖ = 1 := by
    rw [norm_eq_one_iff_dotProduct_self, show ofE3 u'' ⬝ᵥ ofE3 u'' =
      Real.cos ν * Real.cos ν + Real.sin ν * Real.sin ν + 0 * 0 from dot_vec3 _ _ _ _ _ _]
    linear_combination Real.cos_sq_add_sin_sq ν
  have hinner : ⟪u'', p₂⟫_ℝ = 0 := by
    rw [inner_eq_dotProduct]; simp [u'', p₂]
  have hgen : ∀ α β : ℝ,
      ofE3 (displacement (axisRotation p₂ u'' α * axisRotation 0 e_x β) 0) =
        ![-u * Real.sin ν * Real.sin α, u * Real.cos ν * Real.sin α,
          2 * u * Real.sin (α / 2) ^ 2] := fun α β ↦ by
    have hdisp : displacement (axisRotation p₂ u'' α * axisRotation 0 e_x β) 0 =
        (1 - Real.cos α) • p₂ - Real.sin α • crossE u'' p₂ := by
      simp only [displacement_apply, AffineIsometryEquiv.coe_mul, Function.comp_apply,
        axisRotation_apply, sub_zero, map_zero, zero_sub, map_neg,
        rotLinear_apply hu'' α p₂, hinner, mul_zero, zero_smul, add_zero]; module
    rw [hdisp, map_sub, map_smul, map_smul, ofE3_crossE, ← two_mul_sin_half_sq α]
    ext i; fin_cases i <;> simp [u'', p₂, cross_vec3] <;> ring
  refine ⟨?_, hgen θ'' θ'⟩
  rw [hgen (-θ'') (-θ')]
  ext i; fin_cases i <;> simp [neg_div]

/-- Absolute translation projection formula for two skew rotations in the adapted frame:
`δ ⬝ᵥ v = 2 u sin ν sin(θ' / 2) sin(θ'' / 2) = 2 u * v 2`, yielding
`T = 2 u sin ν sin(θ' / 2) sin(θ'' / 2) / sin(Θ / 2) = 2 u cos L`. -/
theorem skew_abs_translation_adapted (u ν θ' θ'' : ℝ) :
    let e_x : E3 := toE3 ![1, 0, 0]
    let p₂ : E3 := toE3 ![0, 0, u]
    let u'' : E3 := toE3 ![Real.cos ν, Real.sin ν, 0]
    let δ := ofE3 (displacement (axisRotation p₂ u'' (-θ'') * axisRotation 0 e_x (-θ')) 0)
    let v : Fin 3 → ℝ :=
      ![Real.sin (θ' / 2) * Real.cos (θ'' / 2) +
          Real.cos (θ' / 2) * Real.sin (θ'' / 2) * Real.cos ν,
        Real.cos (θ' / 2) * Real.sin (θ'' / 2) * Real.sin ν,
        Real.sin (θ' / 2) * Real.sin (θ'' / 2) * Real.sin ν]
    δ ⬝ᵥ v = 2 * u * Real.sin ν * Real.sin (θ' / 2) * Real.sin (θ'' / 2) ∧
      δ ⬝ᵥ v = 2 * u * v 2 := by
  intro e_x p₂ u'' δ v
  have hδ := (skew_origin_displacement_adapted u ν θ' θ'').1
  have h1 : δ ⬝ᵥ v = 2 * u * Real.sin ν * Real.sin (θ' / 2) * Real.sin (θ'' / 2) := by
    rw [show δ = _ from hδ, dot_vec3, ← two_mul_sin_half_cos_half θ'']
    linear_combination
      2 * u * Real.sin ν * Real.sin (θ' / 2) * Real.sin (θ'' / 2) *
        Real.cos_sq_add_sin_sq (θ'' / 2)
  refine ⟨h1, ?_⟩
  rw [h1]; simp only [v, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring

/-- Infinitesimal composition of two skew rotations in the adapted frame: the first-order velocity
field is `r ↦ δ₀ + r × Ω`, the resultant axis has direction `Ω = (ω' + ω'' cos ν, ω'' sin ν, 0)`
with `‖Ω‖² = Θ₀²`, pitch `T₀ = u ω' ω'' sin ν / Θ₀`, and intersects the `z`-axis at
`z₀ = u ω'' (ω'' + ω' cos ν) / Θ₀²`. -/
theorem skew_infinitesimal_central_axis_limit (u ν ω' ω'' Θ₀ : ℝ)
    (hΘ₀ : Θ₀ ^ 2 = ω' ^ 2 + ω'' ^ 2 + 2 * ω' * ω'' * Real.cos ν) (hΘ₀_pos : 0 < Θ₀) :
    let e_x : E3 := toE3 ![1, 0, 0]
    let p₂ : E3 := toE3 ![0, 0, u]
    let u'' : E3 := toE3 ![Real.cos ν, Real.sin ν, 0]
    let Ω : E3 := toE3 ![ω' + ω'' * Real.cos ν, ω'' * Real.sin ν, 0]
    let δ₀ : E3 := toE3 ![u * ω'' * Real.sin ν, -u * ω'' * Real.cos ν, 0]
    let z₀ : ℝ := u * ω'' * (ω'' + ω' * Real.cos ν) / Θ₀ ^ 2
    let p₀ : E3 := toE3 ![0, 0, z₀]
    (∀ r : E3, HasDerivAt
        (fun ε : ℝ ↦ displacement
          (axisRotation p₂ u'' (-(ε * ω'')) * axisRotation 0 e_x (-(ε * ω'))) r)
        (δ₀ + crossE r Ω) 0) ∧
      ‖Ω‖ ^ 2 = Θ₀ ^ 2 ∧
      ⟪δ₀, Ω⟫_ℝ / Θ₀ = u * ω' * ω'' * Real.sin ν / Θ₀ ∧
      δ₀ + crossE p₀ Ω = (u * ω' * ω'' * Real.sin ν / Θ₀ ^ 2) • Ω ∧
      (∀ r : E3, crossE (δ₀ + crossE r Ω) Ω = 0 ↔
        r 2 = z₀ ∧ r 1 * (ω' + ω'' * Real.cos ν) = r 0 * (ω'' * Real.sin ν)) := by
  intro e_x p₂ u'' Ω δ₀ z₀ p₀
  have hΘ₀_sq_ne : Θ₀ ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hΘ₀_pos)
  have hΩnorm : ‖Ω‖ ^ 2 = Θ₀ ^ 2 := by
    rw [norm_sq_eq_dotProduct_self, show ofE3 Ω ⬝ᵥ ofE3 Ω = _ from dot_vec3 _ _ _ _ _ _, hΘ₀]
    linear_combination ω'' ^ 2 * Real.cos_sq_add_sin_sq ν
  have hδΩ : ⟪δ₀, Ω⟫_ℝ = u * ω' * ω'' * Real.sin ν := by
    rw [inner_eq_dotProduct, show ofE3 δ₀ ⬝ᵥ ofE3 Ω = _ from dot_vec3 _ _ _ _ _ _]; ring
  have hp₀ : δ₀ + crossE p₀ Ω = (u * ω' * ω'' * Real.sin ν / Θ₀ ^ 2) • Ω := by
    rw [E3_ext_iff]
    refine ⟨?_, ?_, ?_⟩
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, crossE_apply_zero, δ₀, p₀, Ω,
        toE3_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, z₀]
      field_simp [hΘ₀_sq_ne]; rw [hΘ₀]; ring
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, crossE_apply_one, δ₀, p₀, Ω,
        toE3_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, z₀]
      field_simp [hΘ₀_sq_ne]; rw [hΘ₀]
      linear_combination -(u * ω' * ω'' ^ 2 * Real.cos_sq_add_sin_sq ν)
    · simp [δ₀, p₀, Ω, crossE_apply_two]
  refine ⟨?_, hΩnorm, by rw [hδΩ], hp₀, ?_⟩
  · intro r
    let A₁ : Matrix (Fin 3) (Fin 3) ℝ := (-ω') • TauCeti.crossProductMatrix ℝ (ofE3 e_x)
    let A₂ : Matrix (Fin 3) (Fin 3) ℝ := (-ω'') • TauCeti.crossProductMatrix ℝ (ofE3 u'')
    have hd := ((hasDerivAt_exp_smul_mul_exp_smul_mulVec A₂ A₁ r).fun_sub
      (hasDerivAt_exp_smul_mulVec A₂ p₂)).add_const (p₂ - r)
    have hfun :
        (fun ε : ℝ ↦ toE3 ((NormedSpace.exp (ε • A₂) * NormedSpace.exp (ε • A₁)) *ᵥ ofE3 r) -
          toE3 (NormedSpace.exp (ε • A₂) *ᵥ ofE3 p₂) + (p₂ - r)) =
        fun ε : ℝ ↦ displacement
          (axisRotation p₂ u'' (-(ε * ω'')) * axisRotation 0 e_x (-(ε * ω'))) r := by
      ext ε i
      simp only [displacement_apply, AffineIsometryEquiv.coe_mul, Function.comp_apply,
        axisRotation_apply, sub_zero, add_zero, map_sub, rotLinear_def, matrixToLinear_apply,
        rotMatrix_def, A₁, A₂, Matrix.mulVec_mulVec, smul_neg, neg_smul, smul_smul,
        PiLp.add_apply, PiLp.sub_apply, toE3_apply, ofE3_toE3]; ring
    have hval : toE3 ((A₂ + A₁) *ᵥ ofE3 r) - toE3 (A₂ *ᵥ ofE3 p₂) = δ₀ + crossE r Ω := by
      rw [E3_ext_iff]
      refine ⟨?_, ?_, ?_⟩
      · simp only [PiLp.sub_apply, PiLp.add_apply, Matrix.add_mulVec, A₁, A₂,
          Matrix.smul_mulVec, TauCeti.crossProductMatrix_mulVec, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, cross_apply_zero, crossE_apply_zero, e_x, p₂, u'', Ω, δ₀, ofE3_toE3,
          toE3_apply, ofE3_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]; ring
      · simp only [PiLp.sub_apply, PiLp.add_apply, Matrix.add_mulVec, A₁, A₂,
          Matrix.smul_mulVec, TauCeti.crossProductMatrix_mulVec, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, cross_apply_one, crossE_apply_one, e_x, p₂, u'', Ω, δ₀, ofE3_toE3,
          toE3_apply, ofE3_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]; ring
      · simp only [PiLp.sub_apply, PiLp.add_apply, Matrix.add_mulVec, A₁, A₂,
          Matrix.smul_mulVec, TauCeti.crossProductMatrix_mulVec, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, cross_apply_two, crossE_apply_two, e_x, p₂, u'', Ω, δ₀, ofE3_toE3,
          toE3_apply, ofE3_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]; ring
    rwa [hfun, hval] at hd
  · intro r
    have hrew : crossE (δ₀ + crossE r Ω) Ω = crossE (crossE (r - p₀) Ω) Ω := by
      have hsub : δ₀ + crossE r Ω =
          (u * ω' * ω'' * Real.sin ν / Θ₀ ^ 2) • Ω + crossE (r - p₀) Ω := by
        rw [← hp₀, crossE_sub_left]; abel
      rw [hsub, crossE_add_left, crossE_smul_left, crossE_self, smul_zero, zero_add]
    rw [hrew]
    have hiff0 : crossE (crossE (r - p₀) Ω) Ω = 0 ↔ crossE (r - p₀) Ω = 0 := by
      refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, crossE_zero_left]⟩
      have hcc := crossE_crossE_left (crossE (r - p₀) Ω) Ω Ω
      rw [h, crossE_zero_left, inner_crossE_right, zero_smul, zero_sub,
        real_inner_self_eq_norm_sq, hΩnorm] at hcc
      exact (smul_eq_zero.mp (neg_eq_zero.mp hcc.symm)).resolve_left hΘ₀_sq_ne
    rw [hiff0]
    have hcomp : crossE (r - p₀) Ω = 0 ↔
        -(r 2 - z₀) * (ω'' * Real.sin ν) = 0 ∧
          (r 2 - z₀) * (ω' + ω'' * Real.cos ν) = 0 ∧
          r 0 * (ω'' * Real.sin ν) - r 1 * (ω' + ω'' * Real.cos ν) = 0 := by
      rw [E3_ext_iff]
      simp only [crossE_apply_zero, crossE_apply_one, crossE_apply_two, PiLp.sub_apply,
        PiLp.zero_apply, p₀, Ω, toE3_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      constructor <;> rintro ⟨h0, h1, h2⟩ <;> exact ⟨by linarith, by linarith, by linarith⟩
    rw [hcomp]
    refine ⟨fun ⟨h0, h1, h2⟩ ↦ ?_,
      fun ⟨hz, hxy⟩ ↦ ⟨by rw [hz]; ring, by rw [hz]; ring, by linarith⟩⟩
    have hz : r 2 - z₀ = 0 := by
      have hsq : (-(r 2 - z₀) * (ω'' * Real.sin ν)) ^ 2 +
          ((r 2 - z₀) * (ω' + ω'' * Real.cos ν)) ^ 2 = 0 := by rw [h0, h1]; ring
      have hsum : (r 2 - z₀) ^ 2 * Θ₀ ^ 2 = 0 := by
        rw [hΘ₀]
        linear_combination hsq - (r 2 - z₀) ^ 2 * ω'' ^ 2 * Real.cos_sq_add_sin_sq ν
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hsum).resolve_right hΘ₀_sq_ne)
    exact ⟨sub_eq_zero.mp hz, by linarith⟩

/-! ### Section 21: Three successive orthogonal rotations -/

/-- Composition of three successive left-handed rotations by `θ, θ', θ''` about the `x, y, z`
axes: exact half-angle quaternion representation and squared direction-sine identities (with the
repaired cross term `sin θ sin θ' sin θ''` in `v 0 ^ 2 + v 2 ^ 2`). -/
theorem three_orthogonal_rotations_half_angle (θ θ' θ'' : ℝ) :
    let R := Dynamics.rotMatZ (-θ'') * Dynamics.rotMatY (-θ') * Dynamics.rotMatX (-θ)
    let c := Real.cos (θ / 2) * Real.cos (θ' / 2) * Real.cos (θ'' / 2) -
      Real.sin (θ / 2) * Real.sin (θ' / 2) * Real.sin (θ'' / 2)
    let v : Fin 3 → ℝ :=
      ![Real.sin (θ / 2) * Real.cos (θ' / 2) * Real.cos (θ'' / 2) +
          Real.cos (θ / 2) * Real.sin (θ' / 2) * Real.sin (θ'' / 2),
        Real.cos (θ / 2) * Real.sin (θ' / 2) * Real.cos (θ'' / 2) -
          Real.sin (θ / 2) * Real.cos (θ' / 2) * Real.sin (θ'' / 2),
        Real.cos (θ / 2) * Real.cos (θ' / 2) * Real.sin (θ'' / 2) +
          Real.sin (θ / 2) * Real.sin (θ' / 2) * Real.cos (θ'' / 2)]
    (c ^ 2 + v ⬝ᵥ v = 1 ∧ R = Quaternion.toSO3 ⟨c, v 0, v 1, v 2⟩) ∧
      v 1 ^ 2 + v 2 ^ 2 = (1 - Real.cos θ' * Real.cos θ'') / 2 ∧
      v 0 ^ 2 + v 2 ^ 2 =
        (1 - Real.cos θ * Real.cos θ'' + Real.sin θ * Real.sin θ' * Real.sin θ'') / 2 ∧
      v 0 ^ 2 + v 1 ^ 2 = (1 - Real.cos θ * Real.cos θ') / 2 := by
  intro R c v
  let qx : Quaternion ℝ := ⟨Real.cos (θ / 2), Real.sin (θ / 2), 0, 0⟩
  let qy : Quaternion ℝ := ⟨Real.cos (θ' / 2), 0, Real.sin (θ' / 2), 0⟩
  let qz : Quaternion ℝ := ⟨Real.cos (θ'' / 2), 0, 0, Real.sin (θ'' / 2)⟩
  have hsx := Real.cos_sq_add_sin_sq (θ / 2)
  have hsy := Real.cos_sq_add_sin_sq (θ' / 2)
  have hsz := Real.cos_sq_add_sin_sq (θ'' / 2)
  have hqx : qx.normSq = 1 := by rw [Quaternion.normSq_def']; simp only [qx]; linear_combination hsx
  have hqy : qy.normSq = 1 := by rw [Quaternion.normSq_def']; simp only [qy]; linear_combination hsy
  have hqz : qz.normSq = 1 := by rw [Quaternion.normSq_def']; simp only [qz]; linear_combination hsz
  have hprod : qx * qy * qz = ⟨c, v 0, v 1, v 2⟩ := by
    ext <;> simp [qx, qy, qz, c, v]; ring
  have hnorm : c ^ 2 + v ⬝ᵥ v = 1 := by
    have h1 : (qx * qy * qz).normSq = 1 := by rw [map_mul, map_mul, hqx, hqy, hqz, mul_one, mul_one]
    rw [hprod, Quaternion.normSq_eq_re_sq_add_dotProduct_imVec] at h1
    simpa only [show Quaternion.imVec (⟨c, v 0, v 1, v 2⟩ : Quaternion ℝ) = v by
      ext i; fin_cases i <;> rfl] using h1
  have hRx : Dynamics.rotMatX (-θ) = Quaternion.toSO3 qx := by
    rw [Dynamics.rotMatX_eq_exp, neg_smul]
    simpa [qx] using (Quaternion.toSO3_cos_sin_half (n := ![1, 0, 0]) (by simp) θ).symm
  have hRy : Dynamics.rotMatY (-θ') = Quaternion.toSO3 qy := by
    rw [Dynamics.rotMatY_eq_exp, neg_smul]
    simpa [qy] using (Quaternion.toSO3_cos_sin_half (n := ![0, 1, 0]) (by simp) θ').symm
  have hRz : Dynamics.rotMatZ (-θ'') = Quaternion.toSO3 qz := by
    rw [Dynamics.rotMatZ_eq_exp, neg_smul]
    simpa [qz] using (Quaternion.toSO3_cos_sin_half (n := ![0, 0, 1]) (by simp) θ'').symm
  have hR : R = Quaternion.toSO3 ⟨c, v 0, v 1, v 2⟩ := by
    simp only [R]
    rw [hRx, hRy, hRz, ← hprod, Quaternion.toSO3_mul_of_normSq_eq_one
      (by rw [map_mul, hqx, hqy, mul_one]) hqz,
      Quaternion.toSO3_mul_of_normSq_eq_one hqx hqy, Matrix.mul_assoc]
  refine ⟨⟨hnorm, hR⟩, ?_, ?_, ?_⟩
  · simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    rw [cos_eq_cos_half_sq_sub_sin_half_sq θ', cos_eq_cos_half_sq_sub_sin_half_sq θ'']
    linear_combination
      (Real.sin (θ' / 2) ^ 2 * Real.cos (θ'' / 2) ^ 2 +
        Real.cos (θ' / 2) ^ 2 * Real.sin (θ'' / 2) ^ 2) * hsx +
      (1 / 2 : ℝ) * (Real.cos (θ'' / 2) ^ 2 + Real.sin (θ'' / 2) ^ 2) * hsy +
      (1 / 2 : ℝ) * hsz
  · simp only [v, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    rw [cos_eq_cos_half_sq_sub_sin_half_sq θ, cos_eq_cos_half_sq_sub_sin_half_sq θ'',
      ← two_mul_sin_half_cos_half θ, ← two_mul_sin_half_cos_half θ',
      ← two_mul_sin_half_cos_half θ'']
    linear_combination
      (Real.sin (θ / 2) ^ 2 * Real.cos (θ'' / 2) ^ 2 +
        Real.cos (θ / 2) ^ 2 * Real.sin (θ'' / 2) ^ 2) * hsy +
      (1 / 2 : ℝ) * (Real.cos (θ'' / 2) ^ 2 + Real.sin (θ'' / 2) ^ 2) * hsx +
      (1 / 2 : ℝ) * hsz
  · simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [cos_eq_cos_half_sq_sub_sin_half_sq θ, cos_eq_cos_half_sq_sub_sin_half_sq θ']
    linear_combination
      (Real.sin (θ / 2) ^ 2 * Real.cos (θ' / 2) ^ 2 +
        Real.cos (θ / 2) ^ 2 * Real.sin (θ' / 2) ^ 2) * hsz +
      (1 / 2 : ℝ) * (Real.cos (θ' / 2) ^ 2 + Real.sin (θ' / 2) ^ 2) * hsx +
      (1 / 2 : ℝ) * hsy

/-- Infinitesimal generator of three successive orthogonal rotations: the derivative at `0` of
`ε ↦ rotMatZ (ε * θ'') * rotMatY (ε * θ') * rotMatX (ε * θ)` is `[!(θ, θ', θ'')]×`. -/
theorem three_orthogonal_rotations_infinitesimal (θ θ' θ'' : ℝ) :
    HasDerivAt
      (fun ε : ℝ ↦
        Dynamics.rotMatZ (ε * θ'') * Dynamics.rotMatY (ε * θ') * Dynamics.rotMatX (ε * θ))
      (TauCeti.crossProductMatrix ℝ ![θ, θ', θ'']) 0 := by
  have hZ : HasDerivAt (fun ε : ℝ ↦ Dynamics.rotMatZ (ε * θ''))
      (θ'' • TauCeti.crossProductMatrix ℝ ![0, 0, 1]) 0 :=
    hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ by
      have h0 : HasDerivAt (fun s ↦ Dynamics.rotMatZ s i j)
          ((Dynamics.rotMatZ 0 * TauCeti.crossProductMatrix ℝ ![0, 0, 1]) i j) (0 * θ'') := by
        simpa only [zero_mul] using Dynamics.hasDerivAt_rotMatZ 0 i j
      have h := h0.comp 0 ((hasDerivAt_id (0 : ℝ)).mul_const θ'')
      simpa [Function.comp_def, mul_comm] using h
  have hY : HasDerivAt (fun ε : ℝ ↦ Dynamics.rotMatY (ε * θ'))
      (θ' • TauCeti.crossProductMatrix ℝ ![0, 1, 0]) 0 :=
    hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ by
      have h0 : HasDerivAt (fun s ↦ Dynamics.rotMatY s i j)
          ((Dynamics.rotMatY 0 * TauCeti.crossProductMatrix ℝ ![0, 1, 0]) i j) (0 * θ') := by
        simpa only [zero_mul] using Dynamics.hasDerivAt_rotMatY 0 i j
      have h := h0.comp 0 ((hasDerivAt_id (0 : ℝ)).mul_const θ')
      simpa [Function.comp_def, mul_comm] using h
  have hX : HasDerivAt (fun ε : ℝ ↦ Dynamics.rotMatX (ε * θ))
      (θ • TauCeti.crossProductMatrix ℝ ![1, 0, 0]) 0 :=
    hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ by
      have h0 : HasDerivAt (fun s ↦ Dynamics.rotMatX s i j)
          ((Dynamics.rotMatX 0 * TauCeti.crossProductMatrix ℝ ![1, 0, 0]) i j) (0 * θ) := by
        simpa only [zero_mul] using Dynamics.hasDerivAt_rotMatX 0 i j
      have h := h0.comp 0 ((hasDerivAt_id (0 : ℝ)).mul_const θ)
      simpa [Function.comp_def, mul_comm] using h
  have hprod := hasDerivAt_matrix_mul (hasDerivAt_matrix_mul hZ hY) hX
  have hsum :
      ((θ'' • TauCeti.crossProductMatrix ℝ ![0, 0, 1]) * Dynamics.rotMatY (0 * θ') +
        Dynamics.rotMatZ (0 * θ'') * (θ' • TauCeti.crossProductMatrix ℝ ![0, 1, 0])) *
        Dynamics.rotMatX (0 * θ) +
      Dynamics.rotMatZ (0 * θ'') * Dynamics.rotMatY (0 * θ') *
        (θ • TauCeti.crossProductMatrix ℝ ![1, 0, 0]) =
      TauCeti.crossProductMatrix ℝ ![θ, θ', θ''] := by
    simp only [zero_mul, Dynamics.rotMatX_zero, Dynamics.rotMatY_zero, Dynamics.rotMatZ_zero,
      mul_one, one_mul]
    ext i j; fin_cases i <;> fin_cases j <;> simp [TauCeti.crossProductMatrix_apply]
  rwa [hsum] at hprod

end Papers.arxiv_2211_07787
