module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Jennings, David Ni, Wai Yan Pong,
   Serban Raianu, "The Integral of Secant and Stereographic Projections of Conic Sections",
   arXiv:2204.11187 (v1), https://arxiv.org/abs/2204.11187. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_11187.Defs
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
public import Mathlib.NumberTheory.PythagoreanTriples

import Mathlib.Geometry.Euclidean.Triangle
import Mathlib.Topology.Order.IntermediateValue

/-!
# Stereographic Projections of the Unit Circle and Rational Parametrizations

Formalization of Section 4 (lines 125–180) and Figures 1–2 of *The Integral of Secant and
Stereographic Projections of Conic Sections* (`arXiv:2204.11187v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2204_11187.projStereographic_projPointB_yAxisForm`,
  `Papers.arxiv_2204_11187.circleStereoLeftEquiv`: Weierstrass projection from `(-1, 0)` onto
  the `y`-axis, Figure 1 isosceles-triangle angle/collinearity proofs, and bridges to Mathlib's
  `stereographic` and `circleEquivGen`.
* `Papers.arxiv_2204_11187.integral_rational_trig_weierstrass`,
  `Papers.arxiv_2204_11187.rationalizeWeierstrass_eval`: change of variables and explicit
  `MvPolynomial (Fin 2) ℝ` rationalization.
* `Papers.arxiv_2204_11187.pythagoreanTriple_of_weierstrass_rat`,
  `Papers.arxiv_2204_11187.pythagoreanTriple_weierstrass_converse`: Pythagorean triples.
* `Papers.arxiv_2204_11187.projStereographic_projPointD_xAxisForm`,
  `Papers.arxiv_2204_11187.circleStereoTopEquiv`,
  `Papers.arxiv_2204_11187.integral_sec_via_modWeierstrass_stereo`: modified Weierstrass
  projection from `(0, 1)` onto the `x`-axis `(s, 0)` (Figure 2; line 170 of the source has a
  minor coordinate-order typo `(0, s)`) and secant integration.

## Source correspondence

* `secant-arxiv.tex` Section 4 (lines 125–155, 162–180) & Figures 1–2.
-/

public section

namespace Papers.arxiv_2204_11187

open Real Set MeasureTheory
open scoped LinearAlgebra.Projectivization RealInnerProductSpace EuclideanGeometry Polynomial

/-! ### Projective and Euclidean stereographic helpers -/

private theorem projStereographic_affine_aux {O : ℙ ℝ (Fin 3 → ℝ)}
    {φ : Module.Dual ℝ (Fin 3 → ℝ)} {u v w : Fin 3 → ℝ} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (hO : O = Projectivization.mk ℝ u hu) (hφ : φ u ≠ 0) (hne : Projectivization.mk ℝ v hv ≠ O)
    {c : ℝ} (hc : c ≠ 0) (hrel : c • w = φ u • v - φ v • u) :
    projStereographic O φ (Projectivization.mk ℝ v hv) = Projectivization.mk ℝ w hw := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℝ u hu
  rw [← hO] at ha
  have hrep : O.rep = (a : ℝ) • u := ha.symm
  have hφO : φ O.rep ≠ 0 := by rw [hrep, map_smul, smul_eq_mul]; exact mul_ne_zero a.ne_zero hφ
  rw [projStereographic_mk hφO hv hne, Projectivization.mk_eq_mk_iff']
  refine ⟨Units.mk0 ((a : ℝ) * c) (mul_ne_zero a.ne_zero hc), ?_⟩
  simp only [Units.val_mk0, mul_smul, hrel, hrep, map_smul, smul_eq_mul, smul_sub]
  simp_rw [smul_smul]; rw [mul_comm (φ v) (a : ℝ)]

private theorem stereographic_fin2_ortho {θ c₁ c₂ : ℝ} {v w : EuclideanSpace ℝ (Fin 2)}
    (hv : ‖v‖ = 1) (hvw : ⟪v, w⟫ = 0)
    (hx : (unitSpherePoint θ : EuclideanSpace ℝ (Fin 2)) = c₁ • v + c₂ • w) :
    (stereographic hv (unitSpherePoint θ) : EuclideanSpace ℝ (Fin 2)) =
      (2 / (1 - c₁) * c₂) • w := by
  have hw_mem : w ∈ (ℝ ∙ v)ᗮ := Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hvw
  have hproj : ((ℝ ∙ v)ᗮ.orthogonalProjectionOnto
      (unitSpherePoint θ : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2)) = c₂ • w := by
    rw [hx, map_add, map_smul, map_smul,
      Submodule.orthogonalProjectionOnto_orthogonalComplement_singleton_eq_zero v, smul_zero,
      zero_add, Submodule.coe_smul,
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨w, hw_mem⟩]
  have hinner : ⟪v, (unitSpherePoint θ : EuclideanSpace ℝ (Fin 2))⟫ = c₁ := by
    have hvv : ⟪v, v⟫ = 1 := by simp [hv]
    rw [hx, inner_add_right, inner_smul_right, inner_smul_right, hvv, hvw]; ring
  rw [stereographic_apply, Submodule.coe_smul, hproj, hinner, smul_smul]

/-! ### Weierstrass stereographic projection from `(-1, 0)` to the `y`-axis -/

/-- `cos θ ≠ -1` if and only if `cos (θ / 2) ≠ 0`. -/
theorem cos_ne_neg_one_iff_cos_half_ne_zero (θ : ℝ) :
    Real.cos θ ≠ -1 ↔ Real.cos (θ / 2) ≠ 0 := by
  have hcos : Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 - 1 := by
    simpa [two_mul] using Real.cos_two_mul (θ / 2)
  rw [hcos]
  exact ⟨fun h hc => h (by rw [hc]; norm_num), fun hc heq => hc (sq_eq_zero_iff.mp (by linarith))⟩

/-- Half-angle tangent identity `sin θ / (cos θ + 1) = tan (θ / 2)` when `cos (θ / 2) ≠ 0`. -/
theorem sin_div_cos_add_one_eq_tan_half {θ : ℝ} (hθ : Real.cos (θ / 2) ≠ 0) :
    Real.sin θ / (Real.cos θ + 1) = Real.tan (θ / 2) := by
  have hsin : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    simpa [two_mul] using Real.sin_two_mul (θ / 2)
  have hcos : Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 - 1 := by
    simpa [two_mul] using Real.cos_two_mul (θ / 2)
  rw [hsin, hcos, Real.tan_eq_sin_div_cos]; field_simp [hθ]; ring

/-- Evaluating `weierstrassPoint` at `tan (θ / 2)` yields `circlePoint θ`. -/
theorem weierstrassPoint_tan_half {θ : ℝ} (hθ : Real.cos (θ / 2) ≠ 0) :
    weierstrassPoint (Real.tan (θ / 2)) = circlePoint θ := by
  ext
  · rw [weierstrassPoint_fst, circlePoint_fst, ← cos_eq_one_sub_tan_half_sq_div hθ]
  · rw [weierstrassPoint_snd, circlePoint_snd, ← sin_eq_two_mul_tan_half_div hθ]

/-- The first coordinate of `weierstrassPoint t` is never `-1`. -/
theorem weierstrassPoint_fst_ne_neg_one (t : ℝ) : (weierstrassPoint t).1 ≠ -1 := by
  rw [weierstrassPoint_fst]; intro h
  have hden : 1 + t ^ 2 ≠ 0 := by positivity
  rw [div_eq_iff hden] at h; linarith

/-- Projective stereographic projection from `B(-1, 0)` onto the `y`-axis sends `(x, y)`
(`x ≠ -1`) to `(0, y / (x + 1))`. -/
theorem projStereographic_projPointB_yAxisForm {x y : ℝ} (hx : x ≠ -1) :
    projStereographic projPointB yAxisForm (affineToProj (x, y)) =
      affineToProj (0, y / (x + 1)) := by
  have hu : (![-1, 0, (1 : ℝ)] : Fin 3 → ℝ) ≠ 0 := Function.ne_iff.mpr ⟨2, by simp⟩
  have hv : (![x, y, (1 : ℝ)] : Fin 3 → ℝ) ≠ 0 := Function.ne_iff.mpr ⟨2, by simp⟩
  have hw : (![0, y / (x + 1), (1 : ℝ)] : Fin 3 → ℝ) ≠ 0 := Function.ne_iff.mpr ⟨2, by simp⟩
  have hB : projPointB = Projectivization.mk ℝ ![-1, 0, 1] hu := by
    rw [projPointB_eq, affineToProj_eq_mk]
  have hne : Projectivization.mk ℝ ![x, y, 1] hv ≠ projPointB := by
    rw [← affineToProj_eq_mk, projPointB_eq]
    exact fun h => hx (congrArg Prod.fst (affineToProj_injective h))
  have hx1 : x + 1 ≠ 0 := fun h0 => hx (by linarith)
  rw [affineToProj_eq_mk, affineToProj_eq_mk]
  refine projStereographic_affine_aux hu hv hw hB (by simp) hne (neg_ne_zero.mpr hx1) ?_
  ext i; fin_cases i <;> dsimp
  · simp [yAxisForm_apply]
  · simp [yAxisForm_apply]; field_simp [hx1]; ring
  · simp [yAxisForm_apply]; ring

/-- Projective stereographic projection from `B(-1, 0)` onto the `y`-axis sends `circlePoint θ`
to `(0, tan (θ / 2))` when `cos (θ / 2) ≠ 0`. -/
theorem projStereographic_circlePoint_left {θ : ℝ} (hθ : Real.cos (θ / 2) ≠ 0) :
    projStereographic projPointB yAxisForm (affineToProj (circlePoint θ)) =
      affineToProj (0, Real.tan (θ / 2)) := by
  have hx : Real.cos θ ≠ -1 := (cos_ne_neg_one_iff_cos_half_ne_zero θ).mpr hθ
  have hcp : circlePoint θ = (Real.cos θ, Real.sin θ) :=
    Prod.ext (circlePoint_fst θ) (circlePoint_snd θ)
  rw [hcp, projStereographic_projPointB_yAxisForm hx, sin_div_cos_add_one_eq_tan_half hθ]

/-- Mathlib's `stereographic` from `(-1, 0)` sends `unitSpherePoint θ` (`cos θ ≠ -1`) to
`(0, 2 * sin θ / (cos θ + 1))`. -/
theorem stereographic_left_unitSpherePoint {θ : ℝ} (hθ : Real.cos θ ≠ -1)
    {v : EuclideanSpace ℝ (Fin 2)} (hv_eq : v = !₂[-1, 0]) (hv : ‖v‖ = 1) :
    (unitSpherePoint θ : EuclideanSpace ℝ (Fin 2)) ≠ v ∧
      (stereographic hv (unitSpherePoint θ) : EuclideanSpace ℝ (Fin 2)) 0 = 0 ∧
      (stereographic hv (unitSpherePoint θ) : EuclideanSpace ℝ (Fin 2)) 1 =
        2 * (Real.sin θ / (Real.cos θ + 1)) := by
  subst hv_eq
  have hne : (unitSpherePoint θ : EuclideanSpace ℝ (Fin 2)) ≠ !₂[-1, 0] := fun heq =>
    hθ (by simpa using congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) heq)
  set w : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
  have hvw : ⟪(!₂[-1, 0] : EuclideanSpace ℝ (Fin 2)), w⟫ = 0 := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, w]
  have hx : (unitSpherePoint θ : EuclideanSpace ℝ (Fin 2)) =
      (-Real.cos θ) • !₂[-1, 0] + Real.sin θ • w := by
    ext i; fin_cases i <;> dsimp <;> simp [w]
  rw [stereographic_fin2_ortho hv hvw hx]
  refine ⟨hne, by simp [w], ?_⟩
  simp only [PiLp.smul_apply, smul_eq_mul, w, Matrix.cons_val_one, Matrix.cons_val_zero, mul_one]
  ring

/-- Corollary matching `stereographic` from `(-1, 0)` with `2 * tan (θ / 2)`. -/
theorem stereographic_left_unitSpherePoint_eq_two_mul_tan_half {θ : ℝ}
    (hθ : Real.cos (θ / 2) ≠ 0) {v : EuclideanSpace ℝ (Fin 2)}
    (hv_eq : v = !₂[-1, 0]) (hv : ‖v‖ = 1) :
    (stereographic hv (unitSpherePoint θ) : EuclideanSpace ℝ (Fin 2)) 1 =
      2 * Real.tan (θ / 2) := by
  have hc : Real.cos θ ≠ -1 := (cos_ne_neg_one_iff_cos_half_ne_zero θ).mpr hθ
  rw [(stereographic_left_unitSpherePoint hc hv_eq hv).2.2, sin_div_cos_add_one_eq_tan_half hθ]

/-- Distance from `O(0, 0)` to `B(-1, 0)` is `1`. -/
theorem dist_eucO_eucB : dist eucO eucB = 1 := by
  rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp

/-- Distance from `O(0, 0)` to `C(θ) = (cos θ, sin θ)` is `1`. -/
theorem dist_eucO_eucC (θ : ℝ) : dist eucO (eucC θ) = 1 := by
  rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [Real.cos_sq_add_sin_sq]

/-- Triangle `O B C(θ)` is isosceles at `O`, so the base angles at `B` and `C(θ)` are equal. -/
theorem angle_eucO_eucB_eucC_eq (θ : ℝ) : ∠ eucO eucB (eucC θ) = ∠ eucO (eucC θ) eucB :=
  EuclideanGeometry.angle_eq_angle_of_dist_eq (dist_eucO_eucB.trans (dist_eucO_eucC θ).symm)

/-- For `θ ∈ (-π, π)`, the angle between `C(θ) - B` and the positive `x`-axis is `|θ| / 2`. -/
theorem angle_eucC_sub_eucB_eucE {θ : ℝ} (hθ : θ ∈ Set.Ioo (-π) π) :
    InnerProductGeometry.angle (eucC θ - eucB) (!₂[1, 0]) = |θ| / 2 := by
  have hθ2_pos : 0 < Real.cos (θ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have hcos : Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 - 1 := by
    simpa [two_mul] using Real.cos_two_mul (θ / 2)
  have hinner : ⟪eucC θ - eucB, (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))⟫ =
      2 * Real.cos (θ / 2) ^ 2 := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
      PiLp.sub_apply, star_trivial, eucC_zero, eucB_zero, eucC_one, eucB_one]
    simp [hcos]
  have hnorm1 : ‖eucC θ - eucB‖ = 2 * Real.cos (θ / 2) := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    have hsq : (Real.cos θ + 1) ^ 2 + Real.sin θ ^ 2 = (2 * Real.cos (θ / 2)) ^ 2 := by
      linarith [Real.cos_sq_add_sin_sq θ]
    simp only [PiLp.sub_apply, eucC_zero, eucB_zero, eucC_one, eucB_one, sub_neg_eq_add,
      sub_zero, Real.norm_eq_abs, sq_abs]
    rw [hsq, Real.sqrt_sq (by linarith)]
  have hnorm2 : ‖(!₂[1, 0] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp
  rw [InnerProductGeometry.angle, hinner, hnorm1, hnorm2, mul_one]
  have hdiv : 2 * Real.cos (θ / 2) ^ 2 / (2 * Real.cos (θ / 2)) = Real.cos (|θ| / 2) := by
    have h1 : 2 * Real.cos (θ / 2) ^ 2 / (2 * Real.cos (θ / 2)) = Real.cos (θ / 2) := by
      field_simp [hθ2_pos.ne']
    rw [h1]
    rcases le_total 0 θ with hge | hle
    · rw [abs_of_nonneg hge]
    · rw [abs_of_nonpos hle, neg_div, Real.cos_neg]
  rw [hdiv]
  exact Real.arccos_cos (by positivity) (by linarith [abs_lt.mpr ⟨hθ.1, hθ.2⟩, Real.pi_pos])

/-- For `θ ∈ (-π, π)`, the base angle `∠ O B C(θ)` equals `|θ| / 2`. -/
theorem angle_eucO_eucB_eucC_eq_half_abs {θ : ℝ} (hθ : θ ∈ Set.Ioo (-π) π) :
    ∠ eucO eucB (eucC θ) = |θ| / 2 := by
  have heq : eucO - eucB = (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) := by
    ext i; fin_cases i <;> dsimp <;> simp
  rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub, heq, InnerProductGeometry.angle_comm]
  exact angle_eucC_sub_eucB_eucE hθ

/-- `B(-1, 0)`, `T(0, tan (θ / 2))`, and `C(θ)` are collinear when `cos (θ / 2) ≠ 0`. -/
theorem collinear_eucB_eucT_eucC {θ : ℝ} (hθ : Real.cos (θ / 2) ≠ 0) :
    Collinear ℝ ({eucB, eucT θ, eucC θ} : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨eucB, eucT θ - eucB, fun p hp => ?_⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩
  · refine ⟨Real.cos θ + 1, ?_⟩
    ext i; fin_cases i <;> dsimp
    · simp
    · simp only [eucC_one, eucT_one, eucB_one, sub_zero, add_zero]
      rw [← sin_div_cos_add_one_eq_tan_half hθ]
      have hne : Real.cos θ + 1 ≠ 0 := fun h0 =>
        (cos_ne_neg_one_iff_cos_half_ne_zero θ).mpr hθ (by linarith)
      field_simp [hne]

/-- Algebraic derivation of `weierstrassPoint` from `x ^ 2 + y ^ 2 = 1`, `x ≠ -1`,
and `t = y / (x + 1)`. -/
theorem eq_weierstrassPoint_of_unitCircle {x y t : ℝ} (hxy : x ^ 2 + y ^ 2 = 1)
    (hx : x ≠ -1) (ht : t = y / (x + 1)) : (x, y) = weierstrassPoint t := by
  have hx1 : x + 1 ≠ 0 := fun h0 => hx (by linarith)
  have h1t : 1 + t ^ 2 = 2 / (x + 1) := by rw [ht]; field_simp [hx1]; linarith
  ext
  · rw [weierstrassPoint_fst, h1t, ht]; field_simp [hx1]; linarith
  · rw [weierstrassPoint_snd, h1t, ht]; field_simp [hx1]

/-- Stereographic projection from `(-1, 0)` as a bijection from `{p ∈ unitCircleSet | p.1 ≠ -1}`
onto `ℝ`. -/
noncomputable def circleStereoLeftEquiv :
    {p : ℝ × ℝ // p ∈ unitCircleSet ∧ p.1 ≠ -1} ≃ ℝ where
  toFun p := (p : ℝ × ℝ).2 / ((p : ℝ × ℝ).1 + 1)
  invFun t := ⟨weierstrassPoint t, weierstrassPoint_mem_unitCircleSet t,
    weierstrassPoint_fst_ne_neg_one t⟩
  left_inv p := Subtype.ext
    (eq_weierstrassPoint_of_unitCircle (mem_unitCircleSet.mp p.2.1) p.2.2 rfl).symm
  right_inv t := by
    dsimp; have hden : 1 + t ^ 2 ≠ 0 := by positivity
    rw [weierstrassPoint_snd, weierstrassPoint_fst]; field_simp [hden]; ring

@[simp]
theorem circleStereoLeftEquiv_apply (p : {p : ℝ × ℝ // p ∈ unitCircleSet ∧ p.1 ≠ -1}) :
    circleStereoLeftEquiv p = (p : ℝ × ℝ).2 / ((p : ℝ × ℝ).1 + 1) := (rfl)

@[simp]
theorem circleStereoLeftEquiv_symm_apply (t : ℝ) :
    (circleStereoLeftEquiv.symm t : ℝ × ℝ) = weierstrassPoint t := (rfl)

/-- Coordinate-swap equivalence between `{p ∈ unitCircleSet | p.1 ≠ -1}` and the domain of
Mathlib's `circleEquivGen`. -/
def circleSwapLeftEquiv :
    {p : ℝ × ℝ // p ∈ unitCircleSet ∧ p.1 ≠ -1} ≃
      {p : ℝ × ℝ // p.1 ^ 2 + p.2 ^ 2 = 1 ∧ p.2 ≠ -1} where
  toFun p := ⟨(p : ℝ × ℝ).swap, by simpa [add_comm] using mem_unitCircleSet.mp p.2.1, p.2.2⟩
  invFun q := ⟨(q : ℝ × ℝ).swap, by rw [mem_unitCircleSet]; simpa [add_comm] using q.2.1, q.2.2⟩
  left_inv p := by ext <;> rfl
  right_inv q := by ext <;> rfl

@[simp]
theorem circleSwapLeftEquiv_apply (p : {p : ℝ × ℝ // p ∈ unitCircleSet ∧ p.1 ≠ -1}) :
    (circleSwapLeftEquiv p : ℝ × ℝ) = (p : ℝ × ℝ).swap := (rfl)

/-- Bridge between `circleStereoLeftEquiv.symm` and Mathlib's `circleEquivGen` via `Prod.swap`. -/
theorem circleStereoLeftEquiv_symm_eq_swap_circleEquivGen (t : ℝ) :
    (circleStereoLeftEquiv.symm t : ℝ × ℝ) =
      (circleEquivGen (K := ℝ) (fun _ => by positivity) t : ℝ × ℝ).swap := by
  rw [circleStereoLeftEquiv_symm_apply, circleEquivGen_apply]
  ext
  · rw [weierstrassPoint_fst]; rfl
  · rw [weierstrassPoint_snd]; rfl

/-- Bridge between `circleStereoLeftEquiv` and `(circleEquivGen ...).symm` via
`circleSwapLeftEquiv`. -/
theorem circleStereoLeftEquiv_eq_circleEquivGen_symm_swap
    (p : {p : ℝ × ℝ // p ∈ unitCircleSet ∧ p.1 ≠ -1}) :
    circleStereoLeftEquiv p =
      (circleEquivGen (K := ℝ) (fun _ => by positivity)).symm (circleSwapLeftEquiv p) := by
  rw [circleStereoLeftEquiv_apply, circleEquivGen_symm_apply, circleSwapLeftEquiv_apply]; rfl

/-! ### Derivatives, rational trig substitution, and `MvPolynomial` rationalization -/

/-- Derivative of `y(t) = 2 * t / (1 + t ^ 2)`. -/
theorem hasDerivAt_weierstrass_snd (t : ℝ) :
    HasDerivAt (fun u => 2 * u / (1 + u ^ 2)) (2 * (1 - t ^ 2) / (1 + t ^ 2) ^ 2) t := by
  have hnum : HasDerivAt (fun u : ℝ => 2 * u) 2 t := by simpa using (hasDerivAt_id' t).const_mul 2
  have hpoly : HasDerivAt (fun u : ℝ => 1 + u ^ 2) (2 * t) t := by
    simpa using (hasDerivAt_pow 2 t).const_add (1 : ℝ)
  convert hnum.div hpoly (by positivity) using 1; ring

/-- Derivative of `x(t) = (1 - t ^ 2) / (1 + t ^ 2)`. -/
theorem hasDerivAt_weierstrass_fst (t : ℝ) :
    HasDerivAt (fun u => (1 - u ^ 2) / (1 + u ^ 2)) (-4 * t / (1 + t ^ 2) ^ 2) t := by
  convert ((hasDerivAt_pow 2 t).const_sub (1 : ℝ)).div ((hasDerivAt_pow 2 t).const_add (1 : ℝ))
    (by positivity) using 1; ring

/-- Differential relation `dθ = 2 / (1 + t ^ 2) dt` via `θ(t) = 2 * arctan t`. -/
theorem hasDerivAt_two_mul_arctan (t : ℝ) :
    HasDerivAt (fun u => 2 * Real.arctan u) (2 / (1 + t ^ 2)) t := by
  convert (Real.hasDerivAt_arctan t).const_mul 2 using 1; ring

/-- Derivative of `θ ↦ tan (θ / 2)` when `cos (θ / 2) ≠ 0`. -/
theorem hasDerivAt_tan_half {θ : ℝ} (hθ : Real.cos (θ / 2) ≠ 0) :
    HasDerivAt (fun x => Real.tan (x / 2)) (1 / (2 * Real.cos (θ / 2) ^ 2)) θ := by
  have hdiv : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) θ := by
    simpa using (hasDerivAt_id' θ).div_const (2 : ℝ)
  change HasDerivAt (Real.tan ∘ fun x => x / 2) _ θ
  convert (Real.hasDerivAt_tan hθ).comp θ hdiv using 1; ring

private theorem continuous_weierstrassPoint : Continuous weierstrassPoint := by
  have hfn : weierstrassPoint = fun t => ((1 - t ^ 2) / (1 + t ^ 2), 2 * t / (1 + t ^ 2)) :=
    funext fun t => Prod.ext (weierstrassPoint_fst t) (weierstrassPoint_snd t)
  rw [hfn]
  exact Continuous.prodMk
    (Continuous.div (by fun_prop) (by fun_prop) (fun t => by positivity))
    (Continuous.div (by fun_prop) (by fun_prop) (fun t => by positivity))

/-- Weierstrass substitution formula for rational trigonometric integrals on `[[a, b]]`. -/
theorem integral_rational_trig_weierstrass {a b : ℝ}
    (hcos : ∀ θ ∈ Set.uIcc a b, Real.cos (θ / 2) ≠ 0) {R : ℝ × ℝ → ℝ}
    (hR : ContinuousOn R (circlePoint '' Set.uIcc a b)) :
    ∫ θ in a..b, R (Real.cos θ, Real.sin θ) =
      ∫ t in Real.tan (a / 2)..Real.tan (b / 2), R (weierstrassPoint t) * (2 / (1 + t ^ 2)) := by
  set f : ℝ → ℝ := fun θ => Real.tan (θ / 2)
  set f' : ℝ → ℝ := fun θ => 1 / (2 * Real.cos (θ / 2) ^ 2)
  set g : ℝ → ℝ := fun t => R (weierstrassPoint t) * (2 / (1 + t ^ 2))
  have hf_deriv : ∀ θ ∈ Set.uIcc a b, HasDerivAt f (f' θ) θ :=
    fun θ hθ => hasDerivAt_tan_half (hcos θ hθ)
  have hf'_cont : ContinuousOn f' (Set.uIcc a b) :=
    ContinuousOn.div continuousOn_const
      (continuousOn_const.mul ((Real.continuous_cos.comp (by fun_prop)).pow 2).continuousOn)
      fun θ hθ => mul_ne_zero two_ne_zero (pow_ne_zero 2 (hcos θ hθ))
  have hmaps : Set.MapsTo weierstrassPoint (f '' Set.uIcc a b) (circlePoint '' Set.uIcc a b) :=
    fun _ ⟨θ, hθ, ht⟩ => ⟨θ, hθ, ht ▸ (weierstrassPoint_tan_half (hcos θ hθ)).symm⟩
  have hg_cont : ContinuousOn g (f '' Set.uIcc a b) :=
    (hR.comp continuous_weierstrassPoint.continuousOn hmaps).mul <|
      Continuous.continuousOn <|
        Continuous.div continuous_const (by fun_prop) (fun t => by positivity)
  rw [← intervalIntegral.integral_comp_mul_deriv' hf_deriv hf'_cont hg_cont]
  refine intervalIntegral.integral_congr fun θ hθ => ?_
  have hθc : Real.cos (θ / 2) ≠ 0 := hcos θ hθ
  have hwt : weierstrassPoint (f θ) = (Real.cos θ, Real.sin θ) := by
    rw [weierstrassPoint_tan_half hθc]; exact Prod.ext (circlePoint_fst θ) (circlePoint_snd θ)
  have hid : (2 / (1 + f θ ^ 2)) * f' θ = 1 := by
    have h1 : 1 + f θ ^ 2 = (Real.cos (θ / 2) ^ 2)⁻¹ := by
      simp only [f, Real.tan_eq_sin_div_cos, div_pow]
      rw [one_add_div (pow_ne_zero 2 hθc), Real.cos_sq_add_sin_sq, one_div]
    simp only [f', h1]; field_simp [hθc]
  simp only [Function.comp_apply, g, hwt, mul_assoc, hid, mul_one]

/-- Valuation in `Fin 2 → ℝ` corresponding to `weierstrassPoint t`. -/
noncomputable def weierstrassVec (t : ℝ) : Fin 2 → ℝ :=
  ![(weierstrassPoint t).1, (weierstrassPoint t).2]

@[simp]
theorem weierstrassVec_zero (t : ℝ) : weierstrassVec t 0 = (1 - t ^ 2) / (1 + t ^ 2) := by
  simp [weierstrassVec, weierstrassPoint_fst]

@[simp]
theorem weierstrassVec_one (t : ℝ) : weierstrassVec t 1 = 2 * t / (1 + t ^ 2) := by
  simp [weierstrassVec, weierstrassPoint_snd]

/-- Numerator polynomial obtained by substituting `x = (1 - t ^ 2) / (1 + t ^ 2)` and
`y = 2 * t / (1 + t ^ 2)` into `P : MvPolynomial (Fin 2) ℝ` and clearing `(1 + t ^ 2) ^ deg P`. -/
noncomputable def substWeierstrassNum (P : MvPolynomial (Fin 2) ℝ) : ℝ[X] :=
  ∑ s ∈ P.support,
    Polynomial.C (P.coeff s) * (1 - Polynomial.X ^ 2) ^ (s 0) * (2 * Polynomial.X) ^ (s 1) *
      (1 + Polynomial.X ^ 2) ^ (P.totalDegree - (s 0 + s 1))

/-- Evaluating `substWeierstrassNum P` at `t` equals
`(1 + t ^ 2) ^ P.totalDegree * P(x(t), y(t))`. -/
theorem eval_substWeierstrassNum (P : MvPolynomial (Fin 2) ℝ) (t : ℝ) :
    (substWeierstrassNum P).eval t =
      (1 + t ^ 2) ^ P.totalDegree * P.eval (weierstrassVec t) := by
  have hden : 1 + t ^ 2 ≠ 0 := by positivity
  rw [substWeierstrassNum, MvPolynomial.eval_eq', Polynomial.eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hdeg : s 0 + s 1 ≤ P.totalDegree := by
    simpa [Finsupp.sum_fintype, Fin.sum_univ_two] using MvPolynomial.le_totalDegree hs
  have hpow : (1 + t ^ 2) ^ P.totalDegree =
      (1 + t ^ 2) ^ (P.totalDegree - (s 0 + s 1)) * (1 + t ^ 2) ^ s 0 * (1 + t ^ 2) ^ s 1 := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_sub,
    Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_ofNat,
    Fin.prod_univ_two, weierstrassVec_zero, weierstrassVec_one]
  rw [div_pow, div_pow, hpow]; field_simp [hden]

/-- Rationalized numerator polynomial for `(P / Q)(cos θ, sin θ) dθ`. -/
noncomputable def rationalizeWeierstrassNum (P Q : MvPolynomial (Fin 2) ℝ) : ℝ[X] :=
  2 * (substWeierstrassNum P * (1 + Polynomial.X ^ 2) ^ Q.totalDegree)

/-- Rationalized denominator polynomial for `(P / Q)(cos θ, sin θ) dθ`. -/
noncomputable def rationalizeWeierstrassDen (P Q : MvPolynomial (Fin 2) ℝ) : ℝ[X] :=
  substWeierstrassNum Q * (1 + Polynomial.X ^ 2) ^ (P.totalDegree + 1)

/-- Any rational function `P(x, y) / Q(x, y) * (2 / (1 + t ^ 2))` on the unit circle reduces to an
explicit quotient of univariate polynomials `S₁(t) / S₂(t)` with nonvanishing denominator. -/
theorem rationalizeWeierstrass_eval {P Q : MvPolynomial (Fin 2) ℝ} {t : ℝ}
    (hQ : Q.eval (weierstrassVec t) ≠ 0) :
    (rationalizeWeierstrassDen P Q).eval t ≠ 0 ∧
      (P.eval (weierstrassVec t) / Q.eval (weierstrassVec t)) * (2 / (1 + t ^ 2)) =
        (rationalizeWeierstrassNum P Q).eval t / (rationalizeWeierstrassDen P Q).eval t := by
  have hden : 1 + t ^ 2 ≠ 0 := by positivity
  have hden_eval : (rationalizeWeierstrassDen P Q).eval t =
      ((1 + t ^ 2) ^ Q.totalDegree * Q.eval (weierstrassVec t)) *
        (1 + t ^ 2) ^ (P.totalDegree + 1) := by
    simp [rationalizeWeierstrassDen, eval_substWeierstrassNum Q t]
  refine ⟨by rw [hden_eval]; positivity, ?_⟩
  have hnum_eval : (rationalizeWeierstrassNum P Q).eval t =
      2 * (((1 + t ^ 2) ^ P.totalDegree * P.eval (weierstrassVec t)) *
        (1 + t ^ 2) ^ Q.totalDegree) := by
    simp [rationalizeWeierstrassNum, eval_substWeierstrassNum P t]
  rw [hnum_eval, hden_eval, pow_succ]
  field_simp [hden, hQ]; ring

/-- Specializing `rationalizeWeierstrass_eval` to `P = 1`, `Q = X₀` (`R(x, y) = 1 / x`) yields
`2 / (1 - t ^ 2)` whenever `1 - t ^ 2 ≠ 0`. -/
theorem rationalizeWeierstrass_sec {t : ℝ} (ht : 1 - t ^ 2 ≠ 0) :
    let P : MvPolynomial (Fin 2) ℝ := 1
    let Q : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 0
    (rationalizeWeierstrassNum P Q).eval t / (rationalizeWeierstrassDen P Q).eval t =
      2 / (1 - t ^ 2) := by
  intro P Q
  have hden : 1 + t ^ 2 ≠ 0 := by positivity
  have hQ : Q.eval (weierstrassVec t) ≠ 0 := by
    simp [Q, weierstrassVec_zero, div_ne_zero ht hden]
  rw [← (rationalizeWeierstrass_eval hQ).2]
  simp only [P, Q, map_one, MvPolynomial.eval_X, weierstrassVec_zero]
  field_simp [ht, hden]

/-! ### Pythagorean triples from rational Weierstrass points -/

/-- Rational parameter `t = a / b` yields `(b ^ 2 - a ^ 2, 2 * a * b, a ^ 2 + b ^ 2)`. -/
theorem pythagoreanTriple_of_weierstrass_rat (a b : ℤ) :
    PythagoreanTriple (b ^ 2 - a ^ 2) (2 * a * b) (a ^ 2 + b ^ 2) := by
  change (b ^ 2 - a ^ 2) * (b ^ 2 - a ^ 2) + (2 * a * b) * (2 * a * b) =
    (a ^ 2 + b ^ 2) * (a ^ 2 + b ^ 2); ring

/-- Evaluating `weierstrassPoint` at `t = a / b` (`b ≠ 0`) recovers the cleared-denominator
Pythagorean triple. -/
theorem weierstrassPoint_rat_eq {a b : ℤ} (hb : b ≠ 0) :
    weierstrassPoint ((a : ℝ) / b) =
      (((b ^ 2 - a ^ 2 : ℤ) : ℝ) / (a ^ 2 + b ^ 2 : ℤ),
        ((2 * a * b : ℤ) : ℝ) / (a ^ 2 + b ^ 2 : ℤ)) := by
  have hbR : (b : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hb
  have hden : (a : ℝ) ^ 2 + (b : ℝ) ^ 2 ≠ 0 := by positivity
  ext
  · rw [weierstrassPoint_fst]; push_cast; field_simp [hbR, hden]; ring
  · rw [weierstrassPoint_snd]; push_cast; field_simp [hbR, hden]; ring

/-- Conversely, any Pythagorean triple `(X, Y, Z)` with `X + Z ≠ 0` comes (up to the integer
factor `2 * (X + Z)`) from `a = Y`, `b = X + Z`, i.e., `t = Y / (X + Z)`. -/
theorem pythagoreanTriple_weierstrass_converse {X Y Z : ℤ} (h : PythagoreanTriple X Y Z)
    (hXZ : X + Z ≠ 0) :
    let a := Y
    let b := X + Z
    b ≠ 0 ∧ PythagoreanTriple (b ^ 2 - a ^ 2) (2 * a * b) (a ^ 2 + b ^ 2) ∧
      (b ^ 2 - a ^ 2, 2 * a * b, a ^ 2 + b ^ 2) =
        (2 * (X + Z) * X, 2 * (X + Z) * Y, 2 * (X + Z) * Z) := by
  refine ⟨hXZ, pythagoreanTriple_of_weierstrass_rat Y (X + Z), ?_⟩
  have hsq : X * X + Y * Y = Z * Z := h.eq
  ext <;> dsimp only
  · linear_combination -hsq
  · ring
  · linear_combination hsq

/-- Rational point recovery on the unit circle for a Pythagorean triple with `X + Z ≠ 0`. -/
theorem pythagoreanTriple_rat_recovery {X Y Z : ℤ} (h : PythagoreanTriple X Y Z)
    (hXZ : X + Z ≠ 0) :
    Z ≠ 0 ∧ weierstrassPoint ((Y : ℝ) / (X + Z)) = ((X : ℝ) / Z, (Y : ℝ) / Z) := by
  have hZ : Z ≠ 0 := fun h0 => by
    have hsq : X * X + Y * Y = 0 := by simpa [h0] using h.eq
    have hX : X = 0 := by nlinarith
    exact hXZ (by rw [hX, h0, add_zero])
  refine ⟨hZ, ?_⟩
  rw [← Int.cast_add (R := ℝ) X Z, weierstrassPoint_rat_eq hXZ]
  have hconv := (pythagoreanTriple_weierstrass_converse h hXZ).2.2
  have h1 : (X + Z) ^ 2 - Y ^ 2 = 2 * (X + Z) * X := congrArg Prod.fst hconv
  have h2 : 2 * Y * (X + Z) = 2 * (X + Z) * Y := congrArg (fun p => p.2.1) hconv
  have h3 : Y ^ 2 + (X + Z) ^ 2 = 2 * (X + Z) * Z := congrArg (fun p => p.2.2) hconv
  have hXZR : (X : ℝ) + Z ≠ 0 := by exact_mod_cast hXZ
  have hZR : (Z : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hZ
  ext
  · rw [h1, h3]; push_cast; field_simp [hXZR, hZR]
  · rw [h2, h3]; push_cast; field_simp [hXZR, hZR]

/-- The excluded case `X + Z = 0` of a Pythagorean triple corresponds to the pole `(-1, 0)`. -/
theorem pythagoreanTriple_pole_case {X Y Z : ℤ} (h : PythagoreanTriple X Y Z)
    (hXZ : X + Z = 0) : Y = 0 ∧ X = -Z := by
  have hX : X = -Z := eq_neg_of_add_eq_zero_left hXZ
  have hY2 : Y * Y = 0 := by have hsq := h.eq; rw [hX] at hsq; linarith
  exact ⟨mul_self_eq_zero.mp hY2, hX⟩

/-! ### Modified Weierstrass stereographic projection from `(0, 1)` to the `x`-axis -/

/-- Projective stereographic projection from `D(0, 1)` onto the `x`-axis sends `(x, y)`
(`y ≠ 1`) to `(x / (1 - y), 0)` (Figure 2). -/
theorem projStereographic_projPointD_xAxisForm {x y : ℝ} (hy : y ≠ 1) :
    projStereographic projPointD xAxisForm (affineToProj (x, y)) =
      affineToProj (x / (1 - y), 0) := by
  have hu : (![0, 1, (1 : ℝ)] : Fin 3 → ℝ) ≠ 0 := Function.ne_iff.mpr ⟨2, by simp⟩
  have hv : (![x, y, (1 : ℝ)] : Fin 3 → ℝ) ≠ 0 := Function.ne_iff.mpr ⟨2, by simp⟩
  have hw : (![x / (1 - y), 0, (1 : ℝ)] : Fin 3 → ℝ) ≠ 0 := Function.ne_iff.mpr ⟨2, by simp⟩
  have hD : projPointD = Projectivization.mk ℝ ![0, 1, 1] hu := by
    rw [projPointD_eq, affineToProj_eq_mk]
  have hne : Projectivization.mk ℝ ![x, y, 1] hv ≠ projPointD := by
    rw [← affineToProj_eq_mk, projPointD_eq]
    exact fun h => hy (congrArg Prod.snd (affineToProj_injective h))
  have hy1 : 1 - y ≠ 0 := fun h0 => hy (by linarith)
  rw [affineToProj_eq_mk, affineToProj_eq_mk]
  refine projStereographic_affine_aux hu hv hw hD (by simp) hne hy1 ?_
  ext i; fin_cases i <;> dsimp
  · simp [xAxisForm_apply]; field_simp [hy1]
  · simp [xAxisForm_apply]
  · simp [xAxisForm_apply]

/-- Identity `cos θ / (1 - sin θ) = sec θ + tan θ` when `cos θ ≠ 0`. -/
theorem modWeierstrass_eq_sec_add_tan {θ : ℝ} (hθ : Real.cos θ ≠ 0) :
    Real.cos θ / (1 - Real.sin θ) = sec θ + Real.tan θ := by
  have hm : 1 - Real.sin θ ≠ 0 := one_sub_sin_ne_zero_of_cos_ne_zero hθ
  rw [sec_add_tan_eq_div, div_eq_div_iff hm hθ]; linarith [Real.cos_sq_add_sin_sq θ]

/-- Identity `cos θ / (1 - sin θ) = tan (θ / 2 + π / 4)` when `cos θ ≠ 0`. -/
theorem modWeierstrass_eq_tan_shifted {θ : ℝ} (hθ : Real.cos θ ≠ 0) :
    Real.cos θ / (1 - Real.sin θ) = Real.tan (θ / 2 + π / 4) :=
  (modWeierstrass_eq_sec_add_tan hθ).trans (tan_shifted_eq_sec_add_tan hθ).symm

/-- Evaluating `modWeierstrassPoint` at `tan (θ / 2 + π / 4)` yields `circlePoint θ`. -/
theorem modWeierstrassPoint_tan_shifted {θ : ℝ} (hθ : Real.cos θ ≠ 0) :
    modWeierstrassPoint (Real.tan (θ / 2 + π / 4)) = circlePoint θ := by
  ext
  · rw [modWeierstrassPoint_fst, circlePoint_fst, ← cos_eq_two_mul_tan_shifted_div hθ]
  · rw [modWeierstrassPoint_snd, circlePoint_snd, ← sin_eq_tan_shifted_sq_sub_one_div hθ]

/-- Projective stereographic projection from `D(0, 1)` onto the `x`-axis sends `circlePoint θ`
to `(tan (θ / 2 + π / 4), 0)` when `cos θ ≠ 0`. -/
theorem projStereographic_circlePoint_top {θ : ℝ} (hθ : Real.cos θ ≠ 0) :
    projStereographic projPointD xAxisForm (affineToProj (circlePoint θ)) =
      affineToProj (Real.tan (θ / 2 + π / 4), 0) := by
  have hy : Real.sin θ ≠ 1 := fun h1 => one_sub_sin_ne_zero_of_cos_ne_zero hθ (by linarith)
  have hcp : circlePoint θ = (Real.cos θ, Real.sin θ) :=
    Prod.ext (circlePoint_fst θ) (circlePoint_snd θ)
  rw [hcp, projStereographic_projPointD_xAxisForm hy, modWeierstrass_eq_tan_shifted hθ]

/-- Slope relation `-1 / s = (y - 1) / x` and `x = s * (1 - y)` for the secant line through
`(0, 1)`, `(x, y)`, and `(s, 0)`. -/
theorem modWeierstrass_slope_eq {x y s : ℝ} (hx : x ≠ 0) (hy : y ≠ 1) (hs : s = x / (1 - y)) :
    s ≠ 0 ∧ -1 / s = (y - 1) / x ∧ x = s * (1 - y) := by
  have hy1 : 1 - y ≠ 0 := fun h0 => hy (by linarith)
  refine ⟨by rw [hs]; exact div_ne_zero hx hy1, ?_, ?_⟩
  · rw [hs]; field_simp [hx, hy1]; ring
  · rw [hs]; field_simp [hy1]

/-- Collinearity of `D(0, 1)`, `(x / (1 - y), 0)`, and `(x, y)` whenever `y ≠ 1`. -/
theorem collinear_top_pole_xAxis {x y : ℝ} (hy : y ≠ 1) :
    Collinear ℝ ({eucD, !₂[x / (1 - y), 0], !₂[x, y]} : Set (EuclideanSpace ℝ (Fin 2))) := by
  have hy1 : 1 - y ≠ 0 := fun h0 => hy (by linarith)
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨eucD, !₂[x / (1 - y), 0] - eucD, fun p hp => ?_⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩
  · refine ⟨1 - y, ?_⟩
    ext i; fin_cases i <;> dsimp
    · simp; field_simp [hy1]
    · simp

/-- Collinearity of `D(0, 1)`, `S(sec θ + tan θ, 0)`, and `C(cos θ, sin θ)` when `cos θ ≠ 0`. -/
theorem collinear_eucD_eucS_eucC {θ : ℝ} (hθ : Real.cos θ ≠ 0) :
    Collinear ℝ ({eucD, eucS θ, eucC θ} : Set (EuclideanSpace ℝ (Fin 2))) := by
  have hy : Real.sin θ ≠ 1 := fun h1 => one_sub_sin_ne_zero_of_cos_ne_zero hθ (by linarith)
  have hS : eucS θ = !₂[Real.cos θ / (1 - Real.sin θ), 0] := by
    ext i; fin_cases i <;> dsimp <;> simp [modWeierstrass_eq_sec_add_tan hθ]
  have hC : eucC θ = !₂[Real.cos θ, Real.sin θ] := by ext i; fin_cases i <;> dsimp <;> simp
  rw [hS, hC]; exact collinear_top_pole_xAxis hy

/-- In Figure 2, the chord from `D(0, 1)` to `E(1, 0)` makes angle `π / 4` with `D O`. -/
theorem angle_eucO_eucD_eucE : ∠ eucO eucD eucE = π / 4 := by
  have he1 : eucO - eucD = !₂[0, -1] := by ext i; fin_cases i <;> dsimp <;> simp
  have he2 : eucE - eucD = !₂[1, -1] := by ext i; fin_cases i <;> dsimp <;> simp
  have hi : ⟪eucO - eucD, eucE - eucD⟫ = 1 := by
    rw [he1, he2]; simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  have hn1 : ‖eucO - eucD‖ = 1 := by rw [he1, EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp
  have hn2 : ‖eucE - eucD‖ = Real.sqrt 2 := by
    rw [he2, EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp; norm_num
  have hcos : 1 / Real.sqrt 2 = Real.cos (π / 4) := by
    rw [Real.cos_pi_div_four]
    have hsq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    field_simp; linarith
  rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub, InnerProductGeometry.angle, hi, hn1, hn2,
    one_mul, hcos]
  exact Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])

/-- Algebraic derivation of `modWeierstrassPoint s` from `x ^ 2 + y ^ 2 = 1`, `y ≠ 1`,
and `x = s * (1 - y)`. -/
theorem eq_modWeierstrassPoint_of_unitCircle {x y s : ℝ} (hxy : x ^ 2 + y ^ 2 = 1)
    (hy : y ≠ 1) (hs : x = s * (1 - y)) : (x, y) = modWeierstrassPoint s := by
  have hy1 : 1 - y ≠ 0 := fun h0 => hy (by linarith)
  have hden : s ^ 2 + 1 ≠ 0 := by positivity
  have hy_eq : y = (s ^ 2 - 1) / (s ^ 2 + 1) := by
    have hmul : (1 - y) * ((s ^ 2 + 1) * y - (s ^ 2 - 1)) = 0 := by
      have hxsq : x ^ 2 = s ^ 2 * (1 - y) ^ 2 := by rw [hs]; ring
      linear_combination -hxy + hxsq
    rw [eq_div_iff hden]; linarith [(mul_eq_zero.mp hmul).resolve_left hy1]
  ext
  · rw [modWeierstrassPoint_fst, hs, hy_eq]; field_simp [hden]; ring
  · rw [modWeierstrassPoint_snd, hy_eq]

/-- Mathlib's `stereographic` from `(0, 1)` sends `unitSpherePoint θ` (`sin θ ≠ 1`) to
`(2 * cos θ / (1 - sin θ), 0)`. -/
theorem stereographic_top_unitSpherePoint {θ : ℝ} (hθ : Real.sin θ ≠ 1)
    {v : EuclideanSpace ℝ (Fin 2)} (hv_eq : v = !₂[0, 1]) (hv : ‖v‖ = 1) :
    (unitSpherePoint θ : EuclideanSpace ℝ (Fin 2)) ≠ v ∧
      (stereographic hv (unitSpherePoint θ) : EuclideanSpace ℝ (Fin 2)) 0 =
        2 * (Real.cos θ / (1 - Real.sin θ)) ∧
      (stereographic hv (unitSpherePoint θ) : EuclideanSpace ℝ (Fin 2)) 1 = 0 := by
  subst hv_eq
  have hne : (unitSpherePoint θ : EuclideanSpace ℝ (Fin 2)) ≠ !₂[0, 1] := fun heq =>
    hθ (by simpa using congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) heq)
  set w : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  have hvw : ⟪(!₂[0, 1] : EuclideanSpace ℝ (Fin 2)), w⟫ = 0 := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, w]
  have hx : (unitSpherePoint θ : EuclideanSpace ℝ (Fin 2)) =
      Real.sin θ • !₂[0, 1] + Real.cos θ • w := by
    ext i; fin_cases i <;> dsimp <;> simp [w]
  rw [stereographic_fin2_ortho hv hvw hx]
  refine ⟨hne, ?_, by simp [w]⟩
  simp only [PiLp.smul_apply, smul_eq_mul, w, Matrix.cons_val_zero, mul_one]; ring

/-- Corollary matching `stereographic` from `(0, 1)` with `2 * tan (θ / 2 + π / 4)`. -/
theorem stereographic_top_unitSpherePoint_eq_two_mul_tan_shifted {θ : ℝ} (hθ : Real.cos θ ≠ 0)
    {v : EuclideanSpace ℝ (Fin 2)} (hv_eq : v = !₂[0, 1]) (hv : ‖v‖ = 1) :
    (stereographic hv (unitSpherePoint θ) : EuclideanSpace ℝ (Fin 2)) 0 =
      2 * Real.tan (θ / 2 + π / 4) := by
  have hs : Real.sin θ ≠ 1 := fun h1 => one_sub_sin_ne_zero_of_cos_ne_zero hθ (by linarith)
  rw [(stereographic_top_unitSpherePoint hs hv_eq hv).2.1, modWeierstrass_eq_tan_shifted hθ]

/-- The second coordinate of `modWeierstrassPoint s` is never `1`. -/
theorem modWeierstrassPoint_snd_ne_one (s : ℝ) : (modWeierstrassPoint s).2 ≠ 1 := by
  rw [modWeierstrassPoint_snd]; intro h
  have hden : s ^ 2 + 1 ≠ 0 := by positivity
  rw [div_eq_iff hden] at h; linarith

/-- Modified Weierstrass stereographic projection from `(0, 1)` as a bijection from
`{p ∈ unitCircleSet | p.2 ≠ 1}` onto `ℝ`. -/
noncomputable def circleStereoTopEquiv :
    {p : ℝ × ℝ // p ∈ unitCircleSet ∧ p.2 ≠ 1} ≃ ℝ where
  toFun p := (p : ℝ × ℝ).1 / (1 - (p : ℝ × ℝ).2)
  invFun s := ⟨modWeierstrassPoint s, modWeierstrassPoint_mem_unitCircleSet s,
    modWeierstrassPoint_snd_ne_one s⟩
  left_inv p := by
    apply Subtype.ext
    have hy1 : 1 - (p : ℝ × ℝ).2 ≠ 0 := fun h0 => p.2.2 (by linarith)
    have hs : (p : ℝ × ℝ).1 = ((p : ℝ × ℝ).1 / (1 - (p : ℝ × ℝ).2)) * (1 - (p : ℝ × ℝ).2) := by
      field_simp [hy1]
    exact (eq_modWeierstrassPoint_of_unitCircle (mem_unitCircleSet.mp p.2.1) p.2.2 hs).symm
  right_inv s := by
    dsimp; have hden : s ^ 2 + 1 ≠ 0 := by positivity
    rw [modWeierstrassPoint_fst, modWeierstrassPoint_snd]; field_simp [hden]; ring

@[simp]
theorem circleStereoTopEquiv_apply (p : {p : ℝ × ℝ // p ∈ unitCircleSet ∧ p.2 ≠ 1}) :
    circleStereoTopEquiv p = (p : ℝ × ℝ).1 / (1 - (p : ℝ × ℝ).2) := (rfl)

@[simp]
theorem circleStereoTopEquiv_symm_apply (s : ℝ) :
    (circleStereoTopEquiv.symm s : ℝ × ℝ) = modWeierstrassPoint s := (rfl)

/-- Derivative of `y(s) = (s ^ 2 - 1) / (s ^ 2 + 1)`. -/
theorem hasDerivAt_modWeierstrass_snd (s : ℝ) :
    HasDerivAt (fun u => (u ^ 2 - 1) / (u ^ 2 + 1)) (4 * s / (s ^ 2 + 1) ^ 2) s := by
  convert ((hasDerivAt_pow 2 s).sub_const (1 : ℝ)).div ((hasDerivAt_pow 2 s).add_const (1 : ℝ))
    (by positivity) using 1; ring

/-- Derivative of `x(s) = 2 * s / (s ^ 2 + 1)`. -/
theorem hasDerivAt_modWeierstrass_fst (s : ℝ) :
    HasDerivAt (fun u => 2 * u / (u ^ 2 + 1)) (2 * (1 - s ^ 2) / (s ^ 2 + 1) ^ 2) s := by
  have hnum : HasDerivAt (fun u : ℝ => 2 * u) 2 s := by simpa using (hasDerivAt_id' s).const_mul 2
  have hpoly : HasDerivAt (fun u : ℝ => u ^ 2 + 1) (2 * s) s := by
    simpa using (hasDerivAt_pow 2 s).add_const (1 : ℝ)
  convert hnum.div hpoly (by positivity) using 1; ring

/-- Differential relation `dθ = 2 / (s ^ 2 + 1) ds` via `θ(s) = 2 * arctan s - π / 2`. -/
theorem hasDerivAt_two_mul_arctan_sub_pi_div_two (s : ℝ) :
    HasDerivAt (fun u => 2 * Real.arctan u - π / 2) (2 / (s ^ 2 + 1)) s := by
  convert ((Real.hasDerivAt_arctan s).const_mul 2).sub_const (π / 2) using 1; ring

private theorem hasDerivAt_tan_shifted {θ : ℝ} (hθ : Real.cos θ ≠ 0) :
    HasDerivAt (fun x => Real.tan (x / 2 + π / 4))
      (1 / (2 * Real.cos (θ / 2 + π / 4) ^ 2)) θ := by
  have hc := cos_shifted_ne_zero_of_cos_ne_zero hθ
  have harg : HasDerivAt (fun x : ℝ => x / 2 + π / 4) (1 / 2) θ := by
    simpa using ((hasDerivAt_id' θ).div_const (2 : ℝ)).add_const (π / 4)
  change HasDerivAt (Real.tan ∘ fun x => x / 2 + π / 4) _ θ
  convert (Real.hasDerivAt_tan hc).comp θ harg using 1; ring

/-- Secant integration via modified Weierstrass stereographic projection:
`∫ θ in a..b, sec θ = ∫ s in s(a)..s(b), ((s^2+1)/(2s)) * (2/(s^2+1)) =`
`∫ s in s(a)..s(b), s⁻¹ = log |s(b)| - log |s(a)|`. -/
theorem integral_sec_via_modWeierstrass_stereo {a b : ℝ}
    (hcos : ∀ θ ∈ Set.uIcc a b, Real.cos θ ≠ 0) :
    (∫ θ in a..b, sec θ) =
        ∫ s in Real.tan (a / 2 + π / 4)..Real.tan (b / 2 + π / 4),
          ((s ^ 2 + 1) / (2 * s)) * (2 / (s ^ 2 + 1)) ∧
      (∫ s in Real.tan (a / 2 + π / 4)..Real.tan (b / 2 + π / 4),
          ((s ^ 2 + 1) / (2 * s)) * (2 / (s ^ 2 + 1))) =
        ∫ s in Real.tan (a / 2 + π / 4)..Real.tan (b / 2 + π / 4), s⁻¹ ∧
      (∫ s in Real.tan (a / 2 + π / 4)..Real.tan (b / 2 + π / 4), s⁻¹) =
        Real.log |Real.tan (b / 2 + π / 4)| - Real.log |Real.tan (a / 2 + π / 4)| := by
  set φ : ℝ → ℝ := fun θ => Real.tan (θ / 2 + π / 4)
  set φ' : ℝ → ℝ := fun θ => 1 / (2 * Real.cos (θ / 2 + π / 4) ^ 2)
  set g : ℝ → ℝ := fun s => ((s ^ 2 + 1) / (2 * s)) * (2 / (s ^ 2 + 1))
  have hφ_deriv : ∀ θ ∈ Set.uIcc a b, HasDerivAt φ (φ' θ) θ :=
    fun θ hθ => hasDerivAt_tan_shifted (hcos θ hθ)
  have hφ_cont : ContinuousOn φ (Set.uIcc a b) := by
    simp only [φ, Real.tan_eq_sin_div_cos]
    exact ContinuousOn.div (Real.continuous_sin.comp (by fun_prop)).continuousOn
      (Real.continuous_cos.comp (by fun_prop)).continuousOn
      (fun θ hθ => cos_shifted_ne_zero_of_cos_ne_zero (hcos θ hθ))
  have hφ'_cont : ContinuousOn φ' (Set.uIcc a b) :=
    ContinuousOn.div continuousOn_const
      (continuousOn_const.mul ((Real.continuous_cos.comp (by fun_prop)).pow 2).continuousOn)
      fun θ hθ =>
        mul_ne_zero two_ne_zero (pow_ne_zero 2 (cos_shifted_ne_zero_of_cos_ne_zero (hcos θ hθ)))
  have hg_cont : ContinuousOn g (φ '' Set.uIcc a b) := by
    refine ContinuousOn.mul (ContinuousOn.div (by fun_prop) (by fun_prop) ?_) ?_
    · rintro _ ⟨θ, hθ, rfl⟩
      exact mul_ne_zero two_ne_zero (tan_shifted_ne_zero_of_cos_ne_zero (hcos θ hθ))
    · exact Continuous.continuousOn <|
        Continuous.div continuous_const (by fun_prop) (fun s => by positivity)
  have hzero_not_mem : (0 : ℝ) ∉ Set.uIcc (φ a) (φ b) := fun h0 =>
    let ⟨θ, hθ, hθ0⟩ := intermediate_value_uIcc hφ_cont h0
    tan_shifted_ne_zero_of_cos_ne_zero (hcos θ hθ) hθ0
  have hstep1 : (∫ θ in a..b, sec θ) = ∫ s in φ a..φ b, g s := by
    rw [← intervalIntegral.integral_comp_mul_deriv' hφ_deriv hφ'_cont hg_cont]
    refine intervalIntegral.integral_congr fun θ hθ => ?_
    have hθc : Real.cos θ ≠ 0 := hcos θ hθ
    set c := Real.cos (θ / 2 + π / 4)
    have hsc : c ≠ 0 := cos_shifted_ne_zero_of_cos_ne_zero hθc
    have hst : φ θ ≠ 0 := tan_shifted_ne_zero_of_cos_ne_zero hθc
    have h1 : φ θ ^ 2 + 1 = (c ^ 2)⁻¹ := by
      simp only [φ, Real.tan_eq_sin_div_cos, div_pow]
      rw [div_add_one (pow_ne_zero 2 hsc), Real.sin_sq_add_cos_sq, one_div]
    have hsec : (φ θ ^ 2 + 1) / (2 * φ θ) = sec θ := by
      rw [sec_eq_one_div, cos_eq_two_mul_tan_shifted_div hθc]
      change (φ θ ^ 2 + 1) / (2 * φ θ) = 1 / (2 * φ θ / (φ θ ^ 2 + 1))
      have hden : φ θ ^ 2 + 1 ≠ 0 := by positivity
      field_simp [hst, hden]
    have hid : (2 / (φ θ ^ 2 + 1)) * φ' θ = 1 := by
      change (2 / (φ θ ^ 2 + 1)) * (1 / (2 * c ^ 2)) = 1
      rw [h1]; field_simp [hsc]
    simp only [Function.comp_apply, g, hsec, mul_assoc, hid, mul_one]
  have hstep2 : (∫ s in φ a..φ b, g s) = ∫ s in φ a..φ b, s⁻¹ := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    have hs0 : s ≠ 0 := fun h0 => hzero_not_mem (h0 ▸ hs)
    have hden : s ^ 2 + 1 ≠ 0 := by positivity
    simp only [g]; field_simp [hs0, hden]
  have hstep3 : (∫ s in φ a..φ b, s⁻¹) = Real.log |φ b| - Real.log |φ a| := by
    rw [integral_inv hzero_not_mem]
    have ha0 : φ a ≠ 0 := fun h0 => hzero_not_mem (h0 ▸ left_mem_uIcc)
    have hb0 : φ b ≠ 0 := fun h0 => hzero_not_mem (h0 ▸ right_mem_uIcc)
    have hpos_div : 0 < φ b / φ a := by
      by_contra hle; push Not at hle
      rcases div_neg_iff.mp (lt_of_le_of_ne hle (div_ne_zero hb0 ha0)) with
        ⟨hb_pos, ha_neg⟩ | ⟨hb_neg, ha_pos⟩
      · exact hzero_not_mem (Set.Icc_subset_uIcc ⟨ha_neg.le, hb_pos.le⟩)
      · exact hzero_not_mem (Set.Icc_subset_uIcc' ⟨hb_neg.le, ha_pos.le⟩)
    rw [← abs_of_pos hpos_div, abs_div,
      Real.log_div (abs_ne_zero.mpr hb0) (abs_ne_zero.mpr ha0)]
  exact ⟨hstep1, hstep2, hstep3⟩

end Papers.arxiv_2204_11187
