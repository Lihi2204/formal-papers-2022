module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gábor Péter Nagy, "Thin Sidon sets and the
   nonlinearity of vectorial Boolean functions", arXiv:2212.05887v1,
   https://arxiv.org/abs/2212.05887. Copyright © 2022 Gábor Péter Nagy, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.LangWeilHypersurface.AbsoluteIrreducibility
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.Genus
public import TauCeti.RingTheory.MvPolynomial.Dehomogenization
public import TauCeti.RingTheory.MvPolynomial.OrderAt

import PaperLib.AlgebraicGeometry.LangWeilHypersurface.ZetaSchmidt
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.RingTheory.Polynomial.GaussLemma
import TauCeti.Algebra.MvPolynomial.Fin.Two
import TauCeti.Algebra.Polynomial.Bivariate
import TauCeti.AlgebraicGeometry.EllipticCurve.HasseBound
import TauCeti.FieldTheory.FunctionField.ArtinSchreier.Genus
import TauCeti.FieldTheory.FunctionField.Elliptic.Basic
import TauCeti.FieldTheory.FunctionField.Place.Extension.Degree
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order
import TauCeti.FieldTheory.FunctionField.PlaneCurve.Basic
import TauCeti.FieldTheory.FunctionField.PlaneCurve.ConstantField
import TauCeti.FieldTheory.FunctionField.RiemannRoch.Equiv
import TauCeti.FieldTheory.RatFunc.Transcendental

/-!
# Genus-One Completeness Curves Over Characteristic-Two Finite Fields

This module formalizes the two algebraic-curve completeness lemmas over finite fields of
characteristic `2` used to prove the completeness of non-divisible conic Sidon sets in
`arXiv:2212.05887v1`:

1. For any finite field `F` of characteristic `2` with `16 ≤ Fintype.card F` and any `c ∈ F` with
   `c ≠ 0` and `c ≠ 1`, the plane cubic curve
   `x ^ 2 * y + x * y ^ 2 + c * x * y + x ^ 2 + y ^ 2 + x + y = 0` has an `F`-rational point with
   `x ≠ 0` and `y ≠ 0` (and hence automatically `x ≠ y`, `x ≠ 1`, `y ≠ 1`), proved via an explicit
   birational transformation to an elliptic Weierstrass curve and the Hasse bound.
2. For any field `F` of characteristic `2`, element `γ : F` with `X ^ 2 + γ X + 1` irreducible over
   `F`, and `c : F` with `c ≠ 0` and `c ≠ γ ^ 3`, the degree-`4` homogeneous plane polynomial
   `F_c(X, Y, Z) = (X ^ 2 + γ X Z + Z ^ 2)(Y ^ 2 + γ Y Z + Z ^ 2) + c (X + Y) Z ^ 3` has ordinary
   double points of multiplicity `2` with distinct tangent lines at `(1 : 0 : 0)` and `(0 : 1 : 0)`,
   is smooth at all other geometric points, is absolutely irreducible, defines a function field of
   genus `1` (over any perfect field `F` of characteristic `2`), and over any finite field `F` of
   characteristic `2` admits an `F`-rational affine zero `(x, y)` with `x ≠ y`.

## Main declarations

* `Papers.arxiv_2212_05887.exists_hyperbola_completeness_sol`: nonzero `F`-rational solution of
  `x ^ 2 * y + x * y ^ 2 + c * x * y + x ^ 2 + y ^ 2 + x + y = 0` for `16 ≤ Fintype.card F`.
* `Papers.arxiv_2212_05887.exists_hyperbola_completeness_sol_distinct`: strengthened form also
  recording `x ≠ y`, `x ≠ 1`, and `y ≠ 1`.
* `Papers.arxiv_2212_05887.ellipseCompletenessHomPoly`,
  `Papers.arxiv_2212_05887.ellipseCompletenessAffPoly`: homogeneous and affine polynomials
  defining the quartic curve `Γ_c`.
* `Papers.arxiv_2212_05887.forall_aeval_pderiv_ellipseCompletenessHomPoly_eq_zero_iff`,
  `Papers.arxiv_2212_05887.orderAt_zero_dehomogenize_zero_ellipseCompletenessHomPoly`,
  `Papers.arxiv_2212_05887.orderAt_zero_dehomogenize_one_ellipseCompletenessHomPoly`,
  `Papers.arxiv_2212_05887.exists_tangent_cone_dehomogenize_zero_ellipseCompletenessHomPoly`,
  `Papers.arxiv_2212_05887.exists_tangent_cone_dehomogenize_one_ellipseCompletenessHomPoly`:
  singular locus and ordinary double point structure at `(1 : 0 : 0)` and `(0 : 1 : 0)`.
* `Papers.arxiv_2212_05887.isAbsolutelyIrreducible_ellipseCompletenessAffPoly`,
  `Papers.arxiv_2212_05887.isAbsolutelyIrreducible_ellipseCompletenessHomPoly`: absolute
  irreducibility of the affine and projective quartic equations.
* `Papers.arxiv_2212_05887.isFunctionField_of_aeval_ellipseCompletenessAffPoly`,
  `Papers.arxiv_2212_05887.isIntegrallyClosedIn_of_aeval_ellipseCompletenessAffPoly`,
  `Papers.arxiv_2212_05887.genus_eq_one_of_aeval_ellipseCompletenessAffPoly`,
  `Papers.arxiv_2212_05887.exists_functionField_ellipseCompletenessAffPoly`: function field of
  `Γ_c`, exactness of constants, proof that its genus equals `1`, and canonical existence over `F`.
* `Papers.arxiv_2212_05887.exists_ellipse_completeness_sol`: existence of `x, y ∈ F` with `x ≠ y`
  and `F_c(x, y, 1) = 0`.

## Source correspondence

* `\label{lm:hyperbolacomplete}` (`arXiv:2212.05887v1`):
  `Papers.arxiv_2212_05887.exists_hyperbola_completeness_sol`,
  `Papers.arxiv_2212_05887.exists_hyperbola_completeness_sol_distinct`.
* `\label{lm:ellipsecomplete}` (`arXiv:2212.05887v1`):
  `Papers.arxiv_2212_05887.ellipseCompletenessHomPoly`,
  `Papers.arxiv_2212_05887.ellipseCompletenessAffPoly`,
  `Papers.arxiv_2212_05887.forall_aeval_pderiv_ellipseCompletenessHomPoly_eq_zero_iff`,
  `Papers.arxiv_2212_05887.orderAt_zero_dehomogenize_zero_ellipseCompletenessHomPoly`,
  `Papers.arxiv_2212_05887.orderAt_zero_dehomogenize_one_ellipseCompletenessHomPoly`,
  `Papers.arxiv_2212_05887.exists_tangent_cone_dehomogenize_zero_ellipseCompletenessHomPoly`,
  `Papers.arxiv_2212_05887.exists_tangent_cone_dehomogenize_one_ellipseCompletenessHomPoly`,
  `Papers.arxiv_2212_05887.isAbsolutelyIrreducible_ellipseCompletenessAffPoly`,
  `Papers.arxiv_2212_05887.isAbsolutelyIrreducible_ellipseCompletenessHomPoly`,
  `Papers.arxiv_2212_05887.isFunctionField_of_aeval_ellipseCompletenessAffPoly`,
  `Papers.arxiv_2212_05887.isIntegrallyClosedIn_of_aeval_ellipseCompletenessAffPoly`,
  `Papers.arxiv_2212_05887.genus_eq_one_of_aeval_ellipseCompletenessAffPoly`,
  `Papers.arxiv_2212_05887.exists_functionField_ellipseCompletenessAffPoly`,
  `Papers.arxiv_2212_05887.exists_ellipse_completeness_sol`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2212_05887

open scoped IntermediateField

/-! ### Characteristic-two algebraic helpers -/

private lemma char_two_eq_neg {R : Type*} [CommRing R] [CharP R 2] (a : R) : -a = a := by
  have h2 : (2 : R) = 0 := CharP.cast_eq_zero R 2
  linear_combination -a * h2

private lemma char_two_sub_eq_add {R : Type*} [CommRing R] [CharP R 2] (a b : R) :
    a - b = a + b := by
  rw [sub_eq_add_neg, char_two_eq_neg]

private lemma char_two_add_self {R : Type*} [CommRing R] [CharP R 2] (a : R) : a + a = 0 := by
  have h2 : (2 : R) = 0 := CharP.cast_eq_zero R 2
  linear_combination a * h2

private lemma char_two_add_eq_zero_iff {R : Type*} [CommRing R] [CharP R 2] {a b : R} :
    a + b = 0 ↔ a = b := by
  rw [← char_two_sub_eq_add, sub_eq_zero]

private lemma gamma_ne_zero_of_irreducible {F : Type*} [Field F] [CharP F 2] {γ : F}
    (hγ : Irreducible (Polynomial.X ^ 2 + Polynomial.C γ * Polynomial.X + 1 : Polynomial F)) :
    γ ≠ 0 := by
  rintro rfl
  have h2 : (2 : Polynomial F) = 0 := CharP.cast_eq_zero (Polynomial F) 2
  have hsq : (Polynomial.X ^ 2 + Polynomial.C (0 : F) * Polynomial.X + 1 : Polynomial F) =
      (Polynomial.X + 1) * (Polynomial.X + 1) := by
    simp only [map_zero, zero_mul, add_zero]
    linear_combination -Polynomial.X * h2
  rcases hγ.isUnit_or_isUnit hsq with hu | hu <;>
    exact Polynomial.not_isUnit_X_add_C 1 hu

/-! ### Part 1: Hyperbola completeness cubic via Weierstrass model and Hasse bound -/

section HyperbolaCompleteness

private noncomputable def hyperbolaWeierstrass {F : Type*} [Field F] (c : F) :
    WeierstrassCurve F :=
  { a₁ := 1
    a₂ := c⁻¹
    a₃ := 0
    a₄ := (c + 1) / c ^ 4
    a₆ := 0 }

private lemma hyperbolaWeierstrass_discriminant {F : Type*} [Field F] [CharP F 2]
    {c : F} (hc0 : c ≠ 0) (hc1 : c ≠ 1) :
    (hyperbolaWeierstrass c).Δ ≠ 0 := by
  have hc1' : c + 1 ≠ 0 := fun h ↦ hc1 (char_two_add_eq_zero_iff.mp h)
  rw [WeierstrassCurve.Δ_of_char_two, WeierstrassCurve.b₈_of_char_two]
  simp only [hyperbolaWeierstrass, one_pow, zero_pow (by positivity : 4 ≠ 0),
    zero_pow (by positivity : 3 ≠ 0), zero_pow (by positivity : 2 ≠ 0),
    mul_zero, zero_mul, add_zero, zero_add, one_mul]
  exact pow_ne_zero 2 (div_ne_zero hc1' (pow_ne_zero 4 hc0))

private lemma hyperbolaWeierstrass_rhs_factor {F : Type*} [Field F] [CharP F 2]
    {c : F} (hc0 : c ≠ 0) (u : F) :
    u ^ 3 + c⁻¹ * u ^ 2 + (c + 1) / c ^ 4 * u =
      u * (u + c⁻¹ ^ 2) * (u + (c + 1) / c ^ 2) := by
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  field_simp [hc0]
  linear_combination -c ^ 2 * u ^ 2 * h2

private lemma hyperbola_birational_identity {F : Type*} [Field F] [CharP F 2]
    {c u v : F} (hc0 : c ≠ 0) (hu0 : u ≠ 0) (huc : c ^ 2 * u + 1 ≠ 0)
    (heq : v ^ 2 + u * v = u ^ 3 + c⁻¹ * u ^ 2 + (c + 1) / c ^ 4 * u) :
    let x := c * v / (u * (c ^ 2 * u + 1))
    let y := c * (v + u) / (u * (c ^ 2 * u + 1))
    x ^ 2 * y + x * y ^ 2 + c * x * y + x ^ 2 + y ^ 2 + x + y = 0 := by
  intro x y
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  have hden : u * (c ^ 2 * u + 1) ≠ 0 := mul_ne_zero hu0 huc
  have heq' : c ^ 4 * v ^ 2 + c ^ 4 * u * v + c ^ 4 * u ^ 3 + c ^ 3 * u ^ 2 + (c + 1) * u = 0 := by
    have h1 : c ^ 4 * (v ^ 2 + u * v) = c ^ 4 * (u ^ 3 + c⁻¹ * u ^ 2 + (c + 1) / c ^ 4 * u) :=
      congrArg (c ^ 4 * ·) heq
    have hinv : c ^ 4 * c⁻¹ = c ^ 3 := by field_simp [hc0]
    have hdiv : c ^ 4 * ((c + 1) / c ^ 4 * u) = (c + 1) * u := by field_simp [hc0]
    linear_combination h1 + u ^ 2 * hinv + hdiv + (c ^ 4 * u ^ 3 + c ^ 3 * u ^ 2 + (c + 1) * u) * h2
  dsimp only [x, y]
  field_simp [hu0, huc, hden]
  linear_combination
    (c * u ^ 2) * heq' +
    (c * u ^ 2 * v + c ^ 2 * u * v ^ 2 + c ^ 2 * u ^ 2 * v + c ^ 3 * v ^ 3 +
      2 * c ^ 3 * u * v ^ 2 + c ^ 3 * u ^ 2 * v + 2 * c ^ 3 * u ^ 3 * v + c ^ 3 * u ^ 4 +
      c ^ 4 * u ^ 2 * v ^ 2 + c ^ 4 * u ^ 3 * v + c ^ 5 * u ^ 4 * v) * h2

/-- Over a finite field `F` of characteristic `2` with at least `16` elements, for every `c ∈ F`
with `c ≠ 0` and `c ≠ 1`, there exist nonzero `x, y ∈ F` satisfying
`x ^ 2 * y + x * y ^ 2 + c * x * y + x ^ 2 + y ^ 2 + x + y = 0`. -/
theorem exists_hyperbola_completeness_sol {F : Type*} [Field F] [Fintype F] [CharP F 2]
    (hq : 16 ≤ Fintype.card F) {c : F} (hc0 : c ≠ 0) (hc1 : c ≠ 1) :
    ∃ x y : F, x ≠ 0 ∧ y ≠ 0 ∧
      x ^ 2 * y + x * y ^ 2 + c * x * y + x ^ 2 + y ^ 2 + x + y = 0 := by
  classical
  let W : WeierstrassCurve F := hyperbolaWeierstrass c
  have hΔ : W.Δ ≠ 0 := hyperbolaWeierstrass_discriminant hc0 hc1
  let _ : W.IsElliptic := ⟨isUnit_iff_ne_zero.mpr hΔ⟩
  have hbound := WeierstrassCurve.hasse_bound W
  have hcardF : Nat.card F = Fintype.card F := Nat.card_eq_fintype_card
  have hcardW : 7 ≤ Nat.card W.toAffine.Point := by
    by_contra! hlt
    have hqZ : (16 : ℤ) ≤ (Nat.card F : ℤ) := by exact_mod_cast hcardF ▸ hq
    have hWZ : (Nat.card W.toAffine.Point : ℤ) ≤ 6 := by omega
    nlinarith
  let toOpt : W.toAffine.Point → Option (F × F) := fun P ↦
    Option.map Subtype.val (W.toAffine.nonsingularPointEquiv P)
  have htoOpt_inj : Function.Injective toOpt :=
    (Option.map_injective Subtype.val_injective).comp W.toAffine.nonsingularPointEquiv.injective
  have htoOpt_zero : toOpt .zero = none := rfl
  have htoOpt_some (u v : F) (h : W.toAffine.Nonsingular u v) :
      toOpt (.some u v h) = some (u, v) := rfl
  let badSet : Finset (Option (F × F)) :=
    {none, some (0, 0), some (c⁻¹ ^ 2, 0), some (c⁻¹ ^ 2, c⁻¹ ^ 2),
      some ((c + 1) / c ^ 2, 0), some ((c + 1) / c ^ 2, (c + 1) / c ^ 2)}
  have hbad_card : badSet.card ≤ 6 := by
    dsimp only [badSet]
    refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_); simp
  let _ : Finite W.toAffine.Point := Finite.of_injective toOpt htoOpt_inj
  let _ : Fintype W.toAffine.Point := Fintype.ofFinite W.toAffine.Point
  have hcardW' : 7 ≤ Fintype.card W.toAffine.Point := by rwa [← Nat.card_eq_fintype_card]
  have hexP : ∃ P : W.toAffine.Point, toOpt P ∉ badSet := by
    by_contra! hall
    have himg : Finset.univ.image toOpt ⊆ badSet := fun z hz ↦ by
      obtain ⟨P, -, rfl⟩ := Finset.mem_image.mp hz; exact hall P
    have hle : Fintype.card W.toAffine.Point ≤ badSet.card :=
      (Finset.card_image_of_injective _ htoOpt_inj).symm.trans_le (Finset.card_le_card himg)
    omega
  obtain ⟨P, hPnot⟩ := hexP
  cases P with
  | zero => exact (hPnot (by simp [htoOpt_zero, badSet])).elim
  | some u v hns =>
    have heqW : v ^ 2 + u * v = u ^ 3 + c⁻¹ * u ^ 2 + (c + 1) / c ^ 4 * u := by
      simpa [W, hyperbolaWeierstrass] using (W.toAffine.equation_iff u v).mp hns.left
    have hfac : v * (v + u) = u * (u + c⁻¹ ^ 2) * (u + (c + 1) / c ^ 2) := by
      calc v * (v + u) = v ^ 2 + u * v := by ring
        _ = u ^ 3 + c⁻¹ * u ^ 2 + (c + 1) / c ^ 4 * u := heqW
        _ = u * (u + c⁻¹ ^ 2) * (u + (c + 1) / c ^ 2) := hyperbolaWeierstrass_rhs_factor hc0 u
    have hu0 : u ≠ 0 := by
      rintro rfl
      have hv0 : v = 0 := by simpa using hfac
      subst hv0; exact hPnot (by simp [htoOpt_some, badSet])
    have huc : c ^ 2 * u + 1 ≠ 0 := by
      intro h0
      have huval : u = c⁻¹ ^ 2 := by
        have h1 : c ^ 2 * u = 1 := char_two_add_eq_zero_iff.mp h0
        field_simp [hc0] at h1 ⊢; linear_combination h1
      subst huval
      rw [char_two_add_self, mul_zero, zero_mul] at hfac
      rcases mul_eq_zero.mp hfac with rfl | hvu
      · exact hPnot (by simp [htoOpt_some, badSet])
      · have hveq : v = c⁻¹ ^ 2 := char_two_add_eq_zero_iff.mp hvu
        subst hveq; exact hPnot (by simp [htoOpt_some, badSet])
    have hv0 : v ≠ 0 := by
      rintro rfl
      rw [zero_mul, eq_comm] at hfac
      rcases mul_eq_zero.mp hfac with h1 | h2
      · rcases mul_eq_zero.mp h1 with hu | huinv
        · exact hu0 hu
        · have hueq : u = c⁻¹ ^ 2 := char_two_add_eq_zero_iff.mp huinv
          subst hueq; exact hPnot (by simp [htoOpt_some, badSet])
      · have hueq : u = (c + 1) / c ^ 2 := char_two_add_eq_zero_iff.mp h2
        subst hueq; exact hPnot (by simp [htoOpt_some, badSet])
    have hvu : v + u ≠ 0 := by
      intro h0
      have hveq : v = u := char_two_add_eq_zero_iff.mp h0
      rw [h0, mul_zero, eq_comm] at hfac
      rcases mul_eq_zero.mp hfac with h1 | h2
      · rcases mul_eq_zero.mp h1 with hu | huinv
        · exact hu0 hu
        · have hueq : u = c⁻¹ ^ 2 := char_two_add_eq_zero_iff.mp huinv
          subst hueq; subst hveq; exact hPnot (by simp [htoOpt_some, badSet])
      · have hueq : u = (c + 1) / c ^ 2 := char_two_add_eq_zero_iff.mp h2
        subst hueq; subst hveq; exact hPnot (by simp [htoOpt_some, badSet])
    have hden : u * (c ^ 2 * u + 1) ≠ 0 := mul_ne_zero hu0 huc
    refine ⟨c * v / (u * (c ^ 2 * u + 1)), c * (v + u) / (u * (c ^ 2 * u + 1)),
      div_ne_zero (mul_ne_zero hc0 hv0) hden, div_ne_zero (mul_ne_zero hc0 hvu) hden,
      hyperbola_birational_identity hc0 hu0 huc heqW⟩

/-- Strengthened form of `exists_hyperbola_completeness_sol`: any nonzero solution `(x, y)` in
characteristic `2` for `c ≠ 0` automatically satisfies `x ≠ y`, `x ≠ 1`, and `y ≠ 1`. -/
theorem exists_hyperbola_completeness_sol_distinct {F : Type*} [Field F] [Fintype F] [CharP F 2]
    (hq : 16 ≤ Fintype.card F) {c : F} (hc0 : c ≠ 0) (hc1 : c ≠ 1) :
    ∃ x y : F, x ≠ 0 ∧ y ≠ 0 ∧ x ≠ y ∧ x ≠ 1 ∧ y ≠ 1 ∧
      x ^ 2 * y + x * y ^ 2 + c * x * y + x ^ 2 + y ^ 2 + x + y = 0 := by
  obtain ⟨x, y, hx0, hy0, hsol⟩ := exists_hyperbola_completeness_sol hq hc0 hc1
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  have hxy : x ≠ y := by
    rintro rfl
    have hcxy : c * x ^ 2 = 0 := by linear_combination hsol - (x ^ 3 + x ^ 2 + x) * h2
    exact hc0 (mul_eq_zero.mp hcxy |>.resolve_right (pow_ne_zero 2 hx0))
  have hx1 : x ≠ 1 := by
    rintro rfl
    have hcy : c * y = 0 := by linear_combination hsol - (y ^ 2 + y + 1) * h2
    exact hc0 (mul_eq_zero.mp hcy |>.resolve_right hy0)
  have hy1 : y ≠ 1 := by
    rintro rfl
    have hcx : c * x = 0 := by linear_combination hsol - (x ^ 2 + x + 1) * h2
    exact hc0 (mul_eq_zero.mp hcx |>.resolve_right hx0)
  exact ⟨x, y, hx0, hy0, hxy, hx1, hy1, hsol⟩

end HyperbolaCompleteness

/-! ### Part 2(i): Ellipse completeness quartic — polynomials and ordinary double points -/

section EllipseCompletenessPoly

open MvPolynomial

/-- The homogeneous degree-`4` polynomial
`F_c(X_0, X_1, X_2) = (X_0 ^ 2 + γ X_0 X_2 + X_2 ^ 2)(X_1 ^ 2 + γ X_1 X_2 + X_2 ^ 2) +`
`c (X_0 + X_1) X_2 ^ 3` cutting out the projective plane curve `Γ_c`. -/
noncomputable def ellipseCompletenessHomPoly {R : Type*} [CommSemiring R] (γ c : R) :
    MvPolynomial (Fin 3) R :=
  (X 0 ^ 2 + C γ * X 0 * X 2 + X 2 ^ 2) * (X 1 ^ 2 + C γ * X 1 * X 2 + X 2 ^ 2) +
    C c * (X 0 + X 1) * X 2 ^ 3

/-- Definitional unfolding of `ellipseCompletenessHomPoly`. -/
theorem ellipseCompletenessHomPoly_def {R : Type*} [CommSemiring R] (γ c : R) :
    ellipseCompletenessHomPoly γ c =
      (X 0 ^ 2 + C γ * X 0 * X 2 + X 2 ^ 2) * (X 1 ^ 2 + C γ * X 1 * X 2 + X 2 ^ 2) +
        C c * (X 0 + X 1) * X 2 ^ 3 := rfl

/-- The affine plane polynomial
`f_c(X_0, X_1) = (X_0 ^ 2 + γ X_0 + 1)(X_1 ^ 2 + γ X_1 + 1) + c (X_0 + X_1)` obtained from
`ellipseCompletenessHomPoly γ c` on the chart `X_2 = 1`. -/
noncomputable def ellipseCompletenessAffPoly {R : Type*} [CommSemiring R] (γ c : R) :
    MvPolynomial (Fin 2) R :=
  (X 0 ^ 2 + C γ * X 0 + 1) * (X 1 ^ 2 + C γ * X 1 + 1) + C c * (X 0 + X 1)

/-- Definitional unfolding of `ellipseCompletenessAffPoly`. -/
theorem ellipseCompletenessAffPoly_def {R : Type*} [CommSemiring R] (γ c : R) :
    ellipseCompletenessAffPoly γ c =
      (X 0 ^ 2 + C γ * X 0 + 1) * (X 1 ^ 2 + C γ * X 1 + 1) + C c * (X 0 + X 1) := rfl

@[simp, grind =]
theorem aeval_ellipseCompletenessHomPoly {R A : Type*} [CommSemiring R] [CommSemiring A]
    [Algebra R A] (γ c : R) (v : Fin 3 → A) :
    aeval v (ellipseCompletenessHomPoly γ c) =
      (v 0 ^ 2 + algebraMap R A γ * v 0 * v 2 + v 2 ^ 2) *
        (v 1 ^ 2 + algebraMap R A γ * v 1 * v 2 + v 2 ^ 2) +
        algebraMap R A c * (v 0 + v 1) * v 2 ^ 3 := by simp [ellipseCompletenessHomPoly_def]

@[simp, grind =]
theorem eval_ellipseCompletenessHomPoly {R : Type*} [CommSemiring R] (γ c : R) (v : Fin 3 → R) :
    eval v (ellipseCompletenessHomPoly γ c) =
      (v 0 ^ 2 + γ * v 0 * v 2 + v 2 ^ 2) * (v 1 ^ 2 + γ * v 1 * v 2 + v 2 ^ 2) +
        c * (v 0 + v 1) * v 2 ^ 3 := by simp [ellipseCompletenessHomPoly_def]

@[simp, grind =]
theorem aeval_ellipseCompletenessAffPoly {R A : Type*} [CommSemiring R] [CommSemiring A]
    [Algebra R A] (γ c : R) (v : Fin 2 → A) :
    aeval v (ellipseCompletenessAffPoly γ c) =
      (v 0 ^ 2 + algebraMap R A γ * v 0 + 1) * (v 1 ^ 2 + algebraMap R A γ * v 1 + 1) +
        algebraMap R A c * (v 0 + v 1) := by simp [ellipseCompletenessAffPoly_def]

@[simp, grind =]
theorem eval_ellipseCompletenessAffPoly {R : Type*} [CommSemiring R] (γ c : R) (v : Fin 2 → R) :
    eval v (ellipseCompletenessAffPoly γ c) =
      (v 0 ^ 2 + γ * v 0 + 1) * (v 1 ^ 2 + γ * v 1 + 1) + c * (v 0 + v 1) := by
  simp [ellipseCompletenessAffPoly_def]

/-- `ellipseCompletenessHomPoly γ c` is homogeneous of degree `4`. -/
theorem isHomogeneous_ellipseCompletenessHomPoly {R : Type*} [CommSemiring R] (γ c : R) :
    (ellipseCompletenessHomPoly γ c).IsHomogeneous 4 := by
  rw [ellipseCompletenessHomPoly_def]
  have h0 : (X 0 ^ 2 + C γ * X 0 * X 2 + X 2 ^ 2 : MvPolynomial (Fin 3) R).IsHomogeneous 2 :=
    (((isHomogeneous_X R 0).pow 2).add (by
      simpa using ((isHomogeneous_C (Fin 3) γ).mul (isHomogeneous_X R 0)).mul
        (isHomogeneous_X R 2))).add ((isHomogeneous_X R 2).pow 2)
  have h1 : (X 1 ^ 2 + C γ * X 1 * X 2 + X 2 ^ 2 : MvPolynomial (Fin 3) R).IsHomogeneous 2 :=
    (((isHomogeneous_X R 1).pow 2).add (by
      simpa using ((isHomogeneous_C (Fin 3) γ).mul (isHomogeneous_X R 1)).mul
        (isHomogeneous_X R 2))).add ((isHomogeneous_X R 2).pow 2)
  have h2 : (C c * (X 0 + X 1) * X 2 ^ 3 : MvPolynomial (Fin 3) R).IsHomogeneous 4 := by
    have hlin : (X 0 + X 1 : MvPolynomial (Fin 3) R).IsHomogeneous 1 :=
      (isHomogeneous_X R 0).add (isHomogeneous_X R 1)
    simpa using ((isHomogeneous_C (Fin 3) c).mul hlin).mul ((isHomogeneous_X R 2).pow 3)
  exact (by simpa using h0.mul h1 : ((X 0 ^ 2 + C γ * X 0 * X 2 + X 2 ^ 2) *
    (X 1 ^ 2 + C γ * X 1 * X 2 + X 2 ^ 2) : MvPolynomial (Fin 3) R).IsHomogeneous 4).add h2

/-- Dehomogenizing `ellipseCompletenessHomPoly γ c` on the chart `X_2 = 1` recovers
`ellipseCompletenessAffPoly γ c`. -/
@[simp, grind =]
theorem dehomogenize_two_ellipseCompletenessHomPoly {R : Type*} [CommSemiring R] (γ c : R) :
    TauCeti.dehomogenize 2 (ellipseCompletenessHomPoly γ c) = ellipseCompletenessAffPoly γ c := by
  have h20 : Fin.insertNth (α := fun _ ↦ MvPolynomial (Fin 2) R) 2 1 X 0 = X 0 := rfl
  have h21 : Fin.insertNth (α := fun _ ↦ MvPolynomial (Fin 2) R) 2 1 X 1 = X 1 := rfl
  simp [ellipseCompletenessHomPoly_def, ellipseCompletenessAffPoly_def, h20, h21]

private lemma dehomogenize_zero_ellipseCompletenessHomPoly_eq {R : Type*} [CommSemiring R]
    (γ c : R) :
    TauCeti.dehomogenize 0 (ellipseCompletenessHomPoly γ c) =
      (1 + C γ * X 1 + X 1 ^ 2) * (X 0 ^ 2 + C γ * X 0 * X 1 + X 1 ^ 2) +
        C c * (1 + X 0) * X 1 ^ 3 := by
  have h01 : Fin.insertNth (α := fun _ ↦ MvPolynomial (Fin 2) R) 0 1 X 1 = X 0 := rfl
  have h02 : Fin.insertNth (α := fun _ ↦ MvPolynomial (Fin 2) R) 0 1 X 2 = X 1 := rfl
  simp [ellipseCompletenessHomPoly_def, h01, h02]

private lemma dehomogenize_one_ellipseCompletenessHomPoly_eq {R : Type*} [CommSemiring R]
    (γ c : R) :
    TauCeti.dehomogenize 1 (ellipseCompletenessHomPoly γ c) =
      (X 0 ^ 2 + C γ * X 0 * X 1 + X 1 ^ 2) * (1 + C γ * X 1 + X 1 ^ 2) +
        C c * (X 0 + 1) * X 1 ^ 3 := by
  have h10 : Fin.insertNth (α := fun _ ↦ MvPolynomial (Fin 2) R) 1 1 X 0 = X 0 := rfl
  have h12 : Fin.insertNth (α := fun _ ↦ MvPolynomial (Fin 2) R) 1 1 X 2 = X 1 := rfl
  simp [ellipseCompletenessHomPoly_def, h10, h12]

private lemma dehomogenize_one_eq_dehomogenize_zero_ellipseCompletenessHomPoly {R : Type*}
    [CommSemiring R] (γ c : R) :
    TauCeti.dehomogenize 1 (ellipseCompletenessHomPoly γ c) =
      TauCeti.dehomogenize 0 (ellipseCompletenessHomPoly γ c) := by
  rw [dehomogenize_zero_ellipseCompletenessHomPoly_eq,
    dehomogenize_one_ellipseCompletenessHomPoly_eq]; ring

private lemma pderiv_zero_ellipseCompletenessHomPoly_char_two {F K : Type*} [Field F] [CharP F 2]
    [Field K] [Algebra F K] (γ c : F) (v : Fin 3 → K) :
    aeval v (pderiv 0 (ellipseCompletenessHomPoly γ c)) =
      algebraMap F K γ * v 2 *
          (v 1 ^ 2 + algebraMap F K γ * v 1 * v 2 + v 2 ^ 2) +
        algebraMap F K c * v 2 ^ 3 := by
  have hKchar : CharP K 2 := charP_of_injective_algebraMap (algebraMap F K).injective 2
  have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
  have hpd : pderiv 0 (ellipseCompletenessHomPoly γ c) =
      (2 * X 0 + C γ * X 2) * (X 1 ^ 2 + C γ * X 1 * X 2 + X 2 ^ 2) + C c * X 2 ^ 3 := by
    simp only [ellipseCompletenessHomPoly_def, map_add, pderiv_mul, pderiv_pow, pderiv_X,
      pderiv_C, Pi.single_apply, Fin.isValue, ↓reduceIte, Fin.reduceEq, Nat.cast_ofNat]; ring
  rw [hpd]; simp only [map_add, map_mul, map_pow, map_ofNat, aeval_X, aeval_C]
  linear_combination (v 0 * (v 1 ^ 2 + (algebraMap F K) γ * v 1 * v 2 + v 2 ^ 2)) * h2

private lemma pderiv_one_ellipseCompletenessHomPoly_char_two {F K : Type*} [Field F] [CharP F 2]
    [Field K] [Algebra F K] (γ c : F) (v : Fin 3 → K) :
    aeval v (pderiv 1 (ellipseCompletenessHomPoly γ c)) =
      algebraMap F K γ * v 2 *
          (v 0 ^ 2 + algebraMap F K γ * v 0 * v 2 + v 2 ^ 2) +
        algebraMap F K c * v 2 ^ 3 := by
  have hKchar : CharP K 2 := charP_of_injective_algebraMap (algebraMap F K).injective 2
  have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
  have hpd : pderiv 1 (ellipseCompletenessHomPoly γ c) =
      (X 0 ^ 2 + C γ * X 0 * X 2 + X 2 ^ 2) * (2 * X 1 + C γ * X 2) + C c * X 2 ^ 3 := by
    simp only [ellipseCompletenessHomPoly_def, map_add, pderiv_mul, pderiv_pow, pderiv_X,
      pderiv_C, Pi.single_apply, Fin.isValue, ↓reduceIte, Fin.reduceEq, Nat.cast_ofNat]; ring
  rw [hpd]; simp only [map_add, map_mul, map_pow, map_ofNat, aeval_X, aeval_C]
  linear_combination (v 1 * (v 0 ^ 2 + (algebraMap F K) γ * v 0 * v 2 + v 2 ^ 2)) * h2

private lemma pderiv_two_ellipseCompletenessHomPoly_char_two {F K : Type*} [Field F] [CharP F 2]
    [Field K] [Algebra F K] (γ c : F) (v : Fin 3 → K) :
    aeval v (pderiv 2 (ellipseCompletenessHomPoly γ c)) =
      algebraMap F K γ * v 0 *
          (v 1 ^ 2 + algebraMap F K γ * v 1 * v 2 + v 2 ^ 2) +
        algebraMap F K γ * v 1 *
          (v 0 ^ 2 + algebraMap F K γ * v 0 * v 2 + v 2 ^ 2) +
        algebraMap F K c * (v 0 + v 1) * v 2 ^ 2 := by
  have hKchar : CharP K 2 := charP_of_injective_algebraMap (algebraMap F K).injective 2
  have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
  have hpd : pderiv 2 (ellipseCompletenessHomPoly γ c) =
      (C γ * X 0 + 2 * X 2) * (X 1 ^ 2 + C γ * X 1 * X 2 + X 2 ^ 2) +
      (X 0 ^ 2 + C γ * X 0 * X 2 + X 2 ^ 2) * (C γ * X 1 + 2 * X 2) +
      3 * C c * (X 0 + X 1) * X 2 ^ 2 := by
    simp only [ellipseCompletenessHomPoly_def, map_add, pderiv_mul, pderiv_pow, pderiv_X,
      pderiv_C, Pi.single_apply, Fin.isValue, ↓reduceIte, Fin.reduceEq, Nat.cast_ofNat]; ring
  rw [hpd]; simp only [map_add, map_mul, map_pow, map_ofNat, aeval_X, aeval_C]
  linear_combination
    (v 2 * (v 1 ^ 2 + (algebraMap F K) γ * v 1 * v 2 + v 2 ^ 2) +
      v 2 * (v 0 ^ 2 + (algebraMap F K) γ * v 0 * v 2 + v 2 ^ 2) +
      (algebraMap F K) c * (v 0 + v 1) * v 2 ^ 2) * h2

/-- Over any field extension `K / F` in characteristic `2`, the singular points of the projective
curve `F_c = 0` are precisely the two points `P_1 = (1 : 0 : 0)` (`v_1 = v_2 = 0`) and
`P_2 = (0 : 1 : 0)` (`v_0 = v_2 = 0`); every point outside `{P_1, P_2}` is nonsingular. -/
theorem forall_aeval_pderiv_ellipseCompletenessHomPoly_eq_zero_iff
    {F K : Type*} [Field F] [CharP F 2] [Field K] [Algebra F K] {γ c : F}
    (hγ : Irreducible (Polynomial.X ^ 2 + Polynomial.C γ * Polynomial.X + 1 : Polynomial F))
    (hc0 : c ≠ 0) (hcγ : c ≠ γ ^ 3) {v : Fin 3 → K}
    (hv : aeval v (ellipseCompletenessHomPoly γ c) = 0) :
    (∀ j : Fin 3, aeval v (pderiv j (ellipseCompletenessHomPoly γ c)) = 0) ↔
      (v 1 = 0 ∧ v 2 = 0) ∨ (v 0 = 0 ∧ v 2 = 0) := by
  have hKchar : CharP K 2 := charP_of_injective_algebraMap (algebraMap F K).injective 2
  have hγ0 : γ ≠ 0 := gamma_ne_zero_of_irreducible hγ
  have hγK : algebraMap F K γ ≠ 0 := (map_ne_zero (algebraMap F K)).mpr hγ0
  have hcK : algebraMap F K c ≠ 0 := (map_ne_zero (algebraMap F K)).mpr hc0
  have hcγK : algebraMap F K c ≠ (algebraMap F K γ) ^ 3 := by
    intro h; apply hcγ; apply (algebraMap F K).injective; simpa using h
  constructor
  · intro hpd
    by_cases hv2 : v 2 = 0
    · rw [aeval_ellipseCompletenessHomPoly, hv2] at hv
      simp only [mul_zero, add_zero, zero_pow (by positivity : 2 ≠ 0),
        zero_pow (by positivity : 3 ≠ 0), mul_eq_zero,
        pow_eq_zero_iff (by positivity : 2 ≠ 0)] at hv
      rcases hv with hv0_eq | hv1_eq
      · exact Or.inr ⟨hv0_eq, hv2⟩
      · exact Or.inl ⟨hv1_eq, hv2⟩
    · exfalso
      set x : K := v 0 / v 2; set y : K := v 1 / v 2
      set γ' : K := algebraMap F K γ; set c' : K := algebraMap F K c
      have hv0_eq : v 0 = x * v 2 := (div_mul_cancel₀ _ hv2).symm
      have hv1_eq : v 1 = y * v 2 := (div_mul_cancel₀ _ hv2).symm
      have hd0 := hpd 0; rw [pderiv_zero_ellipseCompletenessHomPoly_char_two, hv1_eq] at hd0
      have hd1 := hpd 1; rw [pderiv_one_ellipseCompletenessHomPoly_char_two, hv0_eq] at hd1
      have hQy : γ' * (y ^ 2 + γ' * y + 1) + c' = 0 :=
        (mul_eq_zero.mp (by linear_combination hd0 :
          v 2 ^ 3 * (γ' * (y ^ 2 + γ' * y + 1) + c') = 0)).resolve_left (pow_ne_zero 3 hv2)
      have hQx : γ' * (x ^ 2 + γ' * x + 1) + c' = 0 :=
        (mul_eq_zero.mp (by linear_combination hd1 :
          v 2 ^ 3 * (γ' * (x ^ 2 + γ' * x + 1) + c') = 0)).resolve_left (pow_ne_zero 3 hv2)
      have hFxy : (x ^ 2 + γ' * x + 1) * (y ^ 2 + γ' * y + 1) + c' * (x + y) = 0 := by
        have hv' := hv; rw [aeval_ellipseCompletenessHomPoly, hv0_eq, hv1_eq] at hv'
        exact (mul_eq_zero.mp (by linear_combination hv' :
          v 2 ^ 4 * ((x ^ 2 + γ' * x + 1) * (y ^ 2 + γ' * y + 1) + c' * (x + y)) = 0)).resolve_left
          (pow_ne_zero 4 hv2)
      have hQx_val : x ^ 2 + γ' * x + 1 = c' / γ' := by
        rw [eq_div_iff hγK]; linear_combination char_two_add_eq_zero_iff.mp hQx
      have hQy_val : y ^ 2 + γ' * y + 1 = c' / γ' := by
        rw [eq_div_iff hγK]; linear_combination char_two_add_eq_zero_iff.mp hQy
      have hsum : x + y = c' / γ' ^ 2 := by
        rw [hQx_val, hQy_val] at hFxy
        have h1 : c' / γ' * (c' / γ') = c' * (x + y) := char_two_add_eq_zero_iff.mp hFxy
        rw [eq_div_iff (pow_ne_zero 2 hγK)]; apply mul_left_cancel₀ hcK
        have h1' : γ' ^ 2 * (c' / γ' * (c' / γ')) = γ' ^ 2 * (c' * (x + y)) :=
          congrArg (γ' ^ 2 * ·) h1
        have hlhs : γ' ^ 2 * (c' / γ' * (c' / γ')) = c' ^ 2 := by field_simp [hγK]
        rw [hlhs] at h1'; linear_combination -h1'
      have hdiff : (x + y) * (x + y + γ') = 0 := by
        have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
        have hsub : (x ^ 2 + γ' * x + 1) - (y ^ 2 + γ' * y + 1) = 0 := by
          rw [hQx_val, hQy_val, sub_self]
        linear_combination hsub + (x * y + y ^ 2 + γ' * y) * h2
      rcases mul_eq_zero.mp hdiff with hxy0 | hxyγ
      · rw [hxy0] at hsum; exact div_ne_zero hcK (pow_ne_zero 2 hγK) hsum.symm
      · rw [hsum] at hxyγ
        have heq_c : c' + γ' ^ 3 = 0 := by
          have h1 : c' / γ' ^ 2 = γ' := char_two_add_eq_zero_iff.mp hxyγ
          rw [div_eq_iff (pow_ne_zero 2 hγK)] at h1
          rw [char_two_add_eq_zero_iff]; linear_combination h1
        exact hcγK (char_two_add_eq_zero_iff.mp heq_c)
  · rintro (⟨hv1, hv2⟩ | ⟨hv0_eq, hv2⟩)
    · rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_one]
      refine ⟨by rw [pderiv_zero_ellipseCompletenessHomPoly_char_two, hv1, hv2]; ring,
        by change aeval v (pderiv 1 (ellipseCompletenessHomPoly γ c)) = 0
           rw [pderiv_one_ellipseCompletenessHomPoly_char_two, hv2]; ring,
        by change aeval v (pderiv 2 (ellipseCompletenessHomPoly γ c)) = 0
           rw [pderiv_two_ellipseCompletenessHomPoly_char_two, hv1, hv2]; ring⟩
    · rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_one]
      refine ⟨by rw [pderiv_zero_ellipseCompletenessHomPoly_char_two, hv2]; ring,
        by change aeval v (pderiv 1 (ellipseCompletenessHomPoly γ c)) = 0
           rw [pderiv_one_ellipseCompletenessHomPoly_char_two, hv0_eq, hv2]; ring,
        by change aeval v (pderiv 2 (ellipseCompletenessHomPoly γ c)) = 0
           rw [pderiv_two_ellipseCompletenessHomPoly_char_two, hv0_eq, hv2]; ring⟩

/-- In the affine chart `X_0 = 1`, the point `P_1 = (1 : 0 : 0)` corresponds to the origin `(0, 0)`,
where `F_c` vanishes to exact order `2`. -/
theorem orderAt_zero_dehomogenize_zero_ellipseCompletenessHomPoly
    {F : Type*} [Field F] (γ c : F) :
    (TauCeti.dehomogenize 0 (ellipseCompletenessHomPoly γ c)).orderAt 0 = 2 := by
  let g := TauCeti.dehomogenize 0 (ellipseCompletenessHomPoly γ c)
  change g.orderAt 0 = ((2 : ℕ) : ℕ∞)
  rw [orderAt_eq_coe_iff, taylor_zero g]
  have hhom2 : (X 0 ^ 2 + C γ * X 0 * X 1 + X 1 ^ 2 : MvPolynomial (Fin 2) F).IsHomogeneous 2 :=
    (((isHomogeneous_X F 0).pow 2).add (by
      simpa using ((isHomogeneous_C (Fin 2) γ).mul (isHomogeneous_X F 0)).mul
        (isHomogeneous_X F 1))).add ((isHomogeneous_X F 1).pow 2)
  have hhom3 :
      (C γ * X 1 * (X 0 ^ 2 + C γ * X 0 * X 1 + X 1 ^ 2) + C c * X 1 ^ 3 :
        MvPolynomial (Fin 2) F).IsHomogeneous 3 :=
    (by simpa using ((isHomogeneous_C (Fin 2) γ).mul (isHomogeneous_X F 1)).mul hhom2 :
      (C γ * X 1 * (X 0 ^ 2 + C γ * X 0 * X 1 + X 1 ^ 2) :
        MvPolynomial (Fin 2) F).IsHomogeneous 3).add
      (by simpa using (isHomogeneous_C (Fin 2) c).mul ((isHomogeneous_X F 1).pow 3))
  have hhom4 :
      (X 1 ^ 2 * (X 0 ^ 2 + C γ * X 0 * X 1 + X 1 ^ 2) + C c * X 0 * X 1 ^ 3 :
        MvPolynomial (Fin 2) F).IsHomogeneous 4 := by
    refine (by simpa using ((isHomogeneous_X F 1).pow 2).mul hhom2 :
      (X 1 ^ 2 * (X 0 ^ 2 + C γ * X 0 * X 1 + X 1 ^ 2) :
        MvPolynomial (Fin 2) F).IsHomogeneous 4).add ?_
    simpa using ((isHomogeneous_C (Fin 2) c).mul (isHomogeneous_X F 0)).mul
      ((isHomogeneous_X F 1).pow 3)
  have hg_split : g = (X 0 ^ 2 + C γ * X 0 * X 1 + X 1 ^ 2) +
      (C γ * X 1 * (X 0 ^ 2 + C γ * X 0 * X 1 + X 1 ^ 2) + C c * X 1 ^ 3) +
      (X 1 ^ 2 * (X 0 ^ 2 + C γ * X 0 * X 1 + X 1 ^ 2) + C c * X 0 * X 1 ^ 3) := by
    dsimp only [g]; rw [dehomogenize_zero_ellipseCompletenessHomPoly_eq]; ring
  constructor
  · refine ⟨Finsupp.single 0 2, ?_, by simp⟩
    rw [hg_split, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, hhom3.coeff_eq_zero (by simp), hhom4.coeff_eq_zero (by simp),
      add_zero, add_zero, hhom2.coeff_single_eq_eval 0]; simp
  · intro d hd
    rw [hg_split, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, hhom2.coeff_eq_zero (by omega), hhom3.coeff_eq_zero (by omega),
      hhom4.coeff_eq_zero (by omega), add_zero, add_zero]

/-- In the affine chart `X_1 = 1`, the point `P_2 = (0 : 1 : 0)` corresponds to the origin `(0, 0)`,
where `F_c` vanishes to exact order `2`. -/
theorem orderAt_zero_dehomogenize_one_ellipseCompletenessHomPoly
    {F : Type*} [Field F] (γ c : F) :
    (TauCeti.dehomogenize 1 (ellipseCompletenessHomPoly γ c)).orderAt 0 = 2 := by
  rw [dehomogenize_one_eq_dehomogenize_zero_ellipseCompletenessHomPoly]
  exact orderAt_zero_dehomogenize_zero_ellipseCompletenessHomPoly γ c

private lemma homogeneousComponent_two_dehomogenize_zero_ellipseCompletenessHomPoly
    {R : Type*} [CommRing R] (γ c : R) :
    homogeneousComponent 2 (TauCeti.dehomogenize 0 (ellipseCompletenessHomPoly γ c)) =
      X 0 ^ 2 + C γ * X 0 * X 1 + X 1 ^ 2 := by
  have hhom2 : (X 0 ^ 2 + C γ * X 0 * X 1 + X 1 ^ 2 : MvPolynomial (Fin 2) R).IsHomogeneous 2 :=
    (((isHomogeneous_X R 0).pow 2).add (by
      simpa using ((isHomogeneous_C (Fin 2) γ).mul (isHomogeneous_X R 0)).mul
        (isHomogeneous_X R 1))).add ((isHomogeneous_X R 1).pow 2)
  have hhom3 :
      (C γ * X 1 * (X 0 ^ 2 + C γ * X 0 * X 1 + X 1 ^ 2) + C c * X 1 ^ 3 :
        MvPolynomial (Fin 2) R).IsHomogeneous 3 :=
    (by simpa using ((isHomogeneous_C (Fin 2) γ).mul (isHomogeneous_X R 1)).mul hhom2 :
      (C γ * X 1 * (X 0 ^ 2 + C γ * X 0 * X 1 + X 1 ^ 2) :
        MvPolynomial (Fin 2) R).IsHomogeneous 3).add
      (by simpa using (isHomogeneous_C (Fin 2) c).mul ((isHomogeneous_X R 1).pow 3))
  have hhom4 :
      (X 1 ^ 2 * (X 0 ^ 2 + C γ * X 0 * X 1 + X 1 ^ 2) + C c * X 0 * X 1 ^ 3 :
        MvPolynomial (Fin 2) R).IsHomogeneous 4 := by
    refine (by simpa using ((isHomogeneous_X R 1).pow 2).mul hhom2 :
      (X 1 ^ 2 * (X 0 ^ 2 + C γ * X 0 * X 1 + X 1 ^ 2) :
        MvPolynomial (Fin 2) R).IsHomogeneous 4).add ?_
    simpa using ((isHomogeneous_C (Fin 2) c).mul (isHomogeneous_X R 0)).mul
      ((isHomogeneous_X R 1).pow 3)
  have hsplit : TauCeti.dehomogenize 0 (ellipseCompletenessHomPoly γ c) =
      (X 0 ^ 2 + C γ * X 0 * X 1 + X 1 ^ 2) +
      (C γ * X 1 * (X 0 ^ 2 + C γ * X 0 * X 1 + X 1 ^ 2) + C c * X 1 ^ 3) +
      (X 1 ^ 2 * (X 0 ^ 2 + C γ * X 0 * X 1 + X 1 ^ 2) + C c * X 0 * X 1 ^ 3) := by
    rw [dehomogenize_zero_ellipseCompletenessHomPoly_eq]; ring
  rw [hsplit, map_add, map_add, homogeneousComponent_eq_self hhom2,
    homogeneousComponent_of_mem hhom3, homogeneousComponent_of_mem hhom4]; simp

/-- Over any algebraically closed extension `K / F` in characteristic `2`, the degree-`2` tangent
cone of `F_c` at `P_1 = (1 : 0 : 0)` (chart `X_0 = 1`) splits into two distinct linear factors
`(X_0 + δ X_1)(X_0 + δ⁻¹ X_1)` with `δ ≠ δ⁻¹`, proving that `P_1` is an ordinary double point. -/
theorem exists_tangent_cone_dehomogenize_zero_ellipseCompletenessHomPoly
    {F K : Type*} [Field F] [CharP F 2] [Field K] [Algebra F K] [IsAlgClosed K] {γ : F}
    (hγ : Irreducible (Polynomial.X ^ 2 + Polynomial.C γ * Polynomial.X + 1 : Polynomial F))
    (c : F) :
    ∃ δ : K, δ ≠ 0 ∧ δ ≠ δ⁻¹ ∧
      homogeneousComponent 2
          ((TauCeti.dehomogenize 0 (ellipseCompletenessHomPoly γ c)).map (algebraMap F K)) =
        (X 0 + C δ * X 1) * (X 0 + C δ⁻¹ * X 1) := by
  have hKchar : CharP K 2 := charP_of_injective_algebraMap (algebraMap F K).injective 2
  have hγ0 : γ ≠ 0 := gamma_ne_zero_of_irreducible hγ
  have hγK : algebraMap F K γ ≠ 0 := (map_ne_zero (algebraMap F K)).mpr hγ0
  let p : Polynomial K := Polynomial.X ^ 2 + Polynomial.C (algebraMap F K γ) * Polynomial.X + 1
  have hp_deg : p.degree ≠ 0 := by
    have hnd : p.natDegree = 2 := by dsimp only [p]; compute_degree!
    rw [Polynomial.degree_eq_natDegree (by intro h0; rw [h0] at hnd; simp at hnd), hnd]; decide
  obtain ⟨δ, hδ_root⟩ := IsAlgClosed.exists_root p hp_deg
  have hδ_eq : δ ^ 2 + algebraMap F K γ * δ + 1 = 0 := by simpa [p, Polynomial.IsRoot] using hδ_root
  have hδ0 : δ ≠ 0 := by rintro rfl; simp at hδ_eq
  have hδ_sum : δ + δ⁻¹ = algebraMap F K γ := by
    apply char_two_add_eq_zero_iff.mp
    have hmul : δ * (δ + δ⁻¹ + algebraMap F K γ) = 0 := by
      calc δ * (δ + δ⁻¹ + algebraMap F K γ) = δ ^ 2 + δ * δ⁻¹ + algebraMap F K γ * δ := by ring
        _ = δ ^ 2 + algebraMap F K γ * δ + 1 := by rw [mul_inv_cancel₀ hδ0]; ring
        _ = 0 := hδ_eq
    exact (mul_eq_zero.mp hmul).resolve_left hδ0
  have hδ_ne : δ ≠ δ⁻¹ := by
    intro heq; rw [← heq, char_two_add_self] at hδ_sum; exact hγK hδ_sum.symm
  refine ⟨δ, hδ0, hδ_ne, ?_⟩
  have hmap : (TauCeti.dehomogenize 0 (ellipseCompletenessHomPoly γ c)).map (algebraMap F K) =
      TauCeti.dehomogenize 0
        (ellipseCompletenessHomPoly (algebraMap F K γ) (algebraMap F K c)) := by
    rw [TauCeti.map_dehomogenize]; congr 1; simp [ellipseCompletenessHomPoly_def]
  rw [hmap, homogeneousComponent_two_dehomogenize_zero_ellipseCompletenessHomPoly, ← hδ_sum]
  have hprod : C δ * C δ⁻¹ = (1 : MvPolynomial (Fin 2) K) := by
    rw [← C_mul, mul_inv_cancel₀ hδ0, C_1]
  calc (X 0 ^ 2 + C (δ + δ⁻¹) * X 0 * X 1 + X 1 ^ 2 : MvPolynomial (Fin 2) K)
      = X 0 ^ 2 + (C δ + C δ⁻¹) * X 0 * X 1 + (C δ * C δ⁻¹) * X 1 ^ 2 := by
          rw [map_add, hprod, one_mul]
    _ = (X 0 + C δ * X 1) * (X 0 + C δ⁻¹ * X 1) := by ring

/-- Over any algebraically closed extension `K / F` in characteristic `2`, the degree-`2` tangent
cone of `F_c` at `P_2 = (0 : 1 : 0)` (chart `X_1 = 1`) splits into two distinct linear factors
`(X_0 + δ X_1)(X_0 + δ⁻¹ X_1)` with `δ ≠ δ⁻¹`, proving that `P_2` is an ordinary double point. -/
theorem exists_tangent_cone_dehomogenize_one_ellipseCompletenessHomPoly
    {F K : Type*} [Field F] [CharP F 2] [Field K] [Algebra F K] [IsAlgClosed K] {γ : F}
    (hγ : Irreducible (Polynomial.X ^ 2 + Polynomial.C γ * Polynomial.X + 1 : Polynomial F))
    (c : F) :
    ∃ δ : K, δ ≠ 0 ∧ δ ≠ δ⁻¹ ∧
      homogeneousComponent 2
          ((TauCeti.dehomogenize 1 (ellipseCompletenessHomPoly γ c)).map (algebraMap F K)) =
        (X 0 + C δ * X 1) * (X 0 + C δ⁻¹ * X 1) := by
  rw [dehomogenize_one_eq_dehomogenize_zero_ellipseCompletenessHomPoly]
  exact exists_tangent_cone_dehomogenize_zero_ellipseCompletenessHomPoly hγ c

end EllipseCompletenessPoly

/-! ### Part 2(ii): Absolute irreducibility of `ellipseCompletenessAffPoly` and `F_c` -/

section EllipseAbsoluteIrreducibility

open Polynomial
open scoped Polynomial.Bivariate

private lemma biv_ellipseCompletenessAffPoly_eq {R : Type*} [CommRing R] (γ c : R) :
    (Bivariate.equivMvPolynomial R).symm (ellipseCompletenessAffPoly γ c) =
      C (X ^ 2 + C γ * X + 1) * Y ^ 2 + C (C γ * (X ^ 2 + C γ * X + 1) + C c) * Y +
        C (X ^ 2 + C γ * X + 1 + C c * X) := by
  simp only [ellipseCompletenessAffPoly_def, map_add, map_mul, map_pow, map_one,
    Bivariate.equivMvPolynomial_symm_X_0, Bivariate.equivMvPolynomial_symm_X_1,
    Bivariate.equivMvPolynomial_symm_C]
  rw [show (1 : R[X][Y]) = C (1 : R[X]) from C_1.symm]
  simp only [← C_pow, ← C_mul, ← C_add]
  have hmid : C (X ^ 2 + C γ * X + 1) * C (C γ) + C (C c) =
      C (C γ * (X ^ 2 + C γ * X + 1) + C c : R[X]) := by
    simp only [← C_mul, ← C_add]; congr 1; ring
  have hconst : C (X ^ 2 + C γ * X + 1) * C 1 + C (C c) * C X =
      C (X ^ 2 + C γ * X + 1 + C c * X : R[X]) := by
    simp only [← C_mul, ← C_add]; congr 1; ring
  calc C (X ^ 2 + C γ * X + 1) * (Y ^ 2 + C (C γ) * Y + C 1) + C (C c) * (C X + Y)
      = C (X ^ 2 + C γ * X + 1) * Y ^ 2 + (C (X ^ 2 + C γ * X + 1) * C (C γ) + C (C c)) * Y +
          (C (X ^ 2 + C γ * X + 1) * C 1 + C (C c) * C X) := by ring
    _ = C (X ^ 2 + C γ * X + 1) * Y ^ 2 + C (C γ * (X ^ 2 + C γ * X + 1) + C c) * Y +
          C (X ^ 2 + C γ * X + 1 + C c * X) := by rw [hmid, hconst]

private lemma irreducible_biv_over_algClosed {K : Type*} [Field K] [CharP K 2] [IsAlgClosed K]
    {γ c : K} (hγ0 : γ ≠ 0) (hc0 : c ≠ 0) (hcγ : c ≠ γ ^ 3) :
    Irreducible ((Bivariate.equivMvPolynomial K).symm (ellipseCompletenessAffPoly γ c)) := by
  set Q : K[X] := X ^ 2 + C γ * X + 1
  set B : K[X] := C γ * Q + C c
  set A : K[X] := Q + C c * X
  set Φ : K[X][Y] := (Bivariate.equivMvPolynomial K).symm (ellipseCompletenessAffPoly γ c)
  have hΦ_eq : Φ = C Q * Y ^ 2 + C B * Y + C A := by
    dsimp only [Φ, Q, B, A]; rw [biv_ellipseCompletenessAffPoly_eq]
  have h2KX : (2 : K[X]) = 0 := CharP.cast_eq_zero K[X] 2
  have hQ_monic : Q.Monic := by dsimp only [Q]; monicity!
  have hQ_ne : Q ≠ 0 := hQ_monic.ne_zero
  have hQA_coprime : IsCoprime Q A := by
    refine ⟨1 + (X + C γ) * C c⁻¹, -(X + C γ) * C c⁻¹, ?_⟩
    have hc_inv : C c⁻¹ * C c = (1 : K[X]) := by rw [← C_mul, inv_mul_cancel₀ hc0, C_1]
    calc (1 + (X + C γ) * C c⁻¹) * Q + -(X + C γ) * C c⁻¹ * A
        = Q - (X + C γ) * (C c⁻¹ * C c) * X := by dsimp only [A]; ring
      _ = 1 := by rw [hc_inv, mul_one]; dsimp only [Q]; ring
  have hc2 : Φ.coeff 2 = Q := by rw [hΦ_eq]; simp
  have hc0' : Φ.coeff 0 = A := by rw [hΦ_eq]; simp
  have hΦ_prim : Φ.IsPrimitive := by
    rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
    intro r ⟨k, hk⟩
    have hr2 : r ∣ Φ.coeff 2 :=
      ⟨k.coeff 2, by simpa [coeff_C_mul] using congrArg (fun p : K[X][Y] ↦ p.coeff 2) hk⟩
    have hr0 : r ∣ Φ.coeff 0 :=
      ⟨k.coeff 0, by simpa [coeff_C_mul] using congrArg (fun p : K[X][Y] ↦ p.coeff 0) hk⟩
    rw [hc2] at hr2; rw [hc0'] at hr0
    exact hQA_coprime.isUnit_of_dvd' hr2 hr0
  rw [hΦ_prim.irreducible_iff_irreducible_map_fraction_map (K := RatFunc K)]
  set Ψ : Polynomial (RatFunc K) := Φ.map (algebraMap K[X] (RatFunc K))
  have hQ_rf_ne : algebraMap K[X] (RatFunc K) Q ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))).mpr hQ_ne
  have hΨ_deg : Ψ.natDegree = 2 := by
    have hndΦ : Φ.natDegree = 2 := by rw [hΦ_eq]; compute_degree!
    change (Φ.map (algebraMap K[X] (RatFunc K))).natDegree = 2
    rw [natDegree_map_eq_of_injective (IsFractionRing.injective K[X] (RatFunc K)), hndΦ]
  have hΨ_ne : Ψ ≠ 0 := by intro h0; rw [h0] at hΨ_deg; simp at hΨ_deg
  suffices hno_root : ∀ y₀ : RatFunc K, ¬Ψ.IsRoot y₀ by
    refine ⟨fun hu ↦ by have hd := Polynomial.natDegree_eq_zero_of_isUnit hu; omega,
      fun f g hfg ↦ ?_⟩
    by_contra! hnu
    obtain ⟨hfu, hgu⟩ := hnu
    have hf0 : f ≠ 0 := left_ne_zero_of_mul (hfg ▸ hΨ_ne)
    have hg0 : g ≠ 0 := right_ne_zero_of_mul (hfg ▸ hΨ_ne)
    have hfd_pos : 0 < f.natDegree := Nat.pos_of_ne_zero fun h0 ↦ by
      have hfc : f.coeff 0 ≠ 0 := fun hc ↦
        hf0 ((Polynomial.eq_C_of_natDegree_eq_zero h0).trans (by rw [hc, C_0]))
      exact hfu ((Polynomial.eq_C_of_natDegree_eq_zero h0) ▸ isUnit_C.mpr hfc.isUnit)
    have hgd_pos : 0 < g.natDegree := Nat.pos_of_ne_zero fun h0 ↦ by
      have hgc : g.coeff 0 ≠ 0 := fun hc ↦
        hg0 ((Polynomial.eq_C_of_natDegree_eq_zero h0).trans (by rw [hc, C_0]))
      exact hgu ((Polynomial.eq_C_of_natDegree_eq_zero h0) ▸ isUnit_C.mpr hgc.isUnit)
    have hsum_deg : f.natDegree + g.natDegree = 2 := by
      rw [← Polynomial.natDegree_mul hf0 hg0, ← hfg, hΨ_deg]
    have hf1 : f.natDegree = 1 := by omega
    have hc1 : f.coeff 1 ≠ 0 := by
      have hflc : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf0; rwa [← hf1, ← leadingCoeff]
    have hroot_f : f.IsRoot (-f.coeff 0 / f.coeff 1) := by
      have hfeq := Polynomial.eq_X_add_C_of_natDegree_le_one hf1.le
      rw [IsRoot.def]
      calc f.eval (-f.coeff 0 / f.coeff 1)
          = (C (f.coeff 1) * X + C (f.coeff 0)).eval (-f.coeff 0 / f.coeff 1) :=
              congrArg (eval (-f.coeff 0 / f.coeff 1)) hfeq
        _ = f.coeff 1 * (-f.coeff 0 / f.coeff 1) + f.coeff 0 := by
              simp only [eval_add, eval_mul, eval_C, eval_X]
        _ = 0 := by field_simp [hc1]; ring
    exact hno_root (-f.coeff 0 / f.coeff 1) (by rw [IsRoot.def, hfg, eval_mul,
      IsRoot.def.mp hroot_f, zero_mul])
  intro y₀ hy₀
  change (Φ.map (algebraMap K[X] (RatFunc K))).eval y₀ = 0 at hy₀
  rw [eval_map, hΦ_eq] at hy₀
  simp only [eval₂_add, eval₂_mul, eval₂_C, eval₂_pow, eval₂_X] at hy₀
  set z₀ : RatFunc K := algebraMap K[X] (RatFunc K) Q * y₀
  have hz₀_int : IsIntegral K[X] z₀ := by
    refine ⟨X ^ 2 + C B * X + C (Q * A), by monicity!, ?_⟩
    simp only [eval₂_add, eval₂_pow, eval₂_mul, eval₂_C, eval₂_X, map_mul]
    dsimp only [z₀]
    calc (algebraMap K[X] (RatFunc K) Q * y₀) ^ 2 +
          algebraMap K[X] (RatFunc K) B * (algebraMap K[X] (RatFunc K) Q * y₀) +
          algebraMap K[X] (RatFunc K) Q * algebraMap K[X] (RatFunc K) A
        = algebraMap K[X] (RatFunc K) Q * (algebraMap K[X] (RatFunc K) Q * y₀ ^ 2 +
            algebraMap K[X] (RatFunc K) B * y₀ + algebraMap K[X] (RatFunc K) A) := by ring
      _ = 0 := by rw [hy₀, mul_zero]
  obtain ⟨U, hU⟩ := IsIntegrallyClosed.isIntegral_iff.mp hz₀_int
  have hU_eq : U ^ 2 + B * U + Q * A = 0 := by
    apply IsFractionRing.injective K[X] (RatFunc K)
    rw [map_zero, map_add, map_add, map_pow, map_mul, map_mul, hU]
    dsimp only [z₀]
    calc (algebraMap K[X] (RatFunc K) Q * y₀) ^ 2 +
          algebraMap K[X] (RatFunc K) B * (algebraMap K[X] (RatFunc K) Q * y₀) +
          algebraMap K[X] (RatFunc K) Q * algebraMap K[X] (RatFunc K) A
        = algebraMap K[X] (RatFunc K) Q * (algebraMap K[X] (RatFunc K) Q * y₀ ^ 2 +
            algebraMap K[X] (RatFunc K) B * y₀ + algebraMap K[X] (RatFunc K) A) := by ring
      _ = 0 := by rw [hy₀, mul_zero]
  have hdeg_r : (X ^ 2 + C (c / γ) : K[X]).degree ≠ 0 := by
    have hnd : (X ^ 2 + C (c / γ) : K[X]).natDegree = 2 := by compute_degree!
    rw [degree_eq_natDegree (by intro h0; rw [h0] at hnd; simp at hnd), hnd]; decide
  obtain ⟨r, hr_root⟩ := IsAlgClosed.exists_root (X ^ 2 + C (c / γ) : K[X]) hdeg_r
  have hr_sq : r ^ 2 = c / γ :=
    char_two_add_eq_zero_iff.mp (by simpa [IsRoot.def] using hr_root)
  have hc_eq : c = γ * r ^ 2 := by rw [hr_sq, mul_div_cancel₀ _ hγ0]
  have hr0 : r ≠ 0 := by
    rintro rfl; rw [zero_pow (by positivity : 2 ≠ 0), mul_zero] at hc_eq; exact hc0 hc_eq
  have hrγ : r ≠ γ := by rintro rfl; exact hcγ (by linear_combination hc_eq)
  have hrγ_add : r + γ ≠ 0 := fun h ↦ hrγ (char_two_add_eq_zero_iff.mp h)
  set P : K[X] := X ^ 2 + C γ * X + C (1 + r ^ 2)
  have hP_monic : P.Monic := by dsimp only [P]; monicity!
  have hP_deg : P.natDegree = 2 := by dsimp only [P]; compute_degree!
  have hP_sep : P.Separable := by
    have h2K : (2 : K) = 0 := CharP.cast_eq_zero K 2
    have hder : P.derivative = C γ := by
      dsimp only [P]
      simp only [derivative_add, derivative_X_pow, derivative_mul, derivative_C, derivative_X,
        Nat.cast_ofNat, h2K, C_0, zero_mul, zero_add, mul_one, add_zero]
    rw [Polynomial.Separable, hder]
    exact ⟨0, C γ⁻¹, by rw [zero_mul, zero_add, ← C_mul, inv_mul_cancel₀ hγ0, C_1]⟩
  have hP_not_unit : ¬IsUnit P := by
    rw [isUnit_iff_degree_eq_zero, degree_eq_natDegree hP_monic.ne_zero, hP_deg]; decide
  obtain ⟨π, hπ_irr, hπ_dvd⟩ :=
    WfDvdMonoid.exists_irreducible_factor hP_not_unit hP_monic.ne_zero
  have hB_eq : B = C γ * P := by
    dsimp only [B, Q, P]; rw [hc_eq, C_add, C_1, C_mul, C_pow]; ring
  set W : K[X] := U + C (r ^ 2) * X + C (r ^ 3)
  have hW_id : W ^ 2 + C γ * P * W = P ^ 2 + C (r ^ 3 * (r + γ)) * P := by
    apply char_two_add_eq_zero_iff.mp
    have hUA : U ^ 2 + B * U + Q * A = 0 := hU_eq; rw [hB_eq] at hUA
    have hW_def : W = U + C r ^ 2 * X + C r ^ 3 := by dsimp only [W]; rw [C_pow, C_pow]
    have hC_rhs : C (r ^ 3 * (r + γ)) = C r ^ 4 + C r ^ 3 * C γ := by
      simp only [← C_pow, ← C_mul, ← C_add]; congr 1; ring
    have hP_def : P = X ^ 2 + C γ * X + 1 + C r ^ 2 := by
      dsimp only [P]; rw [C_add, C_1, C_pow]; ring
    have hQ_def : Q = X ^ 2 + C γ * X + 1 := rfl
    have hA_def : A = X ^ 2 + C γ * X + 1 + C γ * C r ^ 2 * X := by
      dsimp only [A]; rw [hQ_def, hc_eq, C_mul, C_pow]
    rw [hQ_def, hA_def, hP_def] at hUA; rw [hW_def, hC_rhs, hP_def]
    linear_combination hUA +
      (U * C r ^ 2 * X + U * C r ^ 3 + C r ^ 2 + C r ^ 2 * X * C γ +
        C r ^ 2 * X ^ 2 + C r ^ 3 * X * C γ ^ 2 + C r ^ 3 * X ^ 2 * C γ +
        C r ^ 3 * C γ + C r ^ 4 + C r ^ 4 * X * C γ + C r ^ 4 * X ^ 2 +
        C r ^ 5 * C γ + C r ^ 6 + X * C r ^ 5) * h2KX
  have hπ_W2 : π ∣ W ^ 2 := by
    have hdvd_rhs : π ∣ P ^ 2 + C (r ^ 3 * (r + γ)) * P :=
      dvd_add (hπ_dvd.trans (dvd_pow_self P (by decide))) (hπ_dvd.trans (dvd_mul_left P _))
    rw [← hW_id] at hdvd_rhs
    have hdvd_pw : π ∣ C γ * P * W := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hπ_dvd (C γ)) W
    have hdvd_sub := dvd_sub hdvd_rhs hdvd_pw
    rwa [add_sub_cancel_right] at hdvd_sub
  have hπ_W : π ∣ W := hπ_irr.prime.dvd_of_dvd_pow hπ_W2
  have hπ2_W2 : π ^ 2 ∣ W ^ 2 := pow_dvd_pow_of_dvd hπ_W 2
  have hπ2_PW : π ^ 2 ∣ C γ * P * W := by
    obtain ⟨k₁, hk₁⟩ := hπ_dvd; obtain ⟨k₂, hk₂⟩ := hπ_W
    exact ⟨C γ * k₁ * k₂, by rw [hk₁, hk₂]; ring⟩
  have hπ2_P2 : π ^ 2 ∣ P ^ 2 := pow_dvd_pow_of_dvd hπ_dvd 2
  have hπ2_cP : π ^ 2 ∣ C (r ^ 3 * (r + γ)) * P := by
    rw [show C (r ^ 3 * (r + γ)) * P = W ^ 2 + C γ * P * W - P ^ 2 by rw [hW_id]; ring]
    exact dvd_sub (dvd_add hπ2_W2 hπ2_PW) hπ2_P2
  have hcoeff_ne : r ^ 3 * (r + γ) ≠ 0 := mul_ne_zero (pow_ne_zero 3 hr0) hrγ_add
  have hπ2_P : π ^ 2 ∣ P := by
    obtain ⟨k, hk⟩ := hπ2_cP
    refine ⟨C (r ^ 3 * (r + γ))⁻¹ * k, ?_⟩
    have hc_inv : C (r ^ 3 * (r + γ))⁻¹ * C (r ^ 3 * (r + γ)) = (1 : K[X]) := by
      rw [← C_mul, inv_mul_cancel₀ hcoeff_ne, C_1]
    calc P = C (r ^ 3 * (r + γ))⁻¹ * C (r ^ 3 * (r + γ)) * P := by rw [hc_inv, one_mul]
      _ = C (r ^ 3 * (r + γ))⁻¹ * (C (r ^ 3 * (r + γ)) * P) := by ring
      _ = π ^ 2 * (C (r ^ 3 * (r + γ))⁻¹ * k) := by rw [hk]; ring
  exact hπ_irr.not_isUnit (hP_sep.squarefree π (by rwa [← sq]))

/-- Under `Irreducible (X ^ 2 + C γ * X + 1)`, `c ≠ 0`, and `c ≠ γ ^ 3` in characteristic `2`,
the affine quartic polynomial `ellipseCompletenessAffPoly γ c` is absolutely irreducible. -/
theorem isAbsolutelyIrreducible_ellipseCompletenessAffPoly
    {F : Type*} [Field F] [CharP F 2] {γ c : F}
    (hγ : Irreducible (X ^ 2 + C γ * X + 1 : F[X])) (hc0 : c ≠ 0) (hcγ : c ≠ γ ^ 3) :
    (ellipseCompletenessAffPoly γ c).IsAbsolutelyIrreducible := by
  rw [MvPolynomial.isAbsolutelyIrreducible_iff]
  let K := AlgebraicClosure F
  have hKchar : CharP K 2 := charP_of_injective_algebraMap (algebraMap F K).injective 2
  have hγ0 : γ ≠ 0 := gamma_ne_zero_of_irreducible hγ
  have hγK : algebraMap F K γ ≠ 0 := (map_ne_zero (algebraMap F K)).mpr hγ0
  have hcK : algebraMap F K c ≠ 0 := (map_ne_zero (algebraMap F K)).mpr hc0
  have hcγK : algebraMap F K c ≠ (algebraMap F K γ) ^ 3 := by
    intro h; apply hcγ; apply (algebraMap F K).injective; simpa using h
  rw [show (ellipseCompletenessAffPoly γ c).map (algebraMap F K) =
      ellipseCompletenessAffPoly (algebraMap F K γ) (algebraMap F K c) by
    simp [ellipseCompletenessAffPoly_def]]
  exact (MulEquiv.irreducible_iff (Bivariate.equivMvPolynomial K).symm.toMulEquiv).mp
    (irreducible_biv_over_algClosed hγK hcK hcγK)

/-- Under `Irreducible (X ^ 2 + C γ * X + 1)`, `c ≠ 0`, and `c ≠ γ ^ 3` in characteristic `2`,
the homogeneous degree-`4` polynomial `ellipseCompletenessHomPoly γ c` is absolutely irreducible. -/
theorem isAbsolutelyIrreducible_ellipseCompletenessHomPoly
    {F : Type*} [Field F] [CharP F 2] {γ c : F}
    (hγ : Irreducible (X ^ 2 + C γ * X + 1 : F[X])) (hc0 : c ≠ 0) (hcγ : c ≠ γ ^ 3) :
    (ellipseCompletenessHomPoly γ c).IsAbsolutelyIrreducible := by
  have hnot_dvd : ¬MvPolynomial.X 2 ∣ ellipseCompletenessHomPoly γ c := by
    intro ⟨Q, hQ⟩; have hev := congrArg (MvPolynomial.eval ![1, 1, 0]) hQ; simp at hev
  rw [← MvPolynomial.isAbsolutelyIrreducible_dehomogenize_iff (i := 2)
    (isHomogeneous_ellipseCompletenessHomPoly γ c) hnot_dvd,
    dehomogenize_two_ellipseCompletenessHomPoly]
  exact isAbsolutelyIrreducible_ellipseCompletenessAffPoly hγ hc0 hcγ

end EllipseAbsoluteIrreducibility

/-! ### Part 2(iii): Function field of `Γ_c` and proof that its genus equals `1` -/

section EllipseGenusOne

open Polynomial

/-- Any field `L / F` generated over `F` by a transcendental coordinate `x` and an element `y`
satisfying `ellipseCompletenessAffPoly γ c (x, y) = 0` is an algebraic function field over `F`. -/
theorem isFunctionField_of_aeval_ellipseCompletenessAffPoly
    {F L : Type*} [Field F] [CharP F 2] [Field L] [Algebra F L] {γ c : F}
    (hγ : Irreducible (X ^ 2 + C γ * X + 1 : F[X])) (hc0 : c ≠ 0) (hcγ : c ≠ γ ^ 3)
    {x y : L} (hx : Transcendental F x) (hgen : F⟮x, y⟯ = ⊤)
    (hxy : MvPolynomial.aeval ![x, y] (ellipseCompletenessAffPoly γ c) = 0) :
    TauCeti.IsFunctionField F L :=
  TauCeti.isFunctionField_of_aeval_eq_zero
    (isAbsolutelyIrreducible_ellipseCompletenessAffPoly hγ hc0 hcγ).ne_zero hx hgen hxy

/-- Any field `L / F` generated over `F` by a transcendental coordinate `x` and an element `y`
satisfying `ellipseCompletenessAffPoly γ c (x, y) = 0` has `F` as its exact constant field. -/
theorem isIntegrallyClosedIn_of_aeval_ellipseCompletenessAffPoly
    {F L : Type*} [Field F] [CharP F 2] [Field L] [Algebra F L] {γ c : F}
    (hγ : Irreducible (X ^ 2 + C γ * X + 1 : F[X])) (hc0 : c ≠ 0) (hcγ : c ≠ γ ^ 3)
    {x y : L} (hx : Transcendental F x) (hgen : F⟮x, y⟯ = ⊤)
    (hxy : MvPolynomial.aeval ![x, y] (ellipseCompletenessAffPoly γ c) = 0) :
    IsIntegrallyClosedIn F L := by
  have habs := isAbsolutelyIrreducible_ellipseCompletenessAffPoly hγ hc0 hcγ
  have hdom := TauCeti.isDomain_tensorProduct_of_irreducible_map (AlgebraicClosure F)
    habs.1 hx hgen hxy
  exact TauCeti.algebraicClosure_eq_bot_iff_isIntegrallyClosedIn.mp
    (TauCeti.algebraicClosure_eq_bot_of_isDomain_tensorProduct (AlgebraicClosure F))

private lemma genus_eq_one_over_algClosed
    {K L : Type*} [Field K] [CharP K 2] [IsAlgClosed K] [Field L] [Algebra K L]
    {γ c : K} (hγ0 : γ ≠ 0) (hc0 : c ≠ 0) (hcγ : c ≠ γ ^ 3)
    {x y : L} (hx : Transcendental K x) (hgen : K⟮x, y⟯ = ⊤)
    (hxy : MvPolynomial.aeval ![x, y] (ellipseCompletenessAffPoly γ c) = 0) :
    TauCeti.genus K L = 1 := by
  classical
  let _ : Algebra (RatFunc K) L := TauCeti.ratFuncAlgebraOfTranscendental hx
  let _ : IsScalarTower K (RatFunc K) L := TauCeti.isScalarTower_ratFuncAlgebraOfTranscendental hx
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : CharP (RatFunc K) 2 :=
    charP_of_injective_algebraMap (algebraMap K (RatFunc K)).injective 2
  let _ : CharP L 2 := charP_of_injective_algebraMap (algebraMap K L).injective 2
  have h2L : (2 : L) = 0 := CharP.cast_eq_zero L 2
  have hX_eq : algebraMap (RatFunc K) L RatFunc.X = x :=
    TauCeti.algebraMap_ratFuncAlgebraOfTranscendental_X hx
  have hdeg_r : (X ^ 2 + C (c / γ) : K[X]).degree ≠ 0 := by
    have hnd : (X ^ 2 + C (c / γ) : K[X]).natDegree = 2 := by compute_degree!
    rw [degree_eq_natDegree (by intro h0; rw [h0] at hnd; simp at hnd), hnd]; decide
  obtain ⟨r, hr_root⟩ := IsAlgClosed.exists_root (X ^ 2 + C (c / γ) : K[X]) hdeg_r
  have hr_sq : r ^ 2 = c / γ :=
    char_two_add_eq_zero_iff.mp (by simpa [IsRoot.def] using hr_root)
  have hc_eq : c = γ * r ^ 2 := by rw [hr_sq, mul_div_cancel₀ _ hγ0]
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [zero_pow (by positivity : 2 ≠ 0), mul_zero] at hc_eq
    exact hc0 hc_eq
  have hrγ : r ≠ γ := by
    rintro rfl; exact hcγ (by linear_combination hc_eq)
  have hrγ_add : r + γ ≠ 0 := fun h ↦ hrγ (char_two_add_eq_zero_iff.mp h)
  set P : K[X] := X ^ 2 + C γ * X + C (1 + r ^ 2)
  have hP_deg0 : P.degree ≠ 0 := by
    have hnd : P.natDegree = 2 := by dsimp only [P]; compute_degree!
    rw [degree_eq_natDegree (by intro h0; rw [h0] at hnd; simp at hnd), hnd]; decide
  obtain ⟨α, hα_root⟩ := IsAlgClosed.exists_root P hP_deg0
  have hα_eq : α ^ 2 + γ * α + (1 + r ^ 2) = 0 := by simpa [P, IsRoot.def] using hα_root
  set β : K := α + γ
  have hαβ_ne : α ≠ β := by
    intro heq
    have : γ = 0 := by
      have h1 : α + (α + γ) = 0 := char_two_add_eq_zero_iff.mpr heq
      linear_combination h1 - α * CharP.cast_eq_zero K 2
    exact hγ0 this
  have hP_fac : P = (X - C α) * (X - C β) := by
    have h2KX : (2 : K[X]) = 0 := CharP.cast_eq_zero K[X] 2
    dsimp only [P, β]
    have hprod : α * (α + γ) = 1 + r ^ 2 := by
      apply char_two_add_eq_zero_iff.mp
      calc α * (α + γ) + (1 + r ^ 2) = α ^ 2 + γ * α + (1 + r ^ 2) := by ring
        _ = 0 := hα_eq
    rw [← hprod, C_mul, C_add]
    have hlin : (X ^ 2 + C γ * X + C α * (C α + C γ)) - (X - C α) * (X - (C α + C γ)) = 0 := by
      linear_combination (C γ * X + C α * X) * h2KX
    exact sub_eq_zero.mp hlin
  have hP_rf_eq : algebraMap K[X] (RatFunc K) P =
      (RatFunc.X - RatFunc.C α) * (RatFunc.X - RatFunc.C β) := by
    rw [hP_fac, map_mul, map_sub, map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C,
      RatFunc.algebraMap_C]
  have hXa_ne : (RatFunc.X - RatFunc.C α : RatFunc K) ≠ 0 := by
    rw [← RatFunc.algebraMap_X, ← RatFunc.algebraMap_C, ← map_sub]
    exact (map_ne_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))).mpr (X_sub_C_ne_zero α)
  have hXb_ne : (RatFunc.X - RatFunc.C β : RatFunc K) ≠ 0 := by
    rw [← RatFunc.algebraMap_X, ← RatFunc.algebraMap_C, ← map_sub]
    exact (map_ne_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))).mpr (X_sub_C_ne_zero β)
  have hP_rf_ne : algebraMap K[X] (RatFunc K) P ≠ 0 := by
    rw [hP_rf_eq]; exact mul_ne_zero hXa_ne hXb_ne
  have hPL_ne : algebraMap (RatFunc K) L (algebraMap K[X] (RatFunc K) P) ≠ 0 :=
    (_root_.map_ne_zero _).mpr hP_rf_ne
  have hPL_val : algebraMap (RatFunc K) L (algebraMap K[X] (RatFunc K) P) =
      x ^ 2 + algebraMap K L γ * x + 1 + algebraMap K L (r ^ 2) := by
    dsimp only [P]
    simp only [map_add, map_pow, map_mul, RatFunc.algebraMap_X, RatFunc.algebraMap_C, hX_eq,
      ← RatFunc.algebraMap_eq_C, ← IsScalarTower.algebraMap_apply K (RatFunc K) L, map_one]; ring
  have hγL_ne : algebraMap K L γ ≠ 0 := (_root_.map_ne_zero _).mpr hγ0
  have hQxL_ne : x ^ 2 + algebraMap K L γ * x + 1 ≠ 0 := by
    intro h0; refine hx ⟨X ^ 2 + C γ * X + 1, ?_, ?_⟩
    · intro hzero
      have hnd : (X ^ 2 + C γ * X + 1 : K[X]).natDegree = 2 := by compute_degree!
      rw [hzero, natDegree_zero] at hnd; omega
    · simp [h0]
  let z : L :=
    ((x ^ 2 + algebraMap K L γ * x + 1) * y + algebraMap K L (r ^ 2) * x +
      algebraMap K L (r ^ 3)) /
      (algebraMap K L γ * (x ^ 2 + algebraMap K L γ * x + 1 + algebraMap K L (r ^ 2)))
  let c₀ : K := r ^ 3 * (r + γ) / γ ^ 2
  have hc₀_ne : c₀ ≠ 0 :=
    div_ne_zero (mul_ne_zero (pow_ne_zero 3 hr0) hrγ_add) (pow_ne_zero 2 hγ0)
  let u : RatFunc K :=
    algebraMap K (RatFunc K) (γ⁻¹ ^ 2) +
      algebraMap K (RatFunc K) c₀ / algebraMap K[X] (RatFunc K) P
  have hgen_z : (RatFunc K)⟮z⟯ = ⊤ := by
    have hy_in : y ∈ (RatFunc K)⟮z⟯ := by
      have hz_mem : z ∈ (RatFunc K)⟮z⟯ := IntermediateField.mem_adjoin_simple_self _ z
      have hx_mem : x ∈ (RatFunc K)⟮z⟯ := by
        rw [← hX_eq]; exact (RatFunc K)⟮z⟯.algebraMap_mem RatFunc.X
      have hK_mem : ∀ a : K, algebraMap K L a ∈ (RatFunc K)⟮z⟯ := fun a ↦ by
        rw [IsScalarTower.algebraMap_apply K (RatFunc K) L]
        exact (RatFunc K)⟮z⟯.algebraMap_mem _
      have hy_expr : y =
          (z * (algebraMap K L γ * (x ^ 2 + algebraMap K L γ * x + 1 + algebraMap K L (r ^ 2))) +
            algebraMap K L (r ^ 2) * x + algebraMap K L (r ^ 3)) /
            (x ^ 2 + algebraMap K L γ * x + 1) := by
        have hden : algebraMap K L γ *
            (x ^ 2 + algebraMap K L γ * x + 1 + algebraMap K L (r ^ 2)) ≠ 0 := by
          rw [← hPL_val]; exact mul_ne_zero hγL_ne hPL_ne
        have hmul_z : z * (algebraMap K L γ *
            (x ^ 2 + algebraMap K L γ * x + 1 + algebraMap K L (r ^ 2))) =
            (x ^ 2 + algebraMap K L γ * x + 1) * y + algebraMap K L (r ^ 2) * x +
              algebraMap K L (r ^ 3) := by
          dsimp only [z]; exact div_mul_cancel₀ _ hden
        have hnum_eq :
            z * (algebraMap K L γ * (x ^ 2 + algebraMap K L γ * x + 1 + algebraMap K L (r ^ 2))) +
              algebraMap K L (r ^ 2) * x + algebraMap K L (r ^ 3) =
            (x ^ 2 + algebraMap K L γ * x + 1) * y +
              (algebraMap K L (r ^ 2) * x + algebraMap K L (r ^ 2) * x) +
              (algebraMap K L (r ^ 3) + algebraMap K L (r ^ 3)) := by rw [hmul_z]; ring
        rw [hnum_eq, char_two_add_self, char_two_add_self, add_zero, add_zero,
          mul_div_cancel_left₀ _ hQxL_ne]
      rw [hy_expr]
      refine div_mem (add_mem (add_mem (mul_mem hz_mem (mul_mem (hK_mem γ)
        (add_mem (add_mem (add_mem (pow_mem hx_mem 2) (mul_mem (hK_mem γ) hx_mem))
          (one_mem _)) (hK_mem (r ^ 2))))) (mul_mem (hK_mem (r ^ 2)) hx_mem))
        (hK_mem (r ^ 3)))
        (add_mem (add_mem (pow_mem hx_mem 2) (mul_mem (hK_mem γ) hx_mem)) (one_mem _))
    have htop_y : (RatFunc K)⟮y⟯ = ⊤ :=
      TauCeti.adjoin_eq_top_ratFunc_of_adjoin_pair_eq_top hx (by rwa [Set.pair_comm])
    rw [eq_top_iff, ← htop_y, IntermediateField.adjoin_simple_le_iff]; exact hy_in
  have hz_eq : z ^ 2 - z = algebraMap (RatFunc K) L u := by
    have hev := hxy; rw [aeval_ellipseCompletenessAffPoly] at hev
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hc_eq] at hev
    set Qx : L := x ^ 2 + algebraMap K L γ * x + 1
    set r1 : L := algebraMap K L r; set r2 : L := algebraMap K L r ^ 2
    set r3 : L := algebraMap K L r ^ 3; set γL : L := algebraMap K L γ
    have hPL_val' : algebraMap (RatFunc K) L (algebraMap K[X] (RatFunc K) P) = Qx + r2 := by
      rw [hPL_val]; simp [Qx, r2]
    have hPL_ne' : Qx + r2 ≠ 0 := by rwa [← hPL_val']
    have hr2_eq : algebraMap K L (r ^ 2) = r2 := map_pow _ r 2
    have hr3_eq : algebraMap K L (r ^ 3) = r3 := map_pow _ r 3
    have hu_val : algebraMap (RatFunc K) L u =
        γL⁻¹ ^ 2 + r3 * (r1 + γL) / (γL ^ 2 * (Qx + r2)) := by
      dsimp only [u, c₀]
      rw [map_add, map_div₀, ← IsScalarTower.algebraMap_apply K (RatFunc K) L,
        ← IsScalarTower.algebraMap_apply K (RatFunc K) L, hPL_val', map_div₀, map_pow,
        map_inv₀, map_mul, map_add, hr3_eq, map_pow]
      dsimp only [r1, γL]; field_simp [hγL_ne, hPL_ne']
    rw [hu_val, char_two_sub_eq_add]
    have hz_def : z = (Qx * y + r2 * x + r3) / (γL * (Qx + r2)) := by
      dsimp only [z, Qx, r2, r3, γL]; rw [hr2_eq, hr3_eq]
    rw [hz_def]
    have hev' : Qx * (y ^ 2 + γL * y + 1) + γL * r2 * (x + y) = 0 := by
      simpa only [Qx, r2, γL, map_mul, map_pow] using hev
    have hW_id_L : (Qx * y + r2 * x + r3) ^ 2 + γL * (Qx + r2) * (Qx * y + r2 * x + r3) =
        (Qx + r2) ^ 2 + r3 * (r1 + γL) * (Qx + r2) := by
      apply char_two_add_eq_zero_iff.mp
      dsimp only [Qx, r1, r2, r3, γL] at hev' ⊢
      set t : L :=
        algebraMap K L r ^ 2 + algebraMap K L r ^ 4 + algebraMap K L r ^ 6 +
        algebraMap K L γ * algebraMap K L r ^ 3 + algebraMap K L γ * algebraMap K L r ^ 5 +
        y * algebraMap K L r ^ 3 + x * algebraMap K L r ^ 5 +
        x * algebraMap K L γ * algebraMap K L r ^ 2 +
        x * algebraMap K L γ * algebraMap K L r ^ 4 +
        x * algebraMap K L γ ^ 2 * algebraMap K L r ^ 3 +
        x * y * algebraMap K L r ^ 2 + x * y * algebraMap K L γ * algebraMap K L r ^ 3 +
        x ^ 2 * algebraMap K L r ^ 2 + x ^ 2 * algebraMap K L r ^ 4 +
        x ^ 2 * algebraMap K L γ * algebraMap K L r ^ 3 + x ^ 2 * y * algebraMap K L r ^ 3 +
        x ^ 2 * y * algebraMap K L γ * algebraMap K L r ^ 2 + x ^ 3 * y * algebraMap K L r ^ 2
      have hid : ((x ^ 2 + algebraMap K L γ * x + 1) * y + algebraMap K L r ^ 2 * x +
            algebraMap K L r ^ 3) ^ 2 +
          algebraMap K L γ * (x ^ 2 + algebraMap K L γ * x + 1 + algebraMap K L r ^ 2) *
            ((x ^ 2 + algebraMap K L γ * x + 1) * y + algebraMap K L r ^ 2 * x +
              algebraMap K L r ^ 3) +
          ((x ^ 2 + algebraMap K L γ * x + 1 + algebraMap K L r ^ 2) ^ 2 +
            algebraMap K L r ^ 3 * (algebraMap K L r + algebraMap K L γ) *
              (x ^ 2 + algebraMap K L γ * x + 1 + algebraMap K L r ^ 2)) =
          (x ^ 2 + algebraMap K L γ * x + 1) *
            ((x ^ 2 + algebraMap K L γ * x + 1) * (y ^ 2 + algebraMap K L γ * y + 1) +
              algebraMap K L γ * algebraMap K L r ^ 2 * (x + y)) + 2 * t := by
        dsimp only [t]; ring
      rw [hid, hev', mul_zero, zero_add, h2L, zero_mul]
    calc ((Qx * y + r2 * x + r3) / (γL * (Qx + r2))) ^ 2 +
          (Qx * y + r2 * x + r3) / (γL * (Qx + r2))
        = ((Qx * y + r2 * x + r3) ^ 2 + γL * (Qx + r2) * (Qx * y + r2 * x + r3)) /
            (γL ^ 2 * (Qx + r2) ^ 2) := by field_simp [hγL_ne, hPL_ne']
      _ = ((Qx + r2) ^ 2 + r3 * (r1 + γL) * (Qx + r2)) / (γL ^ 2 * (Qx + r2) ^ 2) := by
          rw [hW_id_L]
      _ = γL⁻¹ ^ 2 + r3 * (r1 + γL) / (γL ^ 2 * (Qx + r2)) := by
          field_simp [hγL_ne, hPL_ne']
  set Pα : TauCeti.Place K (RatFunc K) := TauCeti.Place.adicOfIrreducible (irreducible_X_sub_C α)
  set Pβ : TauCeti.Place K (RatFunc K) := TauCeti.Place.adicOfIrreducible (irreducible_X_sub_C β)
  have hPα_ne_Pβ : Pα ≠ Pβ := by
    intro heq
    have hassoc := (TauCeti.Place.adicOfIrreducible_eq_adicOfIrreducible_iff
      (irreducible_X_sub_C α) (irreducible_X_sub_C β)).mp heq
    have hmon := eq_of_monic_of_associated (monic_X_sub_C α) (monic_X_sub_C β) hassoc
    have hev := congrArg (eval α) hmon
    simp only [eval_sub, eval_X, eval_C, sub_self] at hev
    exact hαβ_ne (sub_eq_zero.mp hev.symm)
  have hord_c_div_P (Qpl : TauCeti.Place K (RatFunc K)) :
      Qpl.ord (algebraMap K (RatFunc K) c₀ / algebraMap K[X] (RatFunc K) P) =
        -(Qpl.ord (RatFunc.X - RatFunc.C α) + Qpl.ord (RatFunc.X - RatFunc.C β)) := by
    have hc₀_rf : algebraMap K (RatFunc K) c₀ ≠ 0 := (_root_.map_ne_zero _).mpr hc₀_ne
    rw [Qpl.ord_div hc₀_rf hP_rf_ne, Qpl.ord_algebraMap, hP_rf_eq,
      Qpl.ord_mul hXa_ne hXb_ne, zero_sub]
  have hord_u_Pα : Pα.ord u = -1 := by
    have hnot_assoc : ¬Associated (X - C α : K[X]) (X - C β) := fun h ↦ by
      have hev := congrArg (eval α)
        (eq_of_monic_of_associated (monic_X_sub_C α) (monic_X_sub_C β) h)
      simp only [eval_sub, eval_X, eval_C, sub_self] at hev
      exact hαβ_ne (sub_eq_zero.mp hev.symm)
    have hord2 : Pα.ord (algebraMap K (RatFunc K) c₀ / algebraMap K[X] (RatFunc K) P) = -1 := by
      rw [hord_c_div_P Pα, TauCeti.Place.ord_adicOfIrreducible_X_sub_C_self α,
        TauCeti.Place.ord_adicOfIrreducible_X_sub_C_of_not_associated (irreducible_X_sub_C α)
          hnot_assoc]; ring
    have hne : (algebraMap K (RatFunc K) (γ⁻¹ ^ 2) : RatFunc K) ≠ 0 :=
      (_root_.map_ne_zero _).mpr (pow_ne_zero 2 (inv_ne_zero hγ0))
    dsimp only [u]
    rw [Pα.ord_add_eq_min_of_ord_ne hne (div_ne_zero ((_root_.map_ne_zero _).mpr hc₀_ne) hP_rf_ne)
      (by rw [Pα.ord_algebraMap, hord2]; decide), Pα.ord_algebraMap, hord2]; decide
  have hord_u_Pβ : Pβ.ord u = -1 := by
    have hnot_assoc : ¬Associated (X - C β : K[X]) (X - C α) := fun h ↦ by
      have hev := congrArg (eval β)
        (eq_of_monic_of_associated (monic_X_sub_C β) (monic_X_sub_C α) h)
      simp only [eval_sub, eval_X, eval_C, sub_self] at hev
      exact hαβ_ne (sub_eq_zero.mp hev.symm).symm
    have hord2 : Pβ.ord (algebraMap K (RatFunc K) c₀ / algebraMap K[X] (RatFunc K) P) = -1 := by
      rw [hord_c_div_P Pβ,
        TauCeti.Place.ord_adicOfIrreducible_X_sub_C_of_not_associated (irreducible_X_sub_C β)
          hnot_assoc, TauCeti.Place.ord_adicOfIrreducible_X_sub_C_self β]; ring
    have hne : (algebraMap K (RatFunc K) (γ⁻¹ ^ 2) : RatFunc K) ≠ 0 :=
      (_root_.map_ne_zero _).mpr (pow_ne_zero 2 (inv_ne_zero hγ0))
    dsimp only [u]
    rw [Pβ.ord_add_eq_min_of_ord_ne hne (div_ne_zero ((_root_.map_ne_zero _).mpr hc₀_ne) hP_rf_ne)
      (by rw [Pβ.ord_algebraMap, hord2]; decide), Pβ.ord_algebraMap, hord2]; decide
  have hreg_other : ∀ Qpl : TauCeti.Place K (RatFunc K), Qpl ∉ ({Pα, Pβ} : Finset _) →
      ∃ w : RatFunc K, u - (w ^ 2 - w) ∈ Qpl.integers := by
    intro Qpl hQpl; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hQpl
    refine ⟨0, ?_⟩; rw [zero_pow (by decide), sub_zero, sub_zero]
    refine add_mem (Qpl.algebraMap_mem_integers _) ?_
    rw [Qpl.mem_integers_iff_ord_nonneg, hord_c_div_P Qpl]
    by_cases hinf : Qpl = TauCeti.Place.infty K
    · subst hinf
      have hdeg1 (c : K) : (RatFunc.X - RatFunc.C c : RatFunc K).intDegree = 1 := by
        rw [← RatFunc.algebraMap_X, ← RatFunc.algebraMap_C, ← map_sub,
          RatFunc.intDegree_polynomial, natDegree_X_sub_C, Nat.cast_one]
      rw [TauCeti.Place.ord_infty, TauCeti.Place.ord_infty, hdeg1 α, hdeg1 β]; omega
    · rw [TauCeti.Place.ord_X_sub_C_eq_zero_of_ne α hQpl.1 hinf,
        TauCeti.Place.ord_X_sub_C_eq_zero_of_ne β hQpl.2 hinf]; omega
  have h2g := TauCeti.two_mul_genus_eq_of_exists_reduced_artinSchreier_poles_ratFunc
    (k := K) (F := L) 2 hgen_z hz_eq {Pα, Pβ} (fun _ ↦ 1) (by simp)
    (fun Qpl hQpl ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hQpl
      refine ⟨0, ?_⟩
      rw [zero_pow (by decide), sub_zero, sub_zero]
      rcases hQpl with rfl | rfl <;> assumption)
    (fun _ _ ↦ by decide) hreg_other
  have hdegα : Pα.degree = 1 := by
    dsimp only [Pα]; rw [TauCeti.Place.degree_adicOfIrreducible, natDegree_X_sub_C]
  have hdegβ : Pβ.degree = 1 := by
    dsimp only [Pβ]; rw [TauCeti.Place.degree_adicOfIrreducible, natDegree_X_sub_C]
  rw [Finset.sum_pair hPα_ne_Pβ, hdegα, hdegβ] at h2g; omega

/-- Over any perfect field `F` of characteristic `2` (in particular, any finite field of
characteristic `2`), if `Irreducible (X ^ 2 + C γ * X + 1)`, `c ≠ 0`, and `c ≠ γ ^ 3`, then any
field `L / F` generated over `F` by a transcendental coordinate `x` and an element `y` satisfying
`ellipseCompletenessAffPoly γ c (x, y) = 0` has genus `1`. -/
theorem genus_eq_one_of_aeval_ellipseCompletenessAffPoly
    {F L : Type*} [Field F] [CharP F 2] [PerfectField F] [Field L] [Algebra F L] {γ c : F}
    (hγ : Irreducible (X ^ 2 + C γ * X + 1 : F[X])) (hc0 : c ≠ 0) (hcγ : c ≠ γ ^ 3)
    {x y : L} (hx : Transcendental F x) (hgen : F⟮x, y⟯ = ⊤)
    (hxy : MvPolynomial.aeval ![x, y] (ellipseCompletenessAffPoly γ c) = 0) :
    TauCeti.genus F L = 1 := by
  have hFL : TauCeti.IsFunctionField F L :=
    isFunctionField_of_aeval_ellipseCompletenessAffPoly hγ hc0 hcγ hx hgen hxy
  have hex : IsIntegrallyClosedIn F L :=
    isIntegrallyClosedIn_of_aeval_ellipseCompletenessAffPoly hγ hc0 hcγ hx hgen hxy
  let Ω := AlgebraicClosure L
  let K := algebraicClosure F Ω
  have _ : IsAlgClosed K := IsAlgClosure.isAlgClosed F
  let L' := TauCeti.constantCompositum L K Ω
  let _ : Algebra K L' := TauCeti.constantCompositumAlgebra L K Ω
  have _ : IsScalarTower K L' Ω := TauCeti.isScalarTower_constantCompositum L K Ω
  have _ : IsScalarTower F L L' := .of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower F K L' := TauCeti.isScalarTower_base_constantCompositum F L K Ω
  have htop : TauCeti.constantCompositum L K L' = ⊤ :=
    (TauCeti.constantCompositum_eq_top_iff L K Ω L').2 rfl
  have _ : Algebra.IsAlgebraic F K := inferInstance
  have _ : Algebra.IsSeparable F K := Algebra.IsAlgebraic.isSeparable_of_perfectField
  rw [← TauCeti.genus_eq_genus_of_constantCompositum_eq_top hFL hex htop]
  have hKchar : CharP K 2 := charP_of_injective_algebraMap (algebraMap F K).injective 2
  have hγ0 : γ ≠ 0 := gamma_ne_zero_of_irreducible hγ
  have hγK : algebraMap F K γ ≠ 0 := (_root_.map_ne_zero _).mpr hγ0
  have hcK : algebraMap F K c ≠ 0 := (_root_.map_ne_zero _).mpr hc0
  have hcγK : algebraMap F K c ≠ (algebraMap F K γ) ^ 3 := by
    intro h; apply hcγ; apply (algebraMap F K).injective; simpa using h
  set x' : L' := algebraMap L L' x; set y' : L' := algebraMap L L' y
  have hx' : Transcendental K x' := by
    have hxΩ : Transcendental K (algebraMap L Ω x) := hx.algebraMap_of_isAlgebraic
    refine (transcendental_algebraMap_iff (algebraMap L' Ω).injective).mp ?_
    change Transcendental K (algebraMap L' Ω (algebraMap L L' x))
    rw [← IsScalarTower.algebraMap_apply L L' Ω]; exact hxΩ
  have hgen' : K⟮x', y'⟯ = ⊤ := by
    have himg := TauCeti.adjoin_image_eq_top_of_constantCompositum_eq_top hgen htop
    simpa only [Set.image_insert_eq, Set.image_singleton] using himg
  have hxy' : MvPolynomial.aeval ![x', y']
      (ellipseCompletenessAffPoly (algebraMap F K γ) (algebraMap F K c)) = 0 := by
    have h1 := congrArg (algebraMap L L') hxy
    rw [map_zero] at h1; rw [aeval_ellipseCompletenessAffPoly] at h1 ⊢
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_mul, map_pow, map_one,
      ← IsScalarTower.algebraMap_apply F L L', IsScalarTower.algebraMap_apply F K L'] at h1 ⊢
    exact h1
  exact genus_eq_one_over_algClosed hγK hcK hcγK hx' hgen' hxy'

section
universe u

/-- Canonical existence of the function field of the curve `Γ_c` over `F` (realized as `AdjoinRoot`
over `RatFunc F` of the bivariate equation in `Y`). -/
theorem exists_functionField_ellipseCompletenessAffPoly
    {F : Type u} [Field F] [CharP F 2] {γ c : F}
    (hγ : Irreducible (X ^ 2 + C γ * X + 1 : F[X])) (hc0 : c ≠ 0) (hcγ : c ≠ γ ^ 3) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra F L) (x y : L),
      Transcendental F x ∧ F⟮x, y⟯ = ⊤ ∧
      MvPolynomial.aeval ![x, y] (ellipseCompletenessAffPoly γ c) = 0 ∧
      TauCeti.IsFunctionField F L ∧ IsIntegrallyClosedIn F L := by
  have habs := isAbsolutelyIrreducible_ellipseCompletenessAffPoly hγ hc0 hcγ
  have hirr_biv : Irreducible ((Bivariate.equivMvPolynomial F).symm
      (ellipseCompletenessAffPoly γ c)) :=
    (MulEquiv.irreducible_iff (Bivariate.equivMvPolynomial F).symm.toMulEquiv).mpr
      (MvPolynomial.irreducible_of_irreducible_map habs.1)
  have hdeg_pos :
      ((Bivariate.equivMvPolynomial F).symm (ellipseCompletenessAffPoly γ c)).natDegree ≠ 0 := by
    rw [biv_ellipseCompletenessAffPoly_eq]
    have hQ0 : (X ^ 2 + C γ * X + 1 : F[X]) ≠ 0 := hγ.ne_zero
    have hnd : (C (X ^ 2 + C γ * X + 1) * X ^ 2 +
        C (C γ * (X ^ 2 + C γ * X + 1) + C c) * X +
        C (X ^ 2 + C γ * X + 1 + C c * X) : F[X][X]).natDegree = 2 := by compute_degree!
    omega
  set q : (RatFunc F)[X] :=
    ((Bivariate.equivMvPolynomial F).symm (ellipseCompletenessAffPoly γ c)).map
      (algebraMap F[X] (RatFunc F))
  let _ : Fact (Irreducible q) :=
    ⟨((hirr_biv.isPrimitive hdeg_pos).irreducible_iff_irreducible_map_fraction_map
      (K := RatFunc F)).mp hirr_biv⟩
  let L := AdjoinRoot q
  set x : L := algebraMap (RatFunc F) L RatFunc.X; set y : L := AdjoinRoot.root q
  have hx : Transcendental F x :=
    (transcendental_algebraMap_iff (algebraMap (RatFunc F) L).injective).mpr
      RatFunc.transcendental_X
  have hxy : MvPolynomial.aeval ![x, y] (ellipseCompletenessAffPoly γ c) = 0 := by
    have hroot : aeval y q = 0 := by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
    have hroot' : aeval y (((Bivariate.equivMvPolynomial F).symm
        (ellipseCompletenessAffPoly γ c)).map (algebraMap F[X] (RatFunc F))) = 0 := hroot
    rw [Bivariate.aeval_map_eq_aeval_equivMvPolynomial, RatFunc.algebraMap_X,
      AlgEquiv.apply_symm_apply] at hroot'
    exact hroot'
  have hgen : F⟮x, y⟯ = ⊤ := by
    rw [eq_top_iff]; intro z _
    obtain ⟨p, hp⟩ := AdjoinRoot.mk_surjective (g := q) z
    have hmk : AdjoinRoot.mk q p = aeval y p := by rw [AdjoinRoot.aeval_eq]
    rw [← hp, hmk]
    have hRF : ∀ r : RatFunc F, algebraMap (RatFunc F) L r ∈ F⟮x, y⟯ := by
      intro r; rw [← RatFunc.num_div_denom r, map_div₀]
      have hpoly : ∀ f : F[X],
          algebraMap (RatFunc F) L (algebraMap F[X] (RatFunc F) f) ∈ F⟮x, y⟯ := fun f ↦ by
        rw [show algebraMap (RatFunc F) L (algebraMap F[X] (RatFunc F) f) = aeval x f by
          rw [aeval_algebraMap_apply, RatFunc.aeval_X_left_eq_algebraMap]]
        refine Polynomial.induction_on f
          (fun a ↦ by rw [aeval_C]; exact F⟮x, y⟯.algebraMap_mem a)
          (fun _ _ h₁ h₂ ↦ by rw [map_add]; exact add_mem h₁ h₂)
          (fun n a _ ↦ by
            rw [map_mul, map_pow, aeval_C, aeval_X]
            exact mul_mem (F⟮x, y⟯.algebraMap_mem a)
              (pow_mem (IntermediateField.subset_adjoin F {x, y} (by simp)) (n + 1)))
      exact div_mem (hpoly r.num) (hpoly r.denom)
    refine Polynomial.induction_on p
      (fun r ↦ by rw [aeval_C]; exact hRF r)
      (fun _ _ h₁ h₂ ↦ by rw [map_add]; exact add_mem h₁ h₂)
      (fun n r _ ↦ by
        rw [map_mul, map_pow, aeval_C, aeval_X]
        exact mul_mem (hRF r)
          (pow_mem (IntermediateField.subset_adjoin F {x, y} (by simp)) (n + 1)))
  exact ⟨L, inferInstance, inferInstance, x, y, hx, hgen, hxy,
    isFunctionField_of_aeval_ellipseCompletenessAffPoly hγ hc0 hcγ hx hgen hxy,
    isIntegrallyClosedIn_of_aeval_ellipseCompletenessAffPoly hγ hc0 hcγ hx hgen hxy⟩
end
end EllipseGenusOne

/-! ### Part 2(iv): Existence of an `F`-rational affine zero `(x, y)` with `x ≠ y` -/

section EllipseRationalPoint

open Polynomial

/-- Over a finite field `F` of characteristic `2`, for any `γ ∈ F` such that `X ^ 2 + γ X + 1` is
irreducible over `F` and any `c ∈ F` with `c ≠ 0` and `c ≠ γ ^ 3`, there exist `x, y ∈ F` with
`x ≠ y` satisfying `(x ^ 2 + γ * x + 1) * (y ^ 2 + γ * y + 1) + c * (x + y) = 0`. -/
theorem exists_ellipse_completeness_sol {F : Type*} [Field F] [Finite F] [CharP F 2]
    {γ c : F} (hγ : Irreducible (X ^ 2 + C γ * X + 1 : F[X])) (hc0 : c ≠ 0) (hcγ : c ≠ γ ^ 3) :
    ∃ x y : F, x ≠ y ∧ (x ^ 2 + γ * x + 1) * (y ^ 2 + γ * y + 1) + c * (x + y) = 0 := by
  classical
  obtain ⟨L, _, _, x, y, hx, hgen, hxy, hFL, hex⟩ :=
    exists_functionField_ellipseCompletenessAffPoly hγ hc0 hcγ
  have hg1 : TauCeti.genus F L = 1 :=
    genus_eq_one_of_aeval_ellipseCompletenessAffPoly hγ hc0 hcγ hx hgen hxy
  obtain ⟨D₁, hD₁⟩ := TauCeti.exists_degree_one_divisor hFL hex
  have hell : TauCeti.IsEllipticFunctionField F L := ⟨hg1, D₁, hD₁⟩
  obtain ⟨P, hPdeg⟩ := hell.exists_place_degree_eq_one hFL hex
  have hγ_deg : (X ^ 2 + C γ * X + 1 : F[X]).natDegree = 2 := by compute_degree!
  let _ : CharP L 2 := charP_of_injective_algebraMap (algebraMap F L).injective 2
  have hQ_ord : ∀ z : L,
      (z ∈ P.integers → P.ord (z ^ 2 + algebraMap F L γ * z + 1) = 0) ∧
      (z ∉ P.integers → P.ord (z ^ 2 + algebraMap F L γ * z + 1) = 2 * P.ord z) := by
    intro z; constructor
    · intro hz
      obtain ⟨a, ha⟩ := (P.degree_eq_one_iff_forall_exists_valuation_sub_lt_one.mp hPdeg) z hz
      set qz : P.integers := ⟨z, hz⟩ ^ 2 + algebraMap F P.integers γ * ⟨z, hz⟩ + 1
      have hqz_coe : (qz : L) = z ^ 2 + algebraMap F L γ * z + 1 := by simp [qz]
      have hres_ne : IsLocalRing.residue P.integers qz ≠ 0 := by
        intro hres0
        have hz_res : IsLocalRing.residue P.integers ⟨z, hz⟩ =
            algebraMap F P.ResidueField a := by
          rw [IsScalarTower.algebraMap_apply F P.integers P.ResidueField,
            IsLocalRing.ResidueField.algebraMap_eq, ← sub_eq_zero, ← map_sub,
            P.residue_eq_zero_iff_valuation_lt_one]; simpa using ha
        have ha_eval : a ^ 2 + γ * a + 1 = 0 := by
          apply (algebraMap F P.ResidueField).injective
          rw [map_zero, map_add, map_add, map_pow, map_mul, map_one, ← hz_res]
          have hres' : IsLocalRing.residue P.integers
              (⟨z, hz⟩ ^ 2 + algebraMap F P.integers γ * ⟨z, hz⟩ + 1) = 0 := hres0
          rw [map_add, map_add, map_pow, map_mul, map_one, ← IsLocalRing.ResidueField.algebraMap_eq,
            ← IsScalarTower.algebraMap_apply F P.integers P.ResidueField] at hres'; exact hres'
        have hdeg1 := degree_eq_one_of_irreducible_of_root hγ (by simpa [IsRoot.def] using ha_eval)
        rw [degree_eq_natDegree hγ.ne_zero, hγ_deg] at hdeg1; norm_num at hdeg1
      have hval_eq : P.valuation (qz : L) = 1 := le_antisymm (P.mem_integers_iff.mp qz.2)
        (not_lt.mp (by rwa [← P.residue_eq_zero_iff_valuation_lt_one]))
      have hqz_ne : (qz : L) ≠ 0 := fun h0 ↦ zero_ne_one (by rw [← hval_eq, h0, map_zero])
      rw [← hqz_coe, P.ord_eq_iff_valuation_eq_exp_neg hqz_ne]; simpa using hval_eq
    · intro hz_not
      have hz_neg : P.ord z < 0 := by rwa [P.mem_integers_iff_ord_nonneg, not_le] at hz_not
      have hz0 : z ≠ 0 := by rintro rfl; simp at hz_neg
      have hz2 : P.ord (z ^ 2) = 2 * P.ord z := by rw [P.ord_pow]; ring
      by_cases hgz1 : algebraMap F L γ * z + 1 = 0
      · rw [add_assoc, hgz1, add_zero, hz2]
      · have hgz1_ge : P.ord z ≤ P.ord (algebraMap F L γ * z + 1) := by
          refine le_trans ?_ (P.min_ord_le_ord_add hgz1); rw [le_min_iff]
          refine ⟨?_, by rw [P.ord_one]; omega⟩
          by_cases hγz : γ = 0
          · subst hγz; simp; omega
          · rw [P.ord_mul ((_root_.map_ne_zero _).mpr hγz) hz0, P.ord_algebraMap, zero_add]
        rw [add_assoc, P.ord_add_eq_min_of_ord_ne (pow_ne_zero 2 hz0) hgz1 (by omega),
          hz2, min_eq_left (by omega)]
  have heq_prod :
      (x ^ 2 + algebraMap F L γ * x + 1) * (y ^ 2 + algebraMap F L γ * y + 1) =
        algebraMap F L c * (x + y) := by
    have h1 := hxy; rw [aeval_ellipseCompletenessAffPoly] at h1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1
    exact char_two_add_eq_zero_iff.mp h1
  have hQ_ne_of : ∀ hxy_ne : x + y ≠ 0,
      (x ^ 2 + algebraMap F L γ * x + 1 ≠ 0) ∧
        (y ^ 2 + algebraMap F L γ * y + 1 ≠ 0) := fun hxy_ne ↦
    ⟨fun h0 ↦ mul_ne_zero ((_root_.map_ne_zero _).mpr hc0) hxy_ne
      (by rw [h0, zero_mul] at heq_prod; exact heq_prod.symm),
     fun h0 ↦ mul_ne_zero ((_root_.map_ne_zero _).mpr hc0) hxy_ne
      (by rw [h0, mul_zero] at heq_prod; exact heq_prod.symm)⟩
  have hx_int : x ∈ P.integers := by
    by_contra hx_not
    have hx_neg : P.ord x < 0 := by rwa [P.mem_integers_iff_ord_nonneg, not_le] at hx_not
    have hxy_ne : x + y ≠ 0 := fun h0 ↦ by
      have hQx0 : x ^ 2 + algebraMap F L γ * x + 1 = 0 := by
        rw [h0, mul_zero] at heq_prod
        rcases mul_eq_zero.mp heq_prod with hQx0 | hQy0
        · exact hQx0
        · have hy_eq : y = x := (char_two_add_eq_zero_iff.mp h0).symm; rwa [hy_eq] at hQy0
      have hord := (hQ_ord x).2 hx_not; rw [hQx0, P.ord_zero] at hord; omega
    obtain ⟨hQx_ne, hQy_ne⟩ := hQ_ne_of hxy_ne
    have hord_lhs : P.ord ((x ^ 2 + algebraMap F L γ * x + 1) *
        (y ^ 2 + algebraMap F L γ * y + 1)) =
        2 * P.ord x + P.ord (y ^ 2 + algebraMap F L γ * y + 1) := by
      rw [P.ord_mul hQx_ne hQy_ne, (hQ_ord x).2 hx_not]
    have hord_rhs : P.ord (algebraMap F L c * (x + y)) = P.ord (x + y) := by
      rw [P.ord_mul ((_root_.map_ne_zero _).mpr hc0) hxy_ne, P.ord_algebraMap, zero_add]
    have hord_eq : 2 * P.ord x + P.ord (y ^ 2 + algebraMap F L γ * y + 1) = P.ord (x + y) := by
      rw [← hord_lhs, heq_prod, hord_rhs]
    have hxy_ge : min (P.ord x) (P.ord y) ≤ P.ord (x + y) := P.min_ord_le_ord_add hxy_ne
    by_cases hy_int : y ∈ P.integers
    · have hy_nonneg : 0 ≤ P.ord y := P.mem_integers_iff_ord_nonneg.mp hy_int
      rw [(hQ_ord y).1 hy_int, add_zero] at hord_eq
      have hmin : min (P.ord x) (P.ord y) = P.ord x := min_eq_left (by omega); omega
    · have hy_neg : P.ord y < 0 := by rwa [P.mem_integers_iff_ord_nonneg, not_le] at hy_int
      rw [(hQ_ord y).2 hy_int] at hord_eq; omega
  have hy_int : y ∈ P.integers := by
    by_contra hy_not
    have hy_neg : P.ord y < 0 := by rwa [P.mem_integers_iff_ord_nonneg, not_le] at hy_not
    have hxy_ne : x + y ≠ 0 := fun h0 ↦
      hy_not ((char_two_add_eq_zero_iff.mp h0).symm ▸ hx_int)
    obtain ⟨hQx_ne, hQy_ne⟩ := hQ_ne_of hxy_ne
    have hord_lhs : P.ord ((x ^ 2 + algebraMap F L γ * x + 1) *
        (y ^ 2 + algebraMap F L γ * y + 1)) = 2 * P.ord y := by
      rw [P.ord_mul hQx_ne hQy_ne, (hQ_ord x).1 hx_int, (hQ_ord y).2 hy_not, zero_add]
    have hord_rhs : P.ord (algebraMap F L c * (x + y)) = P.ord (x + y) := by
      rw [P.ord_mul ((_root_.map_ne_zero _).mpr hc0) hxy_ne, P.ord_algebraMap, zero_add]
    have hx_nonneg : 0 ≤ P.ord x := P.mem_integers_iff_ord_nonneg.mp hx_int
    have hxy_ge : P.ord y ≤ P.ord (x + y) := by
      calc P.ord y = min (P.ord x) (P.ord y) := (min_eq_right (by omega)).symm
        _ ≤ P.ord (x + y) := P.min_ord_le_ord_add hxy_ne
    rw [heq_prod, hord_rhs] at hord_lhs; omega
  obtain ⟨x₀, hx₀⟩ := (P.degree_eq_one_iff_algebraMap_surjective.mp hPdeg)
    (IsLocalRing.residue P.integers ⟨x, hx_int⟩)
  obtain ⟨y₀, hy₀⟩ := (P.degree_eq_one_iff_algebraMap_surjective.mp hPdeg)
    (IsLocalRing.residue P.integers ⟨y, hy_int⟩)
  have hsol : (x₀ ^ 2 + γ * x₀ + 1) * (y₀ ^ 2 + γ * y₀ + 1) + c * (x₀ + y₀) = 0 := by
    apply (algebraMap F P.ResidueField).injective; rw [map_zero]
    have hint_eq : (⟨x, hx_int⟩ ^ 2 + algebraMap F P.integers γ * ⟨x, hx_int⟩ + 1) *
          (⟨y, hy_int⟩ ^ 2 + algebraMap F P.integers γ * ⟨y, hy_int⟩ + 1) +
          algebraMap F P.integers c * (⟨x, hx_int⟩ + ⟨y, hy_int⟩) = 0 := by
      apply Subtype.ext; have h1 := hxy; rw [aeval_ellipseCompletenessAffPoly] at h1; simpa using h1
    have hres := congrArg (IsLocalRing.residue P.integers) hint_eq
    simp only [map_zero, map_add, map_mul, map_pow, map_one, ← P.algebraMap_residueField, ← hx₀,
      ← hy₀] at hres ⊢; exact hres
  have hx₀_ne_y₀ : x₀ ≠ y₀ := by
    rintro rfl
    rw [char_two_add_self, mul_zero, add_zero, ← sq, sq_eq_zero_iff] at hsol
    have hdeg1 := degree_eq_one_of_irreducible_of_root hγ (by simpa [IsRoot.def] using hsol)
    rw [degree_eq_natDegree hγ.ne_zero, hγ_deg] at hdeg1; norm_num at hdeg1
  exact ⟨x₀, y₀, hx₀_ne_y₀, hsol⟩
end EllipseRationalPoint
end Papers.arxiv_2212_05887
