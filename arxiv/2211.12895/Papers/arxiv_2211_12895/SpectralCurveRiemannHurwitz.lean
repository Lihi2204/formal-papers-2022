module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksandr O. Smirnov, Aleksandra A.
   Caplieva, "The vector form of Kundu-Eckhaus equation and its simplest solutions",
   arXiv:2211.12895 (v2), https://arxiv.org/abs/2211.12895, DOI:
   https://doi.org/10.13108/2023-15-3-148. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.RatFunc.Defs
public import TauCeti.FieldTheory.FunctionField.Basic
public import Papers.arxiv_2211_12895.SpectralCurve
public import Papers.arxiv_2211_12895.SpectralCurveFunctionField
public import Papers.arxiv_2211_12895.SpectralCurveGenus
public import Papers.arxiv_2211_12895.SpectralCurveInfinity

import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.Ring
import TauCeti.FieldTheory.FunctionField.Different.Basic
import TauCeti.FieldTheory.FunctionField.Different.Divisor
import TauCeti.FieldTheory.FunctionField.Different.Hurwitz
import TauCeti.FieldTheory.FunctionField.Divisor.Basic
import TauCeti.FieldTheory.FunctionField.Divisor.Principal
import TauCeti.FieldTheory.FunctionField.Place.Basic
import TauCeti.FieldTheory.FunctionField.Place.Degree
import TauCeti.FieldTheory.FunctionField.Place.Extension.Basic
import TauCeti.FieldTheory.FunctionField.Place.Extension.Degree
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Basic

/-!
# Riemann–Hurwitz Genus Computation for the Trigonal Spectral Curve

Formalizes the Riemann–Hurwitz genus formula `g = 2n` for the trigonal spectral curve
`\mu^3 + \mathcal{A}(\lambda)\mu + \mathcal{B}(\lambda) = 0` of `arXiv:2211.12895v2` on the
canonical `TauCeti` algebraic function-field / divisor / different / Hurwitz library, under the
sharp mathematical hypotheses `n \ge 1`, irreducibility of the bivariate curve polynomial,
squarefreeness of the cubic discriminant `\Delta(\lambda)`, and non-degeneracy
`(c_{n+1} - c_{n+2})^2 + 4 c_{n+3} c_{n+4} \neq 0`, proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2211.12895».monodromyCurve_genus_eq`: computes `TauCeti.genus ℂ F = 2 * n` for
  any function field `F` generated over `RatFunc ℂ` by a root of `spectralCurveMvPoly` via
  `TauCeti.hurwitz_genus_formula_ratFunc`.
* `Papers.«arxiv-2211.12895».exists_functionField_monodromyCurve_genus_eq`: constructs such a
  function field `F` via `AdjoinRoot` and proves `TauCeti.genus ℂ F = 2 * n`.

## Source correspondence

* `manres.tex` (`arXiv:2211.12895v2`), Discussions & conclusions
  (`\label{eq.curve.mu}`–`\label{eq.disc}`, lines 1062–1081): `monodromyCurve_genus_eq`,
  `exists_functionField_monodromyCurve_genus_eq`.
-/

public section

namespace Papers.arxiv_2211_12895

open Complex Matrix Polynomial
open TauCeti.AlgebraicGeometry (WeilDivisor)
open scoped IntermediateField

private lemma ord_eq_zero_of_valuation_eq_one {k F : Type*} [Field k] [Field F] [Algebra k F]
    (P : TauCeti.Place k F) {f : F} (hf : f ≠ 0) (hv : P.valuation f = 1) : P.ord f = 0 :=
  (P.ord_eq_iff_valuation_eq_exp_neg hf).mpr (by simpa using hv)

private lemma aeval_ratFunc_X_eq_algebraMap {F : Type*} [Field F] [Algebra ℂ F]
    [Algebra (RatFunc ℂ) F] [IsScalarTower ℂ (RatFunc ℂ) F] (p : ℂ[X]) :
    Polynomial.aeval (algebraMap (RatFunc ℂ) F RatFunc.X) p =
      algebraMap (RatFunc ℂ) F (algebraMap ℂ[X] (RatFunc ℂ) p) := by
  let φ₁ : ℂ[X] →ₐ[ℂ] F := Polynomial.aeval (algebraMap (RatFunc ℂ) F RatFunc.X)
  let φ₂ : ℂ[X] →ₐ[ℂ] F :=
    (IsScalarTower.toAlgHom ℂ (RatFunc ℂ) F).comp (IsScalarTower.toAlgHom ℂ ℂ[X] (RatFunc ℂ))
  have h : φ₁ = φ₂ := Polynomial.algHom_ext <| by
    simp [φ₁, φ₂, RatFunc.algebraMap_X]
  exact congrArg (fun f ↦ f p) h

private lemma residue_algebraMap_ratFunc_eq {F : Type*} [Field F] [Algebra ℂ F]
    [Algebra (RatFunc ℂ) F] [IsScalarTower ℂ (RatFunc ℂ) F] [FiniteDimensional (RatFunc ℂ) F]
    {P' : TauCeti.Place ℂ F} (hP' : P'.restrict ℂ (RatFunc ℂ) = TauCeti.Place.infty ℂ)
    {b : RatFunc ℂ} {a : ℂ}
    (hb : (TauCeti.Place.infty ℂ).valuation (b - algebraMap ℂ (RatFunc ℂ) a) < 1)
    (hb_int : algebraMap (RatFunc ℂ) F b ∈ P'.integers) :
    IsLocalRing.residue P'.integers ⟨algebraMap (RatFunc ℂ) F b, hb_int⟩ =
      algebraMap ℂ P'.ResidueField a := by
  let d : RatFunc ℂ := b - algebraMap ℂ (RatFunc ℂ) a
  have hd_val : P'.valuation (algebraMap (RatFunc ℂ) F d) < 1 := by
    rw [TauCeti.Place.valuation_algebraMap_restrict ℂ (RatFunc ℂ) P' d, hP']
    exact pow_lt_one₀ zero_le hb (TauCeti.Place.ramificationIdx_pos _ _).ne'
  have hd_int : algebraMap (RatFunc ℂ) F d ∈ P'.integers :=
    P'.mem_integers_iff.mpr hd_val.le
  have hd_res : IsLocalRing.residue P'.integers ⟨algebraMap (RatFunc ℂ) F d, hd_int⟩ = 0 :=
    (TauCeti.Place.residue_eq_zero_iff_valuation_lt_one P').mpr hd_val
  have heq : (⟨algebraMap (RatFunc ℂ) F b, hb_int⟩ : P'.integers) =
      ⟨algebraMap (RatFunc ℂ) F d, hd_int⟩ + algebraMap ℂ P'.integers a := by
    have hca : algebraMap ℂ F a = algebraMap (RatFunc ℂ) F (algebraMap ℂ (RatFunc ℂ) a) :=
      IsScalarTower.algebraMap_apply ℂ (RatFunc ℂ) F a
    ext
    change algebraMap (RatFunc ℂ) F b =
      algebraMap (RatFunc ℂ) F d + ((algebraMap ℂ P'.integers a : P'.integers) : F)
    rw [TauCeti.Place.coe_algebraMap_constants, hca]
    dsimp only [d]; rw [map_sub]; ring
  rw [heq, map_add, hd_res, zero_add, TauCeti.Place.algebraMap_residueField]

private lemma ord_deriv_at_infty_pos {F : Type*} [Field F] [Algebra ℂ F]
    [Algebra (RatFunc ℂ) F] [IsScalarTower ℂ (RatFunc ℂ) F] [FiniteDimensional (RatFunc ℂ) F]
    {n : ℕ} {A shift a2 a1 a0 : ℂ[X]} {c₀ : ℂ}
    {μ : F}
    (ha2_def : a2 = 3 * shift) (ha1_def : a1 = 3 * shift ^ 2 + A)
    (hy'_eq :
      let x := algebraMap (RatFunc ℂ) F RatFunc.X
      let y' := μ - Polynomial.aeval x shift
      y' ^ 3 + Polynomial.aeval x a2 * y' ^ 2 +
        Polynomial.aeval x a1 * y' + Polynomial.aeval x a0 = 0)
    (hb2_val : (TauCeti.Place.infty ℂ).valuation
        (algebraMap ℂ[X] (RatFunc ℂ) a2 / RatFunc.X ^ (n + 1) -
          algebraMap ℂ (RatFunc ℂ) 1) < 1)
    (hb1_int : algebraMap ℂ[X] (RatFunc ℂ) a1 / RatFunc.X ^ (n + 1) ∈
      (TauCeti.Place.infty ℂ).integers)
    (hb0_int : algebraMap ℂ[X] (RatFunc ℂ) a0 / RatFunc.X ^ (n + 1) ∈
      (TauCeti.Place.infty ℂ).integers)
    {P' : TauCeti.Place ℂ F} (hP'_infty : P'.restrict ℂ (RatFunc ℂ) = TauCeti.Place.infty ℂ)
    (he1 : TauCeti.Place.ramificationIdx (RatFunc ℂ) P' = 1)
    (hy'_ne :
      let x := algebraMap (RatFunc ℂ) F RatFunc.X
      let y' := μ - Polynomial.aeval x shift
      y' - algebraMap ℂ F c₀ ≠ 0)
    (hord_w :
      let x := algebraMap (RatFunc ℂ) F RatFunc.X
      let y' := μ - Polynomial.aeval x shift
      P'.ord (y' - algebraMap ℂ F c₀)⁻¹ = (n : ℤ) + 1) :
    let x := algebraMap (RatFunc ℂ) F RatFunc.X
    P'.ord (3 * μ ^ 2 + Polynomial.aeval x A) = -(2 * (n : ℤ) + 2) := by
  let x : F := algebraMap (RatFunc ℂ) F RatFunc.X
  let y' : F := μ - Polynomial.aeval x shift
  let w : F := (y' - algebraMap ℂ F c₀)⁻¹
  let b2_rat : RatFunc ℂ := algebraMap ℂ[X] (RatFunc ℂ) a2 / RatFunc.X ^ (n + 1)
  let b1_rat : RatFunc ℂ := algebraMap ℂ[X] (RatFunc ℂ) a1 / RatFunc.X ^ (n + 1)
  let b0_rat : RatFunc ℂ := algebraMap ℂ[X] (RatFunc ℂ) a0 / RatFunc.X ^ (n + 1)
  have hx0 : x ≠ 0 := by simp [x, RatFunc.X_ne_zero]
  have hw0 : w ≠ 0 := inv_ne_zero hy'_ne
  have hord_x : P'.ord x = -1 := by
    rw [show x = algebraMap (RatFunc ℂ) F RatFunc.X from rfl,
      TauCeti.Place.ord_algebraMap_restrict ℂ (RatFunc ℂ) P' RatFunc.X, hP'_infty,
      he1, Nat.cast_one, one_mul, TauCeti.Place.ord_infty, RatFunc.intDegree_X]
  have hord_y' : P'.ord y' = -((n : ℤ) + 1) := by
    have hy'_rew : y' = w⁻¹ + algebraMap ℂ F c₀ := by dsimp only [w]; rw [inv_inv]; ring
    have hw_inv_ne : w⁻¹ ≠ 0 := inv_ne_zero hw0
    by_cases hc0_0 : algebraMap ℂ F c₀ = 0
    · rw [hy'_rew, hc0_0, add_zero, P'.ord_inv, hord_w]
    · have hne : P'.ord w⁻¹ ≠ P'.ord (algebraMap ℂ F c₀) := by
        rw [P'.ord_inv, hord_w, TauCeti.Place.ord_algebraMap]; omega
      rw [hy'_rew, P'.ord_add_eq_min_of_ord_ne hw_inv_ne hc0_0 hne, P'.ord_inv, hord_w,
        TauCeti.Place.ord_algebraMap]
      exact min_eq_left (by omega)
  have hy'0 : y' ≠ 0 := fun h0 ↦ by simp [h0] at hord_y'; omega
  have ha_mul_eq : ∀ q : ℂ[X],
      Polynomial.aeval x q = x ^ (n + 1) *
        algebraMap (RatFunc ℂ) F (algebraMap ℂ[X] (RatFunc ℂ) q / RatFunc.X ^ (n + 1)) :=
    fun q ↦ by
      rw [aeval_ratFunc_X_eq_algebraMap, map_div₀, map_pow]
      change _ = x ^ (n + 1) * (_ / x ^ (n + 1))
      field_simp [hx0]
  have ha2_ord : P'.ord (Polynomial.aeval x a2) = -((n : ℤ) + 1) := by
    have hb2_ne : b2_rat ≠ 0 := fun h0 ↦ by
      have hlt : (TauCeti.Place.infty ℂ).valuation (b2_rat - algebraMap ℂ (RatFunc ℂ) 1) <
          (TauCeti.Place.infty ℂ).valuation (algebraMap ℂ (RatFunc ℂ) 1) := by
        simpa [map_one] using hb2_val
      have hval := Valuation.map_add_eq_of_lt_right _ hlt
      simp only [sub_add_cancel, map_one] at hval
      simp [h0] at hval
    have hb2_u : P'.ord (algebraMap (RatFunc ℂ) F b2_rat) = 0 := by
      have hlt : (TauCeti.Place.infty ℂ).valuation (b2_rat - algebraMap ℂ (RatFunc ℂ) 1) <
          (TauCeti.Place.infty ℂ).valuation (algebraMap ℂ (RatFunc ℂ) 1) := by
        simpa [map_one] using hb2_val
      have hval := Valuation.map_add_eq_of_lt_right _ hlt
      simp only [sub_add_cancel, map_one] at hval
      have hord0 : (TauCeti.Place.infty ℂ).ord b2_rat = 0 :=
        ord_eq_zero_of_valuation_eq_one (TauCeti.Place.infty ℂ) hb2_ne hval
      rw [TauCeti.Place.ord_algebraMap_restrict ℂ (RatFunc ℂ) P' b2_rat,
        hP'_infty, he1, Nat.cast_one, one_mul, hord0]
    have ha2_eq : Polynomial.aeval x a2 = x ^ (n + 1) * algebraMap (RatFunc ℂ) F b2_rat :=
      ha_mul_eq a2
    rw [ha2_eq, P'.ord_mul (pow_ne_zero _ hx0)
        ((map_ne_zero (algebraMap (RatFunc ℂ) F)).mpr hb2_ne),
      P'.ord_pow, hord_x, hb2_u]
    push_cast; ring
  have ha1_ge : -((n : ℤ) + 1) ≤ P'.ord (Polynomial.aeval x a1) := by
    by_cases ha1_0 : Polynomial.aeval x a1 = 0
    · rw [ha1_0, P'.ord_zero]; omega
    · have ha1_eq : Polynomial.aeval x a1 = x ^ (n + 1) * algebraMap (RatFunc ℂ) F b1_rat :=
        ha_mul_eq a1
      have hb1_ne : algebraMap (RatFunc ℂ) F b1_rat ≠ 0 :=
        fun h0 ↦ ha1_0 (by rw [ha1_eq, h0, mul_zero])
      have hb1_ge : 0 ≤ P'.ord (algebraMap (RatFunc ℂ) F b1_rat) :=
        P'.mem_integers_iff_ord_nonneg.mp
          ((TauCeti.Place.mem_integers_restrict_iff ℂ (RatFunc ℂ) P' b1_rat).mp
            (hP'_infty.symm ▸ hb1_int))
      rw [ha1_eq, P'.ord_mul (pow_ne_zero _ hx0) hb1_ne, P'.ord_pow, hord_x]
      omega
  have ha0_ge : -((n : ℤ) + 1) ≤ P'.ord (Polynomial.aeval x a0) := by
    by_cases ha0_0 : Polynomial.aeval x a0 = 0
    · rw [ha0_0, P'.ord_zero]; omega
    · have ha0_eq : Polynomial.aeval x a0 = x ^ (n + 1) * algebraMap (RatFunc ℂ) F b0_rat :=
        ha_mul_eq a0
      have hb0_ne : algebraMap (RatFunc ℂ) F b0_rat ≠ 0 :=
        fun h0 ↦ ha0_0 (by rw [ha0_eq, h0, mul_zero])
      have hb0_ge : 0 ≤ P'.ord (algebraMap (RatFunc ℂ) F b0_rat) :=
        P'.mem_integers_iff_ord_nonneg.mp
          ((TauCeti.Place.mem_integers_restrict_iff ℂ (RatFunc ℂ) P' b0_rat).mp
            (hP'_infty.symm ▸ hb0_int))
      rw [ha0_eq, P'.ord_mul (pow_ne_zero _ hx0) hb0_ne, P'.ord_pow, hord_x]
      omega
  have hsum_nonneg : 0 ≤ P'.ord (y' + Polynomial.aeval x a2) := by
    have hid : y' + Polynomial.aeval x a2 =
        -(Polynomial.aeval x a1 * y' + Polynomial.aeval x a0) / y' ^ 2 := by
      field_simp [hy'0]; linear_combination hy'_eq
    by_cases hnum0 : Polynomial.aeval x a1 * y' + Polynomial.aeval x a0 = 0
    · rw [hid, hnum0, neg_zero, zero_div, P'.ord_zero]
    · have hnum_ge : -(2 * (n : ℤ) + 2) ≤
          P'.ord (-(Polynomial.aeval x a1 * y' + Polynomial.aeval x a0)) := by
        rw [P'.ord_neg]
        refine le_trans ?_ (P'.min_ord_le_ord_add hnum0)
        refine le_min ?_ (by omega)
        by_cases ha1_0 : Polynomial.aeval x a1 = 0
        · rw [ha1_0, zero_mul, P'.ord_zero]; omega
        · rw [P'.ord_mul ha1_0 hy'0, hord_y']; omega
      rw [hid, P'.ord_div (neg_ne_zero.mpr hnum0) (pow_ne_zero 2 hy'0), P'.ord_pow, hord_y']
      omega
  have hlin_ord : P'.ord (3 * y' + 2 * Polynomial.aeval x a2) = -((n : ℤ) + 1) := by
    have heq : 3 * y' + 2 * Polynomial.aeval x a2 = y' + 2 * (y' + Polynomial.aeval x a2) := by
      ring
    by_cases ht : 2 * (y' + Polynomial.aeval x a2) = 0
    · rw [heq, ht, add_zero, hord_y']
    · have h2_eq : (2 : F) = algebraMap ℂ F 2 := (map_ofNat (algebraMap ℂ F) 2).symm
      have h2ne : (2 : F) ≠ 0 := by
        rw [h2_eq]
        exact (map_ne_zero (algebraMap ℂ F)).mpr (by norm_num)
      have h2 : 0 ≤ P'.ord (2 * (y' + Polynomial.aeval x a2)) := by
        rw [P'.ord_mul h2ne (fun h ↦ ht (by simp [h]))]
        have h2o : P'.ord (2 : F) = 0 := by rw [h2_eq, TauCeti.Place.ord_algebraMap]
        rw [h2o, zero_add]; exact hsum_nonneg
      rw [heq, P'.ord_add_eq_min_of_ord_ne hy'0 ht (by omega), hord_y']
      exact min_eq_left (by omega)
  have hrew : 3 * μ ^ 2 + Polynomial.aeval x A =
      y' * (3 * y' + 2 * Polynomial.aeval x a2) + Polynomial.aeval x a1 := by
    dsimp only [y']; rw [ha2_def, ha1_def]; simp only [map_add, map_mul, map_pow, map_ofNat]; ring
  have h1_ne : y' * (3 * y' + 2 * Polynomial.aeval x a2) ≠ 0 :=
    mul_ne_zero hy'0 (fun h0 ↦ by simp [h0] at hlin_ord; omega)
  have h1_ord : P'.ord (y' * (3 * y' + 2 * Polynomial.aeval x a2)) = -(2 * (n : ℤ) + 2) := by
    rw [P'.ord_mul hy'0 (fun h0 ↦ by simp [h0] at hlin_ord; omega), hord_y', hlin_ord]; ring
  change P'.ord (3 * μ ^ 2 + Polynomial.aeval x A) = -(2 * (n : ℤ) + 2)
  rw [hrew]
  by_cases ha1_0 : Polynomial.aeval x a1 = 0
  · rw [ha1_0, add_zero, h1_ord]
  · rw [P'.ord_add_eq_min_of_ord_ne h1_ne ha1_0 (by omega), h1_ord]
    exact min_eq_left (by omega)

private lemma ord_deriv_at_infty_zero {F : Type*} [Field F] [Algebra ℂ F]
    [Algebra (RatFunc ℂ) F] [IsScalarTower ℂ (RatFunc ℂ) F] [FiniteDimensional (RatFunc ℂ) F]
    {n : ℕ} {A shift a2 a1 a0 : ℂ[X]} {s_val d_val c₀ : ℂ}
    {μ : F}
    (ha2_def : a2 = 3 * shift) (ha1_def : a1 = 3 * shift ^ 2 + A)
    (hs24 : s_val ^ 2 - 4 * d_val ≠ 0)
    (hy'_eq :
      let x := algebraMap (RatFunc ℂ) F RatFunc.X
      let y' := μ - Polynomial.aeval x shift
      y' ^ 3 + Polynomial.aeval x a2 * y' ^ 2 +
        Polynomial.aeval x a1 * y' + Polynomial.aeval x a0 = 0)
    (hb2_val : (TauCeti.Place.infty ℂ).valuation
        (algebraMap ℂ[X] (RatFunc ℂ) a2 / RatFunc.X ^ (n + 1) -
          algebraMap ℂ (RatFunc ℂ) 1) < 1 ∧
      algebraMap ℂ[X] (RatFunc ℂ) a2 / RatFunc.X ^ (n + 1) ∈ (TauCeti.Place.infty ℂ).integers)
    (hb1_val : (TauCeti.Place.infty ℂ).valuation
        (algebraMap ℂ[X] (RatFunc ℂ) a1 / RatFunc.X ^ (n + 1) -
          algebraMap ℂ (RatFunc ℂ) (-s_val)) < 1 ∧
      algebraMap ℂ[X] (RatFunc ℂ) a1 / RatFunc.X ^ (n + 1) ∈ (TauCeti.Place.infty ℂ).integers)
    (hb0_val : (TauCeti.Place.infty ℂ).valuation
        (algebraMap ℂ[X] (RatFunc ℂ) a0 / RatFunc.X ^ (n + 1) -
          algebraMap ℂ (RatFunc ℂ) d_val) < 1 ∧
      algebraMap ℂ[X] (RatFunc ℂ) a0 / RatFunc.X ^ (n + 1) ∈ (TauCeti.Place.infty ℂ).integers)
    (hz_val : (TauCeti.Place.infty ℂ).valuation (RatFunc.X : RatFunc ℂ)⁻¹ < 1 ∧
      (RatFunc.X : RatFunc ℂ)⁻¹ ∈ (TauCeti.Place.infty ℂ).integers)
    {P' : TauCeti.Place ℂ F} (hP'_infty : P'.restrict ℂ (RatFunc ℂ) = TauCeti.Place.infty ℂ)
    (he1 : TauCeti.Place.ramificationIdx (RatFunc ℂ) P' = 1)
    (hw_ord0 :
      let x := algebraMap (RatFunc ℂ) F RatFunc.X
      let y' := μ - Polynomial.aeval x shift
      P'.ord (y' - algebraMap ℂ F c₀)⁻¹ = 0) :
    let x := algebraMap (RatFunc ℂ) F RatFunc.X
    P'.ord (3 * μ ^ 2 + Polynomial.aeval x A) = -((n : ℤ) + 1) := by
  let x : F := algebraMap (RatFunc ℂ) F RatFunc.X
  let y' : F := μ - Polynomial.aeval x shift
  let w : F := (y' - algebraMap ℂ F c₀)⁻¹
  let z_rat : RatFunc ℂ := (RatFunc.X : RatFunc ℂ)⁻¹
  let b2_rat : RatFunc ℂ := algebraMap ℂ[X] (RatFunc ℂ) a2 / RatFunc.X ^ (n + 1)
  let b1_rat : RatFunc ℂ := algebraMap ℂ[X] (RatFunc ℂ) a1 / RatFunc.X ^ (n + 1)
  let b0_rat : RatFunc ℂ := algebraMap ℂ[X] (RatFunc ℂ) a0 / RatFunc.X ^ (n + 1)
  have hx0 : x ≠ 0 := by simp [x, RatFunc.X_ne_zero]
  have hw_inv_int : w⁻¹ ∈ P'.integers := by
    rw [P'.mem_integers_iff_ord_nonneg, P'.ord_inv, hw_ord0, neg_zero]
  have hy'_int : y' ∈ P'.integers := by
    have heq : y' = w⁻¹ + algebraMap ℂ F c₀ := by dsimp only [w]; rw [inv_inv]; ring
    rw [heq]; exact Subring.add_mem _ hw_inv_int (P'.algebraMap_mem_integers c₀)
  have hR : ∀ r : RatFunc ℂ, r ∈ (TauCeti.Place.infty ℂ).integers →
      algebraMap (RatFunc ℂ) F r ∈ P'.integers := fun r hr ↦
    (TauCeti.Place.mem_integers_restrict_iff ℂ (RatFunc ℂ) P' r).mp (hP'_infty.symm ▸ hr)
  have hz_int' : algebraMap (RatFunc ℂ) F z_rat ∈ P'.integers := hR z_rat hz_val.2
  have hb2_int' : algebraMap (RatFunc ℂ) F b2_rat ∈ P'.integers := hR b2_rat hb2_val.2
  have hb1_int' : algebraMap (RatFunc ℂ) F b1_rat ∈ P'.integers := hR b1_rat hb1_val.2
  have hb0_int' : algebraMap (RatFunc ℂ) F b0_rat ∈ P'.integers := hR b0_rat hb0_val.2
  let W : F := algebraMap (RatFunc ℂ) F z_rat ^ (n + 1) * (3 * y' ^ 2) +
    (2 * algebraMap (RatFunc ℂ) F b2_rat * y' + algebraMap (RatFunc ℂ) F b1_rat)
  have hW_int : W ∈ P'.integers :=
    Subring.add_mem _ (Subring.mul_mem _ (pow_mem hz_int' _)
      (Subring.mul_mem _ (ofNat_mem _ 3) (pow_mem hy'_int _)))
      (Subring.add_mem _ (Subring.mul_mem _ (Subring.mul_mem _ (ofNat_mem _ 2) hb2_int')
        hy'_int) hb1_int')
  have hW_unit : P'.valuation W = 1 := by
    by_contra hne
    have hlt : P'.valuation W < 1 := lt_of_le_of_ne (P'.mem_integers_iff.mp hW_int) hne
    let R := P'.ResidueField
    let res := IsLocalRing.residue P'.integers
    have hres_W : res ⟨W, hW_int⟩ = 0 :=
      (TauCeti.Place.residue_eq_zero_iff_valuation_lt_one P').mpr hlt
    have hres_z : res ⟨algebraMap (RatFunc ℂ) F z_rat, hz_int'⟩ = 0 := by
      refine (TauCeti.Place.residue_eq_zero_iff_valuation_lt_one P').mpr ?_
      rw [TauCeti.Place.valuation_algebraMap_restrict ℂ (RatFunc ℂ) P', hP'_infty]
      exact pow_lt_one₀ zero_le hz_val.1 (TauCeti.Place.ramificationIdx_pos _ _).ne'
    have hres_b2 : res ⟨algebraMap (RatFunc ℂ) F b2_rat, hb2_int'⟩ = algebraMap ℂ R 1 :=
      residue_algebraMap_ratFunc_eq hP'_infty hb2_val.1 hb2_int'
    have hres_b1 : res ⟨algebraMap (RatFunc ℂ) F b1_rat, hb1_int'⟩ = algebraMap ℂ R (-s_val) :=
      residue_algebraMap_ratFunc_eq hP'_infty hb1_val.1 hb1_int'
    have hres_b0 : res ⟨algebraMap (RatFunc ℂ) F b0_rat, hb0_int'⟩ = algebraMap ℂ R d_val :=
      residue_algebraMap_ratFunc_eq hP'_infty hb0_val.1 hb0_int'
    let ybar : R := res ⟨y', hy'_int⟩
    have hcub_int :
        ⟨algebraMap (RatFunc ℂ) F z_rat, hz_int'⟩ ^ (n + 1) * (⟨y', hy'_int⟩ : P'.integers) ^ 3 +
          ⟨algebraMap (RatFunc ℂ) F b2_rat, hb2_int'⟩ * (⟨y', hy'_int⟩ : P'.integers) ^ 2 +
          ⟨algebraMap (RatFunc ℂ) F b1_rat, hb1_int'⟩ * ⟨y', hy'_int⟩ +
          ⟨algebraMap (RatFunc ℂ) F b0_rat, hb0_int'⟩ = 0 := by
      ext
      have hmul : algebraMap (RatFunc ℂ) F z_rat ^ (n + 1) * y' ^ 3 +
          algebraMap (RatFunc ℂ) F b2_rat * y' ^ 2 +
          algebraMap (RatFunc ℂ) F b1_rat * y' + algebraMap (RatFunc ℂ) F b0_rat =
          x⁻¹ ^ (n + 1) * (y' ^ 3 + Polynomial.aeval x a2 * y' ^ 2 +
            Polynomial.aeval x a1 * y' + Polynomial.aeval x a0) := by
        simp only [z_rat, b2_rat, b1_rat, b0_rat, map_inv₀, map_div₀, map_pow,
          aeval_ratFunc_X_eq_algebraMap, x, inv_pow]
        field_simp [hx0]
      push_cast; rw [hmul, hy'_eq, mul_zero]
    have hquad : ybar ^ 2 - algebraMap ℂ R s_val * ybar + algebraMap ℂ R d_val = 0 := by
      have h0 := congrArg res hcub_int
      simp only [map_add, map_mul, map_pow, map_zero, hres_z, zero_pow (by omega : n + 1 ≠ 0),
        zero_mul, zero_add, hres_b2, map_one, one_mul, hres_b1, map_neg, hres_b0] at h0
      linear_combination h0
    have hlin : 2 * ybar - algebraMap ℂ R s_val = 0 := by
      have hW_id : (⟨W, hW_int⟩ : P'.integers) =
          ⟨algebraMap (RatFunc ℂ) F z_rat, hz_int'⟩ ^ (n + 1) * (3 * ⟨y', hy'_int⟩ ^ 2) +
            (2 * ⟨algebraMap (RatFunc ℂ) F b2_rat, hb2_int'⟩ * ⟨y', hy'_int⟩ +
              ⟨algebraMap (RatFunc ℂ) F b1_rat, hb1_int'⟩) := by
        ext; rfl
      simp only [hW_id, map_add, map_mul, map_pow, map_ofNat, hres_z,
        zero_pow (by omega : n + 1 ≠ 0), zero_mul, zero_add, hres_b2, map_one, mul_one,
        hres_b1, map_neg] at hres_W
      linear_combination hres_W
    have hsd0 : algebraMap ℂ R (s_val ^ 2 - 4 * d_val) = 0 := by
      simp only [map_sub, map_pow, map_mul, map_ofNat]
      linear_combination (2 * ybar - algebraMap ℂ R s_val) * hlin - 4 * hquad
    exact hs24 ((algebraMap ℂ R).injective (by simpa using hsd0))
  have hW_ne : W ≠ 0 := fun h0 ↦ by simp [h0] at hW_unit
  have hW_ord : P'.ord W = 0 := ord_eq_zero_of_valuation_eq_one P' hW_ne hW_unit
  have hrew : 3 * μ ^ 2 + Polynomial.aeval x A = x ^ (n + 1) * W := by
    have h1 : 3 * μ ^ 2 + Polynomial.aeval x A =
        3 * y' ^ 2 + 2 * Polynomial.aeval x a2 * y' + Polynomial.aeval x a1 := by
      dsimp only [y']; rw [ha2_def, ha1_def]; simp only [map_add, map_mul, map_pow, map_ofNat]; ring
    rw [h1, aeval_ratFunc_X_eq_algebraMap a2, aeval_ratFunc_X_eq_algebraMap a1]
    dsimp only [W, z_rat, b2_rat, b1_rat]
    simp only [map_inv₀, map_div₀, map_pow, inv_pow]
    rw [show algebraMap (RatFunc ℂ) F RatFunc.X = x from rfl]
    field_simp [hx0]; ring
  have hord_x : P'.ord x = -1 := by
    rw [show x = algebraMap (RatFunc ℂ) F RatFunc.X from rfl,
      TauCeti.Place.ord_algebraMap_restrict ℂ (RatFunc ℂ) P' RatFunc.X, hP'_infty,
      he1, Nat.cast_one, one_mul, TauCeti.Place.ord_infty, RatFunc.intDegree_X]
  change P'.ord (3 * μ ^ 2 + Polynomial.aeval x A) = -((n : ℤ) + 1)
  rw [hrew, P'.ord_mul (pow_ne_zero _ hx0) hW_ne, P'.ord_pow, hord_x, hW_ord]
  push_cast; ring

/-- For `n \ge 1`, if the trigonal spectral polynomial `spectralCurveMvPoly` is irreducible, its
cubic discriminant `monodromyDisc` is squarefree, and
`(c_{n+1} - c_{n+2})^2 + 4 c_{n+3} c_{n+4} \neq 0`, then any function field `F` generated over
`RatFunc ℂ` by a root `\mu` of the spectral curve has genus `2n`. -/
theorem monodromyCurve_genus_eq (p q : ℝ → Fin 2 → ℂ) (r : ℝ → ℂ) {n : ℕ} (hn : n ≥ 1)
    (c : ℕ → ℂ) (t : ℝ) (hsq : Squarefree (monodromyDisc p q r n c t))
    (hnd : (c (n + 1) - c (n + 2)) ^ 2 + 4 * c (n + 3) * c (n + 4) ≠ 0)
    {F : Type*} [Field F] [Algebra ℂ F] [Algebra (RatFunc ℂ) F] [IsScalarTower ℂ (RatFunc ℂ) F]
    (hirr : Irreducible (spectralCurveMvPoly p q r n c t)) {μ : F}
    (hgen : IntermediateField.adjoin (RatFunc ℂ) {μ} = ⊤)
    (hμ : μ ^ 3 +
      Polynomial.aeval (algebraMap (RatFunc ℂ) F RatFunc.X)
        (monodromyCurveA p q (canonicalH p q r) (canonicalG p q r) (canonicalF p q r) n c t) * μ +
      Polynomial.aeval (algebraMap (RatFunc ℂ) F RatFunc.X)
        (monodromyCurveB p q (canonicalH p q r) (canonicalG p q r) (canonicalF p q r) n c t) = 0) :
    TauCeti.genus ℂ F = 2 * n := by
  classical
  let A := monodromyCurveA p q (canonicalH p q r) (canonicalG p q r) (canonicalF p q r) n c t
  let B := monodromyCurveB p q (canonicalH p q r) (canonicalG p q r) (canonicalF p q r) n c t
  let x : F := algebraMap (RatFunc ℂ) F RatFunc.X
  have hfin : Module.finrank (RatFunc ℂ) F = 3 :=
    monodromyCurve_finrank_eq_three p q r n c t hirr hgen hμ
  have : FiniteDimensional (RatFunc ℂ) F :=
    Module.finite_of_finrank_pos (by rw [hfin]; decide)
  obtain ⟨_, hF, hex, hdeg_place, hp1_ne, hdiff_fin⟩ :=
    monodromyCurve_finrank_and_finite_different p q r n c t hsq hirr hgen hμ
  obtain ⟨c₀, hq₀⟩ := monodromyCurve_infty_shift_exists (n := n) c
  obtain ⟨hy'_ne, h_above_infty, hs_infty⟩ :=
    monodromyCurve_places_above_infty p q r hn c t hnd hirr hgen hμ c₀ hq₀
  let shift : ℂ[X] := Polynomial.C (1 / 3 : ℂ) * monodromyLeadingPoly n c
  let a2 : ℂ[X] := 3 * shift
  let a1 : ℂ[X] := 3 * shift ^ 2 + A
  let a0 : ℂ[X] := shift ^ 3 + A * shift + B
  let s_val : ℂ := c (n + 1) + c (n + 2)
  let d_val : ℂ := c (n + 1) * c (n + 2) - c (n + 3) * c (n + 4)
  have hs24 : s_val ^ 2 - 4 * d_val ≠ 0 := by
    dsimp only [s_val, d_val]
    rw [show (c (n + 1) + c (n + 2)) ^ 2 - 4 * (c (n + 1) * c (n + 2) - c (n + 3) * c (n + 4)) =
        (c (n + 1) - c (n + 2)) ^ 2 + 4 * c (n + 3) * c (n + 4) by ring]
    exact hnd
  let y' : F := μ - Polynomial.aeval x shift
  let w : F := (y' - algebraMap ℂ F c₀)⁻¹
  have hy'_eq : y' ^ 3 + Polynomial.aeval x a2 * y' ^ 2 +
      Polynomial.aeval x a1 * y' + Polynomial.aeval x a0 = 0 := by
    have hsub : y' ^ 3 + Polynomial.aeval x a2 * y' ^ 2 + Polynomial.aeval x a1 * y' +
        Polynomial.aeval x a0 = μ ^ 3 + Polynomial.aeval x A * μ + Polynomial.aeval x B := by
      dsimp only [y', a2, a1, a0]
      simp only [map_add, map_mul, map_pow, map_ofNat]
      ring
    rw [hsub]; exact hμ
  obtain ⟨hb2_val, hb1_val, hb0_val, hz_val⟩ := monodromyCurve_shifted_ratFunc_vals p q r hn c t
  have hs_fin :
      {P' : TauCeti.Place ℂ F | P'.restrict ℂ (RatFunc ℂ) = TauCeti.Place.infty ℂ}.Finite :=
    TauCeti.Place.finite_setOf_restrict_eq ℂ (RatFunc ℂ) (TauCeti.Place.infty ℂ)
  let s : Finset (TauCeti.Place ℂ F) := hs_fin.toFinset
  have hs_mem : ∀ P' : TauCeti.Place ℂ F,
      P' ∈ s ↔ P'.restrict ℂ (RatFunc ℂ) = TauCeti.Place.infty ℂ :=
    fun P' ↦ hs_fin.mem_toFinset
  obtain ⟨hs_card, hs_pos_card⟩ := hs_infty s hs_mem
  let s_pos := s.filter fun P' ↦ 0 < P'.ord w
  have hord_deriv_s_pos : ∀ P' ∈ s_pos,
      P'.ord (3 * μ ^ 2 + Polynomial.aeval x A) = -(2 * (n : ℤ) + 2) := fun P' hP' ↦ by
    obtain ⟨hP'_s, hpos⟩ := Finset.mem_filter.mp hP'
    have hP'_infty := (hs_mem P').mp hP'_s
    have h_ab := h_above_infty P' hP'_infty
    have h_ord_disj : P'.ord w = 0 ∨ P'.ord w = (n : ℤ) + 1 := h_ab.2.2.2.2
    have hord_w : P'.ord w = (n : ℤ) + 1 :=
      h_ord_disj.resolve_left fun h0 ↦ by change 0 < P'.ord w at hpos; omega
    exact ord_deriv_at_infty_pos rfl rfl hy'_eq hb2_val.1 hb1_val.2 hb0_val.2
      hP'_infty h_ab.2.2.1 hy'_ne hord_w
  have hord_deriv_s_zero : ∀ P' ∈ s \ s_pos,
      P'.ord (3 * μ ^ 2 + Polynomial.aeval x A) = -((n : ℤ) + 1) := fun P' hP' ↦ by
    obtain ⟨hP'_s, hP'_not⟩ := Finset.mem_sdiff.mp hP'
    have hP'_infty := (hs_mem P').mp hP'_s
    have h_ab := h_above_infty P' hP'_infty
    have h_ord_disj : P'.ord w = 0 ∨ P'.ord w = (n : ℤ) + 1 := h_ab.2.2.2.2
    have hw_ord0 : P'.ord w = 0 :=
      h_ord_disj.resolve_right fun hn1 ↦ hP'_not <|
        Finset.mem_filter.mpr ⟨hP'_s, by omega⟩
    exact ord_deriv_at_infty_zero rfl rfl hs24 hy'_eq hb2_val hb1_val hb0_val hz_val
      hP'_infty h_ab.2.2.1 hw_ord0
  let dp_u : Fˣ := Units.mk0 (3 * μ ^ 2 + Polynomial.aeval x A) hp1_ne
  have hdiff_eq : TauCeti.Divisor.different ℂ F (TauCeti.IsFunctionField.ratFunc ℂ) =
      TauCeti.Divisor.principal hF dp_u +
        ∑ P' ∈ s, (-P'.ord (3 * μ ^ 2 + Polynomial.aeval x A)) • WeilDivisor.ofPoint P' := by
    refine WeilDivisor.ext fun P' ↦ ?_
    rw [TauCeti.Divisor.coeff_different, WeilDivisor.coeff_add, TauCeti.Divisor.coeff_principal]
    have hcoeff_sum : (∑ Q ∈ s, (-Q.ord (3 * μ ^ 2 + Polynomial.aeval x A)) •
          WeilDivisor.ofPoint Q).coeff P' =
        ∑ Q ∈ s, (-Q.ord (3 * μ ^ 2 + Polynomial.aeval x A)) *
          (if P' = Q then (1 : ℤ) else 0) := by
      change (∑ Q ∈ s, (-Q.ord (3 * μ ^ 2 + Polynomial.aeval x A)) •
        WeilDivisor.ofPoint Q) P' = _
      rw [Finsupp.finsetSum_apply]
      refine Finset.sum_congr rfl fun Q _ ↦ ?_
      change (-Q.ord (3 * μ ^ 2 + Polynomial.aeval x A)) * (WeilDivisor.ofPoint Q).coeff P' = _
      by_cases hPQ : P' = Q
      · subst hPQ; simp [WeilDivisor.coeff_ofPoint_self]
      · simp [hPQ, WeilDivisor.coeff_ofPoint_of_ne]
    rw [hcoeff_sum]
    simp only [dp_u, Units.val_mk0]
    by_cases hP'_s : P' ∈ s
    · rw [(h_above_infty P' ((hs_mem P').mp hP'_s)).2.1, Nat.cast_zero,
        Finset.sum_eq_single P' (fun Q _ hQP ↦ by simp [hQP.symm]) (fun h ↦ absurd hP'_s h)]
      simp
    · have hsum0 : (∑ Q ∈ s, (-Q.ord (3 * μ ^ 2 + Polynomial.aeval x A)) *
          if P' = Q then (1 : ℤ) else 0) = 0 :=
        Finset.sum_eq_zero fun Q hQ ↦ by
          have hne : P' ≠ Q := fun heq ↦ hP'_s (heq ▸ hQ)
          simp [hne]
      rw [hsum0, add_zero, hdiff_fin P' fun h ↦ hP'_s ((hs_mem P').mpr h)]
  have hdeg_diff : TauCeti.Divisor.degree
      (TauCeti.Divisor.different ℂ F (TauCeti.IsFunctionField.ratFunc ℂ)) = 4 * (n : ℤ) + 4 := by
    rw [hdiff_eq, map_add, TauCeti.Divisor.degree_principal, zero_add, map_sum]
    have hsplit : ∑ P' ∈ s, TauCeti.Divisor.degree
          ((-P'.ord (3 * μ ^ 2 + Polynomial.aeval x A)) • WeilDivisor.ofPoint P') =
        ∑ P' ∈ s, (-P'.ord (3 * μ ^ 2 + Polynomial.aeval x A)) := by
      refine Finset.sum_congr rfl fun P' _ ↦ ?_
      rw [map_zsmul, TauCeti.Divisor.degree_ofPoint, hdeg_place P', Nat.cast_one, smul_eq_mul,
        mul_one]
    rw [hsplit]
    have hsub : s_pos ⊆ s := Finset.filter_subset _ s
    rw [← Finset.sum_sdiff hsub]
    have hsdiff_card : (s \ s_pos).card = 2 := by
      have := Finset.card_sdiff_add_card_inter s s_pos
      rw [Finset.inter_eq_right.mpr hsub, hs_card, hs_pos_card] at this
      omega
    have hsum1 : ∑ P' ∈ s_pos, (-P'.ord (3 * μ ^ 2 + Polynomial.aeval x A)) =
        2 * (n : ℤ) + 2 := by
      have hterm : ∀ P' ∈ s_pos, -P'.ord (3 * μ ^ 2 + Polynomial.aeval x A) = 2 * (n : ℤ) + 2 :=
        fun P' hP' ↦ by rw [hord_deriv_s_pos P' hP', neg_neg]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, hs_pos_card, one_smul]
    have hsum2 : ∑ P' ∈ s \ s_pos, (-P'.ord (3 * μ ^ 2 + Polynomial.aeval x A)) =
        2 * ((n : ℤ) + 1) := by
      have hterm : ∀ P' ∈ s \ s_pos, -P'.ord (3 * μ ^ 2 + Polynomial.aeval x A) = (n : ℤ) + 1 :=
        fun P' hP' ↦ by rw [hord_deriv_s_zero P' hP', neg_neg]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, hsdiff_card, nsmul_eq_mul, Nat.cast_ofNat]
    rw [hsum2, hsum1]; ring
  have hhur := TauCeti.hurwitz_genus_formula_ratFunc (k := ℂ) (F := F) hex
  rw [hfin, hdeg_diff] at hhur
  omega

/-- Existence of a function field `F` generated over `RatFunc ℂ` by a root `μ` of
`μ³ + A(λ) μ + B(λ) = 0` for any irreducible, discriminant-squarefree, non-degenerate spectral
curve of order `n \ge 1` (`TauCeti.genus ℂ F = 2 * n`). -/
theorem exists_functionField_monodromyCurve_genus_eq (p q : ℝ → Fin 2 → ℂ) (r : ℝ → ℂ)
    {n : ℕ} (hn : n ≥ 1) (c : ℕ → ℂ) (t : ℝ)
    (hsq : Squarefree (monodromyDisc p q r n c t))
    (hnd : (c (n + 1) - c (n + 2)) ^ 2 + 4 * c (n + 3) * c (n + 4) ≠ 0)
    (hirr : Irreducible (spectralCurveMvPoly p q r n c t)) :
    ∃ (F : Type) (_ : Field F) (_ : Algebra ℂ F) (_ : Algebra (RatFunc ℂ) F)
      (_ : IsScalarTower ℂ (RatFunc ℂ) F) (μ : F),
      (RatFunc ℂ)⟮μ⟯ = ⊤ ∧
      μ ^ 3 +
        Polynomial.aeval (algebraMap (RatFunc ℂ) F RatFunc.X)
          (monodromyCurveA p q (canonicalH p q r) (canonicalG p q r)
            (canonicalF p q r) n c t) * μ +
        Polynomial.aeval (algebraMap (RatFunc ℂ) F RatFunc.X)
          (monodromyCurveB p q (canonicalH p q r) (canonicalG p q r)
            (canonicalF p q r) n c t) = 0 ∧
      TauCeti.genus ℂ F = 2 * n := by
  let A := monodromyCurveA p q (canonicalH p q r) (canonicalG p q r) (canonicalF p q r) n c t
  let B := monodromyCurveB p q (canonicalH p q r) (canonicalG p q r) (canonicalF p q r) n c t
  let f : (ℂ[X])[X] := Polynomial.X ^ 3 + Polynomial.C A * Polynomial.X + Polynomial.C B
  have hmon : f.Monic := by
    dsimp only [f]; rw [add_assoc]
    refine Polynomial.monic_X_pow_add ((Polynomial.degree_add_le _ _).trans_lt ?_)
    exact max_lt ((Polynomial.degree_C_mul_X_le A).trans_lt (by decide))
      (Polynomial.degree_C_le.trans_lt (by decide))
  have hfirr : Irreducible f := by
    have hirr' := hirr
    rw [spectralCurveMvPoly_def] at hirr'
    exact (MulEquiv.irreducible_iff (Polynomial.Bivariate.equivMvPolynomial ℂ).toMulEquiv).mp hirr'
  let p₀ : (RatFunc ℂ)[X] := f.map (algebraMap ℂ[X] (RatFunc ℂ))
  have hp₀_irr : Irreducible p₀ :=
    (Polynomial.Monic.irreducible_iff_irreducible_map_fraction_map hmon).mp hfirr
  have : Fact (Irreducible p₀) := ⟨hp₀_irr⟩
  let F := AdjoinRoot p₀
  let μ : F := AdjoinRoot.root p₀
  have hgen : (RatFunc ℂ)⟮μ⟯ = ⊤ := IntermediateField.adjoin_root_eq_top p₀
  have hμ : μ ^ 3 + Polynomial.aeval (algebraMap (RatFunc ℂ) F RatFunc.X) A * μ +
      Polynomial.aeval (algebraMap (RatFunc ℂ) F RatFunc.X) B = 0 := by
    have h0 := AdjoinRoot.eval₂_root p₀
    have hev : Polynomial.eval₂ (algebraMap (RatFunc ℂ) F) μ p₀ =
        μ ^ 3 + Polynomial.aeval (algebraMap (RatFunc ℂ) F RatFunc.X) A * μ +
          Polynomial.aeval (algebraMap (RatFunc ℂ) F RatFunc.X) B := by
      simp only [p₀, f, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_C, Polynomial.eval₂_add, Polynomial.eval₂_mul,
        Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C,
        aeval_ratFunc_X_eq_algebraMap]
    rw [← hev]; exact h0
  exact ⟨F, inferInstance, inferInstance, inferInstance, inferInstance, μ,
    hgen, hμ, monodromyCurve_genus_eq p q r hn c t hsq hnd hirr hgen hμ⟩

end Papers.arxiv_2211_12895
