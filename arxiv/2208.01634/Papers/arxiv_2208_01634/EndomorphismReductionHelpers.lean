module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kunal Abhishek, E. George Dharma Prakash
   Raj, "Evaluation of Computational Approaches of Short Weierstrass Elliptic Curves for
   Cryptography", arXiv:2208.01634, https://arxiv.org/abs/2208.01634, DOI:
   https://doi.org/10.2478/cait-2021-0045. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Lift
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Place
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.BaseChange.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Ring

import Mathlib.Tactic.Ring
import Papers.arxiv_2208_01634.EndomorphismRational
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.InfinityPlace.Basic

/-!
# Helper Lemmas for Endomorphism Reduction

Auxiliary function-field base-change, place-valuation, and translated-isogeny point-map lemmas
supporting `Papers.arxiv_2208_01634.EndomorphismReduction`.
-/

public section

namespace Papers.arxiv_2208_01634

open Polynomial WeierstrassCurve WeierstrassCurve.Affine
open scoped WithZero WeierstrassCurve

/-- Function-field base change sends an embedded polynomial `A(x)` to `(A.map f)(x)`. -/
lemma functionField_map_poly {F K : Type*} [Field F] [Field K] [Algebra F K]
    (W : WeierstrassCurve F) (A : F[X]) :
    FunctionField.map W.toAffine (algebraMap F K) (algebraMap F[X] W.toAffine.FunctionField A) =
      algebraMap K[X] (W⁄K).toAffine.FunctionField (A.map (algebraMap F K)) := by
  induction A using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, Polynomial.map_add, map_add, hp, hq]
    rfl
  | monomial n r =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_pow, Polynomial.map_X, map_mul, map_pow, map_mul, map_pow,
      ← Polynomial.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply F F[X] W.toAffine.FunctionField,
      ← W.toAffine.genericX_eq_algebraMap, FunctionField.map_algebraMap,
      FunctionField.map_genericX]
    symm
    rw [map_mul, map_pow, ← Polynomial.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply K K[X] (W⁄K).toAffine.FunctionField,
      ← (W⁄K).toAffine.genericX_eq_algebraMap]
    rfl

/-- Function-field base change maps `genericY` to `genericY`. -/
lemma functionField_map_genericY {F K : Type*} [Field F] [Field K] [Algebra F K]
    (W : WeierstrassCurve F) :
    FunctionField.map W.toAffine (algebraMap F K) W.toAffine.genericY =
      (W⁄K).toAffine.genericY :=
  FunctionField.map_genericY W.toAffine (algebraMap F K)

/-- Function-field base change is compatible with base-field scalar embeddings. -/
lemma functionField_map_algebraMap {F K : Type*} [Field F] [Field K] [Algebra F K]
    (W : WeierstrassCurve F) (c : F) :
    FunctionField.map W.toAffine (algebraMap F K) (algebraMap F W.toAffine.FunctionField c) =
      algebraMap K (W⁄K).toAffine.FunctionField (algebraMap F K c) :=
  FunctionField.map_algebraMap W.toAffine (algebraMap F K) c

/-- Pullback of `genericX` along a base-changed isogeny commutes with `FunctionField.map`. -/
lemma isogeny_map_fieldPullback_genericX {F K : Type*} [Field F] [Field K] [Algebra F K]
    {W : WeierstrassCurve F} (φ : TauCeti.Isogeny W.toAffine W.toAffine) :
    (φ.map (algebraMap F K) : TauCeti.Isogeny (W⁄K).toAffine (W⁄K).toAffine).fieldPullback
        (W⁄K).toAffine.genericX =
      FunctionField.map W.toAffine (algebraMap F K) (φ.fieldPullback W.toAffine.genericX) := by
  have h := TauCeti.Isogeny.map_fieldPullback_map φ (algebraMap F K) W.toAffine.genericX
  rw [FunctionField.map_genericX] at h
  exact h

/-- Pullback of `genericY` along a base-changed isogeny commutes with `FunctionField.map`. -/
lemma isogeny_map_fieldPullback_genericY {F K : Type*} [Field F] [Field K] [Algebra F K]
    {W : WeierstrassCurve F} (φ : TauCeti.Isogeny W.toAffine W.toAffine) :
    (φ.map (algebraMap F K) : TauCeti.Isogeny (W⁄K).toAffine (W⁄K).toAffine).fieldPullback
        (W⁄K).toAffine.genericY =
      FunctionField.map W.toAffine (algebraMap F K) (φ.fieldPullback W.toAffine.genericY) := by
  have h := TauCeti.Isogeny.map_fieldPullback_map φ (algebraMap F K) W.toAffine.genericY
  rw [FunctionField.map_genericY] at h
  exact h

/-- Place-evaluation approximation is preserved under addition. -/
lemma val_place_sub_lt_one_add {F : Type*} [Field F] {W : WeierstrassCurve F}
    {w : TauCeti.Place F W.toAffine.FunctionField} {f g : W.toAffine.FunctionField} {a b : F}
    (hf : w.valuation (f - algebraMap F _ a) < 1) (hg : w.valuation (g - algebraMap F _ b) < 1) :
    w.valuation ((f + g) - algebraMap F _ (a + b)) < 1 := by
  rw [show (f + g) - algebraMap F _ (a + b) = (f - algebraMap F _ a) + (g - algebraMap F _ b) by
    rw [map_add]; ring]; exact w.valuation.map_add_lt hf hg

/-- Place-evaluation approximation is preserved under subtraction. -/
lemma val_place_sub_lt_one_sub {F : Type*} [Field F] {W : WeierstrassCurve F}
    {w : TauCeti.Place F W.toAffine.FunctionField} {f g : W.toAffine.FunctionField} {a b : F}
    (hf : w.valuation (f - algebraMap F _ a) < 1) (hg : w.valuation (g - algebraMap F _ b) < 1) :
    w.valuation ((f - g) - algebraMap F _ (a - b)) < 1 := by
  rw [show (f - g) - algebraMap F _ (a - b) = (f - algebraMap F _ a) - (g - algebraMap F _ b) by
    rw [map_sub]; ring]; exact w.valuation.map_sub_lt hf hg

/-- Place-evaluation approximation is preserved under negation. -/
lemma val_place_sub_lt_one_neg {F : Type*} [Field F] {W : WeierstrassCurve F}
    {w : TauCeti.Place F W.toAffine.FunctionField} {f : W.toAffine.FunctionField} {a : F}
    (hf : w.valuation (f - algebraMap F _ a) < 1) :
    w.valuation ((-f) - algebraMap F _ (-a)) < 1 := by
  rw [show (-f) - algebraMap F _ (-a) = -(f - algebraMap F _ a) by rw [map_neg]; ring,
    Valuation.map_neg]; exact hf

/-- Every constant function agrees with its own scalar value at every place. -/
private lemma val_place_sub_lt_one_const {F : Type*} [Field F] {W : WeierstrassCurve F}
    (w : TauCeti.Place F W.toAffine.FunctionField) (c : F) :
    w.valuation (algebraMap F W.toAffine.FunctionField c - algebraMap F _ c) < 1 := by
  rw [sub_self, map_zero]; exact zero_lt_one

/-- Pointwise evaluation of a base-changed translated rational-function isogeny at a point where
the denominators are nonzero and the image x-coordinate differs from the 2-torsion translation
x-coordinate `c`. -/
lemma pointMap_translated_of_ratFunc {F K : Type*} [Field F] [Field K] [Algebra F K]
    [DecidableEq K] (E : WeierstrassCurve F) [E.IsElliptic] (hshort : E.IsShortNF)
    {P Q R U : F[X]} {c : F}
    (ψ : TauCeti.Isogeny E.toAffine E.toAffine)
    (hpbX : ψ.fieldPullback E.toAffine.genericX =
      ((algebraMap F[X] E.toAffine.FunctionField R / algebraMap F[X] E.toAffine.FunctionField U *
          E.toAffine.genericY) /
        (algebraMap F[X] E.toAffine.FunctionField P / algebraMap F[X] E.toAffine.FunctionField Q -
          algebraMap F E.toAffine.FunctionField c)) ^ 2 -
      algebraMap F[X] E.toAffine.FunctionField P / algebraMap F[X] E.toAffine.FunctionField Q -
      algebraMap F E.toAffine.FunctionField c)
    (hpbY : ψ.fieldPullback E.toAffine.genericY =
      -(((algebraMap F[X] E.toAffine.FunctionField R / algebraMap F[X] E.toAffine.FunctionField U *
          E.toAffine.genericY) /
        (algebraMap F[X] E.toAffine.FunctionField P / algebraMap F[X] E.toAffine.FunctionField Q -
          algebraMap F E.toAffine.FunctionField c)) *
        ((((algebraMap F[X] E.toAffine.FunctionField R /
            algebraMap F[X] E.toAffine.FunctionField U * E.toAffine.genericY) /
          (algebraMap F[X] E.toAffine.FunctionField P /
            algebraMap F[X] E.toAffine.FunctionField Q -
            algebraMap F E.toAffine.FunctionField c)) ^ 2 -
          algebraMap F[X] E.toAffine.FunctionField P / algebraMap F[X] E.toAffine.FunctionField Q -
          algebraMap F E.toAffine.FunctionField c) -
          algebraMap F[X] E.toAffine.FunctionField P / algebraMap F[X] E.toAffine.FunctionField Q) +
        algebraMap F[X] E.toAffine.FunctionField R / algebraMap F[X] E.toAffine.FunctionField U *
          E.toAffine.genericY))
    (hQ₀'_ns : (E⁄K).toAffine.Nonsingular (algebraMap F K c) 0)
    {xr₀ yr₀ xr₁ yr₁ : K}
    (h0k : (E⁄K).toAffine.Nonsingular xr₀ yr₀) (h1k : (E⁄K).toAffine.Nonsingular xr₁ yr₁)
    (hQ0 : (Q.map (algebraMap F K)).eval xr₀ ≠ 0)
    (hU0 : (U.map (algebraMap F K)).eval xr₀ ≠ 0)
    (hxc : xr₁ ≠ algebraMap F K c)
    (hPx : (P.map (algebraMap F K)).eval xr₀ = xr₁ * (Q.map (algebraMap F K)).eval xr₀)
    (hRy : yr₀ * (R.map (algebraMap F K)).eval xr₀ = yr₁ * (U.map (algebraMap F K)).eval xr₀) :
    (TauCeti.Isogeny.Hom.ofIsogeny
      (ψ.map (algebraMap F K) : TauCeti.Isogeny (E⁄K).toAffine (E⁄K).toAffine)).pointMap
      (.some xr₀ yr₀ h0k) = .some xr₁ yr₁ h1k + .some (algebraMap F K c) 0 hQ₀'_ns := by
  have hshortK : (E⁄K).IsShortNF :=
    ⟨by change algebraMap F K E.a₁ = 0; rw [hshort.a₁, map_zero],
     by change algebraMap F K E.a₂ = 0; rw [hshort.a₂, map_zero],
     by change algebraMap F K E.a₃ = 0; rw [hshort.a₃, map_zero]⟩
  have hx₁_div : (P.map (algebraMap F K)).eval xr₀ / (Q.map (algebraMap F K)).eval xr₀ = xr₁ :=
    (div_eq_iff hQ0).mpr hPx
  have hy₁_div : (R.map (algebraMap F K)).eval xr₀ / (U.map (algebraMap F K)).eval xr₀ * yr₀ =
      yr₁ := by
    rw [div_mul_eq_mul_div, mul_comm, div_eq_iff hU0]; exact hRy
  let fX : E.toAffine.FunctionField :=
    algebraMap F[X] E.toAffine.FunctionField P / algebraMap F[X] E.toAffine.FunctionField Q
  let fY : E.toAffine.FunctionField :=
    algebraMap F[X] E.toAffine.FunctionField R / algebraMap F[X] E.toAffine.FunctionField U *
      E.toAffine.genericY
  let cc : E.toAffine.FunctionField := algebraMap F E.toAffine.FunctionField c
  let fX₁ : (E⁄K).toAffine.FunctionField :=
    algebraMap K[X] (E⁄K).toAffine.FunctionField (P.map (algebraMap F K)) /
    algebraMap K[X] (E⁄K).toAffine.FunctionField (Q.map (algebraMap F K))
  let fY₁ : (E⁄K).toAffine.FunctionField :=
    algebraMap K[X] (E⁄K).toAffine.FunctionField (R.map (algebraMap F K)) /
    algebraMap K[X] (E⁄K).toAffine.FunctionField (U.map (algebraMap F K)) *
      (E⁄K).toAffine.genericY
  let cc₁ : (E⁄K).toAffine.FunctionField :=
    algebraMap K (E⁄K).toAffine.FunctionField (algebraMap F K c)
  have hfX_map : FunctionField.map E.toAffine (algebraMap F K) fX = fX₁ := by
    dsimp only [fX, fX₁]
    rw [map_div₀, functionField_map_poly, functionField_map_poly]; rfl
  have hfY_map : FunctionField.map E.toAffine (algebraMap F K) fY = fY₁ := by
    dsimp only [fY, fY₁]
    rw [map_mul, map_div₀, functionField_map_poly, functionField_map_poly,
      functionField_map_genericY]; rfl
  have hcc_map : FunctionField.map E.toAffine (algebraMap F K) cc = cc₁ :=
    functionField_map_algebraMap E c
  let ψ₁ : TauCeti.Isogeny (E⁄K).toAffine (E⁄K).toAffine := ψ.map (algebraMap F K)
  have hpbX₁ : ψ₁.fieldPullback (E⁄K).toAffine.genericX = (fY₁ / (fX₁ - cc₁)) ^ 2 - fX₁ - cc₁ := by
    have h := isogeny_map_fieldPullback_genericX (K := K) ψ
    rw [hpbX, map_sub, map_sub, map_pow, map_div₀, map_sub, hfX_map, hfY_map, hcc_map] at h
    exact h
  have hpbY₁ : ψ₁.fieldPullback (E⁄K).toAffine.genericY =
      -((fY₁ / (fX₁ - cc₁)) * (((fY₁ / (fX₁ - cc₁)) ^ 2 - fX₁ - cc₁) - fX₁) + fY₁) := by
    have h := isogeny_map_fieldPullback_genericY (K := K) ψ
    rw [hpbY, map_neg, map_add, map_mul, map_sub, map_sub, map_sub, map_pow, map_div₀, map_sub,
      hfX_map, hfY_map, hcc_map] at h
    exact h
  let w := ((E⁄K).toAffine.pointEquivDegreeOnePlace (.some xr₀ yr₀ h0k)).1
  have hvfX : w.valuation (fX₁ - algebraMap K _ xr₁) < 1 := by
    rw [← hx₁_div]
    exact val_place_sub_lt_one_div hQ0
      (val_pointPlace_poly_sub_eval_lt_one h0k (P.map (algebraMap F K)))
      (val_pointPlace_poly_sub_eval_lt_one h0k (Q.map (algebraMap F K)))
  have hvfY : w.valuation (fY₁ - algebraMap K _ yr₁) < 1 := by
    rw [← hy₁_div]
    exact val_place_sub_lt_one_mul
      (val_place_sub_lt_one_div hU0
        (val_pointPlace_poly_sub_eval_lt_one h0k (R.map (algebraMap F K)))
        (val_pointPlace_poly_sub_eval_lt_one h0k (U.map (algebraMap F K))))
      (val_pointPlace_genericY_sub_lt_one h0k)
  let c₁ := algebraMap F K c
  let ℓv : K := yr₁ / (xr₁ - c₁)
  have hvs : w.valuation (fY₁ / (fX₁ - cc₁) - algebraMap K _ ℓv) < 1 :=
    val_place_sub_lt_one_div (sub_ne_zero.mpr hxc) hvfY
      (val_place_sub_lt_one_sub hvfX (val_place_sub_lt_one_const w c₁))
  have hvX : w.valuation (ψ₁.fieldPullback (E⁄K).toAffine.genericX -
      algebraMap K _ (ℓv ^ 2 - xr₁ - c₁)) < 1 := by
    rw [hpbX₁, sq, sq]
    exact val_place_sub_lt_one_sub
      (val_place_sub_lt_one_sub (val_place_sub_lt_one_mul hvs hvs) hvfX)
      (val_place_sub_lt_one_const w c₁)
  have hvY : w.valuation (ψ₁.fieldPullback (E⁄K).toAffine.genericY -
      algebraMap K _ (-(ℓv * ((ℓv ^ 2 - xr₁ - c₁) - xr₁) + yr₁))) < 1 := by
    rw [hpbY₁]
    have hvX' : w.valuation (((fY₁ / (fX₁ - cc₁)) ^ 2 - fX₁ - cc₁) -
        algebraMap K _ (ℓv ^ 2 - xr₁ - c₁)) < 1 := by rwa [← hpbX₁]
    exact val_place_sub_lt_one_neg
      (val_place_sub_lt_one_add
        (val_place_sub_lt_one_mul hvs (val_place_sub_lt_one_sub hvX' hvfX)) hvfY)
  obtain ⟨_, hpt_eq⟩ := pointMap_some_of_val_lt_one ψ₁ h0k hvX hvY
  change (TauCeti.Isogeny.Hom.ofIsogeny ψ₁).pointMap (.some xr₀ yr₀ h0k) =
    Point.some xr₁ yr₁ h1k + Point.some (algebraMap F K c) 0 hQ₀'_ns
  rw [hpt_eq, Affine.Point.add_of_X_ne hxc]
  have hslope : (E⁄K).toAffine.slope xr₁ c₁ yr₁ 0 = ℓv := by
    rw [Affine.slope_of_X_ne hxc, sub_zero]
  have haddX : (E⁄K).toAffine.addX xr₁ c₁ ((E⁄K).toAffine.slope xr₁ c₁ yr₁ 0) =
      ℓv ^ 2 - xr₁ - c₁ := by
    rw [hslope]; simp [Affine.addX]
  have haddY : (E⁄K).toAffine.addY xr₁ c₁ yr₁ ((E⁄K).toAffine.slope xr₁ c₁ yr₁ 0) =
      -(ℓv * ((ℓv ^ 2 - xr₁ - c₁) - xr₁) + yr₁) := by
    rw [hslope]
    simp [Affine.addY, Affine.negY, Affine.negAddY, Affine.addX]
  simp only [Point.some.injEq]
  exact ⟨haddX.symm, haddY.symm⟩

/-- Short normal form is preserved under base change of rings. -/
lemma shortNF_baseChange {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    {W : WeierstrassCurve R} (h : W.IsShortNF) : (W⁄S).IsShortNF :=
  ⟨by change algebraMap R S W.a₁ = 0; rw [h.a₁, map_zero],
   by change algebraMap R S W.a₂ = 0; rw [h.a₂, map_zero],
   by change algebraMap R S W.a₃ = 0; rw [h.a₃, map_zero]⟩

/-- Ellipticity is preserved under base change of rings. -/
lemma isElliptic_baseChange {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (W : WeierstrassCurve R) [W.IsElliptic] : (W⁄S).IsElliptic :=
  ⟨by change IsUnit (W.map (algebraMap R S)).Δ; rw [map_Δ]; exact W.isUnit_Δ.map _⟩

/-- The canonical embedding `F[X] → W.toAffine.FunctionField` is injective. -/
lemma algebraMap_poly_injective {F : Type*} [Field F] (W : WeierstrassCurve F) :
    Function.Injective (algebraMap F[X] W.toAffine.FunctionField) := by
  intro f g hfg
  apply sub_eq_zero.mp
  by_contra hne
  have hinf := W.toAffine.infinityPlace_algebraMap_polynomial hne
  rw [map_sub, hfg, sub_self, map_zero] at hinf
  exact WithZero.exp_ne_zero hinf.symm

end Papers.arxiv_2208_01634
