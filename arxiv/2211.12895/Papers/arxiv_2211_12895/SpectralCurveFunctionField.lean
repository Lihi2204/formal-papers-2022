module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksandr O. Smirnov, Aleksandra A.
   Caplieva, "The vector form of Kundu-Eckhaus equation and its simplest solutions",
   arXiv:2211.12895 (v1), https://arxiv.org/abs/2211.12895, DOI:
   https://doi.org/10.13108/2023-15-3-148. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Polynomial.Bivariate
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.RatFunc.Defs
public import TauCeti.FieldTheory.FunctionField.Basic
public import TauCeti.FieldTheory.FunctionField.Different.Basic
public import TauCeti.FieldTheory.FunctionField.Place.Basic
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Basic
public import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Basic
public import Papers.arxiv_2211_12895.SpectralCurve
public import Papers.arxiv_2211_12895.SpectralCurveGenus

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.Tactic.Ring
import TauCeti.Algebra.MvPolynomial.Fin.Two
import TauCeti.FieldTheory.FunctionField.Different.Derivative
import TauCeti.FieldTheory.FunctionField.Different.PlaneCurve
import TauCeti.FieldTheory.FunctionField.Place.Degree
import TauCeti.FieldTheory.FunctionField.Place.Extension.Degree
import TauCeti.RingTheory.IntegralClosure.IntegrallyClosed
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant

/-!
# Spectral Curve Function Field, Smoothness, and Shifted Coefficients

Constructs the bivariate polynomial defining the trigonal spectral curve
`\mu^3 + \mathcal{A}(\lambda)\mu + \mathcal{B}(\lambda) = 0` of `arXiv:2211.12895v1` and
establishes affine smoothness under squarefree discriminant, the degree-3 finite-place different
formula, and the `\lambda = \infty` valuation estimates for the shifted cubic, proved under
standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2211.12895».spectralCurveMvPoly`: bivariate spectral polynomial in
  `MvPolynomial (Fin 2) ℂ`.
* `Papers.«arxiv-2211.12895».spectralCurve_smooth_ideal_eq_top`: Jacobian smoothness ideal equals
  `\top` whenever `monodromyDisc` is squarefree.
* `Papers.«arxiv-2211.12895».monodromyCurve_finrank_and_finite_different`: degree-3 extension
  and finite-place different formula `P'.ord (3 \mu^2 + \mathcal{A}(x))`.
* `Papers.«arxiv-2211.12895».monodromyCurve_infty_shift_exists`,
  `Papers.«arxiv-2211.12895».monodromyCurve_shifted_ratFunc_vals`: Möbius shift parameter and
  `\lambda = \infty` valuation bounds for the normalized shifted cubic coefficients.

## Source correspondence

* `manres.tex` (`arXiv:2211.12895v1`), Discussions & conclusions
  (`\label{eq.curve.mu}`–`\label{eq.disc}`, lines 1049–1081): `spectralCurveMvPoly`,
  `spectralCurve_smooth_ideal_eq_top`, `monodromyCurve_finrank_and_finite_different`.
-/

public section

namespace Papers.arxiv_2211_12895

open Complex Matrix Polynomial
open scoped IntermediateField

/-- Bivariate polynomial `Y^3 + \mathcal{A}(X) Y + \mathcal{B}(X)` defining the trigonal spectral
curve `\det(\mu I - M(\lambda)) = 0` over `ℂ`. -/
noncomputable def spectralCurveMvPoly (p q : ℝ → Fin 2 → ℂ) (r : ℝ → ℂ) (n : ℕ)
    (c : ℕ → ℂ) (t : ℝ) : MvPolynomial (Fin 2) ℂ :=
  Polynomial.Bivariate.equivMvPolynomial ℂ
    (Polynomial.X ^ 3 +
      Polynomial.C (monodromyCurveA p q (canonicalH p q r) (canonicalG p q r)
        (canonicalF p q r) n c t) * Polynomial.X +
      Polynomial.C (monodromyCurveB p q (canonicalH p q r) (canonicalG p q r)
        (canonicalF p q r) n c t))

theorem spectralCurveMvPoly_def (p q : ℝ → Fin 2 → ℂ) (r : ℝ → ℂ) (n : ℕ)
    (c : ℕ → ℂ) (t : ℝ) :
    spectralCurveMvPoly p q r n c t =
      Polynomial.Bivariate.equivMvPolynomial ℂ
        (Polynomial.X ^ 3 +
          Polynomial.C (monodromyCurveA p q (canonicalH p q r) (canonicalG p q r)
            (canonicalF p q r) n c t) * Polynomial.X +
          Polynomial.C (monodromyCurveB p q (canonicalH p q r) (canonicalG p q r)
            (canonicalF p q r) n c t)) := by rfl

@[simp, grind =]
theorem spectralCurveMvPoly_apply (p q : ℝ → Fin 2 → ℂ) (r : ℝ → ℂ) (n : ℕ)
    (c : ℕ → ℂ) (t : ℝ) :
    spectralCurveMvPoly p q r n c t =
      Polynomial.Bivariate.equivMvPolynomial ℂ
        (Polynomial.X ^ 3 +
          Polynomial.C (monodromyCurveA p q (canonicalH p q r) (canonicalG p q r)
            (canonicalF p q r) n c t) * Polynomial.X +
          Polynomial.C (monodromyCurveB p q (canonicalH p q r) (canonicalG p q r)
            (canonicalF p q r) n c t)) := by rfl

private lemma depressed_cubic_monic (A B : ℂ[X]) :
    (Polynomial.X ^ 3 + Polynomial.C A * Polynomial.X + Polynomial.C B : (ℂ[X])[X]).Monic := by
  rw [add_assoc]
  refine Polynomial.monic_X_pow_add ?_
  calc (Polynomial.C A * Polynomial.X + Polynomial.C B).degree
      ≤ max (Polynomial.C A * Polynomial.X).degree (Polynomial.C B).degree :=
        Polynomial.degree_add_le _ _
    _ ≤ max 1 0 := max_le
        ((Polynomial.degree_C_mul_X_le A).trans (by decide))
        (Polynomial.degree_C_le.trans (by decide))
    _ < (3 : WithBot ℕ) := by decide

private lemma depressed_cubic_natDegree (A B : ℂ[X]) :
    (Polynomial.X ^ 3 + Polynomial.C A * Polynomial.X + Polynomial.C B :
      (ℂ[X])[X]).natDegree = 3 := by
  rw [add_assoc, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
  · simp
  · calc (Polynomial.C A * Polynomial.X + Polynomial.C B).natDegree
        ≤ max (Polynomial.C A * Polynomial.X).natDegree (Polynomial.C B).natDegree :=
          Polynomial.natDegree_add_le _ _
      _ ≤ max 1 0 := max_le_max
          ((Polynomial.natDegree_C_mul_le A Polynomial.X).trans Polynomial.natDegree_X_le)
          (Polynomial.natDegree_C B).le
      _ < (Polynomial.X ^ 3 : (ℂ[X])[X]).natDegree := by simp

private lemma pderiv_zero_equivMvPolynomial_C (p : ℂ[X]) :
    MvPolynomial.pderiv 0 (Polynomial.Bivariate.equivMvPolynomial ℂ (Polynomial.C p)) =
      Polynomial.Bivariate.equivMvPolynomial ℂ (Polynomial.C (Polynomial.derivative p)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial n a =>
    cases n with
    | zero =>
      simp only [Polynomial.monomial_zero_left, Polynomial.Bivariate.equivMvPolynomial_C_C,
        MvPolynomial.pderiv_C, Polynomial.derivative_C, map_zero]
    | succ n =>
      have hpow : MvPolynomial.pderiv (0 : Fin 2)
          ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) ^ (n + 1)) =
          MvPolynomial.C ((n : ℂ) + 1) * MvPolynomial.X 0 ^ n := by
        induction n with
        | zero => simp [MvPolynomial.pderiv_X]
        | succ k ih =>
          rw [pow_succ', MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, Pi.single_eq_same,
            one_mul, ih]
          push_cast; simp only [map_add, map_one]; ring
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      simp only [map_mul, map_pow, Polynomial.Bivariate.equivMvPolynomial_C_C,
        Polynomial.Bivariate.equivMvPolynomial_C_X, Polynomial.derivative_C_mul_X_pow,
        MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C, zero_mul, zero_add, hpow,
        Nat.cast_add, Nat.cast_one, map_add, map_one]
      rw [show n + 1 - 1 = n by omega]
      ring

private lemma depressed_cubic_smooth_ideal_eq_top {A B : ℂ[X]}
    (hsq : Squarefree (-4 * A ^ 3 - 27 * B ^ 2)) :
    let g := Polynomial.Bivariate.equivMvPolynomial ℂ
      (Polynomial.X ^ 3 + Polynomial.C A * Polynomial.X + Polynomial.C B)
    Ideal.span {g, MvPolynomial.pderiv 0 g, MvPolynomial.pderiv 1 g} = ⊤ := by
  intro g
  set Δ : ℂ[X] := -4 * A ^ 3 - 27 * B ^ 2
  have hsep : Δ.Separable :=
    (Polynomial.discr_ne_zero_iff hsq.ne_zero).mp hsq.discr_ne_zero
  obtain ⟨u, v, huv⟩ := (Polynomial.separable_def' Δ).mp hsep
  let φ : ℂ[X] →+* MvPolynomial (Fin 2) ℂ :=
    (Polynomial.Bivariate.equivMvPolynomial ℂ : (ℂ[X])[X] →+* MvPolynomial (Fin 2) ℂ).comp
      Polynomial.C
  have hφ_apply : ∀ p, φ p = Polynomial.Bivariate.equivMvPolynomial ℂ (Polynomial.C p) :=
    fun _ ↦ rfl
  let Y : MvPolynomial (Fin 2) ℂ := MvPolynomial.X 1
  have hg_eq : g = Y ^ 3 + φ A * Y + φ B := by
    dsimp only [g, Y]
    simp only [map_add, map_mul, map_pow, Polynomial.Bivariate.equivMvPolynomial_X, ← hφ_apply]
  have hdg1 : MvPolynomial.pderiv 1 g = 3 * Y ^ 2 + φ A := by
    dsimp only [g, Y]
    rw [Polynomial.Bivariate.pderiv_one_equivMvPolynomial]
    simp only [Polynomial.derivative_pow, Polynomial.derivative_X,
      Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, mul_one, zero_add, add_zero,
      map_add, map_mul, map_pow, Nat.cast_ofNat, map_ofNat,
      Polynomial.Bivariate.equivMvPolynomial_X, ← hφ_apply]
  have hdg0 : MvPolynomial.pderiv 0 g =
      φ (Polynomial.derivative A) * Y + φ (Polynomial.derivative B) := by
    have hp0 : ∀ p : ℂ[X], MvPolynomial.pderiv 0 (φ p) = φ (Polynomial.derivative p) := fun p ↦ by
      rw [hφ_apply, hφ_apply]; exact pderiv_zero_equivMvPolynomial_C p
    have hY0 : MvPolynomial.pderiv (0 : Fin 2) Y = 0 := by simp [Y, MvPolynomial.pderiv_X]
    have hY3 : MvPolynomial.pderiv (0 : Fin 2) (Y ^ 3) = 0 := by simp [hY0]
    rw [hg_eq, map_add, map_add, MvPolynomial.pderiv_mul, hY3, hY0, hp0, hp0]
    ring
  have hΔ_id : φ Δ =
      -(27 * φ B - 18 * φ A * Y) * g - (6 * φ A * Y ^ 2 - 9 * φ B * Y + 4 * φ A ^ 2) *
        MvPolynomial.pderiv 1 g := by
    rw [hdg1, hg_eq]
    simp only [Δ, map_sub, map_neg, map_mul, map_pow, map_ofNat]
    ring
  have hΔ'_id : φ (Polynomial.derivative Δ) =
      (54 * φ (Polynomial.derivative A) * Y) * g + (-54 * φ B) * MvPolynomial.pderiv 0 g +
        (-6 * φ (Polynomial.derivative A) * (3 * Y ^ 2 + 2 * φ A)) * MvPolynomial.pderiv 1 g := by
    have hD' : Polynomial.derivative Δ =
        -12 * A ^ 2 * Polynomial.derivative A - 54 * B * Polynomial.derivative B := by
      dsimp only [Δ]
      simp only [Polynomial.derivative_sub, Polynomial.derivative_neg, Polynomial.derivative_mul,
        Polynomial.derivative_ofNat, zero_mul, zero_add, Polynomial.derivative_pow,
        Nat.cast_ofNat, map_ofNat]
      ring
    rw [hD', hdg0, hdg1, hg_eq]
    simp only [map_sub, map_neg, map_mul, map_pow, map_ofNat]
    ring
  have h1_id : (1 : MvPolynomial (Fin 2) ℂ) =
      φ u * φ Δ + φ v * φ (Polynomial.derivative Δ) := by
    rw [← map_mul, ← map_mul, ← map_add, huv, map_one]
  rw [Ideal.eq_top_iff_one]
  let I : Ideal (MvPolynomial (Fin 2) ℂ) :=
    Ideal.span {g, MvPolynomial.pderiv 0 g, MvPolynomial.pderiv 1 g}
  have hgI : g ∈ I := Ideal.subset_span (Set.mem_insert _ _)
  have hd0I : MvPolynomial.pderiv 0 g ∈ I :=
    Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have hd1I : MvPolynomial.pderiv 1 g ∈ I :=
    Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  have hΔI : φ Δ ∈ I := by
    rw [hΔ_id]
    exact I.sub_mem (I.mul_mem_left _ hgI) (I.mul_mem_left _ hd1I)
  have hΔ'I : φ (Polynomial.derivative Δ) ∈ I := by
    rw [hΔ'_id]
    exact I.add_mem (I.add_mem (I.mul_mem_left _ hgI) (I.mul_mem_left _ hd0I))
      (I.mul_mem_left _ hd1I)
  rw [h1_id]
  exact I.add_mem (I.mul_mem_left _ hΔI) (I.mul_mem_left _ hΔ'I)

/-- Smoothness of the affine plane spectral curve over `ℂ` when `monodromyDisc` is squarefree. -/
theorem spectralCurve_smooth_ideal_eq_top (p q : ℝ → Fin 2 → ℂ) (r : ℝ → ℂ) (n : ℕ)
    (c : ℕ → ℂ) (t : ℝ) (hsq : Squarefree (monodromyDisc p q r n c t)) :
    let g := spectralCurveMvPoly p q r n c t
    Ideal.span {g, MvPolynomial.pderiv 0 g, MvPolynomial.pderiv 1 g} = ⊤ := by
  rw [monodromyDisc_eq] at hsq
  exact depressed_cubic_smooth_ideal_eq_top hsq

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

private lemma ratFunc_div_X_pow_sub_C_val_lt_one {p : ℂ[X]} {a : ℂ} {m : ℕ}
    (hdeg : (p - Polynomial.C a * Polynomial.X ^ m).natDegree < m) :
    (TauCeti.Place.infty ℂ).valuation
        (algebraMap ℂ[X] (RatFunc ℂ) p / RatFunc.X ^ m - algebraMap ℂ (RatFunc ℂ) a) < 1 ∧
      algebraMap ℂ[X] (RatFunc ℂ) p / RatFunc.X ^ m ∈ (TauCeti.Place.infty ℂ).integers := by
  have hX : (RatFunc.X : RatFunc ℂ) ^ m ≠ 0 := pow_ne_zero m RatFunc.X_ne_zero
  have haC : algebraMap ℂ (RatFunc ℂ) a = algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.C a) := by
    rw [RatFunc.algebraMap_eq_C, RatFunc.algebraMap_C]
  have hrew : algebraMap ℂ[X] (RatFunc ℂ) p / RatFunc.X ^ m - algebraMap ℂ (RatFunc ℂ) a =
      algebraMap ℂ[X] (RatFunc ℂ) (p - Polynomial.C a * Polynomial.X ^ m) /
        algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.X ^ m) := by
    rw [haC, map_sub, map_mul, map_pow, RatFunc.algebraMap_X]
    field_simp [hX]
  have hval : (TauCeti.Place.infty ℂ).valuation
      (algebraMap ℂ[X] (RatFunc ℂ) p / RatFunc.X ^ m - algebraMap ℂ (RatFunc ℂ) a) < 1 := by
    rw [hrew]
    by_cases hq : p - Polynomial.C a * Polynomial.X ^ m = 0
    · simp [hq]
    · have hnum : algebraMap ℂ[X] (RatFunc ℂ) (p - Polynomial.C a * Polynomial.X ^ m) ≠ 0 :=
        RatFunc.algebraMap_ne_zero hq
      have hden : algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.X ^ m) ≠ 0 :=
        RatFunc.algebraMap_ne_zero (pow_ne_zero m (Polynomial.X_ne_zero (R := ℂ)))
      rw [TauCeti.Place.valuation_infty_lt_one_iff (div_ne_zero hnum hden),
        RatFunc.intDegree_div hnum hden, RatFunc.intDegree_polynomial, RatFunc.intDegree_polynomial,
        Polynomial.natDegree_X_pow]
      omega
  have ha_val : (TauCeti.Place.infty ℂ).valuation (algebraMap ℂ (RatFunc ℂ) a) ≤ 1 :=
    (TauCeti.Place.infty ℂ).mem_integers_iff.mp
      (TauCeti.Place.algebraMap_mem_integers (TauCeti.Place.infty ℂ) a)
  have hint : algebraMap ℂ[X] (RatFunc ℂ) p / RatFunc.X ^ m ∈ (TauCeti.Place.infty ℂ).integers := by
    rw [TauCeti.Place.mem_integers_iff]
    calc (TauCeti.Place.infty ℂ).valuation (algebraMap ℂ[X] (RatFunc ℂ) p / RatFunc.X ^ m)
        = (TauCeti.Place.infty ℂ).valuation
            ((algebraMap ℂ[X] (RatFunc ℂ) p / RatFunc.X ^ m - algebraMap ℂ (RatFunc ℂ) a) +
              algebraMap ℂ (RatFunc ℂ) a) := by ring_nf
      _ ≤ max ((TauCeti.Place.infty ℂ).valuation
              (algebraMap ℂ[X] (RatFunc ℂ) p / RatFunc.X ^ m - algebraMap ℂ (RatFunc ℂ) a))
            ((TauCeti.Place.infty ℂ).valuation (algebraMap ℂ (RatFunc ℂ) a)) :=
          Valuation.map_add _ _ _
      _ ≤ max 1 1 := max_le hval.le ha_val
      _ = 1 := max_self 1
  exact ⟨hval, hint⟩

/-- For an irreducible trigonal spectral curve, any function field `F` generated over
`RatFunc ℂ` by a root `\mu` of the spectral curve has degree `3` over `RatFunc ℂ`. -/
theorem monodromyCurve_finrank_eq_three (p q : ℝ → Fin 2 → ℂ) (r : ℝ → ℂ) (n : ℕ)
    (c : ℕ → ℂ) (t : ℝ)
    {F : Type*} [Field F] [Algebra ℂ F] [Algebra (RatFunc ℂ) F] [IsScalarTower ℂ (RatFunc ℂ) F]
    (hirr : Irreducible (spectralCurveMvPoly p q r n c t)) {μ : F}
    (hgen : IntermediateField.adjoin (RatFunc ℂ) {μ} = ⊤)
    (hμ : μ ^ 3 +
      Polynomial.aeval (algebraMap (RatFunc ℂ) F RatFunc.X)
        (monodromyCurveA p q (canonicalH p q r) (canonicalG p q r) (canonicalF p q r) n c t) * μ +
      Polynomial.aeval (algebraMap (RatFunc ℂ) F RatFunc.X)
        (monodromyCurveB p q (canonicalH p q r) (canonicalG p q r) (canonicalF p q r) n c t) = 0) :
    Module.finrank (RatFunc ℂ) F = 3 := by
  let A := monodromyCurveA p q (canonicalH p q r) (canonicalG p q r) (canonicalF p q r) n c t
  let B := monodromyCurveB p q (canonicalH p q r) (canonicalG p q r) (canonicalF p q r) n c t
  let g := spectralCurveMvPoly p q r n c t
  let f : (ℂ[X])[X] := Polynomial.X ^ 3 + Polynomial.C A * Polynomial.X + Polynomial.C B
  have hg_def : g = Polynomial.Bivariate.equivMvPolynomial ℂ f := rfl
  have hf_symm : (Polynomial.Bivariate.equivMvPolynomial ℂ).symm g = f :=
    (Polynomial.Bivariate.equivMvPolynomial ℂ).symm_apply_apply f
  have hmon : ((Polynomial.Bivariate.equivMvPolynomial ℂ).symm g).Monic := by
    rw [hf_symm]; exact depressed_cubic_monic A B
  have hdeg_f : ((Polynomial.Bivariate.equivMvPolynomial ℂ).symm g).natDegree = 3 := by
    rw [hf_symm]; exact depressed_cubic_natDegree A B
  let x : F := algebraMap (RatFunc ℂ) F RatFunc.X
  have hx_def : algebraMap (RatFunc ℂ) F (algebraMap ℂ[X] (RatFunc ℂ) Polynomial.X) = x := by
    rw [RatFunc.algebraMap_X]
  have hμ_mv : MvPolynomial.aeval ![x, μ] g = 0 := by
    rw [hg_def, ← hx_def, ← Polynomial.Bivariate.aeval_map_eq_aeval_equivMvPolynomial]
    simp only [f, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_C, Polynomial.aeval_add, Polynomial.aeval_mul, map_pow, Polynomial.aeval_X,
      Polynomial.aeval_C]
    rw [← aeval_ratFunc_X_eq_algebraMap A, ← aeval_ratFunc_X_eq_algebraMap B]
    exact hμ
  rw [TauCeti.finrank_ratFunc_eq_natDegree_of_aeval_eq_zero hirr hmon hgen hμ_mv, hdeg_f]

/-- For an irreducible trigonal spectral curve with squarefree discriminant, the function field
`F` has degree `3` over `RatFunc ℂ`, is a function field integrally closed in `ℂ`, and has
different exponent `P'.ord (3 \mu^2 + \mathcal{A}(x))` at every finite place `P'`. -/
theorem monodromyCurve_finrank_and_finite_different (p q : ℝ → Fin 2 → ℂ) (r : ℝ → ℂ) (n : ℕ)
    (c : ℕ → ℂ) (t : ℝ) (hsq : Squarefree (monodromyDisc p q r n c t))
    {F : Type*} [Field F] [Algebra ℂ F] [Algebra (RatFunc ℂ) F] [IsScalarTower ℂ (RatFunc ℂ) F]
    [FiniteDimensional (RatFunc ℂ) F]
    (hirr : Irreducible (spectralCurveMvPoly p q r n c t)) {μ : F}
    (hgen : IntermediateField.adjoin (RatFunc ℂ) {μ} = ⊤)
    (hμ : μ ^ 3 +
      Polynomial.aeval (algebraMap (RatFunc ℂ) F RatFunc.X)
        (monodromyCurveA p q (canonicalH p q r) (canonicalG p q r) (canonicalF p q r) n c t) * μ +
      Polynomial.aeval (algebraMap (RatFunc ℂ) F RatFunc.X)
        (monodromyCurveB p q (canonicalH p q r) (canonicalG p q r) (canonicalF p q r) n c t) = 0) :
    let x := algebraMap (RatFunc ℂ) F RatFunc.X
    let A := monodromyCurveA p q (canonicalH p q r) (canonicalG p q r) (canonicalF p q r) n c t
    Module.finrank (RatFunc ℂ) F = 3 ∧
      TauCeti.IsFunctionField ℂ F ∧
      IsIntegrallyClosedIn ℂ F ∧
      (∀ P' : TauCeti.Place ℂ F, P'.degree = 1) ∧
      3 * μ ^ 2 + Polynomial.aeval x A ≠ 0 ∧
      (∀ P' : TauCeti.Place ℂ F, P'.restrict ℂ (RatFunc ℂ) ≠ TauCeti.Place.infty ℂ →
        (TauCeti.Place.differentExponent ℂ (RatFunc ℂ) P' : ℤ) =
          P'.ord (3 * μ ^ 2 + Polynomial.aeval x A)) := by
  let A := monodromyCurveA p q (canonicalH p q r) (canonicalG p q r) (canonicalF p q r) n c t
  let B := monodromyCurveB p q (canonicalH p q r) (canonicalG p q r) (canonicalF p q r) n c t
  let g := spectralCurveMvPoly p q r n c t
  let f : (ℂ[X])[X] := Polynomial.X ^ 3 + Polynomial.C A * Polynomial.X + Polynomial.C B
  have hg_def : g = Polynomial.Bivariate.equivMvPolynomial ℂ f := rfl
  have hf_symm : (Polynomial.Bivariate.equivMvPolynomial ℂ).symm g = f :=
    (Polynomial.Bivariate.equivMvPolynomial ℂ).symm_apply_apply f
  have hmon_f : f.Monic := depressed_cubic_monic A B
  have hmon : ((Polynomial.Bivariate.equivMvPolynomial ℂ).symm g).Monic := by
    rw [hf_symm]; exact hmon_f
  have hdeg_f : ((Polynomial.Bivariate.equivMvPolynomial ℂ).symm g).natDegree = 3 := by
    rw [hf_symm]; exact depressed_cubic_natDegree A B
  let x : F := algebraMap (RatFunc ℂ) F RatFunc.X
  have hx_def : algebraMap (RatFunc ℂ) F (algebraMap ℂ[X] (RatFunc ℂ) Polynomial.X) = x := by
    rw [RatFunc.algebraMap_X]
  have hμ_mv : MvPolynomial.aeval ![x, μ] g = 0 := by
    rw [hg_def, ← hx_def, ← Polynomial.Bivariate.aeval_map_eq_aeval_equivMvPolynomial]
    simp only [f, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_C, Polynomial.aeval_add, Polynomial.aeval_mul, map_pow, Polynomial.aeval_X,
      Polynomial.aeval_C]
    rw [← aeval_ratFunc_X_eq_algebraMap A, ← aeval_ratFunc_X_eq_algebraMap B]
    exact hμ
  have hfin : Module.finrank (RatFunc ℂ) F = 3 :=
    monodromyCurve_finrank_eq_three p q r n c t hirr hgen hμ
  have hF : TauCeti.IsFunctionField ℂ F :=
    TauCeti.IsFunctionField.finite_extension (TauCeti.IsFunctionField.ratFunc ℂ)
  have hex : IsIntegrallyClosedIn ℂ F := TauCeti.isIntegrallyClosedIn_of_isAlgClosed
  have hdeg_place : ∀ P' : TauCeti.Place ℂ F, P'.degree = 1 := fun P' ↦
    TauCeti.Place.degree_eq_one_of_isAlgClosed_of_isFunctionField P' hF
  have hsm : Ideal.span {g, MvPolynomial.pderiv 0 g, MvPolynomial.pderiv 1 g} = ⊤ :=
    spectralCurve_smooth_ideal_eq_top p q r n c t hsq
  have hp1_val : MvPolynomial.aeval ![x, μ] (MvPolynomial.pderiv 1 g) =
      3 * μ ^ 2 + Polynomial.aeval x A := by
    have hf_deriv : Polynomial.derivative f = 3 * Polynomial.X ^ 2 + Polynomial.C A := by
      simp only [f, Polynomial.derivative_add, Polynomial.derivative_pow, Polynomial.derivative_X,
        Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, mul_one, zero_add, add_zero,
        Nat.cast_ofNat, map_ofNat]
    rw [hg_def, Polynomial.Bivariate.pderiv_one_equivMvPolynomial, hf_deriv, ← hx_def,
      ← Polynomial.Bivariate.aeval_map_eq_aeval_equivMvPolynomial]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_C, Polynomial.map_ofNat, Polynomial.aeval_add, Polynomial.aeval_mul, map_pow,
      Polynomial.aeval_X, Polynomial.aeval_C, map_ofNat, RatFunc.algebraMap_X,
      aeval_ratFunc_X_eq_algebraMap]
  have hp1_ne : 3 * μ ^ 2 + Polynomial.aeval x A ≠ 0 := by
    rw [← hp1_val]
    exact TauCeti.aeval_pderiv_one_ne_zero_of_aeval_eq_zero hirr hmon hμ_mv
  have hdiff_fin : ∀ P' : TauCeti.Place ℂ F, P'.restrict ℂ (RatFunc ℂ) ≠ TauCeti.Place.infty ℂ →
      (TauCeti.Place.differentExponent ℂ (RatFunc ℂ) P' : ℤ) =
        P'.ord (3 * μ ^ 2 + Polynomial.aeval x A) := fun P' hP' ↦ by
    have hx_int_rat : (RatFunc.X : RatFunc ℂ) ∈ (P'.restrict ℂ (RatFunc ℂ)).integers := by
      by_contra hnot
      exact hP' (TauCeti.Place.X_notMem_integers_iff_eq_infty.mp hnot)
    have hx_int : x ∈ P'.integers :=
      (TauCeti.Place.mem_integers_restrict_iff ℂ (RatFunc ℂ) P' RatFunc.X).mp hx_int_rat
    rw [← hp1_val]
    exact TauCeti.Place.differentExponent_eq_ord_aeval_pderiv_one RatFunc.transcendental_X
      RatFunc.adjoin_X hsm hmon (by rw [hdeg_f, hfin]) hgen hμ_mv P' hx_int
  exact ⟨hfin, hF, hex, hdeg_place, hp1_ne, hdiff_fin⟩

/-- Existence of a shift parameter `c₀` avoiding the two roots of `c₀^2 - s c₀ + d = 0`. -/
theorem monodromyCurve_infty_shift_exists {n : ℕ} (c : ℕ → ℂ) :
    let s_val : ℂ := c (n + 1) + c (n + 2)
    let d_val : ℂ := c (n + 1) * c (n + 2) - c (n + 3) * c (n + 4)
    ∃ c₀ : ℂ, c₀ ^ 2 - s_val * c₀ + d_val ≠ 0 := by
  intro s_val d_val
  let Qp : ℂ[X] := Polynomial.X ^ 2 - Polynomial.C s_val * Polynomial.X + Polynomial.C d_val
  have hQp_ne : Qp ≠ 0 := fun h0 ↦ by
    have h2 := congrArg (fun q : ℂ[X] ↦ q.coeff 2) h0
    simp [Qp] at h2
  have hcard : Qp.roots.card ≤ 2 := by
    have hle := Polynomial.card_roots' Qp
    have hdeg2 : Qp.natDegree ≤ 2 := by
      dsimp only [Qp]
      calc (Polynomial.X ^ 2 - Polynomial.C s_val * Polynomial.X + Polynomial.C d_val).natDegree
          ≤ max (Polynomial.X ^ 2 - Polynomial.C s_val * Polynomial.X).natDegree
              (Polynomial.C d_val).natDegree := Polynomial.natDegree_add_le _ _
        _ ≤ max (max (Polynomial.X ^ 2 : ℂ[X]).natDegree
              (Polynomial.C s_val * Polynomial.X).natDegree) 0 := by
            gcongr
            · exact Polynomial.natDegree_sub_le _ _
            · exact (Polynomial.natDegree_C _).le
        _ ≤ 2 := by
            have hc : (Polynomial.C s_val * Polynomial.X).natDegree ≤ 1 :=
              (Polynomial.natDegree_C_mul_le s_val Polynomial.X).trans Polynomial.natDegree_X_le
            simp only [Polynomial.natDegree_X_pow]
            omega
    exact hle.trans hdeg2
  have h3 : ({0, 1, 2} : Finset ℂ).card = 3 := by simp
  have hnot : ¬ ({0, 1, 2} : Finset ℂ) ⊆ Qp.roots.toFinset := fun hsub ↦ by
    have := (Finset.card_le_card hsub).trans (Multiset.toFinset_card_le _)
    omega
  obtain ⟨c₀, _, hc₀⟩ := Finset.not_subset.mp hnot
  refine ⟨c₀, fun hev ↦ hc₀ ?_⟩
  rw [Multiset.mem_toFinset, Polynomial.mem_roots hQp_ne, Polynomial.IsRoot.def]
  simpa [Qp, sub_eq_add_neg] using hev

/-- Valuation estimates at `\lambda = \infty` for the normalized shifted cubic coefficients
`a₂ / X^{n+1}`, `a₁ / X^{n+1}`, `a₀ / X^{n+1}` and `X⁻¹`. -/
theorem monodromyCurve_shifted_ratFunc_vals (p q : ℝ → Fin 2 → ℂ) (r : ℝ → ℂ)
    {n : ℕ} (hn : n ≥ 1) (c : ℕ → ℂ) (t : ℝ) :
    let A := monodromyCurveA p q (canonicalH p q r) (canonicalG p q r) (canonicalF p q r) n c t
    let B := monodromyCurveB p q (canonicalH p q r) (canonicalG p q r) (canonicalF p q r) n c t
    let shift : ℂ[X] := Polynomial.C (1 / 3 : ℂ) * monodromyLeadingPoly n c
    let a2 : ℂ[X] := 3 * shift
    let a1 : ℂ[X] := 3 * shift ^ 2 + A
    let a0 : ℂ[X] := shift ^ 3 + A * shift + B
    let s_val : ℂ := c (n + 1) + c (n + 2)
    let d_val : ℂ := c (n + 1) * c (n + 2) - c (n + 3) * c (n + 4)
    let b2_rat : RatFunc ℂ := algebraMap ℂ[X] (RatFunc ℂ) a2 / RatFunc.X ^ (n + 1)
    let b1_rat : RatFunc ℂ := algebraMap ℂ[X] (RatFunc ℂ) a1 / RatFunc.X ^ (n + 1)
    let b0_rat : RatFunc ℂ := algebraMap ℂ[X] (RatFunc ℂ) a0 / RatFunc.X ^ (n + 1)
    let z_rat : RatFunc ℂ := (RatFunc.X : RatFunc ℂ)⁻¹
    ((TauCeti.Place.infty ℂ).valuation (b2_rat - algebraMap ℂ (RatFunc ℂ) 1) < 1 ∧
        b2_rat ∈ (TauCeti.Place.infty ℂ).integers) ∧
      ((TauCeti.Place.infty ℂ).valuation (b1_rat - algebraMap ℂ (RatFunc ℂ) (-s_val)) < 1 ∧
        b1_rat ∈ (TauCeti.Place.infty ℂ).integers) ∧
      ((TauCeti.Place.infty ℂ).valuation (b0_rat - algebraMap ℂ (RatFunc ℂ) d_val) < 1 ∧
        b0_rat ∈ (TauCeti.Place.infty ℂ).integers) ∧
      ((TauCeti.Place.infty ℂ).valuation z_rat < 1 ∧
        z_rat ∈ (TauCeti.Place.infty ℂ).integers) := by
  intro A B shift a2 a1 a0 s_val d_val b2_rat b1_rat b0_rat z_rat
  obtain ⟨ha2_sub, ha1_sub, ha0_sub⟩ := monodromyShiftedCubic_coeffs p q r hn c t
  have hb2 := ratFunc_div_X_pow_sub_C_val_lt_one (p := a2) (a := 1) (m := n + 1) (by
    dsimp only [a2, shift]
    simpa only [map_one, one_mul] using ha2_sub.trans_lt (Nat.lt_succ_self n))
  have hb1 := ratFunc_div_X_pow_sub_C_val_lt_one (p := a1) (a := -s_val) (m := n + 1)
    (ha1_sub.trans_lt (Nat.lt_succ_self n))
  have hb0 := ratFunc_div_X_pow_sub_C_val_lt_one (p := a0) (a := d_val) (m := n + 1)
    (ha0_sub.trans_lt (Nat.lt_succ_self n))
  have hz_val : (TauCeti.Place.infty ℂ).valuation z_rat < 1 := by
    rw [TauCeti.Place.valuation_lt_one_iff_ord_pos _ (inv_ne_zero RatFunc.X_ne_zero),
      TauCeti.Place.ord_infty_inv_X]
    exact zero_lt_one
  exact ⟨hb2, hb1, hb0, hz_val, (TauCeti.Place.mem_integers_iff _).mpr hz_val.le⟩

end Papers.arxiv_2211_12895
