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
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.RatFunc.Defs
public import TauCeti.FieldTheory.FunctionField.Different.Basic
public import TauCeti.FieldTheory.FunctionField.Place.Basic
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Basic
public import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Basic
public import Papers.arxiv_2211_12895.SpectralCurve
public import Papers.arxiv_2211_12895.SpectralCurveFunctionField
public import Papers.arxiv_2211_12895.SpectralCurveGenus

import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Tactic.Ring
import TauCeti.FieldTheory.FunctionField.Basic
import TauCeti.FieldTheory.FunctionField.Different.Derivative
import TauCeti.FieldTheory.FunctionField.Divisor.Basic
import TauCeti.FieldTheory.FunctionField.Place.Degree
import TauCeti.FieldTheory.FunctionField.Place.Extension.Degree
import TauCeti.FieldTheory.FunctionField.Place.Extension.Fibre
import TauCeti.FieldTheory.FunctionField.Place.Extension.Fundamental
import TauCeti.FieldTheory.IntermediateField.Adjoin.Inv

/-!
# Spectral Curve Places Above Infinity

Establishes the local Möbius coordinate `w = (y' - c₀)⁻¹` at `\lambda = \infty` for the trigonal
spectral curve of `arXiv:2211.12895v1`, proving that whenever
`(c_{n+1} - c_{n+2})^2 + 4 c_{n+3} c_{n+4} \neq 0`, the three places over `\lambda = \infty` are
unramified (`e = 1`, `f = 1`, `d = 0`), with `w` integral at all three and having a simple-sheet
zero of order `n + 1` at exactly one place and unit value at the other two, under standard Lean
axioms.

## Main declarations

* `Papers.«arxiv-2211.12895».monodromyCurve_places_above_infty`: local Möbius coordinate `w`,
  unramified 3-sheet decomposition over `\lambda = \infty`, and uniqueness of the zero place.

## Source correspondence

* `manres.tex` (`arXiv:2211.12895v1`), Discussions & conclusions
  (`\label{eq.curve.mu}`–`\label{eq.disc}`, lines 1068–1081): `monodromyCurve_places_above_infty`.
-/

public section

namespace Papers.arxiv_2211_12895

open Complex Matrix Polynomial
open scoped IntermediateField

private lemma cubic_monic {R : Type*} [CommRing R] (a b c : R) :
    (Polynomial.X ^ 3 + Polynomial.C a * Polynomial.X ^ 2 +
      Polynomial.C b * Polynomial.X + Polynomial.C c).Monic := by
  rw [add_assoc, add_assoc]
  refine Polynomial.monic_X_pow_add ((Polynomial.degree_add_le _ _).trans_lt ?_)
  exact max_lt ((Polynomial.degree_C_mul_X_pow_le _ _).trans_lt (by decide))
    ((Polynomial.degree_add_le _ _).trans_lt (max_lt
      ((Polynomial.degree_C_mul_X_le _).trans_lt (by decide))
      (Polynomial.degree_C_le.trans_lt (by decide))))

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

private lemma infty_val_C_mul_lt_one {a : ℂ} {x : RatFunc ℂ}
    (hx : (TauCeti.Place.infty ℂ).valuation x < 1) :
    (TauCeti.Place.infty ℂ).valuation (x * algebraMap ℂ (RatFunc ℂ) a) < 1 := by
  rw [Valuation.map_mul]
  have ha : (TauCeti.Place.infty ℂ).valuation (algebraMap ℂ (RatFunc ℂ) a) ≤ 1 :=
    (TauCeti.Place.infty ℂ).mem_integers_iff.mp (TauCeti.Place.algebraMap_mem_integers _ _)
  calc (TauCeti.Place.infty ℂ).valuation x *
          (TauCeti.Place.infty ℂ).valuation (algebraMap ℂ (RatFunc ℂ) a)
      ≤ (TauCeti.Place.infty ℂ).valuation x * 1 := mul_le_mul_of_nonneg_left ha zero_le
    _ < 1 := by rwa [mul_one]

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

private lemma shifted_coord_transcendental {F : Type*} [Field F] [Algebra ℂ F]
    [Algebra (RatFunc ℂ) F] [IsScalarTower ℂ (RatFunc ℂ) F]
    (hfin : Module.finrank (RatFunc ℂ) F = 3)
    {μ : F} (hgen : (RatFunc ℂ)⟮μ⟯ = ⊤) (shift : ℂ[X]) :
    let x := algebraMap (RatFunc ℂ) F RatFunc.X
    let y' := μ - Polynomial.aeval x shift
    Transcendental ℂ y' := by
  intro x y' halg
  have : Algebra.IsAlgebraic ℂ (ℂ⟮y'⟯) :=
    IntermediateField.isAlgebraic_adjoin_simple halg.isIntegral
  have hboty : ℂ⟮y'⟯ = ⊥ :=
    IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic ℂ⟮y'⟯
  have hy'_mem : y' ∈ (⊥ : IntermediateField ℂ F) := by
    rw [← hboty]; exact IntermediateField.mem_adjoin_simple_self ℂ y'
  obtain ⟨a, ha⟩ := IntermediateField.mem_bot.mp hy'_mem
  have hμ_mem : μ ∈ (⊥ : IntermediateField (RatFunc ℂ) F) := by
    have hμ_eq : μ = algebraMap (RatFunc ℂ) F
        (algebraMap ℂ (RatFunc ℂ) a + algebraMap ℂ[X] (RatFunc ℂ) shift) := by
      rw [map_add, ← IsScalarTower.algebraMap_apply ℂ (RatFunc ℂ) F, ha,
        ← aeval_ratFunc_X_eq_algebraMap shift]
      dsimp only [y', x]; ring
    rw [hμ_eq]
    exact IntermediateField.algebraMap_mem _ _
  have hbot : (RatFunc ℂ)⟮μ⟯ = ⊥ :=
    IntermediateField.adjoin_simple_le_iff.mpr hμ_mem |> le_antisymm <| bot_le
  rw [hgen] at hbot
  have h1 : Module.finrank (RatFunc ℂ) F = 1 := by
    rw [← IntermediateField.finrank_top', hbot, IntermediateField.finrank_bot]
  omega

private lemma above_infty_of_shifted_coord {F : Type*} [Field F] [Algebra ℂ F]
    [Algebra (RatFunc ℂ) F] [IsScalarTower ℂ (RatFunc ℂ) F] [FiniteDimensional (RatFunc ℂ) F]
    (hdeg_place : ∀ P' : TauCeti.Place ℂ F, P'.degree = 1)
    {n : ℕ} {a2 a1 a0 : ℂ[X]} {s_val d_val c₀ : ℂ}
    (hs24 : s_val ^ 2 - 4 * d_val ≠ 0) (hq₀ : c₀ ^ 2 - s_val * c₀ + d_val ≠ 0)
    {x y' : F} (hx_def : x = algebraMap (RatFunc ℂ) F RatFunc.X) (hx0 : x ≠ 0)
    (hy'_eq : y' ^ 3 + Polynomial.aeval x a2 * y' ^ 2 +
      Polynomial.aeval x a1 * y' + Polynomial.aeval x a0 = 0)
    (hy'_ne : y' - algebraMap ℂ F c₀ ≠ 0) (hw_gen : (RatFunc ℂ)⟮(y' - algebraMap ℂ F c₀)⁻¹⟯ = ⊤)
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
    (P' : TauCeti.Place ℂ F) (hP' : P'.restrict ℂ (RatFunc ℂ) = TauCeti.Place.infty ℂ) :
    let w : F := (y' - algebraMap ℂ F c₀)⁻¹
    w ∈ P'.integers ∧
      TauCeti.Place.differentExponent ℂ (RatFunc ℂ) P' = 0 ∧
      TauCeti.Place.ramificationIdx (RatFunc ℂ) P' = 1 ∧
      TauCeti.Place.relativeDegree ℂ (RatFunc ℂ) P' = 1 ∧
      (P'.ord w = 0 ∨ P'.ord w = (n : ℤ) + 1) := by
  intro w
  have hw0 : w ≠ 0 := inv_ne_zero hy'_ne
  let q₀ : ℂ := c₀ ^ 2 - s_val * c₀ + d_val
  let z_rat : RatFunc ℂ := (RatFunc.X : RatFunc ℂ)⁻¹
  let b2_rat : RatFunc ℂ := algebraMap ℂ[X] (RatFunc ℂ) a2 / RatFunc.X ^ (n + 1)
  let b1_rat : RatFunc ℂ := algebraMap ℂ[X] (RatFunc ℂ) a1 / RatFunc.X ^ (n + 1)
  let b0_rat : RatFunc ℂ := algebraMap ℂ[X] (RatFunc ℂ) a0 / RatFunc.X ^ (n + 1)
  have hz_val : (TauCeti.Place.infty ℂ).valuation z_rat < 1 := by
    rw [TauCeti.Place.valuation_lt_one_iff_ord_pos _ (inv_ne_zero RatFunc.X_ne_zero),
      TauCeti.Place.ord_infty_inv_X]
    exact zero_lt_one
  have hz_pow_val : (TauCeti.Place.infty ℂ).valuation (z_rat ^ (n + 1)) < 1 := by
    rw [map_pow]; exact pow_lt_one₀ zero_le hz_val (by omega)
  have hz_int : z_rat ∈ (TauCeti.Place.infty ℂ).integers :=
    (TauCeti.Place.mem_integers_iff _).mpr hz_val.le
  let Q3_rat : RatFunc ℂ :=
    z_rat ^ (n + 1) * algebraMap ℂ (RatFunc ℂ) (c₀ ^ 3) +
      b2_rat * algebraMap ℂ (RatFunc ℂ) (c₀ ^ 2) +
      b1_rat * algebraMap ℂ (RatFunc ℂ) c₀ + b0_rat
  let Q2_rat : RatFunc ℂ :=
    3 * z_rat ^ (n + 1) * algebraMap ℂ (RatFunc ℂ) (c₀ ^ 2) +
      2 * b2_rat * algebraMap ℂ (RatFunc ℂ) c₀ + b1_rat
  let Q1_rat : RatFunc ℂ :=
    3 * z_rat ^ (n + 1) * algebraMap ℂ (RatFunc ℂ) c₀ + b2_rat
  let Q0_rat : RatFunc ℂ := z_rat ^ (n + 1)
  have hQ0_int : Q0_rat ∈ (TauCeti.Place.infty ℂ).integers := pow_mem hz_int _
  have hQ1_val : (TauCeti.Place.infty ℂ).valuation (Q1_rat - algebraMap ℂ (RatFunc ℂ) 1) < 1 := by
    have hrew : Q1_rat - algebraMap ℂ (RatFunc ℂ) 1 =
        z_rat ^ (n + 1) * algebraMap ℂ (RatFunc ℂ) (3 * c₀) +
          (b2_rat - algebraMap ℂ (RatFunc ℂ) 1) := by
      simp only [Q1_rat, map_mul, map_ofNat]; ring
    rw [hrew]
    exact (Valuation.map_add _ _ _).trans_lt (max_lt (infty_val_C_mul_lt_one hz_pow_val) hb2_val.1)
  have hQ1_int : Q1_rat ∈ (TauCeti.Place.infty ℂ).integers :=
    Subring.add_mem _ (Subring.mul_mem _ (Subring.mul_mem _ (ofNat_mem _ 3) (pow_mem hz_int _))
      (TauCeti.Place.algebraMap_mem_integers _ _)) hb2_val.2
  have hQ2_val : (TauCeti.Place.infty ℂ).valuation
      (Q2_rat - algebraMap ℂ (RatFunc ℂ) (2 * c₀ - s_val)) < 1 := by
    have hrew : Q2_rat - algebraMap ℂ (RatFunc ℂ) (2 * c₀ - s_val) =
        z_rat ^ (n + 1) * algebraMap ℂ (RatFunc ℂ) (3 * c₀ ^ 2) +
          (b2_rat - algebraMap ℂ (RatFunc ℂ) 1) * algebraMap ℂ (RatFunc ℂ) (2 * c₀) +
          (b1_rat - algebraMap ℂ (RatFunc ℂ) (-s_val)) := by
      simp only [Q2_rat, map_sub, map_mul, map_one, map_ofNat, map_neg]; ring
    rw [hrew]
    refine (Valuation.map_add _ _ _).trans_lt (max_lt ?_ hb1_val.1)
    exact (Valuation.map_add _ _ _).trans_lt
      (max_lt (infty_val_C_mul_lt_one hz_pow_val) (infty_val_C_mul_lt_one hb2_val.1))
  have hQ2_int : Q2_rat ∈ (TauCeti.Place.infty ℂ).integers := by
    refine Subring.add_mem _ (Subring.add_mem _ ?_ ?_) hb1_val.2
    · exact Subring.mul_mem _ (Subring.mul_mem _ (ofNat_mem _ 3) (pow_mem hz_int _))
        (TauCeti.Place.algebraMap_mem_integers _ _)
    · exact Subring.mul_mem _ (Subring.mul_mem _ (ofNat_mem _ 2) hb2_val.2)
        (TauCeti.Place.algebraMap_mem_integers _ _)
  have hQ3_val : (TauCeti.Place.infty ℂ).valuation (Q3_rat - algebraMap ℂ (RatFunc ℂ) q₀) < 1 := by
    have hrew : Q3_rat - algebraMap ℂ (RatFunc ℂ) q₀ =
        z_rat ^ (n + 1) * algebraMap ℂ (RatFunc ℂ) (c₀ ^ 3) +
          (b2_rat - algebraMap ℂ (RatFunc ℂ) 1) * algebraMap ℂ (RatFunc ℂ) (c₀ ^ 2) +
          (b1_rat - algebraMap ℂ (RatFunc ℂ) (-s_val)) * algebraMap ℂ (RatFunc ℂ) c₀ +
          (b0_rat - algebraMap ℂ (RatFunc ℂ) d_val) := by
      simp only [Q3_rat, q₀, map_add, map_sub, map_mul, map_pow, map_one, map_neg]; ring
    rw [hrew]
    refine (Valuation.map_add _ _ _).trans_lt (max_lt ?_ hb0_val.1)
    refine (Valuation.map_add _ _ _).trans_lt (max_lt ?_ (infty_val_C_mul_lt_one hb1_val.1))
    exact (Valuation.map_add _ _ _).trans_lt
      (max_lt (infty_val_C_mul_lt_one hz_pow_val) (infty_val_C_mul_lt_one hb2_val.1))
  have hq0_val : (TauCeti.Place.infty ℂ).valuation (algebraMap ℂ (RatFunc ℂ) q₀) = 1 := by
    have h0 : algebraMap ℂ (RatFunc ℂ) q₀ ≠ 0 := by simpa using hq₀
    rw [TauCeti.Place.valuation_eq_exp_neg_ord _ h0, TauCeti.Place.ord_algebraMap]; simp
  have hQ3_val_eq : (TauCeti.Place.infty ℂ).valuation Q3_rat = 1 := by
    have hlt : (TauCeti.Place.infty ℂ).valuation (Q3_rat - algebraMap ℂ (RatFunc ℂ) q₀) <
        (TauCeti.Place.infty ℂ).valuation (algebraMap ℂ (RatFunc ℂ) q₀) := by
      rwa [hq0_val]
    have hadd := Valuation.map_add_eq_of_lt_right _ hlt
    rw [sub_add_cancel] at hadd
    exact hadd.trans hq0_val
  have hQ3_ne : Q3_rat ≠ 0 := fun h0 ↦ by simp [h0] at hQ3_val_eq
  have hQ3_ord : (TauCeti.Place.infty ℂ).ord Q3_rat = 0 :=
    ord_eq_zero_of_valuation_eq_one (TauCeti.Place.infty ℂ) hQ3_ne hQ3_val_eq
  have hQ3_int : Q3_rat ∈ (TauCeti.Place.infty ℂ).integers :=
    (TauCeti.Place.mem_integers_iff _).mpr hQ3_val_eq.le
  have hQ3_inv_int : Q3_rat⁻¹ ∈ (TauCeti.Place.infty ℂ).integers := by
    rw [TauCeti.Place.mem_integers_iff_ord_nonneg, TauCeti.Place.ord_inv, hQ3_ord, neg_zero]
  have hw_cubic_rat :
      algebraMap (RatFunc ℂ) F Q3_rat * w ^ 3 +
        algebraMap (RatFunc ℂ) F Q2_rat * w ^ 2 +
        algebraMap (RatFunc ℂ) F Q1_rat * w +
        algebraMap (RatFunc ℂ) F Q0_rat = 0 := by
    have hzw : y' - algebraMap ℂ F c₀ = w⁻¹ := (inv_inv (y' - algebraMap ℂ F c₀)).symm
    have hkey : y' = algebraMap ℂ F c₀ + w⁻¹ := by linear_combination hzw
    have hz_x : algebraMap (RatFunc ℂ) F z_rat = x⁻¹ := by simp [z_rat, hx_def]
    have hb2_x : algebraMap (RatFunc ℂ) F b2_rat = Polynomial.aeval x a2 / x ^ (n + 1) := by
      simp [b2_rat, aeval_ratFunc_X_eq_algebraMap, hx_def]
    have hb1_x : algebraMap (RatFunc ℂ) F b1_rat = Polynomial.aeval x a1 / x ^ (n + 1) := by
      simp [b1_rat, aeval_ratFunc_X_eq_algebraMap, hx_def]
    have hb0_x : algebraMap (RatFunc ℂ) F b0_rat = Polynomial.aeval x a0 / x ^ (n + 1) := by
      simp [b0_rat, aeval_ratFunc_X_eq_algebraMap, hx_def]
    have hmul :
        (algebraMap (RatFunc ℂ) F Q3_rat * w ^ 3 +
          algebraMap (RatFunc ℂ) F Q2_rat * w ^ 2 +
          algebraMap (RatFunc ℂ) F Q1_rat * w +
          algebraMap (RatFunc ℂ) F Q0_rat) =
        (w ^ 3 / x ^ (n + 1)) *
          (y' ^ 3 + Polynomial.aeval x a2 * y' ^ 2 +
            Polynomial.aeval x a1 * y' + Polynomial.aeval x a0) := by
      dsimp only [Q3_rat, Q2_rat, Q1_rat, Q0_rat]
      simp only [map_add, map_mul, map_pow, map_ofNat, hz_x, hb2_x, hb1_x, hb0_x,
        ← IsScalarTower.algebraMap_apply ℂ (RatFunc ℂ) F, inv_pow]
      rw [hkey]
      field_simp [hw0, hx0]
      ring
    rw [hmul, hy'_eq, mul_zero]
  let ψ : (RatFunc ℂ)[X] :=
    Polynomial.X ^ 3 + Polynomial.C (Q2_rat / Q3_rat) * Polynomial.X ^ 2 +
      Polynomial.C (Q1_rat / Q3_rat) * Polynomial.X + Polynomial.C (Q0_rat / Q3_rat)
  have hψ_mon : ψ.Monic := cubic_monic _ _ _
  have hψ_eval : Polynomial.aeval w ψ = 0 := by
    simp only [ψ, map_add, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, map_div₀]
    have hQ3F : algebraMap (RatFunc ℂ) F Q3_rat ≠ 0 :=
      (map_ne_zero (algebraMap (RatFunc ℂ) F)).mpr hQ3_ne
    have hid : w ^ 3 + algebraMap (RatFunc ℂ) F Q2_rat / algebraMap (RatFunc ℂ) F Q3_rat * w ^ 2 +
          algebraMap (RatFunc ℂ) F Q1_rat / algebraMap (RatFunc ℂ) F Q3_rat * w +
          algebraMap (RatFunc ℂ) F Q0_rat / algebraMap (RatFunc ℂ) F Q3_rat =
        (algebraMap (RatFunc ℂ) F Q3_rat)⁻¹ *
          (algebraMap (RatFunc ℂ) F Q3_rat * w ^ 3 +
            algebraMap (RatFunc ℂ) F Q2_rat * w ^ 2 +
            algebraMap (RatFunc ℂ) F Q1_rat * w +
            algebraMap (RatFunc ℂ) F Q0_rat) := by field_simp [hQ3F]
    rw [hid, hw_cubic_rat, mul_zero]
  have hq23_int : Q2_rat / Q3_rat ∈ (TauCeti.Place.infty ℂ).integers := by
    rw [div_eq_mul_inv]; exact Subring.mul_mem _ hQ2_int hQ3_inv_int
  have hq13_int : Q1_rat / Q3_rat ∈ (TauCeti.Place.infty ℂ).integers := by
    rw [div_eq_mul_inv]; exact Subring.mul_mem _ hQ1_int hQ3_inv_int
  have hq03_int : Q0_rat / Q3_rat ∈ (TauCeti.Place.infty ℂ).integers := by
    rw [div_eq_mul_inv]; exact Subring.mul_mem _ hQ0_int hQ3_inv_int
  have hψ_coeff : ∀ i, ψ.coeff i ∈ (TauCeti.Place.infty ℂ).integers := fun i ↦ by
    rcases i with _ | _ | _ | k <;>
      simp [ψ, Polynomial.coeff_X_pow, Polynomial.coeff_C, hq23_int, hq13_int, hq03_int]
    split_ifs <;> simp
  have hR : ∀ r : RatFunc ℂ, r ∈ (TauCeti.Place.infty ℂ).integers →
      algebraMap (RatFunc ℂ) F r ∈ P'.integers := fun r hr ↦
    (TauCeti.Place.mem_integers_restrict_iff ℂ (RatFunc ℂ) P' r).mp (hP'.symm ▸ hr)
  have hw_int : w ∈ P'.integers := by
    let O := (TauCeti.Place.infty ℂ).integers
    let _ : Algebra O F := ((algebraMap (RatFunc ℂ) F).comp O.subtype).toAlgebra
    have hRO : ∀ r : O, algebraMap O F r ∈ P'.integers := fun r ↦ hR r.1 r.2
    let c2O : O := ⟨Q2_rat / Q3_rat, hq23_int⟩
    let c1O : O := ⟨Q1_rat / Q3_rat, hq13_int⟩
    let c0O : O := ⟨Q0_rat / Q3_rat, hq03_int⟩
    let ψO : O[X] :=
      Polynomial.X ^ 3 + Polynomial.C c2O * Polynomial.X ^ 2 +
        Polynomial.C c1O * Polynomial.X + Polynomial.C c0O
    have hψO_mon : ψO.Monic := cubic_monic _ _ _
    have hψO_eval : Polynomial.aeval w ψO = 0 := by
      simp only [ψO, map_add, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
      simpa [ψ, RingHom.algebraMap_toAlgebra, c2O, c1O, c0O] using hψ_eval
    exact TauCeti.Place.mem_integers_of_isIntegral P' hRO ⟨ψO, hψO_mon, hψO_eval⟩
  have hQ3_unit : P'.valuation (algebraMap (RatFunc ℂ) F Q3_rat) = 1 := by
    rw [TauCeti.Place.valuation_algebraMap_restrict ℂ (RatFunc ℂ) P', hP', hQ3_val_eq, one_pow]
  have hQ1_unit : (TauCeti.Place.infty ℂ).valuation Q1_rat = 1 := by
    have hlt : (TauCeti.Place.infty ℂ).valuation (Q1_rat - algebraMap ℂ (RatFunc ℂ) 1) <
        (TauCeti.Place.infty ℂ).valuation (algebraMap ℂ (RatFunc ℂ) 1) := by
      simpa [map_one] using hQ1_val
    simpa [map_one] using Valuation.map_add_eq_of_lt_right _ hlt
  have hQ1_P' : P'.valuation (algebraMap (RatFunc ℂ) F Q1_rat) = 1 := by
    rw [TauCeti.Place.valuation_algebraMap_restrict ℂ (RatFunc ℂ) P', hP', hQ1_unit, one_pow]
  have hdiff0 : TauCeti.Place.differentExponent ℂ (RatFunc ℂ) P' = 0 := by
    refine TauCeti.Place.differentExponent_eq_zero_of_valuation_aeval_derivative_eq_one ℂ
      (RatFunc ℂ) hw_gen hψ_mon (fun i ↦ hP'.symm ▸ hψ_coeff i) hψ_eval ?_
    have hder : Polynomial.aeval w (Polynomial.derivative ψ) =
        3 * w ^ 2 + 2 * (algebraMap (RatFunc ℂ) F (Q2_rat / Q3_rat)) * w +
          algebraMap (RatFunc ℂ) F (Q1_rat / Q3_rat) := by
      simp only [ψ, Polynomial.derivative_pow, Polynomial.derivative_X,
        Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, mul_one, zero_add, add_zero,
        map_add, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, Nat.cast_ofNat,
        map_ofNat]
      ring
    rw [hder]
    have hder_int :
        3 * w ^ 2 + 2 * (algebraMap (RatFunc ℂ) F (Q2_rat / Q3_rat)) * w +
          algebraMap (RatFunc ℂ) F (Q1_rat / Q3_rat) ∈ P'.integers := by
      refine Subring.add_mem _ (Subring.add_mem _ ?_ ?_) ?_
      · exact Subring.mul_mem _ (ofNat_mem _ 3) (pow_mem hw_int _)
      · exact Subring.mul_mem _ (Subring.mul_mem _ (ofNat_mem _ 2) (hR _ hq23_int)) hw_int
      · exact hR _ hq13_int
    by_contra hne
    have hlt : P'.valuation (3 * w ^ 2 + 2 * (algebraMap (RatFunc ℂ) F (Q2_rat / Q3_rat)) * w +
        algebraMap (RatFunc ℂ) F (Q1_rat / Q3_rat)) < 1 :=
      lt_of_le_of_ne (P'.mem_integers_iff.mp hder_int) hne
    have hres_der : IsLocalRing.residue P'.integers ⟨_, hder_int⟩ = 0 :=
      (TauCeti.Place.residue_eq_zero_iff_valuation_lt_one P').mpr hlt
    have hQ3_int' : algebraMap (RatFunc ℂ) F Q3_rat ∈ P'.integers := hR Q3_rat hQ3_int
    have hQ2_int' : algebraMap (RatFunc ℂ) F Q2_rat ∈ P'.integers := hR Q2_rat hQ2_int
    have hQ1_int' : algebraMap (RatFunc ℂ) F Q1_rat ∈ P'.integers := hR Q1_rat hQ1_int
    have hQ0_int' : algebraMap (RatFunc ℂ) F Q0_rat ∈ P'.integers := hR Q0_rat hQ0_int
    let R := P'.ResidueField
    let res := IsLocalRing.residue P'.integers
    have hres_Q3 : res ⟨algebraMap (RatFunc ℂ) F Q3_rat, hQ3_int'⟩ = algebraMap ℂ R q₀ :=
      residue_algebraMap_ratFunc_eq hP' hQ3_val hQ3_int'
    have hres_Q2 : res ⟨algebraMap (RatFunc ℂ) F Q2_rat, hQ2_int'⟩ =
        algebraMap ℂ R (2 * c₀ - s_val) :=
      residue_algebraMap_ratFunc_eq hP' hQ2_val hQ2_int'
    have hres_Q1 : res ⟨algebraMap (RatFunc ℂ) F Q1_rat, hQ1_int'⟩ = algebraMap ℂ R 1 :=
      residue_algebraMap_ratFunc_eq hP' hQ1_val hQ1_int'
    have hres_Q0 : res ⟨algebraMap (RatFunc ℂ) F Q0_rat, hQ0_int'⟩ = 0 := by
      refine (TauCeti.Place.residue_eq_zero_iff_valuation_lt_one P').mpr ?_
      rw [TauCeti.Place.valuation_algebraMap_restrict ℂ (RatFunc ℂ) P', hP']
      exact pow_lt_one₀ zero_le hz_pow_val (TauCeti.Place.ramificationIdx_pos _ _).ne'
    let wbar : R := res ⟨w, hw_int⟩
    have hres_cub : algebraMap ℂ R q₀ * wbar ^ 3 +
        algebraMap ℂ R (2 * c₀ - s_val) * wbar ^ 2 + wbar = 0 := by
      have hcub_int :
          ⟨algebraMap (RatFunc ℂ) F Q3_rat, hQ3_int'⟩ * (⟨w, hw_int⟩ : P'.integers) ^ 3 +
            ⟨algebraMap (RatFunc ℂ) F Q2_rat, hQ2_int'⟩ * (⟨w, hw_int⟩ : P'.integers) ^ 2 +
            ⟨algebraMap (RatFunc ℂ) F Q1_rat, hQ1_int'⟩ * ⟨w, hw_int⟩ +
            ⟨algebraMap (RatFunc ℂ) F Q0_rat, hQ0_int'⟩ = 0 := by
        ext; simpa using hw_cubic_rat
      have h0 := congrArg res hcub_int
      simp only [map_add, map_mul, map_pow, map_zero, hres_Q3, hres_Q2, hres_Q1, map_one,
        one_mul, hres_Q0, add_zero] at h0
      exact h0
    have hres_der' : 3 * algebraMap ℂ R q₀ * wbar ^ 2 +
        2 * algebraMap ℂ R (2 * c₀ - s_val) * wbar + 1 = 0 := by
      have hmul0 : res ⟨algebraMap (RatFunc ℂ) F Q3_rat, hQ3_int'⟩ * res ⟨_, hder_int⟩ = 0 := by
        rw [hres_der, mul_zero]
      have hder_id : ⟨algebraMap (RatFunc ℂ) F Q3_rat, hQ3_int'⟩ * ⟨_, hder_int⟩ =
          3 * ⟨algebraMap (RatFunc ℂ) F Q3_rat, hQ3_int'⟩ * (⟨w, hw_int⟩ : P'.integers) ^ 2 +
            2 * ⟨algebraMap (RatFunc ℂ) F Q2_rat, hQ2_int'⟩ * ⟨w, hw_int⟩ +
            ⟨algebraMap (RatFunc ℂ) F Q1_rat, hQ1_int'⟩ := by
        ext
        have hQ3F : algebraMap (RatFunc ℂ) F Q3_rat ≠ 0 :=
          (map_ne_zero (algebraMap (RatFunc ℂ) F)).mpr hQ3_ne
        change algebraMap (RatFunc ℂ) F Q3_rat *
            (3 * w ^ 2 + 2 * (algebraMap (RatFunc ℂ) F (Q2_rat / Q3_rat)) * w +
              algebraMap (RatFunc ℂ) F (Q1_rat / Q3_rat)) =
          3 * algebraMap (RatFunc ℂ) F Q3_rat * w ^ 2 +
            2 * algebraMap (RatFunc ℂ) F Q2_rat * w + algebraMap (RatFunc ℂ) F Q1_rat
        simp only [map_div₀]
        field_simp [hQ3F]
      rw [← map_mul, hder_id, map_add, map_add, map_mul, map_mul, map_mul, map_mul, map_pow,
        map_ofNat, map_ofNat, hres_Q3, hres_Q2, hres_Q1, map_one] at hmul0
      exact hmul0
    have hcomb : algebraMap ℂ R ((2 * c₀ - s_val) ^ 2 - 4 * q₀) = 0 := by
      by_cases hwbar : wbar = 0
      · rw [hwbar] at hres_der'; simp at hres_der'
      have hquad : algebraMap ℂ R q₀ * wbar ^ 2 +
          algebraMap ℂ R (2 * c₀ - s_val) * wbar + 1 = 0 :=
        mul_left_cancel₀ hwbar <| by linear_combination hres_cub
      have hlin : 2 * algebraMap ℂ R q₀ * wbar + algebraMap ℂ R (2 * c₀ - s_val) = 0 :=
        mul_left_cancel₀ hwbar <| by linear_combination hres_der' - hquad
      rw [map_sub, map_pow, map_mul, map_ofNat]
      linear_combination (2 * algebraMap ℂ R q₀ * wbar + algebraMap ℂ R (2 * c₀ - s_val)) * hlin -
        4 * algebraMap ℂ R q₀ * hquad
    have hsd0 : algebraMap ℂ R (s_val ^ 2 - 4 * d_val) = 0 := by
      rwa [show (2 * c₀ - s_val) ^ 2 - 4 * q₀ = s_val ^ 2 - 4 * d_val by
        dsimp only [q₀]; ring] at hcomb
    exact hs24 ((algebraMap ℂ R).injective (by simpa using hsd0))
  have he1 : TauCeti.Place.ramificationIdx (RatFunc ℂ) P' = 1 := by
    have h1 := TauCeti.Place.ramificationIdx_pos (RatFunc ℂ) P'
    have h2 := TauCeti.Place.ramificationIdx_le_differentExponent_add_one ℂ (RatFunc ℂ) (P' := P')
    omega
  have hf1 : TauCeti.Place.relativeDegree ℂ (RatFunc ℂ) P' = 1 := by
    have hd := TauCeti.Place.degree_eq_degree_restrict_mul_relativeDegree ℂ (RatFunc ℂ) P'
    rw [hdeg_place P', hP', TauCeti.Place.degree_infty, one_mul] at hd
    exact hd.symm
  have hord_w : P'.ord w = 0 ∨ P'.ord w = (n : ℤ) + 1 := by
    have hw_ge : 0 ≤ P'.ord w := (P'.mem_integers_iff_ord_nonneg).mp hw_int
    rcases eq_or_lt_of_le hw_ge with h0 | hpos
    · exact Or.inl h0.symm
    · right
      let T1 : F := algebraMap (RatFunc ℂ) F Q3_rat * w ^ 2 + algebraMap (RatFunc ℂ) F Q2_rat * w
      let T2 : F := algebraMap (RatFunc ℂ) F Q1_rat
      have hT1_val : P'.valuation T1 < 1 := by
        have hw_lt : P'.valuation w < 1 := (P'.valuation_lt_one_iff_ord_pos hw0).mpr hpos
        refine (Valuation.map_add _ _ _).trans_lt (max_lt ?_ ?_)
        · rw [Valuation.map_mul, map_pow, hQ3_unit, one_mul]
          exact pow_lt_one₀ zero_le hw_lt (by decide)
        · rw [Valuation.map_mul]
          exact (mul_le_mul_of_nonneg_right
            (P'.mem_integers_iff.mp (hR Q2_rat hQ2_int)) zero_le).trans_lt
            (by simpa using hw_lt)
      have hT_val : P'.valuation (T1 + T2) = 1 := by
        have hlt : P'.valuation T1 < P'.valuation T2 := by
          rwa [show P'.valuation T2 = 1 from hQ1_P']
        simpa [hQ1_P'] using (Valuation.map_add_eq_of_lt_right _ hlt).trans hQ1_P'
      have hT_ne : T1 + T2 ≠ 0 := fun h0 ↦ by simp [h0] at hT_val
      have hT_ord : P'.ord (T1 + T2) = 0 :=
        ord_eq_zero_of_valuation_eq_one P' hT_ne hT_val
      have hmul_eq : w * (T1 + T2) = -algebraMap (RatFunc ℂ) F Q0_rat := by
        dsimp only [T1, T2]; linear_combination hw_cubic_rat
      have hQ0_ord : P'.ord (algebraMap (RatFunc ℂ) F Q0_rat) = (n : ℤ) + 1 := by
        rw [TauCeti.Place.ord_algebraMap_restrict ℂ (RatFunc ℂ) P' Q0_rat, hP', he1,
          Nat.cast_one, one_mul]
        dsimp only [Q0_rat, z_rat]
        rw [TauCeti.Place.ord_pow, TauCeti.Place.ord_infty_inv_X, mul_one]
        push_cast; ring
      calc P'.ord w
          = P'.ord w + P'.ord (T1 + T2) := by rw [hT_ord, add_zero]
        _ = P'.ord (w * (T1 + T2)) := (P'.ord_mul hw0 hT_ne).symm
        _ = P'.ord (-algebraMap (RatFunc ℂ) F Q0_rat) := by rw [hmul_eq]
        _ = P'.ord (algebraMap (RatFunc ℂ) F Q0_rat) := P'.ord_neg _
        _ = (n : ℤ) + 1 := hQ0_ord
  exact ⟨hw_int, hdiff0, he1, hf1, hord_w⟩

private lemma finrank_over_shifted_coord_le {F : Type*} [Field F] [Algebra ℂ F]
    [Algebra (RatFunc ℂ) F] [IsScalarTower ℂ (RatFunc ℂ) F]
    {n : ℕ} {shift a2 a1 a0 : ℂ[X]} {s_val d_val c₀ : ℂ}
    (ha2_sub : (a2 - Polynomial.X ^ (n + 1)).natDegree ≤ n)
    (ha1_sub : (a1 - Polynomial.C (-s_val) * Polynomial.X ^ (n + 1)).natDegree ≤ n)
    (ha0_sub : (a0 - Polynomial.C d_val * Polynomial.X ^ (n + 1)).natDegree ≤ n)
    {μ x y' : F} (hx_def : x = algebraMap (RatFunc ℂ) F RatFunc.X)
    (hy'_def : y' = μ - Polynomial.aeval x shift)
    (hgen : (RatFunc ℂ)⟮μ⟯ = ⊤) (hy'_trans : Transcendental ℂ y')
    (hy'_eq : y' ^ 3 + Polynomial.aeval x a2 * y' ^ 2 +
      Polynomial.aeval x a1 * y' + Polynomial.aeval x a0 = 0) :
    Module.finrank ℂ⟮(y' - algebraMap ℂ F c₀)⁻¹⟯ F ≤ n + 1 := by
  subst hx_def
  let x : F := algebraMap (RatFunc ℂ) F RatFunc.X
  let w : F := (y' - algebraMap ℂ F c₀)⁻¹
  let L := ℂ⟮w⟯
  have hy'_mem : y' ∈ L := by
    have hw1 : w⁻¹ ∈ L := inv_mem (IntermediateField.mem_adjoin_simple_self ℂ w)
    have hc0_mem : algebraMap ℂ F c₀ ∈ L := IntermediateField.algebraMap_mem L c₀
    have heq : y' = w⁻¹ + algebraMap ℂ F c₀ := by dsimp only [w]; rw [inv_inv]; ring
    rw [heq]; exact add_mem hw1 hc0_mem
  have hLx_top : L⟮x⟯ = ⊤ := by
    refine eq_top_iff.mpr fun z _ ↦ ?_
    have hz_mem : z ∈ ((RatFunc ℂ)⟮μ⟯ : IntermediateField (RatFunc ℂ) F) := by rw [hgen]; trivial
    rw [IntermediateField.mem_adjoin_simple_iff] at hz_mem
    rcases hz_mem with ⟨p1, p2, rfl⟩
    have hrat_mem : ∀ r : RatFunc ℂ, algebraMap (RatFunc ℂ) F r ∈ L⟮x⟯ := fun r ↦ by
      rw [← RatFunc.num_div_denom r, map_div₀]
      have hp_mem : ∀ q : ℂ[X], algebraMap (RatFunc ℂ) F (algebraMap ℂ[X] (RatFunc ℂ) q) ∈ L⟮x⟯ :=
        fun q ↦ by
          rw [← aeval_ratFunc_X_eq_algebraMap q]
          induction q using Polynomial.induction_on' with
          | add a b ha hb => rw [map_add]; exact add_mem ha hb
          | monomial m a =>
            have ha_mem : algebraMap ℂ F a ∈ L⟮x⟯ := by
              rw [IsScalarTower.algebraMap_apply ℂ (↥L) F a]
              exact IntermediateField.algebraMap_mem L⟮x⟯ _
            simpa [← Polynomial.C_mul_X_pow_eq_monomial] using
              mul_mem ha_mem (pow_mem (IntermediateField.mem_adjoin_simple_self L x) m)
      exact div_mem (hp_mem r.num) (hp_mem r.denom)
    have hμ_mem : μ ∈ L⟮x⟯ := by
      have hy'L : y' ∈ L⟮x⟯ := IntermediateField.algebraMap_mem L⟮x⟯ (⟨y', hy'_mem⟩ : L)
      have hsh : Polynomial.aeval x shift ∈ L⟮x⟯ := by
        rw [aeval_ratFunc_X_eq_algebraMap shift]; exact hrat_mem _
      rw [show μ = y' + Polynomial.aeval x shift by rw [hy'_def]; ring]
      exact add_mem hy'L hsh
    have haeval_mem : ∀ q : (RatFunc ℂ)[X], Polynomial.aeval μ q ∈ L⟮x⟯ := fun q ↦ by
      induction q using Polynomial.induction_on' with
      | add a b ha hb => simpa [map_add] using add_mem ha hb
      | monomial m a =>
        simpa [← Polynomial.C_mul_X_pow_eq_monomial] using
          mul_mem (hrat_mem a) (pow_mem hμ_mem m)
    exact div_mem (haeval_mem p1) (haeval_mem p2)
  let yL : L := ⟨y', hy'_mem⟩
  let Px : L[X] :=
    Polynomial.C (yL ^ 3) + (a2.map (algebraMap ℂ L)) * Polynomial.C (yL ^ 2) +
      (a1.map (algebraMap ℂ L)) * Polynomial.C yL + a0.map (algebraMap ℂ L)
  have hPx_deg : Px.natDegree ≤ n + 1 := by
    have ha2_deg : a2.natDegree ≤ n + 1 :=
      (sub_add_cancel a2 (Polynomial.X ^ (n + 1))) ▸ (Polynomial.natDegree_add_le _ _).trans
        (max_le (ha2_sub.trans (by omega)) (Polynomial.natDegree_X_pow_le _))
    have ha1_deg : a1.natDegree ≤ n + 1 :=
      (sub_add_cancel a1 (Polynomial.C (-s_val) * Polynomial.X ^ (n + 1))) ▸
        (Polynomial.natDegree_add_le _ _).trans (max_le (ha1_sub.trans (by omega))
          ((Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_pow_le _)))
    have ha0_deg : a0.natDegree ≤ n + 1 :=
      (sub_add_cancel a0 (Polynomial.C d_val * Polynomial.X ^ (n + 1))) ▸
        (Polynomial.natDegree_add_le _ _).trans (max_le (ha0_sub.trans (by omega))
          ((Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_pow_le _)))
    dsimp only [Px]
    refine (Polynomial.natDegree_add_le _ _).trans
      (max_le ?_ (Polynomial.natDegree_map_le.trans ha0_deg))
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_
      ((Polynomial.natDegree_mul_le.trans (add_le_add (Polynomial.natDegree_map_le.trans ha1_deg)
        (Polynomial.natDegree_C _).le)).trans_eq (add_zero _)))
    exact (Polynomial.natDegree_add_le _ _).trans (max_le (by simp)
      ((Polynomial.natDegree_mul_le.trans (add_le_add (Polynomial.natDegree_map_le.trans ha2_deg)
        (Polynomial.natDegree_C _).le)).trans_eq (add_zero _)))
  have hPx_ne : Px ≠ 0 := fun h0 ↦ by
    have hc_n1 : Px.coeff (n + 1) = 0 := by rw [h0, Polynomial.coeff_zero]
    have ha2_c : a2.coeff (n + 1) = 1 := by
      have hlt : (a2 - Polynomial.X ^ (n + 1)).natDegree < n + 1 :=
        ha2_sub.trans_lt (Nat.lt_succ_self n)
      have h := Polynomial.coeff_eq_zero_of_natDegree_lt hlt
      rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow_self, sub_eq_zero] at h
      exact h
    have ha1_c : a1.coeff (n + 1) = -s_val := by
      have hlt : (a1 - Polynomial.C (-s_val) * Polynomial.X ^ (n + 1)).natDegree < n + 1 :=
        ha1_sub.trans_lt (Nat.lt_succ_self n)
      have h := Polynomial.coeff_eq_zero_of_natDegree_lt hlt
      rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X_pow] at h
      simp only [↓reduceIte, sub_eq_zero] at h
      exact h
    have ha0_c : a0.coeff (n + 1) = d_val := by
      have hlt : (a0 - Polynomial.C d_val * Polynomial.X ^ (n + 1)).natDegree < n + 1 :=
        ha0_sub.trans_lt (Nat.lt_succ_self n)
      have h := Polynomial.coeff_eq_zero_of_natDegree_lt hlt
      rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X_pow] at h
      simp only [↓reduceIte, sub_eq_zero] at h
      exact h
    have hc_val : (Px.coeff (n + 1) : F) =
        y' ^ 2 - algebraMap ℂ F s_val * y' + algebraMap ℂ F d_val := by
      have hC0 : (Polynomial.C (yL ^ 3) : L[X]).coeff (n + 1) = 0 := by
        rw [Polynomial.coeff_C, ite_eq_right]; intro h; omega
      simp only [Px, Polynomial.coeff_add, Polynomial.coeff_mul_C, Polynomial.coeff_map, hC0,
        zero_add, ha2_c, ha1_c, ha0_c, map_one, map_neg, one_mul, pow_two]
      push_cast
      simp only [yL, IsScalarTower.algebraMap_apply ℂ (↥L) F]
      ring
    rw [hc_n1, ZeroMemClass.coe_zero] at hc_val
    apply hy'_trans
    refine ⟨Polynomial.X ^ 2 - Polynomial.C s_val * Polynomial.X + Polynomial.C d_val, ?_, ?_⟩
    · refine Polynomial.Monic.ne_zero ?_
      rw [show Polynomial.X ^ 2 - Polynomial.C s_val * Polynomial.X + Polynomial.C d_val =
          Polynomial.X ^ 2 + (Polynomial.C (-s_val) * Polynomial.X + Polynomial.C d_val) by
        simp [sub_eq_add_neg, add_assoc]]
      refine Polynomial.monic_X_pow_add ?_
      calc (Polynomial.C (-s_val) * Polynomial.X + Polynomial.C d_val).degree
          ≤ max (Polynomial.C (-s_val) * Polynomial.X).degree (Polynomial.C d_val).degree :=
            Polynomial.degree_add_le _ _
        _ ≤ max 1 0 := max_le
            ((Polynomial.degree_C_mul_X_le _).trans (by decide))
            (Polynomial.degree_C_le.trans (by decide))
        _ < (2 : WithBot ℕ) := by decide
    · simpa [sub_eq_add_neg] using hc_val.symm
  have hPx_eval : Polynomial.aeval x Px = 0 := by
    have ha_ev : ∀ q : ℂ[X], Polynomial.aeval x (q.map (algebraMap ℂ L)) = Polynomial.aeval x q :=
      fun q ↦ by rw [Polynomial.aeval_map_algebraMap]
    dsimp only [Px]
    simp only [map_add, map_mul, Polynomial.aeval_C, ha_ev, IntermediateField.algebraMap_apply]
    change y' ^ 3 + Polynomial.aeval x a2 * y' ^ 2 + Polynomial.aeval x a1 * y' +
      Polynomial.aeval x a0 = 0
    exact hy'_eq
  have hx_int : IsIntegral L x := isAlgebraic_iff_isIntegral.mp ⟨Px, hPx_ne, hPx_eval⟩
  have hmin_le : (minpoly L x).natDegree ≤ Px.natDegree :=
    Polynomial.natDegree_le_of_dvd (minpoly.dvd L x hPx_eval) hPx_ne
  rw [← IntermediateField.finrank_top', ← hLx_top, IntermediateField.adjoin.finrank hx_int]
  exact hmin_le.trans hPx_deg

/-- Local Möbius coordinate `w = (y' - c₀)⁻¹` at `\lambda = \infty`: every place above `\infty` is
unramified (`e = 1, f = 1, d = 0`) with `P'.ord w ∈ {0, n + 1}`, `s.card = 3`, and exactly one
place over `\infty` has `0 < P'.ord w`. -/
theorem monodromyCurve_places_above_infty (p q : ℝ → Fin 2 → ℂ) (r : ℝ → ℂ) {n : ℕ} (hn : n ≥ 1)
    (c : ℕ → ℂ) (t : ℝ)
    (hnd : (c (n + 1) - c (n + 2)) ^ 2 + 4 * c (n + 3) * c (n + 4) ≠ 0)
    {F : Type*} [Field F] [Algebra ℂ F] [Algebra (RatFunc ℂ) F] [IsScalarTower ℂ (RatFunc ℂ) F]
    [FiniteDimensional (RatFunc ℂ) F]
    (hirr : Irreducible (spectralCurveMvPoly p q r n c t)) {μ : F}
    (hgen : IntermediateField.adjoin (RatFunc ℂ) {μ} = ⊤)
    (hμ : μ ^ 3 +
      Polynomial.aeval (algebraMap (RatFunc ℂ) F RatFunc.X)
        (monodromyCurveA p q (canonicalH p q r) (canonicalG p q r) (canonicalF p q r) n c t) * μ +
      Polynomial.aeval (algebraMap (RatFunc ℂ) F RatFunc.X)
        (monodromyCurveB p q (canonicalH p q r) (canonicalG p q r) (canonicalF p q r) n c t) = 0)
    (c₀ : ℂ)
    (hq₀ : c₀ ^ 2 - (c (n + 1) + c (n + 2)) * c₀ +
      (c (n + 1) * c (n + 2) - c (n + 3) * c (n + 4)) ≠ 0) :
    let x := algebraMap (RatFunc ℂ) F RatFunc.X
    let y' := μ - Polynomial.aeval x (Polynomial.C (1 / 3 : ℂ) * monodromyLeadingPoly n c)
    let w : F := (y' - algebraMap ℂ F c₀)⁻¹
    y' - algebraMap ℂ F c₀ ≠ 0 ∧
      (∀ P' : TauCeti.Place ℂ F, P'.restrict ℂ (RatFunc ℂ) = TauCeti.Place.infty ℂ →
        w ∈ P'.integers ∧
          TauCeti.Place.differentExponent ℂ (RatFunc ℂ) P' = 0 ∧
          TauCeti.Place.ramificationIdx (RatFunc ℂ) P' = 1 ∧
          TauCeti.Place.relativeDegree ℂ (RatFunc ℂ) P' = 1 ∧
          (P'.ord w = 0 ∨ P'.ord w = (n : ℤ) + 1)) ∧
      (∀ s : Finset (TauCeti.Place ℂ F),
        (∀ P' : TauCeti.Place ℂ F, P' ∈ s ↔ P'.restrict ℂ (RatFunc ℂ) = TauCeti.Place.infty ℂ) →
        s.card = 3 ∧ (s.filter fun P' ↦ 0 < P'.ord w).card = 1) := by
  classical
  let A := monodromyCurveA p q (canonicalH p q r) (canonicalG p q r) (canonicalF p q r) n c t
  let B := monodromyCurveB p q (canonicalH p q r) (canonicalG p q r) (canonicalF p q r) n c t
  let x : F := algebraMap (RatFunc ℂ) F RatFunc.X
  have hx0 : x ≠ 0 := by simp [x, RatFunc.X_ne_zero]
  have hfin : Module.finrank (RatFunc ℂ) F = 3 :=
    monodromyCurve_finrank_eq_three p q r n c t hirr hgen hμ
  have hF : TauCeti.IsFunctionField ℂ F :=
    TauCeti.IsFunctionField.finite_extension (TauCeti.IsFunctionField.ratFunc ℂ)
  have hdeg_place : ∀ P' : TauCeti.Place ℂ F, P'.degree = 1 := fun P' ↦
    TauCeti.Place.degree_eq_one_of_isAlgClosed_of_isFunctionField P' hF
  let shift : ℂ[X] := Polynomial.C (1 / 3 : ℂ) * monodromyLeadingPoly n c
  let a2 : ℂ[X] := 3 * shift
  let a1 : ℂ[X] := 3 * shift ^ 2 + A
  let a0 : ℂ[X] := shift ^ 3 + A * shift + B
  let s_val : ℂ := c (n + 1) + c (n + 2)
  let d_val : ℂ := c (n + 1) * c (n + 2) - c (n + 3) * c (n + 4)
  obtain ⟨ha2_sub, ha1_sub, ha0_sub⟩ := monodromyShiftedCubic_coeffs p q r hn c t
  have hs24 : s_val ^ 2 - 4 * d_val ≠ 0 := by
    dsimp only [s_val, d_val]
    rw [show (c (n + 1) + c (n + 2)) ^ 2 - 4 * (c (n + 1) * c (n + 2) - c (n + 3) * c (n + 4)) =
        (c (n + 1) - c (n + 2)) ^ 2 + 4 * c (n + 3) * c (n + 4) by ring]
    exact hnd
  let y' : F := μ - Polynomial.aeval x shift
  have hy'_eq : y' ^ 3 + Polynomial.aeval x a2 * y' ^ 2 +
      Polynomial.aeval x a1 * y' + Polynomial.aeval x a0 = 0 := by
    have hsub : y' ^ 3 + Polynomial.aeval x a2 * y' ^ 2 + Polynomial.aeval x a1 * y' +
        Polynomial.aeval x a0 = μ ^ 3 + Polynomial.aeval x A * μ + Polynomial.aeval x B := by
      dsimp only [y', a2, a1, a0]
      simp only [map_add, map_mul, map_pow, map_ofNat]
      ring
    rw [hsub]; exact hμ
  have hy'_trans : Transcendental ℂ y' := shifted_coord_transcendental hfin hgen shift
  have hy'_ne : y' - algebraMap ℂ F c₀ ≠ 0 := fun h0 ↦ by
    apply hy'_trans
    rw [sub_eq_zero.mp h0]
    exact isAlgebraic_algebraMap c₀
  let w : F := (y' - algebraMap ℂ F c₀)⁻¹
  have hw0 : w ≠ 0 := inv_ne_zero hy'_ne
  have hw_gen : (RatFunc ℂ)⟮w⟯ = ⊤ := by
    rw [show w = (y' - algebraMap ℂ F c₀)⁻¹ from rfl, TauCeti.IntermediateField.adjoin_simple_inv,
      show y' - algebraMap ℂ F c₀ = y' + algebraMap (RatFunc ℂ) F (-algebraMap ℂ (RatFunc ℂ) c₀)
        by rw [map_neg, ← IsScalarTower.algebraMap_apply ℂ (RatFunc ℂ) F, sub_eq_add_neg],
      IntermediateField.adjoin_simple_add_algebraMap]
    rw [show y' = μ + algebraMap (RatFunc ℂ) F (-algebraMap ℂ[X] (RatFunc ℂ) shift) by
        rw [map_neg, ← aeval_ratFunc_X_eq_algebraMap shift]; dsimp only [y']; ring,
      IntermediateField.adjoin_simple_add_algebraMap, hgen]
  obtain ⟨hb2_val, hb1_val, hb0_val, _⟩ := monodromyCurve_shifted_ratFunc_vals p q r hn c t
  have h_above_infty : ∀ P' : TauCeti.Place ℂ F, P'.restrict ℂ (RatFunc ℂ) = TauCeti.Place.infty ℂ →
      w ∈ P'.integers ∧ TauCeti.Place.differentExponent ℂ (RatFunc ℂ) P' = 0 ∧
        TauCeti.Place.ramificationIdx (RatFunc ℂ) P' = 1 ∧
        TauCeti.Place.relativeDegree ℂ (RatFunc ℂ) P' = 1 ∧
        (P'.ord w = 0 ∨ P'.ord w = (n : ℤ) + 1) :=
    above_infty_of_shifted_coord hdeg_place hs24 hq₀ rfl hx0 hy'_eq hy'_ne hw_gen
      hb2_val hb1_val hb0_val
  have hw_trans : ¬ IsAlgebraic ℂ w := fun halg ↦ hy'_trans <| by
    simpa [w, inv_inv] using halg.inv.add (isAlgebraic_algebraMap c₀)
  have hfin_w_le : Module.finrank ℂ⟮w⟯ F ≤ n + 1 :=
    finrank_over_shifted_coord_le ha2_sub ha1_sub ha0_sub rfl rfl hgen hy'_trans hy'_eq
  refine ⟨hy'_ne, h_above_infty, fun s hs_mem ↦ ?_⟩
  have hs_card : s.card = 3 := by
    have hsum := TauCeti.Place.sum_ramificationIdx_mul_relativeDegree_eq_finrank_of_isSeparable
      ℂ (RatFunc ℂ) (F' := F) (TauCeti.Place.infty ℂ) hs_mem
    have h1 : ∀ P' ∈ s, TauCeti.Place.ramificationIdx (RatFunc ℂ) P' *
        TauCeti.Place.relativeDegree ℂ (RatFunc ℂ) P' = 1 := fun P' hP' ↦ by
      have hh := h_above_infty P' ((hs_mem P').mp hP')
      rw [hh.2.2.1, hh.2.2.2.1, mul_one]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one, hfin] at hsum
    exact hsum
  have hfin_ord_w : ∀ Q' : TauCeti.Place ℂ F, Q' ∉ s → Q'.ord w ≤ 0 := fun Q' hQ' ↦ by
    have hQ'_ne : Q'.restrict ℂ (RatFunc ℂ) ≠ TauCeti.Place.infty ℂ :=
      fun h ↦ hQ' ((hs_mem Q').mpr h)
    have hx_int_rat : (RatFunc.X : RatFunc ℂ) ∈ (Q'.restrict ℂ (RatFunc ℂ)).integers := by
      by_contra hnot
      exact hQ'_ne (TauCeti.Place.X_notMem_integers_iff_eq_infty.mp hnot)
    have hx_int : x ∈ Q'.integers :=
      (TauCeti.Place.mem_integers_restrict_iff ℂ (RatFunc ℂ) Q' RatFunc.X).mp hx_int_rat
    have hy'_int : y' ∈ Q'.integers := by
      have hR : ∀ r : ℂ[X], Polynomial.aeval x r ∈ Q'.integers := fun r ↦ by
        induction r using Polynomial.induction_on' with
        | add p q hp hq => simpa [map_add] using Subring.add_mem _ hp hq
        | monomial m a =>
          simpa [← Polynomial.C_mul_X_pow_eq_monomial] using
            Subring.mul_mem _ (TauCeti.Place.algebraMap_mem_integers Q' a) (pow_mem hx_int m)
      let φy : (ℂ[X])[X] :=
        Polynomial.X ^ 3 + Polynomial.C a2 * Polynomial.X ^ 2 +
          Polynomial.C a1 * Polynomial.X + Polynomial.C a0
      let _ : Algebra ℂ[X] F := (Polynomial.aeval x).toAlgebra
      refine TauCeti.Place.mem_integers_of_isIntegral Q' hR ⟨φy, cubic_monic _ _ _, ?_⟩
      dsimp only [φy]
      simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
        Polynomial.eval₂_X, Polynomial.eval₂_C]
      exact hy'_eq
    have hy'c_int : y' - algebraMap ℂ F c₀ ∈ Q'.integers :=
      Subring.sub_mem _ hy'_int (TauCeti.Place.algebraMap_mem_integers _ _)
    rw [show w = (y' - algebraMap ℂ F c₀)⁻¹ from rfl, Q'.ord_inv]
    have hge : 0 ≤ Q'.ord (y' - algebraMap ℂ F c₀) := Q'.mem_integers_iff_ord_nonneg.mp hy'c_int
    omega
  let w_u : Fˣ := Units.mk0 w hw0
  let s_pos := s.filter fun P' ↦ 0 < P'.ord w
  have hs_pos_card : s_pos.card = 1 := by
    have hdeg_z : TauCeti.Divisor.degree (TauCeti.Divisor.zeros hF w_u) =
        (s_pos.card : ℤ) * ((n : ℤ) + 1) := by
      rw [TauCeti.Divisor.degree_apply_of_isAlgClosed hF]
      have hsupp : (TauCeti.Divisor.zeros hF w_u).support = s_pos := by
        ext P'
        rw [TauCeti.Divisor.mem_support_zeros_iff, Finset.mem_filter, hs_mem]
        refine ⟨fun hpos ↦ ⟨?_, hpos⟩, fun ⟨_, hpos⟩ ↦ hpos⟩
        by_contra hnot
        have hle := hfin_ord_w P' fun hm ↦ hnot ((hs_mem P').mp hm)
        change 0 < P'.ord w at hpos
        omega
      rw [hsupp]
      have hterm : ∀ P' ∈ s_pos, (TauCeti.Divisor.zeros hF w_u) P' = (n : ℤ) + 1 := fun P' hP' ↦ by
        obtain ⟨hP'_s, hpos⟩ := Finset.mem_filter.mp hP'
        change (TauCeti.Divisor.zeros hF w_u).coeff P' = (n : ℤ) + 1
        rw [TauCeti.Divisor.coeff_zeros]
        have hord := (h_above_infty P' ((hs_mem P').mp hP'_s)).2.2.2.2
        rcases hord with h0 | hn1
        · change 0 < P'.ord w at hpos; omega
        · change P'.ord w ⊔ 0 = (n : ℤ) + 1; rw [hn1]; exact max_eq_left (by omega)
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    rw [TauCeti.Divisor.degree_zeros hF w_u hw_trans] at hdeg_z
    change (Module.finrank ℂ⟮w⟯ F : ℤ) = (s_pos.card : ℤ) * ((n : ℤ) + 1) at hdeg_z
    have hpos_fin : 0 < Module.finrank ℂ⟮w⟯ F := by
      have : FiniteDimensional ℂ⟮w⟯ F := hF.finiteDimensional_adjoin hw_trans
      exact Module.finrank_pos
    have hn1_pos : (0 : ℤ) < (n : ℤ) + 1 := by omega
    have hle1 : (s_pos.card : ℤ) * ((n : ℤ) + 1) ≤ 1 * ((n : ℤ) + 1) := by
      rw [one_mul, ← hdeg_z]; exact_mod_cast hfin_w_le
    have hcard_le : s_pos.card ≤ 1 := by
      have := le_of_mul_le_mul_right hle1 hn1_pos; exact_mod_cast this
    have hcard_pos : 0 < s_pos.card := by
      by_contra h0
      have hsc : s_pos.card = 0 := by omega
      rw [hsc, Nat.cast_zero, zero_mul] at hdeg_z
      have hpos_fin_z : (0 : ℤ) < Module.finrank ℂ⟮w⟯ F := by exact_mod_cast hpos_fin
      have h0' : (Module.finrank ℂ⟮w⟯ F : ℤ) = 0 := hdeg_z
      exact absurd h0' hpos_fin_z.ne'
    exact le_antisymm hcard_le hcard_pos
  exact ⟨hs_card, hs_pos_card⟩

end Papers.arxiv_2211_12895
