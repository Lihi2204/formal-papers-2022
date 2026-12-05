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
public import Mathlib.NumberTheory.LocalField.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Ring

import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Eval
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.InfinityPlace.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Lift
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Translation.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Place
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.InfinityPlace.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Hom
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Neg
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.TautologicalPoint
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.VariableChange
import TauCeti.AlgebraicGeometry.EllipticCurve.NormalForms

/-!
# Rational-Function Representations and Point Evaluation of Isogenies

Provides helper lemmas for representing isogenies on short Weierstrass elliptic curves as rational
functions `(P(x)/Q(x), (R(x)/U(x)) · y)`, normalizing polynomial pairs over valuation rings,
evaluating pullbacks at degree-one places via `reductionOfDegreeEqOne_some`, proving
transcendence of non-constant rational functions, counting `x`-coordinate fibers, and determining
the degree of a CM endomorphism from its quadratic equation.
-/

public section

namespace Papers.arxiv_2208_01634

open Polynomial ValuativeRel WeierstrassCurve WeierstrassCurve.Affine IsLocalRing
open scoped WithZero WeierstrassCurve

private lemma algebraMap_poly_eq_aeval {F : Type*} [Field F]
    (W : WeierstrassCurve F) (p : F[X]) :
    algebraMap F[X] W.toAffine.FunctionField p = Polynomial.aeval W.toAffine.genericX p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow,
      Polynomial.aeval_C, Polynomial.aeval_X, ← Polynomial.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply F F[X] W.toAffine.FunctionField,
      W.toAffine.genericX_eq_algebraMap]

private lemma algebraMap_poly_injective {F : Type*} [Field F]
    (W : WeierstrassCurve F) :
    Function.Injective (algebraMap F[X] W.toAffine.FunctionField) := by
  intro p q hpq
  apply sub_eq_zero.mp
  by_contra hne
  have hev : Polynomial.aeval W.toAffine.genericX (p - q) = 0 := by
    rw [← algebraMap_poly_eq_aeval, map_sub, hpq, sub_self]
  exact W.toAffine.transcendental_genericX ⟨p - q, hne, hev⟩

/-- On a short Weierstrass elliptic curve over a field, every element of the function field
decomposes as `f(x) + g(x) · y` with `f, g` ratios of polynomials in `x`. -/
lemma exists_ratFunc_decomp_shortNF {F : Type*} [Field F]
    (W : WeierstrassCurve F) (hshort : W.IsShortNF)
    (z : W.toAffine.FunctionField) :
    ∃ p₁ q₁ p₂ q₂ : F[X], q₁ ≠ 0 ∧ q₂ ≠ 0 ∧
      z = (algebraMap F[X] W.toAffine.FunctionField p₁) /
          (algebraMap F[X] W.toAffine.FunctionField q₁) +
        ((algebraMap F[X] W.toAffine.FunctionField p₂) /
          (algebraMap F[X] W.toAffine.FunctionField q₂)) * W.toAffine.genericY := by
  have ha₁ : W.a₁ = 0 := hshort.a₁
  have ha₂ : W.a₂ = 0 := hshort.a₂
  have ha₃ : W.a₃ = 0 := hshort.a₃
  let polyW : F[X] := X ^ 3 + C W.a₄ * X + C W.a₆
  have hY2 : (AdjoinRoot.root W.toAffine.polynomial) ^ 2 =
      algebraMap F[X] W.toAffine.CoordinateRing polyW := by
    have heq := CoordinateRing.equation_X_root W.toAffine
    rw [Affine.equation_iff] at heq
    change (AdjoinRoot.root W.toAffine.polynomial) ^ 2 +
        algebraMap F _ W.a₁ * AdjoinRoot.of W.toAffine.polynomial X *
          AdjoinRoot.root W.toAffine.polynomial +
        algebraMap F _ W.a₃ * AdjoinRoot.root W.toAffine.polynomial =
      AdjoinRoot.of W.toAffine.polynomial X ^ 3 +
        algebraMap F _ W.a₂ * AdjoinRoot.of W.toAffine.polynomial X ^ 2 +
        algebraMap F _ W.a₄ * AdjoinRoot.of W.toAffine.polynomial X +
        algebraMap F _ W.a₆ at heq
    rw [ha₁, ha₂, ha₃] at heq
    simp only [map_zero, zero_mul, add_zero] at heq
    have h1 : algebraMap F[X] W.toAffine.CoordinateRing polyW =
        AdjoinRoot.of W.toAffine.polynomial X ^ 3 +
          algebraMap F W.toAffine.CoordinateRing W.a₄ * AdjoinRoot.of W.toAffine.polynomial X +
          algebraMap F W.toAffine.CoordinateRing W.a₆ := by
      dsimp [polyW]
      simp [map_add, map_mul, map_pow, AdjoinRoot.algebraMap_eq']
    rw [h1]
    exact heq
  have hcoord : ∀ r : W.toAffine.CoordinateRing, ∃ p q : F[X],
      r = algebraMap F[X] W.toAffine.CoordinateRing p +
        algebraMap F[X] W.toAffine.CoordinateRing q * AdjoinRoot.root W.toAffine.polynomial := by
    intro r
    let b := CoordinateRing.basis W.toAffine
    refine ⟨b.repr r 0, b.repr r 1, ?_⟩
    have hsum := b.sum_repr r
    rw [Fin.sum_univ_two] at hsum
    simpa [b, CoordinateRing.basis_apply, Algebra.smul_def, mul_one] using hsum.symm
  obtain ⟨num, den, hden, rfl⟩ := IsFractionRing.div_surjective (A := W.toAffine.CoordinateRing) z
  obtain ⟨p_n, q_n, hnum⟩ := hcoord num
  obtain ⟨p_d, q_d, hden_eq⟩ := hcoord den
  let d : F[X] := p_d ^ 2 - q_d ^ 2 * polyW
  have hd_ne : d ≠ 0 := by
    intro hd0
    have heq : p_d ^ 2 = q_d ^ 2 * polyW := sub_eq_zero.mp hd0
    have hpoly_deg : polyW.natDegree = 3 := by dsimp [polyW]; compute_degree!
    by_cases hqd : q_d = 0
    · rw [hqd, zero_pow two_ne_zero, zero_mul] at heq
      have hpd : p_d = 0 := pow_eq_zero_iff two_ne_zero |>.mp heq
      rw [hpd, hqd, map_zero, zero_mul, add_zero] at hden_eq
      exact (mem_nonZeroDivisors_iff_ne_zero.mp hden) hden_eq
    · have hpoly0 : polyW ≠ 0 := by
        intro h0; rw [h0] at hpoly_deg; simp at hpoly_deg
      have hpd : p_d ≠ 0 := by
        intro hp0
        rw [hp0, zero_pow two_ne_zero] at heq
        exact (mul_ne_zero (pow_ne_zero 2 hqd) hpoly0) heq.symm
      have hdeg_lhs : (p_d ^ 2).natDegree = 2 * p_d.natDegree := by rw [natDegree_pow]
      have hdeg_rhs : (q_d ^ 2 * polyW).natDegree = 2 * q_d.natDegree + 3 := by
        rw [natDegree_mul (pow_ne_zero 2 hqd) hpoly0, natDegree_pow, hpoly_deg]
      have hdeg_eq := congrArg Polynomial.natDegree heq
      rw [hdeg_lhs, hdeg_rhs] at hdeg_eq
      omega
  let conj_den : W.toAffine.CoordinateRing :=
    algebraMap F[X] W.toAffine.CoordinateRing p_d -
      algebraMap F[X] W.toAffine.CoordinateRing q_d * AdjoinRoot.root W.toAffine.polynomial
  have hmul_den : den * conj_den = algebraMap F[X] W.toAffine.CoordinateRing d := by
    rw [hden_eq]
    dsimp [conj_den, d]
    simp only [map_sub, map_pow, map_mul]
    have hY2' : AdjoinRoot.root W.toAffine.polynomial ^ 2 =
        AdjoinRoot.of W.toAffine.polynomial polyW := by
      simpa only [AdjoinRoot.algebraMap_eq] using hY2
    linear_combination -AdjoinRoot.of W.toAffine.polynomial q_d ^ 2 * hY2'
  have hmul_num : num * conj_den =
      algebraMap F[X] W.toAffine.CoordinateRing (p_n * p_d - q_n * q_d * polyW) +
      algebraMap F[X] W.toAffine.CoordinateRing (q_n * p_d - p_n * q_d) *
        AdjoinRoot.root W.toAffine.polynomial := by
    rw [hnum]
    dsimp [conj_den]
    simp only [map_sub, map_mul]
    have hY2' : AdjoinRoot.root W.toAffine.polynomial ^ 2 =
        AdjoinRoot.of W.toAffine.polynomial polyW := by
      simpa only [AdjoinRoot.algebraMap_eq] using hY2
    linear_combination -AdjoinRoot.of W.toAffine.polynomial q_n *
      AdjoinRoot.of W.toAffine.polynomial q_d * hY2'
  have hd_ff : algebraMap F[X] W.toAffine.FunctionField d ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap_poly_injective W)).mpr hd_ne
  have hconj_ff : algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField conj_den ≠ 0 := by
    intro h0
    have h1 := congrArg (algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField) hmul_den
    rw [map_mul, h0, mul_zero,
      ← IsScalarTower.algebraMap_apply F[X] W.toAffine.CoordinateRing
        W.toAffine.FunctionField] at h1
    exact hd_ff h1.symm
  refine ⟨p_n * p_d - q_n * q_d * polyW, d, q_n * p_d - p_n * q_d, d, hd_ne, hd_ne, ?_⟩
  rw [← mul_div_mul_right _ _ hconj_ff, ← map_mul, ← map_mul, hmul_num, hmul_den, map_add, map_mul,
    add_div, mul_div_right_comm]
  simp only [← IsScalarTower.algebraMap_apply F[X] W.toAffine.CoordinateRing
      W.toAffine.FunctionField,
    genericY_def, CoordinateRing.mk, AdjoinRoot.mk_X]

/-- Rational-function representation of an isogeny on a short Weierstrass curve over a field of
characteristic `≠ 2`: `φ^*(x) = P(x) / Q(x)` and `φ^*(y) = (R(x) / U(x)) · y`. -/
theorem exists_ratFunc_pullback_shortNF {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    (W : WeierstrassCurve F) [W.IsElliptic] (hshort : W.IsShortNF)
    (φ : TauCeti.Isogeny W.toAffine W.toAffine) :
    ∃ P Q R U : F[X], Q ≠ 0 ∧ U ≠ 0 ∧
      φ.fieldPullback W.toAffine.genericX =
        algebraMap F[X] W.toAffine.FunctionField P / algebraMap F[X] W.toAffine.FunctionField Q ∧
      φ.fieldPullback W.toAffine.genericY =
        (algebraMap F[X] W.toAffine.FunctionField R / algebraMap F[X] W.toAffine.FunctionField U) *
          W.toAffine.genericY := by
  have ha₁ : W.toAffine.a₁ = 0 := hshort.a₁
  have ha₃ : W.toAffine.a₃ = 0 := hshort.a₃
  let ι := (TauCeti.Isogeny.negIsogeny W.toAffine).fieldPullback
  have hιX : ι W.toAffine.genericX = W.toAffine.genericX := by
    simp [ι, TauCeti.Isogeny.fieldPullback_negIsogeny_genericX]
  have hιY : ι W.toAffine.genericY = -W.toAffine.genericY := by
    rw [show ι W.toAffine.genericY = -W.toAffine.genericY -
      algebraMap F _ W.toAffine.a₁ * W.toAffine.genericX -
      algebraMap F _ W.toAffine.a₃ from
        TauCeti.Isogeny.fieldPullback_negIsogeny_genericY W.toAffine,
      ha₁, ha₃]
    simp
  have hι_poly : ∀ p : F[X], ι (algebraMap F[X] W.toAffine.FunctionField p) =
      algebraMap F[X] W.toAffine.FunctionField p := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp [map_add, hp, hq]
    | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow,
        ← Polynomial.algebraMap_eq,
        ← IsScalarTower.algebraMap_apply F F[X] W.toAffine.FunctionField,
        AlgHom.commutes]
      have hX_eq : algebraMap F[X] W.toAffine.FunctionField X = W.toAffine.genericX :=
        W.toAffine.genericX_eq_algebraMap.symm
      rw [hX_eq, hιX]
  have hcomm : φ.comp (TauCeti.Isogeny.negIsogeny W.toAffine) =
      (TauCeti.Isogeny.negIsogeny W.toAffine).comp φ := by
    apply TauCeti.Isogeny.Hom.ofIsogeny_injective
    rw [← TauCeti.Isogeny.Hom.ofIsogeny_comp_ofIsogeny,
      ← TauCeti.Isogeny.Hom.ofIsogeny_comp_ofIsogeny]
    have hneg_id : TauCeti.Isogeny.Hom.ofIsogeny (TauCeti.Isogeny.negIsogeny W.toAffine) = -1 := by
      rw [TauCeti.Isogeny.Hom.one_def, TauCeti.Isogeny.Hom.id_def,
        TauCeti.Isogeny.Hom.neg_ofIsogeny, TauCeti.Isogeny.comp_id]
    rw [hneg_id]
    simp [TauCeti.Isogeny.Hom.comp_neg, TauCeti.Isogeny.Hom.neg_comp]
  have hcomm_pb : ∀ z : W.toAffine.FunctionField,
      ι (φ.fieldPullback z) = φ.fieldPullback (ι z) := by
    intro z
    have h1 := congrArg (fun ψ : TauCeti.Isogeny W.toAffine W.toAffine => ψ.fieldPullback z) hcomm
    simpa [ι, TauCeti.Isogeny.comp_fieldPullback] using h1
  obtain ⟨P, Q, p₂, q₂, hQ, hq₂, hXeq⟩ :=
    exists_ratFunc_decomp_shortNF W hshort (φ.fieldPullback W.toAffine.genericX)
  have hX_inv : ι (φ.fieldPullback W.toAffine.genericX) = φ.fieldPullback W.toAffine.genericX := by
    rw [hcomm_pb, hιX]
  rw [hXeq, map_add, map_mul, map_div₀, map_div₀, hι_poly, hι_poly, hι_poly, hι_poly, hιY] at hX_inv
  have h2_ff : (2 : W.toAffine.FunctionField) ≠ 0 := by
    rw [← map_ofNat (algebraMap F W.toAffine.FunctionField) 2]
    exact (map_ne_zero_iff _ (algebraMap F W.toAffine.FunctionField).injective).mpr h2
  have hp2_zero : algebraMap F[X] W.toAffine.FunctionField p₂ /
      algebraMap F[X] W.toAffine.FunctionField q₂ = 0 := by
    have h2mul : (2 : W.toAffine.FunctionField) *
        (algebraMap F[X] W.toAffine.FunctionField p₂ /
          algebraMap F[X] W.toAffine.FunctionField q₂ * W.toAffine.genericY) = 0 := by
      linear_combination -hX_inv
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h2mul).resolve_left h2_ff)).resolve_right
      W.toAffine.genericY_ne_zero
  rw [hp2_zero, zero_mul, add_zero] at hXeq
  obtain ⟨p₁, q₁, R, U, hq₁, hU, hYeq⟩ :=
    exists_ratFunc_decomp_shortNF W hshort (φ.fieldPullback W.toAffine.genericY)
  have hY_anti :
      ι (φ.fieldPullback W.toAffine.genericY) = -φ.fieldPullback W.toAffine.genericY := by
    rw [hcomm_pb, hιY, map_neg]
  rw [hYeq, map_add, map_mul, map_div₀, map_div₀,
    hι_poly, hι_poly, hι_poly, hι_poly, hιY] at hY_anti
  have hp1_zero : algebraMap F[X] W.toAffine.FunctionField p₁ /
      algebraMap F[X] W.toAffine.FunctionField q₁ = 0 := by
    have h2mul : (2 : W.toAffine.FunctionField) *
        (algebraMap F[X] W.toAffine.FunctionField p₁ /
          algebraMap F[X] W.toAffine.FunctionField q₁) = 0 := by
      linear_combination hY_anti
    exact (mul_eq_zero.mp h2mul).resolve_left h2_ff
  rw [hp1_zero, zero_add] at hYeq
  exact ⟨P, Q, R, U, hQ, hU, hXeq, hYeq⟩

/-- Scale a pair of polynomials `(A, B)` over a valued field `L` (`B ≠ 0`) by a nonzero scalar `c`
so that both lie in `𝒪[L][X]` and their reductions to `𝓀[L][X]` are not both `0`. -/
theorem exists_primitive_pair {L : Type*} [Field L] [ValuativeRel L]
    (A B : L[X]) (hB : B ≠ 0) :
    ∃ (P Q : 𝒪[L][X]) (c : L), c ≠ 0 ∧
      P.map (algebraMap 𝒪[L] L) = C c * A ∧
      Q.map (algebraMap 𝒪[L] L) = C c * B ∧
      (P.map (residue 𝒪[L]) ≠ 0 ∨ Q.map (residue 𝒪[L]) ≠ 0) := by
  classical
  let sA : Finset L := A.support.image A.coeff
  let sB : Finset L := B.support.image B.coeff
  let S : Finset L := sA ∪ sB
  have hS_ne : S.Nonempty := by
    obtain ⟨n, hn⟩ := Polynomial.support_nonempty.mpr hB
    exact ⟨B.coeff n, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hn)⟩
  obtain ⟨m, hm_mem, hm_max⟩ := Finset.exists_max_image S (valuation L) hS_ne
  have hm_ne : m ≠ 0 := by
    rcases Finset.mem_union.mp hm_mem with hA | hB'
    · obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hA
      exact Polynomial.mem_support_iff.mp hn
    · obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hB'
      exact Polynomial.mem_support_iff.mp hn
  have hval_le : ∀ x ∈ S, valuation L (m⁻¹ * x) ≤ 1 := by
    intro x hx
    rw [map_mul, map_inv₀]
    have hpos : (0 : _) < valuation L m := zero_lt_iff.mpr ((Valuation.zero_iff _).not.mpr hm_ne)
    rw [inv_mul_le_iff₀ hpos, mul_one]
    exact hm_max x hx
  have hmem_A : ∀ n : ℕ, m⁻¹ * A.coeff n ∈ 𝒪[L] := fun n => by
    by_cases hn : A.coeff n = 0
    · rw [hn, mul_zero]; exact zero_mem _
    · exact (Valuation.mem_integer_iff _ _).mpr
        (hval_le _ (Finset.mem_union_left _
          (Finset.mem_image_of_mem _ (Polynomial.mem_support_iff.mpr hn))))
  have hmem_B : ∀ n : ℕ, m⁻¹ * B.coeff n ∈ 𝒪[L] := fun n => by
    by_cases hn : B.coeff n = 0
    · rw [hn, mul_zero]; exact zero_mem _
    · exact (Valuation.mem_integer_iff _ _).mpr
        (hval_le _ (Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Polynomial.mem_support_iff.mpr hn))))
  let P : 𝒪[L][X] := ∑ n ∈ A.support, monomial n ⟨m⁻¹ * A.coeff n, hmem_A n⟩
  let Q : 𝒪[L][X] := ∑ n ∈ B.support, monomial n ⟨m⁻¹ * B.coeff n, hmem_B n⟩
  have hP_map : P.map (algebraMap 𝒪[L] L) = C m⁻¹ * A := by
    dsimp [P]
    rw [Polynomial.map_sum]
    conv_rhs => rw [A.as_sum_support, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Polynomial.map_monomial, C_mul_monomial]
    rfl
  have hQ_map : Q.map (algebraMap 𝒪[L] L) = C m⁻¹ * B := by
    dsimp [Q]
    rw [Polynomial.map_sum]
    conv_rhs => rw [B.as_sum_support, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Polynomial.map_monomial, C_mul_monomial]
    rfl
  have hprim : P.map (residue 𝒪[L]) ≠ 0 ∨ Q.map (residue 𝒪[L]) ≠ 0 := by
    rcases Finset.mem_union.mp hm_mem with hA | hB'
    · left
      obtain ⟨n, _, hAn⟩ := Finset.mem_image.mp hA
      intro h0
      have hc0 := congrArg (fun p => p.coeff n) h0
      simp only [coeff_map, coeff_zero] at hc0
      have hPn : P.coeff n = 1 := by
        apply Subtype.ext
        have h1 := congrArg (fun p => p.coeff n) hP_map
        simp only [coeff_map, coeff_C_mul] at h1
        change algebraMap 𝒪[L] L (P.coeff n) = 1
        rw [h1, hAn, inv_mul_cancel₀ hm_ne]
      rw [hPn, map_one] at hc0
      exact one_ne_zero hc0
    · right
      obtain ⟨n, _, hBn⟩ := Finset.mem_image.mp hB'
      intro h0
      have hc0 := congrArg (fun p => p.coeff n) h0
      simp only [coeff_map, coeff_zero] at hc0
      have hQn : Q.coeff n = 1 := by
        apply Subtype.ext
        have h1 := congrArg (fun p => p.coeff n) hQ_map
        simp only [coeff_map, coeff_C_mul] at h1
        change algebraMap 𝒪[L] L (Q.coeff n) = 1
        rw [h1, hBn, inv_mul_cancel₀ hm_ne]
      rw [hQn, map_one] at hc0
      exact one_ne_zero hc0
  exact ⟨P, Q, m⁻¹, inv_ne_zero hm_ne, hP_map, hQ_map, hprim⟩

section PointPlaceValuation

variable {F : Type*} [Field F] {W : WeierstrassCurve F} [W.IsElliptic]

omit [W.IsElliptic] in
/-- Valuation-approximation closure under multiplication. -/
lemma val_place_sub_lt_one_mul {w : TauCeti.Place F W.toAffine.FunctionField}
    {f g : W.toAffine.FunctionField} {a b : F}
    (hf : w.valuation (f - algebraMap F _ a) < 1)
    (hg : w.valuation (g - algebraMap F _ b) < 1) :
    w.valuation (f * g - algebraMap F _ (a * b)) < 1 := by
  rw [map_mul]
  have hsplit : f * g - algebraMap F _ a * algebraMap F _ b =
      (f - algebraMap F _ a) * (g - algebraMap F _ b) +
      (f - algebraMap F _ a) * algebraMap F _ b +
      algebraMap F _ a * (g - algebraMap F _ b) := by ring
  rw [hsplit]
  have ha : w.valuation (algebraMap F _ a) ≤ 1 :=
    Valuation.IsTrivialOn.valuation_algebraMap_le_one w.valuation a
  have hb : w.valuation (algebraMap F _ b) ≤ 1 :=
    Valuation.IsTrivialOn.valuation_algebraMap_le_one w.valuation b
  refine w.valuation.map_add_lt (w.valuation.map_add_lt ?_ ?_) ?_
  · rw [map_mul]; exact (mul_le_of_le_one_right' hg.le).trans_lt hf
  · rw [map_mul]; exact (mul_le_of_le_one_right' hb).trans_lt hf
  · rw [map_mul]; exact (mul_le_of_le_one_left' ha).trans_lt hg

/-- At the place `w` of an affine point `(x₀, y₀)`, `A(x) - A(x₀)` has valuation `< 1`. -/
lemma val_pointPlace_poly_sub_eval_lt_one {x₀ y₀ : F} (hpt : W.toAffine.Nonsingular x₀ y₀)
    (A : F[X]) :
    (W.toAffine.pointEquivDegreeOnePlace (.some x₀ y₀ hpt)).1.valuation
      (algebraMap F[X] W.toAffine.FunctionField A -
        algebraMap F W.toAffine.FunctionField (A.eval x₀)) < 1 := by
  set w := (W.toAffine.pointEquivDegreeOnePlace (.some x₀ y₀ hpt)).1
  have hvx : w.valuation (W.toAffine.genericX - algebraMap F W.toAffine.FunctionField x₀) < 1 := by
    dsimp only [w]
    rw [coe_pointEquivDegreeOnePlace_some W.toAffine hpt]
    exact valuation_pointPlace_genericX_sub_lt_one W.toAffine hpt.1
  induction A using Polynomial.induction_on' with
  | add p q hp hq =>
    have hsplit : algebraMap F[X] W.toAffine.FunctionField (p + q) -
        algebraMap F W.toAffine.FunctionField ((p + q).eval x₀) =
        (algebraMap F[X] W.toAffine.FunctionField p -
          algebraMap F W.toAffine.FunctionField (p.eval x₀)) +
        (algebraMap F[X] W.toAffine.FunctionField q -
          algebraMap F W.toAffine.FunctionField (q.eval x₀)) := by
      simp only [map_add, eval_add]; ring
    rw [hsplit]
    exact w.valuation.map_add_lt hp hq
  | monomial n c =>
    have hpow : ∀ k : ℕ, w.valuation (W.toAffine.genericX ^ k -
        algebraMap F W.toAffine.FunctionField (x₀ ^ k)) < 1 := by
      intro k
      induction k with
      | zero => simp
      | succ m ih =>
        rw [pow_succ, pow_succ]
        exact val_place_sub_lt_one_mul ih hvx
    rw [← Polynomial.C_mul_X_pow_eq_monomial, eval_mul, eval_C, eval_pow, eval_X,
      map_mul, map_pow, ← Polynomial.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply F F[X] W.toAffine.FunctionField,
      ← W.toAffine.genericX_eq_algebraMap, map_mul, ← mul_sub, map_mul]
    exact (mul_le_of_le_one_left'
      (Valuation.IsTrivialOn.valuation_algebraMap_le_one w.valuation c)).trans_lt (hpow n)

/-- At the place `w` of an affine point `(x₀, y₀)`, `y - y₀` has valuation `< 1`. -/
lemma val_pointPlace_genericY_sub_lt_one {x₀ y₀ : F} (hpt : W.toAffine.Nonsingular x₀ y₀) :
    (W.toAffine.pointEquivDegreeOnePlace (.some x₀ y₀ hpt)).1.valuation
      (W.toAffine.genericY - algebraMap F W.toAffine.FunctionField y₀) < 1 := by
  rw [coe_pointEquivDegreeOnePlace_some W.toAffine hpt]
  exact valuation_pointPlace_genericY_sub_lt_one W.toAffine hpt.1

omit [W.IsElliptic] in
/-- Valuation-approximation closure under division by a nonzero constant. -/
lemma val_place_sub_lt_one_div {w : TauCeti.Place F W.toAffine.FunctionField}
    {f g : W.toAffine.FunctionField} {a b : F} (hb : b ≠ 0)
    (hf : w.valuation (f - algebraMap F _ a) < 1)
    (hg : w.valuation (g - algebraMap F _ b) < 1) :
    w.valuation (f / g - algebraMap F _ (a / b)) < 1 := by
  have hb1 : w.valuation (algebraMap F _ b) = 1 :=
    Valuation.IsTrivialOn.eq_one (A := F) (v := w.valuation) b hb
  have hg1 : w.valuation g = 1 := by
    have hsum : g = (g - algebraMap F _ b) + algebraMap F _ b := by ring
    rw [hsum, Valuation.map_add_eq_of_lt_right _ (hb1 ▸ hg), hb1]
  have hg_ne : g ≠ 0 := (Valuation.zero_iff _).not.mp (by rw [hg1]; exact one_ne_zero)
  have hb_ne : algebraMap F W.toAffine.FunctionField b ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap F _).injective).mpr hb
  have hdiff : f / g - algebraMap F _ (a / b) =
      ((f - algebraMap F _ a) * algebraMap F _ b -
        algebraMap F _ a * (g - algebraMap F _ b)) / (g * algebraMap F _ b) := by
    rw [map_div₀]; field_simp; ring
  rw [hdiff, map_div₀, map_mul, hg1, hb1, mul_one, div_one]
  refine w.valuation.map_sub_lt ?_ ?_
  · rw [map_mul, hb1, mul_one]; exact hf
  · rw [map_mul]
    have ha : w.valuation (algebraMap F _ a) ≤ 1 :=
      Valuation.IsTrivialOn.valuation_algebraMap_le_one w.valuation a
    exact (mul_le_of_le_one_left' ha).trans_lt hg

/-- General evaluation of `(ofIsogeny φ).pointMap` at an affine point from valuation bounds on the
pulled-back coordinates at the point's degree-one place. -/
theorem pointMap_some_of_val_lt_one [DecidableEq F]
    (φ : TauCeti.Isogeny W.toAffine W.toAffine)
    {x₀ y₀ a b : F} (hpt : W.toAffine.Nonsingular x₀ y₀)
    (ha : (W.toAffine.pointEquivDegreeOnePlace (.some x₀ y₀ hpt)).1.valuation
      (φ.fieldPullback W.toAffine.genericX - algebraMap F _ a) < 1)
    (hb : (W.toAffine.pointEquivDegreeOnePlace (.some x₀ y₀ hpt)).1.valuation
      (φ.fieldPullback W.toAffine.genericY - algebraMap F _ b) < 1) :
    ∃ himg : W.toAffine.Nonsingular a b,
      (TauCeti.Isogeny.Hom.ofIsogeny φ).pointMap (.some x₀ y₀ hpt) = .some a b himg := by
  obtain ⟨hns, htaut_eq⟩ : ∃ hns, (TauCeti.Isogeny.Hom.ofIsogeny φ).tautologicalPoint =
      Point.some (φ.fieldPullback W.toAffine.genericX)
        (φ.fieldPullback W.toAffine.genericY) hns := by
    rw [TauCeti.Isogeny.Hom.tautologicalPoint_ofIsogeny,
      TauCeti.Isogeny.tautologicalPoint_eq_map_genericPoint, genericPoint_eq_some, Point.map_some]
    exact ⟨_, rfl⟩
  have hred := reductionOfDegreeEqOne_some W.toAffine
    (W.toAffine.pointEquivDegreeOnePlace (.some x₀ y₀ hpt)).2 hns ha hb
  have himg : W.toAffine.Nonsingular a b :=
    nonsingular_of_valuation_sub_lt_one W.toAffine
      (W.toAffine.pointEquivDegreeOnePlace (.some x₀ y₀ hpt)).1 hns.1 ha hb
  refine ⟨himg, TauCeti.Isogeny.Hom.pointMap_eq_iff.mpr ?_⟩
  rw [htaut_eq, ← reductionOfDegreeEqOne_eq_iff W.toAffine
    (W.toAffine.pointEquivDegreeOnePlace (.some x₀ y₀ hpt)).2, hred]
  simp [Point.equivBaseChangeSelf_some]

/-- Evaluating a rational-function isogeny on an affine point `P = some x₀ y₀` where denominators
do not vanish computes `φ.pointMap P = some (P(x₀)/Q(x₀)) (R(x₀)/U(x₀) * y₀)`. -/
theorem pointMap_some_of_ratFunc [DecidableEq F]
    (φ : TauCeti.Isogeny W.toAffine W.toAffine)
    {P Q R U : F[X]}
    (hX : φ.fieldPullback W.toAffine.genericX =
      algebraMap F[X] W.toAffine.FunctionField P / algebraMap F[X] W.toAffine.FunctionField Q)
    (hY : φ.fieldPullback W.toAffine.genericY =
      (algebraMap F[X] W.toAffine.FunctionField R / algebraMap F[X] W.toAffine.FunctionField U) *
        W.toAffine.genericY)
    {x₀ y₀ : F} (hpt : W.toAffine.Nonsingular x₀ y₀)
    (hQ0 : Q.eval x₀ ≠ 0) (hU0 : U.eval x₀ ≠ 0) :
    ∃ himg : W.toAffine.Nonsingular (P.eval x₀ / Q.eval x₀) (R.eval x₀ / U.eval x₀ * y₀),
      (TauCeti.Isogeny.Hom.ofIsogeny φ).pointMap (.some x₀ y₀ hpt) =
        .some (P.eval x₀ / Q.eval x₀) (R.eval x₀ / U.eval x₀ * y₀) himg :=
  pointMap_some_of_val_lt_one φ hpt
    (by
      rw [hX]
      exact val_place_sub_lt_one_div hQ0
        (val_pointPlace_poly_sub_eval_lt_one hpt P) (val_pointPlace_poly_sub_eval_lt_one hpt Q))
    (by
      rw [hY]
      exact val_place_sub_lt_one_mul
        (val_place_sub_lt_one_div hU0
          (val_pointPlace_poly_sub_eval_lt_one hpt R) (val_pointPlace_poly_sub_eval_lt_one hpt U))
        (val_pointPlace_genericY_sub_lt_one hpt))

end PointPlaceValuation

/-- A non-constant ratio of polynomials `P / Q` in the function field of an elliptic curve is
transcendental over the base field `F`. -/
theorem transcendental_div_of_not_const {F : Type*} [Field F]
    {W : WeierstrassCurve F} {P Q : F[X]} (hQ : Q ≠ 0)
    (hnc : ∀ c : F, P ≠ C c * Q) :
    Transcendental F (algebraMap F[X] W.toAffine.FunctionField P /
      algebraMap F[X] W.toAffine.FunctionField Q) := by
  classical
  set fX := algebraMap F[X] W.toAffine.FunctionField P / algebraMap F[X] W.toAffine.FunctionField Q
  have hQ_ff : algebraMap F[X] W.toAffine.FunctionField Q ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap_poly_injective W)).mpr hQ
  intro halg
  obtain ⟨poly, hpoly_ne, hpoly_eval⟩ := halg
  set g := EuclideanDomain.gcd P Q with hg_def
  have hg_ne : g ≠ 0 :=
    fun h0 => hQ (zero_dvd_iff.mp (h0 ▸ EuclideanDomain.gcd_dvd_right P Q))
  obtain ⟨P', hP'⟩ := EuclideanDomain.gcd_dvd_left P Q
  obtain ⟨Q', hQ'⟩ := EuclideanDomain.gcd_dvd_right P Q
  rw [← hg_def] at hP' hQ'
  have hQ'_ne : Q' ≠ 0 := fun h0 => hQ (by rw [hQ', h0, mul_zero])
  have hcop : IsCoprime P' Q' := by
    have hbez : g = P * EuclideanDomain.gcdA P Q + Q * EuclideanDomain.gcdB P Q :=
      EuclideanDomain.gcd_eq_gcd_ab P Q
    refine ⟨EuclideanDomain.gcdA P Q, EuclideanDomain.gcdB P Q, ?_⟩
    apply mul_left_cancel₀ hg_ne
    linear_combination -hbez - EuclideanDomain.gcdA P Q * hP' - EuclideanDomain.gcdB P Q * hQ'
  have hrat_eq : fX = algebraMap F[X] W.toAffine.FunctionField P' /
      algebraMap F[X] W.toAffine.FunctionField Q' := by
    dsimp [fX]
    rw [hP', hQ', map_mul, map_mul]
    have hg_ff : algebraMap F[X] W.toAffine.FunctionField g ≠ 0 :=
      (map_ne_zero_iff _ (algebraMap_poly_injective W)).mpr hg_ne
    exact mul_div_mul_left _ _ hg_ff
  obtain ⟨poly', hpoly'_ne, hpoly'_0, hpoly'_eval⟩ :
      ∃ q : F[X], q ≠ 0 ∧ q.coeff 0 ≠ 0 ∧ Polynomial.aeval fX q = 0 := by
    have : ∀ n : ℕ, ∀ q : F[X], q.natDegree ≤ n → q ≠ 0 → Polynomial.aeval fX q = 0 →
        ∃ q' : F[X], q' ≠ 0 ∧ q'.coeff 0 ≠ 0 ∧ Polynomial.aeval fX q' = 0 := by
      intro n
      induction n with
      | zero =>
        intro q hdeg hne hev
        refine ⟨q, hne, ?_, hev⟩
        rw [Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hdeg)] at hne ⊢
        simpa using hne
      | succ m ih =>
        intro q hdeg hne hev
        by_cases h0 : q.coeff 0 = 0
        · obtain ⟨q₁, hq₁⟩ : X ∣ q := Polynomial.X_dvd_iff.mpr h0
          have hq₁_ne : q₁ ≠ 0 := fun h => hne (by rw [hq₁, h, mul_zero])
          have hq₁_deg : q₁.natDegree ≤ m := by
            have := Polynomial.natDegree_mul X_ne_zero hq₁_ne
            rw [← hq₁, natDegree_X] at this; omega
          have hq₁_ev : Polynomial.aeval fX q₁ = 0 := by
            rw [hq₁, map_mul, aeval_X] at hev
            refine (mul_eq_zero.mp hev).resolve_left ?_
            intro hf0
            have hP0 : P = 0 := by
              have := (div_eq_zero_iff.mp hf0).resolve_right hQ_ff
              exact (map_eq_zero_iff _ (algebraMap_poly_injective W)).mp this
            exact hnc 0 (by simp [hP0])
          exact ih q₁ hq₁_deg hq₁_ne hq₁_ev
        · exact ⟨q, hne, h0, hev⟩
    exact this poly.natDegree poly le_rfl hpoly_ne hpoly_eval
  let d := poly'.natDegree
  have hsum_zero : ∑ i ∈ Finset.range (d + 1), C (poly'.coeff i) * P' ^ i * Q' ^ (d - i) = 0 := by
    apply algebraMap_poly_injective W
    rw [map_zero, map_sum]
    have hQ'_ff : algebraMap F[X] W.toAffine.FunctionField Q' ≠ 0 :=
      (map_ne_zero_iff _ (algebraMap_poly_injective W)).mpr hQ'_ne
    have hev := congrArg (fun z => z * algebraMap F[X] W.toAffine.FunctionField Q' ^ d) hpoly'_eval
    rw [zero_mul, Polynomial.aeval_eq_sum_range, Finset.sum_mul] at hev
    rw [← hev]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi_le : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [map_mul, map_mul, map_pow, map_pow, hrat_eq, ← Polynomial.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply F F[X] W.toAffine.FunctionField, Algebra.smul_def, div_pow]
    have hpow : algebraMap F[X] W.toAffine.FunctionField Q' ^ d =
        algebraMap F[X] W.toAffine.FunctionField Q' ^ i *
        algebraMap F[X] W.toAffine.FunctionField Q' ^ (d - i) := by
      rw [← pow_add, Nat.add_sub_of_le hi_le]
    rw [hpow]; field_simp [hQ'_ff]
  have hdvd_Q' : Q' ∣ C (poly'.leadingCoeff) * P' ^ d := by
    have hsplit : C (poly'.coeff d) * P' ^ d * Q' ^ (d - d) =
        -(∑ i ∈ Finset.range d, C (poly'.coeff i) * P' ^ i * Q' ^ (d - i)) := by
      rw [Finset.sum_range_succ] at hsum_zero
      exact eq_neg_of_add_eq_zero_right hsum_zero
    rw [Nat.sub_self, pow_zero, mul_one] at hsplit
    change Q' ∣ C (poly'.coeff d) * P' ^ d
    rw [hsplit]
    apply dvd_neg.mpr
    refine Finset.dvd_sum fun i hi => ?_
    have hi_lt : i < d := Finset.mem_range.mp hi
    exact dvd_mul_of_dvd_right (dvd_pow_self Q' (by omega)) _
  have hQ'_unit : IsUnit Q' := by
    have h1 : Q' ∣ C (poly'.leadingCoeff) :=
      hcop.symm.pow_right.dvd_of_dvd_mul_right (by simpa [mul_comm] using hdvd_Q')
    exact isUnit_of_dvd_unit h1
      (isUnit_C.mpr (isUnit_iff_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hpoly'_ne)))
  have hdvd_P' : P' ∣ C (poly'.coeff 0) * Q' ^ d := by
    have hsplit : C (poly'.coeff 0) * P' ^ 0 * Q' ^ (d - 0) =
        -(∑ i ∈ Finset.range d, C (poly'.coeff (i + 1)) * P' ^ (i + 1) * Q' ^ (d - (i + 1))) := by
      rw [Finset.sum_range_succ'] at hsum_zero
      exact eq_neg_of_add_eq_zero_right hsum_zero
    simp only [pow_zero, mul_one, Nat.sub_zero] at hsplit
    rw [hsplit]
    apply dvd_neg.mpr
    refine Finset.dvd_sum fun i _ => ?_
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self P' (Nat.succ_ne_zero i)) _) _
  have hP'_unit : IsUnit P' := by
    have h1 : P' ∣ C (poly'.coeff 0) :=
      hcop.pow_right.dvd_of_dvd_mul_right (by simpa [mul_comm] using hdvd_P')
    exact isUnit_of_dvd_unit h1 (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hpoly'_0))
  obtain ⟨a', ha'⟩ := Polynomial.isUnit_iff.mp hP'_unit
  obtain ⟨b', hb'⟩ := Polynomial.isUnit_iff.mp hQ'_unit
  apply hnc (a' / b')
  rw [hP', hQ', ← ha'.2, ← hb'.2]
  have hcb : C (a' / b') * C b' = C a' := by
    rw [← map_mul, div_mul_cancel₀ _ hb'.1.ne_zero]
  linear_combination -g * hcb

/-- On a short Weierstrass curve, any injective map `f` from a finite set `S` into `W(F)` has at
most `2` non-infinity points in `S` mapping to any given `x`-coordinate `c`. -/
theorem card_x_fiber_le_two {α F : Type*} [Field F] [DecidableEq F]
    {W : WeierstrassCurve F} (hshort : W.IsShortNF)
    (S : Finset α) (f : α → W.toAffine.Point) (hf : Set.InjOn f (S : Set α)) (c : F) :
    (S.filter (fun T => f T ≠ 0 ∧ (f T).xCoord = c)).card ≤ 2 := by
  classical
  have hcard_img : ((S.filter (fun T => f T ≠ 0 ∧ (f T).xCoord = c)).image f).card =
      (S.filter (fun T => f T ≠ 0 ∧ (f T).xCoord = c)).card :=
    Finset.card_image_of_injOn (hf.mono fun T hT => (Finset.mem_filter.mp hT).1)
  rw [← hcard_img]
  let polyY : F[X] := X ^ 2 - C (c ^ 3 + W.a₄ * c + W.a₆)
  have hpolyY_deg : polyY.natDegree = 2 := by dsimp [polyY]; compute_degree!
  have hpolyY_ne : polyY ≠ 0 := by
    intro h0; rw [h0, natDegree_zero] at hpolyY_deg; omega
  have hroots_le : polyY.roots.card ≤ 2 :=
    (Polynomial.card_roots' polyY).trans hpolyY_deg.le
  have hinj_y : Set.InjOn Point.yCoord
      ((S.filter (fun T => f T ≠ 0 ∧ (f T).xCoord = c)).image f : Set W.toAffine.Point) := by
    intro P₁ hP₁ P₂ hP₂ hy
    obtain ⟨T₁, hT₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hP₁)
    obtain ⟨T₂, hT₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hP₂)
    have h1 := (Finset.mem_filter.mp hT₁).2
    have h2 := (Finset.mem_filter.mp hT₂).2
    cases hP1 : f T₁ with
    | zero => exact (h1.1 hP1).elim
    | some x₁ y₁ hn₁ =>
      cases hP2 : f T₂ with
      | zero => exact (h2.1 hP2).elim
      | some x₂ y₂ hn₂ =>
        rw [hP1] at h1 hy; rw [hP2] at h2 hy
        simp only [Point.xCoord_some, Point.yCoord_some] at h1 h2 hy
        subst hy
        have hx : x₁ = x₂ := h1.2.trans h2.2.symm
        subst hx; rfl
  have hsub_roots :
      ((S.filter (fun T => f T ≠ 0 ∧ (f T).xCoord = c)).image f).image Point.yCoord ⊆
        polyY.roots.toFinset := by
    intro y hy
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hP
    have h1 := (Finset.mem_filter.mp hT).2
    cases hP_eq : f T with
    | zero => exact (h1.1 hP_eq).elim
    | some x y hn =>
      rw [hP_eq, Point.xCoord_some] at h1
      rw [Point.yCoord_some, Multiset.mem_toFinset, Polynomial.mem_roots hpolyY_ne,
        Polynomial.IsRoot]
      have heq := (Affine.equation_iff ..).mp hn.1
      change y ^ 2 + W.a₁ * x * y + W.a₃ * y = x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆ at heq
      rw [hshort.a₁, hshort.a₂, hshort.a₃, h1.2] at heq
      simp only [zero_mul, add_zero] at heq
      simp only [polyY, eval_sub, eval_pow, eval_X, eval_C]
      linear_combination heq
  calc ((S.filter (fun T => f T ≠ 0 ∧ (f T).xCoord = c)).image f).card
      = (((S.filter (fun T => f T ≠ 0 ∧ (f T).xCoord = c)).image f).image Point.yCoord).card :=
        (Finset.card_image_of_injOn hinj_y).symm
    _ ≤ polyY.roots.toFinset.card := Finset.card_le_card hsub_roots
    _ ≤ polyY.roots.card := Multiset.toFinset_card_le _
    _ ≤ 2 := hroots_le

/-- At most `2 * A.natDegree` non-infinity points of `S` have `A.eval (f T).xCoord = 0`. -/
theorem card_eval_zero_le_two_mul_natDegree {α F : Type*} [Field F] [DecidableEq F]
    {W : WeierstrassCurve F} (hshort : W.IsShortNF)
    (S : Finset α) (f : α → W.toAffine.Point) (hf : Set.InjOn f (S : Set α))
    {A : F[X]} (hA : A ≠ 0) :
    (S.filter (fun T => f T ≠ 0 ∧ A.eval (f T).xCoord = 0)).card ≤ 2 * A.natDegree := by
  classical
  have hsub : S.filter (fun T => f T ≠ 0 ∧ A.eval (f T).xCoord = 0) ⊆
      A.roots.toFinset.biUnion (fun c => S.filter (fun T => f T ≠ 0 ∧ (f T).xCoord = c)) := by
    intro T hT
    obtain ⟨hTS, hf0, hAe⟩ := Finset.mem_filter.mp hT
    exact Finset.mem_biUnion.mpr ⟨(f T).xCoord,
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hA).mpr hAe),
      Finset.mem_filter.mpr ⟨hTS, hf0, rfl⟩⟩
  calc (S.filter (fun T => f T ≠ 0 ∧ A.eval (f T).xCoord = 0)).card
      ≤ (A.roots.toFinset.biUnion (fun c => S.filter (fun T => f T ≠ 0 ∧ (f T).xCoord = c))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ c ∈ A.roots.toFinset, (S.filter (fun T => f T ≠ 0 ∧ (f T).xCoord = c)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _c ∈ A.roots.toFinset, 2 :=
        Finset.sum_le_sum fun c _ => card_x_fiber_le_two hshort S f hf c
    _ = A.roots.toFinset.card * 2 := by simp
    _ ≤ A.roots.card * 2 := Nat.mul_le_mul_right 2 (Multiset.toFinset_card_le _)
    _ ≤ A.natDegree * 2 := Nat.mul_le_mul_right 2 (Polynomial.card_roots' A)
    _ = 2 * A.natDegree := mul_comm _ _

/-- If `E` is an elliptic curve in short normal form over a field `F` of characteristic `≠ 2, 3`
and `φ : Hom E E` satisfies `φ² - t φ + p = 0` with `p ≥ 5` prime and `t² < 4p`, then
`φ.degree = p`. -/
theorem degree_eq_prime_of_cm_quad {F : Type*} [Field F]
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (W : WeierstrassCurve F) [W.IsElliptic] (hshort : W.IsShortNF)
    {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) {t : ℤ} (ht : t ^ 2 < 4 * (p : ℤ))
    (φ : TauCeti.Isogeny.Hom W.toAffine W.toAffine)
    (hφ : φ ^ 2 - t • φ + (p : ℤ) • 1 = 0) :
    φ.degree = p := by
  have _ : W.IsShortNF := hshort
  have hprod : φ * (t • 1 - φ) = (p : ℤ) • 1 := by
    have h1 : φ * (t • 1 - φ) = -(φ ^ 2 - t • φ) := by
      rw [mul_sub, mul_smul_comm, mul_one, sq]; abel
    have h2' : -(φ ^ 2 - t • φ) = (p : ℤ) • 1 :=
      eq_of_sub_eq_zero (by rw [← neg_zero, ← hφ]; abel)
    exact h1.trans h2'
  have hdeg_mul : φ.degree * (t • 1 - φ).degree = p ^ 2 := by
    have h1 := congrArg TauCeti.Isogeny.Hom.degree hprod
    rw [TauCeti.Isogeny.Hom.mul_def, TauCeti.Isogeny.Hom.degree_comp,
      TauCeti.Isogeny.Hom.degree_zsmul, TauCeti.Isogeny.Hom.one_def,
      TauCeti.Isogeny.Hom.degree_id, mul_one] at h1
    simpa [Int.natAbs_natCast] using h1
  have hsq_zsmul : ∀ (a : ℤ) (x : TauCeti.Isogeny.Hom W.toAffine W.toAffine),
      (a • x) ^ 2 = a ^ 2 • x ^ 2 := by
    intro a x
    rw [sq, smul_mul_assoc, mul_smul_comm, ← mul_zsmul, ← sq, ← sq]
  have hnot_one : ∀ ψ : TauCeti.Isogeny.Hom W.toAffine W.toAffine,
      ψ ^ 2 - t • ψ + (p : ℤ) • 1 = 0 → ψ.degree ≠ 1 := by
    intro ψ hψ hdeg1
    have hψ_ne : ψ ≠ 0 := by rintro rfl; simp at hdeg1
    let g := TauCeti.Isogeny.Hom.toIsogeny hψ_ne
    have hg_deg : g.degree = 1 := by
      rw [← TauCeti.Isogeny.Hom.degree_ofIsogeny, TauCeti.Isogeny.Hom.ofIsogeny_toIsogeny]
      exact hdeg1
    obtain ⟨C, hC_smul, hC_eq⟩ :=
      TauCeti.Isogeny.exists_variableChangeIsogeny_eq_of_degree_eq_one g hg_deg
    have hC_self : C • W = W := by
      exact WeierstrassCurve.ext
        (congrArg WeierstrassCurve.a₁ hC_smul)
        (congrArg WeierstrassCurve.a₂ hC_smul)
        (congrArg WeierstrassCurve.a₃ hC_smul)
        (congrArg WeierstrassCurve.a₄ hC_smul)
        (congrArg WeierstrassCurve.a₆ hC_smul)
    have _ : (C • W).IsShortNF := by rwa [hC_self]
    have hC_mk : C = ⟨C.u, 0, 0, 0⟩ :=
      C.eq_mk_u_of_isShortNF W (.of_ne_zero h2) (.of_ne_zero h3)
    have hu_pow : (C.u : F) ^ 4 = 1 ∨ (C.u : F) ^ 6 = 1 := by
      have ha4 := WeierstrassCurve.variableChange_a₄_of_isShortNF W C (.of_ne_zero h2)
      have ha6 := WeierstrassCurve.variableChange_a₆_of_isShortNF W C (.of_ne_zero h2)
        (.of_ne_zero h3)
      rw [hC_self] at ha4 ha6
      by_cases h4 : W.a₄ ≠ 0
      · left
        have h1 : (C.u : F) ^ 4 * W.a₄ = W.a₄ := by
          have h2' := congrArg (fun x => (C.u : F) ^ 4 * x) ha4
          have hu4 : (C.u : F) ^ 4 ≠ 0 := pow_ne_zero 4 C.u.ne_zero
          simp only [Units.val_inv_eq_inv_val, inv_pow] at h2'
          rw [← mul_assoc, mul_inv_cancel₀ hu4, one_mul] at h2'
          exact h2'
        exact mul_right_cancel₀ h4 (by simpa using h1)
      · right
        push Not at h4
        have h6 : W.a₆ ≠ 0 := by
          intro h6
          apply W.isUnit_Δ.ne_zero
          rw [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
            WeierstrassCurve.b₆, WeierstrassCurve.b₈, hshort.a₁, hshort.a₂,
            hshort.a₃, h4, h6]
          ring
        have h1 : (C.u : F) ^ 6 * W.a₆ = W.a₆ := by
          have h2' := congrArg (fun x => (C.u : F) ^ 6 * x) ha6
          have hu6 : (C.u : F) ^ 6 ≠ 0 := pow_ne_zero 6 C.u.ne_zero
          simp only [Units.val_inv_eq_inv_val, inv_pow] at h2'
          rw [← mul_assoc, mul_inv_cancel₀ hu6, one_mul] at h2'
          exact h2'
        exact mul_right_cancel₀ h6 (by simpa using h1)
    have hpow_mk : ∀ (u : Fˣ) (n : ℕ),
        (⟨u, 0, 0, 0⟩ : VariableChange F) ^ n = ⟨u ^ n, 0, 0, 0⟩ := by
      intro u n
      induction n with
      | zero => rw [pow_zero, pow_zero]; rfl
      | succ k ih => rw [pow_succ, ih, pow_succ]; ext <;> simp [VariableChange.mul_def]
    have hψ_eq : ψ = ((TauCeti.Isogeny.Hom.autGroupToUnits W.toAffine ⟨C, hC_self⟩ : _ˣ) :
        TauCeti.Isogeny.Hom W.toAffine W.toAffine) := by
      rw [TauCeti.Isogeny.Hom.coe_autGroupToUnits]
      have hg_eq : TauCeti.Isogeny.Hom.ofIsogeny g = ψ :=
        TauCeti.Isogeny.Hom.ofIsogeny_toIsogeny hψ_ne
      rw [← hg_eq, ← hC_eq]
    have hψ_pow : ψ ^ 4 = 1 ∨ ψ ^ 6 = 1 := by
      have hC46 : (⟨C, hC_self⟩ : W.autGroup) ^ 4 = 1 ∨ (⟨C, hC_self⟩ : W.autGroup) ^ 6 = 1 := by
        rcases hu_pow with h4 | h6
        · left; apply Subtype.ext; change C ^ 4 = 1; rw [hC_mk, hpow_mk]
          ext
          · exact h4
          · rfl
          · rfl
          · rfl
        · right; apply Subtype.ext; change C ^ 6 = 1; rw [hC_mk, hpow_mk]
          ext
          · exact h6
          · rfl
          · rfl
          · rfl
      rcases hC46 with h4 | h6
      · left
        have := congrArg (fun x : W.autGroup =>
          ((TauCeti.Isogeny.Hom.autGroupToUnits W.toAffine x : _ˣ) :
            TauCeti.Isogeny.Hom W.toAffine W.toAffine)) h4
        simpa [← hψ_eq, map_pow, Units.val_pow_eq_pow_val] using this
      · right
        have := congrArg (fun x : W.autGroup =>
          ((TauCeti.Isogeny.Hom.autGroupToUnits W.toAffine x : _ˣ) :
            TauCeti.Isogeny.Hom W.toAffine W.toAffine)) h6
        simpa [← hψ_eq, map_pow, Units.val_pow_eq_pow_val] using this
    have hzsmul_inj : ∀ k : ℤ, k • (1 : TauCeti.Isogeny.Hom W.toAffine W.toAffine) = 0 → k = 0 := by
      intro k hk; rw [zsmul_eq_mul, mul_one] at hk; exact Int.cast_eq_zero.mp hk
    have hquad_alt :
        (ψ - 1 = 0) ∨ (ψ + 1 = 0) ∨ (ψ ^ 2 + 1 = 0) ∨
        (ψ ^ 2 + ψ + 1 = 0) ∨ (ψ ^ 2 - ψ + 1 = 0) := by
      rcases hψ_pow with h4 | h6
      · have hfac : (ψ - 1) * (ψ + 1) * (ψ ^ 2 + 1) = 0 := by
          have : (ψ - 1) * (ψ + 1) * (ψ ^ 2 + 1) = ψ ^ 4 - 1 := by noncomm_ring
          rw [this, h4, sub_self]
        rcases mul_eq_zero.mp hfac with h12 | h3'
        · rcases mul_eq_zero.mp h12 with h1' | h2'
          · exact Or.inl h1'
          · exact Or.inr (Or.inl h2')
        · exact Or.inr (Or.inr (Or.inl h3'))
      · have hfac : (ψ - 1) * (ψ + 1) * (ψ ^ 2 + ψ + 1) * (ψ ^ 2 - ψ + 1) = 0 := by
          have : (ψ - 1) * (ψ + 1) * (ψ ^ 2 + ψ + 1) * (ψ ^ 2 - ψ + 1) = ψ ^ 6 - 1 := by
            noncomm_ring
          rw [this, h6, sub_self]
        rcases mul_eq_zero.mp hfac with h123 | h4'
        · rcases mul_eq_zero.mp h123 with h12 | h3'
          · rcases mul_eq_zero.mp h12 with h1' | h2'
            · exact Or.inl h1'
            · exact Or.inr (Or.inl h2')
          · exact Or.inr (Or.inr (Or.inr (Or.inl h3')))
        · exact Or.inr (Or.inr (Or.inr (Or.inr h4')))
    rcases hquad_alt with h1 | h2' | h3' | h4' | h5'
    · have hψ1 : ψ = 1 := sub_eq_zero.mp h1
      rw [hψ1, one_pow] at hψ
      have := hzsmul_inj (1 - t + (p : ℤ)) (by rw [add_zsmul, sub_zsmul, one_zsmul]; exact hψ)
      nlinarith
    · have hψm1 : ψ = -1 := eq_neg_of_add_eq_zero_left h2'
      rw [hψm1, neg_one_sq, smul_neg, sub_neg_eq_add] at hψ
      have := hzsmul_inj (1 + t + (p : ℤ)) (by rw [add_zsmul, add_zsmul, one_zsmul]; exact hψ)
      nlinarith
    · have hlin : t • ψ = ((p : ℤ) - 1) • (1 : TauCeti.Isogeny.Hom W.toAffine W.toAffine) := by
        rw [eq_neg_of_add_eq_zero_left h3'] at hψ
        rw [sub_zsmul, one_zsmul]
        exact eq_of_sub_eq_zero (by rw [← neg_zero, ← hψ]; abel)
      have hsq : ((p : ℤ) - 1) ^ 2 • (1 : TauCeti.Isogeny.Hom W.toAffine W.toAffine) +
          t ^ 2 • 1 = 0 := by
        have h1 : (t • ψ) ^ 2 + t ^ 2 • 1 = 0 := by
          rw [hsq_zsmul, ← smul_add, h3', smul_zero]
        rw [hlin, hsq_zsmul, one_pow] at h1
        exact h1
      have := hzsmul_inj (((p : ℤ) - 1) ^ 2 + t ^ 2) (by rw [add_zsmul]; exact hsq)
      nlinarith
    · have hlin : (t + 1) • ψ =
          ((p : ℤ) - 1) • (1 : TauCeti.Isogeny.Hom W.toAffine W.toAffine) := by
        have hψ2 : ψ ^ 2 = -ψ - 1 := eq_of_sub_eq_zero (by rw [← h4']; abel)
        rw [hψ2] at hψ
        rw [add_zsmul, one_zsmul, sub_zsmul, one_zsmul]
        exact eq_of_sub_eq_zero (by rw [← neg_zero, ← hψ]; abel)
      have hsq : (((t + 1) • ψ) ^ 2 + (t + 1) • ((t + 1) • ψ) + (t + 1) ^ 2 • 1) = 0 := by
        rw [hsq_zsmul, ← mul_zsmul, ← sq, ← smul_add, ← smul_add, h4', smul_zero]
      rw [hlin, hsq_zsmul, one_pow, ← mul_zsmul] at hsq
      have := hzsmul_inj (((p : ℤ) - 1) ^ 2 + (t + 1) * ((p : ℤ) - 1) + (t + 1) ^ 2)
        (by rw [add_zsmul, add_zsmul]; exact hsq)
      nlinarith
    · have hlin : (t - 1) • ψ =
          ((p : ℤ) - 1) • (1 : TauCeti.Isogeny.Hom W.toAffine W.toAffine) := by
        have hψ2 : ψ ^ 2 = ψ - 1 := eq_of_sub_eq_zero (by rw [← h5']; abel)
        rw [hψ2] at hψ
        rw [sub_zsmul, one_zsmul, sub_zsmul, one_zsmul]
        exact eq_of_sub_eq_zero (by rw [← neg_zero, ← hψ]; abel)
      have hsq : (((t - 1) • ψ) ^ 2 - (t - 1) • ((t - 1) • ψ) + (t - 1) ^ 2 • 1) = 0 := by
        rw [hsq_zsmul, ← mul_zsmul, ← sq, ← smul_sub, ← smul_add, h5', smul_zero]
      rw [hlin, hsq_zsmul, one_pow, ← mul_zsmul] at hsq
      have := hzsmul_inj (((p : ℤ) - 1) ^ 2 - (t - 1) * ((p : ℤ) - 1) + (t - 1) ^ 2)
        (by rw [add_zsmul, sub_zsmul]; exact hsq)
      nlinarith
  have hdvd : φ.degree ∣ p ^ 2 := ⟨(t • 1 - φ).degree, hdeg_mul.symm⟩
  rw [Nat.dvd_prime_pow hp] at hdvd
  obtain ⟨k, hk_le, hdeg_k⟩ := hdvd
  interval_cases k
  · exact (hnot_one φ hφ (by simpa using hdeg_k)).elim
  · simpa using hdeg_k
  · exfalso
    have hother : (t • 1 - φ).degree = 1 := by
      rw [hdeg_k] at hdeg_mul
      exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2) (by simpa using hdeg_mul)
    have hother_quad : (t • 1 - φ) ^ 2 - t • (t • 1 - φ) + (p : ℤ) • 1 = 0 := by
      have h1 : (t • (1 : TauCeti.Isogeny.Hom W.toAffine W.toAffine) - φ) ^ 2 =
          (t ^ 2) • 1 - (2 * t) • φ + φ ^ 2 := by
        rw [sq, sub_mul, mul_sub, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul,
          smul_mul_assoc, one_mul, mul_smul_comm, mul_one, ← mul_zsmul, ← sq, ← sq,
          show (2 * t) • φ = t • φ + t • φ by rw [two_mul, add_zsmul]]
        abel
      rw [h1, smul_sub, ← mul_zsmul, ← sq]
      have h2 : (t ^ 2 • (1 : TauCeti.Isogeny.Hom W.toAffine W.toAffine) - (2 * t) • φ + φ ^ 2) -
          (t ^ 2 • 1 - t • φ) + (p : ℤ) • 1 = φ ^ 2 - t • φ + (p : ℤ) • 1 := by
        rw [show (2 * t) • φ = t • φ + t • φ by rw [two_mul, add_zsmul]]
        abel
      rw [h2, hφ]
    exact hnot_one (t • 1 - φ) hother_quad hother

/-- Given polynomials `P, Q, R, U ∈ F[X]` satisfying the short-Weierstrass rational-function
identity over `F`, the pair `(P(x)/Q(x), (R(x)/U(x)) · y)` lies on the curve over its function
field. -/
theorem equation_ratFunc_of_poly_id {F : Type*} [Field F]
    (E : WeierstrassCurve F) (hE : E.IsShortNF) {P Q R U : F[X]}
    (hQ : algebraMap F[X] E.toAffine.FunctionField Q ≠ 0)
    (hU : algebraMap F[X] E.toAffine.FunctionField U ≠ 0)
    (hid : (X ^ 3 + C E.a₄ * X + C E.a₆) * R ^ 2 * Q ^ 3 =
      U ^ 2 * (P ^ 3 + C E.a₄ * P * Q ^ 2 + C E.a₆ * Q ^ 3)) :
    (E.toAffine⁄E.toAffine.FunctionField).toAffine.Equation
      (algebraMap F[X] E.toAffine.FunctionField P / algebraMap F[X] E.toAffine.FunctionField Q)
      ((algebraMap F[X] E.toAffine.FunctionField R / algebraMap F[X] E.toAffine.FunctionField U) *
        E.toAffine.genericY) := by
  rw [Affine.equation_baseChange_iff]
  have heq_src := (Affine.equation_baseChange_iff ..).mp E.toAffine.equation_genericX_genericY
  have ha1 : E.toAffine.a₁ = 0 := hE.a₁
  have ha2 : E.toAffine.a₂ = 0 := hE.a₂
  have ha3 : E.toAffine.a₃ = 0 := hE.a₃
  rw [ha1, ha2, ha3] at heq_src ⊢
  simp only [map_zero, zero_mul, add_zero] at heq_src ⊢
  have hpoly_ff := congrArg (algebraMap F[X] E.toAffine.FunctionField) hid
  simp only [map_mul, map_add, map_pow, ← Polynomial.algebraMap_eq,
    ← IsScalarTower.algebraMap_apply F F[X] E.toAffine.FunctionField,
    ← E.toAffine.genericX_eq_algebraMap] at hpoly_ff
  rw [← heq_src] at hpoly_ff
  field_simp [hQ, hU]
  linear_combination hpoly_ff

/-- If a non-constant rational-function map `(P(x)/Q(x), (R(x)/U(x)) · y)` on a short Weierstrass
elliptic curve `E / F` had `deg P ≤ deg Q`, then its limit at infinity would be a 2-torsion point
`(c, 0)` of `E`, and composing with translation by `(c, 0)` would yield an isogeny `E → E` with
explicit pullback formulas. -/
theorem exists_translated_isogeny_of_deg_le {F : Type*} [Field F]
    (E : WeierstrassCurve F) [E.IsElliptic] (hE : E.IsShortNF)
    {P Q R U : F[X]} (hQ : Q ≠ 0) (hU : U ≠ 0)
    (hPQ : ∀ c : F, P ≠ C c * Q) (hle : P.natDegree ≤ Q.natDegree)
    (hf_eq : (E.toAffine⁄E.toAffine.FunctionField).toAffine.Equation
      (algebraMap F[X] E.toAffine.FunctionField P / algebraMap F[X] E.toAffine.FunctionField Q)
      ((algebraMap F[X] E.toAffine.FunctionField R / algebraMap F[X] E.toAffine.FunctionField U) *
        E.toAffine.genericY)) :
    let fX : E.toAffine.FunctionField :=
      algebraMap F[X] E.toAffine.FunctionField P / algebraMap F[X] E.toAffine.FunctionField Q
    let fY : E.toAffine.FunctionField :=
      (algebraMap F[X] E.toAffine.FunctionField R / algebraMap F[X] E.toAffine.FunctionField U) *
        E.toAffine.genericY
    ∃ (c : F) (_ : E.toAffine.Nonsingular c 0) (ψ_tr : TauCeti.Isogeny E.toAffine E.toAffine),
      let cc := algebraMap F E.toAffine.FunctionField c
      ψ_tr.fieldPullback E.toAffine.genericX = (fY / (fX - cc)) ^ 2 - fX - cc ∧
      ψ_tr.fieldPullback E.toAffine.genericY =
        -((fY / (fX - cc)) * (((fY / (fX - cc)) ^ 2 - fX - cc) - fX) + fY) := by
  classical
  let fX : E.toAffine.FunctionField :=
    algebraMap F[X] E.toAffine.FunctionField P / algebraMap F[X] E.toAffine.FunctionField Q
  let fY : E.toAffine.FunctionField :=
    (algebraMap F[X] E.toAffine.FunctionField R / algebraMap F[X] E.toAffine.FunctionField U) *
      E.toAffine.genericY
  have halg_inj := algebraMap_poly_injective E
  have hQ_ff : algebraMap F[X] E.toAffine.FunctionField Q ≠ 0 := (map_ne_zero_iff _ halg_inj).mpr hQ
  have hfX_trans : Transcendental F fX := transcendental_div_of_not_const hQ hPQ
  let c : F := if P.natDegree = Q.natDegree then P.leadingCoeff / Q.leadingCoeff else 0
  have hsub_ne : P - C c * Q ≠ 0 := fun h0 => hPQ c (sub_eq_zero.mp h0)
  have hsub_lt : (P - C c * Q).natDegree < Q.natDegree := by
    by_cases heq : P.natDegree = Q.natDegree
    · have hc_eq : c = P.leadingCoeff / Q.leadingCoeff := by simp [c, heq]
      have hQlead : Q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ
      have hP_ne : P ≠ 0 := fun h0 => hPQ 0 (by simp [h0])
      have hc0 : c ≠ 0 := by
        rw [hc_eq]; exact div_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hP_ne) hQlead
      have hdeg_cQ : (C c * Q).natDegree = Q.natDegree := Polynomial.natDegree_C_mul hc0
      have hlead_eq : P.leadingCoeff = (C c * Q).leadingCoeff := by
        rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hc_eq, div_mul_cancel₀ _ hQlead]
      have hlt := Polynomial.degree_sub_lt_left (by
        rw [Polynomial.degree_eq_natDegree hP_ne,
          Polynomial.degree_eq_natDegree (mul_ne_zero (C_ne_zero.mpr hc0) hQ), heq, hdeg_cQ])
        hP_ne hlead_eq
      rw [Polynomial.degree_eq_natDegree hsub_ne, Polynomial.degree_eq_natDegree hP_ne,
        Nat.cast_lt] at hlt
      rwa [heq] at hlt
    · have hc_eq : c = 0 := by simp [c, heq]
      rw [hc_eq, map_zero, zero_mul, sub_zero]; exact lt_of_le_of_ne hle heq
  let cc : E.toAffine.FunctionField := algebraMap F E.toAffine.FunctionField c
  have hval_fX_sub : E.toAffine.infinityPlace (fX - cc) < 1 := by
    have hdiff : fX - cc = algebraMap F[X] E.toAffine.FunctionField (P - C c * Q) /
        algebraMap F[X] E.toAffine.FunctionField Q := by
      dsimp only [fX, cc]
      rw [map_sub, map_mul, ← Polynomial.algebraMap_eq,
        ← IsScalarTower.algebraMap_apply F F[X] E.toAffine.FunctionField]
      field_simp [hQ_ff]
    rw [hdiff, map_div₀, E.toAffine.infinityPlace_algebraMap_polynomial hsub_ne,
      E.toAffine.infinityPlace_algebraMap_polynomial hQ,
      ← WithZero.exp_sub, ← WithZero.exp_zero, WithZero.exp_lt_exp]
    omega
  have hval_fX_le : E.toAffine.infinityPlace fX ≤ 1 := by
    rw [← sub_add_cancel fX cc]
    exact E.toAffine.infinityPlace.map_add_le hval_fX_sub.le
      (Valuation.IsTrivialOn.valuation_algebraMap_le_one E.toAffine.infinityPlace c)
  have hY_sq : fY ^ 2 = fX ^ 3 + algebraMap F E.toAffine.FunctionField E.a₄ * fX +
      algebraMap F E.toAffine.FunctionField E.a₆ := by
    have h := (Affine.equation_baseChange_iff ..).mp hf_eq
    have ha1 : E.toAffine.a₁ = 0 := hE.a₁
    have ha2 : E.toAffine.a₂ = 0 := hE.a₂
    have ha3 : E.toAffine.a₃ = 0 := hE.a₃
    rw [ha1, ha2, ha3] at h; simpa using h
  have hcub_zero : c ^ 3 + E.a₄ * c + E.a₆ = 0 := by
    by_contra hcub_ne
    have hval_rhs : E.toAffine.infinityPlace (fX ^ 3 +
        algebraMap F E.toAffine.FunctionField E.a₄ * fX +
        algebraMap F E.toAffine.FunctionField E.a₆) = 1 := by
      have hdecomp : fX ^ 3 + algebraMap F E.toAffine.FunctionField E.a₄ * fX +
            algebraMap F E.toAffine.FunctionField E.a₆ =
          (fX - cc) * (fX ^ 2 + fX * cc + cc ^ 2 + algebraMap F _ E.a₄) +
            algebraMap F E.toAffine.FunctionField (c ^ 3 + E.a₄ * c + E.a₆) := by
        simp only [cc, map_add, map_mul, map_pow]; ring
      rw [hdecomp]
      have hconst1 : E.toAffine.infinityPlace
          (algebraMap F E.toAffine.FunctionField (c ^ 3 + E.a₄ * c + E.a₆)) = 1 :=
        Valuation.IsTrivialOn.eq_one (A := F) (v := E.toAffine.infinityPlace) _ hcub_ne
      have hrest_lt : E.toAffine.infinityPlace
          ((fX - cc) * (fX ^ 2 + fX * cc + cc ^ 2 + algebraMap F _ E.a₄)) < 1 := by
        rw [map_mul]
        have hcc := Valuation.IsTrivialOn.valuation_algebraMap_le_one E.toAffine.infinityPlace c
        have ha' := Valuation.IsTrivialOn.valuation_algebraMap_le_one E.toAffine.infinityPlace E.a₄
        have hfac_le : E.toAffine.infinityPlace
            (fX ^ 2 + fX * cc + cc ^ 2 + algebraMap F _ E.a₄) ≤ 1 :=
          E.toAffine.infinityPlace.map_add_le
            (E.toAffine.infinityPlace.map_add_le
              (E.toAffine.infinityPlace.map_add_le
                (by rw [map_pow]; exact pow_le_one₀ zero_le hval_fX_le)
                (by rw [map_mul]; exact mul_le_one' hval_fX_le hcc))
              (by rw [map_pow]; exact pow_le_one₀ zero_le hcc)) ha'
        exact (mul_le_of_le_one_right' hfac_le).trans_lt hval_fX_sub
      rw [Valuation.map_add_eq_of_lt_right _ (hconst1 ▸ hrest_lt), hconst1]
    have hR_ne : R ≠ 0 := by
      intro hR0; have hfY0 : fY = 0 := by simp [fY, hR0]
      rw [← hY_sq, hfY0, zero_pow two_ne_zero, map_zero] at hval_rhs; exact zero_ne_one hval_rhs
    have hfY_val : E.toAffine.infinityPlace fY =
        WithZero.exp (2 * (R.natDegree : ℤ) - 2 * (U.natDegree : ℤ) + 3) := by
      dsimp only [fY]
      rw [map_mul, map_div₀, E.toAffine.infinityPlace_algebraMap_polynomial hR_ne,
        E.toAffine.infinityPlace_algebraMap_polynomial hU,
        E.toAffine.infinityPlace_genericY, ← WithZero.exp_sub, ← WithZero.exp_add]
    have hsq_val : E.toAffine.infinityPlace (fY ^ 2) = 1 := by rwa [hY_sq]
    rw [map_pow, hfY_val, ← WithZero.exp_nsmul, ← WithZero.exp_zero, WithZero.exp_inj] at hsq_val
    simp only [nsmul_eq_mul] at hsq_val
    omega
  have hQ₀_eq : E.toAffine.Equation c 0 := by
    rw [Affine.equation_iff]
    change 0 ^ 2 + E.a₁ * c * 0 + E.a₃ * 0 = c ^ 3 + E.a₂ * c ^ 2 + E.a₄ * c + E.a₆
    rw [hE.a₁, hE.a₂, hE.a₃]; linear_combination -hcub_zero
  have hQ₀_ns : E.toAffine.Nonsingular c 0 := E.toAffine.equation_iff_nonsingular.mp hQ₀_eq
  let Q₀ : E.toAffine.Point := .some c 0 hQ₀_ns
  let pull := functionFieldLift hf_eq hfX_trans
  let τQ := translation E.toAffine (Point.equivBaseChangeSelf E.toAffine Q₀)
  have h3c_ne : 3 * c ^ 2 + E.a₄ ≠ 0 := by
    have hder := (Affine.nonsingular_iff' ..).mp hQ₀_ns |>.2
    change E.toAffine.a₁ * 0 - (3 * c ^ 2 + 2 * E.toAffine.a₂ * c + E.toAffine.a₄) ≠ 0 ∨
      2 * 0 + E.toAffine.a₁ * c + E.toAffine.a₃ ≠ 0 at hder
    have ha1 : E.toAffine.a₁ = 0 := hE.a₁
    have ha2 : E.toAffine.a₂ = 0 := hE.a₂
    have ha3 : E.toAffine.a₃ = 0 := hE.a₃
    rw [ha1, ha2, ha3] at hder
    rcases hder with hx | hy
    · intro h0; apply hx; linear_combination -h0
    · exfalso; apply hy; ring
  have hgx_ne_c : E.toAffine.genericX ≠ cc := by
    intro h0
    have hv := congrArg E.toAffine.infinityPlace h0
    rw [E.toAffine.infinityPlace_genericX] at hv
    have hle1 := Valuation.IsTrivialOn.valuation_algebraMap_le_one E.toAffine.infinityPlace c
    rw [← hv, ← WithZero.exp_zero] at hle1
    exact (WithZero.exp_lt_exp.mpr (by norm_num : (0 : ℤ) < 2)).not_ge hle1
  have hEFF_short : (E⁄E.toAffine.FunctionField).IsShortNF :=
    ⟨by change algebraMap F _ E.a₁ = 0; rw [hE.a₁, map_zero],
     by change algebraMap F _ E.a₂ = 0; rw [hE.a₂, map_zero],
     by change algebraMap F _ E.a₃ = 0; rw [hE.a₃, map_zero]⟩
  have hτX : τQ E.toAffine.genericX =
      (E.toAffine.genericY / (E.toAffine.genericX - cc)) ^ 2 - E.toAffine.genericX - cc := by
    dsimp only [τQ, Q₀]
    rw [Point.equivBaseChangeSelf_some, translation_apply_genericX_some,
      Affine.slope_of_X_ne hgx_ne_c]
    simp only [Affine.addX, show (E.toAffine⁄E.toAffine.FunctionField).toAffine.a₁ = 0 from
      hEFF_short.a₁, show (E.toAffine⁄E.toAffine.FunctionField).toAffine.a₂ = 0 from hEFF_short.a₂,
      map_zero, zero_mul, add_zero, sub_zero]; ring
  have hτY : τQ E.toAffine.genericY =
      -((E.toAffine.genericY / (E.toAffine.genericX - cc)) *
        (((E.toAffine.genericY / (E.toAffine.genericX - cc)) ^ 2 - E.toAffine.genericX - cc) -
          E.toAffine.genericX) + E.toAffine.genericY) := by
    dsimp only [τQ, Q₀]
    rw [Point.equivBaseChangeSelf_some, translation_apply_genericY_some,
      Affine.slope_of_X_ne hgx_ne_c]
    simp only [Affine.addY, Affine.negY, Affine.negAddY, Affine.addX,
      show (E.toAffine⁄E.toAffine.FunctionField).toAffine.a₁ = 0 from hEFF_short.a₁,
      show (E.toAffine⁄E.toAffine.FunctionField).toAffine.a₂ = 0 from hEFF_short.a₂,
      show (E.toAffine⁄E.toAffine.FunctionField).toAffine.a₃ = 0 from hEFF_short.a₃,
      map_zero, zero_mul, add_zero, sub_zero]
    rfl
  have hpullX : pull (τQ E.toAffine.genericX) = (fY / (fX - cc)) ^ 2 - fX - cc := by
    rw [hτX, map_sub, map_sub, map_pow, map_div₀, map_sub, AlgHom.commutes,
      functionFieldLift_genericX, functionFieldLift_genericY]
  have hpullY : pull (τQ E.toAffine.genericY) =
      -((fY / (fX - cc)) * (((fY / (fX - cc)) ^ 2 - fX - cc) - fX) + fY) := by
    rw [hτY, map_neg, map_add, map_mul, map_sub, map_sub, map_sub, map_pow, map_div₀,
      map_sub, AlgHom.commutes, functionFieldLift_genericX, functionFieldLift_genericY]
  have hval_trans_X : 1 < E.toAffine.infinityPlace (pull (τQ E.toAffine.genericX)) := by
    rw [hpullX]
    have hfY_sq : fY ^ 2 = (fX - cc) * (fX ^ 2 + fX * cc + cc ^ 2 + algebraMap F _ E.a₄) := by
      have hcub_ff : cc ^ 3 + algebraMap F E.toAffine.FunctionField E.a₄ * cc +
          algebraMap F E.toAffine.FunctionField E.a₆ = 0 := by
        simpa [cc, map_add, map_mul, map_pow] using
          congrArg (algebraMap F E.toAffine.FunctionField) hcub_zero
      linear_combination hY_sq + hcub_ff
    have hquad_val : E.toAffine.infinityPlace
        (fX ^ 2 + fX * cc + cc ^ 2 + algebraMap F _ E.a₄) = 1 := by
      have hdecomp : fX ^ 2 + fX * cc + cc ^ 2 + algebraMap F _ E.a₄ =
          (fX - cc) * (fX + 2 * cc) + algebraMap F E.toAffine.FunctionField (3 * c ^ 2 + E.a₄) := by
        simp only [cc, map_add, map_mul, map_pow, map_ofNat]; ring
      rw [hdecomp]
      have h1 : E.toAffine.infinityPlace
          (algebraMap F E.toAffine.FunctionField (3 * c ^ 2 + E.a₄)) = 1 :=
        Valuation.IsTrivialOn.eq_one (A := F) (v := E.toAffine.infinityPlace) _ h3c_ne
      have h2 : E.toAffine.infinityPlace ((fX - cc) * (fX + 2 * cc)) < 1 := by
        rw [map_mul]
        have h2c : E.toAffine.infinityPlace (2 * cc) ≤ 1 := by
          rw [show (2 : E.toAffine.FunctionField) * cc = algebraMap F _ (2 * c) by
            rw [map_mul, map_ofNat]]
          exact Valuation.IsTrivialOn.valuation_algebraMap_le_one E.toAffine.infinityPlace _
        have hfac : E.toAffine.infinityPlace (fX + 2 * cc) ≤ 1 :=
          E.toAffine.infinityPlace.map_add_le hval_fX_le h2c
        exact (mul_le_of_le_one_right' hfac).trans_lt hval_fX_sub
      rw [Valuation.map_add_eq_of_lt_right _ (h1 ▸ h2), h1]
    have hfX_sub_ne : fX - cc ≠ 0 := by
      intro h0; apply hPQ c
      have h1 : fX = cc := sub_eq_zero.mp h0
      dsimp only [fX, cc] at h1; rw [div_eq_iff hQ_ff] at h1
      apply halg_inj
      rw [map_mul, ← Polynomial.algebraMap_eq,
        ← IsScalarTower.algebraMap_apply F F[X] E.toAffine.FunctionField]; exact h1
    have hterm1 : 1 < E.toAffine.infinityPlace ((fY / (fX - cc)) ^ 2) := by
      rw [div_pow, map_div₀, hfY_sq, map_mul, hquad_val, mul_one, map_pow, sq,
        div_mul_eq_div_div, div_self ((Valuation.zero_iff _).not.mpr hfX_sub_ne), one_div]
      exact (one_lt_inv₀ (zero_lt_iff.mpr ((Valuation.zero_iff _).not.mpr hfX_sub_ne))).mpr
        hval_fX_sub
    have hterm2 : E.toAffine.infinityPlace (fX + cc) ≤ 1 :=
      E.toAffine.infinityPlace.map_add_le hval_fX_le
        (Valuation.IsTrivialOn.valuation_algebraMap_le_one E.toAffine.infinityPlace c)
    rw [sub_sub, Valuation.map_sub_eq_of_lt_left _ (hterm2.trans_lt hterm1)]; exact hterm1
  let ψ_tr : TauCeti.Isogeny E.toAffine E.toAffine :=
    { pullback := (pull.comp τQ.toAlgHom).comp (IsScalarTower.toAlgHom F _ _)
      mapsInfinity := TauCeti.CoordinatePullback.mapsInfinity_of_one_lt_infinityPlace _
        (algebraMap F[X] E.toAffine.CoordinateRing X) (by
          simpa only [AlgHom.comp_apply, IsScalarTower.toAlgHom_apply,
            ← IsScalarTower.algebraMap_apply, ← genericX_eq_algebraMap, AlgEquiv.coe_toAlgHom]
            using hval_trans_X) }
  refine ⟨c, hQ₀_ns, ψ_tr, ?_, ?_⟩
  · rw [E.toAffine.genericX_eq_algebraMap, IsScalarTower.algebraMap_apply F[X]
      E.toAffine.CoordinateRing E.toAffine.FunctionField,
      TauCeti.Isogeny.fieldPullback_algebraMap]
    simpa only [ψ_tr, AlgHom.comp_apply, IsScalarTower.toAlgHom_apply,
      ← IsScalarTower.algebraMap_apply F[X] E.toAffine.CoordinateRing E.toAffine.FunctionField,
      ← E.toAffine.genericX_eq_algebraMap, AlgEquiv.coe_toAlgHom] using hpullX
  · rw [E.toAffine.genericY_def, TauCeti.Isogeny.fieldPullback_algebraMap]
    simpa only [ψ_tr, AlgHom.comp_apply, IsScalarTower.toAlgHom_apply,
      ← E.toAffine.genericY_def, AlgEquiv.coe_toAlgHom] using hpullY

end Papers.arxiv_2208_01634
