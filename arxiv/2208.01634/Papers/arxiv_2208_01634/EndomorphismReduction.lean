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
public import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.Basic

import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Papers.arxiv_2208_01634.EndomorphismRational
import Papers.arxiv_2208_01634.EndomorphismReductionHelpers
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Eval
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.InfinityPlace.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Lift
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.GoodReduction
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Place
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.TorsionReduction
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.BaseChange.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.BaseChange
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.IsSepClosed
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.VariableChange
import TauCeti.NumberTheory.LocalField.FiniteExtension.IntermediateField
import TauCeti.NumberTheory.LocalField.MaximalPrime

/-!
# Reduction of Elliptic Curve Endomorphisms at Good Reduction

Proves that over a nonarchimedean local field `L` of residue characteristic `p ≥ 5`, an
endomorphism `φ` of an elliptic curve `W / L` with good reduction satisfying `φ² - t φ + p = 0`
(`t² < 4p`) and `deg φ = p` reduces to an endomorphism `φ_k` of the reduced elliptic curve `E_k`
over `𝓀[L]` satisfying the same quadratic relation and `deg φ_k = p`.

The proof puts the integral model in short Weierstrass form over `𝒪[L]`, writes `φ^* x = P(x)/Q(x)`
and `φ^* y = y · R(x)/U(x)` using the negation involution `[-1]`, normalizes `(P, Q)` and
`(R, U)` to primitive integral polynomials over `𝒪[L]`, and verifies non-degeneracy, infinity
preservation, and the quadratic identity by evaluating on `ℓ`-torsion points for large primes
`ℓ ≠ p`.

This forms Step 5 of the unconditional proof of Theorem 2 (Atkin–Morain / Deuring).
-/

public section

namespace Papers.arxiv_2208_01634

open Polynomial ValuativeRel WeierstrassCurve WeierstrassCurve.Affine IsLocalRing
open scoped WithZero WeierstrassCurve

universe u

private lemma torsion_test_point_eval
    {L L' : Type u} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Field L'] [DecidableEq L'] [Algebra L L'] [ValuativeRel L'] [TopologicalSpace L']
    [IsNonarchimedeanLocalField L'] [ValuativeExtension L L'] [DecidableEq 𝓀[L']]
    [IsScalarTower 𝒪[L] 𝒪[L'] L']
    (W_S : WeierstrassCurve 𝒪[L]) [W_S.IsElliptic] [(W_S.baseChange L).IsElliptic]
    [((W_S.baseChange L)⁄L').IsElliptic]
    [IsIntegral (valuation L').valuationSubring ((W_S.baseChange L)⁄L').toAffine]
    [(integralModel (valuation L').valuationSubring ((W_S.baseChange L)⁄L').toAffine).IsElliptic]
    [IsIntegral ((TauCeti.maximalPrime L').valuation L').valuationSubring
      ((W_S.baseChange L)⁄L').toAffine]
    (hW_L'_int_base : (W_S.map (algebraMap 𝒪[L] 𝒪[L'])).baseChange L' = (W_S.baseChange L)⁄L')
    (hW_L'_int_eq :
      integralModel (valuation L').valuationSubring ((W_S.baseChange L)⁄L').toAffine =
        W_S.map (algebraMap 𝒪[L] 𝒪[L']))
    (hred_curve_eq :
      (integralModel (valuation L').valuationSubring ((W_S.baseChange L)⁄L').toAffine).map
        (residue 𝒪[L']) = (W_S.map (residue 𝒪[L]))⁄𝓀[L'])
    (φ_L : TauCeti.Isogeny.Hom (W_S.baseChange L).toAffine (W_S.baseChange L).toAffine)
    (hφ_L_ne : φ_L ≠ 0) (P Q R U : 𝒪[L][X])
    (hX_PQ : (TauCeti.Isogeny.Hom.toIsogeny hφ_L_ne).fieldPullback
        (W_S.baseChange L).toAffine.genericX =
      algebraMap L[X] (W_S.baseChange L).toAffine.FunctionField (P.map (algebraMap 𝒪[L] L)) /
      algebraMap L[X] (W_S.baseChange L).toAffine.FunctionField (Q.map (algebraMap 𝒪[L] L)))
    (hY_RU : (TauCeti.Isogeny.Hom.toIsogeny hφ_L_ne).fieldPullback
        (W_S.baseChange L).toAffine.genericY =
      (algebraMap L[X] (W_S.baseChange L).toAffine.FunctionField (R.map (algebraMap 𝒪[L] L)) /
       algebraMap L[X] (W_S.baseChange L).toAffine.FunctionField (U.map (algebraMap 𝒪[L] L))) *
        (W_S.baseChange L).toAffine.genericY)
    {ℓ : ℕ} (hℓ_notMem : (ℓ : 𝒪[L']) ∉ (TauCeti.maximalPrime L').asIdeal)
    (T : ((W_S.baseChange L)⁄L').toAffine.Point) (hT0 : T ≠ 0) (hT_tor : ℓ • T = 0)
    (hφT0 : (φ_L.map (algebraMap L L') :
      TauCeti.Isogeny.Hom ((W_S.baseChange L)⁄L').toAffine
        ((W_S.baseChange L)⁄L').toAffine).pointMap T ≠ 0)
    (hφT_tor : ℓ • (φ_L.map (algebraMap L L') :
      TauCeti.Isogeny.Hom ((W_S.baseChange L)⁄L').toAffine
        ((W_S.baseChange L)⁄L').toAffine).pointMap T = 0) :
    let W_L := W_S.baseChange L
    let E_k := W_S.map (residue 𝒪[L])
    let red : (W_L⁄L').toAffine.Point →+ (E_k⁄𝓀[L']).toAffine.Point :=
      (AddEquiv.cast (M := fun V : WeierstrassCurve 𝓀[L'] => V.toAffine.Point)
        hred_curve_eq).toAddMonoidHom.comp
        (Affine.Point.reductionHom (valuation L') (W := (W_L⁄L').toAffine))
    ∃ (x₀ y₀ x₁ y₁ : 𝒪[L'])
      (h0 : (W_L⁄L').toAffine.Nonsingular (algebraMap 𝒪[L'] L' x₀) (algebraMap 𝒪[L'] L' y₀))
      (h1 : (W_L⁄L').toAffine.Nonsingular (algebraMap 𝒪[L'] L' x₁) (algebraMap 𝒪[L'] L' y₁))
      (h0k : (E_k⁄𝓀[L']).toAffine.Nonsingular (residue 𝒪[L'] x₀) (residue 𝒪[L'] y₀))
      (h1k : (E_k⁄𝓀[L']).toAffine.Nonsingular (residue 𝒪[L'] x₁) (residue 𝒪[L'] y₁)),
      T = .some _ _ h0 ∧
      (φ_L.map (algebraMap L L')).pointMap T = .some _ _ h1 ∧
      red T = .some _ _ h0k ∧
      red ((φ_L.map (algebraMap L L')).pointMap T) = .some _ _ h1k ∧
      ((Q.map (algebraMap 𝒪[L] L')).eval (algebraMap 𝒪[L'] L' x₀) ≠ 0 →
       (U.map (algebraMap 𝒪[L] L')).eval (algebraMap 𝒪[L'] L' x₀) ≠ 0 →
       ((P.map (residue 𝒪[L])).map (algebraMap 𝓀[L] 𝓀[L'])).eval (residue 𝒪[L'] x₀) =
         residue 𝒪[L'] x₁ *
           ((Q.map (residue 𝒪[L])).map (algebraMap 𝓀[L] 𝓀[L'])).eval (residue 𝒪[L'] x₀) ∧
       residue 𝒪[L'] y₀ *
           ((R.map (residue 𝒪[L])).map (algebraMap 𝓀[L] 𝓀[L'])).eval (residue 𝒪[L'] x₀) =
         residue 𝒪[L'] y₁ *
           ((U.map (residue 𝒪[L])).map (algebraMap 𝓀[L] 𝓀[L'])).eval (residue 𝒪[L'] x₀)) := by
  let W_L := W_S.baseChange L
  let E_k := W_S.map (residue 𝒪[L])
  let ψ_L := TauCeti.Isogeny.Hom.toIsogeny hφ_L_ne
  let φ' : TauCeti.Isogeny.Hom (W_L⁄L').toAffine (W_L⁄L').toAffine := φ_L.map (algebraMap L L')
  let red_raw := Affine.Point.reductionHom (valuation L') (W := (W_L⁄L').toAffine)
  let red : (W_L⁄L').toAffine.Point →+ (E_k⁄𝓀[L']).toAffine.Point :=
    (AddEquiv.cast (M := fun V : WeierstrassCurve 𝓀[L'] => V.toAffine.Point)
      hred_curve_eq).toAddMonoidHom.comp red_raw
  let uL' := TauCeti.maximalPrime L'
  have hequiv' : (uL'.valuation L').IsEquiv (valuation L') :=
    TauCeti.isEquiv_valuation_maximalPrime L'
  have hT_int :=
    Affine.Point.valuation_xCoord_le_one_and_valuation_yCoord_le_one_of_nsmul_eq_zero
      uL' hℓ_notMem hT0 hT_tor
  have hφT0' : φ'.pointMap T ≠ 0 := hφT0
  have hφT_tor' : ℓ • φ'.pointMap T = 0 := hφT_tor
  have hφT_int :=
    Affine.Point.valuation_xCoord_le_one_and_valuation_yCoord_le_one_of_nsmul_eq_zero
      uL' hℓ_notMem hφT0' hφT_tor'
  have hT_valx : valuation L' T.xCoord ≤ 1 :=
    (Valuation.isEquiv_iff_val_le_one.mp hequiv').mp hT_int.1
  have hT_valy : valuation L' T.yCoord ≤ 1 :=
    (Valuation.isEquiv_iff_val_le_one.mp hequiv').mp hT_int.2
  have hφT_valx : valuation L' (φ'.pointMap T).xCoord ≤ 1 :=
    (Valuation.isEquiv_iff_val_le_one.mp hequiv').mp hφT_int.1
  have hφT_valy : valuation L' (φ'.pointMap T).yCoord ≤ 1 :=
    (Valuation.isEquiv_iff_val_le_one.mp hequiv').mp hφT_int.2
  rcases T with _ | ⟨x₀L, y₀L, h0⟩
  · exact (hT0 rfl).elim
  rcases hφT_eq : φ'.pointMap (.some x₀L y₀L h0) with _ | ⟨x₁L, y₁L, h1⟩
  · exact (hφT0 hφT_eq).elim
  simp only [Point.xCoord_some, Point.yCoord_some] at hT_valx hT_valy
  rw [hφT_eq, Point.xCoord_some] at hφT_valx
  rw [hφT_eq, Point.yCoord_some] at hφT_valy
  let x₀ : 𝒪[L'] := ⟨x₀L, (Valuation.mem_integer_iff _ _).mpr hT_valx⟩
  let y₀ : 𝒪[L'] := ⟨y₀L, (Valuation.mem_integer_iff _ _).mpr hT_valy⟩
  let x₁ : 𝒪[L'] := ⟨x₁L, (Valuation.mem_integer_iff _ _).mpr hφT_valx⟩
  let y₁ : 𝒪[L'] := ⟨y₁L, (Valuation.mem_integer_iff _ _).mpr hφT_valy⟩
  have h0_eq : (W_L⁄L').toAffine.Nonsingular (algebraMap 𝒪[L'] L' x₀) (algebraMap 𝒪[L'] L' y₀) := h0
  have h1_eq : (W_L⁄L').toAffine.Nonsingular (algebraMap 𝒪[L'] L' x₁) (algebraMap 𝒪[L'] L' y₁) := h1
  have hns_red : ∀ (x y : 𝒪[L']),
      (W_L⁄L').toAffine.Equation (algebraMap 𝒪[L'] L' x) (algebraMap 𝒪[L'] L' y) →
      ((integralModel (valuation L').valuationSubring (W_L⁄L').toAffine).map
        (residue 𝒪[L'])).toAffine.Nonsingular (residue 𝒪[L'] x) (residue 𝒪[L'] y) := by
    intro x y hxy
    rw [hW_L'_int_eq]
    have heq_O : (W_S.map (algebraMap 𝒪[L] 𝒪[L'])).toAffine.Equation x y := by
      rw [← (W_S.map (algebraMap 𝒪[L] 𝒪[L'])).toAffine.map_equation
        (IsFractionRing.injective 𝒪[L'] L')]
      have hbase : (W_S.map (algebraMap 𝒪[L] 𝒪[L'])).toAffine.map (algebraMap 𝒪[L'] L') =
          (W_L⁄L').toAffine :=
        congrArg WeierstrassCurve.toAffine hW_L'_int_base
      rwa [hbase]
    have _ : ((W_S.map (algebraMap 𝒪[L] 𝒪[L'])).map (residue 𝒪[L'])).IsElliptic :=
      ⟨by rw [map_Δ, map_Δ]; exact (W_S.isUnit_Δ.map _).map _⟩
    exact (((W_S.map (algebraMap 𝒪[L] 𝒪[L'])).map
      (residue 𝒪[L'])).toAffine.equation_iff_nonsingular).mp (heq_O.map (residue 𝒪[L']))
  have h0k_raw := hns_red x₀ y₀ h0_eq.1
  have h1k_raw := hns_red x₁ y₁ h1_eq.1
  have h0k : (E_k⁄𝓀[L']).toAffine.Nonsingular (residue 𝒪[L'] x₀) (residue 𝒪[L'] y₀) := by
    rwa [← hred_curve_eq]
  have h1k : (E_k⁄𝓀[L']).toAffine.Nonsingular (residue 𝒪[L'] x₁) (residue 𝒪[L'] y₁) := by
    rwa [← hred_curve_eq]
  refine ⟨x₀, y₀, x₁, y₁, h0_eq, h1_eq, h0k, h1k, rfl, hφT_eq, ?_, ?_, ?_⟩
  · change AddEquiv.cast (M := fun V : WeierstrassCurve 𝓀[L'] => V.toAffine.Point) hred_curve_eq
      (red_raw (.some (algebraMap 𝒪[L'] L' x₀) (algebraMap 𝒪[L'] L' y₀) h0_eq)) = _
    rw [Affine.Point.reductionHom_some_of_valuation_le_one (valuation L') h0_eq hT_valx h0k_raw]
    exact Affine.Point.cast_some hred_curve_eq h0k_raw
  · change AddEquiv.cast (M := fun V : WeierstrassCurve 𝓀[L'] => V.toAffine.Point) hred_curve_eq
      (red_raw (φ'.pointMap (.some x₀L y₀L h0))) = _
    rw [hφT_eq]
    change AddEquiv.cast (M := fun V : WeierstrassCurve 𝓀[L'] => V.toAffine.Point) hred_curve_eq
      (red_raw (.some (algebraMap 𝒪[L'] L' x₁) (algebraMap 𝒪[L'] L' y₁) h1_eq)) = _
    rw [Affine.Point.reductionHom_some_of_valuation_le_one (valuation L') h1_eq hφT_valx h1k_raw]
    exact Affine.Point.cast_some hred_curve_eq h1k_raw
  · intro hQx0 hUx0
    let ψ_L' : TauCeti.Isogeny (W_L⁄L').toAffine (W_L⁄L').toAffine := ψ_L.map (algebraMap L L')
    have hψ' : φ' = TauCeti.Isogeny.Hom.ofIsogeny ψ_L' := by
      have h1 := TauCeti.Isogeny.Hom.ofIsogeny_map ψ_L (algebraMap L L')
      rw [TauCeti.Isogeny.Hom.ofIsogeny_toIsogeny] at h1
      exact h1
    have hpoly_map : ∀ A : 𝒪[L][X],
        (A.map (algebraMap 𝒪[L] L)).map (algebraMap L L') = A.map (algebraMap 𝒪[L] L') :=
      fun A => by rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq 𝒪[L] L L']
    have hX_map' : ψ_L'.fieldPullback (W_L⁄L').toAffine.genericX =
        algebraMap L'[X] (W_L⁄L').toAffine.FunctionField (P.map (algebraMap 𝒪[L] L')) /
        algebraMap L'[X] (W_L⁄L').toAffine.FunctionField (Q.map (algebraMap 𝒪[L] L')) := by
      have h := isogeny_map_fieldPullback_genericX (K := L') ψ_L
      rw [hX_PQ, map_div₀, functionField_map_poly, functionField_map_poly,
        hpoly_map, hpoly_map] at h
      exact h
    have hY_map' : ψ_L'.fieldPullback (W_L⁄L').toAffine.genericY =
        (algebraMap L'[X] (W_L⁄L').toAffine.FunctionField (R.map (algebraMap 𝒪[L] L')) /
         algebraMap L'[X] (W_L⁄L').toAffine.FunctionField (U.map (algebraMap 𝒪[L] L'))) *
          (W_L⁄L').toAffine.genericY := by
      have h := isogeny_map_fieldPullback_genericY (K := L') ψ_L
      rw [hY_RU, map_mul, map_div₀, functionField_map_poly, functionField_map_poly,
        functionField_map_genericY, hpoly_map, hpoly_map] at h
      exact h
    obtain ⟨_, himg_eq⟩ := pointMap_some_of_ratFunc ψ_L' hX_map' hY_map' h0_eq hQx0 hUx0
    rw [← hψ'] at himg_eq
    have himg_eq' := hφT_eq.symm.trans himg_eq
    rw [Point.some.injEq] at himg_eq'
    have heval_L' : ∀ A : 𝒪[L][X],
        algebraMap 𝒪[L'] L' ((A.map (algebraMap 𝒪[L] 𝒪[L'])).eval x₀) =
          (A.map (algebraMap 𝒪[L] L')).eval (algebraMap 𝒪[L'] L' x₀) := fun A => by
      rw [Polynomial.eval_map, Polynomial.eval_map, Polynomial.hom_eval₂]
      exact congrArg (fun f => Polynomial.eval₂ f (algebraMap 𝒪[L'] L' x₀) A)
        (RingHom.ext fun r => (IsScalarTower.algebraMap_apply 𝒪[L] 𝒪[L'] L' r).symm)
    have hPx_eq : (P.map (algebraMap 𝒪[L] 𝒪[L'])).eval x₀ =
        x₁ * (Q.map (algebraMap 𝒪[L] 𝒪[L'])).eval x₀ := by
      apply IsFractionRing.injective 𝒪[L'] L'
      rw [map_mul, heval_L', heval_L', show algebraMap 𝒪[L'] L' x₁ = _ from himg_eq'.1,
        div_mul_cancel₀ _ hQx0]
    have hRy_eq : y₀ * (R.map (algebraMap 𝒪[L] 𝒪[L'])).eval x₀ =
        y₁ * (U.map (algebraMap 𝒪[L] 𝒪[L'])).eval x₀ := by
      apply IsFractionRing.injective 𝒪[L'] L'
      rw [map_mul, map_mul, heval_L', heval_L', show algebraMap 𝒪[L'] L' y₁ = _ from himg_eq'.2]
      field_simp [hUx0]
    have heval_res : ∀ A : 𝒪[L][X],
        residue 𝒪[L'] ((A.map (algebraMap 𝒪[L] 𝒪[L'])).eval x₀) =
          ((A.map (residue 𝒪[L])).map (algebraMap 𝓀[L] 𝓀[L'])).eval (residue 𝒪[L'] x₀) :=
      fun A => by
        rw [Polynomial.eval_map, Polynomial.eval_map, Polynomial.eval₂_map, Polynomial.hom_eval₂]
        exact congrArg (fun f => Polynomial.eval₂ f (residue 𝒪[L'] x₀) A)
          (RingHom.ext fun r => ResidueField.map_residue (algebraMap 𝒪[L] 𝒪[L']) r)
    have hPx_res := congrArg (residue 𝒪[L']) hPx_eq
    rw [map_mul, heval_res, heval_res] at hPx_res
    have hRy_res := congrArg (residue 𝒪[L']) hRy_eq
    rw [map_mul, map_mul, heval_res, heval_res] at hRy_res
    exact ⟨hPx_res, hRy_res⟩

private lemma torsion_test_exists
    {L : Type u} [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L]
    {p : ℕ} (hp : p.Prime) [CharP 𝓀[L] p]
    (W_S : WeierstrassCurve 𝒪[L]) [W_S.IsElliptic]
    (φ_L : TauCeti.Isogeny.Hom (W_S.baseChange L).toAffine (W_S.baseChange L).toAffine)
    (hφ_L_deg : φ_L.degree = p) (hφ_L_ne : φ_L ≠ 0)
    (P Q R U : 𝒪[L][X])
    (hX_PQ : (TauCeti.Isogeny.Hom.toIsogeny hφ_L_ne).fieldPullback
        (W_S.baseChange L).toAffine.genericX =
      algebraMap L[X] (W_S.baseChange L).toAffine.FunctionField (P.map (algebraMap 𝒪[L] L)) /
      algebraMap L[X] (W_S.baseChange L).toAffine.FunctionField (Q.map (algebraMap 𝒪[L] L)))
    (hY_RU : (TauCeti.Isogeny.Hom.toIsogeny hφ_L_ne).fieldPullback
        (W_S.baseChange L).toAffine.genericY =
      (algebraMap L[X] (W_S.baseChange L).toAffine.FunctionField (R.map (algebraMap 𝒪[L] L)) /
       algebraMap L[X] (W_S.baseChange L).toAffine.FunctionField (U.map (algebraMap 𝒪[L] L))) *
        (W_S.baseChange L).toAffine.genericY)
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓ_ne_p : ℓ ≠ p) :
    let W_L := W_S.baseChange L
    let E_k := W_S.map (residue 𝒪[L])
    ∃ (L' : Type u) (_ : Field L') (_ : DecidableEq L') (_ : Algebra L L')
      (_ : FiniteDimensional L L') (_ : ValuativeRel L') (_ : TopologicalSpace L')
      (_ : IsNonarchimedeanLocalField L') (_ : ValuativeExtension L L') (_ : DecidableEq 𝓀[L'])
      (red : (W_L⁄L').toAffine.Point →+ (E_k⁄𝓀[L']).toAffine.Point)
      (S_tor : Finset (W_L⁄L').toAffine.Point),
      S_tor.card = ℓ ^ 2 ∧
      (∀ T ∈ S_tor, ℓ • T = 0) ∧
      Set.InjOn red (S_tor : Set (W_L⁄L').toAffine.Point) ∧
      (∀ T₁ ∈ S_tor, ∀ T₂ ∈ S_tor, T₁ + T₂ ∈ S_tor) ∧
      (∀ T ∈ S_tor, -T ∈ S_tor) ∧
      (∀ T ∈ S_tor, (φ_L.map (algebraMap L L')).pointMap T ∈ S_tor) ∧
      Set.InjOn (fun T => red ((φ_L.map (algebraMap L L')).pointMap T))
        (S_tor : Set (W_L⁄L').toAffine.Point) ∧
      (∀ T ∈ S_tor, T ≠ 0 →
        ∃ (x₀ y₀ x₁ y₁ : 𝒪[L'])
          (h0 : (W_L⁄L').toAffine.Nonsingular (algebraMap 𝒪[L'] L' x₀) (algebraMap 𝒪[L'] L' y₀))
          (h1 : (W_L⁄L').toAffine.Nonsingular (algebraMap 𝒪[L'] L' x₁) (algebraMap 𝒪[L'] L' y₁))
          (h0k : (E_k⁄𝓀[L']).toAffine.Nonsingular (residue 𝒪[L'] x₀) (residue 𝒪[L'] y₀))
          (h1k : (E_k⁄𝓀[L']).toAffine.Nonsingular (residue 𝒪[L'] x₁) (residue 𝒪[L'] y₁)),
          T = .some _ _ h0 ∧
          (φ_L.map (algebraMap L L')).pointMap T = .some _ _ h1 ∧
          red T = .some _ _ h0k ∧
          red ((φ_L.map (algebraMap L L')).pointMap T) = .some _ _ h1k ∧
          ((Q.map (algebraMap 𝒪[L] L')).eval (algebraMap 𝒪[L'] L' x₀) ≠ 0 →
           (U.map (algebraMap 𝒪[L] L')).eval (algebraMap 𝒪[L'] L' x₀) ≠ 0 →
           ((P.map (residue 𝒪[L])).map (algebraMap 𝓀[L] 𝓀[L'])).eval (residue 𝒪[L'] x₀) =
             residue 𝒪[L'] x₁ *
               ((Q.map (residue 𝒪[L])).map (algebraMap 𝓀[L] 𝓀[L'])).eval (residue 𝒪[L'] x₀) ∧
           residue 𝒪[L'] y₀ *
               ((R.map (residue 𝒪[L])).map (algebraMap 𝓀[L] 𝓀[L'])).eval (residue 𝒪[L'] x₀) =
             residue 𝒪[L'] y₁ *
               ((U.map (residue 𝒪[L])).map (algebraMap 𝓀[L] 𝓀[L'])).eval (residue 𝒪[L'] x₀))) := by
  classical
  let W_L : WeierstrassCurve L := W_S.baseChange L
  let E_k : WeierstrassCurve 𝓀[L] := W_S.map (residue 𝒪[L])
  let ψ_L := TauCeti.Isogeny.Hom.toIsogeny hφ_L_ne
  have _ : W_L.IsElliptic := isElliptic_baseChange W_S
  have _ : E_k.IsElliptic := ⟨by rw [map_Δ]; exact W_S.isUnit_Δ.map _⟩
  have hℓ_L : ((ℓ : ℤ) : AlgebraicClosure L) ≠ 0 := by
    have hℓ_k : (ℓ : 𝓀[L]) ≠ 0 := by
      intro h0
      have hd : p ∣ ℓ := (CharP.cast_eq_zero_iff 𝓀[L] p ℓ).mp (by simpa using h0)
      exact hℓ_ne_p ((Nat.prime_dvd_prime_iff_eq hp hℓ).mp hd).symm
    have hℓ_O : (ℓ : 𝒪[L]) ≠ 0 := fun h0 =>
      hℓ_k (by have := congrArg (residue 𝒪[L]) h0; simpa using this)
    have hℓ_L' : (ℓ : L) ≠ 0 := by
      rw [← map_natCast (algebraMap 𝒪[L] L)]
      exact (map_ne_zero_iff _ (IsFractionRing.injective 𝒪[L] L)).mpr hℓ_O
    simpa using (map_ne_zero_iff (algebraMap L (AlgebraicClosure L))
      (algebraMap L (AlgebraicClosure L)).injective).mpr hℓ_L'
  let Ω := AlgebraicClosure L
  have _ : (W_L⁄Ω).IsElliptic := isElliptic_baseChange W_L
  have hcard_Ω : Nat.card { R : (W_L⁄Ω).toAffine.Point | (ℓ : ℤ) • R = 0 } = ℓ ^ 2 := by
    have := (W_L⁄Ω).toAffine.natCard_setOf_zsmul_eq_zero hℓ_L
    simpa [Int.natAbs_natCast] using this
  have hfin_Ω : Finite { R : (W_L⁄Ω).toAffine.Point | (ℓ : ℤ) • R = 0 } :=
    Nat.finite_of_card_ne_zero (by rw [hcard_Ω]; exact pow_ne_zero 2 hℓ.ne_zero)
  let _ : Fintype { R : (W_L⁄Ω).toAffine.Point | (ℓ : ℤ) • R = 0 } := Fintype.ofFinite _
  let coords : Set Ω :=
    (Finset.univ.image (fun T : { R : (W_L⁄Ω).toAffine.Point | (ℓ : ℤ) • R = 0 } =>
      Point.xCoord T.1) ∪
     Finset.univ.image (fun T : { R : (W_L⁄Ω).toAffine.Point | (ℓ : ℤ) • R = 0 } =>
      Point.yCoord T.1) : Finset Ω)
  let L' := IntermediateField.adjoin L coords
  have _ : FiniteDimensional L L' :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  let _ := TauCeti.finiteIntermediateFieldValuativeRel L Ω L'
  let _ := TauCeti.finiteIntermediateFieldTopology L Ω L'
  have _ := TauCeti.finiteIntermediateField_isNonarchimedeanLocalField L Ω L'
  have _ := TauCeti.finiteIntermediateField_valuativeExtension L Ω L'
  have _ : (W_L⁄L').IsElliptic := isElliptic_baseChange W_L
  have _ : FaithfulSMul 𝒪[L'] L' :=
    (faithfulSMul_iff_algebraMap_injective 𝒪[L'] L').mpr (IsFractionRing.injective 𝒪[L'] L')
  have _ : IsScalarTower 𝒪[L] 𝒪[L'] L' :=
    IsScalarTower.of_algebraMap_eq fun x =>
      (IsScalarTower.algebraMap_apply 𝒪[L] L L' x).trans rfl
  have hW_L'_int_base : (W_S.map (algebraMap 𝒪[L] 𝒪[L'])).baseChange L' = W_L⁄L' := by
    change (W_S.map (algebraMap 𝒪[L] 𝒪[L'])).map (algebraMap 𝒪[L'] L') =
      (W_S.map (algebraMap 𝒪[L] L)).map (algebraMap L L')
    rw [WeierstrassCurve.map_map, WeierstrassCurve.map_map]
    exact congrArg W_S.map (RingHom.ext fun x =>
      (IsScalarTower.algebraMap_apply 𝒪[L] 𝒪[L'] L' x).symm.trans
        (IsScalarTower.algebraMap_apply 𝒪[L] L L' x))
  have _ : IsIntegral 𝒪[L'] (W_L⁄L') := ⟨⟨W_S.map (algebraMap 𝒪[L] 𝒪[L']), hW_L'_int_base⟩⟩
  have _ : IsIntegral (valuation L').valuationSubring (W_L⁄L').toAffine :=
    ‹IsIntegral 𝒪[L'] (W_L⁄L')›
  have hW_L'_int_eq : integralModel 𝒪[L'] (W_L⁄L') = W_S.map (algebraMap 𝒪[L] 𝒪[L']) :=
    integralModel_eq_of_baseChange_eq hW_L'_int_base
  have _ : (integralModel 𝒪[L'] (W_L⁄L')).IsElliptic := by
    rw [hW_L'_int_eq]
    exact ⟨by rw [map_Δ]; exact W_S.isUnit_Δ.map _⟩
  have _ : (integralModel (valuation L').valuationSubring (W_L⁄L').toAffine).IsElliptic :=
    ‹(integralModel 𝒪[L'] (W_L⁄L')).IsElliptic›
  have _ : (W_L⁄L').HasGoodReduction 𝒪[L'] :=
    (hasGoodReduction_iff_isUnit_integralModel_Δ 𝒪[L'] (W_L⁄L')).mpr
      (by rw [hW_L'_int_eq, map_Δ]; exact W_S.isUnit_Δ.map _)
  have hred_curve_eq :
      (integralModel 𝒪[L'] (W_L⁄L')).map (residue 𝒪[L']) = E_k⁄𝓀[L'] := by
    rw [hW_L'_int_eq]
    change (W_S.map (algebraMap 𝒪[L] 𝒪[L'])).map (residue 𝒪[L']) =
      (W_S.map (residue 𝒪[L])).map (algebraMap 𝓀[L] 𝓀[L'])
    rw [WeierstrassCurve.map_map, WeierstrassCurve.map_map]
    exact congrArg W_S.map (RingHom.ext fun x =>
      (ResidueField.map_residue (algebraMap 𝒪[L] 𝒪[L']) x).symm)
  let red_raw := Affine.Point.reductionHom (valuation L') (W := (W_L⁄L').toAffine)
  let red : (W_L⁄L').toAffine.Point →+ (E_k⁄𝓀[L']).toAffine.Point :=
    (AddEquiv.cast (M := fun V : WeierstrassCurve 𝓀[L'] => V.toAffine.Point)
      hred_curve_eq).toAddMonoidHom.comp red_raw
  have htor_lift : ∀ T : (W_L⁄Ω).toAffine.Point, (ℓ : ℤ) • T = 0 →
      ∃ T' : (W_L⁄L').toAffine.Point, Affine.Point.map L'.val T' = T := by
    intro T hT
    refine (Affine.Point.exists_map_eq_iff T L'.val).mpr ⟨?_, ?_⟩
    · exact ⟨⟨Point.xCoord T, IntermediateField.subset_adjoin L coords
        (Finset.mem_coe.mpr (Finset.mem_union_left _
          (Finset.mem_image_of_mem _
            (Finset.mem_univ (⟨T, hT⟩ : { R : (W_L⁄Ω).toAffine.Point | (ℓ : ℤ) • R = 0 })))))⟩,
        rfl⟩
    · exact ⟨⟨Point.yCoord T, IntermediateField.subset_adjoin L coords
        (Finset.mem_coe.mpr (Finset.mem_union_right _
          (Finset.mem_image_of_mem _
            (Finset.mem_univ (⟨T, hT⟩ : { R : (W_L⁄Ω).toAffine.Point | (ℓ : ℤ) • R = 0 })))))⟩,
        rfl⟩
  have hcard_L' : Nat.card { T : (W_L⁄L').toAffine.Point | ℓ • T = 0 } = ℓ ^ 2 := by
    rw [← hcard_Ω]
    refine Nat.card_congr (Equiv.ofBijective
      (fun T : { T : (W_L⁄L').toAffine.Point | ℓ • T = 0 } =>
        ⟨Affine.Point.map L'.val T.1, by
          change (ℓ : ℤ) • Affine.Point.map L'.val T.1 = 0
          rw [natCast_zsmul, ← map_nsmul, T.2, map_zero]⟩) ⟨?_, ?_⟩)
    · intro a b hab
      exact Subtype.ext (Affine.Point.map_injective L'.val (congrArg Subtype.val hab))
    · rintro ⟨T, hT⟩
      obtain ⟨T', hT'⟩ := htor_lift T hT
      refine ⟨⟨T', ?_⟩, Subtype.ext hT'⟩
      apply Affine.Point.map_injective L'.val
      rw [map_nsmul, hT', map_zero, ← natCast_zsmul, hT]
  have hfin_L' : Finite { T : (W_L⁄L').toAffine.Point | ℓ • T = 0 } :=
    Nat.finite_of_card_ne_zero (by rw [hcard_L']; exact pow_ne_zero 2 hℓ.ne_zero)
  let _ : Fintype { T : (W_L⁄L').toAffine.Point | ℓ • T = 0 } := Fintype.ofFinite _
  let S_tor : Finset (W_L⁄L').toAffine.Point :=
    (Finset.univ : Finset { T : (W_L⁄L').toAffine.Point | ℓ • T = 0 }).image Subtype.val
  have hS_mem : ∀ T : (W_L⁄L').toAffine.Point, T ∈ S_tor ↔ ℓ • T = 0 := by
    intro T
    simp only [S_tor, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨by rintro ⟨⟨x, hx⟩, rfl⟩; exact hx, fun h => ⟨⟨T, h⟩, rfl⟩⟩
  have hS_card : S_tor.card = ℓ ^ 2 := by
    rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_univ,
      ← Nat.card_eq_fintype_card, hcard_L']
  let uL' := TauCeti.maximalPrime L'
  have hequiv' : (uL'.valuation L').IsEquiv (valuation L') :=
    TauCeti.isEquiv_valuation_maximalPrime L'
  have _ : IsIntegral (uL'.valuation L').valuationSubring (W_L⁄L').toAffine := by
    rw [TauCeti.valuationSubring_valuation_maximalPrime]
    exact ‹IsIntegral 𝒪[L'] (W_L⁄L')›
  have hℓ_notMem : (ℓ : 𝒪[L']) ∉ uL'.asIdeal := by
    intro hmem
    have h0 : (ℓ : 𝓀[L']) = 0 := by
      rw [← map_natCast (residue 𝒪[L']), residue_eq_zero_iff]
      exact hmem
    have h0k : (ℓ : 𝓀[L]) = 0 := by
      apply (algebraMap 𝓀[L] 𝓀[L']).injective
      simpa using h0
    have hd : p ∣ ℓ := (CharP.cast_eq_zero_iff 𝓀[L] p ℓ).mp (by simpa using h0k)
    exact hℓ_ne_p ((Nat.prime_dvd_prime_iff_eq hp hℓ).mp hd).symm
  have hred_inj_0 : ∀ T ∈ S_tor, red T = 0 → T = 0 := by
    intro T hT hred0
    have hraw0 : red_raw T = 0 := by
      have h1 : (AddEquiv.cast (M := fun V : WeierstrassCurve 𝓀[L'] => V.toAffine.Point)
          hred_curve_eq) (red_raw T) = 0 := hred0
      exact (AddEquiv.cast (M := fun V : WeierstrassCurve 𝓀[L'] => V.toAffine.Point)
        hred_curve_eq).injective (h1.trans (map_zero _).symm)
    have hT_tor : ℓ • T = 0 := (hS_mem T).mp hT
    by_contra hT0
    rcases (Affine.Point.reductionHom_eq_zero_iff (valuation L') T).mp hraw0 with h0 | hgt
    · exact hT0 h0
    · have hgt' : 1 < uL'.valuation L' T.xCoord := by
        rw [← not_le]
        exact mt (Valuation.isEquiv_iff_val_le_one.mp hequiv').mp (not_le.mpr hgt)
      have hle' :=
        (Affine.Point.valuation_xCoord_le_one_and_valuation_yCoord_le_one_of_nsmul_eq_zero
          uL' hℓ_notMem hT0 hT_tor).1
      exact hgt'.not_ge hle'
  have hred_inj : Set.InjOn red (S_tor : Set (W_L⁄L').toAffine.Point) := by
    intro T₁ hT₁ T₂ hT₂ heq
    have hsub : T₁ - T₂ ∈ S_tor := by
      rw [hS_mem, smul_sub, (hS_mem T₁).mp hT₁, (hS_mem T₂).mp hT₂, sub_self]
    have hred_sub : red (T₁ - T₂) = 0 := by rw [map_sub, heq, sub_self]
    exact sub_eq_zero.mp (hred_inj_0 _ hsub hred_sub)
  let φ' : TauCeti.Isogeny.Hom (W_L⁄L').toAffine (W_L⁄L').toAffine := φ_L.map (algebraMap L L')
  have hφ'_mem : ∀ T ∈ S_tor, φ'.pointMap T ∈ S_tor := by
    intro T hT
    have h := φ'.pointMap_nsmul ℓ T
    rw [(hS_mem T).mp hT, φ'.pointMap_zero] at h
    exact (hS_mem _).mpr h.symm
  have hφ'_inj : Set.InjOn φ'.pointMap (S_tor : Set (W_L⁄L').toAffine.Point) := by
    intro T₁ hT₁ T₂ hT₂ heq
    have hsub : T₁ - T₂ ∈ S_tor :=
      (hS_mem _).mpr (by rw [smul_sub, (hS_mem T₁).mp hT₁, (hS_mem T₂).mp hT₂, sub_self])
    have hmap0 : φ'.pointMap (T₁ - T₂) = 0 := by rw [φ'.pointMap_sub, heq, sub_self]
    have hdual := φ'.dual_pointMap_pointMap (T₁ - T₂)
    rw [hmap0, φ'.dual.pointMap_zero] at hdual
    have hdeg' : φ'.degree = p :=
      (TauCeti.Isogeny.Hom.degree_map φ_L (algebraMap L L')).trans hφ_L_deg
    rw [hdeg'] at hdual
    have hcop : Nat.Coprime p ℓ := (hp.coprime_iff_not_dvd).mpr fun hd =>
      hℓ_ne_p ((Nat.prime_dvd_prime_iff_eq hp hℓ).mp hd).symm
    have h0 : T₁ - T₂ = 0 := by
      have hab : (1 : ℤ) = (p : ℤ) * p.gcdA ℓ + (ℓ : ℤ) * p.gcdB ℓ := by
        have h := Nat.gcd_eq_gcd_ab p ℓ
        rw [hcop.gcd_eq_one] at h; simpa using h
      have h1 : (1 : ℤ) • (T₁ - T₂) = 0 := by
        rw [hab, add_zsmul, mul_comm (p : ℤ), mul_zsmul, mul_comm (ℓ : ℤ), mul_zsmul,
          natCast_zsmul, natCast_zsmul, ← hdual, (hS_mem _).mp hsub, smul_zero, smul_zero, add_zero]
      simpa using h1
    exact sub_eq_zero.mp h0
  refine ⟨L', _, inferInstance, _, ‹_›, _, _, ‹_›, ‹_›, inferInstance, red, S_tor, hS_card,
    fun T hT => (hS_mem T).mp hT, hred_inj,
    fun T₁ hT₁ T₂ hT₂ => (hS_mem _).mpr (by
      rw [smul_add, (hS_mem T₁).mp hT₁, (hS_mem T₂).mp hT₂, add_zero]),
    fun T hT => (hS_mem _).mpr (by rw [smul_neg, (hS_mem T).mp hT, neg_zero]),
    hφ'_mem,
    fun T₁ hT₁ T₂ hT₂ heq => hφ'_inj hT₁ hT₂ (hred_inj (hφ'_mem T₁ hT₁) (hφ'_mem T₂ hT₂) heq),
    fun T hT hT0 => ?_⟩
  have hφT0 : φ'.pointMap T ≠ 0 := by
    intro h0
    have h0' : φ'.pointMap 0 = 0 := φ'.pointMap_zero
    exact hT0 (hφ'_inj hT ((hS_mem 0).mpr (smul_zero _)) (h0.trans h0'.symm))
  exact torsion_test_point_eval W_S hW_L'_int_base hW_L'_int_eq hred_curve_eq φ_L hφ_L_ne
    P Q R U hX_PQ hY_RU hℓ_notMem T hT0 ((hS_mem T).mp hT) hφT0 ((hS_mem _).mp (hφ'_mem T hT))

private lemma reduced_endomorphism_matches_torsion
    {L L₂ : Type u} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Field L₂] [DecidableEq L₂] [Algebra L L₂] [ValuativeRel L₂] [TopologicalSpace L₂]
    [IsNonarchimedeanLocalField L₂] [ValuativeExtension L L₂] [DecidableEq 𝓀[L₂]]
    (W_S : WeierstrassCurve 𝒪[L]) [W_S.IsElliptic] (hW_S_short : W_S.IsShortNF)
    (φ_L : TauCeti.Isogeny.Hom (W_S.baseChange L).toAffine (W_S.baseChange L).toAffine)
    (P Q R U : 𝒪[L][X])
    (hQ_L_ne : Q.map (algebraMap 𝒪[L] L) ≠ 0) (hU_L_ne : U.map (algebraMap 𝒪[L] L) ≠ 0)
    (hQk_ne : Q.map (residue 𝒪[L]) ≠ 0) (hUk_ne : U.map (residue 𝒪[L]) ≠ 0)
    (ψ_k : TauCeti.Isogeny (W_S.map (residue 𝒪[L])).toAffine (W_S.map (residue 𝒪[L])).toAffine)
    (hψ_k_pbX : ψ_k.fieldPullback (W_S.map (residue 𝒪[L])).toAffine.genericX =
      algebraMap 𝓀[L][X] (W_S.map (residue 𝒪[L])).toAffine.FunctionField (P.map (residue 𝒪[L])) /
      algebraMap 𝓀[L][X] (W_S.map (residue 𝒪[L])).toAffine.FunctionField (Q.map (residue 𝒪[L])))
    (hψ_k_pbY : ψ_k.fieldPullback (W_S.map (residue 𝒪[L])).toAffine.genericY =
      (algebraMap 𝓀[L][X] (W_S.map (residue 𝒪[L])).toAffine.FunctionField (R.map (residue 𝒪[L])) /
       algebraMap 𝓀[L][X] (W_S.map (residue 𝒪[L])).toAffine.FunctionField (U.map (residue 𝒪[L]))) *
        (W_S.map (residue 𝒪[L])).toAffine.genericY)
    {ℓ₂ : ℕ}
    (hℓ_bound : 10 * max (max P.natDegree Q.natDegree) (max R.natDegree U.natDegree) + 20 < ℓ₂)
    (red₂ : ((W_S.baseChange L)⁄L₂).toAffine.Point →+
      ((W_S.map (residue 𝒪[L]))⁄𝓀[L₂]).toAffine.Point)
    (S₂ : Finset ((W_S.baseChange L)⁄L₂).toAffine.Point)
    (hS₂_card : S₂.card = ℓ₂ ^ 2)
    (hred₂_inj : Set.InjOn red₂ (S₂ : Set ((W_S.baseChange L)⁄L₂).toAffine.Point))
    (hS₂_add : ∀ T₁ ∈ S₂, ∀ T₂ ∈ S₂, T₁ + T₂ ∈ S₂) (hS₂_neg : ∀ T ∈ S₂, -T ∈ S₂)
    (hS₂_eval : ∀ T ∈ S₂, T ≠ 0 →
      ∃ (x₀ y₀ x₁ y₁ : 𝒪[L₂])
        (h0 : ((W_S.baseChange L)⁄L₂).toAffine.Nonsingular
          (algebraMap 𝒪[L₂] L₂ x₀) (algebraMap 𝒪[L₂] L₂ y₀))
        (h1 : ((W_S.baseChange L)⁄L₂).toAffine.Nonsingular
          (algebraMap 𝒪[L₂] L₂ x₁) (algebraMap 𝒪[L₂] L₂ y₁))
        (h0k : ((W_S.map (residue 𝒪[L]))⁄𝓀[L₂]).toAffine.Nonsingular
          (residue 𝒪[L₂] x₀) (residue 𝒪[L₂] y₀))
        (h1k : ((W_S.map (residue 𝒪[L]))⁄𝓀[L₂]).toAffine.Nonsingular
          (residue 𝒪[L₂] x₁) (residue 𝒪[L₂] y₁)),
        T = .some _ _ h0 ∧ (φ_L.map (algebraMap L L₂)).pointMap T = .some _ _ h1 ∧
        red₂ T = .some _ _ h0k ∧
        red₂ ((φ_L.map (algebraMap L L₂)).pointMap T) = .some _ _ h1k ∧
        ((Q.map (algebraMap 𝒪[L] L₂)).eval (algebraMap 𝒪[L₂] L₂ x₀) ≠ 0 →
         (U.map (algebraMap 𝒪[L] L₂)).eval (algebraMap 𝒪[L₂] L₂ x₀) ≠ 0 →
         ((P.map (residue 𝒪[L])).map (algebraMap 𝓀[L] 𝓀[L₂])).eval (residue 𝒪[L₂] x₀) =
           residue 𝒪[L₂] x₁ *
             ((Q.map (residue 𝒪[L])).map (algebraMap 𝓀[L] 𝓀[L₂])).eval (residue 𝒪[L₂] x₀) ∧
         residue 𝒪[L₂] y₀ *
             ((R.map (residue 𝒪[L])).map (algebraMap 𝓀[L] 𝓀[L₂])).eval (residue 𝒪[L₂] x₀) =
           residue 𝒪[L₂] y₁ *
             ((U.map (residue 𝒪[L])).map (algebraMap 𝓀[L] 𝓀[L₂])).eval (residue 𝒪[L₂] x₀))) :
    let W_L := W_S.baseChange L
    let E_k := W_S.map (residue 𝒪[L])
    let φ_k2 : TauCeti.Isogeny.Hom (E_k⁄𝓀[L₂]).toAffine (E_k⁄𝓀[L₂]).toAffine :=
      (TauCeti.Isogeny.Hom.ofIsogeny ψ_k).map (algebraMap 𝓀[L] 𝓀[L₂])
    let φ_L2 : TauCeti.Isogeny.Hom (W_L⁄L₂).toAffine (W_L⁄L₂).toAffine :=
      φ_L.map (algebraMap L L₂)
    ∀ T ∈ S₂, φ_k2.pointMap (red₂ T) = red₂ (φ_L2.pointMap T) := by
  let W_L : WeierstrassCurve L := W_S.baseChange L
  let E_k : WeierstrassCurve 𝓀[L] := W_S.map (residue 𝒪[L])
  have hW_L_short : W_L.IsShortNF := shortNF_baseChange hW_S_short
  have _ : W_L.IsElliptic := isElliptic_baseChange W_S
  have hE_k_short : E_k.IsShortNF :=
    ⟨by change residue 𝒪[L] W_S.a₁ = 0; rw [hW_S_short.a₁, map_zero],
     by change residue 𝒪[L] W_S.a₂ = 0; rw [hW_S_short.a₂, map_zero],
     by change residue 𝒪[L] W_S.a₃ = 0; rw [hW_S_short.a₃, map_zero]⟩
  have _ : E_k.IsElliptic := ⟨by rw [map_Δ]; exact W_S.isUnit_Δ.map _⟩
  let P_k := P.map (residue 𝒪[L]); let Q_k := Q.map (residue 𝒪[L])
  let R_k := R.map (residue 𝒪[L]); let U_k := U.map (residue 𝒪[L])
  let D₀ : ℕ := max (max P.natDegree Q.natDegree) (max R.natDegree U.natDegree)
  let φ_k : TauCeti.Isogeny.Hom E_k.toAffine E_k.toAffine := TauCeti.Isogeny.Hom.ofIsogeny ψ_k
  have hW_L2_short : (W_L⁄L₂).IsShortNF := shortNF_baseChange hW_L_short
  have hE_k2_short : (E_k⁄𝓀[L₂]).IsShortNF := shortNF_baseChange hE_k_short
  let ψ_k2 : TauCeti.Isogeny (E_k⁄𝓀[L₂]).toAffine (E_k⁄𝓀[L₂]).toAffine :=
    ψ_k.map (algebraMap 𝓀[L] 𝓀[L₂])
  let φ_k2 : TauCeti.Isogeny.Hom (E_k⁄𝓀[L₂]).toAffine (E_k⁄𝓀[L₂]).toAffine :=
    φ_k.map (algebraMap 𝓀[L] 𝓀[L₂])
  let φ_L2 : TauCeti.Isogeny.Hom (W_L⁄L₂).toAffine (W_L⁄L₂).toAffine :=
    φ_L.map (algebraMap L L₂)
  let Good₂' : Finset (W_L⁄L₂).toAffine.Point :=
    S₂.filter (fun T => T ≠ 0 ∧ (Q.map (algebraMap 𝒪[L] L₂)).eval T.xCoord ≠ 0 ∧
      (U.map (algebraMap 𝒪[L] L₂)).eval T.xCoord ≠ 0 ∧
      (Q_k.map (algebraMap 𝓀[L] 𝓀[L₂])).eval (red₂ T).xCoord ≠ 0 ∧
      (U_k.map (algebraMap 𝓀[L] 𝓀[L₂])).eval (red₂ T).xCoord ≠ 0)
  have hGood₂'_card : ℓ₂ ^ 2 ≤ Good₂'.card + 1 + 8 * D₀ := by
    have hQ_L2_ne : Q.map (algebraMap 𝒪[L] L₂) ≠ 0 := by
      rw [show Q.map (algebraMap 𝒪[L] L₂) = (Q.map (algebraMap 𝒪[L] L)).map (algebraMap L L₂) by
        rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq 𝒪[L] L L₂]]
      exact Polynomial.map_ne_zero hQ_L_ne
    have hU_L2_ne : U.map (algebraMap 𝒪[L] L₂) ≠ 0 := by
      rw [show U.map (algebraMap 𝒪[L] L₂) = (U.map (algebraMap 𝒪[L] L)).map (algebraMap L L₂) by
        rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq 𝒪[L] L L₂]]
      exact Polynomial.map_ne_zero hU_L_ne
    have hQk2_ne : Q_k.map (algebraMap 𝓀[L] 𝓀[L₂]) ≠ 0 := Polynomial.map_ne_zero hQk_ne
    have hUk2_ne : U_k.map (algebraMap 𝓀[L] 𝓀[L₂]) ≠ 0 := Polynomial.map_ne_zero hUk_ne
    let B1 := S₂.filter (fun T => T ≠ 0 ∧ (Q.map (algebraMap 𝒪[L] L₂)).eval T.xCoord = 0)
    let B2 := S₂.filter (fun T => T ≠ 0 ∧ (U.map (algebraMap 𝒪[L] L₂)).eval T.xCoord = 0)
    let B3 := S₂.filter (fun T => red₂ T ≠ 0 ∧
      (Q_k.map (algebraMap 𝓀[L] 𝓀[L₂])).eval (red₂ T).xCoord = 0)
    let B4 := S₂.filter (fun T => red₂ T ≠ 0 ∧
      (U_k.map (algebraMap 𝓀[L] 𝓀[L₂])).eval (red₂ T).xCoord = 0)
    have hbad : S₂ \ Good₂' ⊆ ({0} ∪ B1) ∪ (B2 ∪ (B3 ∪ B4)) := by
      intro T hT
      obtain ⟨hTS, hnotG⟩ := Finset.mem_sdiff.mp hT
      by_cases hT0 : T = 0
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton.mpr hT0))
      · obtain ⟨_, _, _, _, _, _, h0k, _, _, _, hredT, _, _⟩ := hS₂_eval T hTS hT0
        have hredT0 : red₂ T ≠ 0 := by rw [hredT]; exact Point.some_ne_zero h0k
        by_cases h1 : (Q.map (algebraMap 𝒪[L] L₂)).eval T.xCoord = 0
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨hTS, hT0, h1⟩))
        · by_cases h2 : (U.map (algebraMap 𝒪[L] L₂)).eval T.xCoord = 0
          · exact Finset.mem_union_right _ (Finset.mem_union_left _
              (Finset.mem_filter.mpr ⟨hTS, hT0, h2⟩))
          · by_cases h3 : (Q_k.map (algebraMap 𝓀[L] 𝓀[L₂])).eval (red₂ T).xCoord = 0
            · exact Finset.mem_union_right _ (Finset.mem_union_right _
                (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hTS, hredT0, h3⟩)))
            · by_cases h4 : (U_k.map (algebraMap 𝓀[L] 𝓀[L₂])).eval (red₂ T).xCoord = 0
              · exact Finset.mem_union_right _ (Finset.mem_union_right _
                  (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hTS, hredT0, h4⟩)))
              · exact (hnotG (Finset.mem_filter.mpr ⟨hTS, hT0, h1, h2, h3, h4⟩)).elim
    have hbad_le : (S₂ \ Good₂').card ≤ 1 + 8 * D₀ := by
      have h1 := (Finset.card_le_card hbad).trans (Finset.card_union_le _ _)
      have h2 := Finset.card_union_le ({0} : Finset _) B1
      have h3 := Finset.card_union_le B2 (B3 ∪ B4)
      have h4 := Finset.card_union_le B3 B4
      have hdQ : (Q.map (algebraMap 𝒪[L] L₂)).natDegree ≤ D₀ :=
        Polynomial.natDegree_map_le.trans ((le_max_right _ _).trans (le_max_left _ _))
      have hdU : (U.map (algebraMap 𝒪[L] L₂)).natDegree ≤ D₀ :=
        Polynomial.natDegree_map_le.trans ((le_max_right _ _).trans (le_max_right _ _))
      have hdQk : (Q_k.map (algebraMap 𝓀[L] 𝓀[L₂])).natDegree ≤ D₀ :=
        (Polynomial.natDegree_map_le.trans Polynomial.natDegree_map_le).trans
          ((le_max_right _ _).trans (le_max_left _ _))
      have hdUk : (U_k.map (algebraMap 𝓀[L] 𝓀[L₂])).natDegree ≤ D₀ :=
        (Polynomial.natDegree_map_le.trans Polynomial.natDegree_map_le).trans
          ((le_max_right _ _).trans (le_max_right _ _))
      have hc1 : B1.card ≤ 2 * D₀ :=
        (Finset.card_le_card fun T hT => by simpa [B1] using hT).trans
          ((card_eval_zero_le_two_mul_natDegree hW_L2_short S₂ id
            (Set.injOn_id _) hQ_L2_ne).trans (Nat.mul_le_mul_left 2 hdQ))
      have hc2 : B2.card ≤ 2 * D₀ :=
        (Finset.card_le_card fun T hT => by simpa [B2] using hT).trans
          ((card_eval_zero_le_two_mul_natDegree hW_L2_short S₂ id
            (Set.injOn_id _) hU_L2_ne).trans (Nat.mul_le_mul_left 2 hdU))
      have hc3 : B3.card ≤ 2 * D₀ :=
        (Finset.card_le_card fun T hT => by simpa [B3] using hT).trans
          ((card_eval_zero_le_two_mul_natDegree hE_k2_short S₂ red₂
            hred₂_inj hQk2_ne).trans (Nat.mul_le_mul_left 2 hdQk))
      have hc4 : B4.card ≤ 2 * D₀ :=
        (Finset.card_le_card fun T hT => by simpa [B4] using hT).trans
          ((card_eval_zero_le_two_mul_natDegree hE_k2_short S₂ red₂
            hred₂_inj hUk2_ne).trans (Nat.mul_le_mul_left 2 hdUk))
      simp only [Finset.card_singleton] at h2; omega
    have hdiff : (S₂ \ Good₂').card + Good₂'.card = S₂.card :=
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ S₂ : Good₂' ⊆ S₂)
    omega
  have hX_k2 : ψ_k2.fieldPullback (E_k⁄𝓀[L₂]).toAffine.genericX =
      algebraMap 𝓀[L₂][X] (E_k⁄𝓀[L₂]).toAffine.FunctionField (P_k.map (algebraMap 𝓀[L] 𝓀[L₂])) /
      algebraMap 𝓀[L₂][X] (E_k⁄𝓀[L₂]).toAffine.FunctionField (Q_k.map (algebraMap 𝓀[L] 𝓀[L₂])) := by
    have h := isogeny_map_fieldPullback_genericX (K := 𝓀[L₂]) ψ_k
    rw [hψ_k_pbX, map_div₀, functionField_map_poly, functionField_map_poly] at h; exact h
  have hY_k2 : ψ_k2.fieldPullback (E_k⁄𝓀[L₂]).toAffine.genericY =
      (algebraMap 𝓀[L₂][X] (E_k⁄𝓀[L₂]).toAffine.FunctionField (R_k.map (algebraMap 𝓀[L] 𝓀[L₂])) /
       algebraMap 𝓀[L₂][X] (E_k⁄𝓀[L₂]).toAffine.FunctionField (U_k.map (algebraMap 𝓀[L] 𝓀[L₂]))) *
        (E_k⁄𝓀[L₂]).toAffine.genericY := by
    have h := isogeny_map_fieldPullback_genericY (K := 𝓀[L₂]) ψ_k
    rw [hψ_k_pbY, map_mul, map_div₀, functionField_map_poly, functionField_map_poly,
      functionField_map_genericY] at h; exact h
  have hmatch_good : ∀ T ∈ Good₂', φ_k2.pointMap (red₂ T) = red₂ (φ_L2.pointMap T) := by
    intro T hT
    obtain ⟨hTS, hT0, hQx, hUx, hQk0', hUk0'⟩ := Finset.mem_filter.mp hT
    obtain ⟨x₀, y₀, x₁, y₁, h0, h1, h0k, h1k, rfl, hφT, hredT, hredφT, heval⟩ :=
      hS₂_eval T hTS hT0
    rw [Point.xCoord_some] at hQx hUx
    rw [hredT, Point.xCoord_some] at hQk0' hUk0'
    obtain ⟨hPx, hRy⟩ := heval hQx hUx
    have hx₁_div : (P_k.map (algebraMap 𝓀[L] 𝓀[L₂])).eval (residue 𝒪[L₂] x₀) /
        (Q_k.map (algebraMap 𝓀[L] 𝓀[L₂])).eval (residue 𝒪[L₂] x₀) = residue 𝒪[L₂] x₁ :=
      (div_eq_iff hQk0').mpr hPx
    have hy₁_div : (R_k.map (algebraMap 𝓀[L] 𝓀[L₂])).eval (residue 𝒪[L₂] x₀) /
        (U_k.map (algebraMap 𝓀[L] 𝓀[L₂])).eval (residue 𝒪[L₂] x₀) * residue 𝒪[L₂] y₀ =
        residue 𝒪[L₂] y₁ := by
      rw [div_mul_eq_mul_div, mul_comm, div_eq_iff hUk0']; exact hRy
    obtain ⟨himg, hpt_eq⟩ := pointMap_some_of_ratFunc ψ_k2 hX_k2 hY_k2 h0k hQk0' hUk0'
    have hφ_k2_eq : φ_k2 = TauCeti.Isogeny.Hom.ofIsogeny ψ_k2 :=
      TauCeti.Isogeny.Hom.ofIsogeny_map ψ_k (algebraMap 𝓀[L] 𝓀[L₂])
    rw [hφ_k2_eq, hredT, hpt_eq]
    exact (show Point.some _ _ himg = Point.some _ _ h1k by
      simp only [hx₁_div, hy₁_div]).trans hredφT.symm
  dsimp only
  intro T hT
  let shifted := Good₂'.image (fun U => T - U)
  have hsh_sub : shifted ⊆ S₂ := by
    intro x hx; obtain ⟨U, hU, rfl⟩ := Finset.mem_image.mp hx
    rw [sub_eq_add_neg]; exact hS₂_add T hT (-U) (hS₂_neg U (Finset.mem_filter.mp hU).1)
  have hsh_card : shifted.card = Good₂'.card :=
    Finset.card_image_of_injective _ fun a b hab => by simpa using congrArg (fun x => T - x) hab
  have hinter_pos : 0 < (Good₂' ∩ shifted).card := by
    have hunion := Finset.card_union_add_card_inter Good₂' shifted
    have hG2_sub : Good₂' ⊆ S₂ := fun x hx => (Finset.mem_filter.mp hx).1
    have hle_u := Finset.card_le_card (Finset.union_subset hG2_sub hsh_sub)
    have hℓ_bound' : 10 * D₀ + 20 < ℓ₂ := hℓ_bound
    nlinarith only [hunion, hle_u, hsh_card, hS₂_card, hGood₂'_card, hℓ_bound']
  obtain ⟨T₁, hT₁⟩ := Finset.card_pos.mp hinter_pos
  obtain ⟨hT₁G, hT₁sh⟩ := Finset.mem_inter.mp hT₁
  obtain ⟨T₂, hT₂G, hT₁_eq⟩ := Finset.mem_image.mp hT₁sh
  have hT_eq : T = T₁ + T₂ := by rw [← hT₁_eq, sub_add_cancel]
  rw [hT_eq, map_add, φ_k2.pointMap_add, φ_L2.pointMap_add, map_add,
    hmatch_good T₁ hT₁G, hmatch_good T₂ hT₂G]

private lemma reduced_endomorphism_quad_zero
    {L : Type u} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    {p : ℕ} (hp : p.Prime) [CharP 𝓀[L] p] {t : ℤ}
    (W_S : WeierstrassCurve 𝒪[L]) [W_S.IsElliptic] (hW_S_short : W_S.IsShortNF)
    (φ_L : TauCeti.Isogeny.Hom (W_S.baseChange L).toAffine (W_S.baseChange L).toAffine)
    (hφ_L_deg : φ_L.degree = p) (hφ_L_ne : φ_L ≠ 0)
    (hφ_L_quad : φ_L ^ 2 - t • φ_L + (p : ℤ) • 1 = 0)
    (P Q R U : 𝒪[L][X])
    (hQ_L_ne : Q.map (algebraMap 𝒪[L] L) ≠ 0) (hU_L_ne : U.map (algebraMap 𝒪[L] L) ≠ 0)
    (hX_PQ : (TauCeti.Isogeny.Hom.toIsogeny hφ_L_ne).fieldPullback
        (W_S.baseChange L).toAffine.genericX =
      algebraMap L[X] (W_S.baseChange L).toAffine.FunctionField (P.map (algebraMap 𝒪[L] L)) /
      algebraMap L[X] (W_S.baseChange L).toAffine.FunctionField (Q.map (algebraMap 𝒪[L] L)))
    (hY_RU : (TauCeti.Isogeny.Hom.toIsogeny hφ_L_ne).fieldPullback
        (W_S.baseChange L).toAffine.genericY =
      (algebraMap L[X] (W_S.baseChange L).toAffine.FunctionField (R.map (algebraMap 𝒪[L] L)) /
       algebraMap L[X] (W_S.baseChange L).toAffine.FunctionField (U.map (algebraMap 𝒪[L] L))) *
        (W_S.baseChange L).toAffine.genericY)
    (hQk_ne : Q.map (residue 𝒪[L]) ≠ 0) (hUk_ne : U.map (residue 𝒪[L]) ≠ 0)
    (ψ_k : TauCeti.Isogeny (W_S.map (residue 𝒪[L])).toAffine (W_S.map (residue 𝒪[L])).toAffine)
    (hψ_k_pbX : ψ_k.fieldPullback (W_S.map (residue 𝒪[L])).toAffine.genericX =
      algebraMap 𝓀[L][X] (W_S.map (residue 𝒪[L])).toAffine.FunctionField (P.map (residue 𝒪[L])) /
      algebraMap 𝓀[L][X] (W_S.map (residue 𝒪[L])).toAffine.FunctionField (Q.map (residue 𝒪[L])))
    (hψ_k_pbY : ψ_k.fieldPullback (W_S.map (residue 𝒪[L])).toAffine.genericY =
      (algebraMap 𝓀[L][X] (W_S.map (residue 𝒪[L])).toAffine.FunctionField (R.map (residue 𝒪[L])) /
       algebraMap 𝓀[L][X] (W_S.map (residue 𝒪[L])).toAffine.FunctionField (U.map (residue 𝒪[L]))) *
        (W_S.map (residue 𝒪[L])).toAffine.genericY) :
    let φ_k := TauCeti.Isogeny.Hom.ofIsogeny ψ_k
    φ_k ^ 2 - t • φ_k + (p : ℤ) • 1 = 0 := by
  let W_L : WeierstrassCurve L := W_S.baseChange L
  let E_k : WeierstrassCurve 𝓀[L] := W_S.map (residue 𝒪[L])
  have _ : W_L.IsElliptic := isElliptic_baseChange W_S
  have _ : E_k.IsElliptic := ⟨by rw [map_Δ]; exact W_S.isUnit_Δ.map _⟩
  let D₀ : ℕ := max (max P.natDegree Q.natDegree) (max R.natDegree U.natDegree)
  let φ_k : TauCeti.Isogeny.Hom E_k.toAffine E_k.toAffine := TauCeti.Isogeny.Hom.ofIsogeny ψ_k
  let err := φ_k ^ 2 - t • φ_k + (p : ℤ) • 1
  change err = 0
  by_contra herr_ne
  obtain ⟨ℓ₂, hℓ₂_gt, hℓ₂_prime⟩ :=
    Nat.exists_infinite_primes (max (max (10 * D₀ + 20) (p + 2)) (err.degree + 1) + 1)
  have hℓ₂_ne_p : ℓ₂ ≠ p := by
    have := (le_max_right (10 * D₀ + 20) (p + 2)).trans (le_max_left _ (err.degree + 1))
    omega
  obtain ⟨L₂, _, _, _, _, _, _, _, _, _, red₂, S₂, hS₂_card, hS₂_tor, hred₂_inj, hS₂_add, hS₂_neg,
    hφ₂_mem, _, hS₂_eval⟩ :=
    torsion_test_exists hp W_S φ_L hφ_L_deg hφ_L_ne P Q R U hX_PQ hY_RU hℓ₂_prime hℓ₂_ne_p
  let φ_k2 : TauCeti.Isogeny.Hom (E_k⁄𝓀[L₂]).toAffine (E_k⁄𝓀[L₂]).toAffine :=
    φ_k.map (algebraMap 𝓀[L] 𝓀[L₂])
  let φ_L2 : TauCeti.Isogeny.Hom (W_L⁄L₂).toAffine (W_L⁄L₂).toAffine :=
    φ_L.map (algebraMap L L₂)
  have hℓ_bound : 10 * D₀ + 20 < ℓ₂ := by
    have := (le_max_left (10 * D₀ + 20) (p + 2)).trans (le_max_left _ (err.degree + 1)); omega
  have hmatch_all : ∀ T ∈ S₂, φ_k2.pointMap (red₂ T) = red₂ (φ_L2.pointMap T) :=
    reduced_endomorphism_matches_torsion W_S hW_S_short φ_L P Q R U hQ_L_ne hU_L_ne hQk_ne hUk_ne
      ψ_k hψ_k_pbX hψ_k_pbY hℓ_bound red₂ S₂ hS₂_card hred₂_inj hS₂_add hS₂_neg hS₂_eval
  let err₂ : TauCeti.Isogeny.Hom (E_k⁄𝓀[L₂]).toAffine (E_k⁄𝓀[L₂]).toAffine :=
    err.map (algebraMap 𝓀[L] 𝓀[L₂])
  have herr₂_ne : err₂ ≠ 0 := by
    intro h0
    apply herr_ne (TauCeti.Isogeny.Hom.map_injective (algebraMap 𝓀[L] 𝓀[L₂]) _)
    have hz := map_zero
      (TauCeti.Isogeny.Hom.mapRingHom (W₁ := E_k.toAffine) (algebraMap 𝓀[L] 𝓀[L₂]))
    rw [TauCeti.Isogeny.Hom.mapRingHom_apply] at hz
    exact h0.trans hz.symm
  have herr₂_zero_on : ∀ T ∈ S₂, err₂.pointMap (red₂ T) = 0 := by
    intro T hT
    have hφ₂_quad : φ_L2 ^ 2 - t • φ_L2 + (p : ℤ) • 1 = 0 := by
      have h := congrArg
        (TauCeti.Isogeny.Hom.mapRingHom (W₁ := W_L.toAffine) (algebraMap L L₂)) hφ_L_quad
      simp only [map_add, map_sub, map_pow, map_zsmul, map_one, map_zero,
        TauCeti.Isogeny.Hom.mapRingHom_apply] at h
      exact h
    have hsq : (φ_k2 ^ 2).pointMap (red₂ T) = red₂ ((φ_L2 ^ 2).pointMap T) := by
      rw [sq, sq, TauCeti.Isogeny.Hom.mul_def, TauCeti.Isogeny.Hom.mul_def,
        TauCeti.Isogeny.Hom.comp_pointMap, TauCeti.Isogeny.Hom.comp_pointMap, hmatch_all T hT]
      exact hmatch_all _ (hφ₂_mem T hT)
    have herr₂_eq : err₂ = φ_k2 ^ 2 - t • φ_k2 + (p : ℤ) • 1 := by
      have h : (φ_k ^ 2 - t • φ_k + (p : ℤ) • 1).map (algebraMap 𝓀[L] 𝓀[L₂]) =
          (φ_k.map (algebraMap 𝓀[L] 𝓀[L₂])) ^ 2 - t • (φ_k.map (algebraMap 𝓀[L] 𝓀[L₂])) +
            (p : ℤ) • 1 := by
        rw [← TauCeti.Isogeny.Hom.mapRingHom_apply, map_add, map_sub, map_pow, map_zsmul,
          map_zsmul, map_one, TauCeti.Isogeny.Hom.mapRingHom_apply]
      exact h
    rw [herr₂_eq, TauCeti.Isogeny.Hom.add_pointMap, TauCeti.Isogeny.Hom.sub_pointMap,
      TauCeti.Isogeny.Hom.zsmul_pointMap, TauCeti.Isogeny.Hom.zsmul_pointMap,
      TauCeti.Isogeny.Hom.one_def, TauCeti.Isogeny.Hom.id_pointMap, hsq, hmatch_all T hT,
      ← map_zsmul, ← map_zsmul, ← map_sub, ← map_add]
    have h0 : (φ_L2 ^ 2).pointMap T - t • φ_L2.pointMap T + (p : ℤ) • T = 0 := by
      have h := congrArg (fun f : TauCeti.Isogeny.Hom (W_L⁄L₂).toAffine (W_L⁄L₂).toAffine =>
        f.pointMap T) hφ₂_quad
      rw [TauCeti.Isogeny.Hom.add_pointMap, TauCeti.Isogeny.Hom.sub_pointMap,
        TauCeti.Isogeny.Hom.zsmul_pointMap, TauCeti.Isogeny.Hom.zsmul_pointMap,
        TauCeti.Isogeny.Hom.one_def, TauCeti.Isogeny.Hom.id_pointMap,
        TauCeti.Isogeny.Hom.zero_pointMap] at h
      exact h
    rw [h0, map_zero]
  have herr₂_deg : err₂.degree = err.degree :=
    TauCeti.Isogeny.Hom.degree_map err (algebraMap 𝓀[L] 𝓀[L₂])
  have herr_deg_pos : 0 < err.degree := by
    let g := TauCeti.Isogeny.Hom.toIsogeny herr_ne
    rw [← TauCeti.Isogeny.Hom.ofIsogeny_toIsogeny herr_ne, TauCeti.Isogeny.Hom.degree_ofIsogeny]
    exact g.degree_pos
  have hdeg_lt_ℓ : err.degree < ℓ₂ := by
    have := le_max_right (max (10 * D₀ + 20) (p + 2)) (err.degree + 1); omega
  have hcop : Nat.Coprime err.degree ℓ₂ :=
    ((hℓ₂_prime.coprime_iff_not_dvd).mpr (Nat.not_dvd_of_pos_of_lt herr_deg_pos hdeg_lt_ℓ)).symm
  have hS₂_gt : 1 < S₂.card := by
    rw [hS₂_card]; have := hℓ₂_prime.two_le; nlinarith only [this]
  obtain ⟨T, hT_er⟩ := Finset.card_pos.mp (by
    have := Finset.pred_card_le_card_erase (s := S₂) (a := 0); omega : 0 < (S₂.erase 0).card)
  obtain ⟨hT0, hT⟩ := Finset.mem_erase.mp hT_er
  have h0_mem : 0 ∈ S₂ := by
    have := hS₂_add T hT (-T) (hS₂_neg T hT)
    rwa [add_neg_cancel] at this
  have hredT_ne : red₂ T ≠ 0 := fun h0 =>
    hT0 (hred₂_inj hT h0_mem (h0.trans (map_zero red₂).symm))
  have hℓ_redT : ℓ₂ • red₂ T = 0 := by
    rw [← map_nsmul, hS₂_tor T hT, map_zero]
  have hdeg_redT : err.degree • red₂ T = 0 := by
    have h := err₂.dual_pointMap_pointMap (red₂ T)
    rw [herr₂_zero_on T hT, err₂.dual.pointMap_zero, herr₂_deg] at h
    exact h.symm
  have hab : (1 : ℤ) = (err.degree : ℤ) * err.degree.gcdA ℓ₂ + (ℓ₂ : ℤ) * err.degree.gcdB ℓ₂ := by
    have h := Nat.gcd_eq_gcd_ab err.degree ℓ₂
    rw [hcop.gcd_eq_one, Nat.cast_one] at h; exact h
  have h1 : (1 : ℤ) • red₂ T = 0 := by
    rw [hab, add_zsmul, mul_comm (err.degree : ℤ), mul_zsmul, mul_comm (ℓ₂ : ℤ), mul_zsmul,
      natCast_zsmul, natCast_zsmul, hdeg_redT, hℓ_redT, smul_zero, smul_zero, add_zero]
  rw [one_zsmul] at h1
  exact hredT_ne h1

private lemma exists_reduction_cm_end_of_shortNF
    {L : Type u} [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L]
    {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) [CharP 𝓀[L] p]
    (h2k : (2 : 𝓀[L]) ≠ 0) (h3k : (3 : 𝓀[L]) ≠ 0) (h2O : IsUnit (2 : 𝒪[L]))
    {t : ℤ} (ht : t ^ 2 < 4 * (p : ℤ))
    (W_S : WeierstrassCurve 𝒪[L]) [W_S.IsElliptic] (hW_S_short : W_S.IsShortNF)
    (φ_L : TauCeti.Isogeny.Hom (W_S.baseChange L).toAffine (W_S.baseChange L).toAffine)
    (hφ_L_deg : φ_L.degree = p) (hφ_L_quad : φ_L ^ 2 - t • φ_L + (p : ℤ) • 1 = 0) :
    ∃ (E_k : WeierstrassCurve 𝓀[L]) (_ : E_k.IsElliptic),
      E_k.IsShortNF ∧
      ∃ φ_k : TauCeti.Isogeny.Hom E_k.toAffine E_k.toAffine,
        φ_k.degree = p ∧ φ_k ^ 2 - t • φ_k + (p : ℤ) • 1 = 0 := by
  let W_L : WeierstrassCurve L := W_S.baseChange L
  have hW_L_short : W_L.IsShortNF := shortNF_baseChange hW_S_short
  have _ : W_L.IsElliptic := isElliptic_baseChange W_S
  let E_k : WeierstrassCurve 𝓀[L] := W_S.map (residue 𝒪[L])
  have hE_k_short : E_k.IsShortNF :=
    ⟨by change residue 𝒪[L] W_S.a₁ = 0; rw [hW_S_short.a₁, map_zero],
     by change residue 𝒪[L] W_S.a₂ = 0; rw [hW_S_short.a₂, map_zero],
     by change residue 𝒪[L] W_S.a₃ = 0; rw [hW_S_short.a₃, map_zero]⟩
  have _ : E_k.IsElliptic := ⟨by rw [map_Δ]; exact W_S.isUnit_Δ.map _⟩
  have hφ_L_ne : φ_L ≠ 0 := by
    intro h0; rw [h0, TauCeti.Isogeny.Hom.degree_zero] at hφ_L_deg
    exact hp.ne_zero hφ_L_deg.symm
  let ψ_L := TauCeti.Isogeny.Hom.toIsogeny hφ_L_ne
  -- Step 2: Rational function representation and normalization to `𝒪[L][X]`.
  have h2L : (2 : L) ≠ 0 := by
    rw [← map_ofNat (algebraMap 𝒪[L] L) 2]
    exact (h2O.map _).ne_zero
  obtain ⟨P₀, Q₀, R₀, U₀, hQ₀, hU₀, hX₀, hY₀⟩ :=
    exists_ratFunc_pullback_shortNF h2L W_L hW_L_short ψ_L
  obtain ⟨P, Q, c₁, hc₁, hP_eq, hQ_eq, hPQ_prim⟩ := exists_primitive_pair P₀ Q₀ hQ₀
  obtain ⟨R, U, c₂, hc₂, hR_eq, hU_eq, hRU_prim⟩ := exists_primitive_pair R₀ U₀ hU₀
  have hC_ne : ∀ {c : L}, c ≠ 0 → algebraMap L[X] W_L.toAffine.FunctionField (C c) ≠ 0 := by
    intro c hc
    rw [← Polynomial.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply L L[X] W_L.toAffine.FunctionField]
    exact (map_ne_zero_iff _ (algebraMap L _).injective).mpr hc
  have hX_PQ : ψ_L.fieldPullback W_L.toAffine.genericX =
      algebraMap L[X] W_L.toAffine.FunctionField (P.map (algebraMap 𝒪[L] L)) /
      algebraMap L[X] W_L.toAffine.FunctionField (Q.map (algebraMap 𝒪[L] L)) := by
    rw [hX₀, hP_eq, hQ_eq, map_mul, map_mul]; exact (mul_div_mul_left _ _ (hC_ne hc₁)).symm
  have hY_RU : ψ_L.fieldPullback W_L.toAffine.genericY =
      (algebraMap L[X] W_L.toAffine.FunctionField (R.map (algebraMap 𝒪[L] L)) /
       algebraMap L[X] W_L.toAffine.FunctionField (U.map (algebraMap 𝒪[L] L))) *
        W_L.toAffine.genericY := by
    rw [hY₀, hR_eq, hU_eq, map_mul, map_mul, mul_div_mul_left _ _ (hC_ne hc₂)]
  -- Polynomial curve identity in `𝒪[L][X]` and its reduction in `𝓀[L][X]`.
  let a := W_S.a₄; let b := W_S.a₆; let a_k := E_k.a₄; let b_k := E_k.a₆
  let P_k := P.map (residue 𝒪[L]); let Q_k := Q.map (residue 𝒪[L])
  let R_k := R.map (residue 𝒪[L]); let U_k := U.map (residue 𝒪[L])
  have halg_inj_L := algebraMap_poly_injective W_L
  have halg_inj_k := algebraMap_poly_injective E_k
  have hpoly_id_O :
      (X ^ 3 + C a * X + C b) * R ^ 2 * Q ^ 3 =
        U ^ 2 * (P ^ 3 + C a * P * Q ^ 2 + C b * Q ^ 3) := by
    apply Polynomial.map_injective (algebraMap 𝒪[L] L) (IsFractionRing.injective 𝒪[L] L)
    apply halg_inj_L
    have hQ_ff : algebraMap L[X] W_L.toAffine.FunctionField (Q.map (algebraMap 𝒪[L] L)) ≠ 0 :=
      (map_ne_zero_iff _ halg_inj_L).mpr (by rw [hQ_eq]; exact mul_ne_zero (C_ne_zero.mpr hc₁) hQ₀)
    have hU_ff : algebraMap L[X] W_L.toAffine.FunctionField (U.map (algebraMap 𝒪[L] L)) ≠ 0 :=
      (map_ne_zero_iff _ halg_inj_L).mpr (by rw [hU_eq]; exact mul_ne_zero (C_ne_zero.mpr hc₂) hU₀)
    have heq_src := (Affine.equation_baseChange_iff ..).mp W_L.toAffine.equation_genericX_genericY
    have heq_img := congrArg ψ_L.fieldPullback heq_src
    simp only [map_add, map_mul, map_pow] at heq_img
    have ha1 : W_L.toAffine.a₁ = 0 := hW_L_short.a₁
    have ha2 : W_L.toAffine.a₂ = 0 := hW_L_short.a₂
    have ha3 : W_L.toAffine.a₃ = 0 := hW_L_short.a₃
    rw [ha1, ha2, ha3] at heq_src heq_img
    simp only [map_zero, zero_mul, add_zero] at heq_src heq_img
    rw [AlgHom.commutes, AlgHom.commutes, hX_PQ, hY_RU] at heq_img
    simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_C,
      Polynomial.map_X, map_mul, map_add, map_pow]
    simp only [← Polynomial.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply L L[X] W_L.toAffine.FunctionField,
      ← W_L.toAffine.genericX_eq_algebraMap]
    have ha_eq : algebraMap 𝒪[L] L a = W_L.toAffine.a₄ := rfl
    have hb_eq : algebraMap 𝒪[L] L b = W_L.toAffine.a₆ := rfl
    rw [ha_eq, hb_eq, ← heq_src]
    field_simp [hQ_ff, hU_ff] at heq_img
    linear_combination heq_img
  have hpoly_id_k :
      (X ^ 3 + C a_k * X + C b_k) * R_k ^ 2 * Q_k ^ 3 =
        U_k ^ 2 * (P_k ^ 3 + C a_k * P_k * Q_k ^ 2 + C b_k * Q_k ^ 3) := by
    have h := congrArg (Polynomial.map (residue 𝒪[L])) hpoly_id_O
    simpa [P_k, Q_k, R_k, U_k, a_k, b_k, E_k, a, b, Polynomial.map_mul, Polynomial.map_add,
      Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X] using h
  -- Step 3–4: Pick one large prime `ℓ₁` to prove `Q_k ≠ 0`, `P_k / Q_k` non-constant, `U_k ≠ 0`,
  -- and `Q_k.natDegree < P_k.natDegree`.
  let D₀ : ℕ := max (max P.natDegree Q.natDegree) (max R.natDegree U.natDegree)
  obtain ⟨ℓ₁, hℓ₁_gt, hℓ₁_prime⟩ := Nat.exists_infinite_primes (max (10 * D₀ + 20) (p + 2) + 1)
  have hℓ₁_ne_p : ℓ₁ ≠ p := by have := le_max_right (10 * D₀ + 20) (p + 2); omega
  obtain ⟨L₁, _, _, _, _, _, _, _, _, _, red₁, S₁, hS₁_card, _, hred₁_inj, hS₁_add, hS₁_neg,
    hφ₁_mem, hφ₁_inj, hS₁_eval⟩ :=
    torsion_test_exists hp W_S φ_L hφ_L_deg hφ_L_ne P Q R U hX_PQ hY_RU hℓ₁_prime hℓ₁_ne_p
  have hW_L1_short : (W_L⁄L₁).IsShortNF := shortNF_baseChange hW_L_short
  have hE_k1_short : (E_k⁄𝓀[L₁]).IsShortNF := shortNF_baseChange hE_k_short
  have hQ_L1_ne : Q.map (algebraMap 𝒪[L] L₁) ≠ 0 := by
    rw [show Q.map (algebraMap 𝒪[L] L₁) = (Q.map (algebraMap 𝒪[L] L)).map (algebraMap L L₁) by
      rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq 𝒪[L] L L₁]]
    exact Polynomial.map_ne_zero (by rw [hQ_eq]; exact mul_ne_zero (C_ne_zero.mpr hc₁) hQ₀)
  have hU_L1_ne : U.map (algebraMap 𝒪[L] L₁) ≠ 0 := by
    rw [show U.map (algebraMap 𝒪[L] L₁) = (U.map (algebraMap 𝒪[L] L)).map (algebraMap L L₁) by
      rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq 𝒪[L] L L₁]]
    exact Polynomial.map_ne_zero (by rw [hU_eq]; exact mul_ne_zero (C_ne_zero.mpr hc₂) hU₀)
  let Good₁ : Finset (W_L⁄L₁).toAffine.Point :=
    S₁.filter (fun T => T ≠ 0 ∧ (Q.map (algebraMap 𝒪[L] L₁)).eval T.xCoord ≠ 0 ∧
      (U.map (algebraMap 𝒪[L] L₁)).eval T.xCoord ≠ 0)
  have hGood₁_card : ℓ₁ ^ 2 ≤ Good₁.card + 1 + 4 * D₀ := by
    let B1 := S₁.filter (fun T => T ≠ 0 ∧ (Q.map (algebraMap 𝒪[L] L₁)).eval T.xCoord = 0)
    let B2 := S₁.filter (fun T => T ≠ 0 ∧ (U.map (algebraMap 𝒪[L] L₁)).eval T.xCoord = 0)
    have hbad_sub : S₁ \ Good₁ ⊆ {0} ∪ B1 ∪ B2 := by
      intro T hT
      obtain ⟨hTS, hnotG⟩ := Finset.mem_sdiff.mp hT
      by_cases hT0 : T = 0
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton.mpr hT0))
      · by_cases hQ0' : (Q.map (algebraMap 𝒪[L] L₁)).eval T.xCoord = 0
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨hTS, hT0, hQ0'⟩))
        · by_cases hU0' : (U.map (algebraMap 𝒪[L] L₁)).eval T.xCoord = 0
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hTS, hT0, hU0'⟩)
          · exact (hnotG (Finset.mem_filter.mpr ⟨hTS, hT0, hQ0', hU0'⟩)).elim
    have hbad_card : (S₁ \ Good₁).card ≤ 1 + 2 * D₀ + 2 * D₀ := by
      have h1 := (Finset.card_le_card hbad_sub).trans (Finset.card_union_le _ _)
      have h3 := Finset.card_union_le ({0} : Finset _) B1
      have hQdeg : (Q.map (algebraMap 𝒪[L] L₁)).natDegree ≤ D₀ :=
        Polynomial.natDegree_map_le.trans ((le_max_right _ _).trans (le_max_left _ _))
      have hUdeg : (U.map (algebraMap 𝒪[L] L₁)).natDegree ≤ D₀ :=
        Polynomial.natDegree_map_le.trans ((le_max_right _ _).trans (le_max_right _ _))
      have h4 : B1.card ≤ 2 * (Q.map (algebraMap 𝒪[L] L₁)).natDegree :=
        (Finset.card_le_card fun T hT => by simpa [B1] using hT).trans
          (card_eval_zero_le_two_mul_natDegree hW_L1_short S₁ id (Set.injOn_id _) hQ_L1_ne)
      have h5 : B2.card ≤ 2 * (U.map (algebraMap 𝒪[L] L₁)).natDegree :=
        (Finset.card_le_card fun T hT => by simpa [B2] using hT).trans
          (card_eval_zero_le_two_mul_natDegree hW_L1_short S₁ id (Set.injOn_id _) hU_L1_ne)
      simp only [Finset.card_singleton] at h3
      omega
    have hdiff : (S₁ \ Good₁).card + Good₁.card = S₁.card :=
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ S₁ : Good₁ ⊆ S₁)
    omega
  have hℓ₁_bound : 10 * D₀ + 20 < ℓ₁ := by
    have := le_max_left (10 * D₀ + 20) (p + 2); omega
  -- Fact A: `Q_k ≠ 0`.
  have hQk_ne : Q_k ≠ 0 := by
    intro hQk0
    have hPk_ne : P_k ≠ 0 := hPQ_prim.resolve_right (by simpa [Q_k] using hQk0)
    have hPk'_ne : P_k.map (algebraMap 𝓀[L] 𝓀[L₁]) ≠ 0 := Polynomial.map_ne_zero hPk_ne
    have hsub : Good₁ ⊆
        S₁.filter (fun T => red₁ T ≠ 0 ∧
          (P_k.map (algebraMap 𝓀[L] 𝓀[L₁])).eval (red₁ T).xCoord = 0) := by
      intro T hT
      obtain ⟨hTS, hT0, hQx, hUx⟩ := Finset.mem_filter.mp hT
      obtain ⟨x₀, y₀, x₁, y₁, h0, h1, h0k, h1k, rfl, hφT, hredT, _, heval⟩ := hS₁_eval T hTS hT0
      rw [Point.xCoord_some] at hQx hUx
      have hPx0 := (heval hQx hUx).1
      rw [show Q.map (residue 𝒪[L]) = 0 from hQk0, Polynomial.map_zero, Polynomial.eval_zero,
        mul_zero] at hPx0
      exact Finset.mem_filter.mpr ⟨hTS, by rw [hredT]; exact Point.some_ne_zero h0k,
        by rw [hredT, Point.xCoord_some]; exact hPx0⟩
    have hPdeg : (P_k.map (algebraMap 𝓀[L] 𝓀[L₁])).natDegree ≤ D₀ :=
      (Polynomial.natDegree_map_le.trans Polynomial.natDegree_map_le).trans
        ((le_max_left _ _).trans (le_max_left _ _))
    have hle : Good₁.card ≤ 2 * D₀ :=
      (Finset.card_le_card fun T hT => by simpa using hsub hT).trans
        ((card_eval_zero_le_two_mul_natDegree hE_k1_short S₁ red₁ hred₁_inj hPk'_ne).trans
          (Nat.mul_le_mul_left 2 hPdeg))
    nlinarith only [hGood₁_card, hle, hℓ₁_bound]
  -- Fact B: `P_k / Q_k` is non-constant over `𝓀[L]`.
  have hPQ_nonconst : ∀ c : 𝓀[L], P_k ≠ C c * Q_k := by
    intro c hc
    have hQk'_ne : Q_k.map (algebraMap 𝓀[L] 𝓀[L₁]) ≠ 0 := Polynomial.map_ne_zero hQk_ne
    let B1 : Finset (W_L⁄L₁).toAffine.Point := S₁.filter (fun T => red₁ T ≠ 0 ∧
      (Q_k.map (algebraMap 𝓀[L] 𝓀[L₁])).eval (red₁ T).xCoord = 0)
    let B2 : Finset (W_L⁄L₁).toAffine.Point := S₁.filter (fun T =>
      red₁ ((φ_L.map (algebraMap L L₁)).pointMap T) ≠ 0 ∧
      (red₁ ((φ_L.map (algebraMap L L₁)).pointMap T)).xCoord = algebraMap 𝓀[L] 𝓀[L₁] c)
    have hsub : Good₁ ⊆ B1 ∪ B2 := by
      intro T hT
      obtain ⟨hTS, hT0, hQx, hUx⟩ := Finset.mem_filter.mp hT
      obtain ⟨x₀, y₀, x₁, y₁, h0, h1, h0k, h1k, rfl, hφT, hredT, hredφT, heval⟩ :=
        hS₁_eval T hTS hT0
      rw [Point.xCoord_some] at hQx hUx
      by_cases hQkx : (Q_k.map (algebraMap 𝓀[L] 𝓀[L₁])).eval (residue 𝒪[L₁] x₀) = 0
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hTS,
          by rw [hredT]; exact Point.some_ne_zero h0k,
          by rw [hredT, Point.xCoord_some]; exact hQkx⟩)
      · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hTS,
          by rw [hredφT]; exact Point.some_ne_zero h1k, ?_⟩)
        have hPx := (heval hQx hUx).1
        change (P_k.map (algebraMap 𝓀[L] 𝓀[L₁])).eval (residue 𝒪[L₁] x₀) =
          residue 𝒪[L₁] x₁ * (Q_k.map (algebraMap 𝓀[L] 𝓀[L₁])).eval (residue 𝒪[L₁] x₀) at hPx
        rw [hc, Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_C] at hPx
        have hx1 : residue 𝒪[L₁] x₁ = algebraMap 𝓀[L] 𝓀[L₁] c :=
          mul_right_cancel₀ hQkx hPx.symm
        rw [hredφT, Point.xCoord_some, hx1]
    have hQdeg : (Q_k.map (algebraMap 𝓀[L] 𝓀[L₁])).natDegree ≤ D₀ :=
      (Polynomial.natDegree_map_le.trans Polynomial.natDegree_map_le).trans
        ((le_max_right _ _).trans (le_max_left _ _))
    have hle : Good₁.card ≤ 2 * D₀ + 2 := by
      have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le B1 B2)
      have h2 : B1.card ≤ 2 * D₀ :=
        (Finset.card_le_card fun T hT => by simpa [B1] using hT).trans
          ((card_eval_zero_le_two_mul_natDegree hE_k1_short S₁ red₁ hred₁_inj hQk'_ne).trans
            (Nat.mul_le_mul_left 2 hQdeg))
      have h3 : B2.card ≤ 2 :=
        (Finset.card_le_card fun T hT => by simpa [B2] using hT).trans
          (card_x_fiber_le_two hE_k1_short S₁
            (fun T : (W_L⁄L₁).toAffine.Point => red₁ ((φ_L.map (algebraMap L L₁)).pointMap T))
            hφ₁_inj (algebraMap 𝓀[L] 𝓀[L₁] c))
      omega
    nlinarith only [hGood₁_card, hle, hℓ₁_bound]
  -- Fact C: `U_k ≠ 0`.
  have hUk_ne : U_k ≠ 0 := by
    intro hUk0
    have hRk_ne : R_k ≠ 0 := hRU_prim.resolve_right (by simpa [U_k] using hUk0)
    rw [hUk0, zero_pow two_ne_zero, zero_mul] at hpoly_id_k
    have hcub : (X ^ 3 + C a_k * X + C b_k : 𝓀[L][X]) ≠ 0 := by
      intro h0
      have := congrArg (fun p : 𝓀[L][X] => p.coeff 3) h0
      simp at this
    exact mul_ne_zero (mul_ne_zero hcub (pow_ne_zero 2 hRk_ne)) (pow_ne_zero 3 hQk_ne) hpoly_id_k
  -- Step 5: Construct `(fX, fY)` in `E_k.toAffine.FunctionField` and prove `MapsInfinity`.
  let fX : E_k.toAffine.FunctionField :=
    algebraMap 𝓀[L][X] E_k.toAffine.FunctionField P_k /
    algebraMap 𝓀[L][X] E_k.toAffine.FunctionField Q_k
  let fY : E_k.toAffine.FunctionField :=
    (algebraMap 𝓀[L][X] E_k.toAffine.FunctionField R_k /
     algebraMap 𝓀[L][X] E_k.toAffine.FunctionField U_k) * E_k.toAffine.genericY
  have hQk_ff : algebraMap 𝓀[L][X] E_k.toAffine.FunctionField Q_k ≠ 0 :=
    (map_ne_zero_iff _ halg_inj_k).mpr hQk_ne
  have hUk_ff : algebraMap 𝓀[L][X] E_k.toAffine.FunctionField U_k ≠ 0 :=
    (map_ne_zero_iff _ halg_inj_k).mpr hUk_ne
  have hf_eq : (E_k.toAffine⁄E_k.toAffine.FunctionField).toAffine.Equation fX fY :=
    equation_ratFunc_of_poly_id E_k hE_k_short hQk_ff hUk_ff hpoly_id_k
  have hfX_trans : Transcendental 𝓀[L] fX :=
    transcendental_div_of_not_const hQk_ne hPQ_nonconst
  -- Prove `Q_k.natDegree < P_k.natDegree` (so `1 < E_k.infinityPlace fX`, giving `MapsInfinity`).
  have hdeg_lt : Q_k.natDegree < P_k.natDegree := by
    by_contra hle
    push Not at hle
    obtain ⟨c, hQ₀_ns, ψ_tr, hψ_tr_pbX, hψ_tr_pbY⟩ :=
      exists_translated_isogeny_of_deg_le E_k hE_k_short hQk_ne hUk_ne hPQ_nonconst hle hf_eq
    let ι₁ := algebraMap 𝓀[L] 𝓀[L₁]
    let Good₁' : Finset (W_L⁄L₁).toAffine.Point :=
      Good₁.filter (fun T => (Q_k.map ι₁).eval (red₁ T).xCoord ≠ 0 ∧
        (U_k.map ι₁).eval (red₁ T).xCoord ≠ 0 ∧
        (red₁ ((φ_L.map (algebraMap L L₁)).pointMap T)).xCoord ≠ ι₁ c)
    have hGood₁'_card : ℓ₁ ^ 2 ≤ Good₁'.card + 1 + 8 * D₀ + 2 := by
      have hQk'_ne : Q_k.map ι₁ ≠ 0 := Polynomial.map_ne_zero hQk_ne
      have hUk'_ne : U_k.map ι₁ ≠ 0 := Polynomial.map_ne_zero hUk_ne
      let B1 : Finset (W_L⁄L₁).toAffine.Point :=
        S₁.filter (fun T => red₁ T ≠ 0 ∧ (Q_k.map ι₁).eval (red₁ T).xCoord = 0)
      let B2 : Finset (W_L⁄L₁).toAffine.Point :=
        S₁.filter (fun T => red₁ T ≠ 0 ∧ (U_k.map ι₁).eval (red₁ T).xCoord = 0)
      let B3 : Finset (W_L⁄L₁).toAffine.Point :=
        S₁.filter (fun T => red₁ ((φ_L.map (algebraMap L L₁)).pointMap T) ≠ 0 ∧
          (red₁ ((φ_L.map (algebraMap L L₁)).pointMap T)).xCoord = ι₁ c)
      have hbad : Good₁ \ Good₁' ⊆ B1 ∪ B2 ∪ B3 := by
        intro T hT
        obtain ⟨hTG, hnotG'⟩ := Finset.mem_sdiff.mp hT
        obtain ⟨hTS, hT0, _⟩ := Finset.mem_filter.mp hTG
        obtain ⟨_, _, _, _, _, _, h0k, h1k, _, _, hredT, hredφT, _⟩ := hS₁_eval T hTS hT0
        have hredT0 : red₁ T ≠ 0 := by rw [hredT]; exact Point.some_ne_zero h0k
        have hredφ0 : red₁ ((φ_L.map (algebraMap L L₁)).pointMap T) ≠ 0 := by
          rw [hredφT]; exact Point.some_ne_zero h1k
        by_cases hQ0' : (Q_k.map ι₁).eval (red₁ T).xCoord = 0
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨hTS, hredT0, hQ0'⟩))
        · by_cases hU0' : (U_k.map ι₁).eval (red₁ T).xCoord = 0
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨hTS, hredT0, hU0'⟩))
          · by_cases hxc : (red₁ ((φ_L.map (algebraMap L L₁)).pointMap T)).xCoord = ι₁ c
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hTS, hredφ0, hxc⟩)
            · exact (hnotG' (Finset.mem_filter.mpr ⟨hTG, hQ0', hU0', hxc⟩)).elim
      have hbad_le : (Good₁ \ Good₁').card ≤ 4 * D₀ + 2 := by
        have h1 := (Finset.card_le_card hbad).trans (Finset.card_union_le _ _)
        have h2 := Finset.card_union_le B1 B2
        have hQdeg : (Q_k.map ι₁).natDegree ≤ D₀ :=
          (Polynomial.natDegree_map_le.trans Polynomial.natDegree_map_le).trans
            ((le_max_right _ _).trans (le_max_left _ _))
        have hUdeg : (U_k.map ι₁).natDegree ≤ D₀ :=
          (Polynomial.natDegree_map_le.trans Polynomial.natDegree_map_le).trans
            ((le_max_right _ _).trans (le_max_right _ _))
        have hQ_le : B1.card ≤ 2 * D₀ :=
          (Finset.card_le_card fun T hT => by simpa [B1] using hT).trans
            ((card_eval_zero_le_two_mul_natDegree hE_k1_short S₁ red₁ hred₁_inj
              hQk'_ne).trans (Nat.mul_le_mul_left 2 hQdeg))
        have hU_le : B2.card ≤ 2 * D₀ :=
          (Finset.card_le_card fun T hT => by simpa [B2] using hT).trans
            ((card_eval_zero_le_two_mul_natDegree hE_k1_short S₁ red₁ hred₁_inj
              hUk'_ne).trans (Nat.mul_le_mul_left 2 hUdeg))
        have hc_le : B3.card ≤ 2 :=
          (Finset.card_le_card fun T hT => by simpa [B3] using hT).trans
            (card_x_fiber_le_two hE_k1_short S₁
              (fun T : (W_L⁄L₁).toAffine.Point => red₁ ((φ_L.map (algebraMap L L₁)).pointMap T))
              hφ₁_inj (ι₁ c))
        omega
      have hdiff : (Good₁ \ Good₁').card + Good₁'.card = Good₁.card :=
        Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ Good₁ : Good₁' ⊆ Good₁)
      omega
    have hpair : ∃ T₁ ∈ Good₁', ∃ T₂ ∈ Good₁', T₁ + T₂ ∈ Good₁' := by
      obtain ⟨T₁, hT₁⟩ := Finset.card_pos.mp
        (by nlinarith only [hGood₁'_card, hℓ₁_bound] : 0 < Good₁'.card)
      let shifted := Good₁'.image (fun T => T₁ + T)
      have hsh_sub : shifted ⊆ S₁ := by
        intro x hx; obtain ⟨T₂, hT₂, rfl⟩ := Finset.mem_image.mp hx
        exact hS₁_add T₁ (Finset.mem_filter.mp (Finset.mem_filter.mp hT₁).1).1 T₂
          (Finset.mem_filter.mp (Finset.mem_filter.mp hT₂).1).1
      have hsh_card : shifted.card = Good₁'.card :=
        Finset.card_image_of_injective _ (add_right_injective T₁)
      have hinter_pos : 0 < (Good₁' ∩ shifted).card := by
        have hunion := Finset.card_union_add_card_inter Good₁' shifted
        have hG'_sub : Good₁' ⊆ S₁ := fun x hx =>
          (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
        have hle_u := Finset.card_le_card (Finset.union_subset hG'_sub hsh_sub)
        nlinarith only [hunion, hle_u, hsh_card, hS₁_card, hGood₁'_card, hℓ₁_bound]
      obtain ⟨Z, hZ⟩ := Finset.card_pos.mp hinter_pos
      obtain ⟨hZG, hZsh⟩ := Finset.mem_inter.mp hZ
      obtain ⟨T₂, hT₂, rfl⟩ := Finset.mem_image.mp hZsh
      exact ⟨T₁, hT₁, T₂, hT₂, hZG⟩
    let c₁ := algebraMap 𝓀[L] 𝓀[L₁] c
    have hQ₀'_ns : (E_k⁄𝓀[L₁]).toAffine.Nonsingular c₁ 0 := by
      have h := (E_k.toAffine.map_nonsingular (algebraMap 𝓀[L] 𝓀[L₁]).injective c 0).mpr hQ₀_ns
      rwa [map_zero] at h
    let Q₀' : (E_k⁄𝓀[L₁]).toAffine.Point := .some c₁ 0 hQ₀'_ns
    let ψ_tr₁ : TauCeti.Isogeny (E_k⁄𝓀[L₁]).toAffine (E_k⁄𝓀[L₁]).toAffine :=
      ψ_tr.map (algebraMap 𝓀[L] 𝓀[L₁])
    let φ_tr₁ : TauCeti.Isogeny.Hom (E_k⁄𝓀[L₁]).toAffine (E_k⁄𝓀[L₁]).toAffine :=
      TauCeti.Isogeny.Hom.ofIsogeny ψ_tr₁
    let φ_L1 : TauCeti.Isogeny.Hom (W_L⁄L₁).toAffine (W_L⁄L₁).toAffine :=
      φ_L.map (algebraMap L L₁)
    have hψ_tr_eval : ∀ T ∈ Good₁', φ_tr₁.pointMap (red₁ T) = red₁ (φ_L1.pointMap T) + Q₀' := by
      intro T hT
      obtain ⟨hTG, hQk0', hUk0', hxc'⟩ := Finset.mem_filter.mp hT
      obtain ⟨hTS, hT0, hQx, hUx⟩ := Finset.mem_filter.mp hTG
      obtain ⟨x₀, y₀, x₁, y₁, h0, h1, h0k, h1k, rfl, hφT, hredT, hredφT, heval⟩ :=
        hS₁_eval T hTS hT0
      rw [Point.xCoord_some] at hQx hUx
      rw [hredT, Point.xCoord_some] at hQk0' hUk0'
      rw [hredφT, Point.xCoord_some] at hxc'
      obtain ⟨hPx, hRy⟩ := heval hQx hUx
      have hpt := pointMap_translated_of_ratFunc E_k hE_k_short ψ_tr hψ_tr_pbX hψ_tr_pbY
        hQ₀'_ns h0k h1k hQk0' hUk0' hxc' hPx hRy
      rw [hredT]
      exact hpt.trans (congrArg (· + Q₀') hredφT.symm)
    obtain ⟨T₁, hT₁, T₂, hT₂, hT12⟩ := hpair
    have hsum_eq := hψ_tr_eval (T₁ + T₂) hT12
    rw [map_add, φ_tr₁.pointMap_add, hψ_tr_eval T₁ hT₁, hψ_tr_eval T₂ hT₂,
      φ_L1.pointMap_add, map_add] at hsum_eq
    have hQ₀'_zero : Q₀' = 0 := by
      have h1 := congrArg (fun x => x - (red₁ (φ_L1.pointMap T₁) +
          red₁ (φ_L1.pointMap T₂) + Q₀')) hsum_eq
      abel_nf at h1; exact h1
    exact Point.some_ne_zero hQ₀'_ns hQ₀'_zero
  -- Step 6: Now `1 < E_k.infinityPlace fX`, so `(fX, fY)` defines an isogeny `φ_k : E_k → E_k`.
  have hfX_inf : 1 < E_k.toAffine.infinityPlace fX := by
    have hPk_ne : P_k ≠ 0 := fun h0 => hPQ_nonconst 0 (by simp [h0])
    dsimp only [fX]
    rw [map_div₀, E_k.toAffine.infinityPlace_algebraMap_polynomial hPk_ne,
      E_k.toAffine.infinityPlace_algebraMap_polynomial hQk_ne,
      ← WithZero.exp_sub, ← WithZero.exp_zero, WithZero.exp_lt_exp]
    omega
  let ψ_k : TauCeti.Isogeny E_k.toAffine E_k.toAffine :=
    { pullback := (functionFieldLift hf_eq hfX_trans).comp (IsScalarTower.toAlgHom 𝓀[L] _ _)
      mapsInfinity := TauCeti.CoordinatePullback.mapsInfinity_of_one_lt_infinityPlace _
        (algebraMap 𝓀[L][X] E_k.toAffine.CoordinateRing X) (by
          simpa only [AlgHom.comp_apply, IsScalarTower.toAlgHom_apply,
            ← IsScalarTower.algebraMap_apply, ← genericX_eq_algebraMap,
            functionFieldLift_genericX] using hfX_inf) }
  have hψ_k_pbX : ψ_k.fieldPullback E_k.toAffine.genericX = fX := by
    rw [E_k.toAffine.genericX_eq_algebraMap,
      IsScalarTower.algebraMap_apply 𝓀[L][X] E_k.toAffine.CoordinateRing E_k.toAffine.FunctionField,
      TauCeti.Isogeny.fieldPullback_algebraMap]
    simpa only [ψ_k, AlgHom.comp_apply, IsScalarTower.toAlgHom_apply,
      ← IsScalarTower.algebraMap_apply 𝓀[L][X] E_k.toAffine.CoordinateRing
        E_k.toAffine.FunctionField, ← E_k.toAffine.genericX_eq_algebraMap] using
      functionFieldLift_genericX hf_eq hfX_trans
  have hψ_k_pbY : ψ_k.fieldPullback E_k.toAffine.genericY = fY := by
    rw [E_k.toAffine.genericY_def, TauCeti.Isogeny.fieldPullback_algebraMap]
    simpa only [ψ_k, AlgHom.comp_apply, IsScalarTower.toAlgHom_apply,
      ← E_k.toAffine.genericY_def] using functionFieldLift_genericY hf_eq hfX_trans
  let φ_k : TauCeti.Isogeny.Hom E_k.toAffine E_k.toAffine := TauCeti.Isogeny.Hom.ofIsogeny ψ_k
  -- Step 7: Pick a second prime `ℓ₂` exceeding `(φ_k² - t φ_k + p).degree` to prove
  -- `φ_k² - t φ_k + p = 0`.
  have hQ_L_ne : Q.map (algebraMap 𝒪[L] L) ≠ 0 := by
    rw [hQ_eq]; exact mul_ne_zero (C_ne_zero.mpr hc₁) hQ₀
  have hU_L_ne : U.map (algebraMap 𝒪[L] L) ≠ 0 := by
    rw [hU_eq]; exact mul_ne_zero (C_ne_zero.mpr hc₂) hU₀
  have herr_zero : φ_k ^ 2 - t • φ_k + (p : ℤ) • 1 = 0 :=
    reduced_endomorphism_quad_zero hp W_S hW_S_short φ_L hφ_L_deg hφ_L_ne hφ_L_quad
      P Q R U hQ_L_ne hU_L_ne hX_PQ hY_RU hQk_ne hUk_ne ψ_k hψ_k_pbX hψ_k_pbY
  have hφ_k_deg : φ_k.degree = p :=
    degree_eq_prime_of_cm_quad h2k h3k E_k hE_k_short hp hp5 ht φ_k herr_zero
  exact ⟨E_k, inferInstance, hE_k_short, φ_k, hφ_k_deg, herr_zero⟩

/-- **Reduction of a CM endomorphism at good reduction**: given an elliptic curve `W` with good
reduction over a nonarchimedean local field `L` of residue characteristic `p ≥ 5` and an
endomorphism `φ` with `φ.degree = p` and `φ² - t φ + p = 0` (`t² < 4p`), the reduced elliptic
curve `E_k` over `𝓀[L]` (in short normal form) admits an endomorphism `φ_k` with `φ_k.degree = p`
and `φ_k² - t φ_k + p = 0`. -/
theorem exists_reduction_cm_end
    {L : Type u} [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L]
    {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) [CharP 𝓀[L] p]
    {t : ℤ} (ht : t ^ 2 < 4 * (p : ℤ))
    (W : WeierstrassCurve L) [W.IsElliptic] [IsMinimal 𝒪[L] W]
    (hgood : W.HasGoodReduction 𝒪[L])
    (φ : TauCeti.Isogeny.Hom W.toAffine W.toAffine)
    (hdeg : φ.degree = p) (hφ : φ ^ 2 - t • φ + (p : ℤ) • 1 = 0) :
    ∃ (E_k : WeierstrassCurve 𝓀[L]) (_ : E_k.IsElliptic),
      E_k.IsShortNF ∧
      ∃ φ_k : TauCeti.Isogeny.Hom E_k.toAffine E_k.toAffine,
        φ_k.degree = p ∧ φ_k ^ 2 - t • φ_k + (p : ℤ) • 1 = 0 := by
  have h2k : (2 : 𝓀[L]) ≠ 0 := fun h0 => Nat.not_dvd_of_pos_of_lt (by norm_num) (by omega)
    ((CharP.cast_eq_zero_iff 𝓀[L] p 2).mp (by simpa using h0))
  have h3k : (3 : 𝓀[L]) ≠ 0 := fun h0 => Nat.not_dvd_of_pos_of_lt (by norm_num) (by omega)
    ((CharP.cast_eq_zero_iff 𝓀[L] p 3).mp (by simpa using h0))
  have h2O : IsUnit (2 : 𝒪[L]) := notMem_maximalIdeal.mp fun hm => h2k (by
    have h : residue 𝒪[L] (2 : 𝒪[L]) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hm
    rwa [map_ofNat] at h)
  have h3O : IsUnit (3 : 𝒪[L]) := notMem_maximalIdeal.mp fun hm => h3k (by
    have h : residue 𝒪[L] (3 : 𝒪[L]) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hm
    rwa [map_ofNat] at h)
  let _ : Invertible (2 : 𝒪[L]) := h2O.invertible
  let _ : Invertible (3 : 𝒪[L]) := h3O.invertible
  let W_int : WeierstrassCurve 𝒪[L] := W.integralModel 𝒪[L]
  have hW_int_Δ : IsUnit W_int.Δ := (hasGoodReduction_iff_isUnit_integralModel_Δ 𝒪[L] W).mp hgood
  let C_nf : VariableChange 𝒪[L] := W_int.toShortNF
  let W_S : WeierstrassCurve 𝒪[L] := C_nf • W_int
  have hW_S_short : W_S.IsShortNF := W_int.toShortNF_spec
  have _ : W_S.IsElliptic :=
    ⟨by rw [WeierstrassCurve.variableChange_Δ]; exact ((Units.isUnit C_nf.u⁻¹).pow 12).mul hW_int_Δ⟩
  have hCL_aff : C_nf.baseChange L • W.toAffine = (W_S.baseChange L).toAffine :=
    congrArg WeierstrassCurve.toAffine (by
      change C_nf.map (algebraMap 𝒪[L] L) • W = W_S.map (algebraMap 𝒪[L] L)
      rw [← baseChange_integralModel_eq 𝒪[L] W]
      exact (WeierstrassCurve.map_variableChange W_int C_nf (algebraMap 𝒪[L] L)).symm)
  have hCLinv_aff : (C_nf.baseChange L)⁻¹ • (W_S.baseChange L).toAffine = W.toAffine := by
    rw [← hCL_aff, inv_smul_smul]
  let α := TauCeti.Isogeny.Hom.ofIsogeny (TauCeti.Isogeny.variableChangeIsogeny _ hCL_aff)
  let β := TauCeti.Isogeny.Hom.ofIsogeny (TauCeti.Isogeny.variableChangeIsogeny _ hCLinv_aff)
  have hβα : β.comp α = 1 := by
    dsimp only [α, β]
    rw [TauCeti.Isogeny.Hom.ofIsogeny_comp_ofIsogeny,
      TauCeti.Isogeny.variableChangeIsogeny_inv_comp,
      ← TauCeti.Isogeny.Hom.id_def, ← TauCeti.Isogeny.Hom.one_def]
  have hαβ : α.comp β = 1 := by
    dsimp only [α, β]
    rw [TauCeti.Isogeny.Hom.ofIsogeny_comp_ofIsogeny, TauCeti.Isogeny.variableChangeIsogeny_comp,
      show TauCeti.Isogeny.variableChangeIsogeny (C_nf.baseChange L * (C_nf.baseChange L)⁻¹)
          (by rw [mul_smul, hCLinv_aff, hCL_aff]) =
        TauCeti.Isogeny.id (W_S.baseChange L).toAffine by
        rw [← TauCeti.Isogeny.variableChangeIsogeny_one (one_smul _ _)]
        exact (TauCeti.Isogeny.variableChangeIsogeny_inj _ _ _ _).mpr (mul_inv_cancel _),
      ← TauCeti.Isogeny.Hom.id_def, ← TauCeti.Isogeny.Hom.one_def]
  let φ_L : TauCeti.Isogeny.Hom (W_S.baseChange L).toAffine (W_S.baseChange L).toAffine :=
    (α.comp φ).comp β
  have hφ_L_quad : φ_L ^ 2 - t • φ_L + (p : ℤ) • 1 = 0 := by
    have hsq : φ_L ^ 2 = (α.comp (φ ^ 2)).comp β := by
      rw [sq, sq, TauCeti.Isogeny.Hom.mul_def, TauCeti.Isogeny.Hom.mul_def]
      dsimp only [φ_L]; simp only [TauCeti.Isogeny.Hom.comp_assoc]
      rw [← TauCeti.Isogeny.Hom.comp_assoc β α, hβα, TauCeti.Isogeny.Hom.one_def,
        TauCeti.Isogeny.Hom.id_comp]
    have hconj : (α.comp (φ ^ 2 - t • φ + (p : ℤ) • 1)).comp β =
        φ_L ^ 2 - t • φ_L + (p : ℤ) • 1 := by
      simp only [TauCeti.Isogeny.Hom.comp_add, TauCeti.Isogeny.Hom.comp_sub,
        TauCeti.Isogeny.Hom.add_comp, TauCeti.Isogeny.Hom.sub_comp,
        TauCeti.Isogeny.Hom.comp_zsmul, TauCeti.Isogeny.Hom.zsmul_comp,
        ← hsq, TauCeti.Isogeny.Hom.one_def, TauCeti.Isogeny.Hom.comp_id, hαβ]
      rfl
    rw [← hconj, hφ, TauCeti.Isogeny.Hom.comp_zero, TauCeti.Isogeny.Hom.zero_comp]
  have hφ_L_deg : φ_L.degree = p := by
    simp [φ_L, α, β, TauCeti.Isogeny.Hom.degree_comp, TauCeti.Isogeny.Hom.degree_ofIsogeny,
      TauCeti.Isogeny.degree_variableChangeIsogeny, hdeg]
  exact exists_reduction_cm_end_of_shortNF hp hp5 h2k h3k h2O ht W_S hW_S_short φ_L
    hφ_L_deg hφ_L_quad

end Papers.arxiv_2208_01634
