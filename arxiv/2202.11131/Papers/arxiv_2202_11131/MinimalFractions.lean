module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masood Aryapoor, "Rational twisted series",
   arXiv:2202.11131, https://arxiv.org/abs/2202.11131. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.RingTheory.OreLocalization.SkewFractionField.Basic
public import PaperLib.RingTheory.OreLocalization.SkewFractionField.LaurentSeries
public import Papers.arxiv_2202_11131.Basic
public import Papers.arxiv_2202_11131.HadamardAndIdeals
import PaperLib.Algebra.OreExtension.Opposite
import Mathlib.Algebra.Field.Opposite
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Minimal Fractions, Twisted Reciprocals, and Rank of Rational Twisted Series (Section 6.1–6.3)

This module formalizes Sections 6.1–6.3 of Masood Aryapoor's *"Rational twisted series"*
(`arXiv:2202.11131`) under standard Lean axioms, for a commutative field `K` and a field
automorphism `σ : K ≃+* K`:

- **Automorphism bridges and right Euclidean division**: `skewPolyEquivSkewPolynomialRing`,
  `seriesToLaurent` (injective causal embedding agreeing with `SkewFractionField.toLaurentSeries`
  on rational fractions), `exists_right_fraction_of_isRational`, and `exists_right_div_mod`.
- **Coprimality, comaximality, and minimal fractions (`Section 6.1`)**: `LeftCoprime`,
  `RightCoprime`, `leftCoprime_iff_right_comaximal`, `IsMinimalLeftFraction`,
  `IsMinimalRightFraction`, existence, uniqueness, and divisibility,
  and `minimalRightNum` / `minimalRightDen`.
- **Twisted reciprocals, minimal twisted polynomial, and rank (`Section 6.2–6.3`)**:
  `leftReciprocal` (`Q_*`), `rightReciprocal` (`Q^*`), `rightReciprocal_X_pow_mul_leftReciprocal`,
  `polyDegree : WithBot ℕ` (`⊥` at `0`), `IsMinimalTwistedPoly`, `minPoly`, Proposition
  `(P)reciprocal` (`minPoly_eq_X_pow_mul_leftReciprocal_and_rightReciprocal_eq`), and
  `rank_eq_max_degree` covering `f = 0` uniformly.

## Source correspondence

- `RationalTwistedSeries_arxiv.tex` (`arXiv:2202.11131`):
  Section 6.1 (`L580–600`, ), Section 6.2 (`L602–607`),
  Section 6.3 (`L609–666`, ).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2202_11131

open Multiplicative MulOpposite PaperLib
open scoped Papers.arxiv_2202_11131

section AutomorphismBridges

private lemma ringEquiv_pow_apply {K : Type*} [Ring K] (σ : K ≃+* K) (n : ℕ) (a : K) :
    (σ ^ n) a = ((σ : K →+* K)^[n]) a := by
  induction n generalizing a with
  | zero => simp
  | succ n ih => rw [RingEquiv.pow_succ_apply, Function.iterate_succ_apply', ih]; rfl

private lemma ringEquiv_symm_iterate_iterate {K : Type*} [Ring K] (σ : K ≃+* K) :
    ∀ (n : ℕ) (a : K), (σ.symm^[n]) (((σ : K →+* K)^[n]) a) = a
  | 0, a => rfl
  | n + 1, a => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply,
      ringEquiv_symm_iterate_iterate σ n ((σ : K →+* K) a)]
    exact σ.symm_apply_apply a

private lemma ringEquiv_iterate_symm_iterate {K : Type*} [Ring K] (σ : K ≃+* K) :
    ∀ (n : ℕ) (a : K), ((σ : K →+* K)^[n]) ((σ.symm^[n]) a) = a
  | 0, a => rfl
  | n + 1, a => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply,
      ringEquiv_iterate_symm_iterate σ n (σ.symm a)]
    exact σ.apply_symm_apply a

private lemma map_toIntAlgHom {K : Type*} [Ring K] (σ : K ≃+* K) (a : K) :
    (RingEquiv.refl K) ((σ : K →+* K).toIntAlgHom a) = σ.toIntAlgHom ((RingEquiv.refl K) a) :=
  rfl

private lemma map_zero_deriv {K : Type*} [Ring K] (σ : K ≃+* K) (a : K) :
    (RingEquiv.refl K) ((0 : TauCeti.SigmaDerivation (σ : K →+* K).toIntAlgHom) a) =
      (0 : TauCeti.SigmaDerivation σ.toIntAlgHom) ((RingEquiv.refl K) a) := rfl

/-- Canonical ring isomorphism identifying `SkewPoly K (σ : K →+* K)` with
`SkewPolynomialRing K σ`. -/
noncomputable def skewPolyEquivSkewPolynomialRing (K : Type*) [Field K] (σ : K ≃+* K) :
    SkewPoly K (σ : K →+* K) ≃+* SkewPolynomialRing K σ :=
  TauCeti.OreExtension.mapRingEquiv (RingEquiv.refl K) (map_toIntAlgHom σ) (map_zero_deriv σ)

section
variable {K : Type*} [Field K] {σ : K ≃+* K}

private lemma skewPolyEquiv_apply (P : SkewPoly K (σ : K →+* K)) :
    skewPolyEquivSkewPolynomialRing K σ P =
      TauCeti.OreExtension.mapRingEquiv (RingEquiv.refl K)
        (map_toIntAlgHom σ) (map_zero_deriv σ) P := rfl

@[simp, grind =]
theorem skewPolyEquivSkewPolynomialRing_C (a : K) :
    skewPolyEquivSkewPolynomialRing K σ (TauCeti.OreExtension.C a) = SkewPolynomialRing.C a := by
  rw [skewPolyEquiv_apply, TauCeti.OreExtension.mapRingEquiv_C, RingEquiv.refl_apply,
    SkewPolynomialRing.C_def, TauCeti.OreExtension.CRingHom_eq_C]

@[simp, grind =]
theorem skewPolyEquivSkewPolynomialRing_X :
    skewPolyEquivSkewPolynomialRing K σ TauCeti.OreExtension.X = SkewPolynomialRing.X := by
  rw [skewPolyEquiv_apply, TauCeti.OreExtension.mapRingEquiv_X, SkewPolynomialRing.X_def]

@[simp, grind =]
theorem skewPolyEquivSkewPolynomialRing_monomial (n : ℕ) (a : K) :
    skewPolyEquivSkewPolynomialRing K σ (TauCeti.OreExtension.monomial n a) =
      SkewPolynomialRing.monomial n a := by
  rw [← TauCeti.OreExtension.C_mul_X_pow_eq_monomial, map_mul, map_pow,
    skewPolyEquivSkewPolynomialRing_C, skewPolyEquivSkewPolynomialRing_X,
    SkewPolynomialRing.C_mul_X_pow]

@[simp, grind =]
theorem coeff_skewPolyEquivSkewPolynomialRing (P : SkewPoly K (σ : K →+* K)) (n : ℕ) :
    (skewPolyEquivSkewPolynomialRing K σ P).coeff n = P.coeff n := by
  change TauCeti.OreExtension.coeff (TauCeti.OreExtension.mapRingEquiv (RingEquiv.refl K)
    (map_toIntAlgHom σ) (map_zero_deriv σ) P) n = _
  rw [TauCeti.OreExtension.coeff_mapRingEquiv, RingEquiv.refl_apply]

@[simp, grind =]
theorem skewPolyEquivSkewPolynomialRing_symm_C (a : K) :
    (skewPolyEquivSkewPolynomialRing K σ).symm (SkewPolynomialRing.C a) =
      TauCeti.OreExtension.C a :=
  (skewPolyEquivSkewPolynomialRing K σ).symm_apply_eq.mpr
    (skewPolyEquivSkewPolynomialRing_C a).symm

@[simp, grind =]
theorem skewPolyEquivSkewPolynomialRing_symm_X :
    (skewPolyEquivSkewPolynomialRing K σ).symm SkewPolynomialRing.X = TauCeti.OreExtension.X :=
  (skewPolyEquivSkewPolynomialRing K σ).symm_apply_eq.mpr skewPolyEquivSkewPolynomialRing_X.symm

@[simp, grind =]
theorem skewPolyEquivSkewPolynomialRing_symm_monomial (n : ℕ) (a : K) :
    (skewPolyEquivSkewPolynomialRing K σ).symm (SkewPolynomialRing.monomial n a) =
      TauCeti.OreExtension.monomial n a :=
  (skewPolyEquivSkewPolynomialRing K σ).symm_apply_eq.mpr
    (skewPolyEquivSkewPolynomialRing_monomial n a).symm

@[simp, grind =]
theorem coeff_skewPolyEquivSkewPolynomialRing_symm (P : SkewPolynomialRing K σ) (n : ℕ) :
    ((skewPolyEquivSkewPolynomialRing K σ).symm P).coeff n = P.coeff n := by
  rw [← coeff_skewPolyEquivSkewPolynomialRing ((skewPolyEquivSkewPolynomialRing K σ).symm P) n,
    RingEquiv.apply_symm_apply]

@[simp, grind =]
theorem natDegree_skewPolyEquivSkewPolynomialRing (P : SkewPoly K (σ : K →+* K)) :
    (skewPolyEquivSkewPolynomialRing K σ P).natDegree = P.natDegree := by
  rw [SkewPolynomialRing.natDegree_def]
  refine le_antisymm (TauCeti.OreExtension.natDegree_le_iff.mpr fun i hi ↦ ?_)
    (TauCeti.OreExtension.natDegree_le_iff.mpr fun i hi ↦ ?_)
  · rw [← SkewPolynomialRing.coeff_def, coeff_skewPolyEquivSkewPolynomialRing]
    exact TauCeti.OreExtension.coeff_eq_zero_of_natDegree_lt hi
  · rw [← coeff_skewPolyEquivSkewPolynomialRing (σ := σ) P i]
    exact TauCeti.OreExtension.coeff_eq_zero_of_natDegree_lt hi

@[simp, grind =]
theorem natDegree_skewPolyEquivSkewPolynomialRing_symm (P : SkewPolynomialRing K σ) :
    ((skewPolyEquivSkewPolynomialRing K σ).symm P).natDegree = P.natDegree := by
  rw [← natDegree_skewPolyEquivSkewPolynomialRing ((skewPolyEquivSkewPolynomialRing K σ).symm P),
    RingEquiv.apply_symm_apply]

@[simp, grind =]
theorem leadingCoeff_skewPolyEquivSkewPolynomialRing (P : SkewPoly K (σ : K →+* K)) :
    (skewPolyEquivSkewPolynomialRing K σ P).leadingCoeff = P.leadingCoeff := by
  rw [SkewPolynomialRing.leadingCoeff_def, TauCeti.OreExtension.leadingCoeff_def,
    TauCeti.OreExtension.leadingCoeff_def, ← SkewPolynomialRing.natDegree_def,
    natDegree_skewPolyEquivSkewPolynomialRing, ← SkewPolynomialRing.coeff_def,
    coeff_skewPolyEquivSkewPolynomialRing]

@[simp, grind =]
theorem leadingCoeff_skewPolyEquivSkewPolynomialRing_symm (P : SkewPolynomialRing K σ) :
    ((skewPolyEquivSkewPolynomialRing K σ).symm P).leadingCoeff = P.leadingCoeff := by
  rw [← leadingCoeff_skewPolyEquivSkewPolynomialRing
    ((skewPolyEquivSkewPolynomialRing K σ).symm P), RingEquiv.apply_symm_apply]

end

private noncomputable def seriesToLaurentFun {K : Type*} [Field K] {σ : K ≃+* K}
    (f : SkewSeries K (σ : K →+* K)) : SkewLaurentSeries K σ where
  coeff s :=
    if 0 ≤ Multiplicative.toAdd s then f.coeff (Int.toNat (Multiplicative.toAdd s)) else 0
  isPWO_support' := by
    refine ((Set.isArtinian_iff_isWF.mp Set.isArtinian_univ_nat).isPWO.image_of_monotone
      (f := fun n : ℕ ↦ Multiplicative.ofAdd (n : ℤ))
      fun _ _ (h : _ ≤ _) ↦ Multiplicative.ofAdd_le.mpr (Int.ofNat_le.mpr h)).mono
      fun s hs ↦ ⟨Int.toNat (Multiplicative.toAdd s), Set.mem_univ _, ?_⟩
    have hnn : 0 ≤ Multiplicative.toAdd s := by
      by_contra hneg; exact hs (ite_eq_right_iff.mpr fun h ↦ absurd h hneg)
    change Multiplicative.ofAdd ((Int.toNat (Multiplicative.toAdd s) : ℕ) : ℤ) = s
    rw [Int.toNat_of_nonneg hnn, ofAdd_toAdd]

private lemma isCausal_seriesToLaurentFun {K : Type*} [Field K] {σ : K ≃+* K}
    (f : SkewSeries K (σ : K →+* K)) : (seriesToLaurentFun f).IsCausal := fun n hn ↦ by
  change (if 0 ≤ Multiplicative.toAdd (Multiplicative.ofAdd n) then _ else 0) = 0
  rw [toAdd_ofAdd]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hn)

private lemma seqCoeff_seriesToLaurentFun {K : Type*} [Field K] {σ : K ≃+* K}
    (f : SkewSeries K (σ : K →+* K)) (n : ℕ) : (seriesToLaurentFun f).seqCoeff n = f.coeff n := by
  simp [SkewLaurentSeries.seqCoeff_def, seriesToLaurentFun]

/-- Canonical injective ring homomorphism embedding `SkewSeries K (σ : K →+* K)` into
`SkewLaurentSeries K σ` as the causal subring (`Section 2.3`). -/
noncomputable def seriesToLaurent (K : Type*) [Field K] (σ : K ≃+* K) :
    SkewSeries K (σ : K →+* K) →+* SkewLaurentSeries K σ where
  toFun := seriesToLaurentFun
  map_one' := SkewLaurentSeries.eq_of_isCausal_of_seqCoeff_eq (isCausal_seriesToLaurentFun 1)
    SkewLaurentSeries.isCausal_one fun t ↦ by
      rw [seqCoeff_seriesToLaurentFun, Ring.SkewFormalPowerSeries.coeff_one,
        SkewLaurentSeries.seqCoeff_def]
      cases t with
      | zero => simp
      | succ t =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
        exact (SkewPowerSeries.coeff_one_of_ne fun h ↦ by
          have := Multiplicative.ofAdd.injective (h.trans ofAdd_zero.symm); omega).symm
  map_mul' f g := SkewLaurentSeries.eq_of_isCausal_of_seqCoeff_eq (isCausal_seriesToLaurentFun _)
    ((isCausal_seriesToLaurentFun f).mul (isCausal_seriesToLaurentFun g)) fun t ↦ by
      rw [seqCoeff_seriesToLaurentFun, Ring.SkewFormalPowerSeries.coeff_mul,
        SkewLaurentSeries.seqCoeff_mul_of_isCausal
          (isCausal_seriesToLaurentFun f) (isCausal_seriesToLaurentFun g) t,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i j ↦ f.coeff i * ((σ : K →+* K)^[i]) (g.coeff j)) t]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [seqCoeff_seriesToLaurentFun, seqCoeff_seriesToLaurentFun, ringEquiv_pow_apply]
  map_zero' := SkewLaurentSeries.eq_of_isCausal_of_seqCoeff_eq (isCausal_seriesToLaurentFun 0)
    SkewLaurentSeries.isCausal_zero fun t ↦ by
      rw [seqCoeff_seriesToLaurentFun, Ring.SkewFormalPowerSeries.coeff_zero,
        SkewLaurentSeries.seqCoeff_zero]
  map_add' f g := SkewLaurentSeries.eq_of_isCausal_of_seqCoeff_eq (isCausal_seriesToLaurentFun _)
    ((isCausal_seriesToLaurentFun f).add (isCausal_seriesToLaurentFun g)) fun t ↦ by
      rw [seqCoeff_seriesToLaurentFun, Ring.SkewFormalPowerSeries.coeff_add,
        SkewLaurentSeries.seqCoeff_add, seqCoeff_seriesToLaurentFun, seqCoeff_seriesToLaurentFun]

section
variable {K : Type*} [Field K] {σ : K ≃+* K}

@[simp, grind =]
theorem coeff_seriesToLaurent_ofNat (f : SkewSeries K (σ : K →+* K)) (n : ℕ) :
    (seriesToLaurent K σ f).coeff (Multiplicative.ofAdd (n : ℤ)) = f.coeff n :=
  seqCoeff_seriesToLaurentFun f n

@[simp, grind =]
theorem coeff_seriesToLaurent_negSucc (f : SkewSeries K (σ : K →+* K)) (n : ℕ) :
    (seriesToLaurent K σ f).coeff (Multiplicative.ofAdd (Int.negSucc n)) = 0 :=
  isCausal_seriesToLaurentFun f (Int.negSucc n) (Int.negSucc_lt_zero n)

@[simp, grind =]
theorem seqCoeff_seriesToLaurent (f : SkewSeries K (σ : K →+* K)) (n : ℕ) :
    (seriesToLaurent K σ f).seqCoeff n = f.coeff n := seqCoeff_seriesToLaurentFun f n

@[simp]
theorem isCausal_seriesToLaurent (f : SkewSeries K (σ : K →+* K)) :
    (seriesToLaurent K σ f).IsCausal := isCausal_seriesToLaurentFun f

/-- `seriesToLaurent K σ` is injective. -/
theorem seriesToLaurent_injective : Function.Injective (seriesToLaurent K σ) := fun f g hfg ↦ by
  ext n; rw [← seqCoeff_seriesToLaurent f n, hfg, seqCoeff_seriesToLaurent g n]

/-- `seriesToLaurent` intertwines `polyToSeries` with `SkewPolynomialRing.toLaurentSeries`. -/
@[simp, grind =]
theorem seriesToLaurent_polyToSeries (P : SkewPoly K (σ : K →+* K)) :
    seriesToLaurent K σ (polyToSeries K (σ : K →+* K) P) =
      (skewPolyEquivSkewPolynomialRing K σ P).toLaurentSeries := by
  refine SkewLaurentSeries.eq_of_isCausal_of_seqCoeff_eq (isCausal_seriesToLaurent _)
    (SkewLaurentSeries.isCausal_toLaurentSeries _) fun t ↦ ?_
  rw [seqCoeff_seriesToLaurent, coeff_polyToSeries, SkewLaurentSeries.seqCoeff_def,
    SkewPolynomialRing.coeff_toLaurentSeries_ofNat, coeff_skewPolyEquivSkewPolynomialRing]

private lemma skewLaurentSeries_mul_ne_zero {a b : SkewLaurentSeries K σ}
    (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  have hna := SkewPowerSeries.support_nonempty_iff.mpr ha
  have hnb := SkewPowerSeries.support_nonempty_iff.mpr hb
  let sa := a.isWF_support.min hna
  let sb := b.isWF_support.min hnb
  intro h0
  have hcoeff : (a * b).coeff (sa * sb) =
      a.coeff sa * (RingEquiv.zpowersEndHom σ sa) (b.coeff sb) := by
    rw [SkewPowerSeries.coeff_mul, SkewPowerSeries.mulAntidiagonal_def,
      Finset.mulAntidiagonalStrict_min_mul_min a.isWF_support b.isWF_support hna hnb,
      Finset.sum_singleton]
  have hne : a.coeff sa * (RingEquiv.zpowersEndHom σ sa) (b.coeff sb) ≠ 0 := by
    refine mul_ne_zero (a.isWF_support.min_mem hna) ?_
    rw [RingEquiv.zpowersEndHom_def]
    exact (map_ne_zero (σ ^ Multiplicative.toAdd sa)).mpr (b.isWF_support.min_mem hnb)
  exact hne (hcoeff.symm.trans (by rw [h0, SkewPowerSeries.coeff_zero]))

/-- On a left fraction `P⁻¹ * Q`, `seriesToLaurent` agrees with
`SkewFractionField.toLaurentSeries`. -/
theorem seriesToLaurent_eq_toLaurentSeries_of_left_fraction {f : SkewSeries K (σ : K →+* K)}
    {P Q : SkewPoly K (σ : K →+* K)} (hP : P ≠ 0)
    (hPQ : polyToSeries K (σ : K →+* K) P * f = polyToSeries K (σ : K →+* K) Q) :
    seriesToLaurent K σ f =
      ((SkewFractionField.ofPoly (skewPolyEquivSkewPolynomialRing K σ P))⁻¹ *
        SkewFractionField.ofPoly (skewPolyEquivSkewPolynomialRing K σ Q)).toLaurentSeries := by
  let e := skewPolyEquivSkewPolynomialRing K σ
  have hPe : e P ≠ 0 := fun h ↦ hP (e.map_eq_zero_iff.mp h)
  have h1 := congrArg SkewFractionField.toLaurentSeries (show SkewFractionField.ofPoly (e P) *
      ((SkewFractionField.ofPoly (e P))⁻¹ * SkewFractionField.ofPoly (e Q)) =
      SkewFractionField.ofPoly (e Q) by
    rw [← mul_assoc, mul_inv_cancel₀ (SkewFractionField.ofPoly_eq_zero_iff.not.mpr hPe), one_mul])
  rw [map_mul, SkewFractionField.toLaurentSeries_ofPoly,
    SkewFractionField.toLaurentSeries_ofPoly] at h1
  have h2 := congrArg (seriesToLaurent K σ) hPQ
  rw [map_mul, seriesToLaurent_polyToSeries, seriesToLaurent_polyToSeries] at h2
  by_contra hne
  exact skewLaurentSeries_mul_ne_zero (fun h ↦ hPe (SkewPolynomialRing.toLaurentSeries_injective
    (h.trans (map_zero _).symm))) (sub_ne_zero.mpr hne) (by rw [mul_sub, h2, h1, sub_self])

/-- On a right fraction `P * Q⁻¹`, `seriesToLaurent` agrees with
`SkewFractionField.toLaurentSeries`. -/
theorem seriesToLaurent_eq_toLaurentSeries_of_right_fraction {f : SkewSeries K (σ : K →+* K)}
    {P Q : SkewPoly K (σ : K →+* K)} (hQ : Q ≠ 0)
    (hPQ : f * polyToSeries K (σ : K →+* K) Q = polyToSeries K (σ : K →+* K) P) :
    seriesToLaurent K σ f =
      (SkewFractionField.ofPoly (skewPolyEquivSkewPolynomialRing K σ P) *
        (SkewFractionField.ofPoly
          (skewPolyEquivSkewPolynomialRing K σ Q))⁻¹).toLaurentSeries := by
  let e := skewPolyEquivSkewPolynomialRing K σ
  have hQe : e Q ≠ 0 := fun h ↦ hQ (e.map_eq_zero_iff.mp h)
  have h1 := congrArg SkewFractionField.toLaurentSeries (show (SkewFractionField.ofPoly (e P) *
      (SkewFractionField.ofPoly (e Q))⁻¹) * SkewFractionField.ofPoly (e Q) =
      SkewFractionField.ofPoly (e P) by
    rw [mul_assoc, inv_mul_cancel₀ (SkewFractionField.ofPoly_eq_zero_iff.not.mpr hQe), mul_one])
  rw [map_mul, SkewFractionField.toLaurentSeries_ofPoly,
    SkewFractionField.toLaurentSeries_ofPoly] at h1
  have h2 := congrArg (seriesToLaurent K σ) hPQ
  rw [map_mul, seriesToLaurent_polyToSeries, seriesToLaurent_polyToSeries] at h2
  by_contra hne
  exact skewLaurentSeries_mul_ne_zero (sub_ne_zero.mpr hne) (fun h ↦ hQe
    (SkewPolynomialRing.toLaurentSeries_injective (h.trans (map_zero _).symm)))
    (by rw [sub_mul, h2, h1, sub_self])

/-- Every rational twisted series admits a right fraction representation `f * Q = P` with `Q ≠ 0`
(`Section 6.1`). -/
theorem exists_right_fraction_of_isRational {f : SkewSeries K (σ : K →+* K)} (hf : IsRational f) :
    ∃ P Q : SkewPoly K (σ : K →+* K),
      Q ≠ 0 ∧ f * polyToSeries K (σ : K →+* K) Q = polyToSeries K (σ : K →+* K) P := by
  obtain ⟨P₀, Q₀, hP₀, hPQ₀⟩ := isRational_iff.mp hf
  let e := skewPolyEquivSkewPolynomialRing K σ
  obtain ⟨Q', a, hQ', ha⟩ := SkewFractionField.exists_common_right_denom
    (fun _ : Fin 1 ↦ (SkewFractionField.ofPoly (e P₀))⁻¹ * SkewFractionField.ofPoly (e Q₀))
  have hmul_poly : e Q₀ * Q' = e P₀ * a 0 := by
    apply SkewFractionField.ofPoly_injective
    have h0 := congrArg (SkewFractionField.ofPoly (e P₀) * ·) (ha 0)
    have hP₀_frac : (SkewFractionField.ofPoly (e P₀) : SkewFractionField K σ) ≠ 0 :=
      SkewFractionField.ofPoly_eq_zero_iff.not.mpr (fun h ↦ hP₀ (e.map_eq_zero_iff.mp h))
    rwa [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hP₀_frac, one_mul, ← map_mul, ← map_mul] at h0
  have hmul_skew : Q₀ * e.symm Q' = P₀ * e.symm (a 0) := by
    have h := congrArg e.symm hmul_poly
    rwa [map_mul, map_mul, RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply] at h
  refine ⟨e.symm (a 0), e.symm Q', fun h ↦ hQ' (e.symm.map_eq_zero_iff.mp h),
    mul_left_cancel₀ (polyToSeries_eq_zero_iff.not.mpr hP₀) ?_⟩
  rw [← mul_assoc, hPQ₀, ← map_mul, hmul_skew, map_mul]

/-- Right Euclidean division in `SkewPoly K (σ : K →+* K)` (`P = Q * S + R` with
`R = 0 ∨ R.natDegree < Q.natDegree`) when `σ` is an automorphism of `K` (`Section 6.1`). -/
theorem exists_right_div_mod {Q : SkewPoly K (σ : K →+* K)} (hQ : Q ≠ 0)
    (P : SkewPoly K (σ : K →+* K)) :
    ∃ S R : SkewPoly K (σ : K →+* K),
      P = Q * S + R ∧ (R = 0 ∨ R.natDegree < Q.natDegree) := by
  let opEquiv := TauCeti.OreExtension.mulOppositeAlgEquivOfBijective
    (σ := (σ : K →+* K).toIntAlgHom) σ.bijective 0
  have hQop_ne : opEquiv (op Q) ≠ 0 := fun h0 ↦ hQ <| by
    have h1 := congrArg (fun z ↦ (opEquiv.symm z).unop) h0
    rwa [AlgEquiv.symm_apply_apply, unop_op, map_zero, unop_zero] at h1
  obtain ⟨s', r', hdiv, hdeg⟩ := TauCeti.OreExtension.exists_div_mod_of_isUnit_leadingCoeff
    (isUnit_iff_ne_zero.mpr (TauCeti.OreExtension.leadingCoeff_eq_zero.not.mpr hQop_ne))
    (opEquiv (op P))
  refine ⟨(opEquiv.symm s').unop, (opEquiv.symm r').unop, ?_, ?_⟩
  · simpa only [map_add, map_mul, unop_add, unop_mul, AlgEquiv.symm_apply_apply, unop_op] using
      congrArg (fun z ↦ (opEquiv.symm z).unop) hdiv
  · rcases hdeg with rfl | hr
    · exact Or.inl (by rw [map_zero, unop_zero])
    · right
      rwa [← TauCeti.OreExtension.natDegree_unop_mulOppositeAlgEquivOfBijective_symm
          σ.bijective 0 r',
        TauCeti.OreExtension.natDegree_mulOppositeAlgEquivOfBijective σ.bijective 0 (op Q)] at hr

end

end AutomorphismBridges

section CoprimalityAndMinimalFractions

private lemma C_ne_zero {K : Type*} [Ring K] {σ : K →+* K} {a : K} (ha : a ≠ 0) :
    TauCeti.OreExtension.C (σ := σ.toIntAlgHom) (δ := 0) a ≠ 0 :=
  fun h0 ↦ ha (TauCeti.OreExtension.C_injective (h0.trans (map_zero _).symm))

private lemma coeff_one_skewPoly {K : Type*} [Ring K] {σ : K →+* K} (n : ℕ) :
    (1 : SkewPoly K σ).coeff n = if n = 0 then 1 else 0 := by
  rw [← TauCeti.OreExtension.C_one, TauCeti.OreExtension.coeff_C]

private lemma coeff_sum_range_monomial {K : Type*} [Ring K] {σ : K →+* K}
    (M : ℕ) (c : ℕ → K) (n : ℕ) :
    (∑ i ∈ Finset.range M, TauCeti.OreExtension.monomial i (c i) : SkewPoly K σ).coeff n =
      if n < M then c n else 0 := by
  rw [TauCeti.OreExtension.finsetSum_coeff]
  by_cases hn : n < M
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hn).elim, Finset.sum_eq_single n]
    · simp
    · intro i _ hin; simp [hin]
    · intro hnot; exact (hnot (Finset.mem_range.mpr hn)).elim
  · rw [ite_eq_right_iff.mpr fun h ↦ (hn h).elim]
    exact Finset.sum_eq_zero fun i hi ↦ by
      have hine : i ≠ n := by have := Finset.mem_range.mp hi; omega
      simp [hine]

section EndoCoprime
variable {K : Type*} [Field K] {σ : K →+* K}

private lemma isUnit_skewPoly_iff_ne_zero_and_natDegree_eq_zero {R : SkewPoly K σ} :
    IsUnit R ↔ R ≠ 0 ∧ R.natDegree = 0 := by
  rw [TauCeti.OreExtension.isUnit_iff_eq_C_and_isUnit σ.injective]
  refine ⟨fun ⟨a, ha, hRa⟩ ↦ ?_, fun ⟨hR, hdeg⟩ ↦ ?_⟩
  · subst hRa; exact ⟨C_ne_zero ha.ne_zero, TauCeti.OreExtension.natDegree_C a⟩
  · refine ⟨R.coeff 0, isUnit_iff_ne_zero.mpr fun h0 ↦ hR ?_,
      TauCeti.OreExtension.eq_C_coeff_zero_of_natDegree_eq_zero hdeg⟩
    have hR0 := TauCeti.OreExtension.eq_C_coeff_zero_of_natDegree_eq_zero hdeg
    rwa [h0, map_zero] at hR0

private lemma isUnit_of_mul_eq_one_skewPoly {R S : SkewPoly K σ} (hRS : R * S = 1) : IsUnit R := by
  have hR : R ≠ 0 := fun h0 ↦ zero_ne_one (by rwa [h0, zero_mul] at hRS)
  have hS : S ≠ 0 := fun h0 ↦ zero_ne_one (by rwa [h0, mul_zero] at hRS)
  have hdeg := TauCeti.OreExtension.natDegree_mul σ.injective hR hS
  rw [hRS, TauCeti.OreExtension.natDegree_one] at hdeg
  exact isUnit_skewPoly_iff_ne_zero_and_natDegree_eq_zero.mpr ⟨hR, by omega⟩

private lemma isUnit_of_right_mul_eq_one_skewPoly {S R : SkewPoly K σ} (hSR : S * R = 1) :
    IsUnit R := by
  have hS : S ≠ 0 := fun h0 ↦ zero_ne_one (by rwa [h0, zero_mul] at hSR)
  have hR : R ≠ 0 := fun h0 ↦ zero_ne_one (by rwa [h0, mul_zero] at hSR)
  have hdeg := TauCeti.OreExtension.natDegree_mul σ.injective hS hR
  rw [hSR, TauCeti.OreExtension.natDegree_one] at hdeg
  exact isUnit_skewPoly_iff_ne_zero_and_natDegree_eq_zero.mpr ⟨hR, by omega⟩

/-- Two skew polynomials `P, Q ∈ K[T; σ]` are *left coprime* (`Section 6.1`, `L581`) if every
common left divisor `R` is a unit. -/
def LeftCoprime (P Q : SkewPoly K σ) : Prop :=
  ∀ R : SkewPoly K σ, (∃ P', P = R * P') → (∃ Q', Q = R * Q') → IsUnit R

theorem leftCoprime_def (P Q : SkewPoly K σ) :
    LeftCoprime P Q =
      ∀ R : SkewPoly K σ, (∃ P', P = R * P') → (∃ Q', Q = R * Q') → IsUnit R := by rfl

@[grind =] theorem leftCoprime_iff (P Q : SkewPoly K σ) :
    LeftCoprime P Q ↔
      ∀ R : SkewPoly K σ, (∃ P', P = R * P') → (∃ Q', Q = R * Q') → IsUnit R := by rfl

/-- Left coprimality is equivalent to having no nonconstant (`1 ≤ R.natDegree`) common left
divisor (`L581`). -/
theorem leftCoprime_iff_not_exists_natDegree_pos (P Q : SkewPoly K σ) :
    LeftCoprime P Q ↔
      ¬ ∃ R : SkewPoly K σ, 1 ≤ R.natDegree ∧ (∃ P', P = R * P') ∧ (∃ Q', Q = R * Q') := by
  refine ⟨fun h ⟨R, hdeg, hP, hQ⟩ ↦ ?_, fun h R hP hQ ↦ ?_⟩
  · have hu := isUnit_skewPoly_iff_ne_zero_and_natDegree_eq_zero.mp (h R hP hQ); omega
  · by_cases hR0 : R = 0
    · subst hR0; rcases hP with ⟨P', rfl⟩; rcases hQ with ⟨Q', rfl⟩; simp only [zero_mul] at h
      exact absurd ⟨TauCeti.OreExtension.X, by simp, ⟨0, by simp⟩, ⟨0, by simp⟩⟩ h
    · refine isUnit_skewPoly_iff_ne_zero_and_natDegree_eq_zero.mpr ⟨hR0, ?_⟩
      by_contra hdeg; exact h ⟨R, Nat.pos_of_ne_zero hdeg, hP, hQ⟩

/-- Two skew polynomials `P, Q ∈ K[T; σ]` are *right coprime* (`Section 6.1`) if every common
right divisor `R` is a unit. -/
def RightCoprime (P Q : SkewPoly K σ) : Prop :=
  ∀ R : SkewPoly K σ, (∃ P', P = P' * R) → (∃ Q', Q = Q' * R) → IsUnit R

theorem rightCoprime_def (P Q : SkewPoly K σ) :
    RightCoprime P Q =
      ∀ R : SkewPoly K σ, (∃ P', P = P' * R) → (∃ Q', Q = Q' * R) → IsUnit R := by rfl

@[grind =] theorem rightCoprime_iff (P Q : SkewPoly K σ) :
    RightCoprime P Q ↔
      ∀ R : SkewPoly K σ, (∃ P', P = P' * R) → (∃ Q', Q = Q' * R) → IsUnit R := by rfl

/-- Right coprimality is equivalent to having no nonconstant (`1 ≤ R.natDegree`) common right
divisor. -/
theorem rightCoprime_iff_not_exists_natDegree_pos (P Q : SkewPoly K σ) :
    RightCoprime P Q ↔
      ¬ ∃ R : SkewPoly K σ, 1 ≤ R.natDegree ∧ (∃ P', P = P' * R) ∧ (∃ Q', Q = Q' * R) := by
  refine ⟨fun h ⟨R, hdeg, hP, hQ⟩ ↦ ?_, fun h R hP hQ ↦ ?_⟩
  · have hu := isUnit_skewPoly_iff_ne_zero_and_natDegree_eq_zero.mp (h R hP hQ); omega
  · by_cases hR0 : R = 0
    · subst hR0; rcases hP with ⟨P', rfl⟩; rcases hQ with ⟨Q', rfl⟩; simp only [mul_zero] at h
      exact absurd ⟨TauCeti.OreExtension.X, by simp, ⟨0, by simp⟩, ⟨0, by simp⟩⟩ h
    · refine isUnit_skewPoly_iff_ne_zero_and_natDegree_eq_zero.mpr ⟨hR0, ?_⟩
      by_contra hdeg; exact h ⟨R, Nat.pos_of_ne_zero hdeg, hP, hQ⟩

/-- Right coprimality is equivalent to left comaximality `K[T; σ] P + K[T; σ] Q = K[T; σ]`. -/
theorem rightCoprime_iff_left_comaximal (P Q : SkewPoly K σ) :
    RightCoprime P Q ↔ ∃ U V : SkewPoly K σ, U * P + V * Q = 1 := by
  refine ⟨fun hcop ↦ ?_, ?_⟩
  · let J : Ideal (SkewPoly K σ) := Ideal.span ({P, Q} : Set (SkewPoly K σ))
    obtain ⟨R, hJR⟩ := (IsPrincipalIdealRing.principal J).principal
    have hPJ : P ∈ J := Ideal.subset_span (Set.mem_insert _ _)
    have hQJ : Q ∈ J := Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    rw [hJR] at hPJ hQJ
    obtain ⟨P', hP'⟩ := Ideal.mem_span_singleton'.mp hPJ
    obtain ⟨Q', hQ'⟩ := Ideal.mem_span_singleton'.mp hQJ
    rcases hcop R ⟨P', hP'.symm⟩ ⟨Q', hQ'.symm⟩ with ⟨w, hw⟩
    have hRJ : R ∈ J := by rw [hJR]; exact Ideal.mem_span_singleton_self R
    obtain ⟨U, V, hUV⟩ := Submodule.mem_span_pair.mp hRJ
    rw [smul_eq_mul, smul_eq_mul] at hUV
    refine ⟨↑w⁻¹ * U, ↑w⁻¹ * V, ?_⟩
    rw [mul_assoc, mul_assoc, ← mul_add, hUV, ← hw, Units.inv_mul]
  · rintro ⟨U, V, hUV⟩ R ⟨P', rfl⟩ ⟨Q', rfl⟩
    exact isUnit_of_right_mul_eq_one_skewPoly (S := U * P' + V * Q')
      (by rw [add_mul, mul_assoc, mul_assoc, hUV])

/-- A pair `(P, Q)` is a *minimal left fraction* of `f ∈ K[[T; σ]]` (`Section 6.1`, `L584`). -/
def IsMinimalLeftFraction (f : SkewSeries K σ) (P Q : SkewPoly K σ) : Prop :=
  P ≠ 0 ∧ polyToSeries K σ P * f = polyToSeries K σ Q ∧ LeftCoprime P Q ∧ P.coeff 0 = 1

theorem isMinimalLeftFraction_def (f : SkewSeries K σ) (P Q : SkewPoly K σ) :
    IsMinimalLeftFraction f P Q =
      (P ≠ 0 ∧ polyToSeries K σ P * f = polyToSeries K σ Q ∧ LeftCoprime P Q ∧
        P.coeff 0 = 1) := by rfl

@[grind =] theorem isMinimalLeftFraction_iff (f : SkewSeries K σ) (P Q : SkewPoly K σ) :
    IsMinimalLeftFraction f P Q ↔
      P ≠ 0 ∧ polyToSeries K σ P * f = polyToSeries K σ Q ∧ LeftCoprime P Q ∧
        P.coeff 0 = 1 := by rfl

/-- `(1, 0)` is the minimal left fraction of `0`. -/
theorem isMinimalLeftFraction_zero : IsMinimalLeftFraction (0 : SkewSeries K σ) 1 0 :=
  ⟨one_ne_zero, by simp, fun _ ⟨_, hP'⟩ _ ↦ isUnit_of_mul_eq_one_skewPoly hP'.symm,
    by rw [coeff_one_skewPoly, ite_eq_left_iff.mpr (by simp)]⟩

/-- A pair `(P, Q)` is a *minimal right fraction* of `f ∈ K[[T; σ]]` (`Section 6.1`, `L584`). -/
def IsMinimalRightFraction (f : SkewSeries K σ) (P Q : SkewPoly K σ) : Prop :=
  Q ≠ 0 ∧ f * polyToSeries K σ Q = polyToSeries K σ P ∧ RightCoprime P Q ∧ Q.coeff 0 = 1

theorem isMinimalRightFraction_def (f : SkewSeries K σ) (P Q : SkewPoly K σ) :
    IsMinimalRightFraction f P Q =
      (Q ≠ 0 ∧ f * polyToSeries K σ Q = polyToSeries K σ P ∧ RightCoprime P Q ∧
        Q.coeff 0 = 1) := by rfl

@[grind =] theorem isMinimalRightFraction_iff (f : SkewSeries K σ) (P Q : SkewPoly K σ) :
    IsMinimalRightFraction f P Q ↔
      Q ≠ 0 ∧ f * polyToSeries K σ Q = polyToSeries K σ P ∧ RightCoprime P Q ∧
        Q.coeff 0 = 1 := by rfl

/-- `(0, 1)` is the minimal right fraction of `0`. -/
theorem isMinimalRightFraction_zero : IsMinimalRightFraction (0 : SkewSeries K σ) 0 1 :=
  ⟨one_ne_zero, by simp, fun _ _ ⟨_, hQ'⟩ ↦ isUnit_of_right_mul_eq_one_skewPoly hQ'.symm,
    by rw [coeff_one_skewPoly, ite_eq_left_iff.mpr (by simp)]⟩

private lemma right_factor_X_of_coeff_zero {P : SkewPoly K σ} (hP0 : P.coeff 0 = 0) :
    ∃ P' : SkewPoly K σ, P = P' * TauCeti.OreExtension.X := by
  let P' : SkewPoly K σ :=
    ∑ i ∈ Finset.range P.natDegree, TauCeti.OreExtension.monomial i (P.coeff (i + 1))
  refine ⟨P', TauCeti.OreExtension.ext fun n ↦ ?_⟩
  have hmul : P' * TauCeti.OreExtension.X =
      ∑ i ∈ Finset.range P.natDegree,
        TauCeti.OreExtension.monomial (i + 1) (P.coeff (i + 1)) := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← pow_one (TauCeti.OreExtension.X : SkewPoly K σ),
      TauCeti.OreExtension.X_pow_eq_monomial, TauCeti.OreExtension.monomial_mul_monomial_zero,
      iterate_map_one, mul_one]
  rw [hmul, TauCeti.OreExtension.finsetSum_coeff]
  cases n with
  | zero => rw [hP0]; exact (Finset.sum_eq_zero fun i _ ↦ by
      rw [TauCeti.OreExtension.coeff_monomial]; simp).symm
  | succ n =>
    by_cases hn : n < P.natDegree
    · rw [Finset.sum_eq_single n
          (fun i _ hin ↦ by rw [TauCeti.OreExtension.coeff_monomial]; simp [hin])
          (fun hnot ↦ (hnot (Finset.mem_range.mpr hn)).elim),
        TauCeti.OreExtension.coeff_monomial]; simp
    · rw [TauCeti.OreExtension.coeff_eq_zero_of_natDegree_lt (by omega)]
      exact (Finset.sum_eq_zero fun i hi ↦ by
        have hine : i + 1 ≠ n + 1 := by have := Finset.mem_range.mp hi; omega
        rw [TauCeti.OreExtension.coeff_monomial, ite_eq_right_iff.mpr fun h ↦ (hine h).elim]).symm

end EndoCoprime

section AutCoprime
variable {K : Type*} [Field K] {σ : K ≃+* K}

/-- Left coprimality is equivalent to right comaximality `P K[T; σ] + Q K[T; σ] = K[T; σ]`
(`Section 6.1`, `L586–587`). -/
theorem leftCoprime_iff_right_comaximal (P Q : SkewPoly K (σ : K →+* K)) :
    LeftCoprime P Q ↔ ∃ U V : SkewPoly K (σ : K →+* K), P * U + Q * V = 1 := by
  refine ⟨fun hcop ↦ ?_, ?_⟩
  · have hpir : IsPrincipalIdealRing (SkewPoly K (σ : K →+* K))ᵐᵒᵖ :=
      TauCeti.OreExtension.isPrincipalIdealRing_mulOpposite_iff (σ := (σ : K →+* K).toIntAlgHom)
        (δ := 0).mpr σ.surjective
    let J : Ideal (SkewPoly K (σ : K →+* K))ᵐᵒᵖ := Ideal.span ({op P, op Q} : Set _)
    obtain ⟨g, hg⟩ := (hpir.principal J).principal
    have hPJ : op P ∈ J := Ideal.subset_span (Set.mem_insert _ _)
    have hQJ : op Q ∈ J := Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    rw [hg] at hPJ hQJ
    obtain ⟨p', hp'⟩ := Ideal.mem_span_singleton'.mp hPJ
    obtain ⟨q', hq'⟩ := Ideal.mem_span_singleton'.mp hQJ
    rcases hcop g.unop
      ⟨p'.unop, by simpa only [unop_mul, unop_op] using congrArg MulOpposite.unop hp'.symm⟩
      ⟨q'.unop, by simpa only [unop_mul, unop_op] using congrArg MulOpposite.unop hq'.symm⟩ with
      ⟨w, hw⟩
    have hgJ : g ∈ J := by rw [hg]; exact Ideal.mem_span_singleton_self g
    obtain ⟨u, v, huv⟩ := Submodule.mem_span_pair.mp hgJ
    rw [smul_eq_mul, smul_eq_mul] at huv
    have hunop : P * u.unop + Q * v.unop = g.unop := by
      simpa only [unop_add, unop_mul, unop_op] using congrArg MulOpposite.unop huv
    refine ⟨u.unop * ↑w⁻¹, v.unop * ↑w⁻¹, ?_⟩
    rw [← mul_assoc, ← mul_assoc, ← add_mul, hunop, ← hw, Units.mul_inv]
  · rintro ⟨U, V, hUV⟩ R ⟨P', rfl⟩ ⟨Q', rfl⟩
    exact isUnit_of_mul_eq_one_skewPoly (S := P' * U + Q' * V)
      (by rw [mul_add, ← mul_assoc, ← mul_assoc, hUV])

private lemma left_factor_X_of_coeff_zero {P : SkewPoly K (σ : K →+* K)} (hP0 : P.coeff 0 = 0) :
    ∃ P' : SkewPoly K (σ : K →+* K), P = TauCeti.OreExtension.X * P' := by
  let P' : SkewPoly K (σ : K →+* K) :=
    ∑ i ∈ Finset.range P.natDegree, TauCeti.OreExtension.monomial i (σ.symm (P.coeff (i + 1)))
  refine ⟨P', TauCeti.OreExtension.ext fun n ↦ ?_⟩
  cases n with
  | zero => rw [hP0, TauCeti.OreExtension.coeff_X_mul_zero]; rfl
  | succ n =>
    rw [TauCeti.OreExtension.coeff_X_mul_succ]
    change P.coeff (n + 1) = (σ : K →+* K) (P'.coeff n) + 0
    rw [add_zero, coeff_sum_range_monomial]
    by_cases hn : n < P.natDegree
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hn).elim]; exact (σ.apply_symm_apply _).symm
    · rw [ite_eq_right_iff.mpr fun h ↦ (hn h).elim, map_zero]
      exact TauCeti.OreExtension.coeff_eq_zero_of_natDegree_lt (by omega)

private lemma exists_minimalLeftFraction_aux {f : SkewSeries K (σ : K →+* K)} (hf : IsRational f) :
    ∃ P Q : SkewPoly K (σ : K →+* K), IsMinimalLeftFraction f P Q ∧
      ∀ P₁ Q₁ : SkewPoly K (σ : K →+* K),
        P₁ ≠ 0 → polyToSeries K (σ : K →+* K) P₁ * f = polyToSeries K (σ : K →+* K) Q₁ →
        ∃ S : SkewPoly K (σ : K →+* K), P₁ = S * P ∧ Q₁ = S * Q := by
  classical
  have hEx : ∃ d : ℕ, ∃ P Q : SkewPoly K (σ : K →+* K),
      P ≠ 0 ∧ polyToSeries K (σ : K →+* K) P * f = polyToSeries K (σ : K →+* K) Q ∧
        P.natDegree = d := by
    obtain ⟨P, Q, hP, hPQ⟩ := isRational_iff.mp hf; exact ⟨P.natDegree, P, Q, hP, hPQ, rfl⟩
  obtain ⟨P₀, Q₀, hP₀, hPQ₀, hdeg₀⟩ := Nat.find_spec hEx
  have hmin : ∀ P₁ Q₁ : SkewPoly K (σ : K →+* K),
      P₁ ≠ 0 → polyToSeries K (σ : K →+* K) P₁ * f = polyToSeries K (σ : K →+* K) Q₁ →
      P₀.natDegree ≤ P₁.natDegree := fun P₁ Q₁ hP₁ hPQ₁ ↦
    hdeg₀ ▸ Nat.find_min' hEx ⟨P₁, Q₁, hP₁, hPQ₁, rfl⟩
  have hP₀0 : P₀.coeff 0 ≠ 0 := by
    intro h0
    have hQ₀0 : Q₀.coeff 0 = 0 := by
      have h := congrArg (fun g : SkewSeries K (σ : K →+* K) ↦ g.coeff 0) hPQ₀
      rw [Ring.SkewFormalPowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Finset.sum_range_one, coeff_polyToSeries, coeff_polyToSeries, h0, zero_mul] at h
      exact h.symm
    obtain ⟨P', rfl⟩ := left_factor_X_of_coeff_zero h0
    obtain ⟨Q', rfl⟩ := left_factor_X_of_coeff_zero hQ₀0
    have hX : (TauCeti.OreExtension.X : SkewPoly K (σ : K →+* K)) ≠ 0 :=
      TauCeti.OreExtension.monic_X.ne_zero
    have hP' : P' ≠ 0 := fun h ↦ hP₀ (by rw [h, mul_zero])
    have hPQ' := mul_left_cancel₀ (polyToSeries_eq_zero_iff.not.mpr hX)
      (by simpa only [map_mul, mul_assoc] using hPQ₀)
    have hlt : P'.natDegree < (TauCeti.OreExtension.X * P').natDegree := by
      rw [TauCeti.OreExtension.natDegree_mul σ.injective hX hP', TauCeti.OreExtension.natDegree_X]
      omega
    exact absurd (hmin P' Q' hP' hPQ') (not_le_of_gt hlt)
  have hCc := C_ne_zero (σ := (σ : K →+* K)) (inv_ne_zero hP₀0)
  let P := TauCeti.OreExtension.C (P₀.coeff 0)⁻¹ * P₀
  let Q := TauCeti.OreExtension.C (P₀.coeff 0)⁻¹ * Q₀
  have hP : P ≠ 0 := mul_ne_zero hCc hP₀
  have hPQ : polyToSeries K (σ : K →+* K) P * f = polyToSeries K (σ : K →+* K) Q := by
    simp only [P, Q, map_mul, mul_assoc, hPQ₀]
  have hPdeg : P.natDegree = P₀.natDegree := by
    rw [TauCeti.OreExtension.natDegree_mul σ.injective hCc hP₀,
      TauCeti.OreExtension.natDegree_C, zero_add]
  refine ⟨P, Q, ⟨hP, hPQ, fun R ⟨P', hRP⟩ ⟨Q', hRQ⟩ ↦ ?_,
      by simp only [P, TauCeti.OreExtension.coeff_C_mul, inv_mul_cancel₀ hP₀0]⟩,
    fun P₁ Q₁ hP₁ hPQ₁ ↦ ?_⟩
  · have hR : R ≠ 0 := fun h ↦ hP (by rw [hRP, h, zero_mul])
    have hP' : P' ≠ 0 := fun h ↦ hP (by rw [hRP, h, mul_zero])
    have hPQ' : polyToSeries K (σ : K →+* K) P' * f = polyToSeries K (σ : K →+* K) Q' :=
      mul_left_cancel₀ (polyToSeries_eq_zero_iff.not.mpr hR)
        (by rw [← mul_assoc, ← map_mul, ← hRP, hPQ, hRQ, map_mul])
    have hle := hPdeg ▸ hmin P' Q' hP' hPQ'
    have hmuldeg := hRP ▸ TauCeti.OreExtension.natDegree_mul σ.injective hR hP'
    exact isUnit_skewPoly_iff_ne_zero_and_natDegree_eq_zero.mpr ⟨hR, by omega⟩
  · obtain ⟨S, R, hdiv, hRdeg⟩ := TauCeti.OreExtension.exists_div_mod_of_isUnit_leadingCoeff
      (isUnit_iff_ne_zero.mpr (TauCeti.OreExtension.leadingCoeff_eq_zero.not.mpr hP)) P₁
    have hRf : polyToSeries K (σ : K →+* K) R * f =
        polyToSeries K (σ : K →+* K) (Q₁ - S * Q) := by
      rw [eq_sub_of_add_eq' hdiv.symm, map_sub, sub_mul, hPQ₁, map_mul, mul_assoc, hPQ,
        ← map_mul, ← map_sub]
    have hR0 : R = 0 := by
      by_contra hRne; have hlt := hRdeg.resolve_left hRne
      have hle := hPdeg ▸ hmin R (Q₁ - S * Q) hRne hRf; omega
    refine ⟨S, by rw [hdiv, hR0, add_zero], ?_⟩
    rw [hR0, map_zero, zero_mul] at hRf
    exact sub_eq_zero.mp (polyToSeries_injective (hRf.symm.trans (map_zero _).symm))

/-- Lemma `(L)reduced` (left fraction existence and uniqueness, `L588–598`). -/
theorem existsUnique_minimalLeftFraction {f : SkewSeries K (σ : K →+* K)} (hf : IsRational f) :
    ∃! PQ : SkewPoly K (σ : K →+* K) × SkewPoly K (σ : K →+* K),
      IsMinimalLeftFraction f PQ.1 PQ.2 := by
  obtain ⟨P, Q, hmin, hdvd⟩ := exists_minimalLeftFraction_aux hf
  refine ⟨(P, Q), hmin, fun ⟨P₁, Q₁⟩ ⟨hP₁, hPQ₁, hcop₁, hP₁0⟩ ↦ ?_⟩
  obtain ⟨S, rfl, rfl⟩ := hdvd P₁ Q₁ hP₁ hPQ₁
  obtain ⟨a, _, ha⟩ := (TauCeti.OreExtension.isUnit_iff_eq_C_and_isUnit σ.injective).mp
    (hcop₁ S ⟨P, rfl⟩ ⟨Q, rfl⟩)
  dsimp only at hP₁0 ⊢
  rw [ha, TauCeti.OreExtension.coeff_C_mul, hmin.2.2.2, mul_one] at hP₁0
  rw [ha, hP₁0, TauCeti.OreExtension.C_one, one_mul, one_mul]

/-- Lemma `(L)reduced` (left fraction divisibility, `L589`). -/
theorem minimalLeftFraction_dvd_of_eq {f : SkewSeries K (σ : K →+* K)}
    {P Q P₁ Q₁ : SkewPoly K (σ : K →+* K)} (hPQ : IsMinimalLeftFraction f P Q) (hP₁ : P₁ ≠ 0)
    (hPQ₁ : polyToSeries K (σ : K →+* K) P₁ * f = polyToSeries K (σ : K →+* K) Q₁) :
    ∃ S : SkewPoly K (σ : K →+* K), P₁ = S * P ∧ Q₁ = S * Q := by
  have hf : IsRational f := isRational_iff.mpr ⟨P, Q, hPQ.1, hPQ.2.1⟩
  obtain ⟨P₀, Q₀, hmin₀, hdvd₀⟩ := exists_minimalLeftFraction_aux hf
  have heq : (P, Q) = (P₀, Q₀) := (existsUnique_minimalLeftFraction hf).unique hPQ hmin₀
  cases heq; exact hdvd₀ P₁ Q₁ hP₁ hPQ₁

private lemma exists_minimalRightFraction_aux {f : SkewSeries K (σ : K →+* K)} (hf : IsRational f) :
    ∃ P Q : SkewPoly K (σ : K →+* K), IsMinimalRightFraction f P Q ∧
      ∀ P₁ Q₁ : SkewPoly K (σ : K →+* K),
        Q₁ ≠ 0 → f * polyToSeries K (σ : K →+* K) Q₁ = polyToSeries K (σ : K →+* K) P₁ →
        ∃ S : SkewPoly K (σ : K →+* K), P₁ = P * S ∧ Q₁ = Q * S := by
  classical
  have hEx : ∃ d : ℕ, ∃ P Q : SkewPoly K (σ : K →+* K),
      Q ≠ 0 ∧ f * polyToSeries K (σ : K →+* K) Q = polyToSeries K (σ : K →+* K) P ∧
        Q.natDegree = d := by
    obtain ⟨P, Q, hQ, hPQ⟩ := exists_right_fraction_of_isRational hf
    exact ⟨Q.natDegree, P, Q, hQ, hPQ, rfl⟩
  obtain ⟨P₀, Q₀, hQ₀, hPQ₀, hdeg₀⟩ := Nat.find_spec hEx
  have hmin : ∀ P₁ Q₁ : SkewPoly K (σ : K →+* K),
      Q₁ ≠ 0 → f * polyToSeries K (σ : K →+* K) Q₁ = polyToSeries K (σ : K →+* K) P₁ →
      Q₀.natDegree ≤ Q₁.natDegree := fun P₁ Q₁ hQ₁ hPQ₁ ↦
    hdeg₀ ▸ Nat.find_min' hEx ⟨P₁, Q₁, hQ₁, hPQ₁, rfl⟩
  have hQ₀0 : Q₀.coeff 0 ≠ 0 := by
    intro h0
    have hP₀0 : P₀.coeff 0 = 0 := by
      have h := congrArg (fun g : SkewSeries K (σ : K →+* K) ↦ g.coeff 0) hPQ₀
      rw [Ring.SkewFormalPowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Finset.sum_range_one, coeff_polyToSeries, coeff_polyToSeries, h0, iterate_map_zero,
        mul_zero] at h
      exact h.symm
    obtain ⟨P', rfl⟩ := right_factor_X_of_coeff_zero hP₀0
    obtain ⟨Q', rfl⟩ := right_factor_X_of_coeff_zero h0
    have hX : (TauCeti.OreExtension.X : SkewPoly K (σ : K →+* K)) ≠ 0 :=
      TauCeti.OreExtension.monic_X.ne_zero
    have hQ' : Q' ≠ 0 := fun h ↦ hQ₀ (by rw [h, zero_mul])
    have hPQ' : f * polyToSeries K (σ : K →+* K) Q' = polyToSeries K (σ : K →+* K) P' :=
      mul_right_cancel₀ (polyToSeries_eq_zero_iff.not.mpr hX)
        (by rw [mul_assoc, ← map_mul, ← map_mul]; exact hPQ₀)
    have hlt : Q'.natDegree < (Q' * TauCeti.OreExtension.X).natDegree := by
      rw [TauCeti.OreExtension.natDegree_mul σ.injective hQ' hX, TauCeti.OreExtension.natDegree_X]
      omega
    exact absurd (hmin P' Q' hQ' hPQ') (not_le_of_gt hlt)
  have hCc := C_ne_zero (σ := (σ : K →+* K)) (inv_ne_zero hQ₀0)
  let P := P₀ * TauCeti.OreExtension.C (Q₀.coeff 0)⁻¹
  let Q := Q₀ * TauCeti.OreExtension.C (Q₀.coeff 0)⁻¹
  have hQ : Q ≠ 0 := mul_ne_zero hQ₀ hCc
  have hPQ : f * polyToSeries K (σ : K →+* K) Q = polyToSeries K (σ : K →+* K) P := by
    simp only [P, Q, map_mul, ← mul_assoc, hPQ₀]
  have hQ0 : Q.coeff 0 = 1 := by
    dsimp only [Q]
    rw [TauCeti.OreExtension.coeff_mul_zero_derivation,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_one,
      Function.iterate_zero, id_eq, TauCeti.OreExtension.coeff_C, ite_eq_left_iff.mpr (by simp)]
    exact mul_inv_cancel₀ hQ₀0
  have hQdeg : Q.natDegree = Q₀.natDegree := by
    rw [TauCeti.OreExtension.natDegree_mul σ.injective hQ₀ hCc,
      TauCeti.OreExtension.natDegree_C, add_zero]
  refine ⟨P, Q, ⟨hQ, hPQ, fun R ⟨P', hPR⟩ ⟨Q', hQR⟩ ↦ ?_, hQ0⟩, fun P₁ Q₁ hQ₁ hPQ₁ ↦ ?_⟩
  · have hR : R ≠ 0 := fun h ↦ hQ (by rw [hQR, h, mul_zero])
    have hQ' : Q' ≠ 0 := fun h ↦ hQ (by rw [hQR, h, zero_mul])
    have hPQ' : f * polyToSeries K (σ : K →+* K) Q' = polyToSeries K (σ : K →+* K) P' :=
      mul_right_cancel₀ (polyToSeries_eq_zero_iff.not.mpr hR)
        (by rw [mul_assoc, ← map_mul, ← hQR, hPQ, hPR, map_mul])
    have hle := hQdeg ▸ hmin P' Q' hQ' hPQ'
    have hmuldeg := hQR ▸ TauCeti.OreExtension.natDegree_mul σ.injective hQ' hR
    exact isUnit_skewPoly_iff_ne_zero_and_natDegree_eq_zero.mpr ⟨hR, by omega⟩
  · obtain ⟨S, R, hdiv, hRdeg⟩ := exists_right_div_mod hQ Q₁
    have hRf : f * polyToSeries K (σ : K →+* K) R =
        polyToSeries K (σ : K →+* K) (P₁ - P * S) := by
      rw [eq_sub_of_add_eq' hdiv.symm, map_sub, mul_sub, hPQ₁, map_mul, ← mul_assoc, hPQ,
        ← map_mul, ← map_sub]
    have hR0 : R = 0 := by
      by_contra hRne; have hlt := hRdeg.resolve_left hRne
      have hle := hQdeg ▸ hmin (P₁ - P * S) R hRne hRf; omega
    refine ⟨S, ?_, by rw [hdiv, hR0, add_zero]⟩
    rw [hR0, map_zero, mul_zero] at hRf
    exact sub_eq_zero.mp (polyToSeries_injective (hRf.symm.trans (map_zero _).symm))

/-- Lemma `(L)reduced` (right fraction existence and uniqueness, `L588–598`). -/
theorem existsUnique_minimalRightFraction {f : SkewSeries K (σ : K →+* K)} (hf : IsRational f) :
    ∃! PQ : SkewPoly K (σ : K →+* K) × SkewPoly K (σ : K →+* K),
      IsMinimalRightFraction f PQ.1 PQ.2 := by
  obtain ⟨P, Q, hmin, hdvd⟩ := exists_minimalRightFraction_aux hf
  refine ⟨(P, Q), hmin, fun ⟨P₁, Q₁⟩ ⟨hQ₁, hPQ₁, hcop₁, hQ₁0⟩ ↦ ?_⟩
  obtain ⟨S, rfl, rfl⟩ := hdvd P₁ Q₁ hQ₁ hPQ₁
  obtain ⟨a, _, ha⟩ := (TauCeti.OreExtension.isUnit_iff_eq_C_and_isUnit σ.injective).mp
    (hcop₁ S ⟨P, rfl⟩ ⟨Q, rfl⟩)
  dsimp only at hQ₁0 ⊢
  rw [ha, TauCeti.OreExtension.coeff_mul_zero_derivation,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_one,
    Function.iterate_zero, id_eq, TauCeti.OreExtension.coeff_C, ite_eq_left_iff.mpr (by simp),
    hmin.2.2.2, one_mul] at hQ₁0
  rw [ha, hQ₁0, TauCeti.OreExtension.C_one, mul_one, mul_one]

/-- Lemma `(L)reduced` (right fraction divisibility, `L589`). -/
theorem minimalRightFraction_dvd_of_eq {f : SkewSeries K (σ : K →+* K)}
    {P Q P₁ Q₁ : SkewPoly K (σ : K →+* K)} (hPQ : IsMinimalRightFraction f P Q) (hQ₁ : Q₁ ≠ 0)
    (hPQ₁ : f * polyToSeries K (σ : K →+* K) Q₁ = polyToSeries K (σ : K →+* K) P₁) :
    ∃ S : SkewPoly K (σ : K →+* K), P₁ = P * S ∧ Q₁ = Q * S := by
  have hf : IsRational f := by
    let e := skewPolyEquivSkewPolynomialRing K σ
    obtain ⟨s', a', hs', ha'⟩ := SkewFractionField.exists_common_left_denom
      (fun _ : Fin 1 ↦ SkewFractionField.ofPoly (e P) * (SkewFractionField.ofPoly (e Q))⁻¹)
    have hQ' : e Q ≠ 0 := fun h ↦ hPQ.1 (e.map_eq_zero_iff.mp h)
    have hmul_poly : s' * e P = a' 0 * e Q := by
      apply SkewFractionField.ofPoly_injective
      have h0 := congrArg (· * SkewFractionField.ofPoly (e Q)) (ha' 0)
      have hQ_frac : (SkewFractionField.ofPoly (e Q) : SkewFractionField K σ) ≠ 0 :=
        SkewFractionField.ofPoly_eq_zero_iff.not.mpr hQ'
      rwa [mul_assoc, mul_assoc, inv_mul_cancel₀ hQ_frac, mul_one, ← map_mul, ← map_mul] at h0
    have hS₀P : e.symm s' * P = e.symm (a' 0) * Q := by
      have h := congrArg e.symm hmul_poly
      rwa [map_mul, map_mul, RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply] at h
    refine isRational_iff.mpr ⟨e.symm s', e.symm (a' 0), fun h ↦ hs' (e.symm.map_eq_zero_iff.mp h),
      mul_right_cancel₀ (polyToSeries_eq_zero_iff.not.mpr hPQ.1) ?_⟩
    rw [mul_assoc, hPQ.2.1, ← map_mul, hS₀P, map_mul]
  obtain ⟨P₀, Q₀, hmin₀, hdvd₀⟩ := exists_minimalRightFraction_aux hf
  have heq : (P, Q) = (P₀, Q₀) := (existsUnique_minimalRightFraction hf).unique hPQ hmin₀
  cases heq; exact hdvd₀ P₁ Q₁ hQ₁ hPQ₁

/-- Numerator `P` of the unique minimal right fraction of a rational series `f` (`0` otherwise). -/
noncomputable def minimalRightNum (f : SkewSeries K (σ : K →+* K)) : SkewPoly K (σ : K →+* K) := by
  classical
  exact if hf : IsRational f then (existsUnique_minimalRightFraction hf).choose.1 else 0

/-- Denominator `Q` of the unique minimal right fraction of rational `f` (`1` otherwise). -/
noncomputable def minimalRightDen (f : SkewSeries K (σ : K →+* K)) : SkewPoly K (σ : K →+* K) := by
  classical
  exact if hf : IsRational f then (existsUnique_minimalRightFraction hf).choose.2 else 1

theorem isMinimalRightFraction_minimalRight {f : SkewSeries K (σ : K →+* K)} (hf : IsRational f) :
    IsMinimalRightFraction f (minimalRightNum f) (minimalRightDen f) := by
  classical
  dsimp only [minimalRightNum, minimalRightDen]
  split_ifs <;> exact (existsUnique_minimalRightFraction hf).choose_spec.1

theorem eq_minimalRight_of_isMinimalRightFraction {f : SkewSeries K (σ : K →+* K)}
    {P Q : SkewPoly K (σ : K →+* K)} (hf : IsRational f) (hPQ : IsMinimalRightFraction f P Q) :
    P = minimalRightNum f ∧ Q = minimalRightDen f := by
  have heq : (P, Q) = (minimalRightNum f, minimalRightDen f) :=
    (existsUnique_minimalRightFraction hf).unique hPQ (isMinimalRightFraction_minimalRight hf)
  exact Prod.ext_iff.mp heq

@[simp]
theorem minimalRightNum_zero : minimalRightNum (0 : SkewSeries K (σ : K →+* K)) = 0 :=
  (eq_minimalRight_of_isMinimalRightFraction isRational_zero isMinimalRightFraction_zero).1.symm

@[simp]
theorem minimalRightDen_zero : minimalRightDen (0 : SkewSeries K (σ : K →+* K)) = 1 :=
  (eq_minimalRight_of_isMinimalRightFraction isRational_zero isMinimalRightFraction_zero).2.symm

end AutCoprime

end CoprimalityAndMinimalFractions

section TwistedReciprocals

/-- The *left twisted reciprocal polynomial* `Q_* = ∑_{i=0}^m σ^i(a_{m-i}) T^i` of `Q`
(`Section 6.2`, `L604`). -/
noncomputable def leftReciprocal {K : Type*} [Ring K] {σ : K →+* K}
    (Q : SkewPoly K σ) : SkewPoly K σ :=
  ∑ i ∈ Finset.range (Q.natDegree + 1),
    TauCeti.OreExtension.monomial i ((σ^[i]) (Q.coeff (Q.natDegree - i)))

theorem leftReciprocal_def {K : Type*} [Ring K] {σ : K →+* K} (Q : SkewPoly K σ) :
    leftReciprocal Q =
      ∑ i ∈ Finset.range (Q.natDegree + 1),
        TauCeti.OreExtension.monomial i ((σ^[i]) (Q.coeff (Q.natDegree - i))) := by rfl

@[simp, grind =]
theorem coeff_leftReciprocal {K : Type*} [Ring K] {σ : K →+* K} (Q : SkewPoly K σ) (n : ℕ) :
    (leftReciprocal Q).coeff n =
      if n ≤ Q.natDegree then (σ^[n]) (Q.coeff (Q.natDegree - n)) else 0 := by
  rw [leftReciprocal_def, coeff_sum_range_monomial]; simp only [Nat.lt_succ_iff]

/-- Equivalent right-coefficient form `Q_* = ∑_{i=0}^m T^i a_{m-i}` (`L604`). -/
theorem leftReciprocal_eq_sum_X_pow_mul_C {K : Type*} [Ring K] {σ : K →+* K}
    (Q : SkewPoly K σ) :
    leftReciprocal Q =
      ∑ i ∈ Finset.range (Q.natDegree + 1),
        TauCeti.OreExtension.X ^ i * TauCeti.OreExtension.C (Q.coeff (Q.natDegree - i)) := by
  rw [leftReciprocal_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [TauCeti.OreExtension.X_pow_mul_C_zero (σ := σ.toIntAlgHom),
    TauCeti.OreExtension.C_mul_X_pow_eq_monomial]; rfl

@[simp]
theorem leftReciprocal_zero {K : Type*} [Ring K] {σ : K →+* K} :
    leftReciprocal (0 : SkewPoly K σ) = 0 := by ext n; simp

@[simp]
theorem leftReciprocal_one {K : Type*} [Ring K] {σ : K →+* K} :
    leftReciprocal (1 : SkewPoly K σ) = 1 := by ext n; cases n <;> simp [coeff_one_skewPoly]

theorem natDegree_leftReciprocal_le {K : Type*} [Ring K] {σ : K →+* K}
    (Q : SkewPoly K σ) : (leftReciprocal Q).natDegree ≤ Q.natDegree :=
  TauCeti.OreExtension.natDegree_le_iff.mpr fun _ hi ↦ by
    rw [coeff_leftReciprocal, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hi)]

theorem natDegree_leftReciprocal_of_coeff_zero_ne_zero {K : Type*} [Field K] {σ : K →+* K}
    {Q : SkewPoly K σ} (hQ0 : Q.coeff 0 ≠ 0) :
    (leftReciprocal Q).natDegree = Q.natDegree := by
  refine (natDegree_leftReciprocal_le Q).antisymm (TauCeti.OreExtension.le_natDegree_of_ne_zero ?_)
  rw [coeff_leftReciprocal, ite_eq_left_iff.mpr (by simp), Nat.sub_self]
  exact fun h ↦ hQ0 ((σ.injective.iterate Q.natDegree) (h.trans (iterate_map_zero σ _).symm))

theorem leftReciprocal_ne_zero_of_coeff_zero_ne_zero {K : Type*} [Field K] {σ : K →+* K}
    {Q : SkewPoly K σ} (hQ0 : Q.coeff 0 ≠ 0) : leftReciprocal Q ≠ 0 := fun h0 ↦ by
  have hc := congrArg (fun P : SkewPoly K σ ↦ P.coeff Q.natDegree) h0
  rw [coeff_leftReciprocal, ite_eq_left_iff.mpr (by simp), Nat.sub_self,
    TauCeti.OreExtension.coeff_zero] at hc
  exact hQ0 ((σ.injective.iterate Q.natDegree) (hc.trans (iterate_map_zero σ _).symm))

theorem monic_leftReciprocal_of_coeff_zero_eq_one {K : Type*} [Field K] {σ : K →+* K}
    {Q : SkewPoly K σ} (hQ0 : Q.coeff 0 = 1) : (leftReciprocal Q).Monic := by
  rw [TauCeti.OreExtension.monic_iff, TauCeti.OreExtension.leadingCoeff_def,
    natDegree_leftReciprocal_of_coeff_zero_ne_zero (by rw [hQ0]; exact one_ne_zero),
    coeff_leftReciprocal, ite_eq_left_iff.mpr (by simp), Nat.sub_self, hQ0, iterate_map_one]

section
variable {K : Type*} [Ring K] {σ : K ≃+* K}

/-- The *right twisted reciprocal polynomial* `Q^* = ∑_{i=0}^m σ^{i-m}(a_{m-i}) T^i` of `Q`
(`Section 6.2`, `L605`). -/
noncomputable def rightReciprocal (Q : SkewPoly K (σ : K →+* K)) : SkewPoly K (σ : K →+* K) :=
  ∑ i ∈ Finset.range (Q.natDegree + 1),
    TauCeti.OreExtension.monomial i ((σ.symm^[Q.natDegree - i]) (Q.coeff (Q.natDegree - i)))

theorem rightReciprocal_def (Q : SkewPoly K (σ : K →+* K)) :
    rightReciprocal Q =
      ∑ i ∈ Finset.range (Q.natDegree + 1),
        TauCeti.OreExtension.monomial i ((σ.symm^[Q.natDegree - i]) (Q.coeff (Q.natDegree - i))) :=
  by rfl

@[simp, grind =]
theorem coeff_rightReciprocal (Q : SkewPoly K (σ : K →+* K)) (n : ℕ) :
    (rightReciprocal Q).coeff n =
      if n ≤ Q.natDegree then (σ.symm^[Q.natDegree - n]) (Q.coeff (Q.natDegree - n)) else 0 := by
  rw [rightReciprocal_def, coeff_sum_range_monomial]; simp only [Nat.lt_succ_iff]

@[simp]
theorem rightReciprocal_zero : rightReciprocal (0 : SkewPoly K (σ : K →+* K)) = 0 := by
  ext n; rw [coeff_rightReciprocal, TauCeti.OreExtension.natDegree_zero,
    TauCeti.OreExtension.coeff_zero, TauCeti.OreExtension.coeff_zero, iterate_map_zero]; simp

@[simp]
theorem rightReciprocal_one : rightReciprocal (1 : SkewPoly K (σ : K →+* K)) = 1 := by
  ext n; rw [coeff_rightReciprocal, TauCeti.OreExtension.natDegree_one,
    ← TauCeti.OreExtension.C_one, TauCeti.OreExtension.coeff_C, TauCeti.OreExtension.coeff_C]
  cases n <;> simp

theorem natDegree_rightReciprocal_le (Q : SkewPoly K (σ : K →+* K)) :
    (rightReciprocal Q).natDegree ≤ Q.natDegree :=
  TauCeti.OreExtension.natDegree_le_iff.mpr fun _ hi ↦ by
    rw [coeff_rightReciprocal, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hi)]

theorem coeff_zero_rightReciprocal_of_monic {R : SkewPoly K (σ : K →+* K)} (hR : R.Monic) :
    (rightReciprocal R).coeff 0 = 1 := by
  rw [coeff_rightReciprocal, ite_eq_left_iff.mpr (by simp), Nat.sub_zero,
    ← TauCeti.OreExtension.leadingCoeff_def, TauCeti.OreExtension.monic_iff.mp hR, iterate_map_one]

theorem rightReciprocal_ne_zero_of_monic [Nontrivial K] {R : SkewPoly K (σ : K →+* K)}
    (hR : R.Monic) : rightReciprocal R ≠ 0 := fun h0 ↦ by
  have hc := congrArg (fun P : SkewPoly K (σ : K →+* K) ↦ P.coeff 0) h0
  rw [coeff_zero_rightReciprocal_of_monic hR, TauCeti.OreExtension.coeff_zero] at hc
  exact one_ne_zero hc

end

private lemma coeff_X_pow_mul_skewPoly {K : Type*} [Ring K] {σ : K →+* K}
    (k : ℕ) (P : SkewPoly K σ) (n : ℕ) :
    (TauCeti.OreExtension.X ^ k * P).coeff n =
      if k ≤ n then (σ^[k]) (P.coeff (n - k)) else 0 := by
  rw [TauCeti.OreExtension.X_pow_eq_monomial, TauCeti.OreExtension.coeff_mul_zero_derivation,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  by_cases hkn : k ≤ n
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hkn).elim, Finset.sum_eq_single k
      (fun i _ hik ↦ by rw [TauCeti.OreExtension.coeff_monomial]; simp [hik.symm])
      (fun hnot ↦ (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hkn))).elim),
      TauCeti.OreExtension.coeff_monomial]; simp
  · rw [ite_eq_right_iff.mpr fun h ↦ (hkn h).elim]
    exact Finset.sum_eq_zero fun i hi ↦ by
      have hik : k ≠ i := by have := Finset.mem_range.mp hi; omega
      rw [TauCeti.OreExtension.coeff_monomial, ite_eq_right_iff.mpr fun h ↦ (hik h).elim, zero_mul]

private lemma coeff_X_pow_mul_leftReciprocal {K : Type*} [Ring K] {σ : K →+* K}
    (k : ℕ) (Q : SkewPoly K σ) (n : ℕ) :
    (TauCeti.OreExtension.X ^ k * leftReciprocal Q).coeff n =
      if k ≤ n ∧ n ≤ Q.natDegree + k then (σ^[n]) (Q.coeff (Q.natDegree + k - n)) else 0 := by
  rw [coeff_X_pow_mul_skewPoly]
  by_cases hkn : k ≤ n <;> by_cases hnQ : n ≤ Q.natDegree + k
  · rw [coeff_leftReciprocal]
    have h1 : n - k ≤ Q.natDegree := by omega
    simp only [hkn, h1, hnQ, and_self, ↓reduceIte, ← Function.iterate_add_apply,
      Nat.add_sub_cancel' hkn]; congr 2; omega
  · rw [coeff_leftReciprocal]
    have h1 : ¬ (n - k ≤ Q.natDegree) := by omega
    simp only [hkn, h1, hnQ, and_false, ↓reduceIte, iterate_map_zero]
  · simp only [hkn, hnQ, and_true, ↓reduceIte]
  · simp only [hkn, hnQ, and_self, ↓reduceIte]

private lemma natDegree_X_pow_mul_leftReciprocal {K : Type*} [Field K] {σ : K →+* K}
    (k : ℕ) {Q : SkewPoly K σ} (hQ0 : Q.coeff 0 ≠ 0) :
    (TauCeti.OreExtension.X ^ k * leftReciprocal Q).natDegree = Q.natDegree + k := by
  rw [TauCeti.OreExtension.natDegree_mul σ.injective
      (TauCeti.OreExtension.monic_X_pow (σ := σ.toIntAlgHom) (δ := 0) k).ne_zero
      (leftReciprocal_ne_zero_of_coeff_zero_ne_zero hQ0),
    TauCeti.OreExtension.natDegree_X_pow,
    natDegree_leftReciprocal_of_coeff_zero_ne_zero hQ0, add_comm]

private lemma monic_X_pow_mul_leftReciprocal {K : Type*} [Field K] {σ : K →+* K}
    (k : ℕ) {Q : SkewPoly K σ} (hQ0 : Q.coeff 0 = 1) :
    (TauCeti.OreExtension.X ^ k * leftReciprocal Q).Monic := by
  rw [TauCeti.OreExtension.monic_iff, TauCeti.OreExtension.leadingCoeff_def,
    natDegree_X_pow_mul_leftReciprocal k (by rw [hQ0]; exact one_ne_zero),
    coeff_X_pow_mul_leftReciprocal,
    ite_eq_left_iff.mpr (fun h ↦ (h ⟨Nat.le_add_left _ _, le_rfl⟩).elim),
    Nat.sub_self, hQ0, iterate_map_one]

/-- Twisted reciprocal cancellation `(T^k Q_*)^* = Q` when `Q(0) ≠ 0` (`L661`). -/
theorem rightReciprocal_X_pow_mul_leftReciprocal {K : Type*} [Field K] {σ : K ≃+* K}
    (k : ℕ) {Q : SkewPoly K (σ : K →+* K)} (hQ0 : Q.coeff 0 ≠ 0) :
    rightReciprocal (TauCeti.OreExtension.X ^ k * leftReciprocal Q) = Q := by
  ext i
  rw [coeff_rightReciprocal, natDegree_X_pow_mul_leftReciprocal k hQ0]
  by_cases hi : i ≤ Q.natDegree
  · have hik : i ≤ Q.natDegree + k := hi.trans (Nat.le_add_right _ _)
    rw [ite_eq_left_iff.mpr fun h ↦ (h hik).elim, coeff_X_pow_mul_leftReciprocal,
      ite_eq_left_iff.mpr (fun h ↦ (h ⟨by omega, Nat.sub_le _ _⟩).elim),
      show Q.natDegree + k - (Q.natDegree + k - i) = i by omega]
    exact ringEquiv_symm_iterate_iterate σ _ (Q.coeff i)
  · rw [TauCeti.OreExtension.coeff_eq_zero_of_natDegree_lt (lt_of_not_ge hi)]
    by_cases hik : i ≤ Q.natDegree + k
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hik).elim, coeff_X_pow_mul_leftReciprocal,
        ite_eq_right_iff.mpr (fun h ↦ by have := h.1; omega), iterate_map_zero]
    · rw [ite_eq_right_iff.mpr fun h ↦ (hik h).elim]

/-- Involution `(Q_*)^* = Q` whenever `Q(0) ≠ 0` (`Section 6.2`). -/
theorem rightReciprocal_leftReciprocal {K : Type*} [Field K] {σ : K ≃+* K}
    {Q : SkewPoly K (σ : K →+* K)} (hQ0 : Q.coeff 0 ≠ 0) :
    rightReciprocal (leftReciprocal Q) = Q := by
  have h := rightReciprocal_X_pow_mul_leftReciprocal 0 hQ0; rwa [pow_zero, one_mul] at h

end TwistedReciprocals

section MinimalTwistedPolyAndRank

section PolyDeg
variable {K : Type*} [Ring K] {σ : K →+* K}

/-- Degree of a twisted polynomial in `WithBot ℕ`, with `polyDegree 0 = ⊥` (`Section 6.3`). -/
noncomputable def polyDegree (P : SkewPoly K σ) : WithBot ℕ := by
  classical
  exact if P = 0 then ⊥ else (P.natDegree : WithBot ℕ)

@[simp, grind =]
theorem polyDegree_zero : polyDegree (0 : SkewPoly K σ) = ⊥ := by
  classical
  simp [polyDegree]

theorem polyDegree_of_ne_zero {P : SkewPoly K σ} (hP : P ≠ 0) :
    polyDegree P = (P.natDegree : WithBot ℕ) := by
  classical
  simp [polyDegree, hP]

@[simp]
theorem polyDegree_eq_bot_iff {P : SkewPoly K σ} : polyDegree P = ⊥ ↔ P = 0 := by
  by_cases hP : P = 0 <;> simp [hP, polyDegree_of_ne_zero]

@[simp]
theorem polyDegree_one [Nontrivial K] : polyDegree (1 : SkewPoly K σ) = 0 := by
  rw [polyDegree_of_ne_zero one_ne_zero, TauCeti.OreExtension.natDegree_one, Nat.cast_zero]

theorem polyDegree_C {a : K} (ha : a ≠ 0) :
    polyDegree (TauCeti.OreExtension.C (σ := σ.toIntAlgHom) (δ := 0) a) = 0 := by
  rw [polyDegree_of_ne_zero (C_ne_zero ha), TauCeti.OreExtension.natDegree_C, Nat.cast_zero]

theorem polyDegree_add_le (P Q : SkewPoly K σ) :
    polyDegree (P + Q) ≤ max (polyDegree P) (polyDegree Q) := by
  by_cases hPQ : P + Q = 0
  · rw [hPQ, polyDegree_zero]; exact bot_le
  · by_cases hP : P = 0
    · subst hP; simp
    · by_cases hQ : Q = 0
      · subst hQ; simp
      · rw [polyDegree_of_ne_zero hPQ, polyDegree_of_ne_zero hP, polyDegree_of_ne_zero hQ]
        exact WithBot.coe_le_coe.mpr (TauCeti.OreExtension.natDegree_add_le P Q)

end PolyDeg

theorem polyDegree_mul {K : Type*} [Field K] {σ : K →+* K}
    (P Q : SkewPoly K σ) : polyDegree (P * Q) = polyDegree P + polyDegree Q := by
  by_cases hP : P = 0
  · subst hP; simp
  · by_cases hQ : Q = 0
    · subst hQ; simp
    · rw [polyDegree_of_ne_zero (mul_ne_zero hP hQ), polyDegree_of_ne_zero hP,
        polyDegree_of_ne_zero hQ, TauCeti.OreExtension.natDegree_mul σ.injective hP hQ,
        Nat.cast_add]

section MinPolyEndo
variable {K : Type*} [Field K] {σ : K →+* K}

/-- `R` is the *minimal twisted polynomial* of `f ∈ K[[T; σ]]` (`Section 6.3`, `L610–612`). -/
def IsMinimalTwistedPoly (f : SkewSeries K σ) (R : SkewPoly K σ) : Prop :=
  R.Monic ∧ syntacticIdeal f = Ideal.span {R}

theorem isMinimalTwistedPoly_def (f : SkewSeries K σ) (R : SkewPoly K σ) :
    IsMinimalTwistedPoly f R = (R.Monic ∧ syntacticIdeal f = Ideal.span {R}) := by rfl

@[grind =] theorem isMinimalTwistedPoly_iff (f : SkewSeries K σ) (R : SkewPoly K σ) :
    IsMinimalTwistedPoly f R ↔ R.Monic ∧ syntacticIdeal f = Ideal.span {R} := by rfl

theorem isMinimalTwistedPoly_zero : IsMinimalTwistedPoly (0 : SkewSeries K σ) 1 :=
  ⟨TauCeti.OreExtension.monic_one, by ext P; simp⟩

private lemma eq_of_monic_of_eq_mul_of_natDegree_le {L R S : SkewPoly K σ}
    (hL : L.Monic) (hR : R.Monic) (hSR : S * R = L) (hdeg : L.natDegree ≤ R.natDegree) :
    L = R := by
  have hS0 : S ≠ 0 := fun h ↦ hL.ne_zero (by rw [← hSR, h, zero_mul])
  have hmul : L.natDegree = S.natDegree + R.natDegree := by
    rw [← hSR, TauCeti.OreExtension.natDegree_mul σ.injective hS0 hR.ne_zero]
  have hSdeg : S.natDegree = 0 := by omega
  have hSlc : S.coeff 0 = 1 := by
    have h := hR.leadingCoeff_mul S
    rw [hSR, TauCeti.OreExtension.monic_iff.mp hL, TauCeti.OreExtension.leadingCoeff_def,
      hSdeg] at h; exact h.symm
  rw [← hSR, TauCeti.OreExtension.eq_C_coeff_zero_of_natDegree_eq_zero hSdeg, hSlc,
    TauCeti.OreExtension.C_one, one_mul]

/-- Every rational twisted series admits a unique minimal twisted polynomial (`L610–612`). -/
theorem existsUnique_minimalTwistedPoly_of_isRational {f : SkewSeries K σ} (hf : IsRational f) :
    ∃! R : SkewPoly K σ, IsMinimalTwistedPoly f R := by
  obtain ⟨R, hRmonic, hRI⟩ := TauCeti.OreExtension.exists_monic_span_singleton_of_ne_bot
    (isRational_iff_syntacticIdeal_ne_bot.mp hf)
  refine ⟨R, ⟨hRmonic, hRI⟩, fun R₁ ⟨hR₁monic, hR₁I⟩ ↦ ?_⟩
  have hspan : Ideal.span ({R₁} : Set (SkewPoly K σ)) = Ideal.span ({R} : Set (SkewPoly K σ)) :=
    hR₁I.symm.trans hRI
  obtain ⟨S₁, hS₁⟩ := Ideal.mem_span_singleton'.mp (hspan ▸ Ideal.mem_span_singleton_self R₁)
  obtain ⟨S₂, hS₂⟩ := Ideal.mem_span_singleton'.mp (hspan.symm ▸ Ideal.mem_span_singleton_self R)
  have hS₂0 : S₂ ≠ 0 := fun h ↦ hRmonic.ne_zero (by rw [← hS₂, h, zero_mul])
  have hdeg2 : R.natDegree = S₂.natDegree + R₁.natDegree := by
    rw [← hS₂, TauCeti.OreExtension.natDegree_mul σ.injective hS₂0 hR₁monic.ne_zero]
  exact eq_of_monic_of_eq_mul_of_natDegree_le hR₁monic hRmonic hS₁ (by omega)

/-- The unique monic generator of `syntacticIdeal f` when `f` is rational (`0` otherwise). -/
noncomputable def minPoly (f : SkewSeries K σ) : SkewPoly K σ := by
  classical
  exact if hf : IsRational f then (existsUnique_minimalTwistedPoly_of_isRational hf).choose else 0

theorem isMinimalTwistedPoly_minPoly {f : SkewSeries K σ} (hf : IsRational f) :
    IsMinimalTwistedPoly f (minPoly f) := by
  classical
  dsimp only [minPoly]; split_ifs
  exact (existsUnique_minimalTwistedPoly_of_isRational hf).choose_spec.1

theorem eq_minPoly_of_isMinimalTwistedPoly {f : SkewSeries K σ} {R : SkewPoly K σ}
    (hR : IsMinimalTwistedPoly f R) : R = minPoly f := by
  have hf : IsRational f := by
    rw [isRational_iff_syntacticIdeal_ne_bot, hR.2]
    intro hbot; exact hR.1.ne_zero (Ideal.mem_bot.mp (hbot ▸ Ideal.mem_span_singleton_self R))
  exact (existsUnique_minimalTwistedPoly_of_isRational hf).unique hR
    (isMinimalTwistedPoly_minPoly hf)

@[simp]
theorem minPoly_zero : minPoly (0 : SkewSeries K σ) = 1 :=
  (eq_minPoly_of_isMinimalTwistedPoly isMinimalTwistedPoly_zero).symm

/-- For any minimal twisted polynomial `R` of `f`, `seriesNatRank f = R.natDegree` (`L612`). -/
theorem seriesNatRank_eq_natDegree_of_isMinimalTwistedPoly {f : SkewSeries K σ}
    {R : SkewPoly K σ} (hR : IsMinimalTwistedPoly f R) : seriesNatRank f = R.natDegree := by
  rw [seriesNatRank_def]
  have hres : (syntacticIdeal f).restrictScalars K =
      (Ideal.span ({R} : Set (SkewPoly K σ))).restrictScalars K := by ext P; simp [hR.2]
  rw [(Submodule.quotEquivOfEq _ _ hres).finrank_eq, finrank_quot_span_singleton hR.1.ne_zero]

theorem seriesNatRank_eq_natDegree_minPoly {f : SkewSeries K σ} (hf : IsRational f) :
    seriesNatRank f = (minPoly f).natDegree :=
  seriesNatRank_eq_natDegree_of_isMinimalTwistedPoly (isMinimalTwistedPoly_minPoly hf)

@[simp]
theorem seriesNatRank_zero : seriesNatRank (0 : SkewSeries K σ) = 0 := by
  rw [seriesNatRank_eq_natDegree_of_isMinimalTwistedPoly isMinimalTwistedPoly_zero,
    TauCeti.OreExtension.natDegree_one]

end MinPolyEndo

section ReciprocalAndRank
variable {K : Type*} [Field K] {σ : K ≃+* K}

private lemma coeff_circ_eq_sum_range_of_le {P : SkewPoly K (σ : K →+* K)} {N : ℕ}
    (hN : P.natDegree ≤ N) (f : SkewSeries K (σ : K →+* K)) (n : ℕ) :
    (circ P f).coeff n =
      ∑ i ∈ Finset.range (N + 1), f.coeff (n + i) * ((σ : K →+* K)^[n]) (P.coeff i) := by
  rw [coeff_circ]
  refine Finset.sum_subset (fun i hi ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le
    ((TauCeti.OreExtension.le_natDegree_of_ne_zero
      (TauCeti.OreExtension.coeff_def P i ▸ Finsupp.mem_support_iff.mp hi)).trans hN)))
    fun i _ hnot ↦ ?_
  have hi0 : P.coeff i = 0 :=
    TauCeti.OreExtension.coeff_def P i ▸ Finsupp.notMem_support_iff.mp hnot
  rw [hi0, iterate_map_zero, mul_zero]

private lemma coeff_mul_rightReciprocal_eq_zero_of_circ_eq_zero
    {f : SkewSeries K (σ : K →+* K)} {R : SkewPoly K (σ : K →+* K)}
    (hcirc : circ R f = 0) (n : ℕ) :
    (f * polyToSeries K (σ : K →+* K) (rightReciprocal R)).coeff (n + R.natDegree) = 0 := by
  let r := R.natDegree
  rw [Ring.SkewFormalPowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Nat.succ_eq_add_one, add_assoc n r 1, Finset.sum_range_add]
  have h1 : ∑ i ∈ Finset.range n, f.coeff i * ((σ : K →+* K)^[i])
      ((polyToSeries K (σ : K →+* K) (rightReciprocal R)).coeff (n + r - i)) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      have hlt : ¬ (n + r - i ≤ r) := by have := Finset.mem_range.mp hi; omega
      rw [coeff_polyToSeries, coeff_rightReciprocal, ite_eq_right_iff.mpr fun h ↦ (hlt h).elim,
        iterate_map_zero, mul_zero]
  have h2 : ∑ k ∈ Finset.range (r + 1), f.coeff (n + k) * ((σ : K →+* K)^[n + k])
      ((polyToSeries K (σ : K →+* K) (rightReciprocal R)).coeff (n + r - (n + k))) = 0 := by
    have heq : ∀ k ∈ Finset.range (r + 1), f.coeff (n + k) * ((σ : K →+* K)^[n + k])
        ((polyToSeries K (σ : K →+* K) (rightReciprocal R)).coeff (n + r - (n + k))) =
        f.coeff (n + k) * ((σ : K →+* K)^[n]) (R.coeff k) := fun k hk ↦ by
      have hkr : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [show n + r - (n + k) = r - k by omega, coeff_polyToSeries, coeff_rightReciprocal,
        ite_eq_left_iff.mpr fun h ↦ absurd (Nat.sub_le r k) h, show r - (r - k) = k by omega,
        Function.iterate_add_apply, ringEquiv_iterate_symm_iterate]
    rw [Finset.sum_congr rfl heq, ← coeff_circ_eq_sum_range_of_le (le_refl r) f n, hcirc,
      Ring.SkewFormalPowerSeries.coeff_zero]
  rw [h1, h2, add_zero]

private lemma circ_X_pow_mul_leftReciprocal_eq_zero {f : SkewSeries K (σ : K →+* K)}
    {P Q : SkewPoly K (σ : K →+* K)}
    (hPQ : f * polyToSeries K (σ : K →+* K) Q = polyToSeries K (σ : K →+* K) P) :
    let k : ℕ := if polyDegree P < polyDegree Q then 0 else P.natDegree - Q.natDegree + 1
    circ (TauCeti.OreExtension.X ^ k * leftReciprocal Q) f = 0 := by
  intro k
  by_cases hQ : Q = 0
  · subst hQ; rw [leftReciprocal_zero, mul_zero, zero_circ]
  let q := Q.natDegree
  let L := TauCeti.OreExtension.X ^ k * leftReciprocal Q
  have hLle : L.natDegree ≤ q + k := TauCeti.OreExtension.natDegree_le_iff.mpr fun i hi ↦ by
    rw [coeff_X_pow_mul_leftReciprocal, ite_eq_right_iff.mpr fun h ↦ absurd h.2 (not_le_of_gt hi)]
  ext n
  rw [Ring.SkewFormalPowerSeries.coeff_zero, coeff_circ_eq_sum_range_of_le hLle]
  have hPcoeff : (f * polyToSeries K (σ : K →+* K) Q).coeff (n + (q + k)) = 0 := by
    rw [hPQ, coeff_polyToSeries]
    by_cases hP : P = 0
    · rw [hP, TauCeti.OreExtension.coeff_zero]
    · refine TauCeti.OreExtension.coeff_eq_zero_of_natDegree_lt ?_
      by_cases hlt : P.natDegree < q
      · omega
      · have hk_eq : k = P.natDegree - q + 1 := by
          dsimp only [k]; rw [polyDegree_of_ne_zero hP, polyDegree_of_ne_zero hQ]
          exact ite_eq_right_iff.mpr fun h ↦ (hlt (by exact_mod_cast h)).elim
        omega
  rw [Ring.SkewFormalPowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Nat.succ_eq_add_one, add_assoc n (q + k) 1, Finset.sum_range_add] at hPcoeff
  have h1 : ∑ i ∈ Finset.range n, f.coeff i * ((σ : K →+* K)^[i])
      ((polyToSeries K (σ : K →+* K) Q).coeff (n + (q + k) - i)) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      have hgt : q < n + (q + k) - i := by have := Finset.mem_range.mp hi; omega
      rw [coeff_polyToSeries, TauCeti.OreExtension.coeff_eq_zero_of_natDegree_lt hgt,
        iterate_map_zero, mul_zero]
  have h2 : ∑ j ∈ Finset.range (q + k + 1), f.coeff (n + j) * ((σ : K →+* K)^[n]) (L.coeff j) =
      ∑ j ∈ Finset.range (q + k + 1), f.coeff (n + j) * ((σ : K →+* K)^[n + j])
        ((polyToSeries K (σ : K →+* K) Q).coeff (n + (q + k) - (n + j))) :=
    Finset.sum_congr rfl fun j hj ↦ by
      have hjqk : j ≤ q + k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [show n + (q + k) - (n + j) = q + k - j by omega, coeff_polyToSeries,
        coeff_X_pow_mul_leftReciprocal]
      by_cases hkj : k ≤ j
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hkj, hjqk⟩ h, Function.iterate_add_apply]
      · rw [ite_eq_right_iff.mpr fun h ↦ (hkj h.1).elim, iterate_map_zero, mul_zero,
          TauCeti.OreExtension.coeff_eq_zero_of_natDegree_lt (by omega), iterate_map_zero, mul_zero]
  rw [h1, zero_add] at hPcoeff
  exact h2.trans hPcoeff

/-- Proposition `(P)reciprocal` (`L615–652`): if `(P, Q)` is the minimal right fraction of `f` and
`R` is the minimal twisted polynomial of `f`, then `T^k Q_* = R` and `R^* = Q`, where
`k = if polyDegree P < polyDegree Q then 0 else P.natDegree - Q.natDegree + 1`. -/
theorem minPoly_eq_X_pow_mul_leftReciprocal_and_rightReciprocal_eq
    {f : SkewSeries K (σ : K →+* K)} {P Q R : SkewPoly K (σ : K →+* K)}
    (_hf : IsRational f) (hPQ : IsMinimalRightFraction f P Q)
    (hR : IsMinimalTwistedPoly f R) :
    let k : ℕ := if polyDegree P < polyDegree Q then 0 else P.natDegree - Q.natDegree + 1
    TauCeti.OreExtension.X ^ k * leftReciprocal Q = R ∧ rightReciprocal R = Q := by
  intro k
  have hcircR : circ R f = 0 :=
    (mem_syntacticIdeal_iff f R).mp (hR.2 ▸ Ideal.mem_span_singleton_self R)
  have hmem_poly : f * polyToSeries K (σ : K →+* K) (rightReciprocal R) ∈
      Set.range (polyToSeries K (σ : K →+* K)) := by
    rw [mem_range_polyToSeries_iff]
    refine ⟨R.natDegree, fun m hm ↦ ?_⟩
    rw [← Nat.sub_add_cancel hm]
    exact coeff_mul_rightReciprocal_eq_zero_of_circ_eq_zero hcircR (m - R.natDegree)
  obtain ⟨M, hM⟩ := hmem_poly
  have hMdeg : M = 0 ∨ M.natDegree < R.natDegree := by
    by_cases hM0 : M = 0
    · exact Or.inl hM0
    · right; by_contra hle
      have hlc : M.leadingCoeff = 0 := by
        rw [TauCeti.OreExtension.leadingCoeff_def, ← coeff_polyToSeries, hM,
          ← Nat.sub_add_cancel (not_lt.mp hle)]
        exact coeff_mul_rightReciprocal_eq_zero_of_circ_eq_zero hcircR (M.natDegree - R.natDegree)
      exact TauCeti.OreExtension.leadingCoeff_eq_zero.not.mpr hM0 hlc
  obtain ⟨S, hMS, hRS⟩ := minimalRightFraction_dvd_of_eq hPQ
    (rightReciprocal_ne_zero_of_monic hR.1) hM.symm
  have hS0 : S ≠ 0 := fun h ↦ rightReciprocal_ne_zero_of_monic hR.1 (by rw [hRS, h, mul_zero])
  have hq_le_r : Q.natDegree ≤ R.natDegree := by
    have h1 := natDegree_rightReciprocal_le R
    rw [hRS, TauCeti.OreExtension.natDegree_mul σ.injective hPQ.1 hS0] at h1; omega
  have hp_lt_r : P ≠ 0 → P.natDegree < R.natDegree := fun hP0 ↦ by
    have hMlt := hMdeg.resolve_left (by rw [hMS]; exact mul_ne_zero hP0 hS0)
    rw [hMS, TauCeti.OreExtension.natDegree_mul σ.injective hP0 hS0] at hMlt; omega
  let L := TauCeti.OreExtension.X ^ k * leftReciprocal Q
  obtain ⟨S₁, hS₁⟩ := Ideal.mem_span_singleton'.mp (show L ∈ Ideal.span ({R} : Set _) by
    rw [← hR.2, mem_syntacticIdeal_iff]; exact circ_X_pow_mul_leftReciprocal_eq_zero hPQ.2.1)
  have hLR_deg : L.natDegree ≤ R.natDegree := by
    rw [natDegree_X_pow_mul_leftReciprocal k (by rw [hPQ.2.2.2]; exact one_ne_zero)]
    by_cases hcond : polyDegree P < polyDegree Q
    · dsimp only [k]; rw [ite_eq_left_iff.mpr fun h ↦ (h hcond).elim, add_zero]; exact hq_le_r
    · have hP0 : P ≠ 0 := fun hP ↦ hcond <| by
        rw [hP, polyDegree_zero, polyDegree_of_ne_zero hPQ.1]; exact WithBot.bot_lt_coe _
      have hqp : Q.natDegree ≤ P.natDegree := by
        by_contra hlt; exact hcond <| by
          rw [polyDegree_of_ne_zero hP0, polyDegree_of_ne_zero hPQ.1]
          exact_mod_cast Nat.lt_of_not_le hlt
      dsimp only [k]; rw [ite_eq_right_iff.mpr fun h ↦ (hcond h).elim]
      have hlt := hp_lt_r hP0; omega
  have hLR := eq_of_monic_of_eq_mul_of_natDegree_le
    (monic_X_pow_mul_leftReciprocal k hPQ.2.2.2) hR.1 hS₁ hLR_deg
  refine ⟨hLR, ?_⟩
  rw [← hLR]
  exact rightReciprocal_X_pow_mul_leftReciprocal k (by rw [hPQ.2.2.2]; exact one_ne_zero)

/-- Corollary (`L664`): `(seriesNatRank f : WithBot ℕ) = max (polyDegree Q) (polyDegree P + 1)`,
covering `f = 0` uniformly via `polyDegree 0 = ⊥`. -/
theorem rank_eq_max_degree {f : SkewSeries K (σ : K →+* K)} {P Q : SkewPoly K (σ : K →+* K)}
    (hf : IsRational f) (hPQ : IsMinimalRightFraction f P Q) :
    (seriesNatRank f : WithBot ℕ) = max (polyDegree Q) (polyDegree P + 1) := by
  obtain ⟨hLR, _⟩ := minPoly_eq_X_pow_mul_leftReciprocal_and_rightReciprocal_eq
    hf hPQ (isMinimalTwistedPoly_minPoly hf)
  rw [seriesNatRank_eq_natDegree_minPoly hf, ← hLR,
    natDegree_X_pow_mul_leftReciprocal _ (by rw [hPQ.2.2.2]; exact one_ne_zero),
    polyDegree_of_ne_zero hPQ.1]
  by_cases hP : P = 0
  · subst hP; rw [polyDegree_zero]; simp
  · rw [polyDegree_of_ne_zero hP]
    by_cases hlt : P.natDegree < Q.natDegree
    · have hlt' : (P.natDegree : WithBot ℕ) < (Q.natDegree : WithBot ℕ) := by exact_mod_cast hlt
      rw [ite_eq_left_iff.mpr fun h ↦ (h hlt').elim, add_zero]
      exact (max_eq_left (by exact_mod_cast Nat.succ_le_of_lt hlt)).symm
    · have hlt' : ¬ (P.natDegree : WithBot ℕ) < (Q.natDegree : WithBot ℕ) := by exact_mod_cast hlt
      rw [ite_eq_right_iff.mpr fun h ↦ (hlt' h).elim,
        show Q.natDegree + (P.natDegree - Q.natDegree + 1) = P.natDegree + 1 by omega]
      exact (max_eq_right (by exact_mod_cast (show Q.natDegree ≤ P.natDegree + 1 by omega))).symm

/-- Explicit `ℕ` rank formula when `P ≠ 0`: `seriesNatRank f = max Q.natDegree (P.natDegree + 1)`
(`Corollary L664`). -/
theorem seriesNatRank_eq_max_natDegree {f : SkewSeries K (σ : K →+* K)}
    {P Q : SkewPoly K (σ : K →+* K)} (hf : IsRational f) (hPQ : IsMinimalRightFraction f P Q)
    (hP : P ≠ 0) : seriesNatRank f = max Q.natDegree (P.natDegree + 1) := by
  have h := rank_eq_max_degree hf hPQ
  rw [polyDegree_of_ne_zero hPQ.1, polyDegree_of_ne_zero hP] at h
  rcases le_or_gt (P.natDegree + 1) Q.natDegree with h1 | h1
  · rw [max_eq_left h1]; rw [max_eq_left (by exact_mod_cast h1)] at h; exact Nat.cast_injective h
  · rw [max_eq_right h1.le]
    rw [max_eq_right (by exact_mod_cast h1.le)] at h; exact Nat.cast_injective h

end ReciprocalAndRank

end MinimalTwistedPolyAndRank

end Papers.arxiv_2202_11131
