

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroshi Nozaki, "Bounds for sets with few
   distances distinct modulo a prime ideal", arXiv:2203.04492v3, https://arxiv.org/abs/2203.04492.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.DistanceSet.Basic
public import PaperLib.Geometry.Euclidean.DistanceSet.LRS
public import PaperLib.Geometry.Euclidean.DistanceSet.PolynomialSpace
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Papers.arxiv_2203_04492.LocalizationSubring

import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.DedekindDomain.Factorization
import TauCeti.NumberTheory.NumberField.Quadratic.EmbeddingBound
import TauCeti.NumberTheory.NumberField.Quadratic.PrimeDecomposition

/-!
# Nozaki's Mod-$\mathfrak{p}$ and General-Ideal Distance Bounds

Formalization of the algebraic preliminaries, main mod-$\mathfrak{p}$ bound (Theorem 3.1),
general-ideal bound (Theorem 3.4), Dedekind/CRT comparison, corollaries (Corollary 3.2,
Theorem 1.1), and tight $\mathbb{Q}(\sqrt{3})$ (Example 3.3) and non-prime witnesses from
Hiroshi Nozaki, *Bounds for sets with few distances distinct modulo a prime ideal*
(`arXiv:2203.04492v3`). All declarations live inside `namespace Papers.arxiv_2203_04492`.

## Main declarations

* `Ideal.LocalizationAtPrime.isDiscreteValuationRing`,
  `Ideal.LocalizationAtPrime.isPrincipalIdealRing`: localizations of `𝓞 K` at prime ideals are
  DVRs (for `p ≠ ⊥`) and PIDs (for all primes).
* `Ideal.equivQuotLocalizationAtPrime`, `Ideal.equivQuotLocalizationAtPrime_def`,
  `Ideal.equivQuotLocalizationAtPrime_mk`, `Ideal.equivQuotLocalizationAtPrime_symm_mk`,
  `Ideal.equivQuotLocalizationAtPrime_symm_algebraMap`: residue field isomorphism
  `𝓞 K ⧸ p ≃+* (Localization.AtPrime p) ⧸ p (Localization.AtPrime p)` for `p ≠ ⊥`.
* `Ideal.bot_not_isMaximal_ringOfIntegers`,
  `Ideal.not_surjective_quotient_localizationAtPrime_bot`: boundary checks at `p = ⊥` for the
  Section 2 algebraic remarks.
* `Ideal.prod_normalizedFactors_pow_eq`, `Ideal.quotientUnitPreimageEquiv`,
  `Ideal.quotientUnitPreimageEquiv_def`, `Ideal.quotientUnitPreimageEquiv_symm_def`,
  `Ideal.quotientUnitPreimageEquiv_mk`, `Ideal.quotientUnitPreimageEquiv_symm_mk`,
  `Ideal.quotientUnitPreimageEquiv_symm_algebraMap`, `Ideal.quotientUnitPreimageEquivPiPow`,
  `Ideal.quotientUnitPreimageEquivPiPow_def`, `Ideal.quotientUnitPreimageEquivPiPow_mk`,
  `Ideal.quotientUnitPreimageEquivPiPow_symm_mk`, `Ideal.unitsQuotientUnitPreimageEquivPiPow`,
  `Ideal.unitsQuotientUnitPreimageEquivPiPow_def`, `Ideal.unitsQuotientUnitPreimageEquivPiPow_val`,
  `Ideal.unitsQuotientUnitPreimageEquivPiPow_symm_val`, `Ideal.quotientAtPrimePowToModPrime`,
  `Ideal.quotientAtPrimePowToModPrime_def`, `Ideal.quotientAtPrimePowToModPrime_mk`,
  `Ideal.quotientUnitPreimageToPiModAtPrime`, `Ideal.quotientUnitPreimageToPiModAtPrime_def`,
  `Ideal.quotientUnitPreimageToPiModAtPrime_mk`, `Ideal.ncard_image_mod_atPrime_le_mod_ideal`:
  Dedekind prime-power factorization, CRT isomorphism and projection chain for $A_I / I A_I$, and
  prime-ideal dominance comparison.
* `Set.ncard_le_of_sqDistances_mod_atPrime_inner`, `Set.ncard_le_of_sqDistances_mod_atPrime`:
  Nozaki's main mod-$\mathfrak{p}$ bound (Theorem 3.1).
* `Set.ncard_le_of_sqDistances_mod_ideal_inner`, `Set.ncard_le_of_sqDistances_mod_ideal`:
  Nozaki's general-ideal bound (Theorem 3.4).
* `Set.ncard_le_of_sqDistances_mod_prime_inner`, `Set.ncard_le_of_sqDistances_mod_prime`:
  integral mod-$\mathfrak{p}$ corollary (Corollary 3.2).
* `Set.ncard_le_of_sqDistances_mod_natPrime_inner`, `Set.ncard_le_of_sqDistances_mod_natPrime`:
  Blokhuis's rational-integer mod-$p$ bound (Theorem 1.1).
* `Set.not_ncard_le_of_fractionSubring_top`, `Ideal.zero_mem_unitPreimageSubmonoid_top`,
  `Ideal.subsingleton_localization_unitPreimage_top`: necessity of the local-ring and `I ≠ ⊤`
  hypotheses.
* `EuclideanSpace.exists_example_modPrime_tight`,
  `EuclideanSpace.exists_example_any_ideal_nonprime`: tight `ℚ(√3)` (Example 3.3) and non-prime
  ideal witnesses.

## Source correspondence

* `main.tex` (`arXiv:2203.04492v3`):
  - Section 1, Theorem 1.1 (Blokhuis's rational-integer mod-$p$ bound).
  - Section 2, algebraic remarks on `A_p`.
  - Section 3, Theorem 3.1, Corollary 3.2, Example 3.3, Theorem 3.4, and the CRT prime-dominance
    comparison.

## Formalization notes

* Following standard number-theoretic convention, the Section 2 remarks on maximality and the
  residue-field isomorphism apply to nonzero prime ideals (`p ≠ ⊥`), made explicit in
  `Ideal.LocalizationAtPrime.isDiscreteValuationRing` and `Ideal.equivQuotLocalizationAtPrime`.
  Theorem 3.1 and Corollary 3.2 hold for all prime ideals including `p = ⊥`.
* Theorem 3.4 requires properness `I ≠ ⊤` so that `0 ∉ Ideal.unitPreimageSubmonoid I` and
  `Localization (Ideal.unitPreimageSubmonoid I)` embeds into `K`.
-/

@[expose] public section

open scoped NumberField

namespace Papers.arxiv_2203_04492

section IdealRemarks

namespace Ideal

namespace LocalizationAtPrime

/-- For every nonzero prime ideal `p` of `𝓞 K`, the localization `Localization.AtPrime p` is a
discrete valuation ring. -/
theorem isDiscreteValuationRing {K : Type*} [Field K] [NumberField K]
    (p : Ideal (𝓞 K)) [p.IsPrime] (hp : p ≠ ⊥) :
    IsDiscreteValuationRing (Localization.AtPrime p) :=
  IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (𝓞 K) hp _

/-- For every prime ideal `p` of `𝓞 K` (including `p = ⊥`), `Localization.AtPrime p` is a
principal ideal ring. -/
theorem isPrincipalIdealRing {K : Type*} [Field K] [NumberField K]
    (p : Ideal (𝓞 K)) [p.IsPrime] :
    IsPrincipalIdealRing (Localization.AtPrime p) := by
  by_cases hp : p = ⊥
  · subst hp
    have : IsFractionRing (𝓞 K) (Localization.AtPrime (⊥ : Ideal (𝓞 K))) := by
      simpa [Ideal.primeCompl_bot] using
        Localization.isLocalization (M := (⊥ : Ideal (𝓞 K)).primeCompl)
    let _ : Field (Localization.AtPrime (⊥ : Ideal (𝓞 K))) := IsFractionRing.toField (𝓞 K)
    exact DivisionSemiring.isPrincipalIdealRing _
  · have : IsDiscreteValuationRing (Localization.AtPrime p) := isDiscreteValuationRing p hp
    exact inferInstance

end LocalizationAtPrime

/-- For a nonzero prime ideal `p` of `𝓞 K`, the natural ring isomorphism
`𝓞 K ⧸ p ≃+* Localization.AtPrime p ⧸ Ideal.map (algebraMap (𝓞 K) (Localization.AtPrime p)) p`. -/
noncomputable def equivQuotLocalizationAtPrime {K : Type*} [Field K] [NumberField K]
    (p : Ideal (𝓞 K)) [p.IsPrime] (hp : p ≠ ⊥) :
    (𝓞 K ⧸ p) ≃+*
      (Localization.AtPrime p ⧸
        Ideal.map (algebraMap (𝓞 K) (Localization.AtPrime p)) p) :=
  have : p.IsMaximal := ‹p.IsPrime›.isMaximal hp
  (IsLocalization.AtPrime.equivQuotMaximalIdeal p (Localization.AtPrime p)).toRingEquiv.trans
    (Ideal.quotEquivOfEq (Localization.AtPrime.map_eq_maximalIdeal (I := p)).symm)

theorem equivQuotLocalizationAtPrime_def {K : Type*} [Field K] [NumberField K]
    (p : Ideal (𝓞 K)) [p.IsPrime] (hp : p ≠ ⊥) :
    equivQuotLocalizationAtPrime p hp =
      have : p.IsMaximal := ‹p.IsPrime›.isMaximal hp
      (IsLocalization.AtPrime.equivQuotMaximalIdeal p (Localization.AtPrime p)).toRingEquiv.trans
        (Ideal.quotEquivOfEq (Localization.AtPrime.map_eq_maximalIdeal (I := p)).symm) :=
  rfl

@[simp, grind =]
theorem equivQuotLocalizationAtPrime_mk {K : Type*} [Field K] [NumberField K]
    (p : Ideal (𝓞 K)) [p.IsPrime] (hp : p ≠ ⊥) (x : 𝓞 K) :
    equivQuotLocalizationAtPrime p hp (Ideal.Quotient.mk p x) =
      Ideal.Quotient.mk (Ideal.map (algebraMap (𝓞 K) (Localization.AtPrime p)) p)
        (algebraMap (𝓞 K) (Localization.AtPrime p) x) :=
  rfl

/-- Image of a residue `Ideal.Quotient.mk _ (algebraMap _ _ x)` under
`(equivQuotLocalizationAtPrime p hp).symm`. -/
theorem equivQuotLocalizationAtPrime_symm_mk {K : Type*} [Field K] [NumberField K]
    (p : Ideal (𝓞 K)) [p.IsPrime] (hp : p ≠ ⊥) (x : 𝓞 K) :
    (equivQuotLocalizationAtPrime p hp).symm
        (Ideal.Quotient.mk (Ideal.map (algebraMap (𝓞 K) (Localization.AtPrime p)) p)
          (algebraMap (𝓞 K) (Localization.AtPrime p) x)) =
      Ideal.Quotient.mk p x :=
  (equivQuotLocalizationAtPrime p hp).symm_apply_apply (Ideal.Quotient.mk p x)

@[simp, grind =]
theorem equivQuotLocalizationAtPrime_symm_algebraMap {K : Type*} [Field K] [NumberField K]
    (p : Ideal (𝓞 K)) [p.IsPrime] (hp : p ≠ ⊥) (x : 𝓞 K) :
    (equivQuotLocalizationAtPrime p hp).symm
        (algebraMap (𝓞 K)
          (Localization.AtPrime p ⧸
            Ideal.map (algebraMap (𝓞 K) (Localization.AtPrime p)) p) x) =
      Ideal.Quotient.mk p x := by
  rw [← Ideal.Quotient.mk_algebraMap]
  exact equivQuotLocalizationAtPrime_symm_mk p hp x

/-- The zero ideal `(⊥ : Ideal (𝓞 K))` is prime in `𝓞 K` for every number field `K`, yet is not
maximal because `𝓞 K` is not a field. -/
theorem bot_not_isMaximal_ringOfIntegers (K : Type*) [Field K] [NumberField K] :
    ¬ (⊥ : Ideal (𝓞 K)).IsMaximal :=
  fun h ↦ Ring.ne_bot_of_isMaximal_of_not_isField h (NumberField.RingOfIntegers.not_isField K) rfl

/-- At `p = ⊥`, the canonical ring homomorphism `𝓞 K ⧸ ⊥ →+* Localization.AtPrime ⊥ ⧸ ⊥` is not
surjective (`2` becomes invertible in `K`, whereas `1 / 2` is not an algebraic integer). -/
theorem not_surjective_quotient_localizationAtPrime_bot (K : Type*) [Field K] [NumberField K] :
    ¬ Function.Surjective
        (Ideal.quotientMap
          (Ideal.map (algebraMap (𝓞 K) (Localization.AtPrime (⊥ : Ideal (𝓞 K)))) ⊥)
          (algebraMap (𝓞 K) (Localization.AtPrime (⊥ : Ideal (𝓞 K))))
          Ideal.le_comap_map) := by
  intro hsurj
  have h2mem : (2 : 𝓞 K) ∈ (⊥ : Ideal (𝓞 K)).primeCompl := by simp
  obtain ⟨x, hx⟩ := hsurj (Ideal.Quotient.mk _
    (IsLocalization.mk' (Localization.AtPrime (⊥ : Ideal (𝓞 K))) 1 ⟨2, h2mem⟩))
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [Ideal.quotientMap_mk, Ideal.Quotient.eq, Ideal.map_bot, Ideal.mem_bot, sub_eq_zero] at hx
  have hmul := congrArg (· * algebraMap (𝓞 K) (Localization.AtPrime (⊥ : Ideal (𝓞 K))) 2) hx
  rw [← map_mul, IsLocalization.mk'_spec] at hmul
  have hinj : Function.Injective (algebraMap (𝓞 K) (Localization.AtPrime (⊥ : Ideal (𝓞 K)))) :=
    FaithfulSMul.algebraMap_injective _ _
  have ha2 : a * 2 = 1 := hinj hmul
  have haK : (a : K) * 2 = 1 := by
    have h := congrArg (algebraMap (𝓞 K) K) ha2
    rw [map_mul, map_ofNat, map_one] at h
    exact h
  have hint_half : IsIntegral ℤ ((1 / 2 : ℚ)) := by
    have hq : algebraMap ℚ K (1 / 2 : ℚ) = (a : K) := by
      have h2K : (2 : K) ≠ 0 := by norm_num
      rw [map_div₀, map_one, map_ofNat]
      exact (eq_div_of_mul_eq h2K haK).symm
    exact (isIntegral_algHom_iff (IsScalarTower.toAlgHom ℤ ℚ K)
      (FaithfulSMul.algebraMap_injective ℚ K)).mp (hq ▸ a.isIntegral_coe)
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint_half
  have hz2 : 2 * z = 1 := by
    simp only [eq_intCast] at hz
    have hq : (2 * (z : ℚ)) = 1 := by rw [hz]; norm_num
    exact_mod_cast hq
  omega

/-- Every nonzero ideal `I` of a Dedekind domain `A` equals the finite product of prime powers over
`(normalizedFactors I).toFinset`. -/
theorem prod_normalizedFactors_pow_eq {A : Type*} [CommRing A] [IsDedekindDomain A]
    {I : Ideal A} (hI : I ≠ ⊥) :
    ∏ p ∈ (UniqueFactorizationMonoid.normalizedFactors I).toFinset,
        p ^ Multiset.count p (UniqueFactorizationMonoid.normalizedFactors I) = I := by
  classical
  have hmap :=
    (Finset.prod_multiset_map_count (UniqueFactorizationMonoid.normalizedFactors I) id).symm
  simp only [id] at hmap
  rw [Multiset.map_id'] at hmap
  exact hmap.trans (Ideal.prod_normalizedFactors_eq_self hI)

/-- Canonical isomorphism `A ⧸ I ≃+* A_I ⧸ I A_I` for `A_I = Localization (unitPreimageSubmonoid
I)`,
since every element of `unitPreimageSubmonoid I` is already a unit in `A ⧸ I`. -/
noncomputable def quotientUnitPreimageEquiv {A : Type*} [CommRing A] (I : Ideal A) :
    (A ⧸ I) ≃+*
      (Localization (unitPreimageSubmonoid I) ⧸
        Ideal.map (algebraMap A (Localization (unitPreimageSubmonoid I))) I) :=
  let φ : (A ⧸ I) →+*
      (Localization (unitPreimageSubmonoid I) ⧸
        Ideal.map (algebraMap A (Localization (unitPreimageSubmonoid I))) I) :=
    Ideal.quotientMap (Ideal.map (algebraMap A (Localization (unitPreimageSubmonoid I))) I)
      (algebraMap A _) Ideal.le_comap_map
  let liftF : Localization (unitPreimageSubmonoid I) →+* (A ⧸ I) :=
    IsLocalization.lift (M := unitPreimageSubmonoid I) (g := Ideal.Quotient.mk I)
      fun s ↦ mem_unitPreimageSubmonoid_iff.mp s.2
  have hker : Ideal.map (algebraMap A (Localization (unitPreimageSubmonoid I))) I ≤
      RingHom.ker liftF := by
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    dsimp only [liftF]
    rw [Ideal.mem_comap, RingHom.mem_ker, IsLocalization.lift_eq, Ideal.Quotient.eq_zero_iff_mem]
    exact ha
  let ψ : (Localization (unitPreimageSubmonoid I) ⧸
      Ideal.map (algebraMap A (Localization (unitPreimageSubmonoid I))) I) →+* (A ⧸ I) :=
    Ideal.Quotient.lift _ liftF hker
  have hleft : ψ.comp φ = RingHom.id (A ⧸ I) := by
    apply Ideal.Quotient.ringHom_ext
    refine RingHom.ext fun a ↦ ?_
    dsimp only [φ, ψ, RingHom.comp_apply, RingHom.id_apply]
    change liftF (algebraMap A (Localization (unitPreimageSubmonoid I)) a) = Ideal.Quotient.mk I a
    dsimp only [liftF]
    exact IsLocalization.lift_eq _ a
  have hright : φ.comp ψ =
      RingHom.id (Localization (unitPreimageSubmonoid I) ⧸
        Ideal.map (algebraMap A (Localization (unitPreimageSubmonoid I))) I) := by
    apply Ideal.Quotient.ringHom_ext
    apply IsLocalization.ringHom_ext (unitPreimageSubmonoid I)
    refine RingHom.ext fun a ↦ ?_
    dsimp only [φ, ψ, RingHom.comp_apply, RingHom.id_apply]
    change φ (liftF (algebraMap A (Localization (unitPreimageSubmonoid I)) a)) =
      Ideal.Quotient.mk (Ideal.map (algebraMap A (Localization (unitPreimageSubmonoid I))) I)
        (algebraMap A (Localization (unitPreimageSubmonoid I)) a)
    dsimp only [liftF]
    rw [IsLocalization.lift_eq]
    rfl
  { __ := φ
    invFun := ψ
    left_inv := RingHom.congr_fun hleft
    right_inv := RingHom.congr_fun hright }

theorem quotientUnitPreimageEquiv_def {A : Type*} [CommRing A] (I : Ideal A) (x : A ⧸ I) :
    quotientUnitPreimageEquiv I x =
      Ideal.quotientMap (Ideal.map (algebraMap A (Localization (unitPreimageSubmonoid I))) I)
        (algebraMap A _) Ideal.le_comap_map x :=
  rfl

theorem quotientUnitPreimageEquiv_symm_def {A : Type*} [CommRing A] (I : Ideal A)
    (α : Localization (unitPreimageSubmonoid I)) :
    (quotientUnitPreimageEquiv I).symm
        (Ideal.Quotient.mk (Ideal.map (algebraMap A (Localization (unitPreimageSubmonoid I))) I)
          α) =
      IsLocalization.lift (M := unitPreimageSubmonoid I) (g := Ideal.Quotient.mk I)
        (fun s ↦ mem_unitPreimageSubmonoid_iff.mp s.2) α :=
  rfl

@[simp, grind =]
theorem quotientUnitPreimageEquiv_mk {A : Type*} [CommRing A] (I : Ideal A) (a : A) :
    quotientUnitPreimageEquiv I (Ideal.Quotient.mk I a) =
      Ideal.Quotient.mk (Ideal.map (algebraMap A (Localization (unitPreimageSubmonoid I))) I)
        (algebraMap A (Localization (unitPreimageSubmonoid I)) a) :=
  rfl

/-- Image of a residue `Ideal.Quotient.mk _ (algebraMap _ _ a)` under
`(quotientUnitPreimageEquiv I).symm`. -/
theorem quotientUnitPreimageEquiv_symm_mk {A : Type*} [CommRing A] (I : Ideal A) (a : A) :
    (quotientUnitPreimageEquiv I).symm
        (Ideal.Quotient.mk (Ideal.map (algebraMap A (Localization (unitPreimageSubmonoid I))) I)
          (algebraMap A (Localization (unitPreimageSubmonoid I)) a)) =
      Ideal.Quotient.mk I a :=
  (quotientUnitPreimageEquiv I).symm_apply_apply (Ideal.Quotient.mk I a)

@[simp, grind =]
theorem quotientUnitPreimageEquiv_symm_algebraMap {A : Type*} [CommRing A] (I : Ideal A)
    (a : A) :
    (quotientUnitPreimageEquiv I).symm
        (algebraMap A
          (Localization (unitPreimageSubmonoid I) ⧸
            Ideal.map (algebraMap A (Localization (unitPreimageSubmonoid I))) I) a) =
      Ideal.Quotient.mk I a := by
  rw [← Ideal.Quotient.mk_algebraMap]
  exact quotientUnitPreimageEquiv_symm_mk I a

/-- **Chinese Remainder Theorem for ideal-unit localizations in a Dedekind domain**:
for any nonzero ideal `I`, `A_I ⧸ I A_I` is canonically isomorphic as a ring to
`∏ p, A_p ⧸ p^{e_p} A_p` over the prime factors `p` of `I` with multiplicity `e_p`. -/
noncomputable def quotientUnitPreimageEquivPiPow {A : Type*} [CommRing A] [IsDedekindDomain A]
    {I : Ideal A} (hI : I ≠ ⊥) :
    (Localization (unitPreimageSubmonoid I) ⧸
        Ideal.map (algebraMap A (Localization (unitPreimageSubmonoid I))) I) ≃+*
      ∀ p : (UniqueFactorizationMonoid.normalizedFactors I).toFinset,
        @Localization.AtPrime A _ p.1
            (Ideal.isPrime_of_mem_normalizedFactors hI (Multiset.mem_toFinset.mp p.2)) ⧸
          Ideal.map
              (algebraMap A
                (@Localization.AtPrime A _ p.1
                  (Ideal.isPrime_of_mem_normalizedFactors hI (Multiset.mem_toFinset.mp p.2))))
              p.1 ^
            Multiset.count p.1 (UniqueFactorizationMonoid.normalizedFactors I) :=
  (quotientUnitPreimageEquiv I).symm.trans
    ((IsDedekindDomain.quotientEquivPiOfFinsetProdEq I id
        (fun p ↦ Multiset.count p (UniqueFactorizationMonoid.normalizedFactors I))
        (fun p hp ↦ UniqueFactorizationMonoid.prime_of_normalized_factor p
          (Multiset.mem_toFinset.mp hp))
        (fun _ _ _ _ h ↦ h) (prod_normalizedFactors_pow_eq hI)).trans
      (RingEquiv.piCongrRight fun p ↦
        have hp_prime : p.1.IsPrime :=
          Ideal.isPrime_of_mem_normalizedFactors hI (Multiset.mem_toFinset.mp p.2)
        have hp_ne : p.1 ≠ ⊥ :=
          (UniqueFactorizationMonoid.prime_of_normalized_factor p.1
            (Multiset.mem_toFinset.mp p.2)).ne_zero
        have : p.1.IsMaximal := hp_prime.isMaximal hp_ne
        ((IsLocalization.AtPrime.equivQuotMaximalIdealPow p.1 (Localization.AtPrime p.1)
          (Multiset.count p.1 (UniqueFactorizationMonoid.normalizedFactors I))).toRingEquiv).trans
          (Ideal.quotEquivOfEq (by
            rw [Localization.AtPrime.map_eq_maximalIdeal (I := p.1)]))))

theorem quotientUnitPreimageEquivPiPow_def {A : Type*} [CommRing A] [IsDedekindDomain A]
    {I : Ideal A} (hI : I ≠ ⊥) :
    quotientUnitPreimageEquivPiPow hI =
      (quotientUnitPreimageEquiv I).symm.trans
        ((IsDedekindDomain.quotientEquivPiOfFinsetProdEq I id
            (fun p ↦ Multiset.count p (UniqueFactorizationMonoid.normalizedFactors I))
            (fun p hp ↦ UniqueFactorizationMonoid.prime_of_normalized_factor p
              (Multiset.mem_toFinset.mp hp))
            (fun _ _ _ _ h ↦ h) (prod_normalizedFactors_pow_eq hI)).trans
          (RingEquiv.piCongrRight fun p ↦
            have hp_prime : p.1.IsPrime :=
              Ideal.isPrime_of_mem_normalizedFactors hI (Multiset.mem_toFinset.mp p.2)
            have hp_ne : p.1 ≠ ⊥ :=
              (UniqueFactorizationMonoid.prime_of_normalized_factor p.1
                (Multiset.mem_toFinset.mp p.2)).ne_zero
            have : p.1.IsMaximal := hp_prime.isMaximal hp_ne
            ((IsLocalization.AtPrime.equivQuotMaximalIdealPow p.1 (Localization.AtPrime p.1)
              (Multiset.count p.1
                (UniqueFactorizationMonoid.normalizedFactors I))).toRingEquiv).trans
              (Ideal.quotEquivOfEq (by
                rw [Localization.AtPrime.map_eq_maximalIdeal (I := p.1)])))) :=
  rfl

@[simp, grind =]
theorem quotientUnitPreimageEquivPiPow_mk {A : Type*} [CommRing A] [IsDedekindDomain A]
    {I : Ideal A} (hI : I ≠ ⊥) (α : Localization (unitPreimageSubmonoid I))
    (p : (UniqueFactorizationMonoid.normalizedFactors I).toFinset) :
    quotientUnitPreimageEquivPiPow hI (Ideal.Quotient.mk _ α) p =
      Ideal.Quotient.mk _
        (@Ideal.unitPreimageToAtPrime A _ I p.1
          (Ideal.isPrime_of_mem_normalizedFactors hI (Multiset.mem_toFinset.mp p.2))
          (Ideal.le_of_mem_normalizedFactors hI (Multiset.mem_toFinset.mp p.2)) α) := by
  have hp_prime : p.1.IsPrime :=
    Ideal.isPrime_of_mem_normalizedFactors hI (Multiset.mem_toFinset.mp p.2)
  have hp_le : I ≤ p.1 := Ideal.le_of_mem_normalizedFactors hI (Multiset.mem_toFinset.mp p.2)
  let lhsHom : Localization (unitPreimageSubmonoid I) →+*
      (Localization.AtPrime p.1 ⧸
        Ideal.map (algebraMap A (Localization.AtPrime p.1)) p.1 ^
          Multiset.count p.1 (UniqueFactorizationMonoid.normalizedFactors I)) :=
    (Pi.evalRingHom _ p).comp
      ((quotientUnitPreimageEquivPiPow hI).toRingHom.comp (Ideal.Quotient.mk _))
  let rhsHom : Localization (unitPreimageSubmonoid I) →+*
      (Localization.AtPrime p.1 ⧸
        Ideal.map (algebraMap A (Localization.AtPrime p.1)) p.1 ^
          Multiset.count p.1 (UniqueFactorizationMonoid.normalizedFactors I)) :=
    (Ideal.Quotient.mk _).comp (@Ideal.unitPreimageToAtPrime A _ I p.1 hp_prime hp_le)
  change lhsHom α = rhsHom α
  refine congrFun (congrArg DFunLike.coe ?_) α
  apply IsLocalization.ringHom_ext (unitPreimageSubmonoid I)
  ext a
  dsimp only [lhsHom, rhsHom, RingHom.comp_apply, Pi.evalRingHom_apply, RingEquiv.toRingHom_eq_coe,
    RingHom.coe_coe]
  rw [quotientUnitPreimageEquivPiPow_def]
  dsimp only [RingEquiv.trans_apply, RingEquiv.piCongrRight_apply]
  rw [quotientUnitPreimageEquiv_symm_mk]
  rw [unitPreimageToAtPrime_algebraMap]
  rfl

/-- Inverse evaluation of `Ideal.quotientUnitPreimageEquivPiPow` on the componentwise image of
`α : Localization (unitPreimageSubmonoid I)`. -/
theorem quotientUnitPreimageEquivPiPow_symm_mk {A : Type*} [CommRing A] [IsDedekindDomain A]
    {I : Ideal A} (hI : I ≠ ⊥) (α : Localization (unitPreimageSubmonoid I)) :
    (quotientUnitPreimageEquivPiPow hI).symm
        (fun p : (UniqueFactorizationMonoid.normalizedFactors I).toFinset ↦
          Ideal.Quotient.mk _
            (@Ideal.unitPreimageToAtPrime A _ I p.1
              (Ideal.isPrime_of_mem_normalizedFactors hI (Multiset.mem_toFinset.mp p.2))
              (Ideal.le_of_mem_normalizedFactors hI (Multiset.mem_toFinset.mp p.2)) α)) =
      Ideal.Quotient.mk _ α := by
  have h :
      (fun p : (UniqueFactorizationMonoid.normalizedFactors I).toFinset ↦
          Ideal.Quotient.mk _
            (@Ideal.unitPreimageToAtPrime A _ I p.1
              (Ideal.isPrime_of_mem_normalizedFactors hI (Multiset.mem_toFinset.mp p.2))
              (Ideal.le_of_mem_normalizedFactors hI (Multiset.mem_toFinset.mp p.2)) α)) =
        quotientUnitPreimageEquivPiPow hI (Ideal.Quotient.mk _ α) := by
    ext p
    exact (quotientUnitPreimageEquivPiPow_mk hI α p).symm
  rw [h]
  exact (quotientUnitPreimageEquivPiPow hI).symm_apply_apply _

/-- Multiplicative unit-group isomorphism `(A_I ⧸ I A_I)ˣ ≃* ∏ p, (A_p ⧸ p^{e_p} A_p)ˣ` induced by
`Ideal.quotientUnitPreimageEquivPiPow`. -/
noncomputable def unitsQuotientUnitPreimageEquivPiPow {A : Type*} [CommRing A] [IsDedekindDomain A]
    {I : Ideal A} (hI : I ≠ ⊥) :
    (Localization (unitPreimageSubmonoid I) ⧸
        Ideal.map (algebraMap A (Localization (unitPreimageSubmonoid I))) I)ˣ ≃*
      ∀ p : (UniqueFactorizationMonoid.normalizedFactors I).toFinset,
        (@Localization.AtPrime A _ p.1
            (Ideal.isPrime_of_mem_normalizedFactors hI (Multiset.mem_toFinset.mp p.2)) ⧸
          Ideal.map
              (algebraMap A
                (@Localization.AtPrime A _ p.1
                  (Ideal.isPrime_of_mem_normalizedFactors hI (Multiset.mem_toFinset.mp p.2))))
              p.1 ^
            Multiset.count p.1 (UniqueFactorizationMonoid.normalizedFactors I))ˣ :=
  (Units.mapEquiv (quotientUnitPreimageEquivPiPow hI).toMulEquiv).trans MulEquiv.piUnits

theorem unitsQuotientUnitPreimageEquivPiPow_def {A : Type*} [CommRing A] [IsDedekindDomain A]
    {I : Ideal A} (hI : I ≠ ⊥) :
    unitsQuotientUnitPreimageEquivPiPow hI =
      (Units.mapEquiv (quotientUnitPreimageEquivPiPow hI).toMulEquiv).trans MulEquiv.piUnits :=
  rfl

@[simp, grind =]
theorem unitsQuotientUnitPreimageEquivPiPow_val {A : Type*} [CommRing A] [IsDedekindDomain A]
    {I : Ideal A} (hI : I ≠ ⊥)
    (u : (Localization (unitPreimageSubmonoid I) ⧸
      Ideal.map (algebraMap A (Localization (unitPreimageSubmonoid I))) I)ˣ)
    (p : (UniqueFactorizationMonoid.normalizedFactors I).toFinset) :
    ((unitsQuotientUnitPreimageEquivPiPow hI u p : _) :
      @Localization.AtPrime A _ p.1
          (Ideal.isPrime_of_mem_normalizedFactors hI (Multiset.mem_toFinset.mp p.2)) ⧸
        Ideal.map
            (algebraMap A
              (@Localization.AtPrime A _ p.1
                (Ideal.isPrime_of_mem_normalizedFactors hI (Multiset.mem_toFinset.mp p.2))))
            p.1 ^
          Multiset.count p.1 (UniqueFactorizationMonoid.normalizedFactors I)) =
      quotientUnitPreimageEquivPiPow hI (u : _) p :=
  rfl

@[simp, grind =]
theorem unitsQuotientUnitPreimageEquivPiPow_symm_val {A : Type*} [CommRing A] [IsDedekindDomain A]
    {I : Ideal A} (hI : I ≠ ⊥)
    (u : ∀ p : (UniqueFactorizationMonoid.normalizedFactors I).toFinset,
      (@Localization.AtPrime A _ p.1
          (Ideal.isPrime_of_mem_normalizedFactors hI (Multiset.mem_toFinset.mp p.2)) ⧸
        Ideal.map
            (algebraMap A
              (@Localization.AtPrime A _ p.1
                (Ideal.isPrime_of_mem_normalizedFactors hI (Multiset.mem_toFinset.mp p.2))))
            p.1 ^
          Multiset.count p.1 (UniqueFactorizationMonoid.normalizedFactors I))ˣ) :
    (((unitsQuotientUnitPreimageEquivPiPow hI).symm u : _) :
      Localization (unitPreimageSubmonoid I) ⧸
        Ideal.map (algebraMap A (Localization (unitPreimageSubmonoid I))) I) =
      (quotientUnitPreimageEquivPiPow hI).symm (fun p ↦ (u p : _)) :=
  rfl

/-- Quotient projection `(A_p ⧸ p^{e_p} A_p) →+* (A_p ⧸ p A_p)` for a prime factor `p` of a
nonzero ideal `I` in a Dedekind domain (`0 < Multiset.count p (normalizedFactors I)`). -/
noncomputable def quotientAtPrimePowToModPrime {A : Type*} [CommRing A] [IsDedekindDomain A]
    {I : Ideal A} (hI : I ≠ ⊥)
    (p : (UniqueFactorizationMonoid.normalizedFactors I).toFinset) :
    (@Localization.AtPrime A _ p.1
        (Ideal.isPrime_of_mem_normalizedFactors hI (Multiset.mem_toFinset.mp p.2)) ⧸
      Ideal.map
          (algebraMap A
            (@Localization.AtPrime A _ p.1
              (Ideal.isPrime_of_mem_normalizedFactors hI (Multiset.mem_toFinset.mp p.2))))
          p.1 ^
        Multiset.count p.1 (UniqueFactorizationMonoid.normalizedFactors I)) →+*
      (@Localization.AtPrime A _ p.1
          (Ideal.isPrime_of_mem_normalizedFactors hI (Multiset.mem_toFinset.mp p.2)) ⧸
        Ideal.map
          (algebraMap A
            (@Localization.AtPrime A _ p.1
              (Ideal.isPrime_of_mem_normalizedFactors hI (Multiset.mem_toFinset.mp p.2))))
          p.1) :=
  Ideal.Quotient.factor
    (Ideal.pow_le_self (Multiset.count_pos.mpr (Multiset.mem_toFinset.mp p.2)).ne')

theorem quotientAtPrimePowToModPrime_def {A : Type*} [CommRing A] [IsDedekindDomain A]
    {I : Ideal A} (hI : I ≠ ⊥)
    (p : (UniqueFactorizationMonoid.normalizedFactors I).toFinset) :
    quotientAtPrimePowToModPrime hI p =
      Ideal.Quotient.factor
        (Ideal.pow_le_self (Multiset.count_pos.mpr (Multiset.mem_toFinset.mp p.2)).ne') :=
  rfl

@[simp, grind =]
theorem quotientAtPrimePowToModPrime_mk {A : Type*} [CommRing A] [IsDedekindDomain A]
    {I : Ideal A} (hI : I ≠ ⊥)
    (p : (UniqueFactorizationMonoid.normalizedFactors I).toFinset)
    (x : @Localization.AtPrime A _ p.1
      (Ideal.isPrime_of_mem_normalizedFactors hI (Multiset.mem_toFinset.mp p.2))) :
    quotientAtPrimePowToModPrime hI p (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ x :=
  rfl

/-- **CRT comparison homomorphism**: the composite ring homomorphism
`A_I ⧸ I A_I →+* ∏ p, A_p ⧸ p A_p` factoring through `Ideal.quotientUnitPreimageEquivPiPow`
followed by `Ideal.quotientAtPrimePowToModPrime` on each prime factor `p` of `I`. -/
noncomputable def quotientUnitPreimageToPiModAtPrime {A : Type*} [CommRing A] [IsDedekindDomain A]
    {I : Ideal A} (hI : I ≠ ⊥) :
    (Localization (unitPreimageSubmonoid I) ⧸
        Ideal.map (algebraMap A (Localization (unitPreimageSubmonoid I))) I) →+*
      ∀ p : (UniqueFactorizationMonoid.normalizedFactors I).toFinset,
        @Localization.AtPrime A _ p.1
            (Ideal.isPrime_of_mem_normalizedFactors hI (Multiset.mem_toFinset.mp p.2)) ⧸
          Ideal.map
            (algebraMap A
              (@Localization.AtPrime A _ p.1
                (Ideal.isPrime_of_mem_normalizedFactors hI (Multiset.mem_toFinset.mp p.2))))
            p.1 :=
  RingHom.pi fun p ↦
    (quotientAtPrimePowToModPrime hI p).comp
      ((Pi.evalRingHom _ p).comp (quotientUnitPreimageEquivPiPow hI).toRingHom)

theorem quotientUnitPreimageToPiModAtPrime_def {A : Type*} [CommRing A] [IsDedekindDomain A]
    {I : Ideal A} (hI : I ≠ ⊥) :
    quotientUnitPreimageToPiModAtPrime hI =
      RingHom.pi fun p ↦
        (quotientAtPrimePowToModPrime hI p).comp
          ((Pi.evalRingHom _ p).comp (quotientUnitPreimageEquivPiPow hI).toRingHom) :=
  rfl

@[simp, grind =]
theorem quotientUnitPreimageToPiModAtPrime_mk {A : Type*} [CommRing A] [IsDedekindDomain A]
    {I : Ideal A} (hI : I ≠ ⊥) (α : Localization (unitPreimageSubmonoid I))
    (p : (UniqueFactorizationMonoid.normalizedFactors I).toFinset) :
    quotientUnitPreimageToPiModAtPrime hI (Ideal.Quotient.mk _ α) p =
      Ideal.Quotient.mk _
        (@Ideal.unitPreimageToAtPrime A _ I p.1
          (Ideal.isPrime_of_mem_normalizedFactors hI (Multiset.mem_toFinset.mp p.2))
          (Ideal.le_of_mem_normalizedFactors hI (Multiset.mem_toFinset.mp p.2)) α) := by
  rw [quotientUnitPreimageToPiModAtPrime_def, RingHom.pi_apply, RingHom.comp_apply,
    RingHom.comp_apply, Pi.evalRingHom_apply]
  change quotientAtPrimePowToModPrime hI p
    (quotientUnitPreimageEquivPiPow hI (Ideal.Quotient.mk _ α) p) = _
  rw [quotientUnitPreimageEquivPiPow_mk, quotientAtPrimePowToModPrime_mk]

/-- **Prime-ideal dominance over general ideals**: for any prime ideal `p` containing an ideal `I`,
reducing a subset `D ⊂ A_I` modulo `p A_p` yields at most as many distinct classes as reducing `D`
modulo `I A_I`. -/
theorem ncard_image_mod_atPrime_le_mod_ideal {A : Type*} [CommRing A] {I p : Ideal A}
    [p.IsPrime] (hp : I ≤ p) (D : Set (Localization (unitPreimageSubmonoid I)))
    (hfin : ((Ideal.Quotient.mk
      (Ideal.map (algebraMap A (Localization (unitPreimageSubmonoid I))) I)) '' D).Finite) :
    ((fun α ↦ Ideal.Quotient.mk (Ideal.map (algebraMap A (Localization.AtPrime p)) p)
        (unitPreimageToAtPrime hp α)) '' D).Finite ∧
      ((fun α ↦ Ideal.Quotient.mk (Ideal.map (algebraMap A (Localization.AtPrime p)) p)
        (unitPreimageToAtPrime hp α)) '' D).ncard ≤
      ((Ideal.Quotient.mk (Ideal.map (algebraMap A (Localization (unitPreimageSubmonoid I))) I)) ''
        D).ncard := by
  have himg : (fun α ↦ Ideal.Quotient.mk (Ideal.map (algebraMap A (Localization.AtPrime p)) p)
      (unitPreimageToAtPrime hp α)) '' D =
      (Ideal.quotientUnitPreimageToAtPrime hp) ''
        ((Ideal.Quotient.mk
          (Ideal.map (algebraMap A (Localization (unitPreimageSubmonoid I))) I)) '' D) := by
    rw [← Set.image_comp]
    rfl
  rw [himg]
  exact ⟨hfin.image _, Set.ncard_image_le hfin⟩

end Ideal

end IdealRemarks

section DistanceBounds

namespace Set

open EuclideanGeometry MvPolynomial Module

private lemma isUnit_of_sub_mem_jacobson {R : Type*} [CommRing R] {J : Ideal R}
    (hJ : J ≤ Ring.jacobson R) {x y : R} (hy : IsUnit y) (hxy : x - y ∈ J) : IsUnit x := by
  have hxj : x - y ∈ Ring.jacobson R := hJ hxy
  rw [Ring.mem_jacobson_iff] at hxj
  obtain ⟨u, hu⟩ := hy.exists_right_inv
  have h1 : (x - y) * u + 1 = x * u := by
    rw [sub_mul, hu, sub_add_cancel]
  have hxu : IsUnit (x * u) := h1 ▸ hxj u
  exact isUnit_of_mul_isUnit_left hxu

private lemma prod_mem_of_exists_mem {R ι : Type*} [CommRing R] (J : Ideal R)
    {t : Finset ι} (f : ι → R) {i : ι} (hi : i ∈ t) (hfi : f i ∈ J) :
    (∏ j ∈ t, f j) ∈ J := by
  classical
  rw [← Finset.mul_prod_erase t f hi]
  exact J.mul_mem_right _ hfi

private lemma choose_bound_mono {d k s : ℕ} (hks : k ≤ s) :
    (d + k).choose k + (d + k - 1).choose (k - 1) ≤
      (d + s).choose s + (d + s - 1).choose (s - 1) := by
  have h1 : (d + k).choose k ≤ (d + s).choose s := by
    rw [Nat.add_comm d k, Nat.choose_symm_add, Nat.add_comm d s, Nat.choose_symm_add]
    exact Nat.choose_le_choose _ (by omega)
  have h2 : (d + k - 1).choose (k - 1) ≤ (d + s - 1).choose (s - 1) := by
    by_cases hk : k = 0
    · simp only [hk, Nat.zero_sub, Nat.choose_zero_right]
      by_cases hs : s = 0
      · simp [hs]
      · exact Nat.choose_pos (by omega)
    · rw [Nat.add_sub_assoc (Nat.pos_of_ne_zero hk), Nat.add_comm d, Nat.choose_symm_add,
        Nat.add_sub_assoc (by omega : 0 < s), Nat.add_comm d, Nat.choose_symm_add]
      exact Nat.choose_le_choose _ (by omega)
  exact Nat.add_le_add h1 h2

private lemma card_le_of_finset_sqDistances_mod_jacobson
    {d : ℕ} {F : Finset (EuclideanSpace ℝ (Fin d))} {K : Type*} [Field K] [NumberField K]
    (ι : K →+* ℂ) {S : Submonoid (𝓞 K)} (hS : S ≤ nonZeroDivisors (𝓞 K))
    (J : Ideal (Localization S)) (hJ : J ≤ Ring.jacobson (Localization S))
    {s : ℕ} (a : Fin s → Localization S)
    (hDF : ∀ r ∈ (F : Set (EuclideanSpace ℝ (Fin d))).sqDistances,
      ∃ α : Localization S, ι (Localization.toFractionRing hS α) = (r : ℂ))
    (ha_inj : Function.Injective fun i : Fin s ↦ Ideal.Quotient.mk J (a i))
    (ha_unit : ∀ i : Fin s, IsUnit (a i))
    (hmod : ∀ (r : ℝ) (α : Localization S),
      r ∈ (F : Set (EuclideanSpace ℝ (Fin d))).sqDistances →
      ι (Localization.toFractionRing hS α) = (r : ℂ) →
      ∃ i : Fin s, Ideal.Quotient.mk J α = Ideal.Quotient.mk J (a i)) :
    F.card ≤ (d + s).choose s + (d + s - 1).choose (s - 1) := by
  classical
  let emb : Localization S →+* ℂ := ι.comp (Localization.toFractionRing hS)
  let Q : Finset (Localization S ⧸ J) :=
    Finset.image (fun i : Fin s ↦ Ideal.Quotient.mk J (a i)) Finset.univ
  have hQ_card : Q.card = s := by
    simpa [Q] using Finset.card_image_of_injective Finset.univ ha_inj
  let realized : (Localization S ⧸ J) → Prop := fun q ↦
    ∃ r ∈ (F : Set (EuclideanSpace ℝ (Fin d))).sqDistances,
      ∃ α : Localization S, emb α = (r : ℂ) ∧ Ideal.Quotient.mk J α = q
  let T : Finset (Localization S ⧸ J) := Q.filter realized
  let rReal : (Localization S ⧸ J) → ℝ := fun q ↦
    if h : realized q then h.choose else 0
  let αRep : (Localization S ⧸ J) → Localization S := fun q ↦
    if h : realized q then h.choose_spec.2.choose else 1
  have hα_emb : ∀ q ∈ T, emb (αRep q) = (rReal q : ℂ) := by
    intro q hq
    have hrq : realized q := (Finset.mem_filter.mp hq).2
    simpa [rReal, αRep, hrq] using hrq.choose_spec.2.choose_spec.1
  have hα_mod : ∀ q ∈ T, Ideal.Quotient.mk J (αRep q) = q := by
    intro q hq
    have hrq : realized q := (Finset.mem_filter.mp hq).2
    simpa [αRep, hrq] using hrq.choose_spec.2.choose_spec.2
  have hα_unit : ∀ q ∈ T, IsUnit (αRep q) := by
    intro q hq
    obtain ⟨i, _, hiq⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hq).1
    have hsub : αRep q - a i ∈ J := Ideal.Quotient.eq.mp ((hα_mod q hq).trans hiq.symm)
    exact isUnit_of_sub_mem_jacobson hJ (ha_unit i) hsub
  let f : F → distancePolySpace ℝ d T.card := fun x ↦
    ⟨∏ q ∈ T, (∑ k : Fin d, (X k - C (x.1 k)) ^ 2 - C (rReal q)),
      prod_sqDiff_sub_C_mem_distancePolySpace d (fun k ↦ x.1 k) rReal T⟩
  have heval_xy : ∀ x y : F, eval (fun k ↦ y.1 k) (f x).1 =
      ∏ q ∈ T, (‖y.1 - x.1‖ ^ 2 - rReal q) := fun x y ↦ by
    simp only [f, map_prod, map_sub, eval_C]
    refine Finset.prod_congr rfl fun q _ ↦ ?_
    have hevs := eval_sqDiff_of_euclideanSpace ℝ (RingHom.id ℝ) x.1 y.1
    simp only [RingHom.id_apply] at hevs
    rw [hevs]
  have hli : LinearIndependent ℝ f := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hpoly : ∑ x : F, c x • (f x).1 = 0 := by
      simpa using congrArg Subtype.val hc
    let instMod : Module (Localization S) ℂ := emb.toModule
    let N : Submodule (Localization S) ℂ :=
      Submodule.span (Localization S) (Set.range fun x : F ↦ (c x : ℂ))
    have hN_fg : N.FG := ⟨Finset.univ.image fun x : F ↦ (c x : ℂ), by
      ext z; simp [N]⟩
    have hJN : N ≤ J • N := by
      rw [Submodule.span_le]
      rintro _ ⟨y, rfl⟩
      have hev_split : (c y : ℂ) * (eval (fun k ↦ y.1 k) (f y).1 : ℂ) =
          - ∑ x ∈ Finset.univ.erase y, (c x : ℂ) * (eval (fun k ↦ y.1 k) (f x).1 : ℂ) := by
        have hsum_y : (c y : ℂ) * (eval (fun k ↦ y.1 k) (f y).1 : ℂ) +
              ∑ x ∈ Finset.univ.erase y, (c x : ℂ) * (eval (fun k ↦ y.1 k) (f x).1 : ℂ) =
            ∑ x : F, (c x : ℂ) * (eval (fun k ↦ y.1 k) (f x).1 : ℂ) :=
          Finset.add_sum_erase Finset.univ
            (fun x : F ↦ (c x : ℂ) * (eval (fun k ↦ y.1 k) (f x).1 : ℂ)) (Finset.mem_univ y)
        have hzero : ∑ x : F, (c x : ℂ) * (eval (fun k ↦ y.1 k) (f x).1 : ℂ) = 0 := by
          have := congrArg (fun p ↦ ((eval (fun k ↦ y.1 k) p : ℝ) : ℂ)) hpoly
          simpa [smul_eq_C_mul] using this
        linear_combination hzero - hsum_y.symm
      let u : Localization S := ∏ q ∈ T, (-αRep q)
      have hu : IsUnit u := by
        dsimp only [u]
        refine Finset.prod_induction _ IsUnit (fun _ _ ha hb ↦ ha.mul hb) isUnit_one fun q hq ↦ ?_
        exact (hα_unit q hq).neg
      have hev_yy : (eval (fun k ↦ y.1 k) (f y).1 : ℂ) = emb u := by
        rw [heval_xy, sub_self, norm_zero, zero_pow two_ne_zero]
        simp only [zero_sub, Complex.ofReal_prod, Complex.ofReal_neg, u, map_prod, map_neg]
        refine Finset.prod_congr rfl fun q hq ↦ ?_
        rw [hα_emb q hq]
      have hxy_in : ∀ x ∈ Finset.univ.erase y,
          (c x : ℂ) * (eval (fun k ↦ y.1 k) (f x).1 : ℂ) ∈ J • N := by
        intro x hx
        have hxy : x ≠ y := (Finset.mem_erase.mp hx).1
        have hmem_sq : ‖y.1 - x.1‖ ^ 2 ∈ (F : Set (EuclideanSpace ℝ (Fin d))).sqDistances :=
          ⟨y.1, y.2, x.1, x.2, fun h ↦ hxy (Subtype.ext h.symm), dist_eq_norm y.1 x.1 ▸ rfl⟩
        obtain ⟨β, hβ⟩ := hDF _ hmem_sq
        obtain ⟨i, hi_mod⟩ := hmod _ β hmem_sq hβ
        let q0 := Ideal.Quotient.mk J (a i)
        have hq0T : q0 ∈ T := Finset.mem_filter.mpr
          ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i), _, hmem_sq, β, hβ, hi_mod⟩
        let p_xy : Localization S := ∏ q ∈ T, (β - αRep q)
        have hp_mem : p_xy ∈ J := by
          refine prod_mem_of_exists_mem J (fun q ↦ β - αRep q) hq0T ?_
          exact Ideal.Quotient.eq.mp (hi_mod.trans (hα_mod q0 hq0T).symm)
        have hev_yx : (eval (fun k ↦ y.1 k) (f x).1 : ℂ) = emb p_xy := by
          rw [heval_xy, Complex.ofReal_prod]
          simp only [p_xy, map_prod, map_sub]
          refine Finset.prod_congr rfl fun q hq ↦ ?_
          have hβ' : emb β = ((‖y.1 - x.1‖ ^ 2 : ℝ) : ℂ) := hβ
          rw [Complex.ofReal_sub, hβ', hα_emb q hq, Complex.ofReal_pow]
        rw [hev_yx, mul_comm, ← RingHom.toModule_smul emb]
        exact Submodule.smul_mem_smul hp_mem (Submodule.subset_span ⟨x, rfl⟩)
      have hsum_mem : - ∑ x ∈ Finset.univ.erase y, (c x : ℂ) * (eval (fun k ↦ y.1 k) (f x).1 : ℂ) ∈
          J • N :=
        Submodule.neg_mem _ (Submodule.sum_mem _ hxy_in)
      rw [← hev_split, hev_yy, mul_comm, ← RingHom.toModule_smul emb] at hsum_mem
      obtain ⟨u_inv, hu_inv⟩ := hu.exists_left_inv
      have hcy : (c y : ℂ) ∈ J • N := by
        have hsm := Submodule.smul_mem (J • N) u_inv hsum_mem
        rwa [smul_smul, hu_inv, one_smul] at hsm
      exact hcy
    have hbot : N = ⊥ := Submodule.eq_bot_of_le_smul_of_forall_isMaximal J N hN_fg
      (fun m hm ↦ hJ.trans (by
        rw [← Ideal.jacobson_bot, Ideal.jacobson]
        exact sInf_le ⟨bot_le, hm⟩))
      hJN
    intro y
    have hy_mem : (c y : ℂ) ∈ (⊥ : Submodule (Localization S) ℂ) :=
      hbot ▸ Submodule.subset_span ⟨y, rfl⟩
    rw [Submodule.mem_bot, Complex.ofReal_eq_zero] at hy_mem
    exact hy_mem
  have hpos_fin : 0 < finrank ℝ (distancePolySpace ℝ d T.card) := by
    rw [finrank_distancePolySpace ℝ d T.card]
    split_ifs
    · exact Nat.one_pos
    · exact Nat.add_pos_left (Nat.choose_pos (Nat.le_add_left _ _)) _
  have : Module.Finite ℝ (distancePolySpace ℝ d T.card) := Module.finite_of_finrank_pos hpos_fin
  have hle_fin : F.card ≤ finrank ℝ (distancePolySpace ℝ d T.card) := by
    simpa [Fintype.card_coe] using hli.fintype_card_le_finrank
  exact (hle_fin.trans (finrank_distancePolySpace_le ℝ d T.card)).trans
    (choose_bound_mono (hQ_card ▸ Finset.card_filter_le Q realized))

private lemma ncard_le_of_sqDistances_mod_jacobson_inner
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {X : Set E} {K : Type*} [Field K] [NumberField K]
    (ι : K →+* ℂ) {S : Submonoid (𝓞 K)} (hS : S ≤ nonZeroDivisors (𝓞 K))
    (J : Ideal (Localization S)) (hJ : J ≤ Ring.jacobson (Localization S))
    {s : ℕ} (a : Fin s → Localization S)
    (hDX : ∀ r ∈ X.sqDistances,
      ∃ α : Localization S, ι (Localization.toFractionRing hS α) = (r : ℂ))
    (ha_inj : Function.Injective fun i : Fin s ↦ Ideal.Quotient.mk J (a i))
    (ha_unit : ∀ i : Fin s, IsUnit (a i))
    (hmod : ∀ (r : ℝ) (α : Localization S),
      r ∈ X.sqDistances → ι (Localization.toFractionRing hS α) = (r : ℂ) →
      ∃ i : Fin s, Ideal.Quotient.mk J α = Ideal.Quotient.mk J (a i)) :
    X.Finite ∧
      X.ncard ≤ (finrank ℝ E + s).choose s + (finrank ℝ E + s - 1).choose (s - 1) := by
  classical
  let e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E)) := (stdOrthonormalBasis ℝ E).repr
  have hfinset_bound : ∀ F : Finset E, (F : Set E) ⊆ X →
      F.card ≤ (finrank ℝ E + s).choose s + (finrank ℝ E + s - 1).choose (s - 1) := by
    intro F hFX
    rw [← Finset.card_image_of_injective F e.injective]
    let Fe : Finset (EuclideanSpace ℝ (Fin (finrank ℝ E))) := F.image e
    have hsq_sub : (Fe : Set (EuclideanSpace ℝ (Fin (finrank ℝ E)))).sqDistances ⊆
        X.sqDistances := by
      dsimp only [Fe]
      rw [Finset.coe_image, Set.sqDistances_image_isometry e.isometry]
      exact Set.sqDistances_mono hFX
    exact card_le_of_finset_sqDistances_mod_jacobson ι hS J hJ a
      (fun r hr ↦ hDX r (hsq_sub hr)) ha_inj ha_unit (fun r α hr ↦ hmod r α (hsq_sub hr))
  have hXfin : X.Finite := by
    by_contra hinf
    set B : ℕ := (finrank ℝ E + s).choose s + (finrank ℝ E + s - 1).choose (s - 1)
    obtain ⟨F, hFX, hFcard⟩ := Set.Infinite.exists_subset_card_eq hinf (B + 1)
    have hle := hfinset_bound F hFX
    omega
  refine ⟨hXfin, ?_⟩
  rw [Set.ncard_eq_toFinset_card X hXfin]
  exact hfinset_bound hXfin.toFinset (by simp [Set.Finite.coe_toFinset])

/-- **Nozaki's mod-$\mathfrak{p}$ bound**, general real inner product space form: if $X \subset E$
has $D(X) \subset (\mathcal{O}_K)_{\mathfrak{p}}$ and every squared distance in $D(X)$ is
congruent modulo $\mathfrak{p} (\mathcal{O}_K)_{\mathfrak{p}}$ to one of
$a_1, \dots, a_s \in (\mathcal{O}_K)_{\mathfrak{p}}^\times$, then $X$ is finite and
$|X| \le \binom{d + s}{s} + \binom{d + s - 1}{s - 1}$ with $d = \dim_{\mathbb{R}} E$. -/
theorem ncard_le_of_sqDistances_mod_atPrime_inner
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {X : Set E} {K : Type*} [Field K] [NumberField K] (ι : K →+* ℂ)
    (p : Ideal (𝓞 K)) [p.IsPrime] {s : ℕ} (a : Fin s → Localization.AtPrime p)
    (hDX : ∀ r ∈ X.sqDistances,
      ∃ α : Localization.AtPrime p,
        ι (Localization.toFractionRing p.primeCompl_le_nonZeroDivisors α) = (r : ℂ))
    (ha_inj : Function.Injective fun i : Fin s ↦
      Ideal.Quotient.mk (Ideal.map (algebraMap (𝓞 K) (Localization.AtPrime p)) p) (a i))
    (ha_ne : ∀ i : Fin s, a i ∉ Ideal.map (algebraMap (𝓞 K) (Localization.AtPrime p)) p)
    (hmod : ∀ (r : ℝ) (α : Localization.AtPrime p), r ∈ X.sqDistances →
      ι (Localization.toFractionRing p.primeCompl_le_nonZeroDivisors α) = (r : ℂ) →
      ∃ i : Fin s,
        Ideal.Quotient.mk (Ideal.map (algebraMap (𝓞 K) (Localization.AtPrime p)) p) α =
          Ideal.Quotient.mk (Ideal.map (algebraMap (𝓞 K) (Localization.AtPrime p)) p) (a i)) :
    X.Finite ∧ X.ncard ≤ (Module.finrank ℝ E + s).choose s +
      (Module.finrank ℝ E + s - 1).choose (s - 1) := by
  let m : Ideal (Localization.AtPrime p) :=
    Ideal.map (algebraMap (𝓞 K) (Localization.AtPrime p)) p
  have hm_eq : m = IsLocalRing.maximalIdeal (Localization.AtPrime p) :=
    Localization.AtPrime.map_eq_maximalIdeal
  have hm_jac : m ≤ Ring.jacobson (Localization.AtPrime p) := by
    rw [← Ideal.jacobson_bot, Ideal.jacobson]
    refine le_sInf fun q hq ↦ ?_
    rw [hm_eq, IsLocalRing.eq_maximalIdeal hq.2]
  have ha_unit : ∀ i : Fin s, IsUnit (a i) := fun i ↦ by
    have hai : a i ∉ IsLocalRing.maximalIdeal (Localization.AtPrime p) := hm_eq ▸ ha_ne i
    rwa [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not] at hai
  exact ncard_le_of_sqDistances_mod_jacobson_inner ι p.primeCompl_le_nonZeroDivisors m hm_jac a
    hDX ha_inj ha_unit hmod

/-- **Nozaki's mod-$\mathfrak{p}$ bound** in `EuclideanSpace ℝ (Fin d)`. -/
theorem ncard_le_of_sqDistances_mod_atPrime
    {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))} {K : Type*} [Field K] [NumberField K]
    (ι : K →+* ℂ) (p : Ideal (𝓞 K)) [p.IsPrime] {s : ℕ} (a : Fin s → Localization.AtPrime p)
    (hDX : ∀ r ∈ X.sqDistances,
      ∃ α : Localization.AtPrime p,
        ι (Localization.toFractionRing p.primeCompl_le_nonZeroDivisors α) = (r : ℂ))
    (ha_inj : Function.Injective fun i : Fin s ↦
      Ideal.Quotient.mk (Ideal.map (algebraMap (𝓞 K) (Localization.AtPrime p)) p) (a i))
    (ha_ne : ∀ i : Fin s, a i ∉ Ideal.map (algebraMap (𝓞 K) (Localization.AtPrime p)) p)
    (hmod : ∀ (r : ℝ) (α : Localization.AtPrime p), r ∈ X.sqDistances →
      ι (Localization.toFractionRing p.primeCompl_le_nonZeroDivisors α) = (r : ℂ) →
      ∃ i : Fin s,
        Ideal.Quotient.mk (Ideal.map (algebraMap (𝓞 K) (Localization.AtPrime p)) p) α =
          Ideal.Quotient.mk (Ideal.map (algebraMap (𝓞 K) (Localization.AtPrime p)) p) (a i)) :
    X.Finite ∧ X.ncard ≤ (d + s).choose s + (d + s - 1).choose (s - 1) := by
  simpa [finrank_euclideanSpace_fin] using
    ncard_le_of_sqDistances_mod_atPrime_inner ι p a hDX ha_inj ha_ne hmod

/-- **Nozaki's general-ideal bound**, general real inner product space form: for any proper ideal
`I ≠ ⊤` of `𝓞 K`, if $D(X) \subset A_I$ and every squared distance in $D(X)$ is congruent modulo
$I A_I$ to one of $a_1, \dots, a_s \in A_I^\times$, then $X$ is finite and
$|X| \le \binom{d + s}{s} + \binom{d + s - 1}{s - 1}$ with $d = \dim_{\mathbb{R}} E$. -/
theorem ncard_le_of_sqDistances_mod_ideal_inner
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {X : Set E} {K : Type*} [Field K] [NumberField K] (ι : K →+* ℂ)
    (I : Ideal (𝓞 K)) (hI : I ≠ ⊤) {s : ℕ}
    (a : Fin s → Localization (Ideal.unitPreimageSubmonoid I))
    (hDX : ∀ r ∈ X.sqDistances,
      ∃ α : Localization (Ideal.unitPreimageSubmonoid I),
        ι (Localization.toFractionRing (Ideal.unitPreimageSubmonoid_le_nonZeroDivisors hI) α) =
          (r : ℂ))
    (ha_inj : Function.Injective fun i : Fin s ↦
      Ideal.Quotient.mk
        (Ideal.map (algebraMap (𝓞 K) (Localization (Ideal.unitPreimageSubmonoid I))) I) (a i))
    (ha_unit : ∀ i : Fin s, IsUnit (a i))
    (hmod : ∀ (r : ℝ) (α : Localization (Ideal.unitPreimageSubmonoid I)), r ∈ X.sqDistances →
      ι (Localization.toFractionRing (Ideal.unitPreimageSubmonoid_le_nonZeroDivisors hI) α) =
        (r : ℂ) →
      ∃ i : Fin s,
        Ideal.Quotient.mk
            (Ideal.map (algebraMap (𝓞 K) (Localization (Ideal.unitPreimageSubmonoid I))) I) α =
          Ideal.Quotient.mk
            (Ideal.map (algebraMap (𝓞 K) (Localization (Ideal.unitPreimageSubmonoid I))) I)
            (a i)) :
    X.Finite ∧ X.ncard ≤ (Module.finrank ℝ E + s).choose s +
      (Module.finrank ℝ E + s - 1).choose (s - 1) :=
  ncard_le_of_sqDistances_mod_jacobson_inner ι (Ideal.unitPreimageSubmonoid_le_nonZeroDivisors hI)
    (Ideal.map (algebraMap (𝓞 K) (Localization (Ideal.unitPreimageSubmonoid I))) I)
    (Ideal.ideal_map_unitPreimage_le_ringJacobson I) a hDX ha_inj ha_unit hmod

/-- **Nozaki's general-ideal bound** in `EuclideanSpace ℝ (Fin d)`. -/
theorem ncard_le_of_sqDistances_mod_ideal
    {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))} {K : Type*} [Field K] [NumberField K]
    (ι : K →+* ℂ) (I : Ideal (𝓞 K)) (hI : I ≠ ⊤) {s : ℕ}
    (a : Fin s → Localization (Ideal.unitPreimageSubmonoid I))
    (hDX : ∀ r ∈ X.sqDistances,
      ∃ α : Localization (Ideal.unitPreimageSubmonoid I),
        ι (Localization.toFractionRing (Ideal.unitPreimageSubmonoid_le_nonZeroDivisors hI) α) =
          (r : ℂ))
    (ha_inj : Function.Injective fun i : Fin s ↦
      Ideal.Quotient.mk
        (Ideal.map (algebraMap (𝓞 K) (Localization (Ideal.unitPreimageSubmonoid I))) I) (a i))
    (ha_unit : ∀ i : Fin s, IsUnit (a i))
    (hmod : ∀ (r : ℝ) (α : Localization (Ideal.unitPreimageSubmonoid I)), r ∈ X.sqDistances →
      ι (Localization.toFractionRing (Ideal.unitPreimageSubmonoid_le_nonZeroDivisors hI) α) =
        (r : ℂ) →
      ∃ i : Fin s,
        Ideal.Quotient.mk
            (Ideal.map (algebraMap (𝓞 K) (Localization (Ideal.unitPreimageSubmonoid I))) I) α =
          Ideal.Quotient.mk
            (Ideal.map (algebraMap (𝓞 K) (Localization (Ideal.unitPreimageSubmonoid I))) I)
            (a i)) :
    X.Finite ∧ X.ncard ≤ (d + s).choose s + (d + s - 1).choose (s - 1) := by
  simpa [finrank_euclideanSpace_fin] using
    ncard_le_of_sqDistances_mod_ideal_inner ι I hI a hDX ha_inj ha_unit hmod

/-- **Integral mod-$\mathfrak{p}$ corollary**, general real inner product space form: if
$D(X) \subset \mathcal{O}_K$ and every squared distance is congruent modulo a prime ideal
$\mathfrak{p} \subset \mathcal{O}_K$ to one of
$a_1, \dots, a_s \in \mathcal{O}_K \setminus \mathfrak{p}$, then $X$ is finite and
$|X| \le \binom{d + s}{s} + \binom{d + s - 1}{s - 1}$. -/
theorem ncard_le_of_sqDistances_mod_prime_inner
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {X : Set E} {K : Type*} [Field K] [NumberField K] (ι : K →+* ℂ)
    (p : Ideal (𝓞 K)) [p.IsPrime] {s : ℕ} (a : Fin s → 𝓞 K)
    (hDX : ∀ r ∈ X.sqDistances, ∃ α : 𝓞 K, ι (algebraMap (𝓞 K) K α) = (r : ℂ))
    (ha_inj : Function.Injective fun i : Fin s ↦ Ideal.Quotient.mk p (a i))
    (ha_ne : ∀ i : Fin s, a i ∉ p)
    (hmod : ∀ (r : ℝ) (α : 𝓞 K), r ∈ X.sqDistances → ι (algebraMap (𝓞 K) K α) = (r : ℂ) →
      ∃ i : Fin s, Ideal.Quotient.mk p α = Ideal.Quotient.mk p (a i)) :
    X.Finite ∧ X.ncard ≤ (Module.finrank ℝ E + s).choose s +
      (Module.finrank ℝ E + s - 1).choose (s - 1) := by
  let f : 𝓞 K →+* Localization.AtPrime p := algebraMap (𝓞 K) (Localization.AtPrime p)
  let m : Ideal (Localization.AtPrime p) := Ideal.map f p
  have hmem_m_iff : ∀ x : 𝓞 K, f x ∈ m ↔ x ∈ p := fun x ↦ by
    rw [show m = IsLocalRing.maximalIdeal (Localization.AtPrime p) from
      Localization.AtPrime.map_eq_maximalIdeal]
    exact IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime p) p x
  have ha_inj' : Function.Injective fun i : Fin s ↦ Ideal.Quotient.mk m (f (a i)) := by
    intro i j hij
    rw [Ideal.Quotient.eq, ← map_sub, hmem_m_iff, ← Ideal.Quotient.eq] at hij
    exact ha_inj hij
  have ha_ne' : ∀ i : Fin s, f (a i) ∉ m := fun i hi ↦ ha_ne i ((hmem_m_iff (a i)).mp hi)
  have hDX' : ∀ r ∈ X.sqDistances, ∃ α' : Localization.AtPrime p,
      ι (Localization.toFractionRing p.primeCompl_le_nonZeroDivisors α') = (r : ℂ) := by
    intro r hr
    obtain ⟨α, hα⟩ := hDX r hr
    refine ⟨f α, ?_⟩
    simpa [f, Localization.toFractionRing_algebraMap] using hα
  have hmod' : ∀ (r : ℝ) (α' : Localization.AtPrime p), r ∈ X.sqDistances →
      ι (Localization.toFractionRing p.primeCompl_le_nonZeroDivisors α') = (r : ℂ) →
      ∃ i : Fin s, Ideal.Quotient.mk m α' = Ideal.Quotient.mk m (f (a i)) := by
    intro r α' hr hα'
    obtain ⟨α, hα⟩ := hDX r hr
    have heq_emb : ι (Localization.toFractionRing p.primeCompl_le_nonZeroDivisors α') =
        ι (Localization.toFractionRing p.primeCompl_le_nonZeroDivisors (f α)) := by
      simpa [f, Localization.toFractionRing_algebraMap] using hα'.trans hα.symm
    have hα'_eq : α' = f α :=
      Localization.toFractionRing_injective p.primeCompl_le_nonZeroDivisors (ι.injective heq_emb)
    obtain ⟨i, hi⟩ := hmod r α hr hα
    refine ⟨i, ?_⟩
    rw [hα'_eq, Ideal.Quotient.eq, ← map_sub, hmem_m_iff, ← Ideal.Quotient.eq]
    exact hi
  exact ncard_le_of_sqDistances_mod_atPrime_inner ι p (fun i ↦ f (a i)) hDX' ha_inj' ha_ne' hmod'

/-- **Integral mod-$\mathfrak{p}$ corollary** in `EuclideanSpace ℝ (Fin d)`. -/
theorem ncard_le_of_sqDistances_mod_prime
    {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))} {K : Type*} [Field K] [NumberField K]
    (ι : K →+* ℂ) (p : Ideal (𝓞 K)) [p.IsPrime] {s : ℕ} (a : Fin s → 𝓞 K)
    (hDX : ∀ r ∈ X.sqDistances, ∃ α : 𝓞 K, ι (algebraMap (𝓞 K) K α) = (r : ℂ))
    (ha_inj : Function.Injective fun i : Fin s ↦ Ideal.Quotient.mk p (a i))
    (ha_ne : ∀ i : Fin s, a i ∉ p)
    (hmod : ∀ (r : ℝ) (α : 𝓞 K), r ∈ X.sqDistances → ι (algebraMap (𝓞 K) K α) = (r : ℂ) →
      ∃ i : Fin s, Ideal.Quotient.mk p α = Ideal.Quotient.mk p (a i)) :
    X.Finite ∧ X.ncard ≤ (d + s).choose s + (d + s - 1).choose (s - 1) := by
  simpa [finrank_euclideanSpace_fin] using
    ncard_le_of_sqDistances_mod_prime_inner ι p a hDX ha_inj ha_ne hmod

/-- **Blokhuis's rational-integer mod-$p$ bound**, general real inner product space form: if
$D(X) \subset \mathbb{Z}$ and every squared distance is congruent modulo a rational prime $p$ to
one of $a_1, \dots, a_s \in \mathbb{Z}$ with $p \nmid a_i$, then $X$ is finite and
$|X| \le \binom{d + s}{s} + \binom{d + s - 1}{s - 1}$. -/
theorem ncard_le_of_sqDistances_mod_natPrime_inner
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {X : Set E} (p : ℕ) (hp : p.Prime) {s : ℕ} (a : Fin s → ℤ)
    (hDX : ∀ r ∈ X.sqDistances, ∃ k : ℤ, (k : ℝ) = r)
    (ha_inj : ∀ i j : Fin s, a i ≡ a j [ZMOD p] → i = j)
    (ha_ne : ∀ i : Fin s, ¬ (p : ℤ) ∣ a i)
    (hmod : ∀ (r : ℝ) (k : ℤ), r ∈ X.sqDistances → (k : ℝ) = r →
      ∃ i : Fin s, k ≡ a i [ZMOD p]) :
    X.Finite ∧ X.ncard ≤ (Module.finrank ℝ E + s).choose s +
      (Module.finrank ℝ E + s - 1).choose (s - 1) := by
  let pInt : Ideal ℤ := Ideal.span {(p : ℤ)}
  have hpInt_prime : pInt.IsPrime :=
    (Ideal.span_singleton_prime (by exact_mod_cast hp.ne_zero)).mpr
      (Nat.prime_iff_prime_int.mp hp)
  let pRat : Ideal (𝓞 ℚ) := pInt.comap Rat.ringOfIntegersEquiv.toRingHom
  have hpRat_prime : pRat.IsPrime := pInt.comap_isPrime Rat.ringOfIntegersEquiv.toRingHom
  let aRat : Fin s → 𝓞 ℚ := fun i ↦ algebraMap ℤ (𝓞 ℚ) (a i)
  have hmem_iff : ∀ x : ℤ, algebraMap ℤ (𝓞 ℚ) x ∈ pRat ↔ (p : ℤ) ∣ x := fun x ↦ by
    simp [pRat, pInt, Ideal.mem_span_singleton]
  have hcoe_int : ∀ x : ℤ,
      Rat.castHom ℂ (algebraMap (𝓞 ℚ) ℚ (algebraMap ℤ (𝓞 ℚ) x)) = ((x : ℝ) : ℂ) := fun x ↦ by
    rw [← IsScalarTower.algebraMap_apply ℤ (𝓞 ℚ) ℚ]
    simp
  have hDX' : ∀ r ∈ X.sqDistances,
      ∃ α : 𝓞 ℚ, Rat.castHom ℂ (algebraMap (𝓞 ℚ) ℚ α) = (r : ℂ) := by
    intro r hr
    obtain ⟨k, hk⟩ := hDX r hr
    refine ⟨algebraMap ℤ (𝓞 ℚ) k, ?_⟩
    rw [hcoe_int, hk]
  have ha_inj' : Function.Injective fun i : Fin s ↦ Ideal.Quotient.mk pRat (aRat i) := by
    intro i j hij
    rw [Ideal.Quotient.eq, ← map_sub, hmem_iff] at hij
    exact ha_inj i j ((Int.modEq_iff_dvd.mpr hij).symm)
  have ha_ne' : ∀ i : Fin s, aRat i ∉ pRat := fun i hi ↦ ha_ne i ((hmem_iff (a i)).mp hi)
  have hmod' : ∀ (r : ℝ) (α : 𝓞 ℚ), r ∈ X.sqDistances →
      Rat.castHom ℂ (algebraMap (𝓞 ℚ) ℚ α) = (r : ℂ) →
      ∃ i : Fin s, Ideal.Quotient.mk pRat α = Ideal.Quotient.mk pRat (aRat i) := by
    intro r α hr hα
    let k : ℤ := Rat.ringOfIntegersEquiv α
    have hk_eq : α = algebraMap ℤ (𝓞 ℚ) k := by
      have hk' := Rat.ringOfIntegersEquiv.symm_apply_apply α
      simpa [k, map_intCast] using hk'.symm
    have hk_real : (k : ℝ) = r := by
      apply Complex.ofReal_injective
      rw [← hcoe_int k, ← hk_eq]
      exact hα
    obtain ⟨i, hi⟩ := hmod r k hr hk_real
    refine ⟨i, ?_⟩
    rw [hk_eq, Ideal.Quotient.eq, ← map_sub, hmem_iff]
    exact Int.modEq_iff_dvd.mp hi.symm
  exact ncard_le_of_sqDistances_mod_prime_inner (Rat.castHom ℂ) pRat aRat
    hDX' ha_inj' ha_ne' hmod'

/-- **Blokhuis's rational-integer mod-$p$ bound** in `EuclideanSpace ℝ (Fin d)`. -/
theorem ncard_le_of_sqDistances_mod_natPrime
    {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))} (p : ℕ) (hp : p.Prime) {s : ℕ} (a : Fin s → ℤ)
    (hDX : ∀ r ∈ X.sqDistances, ∃ k : ℤ, (k : ℝ) = r)
    (ha_inj : ∀ i j : Fin s, a i ≡ a j [ZMOD p] → i = j)
    (ha_ne : ∀ i : Fin s, ¬ (p : ℤ) ∣ a i)
    (hmod : ∀ (r : ℝ) (k : ℤ), r ∈ X.sqDistances → (k : ℝ) = r →
      ∃ i : Fin s, k ≡ a i [ZMOD p]) :
    X.Finite ∧ X.ncard ≤ (d + s).choose s + (d + s - 1).choose (s - 1) := by
  simpa [finrank_euclideanSpace_fin] using
    ncard_le_of_sqDistances_mod_natPrime_inner p hp a hDX ha_inj ha_ne hmod

/-- **Sharpness / necessity of the local-ring and `I ≠ ⊤` hypotheses**:
for any `N : ℕ`, the collinear set `X = {(k, 0) | k < N} ⊂ ℝ²` has `X.Finite`, `X.ncard = N`,
and all squared distances in the full fraction field `(⊤ : Subring ℚ)` (in fact nonzero integers,
hence units congruent to `1` modulo `(⊤ : Ideal (⊤ : Subring ℚ))`), yet for `N ≥ 5` it exceeds the
`s = 1` bound `(2 + 1).choose 1 + (2 + 1 - 1).choose (1 - 1) = 4`. -/
theorem not_ncard_le_of_fractionSubring_top (N : ℕ) :
    ∃ X : Set (EuclideanSpace ℝ (Fin 2)),
      X.Finite ∧ X.ncard = N ∧
      (∀ r ∈ X.sqDistances, ∃ q : (⊤ : Subring ℚ), ((q : ℚ) : ℝ) = r ∧ IsUnit q ∧
        Ideal.Quotient.mk (⊤ : Ideal (⊤ : Subring ℚ)) q =
          Ideal.Quotient.mk (⊤ : Ideal (⊤ : Subring ℚ)) 1) ∧
      (5 ≤ N → ¬ X.ncard ≤ (2 + 1).choose 1 + (2 + 1 - 1).choose (1 - 1)) := by
  classical
  let pt : Fin N → EuclideanSpace ℝ (Fin 2) := fun k ↦ !₂[(k : ℝ), 0]
  have hpt_inj : Function.Injective pt := by
    intro i j hij
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hij
    simp only [pt, Matrix.cons_val_zero] at h0
    exact Fin.ext (Nat.cast_injective h0)
  let X : Set (EuclideanSpace ℝ (Fin 2)) := Set.range pt
  refine ⟨X, Set.finite_range pt, ?_, ?_, ?_⟩
  · simpa [X] using Set.ncard_range_of_injective hpt_inj
  · rintro r ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, hne, rfl⟩
    have hij : i ≠ j := fun h ↦ hne (congrArg pt h)
    have hdist : dist (pt i) (pt j) ^ 2 = ((i : ℤ) - (j : ℤ)) ^ 2 := by
      rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp [pt]
    let m : ℤ := ((i : ℤ) - (j : ℤ)) ^ 2
    have hm0 : m ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr (by
      intro h
      exact hij (Fin.ext (Int.ofNat.inj h))))
    let q : (⊤ : Subring ℚ) := ⟨(m : ℚ), Subring.mem_top _⟩
    have hq_unit : IsUnit q := by
      refine ⟨⟨q, ⟨(m : ℚ)⁻¹, Subring.mem_top _⟩, ?_, ?_⟩, rfl⟩
      · ext; change (m : ℚ) * (m : ℚ)⁻¹ = 1; exact mul_inv_cancel₀ (by exact_mod_cast hm0)
      · ext; change (m : ℚ)⁻¹ * (m : ℚ) = 1; exact inv_mul_cancel₀ (by exact_mod_cast hm0)
    refine ⟨q, ?_, hq_unit, Subsingleton.elim _ _⟩
    simp [q, m, hdist]
  · intro hN hle
    have hnc : X.ncard = N := by simpa [X] using Set.ncard_range_of_injective hpt_inj
    have h4 : (2 + 1).choose 1 + (2 + 1 - 1).choose (1 - 1) = 4 := by decide
    omega

end Set

namespace Ideal

/-- For the improper ideal `I = ⊤`, `(0 : A) ∈ unitPreimageSubmonoid (⊤ : Ideal A)`, since `0`
is a unit in the trivial quotient `A ⧸ ⊤`. -/
theorem zero_mem_unitPreimageSubmonoid_top {A : Type*} [CommRing A] :
    (0 : A) ∈ unitPreimageSubmonoid (⊤ : Ideal A) := by
  rw [Ideal.mem_unitPreimageSubmonoid_iff, map_zero]
  exact isUnit_of_subsingleton _

/-- For the improper ideal `I = ⊤`, the localization
`Localization (unitPreimageSubmonoid (⊤ : Ideal A))` collapses to the zero ring (`Subsingleton`),
so it cannot embed into a field `K`. -/
theorem subsingleton_localization_unitPreimage_top {A : Type*} [CommRing A] :
    Subsingleton (Localization (unitPreimageSubmonoid (⊤ : Ideal A))) :=
  IsLocalization.subsingleton (R := A) (S := Localization (unitPreimageSubmonoid (⊤ : Ideal A)))
    (Ideal.zero_mem_unitPreimageSubmonoid_top (A := A))

end Ideal

end DistanceBounds

section Witnesses

namespace EuclideanSpace

private noncomputable def tightPt (k : Fin 4) : EuclideanSpace ℝ (Fin 2) :=
  match k with
  | 0 => !₂[0, 0]
  | 1 => !₂[1, 0]
  | 2 => !₂[-Real.sqrt 3 / 2, 1 / 2]
  | 3 => !₂[-Real.sqrt 3 / 2, -1 / 2]

private lemma tightPt_injective : Function.Injective tightPt := by
  intro a b hab
  have hsqrt_ne : -Real.sqrt 3 / 2 ≠ 0 := by
    have hpos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  have hsqrt_ne1 : -Real.sqrt 3 / 2 ≠ 1 := by
    have hnonneg : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
    linarith
  fin_cases a <;> fin_cases b <;> try rfl
  all_goals
    exfalso
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hab
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hab
    simp only [tightPt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1
    first | exact hsqrt_ne h0 | exact hsqrt_ne h0.symm | exact hsqrt_ne1 h0 |
      exact hsqrt_ne1 h0.symm | linarith

private lemma tightPt_sqDist_mem (a b : Fin 4) (hab : a ≠ b) :
    dist (tightPt a) (tightPt b) ^ 2 = 1 ∨
      dist (tightPt a) (tightPt b) ^ 2 = 2 + Real.sqrt 3 := by
  rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  fin_cases a <;> fin_cases b <;>
    first
    | exact absurd rfl hab
    | (left; simp only [tightPt, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]; nlinarith)
    | (right; simp only [tightPt, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]; nlinarith)

/-- **Tightness witness for the integral mod-$\mathfrak{p}$ bound**: the four points
`{(0, 0), (1, 0), (-√3 / 2, 1 / 2), (-√3 / 2, -1 / 2)} ⊂ ℝ²` form a `2`-distance set with
`D(X) = {1, 2 + √3} ⊂ 𝓞 ℚ(√3)` attaining `|X| = 4`
(`(2 + 1).choose 1 + (2 + 1 - 1).choose 0 = 4`) modulo the prime ideal `(1 + √3)`. -/
theorem exists_example_modPrime_tight :
    ∃ (X : Set (EuclideanSpace ℝ (Fin 2))) (K : Type) (hKField : Field K)
      (hKNF : NumberField K) (ι : K →+* ℂ) (p : Ideal (𝓞 K)) (θ : 𝓞 K),
      X = {!₂[0, 0], !₂[1, 0], !₂[-Real.sqrt 3 / 2, 1 / 2],
        !₂[-Real.sqrt 3 / 2, -1 / 2]} ∧
        p.IsPrime ∧
        @Module.finrank ℚ K _ _
          (@Algebra.toModule ℚ K _ _
            (@DivisionRing.toRatAlgebra K (@Field.toDivisionRing K hKField)
              (@NumberField.to_charZero K hKField hKNF))) = 2 ∧
        θ ^ 2 = 3 ∧ p = Ideal.span {1 + θ} ∧
        X.IsDistanceSet 2 ∧ X.sqDistances = {1, 2 + Real.sqrt 3} ∧ X.ncard = 4 ∧
        (∀ r ∈ X.sqDistances, ∃ α : 𝓞 K, ι (algebraMap (𝓞 K) K α) = (r : ℂ)) ∧
        (1 : 𝓞 K) ∉ p ∧
        (∀ (r : ℝ) (α : 𝓞 K), r ∈ X.sqDistances →
          ι (algebraMap (𝓞 K) K α) = (r : ℂ) →
          Ideal.Quotient.mk p α = Ideal.Quotient.mk p (1 : 𝓞 K)) ∧
        (2 + 1).choose 1 + (2 + 1 - 1).choose (1 - 1) = 4 := by
  classical
  have : Fact (¬ IsSquare (3 : ℤ)) := ⟨Int.prime_three.not_isSquare⟩
  let K := QuadraticAlgebra ℚ ((3 : ℤ) : ℚ) 0
  let θ : 𝓞 K := NumberField.integralSqrt (QuadraticAlgebra.omega_sq_eq_algebraMap_int (d := 3))
  let ι : K →+* ℂ := (QuadraticAlgebra.sqrtEmbedding ((3 : ℤ) : ℚ)).toRingHom
  let p : Ideal (𝓞 K) := Ideal.span {1 + θ}
  have hp_eq : p = Ideal.span {((2 : ℕ) : 𝓞 K), θ - (-1 : ℤ)} := by
    refine le_antisymm ?_ ?_
    · rw [Ideal.span_singleton_le_iff_mem]
      have hmem : θ - ((-1 : ℤ) : 𝓞 K) ∈ Ideal.span {((2 : ℕ) : 𝓞 K), θ - (-1 : ℤ)} :=
        Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      simpa [sub_neg_eq_add, add_comm] using hmem
    · rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
      refine ⟨?_, ?_⟩
      · have hmul : ((2 : ℕ) : 𝓞 K) = (1 + θ) * (θ - 1) := by
          have hsq : θ ^ 2 = 3 := by simp [θ]
          linear_combination -hsq
        rw [SetLike.mem_coe, hmul]
        exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))
      · have hadd : θ - ((-1 : ℤ) : 𝓞 K) = 1 + θ := by push_cast; ring
        rw [SetLike.mem_coe, hadd]
        exact Ideal.subset_span (Set.mem_singleton _)
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hp_max : p.IsMaximal := by
    rw [hp_eq]
    exact QuadraticAlgebra.isMaximal_span_natCast_integralSqrt_sub (d := 3) (p := 2) (r := -1)
      Int.prime_three.squarefree (by decide) (by decide)
  have hp_prime : p.IsPrime := hp_max.isPrime
  let X : Set (EuclideanSpace ℝ (Fin 2)) := Set.range tightPt
  have hrange : X = {!₂[0, 0], !₂[1, 0], !₂[-Real.sqrt 3 / 2, 1 / 2],
      !₂[-Real.sqrt 3 / 2, -1 / 2]} := by
    ext x
    simp only [X, Set.mem_range, Fin.exists_fin_succ, Fin.isValue, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two, Fin.reduceSucc, IsEmpty.exists_iff, or_false, Set.mem_insert_iff,
      Set.mem_singleton_iff, tightPt]
    tauto
  have hsq : X.sqDistances = {1, 2 + Real.sqrt 3} := by
    ext r
    simp only [Set.mem_sqDistances_iff, Set.mem_insert_iff, Set.mem_singleton_iff, X, Set.mem_range]
    constructor
    · rintro ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, hne, rfl⟩
      exact tightPt_sqDist_mem a b (fun h ↦ hne (congrArg tightPt h))
    · rintro (rfl | rfl)
      · refine ⟨tightPt 0, ⟨0, rfl⟩, tightPt 1, ⟨1, rfl⟩,
          fun h ↦ absurd (tightPt_injective h) (by decide), ?_⟩
        rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        simp [tightPt]
      · refine ⟨tightPt 1, ⟨1, rfl⟩, tightPt 2, ⟨2, rfl⟩,
          fun h ↦ absurd (tightPt_injective h) (by decide), ?_⟩
        rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
        simp only [tightPt, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
        nlinarith
  have h1ne : (1 : ℝ) ≠ 2 + Real.sqrt 3 := by
    have hnonneg : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
    linarith
  have hι_θ : ι (algebraMap (𝓞 K) K θ) = (Real.sqrt 3 : ℂ) := by
    have hθK : algebraMap (𝓞 K) K θ = QuadraticAlgebra.omega := by
      simp [θ]
    rw [hθK]
    change QuadraticAlgebra.sqrtEmbedding ((3 : ℤ) : ℚ) QuadraticAlgebra.omega = (Real.sqrt 3 : ℂ)
    rw [QuadraticAlgebra.sqrtEmbedding_omega,
      QuadraticAlgebra.sqrtRadicand_of_nonneg (by norm_num)]
    norm_num
  have hι_add : ι (algebraMap (𝓞 K) K (2 + θ)) = ((2 + Real.sqrt 3 : ℝ) : ℂ) := by
    rw [map_add, map_add, map_ofNat, map_ofNat, hι_θ]
    push_cast
    ring
  have hinj_emb : Function.Injective (fun α : 𝓞 K ↦ ι (algebraMap (𝓞 K) K α)) :=
    ι.injective.comp NumberField.RingOfIntegers.coe_injective
  refine ⟨X, K, inferInstance, inferInstance, ι, p, θ, hrange, hp_prime, ?_, ?_, rfl,
    ⟨Set.finite_range tightPt, ?_⟩, hsq, ?_, ?_, ?_, ?_, by decide⟩
  · exact NumberField.finrank_rat_eq_two QuadraticAlgebra.minpoly_integralSqrt_omega
      QuadraticAlgebra.adjoin_integralSqrt_omega
  · simp [θ]
  · rw [hsq, Set.ncard_pair h1ne]
  · simpa [X] using Set.ncard_range_of_injective tightPt_injective
  · intro r hr
    rw [hsq, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl
    · exact ⟨1, by simp⟩
    · exact ⟨2 + θ, hι_add⟩
  · exact fun h1 ↦ hp_prime.ne_top ((Ideal.eq_top_iff_one p).mpr h1)
  · intro r α hr hα
    rw [hsq, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl
    · have hα1 : α = 1 := hinj_emb (by simpa using hα)
      rw [hα1]
    · have hα2 : α = 2 + θ := hinj_emb (hα.trans hι_add.symm)
      rw [hα2, Ideal.Quotient.eq]
      have hmem : (2 + θ) - 1 = 1 + θ := by ring
      rw [hmem]
      exact Ideal.subset_span (Set.mem_singleton _)

private noncomputable def rectPt (k : Fin 4) : EuclideanSpace ℝ (Fin 2) :=
  match k with
  | 0 => !₂[0, 0]
  | 1 => !₂[1, 0]
  | 2 => !₂[0, 4]
  | 3 => !₂[1, 4]

private lemma rectPt_injective : Function.Injective rectPt := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> try rfl
  all_goals
    exfalso
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hab
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hab
    simp [rectPt] at h0 h1

private lemma rectPt_sqDist_mem (a b : Fin 4) (hab : a ≠ b) :
    dist (rectPt a) (rectPt b) ^ 2 = 1 ∨
      dist (rectPt a) (rectPt b) ^ 2 = 16 ∨
      dist (rectPt a) (rectPt b) ^ 2 = 17 := by
  rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  fin_cases a <;> fin_cases b <;>
    simp only [rectPt, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] <;>
    try exact absurd rfl hab
  all_goals norm_num

/-- **Non-prime ideal witness for the general-ideal distance bound**: the `1 × 4` rectangle
`{(0, 0), (1, 0), (0, 4), (1, 4)} ⊂ ℝ²` has `4` points and `3` squared distances `{1, 16, 17}`,
all reducing modulo `I = (15)` in `𝓞 ℚ` to the `s = 2` unit classes `{1, 2}` (`2 ∉ (𝓞 ℚ)ˣ`
becomes a unit in `A_I`), jointly verifying all hypotheses of the general-ideal bound. -/
theorem exists_example_any_ideal_nonprime :
    ∃ (X : Set (EuclideanSpace ℝ (Fin 2))) (I : Ideal (𝓞 ℚ)) (hI : I ≠ ⊤)
      (a : Fin 2 → Localization (Ideal.unitPreimageSubmonoid I)),
      X = {!₂[0, 0], !₂[1, 0], !₂[0, 4], !₂[1, 4]} ∧
        I = Ideal.span {((15 : ℤ) : 𝓞 ℚ)} ∧
        a = ![algebraMap (𝓞 ℚ) (Localization (Ideal.unitPreimageSubmonoid I)) 1,
          algebraMap (𝓞 ℚ) (Localization (Ideal.unitPreimageSubmonoid I)) 2] ∧
        ¬ I.IsPrime ∧ X.IsDistanceSet 3 ∧ X.sqDistances = {1, 16, 17} ∧ X.ncard = 4 ∧
        (∀ r ∈ X.sqDistances, ∃ α : Localization (Ideal.unitPreimageSubmonoid I),
          Rat.castHom ℂ (Localization.toFractionRing
            (Ideal.unitPreimageSubmonoid_le_nonZeroDivisors hI) α) = (r : ℂ)) ∧
        Function.Injective (fun i : Fin 2 ↦
          Ideal.Quotient.mk (Ideal.map (algebraMap (𝓞 ℚ) _) I) (a i)) ∧
        (∀ i : Fin 2, IsUnit (a i)) ∧
        (∀ (r : ℝ) (α : Localization (Ideal.unitPreimageSubmonoid I)), r ∈ X.sqDistances →
          Rat.castHom ℂ (Localization.toFractionRing
            (Ideal.unitPreimageSubmonoid_le_nonZeroDivisors hI) α) = (r : ℂ) →
          ∃ i : Fin 2,
            Ideal.Quotient.mk (Ideal.map (algebraMap (𝓞 ℚ) _) I) α =
              Ideal.Quotient.mk (Ideal.map (algebraMap (𝓞 ℚ) _) I) (a i)) := by
  classical
  let I : Ideal (𝓞 ℚ) := Ideal.span {((15 : ℤ) : 𝓞 ℚ)}
  have h15_mem : ((15 : ℤ) : 𝓞 ℚ) ∈ I := Ideal.subset_span (Set.mem_singleton _)
  have hmem_I : ∀ x : ℤ, (x : 𝓞 ℚ) ∈ I ↔ (15 : ℤ) ∣ x := fun x ↦ by
    rw [Ideal.mem_span_singleton]
    constructor
    · rintro ⟨q, hq⟩
      refine ⟨Rat.ringOfIntegersEquiv q, ?_⟩
      have hq' := congrArg Rat.ringOfIntegersEquiv hq
      have h15_eq : Rat.ringOfIntegersEquiv ((15 : ℤ) : 𝓞 ℚ) = 15 := by
        rw [Int.cast_ofNat, map_ofNat]
      have hx_eq : Rat.ringOfIntegersEquiv (x : 𝓞 ℚ) = x := by simp
      rw [map_mul, h15_eq, hx_eq] at hq'
      exact hq'
    · rintro ⟨k, hk⟩
      refine ⟨(k : 𝓞 ℚ), ?_⟩
      exact_mod_cast hk
  have hI_ne : I ≠ ⊤ := by
    intro htop
    have h1 : ((1 : ℤ) : 𝓞 ℚ) ∈ I := htop ▸ Submodule.mem_top
    have hdvd : (15 : ℤ) ∣ 1 := (hmem_I 1).mp h1
    omega
  have hI_notPrime : ¬ I.IsPrime := by
    intro hp
    have h15 : ((3 : ℤ) : 𝓞 ℚ) * ((5 : ℤ) : 𝓞 ℚ) ∈ I := by
      have hmul : ((3 : ℤ) : 𝓞 ℚ) * ((5 : ℤ) : 𝓞 ℚ) = ((15 : ℤ) : 𝓞 ℚ) := by norm_num
      rw [hmul]
      exact h15_mem
    rcases hp.mem_or_mem h15 with h3 | h5
    · have : (15 : ℤ) ∣ 3 := (hmem_I 3).mp h3
      omega
    · have : (15 : ℤ) ∣ 5 := (hmem_I 5).mp h5
      omega
  let f : 𝓞 ℚ →+* Localization (Ideal.unitPreimageSubmonoid I) :=
    algebraMap (𝓞 ℚ) (Localization (Ideal.unitPreimageSubmonoid I))
  let a : Fin 2 → Localization (Ideal.unitPreimageSubmonoid I) := ![f 1, f 2]
  have ha_unit : ∀ i : Fin 2, IsUnit (a i) := by
    intro i
    fin_cases i
    · simp [a, f]
    · have h2mem : (2 : 𝓞 ℚ) ∈ Ideal.unitPreimageSubmonoid I := by
        rw [Ideal.mem_unitPreimageSubmonoid_iff]
        refine ⟨⟨Ideal.Quotient.mk I 2, Ideal.Quotient.mk I 8, ?_, ?_⟩, rfl⟩
        · rw [← map_mul, ← sub_eq_zero, ← map_one (Ideal.Quotient.mk I), ← map_sub,
            Ideal.Quotient.eq_zero_iff_mem]
          simpa [show (2 : 𝓞 ℚ) * 8 - 1 = ((15 : ℤ) : 𝓞 ℚ) by norm_num] using h15_mem
        · rw [← map_mul, ← sub_eq_zero, ← map_one (Ideal.Quotient.mk I), ← map_sub,
            Ideal.Quotient.eq_zero_iff_mem]
          simpa [show (8 : 𝓞 ℚ) * 2 - 1 = ((15 : ℤ) : 𝓞 ℚ) by norm_num] using h15_mem
      exact IsLocalization.map_units (Localization (Ideal.unitPreimageSubmonoid I)) ⟨2, h2mem⟩
  have h12_ne : Ideal.Quotient.mk (Ideal.map f I) (f 1) ≠
      Ideal.Quotient.mk (Ideal.map f I) (f 2) := by
    intro h
    have h' := congrArg (Ideal.quotientUnitPreimageEquiv I).symm h
    simp only [f, Ideal.quotientUnitPreimageEquiv_symm_mk] at h'
    rw [Ideal.Quotient.eq] at h'
    have hneg1 : ((-1 : ℤ) : 𝓞 ℚ) ∈ I := by
      simpa [show ((-1 : ℤ) : 𝓞 ℚ) = (1 : 𝓞 ℚ) - (2 : 𝓞 ℚ) by norm_num] using h'
    have hdvd : (15 : ℤ) ∣ (-1 : ℤ) := (hmem_I (-1)).mp hneg1
    omega
  have ha_inj : Function.Injective (fun i : Fin 2 ↦
      Ideal.Quotient.mk (Ideal.map f I) (a i)) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd hij h12_ne
    · exact absurd hij.symm h12_ne
    · rfl
  let X : Set (EuclideanSpace ℝ (Fin 2)) := Set.range rectPt
  have hrange : X = {!₂[0, 0], !₂[1, 0], !₂[0, 4], !₂[1, 4]} := by
    ext x
    simp only [X, Set.mem_range, Fin.exists_fin_succ, Fin.isValue, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two, Fin.reduceSucc, IsEmpty.exists_iff, or_false, Set.mem_insert_iff,
      Set.mem_singleton_iff, rectPt]
    tauto
  have hsq : X.sqDistances = {1, 16, 17} := by
    ext r
    simp only [Set.mem_sqDistances_iff, Set.mem_insert_iff, Set.mem_singleton_iff, X, Set.mem_range]
    constructor
    · rintro ⟨_, ⟨u, rfl⟩, _, ⟨v, rfl⟩, hne, rfl⟩
      exact rectPt_sqDist_mem u v (fun h ↦ hne (congrArg rectPt h))
    · rintro (rfl | rfl | rfl)
      · refine ⟨rectPt 0, ⟨0, rfl⟩, rectPt 1, ⟨1, rfl⟩,
          fun h ↦ absurd (rectPt_injective h) (by decide), ?_⟩
        rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        simp [rectPt]
      · refine ⟨rectPt 0, ⟨0, rfl⟩, rectPt 2, ⟨2, rfl⟩,
          fun h ↦ absurd (rectPt_injective h) (by decide), ?_⟩
        rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        simp [rectPt]; norm_num
      · refine ⟨rectPt 0, ⟨0, rfl⟩, rectPt 3, ⟨3, rfl⟩,
          fun h ↦ absurd (rectPt_injective h) (by decide), ?_⟩
        rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        simp [rectPt]; norm_num
  have hX3 : X.IsDistanceSet 3 := by
    refine ⟨Set.finite_range rectPt, ?_⟩
    rw [hsq, Set.ncard_insert_of_notMem (by norm_num),
      Set.ncard_insert_of_notMem (by norm_num), Set.ncard_singleton]
  have hemb_int : ∀ m : ℤ,
      Rat.castHom ℂ (Localization.toFractionRing
        (Ideal.unitPreimageSubmonoid_le_nonZeroDivisors hI_ne) (f (m : 𝓞 ℚ))) = ((m : ℝ) : ℂ) :=
    fun m ↦ by simp [f]
  have hemb_inj : Function.Injective (fun α : Localization (Ideal.unitPreimageSubmonoid I) ↦
      Rat.castHom ℂ (Localization.toFractionRing
        (Ideal.unitPreimageSubmonoid_le_nonZeroDivisors hI_ne) α)) :=
    (Rat.castHom ℂ).injective.comp (Localization.toFractionRing_injective _)
  refine ⟨X, I, hI_ne, a, hrange, rfl, rfl, hI_notPrime, hX3, hsq, ?_, ?_, ha_inj, ha_unit, ?_⟩
  · simpa [X] using Set.ncard_range_of_injective rectPt_injective
  · intro r hr
    rw [hsq, Set.mem_insert_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨f (1 : ℤ), by simp [f]⟩
    · exact ⟨f (16 : ℤ), by simpa using hemb_int 16⟩
    · exact ⟨f (17 : ℤ), by simpa using hemb_int 17⟩
  · intro r α hr hα
    rw [hsq, Set.mem_insert_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl | rfl
    · have hα_eq : α = f (1 : ℤ) := hemb_inj (hα.trans (by simp [f]))
      exact ⟨0, by simp [a, hα_eq]⟩
    · have hα_eq : α = f (16 : ℤ) := hemb_inj (hα.trans (by simpa using (hemb_int 16).symm))
      refine ⟨0, ?_⟩
      rw [hα_eq, Ideal.Quotient.eq]
      simp only [a, Matrix.cons_val_zero, ← map_sub]
      refine Ideal.mem_map_of_mem f ?_
      rw [show ((16 : ℤ) : 𝓞 ℚ) - 1 = ((15 : ℤ) : 𝓞 ℚ) by norm_num]
      exact h15_mem
    · have hα_eq : α = f (17 : ℤ) := hemb_inj (hα.trans (by simpa using (hemb_int 17).symm))
      refine ⟨1, ?_⟩
      rw [hα_eq, Ideal.Quotient.eq]
      simp only [a, Matrix.cons_val_one, Matrix.cons_val_zero, ← map_sub]
      refine Ideal.mem_map_of_mem f ?_
      rw [show ((17 : ℤ) : 𝓞 ℚ) - 2 = ((15 : ℤ) : 𝓞 ℚ) by norm_num]
      exact h15_mem

end EuclideanSpace

end Witnesses

end Papers.arxiv_2203_04492
