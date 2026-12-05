module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhibhav Garg, Rafael Oliveira, Akash
   Sengupta, "Robust Radical Sylvester-Gallai Theorem for Quadratics", arXiv:2203.05532,
   https://arxiv.org/abs/2203.05532. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.Lasker
public import Mathlib.RingTheory.Regular.RegularSequence
public import TauCeti.RingTheory.CohenMacaulay.Ring
public import Papers.arxiv_2203_05532.RadicalPrelims

import Mathlib.Algebra.Divisibility.Units
import Mathlib.RingTheory.GradedAlgebra.Radical
import Mathlib.RingTheory.HopkinsLevitzki
import Mathlib.RingTheory.Ideal.AssociatedPrime.Localization
import Mathlib.RingTheory.Ideal.Height
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Regular.Flat
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import TauCeti.RingTheory.CohenMacaulay.Basic
import TauCeti.RingTheory.CohenMacaulay.Height
import TauCeti.RingTheory.KrullDimension.FiniteType
import TauCeti.RingTheory.Length
import TauCeti.RingTheory.Localization.Module
import TauCeti.RingTheory.MvPolynomial.Homogeneous
import TauCeti.RingTheory.Regular.RegularSequence
import TauCeti.RingTheory.RegularLocalRing.CohenMacaulay

/-!
# Algebraic Preliminaries: Regular Sequences, Cohen–Macaulayness, and Primary Multiplicity

Formalizes the first part of Section 3 (`alg-geom.tex:9-85`) of `arXiv:2203.05532`:
* **Definition 3.1 (Regular sequence)** (,
  `alg-geom.tex:14-21`): `IsRegularSequence` and `IsRingRegularSequence` as 1-to-1 recalls of
  `RingTheory.Sequence.IsRegular`.
* **Remark 3.2** (, `alg-geom.tex:23-28`):
  `coprime_quadForms_isRegular`, showing that two coprime quadratic forms `Q₁, Q₂ ∈ S_2` form a
  regular sequence in `MvPolynomial σ K`.
* **Proposition 3.3 (Cohen–Macaulayness [Eis95, Prop. 18.13])**
  (, `alg-geom.tex:32-40`): `isCohenMacaulay_quotient_pair_quadForms`,
  proving that `S ⧸ (Q₁, Q₂)` is a Cohen–Macaulay ring whenever `Q₁, Q₂ ∈ S_2` have no common
  factors.
* **Corollary 3.4 (Unmixedness and Equidimensionality)** (,
  `alg-geom.tex:45-54`): `unmixed_and_height_two_of_coprime_quadForms`, proving that `(Q₁, Q₂)` has
  no embedded primes (`associatedPrimes = minimalPrimes`) and every minimal prime has height `2`,
  together with homogeneity of all minimal primes and all primary components in any irredundant
  primary decomposition.
* **Remark 3.5 (Multiplicity at a minimal prime)** (,
  `alg-geom.tex:70-84`): `primaryMultiplicity`, `one_le_and_lt_top_primaryMultiplicity`,
  `primaryMultiplicity_eq_one_iff_eq_radical`, and
  `isRadical_iff_forall_primaryMultiplicity_eq_one`.
-/

public section

universe u v

namespace Papers.arxiv_2203_05532

open MvPolynomial

section RegularSequence

/-- **Definition 3.1 (Regular sequence on a module)** (,
`alg-geom.tex:14-20`): a list `rs` of elements of a commutative ring `R` is an `M`-regular sequence
if `(rs) M ≠ M` and each `rs[i]` is a non-zero-divisor on `M ⧸ (rs[0], ..., rs[i-1]) M`. -/
abbrev IsRegularSequence {R : Type*} [CommRing R] (M : Type*) [AddCommGroup M] [Module R M]
    (rs : List R) : Prop :=
  RingTheory.Sequence.IsRegular M rs

/-- **Definition 3.1 (Regular sequence in a ring)** (,
`alg-geom.tex:20-21`): `rs` is a regular sequence in `R` if it is `R`-regular. -/
abbrev IsRingRegularSequence (R : Type*) [CommRing R] (rs : List R) : Prop :=
  RingTheory.Sequence.IsRegular R rs

private lemma dvd_of_isRelPrime_of_dvd_mul {R : Type*} [CommRing R]
    [UniqueFactorizationMonoid R] {a b c : R} (ha0 : a ≠ 0) (hcop : IsRelPrime a b)
    (hdvd : a ∣ b * c) : a ∣ c :=
  UniqueFactorizationMonoid.dvd_of_dvd_mul_right_of_no_prime_factors ha0
    (fun hda hdb hp ↦ hp.not_isUnit (hcop hda hdb)) hdvd

/-- Two quadratic forms `Q₁, Q₂ ∈ S_2` with no common non-unit factors are both nonzero. -/
theorem ne_zero_of_mem_quadForms_of_isRelPrime {σ K : Type*} [Field K]
    {Q₁ Q₂ : MvPolynomial σ K} (hQ₁ : Q₁ ∈ quadForms σ K) (hQ₂ : Q₂ ∈ quadForms σ K)
    (hcop : IsRelPrime Q₁ Q₂) :
    Q₁ ≠ 0 ∧ Q₂ ≠ 0 := by
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩
  · subst h0
    exact not_isUnit_of_mem_quadForms hQ₂ (hcop (dvd_zero Q₂) dvd_rfl)
  · subst h0
    exact not_isUnit_of_mem_quadForms hQ₁ (hcop dvd_rfl (dvd_zero Q₁))

/-- `Ideal.ofList [a, b]` coincides with `Ideal.span {a, b}`. -/
theorem ofList_pair_eq_span {R : Type*} [Semiring R] (a b : R) :
    Ideal.ofList [a, b] = Ideal.span ({a, b} : Set R) := by
  rw [Ideal.ofList_cons, Ideal.ofList_cons, Ideal.ofList_nil, sup_bot_eq, ← Ideal.span_union,
    Set.singleton_union]

/-- **Remark 3.2** (, `alg-geom.tex:23-28`):
if `Q₁, Q₂ ∈ S_2` have no common non-unit factors (`IsRelPrime Q₁ Q₂`), then `[Q₁, Q₂]` is a
regular sequence in `S = MvPolynomial σ K`. -/
theorem coprime_quadForms_isRegular {σ K : Type*} [Field K]
    {Q₁ Q₂ : MvPolynomial σ K} (hQ₁ : Q₁ ∈ quadForms σ K) (hQ₂ : Q₂ ∈ quadForms σ K)
    (hcop : IsRelPrime Q₁ Q₂) :
    IsRingRegularSequence (MvPolynomial σ K) [Q₁, Q₂] := by
  obtain ⟨hQ₁0, _⟩ := ne_zero_of_mem_quadForms_of_isRelPrime hQ₁ hQ₂ hcop
  have hQ₁_hom : Q₁.IsHomogeneous 2 := hQ₁
  have hQ₂_hom : Q₂.IsHomogeneous 2 := hQ₂
  rw [IsRingRegularSequence, TauCeti.isRegular_cons_iff_isRegular_quotient]
  refine ⟨IsSMulRegular.of_ne_zero hQ₁0, ?_⟩
  simp only [List.map_cons, List.map_nil]
  rw [TauCeti.isRegular_cons_iff_isRegular_quotient]
  refine ⟨?_, ?_⟩
  · intro x y hxy
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hmem : Q₂ * (a - b) ∈ Ideal.span ({Q₁} : Set (MvPolynomial σ K)) := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_sub, mul_sub, sub_eq_zero]
      exact hxy
    rw [Ideal.mem_span_singleton] at hmem
    have hdvd : Q₁ ∣ a - b := dvd_of_isRelPrime_of_dvd_mul hQ₁0 hcop hmem
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero] at hdvd
    exact hdvd
  · simp only [List.map_nil]
    have hproper : Ideal.span ({Q₁, Q₂} : Set (MvPolynomial σ K)) ≠ ⊤ := by
      intro htop
      have h1 : (1 : MvPolynomial σ K) ∈ Ideal.span ({Q₁, Q₂} : Set (MvPolynomial σ K)) :=
        htop ▸ Submodule.mem_top
      have hle : Ideal.span ({Q₁, Q₂} : Set (MvPolynomial σ K)) ≤
          RingHom.ker MvPolynomial.constantCoeff := by
        rw [Ideal.span_le]
        intro f hf
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
        rcases hf with rfl | rfl
        · exact hQ₁_hom.constantCoeff_eq_zero (by omega)
        · exact hQ₂_hom.constantCoeff_eq_zero (by omega)
      have h0 : MvPolynomial.constantCoeff (1 : MvPolynomial σ K) = 0 := hle h1
      simp at h0
    have hproper' :
        Ideal.span ({Ideal.Quotient.mk (Ideal.span {Q₁}) Q₂} :
          Set (MvPolynomial σ K ⧸ Ideal.span {Q₁})) ≠ ⊤ := by
      intro htop
      apply hproper
      rw [Ideal.eq_top_iff_one] at htop ⊢
      have hmap : Ideal.span ({Ideal.Quotient.mk (Ideal.span {Q₁}) Q₂} : Set _) =
          (Ideal.span ({Q₂} : Set (MvPolynomial σ K))).map (Ideal.Quotient.mk (Ideal.span {Q₁}))
            := by
        rw [Ideal.map_span, Set.image_singleton]
      rw [hmap] at htop
      have hcomap : (1 : MvPolynomial σ K) ∈
          ((Ideal.span ({Q₂} : Set (MvPolynomial σ K))).map
            (Ideal.Quotient.mk (Ideal.span {Q₁}))).comap
            (Ideal.Quotient.mk (Ideal.span {Q₁})) :=
        Ideal.mem_comap.mpr htop
      rw [Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, Ideal.mk_ker,
        sup_comm, ← Ideal.span_union, Set.singleton_union] at hcomap
      exact hcomap
    have : Nontrivial
        ((MvPolynomial σ K ⧸ Ideal.span {Q₁}) ⧸
          Ideal.span {Ideal.Quotient.mk (Ideal.span {Q₁}) Q₂}) :=
      Ideal.Quotient.nontrivial_iff.mpr hproper'
    exact RingTheory.Sequence.IsRegular.nil _ _

end RegularSequence

section CohenMacaulayAndUnmixedness

/-- Every quotient of a regular ring by the ideal of a weakly regular sequence is Cohen–Macaulay
(`[Eis95, Prop. 18.13]`). -/
theorem isCohenMacaulay_quotient_of_isWeaklyRegular {R : Type u} [CommRing R] [IsRegularRing R]
    {rs : List R} (hreg : RingTheory.Sequence.IsWeaklyRegular R rs) :
    TauCeti.Ring.IsCohenMacaulay (R ⧸ Ideal.ofList rs) := by
  set I := Ideal.ofList rs
  refine TauCeti.Ring.isCohenMacaulay_iff_forall_localization.mpr fun q hq ↦ ?_
  let p : Ideal R := q.comap (Ideal.Quotient.mk I)
  have : p.IsPrime := hq.comap (Ideal.Quotient.mk I)
  have hIp : I ≤ p := by
    intro x hx
    change Ideal.Quotient.mk I x ∈ q
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]
    exact q.zero_mem
  let Rp := Localization.AtPrime p
  have : IsRegularLocalRing Rp := isRegularRing_iff.mp ‹_› p
  let J : Ideal Rp := I.map (algebraMap R Rp)
  let B := Rp ⧸ J
  have hsub : Algebra.algebraMapSubmonoid (R ⧸ I) p.primeCompl = q.primeCompl := by
    ext x
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    simp only [Algebra.algebraMapSubmonoid, Submonoid.mem_map, Ideal.mem_primeCompl_iff,
      Ideal.Quotient.algebraMap_eq, Ideal.mem_comap, p]
    exact ⟨by rintro ⟨y, hy, heq⟩; rwa [← heq], fun hr ↦ ⟨r, hr, rfl⟩⟩
  have hloc_sub : IsLocalization (Algebra.algebraMapSubmonoid (R ⧸ I) p.primeCompl) B :=
    inferInstance
  have : IsLocalization q.primeCompl B := hsub ▸ hloc_sub
  have : IsLocalRing B := IsLocalization.AtPrime.isLocalRing B q
  have hreg_loc : RingTheory.Sequence.IsRegular Rp (rs.map (algebraMap R Rp)) :=
    hreg.isRegular_of_isLocalization_of_mem Rp p (fun r hr ↦ hIp (Ideal.subset_span hr))
  have hcm_mod : Module.IsCohenMacaulay Rp
      (Rp ⧸ (Ideal.ofList (rs.map (algebraMap R Rp)) • (⊤ : Submodule Rp Rp))) :=
    (Module.isCohenMacaulay_quotient_ofList_smul_iff _ hreg_loc).mpr
      TauCeti.IsRegularLocalRing.isCohenMacaulay
  have hJ_eq : (Ideal.ofList (rs.map (algebraMap R Rp)) • (⊤ : Submodule Rp Rp)) = J := by
    rw [← Ideal.map_ofList, Ideal.smul_eq_mul, Ideal.mul_top]
  let eJ : (Rp ⧸ (Ideal.ofList (rs.map (algebraMap R Rp)) • (⊤ : Submodule Rp Rp))) ≃ₗ[Rp] B :=
    (Ideal.quotientEquivAlgOfEq Rp hJ_eq).toLinearEquiv
  have hcm_RpB : Module.IsCohenMacaulay Rp B := eJ.isCohenMacaulay_iff.mp hcm_mod
  have hcm_BB : Module.IsCohenMacaulay B B :=
    (Module.isCohenMacaulay_iff_isCohenMacaulay_of_surjective (R := Rp) (T := B)
      Ideal.Quotient.mk_surjective).mp hcm_RpB
  exact (IsLocalization.AtPrime.isCohenMacaulay_self_iff q B).mp hcm_BB

/-- **Proposition 3.3 (Cohen–Macaulayness [Eis95, Prop. 18.13])**
(, `alg-geom.tex:32-40`):
if `Q₁, Q₂ ∈ S_2` (`S = MvPolynomial σ K` with `σ` finite) have no common factors, then the
quotient ring `S ⧸ (Q₁, Q₂)` is Cohen–Macaulay. -/
theorem isCohenMacaulay_quotient_pair_quadForms {σ K : Type*} [Field K] [Finite σ]
    {Q₁ Q₂ : MvPolynomial σ K} (hQ₁ : Q₁ ∈ quadForms σ K) (hQ₂ : Q₂ ∈ quadForms σ K)
    (hcop : IsRelPrime Q₁ Q₂) :
    TauCeti.Ring.IsCohenMacaulay (MvPolynomial σ K ⧸ Ideal.span ({Q₁, Q₂} : Set _)) := by
  have hreg := (coprime_quadForms_isRegular hQ₁ hQ₂ hcop).toIsWeaklyRegular
  rw [← ofList_pair_eq_span]
  exact isCohenMacaulay_quotient_of_isWeaklyRegular hreg

private lemma ideal_colon_univ {R : Type*} [CommSemiring R] (I : Ideal R) :
    I.colon (Set.univ : Set R) = I := by
  ext r
  simp

private lemma ideal_associatedPrimes_eq_module {R : Type*} [CommRing R] (I : Ideal R) :
    I.associatedPrimes = associatedPrimes R (R ⧸ I) := by
  ext p
  simp only [Submodule.AssociatePrimes.mem_iff, AssociatedPrimes.mem_iff, IsAssociatedPrime,
    Submodule.isAssociatedPrime_def]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨Ideal.Quotient.mk I x, congrArg Ideal.radical ?_⟩
    ext r
    simp only [Submodule.mem_colon_singleton, Submodule.mem_bot, smul_eq_mul, Algebra.smul_def,
      Ideal.Quotient.algebraMap_eq]
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]
  · rintro ⟨y, rfl⟩
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    refine ⟨x, congrArg Ideal.radical ?_⟩
    ext r
    simp only [Submodule.mem_colon_singleton, Submodule.mem_bot, smul_eq_mul, Algebra.smul_def,
      Ideal.Quotient.algebraMap_eq]
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]

/-- In a regular ring `R`, the ideal `I = Ideal.ofList rs` of any weakly regular sequence `rs` is
unmixed (`I.associatedPrimes = I.minimalPrimes`) and equidimensional of codimension `rs.length`
(`∀ p ∈ I.minimalPrimes, p.height = rs.length`). -/
theorem associatedPrimes_eq_minimalPrimes_and_height_of_isWeaklyRegular
    {R : Type u} [CommRing R] [IsRegularRing R] {rs : List R}
    (hreg : RingTheory.Sequence.IsWeaklyRegular R rs) :
    (Ideal.ofList rs).associatedPrimes = (Ideal.ofList rs).minimalPrimes ∧
      ∀ p ∈ (Ideal.ofList rs).minimalPrimes, p.height = rs.length := by
  set I := Ideal.ofList rs
  have hann : Module.annihilator R (R ⧸ I) = I := I.annihilator_quotient
  have hmin_sub : I.minimalPrimes ⊆ I.associatedPrimes := by
    rw [ideal_associatedPrimes_eq_module]
    simpa [hann] using
      Module.associatedPrimes.minimalPrimes_annihilator_subset_associatedPrimes R (R ⧸ I)
  have hkey : ∀ p ∈ I.associatedPrimes, p ∈ I.minimalPrimes ∧ p.height = rs.length := by
    intro p hp_ass
    rw [ideal_associatedPrimes_eq_module] at hp_ass
    have hp_prime : p.IsPrime := (AssociatedPrimes.mem_iff.mp hp_ass).isPrime
    have hIp : I ≤ p := by
      have hle := (AssociatedPrimes.mem_iff.mp hp_ass).annihilator_le
      simpa [Submodule.annihilator_top, hann] using hle
    let Rp := Localization.AtPrime p
    have : IsRegularLocalRing Rp := isRegularRing_iff.mp ‹_› p
    let Mp := LocalizedModule p.primeCompl (R ⧸ I)
    have hmax_comap : (IsLocalRing.maximalIdeal Rp).comap (algebraMap R Rp) = p :=
      IsLocalization.AtPrime.under_maximalIdeal Rp p
    have hmax_ass : IsLocalRing.maximalIdeal Rp ∈ associatedPrimes Rp Mp := by
      open Module.associatedPrimes in
      have hpre := preimage_comap_associatedPrimes_eq_associatedPrimes_of_isLocalizedModule
        p.primeCompl Rp (LocalizedModule.mkLinearMap p.primeCompl (R ⧸ I))
      rw [← hpre]
      simpa [Set.mem_preimage, hmax_comap] using hp_ass
    have hreg_loc : RingTheory.Sequence.IsRegular Rp (rs.map (algebraMap R Rp)) :=
      hreg.isRegular_of_isLocalization_of_mem Rp p (fun r hr ↦ hIp (Ideal.subset_span hr))
    let J : Ideal Rp := I.map (algebraMap R Rp)
    have hJ_eq : (Ideal.ofList (rs.map (algebraMap R Rp)) • (⊤ : Submodule Rp Rp)) = J := by
      rw [← Ideal.map_ofList, Ideal.smul_eq_mul, Ideal.mul_top]
    have := IsLocalization.linearMap_compatibleSMul p.primeCompl Rp
    let eLoc : (Rp ⧸ I.localized' Rp p.primeCompl (Algebra.linearMap R Rp)) ≃ₗ[Rp] Mp :=
      (IsLocalizedModule.linearEquiv p.primeCompl
        (I.toLocalizedQuotient' Rp p.primeCompl (Algebra.linearMap R Rp))
        (LocalizedModule.mkLinearMap p.primeCompl (R ⧸ I))).restrictScalars Rp
    let eJ : (Rp ⧸ J) ≃ₗ[Rp] Mp :=
      (Submodule.quotEquivOfEq J _ (Ideal.localized'_eq_map Rp p.primeCompl I).symm).trans eLoc
    let eQ :
        (Rp ⧸ (Ideal.ofList (rs.map (algebraMap R Rp)) • (⊤ : Submodule Rp Rp))) ≃ₗ[Rp] Mp :=
      (Ideal.quotientEquivAlgOfEq Rp hJ_eq).toLinearEquiv.trans eJ
    have hcm_Q : Module.IsCohenMacaulay Rp
        (Rp ⧸ (Ideal.ofList (rs.map (algebraMap R Rp)) • (⊤ : Submodule Rp Rp))) :=
      (Module.isCohenMacaulay_quotient_ofList_smul_iff _ hreg_loc).mpr
        TauCeti.IsRegularLocalRing.isCohenMacaulay
    have hcm_Mp : Module.IsCohenMacaulay Rp Mp := eQ.isCohenMacaulay_iff.mp hcm_Q
    have hmax_min : IsLocalRing.maximalIdeal Rp ∈ (Module.annihilator Rp Mp).minimalPrimes := by
      rw [← hcm_Mp.associatedPrimes_eq_minimalPrimes]
      exact hmax_ass
    have hann_Mp : Module.annihilator Rp Mp = J := by
      calc
        Module.annihilator Rp Mp = Module.annihilator Rp (Rp ⧸ J) := by
          ext r
          simp [Module.mem_annihilator, eJ.symm.forall_congr_left, ← map_smul]
        _ = J := J.annihilator_quotient
    rw [hann_Mp] at hmax_min
    have hp_min : p ∈ I.minimalPrimes := by
      refine ⟨⟨hp_prime, hIp⟩, fun p₀ ⟨hp₀_prime, hIp₀⟩ hp₀p ↦ ?_⟩
      have hdisj : Disjoint (p.primeCompl : Set R) (p₀ : Set R) :=
        Set.disjoint_left.mpr fun _ hxp hxp₀ ↦ hxp (hp₀p hxp₀)
      have hp₀_map_prime : (p₀.map (algebraMap R Rp)).IsPrime :=
        IsLocalization.isPrime_of_isPrime_disjoint p.primeCompl Rp p₀ hp₀_prime hdisj
      have hJp₀ : J ≤ p₀.map (algebraMap R Rp) := Ideal.map_mono hIp₀
      have hp₀_le_max : p₀.map (algebraMap R Rp) ≤ IsLocalRing.maximalIdeal Rp :=
        IsLocalRing.le_maximalIdeal hp₀_map_prime.ne_top
      have hmap_eq : IsLocalRing.maximalIdeal Rp ≤ p₀.map (algebraMap R Rp) :=
        hmax_min.2 ⟨hp₀_map_prime, hJp₀⟩ hp₀_le_max
      have hcomap_eq : (p₀.map (algebraMap R Rp)).under R =
          (IsLocalRing.maximalIdeal Rp).under R :=
        congrArg (Ideal.under R) (le_antisymm hp₀_le_max hmap_eq)
      rw [IsLocalization.under_map_of_isPrime_disjoint p.primeCompl Rp hp₀_prime hdisj,
        IsLocalization.AtPrime.under_maximalIdeal Rp p] at hcomap_eq
      exact hcomap_eq.ge
    have hsupp0 : Module.supportDim Rp Mp = 0 := by
      have h := hcm_Mp.ringKrullDim_quotient_eq_supportDim (AssociatedPrimes.mem_iff.mp hmax_ass)
      let := Ideal.Quotient.field (IsLocalRing.maximalIdeal Rp)
      rw [ringKrullDim_eq_zero_of_field] at h
      exact h.symm
    have hsupp_Q : Module.supportDim Rp
        (Rp ⧸ (Ideal.ofList (rs.map (algebraMap R Rp)) • (⊤ : Submodule Rp Rp))) = 0 := by
      rw [Module.supportDim_eq_of_equiv eQ, hsupp0]
    have hdim_add := Module.supportDim_add_length_eq_supportDim_of_isRegular
      (rs.map (algebraMap R Rp)) hreg_loc
    rw [hsupp_Q, zero_add, List.length_map, Module.supportDim_self_eq_ringKrullDim,
      IsLocalization.AtPrime.ringKrullDim_eq_height p Rp] at hdim_add
    have hht : p.height = rs.length := by exact_mod_cast hdim_add.symm
    exact ⟨hp_min, hht⟩
  refine ⟨Set.Subset.antisymm (fun p hp ↦ (hkey p hp).1) hmin_sub,
    fun p hp ↦ (hkey p (hmin_sub hp)).2⟩

/-- **Corollary 3.4 (Unmixedness and Equidimensionality)**
(, `alg-geom.tex:45-54`):
if `Q₁, Q₂ ∈ S_2` (`S = MvPolynomial σ K` with `σ` finite) have no common factors and
`I = (Q₁, Q₂)` has irredundant primary decomposition `t`, then:
1. every associated prime of `I` is a minimal prime (`I.associatedPrimes = I.minimalPrimes`), and
   `q ↦ q.radical` bijects `t` onto `I.minimalPrimes`,
2. every minimal prime `p` of `I` has height `2` (`p.height = 2`). -/
theorem unmixed_and_height_two_of_coprime_quadForms {σ K : Type*} [Field K] [Finite σ]
    {Q₁ Q₂ : MvPolynomial σ K} (hQ₁ : Q₁ ∈ quadForms σ K) (hQ₂ : Q₂ ∈ quadForms σ K)
    (hcop : IsRelPrime Q₁ Q₂) :
    let I := Ideal.span ({Q₁, Q₂} : Set (MvPolynomial σ K))
    I.associatedPrimes = I.minimalPrimes ∧
      (∀ p ∈ I.minimalPrimes, p.height = 2) ∧
      (∀ {t : Finset (Ideal (MvPolynomial σ K))}, I.IsMinimalPrimaryDecomposition t →
        Set.InjOn Ideal.radical (t : Set (Ideal (MvPolynomial σ K))) ∧
          Ideal.radical '' (t : Set (Ideal (MvPolynomial σ K))) = I.minimalPrimes ∧
          ∀ q ∈ t, q.radical ∈ I.minimalPrimes ∧ q.radical.height = 2) := by
  have hreg := (coprime_quadForms_isRegular hQ₁ hQ₂ hcop).toIsWeaklyRegular
  obtain ⟨hass, hht⟩ := associatedPrimes_eq_minimalPrimes_and_height_of_isWeaklyRegular hreg
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, ofList_pair_eq_span] at hass hht
  refine ⟨hass, hht, fun {t} ht ↦ ?_⟩
  have hinj : Set.InjOn Ideal.radical (t : Set (Ideal (MvPolynomial σ K))) := by
    simpa [ideal_colon_univ] using ht.injOn
  have himg : Ideal.radical '' (t : Set (Ideal (MvPolynomial σ K))) =
      (Ideal.span ({Q₁, Q₂} : Set _)).minimalPrimes := by
    have h := ht.image_radical_eq_associated_primes
    simpa [ideal_colon_univ, hass] using h
  refine ⟨hinj, himg, fun q hq ↦ ?_⟩
  have hq_min : q.radical ∈ (Ideal.span ({Q₁, Q₂} : Set _)).minimalPrimes := by
    rw [← himg]
    exact Set.mem_image_of_mem _ hq
  exact ⟨hq_min, hht _ hq_min⟩

end CohenMacaulayAndUnmixedness

section PrimaryMultiplicityAndHomogeneity

/-- **Multiplicity of a prime in a primary decomposition** (`m(𝔭)`, `alg-geom.tex:70-73`):
`primaryMultiplicity I p` is the length `length_{R_p}((R ⧸ I)_p)` of the localized quotient module
`LocalizedModule p.primeCompl (R ⧸ I)` over `Localization.AtPrime p`. -/
noncomputable def primaryMultiplicity {R : Type*} [CommRing R] (I p : Ideal R) [p.IsPrime] : ℕ∞ :=
  Module.length (Localization.AtPrime p) (LocalizedModule p.primeCompl (R ⧸ I))

/-- `primaryMultiplicity I p` agrees with the length of
`Localization.AtPrime p ⧸ I.map (algebraMap R (Localization.AtPrime p))`. -/
theorem primaryMultiplicity_eq_length_quotient_map {R : Type*} [CommRing R] (I p : Ideal R)
    [p.IsPrime] :
    primaryMultiplicity I p =
      Module.length (Localization.AtPrime p)
        (Localization.AtPrime p ⧸ I.map (algebraMap R (Localization.AtPrime p))) := by
  have := IsLocalization.linearMap_compatibleSMul p.primeCompl (Localization.AtPrime p)
  let e := (IsLocalizedModule.linearEquiv p.primeCompl
    (I.toLocalizedQuotient' (Localization.AtPrime p) p.primeCompl
      (Algebra.linearMap R (Localization.AtPrime p)))
    (LocalizedModule.mkLinearMap p.primeCompl (R ⧸ I))).restrictScalars (Localization.AtPrime p)
  rw [primaryMultiplicity, ← e.length_eq, Ideal.localized'_eq_map]

/-- At any prime `p`, the prime ideal itself has `primaryMultiplicity p p = 1`. -/
@[simp]
theorem primaryMultiplicity_self {R : Type*} [CommRing R] (p : Ideal R) [p.IsPrime] :
    primaryMultiplicity p p = 1 :=
  Ideal.length_localizedModule_quotient_eq_one p

/-- For any ideal `I`, element `g`, and prime `p`, localizing the short exact sequence
`0 → R / (I : g) → R / I → R / (I + (g)) → 0` at `p` yields
`primaryMultiplicity I p = primaryMultiplicity (I : g) p + primaryMultiplicity (I ⊔ (g)) p`. -/
theorem primaryMultiplicity_eq_add_colon_sup {R : Type*} [CommRing R]
    (I p : Ideal R) [p.IsPrime] (g : R) :
    primaryMultiplicity I p =
      primaryMultiplicity (I.colon {g}) p + primaryMultiplicity (I ⊔ Ideal.span {g}) p := by
  set P := I.colon ({g} : Set R)
  set J := I ⊔ Ideal.span ({g} : Set R)
  let f : R ⧸ P →ₗ[R] R ⧸ I :=
    Submodule.liftQ P ((Ideal.Quotient.mkₐ R I).toLinearMap.comp (LinearMap.mulRight R g))
      (fun x hx ↦ by
        change Ideal.Quotient.mk I (x * g) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem]
        rw [Submodule.mem_colon_singleton, smul_eq_mul] at hx
        simpa [mul_comm] using hx)
  let π : R ⧸ I →ₗ[R] R ⧸ J := (Ideal.Quotient.factorₐ R (le_sup_left : I ≤ J)).toLinearMap
  have hf_inj : Function.Injective f := by
    intro x y hxy
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem,
      Submodule.mem_colon_singleton, smul_eq_mul, mul_comm, ← Ideal.Quotient.eq_zero_iff_mem,
      mul_sub, map_sub, sub_eq_zero]
    change Ideal.Quotient.mk I (a * g) = Ideal.Quotient.mk I (b * g) at hxy
    simpa [mul_comm] using hxy
  have hπ_surj : Function.Surjective π := Ideal.Quotient.factor_surjective le_sup_left
  have hexact : Function.Exact f π := by
    intro z
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
    constructor
    · intro h0
      have hyJ : y ∈ J := Ideal.Quotient.eq_zero_iff_mem.mp h0
      rw [Submodule.mem_sup] at hyJ
      obtain ⟨u, huI, v, hvG, huv⟩ := hyJ
      obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp hvG
      refine ⟨Ideal.Quotient.mk P a, ?_⟩
      change Ideal.Quotient.mk I (a * g) = Ideal.Quotient.mk I y
      rw [← huv, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr huI, zero_add, ha, mul_comm]
    · rintro ⟨w, hw⟩
      rw [← hw]
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective w
      change Ideal.Quotient.mk J (a * g) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      exact Submodule.mem_sup_right (Ideal.mem_span_singleton.mpr ⟨a, mul_comm a g⟩)
  let lf := LocalizedModule.map p.primeCompl f
  let lπ := LocalizedModule.map p.primeCompl π
  have hlf_inj : Function.Injective lf := LocalizedModule.map_injective p.primeCompl f hf_inj
  have hlπ_surj : Function.Surjective lπ := LocalizedModule.map_surjective p.primeCompl π hπ_surj
  have hlexact : Function.Exact lf lπ := by
    intro z
    induction z using LocalizedModule.induction_on with
    | h y s =>
      constructor
      · intro h0
        have h0' : LocalizedModule.mk (π y) s = LocalizedModule.mk (0 : R ⧸ J) (1 : p.primeCompl) :=
          by simpa [lπ] using h0
        obtain ⟨t, ht⟩ := LocalizedModule.mk_eq.mp h0'
        have hπ_ty : π (t.1 • y) = 0 := by simpa [Submonoid.smul_def] using ht
        obtain ⟨w, hw⟩ := (hexact (t.1 • y)).mp hπ_ty
        refine ⟨LocalizedModule.mk w (t * s), ?_⟩
        rw [LocalizedModule.map_mk, hw]
        exact LocalizedModule.mk_eq.mpr ⟨1, by simp [Submonoid.smul_def, smul_smul, mul_comm]⟩
      · rintro ⟨w, hw⟩
        rw [← hw]
        change (lπ.comp lf) w = 0
        rw [← LocalizedModule.map_comp,
          show π.comp f = 0 from LinearMap.ext fun x ↦ (hexact (f x)).mpr ⟨x, rfl⟩, map_zero]
        rfl
  exact Module.length_eq_add_of_exact lf lπ hlf_inj hlπ_surj hlexact

/-- If `¬ I ≤ p`, then `primaryMultiplicity I p = 0`. -/
theorem primaryMultiplicity_eq_zero_of_not_le {R : Type*} [CommRing R]
    {I p : Ideal R} [p.IsPrime] (hnot : ¬ I ≤ p) :
    primaryMultiplicity I p = 0 := by
  obtain ⟨s, hsI, hsp⟩ := Set.not_subset.mp hnot
  rw [primaryMultiplicity, Module.length_eq_zero_iff]
  refine ⟨fun x y ↦ ?_⟩
  induction x using LocalizedModule.induction_on with | h a u => ?_
  induction y using LocalizedModule.induction_on with | h b v => ?_
  refine LocalizedModule.mk_eq.mpr ⟨⟨s, hsp⟩, ?_⟩
  obtain ⟨a', rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨b', rfl⟩ := Ideal.Quotient.mk_surjective b
  have hkill (z : R) : s • Ideal.Quotient.mk I z = 0 := by
    rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mul_mem_right z I hsI
  simp [Submonoid.smul_def, smul_comm, hkill]

/-- If `q ∈ t` is the `p`-primary component of `I` at a minimal prime
`p = q.radical ∈ I.minimalPrimes` in an irredundant primary decomposition `t`, then
`q = (I R_p).comap (algebraMap R R_p)` and `I R_p = q R_p`, so
`primaryMultiplicity I p = primaryMultiplicity q p`. -/
theorem minimalPrimaryComponent_eq_comap_map_localization {R : Type*} [CommRing R]
    {I : Ideal R} {t : Finset (Ideal R)} (ht : I.IsMinimalPrimaryDecomposition t)
    {q : Ideal R} (hq : q ∈ t) (hp_min : q.radical ∈ I.minimalPrimes) :
    have : q.radical.IsPrime := hp_min.1.1
    let p := q.radical
    q = (I.map (algebraMap R (Localization.AtPrime p))).comap
          (algebraMap R (Localization.AtPrime p)) ∧
      I.map (algebraMap R (Localization.AtPrime p)) =
        q.map (algebraMap R (Localization.AtPrime p)) ∧
      primaryMultiplicity I p = primaryMultiplicity q p := by
  classical
  have : q.radical.IsPrime := hp_min.1.1
  set p := q.radical
  let Rp := Localization.AtPrime p
  have hnot_le : ∀ r ∈ t.erase q, ¬ r.radical ≤ p := by
    intro r hr hle
    obtain ⟨hr_ne, hrt⟩ := Finset.mem_erase.mp hr
    have hr_prime : r.radical.IsPrime := by
      simpa [ideal_colon_univ] using (ht.primary hrt).isPrime_radical_colon
    have hIr : I ≤ r.radical := ht.inf_eq.symm.trans_le ((Finset.inf_le hrt).trans Ideal.le_radical)
    have hp_le : p ≤ r.radical := hp_min.2 ⟨hr_prime, hIr⟩ hle
    have hrad_eq : r.radical = q.radical := le_antisymm hle hp_le
    have hinj : Set.InjOn Ideal.radical (t : Set (Ideal R)) := by
      simpa [ideal_colon_univ] using ht.injOn
    exact hr_ne (hinj hrt hq hrad_eq)
  have hex_s : ∀ r : Ideal R, ∃ s : R, r ∈ t.erase q → s ∈ r ∧ s ∉ p := by
    intro r
    by_cases hr : r ∈ t.erase q
    · obtain ⟨u, hur, hup⟩ := Set.not_subset.mp (hnot_le r hr)
      obtain ⟨k, hk⟩ := Ideal.mem_radical_iff.mp hur
      exact ⟨u ^ k, fun _ ↦ ⟨hk,
        fun hpow ↦ hup (Ideal.IsPrime.mem_of_pow_mem inferInstance k hpow)⟩⟩
    · exact ⟨1, fun h ↦ absurd h hr⟩
  choose s_fn hs_fn using hex_s
  let S_prod : R := ∏ r ∈ t.erase q, s_fn r
  have hS_not_mem : S_prod ∉ p := by
    intro hmem
    obtain ⟨r, hr, hsr⟩ := (Ideal.IsPrime.prod_mem_iff (p := p)).mp hmem
    exact (hs_fn r hr).2 hsr
  have hS_mul_mem : ∀ x ∈ q, S_prod * x ∈ I := by
    intro x hx
    rw [← ht.inf_eq, Submodule.mem_finsetInf]
    intro r hrt
    dsimp only [id]
    by_cases hrq : r = q
    · rw [hrq]; exact Ideal.mul_mem_left q S_prod hx
    · have hr_er : r ∈ t.erase q := Finset.mem_erase.mpr ⟨hrq, hrt⟩
      obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem s_fn hr_er
      change (∏ i ∈ t.erase q, s_fn i) * x ∈ r
      rw [hc, mul_assoc]
      exact Ideal.mul_mem_right (c * x) r (hs_fn r hr_er).1
  have hq_comap : q = (I.map (algebraMap R Rp)).comap (algebraMap R Rp) := by
    apply le_antisymm
    · intro x hx
      rw [Ideal.mem_comap, IsLocalization.algebraMap_mem_map_algebraMap_iff p.primeCompl Rp]
      exact ⟨S_prod, hS_not_mem, hS_mul_mem x hx⟩
    · intro x hx
      rw [Ideal.mem_comap, IsLocalization.algebraMap_mem_map_algebraMap_iff p.primeCompl Rp] at hx
      rcases hx with ⟨m, hm, hmx⟩
      have hmemq : m • x ∈ q := by
        rw [smul_eq_mul]
        exact (ht.inf_eq.symm.trans_le (Finset.inf_le hq)) hmx
      rcases (ht.primary hq).2 hmemq with hxq | ⟨n, hpow⟩
      · exact hxq
      · exfalso
        have hm_rad : m ∈ q.radical := ⟨n, by
          have h1 : m ^ n • (1 : R) ∈ q := hpow (Submodule.smul_mem_pointwise_smul 1 _ ⊤ trivial)
          simpa using h1⟩
        exact hm hm_rad
  have hmap_eq : I.map (algebraMap R Rp) = q.map (algebraMap R Rp) := by
    apply le_antisymm
    · exact Ideal.map_mono (ht.inf_eq.symm.trans_le (Finset.inf_le hq))
    · rw [hq_comap]
      exact Ideal.map_comap_le
  refine ⟨hq_comap, hmap_eq, ?_⟩
  rw [primaryMultiplicity_eq_length_quotient_map, primaryMultiplicity_eq_length_quotient_map,
    hmap_eq]

/-- **Remark 3.5 (Bounds on `m(𝔭)`)** (,
`alg-geom.tex:74-76`): for any minimal prime `p` of `I` in a Noetherian ring `R`,
`1 ≤ primaryMultiplicity I p` and `primaryMultiplicity I p < ⊤`. -/
theorem one_le_and_lt_top_primaryMultiplicity {R : Type*} [CommRing R] [IsNoetherianRing R]
    {I p : Ideal R} (hp : p ∈ I.minimalPrimes) :
    have : p.IsPrime := hp.1.1
    1 ≤ primaryMultiplicity I p ∧ primaryMultiplicity I p < ⊤ := by
  have : p.IsPrime := hp.1.1
  change 1 ≤ primaryMultiplicity I p ∧ primaryMultiplicity I p < ⊤
  let Rp := Localization.AtPrime p
  let J : Ideal Rp := I.map (algebraMap R Rp)
  rw [primaryMultiplicity_eq_length_quotient_map]
  have hJ_le : J ≤ IsLocalRing.maximalIdeal Rp := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal]
    exact Ideal.map_mono hp.1.2
  have hJ_ne_top : J ≠ ⊤ :=
    ne_top_of_le_ne_top (IsLocalRing.maximalIdeal.isMaximal Rp).ne_top hJ_le
  have hJ_rad : J.radical = IsLocalRing.maximalIdeal Rp := by
    apply le_antisymm
    · rw [← (IsLocalRing.maximalIdeal.isMaximal Rp).isPrime.radical]
      exact Ideal.radical_mono hJ_le
    · rw [Ideal.radical_eq_sInf]
      refine le_sInf ?_
      rintro P' ⟨hJP', hP'_prime⟩
      have hP'_le : P' ≤ IsLocalRing.maximalIdeal Rp :=
        IsLocalRing.le_maximalIdeal hP'_prime.ne_top
      have : P'.IsPrime := hP'_prime
      have hcomap_prime : (P'.comap (algebraMap R Rp)).IsPrime :=
        hP'_prime.comap (algebraMap R Rp)
      have hI_le : I ≤ P'.comap (algebraMap R Rp) :=
        Ideal.le_comap_of_map_le hJP'
      have hle_p : P'.comap (algebraMap R Rp) ≤ p :=
        (Ideal.comap_mono hP'_le).trans_eq (IsLocalization.AtPrime.under_maximalIdeal Rp p)
      have hp_le_comap : p ≤ P'.comap (algebraMap R Rp) :=
        hp.2 ⟨hcomap_prime, hI_le⟩ hle_p
      have hcomap_eq : P'.comap (algebraMap R Rp) = p := le_antisymm hle_p hp_le_comap
      have hmap_eq : (P'.comap (algebraMap R Rp)).map (algebraMap R Rp) = P' :=
        IsLocalization.map_under p.primeCompl Rp P'
      rw [← hmap_eq, hcomap_eq, Localization.AtPrime.map_eq_maximalIdeal]
  have hfin : IsFiniteLength Rp (Rp ⧸ J) :=
    J.isFiniteLength_quotient_of_isMaximal_radical
      (hJ_rad ▸ IsLocalRing.maximalIdeal.isMaximal Rp)
  have : Nontrivial (Rp ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr hJ_ne_top
  refine ⟨?_, lt_top_iff_ne_top.mpr (Module.length_ne_top_iff.mpr hfin)⟩
  rw [Order.one_le_iff_ne_zero]
  exact mt Module.length_eq_zero_iff.mp (not_subsingleton (Rp ⧸ J))

/-- **Remark 3.5 (`m(𝔭_i) = 1 ↔ 𝔮_i = 𝔭_i`)** (,
`alg-geom.tex:76-84`): for `q ∈ t` in an irredundant primary decomposition of `I` with minimal
prime `p = q.radical ∈ I.minimalPrimes`, `primaryMultiplicity I p = 1` if and only if `q = p`. -/
theorem primaryMultiplicity_eq_one_iff_eq_radical {R : Type*} [CommRing R]
    {I : Ideal R} {t : Finset (Ideal R)} (ht : I.IsMinimalPrimaryDecomposition t)
    {q : Ideal R} (hq : q ∈ t) (hp_min : q.radical ∈ I.minimalPrimes) :
    have : q.radical.IsPrime := hp_min.1.1
    primaryMultiplicity I q.radical = 1 ↔ q = q.radical := by
  have : q.radical.IsPrime := hp_min.1.1
  change primaryMultiplicity I q.radical = 1 ↔ q = q.radical
  set p := q.radical
  let Rp := Localization.AtPrime p
  obtain ⟨hq_comap, hmap_eq, _⟩ := minimalPrimaryComponent_eq_comap_map_localization ht hq hp_min
  rw [primaryMultiplicity_eq_length_quotient_map, Module.length_eq_one_iff,
    isSimpleModule_iff_isCoatom, ← Ideal.isMaximal_def]
  constructor
  · intro hmax
    have hJ_eq : I.map (algebraMap R Rp) = IsLocalRing.maximalIdeal Rp :=
      IsLocalRing.eq_maximalIdeal hmax
    have hqp : q = p := by
      calc
        q = (I.map (algebraMap R Rp)).comap (algebraMap R Rp) := hq_comap
        _ = (IsLocalRing.maximalIdeal Rp).comap (algebraMap R Rp) := by rw [hJ_eq]
        _ = p := IsLocalization.AtPrime.under_maximalIdeal Rp p
    exact hqp
  · intro hqp
    have hq_map : q.map (algebraMap R Rp) = IsLocalRing.maximalIdeal Rp := by
      have h1 : q.map (algebraMap R Rp) = p.map (algebraMap R Rp) := congrArg _ hqp
      rw [h1]
      exact Localization.AtPrime.map_eq_maximalIdeal
    rw [hmap_eq, hq_map]
    exact IsLocalRing.maximalIdeal.isMaximal Rp

/-- **Remark 3.5 (Radical criterion via primary multiplicities)**
(, `alg-geom.tex:79-84`):
for an unmixed ideal `I` (`I.associatedPrimes = I.minimalPrimes`) in a Noetherian ring `R`, `I` is
radical if and only if `primaryMultiplicity I p = 1` for every minimal prime
`p ∈ I.minimalPrimes`. -/
theorem isRadical_iff_forall_primaryMultiplicity_eq_one {R : Type*} [CommRing R]
    [IsNoetherianRing R] {I : Ideal R} (hunm : I.associatedPrimes = I.minimalPrimes) :
    I.IsRadical ↔ ∀ (p : Ideal R) (hp : p ∈ I.minimalPrimes),
      have : p.IsPrime := hp.1.1
      primaryMultiplicity I p = 1 := by
  obtain ⟨t, ht⟩ :=
    Submodule.IsLasker.exists_isMinimalPrimaryDecomposition (Submodule.isLasker R R) I
  have himg : Ideal.radical '' (t : Set (Ideal R)) = I.minimalPrimes := by
    have h := ht.image_radical_eq_associated_primes
    simpa [ideal_colon_univ, hunm] using h
  constructor
  · intro hrad p hp
    have : p.IsPrime := hp.1.1
    change primaryMultiplicity I p = 1
    let Rp := Localization.AtPrime p
    rw [primaryMultiplicity_eq_length_quotient_map]
    have hJ_rad : (I.map (algebraMap R Rp)).IsRadical := by
      intro z ⟨n, hn⟩
      obtain ⟨x, s, rfl⟩ := IsLocalization.exists_mk'_eq p.primeCompl z
      rw [← IsLocalization.mk'_pow, IsLocalization.mk'_mem_map_algebraMap_iff] at hn
      obtain ⟨t, ht, htx⟩ := hn
      rw [IsLocalization.mk'_mem_map_algebraMap_iff]
      rcases n with _ | n
      · rw [pow_zero, mul_one] at htx
        exact ⟨t, ht, Ideal.mul_mem_right x I htx⟩
      · refine ⟨t, ht, hrad ⟨n + 1, ?_⟩⟩
        have hpow : (t * x) ^ (n + 1) = t ^ n * (t * x ^ (n + 1)) := by ring
        rw [hpow]
        exact Ideal.mul_mem_left I (t ^ n) htx
    have hJ_le : I.map (algebraMap R Rp) ≤ IsLocalRing.maximalIdeal Rp := by
      rw [← Localization.AtPrime.map_eq_maximalIdeal]
      exact Ideal.map_mono hp.1.2
    have hmax_le : IsLocalRing.maximalIdeal Rp ≤ (I.map (algebraMap R Rp)).radical := by
      rw [Ideal.radical_eq_sInf]
      refine le_sInf ?_
      rintro P' ⟨hJP', hP'_prime⟩
      have hP'_le : P' ≤ IsLocalRing.maximalIdeal Rp :=
        IsLocalRing.le_maximalIdeal hP'_prime.ne_top
      have : P'.IsPrime := hP'_prime
      have hle_p : P'.under R ≤ p :=
        (Ideal.comap_mono hP'_le).trans_eq (IsLocalization.AtPrime.under_maximalIdeal Rp p)
      have hp_le : p ≤ P'.under R :=
        hp.2 ⟨hP'_prime.comap _, Ideal.le_comap_of_map_le hJP'⟩ hle_p
      have hcomap_eq : P'.under R = p := le_antisymm hle_p hp_le
      rw [← IsLocalization.map_under p.primeCompl Rp P', hcomap_eq,
        Localization.AtPrime.map_eq_maximalIdeal]
    have hJ_eq : I.map (algebraMap R Rp) = IsLocalRing.maximalIdeal Rp := by
      rw [← hJ_rad.radical]
      exact le_antisymm (hJ_rad.radical.symm ▸ hJ_le) hmax_le
    rw [hJ_eq]
    exact Ideal.length_quotient_eq_one _
  · intro hall
    have hqt_rad : ∀ q ∈ t, q = Ideal.radical q := by
      intro (q : Ideal R) hq
      have hq_min : q.radical ∈ I.minimalPrimes := by
        rw [← himg]
        exact Set.mem_image_of_mem _ hq
      have : q.radical.IsPrime := hq_min.1.1
      exact (primaryMultiplicity_eq_one_iff_eq_radical ht hq hq_min).mp (hall q.radical hq_min)
    have hI_eq : I = t.inf (fun q : Ideal R ↦ q.radical) := by
      rw [← ht.inf_eq]
      exact Finset.inf_congr rfl fun (q : Ideal R) hq ↦ hqt_rad q hq
    rw [hI_eq]
    intro x hx
    rw [Submodule.mem_finsetInf]
    intro (q : Ideal R) hq
    have hle : t.inf (fun q : Ideal R ↦ q.radical) ≤ q.radical := Finset.inf_le hq
    have hrad_le := Ideal.radical_mono hle
    rw [Ideal.radical_idem] at hrad_le
    exact hrad_le hx

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- Every minimal prime of a homogeneous ideal in `MvPolynomial σ K` is homogeneous. -/
theorem isHomogeneous_of_mem_minimalPrimes {σ K : Type*} [CommRing K]
    {I p : Ideal (MvPolynomial σ K)}
    (hI : I.IsHomogeneous (homogeneousSubmodule σ K)) (hp : p ∈ I.minimalPrimes) :
    p.IsHomogeneous (homogeneousSubmodule σ K) := by
  have : p.IsPrime := hp.1.1
  let p_hom := (p.homogeneousCore (homogeneousSubmodule σ K)).toIdeal
  have hp_hom_prime : p_hom.IsPrime := Ideal.IsPrime.homogeneousCore inferInstance
  have hI_le : I ≤ p_hom := by
    rw [← hI.toIdeal_homogeneousCore_eq_self]
    exact Ideal.homogeneousCore_mono _ hp.1.2
  have hp_le : p ≤ p_hom :=
    hp.2 ⟨hp_hom_prime, hI_le⟩ (p.toIdeal_homogeneousCore_le _)
  have heq : p = p_hom := le_antisymm hp_le (p.toIdeal_homogeneousCore_le _)
  rw [heq]
  exact (p.homogeneousCore (homogeneousSubmodule σ K)).isHomogeneous

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- Every primary component `q ∈ t` in an irredundant primary decomposition of an unmixed
homogeneous ideal `I` in `MvPolynomial σ K` is homogeneous (`alg-geom.tex:121`). -/
theorem isHomogeneous_primary_of_unmixed {σ K : Type*} [CommRing K]
    {I : Ideal (MvPolynomial σ K)} (hI : I.IsHomogeneous (homogeneousSubmodule σ K))
    (hunm : I.associatedPrimes = I.minimalPrimes)
    {t : Finset (Ideal (MvPolynomial σ K))} (ht : I.IsMinimalPrimaryDecomposition t)
    {q : Ideal (MvPolynomial σ K)} (hq : q ∈ t) :
    q.IsHomogeneous (homogeneousSubmodule σ K) := by
  classical
  have himg : Ideal.radical '' (t : Set _) = I.minimalPrimes := by
    have h := ht.image_radical_eq_associated_primes
    simpa [ideal_colon_univ, hunm] using h
  have hq_min : q.radical ∈ I.minimalPrimes := by
    rw [← himg]
    exact Set.mem_image_of_mem _ hq
  set p := q.radical
  have : p.IsPrime := hq_min.1.1
  have hex_hom : ∀ r : Ideal (MvPolynomial σ K), ∃ d : ℕ, ∃ s : MvPolynomial σ K,
      r ∈ t.erase q → s.IsHomogeneous d ∧ s ∈ r ∧ s ∉ p := by
    intro r
    by_cases hr : r ∈ t.erase q
    · obtain ⟨hr_ne, hrt⟩ := Finset.mem_erase.mp hr
      have hr_min : r.radical ∈ I.minimalPrimes := by
        rw [← himg]
        exact Set.mem_image_of_mem _ hrt
      have hr_hom : r.radical.IsHomogeneous (homogeneousSubmodule σ K) :=
        isHomogeneous_of_mem_minimalPrimes hI hr_min
      have hnot_le : ¬ r.radical ≤ p := by
        intro hle
        have hp_le : p ≤ r.radical := hq_min.2 hr_min.1 hle
        have hinj : Set.InjOn Ideal.radical (t : Set (Ideal (MvPolynomial σ K))) := by
          simpa [ideal_colon_univ] using ht.injOn
        exact hr_ne (hinj hrt hq (le_antisymm hle hp_le))
      obtain ⟨y, hyr, hyp⟩ := Set.not_subset.mp hnot_le
      have hex_m : ∃ m ∈ Finset.range (y.totalDegree + 1), homogeneousComponent m y ∉ p := by
        by_contra! hall
        apply hyp
        rw [← sum_homogeneousComponent y]
        exact p.sum_mem hall
      obtain ⟨m, _, hm_not_p⟩ := hex_m
      have hm_in_r : homogeneousComponent m y ∈ r.radical := by
        have hproj := hr_hom m hyr
        have hkey : (GradedRing.proj (homogeneousSubmodule σ K) m y : MvPolynomial σ K) =
            homogeneousComponent m y :=
          MvPolynomial.decomposition.decompose'_apply y m
        rwa [← hkey]
      obtain ⟨k, hk⟩ := Ideal.mem_radical_iff.mp hm_in_r
      refine ⟨m * k, (homogeneousComponent m y) ^ k, fun _ ↦ ⟨?_, hk,
        fun hpow ↦ hm_not_p (Ideal.IsPrime.mem_of_pow_mem inferInstance k hpow)⟩⟩
      simpa [mul_comm] using (homogeneousComponent_isHomogeneous m y).pow k
    · exact ⟨0, 1, fun h ↦ absurd h hr⟩
  choose d_fn s_fn hs_fn using hex_hom
  let H : MvPolynomial σ K := ∏ r ∈ t.erase q, s_fn r
  let dH : ℕ := ∑ r ∈ t.erase q, d_fn r
  have hH_hom : H.IsHomogeneous dH := by
    dsimp only [H, dH]
    suffices ∀ s : Finset (Ideal (MvPolynomial σ K)),
        (∀ r ∈ s, (s_fn r).IsHomogeneous (d_fn r)) →
        (∏ r ∈ s, s_fn r).IsHomogeneous (∑ r ∈ s, d_fn r) from
      this (t.erase q) fun r hr ↦ (hs_fn r hr).1
    intro s hs
    induction s using Finset.induction_on with
    | empty => simp [isHomogeneous_one]
    | insert r s hrs ih =>
      rw [Finset.prod_insert hrs, Finset.sum_insert hrs]
      exact (hs r (Finset.mem_insert_self r s)).mul
        (ih fun r' hr' ↦ hs r' (Finset.mem_insert_of_mem hr'))
  have hH_not_p : H ∉ p := by
    intro hmem
    obtain ⟨r, hr, hsr⟩ := (Ideal.IsPrime.prod_mem_iff (p := p)).mp hmem
    exact (hs_fn r hr).2.2 hsr
  have hq_iff : ∀ x : MvPolynomial σ K, x ∈ q ↔ x * H ∈ I := by
    intro x
    constructor
    · intro hx
      rw [← ht.inf_eq, Submodule.mem_finsetInf]
      intro r hrt
      dsimp only [id]
      by_cases hrq : r = q
      · rw [hrq]; exact Ideal.mul_mem_right H q hx
      · have hr_er : r ∈ t.erase q := Finset.mem_erase.mpr ⟨hrq, hrt⟩
        obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem s_fn hr_er
        have hH_eq : x * H = (x * c) * s_fn r := by
          dsimp only [H]; rw [hc]; ring
        rw [hH_eq]
        exact Ideal.mul_mem_left r (x * c) (hs_fn r hr_er).2.1
    · intro hxH
      have hmemq : H • x ∈ q := by
        rw [smul_eq_mul, mul_comm]
        exact (ht.inf_eq.symm.trans_le (Finset.inf_le hq)) hxH
      rcases (ht.primary hq).2 hmemq with hxq | ⟨n, hpow⟩
      · exact hxq
      · exfalso
        have hH_rad : H ∈ q.radical := ⟨n, by
          have h1 : H ^ n • (1 : MvPolynomial σ K) ∈ q :=
            hpow (Submodule.smul_mem_pointwise_smul 1 _ ⊤ trivial)
          simpa using h1⟩
        exact hH_not_p hH_rad
  intro i x hx
  have hkey : (GradedRing.proj (homogeneousSubmodule σ K) i x : MvPolynomial σ K) =
      homogeneousComponent i x :=
    MvPolynomial.decomposition.decompose'_apply x i
  change (GradedRing.proj (homogeneousSubmodule σ K) i x : MvPolynomial σ K) ∈ q
  rw [hkey, hq_iff]
  have hxH : x * H ∈ I := (hq_iff x).mp hx
  have hcomp_I : homogeneousComponent (i + dH) (x * H) ∈ I := by
    have hproj : (GradedRing.proj (homogeneousSubmodule σ K) (i + dH) (x * H) :
        MvPolynomial σ K) ∈ I := hI (i + dH) hxH
    have hkey2 : (GradedRing.proj (homogeneousSubmodule σ K) (i + dH) (x * H) :
        MvPolynomial σ K) = homogeneousComponent (i + dH) (x * H) :=
      MvPolynomial.decomposition.decompose'_apply (x * H) (i + dH)
    rwa [hkey2] at hproj
  have hmul_comp := hH_hom.homogeneousComponent_mul_right x (i + dH)
  simp only [Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel] at hmul_comp
  rwa [← hmul_comp]

end PrimaryMultiplicityAndHomogeneity

end Papers.arxiv_2203_05532
