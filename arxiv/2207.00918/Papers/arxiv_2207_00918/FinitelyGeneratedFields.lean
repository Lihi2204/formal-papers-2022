module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shamil Asgarli, Dragos Ghioca, Zinovy
   Reichstein, "Linear families of smooth hypersurfaces over finitely generated fields",
   arXiv:2207.00918, https://arxiv.org/abs/2207.00918. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.RatFunc.Defs
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.EssentialFiniteness
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.KrullDimension.Basic
public import Papers.arxiv_2207_00918.DvrLifting
public import Papers.arxiv_2207_00918.FiniteFieldConstruction
public import Papers.arxiv_2207_00918.UpperBoundAndQuadrics

import PaperLib.FieldTheory.IntermediateField.FinGenExtension
import PaperLib.NumberTheory.ArithmeticInterpretability.FinitelyGenerated
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.GroupWithZero.NonZeroDivisors
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.SeparablyGenerated
import Mathlib.RingTheory.Adjoin.Polynomial.Transcendental
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.KrullDimension.Zero
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Polynomial.Quotient
import Mathlib.SetTheory.Cardinal.ToNat
import TauCeti.NumberTheory.NumberField.PrimeIdeal
import TauCeti.RingTheory.KrullDimension.FiniteType

/-!
# Smooth Linear Systems over Finitely Generated Fields

This module formalizes Section 4 (`sect:induction`) and concludes Theorem `thm:main` and its
`r = 1` pencil corollaries from Section 1 (`sect:intro`) of Asgarli, Ghioca, and Reichstein,
*Linear families of smooth hypersurfaces over finitely generated fields* (`arXiv:2207.00918`):

- `fgFieldDim`: the dimension `dim(K)` of a finitely generated field `K`, defined as
  `1 + (Algebra.trdeg ℚ K).toNat` in characteristic `0` and
  `(Algebra.trdeg (ZMod (ringChar K)) K).toNat` in positive characteristic, together with its
  Krull-dimension characterizations `ringKrullDim_eq_fgFieldDim_of_charP` and
  `ringKrullDim_ringOfIntegers_eq_fgFieldDim`.
- `finite_of_fgFieldDim_eq_zero`: a finitely generated field `K` with `fgFieldDim K = 0` is finite.
- `exists_dvr_residue_finite_of_numberField`: every number field admits a discrete valuation ring
  with finite residue field of arbitrarily prescribed prime characteristic `q`.
- `exists_dvr_step_of_trdeg_pos`: when `0 < (Algebra.trdeg k₀ K).toNat` over a perfect finitely
  generated prime subfield `k₀`, `K` admits a discrete valuation ring whose residue field `L` is
  finitely generated of the same characteristic and has `(Algebra.trdeg k₀ L).toNat` dropped by `1`.
- `exists_isKSmoothLinearSystem_of_fg` and `main_theorem`: complete proof of both parts of Theorem
  `thm:main`, together with the `r = 1` pencil corollaries in `ℙ²`, `ℙ³`, `ℙ⁴`, and `ℙ⁵`.

## Source correspondence

- `main.tex`, Section 1 (`sect:intro`, Theorem `\label{thm:main}`,
  lines 99–123) and Section 4 (`sect:induction`, lines 266–288).

## Formalization Notes

- On line 109 of `main.tex`, the discussion writes
  `p ∤ gcd(d, p+1)` where `p ∤ gcd(d, n+1)` is intended (lines 65 and 104); `main_theorem` uses
  the intended condition `¬ ringChar K ∣ Nat.gcd d (n + 1)`.
-/

public section

open MvPolynomial

namespace Papers.arxiv_2207_00918

section FgFieldDim

/-- Dimension `dim(K)` of a field `K`: `1 + trdeg_ℚ(K)` when `char(K) = 0`, and `trdeg_{𝔽_p}(K)`
when `char(K) = p > 0`. -/
noncomputable def fgFieldDim (K : Type*) [Field K] : ℕ :=
  if h : ringChar K = 0 then
    have : CharZero K := (CharP.ringChar_zero_iff_CharZero K).mp h
    1 + (Algebra.trdeg ℚ K).toNat
  else
    have : CharP K (ringChar K) := ringChar.charP K
    let : Algebra (ZMod (ringChar K)) K := ZMod.algebra K (ringChar K)
    (Algebra.trdeg (ZMod (ringChar K)) K).toNat

/-- Definitional unfolding of `fgFieldDim`. -/
theorem fgFieldDim_def (K : Type*) [Field K] :
    fgFieldDim K =
      if h : ringChar K = 0 then
        have : CharZero K := (CharP.ringChar_zero_iff_CharZero K).mp h
        1 + (Algebra.trdeg ℚ K).toNat
      else
        have : CharP K (ringChar K) := ringChar.charP K
        let : Algebra (ZMod (ringChar K)) K := ZMod.algebra K (ringChar K)
        (Algebra.trdeg (ZMod (ringChar K)) K).toNat := by
  unfold fgFieldDim
  rfl

/-- In characteristic `0`, `fgFieldDim K = 1 + (Algebra.trdeg ℚ K).toNat`. -/
theorem fgFieldDim_of_charZero (K : Type*) [Field K] [CharZero K] :
    fgFieldDim K = 1 + (Algebra.trdeg ℚ K).toNat := by
  have h0 : ringChar K = 0 := ringChar.eq_zero
  rw [fgFieldDim_def, dite_eq_left h0]

private lemma trdeg_zmod_congr {K : Type*} [Field K] {p q : ℕ} (hpq : p = q)
    [h1 : Algebra (ZMod p) K] [h2 : Algebra (ZMod q) K] :
    Algebra.trdeg (ZMod p) K = Algebra.trdeg (ZMod q) K := by
  subst hpq
  obtain rfl : h1 = h2 := Subsingleton.elim h1 h2
  rfl

/-- In prime characteristic `p > 0`, `fgFieldDim K = (Algebra.trdeg (ZMod p) K).toNat`. -/
theorem fgFieldDim_of_charP (K : Type*) [Field K] {p : ℕ} [CharP K p] (hp : p ≠ 0)
    [Algebra (ZMod p) K] :
    fgFieldDim K = (Algebra.trdeg (ZMod p) K).toNat := by
  have hchar : ringChar K = p := ringChar.eq K p
  have hne : ringChar K ≠ 0 := hchar ▸ hp
  rw [fgFieldDim_def, dite_eq_right hne]
  have : CharP K (ringChar K) := ringChar.charP K
  let : Algebra (ZMod (ringChar K)) K := ZMod.algebra K (ringChar K)
  exact congrArg Cardinal.toNat (trdeg_zmod_congr hchar)

/-- In positive characteristic `p`, any finitely generated `ℤ`-algebra `A` with fraction field `K`
has Krull dimension equal to `fgFieldDim K`. -/
theorem ringKrullDim_eq_fgFieldDim_of_charP (A K : Type*) [CommRing A]
    [Algebra.FiniteType ℤ A] [Field K] [Algebra A K] [IsFractionRing A K]
    (hp : ringChar K ≠ 0) :
    ringKrullDim A = fgFieldDim K := by
  let p := ringChar K
  have : CharP K p := ringChar.charP K
  have hprime : p.Prime := (CharP.char_is_prime_or_zero K p).resolve_right hp
  have : Fact p.Prime := ⟨hprime⟩
  have : CharP A p := (algebraMap A K).charP (IsFractionRing.injective A K) p
  let : Algebra (ZMod p) A := ZMod.algebra A p
  let : Algebra (ZMod p) K := ZMod.algebra K p
  have : IsScalarTower (ZMod p) A K := IsScalarTower.of_algebraMap_eq fun x ↦
    DFunLike.congr_fun (Subsingleton.elim (algebraMap (ZMod p) K)
      ((algebraMap A K).comp (algebraMap (ZMod p) A))) x
  have : Algebra.FiniteType (ZMod p) A := Algebra.FiniteType.of_restrictScalars_finiteType ℤ _ _
  rw [TauCeti.ringKrullDim_eq_toNat_trdeg_of_isFractionRing (ZMod p) A K,
    fgFieldDim_of_charP K hp]

/-- For a number field `K`, the ring of integers `𝓞 K` is a finitely generated `ℤ`-algebra of
Krull dimension `1 = fgFieldDim K`. -/
theorem ringKrullDim_ringOfIntegers_eq_fgFieldDim (K : Type*) [Field K] [NumberField K] :
    ringKrullDim (NumberField.RingOfIntegers K) = fgFieldDim K := by
  have hle : ringKrullDim (NumberField.RingOfIntegers K) ≤ 1 :=
    Ring.krullDimLE_iff.mp inferInstance
  have hnot : ¬ ringKrullDim (NumberField.RingOfIntegers K) < 1 := by
    intro hlt
    have hle0 : ringKrullDim (NumberField.RingOfIntegers K) ≤ 0 := by
      cases hk : ringKrullDim (NumberField.RingOfIntegers K) with
      | bot => exact bot_le
      | coe a =>
        rw [hk] at hlt
        have ha : a < 1 := WithBot.coe_lt_coe.mp hlt
        cases a with
        | top => exact absurd ha not_top_lt
        | coe n =>
          have hn : n < 1 := ENat.natCast_lt_natCast.mp ha
          have hn0 : n = 0 := Nat.lt_one_iff.mp hn
          subst hn0
          exact le_rfl
    have : Ring.KrullDimLE 0 (NumberField.RingOfIntegers K) := Ring.krullDimLE_iff.mpr hle0
    exact NumberField.RingOfIntegers.not_isField K
      (Ring.KrullDimLE.isField_of_isDomain (R := NumberField.RingOfIntegers K))
  have hkr : ringKrullDim (NumberField.RingOfIntegers K) = 1 :=
    le_antisymm hle (not_lt.mp hnot)
  have htr : Algebra.trdeg ℚ K = 0 := by
    obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ℚ K
    have : IsEmpty s := hs.isEmpty_iff_isAlgebraic.mpr (NumberField.isAlgebraic K)
    rw [← hs.cardinalMk_eq_trdeg, Cardinal.mk_eq_zero]
  rw [hkr, fgFieldDim_of_charZero K, htr]
  simp

end FgFieldDim

section BaseAndNumberField

/-- Every finitely generated field `K` extending a field `k₀` is essentially of finite type over
`k₀`. -/
theorem essFiniteType_of_field_fg (k₀ K : Type*) [Field k₀] [Field K] [Algebra k₀ K]
    [Field.FG K] : Algebra.EssFiniteType k₀ K := by
  obtain ⟨s, hs⟩ := (Field.fg_iff K).mp ‹Field.FG K›
  rw [← IntermediateField.fg_top_iff]
  refine ⟨s, eq_top_iff.mpr fun x _ ↦ ?_⟩
  have hx : x ∈ (⊤ : Subfield K) := trivial
  rw [← hs] at hx
  exact Subfield.closure_le.mpr (IntermediateField.subset_adjoin k₀ (s : Set K)) hx

private lemma exists_separable_trdeg_basis_of_fg
    (k₀ : Type*) [Field k₀] [PerfectField k₀] (K : Type*) [Field K] [Algebra k₀ K]
    [Field.FG K] :
    ∃ s : Finset K,
      IsTranscendenceBasis k₀ ((↑) : s → K) ∧
      Algebra.IsSeparable (IntermediateField.adjoin k₀ (s : Set K)) K ∧
      (Algebra.trdeg k₀ K).toNat = s.card := by
  have : Algebra.EssFiniteType k₀ K := essFiniteType_of_field_fg k₀ K
  obtain ⟨s, hs, hsep⟩ := exists_isTranscendenceBasis_and_isSeparable_of_perfectField k₀ K
  refine ⟨s, hs, hsep, ?_⟩
  rw [← hs.cardinalMk_eq_trdeg, Cardinal.mk_fintype, Fintype.card_coe, Cardinal.toNat_natCast]

/-- A finitely generated field `K` with `fgFieldDim K = 0` is finite. -/
theorem finite_of_fgFieldDim_eq_zero {K : Type*} [Field K] [Field.FG K]
    (hdim : fgFieldDim K = 0) : Finite K := by
  have hp0 : ringChar K ≠ 0 := by
    intro h0
    have : CharZero K := (CharP.ringChar_zero_iff_CharZero K).mp h0
    rw [fgFieldDim_of_charZero] at hdim
    omega
  let p := ringChar K
  have : CharP K p := ringChar.charP K
  have hprime : p.Prime := (CharP.char_is_prime_or_zero K p).resolve_right hp0
  have : Fact p.Prime := ⟨hprime⟩
  let : Algebra (ZMod p) K := ZMod.algebra K p
  obtain ⟨s, hs, _, hcard⟩ := exists_separable_trdeg_basis_of_fg (ZMod p) K
  rw [fgFieldDim_of_charP K hp0] at hdim
  have hs0 : s.card = 0 := hcard.symm.trans hdim
  have hempty : IsEmpty s := by
    rw [Finset.card_eq_zero] at hs0
    subst hs0
    infer_instance
  have : Algebra.IsAlgebraic (ZMod p) K := hs.isEmpty_iff_isAlgebraic.mp hempty
  have : Algebra.EssFiniteType (ZMod p) K := essFiniteType_of_field_fg (ZMod p) K
  have : Module.Finite (ZMod p) K := Algebra.finite_of_essFiniteType_of_isAlgebraic
  exact Module.finite_of_finite (ZMod p)

/-- A finitely generated field `K` of characteristic `0` and `fgFieldDim K = 1` is a number
field. -/
theorem numberField_of_charZero_of_fgFieldDim_eq_one {K : Type*} [Field K] [CharZero K]
    [Field.FG K] (hdim : fgFieldDim K = 1) : NumberField K := by
  obtain ⟨s, hs, _, hcard⟩ := exists_separable_trdeg_basis_of_fg ℚ K
  rw [fgFieldDim_of_charZero] at hdim
  have hs0 : s.card = 0 := by omega
  have hempty : IsEmpty s := by
    rw [Finset.card_eq_zero] at hs0
    subst hs0
    infer_instance
  have : Algebra.IsAlgebraic ℚ K := hs.isEmpty_iff_isAlgebraic.mp hempty
  have : Algebra.EssFiniteType ℚ K := essFiniteType_of_field_fg ℚ K
  have : Module.Finite ℚ K := Algebra.finite_of_essFiniteType_of_isAlgebraic
  exact {}

private lemma isFractionRing_localization_atPrime
    (A K : Type*) [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
    (P : Ideal A) [P.IsPrime] :
    ∃ (_ : Algebra (Localization.AtPrime P) K),
      IsFractionRing (Localization.AtPrime P) K := by
  let R := Localization.AtPrime P
  have hunit : ∀ x : P.primeCompl, IsUnit (algebraMap A K x) := fun x ↦ by
    have hx0 : (x : A) ≠ 0 := fun h0 ↦ x.2 (h0 ▸ P.zero_mem)
    exact isUnit_iff_ne_zero.mpr
      ((map_ne_zero_iff (algebraMap A K) (IsFractionRing.injective A K)).mpr hx0)
  let f : R →+* K := IsLocalization.lift (M := P.primeCompl) (g := algebraMap A K) hunit
  let : Algebra R K := f.toAlgebra
  have hinj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro r hr
    obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq P.primeCompl r
    dsimp only [f] at hr
    rw [IsLocalization.lift_mk', mul_eq_zero] at hr
    have ha0 : algebraMap A K a = 0 := hr.resolve_right (Units.ne_zero _)
    have ha : a = 0 := IsFractionRing.injective A K (by simpa using ha0)
    rw [ha, IsLocalization.mk'_zero]
  have : FaithfulSMul R K := (faithfulSMul_iff_algebraMap_injective R K).mpr hinj
  refine ⟨‹Algebra R K›, IsFractionRing.of_field R K fun z ↦ ?_⟩
  obtain ⟨a, b, _, hz⟩ := IsFractionRing.div_surjective (A := A) z
  refine ⟨algebraMap A R a, algebraMap A R b, ?_⟩
  have hcomp : ∀ x : A, algebraMap R K (algebraMap A R x) = algebraMap A K x := fun x ↦ by
    change f (algebraMap A R x) = algebraMap A K x
    exact IsLocalization.lift_eq hunit x
  rw [hcomp, hcomp, hz]

/-- Every number field `K` and every prime `q` admit a DVR `R` with fraction field `K` whose
residue field `L` is finite of characteristic `q`. -/
theorem exists_dvr_residue_finite_of_numberField.{u} (K : Type u) [Field K] [NumberField K]
    (q : ℕ) (hq : q.Prime) :
    ∃ (R : Type u) (_ : CommRing R) (_ : IsDomain R) (_ : IsDiscreteValuationRing R)
      (_ : Algebra R K) (_ : IsFractionRing R K),
      Finite (IsLocalRing.ResidueField R) ∧ ringChar (IsLocalRing.ResidueField R) = q := by
  obtain ⟨P, hP_prime, hP_ne, hP_over⟩ := NumberField.exists_prime_ne_zero_liesOver (K := K) q hq
  let R := Localization.AtPrime P
  have : IsDiscreteValuationRing R :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain
      (NumberField.RingOfIntegers K) hP_ne R
  obtain ⟨instAlg, instFrac⟩ :=
    isFractionRing_localization_atPrime (NumberField.RingOfIntegers K) K P
  have : P.IsMaximal := Ideal.IsPrime.isMaximal hP_prime hP_ne
  let L := IsLocalRing.ResidueField R
  let e : (NumberField.RingOfIntegers K ⧸ P) ≃ₐ[NumberField.RingOfIntegers K] L :=
    IsLocalization.AtPrime.equivQuotMaximalIdeal P R
  have : Finite (NumberField.RingOfIntegers K ⧸ P) :=
    Ring.HasFiniteQuotients.finiteQuotient hP_ne
  have hfinL : Finite L := Finite.of_equiv _ e.toEquiv
  have hq_mem : (q : NumberField.RingOfIntegers K) ∈ P := by
    have hz : ((q : ℤ) : NumberField.RingOfIntegers K) ∈ P ↔
        (q : ℤ) ∈ Ideal.under ℤ P := Iff.rfl
    rw [← Int.cast_natCast, hz, ← hP_over.over]
    exact Ideal.subset_span rfl
  have hq0_quot : ((q : ℕ) : NumberField.RingOfIntegers K ⧸ P) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk P) q, Ideal.Quotient.eq_zero_iff_mem]
    exact hq_mem
  have hq0_L : ((q : ℕ) : L) = 0 := by
    rw [← map_natCast e.toRingHom q, hq0_quot, map_zero]
  have hcharL : ringChar L = q := by
    have hdvd : ringChar L ∣ q := (CharP.cast_eq_zero_iff L (ringChar L) q).mp hq0_L
    rcases (Nat.dvd_prime hq).mp hdvd with h1 | hq'
    · exfalso
      have h10 : (1 : L) = 0 := by
        simpa using (CharP.cast_eq_zero_iff L (ringChar L) 1).mpr (by rw [h1])
      exact one_ne_zero h10
    · exact hq'
  exact ⟨R, inferInstance, inferInstance, inferInstance, instAlg, instFrac, hfinL, hcharL⟩

end BaseAndNumberField

section TrdegStep

open scoped IntermediateField IntermediateField.algebraAdjoinAdjoin nonZeroDivisors

private lemma transcendental_of_transcendental_subalgebra_isFractionRing
    {R F E : Type*} [CommRing R] [IsDomain R] [Field F] [Field E]
    [Algebra R F] [IsFractionRing R F] [Algebra F E] [Algebra R E] [IsScalarTower R F E]
    {x : E} (hx : Transcendental R x) : Transcendental F x := by
  intro halg
  obtain ⟨p, hp0, hpx⟩ := halg
  classical
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finset (S := F) R⁰
    (p.support.image p.coeff)
  have hd_ne : (d : R) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp d.2
  have hdF : algebraMap R F (d : R) ≠ 0 :=
    (map_ne_zero_iff (algebraMap R F) (IsFractionRing.injective R F)).mpr hd_ne
  let q : Polynomial R := p.support.attach.sum fun i ↦
    Polynomial.monomial i.1
      (Classical.choose (hd (p.coeff i.1) (Finset.mem_image_of_mem _ i.2)))
  have hq_map : q.map (algebraMap R F) = algebraMap R F (d : R) • p := by
    rw [Polynomial.map_sum]
    conv_rhs => rw [p.as_sum_support, Finset.smul_sum, ← Finset.sum_attach]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi := Classical.choose_spec (hd (p.coeff i.1) (Finset.mem_image_of_mem _ i.2))
    rw [Polynomial.map_monomial, hi, Polynomial.smul_monomial, Algebra.smul_def, smul_eq_mul]
  have hq0 : q ≠ 0 := by
    intro h0
    rw [h0, Polynomial.map_zero] at hq_map
    exact smul_ne_zero hdF hp0 hq_map.symm
  refine hx ⟨q, hq0, ?_⟩
  have hae : Polynomial.aeval x q = Polynomial.aeval x (q.map (algebraMap R F)) := by
    rw [Polynomial.aeval_map_algebraMap]
  rw [hae, hq_map, map_smul, hpx, smul_zero]

private lemma ringEquiv_adjoin_insert_erase
    (k₀ : Type*) [Field k₀] {K : Type*} [Field K] [Algebra k₀ K] [DecidableEq K]
    {s : Finset K} {x : K} (hxs : x ∈ s) :
    let K₀ := IntermediateField.adjoin k₀ ((s.erase x : Finset K) : Set K)
    let K₁ := IntermediateField.adjoin k₀ (s : Set K)
    ∃ e : K₁ ≃+* K₀⟮x⟯,
      (algebraMap K₀⟮x⟯ K).comp e.toRingHom = algebraMap K₁ K := by
  intro K₀ K₁
  have hle₁ : K₁.toSubfield ≤ (K₀⟮x⟯).toSubfield := by
    have hsub : K₁ ≤ (K₀⟮x⟯).restrictScalars k₀ := by
      rw [IntermediateField.adjoin_le_iff]
      intro y hy
      by_cases hyx : y = x
      · subst hyx
        exact IntermediateField.mem_adjoin_simple_self K₀ y
      · have hyt : y ∈ s.erase x := Finset.mem_erase.mpr ⟨hyx, hy⟩
        exact (K₀⟮x⟯).algebraMap_mem ⟨y, IntermediateField.subset_adjoin k₀ _ hyt⟩
    exact fun _ hz ↦ hsub hz
  have hle₂ : (K₀⟮x⟯).toSubfield ≤ K₁.toSubfield := by
    have hK₀ : K₀ ≤ K₁ := IntermediateField.adjoin_le_iff.mpr
      fun _ hy ↦ IntermediateField.subset_adjoin k₀ _ (Finset.erase_subset x s hy)
    have hsub : K₀⟮x⟯ ≤ IntermediateField.extendScalars hK₀ :=
      IntermediateField.adjoin_simple_le_iff.mpr
        (by simpa [IntermediateField.mem_extendScalars] using
          IntermediateField.subset_adjoin k₀ (s : Set K) hxs)
    exact fun _ hz ↦ by simpa [IntermediateField.mem_extendScalars] using hsub hz
  refine ⟨{
    toFun := fun z ↦ ⟨z.1, hle₁ z.2⟩
    invFun := fun z ↦ ⟨z.1, hle₂ z.2⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl
    map_mul' := fun _ _ ↦ rfl
    map_add' := fun _ _ ↦ rfl }, ?_⟩
  ext z
  rfl

private lemma isSeparable_of_ringEquiv_tower
    {F E K : Type*} [Field F] [Field E] [Field K] [Algebra F K] [Algebra E K]
    (e : F ≃+* E) (he : (algebraMap E K).comp e.toRingHom = algebraMap F K)
    [Algebra.IsSeparable F K] : Algebra.IsSeparable E K := by
  refine ⟨fun y ↦ ?_⟩
  have hsep : (minpoly F y).Separable := Algebra.IsSeparable.isSeparable F y
  have hmap_sep : ((minpoly F y).map e.toRingHom).Separable := hsep.map
  have haeval : Polynomial.aeval y ((minpoly F y).map e.toRingHom) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, he, ← Polynomial.aeval_def, minpoly.aeval]
  exact hmap_sep.of_dvd (minpoly.dvd E y haeval)

private lemma trdeg_intermediateField_erase
    (k₀ : Type*) [Field k₀] {K : Type*} [Field K] [Algebra k₀ K] [DecidableEq K]
    {s : Finset K} (hs : IsTranscendenceBasis k₀ ((↑) : s → K)) (x : K) :
    let K₀ := IntermediateField.adjoin k₀ ((s.erase x : Finset K) : Set K)
    Algebra.trdeg k₀ K₀ = ((s.erase x).card : Cardinal) := by
  intro K₀
  let t := s.erase x
  let u : t → K₀ := fun y ↦ ⟨y.1, IntermediateField.subset_adjoin k₀ (t : Set K) y.2⟩
  have hcomp : (IsScalarTower.toAlgHom k₀ K₀ K : K₀ → K) ∘ u = fun y : t ↦ (y : K) := rfl
  have hind_K : AlgebraicIndependent k₀ (fun y : t ↦ (y : K)) := by
    let ι : t → s := fun y ↦ ⟨y.1, Finset.erase_subset x s y.2⟩
    have hι : Function.Injective ι := fun a b h ↦ Subtype.ext (congrArg (Subtype.val : s → K) h)
    exact hs.1.comp ι hι
  have hind_K₀ : AlgebraicIndependent k₀ u := by
    rw [← AlgHom.algebraicIndependent_iff (IsScalarTower.toAlgHom k₀ K₀ K)
      (algebraMap K₀ K).injective]
    exact hind_K
  let M : IntermediateField k₀ K₀ := IntermediateField.adjoin k₀ (Set.range u)
  have hM_top : M = ⊤ := by
    apply (IntermediateField.map_injective (IsScalarTower.toAlgHom k₀ K₀ K))
    have hrange : Set.range (fun y : t ↦ (y : K)) = (t : Set K) := Subtype.range_coe
    rw [IntermediateField.adjoin_map, ← Set.range_comp, hcomp, hrange,
      ← AlgHom.fieldRange_eq_map]
    change IntermediateField.adjoin k₀ (t : Set K) =
      (IsScalarTower.toAlgHom k₀ K₀ K).fieldRange
    ext z
    simp only [AlgHom.mem_fieldRange]
    exact ⟨fun hz ↦ ⟨⟨z, hz⟩, rfl⟩, fun ⟨w, hw⟩ ↦ hw ▸ w.2⟩
  have halg_M : Algebra.IsAlgebraic (Algebra.adjoin k₀ (Set.range u)) M := inferInstance
  have halg_K₀ : Algebra.IsAlgebraic (Algebra.adjoin k₀ (Set.range u)) K₀ := by
    refine ⟨fun z ↦ ?_⟩
    have hzM : z ∈ M := hM_top ▸ IntermediateField.mem_top
    have hz' : IsAlgebraic (Algebra.adjoin k₀ (Set.range u)) (⟨z, hzM⟩ : M) :=
      Algebra.IsAlgebraic.isAlgebraic (⟨z, hzM⟩ : M)
    exact (isAlgebraic_algHom_iff
      (IsScalarTower.toAlgHom (Algebra.adjoin k₀ (Set.range u)) M K₀)
      (FaithfulSMul.algebraMap_injective M K₀) (a := ⟨z, hzM⟩)).mpr hz'
  have htr : IsTranscendenceBasis k₀ u :=
    hind_K₀.isTranscendenceBasis_iff_isAlgebraic.mpr halg_K₀
  rw [← htr.cardinalMk_eq_trdeg, Cardinal.mk_coe_finset]

universe u

private lemma module_finite_quotient_of_liesOver
    {K₀ B L : Type u} [Field K₀] [CommRing B] [Field L]
    [Algebra (Polynomial K₀) B] [Module.Finite (Polynomial K₀) B]
    {P : Ideal B} (hP_over : P.LiesOver (Ideal.span ({Polynomial.X} : Set (Polynomial K₀))))
    (e_res : (B ⧸ P) ≃+* L)
    [Algebra K₀ L]
    (hK₀L : ∀ c : K₀, algebraMap K₀ L c =
      e_res (Ideal.Quotient.mk P (algebraMap (Polynomial K₀) B (Polynomial.C c)))) :
    Module.Finite K₀ L := by
  classical
  let p₀ : Ideal (Polynomial K₀) := Ideal.span {Polynomial.X}
  let πB : B →+* L := e_res.toRingHom.comp (Ideal.Quotient.mk P)
  have hπB_surj : Function.Surjective πB := e_res.surjective.comp Ideal.Quotient.mk_surjective
  have hmod_red : ∀ (f : Polynomial K₀) (b : B), πB (f • b) = f.eval 0 • πB b := by
    intro f b
    have hdiff_mem : f - Polynomial.C (f.eval 0) ∈ p₀ := by
      rw [Ideal.mem_span_singleton, Polynomial.X_dvd_iff, Polynomial.coeff_sub,
        Polynomial.coeff_C_zero, Polynomial.coeff_zero_eq_eval_zero, sub_self]
    have hB_mem : algebraMap (Polynomial K₀) B (f - Polynomial.C (f.eval 0)) ∈ P := by
      change f - Polynomial.C (f.eval 0) ∈ P.under (Polynomial K₀)
      rw [← hP_over.over]
      exact hdiff_mem
    have hmk_eq : Ideal.Quotient.mk P (algebraMap (Polynomial K₀) B f) =
        Ideal.Quotient.mk P (algebraMap (Polynomial K₀) B (Polynomial.C (f.eval 0))) := by
      rw [← sub_eq_zero, ← map_sub, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
      exact hB_mem
    have hπ_eq : πB (algebraMap (Polynomial K₀) B f) = algebraMap K₀ L (f.eval 0) :=
      (congrArg e_res hmk_eq).trans (hK₀L (f.eval 0)).symm
    rw [Algebra.smul_def, map_mul, hπ_eq, Algebra.smul_def]
  obtain ⟨S_B, hS_B⟩ := Module.Finite.fg_top (R := Polynomial K₀) (M := B)
  refine ⟨⟨S_B.image πB, eq_top_iff.mpr fun y _ ↦ ?_⟩⟩
  obtain ⟨b, rfl⟩ := hπB_surj y
  have hb : b ∈ Submodule.span (Polynomial K₀) (S_B : Set B) := hS_B.symm ▸ trivial
  refine Submodule.span_induction (p := fun z _ ↦ πB z ∈ Submodule.span K₀
    ((S_B.image πB : Finset L) : Set L)) ?_ ?_ ?_ ?_ hb
  · intro g hg
    exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hg))
  · simp only [map_zero, Submodule.zero_mem]
  · intro a c _ _ ha hc
    rw [map_add]
    exact Submodule.add_mem _ ha hc
  · intro f c _ hc
    rw [hmod_red]
    exact Submodule.smul_mem _ _ hc

private lemma fg_char_trdeg_of_finite_extension
    (k₀ : Type*) [Field k₀]
    (K₀ L : Type u) [Field K₀] [Field L]
    [Algebra k₀ K₀] [Field.FG K₀]
    [Algebra K₀ L] [Algebra k₀ L] [IsScalarTower k₀ K₀ L] [Module.Finite K₀ L]
    {m : ℕ} (htr_K₀ : Algebra.trdeg k₀ K₀ = (m : Cardinal)) :
    Field.FG L ∧ ringChar L = ringChar K₀ ∧ (Algebra.trdeg k₀ L).toNat = m := by
  have : Algebra.FiniteType K₀ L := inferInstance
  have : Algebra.EssFiniteType K₀ L := inferInstance
  have hfg_L : Field.FG L := Field.fg_of_essFiniteType_of_fg K₀ L
  have hchar_L : ringChar L = ringChar K₀ :=
    ringChar.eq_iff.mpr ((Algebra.charP_iff K₀ L (ringChar K₀)).mp (ringChar.charP K₀))
  have halg_K₀L : Algebra.IsAlgebraic K₀ L := Algebra.IsAlgebraic.of_finite K₀ L
  have htr_K₀L : Algebra.trdeg K₀ L = 0 := by
    obtain ⟨b, hb⟩ := exists_isTranscendenceBasis K₀ L
    have : IsEmpty b := hb.isEmpty_iff_isAlgebraic.mpr halg_K₀L
    rw [← hb.cardinalMk_eq_trdeg, Cardinal.mk_eq_zero]
  have : FaithfulSMul k₀ K₀ :=
    (faithfulSMul_iff_algebraMap_injective k₀ K₀).mpr (algebraMap k₀ K₀).injective
  have : FaithfulSMul K₀ L :=
    (faithfulSMul_iff_algebraMap_injective K₀ L).mpr (algebraMap K₀ L).injective
  have htr_add : Algebra.trdeg k₀ K₀ + Algebra.trdeg K₀ L = Algebra.trdeg k₀ L :=
    trdeg_add_eq k₀ K₀ (A := L)
  have htr_L : (Algebra.trdeg k₀ L).toNat = m := by
    rw [← htr_add, htr_K₀L, add_zero, htr_K₀, Cardinal.toNat_natCast]
  exact ⟨hfg_L, hchar_L, htr_L⟩

private lemma fg_char_trdeg_quotient_of_liesOver
    (k₀ : Type*) [Field k₀]
    {K₀ B L : Type u} [Field K₀] [CommRing B] [Field L]
    [Algebra k₀ K₀] [Field.FG K₀]
    [Algebra (Polynomial K₀) B] [Module.Finite (Polynomial K₀) B]
    {P : Ideal B} (hP_over : P.LiesOver (Ideal.span ({Polynomial.X} : Set (Polynomial K₀))))
    (e_res : (B ⧸ P) ≃+* L)
    {m : ℕ} (htr_K₀ : Algebra.trdeg k₀ K₀ = (m : Cardinal)) :
    Field.FG L ∧ ringChar L = ringChar K₀ ∧
      ∃ _ : Algebra k₀ L, (Algebra.trdeg k₀ L).toNat = m := by
  let iK₀ : K₀ →+* L :=
    (e_res.toRingHom.comp (Ideal.Quotient.mk P)).comp
      ((algebraMap (Polynomial K₀) B).comp Polynomial.C)
  let instK₀L : Algebra K₀ L := iK₀.toAlgebra
  let instk₀L : Algebra k₀ L := (iK₀.comp (algebraMap k₀ K₀)).toAlgebra
  have : IsScalarTower k₀ K₀ L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Module.Finite K₀ L := module_finite_quotient_of_liesOver hP_over e_res fun _ ↦ rfl
  obtain ⟨hfg_L, hchar_L, htr_L⟩ := fg_char_trdeg_of_finite_extension k₀ K₀ L htr_K₀
  exact ⟨hfg_L, hchar_L, instk₀L, htr_L⟩

private lemma exists_dvr_of_integralClosure
    (k₀ : Type*) [Field k₀]
    (K₀ K B : Type u) [Field K₀] [Field K] [CommRing B] [IsDedekindDomain B]
    [Algebra k₀ K₀] [Field.FG K₀]
    [Algebra (Polynomial K₀) B] [Algebra B K] [IsFractionRing B K]
    [Module.Finite (Polynomial K₀) B] [Algebra.IsIntegral (Polynomial K₀) B]
    [FaithfulSMul (Polynomial K₀) B]
    (hchar_K₀ : ringChar K₀ = ringChar K)
    {m : ℕ} (htr_K₀ : Algebra.trdeg k₀ K₀ = (m : Cardinal)) :
    ∃ (R : Type u) (_ : CommRing R) (_ : IsDomain R) (_ : IsDiscreteValuationRing R)
      (_ : Algebra R K) (_ : IsFractionRing R K),
      Field.FG (IsLocalRing.ResidueField R) ∧
      ringChar (IsLocalRing.ResidueField R) = ringChar K ∧
      ∃ _ : Algebra k₀ (IsLocalRing.ResidueField R),
        (Algebra.trdeg k₀ (IsLocalRing.ResidueField R)).toNat = m := by
  have hinj_KB : Function.Injective (algebraMap (Polynomial K₀) B) :=
    (faithfulSMul_iff_algebraMap_injective (Polynomial K₀) B).mp inferInstance
  let p₀ : Ideal (Polynomial K₀) := Ideal.span {Polynomial.X}
  have hp₀_eq : Ideal.span ({Polynomial.X - Polynomial.C (0 : K₀)} : Set (Polynomial K₀)) =
      p₀ := by
    simp [p₀]
  have hp₀_max : p₀.IsMaximal := by
    rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
    let eqv := (Ideal.quotientEquivAlgOfEq K₀ hp₀_eq.symm).trans
      (Polynomial.quotientSpanXSubCAlgEquiv (0 : K₀))
    exact eqv.toMulEquiv.isField (Field.toIsField K₀)
  obtain ⟨P, hP_max, hP_over⟩ :=
    Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := B) p₀
  have : P.IsMaximal := hP_max
  have : P.IsPrime := hP_max.isPrime
  have hP_ne : P ≠ ⊥ := by
    intro h0
    have hp₀_bot : p₀ = ⊥ := by
      rw [hP_over.over, h0, Ideal.under_def, Ideal.comap_bot_of_injective _ hinj_KB]
    have hx_mem : Polynomial.X ∈ (⊥ : Ideal (Polynomial K₀)) := hp₀_bot ▸ Ideal.subset_span rfl
    exact Polynomial.X_ne_zero (Ideal.mem_bot.mp hx_mem)
  let R := Localization.AtPrime P
  have : IsDiscreteValuationRing R :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain B hP_ne R
  obtain ⟨instAlgR, instFracR⟩ := isFractionRing_localization_atPrime B K P
  let L := IsLocalRing.ResidueField R
  let e_res : (B ⧸ P) ≃ₐ[B] L := IsLocalization.AtPrime.equivQuotMaximalIdeal P R
  obtain ⟨hfg_L, hchar_LK₀, instAlg_k₀L, htr_L⟩ :=
    fg_char_trdeg_quotient_of_liesOver k₀ hP_over e_res.toRingEquiv htr_K₀
  exact ⟨R, inferInstance, inferInstance, inferInstance, instAlgR, instFracR,
    hfg_L, hchar_LK₀.trans hchar_K₀, instAlg_k₀L, htr_L⟩

/-- Inductive DVR step (`sect:induction`): if `k₀` is a perfect finitely generated prime subfield
and `0 < (Algebra.trdeg k₀ K).toNat`, then `K` admits a DVR `R` whose residue field `L` is
finitely generated, has the same characteristic as `K`, and satisfies
`(Algebra.trdeg k₀ L).toNat = (Algebra.trdeg k₀ K).toNat - 1`. -/
theorem exists_dvr_step_of_trdeg_pos (k₀ : Type*) [Field k₀] [PerfectField k₀] [Field.FG k₀]
    (K : Type u) [Field K] [Algebra k₀ K] [Field.FG K]
    (htr : 0 < (Algebra.trdeg k₀ K).toNat) :
    ∃ (R : Type u) (_ : CommRing R) (_ : IsDomain R) (_ : IsDiscreteValuationRing R)
      (_ : Algebra R K) (_ : IsFractionRing R K),
      Field.FG (IsLocalRing.ResidueField R) ∧
      ringChar (IsLocalRing.ResidueField R) = ringChar K ∧
      ∃ _ : Algebra k₀ (IsLocalRing.ResidueField R),
        (Algebra.trdeg k₀ (IsLocalRing.ResidueField R)).toNat =
          (Algebra.trdeg k₀ K).toNat - 1 := by
  classical
  obtain ⟨s, hs, hsep, hcard⟩ := exists_separable_trdeg_basis_of_fg k₀ K
  have hs_ne : s.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨x, hxs⟩ := hs_ne
  let t : Finset K := s.erase x
  let K₀ := IntermediateField.adjoin k₀ (t : Set K)
  let K₁ := IntermediateField.adjoin k₀ (s : Set K)
  let Fx := K₀⟮x⟯
  have hx_tr_alg : Transcendental (Algebra.adjoin k₀ (t : Set K)) x := by
    let i : s := ⟨x, hxs⟩
    let S : Set s := { y : s | y ≠ i }
    have hiS : i ∉ S := by simp [S]
    have htr_S := hs.1.transcendental_adjoin (s := S) (i := i) hiS
    have hS_img : ((↑) : s → K) '' S = (t : Set K) := by
      ext z
      simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, Finset.mem_coe,
        exists_and_right, exists_eq_right, S, t, Finset.mem_erase]
      constructor
      · rintro ⟨hzs, hne⟩
        exact ⟨fun hzx ↦ hne (Subtype.ext hzx), hzs⟩
      · rintro ⟨hzx, hzs⟩
        exact ⟨hzs, fun heq ↦ hzx (congrArg Subtype.val heq)⟩
    rwa [hS_img] at htr_S
  have hx_tr : Transcendental K₀ x :=
    transcendental_of_transcendental_subalgebra_isFractionRing hx_tr_alg
  obtain ⟨e₁, he₁⟩ := ringEquiv_adjoin_insert_erase k₀ hxs
  have : Algebra.EssFiniteType k₀ K := essFiniteType_of_field_fg k₀ K
  have : Algebra.EssFiniteType K₀ K := Algebra.EssFiniteType.of_comp k₀ K₀ K
  have : Algebra.EssFiniteType Fx K := Algebra.EssFiniteType.of_comp K₀ Fx K
  have hrange_s : Set.range ((↑) : s → K) = (s : Set K) := by ext y; simp
  have hKs : IntermediateField.adjoin k₀ (Set.range ((↑) : s → K)) = K₁ :=
    congrArg (IntermediateField.adjoin k₀) hrange_s
  have : Algebra.IsAlgebraic K₁ K := hKs ▸ hs.isAlgebraic_field
  have he₁' : (algebraMap Fx K).comp e₁.toRingHom =
      (RingHom.id K).comp (algebraMap K₁ K) := by
    simpa [Fx] using he₁
  have : Algebra.IsAlgebraic Fx K :=
    Algebra.IsAlgebraic.ringHom_of_comp_eq e₁.toRingHom (RingHom.id K)
      e₁.injective Function.surjective_id he₁'
  have : FiniteDimensional Fx K := Algebra.finite_of_essFiniteType_of_isAlgebraic
  have : Algebra.IsSeparable Fx K := isSeparable_of_ringEquiv_tower e₁ he₁
  let e := (Polynomial.algEquivOfTranscendental K₀ x hx_tr).toRingEquiv
  let _ : Algebra (Polynomial K₀) (Algebra.adjoin K₀ {x}) := e.toRingHom.toAlgebra
  let _ : Algebra (Polynomial K₀) Fx :=
    ((algebraMap (Algebra.adjoin K₀ {x}) Fx).comp e.toRingHom).toAlgebra
  let _ : Algebra (Polynomial K₀) K :=
    ((algebraMap (Algebra.adjoin K₀ {x}) K).comp e.toRingHom).toAlgebra
  have : IsScalarTower (Polynomial K₀) (Algebra.adjoin K₀ {x}) Fx :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower (Polynomial K₀) (Algebra.adjoin K₀ {x}) K :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower (Polynomial K₀) Fx K := IsScalarTower.of_algebraMap_eq fun a ↦ by
    simp only [RingHom.algebraMap_toAlgebra, RingHom.comp_apply]
    exact IsScalarTower.algebraMap_apply (Algebra.adjoin K₀ {x}) Fx K _
  have : IsFractionRing (Polynomial K₀) Fx :=
    (IsFractionRing.isFractionRing_iff_of_base_ringEquiv (R := Algebra.adjoin K₀ {x})
      (S := Fx) (h := e.symm)).mp inferInstance
  let B := integralClosure (Polynomial K₀) K
  have : IsDedekindDomain B := integralClosure.isDedekindDomain (Polynomial K₀) Fx K
  have : Module.Finite (Polynomial K₀) B := IsIntegralClosure.finite (Polynomial K₀) Fx K B
  have : IsFractionRing B K :=
    IsIntegralClosure.isFractionRing_of_finite_extension (Polynomial K₀) Fx K B
  have : Algebra.IsIntegral (Polynomial K₀) B := ⟨integralClosure.isIntegral⟩
  have hinj_KB : Function.Injective (algebraMap (Polynomial K₀) B) := by
    have hinj_K : Function.Injective (algebraMap (Polynomial K₀) K) := by
      rw [IsScalarTower.algebraMap_eq (Polynomial K₀) Fx K]
      exact (algebraMap Fx K).injective.comp (IsFractionRing.injective _ _)
    refine Function.Injective.of_comp (f := algebraMap B K) ?_
    rwa [← RingHom.coe_comp, ← IsScalarTower.algebraMap_eq (Polynomial K₀) B K]
  have : FaithfulSMul (Polynomial K₀) B :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj_KB
  have hchar_K₀ : ringChar K₀ = ringChar K :=
    (ringChar.eq_iff.mpr ((Algebra.charP_iff K₀ K (ringChar K₀)).mp (ringChar.charP K₀))).symm
  have : Field.FG K₀ := Field.fg_of_essFiniteType_of_fg k₀ K₀
  have htr_K₀ : Algebra.trdeg k₀ K₀ = (t.card : Cardinal) :=
    trdeg_intermediateField_erase k₀ hs x
  obtain ⟨R, instCR, instDom, instDVR, instAlgR, instFracR, hfgL, hcharL, instAlg_k₀L, htrL⟩ :=
    exists_dvr_of_integralClosure k₀ K₀ K B hchar_K₀ htr_K₀
  have htrL' : (Algebra.trdeg k₀ (IsLocalRing.ResidueField R)).toNat =
      (Algebra.trdeg k₀ K).toNat - 1 := by
    rw [htrL, hcard]
    exact Finset.card_erase_of_mem hxs
  exact ⟨R, instCR, instDom, instDVR, instAlgR, instFracR, hfgL, hcharL, instAlg_k₀L, htrL'⟩

end TrdegStep

section MainTheorem

private lemma fgFieldDim_of_finite (K : Type*) [Field K] [Finite K] : fgFieldDim K = 0 := by
  have hp0 : ringChar K ≠ 0 := by
    obtain ⟨p, hp⟩ := CharP.exists K
    have hpr : p.Prime := CharP.char_is_prime K p
    rw [ringChar.eq K p]
    exact hpr.ne_zero
  let p := ringChar K
  have : CharP K p := ringChar.charP K
  have hprime : p.Prime := (CharP.char_is_prime_or_zero K p).resolve_right hp0
  have : Fact p.Prime := ⟨hprime⟩
  let : Algebra (ZMod p) K := ZMod.algebra K p
  have : Algebra.IsAlgebraic (ZMod p) K := Algebra.IsAlgebraic.of_finite (ZMod p) K
  have htr0 : Algebra.trdeg (ZMod p) K = 0 := by
    obtain ⟨s, hs⟩ := exists_isTranscendenceBasis (ZMod p) K
    have : IsEmpty s := hs.isEmpty_iff_isAlgebraic.mpr inferInstance
    rw [← hs.cardinalMk_eq_trdeg, Cardinal.mk_eq_zero]
  rw [fgFieldDim_of_charP K hp0, htr0, Cardinal.zero_toNat]

private lemma exists_isKSmoothLinearSystem_of_fg_aux (m : ℕ) :
    ∀ (K : Type*) [Field K] [Field.FG K] {n r d : ℕ},
      fgFieldDim K = m → r ≤ n → 1 ≤ d → ¬ ringChar K ∣ Nat.gcd d (n + 1) →
      ∃ F : Fin (r + 1) → MvPolynomial (Fin (n + 1)) K, IsKSmoothLinearSystem d F := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro K _ _ n r d hdim hr hd hp
    rcases eq_or_ne m 0 with rfl | hm0
    · have : Finite K := finite_of_fgFieldDim_eq_zero hdim
      exact exists_isKSmoothLinearSystem_of_finite hr hd hp
    · by_cases hchar0 : ringChar K = 0
      · have : CharZero K := (CharP.ringChar_zero_iff_CharZero K).mp hchar0
        by_cases hdim1 : fgFieldDim K = 1
        · have : NumberField K := numberField_of_charZero_of_fgFieldDim_eq_one hdim1
          obtain ⟨q, hq_lt, hq_prime⟩ := Nat.exists_infinite_primes (Nat.gcd d (n + 1) + 1)
          obtain ⟨R, _, _, _, _, _, hfinL, hcharL⟩ :=
            exists_dvr_residue_finite_of_numberField K q hq_prime
          let L := IsLocalRing.ResidueField R
          have hqg : ¬ ringChar L ∣ Nat.gcd d (n + 1) := by
            rw [hcharL]
            intro hdvd
            have hpos : 0 < Nat.gcd d (n + 1) := Nat.gcd_pos_of_pos_left (n + 1) hd
            have hle := Nat.le_of_dvd hpos hdvd
            omega
          have hL := exists_isKSmoothLinearSystem_of_finite (K := L) hr hd hqg
          exact exists_lift_isKSmoothLinearSystem_of_dvr hL
        · have htr : 0 < (Algebra.trdeg ℚ K).toNat := by
            rw [fgFieldDim_of_charZero] at hdim1
            omega
          obtain ⟨R, _, _, _, _, _, hfgL, hcharL, instAlg, htrL⟩ :=
            exists_dvr_step_of_trdeg_pos ℚ K htr
          let L := IsLocalRing.ResidueField R
          have : Field.FG L := hfgL
          have hcharL0 : ringChar L = 0 := hcharL.trans hchar0
          have : CharZero L := (CharP.ringChar_zero_iff_CharZero L).mp hcharL0
          have hdimL : fgFieldDim L = fgFieldDim K - 1 := by
            rw [fgFieldDim_of_charZero L, fgFieldDim_of_charZero K]
            have hpos : 1 ≤ (Algebra.trdeg ℚ K).toNat := htr
            rw [Nat.add_sub_assoc hpos 1]
            congr 1
            convert htrL
            exact Subsingleton.elim _ _
          have hlt : fgFieldDim L < m := by omega
          have hpL : ¬ ringChar L ∣ Nat.gcd d (n + 1) := by rwa [hcharL]
          exact exists_lift_isKSmoothLinearSystem_of_dvr
            (ih (fgFieldDim L) hlt L rfl hr hd hpL)
      · let p := ringChar K
        have : CharP K p := ringChar.charP K
        have hprime : p.Prime := (CharP.char_is_prime_or_zero K p).resolve_right hchar0
        have : Fact p.Prime := ⟨hprime⟩
        have : Field.FG (ZMod p) := Field.FG.of_finite (ZMod p)
        let : Algebra (ZMod p) K := ZMod.algebra K p
        have htr : 0 < (Algebra.trdeg (ZMod p) K).toNat := by
          rw [← fgFieldDim_of_charP K hchar0]
          omega
        obtain ⟨R, _, _, _, _, _, hfgL, hcharL, instAlg, htrL⟩ :=
          exists_dvr_step_of_trdeg_pos (ZMod p) K htr
        let L := IsLocalRing.ResidueField R
        have : Field.FG L := hfgL
        have : CharP L p := by
          change CharP L (ringChar K)
          rw [← hcharL]
          exact ringChar.charP L
        have hdimL : fgFieldDim L = fgFieldDim K - 1 := by
          let : Algebra (ZMod p) L := instAlg
          rw [fgFieldDim_of_charP L hchar0, fgFieldDim_of_charP K hchar0, htrL]
        have hlt : fgFieldDim L < m := by omega
        have hpL : ¬ ringChar L ∣ Nat.gcd d (n + 1) := by rwa [hcharL]
        exact exists_lift_isKSmoothLinearSystem_of_dvr
          (ih (fgFieldDim L) hlt L rfl hr hd hpL)

/-- Existence part of Theorem `thm:main` (item 2, `arXiv:2207.00918`): over any finitely
generated field `K` and for any `r ≤ n` and `d ≥ 1` with `ringChar K ∤ gcd d (n + 1)`, there
exists a `K`-smooth linear system of projective dimension `r` and degree `d` in `ℙ^n`. -/
theorem exists_isKSmoothLinearSystem_of_fg
    {K : Type*} [Field K] [Field.FG K] {n r d : ℕ}
    (hr : r ≤ n) (hd : 1 ≤ d) (hp : ¬ ringChar K ∣ Nat.gcd d (n + 1)) :
    ∃ F : Fin (r + 1) → MvPolynomial (Fin (n + 1)) K, IsKSmoothLinearSystem d F :=
  exists_isKSmoothLinearSystem_of_fg_aux (fgFieldDim K) K rfl hr hd hp

/-- Theorem `thm:main` of `arXiv:2207.00918`:
1. Over an arbitrary field `K`, no `K`-smooth linear system of degree `d ≥ 2` in `ℙ^n` has
   projective dimension `r ≥ n + 1`.
2. Over a finitely generated field `K`, for any `r ≤ n` and `d ≥ 1` such that
   `ringChar K ∤ gcd d (n + 1)`, there exists a `K`-smooth linear system of projective dimension
   `r` and degree `d` in `ℙ^n`. -/
theorem main_theorem (K : Type*) [Field K] :
    (∀ {n r d : ℕ}, n + 1 ≤ r → 2 ≤ d →
      ∀ F : Fin (r + 1) → MvPolynomial (Fin (n + 1)) K, ¬ IsKSmoothLinearSystem d F) ∧
    (Field.FG K → ∀ {n r d : ℕ}, r ≤ n → 1 ≤ d → ¬ ringChar K ∣ Nat.gcd d (n + 1) →
      ∃ F : Fin (r + 1) → MvPolynomial (Fin (n + 1)) K, IsKSmoothLinearSystem d F) :=
  ⟨fun hr hd F ↦ not_isKSmoothLinearSystem_of_le hr hd F,
    fun _ {_ _ _} hr hd hp ↦ exists_isKSmoothLinearSystem_of_fg hr hd hp⟩

/-- In characteristic `0`, the divisibility condition `p ∤ gcd d (n + 1)` holds automatically for
all `d ≥ 1`, so every finitely generated field of characteristic `0` admits a `K`-smooth linear
system of dimension `r ≤ n` and degree `d ≥ 1` in `ℙ^n`. -/
theorem exists_isKSmoothLinearSystem_of_fg_of_charZero
    {K : Type*} [Field K] [CharZero K] [Field.FG K] {n r d : ℕ}
    (hr : r ≤ n) (hd : 1 ≤ d) :
    ∃ F : Fin (r + 1) → MvPolynomial (Fin (n + 1)) K, IsKSmoothLinearSystem d F := by
  have hp : ¬ ringChar K ∣ Nat.gcd d (n + 1) := by
    rw [ringChar.eq_zero, zero_dvd_iff]
    exact (Nat.gcd_pos_of_pos_left (n + 1) hd).ne'
  exact exists_isKSmoothLinearSystem_of_fg hr hd hp

private lemma not_ringChar_dvd_of_ne_prime {K : Type*} [Field K] {q : ℕ} (hq : q.Prime)
    (hne : ringChar K ≠ q) : ¬ ringChar K ∣ q := by
  intro hdvd
  rcases CharP.char_is_prime_or_zero K (ringChar K) with hp | hp0
  · rcases (Nat.dvd_prime hq).mp hdvd with h1 | heq
    · exact hp.ne_one h1
    · exact hne heq
  · rw [hp0, zero_dvd_iff] at hdvd
    exact hq.ne_zero hdvd

/-- Section 1 pencil corollary (`ℙ²`): over any finitely generated field `K` with `char(K) ≠ 3` and
any `d ≥ 1`, there exists a `K`-smooth pencil (`r = 1`) of degree-`d` curves in `ℙ²`. -/
theorem exists_isKSmoothPencil_P2_of_ringChar_ne_three
    {K : Type*} [Field K] [Field.FG K] (h3 : ringChar K ≠ 3) {d : ℕ} (hd : 1 ≤ d) :
    ∃ F : Fin 2 → MvPolynomial (Fin 3) K, IsKSmoothLinearSystem d F :=
  exists_isKSmoothLinearSystem_of_fg (n := 2) (r := 1) (by decide) hd
    (fun h ↦ not_ringChar_dvd_of_ne_prime (by decide : Nat.Prime 3) h3
      (h.trans (Nat.gcd_dvd_right d 3)))

/-- Section 1 pencil corollary (`ℙ³`): over any finitely generated field `K` with `char(K) ≠ 2` and
any `d ≥ 1`, there exists a `K`-smooth pencil (`r = 1`) of degree-`d` surfaces in `ℙ³`. -/
theorem exists_isKSmoothPencil_P3_of_ringChar_ne_two
    {K : Type*} [Field K] [Field.FG K] (h2 : ringChar K ≠ 2) {d : ℕ} (hd : 1 ≤ d) :
    ∃ F : Fin 2 → MvPolynomial (Fin 4) K, IsKSmoothLinearSystem d F := by
  refine exists_isKSmoothLinearSystem_of_fg (n := 3) (r := 1) (by decide) hd fun h ↦ ?_
  have hd4 : ringChar K ∣ 2 ^ 2 := h.trans (Nat.gcd_dvd_right d 4)
  rcases CharP.char_is_prime_or_zero K (ringChar K) with hp | hp0
  · exact h2 ((Nat.dvd_prime Nat.prime_two).mp
      (hp.dvd_of_dvd_pow hd4) |>.resolve_left hp.ne_one)
  · rw [hp0, zero_dvd_iff] at hd4
    exact absurd hd4 (by decide)

/-- Section 1 pencil corollary (`ℙ⁴`): over any finitely generated field `K` with `char(K) ≠ 5` and
any `d ≥ 1`, there exists a `K`-smooth pencil (`r = 1`) of degree-`d` hypersurfaces in `ℙ⁴`. -/
theorem exists_isKSmoothPencil_P4_of_ringChar_ne_five
    {K : Type*} [Field K] [Field.FG K] (h5 : ringChar K ≠ 5) {d : ℕ} (hd : 1 ≤ d) :
    ∃ F : Fin 2 → MvPolynomial (Fin 5) K, IsKSmoothLinearSystem d F :=
  exists_isKSmoothLinearSystem_of_fg (n := 4) (r := 1) (by decide) hd
    (fun h ↦ not_ringChar_dvd_of_ne_prime (by decide : Nat.Prime 5) h5
      (h.trans (Nat.gcd_dvd_right d 5)))

/-- Section 1 pencil corollary (`ℙ⁵`): over any finitely generated field `K` with `char(K) ≠ 2` and
`char(K) ≠ 3`, and any `d ≥ 1`, there exists a `K`-smooth pencil (`r = 1`) of degree-`d`
hypersurfaces in `ℙ⁵`. -/
theorem exists_isKSmoothPencil_P5_of_ringChar_ne_two_three
    {K : Type*} [Field K] [Field.FG K] (h2 : ringChar K ≠ 2) (h3 : ringChar K ≠ 3)
    {d : ℕ} (hd : 1 ≤ d) :
    ∃ F : Fin 2 → MvPolynomial (Fin 6) K, IsKSmoothLinearSystem d F := by
  refine exists_isKSmoothLinearSystem_of_fg (n := 5) (r := 1) (by decide) hd fun h ↦ ?_
  have hd6 : ringChar K ∣ 2 * 3 := h.trans (Nat.gcd_dvd_right d 6)
  rcases CharP.char_is_prime_or_zero K (ringChar K) with hp | hp0
  · rcases hp.dvd_mul.mp hd6 with hd2 | hd3
    · exact not_ringChar_dvd_of_ne_prime (by decide : Nat.Prime 2) h2 hd2
    · exact not_ringChar_dvd_of_ne_prime (by decide : Nat.Prime 3) h3 hd3
  · rw [hp0, zero_dvd_iff] at hd6
    exact absurd hd6 (by decide)

end MainTheorem

section NonVacuity

/-- Non-vacuity witness over `ℚ`: `Field.FG ℚ`, `fgFieldDim ℚ = 1`, and for any `r ≤ n` and
`d ≥ 1`, `ℚ` admits a `ℚ`-smooth linear system of dimension `r` and degree `d` in `ℙ^n`. -/
theorem exists_isKSmoothLinearSystem_rat {n r d : ℕ} (hr : r ≤ n) (hd : 1 ≤ d) :
    Field.FG ℚ ∧ fgFieldDim ℚ = 1 ∧
      ∃ F : Fin (r + 1) → MvPolynomial (Fin (n + 1)) ℚ, IsKSmoothLinearSystem d F := by
  refine ⟨inferInstance, ?_, exists_isKSmoothLinearSystem_of_fg_of_charZero hr hd⟩
  have htr : Algebra.trdeg ℚ ℚ = 0 := by
    obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ℚ ℚ
    have : IsEmpty s := hs.isEmpty_iff_isAlgebraic.mpr inferInstance
    rw [← hs.cardinalMk_eq_trdeg, Cardinal.mk_eq_zero]
  rw [fgFieldDim_of_charZero, htr, Cardinal.zero_toNat, add_zero]

/-- Non-vacuity witness over `RatFunc (ZMod 2)`: `Field.FG (RatFunc (ZMod 2))`, `ringChar = 2`,
and `RatFunc (ZMod 2)` admits a `2`-dimensional smooth linear system of quadrics in `ℙ²`. -/
theorem exists_isKSmoothLinearSystem_ratFunc_zmod_two :
    Field.FG (RatFunc (ZMod 2)) ∧ ringChar (RatFunc (ZMod 2)) = 2 ∧
      ∃ F : Fin 3 → MvPolynomial (Fin 3) (RatFunc (ZMod 2)), IsKSmoothLinearSystem 2 F := by
  have : Field.FG (ZMod 2) := Field.FG.of_finite (ZMod 2)
  have hfg : Field.FG (RatFunc (ZMod 2)) := field_fg_ratFunc (ZMod 2)
  have hchar : ringChar (RatFunc (ZMod 2)) = 2 :=
    (ringChar_ratFunc (ZMod 2)).trans (ZMod.ringChar_zmod_n 2)
  refine ⟨hfg, hchar, exists_isKSmoothLinearSystem_of_fg (K := RatFunc (ZMod 2)) (n := 2) (r := 2)
    (d := 2) le_rfl (by decide) ?_⟩
  rw [hchar]
  decide

/-- Non-vacuity witness over `RatFunc ℚ`: `Field.FG (RatFunc ℚ)`, `CharZero (RatFunc ℚ)`, and
for any `r ≤ n` and `d ≥ 1`, `RatFunc ℚ` admits a smooth linear system of dimension `r` and
degree `d` in `ℙ^n`. -/
theorem exists_isKSmoothLinearSystem_ratFunc_rat {n r d : ℕ} (hr : r ≤ n) (hd : 1 ≤ d) :
    Field.FG (RatFunc ℚ) ∧ CharZero (RatFunc ℚ) ∧
      ∃ F : Fin (r + 1) → MvPolynomial (Fin (n + 1)) (RatFunc ℚ), IsKSmoothLinearSystem d F :=
  ⟨inferInstance, inferInstance, exists_isKSmoothLinearSystem_of_fg_of_charZero hr hd⟩

end NonVacuity

end Papers.arxiv_2207_00918
