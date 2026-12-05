module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Om Prakash, "A note on class number of
   certain real cyclotomic field", arXiv:2205.07016 (v1), https://arxiv.org/abs/2205.07016.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.NumberTheory.NumberField.CMField
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import TauCeti.NumberTheory.NumberField.QuadraticAlgebra
public import TauCeti.RingTheory.ClassGroup.Basic

import PaperLib.NumberTheory.NumberField.RootDiscriminant
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois
import TauCeti.LinearAlgebra.Dimension.IsQuadraticExtension
import TauCeti.NumberTheory.NumberField.ClassNumber.Minkowski
import TauCeti.NumberTheory.NumberField.Cyclotomic.MaximalRealSubfield
import TauCeti.NumberTheory.NumberField.Cyclotomic.NormValuation
import TauCeti.NumberTheory.NumberField.Quadratic.InfinitePlace
import TauCeti.NumberTheory.NumberField.Quadratic.Model

/-!
# Shared Class Number and Real Cyclotomic Tools

This module provides reusable helper lemmas and cyclotomic ideal-norm tools proved in Lean with
standard Lean axioms for the concrete class-number computations in `arXiv:2205.07016v1`:

- `nrComplexPlaces_quadraticAlgebra_of_nonneg`: a non-negative integer radicand yields a totally
  real quadratic field with `nrComplexPlaces = 0`.
- `prime_under_int_spec` and `classNumber_eq_one_of_forall_norm_le`: Minkowski-bound reduction
  for showing `NumberField.classNumber L = 1`.
- `maximalRealIntermediateField`, `mem_maximalRealSubfield_add_inv`, `realCyclotomicElement`,
  `realCyclotomicToAmbient`: algebraic integer and embedding helpers for maximal real
  cyclotomic subfields.
- `absNorm_ge_pow_of_cyclotomic_dvd`: inertia-degree lower bound `p ^ r ≤ Ideal.absNorm v.asIdeal`
  from subfield inertia at level `n ∣ m`.
- `eq_span_singleton_of_pow_eq_natCast_mul_unit` and
  `classGroupMk_eq_one_of_pow_eq_natCast_mul_unit`: deducing principality of primes above `p`
  from `x ^ e = p * u` and the norm lower bound `p ^ f ≤ Ideal.absNorm v.asIdeal`.
- `finrank_maximalReal_cyclotomic`, `nrComplexPlaces_maximalReal_cyclotomic`,
  `natAbs_discr_maximalReal_cyclotomic_sq_le`: degree, complex-place count, and discriminant
  tower bound for `ℚ(ζ_m)⁺`.
-/

@[expose] public section

namespace Papers.arxiv_2205_07016

open IsDedekindDomain NumberField TauCeti
open scoped NumberField

/-! ### 1. Quadratic Total Reality and Minkowski Reduction -/

/-- A quadratic field `ℚ(√d)` with non-negative nonsquare integer radicand `d` has no complex
infinite places. -/
theorem nrComplexPlaces_quadraticAlgebra_of_nonneg {d : ℤ} [Fact (¬ IsSquare d)]
    (hd : 0 ≤ d) :
    NumberField.InfinitePlace.nrComplexPlaces (QuadraticAlgebra ℚ (d : ℚ) 0) = 0 := by
  have : NumberField.IsTotallyReal (QuadraticAlgebra ℚ (d : ℚ) 0) :=
    NumberField.isTotallyReal_of_minpoly_eq_X_sq_sub_C_of_nonneg
      (QuadraticAlgebra.minpoly_integralSqrt_omega (d := d))
      (QuadraticAlgebra.adjoin_integralSqrt_omega (d := d)) hd
  exact NumberField.IsTotallyReal.nrComplexPlaces_eq_zero _

/-- Basic properties of the rational prime `p = Ideal.absNorm (v.asIdeal.under ℤ)` below a
height-one prime ideal `v` of `𝓞 L`. -/
theorem prime_under_int_spec {L : Type*} [Field L] [NumberField L]
    (v : HeightOneSpectrum (𝓞 L)) :
    let p := Ideal.absNorm (v.asIdeal.under ℤ)
    p.Prime ∧ v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) ∧
      0 < v.asIdeal.inertiaDeg ℤ ∧ Ideal.absNorm v.asIdeal = p ^ v.asIdeal.inertiaDeg ℤ ∧
      p ≤ Ideal.absNorm v.asIdeal ∧ (p : 𝓞 L) ∈ v.asIdeal := by
  intro p
  have hp_prime : p.Prime := by
    rw [Int.prime_absNorm, Ideal.prime_iff_isPrime (Ideal.IsIntegral.under_ne_bot ℤ v.ne_bot)]
    infer_instance
  have hover : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) :=
    ⟨by rw [Int.ideal_span_absNorm_eq_self]⟩
  let _ : Fact p.Prime := ⟨hp_prime⟩
  have hpos : 0 < v.asIdeal.inertiaDeg ℤ := Ideal.inertiaDeg_pos v.asIdeal ℤ
  have hpow : Ideal.absNorm v.asIdeal = p ^ v.asIdeal.inertiaDeg ℤ :=
    (Ideal.pow_inertiaDeg p v.asIdeal).symm
  have hle : p ≤ Ideal.absNorm v.asIdeal := by
    rw [hpow]
    exact Nat.le_self_pow hpos.ne' p
  have hmem : (p : 𝓞 L) ∈ v.asIdeal := by
    have hpz : (p : ℤ) ∈ v.asIdeal.under ℤ := by
      rw [← hover.over]
      exact Ideal.subset_span rfl
    simpa using hpz
  exact ⟨hp_prime, hover, hpos, hpow, hle, hmem⟩

/-- If the Minkowski bound of a number field `L` is at most `B` and every height-one prime ideal
of norm at most `B` is principal, then `NumberField.classNumber L = 1`. -/
theorem classNumber_eq_one_of_forall_norm_le {L : Type*} [Field L] [NumberField L]
    {B : ℝ}
    (hB : (4 / Real.pi) ^ NumberField.InfinitePlace.nrComplexPlaces L *
      ((Nat.factorial (Module.finrank ℚ L) : ℝ) /
        (Module.finrank ℚ L) ^ (Module.finrank ℚ L) *
        Real.sqrt |NumberField.discr L|) ≤ B)
    (hv : ∀ v : HeightOneSpectrum (𝓞 L), (Ideal.absNorm v.asIdeal : ℝ) ≤ B →
      v.classGroupMk = 1) :
    NumberField.classNumber L = 1 := by
  have htop := TauCeti.NumberField.closure_classGroupMk_image_absNorm_le_eq_top L hB
  have hle : Subgroup.closure (HeightOneSpectrum.classGroupMk ''
      {v : HeightOneSpectrum (𝓞 L) | (Ideal.absNorm v.asIdeal : ℝ) ≤ B}) ≤ ⊥ := by
    rw [Subgroup.closure_le]
    rintro _ ⟨v, hvb, rfl⟩
    exact hv v hvb
  rw [htop] at hle
  rw [NumberField.classNumber, Fintype.card_eq_one_iff]
  exact ⟨1, fun C ↦ Subgroup.mem_bot.mp (hle (Subgroup.mem_top C))⟩

/-! ### 2. Maximal Real Subfield Elements and Ambient Ring Homomorphism -/

/-- Every rational scalar lies in `NumberField.maximalRealSubfield F`. -/
theorem mem_maximalRealSubfield_ratCast {F : Type*} [Field F] (q : ℚ) :
    (q : F) ∈ NumberField.maximalRealSubfield F := by
  rw [NumberField.mem_maximalRealSubfield_iff]
  intro ψ
  simp

/-- The maximal real subfield of `F` packaged as an `IntermediateField ℚ F`. -/
def maximalRealIntermediateField (F : Type*) [Field F] [CharZero F] :
    IntermediateField ℚ F :=
  (NumberField.maximalRealSubfield F).toIntermediateField mem_maximalRealSubfield_ratCast

/-- The underlying subfield of `maximalRealIntermediateField F` is
`NumberField.maximalRealSubfield F`. -/
theorem maximalRealIntermediateField_toSubfield (F : Type*) [Field F] [CharZero F] :
    (maximalRealIntermediateField F).toSubfield = NumberField.maximalRealSubfield F := by
  rw [maximalRealIntermediateField]
  rfl

/-- Membership in `maximalRealIntermediateField F` coincides with membership in
`NumberField.maximalRealSubfield F`. -/
@[simp]
theorem mem_maximalRealIntermediateField {F : Type*} [Field F] [CharZero F] (x : F) :
    x ∈ maximalRealIntermediateField F ↔ x ∈ NumberField.maximalRealSubfield F :=
  Iff.rfl

/-- For a primitive `n`-th root of unity `ζ` in a cyclotomic extension `F` of `ℚ`,
`ζ ^ k + (ζ ^ k)⁻¹` lies in `NumberField.maximalRealSubfield F`. -/
theorem mem_maximalRealSubfield_add_inv {F : Type*} [Field F] [NumberField F]
    {n : ℕ} [NeZero n] [IsCyclotomicExtension {n} ℚ F] (ζ : F) (hζ : IsPrimitiveRoot ζ n)
    (k : ℕ) :
    ζ ^ k + (ζ ^ k)⁻¹ ∈ NumberField.maximalRealSubfield F := by
  rw [← TauCeti.IsCyclotomicExtension.Rat.galEquivZMod_symm_neg_one_apply_eq_self_iff n]
  let τ := (IsCyclotomicExtension.Rat.galEquivZMod n F).symm (-1)
  have hτζ : τ ζ = ζ⁻¹ := by
    rw [IsCyclotomicExtension.Rat.galEquivZMod_apply_of_pow_eq n F τ hζ.pow_eq_one,
      MulEquiv.apply_symm_apply]
    let m := ((-1 : (ZMod n)ˣ) : ZMod n).val
    obtain ⟨q, hq⟩ := (ZMod.natCast_eq_zero_iff (m + 1) n).1 (by
      rw [Nat.cast_add, ZMod.natCast_zmod_val, Units.val_neg, Units.val_one, Nat.cast_one,
        neg_add_cancel])
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← pow_succ, hq, pow_mul, hζ.pow_eq_one, one_pow]
  rw [map_add, map_inv₀, map_pow, hτζ, inv_pow, inv_inv, add_comm]

/-- Package an algebraic integer `x : F` lying in `NumberField.maximalRealSubfield F` as an
element of `𝓞 (NumberField.maximalRealSubfield F)`. -/
def realCyclotomicElement {F : Type*} [Field F] [Algebra ℤ F]
    (x : F) (hx : x ∈ NumberField.maximalRealSubfield F) (hint : IsIntegral ℤ x) :
    𝓞 (NumberField.maximalRealSubfield F) :=
  ⟨⟨x, hx⟩, by
    obtain ⟨p, hp, hpx⟩ := hint
    refine ⟨p, hp, Subtype.ext ?_⟩
    have hcomp : ((NumberField.maximalRealSubfield F).subtype).comp
        (algebraMap ℤ (NumberField.maximalRealSubfield F)) = algebraMap ℤ F :=
      RingHom.ext_int _ _
    change ((NumberField.maximalRealSubfield F).subtype)
      (Polynomial.eval₂ (algebraMap ℤ (NumberField.maximalRealSubfield F)) ⟨x, hx⟩ p) = 0
    rw [Polynomial.hom_eval₂, hcomp]
    exact hpx⟩

/-- Inclusion ring homomorphism from `𝓞 (NumberField.maximalRealSubfield F)` into `F`. -/
def realCyclotomicToAmbient (F : Type*) [Field F] :
    𝓞 (NumberField.maximalRealSubfield F) →+* F :=
  (NumberField.maximalRealSubfield F).subtype.comp
    (algebraMap (𝓞 (NumberField.maximalRealSubfield F)) (NumberField.maximalRealSubfield F))

/-- The inclusion `realCyclotomicToAmbient F` is injective. -/
theorem realCyclotomicToAmbient_injective (F : Type*) [Field F] :
    Function.Injective (realCyclotomicToAmbient F) :=
  (NumberField.maximalRealSubfield F).subtype.injective.comp
    (FaithfulSMul.algebraMap_injective _ _)

/-- Evaluation of `realCyclotomicToAmbient F` on `realCyclotomicElement x hx hint`. -/
@[simp]
theorem realCyclotomicToAmbient_element {F : Type*} [Field F] [Algebra ℤ F]
    (x : F) (hx : x ∈ NumberField.maximalRealSubfield F) (hint : IsIntegral ℤ x) :
    realCyclotomicToAmbient F (realCyclotomicElement x hx hint) = x := by
  rw [realCyclotomicToAmbient, realCyclotomicElement]
  rfl

/-! ### 3. Cyclotomic Inertia Lower Bounds and Principality Tools -/

/-- If `n ∣ m` (`0 < n`, `0 < m`), `p` is prime with `p.Coprime n`, and no `k` with `1 ≤ k < r`
satisfies `(p : ZMod n) ^ k = ±1`, then every height-one prime ideal `v` of `𝓞 (ℚ(ζ_m)⁺)` lying
over `p` satisfies `p ^ r ≤ Ideal.absNorm v.asIdeal`. -/
theorem absNorm_ge_pow_of_cyclotomic_dvd {n m p r : ℕ}
    (hn : 0 < n) (hm : 0 < m) (hnm : n ∣ m) (hp_prime : p.Prime) (hp_cop : p.Coprime n)
    (hr : ∀ k : ℕ, 1 ≤ k → k < r → (p : ZMod n) ^ k ≠ 1 ∧ (p : ZMod n) ^ k ≠ -1)
    (v : HeightOneSpectrum (𝓞 (NumberField.maximalRealSubfield (CyclotomicField m ℚ))))
    (hv : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})) :
    p ^ r ≤ Ideal.absNorm v.asIdeal := by
  by_cases hr0 : r = 0
  · subst hr0
    rw [pow_zero]
    exact Ideal.absNorm_pos_of_nonZeroDivisors ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩
  let _ : NeZero n := ⟨hn.ne'⟩
  let _ : NeZero m := ⟨hm.ne'⟩
  let _ : NeZero (n : ℚ) := ⟨Nat.cast_ne_zero.mpr hn.ne'⟩
  let _ : NeZero (m : ℚ) := ⟨Nat.cast_ne_zero.mpr hm.ne'⟩
  let Fn := CyclotomicField n ℚ
  let Fm := CyclotomicField m ℚ
  let KnPlus : IntermediateField ℚ Fn := maximalRealIntermediateField Fn
  let Km := NumberField.maximalRealSubfield Fm
  let _ : IsCyclotomicExtension {n} ℚ Fn := CyclotomicField.isCyclotomicExtension n ℚ
  let _ : IsCyclotomicExtension {m} ℚ Fm := CyclotomicField.isCyclotomicExtension m ℚ
  have hζn : IsPrimitiveRoot (IsCyclotomicExtension.zeta n ℚ Fn) n :=
    IsCyclotomicExtension.zeta_spec n ℚ Fn
  have hζm : IsPrimitiveRoot (IsCyclotomicExtension.zeta m ℚ Fm) m :=
    IsCyclotomicExtension.zeta_spec m ℚ Fm
  have hmn_ne : m / n ≠ 0 := by
    intro h0
    have hmul := Nat.div_mul_cancel hnm
    rw [h0, zero_mul] at hmul
    exact hm.ne' hmul.symm
  have hξ : IsPrimitiveRoot (IsCyclotomicExtension.zeta m ℚ Fm ^ (m / n)) n := by
    have h := hζm.pow_of_dvd hmn_ne (Nat.div_dvd_of_dvd hnm)
    rwa [Nat.div_div_self hnm hm.ne'] at h
  let pb : PowerBasis ℚ Fn := IsPrimitiveRoot.powerBasis ℚ hζn
  have hmin_eq : minpoly ℚ (IsCyclotomicExtension.zeta n ℚ Fn) =
      Polynomial.cyclotomic n ℚ := by
    have h1 := minpoly.isIntegrallyClosed_eq_field_fractions' (R := ℤ) (K := ℚ)
      (S := Fn) (hζn.isIntegral hn)
    have h2 : Polynomial.cyclotomic n ℤ = minpoly ℤ (IsCyclotomicExtension.zeta n ℚ Fn) :=
      Polynomial.cyclotomic_eq_minpoly hζn hn
    rw [h1, ← h2, Polynomial.map_cyclotomic]
  have haeval : Polynomial.aeval (IsCyclotomicExtension.zeta m ℚ Fm ^ (m / n))
      (minpoly ℚ pb.gen) = 0 := by
    rw [IsPrimitiveRoot.powerBasis_gen, hmin_eq, Polynomial.aeval_def,
      ← Polynomial.eval_map, Polynomial.map_cyclotomic]
    exact (Polynomial.isRoot_cyclotomic_iff (n := n) (R := Fm)).mpr hξ
  let φ : Fn →ₐ[ℚ] Fm := pb.lift (IsCyclotomicExtension.zeta m ℚ Fm ^ (m / n)) haeval
  let φPlus : KnPlus.toSubfield →+* Km :=
    { toFun := fun x ↦ ⟨φ (x : Fn), fun ψ ↦ x.2 (ψ.comp φ.toRingHom)⟩
      map_one' := Subtype.ext (map_one φ)
      map_mul' := fun x y ↦ Subtype.ext (map_mul φ (x : Fn) (y : Fn))
      map_zero' := Subtype.ext (map_zero φ)
      map_add' := fun x y ↦ Subtype.ext (map_add φ (x : Fn) (y : Fn)) }
  let φInt : 𝓞 KnPlus.toSubfield →+* 𝓞 Km := NumberField.RingOfIntegers.mapRingHom φPlus
  have hφInt_inj : Function.Injective φInt := fun x y hxy ↦ by
    ext1
    exact Subtype.ext (φ.injective (congrArg (fun z : 𝓞 Km ↦ ((z : Km) : Fm)) hxy))
  let _ : Algebra (𝓞 KnPlus.toSubfield) (𝓞 Km) := φInt.toAlgebra
  let _ : FaithfulSMul (𝓞 KnPlus.toSubfield) (𝓞 Km) :=
    (faithfulSMul_iff_algebraMap_injective (𝓞 KnPlus.toSubfield) (𝓞 Km)).mpr hφInt_inj
  let _ : Algebra.IsIntegral (𝓞 KnPlus.toSubfield) (𝓞 Km) :=
    ⟨fun y ↦ (RingOfIntegers.isIntegral y).tower_top⟩
  let _ : IsScalarTower ℤ (𝓞 KnPlus.toSubfield) (𝓞 Km) :=
    IsScalarTower.of_algebraMap_eq fun z ↦ by
      ext1
      exact Subtype.ext (by
        change (z : Fm) = φ (z : Fn)
        exact (map_intCast φ z).symm)
  let _ : Module.Finite (𝓞 KnPlus.toSubfield) (𝓞 Km) :=
    Module.Finite.of_restrictScalars_finite ℤ (𝓞 KnPlus.toSubfield) (𝓞 Km)
  let Q : Ideal (𝓞 KnPlus.toSubfield) := v.asIdeal.under (𝓞 KnPlus.toSubfield)
  let _ : Q.IsPrime := Ideal.IsPrime.under (𝓞 KnPlus.toSubfield) v.asIdeal
  have hQ_ne : Q ≠ ⊥ := Ideal.IsIntegral.under_ne_bot (𝓞 KnPlus.toSubfield) v.ne_bot
  let _ : Q.IsMaximal := Ring.DimensionLEOne.maximalOfPrime hQ_ne inferInstance
  let _ : Q.LiesOver (Ideal.span {(p : ℤ)}) := ⟨by rw [Ideal.under_under, ← hv.over]⟩
  let _ : v.asIdeal.LiesOver Q := ⟨rfl⟩
  let _ : Fact p.Prime := ⟨hp_prime⟩
  have hid_tower : v.asIdeal.inertiaDeg ℤ =
      Q.inertiaDeg ℤ * v.asIdeal.inertiaDeg (𝓞 KnPlus.toSubfield) :=
    Ideal.inertiaDeg_tower (R := ℤ) Q v.asIdeal
  have hid_pos1 : 0 < Q.inertiaDeg ℤ := Ideal.inertiaDeg_pos Q ℤ
  have hid_pos2 : 0 < v.asIdeal.inertiaDeg (𝓞 KnPlus.toSubfield) :=
    Ideal.inertiaDeg_pos v.asIdeal (𝓞 KnPlus.toSubfield)
  have hid_le : Q.inertiaDeg ℤ ≤ v.asIdeal.inertiaDeg ℤ := by
    have h1 : Q.inertiaDeg ℤ ≤ Q.inertiaDeg ℤ * v.asIdeal.inertiaDeg (𝓞 KnPlus.toSubfield) :=
      Nat.le_mul_of_pos_right _ hid_pos2
    rwa [← hid_tower] at h1
  have hfix := TauCeti.NumberField.galEquivZMod_symm_pow_inertiaDeg_mem_fixingSubgroup
    (n := n) (F := Fn) (p := p) hp_cop KnPlus Q
  have hsub_eq : IntermediateField.fixedField
      (Subgroup.zpowers ((IsCyclotomicExtension.Rat.galEquivZMod n Fn).symm (-1))) = KnPlus := by
    apply IntermediateField.toSubfield_injective
    exact
      TauCeti.IsCyclotomicExtension.Rat.toSubfield_fixedField_zpowers_galEquivZMod_symm_neg_one n Fn
  have hfix_sub : KnPlus.fixingSubgroup =
      Subgroup.zpowers ((IsCyclotomicExtension.Rat.galEquivZMod n Fn).symm (-1)) := by
    rw [← hsub_eq]
    exact IntermediateField.fixingSubgroup_fixedField _
  rw [hfix_sub, Subgroup.mem_zpowers_iff] at hfix
  obtain ⟨m_zpow, hm_zpow⟩ := hfix
  have hunit_eq : (-1 : (ZMod n)ˣ) ^ m_zpow = ZMod.unitOfCoprime p hp_cop ^ Q.inertiaDeg ℤ := by
    have h1 := congrArg (IsCyclotomicExtension.Rat.galEquivZMod n Fn) hm_zpow
    simpa only [map_zpow, map_pow, MulEquiv.apply_symm_apply] using h1
  have hpm_unit : (-1 : (ZMod n)ˣ) ^ m_zpow = 1 ∨ (-1 : (ZMod n)ˣ) ^ m_zpow = -1 := by
    have htwo : (-1 : (ZMod n)ˣ) ^ (2 : ℤ) = 1 := by
      rw [show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast, neg_one_sq]
    rcases Int.even_or_odd m_zpow with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · left
      rw [← two_mul, zpow_mul, htwo, one_zpow]
    · right
      rw [zpow_add, zpow_mul, htwo, one_zpow, one_mul, zpow_one]
  have hpm_zmod : (p : ZMod n) ^ Q.inertiaDeg ℤ = 1 ∨ (p : ZMod n) ^ Q.inertiaDeg ℤ = -1 := by
    rcases hpm_unit with h | h
    · left
      have hval := congrArg Units.val (hunit_eq.symm.trans h)
      simpa using hval
    · right
      have hval := congrArg Units.val (hunit_eq.symm.trans h)
      simpa using hval
  have hr_le : r ≤ Q.inertiaDeg ℤ := by
    by_contra hlt
    push Not at hlt
    have hneq := hr (Q.inertiaDeg ℤ) hid_pos1 hlt
    rcases hpm_zmod with h | h
    · exact hneq.1 h
    · exact hneq.2 h
  rw [← Ideal.pow_inertiaDeg p v.asIdeal]
  exact Nat.pow_le_pow_right hp_prime.pos (hr_le.trans hid_le)

/-- If `x ^ e = (p : 𝓞 L) * u` for a unit `u` in `𝓞 L`, where `[L : ℚ] = e * f` and `v` is a
height-one prime ideal above `p` with `p ^ f ≤ Ideal.absNorm v.asIdeal`, then `v.asIdeal` is the
principal ideal generated by `x`. -/
theorem eq_span_singleton_of_pow_eq_natCast_mul_unit {L : Type*} [Field L] [NumberField L]
    {p e f : ℕ} (hp : p.Prime) (he : 1 ≤ e) (hdeg : Module.finrank ℚ L = e * f)
    {x u u_inv : 𝓞 L} (huv : u * u_inv = 1) (hx : x ^ e = (p : 𝓞 L) * u)
    (v : HeightOneSpectrum (𝓞 L)) (hv : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}))
    (hnorm : p ^ f ≤ Ideal.absNorm v.asIdeal) :
    v.asIdeal = Ideal.span {x} := by
  have hu : IsUnit u := isUnit_iff_exists_inv.mpr ⟨u_inv, huv⟩
  have hpow_span : Ideal.span {x} ^ e = Ideal.span {(p : 𝓞 L)} := by
    rw [Ideal.span_singleton_pow, hx, Ideal.span_singleton_mul_right_unit hu]
  have hnorm_p : Ideal.absNorm (Ideal.span {(p : 𝓞 L)}) = p ^ (e * f) := by
    rw [Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank, hdeg]
  have hnorm_x : Ideal.absNorm (Ideal.span {x}) = p ^ f := by
    have hpow : Ideal.absNorm (Ideal.span {x}) ^ e = (p ^ f) ^ e := by
      rw [← map_pow, hpow_span, hnorm_p, ← pow_mul, mul_comm e f, pow_mul]
    exact Nat.pow_left_injective (by omega) hpow
  have hmem_p : (p : 𝓞 L) ∈ v.asIdeal := by
    have hpz : (p : ℤ) ∈ v.asIdeal.under ℤ := by
      rw [← hv.over]
      exact Ideal.subset_span rfl
    simpa using hpz
  have hle_x : Ideal.span {x} ≤ v.asIdeal := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    refine v.isPrime.mem_of_pow_mem e ?_
    have hx_pow : x ^ e ∈ Ideal.span {x} ^ e := by
      rw [Ideal.span_singleton_pow]
      exact Ideal.subset_span rfl
    rw [hpow_span] at hx_pow
    exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hmem_p) hx_pow
  obtain ⟨J, hJ⟩ := Ideal.dvd_iff_le.mpr hle_x
  have hnorm_mul : Ideal.absNorm (Ideal.span {x}) =
      Ideal.absNorm v.asIdeal * Ideal.absNorm J := by
    rw [hJ, map_mul]
  have hnorm_v_le : Ideal.absNorm v.asIdeal ≤ p ^ f := by
    rw [← hnorm_x]
    exact Nat.le_of_dvd (by rw [hnorm_x]; exact pow_pos hp.pos f)
      ⟨Ideal.absNorm J, hnorm_mul⟩
  have hnorm_v_eq : Ideal.absNorm v.asIdeal = p ^ f := le_antisymm hnorm_v_le hnorm
  have hJ_norm : Ideal.absNorm J = 1 := by
    rw [hnorm_x, hnorm_v_eq] at hnorm_mul
    have hpos : 0 < p ^ f := pow_pos hp.pos f
    nlinarith
  have hJ_top : J = ⊤ := Ideal.absNorm_eq_one_iff.mp hJ_norm
  rw [hJ, hJ_top, Ideal.mul_top]

/-- Under the hypotheses of `eq_span_singleton_of_pow_eq_natCast_mul_unit`, the ideal class of `v`
in `ClassGroup (𝓞 L)` is trivial. -/
theorem classGroupMk_eq_one_of_pow_eq_natCast_mul_unit {L : Type*} [Field L] [NumberField L]
    {p e f : ℕ} (hp : p.Prime) (he : 1 ≤ e) (hdeg : Module.finrank ℚ L = e * f)
    {x u u_inv : 𝓞 L} (huv : u * u_inv = 1) (hx : x ^ e = (p : 𝓞 L) * u)
    (v : HeightOneSpectrum (𝓞 L)) (hv : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}))
    (hnorm : p ^ f ≤ Ideal.absNorm v.asIdeal) :
    v.classGroupMk = 1 := by
  have heq := eq_span_singleton_of_pow_eq_natCast_mul_unit hp he hdeg huv hx v hv hnorm
  rw [HeightOneSpectrum.classGroupMk_eq_mk0, ClassGroup.mk0_eq_one_iff]
  exact ⟨⟨x, heq⟩⟩

/-! ### 4. Degree, Complex Places, and Discriminant Tower Bound for `ℚ(ζ_m)⁺` -/

/-- The degree `[ℚ(ζ_m)⁺ : ℚ]` equals `φ(m) / 2` for `m > 2`. -/
theorem finrank_maximalReal_cyclotomic (m : ℕ) [NeZero m] (hm : 2 < m) :
    Module.finrank ℚ (NumberField.maximalRealSubfield (CyclotomicField m ℚ)) = m.totient / 2 := by
  have : NeZero (m : ℚ) := ⟨Nat.cast_ne_zero.mpr (NeZero.ne m)⟩
  let F := CyclotomicField m ℚ
  let K := NumberField.maximalRealSubfield F
  have : IsCyclotomicExtension {m} ℚ F := CyclotomicField.isCyclotomicExtension m ℚ
  have : NumberField.IsCMField F :=
    IsCyclotomicExtension.Rat.isCMField F ⟨m, Set.mem_singleton m, hm⟩
  have : Algebra.IsQuadraticExtension K F := NumberField.IsCMField.isQuadraticExtension F
  have hmul := Module.finrank_mul_finrank ℚ K F
  rw [Algebra.IsQuadraticExtension.finrank_eq_two K F,
    IsCyclotomicExtension.Rat.finrank m F] at hmul
  exact Nat.eq_div_of_mul_eq_left (by decide) hmul

/-- The maximal real cyclotomic subfield `ℚ(ζ_m)⁺` is totally real, so `nrComplexPlaces = 0`. -/
theorem nrComplexPlaces_maximalReal_cyclotomic (m : ℕ) :
    NumberField.InfinitePlace.nrComplexPlaces
      (NumberField.maximalRealSubfield (CyclotomicField m ℚ)) = 0 :=
  NumberField.IsTotallyReal.nrComplexPlaces_eq_zero _

/-- The discriminant of `ℚ(ζ_m)⁺` satisfies `|Δ(ℚ(ζ_m)⁺)|² ≤ |Δ(ℚ(ζ_m))|` for `m > 2`. -/
theorem natAbs_discr_maximalReal_cyclotomic_sq_le (m : ℕ) [NeZero m] (hm : 2 < m) :
    (NumberField.discr (NumberField.maximalRealSubfield (CyclotomicField m ℚ))).natAbs ^ 2 ≤
      (NumberField.discr (CyclotomicField m ℚ)).natAbs := by
  have : NeZero (m : ℚ) := ⟨Nat.cast_ne_zero.mpr (NeZero.ne m)⟩
  let F := CyclotomicField m ℚ
  let K := NumberField.maximalRealSubfield F
  have : IsCyclotomicExtension {m} ℚ F := CyclotomicField.isCyclotomicExtension m ℚ
  have : NumberField.IsCMField F :=
    IsCyclotomicExtension.Rat.isCMField F ⟨m, Set.mem_singleton m, hm⟩
  have : Algebra.IsQuadraticExtension K F := NumberField.IsCMField.isQuadraticExtension F
  have htower := NumberField.natAbs_discr_eq_pow_mul_absNorm_relDiscr K F
  rw [Algebra.IsQuadraticExtension.finrank_eq_two K F] at htower
  have hone := NumberField.one_le_absNorm_relDiscr K F
  nlinarith

end Papers.arxiv_2205_07016
