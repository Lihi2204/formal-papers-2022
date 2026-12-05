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
public import Mathlib.FieldTheory.SeparableClosure
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import Mathlib.RingTheory.Unramified.Locus
public import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.RayClassField

import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import TauCeti.NumberTheory.Multiquadratic.Cyclotomic.Embedding
import TauCeti.NumberTheory.NumberField.Cyclotomic.MaximalRealSubfield
import TauCeti.NumberTheory.NumberField.Frobenius.FixedField.Inertia
import TauCeti.NumberTheory.NumberField.Inertia
import TauCeti.NumberTheory.NumberField.InfinitePlace.Basic
import TauCeti.RingTheory.Unramified.AlgEquiv

/-!
# General Number-Field Tower Class-Number Divisibility

This module formalizes in Lean with standard Lean axioms the general class-number divisibility
mechanism for number-field towers together with the canonical embedding of `ℚ(√d)` into
`ℚ(ζ_{4d})⁺`, supporting the formalization of Section 1 of Om Prakash, *"A note on the class
number of certain real cyclotomic fields"* (`arXiv:2205.07016v1`).

## Main declarations

- `Papers.«arxiv-2205.07016».isUnramifiedAt_of_algEquiv_base`: transports unramifiedness at a
  prime of `𝓞 L₁` over `𝓞 K₁` along a compatible pair of `k`-algebra equivalences.
- `Papers.«arxiv-2205.07016».classNumber_dvd_finrank_inf_mul_classNumber`: for a finite extension
  `L / K` of number fields with embedding `ι : L →ₐ[K] SeparableClosure K` and Hilbert class
  field `H_K` of `K`, `classNumber K ∣ [H_K ⊓ ι(L) : K] * classNumber L`.
- `Papers.«arxiv-2205.07016».nonempty_algHom_quadraticAlgebra_realCyclotomic`: for every positive
  natural number `d`, the real quadratic field model `ℚ(√d)` embeds over `ℚ` into the maximal
  real subfield `ℚ(ζ_{4d})⁺`.

## Source correspondence

- `main.tex` (`arXiv:2205.07016v1`, Section 1 `Lemma \ref{l2}`):
  class-field-tower infrastructure underlying `HilbertClassFieldLift`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2205_07016

open IntermediateField IsDedekindDomain NumberField
open scoped NumberField

/-! ### 1. General Tower Class-Number Divisibility -/

private theorem formallyUnramified_of_ringEquiv
    {A B C D : Type*} [CommRing A] [CommRing B] [CommRing C] [CommRing D]
    [Algebra A B] [Algebra C D] (e₁ : A ≃+* C) (e₂ : B ≃+* D)
    (hcomm : ∀ a : A, e₂ (algebraMap A B a) = algebraMap C D (e₁ a))
    [Algebra.FormallyUnramified A B] : Algebra.FormallyUnramified C D := by
  rw [Algebra.FormallyUnramified.iff_comp_injective]
  intro R _ _ I hI g₁ g₂ heq
  let _ : Algebra A R := ((algebraMap C R).comp (e₁ : A →+* C)).toAlgebra
  let g₁' : B →ₐ[A] R :=
    { toRingHom := g₁.toRingHom.comp (e₂ : B →+* D)
      commutes' := fun a ↦ by
        change g₁ (e₂ (algebraMap A B a)) = algebraMap C R (e₁ a)
        rw [hcomm a, AlgHom.commutes] }
  let g₂' : B →ₐ[A] R :=
    { toRingHom := g₂.toRingHom.comp (e₂ : B →+* D)
      commutes' := fun a ↦ by
        change g₂ (e₂ (algebraMap A B a)) = algebraMap C R (e₁ a)
        rw [hcomm a, AlgHom.commutes] }
  have hcomp : (Ideal.Quotient.mkₐ A I).comp g₁' = (Ideal.Quotient.mkₐ A I).comp g₂' := by
    ext b
    exact AlgHom.congr_fun heq (e₂ b)
  have h12 := Algebra.FormallyUnramified.comp_injective I hI hcomp
  ext d
  have hd := AlgHom.congr_fun h12 (e₂.symm d)
  change g₁ (e₂ (e₂.symm d)) = g₂ (e₂ (e₂.symm d)) at hd
  simpa only [e₂.apply_symm_apply] using hd

private theorem isUnramifiedAt_map_of_ringEquiv
    {A B C D : Type*} [CommRing A] [CommRing B] [CommRing C] [CommRing D]
    [Algebra A B] [Algebra C D] (e₁ : A ≃+* C) (e₂ : B ≃+* D)
    (hcomm : ∀ a : A, e₂ (algebraMap A B a) = algebraMap C D (e₁ a))
    (q : Ideal B) [q.IsPrime] [Algebra.IsUnramifiedAt A q] :
    Algebra.IsUnramifiedAt C (q.map e₂) := by
  let q' : Ideal D := q.map e₂
  have hprime : q'.IsPrime := Ideal.map_isPrime_of_equiv e₂
  have hsub : q.primeCompl.map (e₂ : B →+* D) = q'.primeCompl := by
    ext d
    simp only [Submonoid.mem_map, Ideal.mem_primeCompl_iff, q',
      Ideal.mem_map_iff_of_surjective _ e₂.surjective]
    constructor
    · rintro ⟨b, hb, rfl⟩ ⟨b', hb', hbb'⟩
      exact hb (e₂.injective hbb' ▸ hb')
    · intro hd
      exact ⟨e₂.symm d, fun hmem ↦ hd ⟨e₂.symm d, hmem, e₂.apply_symm_apply d⟩,
        e₂.apply_symm_apply d⟩
  let eLoc : Localization.AtPrime q ≃+* Localization.AtPrime q' :=
    IsLocalization.ringEquivOfRingEquiv
      (Localization.AtPrime q) (Localization.AtPrime q') e₂ hsub
  refine formallyUnramified_of_ringEquiv e₁ eLoc (fun a ↦ ?_)
  have hloc := IsLocalization.ringEquivOfRingEquiv_eq
    (S := Localization.AtPrime q) (Q := Localization.AtPrime q') hsub (algebraMap A B a)
  calc
    eLoc (algebraMap A (Localization.AtPrime q) a)
      = eLoc (algebraMap B (Localization.AtPrime q) (algebraMap A B a)) := by
          rw [IsScalarTower.algebraMap_apply A B (Localization.AtPrime q)]
    _ = algebraMap D (Localization.AtPrime q') (e₂ (algebraMap A B a)) := hloc
    _ = algebraMap D (Localization.AtPrime q') (algebraMap C D (e₁ a)) := by rw [hcomm a]
    _ = algebraMap C (Localization.AtPrime q') (e₁ a) :=
          (IsScalarTower.algebraMap_apply C D (Localization.AtPrime q') (e₁ a)).symm

/-- **Base-extension transport of unramifiedness.** Unramifiedness at a prime `q` of `𝓞 L₁` over
`𝓞 K₁` transports along a compatible pair of `k`-algebra equivalences `eK : K₁ ≃ₐ[k] K₂` and
`eL : L₁ ≃ₐ[k] L₂`. -/
theorem isUnramifiedAt_of_algEquiv_base
    {k K₁ K₂ L₁ L₂ : Type*} [Field k] [Field K₁] [Field K₂] [Field L₁] [Field L₂]
    [Algebra k K₁] [Algebra k K₂] [Algebra K₁ L₁] [Algebra K₂ L₂]
    [Algebra k L₁] [Algebra k L₂]
    (eK : K₁ ≃ₐ[k] K₂) (eL : L₁ ≃ₐ[k] L₂)
    (hcomm : ∀ x : K₁, eL (algebraMap K₁ L₁ x) = algebraMap K₂ L₂ (eK x))
    (q : Ideal (𝓞 L₁)) [q.IsPrime] [Algebra.IsUnramifiedAt (𝓞 K₁) q] :
    Algebra.IsUnramifiedAt (𝓞 K₂) (q.map (RingOfIntegers.mapRingEquiv eL.toRingEquiv)) := by
  refine isUnramifiedAt_map_of_ringEquiv (RingOfIntegers.mapRingEquiv eK.toRingEquiv)
    (RingOfIntegers.mapRingEquiv eL.toRingEquiv) (fun a ↦ ?_) q
  exact RingOfIntegers.ext (hcomm a.1)

private theorem eq_on_sup_of_ringHom
    {K Ω R : Type*} [Field K] [Field Ω] [Field R] [Algebra K Ω]
    {H F₀ : IntermediateField K Ω} (f g : ↥(H ⊔ F₀) →+* R)
    (hK : ∀ r : K, f (algebraMap K ↥(H ⊔ F₀) r) = g (algebraMap K ↥(H ⊔ F₀) r))
    (hH : ∀ x : H, f ⟨x.1, (le_sup_left : H ≤ H ⊔ F₀) x.2⟩ =
      g ⟨x.1, (le_sup_left : H ≤ H ⊔ F₀) x.2⟩)
    (hF : ∀ x : F₀, f ⟨x.1, (le_sup_right : F₀ ≤ H ⊔ F₀) x.2⟩ =
      g ⟨x.1, (le_sup_right : F₀ ≤ H ⊔ F₀) x.2⟩)
    (z : ↥(H ⊔ F₀)) : f z = g z := by
  let Sup := H ⊔ F₀
  let S : IntermediateField K Ω :=
    { carrier := {w : Ω | ∃ hw : w ∈ Sup, f ⟨w, hw⟩ = g ⟨w, hw⟩}
      mul_mem' := by rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩; exact ⟨Sup.mul_mem ha hb, by
        have hm : (⟨a * b, Sup.mul_mem ha hb⟩ : Sup) = ⟨a, ha⟩ * ⟨b, hb⟩ := rfl
        rw [hm, map_mul, map_mul, ha', hb']⟩
      one_mem' := ⟨Sup.one_mem, by
        have ho : (⟨1, Sup.one_mem⟩ : Sup) = 1 := rfl; rw [ho, map_one, map_one]⟩
      add_mem' := by rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩; exact ⟨Sup.add_mem ha hb, by
        have haa : (⟨a + b, Sup.add_mem ha hb⟩ : Sup) = ⟨a, ha⟩ + ⟨b, hb⟩ := rfl
        rw [haa, map_add, map_add, ha', hb']⟩
      zero_mem' := ⟨Sup.zero_mem, by
        have hz : (⟨0, Sup.zero_mem⟩ : Sup) = 0 := rfl; rw [hz, map_zero, map_zero]⟩
      inv_mem' := by rintro a ⟨ha, ha'⟩; exact ⟨Sup.inv_mem ha, by
        have hi : (⟨a⁻¹, Sup.inv_mem ha⟩ : Sup) = (⟨a, ha⟩)⁻¹ := rfl
        rw [hi, map_inv₀, map_inv₀, ha']⟩
      algebraMap_mem' := fun r ↦ ⟨Sup.algebraMap_mem r, hK r⟩ }
  have hle : Sup ≤ S := sup_le (fun w hw ↦ ⟨(le_sup_left : H ≤ Sup) hw, hH ⟨w, hw⟩⟩)
    (fun w hw ↦ ⟨(le_sup_right : F₀ ≤ Sup) hw, hF ⟨w, hw⟩⟩)
  obtain ⟨_, hfg⟩ := hle z.2
  exact hfg

private theorem normal_of_sup_equiv
    {K L M Ω : Type*} [Field K] [Field L] [Field M] [Field Ω]
    [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M] [Algebra K Ω]
    (H : IntermediateField K Ω) (ι : L →ₐ[K] Ω)
    [FiniteDimensional K H] [FiniteDimensional K L] [Normal K H] [Normal K Ω]
    (eM : M ≃ₐ[K] ↥(H ⊔ ι.fieldRange))
    (heM : ∀ x : L, (eM (algebraMap L M x) : Ω) = ι x) : Normal L M := by
  let F₀ := ι.fieldRange
  let Sup := H ⊔ F₀
  have hH : H ≤ Sup := le_sup_left
  have hF : F₀ ≤ Sup := le_sup_right
  let N := IntermediateField.normalClosure K Sup Ω
  have hMN : Sup ≤ N := by
    simpa only [IntermediateField.fieldRange_val] using Sup.val.fieldRange_le_normalClosure
  have : FiniteDimensional K F₀ := LinearEquiv.finiteDimensional ι.equivFieldRange.toLinearEquiv
  have : FiniteDimensional K Sup := IntermediateField.finiteDimensional_sup H F₀
  have : Normal K N := normalClosure.normal K Sup Ω
  have : FiniteDimensional K N := normalClosure.is_finiteDimensional K Sup Ω
  let φLN : L →ₐ[K] N :=
    (IntermediateField.inclusion (le_trans hF hMN)).comp ι.equivFieldRange.toAlgHom
  let _ : Algebra L N := φLN.toRingHom.toAlgebra
  have : IsScalarTower K L N :=
    IsScalarTower.of_algebraMap_eq fun r ↦ by
      change algebraMap K N r = φLN (algebraMap K L r); simp [φLN]
  have : Normal L N := Normal.tower_top_of_normal K L N
  let φMN : M →ₐ[L] N :=
    { toRingHom := (IntermediateField.inclusion hMN).toRingHom.comp eM.toRingHom
      commutes' := fun x ↦ Subtype.ext (heM x) }
  have : FiniteDimensional K M := LinearEquiv.finiteDimensional eM.symm.toLinearEquiv
  have : Algebra.IsIntegral K M := Algebra.IsIntegral.of_finite K M
  have : Algebra.IsIntegral L M := Algebra.IsIntegral.tower_top K
  rw [normal_iff]
  intro x
  refine ⟨Algebra.IsIntegral.isIntegral x, ?_⟩
  have hsplits : ((minpoly L (φMN x)).map (algebraMap L N)).Splits :=
    Normal.splits inferInstance (φMN x)
  have hmin : minpoly L x = minpoly L (φMN x) := (minpoly.algHom_eq φMN φMN.injective x).symm
  have hpoly :
      Polynomial.map φMN.toRingHom (Polynomial.map (algebraMap L M) (minpoly L (φMN x))) =
        Polynomial.map (algebraMap L N) (minpoly L (φMN x)) := by
    rw [Polynomial.map_map]
    exact congrArg (fun f : L →+* N ↦ Polynomial.map f (minpoly L (φMN x))) φMN.comp_algebraMap
  rw [hmin]
  refine Polynomial.Splits.of_splits_map φMN.toRingHom (hpoly ▸ hsplits) fun y hy ↦ ?_
  rw [hpoly] at hy
  have hy0 : Polynomial.aeval y (minpoly L (φMN x)) = 0 := by
    simpa only [Polynomial.mem_roots (Polynomial.map_monic_ne_zero
      (minpoly.monic (Algebra.IsIntegral.isIntegral (φMN x)))),
      Polynomial.IsRoot.def, Polynomial.eval_map, ← Polynomial.aeval_def] using hy
  obtain ⟨σ, hσ⟩ := minpoly.exists_algEquiv_of_root (Algebra.IsAlgebraic.isAlgebraic (φMN x)) hy0
  let σ₀ : N ≃ₐ[K] N := σ.symm.restrictScalars K
  let S : IntermediateField K Ω :=
    { carrier := {z : Ω | ∃ hz : z ∈ N, (σ₀ ⟨z, hz⟩ : Ω) ∈ Sup}
      mul_mem' := by rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩; exact ⟨N.mul_mem ha hb, by
        change (σ₀ (⟨a, ha⟩ * ⟨b, hb⟩) : Ω) ∈ Sup; rw [map_mul]; exact Sup.mul_mem ha' hb'⟩
      one_mem' := ⟨N.one_mem, by
        change (σ₀ 1 : Ω) ∈ Sup; rw [map_one]; exact Sup.one_mem⟩
      add_mem' := by rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩; exact ⟨N.add_mem ha hb, by
        change (σ₀ (⟨a, ha⟩ + ⟨b, hb⟩) : Ω) ∈ Sup; rw [map_add]; exact Sup.add_mem ha' hb'⟩
      zero_mem' := ⟨N.zero_mem, by
        change (σ₀ 0 : Ω) ∈ Sup; rw [map_zero]; exact Sup.zero_mem⟩
      inv_mem' := by rintro a ⟨ha, ha'⟩; exact ⟨N.inv_mem ha, by
        change (σ₀ (⟨a, ha⟩)⁻¹ : Ω) ∈ Sup; rw [map_inv₀]; exact Sup.inv_mem ha'⟩
      algebraMap_mem' := fun r ↦ ⟨N.algebraMap_mem r, by
        change (σ₀ (algebraMap K N r) : Ω) ∈ Sup; rw [σ₀.commutes r]; exact Sup.algebraMap_mem r⟩ }
  have hleS : Sup ≤ S := by
    refine sup_le (fun z hz ↦ ⟨le_trans hH hMN hz, ?_⟩) ?_
    · let H_N : IntermediateField K N := H.restrict (le_trans hH hMN)
      have : Normal K H_N := Normal.of_algEquiv (IntermediateField.restrictAlgEquiv _)
      let f : H_N →ₐ[K] N := σ₀.toAlgHom.comp H_N.val
      have hmem_N : σ₀ ⟨z, le_trans hH hMN hz⟩ ∈ H_N :=
        (AlgHom.fieldRange_of_normal f) ▸
          ⟨⟨⟨z, le_trans hH hMN hz⟩, (IntermediateField.mem_restrict (le_trans hH hMN) _).mpr hz⟩,
            rfl⟩
      exact hH ((IntermediateField.mem_restrict (le_trans hH hMN) _).mp hmem_N)
    · rintro _ ⟨w, rfl⟩
      refine ⟨le_trans hF hMN ⟨w, rfl⟩, ?_⟩
      have hw_eq : (⟨ι w, le_trans hF hMN ⟨w, rfl⟩⟩ : N) = algebraMap L N w := Subtype.ext rfl
      have hfix : σ.symm ⟨ι w, le_trans hF hMN ⟨w, rfl⟩⟩ = ⟨ι w, le_trans hF hMN ⟨w, rfl⟩⟩ := by
        rw [hw_eq]; exact σ.symm.commutes w
      change (σ.symm ⟨ι w, le_trans hF hMN ⟨w, rfl⟩⟩ : Ω) ∈ Sup
      rw [hfix]; exact hF ⟨w, rfl⟩
  have hyM : (y : Ω) ∈ Sup := by
    obtain ⟨hz, hyS⟩ := hleS (eM x).2
    have hx_eq : (⟨(eM x : Ω), hz⟩ : N) = φMN x := Subtype.ext rfl
    have hσ_eq : σ₀ (φMN x) = y := σ.symm_apply_eq.mpr hσ.symm
    rw [hx_eq, hσ_eq] at hyS; exact hyS
  refine ⟨eM.symm ⟨y.1, hyM⟩, Subtype.ext ?_⟩
  change (eM (eM.symm ⟨y.1, hyM⟩) : Ω) = y.1
  exact congrArg Subtype.val (eM.apply_symm_apply ⟨y.1, hyM⟩)

private theorem isMulCommutative_aut_of_sup_equiv
    {K L M Ω : Type*} [Field K] [Field L] [Field M] [Field Ω]
    [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M] [Algebra K Ω]
    (H : IntermediateField K Ω) (ι : L →ₐ[K] Ω) [Normal K H] [IsMulCommutative (H ≃ₐ[K] H)]
    (eM : M ≃ₐ[K] ↥(H ⊔ ι.fieldRange))
    (heM : ∀ x : L, (eM (algebraMap L M x) : Ω) = ι x) :
    IsMulCommutative (M ≃ₐ[L] M) := by
  let F₀ := ι.fieldRange
  let Sup := H ⊔ F₀
  have hH : H ≤ Sup := le_sup_left
  have hF : F₀ ≤ Sup := le_sup_right
  let res : (M ≃ₐ[L] M) →* (H ≃ₐ[K] H) :=
    { toFun := fun σ ↦
        { toFun := fun x ↦ ⟨(eM (σ (eM.symm ⟨x.1, hH x.2⟩)) : Ω), by
            let f : H →ₐ[K] Ω := Sup.val.comp (eM.toAlgHom.comp
              ((σ.restrictScalars K).toAlgHom.comp (eM.symm.toAlgHom.comp
                (IntermediateField.inclusion hH))))
            have hmem : (eM (σ (eM.symm ⟨x.1, hH x.2⟩)) : Ω) ∈ f.fieldRange := ⟨x, rfl⟩
            rwa [AlgHom.fieldRange_of_normal f] at hmem⟩
          invFun := fun x ↦ ⟨(eM (σ.symm (eM.symm ⟨x.1, hH x.2⟩)) : Ω), by
            let f : H →ₐ[K] Ω := Sup.val.comp (eM.toAlgHom.comp
              ((σ.symm.restrictScalars K).toAlgHom.comp (eM.symm.toAlgHom.comp
                (IntermediateField.inclusion hH))))
            have hmem : (eM (σ.symm (eM.symm ⟨x.1, hH x.2⟩)) : Ω) ∈ f.fieldRange := ⟨x, rfl⟩
            rwa [AlgHom.fieldRange_of_normal f] at hmem⟩
          left_inv := fun x ↦ Subtype.ext <| by
            dsimp only
            have h1 : ∀ hp, (⟨(eM (σ (eM.symm ⟨x.1, hH x.2⟩)) : Ω), hp⟩ : Sup) =
                eM (σ (eM.symm ⟨x.1, hH x.2⟩)) := fun _ ↦ Subtype.ext rfl
            rw [h1 _, eM.symm_apply_apply, σ.symm_apply_apply, eM.apply_symm_apply]
          right_inv := fun x ↦ Subtype.ext <| by
            dsimp only
            have h1 : ∀ hp, (⟨(eM (σ.symm (eM.symm ⟨x.1, hH x.2⟩)) : Ω), hp⟩ : Sup) =
                eM (σ.symm (eM.symm ⟨x.1, hH x.2⟩)) := fun _ ↦ Subtype.ext rfl
            rw [h1 _, eM.symm_apply_apply, σ.apply_symm_apply, eM.apply_symm_apply]
          map_mul' := fun x y ↦ Subtype.ext <| by
            dsimp only
            have hm : (⟨(x * y).1, hH (x * y).2⟩ : Sup) = ⟨x.1, hH x.2⟩ * ⟨y.1, hH y.2⟩ :=
              Subtype.ext rfl
            rw [hm, map_mul, map_mul, map_mul]; rfl
          map_add' := fun x y ↦ Subtype.ext <| by
            dsimp only
            have ha : (⟨(x + y).1, hH (x + y).2⟩ : Sup) = ⟨x.1, hH x.2⟩ + ⟨y.1, hH y.2⟩ :=
              Subtype.ext rfl
            rw [ha, map_add, map_add, map_add]; rfl
          commutes' := fun r ↦ Subtype.ext <| by
            dsimp only
            have hr : (⟨(algebraMap K H r).1, hH (algebraMap K H r).2⟩ : Sup) =
                eM (algebraMap K M r) := by rw [eM.commutes]; rfl
            have hσr : σ (algebraMap K M r) = algebraMap K M r := (σ.restrictScalars K).commutes r
            rw [hr, eM.symm_apply_apply, hσr, eM.commutes]; rfl }
      map_one' := by ext x; simp
      map_mul' := fun σ τ ↦ by
        ext x; dsimp only [AlgEquiv.coe_mk, Equiv.coe_fn_mk, AlgEquiv.mul_apply]
        have h1 : ∀ hp, (⟨(eM (τ (eM.symm ⟨x.1, hH x.2⟩)) : Ω), hp⟩ : Sup) =
            eM (τ (eM.symm ⟨x.1, hH x.2⟩)) := fun _ ↦ Subtype.ext rfl
        rw [h1 _, eM.symm_apply_apply]; rfl }
  have hinj : Function.Injective res := by
    rw [injective_iff_map_eq_one]
    intro σ hσ
    ext x
    let f : ↥Sup →+* Ω :=
      Sup.val.toRingHom.comp (eM.toRingHom.comp (σ.toRingHom.comp eM.symm.toRingHom))
    let g : ↥Sup →+* Ω := Sup.val.toRingHom
    have hfix := eq_on_sup_of_ringHom f g (fun r ↦ by
      change (eM (σ (eM.symm (algebraMap K Sup r))) : Ω) = algebraMap K Ω r
      have hσr : σ (algebraMap K M r) = algebraMap K M r := (σ.restrictScalars K).commutes r
      rw [eM.symm.commutes r, hσr, eM.commutes]; rfl) (fun z ↦ by
      exact congrArg Subtype.val (AlgEquiv.ext_iff.mp hσ z)) (fun w ↦ by
      obtain ⟨wL, hwL⟩ := w.2
      have hw : (⟨w.1, hF w.2⟩ : Sup) = eM (algebraMap L M wL) :=
        Subtype.ext (hwL ▸ (heM wL).symm)
      change (eM (σ (eM.symm ⟨w.1, hF w.2⟩)) : Ω) = w.1
      rw [hw, eM.symm_apply_apply, σ.commutes wL, heM wL]; exact hwL) (eM x)
    change (eM (σ (eM.symm (eM x))) : Ω) = (eM x : Ω) at hfix
    rw [eM.symm_apply_apply] at hfix
    exact eM.injective (Subtype.ext hfix)
  exact ⟨⟨fun σ τ ↦ hinj (by simp only [map_mul]; exact Std.Commutative.comm (res σ) (res τ))⟩⟩

private theorem finrank_inf_mul_finrank_sup
    {K L M Ω : Type*} [Field K] [CharZero K] [Field L] [Field M] [Field Ω]
    [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M] [Algebra K Ω]
    (H : IntermediateField K Ω) (ι : L →ₐ[K] Ω)
    [FiniteDimensional K H] [FiniteDimensional K L] [IsGalois K H] [Normal K Ω]
    (eM : M ≃ₐ[K] ↥(H ⊔ ι.fieldRange)) :
    Module.finrank K ↥(H ⊓ ι.fieldRange) * Module.finrank L M = Module.finrank K H := by
  classical
  let F₀ := ι.fieldRange
  let Sup := H ⊔ F₀
  have hH : H ≤ Sup := le_sup_left
  have hF : F₀ ≤ Sup := le_sup_right
  let N := IntermediateField.normalClosure K Sup Ω
  have hMN : Sup ≤ N := by
    simpa only [IntermediateField.fieldRange_val] using Sup.val.fieldRange_le_normalClosure
  have hHN : H ≤ N := le_trans hH hMN
  have hFN : F₀ ≤ N := le_trans hF hMN
  have hEN : H ⊓ F₀ ≤ N := le_trans inf_le_left hHN
  have : FiniteDimensional K F₀ := LinearEquiv.finiteDimensional ι.equivFieldRange.toLinearEquiv
  have : Normal K N := normalClosure.normal K Sup Ω
  have : FiniteDimensional K Sup := IntermediateField.finiteDimensional_sup H F₀
  have : FiniteDimensional K N := normalClosure.is_finiteDimensional K Sup Ω
  have : Algebra.IsSeparable K N := Algebra.IsSeparable.of_integral K N
  have : IsGalois K N := ⟨⟩
  let H_N : IntermediateField K N := H.restrict hHN
  let F_N : IntermediateField K N := F₀.restrict hFN
  let M_N : IntermediateField K N := Sup.restrict hMN
  let E_N : IntermediateField K N := (H ⊓ F₀).restrict hEN
  have hsupN : H_N ⊔ F_N = M_N := by
    refine le_antisymm
      (sup_le
        (fun x hx ↦
          (IntermediateField.mem_restrict hMN _).mpr
            (hH ((IntermediateField.mem_restrict hHN _).mp hx)))
        (fun x hx ↦
          (IntermediateField.mem_restrict hMN _).mpr
            (hF ((IntermediateField.mem_restrict hFN _).mp hx)))) ?_
    intro x hx
    let T : IntermediateField K Ω :=
      { carrier := {z : Ω | ∃ hz : z ∈ N, (⟨z, hz⟩ : N) ∈ H_N ⊔ F_N}
        mul_mem' := by rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩; exact ⟨N.mul_mem ha hb,
          (H_N ⊔ F_N).mul_mem ha' hb'⟩
        one_mem' := ⟨N.one_mem, (H_N ⊔ F_N).one_mem⟩
        add_mem' := by rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩; exact ⟨N.add_mem ha hb,
          (H_N ⊔ F_N).add_mem ha' hb'⟩
        zero_mem' := ⟨N.zero_mem, (H_N ⊔ F_N).zero_mem⟩
        inv_mem' := by rintro a ⟨ha, ha'⟩; exact ⟨N.inv_mem ha, (H_N ⊔ F_N).inv_mem ha'⟩
        algebraMap_mem' := fun r ↦ ⟨N.algebraMap_mem r, (H_N ⊔ F_N).algebraMap_mem r⟩ }
    have hleT : Sup ≤ T :=
      sup_le
        (fun z hz ↦ ⟨hHN hz,
          (le_sup_left : H_N ≤ H_N ⊔ F_N) ((IntermediateField.mem_restrict hHN _).mpr hz)⟩)
        (fun z hz ↦ ⟨hFN hz,
          (le_sup_right : F_N ≤ H_N ⊔ F_N) ((IntermediateField.mem_restrict hFN _).mpr hz)⟩)
    obtain ⟨_, hx'⟩ := hleT ((IntermediateField.mem_restrict hMN _).mp hx)
    exact hx'
  have hinfN : H_N ⊓ F_N = E_N := by
    ext x
    rw [IntermediateField.mem_inf, IntermediateField.mem_restrict, IntermediateField.mem_restrict,
      IntermediateField.mem_restrict, IntermediateField.mem_inf]
  let A := H_N.fixingSubgroup
  let B := F_N.fixingSubgroup
  have : Normal K H_N := Normal.of_algEquiv (IntermediateField.restrictAlgEquiv hHN)
  have hA_normal : A.Normal := ⟨fun g hg x ↦ by
    rw [IntermediateField.mem_fixingSubgroup_iff] at hg ⊢
    intro y hy
    have hxy : (x⁻¹ : N ≃ₐ[K] N) y ∈ H_N := by
      let f : H_N →ₐ[K] N := (x⁻¹ : N ≃ₐ[K] N).toAlgHom.comp H_N.val
      exact (AlgHom.fieldRange_of_normal f) ▸ ⟨⟨y, hy⟩, rfl⟩
    have hfix := hg ((x⁻¹ : N ≃ₐ[K] N) y) hxy
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply]
    change x (g ((x⁻¹ : N ≃ₐ[K] N) y)) = y
    rw [hfix]; exact x.apply_symm_apply y⟩
  have hfixSup : M_N.fixingSubgroup = A ⊓ B := by
    rw [← hsupN, IntermediateField.fixingSubgroup_sup]
  have hfixInf : E_N.fixingSubgroup = A ⊔ B := by
    rw [← hinfN]
    exact congrArg OrderDual.ofDual
      ((IsGalois.intermediateFieldEquivSubgroup (F := K) (E := N)).map_inf H_N F_N)
  have hrel : (A ⊓ B).relIndex B * (A ⊔ B).index = A.index := by
    rw [Subgroup.inf_relIndex_right, sup_comm A B, ← Subgroup.relIndex_sup_right B A, sup_comm B A]
    exact Subgroup.relIndex_mul_index le_sup_left
  rw [← hfixSup, ← hfixInf] at hrel
  have hidx_A : A.index = Module.finrank K H :=
    (IntermediateField.finrank_eq_fixingSubgroup_index (F := K) (E' := N) H_N).symm.trans
      (IntermediateField.restrictAlgEquiv hHN).symm.toLinearEquiv.finrank_eq
  have hidx_E : E_N.fixingSubgroup.index = Module.finrank K ↥(H ⊓ F₀) :=
    (IntermediateField.finrank_eq_fixingSubgroup_index (F := K) (E' := N) E_N).symm.trans
      (IntermediateField.restrictAlgEquiv hEN).symm.toLinearEquiv.finrank_eq
  have hrel_MB : M_N.fixingSubgroup.relIndex B = Module.finrank L M := by
    let eFN : F_N ≃ₐ[K] L :=
      (IntermediateField.restrictAlgEquiv hFN).symm.trans ι.equivFieldRange.symm
    let eMN : M_N ≃ₐ[K] M := (IntermediateField.restrictAlgEquiv hMN).symm.trans eM.symm
    have hfinM : Module.finrank K M = Module.finrank K L * Module.finrank L M :=
      (Module.finrank_mul_finrank K L M).symm
    have h1 : M_N.fixingSubgroup.relIndex B * B.index = M_N.fixingSubgroup.index :=
      Subgroup.relIndex_mul_index (hfixSup ▸ inf_le_right)
    have hidx_M : M_N.fixingSubgroup.index = Module.finrank K M :=
      (IntermediateField.finrank_eq_fixingSubgroup_index (F := K) (E' := N) M_N).symm.trans
        eMN.toLinearEquiv.finrank_eq
    have hidx_B : B.index = Module.finrank K L :=
      (IntermediateField.finrank_eq_fixingSubgroup_index (F := K) (E' := N) F_N).symm.trans
        eFN.toLinearEquiv.finrank_eq
    rw [hidx_M, hidx_B, hfinM] at h1
    exact Nat.eq_of_mul_eq_mul_left Module.finrank_pos (by linear_combination h1)
  rw [hrel_MB, hidx_E, hidx_A, mul_comm] at hrel
  exact hrel

private theorem isUnramifiedAt_of_normalClosure_tower
    {K L M N : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field M] [NumberField M] [Field N] [NumberField N]
    [Algebra K L] [Algebra L M]
    [Algebra K N] [Algebra L N] [IsScalarTower K L N] [IsGalois K N]
    (H : IntermediateField K N)
    (hunrH : ∀ (q : Ideal (𝓞 H)) [q.IsPrime], q ≠ ⊥ → Algebra.IsUnramifiedAt (𝓞 K) q)
    (φMN : M →ₐ[L] N)
    (hgen : ∀ σ : N ≃ₐ[L] N, (∀ x ∈ H, σ x = x) → ∀ m : M, σ (φMN m) = φMN m)
    (w : HeightOneSpectrum (𝓞 M)) : Algebra.IsUnramifiedAt (𝓞 L) w.asIdeal := by
  have : Normal L N := Normal.tower_top_of_normal K L N
  have : Algebra.IsSeparable L N := Algebra.IsSeparable.of_integral L N
  have : IsGalois L N := ⟨⟩
  let M_N : IntermediateField L N := φMN.fieldRange
  have : FiniteDimensional L M_N := LinearEquiv.finiteDimensional φMN.equivFieldRange.toLinearEquiv
  have : NumberField M_N := NumberField.of_module_finite L M_N
  let eMMN : M ≃ₐ[L] M_N := φMN.equivFieldRange
  let ψM := NumberField.RingOfIntegers.mapRingEquiv eMMN.toRingEquiv
  let w₀ : Ideal (𝓞 M_N) := w.asIdeal.map ψM
  have hw₀_prime : w₀.IsPrime := Ideal.map_isPrime_of_equiv ψM
  have hw₀_ne : w₀ ≠ ⊥ := (Ideal.map_eq_bot_iff_of_injective ψM.injective).not.mpr w.ne_bot
  obtain ⟨⟨Q, hQprime, hQw₀⟩⟩ := w₀.nonempty_primesOver (S := 𝓞 N)
  have : Q.IsPrime := hQprime
  have : Q.LiesOver w₀ := hQw₀
  have hQne : Q ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot hw₀_ne Q
  have hinertia_le : Q.inertia (N ≃ₐ[L] N) ≤ M_N.fixingSubgroup := by
    intro σ hσ
    rw [IntermediateField.mem_fixingSubgroup_iff]
    let σ₀ : N ≃ₐ[K] N := σ.restrictScalars K
    have hσ₀ : σ₀ ∈ Q.inertia (N ≃ₐ[K] N) := hσ
    have hHK_unr : (Q.under (𝓞 (fixedField H.fixingSubgroup))).ramificationIdx (𝓞 K) = 1 := by
      let E_H := fixedField H.fixingSubgroup
      have : FiniteDimensional K E_H :=
        Module.Finite.of_injective E_H.val.toLinearMap E_H.val.injective
      have : NumberField E_H := NumberField.of_module_finite K E_H
      have hfix : E_H = H := IsGalois.fixedField_fixingSubgroup H
      let eH : E_H ≃ₐ[K] H := IntermediateField.equivOfEq hfix
      let qH : Ideal (𝓞 H) := (Q.under (𝓞 E_H)).map (NumberField.RingOfIntegers.mapAlgEquiv eH)
      have hqH_prime : qH.IsPrime :=
        Ideal.map_isPrime_of_equiv (NumberField.RingOfIntegers.mapRingEquiv eH.toRingEquiv)
      have hqH_ne : qH ≠ ⊥ := by
        have h1 : Q.under (𝓞 E_H) ≠ ⊥ := Ideal.IsIntegral.under_ne_bot (𝓞 E_H) hQne
        exact (Ideal.map_eq_bot_iff_of_injective
          (NumberField.RingOfIntegers.mapAlgEquiv eH).injective).not.mpr h1
      have hunr_qH : Algebra.IsUnramifiedAt (𝓞 K) qH := hunrH qH hqH_ne
      have hunrE : Algebra.IsUnramifiedAt (𝓞 K) (Q.under (𝓞 E_H)) := by
        have hcom : qH.comap (NumberField.RingOfIntegers.mapAlgEquiv eH) = Q.under (𝓞 E_H) :=
          Ideal.comap_map_of_bijective _ (NumberField.RingOfIntegers.mapAlgEquiv eH).bijective
        exact ((NumberField.RingOfIntegers.mapAlgEquiv eH).isUnramifiedAt_iff_of_eq_comap
          hcom.symm).mpr hunr_qH
      exact Ideal.ramificationIdx_eq_one (Q.under (𝓞 E_H)) (𝓞 K)
    have hσ₀_mem : σ₀ ∈ H.fixingSubgroup :=
      (Ideal.ramificationIdx_under_fixedField_eq_one_iff Q H.fixingSubgroup).mp hHK_unr hσ₀
    rw [IntermediateField.mem_fixingSubgroup_iff] at hσ₀_mem
    rintro _ ⟨m, rfl⟩
    exact hgen σ hσ₀_mem m
  have hram : (Q.under (𝓞 (fixedField M_N.fixingSubgroup))).ramificationIdx (𝓞 L) = 1 :=
    (Ideal.ramificationIdx_under_fixedField_eq_one_iff Q M_N.fixingSubgroup).mpr hinertia_le
  have hfixM : fixedField M_N.fixingSubgroup = M_N := IsGalois.fixedField_fixingSubgroup M_N
  let eFix : fixedField M_N.fixingSubgroup ≃ₐ[L] M_N := IntermediateField.equivOfEq hfixM
  have hunrFix : Algebra.IsUnramifiedAt (𝓞 L) (Q.under (𝓞 (fixedField M_N.fixingSubgroup))) :=
    Ideal.ramificationIdx_eq_one_iff.mp hram
  have hw₀_unr : Algebra.IsUnramifiedAt (𝓞 L) w₀ := by
    have hunder : (Q.under (𝓞 (fixedField M_N.fixingSubgroup))).map
        (NumberField.RingOfIntegers.mapAlgEquiv eFix) = w₀ := by
      have hQover : Q.under (𝓞 M_N) = w₀ := Ideal.LiesOver.over.symm
      rw [← hQover]
      ext y
      rw [Ideal.mem_map_iff_of_surjective _
        (NumberField.RingOfIntegers.mapAlgEquiv eFix).surjective]
      simp only [Ideal.mem_comap]
      constructor
      · rintro ⟨x, hx, rfl⟩; exact hx
      · intro hy
        refine ⟨(NumberField.RingOfIntegers.mapAlgEquiv eFix).symm y, ?_,
          (NumberField.RingOfIntegers.mapAlgEquiv eFix).apply_symm_apply y⟩
        convert hy using 1; exact RingOfIntegers.ext rfl
    have hunr_map := ((NumberField.RingOfIntegers.mapAlgEquiv eFix).isUnramifiedAt_iff_of_eq_comap
      (Ideal.comap_map_of_bijective _ (NumberField.RingOfIntegers.mapAlgEquiv eFix).bijective).symm
      ).mp hunrFix
    convert hunr_map using 1; exact hunder.symm
  have hcom : w₀.comap (NumberField.RingOfIntegers.mapAlgEquiv eMMN) = w.asIdeal :=
    Ideal.comap_map_of_bijective _ (NumberField.RingOfIntegers.mapAlgEquiv eMMN).bijective
  exact ((NumberField.RingOfIntegers.mapAlgEquiv eMMN).isUnramifiedAt_iff_of_eq_comap
    hcom.symm).mpr hw₀_unr

private theorem isUnramifiedAt_of_sup_equiv
    {K L M : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field M] [NumberField M] [Algebra K L] [Algebra K M] [Algebra L M]
    (ι : L →ₐ[K] SeparableClosure K)
    (eM : M ≃ₐ[K] ↥(TauCeti.ClassFieldTheory.hilbertClassField K ⊔ ι.fieldRange))
    (heM : ∀ x : L, (eM (algebraMap L M x) : SeparableClosure K) = ι x) :
    ∀ w : HeightOneSpectrum (𝓞 M), Algebra.IsUnramifiedAt (𝓞 L) w.asIdeal := by
  let H := TauCeti.ClassFieldTheory.hilbertClassField K
  let F₀ := ι.fieldRange
  let Sup := H ⊔ F₀
  have hF : F₀ ≤ Sup := le_sup_right
  let N := IntermediateField.normalClosure K Sup (SeparableClosure K)
  have hMN : Sup ≤ N := by
    simpa only [IntermediateField.fieldRange_val] using Sup.val.fieldRange_le_normalClosure
  have hHN : H ≤ N := le_trans le_sup_left hMN
  have hFN : F₀ ≤ N := le_trans hF hMN
  have : Normal K N := normalClosure.normal K Sup (SeparableClosure K)
  have : FiniteDimensional K L := Module.Finite.of_restrictScalars_finite ℚ K L
  have : FiniteDimensional K F₀ := LinearEquiv.finiteDimensional ι.equivFieldRange.toLinearEquiv
  have : FiniteDimensional K Sup := IntermediateField.finiteDimensional_sup H F₀
  have : FiniteDimensional K N := normalClosure.is_finiteDimensional K Sup (SeparableClosure K)
  have : Algebra.IsSeparable K N := Algebra.IsSeparable.of_integral K N
  have : IsGalois K N := ⟨⟩
  have : NumberField N := NumberField.of_module_finite K N
  let H_N : IntermediateField K N := H.restrict hHN
  have : FiniteDimensional K H_N :=
    LinearEquiv.finiteDimensional (IntermediateField.restrictAlgEquiv hHN).toLinearEquiv
  have : NumberField H_N := NumberField.of_module_finite K H_N
  let φLN : L →ₐ[K] N := (IntermediateField.inclusion hFN).comp ι.equivFieldRange.toAlgHom
  let _ : Algebra L N := φLN.toRingHom.toAlgebra
  have : IsScalarTower K L N :=
    IsScalarTower.of_algebraMap_eq fun r ↦ by
      change algebraMap K N r = φLN (algebraMap K L r); simp [φLN]
  let φMN : M →ₐ[L] N :=
    { toRingHom := (IntermediateField.inclusion hMN).toRingHom.comp eM.toRingHom
      commutes' := fun x ↦ Subtype.ext (heM x) }
  have hunrH : ∀ (q : Ideal (𝓞 H_N)) [q.IsPrime], q ≠ ⊥ → Algebra.IsUnramifiedAt (𝓞 K) q := by
    intro q _ hqne
    let eH : H_N ≃ₐ[K] H := (IntermediateField.restrictAlgEquiv hHN).symm
    let eH_ring := (NumberField.RingOfIntegers.mapAlgEquiv eH).toRingEquiv
    let qH : Ideal (𝓞 H) := q.map eH_ring
    have hqH_prime : qH.IsPrime := Ideal.map_isPrime_of_equiv eH_ring
    have hqH_ne : qH ≠ ⊥ := (Ideal.map_eq_bot_iff_of_injective eH_ring.injective).not.mpr hqne
    have hunr := TauCeti.ClassFieldTheory.isUnramifiedAt_hilbertClassField K ⟨qH, hqH_prime, hqH_ne⟩
    have hcom : qH.comap (NumberField.RingOfIntegers.mapAlgEquiv eH) = q :=
      Ideal.comap_map_of_bijective _ (NumberField.RingOfIntegers.mapAlgEquiv eH).bijective
    exact ((NumberField.RingOfIntegers.mapAlgEquiv eH).isUnramifiedAt_iff_of_eq_comap
      hcom.symm).mpr hunr
  have hgen : ∀ σ : N ≃ₐ[L] N, (∀ x ∈ H_N, σ x = x) → ∀ m : M, σ (φMN m) = φMN m := by
    intro σ hσ m
    let σ₀ : N ≃ₐ[K] N := σ.restrictScalars K
    let f : ↥Sup →+* N := σ₀.toRingHom.comp (IntermediateField.inclusion hMN).toRingHom
    let g : ↥Sup →+* N := (IntermediateField.inclusion hMN).toRingHom
    exact eq_on_sup_of_ringHom f g (fun r ↦ σ₀.commutes r)
      (fun z ↦ hσ ⟨z.1, hHN z.2⟩ ((IntermediateField.mem_restrict hHN _).mpr z.2))
      (fun w ↦ by
        obtain ⟨wL, hwL⟩ := w.2
        change σ ⟨w.1, hMN (hF w.2)⟩ = ⟨w.1, hMN (hF w.2)⟩
        have hweq : (⟨w.1, hMN (hF w.2)⟩ : N) = algebraMap L N wL := Subtype.ext hwL.symm
        rw [hweq, σ.commutes wL]) (eM m)
  exact isUnramifiedAt_of_normalClosure_tower H_N hunrH φMN hgen

private theorem isUnramifiedAtInfinitePlaces_of_sup_equiv
    {K L M : Type} [Field K] [NumberField K] [Field L]
    [Field M] [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M]
    (ι : L →ₐ[K] SeparableClosure K)
    (eM : M ≃ₐ[K] ↥(TauCeti.ClassFieldTheory.hilbertClassField K ⊔ ι.fieldRange))
    (heM : ∀ x : L, (eM (algebraMap L M x) : SeparableClosure K) = ι x) :
    IsUnramifiedAtInfinitePlaces L M := by
  let H := TauCeti.ClassFieldTheory.hilbertClassField K
  let F₀ := ι.fieldRange
  let Sup := H ⊔ F₀
  have hH : H ≤ Sup := le_sup_left
  have hF : F₀ ≤ Sup := le_sup_right
  refine ⟨fun w ↦ ?_⟩
  rw [← InfinitePlace.mk_embedding w, InfinitePlace.isUnramified_mk_iff_isUnmixed]
  intro hreal
  rw [ComplexEmbedding.isReal_iff] at hreal ⊢
  ext x
  let φ := w.embedding
  let f : ↥Sup →+* ℂ := (ComplexEmbedding.conjugate φ).comp eM.symm.toRingHom
  let g : ↥Sup →+* ℂ := φ.comp eM.symm.toRingHom
  have hfix := eq_on_sup_of_ringHom f g (fun r ↦ by
    change ComplexEmbedding.conjugate φ (eM.symm (algebraMap K Sup r)) =
      φ (eM.symm (algebraMap K Sup r))
    rw [eM.symm.commutes r, IsScalarTower.algebraMap_apply K L M]
    exact RingHom.congr_fun hreal (algebraMap K L r)) (fun z ↦ by
    let inclH : H →+* M :=
      (eM.symm.toAlgHom.comp (IntermediateField.inclusion hH)).toRingHom
    let ψ : H →+* ℂ := φ.comp inclH
    have hψ_real : ComplexEmbedding.IsReal (ψ.comp (algebraMap K H)) := by
      rw [ComplexEmbedding.isReal_iff]
      have hcomp : ψ.comp (algebraMap K H) =
          (φ.comp (algebraMap L M)).comp (algebraMap K L) := by
        ext r
        change φ (eM.symm ⟨(algebraMap K H r).1, hH (H.algebraMap_mem r)⟩) =
          φ (algebraMap L M (algebraMap K L r))
        have hr : (⟨(algebraMap K H r).1, hH (H.algebraMap_mem r)⟩ : Sup) =
            eM (algebraMap K M r) := by rw [eM.commutes]; rfl
        rw [hr, eM.symm_apply_apply, IsScalarTower.algebraMap_apply K L M]
      rw [hcomp, ← ComplexEmbedding.conjugate_comp, hreal]
    have hunrH : (InfinitePlace.mk ψ).IsUnramified K :=
      (TauCeti.ClassFieldTheory.isUnramifiedAtInfinitePlaces_hilbertClassField K).isUnramified _
    have hunmix := (InfinitePlace.isUnramified_mk_iff_isUnmixed).mp hunrH hψ_real
    rw [ComplexEmbedding.isReal_iff] at hunmix
    exact RingHom.congr_fun hunmix z) (fun w₀ ↦ by
    obtain ⟨wL, hwL⟩ := w₀.2
    have hw : (⟨w₀.1, hF w₀.2⟩ : Sup) = eM (algebraMap L M wL) :=
      Subtype.ext (hwL ▸ (heM wL).symm)
    change ComplexEmbedding.conjugate φ (eM.symm ⟨w₀.1, hF w₀.2⟩) =
      φ (eM.symm ⟨w₀.1, hF w₀.2⟩)
    rw [hw, eM.symm_apply_apply]
    exact RingHom.congr_fun hreal wL) (eM x)
  change ComplexEmbedding.conjugate φ (eM.symm (eM x)) = φ (eM.symm (eM x)) at hfix
  rwa [eM.symm_apply_apply] at hfix

private theorem finrank_dvd_classNumber_of_sup_equiv
    {K L M : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field M] [NumberField M] [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M]
    (ι : L →ₐ[K] SeparableClosure K)
    (eM : M ≃ₐ[K] ↥(TauCeti.ClassFieldTheory.hilbertClassField K ⊔ ι.fieldRange))
    (heM : ∀ x : L, (eM (algebraMap L M x) : SeparableClosure K) = ι x) :
    Module.finrank L M ∣ NumberField.classNumber L := by
  have : Algebra.IsAlgebraic K (SeparableClosure K) :=
    Algebra.IsAlgebraic.tower_bot K (SeparableClosure K) (AlgebraicClosure K)
  have : Normal L M :=
    normal_of_sup_equiv (TauCeti.ClassFieldTheory.hilbertClassField K) ι eM heM
  have : Algebra.IsSeparable L M := Algebra.IsSeparable.of_integral L M
  have : IsGalois L M := ⟨⟩
  have : IsMulCommutative (M ≃ₐ[L] M) :=
    isMulCommutative_aut_of_sup_equiv (TauCeti.ClassFieldTheory.hilbertClassField K) ι eM heM
  have : IsAbelianGalois L M := ⟨⟩
  let κ : M →ₐ[L] SeparableClosure L := IsSepClosed.lift
  have hle_H : κ.fieldRange ≤ TauCeti.ClassFieldTheory.hilbertClassField L :=
    (TauCeti.ClassFieldTheory.fieldRange_le_hilbertClassField_iff κ).mpr
      ⟨isUnramifiedAt_of_sup_equiv ι eM heM, isUnramifiedAtInfinitePlaces_of_sup_equiv ι eM heM⟩
  have hfin_eq : Module.finrank L M = Module.finrank L κ.fieldRange :=
    κ.equivFieldRange.toLinearEquiv.finrank_eq
  rw [← TauCeti.ClassFieldTheory.finrank_hilbertClassField L, hfin_eq]
  exact IntermediateField.finrank_dvd_of_le_right hle_H

/-- **General tower class-number divisibility.** For any finite extension `L / K` of number
fields and any `K`-algebra embedding `ι : L →ₐ[K] SeparableClosure K`, the class number of `K`
divides `[H_K ⊓ ι(L) : K] * classNumber L`, where `H_K` is the Hilbert class field of `K`. -/
theorem classNumber_dvd_finrank_inf_mul_classNumber
    {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    (ι : L →ₐ[K] SeparableClosure K) :
    NumberField.classNumber K ∣
      Module.finrank K ↥(TauCeti.ClassFieldTheory.hilbertClassField K ⊓ ι.fieldRange) *
        NumberField.classNumber L := by
  have : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq fun r ↦ by simp
  have : FiniteDimensional K L := Module.Finite.of_restrictScalars_finite ℚ K L
  let H := TauCeti.ClassFieldTheory.hilbertClassField K
  let F₀ := ι.fieldRange
  have : FiniteDimensional K F₀ := LinearEquiv.finiteDimensional ι.equivFieldRange.toLinearEquiv
  have : FiniteDimensional K ↥(H ⊔ F₀) := IntermediateField.finiteDimensional_sup H F₀
  have : NumberField ↥(H ⊔ F₀) := NumberField.of_module_finite K ↥(H ⊔ F₀)
  let φLM : L →ₐ[K] ↥(H ⊔ F₀) :=
    (IntermediateField.inclusion le_sup_right).comp ι.equivFieldRange.toAlgHom
  let _ : Algebra L ↥(H ⊔ F₀) := φLM.toRingHom.toAlgebra
  have : IsScalarTower K L ↥(H ⊔ F₀) :=
    IsScalarTower.of_algebraMap_eq fun r ↦ by
      change algebraMap K ↥(H ⊔ F₀) r = φLM (algebraMap K L r); simp [φLM]
  have hdvd_L : Module.finrank L ↥(H ⊔ F₀) ∣ NumberField.classNumber L :=
    finrank_dvd_classNumber_of_sup_equiv ι AlgEquiv.refl fun _ ↦ rfl
  have hprod :
      Module.finrank K ↥(H ⊓ F₀) * Module.finrank L ↥(H ⊔ F₀) = NumberField.classNumber K := by
    rw [finrank_inf_mul_finrank_sup H ι AlgEquiv.refl,
      TauCeti.ClassFieldTheory.finrank_hilbertClassField K]
  rw [← hprod]
  exact mul_dvd_mul_left _ hdvd_L

/-! ### 2. Real Quadratic Embedding into `ℚ(ζ_{4d})⁺` -/

/-- **Real quadratic embedding into the maximal real cyclotomic subfield.** For every positive
integer `d`, `QuadraticAlgebra ℚ (d : ℚ) 0` admits a `ℚ`-algebra homomorphism into
`NumberField.maximalRealSubfield (CyclotomicField (4 * d) ℚ)`. -/
theorem nonempty_algHom_quadraticAlgebra_realCyclotomic (d : ℕ) (hd : 0 < d) :
    Nonempty (QuadraticAlgebra ℚ (d : ℚ) 0 →ₐ[ℚ]
      NumberField.maximalRealSubfield (CyclotomicField (4 * d) ℚ)) := by
  have : NeZero (4 * d) := ⟨by omega⟩
  have : IsCyclotomicExtension {4 * d} ℚ (CyclotomicField (4 * d) ℚ) :=
    @CyclotomicField.isCyclotomicExtension (4 * d) ⟨by omega⟩ ℚ _ ⟨by positivity⟩
  have hζ := IsCyclotomicExtension.zeta_spec (4 * d) ℚ (CyclotomicField (4 * d) ℚ)
  obtain ⟨x, -, hx⟩ := TauCeti.Multiquadratic.exists_mem_sq_eq_natCast
    (F := (⊤ : IntermediateField ℚ (CyclotomicField (4 * d) ℚ))) (by omega) hζ trivial dvd_rfl
  have hx_real : x ∈ NumberField.maximalRealSubfield (CyclotomicField (4 * d) ℚ) := by
    rw [NumberField.mem_maximalRealSubfield_iff]
    intro φ
    have hsq : (φ x) ^ 2 = ((Real.sqrt d : ℝ) : ℂ) ^ 2 := by
      calc
        (φ x) ^ 2 = φ (x ^ 2) := (map_pow φ x 2).symm
        _ = φ (d : CyclotomicField (4 * d) ℚ) := by rw [hx]
        _ = (d : ℂ) := map_natCast φ d
        _ = ((Real.sqrt d : ℝ) : ℂ) ^ 2 := by
          rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg d), Complex.ofReal_natCast]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h <;> simp [h]
  let y : NumberField.maximalRealSubfield (CyclotomicField (4 * d) ℚ) := ⟨x, hx_real⟩
  have hy :
      y * y = (d : ℚ) • (1 : NumberField.maximalRealSubfield (CyclotomicField (4 * d) ℚ)) +
        (0 : ℚ) • y := by
    rw [zero_smul, add_zero, Algebra.smul_def, mul_one]
    exact Subtype.ext (by simpa [sq] using hx)
  exact ⟨QuadraticAlgebra.lift ⟨y, hy⟩⟩

end Papers.arxiv_2205_07016
