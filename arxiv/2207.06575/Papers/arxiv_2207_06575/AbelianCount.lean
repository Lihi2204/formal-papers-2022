module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chungan Ji, Dasheng Wei, "On the number of
   certain Galois extensions of local fields", arXiv:2207.06575,
   https://arxiv.org/abs/2207.06575. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.RingTheory.RootsOfUnity.Basic
public import Papers.arxiv_2207_06575.Notation
public import TauCeti.NumberTheory.LocalField.PowerSubgroup.Basic

import Mathlib.Algebra.Field.TransferInstance
import Mathlib.Algebra.Module.ZMod
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Topology.Homeomorph.Lemmas
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Congr
import TauCeti.NumberTheory.ClassFieldTheory.LocalExistence.Correspondence
import TauCeti.NumberTheory.LocalField.PowerSubgroup.Open
import TauCeti.NumberTheory.LocalField.SquareClass
import TauCeti.RingTheory.RootsOfUnity.Basic

/-!
# Counting Abelian Extensions of Degree 3 and 4 via Local Class Field Theory

This module computes the exact number of abelian Galois extensions of degree `3` and degree `4`
inside `SeparableClosure F` for a finite extension `F / ℚ_[p]`, by combining local class field
theory (`TauCeti.ClassFieldTheory.localClassFieldCorrespondence`) with finite abelian
homomorphism counting on power-class quotients `Fˣ ⧸ (Fˣ)ⁿ`.

## Main declarations

* `Papers.«arxiv-2207.06575».abelianExtensionSet_ncard_eq_subgroups_index`: local class field
  theory bijection identifying `abelianExtensionSet F n` with index-`n` subgroups of
  `Fˣ ⧸ (Fˣ)ⁿ` for `n > 0` in characteristic zero.
* `Papers.«arxiv-2207.06575».card_rootsOfUnity_three_of_exists_isPrimitiveRoot`,
  `card_rootsOfUnity_three_of_not_exists_isPrimitiveRoot`,
  `card_rootsOfUnity_four_of_exists_isPrimitiveRoot`,
  `card_rootsOfUnity_four_of_not_exists_isPrimitiveRoot`: cardinalities of `μ_3(F)` and `μ_4(F)`.
* `Papers.«arxiv-2207.06575».abelianExtensionCount_three_of_ne_three_of_exists_isPrimitiveRoot`,
  `abelianExtensionCount_three_of_ne_three_of_not_exists_isPrimitiveRoot`,
  `abelianExtensionCount_three_of_padicThree_of_not_exists_isPrimitiveRoot`,
  `abelianExtensionCount_three_of_padicThree_of_exists_isPrimitiveRoot`:
  exact counts of cubic abelian extensions of `F / ℚ_[p]`.
* `Papers.«arxiv-2207.06575».abelianExtensionCount_four_mul_of_not_exists_isPrimitiveRoot`,
  `abelianExtensionCount_four_of_not_exists_isPrimitiveRoot`,
  `abelianExtensionCount_four_mul_of_exists_isPrimitiveRoot`,
  `abelianExtensionCount_four_of_exists_isPrimitiveRoot`: exact counts of quartic abelian
  extensions of `F / ℚ_[2]`.

## Source correspondence

* `main.tex`:
  - Section 3 (computation of `|Ab(3)|`):
    `abelianExtensionCount_three_of_ne_three_of_exists_isPrimitiveRoot`,
    `abelianExtensionCount_three_of_ne_three_of_not_exists_isPrimitiveRoot`,
    `abelianExtensionCount_three_of_padicThree_of_not_exists_isPrimitiveRoot`,
    `abelianExtensionCount_three_of_padicThree_of_exists_isPrimitiveRoot`.
  - Section 4, proof of Proposition 4.3 (computation of `|Ab(4)|` for `p = 2`):
    `abelianExtensionSet_ncard_eq_subgroups_index`,
    `abelianExtensionCount_four_mul_of_not_exists_isPrimitiveRoot`,
    `abelianExtensionCount_four_of_not_exists_isPrimitiveRoot`,
    `abelianExtensionCount_four_mul_of_exists_isPrimitiveRoot`,
    `abelianExtensionCount_four_of_exists_isPrimitiveRoot`.
-/

public section
noncomputable section

namespace Papers.arxiv_2207_06575

open ValuativeRel TauCeti TauCeti.ClassFieldTheory

/-! ### 1. Local class field theory bijection -/

section LocalCFTBijection

private lemma degree_ofOpenNormal_eq_index {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
    (V : OpenNormalSubgroup G) :
    (NormalLayer.ofOpenNormal V).degree = V.toSubgroup.index := by
  rw [NormalLayer.degree_eq_natCard_gal,
    Nat.card_congr (NormalLayer.galOfOpenNormalEquiv V).toEquiv, Subgroup.index_eq_card]

private lemma exists_abelianLayer_classField_eq (F : Type) [Field F]
    {L : IntermediateField F (SeparableClosure F)}
    (hfin : FiniteDimensional F L) (hab : IsAbelianGalois F L) :
    ∃ V : AbelianLayer (AbsoluteGaloisGroup F), classField F V.1 = L := by
  have hgal : IsGalois F L := inferInstance
  obtain ⟨V₀, hV₀⟩ := (exists_classField_eq_iff L).mpr ⟨hfin, hgal⟩
  have hAb : V₀.IsAbelianClassFieldLayer := by
    rw [← isAbelianGalois_classField_iff, hV₀]
    exact hab
  exact ⟨⟨V₀, hAb⟩, hV₀⟩

private noncomputable def abelianLayerEquivAbelianExtensionSet (F : Type) [Field F]
    {n : ℕ} (hn : 0 < n) :
    {V : AbelianLayer (AbsoluteGaloisGroup F) | (NormalLayer.ofOpenNormal V.1).degree = n} ≃
      abelianExtensionSet F n where
  toFun V := ⟨classField F V.1.1, by
    rw [mem_abelianExtensionSet_iff]
    refine ⟨?_, (isAbelianGalois_classField_iff (F := F)).mpr V.1.2⟩
    rw [finrank_classField, ← degree_ofOpenNormal_eq_index]
    exact V.2⟩
  invFun L := by
    have hfin : FiniteDimensional F L.1 :=
      Module.finite_of_finrank_pos (L.2.1.symm ▸ hn)
    have hEx := exists_abelianLayer_classField_eq F hfin L.2.2
    refine ⟨hEx.choose, ?_⟩
    rw [Set.mem_ofPred_eq, degree_ofOpenNormal_eq_index, ← finrank_classField, hEx.choose_spec]
    exact L.2.1
  left_inv V := by
    apply Subtype.ext
    apply Subtype.ext
    apply classField_injective F
    have hfin : FiniteDimensional F (classField F V.1.1) := inferInstance
    have hab : IsAbelianGalois F (classField F V.1.1) :=
      (isAbelianGalois_classField_iff (F := F)).mpr V.1.2
    exact (exists_abelianLayer_classField_eq F hfin hab).choose_spec
  right_inv L := by
    apply Subtype.ext
    have hfin : FiniteDimensional F L.1 :=
      Module.finite_of_finrank_pos (L.2.1.symm ▸ hn)
    exact (exists_abelianLayer_classField_eq F hfin L.2.2).choose_spec

private noncomputable def localNormSubgroupsEquivAbelianLayer
    (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (n : ℕ) :
    {N : LocalNormSubgroups F | N.1.toSubgroup.index = n} ≃
      {V : AbelianLayer (AbsoluteGaloisGroup F) | (NormalLayer.ofOpenNormal V.1).degree = n} :=
  (localClassFieldCorrespondence (K := F)).toEquiv.subtypeEquiv fun N ↦ by
    simp only [Set.mem_ofPred_eq, RelIso.coe_fn_toEquiv, localClassFieldCorrespondence_apply,
      localClassField_index]

private noncomputable def subgroupsUnitsEquivLocalNormSubgroups
    (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {n : ℕ} (hn : 0 < n) :
    {N : Subgroup Fˣ | N.index = n} ≃
      {N : LocalNormSubgroups F | N.1.toSubgroup.index = n} where
  toFun N :=
    ⟨⟨⟨N.1, isOpen_of_natCast_index_ne_zero (by
        have h : N.1.index = n := N.2
        rw [h]
        exact Nat.cast_ne_zero.mpr hn.ne')⟩,
      ⟨by
        have h : N.1.index = n := N.2
        rw [h]
        exact hn.ne'⟩⟩,
      N.2⟩
  invFun N := ⟨N.1.1.toSubgroup, N.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext (Subtype.ext (OpenSubgroup.toSubgroup_injective rfl))

private noncomputable def subgroupsQuotientPowEquivSubgroups {G : Type*} [CommGroup G]
    (n : ℕ) :
    {H : Subgroup (G ⧸ (powMonoidHom n : G →* G).range) | H.index = n} ≃
      {N : Subgroup G | N.index = n} where
  toFun H := ⟨H.1.comap (QuotientGroup.mk' (powMonoidHom n : G →* G).range), by
    rw [Set.mem_ofPred_eq, Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective _)]
    exact H.2⟩
  invFun N := ⟨N.1.map (QuotientGroup.mk' (powMonoidHom n : G →* G).range), by
    have hP : (powMonoidHom n : G →* G).range ≤ N.1 := by
      have hsub := Subgroup.powerSubgroup_index_le N.1
      have hN : N.1.index = n := N.2
      rwa [hN, powerSubgroup_eq_range_powMonoidHom] at hsub
    have hcomap : (N.1.map (QuotientGroup.mk' (powMonoidHom n : G →* G).range)).comap
        (QuotientGroup.mk' (powMonoidHom n : G →* G).range) = N.1 := by
      rw [QuotientGroup.comap_map_mk', sup_eq_right.mpr hP]
    rw [Set.mem_ofPred_eq, ← Subgroup.index_comap_of_surjective
      (N.1.map (QuotientGroup.mk' (powMonoidHom n : G →* G).range))
      (QuotientGroup.mk'_surjective _), hcomap]
    exact N.2⟩
  left_inv H := Subtype.ext <| by
    dsimp only
    exact Subgroup.map_comap_eq_self fun x _ ↦ QuotientGroup.mk'_surjective _ x
  right_inv N := Subtype.ext <| by
    have hP : (powMonoidHom n : G →* G).range ≤ N.1 := by
      have hsub := Subgroup.powerSubgroup_index_le N.1
      have hN : N.1.index = n := N.2
      rwa [hN, powerSubgroup_eq_range_powMonoidHom] at hsub
    dsimp only
    rw [QuotientGroup.comap_map_mk', sup_eq_right.mpr hP]

private lemma abelianExtensionSet_ncard_eq_subgroups_index_typeZero
    (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {n : ℕ} (hn : 0 < n) :
    (abelianExtensionSet F n).ncard =
      {H : Subgroup (Fˣ ⧸ (powMonoidHom n : Fˣ →* Fˣ).range) | H.index = n}.ncard := by
  have e : {H : Subgroup (Fˣ ⧸ (powMonoidHom n : Fˣ →* Fˣ).range) | H.index = n} ≃
      abelianExtensionSet F n :=
    (subgroupsQuotientPowEquivSubgroups n).trans
      ((subgroupsUnitsEquivLocalNormSubgroups F hn).trans
        ((localNormSubgroupsEquivAbelianLayer F n).trans
          (abelianLayerEquivAbelianExtensionSet F hn)))
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact (Nat.card_congr e).symm

private lemma abelianExtensionSet_ncard_congr {F₀ F : Type*} [Field F₀] [Field F]
    (eR : F₀ ≃+* F) (n : ℕ) :
    (abelianExtensionSet F₀ n).ncard = (abelianExtensionSet F n).ncard := by
  let bij : IntermediateField F₀ (SeparableClosure F₀) ≃
      IntermediateField F (SeparableClosure F) :=
    { toFun := fun E ↦ E.separableClosureCongr eR
      invFun := fun L ↦
        (L.toSubfield.comap eR.separableClosureCongr.symm.toRingHom).toIntermediateField fun r ↦ by
          change eR.separableClosureCongr.symm (algebraMap F₀ (SeparableClosure F₀) r) ∈ L
          rw [RingEquiv.separableClosureCongr_symm_algebraMap]
          exact L.algebraMap_mem (eR r)
      left_inv := fun E ↦ by
        ext x
        change eR.separableClosureCongr.symm x ∈ E.separableClosureCongr eR ↔ x ∈ E
        simp
      right_inv := fun L ↦ by
        ext x
        rw [IntermediateField.mem_separableClosureCongr]
        change eR.separableClosureCongr.symm (eR.separableClosureCongr x) ∈ L ↔ x ∈ L
        simp }
  have hmem : ∀ E : IntermediateField F₀ (SeparableClosure F₀),
      E ∈ abelianExtensionSet F₀ n ↔ bij E ∈ abelianExtensionSet F n := fun E ↦ by
    change E ∈ abelianExtensionSet F₀ n ↔ E.separableClosureCongr eR ∈ abelianExtensionSet F n
    simp only [mem_abelianExtensionSet_iff, IntermediateField.finrank_separableClosureCongr]
    refine and_congr_right fun _ ↦ ⟨fun hab ↦ ?_, fun hab ↦ ?_⟩
    · have _ : IsAbelianGalois F₀ E := hab
      have hcomm : IsMulCommutative (E ≃ₐ[F₀] E) := inferInstance
      let φ := E.separableClosureCongrAutEquiv eR
      have _ : IsMulCommutative (E.separableClosureCongr eR ≃ₐ[F] E.separableClosureCongr eR) :=
        ⟨⟨fun a b ↦ by
          simpa [map_mul] using congrArg φ (hcomm.is_comm.comm (φ.symm a) (φ.symm b))⟩⟩
      exact ⟨⟩
    · have _ : IsAbelianGalois F (E.separableClosureCongr eR) := hab
      have hcomp : (algebraMap F₀ E).comp eR.symm.toRingHom =
          (E.separableClosureCongrEquiv eR).symm.toRingHom.comp
            (algebraMap F (E.separableClosureCongr eR)) := by
        apply RingHom.ext
        intro y
        apply (E.separableClosureCongrEquiv eR).injective
        simp
      have _ : Normal F₀ E :=
        Normal.of_equiv_equiv (f := eR.symm) (g := (E.separableClosureCongrEquiv eR).symm) hcomp
      have _ : IsGalois F₀ E := ⟨⟩
      have hcomm :
          IsMulCommutative (E.separableClosureCongr eR ≃ₐ[F] E.separableClosureCongr eR) :=
        inferInstance
      let φ := E.separableClosureCongrAutEquiv eR
      have _ : IsMulCommutative (E ≃ₐ[F₀] E) :=
        ⟨⟨fun a b ↦ φ.injective (by simpa [map_mul] using hcomm.is_comm.comm (φ a) (φ b))⟩⟩
      exact ⟨⟩
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_congr (bij.subtypeEquiv hmem)

private lemma ncard_subgroups_quotient_pow_congr {G₁ G₂ : Type*} [CommGroup G₁] [CommGroup G₂]
    (φ : G₁ ≃* G₂) (n : ℕ) :
    {H : Subgroup (G₁ ⧸ (powMonoidHom n : G₁ →* G₁).range) | H.index = n}.ncard =
      {H : Subgroup (G₂ ⧸ (powMonoidHom n : G₂ →* G₂).range) | H.index = n}.ncard := by
  let P₁ := (powMonoidHom n : G₁ →* G₁).range
  let P₂ := (powMonoidHom n : G₂ →* G₂).range
  have hP : P₁.map φ.toMonoidHom = P₂ := by
    ext y
    constructor
    · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
      exact ⟨φ z, by simp [powMonoidHom_apply]⟩
    · rintro ⟨y, rfl⟩
      exact ⟨φ.symm y ^ n, ⟨φ.symm y, rfl⟩, by simp [powMonoidHom_apply]⟩
  let ψ : G₁ ⧸ P₁ ≃* G₂ ⧸ P₂ := QuotientGroup.congr P₁ P₂ φ hP
  let bij : {H : Subgroup (G₁ ⧸ P₁) | H.index = n} ≃ {H : Subgroup (G₂ ⧸ P₂) | H.index = n} :=
    { toFun := fun H ↦ ⟨H.1.map (ψ : G₁ ⧸ P₁ →* G₂ ⧸ P₂),
        (Subgroup.index_map_equiv (H := H.1) ψ).trans H.2⟩
      invFun := fun H ↦ ⟨H.1.map (ψ.symm : G₂ ⧸ P₂ →* G₁ ⧸ P₁),
        (Subgroup.index_map_equiv (H := H.1) ψ.symm).trans H.2⟩
      left_inv := fun H ↦ Subtype.ext (by ext x; simp)
      right_inv := fun H ↦ Subtype.ext (by ext x; simp) }
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_congr bij

private lemma abelianExtensionSet_ncard_eq_of_equiv {F : Type*} [Field F] [ValuativeRel F]
    [tF : TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F]
    {F₀ : Type} (e₀ : F₀ ≃ F) {n : ℕ} (hn : 0 < n) :
    (abelianExtensionSet F n).ncard =
      {H : Subgroup (Fˣ ⧸ (powMonoidHom n : Fˣ →* Fˣ).range) | H.index = n}.ncard := by
  let _ : Field F₀ := e₀.field
  let eR : F₀ ≃+* F := e₀.ringEquiv
  have _ : CharZero F₀ :=
    ⟨fun a b hab ↦ Nat.cast_injective (R := F) (by simpa only [map_natCast] using congrArg eR hab)⟩
  let _ : ValuativeRel F₀ :=
    { vle := fun x y ↦ eR x ≤ᵥ eR y
      vle_total := fun x y ↦ ValuativeRel.vle_total (eR x) (eR y)
      vle_trans := fun h1 h2 ↦ ValuativeRel.vle_trans h1 h2
      vle_add := fun h1 h2 ↦ by simpa only [map_add] using ValuativeRel.vle_add h1 h2
      mul_vle_mul_left := fun h z ↦ by
        simpa only [map_mul] using ValuativeRel.mul_vle_mul_left h (eR z)
      vle_mul_cancel := fun hz h ↦ ValuativeRel.vle_mul_cancel
        (by simpa only [map_zero] using hz) (by simpa only [map_mul] using h)
      not_vle_one_zero := by
        simpa only [map_one, map_zero] using ValuativeRel.not_vle_one_zero (R := F)
      vle_mul_comm := by
        intro x y; simpa only [map_mul] using ValuativeRel.vle_mul_comm (x := eR x) (y := eR y) }
  let _ : TopologicalSpace F₀ := TopologicalSpace.induced eR tF
  let eT : F₀ ≃ₜ F :=
    { toEquiv := eR.toEquiv
      continuous_toFun := continuous_induced_dom
      continuous_invFun := continuous_induced_rng.mpr (by
        have hcomp : (eR : F₀ → F) ∘ eR.invFun = id := funext eR.right_inv
        rw [hcomp]
        exact continuous_id) }
  have _ : IsValuativeTopology F₀ :=
    IsValuativeTopology.of_isInducing (f := eR) eR.surjective ⟨rfl⟩ (fun _ _ ↦ Iff.rfl)
  have _ : LocallyCompactSpace F₀ := eT.locallyCompactSpace_iff.mpr inferInstance
  have _ : ValuativeRel.IsNontrivial F₀ := by
    obtain ⟨γ, hγ0, hγ1⟩ := ValuativeRel.IsNontrivial.exists_lt_one (R := F)
    obtain ⟨x, rfl⟩ := ValuativeRel.valuation_surjective (K := F) γ
    have hx0 : ¬ x ≤ᵥ 0 := by
      rw [Valuation.Compatible.vle_iff_le (v := valuation F), map_zero, not_le]
      exact hγ0
    have hx1 : ¬ 1 ≤ᵥ x := by
      rw [Valuation.Compatible.vle_iff_le (v := valuation F), map_one, not_le]
      exact hγ1
    refine ⟨valuation F₀ (eR.symm x), ?_, ?_⟩
    · intro h0
      have hvle : eR.symm x ≤ᵥ (0 : F₀) := by
        rw [Valuation.Compatible.vle_iff_le (v := valuation F₀), h0, map_zero]
      exact hx0 (by simpa only [show eR.symm x ≤ᵥ (0 : F₀) ↔ eR (eR.symm x) ≤ᵥ eR 0 from Iff.rfl,
        RingEquiv.apply_symm_apply, map_zero] using hvle)
    · intro h1
      have hvle : (1 : F₀) ≤ᵥ eR.symm x := by
        rw [Valuation.Compatible.vle_iff_le (v := valuation F₀), h1, map_one]
      exact hx1 (by simpa only [show (1 : F₀) ≤ᵥ eR.symm x ↔ eR 1 ≤ᵥ eR (eR.symm x) from Iff.rfl,
        RingEquiv.apply_symm_apply, map_one] using hvle)
  have _ : IsNonarchimedeanLocalField F₀ := { }
  rw [← abelianExtensionSet_ncard_congr eR n,
    abelianExtensionSet_ncard_eq_subgroups_index_typeZero F₀ hn,
    ncard_subgroups_quotient_pow_congr (Units.mapEquiv eR.toMulEquiv) n]

private lemma small_of_finitePadicExtension (F : Type*) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (p : ℕ) [Fact p.Prime] [FinitePadicExtension F p] : Small.{0} F := by
  obtain ⟨_, _, hf⟩ := Module.Finite.exists_fin' ℚ_[p] F
  exact small_of_injective (Function.injective_surjInv hf)

/-- By local class field theory, the abelian Galois subextensions of `SeparableClosure F / F` of
degree `n > 0` are in bijection with the index-`n` subgroups of `Fˣ ⧸ (Fˣ)ⁿ` when `F` is a
nonarchimedean local field of characteristic zero. -/
theorem abelianExtensionSet_ncard_eq_subgroups_index
    (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {n : ℕ} (hn : 0 < n) :
    (abelianExtensionSet F n).ncard =
      {H : Subgroup (Fˣ ⧸ (powMonoidHom n : Fˣ →* Fˣ).range) | H.index = n}.ncard := by
  have _ : Fact (TauCeti.residueChar F).Prime := TauCeti.fact_prime_residueChar F
  let _ : FinitePadicExtension F (TauCeti.residueChar F) :=
    TauCeti.finitePadicExtensionOfCharZero F (TauCeti.residueChar F)
  obtain ⟨F₀, ⟨e⟩⟩ := small_of_finitePadicExtension F (TauCeti.residueChar F)
  exact abelianExtensionSet_ncard_eq_of_equiv e.symm hn

end LocalCFTBijection

/-! ### 2. Homomorphism counting for finite abelian groups of bounded exponent -/

section AbelianHomCount

private lemma quotient_pow_eq_one {G : Type*} [CommGroup G] (n : ℕ)
    (x : G ⧸ (powMonoidHom n : G →* G).range) : x ^ n = 1 := by
  induction x using QuotientGroup.induction_on with
  | H g =>
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    exact ⟨g, rfl⟩

private lemma natCard_addMonoidHom_zmod_of_dvd {m n : ℕ} [NeZero m] [NeZero n] (hmn : m ∣ n) :
    Nat.card (ZMod m →+ ZMod n) = m := by
  let d := n / m
  have hd_pos : 0 < d := Nat.div_pos (Nat.le_of_dvd (NeZero.pos n) hmn) (NeZero.pos m)
  have hmd : m * d = n := Nat.mul_div_cancel' hmn
  let e : ZMod m ≃ (ZMod m →+ ZMod n) :=
    { toFun := fun x ↦ ZMod.lift m ⟨zmultiplesHom (ZMod n) ((d * x.val : ℕ) : ZMod n), by
        rw [zmultiplesHom_apply, natCast_zsmul, nsmul_eq_mul, ← Nat.cast_mul, ← mul_assoc, hmd,
          Nat.cast_mul, ZMod.natCast_self, zero_mul]⟩
      invFun := fun f ↦ (((f 1).val / d : ℕ) : ZMod m)
      left_inv := fun x ↦ by
        dsimp only
        have h1 : (ZMod.lift m ⟨zmultiplesHom (ZMod n) ((d * x.val : ℕ) : ZMod n), by
            rw [zmultiplesHom_apply, natCast_zsmul, nsmul_eq_mul, ← Nat.cast_mul, ← mul_assoc, hmd,
              Nat.cast_mul, ZMod.natCast_self, zero_mul]⟩) 1 = ((d * x.val : ℕ) : ZMod n) := by
          rw [← Int.cast_one, ZMod.lift_coe, zmultiplesHom_apply, one_zsmul]
        have hlt : d * x.val < n := by
          calc d * x.val < d * m := Nat.mul_lt_mul_of_pos_left (ZMod.val_lt x) hd_pos
            _ = n := by rw [mul_comm, hmd]
        rw [h1, ZMod.val_cast_of_lt hlt, Nat.mul_div_cancel_left _ hd_pos, ZMod.natCast_zmod_val]
      right_inv := fun f ↦ by
        have h0 : m • f 1 = 0 := by
          rw [← map_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_self, map_zero]
        have hdiv_n : n ∣ m * (f 1).val := by
          rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, ZMod.natCast_zmod_val,
            ← nsmul_eq_mul, h0]
        have hdiv_d : d ∣ (f 1).val := by
          apply Nat.dvd_of_mul_dvd_mul_left (NeZero.pos m)
          rwa [hmd]
        have hlt_m : (f 1).val / d < m := by
          apply Nat.div_lt_of_lt_mul
          calc (f 1).val < n := ZMod.val_lt (f 1)
            _ = d * m := by rw [mul_comm, hmd]
        apply AddMonoidHom.ext
        intro z
        obtain ⟨k, rfl⟩ := ZMod.intCast_surjective z
        rw [← zsmul_one k, map_zsmul, map_zsmul]
        congr 1
        dsimp only
        have h1 : (ZMod.lift m ⟨zmultiplesHom (ZMod n)
            ((d * (((f 1).val / d : ℕ) : ZMod m).val : ℕ) : ZMod n), by
            rw [zmultiplesHom_apply, natCast_zsmul, nsmul_eq_mul, ← Nat.cast_mul, ← mul_assoc,
              hmd, Nat.cast_mul, ZMod.natCast_self, zero_mul]⟩) 1 =
            ((d * (((f 1).val / d : ℕ) : ZMod m).val : ℕ) : ZMod n) := by
          rw [← Int.cast_one, ZMod.lift_coe, zmultiplesHom_apply, one_zsmul]
        rw [h1, ZMod.val_cast_of_lt hlt_m, Nat.mul_div_cancel' hdiv_d, ZMod.natCast_zmod_val] }
  exact (Nat.card_congr e).symm.trans (Nat.card_zmod m)

private noncomputable def monoidHomMultiplicativeEquivAddMonoidHom
    (Q : Type*) [CommGroup Q] (n : ℕ) :
    (Q →* Multiplicative (ZMod n)) ≃ (Additive Q →+ ZMod n) where
  toFun φ :=
    { toFun := fun x ↦ (φ x.toMul).toAdd
      map_zero' := by simp
      map_add' := fun x y ↦ by simp [toMul_add, map_mul, toAdd_mul] }
  invFun ψ :=
    { toFun := fun x ↦ Multiplicative.ofAdd (ψ (Additive.ofMul x))
      map_one' := by simp
      map_mul' := fun x y ↦ by simp [ofMul_mul, map_add, ofAdd_add] }
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl

open scoped DirectSum in
private lemma natCard_monoidHom_zmod_eq_card (Q : Type*) [CommGroup Q] [Finite Q]
    {n : ℕ} (hn : n ≠ 0) (hexp : ∀ x : Q, x ^ n = 1) :
    Nat.card (Q →* Multiplicative (ZMod n)) = Nat.card Q := by
  classical
  have : NeZero n := ⟨hn⟩
  let A := Additive Q
  have hA_exp : ∀ x : A, n • x = 0 := fun x ↦ Additive.toMul.injective <| by
    rw [toMul_nsmul, toMul_zero]
    exact hexp x.toMul
  obtain ⟨ι, _, p, hp, k, ⟨e⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite A
  have hne : ∀ i : ι, NeZero (p i ^ k i) := fun i ↦ ⟨pow_ne_zero _ (hp i).ne_zero⟩
  have hdvd : ∀ i : ι, p i ^ k i ∣ n := fun i ↦ by
    rw [← ZMod.natCast_eq_zero_iff]
    have h0 : DirectSum.of (fun j : ι ↦ ZMod (p j ^ k j)) i (n • (1 : ZMod (p i ^ k i))) = 0 := by
      rw [map_nsmul]
      calc n • DirectSum.of (fun j : ι ↦ ZMod (p j ^ k j)) i 1
          = n • e (e.symm (DirectSum.of (fun j : ι ↦ ZMod (p j ^ k j)) i 1)) := by
            rw [e.apply_symm_apply]
        _ = e (n • e.symm (DirectSum.of (fun j : ι ↦ ZMod (p j ^ k j)) i 1)) :=
            (map_nsmul e _ _).symm
        _ = 0 := by rw [hA_exp, map_zero]
    have h1 := congrArg (fun z : ⨁ j, ZMod (p j ^ k j) ↦ z i) h0
    simpa [DirectSum.of_eq_same, nsmul_eq_mul] using h1
  let e1 : (Q →* Multiplicative (ZMod n)) ≃ (∀ i : ι, ZMod (p i ^ k i) →+ ZMod n) :=
    (monoidHomMultiplicativeEquivAddMonoidHom Q n).trans
      { toFun := fun f i ↦
          f.comp (e.symm.toAddMonoidHom.comp (DirectSum.of (fun j : ι ↦ ZMod (p j ^ k j)) i))
        invFun := fun g ↦ (DirectSum.toAddMonoid g).comp e.toAddMonoidHom
        left_inv := fun f ↦ by
          apply AddMonoidHom.ext
          intro x
          have hx : x = e.symm (e x) := (e.symm_apply_apply x).symm
          conv_rhs => rw [hx]
          rw [AddMonoidHom.comp_apply]
          change (DirectSum.toAddMonoid fun i ↦
            f.comp (e.symm.toAddMonoidHom.comp
              (DirectSum.of (fun j : ι ↦ ZMod (p j ^ k j)) i))) (e x) = f (e.symm (e x))
          induction e x using DirectSum.induction_on with
          | zero => simp
          | of i a =>
            rw [DirectSum.toAddMonoid_of, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply]
            rfl
          | add y z hy hz => rw [map_add, map_add, map_add, hy, hz]
        right_inv := fun g ↦ by
          ext i a
          simp [AddMonoidHom.comp_apply] }
  let e2 : A ≃ (∀ i : ι, ZMod (p i ^ k i)) := e.toEquiv.trans DFinsupp.equivFunOnFintype
  rw [Nat.card_congr e1, Nat.card_pi, (Nat.card_congr Additive.toMul).symm,
    Nat.card_congr e2, Nat.card_pi]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [natCard_addMonoidHom_zmod_of_dvd (hdvd i), Nat.card_zmod]

private lemma ncard_subgroups_index_eq_prime_of_exponent_dvd (Q : Type*) [CommGroup Q] [Finite Q]
    {p : ℕ} (hp : p.Prime) (hexp : ∀ x : Q, x ^ p = 1) :
    {H : Subgroup Q | H.index = p}.ncard = (Nat.card Q - 1) / (p - 1) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : Finite (Q →* Multiplicative (ZMod p)) :=
    Finite.of_injective _ DFunLike.coe_injective
  let _ : Fintype Q := Fintype.ofFinite Q
  let _ : Fintype (Subgroup Q) := Fintype.ofFinite (Subgroup Q)
  let _ : Fintype (Q →* Multiplicative (ZMod p)) := Fintype.ofFinite _
  let S : Set (Subgroup Q) := {H | H.index = p}
  let Φ : Finset (Q →* Multiplicative (ZMod p)) := Finset.univ.erase 1
  have hmaps : ∀ φ ∈ Φ, φ.ker ∈ S.toFinset := fun φ hφ ↦ by
    rw [Set.mem_toFinset]
    change φ.ker.index = p
    have hne : φ ≠ 1 := (Finset.mem_erase.mp hφ).1
    have hdvd : Nat.card φ.range ∣ p := by
      have hd := Subgroup.card_subgroup_dvd_card φ.range
      rwa [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod] at hd
    have hnot1 : Nat.card φ.range ≠ 1 := fun h1 ↦ by
      have hbot : φ.range = ⊥ := Subgroup.eq_bot_of_card_eq _ h1
      apply hne
      ext x
      have hx : φ x ∈ (⊥ : Subgroup (Multiplicative (ZMod p))) := hbot ▸ ⟨x, rfl⟩
      exact Subgroup.mem_bot.mp hx
    have hcard : Nat.card φ.range = p := (hp.eq_one_or_self_of_dvd _ hdvd).resolve_left hnot1
    rw [Subgroup.index_eq_card, Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv,
      hcard]
  have hfiber : ∀ H ∈ S.toFinset, (Φ.filter (fun φ ↦ φ.ker = H)).card = p - 1 := fun H hH ↦ by
    have hHidx : H.index = p := Set.mem_toFinset.mp hH
    have hcardQ : Nat.card (Q ⧸ H) = p := by rwa [← Subgroup.index_eq_card]
    have hcyc : IsCyclic (Q ⧸ H) := isCyclic_of_prime_card hcardQ
    let e0 : Q ⧸ H ≃* Multiplicative (ZMod p) :=
      (zmodCyclicMulEquiv hcyc).symm.trans
        (AddEquiv.toMultiplicative (ZMod.ringEquivCongr hcardQ).toAddEquiv)
    have hbot : H ≠ ⊤ := fun htop ↦ by
      rw [htop, Subgroup.index_top] at hHidx
      exact hp.ne_one hHidx.symm
    let bij : {φ : Q →* Multiplicative (ZMod p) // φ ∈ Φ.filter (fun φ ↦ φ.ker = H)} ≃
        MulAut (Q ⧸ H) :=
      { toFun := fun ⟨φ, hφ⟩ ↦
          have hker : φ.ker = H := (Finset.mem_filter.mp hφ).2
          have hle : H ≤ φ.ker := hker.ge
          let g : Q ⧸ H →* Multiplicative (ZMod p) := QuotientGroup.lift H φ fun x hx ↦ hle hx
          have ginj : Function.Injective g := by
            rw [← MonoidHom.ker_eq_bot_iff, QuotientGroup.ker_lift, hker, Subgroup.map_eq_bot_iff,
              QuotientGroup.ker_mk']
          have gbij : Function.Bijective g := by
            have hinj' : Function.Injective (e0.symm.toMonoidHom.comp g) :=
              e0.symm.injective.comp ginj
            have hbij' := Finite.injective_iff_bijective.mp hinj'
            have hcomp : g = e0.toMonoidHom.comp (e0.symm.toMonoidHom.comp g) := by
              ext q; simp
            rw [hcomp]
            exact e0.bijective.comp hbij'
          (MulEquiv.ofBijective g gbij).trans e0.symm
        invFun := fun α ↦ ⟨(e0.toMonoidHom.comp α.toMonoidHom).comp (QuotientGroup.mk' H), by
          rw [Finset.mem_filter, Finset.mem_erase]
          have hker : ((e0.toMonoidHom.comp α.toMonoidHom).comp (QuotientGroup.mk' H)).ker = H := by
            ext x
            simp [QuotientGroup.eq_one_iff]
          refine ⟨⟨fun h1 ↦ hbot ?_, Finset.mem_univ _⟩, hker⟩
          rw [← hker, h1, MonoidHom.ker_one]⟩
        left_inv := fun ⟨φ, hφ⟩ ↦ by
          apply Subtype.ext
          ext x
          simp
        right_inv := fun α ↦ by
          apply MulEquiv.ext
          intro q
          induction q using QuotientGroup.induction_on with
          | H x => simp }
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    have hcard_eq : Nat.card {φ : Q →* Multiplicative (ZMod p) //
        φ ∈ Φ.filter (fun φ ↦ φ.ker = H)} = Nat.card (MulAut (Q ⧸ H)) :=
      Nat.card_congr bij
    exact hcard_eq.trans (by rw [IsCyclic.card_mulAut, hcardQ, Nat.totient_prime hp])
  have hsum := Finset.card_eq_sum_card_fiberwise (f := fun φ : Q →* Multiplicative (ZMod p) ↦ φ.ker)
    (s := Φ) (t := S.toFinset) hmaps
  have hΦ : Φ.card = Nat.card Q - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ 1), Finset.card_univ, ← Nat.card_eq_fintype_card,
      natCard_monoidHom_zmod_eq_card Q hp.ne_zero hexp]
  have hS : S.ncard = S.toFinset.card := by
    rw [← Set.ncard_coe_finset S.toFinset, Set.coe_toFinset]
  rw [hΦ, Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul, ← hS, mul_comm] at hsum
  exact Nat.eq_div_of_mul_eq_right (Nat.sub_ne_zero_of_lt hp.one_lt) hsum.symm

private lemma prod_ne_one_filter_card {α : Type*} [Fintype α] [DecidableEq α] [One α] :
    (Finset.univ.filter fun p : α × α ↦ p.1 ≠ 1 ∧ p.2 ≠ 1 ∧ p.1 ≠ p.2).card =
      (Fintype.card α - 1) * (Fintype.card α - 2) := by
  let s : Finset α := Finset.univ.erase 1
  have hs : s.card = Fintype.card α - 1 := Finset.card_erase_of_mem (Finset.mem_univ 1)
  have hbij :
      (Finset.univ.filter fun p : α × α ↦ p.1 ≠ 1 ∧ p.2 ≠ 1 ∧ p.1 ≠ p.2) =
        s.biUnion fun a ↦ (s.erase a).map ⟨fun b ↦ (a, b), fun _ _ h ↦ (Prod.mk.inj h).2⟩ := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_map,
      Finset.mem_erase, s]
    constructor
    · rintro ⟨ha, hb, hab⟩
      exact ⟨a, ⟨ha, trivial⟩, b, ⟨hab.symm, hb, trivial⟩, rfl⟩
    · rintro ⟨a', ⟨ha', _⟩, b', ⟨hba, hb', _⟩, h⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact ⟨ha', hb', hba.symm⟩
  rw [hbij, Finset.card_biUnion]
  · simp only [Finset.card_map]
    have hconst : ∀ a ∈ s, (s.erase a).card = Fintype.card α - 2 := fun a ha ↦ by
      rw [Finset.card_erase_of_mem ha, hs]
      omega
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, hs]
  · intro a _ b _ hab
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    rintro ⟨x, y⟩ hx hy
    simp only [Finset.mem_map, Finset.mem_erase] at hx hy
    obtain ⟨_, _, hxa⟩ := hx
    obtain ⟨_, _, hyb⟩ := hy
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxa
    exact hab (Prod.mk.inj hyb).1.symm

private lemma m2_sq_eq_one (z : Multiplicative (ZMod 2)) : z ^ 2 = 1 :=
  Multiplicative.toAdd.injective <| by
    rw [toAdd_pow, toAdd_one, nsmul_eq_mul, Nat.cast_ofNat]
    have hz : ∀ a : ZMod 2, (2 : ZMod 2) * a = 0 := by decide
    exact hz z.toAdd

private lemma m4_pow_four_eq_one (z : Multiplicative (ZMod 4)) : z ^ 4 = 1 :=
  Multiplicative.toAdd.injective <| by
    rw [toAdd_pow, toAdd_one, nsmul_eq_mul, Nat.cast_ofNat]
    have hz : ∀ a : ZMod 4, (4 : ZMod 4) * a = 0 := by decide
    exact hz z.toAdd

private lemma card_T1_eq_hom_m2 (Q : Type*) [CommGroup Q] :
    Nat.card {φ : Q →* Multiplicative (ZMod 4) | φ ^ 2 = 1} =
      Nat.card (Q →* Multiplicative (ZMod 2)) := by
  let M₂ := Multiplicative (ZMod 2)
  let M₄ := Multiplicative (ZMod 4)
  let ι₂₄ : M₂ →* M₄ :=
    AddMonoidHom.toMultiplicative
      { toFun := fun x : ZMod 2 ↦ ((2 * x.val : ℕ) : ZMod 4)
        map_zero' := by decide
        map_add' := by decide }
  have hι_inj : Function.Injective ι₂₄ := fun a b hab ↦ by
    have h' : ∀ x y : ZMod 2, ((2 * x.val : ℕ) : ZMod 4) = ((2 * y.val : ℕ) : ZMod 4) → x = y := by
      decide
    exact Multiplicative.toAdd.injective (h' a.toAdd b.toAdd hab)
  have hι_range : ∀ y : M₄, y ^ 2 = 1 ↔ y ∈ ι₂₄.range := fun y ↦ by
    have hdec : ∀ a : ZMod 4,
        (2 : ℕ) • a = 0 ↔ ∃ x : ZMod 2, ((2 * x.val : ℕ) : ZMod 4) = a := by decide
    constructor
    · intro hy
      have hy' : (2 : ℕ) • y.toAdd = 0 := by rw [← toAdd_pow, hy, toAdd_one]
      obtain ⟨x, hx⟩ := (hdec y.toAdd).mp hy'
      exact ⟨Multiplicative.ofAdd x, Multiplicative.toAdd.injective hx⟩
    · rintro ⟨x, rfl⟩
      exact Multiplicative.toAdd.injective <| by
        rw [toAdd_pow, toAdd_one]
        exact (hdec _).mpr ⟨x.toAdd, rfl⟩
  let eι : M₂ ≃* ι₂₄.range :=
    MulEquiv.ofBijective ι₂₄.rangeRestrict
      ⟨fun a b h ↦ hι_inj (congrArg Subtype.val h), fun ⟨y, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩⟩
  let bij : {φ : Q →* M₄ // φ ^ 2 = 1} ≃ (Q →* M₂) :=
    { toFun := fun ⟨φ, hφ⟩ ↦
        have hmem : ∀ x : Q, φ x ∈ ι₂₄.range := fun x ↦
          (hι_range (φ x)).mp (by simpa [MonoidHom.pow_apply] using DFunLike.congr_fun hφ x)
        eι.symm.toMonoidHom.comp (φ.codRestrict _ hmem)
      invFun := fun ψ ↦ ⟨ι₂₄.comp ψ, by
        ext x
        simp only [MonoidHom.pow_apply, MonoidHom.comp_apply, MonoidHom.one_apply, ← map_pow,
          m2_sq_eq_one (ψ x), map_one]⟩
      left_inv := fun ⟨φ, hφ⟩ ↦ by
        apply Subtype.ext
        ext x
        have hmem : φ x ∈ ι₂₄.range :=
          (hι_range (φ x)).mp (by simpa [MonoidHom.pow_apply] using DFunLike.congr_fun hφ x)
        exact congrArg Subtype.val (eι.apply_symm_apply ⟨φ x, hmem⟩)
      right_inv := fun ψ ↦ by
        ext x
        apply hι_inj
        exact congrArg Subtype.val (eι.apply_symm_apply (ι₂₄.rangeRestrict (ψ x))) }
  exact Nat.card_congr bij

private lemma ncard_cyclic_index_four_subgroups (Q : Type*) [CommGroup Q] [Finite Q]
    (hexp : ∀ x : Q, x ^ 4 = 1) :
    2 * {H : Subgroup Q | H.index = 4 ∧ ¬ ∀ q : Q ⧸ H, q ^ 2 = 1}.ncard =
      Nat.card Q - Nat.card (Q →* Multiplicative (ZMod 2)) := by
  classical
  let M₂ := Multiplicative (ZMod 2)
  let M₄ := Multiplicative (ZMod 4)
  have : Finite (Q →* M₄) := Finite.of_injective _ DFunLike.coe_injective
  let _ : Fintype Q := Fintype.ofFinite Q
  let _ : Fintype (Subgroup Q) := Fintype.ofFinite (Subgroup Q)
  let _ : Fintype (Q →* M₄) := Fintype.ofFinite _
  let Scyc : Set (Subgroup Q) := {H | H.index = 4 ∧ ¬ ∀ q : Q ⧸ H, q ^ 2 = 1}
  let ScycFin : Finset (Subgroup Q) :=
    Finset.univ.filter fun H ↦ H.index = 4 ∧ ¬ ∀ q : Q ⧸ H, q ^ 2 = 1
  let T₁ : Finset (Q →* M₄) := Finset.univ.filter fun φ ↦ φ ^ 2 = 1
  let T₂ : Finset (Q →* M₄) := Finset.univ.filter fun φ ↦ φ ^ 2 ≠ 1
  have hT₁_card : T₁.card = Nat.card (Q →* M₂) := by
    have eT₁ : {φ : Q →* M₄ // φ ∈ T₁} ≃ {φ : Q →* M₄ // φ ^ 2 = 1} :=
      Equiv.subtypeEquivRight fun φ ↦ by simp [T₁]
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card, Nat.card_congr eT₁]
    exact card_T1_eq_hom_m2 Q
  have hT₁_add_T₂ : T₁.card + T₂.card = Nat.card Q := by
    have hdisj : Disjoint T₁ T₂ := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
    have hunion : T₁ ∪ T₂ = Finset.univ := by ext φ; simp [T₁, T₂, em]
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ,
      ← Nat.card_eq_fintype_card, natCard_monoidHom_zmod_eq_card Q (by decide) hexp]
  have hmaps : ∀ φ ∈ T₂, φ.ker ∈ ScycFin := fun φ hφ ↦ by
    rw [Finset.mem_filter]
    have hne : φ ^ 2 ≠ 1 := (Finset.mem_filter.mp hφ).2
    have hx : ∃ x : Q, (φ x) ^ 2 ≠ 1 := by
      by_contra h
      push Not at h
      apply hne
      ext x
      simpa [MonoidHom.pow_apply] using h x
    obtain ⟨x, hx⟩ := hx
    have hord4 : orderOf (φ x) = 4 := by
      have hdvd4 : orderOf (φ x) ∣ 4 := orderOf_dvd_iff_pow_eq_one.mpr (m4_pow_four_eq_one (φ x))
      have hpos : 0 < orderOf (φ x) := orderOf_pos (φ x)
      have hne1 : orderOf (φ x) ≠ 1 := fun h1 ↦ hx (by rw [orderOf_eq_one_iff.mp h1, one_pow])
      have hne2 : orderOf (φ x) ≠ 2 := fun h2 ↦ hx (by rw [← h2, pow_orderOf_eq_one])
      have hle : orderOf (φ x) ≤ 4 := Nat.le_of_dvd (by decide) hdvd4
      interval_cases orderOf (φ x) <;> omega
    have hsub_ord : orderOf (⟨φ x, x, rfl⟩ : φ.range) = 4 :=
      (Subgroup.orderOf_coe (⟨φ x, x, rfl⟩ : φ.range)).symm.trans hord4
    have hdvd1 : 4 ∣ Nat.card φ.range := by
      conv_lhs => rw [← hsub_ord]
      exact orderOf_dvd_natCard (⟨φ x, x, rfl⟩ : φ.range)
    have hdvd2 : Nat.card φ.range ∣ 4 := by
      have hd := Subgroup.card_subgroup_dvd_card φ.range
      rwa [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod] at hd
    have hcard_range : Nat.card φ.range = 4 := Nat.dvd_antisymm hdvd2 hdvd1
    refine ⟨Finset.mem_univ _, ?_, ?_⟩
    · rw [Subgroup.index_eq_card, Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv,
        hcard_range]
    · intro hsq
      have hx2 := hsq (QuotientGroup.mk x)
      rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, MonoidHom.mem_ker, map_pow] at hx2
      exact hx hx2
  have hfiber : ∀ H ∈ ScycFin, (T₂.filter (fun φ ↦ φ.ker = H)).card = 2 := fun H hH ↦ by
    obtain ⟨_, hHidx, hnot_sq⟩ := Finset.mem_filter.mp hH
    have hcardQ : Nat.card (Q ⧸ H) = 4 := by rwa [← Subgroup.index_eq_card]
    push Not at hnot_sq
    obtain ⟨q₀, hq₀⟩ := hnot_sq
    have hord_q₀ : orderOf q₀ = 4 := by
      have hdvd : orderOf q₀ ∣ 4 := hcardQ ▸ orderOf_dvd_natCard q₀
      have hpos : 0 < orderOf q₀ := orderOf_pos q₀
      have hne1 : orderOf q₀ ≠ 1 := fun h1 ↦ hq₀ (by rw [orderOf_eq_one_iff.mp h1, one_pow])
      have hne2 : orderOf q₀ ≠ 2 := fun h2 ↦ hq₀ (by rw [← h2, pow_orderOf_eq_one])
      have hle : orderOf q₀ ≤ 4 := Nat.le_of_dvd (by decide) hdvd
      interval_cases orderOf q₀ <;> omega
    have hcyc : IsCyclic (Q ⧸ H) := isCyclic_of_orderOf_eq_card q₀ (hord_q₀.trans hcardQ.symm)
    let e0 : Q ⧸ H ≃* M₄ :=
      (zmodCyclicMulEquiv hcyc).symm.trans
        (AddEquiv.toMultiplicative (ZMod.ringEquivCongr hcardQ).toAddEquiv)
    let bij : {φ : Q →* M₄ // φ ∈ T₂.filter (fun φ ↦ φ.ker = H)} ≃ MulAut (Q ⧸ H) :=
      { toFun := fun ⟨φ, hφ⟩ ↦
          have hker : φ.ker = H := (Finset.mem_filter.mp hφ).2
          have hle : H ≤ φ.ker := hker.ge
          let g : Q ⧸ H →* M₄ := QuotientGroup.lift H φ fun x hx ↦ hle hx
          have ginj : Function.Injective g := by
            rw [← MonoidHom.ker_eq_bot_iff, QuotientGroup.ker_lift, hker, Subgroup.map_eq_bot_iff,
              QuotientGroup.ker_mk']
          have gbij : Function.Bijective g := by
            have hinj' : Function.Injective (e0.symm.toMonoidHom.comp g) :=
              e0.symm.injective.comp ginj
            have hbij' := Finite.injective_iff_bijective.mp hinj'
            have hcomp : g = e0.toMonoidHom.comp (e0.symm.toMonoidHom.comp g) := by
              ext q; simp
            rw [hcomp]
            exact e0.bijective.comp hbij'
          (MulEquiv.ofBijective g gbij).trans e0.symm
        invFun := fun α ↦ ⟨(e0.toMonoidHom.comp α.toMonoidHom).comp (QuotientGroup.mk' H), by
          rw [Finset.mem_filter, Finset.mem_filter]
          have hker : ((e0.toMonoidHom.comp α.toMonoidHom).comp (QuotientGroup.mk' H)).ker = H := by
            ext x; simp [QuotientGroup.eq_one_iff]
          refine ⟨⟨Finset.mem_univ _, fun h2 ↦ hq₀ ?_⟩, hker⟩
          obtain ⟨x₀, rfl⟩ := QuotientGroup.mk_surjective q₀
          have h2x := DFunLike.congr_fun h2 x₀
          rw [MonoidHom.pow_apply, MonoidHom.one_apply, MonoidHom.comp_apply,
            MonoidHom.comp_apply, QuotientGroup.mk'_apply] at h2x
          change (e0 (α (QuotientGroup.mk x₀))) ^ 2 = 1 at h2x
          rw [← map_pow, ← map_pow] at h2x
          exact α.injective (e0.injective (by simpa using h2x))⟩
        left_inv := fun ⟨φ, _⟩ ↦ by apply Subtype.ext; ext x; simp
        right_inv := fun α ↦ by
          apply MulEquiv.ext
          intro q
          induction q using QuotientGroup.induction_on with
          | H x => simp }
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    have hcard_eq : Nat.card {φ : Q →* M₄ // φ ∈ T₂.filter (fun φ ↦ φ.ker = H)} =
        Nat.card (MulAut (Q ⧸ H)) := Nat.card_congr bij
    have htot : Nat.totient 4 = 2 := by decide
    exact hcard_eq.trans (by rw [IsCyclic.card_mulAut, hcardQ, htot])
  have hsum := Finset.card_eq_sum_card_fiberwise
    (f := fun φ : Q →* M₄ ↦ φ.ker) (s := T₂) (t := ScycFin) hmaps
  have hScyc : Scyc.ncard = ScycFin.card := by
    rw [← Set.ncard_coe_finset ScycFin]
    congr 1
    ext H
    simp [Scyc, ScycFin]
  have hsum' : T₂.card = 2 * Scyc.ncard := by
    rw [hsum, Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul, hScyc, mul_comm]
  change 2 * Scyc.ncard = Nat.card Q - Nat.card (Q →* M₂)
  omega

private lemma prod_hom_mem_klein {Q : Type*} [CommGroup Q]
    {φ₁ φ₂ : Q →* Multiplicative (ZMod 2)} (h1 : φ₁ ≠ 1) (h2 : φ₂ ≠ 1) (h12 : φ₁ ≠ φ₂) :
    (φ₁.ker ⊓ φ₂.ker).index = 4 ∧ ∀ q : Q ⧸ (φ₁.ker ⊓ φ₂.ker), q ^ 2 = 1 := by
  let M₂ := Multiplicative (ZMod 2)
  let ψ : Q →* M₂ × M₂ := φ₁.prod φ₂
  have hker_ψ : ψ.ker = φ₁.ker ⊓ φ₂.ker := by
    ext x
    simp [ψ, MonoidHom.mem_ker, Subgroup.mem_inf, Prod.ext_iff]
  have hnot1 : Nat.card ψ.range ≠ 1 := fun hc1 ↦ by
    have hbot := Subgroup.eq_bot_of_card_eq _ hc1
    apply h1
    ext x
    have hx : ψ x ∈ (⊥ : Subgroup (M₂ × M₂)) := hbot ▸ ⟨x, rfl⟩
    exact congrArg Prod.fst (Subgroup.mem_bot.mp hx)
  have hnot2 : Nat.card ψ.range ≠ 2 := fun hc2 ↦ by
    obtain ⟨x₁, hx₁⟩ : ∃ x₁ : Q, φ₁ x₁ ≠ 1 := by
      by_contra h
      push Not at h
      exact h1 (MonoidHom.ext h)
    have hψx₁ : ψ x₁ ≠ 1 := fun h ↦ hx₁ (congrArg Prod.fst h)
    have hsub : Subgroup.zpowers (ψ x₁) = ψ.range := by
      have hsq : ψ x₁ ^ 2 = 1 := Prod.ext (m2_sq_eq_one _) (m2_sq_eq_one _)
      have hord2 : orderOf (ψ x₁) = 2 := orderOf_eq_prime hsq hψx₁
      apply Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le_of_mem (H := ψ.range) ⟨x₁, rfl⟩)
      rw [Nat.card_zpowers, hord2, hc2]
    have hm₂ : ∀ y : M₂, y ≠ 1 → y = Multiplicative.ofAdd 1 := fun y hy ↦ by
      have hz : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
      exact Multiplicative.toAdd.injective
        (hz y.toAdd fun h0 ↦ hy (Multiplicative.toAdd.injective h0))
    have hφ₁x₁ : φ₁ x₁ = Multiplicative.ofAdd 1 := hm₂ _ hx₁
    have hcases : φ₂ x₁ = 1 ∨ φ₂ x₁ = Multiplicative.ofAdd 1 := by
      have hz : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
      rcases hz (φ₂ x₁).toAdd with h | h
      · exact Or.inl (Multiplicative.toAdd.injective h)
      · exact Or.inr (Multiplicative.toAdd.injective h)
    rcases hcases with hc | hc
    · apply h2
      ext x
      have hx : ψ x ∈ Subgroup.zpowers (ψ x₁) := hsub.symm ▸ ⟨x, rfl⟩
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hx
      have hk2 := congrArg Prod.snd hk
      have hsnd : (((ψ x₁) ^ k : M₂ × M₂)).2 = (φ₂ x₁) ^ k := rfl
      rw [hsnd, hc, one_zpow] at hk2
      exact hk2.symm
    · apply h12
      ext x
      have hx : ψ x ∈ Subgroup.zpowers (ψ x₁) := hsub.symm ▸ ⟨x, rfl⟩
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hx
      have hk1 := congrArg Prod.fst hk
      have hk2 := congrArg Prod.snd hk
      have hfst : (((ψ x₁) ^ k : M₂ × M₂)).1 = (φ₁ x₁) ^ k := rfl
      have hsnd : (((ψ x₁) ^ k : M₂ × M₂)).2 = (φ₂ x₁) ^ k := rfl
      rw [hfst, hφ₁x₁] at hk1
      rw [hsnd, hc] at hk2
      exact hk1.symm.trans hk2
  have hcard_prod : Nat.card (M₂ × M₂) = 4 := by
    rw [Nat.card_prod, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hdvd : Nat.card ψ.range ∣ 4 :=
    hcard_prod ▸ Subgroup.card_subgroup_dvd_card ψ.range
  have hcard4 : Nat.card ψ.range = 4 := by
    have hle : Nat.card ψ.range ≤ 4 := Nat.le_of_dvd (by decide) hdvd
    have hpos : 0 < Nat.card ψ.range := Nat.card_pos
    interval_cases Nat.card ψ.range <;> omega
  refine ⟨?_, ?_⟩
  · rw [Subgroup.index_eq_card, ← hker_ψ,
      Nat.card_congr (QuotientGroup.quotientKerEquivRange ψ).toEquiv, hcard4]
  · intro q
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, ← hker_ψ, MonoidHom.mem_ker, map_pow]
    exact Prod.ext (m2_sq_eq_one _) (m2_sq_eq_one _)

private lemma ncard_klein_index_four_subgroups (Q : Type*) [CommGroup Q] [Finite Q] :
    6 * {H : Subgroup Q | H.index = 4 ∧ ∀ q : Q ⧸ H, q ^ 2 = 1}.ncard =
      (Nat.card (Q →* Multiplicative (ZMod 2)) - 1) *
        (Nat.card (Q →* Multiplicative (ZMod 2)) - 2) := by
  classical
  let M₂ := Multiplicative (ZMod 2)
  have : Finite (Q →* M₂) := Finite.of_injective _ DFunLike.coe_injective
  let _ : Fintype Q := Fintype.ofFinite Q
  let _ : Fintype (Subgroup Q) := Fintype.ofFinite (Subgroup Q)
  let _ : Fintype (Q →* M₂) := Fintype.ofFinite _
  let Sklein : Set (Subgroup Q) := {H | H.index = 4 ∧ ∀ q : Q ⧸ H, q ^ 2 = 1}
  let SkleinFin : Finset (Subgroup Q) :=
    Finset.univ.filter fun H ↦ H.index = 4 ∧ ∀ q : Q ⧸ H, q ^ 2 = 1
  let P₂ : Finset ((Q →* M₂) × (Q →* M₂)) :=
    Finset.univ.filter fun p ↦ p.1 ≠ 1 ∧ p.2 ≠ 1 ∧ p.1 ≠ p.2
  have hP₂_card : P₂.card = (Nat.card (Q →* M₂) - 1) * (Nat.card (Q →* M₂) - 2) := by
    rw [prod_ne_one_filter_card, ← Nat.card_eq_fintype_card]
  have hmaps : ∀ p ∈ P₂, p.1.ker ⊓ p.2.ker ∈ SkleinFin := fun p hp ↦ by
    have hp2 := (Finset.mem_filter.mp hp).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, prod_hom_mem_klein hp2.1 hp2.2.1 hp2.2.2⟩
  have hfiber : ∀ H ∈ SkleinFin,
      (P₂.filter (fun p ↦ p.1.ker ⊓ p.2.ker = H)).card = 6 := fun H hH ↦ by
    obtain ⟨_, hHidx, hHsq⟩ := Finset.mem_filter.mp hH
    have hcardQ : Nat.card (Q ⧸ H) = 4 := by rwa [← Subgroup.index_eq_card]
    have hcard_hom : Nat.card (Q ⧸ H →* M₂) = 4 := by
      rw [natCard_monoidHom_zmod_eq_card (Q ⧸ H) (by decide) hHsq, hcardQ]
    have : Finite (Q ⧸ H →* M₂) := Finite.of_injective _ DFunLike.coe_injective
    let _ : Fintype (Q ⧸ H →* M₂) := Fintype.ofFinite _
    let P_H : Finset ((Q ⧸ H →* M₂) × (Q ⧸ H →* M₂)) :=
      Finset.univ.filter fun r ↦ r.1 ≠ 1 ∧ r.2 ≠ 1 ∧ r.1 ≠ r.2
    have hP_H_card : P_H.card = 6 := by
      have hfc : Fintype.card (Q ⧸ H →* M₂) = 4 := by
        rw [← Nat.card_eq_fintype_card, hcard_hom]
      rw [prod_ne_one_filter_card, hfc]
    have hsurj := QuotientGroup.mk'_surjective H
    let bij : {p : (Q →* M₂) × (Q →* M₂) // p ∈ P₂.filter (fun p ↦ p.1.ker ⊓ p.2.ker = H)} ≃
        {r : (Q ⧸ H →* M₂) × (Q ⧸ H →* M₂) // r ∈ P_H} :=
      { toFun := fun ⟨⟨φ₁, φ₂⟩, hp⟩ ↦
          have hp' := Finset.mem_filter.mp hp
          have hker : φ₁.ker ⊓ φ₂.ker = H := hp'.2
          have hle1 : H ≤ φ₁.ker := hker ▸ inf_le_left
          have hle2 : H ≤ φ₂.ker := hker ▸ inf_le_right
          have hp2 := (Finset.mem_filter.mp hp'.1).2
          ⟨(QuotientGroup.lift H φ₁ fun x hx ↦ hle1 hx,
            QuotientGroup.lift H φ₂ fun x hx ↦ hle2 hx), by
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
            · intro h1; apply hp2.1; ext x
              exact DFunLike.congr_fun h1 (QuotientGroup.mk x)
            · intro h2; apply hp2.2.1; ext x
              exact DFunLike.congr_fun h2 (QuotientGroup.mk x)
            · intro h12; apply hp2.2.2; ext x
              exact DFunLike.congr_fun h12 (QuotientGroup.mk x)⟩
        invFun := fun ⟨⟨ψ₁, ψ₂⟩, hr⟩ ↦
          have hr' := (Finset.mem_filter.mp hr).2
          let φ₁ := ψ₁.comp (QuotientGroup.mk' H)
          let φ₂ := ψ₂.comp (QuotientGroup.mk' H)
          have h1 : φ₁ ≠ 1 := fun h ↦ hr'.1 (MonoidHom.ext fun q ↦ by
            obtain ⟨x, rfl⟩ := hsurj q; exact DFunLike.congr_fun h x)
          have h2 : φ₂ ≠ 1 := fun h ↦ hr'.2.1 (MonoidHom.ext fun q ↦ by
            obtain ⟨x, rfl⟩ := hsurj q; exact DFunLike.congr_fun h x)
          have h12 : φ₁ ≠ φ₂ := fun h ↦ hr'.2.2 (MonoidHom.ext fun q ↦ by
            obtain ⟨x, rfl⟩ := hsurj q; exact DFunLike.congr_fun h x)
          have hle : H ≤ φ₁.ker ⊓ φ₂.ker := le_inf
            (fun x hx ↦ by simp [φ₁, MonoidHom.mem_ker, (QuotientGroup.eq_one_iff x).mpr hx])
            (fun x hx ↦ by simp [φ₂, MonoidHom.mem_ker, (QuotientGroup.eq_one_iff x).mpr hx])
          have hidx4 : (φ₁.ker ⊓ φ₂.ker).index = 4 := (prod_hom_mem_klein h1 h2 h12).1
          have heq : φ₁.ker ⊓ φ₂.ker = H := by
            have hmul := Subgroup.relIndex_mul_index hle
            rw [hHidx, hidx4] at hmul
            have hrel1 : H.relIndex (φ₁.ker ⊓ φ₂.ker) = 1 := by omega
            exact le_antisymm ((Subgroup.relIndex_eq_one).mp hrel1) hle
          ⟨(φ₁, φ₂), by
            rw [Finset.mem_filter, Finset.mem_filter]
            exact ⟨⟨Finset.mem_univ _, h1, h2, h12⟩, heq⟩⟩
        left_inv := fun ⟨⟨φ₁, φ₂⟩, _⟩ ↦ by
          apply Subtype.ext; apply Prod.ext <;> ext x <;> rfl
        right_inv := fun ⟨⟨ψ₁, ψ₂⟩, _⟩ ↦ by
          apply Subtype.ext
          apply Prod.ext <;> ext x <;> rfl }
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card, Nat.card_congr bij,
      Nat.card_eq_fintype_card, Fintype.card_coe, hP_H_card]
  have hsum := Finset.card_eq_sum_card_fiberwise
    (f := fun p : (Q →* M₂) × (Q →* M₂) ↦ p.1.ker ⊓ p.2.ker) (s := P₂)
    (t := SkleinFin) hmaps
  have hSklein : Sklein.ncard = SkleinFin.card := by
    rw [← Set.ncard_coe_finset SkleinFin]
    congr 1
    ext H
    simp [Sklein, SkleinFin]
  rw [hP₂_card, Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul, ← hSklein] at hsum
  rw [hsum, mul_comm]

private lemma ncard_subgroups_index_four_formula (Q : Type*) [CommGroup Q] [Finite Q]
    (hexp : ∀ x : Q, x ^ 4 = 1) :
    6 * {H : Subgroup Q | H.index = 4}.ncard =
      3 * (Nat.card Q - Nat.card (Q →* Multiplicative (ZMod 2))) +
        (Nat.card (Q →* Multiplicative (ZMod 2)) - 1) *
          (Nat.card (Q →* Multiplicative (ZMod 2)) - 2) := by
  let S : Set (Subgroup Q) := {H | H.index = 4}
  let Scyc : Set (Subgroup Q) := {H | H.index = 4 ∧ ¬ ∀ q : Q ⧸ H, q ^ 2 = 1}
  let Sklein : Set (Subgroup Q) := {H | H.index = 4 ∧ ∀ q : Q ⧸ H, q ^ 2 = 1}
  have hS_part : S = Scyc ∪ Sklein := by
    ext H
    simp only [Set.mem_union, Set.mem_ofPred_eq, S, Scyc, Sklein]
    tauto
  have hS_disj : Disjoint Scyc Sklein := by
    rw [Set.disjoint_left]
    rintro H ⟨_, h1⟩ ⟨_, h2⟩
    exact h1 h2
  have hS_ncard : S.ncard = Scyc.ncard + Sklein.ncard := by
    rw [hS_part, Set.ncard_union_eq hS_disj (Set.toFinite Scyc) (Set.toFinite Sklein)]
  calc
    6 * S.ncard = 6 * (Scyc.ncard + Sklein.ncard) := by rw [hS_ncard]
    _ = 3 * (2 * Scyc.ncard) + 6 * Sklein.ncard := by ring
    _ = 3 * (Nat.card Q - Nat.card (Q →* Multiplicative (ZMod 2))) +
          (Nat.card (Q →* Multiplicative (ZMod 2)) - 1) *
            (Nat.card (Q →* Multiplicative (ZMod 2)) - 2) := by
        rw [ncard_cyclic_index_four_subgroups Q hexp, ncard_klein_index_four_subgroups Q]

end AbelianHomCount

/-! ### 3. Roots of unity and degree 3 abelian extension counts -/

section DegreeThreeCount

/-- In any field, the group of `3`-rd roots of unity has order `3` when a primitive `3`-rd root of
unity exists. -/
theorem card_rootsOfUnity_three_of_exists_isPrimitiveRoot (F : Type*) [Field F]
    (hμ : ∃ ζ : F, IsPrimitiveRoot ζ 3) :
    Nat.card (rootsOfUnity 3 F) = 3 :=
  card_rootsOfUnity_eq_iff_exists_isPrimitiveRoot.mpr hμ

/-- In any field, the group of `3`-rd roots of unity has order `1` when no primitive `3`-rd root
of unity exists. -/
theorem card_rootsOfUnity_three_of_not_exists_isPrimitiveRoot (F : Type*) [Field F]
    (hμ : ¬ ∃ ζ : F, IsPrimitiveRoot ζ 3) :
    Nat.card (rootsOfUnity 3 F) = 1 := by
  have hdvd : Nat.card (rootsOfUnity 3 F) ∣ 3 := TauCeti.card_rootsOfUnity_dvd 3
  have hne : Nat.card (rootsOfUnity 3 F) ≠ 3 :=
    fun h3 ↦ hμ (card_rootsOfUnity_eq_iff_exists_isPrimitiveRoot.mp h3)
  exact (Nat.prime_three.eq_one_or_self_of_dvd _ hdvd).resolve_right hne

/-- In any field, the group of `4`-th roots of unity has order `4` when a primitive `4`-th root of
unity exists. -/
theorem card_rootsOfUnity_four_of_exists_isPrimitiveRoot (F : Type*) [Field F]
    (hμ : ∃ ζ : F, IsPrimitiveRoot ζ 4) :
    Nat.card (rootsOfUnity 4 F) = 4 :=
  card_rootsOfUnity_eq_iff_exists_isPrimitiveRoot.mpr hμ

/-- In a field of characteristic zero, the group of `4`-th roots of unity has order `2` when no
primitive `4`-th root of unity exists. -/
theorem card_rootsOfUnity_four_of_not_exists_isPrimitiveRoot (F : Type*) [Field F] [CharZero F]
    (hμ : ¬ ∃ ζ : F, IsPrimitiveRoot ζ 4) :
    Nat.card (rootsOfUnity 4 F) = 2 := by
  have hdvd4 : Nat.card (rootsOfUnity 4 F) ∣ 4 := TauCeti.card_rootsOfUnity_dvd 4
  have hne4 : Nat.card (rootsOfUnity 4 F) ≠ 4 :=
    fun h4 ↦ hμ (card_rootsOfUnity_eq_iff_exists_isPrimitiveRoot.mp h4)
  have h2 : Nat.card (rootsOfUnity 2 F) = 2 :=
    TauCeti.card_rootsOfUnity_two two_ne_zero
  have hdvd2 : 2 ∣ Nat.card (rootsOfUnity 4 F) :=
    h2 ▸ Subgroup.card_dvd_of_le (rootsOfUnity_le_of_dvd (by decide : 2 ∣ 4))
  have hle : Nat.card (rootsOfUnity 4 F) ≤ 4 := Nat.le_of_dvd (by decide) hdvd4
  have hpos : 0 < Nat.card (rootsOfUnity 4 F) := Nat.card_pos
  rcases hdvd2 with ⟨k, hk⟩
  omega

private lemma abelianExtensionCount_three_general
    (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] :
    (abelianExtensionSet F 3).ncard =
      (3 * Nat.card (rootsOfUnity 3 F) *
          Nat.card 𝓀[F] ^ natCastValuation F 3 (by norm_num) - 1) / 2 := by
  have h3F : ((3 : ℕ) : F) ≠ 0 := by norm_num
  have : (powMonoidHom 3 : Fˣ →* Fˣ).range.FiniteIndex :=
    TauCeti.finiteIndex_range_powMonoidHom h3F
  let Q := Fˣ ⧸ (powMonoidHom 3 : Fˣ →* Fˣ).range
  have : Finite Q := Subgroup.finite_quotient_of_finiteIndex
  have hQ_card : Nat.card Q =
      3 * Nat.card (rootsOfUnity 3 F) * Nat.card 𝓀[F] ^ natCastValuation F 3 (by norm_num) :=
    TauCeti.card_powerClasses h3F
  rw [abelianExtensionSet_ncard_eq_subgroups_index F (by decide),
    ncard_subgroups_index_eq_prime_of_exponent_dvd Q Nat.prime_three (quotient_pow_eq_one 3),
    hQ_card]

/-- When `p ≠ 3` and `F` contains a primitive `3`-rd root of unity, `F` has `4` abelian Galois
extensions of degree `3` inside `SeparableClosure F`. -/
theorem abelianExtensionCount_three_of_ne_three_of_exists_isPrimitiveRoot
    (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (p : ℕ) [Fact p.Prime] [FinitePadicExtension F p]
    (hp : p ≠ 3) (hμ : ∃ ζ : F, IsPrimitiveRoot ζ 3) :
    (abelianExtensionSet F 3).ncard = 4 := by
  have : CharZero F := FinitePadicExtension.charZero F p
  have hcp : CharP 𝓀[F] p := charP_residueField F p
  have hndvd : ¬ ringChar 𝓀[F] ∣ 3 := by
    rw [ringChar.eq 𝓀[F] p]
    exact fun h ↦ hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_three).mp h)
  have hval : natCastValuation F 3 (by norm_num) = 0 :=
    (natCastValuation_eq_zero_iff_not_dvd F 3 (by norm_num)).mpr hndvd
  have hμcard : Nat.card (rootsOfUnity 3 F) = 3 :=
    card_rootsOfUnity_three_of_exists_isPrimitiveRoot F hμ
  rw [abelianExtensionCount_three_general, hval, pow_zero, mul_one, hμcard]

/-- When `p ≠ 3` and `F` contains no primitive `3`-rd root of unity, `F` has `1` abelian Galois
extension of degree `3` inside `SeparableClosure F`. -/
theorem abelianExtensionCount_three_of_ne_three_of_not_exists_isPrimitiveRoot
    (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (p : ℕ) [Fact p.Prime] [FinitePadicExtension F p]
    (hp : p ≠ 3) (hμ : ¬ ∃ ζ : F, IsPrimitiveRoot ζ 3) :
    (abelianExtensionSet F 3).ncard = 1 := by
  have : CharZero F := FinitePadicExtension.charZero F p
  have hcp : CharP 𝓀[F] p := charP_residueField F p
  have hndvd : ¬ ringChar 𝓀[F] ∣ 3 := by
    rw [ringChar.eq 𝓀[F] p]
    exact fun h ↦ hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_three).mp h)
  have hval : natCastValuation F 3 (by norm_num) = 0 :=
    (natCastValuation_eq_zero_iff_not_dvd F 3 (by norm_num)).mpr hndvd
  have hμcard : Nat.card (rootsOfUnity 3 F) = 1 :=
    card_rootsOfUnity_three_of_not_exists_isPrimitiveRoot F hμ
  rw [abelianExtensionCount_three_general, hval, pow_zero, mul_one, hμcard]

/-- When `F` is a finite extension of `ℚ_[3]` with no primitive `3`-rd root of unity, the number
of abelian Galois extensions of degree `3` is `(3 ^ ([F : ℚ_[3]] + 1) - 1) / 2`. -/
theorem abelianExtensionCount_three_of_padicThree_of_not_exists_isPrimitiveRoot
    (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [FinitePadicExtension F 3]
    (hμ : ¬ ∃ ζ : F, IsPrimitiveRoot ζ 3) :
    (abelianExtensionSet F 3).ncard = (3 ^ (Module.finrank ℚ_[3] F + 1) - 1) / 2 := by
  have : CharZero F := FinitePadicExtension.charZero F 3
  have hμcard : Nat.card (rootsOfUnity 3 F) = 1 :=
    card_rootsOfUnity_three_of_not_exists_isPrimitiveRoot F hμ
  have hval : natCastValuation F 3 (by norm_num) = absoluteRamificationIndex F 3 :=
    (absoluteRamificationIndex_eq_natCastValuation F 3).symm
  rw [abelianExtensionCount_three_general, hμcard, mul_one, hval,
    natCard_residueField_pow_absoluteRamificationIndex_eq F 3, pow_succ']

/-- Residue-field form of `abelianExtensionCount_three_of_padicThree_of_not_exists_isPrimitiveRoot`:
`(3 * q ^ e - 1) / 2` where `q = Nat.card 𝓀[F]` and `e = absoluteRamificationIndex F 3`. -/
theorem abelianExtensionCount_three_of_padicThree_of_not_exists_isPrimitiveRoot_qe
    (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [FinitePadicExtension F 3]
    (hμ : ¬ ∃ ζ : F, IsPrimitiveRoot ζ 3) :
    (abelianExtensionSet F 3).ncard =
      (3 * Nat.card 𝓀[F] ^ absoluteRamificationIndex F 3 - 1) / 2 := by
  rw [abelianExtensionCount_three_of_padicThree_of_not_exists_isPrimitiveRoot F hμ,
    natCard_residueField_pow_absoluteRamificationIndex_eq F 3, pow_succ']

/-- When `F` is a finite extension of `ℚ_[3]` containing a primitive `3`-rd root of unity, the
number of abelian Galois extensions of degree `3` is `(3 ^ ([F : ℚ_[3]] + 2) - 1) / 2`. -/
theorem abelianExtensionCount_three_of_padicThree_of_exists_isPrimitiveRoot
    (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [FinitePadicExtension F 3]
    (hμ : ∃ ζ : F, IsPrimitiveRoot ζ 3) :
    (abelianExtensionSet F 3).ncard = (3 ^ (Module.finrank ℚ_[3] F + 2) - 1) / 2 := by
  have : CharZero F := FinitePadicExtension.charZero F 3
  have hμcard : Nat.card (rootsOfUnity 3 F) = 3 :=
    card_rootsOfUnity_three_of_exists_isPrimitiveRoot F hμ
  have hval : natCastValuation F 3 (by norm_num) = absoluteRamificationIndex F 3 :=
    (absoluteRamificationIndex_eq_natCastValuation F 3).symm
  rw [abelianExtensionCount_three_general, hμcard, hval,
    natCard_residueField_pow_absoluteRamificationIndex_eq F 3]
  have hpow : 3 * 3 * 3 ^ Module.finrank ℚ_[3] F = 3 ^ (Module.finrank ℚ_[3] F + 2) := by
    ring
  rw [hpow]

/-- Residue-field form of `abelianExtensionCount_three_of_padicThree_of_exists_isPrimitiveRoot`:
`(9 * q ^ e - 1) / 2` where `q = Nat.card 𝓀[F]` and `e = absoluteRamificationIndex F 3`. -/
theorem abelianExtensionCount_three_of_padicThree_of_exists_isPrimitiveRoot_qe
    (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [FinitePadicExtension F 3]
    (hμ : ∃ ζ : F, IsPrimitiveRoot ζ 3) :
    (abelianExtensionSet F 3).ncard =
      (9 * Nat.card 𝓀[F] ^ absoluteRamificationIndex F 3 - 1) / 2 := by
  rw [abelianExtensionCount_three_of_padicThree_of_exists_isPrimitiveRoot F hμ,
    natCard_residueField_pow_absoluteRamificationIndex_eq F 3]
  have hpow : 3 ^ (Module.finrank ℚ_[3] F + 2) = 9 * 3 ^ Module.finrank ℚ_[3] F := by ring
  rw [hpow]

end DegreeThreeCount

/-! ### 4. Degree 4 abelian extension counts for `p = 2` -/

section DegreeFourCount

private lemma card_hom_quartic_to_zmodTwo (F : Type*) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] [FinitePadicExtension F 2] :
    Nat.card ((Fˣ ⧸ (powMonoidHom 4 : Fˣ →* Fˣ).range) →* Multiplicative (ZMod 2)) =
      4 * Nat.card 𝓀[F] ^ absoluteRamificationIndex F 2 := by
  have : CharZero F := FinitePadicExtension.charZero F 2
  have h2F : ((2 : ℕ) : F) ≠ 0 := by norm_num
  have : (powMonoidHom 2 : Fˣ →* Fˣ).range.FiniteIndex :=
    TauCeti.finiteIndex_range_powMonoidHom h2F
  let Q₂ := Fˣ ⧸ (powMonoidHom 2 : Fˣ →* Fˣ).range
  let Q₄ := Fˣ ⧸ (powMonoidHom 4 : Fˣ →* Fˣ).range
  have : Finite Q₂ := Subgroup.finite_quotient_of_finiteIndex
  have hpow42 : (powMonoidHom 4 : Fˣ →* Fˣ).range ≤ (powMonoidHom 2 : Fˣ →* Fˣ).range := by
    rintro _ ⟨x, rfl⟩
    exact ⟨x ^ 2, by simp only [powMonoidHom_apply, ← pow_mul]⟩
  let π : Q₄ →* Q₂ := QuotientGroup.map _ _ (MonoidHom.id Fˣ) (by simpa using hpow42)
  let e : (Q₄ →* Multiplicative (ZMod 2)) ≃ (Q₂ →* Multiplicative (ZMod 2)) :=
    { toFun := fun φ ↦ QuotientGroup.lift _ (φ.comp (QuotientGroup.mk' _)) fun x hx ↦ by
        obtain ⟨y, rfl⟩ := hx
        simp only [MonoidHom.mem_ker, MonoidHom.comp_apply, powMonoidHom_apply, map_pow]
        exact m2_sq_eq_one _
      invFun := fun ψ ↦ ψ.comp π
      left_inv := fun φ ↦ by ext x; rfl
      right_inv := fun ψ ↦ by ext x; rfl }
  rw [Nat.card_congr e,
    natCard_monoidHom_zmod_eq_card Q₂ (by decide) (quotient_pow_eq_one 2),
    TauCeti.card_squareClasses_dyadic]

private lemma abelianExtensionCount_four_general (F : Type*) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] [FinitePadicExtension F 2] :
    6 * (abelianExtensionSet F 4).ncard =
      3 * (4 * Nat.card (rootsOfUnity 4 F) *
          Nat.card 𝓀[F] ^ (2 * absoluteRamificationIndex F 2) -
          4 * Nat.card 𝓀[F] ^ absoluteRamificationIndex F 2) +
        (4 * Nat.card 𝓀[F] ^ absoluteRamificationIndex F 2 - 1) *
          (4 * Nat.card 𝓀[F] ^ absoluteRamificationIndex F 2 - 2) := by
  have : CharZero F := FinitePadicExtension.charZero F 2
  have h4F : ((4 : ℕ) : F) ≠ 0 := by norm_num
  have : (powMonoidHom 4 : Fˣ →* Fˣ).range.FiniteIndex :=
    TauCeti.finiteIndex_range_powMonoidHom h4F
  let Q := Fˣ ⧸ (powMonoidHom 4 : Fˣ →* Fˣ).range
  have : Finite Q := Subgroup.finite_quotient_of_finiteIndex
  have hval4 : natCastValuation F 4 h4F = 2 * absoluteRamificationIndex F 2 := by
    have h2F : ((2 : ℕ) : F) ≠ 0 := by norm_num
    rw [show natCastValuation F 4 h4F = natCastValuation F (2 * 2) (by norm_num) from rfl,
      natCastValuation_mul F h2F h2F, ← absoluteRamificationIndex_eq_natCastValuation F 2]
    ring
  have hQ_card : Nat.card Q =
      4 * Nat.card (rootsOfUnity 4 F) * Nat.card 𝓀[F] ^ (2 * absoluteRamificationIndex F 2) := by
    rw [TauCeti.card_powerClasses h4F, hval4]
  rw [abelianExtensionSet_ncard_eq_subgroups_index F (by decide),
    ncard_subgroups_index_four_formula Q (quotient_pow_eq_one 4),
    hQ_card, card_hom_quartic_to_zmodTwo]

/-- For a finite extension `F / ℚ_[2]` with no primitive `4`-th root of unity,
`3 * |Ab(4)| + 12 * q^e = 20 * q^(2e) + 1`, where `q = Nat.card 𝓀[F]` and
`e = absoluteRamificationIndex F 2`. -/
theorem abelianExtensionCount_four_mul_of_not_exists_isPrimitiveRoot
    (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [FinitePadicExtension F 2]
    (hμ : ¬ ∃ ζ : F, IsPrimitiveRoot ζ 4) :
    3 * (abelianExtensionSet F 4).ncard + 12 * Nat.card 𝓀[F] ^ absoluteRamificationIndex F 2 =
      20 * Nat.card 𝓀[F] ^ (2 * absoluteRamificationIndex F 2) + 1 := by
  have : CharZero F := FinitePadicExtension.charZero F 2
  have hμcard : Nat.card (rootsOfUnity 4 F) = 2 :=
    card_rootsOfUnity_four_of_not_exists_isPrimitiveRoot F hμ
  set e := absoluteRamificationIndex F 2
  set q := Nat.card 𝓀[F]
  have hq2 : 2 ≤ q := Finite.one_lt_card
  have he1 : 1 ≤ e := absoluteRamificationIndex_pos F 2
  have hqe2 : 2 ≤ q ^ e := by
    calc 2 ≤ q := hq2
      _ = q ^ 1 := (pow_one q).symm
      _ ≤ q ^ e := Nat.pow_le_pow_right Nat.card_pos he1
  have hq2e_sq : q ^ (2 * e) = (q ^ e) ^ 2 := by rw [← pow_mul, mul_comm]
  have hgen := abelianExtensionCount_four_general F
  rw [hμcard] at hgen
  change 6 * (abelianExtensionSet F 4).ncard =
    3 * (4 * 2 * q ^ (2 * e) - 4 * q ^ e) + (4 * q ^ e - 1) * (4 * q ^ e - 2) at hgen
  have hlin : 6 * (abelianExtensionSet F 4).ncard + 24 * q ^ e = 40 * q ^ (2 * e) + 2 := by
    rw [hq2e_sq] at hgen ⊢
    set x := q ^ e
    have hx : 2 ≤ x := hqe2
    have hx_le : 4 * x ≤ 8 * x ^ 2 := by nlinarith
    have h1 : (4 * x - 1) * (4 * x - 2) = 16 * x ^ 2 + 2 - 12 * x := by
      zify [show 1 ≤ 4 * x by omega, show 2 ≤ 4 * x by omega,
        show 12 * x ≤ 16 * x ^ 2 + 2 by nlinarith]
      ring
    rw [h1] at hgen
    zify [hx_le, show 12 * x ≤ 16 * x ^ 2 + 2 by nlinarith] at hgen ⊢
    linarith
  omega

/-- For a finite extension `F / ℚ_[2]` with no primitive `4`-th root of unity,
`|Ab(4)| = (20 * q^(2e) + 1) / 3 - 4 * q^e`, where `q = Nat.card 𝓀[F]` and
`e = absoluteRamificationIndex F 2`. -/
theorem abelianExtensionCount_four_of_not_exists_isPrimitiveRoot
    (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [FinitePadicExtension F 2]
    (hμ : ¬ ∃ ζ : F, IsPrimitiveRoot ζ 4) :
    (abelianExtensionSet F 4).ncard =
      (20 * Nat.card 𝓀[F] ^ (2 * absoluteRamificationIndex F 2) + 1) / 3 -
        4 * Nat.card 𝓀[F] ^ absoluteRamificationIndex F 2 := by
  have hmul := abelianExtensionCount_four_mul_of_not_exists_isPrimitiveRoot F hμ
  have hdiv : (abelianExtensionSet F 4).ncard +
      4 * Nat.card 𝓀[F] ^ absoluteRamificationIndex F 2 =
      (20 * Nat.card 𝓀[F] ^ (2 * absoluteRamificationIndex F 2) + 1) / 3 := by
    apply Nat.eq_div_of_mul_eq_right (by norm_num)
    omega
  omega

/-- For a finite extension `F / ℚ_[2]` containing a primitive `4`-th root of unity,
`3 * |Ab(4)| + 12 * q^e = 32 * q^(2e) + 1`, where `q = Nat.card 𝓀[F]` and
`e = absoluteRamificationIndex F 2`. -/
theorem abelianExtensionCount_four_mul_of_exists_isPrimitiveRoot
    (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [FinitePadicExtension F 2]
    (hμ : ∃ ζ : F, IsPrimitiveRoot ζ 4) :
    3 * (abelianExtensionSet F 4).ncard + 12 * Nat.card 𝓀[F] ^ absoluteRamificationIndex F 2 =
      32 * Nat.card 𝓀[F] ^ (2 * absoluteRamificationIndex F 2) + 1 := by
  have : CharZero F := FinitePadicExtension.charZero F 2
  have hμcard : Nat.card (rootsOfUnity 4 F) = 4 :=
    card_rootsOfUnity_four_of_exists_isPrimitiveRoot F hμ
  set e := absoluteRamificationIndex F 2
  set q := Nat.card 𝓀[F]
  have hq2 : 2 ≤ q := Finite.one_lt_card
  have he1 : 1 ≤ e := absoluteRamificationIndex_pos F 2
  have hqe2 : 2 ≤ q ^ e := by
    calc 2 ≤ q := hq2
      _ = q ^ 1 := (pow_one q).symm
      _ ≤ q ^ e := Nat.pow_le_pow_right Nat.card_pos he1
  have hq2e_sq : q ^ (2 * e) = (q ^ e) ^ 2 := by rw [← pow_mul, mul_comm]
  have hgen := abelianExtensionCount_four_general F
  rw [hμcard] at hgen
  change 6 * (abelianExtensionSet F 4).ncard =
    3 * (4 * 4 * q ^ (2 * e) - 4 * q ^ e) + (4 * q ^ e - 1) * (4 * q ^ e - 2) at hgen
  have hlin : 6 * (abelianExtensionSet F 4).ncard + 24 * q ^ e = 64 * q ^ (2 * e) + 2 := by
    rw [hq2e_sq] at hgen ⊢
    set x := q ^ e
    have hx : 2 ≤ x := hqe2
    have hx_le : 4 * x ≤ 16 * x ^ 2 := by nlinarith
    have h1 : (4 * x - 1) * (4 * x - 2) = 16 * x ^ 2 + 2 - 12 * x := by
      zify [show 1 ≤ 4 * x by omega, show 2 ≤ 4 * x by omega,
        show 12 * x ≤ 16 * x ^ 2 + 2 by nlinarith]
      ring
    rw [h1] at hgen
    zify [hx_le, show 12 * x ≤ 16 * x ^ 2 + 2 by nlinarith] at hgen ⊢
    linarith
  omega

/-- For a finite extension `F / ℚ_[2]` containing a primitive `4`-th root of unity,
`|Ab(4)| = (32 * q^(2e) + 1) / 3 - 4 * q^e`, where `q = Nat.card 𝓀[F]` and
`e = absoluteRamificationIndex F 2`. -/
theorem abelianExtensionCount_four_of_exists_isPrimitiveRoot
    (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [FinitePadicExtension F 2]
    (hμ : ∃ ζ : F, IsPrimitiveRoot ζ 4) :
    (abelianExtensionSet F 4).ncard =
      (32 * Nat.card 𝓀[F] ^ (2 * absoluteRamificationIndex F 2) + 1) / 3 -
        4 * Nat.card 𝓀[F] ^ absoluteRamificationIndex F 2 := by
  have hmul := abelianExtensionCount_four_mul_of_exists_isPrimitiveRoot F hμ
  have hdiv : (abelianExtensionSet F 4).ncard +
      4 * Nat.card 𝓀[F] ^ absoluteRamificationIndex F 2 =
      (32 * Nat.card 𝓀[F] ^ (2 * absoluteRamificationIndex F 2) + 1) / 3 := by
    apply Nat.eq_div_of_mul_eq_right (by norm_num)
    omega
  omega

end DegreeFourCount

end Papers.arxiv_2207_06575

end
