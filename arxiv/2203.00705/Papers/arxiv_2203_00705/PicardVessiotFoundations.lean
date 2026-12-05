module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andy R. Magid, "The Complete Picard Vessiot
   Closure", arXiv:2203.00705 (arXiv:2203.00705v1), https://arxiv.org/abs/2203.00705. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.FieldTheory.DifferentialGalois.Liouvillian

import PaperLib.NumberTheory.LanglandsTrace.DeligneBound.PicardVessiotGalois
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Picard--Vessiot Foundations

Foundational differential-field and scalar/matrix Picard--Vessiot infrastructure for the complete
Picard--Vessiot closure of a characteristic-zero differential field with algebraically closed
constant field, formalized in Lean with standard axioms.

## Main declarations

- `Papers.«arxiv-2203.00705».IsDiffExtension`,
  `Papers.«arxiv-2203.00705».hasNoNewConstants_of_tower`,
  `Papers.«arxiv-2203.00705».constantSubfieldRingEquiv`,
  `Papers.«arxiv-2203.00705».isAlgClosed_constantSubfield_of_hasNoNewConstants`: differential
  field extensions, tower descent and transitivity of the no-new-constants condition, and transfer
  of algebraic closure of constant subfields.
- `Papers.«arxiv-2203.00705».diffAdjoin`, `Papers.«arxiv-2203.00705».diffFixedField`,
  `Papers.«arxiv-2203.00705».isDifferentialIntermediateField_sup`,
  `Papers.«arxiv-2203.00705».isDifferentialIntermediateField_sSup`: lattice closure of
  differential intermediate fields, generated differential subfields $F\langle S \rangle$, and
  differential Galois fixed fields $E^H$.
- `Papers.«arxiv-2203.00705».monicLinearDiffOp`, `Papers.«arxiv-2203.00705».solutionSpace`,
  `Papers.«arxiv-2203.00705».HasFullSolutionSet`,
  `Papers.«arxiv-2203.00705».IsPicardVessiotExtFor`,
  `Papers.«arxiv-2203.00705».IsPicardVessiotExt`: monic homogeneous scalar linear differential
  operators, solution spaces, and scalar Picard--Vessiot extensions.
- `Papers.«arxiv-2203.00705».isPicardVessiotExtFor_iff_companion`,
  `Papers.«arxiv-2203.00705».pv_diffFixedField_top_eq_bot_of_matrix`,
  `Papers.«arxiv-2203.00705».pv_diffFixedField_top_eq_bot`,
  `Papers.«arxiv-2203.00705».isPicardVessiotExt_iff_exists_matrix`: companion-matrix equivalence,
  the Picard--Vessiot Galois fixed-field theorem $E^{G(E/F)} = F$, and equivalence between scalar
  and matrix Picard--Vessiot extensions.
- `Papers.«arxiv-2203.00705».exists_isPicardVessiotExtFor`,
  `Papers.«arxiv-2203.00705».exists_diffAlgEquiv_of_isPicardVessiotExtFor`,
  `Papers.«arxiv-2203.00705».exists_ringEquiv_of_isPicardVessiotExtFor`,
  `Papers.«arxiv-2203.00705».IsPicardVessiotExt.fg`,
  `Papers.«arxiv-2203.00705».diffEmbedding_fieldRange_eq_of_isPicardVessiotExt`: existence,
  uniqueness, finite field generation, and normality of scalar Picard--Vessiot extensions.

## Source correspondence

Corresponds to Andy R. Magid, *The Complete Picard Vessiot Closure* (`arXiv:2203.00705v1`):
- Section 1 (Introduction, lines 63--126): standing differential-field conventions, differential
  automorphism groups $G(E/F)$, generated differential subfields $F\langle S \rangle$, fixed
  fields $E^H$, and basic properties of scalar Picard--Vessiot extensions.

## Formalization notes

None.
-/

@[expose] public section

open scoped Matrix Polynomial IntermediateField

namespace Papers.arxiv_2203_00705

/-! ### Section 1: Differential extensions, generated differential subfields, and fixed fields -/

section DiffExtensions

/-- Predicate asserting that `(E, D_E)` is a differential field extension of `(F, D_F)`, i.e.,
`D_E` extends `D_F` along `algebraMap F E`. -/
def IsDiffExtension {F E : Type*} [Field F] [Field E] [Algebra F E]
    (D_F : Derivation ℤ F F) (D_E : Derivation ℤ E E) : Prop :=
  ∀ f : F, D_E (algebraMap F E f) = algebraMap F E (D_F f)

/-- Definitional unfolding of `IsDiffExtension`. -/
theorem isDiffExtension_def {F E : Type*} [Field F] [Field E] [Algebra F E]
    (D_F : Derivation ℤ F F) (D_E : Derivation ℤ E E) :
    IsDiffExtension D_F D_E = ∀ f : F, D_E (algebraMap F E f) = algebraMap F E (D_F f) := rfl

/-- Characterization of `IsDiffExtension` via compatibility with `algebraMap F E`. -/
@[simp, grind =]
theorem isDiffExtension_iff {F E : Type*} [Field F] [Field E] [Algebra F E]
    {D_F : Derivation ℤ F F} {D_E : Derivation ℤ E E} :
    IsDiffExtension D_F D_E ↔ ∀ f : F, D_E (algebraMap F E f) = algebraMap F E (D_F f) := Iff.rfl

/-- Every differential field `(F, D_F)` is a differential extension of itself. -/
theorem IsDiffExtension.refl {F : Type*} [Field F] (D_F : Derivation ℤ F F) :
    IsDiffExtension D_F D_F := fun _ => rfl

/-- Transitivity of differential field extensions across a scalar tower `F → M → E`. -/
theorem IsDiffExtension.trans {F M E : Type*} [Field F] [Field M] [Field E]
    [Algebra F M] [Algebra M E] [Algebra F E] [IsScalarTower F M E]
    {D_F : Derivation ℤ F F} {D_M : Derivation ℤ M M} {D_E : Derivation ℤ E E}
    (hFM : IsDiffExtension D_F D_M) (hME : IsDiffExtension D_M D_E) :
    IsDiffExtension D_F D_E := fun f => by
  rw [IsScalarTower.algebraMap_apply F M E f, hME, hFM,
    ← IsScalarTower.algebraMap_apply F M E (D_F f)]

/-- Restricting `D_E` to a differential intermediate field `M : IntermediateField F E` yields a
differential extension of `(F, D_F)`. -/
theorem isDiffExtension_restrictDerivation_left {F E : Type*} [Field F] [Field E] [Algebra F E]
    {D_F : Derivation ℤ F F} {D_E : Derivation ℤ E E} (h_ext : IsDiffExtension D_F D_E)
    {M : IntermediateField F E} (hM : M.IsDifferentialIntermediateField D_E) :
    IsDiffExtension D_F hM.restrictDerivation := fun f =>
  Subtype.ext (h_ext f)

/-- Every differential intermediate field `M : IntermediateField F E` makes `(E, D_E)` a
differential extension of `(M, hM.restrictDerivation)`. -/
theorem isDiffExtension_restrictDerivation_right {F E : Type*} [Field F] [Field E] [Algebra F E]
    {D_E : Derivation ℤ E E} {M : IntermediateField F E}
    (hM : M.IsDifferentialIntermediateField D_E) :
    IsDiffExtension hM.restrictDerivation D_E := fun _ => rfl

/-- If `M ≤ N` are differential intermediate fields of `(E, D_E)`, then `(N, hN.restrictDerivation)`
is a differential extension of `(M, hM.restrictDerivation)` via `IntermediateField.inclusion`. -/
theorem isDiffExtension_restrictDerivation_of_le {F E : Type*} [Field F] [Field E] [Algebra F E]
    {D_E : Derivation ℤ E E} {M N : IntermediateField F E} (hMN : M ≤ N)
    (hM : M.IsDifferentialIntermediateField D_E) (hN : N.IsDifferentialIntermediateField D_E) :
    let _ : Algebra M N := (IntermediateField.inclusion hMN).toRingHom.toAlgebra
    IsDiffExtension hM.restrictDerivation hN.restrictDerivation := by
  let _ : Algebra M N := (IntermediateField.inclusion hMN).toRingHom.toAlgebra
  exact fun _ => Subtype.ext rfl

/-- Reflexivity of `Derivation.HasNoNewConstants` on a differential field. -/
theorem hasNoNewConstants_refl {F : Type*} [Field F] (D_F : Derivation ℤ F F) :
    Derivation.HasNoNewConstants D_F D_F := fun c hc =>
  ⟨c, Derivation.mem_constantSubfield_iff.mpr (Derivation.mem_constantSubring_iff.mp hc), rfl⟩

/-- Transitivity of `Derivation.HasNoNewConstants` across a scalar tower `F → M → E`. -/
theorem hasNoNewConstants_trans {F M E : Type*} [Field F] [Field M] [Field E]
    [Algebra F M] [Algebra M E] [Algebra F E] [IsScalarTower F M E]
    {D_F : Derivation ℤ F F} {D_M : Derivation ℤ M M} {D_E : Derivation ℤ E E}
    (hFM : Derivation.HasNoNewConstants D_F D_M) (hME : Derivation.HasNoNewConstants D_M D_E) :
    Derivation.HasNoNewConstants D_F D_E := fun c hc => by
  obtain ⟨c₁, hc₁, rfl⟩ := hME c hc
  obtain ⟨c₀, hc₀, rfl⟩ :=
    hFM c₁ (Derivation.mem_constantSubring_iff.mpr (Derivation.mem_constantSubfield_iff.mp hc₁))
  exact ⟨c₀, hc₀, IsScalarTower.algebraMap_apply F M E c₀⟩

/-- Tower descent for `Derivation.HasNoNewConstants`: if `F → M → E` are differential field
extensions and `(E, D_E)` has no new constants over `(F, D_F)`, then both `M / F` and `E / M`
have no new constants. -/
theorem hasNoNewConstants_of_tower {F M E : Type*} [Field F] [Field M] [Field E]
    [Algebra F M] [Algebra M E] [Algebra F E] [IsScalarTower F M E]
    {D_F : Derivation ℤ F F} {D_M : Derivation ℤ M M} {D_E : Derivation ℤ E E}
    (hFM : IsDiffExtension D_F D_M) (hME : IsDiffExtension D_M D_E)
    (h_nnc : Derivation.HasNoNewConstants D_F D_E) :
    Derivation.HasNoNewConstants D_F D_M ∧ Derivation.HasNoNewConstants D_M D_E := by
  refine ⟨fun c hc => ?_, fun c hc => ?_⟩
  · have hcE : algebraMap M E c ∈ D_E.constantSubring := by
      rw [Derivation.mem_constantSubring_iff, hME, Derivation.mem_constantSubring_iff.mp hc,
        map_zero]
    obtain ⟨c₀, hc₀, hc₀_eq⟩ := h_nnc _ hcE
    rw [IsScalarTower.algebraMap_apply F M E c₀] at hc₀_eq
    exact ⟨c₀, hc₀, (algebraMap M E).injective hc₀_eq⟩
  · obtain ⟨c₀, hc₀, rfl⟩ := h_nnc c hc
    refine ⟨algebraMap F M c₀, ?_, (IsScalarTower.algebraMap_apply F M E c₀).symm⟩
    rw [Derivation.mem_constantSubfield_iff, hFM, Derivation.mem_constantSubfield_iff.mp hc₀,
      map_zero]

/-- Canonical ring isomorphism between the constant subfields `D_F.constantSubfield` and
`D_E.constantSubfield` of a no-new-constants differential field extension. -/
noncomputable def constantSubfieldRingEquiv {F E : Type*} [Field F] [Field E] [Algebra F E]
    {D_F : Derivation ℤ F F} {D_E : Derivation ℤ E E}
    (h_ext : IsDiffExtension D_F D_E) (h_nnc : Derivation.HasNoNewConstants D_F D_E) :
    D_F.constantSubfield ≃+* D_E.constantSubfield :=
  RingEquiv.ofBijective
    (((algebraMap F E).comp D_F.constantSubfield.subtype).codRestrict D_E.constantSubfield
      fun c => by
        rw [Derivation.mem_constantSubfield_iff, RingHom.comp_apply, Subfield.coe_subtype, h_ext,
          Derivation.mem_constantSubfield_iff.mp c.2, map_zero])
    ⟨fun _ _ hab => Subtype.ext ((algebraMap F E).injective (congrArg Subtype.val hab)),
     fun y => by
       obtain ⟨c₀, hc₀, hc₀_eq⟩ := h_nnc y.1
         (Derivation.mem_constantSubring_iff.mpr (Derivation.mem_constantSubfield_iff.mp y.2))
       exact ⟨⟨c₀, hc₀⟩, Subtype.ext hc₀_eq⟩⟩

/-- Evaluating `constantSubfieldRingEquiv` coerces to `algebraMap F E`. -/
@[simp, grind =]
theorem coe_constantSubfieldRingEquiv_apply {F E : Type*} [Field F] [Field E] [Algebra F E]
    {D_F : Derivation ℤ F F} {D_E : Derivation ℤ E E}
    (h_ext : IsDiffExtension D_F D_E) (h_nnc : Derivation.HasNoNewConstants D_F D_E)
    (c : D_F.constantSubfield) :
    (constantSubfieldRingEquiv h_ext h_nnc c : E) = algebraMap F E c := rfl

/-- If `(E, D_E)` is a differential extension of `(F, D_F)` with no new constants and
`D_F.constantSubfield` is algebraically closed, then `D_E.constantSubfield` is algebraically
closed. -/
theorem isAlgClosed_constantSubfield_of_hasNoNewConstants {F E : Type*} [Field F] [Field E]
    [Algebra F E] {D_F : Derivation ℤ F F} [IsAlgClosed D_F.constantSubfield]
    {D_E : Derivation ℤ E E} (h_ext : IsDiffExtension D_F D_E)
    (h_nnc : Derivation.HasNoNewConstants D_F D_E) :
    IsAlgClosed D_E.constantSubfield := by
  let e := constantSubfieldRingEquiv h_ext h_nnc
  exact ⟨fun p => by
    simpa [Polynomial.map_map] using
      IsAlgClosed.splits_domain (f := e.toRingHom) (p.map e.symm.toRingHom)⟩

end DiffExtensions

section DiffIntermediateFieldLattice

private lemma deriv_inv_mem_of_mem {F E : Type*} [Field F] [Field E] [Algebra F E]
    (D_E : Derivation ℤ E E) {L : IntermediateField F E} {x : E}
    (hx : x ∈ L) (hDx : D_E x ∈ L) : D_E x⁻¹ ∈ L := by
  by_cases hx0 : x = 0
  · rw [hx0, inv_zero, map_zero]
    exact L.zero_mem
  · have hmul : D_E (x * x⁻¹) = 0 := by rw [mul_inv_cancel₀ hx0, D_E.map_one_eq_zero]
    rw [D_E.leibniz, smul_eq_mul, smul_eq_mul] at hmul
    have hinv : D_E x⁻¹ = -(x⁻¹ * (x⁻¹ * D_E x)) := by
      have h1 : x * D_E x⁻¹ = -(x⁻¹ * D_E x) := eq_neg_of_add_eq_zero_left hmul
      calc D_E x⁻¹ = x⁻¹ * (x * D_E x⁻¹) := by rw [← mul_assoc, inv_mul_cancel₀ hx0, one_mul]
        _ = -(x⁻¹ * (x⁻¹ * D_E x)) := by rw [h1, mul_neg]
    rw [hinv]
    exact L.neg_mem (L.mul_mem (L.inv_mem hx) (L.mul_mem (L.inv_mem hx) hDx))

/-- Sub-intermediate-field of elements of `L` whose derivative also lies in `L`, provided `L`
contains the derivatives of images of `F`. -/
private def diffCoreIntermediateField {F E : Type*} [Field F] [Field E] [Algebra F E]
    (D_E : Derivation ℤ E E) (L : IntermediateField F E)
    (hF : ∀ f : F, D_E (algebraMap F E f) ∈ L) : IntermediateField F E where
  carrier := {x : E | x ∈ L ∧ D_E x ∈ L}
  zero_mem' := ⟨L.zero_mem, by rw [map_zero]; exact L.zero_mem⟩
  one_mem' := ⟨L.one_mem, by rw [D_E.map_one_eq_zero]; exact L.zero_mem⟩
  add_mem' {a b} ha hb := ⟨L.add_mem ha.1 hb.1, by rw [map_add]; exact L.add_mem ha.2 hb.2⟩
  mul_mem' {a b} ha hb := ⟨L.mul_mem ha.1 hb.1, by
    rw [D_E.leibniz, smul_eq_mul, smul_eq_mul]
    exact L.add_mem (L.mul_mem ha.1 hb.2) (L.mul_mem hb.1 ha.2)⟩
  inv_mem' {a} ha := ⟨L.inv_mem ha.1, deriv_inv_mem_of_mem D_E ha.1 ha.2⟩
  algebraMap_mem' f := ⟨L.algebraMap_mem f, hF f⟩

/-- The supremum `M ⊔ N` of two differential intermediate fields is a differential intermediate
field. -/
theorem isDifferentialIntermediateField_sup {F E : Type*} [Field F] [Field E] [Algebra F E]
    {D_E : Derivation ℤ E E} {M N : IntermediateField F E}
    (hM : M.IsDifferentialIntermediateField D_E) (hN : N.IsDifferentialIntermediateField D_E) :
    (M ⊔ N).IsDifferentialIntermediateField D_E := by
  have hL : M ≤ M ⊔ N := le_sup_left
  have hR : N ≤ M ⊔ N := le_sup_right
  have hF : ∀ f : F, D_E (algebraMap F E f) ∈ M ⊔ N := fun f =>
    hL (hM (M.algebraMap_mem f))
  have hle : M ⊔ N ≤ diffCoreIntermediateField D_E (M ⊔ N) hF :=
    sup_le (fun x hx => ⟨hL hx, hL (hM hx)⟩) (fun x hx => ⟨hR hx, hR (hN hx)⟩)
  exact fun _ hx => (hle hx).2

/-- The infimum `M ⊓ N` of two differential intermediate fields is a differential intermediate
field. -/
theorem isDifferentialIntermediateField_inf {F E : Type*} [Field F] [Field E] [Algebra F E]
    {D_E : Derivation ℤ E E} {M N : IntermediateField F E}
    (hM : M.IsDifferentialIntermediateField D_E) (hN : N.IsDifferentialIntermediateField D_E) :
    (M ⊓ N).IsDifferentialIntermediateField D_E :=
  fun _ hx => ⟨hM hx.1, hN hx.2⟩

/-- In a differential extension `(E, D_E)` of `(F, D_F)`, the supremum `sSup 𝒮` of any set of
differential intermediate fields is a differential intermediate field. -/
theorem isDifferentialIntermediateField_sSup {F E : Type*} [Field F] [Field E] [Algebra F E]
    {D_F : Derivation ℤ F F} {D_E : Derivation ℤ E E} (h_ext : IsDiffExtension D_F D_E)
    {𝒮 : Set (IntermediateField F E)}
    (h𝒮 : ∀ M ∈ 𝒮, M.IsDifferentialIntermediateField D_E) :
    (sSup 𝒮).IsDifferentialIntermediateField D_E := by
  have hF : ∀ f : F, D_E (algebraMap F E f) ∈ sSup 𝒮 := fun f => by
    rw [h_ext]; exact (sSup 𝒮).algebraMap_mem (D_F f)
  have hle : sSup 𝒮 ≤ diffCoreIntermediateField D_E (sSup 𝒮) hF :=
    sSup_le fun M hM _ hx => ⟨le_sSup hM hx, le_sSup hM (h𝒮 M hM hx)⟩
  exact fun _ hx => (hle hx).2

/-- In a differential extension `(E, D_E)` of `(F, D_F)`, any indexed supremum `⨆ i, M i` of
differential intermediate fields is a differential intermediate field. -/
theorem isDifferentialIntermediateField_iSup {F E : Type*} {ι : Sort*} [Field F] [Field E]
    [Algebra F E] {D_F : Derivation ℤ F F} {D_E : Derivation ℤ E E}
    (h_ext : IsDiffExtension D_F D_E) {M : ι → IntermediateField F E}
    (hM : ∀ i, (M i).IsDifferentialIntermediateField D_E) :
    (⨆ i, M i).IsDifferentialIntermediateField D_E := by
  rw [iSup]
  refine isDifferentialIntermediateField_sSup h_ext ?_
  rintro _ ⟨i, rfl⟩
  exact hM i

/-- In a differential extension `(E, D_E)` of `(F, D_F)`, any `Finset.sup` of differential
intermediate fields is a differential intermediate field. -/
theorem isDifferentialIntermediateField_finset_sup {F E ι : Type*} [Field F] [Field E]
    [Algebra F E] {D_F : Derivation ℤ F F} {D_E : Derivation ℤ E E}
    (h_ext : IsDiffExtension D_F D_E) (s : Finset ι) (M : ι → IntermediateField F E)
    (hM : ∀ i ∈ s, (M i).IsDifferentialIntermediateField D_E) :
    (s.sup M).IsDifferentialIntermediateField D_E := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sup_empty]
    exact IntermediateField.isDifferentialIntermediateField_bot h_ext
  | insert a t _ ih =>
    rw [Finset.sup_insert]
    exact isDifferentialIntermediateField_sup (hM a (Finset.mem_insert_self a t))
      (ih fun i hi => hM i (Finset.mem_insert_of_mem hi))

/-- Image `M.map φ` of a differential intermediate field along a differential `F`-algebra
homomorphism `φ` is a differential intermediate field. -/
theorem isDifferentialIntermediateField_map {F E₁ E₂ : Type*} [Field F] [Field E₁] [Field E₂]
    [Algebra F E₁] [Algebra F E₂] {D₁ : Derivation ℤ E₁ E₁} {D₂ : Derivation ℤ E₂ E₂}
    {φ : E₁ →ₐ[F] E₂} (hφ : Derivation.IsDifferentialAlgHom D₁ D₂ φ)
    {M : IntermediateField F E₁} (hM : M.IsDifferentialIntermediateField D₁) :
    (M.map φ).IsDifferentialIntermediateField D₂ := by
  rintro _ ⟨x, hx, rfl⟩
  change D₂ (φ x) ∈ M.map φ
  rw [← hφ x]
  exact ⟨D₁ x, hM hx, rfl⟩

/-- Preimage `N.comap φ` of a differential intermediate field along a differential `F`-algebra
homomorphism `φ` is a differential intermediate field. -/
theorem isDifferentialIntermediateField_comap {F E₁ E₂ : Type*} [Field F] [Field E₁] [Field E₂]
    [Algebra F E₁] [Algebra F E₂] {D₁ : Derivation ℤ E₁ E₁} {D₂ : Derivation ℤ E₂ E₂}
    {φ : E₁ →ₐ[F] E₂} (hφ : Derivation.IsDifferentialAlgHom D₁ D₂ φ)
    {N : IntermediateField F E₂} (hN : N.IsDifferentialIntermediateField D₂) :
    (N.comap φ).IsDifferentialIntermediateField D₁ := fun x hx => by
  change φ (D₁ x) ∈ N
  rw [hφ x]
  exact hN hx

/-- The differential intermediate field $F\langle S \rangle$ generated over `F` by a subset
`S : Set E` under `D_E`, obtained by adjoining all iterated derivatives `D_E^[n] s` for `s ∈ S`. -/
def diffAdjoin (F : Type*) [Field F] {E : Type*} [Field E] [Algebra F E]
    (D_E : Derivation ℤ E E) (S : Set E) : IntermediateField F E :=
  IntermediateField.adjoin F {y : E | ∃ (n : ℕ) (s : E), s ∈ S ∧ (D_E : E → E)^[n] s = y}

/-- Definitional formula for `diffAdjoin F D_E S`. -/
theorem diffAdjoin_def (F : Type*) [Field F] {E : Type*} [Field E] [Algebra F E]
    (D_E : Derivation ℤ E E) (S : Set E) :
    diffAdjoin F D_E S =
      IntermediateField.adjoin F {y : E | ∃ (n : ℕ) (s : E), s ∈ S ∧ (D_E : E → E)^[n] s = y} :=
  rfl

/-- Every element of `S` lies in `diffAdjoin F D_E S`. -/
theorem subset_diffAdjoin {F E : Type*} [Field F] [Field E] [Algebra F E]
    (D_E : Derivation ℤ E E) (S : Set E) :
    S ⊆ (diffAdjoin F D_E S : Set E) := fun s hs =>
  IntermediateField.subset_adjoin F _ ⟨0, s, hs, rfl⟩

/-- Every iterated derivative `D_E^[n] s` of `s ∈ S` lies in `diffAdjoin F D_E S`. -/
theorem iterate_mem_diffAdjoin {F E : Type*} [Field F] [Field E] [Algebra F E]
    (D_E : Derivation ℤ E E) {S : Set E} {s : E} (hs : s ∈ S) (n : ℕ) :
    (D_E : E → E)^[n] s ∈ diffAdjoin F D_E S :=
  IntermediateField.subset_adjoin F _ ⟨n, s, hs, rfl⟩

/-- When `D_E` extends `D_F`, `diffAdjoin F D_E S` is a differential intermediate field. -/
theorem isDifferentialIntermediateField_diffAdjoin {F E : Type*} [Field F] [Field E] [Algebra F E]
    {D_F : Derivation ℤ F F} {D_E : Derivation ℤ E E} (h_ext : IsDiffExtension D_F D_E)
    (S : Set E) :
    (diffAdjoin F D_E S).IsDifferentialIntermediateField D_E := by
  have hF : ∀ f : F, D_E (algebraMap F E f) ∈ diffAdjoin F D_E S := fun f => by
    rw [h_ext]; exact (diffAdjoin F D_E S).algebraMap_mem (D_F f)
  have hle : IntermediateField.adjoin F
      {y : E | ∃ (n : ℕ) (s : E), s ∈ S ∧ (D_E : E → E)^[n] s = y} ≤
      diffCoreIntermediateField D_E (diffAdjoin F D_E S) hF := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨n, s, hs, rfl⟩
    refine ⟨iterate_mem_diffAdjoin D_E hs n, ?_⟩
    rw [← Function.iterate_succ_apply' (D_E : E → E) n s]
    exact iterate_mem_diffAdjoin D_E hs (n + 1)
  exact fun _ hx => (hle hx).2

/-- Galois connection property: for any differential intermediate field `M`, `diffAdjoin F D_E S`
is contained in `M` if and only if `S ⊆ M`. -/
theorem diffAdjoin_le_iff {F E : Type*} [Field F] [Field E] [Algebra F E]
    {D_E : Derivation ℤ E E} {S : Set E} {M : IntermediateField F E}
    (hM : M.IsDifferentialIntermediateField D_E) :
    diffAdjoin F D_E S ≤ M ↔ S ⊆ (M : Set E) := by
  refine ⟨fun h => (subset_diffAdjoin D_E S).trans h, fun hS => ?_⟩
  rw [diffAdjoin_def, IntermediateField.adjoin_le_iff]
  rintro _ ⟨n, s, hs, rfl⟩
  induction n with
  | zero => exact hS hs
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact hM ih

/-- Monotonicity of `diffAdjoin F D_E` with respect to set inclusion. -/
theorem diffAdjoin_mono {F E : Type*} [Field F] [Field E] [Algebra F E]
    (D_E : Derivation ℤ E E) {S T : Set E} (hST : S ⊆ T) :
    diffAdjoin F D_E S ≤ diffAdjoin F D_E T := by
  rw [diffAdjoin_def, IntermediateField.adjoin_le_iff]
  rintro _ ⟨n, s, hs, rfl⟩
  exact iterate_mem_diffAdjoin D_E (hST hs) n

/-- Adjoining the empty set yields the bottom intermediate field `⊥`. -/
@[simp]
theorem diffAdjoin_empty {F E : Type*} [Field F] [Field E] [Algebra F E]
    (D_E : Derivation ℤ E E) :
    diffAdjoin F D_E (∅ : Set E) = ⊥ := by
  rw [diffAdjoin_def, show {y : E | ∃ (n : ℕ) (s : E), s ∈ (∅ : Set E) ∧
    (D_E : E → E)^[n] s = y} = ∅ by ext; simp, IntermediateField.adjoin_empty]

/-- For a differential intermediate field `M`, `diffAdjoin F D_E M = M`. -/
theorem diffAdjoin_coe_eq_self {F E : Type*} [Field F] [Field E] [Algebra F E]
    {D_E : Derivation ℤ E E} {M : IntermediateField F E}
    (hM : M.IsDifferentialIntermediateField D_E) :
    diffAdjoin F D_E (M : Set E) = M :=
  le_antisymm ((diffAdjoin_le_iff hM).mpr Set.Subset.rfl) (subset_diffAdjoin D_E (M : Set E))

/-- For differential intermediate fields `M` and `N`, $F\langle M \cup N \rangle = M \sqcup N$. -/
theorem diffAdjoin_union_coe_eq_sup {F E : Type*} [Field F] [Field E] [Algebra F E]
    {D_E : Derivation ℤ E E} {M N : IntermediateField F E}
    (hM : M.IsDifferentialIntermediateField D_E) (hN : N.IsDifferentialIntermediateField D_E) :
    diffAdjoin F D_E ((M : Set E) ∪ (N : Set E)) = M ⊔ N := by
  have hL : (M : Set E) ⊆ ((M ⊔ N : IntermediateField F E) : Set E) :=
    (le_sup_left : M ≤ M ⊔ N)
  have hR : (N : Set E) ⊆ ((M ⊔ N : IntermediateField F E) : Set E) :=
    (le_sup_right : N ≤ M ⊔ N)
  refine le_antisymm ((diffAdjoin_le_iff (isDifferentialIntermediateField_sup hM hN)).mpr
    (Set.union_subset hL hR)) (sup_le ?_ ?_)
  · exact Set.Subset.trans Set.subset_union_left (subset_diffAdjoin D_E _)
  · exact Set.Subset.trans Set.subset_union_right (subset_diffAdjoin D_E _)

/-- Mapping `diffAdjoin F D₁ S` along a differential `F`-algebra homomorphism `φ` equals
`diffAdjoin F D₂ (φ '' S)`. -/
theorem map_diffAdjoin {F E₁ E₂ : Type*} [Field F] [Field E₁] [Field E₂]
    [Algebra F E₁] [Algebra F E₂] {D₁ : Derivation ℤ E₁ E₁} {D₂ : Derivation ℤ E₂ E₂}
    {φ : E₁ →ₐ[F] E₂} (hφ : Derivation.IsDifferentialAlgHom D₁ D₂ φ) (S : Set E₁) :
    (diffAdjoin F D₁ S).map φ = diffAdjoin F D₂ (φ '' S) := by
  have hiter : ∀ (n : ℕ) (x : E₁), φ ((D₁ : E₁ → E₁)^[n] x) = (D₂ : E₂ → E₂)^[n] (φ x) := by
    intro n x
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hφ, ih]
  rw [diffAdjoin_def, diffAdjoin_def, IntermediateField.adjoin_map]
  congr 1
  ext y
  constructor
  · rintro ⟨_, ⟨n, s, hs, rfl⟩, rfl⟩
    exact ⟨n, φ s, ⟨s, hs, rfl⟩, (hiter n s).symm⟩
  · rintro ⟨n, _, ⟨s, hs, rfl⟩, rfl⟩
    exact ⟨(D₁ : E₁ → E₁)^[n] s, ⟨n, s, hs, rfl⟩, hiter n s⟩

/-- The fixed intermediate field $E^H$ of a subgroup `H` of the differential Galois group
`Derivation.diffGal F D_E`. -/
def diffFixedField {F E : Type*} [Field F] [Field E] [Algebra F E]
    {D_E : Derivation ℤ E E} (H : Subgroup (Derivation.diffGal F D_E)) : IntermediateField F E where
  carrier := {x : E | ∀ σ ∈ H, (σ : E ≃ₐ[F] E) x = x}
  zero_mem' σ _ := map_zero (σ : E ≃ₐ[F] E)
  one_mem' σ _ := map_one (σ : E ≃ₐ[F] E)
  add_mem' {a b} ha hb σ hσ := by rw [map_add, ha σ hσ, hb σ hσ]
  mul_mem' {a b} ha hb σ hσ := by rw [map_mul, ha σ hσ, hb σ hσ]
  inv_mem' {a} ha σ hσ := by rw [map_inv₀, ha σ hσ]
  algebraMap_mem' f σ _ := (σ : E ≃ₐ[F] E).commutes f

/-- Definitional formula for `diffFixedField H` via its carrier set. -/
theorem diffFixedField_def {F E : Type*} [Field F] [Field E] [Algebra F E]
    {D_E : Derivation ℤ E E} (H : Subgroup (Derivation.diffGal F D_E)) :
    (diffFixedField H : Set E) = {x : E | ∀ σ ∈ H, (σ : E ≃ₐ[F] E) x = x} := rfl

/-- Membership characterization for `diffFixedField H`. -/
@[simp, grind =]
theorem mem_diffFixedField_iff {F E : Type*} [Field F] [Field E] [Algebra F E]
    {D_E : Derivation ℤ E E} {H : Subgroup (Derivation.diffGal F D_E)} {x : E} :
    x ∈ diffFixedField H ↔ ∀ σ ∈ H, (σ : E ≃ₐ[F] E) x = x := Iff.rfl

/-- For every subgroup `H` of `Derivation.diffGal F D_E`, the fixed field `diffFixedField H` is a
differential intermediate field of `(E, D_E)`. -/
theorem isDifferentialIntermediateField_diffFixedField {F E : Type*} [Field F] [Field E]
    [Algebra F E] {D_E : Derivation ℤ E E} (H : Subgroup (Derivation.diffGal F D_E)) :
    (diffFixedField H).IsDifferentialIntermediateField D_E := fun x hx σ hσ => by
  change (σ : E ≃ₐ[F] E) (D_E x) = D_E x
  rw [σ.2 x, hx σ hσ]

/-- `diffFixedField` reverses subgroup inclusions. -/
theorem diffFixedField_antitone {F E : Type*} [Field F] [Field E] [Algebra F E]
    {D_E : Derivation ℤ E E} :
    Antitone (diffFixedField (F := F) (D_E := D_E)) :=
  fun _ _ hle _ hx σ hσ => hx σ (hle hσ)

/-- The fixed field of the trivial subgroup `⊥` is `⊤`. -/
@[simp]
theorem diffFixedField_bot {F E : Type*} [Field F] [Field E] [Algebra F E]
    {D_E : Derivation ℤ E E} :
    diffFixedField (⊥ : Subgroup (Derivation.diffGal F D_E)) = ⊤ := by
  rw [eq_top_iff]
  intro x _ σ hσ
  rw [Subgroup.mem_bot.mp hσ]
  rfl

end DiffIntermediateFieldLattice

/-! ### Section 2: Monic linear differential operators and Picard--Vessiot extensions -/

section MonicOperatorsAndPV

/-- Views `D_E : Derivation ℤ E E` on a field `E` as a derivation over `D_E.constantSubfield`. -/
private def toConstantSubfield {E : Type*} [Field E] (D_E : Derivation ℤ E E) :
    Derivation D_E.constantSubfield E E where
  toFun := D_E
  map_add' := D_E.map_add
  map_one_eq_zero' := D_E.map_one_eq_zero
  leibniz' := D_E.leibniz
  map_smul' c x := by
    change D_E ((c : E) * x) = (c : E) * D_E x
    rw [D_E.leibniz, Derivation.mem_constantSubfield_iff.mp c.2, smul_zero, add_zero, smul_eq_mul]

private lemma toConstantSubfield_exhaust {E : Type*} [Field E] (D_E : Derivation ℤ E E) :
    ∀ x : E, toConstantSubfield D_E x = 0 →
      ∃ c : D_E.constantSubfield, algebraMap D_E.constantSubfield E c = x :=
  fun x hx => ⟨⟨x, Derivation.mem_constantSubfield_iff.mpr hx⟩, rfl⟩

private lemma iterate_deriv_add {E : Type*} [Field E] (D_E : Derivation ℤ E E) :
    ∀ (k : ℕ) (x y : E), (D_E : E → E)^[k] (x + y) = (D_E : E → E)^[k] x + (D_E : E → E)^[k] y
  | 0, _, _ => rfl
  | k + 1, x, y => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
      iterate_deriv_add D_E k x y, map_add]

private lemma iterate_deriv_smul_const {E : Type*} [Field E] (D_E : Derivation ℤ E E) :
    ∀ (k : ℕ) (c : D_E.constantSubfield) (x : E),
      (D_E : E → E)^[k] (c • x) = c • (D_E : E → E)^[k] x
  | 0, _, _ => rfl
  | k + 1, c, x => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      iterate_deriv_smul_const D_E k c x]
    exact (toConstantSubfield D_E).map_smul c _

/-- The monic homogeneous `n`-th order linear differential operator
$L_a(y) = D_E^{[n]} y + \sum_{j < n} a_j D_E^{[j]} y$ with coefficients `a : Fin n → F`, bundled
as a `D_E.constantSubfield`-linear map on `E`. -/
def monicLinearDiffOp {F E : Type*} [Field F] [Field E] [Algebra F E]
    (D_E : Derivation ℤ E E) {n : ℕ} (a : Fin n → F) : E →ₗ[D_E.constantSubfield] E where
  toFun y := (D_E : E → E)^[n] y + ∑ j : Fin n, algebraMap F E (a j) * (D_E : E → E)^[j.val] y
  map_add' u v := by
    simp only [iterate_deriv_add D_E, mul_add, Finset.sum_add_distrib]
    abel
  map_smul' c u := by
    simp only [iterate_deriv_smul_const D_E, RingHom.id_apply, smul_add, Finset.smul_sum,
      mul_smul_comm]

/-- Definitional formula for `monicLinearDiffOp D_E a`. -/
theorem monicLinearDiffOp_def {F E : Type*} [Field F] [Field E] [Algebra F E]
    (D_E : Derivation ℤ E E) {n : ℕ} (a : Fin n → F) (y : E) :
    monicLinearDiffOp D_E a y =
      (D_E : E → E)^[n] y + ∑ j : Fin n, algebraMap F E (a j) * (D_E : E → E)^[j.val] y := rfl

/-- Evaluation formula for `monicLinearDiffOp D_E a y`. -/
@[simp, grind =]
theorem monicLinearDiffOp_apply {F E : Type*} [Field F] [Field E] [Algebra F E]
    (D_E : Derivation ℤ E E) {n : ℕ} (a : Fin n → F) (y : E) :
    monicLinearDiffOp D_E a y =
      (D_E : E → E)^[n] y + ∑ j : Fin n, algebraMap F E (a j) * (D_E : E → E)^[j.val] y := rfl

private lemma monicLinearDiffOp_eq_scalarDiffOp {F E : Type*} [Field F] [Field E] [Algebra F E]
    (D_E : Derivation ℤ E E) {n : ℕ} (a : Fin n → F) :
    monicLinearDiffOp D_E a =
      (toConstantSubfield D_E).scalarDiffOp (fun j => algebraMap F E ((-a) j)) := by
  ext y
  change (D_E : E → E)^[n] y + ∑ j : Fin n, algebraMap F E (a j) * (D_E : E → E)^[j.val] y =
    (D_E : E → E)^[n] y - ∑ j : Fin n, algebraMap F E (-a j) * (D_E : E → E)^[j.val] y
  simp [map_neg, neg_mul, Finset.sum_neg_distrib, sub_neg_eq_add]

/-- The `D_E.constantSubfield`-submodule of solutions `{y : E | monicLinearDiffOp D_E a y = 0}`. -/
def solutionSpace {F E : Type*} [Field F] [Field E] [Algebra F E]
    (D_E : Derivation ℤ E E) {n : ℕ} (a : Fin n → F) : Submodule D_E.constantSubfield E :=
  LinearMap.ker (monicLinearDiffOp D_E a)

/-- Definitional formula for `solutionSpace D_E a`. -/
theorem solutionSpace_def {F E : Type*} [Field F] [Field E] [Algebra F E]
    (D_E : Derivation ℤ E E) {n : ℕ} (a : Fin n → F) :
    solutionSpace D_E a = LinearMap.ker (monicLinearDiffOp D_E a) := rfl

/-- Membership characterization for `solutionSpace D_E a`. -/
@[simp, grind =]
theorem mem_solutionSpace_iff {F E : Type*} [Field F] [Field E] [Algebra F E]
    {D_E : Derivation ℤ E E} {n : ℕ} {a : Fin n → F} {y : E} :
    y ∈ solutionSpace D_E a ↔ monicLinearDiffOp D_E a y = 0 := Iff.rfl

/-- The solution space of a 0th-order monic linear differential operator is trivial (`⊥`). -/
theorem solutionSpace_zero_eq_bot {F E : Type*} [Field F] [Field E] [Algebra F E]
    (D_E : Derivation ℤ E E) (a : Fin 0 → F) :
    solutionSpace D_E a = ⊥ := by
  rw [eq_bot_iff]
  intro y hy
  rw [Submodule.mem_bot]
  simpa using hy

/-- The solution space `solutionSpace D_E a` is finite-dimensional over `D_E.constantSubfield`. -/
theorem finiteDimensional_solutionSpace {F E : Type*} [Field F] [Field E] [Algebra F E]
    (D_E : Derivation ℤ E E) {n : ℕ} (a : Fin n → F) :
    FiniteDimensional D_E.constantSubfield (solutionSpace D_E a) := by
  cases n with
  | zero =>
    rw [solutionSpace_zero_eq_bot D_E a]
    infer_instance
  | succ m =>
    rw [solutionSpace_def, monicLinearDiffOp_eq_scalarDiffOp]
    have hfd := (toConstantSubfield D_E).finiteDimensional_solutionSubmodule
      (toConstantSubfield_exhaust D_E)
      (Derivation.diffCompanion (fun j : Fin (m + 1) => algebraMap F E ((-a) j)))
    exact Module.Finite.equiv
      ((toConstantSubfield D_E).jetSolutionLinearEquiv
        (fun j : Fin (m + 1) => algebraMap F E ((-a) j))).symm

/-- Sharp upper bound $\dim_C V \le n$ on the dimension of `solutionSpace D_E a`. -/
theorem finrank_solutionSpace_le {F E : Type*} [Field F] [Field E] [Algebra F E]
    (D_E : Derivation ℤ E E) {n : ℕ} (a : Fin n → F) :
    Module.finrank D_E.constantSubfield (solutionSpace D_E a) ≤ n := by
  cases n with
  | zero =>
    rw [solutionSpace_zero_eq_bot D_E a, finrank_bot]
  | succ m =>
    rw [solutionSpace_def, monicLinearDiffOp_eq_scalarDiffOp,
      ((toConstantSubfield D_E).jetSolutionLinearEquiv
        (fun j : Fin (m + 1) => algebraMap F E ((-a) j))).finrank_eq]
    simpa using (toConstantSubfield D_E).finrank_solutionSubmodule_le
      (toConstantSubfield_exhaust D_E)
      (Derivation.diffCompanion (fun j : Fin (m + 1) => algebraMap F E ((-a) j)))

/-- Predicate asserting that `monicLinearDiffOp D_E a` has a full `n`-dimensional space of solutions
in `E` over `D_E.constantSubfield`. -/
def HasFullSolutionSet {F E : Type*} [Field F] [Field E] [Algebra F E]
    (D_E : Derivation ℤ E E) {n : ℕ} (a : Fin n → F) : Prop :=
  Module.finrank D_E.constantSubfield (solutionSpace D_E a) = n

/-- Definitional formula for `HasFullSolutionSet D_E a`. -/
theorem hasFullSolutionSet_def {F E : Type*} [Field F] [Field E] [Algebra F E]
    (D_E : Derivation ℤ E E) {n : ℕ} (a : Fin n → F) :
    HasFullSolutionSet D_E a = (Module.finrank D_E.constantSubfield (solutionSpace D_E a) = n) :=
  rfl

/-- Unfolding characterization of `HasFullSolutionSet`. -/
@[simp, grind =]
theorem hasFullSolutionSet_iff {F E : Type*} [Field F] [Field E] [Algebra F E]
    {D_E : Derivation ℤ E E} {n : ℕ} {a : Fin n → F} :
    HasFullSolutionSet D_E a ↔ Module.finrank D_E.constantSubfield (solutionSpace D_E a) = n :=
  Iff.rfl

/-- `(E, D_E)` is a Picard--Vessiot extension of `(F, D_F)` for the monic operator with coefficients
`a : Fin n → F` if `D_E` extends `D_F`, introduces no new constants, `a` has a full `n`-dimensional
solution space `V` in `E`, and $E = F\langle V \rangle$. -/
def IsPicardVessiotExtFor {F E : Type*} [Field F] [Field E] [Algebra F E]
    (D_F : Derivation ℤ F F) (D_E : Derivation ℤ E E) {n : ℕ} (a : Fin n → F) : Prop :=
  IsDiffExtension D_F D_E ∧ Derivation.HasNoNewConstants D_F D_E ∧
    HasFullSolutionSet D_E a ∧ diffAdjoin F D_E (solutionSpace D_E a : Set E) = ⊤

/-- Definitional formula for `IsPicardVessiotExtFor`. -/
theorem isPicardVessiotExtFor_def {F E : Type*} [Field F] [Field E] [Algebra F E]
    (D_F : Derivation ℤ F F) (D_E : Derivation ℤ E E) {n : ℕ} (a : Fin n → F) :
    IsPicardVessiotExtFor D_F D_E a =
      (IsDiffExtension D_F D_E ∧ Derivation.HasNoNewConstants D_F D_E ∧
        HasFullSolutionSet D_E a ∧ diffAdjoin F D_E (solutionSpace D_E a : Set E) = ⊤) := rfl

/-- Unfolding characterization of `IsPicardVessiotExtFor`. -/
@[simp, grind =]
theorem isPicardVessiotExtFor_iff {F E : Type*} [Field F] [Field E] [Algebra F E]
    {D_F : Derivation ℤ F F} {D_E : Derivation ℤ E E} {n : ℕ} {a : Fin n → F} :
    IsPicardVessiotExtFor D_F D_E a ↔
      IsDiffExtension D_F D_E ∧ Derivation.HasNoNewConstants D_F D_E ∧
        HasFullSolutionSet D_E a ∧ diffAdjoin F D_E (solutionSpace D_E a : Set E) = ⊤ := Iff.rfl

/-- `(E, D_E)` is a scalar Picard--Vessiot extension of `(F, D_F)` if it is a Picard--Vessiot
extension for some monic homogeneous linear differential operator over `F`. -/
def IsPicardVessiotExt {F E : Type*} [Field F] [Field E] [Algebra F E]
    (D_F : Derivation ℤ F F) (D_E : Derivation ℤ E E) : Prop :=
  ∃ (n : ℕ) (a : Fin n → F), IsPicardVessiotExtFor D_F D_E a

/-- Definitional formula for `IsPicardVessiotExt`. -/
theorem isPicardVessiotExt_def {F E : Type*} [Field F] [Field E] [Algebra F E]
    (D_F : Derivation ℤ F F) (D_E : Derivation ℤ E E) :
    IsPicardVessiotExt D_F D_E = ∃ (n : ℕ) (a : Fin n → F), IsPicardVessiotExtFor D_F D_E a := rfl

/-- Unfolding characterization of `IsPicardVessiotExt`. -/
@[simp, grind =]
theorem isPicardVessiotExt_iff {F E : Type*} [Field F] [Field E] [Algebra F E]
    {D_F : Derivation ℤ F F} {D_E : Derivation ℤ E E} :
    IsPicardVessiotExt D_F D_E ↔ ∃ (n : ℕ) (a : Fin n → F), IsPicardVessiotExtFor D_F D_E a :=
  Iff.rfl

private lemma map_diffCompanion {F E : Type*} [Field F] [Field E] (φ : F →+* E) {n : ℕ}
    (b : Fin n → F) :
    (Derivation.diffCompanion b).map φ = Derivation.diffCompanion (φ ∘ b) := by
  ext i j
  by_cases hi : i.val + 1 < n
  · simp only [Matrix.map_apply, Derivation.diffCompanion_apply_of_lt _ j hi]
    split_ifs <;> simp
  · simp [Matrix.map_apply, Derivation.diffCompanion_apply_of_not_lt _ j hi]

private lemma isDifferentialIntermediateField_adjoin_matrixSolution
    {F E ι : Type*} [Field F] [Field E] [Algebra F E] [Fintype ι]
    {D_F : Derivation ℤ F F} {D_E : Derivation ℤ E E} (h_ext : IsDiffExtension D_F D_E)
    (A : Matrix ι ι F) (Z : Matrix ι ι E)
    (hZ : D_E.IsMatrixSolution (A.map (algebraMap F E)) Z) :
    (IntermediateField.adjoin F
      (Set.range fun ij : ι × ι => Z ij.1 ij.2)).IsDifferentialIntermediateField D_E := by
  let L := IntermediateField.adjoin F (Set.range fun ij : ι × ι => Z ij.1 ij.2)
  have hF : ∀ f : F, D_E (algebraMap F E f) ∈ L := fun f => by
    rw [h_ext]; exact L.algebraMap_mem (D_F f)
  have hle : L ≤ diffCoreIntermediateField D_E L hF := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨⟨i, j⟩, rfl⟩
    refine ⟨IntermediateField.subset_adjoin F _ ⟨(i, j), rfl⟩, ?_⟩
    have hij := congrFun (congrFun (Derivation.isMatrixSolution_iff.mp hZ) i) j
    simp only [Matrix.map_apply, Matrix.mul_apply] at hij
    rw [hij]
    exact L.sum_mem fun k _ => L.mul_mem (L.algebraMap_mem (A i k))
      (IntermediateField.subset_adjoin F _ ⟨(k, j), rfl⟩)
  exact fun _ hx => (hle hx).2

/-- Equivalence between scalar Picard--Vessiot extensions for `a : Fin n → F` and matrix
Picard--Vessiot extensions for the companion matrix `Derivation.diffCompanion (-a)`. -/
theorem isPicardVessiotExtFor_iff_companion {F E : Type*} [Field F] [Field E] [Algebra F E]
    {D_F : Derivation ℤ F F} {D_E : Derivation ℤ E E} {n : ℕ} (a : Fin n → F) :
    IsPicardVessiotExtFor D_F D_E a ↔
      Derivation.IsPicardVessiotExtension D_F D_E (Derivation.diffCompanion (-a)) := by
  cases n with
  | zero =>
    constructor
    · rintro ⟨h_ext, h_nnc, -, hgen⟩
      refine ⟨1, h_ext, ?_, ?_, h_nnc⟩
      · rw [Derivation.isFundamentalMatrix_iff, Derivation.isMatrixSolution_iff]
        ext i; exact Fin.elim0 i
      · have hzero : (solutionSpace D_E a : Set E) = {0} := by
          rw [solutionSpace_zero_eq_bot D_E a]; rfl
        have hbot_diff := IntermediateField.isDifferentialIntermediateField_bot h_ext
        have hbot_top : (⊥ : IntermediateField F E) = ⊤ := by
          rw [← hgen, hzero, eq_comm]
          exact le_antisymm ((diffAdjoin_le_iff hbot_diff).mpr
            (Set.singleton_subset_iff.mpr (zero_mem ⊥))) bot_le
        rw [show (Set.range fun ij : Fin 0 × Fin 0 =>
            ((1 : Matrix.GeneralLinearGroup (Fin 0) E) : Matrix (Fin 0) (Fin 0) E) ij.1 ij.2) = ∅
          by ext; simp, IntermediateField.adjoin_empty, hbot_top]
    · rintro ⟨Z, h_ext, -, hgen, h_nnc⟩
      have hemp : (Set.range fun ij : Fin 0 × Fin 0 =>
          (Z : Matrix (Fin 0) (Fin 0) E) ij.1 ij.2) = ∅ := by ext; simp
      rw [hemp, IntermediateField.adjoin_empty] at hgen
      refine ⟨h_ext, h_nnc, ?_, ?_⟩
      · rw [HasFullSolutionSet, solutionSpace_zero_eq_bot D_E a, finrank_bot]
      · exact eq_top_iff.mpr (hgen ▸ bot_le)
  | succ m =>
    let bE : Fin (m + 1) → E := algebraMap F E ∘ (-a)
    have hcomp_map :
        (Derivation.diffCompanion (-a)).map (algebraMap F E) = Derivation.diffCompanion bE :=
      map_diffCompanion (algebraMap F E) (-a)
    have hsol_eq : solutionSpace D_E a = LinearMap.ker ((toConstantSubfield D_E).scalarDiffOp bE) :=
      congrArg LinearMap.ker (monicLinearDiffOp_eq_scalarDiffOp D_E a)
    constructor
    · rintro ⟨h_ext, h_nnc, hfull, hgen⟩
      have : FiniteDimensional D_E.constantSubfield (solutionSpace D_E a) :=
        finiteDimensional_solutionSpace D_E a
      let bV : Module.Basis (Fin (m + 1)) D_E.constantSubfield (solutionSpace D_E a) :=
        Module.finBasisOfFinrankEq _ _ hfull
      have hli : LinearIndependent D_E.constantSubfield (fun j => (bV j : E)) :=
        bV.linearIndependent.map' (solutionSpace D_E a).subtype (Submodule.ker_subtype _)
      have hw : (toConstantSubfield D_E).wronskian (fun j => (bV j : E)) ≠ 0 :=
        (toConstantSubfield D_E).wronskian_ne_zero_of_linearIndependent
          (toConstantSubfield_exhaust D_E) hli
      let W : Matrix (Fin (m + 1)) (Fin (m + 1)) E :=
        Matrix.of fun i j => (D_E : E → E)^[i.val] (bV j : E)
      have hw' : W.det ≠ 0 := by rwa [Derivation.wronskian_def] at hw
      let Z : Matrix.GeneralLinearGroup (Fin (m + 1)) E :=
        Matrix.GeneralLinearGroup.mkOfDetNeZero W hw'
      have hZ_sol : D_E.IsFundamentalMatrix
          ((Derivation.diffCompanion (-a)).map (algebraMap F E)) Z := by
        rw [Derivation.isFundamentalMatrix_iff, hcomp_map]
        exact (toConstantSubfield D_E).isMatrixSolution_wronskianMatrix_of_mem_ker_scalarDiffOp
          fun j => hsol_eq ▸ (bV j).2
      refine ⟨Z, h_ext, hZ_sol, ?_, h_nnc⟩
      let L := IntermediateField.adjoin F
        (Set.range fun ij : Fin (m + 1) × Fin (m + 1) => (Z : Matrix _ _ E) ij.1 ij.2)
      have hL_diff : L.IsDifferentialIntermediateField D_E :=
        isDifferentialIntermediateField_adjoin_matrixSolution h_ext _ _ hZ_sol
      have hV_sub : (solutionSpace D_E a : Set E) ⊆ (L : Set E) := by
        intro y hy
        have hy_repr : y = ∑ j : Fin (m + 1), (bV.repr ⟨y, hy⟩ j : E) * (bV j : E) := by
          have h1 := congrArg (solutionSpace D_E a).subtype (bV.sum_repr ⟨y, hy⟩).symm
          rw [map_sum] at h1
          exact h1.trans (Finset.sum_congr rfl fun j _ => by rfl)
        rw [hy_repr]
        refine L.sum_mem fun j _ => L.mul_mem ?_ ?_
        · obtain ⟨c₀, _, hc₀⟩ := h_nnc (bV.repr ⟨y, hy⟩ j : E)
            (Derivation.mem_constantSubring_iff.mpr
              (Derivation.mem_constantSubfield_iff.mp (bV.repr ⟨y, hy⟩ j).2))
          rw [← hc₀]
          exact L.algebraMap_mem c₀
        · exact IntermediateField.subset_adjoin F _ ⟨(0, j), rfl⟩
      exact eq_top_iff.mpr (hgen ▸ (diffAdjoin_le_iff hL_diff).mpr hV_sub)
    · rintro ⟨Z, h_ext, hZ, hgen, h_nnc⟩
      have hZ_C : (toConstantSubfield D_E).IsFundamentalMatrix (Derivation.diffCompanion bE) Z :=
        hcomp_map ▸ hZ
      have hfull : HasFullSolutionSet D_E a := by
        rw [HasFullSolutionSet, hsol_eq,
          ((toConstantSubfield D_E).jetSolutionLinearEquiv bE).finrank_eq]
        simpa using hZ_C.finrank_solutionSubmodule (toConstantSubfield_exhaust D_E)
      refine ⟨h_ext, h_nnc, hfull, ?_⟩
      rw [eq_top_iff, ← hgen, IntermediateField.adjoin_le_iff]
      rintro _ ⟨⟨i, j⟩, rfl⟩
      have hcol : (fun r => (Z : Matrix (Fin (m + 1)) (Fin (m + 1)) E) r j) ∈
          (toConstantSubfield D_E).solutionSubmodule (Derivation.diffCompanion bE) :=
        ((toConstantSubfield D_E).isMatrixSolution_iff_cols _ _).mp hZ_C j
      have h0 : (Z : Matrix (Fin (m + 1)) (Fin (m + 1)) E) 0 j ∈ solutionSpace D_E a := by
        rw [hsol_eq]
        exact (toConstantSubfield D_E).eval_zero_mem_ker_scalarDiffOp ⟨_, hcol⟩
      have hi := (toConstantSubfield D_E).apply_eq_iterate_of_isVecSolution_diffCompanion hcol i
      change (Z : Matrix (Fin (m + 1)) (Fin (m + 1)) E) i j ∈
        diffAdjoin F D_E (solutionSpace D_E a : Set E)
      rw [hi]
      exact iterate_mem_diffAdjoin D_E h0 i.val

/-- Opaque field copy used locally to isolate `Field` and `Algebra` instances from
`OreLocalization`'s `ℤ`-algebra diamond on `FractionRing`. -/
private structure FieldCopy (α : Type*) where
  val : α

private def fieldCopyEquiv (α : Type*) : FieldCopy α ≃ α where
  toFun := FieldCopy.val
  invFun := FieldCopy.mk
  left_inv _ := rfl
  right_inv _ := rfl

private noncomputable instance fieldCopyField (α : Type*) [Field α] : Field (FieldCopy α) :=
  (fieldCopyEquiv α).field

private noncomputable def fieldCopyRingEquiv (α : Type*) [Field α] : α ≃+* FieldCopy α :=
  (fieldCopyEquiv α).ringEquiv.symm

@[instance_reducible]
private noncomputable def fieldCopyAlgebraF (F α : Type*) [CommSemiring F] [Field α]
    [Algebra F α] : Algebra F (FieldCopy α) :=
  ((fieldCopyRingEquiv α).toRingHom.comp (algebraMap F α)).toAlgebra

private noncomputable def derivationToFieldCopy {R A : Type*} [CommSemiring R] [Field A]
    [Algebra R A] {mA : Module A A} {mR : Module R A}
    (hmA : ∀ x y : A, @SMul.smul A A mA.toSMul x y = x * y)
    (d : @Derivation R A A _ _ _ _ mA mR) :
    Derivation ℤ (FieldCopy A) (FieldCopy A) where
  toFun x := fieldCopyRingEquiv A (d ((fieldCopyRingEquiv A).symm x))
  map_add' x y := by
    let e := fieldCopyRingEquiv A
    change e (d (e.symm (x + y))) = e (d (e.symm x)) + e (d (e.symm y))
    rw [map_add, @Derivation.map_add R A A _ _ _ _ mA mR d, map_add]
  map_smul' m x := by
    let e := fieldCopyRingEquiv A
    change e (d (e.symm (m • x))) = m • e (d (e.symm x))
    let hadd : A →+ A :=
      { toFun := d
        map_zero' := @Derivation.map_zero R A A _ _ _ _ mA mR d
        map_add' := @Derivation.map_add R A A _ _ _ _ mA mR d }
    have hzsmul : hadd (m • e.symm x) = m • hadd (e.symm x) := hadd.map_zsmul m (e.symm x)
    rw [map_zsmul]
    exact (congrArg e hzsmul).trans (map_zsmul e m (d (e.symm x)))
  map_one_eq_zero' := by
    let e := fieldCopyRingEquiv A
    change e (d (e.symm 1)) = 0
    rw [map_one, @Derivation.map_one_eq_zero R A A _ _ _ _ mA mR d, map_zero]
  leibniz' x y := by
    let e := fieldCopyRingEquiv A
    change e (d (e.symm (x * y))) = x * e (d (e.symm y)) + y * e (d (e.symm x))
    have hleib := (@Derivation.leibniz R A A _ _ _ _ mA mR d (e.symm x) (e.symm y)).trans
      (congrArg₂ (· + ·) (hmA _ _) (hmA _ _))
    rw [map_mul, hleib, map_add, map_mul, map_mul, e.apply_symm_apply, e.apply_symm_apply]

private lemma derivationToFieldCopy_apply_ringEquiv {R A : Type*} [CommSemiring R] [Field A]
    [Algebra R A] {mA : Module A A} {mR : Module R A}
    (hmA : ∀ x y : A, @SMul.smul A A mA.toSMul x y = x * y)
    (d : @Derivation R A A _ _ _ _ mA mR) (x : A) :
    derivationToFieldCopy hmA d (fieldCopyRingEquiv A x) = fieldCopyRingEquiv A (d x) := by
  change fieldCopyRingEquiv A (d ((fieldCopyRingEquiv A).symm (fieldCopyRingEquiv A x))) =
    fieldCopyRingEquiv A (d x)
  rw [(fieldCopyRingEquiv A).symm_apply_apply]

/-- **Picard--Vessiot Fixed-Field Theorem (matrix form)**: over a characteristic-zero differential
field `(F, D_F)` with algebraically closed constant field, the fixed field of `diffGal F D_E` on any
matrix Picard--Vessiot extension `(E, D_E)` is `⊥`. -/
theorem pv_diffFixedField_top_eq_bot_of_matrix {F E : Type*} [Field F] [CharZero F]
    [Field E] [Algebra F E] {D_F : Derivation ℤ F F} [IsAlgClosed D_F.constantSubfield]
    {D_E : Derivation ℤ E E} {n : ℕ} {A : Matrix (Fin n) (Fin n) F}
    (hPV : Derivation.IsPicardVessiotExtension D_F D_E A) :
    diffFixedField (⊤ : Subgroup (Derivation.diffGal F D_E)) = ⊥ := by
  let K := D_F.constantSubfield
  have : CharZero K := SubsemiringClass.instCharZero K
  let D_FK : Derivation K F F := toConstantSubfield D_F
  have hconst : Dwork.IsConstField K F D_FK := fun x hx =>
    ⟨⟨x, Derivation.mem_constantSubfield_iff.mpr hx⟩, rfl⟩
  let R₀ := Dwork.PVRing D_FK A
  let E₀' := Dwork.PVFrac D_FK A
  let E₀ := FieldCopy E₀'
  let _ : Algebra F E₀ := fieldCopyAlgebraF F E₀'
  let eC : E₀' ≃+* E₀ := fieldCopyRingEquiv E₀'
  let d₀ := Dwork.pvFracDeriv D_FK A
  let D₀ : Derivation ℤ E₀ E₀ := derivationToFieldCopy (fun _ _ => rfl) d₀
  let ιR : R₀ →+* E₀ := eC.toRingHom.comp (algebraMap R₀ E₀')
  have hιR_alg : ∀ f : F, ιR (algebraMap F R₀ f) = algebraMap F E₀ f := fun f => by
    change eC (algebraMap R₀ E₀' (algebraMap F R₀ f)) = eC (algebraMap F E₀' f)
    rw [← IsScalarTower.algebraMap_apply F R₀ E₀']
  let Z₀ : Matrix.GeneralLinearGroup (Fin n) E₀ :=
    { val := (Dwork.pvFundMat D_FK A).map ιR
      inv := (Dwork.pvFundMatInv D_FK A).map ιR
      val_inv := by
        rw [← Matrix.map_mul, Dwork.pvFundMat_mul_inv, Matrix.map_one _ (map_zero _) (map_one _)]
      inv_val := by
        rw [← Matrix.map_mul, Dwork.pvFundMatInv_mul, Matrix.map_one _ (map_zero _) (map_one _)] }
  have hD₀_eC : ∀ x : E₀', D₀ (eC x) = eC (d₀ x) :=
    derivationToFieldCopy_apply_ringEquiv (fun _ _ => rfl) d₀
  have hPV₀ : Derivation.IsPicardVessiotExtension D_F D₀ A := by
    refine ⟨Z₀, fun f => ?_, ?_, ?_, ?_⟩
    · change D₀ (eC (algebraMap F E₀' f)) = eC (algebraMap F E₀' (D_F f))
      rw [hD₀_eC]
      exact congrArg eC (Dwork.pvFracDeriv_algebraMap_field D_FK A f)
    · rw [Derivation.isFundamentalMatrix_iff, Derivation.isMatrixSolution_iff]
      ext i j
      simp only [Z₀, Matrix.map_apply, Matrix.mul_apply, ← hιR_alg]
      change D₀ (eC (algebraMap R₀ E₀' (Dwork.pvFundMat D_FK A i j))) =
        ∑ k, eC (algebraMap R₀ E₀' (algebraMap F R₀ (A i k))) *
          eC (algebraMap R₀ E₀' (Dwork.pvFundMat D_FK A k j))
      rw [hD₀_eC, show d₀ _ = _ from Dwork.pvFracDeriv_algebraMap_ring D_FK A _,
        Dwork.pvFundMat_deriv, map_sum, map_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [map_mul, map_mul]
    · let L₀ := IntermediateField.adjoin F
        (Set.range fun ij : Fin n × Fin n => (Z₀ : Matrix (Fin n) (Fin n) E₀) ij.1 ij.2)
      have hΦ_mem : ∀ i j, ιR (Dwork.pvFundMat D_FK A i j) ∈ L₀ := fun i j =>
        IntermediateField.subset_adjoin F _ ⟨(i, j), rfl⟩
      have hdet_mem : ιR (Dwork.pvFundMat D_FK A).det ∈ L₀ := by
        rw [Matrix.det_apply, map_sum]
        refine L₀.sum_mem fun σ _ => ?_
        rw [Units.smul_def, map_zsmul, map_prod]
        exact L₀.zsmul_mem (L₀.prod_mem fun i _ => hΦ_mem (σ i) i) _
      have hdetInv_mem : ιR (Dwork.pvDetInv D_FK A) ∈ L₀ := by
        have hmul : ιR (Dwork.pvFundMat D_FK A).det * ιR (Dwork.pvDetInv D_FK A) = 1 := by
          rw [← map_mul, Dwork.pvFundMat_det_mul, map_one]
        rw [eq_inv_of_mul_eq_one_right hmul]
        exact L₀.inv_mem hdet_mem
      have hR_mem : ∀ r : R₀, ιR r ∈ L₀ := fun r => by
        have hr_top : r ∈ Algebra.adjoin F
            (Set.range (fun ij : Fin n × Fin n => Dwork.pvFundMat D_FK A ij.1 ij.2) ∪
              {Dwork.pvDetInv D_FK A}) :=
          Dwork.pvRing_adjoin_generators D_FK A ▸ Algebra.mem_top
        refine Algebra.adjoin_induction ?_
          (fun f => by rw [hιR_alg]; exact L₀.algebraMap_mem f)
          (fun u v _ _ hu hv => by rw [map_add]; exact L₀.add_mem hu hv)
          (fun u v _ _ hu hv => by rw [map_mul]; exact L₀.mul_mem hu hv) hr_top
        rintro _ (⟨⟨i, j⟩, rfl⟩ | rfl)
        · exact hΦ_mem i j
        · exact hdetInv_mem
      rw [eq_top_iff]
      intro x _
      obtain ⟨a, b, _, hab⟩ := IsFractionRing.div_surjective (A := R₀) (eC.symm x)
      have hx_eq : x = ιR a / ιR b := by
        have h1 := congrArg eC hab.symm
        rwa [eC.apply_symm_apply, map_div₀] at h1
      rw [hx_eq]
      exact L₀.div_mem (hR_mem a) (hR_mem b)
    · intro x hx
      have hx0 : d₀ (eC.symm x) = 0 := eC.injective (by
        rw [map_zero]
        exact Derivation.mem_constantSubring_iff.mp hx)
      obtain ⟨c, hc⟩ := Dwork.const_eq_K_pvFrac D_FK hconst A hx0
      refine ⟨c.1, c.2, ?_⟩
      apply eC.symm.injective
      change eC.symm (eC (algebraMap F E₀' c.1)) = eC.symm x
      rw [eC.symm_apply_apply, ← hc, IsScalarTower.algebraMap_apply F R₀ E₀',
        IsScalarTower.algebraMap_apply K R₀ E₀']
      rfl
  obtain ⟨e, he⟩ := Derivation.exists_isDifferentialAlgEquiv_of_isPicardVessiotExtension hPV₀ hPV
  rw [eq_bot_iff]
  intro y hy
  have hfix₀ : ∀ σ : Dwork.PVGal D_FK A,
      Dwork.pvGalFrac D_FK A σ (eC.symm (e.symm y)) = eC.symm (e.symm y) := by
    intro σ
    let g := Dwork.pvGalFrac D_FK A σ
    let σ₀ : E₀ ≃ₐ[F] E₀ :=
      { toEquiv := eC.toEquiv.symm.trans (g.toEquiv.trans eC.toEquiv)
        map_mul' := fun x z => by
          change eC (g (eC.symm (x * z))) = eC (g (eC.symm x)) * eC (g (eC.symm z))
          rw [map_mul, map_mul, map_mul]
        map_add' := fun x z => by
          change eC (g (eC.symm (x + z))) = eC (g (eC.symm x)) + eC (g (eC.symm z))
          rw [map_add, map_add, map_add]
        commutes' := fun f => by
          change eC (g (eC.symm (eC (algebraMap F E₀' f)))) = eC (algebraMap F E₀' f)
          rw [eC.symm_apply_apply, AlgEquiv.commutes] }
    let τ : E ≃ₐ[F] E := e.symm.trans (σ₀.trans e)
    have hτ : τ ∈ Derivation.diffGal F D_E := fun z => by
      have hσ₀_diff : ∀ w : E₀, σ₀ (D₀ w) = D₀ (σ₀ w) := fun w => by
        change eC (g (eC.symm (D₀ w))) = D₀ (eC (g (eC.symm w)))
        have hw_eq : w = eC (eC.symm w) := (eC.apply_symm_apply w).symm
        rw [hw_eq, hD₀_eC, eC.symm_apply_apply, eC.symm_apply_apply, hD₀_eC,
          Dwork.pvGalFrac_comm_deriv]
      have he_symm : e.symm (D_E z) = D₀ (e.symm z) :=
        e.injective (by rw [e.apply_symm_apply, he, e.apply_symm_apply])
      change e (σ₀ (e.symm (D_E z))) = D_E (e (σ₀ (e.symm z)))
      rw [he_symm, hσ₀_diff, he]
    have hτy : τ y = y := hy ⟨τ, hτ⟩ (Subgroup.mem_top _)
    have hσ₀y : σ₀ (e.symm y) = e.symm y := e.injective (by simpa [τ] using hτy)
    exact eC.injective (by simpa [σ₀] using hσ₀y)
  obtain ⟨f, hf⟩ := Dwork.pvFrac_fixed_eq_L D_FK hconst A hfix₀
  rw [IntermediateField.mem_bot]
  refine ⟨f, ?_⟩
  have h1 := congrArg (fun w => e (eC w)) hf
  rwa [show e (eC (algebraMap F E₀' f)) = algebraMap F E f from e.commutes f,
    eC.apply_symm_apply, e.apply_symm_apply] at h1

/-- **Picard--Vessiot Fixed-Field Theorem (scalar form)**: over a characteristic-zero differential
field `(F, D_F)` with algebraically closed constant field, the fixed field of `diffGal F D_E` on any
scalar Picard--Vessiot extension `(E, D_E)` is `⊥`. -/
theorem pv_diffFixedField_top_eq_bot {F E : Type*} [Field F] [CharZero F]
    [Field E] [Algebra F E] {D_F : Derivation ℤ F F} [IsAlgClosed D_F.constantSubfield]
    {D_E : Derivation ℤ E E} (hPV : IsPicardVessiotExt D_F D_E) :
    diffFixedField (⊤ : Subgroup (Derivation.diffGal F D_E)) = ⊥ := by
  obtain ⟨n, a, ha⟩ := hPV
  exact pv_diffFixedField_top_eq_bot_of_matrix ((isPicardVessiotExtFor_iff_companion a).mp ha)

/-- **Equivalence of Scalar and Matrix Picard--Vessiot Extensions**: over a characteristic-zero
differential field `(F, D_F)` with algebraically closed constant field, `(E, D_E)` is a scalar
Picard--Vessiot extension of `(F, D_F)` if and only if it is a matrix Picard--Vessiot extension for
some `A : Matrix (Fin n) (Fin n) F` (proved via Wronskian annihilation and Galois descent, valid
uniformly including `D_F = 0`). -/
theorem isPicardVessiotExt_iff_exists_matrix {F E : Type*} [Field F] [CharZero F]
    [Field E] [Algebra F E] {D_F : Derivation ℤ F F} [IsAlgClosed D_F.constantSubfield]
    {D_E : Derivation ℤ E E} :
    IsPicardVessiotExt D_F D_E ↔
      ∃ (n : ℕ) (A : Matrix (Fin n) (Fin n) F), Derivation.IsPicardVessiotExtension D_F D_E A := by
  refine ⟨fun ⟨n, a, ha⟩ => ⟨n, Derivation.diffCompanion (-a),
    (isPicardVessiotExtFor_iff_companion a).mp ha⟩, ?_⟩
  rintro ⟨n, A, hPV⟩
  have hfix_top : diffFixedField (⊤ : Subgroup (Derivation.diffGal F D_E)) = ⊥ :=
    pv_diffFixedField_top_eq_bot_of_matrix hPV
  obtain ⟨Z, h_ext, hZ, hgen, h_nnc⟩ := hPV
  let C := D_E.constantSubfield
  let S_Z : Set E := Set.range fun ij : Fin n × Fin n => (Z : Matrix (Fin n) (Fin n) E) ij.1 ij.2
  let W : Submodule C E := Submodule.span C S_Z
  have : FiniteDimensional C W := FiniteDimensional.span_of_finite C (Set.finite_range _)
  let m : ℕ := Module.finrank C W
  let bW : Module.Basis (Fin m) C W := Module.finBasis C W
  let v : Fin m → E := fun k => (bW k : E)
  have hv_li : LinearIndependent C v :=
    bW.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
  let M₀ : Matrix (Fin m) (Fin m) E := Matrix.of fun j k : Fin m => (D_E : E → E)^[j.val] (v k)
  have hdet : M₀.det ≠ 0 := by
    have hw := (toConstantSubfield D_E).wronskian_ne_zero_of_linearIndependent
      (toConstantSubfield_exhaust D_E) hv_li
    rwa [Derivation.wronskian_def] at hw
  have hdetT : IsUnit M₀ᵀ.det := (Matrix.det_transpose M₀ ▸ hdet).isUnit
  let u : Fin m → E := fun k => -(D_E : E → E)^[m] (v k)
  let b : Fin m → E := (M₀ᵀ)⁻¹ *ᵥ u
  have hMb : M₀ᵀ *ᵥ b = u := by
    dsimp only [b]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M₀ᵀ hdetT, Matrix.one_mulVec]
  let Lb : E →ₗ[C] E :=
    { toFun := fun y => (D_E : E → E)^[m] y + ∑ j : Fin m, b j * (D_E : E → E)^[j.val] y
      map_add' := fun x y => by
        simp only [iterate_deriv_add D_E, mul_add, Finset.sum_add_distrib]
        abel
      map_smul' := fun c x => by
        simp only [iterate_deriv_smul_const D_E, RingHom.id_apply, smul_add, Finset.smul_sum,
          mul_smul_comm] }
  have hLb_v : ∀ k : Fin m, Lb (v k) = 0 := fun k => by
    have hk := congrFun hMb k
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, M₀, Matrix.of_apply, u] at hk
    have hsum : ∑ j : Fin m, b j * (D_E : E → E)^[j.val] (v k) =
        ∑ j : Fin m, (D_E : E → E)^[j.val] (v k) * b j :=
      Finset.sum_congr rfl fun j _ => mul_comm _ _
    change (D_E : E → E)^[m] (v k) + ∑ j : Fin m, b j * (D_E : E → E)^[j.val] (v k) = 0
    rw [hsum, hk, add_neg_cancel]
  have hLb_W : ∀ w ∈ W, Lb w = 0 := fun w hw => by
    have hw_val : w = ∑ k : Fin m, bW.repr ⟨w, hw⟩ k • v k := by
      have h1 := congrArg W.subtype (bW.sum_repr ⟨w, hw⟩).symm
      rw [map_sum] at h1
      exact h1.trans (Finset.sum_congr rfl fun k _ => by rw [map_smul]; rfl)
    rw [hw_val, map_sum]
    exact Finset.sum_eq_zero fun k _ => by rw [map_smul, hLb_v k, smul_zero]
  have hW_gal : ∀ (σ : Derivation.diffGal F D_E) {w : E}, w ∈ W → (σ : E ≃ₐ[F] E) w ∈ W := by
    intro σ w hw
    refine Submodule.span_induction ?_ (by simp)
      (fun x y _ _ hx hy => by rw [map_add]; exact W.add_mem hx hy)
      (fun c x _ hx => ?_) hw
    · rintro _ ⟨⟨i, j⟩, rfl⟩
      have hmat := Derivation.map_fundamentalMatrix_eq_mul_diffGalToGL h_ext h_nnc hZ σ
      have hij := congrFun (congrFun hmat i) j
      simp only [Matrix.map_apply, Matrix.mul_apply] at hij
      rw [hij]
      refine W.sum_mem fun l _ => ?_
      let c_lj : D_F.constantSubfield :=
        (Derivation.diffGalToGL h_ext h_nnc hZ σ : Matrix _ _ _) l j
      have hc_mem : algebraMap D_F.constantSubfield E c_lj ∈ C := by
        change D_E (algebraMap F E c_lj.1) = 0
        rw [h_ext, Derivation.mem_constantSubfield_iff.mp c_lj.2, map_zero]
      have hsmul : (Z : Matrix _ _ E) i l * algebraMap D_F.constantSubfield E c_lj =
          (⟨algebraMap D_F.constantSubfield E c_lj, hc_mem⟩ : C) • (Z : Matrix _ _ E) i l := by
        rw [Algebra.smul_def, mul_comm]; rfl
      rw [hsmul]
      exact W.smul_mem _ (Submodule.subset_span ⟨(i, l), rfl⟩)
    · obtain ⟨c₀, _, hc₀⟩ := h_nnc c.1
        (Derivation.mem_constantSubring_iff.mpr (Derivation.mem_constantSubfield_iff.mp c.2))
      have hfix_c : (σ : E ≃ₐ[F] E) (c : E) = (c : E) := by
        rw [← hc₀]; exact (σ : E ≃ₐ[F] E).commutes c₀
      change (σ : E ≃ₐ[F] E) ((c : E) * x) ∈ W
      rw [map_mul, hfix_c]
      exact W.smul_mem c hx
  have hb_fix : ∀ j : Fin m, b j ∈ (⊥ : IntermediateField F E) := by
    have hb_all : ∀ σ : Derivation.diffGal F D_E, (fun j => (σ : E ≃ₐ[F] E) (b j)) = b := by
      intro σ
      have hiter : ∀ (r : ℕ) (x : E),
          (σ : E ≃ₐ[F] E) ((D_E : E → E)^[r] x) = (D_E : E → E)^[r] ((σ : E ≃ₐ[F] E) x) := by
        intro r x
        induction r with
        | zero => rfl
        | succ r ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', σ.2, ih]
      have hMσ : M₀ᵀ *ᵥ (fun j => (σ : E ≃ₐ[F] E) (b j)) = u := by
        ext k
        have hw_inv : (σ⁻¹ : E ≃ₐ[F] E) (v k) ∈ W := hW_gal σ⁻¹ (bW k).2
        have h0 := congrArg (σ : E ≃ₐ[F] E) (hLb_W _ hw_inv)
        have hcancel : (σ : E ≃ₐ[F] E) ((σ⁻¹ : E ≃ₐ[F] E) (v k)) = v k :=
          (σ : E ≃ₐ[F] E).apply_symm_apply (v k)
        simp only [Lb, LinearMap.coe_mk, AddHom.coe_mk, map_zero, map_add, map_sum, map_mul,
          hiter, hcancel] at h0
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, M₀, Matrix.of_apply, u]
        have hsum : ∑ j : Fin m, (D_E : E → E)^[j.val] (v k) * (σ : E ≃ₐ[F] E) (b j) =
            ∑ j : Fin m, (σ : E ≃ₐ[F] E) (b j) * (D_E : E → E)^[j.val] (v k) :=
          Finset.sum_congr rfl fun j _ => mul_comm _ _
        rw [hsum]
        exact eq_neg_of_add_eq_zero_right h0
      calc (fun j => (σ : E ≃ₐ[F] E) (b j))
          = (M₀ᵀ)⁻¹ *ᵥ (M₀ᵀ *ᵥ fun j => (σ : E ≃ₐ[F] E) (b j)) := by
              rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M₀ᵀ hdetT, Matrix.one_mulVec]
        _ = b := by rw [hMσ]
    intro j
    rw [← hfix_top, mem_diffFixedField_iff]
    intro σ _
    exact congrFun (hb_all σ) j
  choose a ha using fun j => IntermediateField.mem_bot.mp (hb_fix j)
  have hLb_eq : ∀ y : E, monicLinearDiffOp D_E a y = Lb y := fun y => by
    change (D_E : E → E)^[m] y + ∑ j : Fin m, algebraMap F E (a j) * (D_E : E → E)^[j.val] y =
      (D_E : E → E)^[m] y + ∑ j : Fin m, b j * (D_E : E → E)^[j.val] y
    simp only [ha]
  refine ⟨m, a, h_ext, h_nnc, ?_, ?_⟩
  · have hW_le : W ≤ solutionSpace D_E a := fun w hw => by
      rw [mem_solutionSpace_iff, hLb_eq w]
      exact hLb_W w hw
    have : FiniteDimensional C (solutionSpace D_E a) := finiteDimensional_solutionSpace D_E a
    exact le_antisymm (finrank_solutionSpace_le D_E a) (Submodule.finrank_mono hW_le)
  · have hSZ_sub : S_Z ⊆ (solutionSpace D_E a : Set E) := fun z hz => by
      rw [SetLike.mem_coe, mem_solutionSpace_iff, hLb_eq z]
      exact hLb_W z (Submodule.subset_span hz)
    rw [eq_top_iff, ← hgen, IntermediateField.adjoin_le_iff]
    exact hSZ_sub.trans (subset_diffAdjoin D_E _)

/-- **Existence of Scalar Picard--Vessiot Extensions**: over a characteristic-zero differential
field `(F, D_F)` (`F : Type u`) with algebraically closed constant field, every monic operator
`a : Fin n → F` admits a Picard--Vessiot extension `(E, D_E)` in the same universe `Type u`. -/
theorem exists_isPicardVessiotExtFor.{u} {F : Type u} [Field F] [CharZero F]
    (D_F : Derivation ℤ F F) [IsAlgClosed D_F.constantSubfield] {n : ℕ} (a : Fin n → F) :
    ∃ (E : Type u) (instE : Field E) (instAlg : Algebra F E) (D_E : Derivation ℤ E E),
      @IsPicardVessiotExtFor F E _ instE instAlg D_F D_E n a := by
  obtain ⟨m, hm, _, hdom, _, hPV⟩ :=
    Derivation.exists_isPicardVessiotRing_and_extension F D_F (Derivation.diffCompanion (-a))
  let _ : IsDomain (TauCeti.GeneralLinear.CoordinateRing F n ⧸ m) := hdom
  let E' : Type u := FractionRing (TauCeti.GeneralLinear.CoordinateRing F n ⧸ m)
  let E : Type u := FieldCopy E'
  let _ : Algebra F E := fieldCopyAlgebraF F E'
  let eC : E' ≃+* E := fieldCopyRingEquiv E'
  let d_loc := ((Derivation.univSystemDerivation D_F (Derivation.diffCompanion (-a))).quotient m
    hm.isDifferential).localization
    (nonZeroDivisors (TauCeti.GeneralLinear.CoordinateRing F n ⧸ m)) E'
  let D_E : Derivation ℤ E E := derivationToFieldCopy (fun _ _ => rfl) d_loc
  have hD_eC : ∀ x : E', D_E (eC x) = eC (d_loc x) :=
    derivationToFieldCopy_apply_ringEquiv (fun _ _ => rfl) d_loc
  obtain ⟨Z', h_ext', hZ', hgen', h_nnc'⟩ := hPV
  let Z : Matrix.GeneralLinearGroup (Fin n) E := Matrix.GeneralLinearGroup.map eC.toRingHom Z'
  have hPV_E : Derivation.IsPicardVessiotExtension D_F D_E (Derivation.diffCompanion (-a)) := by
    refine ⟨Z, fun f => ?_, ?_, ?_, fun c hc => ?_⟩
    · change D_E (eC (algebraMap F E' f)) = eC (algebraMap F E' (D_F f))
      rw [hD_eC, h_ext']
    · rw [Derivation.isFundamentalMatrix_iff, Derivation.isMatrixSolution_iff] at hZ' ⊢
      ext i j
      simp only [Z, Matrix.map_apply, Matrix.GeneralLinearGroup.map_apply,
        RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, Matrix.mul_apply]
      rw [hD_eC]
      have hij : d_loc ((Z' : Matrix (Fin n) (Fin n) E') i j) =
          ∑ k, algebraMap F E' (Derivation.diffCompanion (-a) i k) *
            (Z' : Matrix (Fin n) (Fin n) E') k j := by
        simpa [Matrix.map_apply, Matrix.mul_apply] using congrFun (congrFun hZ' i) j
      rw [hij, eC.map_sum]
      exact Finset.sum_congr rfl fun k _ => eC.map_mul _ _
    · let L := IntermediateField.adjoin F
        (Set.range fun ij : Fin n × Fin n => (Z : Matrix (Fin n) (Fin n) E) ij.1 ij.2)
      let L' : IntermediateField F E' :=
        { carrier := {x : E' | eC x ∈ L}
          zero_mem' := by change eC 0 ∈ L; rw [eC.map_zero]; exact L.zero_mem
          one_mem' := by change eC 1 ∈ L; rw [eC.map_one]; exact L.one_mem
          add_mem' := fun {_ _} hx hy => by
            change eC _ ∈ L; rw [eC.map_add]; exact L.add_mem hx hy
          mul_mem' := fun {_ _} hx hy => by
            change eC _ ∈ L; rw [eC.map_mul]; exact L.mul_mem hx hy
          inv_mem' := fun {_} hx => by
            change eC _ ∈ L; rw [map_inv₀ eC]; exact L.inv_mem hx
          algebraMap_mem' := fun f => L.algebraMap_mem f }
      have hL'_top : IntermediateField.adjoin F
          (Set.range fun ij : Fin n × Fin n =>
            (Z' : Matrix (Fin n) (Fin n) E') ij.1 ij.2) ≤ L' := by
        rw [IntermediateField.adjoin_le_iff]
        rintro _ ⟨⟨i, j⟩, rfl⟩
        exact IntermediateField.subset_adjoin F _ ⟨(i, j), rfl⟩
      rw [hgen', top_le_iff] at hL'_top
      rw [eq_top_iff]
      intro y _
      have hy : eC.symm y ∈ L' := hL'_top ▸ IntermediateField.mem_top
      change eC (eC.symm y) ∈ L at hy
      rwa [eC.apply_symm_apply] at hy
    · have hc' : eC.symm c ∈ d_loc.constantSubring := by
        rw [Derivation.mem_constantSubring_iff]
        apply eC.injective
        rw [eC.map_zero, ← hD_eC, eC.apply_symm_apply]
        exact Derivation.mem_constantSubring_iff.mp hc
      obtain ⟨c₀, hc₀, hc₀_eq⟩ := h_nnc' (eC.symm c) hc'
      refine ⟨c₀, hc₀, eC.symm.injective ?_⟩
      change eC.symm (eC (algebraMap F E' c₀)) = eC.symm c
      rw [eC.symm_apply_apply, hc₀_eq]
  exact ⟨E, inferInstance, inferInstance, D_E, (isPicardVessiotExtFor_iff_companion a).mpr hPV_E⟩

/-- **Uniqueness of Scalar Picard--Vessiot Extensions**: over a characteristic-zero differential
field `(F, D_F)` with algebraically closed constant field, any two Picard--Vessiot extensions for
the same operator `a : Fin n → F` are differentially `F`-isomorphic. -/
theorem exists_diffAlgEquiv_of_isPicardVessiotExtFor {F E₁ E₂ : Type*} [Field F] [CharZero F]
    [Field E₁] [Field E₂] [Algebra F E₁] [Algebra F E₂]
    {D_F : Derivation ℤ F F} [IsAlgClosed D_F.constantSubfield]
    {D₁ : Derivation ℤ E₁ E₁} {D₂ : Derivation ℤ E₂ E₂} {n : ℕ} {a : Fin n → F}
    (hPV₁ : IsPicardVessiotExtFor D_F D₁ a) (hPV₂ : IsPicardVessiotExtFor D_F D₂ a) :
    ∃ e : E₁ ≃ₐ[F] E₂, Derivation.IsDifferentialAlgEquiv D₁ D₂ e :=
  Derivation.exists_isDifferentialAlgEquiv_of_isPicardVessiotExtension
    ((isPicardVessiotExtFor_iff_companion a).mp hPV₁)
    ((isPicardVessiotExtFor_iff_companion a).mp hPV₂)

/-- **Isomorphism Transport for Scalar Picard--Vessiot Extensions**: any differential field
isomorphism `f₀ : F₁ ≃+* F₂` extends to a differential field isomorphism `φ : E₁ ≃+* E₂` between
Picard--Vessiot extensions for `a₁` and `a₂ = f₀ ∘ a₁`. -/
theorem exists_ringEquiv_of_isPicardVessiotExtFor {F₁ F₂ E₁ E₂ : Type*}
    [Field F₁] [CharZero F₁] [Field F₂] [Field E₁] [Field E₂] [Algebra F₁ E₁] [Algebra F₂ E₂]
    {D_F₁ : Derivation ℤ F₁ F₁} [IsAlgClosed D_F₁.constantSubfield]
    {D_F₂ : Derivation ℤ F₂ F₂} {D_E₁ : Derivation ℤ E₁ E₁} {D_E₂ : Derivation ℤ E₂ E₂}
    (f₀ : F₁ ≃+* F₂) (hf₀ : ∀ x : F₁, f₀ (D_F₁ x) = D_F₂ (f₀ x))
    {n : ℕ} {a₁ : Fin n → F₁} {a₂ : Fin n → F₂} (ha : a₂ = f₀ ∘ a₁)
    (hPV₁ : IsPicardVessiotExtFor D_F₁ D_E₁ a₁) (hPV₂ : IsPicardVessiotExtFor D_F₂ D_E₂ a₂) :
    ∃ φ : E₁ ≃+* E₂, (∀ x : E₁, φ (D_E₁ x) = D_E₂ (φ x)) ∧
      ∀ f : F₁, φ (algebraMap F₁ E₁ f) = algebraMap F₂ E₂ (f₀ f) := by
  subst ha
  obtain ⟨h_ext₂, h_nnc₂, hfull₂, hgen₂⟩ := hPV₂
  let alg₁₂ : Algebra F₁ E₂ := ((algebraMap F₂ E₂).comp f₀.toRingHom).toAlgebra
  have halg_eq : ∀ f : F₁, @algebraMap F₁ E₂ _ _ alg₁₂ f = algebraMap F₂ E₂ (f₀ f) := fun _ => rfl
  have hsol_eq : @solutionSpace F₁ E₂ _ _ alg₁₂ D_E₂ n a₁ = solutionSpace D_E₂ (f₀ ∘ a₁) := by
    ext y
    simp only [mem_solutionSpace_iff, monicLinearDiffOp_apply, halg_eq, Function.comp_apply]
  have hPV₂' : @IsPicardVessiotExtFor F₁ E₂ _ _ alg₁₂ D_F₁ D_E₂ n a₁ := by
    refine ⟨fun f => ?_, fun c hc => ?_, ?_, ?_⟩
    · rw [halg_eq, h_ext₂, ← hf₀, ← halg_eq]
    · obtain ⟨c₂, hc₂, rfl⟩ := h_nnc₂ c hc
      refine ⟨f₀.symm c₂, ?_, by simp [halg_eq]⟩
      rw [Derivation.mem_constantSubfield_iff]
      apply f₀.injective
      rw [hf₀, f₀.apply_symm_apply, map_zero, Derivation.mem_constantSubfield_iff.mp hc₂]
    · rw [@hasFullSolutionSet_iff F₁ E₂ _ _ alg₁₂, hsol_eq]
      exact hfull₂
    · let L₁ := @diffAdjoin F₁ _ E₂ _ alg₁₂ D_E₂
        (@solutionSpace F₁ E₂ _ _ alg₁₂ D_E₂ n a₁ : Set E₂)
      let L₂ : IntermediateField F₂ E₂ :=
        { L₁.toSubfield with
          algebraMap_mem' := fun y => by
            have : algebraMap F₂ E₂ y = @algebraMap F₁ E₂ _ _ alg₁₂ (f₀.symm y) := by
              simp [halg_eq]
            rw [this]
            exact L₁.algebraMap_mem (f₀.symm y) }
      have hL₂_top : diffAdjoin F₂ D_E₂ (solutionSpace D_E₂ (f₀ ∘ a₁) : Set E₂) ≤ L₂ := by
        rw [diffAdjoin_def, IntermediateField.adjoin_le_iff]
        rintro _ ⟨k, s, hs, rfl⟩
        exact @iterate_mem_diffAdjoin F₁ E₂ _ _ alg₁₂ D_E₂ _ s (hsol_eq.symm ▸ hs) k
      rw [hgen₂, top_le_iff] at hL₂_top
      rw [eq_top_iff]
      intro x _
      have hx : x ∈ L₂ := hL₂_top ▸ IntermediateField.mem_top
      exact hx
  obtain ⟨e, he⟩ := @exists_diffAlgEquiv_of_isPicardVessiotExtFor
    F₁ E₁ E₂ _ _ _ _ _ alg₁₂ D_F₁ _ D_E₁ D_E₂ n a₁ hPV₁ hPV₂'
  exact ⟨e.toRingEquiv, he, fun f => e.commutes f⟩

/-- Every scalar Picard--Vessiot extension is finitely generated as an intermediate field
over `F`. -/
theorem IsPicardVessiotExt.fg {F E : Type*} [Field F] [Field E] [Algebra F E]
    {D_F : Derivation ℤ F F} {D_E : Derivation ℤ E E} (hPV : IsPicardVessiotExt D_F D_E) :
    (⊤ : IntermediateField F E).FG := by
  obtain ⟨n, a, ha⟩ := hPV
  obtain ⟨Z, -, -, hgen, -⟩ := (isPicardVessiotExtFor_iff_companion a).mp ha
  rw [← hgen]
  exact IntermediateField.fg_adjoin_of_finite (Set.finite_range _)

/-- **Normality of Picard--Vessiot Extensions**: if `(E, D_E)` is a Picard--Vessiot extension of
`(F, D_F)` and `(K, D_K)` has no new constants over `(F, D_F)`, then all differential
`F`-embeddings `E →ₐ[F] K` have the same image `fieldRange`. -/
theorem diffEmbedding_fieldRange_eq_of_isPicardVessiotExt {F E K : Type*}
    [Field F] [Field E] [Field K] [Algebra F E] [Algebra F K]
    {D_F : Derivation ℤ F F} {D_E : Derivation ℤ E E} {D_K : Derivation ℤ K K}
    (hPV : IsPicardVessiotExt D_F D_E)
    (hK_nnc : Derivation.HasNoNewConstants D_F D_K) {τ₁ τ₂ : E →ₐ[F] K}
    (hτ₁ : Derivation.IsDifferentialAlgHom D_E D_K τ₁)
    (hτ₂ : Derivation.IsDifferentialAlgHom D_E D_K τ₂) :
    τ₁.fieldRange = τ₂.fieldRange := by
  obtain ⟨n, a, hE_ext, _, hfull, hgen⟩ := hPV
  have himg_eq : ∀ (τ : E →ₐ[F] K), Derivation.IsDifferentialAlgHom D_E D_K τ →
      τ.fieldRange = diffAdjoin F D_K (solutionSpace D_K a : Set K) := by
    intro τ hτ
    have hiter : ∀ (k : ℕ) (x : E), τ ((D_E : E → E)^[k] x) = (D_K : K → K)^[k] (τ x) := by
      intro k x
      induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hτ, ih]
    have hmaps : τ '' (solutionSpace D_E a : Set E) = (solutionSpace D_K a : Set K) := by
      have hsub : τ '' (solutionSpace D_E a : Set E) ⊆ (solutionSpace D_K a : Set K) := by
        rintro _ ⟨y, hy, rfl⟩
        rw [SetLike.mem_coe, mem_solutionSpace_iff, monicLinearDiffOp_apply] at hy ⊢
        have h0 := congrArg τ hy
        simpa only [map_zero, map_add, map_sum, map_mul, AlgHom.commutes, hiter] using h0
      have : FiniteDimensional D_E.constantSubfield (solutionSpace D_E a) :=
        finiteDimensional_solutionSpace D_E a
      let bE : Module.Basis (Fin n) D_E.constantSubfield (solutionSpace D_E a) :=
        Module.finBasisOfFinrankEq _ _ hfull
      have hli_E : LinearIndependent D_E.constantSubfield (fun i => (bE i : E)) :=
        bE.linearIndependent.map' (solutionSpace D_E a).subtype (Submodule.ker_subtype _)
      have hw_E : (toConstantSubfield D_E).wronskian (fun i => (bE i : E)) ≠ 0 :=
        (toConstantSubfield D_E).wronskian_ne_zero_of_linearIndependent
          (toConstantSubfield_exhaust D_E) hli_E
      have hw_K : (toConstantSubfield D_K).wronskian (fun i => τ (bE i : E)) ≠ 0 := by
        have hw_map : (toConstantSubfield D_K).wronskian (fun i => τ (bE i : E)) =
            τ ((toConstantSubfield D_E).wronskian (fun i => (bE i : E))) := by
          rw [Derivation.wronskian_def, Derivation.wronskian_def]
          let ME : Matrix (Fin n) (Fin n) E :=
            Matrix.of fun i j => (toConstantSubfield D_E : E → E)^[i.val] (bE j : E)
          change (Matrix.of fun i j => (toConstantSubfield D_K : K → K)^[i.val] (τ (bE j : E))).det
            = τ.toRingHom ME.det
          rw [RingHom.map_det]
          congr 1; ext i j
          exact (hiter i.val (bE j : E)).symm
        rw [hw_map]
        exact (map_ne_zero_iff τ τ.injective).mpr hw_E
      have hli_K : LinearIndependent D_K.constantSubfield (fun i => τ (bE i : E)) :=
        (toConstantSubfield D_K).linearIndependent_of_wronskian_ne_zero hw_K
      let wK : Fin n → solutionSpace D_K a := fun i => ⟨τ (bE i : E), hsub ⟨bE i, (bE i).2, rfl⟩⟩
      have hli_wK : LinearIndependent D_K.constantSubfield wK :=
        LinearIndependent.of_comp (solutionSpace D_K a).subtype hli_K
      have : FiniteDimensional D_K.constantSubfield (solutionSpace D_K a) :=
        finiteDimensional_solutionSpace D_K a
      have hfin_eq : Module.finrank D_K.constantSubfield
          (Submodule.span D_K.constantSubfield (Set.range wK)) =
          Module.finrank D_K.constantSubfield (solutionSpace D_K a) :=
        le_antisymm (Submodule.finrank_le _) <| by
          rw [finrank_span_eq_card hli_wK, Fintype.card_fin]
          exact finrank_solutionSpace_le D_K a
      have hspan_top : Submodule.span D_K.constantSubfield (Set.range wK) = ⊤ :=
        Submodule.eq_top_of_finrank_eq hfin_eq
      refine Set.Subset.antisymm hsub fun z hz => ?_
      have hz_mem : (⟨z, hz⟩ : solutionSpace D_K a) ∈
          Submodule.span D_K.constantSubfield (Set.range wK) := hspan_top ▸ Submodule.mem_top
      have hz_img : ∀ u ∈ Submodule.span D_K.constantSubfield (Set.range wK),
          (u : K) ∈ τ '' (solutionSpace D_E a : Set E) := by
        intro u hu
        refine Submodule.span_induction ?_ ⟨0, zero_mem _, map_zero τ⟩
          (fun x y _ _ ⟨x₀, hx₀, hx_eq⟩ ⟨y₀, hy₀, hy_eq⟩ =>
            ⟨x₀ + y₀, add_mem hx₀ hy₀, by rw [map_add, hx_eq, hy_eq]; rfl⟩)
          (fun c x _ ⟨x₀, hx₀, hx_eq⟩ => ?_) hu
        · rintro _ ⟨i, rfl⟩
          exact ⟨bE i, (bE i).2, rfl⟩
        · obtain ⟨c₀, hc₀, hc₀_eq⟩ := hK_nnc c.1
            (Derivation.mem_constantSubring_iff.mpr (Derivation.mem_constantSubfield_iff.mp c.2))
          have hcE : algebraMap F E c₀ ∈ D_E.constantSubfield := by
            rw [Derivation.mem_constantSubfield_iff, hE_ext,
              Derivation.mem_constantSubfield_iff.mp hc₀, map_zero]
          refine ⟨(⟨algebraMap F E c₀, hcE⟩ : D_E.constantSubfield) • x₀,
            Submodule.smul_mem _ _ hx₀, ?_⟩
          change τ (algebraMap F E c₀ * x₀) = c.1 * (x : K)
          rw [map_mul, AlgHom.commutes, hc₀_eq, hx_eq]
      exact hz_img ⟨z, hz⟩ hz_mem
    have htop_map : τ.fieldRange = (⊤ : IntermediateField F E).map τ := by
      ext x; simp [AlgHom.mem_fieldRange]
    rw [htop_map, ← hgen, map_diffAdjoin hτ, hmaps]
  exact (himg_eq τ₁ hτ₁).trans (himg_eq τ₂ hτ₂).symm

end MonicOperatorsAndPV

end Papers.arxiv_2203_00705
