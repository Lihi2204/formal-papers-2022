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

public import Papers.arxiv_2203_00705.SemiGalois

import Mathlib.Order.Zorn

/-!
# Characterization of Intermediate Fields and Fundamental Theorem for Normal LIPV Extensions

Characterization of finitely generated and general differential subfields of `CompletePVClosure D_F`
as subfields of IPV and LIPV extensions (Theorems 2 and 3), the differential embedding extension
lemma for LIPV extensions, extension of differential isomorphisms between LIPV subfields of
`CompletePVClosure D_F` to global differential automorphisms (Proposition 1), coincidence of the
two notions of normality (Theorem 4), and the semi-Galois correspondence for arbitrary normal LIPV
extensions via Galois-closed subgroups (Theorem 5), formalized in Lean with standard axioms.

## Main declarations

- `Papers.«arxiv-2203.00705».exists_ipvSubfield_of_diffAdjoin_finset`,
  `Papers.«arxiv-2203.00705».exists_ipvSubfield_of_fg_completePVClosure`,
  `Papers.«arxiv-2203.00705».exists_diffAlgHom_completePVClosure_of_isIPV`,
  `Papers.«arxiv-2203.00705».exists_diffAlgHom_completePVClosure_of_le_isIPV`: finitely generated
  differential subfields of `CompletePVClosure D_F` and embeddings of IPV extensions and their
  differential subfields into `CompletePVClosure D_F`.
- `Papers.«arxiv-2203.00705».exists_lipvSubfield_of_completePVClosure`,
  `Papers.«arxiv-2203.00705».exists_diffAlgHom_completePVClosure_extends_of_isLIPV`,
  `Papers.«arxiv-2203.00705».exists_diffAlgHom_completePVClosure_of_isLIPV`,
  `Papers.«arxiv-2203.00705».exists_diffAlgHom_completePVClosure_of_le_isLIPV`: embedding
  characterization and Zorn extension lemma for locally iterated Picard--Vessiot extensions.
- `Papers.«arxiv-2203.00705».surjective_of_diffAlgHom_completePVClosure`,
  `Papers.«arxiv-2203.00705».diffGalOfDiffAlgHom`,
  `Papers.«arxiv-2203.00705».exists_diffGal_extends_of_isLIPVSubfield_equiv`: surjectivity of
  differential endomorphisms of `CompletePVClosure D_F` and extension of differential
  isomorphisms between LIPV subfields.
- `Papers.«arxiv-2203.00705».isNormalIntermediateField_iff_isNormalLIPV`: equivalence of
  normality as an intermediate field of `CompletePVClosure D_F` and as a LIPV extension.
- `Papers.«arxiv-2203.00705».IsGaloisClosedSubgroup`,
  `Papers.«arxiv-2203.00705».normalLIPV_embeds_as_normalIntermediateField`,
  `Papers.«arxiv-2203.00705».diffFixedField_fixingSubgroup_of_isNormalLIPV`,
  `Papers.«arxiv-2203.00705».fundamental_normalLIPV_galoisClosed_equiv`,
  `Papers.«arxiv-2203.00705».fundamental_normalLIPV_galoisClosed`: Galois-closed subgroups,
  embedding of arbitrary normal LIPV extensions as normal intermediate fields, fixed-field theorem,
  and order-reversing semi-Galois bijection for normal LIPV extensions.

## Source correspondence

Corresponds to Andy R. Magid, *The Complete Picard Vessiot Closure* (`arXiv:2203.00705v1`),
Section 5 (`\label{S:intchar}`, lines 387--637):
- Theorem 2 (`\label{T:FGeqIPV}`, lines 411--459):
  `exists_ipvSubfield_of_diffAdjoin_finset`, `exists_ipvSubfield_of_fg_completePVClosure`,
  `exists_diffAlgHom_completePVClosure_of_isIPV`,
  `exists_diffAlgHom_completePVClosure_of_le_isIPV`.
- Theorem 3 (`\label{T:eqLIPV}`, lines 498--540):
  `exists_lipvSubfield_of_completePVClosure`,
  `exists_diffAlgHom_completePVClosure_extends_of_isLIPV`,
  `exists_diffAlgHom_completePVClosure_of_isLIPV`,
  `exists_diffAlgHom_completePVClosure_of_le_isLIPV`.
- Proposition 1 (`\label{P:isoTOauto}`, lines 558--578):
  `surjective_of_diffAlgHom_completePVClosure`, `diffGalOfDiffAlgHom`,
  `exists_diffGal_extends_of_isLIPVSubfield_equiv`.
- Theorem 4 (`\label{T:normal=>normal}`, lines 581--614):
  `isNormalIntermediateField_iff_isNormalLIPV`.
- Theorem 5 (`\label{T:Fundamental}`, lines 623--636):
  `IsGaloisClosedSubgroup`, `normalLIPV_embeds_as_normalIntermediateField`,
  `diffFixedField_fixingSubgroup_of_isNormalLIPV`,
  `fundamental_normalLIPV_galoisClosed_equiv`, `fundamental_normalLIPV_galoisClosed`.
-/

public section

open scoped IntermediateField

namespace Papers.arxiv_2203_00705

universe u v

/-! ### Private helpers for differential range equivalences and single-step extensions -/

section InternalHelpers

private lemma isDifferentialIntermediateField_fieldRange {F E₁ E₂ : Type*}
    [Field F] [Field E₁] [Field E₂] [Algebra F E₁] [Algebra F E₂]
    {D₁ : Derivation ℤ E₁ E₁} {D₂ : Derivation ℤ E₂ E₂} {φ : E₁ →ₐ[F] E₂}
    (hφ : Derivation.IsDifferentialAlgHom D₁ D₂ φ) :
    φ.fieldRange.IsDifferentialIntermediateField D₂ := by
  rintro _ ⟨x, rfl⟩
  change D₂ (φ x) ∈ φ.fieldRange
  rw [← hφ x]
  exact ⟨D₁ x, rfl⟩

private noncomputable def algEquivFieldRange {F E₁ E₂ : Type*}
    [Field F] [Field E₁] [Field E₂] [Algebra F E₁] [Algebra F E₂]
    (φ : E₁ →ₐ[F] E₂) : E₁ ≃ₐ[F] φ.fieldRange :=
  { RingEquiv.ofBijective
      (φ.toRingHom.codRestrict φ.fieldRange.toSubring fun x => ⟨x, rfl⟩)
      ⟨fun _ _ h => φ.injective (congrArg Subtype.val h),
       fun ⟨_, x, hx⟩ => ⟨x, Subtype.ext hx⟩⟩ with
    commutes' := fun f => Subtype.ext (φ.commutes f) }

private lemma algEquivFieldRange_isDifferential {F E₁ E₂ : Type*}
    [Field F] [Field E₁] [Field E₂] [Algebra F E₁] [Algebra F E₂]
    {D₁ : Derivation ℤ E₁ E₁} {D₂ : Derivation ℤ E₂ E₂} {φ : E₁ →ₐ[F] E₂}
    (hφ : Derivation.IsDifferentialAlgHom D₁ D₂ φ) :
    Derivation.IsDifferentialAlgEquiv D₁
      (isDifferentialIntermediateField_fieldRange hφ).restrictDerivation
      (algEquivFieldRange φ) := fun x =>
  Subtype.ext (hφ x)

private lemma exists_diffAlgHom_extends_of_isPVSubfieldStep {F : Type u} {E : Type v}
    [Field F] [CharZero F] [Field E] [Algebra F E]
    {D_F : Derivation ℤ F F} [IsAlgClosed D_F.constantSubfield] {D_E : Derivation ℤ E E}
    (h_ext : IsDiffExtension D_F D_E) (h_nnc : Derivation.HasNoNewConstants D_F D_E)
    {E₀ E₁ : IntermediateField F E} (hE₀ : E₀.IsDifferentialIntermediateField D_E)
    (hstep : IsPVSubfieldStep D_E E₀ E₁)
    (f₀ : E₀ →ₐ[F] CompletePVClosure.{u} D_F)
    (hf₀ : Derivation.IsDifferentialAlgHom hE₀.restrictDerivation
      (completePVClosureDeriv D_F) f₀) :
    ∃ (hE₀₁ : E₀ ≤ E₁) (hE₁ : E₁.IsDifferentialIntermediateField D_E)
      (f₁ : E₁ →ₐ[F] CompletePVClosure.{u} D_F),
      Derivation.IsDifferentialAlgHom hE₁.restrictDerivation (completePVClosureDeriv D_F) f₁ ∧
        ∀ x : E₀, f₁ (IntermediateField.inclusion hE₀₁ x) = f₀ x := by
  obtain ⟨hE₀₁, hE₀', hE₁, hPV⟩ := isPVSubfieldStep_iff.mp hstep
  let _ : Algebra E₀ E₁ := (IntermediateField.inclusion hE₀₁).toRingHom.toAlgebra
  obtain ⟨n, a, ha⟩ := isPicardVessiotExt_iff.mp hPV
  let M₀ : IntermediateField F (CompletePVClosure.{u} D_F) := f₀.fieldRange
  have hM₀ : M₀.IsDifferentialIntermediateField (completePVClosureDeriv D_F) :=
    isDifferentialIntermediateField_fieldRange hf₀
  let e₀ : E₀ ≃ₐ[F] M₀ := algEquivFieldRange f₀
  have he₀ : Derivation.IsDifferentialAlgEquiv hE₀.restrictDerivation
      hM₀.restrictDerivation e₀ :=
    algEquivFieldRange_isDifferential hf₀
  let a' : Fin n → M₀ := fun j => e₀ (a j)
  obtain ⟨M₁, hM₀₁, hM₁, -, hPV_M⟩ := exists_isPVSubfieldStep_of_completePVClosure M₀ hM₀ a'
  let _ : Algebra M₀ M₁ := (IntermediateField.inclusion hM₀₁).toRingHom.toAlgebra
  have : CharZero E₀ := charZero_of_injective_algebraMap (algebraMap F E₀).injective
  have hE₀_nnc : Derivation.HasNoNewConstants D_F hE₀.restrictDerivation :=
    (hasNoNewConstants_of_tower (isDiffExtension_restrictDerivation_left h_ext hE₀)
      (isDiffExtension_restrictDerivation_right hE₀) h_nnc).1
  have : IsAlgClosed hE₀.restrictDerivation.constantSubfield :=
    isAlgClosed_constantSubfield_of_hasNoNewConstants
      (isDiffExtension_restrictDerivation_left h_ext hE₀) hE₀_nnc
  obtain ⟨φ, hφ_diff, hφ_base⟩ :=
    exists_ringEquiv_of_isPicardVessiotExtFor e₀.toRingEquiv
      (fun x => he₀ x) rfl ha hPV_M
  let f₁ : E₁ →ₐ[F] CompletePVClosure.{u} D_F :=
    { M₁.subtype.comp φ.toRingHom with
      commutes' := fun f => by
        change (φ (algebraMap F E₁ f) : CompletePVClosure D_F) =
          algebraMap F (CompletePVClosure D_F) f
        have hf_eq : algebraMap F E₁ f = algebraMap E₀ E₁ (algebraMap F E₀ f) := rfl
        rw [hf_eq, hφ_base]
        have hM_eq : ((algebraMap M₀ M₁ (e₀.toRingEquiv (algebraMap F E₀ f)) : M₁) :
            CompletePVClosure D_F) = (e₀ (algebraMap F E₀ f) : CompletePVClosure D_F) := rfl
        rw [hM_eq, e₀.commutes]
        rfl }
  have hf₁_diff : Derivation.IsDifferentialAlgHom hE₁.restrictDerivation
      (completePVClosureDeriv D_F) f₁ := fun x => by
    change (φ (hE₁.restrictDerivation x) : CompletePVClosure D_F) =
      completePVClosureDeriv D_F (φ x : CompletePVClosure D_F)
    rw [hφ_diff x,
      IntermediateField.IsDifferentialIntermediateField.coe_restrictDerivation_apply]
  have hf₁_ext : ∀ x : E₀, f₁ (IntermediateField.inclusion hE₀₁ x) = f₀ x := fun x => by
    change (φ (algebraMap E₀ E₁ x) : CompletePVClosure D_F) = f₀ x
    rw [hφ_base x]
    rfl
  exact ⟨hE₀₁, hE₁, f₁, hf₁_diff, hf₁_ext⟩

private noncomputable def botToCompletePVClosureAlgHom {F : Type u} {E : Type v}
    [Field F] [CharZero F] [Field E] [Algebra F E]
    {D_F : Derivation ℤ F F} [IsAlgClosed D_F.constantSubfield] :
    (⊥ : IntermediateField F E) →ₐ[F] CompletePVClosure.{u} D_F :=
  (Algebra.ofId F (CompletePVClosure.{u} D_F)).comp
    (IntermediateField.botEquiv F E).toAlgHom

private lemma botToCompletePVClosureAlgHom_isDifferential {F : Type u} {E : Type v}
    [Field F] [CharZero F] [Field E] [Algebra F E]
    {D_F : Derivation ℤ F F} [IsAlgClosed D_F.constantSubfield] {D_E : Derivation ℤ E E}
    (h_ext : IsDiffExtension D_F D_E) :
    Derivation.IsDifferentialAlgHom
      (IntermediateField.isDifferentialIntermediateField_bot h_ext).restrictDerivation
      (completePVClosureDeriv D_F) (botToCompletePVClosureAlgHom (D_F := D_F) (E := E)) := by
  intro x
  obtain ⟨f, hf⟩ := IntermediateField.mem_bot.mp x.2
  have hx : x = algebraMap F (⊥ : IntermediateField F E) f := Subtype.ext hf.symm
  subst hx
  have hderiv : (IntermediateField.isDifferentialIntermediateField_bot h_ext).restrictDerivation
      (algebraMap F (⊥ : IntermediateField F E) f) =
      algebraMap F (⊥ : IntermediateField F E) (D_F f) := Subtype.ext (h_ext f)
  rw [hderiv, AlgHom.commutes, AlgHom.commutes]
  exact (isDiffExtension_completePVClosure D_F f).symm

end InternalHelpers

/-! ### Part 1: Theorem 2 (`\label{T:FGeqIPV}`), finitely generated subfields and IPV embeddings -/

section TheoremFGeqIPV

/-- Every differential subfield of `CompletePVClosure D_F` generated over `F` by a finite subset
`X` is contained in an iterated Picard--Vessiot subfield `M ≤ CompletePVClosure D_F`. -/
theorem exists_ipvSubfield_of_diffAdjoin_finset {F : Type u} [Field F] [CharZero F]
    (D_F : Derivation ℤ F F) [IsAlgClosed D_F.constantSubfield]
    (X : Finset (CompletePVClosure D_F)) :
    ∃ M : IntermediateField F (CompletePVClosure D_F),
      IsIPVSubfield D_F (completePVClosureDeriv D_F) M ∧
        diffAdjoin F (completePVClosureDeriv D_F) (X : Set (CompletePVClosure D_F)) ≤ M := by
  obtain ⟨M, hM, hXM⟩ := (isLIPV_completePVClosure D_F).2 X
  exact ⟨M, hM, (diffAdjoin_le_iff hM.1).mpr hXM⟩

/-- **Theorem 2, Part 1 (`\label{T:FGeqIPV}`)**: every finitely generated differential intermediate
field `E` of `CompletePVClosure D_F` over `F` is contained in an iterated Picard--Vessiot
subfield `M` of `CompletePVClosure D_F`. -/
theorem exists_ipvSubfield_of_fg_completePVClosure {F : Type u} [Field F] [CharZero F]
    {D_F : Derivation ℤ F F} [IsAlgClosed D_F.constantSubfield]
    {E : IntermediateField F (CompletePVClosure D_F)} (hE_fg : E.FG)
    (hE_diff : E.IsDifferentialIntermediateField (completePVClosureDeriv D_F)) :
    ∃ M : IntermediateField F (CompletePVClosure D_F),
      IsIPVSubfield D_F (completePVClosureDeriv D_F) M ∧ E ≤ M := by
  obtain ⟨X, hX⟩ := hE_fg
  obtain ⟨M, hM, hdiff_le⟩ := exists_ipvSubfield_of_diffAdjoin_finset D_F X
  have hE_eq : E = diffAdjoin F (completePVClosureDeriv D_F) (X : Set (CompletePVClosure D_F)) :=
    le_antisymm
      (hX ▸ IntermediateField.adjoin_le_iff.mpr (subset_diffAdjoin _ _))
      ((diffAdjoin_le_iff hE_diff).mpr
        (hX ▸ IntermediateField.subset_adjoin F (X : Set (CompletePVClosure D_F))))
  exact ⟨M, hM, hE_eq ▸ hdiff_le⟩

/-- **Theorem 2, Part 2 (`\label{T:FGeqIPV}`)**: every iterated Picard--Vessiot extension
`(K, D_K)` of `(F, D_F)` admits a differential `F`-algebra embedding into
`CompletePVClosure.{u} D_F`. -/
theorem exists_diffAlgHom_completePVClosure_of_isIPV {F : Type u} {K : Type v}
    [Field F] [CharZero F] [Field K] [Algebra F K]
    {D_F : Derivation ℤ F F} [IsAlgClosed D_F.constantSubfield] {D_K : Derivation ℤ K K}
    (hIPV : IsIPV D_F D_K) :
    ∃ φ : K →ₐ[F] CompletePVClosure.{u} D_F,
      Derivation.IsDifferentialAlgHom D_K (completePVClosureDeriv D_F) φ := by
  have h_nnc := hIPV.hasNoNewConstants
  obtain ⟨h_ext, n, T, htower⟩ := isIPV_iff.mp hIPV
  obtain ⟨_, hT0, hTlast, hsteps⟩ := isIPVDefiningTower_iff.mp htower
  have hstage : ∀ (k : ℕ) (hk : k ≤ n),
      ∃ (hTk : (T ⟨k, Nat.lt_succ_of_le hk⟩).IsDifferentialIntermediateField D_K)
        (fk : T ⟨k, Nat.lt_succ_of_le hk⟩ →ₐ[F] CompletePVClosure.{u} D_F),
        Derivation.IsDifferentialAlgHom hTk.restrictDerivation
          (completePVClosureDeriv D_F) fk := by
    intro k
    induction k with
    | zero =>
      intro hk
      have hT0_eq : T ⟨0, Nat.lt_succ_of_le hk⟩ = ⊥ := hT0
      have h0 : (T ⟨0, Nat.lt_succ_of_le hk⟩).IsDifferentialIntermediateField D_K := by
        rw [hT0_eq]
        exact IntermediateField.isDifferentialIntermediateField_bot h_ext
      let eq0 : T ⟨0, Nat.lt_succ_of_le hk⟩ ≃ₐ[F] (⊥ : IntermediateField F K) :=
        IntermediateField.equivOfEq hT0_eq
      let f0 : T ⟨0, Nat.lt_succ_of_le hk⟩ →ₐ[F] CompletePVClosure.{u} D_F :=
        (botToCompletePVClosureAlgHom (D_F := D_F) (E := K)).comp eq0.toAlgHom
      refine ⟨h0, f0, fun x => ?_⟩
      change botToCompletePVClosureAlgHom (eq0 (h0.restrictDerivation x)) =
        completePVClosureDeriv D_F (botToCompletePVClosureAlgHom (eq0 x))
      have hderiv : eq0 (h0.restrictDerivation x) =
          (IntermediateField.isDifferentialIntermediateField_bot h_ext).restrictDerivation
            (eq0 x) :=
        Subtype.ext rfl
      rw [hderiv]
      exact botToCompletePVClosureAlgHom_isDifferential (D_F := D_F) h_ext (eq0 x)
    | succ k ih =>
      intro hk
      obtain ⟨hTk, fk, hfk⟩ := ih (Nat.le_of_succ_le hk)
      obtain ⟨_, hTsucc, fsucc, hfsucc, _⟩ :=
        exists_diffAlgHom_extends_of_isPVSubfieldStep h_ext h_nnc hTk (hsteps ⟨k, hk⟩) fk hfk
      exact ⟨hTsucc, fsucc, hfsucc⟩
  obtain ⟨hTn, fn, hfn⟩ := hstage n le_rfl
  have hTn_eq : T ⟨n, Nat.lt_succ_of_le le_rfl⟩ = ⊤ := hTlast
  let eqTop : K ≃ₐ[F] T ⟨n, Nat.lt_succ_of_le le_rfl⟩ :=
    (IntermediateField.topEquiv (F := F) (E := K)).symm.trans
      (IntermediateField.equivOfEq hTn_eq.symm)
  let φ : K →ₐ[F] CompletePVClosure.{u} D_F := fn.comp eqTop.toAlgHom
  refine ⟨φ, fun x => ?_⟩
  change fn (eqTop (D_K x)) = completePVClosureDeriv D_F (fn (eqTop x))
  have hderiv : eqTop (D_K x) = hTn.restrictDerivation (eqTop x) := Subtype.ext rfl
  rw [hderiv]
  exact hfn (eqTop x)

/-- **Theorem 2, Converse for Subfields (`\label{T:FGeqIPV}`)**: every differential intermediate
field `E` of an iterated Picard--Vessiot extension `(K, D_K)` over `(F, D_F)` admits a
differential `F`-algebra embedding into `CompletePVClosure.{u} D_F`. -/
theorem exists_diffAlgHom_completePVClosure_of_le_isIPV {F : Type u} {K : Type v}
    [Field F] [CharZero F] [Field K] [Algebra F K]
    {D_F : Derivation ℤ F F} [IsAlgClosed D_F.constantSubfield] {D_K : Derivation ℤ K K}
    (hIPV : IsIPV D_F D_K)
    (E : IntermediateField F K) (hE : E.IsDifferentialIntermediateField D_K) :
    ∃ φ : E →ₐ[F] CompletePVClosure.{u} D_F,
      Derivation.IsDifferentialAlgHom hE.restrictDerivation (completePVClosureDeriv D_F) φ := by
  obtain ⟨ψ, hψ⟩ := exists_diffAlgHom_completePVClosure_of_isIPV hIPV
  have hval : Derivation.IsDifferentialAlgHom hE.restrictDerivation D_K E.val := fun x =>
    IntermediateField.IsDifferentialIntermediateField.coe_restrictDerivation_apply hE x
  exact ⟨ψ.comp E.val, hψ.comp hval⟩

end TheoremFGeqIPV

/-! ### Part 2: Theorem 3 (`\label{T:eqLIPV}`) and the LIPV Extension Lemma -/

section TheoremEqLIPV

/-- `⊤ : IntermediateField F (CompletePVClosure D_F)` is a LIPV subfield of
`CompletePVClosure D_F`. -/
theorem isLIPVSubfield_top_completePVClosure {F : Type u} [Field F] [CharZero F]
    (D_F : Derivation ℤ F F) [IsAlgClosed D_F.constantSubfield] :
    IsLIPVSubfield D_F (completePVClosureDeriv D_F) ⊤ := by
  refine ⟨IntermediateField.isDifferentialIntermediateField_top _, ?_⟩
  exact isLIPV_of_diffAlgEquiv (IntermediateField.topEquiv (F := F)).symm
    (fun _ => rfl) (isLIPV_completePVClosure D_F)

/-- **Theorem 3, Part 1 (`\label{T:eqLIPV}`)**: every differential intermediate field `E` of
`CompletePVClosure D_F` over `F` is contained in a locally iterated Picard--Vessiot subfield `M`
of `CompletePVClosure D_F` (constructed as the compositum of IPV subfields covering finite
subsets of `E`). -/
theorem exists_lipvSubfield_of_completePVClosure {F : Type u} [Field F] [CharZero F]
    {D_F : Derivation ℤ F F} [IsAlgClosed D_F.constantSubfield]
    (E : IntermediateField F (CompletePVClosure D_F))
    (hE : E.IsDifferentialIntermediateField (completePVClosureDeriv D_F)) :
    ∃ M : IntermediateField F (CompletePVClosure D_F),
      IsLIPVSubfield D_F (completePVClosureDeriv D_F) M ∧ E ≤ M := by
  classical
  let ℐ : Set (IntermediateField F (CompletePVClosure D_F)) :=
    {N | IsIPVSubfield D_F (completePVClosureDeriv D_F) N ∧
      ∃ K : IntermediateField F (CompletePVClosure D_F),
        K ≤ E ∧ K ≤ N ∧ ∃ x ∈ E, x ∈ K}
  have hℐ : ∀ N ∈ ℐ, IsLIPVSubfield D_F (completePVClosureDeriv D_F) N :=
    fun _ hN => hN.1.isLIPVSubfield
  refine ⟨sSup ℐ, isLIPVSubfield_sSup (isDiffExtension_completePVClosure D_F)
    (hasNoNewConstants_completePVClosure D_F) hℐ, fun x hx => ?_⟩
  let K := diffAdjoin F (completePVClosureDeriv D_F) ({x} : Set (CompletePVClosure D_F))
  have hKE : K ≤ E := (diffAdjoin_le_iff hE).mpr (Set.singleton_subset_iff.mpr hx)
  obtain ⟨N, hN_IPV, hKN⟩ := exists_ipvSubfield_of_diffAdjoin_finset D_F {x}
  rw [Finset.coe_singleton] at hKN
  have hxK : x ∈ K :=
    subset_diffAdjoin (completePVClosureDeriv D_F) _ (Set.mem_singleton x)
  have hN_mem : N ∈ ℐ := ⟨hN_IPV, K, hKE, hKN, x, hx, hxK⟩
  exact le_sSup hN_mem (hKN hxK)

private structure PartialLIPVExt {F : Type u} {E : Type v}
    [Field F] [CharZero F] [Field E] [Algebra F E]
    {D_F : Derivation ℤ F F} [IsAlgClosed D_F.constantSubfield] (D_E : Derivation ℤ E E)
    (E₀ : IntermediateField F E) (f₀ : E₀ →ₐ[F] CompletePVClosure.{u} D_F) :
    Type (max u v) where
  sub : IntermediateField F E
  le_sub : E₀ ≤ sub
  diff : sub.IsDifferentialIntermediateField D_E
  hom : sub →ₐ[F] CompletePVClosure.{u} D_F
  hom_diff : Derivation.IsDifferentialAlgHom diff.restrictDerivation
    (completePVClosureDeriv D_F) hom
  hom_ext : ∀ x : E₀, hom (IntermediateField.inclusion le_sub x) = f₀ x

private instance instPartialOrderPartialLIPVExt {F : Type u} {E : Type v}
    [Field F] [CharZero F] [Field E] [Algebra F E]
    {D_F : Derivation ℤ F F} [IsAlgClosed D_F.constantSubfield] (D_E : Derivation ℤ E E)
    (E₀ : IntermediateField F E) (f₀ : E₀ →ₐ[F] CompletePVClosure.{u} D_F) :
    PartialOrder (PartialLIPVExt D_E E₀ f₀) where
  le p q := ∃ h : p.sub ≤ q.sub, ∀ x : p.sub, q.hom (IntermediateField.inclusion h x) = p.hom x
  le_refl p := ⟨le_rfl, fun _ => rfl⟩
  le_trans p q r hpq hqr :=
    ⟨hpq.1.trans hqr.1, fun x => (hqr.2 (IntermediateField.inclusion hpq.1 x)).trans (hpq.2 x)⟩
  le_antisymm p q hpq hqp := by
    have hsub : p.sub = q.sub := le_antisymm hpq.1 hqp.1
    cases p with
    | mk sub₁ le₁ diff₁ hom₁ hd₁ he₁ =>
      cases q with
      | mk sub₂ le₂ diff₂ hom₂ hd₂ he₂ =>
        dsimp only at hsub hpq hqp
        subst hsub
        congr
        ext x
        exact (hpq.2 x).symm

/-- **Extension Lemma for LIPV Extensions** (`main.tex` lines 532--540): given a locally
iterated Picard--Vessiot extension `(E, D_E)` of `(F, D_F)`, any differential `F`-algebra
embedding `f₀ : E₀ →ₐ[F] CompletePVClosure D_F` from a differential intermediate field `E₀` of
`E` extends to a differential `F`-algebra embedding `f : E →ₐ[F] CompletePVClosure D_F`. -/
theorem exists_diffAlgHom_completePVClosure_extends_of_isLIPV {F : Type u} {E : Type v}
    [Field F] [CharZero F] [Field E] [Algebra F E]
    {D_F : Derivation ℤ F F} [IsAlgClosed D_F.constantSubfield]
    {D_E : Derivation ℤ E E} (hLIPV : IsLIPV D_F D_E)
    {E₀ : IntermediateField F E} (hE₀ : E₀.IsDifferentialIntermediateField D_E)
    (f₀ : E₀ →ₐ[F] CompletePVClosure.{u} D_F)
    (hf₀ : Derivation.IsDifferentialAlgHom hE₀.restrictDerivation
      (completePVClosureDeriv D_F) f₀) :
    ∃ f : E →ₐ[F] CompletePVClosure.{u} D_F,
      Derivation.IsDifferentialAlgHom D_E (completePVClosureDeriv D_F) f ∧
        ∀ x : E₀, f x.1 = f₀ x := by
  classical
  have h_nnc : Derivation.HasNoNewConstants D_F D_E := hLIPV.hasNoNewConstants
  let base : PartialLIPVExt D_E E₀ f₀ :=
    ⟨E₀, le_rfl, hE₀, f₀, hf₀, fun _ => rfl⟩
  have hex_ub : ∀ C : Set (PartialLIPVExt D_E E₀ f₀), IsChain (· ≤ ·) C → BddAbove C := by
    intro C hC
    by_cases hne : C.Nonempty
    · obtain ⟨p₀, hp₀⟩ := hne
      let U : IntermediateField F E :=
        { carrier := {x : E | ∃ p ∈ C, x ∈ p.sub}
          zero_mem' := ⟨p₀, hp₀, p₀.sub.zero_mem⟩
          one_mem' := ⟨p₀, hp₀, p₀.sub.one_mem⟩
          add_mem' := fun {x y} ⟨p, hp, hx⟩ ⟨q, hq, hy⟩ => by
            rcases hC.total hp hq with hpq | hqp
            · exact ⟨q, hq, q.sub.add_mem (hpq.1 hx) hy⟩
            · exact ⟨p, hp, p.sub.add_mem hx (hqp.1 hy)⟩
          mul_mem' := fun {x y} ⟨p, hp, hx⟩ ⟨q, hq, hy⟩ => by
            rcases hC.total hp hq with hpq | hqp
            · exact ⟨q, hq, q.sub.mul_mem (hpq.1 hx) hy⟩
            · exact ⟨p, hp, p.sub.mul_mem hx (hqp.1 hy)⟩
          inv_mem' := fun {x} ⟨p, hp, hx⟩ => ⟨p, hp, p.sub.inv_mem hx⟩
          algebraMap_mem' := fun f => ⟨p₀, hp₀, p₀.sub.algebraMap_mem f⟩ }
      have hE₀_U : E₀ ≤ U := fun x hx => ⟨p₀, hp₀, p₀.le_sub hx⟩
      have hU_diff : U.IsDifferentialIntermediateField D_E :=
        fun _ ⟨p, hp, hx⟩ => ⟨p, hp, p.diff hx⟩
      have hchoose_eq : ∀ {x : U} {p q : PartialLIPVExt D_E E₀ f₀},
          p ∈ C → q ∈ C → (hx : x.1 ∈ p.sub) → (hy : x.1 ∈ q.sub) →
          p.hom ⟨x.1, hx⟩ = q.hom ⟨x.1, hy⟩ := by
        intro x p q hp hq hx hy
        rcases hC.total hp hq with hpq | hqp
        · exact (hpq.2 ⟨x.1, hx⟩).symm
        · exact hqp.2 ⟨x.1, hy⟩
      let homU_fun : U → CompletePVClosure.{u} D_F :=
        fun x => x.2.choose.hom ⟨x.1, x.2.choose_spec.2⟩
      have homU_eval : ∀ (x : U) {p : PartialLIPVExt D_E E₀ f₀} (hp : p ∈ C)
          (hx : x.1 ∈ p.sub), homU_fun x = p.hom ⟨x.1, hx⟩ := fun x p hp hx =>
        hchoose_eq x.2.choose_spec.1 hp x.2.choose_spec.2 hx
      let homU : U →ₐ[F] CompletePVClosure.{u} D_F :=
        { toFun := homU_fun
          map_one' := by
            rw [homU_eval (1 : U) hp₀ p₀.sub.one_mem]
            change p₀.hom 1 = 1
            exact map_one p₀.hom
          map_mul' := fun x y => by
            obtain ⟨px, hpx, hx⟩ := x.2
            obtain ⟨py, hpy, hy⟩ := y.2
            rcases hC.total hpx hpy with hpq | hqp
            · rw [homU_eval (x * y) hpy (py.sub.mul_mem (hpq.1 hx) hy),
                homU_eval x hpy (hpq.1 hx), homU_eval y hpy hy]
              exact map_mul py.hom ⟨x.1, hpq.1 hx⟩ ⟨y.1, hy⟩
            · rw [homU_eval (x * y) hpx (px.sub.mul_mem hx (hqp.1 hy)),
                homU_eval x hpx hx, homU_eval y hpx (hqp.1 hy)]
              exact map_mul px.hom ⟨x.1, hx⟩ ⟨y.1, hqp.1 hy⟩
          map_zero' := by
            rw [homU_eval (0 : U) hp₀ p₀.sub.zero_mem]
            change p₀.hom 0 = 0
            exact map_zero p₀.hom
          map_add' := fun x y => by
            obtain ⟨px, hpx, hx⟩ := x.2
            obtain ⟨py, hpy, hy⟩ := y.2
            rcases hC.total hpx hpy with hpq | hqp
            · rw [homU_eval (x + y) hpy (py.sub.add_mem (hpq.1 hx) hy),
                homU_eval x hpy (hpq.1 hx), homU_eval y hpy hy]
              exact map_add py.hom ⟨x.1, hpq.1 hx⟩ ⟨y.1, hy⟩
            · rw [homU_eval (x + y) hpx (px.sub.add_mem hx (hqp.1 hy)),
                homU_eval x hpx hx, homU_eval y hpx (hqp.1 hy)]
              exact map_add px.hom ⟨x.1, hx⟩ ⟨y.1, hqp.1 hy⟩
          commutes' := fun f => by
            rw [homU_eval (algebraMap F U f) hp₀ (p₀.sub.algebraMap_mem f)]
            exact p₀.hom.commutes f }
      have hU_hom_diff : Derivation.IsDifferentialAlgHom hU_diff.restrictDerivation
          (completePVClosureDeriv D_F) homU := fun x => by
        obtain ⟨p, hp, hx⟩ := x.2
        change homU_fun (hU_diff.restrictDerivation x) =
          completePVClosureDeriv D_F (homU_fun x)
        rw [homU_eval (hU_diff.restrictDerivation x) hp (p.diff hx), homU_eval x hp hx]
        exact p.hom_diff ⟨x.1, hx⟩
      have hU_ext : ∀ x : E₀, homU (IntermediateField.inclusion hE₀_U x) = f₀ x := fun x => by
        change homU_fun (IntermediateField.inclusion hE₀_U x) = f₀ x
        rw [homU_eval _ hp₀ (p₀.le_sub x.2)]
        exact p₀.hom_ext x
      exact ⟨⟨U, hE₀_U, hU_diff, homU, hU_hom_diff, hU_ext⟩, fun p hp =>
        ⟨fun _ hx => ⟨p, hp, hx⟩, fun x => homU_eval _ hp x.2⟩⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      subst hne
      exact ⟨base, fun _ h => (Set.notMem_empty _ h).elim⟩
  obtain ⟨m, hm⟩ := zorn_le hex_ub
  have hm_top : m.sub = ⊤ := by
    by_contra hne
    have hex_a : ∃ a : E, a ∉ m.sub := by
      by_contra hall
      push Not at hall
      exact hne (eq_top_iff.mpr fun a _ => hall a)
    obtain ⟨a, ha_not⟩ := hex_a
    obtain ⟨K, hK_IPV, haK⟩ := hLIPV.2 {a}
    obtain ⟨_, n, T, hT0, hTlast, hsteps⟩ :=
      (isIPVSubfield_iff_exists_ambient_tower hLIPV.1).mp hK_IPV
    have hnot_last : ¬ (T (Fin.last n) ≤ m.sub) := fun hle =>
      ha_not (hle (hTlast ▸ haK (Finset.mem_coe.mpr (Finset.mem_singleton_self a))))
    have hex_step : ∃ i : Fin n, T i.castSucc ≤ m.sub ∧ ¬ (T i.succ ≤ m.sub) := by
      by_contra hnone
      push Not at hnone
      have hall_k : ∀ (k : ℕ) (hk : k ≤ n), T ⟨k, Nat.lt_succ_of_le hk⟩ ≤ m.sub := fun k => by
        induction k with
        | zero =>
          intro hk
          change T 0 ≤ m.sub
          rw [hT0]
          exact bot_le
        | succ k ih =>
          intro hk
          exact hnone ⟨k, hk⟩ (ih (Nat.le_of_succ_le hk))
      exact hnot_last (hall_k n le_rfl)
    obtain ⟨i, hi_le, hi_not⟩ := hex_step
    have hsup_eq : m.sub ⊔ T i.castSucc = m.sub := sup_of_le_left hi_le
    have hstep_base : IsPVSubfieldStep D_E m.sub (m.sub ⊔ T i.succ) := by
      nth_rw 1 [← hsup_eq]
      exact isPVStep_sup_baseChange hLIPV.1 h_nnc m.diff (hsteps i)
    obtain ⟨h_le1, hE1_diff, f₁, hf₁_diff, hf₁_ext⟩ :=
      exists_diffAlgHom_extends_of_isPVSubfieldStep hLIPV.1 h_nnc m.diff hstep_base m.hom
        m.hom_diff
    let m' : PartialLIPVExt D_E E₀ f₀ :=
      ⟨m.sub ⊔ T i.succ, m.le_sub.trans h_le1, hE1_diff, f₁, hf₁_diff, fun x =>
        (hf₁_ext (IntermediateField.inclusion m.le_sub x)).trans (m.hom_ext x)⟩
    have hm_le : m' ≤ m := hm (b := m') ⟨h_le1, hf₁_ext⟩
    exact hi_not (le_sup_right.trans hm_le.1)
  let eqTop : E ≃ₐ[F] m.sub :=
    (IntermediateField.topEquiv (F := F) (E := E)).symm.trans
      (IntermediateField.equivOfEq hm_top.symm)
  let f : E →ₐ[F] CompletePVClosure.{u} D_F := m.hom.comp eqTop.toAlgHom
  refine ⟨f, fun x => ?_, fun x => ?_⟩
  · change m.hom (eqTop (D_E x)) = completePVClosureDeriv D_F (m.hom (eqTop x))
    have hderiv : eqTop (D_E x) = m.diff.restrictDerivation (eqTop x) := Subtype.ext rfl
    rw [hderiv]
    exact m.hom_diff (eqTop x)
  · have hinc : eqTop x.1 = IntermediateField.inclusion m.le_sub x := Subtype.ext rfl
    change m.hom (eqTop x.1) = f₀ x
    rw [hinc]
    exact m.hom_ext x

/-- **Theorem 3, Part 2 (`\label{T:eqLIPV}`)**: every locally iterated Picard--Vessiot extension
`(E, D_E)` of `(F, D_F)` admits a differential `F`-algebra embedding into
`CompletePVClosure.{u} D_F`. -/
theorem exists_diffAlgHom_completePVClosure_of_isLIPV {F : Type u} {E : Type v}
    [Field F] [CharZero F] [Field E] [Algebra F E]
    {D_F : Derivation ℤ F F} [IsAlgClosed D_F.constantSubfield]
    {D_E : Derivation ℤ E E} (hLIPV : IsLIPV D_F D_E) :
    ∃ f : E →ₐ[F] CompletePVClosure.{u} D_F,
      Derivation.IsDifferentialAlgHom D_E (completePVClosureDeriv D_F) f := by
  obtain ⟨f, hf, _⟩ := exists_diffAlgHom_completePVClosure_extends_of_isLIPV hLIPV
    (IntermediateField.isDifferentialIntermediateField_bot hLIPV.1)
    (botToCompletePVClosureAlgHom (D_F := D_F) (E := E))
    (botToCompletePVClosureAlgHom_isDifferential (D_F := D_F) hLIPV.1)
  exact ⟨f, hf⟩

/-- **Theorem 3, Converse for Subfields (`\label{T:eqLIPV}`)**: every differential intermediate
field `E` of a locally iterated Picard--Vessiot extension `(K, D_K)` over `(F, D_F)` admits a
differential `F`-algebra embedding into `CompletePVClosure.{u} D_F`. -/
theorem exists_diffAlgHom_completePVClosure_of_le_isLIPV {F : Type u} {K : Type v}
    [Field F] [CharZero F] [Field K] [Algebra F K]
    {D_F : Derivation ℤ F F} [IsAlgClosed D_F.constantSubfield]
    {D_K : Derivation ℤ K K} (hLIPV : IsLIPV D_F D_K)
    (E : IntermediateField F K) (hE : E.IsDifferentialIntermediateField D_K) :
    ∃ f : E →ₐ[F] CompletePVClosure.{u} D_F,
      Derivation.IsDifferentialAlgHom hE.restrictDerivation (completePVClosureDeriv D_F) f := by
  obtain ⟨ψ, hψ⟩ := exists_diffAlgHom_completePVClosure_of_isLIPV hLIPV
  have hval : Derivation.IsDifferentialAlgHom hE.restrictDerivation D_K E.val := fun x =>
    IntermediateField.IsDifferentialIntermediateField.coe_restrictDerivation_apply hE x
  exact ⟨ψ.comp E.val, hψ.comp hval⟩

end TheoremEqLIPV

/-! ### Part 3: Proposition 1 (`\label{P:isoTOauto}`), endomorphism surjectivity and LIPV lifts -/

section PropositionIsoToAuto

/-- Every differential `F`-algebra endomorphism `σ : CompletePVClosure D_F →ₐ[F]
CompletePVClosure D_F` is surjective (`main.tex` lines 565--573). -/
theorem surjective_of_diffAlgHom_completePVClosure {F : Type u} [Field F] [CharZero F]
    {D_F : Derivation ℤ F F} [IsAlgClosed D_F.constantSubfield]
    (σ : CompletePVClosure D_F →ₐ[F] CompletePVClosure D_F)
    (hσ : Derivation.IsDifferentialAlgHom (completePVClosureDeriv D_F)
      (completePVClosureDeriv D_F) σ) :
    Function.Surjective σ := by
  by_contra hnsurj
  let E₀ : IntermediateField F (CompletePVClosure D_F) := σ.fieldRange
  have hE₀ : E₀.IsDifferentialIntermediateField (completePVClosureDeriv D_F) :=
    isDifferentialIntermediateField_fieldRange hσ
  let eσ : CompletePVClosure D_F ≃ₐ[F] E₀ := algEquivFieldRange σ
  have heσ : Derivation.IsDifferentialAlgEquiv (completePVClosureDeriv D_F)
      hE₀.restrictDerivation eσ :=
    algEquivFieldRange_isDifferential hσ
  let f₀ : E₀ →ₐ[F] CompletePVClosure D_F := eσ.symm.toAlgHom
  have hf₀ : Derivation.IsDifferentialAlgHom hE₀.restrictDerivation
      (completePVClosureDeriv D_F) f₀ := heσ.symm.toAlgHom
  obtain ⟨f₁, _, hf₁_ext⟩ := exists_diffAlgHom_completePVClosure_extends_of_isLIPV
    (isLIPV_completePVClosure D_F) hE₀ f₀ hf₀
  have hex_y : ∃ y : CompletePVClosure D_F, ∀ z, σ z ≠ y := by
    by_contra hall
    push Not at hall
    exact hnsurj hall
  obtain ⟨y, hy_not⟩ := hex_y
  let x : CompletePVClosure D_F := σ (f₁ y)
  have hyx_ne : y - x ≠ 0 := fun h0 =>
    hy_not (f₁ y) (sub_eq_zero.mp h0).symm
  have hf₁_x : f₁ x = f₁ y := by
    have hx_mem : x ∈ E₀ := ⟨f₁ y, rfl⟩
    change f₁ (⟨x, hx_mem⟩ : E₀).1 = f₁ y
    rw [hf₁_ext ⟨x, hx_mem⟩]
    exact eσ.symm_apply_apply (f₁ y)
  have hf₁_sub : f₁ (y - x) = 0 := by
    rw [map_sub, hf₁_x, sub_self]
  exact hyx_ne (f₁.injective (hf₁_sub.trans (map_zero f₁).symm))

/-- Promotes any differential `F`-algebra endomorphism of `CompletePVClosure D_F` to an element of
`Derivation.diffGal F (completePVClosureDeriv D_F)` using
`surjective_of_diffAlgHom_completePVClosure`. -/
noncomputable def diffGalOfDiffAlgHom {F : Type u} [Field F] [CharZero F]
    {D_F : Derivation ℤ F F} [IsAlgClosed D_F.constantSubfield]
    (σ : CompletePVClosure D_F →ₐ[F] CompletePVClosure D_F)
    (hσ : Derivation.IsDifferentialAlgHom (completePVClosureDeriv D_F)
      (completePVClosureDeriv D_F) σ) :
    Derivation.diffGal F (completePVClosureDeriv D_F) :=
  ⟨AlgEquiv.ofBijective σ ⟨σ.injective, surjective_of_diffAlgHom_completePVClosure σ hσ⟩,
   fun x => hσ x⟩

/-- Evaluation formula for `diffGalOfDiffAlgHom`. -/
@[simp, grind =]
theorem coe_diffGalOfDiffAlgHom_apply {F : Type u} [Field F] [CharZero F]
    {D_F : Derivation ℤ F F} [IsAlgClosed D_F.constantSubfield]
    (σ : CompletePVClosure D_F →ₐ[F] CompletePVClosure D_F)
    (hσ : Derivation.IsDifferentialAlgHom (completePVClosureDeriv D_F)
      (completePVClosureDeriv D_F) σ)
    (x : CompletePVClosure D_F) :
    (diffGalOfDiffAlgHom σ hσ : CompletePVClosure D_F ≃ₐ[F] CompletePVClosure D_F) x = σ x := by
  rw [diffGalOfDiffAlgHom]
  rfl

/-- **Proposition 1 (`\label{P:isoTOauto}`)**: every differential `F`-algebra isomorphism
`τ : K₁ ≃ₐ[F] K₂` between locally iterated Picard--Vessiot subfields of `CompletePVClosure D_F`
extends to a differential `F`-automorphism `σ ∈ Derivation.diffGal F (completePVClosureDeriv D_F)`.
-/
theorem exists_diffGal_extends_of_isLIPVSubfield_equiv {F : Type u} [Field F] [CharZero F]
    {D_F : Derivation ℤ F F} [IsAlgClosed D_F.constantSubfield]
    {K₁ K₂ : IntermediateField F (CompletePVClosure D_F)}
    (hK₁ : IsLIPVSubfield D_F (completePVClosureDeriv D_F) K₁)
    (hK₂ : IsLIPVSubfield D_F (completePVClosureDeriv D_F) K₂)
    (τ : K₁ ≃ₐ[F] K₂)
    (hτ : Derivation.IsDifferentialAlgEquiv hK₁.1.restrictDerivation
      hK₂.1.restrictDerivation τ) :
    ∃ σ : Derivation.diffGal F (completePVClosureDeriv D_F),
      ∀ x : K₁, (σ : CompletePVClosure D_F ≃ₐ[F] CompletePVClosure D_F) x.1 = (τ x).1 := by
  let f₀ : K₁ →ₐ[F] CompletePVClosure D_F := K₂.val.comp τ.toAlgHom
  have hf₀ : Derivation.IsDifferentialAlgHom hK₁.1.restrictDerivation
      (completePVClosureDeriv D_F) f₀ := fun x => by
    change (τ (hK₁.1.restrictDerivation x)).1 = completePVClosureDeriv D_F (τ x).1
    rw [hτ x,
      IntermediateField.IsDifferentialIntermediateField.coe_restrictDerivation_apply]
  obtain ⟨σ₀, hσ₀_diff, hσ₀_ext⟩ := exists_diffAlgHom_completePVClosure_extends_of_isLIPV
    (isLIPV_completePVClosure D_F) hK₁.1 f₀ hf₀
  exact ⟨diffGalOfDiffAlgHom σ₀ hσ₀_diff, fun x => hσ₀_ext x⟩

end PropositionIsoToAuto

/-! ### Part 4: Theorem 4 (`\label{T:normal=>normal}`), equivalence of normality notions -/

section TheoremNormalEquiv

/-- **Theorem 4 (`\label{T:normal=>normal}`)**: a locally iterated Picard--Vessiot subfield `E` of
`CompletePVClosure D_F` is normal as an intermediate field (`IsNormalIntermediateField D_F E`) if
and only if it is normal as a locally iterated Picard--Vessiot extension
(`IsNormalLIPV D_F hE.1.restrictDerivation`). -/
theorem isNormalIntermediateField_iff_isNormalLIPV {F : Type u} [Field F] [CharZero F]
    {D_F : Derivation ℤ F F} [IsAlgClosed D_F.constantSubfield]
    {E : IntermediateField F (CompletePVClosure D_F)}
    (hE : IsLIPVSubfield D_F (completePVClosureDeriv D_F) E) :
    IsNormalIntermediateField D_F E ↔ IsNormalLIPV D_F hE.1.restrictDerivation := by
  constructor
  · intro hE_norm
    refine ⟨hE.2, fun K _ _ D_K hK_ext hK_nnc τ₁ τ₂ hτ₁ hτ₂ => ?_⟩
    let M₁ : IntermediateField F K := τ₁.fieldRange
    let M₂ : IntermediateField F K := τ₂.fieldRange
    have hM₁_diff : M₁.IsDifferentialIntermediateField D_K :=
      isDifferentialIntermediateField_fieldRange hτ₁
    have hM₂_diff : M₂.IsDifferentialIntermediateField D_K :=
      isDifferentialIntermediateField_fieldRange hτ₂
    have hM₁_lipv : IsLIPVSubfield D_F D_K M₁ :=
      ⟨hM₁_diff, isLIPV_of_diffAlgEquiv (algEquivFieldRange τ₁)
        (algEquivFieldRange_isDifferential hτ₁) hE.2⟩
    have hM₂_lipv : IsLIPVSubfield D_F D_K M₂ :=
      ⟨hM₂_diff, isLIPV_of_diffAlgEquiv (algEquivFieldRange τ₂)
        (algEquivFieldRange_isDifferential hτ₂) hE.2⟩
    obtain ⟨hM_diff, hM_lipv⟩ := isLIPVSubfield_sup hK_ext hK_nnc hM₁_lipv hM₂_lipv
    obtain ⟨ψ, hψ_diff⟩ := exists_diffAlgHom_completePVClosure_of_isLIPV hM_lipv
    let φ₁ : E →ₐ[F] CompletePVClosure.{u} D_F :=
      ψ.comp ((IntermediateField.inclusion (le_sup_left : M₁ ≤ M₁ ⊔ M₂)).comp
        (algEquivFieldRange τ₁).toAlgHom)
    let φ₂ : E →ₐ[F] CompletePVClosure.{u} D_F :=
      ψ.comp ((IntermediateField.inclusion (le_sup_right : M₂ ≤ M₁ ⊔ M₂)).comp
        (algEquivFieldRange τ₂).toAlgHom)
    have hφ₁_diff : Derivation.IsDifferentialAlgHom hE.1.restrictDerivation
        (completePVClosureDeriv D_F) φ₁ := fun x => by
      change ψ ⟨τ₁ (hE.1.restrictDerivation x), _⟩ =
        completePVClosureDeriv D_F (ψ ⟨τ₁ x, _⟩)
      have hd : (⟨τ₁ (hE.1.restrictDerivation x),
          (le_sup_left : M₁ ≤ M₁ ⊔ M₂) ⟨hE.1.restrictDerivation x, rfl⟩⟩ :
          (M₁ ⊔ M₂ : IntermediateField F K)) =
          hM_diff.restrictDerivation ⟨τ₁ x, (le_sup_left : M₁ ≤ M₁ ⊔ M₂) ⟨x, rfl⟩⟩ :=
        Subtype.ext (hτ₁ x)
      rw [hd]
      exact hψ_diff _
    have hφ₂_diff : Derivation.IsDifferentialAlgHom hE.1.restrictDerivation
        (completePVClosureDeriv D_F) φ₂ := fun x => by
      change ψ ⟨τ₂ (hE.1.restrictDerivation x), _⟩ =
        completePVClosureDeriv D_F (ψ ⟨τ₂ x, _⟩)
      have hd : (⟨τ₂ (hE.1.restrictDerivation x),
          (le_sup_right : M₂ ≤ M₁ ⊔ M₂) ⟨hE.1.restrictDerivation x, rfl⟩⟩ :
          (M₁ ⊔ M₂ : IntermediateField F K)) =
          hM_diff.restrictDerivation ⟨τ₂ x, (le_sup_right : M₂ ≤ M₁ ⊔ M₂) ⟨x, rfl⟩⟩ :=
        Subtype.ext (hτ₂ x)
      rw [hd]
      exact hψ_diff _
    have hφ₁_lipv : IsLIPVSubfield D_F (completePVClosureDeriv D_F) φ₁.fieldRange :=
      ⟨isDifferentialIntermediateField_fieldRange hφ₁_diff,
        isLIPV_of_diffAlgEquiv (algEquivFieldRange φ₁)
          (algEquivFieldRange_isDifferential hφ₁_diff) hE.2⟩
    have hφ₂_lipv : IsLIPVSubfield D_F (completePVClosureDeriv D_F) φ₂.fieldRange :=
      ⟨isDifferentialIntermediateField_fieldRange hφ₂_diff,
        isLIPV_of_diffAlgEquiv (algEquivFieldRange φ₂)
          (algEquivFieldRange_isDifferential hφ₂_diff) hE.2⟩
    obtain ⟨σ₁, hσ₁⟩ := exists_diffGal_extends_of_isLIPVSubfield_equiv hE hφ₁_lipv
      (algEquivFieldRange φ₁) (algEquivFieldRange_isDifferential hφ₁_diff)
    obtain ⟨σ₂, hσ₂⟩ := exists_diffGal_extends_of_isLIPVSubfield_equiv hE hφ₂_lipv
      (algEquivFieldRange φ₂) (algEquivFieldRange_isDifferential hφ₂_diff)
    have hrange₁ : φ₁.fieldRange = E := by
      refine Eq.trans ?_ (hE_norm.map_eq σ₁)
      ext z
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨x.1, x.2, hσ₁ x⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨⟨x, hx⟩, (hσ₁ ⟨x, hx⟩).symm⟩
    have hrange₂ : φ₂.fieldRange = E := by
      refine Eq.trans ?_ (hE_norm.map_eq σ₂)
      ext z
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨x.1, x.2, hσ₂ x⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨⟨x, hx⟩, (hσ₂ ⟨x, hx⟩).symm⟩
    have hφ_eq : φ₁.fieldRange = φ₂.fieldRange := hrange₁.trans hrange₂.symm
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      have hy_mem : φ₁ x ∈ φ₂.fieldRange := hφ_eq ▸ ⟨x, rfl⟩
      obtain ⟨x', hx'⟩ := hy_mem
      have hsub : (⟨τ₁ x, (le_sup_left : M₁ ≤ M₁ ⊔ M₂) ⟨x, rfl⟩⟩ :
          (M₁ ⊔ M₂ : IntermediateField F K)) =
          ⟨τ₂ x', (le_sup_right : M₂ ≤ M₁ ⊔ M₂) ⟨x', rfl⟩⟩ :=
        ψ.injective hx'.symm
      exact ⟨x', (congrArg Subtype.val hsub).symm⟩
    · rintro ⟨x, rfl⟩
      have hy_mem : φ₂ x ∈ φ₁.fieldRange := hφ_eq.symm ▸ ⟨x, rfl⟩
      obtain ⟨x', hx'⟩ := hy_mem
      have hsub : (⟨τ₂ x, (le_sup_right : M₂ ≤ M₁ ⊔ M₂) ⟨x, rfl⟩⟩ :
          (M₁ ⊔ M₂ : IntermediateField F K)) =
          ⟨τ₁ x', (le_sup_left : M₁ ≤ M₁ ⊔ M₂) ⟨x', rfl⟩⟩ :=
        ψ.injective hx'.symm
      exact ⟨x', (congrArg Subtype.val hsub).symm⟩
  · intro hnorm
    rw [isNormalIntermediateField_iff]
    refine ⟨hE.1, fun σ => ?_⟩
    let τ₁ : E →ₐ[F] CompletePVClosure.{u} D_F :=
      (σ : CompletePVClosure D_F ≃ₐ[F] CompletePVClosure D_F).toAlgHom.comp E.val
    let τ₂ : E →ₐ[F] CompletePVClosure.{u} D_F := E.val
    have hτ₁ : Derivation.IsDifferentialAlgHom hE.1.restrictDerivation
        (completePVClosureDeriv D_F) τ₁ := fun x => by
      change (σ : CompletePVClosure D_F ≃ₐ[F] CompletePVClosure D_F)
        (hE.1.restrictDerivation x).1 =
        completePVClosureDeriv D_F
          ((σ : CompletePVClosure D_F ≃ₐ[F] CompletePVClosure D_F) x.1)
      rw [IntermediateField.IsDifferentialIntermediateField.coe_restrictDerivation_apply]
      exact σ.2 x.1
    have hτ₂ : Derivation.IsDifferentialAlgHom hE.1.restrictDerivation
        (completePVClosureDeriv D_F) τ₂ := fun x =>
      IntermediateField.IsDifferentialIntermediateField.coe_restrictDerivation_apply hE.1 x
    have hrange := (isNormalLIPV_iff.mp hnorm).2 (CompletePVClosure.{u} D_F)
      (completePVClosureDeriv D_F) (isDiffExtension_completePVClosure D_F)
      (hasNoNewConstants_completePVClosure D_F) τ₁ τ₂ hτ₁ hτ₂
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hz : τ₁ ⟨x, hx⟩ ∈ τ₂.fieldRange := hrange ▸ ⟨⟨x, hx⟩, rfl⟩
      obtain ⟨y, hy⟩ := hz
      exact hy ▸ y.2
    · intro hz
      have hz' : τ₂ ⟨z, hz⟩ ∈ τ₁.fieldRange := hrange.symm ▸ ⟨⟨z, hz⟩, rfl⟩
      obtain ⟨y, hy⟩ := hz'
      exact ⟨y.1, y.2, hy⟩

end TheoremNormalEquiv

/-! ### Part 5: Theorem 5 (`\label{T:Fundamental}`), Galois-closed subgroups and semi-Galois
correspondence for normal LIPV extensions -/

section TheoremFundamentalNormalLIPV

/-! #### Galois-closed subgroups and closure properties -/

/-- A subgroup `H ≤ Derivation.diffGal F D_K` is *Galois-closed* if it equals the fixing subgroup
of its fixed field: `diffGalIntermediateFixingSubgroup D_K (diffFixedField H) = H`. -/
def IsGaloisClosedSubgroup {F K : Type*} [Field F] [Field K] [Algebra F K]
    (D_K : Derivation ℤ K K) (H : Subgroup (Derivation.diffGal F D_K)) : Prop :=
  diffGalIntermediateFixingSubgroup D_K (diffFixedField H) = H

/-- Definitional formula for `IsGaloisClosedSubgroup`. -/
theorem isGaloisClosedSubgroup_def {F K : Type*} [Field F] [Field K] [Algebra F K]
    (D_K : Derivation ℤ K K) (H : Subgroup (Derivation.diffGal F D_K)) :
    IsGaloisClosedSubgroup D_K H =
      (diffGalIntermediateFixingSubgroup D_K (diffFixedField H) = H) := by
  rw [IsGaloisClosedSubgroup]

/-- Unfolding characterization of `IsGaloisClosedSubgroup`. -/
@[simp, grind =]
theorem isGaloisClosedSubgroup_iff {F K : Type*} [Field F] [Field K] [Algebra F K]
    {D_K : Derivation ℤ K K} {H : Subgroup (Derivation.diffGal F D_K)} :
    IsGaloisClosedSubgroup D_K H ↔
      diffGalIntermediateFixingSubgroup D_K (diffFixedField H) = H := by
  rw [IsGaloisClosedSubgroup]

/-- Every subgroup `H` is contained in the fixing subgroup of its fixed field. -/
theorem le_fixingSubgroup_diffFixedField {F K : Type*} [Field F] [Field K] [Algebra F K]
    (D_K : Derivation ℤ K K) (H : Subgroup (Derivation.diffGal F D_K)) :
    H ≤ diffGalIntermediateFixingSubgroup D_K (diffFixedField H) := fun _ hσ =>
  mem_diffGalIntermediateFixingSubgroup_iff.mpr fun _ hx =>
    (mem_diffFixedField_iff.mp hx) _ hσ

/-- Every intermediate field `E` is contained in the fixed field of its fixing subgroup. -/
theorem le_diffFixedField_fixingSubgroup {F K : Type*} [Field F] [Field K] [Algebra F K]
    (D_K : Derivation ℤ K K) (E : IntermediateField F K) :
    E ≤ diffFixedField (diffGalIntermediateFixingSubgroup D_K E) := fun _ hx =>
  mem_diffFixedField_iff.mpr fun _ hσ =>
    (mem_diffGalIntermediateFixingSubgroup_iff.mp hσ) _ hx

/-- `diffGalIntermediateFixingSubgroup D_K` reverses intermediate-field inclusions. -/
theorem diffGalIntermediateFixingSubgroup_antitone {F K : Type*} [Field F] [Field K] [Algebra F K]
    (D_K : Derivation ℤ K K) :
    Antitone (diffGalIntermediateFixingSubgroup (F := F) D_K) :=
  fun _ _ hle _ hσ => mem_diffGalIntermediateFixingSubgroup_iff.mpr fun x hx =>
    (mem_diffGalIntermediateFixingSubgroup_iff.mp hσ) x (hle hx)

/-- The full group `⊤` is Galois-closed. -/
theorem isGaloisClosedSubgroup_top {F K : Type*} [Field F] [Field K] [Algebra F K]
    (D_K : Derivation ℤ K K) :
    IsGaloisClosedSubgroup D_K (⊤ : Subgroup (Derivation.diffGal F D_K)) := by
  rw [isGaloisClosedSubgroup_iff]
  exact eq_top_iff.mpr (le_fixingSubgroup_diffFixedField D_K ⊤)

/-- The trivial subgroup `⊥` is Galois-closed. -/
theorem isGaloisClosedSubgroup_bot {F K : Type*} [Field F] [Field K] [Algebra F K]
    (D_K : Derivation ℤ K K) :
    IsGaloisClosedSubgroup D_K (⊥ : Subgroup (Derivation.diffGal F D_K)) := by
  rw [isGaloisClosedSubgroup_iff, diffFixedField_bot, eq_bot_iff]
  intro σ hσ
  rw [Subgroup.mem_bot]
  apply Subtype.ext
  ext x
  exact (mem_diffGalIntermediateFixingSubgroup_iff.mp hσ) x IntermediateField.mem_top

/-- The fixing subgroup `diffGalIntermediateFixingSubgroup D_K E` of any intermediate field `E`
is Galois-closed. -/
theorem isGaloisClosedSubgroup_diffGalIntermediateFixingSubgroup {F K : Type*} [Field F]
    [Field K] [Algebra F K] (D_K : Derivation ℤ K K) (E : IntermediateField F K) :
    IsGaloisClosedSubgroup D_K (diffGalIntermediateFixingSubgroup D_K E) :=
  le_antisymm
    (diffGalIntermediateFixingSubgroup_antitone D_K (le_diffFixedField_fixingSubgroup D_K E))
    (le_fixingSubgroup_diffFixedField D_K _)

/-- Every Galois-closed subgroup is closed in the Krull topology `diffGalKrullTopology`. -/
theorem isClosed_krull_of_isGaloisClosedSubgroup {F K : Type*} [Field F] [Field K] [Algebra F K]
    {D_K : Derivation ℤ K K} {H : Subgroup (Derivation.diffGal F D_K)}
    (hH : IsGaloisClosedSubgroup D_K H) :
    @IsClosed (Derivation.diffGal F D_K) (diffGalKrullTopology D_K) (H : Set _) := by
  classical
  let _ : TopologicalSpace (Derivation.diffGal F D_K) := diffGalKrullTopology D_K
  have _ : IsTopologicalGroup (Derivation.diffGal F D_K) := isTopologicalGroup_diffGalKrull D_K
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro σ hσ
  have hnot : σ ∉ diffGalIntermediateFixingSubgroup D_K (diffFixedField H) := by
    rwa [isGaloisClosedSubgroup_iff.mp hH]
  rw [mem_diffGalIntermediateFixingSubgroup_iff] at hnot
  push Not at hnot
  obtain ⟨x, hx_fix, hx_ne⟩ := hnot
  let U := diffGalFinsetFixingSubgroup (F := F) D_K ({x} : Finset K)
  let V : Set (Derivation.diffGal F D_K) := (fun τ => σ⁻¹ * τ) ⁻¹' (U : Set _)
  refine ⟨V, ?_, (isOpen_diffGalFinsetFixingSubgroup_krull D_K {x}).preimage
      (continuous_const.mul continuous_id), ?_⟩
  · intro τ hτ hτH
    have hu : ((σ⁻¹ * τ : Derivation.diffGal F D_K) : K ≃ₐ[F] K) x = x :=
      mem_diffGalFinsetFixingSubgroup_iff.mp hτ x (Finset.mem_singleton_self x)
    have hτx : (τ : K ≃ₐ[F] K) x = x := (mem_diffFixedField_iff.mp hx_fix) τ hτH
    have hσx : (σ : K ≃ₐ[F] K) x = x := by
      have h1 : (σ⁻¹ : K ≃ₐ[F] K) ((τ : K ≃ₐ[F] K) x) = x := hu
      rw [hτx] at h1
      change (σ : K ≃ₐ[F] K).symm x = x at h1
      exact ((σ : K ≃ₐ[F] K).symm_apply_eq.mp h1).symm
    exact hx_ne hσx
  · change σ⁻¹ * σ ∈ U
    rw [inv_mul_cancel]
    exact U.one_mem

/-- Every Galois-closed subgroup of a LIPV extension `(K, D_K)` over `(F, D_F)` is closed in the
IPV-stabilizer topology `diffGalIPVTopology`. -/
theorem isClosed_ipv_of_isGaloisClosedSubgroup {F K : Type*} [Field F] [Field K] [Algebra F K]
    {D_F : Derivation ℤ F F} {D_K : Derivation ℤ K K} (hLIPV : IsLIPV D_F D_K)
    {H : Subgroup (Derivation.diffGal F D_K)} (hH : IsGaloisClosedSubgroup D_K H) :
    @IsClosed (Derivation.diffGal F D_K) (diffGalIPVTopology D_F D_K) (H : Set _) := by
  classical
  let _ : TopologicalSpace (Derivation.diffGal F D_K) := diffGalIPVTopology D_F D_K
  have _ : IsTopologicalGroup (Derivation.diffGal F D_K) := isTopologicalGroup_diffGalIPV D_F D_K
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro σ hσ
  have hnot : σ ∉ diffGalIntermediateFixingSubgroup D_K (diffFixedField H) := by
    rwa [isGaloisClosedSubgroup_iff.mp hH]
  rw [mem_diffGalIntermediateFixingSubgroup_iff] at hnot
  push Not at hnot
  obtain ⟨x, hx_fix, hx_ne⟩ := hnot
  obtain ⟨M, hM_IPV, hxM⟩ := hLIPV.2 {x}
  let U := diffGalIntermediateFixingSubgroup D_K M
  let V : Set (Derivation.diffGal F D_K) := (fun τ => σ⁻¹ * τ) ⁻¹' (U : Set _)
  refine ⟨V, ?_, (isOpen_diffGalIntermediateFixingSubgroup_ipv hM_IPV).preimage
      (continuous_const.mul continuous_id), ?_⟩
  · intro τ hτ hτH
    have hu : ((σ⁻¹ * τ : Derivation.diffGal F D_K) : K ≃ₐ[F] K) x = x :=
      mem_diffGalIntermediateFixingSubgroup_iff.mp hτ x
        (hxM (Finset.mem_coe.mpr (Finset.mem_singleton_self x)))
    have hτx : (τ : K ≃ₐ[F] K) x = x := (mem_diffFixedField_iff.mp hx_fix) τ hτH
    have hσx : (σ : K ≃ₐ[F] K) x = x := by
      have h1 : (σ⁻¹ : K ≃ₐ[F] K) ((τ : K ≃ₐ[F] K) x) = x := hu
      rw [hτx] at h1
      change (σ : K ≃ₐ[F] K).symm x = x at h1
      exact ((σ : K ≃ₐ[F] K).symm_apply_eq.mp h1).symm
    exact hx_ne hσx
  · change σ⁻¹ * σ ∈ U
    rw [inv_mul_cancel]
    exact U.one_mem

/-! #### Universe lift helper for normal LIPV extensions -/

private structure LiftCopy.{u₁, u₂} (α : Type u₁) : Type (max u₁ u₂) where
  val : α

private def liftCopyEquiv.{u₁, u₂} (α : Type u₁) : LiftCopy.{u₁, u₂} α ≃ α where
  toFun := LiftCopy.val
  invFun := LiftCopy.mk
  left_inv _ := rfl
  right_inv _ := rfl

private noncomputable instance instFieldLiftCopy.{u₁, u₂} (α : Type u₁) [Field α] :
    Field (LiftCopy.{u₁, u₂} α) :=
  (liftCopyEquiv.{u₁, u₂} α).field

private noncomputable def liftCopyRingEquiv.{u₁, u₂} (α : Type u₁) [Field α] :
    α ≃+* LiftCopy.{u₁, u₂} α :=
  (liftCopyEquiv.{u₁, u₂} α).ringEquiv.symm

@[instance_reducible]
private noncomputable def liftCopyAlgebra.{u₁, u₂} (F : Type u₁) (α : Type u₁)
    [CommSemiring F] [Field α] [Algebra F α] : Algebra F (LiftCopy.{u₁, u₂} α) :=
  ((liftCopyRingEquiv.{u₁, u₂} α).toRingHom.comp (algebraMap F α)).toAlgebra

private noncomputable def liftCopyDeriv.{u₁, u₂} {α : Type u₁} [Field α]
    (D : Derivation ℤ α α) :
    Derivation ℤ (LiftCopy.{u₁, u₂} α) (LiftCopy.{u₁, u₂} α) where
  toFun x := liftCopyRingEquiv.{u₁, u₂} α (D ((liftCopyRingEquiv.{u₁, u₂} α).symm x))
  map_add' x y := by
    let e := liftCopyRingEquiv.{u₁, u₂} α
    change e (D (e.symm (x + y))) = e (D (e.symm x)) + e (D (e.symm y))
    rw [map_add, D.map_add, map_add]
  map_smul' m x := by
    let e := liftCopyRingEquiv.{u₁, u₂} α
    change e (D (e.symm (m • x))) = m • e (D (e.symm x))
    rw [map_zsmul, D.map_smul, map_zsmul]
  map_one_eq_zero' := by
    let e := liftCopyRingEquiv.{u₁, u₂} α
    change e (D (e.symm 1)) = 0
    rw [map_one, D.map_one_eq_zero, map_zero]
  leibniz' x y := by
    let e := liftCopyRingEquiv.{u₁, u₂} α
    change e (D (e.symm (x * y))) = x • e (D (e.symm y)) + y • e (D (e.symm x))
    have hleib := D.leibniz (e.symm x) (e.symm y)
    simp only [smul_eq_mul] at hleib
    rw [map_mul, hleib, map_add, map_mul, map_mul, e.apply_symm_apply, e.apply_symm_apply,
      smul_eq_mul, smul_eq_mul]

private lemma liftCopyDeriv_apply.{u₁, u₂} {α : Type u₁} [Field α]
    (D : Derivation ℤ α α) (x : α) :
    liftCopyDeriv.{u₁, u₂} D (liftCopyRingEquiv.{u₁, u₂} α x) =
      liftCopyRingEquiv.{u₁, u₂} α (D x) := by
  change liftCopyRingEquiv.{u₁, u₂} α
      (D ((liftCopyRingEquiv.{u₁, u₂} α).symm (liftCopyRingEquiv.{u₁, u₂} α x))) =
    liftCopyRingEquiv.{u₁, u₂} α (D x)
  rw [(liftCopyRingEquiv.{u₁, u₂} α).symm_apply_apply]

/-! #### Embedding normal LIPV extensions and Theorem 5 -/

/-- Any normal locally iterated Picard--Vessiot extension `(K, D_K)` over `(F, D_F)` embeds
differentially onto a normal LIPV intermediate field `M` of `CompletePVClosure.{u} D_F`. -/
theorem normalLIPV_embeds_as_normalIntermediateField {F : Type u} {K : Type v}
    [Field F] [CharZero F] [Field K] [Algebra F K]
    {D_F : Derivation ℤ F F} [IsAlgClosed D_F.constantSubfield]
    {D_K : Derivation ℤ K K} (hK : IsNormalLIPV D_F D_K) :
    ∃ (M : IntermediateField F (CompletePVClosure.{u} D_F))
      (hM_norm : IsNormalIntermediateField D_F M)
      (e : K ≃ₐ[F] M),
      IsLIPVSubfield D_F (completePVClosureDeriv D_F) M ∧
        Derivation.IsDifferentialAlgEquiv D_K
          hM_norm.isDifferentialIntermediateField.restrictDerivation e := by
  obtain ⟨φ, hφ_diff⟩ := exists_diffAlgHom_completePVClosure_of_isLIPV hK.1
  let M : IntermediateField F (CompletePVClosure.{u} D_F) := φ.fieldRange
  have hM_diff : M.IsDifferentialIntermediateField (completePVClosureDeriv D_F) :=
    isDifferentialIntermediateField_fieldRange hφ_diff
  let e : K ≃ₐ[F] M := algEquivFieldRange φ
  have he : Derivation.IsDifferentialAlgEquiv D_K hM_diff.restrictDerivation e :=
    algEquivFieldRange_isDifferential hφ_diff
  have hM_lipv : IsLIPVSubfield D_F (completePVClosureDeriv D_F) M :=
    ⟨hM_diff, isLIPV_of_diffAlgEquiv e he hK.1⟩
  have hM_norm : IsNormalIntermediateField D_F M := by
    rw [isNormalIntermediateField_iff]
    refine ⟨hM_diff, fun σ => ?_⟩
    let L := LiftCopy.{u, v} (CompletePVClosure.{u} D_F)
    let _ : Algebra F L := liftCopyAlgebra.{u, v} F (CompletePVClosure.{u} D_F)
    let D_L : Derivation ℤ L L := liftCopyDeriv.{u, v} (completePVClosureDeriv D_F)
    let liftEquiv : CompletePVClosure.{u} D_F ≃ₐ[F] L :=
      { liftCopyRingEquiv.{u, v} (CompletePVClosure.{u} D_F) with commutes' := fun _ => rfl }
    have hlift_apply : ∀ z : CompletePVClosure.{u} D_F,
        liftEquiv z = liftCopyRingEquiv.{u, v} (CompletePVClosure.{u} D_F) z := fun _ => rfl
    have hL_ext : IsDiffExtension D_F D_L := fun f => by
      change D_L (liftEquiv (algebraMap F (CompletePVClosure D_F) f)) =
        liftEquiv (algebraMap F (CompletePVClosure D_F) (D_F f))
      rw [hlift_apply, hlift_apply, liftCopyDeriv_apply.{u, v},
        isDiffExtension_completePVClosure]
    have hL_nnc : Derivation.HasNoNewConstants D_F D_L := fun c hc => by
      have hc₀ : liftEquiv.symm c ∈ (completePVClosureDeriv D_F).constantSubring := by
        rw [Derivation.mem_constantSubring_iff]
        apply liftEquiv.injective
        rw [map_zero, hlift_apply,
          ← liftCopyDeriv_apply.{u, v} (completePVClosureDeriv D_F), ← hlift_apply,
          liftEquiv.apply_symm_apply, Derivation.mem_constantSubring_iff.mp hc]
      obtain ⟨c₀, hc₀_mem, hc₀_eq⟩ := hasNoNewConstants_completePVClosure D_F _ hc₀
      refine ⟨c₀, hc₀_mem, ?_⟩
      have h1 : algebraMap F L c₀ = liftEquiv (algebraMap F (CompletePVClosure D_F) c₀) := rfl
      rw [h1, hc₀_eq, liftEquiv.apply_symm_apply]
    let τ₁ : K →ₐ[F] L := liftEquiv.toAlgHom.comp φ
    let τ₂ : K →ₐ[F] L :=
      liftEquiv.toAlgHom.comp
        ((σ : CompletePVClosure D_F ≃ₐ[F] CompletePVClosure D_F).toAlgHom.comp φ)
    have hτ₁ : Derivation.IsDifferentialAlgHom D_K D_L τ₁ := fun x => by
      change liftEquiv (φ (D_K x)) = D_L (liftEquiv (φ x))
      rw [hφ_diff x, hlift_apply, hlift_apply, liftCopyDeriv_apply.{u, v}]
    have hτ₂ : Derivation.IsDifferentialAlgHom D_K D_L τ₂ := fun x => by
      change liftEquiv ((σ : CompletePVClosure D_F ≃ₐ[F] CompletePVClosure D_F) (φ (D_K x))) =
        D_L (liftEquiv ((σ : CompletePVClosure D_F ≃ₐ[F] CompletePVClosure D_F) (φ x)))
      rw [hφ_diff x, σ.2 (φ x), hlift_apply, hlift_apply, liftCopyDeriv_apply.{u, v}]
    have hrange := (isNormalLIPV_iff.mp hK).2 L D_L hL_ext hL_nnc τ₁ τ₂ hτ₁ hτ₂
    ext z
    constructor
    · rintro ⟨w, ⟨x, rfl⟩, rfl⟩
      have hz : τ₂ x ∈ τ₁.fieldRange := hrange.symm ▸ ⟨x, rfl⟩
      obtain ⟨y, hy⟩ := hz
      have hy_eq : φ y = (σ : CompletePVClosure D_F ≃ₐ[F] CompletePVClosure D_F) (φ x) :=
        liftEquiv.injective hy
      exact hy_eq ▸ ⟨y, rfl⟩
    · rintro ⟨x, rfl⟩
      have hz : τ₁ x ∈ τ₂.fieldRange := hrange ▸ ⟨x, rfl⟩
      obtain ⟨y, hy⟩ := hz
      have hy_eq : (σ : CompletePVClosure D_F ≃ₐ[F] CompletePVClosure D_F) (φ y) = φ x :=
        liftEquiv.injective hy
      exact ⟨φ y, ⟨y, rfl⟩, hy_eq⟩
  exact ⟨M, hM_norm, e, hM_lipv, he⟩

/-- **Fixed-Field Theorem for Normal LIPV Extensions**: for any normal LIPV extension `(K, D_K)`
of `(F, D_F)` and any differential intermediate field `E : IntermediateField F K`, the fixed field
`K^{G(K/E)}` equals `E`. -/
theorem diffFixedField_fixingSubgroup_of_isNormalLIPV {F : Type u} {K : Type v}
    [Field F] [CharZero F] [Field K] [Algebra F K]
    {D_F : Derivation ℤ F F} [IsAlgClosed D_F.constantSubfield]
    {D_K : Derivation ℤ K K} (hK : IsNormalLIPV D_F D_K)
    (E : IntermediateField F K) (hE : E.IsDifferentialIntermediateField D_K) :
    diffFixedField (diffGalIntermediateFixingSubgroup D_K E) = E := by
  apply le_antisymm _ (le_diffFixedField_fixingSubgroup D_K E)
  obtain ⟨M, hM_norm, e, -, he⟩ := normalLIPV_embeds_as_normalIntermediateField hK
  let E' : IntermediateField F M := E.map e.toAlgHom
  have hE' : E'.IsDifferentialIntermediateField
      hM_norm.isDifferentialIntermediateField.restrictDerivation :=
    isDifferentialIntermediateField_map he.toAlgHom hE
  intro x hx
  have hex : e x ∈
      diffFixedField (diffGalIntermediateFixingSubgroup
        hM_norm.isDifferentialIntermediateField.restrictDerivation E') := by
    intro τ hτ
    let σ_alg : K ≃ₐ[F] K := (e.trans (τ : M ≃ₐ[F] M)).trans e.symm
    have hσ_diff : σ_alg ∈ Derivation.diffGal F D_K := fun z => by
      have he_symm : ∀ w : M,
          e.symm (hM_norm.isDifferentialIntermediateField.restrictDerivation w) =
            D_K (e.symm w) := he.symm
      change e.symm ((τ : M ≃ₐ[F] M) (e (D_K z))) = D_K (e.symm ((τ : M ≃ₐ[F] M) (e z)))
      rw [he z, τ.2, he_symm]
    have hσ_mem : (⟨σ_alg, hσ_diff⟩ : Derivation.diffGal F D_K) ∈
        diffGalIntermediateFixingSubgroup D_K E := by
      rw [mem_diffGalIntermediateFixingSubgroup_iff]
      intro y hy
      have hy' : e y ∈ E' := ⟨y, hy, rfl⟩
      have hfix_y : (τ : M ≃ₐ[F] M) (e y) = e y :=
        (mem_diffGalIntermediateFixingSubgroup_iff.mp hτ) (e y) hy'
      change e.symm ((τ : M ≃ₐ[F] M) (e y)) = y
      rw [hfix_y, e.symm_apply_apply]
    have hfix_x := (mem_diffFixedField_iff.mp hx) ⟨σ_alg, hσ_diff⟩ hσ_mem
    change e.symm ((τ : M ≃ₐ[F] M) (e x)) = x at hfix_x
    exact e.symm.injective (hfix_x.trans (e.symm_apply_apply x).symm)
  rw [diffFixedField_fixingSubgroup_of_isNormalIntermediateField_base hM_norm E' hE',
    IntermediateField.mem_map] at hex
  obtain ⟨y, hy, hyx⟩ := hex
  exact e.injective hyx ▸ hy

/-- For any normal LIPV extension `(K, D_K)` of `(F, D_F)`, `diffFixedField ⊤ = ⊥`. -/
theorem diffFixedField_top_of_isNormalLIPV {F : Type u} {K : Type v}
    [Field F] [CharZero F] [Field K] [Algebra F K]
    {D_F : Derivation ℤ F F} [IsAlgClosed D_F.constantSubfield]
    {D_K : Derivation ℤ K K} (hK : IsNormalLIPV D_F D_K) :
    diffFixedField (⊤ : Subgroup (Derivation.diffGal F D_K)) = ⊥ := by
  rw [← diffGalIntermediateFixingSubgroup_bot D_K]
  exact diffFixedField_fixingSubgroup_of_isNormalLIPV hK ⊥
    (IntermediateField.isDifferentialIntermediateField_bot hK.1.1)

/-- **Theorem 5, Bijection Form (`\label{T:Fundamental}`)**: for any normal LIPV extension
`(K, D_K)` of `(F, D_F)`, the maps `E ↦ diffGalIntermediateFixingSubgroup D_K E` and
`H ↦ diffFixedField H` form a bijection between differential intermediate fields of `K / F` and
Galois-closed subgroups of `Derivation.diffGal F D_K`. -/
noncomputable def fundamental_normalLIPV_galoisClosed_equiv {F : Type u} {K : Type v}
    [Field F] [CharZero F] [Field K] [Algebra F K]
    {D_F : Derivation ℤ F F} [IsAlgClosed D_F.constantSubfield]
    {D_K : Derivation ℤ K K} (hK : IsNormalLIPV D_F D_K) :
    {E : IntermediateField F K // E.IsDifferentialIntermediateField D_K} ≃
      {H : Subgroup (Derivation.diffGal F D_K) // IsGaloisClosedSubgroup D_K H} where
  toFun E := ⟨diffGalIntermediateFixingSubgroup D_K E.1,
    isGaloisClosedSubgroup_diffGalIntermediateFixingSubgroup D_K E.1⟩
  invFun H := ⟨diffFixedField H.1, isDifferentialIntermediateField_diffFixedField H.1⟩
  left_inv E := Subtype.ext (diffFixedField_fixingSubgroup_of_isNormalLIPV hK E.1 E.2)
  right_inv H := Subtype.ext (isGaloisClosedSubgroup_iff.mp H.2)

/-- Forward evaluation formula for `fundamental_normalLIPV_galoisClosed_equiv`. -/
@[simp, grind =]
theorem fundamental_normalLIPV_galoisClosed_equiv_apply {F : Type u} {K : Type v}
    [Field F] [CharZero F] [Field K] [Algebra F K]
    {D_F : Derivation ℤ F F} [IsAlgClosed D_F.constantSubfield]
    {D_K : Derivation ℤ K K} (hK : IsNormalLIPV D_F D_K)
    (E : {E : IntermediateField F K // E.IsDifferentialIntermediateField D_K}) :
    (fundamental_normalLIPV_galoisClosed_equiv hK E).1 =
      diffGalIntermediateFixingSubgroup D_K E.1 := by
  rw [fundamental_normalLIPV_galoisClosed_equiv]
  rfl

/-- Inverse evaluation formula for `fundamental_normalLIPV_galoisClosed_equiv`. -/
@[simp, grind =]
theorem fundamental_normalLIPV_galoisClosed_equiv_symm_apply {F : Type u} {K : Type v}
    [Field F] [CharZero F] [Field K] [Algebra F K]
    {D_F : Derivation ℤ F F} [IsAlgClosed D_F.constantSubfield]
    {D_K : Derivation ℤ K K} (hK : IsNormalLIPV D_F D_K)
    (H : {H : Subgroup (Derivation.diffGal F D_K) // IsGaloisClosedSubgroup D_K H}) :
    ((fundamental_normalLIPV_galoisClosed_equiv hK).symm H).1 = diffFixedField H.1 := by
  rw [fundamental_normalLIPV_galoisClosed_equiv]
  rfl

/-- **Theorem 5, Fundamental Theorem for Normal LIPV Extensions (`\label{T:Fundamental}`)**:
order-reversing isomorphism between differential intermediate fields of a normal LIPV extension
`(K, D_K)` over `(F, D_F)` and the dual poset of Galois-closed subgroups of
`Derivation.diffGal F D_K`. -/
noncomputable def fundamental_normalLIPV_galoisClosed {F : Type u} {K : Type v}
    [Field F] [CharZero F] [Field K] [Algebra F K]
    {D_F : Derivation ℤ F F} [IsAlgClosed D_F.constantSubfield]
    {D_K : Derivation ℤ K K} (hK : IsNormalLIPV D_F D_K) :
    {E : IntermediateField F K // E.IsDifferentialIntermediateField D_K} ≃o
      ({H : Subgroup (Derivation.diffGal F D_K) // IsGaloisClosedSubgroup D_K H})ᵒᵈ where
  toEquiv := (fundamental_normalLIPV_galoisClosed_equiv hK).trans OrderDual.toDual
  map_rel_iff' {E₁ E₂} := by
    change diffGalIntermediateFixingSubgroup D_K E₂.1 ≤
      diffGalIntermediateFixingSubgroup D_K E₁.1 ↔ E₁.1 ≤ E₂.1
    refine ⟨fun hle => ?_, fun hle => diffGalIntermediateFixingSubgroup_antitone D_K hle⟩
    have hfix := diffFixedField_antitone hle
    rwa [diffFixedField_fixingSubgroup_of_isNormalLIPV hK E₁.1 E₁.2,
      diffFixedField_fixingSubgroup_of_isNormalLIPV hK E₂.1 E₂.2] at hfix

/-- Forward evaluation formula for `fundamental_normalLIPV_galoisClosed`. -/
@[simp, grind =]
theorem fundamental_normalLIPV_galoisClosed_apply {F : Type u} {K : Type v}
    [Field F] [CharZero F] [Field K] [Algebra F K]
    {D_F : Derivation ℤ F F} [IsAlgClosed D_F.constantSubfield]
    {D_K : Derivation ℤ K K} (hK : IsNormalLIPV D_F D_K)
    (E : {E : IntermediateField F K // E.IsDifferentialIntermediateField D_K}) :
    (OrderDual.ofDual (fundamental_normalLIPV_galoisClosed hK E)).1 =
      diffGalIntermediateFixingSubgroup D_K E.1 := by
  rw [fundamental_normalLIPV_galoisClosed]
  exact fundamental_normalLIPV_galoisClosed_equiv_apply hK E

/-- Inverse evaluation formula for `fundamental_normalLIPV_galoisClosed`. -/
@[simp, grind =]
theorem fundamental_normalLIPV_galoisClosed_symm_apply {F : Type u} {K : Type v}
    [Field F] [CharZero F] [Field K] [Algebra F K]
    {D_F : Derivation ℤ F F} [IsAlgClosed D_F.constantSubfield]
    {D_K : Derivation ℤ K K} (hK : IsNormalLIPV D_F D_K)
    (H : ({H : Subgroup (Derivation.diffGal F D_K) // IsGaloisClosedSubgroup D_K H})ᵒᵈ) :
    ((fundamental_normalLIPV_galoisClosed hK).symm H).1 =
      diffFixedField (OrderDual.ofDual H).1 := by
  rw [fundamental_normalLIPV_galoisClosed]
  exact fundamental_normalLIPV_galoisClosed_equiv_symm_apply hK (OrderDual.ofDual H)

/-- Explicit inverse identity `G(K / K^H) = H` for Galois-closed subgroups. -/
theorem diffGalIntermediateFixingSubgroup_diffFixedField_of_isGaloisClosedSubgroup
    {F K : Type*} [Field F] [Field K] [Algebra F K]
    {D_K : Derivation ℤ K K} {H : Subgroup (Derivation.diffGal F D_K)}
    (hH : IsGaloisClosedSubgroup D_K H) :
    diffGalIntermediateFixingSubgroup D_K (diffFixedField H) = H :=
  isGaloisClosedSubgroup_iff.mp hH

/-- Antitone order equivalence `G(K/E₂) ≤ G(K/E₁) ↔ E₁ ≤ E₂` for differential intermediate
fields of a normal LIPV extension. -/
theorem diffGalIntermediateFixingSubgroup_le_iff_le_of_isNormalLIPV {F : Type u} {K : Type v}
    [Field F] [CharZero F] [Field K] [Algebra F K]
    {D_F : Derivation ℤ F F} [IsAlgClosed D_F.constantSubfield]
    {D_K : Derivation ℤ K K} (hK : IsNormalLIPV D_F D_K)
    {E₁ E₂ : IntermediateField F K}
    (hE₁ : E₁.IsDifferentialIntermediateField D_K)
    (hE₂ : E₂.IsDifferentialIntermediateField D_K) :
    diffGalIntermediateFixingSubgroup D_K E₂ ≤ diffGalIntermediateFixingSubgroup D_K E₁ ↔
      E₁ ≤ E₂ := by
  refine ⟨fun hle => ?_, fun hle => diffGalIntermediateFixingSubgroup_antitone D_K hle⟩
  have hfix := diffFixedField_antitone hle
  rwa [diffFixedField_fixingSubgroup_of_isNormalLIPV hK E₁ hE₁,
    diffFixedField_fixingSubgroup_of_isNormalLIPV hK E₂ hE₂] at hfix

/-- Antitone order equivalence `K^{H₂} ≤ K^{H₁} ↔ H₁ ≤ H₂` for Galois-closed subgroups of
`Derivation.diffGal F D_K`. -/
theorem diffFixedField_le_iff_le_of_isGaloisClosedSubgroup {F K : Type*} [Field F] [Field K]
    [Algebra F K] {D_K : Derivation ℤ K K} {H₁ H₂ : Subgroup (Derivation.diffGal F D_K)}
    (hH₁ : IsGaloisClosedSubgroup D_K H₁) (hH₂ : IsGaloisClosedSubgroup D_K H₂) :
    diffFixedField H₂ ≤ diffFixedField H₁ ↔ H₁ ≤ H₂ := by
  refine ⟨fun hle => ?_, fun hle => diffFixedField_antitone hle⟩
  have hfix := diffGalIntermediateFixingSubgroup_antitone D_K hle
  rwa [isGaloisClosedSubgroup_iff.mp hH₁, isGaloisClosedSubgroup_iff.mp hH₂] at hfix

end TheoremFundamentalNormalLIPV

end Papers.arxiv_2203_00705
