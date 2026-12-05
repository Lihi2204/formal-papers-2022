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

public import Papers.arxiv_2203_00705.CompleteClosureUniversal
public import Papers.arxiv_2203_00705.IteratedLogProperties

/-!
# Normal Intermediate Fields and the Semi-Galois Correspondence

Normal intermediate fields of the complete Picard--Vessiot closure `CompletePVClosure D_F`,
the automorphism lifting property, fixed-field theorems for `CompletePVClosure D_F` over any
differential intermediate field `E`, and the semi-Galois correspondence for normal intermediate
fields `E ≤ K`, formalized in Lean with standard axioms.

## Main declarations

- `Papers.«arxiv-2203.00705».IsNormalIntermediateField`,
  `Papers.«arxiv-2203.00705».isNormalIntermediateField_def`,
  `Papers.«arxiv-2203.00705».isNormalIntermediateField_iff`,
  `Papers.«arxiv-2203.00705».isNormalIntermediateField_mem_iff`,
  `Papers.«arxiv-2203.00705».isNormalIntermediateField_bot`,
  `Papers.«arxiv-2203.00705».isNormalIntermediateField_top`,
  `Papers.«arxiv-2203.00705».isNormalIntermediateField_inf`,
  `Papers.«arxiv-2203.00705».isNormalIntermediateField_sInf`,
  `Papers.«arxiv-2203.00705».isNormalIntermediateField_iInf`,
  `Papers.«arxiv-2203.00705».isNormalIntermediateField_sup`,
  `Papers.«arxiv-2203.00705».isNormalIntermediateField_sSup`,
  `Papers.«arxiv-2203.00705».isNormalIntermediateField_iSup`: normal intermediate fields of
  `CompletePVClosure D_F` and their lattice closure properties.
- `Papers.«arxiv-2203.00705».exists_diffGal_extends_of_intermediateField`,
  `Papers.«arxiv-2203.00705».exists_diffGal_extends_of_le`: automorphism lifting from differential
  intermediate fields `E` and relative extensions `K / E` to `CompletePVClosure D_F`.
- `Papers.«arxiv-2203.00705».diffFixedField_top_completePVClosure_eq_bot`,
  `Papers.«arxiv-2203.00705».diffFixedField_fixingSubgroup_completePVClosure_eq`: fixed fields
  $F_\infty^{G(F_\infty/F)} = F$ and $F_\infty^{G(F_\infty/E)} = E$.
- `Papers.«arxiv-2203.00705».restrictDiffGalCompletePVClosure`,
  `Papers.«arxiv-2203.00705».restrictDiffGalCompletePVClosure_surjective`,
  `Papers.«arxiv-2203.00705».diffFixedField_top_of_isNormalIntermediateField`,
  `Papers.«arxiv-2203.00705».diffFixedField_fixingSubgroup_of_isNormalIntermediateField`,
  `Papers.«arxiv-2203.00705».fixingSubgroup_injective_of_isNormalIntermediateField`,
  `Papers.«arxiv-2203.00705».leftInverse_diffFixedField_of_isNormalIntermediateField`,
  `Papers.«arxiv-2203.00705».restrictDiffGalBaseCompletePVClosure`,
  `Papers.«arxiv-2203.00705».restrictDiffGalBaseCompletePVClosure_surjective`,
  `Papers.«arxiv-2203.00705».diffFixedField_top_of_isNormalIntermediateField_base`,
  `Papers.«arxiv-2203.00705».diffFixedField_fixingSubgroup_of_isNormalIntermediateField_base`,
  `Papers.«arxiv-2203.00705».fixingSubgroup_injective_of_isNormalIntermediateField_base`:
  restriction surjectivity, fixed-field theorems $K^{G(K/E)} = E$ and $K^{G(K/M)} = M$, and the
  semi-Galois correspondence for normal intermediate fields in relative and base-field forms.

## Source correspondence

Corresponds to Andy R. Magid, *The Complete Picard Vessiot Closure* (`arXiv:2203.00705v1`):
- Section 1 (Introduction, lines 103--110): semi-Galois fixed-field property for subfields of
  $F_\infty$.
- Section 3 (`\label{S:inter}`, lines 235--273): Definition `\label{D:intnormal}`
  (`IsNormalIntermediateField`), automorphism lifting
  (`exists_diffGal_extends_of_intermediateField`, `exists_diffGal_extends_of_le`), fixed fields
  of $F_\infty$ (`diffFixedField_top_completePVClosure_eq_bot`,
  `diffFixedField_fixingSubgroup_completePVClosure_eq`), restriction homomorphism and surjectivity
  (`restrictDiffGalCompletePVClosure`, `restrictDiffGalCompletePVClosure_surjective`), and the
  semi-Galois correspondence for normal intermediate fields.

## Formalization notes

None.
-/

public section

open scoped IntermediateField

namespace Papers.arxiv_2203_00705

universe u

/-! ### Part 1: Normal intermediate fields of `CompletePVClosure D_F` -/

section NormalIntermediateFields

/-- A differential intermediate field `E` of `CompletePVClosure D_F` over `F` is *normal* if it
is preserved setwise by every differential `F`-automorphism of `CompletePVClosure D_F`. -/
def IsNormalIntermediateField {F : Type u} [Field F] [CharZero F] (D_F : Derivation ℤ F F)
    [IsAlgClosed D_F.constantSubfield] (E : IntermediateField F (CompletePVClosure D_F)) : Prop :=
  E.IsDifferentialIntermediateField (completePVClosureDeriv D_F) ∧
    ∀ σ : Derivation.diffGal F (completePVClosureDeriv D_F),
      E.map (σ : CompletePVClosure D_F ≃ₐ[F] CompletePVClosure D_F).toAlgHom = E

/-- Definitional formula for `IsNormalIntermediateField`. -/
theorem isNormalIntermediateField_def {F : Type u} [Field F] [CharZero F]
    (D_F : Derivation ℤ F F) [IsAlgClosed D_F.constantSubfield]
    (E : IntermediateField F (CompletePVClosure D_F)) :
    IsNormalIntermediateField D_F E =
      (E.IsDifferentialIntermediateField (completePVClosureDeriv D_F) ∧
        ∀ σ : Derivation.diffGal F (completePVClosureDeriv D_F),
          E.map (σ : CompletePVClosure D_F ≃ₐ[F] CompletePVClosure D_F).toAlgHom = E) := by
  rw [IsNormalIntermediateField]

/-- Unfolding characterization of `IsNormalIntermediateField`. -/
@[simp, grind =]
theorem isNormalIntermediateField_iff {F : Type u} [Field F] [CharZero F]
    {D_F : Derivation ℤ F F} [IsAlgClosed D_F.constantSubfield]
    {E : IntermediateField F (CompletePVClosure D_F)} :
    IsNormalIntermediateField D_F E ↔
      E.IsDifferentialIntermediateField (completePVClosureDeriv D_F) ∧
        ∀ σ : Derivation.diffGal F (completePVClosureDeriv D_F),
          E.map (σ : CompletePVClosure D_F ≃ₐ[F] CompletePVClosure D_F).toAlgHom = E := by
  rw [IsNormalIntermediateField]

/-- Membership characterization of `IsNormalIntermediateField`: setwise invariance under
`Derivation.diffGal F (completePVClosureDeriv D_F)` is equivalent to closure under every element
of the differential Galois group. -/
theorem isNormalIntermediateField_mem_iff {F : Type u} [Field F] [CharZero F]
    {D_F : Derivation ℤ F F} [IsAlgClosed D_F.constantSubfield]
    {E : IntermediateField F (CompletePVClosure D_F)} :
    IsNormalIntermediateField D_F E ↔
      E.IsDifferentialIntermediateField (completePVClosureDeriv D_F) ∧
        ∀ (σ : Derivation.diffGal F (completePVClosureDeriv D_F))
          {x : CompletePVClosure D_F},
          x ∈ E → (σ : CompletePVClosure D_F ≃ₐ[F] CompletePVClosure D_F) x ∈ E := by
  refine and_congr_right fun _ => ⟨fun h σ x hx => ?_, fun h σ => ?_⟩
  · rw [← h σ]
    exact ⟨x, hx, rfl⟩
  · apply le_antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact h σ hx
    · intro y hy
      refine ⟨(σ⁻¹ : CompletePVClosure D_F ≃ₐ[F] CompletePVClosure D_F) y, h σ⁻¹ hy, ?_⟩
      change (σ : CompletePVClosure D_F ≃ₐ[F] CompletePVClosure D_F)
        ((σ : CompletePVClosure D_F ≃ₐ[F] CompletePVClosure D_F).symm y) = y
      exact (σ : CompletePVClosure D_F ≃ₐ[F] CompletePVClosure D_F).apply_symm_apply y

/-- A normal intermediate field is differential. -/
theorem IsNormalIntermediateField.isDifferentialIntermediateField {F : Type u} [Field F]
    [CharZero F] {D_F : Derivation ℤ F F} [IsAlgClosed D_F.constantSubfield]
    {E : IntermediateField F (CompletePVClosure D_F)} (hE : IsNormalIntermediateField D_F E) :
    E.IsDifferentialIntermediateField (completePVClosureDeriv D_F) :=
  hE.1

/-- A normal intermediate field is mapped onto itself by every differential `F`-automorphism of
`CompletePVClosure D_F`. -/
theorem IsNormalIntermediateField.map_eq {F : Type u} [Field F] [CharZero F]
    {D_F : Derivation ℤ F F} [IsAlgClosed D_F.constantSubfield]
    {E : IntermediateField F (CompletePVClosure D_F)} (hE : IsNormalIntermediateField D_F E)
    (σ : Derivation.diffGal F (completePVClosureDeriv D_F)) :
    E.map (σ : CompletePVClosure D_F ≃ₐ[F] CompletePVClosure D_F).toAlgHom = E :=
  hE.2 σ

/-- If `E` is normal and `x ∈ E`, then `(σ : _ ≃ₐ[F] _) x ∈ E` for every `σ` in the
differential Galois group of `CompletePVClosure D_F` over `F`. -/
theorem IsNormalIntermediateField.mem_of_mem {F : Type u} [Field F] [CharZero F]
    {D_F : Derivation ℤ F F} [IsAlgClosed D_F.constantSubfield]
    {E : IntermediateField F (CompletePVClosure D_F)} (hE : IsNormalIntermediateField D_F E)
    (σ : Derivation.diffGal F (completePVClosureDeriv D_F)) {x : CompletePVClosure D_F}
    (hx : x ∈ E) : (σ : CompletePVClosure D_F ≃ₐ[F] CompletePVClosure D_F) x ∈ E :=
  (isNormalIntermediateField_mem_iff.mp hE).2 σ hx

/-- The bottom intermediate field `⊥` is normal in `CompletePVClosure D_F`. -/
theorem isNormalIntermediateField_bot {F : Type u} [Field F] [CharZero F]
    (D_F : Derivation ℤ F F) [IsAlgClosed D_F.constantSubfield] :
    IsNormalIntermediateField D_F (⊥ : IntermediateField F (CompletePVClosure D_F)) := by
  rw [isNormalIntermediateField_mem_iff]
  refine ⟨IntermediateField.isDifferentialIntermediateField_bot
    (isDiffExtension_completePVClosure D_F), fun σ x hx => ?_⟩
  obtain ⟨f, rfl⟩ := IntermediateField.mem_bot.mp hx
  rw [(σ : CompletePVClosure D_F ≃ₐ[F] CompletePVClosure D_F).commutes f]
  exact IntermediateField.algebraMap_mem _ f

/-- The top intermediate field `⊤` is normal in `CompletePVClosure D_F`. -/
theorem isNormalIntermediateField_top {F : Type u} [Field F] [CharZero F]
    (D_F : Derivation ℤ F F) [IsAlgClosed D_F.constantSubfield] :
    IsNormalIntermediateField D_F (⊤ : IntermediateField F (CompletePVClosure D_F)) := by
  rw [isNormalIntermediateField_mem_iff]
  exact ⟨IntermediateField.isDifferentialIntermediateField_top _, fun _ _ _ => trivial⟩

/-- The infimum `E₁ ⊓ E₂` of two normal intermediate fields is normal. -/
theorem isNormalIntermediateField_inf {F : Type u} [Field F] [CharZero F]
    {D_F : Derivation ℤ F F} [IsAlgClosed D_F.constantSubfield]
    {E₁ E₂ : IntermediateField F (CompletePVClosure D_F)}
    (hE₁ : IsNormalIntermediateField D_F E₁) (hE₂ : IsNormalIntermediateField D_F E₂) :
    IsNormalIntermediateField D_F (E₁ ⊓ E₂) := by
  rw [isNormalIntermediateField_mem_iff]
  exact ⟨isDifferentialIntermediateField_inf hE₁.1 hE₂.1,
    fun σ _ hx => ⟨hE₁.mem_of_mem σ hx.1, hE₂.mem_of_mem σ hx.2⟩⟩

/-- The infimum `sInf 𝒮` of any family of normal intermediate fields is normal. -/
theorem isNormalIntermediateField_sInf {F : Type u} [Field F] [CharZero F]
    {D_F : Derivation ℤ F F} [IsAlgClosed D_F.constantSubfield]
    {𝒮 : Set (IntermediateField F (CompletePVClosure D_F))}
    (h𝒮 : ∀ E ∈ 𝒮, IsNormalIntermediateField D_F E) :
    IsNormalIntermediateField D_F (sInf 𝒮) := by
  rw [isNormalIntermediateField_mem_iff]
  refine ⟨fun x hx => ?_, fun σ x hx => ?_⟩
  · rw [IntermediateField.mem_sInf] at hx ⊢
    intro E hE
    exact (h𝒮 E hE).1 (hx E hE)
  · rw [IntermediateField.mem_sInf] at hx ⊢
    intro E hE
    exact (h𝒮 E hE).mem_of_mem σ (hx E hE)

/-- Any indexed infimum `⨅ i, E i` of normal intermediate fields is normal. -/
theorem isNormalIntermediateField_iInf {F : Type u} {ι : Sort*} [Field F] [CharZero F]
    {D_F : Derivation ℤ F F} [IsAlgClosed D_F.constantSubfield]
    {E : ι → IntermediateField F (CompletePVClosure D_F)}
    (hE : ∀ i, IsNormalIntermediateField D_F (E i)) :
    IsNormalIntermediateField D_F (⨅ i, E i) := by
  rw [iInf]
  refine isNormalIntermediateField_sInf ?_
  rintro _ ⟨i, rfl⟩
  exact hE i

/-- The supremum `sSup 𝒮` of any family of normal intermediate fields is normal. -/
theorem isNormalIntermediateField_sSup {F : Type u} [Field F] [CharZero F]
    {D_F : Derivation ℤ F F} [IsAlgClosed D_F.constantSubfield]
    {𝒮 : Set (IntermediateField F (CompletePVClosure D_F))}
    (h𝒮 : ∀ E ∈ 𝒮, IsNormalIntermediateField D_F E) :
    IsNormalIntermediateField D_F (sSup 𝒮) := by
  refine ⟨isDifferentialIntermediateField_sSup (isDiffExtension_completePVClosure D_F)
    fun E hE => (h𝒮 E hE).1, fun σ => ?_⟩
  have hle : ∀ E ∈ 𝒮,
      E ≤ (sSup 𝒮).comap (σ : CompletePVClosure D_F ≃ₐ[F] CompletePVClosure D_F).toAlgHom :=
    fun E hE x hx => le_sSup hE ((h𝒮 E hE).mem_of_mem σ hx)
  have hcomap_le :
      sSup 𝒮 ≤ (sSup 𝒮).comap
        (σ : CompletePVClosure D_F ≃ₐ[F] CompletePVClosure D_F).toAlgHom :=
    sSup_le hle
  have hle_inv : ∀ E ∈ 𝒮,
      E ≤ (sSup 𝒮).comap (σ⁻¹ : CompletePVClosure D_F ≃ₐ[F] CompletePVClosure D_F).toAlgHom :=
    fun E hE x hx => le_sSup hE ((h𝒮 E hE).mem_of_mem σ⁻¹ hx)
  have hcomap_inv_le :
      sSup 𝒮 ≤ (sSup 𝒮).comap
        (σ⁻¹ : CompletePVClosure D_F ≃ₐ[F] CompletePVClosure D_F).toAlgHom :=
    sSup_le hle_inv
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact hcomap_le hx
  · intro y hy
    refine ⟨(σ⁻¹ : CompletePVClosure D_F ≃ₐ[F] CompletePVClosure D_F) y, hcomap_inv_le hy, ?_⟩
    change (σ : CompletePVClosure D_F ≃ₐ[F] CompletePVClosure D_F)
      ((σ : CompletePVClosure D_F ≃ₐ[F] CompletePVClosure D_F).symm y) = y
    exact (σ : CompletePVClosure D_F ≃ₐ[F] CompletePVClosure D_F).apply_symm_apply y

/-- The supremum `E₁ ⊔ E₂` of two normal intermediate fields is normal. -/
theorem isNormalIntermediateField_sup {F : Type u} [Field F] [CharZero F]
    {D_F : Derivation ℤ F F} [IsAlgClosed D_F.constantSubfield]
    {E₁ E₂ : IntermediateField F (CompletePVClosure D_F)}
    (hE₁ : IsNormalIntermediateField D_F E₁) (hE₂ : IsNormalIntermediateField D_F E₂) :
    IsNormalIntermediateField D_F (E₁ ⊔ E₂) := by
  rw [← sSup_pair]
  refine isNormalIntermediateField_sSup ?_
  rintro E (rfl | rfl) <;> assumption

/-- Any indexed supremum `⨆ i, E i` of normal intermediate fields is normal. -/
theorem isNormalIntermediateField_iSup {F : Type u} {ι : Sort*} [Field F] [CharZero F]
    {D_F : Derivation ℤ F F} [IsAlgClosed D_F.constantSubfield]
    {E : ι → IntermediateField F (CompletePVClosure D_F)}
    (hE : ∀ i, IsNormalIntermediateField D_F (E i)) :
    IsNormalIntermediateField D_F (⨆ i, E i) := by
  rw [iSup]
  refine isNormalIntermediateField_sSup ?_
  rintro _ ⟨i, rfl⟩
  exact hE i

end NormalIntermediateFields

/-! ### Part 2: Automorphism lifting property -/

section AutomorphismLifting

/-- Every `F`-differential automorphism of a differential intermediate field `E` of
`CompletePVClosure D_F` lifts to a differential `F`-automorphism of `CompletePVClosure D_F`. -/
theorem exists_diffGal_extends_of_intermediateField {F : Type u} [Field F] [CharZero F]
    {D_F : Derivation ℤ F F} [IsAlgClosed D_F.constantSubfield]
    {E : IntermediateField F (CompletePVClosure D_F)}
    (hE : E.IsDifferentialIntermediateField (completePVClosureDeriv D_F))
    (τ : Derivation.diffGal F hE.restrictDerivation) :
    ∃ σ : Derivation.diffGal F (completePVClosureDeriv D_F),
      ∀ x : E, (σ : CompletePVClosure D_F ≃ₐ[F] CompletePVClosure D_F) x.1 =
        ((τ : E ≃ₐ[F] E) x).1 := by
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
  have : IsAlgClosed hE.restrictDerivation.constantSubfield :=
    isAlgClosed_constantSubfield_of_intermediateField hE
  obtain ⟨e, he⟩ := diffAlgEquiv_completePVClosure_of_intermediateField E hE
  obtain ⟨φ, hφ_diff, hφ_base⟩ :=
    exists_ringEquiv_of_completePVClosure (τ : E ≃ₐ[F] E).toRingEquiv τ.2
  let ψ : CompletePVClosure D_F ≃+* CompletePVClosure D_F :=
    e.symm.toRingEquiv.trans (φ.trans e.toRingEquiv)
  have hψ_E : ∀ x : E, ψ x.1 = ((τ : E ≃ₐ[F] E) x).1 := fun x => by
    change e (φ (e.symm x.1)) = ((τ : E ≃ₐ[F] E) x).1
    have he_alg : e (algebraMap E (CompletePVClosure hE.restrictDerivation) x) = x.1 :=
      e.commutes x
    rw [← he_alg, e.symm_apply_apply, hφ_base x]
    exact e.commutes ((τ : E ≃ₐ[F] E) x)
  have hψ_F : ∀ f : F,
      ψ (algebraMap F (CompletePVClosure D_F) f) = algebraMap F (CompletePVClosure D_F) f :=
    fun f => by
      have hcomm := (τ : E ≃ₐ[F] E).commutes f
      exact (hψ_E (algebraMap F E f)).trans (congrArg Subtype.val hcomm)
  let σ_alg : CompletePVClosure D_F ≃ₐ[F] CompletePVClosure D_F :=
    { ψ with commutes' := hψ_F }
  have hσ_diff : σ_alg ∈ Derivation.diffGal F (completePVClosureDeriv D_F) := fun z => by
    change e (φ (e.symm (completePVClosureDeriv D_F z))) =
      completePVClosureDeriv D_F (e (φ (e.symm z)))
    have he_symm : e.symm (completePVClosureDeriv D_F z) =
        completePVClosureDeriv hE.restrictDerivation (e.symm z) :=
      he.symm z
    rw [he_symm, hφ_diff, he]
  exact ⟨⟨σ_alg, hσ_diff⟩, hψ_E⟩

/-- For any intermediate fields `E ≤ K` of `CompletePVClosure D_F` with `K` differential, every
`E`-differential automorphism of `K` lifts to an element of
`diffGalIntermediateFixingSubgroup (completePVClosureDeriv D_F) E`. -/
theorem exists_diffGal_extends_of_le {F : Type u} [Field F] [CharZero F]
    {D_F : Derivation ℤ F F} [IsAlgClosed D_F.constantSubfield]
    {E K : IntermediateField F (CompletePVClosure D_F)} (hEK : E ≤ K)
    (hK : K.IsDifferentialIntermediateField (completePVClosureDeriv D_F))
    (τ : let _ : Algebra E K := (IntermediateField.inclusion hEK).toRingHom.toAlgebra
      Derivation.diffGal E hK.restrictDerivation) :
    let _ : Algebra E K := (IntermediateField.inclusion hEK).toRingHom.toAlgebra
    ∃ σ ∈ diffGalIntermediateFixingSubgroup (completePVClosureDeriv D_F) E,
      ∀ x : K, (σ : CompletePVClosure D_F ≃ₐ[F] CompletePVClosure D_F) x.1 =
        ((τ : K ≃ₐ[E] K) x).1 := by
  let _ : Algebra E K := (IntermediateField.inclusion hEK).toRingHom.toAlgebra
  let τ_F_alg : K ≃ₐ[F] K :=
    { (τ : K ≃ₐ[E] K).toRingEquiv with
      commutes' := fun f => by
        have hf : algebraMap F K f = algebraMap E K (algebraMap F E f) := rfl
        rw [hf]
        exact (τ : K ≃ₐ[E] K).commutes (algebraMap F E f) }
  let τ_F : Derivation.diffGal F hK.restrictDerivation := ⟨τ_F_alg, τ.2⟩
  obtain ⟨σ, hσ⟩ := exists_diffGal_extends_of_intermediateField hK τ_F
  refine ⟨σ, ?_, hσ⟩
  rw [mem_diffGalIntermediateFixingSubgroup_iff]
  intro x hx
  have h1 := hσ ⟨x, hEK hx⟩
  have h2 : (τ : K ≃ₐ[E] K) ⟨x, hEK hx⟩ = ⟨x, hEK hx⟩ :=
    (τ : K ≃ₐ[E] K).commutes ⟨x, hx⟩
  exact h1.trans (congrArg Subtype.val h2)

end AutomorphismLifting

/-! ### Part 3: Fixed fields of `CompletePVClosure D_F` -/

section CompletePVClosureFixedFields

/-- The fixed field of the full differential Galois group `G(F_\infty / F)` on
`CompletePVClosure D_F` is `⊥`. -/
theorem diffFixedField_top_completePVClosure_eq_bot {F : Type u} [Field F] [CharZero F]
    (D_F : Derivation ℤ F F) [IsAlgClosed D_F.constantSubfield] :
    diffFixedField (⊤ : Subgroup (Derivation.diffGal F (completePVClosureDeriv D_F))) = ⊥ := by
  apply le_antisymm _ bot_le
  have hstage : ∀ k : ℕ, ∀ z ∈ pvTowerSubfield D_F k,
      z ∈ diffFixedField (⊤ : Subgroup (Derivation.diffGal F (completePVClosureDeriv D_F))) →
        z ∈ (⊥ : IntermediateField F (CompletePVClosure D_F)) := fun k => by
    induction k with
    | zero =>
      intro z hz _
      rwa [pvTowerSubfield_zero] at hz
    | succ k ih =>
      intro z hz hz_fix
      classical
      obtain ⟨M, hkM, -, hstep, hsub⟩ := exists_isPVSubfieldStep_finset_pvTowerSubfield D_F {z}
        (Finset.coe_singleton z ▸ Set.singleton_subset_iff.mpr hz)
      have hzM : z ∈ M := hsub (Finset.mem_coe.mpr (Finset.mem_singleton_self z))
      obtain ⟨hkM', hk_diff, hM_diff, hPV⟩ := isPVSubfieldStep_iff.mp hstep
      let _ : Algebra (pvTowerSubfield D_F k) M :=
        (IntermediateField.inclusion hkM').toRingHom.toAlgebra
      have : CharZero (pvTowerSubfield D_F k) :=
        charZero_of_injective_algebraMap (algebraMap F (pvTowerSubfield D_F k)).injective
      have : IsAlgClosed hk_diff.restrictDerivation.constantSubfield :=
        isAlgClosed_constantSubfield_of_intermediateField hk_diff
      have hPV_fix := pv_diffFixedField_top_eq_bot hPV
      have hzM_fix :
          (⟨z, hzM⟩ : M) ∈ diffFixedField (⊤ : Subgroup
            (Derivation.diffGal (pvTowerSubfield D_F k) hM_diff.restrictDerivation)) :=
        fun τ _ => by
          obtain ⟨σ, -, hσ_ext⟩ := exists_diffGal_extends_of_le hkM' hM_diff τ
          have hσz : (σ : CompletePVClosure D_F ≃ₐ[F] CompletePVClosure D_F) z = z :=
            mem_diffGalFixed_of_mem_top hz_fix σ
          · exact Subtype.ext (by
              have h1 := hσ_ext ⟨z, hzM⟩
              rw [hσz] at h1
              exact h1.symm)
      rw [hPV_fix, IntermediateField.mem_bot] at hzM_fix
      obtain ⟨y, hy⟩ := hzM_fix
      have hzk : z ∈ pvTowerSubfield D_F k := by
        have hy_val : y.1 = z := congrArg Subtype.val hy
        exact hy_val ▸ y.2
      exact ih z hzk hz_fix
  intro z hz
  obtain ⟨k, x, hx⟩ := exists_of_completePVClosure D_F z
  exact hstage k z (mem_pvTowerSubfield_iff.mpr ⟨x, hx⟩) hz
where
  mem_diffGalFixed_of_mem_top {F : Type u} [Field F] [CharZero F]
      {D_F : Derivation ℤ F F} [IsAlgClosed D_F.constantSubfield]
      {z : CompletePVClosure D_F}
      (hz : z ∈ diffFixedField (⊤ : Subgroup (Derivation.diffGal F (completePVClosureDeriv D_F))))
      (σ : Derivation.diffGal F (completePVClosureDeriv D_F)) :
      (σ : CompletePVClosure D_F ≃ₐ[F] CompletePVClosure D_F) z = z :=
    hz σ (Subgroup.mem_top σ)

/-- For every differential intermediate field `E` of `CompletePVClosure D_F`, the fixed field of
`G(F_\infty / E)` is `E`. -/
theorem diffFixedField_fixingSubgroup_completePVClosure_eq {F : Type u} [Field F] [CharZero F]
    {D_F : Derivation ℤ F F} [IsAlgClosed D_F.constantSubfield]
    (E : IntermediateField F (CompletePVClosure D_F))
    (hE : E.IsDifferentialIntermediateField (completePVClosureDeriv D_F)) :
    diffFixedField (diffGalIntermediateFixingSubgroup (completePVClosureDeriv D_F) E) = E := by
  apply le_antisymm
  · intro z hz
    have : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
    have : IsAlgClosed hE.restrictDerivation.constantSubfield :=
      isAlgClosed_constantSubfield_of_intermediateField hE
    obtain ⟨e, he⟩ := diffAlgEquiv_completePVClosure_of_intermediateField E hE
    have hbot := diffFixedField_top_completePVClosure_eq_bot hE.restrictDerivation
    have hw_fix :
        e.symm z ∈ diffFixedField
          (⊤ : Subgroup (Derivation.diffGal E (completePVClosureDeriv hE.restrictDerivation))) := by
      intro τ _
      let σE : CompletePVClosure D_F ≃ₐ[E] CompletePVClosure D_F :=
        e.symm.trans ((τ : CompletePVClosure hE.restrictDerivation ≃ₐ[E]
          CompletePVClosure hE.restrictDerivation).trans e)
      let σ_alg : CompletePVClosure D_F ≃ₐ[F] CompletePVClosure D_F := σE.restrictScalars F
      have hσ_diff : σ_alg ∈ Derivation.diffGal F (completePVClosureDeriv D_F) := fun w => by
        change e ((τ : CompletePVClosure hE.restrictDerivation ≃ₐ[E]
          CompletePVClosure hE.restrictDerivation) (e.symm (completePVClosureDeriv D_F w))) =
          completePVClosureDeriv D_F (e ((τ : CompletePVClosure hE.restrictDerivation ≃ₐ[E]
            CompletePVClosure hE.restrictDerivation) (e.symm w)))
        rw [he.symm w, τ.2, he]
      have hσ_mem : (⟨σ_alg, hσ_diff⟩ : Derivation.diffGal F (completePVClosureDeriv D_F)) ∈
          diffGalIntermediateFixingSubgroup (completePVClosureDeriv D_F) E := by
        rw [mem_diffGalIntermediateFixingSubgroup_iff]
        intro x hx
        exact σE.commutes ⟨x, hx⟩
      have hfix := mem_diffFixedField_iff.mp hz ⟨σ_alg, hσ_diff⟩ hσ_mem
      apply e.injective
      rw [e.apply_symm_apply]
      exact hfix
    rw [hbot, IntermediateField.mem_bot] at hw_fix
    obtain ⟨y, hy⟩ := hw_fix
    have hz_eq : z = algebraMap E (CompletePVClosure D_F) y := by
      rw [← e.apply_symm_apply z, ← hy, e.commutes y]
    rw [hz_eq]
    exact y.2
  · intro x hx σ hσ
    exact (mem_diffGalIntermediateFixingSubgroup_iff.mp hσ) x hx

end CompletePVClosureFixedFields

/-! ### Part 4: Semi-Galois correspondence for normal intermediate fields -/

section SemiGaloisCorrespondence

/-! #### Transfer between `IntermediateField E K` and ambient `IntermediateField F L` -/

/-- Views an intermediate field `M : IntermediateField E K` (with `E ≤ K ≤ L`) as an
intermediate field in `IntermediateField F L` lying between `E` and `K`. -/
def intermediateFieldToAmbient {F L : Type*} [Field F] [Field L] [Algebra F L]
    {E K : IntermediateField F L} (hEK : E ≤ K)
    (M : let _ : Algebra E K := (IntermediateField.inclusion hEK).toRingHom.toAlgebra
      IntermediateField E K) :
    IntermediateField F L :=
  let _ : Algebra E K := (IntermediateField.inclusion hEK).toRingHom.toAlgebra
  { carrier := {x : L | ∃ hx : x ∈ K, (⟨x, hx⟩ : K) ∈ M}
    zero_mem' := ⟨K.zero_mem, M.zero_mem⟩
    one_mem' := ⟨K.one_mem, M.one_mem⟩
    add_mem' := fun {_ _} ⟨haK, haM⟩ ⟨hbK, hbM⟩ => ⟨K.add_mem haK hbK, M.add_mem haM hbM⟩
    mul_mem' := fun {_ _} ⟨haK, haM⟩ ⟨hbK, hbM⟩ => ⟨K.mul_mem haK hbK, M.mul_mem haM hbM⟩
    inv_mem' := fun {_} ⟨haK, haM⟩ => ⟨K.inv_mem haK, M.inv_mem haM⟩
    algebraMap_mem' := fun f => ⟨K.algebraMap_mem f, M.algebraMap_mem (algebraMap F E f)⟩ }

/-- Membership characterization for `intermediateFieldToAmbient`. -/
theorem mem_intermediateFieldToAmbient_iff {F L : Type*} [Field F] [Field L] [Algebra F L]
    {E K : IntermediateField F L} (hEK : E ≤ K)
    (M : let _ : Algebra E K := (IntermediateField.inclusion hEK).toRingHom.toAlgebra
      IntermediateField E K) (x : L) :
    x ∈ intermediateFieldToAmbient hEK M ↔ ∃ hx : x ∈ K, (⟨x, hx⟩ : K) ∈ M :=
  Iff.rfl

/-- `E ≤ intermediateFieldToAmbient hEK M`. -/
theorem le_intermediateFieldToAmbient {F L : Type*} [Field F] [Field L] [Algebra F L]
    {E K : IntermediateField F L} (hEK : E ≤ K)
    (M : let _ : Algebra E K := (IntermediateField.inclusion hEK).toRingHom.toAlgebra
      IntermediateField E K) :
    E ≤ intermediateFieldToAmbient hEK M := fun x hx =>
  ⟨hEK hx, by
    let _ : Algebra E K := (IntermediateField.inclusion hEK).toRingHom.toAlgebra
    exact M.algebraMap_mem ⟨x, hx⟩⟩

/-- `intermediateFieldToAmbient hEK M ≤ K`. -/
theorem intermediateFieldToAmbient_le {F L : Type*} [Field F] [Field L] [Algebra F L]
    {E K : IntermediateField F L} (hEK : E ≤ K)
    (M : let _ : Algebra E K := (IntermediateField.inclusion hEK).toRingHom.toAlgebra
      IntermediateField E K) :
    intermediateFieldToAmbient hEK M ≤ K := fun _ ⟨hx, _⟩ => hx

/-- If `M : IntermediateField E K` is differential with respect to `hK.restrictDerivation`, then
`intermediateFieldToAmbient hEK M` is differential with respect to `D_L`. -/
theorem isDifferentialIntermediateField_intermediateFieldToAmbient {F L : Type*} [Field F] [Field L]
    [Algebra F L] {D_L : Derivation ℤ L L} {E K : IntermediateField F L} (hEK : E ≤ K)
    (hK : K.IsDifferentialIntermediateField D_L)
    {M : let _ : Algebra E K := (IntermediateField.inclusion hEK).toRingHom.toAlgebra
      IntermediateField E K}
    (hM : let _ : Algebra E K := (IntermediateField.inclusion hEK).toRingHom.toAlgebra
      M.IsDifferentialIntermediateField hK.restrictDerivation) :
    (intermediateFieldToAmbient hEK M).IsDifferentialIntermediateField D_L := by
  rintro x ⟨hxK, hxM⟩
  refine ⟨hK hxK, ?_⟩
  change hK.restrictDerivation ⟨x, hxK⟩ ∈ M
  exact hM hxM

/-- Views an ambient intermediate field `M` with `E ≤ M` (intended `M ≤ K`) as an element of
`IntermediateField E K` via intersection with `K`. -/
def intermediateFieldOfLe {F L : Type*} [Field F] [Field L] [Algebra F L]
    {E K : IntermediateField F L} (hEK : E ≤ K) {M : IntermediateField F L} (hEM : E ≤ M) :
    let _ : Algebra E K := (IntermediateField.inclusion hEK).toRingHom.toAlgebra
    IntermediateField E K :=
  let _ : Algebra E K := (IntermediateField.inclusion hEK).toRingHom.toAlgebra
  { carrier := {x : K | x.1 ∈ M}
    zero_mem' := M.zero_mem
    one_mem' := M.one_mem
    add_mem' := fun {_ _} hx hy => M.add_mem hx hy
    mul_mem' := fun {_ _} hx hy => M.mul_mem hx hy
    inv_mem' := fun {_} hx => M.inv_mem hx
    algebraMap_mem' := fun e => hEM e.2 }

/-- Membership characterization for `intermediateFieldOfLe`. -/
theorem mem_intermediateFieldOfLe_iff {F L : Type*} [Field F] [Field L] [Algebra F L]
    {E K : IntermediateField F L} (hEK : E ≤ K) {M : IntermediateField F L} (hEM : E ≤ M)
    (x : K) :
    (let _ : Algebra E K := (IntermediateField.inclusion hEK).toRingHom.toAlgebra
     x ∈ intermediateFieldOfLe hEK hEM) ↔ (x : L) ∈ M := by
  dsimp only
  exact Iff.rfl

/-- If `M` is differential with respect to `D_L`, then `intermediateFieldOfLe hEK hEM` is
differential with respect to `hK.restrictDerivation`. -/
theorem isDifferentialIntermediateField_intermediateFieldOfLe {F L : Type*} [Field F] [Field L]
    [Algebra F L] {D_L : Derivation ℤ L L} {E K : IntermediateField F L} (hEK : E ≤ K)
    (hK : K.IsDifferentialIntermediateField D_L) {M : IntermediateField F L} (hEM : E ≤ M)
    (hM : M.IsDifferentialIntermediateField D_L) :
    let _ : Algebra E K := (IntermediateField.inclusion hEK).toRingHom.toAlgebra
    (intermediateFieldOfLe hEK hEM).IsDifferentialIntermediateField hK.restrictDerivation := by
  dsimp only
  let _ : Algebra E K := (IntermediateField.inclusion hEK).toRingHom.toAlgebra
  intro x hx
  rw [mem_intermediateFieldOfLe_iff,
    IntermediateField.IsDifferentialIntermediateField.coe_restrictDerivation_apply]
  exact hM hx

/-- Round-trip from ambient `E ≤ M ≤ K` through `intermediateFieldOfLe` back to
`intermediateFieldToAmbient`. -/
theorem intermediateFieldToAmbient_intermediateFieldOfLe {F L : Type*} [Field F] [Field L]
    [Algebra F L] {E K : IntermediateField F L} (hEK : E ≤ K) {M : IntermediateField F L}
    (hEM : E ≤ M) (hMK : M ≤ K) :
    intermediateFieldToAmbient hEK (intermediateFieldOfLe hEK hEM) = M := by
  ext x
  exact ⟨fun ⟨_, hx⟩ => hx, fun hx => ⟨hMK hx, hx⟩⟩

/-- Round-trip from `IntermediateField E K` through `intermediateFieldToAmbient` back to
`intermediateFieldOfLe`. -/
theorem intermediateFieldOfLe_intermediateFieldToAmbient {F L : Type*} [Field F] [Field L]
    [Algebra F L] {E K : IntermediateField F L} (hEK : E ≤ K)
    (M : let _ : Algebra E K := (IntermediateField.inclusion hEK).toRingHom.toAlgebra
      IntermediateField E K) :
    intermediateFieldOfLe hEK (le_intermediateFieldToAmbient hEK M) = M := by
  let _ : Algebra E K := (IntermediateField.inclusion hEK).toRingHom.toAlgebra
  ext x
  exact ⟨fun ⟨_, hx⟩ => hx, fun hx => ⟨x.2, hx⟩⟩

/-! #### Restriction homomorphism and relative semi-Galois correspondence (`E ≤ K`) -/

/-- Restriction group homomorphism `G(F_\infty / E) →* G(K / E)` whenever `E ≤ K` and `K` is a
normal intermediate field of `CompletePVClosure D_F`. -/
noncomputable def restrictDiffGalCompletePVClosure {F : Type u} [Field F] [CharZero F]
    (D_F : Derivation ℤ F F) [IsAlgClosed D_F.constantSubfield]
    {E K : IntermediateField F (CompletePVClosure D_F)} (hEK : E ≤ K)
    (hK_norm : IsNormalIntermediateField D_F K) :
    diffGalIntermediateFixingSubgroup (completePVClosureDeriv D_F) E →*
      (let _ : Algebra E K := (IntermediateField.inclusion hEK).toRingHom.toAlgebra
       Derivation.diffGal E hK_norm.isDifferentialIntermediateField.restrictDerivation) :=
  let _ : Algebra E K := (IntermediateField.inclusion hEK).toRingHom.toAlgebra
  { toFun := fun σ =>
      ⟨{ toFun := fun x =>
           ⟨(σ.1 : CompletePVClosure D_F ≃ₐ[F] CompletePVClosure D_F) x.1,
             hK_norm.mem_of_mem σ.1 x.2⟩
         invFun := fun x =>
           ⟨(σ.1⁻¹ : CompletePVClosure D_F ≃ₐ[F] CompletePVClosure D_F) x.1,
             hK_norm.mem_of_mem σ.1⁻¹ x.2⟩
         left_inv := fun x => Subtype.ext <| by
           change (σ.1 : CompletePVClosure D_F ≃ₐ[F] CompletePVClosure D_F).symm
             ((σ.1 : CompletePVClosure D_F ≃ₐ[F] CompletePVClosure D_F) x.1) = x.1
           exact (σ.1 : CompletePVClosure D_F ≃ₐ[F] CompletePVClosure D_F).symm_apply_apply x.1
         right_inv := fun x => Subtype.ext <| by
           change (σ.1 : CompletePVClosure D_F ≃ₐ[F] CompletePVClosure D_F)
             ((σ.1 : CompletePVClosure D_F ≃ₐ[F] CompletePVClosure D_F).symm x.1) = x.1
           exact (σ.1 : CompletePVClosure D_F ≃ₐ[F] CompletePVClosure D_F).apply_symm_apply x.1
         map_mul' := fun _ _ => Subtype.ext (map_mul _ _ _)
         map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
         commutes' := fun e => Subtype.ext <|
           (mem_diffGalIntermediateFixingSubgroup_iff.mp σ.2) e.1 e.2 },
       fun x => Subtype.ext <| by
         change (σ.1 : CompletePVClosure D_F ≃ₐ[F] CompletePVClosure D_F)
           (completePVClosureDeriv D_F x.1) =
           completePVClosureDeriv D_F
             ((σ.1 : CompletePVClosure D_F ≃ₐ[F] CompletePVClosure D_F) x.1)
         exact σ.1.2 x.1⟩
    map_one' := Subtype.ext <| AlgEquiv.ext fun _ => Subtype.ext rfl
    map_mul' := fun _ _ => Subtype.ext <| AlgEquiv.ext fun _ => Subtype.ext rfl }

/-- Evaluation of `restrictDiffGalCompletePVClosure` on an element `x : K`. -/
theorem coe_restrictDiffGalCompletePVClosure_apply {F : Type u} [Field F] [CharZero F]
    {D_F : Derivation ℤ F F} [IsAlgClosed D_F.constantSubfield]
    {E K : IntermediateField F (CompletePVClosure D_F)} (hEK : E ≤ K)
    (hK_norm : IsNormalIntermediateField D_F K)
    (σ : diffGalIntermediateFixingSubgroup (completePVClosureDeriv D_F) E) (x : K) :
    (let _ : Algebra E K := (IntermediateField.inclusion hEK).toRingHom.toAlgebra
     (((restrictDiffGalCompletePVClosure D_F hEK hK_norm σ :
       Derivation.diffGal E hK_norm.isDifferentialIntermediateField.restrictDerivation) :
         K ≃ₐ[E] K) x : CompletePVClosure D_F)) =
      (σ.1 : CompletePVClosure D_F ≃ₐ[F] CompletePVClosure D_F) x.1 := by
  dsimp only
  rw [restrictDiffGalCompletePVClosure]
  rfl

/-- Surjectivity of `restrictDiffGalCompletePVClosure`: every differential `E`-automorphism of a
normal intermediate field `K` extends to `CompletePVClosure D_F` fixing `E`. -/
theorem restrictDiffGalCompletePVClosure_surjective {F : Type u} [Field F] [CharZero F]
    (D_F : Derivation ℤ F F) [IsAlgClosed D_F.constantSubfield]
    {E K : IntermediateField F (CompletePVClosure D_F)} (hEK : E ≤ K)
    (hK_norm : IsNormalIntermediateField D_F K) :
    Function.Surjective (restrictDiffGalCompletePVClosure D_F hEK hK_norm) := by
  let _ : Algebra E K := (IntermediateField.inclusion hEK).toRingHom.toAlgebra
  intro τ
  obtain ⟨σ, hσ_mem, hσ_ext⟩ :=
    exists_diffGal_extends_of_le hEK hK_norm.isDifferentialIntermediateField τ
  refine ⟨⟨σ, hσ_mem⟩, Subtype.ext (AlgEquiv.ext fun x => Subtype.ext ?_)⟩
  exact (coe_restrictDiffGalCompletePVClosure_apply hEK hK_norm ⟨σ, hσ_mem⟩ x).trans (hσ_ext x)

/-- For a normal intermediate field `K` and any differential intermediate field `M` with
`E ≤ M ≤ K`, the fixed field `K^{G(K/M)}` equals `M`. -/
theorem diffFixedField_fixingSubgroup_of_isNormalIntermediateField {F : Type u} [Field F]
    [CharZero F] {D_F : Derivation ℤ F F} [IsAlgClosed D_F.constantSubfield]
    {E K : IntermediateField F (CompletePVClosure D_F)} (hEK : E ≤ K)
    (hK_norm : IsNormalIntermediateField D_F K)
    (M : let _ : Algebra E K := (IntermediateField.inclusion hEK).toRingHom.toAlgebra
      IntermediateField E K)
    (hM : let _ : Algebra E K := (IntermediateField.inclusion hEK).toRingHom.toAlgebra
      M.IsDifferentialIntermediateField
        hK_norm.isDifferentialIntermediateField.restrictDerivation) :
    (let _ : Algebra E K := (IntermediateField.inclusion hEK).toRingHom.toAlgebra
     diffFixedField
       (diffGalIntermediateFixingSubgroup
         hK_norm.isDifferentialIntermediateField.restrictDerivation M)) = M := by
  dsimp only
  let _ : Algebra E K := (IntermediateField.inclusion hEK).toRingHom.toAlgebra
  apply le_antisymm _ fun x hx τ hτ => (mem_diffGalIntermediateFixingSubgroup_iff.mp hτ) x hx
  intro x hx
  let M_amb := intermediateFieldToAmbient hEK M
  have hM_amb : M_amb.IsDifferentialIntermediateField (completePVClosureDeriv D_F) :=
    isDifferentialIntermediateField_intermediateFieldToAmbient
      hEK hK_norm.isDifferentialIntermediateField hM
  have hx_amb : x.1 ∈
      diffFixedField (diffGalIntermediateFixingSubgroup (completePVClosureDeriv D_F) M_amb) := by
    intro σ hσ
    have hσE : σ ∈ diffGalIntermediateFixingSubgroup (completePVClosureDeriv D_F) E :=
      mem_diffGalIntermediateFixingSubgroup_iff.mpr fun y hy =>
        (mem_diffGalIntermediateFixingSubgroup_iff.mp hσ) y
          (le_intermediateFieldToAmbient hEK M hy)
    let τ := restrictDiffGalCompletePVClosure D_F hEK hK_norm ⟨σ, hσE⟩
    have hτM : τ ∈
        diffGalIntermediateFixingSubgroup
          hK_norm.isDifferentialIntermediateField.restrictDerivation M := by
      rw [mem_diffGalIntermediateFixingSubgroup_iff]
      intro y hy
      apply Subtype.ext
      rw [coe_restrictDiffGalCompletePVClosure_apply]
      exact (mem_diffGalIntermediateFixingSubgroup_iff.mp hσ) y.1 ⟨y.2, hy⟩
    have hfix := (mem_diffFixedField_iff.mp hx) τ hτM
    have h1 := congrArg Subtype.val hfix
    rwa [coe_restrictDiffGalCompletePVClosure_apply] at h1
  rw [diffFixedField_fixingSubgroup_completePVClosure_eq M_amb hM_amb] at hx_amb
  exact hx_amb.2

/-- Ambient version of `diffFixedField_fixingSubgroup_of_isNormalIntermediateField`: for a normal
intermediate field `K` and any differential intermediate field `M` with `E ≤ M ≤ K`, taking the
fixed field of `G(K/M)` in `K` recovers `M`. -/
theorem diffFixedField_fixingSubgroup_ambient_of_isNormalIntermediateField {F : Type u} [Field F]
    [CharZero F] {D_F : Derivation ℤ F F} [IsAlgClosed D_F.constantSubfield]
    {E M K : IntermediateField F (CompletePVClosure D_F)} (hEK : E ≤ K) (hEM : E ≤ M)
    (hMK : M ≤ K) (hM : M.IsDifferentialIntermediateField (completePVClosureDeriv D_F))
    (hK_norm : IsNormalIntermediateField D_F K) :
    intermediateFieldToAmbient hEK
      (let _ : Algebra E K := (IntermediateField.inclusion hEK).toRingHom.toAlgebra
       diffFixedField (diffGalIntermediateFixingSubgroup
         hK_norm.isDifferentialIntermediateField.restrictDerivation
         (intermediateFieldOfLe hEK hEM))) = M := by
  let _ : Algebra E K := (IntermediateField.inclusion hEK).toRingHom.toAlgebra
  have hM_diff :
      (intermediateFieldOfLe hEK hEM).IsDifferentialIntermediateField
        hK_norm.isDifferentialIntermediateField.restrictDerivation :=
    isDifferentialIntermediateField_intermediateFieldOfLe
      hEK hK_norm.isDifferentialIntermediateField hEM hM
  rw [diffFixedField_fixingSubgroup_of_isNormalIntermediateField hEK hK_norm
    (intermediateFieldOfLe hEK hEM) hM_diff]
  exact intermediateFieldToAmbient_intermediateFieldOfLe hEK hEM hMK

/-- For differential intermediate fields `E ≤ K` with `K` normal, the fixed field `K^{G(K/E)}`
equals `E` (`⊥` in `IntermediateField E K`). -/
theorem diffFixedField_top_of_isNormalIntermediateField {F : Type u} [Field F] [CharZero F]
    {D_F : Derivation ℤ F F} [IsAlgClosed D_F.constantSubfield]
    {E K : IntermediateField F (CompletePVClosure D_F)} (hEK : E ≤ K)
    (hE : E.IsDifferentialIntermediateField (completePVClosureDeriv D_F))
    (hK_norm : IsNormalIntermediateField D_F K) :
    (let _ : Algebra E K := (IntermediateField.inclusion hEK).toRingHom.toAlgebra
     diffFixedField
       (⊤ : Subgroup
         (Derivation.diffGal E hK_norm.isDifferentialIntermediateField.restrictDerivation))) =
      (let _ : Algebra E K := (IntermediateField.inclusion hEK).toRingHom.toAlgebra
       (⊥ : IntermediateField E K)) := by
  dsimp only
  let _ : Algebra E K := (IntermediateField.inclusion hEK).toRingHom.toAlgebra
  rw [← diffGalIntermediateFixingSubgroup_bot
    hK_norm.isDifferentialIntermediateField.restrictDerivation]
  exact diffFixedField_fixingSubgroup_of_isNormalIntermediateField hEK hK_norm ⊥
    (IntermediateField.isDifferentialIntermediateField_bot
      (isDiffExtension_restrictDerivation_of_le hEK hE hK_norm.isDifferentialIntermediateField))

/-- Left-inverse property `K^{G(K/M)} = M` for the semi-Galois correspondence on differential
intermediate fields between `E` and a normal intermediate field `K`. -/
theorem leftInverse_diffFixedField_of_isNormalIntermediateField {F : Type u}
    [Field F] [CharZero F] {D_F : Derivation ℤ F F} [IsAlgClosed D_F.constantSubfield]
    {E K : IntermediateField F (CompletePVClosure D_F)} (hEK : E ≤ K)
    (hK_norm : IsNormalIntermediateField D_F K) :
    let _ : Algebra E K := (IntermediateField.inclusion hEK).toRingHom.toAlgebra
    Function.LeftInverse
      (fun H : Subgroup
          (Derivation.diffGal E hK_norm.isDifferentialIntermediateField.restrictDerivation) =>
        (⟨diffFixedField H, isDifferentialIntermediateField_diffFixedField H⟩ :
          {M : IntermediateField E K //
            M.IsDifferentialIntermediateField
              hK_norm.isDifferentialIntermediateField.restrictDerivation}))
      (fun M : {M : IntermediateField E K //
          M.IsDifferentialIntermediateField
            hK_norm.isDifferentialIntermediateField.restrictDerivation} =>
        diffGalIntermediateFixingSubgroup
          hK_norm.isDifferentialIntermediateField.restrictDerivation M.1) := by
  dsimp only
  let _ : Algebra E K := (IntermediateField.inclusion hEK).toRingHom.toAlgebra
  intro ⟨M, hM⟩
  exact Subtype.ext (diffFixedField_fixingSubgroup_of_isNormalIntermediateField hEK hK_norm M hM)

/-- Injectivity of `M ↦ G(K/M)` on differential intermediate fields between `E` and a normal
intermediate field `K`. -/
theorem fixingSubgroup_injective_of_isNormalIntermediateField {F : Type u} [Field F] [CharZero F]
    {D_F : Derivation ℤ F F} [IsAlgClosed D_F.constantSubfield]
    {E K : IntermediateField F (CompletePVClosure D_F)} (hEK : E ≤ K)
    (hK_norm : IsNormalIntermediateField D_F K) :
    let _ : Algebra E K := (IntermediateField.inclusion hEK).toRingHom.toAlgebra
    Function.Injective
      (fun M : {M : IntermediateField E K //
          M.IsDifferentialIntermediateField
            hK_norm.isDifferentialIntermediateField.restrictDerivation} =>
        diffGalIntermediateFixingSubgroup
          hK_norm.isDifferentialIntermediateField.restrictDerivation M.1) :=
  (leftInverse_diffFixedField_of_isNormalIntermediateField hEK hK_norm).injective

/-- `Set.InjOn` formulation of the semi-Galois correspondence `M ↦ G(K/M)` on differential
intermediate fields between `E` and a normal intermediate field `K`. -/
theorem fixingSubgroup_injOn_of_isNormalIntermediateField {F : Type u} [Field F] [CharZero F]
    {D_F : Derivation ℤ F F} [IsAlgClosed D_F.constantSubfield]
    {E K : IntermediateField F (CompletePVClosure D_F)} (hEK : E ≤ K)
    (hK_norm : IsNormalIntermediateField D_F K) :
    let _ : Algebra E K := (IntermediateField.inclusion hEK).toRingHom.toAlgebra
    Set.InjOn
      (diffGalIntermediateFixingSubgroup
        hK_norm.isDifferentialIntermediateField.restrictDerivation)
      {M : IntermediateField E K |
        M.IsDifferentialIntermediateField
          hK_norm.isDifferentialIntermediateField.restrictDerivation} := by
  dsimp only
  let _ : Algebra E K := (IntermediateField.inclusion hEK).toRingHom.toAlgebra
  intro M₁ hM₁ M₂ hM₂ h12
  have h := congrArg (diffFixedField (F := E)
    (D_E := hK_norm.isDifferentialIntermediateField.restrictDerivation)) h12
  rwa [diffFixedField_fixingSubgroup_of_isNormalIntermediateField hEK hK_norm M₁ hM₁,
    diffFixedField_fixingSubgroup_of_isNormalIntermediateField hEK hK_norm M₂ hM₂] at h

/-! #### Base-field specialization (`E = ⊥`, over `F`) -/

/-- Base-field restriction homomorphism `G(F_\infty / F) →* G(K / F)` for any normal
intermediate field `K` of `CompletePVClosure D_F`. -/
noncomputable def restrictDiffGalBaseCompletePVClosure {F : Type u} [Field F] [CharZero F]
    (D_F : Derivation ℤ F F) [IsAlgClosed D_F.constantSubfield]
    {K : IntermediateField F (CompletePVClosure D_F)} (hK_norm : IsNormalIntermediateField D_F K) :
    Derivation.diffGal F (completePVClosureDeriv D_F) →*
      Derivation.diffGal F hK_norm.isDifferentialIntermediateField.restrictDerivation where
  toFun σ :=
    ⟨{ toFun := fun x =>
         ⟨(σ : CompletePVClosure D_F ≃ₐ[F] CompletePVClosure D_F) x.1,
           hK_norm.mem_of_mem σ x.2⟩
       invFun := fun x =>
         ⟨(σ⁻¹ : CompletePVClosure D_F ≃ₐ[F] CompletePVClosure D_F) x.1,
           hK_norm.mem_of_mem σ⁻¹ x.2⟩
       left_inv := fun x => Subtype.ext <| by
         change (σ : CompletePVClosure D_F ≃ₐ[F] CompletePVClosure D_F).symm
           ((σ : CompletePVClosure D_F ≃ₐ[F] CompletePVClosure D_F) x.1) = x.1
         exact (σ : CompletePVClosure D_F ≃ₐ[F] CompletePVClosure D_F).symm_apply_apply x.1
       right_inv := fun x => Subtype.ext <| by
         change (σ : CompletePVClosure D_F ≃ₐ[F] CompletePVClosure D_F)
           ((σ : CompletePVClosure D_F ≃ₐ[F] CompletePVClosure D_F).symm x.1) = x.1
         exact (σ : CompletePVClosure D_F ≃ₐ[F] CompletePVClosure D_F).apply_symm_apply x.1
       map_mul' := fun _ _ => Subtype.ext (map_mul _ _ _)
       map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
       commutes' := fun f => Subtype.ext <|
         (σ : CompletePVClosure D_F ≃ₐ[F] CompletePVClosure D_F).commutes f },
     fun x => Subtype.ext <| by
       change (σ : CompletePVClosure D_F ≃ₐ[F] CompletePVClosure D_F)
         (completePVClosureDeriv D_F x.1) =
         completePVClosureDeriv D_F
           ((σ : CompletePVClosure D_F ≃ₐ[F] CompletePVClosure D_F) x.1)
       exact σ.2 x.1⟩
  map_one' := Subtype.ext <| AlgEquiv.ext fun _ => Subtype.ext rfl
  map_mul' := fun _ _ => Subtype.ext <| AlgEquiv.ext fun _ => Subtype.ext rfl

/-- Evaluation formula for `restrictDiffGalBaseCompletePVClosure`. -/
@[simp, grind =]
theorem coe_restrictDiffGalBaseCompletePVClosure_apply {F : Type u} [Field F] [CharZero F]
    {D_F : Derivation ℤ F F} [IsAlgClosed D_F.constantSubfield]
    {K : IntermediateField F (CompletePVClosure D_F)} (hK_norm : IsNormalIntermediateField D_F K)
    (σ : Derivation.diffGal F (completePVClosureDeriv D_F)) (x : K) :
    ((restrictDiffGalBaseCompletePVClosure D_F hK_norm σ : K ≃ₐ[F] K) x : CompletePVClosure D_F) =
      (σ : CompletePVClosure D_F ≃ₐ[F] CompletePVClosure D_F) x.1 := by
  rw [restrictDiffGalBaseCompletePVClosure]
  rfl

/-- Surjectivity of `restrictDiffGalBaseCompletePVClosure`: every differential `F`-automorphism of
a normal intermediate field `K` lifts to `CompletePVClosure D_F`. -/
theorem restrictDiffGalBaseCompletePVClosure_surjective {F : Type u} [Field F] [CharZero F]
    (D_F : Derivation ℤ F F) [IsAlgClosed D_F.constantSubfield]
    {K : IntermediateField F (CompletePVClosure D_F)} (hK_norm : IsNormalIntermediateField D_F K) :
    Function.Surjective (restrictDiffGalBaseCompletePVClosure D_F hK_norm) := fun τ => by
  obtain ⟨σ, hσ⟩ :=
    exists_diffGal_extends_of_intermediateField hK_norm.isDifferentialIntermediateField τ
  exact ⟨σ, Subtype.ext (AlgEquiv.ext fun x => Subtype.ext (hσ x))⟩

/-- Base-field fixed-field theorem: for a normal intermediate field `K` of `CompletePVClosure D_F`,
every differential intermediate field `M : IntermediateField F K` satisfies `K^{G(K/M)} = M`. -/
theorem diffFixedField_fixingSubgroup_of_isNormalIntermediateField_base {F : Type u} [Field F]
    [CharZero F] {D_F : Derivation ℤ F F} [IsAlgClosed D_F.constantSubfield]
    {K : IntermediateField F (CompletePVClosure D_F)} (hK_norm : IsNormalIntermediateField D_F K)
    (M : IntermediateField F K)
    (hM : M.IsDifferentialIntermediateField
      hK_norm.isDifferentialIntermediateField.restrictDerivation) :
    diffFixedField
      (diffGalIntermediateFixingSubgroup
        hK_norm.isDifferentialIntermediateField.restrictDerivation M) = M := by
  apply le_antisymm _ fun x hx τ hτ => (mem_diffGalIntermediateFixingSubgroup_iff.mp hτ) x hx
  intro x hx
  let M_amb : IntermediateField F (CompletePVClosure D_F) := M.map K.val
  have hKval_diff : Derivation.IsDifferentialAlgHom
      hK_norm.isDifferentialIntermediateField.restrictDerivation
      (completePVClosureDeriv D_F) K.val := fun y =>
    (IntermediateField.IsDifferentialIntermediateField.coe_restrictDerivation_apply
      hK_norm.isDifferentialIntermediateField y).symm
  have hM_amb : M_amb.IsDifferentialIntermediateField (completePVClosureDeriv D_F) :=
    isDifferentialIntermediateField_map hKval_diff hM
  have hx_amb : x.1 ∈
      diffFixedField (diffGalIntermediateFixingSubgroup (completePVClosureDeriv D_F) M_amb) := by
    intro σ hσ
    let τ := restrictDiffGalBaseCompletePVClosure D_F hK_norm σ
    have hτM : τ ∈
        diffGalIntermediateFixingSubgroup
          hK_norm.isDifferentialIntermediateField.restrictDerivation M := by
      rw [mem_diffGalIntermediateFixingSubgroup_iff]
      intro y hy
      apply Subtype.ext
      rw [coe_restrictDiffGalBaseCompletePVClosure_apply]
      exact (mem_diffGalIntermediateFixingSubgroup_iff.mp hσ) y.1 ⟨y, hy, rfl⟩
    have hfix := (mem_diffFixedField_iff.mp hx) τ hτM
    have h1 := congrArg Subtype.val hfix
    rwa [coe_restrictDiffGalBaseCompletePVClosure_apply] at h1
  rw [diffFixedField_fixingSubgroup_completePVClosure_eq M_amb hM_amb] at hx_amb
  rw [IntermediateField.mem_map] at hx_amb
  obtain ⟨y, hy, hyx⟩ := hx_amb
  exact Subtype.ext hyx ▸ hy

/-- Base-field fixed-field theorem: for a normal intermediate field `K` of `CompletePVClosure D_F`,
`K^{G(K/F)} = F` (`diffFixedField ⊤ = ⊥`). -/
theorem diffFixedField_top_of_isNormalIntermediateField_base {F : Type u} [Field F] [CharZero F]
    {D_F : Derivation ℤ F F} [IsAlgClosed D_F.constantSubfield]
    {K : IntermediateField F (CompletePVClosure D_F)} (hK_norm : IsNormalIntermediateField D_F K) :
    diffFixedField
      (⊤ : Subgroup
        (Derivation.diffGal F hK_norm.isDifferentialIntermediateField.restrictDerivation)) = ⊥ := by
  rw [← diffGalIntermediateFixingSubgroup_bot
    hK_norm.isDifferentialIntermediateField.restrictDerivation]
  exact diffFixedField_fixingSubgroup_of_isNormalIntermediateField_base hK_norm ⊥
    (IntermediateField.isDifferentialIntermediateField_bot
      (isDiffExtension_restrictDerivation_left (isDiffExtension_completePVClosure D_F)
        hK_norm.isDifferentialIntermediateField))

/-- Ambient base-field version: for a normal intermediate field `K` and differential intermediate
field `M ≤ K`, pulling `M` back to `K`, taking its fixing subgroup, taking the fixed field in `K`,
and pushing forward into `CompletePVClosure D_F` recovers `M`. -/
theorem map_diffFixedField_fixingSubgroup_base {F : Type u} [Field F] [CharZero F]
    {D_F : Derivation ℤ F F} [IsAlgClosed D_F.constantSubfield]
    {M K : IntermediateField F (CompletePVClosure D_F)} (hMK : M ≤ K)
    (hM : M.IsDifferentialIntermediateField (completePVClosureDeriv D_F))
    (hK_norm : IsNormalIntermediateField D_F K) :
    (diffFixedField
      (diffGalIntermediateFixingSubgroup
        hK_norm.isDifferentialIntermediateField.restrictDerivation (M.comap K.val))).map
        K.val = M := by
  have hKval_diff : Derivation.IsDifferentialAlgHom
      hK_norm.isDifferentialIntermediateField.restrictDerivation
      (completePVClosureDeriv D_F) K.val := fun y =>
    (IntermediateField.IsDifferentialIntermediateField.coe_restrictDerivation_apply
      hK_norm.isDifferentialIntermediateField y).symm
  have hM_diff :
      (M.comap K.val).IsDifferentialIntermediateField
        hK_norm.isDifferentialIntermediateField.restrictDerivation :=
    isDifferentialIntermediateField_comap hKval_diff hM
  rw [diffFixedField_fixingSubgroup_of_isNormalIntermediateField_base
    hK_norm (M.comap K.val) hM_diff]
  ext x
  exact ⟨fun ⟨y, hy, hyx⟩ => hyx ▸ hy, fun hx => ⟨⟨x, hMK hx⟩, hx, rfl⟩⟩

/-- Base-field left-inverse property `K^{G(K/M)} = M` for differential intermediate fields of a
normal intermediate field `K`. -/
theorem leftInverse_diffFixedField_fixingSubgroup_base {F : Type u} [Field F] [CharZero F]
    {D_F : Derivation ℤ F F} [IsAlgClosed D_F.constantSubfield]
    {K : IntermediateField F (CompletePVClosure D_F)} (hK_norm : IsNormalIntermediateField D_F K) :
    Function.LeftInverse
      (fun H : Subgroup
          (Derivation.diffGal F hK_norm.isDifferentialIntermediateField.restrictDerivation) =>
        (⟨diffFixedField H, isDifferentialIntermediateField_diffFixedField H⟩ :
          {M : IntermediateField F K //
            M.IsDifferentialIntermediateField
              hK_norm.isDifferentialIntermediateField.restrictDerivation}))
      (fun M : {M : IntermediateField F K //
          M.IsDifferentialIntermediateField
            hK_norm.isDifferentialIntermediateField.restrictDerivation} =>
        diffGalIntermediateFixingSubgroup
          hK_norm.isDifferentialIntermediateField.restrictDerivation M.1) := fun ⟨M, hM⟩ =>
  Subtype.ext (diffFixedField_fixingSubgroup_of_isNormalIntermediateField_base hK_norm M hM)

/-- Base-field injectivity of `M ↦ G(K/M)` on differential intermediate fields of a normal
intermediate field `K`. -/
theorem fixingSubgroup_injective_of_isNormalIntermediateField_base {F : Type u} [Field F]
    [CharZero F] {D_F : Derivation ℤ F F} [IsAlgClosed D_F.constantSubfield]
    {K : IntermediateField F (CompletePVClosure D_F)} (hK_norm : IsNormalIntermediateField D_F K) :
    Function.Injective
      (fun M : {M : IntermediateField F K //
          M.IsDifferentialIntermediateField
            hK_norm.isDifferentialIntermediateField.restrictDerivation} =>
        diffGalIntermediateFixingSubgroup
          hK_norm.isDifferentialIntermediateField.restrictDerivation M.1) :=
  (leftInverse_diffFixedField_fixingSubgroup_base hK_norm).injective

/-- Base-field `Set.InjOn` formulation of the semi-Galois correspondence `M ↦ G(K/M)` on
differential intermediate fields of a normal intermediate field `K`. -/
theorem fixingSubgroup_injOn_of_isNormalIntermediateField_base {F : Type u} [Field F] [CharZero F]
    {D_F : Derivation ℤ F F} [IsAlgClosed D_F.constantSubfield]
    {K : IntermediateField F (CompletePVClosure D_F)} (hK_norm : IsNormalIntermediateField D_F K) :
    Set.InjOn
      (diffGalIntermediateFixingSubgroup
        hK_norm.isDifferentialIntermediateField.restrictDerivation)
      {M : IntermediateField F K |
        M.IsDifferentialIntermediateField
          hK_norm.isDifferentialIntermediateField.restrictDerivation} := by
  intro M₁ hM₁ M₂ hM₂ h12
  have h := congrArg (diffFixedField (F := F)
    (D_E := hK_norm.isDifferentialIntermediateField.restrictDerivation)) h12
  rwa [diffFixedField_fixingSubgroup_of_isNormalIntermediateField_base hK_norm M₁ hM₁,
    diffFixedField_fixingSubgroup_of_isNormalIntermediateField_base hK_norm M₂ hM₂] at h

end SemiGaloisCorrespondence

end Papers.arxiv_2203_00705
