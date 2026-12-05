module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Răzvan Diaconescu, "Non-determinsitic
   algebraic rewriting as adjunction", arXiv:2204.12133v1, https://arxiv.org/abs/2204.12133.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_12133.POAAmalgamation

/-!
# Theory Pushouts, Theory Amalgamation, and Compositionality of Rewriting

Formalization of the theory and rewriting amalgamation theorems from Section 6
of Răzvan Diaconescu, *Non-deterministic Algebraic Rewriting as Adjunction* (`arXiv:2204.12133v1`),
under standard Lean axioms: `MSA` and `POA` theories and theory morphisms (`MSTheory`,
`MSTheoryHom`, `instCategoryMSTheory`, `POATheory`, `POATheoryHom`, `instCategoryPOATheory`),
pushouts and amalgamation of theory morphisms (`msTheory_isPushout_of_sigPushout`,
`poaTheory_isPushout_of_sigPushout`, `msTheory_amalgamation_of_isPushout`,
`poaTheory_amalgamation_of_isPushout`), and compositionality of algebraic rewriting
(`rewPOA_reduct_eq_iff`, `rewriting_amalgamation`, `rewriting_amalgamation_sortwise`,
`rewriting_amalgamation_set_union`).

## Main declarations

- `Papers.arxiv_2204_12133.MSTheory`, `Papers.arxiv_2204_12133.MSTheoryHom`,
  `Papers.arxiv_2204_12133.MSTheoryCat`, `Papers.arxiv_2204_12133.instCategoryMSTheory`,
  `Papers.arxiv_2204_12133.POATheory`, `Papers.arxiv_2204_12133.POATheoryHom`,
  `Papers.arxiv_2204_12133.POATheoryCat`, `Papers.arxiv_2204_12133.instCategoryPOATheory`
- `Papers.arxiv_2204_12133.msTheory_isPushout_of_sigPushout`,
  `Papers.arxiv_2204_12133.poaTheory_isPushout_of_sigPushout`,
  `Papers.arxiv_2204_12133.exists_msTheory_pushout`,
  `Papers.arxiv_2204_12133.exists_poaTheory_pushout`
- `Papers.arxiv_2204_12133.IsMSTheoryAmalgamationSquare`,
  `Papers.arxiv_2204_12133.IsPOATheoryAmalgamationSquare`,
  `Papers.arxiv_2204_12133.msTheory_amalgamation_of_isPushout`,
  `Papers.arxiv_2204_12133.poaTheory_amalgamation_of_isPushout`
- `Papers.arxiv_2204_12133.rewPOA_reduct_eq_iff`,
  `Papers.arxiv_2204_12133.rewriting_amalgamation`,
  `Papers.arxiv_2204_12133.rewriting_amalgamation_sortwise`,
  `Papers.arxiv_2204_12133.rewriting_amalgamation_set_union`

## Source correspondence

- `RewAdj.tex` (`arXiv:2204.12133v1`), Section 6 (,
  lines 2558–2688):
  - Theories & Fact 2 (lines 2558–2569): `MSTheory`, `MSTheoryHom`, `instCategoryMSTheory`,
    `POATheory`, `POATheoryHom`, `instCategoryPOATheory`.
  - Proposition 6.2 (, lines 2574–2577):
    `msTheory_isPushout_of_sigPushout`, `poaTheory_isPushout_of_sigPushout`,
    `exists_msTheory_pushout`, `exists_poaTheory_pushout`.
  - Proposition 6.3 (, lines 2579–2582): `IsMSTheoryAmalgamationSquare`,
    `IsPOATheoryAmalgamationSquare`, `msTheory_amalgamation_of_isPushout`,
    `poaTheory_amalgamation_of_isPushout`.
  - Theorem 6.4 (lines 2604–2688): `rewPOA_reduct_eq_iff`, `rewriting_amalgamation`,
    `rewriting_amalgamation_sortwise`, `rewriting_amalgamation_set_union`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2204_12133

open ManySortedAlgebra CategoryTheory CategoryTheory.Limits

universe u v

/-! ### 4. Theories, Theory Morphisms, Pushouts, and Theory Amalgamation -/

/-- A many-sorted theory `(sig, axioms)` consisting of an `MSA` signature and a set of sentences. -/
@[ext] structure MSTheory : Type (u + 1) where
  /-- Underlying `MSA` signature. -/
  sig : MSASignature.{u}
  /-- Set of `MSA` axioms over `sig`. -/
  axioms : Set (MSSentence sig)

namespace MSTheory
/-- A `sig`-algebra `A` models an `MSTheory T` iff `A` realizes every sentence in `T.axioms`. -/
def Models (T : MSTheory.{u}) (A : MSAlgebra.{u, v} T.sig) : Prop :=
  ManySortedAlgebra.MSTheory.Models A T.axioms
@[simp, grind =] lemma models_iff (T : MSTheory.{u}) (A : MSAlgebra.{u, v} T.sig) :
    T.Models A ↔ ∀ ρ ∈ T.axioms, ρ.Realize A := Iff.rfl
end MSTheory

/-- Theory morphism `T₁ → T₂` in model universe `v`: a signature morphism whose reduct maps
every `T₂`-model in universe `v` to a `T₁`-model. -/
@[ext] structure MSTheoryHom (T₁ T₂ : MSTheory.{u}) : Type u where
  /-- Underlying `MSA` signature morphism. -/
  hom : T₁.sig ⟶ T₂.sig
  /-- Reducts of `T₂`-models in universe `v` are `T₁`-models. -/
  reduct_models : ∀ (A : MSAlgebra.{u, v} T₂.sig), T₂.Models A → T₁.Models (A.reduct hom)

namespace MSTheoryHom
/-- Identity theory morphism on `T`. -/
protected def id (T : MSTheory.{u}) : MSTheoryHom.{u, v} T T where
  hom := 𝟙 T.sig; reduct_models A hA := by simpa [msaCat_id_eq] using hA
/-- Composition of `MSA` theory morphisms `ψ ∘ φ`. -/
def comp {T₁ T₂ T₃ : MSTheory.{u}}
    (ψ : MSTheoryHom.{u, v} T₂ T₃) (φ : MSTheoryHom.{u, v} T₁ T₂) : MSTheoryHom.{u, v} T₁ T₃ where
  hom := φ.hom ≫ ψ.hom
  reduct_models A hA := by
    rw [msaCat_comp_eq, ← MSAlgebra.reduct_comp]
    exact φ.reduct_models (A.reduct ψ.hom) (ψ.reduct_models A hA)
/-- Any signature morphism mapping `T₁.axioms` into `T₂.axioms` induces an `MSTheoryHom`. -/
def ofSubset {T₁ T₂ : MSTheory.{u}} (φ : T₁.sig ⟶ T₂.sig)
    (hsub : φ.mapSentence '' T₁.axioms ⊆ T₂.axioms) : MSTheoryHom.{u, v} T₁ T₂ where
  hom := φ
  reduct_models A hA ρ hρ :=
    (msSentence_realize_map φ A ρ).mp (hA (φ.mapSentence ρ) (hsub ⟨ρ, hρ, rfl⟩))
@[simp] lemma id_hom (T : MSTheory.{u}) : (MSTheoryHom.id.{u, v} T).hom = 𝟙 T.sig := rfl
@[simp] lemma comp_hom {T₁ T₂ T₃ : MSTheory.{u}}
    (ψ : MSTheoryHom.{u, v} T₂ T₃) (φ : MSTheoryHom.{u, v} T₁ T₂) :
    (ψ.comp φ).hom = φ.hom ≫ ψ.hom := rfl
end MSTheoryHom

/-- Universe-indexed object wrapper for `MSTheory.{u}` carrying the `Category` instance
parameterized by model universe `v`. -/
@[ext] structure MSTheoryCat : Type (u + 1) where
  /-- Underlying `MSA` theory. -/
  theory : MSTheory.{u}
  /-- Proof-irrelevant witness recording model universe `v`. -/
  univWitness : Nonempty (PUnit.{v + 1}) := ⟨.unit⟩

/-- Embeds an `MSTheory.{u}` as an object of `MSTheoryCat.{u, v}`. -/
abbrev MSTheory.toCat (T : MSTheory.{u}) : MSTheoryCat.{u, v} := { theory := T }

/-- Category structure on `MSTheoryCat.{u, v}` with morphisms `MSTheoryHom.{u, v}`. -/
instance instCategoryMSTheory : Category.{u, u + 1} MSTheoryCat.{u, v} where
  Hom T₁ T₂ := MSTheoryHom.{u, v} T₁.theory T₂.theory
  id T := MSTheoryHom.id.{u, v} T.theory; comp φ ψ := MSTheoryHom.comp ψ φ
  id_comp _ := MSTheoryHom.ext (Category.id_comp _)
  comp_id _ := MSTheoryHom.ext (Category.comp_id _)
  assoc _ _ _ := MSTheoryHom.ext (Category.assoc _ _ _)

/-- A `POA` theory `(sig, axioms)` consisting of a `POA` signature and a set of `POA` sentences. -/
@[ext] structure POATheory : Type (u + 1) where
  /-- Underlying `POA` signature. -/
  sig : POASignature.{u}
  /-- Set of `POA` axioms over `sig`. -/
  axioms : Set (POASentence sig)

namespace POATheory
/-- A `POA` algebra `A` models `T : POATheory` iff `A` realizes every sentence in `T.axioms`. -/
def Models (T : POATheory.{u}) (A : POAlgebra.{u, v} T.sig) : Prop := POATheoryModels A T.axioms
@[simp, grind =] lemma models_iff (T : POATheory.{u}) (A : POAlgebra.{u, v} T.sig) :
    T.Models A ↔ ∀ ρ ∈ T.axioms, ρ.Realize A := Iff.rfl
end POATheory

/-- `POA` theory morphism `T₁ → T₂` in model universe `v`: a `POA` signature morphism whose reduct
maps every `T₂`-model in universe `v` to a `T₁`-model. -/
@[ext] structure POATheoryHom (T₁ T₂ : POATheory.{u}) : Type u where
  /-- Underlying `POA` signature morphism. -/
  hom : T₁.sig ⟶ T₂.sig
  /-- Reducts of `T₂`-models in universe `v` are `T₁`-models. -/
  reduct_models : ∀ (A : POAlgebra.{u, v} T₂.sig), T₂.Models A → T₁.Models (A.reduct hom)

namespace POATheoryHom
/-- Identity `POA` theory morphism on `T`. -/
protected def id (T : POATheory.{u}) : POATheoryHom.{u, v} T T where
  hom := 𝟙 T.sig; reduct_models A hA := by simpa [poaCat_id_eq] using hA
/-- Composition of `POA` theory morphisms `ψ ∘ φ`. -/
def comp {T₁ T₂ T₃ : POATheory.{u}}
    (ψ : POATheoryHom.{u, v} T₂ T₃) (φ : POATheoryHom.{u, v} T₁ T₂) :
    POATheoryHom.{u, v} T₁ T₃ where
  hom := φ.hom ≫ ψ.hom
  reduct_models A hA := by
    rw [poaCat_comp_eq, ← POAlgebra.reduct_comp]
    exact φ.reduct_models (A.reduct ψ.hom) (ψ.reduct_models A hA)
/-- Any `POA` signature morphism mapping `T₁.axioms` into `T₂.axioms` induces a `POATheoryHom`. -/
def ofSubset {T₁ T₂ : POATheory.{u}} (φ : T₁.sig ⟶ T₂.sig)
    (hsub : φ.mapPOASentence '' T₁.axioms ⊆ T₂.axioms) : POATheoryHom.{u, v} T₁ T₂ where
  hom := φ
  reduct_models A hA ρ hρ :=
    (poaSentence_realize_map φ A ρ).mp (hA (φ.mapPOASentence ρ) (hsub ⟨ρ, hρ, rfl⟩))
@[simp] lemma id_hom (T : POATheory.{u}) : (POATheoryHom.id.{u, v} T).hom = 𝟙 T.sig := rfl
@[simp] lemma comp_hom {T₁ T₂ T₃ : POATheory.{u}}
    (ψ : POATheoryHom.{u, v} T₂ T₃) (φ : POATheoryHom.{u, v} T₁ T₂) :
    (ψ.comp φ).hom = φ.hom ≫ ψ.hom := rfl
end POATheoryHom

/-- Universe-indexed object wrapper for `POATheory.{u}` carrying the `Category` instance
parameterized by model universe `v`. -/
@[ext] structure POATheoryCat : Type (u + 1) where
  /-- Underlying `POA` theory. -/
  theory : POATheory.{u}
  /-- Proof-irrelevant witness recording model universe `v`. -/
  univWitness : Nonempty (PUnit.{v + 1}) := ⟨.unit⟩

/-- Embeds a `POATheory.{u}` as an object of `POATheoryCat.{u, v}`. -/
abbrev POATheory.toCat (T : POATheory.{u}) : POATheoryCat.{u, v} := { theory := T }

/-- Category structure on `POATheoryCat.{u, v}` with morphisms `POATheoryHom.{u, v}`. -/
instance instCategoryPOATheory : Category.{u, u + 1} POATheoryCat.{u, v} where
  Hom T₁ T₂ := POATheoryHom.{u, v} T₁.theory T₂.theory
  id T := POATheoryHom.id.{u, v} T.theory; comp φ ψ := POATheoryHom.comp ψ φ
  id_comp _ := POATheoryHom.ext (Category.id_comp _)
  comp_id _ := POATheoryHom.ext (Category.comp_id _)
  assoc _ _ _ := POATheoryHom.ext (Category.assoc _ _ _)

/-- Pushout of `MSA` theory morphisms inheriting any pushout of underlying signatures by taking the
union of translated axiom sets `θ₁(E₁) ∪ θ₂(E₂)`. -/
theorem msTheory_isPushout_of_sigPushout {T T₁ T₂ : MSTheoryCat.{u, v}}
    {φ₁ : T ⟶ T₁} {φ₂ : T ⟶ T₂} {sig' : MSASignature.{u}}
    {θ₁ : T₁.theory.sig ⟶ sig'} {θ₂ : T₂.theory.sig ⟶ sig'}
    (hpo : IsPushout φ₁.hom φ₂.hom θ₁ θ₂) :
    let T' : MSTheoryCat.{u, v} :=
      MSTheory.toCat ⟨sig', θ₁.mapSentence '' T₁.theory.axioms ∪ θ₂.mapSentence '' T₂.theory.axioms⟩
    let ι₁ : T₁ ⟶ T' := MSTheoryHom.ofSubset θ₁ Set.subset_union_left
    let ι₂ : T₂ ⟶ T' := MSTheoryHom.ofSubset θ₂ Set.subset_union_right
    IsPushout φ₁ φ₂ ι₁ ι₂ := by
  intro T' ι₁ ι₂
  refine IsPushout.mk' (MSTheoryHom.ext hpo.w)
    (fun _ _ _ h₁ h₂ ↦ MSTheoryHom.ext
      (hpo.hom_ext (congrArg MSTheoryHom.hom h₁) (congrArg MSTheoryHom.hom h₂)))
    fun W ψ₁ ψ₂ hcomm ↦ ?_
  obtain ⟨χ, hχ1, hχ2⟩ := hpo.exists_desc ψ₁.hom ψ₂.hom (congrArg MSTheoryHom.hom hcomm)
  refine ⟨⟨χ, fun A hA ρ hρ ↦ ?_⟩, MSTheoryHom.ext hχ1, MSTheoryHom.ext hχ2⟩
  rcases hρ with ⟨ρ₁, hρ₁, rfl⟩ | ⟨ρ₂, hρ₂, rfl⟩
  · rw [msSentence_realize_map, MSAlgebra.reduct_comp, ← msaCat_comp_eq, hχ1]
    exact ψ₁.reduct_models A hA ρ₁ hρ₁
  · rw [msSentence_realize_map, MSAlgebra.reduct_comp, ← msaCat_comp_eq, hχ2]
    exact ψ₂.reduct_models A hA ρ₂ hρ₂

/-- Every span of `MSA` theory morphisms admits a pushout inheriting the canonical signature
pushout. -/
theorem exists_msTheory_pushout {T T₁ T₂ : MSTheoryCat.{u, v}} (φ₁ : T ⟶ T₁) (φ₂ : T ⟶ T₂) :
    ∃ (T' : MSTheoryCat.{u, v}) (ι₁ : T₁ ⟶ T') (ι₂ : T₂ ⟶ T'),
      IsPushout φ₁ φ₂ ι₁ ι₂ ∧ IsPushout φ₁.hom φ₂.hom ι₁.hom ι₂.hom := by
  have hsig := isPushout_msaPushout φ₁.hom φ₂.hom
  exact ⟨MSTheory.toCat ⟨msaPushout φ₁.hom φ₂.hom,
      (msaPushoutInl φ₁.hom φ₂.hom).mapSentence '' T₁.theory.axioms ∪
      (msaPushoutInr φ₁.hom φ₂.hom).mapSentence '' T₂.theory.axioms⟩,
    MSTheoryHom.ofSubset (msaPushoutInl φ₁.hom φ₂.hom) Set.subset_union_left,
    MSTheoryHom.ofSubset (msaPushoutInr φ₁.hom φ₂.hom) Set.subset_union_right,
    msTheory_isPushout_of_sigPushout hsig, hsig⟩

/-- Pushout of `POA` theory morphisms inheriting any pushout of underlying signatures by taking the
union of translated axiom sets `θ₁(E₁) ∪ θ₂(E₂)`. -/
theorem poaTheory_isPushout_of_sigPushout {T T₁ T₂ : POATheoryCat.{u, v}}
    {φ₁ : T ⟶ T₁} {φ₂ : T ⟶ T₂} {sig' : POASignature.{u}}
    {θ₁ : T₁.theory.sig ⟶ sig'} {θ₂ : T₂.theory.sig ⟶ sig'}
    (hpo : IsPushout φ₁.hom φ₂.hom θ₁ θ₂) :
    let T' : POATheoryCat.{u, v} := POATheory.toCat
      ⟨sig', θ₁.mapPOASentence '' T₁.theory.axioms ∪ θ₂.mapPOASentence '' T₂.theory.axioms⟩
    let ι₁ : T₁ ⟶ T' := POATheoryHom.ofSubset θ₁ Set.subset_union_left
    let ι₂ : T₂ ⟶ T' := POATheoryHom.ofSubset θ₂ Set.subset_union_right
    IsPushout φ₁ φ₂ ι₁ ι₂ := by
  intro T' ι₁ ι₂
  refine IsPushout.mk' (POATheoryHom.ext hpo.w)
    (fun _ _ _ h₁ h₂ ↦ POATheoryHom.ext
      (hpo.hom_ext (congrArg POATheoryHom.hom h₁) (congrArg POATheoryHom.hom h₂)))
    fun W ψ₁ ψ₂ hcomm ↦ ?_
  obtain ⟨χ, hχ1, hχ2⟩ := hpo.exists_desc ψ₁.hom ψ₂.hom (congrArg POATheoryHom.hom hcomm)
  refine ⟨⟨χ, fun A hA ρ hρ ↦ ?_⟩, POATheoryHom.ext hχ1, POATheoryHom.ext hχ2⟩
  rcases hρ with ⟨ρ₁, hρ₁, rfl⟩ | ⟨ρ₂, hρ₂, rfl⟩
  · rw [poaSentence_realize_map, POAlgebra.reduct_comp, ← poaCat_comp_eq, hχ1]
    exact ψ₁.reduct_models A hA ρ₁ hρ₁
  · rw [poaSentence_realize_map, POAlgebra.reduct_comp, ← poaCat_comp_eq, hχ2]
    exact ψ₂.reduct_models A hA ρ₂ hρ₂

/-- Every span of `POA` theory morphisms admits a pushout inheriting the canonical signature
pushout. -/
theorem exists_poaTheory_pushout {T T₁ T₂ : POATheoryCat.{u, v}} (φ₁ : T ⟶ T₁) (φ₂ : T ⟶ T₂) :
    ∃ (T' : POATheoryCat.{u, v}) (ι₁ : T₁ ⟶ T') (ι₂ : T₂ ⟶ T'),
      IsPushout φ₁ φ₂ ι₁ ι₂ ∧ IsPushout φ₁.hom φ₂.hom ι₁.hom ι₂.hom := by
  have hsig := isPushout_poaPushout φ₁.hom φ₂.hom
  exact ⟨POATheory.toCat ⟨poaPushout φ₁.hom φ₂.hom,
      (poaPushoutInl φ₁.hom φ₂.hom).mapPOASentence '' T₁.theory.axioms ∪
      (poaPushoutInr φ₁.hom φ₂.hom).mapPOASentence '' T₂.theory.axioms⟩,
    POATheoryHom.ofSubset (poaPushoutInl φ₁.hom φ₂.hom) Set.subset_union_left,
    POATheoryHom.ofSubset (poaPushoutInr φ₁.hom φ₂.hom) Set.subset_union_right,
    poaTheory_isPushout_of_sigPushout hsig, hsig⟩

/-- Model amalgamation property for a commutative square of `MSA` theory morphisms. -/
structure IsMSTheoryAmalgamationSquare {T T₁ T₂ T' : MSTheoryCat.{u, v}}
    (φ₁ : T ⟶ T₁) (φ₂ : T ⟶ T₂) (θ₁ : T₁ ⟶ T') (θ₂ : T₂ ⟶ T') : Prop where
  /-- Commutativity of the theory square. -/
  comm : φ₁ ≫ θ₁ = φ₂ ≫ θ₂
  /-- Unique amalgamation of compatible theory models. -/
  amalgamate_model : ∀ (M₁ : MSAlgebra.{u, v} T₁.theory.sig) (M₂ : MSAlgebra.{u, v} T₂.theory.sig),
    T₁.theory.Models M₁ → T₂.theory.Models M₂ → M₁.reduct φ₁.hom = M₂.reduct φ₂.hom →
      ∃! M' : MSAlgebra.{u, v} T'.theory.sig,
        T'.theory.Models M' ∧ M'.reduct θ₁.hom = M₁ ∧ M'.reduct θ₂.hom = M₂
  /-- Unique amalgamation of compatible homomorphisms between theory models. -/
  amalgamate_hom : ∀ (M' N' : MSAlgebra.{u, v} T'.theory.sig),
    T'.theory.Models M' → T'.theory.Models N' →
    ∀ (h₁ : MSHom (M'.reduct θ₁.hom) (N'.reduct θ₁.hom))
      (h₂ : MSHom (M'.reduct θ₂.hom) (N'.reduct θ₂.hom)),
      (∀ (s : T.theory.sig.Sorts) (x : M'.carrier (θ₁.hom.onSort (φ₁.hom.onSort s))),
        cast (congrArg N'.carrier (msComm_onSort (congrArg MSTheoryHom.hom comm) s))
            (h₁ (φ₁.hom.onSort s) x) =
          h₂ (φ₂.hom.onSort s)
            (cast (congrArg M'.carrier (msComm_onSort (congrArg MSTheoryHom.hom comm) s)) x)) →
        ∃! h' : MSHom M' N', h'.reduct θ₁.hom = h₁ ∧ h'.reduct θ₂.hom = h₂

/-- Model amalgamation property for a commutative square of `POA` theory morphisms. -/
structure IsPOATheoryAmalgamationSquare {T T₁ T₂ T' : POATheoryCat.{u, v}}
    (φ₁ : T ⟶ T₁) (φ₂ : T ⟶ T₂) (θ₁ : T₁ ⟶ T') (θ₂ : T₂ ⟶ T') : Prop where
  /-- Commutativity of the `POA` theory square. -/
  comm : φ₁ ≫ θ₁ = φ₂ ≫ θ₂
  /-- Unique amalgamation of compatible `POA` theory models. -/
  amalgamate_model : ∀ (M₁ : POAlgebra.{u, v} T₁.theory.sig) (M₂ : POAlgebra.{u, v} T₂.theory.sig),
    T₁.theory.Models M₁ → T₂.theory.Models M₂ → M₁.reduct φ₁.hom = M₂.reduct φ₂.hom →
      ∃! M' : POAlgebra.{u, v} T'.theory.sig,
        T'.theory.Models M' ∧ M'.reduct θ₁.hom = M₁ ∧ M'.reduct θ₂.hom = M₂
  /-- Unique amalgamation of compatible `POA` homomorphisms between theory models. -/
  amalgamate_hom : ∀ (M' N' : POAlgebra.{u, v} T'.theory.sig),
    T'.theory.Models M' → T'.theory.Models N' →
    ∀ (h₁ : POAHom (M'.reduct θ₁.hom) (N'.reduct θ₁.hom))
      (h₂ : POAHom (M'.reduct θ₂.hom) (N'.reduct θ₂.hom)),
      (∀ (s : T.theory.sig.DataSorts ⊕ T.theory.sig.SysSorts)
          (x : M'.toMS.carrier (θ₁.hom.toMS.onSort (φ₁.hom.toMS.onSort s))),
        cast (congrArg N'.toMS.carrier (poaComm_onSort (congrArg POATheoryHom.hom comm) s))
            (h₁ (φ₁.hom.toMS.onSort s) x) =
          h₂ (φ₂.hom.toMS.onSort s)
            (cast (congrArg M'.toMS.carrier (poaComm_onSort (congrArg POATheoryHom.hom comm) s))
              x)) →
        ∃! h' : POAHom M' N', h'.reduct θ₁.hom = h₁ ∧ h'.reduct θ₂.hom = h₂

/-- Forgetful functor `MSTheoryCat.{u, v} ⥤ MSASignature.{u}` sending `(sig, E) ↦ sig`. -/
def msTheorySigFunctor : MSTheoryCat.{u, v} ⥤ MSASignature.{u} where
  obj T := T.theory.sig; map φ := φ.hom

/-- Forgetful functor `POATheoryCat.{u, v} ⥤ POASignature.{u}` sending `(sig, E) ↦ sig`. -/
def poaTheorySigFunctor : POATheoryCat.{u, v} ⥤ POASignature.{u} where
  obj T := T.theory.sig; map φ := φ.hom

/-- Any pushout square in `MSTheoryCat.{u, v}` is an `MSA` theory model amalgamation square. -/
theorem msTheory_amalgamation_of_isPushout {T T₁ T₂ T' : MSTheoryCat.{u, v}}
    {φ₁ : T ⟶ T₁} {φ₂ : T ⟶ T₂} {θ₁ : T₁ ⟶ T'} {θ₂ : T₂ ⟶ T'}
    (hpo : IsPushout φ₁ φ₂ θ₁ θ₂) : IsMSTheoryAmalgamationSquare φ₁ φ₂ θ₁ θ₂ := by
  let Tcan : MSTheoryCat.{u, v} := MSTheory.toCat ⟨msaPushout φ₁.hom φ₂.hom,
    (msaPushoutInl φ₁.hom φ₂.hom).mapSentence '' T₁.theory.axioms ∪
    (msaPushoutInr φ₁.hom φ₂.hom).mapSentence '' T₂.theory.axioms⟩
  let ι₁ : T₁ ⟶ Tcan := MSTheoryHom.ofSubset (msaPushoutInl φ₁.hom φ₂.hom) Set.subset_union_left
  let ι₂ : T₂ ⟶ Tcan := MSTheoryHom.ofSubset (msaPushoutInr φ₁.hom φ₂.hom) Set.subset_union_right
  have hpoCan : IsPushout φ₁ φ₂ ι₁ ι₂ :=
    msTheory_isPushout_of_sigPushout (isPushout_msaPushout φ₁.hom φ₂.hom)
  let e : Tcan ≅ T' := hpoCan.isoIsPushout _ _ hpo
  have he1 : msaPushoutInl φ₁.hom φ₂.hom ≫ e.hom.hom = θ₁.hom :=
    congrArg MSTheoryHom.hom (hpoCan.inl_isoIsPushout_hom _ _ hpo)
  have he2 : msaPushoutInr φ₁.hom φ₂.hom ≫ e.hom.hom = θ₂.hom :=
    congrArg MSTheoryHom.hom (hpoCan.inr_isoIsPushout_hom _ _ hpo)
  have hsig_po : IsPushout φ₁.hom φ₂.hom θ₁.hom θ₂.hom :=
    isPushout_map_of_canonical msTheorySigFunctor hpoCan (isPushout_msaPushout φ₁.hom φ₂.hom) hpo
  have hsig_amg := msa_isAmalgamationSquare_of_isPushout.{u, v} hsig_po
  refine ⟨hpo.w, ?_, fun M' N' _ _ h₁ h₂ hagree ↦ hsig_amg.amalgamate_hom M' N' h₁ h₂ hagree⟩
  intro M₁ M₂ hM1 hM2 hcompat
  obtain ⟨M', ⟨hM'1, hM'2⟩, hM'_uniq⟩ := hsig_amg.amalgamate_model M₁ M₂ hcompat
  have hM'can : Tcan.theory.Models (M'.reduct e.hom.hom) := by
    rintro ρ (⟨ρ₁, hρ₁, rfl⟩ | ⟨ρ₂, hρ₂, rfl⟩)
    · rw [msSentence_realize_map, MSAlgebra.reduct_comp, ← msaCat_comp_eq, he1, hM'1]
      exact hM1 ρ₁ hρ₁
    · rw [msSentence_realize_map, MSAlgebra.reduct_comp, ← msaCat_comp_eq, he2, hM'2]
      exact hM2 ρ₂ hρ₂
  have hM'mod : T'.theory.Models M' := by
    have hmod := e.inv.reduct_models (M'.reduct e.hom.hom) hM'can
    have hid : e.inv.hom ≫ e.hom.hom = 𝟙 T'.theory.sig := by
      rw [← MSTheoryHom.comp_hom]; exact congrArg MSTheoryHom.hom e.inv_hom_id
    rwa [MSAlgebra.reduct_comp, ← msaCat_comp_eq, hid, msaCat_id_eq, MSAlgebra.reduct_id] at hmod
  exact ⟨M', ⟨hM'mod, hM'1, hM'2⟩, fun N' ⟨_, hN1, hN2⟩ ↦ hM'_uniq N' ⟨hN1, hN2⟩⟩

/-- Any pushout square in `POATheoryCat.{u, v}` is a `POA` theory model amalgamation square. -/
theorem poaTheory_amalgamation_of_isPushout {T T₁ T₂ T' : POATheoryCat.{u, v}}
    {φ₁ : T ⟶ T₁} {φ₂ : T ⟶ T₂} {θ₁ : T₁ ⟶ T'} {θ₂ : T₂ ⟶ T'}
    (hpo : IsPushout φ₁ φ₂ θ₁ θ₂) : IsPOATheoryAmalgamationSquare φ₁ φ₂ θ₁ θ₂ := by
  let Tcan : POATheoryCat.{u, v} := POATheory.toCat ⟨poaPushout φ₁.hom φ₂.hom,
    (poaPushoutInl φ₁.hom φ₂.hom).mapPOASentence '' T₁.theory.axioms ∪
    (poaPushoutInr φ₁.hom φ₂.hom).mapPOASentence '' T₂.theory.axioms⟩
  let ι₁ : T₁ ⟶ Tcan := POATheoryHom.ofSubset (poaPushoutInl φ₁.hom φ₂.hom) Set.subset_union_left
  let ι₂ : T₂ ⟶ Tcan := POATheoryHom.ofSubset (poaPushoutInr φ₁.hom φ₂.hom) Set.subset_union_right
  have hpoCan : IsPushout φ₁ φ₂ ι₁ ι₂ :=
    poaTheory_isPushout_of_sigPushout (isPushout_poaPushout φ₁.hom φ₂.hom)
  let e : Tcan ≅ T' := hpoCan.isoIsPushout _ _ hpo
  have he1 : poaPushoutInl φ₁.hom φ₂.hom ≫ e.hom.hom = θ₁.hom :=
    congrArg POATheoryHom.hom (hpoCan.inl_isoIsPushout_hom _ _ hpo)
  have he2 : poaPushoutInr φ₁.hom φ₂.hom ≫ e.hom.hom = θ₂.hom :=
    congrArg POATheoryHom.hom (hpoCan.inr_isoIsPushout_hom _ _ hpo)
  have hsig_po : IsPushout φ₁.hom φ₂.hom θ₁.hom θ₂.hom :=
    isPushout_map_of_canonical poaTheorySigFunctor hpoCan (isPushout_poaPushout φ₁.hom φ₂.hom) hpo
  have hsig_amg := poa_isAmalgamationSquare_of_isPushout.{u, v} hsig_po
  refine ⟨hpo.w, ?_, fun M' N' _ _ h₁ h₂ hagree ↦ hsig_amg.amalgamate_hom M' N' h₁ h₂ hagree⟩
  intro M₁ M₂ hM1 hM2 hcompat
  obtain ⟨M', ⟨hM'1, hM'2⟩, hM'_uniq⟩ := hsig_amg.amalgamate_model M₁ M₂ hcompat
  have hM'can : Tcan.theory.Models (M'.reduct e.hom.hom) := by
    rintro ρ (⟨ρ₁, hρ₁, rfl⟩ | ⟨ρ₂, hρ₂, rfl⟩)
    · rw [poaSentence_realize_map, POAlgebra.reduct_comp, ← poaCat_comp_eq, he1, hM'1]
      exact hM1 ρ₁ hρ₁
    · rw [poaSentence_realize_map, POAlgebra.reduct_comp, ← poaCat_comp_eq, he2, hM'2]
      exact hM2 ρ₂ hρ₂
  have hM'mod : T'.theory.Models M' := by
    have hmod := e.inv.reduct_models (M'.reduct e.hom.hom) hM'can
    have hid : e.inv.hom ≫ e.hom.hom = 𝟙 T'.theory.sig := by
      rw [← POATheoryHom.comp_hom]; exact congrArg POATheoryHom.hom e.inv_hom_id
    rwa [POAlgebra.reduct_comp, ← poaCat_comp_eq, hid, poaCat_id_eq, POAlgebra.reduct_id] at hmod
  exact ⟨M', ⟨hM'mod, hM'1, hM'2⟩, fun N' ⟨_, hN1, hN2⟩ ↦ hM'_uniq N' ⟨hN1, hN2⟩⟩

/-! ### 5. Compositionality / Amalgamation of Algebraic Rewriting -/

private lemma poa_le_iff_of_eq {sig₀ : POASignature.{u}} {P Q : POAlgebra.{u, v} sig₀}
    (hPQ : P = Q) (s : sig₀.SysSorts) (x y : P.toMS.carrier (.inr s)) :
    (P.le s).le x y ↔
      (Q.le s).le (cast (congrArg (fun R ↦ R.toMS.carrier (.inr s)) hPQ) x)
        (cast (congrArg (fun R ↦ R.toMS.carrier (.inr s)) hPQ) y) := by
  subst hPQ; exact Iff.rfl

private lemma poa_le_iff_same_carrier {sig₀ : POASignature.{u}} {C : Type v}
    {P Q : POAlgebra.{u, v} sig₀} (hPQ : P = Q) (s : sig₀.SysSorts)
    (hP : P.toMS.carrier (.inr s) = C) (hQ : Q.toMS.carrier (.inr s) = C) (x y : C) :
    (P.le s).le (cast hP.symm x) (cast hP.symm y) ↔
      (Q.le s).le (cast hQ.symm x) (cast hQ.symm y) := by
  subst hPQ; cases Subsingleton.elim hP hQ; exact Iff.rfl

/-- Equivalence between literal equality of the `φ₁`- and `φ₂`-reducts of `rewPOA Γ₁ (θ₁ B')` and
`rewPOA Γ₂ (θ₂ B')` and sortwise equivalence of the component rewriting relations on the shared
reduct `φ₁(θ₁ B') = φ₂(θ₂ B')`. -/
theorem rewPOA_reduct_eq_iff {sig sig₁ sig₂ sig' : POASignature.{u}}
    {φ₁ : sig ⟶ sig₁} {φ₂ : sig ⟶ sig₂} {θ₁ : sig₁ ⟶ sig'} {θ₂ : sig₂ ⟶ sig'}
    (hcomm : φ₁ ≫ θ₁ = φ₂ ≫ θ₂) (B' : MSAlgebra.{u, v} sig'.toMS)
    (Γ₁ : Set (CondTrans sig₁)) (Γ₂ : Set (CondTrans sig₂)) :
    (rewPOA Γ₁ (B'.reduct θ₁.toMS)).reduct φ₁ = (rewPOA Γ₂ (B'.reduct θ₂.toMS)).reduct φ₂ ↔
    ∀ (s : sig.SysSorts) (b b' : B'.carrier (.inr (θ₁.onSys (φ₁.onSys s)))),
      rewRel Γ₁ (B'.reduct θ₁.toMS) (φ₁.onSys s) b b' ↔
        rewRel Γ₂ (B'.reduct θ₂.toMS) (φ₂.onSys s)
          (cast (congrArg (fun t ↦ B'.carrier (.inr t))
            (congrFun (congrArg POASignatureHom.onSys hcomm) s)) b)
          (cast (congrArg (fun t ↦ B'.carrier (.inr t))
            (congrFun (congrArg POASignatureHom.onSys hcomm) s)) b') := by
  have hB : (B'.reduct θ₁.toMS).reduct φ₁.toMS = (B'.reduct θ₂.toMS).reduct φ₂.toMS := by
    rw [MSAlgebra.reduct_comp, MSAlgebra.reduct_comp, ← POASignatureHom.comp_toMS,
      ← POASignatureHom.comp_toMS]
    exact congrArg (fun ψ : POASignatureHom sig sig' ↦ B'.reduct ψ.toMS) hcomm
  exact ⟨fun h s b b' ↦ poa_le_iff_of_eq h s b b',
    fun h ↦ POAlgebra.ext' hB fun s b b' ↦ h s b b'⟩

private lemma poaHom_lift_of_eq {sig₀ : POASignature.{u}} {Γ₀ : Set (CondTrans sig₀)}
    {P A : POAlgebra.{u, v} sig₀} {B₀ : MSAlgebra.{u, v} sig₀.toMS}
    (hP : P = rewPOA Γ₀ B₀) (hA : ∀ γ ∈ Γ₀, γ.HoldsIn A) (m : MSHom P.toMS A.toMS) :
    ∀ s {x y : P.toMS.carrier (.inr s)},
      (P.le s).le x y → (A.le s).le (m (.inr s) x) (m (.inr s) y) := by
  subst hP; exact fun s {_ _} hxy ↦ (rewLiftHom Γ₀ hA m).monotone s hxy

private lemma rewPOA_eq_of_free {sig₀ : POASignature.{u}} (Γ₀ : Set (CondTrans sig₀))
    {B₀ : MSAlgebra.{u, v} sig₀.toMS} {M₀ : POAlgebra.{u, v} sig₀}
    (hMS : M₀.toMS = B₀) (hmod : ∀ γ ∈ Γ₀, γ.HoldsIn M₀)
    (hfree : ∀ (A : POAlgebra.{u, v} sig₀), (∀ γ ∈ Γ₀, γ.HoldsIn A) →
      ∀ (h : MSHom M₀.toMS A.toMS), ∃ k : POAHom M₀ A, k.toMS = h) :
    rewPOA Γ₀ B₀ = M₀ := by
  subst hMS
  refine POAlgebra.ext' rfl fun s x y ↦ ⟨fun hxy ↦ ?_, fun hxy ↦ ?_⟩
  · exact (rewLiftHom Γ₀ hmod (MSHom.id M₀.toMS)).monotone s hxy
  · obtain ⟨hbwd, hhbwd⟩ := hfree (rewPOA Γ₀ M₀.toMS) (rewPOA_models Γ₀ M₀.toMS) (MSHom.id M₀.toMS)
    have h1 := hbwd.monotone s hxy
    have hx := congrFun (congrArg (fun m : MSHom _ _ ↦ m.toFun (Sum.inr s)) hhbwd) x
    have hy := congrFun (congrArg (fun m : MSHom _ _ ↦ m.toFun (Sum.inr s)) hhbwd) y
    change rewRel Γ₀ M₀.toMS s (hbwd.toMS.toFun (Sum.inr s) x) (hbwd.toMS.toFun (Sum.inr s) y) at h1
    rwa [hx, hy] at h1

/-- Compositionality of algebraic rewriting on a pushout square of `POA` signatures: if the
component rewriting relations `rewRel Γ₁ (B'|_θ₁)` and `rewRel Γ₂ (B'|_θ₂)` agree on the shared
reduct `φ₁(θ₁ B') = φ₂(θ₂ B')`, then the rewriting preordered algebra `rewPOA (θ₁ Γ₁ ∪ θ₂ Γ₂) B'`
is the exact `POA` amalgamation of `rewPOA Γ₁ (B'|_θ₁)` and `rewPOA Γ₂ (B'|_θ₂)`. -/
theorem rewriting_amalgamation {sig sig₁ sig₂ sig' : POASignature.{u}}
    {φ₁ : sig ⟶ sig₁} {φ₂ : sig ⟶ sig₂} {θ₁ : sig₁ ⟶ sig'} {θ₂ : sig₂ ⟶ sig'}
    (hpo : IsPushout φ₁ φ₂ θ₁ θ₂) (B' : MSAlgebra.{u, v} sig'.toMS)
    (Γ₁ : Set (CondTrans sig₁)) (Γ₂ : Set (CondTrans sig₂))
    (hcompat : (rewPOA Γ₁ (B'.reduct θ₁.toMS)).reduct φ₁ =
      (rewPOA Γ₂ (B'.reduct θ₂.toMS)).reduct φ₂) :
    (rewPOA (θ₁.mapCondTrans '' Γ₁ ∪ θ₂.mapCondTrans '' Γ₂) B').reduct θ₁ =
        rewPOA Γ₁ (B'.reduct θ₁.toMS) ∧
      (rewPOA (θ₁.mapCondTrans '' Γ₁ ∪ θ₂.mapCondTrans '' Γ₂) B').reduct θ₂ =
        rewPOA Γ₂ (B'.reduct θ₂.toMS) := by
  let Γ' : Set (CondTrans sig') := θ₁.mapCondTrans '' Γ₁ ∪ θ₂.mapCondTrans '' Γ₂
  let T : POATheoryCat.{u, v} := POATheory.toCat ⟨sig, ∅⟩
  let T₁ : POATheoryCat.{u, v} := POATheory.toCat ⟨sig₁, CondTrans.toPOASentence '' Γ₁⟩
  let T₂ : POATheoryCat.{u, v} := POATheory.toCat ⟨sig₂, CondTrans.toPOASentence '' Γ₂⟩
  let φ₁T : T ⟶ T₁ := POATheoryHom.ofSubset φ₁ (by rintro _ ⟨_, ⟨⟩, _⟩)
  let φ₂T : T ⟶ T₂ := POATheoryHom.ofSubset φ₂ (by rintro _ ⟨_, ⟨⟩, _⟩)
  have hamgT := poaTheory_amalgamation_of_isPushout
    (poaTheory_isPushout_of_sigPushout (φ₁ := φ₁T) (φ₂ := φ₂T) hpo)
  have hM1 : T₁.theory.Models (rewPOA Γ₁ (B'.reduct θ₁.toMS)) := by
    rintro _ ⟨γ, hγ, rfl⟩
    exact (CondTrans.realize_toPOASentence_iff _ γ).mpr (rewPOA_models Γ₁ _ γ hγ)
  have hM2 : T₂.theory.Models (rewPOA Γ₂ (B'.reduct θ₂.toMS)) := by
    rintro _ ⟨γ, hγ, rfl⟩
    exact (CondTrans.realize_toPOASentence_iff _ γ).mpr (rewPOA_models Γ₂ _ γ hγ)
  obtain ⟨M', ⟨hM'T, hM'1, hM'2⟩, _⟩ :=
    hamgT.amalgamate_model (rewPOA Γ₁ (B'.reduct θ₁.toMS)) (rewPOA Γ₂ (B'.reduct θ₂.toMS))
      hM1 hM2 hcompat
  have hmsAmg := msa_isAmalgamationSquare_of_isPushout.{u, v} (isPushout_toMS_of_isPushout hpo)
  obtain ⟨_, _, hBuniq⟩ := hmsAmg.amalgamate_model (B'.reduct θ₁.toMS) (B'.reduct θ₂.toMS)
    (congrArg POAlgebra.toMS hcompat)
  have hM'toMS : M'.toMS = B' :=
    (hBuniq M'.toMS ⟨congrArg POAlgebra.toMS hM'1, congrArg POAlgebra.toMS hM'2⟩).trans
      (hBuniq B' ⟨rfl, rfl⟩).symm
  have hM'models : ∀ γ ∈ Γ', γ.HoldsIn M' := by
    rintro γ (⟨γ₁, hγ₁, rfl⟩ | ⟨γ₂, hγ₂, rfl⟩)
    · rw [← CondTrans.realize_toPOASentence_iff, ← POASignatureHom.mapPOASentence_condTrans]
      exact hM'T _ (Or.inl ⟨γ₁.toPOASentence, ⟨γ₁, hγ₁, rfl⟩, rfl⟩)
    · rw [← CondTrans.realize_toPOASentence_iff, ← POASignatureHom.mapPOASentence_condTrans]
      exact hM'T _ (Or.inr ⟨γ₂.toPOASentence, ⟨γ₂, hγ₂, rfl⟩, rfl⟩)
  have hfree : ∀ (A' : POAlgebra.{u, v} sig'), (∀ γ ∈ Γ', γ.HoldsIn A') →
      ∀ (h' : MSHom M'.toMS A'.toMS), ∃ k : POAHom M' A', k.toMS = h' := by
    intro A' hA' h'
    have hA'1 : ∀ γ₁ ∈ Γ₁, γ₁.HoldsIn (A'.reduct θ₁) := fun γ₁ hγ₁ ↦
      (condTrans_holdsIn_map θ₁ A' γ₁).mp (hA' _ (Or.inl ⟨γ₁, hγ₁, rfl⟩))
    have hA'2 : ∀ γ₂ ∈ Γ₂, γ₂.HoldsIn (A'.reduct θ₂) := fun γ₂ hγ₂ ↦
      (condTrans_holdsIn_map θ₂ A' γ₂).mp (hA' _ (Or.inr ⟨γ₂, hγ₂, rfl⟩))
    let k₁ : POAHom (M'.reduct θ₁) (A'.reduct θ₁) :=
      ⟨h'.reduct θ₁.toMS, poaHom_lift_of_eq hM'1 hA'1 (h'.reduct θ₁.toMS)⟩
    let k₂ : POAHom (M'.reduct θ₂) (A'.reduct θ₂) :=
      ⟨h'.reduct θ₂.toMS, poaHom_lift_of_eq hM'2 hA'2 (h'.reduct θ₂.toMS)⟩
    have hagree := fun u x ↦ msHom_cast_apply h' (poaComm_onSort hpo.w u) x
    obtain ⟨k, ⟨hk1, hk2⟩, _⟩ :=
      (poa_isAmalgamationSquare_of_isPushout.{u, v} hpo).amalgamate_hom M' A' k₁ k₂ hagree
    obtain ⟨_, _, hmsHuniq⟩ :=
      hmsAmg.amalgamate_hom M'.toMS A'.toMS (h'.reduct θ₁.toMS) (h'.reduct θ₂.toMS) hagree
    exact ⟨k, (hmsHuniq k.toMS ⟨congrArg POAHom.toMS hk1, congrArg POAHom.toMS hk2⟩).trans
      (hmsHuniq h' ⟨rfl, rfl⟩).symm⟩
  rw [rewPOA_eq_of_free Γ' hM'toMS hM'models hfree]; exact ⟨hM'1, hM'2⟩

/-- Operational sortwise characterization of rewriting amalgamation: under mutual consistency on
the shared reduct, `b ⇒*_{Γ'/B'} b'` at system sort `s'` holds iff it holds in `rewRel Γ₁ (θ₁ B')`
at some preimage `s₁` of `s'` or in `rewRel Γ₂ (θ₂ B')` at some preimage `s₂` of `s'`. -/
theorem rewriting_amalgamation_sortwise {sig sig₁ sig₂ sig' : POASignature.{u}}
    {φ₁ : sig ⟶ sig₁} {φ₂ : sig ⟶ sig₂} {θ₁ : sig₁ ⟶ sig'} {θ₂ : sig₂ ⟶ sig'}
    (hpo : IsPushout φ₁ φ₂ θ₁ θ₂) (B' : MSAlgebra.{u, v} sig'.toMS)
    (Γ₁ : Set (CondTrans sig₁)) (Γ₂ : Set (CondTrans sig₂))
    (hcompat : (rewPOA Γ₁ (B'.reduct θ₁.toMS)).reduct φ₁ =
      (rewPOA Γ₂ (B'.reduct θ₂.toMS)).reduct φ₂)
    (s' : sig'.SysSorts) (b b' : B'.carrier (.inr s')) :
    rewRel (θ₁.mapCondTrans '' Γ₁ ∪ θ₂.mapCondTrans '' Γ₂) B' s' b b' ↔
      (∃ (s₁ : sig₁.SysSorts) (h₁ : θ₁.onSys s₁ = s'),
        rewRel Γ₁ (B'.reduct θ₁.toMS) s₁
          (cast (congrArg (fun t ↦ B'.carrier (.inr t)) h₁.symm) b)
          (cast (congrArg (fun t ↦ B'.carrier (.inr t)) h₁.symm) b')) ∨
      (∃ (s₂ : sig₂.SysSorts) (h₂ : θ₂.onSys s₂ = s'),
        rewRel Γ₂ (B'.reduct θ₂.toMS) s₂
          (cast (congrArg (fun t ↦ B'.carrier (.inr t)) h₂.symm) b)
          (cast (congrArg (fun t ↦ B'.carrier (.inr t)) h₂.symm) b')) := by
  have ⟨h1, h2⟩ := rewriting_amalgamation hpo B' Γ₁ Γ₂ hcompat
  let Γ' : Set (CondTrans sig') := θ₁.mapCondTrans '' Γ₁ ∪ θ₂.mapCondTrans '' Γ₂
  have h1iff : ∀ (s₁ : sig₁.SysSorts) (x y : B'.carrier (.inr (θ₁.onSys s₁))),
      rewRel Γ' B' (θ₁.onSys s₁) x y ↔ rewRel Γ₁ (B'.reduct θ₁.toMS) s₁ x y :=
    fun s₁ x y ↦ poa_le_iff_same_carrier h1 s₁ rfl rfl x y
  have h2iff : ∀ (s₂ : sig₂.SysSorts) (x y : B'.carrier (.inr (θ₂.onSys s₂))),
      rewRel Γ' B' (θ₂.onSys s₂) x y ↔ rewRel Γ₂ (B'.reduct θ₂.toMS) s₂ x y :=
    fun s₂ x y ↦ poa_le_iff_same_carrier h2 s₂ rfl rfl x y
  refine ⟨fun h ↦ ?_, ?_⟩
  · rcases surj_union_sysSorts_of_isPushout hpo s' with ⟨s₁, rfl⟩ | ⟨s₂, rfl⟩
    · exact Or.inl ⟨s₁, rfl, (h1iff s₁ b b').mp h⟩
    · exact Or.inr ⟨s₂, rfl, (h2iff s₂ b b').mp h⟩
  · rintro (⟨s₁, rfl, hs₁⟩ | ⟨s₂, rfl, hs₂⟩)
    · exact (h1iff s₁ b b').mpr hs₁
    · exact (h2iff s₂ b b').mpr hs₂

/-- Total-relation set-union identity `⇒*_{Γ'/B'} = ⇒*_{Γ₁/θ₁ B'} ∪ ⇒*_{Γ₂/θ₂ B'}` on the total
set of system-sort pairs over `B'`. -/
theorem rewriting_amalgamation_set_union {sig sig₁ sig₂ sig' : POASignature.{u}}
    {φ₁ : sig ⟶ sig₁} {φ₂ : sig ⟶ sig₂} {θ₁ : sig₁ ⟶ sig'} {θ₂ : sig₂ ⟶ sig'}
    (hpo : IsPushout φ₁ φ₂ θ₁ θ₂) (B' : MSAlgebra.{u, v} sig'.toMS)
    (Γ₁ : Set (CondTrans sig₁)) (Γ₂ : Set (CondTrans sig₂))
    (hcompat : (rewPOA Γ₁ (B'.reduct θ₁.toMS)).reduct φ₁ =
      (rewPOA Γ₂ (B'.reduct θ₂.toMS)).reduct φ₂) :
    ({ p : Σ s' : sig'.SysSorts, B'.carrier (.inr s') × B'.carrier (.inr s') |
        rewRel (θ₁.mapCondTrans '' Γ₁ ∪ θ₂.mapCondTrans '' Γ₂) B' p.1 p.2.1 p.2.2 } :
      Set (Σ s' : sig'.SysSorts, B'.carrier (.inr s') × B'.carrier (.inr s'))) =
    { p | ∃ (s₁ : sig₁.SysSorts) (h₁ : θ₁.onSys s₁ = p.1),
        rewRel Γ₁ (B'.reduct θ₁.toMS) s₁
          (cast (congrArg (fun t ↦ B'.carrier (.inr t)) h₁.symm) p.2.1)
          (cast (congrArg (fun t ↦ B'.carrier (.inr t)) h₁.symm) p.2.2) } ∪
    { p | ∃ (s₂ : sig₂.SysSorts) (h₂ : θ₂.onSys s₂ = p.1),
        rewRel Γ₂ (B'.reduct θ₂.toMS) s₂
          (cast (congrArg (fun t ↦ B'.carrier (.inr t)) h₂.symm) p.2.1)
          (cast (congrArg (fun t ↦ B'.carrier (.inr t)) h₂.symm) p.2.2) } := by
  ext ⟨s', b, b'⟩; exact rewriting_amalgamation_sortwise hpo B' Γ₁ Γ₂ hcompat s' b b'

end Papers.arxiv_2204_12133
