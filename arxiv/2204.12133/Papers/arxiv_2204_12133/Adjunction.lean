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

public import PaperLib.ModelTheory.ManySorted.Algebra.Initial
public import Papers.arxiv_2204_12133.Rewriting
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Functor.FullyFaithful
public import Mathlib.CategoryTheory.Limits.Shapes.Terminal

/-!
# The Adjunction Property of Algebraic Rewriting and Initiality

Formalization of Section 4.3 (plus compiling counterexamples for the two Section 4 context
refinements) of Răzvan Diaconescu, *Non-deterministic Algebraic Rewriting as Adjunction*
(`arXiv:2204.12133v1`), under standard Lean axioms: the full subcategory `POAModelCat sig Γ` of
preordered `(D, S, F)`-algebras satisfying a transition set `Γ`, the forgetful functor
`forgetPOA Γ` to many-sorted `(D ∪ S, F)`-algebras, the free rewriting functor `freePOA Γ` sending
`B` to `(B, ⇒*_{Γ/B})`, the strongly persistent left-adjoint left-inverse adjunction
`rewAdjunction Γ : freePOA Γ ⊣ forgetPOA Γ` with identity unit and strict left-inverse composition
`freePOA Γ ⋙ forgetPOA Γ = 𝟭 _`, initiality of `(0_E, ⇒*_{Γ/E})` among preordered algebras
modeling `E ∪ Γ` (`isInitialPoly_initialRewPOA`, `isInitialFor_initialRewPOA`,
`isInitialFor_initialRewPOA_theory`, `initialRewModelObjIsInitial`), and two concrete
counterexamples (`not_monotone_groundRewRel_loose`, `not_monotone_id_unrestrictedRewRel_mixed`).

## Main declarations

- `Papers.arxiv_2204_12133.POAModelCat`, `Papers.arxiv_2204_12133.instCategoryPOAModelCat`,
  `Papers.arxiv_2204_12133.inclPOAModelCat`
- `Papers.arxiv_2204_12133.forgetPOA`, `Papers.arxiv_2204_12133.freePOA`,
  `Papers.arxiv_2204_12133.rewHomEquiv`, `Papers.arxiv_2204_12133.rewAdjunction`,
  `Papers.arxiv_2204_12133.rewAdjunction_unit_app`,
  `Papers.arxiv_2204_12133.rewAdjunction_unit_eq_id`,
  `Papers.arxiv_2204_12133.rewAdjunction_leftInverse`,
  `Papers.arxiv_2204_12133.rewRel_le_of_models`
- `Papers.arxiv_2204_12133.initialRewRel`, `Papers.arxiv_2204_12133.initialRewPOA`,
  `Papers.arxiv_2204_12133.initialRewRel_eq_groundRewRel`,
  `Papers.arxiv_2204_12133.isInitialPoly_initialRewPOA`,
  `Papers.arxiv_2204_12133.isInitialFor_initialRewPOA`,
  `Papers.arxiv_2204_12133.isInitialFor_initialRewPOA_theory`,
  `Papers.arxiv_2204_12133.POAEqTransModelCat`,
  `Papers.arxiv_2204_12133.initialRewModelObjIsInitial`
- `Papers.arxiv_2204_12133.not_monotone_groundRewRel_loose`,
  `Papers.arxiv_2204_12133.not_monotone_id_unrestrictedRewRel_mixed`

## Source correspondence

- `RewAdj.tex` (`arXiv:2204.12133v1`), Section 4.3:
  - Notation (`Mod(S, F)`, `Mod(D, S, F)`, `Mod(D, S, F, Γ)`, lines 1541–1548):
    `instCategoryMSAlgebra`, `instCategoryPOAlgebra`, `POAModelCat`, `instCategoryPOAModelCat`,
    `inclPOAModelCat`.
  - Theorem 4.4 (, lines 1560–1651): `forgetPOA`, `freePOA`, `rewHomEquiv`,
    `rewAdjunction`, `rewAdjunction_unit_app`, `rewAdjunction_unit_eq_id`,
    `rewAdjunction_leftInverse`, `instFullFreePOA`, `instFaithfulFreePOA`, `rewRel_le_of_models`.
  - Notation (`0_E` and `⇒*_{Γ/E}`, lines 1685–1692): `initialAlgebra`, `initialRewRel`,
    `initialRewPOA`, `initialRewRel_eq_groundRewRel`.
  - Corollary 4.5 (, lines 1696–1711): `initialRewPOA.lift`,
    `isInitialPoly_initialRewPOA`, `isInitialFor_initialRewPOA`,
    `isInitialFor_initialRewPOA_theory`, `POAEqTransModelCat`, `initialRewModelObjIsInitial`.

## Formalization Notes

Two compiling counterexamples on genuine carriers satisfying all standing assumptions accompany
`README.md#formalization-notes`:
1. `not_monotone_groundRewRel_loose` shows that on a non-term-generated loose algebra `B`,
   restricting context off-hole arguments to closed ground terms (`groundRewRel`) fails operation
   monotonicity in Proposition 4.2 (, lines 1445–1510), whereas `rewRel`
   (`SysAlgContext`) relates `2` and `3` (verified inside `not_monotone_groundRewRel_loose`).
2. `not_monotone_id_unrestrictedRewRel_mixed` shows that on a mixed signature `(D, S, F)` with
   operations `p : s₀ → d` and `q : d → s₁`, allowing data sorts along the context spine
   (`unrestrictedRewRel`) breaks Theorem 4.4 (, lines 1560–1644) for the
   identity homomorphism on a term-generated `Γ`-model, whereas `SysAlgContext` (`rewRel`)
   preserves adjunction soundness.
-/

@[expose] public section

namespace Papers.arxiv_2204_12133

open ManySortedAlgebra CategoryTheory CategoryTheory.Limits

universe u v v₁ v₂

/-! ### 1. Full Subcategory of Preordered Models of Transition Theories -/

/-- Object of the category of preordered `(D, S, F)`-algebras modeling a set `Γ` of conditional
transitions. -/
@[ext] structure POAModelCat (sig : POASignature.{u}) (Γ : Set (CondTrans sig)) :
    Type (max u (v + 1)) where
  /-- Underlying preordered `(D, S, F)`-algebra. -/
  algebra : POAlgebra.{u, v} sig
  /-- Satisfaction of every conditional transition `γ ∈ Γ`. -/
  models : ∀ γ ∈ Γ, γ.HoldsIn algebra

namespace POAModelCat

/-- Terminal one-element preordered algebra models every set of conditional transitions. -/
theorem punit_models (sig : POASignature.{u}) (Γ : Set (CondTrans sig)) :
    ∀ γ ∈ Γ, γ.HoldsIn (POAlgebra.punit.{u, v} sig) :=
  fun _ _ _ _ _ ↦ trivial

/-- Default `Inhabited` instance on `POAModelCat sig Γ` via `POAlgebra.punit`. -/
instance instInhabited (sig : POASignature.{u}) (Γ : Set (CondTrans sig)) :
    Inhabited (POAModelCat.{u, v} sig Γ) :=
  ⟨⟨POAlgebra.punit sig, punit_models sig Γ⟩⟩

/-- Satisfaction of all `γ ∈ Γ` via `HoldsIn` is equivalent to `POATheoryModels` on the sentence
image `CondTrans.toPOASentence '' Γ`. -/
theorem models_iff_poaTheoryModels {sig : POASignature.{u}} (A : POAlgebra.{u, v} sig)
    (Γ : Set (CondTrans sig)) :
    (∀ γ ∈ Γ, γ.HoldsIn A) ↔ POATheoryModels A (CondTrans.toPOASentence '' Γ) := by
  simp [poaTheoryModels_iff]

end POAModelCat

/-- Category structure on `POAModelCat.{u, v} sig Γ` as a full subcategory of `POAlgebra sig`. -/
instance instCategoryPOAModelCat (sig : POASignature.{u}) (Γ : Set (CondTrans sig)) :
    Category.{max u v, max u (v + 1)} (POAModelCat.{u, v} sig Γ) where
  Hom M₁ M₂ := POAHom M₁.algebra M₂.algebra
  id M := POAHom.id M.algebra
  comp f g := POAHom.comp g f
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

@[simp] lemma poaModelCat_id_eq {sig : POASignature.{u}} {Γ : Set (CondTrans sig)}
    (M : POAModelCat.{u, v} sig Γ) :
    (CategoryStruct.id M : POAHom M.algebra M.algebra) = POAHom.id M.algebra := rfl

@[simp] lemma poaModelCat_comp_eq {sig : POASignature.{u}} {Γ : Set (CondTrans sig)}
    {M₁ M₂ M₃ : POAModelCat.{u, v} sig Γ} (f : M₁ ⟶ M₂) (g : M₂ ⟶ M₃) :
    (CategoryStruct.comp f g : POAHom M₁.algebra M₃.algebra) = g.comp f := rfl

@[ext] lemma poaModelCat_hom_ext {sig : POASignature.{u}} {Γ : Set (CondTrans sig)}
    {M₁ M₂ : POAModelCat.{u, v} sig Γ} {f g : M₁ ⟶ M₂} (h : f.toMS = g.toMS) : f = g :=
  POAHom.ext h

/-- Full subcategory inclusion functor `POAModelCat sig Γ ⥤ POAlgebra sig`. -/
def inclPOAModelCat (sig : POASignature.{u}) (Γ : Set (CondTrans sig)) :
    POAModelCat.{u, v} sig Γ ⥤ POAlgebra.{u, v} sig where
  obj M := M.algebra
  map f := f

@[simp] lemma inclPOAModelCat_obj (sig : POASignature.{u}) (Γ : Set (CondTrans sig))
    (M : POAModelCat.{u, v} sig Γ) : (inclPOAModelCat sig Γ).obj M = M.algebra := rfl

@[simp] lemma inclPOAModelCat_map (sig : POASignature.{u}) (Γ : Set (CondTrans sig))
    {M₁ M₂ : POAModelCat.{u, v} sig Γ} (f : M₁ ⟶ M₂) :
    (inclPOAModelCat sig Γ).map f = f := rfl

/-- The inclusion functor `inclPOAModelCat sig Γ` is full. -/
instance instFullInclPOAModelCat (sig : POASignature.{u}) (Γ : Set (CondTrans sig)) :
    (inclPOAModelCat.{u, v} sig Γ).Full where
  map_surjective f := ⟨f, rfl⟩

/-- The inclusion functor `inclPOAModelCat sig Γ` is faithful. -/
instance instFaithfulInclPOAModelCat (sig : POASignature.{u}) (Γ : Set (CondTrans sig)) :
    (inclPOAModelCat.{u, v} sig Γ).Faithful where
  map_injective h := h

/-- Fully faithful witness for the full subcategory inclusion `inclPOAModelCat sig Γ`. -/
def inclPOAModelCatFullyFaithful (sig : POASignature.{u}) (Γ : Set (CondTrans sig)) :
    (inclPOAModelCat.{u, v} sig Γ).FullyFaithful where
  preimage f := f

/-! ### 2. Strongly Persistent Rewriting Adjunction -/

/-- Forgetful functor from `POAModelCat sig Γ` to many-sorted algebras `MSAlgebra sig.toMS`. -/
def forgetPOA {sig : POASignature.{u}} (Γ : Set (CondTrans sig)) :
    POAModelCat.{u, v} sig Γ ⥤ MSAlgebra.{u, v} sig.toMS where
  obj M := M.algebra.toMS
  map f := f.toMS

@[simp] lemma forgetPOA_obj {sig : POASignature.{u}} (Γ : Set (CondTrans sig))
    (M : POAModelCat.{u, v} sig Γ) : (forgetPOA Γ).obj M = M.algebra.toMS := rfl

@[simp] lemma forgetPOA_map {sig : POASignature.{u}} (Γ : Set (CondTrans sig))
    {M₁ M₂ : POAModelCat.{u, v} sig Γ} (f : M₁ ⟶ M₂) : (forgetPOA Γ).map f = f.toMS := rfl

/-- The forgetful functor `forgetPOA Γ` is faithful. -/
instance instFaithfulForgetPOA {sig : POASignature.{u}} (Γ : Set (CondTrans sig)) :
    (forgetPOA.{u, v} Γ).Faithful where
  map_injective h := POAHom.ext h

/-- Free rewriting functor sending each `(D ∪ S, F)`-algebra `B` to `(B, ⇒*_{Γ/B})` in
`POAModelCat sig Γ` and lifting homomorphisms via `rewLiftHom`. -/
def freePOA {sig : POASignature.{u}} (Γ : Set (CondTrans sig)) :
    MSAlgebra.{u, v} sig.toMS ⥤ POAModelCat.{u, v} sig Γ where
  obj B := ⟨rewPOA Γ B, rewPOA_models Γ B⟩
  map {_ B₂} h := rewLiftHom Γ (rewPOA_models Γ B₂) h

@[simp] lemma freePOA_obj_algebra {sig : POASignature.{u}} (Γ : Set (CondTrans sig))
    (B : MSAlgebra.{u, v} sig.toMS) : ((freePOA Γ).obj B).algebra = rewPOA Γ B := rfl

@[simp] lemma freePOA_map_toMS {sig : POASignature.{u}} (Γ : Set (CondTrans sig))
    {B₁ B₂ : MSAlgebra.{u, v} sig.toMS} (h : B₁ ⟶ B₂) :
    ((freePOA Γ).map h).toMS = h := rfl

/-- Universe-polymorphic hom-set equivalence between `POA` homomorphisms `rewPOA Γ B → A` into a
`Γ`-model `A` and underlying `MSA` homomorphisms `B → A.toMS`. -/
def rewHomEquiv {sig : POASignature.{u}} (Γ : Set (CondTrans sig))
    (B : MSAlgebra.{u, v₁} sig.toMS) (A : POAModelCat.{u, v₂} sig Γ) :
    POAHom (rewPOA Γ B) A.algebra ≃ MSHom B A.algebra.toMS where
  toFun f := f.toMS
  invFun h := rewLiftHom Γ A.models h
  left_inv _ := POAHom.ext rfl
  right_inv _ := rfl

@[simp] lemma rewHomEquiv_apply {sig : POASignature.{u}} (Γ : Set (CondTrans sig))
    (B : MSAlgebra.{u, v₁} sig.toMS) (A : POAModelCat.{u, v₂} sig Γ)
    (f : POAHom (rewPOA Γ B) A.algebra) : rewHomEquiv Γ B A f = f.toMS := rfl

@[simp] lemma rewHomEquiv_symm_apply {sig : POASignature.{u}} (Γ : Set (CondTrans sig))
    (B : MSAlgebra.{u, v₁} sig.toMS) (A : POAModelCat.{u, v₂} sig Γ)
    (h : MSHom B A.algebra.toMS) : (rewHomEquiv Γ B A).symm h = rewLiftHom Γ A.models h := rfl

/-- Left-adjoint adjunction `freePOA Γ ⊣ forgetPOA Γ` characterizing algebraic rewriting over `Γ`
as the free preordered `Γ`-model over any many-sorted algebra. -/
def rewAdjunction {sig : POASignature.{u}} (Γ : Set (CondTrans sig)) :
    freePOA.{u, v} Γ ⊣ forgetPOA.{u, v} Γ :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun B A ↦ rewHomEquiv Γ B A
      homEquiv_naturality_left_symm := fun _ _ ↦ POAHom.ext rfl
      homEquiv_naturality_right := fun _ _ ↦ rfl }

/-- Strong persistence at objects and morphisms: `freePOA Γ` is a strict left inverse to the
forgetful functor `forgetPOA Γ`. -/
@[simp] theorem rewAdjunction_leftInverse {sig : POASignature.{u}} (Γ : Set (CondTrans sig)) :
    freePOA.{u, v} Γ ⋙ forgetPOA.{u, v} Γ = 𝟭 (MSAlgebra.{u, v} sig.toMS) := rfl

/-- Every component of the unit of `rewAdjunction Γ` is the identity `MSA` homomorphism. -/
@[simp] theorem rewAdjunction_unit_app {sig : POASignature.{u}} (Γ : Set (CondTrans sig))
    (B : MSAlgebra.{u, v} sig.toMS) : (rewAdjunction.{u, v} Γ).unit.app B = MSHom.id B := rfl

/-- Strong persistence of `rewAdjunction Γ`: the adjunction unit equals the identity natural
transformation on `𝟭 (MSAlgebra sig.toMS)`. -/
theorem rewAdjunction_unit_eq_id {sig : POASignature.{u}} (Γ : Set (CondTrans sig)) :
    (rewAdjunction.{u, v} Γ).unit = 𝟙 (𝟭 (MSAlgebra.{u, v} sig.toMS)) := by
  ext B : 2
  rfl

/-- Underlying `MSA` homomorphism of the counit `(rewPOA Γ A.toMS) → A` is the identity on `A`. -/
@[simp] theorem rewAdjunction_counit_app_toMS {sig : POASignature.{u}} (Γ : Set (CondTrans sig))
    (A : POAModelCat.{u, v} sig Γ) :
    ((rewAdjunction.{u, v} Γ).counit.app A).toMS = MSHom.id A.algebra.toMS := rfl

/-- As a strongly persistent left adjoint, `freePOA Γ` is faithful. -/
instance instFaithfulFreePOA {sig : POASignature.{u}} (Γ : Set (CondTrans sig)) :
    (freePOA.{u, v} Γ).Faithful where
  map_injective h := congrArg POAHom.toMS h

/-- As a strongly persistent left adjoint, `freePOA Γ` is full. -/
instance instFullFreePOA {sig : POASignature.{u}} (Γ : Set (CondTrans sig)) :
    (freePOA.{u, v} Γ).Full where
  map_surjective f := ⟨f.toMS, POAHom.ext rfl⟩

/-- Minimality of the rewriting preorder: for any `Γ`-satisfying preordered algebra structure on
`B`, `rewRel Γ B` is contained in its system-sort preorder. -/
theorem rewRel_le_of_models {sig : POASignature.{u}} (Γ : Set (CondTrans sig))
    (A : POAlgebra.{u, v} sig) (hA : ∀ γ ∈ Γ, γ.HoldsIn A) (s : sig.SysSorts)
    {b b' : A.toMS.carrier (.inr s)} (h : rewRel Γ A.toMS s b b') :
    (A.le s).le b b' :=
  (rewLiftHom Γ hA (MSHom.id A.toMS)).monotone s h

/-! ### 3. Initiality of Rewriting on Equational Quotient Algebras -/

/-- Rewriting relation `⇒*_{Γ/E}` on the conditional-equational initial algebra
`initialAlgebra E`. -/
def initialRewRel {sig : POASignature.{u}} (E : Set (CondEq sig.toMS))
    (Γ : Set (CondTrans sig)) :
    ∀ s : sig.SysSorts,
      (initialAlgebra E).carrier (.inr s) → (initialAlgebra E).carrier (.inr s) → Prop :=
  rewRel Γ (initialAlgebra E)

/-- Initial preordered algebra `(0_E, ⇒*_{Γ/E})` modeling conditional equations `E` and
conditional transitions `Γ`. -/
def initialRewPOA {sig : POASignature.{u}} (E : Set (CondEq sig.toMS))
    (Γ : Set (CondTrans sig)) : POAlgebra.{u, u} sig :=
  rewPOA Γ (initialAlgebra E)

@[simp] lemma initialRewPOA_toMS {sig : POASignature.{u}} (E : Set (CondEq sig.toMS))
    (Γ : Set (CondTrans sig)) : (initialRewPOA E Γ).toMS = initialAlgebra E := rfl

@[simp] lemma initialRewPOA_le {sig : POASignature.{u}} (E : Set (CondEq sig.toMS))
    (Γ : Set (CondTrans sig)) (s : sig.SysSorts)
    (x y : (initialAlgebra E).carrier (.inr s)) :
    ((initialRewPOA E Γ).le s).le x y ↔ initialRewRel E Γ s x y := Iff.rfl

/-- Because `initialAlgebra E` is generated by ground terms, `initialRewRel E Γ` coincides with
the strictly syntactic ground-context rewriting relation `groundRewRel Γ (initialAlgebra E)`. -/
theorem initialRewRel_eq_groundRewRel {sig : POASignature.{u}} (E : Set (CondEq sig.toMS))
    (Γ : Set (CondTrans sig)) (s : sig.SysSorts)
    (x y : (initialAlgebra E).carrier (.inr s)) :
    initialRewRel E Γ s x y ↔ groundRewRel Γ (initialAlgebra E) s x y := by
  refine rewRel_eq_groundRewRel_of_termGenerated Γ (initialAlgebra E) (fun u q ↦ ?_) s x y
  obtain ⟨t, rfl⟩ := Quot.exists_rep q
  exact ⟨t, initialAlgebra_eval_eq E t⟩

/-- `initialRewPOA E Γ` satisfies all conditional equations in `E`. -/
theorem initialRewPOA_models_eq {sig : POASignature.{u}} (E : Set (CondEq sig.toMS))
    (Γ : Set (CondTrans sig)) : ∀ e ∈ E, e.HoldsIn (initialRewPOA E Γ).toMS :=
  initialAlgebra_models_condEq E

/-- `initialRewPOA E Γ` satisfies all conditional transitions in `Γ`. -/
theorem initialRewPOA_models_trans {sig : POASignature.{u}} (E : Set (CondEq sig.toMS))
    (Γ : Set (CondTrans sig)) : ∀ γ ∈ Γ, γ.HoldsIn (initialRewPOA E Γ) :=
  rewPOA_models Γ (initialAlgebra E)

/-- `initialRewPOA E Γ` models the combined `POA` sentence theory `E ∪ Γ`. -/
theorem initialRewPOA_poaTheoryModels {sig : POASignature.{u}} (E : Set (CondEq sig.toMS))
    (Γ : Set (CondTrans sig)) :
    POATheoryModels (initialRewPOA E Γ)
      (condEqToPOASentence '' E ∪ CondTrans.toPOASentence '' Γ) := by
  rw [poaTheoryModels_iff]
  rintro ρ (⟨e, he, rfl⟩ | ⟨γ, hγ, rfl⟩)
  · exact (realize_condEqToPOASentence_iff _ e).mpr (initialRewPOA_models_eq E Γ e he)
  · exact (CondTrans.realize_toPOASentence_iff _ γ).mpr (initialRewPOA_models_trans E Γ γ hγ)

/-- Canonical `POA` homomorphism from `initialRewPOA E Γ` into any preordered algebra `A`
modeling `E` and `Γ`. -/
def initialRewPOA.lift {sig : POASignature.{u}} (E : Set (CondEq sig.toMS))
    (Γ : Set (CondTrans sig)) {A : POAlgebra.{u, v} sig}
    (hE : ∀ e ∈ E, e.HoldsIn A.toMS) (hΓ : ∀ γ ∈ Γ, γ.HoldsIn A) :
    POAHom (initialRewPOA E Γ) A :=
  rewLiftHom Γ hΓ (initialAlgebra.lift E hE)

@[simp] lemma initialRewPOA.lift_toMS {sig : POASignature.{u}} (E : Set (CondEq sig.toMS))
    (Γ : Set (CondTrans sig)) {A : POAlgebra.{u, v} sig}
    (hE : ∀ e ∈ E, e.HoldsIn A.toMS) (hΓ : ∀ γ ∈ Γ, γ.HoldsIn A) :
    (initialRewPOA.lift E Γ hE hΓ).toMS = initialAlgebra.lift E hE := rfl

/-- Existence and uniqueness of a `POA` homomorphism from `initialRewPOA E Γ` into any preordered
algebra `A` (in an arbitrary carrier universe `v`) modeling `E` and `Γ`. -/
theorem initialRewPOA.uniqueHom {sig : POASignature.{u}} (E : Set (CondEq sig.toMS))
    (Γ : Set (CondTrans sig)) {A : POAlgebra.{u, v} sig}
    (hE : ∀ e ∈ E, e.HoldsIn A.toMS) (hΓ : ∀ γ ∈ Γ, γ.HoldsIn A) :
    Nonempty (Unique (POAHom (initialRewPOA E Γ) A)) := by
  obtain ⟨uMS⟩ := initialAlgebra.uniqueHom E hE
  refine ⟨{ default := initialRewPOA.lift E Γ hE hΓ, uniq := fun f ↦ ?_ }⟩
  apply POAHom.ext
  exact (uMS.uniq f.toMS).trans (uMS.uniq (initialAlgebra.lift E hE)).symm

/-- Universe-polymorphic initiality of `initialRewPOA E Γ` among preordered `(D, S, F)`-algebras
modeling `E` and `Γ`. -/
theorem isInitialPoly_initialRewPOA {sig : POASignature.{u}} (E : Set (CondEq sig.toMS))
    (Γ : Set (CondTrans sig)) :
    ((∀ e ∈ E, e.HoldsIn (initialRewPOA E Γ).toMS) ∧
      (∀ γ ∈ Γ, γ.HoldsIn (initialRewPOA E Γ))) ∧
      ∀ (A : POAlgebra.{u, v} sig),
        (∀ e ∈ E, e.HoldsIn A.toMS) → (∀ γ ∈ Γ, γ.HoldsIn A) →
          Nonempty (Unique (POAHom (initialRewPOA E Γ) A)) :=
  ⟨⟨initialRewPOA_models_eq E Γ, initialRewPOA_models_trans E Γ⟩,
   fun _ hE hΓ ↦ initialRewPOA.uniqueHom E Γ hE hΓ⟩

/-- Initiality of `initialRewPOA E Γ` in the class of preordered algebras modeling `E` and `Γ`. -/
theorem isInitialFor_initialRewPOA {sig : POASignature.{u}} (E : Set (CondEq sig.toMS))
    (Γ : Set (CondTrans sig)) :
    (initialRewPOA E Γ).IsInitialFor
      (fun A : POAlgebra.{u, u} sig ↦
        (∀ e ∈ E, e.HoldsIn A.toMS) ∧ (∀ γ ∈ Γ, γ.HoldsIn A)) :=
  ⟨⟨initialRewPOA_models_eq E Γ, initialRewPOA_models_trans E Γ⟩,
   fun _ ⟨hE, hΓ⟩ ↦ initialRewPOA.uniqueHom E Γ hE hΓ⟩

/-- Initiality of `initialRewPOA E Γ` phrased directly via `POATheoryModels` on `E ∪ Γ`. -/
theorem isInitialFor_initialRewPOA_theory {sig : POASignature.{u}} (E : Set (CondEq sig.toMS))
    (Γ : Set (CondTrans sig)) :
    (initialRewPOA E Γ).IsInitialFor
      (fun A : POAlgebra.{u, u} sig ↦
        POATheoryModels A (condEqToPOASentence '' E ∪ CondTrans.toPOASentence '' Γ)) := by
  refine ⟨initialRewPOA_poaTheoryModels E Γ, fun A hA ↦ ?_⟩
  have hA' : ∀ ρ ∈ condEqToPOASentence '' E ∪ CondTrans.toPOASentence '' Γ, ρ.Realize A :=
    (poaTheoryModels_iff A _).mp hA
  have hE : ∀ e ∈ E, e.HoldsIn A.toMS := fun e he ↦
    (realize_condEqToPOASentence_iff A e).mp (hA' _ (Or.inl ⟨e, he, rfl⟩))
  have hΓ : ∀ γ ∈ Γ, γ.HoldsIn A := fun γ hγ ↦
    (CondTrans.realize_toPOASentence_iff A γ).mp (hA' _ (Or.inr ⟨γ, hγ, rfl⟩))
  exact initialRewPOA.uniqueHom E Γ hE hΓ

/-- Bundled category of preordered `(D, S, F)`-algebras modeling both conditional equations `E`
and conditional transitions `Γ`. -/
@[ext] structure POAEqTransModelCat (sig : POASignature.{u}) (E : Set (CondEq sig.toMS))
    (Γ : Set (CondTrans sig)) : Type (max u (v + 1)) where
  /-- Underlying preordered `(D, S, F)`-algebra. -/
  algebra : POAlgebra.{u, v} sig
  /-- Satisfaction of every conditional equation in `E`. -/
  models_eq : ∀ e ∈ E, e.HoldsIn algebra.toMS
  /-- Satisfaction of every conditional transition in `Γ`. -/
  models_trans : ∀ γ ∈ Γ, γ.HoldsIn algebra

/-- Category structure on `POAEqTransModelCat sig E Γ`. -/
instance instCategoryPOAEqTransModelCat (sig : POASignature.{u}) (E : Set (CondEq sig.toMS))
    (Γ : Set (CondTrans sig)) :
    Category.{max u v, max u (v + 1)} (POAEqTransModelCat.{u, v} sig E Γ) where
  Hom M₁ M₂ := POAHom M₁.algebra M₂.algebra
  id M := POAHom.id M.algebra
  comp f g := POAHom.comp g f
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- Bundled object `(0_E, ⇒*_{Γ/E})` in `POAEqTransModelCat sig E Γ`. -/
def initialRewModelObj {sig : POASignature.{u}} (E : Set (CondEq sig.toMS))
    (Γ : Set (CondTrans sig)) : POAEqTransModelCat.{u, u} sig E Γ where
  algebra := initialRewPOA E Γ
  models_eq := initialRewPOA_models_eq E Γ
  models_trans := initialRewPOA_models_trans E Γ

/-- Unique morphism from `initialRewModelObj E Γ` to every object of
`POAEqTransModelCat sig E Γ`. -/
noncomputable instance instUniqueFromInitialRewModelObj {sig : POASignature.{u}}
    (E : Set (CondEq sig.toMS)) (Γ : Set (CondTrans sig))
    (M : POAEqTransModelCat.{u, u} sig E Γ) :
    Unique (initialRewModelObj E Γ ⟶ M) :=
  Classical.choice (initialRewPOA.uniqueHom E Γ M.models_eq M.models_trans)

/-- Categorical `Limits.IsInitial` witness for `(0_E, ⇒*_{Γ/E})` in `POAEqTransModelCat sig E Γ`. -/
noncomputable def initialRewModelObjIsInitial {sig : POASignature.{u}}
    (E : Set (CondEq sig.toMS)) (Γ : Set (CondTrans sig)) :
    IsInitial (initialRewModelObj E Γ) :=
  IsInitial.ofUnique (initialRewModelObj E Γ)

/-! ### 4. Counterexamples for Context Refinements on Loose and Mixed-Sort Algebras -/

section Counterexamples

/-- Operation symbols for the loose ground-context counterexample: constants `a, b` and binary `f`
over a single system sort. -/
inductive LooseGroundOp : List (PEmpty.{1} ⊕ Unit) → PEmpty.{1} ⊕ Unit → Type where
  /-- Source constant symbol `a`. -/
  | a : LooseGroundOp [] (.inr ())
  /-- Target constant symbol `b`. -/
  | b : LooseGroundOp [] (.inr ())
  /-- Binary system-sort operation symbol `f`. -/
  | f : LooseGroundOp [.inr (), .inr ()] (.inr ())

/-- Single-system-sort `POA` signature with empty data sorts and operations `LooseGroundOp`. -/
@[reducible] def looseGroundSig : POASignature.{0} where
  DataSorts := PEmpty.{1}
  SysSorts := Unit
  op := LooseGroundOp

/-- Unconditional closed transition rule `a → b` over `looseGroundSig`. -/
def looseGroundRule : CondTrans looseGroundSig where
  vars _ := PEmpty.{1}
  premises := []
  sort := ()
  lhs := .app (looseGroundSig.toMS.injOp LooseGroundOp.a) .nil
  rhs := .app (looseGroundSig.toMS.injOp LooseGroundOp.b) .nil

/-- Singleton transition set `{a → b}` over `looseGroundSig`. -/
def looseGroundTransSet : Set (CondTrans looseGroundSig) := {looseGroundRule}

/-- Loose 4-element algebra over `looseGroundSig` with unreachable element `2` witnessing
`f(0, 2) = 2` and `f(1, 2) = 3`. -/
@[reducible] def looseGroundAlg : MSAlgebra.{0, 0} looseGroundSig.toMS where
  carrier
    | .inl e => e.elim
    | .inr () => Fin 4
  op {w s} op args := match w, s, op, args with
    | _, _, .a, .nil => (0 : Fin 4)
    | _, _, .b, .nil => (1 : Fin 4)
    | _, _, .f, .cons x (.cons y .nil) =>
        if x = 0 ∧ y = 2 then (2 : Fin 4)
        else if x = 1 ∧ y = 2 then (3 : Fin 4)
        else (0 : Fin 4)

private def looseGroundProp : ∀ u : PEmpty.{1} ⊕ Unit, GroundTerm looseGroundSig.toMS u → Prop
  | .inl e, _ => e.elim
  | .inr (), t => (looseGroundAlg.eval t).val < 2

private lemma looseGroundAlg_eval_lt_two {u : PEmpty.{1} ⊕ Unit}
    (t : GroundTerm looseGroundSig.toMS u) : looseGroundProp u t := by
  refine MSTerm.recOn_term (P := looseGroundProp) (fun e ↦ e.elim) ?_ t
  intro w s op args ih
  cases op with
  | a => cases args; exact (by decide : (0 : Fin 4).val < 2)
  | b => cases args; exact (by decide : (1 : Fin 4).val < 2)
  | f =>
      rcases args with _ | ⟨t₁, _ | ⟨t₂, _ | _⟩⟩
      rcases ih with _ | ⟨_, _ | ⟨ih₂, _⟩⟩
      have ht₂ : (looseGroundAlg.eval t₂).val < 2 := ih₂
      have hne : looseGroundAlg.eval t₂ ≠ (2 : Fin 4) := by
        intro h2; rw [h2] at ht₂; exact Nat.lt_irrefl 2 ht₂
      change (if looseGroundAlg.eval t₁ = 0 ∧ looseGroundAlg.eval t₂ = 2 then (2 : Fin 4)
        else if looseGroundAlg.eval t₁ = 1 ∧ looseGroundAlg.eval t₂ = 2 then (3 : Fin 4)
        else (0 : Fin 4)).val < 2
      simp [hne]

private lemma looseGroundOp_nonempty_eq {w : List (PEmpty.{1} ⊕ Unit)} {s : PEmpty.{1} ⊕ Unit}
    (op : LooseGroundOp w s) (hne : w ≠ []) :
    w = [.inr (), .inr ()] ∧ s = .inr () ∧ HEq op LooseGroundOp.f := by
  cases op with
  | a => exact absurd rfl hne
  | b => exact absurd rfl hne
  | f => exact ⟨rfl, rfl, HEq.rfl⟩

private def looseGroundCtxProp :
    ∀ (out : Unit), SysGroundContext looseGroundSig () out → Prop
  | (), c => ∀ x : Fin 4, x.val < 2 → (c.eval looseGroundAlg x).val < 2

private lemma looseGroundContext_eval_lt_two {out : Unit}
    (c : SysGroundContext looseGroundSig () out) : looseGroundCtxProp out c := by
  refine SysGroundContext.recOn (motive := looseGroundCtxProp) c (fun _ hx ↦ hx) ?_
  intro w₁ w₂ mid out' op left sub right ih x hx
  cases mid; cases out'
  have hneW : w₁ ++ Sum.inr () :: w₂ ≠ [] := by simp
  obtain ⟨hw, _, hop⟩ := looseGroundOp_nonempty_eq op hneW
  rcases w₁ with _ | ⟨u₁, _ | ⟨u₂, w₁⟩⟩
  · simp only [List.nil_append, List.cons.injEq] at hw
    obtain ⟨_, rfl⟩ := hw
    cases eq_of_heq hop
    cases left
    rcases right with _ | ⟨tr, _ | _⟩
    have htr : (looseGroundAlg.eval tr).val < 2 := looseGroundAlg_eval_lt_two tr
    have hne : looseGroundAlg.eval tr ≠ (2 : Fin 4) := by
      intro h2; rw [h2] at htr; exact Nat.lt_irrefl 2 htr
    change (if sub.eval looseGroundAlg x = 0 ∧ looseGroundAlg.eval tr = 2 then (2 : Fin 4)
      else if sub.eval looseGroundAlg x = 1 ∧ looseGroundAlg.eval tr = 2 then (3 : Fin 4)
      else (0 : Fin 4)).val < 2
    simp [hne]
  · simp only [List.cons_append, List.cons.injEq] at hw
    obtain ⟨rfl, hw'⟩ := hw
    simp only [List.nil_append, List.cons.injEq] at hw'
    obtain ⟨_, rfl⟩ := hw'
    cases eq_of_heq hop
    rcases left with _ | ⟨tl, _ | _⟩
    cases right
    have hsub : (sub.eval looseGroundAlg x).val < 2 := ih x hx
    have hne : sub.eval looseGroundAlg x ≠ (2 : Fin 4) := by
      intro h2; rw [h2] at hsub; exact Nat.lt_irrefl 2 hsub
    change (if looseGroundAlg.eval tl = 0 ∧ sub.eval looseGroundAlg x = 2 then (2 : Fin 4)
      else if looseGroundAlg.eval tl = 1 ∧ sub.eval looseGroundAlg x = 2 then (3 : Fin 4)
      else (0 : Fin 4)).val < 2
    simp [hne]
  · simp at hw

private lemma looseGroundContext_pair_zero_one :
    ∀ (c : SysGroundContext looseGroundSig () ()),
      let x : Fin 4 := c.eval looseGroundAlg (0 : Fin 4)
      let y : Fin 4 := c.eval looseGroundAlg (1 : Fin 4)
      x = y ∨ (x = 0 ∧ y = 1)
  | .hole => Or.inr ⟨rfl, rfl⟩
  | .step (w₁ := w₁) (w₂ := w₂) (mid := mid) op left sub right => by
      left
      cases mid
      have hneW : w₁ ++ Sum.inr () :: w₂ ≠ [] := by simp
      obtain ⟨hw, _, hop⟩ := looseGroundOp_nonempty_eq op hneW
      rcases w₁ with _ | ⟨u₁, _ | ⟨u₂, w₁⟩⟩
      · simp only [List.nil_append, List.cons.injEq] at hw
        obtain ⟨_, rfl⟩ := hw
        cases eq_of_heq hop
        cases left
        rcases right with _ | ⟨tr, _ | _⟩
        have htr : (looseGroundAlg.eval tr).val < 2 := looseGroundAlg_eval_lt_two tr
        have hne : looseGroundAlg.eval tr ≠ (2 : Fin 4) := by
          intro h2; rw [h2] at htr; exact Nat.lt_irrefl 2 htr
        change (if sub.eval looseGroundAlg 0 = 0 ∧ looseGroundAlg.eval tr = 2 then (2 : Fin 4)
          else if sub.eval looseGroundAlg 0 = 1 ∧ looseGroundAlg.eval tr = 2 then (3 : Fin 4)
          else (0 : Fin 4)) =
          (if sub.eval looseGroundAlg 1 = 0 ∧ looseGroundAlg.eval tr = 2 then (2 : Fin 4)
          else if sub.eval looseGroundAlg 1 = 1 ∧ looseGroundAlg.eval tr = 2 then (3 : Fin 4)
          else (0 : Fin 4))
        simp [hne]
      · simp only [List.cons_append, List.cons.injEq] at hw
        obtain ⟨rfl, hw'⟩ := hw
        simp only [List.nil_append, List.cons.injEq] at hw'
        obtain ⟨_, rfl⟩ := hw'
        cases eq_of_heq hop
        rcases left with _ | ⟨tl, _ | _⟩
        cases right
        have hs0 : (sub.eval looseGroundAlg 0).val < 2 :=
          looseGroundContext_eval_lt_two sub 0 (by decide)
        have hs1 : (sub.eval looseGroundAlg 1).val < 2 :=
          looseGroundContext_eval_lt_two sub 1 (by decide)
        have hne0 : sub.eval looseGroundAlg 0 ≠ (2 : Fin 4) := by
          intro h2; rw [h2] at hs0; exact Nat.lt_irrefl 2 hs0
        have hne1 : sub.eval looseGroundAlg 1 ≠ (2 : Fin 4) := by
          intro h2; rw [h2] at hs1; exact Nat.lt_irrefl 2 hs1
        change (if looseGroundAlg.eval tl = 0 ∧ sub.eval looseGroundAlg 0 = 2 then (2 : Fin 4)
          else if looseGroundAlg.eval tl = 1 ∧ sub.eval looseGroundAlg 0 = 2 then (3 : Fin 4)
          else (0 : Fin 4)) =
          (if looseGroundAlg.eval tl = 0 ∧ sub.eval looseGroundAlg 1 = 2 then (2 : Fin 4)
          else if looseGroundAlg.eval tl = 1 ∧ sub.eval looseGroundAlg 1 = 2 then (3 : Fin 4)
          else (0 : Fin 4))
        simp [hne0, hne1]
      · simp at hw

private lemma groundStepOp_looseGroundAlg_inv
    {Ω : Unit → Fin 4 → Fin 4 → Prop} {x y : Fin 4}
    (h : groundStepOp looseGroundTransSet looseGroundAlg Ω () x y) :
    x = y ∨ (x = 0 ∧ y = 1) := by
  rcases h with ⟨γ, hγ, θ, c, _, _, rfl, rfl⟩
  have hγ' : γ = looseGroundRule := hγ
  subst hγ'
  have hl : (looseGroundAlg.expandConstants θ).eval looseGroundRule.lhs = (0 : Fin 4) := rfl
  have hr : (looseGroundAlg.expandConstants θ).eval looseGroundRule.rhs = (1 : Fin 4) := rfl
  rw [hl, hr]
  exact looseGroundContext_pair_zero_one c

/-- On a loose algebra with unreachable carrier elements, restricting off-hole context arguments to
closed ground terms (`groundRewRel`) violates operation monotonicity: `0 →* 1` and `2 →* 2` hold,
yet `f(0, 2) = 2` does not rewrite to `f(1, 2) = 3` under `groundRewRel`, whereas `rewRel` relates
`f(0, 2)` to `f(1, 2)`. -/
theorem not_monotone_groundRewRel_loose :
    groundRewRel looseGroundTransSet looseGroundAlg () (0 : Fin 4) (1 : Fin 4) ∧
    groundRewRel looseGroundTransSet looseGroundAlg () (2 : Fin 4) (2 : Fin 4) ∧
    ¬ groundRewRel looseGroundTransSet looseGroundAlg ()
        (looseGroundAlg.op LooseGroundOp.f (.cons (0 : Fin 4) (.cons (2 : Fin 4) .nil)))
        (looseGroundAlg.op LooseGroundOp.f (.cons (1 : Fin 4) (.cons (2 : Fin 4) .nil))) ∧
    rewRel looseGroundTransSet looseGroundAlg ()
      (looseGroundAlg.op LooseGroundOp.f (.cons (0 : Fin 4) (.cons (2 : Fin 4) .nil)))
      (looseGroundAlg.op LooseGroundOp.f (.cons (1 : Fin 4) (.cons (2 : Fin 4) .nil))) := by
  have h01 : groundRewRel looseGroundTransSet looseGroundAlg () (0 : Fin 4) (1 : Fin 4) :=
    Relation.ReflTransGen.single
      ⟨0, looseGroundRule, rfl, fun _ e ↦ e.elim, .hole,
        fun _ h ↦ False.elim (List.not_mem_nil h),
        fun _ h ↦ False.elim (List.not_mem_nil h), rfl, rfl⟩
  have h01_rew : rewRel looseGroundTransSet looseGroundAlg () (0 : Fin 4) (1 : Fin 4) :=
    rewStep_imp_rewRel
      ⟨0, looseGroundRule, rfl, fun _ e ↦ e.elim, .hole,
        fun _ h ↦ False.elim (List.not_mem_nil h),
        fun _ h ↦ False.elim (List.not_mem_nil h), rfl, rfl⟩
  refine ⟨h01, Relation.ReflTransGen.refl, ?_, ?_⟩
  · intro h23
    have hinv : ∀ {x y : Fin 4},
        groundRewRel looseGroundTransSet looseGroundAlg () x y → x = y ∨ (x = 0 ∧ y = 1) := by
      intro x y hrel
      induction hrel with
      | refl => exact Or.inl rfl
      | tail _ hstep ih =>
          rcases hstep with ⟨k, hk⟩
          have hs := groundStepOp_looseGroundAlg_inv hk
          rcases ih with rfl | ⟨rfl, rfl⟩
          · exact hs
          · rcases hs with h1 | ⟨h10, _⟩
            · exact Or.inr ⟨rfl, h1.symm⟩
            · exact absurd h10 (by decide)
    have hf23 :
        looseGroundAlg.op LooseGroundOp.f (.cons (0 : Fin 4) (.cons (2 : Fin 4) .nil)) =
          (2 : Fin 4) ∧
        looseGroundAlg.op LooseGroundOp.f (.cons (1 : Fin 4) (.cons (2 : Fin 4) .nil)) =
          (3 : Fin 4) := ⟨rfl, rfl⟩
    rw [hf23.1, hf23.2] at h23
    rcases hinv h23 with h2eq3 | ⟨h2eq0, _⟩
    · exact absurd h2eq3 (by decide)
    · exact absurd h2eq0 (by decide)
  · exact (rewPOA looseGroundTransSet looseGroundAlg).monotone LooseGroundOp.f
      (.cons h01_rew (.cons (rewRel_refl looseGroundTransSet looseGroundAlg () (2 : Fin 4)) .nil))

/-- Operation symbols for the mixed data/system spine counterexample: constants `a, b : → s₀`,
system-to-data projection `p : s₀ → d`, and data-to-system injection `q : d → s₁`. -/
inductive MixedSpineOp : List (Unit ⊕ Bool) → Unit ⊕ Bool → Type where
  /-- Source constant symbol `a` of system sort `false`. -/
  | a : MixedSpineOp [] (.inr false)
  /-- Target constant symbol `b` of system sort `false`. -/
  | b : MixedSpineOp [] (.inr false)
  /-- Unary operation mapping system sort `false` to data sort `()`. -/
  | p : MixedSpineOp [.inr false] (.inl ())
  /-- Unary operation mapping data sort `()` to system sort `true`. -/
  | q : MixedSpineOp [.inl ()] (.inr true)

/-- Mixed `POA` signature with one data sort `Unit` and two system sorts `Bool`. -/
@[reducible] def mixedSpineSig : POASignature.{0} where
  DataSorts := Unit
  SysSorts := Bool
  op := MixedSpineOp

/-- Unconditional closed transition rule `a → b` on system sort `false` in `mixedSpineSig`. -/
def mixedSpineRule : CondTrans mixedSpineSig where
  vars _ := PEmpty.{1}
  premises := []
  sort := false
  lhs := .app (mixedSpineSig.toMS.injOp MixedSpineOp.a) .nil
  rhs := .app (mixedSpineSig.toMS.injOp MixedSpineOp.b) .nil

/-- Singleton transition set `{a → b}` over `mixedSpineSig`. -/
def mixedSpineTransSet : Set (CondTrans mixedSpineSig) := {mixedSpineRule}

/-- Discrete preorder on `Bool` (`x ≤ y ↔ x = y`). -/
@[instance_reducible] def discreteBoolPreorder : Preorder Bool where
  le := Eq
  lt _ _ := False
  le_refl _ := rfl
  le_trans _ _ _ := Eq.trans
  lt_iff_le_not_ge x y := by simp [ne_comm]

/-- Genuine term-generated `POAlgebra` over `mixedSpineSig` with `false ≤ true` on sort `false`
and the discrete preorder `Eq` on sort `true`. -/
@[reducible] def mixedSpinePOA : POAlgebra.{0, 0} mixedSpineSig where
  toMS :=
    { carrier := fun _ ↦ Bool
      op := fun {w s} op args ↦ match w, s, op, args with
        | _, _, .a, .nil => false
        | _, _, .b, .nil => true
        | _, _, .p, .cons x .nil => x
        | _, _, .q, .cons x .nil => x }
  le
    | false => inferInstanceAs (Preorder Bool)
    | true => discreteBoolPreorder
  monotone' {w s} f xs ys h := match w, s, f, xs, ys, h with
    | _, _, .a, .nil, .nil, _ => le_refl false
    | _, _, .b, .nil, .nil, _ => le_refl true
    | _, _, .q, .cons _ .nil, .cons _ .nil, .cons hxy .nil => hxy

/-- `mixedSpinePOA.toMS` is generated by closed ground terms on every data and system sort, yet
`unrestrictedRewRel` relates `false` to `true` on system sort `true` via `q(p(z))` while
`mixedSpinePOA` models `mixedSpineTransSet` and has `¬ (false ≤ true)` on sort `true`. -/
theorem not_monotone_id_unrestrictedRewRel_mixed :
    (∀ u (x : mixedSpinePOA.toMS.carrier u),
      ∃ t : GroundTerm mixedSpineSig.toMS u, mixedSpinePOA.toMS.eval t = x) ∧
    (∀ γ ∈ mixedSpineTransSet, γ.HoldsIn mixedSpinePOA) ∧
    unrestrictedRewRel mixedSpineTransSet mixedSpinePOA.toMS true false true ∧
    ¬ (mixedSpinePOA.le true).le
        (MSHom.id mixedSpinePOA.toMS (.inr true) false)
        (MSHom.id mixedSpinePOA.toMS (.inr true) true) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u x
    rcases u with ⟨⟩ | s
    · cases x
      · exact ⟨.app MixedSpineOp.p (.cons (.app MixedSpineOp.a .nil) .nil), rfl⟩
      · exact ⟨.app MixedSpineOp.p (.cons (.app MixedSpineOp.b .nil) .nil), rfl⟩
    · cases s <;> cases x
      · exact ⟨.app MixedSpineOp.a .nil, rfl⟩
      · exact ⟨.app MixedSpineOp.b .nil, rfl⟩
      · exact ⟨.app MixedSpineOp.q
          (.cons (.app MixedSpineOp.p (.cons (.app MixedSpineOp.a .nil) .nil)) .nil), rfl⟩
      · exact ⟨.app MixedSpineOp.q
          (.cons (.app MixedSpineOp.p (.cons (.app MixedSpineOp.b .nil) .nil)) .nil), rfl⟩
  · intro γ hγ θ _ _
    have hγ' : γ = mixedSpineRule := hγ
    subst hγ'
    change (false : Bool) ≤ true
    decide
  · let cp : AlgContext mixedSpineSig.toMS mixedSpinePOA.toMS (.inr false) (.inl ()) :=
      .step (w₁ := []) (w₂ := []) MixedSpineOp.p .nil .hole .nil
    let cqp : AlgContext mixedSpineSig.toMS mixedSpinePOA.toMS (.inr false) (.inr true) :=
      .step (w₁ := []) (w₂ := []) MixedSpineOp.q .nil cp .nil
    exact Relation.ReflTransGen.single
      ⟨0, mixedSpineRule, rfl, fun _ e ↦ e.elim, cqp,
        fun _ h ↦ False.elim (List.not_mem_nil h),
        fun _ h ↦ False.elim (List.not_mem_nil h), rfl, rfl⟩
  · intro h
    exact Bool.false_ne_true h

end Counterexamples

end Papers.arxiv_2204_12133
