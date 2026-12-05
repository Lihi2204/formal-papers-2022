module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabrizio Genovese, Fosco Loregian, Caterina
   Puca, "Fibrational linguistics: First concepts", arXiv:2201.01136,
   https://arxiv.org/abs/2201.01136. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.CategoryTheory.FiberedCategory.ComprehensiveFactorization
public import PaperLib.CategoryTheory.FiberedCategory.DiscreteFibration
public import PaperLib.CategoryTheory.FiberedCategory.Opfibration
public import PaperLib.CategoryTheory.FiberedCategory.PresheafEquivalence
public import TauCeti.CategoryTheory.FiberedCategory.Fiber

/-!
# Speakers, Fibrational Semantics, and Categorical Paraphernalia

Core definitions and theorems of fibrational linguistics (`arXiv:2201.01136`, Sections 2–3 and
Appendix A):

- **Speakers and fibrations**: a speaker over a language category `L` is a functor `p : D ⥤ L`; a
  fibrational speaker is a contravariant discrete fibration `p : E ⥤ L` (`IsFibrationalSpeaker`),
  whose fiber `p.Fiber c` over each linguistic expression `c : L` carries contravariant reindexing
  maps `reindex p f` along grammatical morphisms `f : c ⟶ c'`.
- **Compositionalization via comprehensive factorization**: every speaker `p : D ⥤ L` factors
  strictly as
  `p = p.compositionalize ⋙ p.compositionalizeProj` through a final functor into a discrete
  fibration over `L`.
- **Categorical paraphernalia**: Chevalley's comma-adjunction
  characterization of Grothendieck fibrations, the category `FibrationOver C` of fibrations and
  cartesian functors over `C`, comma projections as fibrations/opfibrations, and Street–Walters
  comprehensive factorizations.

## Main declarations

- `Papers.arxiv_2201_01136.Speaker`, `Papers.arxiv_2201_01136.IsFibrationalSpeaker`: speakers
  and discrete-fibration speakers over a language category `L`.
- `Papers.arxiv_2201_01136.Speaker.meaningFibre`, `Papers.arxiv_2201_01136.Speaker.reindex`,
  `Papers.arxiv_2201_01136.Speaker.reindex_id`,
  `Papers.arxiv_2201_01136.Speaker.reindex_comp`: meaning fibers and contravariant reindexing.
- `Papers.arxiv_2201_01136.Speaker.compositionalize`,
  `Papers.arxiv_2201_01136.Speaker.compositionalizeProj`,
  `Papers.arxiv_2201_01136.speaker_comprehensive_factorization`: canonical comprehensive
  factorization of a general speaker into a final functor followed by a discrete fibration.
- `Papers.arxiv_2201_01136.FibrationOver`,
  `Papers.arxiv_2201_01136.fibration_chevalley_criterion`,
  `Papers.arxiv_2201_01136.comma_fst_isFibered`,
  `Papers.arxiv_2201_01136.comma_snd_isOpfibered`,
  `Papers.arxiv_2201_01136.comprehensive_opfibration_factorization`,
  `Papers.arxiv_2201_01136.comprehensive_fibration_factorization`: Appendix A paraphernalia.

## Source correspondence

-  (`sections/whatLanguage.tex`): `Speaker`.
-  (`sections/fibrations.tex`),  (`sections/parapher.tex`):
  `IsFibrationalSpeaker`.
-  (`sections/fibrations.tex`): `Speaker.meaningFibre`,
  `Speaker.meaningFibreEquiv`, `Speaker.reindex`, `Speaker.reindex_id`, `Speaker.reindex_comp`.
- ,  (`sections/fibrations.tex`):
  `Speaker.compositionalize`, `Speaker.compositionalizeProj`,
  `Speaker.compositionalize_comp_proj`, `speaker_comprehensive_factorization`.
-  (`sections/parapher.tex`): `fibration_chevalley_criterion`.
-  (`sections/parapher.tex`): `FibrationOver`, `FibrationOver.Hom`,
  `FibrationOver.instCategory`, `FibrationOver.forget`.
- ,  (`sections/parapher.tex`): `contravariantElements`,
  `contravariantElementsProj`, `grothendieck_embedding_fully_faithful`,
  `grothendieck_embedding_essImage_iff`.
-  (`sections/parapher.tex`):
  `comprehensive_opfibration_factorization`, `comprehensive_fibration_factorization`.
-  (`sections/parapher.tex`): `comma_fst_isFibered`,
  `comma_snd_isOpfibered`.
-/

@[expose] public section

namespace Papers.arxiv_2201_01136

open CategoryTheory Opposite

universe v v₁ v₂ v₃ u u₁ u₂ u₃ w

/-! ### 1. Speakers, Discrete Fibrations, and Contravariant Reindexing -/

section Speakers

variable {D : Type u₁} [Category.{v₁} D] {L : Type u₂} [Category.{v₂} L]

/-- A *speaker* over a language category `L` is a functor `p : D ⥤ L` from
a category `D` of meanings/concepts to `L`. -/
abbrev Speaker (D : Type u₁) [Category.{v₁} D] (L : Type u₂) [Category.{v₂} L] := D ⥤ L

/-- A speaker `p : E ⥤ L` is *fibrational* if `p` is a contravariant discrete fibration: for every
meaning `e : E` and grammatical morphism `f : c ⟶ p.obj e`, there is a unique lifted morphism
`h : e' ⟶ e` in `E` with `p.IsHomLift f h`. -/
abbrev IsFibrationalSpeaker {E : Type u₁} [Category.{v₁} E] {L : Type u₂} [Category.{v₂} L]
    (p : Speaker E L) : Prop :=
  p.IsDiscreteFibration

/-- Unfolding characterization of `IsFibrationalSpeaker p`. -/
@[simp, grind =]
lemma isFibrationalSpeaker_iff {E : Type u₁} [Category.{v₁} E] {L : Type u₂} [Category.{v₂} L]
    (p : Speaker E L) :
    IsFibrationalSpeaker p ↔
      ∀ ⦃e : E⦄ ⦃c : L⦄ (f : c ⟶ p.obj e),
        ∃! l : Σ e' : E, e' ⟶ e, p.IsHomLift f l.2 :=
  p.isDiscreteFibration_iff

/-- The fiber category `E_c` of meanings attributed by a speaker
`p : D ⥤ L` to a linguistic expression `c : L`. -/
abbrev Speaker.meaningFibre (p : Speaker D L) (c : L) : Type u₁ :=
  p.Fiber c

/-- Canonical bijection between the meaning fiber `p.meaningFibre c` and the underlying subtype
`{ e : D // p.obj e = c }` evaluated by `p.fiberPresheaf`. -/
def Speaker.meaningFibreEquiv {E : Type u₁} [Category.{v₁} E] {L : Type u₂} [Category.{v₂} L]
    (p : Speaker E L) [p.IsDiscreteFibration] (c : L) :
    p.meaningFibre c ≃ p.fiberPresheaf.obj (Opposite.op c) :=
  p.fiberEquivFiberPresheafObj c

lemma Speaker.meaningFibreEquiv_def {E : Type u₁} [Category.{v₁} E] {L : Type u₂} [Category.{v₂} L]
    (p : Speaker E L) [p.IsDiscreteFibration] (c : L) :
    Speaker.meaningFibreEquiv p c = p.fiberEquivFiberPresheafObj c := rfl

/-- The contravariant *reindexing function* `f^* : E_{c'} → E_c` induced
by a grammatical morphism `f : c ⟶ c'` in `L` for a fibrational speaker `p : E ⥤ L`. -/
noncomputable def Speaker.reindex {E : Type u₁} [Category.{v₁} E] {L : Type u₂} [Category.{v₂} L]
    (p : Speaker E L) [p.IsDiscreteFibration] {c c' : L} (f : c ⟶ c')
    (x : p.meaningFibre c') : p.meaningFibre c :=
  (Speaker.meaningFibreEquiv p c).symm (p.fiberPresheaf.map f.op (Speaker.meaningFibreEquiv p c' x))

lemma Speaker.reindex_def {E : Type u₁} [Category.{v₁} E] {L : Type u₂} [Category.{v₂} L]
    (p : Speaker E L) [p.IsDiscreteFibration] {c c' : L} (f : c ⟶ c')
    (x : p.meaningFibre c') :
    Speaker.reindex p f x =
      (Speaker.meaningFibreEquiv p c).symm
        (p.fiberPresheaf.map f.op (Speaker.meaningFibreEquiv p c' x)) := rfl

/-- Underlying object of `Speaker.reindex p f x` is the unique lifted domain object of
`f ≫ eqToHom x.2.symm` into `x.1`. -/
@[simp, grind =]
lemma Speaker.reindex_coe {E : Type u₁} [Category.{v₁} E] {L : Type u₂} [Category.{v₂} L]
    (p : Speaker E L) [p.IsDiscreteFibration] {c c' : L} (f : c ⟶ c')
    (x : p.meaningFibre c') :
    (Speaker.reindex p f x).1 =
      Functor.IsDiscreteFibration.liftObj p x.1 (f ≫ eqToHom x.2.symm) := rfl

/-- Reindexing along an identity morphism `𝟙 c` is the identity on `p.meaningFibre c`. -/
@[simp, grind =]
theorem Speaker.reindex_id {E : Type u₁} [Category.{v₁} E] {L : Type u₂} [Category.{v₂} L]
    (p : Speaker E L) [p.IsDiscreteFibration] (c : L) (x : p.meaningFibre c) :
    Speaker.reindex p (𝟙 c) x = x :=
  Functor.Fiber.fiberInclusion_obj_inj
    (congrArg Subtype.val (p.fiberPresheaf_map_id_apply (Opposite.op c)
      (Speaker.meaningFibreEquiv p c x)))

/-- Reindexing is contravariantly functorial: `(f ≫ g)^* = f^* ∘ g^*`. -/
theorem Speaker.reindex_comp {E : Type u₁} [Category.{v₁} E] {L : Type u₂} [Category.{v₂} L]
    (p : Speaker E L) [p.IsDiscreteFibration] {c₁ c₂ c₃ : L} (f : c₁ ⟶ c₂) (g : c₂ ⟶ c₃)
    (x : p.meaningFibre c₃) :
    Speaker.reindex p (f ≫ g) x = Speaker.reindex p f (Speaker.reindex p g x) :=
  Functor.Fiber.fiberInclusion_obj_inj
    (congrArg Subtype.val (p.fiberPresheaf_map_comp_apply g.op f.op
      (Speaker.meaningFibreEquiv p c₃ x)))

end Speakers

/-! ### 2. Compositionalization of Speakers via Comprehensive Factorization -/

section Compositionalization

variable {D : Type u₁} [Category.{v₁} D] {L : Type u₂} [Category.{v₂} L]

/-- The *compositionalization* functor `s : D ⥤ E^p` projecting a general speaker `p : D ⥤ L`
into its
compositionalized semantic category `p.comprehensiveFibPresheaf.CoElements`. -/
@[implicit_reducible]
def Speaker.compositionalize (p : Speaker D L) : D ⥤ p.comprehensiveFibPresheaf.CoElements :=
  p.toComprehensiveFib

lemma Speaker.compositionalize_def (p : Speaker D L) :
    Speaker.compositionalize p = p.toComprehensiveFib := rfl

/-- The *compositionalized speaker* `p♯ : E^p ⥤ L`
projecting compositionalized concepts to their linguistic expressions. -/
@[implicit_reducible]
def Speaker.compositionalizeProj (p : Speaker D L) :
    p.comprehensiveFibPresheaf.CoElements ⥤ L :=
  p.comprehensiveFibProj

lemma Speaker.compositionalizeProj_def (p : Speaker D L) :
    Speaker.compositionalizeProj p = p.comprehensiveFibProj := rfl

/-- Strict factorization `Speaker.compositionalize p ⋙ Speaker.compositionalizeProj p = p`. -/
@[simp, grind =]
theorem Speaker.compositionalize_comp_proj (p : Speaker D L) :
    Speaker.compositionalize p ⋙ Speaker.compositionalizeProj p = p := rfl

/-- **Compositionalization Theorem.** Every speaker `p : D ⥤ L`
factors strictly as `D ⟶ E^p ⟶ L` where the first functor `s` is final and the second functor
`p♯` is a fibrational speaker (`IsFibrationalSpeaker`). -/
theorem speaker_comprehensive_factorization (p : Speaker D L) :
    ∃ (E : Type (max u₁ u₂ v₂)) (_ : Category.{v₂} E) (s : D ⥤ E) (pSharp : E ⥤ L),
      s ⋙ pSharp = p ∧ s.Final ∧ IsFibrationalSpeaker pSharp :=
  p.exists_comprehensive_fibration_factorization

end Compositionalization

/-! ### 3. Category Theory Paraphernalia (Appendix A) -/

section Paraphernalia

/-- Chevalley's comma-adjunction characterization of Grothendieck fibrations:
`p : E ⥤ C` is a Grothendieck fibration (`p.IsFibered`) if and only if the comparison functor
`Arrow.toCommaRight p : Arrow E ⥤ Comma (𝟭 C) p` admits a right adjoint whose counit is a
strictly base-target aligned natural isomorphism. -/
theorem fibration_chevalley_criterion {E : Type u₁} [Category.{v₁} E]
    {C : Type u₂} [Category.{v₂} C] (p : E ⥤ C) :
    p.IsFibered ↔
      ∃ (r : Comma (𝟭 C) p ⥤ Arrow E) (adj : Arrow.toCommaRight p ⊣ r),
        IsIso adj.counit ∧ Comma.IsBaseTargetAligned adj.counit :=
  p.isFibered_iff_adjunction_toCommaRight

/-- The *category of fibrations* `Fib / C` over a base category `C`,
whose objects are Grothendieck fibrations `p : E ⥤ C` and whose morphisms are cartesian functors
commuting strictly with the base projections. -/
structure FibrationOver (C : Type u) [Category.{v} C] : Type (max (u + 1) (v + 1)) where
  /-- Total category of the fibration. -/
  total : Type u
  /-- Category structure on the total category. -/
  [instCategory : Category.{v} total]
  /-- Projection functor onto the base category `C`. -/
  proj : total ⥤ C
  /-- Grothendieck fibration structure of `proj`. -/
  [instIsFibered : proj.IsFibered]

attribute [scoped instance] FibrationOver.instCategory FibrationOver.instIsFibered

namespace FibrationOver

variable {C : Type u} [Category.{v} C]

/-- Morphisms in `FibrationOver C`: cartesian functors `h : E ⥤ F`
satisfying `h ⋙ q = p`. -/
@[ext]
structure Hom (X Y : FibrationOver C) where
  /-- Underlying functor between total categories. -/
  functor : X.total ⥤ Y.total
  /-- Strict commutation `functor ⋙ Y.proj = X.proj` over the base category `C`. -/
  comm : functor ⋙ Y.proj = X.proj := by cat_disch
  /-- Preservation of cartesian arrows ( item `(cf2)`). -/
  cartesian : Functor.IsCartesianFunctor X.proj Y.proj functor

/-- Category structure on `FibrationOver C`. -/
@[simps! id_functor comp_functor]
instance instCategoryFibrationOver : Category (FibrationOver C) where
  Hom := Hom
  id X := ⟨𝟭 X.total, Functor.id_comp X.proj, Functor.IsCartesianFunctor.id X.proj⟩
  comp f g := ⟨f.functor ⋙ g.functor,
    by rw [Functor.assoc, g.comm, f.comm], f.cartesian.comp g.cartesian⟩

/-- Extensionality for morphisms in `FibrationOver C`. -/
@[ext]
lemma hom_ext {X Y : FibrationOver C} {f g : X ⟶ Y} (h : f.functor = g.functor) : f = g :=
  Hom.ext h

variable (C) in
/-- Forgetful functor `FibrationOver C ⥤ Over (Cat.of C)` forgetting the cartesian condition. -/
@[simps]
def forget : FibrationOver C ⥤ Over (Cat.of C) where
  obj X := Over.mk X.proj.toCatHom
  map f := Over.homMk f.functor.toCatHom (Cat.Hom.ext f.comm)

/-- `FibrationOver.forget C` is faithful. -/
instance instFaithfulForget : (forget C).Faithful where
  map_injective h := hom_ext (congrArg Cat.Hom.toFunctor (congrArg CommaMorphism.left h))

end FibrationOver

/-- Contravariant category of elements `∫_C W` of a presheaf
`W : Cᵒᵖ ⥤ Type w`. -/
abbrev contravariantElements {C : Type u₁} [Category.{v₁} C] (W : Cᵒᵖ ⥤ Type w) :
    Type (max u₁ w) :=
  W.CoElements

/-- Base projection `π_W : ∫_C W ⥤ C` of the contravariant category of
elements. -/
abbrev contravariantElementsProj {C : Type u₁} [Category.{v₁} C] (W : Cᵒᵖ ⥤ Type w) :
    contravariantElements W ⥤ C :=
  Functor.CoElements.π W

/-- **Grothendieck Construction Embedding.** Sending a presheaf `W : Cᵒᵖ ⥤ Type u`
to `∫_C W ⥤ C` defines a fully faithful functor `(Cᵒᵖ ⥤ Type u) ⥤ Over (Cat.of C)`. -/
theorem grothendieck_embedding_fully_faithful (C : Type u) [Category.{v} C] :
    (coElementsOverFunctor C).Full ∧ (coElementsOverFunctor C).Faithful :=
  ⟨inferInstance, inferInstance⟩

/-- **Grothendieck Construction Essential Image.** An object `X` of
`Over (Cat.of C)` lies in the essential image of `coElementsOverFunctor C` if and only if
`X.hom.toFunctor` is a discrete fibration. -/
theorem grothendieck_embedding_essImage_iff {C : Type u} [Category.{v} C] (X : Over (Cat.of C)) :
    (coElementsOverFunctor C).essImage X ↔ IsFibrationalSpeaker X.hom.toFunctor :=
  essImage_coElementsOverFunctor_iff X

/-- **Street–Walters Comprehensive Opfibration Factorization.**
Every functor `F : C ⥤ D` factors strictly as an initial functor followed by a covariant discrete
opfibration, realized via the left Kan extension of the terminal copresheaf along `F`. -/
theorem comprehensive_opfibration_factorization {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] (F : C ⥤ D) :
    F.comprehensiveOpfibPresheaf.IsLeftKanExtension F.comprehensiveOpfibUnit ∧
      ∃ (E : Type (max u₁ u₂ v₂)) (_ : Category.{v₂} E) (i : C ⥤ E) (p : E ⥤ D),
        i ⋙ p = F ∧ i.Initial ∧ p.IsDiscreteOpfibration :=
  ⟨inferInstance, F.exists_comprehensive_opfibration_factorization⟩

/-- **Street–Walters Comprehensive Fibration Factorization.**
Every functor `F : C ⥤ D` factors strictly as a final functor followed by a contravariant discrete
fibration. -/
theorem comprehensive_fibration_factorization {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] (F : C ⥤ D) :
    ∃ (E : Type (max u₁ u₂ v₂)) (_ : Category.{v₂} E) (s : C ⥤ E) (q : E ⥤ D),
      s ⋙ q = F ∧ s.Final ∧ q.IsDiscreteFibration :=
  F.exists_comprehensive_fibration_factorization

/-- **Comma Projection Lemma.** For any cospan `F : A ⥤ C`, `G : B ⥤ C`,
the first projection `Comma.fst F G : Comma F G ⥤ A` is a Grothendieck fibration and the second
projection `Comma.snd F G : Comma F G ⥤ B` is a Grothendieck opfibration. -/
theorem comma_projections_fibered_and_opfibered {A : Type u₁} [Category.{v₁} A]
    {B : Type u₂} [Category.{v₂} B] {C : Type u₃} [Category.{v₃} C]
    (F : A ⥤ C) (G : B ⥤ C) :
    (Comma.fst F G).IsFibered ∧ (Comma.snd F G).IsOpfibered :=
  ⟨Comma.instIsFiberedFst F G, inferInstance⟩

end Paraphernalia

end Papers.arxiv_2201_01136
