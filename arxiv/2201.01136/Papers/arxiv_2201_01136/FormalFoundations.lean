module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabrizio Genovese, Fosco Loregian, Caterina
   Puca, "Fibrational linguistics: First concepts", arXiv:2201.01136v2,
   https://arxiv.org/abs/2201.01136. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.CategoryTheory.FiberedCategory.DiscreteFibration
public import PaperLib.CategoryTheory.FiberedCategory.PresheafEquivalence
public import Papers.arxiv_2201_01136.Basic
public import Papers.arxiv_2201_01136.DoctrinesAndExamples

import PaperLib.CategoryTheory.Adjunction.Codiscrete

/-!
# Formal Foundations for Fibrational Linguistics

Formalization of `arXiv:2201.01136v2`, Section 5 (`sections/foundations.tex`):

- **Categories of speakers over a language**:
  - `SpeakersOver L` (`DiscreteFibrationOver L`), capturing discrete fibrations `p : E ⥤ L` in
    `Cat` and all base-commuting functors between them, together with fiberwise reindexing
    naturality (`speakersOver_hom_reindex_naturality`).
  - `DoctrineSpeakersOver LD L`, the full subcategory of the comma category
    `CostructuredArrow LD.forget (LD.forget.obj L)` (`U / L`) spanned by discrete fibrations,
    together with its faithful comparison functor to `SpeakersOver (LD.forget.obj L)`, equivalence
    when `LD = allCat`, and separating counterexample on `LD = mcg`
    (`README.md#formalization-notes`).
- **Pullback action and category of extended languages** (`\cate{ELang}`, `foundations.tex:47`):
  - Contravariant pullback functors `SpeakersOver.pullbackFunctor F : SpeakersOver L' ⥤
    SpeakersOver L` along `F : L ⥤ L'`, satisfying the universal pullback bijection
    `SpeakersOver.pullbackHomEquiv`.
  - Total category `ExtendedLanguages LD` of the Grothendieck construction of pullback along
    `LD.forget`, equipped with its projection `ExtendedLanguages.proj LD : ExtendedLanguages LD ⥤
    LD.Obj`, proved to be a Grothendieck fibration (`instIsFiberedProj`) whose fiber over each
    `L` is canonically equivalent to `SpeakersOver (LD.forget.obj L)`.
- **The comma subcategory `SpkArrow LD` (`\Spk^\to`, `foundations.tex:75`) and equivalence with
  `ExtendedLanguages LD`**:
  - `SpkArrow LD`, the full subcategory of `Comma (𝟭 Cat.{v, u}) LD.forget` spanned by discrete
    fibrations `p : E ⥤ LD.forget.obj L`, together with the canonical equivalence
    `extendedLanguagesEquivSpkArrow LD : ExtendedLanguages LD ≌ SpkArrow LD` commuting strictly
    with the language projections to `LD.Obj`.

## Main declarations

- `Papers.arxiv_2201_01136.SpeakersOver`,
  `Papers.arxiv_2201_01136.SpeakersOver.fiberMap`,
  `Papers.arxiv_2201_01136.speakersOver_hom_reindex_naturality`: category of fibrational
  speakers over `L` and naturality of fiber reindexing.
- `Papers.arxiv_2201_01136.DoctrineSpeakersOver`,
  `Papers.arxiv_2201_01136.DoctrineSpeakersOver.toSpeakersOver`,
  `Papers.arxiv_2201_01136.doctrineSpeakersOverAllCatEquiv`,
  `Papers.arxiv_2201_01136.exists_doctrineSpeakersOver_not_essSurj`: doctrine-internal comma
  category of speakers and comparison with `SpeakersOver`.
- `Papers.arxiv_2201_01136.SpeakersOver.pullbackFunctor`,
  `Papers.arxiv_2201_01136.SpeakersOver.pullbackHomEquiv`: contravariant pullback of fibrational
  speakers along base translations.
- `Papers.arxiv_2201_01136.ExtendedLanguages`,
  `Papers.arxiv_2201_01136.ExtendedLanguages.proj`,
  `Papers.arxiv_2201_01136.ExtendedLanguages.instIsFiberedProj`,
  `Papers.arxiv_2201_01136.ExtendedLanguages.fiberEquiv`: category of extended languages and its
  Grothendieck fibration structure (`foundations.tex:47`).
- `Papers.arxiv_2201_01136.SpkArrow`,
  `Papers.arxiv_2201_01136.SpkArrow.projMeaning`,
  `Papers.arxiv_2201_01136.SpkArrow.projLanguage`,
  `Papers.arxiv_2201_01136.extendedLanguagesEquivSpkArrow`: the formal environment category
  `\Spk^\to` (`foundations.tex:75`) and its canonical equivalence over `LD.Obj` with
  `ExtendedLanguages LD`.

## Source correspondence

- Definition 5 (`sections/foundations.tex`): `SpeakersOver`, `SpeakersOver.mk`,
  `SpeakersOver.fiberMap`, `speakersOver_hom_reindex_naturality`, `DoctrineSpeakersOver`,
  `DoctrineSpeakersOver.toSpeakersOver`, `doctrineSpeakersOverAllCatEquiv`,
  `exists_doctrineSpeakersOver_not_essSurj`.
- Definition 6 (`sections/foundations.tex`): `SpeakersOver.pullbackFunctor`,
  `SpeakersOver.pullbackHomEquiv`, `ExtendedLanguages`, `ExtendedLanguages.proj`,
  `ExtendedLanguages.instIsFiberedProj`, `ExtendedLanguages.fiberEquiv`.
- Definition 7 (`sections/foundations.tex`): `isSpkArrow`, `SpkArrow`, `SpkArrow.mk`,
  `SpkArrow.projMeaning`, `SpkArrow.projLanguage`, `extendedLanguagesEquivSpkArrow`.

## Formalization Notes

See `README.md#formalization-notes` (verified by `exists_doctrineSpeakersOver_not_essSurj` and
`extendedLanguagesEquivSpkArrow`).
-/

public section

namespace Papers.arxiv_2201_01136

open CategoryTheory Opposite

universe v u

/-! ### 1. Categories of Speakers Over a Language -/

section SpeakersOver

/-- The category `Spk(L) = DFib / L` (`sections/foundations.tex:33–36`) of
fibrational speakers `p : E ⥤ L` over a language category `L : Cat.{v, u}` and all
base-commuting functors between them. -/
abbrev SpeakersOver (L : Cat.{v, u}) : Type (max (u + 1) (v + 1)) :=
  DiscreteFibrationOver L

namespace SpeakersOver

/-- Bundle a fibrational speaker `p : E ⥤ L` (`E : Type u`) as an object of `SpeakersOver L`. -/
@[expose, simps!]
def mk {L : Cat.{v, u}} {E : Type u} [Category.{v} E] (p : Speaker E L)
    [p.IsDiscreteFibration] : SpeakersOver L :=
  DiscreteFibrationOver.mk p

lemma mk_def {L : Cat.{v, u}} {E : Type u} [Category.{v} E] (p : Speaker E L)
    [p.IsDiscreteFibration] : mk p = DiscreteFibrationOver.mk p := rfl

/-- Fiberwise map `H_c : E_c → F_c` (`sections/foundations.tex:39`) induced on meaning fibers by
a morphism `H : P ⟶ Q` in `SpeakersOver L`. -/
@[expose]
def fiberMap {L : Cat.{v, u}} {P Q : SpeakersOver L} (H : P ⟶ Q) (c : L)
    (x : Speaker.meaningFibre P.obj.hom.toFunctor c) :
    Speaker.meaningFibre Q.obj.hom.toFunctor c :=
  ⟨H.hom.left.toFunctor.obj x.1,
    (Functor.congr_obj (congrArg Cat.Hom.toFunctor (Over.w H.hom)) x.1).trans x.2⟩

lemma fiberMap_def {L : Cat.{v, u}} {P Q : SpeakersOver L} (H : P ⟶ Q) (c : L)
    (x : Speaker.meaningFibre P.obj.hom.toFunctor c) :
    fiberMap H c x =
      ⟨H.hom.left.toFunctor.obj x.1,
        (Functor.congr_obj (congrArg Cat.Hom.toFunctor (Over.w H.hom)) x.1).trans x.2⟩ := rfl

/-- **Naturality of Fiber Reindexing (`sections/foundations.tex:40–44`).** Every morphism
`H : P ⟶ Q` in `SpeakersOver L` commutes strictly with contravariant reindexing along any
grammatical morphism `u : c ⟶ c'` in `L`: `H_c (u^* x) = u^* (H_{c'} x)`. -/
theorem speakersOver_hom_reindex_naturality {L : Cat.{v, u}} {P Q : SpeakersOver L}
    (H : P ⟶ Q) {c c' : L} (u : c ⟶ c') (x : Speaker.meaningFibre P.obj.hom.toFunctor c') :
    fiberMap H c (Speaker.reindex P.obj.hom.toFunctor u x) =
      Speaker.reindex Q.obj.hom.toFunctor u (fiberMap H c' x) := by
  apply Functor.Fiber.fiberInclusion_obj_inj
  let η : P.obj.hom.toFunctor.fiberPresheaf ⟶ Q.obj.hom.toFunctor.fiberPresheaf :=
    Functor.fiberPresheafMap H.hom.left.toFunctor (congrArg Cat.Hom.toFunctor (Over.w H.hom))
  have hnat := ConcreteCategory.congr_hom (η.naturality u.op)
    (Speaker.meaningFibreEquiv P.obj.hom.toFunctor c' x)
  exact congrArg Subtype.val hnat

end SpeakersOver

/-- Predicate singling out discrete fibrations inside the comma category
`CostructuredArrow LD.forget (LD.forget.obj L)` (`U / L`, `sections/foundations.tex:25–30`). -/
@[expose]
def isDoctrineSpeakerOver (LD : LinguisticDoctrine.{v, u}) (L : LD.Obj) :
    ObjectProperty (CostructuredArrow LD.forget (LD.forget.obj L)) :=
  fun X ↦ IsFibrationalSpeaker X.hom.toFunctor

/-- The full subcategory `DoctrineSpeakersOver LD L` of the comma category `U / L` spanned by
discrete fibrations (`sections/foundations.tex:25–30`), where both the meaning category and
translations lie inside the doctrine `LD`. -/
abbrev DoctrineSpeakersOver (LD : LinguisticDoctrine.{v, u}) (L : LD.Obj) :
    Type (max (u + 1) (v + 1)) :=
  (isDoctrineSpeakerOver LD L).FullSubcategory

namespace DoctrineSpeakersOver

/-- Bundle a doctrine morphism `p : E ⟶ L` in `LD.Obj` whose underlying functor is a discrete
fibration as an object of `DoctrineSpeakersOver LD L`. -/
@[expose, simps!]
def mk {LD : LinguisticDoctrine.{v, u}} {E L : LD.Obj} (p : E ⟶ L)
    [hp : IsFibrationalSpeaker (LD.forget.map p).toFunctor] :
    DoctrineSpeakersOver LD L :=
  ⟨CostructuredArrow.mk (Y := E) (LD.forget.map p), hp⟩

/-- Every object of `DoctrineSpeakersOver LD L` has a discrete-fibration projection. -/
instance instIsDiscreteFibration {LD : LinguisticDoctrine.{v, u}} {L : LD.Obj}
    (X : DoctrineSpeakersOver LD L) : IsFibrationalSpeaker X.obj.hom.toFunctor :=
  X.property

/-- Faithful forgetful comparison functor `DoctrineSpeakersOver LD L ⥤
SpeakersOver (LD.forget.obj L)` forgetting the doctrine membership on meaning categories and
translations. -/
@[expose, simps]
def toSpeakersOver (LD : LinguisticDoctrine.{v, u}) (L : LD.Obj) :
    DoctrineSpeakersOver LD L ⥤ SpeakersOver (LD.forget.obj L) where
  obj X := ⟨Over.mk X.obj.hom, X.property⟩
  map f := InducedCategory.homMk
    (Over.homMk (LD.forget.map f.hom.left) (CostructuredArrow.w f.hom))

/-- `DoctrineSpeakersOver.toSpeakersOver` is faithful because `LD.forget` is faithful. -/
instance instFaithfulToSpeakersOver (LD : LinguisticDoctrine.{v, u}) (L : LD.Obj) :
    (toSpeakersOver LD L).Faithful where
  map_injective h := InducedCategory.hom_ext (CostructuredArrow.hom_ext _ _
    (LD.forget.map_injective (congrArg CommaMorphism.left (congrArg InducedCategory.Hom.hom h))))

end DoctrineSpeakersOver

/-- When `LD = LinguisticDoctrine.allCat`, `DoctrineSpeakersOver allCat L` is canonically
equivalent to `SpeakersOver (allCat.forget.obj L)`. -/
@[expose]
def doctrineSpeakersOverAllCatEquiv (L : LinguisticDoctrine.allCat.{v, u}.Obj) :
    DoctrineSpeakersOver LinguisticDoctrine.allCat.{v, u} L ≌
      SpeakersOver (LinguisticDoctrine.allCat.{v, u}.forget.obj L) where
  functor := DoctrineSpeakersOver.toSpeakersOver LinguisticDoctrine.allCat L
  inverse :=
    { obj := fun X ↦
        ⟨CostructuredArrow.mk
          (Y := (⟨X.obj.left, trivial⟩ : LinguisticDoctrine.allCat.{v, u}.Obj))
          (X.obj.hom : LinguisticDoctrine.allCat.{v, u}.forget.obj ⟨X.obj.left, trivial⟩ ⟶
            LinguisticDoctrine.allCat.{v, u}.forget.obj L),
          X.property⟩
      map := fun {X Y} f ↦ InducedCategory.homMk
        (CostructuredArrow.homMk
          (⟨f.hom.left.toFunctor, trivial⟩ :
            (⟨X.obj.left, trivial⟩ : LinguisticDoctrine.allCat.{v, u}.Obj) ⟶
              ⟨Y.obj.left, trivial⟩)
          (Over.w f.hom)) }
  unitIso := NatIso.ofComponents
    (fun X ↦ InducedCategory.isoMk (CostructuredArrow.isoMk (Iso.refl _) rfl))
    (fun _ ↦ by
      ext : 4
      dsimp [DoctrineSpeakersOver.toSpeakersOver]
      exact (Functor.comp_id _).trans (Functor.id_comp _).symm)
  counitIso := NatIso.ofComponents
    (fun X ↦ InducedCategory.isoMk (Over.isoMk (Iso.refl _) rfl))
    (fun _ ↦ by
      ext : 2
      apply Cat.Hom.ext
      dsimp [DoctrineSpeakersOver.toSpeakersOver]
      exact (Functor.comp_id _).trans (Functor.id_comp _).symm)

/-- The forward functor of `doctrineSpeakersOverAllCatEquiv L` is
`DoctrineSpeakersOver.toSpeakersOver LinguisticDoctrine.allCat L`. -/
@[simp]
lemma doctrineSpeakersOverAllCatEquiv_functor (L : LinguisticDoctrine.allCat.{v, u}.Obj) :
    (doctrineSpeakersOverAllCatEquiv L).functor =
      DoctrineSpeakersOver.toSpeakersOver LinguisticDoctrine.allCat L := rfl

/-- **Doctrine-Comma vs. Slice Separation (`sections/foundations.tex:25–36`).** Over the
one-object maximally connected groupoid `Codiscrete PUnit` in `LD = LinguisticDoctrine.mcg`, the
trivial discrete fibration `Prod.snd (Discrete Bool) (Codiscrete PUnit)` belongs to
`SpeakersOver (LD.forget.obj L)` but is not isomorphic to any object in the image of
`DoctrineSpeakersOver LD L`, because every object in `DoctrineSpeakersOver LD L` has a
maximally connected total category whereas `Discrete Bool × Codiscrete PUnit` has two
non-isomorphic objects. -/
theorem exists_doctrineSpeakersOver_not_essSurj :
    ∃ (L : LinguisticDoctrine.mcg.{0, 0}.Obj)
      (P : SpeakersOver (LinguisticDoctrine.mcg.{0, 0}.forget.obj L)),
      ¬ (DoctrineSpeakersOver.toSpeakersOver LinguisticDoctrine.mcg.{0, 0} L).essImage P := by
  let L : LinguisticDoctrine.mcg.{0, 0}.Obj :=
    ⟨Cat.of (Codiscrete PUnit), fun x y ↦ ⟨Codiscrete.uniqueHom x y⟩⟩
  let p : Speaker (Discrete Bool × Codiscrete PUnit) (Codiscrete PUnit) :=
    CategoryTheory.Prod.snd (Discrete Bool) (Codiscrete PUnit)
  let P : SpeakersOver (LinguisticDoctrine.mcg.{0, 0}.forget.obj L) :=
    @SpeakersOver.mk _ _ _ p (instIsDiscreteFibrationProdSndDiscrete Bool (Codiscrete PUnit))
  refine ⟨L, P, ?_⟩
  rintro ⟨X, ⟨e⟩⟩
  have hmcg : ∀ x y : (X.obj.left.1 : Type), Nonempty (Unique (x ⟶ y)) := X.obj.left.2
  let F := e.hom.hom.left.toFunctor
  let G := e.inv.hom.left.toFunctor
  have hGF : G ⋙ F = 𝟭 _ :=
    congrArg Cat.Hom.toFunctor
      (congrArg CommaMorphism.left (congrArg InducedCategory.Hom.hom e.inv_hom_id))
  let a : P.obj.left := (Discrete.mk false, Codiscrete.mk PUnit.unit)
  let b : P.obj.left := (Discrete.mk true, Codiscrete.mk PUnit.unit)
  obtain ⟨u⟩ := hmcg (G.obj a) (G.obj b)
  let f : a ⟶ b :=
    eqToHom (Functor.congr_obj hGF a).symm ≫ F.map u.default ≫ eqToHom (Functor.congr_obj hGF b)
  exact Bool.false_ne_true (Discrete.eq_of_hom f.1)

end SpeakersOver

/-! ### 2. Contravariant Pullback and Extended Languages (`\cate{ELang}`, `foundations.tex:47`) -/

section ExtendedLanguages

namespace SpeakersOver

/-- Pullback object `F^*(Q)` (`sections/foundations.tex:48`) of a fibrational speaker
`Q : SpeakersOver L'` along a functor `F : L ⥤ L'`, given by `PullbackCat.sndFunctor`. -/
@[expose]
def pullbackObj {L L' : Cat.{v, u}} (F : L ⥤ L') (Q : SpeakersOver L') : SpeakersOver L :=
  SpeakersOver.mk (Functor.PullbackCat.sndFunctor Q.obj.hom.toFunctor F)

/-- Pullback morphism `F^*(α) : F^*(Q₁) ⟶ F^*(Q₂)` induced by `α : Q₁ ⟶ Q₂` in
`SpeakersOver L'`. -/
@[expose]
def pullbackMap {L L' : Cat.{v, u}} (F : L ⥤ L') {Q₁ Q₂ : SpeakersOver L'} (α : Q₁ ⟶ Q₂) :
    pullbackObj F Q₁ ⟶ pullbackObj F Q₂ :=
  have hK : α.hom.left.toFunctor ⋙ Q₂.obj.hom.toFunctor = Q₁.obj.hom.toFunctor :=
    (congrArg Cat.Hom.toFunctor (Over.w α.hom)).trans (Functor.comp_id _)
  InducedCategory.homMk
    (Over.homMk
      (Functor.PullbackCat.map α.hom.left.toFunctor (𝟭 L) hK (Functor.id_comp F)).toCatHom
      (Cat.Hom.ext
        ((Functor.PullbackCat.lift_comp_sndFunctor
          (G := Functor.PullbackCat.fstFunctor Q₁.obj.hom.toFunctor F ⋙ α.hom.left.toFunctor)
          (H := Functor.PullbackCat.sndFunctor Q₁.obj.hom.toFunctor F ⋙ 𝟭 L)
          ((Functor.assoc _ _ _).trans
            ((congrArg (Functor.PullbackCat.fstFunctor Q₁.obj.hom.toFunctor F ⋙ ·) hK).trans
              ((Functor.PullbackCat.fstFunctor_comp_eq_sndFunctor_comp _ _).trans
                (by rw [Functor.comp_id]))))).trans (Functor.comp_id _))))

@[simp]
lemma pullbackMap_hom_left {L L' : Cat.{v, u}} (F : L ⥤ L') {Q₁ Q₂ : SpeakersOver L'}
    (α : Q₁ ⟶ Q₂) :
    (pullbackMap F α).hom.left.toFunctor =
      Functor.PullbackCat.map α.hom.left.toFunctor (𝟭 L)
        ((congrArg Cat.Hom.toFunctor (Over.w α.hom)).trans (Functor.comp_id _))
        (Functor.id_comp F) := rfl

/-- **Universal Pullback Bijection.** Morphisms `P ⟶ pullbackObj F Q` in
`SpeakersOver L` correspond bijectively to functors `H : P.obj.left ⥤ Q.obj.left` satisfying
`H ⋙ Q.obj.hom.toFunctor = P.obj.hom.toFunctor ⋙ F`. -/
@[expose]
def pullbackHomEquiv {L L' : Cat.{v, u}} (F : L ⥤ L') (P : SpeakersOver L) (Q : SpeakersOver L') :
    (P ⟶ pullbackObj F Q) ≃
      { H : P.obj.left ⥤ Q.obj.left // H ⋙ Q.obj.hom.toFunctor = P.obj.hom.toFunctor ⋙ F } where
  toFun m :=
    ⟨m.hom.left.toFunctor ⋙ Functor.PullbackCat.fstFunctor Q.obj.hom.toFunctor F,
      (Functor.assoc _ _ _).trans
        ((congrArg (m.hom.left.toFunctor ⋙ ·)
          (Functor.PullbackCat.fstFunctor_comp_eq_sndFunctor_comp _ _)).trans
          ((Functor.assoc _ _ _).symm.trans
            (congrArg (· ⋙ F) (congrArg Cat.Hom.toFunctor (Over.w m.hom)))))⟩
  invFun H :=
    InducedCategory.homMk
      (Over.homMk (Functor.PullbackCat.lift H.2).toCatHom
        (Cat.Hom.ext (Functor.PullbackCat.lift_comp_sndFunctor H.2)))
  left_inv m :=
    InducedCategory.hom_ext
      (Over.OverMorphism.ext
        (Cat.Hom.ext
          (Functor.PullbackCat.functor_ext rfl
            (congrArg Cat.Hom.toFunctor (Over.w m.hom).symm))))
  right_inv _ := Subtype.ext rfl

@[simp]
lemma pullbackHomEquiv_apply_val {L L' : Cat.{v, u}} (F : L ⥤ L') (P : SpeakersOver L)
    (Q : SpeakersOver L') (m : P ⟶ pullbackObj F Q) :
    (pullbackHomEquiv F P Q m).1 =
      m.hom.left.toFunctor ⋙ Functor.PullbackCat.fstFunctor Q.obj.hom.toFunctor F := rfl

lemma pullbackHomEquiv_symm_apply_val {L L' : Cat.{v, u}} (F : L ⥤ L') (P : SpeakersOver L)
    (Q : SpeakersOver L')
    (H : { H : P.obj.left ⥤ Q.obj.left //
      H ⋙ Q.obj.hom.toFunctor = P.obj.hom.toFunctor ⋙ F }) :
    (pullbackHomEquiv F P Q ((pullbackHomEquiv F P Q).symm H)).1 = H.1 :=
  congrArg Subtype.val ((pullbackHomEquiv F P Q).apply_symm_apply H)

lemma pullbackHomEquiv_pullbackMap_val {L L' : Cat.{v, u}} (F : L ⥤ L')
    {Q₁ Q₂ : SpeakersOver L'} (α : Q₁ ⟶ Q₂) :
    (pullbackHomEquiv F (pullbackObj F Q₁) Q₂ (pullbackMap F α)).1 =
      Functor.PullbackCat.fstFunctor Q₁.obj.hom.toFunctor F ⋙ α.hom.left.toFunctor := by
  rw [pullbackHomEquiv_apply_val]
  dsimp only [pullbackMap, InducedCategory.homMk, Over.homMk, Over.Hom.left,
    CostructuredArrow.homMk, Functor.toCatHom, Cat.Hom.toFunctor]
  rw [Functor.PullbackCat.map_def]
  exact Functor.PullbackCat.lift_comp_fstFunctor _

/-- Contravariant pullback functor `F^* : SpeakersOver L' ⥤ SpeakersOver L`
(`sections/foundations.tex:48`) induced by `F : L ⥤ L'`. -/
@[expose]
def pullbackFunctor {L L' : Cat.{v, u}} (F : L ⥤ L') : SpeakersOver L' ⥤ SpeakersOver L where
  obj Q := pullbackObj F Q
  map α := pullbackMap F α
  map_id Q := by
    apply (pullbackHomEquiv F (pullbackObj F Q) Q).injective
    apply Subtype.ext
    rw [pullbackHomEquiv_pullbackMap_val, pullbackHomEquiv_apply_val]
    exact (Functor.comp_id _).trans (Functor.id_comp _).symm
  map_comp {X Y Z} α β := by
    apply (pullbackHomEquiv F (pullbackObj F X) Z).injective
    apply Subtype.ext
    rw [pullbackHomEquiv_pullbackMap_val, pullbackHomEquiv_apply_val]
    exact (Functor.assoc _ _ _).trans
      ((congrArg (· ⋙ β.hom.left.toFunctor)
        (pullbackHomEquiv_pullbackMap_val F α).symm).trans
        ((Functor.assoc _ _ _).symm.trans
          (congrArg ((pullbackMap F α).hom.left.toFunctor ⋙ ·)
            (pullbackHomEquiv_pullbackMap_val F β).symm)))

@[simp]
lemma pullbackFunctor_obj {L L' : Cat.{v, u}} (F : L ⥤ L') (Q : SpeakersOver L') :
    (pullbackFunctor F).obj Q = pullbackObj F Q := rfl

@[simp]
lemma pullbackFunctor_map {L L' : Cat.{v, u}} (F : L ⥤ L') {Q₁ Q₂ : SpeakersOver L'}
    (α : Q₁ ⟶ Q₂) :
    (pullbackFunctor F).map α = pullbackMap F α := rfl

end SpeakersOver

/-- The *category of extended languages* `ELang` (`sections/foundations.tex:47–49`) obtained via
the Grothendieck construction of the contravariant pullback assignment `L ↦ SpeakersOver (U L)`
over a linguistic doctrine `LD`. -/
@[ext]
structure ExtendedLanguages (LD : LinguisticDoctrine.{v, u}) : Type (max (u + 1) (v + 1)) where
  /-- Base language in the linguistic doctrine `LD`. -/
  lang : LD.Obj
  /-- Fibrational speaker over `LD.forget.obj lang`. -/
  spk : SpeakersOver (LD.forget.obj lang)

namespace ExtendedLanguages

/-- Morphisms `(lang₁, spk₁) ⟶ (lang₂, spk₂)` in `ExtendedLanguages LD`: a doctrine morphism
`langHom : lang₁ ⟶ lang₂` together with a vertical morphism
`spkHom : spk₁ ⟶ SpeakersOver.pullbackObj (LD.forget.map langHom).toFunctor spk₂` in
`SpeakersOver (LD.forget.obj lang₁)`. -/
structure Hom {LD : LinguisticDoctrine.{v, u}} (X Y : ExtendedLanguages LD) where
  /-- Translation morphism in the linguistic doctrine `LD`. -/
  langHom : X.lang ⟶ Y.lang
  /-- Speaker morphism into the pullback along `LD.forget.map langHom`. -/
  spkHom : X.spk ⟶ SpeakersOver.pullbackObj (LD.forget.map langHom).toFunctor Y.spk

private lemma hom_ext_aux {LD : LinguisticDoctrine.{v, u}} {X Y : ExtendedLanguages LD}
    {f g : Hom X Y} (h₁ : f.langHom = g.langHom)
    (h₂ : (SpeakersOver.pullbackHomEquiv _ X.spk Y.spk f.spkHom).1 =
      (SpeakersOver.pullbackHomEquiv _ X.spk Y.spk g.spkHom).1) : f = g := by
  cases f with | mk f₁ f₂ =>
  cases g with | mk g₁ g₂ =>
  dsimp at h₁; subst h₁
  congr 1
  exact (SpeakersOver.pullbackHomEquiv _ X.spk Y.spk).injective (Subtype.ext h₂)

/-- Category structure on `ExtendedLanguages LD` (`sections/foundations.tex:47–49`). -/
instance instCategory (LD : LinguisticDoctrine.{v, u}) : Category (ExtendedLanguages LD) where
  Hom := Hom
  id X :=
    { langHom := 𝟙 X.lang
      spkHom :=
        (SpeakersOver.pullbackHomEquiv (LD.forget.map (𝟙 X.lang)).toFunctor X.spk X.spk).symm
          ⟨𝟭 X.spk.obj.left, by
            rw [LD.forget.map_id]
            exact (Functor.id_comp _).trans (Functor.comp_id _).symm⟩ }
  comp {X Y Z} f g :=
    { langHom := f.langHom ≫ g.langHom
      spkHom :=
        let hF := SpeakersOver.pullbackHomEquiv (LD.forget.map f.langHom).toFunctor X.spk Y.spk
          f.spkHom
        let hG := SpeakersOver.pullbackHomEquiv (LD.forget.map g.langHom).toFunctor Y.spk Z.spk
          g.spkHom
        (SpeakersOver.pullbackHomEquiv (LD.forget.map (f.langHom ≫ g.langHom)).toFunctor
          X.spk Z.spk).symm
          ⟨hF.1 ⋙ hG.1, by
            rw [Functor.assoc, hG.2, ← Functor.assoc, hF.2, Functor.assoc]
            rfl⟩ }
  id_comp {X Y} f := by
    refine hom_ext_aux (Category.id_comp f.langHom) ?_
    simp only [SpeakersOver.pullbackHomEquiv_symm_apply_val, Functor.id_comp]
  comp_id {X Y} f := by
    refine hom_ext_aux (Category.comp_id f.langHom) ?_
    simp only [SpeakersOver.pullbackHomEquiv_symm_apply_val, Functor.comp_id]
  assoc {W X Y Z} f g h := by
    refine hom_ext_aux (Category.assoc f.langHom g.langHom h.langHom) ?_
    simp only [SpeakersOver.pullbackHomEquiv_symm_apply_val, Functor.assoc]

@[simp]
lemma instCategory_id_langHom {LD : LinguisticDoctrine.{v, u}} (X : ExtendedLanguages LD) :
    (𝟙 X : X ⟶ X).langHom = 𝟙 X.lang := rfl

@[simp]
lemma instCategory_comp_langHom {LD : LinguisticDoctrine.{v, u}}
    {X Y Z : ExtendedLanguages LD} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).langHom = f.langHom ≫ g.langHom := rfl

@[simp]
lemma instCategory_id_spkHom {LD : LinguisticDoctrine.{v, u}} (X : ExtendedLanguages LD) :
    (𝟙 X : X ⟶ X).spkHom =
      (SpeakersOver.pullbackHomEquiv (LD.forget.map (𝟙 X.lang)).toFunctor X.spk X.spk).symm
        ⟨𝟭 X.spk.obj.left, by
          rw [LD.forget.map_id]
          exact (Functor.id_comp _).trans (Functor.comp_id _).symm⟩ := rfl

@[simp]
lemma instCategory_comp_spkHom {LD : LinguisticDoctrine.{v, u}}
    {X Y Z : ExtendedLanguages LD} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).spkHom =
      let hF := SpeakersOver.pullbackHomEquiv (LD.forget.map f.langHom).toFunctor X.spk Y.spk
        f.spkHom
      let hG := SpeakersOver.pullbackHomEquiv (LD.forget.map g.langHom).toFunctor Y.spk Z.spk
        g.spkHom
      (SpeakersOver.pullbackHomEquiv (LD.forget.map (f.langHom ≫ g.langHom)).toFunctor
        X.spk Z.spk).symm
        ⟨hF.1 ⋙ hG.1, by
          rw [Functor.assoc, hG.2, ← Functor.assoc, hF.2, Functor.assoc]
          rfl⟩ := rfl

lemma spkHom_id_val {LD : LinguisticDoctrine.{v, u}} (X : ExtendedLanguages LD) :
    (SpeakersOver.pullbackHomEquiv (LD.forget.map (𝟙 X : X ⟶ X).langHom).toFunctor
      X.spk X.spk (𝟙 X : X ⟶ X).spkHom).1 = 𝟭 X.spk.obj.left := by
  simp only [instCategory_id_langHom, instCategory_id_spkHom,
    SpeakersOver.pullbackHomEquiv_symm_apply_val]

lemma spkHom_comp_val {LD : LinguisticDoctrine.{v, u}}
    {X Y Z : ExtendedLanguages LD} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (SpeakersOver.pullbackHomEquiv (LD.forget.map (f ≫ g).langHom).toFunctor
      X.spk Z.spk (f ≫ g).spkHom).1 =
    (SpeakersOver.pullbackHomEquiv (LD.forget.map f.langHom).toFunctor
        X.spk Y.spk f.spkHom).1 ⋙
      (SpeakersOver.pullbackHomEquiv (LD.forget.map g.langHom).toFunctor
        Y.spk Z.spk g.spkHom).1 := by
  simp only [instCategory_comp_langHom, instCategory_comp_spkHom,
    SpeakersOver.pullbackHomEquiv_symm_apply_val]

/-- Extensionality for morphisms in `ExtendedLanguages LD`. -/
@[ext]
lemma hom_ext {LD : LinguisticDoctrine.{v, u}} {X Y : ExtendedLanguages LD} {f g : X ⟶ Y}
    (h₁ : f.langHom = g.langHom)
    (h₂ : (SpeakersOver.pullbackHomEquiv _ X.spk Y.spk f.spkHom).1 =
      (SpeakersOver.pullbackHomEquiv _ X.spk Y.spk g.spkHom).1) : f = g :=
  hom_ext_aux h₁ h₂

/-- The canonical projection functor `Λ : ELang ⥤ LD` (`sections/foundations.tex:48`)
forgetting the speaker component. -/
@[expose, simps]
def proj (LD : LinguisticDoctrine.{v, u}) : ExtendedLanguages LD ⥤ LD.Obj where
  obj X := X.lang
  map f := f.langHom

/-- **Grothendieck Fibration Structure of `ExtendedLanguages.proj`
(`sections/foundations.tex:48`).** For any linguistic doctrine `LD`,
`ExtendedLanguages.proj LD : ExtendedLanguages LD ⥤ LD.Obj` is a Grothendieck fibration
(`Functor.IsFibered`), with cartesian lift of `F : L ⟶ Y.lang` given by the pullback
`(L, (LD.forget.map F)^* Y.spk)`. -/
instance instIsFiberedProj (LD : LinguisticDoctrine.{v, u}) : (proj LD).IsFibered := by
  refine Functor.IsFibered.of_exists_isStronglyCartesian fun Y L F ↦ ?_
  let F' : L ⟶ Y.lang := F
  let spkX : SpeakersOver (LD.forget.obj L) :=
    SpeakersOver.pullbackObj (LD.forget.map F').toFunctor Y.spk
  let X : ExtendedLanguages LD := ⟨L, spkX⟩
  let φ : X ⟶ Y := ⟨F', 𝟙 spkX⟩
  refine ⟨X, φ, { toIsHomLift := IsHomLift.map (p := proj LD) φ, universal_property' := ?_ }⟩
  intro Z w ψ hψ
  let w' : Z.lang ⟶ L := w
  have hw : ψ.langHom = w' ≫ F' := by
    have h := IsHomLift.fac' (proj LD) (w ≫ F) ψ
    simp only [proj_map, eqToHom_refl, Category.id_comp, Category.comp_id] at h
    exact h
  let hψ_fun := SpeakersOver.pullbackHomEquiv (LD.forget.map ψ.langHom).toFunctor Z.spk Y.spk
    ψ.spkHom
  have hlift_comm :
      hψ_fun.1 ⋙ Y.spk.obj.hom.toFunctor =
        (Z.spk.obj.hom.toFunctor ⋙ (LD.forget.map w').toFunctor) ⋙
          (LD.forget.map F').toFunctor := by
    rw [hψ_fun.2, hw, LD.forget.map_comp]
    rfl
  let liftF : Z.spk.obj.left ⥤ spkX.obj.left :=
    Functor.PullbackCat.lift (G := hψ_fun.1)
      (H := Z.spk.obj.hom.toFunctor ⋙ (LD.forget.map w').toFunctor) hlift_comm
  let χ_spk : Z.spk ⟶ SpeakersOver.pullbackObj (LD.forget.map w').toFunctor spkX :=
    (SpeakersOver.pullbackHomEquiv (L := LD.forget.obj Z.lang) (L' := LD.forget.obj L)
      (LD.forget.map w').toFunctor Z.spk spkX).symm
      ⟨liftF, Functor.PullbackCat.lift_comp_sndFunctor hlift_comm⟩
  let χ : Z ⟶ X := ⟨w', χ_spk⟩
  have hχ_lift : (proj LD).IsHomLift w χ := IsHomLift.map (p := proj LD) χ
  have hχ_fac : χ ≫ φ = ψ := by
    refine hom_ext hw.symm ?_
    rw [spkHom_comp_val]
    simp only [χ, φ, χ_spk, SpeakersOver.pullbackHomEquiv_apply_val]
    exact Functor.PullbackCat.lift_comp_fstFunctor hlift_comm
  refine ⟨χ, ⟨hχ_lift, hχ_fac⟩, fun χ' ⟨hχ'_lift, hχ'_fac⟩ ↦ ?_⟩
  have hw' : χ'.langHom = w' := by
    have h := IsHomLift.fac' (proj LD) w χ'
    simp only [proj_map, eqToHom_refl, Category.id_comp] at h
    exact h
  refine hom_ext hw' ?_
  have hfac_fun := congrArg
    (fun m : Z ⟶ Y ↦ (SpeakersOver.pullbackHomEquiv _ Z.spk Y.spk m.spkHom).1) hχ'_fac
  rw [spkHom_comp_val] at hfac_fun
  change (SpeakersOver.pullbackHomEquiv (LD.forget.map χ'.langHom).toFunctor Z.spk X.spk
      χ'.spkHom).1 ⋙
    Functor.PullbackCat.fstFunctor Y.spk.obj.hom.toFunctor (LD.forget.map F').toFunctor =
    hψ_fun.1 at hfac_fun
  apply Functor.PullbackCat.functor_ext
  · exact hfac_fun.trans (Functor.PullbackCat.lift_comp_fstFunctor hlift_comm).symm
  · have hw_eq :=
      (SpeakersOver.pullbackHomEquiv (LD.forget.map χ'.langHom).toFunctor Z.spk X.spk
        χ'.spkHom).2
    change (SpeakersOver.pullbackHomEquiv (LD.forget.map χ'.langHom).toFunctor Z.spk X.spk
        χ'.spkHom).1 ⋙
      Functor.PullbackCat.sndFunctor Y.spk.obj.hom.toFunctor (LD.forget.map F').toFunctor =
      Z.spk.obj.hom.toFunctor ⋙ (LD.forget.map χ'.langHom).toFunctor at hw_eq
    exact hw_eq.trans
      ((congrArg (fun g : Z.lang ⟶ L ↦
        Z.spk.obj.hom.toFunctor ⋙ (LD.forget.map g).toFunctor) hw').trans
        (Functor.PullbackCat.lift_comp_sndFunctor hlift_comm).symm)

lemma isDiscreteFibration_fiber_obj {LD : LinguisticDoctrine.{v, u}} {L : LD.Obj}
    (X : (proj LD).Fiber L) :
    (Over.mk (X.1.spk.obj.hom ≫
      eqToHom (congrArg LD.forget.obj (X.2 : X.1.lang = L)))).hom.toFunctor.IsDiscreteFibration
    := by
  rcases X with ⟨⟨LX, pX⟩, hX⟩
  change LX = L at hX
  subst LX
  have h : pX.obj.hom.toFunctor.IsDiscreteFibration := pX.property
  simpa using h

/-- Object part of `fiberToSpeakersOver LD L`. -/
@[reducible]
def fiberToSpeakersOverObj (LD : LinguisticDoctrine.{v, u}) (L : LD.Obj)
    (X : (proj LD).Fiber L) : SpeakersOver (LD.forget.obj L) :=
  ⟨Over.mk (X.1.spk.obj.hom ≫ eqToHom (congrArg LD.forget.obj (X.2 : X.1.lang = L))),
    isDiscreteFibration_fiber_obj X⟩

/-- Morphism part of `fiberToSpeakersOver LD L`. -/
def fiberToSpeakersOverMap {LD : LinguisticDoctrine.{v, u}} {L : LD.Obj}
    {X Y : (proj LD).Fiber L} (f : X ⟶ Y) :
    fiberToSpeakersOverObj LD L X ⟶ fiberToSpeakersOverObj LD L Y :=
  InducedCategory.homMk
    (Over.homMk
      (SpeakersOver.pullbackHomEquiv (LD.forget.map f.1.langHom).toFunctor
        X.1.spk Y.1.spk f.1.spkHom).1.toCatHom
      (Cat.Hom.ext (by
        have h2 :=
          (SpeakersOver.pullbackHomEquiv (LD.forget.map f.1.langHom).toFunctor
            X.1.spk Y.1.spk f.1.spkHom).2
        have hf_lang : f.1.langHom =
            eqToHom (X.2 : X.1.lang = L) ≫ 𝟙 L ≫ eqToHom (Y.2 : Y.1.lang = L).symm := by
          have := f.2
          have h := IsHomLift.fac' (proj LD) (𝟙 L) f.1
          simp only [proj_map] at h
          exact h
        rcases X with ⟨⟨LX, pX⟩, hX⟩
        rcases Y with ⟨⟨LY, pY⟩, hY⟩
        change LX = L at hX; change LY = L at hY
        subst LX; subst LY
        have hmap : (LD.forget.map f.1.langHom).toFunctor = 𝟭 (LD.forget.obj L) := by
          rw [hf_lang]
          simp only [Category.id_comp]
          rfl
        dsimp [fiberToSpeakersOverObj]
        rw [Functor.comp_id, Functor.comp_id]
        exact h2.trans (by rw [hmap]; rfl))))

/-- Forward functor `(proj LD).Fiber L ⥤ SpeakersOver (LD.forget.obj L)` identifying the fiber
over `L` with `SpeakersOver (LD.forget.obj L)`. -/
def fiberToSpeakersOver (LD : LinguisticDoctrine.{v, u}) (L : LD.Obj) :
    (proj LD).Fiber L ⥤ SpeakersOver (LD.forget.obj L) where
  obj := fiberToSpeakersOverObj LD L
  map := fiberToSpeakersOverMap
  map_id X := by
    rcases X with ⟨⟨LX, pX⟩, hX⟩
    change LX = L at hX; subst LX
    ext : 2
    apply Cat.Hom.ext
    simp only [fiberToSpeakersOverMap, InducedCategory.homMk_hom, Over.homMk_left]
    exact spkHom_id_val ⟨L, pX⟩
  map_comp {X Y Z} f g := by
    rcases X with ⟨⟨LX, pX⟩, hX⟩
    rcases Y with ⟨⟨LY, pY⟩, hY⟩
    rcases Z with ⟨⟨LZ, pZ⟩, hZ⟩
    change LX = L at hX; change LY = L at hY; change LZ = L at hZ
    subst LX; subst LY; subst LZ
    ext : 2
    apply Cat.Hom.ext
    simp only [fiberToSpeakersOverMap, InducedCategory.homMk_hom, Over.homMk_left]
    exact spkHom_comp_val f.1 g.1

/-- Construct the fiber object over `L : LD.Obj` determined by
`P : SpeakersOver (LD.forget.obj L)`. -/
@[reducible]
def speakersOverToFiberObj {LD : LinguisticDoctrine.{v, u}} (L : LD.Obj)
    (P : SpeakersOver (LD.forget.obj L)) : (proj LD).Fiber L :=
  ⟨⟨L, P⟩, rfl⟩

lemma isHomLift_mkFiberHom {LD : LinguisticDoctrine.{v, u}} {L : LD.Obj}
    {P Q : SpeakersOver (LD.forget.obj L)}
    (α : P ⟶ SpeakersOver.pullbackObj (LD.forget.map (𝟙 L)).toFunctor Q) :
    (proj LD).IsHomLift (𝟙 L) (⟨𝟙 L, α⟩ : (⟨L, P⟩ : ExtendedLanguages LD) ⟶ ⟨L, Q⟩) :=
  IsHomLift.map (p := proj LD) (⟨𝟙 L, α⟩ : (⟨L, P⟩ : ExtendedLanguages LD) ⟶ ⟨L, Q⟩)

/-- Construct a morphism in the fiber `(proj LD).Fiber L` from a pullback speaker morphism. -/
def mkFiberHom {LD : LinguisticDoctrine.{v, u}} {L : LD.Obj}
    {P Q : SpeakersOver (LD.forget.obj L)}
    (α : P ⟶ SpeakersOver.pullbackObj (LD.forget.map (𝟙 L)).toFunctor Q) :
    speakersOverToFiberObj L P ⟶ speakersOverToFiberObj L Q :=
  ⟨⟨𝟙 L, α⟩, isHomLift_mkFiberHom α⟩

/-- Inverse functor `SpeakersOver (LD.forget.obj L) ⥤ (proj LD).Fiber L`. -/
def speakersOverToFiber (LD : LinguisticDoctrine.{v, u}) (L : LD.Obj) :
    SpeakersOver (LD.forget.obj L) ⥤ (proj LD).Fiber L where
  obj P := speakersOverToFiberObj L P
  map {P Q} α :=
    mkFiberHom
      ((SpeakersOver.pullbackHomEquiv (LD.forget.map (𝟙 L)).toFunctor P Q).symm
        ⟨α.hom.left.toFunctor, by
          rw [LD.forget.map_id]
          exact (congrArg Cat.Hom.toFunctor (Over.w α.hom)).trans (Functor.comp_id _).symm⟩)
  map_id P := by
    apply Functor.Fiber.hom_ext
    refine hom_ext rfl ?_
    let X₀ : ExtendedLanguages LD := ⟨L, P⟩
    have hid := spkHom_id_val X₀
    dsimp only [X₀] at hid
    exact hid
  map_comp {P Q R} α β := by
    apply Functor.Fiber.hom_ext
    refine hom_ext (Category.id_comp (𝟙 L)).symm ?_
    let f₁ := mkFiberHom
      ((SpeakersOver.pullbackHomEquiv (LD.forget.map (𝟙 L)).toFunctor P Q).symm
        ⟨α.hom.left.toFunctor, by
          rw [LD.forget.map_id]
          exact (congrArg Cat.Hom.toFunctor (Over.w α.hom)).trans (Functor.comp_id _).symm⟩)
    let f₂ := mkFiberHom
      ((SpeakersOver.pullbackHomEquiv (LD.forget.map (𝟙 L)).toFunctor Q R).symm
        ⟨β.hom.left.toFunctor, by
          rw [LD.forget.map_id]
          exact (congrArg Cat.Hom.toFunctor (Over.w β.hom)).trans (Functor.comp_id _).symm⟩)
    change _ = (SpeakersOver.pullbackHomEquiv (LD.forget.map (f₁.1 ≫ f₂.1).langHom).toFunctor
      P R (f₁.1 ≫ f₂.1).spkHom).1
    rw [spkHom_comp_val]
    simp only [f₁, f₂, mkFiberHom]
    rfl

/-- Object equality for the unit of `fiberEquiv LD L`. -/
lemma fiberEquiv_unit_obj_eq (LD : LinguisticDoctrine.{v, u}) (L : LD.Obj)
    (X : (proj LD).Fiber L) :
    (𝟭 ((proj LD).Fiber L)).obj X =
      (fiberToSpeakersOver LD L ⋙ speakersOverToFiber LD L).obj X := by
  rcases X with ⟨⟨LX, pX⟩, hX⟩
  change LX = L at hX; subst LX
  apply Subtype.ext
  dsimp [fiberToSpeakersOver, fiberToSpeakersOverObj, speakersOverToFiber, speakersOverToFiberObj]
  congr 1

/-- Object equality for the counit of `fiberEquiv LD L`. -/
lemma fiberEquiv_counit_obj_eq (LD : LinguisticDoctrine.{v, u}) (L : LD.Obj)
    (P : SpeakersOver (LD.forget.obj L)) :
    (speakersOverToFiber LD L ⋙ fiberToSpeakersOver LD L).obj P =
      (𝟭 (SpeakersOver (LD.forget.obj L))).obj P := by
  rcases P with ⟨⟨_, _, _⟩, _⟩
  rfl

/-- Unit isomorphism component for `fiberEquiv LD L`. -/
def fiberEquivUnitApp (LD : LinguisticDoctrine.{v, u}) (L : LD.Obj)
    (X : (proj LD).Fiber L) :
    (𝟭 ((proj LD).Fiber L)).obj X ≅
      (fiberToSpeakersOver LD L ⋙ speakersOverToFiber LD L).obj X :=
  eqToIso (fiberEquiv_unit_obj_eq LD L X)

/-- Counit isomorphism component for `fiberEquiv LD L`. -/
def fiberEquivCounitApp (LD : LinguisticDoctrine.{v, u}) (L : LD.Obj)
    (P : SpeakersOver (LD.forget.obj L)) :
    (speakersOverToFiber LD L ⋙ fiberToSpeakersOver LD L).obj P ≅
      (𝟭 (SpeakersOver (LD.forget.obj L))).obj P :=
  eqToIso (fiberEquiv_counit_obj_eq LD L P)

/-- The fiber of `ExtendedLanguages.proj LD` over `L : LD.Obj` is canonically equivalent to
`SpeakersOver (LD.forget.obj L)`. -/
def fiberEquiv (LD : LinguisticDoctrine.{v, u}) (L : LD.Obj) :
    (proj LD).Fiber L ≌ SpeakersOver (LD.forget.obj L) where
  functor := fiberToSpeakersOver LD L
  inverse := speakersOverToFiber LD L
  unitIso := NatIso.ofComponents (fiberEquivUnitApp LD L)
    (fun {X Y} f ↦ by
      rcases X with ⟨⟨LX, pX⟩, hX⟩
      rcases Y with ⟨⟨LY, pY⟩, hY⟩
      change LX = L at hX; change LY = L at hY
      subst LX; subst LY
      apply Functor.Fiber.hom_ext
      have := f.2
      have hf_lang : f.1.langHom = 𝟙 L := by
        have h := IsHomLift.fac' (proj LD) (𝟙 L) f.1
        simp only [proj_map, Category.id_comp] at h
        exact h
      dsimp [fiberEquivUnitApp]
      have hXeq : (⟨⟨L, pX⟩, rfl⟩ : (proj LD).Fiber L) =
          (fiberToSpeakersOver LD L ⋙ speakersOverToFiber LD L).obj ⟨⟨L, pX⟩, rfl⟩ :=
        fiberEquiv_unit_obj_eq LD L ⟨⟨L, pX⟩, rfl⟩
      have hYeq : (⟨⟨L, pY⟩, rfl⟩ : (proj LD).Fiber L) =
          (fiberToSpeakersOver LD L ⋙ speakersOverToFiber LD L).obj ⟨⟨L, pY⟩, rfl⟩ :=
        fiberEquiv_unit_obj_eq LD L ⟨⟨L, pY⟩, rfl⟩
      generalize hXeq = eX, hYeq = eY
      cases eX
      cases eY
      dsimp [speakersOverToFiber, fiberToSpeakersOver, fiberToSpeakersOverObj,
        fiberToSpeakersOverMap, speakersOverToFiberObj, mkFiberHom]
      change f.1 ≫ 𝟙 _ =
        𝟙 _ ≫ ((fiberToSpeakersOver LD L ⋙ speakersOverToFiber LD L).map f).1
      rw [Category.comp_id, Category.id_comp]
      refine hom_ext hf_lang rfl)
  counitIso := NatIso.ofComponents (fiberEquivCounitApp LD L)
    (fun {P Q} α ↦ by
      dsimp [fiberEquivCounitApp]
      have hPeq := fiberEquiv_counit_obj_eq LD L P
      have hQeq := fiberEquiv_counit_obj_eq LD L Q
      generalize hPeq = eP, hQeq = eQ
      cases eP
      cases eQ
      ext : 2
      apply Cat.Hom.ext
      dsimp [fiberToSpeakersOver, fiberToSpeakersOverMap, speakersOverToFiber,
        speakersOverToFiberObj, mkFiberHom]
      rfl)
  functor_unitIso_comp X := by
    rcases X with ⟨⟨LX, pX⟩, hX⟩
    change LX = L at hX; subst LX
    dsimp [fiberEquivUnitApp, fiberEquivCounitApp]
    have hXeq : (⟨⟨L, pX⟩, rfl⟩ : (proj LD).Fiber L) =
        (fiberToSpeakersOver LD L ⋙ speakersOverToFiber LD L).obj ⟨⟨L, pX⟩, rfl⟩ :=
      fiberEquiv_unit_obj_eq LD L ⟨⟨L, pX⟩, rfl⟩
    have hFXeq := fiberEquiv_counit_obj_eq LD L ((fiberToSpeakersOver LD L).obj ⟨⟨L, pX⟩, rfl⟩)
    generalize hXeq = eX, hFXeq = eFX
    cases eX
    cases eFX
    rfl

end ExtendedLanguages

end ExtendedLanguages

/-! ### 3. The Category `\Spk^\to` (`SpkArrow LD`, `foundations.tex:75`) -/

section SpkArrow

/-- Predicate singling out discrete fibrations inside the comma category
`Comma (𝟭 Cat.{v, u}) LD.forget` (`(Cat / U)`, `sections/foundations.tex:76–80`). -/
abbrev isSpkArrow (LD : LinguisticDoctrine.{v, u}) :
    ObjectProperty (Comma (𝟭 Cat.{v, u}) LD.forget) :=
  fun X ↦ IsFibrationalSpeaker X.hom.toFunctor

/-- The formal environment category `SpkArrow LD` (`\Spk^\to`, `sections/foundations.tex:75–91`),
defined as the full subcategory of the comma category `Comma (𝟭 Cat.{v, u}) LD.forget` spanned
by discrete fibrations `p : E ⥤ LD.forget.obj L`. -/
abbrev SpkArrow (LD : LinguisticDoctrine.{v, u}) : Type (max (u + 1) (v + 1)) :=
  (isSpkArrow LD).FullSubcategory

namespace SpkArrow

/-- Bundle a fibrational speaker `p : E ⥤ LD.forget.obj L` (`E : Type u`, `L : LD.Obj`) as an
object of `SpkArrow LD`. -/
@[expose, simps!]
def mk {LD : LinguisticDoctrine.{v, u}} {E : Type u} [Category.{v} E] {L : LD.Obj}
    (p : Speaker E (LD.forget.obj L)) [hp : p.IsDiscreteFibration] : SpkArrow LD :=
  ⟨Comma.mk (Cat.of E) L p.toCatHom, hp⟩

/-- Every object of `SpkArrow LD` has a discrete-fibration projection. -/
instance instIsDiscreteFibration {LD : LinguisticDoctrine.{v, u}} (X : SpkArrow LD) :
    IsFibrationalSpeaker X.obj.hom.toFunctor :=
  X.property

/-- View an object `X : SpkArrow LD` as a discrete fibration over `LD.forget.obj X.obj.right`. -/
def spkOf {LD : LinguisticDoctrine.{v, u}} (X : SpkArrow LD) :
    SpeakersOver (LD.forget.obj X.obj.right) :=
  ⟨Over.mk X.obj.hom, X.property⟩

/-- Projection `SpkArrow LD ⥤ Cat.{v, u}` onto the meaning category
(`sections/foundations.tex:77`). -/
@[expose, simps!]
def projMeaning (LD : LinguisticDoctrine.{v, u}) : SpkArrow LD ⥤ Cat.{v, u} :=
  (isSpkArrow LD).ι ⋙ Comma.fst (𝟭 Cat.{v, u}) LD.forget

/-- Projection `SpkArrow LD ⥤ LD.Obj` onto the base language (`sections/foundations.tex:77`). -/
@[expose, simps!]
def projLanguage (LD : LinguisticDoctrine.{v, u}) : SpkArrow LD ⥤ LD.Obj :=
  (isSpkArrow LD).ι ⋙ Comma.snd (𝟭 Cat.{v, u}) LD.forget

end SpkArrow

/-- View an object `X : ExtendedLanguages LD` as an object of `SpkArrow LD`. -/
def ExtendedLanguages.toSpkArrowObj {LD : LinguisticDoctrine.{v, u}} (X : ExtendedLanguages LD) :
    SpkArrow LD :=
  ⟨Comma.mk X.spk.obj.left X.lang X.spk.obj.hom, X.spk.property⟩

/-- Canonical functor `ExtendedLanguages LD ⥤ SpkArrow LD` unpacking pullback morphisms into
commutative squares in `(Cat / U)`. -/
noncomputable def extendedLanguagesToSpkArrow (LD : LinguisticDoctrine.{v, u}) :
    ExtendedLanguages LD ⥤ SpkArrow LD where
  obj X := X.toSpkArrowObj
  map {X Y} f :=
    let h := SpeakersOver.pullbackHomEquiv (LD.forget.map f.langHom).toFunctor X.spk Y.spk
      f.spkHom
    InducedCategory.homMk
      { left := h.1.toCatHom
        right := f.langHom
        w := Cat.Hom.ext (by dsimp [ExtendedLanguages.toSpkArrowObj]; exact h.2) }
  map_id X := by
    ext : 2
    · apply Cat.Hom.ext
      change (SpeakersOver.pullbackHomEquiv (LD.forget.map (𝟙 X.lang)).toFunctor X.spk X.spk
        (𝟙 X : X ⟶ X).spkHom).1.toCatHom.toFunctor =
        (InducedCategory.Hom.hom (𝟙 X.toSpkArrowObj)).left.toFunctor
      simp only [ExtendedLanguages.instCategory_id_spkHom,
        SpeakersOver.pullbackHomEquiv_symm_apply_val]
      rfl
    · rfl
  map_comp {X Y Z} f g := by
    ext : 2
    · apply Cat.Hom.ext
      change (SpeakersOver.pullbackHomEquiv (LD.forget.map (f.langHom ≫ g.langHom)).toFunctor
        X.spk Z.spk (f ≫ g).spkHom).1.toCatHom.toFunctor =
        (InducedCategory.Hom.hom
          ((InducedCategory.homMk
              ({ left := _, right := f.langHom, w := _ } : CommaMorphism _ _) :
                X.toSpkArrowObj ⟶ Y.toSpkArrowObj) ≫
            (InducedCategory.homMk
              ({ left := _, right := g.langHom, w := _ } : CommaMorphism _ _) :
                Y.toSpkArrowObj ⟶ Z.toSpkArrowObj))).left.toFunctor
      simp only [ExtendedLanguages.instCategory_comp_spkHom,
        SpeakersOver.pullbackHomEquiv_symm_apply_val]
      rfl
    · rfl

/-- Canonical inverse functor `SpkArrow LD ⥤ ExtendedLanguages LD`. -/
noncomputable def spkArrowToExtendedLanguages (LD : LinguisticDoctrine.{v, u}) :
    SpkArrow LD ⥤ ExtendedLanguages LD where
  obj X := { lang := X.obj.right, spk := X.spkOf }
  map {X Y} f :=
    { langHom := f.hom.right
      spkHom :=
        (SpeakersOver.pullbackHomEquiv (LD.forget.map f.hom.right).toFunctor
          X.spkOf Y.spkOf).symm
          ⟨f.hom.left.toFunctor, by
            dsimp [SpkArrow.spkOf]
            exact Cat.Hom.ext_iff.mp f.hom.w⟩ }
  map_id X := by
    refine ExtendedLanguages.hom_ext rfl ?_
    change (SpeakersOver.pullbackHomEquiv
      (LD.forget.map (InducedCategory.Hom.hom (𝟙 X)).right).toFunctor X.spkOf X.spkOf _).1 =
      (SpeakersOver.pullbackHomEquiv (LD.forget.map (𝟙 X.obj.right)).toFunctor
        X.spkOf X.spkOf
        (ExtendedLanguages.Hom.spkHom
          (𝟙 ({ lang := X.obj.right, spk := X.spkOf } : ExtendedLanguages LD)))).1
    simp only [ExtendedLanguages.instCategory_id_spkHom,
      SpeakersOver.pullbackHomEquiv_symm_apply_val]
    rfl
  map_comp {X Y Z} f g := by
    refine ExtendedLanguages.hom_ext rfl ?_
    change (SpeakersOver.pullbackHomEquiv (LD.forget.map (f ≫ g).hom.right).toFunctor
      X.spkOf Z.spkOf _).1 =
      (SpeakersOver.pullbackHomEquiv (LD.forget.map (f.hom.right ≫ g.hom.right)).toFunctor
        X.spkOf Z.spkOf _).1
    simp only [ExtendedLanguages.instCategory_comp_spkHom,
      SpeakersOver.pullbackHomEquiv_symm_apply_val]
    rfl

/-- Unit isomorphism component for `extendedLanguagesEquivSpkArrow LD`. -/
noncomputable def extendedLanguagesEquivSpkArrowUnitApp (LD : LinguisticDoctrine.{v, u})
    (X : ExtendedLanguages LD) :
    (𝟭 (ExtendedLanguages LD)).obj X ≅
      (extendedLanguagesToSpkArrow LD ⋙ spkArrowToExtendedLanguages LD).obj X :=
  eqToIso rfl

/-- Counit isomorphism component for `extendedLanguagesEquivSpkArrow LD`. -/
noncomputable def extendedLanguagesEquivSpkArrowCounitApp (LD : LinguisticDoctrine.{v, u})
    (X : SpkArrow LD) :
    (spkArrowToExtendedLanguages LD ⋙ extendedLanguagesToSpkArrow LD).obj X ≅
      (𝟭 (SpkArrow LD)).obj X :=
  eqToIso rfl

/-- **Equivalence Between `ExtendedLanguages LD` and `SpkArrow LD`
(`sections/foundations.tex:47–91`).** By the universal property of categorical pullbacks
(`SpeakersOver.pullbackHomEquiv`), the Grothendieck construction `ExtendedLanguages LD` of the
contravariant pullback pseudofunctor `L ↦ SpeakersOver (LD.forget.obj L)` is canonically
equivalent (and isomorphic on objects) to the comma subcategory `SpkArrow LD` (`\Spk^\to`),
strictly over `LD.Obj`. -/
noncomputable def extendedLanguagesEquivSpkArrow (LD : LinguisticDoctrine.{v, u}) :
    ExtendedLanguages LD ≌ SpkArrow LD where
  functor := extendedLanguagesToSpkArrow LD
  inverse := spkArrowToExtendedLanguages LD
  unitIso := NatIso.ofComponents (extendedLanguagesEquivSpkArrowUnitApp LD)
    (fun {X Y} f ↦ by
      refine ExtendedLanguages.hom_ext rfl ?_
      dsimp [extendedLanguagesToSpkArrow, spkArrowToExtendedLanguages,
        ExtendedLanguages.toSpkArrowObj, SpkArrow.spkOf]
      rfl)
  counitIso := NatIso.ofComponents (extendedLanguagesEquivSpkArrowCounitApp LD)
    (fun {X Y} f ↦ by
      ext : 2
      · apply Cat.Hom.ext
        dsimp [extendedLanguagesToSpkArrow, spkArrowToExtendedLanguages,
          ExtendedLanguages.toSpkArrowObj, SpkArrow.spkOf]
        rfl
      · rfl)
  functor_unitIso_comp X := by
    ext : 2
    · apply Cat.Hom.ext
      rfl
    · rfl

/-- `extendedLanguagesEquivSpkArrow LD` commutes strictly with the base projections onto
`LD.Obj`. -/
@[simp, grind =]
theorem extendedLanguagesEquivSpkArrow_functor_comp_projLanguage
    (LD : LinguisticDoctrine.{v, u}) :
    (extendedLanguagesEquivSpkArrow LD).functor ⋙ SpkArrow.projLanguage LD =
      ExtendedLanguages.proj LD :=
  show (extendedLanguagesToSpkArrow LD ⋙ SpkArrow.projLanguage LD) = ExtendedLanguages.proj LD from
    CategoryTheory.Functor.ext
      (fun _ ↦ by dsimp [extendedLanguagesEquivSpkArrow]; rfl)
      (fun _ _ _ ↦ by
        dsimp [extendedLanguagesEquivSpkArrow]
        simp only [SpkArrow.projLanguage_map]
        rfl)

end SpkArrow

end Papers.arxiv_2201_01136
