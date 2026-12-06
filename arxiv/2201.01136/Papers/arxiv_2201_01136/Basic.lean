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

public import Mathlib.CategoryTheory.FiberedCategory.BasedCategory
public import PaperLib.CategoryTheory.FiberedCategory.ComprehensiveFactorization
public import PaperLib.CategoryTheory.FiberedCategory.DiscreteFibration
public import PaperLib.CategoryTheory.FiberedCategory.Opfibration
public import PaperLib.CategoryTheory.FiberedCategory.PresheafEquivalence
import TauCeti.CategoryTheory.FiberedCategory.Fiber

/-!
# Speakers, Fibrational Semantics, and Categorical Paraphernalia

Core definitions and theorems of fibrational linguistics (`arXiv:2201.01136v2`, Sections 2–3 and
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
  characterization of Grothendieck fibrations, the 2-category `FibrationOver C` of fibrations,
  cartesian functors, and vertical 2-cells over `C`, comma projections as fibrations/opfibrations,
  and Street–Walters comprehensive factorizations.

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
- `Papers.arxiv_2201_01136.FibrationOver`, `Papers.arxiv_2201_01136.FibrationOver.Hom`,
  `Papers.arxiv_2201_01136.FibrationOver.Hom₂`,
  `Papers.arxiv_2201_01136.FibrationOver.instBicategory`,
  `Papers.arxiv_2201_01136.fibration_chevalley_criterion`,
  `Papers.arxiv_2201_01136.comma_projections_fibered_and_opfibered`,
  `Papers.arxiv_2201_01136.comprehensive_opfibration_factorization`,
  `Papers.arxiv_2201_01136.comprehensive_fibration_factorization`: Appendix A paraphernalia.

## Source correspondence

- Definition 1 (`sections/whatLanguage.tex`): `Speaker`.
- Definition 2 (`sections/fibrations.tex`), Definition 10 (`sections/parapher.tex`):
  `IsFibrationalSpeaker`.
- Notation 1 (`sections/fibrations.tex`): `Speaker.meaningFibre`,
  `Speaker.meaningFibreEquiv`, `Speaker.reindex`, `Speaker.reindex_id`, `Speaker.reindex_comp`.
- Theorem 3.1, Definition 3 (`sections/fibrations.tex`):
  `Speaker.compositionalize`, `Speaker.compositionalizeProj`,
  `Speaker.compositionalize_comp_proj`, `speaker_comprehensive_factorization`.
- Definition 8 (`sections/parapher.tex`): `fibration_chevalley_criterion` (see
  `README.md#formalization-notes` for comma orientation and base-target alignment).
- Definition 9 (`sections/parapher.tex`): `FibrationOver`, `FibrationOver.Hom`,
  `FibrationOver.Hom₂`, `FibrationOver.instBicategory`, `FibrationOver.instStrictBicategory`,
  `FibrationOver.instCategoryFibrationOver`, `FibrationOver.forget`.
- Definition 11, Proposition 1 (`sections/parapher.tex`): `contravariantElements`,
  `contravariantElementsProj`, `grothendieck_embedding_fully_faithful`,
  `grothendieck_embedding_essImage_iff` (specialized to `Type`-valued presheaves; see
  `README.md#formalization-notes`).
- Construction 1 (`sections/parapher.tex`):
  `comprehensive_opfibration_factorization`, `comprehensive_fibration_factorization`.
- Lemma 1 (`sections/parapher.tex`): `comma_projections_fibered_and_opfibered`.

## Formalization Notes

See `README.md#formalization-notes` for the Appendix A Definition 8
(`fibration_chevalley_criterion`) and Definition 11 (`contravariantElements`) adjustments.
-/

public section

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
@[expose]
def Speaker.meaningFibreEquiv {E : Type u₁} [Category.{v₁} E] {L : Type u₂} [Category.{v₂} L]
    (p : Speaker E L) [p.IsDiscreteFibration] (c : L) :
    p.meaningFibre c ≃ p.fiberPresheaf.obj (Opposite.op c) :=
  p.fiberEquivFiberPresheafObj c

lemma Speaker.meaningFibreEquiv_def {E : Type u₁} [Category.{v₁} E] {L : Type u₂} [Category.{v₂} L]
    (p : Speaker E L) [p.IsDiscreteFibration] (c : L) :
    Speaker.meaningFibreEquiv p c = p.fiberEquivFiberPresheafObj c := rfl

/-- The contravariant *reindexing function* `f^* : E_{c'} → E_c` induced
by a grammatical morphism `f : c ⟶ c'` in `L` for a fibrational speaker `p : E ⥤ L`. -/
@[expose]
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
@[expose, implicit_reducible]
def Speaker.compositionalize (p : Speaker D L) : D ⥤ p.comprehensiveFibPresheaf.CoElements :=
  p.toComprehensiveFib

lemma Speaker.compositionalize_def (p : Speaker D L) :
    Speaker.compositionalize p = p.toComprehensiveFib := rfl

/-- The *compositionalized speaker* `p♯ : E^p ⥤ L`
projecting compositionalized concepts to their linguistic expressions. -/
@[expose, implicit_reducible]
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
strictly base-target aligned natural isomorphism. See `README.md#formalization-notes` for the
comma-orientation and base-target-alignment adjustments relative to `sections/parapher.tex`
Definition 8. -/
theorem fibration_chevalley_criterion {E : Type u₁} [Category.{v₁} E]
    {C : Type u₂} [Category.{v₂} C] (p : E ⥤ C) :
    p.IsFibered ↔
      ∃ (r : Comma (𝟭 C) p ⥤ Arrow E) (adj : Arrow.toCommaRight p ⊣ r),
        IsIso adj.counit ∧ Comma.IsBaseTargetAligned adj.counit :=
  p.isFibered_iff_adjunction_toCommaRight

/-- The *(2-)category of fibrations* `Fib / C` over a base category `C` (`sections/parapher.tex`,
Definition 9 `cat_of_fibs`), whose objects `(cf1)` are Grothendieck fibrations `p : E ⥤ C`,
whose 1-morphisms `(cf2)` are cartesian functors commuting strictly with the base projections, and
whose 2-cells `(cf3)` are natural transformations with `q`-vertical components (`q * α = 1_p`). -/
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
satisfying `h ⋙ q = p` (`sections/parapher.tex`, Definition 9 `(cf2)`). -/
@[ext]
structure Hom (X Y : FibrationOver C) where
  /-- Underlying functor between total categories. -/
  functor : X.total ⥤ Y.total
  /-- Strict commutation `functor ⋙ Y.proj = X.proj` over the base category `C`. -/
  comm : functor ⋙ Y.proj = X.proj := by cat_disch
  /-- Preservation of cartesian arrows (`sections/parapher.tex`, Definition 9 `(cf2)`). -/
  cartesian : Functor.IsCartesianFunctor X.proj Y.proj functor

/-- View an object `X : FibrationOver C` as a `BasedCategory.{v, u} C`. -/
@[expose, simps]
def toBasedCategory (X : FibrationOver C) : BasedCategory.{v, u} C where
  obj := X.total
  category := X.instCategory
  p := X.proj

/-- View a 1-morphism `f : Hom X Y` in `FibrationOver C` as a `BasedFunctor`. -/
@[expose, simps]
def Hom.toBasedFunctor {X Y : FibrationOver C} (f : Hom X Y) :
    X.toBasedCategory ⥤ᵇ Y.toBasedCategory where
  toFunctor := f.functor
  w := f.comm

/-- 2-cells in `FibrationOver C` (`sections/parapher.tex`, Definition 9 `(cf3)`): natural
transformations `α : h.functor ⟶ h'.functor` having `q`-vertical components (`q * α = 1_p`). -/
@[ext]
structure Hom₂ {X Y : FibrationOver C} (f g : Hom X Y) where
  /-- Underlying natural transformation between total-category functors. -/
  toNatTrans : f.functor ⟶ g.functor
  /-- Verticality of components over `C`: each `toNatTrans.app a` lifts `𝟙 (X.proj.obj a)` along
  `Y.proj` (equivalently `Y.proj * toNatTrans = 𝟙 X.proj`). -/
  vertical : ∀ a : X.total, Functor.IsHomLift Y.proj (𝟙 (X.proj.obj a)) (toNatTrans.app a) := by
    cat_disch

/-- Every component of a 2-cell `α : Hom₂ f g` lifts `𝟙 (X.proj.obj a)` along `Y.proj`. -/
instance Hom₂.instIsHomLiftApp {X Y : FibrationOver C} {f g : Hom X Y} (α : Hom₂ f g)
    (a : X.total) : Functor.IsHomLift Y.proj (𝟙 (X.proj.obj a)) (α.toNatTrans.app a) :=
  α.vertical a

/-- Componentwise `Y.proj`-verticality is equivalent to the global whiskering equation
`q * α = 1_p` (`eqToHom f.comm.symm ≫ Functor.whiskerRight α Y.proj ≫ eqToHom g.comm = 𝟙 X.proj`).
-/
theorem vertical_iff_whiskerRight {X Y : FibrationOver C} {f g : Hom X Y}
    (α : f.functor ⟶ g.functor) :
    (∀ a : X.total, Functor.IsHomLift Y.proj (𝟙 (X.proj.obj a)) (α.app a)) ↔
      eqToHom f.comm.symm ≫ Functor.whiskerRight α Y.proj ≫ eqToHom g.comm = 𝟙 X.proj := by
  constructor
  · intro h
    ext a
    have ha := h a
    have hfac := IsHomLift.fac' Y.proj (𝟙 (X.proj.obj a)) (α.app a)
    simp only [NatTrans.comp_app, eqToHom_app, Functor.whiskerRight_app, NatTrans.id_app]
    rw [hfac]
    simp
  · intro h a
    have ha := congrArg (fun η : X.proj ⟶ X.proj ↦ η.app a) h
    simp only [NatTrans.comp_app, eqToHom_app, Functor.whiskerRight_app, NatTrans.id_app] at ha
    refine IsHomLift.of_fac' Y.proj (𝟙 (X.proj.obj a)) (α.app a)
      (Functor.congr_obj f.comm a) (Functor.congr_obj g.comm a) ?_
    have hcomp := congrArg
      (fun m ↦ eqToHom (Functor.congr_obj f.comm a) ≫ m ≫ eqToHom (Functor.congr_obj g.comm a).symm)
      ha
    simpa using hcomp

/-- Global whiskering equation `q * α = 1_p` for any 2-cell `α : Hom₂ f g` in `FibrationOver C`.
-/
theorem Hom₂.whiskerRight_eq {X Y : FibrationOver C} {f g : Hom X Y} (α : Hom₂ f g) :
    eqToHom f.comm.symm ≫ Functor.whiskerRight α.toNatTrans Y.proj ≫ eqToHom g.comm = 𝟙 X.proj :=
  (vertical_iff_whiskerRight α.toNatTrans).mp α.vertical

/-- View a 2-cell `α : Hom₂ f g` as a `BasedNatTrans` between the underlying `BasedFunctor`s. -/
@[expose, simps]
def Hom₂.toBasedNatTrans {X Y : FibrationOver C} {f g : Hom X Y} (α : Hom₂ f g) :
    f.toBasedFunctor ⟶ g.toBasedFunctor where
  toNatTrans := α.toNatTrans
  isHomLift' := α.vertical

/-- Construct a 2-cell `Hom₂ f g` from a `BasedNatTrans`. -/
@[expose, simps]
def Hom₂.ofBasedNatTrans {X Y : FibrationOver C} {f g : Hom X Y}
    (α : f.toBasedFunctor ⟶ g.toBasedFunctor) : Hom₂ f g where
  toNatTrans := α.toNatTrans
  vertical := α.isHomLift'

/-- Category structure on 1-morphisms `Hom X Y` whose morphisms are `q`-vertical 2-cells `Hom₂`.
-/
@[simps]
instance instCategoryHom (X Y : FibrationOver C) : Category (Hom X Y) where
  Hom := Hom₂
  id f :=
    { toNatTrans := 𝟙 f.functor
      vertical a :=
        IsHomLift.of_fac Y.proj _ _ (Functor.congr_obj f.comm a)
          (Functor.congr_obj f.comm a) (by simp) }
  comp α β :=
    { toNatTrans := α.toNatTrans ≫ β.toNatTrans
      vertical a := by
        rw [NatTrans.comp_app]
        have := α.vertical a
        have := β.vertical a
        infer_instance }
  id_comp α := Hom₂.ext (Category.id_comp α.toNatTrans)
  comp_id α := Hom₂.ext (Category.comp_id α.toNatTrans)
  assoc α β γ := Hom₂.ext (Category.assoc α.toNatTrans β.toNatTrans γ.toNatTrans)

/-- Extensionality for 2-cells in `FibrationOver C`. -/
@[ext]
lemma hom₂_ext {X Y : FibrationOver C} {f g : Hom X Y} {α β : Hom₂ f g}
    (h : α.toNatTrans = β.toNatTrans) : α = β :=
  Hom₂.ext h

/-- Category structure on `FibrationOver C`. -/
@[simps! id_functor comp_functor]
instance instCategoryFibrationOver : Category (FibrationOver C) where
  Hom := Hom
  id X := ⟨𝟭 X.total, Functor.id_comp X.proj, Functor.IsCartesianFunctor.id X.proj⟩
  comp f g := ⟨f.functor ⋙ g.functor,
    by rw [Functor.assoc, g.comm, f.comm], f.cartesian.comp g.cartesian⟩

/-- Extensionality for 1-morphisms in `FibrationOver C`. -/
@[ext]
lemma hom_ext {X Y : FibrationOver C} {f g : X ⟶ Y} (h : f.functor = g.functor) : f = g :=
  Hom.ext h

/-- Strict bicategory structure on `FibrationOver C` (`sections/parapher.tex`,
Definition 9 `cat_of_fibs`, clauses `(cf1)`–`(cf3)`). -/
instance instBicategory : Bicategory (FibrationOver C) where
  Hom := Hom
  id X := ⟨𝟭 X.total, Functor.id_comp X.proj, Functor.IsCartesianFunctor.id X.proj⟩
  comp f g := ⟨f.functor ⋙ g.functor,
    by rw [Functor.assoc, g.comm, f.comm], f.cartesian.comp g.cartesian⟩
  homCategory := instCategoryHom
  whiskerLeft {_ _ _} f {_ _} α :=
    { toNatTrans := Functor.whiskerLeft f.functor α.toNatTrans
      vertical a := by
        have h := α.vertical (f.functor.obj a)
        rw [← Functor.comp_obj, f.comm] at h
        exact h }
  whiskerRight {X Y Z} {f g} α h :=
    { toNatTrans := Functor.whiskerRight α.toNatTrans h.functor
      vertical a := by
        have := α.vertical a
        have hcomm_f : (f.functor ⋙ h.functor ⋙ Z.proj).obj a = X.proj.obj a := by
          rw [h.comm, f.comm]
        have hcomm_g : (g.functor ⋙ h.functor ⋙ Z.proj).obj a = X.proj.obj a := by
          rw [h.comm, g.comm]
        refine IsHomLift.of_fac' Z.proj (𝟙 (X.proj.obj a)) (h.functor.map (α.toNatTrans.app a))
          hcomm_f hcomm_g ?_
        have hmap := Functor.congr_hom h.comm (α.toNatTrans.app a)
        simp only [Functor.comp_map] at hmap
        rw [hmap, IsHomLift.fac' Y.proj (𝟙 (X.proj.obj a)) (α.toNatTrans.app a)]
        simp }
  associator _ _ _ := Iso.refl _
  leftUnitor f := Iso.refl f
  rightUnitor f := Iso.refl f
  whiskerLeft_id _ _ := by apply Hom₂.ext; ext; simp
  whiskerLeft_comp _ _ _ _ _ := by intros; apply Hom₂.ext; ext; simp
  id_whiskerLeft _ := by apply Hom₂.ext; ext; simp
  comp_whiskerLeft _ _ _ := by intros; apply Hom₂.ext; ext; simp
  id_whiskerRight _ _ := by apply Hom₂.ext; ext; simp
  comp_whiskerRight _ _ _ := by apply Hom₂.ext; ext; simp
  whiskerRight_id _ := by apply Hom₂.ext; ext; simp
  whiskerRight_comp _ _ _ := by apply Hom₂.ext; ext; simp
  whisker_assoc _ _ _ := by intros; apply Hom₂.ext; ext; simp
  whisker_exchange _ _ := by apply Hom₂.ext; ext; simp [NatTrans.naturality]
  pentagon _ _ _ _ := by apply Hom₂.ext; ext; simp
  triangle _ _ := by apply Hom₂.ext; ext; simp

/-- `FibrationOver C` is a strict 2-category (`Bicategory.Strict`). -/
instance instStrictBicategory : Bicategory.Strict (FibrationOver C) where
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl
  leftUnitor_eqToIso _ := by apply Iso.ext; apply Hom₂.ext; rfl
  rightUnitor_eqToIso _ := by apply Iso.ext; apply Hom₂.ext; rfl
  associator_eqToIso _ _ _ := by apply Iso.ext; apply Hom₂.ext; rfl

variable (C) in
/-- Forgetful functor `FibrationOver C ⥤ Over (Cat.of C)` forgetting the cartesian condition. -/
@[expose, simps]
def forget : FibrationOver C ⥤ Over (Cat.of C) where
  obj X := Over.mk X.proj.toCatHom
  map f := Over.homMk f.functor.toCatHom (Cat.Hom.ext f.comm)

/-- `FibrationOver.forget C` is faithful. -/
instance instFaithfulForget : (forget C).Faithful where
  map_injective h := hom_ext (congrArg Cat.Hom.toFunctor (congrArg CommaMorphism.left h))

variable (C) in
/-- Forgetful functor `FibrationOver C ⥤ BasedCategory.{v, u} C` forgetting the fibration and
cartesian conditions. -/
@[expose, simps]
def forgetToBased : FibrationOver C ⥤ BasedCategory.{v, u} C where
  obj := toBasedCategory
  map f := f.toBasedFunctor

/-- `FibrationOver.forgetToBased C` is faithful. -/
instance instFaithfulForgetToBased : (forgetToBased C).Faithful where
  map_injective h := hom_ext (congrArg BasedFunctor.toFunctor h)

end FibrationOver

/-- Contravariant category of elements `∫_C W` of a presheaf `W : Cᵒᵖ ⥤ Type w`
(see `README.md#formalization-notes` for the specialization of `sections/parapher.tex`
Definition 11 to `Type`-valued presheaves). -/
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
