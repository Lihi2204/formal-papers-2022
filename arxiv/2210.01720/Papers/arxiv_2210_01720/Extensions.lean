module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruben Van Belle, "A categorical proof of
   the Carath\'eodory extension theorem", arXiv:2210.01720, https://arxiv.org/abs/2210.01720.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.CategoryTheory.Adjunction.Basic
public import Papers.arxiv_2210_01720.Transformations
import Mathlib.Order.GaloisConnection.Basic

/-!
# Extensions of Transformations and Extension Formulas

Formalizes Section 3 (existence, properness, objectwiseness, adjoint lifting, and strict
extensions of `S`-transformations along a strict transformation `ι : F → H`) and Section 5
(objectwise left Kan extension formulas for general and colax `S`-transformations) of
`arXiv:2210.01720` under standard Lean axioms.

## Main declarations
- `galoisConnection_iff_isLeftExtension`, `galoisConnection_iff_isRightExtension`,
  `exists_leftAdjoint_iff_forall_exists_isLeftExtension`,
  `exists_rightAdjoint_iff_forall_exists_isRightExtension`: Galois connections and extensions.
- `IsObjectwiseLeftExtension`, `IsObjectwiseRightExtension`,
  `IsObjectwiseLeftExtension.comp_eq_of_full`, `IsObjectwiseRightExtension.comp_eq_of_full`:
  objectwise extension predicates and properness when every `ι_A` is full.
- `sigmaRan`, `sigmaLan`, `sigmaLanOfNonemptyInf`, `laxRan`, `colaxLan`, `colaxLanOfNonemptyInf`:
  right and left extensions of general, lax, and colax `S`-transformations.
- `forget_laxRan_le_sigmaRan_forget`, `restrict_rightAdjointLax_le`,
  `laxLanOfRightAdjointComm`, `isProperRightExtension_laxRan_of_rightAdjointComm`,
  `leftAdjointColax_restrict_le`, `colaxRanOfLeftAdjointComm`,
  `isProperLeftExtension_colaxLan_of_leftAdjointComm`: inheritance between general and (co)lax
  extensions.
- `closureAlgRightAdjoint`, `interiorCoalgLeftAdjoint`, `LaxMonadAlgebra`, `laxMonadAlgebraRan`,
  `ColaxComonadCoalgebra`, `colaxComonadCoalgebraLan`, `strictRan`, `strictLan`: adjoint lifting
  to (co)algebras and strict transformations.
- `isProperLeftExtension_iff_isProperRightExtension`,
  `strict_proper_leftExtension_iff_proper_rightExtension`: equivalence of properness for left and
  right extensions.
- `HasCommutingLeftAdjointsOn`, `pointwiseLanSigma`, `IsKappaDirectedCategory`,
  `isKappaDirectedCategory_costructuredArrow_ofPoset_iff`, `pointwiseLanColax`: objectwise left
  extension formulas for general and colax `S`-transformations.

## Source correspondence
- Ruben Van Belle, *"A categorical proof of the Carathéodory extension theorem"*,
  `arXiv:2210.01720`, Section 3 (`\label{3}`: Lemmas 3.1, 3.2; Propositions 3.3, 3.4, 3.6, 3.7,
  3.9; Remark 3.5; Corollary 3.8) and Section 5 (`\label{5}`: Theorems 5.1, 5.2).
-/

public section

namespace Papers.arxiv_2210_01720

open CategoryTheory Bicategory
open scoped CompleteFibers

attribute [local instance] StrictPosetFunctor.instPartialOrder
universe w v u v₁ u₁ u₂ u' v'

section GeneralExtensionAPI

variable {α β : Type*} [PartialOrder α] [PartialOrder β]

/-- `L ⊣ r` iff `L x` is the left extension of `x` along `r` for every `x : α`. -/
theorem galoisConnection_iff_isLeftExtension (L : α → β) (r : β →o α) :
    GaloisConnection L r ↔ ∀ x : α, IsLeftExtension r x (L x) :=
  ⟨fun hgc x ↦ isLeftExtension_iff.mpr ⟨hgc.le_u_l x, fun y hy ↦ (hgc x y).mpr hy⟩,
   fun h x y ↦ let hx := isLeftExtension_iff.mp (h x);
     ⟨fun hle ↦ hx.1.trans (r.monotone hle), fun hle ↦ hx.2 y hle⟩⟩

/-- `r ⊣ R` iff `R x` is the right extension of `x` along `r` for every `x : α`. -/
theorem galoisConnection_iff_isRightExtension (r : β →o α) (R : α → β) :
    GaloisConnection r R ↔ ∀ x : α, IsRightExtension r x (R x) :=
  ⟨fun hgc x ↦ isRightExtension_iff.mpr ⟨hgc.l_u_le x, fun y hy ↦ (hgc y x).mp hy⟩,
   fun h y x ↦ let hx := isRightExtension_iff.mp (h x);
     ⟨fun hle ↦ hx.2 y hle, fun hle ↦ (r.monotone hle).trans hx.1⟩⟩

lemma isLeftExtension_of_gc {L : α → β} {r : β →o α} (hgc : GaloisConnection L r) (x : α) :
    IsLeftExtension r x (L x) := (galoisConnection_iff_isLeftExtension L r).mp hgc x
lemma isRightExtension_of_gc {r : β →o α} {R : α → β} (hgc : GaloisConnection r R) (x : α) :
    IsRightExtension r x (R x) := (galoisConnection_iff_isRightExtension r R).mp hgc x
lemma leftExtension_eq_of_gc {L : α → β} {r : β →o α} (hgc : GaloisConnection L r)
    {x : α} {l : β} (hl : IsLeftExtension r x l) : l = L x :=
  hl.unique (isLeftExtension_of_gc hgc x)
lemma rightExtension_eq_of_gc {r : β →o α} {R : α → β} (hgc : GaloisConnection r R)
    {x : α} {u : β} (hu : IsRightExtension r x u) : u = R x :=
  hu.unique (isRightExtension_of_gc hgc x)

/-- `r : β →o α` has a left adjoint iff every `x : α` admits a left extension along `r`. -/
theorem exists_leftAdjoint_iff_forall_exists_isLeftExtension (r : β →o α) :
    (∃ L : α →o β, GaloisConnection L r) ↔ ∀ x : α, ∃ l : β, IsLeftExtension r x l := by
  refine ⟨fun ⟨L, hgc⟩ x ↦ ⟨L x, isLeftExtension_of_gc hgc x⟩, fun h ↦ ?_⟩
  let Lfun : α → β := fun x ↦ Classical.choose (h x)
  have hgc : GaloisConnection Lfun r :=
    (galoisConnection_iff_isLeftExtension Lfun r).mpr fun x ↦ Classical.choose_spec (h x)
  exact ⟨⟨Lfun, hgc.monotone_l⟩, hgc⟩

/-- `r : β →o α` has a right adjoint iff every `x : α` admits a right extension along `r`. -/
theorem exists_rightAdjoint_iff_forall_exists_isRightExtension (r : β →o α) :
    (∃ R : α →o β, GaloisConnection r R) ↔ ∀ x : α, ∃ u : β, IsRightExtension r x u := by
  refine ⟨fun ⟨R, hgc⟩ x ↦ ⟨R x, isRightExtension_of_gc hgc x⟩, fun h ↦ ?_⟩
  let Rfun : α → β := fun x ↦ Classical.choose (h x)
  have hgc : GaloisConnection r Rfun :=
    (galoisConnection_iff_isRightExtension r Rfun).mpr fun x ↦ Classical.choose_spec (h x)
  exact ⟨⟨Rfun, hgc.monotone_u⟩, hgc⟩

section ClosureLifting
variable {T₁ : β →o β} {T₂ : α →o α} (r : β →o α) (hstrict : ∀ x, r (T₁ x) = T₂ (r x))

/-- Restriction of a strict morphism of closure operators `r (T₁ x) = T₂ (r x)` to algebras. -/
def closureAlgRestrict : { x : β // T₁ x = x } →o { y : α // T₂ y = y } where
  toFun x := ⟨r x.1, by rw [← hstrict, x.2]⟩
  monotone' _ _ h := r.monotone h

@[simp] lemma closureAlgRestrict_val (x : { x : β // T₁ x = x }) :
    (closureAlgRestrict r hstrict x).1 = r x.1 := by rfl

variable {R : α → β} (hgc : GaloisConnection r R) (hunit₁ : ∀ x, x ≤ T₁ x)

/-- Poset-level adjoint lifting for a strict morphism of closure operators. -/
def closureAlgRightAdjoint : { y : α // T₂ y = y } →o { x : β // T₁ x = x } where
  toFun y := ⟨R y.1, le_antisymm ((hgc (T₁ (R y.1)) y.1).mp <| by
    rw [hstrict]; exact (T₂.monotone (hgc.l_u_le y.1)).trans y.2.le) (hunit₁ (R y.1))⟩
  monotone' _ _ h := hgc.monotone_u h

@[simp] lemma closureAlgRightAdjoint_val (y : { y : α // T₂ y = y }) :
    (closureAlgRightAdjoint r hstrict hgc hunit₁ y).1 = R y.1 := by rfl
/-- `closureAlgRestrict ⊣ closureAlgRightAdjoint`. -/
theorem gc_closureAlgRestrict_closureAlgRightAdjoint :
    GaloisConnection (closureAlgRestrict r hstrict)
      (closureAlgRightAdjoint r hstrict hgc hunit₁) := fun x y ↦ hgc x.1 y.1
/-- Properness of right extensions lifts along `closureAlgRightAdjoint`. -/
lemma isProperRightExtension_closureAlgRightAdjoint (y : { y : α // T₂ y = y })
    (hprop : IsProperRightExtension r y.1 (R y.1)) :
    IsProperRightExtension (closureAlgRestrict r hstrict) y
      (closureAlgRightAdjoint r hstrict hgc hunit₁ y) :=
  isProperRightExtension_iff.mpr
    ⟨isRightExtension_of_gc (gc_closureAlgRestrict_closureAlgRightAdjoint r hstrict hgc hunit₁) y,
      Subtype.ext (isProperRightExtension_iff.mp hprop).2⟩
end ClosureLifting

section InteriorLifting
variable {S₁ : β →o β} {S₂ : α →o α} (r : β →o α) (hstrict : ∀ x, r (S₁ x) = S₂ (r x))

/-- Restriction of a strict morphism of interior operators `r (S₁ x) = S₂ (r x)` to coalgebras. -/
def interiorCoalgRestrict : { x : β // S₁ x = x } →o { y : α // S₂ y = y } where
  toFun x := ⟨r x.1, by rw [← hstrict, x.2]⟩
  monotone' _ _ h := r.monotone h

@[simp] lemma interiorCoalgRestrict_val (x : { x : β // S₁ x = x }) :
    (interiorCoalgRestrict r hstrict x).1 = r x.1 := by rfl

variable {L : α → β} (hgc : GaloisConnection L r) (hcounit₁ : ∀ x, S₁ x ≤ x)

/-- Dual poset-level adjoint lifting for a strict morphism of interior operators. -/
def interiorCoalgLeftAdjoint : { y : α // S₂ y = y } →o { x : β // S₁ x = x } where
  toFun y := ⟨L y.1, le_antisymm (hcounit₁ (L y.1)) ((hgc y.1 (S₁ (L y.1))).mpr <| by
    rw [hstrict]; exact y.2.symm.le.trans (S₂.monotone (hgc.le_u_l y.1)))⟩
  monotone' _ _ h := hgc.monotone_l h

@[simp] lemma interiorCoalgLeftAdjoint_val (y : { y : α // S₂ y = y }) :
    (interiorCoalgLeftAdjoint r hstrict hgc hcounit₁ y).1 = L y.1 := by rfl
/-- `interiorCoalgLeftAdjoint ⊣ interiorCoalgRestrict`. -/
theorem gc_interiorCoalgLeftAdjoint_interiorCoalgRestrict :
    GaloisConnection (interiorCoalgLeftAdjoint r hstrict hgc hcounit₁)
      (interiorCoalgRestrict r hstrict) := fun y x ↦ hgc y.1 x.1
/-- Properness of left extensions lifts along `interiorCoalgLeftAdjoint`. -/
lemma isProperLeftExtension_interiorCoalgLeftAdjoint (y : { y : α // S₂ y = y })
    (hprop : IsProperLeftExtension r y.1 (L y.1)) :
    IsProperLeftExtension (interiorCoalgRestrict r hstrict) y
      (interiorCoalgLeftAdjoint r hstrict hgc hcounit₁ y) :=
  isProperLeftExtension_iff.mpr
    ⟨isLeftExtension_of_gc
        (gc_interiorCoalgLeftAdjoint_interiorCoalgRestrict r hstrict hgc hcounit₁) y,
      Subtype.ext (isProperLeftExtension_iff.mp hprop).2⟩
end InteriorLifting

/-- Pointwise equivalence of properness: if `l` is a left extension and `u` is a right extension
of `x` along `r`, then `l` is proper iff `u` is proper. -/
theorem isProperLeftExtension_iff_isProperRightExtension {r : β →o α} {x : α} {l u : β}
    (hL : IsLeftExtension r x l) (hR : IsRightExtension r x u) :
    IsProperLeftExtension r x l ↔ IsProperRightExtension r x u := by
  rw [isProperLeftExtension_iff, isProperRightExtension_iff]
  have hL' := isLeftExtension_iff.mp hL; have hR' := isRightExtension_iff.mp hR
  exact ⟨fun ⟨_, hl⟩ ↦ ⟨hR, le_antisymm hR'.1 (hl.symm.le.trans (r.monotone (hR'.2 l hl.le)))⟩,
    fun ⟨_, hu⟩ ↦ ⟨hL, le_antisymm ((r.monotone (hL'.2 u hu.ge)).trans hu.le) hL'.1⟩⟩

/-- Global equivalence of properness on posets: if `L ⊣ r ⊣ R`, then all left extensions along `r`
are proper iff all right extensions along `r` are proper. -/
theorem proper_leftExtension_iff_proper_rightExtension_of_gc {L : α → β} {r : β →o α} {R : α → β}
    (hL : GaloisConnection L r) (hR : GaloisConnection r R) :
    (∀ x : α, IsProperLeftExtension r x (L x)) ↔ ∀ x : α, IsProperRightExtension r x (R x) :=
  forall_congr' fun x ↦ isProperLeftExtension_iff_isProperRightExtension
    (isLeftExtension_of_gc hL x) (isRightExtension_of_gc hR x)

end GeneralExtensionAPI

section ObjectwiseAndProperness

variable {C : Type u} [Bicategory.{w, v} C] [Bicategory.Strict C]
variable {F H : StrictPseudofunctor C Cat.{v₁, u₁}}
variable {G : StrictPosetFunctor.{w, v, u, u₂} C} [HasCompleteFibers G]
variable {S : MorphismSet C}

/-- Componentwise left Kan extension predicate: `η A = pointwiseLan (ι.app A).toFunctor (τ A)`. -/
def IsObjectwiseLeftExtension (ι : StrictTrans F H)
    (τ : ∀ A : C, F.obj A ⥤ G.obj A) (η : ∀ A : C, H.obj A ⥤ G.obj A) : Prop :=
  ∀ A : C, η A = pointwiseLan (ι.app A).toFunctor (τ A)

/-- Componentwise right Kan extension predicate: `η A = pointwiseRan (ι.app A).toFunctor (τ A)`.
-/
def IsObjectwiseRightExtension (ι : StrictTrans F H)
    (τ : ∀ A : C, F.obj A ⥤ G.obj A) (η : ∀ A : C, H.obj A ⥤ G.obj A) : Prop :=
  ∀ A : C, η A = pointwiseRan (ι.app A).toFunctor (τ A)

lemma isObjectwiseLeftExtension_iff (ι : StrictTrans F H)
    (τ : ∀ A : C, F.obj A ⥤ G.obj A) (η : ∀ A : C, H.obj A ⥤ G.obj A) :
    IsObjectwiseLeftExtension ι τ η ↔
      ∀ (A : C) (y : H.obj A), (η A).obj y = (pointwiseLan (ι.app A).toFunctor (τ A)).obj y :=
  ⟨fun h A y ↦ by rw [h A], fun h A ↦
    CategoryTheory.Functor.ext (fun y ↦ h A y) fun _ _ _ ↦ Subsingleton.elim _ _⟩

lemma isObjectwiseRightExtension_iff (ι : StrictTrans F H)
    (τ : ∀ A : C, F.obj A ⥤ G.obj A) (η : ∀ A : C, H.obj A ⥤ G.obj A) :
    IsObjectwiseRightExtension ι τ η ↔
      ∀ (A : C) (y : H.obj A), (η A).obj y = (pointwiseRan (ι.app A).toFunctor (τ A)).obj y :=
  ⟨fun h A y ↦ by rw [h A], fun h A ↦
    CategoryTheory.Functor.ext (fun y ↦ h A y) fun _ _ _ ↦ Subsingleton.elim _ _⟩

lemma IsObjectwiseLeftExtension.app_obj {ι : StrictTrans F H}
    {τ : ∀ A : C, F.obj A ⥤ G.obj A} {η : ∀ A : C, H.obj A ⥤ G.obj A}
    (h : IsObjectwiseLeftExtension ι τ η) (A : C) (y : H.obj A) :
    (η A).obj y = (pointwiseLan (ι.app A).toFunctor (τ A)).obj y :=
  (isObjectwiseLeftExtension_iff ι τ η).mp h A y

lemma IsObjectwiseRightExtension.app_obj {ι : StrictTrans F H}
    {τ : ∀ A : C, F.obj A ⥤ G.obj A} {η : ∀ A : C, H.obj A ⥤ G.obj A}
    (h : IsObjectwiseRightExtension ι τ η) (A : C) (y : H.obj A) :
    (η A).obj y = (pointwiseRan (ι.app A).toFunctor (τ A)).obj y :=
  (isObjectwiseRightExtension_iff ι τ η).mp h A y

private lemma isLeftExtension_of_objectwise {α β : Type*} [PartialOrder α] [PartialOrder β]
    {ι : StrictTrans F H} {r : β →o α} (appα : α → ∀ A : C, F.obj A ⥤ G.obj A)
    (appβ : β → ∀ A : C, H.obj A ⥤ G.obj A)
    (hleα : ∀ a₁ a₂, a₁ ≤ a₂ ↔ ∀ A x, (appα a₁ A).obj x ≤ (appα a₂ A).obj x)
    (hleβ : ∀ b₁ b₂, b₁ ≤ b₂ ↔ ∀ A y, (appβ b₁ A).obj y ≤ (appβ b₂ A).obj y)
    (hr : ∀ b A x, (appα (r b) A).obj x = (appβ b A).obj ((ι.app A).toFunctor.obj x))
    {a : α} {b : β} (h : IsObjectwiseLeftExtension ι (appα a) (appβ b)) :
    IsLeftExtension r a b :=
  isLeftExtension_iff.mpr
    ⟨(hleα _ _).mpr fun A x ↦ by
        rw [hr]; exact (pointwiseLan_le_iff (ι.app A).toFunctor (appα a A) (appβ b A)).mp
          (fun y ↦ (h.app_obj A y).ge) x,
     fun b' hb' ↦ (hleβ _ _).mpr fun A y ↦ by
        rw [h.app_obj A y]
        exact (pointwiseLan_le_iff (ι.app A).toFunctor (appα a A) (appβ b' A)).mpr
          (fun x ↦ by simpa [hr] using (hleα _ _).mp hb' A x) y⟩

private lemma isRightExtension_of_objectwise {α β : Type*} [PartialOrder α] [PartialOrder β]
    {ι : StrictTrans F H} {r : β →o α} (appα : α → ∀ A : C, F.obj A ⥤ G.obj A)
    (appβ : β → ∀ A : C, H.obj A ⥤ G.obj A)
    (hleα : ∀ a₁ a₂, a₁ ≤ a₂ ↔ ∀ A x, (appα a₁ A).obj x ≤ (appα a₂ A).obj x)
    (hleβ : ∀ b₁ b₂, b₁ ≤ b₂ ↔ ∀ A y, (appβ b₁ A).obj y ≤ (appβ b₂ A).obj y)
    (hr : ∀ b A x, (appα (r b) A).obj x = (appβ b A).obj ((ι.app A).toFunctor.obj x))
    {a : α} {b : β} (h : IsObjectwiseRightExtension ι (appα a) (appβ b)) :
    IsRightExtension r a b :=
  isRightExtension_iff.mpr
    ⟨(hleα _ _).mpr fun A x ↦ by
        rw [hr]; exact (le_pointwiseRan_iff (ι.app A).toFunctor (appα a A) (appβ b A)).mp
          (fun y ↦ (h.app_obj A y).le) x,
     fun b' hb' ↦ (hleβ _ _).mpr fun A y ↦ by
        rw [h.app_obj A y]
        exact (le_pointwiseRan_iff (ι.app A).toFunctor (appα a A) (appβ b' A)).mpr
          (fun x ↦ by simpa [hr] using (hleα _ _).mp hb' A x) y⟩

lemma IsObjectwiseLeftExtension.isLeftExtension_sigma {ι : StrictTrans F H}
    {τ : SigmaTrans F G S} {η : SigmaTrans H G S}
    (h : IsObjectwiseLeftExtension ι τ.app η.app) : IsLeftExtension (SigmaTrans.restrict ι) τ η :=
  isLeftExtension_of_objectwise SigmaTrans.app SigmaTrans.app (fun _ _ ↦ SigmaTrans.le_iff)
    (fun _ _ ↦ SigmaTrans.le_iff) (SigmaTrans.restrict_app_obj ι) h
lemma IsObjectwiseLeftExtension.isLeftExtension_lax {ι : StrictTrans F H}
    {l : LaxSigmaTrans F G S} {η : LaxSigmaTrans H G S}
    (h : IsObjectwiseLeftExtension ι l.app η.app) :
    IsLeftExtension (LaxSigmaTrans.restrict ι) l η :=
  isLeftExtension_of_objectwise (fun k ↦ k.app) (fun k ↦ k.app) (fun _ _ ↦ LaxSigmaTrans.le_iff)
    (fun _ _ ↦ LaxSigmaTrans.le_iff) (LaxSigmaTrans.restrict_app_obj ι) h
lemma IsObjectwiseLeftExtension.isLeftExtension_colax {ι : StrictTrans F H}
    {σ : ColaxSigmaTrans F G S} {η : ColaxSigmaTrans H G S}
    (h : IsObjectwiseLeftExtension ι σ.app η.app) :
    IsLeftExtension (ColaxSigmaTrans.restrict ι) σ η :=
  isLeftExtension_of_objectwise (fun k ↦ k.app) (fun k ↦ k.app)
    (fun _ _ ↦ ColaxSigmaTrans.le_iff) (fun _ _ ↦ ColaxSigmaTrans.le_iff)
    (ColaxSigmaTrans.restrict_app_obj ι) h
lemma IsObjectwiseLeftExtension.isLeftExtension_strict {ι : StrictTrans F H}
    {τ : StrictPosetTrans F G} {η : StrictPosetTrans H G}
    (h : IsObjectwiseLeftExtension ι τ.app η.app) :
    IsLeftExtension (StrictPosetTrans.restrict ι) τ η :=
  isLeftExtension_of_objectwise StrictPosetTrans.app StrictPosetTrans.app
    (fun _ _ ↦ StrictPosetTrans.le_iff) (fun _ _ ↦ StrictPosetTrans.le_iff)
    (StrictPosetTrans.restrict_app_obj ι) h
lemma IsObjectwiseRightExtension.isRightExtension_sigma {ι : StrictTrans F H}
    {τ : SigmaTrans F G S} {η : SigmaTrans H G S}
    (h : IsObjectwiseRightExtension ι τ.app η.app) :
    IsRightExtension (SigmaTrans.restrict ι) τ η :=
  isRightExtension_of_objectwise SigmaTrans.app SigmaTrans.app (fun _ _ ↦ SigmaTrans.le_iff)
    (fun _ _ ↦ SigmaTrans.le_iff) (SigmaTrans.restrict_app_obj ι) h
lemma IsObjectwiseRightExtension.isRightExtension_lax {ι : StrictTrans F H}
    {l : LaxSigmaTrans F G S} {η : LaxSigmaTrans H G S}
    (h : IsObjectwiseRightExtension ι l.app η.app) :
    IsRightExtension (LaxSigmaTrans.restrict ι) l η :=
  isRightExtension_of_objectwise (fun k ↦ k.app) (fun k ↦ k.app) (fun _ _ ↦ LaxSigmaTrans.le_iff)
    (fun _ _ ↦ LaxSigmaTrans.le_iff) (LaxSigmaTrans.restrict_app_obj ι) h
lemma IsObjectwiseRightExtension.isRightExtension_colax {ι : StrictTrans F H}
    {σ : ColaxSigmaTrans F G S} {η : ColaxSigmaTrans H G S}
    (h : IsObjectwiseRightExtension ι σ.app η.app) :
    IsRightExtension (ColaxSigmaTrans.restrict ι) σ η :=
  isRightExtension_of_objectwise (fun k ↦ k.app) (fun k ↦ k.app)
    (fun _ _ ↦ ColaxSigmaTrans.le_iff) (fun _ _ ↦ ColaxSigmaTrans.le_iff)
    (ColaxSigmaTrans.restrict_app_obj ι) h
lemma IsObjectwiseRightExtension.isRightExtension_strict {ι : StrictTrans F H}
    {τ : StrictPosetTrans F G} {η : StrictPosetTrans H G}
    (h : IsObjectwiseRightExtension ι τ.app η.app) :
    IsRightExtension (StrictPosetTrans.restrict ι) τ η :=
  isRightExtension_of_objectwise StrictPosetTrans.app StrictPosetTrans.app
    (fun _ _ ↦ StrictPosetTrans.le_iff) (fun _ _ ↦ StrictPosetTrans.le_iff)
    (StrictPosetTrans.restrict_app_obj ι) h

/-- Componentwise properness for objectwise left extensions when every `ι_A` is full. -/
theorem IsObjectwiseLeftExtension.comp_eq_of_full {ι : StrictTrans F H}
    [∀ A : C, (ι.app A).toFunctor.Full]
    {τ : ∀ A : C, F.obj A ⥤ G.obj A} {η : ∀ A : C, H.obj A ⥤ G.obj A}
    (h : IsObjectwiseLeftExtension ι τ η) (A : C) (x : F.obj A) :
    (η A).obj ((ι.app A).toFunctor.obj x) = (τ A).obj x := by
  rw [h.app_obj A ((ι.app A).toFunctor.obj x)]; exact pointwiseLan_comp_of_full _ _ _

/-- Componentwise properness for objectwise right extensions when every `ι_A` is full. -/
theorem IsObjectwiseRightExtension.comp_eq_of_full {ι : StrictTrans F H}
    [∀ A : C, (ι.app A).toFunctor.Full]
    {τ : ∀ A : C, F.obj A ⥤ G.obj A} {η : ∀ A : C, H.obj A ⥤ G.obj A}
    (h : IsObjectwiseRightExtension ι τ η) (A : C) (x : F.obj A) :
    (η A).obj ((ι.app A).toFunctor.obj x) = (τ A).obj x := by
  rw [h.app_obj A ((ι.app A).toFunctor.obj x)]; exact pointwiseRan_comp_of_full _ _ _

/-- Objectwise left extensions of general `S`-transformations along full `ι` are proper. -/
theorem IsObjectwiseLeftExtension.isProperLeftExtension_sigma {ι : StrictTrans F H}
    [∀ A : C, (ι.app A).toFunctor.Full] {τ : SigmaTrans F G S} {η : SigmaTrans H G S}
    (h : IsObjectwiseLeftExtension ι τ.app η.app) :
    IsProperLeftExtension (SigmaTrans.restrict ι) τ η :=
  isProperLeftExtension_iff.mpr ⟨h.isLeftExtension_sigma, SigmaTrans.ext fun A x ↦ by
    rw [SigmaTrans.restrict_app_obj]; exact h.comp_eq_of_full A x⟩
/-- Objectwise left extensions of lax `S`-transformations along full `ι` are proper. -/
theorem IsObjectwiseLeftExtension.isProperLeftExtension_lax {ι : StrictTrans F H}
    [∀ A : C, (ι.app A).toFunctor.Full] {l : LaxSigmaTrans F G S} {η : LaxSigmaTrans H G S}
    (h : IsObjectwiseLeftExtension ι l.app η.app) :
    IsProperLeftExtension (LaxSigmaTrans.restrict ι) l η :=
  isProperLeftExtension_iff.mpr ⟨h.isLeftExtension_lax, LaxSigmaTrans.ext fun A x ↦ by
    rw [LaxSigmaTrans.restrict_app_obj]; exact h.comp_eq_of_full A x⟩
/-- Objectwise left extensions of colax `S`-transformations along full `ι` are proper. -/
theorem IsObjectwiseLeftExtension.isProperLeftExtension_colax {ι : StrictTrans F H}
    [∀ A : C, (ι.app A).toFunctor.Full] {σ : ColaxSigmaTrans F G S} {η : ColaxSigmaTrans H G S}
    (h : IsObjectwiseLeftExtension ι σ.app η.app) :
    IsProperLeftExtension (ColaxSigmaTrans.restrict ι) σ η :=
  isProperLeftExtension_iff.mpr ⟨h.isLeftExtension_colax, ColaxSigmaTrans.ext fun A x ↦ by
    rw [ColaxSigmaTrans.restrict_app_obj]; exact h.comp_eq_of_full A x⟩
/-- Objectwise left extensions of strict transformations along full `ι` are proper. -/
theorem IsObjectwiseLeftExtension.isProperLeftExtension_strict {ι : StrictTrans F H}
    [∀ A : C, (ι.app A).toFunctor.Full] {τ : StrictPosetTrans F G} {η : StrictPosetTrans H G}
    (h : IsObjectwiseLeftExtension ι τ.app η.app) :
    IsProperLeftExtension (StrictPosetTrans.restrict ι) τ η :=
  isProperLeftExtension_iff.mpr ⟨h.isLeftExtension_strict, StrictPosetTrans.ext fun A x ↦ by
    rw [StrictPosetTrans.restrict_app_obj]; exact h.comp_eq_of_full A x⟩
/-- Objectwise right extensions of general `S`-transformations along full `ι` are proper. -/
theorem IsObjectwiseRightExtension.isProperRightExtension_sigma {ι : StrictTrans F H}
    [∀ A : C, (ι.app A).toFunctor.Full] {τ : SigmaTrans F G S} {η : SigmaTrans H G S}
    (h : IsObjectwiseRightExtension ι τ.app η.app) :
    IsProperRightExtension (SigmaTrans.restrict ι) τ η :=
  isProperRightExtension_iff.mpr ⟨h.isRightExtension_sigma, SigmaTrans.ext fun A x ↦ by
    rw [SigmaTrans.restrict_app_obj]; exact h.comp_eq_of_full A x⟩
/-- Objectwise right extensions of lax `S`-transformations along full `ι` are proper. -/
theorem IsObjectwiseRightExtension.isProperRightExtension_lax {ι : StrictTrans F H}
    [∀ A : C, (ι.app A).toFunctor.Full] {l : LaxSigmaTrans F G S} {η : LaxSigmaTrans H G S}
    (h : IsObjectwiseRightExtension ι l.app η.app) :
    IsProperRightExtension (LaxSigmaTrans.restrict ι) l η :=
  isProperRightExtension_iff.mpr ⟨h.isRightExtension_lax, LaxSigmaTrans.ext fun A x ↦ by
    rw [LaxSigmaTrans.restrict_app_obj]; exact h.comp_eq_of_full A x⟩
/-- Objectwise right extensions of colax `S`-transformations along full `ι` are proper. -/
theorem IsObjectwiseRightExtension.isProperRightExtension_colax {ι : StrictTrans F H}
    [∀ A : C, (ι.app A).toFunctor.Full] {σ : ColaxSigmaTrans F G S} {η : ColaxSigmaTrans H G S}
    (h : IsObjectwiseRightExtension ι σ.app η.app) :
    IsProperRightExtension (ColaxSigmaTrans.restrict ι) σ η :=
  isProperRightExtension_iff.mpr ⟨h.isRightExtension_colax, ColaxSigmaTrans.ext fun A x ↦ by
    rw [ColaxSigmaTrans.restrict_app_obj]; exact h.comp_eq_of_full A x⟩
/-- Objectwise right extensions of strict transformations along full `ι` are proper. -/
theorem IsObjectwiseRightExtension.isProperRightExtension_strict {ι : StrictTrans F H}
    [∀ A : C, (ι.app A).toFunctor.Full] {τ : StrictPosetTrans F G} {η : StrictPosetTrans H G}
    (h : IsObjectwiseRightExtension ι τ.app η.app) :
    IsProperRightExtension (StrictPosetTrans.restrict ι) τ η :=
  isProperRightExtension_iff.mpr ⟨h.isRightExtension_strict, StrictPosetTrans.ext fun A x ↦ by
    rw [StrictPosetTrans.restrict_app_obj]; exact h.comp_eq_of_full A x⟩

private lemma transfer_objectwise_right {ι : StrictTrans F H}
    {τ₁ τ₂ : ∀ A : C, F.obj A ⥤ G.obj A} {η₁ η₂ : ∀ A : C, H.obj A ⥤ G.obj A}
    (hτ : ∀ A x, (τ₁ A).obj x = (τ₂ A).obj x) (hη : ∀ A y, (η₁ A).obj y = (η₂ A).obj y)
    (hobj : IsObjectwiseRightExtension ι τ₁ η₁) : IsObjectwiseRightExtension ι τ₂ η₂ := by
  rw [isObjectwiseRightExtension_iff] at hobj ⊢; intro A y
  have hfun : τ₁ A = τ₂ A :=
    CategoryTheory.Functor.ext (fun x ↦ hτ A x) fun _ _ _ ↦ Subsingleton.elim _ _
  rw [← hη A y, hobj A y, hfun]

private lemma transfer_objectwise_left {ι : StrictTrans F H}
    {τ₁ τ₂ : ∀ A : C, F.obj A ⥤ G.obj A} {η₁ η₂ : ∀ A : C, H.obj A ⥤ G.obj A}
    (hτ : ∀ A x, (τ₁ A).obj x = (τ₂ A).obj x) (hη : ∀ A y, (η₁ A).obj y = (η₂ A).obj y)
    (hobj : IsObjectwiseLeftExtension ι τ₁ η₁) : IsObjectwiseLeftExtension ι τ₂ η₂ := by
  rw [isObjectwiseLeftExtension_iff] at hobj ⊢; intro A y
  have hfun : τ₁ A = τ₂ A :=
    CategoryTheory.Functor.ext (fun x ↦ hτ A x) fun _ _ _ ↦ Subsingleton.elim _ _
  rw [← hη A y, hobj A y, hfun]

end ObjectwiseAndProperness

section ExistenceOfExtensions

variable {C : Type u} [Bicategory.{w, v} C] [Bicategory.Strict C]
variable {F H : StrictPseudofunctor C Cat.{v₁, u₁}}
variable {G : StrictPosetFunctor.{w, v, u, u₂} C} [HasCompleteFibers G]
variable {S : MorphismSet C}

section RightExtensions
variable (hSup : PreservesSupOn G S) (ι : StrictTrans F H)

/-- Right extension `Ran_ι : [F, G]^S → [H, G]^S` of general `S`-transformations. -/
noncomputable def sigmaRan : SigmaTrans F G S →o SigmaTrans H G S where
  toFun τ := sigmaSup hSup { η : SigmaTrans H G S | SigmaTrans.restrict ι η ≤ τ }
  monotone' _ _ h := (isLUB_sigmaSup hSup _).2 fun _ hη ↦ (isLUB_sigmaSup hSup _).1 (hη.trans h)

lemma sigmaRan_apply (τ : SigmaTrans F G S) :
    sigmaRan hSup ι τ =
      sigmaSup hSup { η : SigmaTrans H G S | SigmaTrans.restrict ι η ≤ τ } := by rfl
/-- `SigmaTrans.restrict ι ⊣ sigmaRan hSup ι`. -/
theorem gc_sigmaRestrict_sigmaRan :
    GaloisConnection (SigmaTrans.restrict (G := G) (S := S) ι) (sigmaRan hSup ι) := fun _ _ ↦
  ⟨fun h ↦ (isLUB_sigmaSup hSup _).1 h, fun h ↦
    ((SigmaTrans.restrict ι).monotone h).trans <| SigmaTrans.le_iff.mpr fun A x ↦ by
      rw [SigmaTrans.restrict_app_obj]
      refine (isLUB_sigmaSup_app_obj hSup _ A ((ι.app A).toFunctor.obj x)).2 ?_
      rintro _ ⟨η', hη', rfl⟩
      simpa [SigmaTrans.restrict_app_obj] using SigmaTrans.le_iff.mp hη' A x⟩
/-- `sigmaRan hSup ι τ` is the right extension of `τ` along `ι`. -/
theorem isRightExtension_sigmaRan (τ : SigmaTrans F G S) :
    IsRightExtension (SigmaTrans.restrict ι) τ (sigmaRan hSup ι τ) :=
  isRightExtension_of_gc (gc_sigmaRestrict_sigmaRan hSup ι) τ
/-- Right extension `Ran_ι : [F, G]_l^S → [H, G]_l^S` of lax `S`-transformations. -/
noncomputable def laxRan : LaxSigmaTrans F G S →o LaxSigmaTrans H G S where
  toFun l := laxSup hSup { k : LaxSigmaTrans H G S | LaxSigmaTrans.restrict ι k ≤ l }
  monotone' _ _ h := (isLUB_laxSup hSup _).2 fun _ hk ↦ (isLUB_laxSup hSup _).1 (hk.trans h)
lemma laxRan_apply (l : LaxSigmaTrans F G S) :
    laxRan hSup ι l =
      laxSup hSup { k : LaxSigmaTrans H G S | LaxSigmaTrans.restrict ι k ≤ l } := by rfl
/-- `LaxSigmaTrans.restrict ι ⊣ laxRan hSup ι`. -/
theorem gc_laxRestrict_laxRan :
    GaloisConnection (LaxSigmaTrans.restrict (G := G) (S := S) ι) (laxRan hSup ι) := fun _ _ ↦
  ⟨fun h ↦ (isLUB_laxSup hSup _).1 h, fun h ↦
    ((LaxSigmaTrans.restrict ι).monotone h).trans <| LaxSigmaTrans.le_iff.mpr fun A x ↦ by
      rw [LaxSigmaTrans.restrict_app_obj]
      refine (isLUB_laxSup_app_obj hSup _ A ((ι.app A).toFunctor.obj x)).2 ?_
      rintro _ ⟨k', hk', rfl⟩
      simpa [LaxSigmaTrans.restrict_app_obj] using LaxSigmaTrans.le_iff.mp hk' A x⟩
/-- `laxRan hSup ι l` is the right extension of `l` along `ι`. -/
theorem isRightExtension_laxRan (l : LaxSigmaTrans F G S) :
    IsRightExtension (LaxSigmaTrans.restrict ι) l (laxRan hSup ι l) :=
  isRightExtension_of_gc (gc_laxRestrict_laxRan hSup ι) l
/-- Right adjoints of `U_l ∘ (- ∘ ι) = (- ∘ ι) ∘ U_l` commute: `Ran_ι (R_l τ) = R_l (Ran_ι τ)`. -/
theorem laxRan_rightAdjointLax_eq (τ : SigmaTrans F G S) :
    laxRan hSup ι (rightAdjointLax hSup τ) = rightAdjointLax hSup (sigmaRan hSup ι τ) := by
  have hgc₁ : GaloisConnection
      ((LaxSigmaTrans.forget (F := F) (G := G) (S := S)).comp (LaxSigmaTrans.restrict ι))
      ((laxRan hSup ι).comp (rightAdjointLax hSup)) :=
    (gc_laxRestrict_laxRan hSup ι).compose (gc_forget_rightAdjointLax hSup)
  have hgc₂ : GaloisConnection
      ((SigmaTrans.restrict (G := G) (S := S) ι).comp LaxSigmaTrans.forget)
      ((rightAdjointLax hSup).comp (sigmaRan hSup ι)) :=
    (gc_forget_rightAdjointLax hSup).compose (gc_sigmaRestrict_sigmaRan hSup ι)
  exact hgc₁.u_unique hgc₂ fun k ↦ LaxSigmaTrans.forget_restrict ι k
/-- Explicit formula `Ran_ι l = R_l (Ran_ι (U_l l))` for lax `S`-transformations. -/
theorem laxRan_eq_rightAdjointLax_sigmaRan (l : LaxSigmaTrans F G S) :
    laxRan hSup ι l = rightAdjointLax hSup (sigmaRan hSup ι (LaxSigmaTrans.forget l)) := by
  have h := laxRan_rightAdjointLax_eq hSup ι (LaxSigmaTrans.forget l)
  rwa [rightAdjointLax_forget] at h
/-- Inequality `U_l (Ran_ι l) ≤ Ran_ι (U_l l)` for every lax `S`-transformation `l`. -/
theorem forget_laxRan_le_sigmaRan_forget (l : LaxSigmaTrans F G S) :
    LaxSigmaTrans.forget (laxRan hSup ι l) ≤ sigmaRan hSup ι (LaxSigmaTrans.forget l) := by
  refine (gc_sigmaRestrict_sigmaRan hSup ι _ _).mp ?_
  rw [← LaxSigmaTrans.forget_restrict]
  exact LaxSigmaTrans.forget_le_iff.mpr ((gc_laxRestrict_laxRan hSup ι).l_u_le l)
/-- If `U_l (Ran_ι l) = Ran_ι (U_l l)`, `laxRan` inherits objectwiseness from `sigmaRan`. -/
theorem isObjectwiseRightExtension_laxRan_of_eq {l : LaxSigmaTrans F G S}
    (heq : LaxSigmaTrans.forget (laxRan hSup ι l) = sigmaRan hSup ι (LaxSigmaTrans.forget l))
    (hobj : IsObjectwiseRightExtension ι (LaxSigmaTrans.forget l).app
      (sigmaRan hSup ι (LaxSigmaTrans.forget l)).app) :
    IsObjectwiseRightExtension ι l.app (laxRan hSup ι l).app :=
  transfer_objectwise_right (LaxSigmaTrans.forget_app_obj l)
    (fun A y ↦ (congrArg (fun τ : SigmaTrans H G S ↦ (τ.app A).obj y) heq).symm.trans
      (LaxSigmaTrans.forget_app_obj _ A y)) hobj
/-- If `U_l (Ran_ι l) = Ran_ι (U_l l)`, `laxRan` inherits properness from `sigmaRan`. -/
theorem isProperRightExtension_laxRan_of_eq {l : LaxSigmaTrans F G S}
    (heq : LaxSigmaTrans.forget (laxRan hSup ι l) = sigmaRan hSup ι (LaxSigmaTrans.forget l))
    (hprop : IsProperRightExtension (SigmaTrans.restrict ι) (LaxSigmaTrans.forget l)
      (sigmaRan hSup ι (LaxSigmaTrans.forget l))) :
    IsProperRightExtension (LaxSigmaTrans.restrict ι) l (laxRan hSup ι l) := by
  refine isProperRightExtension_iff.mpr
    ⟨isRightExtension_laxRan hSup ι l, LaxSigmaTrans.forget_injective ?_⟩
  rw [LaxSigmaTrans.forget_restrict, heq]; exact (isProperRightExtension_iff.mp hprop).2
end RightExtensions

section LeftExtensions
/-- Candidate left extension of general `S`-transformations under nonempty-meet preservation. -/
noncomputable def sigmaLanOfNonemptyInf (hInf : PreservesNonemptyInfOn G S)
    (hTopH : HasColaxTop H G S) (ι : StrictTrans F H) :
    SigmaTrans F G S →o SigmaTrans H G S where
  toFun τ := sigmaInf hInf hTopH { η : SigmaTrans H G S | τ ≤ SigmaTrans.restrict ι η }
  monotone' _ _ h :=
    (isGLB_sigmaInf hInf hTopH _).2 fun _ hη ↦ (isGLB_sigmaInf hInf hTopH _).1 (h.trans hη)
/-- Galois connection for `sigmaLanOfNonemptyInf` when every `τ` has an upper bound in the image
of `SigmaTrans.restrict ι`. -/
theorem gc_sigmaLanOfNonemptyInf_sigmaRestrict (hInf : PreservesNonemptyInfOn G S)
    (hTopH : HasColaxTop H G S) (ι : StrictTrans F H)
    (hDom : ∀ τ : SigmaTrans F G S, ∃ η : SigmaTrans H G S, τ ≤ SigmaTrans.restrict ι η) :
    GaloisConnection (sigmaLanOfNonemptyInf hInf hTopH ι)
      (SigmaTrans.restrict (G := G) (S := S) ι) := fun τ _ ↦
  ⟨fun h ↦ le_trans (SigmaTrans.le_iff.mpr fun A x ↦ by
      rw [SigmaTrans.restrict_app_obj]
      have hne : { η' : SigmaTrans H G S | τ ≤ SigmaTrans.restrict ι η' }.Nonempty := hDom τ
      refine (isGLB_sigmaInf_app_obj hInf hTopH _ hne A ((ι.app A).toFunctor.obj x)).2 ?_
      rintro _ ⟨η', hη', rfl⟩
      simpa [SigmaTrans.restrict_app_obj] using SigmaTrans.le_iff.mp hη' A x)
      ((SigmaTrans.restrict ι).monotone h),
    fun h ↦ (isGLB_sigmaInf hInf hTopH _).1 h⟩
/-- Candidate left extension of colax `S`-transformations under nonempty-meet preservation. -/
noncomputable def colaxLanOfNonemptyInf (hInf : PreservesNonemptyInfOn G S)
    (hTopH : HasColaxTop H G S) (ι : StrictTrans F H) :
    ColaxSigmaTrans F G S →o ColaxSigmaTrans H G S where
  toFun σ := colaxInf hInf hTopH { k : ColaxSigmaTrans H G S | σ ≤ ColaxSigmaTrans.restrict ι k }
  monotone' _ _ h :=
    (isGLB_colaxInf hInf hTopH _).2 fun _ hk ↦ (isGLB_colaxInf hInf hTopH _).1 (h.trans hk)
/-- Galois connection for `colaxLanOfNonemptyInf` when every `σ` has an upper bound in the image
of `ColaxSigmaTrans.restrict ι`. -/
theorem gc_colaxLanOfNonemptyInf_colaxRestrict (hInf : PreservesNonemptyInfOn G S)
    (hTopH : HasColaxTop H G S) (ι : StrictTrans F H)
    (hDom : ∀ σ : ColaxSigmaTrans F G S, ∃ k : ColaxSigmaTrans H G S,
      σ ≤ ColaxSigmaTrans.restrict ι k) :
    GaloisConnection (colaxLanOfNonemptyInf hInf hTopH ι)
      (ColaxSigmaTrans.restrict (G := G) (S := S) ι) := fun σ _ ↦
  ⟨fun h ↦ le_trans (ColaxSigmaTrans.le_iff.mpr fun A x ↦ by
      rw [ColaxSigmaTrans.restrict_app_obj]
      have hne : { k' : ColaxSigmaTrans H G S | σ ≤ ColaxSigmaTrans.restrict ι k' }.Nonempty :=
        hDom σ
      refine (isGLB_colaxInf_app_obj hInf hTopH _ hne A ((ι.app A).toFunctor.obj x)).2 ?_
      rintro _ ⟨k', hk', rfl⟩
      simpa [ColaxSigmaTrans.restrict_app_obj] using ColaxSigmaTrans.le_iff.mp hk' A x)
      ((ColaxSigmaTrans.restrict ι).monotone h),
    fun h ↦ (isGLB_colaxInf hInf hTopH _).1 h⟩
variable (hInf : PreservesInfOn G S) (ι : StrictTrans F H)
/-- Left extension `Lan_ι : [F, G]^S → [H, G]^S` of general `S`-transformations. -/
noncomputable def sigmaLan : SigmaTrans F G S →o SigmaTrans H G S :=
  sigmaLanOfNonemptyInf hInf.toNonempty (hInf.hasColaxTop (F := H)) ι
/-- `sigmaLan hInf ι ⊣ SigmaTrans.restrict ι`. -/
theorem gc_sigmaLan_sigmaRestrict :
    GaloisConnection (sigmaLan hInf ι) (SigmaTrans.restrict (G := G) (S := S) ι) := by
  refine gc_sigmaLanOfNonemptyInf_sigmaRestrict hInf.toNonempty (hInf.hasColaxTop (F := H)) ι
    fun _ ↦ ⟨sigmaInf hInf.toNonempty (hInf.hasColaxTop (F := H)) ∅,
      SigmaTrans.le_iff.mpr fun A x ↦ ?_⟩
  rw [SigmaTrans.restrict_app_obj, sigmaInf_app_obj_of_preservesInfOn hInf ∅, Set.image_empty]
  exact (isGLB_fiberInf G A ∅).2 (by simp)
/-- `sigmaLan hInf ι τ` is the left extension of `τ` along `ι`. -/
theorem isLeftExtension_sigmaLan (τ : SigmaTrans F G S) :
    IsLeftExtension (SigmaTrans.restrict ι) τ (sigmaLan hInf ι τ) :=
  isLeftExtension_of_gc (gc_sigmaLan_sigmaRestrict hInf ι) τ
/-- Left extension `Lan_ι : [F, G]_c^S → [H, G]_c^S` of colax `S`-transformations. -/
noncomputable def colaxLan : ColaxSigmaTrans F G S →o ColaxSigmaTrans H G S :=
  colaxLanOfNonemptyInf hInf.toNonempty (hInf.hasColaxTop (F := H)) ι
/-- `colaxLan hInf ι ⊣ ColaxSigmaTrans.restrict ι`. -/
theorem gc_colaxLan_colaxRestrict :
    GaloisConnection (colaxLan hInf ι) (ColaxSigmaTrans.restrict (G := G) (S := S) ι) := by
  refine gc_colaxLanOfNonemptyInf_colaxRestrict hInf.toNonempty (hInf.hasColaxTop (F := H)) ι
    fun _ ↦ ⟨colaxInf hInf.toNonempty (hInf.hasColaxTop (F := H)) ∅,
      ColaxSigmaTrans.le_iff.mpr fun A x ↦ ?_⟩
  rw [ColaxSigmaTrans.restrict_app_obj, colaxInf_app_obj_of_preservesInfOn hInf ∅]
  rw [Set.image_empty]; exact (isGLB_fiberInf G A ∅).2 (by simp)
/-- `colaxLan hInf ι σ` is the left extension of `σ` along `ι`. -/
theorem isLeftExtension_colaxLan (σ : ColaxSigmaTrans F G S) :
    IsLeftExtension (ColaxSigmaTrans.restrict ι) σ (colaxLan hInf ι σ) :=
  isLeftExtension_of_gc (gc_colaxLan_colaxRestrict hInf ι) σ
/-- Left adjoints of `U_c ∘ (- ∘ ι) = (- ∘ ι) ∘ U_c` commute: `Lan_ι (L_c τ) = L_c (Lan_ι τ)`. -/
theorem colaxLan_leftAdjointColax_eq (τ : SigmaTrans F G S) :
    colaxLan hInf ι (leftAdjointColax hInf.toNonempty (hInf.hasColaxTop (F := F)) τ) =
      leftAdjointColax hInf.toNonempty (hInf.hasColaxTop (F := H)) (sigmaLan hInf ι τ) := by
  have hgc₁ : GaloisConnection
      ((colaxLan hInf ι).comp (leftAdjointColax hInf.toNonempty (hInf.hasColaxTop (F := F))))
      ((ColaxSigmaTrans.forget (F := F) (G := G) (S := S)).comp (ColaxSigmaTrans.restrict ι)) :=
    (gc_leftAdjointColax_forget hInf.toNonempty (hInf.hasColaxTop (F := F))).compose
      (gc_colaxLan_colaxRestrict hInf ι)
  have hgc₂ : GaloisConnection
      ((leftAdjointColax hInf.toNonempty (hInf.hasColaxTop (F := H))).comp (sigmaLan hInf ι))
      ((SigmaTrans.restrict (G := G) (S := S) ι).comp ColaxSigmaTrans.forget) :=
    (gc_sigmaLan_sigmaRestrict hInf ι).compose
      (gc_leftAdjointColax_forget hInf.toNonempty (hInf.hasColaxTop (F := H)))
  exact hgc₁.l_unique hgc₂ fun k ↦ ColaxSigmaTrans.forget_restrict ι k
/-- Explicit formula `Lan_ι σ = L_c (Lan_ι (U_c σ))` for colax `S`-transformations. -/
theorem colaxLan_eq_leftAdjointColax_sigmaLan (σ : ColaxSigmaTrans F G S) :
    colaxLan hInf ι σ = leftAdjointColax hInf.toNonempty (hInf.hasColaxTop (F := H))
      (sigmaLan hInf ι (ColaxSigmaTrans.forget σ)) := by
  have h := colaxLan_leftAdjointColax_eq hInf ι (ColaxSigmaTrans.forget σ)
  rwa [leftAdjointColax_forget] at h
/-- Dual inequality `Lan_ι (U_c σ) ≤ U_c (Lan_ι σ)` for every colax `S`-transformation `σ`. -/
theorem sigmaLan_forget_le_forget_colaxLan (σ : ColaxSigmaTrans F G S) :
    sigmaLan hInf ι (ColaxSigmaTrans.forget σ) ≤ ColaxSigmaTrans.forget (colaxLan hInf ι σ) := by
  refine (gc_sigmaLan_sigmaRestrict hInf ι _ _).mpr ?_
  rw [← ColaxSigmaTrans.forget_restrict]
  exact ColaxSigmaTrans.forget_le_iff.mpr ((gc_colaxLan_colaxRestrict hInf ι).le_u_l σ)
/-- If `U_c (Lan_ι σ) = Lan_ι (U_c σ)`, `colaxLan` inherits objectwiseness from `sigmaLan`. -/
theorem isObjectwiseLeftExtension_colaxLan_of_eq {σ : ColaxSigmaTrans F G S}
    (heq : ColaxSigmaTrans.forget (colaxLan hInf ι σ) =
      sigmaLan hInf ι (ColaxSigmaTrans.forget σ))
    (hobj : IsObjectwiseLeftExtension ι (ColaxSigmaTrans.forget σ).app
      (sigmaLan hInf ι (ColaxSigmaTrans.forget σ)).app) :
    IsObjectwiseLeftExtension ι σ.app (colaxLan hInf ι σ).app :=
  transfer_objectwise_left (ColaxSigmaTrans.forget_app_obj σ)
    (fun A y ↦ (congrArg (fun τ : SigmaTrans H G S ↦ (τ.app A).obj y) heq).symm.trans
      (ColaxSigmaTrans.forget_app_obj _ A y)) hobj
/-- If `U_c (Lan_ι σ) = Lan_ι (U_c σ)`, `colaxLan` inherits properness from `sigmaLan`. -/
theorem isProperLeftExtension_colaxLan_of_eq {σ : ColaxSigmaTrans F G S}
    (heq : ColaxSigmaTrans.forget (colaxLan hInf ι σ) =
      sigmaLan hInf ι (ColaxSigmaTrans.forget σ))
    (hprop : IsProperLeftExtension (SigmaTrans.restrict ι) (ColaxSigmaTrans.forget σ)
      (sigmaLan hInf ι (ColaxSigmaTrans.forget σ))) :
    IsProperLeftExtension (ColaxSigmaTrans.restrict ι) σ (colaxLan hInf ι σ) := by
  refine isProperLeftExtension_iff.mpr
    ⟨isLeftExtension_colaxLan hInf ι σ, ColaxSigmaTrans.forget_injective ?_⟩
  rw [ColaxSigmaTrans.forget_restrict, heq]; exact (isProperLeftExtension_iff.mp hprop).2
end LeftExtensions
end ExistenceOfExtensions

section InheritanceAndStrictExtensions

variable {C : Type u} [Bicategory.{w, v} C] [Bicategory.Strict C]
variable {F H : StrictPseudofunctor C Cat.{v₁, u₁}}
variable {G : StrictPosetFunctor.{w, v, u, u₂} C}
variable {S : MorphismSet C}

/-- The poset of algebras `([F, G]_l^S)^T` for the closure monad `laxMonad`. -/
abbrev LaxMonadAlgebra (F : StrictPseudofunctor C Cat.{v₁, u₁})
    (G : StrictPosetFunctor.{w, v, u, u₂} C) [HasCompleteFibers G] (S : MorphismSet C)
    (hSup : PreservesSupOn G S) (hInf : PreservesNonemptyInfOn G S) (hTop : HasColaxTop F G S) :=
  { l : LaxSigmaTrans F G S // IsLaxMonadAlgebra hSup hInf hTop l }

/-- The poset of coalgebras `([F, G]_c^S)^S` for the interior comonad `colaxComonad`. -/
abbrev ColaxComonadCoalgebra (F : StrictPseudofunctor C Cat.{v₁, u₁})
    (G : StrictPosetFunctor.{w, v, u, u₂} C) [HasCompleteFibers G] (S : MorphismSet C)
    (hSup : PreservesSupOn G S) (hInf : PreservesNonemptyInfOn G S) (hTop : HasColaxTop F G S) :=
  { σ : ColaxSigmaTrans F G S // IsColaxComonadCoalgebra hSup hInf hTop σ }

section CompleteFiberInheritance
variable [HasCompleteFibers G]

section LaxAdjointComm
variable (hSup : PreservesSupOn G S) (ι : StrictTrans F H)

/-- Inequality `(R_l τ) ∘ ι ≤ R_l (τ ∘ ι)` for every `τ : [H, G]^S`. -/
theorem restrict_rightAdjointLax_le (τ : SigmaTrans H G S) :
    LaxSigmaTrans.restrict ι (rightAdjointLax hSup τ) ≤
      rightAdjointLax hSup (SigmaTrans.restrict ι τ) := by
  refine (gc_forget_rightAdjointLax hSup _ _).mp ?_
  rw [LaxSigmaTrans.forget_restrict]
  exact (SigmaTrans.restrict ι).monotone ((gc_forget_rightAdjointLax hSup).l_u_le τ)

/-- Lifting `L_sigma ⊣ SigmaTrans.restrict ι` to `[F, G]_l^S` via `l ↦ R_l (L_sigma (U_l l))`. -/
noncomputable def laxLanOfRightAdjointComm {L_sigma : SigmaTrans F G S → SigmaTrans H G S}
    (hgc_sigma : GaloisConnection L_sigma (SigmaTrans.restrict (G := G) (S := S) ι)) :
    LaxSigmaTrans F G S →o LaxSigmaTrans H G S where
  toFun l := rightAdjointLax hSup (L_sigma (LaxSigmaTrans.forget l))
  monotone' _ _ h :=
    (rightAdjointLax hSup).monotone (hgc_sigma.monotone_l (LaxSigmaTrans.forget.monotone h))

variable (hcomm : ∀ τ : SigmaTrans H G S,
  LaxSigmaTrans.restrict ι (rightAdjointLax hSup τ) =
    rightAdjointLax hSup (SigmaTrans.restrict ι τ))

include hcomm in
/-- When `R_l` commutes with restriction, `U_l (laxLanOfRightAdjointComm ... l) =
L_sigma (U_l l)`. -/
theorem forget_laxLanOfRightAdjointComm {L_sigma : SigmaTrans F G S → SigmaTrans H G S}
    (hgc_sigma : GaloisConnection L_sigma (SigmaTrans.restrict (G := G) (S := S) ι))
    (l : LaxSigmaTrans F G S) :
    LaxSigmaTrans.forget (laxLanOfRightAdjointComm hSup ι hgc_sigma l) =
      L_sigma (LaxSigmaTrans.forget l) := by
  refine le_antisymm ((gc_forget_rightAdjointLax hSup).l_u_le _) ((hgc_sigma _ _).mpr ?_)
  rw [← LaxSigmaTrans.forget_restrict, LaxSigmaTrans.forget_le_iff]
  change l ≤ LaxSigmaTrans.restrict ι (rightAdjointLax hSup (L_sigma (LaxSigmaTrans.forget l)))
  rw [hcomm]
  exact (gc_forget_rightAdjointLax hSup _ _).mp (hgc_sigma.le_u_l (LaxSigmaTrans.forget l))

include hcomm in
/-- `laxLanOfRightAdjointComm ⊣ LaxSigmaTrans.restrict ι`. -/
theorem gc_laxLanOfRightAdjointComm_restrict {L_sigma : SigmaTrans F G S → SigmaTrans H G S}
    (hgc_sigma : GaloisConnection L_sigma (SigmaTrans.restrict (G := G) (S := S) ι)) :
    GaloisConnection (laxLanOfRightAdjointComm hSup ι hgc_sigma)
      (LaxSigmaTrans.restrict (G := G) (S := S) ι) := fun l _ ↦ by
  rw [← LaxSigmaTrans.forget_le_iff, forget_laxLanOfRightAdjointComm hSup ι hcomm hgc_sigma l,
    hgc_sigma, ← LaxSigmaTrans.forget_restrict, LaxSigmaTrans.forget_le_iff]

include hcomm in
/-- Left extensions of lax `S`-transformations inherit objectwiseness from general ones. -/
theorem isObjectwiseLeftExtension_laxLanOfRightAdjointComm
    {L_sigma : SigmaTrans F G S → SigmaTrans H G S}
    (hgc_sigma : GaloisConnection L_sigma (SigmaTrans.restrict (G := G) (S := S) ι))
    {l : LaxSigmaTrans F G S}
    (hobj : IsObjectwiseLeftExtension ι (LaxSigmaTrans.forget l).app
      (L_sigma (LaxSigmaTrans.forget l)).app) :
    IsObjectwiseLeftExtension ι l.app (laxLanOfRightAdjointComm hSup ι hgc_sigma l).app :=
  transfer_objectwise_left (LaxSigmaTrans.forget_app_obj l)
    (fun A y ↦ (congrArg (fun τ : SigmaTrans H G S ↦ (τ.app A).obj y)
      (forget_laxLanOfRightAdjointComm hSup ι hcomm hgc_sigma l)).symm.trans
      (LaxSigmaTrans.forget_app_obj _ A y)) hobj

include hcomm in
/-- Left extensions of lax `S`-transformations inherit properness from general ones. -/
theorem isProperLeftExtension_laxLanOfRightAdjointComm
    {L_sigma : SigmaTrans F G S → SigmaTrans H G S}
    (hgc_sigma : GaloisConnection L_sigma (SigmaTrans.restrict (G := G) (S := S) ι))
    {l : LaxSigmaTrans F G S}
    (hprop : IsProperLeftExtension (SigmaTrans.restrict ι) (LaxSigmaTrans.forget l)
      (L_sigma (LaxSigmaTrans.forget l))) :
    IsProperLeftExtension (LaxSigmaTrans.restrict ι) l
      (laxLanOfRightAdjointComm hSup ι hgc_sigma l) := by
  refine isProperLeftExtension_iff.mpr
    ⟨isLeftExtension_of_gc (gc_laxLanOfRightAdjointComm_restrict hSup ι hcomm hgc_sigma) l,
      LaxSigmaTrans.forget_injective ?_⟩
  rw [LaxSigmaTrans.forget_restrict, forget_laxLanOfRightAdjointComm hSup ι hcomm hgc_sigma l]
  exact (isProperLeftExtension_iff.mp hprop).2

include hcomm in
/-- Right extensions of lax `S`-transformations inherit properness from general ones. -/
theorem isProperRightExtension_laxRan_of_rightAdjointComm {l : LaxSigmaTrans F G S}
    (hprop : IsProperRightExtension (SigmaTrans.restrict ι) (LaxSigmaTrans.forget l)
      (sigmaRan hSup ι (LaxSigmaTrans.forget l))) :
    IsProperRightExtension (LaxSigmaTrans.restrict ι) l (laxRan hSup ι l) := by
  refine isProperRightExtension_iff.mpr ⟨isRightExtension_laxRan hSup ι l, ?_⟩
  rw [laxRan_eq_rightAdjointLax_sigmaRan hSup ι l, hcomm,
    (isProperRightExtension_iff.mp hprop).2, rightAdjointLax_forget]
end LaxAdjointComm

section ColaxAdjointComm
variable (hInf : PreservesNonemptyInfOn G S)
variable (hTopF : HasColaxTop F G S) (hTopH : HasColaxTop H G S) (ι : StrictTrans F H)

/-- Dual inequality `L_c (τ ∘ ι) ≤ (L_c τ) ∘ ι` for every `τ : [H, G]^S`. -/
theorem leftAdjointColax_restrict_le (τ : SigmaTrans H G S) :
    leftAdjointColax hInf hTopF (SigmaTrans.restrict ι τ) ≤
      ColaxSigmaTrans.restrict ι (leftAdjointColax hInf hTopH τ) := by
  refine (gc_leftAdjointColax_forget hInf hTopF _ _).mpr ?_
  rw [ColaxSigmaTrans.forget_restrict]
  exact (SigmaTrans.restrict ι).monotone ((gc_leftAdjointColax_forget hInf hTopH).le_u_l τ)

/-- Lifting `SigmaTrans.restrict ι ⊣ R_sigma` to `[F, G]_c^S` via `σ ↦ L_c (R_sigma (U_c σ))`. -/
noncomputable def colaxRanOfLeftAdjointComm {R_sigma : SigmaTrans F G S → SigmaTrans H G S}
    (hgc_sigma : GaloisConnection (SigmaTrans.restrict (G := G) (S := S) ι) R_sigma) :
    ColaxSigmaTrans F G S →o ColaxSigmaTrans H G S where
  toFun σ := leftAdjointColax hInf hTopH (R_sigma (ColaxSigmaTrans.forget σ))
  monotone' _ _ h := (leftAdjointColax hInf hTopH).monotone
    (hgc_sigma.monotone_u (ColaxSigmaTrans.forget.monotone h))

variable (hcomm : ∀ τ : SigmaTrans H G S,
  ColaxSigmaTrans.restrict ι (leftAdjointColax hInf hTopH τ) =
    leftAdjointColax hInf hTopF (SigmaTrans.restrict ι τ))

include hTopF hcomm in
/-- When `L_c` commutes with restriction, `U_c (colaxRanOfLeftAdjointComm ... σ) =
R_sigma (U_c σ)`. -/
theorem forget_colaxRanOfLeftAdjointComm {R_sigma : SigmaTrans F G S → SigmaTrans H G S}
    (hgc_sigma : GaloisConnection (SigmaTrans.restrict (G := G) (S := S) ι) R_sigma)
    (σ : ColaxSigmaTrans F G S) :
    ColaxSigmaTrans.forget (colaxRanOfLeftAdjointComm hInf hTopH ι hgc_sigma σ) =
      R_sigma (ColaxSigmaTrans.forget σ) := by
  refine le_antisymm ((hgc_sigma _ _).mp ?_) ((gc_leftAdjointColax_forget hInf hTopH).le_u_l _)
  rw [← ColaxSigmaTrans.forget_restrict, ColaxSigmaTrans.forget_le_iff]
  change ColaxSigmaTrans.restrict ι
      (leftAdjointColax hInf hTopH (R_sigma (ColaxSigmaTrans.forget σ))) ≤ σ
  rw [hcomm]
  exact (gc_leftAdjointColax_forget hInf hTopF _ _).mpr
    (hgc_sigma.l_u_le (ColaxSigmaTrans.forget σ))

include hTopF hcomm in
/-- `ColaxSigmaTrans.restrict ι ⊣ colaxRanOfLeftAdjointComm`. -/
theorem gc_restrict_colaxRanOfLeftAdjointComm {R_sigma : SigmaTrans F G S → SigmaTrans H G S}
    (hgc_sigma : GaloisConnection (SigmaTrans.restrict (G := G) (S := S) ι) R_sigma) :
    GaloisConnection (ColaxSigmaTrans.restrict (G := G) (S := S) ι)
      (colaxRanOfLeftAdjointComm hInf hTopH ι hgc_sigma) := fun _ σ ↦ by
  rw [← ColaxSigmaTrans.forget_le_iff, ColaxSigmaTrans.forget_restrict, hgc_sigma,
    ← forget_colaxRanOfLeftAdjointComm hInf hTopF hTopH ι hcomm hgc_sigma σ,
    ColaxSigmaTrans.forget_le_iff]

include hTopF hcomm in
/-- Right extensions of colax `S`-transformations inherit objectwiseness from general ones. -/
theorem isObjectwiseRightExtension_colaxRanOfLeftAdjointComm
    {R_sigma : SigmaTrans F G S → SigmaTrans H G S}
    (hgc_sigma : GaloisConnection (SigmaTrans.restrict (G := G) (S := S) ι) R_sigma)
    {σ : ColaxSigmaTrans F G S}
    (hobj : IsObjectwiseRightExtension ι (ColaxSigmaTrans.forget σ).app
      (R_sigma (ColaxSigmaTrans.forget σ)).app) :
    IsObjectwiseRightExtension ι σ.app (colaxRanOfLeftAdjointComm hInf hTopH ι hgc_sigma σ).app :=
  transfer_objectwise_right (ColaxSigmaTrans.forget_app_obj σ)
    (fun A y ↦ (congrArg (fun τ : SigmaTrans H G S ↦ (τ.app A).obj y)
      (forget_colaxRanOfLeftAdjointComm hInf hTopF hTopH ι hcomm hgc_sigma σ)).symm.trans
      (ColaxSigmaTrans.forget_app_obj _ A y)) hobj

include hTopF hcomm in
/-- Right extensions of colax `S`-transformations inherit properness from general ones. -/
theorem isProperRightExtension_colaxRanOfLeftAdjointComm
    {R_sigma : SigmaTrans F G S → SigmaTrans H G S}
    (hgc_sigma : GaloisConnection (SigmaTrans.restrict (G := G) (S := S) ι) R_sigma)
    {σ : ColaxSigmaTrans F G S}
    (hprop : IsProperRightExtension (SigmaTrans.restrict ι) (ColaxSigmaTrans.forget σ)
      (R_sigma (ColaxSigmaTrans.forget σ))) :
    IsProperRightExtension (ColaxSigmaTrans.restrict ι) σ
      (colaxRanOfLeftAdjointComm hInf hTopH ι hgc_sigma σ) := by
  refine isProperRightExtension_iff.mpr
    ⟨isRightExtension_of_gc
        (gc_restrict_colaxRanOfLeftAdjointComm hInf hTopF hTopH ι hcomm hgc_sigma) σ,
      ColaxSigmaTrans.forget_injective ?_⟩
  rw [ColaxSigmaTrans.forget_restrict,
    forget_colaxRanOfLeftAdjointComm hInf hTopF hTopH ι hcomm hgc_sigma σ]
  exact (isProperRightExtension_iff.mp hprop).2

include hInf hTopF hTopH hcomm in
/-- Left extensions of colax `S`-transformations inherit properness from general ones. -/
theorem isProperLeftExtension_colaxLan_of_leftAdjointComm
    {L_colax : ColaxSigmaTrans F G S → ColaxSigmaTrans H G S}
    {L_sigma : SigmaTrans F G S → SigmaTrans H G S}
    (hgc_colax : GaloisConnection L_colax (ColaxSigmaTrans.restrict (G := G) (S := S) ι))
    (hgc_sigma : GaloisConnection L_sigma (SigmaTrans.restrict (G := G) (S := S) ι))
    {σ : ColaxSigmaTrans F G S}
    (hprop : IsProperLeftExtension (SigmaTrans.restrict ι) (ColaxSigmaTrans.forget σ)
      (L_sigma (ColaxSigmaTrans.forget σ))) :
    IsProperLeftExtension (ColaxSigmaTrans.restrict ι) σ (L_colax σ) := by
  have hformula :
      L_colax σ = leftAdjointColax hInf hTopH (L_sigma (ColaxSigmaTrans.forget σ)) := by
    have hgc₁ : GaloisConnection (fun τ ↦ L_colax (leftAdjointColax hInf hTopF τ))
        (fun k ↦ ColaxSigmaTrans.forget (ColaxSigmaTrans.restrict ι k)) :=
      (gc_leftAdjointColax_forget hInf hTopF).compose hgc_colax
    have hgc₂ : GaloisConnection (fun τ ↦ leftAdjointColax hInf hTopH (L_sigma τ))
        (fun k ↦ SigmaTrans.restrict ι (ColaxSigmaTrans.forget k)) :=
      hgc_sigma.compose (gc_leftAdjointColax_forget hInf hTopH)
    have h : L_colax (leftAdjointColax hInf hTopF (ColaxSigmaTrans.forget σ)) =
        leftAdjointColax hInf hTopH (L_sigma (ColaxSigmaTrans.forget σ)) :=
      hgc₁.l_unique hgc₂ fun k ↦ ColaxSigmaTrans.forget_restrict ι k
    simpa [leftAdjointColax_forget] using h
  refine isProperLeftExtension_iff.mpr ⟨isLeftExtension_of_gc hgc_colax σ, ?_⟩
  rw [hformula, hcomm, (isProperLeftExtension_iff.mp hprop).2, leftAdjointColax_forget]
end ColaxAdjointComm

section MonadAlgebraLifting
variable (hSup : PreservesSupOn G S) (hInf : PreservesNonemptyInfOn G S)
variable (hTopF : HasColaxTop F G S) (hTopH : HasColaxTop H G S) (ι : StrictTrans F H)
variable (hstrict : ∀ l : LaxSigmaTrans H G S,
  LaxSigmaTrans.restrict ι (laxMonad hSup hInf hTopH l) =
    laxMonad hSup hInf hTopF (LaxSigmaTrans.restrict ι l))

/-- A strict morphism of `laxMonad`s induces an order-preserving restriction map on algebras. -/
noncomputable def LaxMonadAlgebra.restrict :
    LaxMonadAlgebra H G S hSup hInf hTopH →o LaxMonadAlgebra F G S hSup hInf hTopF where
  toFun a :=
    let x := closureAlgRestrict (LaxSigmaTrans.restrict ι) hstrict
      ⟨a.1, (isLaxMonadAlgebra_iff hSup hInf hTopH a.1).mp a.2⟩
    ⟨x.1, (isLaxMonadAlgebra_iff hSup hInf hTopF _).mpr x.2⟩
  monotone' _ _ h := (LaxSigmaTrans.restrict ι).monotone h

@[simp] lemma LaxMonadAlgebra.restrict_val (a : LaxMonadAlgebra H G S hSup hInf hTopH) :
    (LaxMonadAlgebra.restrict hSup hInf hTopF hTopH ι hstrict a).1 =
      LaxSigmaTrans.restrict ι a.1 := by rfl

/-- Right extension on `laxMonad`-algebras lifting `laxRan`. -/
noncomputable def laxMonadAlgebraRan :
    LaxMonadAlgebra F G S hSup hInf hTopF →o LaxMonadAlgebra H G S hSup hInf hTopH where
  toFun a :=
    let x := closureAlgRightAdjoint (LaxSigmaTrans.restrict ι) hstrict
      (gc_laxRestrict_laxRan hSup ι) (le_laxMonad hSup hInf hTopH)
      ⟨a.1, (isLaxMonadAlgebra_iff hSup hInf hTopF a.1).mp a.2⟩
    ⟨x.1, (isLaxMonadAlgebra_iff hSup hInf hTopH _).mpr x.2⟩
  monotone' _ _ h := (laxRan hSup ι).monotone h

@[simp] lemma laxMonadAlgebraRan_val (a : LaxMonadAlgebra F G S hSup hInf hTopF) :
    (laxMonadAlgebraRan hSup hInf hTopF hTopH ι hstrict a).1 = laxRan hSup ι a.1 := by rfl
/-- `LaxMonadAlgebra.restrict ⊣ laxMonadAlgebraRan`. -/
theorem gc_laxMonadAlgebra_restrict_ran :
    GaloisConnection (LaxMonadAlgebra.restrict hSup hInf hTopF hTopH ι hstrict)
      (laxMonadAlgebraRan hSup hInf hTopF hTopH ι hstrict) :=
  fun x y ↦ gc_laxRestrict_laxRan hSup ι x.1 y.1
/-- Right extensions of `laxMonad`-algebras inherit properness from `laxRan`. -/
theorem isProperRightExtension_laxMonadAlgebraRan (a : LaxMonadAlgebra F G S hSup hInf hTopF)
    (hprop : IsProperRightExtension (LaxSigmaTrans.restrict ι) a.1 (laxRan hSup ι a.1)) :
    IsProperRightExtension (LaxMonadAlgebra.restrict hSup hInf hTopF hTopH ι hstrict) a
      (laxMonadAlgebraRan hSup hInf hTopF hTopH ι hstrict a) :=
  isProperRightExtension_iff.mpr
    ⟨isRightExtension_of_gc (gc_laxMonadAlgebra_restrict_ran hSup hInf hTopF hTopH ι hstrict) a,
      Subtype.ext (isProperRightExtension_iff.mp hprop).2⟩
/-- Right extensions of `laxMonad`-algebras inherit objectwiseness from `laxRan`. -/
theorem isObjectwiseRightExtension_laxMonadAlgebraRan (a : LaxMonadAlgebra F G S hSup hInf hTopF)
    (hobj : IsObjectwiseRightExtension ι a.1.app (laxRan hSup ι a.1).app) :
    IsObjectwiseRightExtension ι a.1.app
      (laxMonadAlgebraRan hSup hInf hTopF hTopH ι hstrict a).1.app := by
  simpa [laxMonadAlgebraRan_val] using hobj
end MonadAlgebraLifting

section ComonadCoalgebraLifting
variable (hSup : PreservesSupOn G S) (hInf : PreservesNonemptyInfOn G S)
variable (hTopF : HasColaxTop F G S) (hTopH : HasColaxTop H G S) (ι : StrictTrans F H)
variable (hstrict : ∀ σ : ColaxSigmaTrans H G S,
  ColaxSigmaTrans.restrict ι (colaxComonad hSup hInf hTopH σ) =
    colaxComonad hSup hInf hTopF (ColaxSigmaTrans.restrict ι σ))

/-- A strict morphism of `colaxComonad`s induces a restriction map on coalgebras. -/
noncomputable def ColaxComonadCoalgebra.restrict :
    ColaxComonadCoalgebra H G S hSup hInf hTopH →o
      ColaxComonadCoalgebra F G S hSup hInf hTopF where
  toFun c :=
    let x := interiorCoalgRestrict (ColaxSigmaTrans.restrict ι) hstrict
      ⟨c.1, (isColaxComonadCoalgebra_iff hSup hInf hTopH c.1).mp c.2⟩
    ⟨x.1, (isColaxComonadCoalgebra_iff hSup hInf hTopF _).mpr x.2⟩
  monotone' _ _ h := (ColaxSigmaTrans.restrict ι).monotone h

@[simp] lemma ColaxComonadCoalgebra.restrict_val
    (c : ColaxComonadCoalgebra H G S hSup hInf hTopH) :
    (ColaxComonadCoalgebra.restrict hSup hInf hTopF hTopH ι hstrict c).1 =
      ColaxSigmaTrans.restrict ι c.1 := by rfl

variable {L_colax : ColaxSigmaTrans F G S → ColaxSigmaTrans H G S}
variable (hgc_colax : GaloisConnection L_colax (ColaxSigmaTrans.restrict (G := G) (S := S) ι))

/-- Left extension on `colaxComonad`-coalgebras lifting `L_colax`. -/
noncomputable def colaxComonadCoalgebraLan :
    ColaxComonadCoalgebra F G S hSup hInf hTopF →o
      ColaxComonadCoalgebra H G S hSup hInf hTopH where
  toFun c :=
    let x := interiorCoalgLeftAdjoint (ColaxSigmaTrans.restrict ι) hstrict hgc_colax
      (colaxComonad_le hSup hInf hTopH)
      ⟨c.1, (isColaxComonadCoalgebra_iff hSup hInf hTopF c.1).mp c.2⟩
    ⟨x.1, (isColaxComonadCoalgebra_iff hSup hInf hTopH _).mpr x.2⟩
  monotone' _ _ h := hgc_colax.monotone_l h

@[simp] lemma colaxComonadCoalgebraLan_val (c : ColaxComonadCoalgebra F G S hSup hInf hTopF) :
    (colaxComonadCoalgebraLan hSup hInf hTopF hTopH ι hstrict hgc_colax c).1 = L_colax c.1 := by
  rfl
/-- `colaxComonadCoalgebraLan ⊣ ColaxComonadCoalgebra.restrict`. -/
theorem gc_colaxComonadCoalgebra_lan_restrict :
    GaloisConnection (colaxComonadCoalgebraLan hSup hInf hTopF hTopH ι hstrict hgc_colax)
      (ColaxComonadCoalgebra.restrict hSup hInf hTopF hTopH ι hstrict) :=
  fun y x ↦ hgc_colax y.1 x.1
/-- Left extensions of `colaxComonad`-coalgebras inherit properness from `L_colax`. -/
theorem isProperLeftExtension_colaxComonadCoalgebraLan
    (c : ColaxComonadCoalgebra F G S hSup hInf hTopF)
    (hprop : IsProperLeftExtension (ColaxSigmaTrans.restrict ι) c.1 (L_colax c.1)) :
    IsProperLeftExtension (ColaxComonadCoalgebra.restrict hSup hInf hTopF hTopH ι hstrict) c
      (colaxComonadCoalgebraLan hSup hInf hTopF hTopH ι hstrict hgc_colax c) :=
  isProperLeftExtension_iff.mpr
    ⟨isLeftExtension_of_gc
        (gc_colaxComonadCoalgebra_lan_restrict hSup hInf hTopF hTopH ι hstrict hgc_colax) c,
      Subtype.ext (isProperLeftExtension_iff.mp hprop).2⟩
/-- Left extensions of `colaxComonad`-coalgebras inherit objectwiseness from `L_colax`. -/
theorem isObjectwiseLeftExtension_colaxComonadCoalgebraLan
    (c : ColaxComonadCoalgebra F G S hSup hInf hTopF)
    (hobj : IsObjectwiseLeftExtension ι c.1.app (L_colax c.1).app) :
    IsObjectwiseLeftExtension ι c.1.app
      (colaxComonadCoalgebraLan hSup hInf hTopF hTopH ι hstrict hgc_colax c).1.app := by
  simpa [colaxComonadCoalgebraLan_val] using hobj
end ComonadCoalgebraLifting

section StrictRightExtensions
variable (hSup : PreservesSupOn G S) (hInf : PreservesNonemptyInfOn G S)
variable (hTopF : HasColaxTop F G S) (hTopH : HasColaxTop H G S)
variable (hsF : SatisfiesStrictness (F := F) (G := G) (S := S) hInf hTopF)
variable (hsH : SatisfiesStrictness (F := H) (G := G) (S := S) hInf hTopH)
variable (ι : StrictTrans F H)
variable (hcomm : ∀ l : LaxSigmaTrans H G S,
  ColaxSigmaTrans.restrict ι (laxBar hInf hTopH l) =
    laxBar hInf hTopF (LaxSigmaTrans.restrict ι l))
include hsF hsH hcomm in
/-- Under strictness, commutation of `laxBar` with restriction gives a strict morphism of
`laxMonad`s. -/
theorem restrict_laxMonad_of_restrict_laxBar (l : LaxSigmaTrans H G S) :
    LaxSigmaTrans.restrict ι (laxMonad hSup hInf hTopH l) =
      laxMonad hSup hInf hTopF (LaxSigmaTrans.restrict ι l) := by
  have hsc : StrictPosetTrans.restrict ι (strictifyLax hInf hTopH hsH l) =
      strictifyLax hInf hTopF hsF (LaxSigmaTrans.restrict ι l) := by
    apply StrictPosetTrans.toColax_injective (S := S)
    rw [StrictPosetTrans.toColax_restrict, toColax_strictifyLax, toColax_strictifyLax]
    exact hcomm l
  rw [laxMonad_apply, laxMonad_apply, ← toColax_strictifyLax hInf hTopH hsH l,
    ← toColax_strictifyLax hInf hTopF hsF _, colaxUnder_toColax, colaxUnder_toColax,
    ← StrictPosetTrans.toLax_restrict, hsc]
/-- Right extension `strictRan : [F, G]_s → [H, G]_s` of strict transformations. -/
noncomputable def strictRan : StrictPosetTrans F G →o StrictPosetTrans H G where
  toFun τ :=
    have hmonad := restrict_laxMonad_of_restrict_laxBar hSup hInf hTopF hTopH hsF hsH ι hcomm
    have halg : IsLaxMonadAlgebra hSup hInf hTopH (laxRan hSup ι (StrictPosetTrans.toLax S τ)) :=
      (laxMonadAlgebraRan hSup hInf hTopF hTopH ι hmonad
        ⟨StrictPosetTrans.toLax S τ,
          (isLaxMonadAlgebra_iff hSup hInf hTopF _).mpr (laxMonad_toLax hSup hInf hTopF τ)⟩).2
    have h2 : ∀ l : LaxSigmaTrans H G S, IsLaxMonadAlgebra hSup hInf hTopH l ↔ IsStrictLax l :=
      ((strictness_tfae hSup hInf hTopH).out 1 2).mp ((satisfiesStrictness_iff hInf hTopH).mp hsH)
    (laxRan hSup ι (StrictPosetTrans.toLax S τ)).toStrict ((h2 _).mp halg)
  monotone' _ _ h := StrictPosetTrans.le_iff.mpr fun A x ↦ by
    simp only [LaxSigmaTrans.toStrict_app_obj]
    exact LaxSigmaTrans.le_iff.mp
      ((laxRan hSup ι).monotone (StrictPosetTrans.toLax_le_iff.mpr h)) A x
@[simp] lemma toLax_strictRan (τ : StrictPosetTrans F G) :
    StrictPosetTrans.toLax S (strictRan hSup hInf hTopF hTopH hsF hsH ι hcomm τ) =
      laxRan hSup ι (StrictPosetTrans.toLax S τ) := LaxSigmaTrans.toLax_toStrict _ _
/-- `StrictPosetTrans.restrict ι ⊣ strictRan`. -/
theorem gc_strictRestrict_strictRan :
    GaloisConnection (StrictPosetTrans.restrict (G := G) ι)
      (strictRan hSup hInf hTopF hTopH hsF hsH ι hcomm) := fun _ τ ↦ by
  rw [← StrictPosetTrans.toLax_le_iff (S := S), StrictPosetTrans.toLax_restrict,
    gc_laxRestrict_laxRan hSup ι, ← toLax_strictRan hSup hInf hTopF hTopH hsF hsH ι hcomm τ,
    StrictPosetTrans.toLax_le_iff]
/-- `strictRan` produces right extensions of strict transformations. -/
theorem isRightExtension_strictRan (τ : StrictPosetTrans F G) :
    IsRightExtension (StrictPosetTrans.restrict ι) τ
      (strictRan hSup hInf hTopF hTopH hsF hsH ι hcomm τ) :=
  isRightExtension_of_gc (gc_strictRestrict_strictRan hSup hInf hTopF hTopH hsF hsH ι hcomm) τ
/-- Right extensions of strict transformations inherit properness from `laxRan`. -/
theorem isProperRightExtension_strictRan (τ : StrictPosetTrans F G)
    (hprop : IsProperRightExtension (LaxSigmaTrans.restrict ι) (StrictPosetTrans.toLax S τ)
      (laxRan hSup ι (StrictPosetTrans.toLax S τ))) :
    IsProperRightExtension (StrictPosetTrans.restrict ι) τ
      (strictRan hSup hInf hTopF hTopH hsF hsH ι hcomm τ) := by
  refine isProperRightExtension_iff.mpr
    ⟨isRightExtension_strictRan hSup hInf hTopF hTopH hsF hsH ι hcomm τ,
      StrictPosetTrans.toLax_injective (S := S) ?_⟩
  rw [StrictPosetTrans.toLax_restrict, toLax_strictRan]
  exact (isProperRightExtension_iff.mp hprop).2
/-- Right extensions of strict transformations inherit objectwiseness from `laxRan`. -/
theorem isObjectwiseRightExtension_strictRan (τ : StrictPosetTrans F G)
    (hobj : IsObjectwiseRightExtension ι (StrictPosetTrans.toLax S τ).app
      (laxRan hSup ι (StrictPosetTrans.toLax S τ)).app) :
    IsObjectwiseRightExtension ι τ.app (strictRan hSup hInf hTopF hTopH hsF hsH ι hcomm τ).app :=
  transfer_objectwise_right (StrictPosetTrans.toLax_app_obj τ)
    (fun A y ↦ (congrArg (fun l : LaxSigmaTrans H G S ↦ (l.app A).obj y)
      (toLax_strictRan hSup hInf hTopF hTopH hsF hsH ι hcomm τ)).symm.trans
      (StrictPosetTrans.toLax_app_obj _ A y)) hobj
end StrictRightExtensions

section StrictLeftExtensions
variable (hSup : PreservesSupOn G S) (hInf : PreservesNonemptyInfOn G S)
variable (hTopF : HasColaxTop F G S) (hTopH : HasColaxTop H G S)
variable (hsF : SatisfiesStrictness (F := F) (G := G) (S := S) hInf hTopF)
variable (hsH : SatisfiesStrictness (F := H) (G := G) (S := S) hInf hTopH)
variable (ι : StrictTrans F H)
variable (hcomm : ∀ σ : ColaxSigmaTrans H G S,
  LaxSigmaTrans.restrict ι (colaxUnder hSup σ) =
    colaxUnder hSup (ColaxSigmaTrans.restrict ι σ))
include hsF hsH hcomm in
/-- Under strictness, commutation of `colaxUnder` with restriction gives a strict morphism of
`colaxComonad`s. -/
theorem restrict_colaxComonad_of_restrict_colaxUnder (σ : ColaxSigmaTrans H G S) :
    ColaxSigmaTrans.restrict ι (colaxComonad hSup hInf hTopH σ) =
      colaxComonad hSup hInf hTopF (ColaxSigmaTrans.restrict ι σ) := by
  have hsc : StrictPosetTrans.restrict ι (strictifyColax hInf hTopH hsH hSup σ) =
      strictifyColax hInf hTopF hsF hSup (ColaxSigmaTrans.restrict ι σ) := by
    apply StrictPosetTrans.toLax_injective (S := S)
    rw [StrictPosetTrans.toLax_restrict, toLax_strictifyColax, toLax_strictifyColax]
    exact hcomm σ
  rw [colaxComonad_apply, colaxComonad_apply, ← toLax_strictifyColax hInf hTopH hsH hSup σ,
    ← toLax_strictifyColax hInf hTopF hsF hSup _, laxBar_toLax, laxBar_toLax,
    ← StrictPosetTrans.toColax_restrict, hsc]
variable {L_colax : ColaxSigmaTrans F G S → ColaxSigmaTrans H G S}
variable (hgc_colax : GaloisConnection L_colax (ColaxSigmaTrans.restrict (G := G) (S := S) ι))
/-- Left extension `strictLan : [F, G]_s → [H, G]_s` of strict transformations. -/
noncomputable def strictLan : StrictPosetTrans F G →o StrictPosetTrans H G where
  toFun τ :=
    have hcomonad :=
      restrict_colaxComonad_of_restrict_colaxUnder hSup hInf hTopF hTopH hsF hsH ι hcomm
    have hcoalg :
        IsColaxComonadCoalgebra hSup hInf hTopH (L_colax (StrictPosetTrans.toColax S τ)) :=
      (colaxComonadCoalgebraLan hSup hInf hTopF hTopH ι hcomonad hgc_colax
        ⟨StrictPosetTrans.toColax S τ,
          (isColaxComonadCoalgebra_iff hSup hInf hTopF _).mpr
            (colaxComonad_toColax hSup hInf hTopF τ)⟩).2
    have h4 : ∀ σ : ColaxSigmaTrans H G S,
        IsColaxComonadCoalgebra hSup hInf hTopH σ ↔ IsStrictColax σ :=
      ((strictness_tfae hSup hInf hTopH).out 1 4).mp ((satisfiesStrictness_iff hInf hTopH).mp hsH)
    (L_colax (StrictPosetTrans.toColax S τ)).toStrict ((h4 _).mp hcoalg)
  monotone' _ _ h := StrictPosetTrans.le_iff.mpr fun A x ↦ by
    simp only [ColaxSigmaTrans.toStrict_app_obj]
    exact ColaxSigmaTrans.le_iff.mp
      (hgc_colax.monotone_l (StrictPosetTrans.toColax_le_iff.mpr h)) A x
@[simp] lemma toColax_strictLan (τ : StrictPosetTrans F G) :
    StrictPosetTrans.toColax S (strictLan hSup hInf hTopF hTopH hsF hsH ι hcomm hgc_colax τ) =
      L_colax (StrictPosetTrans.toColax S τ) := ColaxSigmaTrans.toColax_toStrict _ _
/-- `strictLan ⊣ StrictPosetTrans.restrict ι`. -/
theorem gc_strictLan_strictRestrict :
    GaloisConnection (strictLan hSup hInf hTopF hTopH hsF hsH ι hcomm hgc_colax)
      (StrictPosetTrans.restrict (G := G) ι) := fun _ _ ↦ by
  rw [← StrictPosetTrans.toColax_le_iff (S := S), toColax_strictLan, hgc_colax,
    ← StrictPosetTrans.toColax_restrict, StrictPosetTrans.toColax_le_iff]
/-- `strictLan` produces left extensions of strict transformations. -/
theorem isLeftExtension_strictLan (τ : StrictPosetTrans F G) :
    IsLeftExtension (StrictPosetTrans.restrict ι) τ
      (strictLan hSup hInf hTopF hTopH hsF hsH ι hcomm hgc_colax τ) :=
  isLeftExtension_of_gc
    (gc_strictLan_strictRestrict hSup hInf hTopF hTopH hsF hsH ι hcomm hgc_colax) τ
/-- Left extensions of strict transformations inherit properness from `L_colax`. -/
theorem isProperLeftExtension_strictLan (τ : StrictPosetTrans F G)
    (hprop : IsProperLeftExtension (ColaxSigmaTrans.restrict ι) (StrictPosetTrans.toColax S τ)
      (L_colax (StrictPosetTrans.toColax S τ))) :
    IsProperLeftExtension (StrictPosetTrans.restrict ι) τ
      (strictLan hSup hInf hTopF hTopH hsF hsH ι hcomm hgc_colax τ) := by
  refine isProperLeftExtension_iff.mpr
    ⟨isLeftExtension_strictLan hSup hInf hTopF hTopH hsF hsH ι hcomm hgc_colax τ,
      StrictPosetTrans.toColax_injective (S := S) ?_⟩
  rw [StrictPosetTrans.toColax_restrict, toColax_strictLan]
  exact (isProperLeftExtension_iff.mp hprop).2
/-- Left extensions of strict transformations inherit objectwiseness from `L_colax`. -/
theorem isObjectwiseLeftExtension_strictLan (τ : StrictPosetTrans F G)
    (hobj : IsObjectwiseLeftExtension ι (StrictPosetTrans.toColax S τ).app
      (L_colax (StrictPosetTrans.toColax S τ)).app) :
    IsObjectwiseLeftExtension ι τ.app
      (strictLan hSup hInf hTopF hTopH hsF hsH ι hcomm hgc_colax τ).app :=
  transfer_objectwise_left (StrictPosetTrans.toColax_app_obj τ)
    (fun A y ↦ (congrArg (fun σ : ColaxSigmaTrans H G S ↦ (σ.app A).obj y)
      (toColax_strictLan hSup hInf hTopF hTopH hsF hsH ι hcomm hgc_colax τ)).symm.trans
      (StrictPosetTrans.toColax_app_obj _ A y)) hobj
end StrictLeftExtensions

end CompleteFiberInheritance

/-- Pointwise equivalence of properness for strict transformations. -/
theorem strict_isProperLeftExtension_iff_isProperRightExtension (ι : StrictTrans F H)
    {τ : StrictPosetTrans F G} {l u : StrictPosetTrans H G}
    (hL : IsLeftExtension (StrictPosetTrans.restrict ι) τ l)
    (hR : IsRightExtension (StrictPosetTrans.restrict ι) τ u) :
    IsProperLeftExtension (StrictPosetTrans.restrict ι) τ l ↔
      IsProperRightExtension (StrictPosetTrans.restrict ι) τ u :=
  isProperLeftExtension_iff_isProperRightExtension hL hR

/-- If `StrictPosetTrans.restrict ι` has both a left and a right adjoint, then all left extensions
are proper iff all right extensions are proper. -/
theorem strict_proper_leftExtension_iff_proper_rightExtension (ι : StrictTrans F H)
    {L R : StrictPosetTrans F G → StrictPosetTrans H G}
    (hL : GaloisConnection L (StrictPosetTrans.restrict (G := G) ι))
    (hR : GaloisConnection (StrictPosetTrans.restrict (G := G) ι) R) :
    (∀ τ : StrictPosetTrans F G, IsProperLeftExtension (StrictPosetTrans.restrict ι) τ (L τ)) ↔
      ∀ τ : StrictPosetTrans F G, IsProperRightExtension (StrictPosetTrans.restrict ι) τ (R τ) :=
  proper_leftExtension_iff_proper_rightExtension_of_gc hL hR

end InheritanceAndStrictExtensions

section ExtensionFormulas

variable {C : Type u} [Bicategory.{w, v} C] [Bicategory.Strict C]
variable {F H : StrictPseudofunctor C Cat.{v₁, u₁}}
variable {G : StrictPosetFunctor.{w, v, u, u₂} C}
variable {S : MorphismSet C}

/-- Commuting left-adjoint condition `(ι2)` on a morphism set `S`. -/
def HasCommutingLeftAdjointsOn (ι : StrictTrans F H) (S : MorphismSet C) : Prop :=
  ∀ {A B : C} {f : A ⟶ B}, S f →
    ∃ (Ff_star : F.obj B ⥤ F.obj A) (Hf_star : H.obj B ⥤ H.obj A),
      Nonempty (Ff_star ⊣ (F.map f).toFunctor) ∧
      Nonempty (Hf_star ⊣ (H.map f).toFunctor) ∧
      Ff_star ⋙ (ι.app A).toFunctor = (ι.app B).toFunctor ⋙ Hf_star

lemma hasCommutingLeftAdjointsOn_iff (ι : StrictTrans F H) (S : MorphismSet C) :
    HasCommutingLeftAdjointsOn ι S ↔
      ∀ {A B : C} {f : A ⟶ B}, S f →
        ∃ (Ff_star : F.obj B ⥤ F.obj A) (Hf_star : H.obj B ⥤ H.obj A),
          Nonempty (Ff_star ⊣ (F.map f).toFunctor) ∧
          Nonempty (Hf_star ⊣ (H.map f).toFunctor) ∧
          Ff_star ⋙ (ι.app A).toFunctor = (ι.app B).toFunctor ⋙ Hf_star := Iff.rfl

private def adjunctionOfGaloisConnection {P Q : Type u₁} [PartialOrder P] [PartialOrder Q]
    {l : P →o Q} {r : Q →o P} (hgc : GaloisConnection l r) : l.toFunctor ⊣ r.toFunctor :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun x y ↦
        { toFun := fun u ↦ homOfLE ((hgc x y).mp (leOfHom u))
          invFun := fun v ↦ homOfLE ((hgc x y).mpr (leOfHom v))
          left_inv := fun _ ↦ Subsingleton.elim _ _
          right_inv := fun _ ↦ Subsingleton.elim _ _ }
      homEquiv_naturality_left_symm := fun _ _ ↦ Subsingleton.elim _ _
      homEquiv_naturality_right := fun _ _ ↦ Subsingleton.elim _ _ }

/-- Construct `HasCommutingLeftAdjointsOn` for poset-valued strict 2-functors from fiberwise
Galois connections commuting with `app`. -/
theorem hasCommutingLeftAdjointsOn_ofPoset {F' H' : StrictPosetFunctor.{w, v, u, u₁} C}
    (app : ∀ A : C, F'.obj A →o H'.obj A)
    (nat : ∀ {A B : C} (f : A ⟶ B) (x : F'.obj A), H'.map f (app A x) = app B (F'.map f x))
    (hAdj : ∀ {A B : C} {f : A ⟶ B}, S f →
      ∃ (lF : F'.obj B →o F'.obj A) (lH : H'.obj B →o H'.obj A),
        GaloisConnection lF (F'.map f) ∧ GaloisConnection lH (H'.map f) ∧
        ∀ b : F'.obj B, app A (lF b) = lH (app B b)) :
    HasCommutingLeftAdjointsOn (StrictTrans.ofPoset app nat) S := by
  intro A B f hf
  obtain ⟨lF, lH, hgcF, hgcH, hcomm⟩ := hAdj hf
  refine ⟨lF.toFunctor, lH.toFunctor,
    ⟨adjunctionOfGaloisConnection (P := F'.obj B) (Q := F'.obj A) hgcF⟩,
    ⟨adjunctionOfGaloisConnection (P := H'.obj B) (Q := H'.obj A) hgcH⟩, ?_⟩
  refine CategoryTheory.Functor.ext (fun b ↦ ?_) fun _ _ _ ↦ StrictPosetFunctor.catOf_hom_eq _ _
  let b' : F'.obj B := b
  change ((StrictTrans.ofPoset app nat).app A).toFunctor.obj (lF b') =
    lH (((StrictTrans.ofPoset app nat).app B).toFunctor.obj b')
  rw [StrictTrans.ofPoset_app_obj, StrictTrans.ofPoset_app_obj]; exact hcomm b'

private lemma iSup_map_eq_pointwiseLan [HasCompleteFibers G] (ι : StrictTrans F H)
    {A B : C} (f : A ⟶ B) (τB : F.obj B ⥤ G.obj B)
    (Ff_star : F.obj B ⥤ F.obj A) (Hf_star : H.obj B ⥤ H.obj A)
    (adjF : Ff_star ⊣ (F.map f).toFunctor) (adjH : Hf_star ⊣ (H.map f).toFunctor)
    (hcomm : Ff_star ⋙ (ι.app A).toFunctor = (ι.app B).toFunctor ⋙ Hf_star) (x : H.obj A) :
    (⨆ (a : F.obj A) (_ : (ι.app A).toFunctor.obj a ⟶ x),
      τB.obj ((F.map f).toFunctor.obj a)) =
      (pointwiseLan (ι.app B).toFunctor τB).obj ((H.map f).toFunctor.obj x) := by
  rw [pointwiseLan_obj]
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun a u ↦ le_iSup₂_of_le ((F.map f).toFunctor.obj a)
      (eqToHom (ι.naturality_obj f a).symm ≫ (H.map f).toFunctor.map u) le_rfl
  · refine iSup₂_le fun b w ↦ ?_
    have u : (ι.app A).toFunctor.obj (Ff_star.obj b) ⟶ x :=
      eqToHom (congrArg (fun K : F.obj B ⥤ H.obj A ↦ K.obj b) hcomm) ≫ (adjH.homEquiv _ _).symm w
    exact (leOfHom (τB.map (adjF.unit.app b))).trans (le_iSup₂_of_le (Ff_star.obj b) u le_rfl)

section PointwiseLanSigma
variable [HasCompleteFibers G] (hSup : PreservesSupOn G S)
variable (ι : StrictTrans F H) (hAdj : HasCommutingLeftAdjointsOn ι S)

/-- Objectwise left Kan extension map `[F, G]^S → [H, G]^S` under commuting left adjoints. -/
noncomputable def pointwiseLanSigma : SigmaTrans F G S →o SigmaTrans H G S where
  toFun τ :=
    { app := fun A ↦ pointwiseLan (ι.app A).toFunctor (τ.app A)
      strict_mem := fun {A B f} hf x ↦ by
        obtain ⟨Ff_star, Hf_star, ⟨adjF⟩, ⟨adjH⟩, hcomm⟩ := hAdj hf
        rw [pointwiseLan_obj,
          hSup.map_iSup hf (fun s ↦ isLUB_sSup (s := s)) (fun s ↦ isLUB_sSup (s := s))]
        have hinner :
            (⨆ a : F.obj A, G.map f (⨆ (_ : (ι.app A).toFunctor.obj a ⟶ x), (τ.app A).obj a)) =
              ⨆ (a : F.obj A) (_ : (ι.app A).toFunctor.obj a ⟶ x),
                (τ.app B).obj ((F.map f).toFunctor.obj a) :=
          iSup_congr fun a ↦ by
            rw [hSup.map_iSup hf (fun s ↦ isLUB_sSup (s := s)) (fun s ↦ isLUB_sSup (s := s))]
            exact iSup_congr fun _ ↦ τ.strict_mem hf a
        rw [hinner]
        exact iSup_map_eq_pointwiseLan ι f (τ.app B) Ff_star Hf_star adjF adjH hcomm x }
  monotone' _ _ h := SigmaTrans.le_iff.mpr fun A y ↦ by
    change (pointwiseLan (ι.app A).toFunctor _).obj y ≤ (pointwiseLan (ι.app A).toFunctor _).obj y
    rw [pointwiseLan_obj, pointwiseLan_obj]
    exact iSup₂_le fun a u ↦ (SigmaTrans.le_iff.mp h A a).trans (le_iSup₂_of_le a u le_rfl)

@[simp] lemma pointwiseLanSigma_app (τ : SigmaTrans F G S) (A : C) :
    (pointwiseLanSigma hSup ι hAdj τ).app A = pointwiseLan (ι.app A).toFunctor (τ.app A) := by rfl
/-- `pointwiseLanSigma hSup ι hAdj τ` is objectwise the left Kan extension of `τ` along `ι`. -/
theorem isObjectwiseLeftExtension_pointwiseLanSigma (τ : SigmaTrans F G S) :
    IsObjectwiseLeftExtension ι τ.app (pointwiseLanSigma hSup ι hAdj τ).app := fun _ ↦ rfl
/-- `pointwiseLanSigma hSup ι hAdj τ` is the left extension of `τ` along `ι` in `[F, G]^S`. -/
theorem isLeftExtension_pointwiseLanSigma (τ : SigmaTrans F G S) :
    IsLeftExtension (SigmaTrans.restrict ι) τ (pointwiseLanSigma hSup ι hAdj τ) :=
  (isObjectwiseLeftExtension_pointwiseLanSigma hSup ι hAdj τ).isLeftExtension_sigma
/-- `pointwiseLanSigma hSup ι hAdj ⊣ SigmaTrans.restrict ι`. -/
theorem gc_pointwiseLanSigma_restrict :
    GaloisConnection (pointwiseLanSigma hSup ι hAdj) (SigmaTrans.restrict (G := G) (S := S) ι) :=
  (galoisConnection_iff_isLeftExtension _ _).mpr (isLeftExtension_pointwiseLanSigma hSup ι hAdj)
/-- When `G` also preserves meets on `S`, `sigmaLan` coincides with `pointwiseLanSigma`. -/
theorem sigmaLan_eq_pointwiseLanSigma (hInf : PreservesInfOn G S) (τ : SigmaTrans F G S) :
    sigmaLan hInf ι τ = pointwiseLanSigma hSup ι hAdj τ :=
  leftExtension_eq_of_gc (gc_pointwiseLanSigma_restrict hSup ι hAdj)
    (isLeftExtension_sigmaLan hInf ι τ)
include hSup hAdj in
/-- Left extensions `sigmaLan` of general `S`-transformations along `ι` are objectwise. -/
theorem isObjectwiseLeftExtension_sigmaLan (hInf : PreservesInfOn G S) (τ : SigmaTrans F G S) :
    IsObjectwiseLeftExtension ι τ.app (sigmaLan hInf ι τ).app := by
  rw [sigmaLan_eq_pointwiseLanSigma hSup ι hAdj hInf τ]
  exact isObjectwiseLeftExtension_pointwiseLanSigma hSup ι hAdj τ
end PointwiseLanSigma

/-- A category `J` is `κ`-directed if every family of objects in `J` indexed by a type of
cardinality `< κ` has a common target object in `J`. -/
def IsKappaDirectedCategory (J : Type u') [Category.{v'} J] (κ : Cardinal.{u₂}) : Prop :=
  ∀ (I : Type u₂), Cardinal.mk I < κ → ∀ c : I → J, ∃ d : J, ∀ i : I, Nonempty (c i ⟶ d)

lemma isKappaDirectedCategory_iff (J : Type u') [Category.{v'} J] (κ : Cardinal.{u₂}) :
    IsKappaDirectedCategory J κ ↔
      ∀ (I : Type u₂), Cardinal.mk I < κ → ∀ c : I → J, ∃ d : J, ∀ i : I, Nonempty (c i ⟶ d) :=
  Iff.rfl

/-- For `κ = ℵ₀`, `J` is `ℵ₀`-directed iff `J` is nonempty and every pair has a common target. -/
theorem isKappaDirectedCategory_aleph0_iff (J : Type u') [Category.{v'} J] :
    IsKappaDirectedCategory J Cardinal.aleph0.{u₂} ↔
      Nonempty J ∧ ∀ a b : J, ∃ d : J, Nonempty (a ⟶ d) ∧ Nonempty (b ⟶ d) := by
  constructor
  · intro h
    refine ⟨?_, fun a b ↦ ?_⟩
    · obtain ⟨d, _⟩ := h PEmpty (by simp [Cardinal.aleph0_pos]) PEmpty.elim; exact ⟨d⟩
    · obtain ⟨d, hd⟩ := h (ULift.{u₂} Bool) (by simp) fun t ↦ if t.down then a else b
      exact ⟨d, hd ⟨true⟩, hd ⟨false⟩⟩
  · rintro ⟨⟨d₀⟩, hpair⟩ I hI c
    have : Finite I := Cardinal.lt_aleph0_iff_finite.mp hI
    classical
    have : Fintype I := Fintype.ofFinite I
    suffices ∀ t : Finset I, ∃ d : J, ∀ i ∈ t, Nonempty (c i ⟶ d) by
      obtain ⟨d, hd⟩ := this Finset.univ; exact ⟨d, fun i ↦ hd i (Finset.mem_univ i)⟩
    intro t
    induction t using Finset.induction with
    | empty => exact ⟨d₀, fun _ hi ↦ False.elim (Finset.notMem_empty _ hi)⟩
    | @insert a t' _ ih =>
      obtain ⟨d, hd⟩ := ih; obtain ⟨e, ⟨ha⟩, ⟨hde⟩⟩ := hpair (c a) d
      refine ⟨e, fun i hi ↦ ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | hi'
      · exact ⟨ha⟩
      · obtain ⟨hi_d⟩ := hd i hi'; exact ⟨hi_d ≫ hde⟩

/-- Bridge lemma: for poset-valued strict 2-functors, `CostructuredArrow ι_A x` is `κ`-directed
iff the poset slice `{ a : F'.obj A | app A a ≤ x }` is `κ`-directed. -/
theorem isKappaDirectedCategory_costructuredArrow_ofPoset_iff
    {F' H' : StrictPosetFunctor.{w, v, u, u₁} C}
    (app : ∀ A : C, F'.obj A →o H'.obj A)
    (nat : ∀ {A B : C} (f : A ⟶ B) (x : F'.obj A), H'.map f (app A x) = app B (F'.map f x))
    (A : C) (x : H'.obj A) (κ : Cardinal.{u₁}) :
    IsKappaDirectedCategory
        (CostructuredArrow ((StrictTrans.ofPoset app nat).app A).toFunctor
          (show H'.toStrictPseudofunctor.obj A from x)) κ ↔
      IsKappaDirected κ { a : F'.obj A | app A a ≤ x } := by
  rw [isKappaDirectedCategory_iff, isKappaDirected_iff]
  let x' : H'.toStrictPseudofunctor.obj A := x
  have hobj : ∀ a : F'.obj A,
      (show H'.obj A from ((StrictTrans.ofPoset app nat).app A).toFunctor.obj a) = app A a :=
    fun a ↦ StrictTrans.ofPoset_app_obj app nat A a
  let mkArr : ∀ (a : F'.obj A), app A a ≤ x →
      CostructuredArrow ((StrictTrans.ofPoset app nat).app A).toFunctor x' := fun a ha ↦
    CostructuredArrow.mk (Y := (show F'.toStrictPseudofunctor.obj A from a))
      (@homOfLE (H'.obj A) _ _ _ ((hobj a).le.trans ha))
  have ofArr : ∀ c : CostructuredArrow ((StrictTrans.ofPoset app nat).app A).toFunctor x',
      app A (show F'.obj A from c.left) ≤ x := fun c ↦
    (hobj c.left).symm.le.trans (@leOfHom (H'.obj A) _ _ _ c.hom)
  constructor
  · intro h I hI f hf
    obtain ⟨d, hd⟩ := h I hI (fun i ↦ mkArr (f i) (hf i))
    exact ⟨d.left, ofArr d, fun i ↦ let ⟨m⟩ := hd i; @leOfHom (F'.obj A) _ _ _ m.left⟩
  · intro h I hI c
    obtain ⟨a, ha, hle⟩ := h I hI (fun i ↦ (c i).left) (fun i ↦ ofArr (c i))
    refine ⟨mkArr a ha, fun i ↦ ⟨CostructuredArrow.homMk (@homOfLE (F'.obj A) _ _ _ (hle i)) ?_⟩⟩
    exact StrictPosetFunctor.catOf_hom_eq _ _

private lemma map_pointwiseLan_eq_iSup [HasCompleteFibers G] (ι : StrictTrans F H)
    {κ : Cardinal.{u₂}} {A B : C} (f : A ⟶ B) (σA : F.obj A ⥤ G.obj A) (x : H.obj A)
    (hG1 : PreservesKappaDirectedSup κ (G.map f))
    (hι1 : IsKappaDirectedCategory (CostructuredArrow (ι.app A).toFunctor x) κ) :
    G.map f ((pointwiseLan (ι.app A).toFunctor σA).obj x) =
      ⨆ (a : F.obj A) (_ : (ι.app A).toFunctor.obj a ⟶ x), G.map f (σA.obj a) := by
  let D : Set (G.obj A) :=
    Set.range fun c : CostructuredArrow (ι.app A).toFunctor x ↦ σA.obj c.left
  have hD_sup : (pointwiseLan (ι.app A).toFunctor σA).obj x = sSup D := by
    rw [pointwiseLan_obj]
    refine le_antisymm (iSup₂_le fun a u ↦ le_sSup ⟨CostructuredArrow.mk u, rfl⟩) (sSup_le ?_)
    rintro _ ⟨c, rfl⟩; exact le_iSup₂_of_le c.left c.hom le_rfl
  have hD_dir : IsKappaDirected κ D := isKappaDirected_iff.mpr fun I hI g hg ↦ by
    let c : I → CostructuredArrow (ι.app A).toFunctor x := fun i ↦ Classical.choose (hg i)
    obtain ⟨d, hd⟩ := hι1 I hI c
    refine ⟨σA.obj d.left, ⟨d, rfl⟩, fun i ↦ ?_⟩
    obtain ⟨m⟩ := hd i; rw [← Classical.choose_spec (hg i)]; exact leOfHom (σA.map m.left)
  rw [hD_sup, preservesKappaDirectedSup_iff.mp hG1 D hD_dir]
  refine le_antisymm (sSup_le ?_)
    (iSup₂_le fun a u ↦ le_sSup ⟨σA.obj a, ⟨CostructuredArrow.mk u, rfl⟩, rfl⟩)
  rintro _ ⟨_, ⟨c, rfl⟩, rfl⟩; exact le_iSup₂_of_le c.left c.hom le_rfl

section PointwiseLanColax
variable [HasCompleteFibers G] (ι : StrictTrans F H) {κ : Cardinal.{u₂}}
variable (hG1 : ∀ {A B : C} (f : A ⟶ B), PreservesKappaDirectedSup κ (G.map f))
variable (hι1 : ∀ (A : C) (x : H.obj A),
  IsKappaDirectedCategory (CostructuredArrow (ι.app A).toFunctor x) κ)
variable (hι2 : HasCommutingLeftAdjointsOn ι S)

/-- Objectwise left Kan extension map `[F, G]_c^S → [H, G]_c^S` under `(G1)`, `(ι1)`, `(ι2)`. -/
noncomputable def pointwiseLanColax : ColaxSigmaTrans F G S →o ColaxSigmaTrans H G S where
  toFun σ :=
    { app := fun A ↦ pointwiseLan (ι.app A).toFunctor (σ.app A)
      strict_mem := fun {A B f} hf x ↦ by
        obtain ⟨Ff_star, Hf_star, ⟨adjF⟩, ⟨adjH⟩, hcomm⟩ := hι2 hf
        rw [map_pointwiseLan_eq_iSup ι f (σ.app A) x (hG1 f) (hι1 A x)]
        have hstr :
            (⨆ (a : F.obj A) (_ : (ι.app A).toFunctor.obj a ⟶ x),
              G.map f ((σ.app A).obj a)) =
              ⨆ (a : F.obj A) (_ : (ι.app A).toFunctor.obj a ⟶ x),
                (σ.app B).obj ((F.map f).toFunctor.obj a) :=
          iSup_congr fun a ↦ iSup_congr fun _ ↦ σ.strict_mem hf a
        rw [hstr]
        exact iSup_map_eq_pointwiseLan ι f (σ.app B) Ff_star Hf_star adjF adjH hcomm x
      colax := fun {A B} f x ↦ by
        rw [map_pointwiseLan_eq_iSup ι f (σ.app A) x (hG1 f) (hι1 A x), pointwiseLan_obj]
        refine iSup₂_le fun a u ↦ (σ.colax f a).trans ?_
        exact le_iSup₂_of_le ((F.map f).toFunctor.obj a)
          (eqToHom (ι.naturality_obj f a).symm ≫ (H.map f).toFunctor.map u) le_rfl }
  monotone' _ _ h := ColaxSigmaTrans.le_iff.mpr fun A y ↦ by
    change (pointwiseLan (ι.app A).toFunctor _).obj y ≤ (pointwiseLan (ι.app A).toFunctor _).obj y
    rw [pointwiseLan_obj, pointwiseLan_obj]
    exact iSup₂_le fun a u ↦ (ColaxSigmaTrans.le_iff.mp h A a).trans (le_iSup₂_of_le a u le_rfl)

@[simp] lemma pointwiseLanColax_app (σ : ColaxSigmaTrans F G S) (A : C) :
    (pointwiseLanColax ι hG1 hι1 hι2 σ).app A = pointwiseLan (ι.app A).toFunctor (σ.app A) := by
  rfl
/-- `pointwiseLanColax ι hG1 hι1 hι2 σ` is objectwise the left Kan extension of `σ` along `ι`. -/
theorem isObjectwiseLeftExtension_pointwiseLanColax (σ : ColaxSigmaTrans F G S) :
    IsObjectwiseLeftExtension ι σ.app (pointwiseLanColax ι hG1 hι1 hι2 σ).app := fun _ ↦ rfl
/-- `pointwiseLanColax ι hG1 hι1 hι2 σ` is the left extension of `σ` along `ι` in `[F, G]_c^S`. -/
theorem isLeftExtension_pointwiseLanColax (σ : ColaxSigmaTrans F G S) :
    IsLeftExtension (ColaxSigmaTrans.restrict ι) σ (pointwiseLanColax ι hG1 hι1 hι2 σ) :=
  (isObjectwiseLeftExtension_pointwiseLanColax ι hG1 hι1 hι2 σ).isLeftExtension_colax
/-- `pointwiseLanColax ι hG1 hι1 hι2 ⊣ ColaxSigmaTrans.restrict ι`. -/
theorem gc_pointwiseLanColax_restrict :
    GaloisConnection (pointwiseLanColax ι hG1 hι1 hι2)
      (ColaxSigmaTrans.restrict (G := G) (S := S) ι) :=
  (galoisConnection_iff_isLeftExtension _ _).mpr (isLeftExtension_pointwiseLanColax ι hG1 hι1 hι2)
/-- When every `ι_A` is full, `pointwiseLanColax` produces proper left extensions. -/
theorem isProperLeftExtension_pointwiseLanColax_of_full [∀ A : C, (ι.app A).toFunctor.Full]
    (σ : ColaxSigmaTrans F G S) :
    IsProperLeftExtension (ColaxSigmaTrans.restrict ι) σ (pointwiseLanColax ι hG1 hι1 hι2 σ) :=
  (isObjectwiseLeftExtension_pointwiseLanColax ι hG1 hι1 hι2 σ).isProperLeftExtension_colax
/-- When `G` also preserves meets on `S`, `colaxLan` coincides with `pointwiseLanColax`. -/
theorem colaxLan_eq_pointwiseLanColax (hInf : PreservesInfOn G S) (σ : ColaxSigmaTrans F G S) :
    colaxLan hInf ι σ = pointwiseLanColax ι hG1 hι1 hι2 σ :=
  leftExtension_eq_of_gc (gc_pointwiseLanColax_restrict ι hG1 hι1 hι2)
    (isLeftExtension_colaxLan hInf ι σ)
include hG1 hι1 hι2 in
/-- Left extensions `colaxLan` of colax `S`-transformations along `ι` are objectwise. -/
theorem isObjectwiseLeftExtension_colaxLan (hInf : PreservesInfOn G S)
    (σ : ColaxSigmaTrans F G S) :
    IsObjectwiseLeftExtension ι σ.app (colaxLan hInf ι σ).app := by
  rw [colaxLan_eq_pointwiseLanColax ι hG1 hι1 hι2 hInf σ]
  exact isObjectwiseLeftExtension_pointwiseLanColax ι hG1 hι1 hι2 σ
end PointwiseLanColax

end ExtensionFormulas

end Papers.arxiv_2210_01720
