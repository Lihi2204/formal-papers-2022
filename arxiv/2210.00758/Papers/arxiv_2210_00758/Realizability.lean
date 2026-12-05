module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Sterling, "Reflections on
   existential types", arXiv:2210.00758, https://arxiv.org/abs/2210.00758. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Languages.CombinatoryLogic.PartialCombinatoryAlgebra
public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.CategoryTheory.Equivalence
public import Papers.arxiv_2210_00758.PCACombinators
import Mathlib.CategoryTheory.Iso

/-!
# Partial Equivalence Relations, Assemblies, and Modest Sets (Section 4.1)

This module formalizes the categorical foundations of realizability from Section 4.1
(`sec:in-realizability`, `main.tex:1472-1525`) of Jonathan Sterling's *"Reflections on existential
types"* (`arXiv:2210.00758`) over any partial combinatory algebra
`P : Cslib.PartialCombinatoryAlgebra A` (`CslibFrontier`):

- Partial equivalence relations `PER P`, trackers `PER.IsTracker`, morphisms `PER.Hom`, and
  `Category (PER P)` (`main.tex:1486-1494`).
- Assemblies `Assembly P`, tracked morphisms `AsmHom`, category structure, isomorphisms `AsmIso`,
  and modest sets `IsModest` / `ModestSet P` (`main.tex:1500-1517`).
- The equivalence of categories `perEquivModest : PER P ≌ ModestSet P` (`main.tex:1519-1524`).
- Internal type constructors in `Assembly P`: dependent products `asmPi`, exponentials `asmArrow`,
  dependent sums `asmSigma`, binary products `asmProd`, equality assemblies `asmEq`, equalizers
  `asmEqualizer`, and precomposition `asmPrecomp`, together with closure of modest sets under each
  constructor.
-/

public section

namespace Papers.arxiv_2210_00758

open Cslib Cslib.PartialCombinatoryAlgebra CategoryTheory

universe u v w

/-! ## Partial Equivalence Relations (`main.tex:1486-1494`) -/

/-- A *partial equivalence relation* (PER) on a PCA `P` is a symmetric, transitive binary
relation on `A` (`main.tex:1486-1494`). -/
@[ext]
public structure PER {A : Type u} (_P : PartialCombinatoryAlgebra A) : Type u where
  /-- The underlying binary relation `x R y`. -/
  rel : A → A → Prop
  /-- Symmetry of `rel`. -/
  symm' : ∀ ⦃x y : A⦄, rel x y → rel y x
  /-- Transitivity of `rel`. -/
  trans' : ∀ ⦃x y z : A⦄, rel x y → rel y z → rel x z

namespace PER

variable {A : Type u} {P : PartialCombinatoryAlgebra A}

/-- If `x R y`, then `x R x`. -/
public theorem refl_left {R : PER P} {x y : A} (h : R.rel x y) : R.rel x x :=
  R.trans' h (R.symm' h)

/-- If `x R y`, then `y R y`. -/
public theorem refl_right {R : PER P} {x y : A} (h : R.rel x y) : R.rel y y :=
  R.trans' (R.symm' h) h

/-- The domain `{ u ∈ A // u R u }` of a partial equivalence relation `R`. -/
public abbrev Dom (R : PER P) : Type u :=
  { a : A // R.rel a a }

/-- The total equivalence relation induced by `R` on its domain `Dom R` (`main.tex:1520-1521`). -/
@[expose]
public def domSetoid (R : PER P) : Setoid (Dom R) where
  r x y := R.rel x.1 y.1
  iseqv :=
    { refl := fun x ↦ x.2
      symm := fun h ↦ R.symm' h
      trans := fun h₁ h₂ ↦ R.trans' h₁ h₂ }

/-- A *realizer / tracker* of a morphism of PERs `R → S`: an element `u ∈ A` such that whenever
`x R y`, both `u ⬝ x` and `u ⬝ y` are defined and related by `S` (`main.tex:1490-1493`). -/
@[expose]
public def IsTracker (R S : PER P) (u : A) : Prop :=
  ∀ ⦃x y : A⦄, R.rel x y → ∃ a b : A, a ∈ P.app u x ∧ b ∈ P.app u y ∧ S.rel a b

/-- Equivalence relation on PER trackers identifying realizers with the same action on `R`. -/
@[expose]
public def trackerEquiv (R S : PER P) (u v : { a : A // IsTracker R S a }) : Prop :=
  ∀ ⦃x y : A⦄, R.rel x y → ∀ ⦃a b : A⦄, a ∈ P.app u.1 x → b ∈ P.app v.1 y → S.rel a b

/-- Setoid of PER trackers modulo extensional equality on `R`. -/
@[expose]
public def trackerSetoid (R S : PER P) : Setoid { a : A // IsTracker R S a } where
  r := trackerEquiv R S
  iseqv :=
    { refl := fun u x y hxy a b ha hb ↦ by
        obtain ⟨a', b', ha', hb', hab⟩ := u.2 hxy
        have h1 : a = a' := Part.mem_unique ha ha'
        have h2 : b = b' := Part.mem_unique hb hb'
        subst h1; subst h2; exact hab
      symm := fun huv x y hxy a b ha hb ↦ S.symm' (huv (R.symm' hxy) hb ha)
      trans := fun {u v w} huv hvw x y hxy a c ha hc ↦ by
        obtain ⟨b, _, hb, _, _⟩ := v.2 (refl_left hxy)
        exact S.trans' (huv (refl_left hxy) ha hb) (hvw hxy hb hc) }

/-- Morphisms of PERs `R → S` (equivalence classes of PER trackers). -/
@[expose]
public def Hom (R S : PER P) : Type u :=
  Quotient (trackerSetoid R S)

/-- Identity morphism on a PER `R`, tracked by `P.i`. -/
public noncomputable def homId (R : PER P) : Hom R R :=
  Quotient.mk (trackerSetoid R R) ⟨P.i, fun x y hxy ↦
    ⟨x, y, by simp [P.app_i], by simp [P.app_i], hxy⟩⟩

/-- Composition of PER morphisms, tracked by `PCA.comp P`. -/
public noncomputable def homComp {R S T : PER P} (f : Hom R S) (g : Hom S T) : Hom R T :=
  Quotient.liftOn₂ f g
    (fun u v ↦ Quotient.mk (trackerSetoid R T) ⟨PCA.comp P v.1 u.1, fun x y hxy ↦ by
      obtain ⟨a, b, ha, hb, hab⟩ := u.2 hxy
      obtain ⟨c, d, hc, hd, hcd⟩ := v.2 hab
      refine ⟨c, d, ?_, ?_, hcd⟩
      · rw [PCA.app_comp, PCA.ap_eq_of_mem P (Part.mem_some _) ha]; exact hc
      · rw [PCA.app_comp, PCA.ap_eq_of_mem P (Part.mem_some _) hb]; exact hd⟩)
    (fun u₁ v₁ u₂ v₂ hu hv ↦ Quotient.sound fun x y hxy c d hc hd ↦ by
      rw [PCA.app_comp, PCA.mem_ap_iff] at hc hd
      rcases hc with ⟨_, a, ha', hux, hvc⟩
      rcases hd with ⟨_, b, hb', huy, hvd⟩
      have ha1 : _ = v₁.1 := Part.mem_unique ha' (Part.mem_some _)
      have hb1 : _ = v₂.1 := Part.mem_unique hb' (Part.mem_some _)
      subst ha1; subst hb1
      exact hv (hu hxy hux huy) hvc hvd)

/-- Category structure on `PER P`. -/
public noncomputable instance instCategoryPER : Category (PER P) where
  Hom := Hom
  id := homId
  comp := homComp
  id_comp {R S} f := by
    refine Quotient.inductionOn f fun u ↦ Quotient.sound fun x y hxy a b ha hb ↦ ?_
    rw [PCA.app_comp, P.app_i, ap_some_some] at ha
    obtain ⟨a', b', ha', hb', hab⟩ := u.2 hxy
    rw [Part.mem_unique ha ha', Part.mem_unique hb hb']
    exact hab
  comp_id {R S} f := by
    refine Quotient.inductionOn f fun u ↦ Quotient.sound fun x y hxy a b ha hb ↦ ?_
    rw [PCA.app_comp, PCA.mem_ap_iff] at ha
    rcases ha with ⟨_, c, hi, hux, hca⟩
    have hi' : _ = P.i := Part.mem_unique hi (Part.mem_some _)
    subst hi'
    rw [P.app_i, Part.mem_some_iff] at hca
    subst hca
    obtain ⟨a', b', ha', hb', hab⟩ := u.2 hxy
    rw [Part.mem_unique hux ha', Part.mem_unique hb hb']
    exact hab
  assoc {R S T W} f g h := by
    refine Quotient.inductionOn₃ f g h fun u v w ↦ Quotient.sound fun x y hxy a b ha hb ↦ ?_
    rw [PCA.app_comp, PCA.mem_ap_iff] at ha hb
    rcases ha with ⟨_, p, hw, hp, hwa⟩
    have hw' : _ = w.1 := Part.mem_unique hw (Part.mem_some _)
    subst hw'
    rw [PCA.app_comp, PCA.mem_ap_iff] at hp
    rcases hp with ⟨_, q, hv, hux, hvq⟩
    have hv' : _ = v.1 := Part.mem_unique hv (Part.mem_some _)
    subst hv'
    rcases hb with ⟨_, r, hcomp, huy, hrb⟩
    have hc' : _ = PCA.comp P w.1 v.1 := Part.mem_unique hcomp (Part.mem_some _)
    subst hc'
    rw [PCA.app_comp, PCA.mem_ap_iff] at hrb
    rcases hrb with ⟨_, s, hw2, hvr, hwb⟩
    have hw2' : _ = w.1 := Part.mem_unique hw2 (Part.mem_some _)
    subst hw2'
    obtain ⟨q', r', hq', hr', hqr⟩ := u.2 hxy
    have hqq : q = q' := Part.mem_unique hux hq'
    have hrr : r = r' := Part.mem_unique huy hr'
    subst hqq; subst hrr
    obtain ⟨p', s', hp', hs', hps⟩ := v.2 hqr
    have hpp : p = p' := Part.mem_unique hvq hp'
    have hss : s = s' := Part.mem_unique hvr hs'
    subst hpp; subst hss
    obtain ⟨a', b', ha', hb', hab⟩ := w.2 hps
    rw [Part.mem_unique hwa ha', Part.mem_unique hwb hb']
    exact hab

end PER

/-! ## Assemblies, Morphisms, and Modest Sets (`main.tex:1500-1524`) -/

/-- An *assembly* `X` over a PCA `P` consists of a set `Carrier` (`Γ X`) together with a family
of non-empty subsets `realizes : Carrier → A → Prop` (`E_X`) (`main.tex:1500-1504`). -/
@[ext]
public structure Assembly {A : Type u} (_P : PartialCombinatoryAlgebra A) :
    Type (max u (v + 1)) where
  /-- The underlying set `Γ X`. -/
  Carrier : Type v
  /-- The realizability relation `a ∈ E_X x`. -/
  realizes : Carrier → A → Prop
  /-- Every element has at least one realizer. -/
  realizes_nonempty : ∀ x : Carrier, ∃ a : A, realizes x a

/-- A function `f : X.Carrier → Y.Carrier` is *tracked* by `e : A`. -/
@[expose]
public def Tracks {A : Type u} {P : PartialCombinatoryAlgebra A} {X : Assembly.{u, v} P}
    {Y : Assembly.{u, w} P} (e : A) (f : X.Carrier → Y.Carrier) : Prop :=
  ∀ ⦃x : X.Carrier⦄ ⦃a : A⦄, X.realizes x a →
    ∃ b : A, b ∈ P.app e a ∧ Y.realizes (f x) b

/-- A *morphism of assemblies* `X → Y` is a function `Γ X → Γ Y` admitting a tracker `u ∈ A`
(`main.tex:1504-1508`). -/
@[ext]
public structure AsmHom {A : Type u} {P : PartialCombinatoryAlgebra A}
    (X : Assembly.{u, v} P) (Y : Assembly.{u, w} P) : Type (max u v w) where
  /-- The underlying function `Γ X → Γ Y`. -/
  toFun : X.Carrier → Y.Carrier
  /-- Existence of a realizer tracking `toFun`. -/
  tracked : ∃ e : A, Tracks e toFun

public instance instFunLikeAsmHom {A : Type u} {P : PartialCombinatoryAlgebra A}
    {X : Assembly.{u, v} P} {Y : Assembly.{u, w} P} :
    FunLike (AsmHom X Y) X.Carrier Y.Carrier where
  coe := AsmHom.toFun
  coe_injective _ _ h := AsmHom.ext h

/-- Coercion normal form for `AsmHom.toFun`. -/
@[simp]
public theorem AsmHom.toFun_eq_coe {A : Type u} {P : PartialCombinatoryAlgebra A}
    {X : Assembly.{u, v} P} {Y : Assembly.{u, w} P} (f : AsmHom X Y) :
    f.toFun = f := by
  rfl

/-- Identity morphism of assemblies, tracked by `P.i`. -/
public noncomputable def AsmHom.id {A : Type u} {P : PartialCombinatoryAlgebra A}
    (X : Assembly.{u, v} P) : AsmHom X X where
  toFun := _root_.id
  tracked := ⟨P.i, fun _ a ha ↦ ⟨a, by simp [P.app_i], ha⟩⟩

/-- Composition of assembly morphisms, tracked by `PCA.comp P`. -/
public noncomputable def AsmHom.comp {A : Type u} {P : PartialCombinatoryAlgebra A}
    {X : Assembly.{u, v} P} {Y : Assembly.{u, w} P} {Z : Assembly.{u, _} P}
    (g : AsmHom Y Z) (f : AsmHom X Y) : AsmHom X Z where
  toFun := g.toFun ∘ f.toFun
  tracked := by
    obtain ⟨ef, hef⟩ := f.tracked
    obtain ⟨eg, heg⟩ := g.tracked
    refine ⟨PCA.comp P eg ef, fun x a ha ↦ ?_⟩
    obtain ⟨b, hb, hfb⟩ := hef ha
    obtain ⟨c, hc, hgc⟩ := heg hfb
    refine ⟨c, ?_, hgc⟩
    rw [PCA.app_comp, PCA.ap_eq_of_mem P (Part.mem_some _) hb]
    exact hc

/-- Evaluation of `AsmHom.id`. -/
@[simp]
public theorem AsmHom.id_apply {A : Type u} {P : PartialCombinatoryAlgebra A}
    (X : Assembly.{u, v} P) (x : X.Carrier) : AsmHom.id X x = x := by
  rfl

/-- Evaluation of `AsmHom.comp`. -/
@[simp]
public theorem AsmHom.comp_apply {A : Type u} {P : PartialCombinatoryAlgebra A}
    {X : Assembly.{u, v} P} {Y : Assembly.{u, w} P} {Z : Assembly.{u, _} P}
    (g : AsmHom Y Z) (f : AsmHom X Y) (x : X.Carrier) : AsmHom.comp g f x = g (f x) := by
  rfl

/-- Constant morphism of assemblies, tracked by `PCA.const P b`. -/
public noncomputable def AsmHom.const {A : Type u} {P : PartialCombinatoryAlgebra A}
    (X : Assembly.{u, v} P) {Y : Assembly.{u, w} P} (y : Y.Carrier) : AsmHom X Y where
  toFun := fun _ ↦ y
  tracked := by
    obtain ⟨b, hb⟩ := Y.realizes_nonempty y
    exact ⟨PCA.const P b, fun _ _ _ ↦ ⟨b, by simp [PCA.app_const], hb⟩⟩

/-- Evaluation of `AsmHom.const`. -/
@[simp]
public theorem AsmHom.const_apply {A : Type u} {P : PartialCombinatoryAlgebra A}
    (X : Assembly.{u, v} P) {Y : Assembly.{u, w} P} (y : Y.Carrier) (x : X.Carrier) :
    AsmHom.const X y x = y := by
  rfl

/-- Category structure on `Assembly.{u, v} P`. -/
public noncomputable instance instCategoryAssembly {A : Type u}
    (P : PartialCombinatoryAlgebra A) : Category (Assembly.{u, v} P) where
  Hom X Y := AsmHom X Y
  id X := AsmHom.id X
  comp f g := AsmHom.comp g f
  id_comp _ := by apply AsmHom.ext; funext x; rfl
  comp_id _ := by apply AsmHom.ext; funext x; rfl
  assoc _ _ _ := by apply AsmHom.ext; funext x; rfl

section AssemblyDefs

variable {A : Type u} (P : PartialCombinatoryAlgebra A)

/-- An isomorphism of assemblies `X ≅ Y` (`AsmIso X Y`). -/
@[ext]
public structure AsmIso {P : PartialCombinatoryAlgebra A}
    (X : Assembly.{u, v} P) (Y : Assembly.{u, w} P) : Type (max u v w) where
  /-- Forward assembly morphism. -/
  hom : AsmHom X Y
  /-- Inverse assembly morphism. -/
  inv : AsmHom Y X
  /-- Left inverse law. -/
  hom_inv_id : ∀ x : X.Carrier, inv (hom x) = x
  /-- Right inverse law. -/
  inv_hom_id : ∀ y : Y.Carrier, hom (inv y) = y

/-- Reflexivity of `AsmIso`. -/
public noncomputable def AsmIso.refl {P : PartialCombinatoryAlgebra A}
    (X : Assembly.{u, v} P) : AsmIso X X where
  hom := AsmHom.id X
  inv := AsmHom.id X
  hom_inv_id _ := rfl
  inv_hom_id _ := rfl

/-- Symmetry of `AsmIso`. -/
public def AsmIso.symm {P : PartialCombinatoryAlgebra A}
    {X : Assembly.{u, v} P} {Y : Assembly.{u, w} P} (e : AsmIso X Y) : AsmIso Y X where
  hom := e.inv
  inv := e.hom
  hom_inv_id := e.inv_hom_id
  inv_hom_id := e.hom_inv_id

/-- Transitivity of `AsmIso`. -/
public noncomputable def AsmIso.trans {P : PartialCombinatoryAlgebra A}
    {X : Assembly.{u, v} P} {Y : Assembly.{u, w} P} {Z : Assembly.{u, _} P}
    (e₁ : AsmIso X Y) (e₂ : AsmIso Y Z) : AsmIso X Z where
  hom := AsmHom.comp e₂.hom e₁.hom
  inv := AsmHom.comp e₁.inv e₂.inv
  hom_inv_id x := by
    simp only [AsmHom.comp_apply, e₂.hom_inv_id, e₁.hom_inv_id]
  inv_hom_id z := by
    simp only [AsmHom.comp_apply, e₁.inv_hom_id, e₂.inv_hom_id]

/-- Convert an `AsmIso X Y` (at the same universe level) to a categorical `X ≅ Y`. -/
public def AsmIso.toCatIso {P : PartialCombinatoryAlgebra A}
    {X Y : Assembly.{u, v} P} (e : AsmIso X Y) : X ≅ Y where
  hom := e.hom
  inv := e.inv
  hom_inv_id := by apply AsmHom.ext; funext x; exact e.hom_inv_id x
  inv_hom_id := by apply AsmHom.ext; funext y; exact e.inv_hom_id y

/-- Convert a categorical isomorphism `X ≅ Y` to `AsmIso X Y`. -/
public def AsmIso.ofCatIso {P : PartialCombinatoryAlgebra A}
    {X Y : Assembly.{u, v} P} (e : X ≅ Y) : AsmIso X Y where
  hom := e.hom
  inv := e.inv
  hom_inv_id x := congrArg (fun (f : AsmHom X X) ↦ f x) e.hom_inv_id
  inv_hom_id y := congrArg (fun (f : AsmHom Y Y) ↦ f y) e.inv_hom_id

/-- An assembly `X` is a *modest set* when distinct elements have disjoint realizer sets
(`main.tex:1511-1517`). -/
@[expose]
public def IsModest {P : PartialCombinatoryAlgebra A} (X : Assembly.{u, v} P) : Prop :=
  ∀ ⦃x y : X.Carrier⦄ ⦃a : A⦄, X.realizes x a → X.realizes y a → x = y

/-- Modesty is preserved under isomorphism of assemblies (repleteness). -/
public theorem IsModest.of_iso {P : PartialCombinatoryAlgebra A}
    {X : Assembly.{u, v} P} {Y : Assembly.{u, w} P}
    (e : AsmIso X Y) (hY : IsModest Y) : IsModest X := by
  intro x₁ x₂ a ha₁ ha₂
  obtain ⟨eh, heh⟩ := e.hom.tracked
  obtain ⟨b₁, hb₁, hy₁⟩ := heh ha₁
  obtain ⟨b₂, hb₂, hy₂⟩ := heh ha₂
  have hb : b₁ = b₂ := Part.mem_unique hb₁ hb₂
  subst hb
  have hy : e.hom x₁ = e.hom x₂ := hY hy₁ hy₂
  have := congrArg e.inv hy
  rwa [e.hom_inv_id, e.hom_inv_id] at this

/-- The modest set `M_R` associated to a partial equivalence relation `R` (`main.tex:1519-1522`). -/
@[expose]
public def modestSet {P : PartialCombinatoryAlgebra A} (R : PER P) : Assembly.{u, u} P where
  Carrier := Quotient R.domSetoid
  realizes x a := ∃ ha : R.rel a a, Quotient.mk R.domSetoid ⟨a, ha⟩ = x
  realizes_nonempty x := Quotient.inductionOn x fun ⟨a, ha⟩ ↦ ⟨a, ha, rfl⟩

/-- Every `modestSet R` is modest (`main.tex:1519`). -/
public theorem isModest_modestSet {P : PartialCombinatoryAlgebra A} (R : PER P) :
    IsModest (modestSet R) := by
  rintro x y a ⟨ha₁, rfl⟩ ⟨ha₂, rfl⟩
  rfl

/-- The PER induced by a modest assembly `X`: `a ~ b` iff `a` and `b` realize a common element
of `X`. -/
@[expose]
public def perOfModest {P : PartialCombinatoryAlgebra A} (X : Assembly.{u, v} P)
    (hX : IsModest X) : PER P where
  rel a b := ∃ x : X.Carrier, X.realizes x a ∧ X.realizes x b
  symm' _ _ := fun ⟨x, ha, hb⟩ ↦ ⟨x, hb, ha⟩
  trans' _ _ _ := fun ⟨x, ha, hb⟩ ⟨y, hb', hc⟩ ↦ by
    have hxy : x = y := hX hb hb'
    subst hxy
    exact ⟨x, ha, hc⟩

/-- Every modest set `X` is isomorphic in `Assembly P` to `modestSet (perOfModest X hX)`,
tracked in both directions by `P.i`. -/
public noncomputable def isoModestSetOfModest {P : PartialCombinatoryAlgebra A}
    (X : Assembly.{u, v} P) (hX : IsModest X) :
    AsmIso X (modestSet (perOfModest X hX)) where
  hom :=
    { toFun := fun x ↦
        let a := Classical.choose (X.realizes_nonempty x)
        let ha := Classical.choose_spec (X.realizes_nonempty x)
        Quotient.mk (perOfModest X hX).domSetoid ⟨a, x, ha, ha⟩
      tracked := ⟨P.i, fun x a ha ↦ by
        refine ⟨a, by simp [P.app_i], ⟨x, ha, ha⟩, ?_⟩
        apply Quotient.sound
        exact ⟨x, ha, Classical.choose_spec (X.realizes_nonempty x)⟩⟩ }
  inv :=
    { toFun := Quotient.lift (fun a ↦ Classical.choose a.2) (fun a b hab ↦ by
        obtain ⟨x, ha, hb⟩ := hab
        have h1 : Classical.choose a.2 = x :=
          hX (Classical.choose_spec a.2).1 ha
        have h2 : Classical.choose b.2 = x :=
          hX (Classical.choose_spec b.2).1 hb
        exact h1.trans h2.symm)
      tracked := ⟨P.i, fun q a ⟨ha, hq⟩ ↦ by
        subst hq
        refine ⟨a, by simp [P.app_i], ?_⟩
        exact (Classical.choose_spec ha).1⟩ }
  hom_inv_id x := by
    let a := Classical.choose (X.realizes_nonempty x)
    let ha : X.realizes x a := Classical.choose_spec (X.realizes_nonempty x)
    have hspec : X.realizes (Classical.choose (⟨x, ha, ha⟩ : (perOfModest X hX).rel a a)) a :=
      (Classical.choose_spec (⟨x, ha, ha⟩ : (perOfModest X hX).rel a a)).1
    exact hX hspec ha
  inv_hom_id q := by
    refine Quotient.inductionOn q fun ⟨a, ha⟩ ↦ ?_
    obtain ⟨x, hx, _⟩ := ha
    let x' := Classical.choose (⟨x, hx, hx⟩ : (perOfModest X hX).rel a a)
    have hx' : X.realizes x' a :=
      (Classical.choose_spec (⟨x, hx, hx⟩ : (perOfModest X hX).rel a a)).1
    apply Quotient.sound
    exact ⟨x', Classical.choose_spec (X.realizes_nonempty x'), hx'⟩

/-- Full subcategory of modest sets inside `Assembly.{u, u} P`. -/
@[ext]
public structure ModestSet : Type (u + 1) where
  /-- The underlying small assembly. -/
  asm : Assembly.{u, u} P
  /-- Proof that `asm` is modest. -/
  modest : IsModest asm

/-- Category structure on `ModestSet P` (full subcategory of `Assembly.{u, u} P`). -/
public noncomputable instance instCategoryModestSet : Category (ModestSet P) where
  Hom X Y := AsmHom X.asm Y.asm
  id X := AsmHom.id X.asm
  comp f g := AsmHom.comp g f
  id_comp _ := by apply AsmHom.ext; funext x; rfl
  comp_id _ := by apply AsmHom.ext; funext x; rfl
  assoc _ _ _ := by apply AsmHom.ext; funext x; rfl

/-- Action of a PER morphism `R ⟶ S` on `modestSet R ⟶ modestSet S`. -/
public noncomputable def modestMap {P : PartialCombinatoryAlgebra A} {R S : PER P}
    (f : PER.Hom R S) : AsmHom (modestSet R) (modestSet S) :=
  Quotient.liftOn f
    (fun u ↦
      { toFun := Quotient.lift
          (fun a ↦
            let h := u.2 a.2
            let b := Classical.choose h
            let hb := Classical.choose_spec h
            let hS : S.rel b b :=
              S.refl_left (Classical.choose_spec hb).2.2
            Quotient.mk S.domSetoid ⟨b, hS⟩)
          (fun a₁ a₂ ha ↦ Quotient.sound <| by
            obtain ⟨b₁, b₂, hb₁, hb₂, hrel⟩ := u.2 ha
            have h1' : Classical.choose (u.2 a₁.2) ∈ P.app u.1 a₁.1 :=
              (Classical.choose_spec (Classical.choose_spec (u.2 a₁.2))).1
            have h2' : Classical.choose (u.2 a₂.2) ∈ P.app u.1 a₂.1 :=
              (Classical.choose_spec (Classical.choose_spec (u.2 a₂.2))).1
            have heq1 : Classical.choose (u.2 a₁.2) = b₁ := Part.mem_unique h1' hb₁
            have heq2 : Classical.choose (u.2 a₂.2) = b₂ := Part.mem_unique h2' hb₂
            change S.rel (Classical.choose (u.2 a₁.2)) (Classical.choose (u.2 a₂.2))
            rw [heq1, heq2]
            exact hrel)
        tracked := ⟨u.1, fun q a ⟨ha, hq⟩ ↦ by
          subst hq
          obtain ⟨b, _, hb, _, hbb⟩ := u.2 ha
          refine ⟨b, hb, S.refl_left hbb, ?_⟩
          apply Quotient.sound
          have h1' : Classical.choose (u.2 ha) ∈ P.app u.1 a :=
            (Classical.choose_spec (Classical.choose_spec (u.2 ha))).1
          have heq : Classical.choose (u.2 ha) = b := Part.mem_unique h1' hb
          change S.rel b (Classical.choose (u.2 ha))
          rw [heq]
          exact S.refl_left hbb⟩ })
    (fun u₁ u₂ hu ↦ by
      ext q
      refine Quotient.inductionOn q fun ⟨a, ha⟩ ↦ Quotient.sound ?_
      have h1' := (Classical.choose_spec (Classical.choose_spec (u₁.2 ha))).1
      have h2' := (Classical.choose_spec (Classical.choose_spec (u₂.2 ha))).1
      exact hu ha h1' h2')

/-- Evaluation of `modestMap` on a tracker `u`: `b` realizes `modestMap ⟦u⟧ ⟦a⟧` whenever
`b ∈ P.app u a`. -/
private theorem modestMap_realizes {P : PartialCombinatoryAlgebra A} {R S : PER P}
    (u : { e : A // PER.IsTracker R S e }) {a b : A} (ha : R.rel a a) (hb : b ∈ P.app u.1 a) :
    (modestSet S).realizes
      (modestMap (Quotient.mk (PER.trackerSetoid R S) u) (Quotient.mk R.domSetoid ⟨a, ha⟩)) b := by
  obtain ⟨b', _, hb', _, hbb⟩ := u.2 ha
  have heq : b = b' := Part.mem_unique hb hb'
  subst heq
  refine ⟨S.refl_left hbb, ?_⟩
  apply Quotient.sound
  have h1' : Classical.choose (u.2 ha) ∈ P.app u.1 a :=
    (Classical.choose_spec (Classical.choose_spec (u.2 ha))).1
  have heq2 : Classical.choose (u.2 ha) = b := Part.mem_unique h1' hb
  change S.rel b (Classical.choose (u.2 ha))
  rw [heq2]
  exact S.refl_left hbb

/-- The functor `PER P ⥤ ModestSet P` sending `R` to `M_R` (`main.tex:1519-1524`). -/
@[expose]
public noncomputable def perToModestFunctor : PER P ⥤ ModestSet P where
  obj R := ⟨modestSet R, isModest_modestSet R⟩
  map f := modestMap f
  map_id R := by
    apply AsmHom.ext
    funext q
    refine Quotient.inductionOn q fun ⟨a, ha⟩ ↦ ?_
    have hR := modestMap_realizes (R := R) (S := R) (b := a)
      ⟨P.i, fun _ _ hxy ↦ ⟨_, _, by simp [P.app_i], by simp [P.app_i], hxy⟩⟩ ha
      (by simp [P.app_i])
    exact isModest_modestSet R hR ⟨ha, rfl⟩
  map_comp {R S T} f g := by
    refine Quotient.inductionOn₂ f g fun u v ↦ ?_
    apply AsmHom.ext
    funext q
    refine Quotient.inductionOn q fun ⟨a, ha⟩ ↦ ?_
    obtain ⟨b, _, hb, _, hbb⟩ := u.2 ha
    obtain ⟨c, _, hc, _, hcc⟩ := v.2 hbb
    have hcomp : c ∈ P.app (PCA.comp P v.1 u.1) a := by
      rw [PCA.app_comp, PCA.ap_eq_of_mem P (Part.mem_some _) hb]
      exact hc
    have hL := modestMap_realizes (R := R) (S := T)
      ⟨PCA.comp P v.1 u.1, fun x y hxy ↦ by
        obtain ⟨p, q', hp, hq', hpq⟩ := u.2 hxy
        obtain ⟨r, s, hr, hs, hrs⟩ := v.2 hpq
        exact ⟨r, s, by rw [PCA.app_comp, PCA.ap_eq_of_mem P (Part.mem_some _) hp]; exact hr,
          by rw [PCA.app_comp, PCA.ap_eq_of_mem P (Part.mem_some _) hq']; exact hs, hrs⟩⟩
      ha hcomp
    have hMid := modestMap_realizes u ha hb
    obtain ⟨hbS, hqMid⟩ := hMid
    have hR := modestMap_realizes v hbS hc
    rw [hqMid] at hR
    exact isModest_modestSet T hL hR

/-- Inverse functor `ModestSet P ⥤ PER P` sending `X` to `perOfModest X`. -/
@[expose]
public noncomputable def modestToPerFunctor : ModestSet P ⥤ PER P where
  obj X := perOfModest X.asm X.modest
  map {X Y} (f : AsmHom X.asm Y.asm) :=
    let e := Classical.choose f.tracked
    let he := Classical.choose_spec f.tracked
    Quotient.mk (PER.trackerSetoid _ _) ⟨e, fun x y ⟨z, hx, hy⟩ ↦ by
      obtain ⟨a, ha, hfa⟩ := he hx
      obtain ⟨b, hb, hfb⟩ := he hy
      exact ⟨a, b, ha, hb, f z, hfa, hfb⟩⟩
  map_id X := by
    apply Quotient.sound
    intro x y ⟨z, hx, hy⟩ a b ha hb
    have h1 := Classical.choose_spec (AsmHom.id X.asm).tracked
    obtain ⟨a', ha', hza⟩ := h1 hx
    rw [Part.mem_unique ha ha']
    rw [P.app_i, Part.mem_some_iff] at hb
    subst hb
    exact ⟨z, hza, hy⟩
  map_comp {X Y Z} (f : AsmHom X.asm Y.asm) (g : AsmHom Y.asm Z.asm) := by
    apply Quotient.sound
    intro x y ⟨w, hx, hy⟩ a b ha hb
    have hfg := Classical.choose_spec (AsmHom.comp g f).tracked
    have hf := Classical.choose_spec f.tracked
    have hg := Classical.choose_spec g.tracked
    obtain ⟨a', ha', hwa⟩ := hfg hx
    rw [Part.mem_unique ha ha']
    rw [PCA.app_comp, PCA.mem_ap_iff] at hb
    rcases hb with ⟨_, m, hge, hfm, hgm⟩
    have hge' : _ = Classical.choose g.tracked := Part.mem_unique hge (Part.mem_some _)
    subst hge'
    obtain ⟨m', hm', hfm'⟩ := hf hy
    rw [Part.mem_unique hfm hm'] at hgm
    obtain ⟨b', hb', hgb'⟩ := hg hfm'
    rw [Part.mem_unique hgm hb']
    exact ⟨g (f w), hwa, hgb'⟩

/-- **Equivalence of categories `PER P ≌ ModestSet P`** (`main.tex:1522-1524`):
partial equivalence relations and modest sets are equivalent categories, giving a full embedding
of PERs into assemblies. -/
public noncomputable def perEquivModest : PER P ≌ ModestSet P where
  functor := perToModestFunctor P
  inverse := modestToPerFunctor P
  unitIso := NatIso.ofComponents
    (fun R ↦
      { hom := Quotient.mk (PER.trackerSetoid _ _) ⟨P.i, fun x y hxy ↦
          ⟨x, y, by simp [P.app_i], by simp [P.app_i],
            ⟨Quotient.mk R.domSetoid ⟨x, R.refl_left hxy⟩,
              ⟨R.refl_left hxy, rfl⟩, ⟨R.refl_right hxy, Quotient.sound (R.symm' hxy)⟩⟩⟩⟩
        inv := Quotient.mk (PER.trackerSetoid _ _) ⟨P.i, fun x y ⟨q, ⟨hx, hqx⟩, ⟨hy, hqy⟩⟩ ↦
          ⟨x, y, by simp [P.app_i], by simp [P.app_i],
            Quotient.exact (hqx.trans hqy.symm)⟩⟩
        hom_inv_id := by
          apply Quotient.sound
          intro x y hxy a b ha hb
          rw [PCA.app_comp, P.app_i, ap_some_some, P.app_i, Part.mem_some_iff] at ha
          rw [P.app_i, Part.mem_some_iff] at hb
          subst ha; subst hb; exact hxy
        inv_hom_id := by
          apply Quotient.sound
          intro x y ⟨q, ⟨hx, hqx⟩, ⟨hy, hqy⟩⟩ a b ha hb
          rw [PCA.app_comp, P.app_i, ap_some_some, P.app_i, Part.mem_some_iff] at ha
          rw [P.app_i, Part.mem_some_iff] at hb
          subst ha; subst hb
          exact ⟨q, ⟨hx, hqx⟩, ⟨hy, hqy⟩⟩ })
    (fun {R S} f ↦ by
      refine Quotient.inductionOn f fun u ↦ ?_
      apply Quotient.sound
      intro x y hxy a b ha hb
      rw [PCA.app_comp, PCA.mem_ap_iff] at ha hb
      rcases ha with ⟨_, c, hi, huc, hca⟩
      have hi' : _ = P.i := Part.mem_unique hi (Part.mem_some _)
      subst hi'
      rw [P.app_i, Part.mem_some_iff] at hca; subst hca
      rcases hb with ⟨_, d, hmf, hiy, hdb⟩
      have hmf' : _ = Classical.choose (modestMap (Quotient.mk _ u)).tracked :=
        Part.mem_unique hmf (Part.mem_some _)
      subst hmf'
      rw [P.app_i, Part.mem_some_iff] at hiy
      rw [hiy] at hdb
      obtain ⟨c', d', hc', hd', hcd⟩ := u.2 hxy
      rw [Part.mem_unique huc hc']
      have hMod := Classical.choose_spec (modestMap (Quotient.mk (PER.trackerSetoid R S) u)).tracked
      obtain ⟨b', hb', hmb⟩ := hMod (x := Quotient.mk R.domSetoid ⟨y, R.refl_right hxy⟩)
        ⟨R.refl_right hxy, rfl⟩
      rw [Part.mem_unique hdb hb']
      have hMc : (modestSet S).realizes
          (modestMap (Quotient.mk (PER.trackerSetoid R S) u)
            (Quotient.mk R.domSetoid ⟨x, R.refl_left hxy⟩)) c' :=
        modestMap_realizes u (R.refl_left hxy) hc'
      have hEqQ : Quotient.mk R.domSetoid ⟨x, R.refl_left hxy⟩ =
          Quotient.mk R.domSetoid ⟨y, R.refl_right hxy⟩ := Quotient.sound hxy
      rw [hEqQ] at hMc
      exact ⟨modestMap (Quotient.mk (PER.trackerSetoid R S) u)
        (Quotient.mk R.domSetoid ⟨y, R.refl_right hxy⟩), hMc, hmb⟩)
  counitIso := NatIso.ofComponents
    (fun X ↦
      { hom := (isoModestSetOfModest X.asm X.modest).inv
        inv := (isoModestSetOfModest X.asm X.modest).hom
        hom_inv_id := by
          apply AsmHom.ext; funext q
          exact (isoModestSetOfModest X.asm X.modest).inv_hom_id q
        inv_hom_id := by
          apply AsmHom.ext; funext x
          exact (isoModestSetOfModest X.asm X.modest).hom_inv_id x })
    (fun {X Y} (f : AsmHom X.asm Y.asm) ↦ by
      apply AsmHom.ext
      funext q
      refine Quotient.inductionOn q fun ⟨a, ha⟩ ↦ ?_
      obtain ⟨x, hx, _⟩ := ha
      have hinvX : (isoModestSetOfModest X.asm X.modest).inv
          (Quotient.mk (perOfModest X.asm X.modest).domSetoid ⟨a, ⟨x, hx, hx⟩⟩) = x := by
        have hspec := (Classical.choose_spec
          (⟨x, hx, hx⟩ : (perOfModest X.asm X.modest).rel a a)).1
        exact X.modest hspec hx
      have hf := Classical.choose_spec f.tracked
      obtain ⟨b, hb, hfb⟩ := hf hx
      have hMapR : (modestSet (perOfModest Y.asm Y.modest)).realizes
          (modestMap ((modestToPerFunctor P).map f)
            (Quotient.mk (perOfModest X.asm X.modest).domSetoid ⟨a, ⟨x, hx, hx⟩⟩)) b :=
        modestMap_realizes (R := perOfModest X.asm X.modest)
          (S := perOfModest Y.asm Y.modest)
          ⟨Classical.choose f.tracked, fun u v ⟨z, hu, hv⟩ ↦ by
            obtain ⟨c, hc, hfc⟩ := hf hu
            obtain ⟨d, hd, hfd⟩ := hf hv
            exact ⟨c, d, hc, hd, f z, hfc, hfd⟩⟩
          ⟨x, hx, hx⟩ hb
      obtain ⟨hbY, hqY⟩ := hMapR
      have hinvY : Y.asm.realizes ((isoModestSetOfModest Y.asm Y.modest).inv
          (modestMap ((modestToPerFunctor P).map f)
            (Quotient.mk (perOfModest X.asm X.modest).domSetoid ⟨a, ⟨x, hx, hx⟩⟩))) b := by
        rw [← hqY]
        exact (Classical.choose_spec hbY).1
      change (isoModestSetOfModest Y.asm Y.modest).inv
        (modestMap ((modestToPerFunctor P).map f)
          (Quotient.mk (perOfModest X.asm X.modest).domSetoid ⟨a, ⟨x, hx, hx⟩⟩)) =
        f ((isoModestSetOfModest X.asm X.modest).inv
          (Quotient.mk (perOfModest X.asm X.modest).domSetoid ⟨a, ⟨x, hx, hx⟩⟩))
      rw [hinvX]
      exact Y.modest hinvY hfb)
  functor_unitIso_comp R := by
    apply AsmHom.ext
    funext q
    refine Quotient.inductionOn q fun ⟨a, ha⟩ ↦ ?_
    have hstep := modestMap_realizes (R := R)
      (S := perOfModest (modestSet R) (isModest_modestSet R)) (b := a)
      ⟨P.i, fun x y hxy ↦ ⟨x, y, by simp [P.app_i], by simp [P.app_i],
        ⟨Quotient.mk R.domSetoid ⟨x, R.refl_left hxy⟩, ⟨R.refl_left hxy, rfl⟩,
          ⟨R.refl_right hxy, Quotient.sound (R.symm' hxy)⟩⟩⟩⟩
      ha (by simp [P.app_i])
    obtain ⟨ha', hq'⟩ := hstep
    have hReal : (modestSet R).realizes
        ((isoModestSetOfModest (modestSet R) (isModest_modestSet R)).inv
          (modestMap (Quotient.mk (PER.trackerSetoid R
            (perOfModest (modestSet R) (isModest_modestSet R)))
            ⟨P.i, fun x y hxy ↦ ⟨x, y, by simp [P.app_i], by simp [P.app_i],
              ⟨Quotient.mk R.domSetoid ⟨x, R.refl_left hxy⟩, ⟨R.refl_left hxy, rfl⟩,
                ⟨R.refl_right hxy, Quotient.sound (R.symm' hxy)⟩⟩⟩⟩)
            (Quotient.mk R.domSetoid ⟨a, ha⟩))) a := by
      rw [← hq']
      exact (Classical.choose_spec ha').1
    exact isModest_modestSet R hReal ⟨ha, rfl⟩

/-! ## Internal Type Constructors in `Assembly P` -/

/-- A tracked dependent section `f : (x : X) → B x` of a family of assemblies `B` over `X`. -/
@[ext]
public structure AsmSection {P : PartialCombinatoryAlgebra A}
    (X : Assembly.{u, v} P) (B : X.Carrier → Assembly.{u, w} P) : Type (max u v w) where
  /-- The underlying dependent function. -/
  toFun : (x : X.Carrier) → (B x).Carrier
  /-- Existence of a uniform tracker in `A`. -/
  tracked : ∃ e : A, ∀ ⦃x : X.Carrier⦄ ⦃a : A⦄, X.realizes x a →
    ∃ b : A, b ∈ P.app e a ∧ (B x).realizes (toFun x) b

public instance instDFunLikeAsmSection {P : PartialCombinatoryAlgebra A}
    {X : Assembly.{u, v} P} {B : X.Carrier → Assembly.{u, w} P} :
    DFunLike (AsmSection X B) X.Carrier (fun x ↦ (B x).Carrier) where
  coe := AsmSection.toFun
  coe_injective _ _ h := AsmSection.ext h

/-- Coercion normal form for `AsmSection.toFun`. -/
@[simp]
public theorem AsmSection.toFun_eq_coe {P : PartialCombinatoryAlgebra A}
    {X : Assembly.{u, v} P} {B : X.Carrier → Assembly.{u, w} P} (f : AsmSection X B) :
    f.toFun = f := by
  rfl

/-- The dependent product assembly `Π x : X, B x` in `Assembly P`. -/
public abbrev asmPi {P : PartialCombinatoryAlgebra A}
    (X : Assembly.{u, v} P) (B : X.Carrier → Assembly.{u, w} P) :
    Assembly.{u, max u v w} P where
  Carrier := AsmSection X B
  realizes f e := ∀ ⦃x : X.Carrier⦄ ⦃a : A⦄, X.realizes x a →
    ∃ b : A, b ∈ P.app e a ∧ (B x).realizes (f x) b
  realizes_nonempty f := f.tracked

/-- The exponential (function-space) assembly `X → Y` in `Assembly P`. -/
public abbrev asmArrow {P : PartialCombinatoryAlgebra A}
    (X : Assembly.{u, v} P) (Y : Assembly.{u, w} P) : Assembly.{u, max u v w} P where
  Carrier := AsmHom X Y
  realizes f e := Tracks e f.toFun
  realizes_nonempty f := f.tracked

/-- The dependent sum assembly `Σ x : X, B x` in `Assembly P`. -/
public noncomputable abbrev asmSigma {P : PartialCombinatoryAlgebra A}
    (X : Assembly.{u, v} P) (B : X.Carrier → Assembly.{u, w} P) :
    Assembly.{u, max v w} P where
  Carrier := Σ x : X.Carrier, (B x).Carrier
  realizes p r :=
    (∃ a : A, a ∈ P.app (PCA.fst P) r ∧ X.realizes p.1 a) ∧
    (∃ b : A, b ∈ P.app (PCA.snd P) r ∧ (B p.1).realizes p.2 b)
  realizes_nonempty p := by
    obtain ⟨a, ha⟩ := X.realizes_nonempty p.1
    obtain ⟨b, hb⟩ := (B p.1).realizes_nonempty p.2
    exact ⟨PCA.pair P a b, ⟨a, by simp [PCA.app_fst_pair], ha⟩,
      ⟨b, by simp [PCA.app_snd_pair], hb⟩⟩

/-- Binary product assembly `X × Y` in `Assembly P`. -/
public noncomputable abbrev asmProd {P : PartialCombinatoryAlgebra A}
    (X : Assembly.{u, v} P) (Y : Assembly.{u, w} P) : Assembly.{u, max v w} P where
  Carrier := X.Carrier × Y.Carrier
  realizes p r :=
    (∃ a : A, a ∈ P.app (PCA.fst P) r ∧ X.realizes p.1 a) ∧
    (∃ b : A, b ∈ P.app (PCA.snd P) r ∧ Y.realizes p.2 b)
  realizes_nonempty p := by
    obtain ⟨a, ha⟩ := X.realizes_nonempty p.1
    obtain ⟨b, hb⟩ := Y.realizes_nonempty p.2
    exact ⟨PCA.pair P a b, ⟨a, by simp [PCA.app_fst_pair], ha⟩,
      ⟨b, by simp [PCA.app_snd_pair], hb⟩⟩

/-- Equality assembly `(x =_X y)` in `Assembly P` (codiscrete subsingleton). -/
public abbrev asmEq {P : PartialCombinatoryAlgebra A} (X : Assembly.{u, v} P)
    (x y : X.Carrier) : Assembly.{u, u} P where
  Carrier := ULift.{u} (PLift (x = y))
  realizes _ _ := True
  realizes_nonempty _ := ⟨P.k, trivial⟩

/-- Equalizer assembly `{ x : X // f x = g x }` of two assembly morphisms `f, g : X ⟶ Y`. -/
public abbrev asmEqualizer {P : PartialCombinatoryAlgebra A}
    {X : Assembly.{u, v} P} {Y : Assembly.{u, w} P} (f g : AsmHom X Y) :
    Assembly.{u, v} P where
  Carrier := { x : X.Carrier // f x = g x }
  realizes x a := X.realizes x.1 a
  realizes_nonempty x := X.realizes_nonempty x.1

/-- Inclusion morphism `asmEqualizer f g ⟶ X`, tracked by `P.i`. -/
public noncomputable def asmEqualizerIncl {P : PartialCombinatoryAlgebra A}
    {X : Assembly.{u, v} P} {Y : Assembly.{u, w} P} (f g : AsmHom X Y) :
    AsmHom (asmEqualizer f g) X where
  toFun x := x.1
  tracked := ⟨P.i, fun _ a ha ↦ ⟨a, by simp [P.app_i], ha⟩⟩

/-- Evaluation of `asmEqualizerIncl f g`. -/
@[simp]
public theorem asmEqualizerIncl_apply {P : PartialCombinatoryAlgebra A}
    {X : Assembly.{u, v} P} {Y : Assembly.{u, w} P} (f g : AsmHom X Y)
    (x : (asmEqualizer f g).Carrier) :
    asmEqualizerIncl f g x = x.1 := by
  rfl

/-- Modest sets are closed under arbitrary dependent products `asmPi`. -/
public theorem isModest_asmPi {P : PartialCombinatoryAlgebra A}
    (X : Assembly.{u, v} P) (B : X.Carrier → Assembly.{u, w} P)
    (hB : ∀ x : X.Carrier, IsModest (B x)) : IsModest (asmPi X B) := by
  intro (f : AsmSection X B) (g : AsmSection X B) e hf hg
  apply AsmSection.ext
  funext x
  obtain ⟨a, ha⟩ := X.realizes_nonempty x
  obtain ⟨b₁, hb₁, hfb⟩ := hf ha
  obtain ⟨b₂, hb₂, hgb⟩ := hg ha
  rw [Part.mem_unique hb₁ hb₂] at hfb
  exact hB x hfb hgb

/-- Modest sets are closed under exponentials `asmArrow`. -/
public theorem isModest_asmArrow {P : PartialCombinatoryAlgebra A}
    (X : Assembly.{u, v} P) {Y : Assembly.{u, w} P} (hY : IsModest Y) :
    IsModest (asmArrow X Y) := by
  intro (f : AsmHom X Y) (g : AsmHom X Y) e hf hg
  apply AsmHom.ext
  funext x
  obtain ⟨a, ha⟩ := X.realizes_nonempty x
  obtain ⟨b₁, hb₁, hfb⟩ := hf ha
  obtain ⟨b₂, hb₂, hgb⟩ := hg ha
  rw [Part.mem_unique hb₁ hb₂] at hfb
  exact hY hfb hgb

/-- Modest sets are closed under dependent sums `asmSigma`. -/
public theorem isModest_asmSigma {P : PartialCombinatoryAlgebra A}
    {X : Assembly.{u, v} P} {B : X.Carrier → Assembly.{u, w} P}
    (hX : IsModest X) (hB : ∀ x : X.Carrier, IsModest (B x)) :
    IsModest (asmSigma X B) := by
  rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ r ⟨⟨a₁, ha₁, hx₁⟩, ⟨b₁, hb₁, hy₁⟩⟩ ⟨⟨a₂, ha₂, hx₂⟩, ⟨b₂, hb₂, hy₂⟩⟩
  rw [Part.mem_unique ha₁ ha₂] at hx₁
  have hx : x₁ = x₂ := hX hx₁ hx₂
  subst hx
  rw [Part.mem_unique hb₁ hb₂] at hy₁
  exact congrArg (Sigma.mk x₁) (hB x₁ hy₁ hy₂)

/-- Equality assemblies are always modest. -/
public theorem isModest_asmEq {P : PartialCombinatoryAlgebra A}
    (X : Assembly.{u, v} P) (x y : X.Carrier) : IsModest (asmEq X x y) := by
  rintro ⟨⟨p⟩⟩ ⟨⟨q⟩⟩ _ _ _
  rfl

/-- Equalizers of modest sets are modest. -/
public theorem isModest_asmEqualizer {P : PartialCombinatoryAlgebra A}
    {X : Assembly.{u, v} P} {Y : Assembly.{u, w} P} (hX : IsModest X) (f g : AsmHom X Y) :
    IsModest (asmEqualizer f g) := by
  intro x y a hx hy
  exact Subtype.ext (hX hx hy)

/-- Precomposition assembly morphism `(R → B) ⟶ (X → B)` along `η : X ⟶ R`. -/
public noncomputable def asmPrecomp {P : PartialCombinatoryAlgebra A}
    {X R B : Assembly.{u, u} P} (η : AsmHom X R) :
    AsmHom (asmArrow R B) (asmArrow X B) where
  toFun (f : AsmHom R B) := AsmHom.comp f η
  tracked := by
    obtain ⟨eη, heη⟩ := η.tracked
    let c : A := PCA.lam₂ P (.app (.var 0) (.app (.const eη) (.var 1)))
    refine ⟨c, fun (f : AsmHom R B) ef hef ↦
      ⟨PCA.lam₂App P _ ef, PCA.app_lam₂_eq_some P _ ef ▸ Part.mem_some _,
        fun x a ha ↦ ?_⟩⟩
    obtain ⟨r, hr, hηr⟩ := heη ha
    obtain ⟨b, hb, hfb⟩ := hef hηr
    refine ⟨b, ?_, hfb⟩
    rw [PCA.app_lam₂App]
    simp only [eval, Matrix.cons_val_zero, Matrix.cons_val_one, ap_some_some]
    rw [PCA.ap_eq_of_mem P (Part.mem_some ef) hr]
    exact hb

/-- Evaluation of `asmPrecomp η` on a morphism `f : AsmHom R B`. -/
@[simp]
public theorem asmPrecomp_apply {P : PartialCombinatoryAlgebra A}
    {X R B : Assembly.{u, u} P} (η : AsmHom X R) (f : (asmArrow R B).Carrier) :
    asmPrecomp η f = AsmHom.comp f η := by
  rfl

end AssemblyDefs

end Papers.arxiv_2210_00758
