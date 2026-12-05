module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilia Pirashvili, "Elliptic groups and rings",
   arXiv:2201.05553 (source dated 2022-01-14), https://arxiv.org/abs/2201.05553. Original paper
   copyright (c) 2022 Ilia Pirashvili, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md. -/

public import Mathlib.Algebra.Category.Grp.EnoughInjectives
public import Mathlib.Algebra.Category.Grp.EpiMono
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.Algebra.Torsor.Defs
public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryProducts
public import Mathlib.CategoryTheory.Limits.Shapes.Terminal
public import Mathlib.Data.ZMod.Basic
public import «Papers».arxiv_2201_05553.Basic

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-!
# Category of Elliptic Groups, Flex Points, and Hom Elliptic Groups

Formalization of Sections 3.1, 5, and 6 of Ilia Pirashvili, *Elliptic groups and rings*
(`arXiv:2201.05553`):

1. **Category `EllGrpCat` and limits (Section 3.1 & Section 5)**: bundled category of elliptic
   groups, componentwise limits (`HasLimitsOfShape`, `HasBinaryProducts`), and the terminal object
   `PUnit` whose section existence characterizes flex points.
2. **Flex points and `AddCommGrpCat ≌ EllFlexGrpCat` (Section 5)**: `IsFlex`, `HasFlex`,
   `isFlex_iff_assocNeg_eq_op`, torsor structure on flex points of `Shift c` over
   `AddSubgroup.torsionBy A 3` (`\label{62}`), equivalence of categories between `AddCommGrpCat`
   and `EllFlexGrpCat`, and embedding of any elliptic group into an elliptic group with a flex
   point via `AddCommGrpCat.enoughInjectives`.
3. **Pointwise elliptic group `S →ₑ T` (Section 6)**: `EllipticGroup (S →ₑ T)`,
   `homShiftZeroEquiv` (`\label{mor0b}`) with naturality in `A`, `homShiftOneIntEquiv`
   (`\label{mor1b}` (i)), and the exact repaired isomorphism `homShiftOneZModPowEquiv`
   (`\label{mor1b}` (ii)) over `AddSubgroup.torsionBy B (3 ^ (k + 1))`.

## Main declarations

- `EllipticGroup.EllGrpCat`, `EllipticGroup.EllGrpCat.instHasLimitsOfShape`,
  `EllipticGroup.EllGrpCat.instHasTerminal`, `EllipticGroup.EllGrpCat.instHasBinaryProducts`.
- `EllipticGroup.IsFlex`, `EllipticGroup.HasFlex`,
  `EllipticGroup.terminalFrom_hasSection_iff_hasFlex`,
  `EllipticGroup.isFlex_iff_assocNeg_eq_op`, `EllipticGroup.Shift.hasFlex_iff`,
  `EllipticGroup.Shift.addTorsorFlex`, `EllipticGroup.EllFlexGrpCat`,
  `EllipticGroup.addCommGrpEquivEllFlex`, `EllipticGroup.exists_injective_hom_hasFlex`.
- `EllipticGroup.Hom.instEllipticGroup`, `EllipticGroup.Shift.homShiftZeroEquiv`,
  `EllipticGroup.Shift.homShiftOneIntEquiv`,
  `EllipticGroup.Shift.isEmpty_hom_shift_one_zmod_pow_iff`,
  `EllipticGroup.Shift.homShiftOneZModPowEquiv`.

## Source correspondence

- Section 3.1 (limits and products in `Ell`): `EllipticGroup.EllGrpCat`,
  `EllipticGroup.EllGrpCat.instHasLimitsOfShape`,
  `EllipticGroup.EllGrpCat.instHasBinaryProducts`.
- Section 5, paragraph 2 (terminal object and flex sections):
  `EllipticGroup.EllGrpCat.instHasTerminal`,
  `EllipticGroup.terminalFrom_hasSection_iff_hasFlex`.
- Section 5, Lemma (inverse at flex point): `EllipticGroup.isFlex_iff_assocNeg_eq_op`.
- Section 5, Lemma `\label{62}`: `EllipticGroup.Shift.hasFlex_iff`,
  `EllipticGroup.Shift.addTorsorFlex`.
- Section 5, Lemma (flex equivalence `Ab ≌ Ell^Flex`): `EllipticGroup.EllFlexGrpCat`,
  `EllipticGroup.hasFlex_iff_exists_equiv_shift_zero`,
  `EllipticGroup.addCommGrpEquivEllFlex`.
- Section 5, Lemma (embedding into elliptic group with flex):
  `EllipticGroup.exists_injective_hom_hasFlex`.
- Section 6, Lemma and Corollary (`Hom(S, T)`): `EllipticGroup.Hom.instEllipticGroup`.
- Section 6, Lemma `\label{mor0b}`: `EllipticGroup.Shift.homShiftZeroEquiv`,
  `EllipticGroup.Shift.homShiftZeroEquiv_natural`.
- Section 6, Lemma `\label{mor1b}` (i): `EllipticGroup.Shift.homShiftOneIntEquiv`.
- Section 6, Lemma `\label{mor1b}` (ii) [repaired]:
  `EllipticGroup.Shift.isEmpty_hom_shift_one_zmod_pow_iff`,
  `EllipticGroup.Shift.homShiftOneZModPowEquiv`.

## Formalization notes

Lemma `\label{mor1b}` (ii) states that `Hom(_1(ℤ/3^kℤ), _b B) ≃ _b B` whenever
`3^k b ∈ 3^{k+1} B`; this is formalized in its sharp corrected form over the
`3^{k+1}`-torsion subgroup `_{b - 3 f₀} Ann_{3^{k+1}}(B)`.
-/

@[expose] public section

namespace Papers.arxiv_2201_05553

open CategoryTheory CategoryTheory.Limits

open scoped EllipticGroup

universe u v w

namespace EllipticGroup

/-! ### Bundled Category `EllGrpCat` and Limits (Section 3.1) -/

/-- The bundled category `EllGrpCat` of elliptic groups and elliptic group morphisms. -/
structure EllGrpCat : Type (u + 1) where
  /-- The underlying carrier type of an elliptic group. -/
  carrier : Type u
  /-- The elliptic group structure on `carrier`. -/
  [str : EllipticGroup carrier]

instance EllGrpCat.instEllipticGroup (X : EllGrpCat.{u}) : EllipticGroup X.carrier := X.str

initialize_simps_projections EllGrpCat (carrier → coe, -str)

namespace EllGrpCat

instance : CoeSort EllGrpCat.{u} (Type u) :=
  ⟨EllGrpCat.carrier⟩

/-- Construct a bundled object `EllGrpCat.of S` from a type with `[EllipticGroup S]`. -/
abbrev of (S : Type u) [EllipticGroup S] : EllGrpCat.{u} := ⟨S⟩

/-- Morphisms in `EllGrpCat` are bundled `EllipticGroup.Hom`s. -/
@[ext]
structure Hom (X Y : EllGrpCat.{u}) where
  /-- The underlying `EllipticGroup.Hom`. -/
  hom : X →ₑ Y

instance : Category EllGrpCat.{u} where
  Hom X Y := Hom X Y
  id X := ⟨EllipticGroup.Hom.id X⟩
  comp f g := ⟨g.hom.comp f.hom⟩

instance : ConcreteCategory EllGrpCat.{u} (· →ₑ ·) where
  hom := Hom.hom
  ofHom := Hom.mk

/-- Typecheck an `EllipticGroup.Hom` as a morphism in `EllGrpCat`. -/
abbrev ofHom {X Y : Type u} [EllipticGroup X] [EllipticGroup Y] (f : X →ₑ Y) :
    of X ⟶ of Y :=
  ConcreteCategory.ofHom (C := EllGrpCat) f

@[simp]
theorem coe_id {X : EllGrpCat.{u}} : (𝟙 X : X → X) = id := rfl

@[simp]
theorem coe_comp {X Y Z : EllGrpCat.{u}} {f : X ⟶ Y} {g : Y ⟶ Z} :
    (f ≫ g : X → Z) = g ∘ f := rfl

@[ext]
theorem ext {X Y : EllGrpCat.{u}} {f g : X ⟶ Y} (h : ∀ x : X, f x = g x) : f = g :=
  ConcreteCategory.hom_ext _ _ h

@[simp]
theorem hom_ofHom {X Y : Type u} [EllipticGroup X] [EllipticGroup Y] (f : X →ₑ Y) :
    (ofHom f).hom = f := rfl

@[simp]
theorem ofHom_hom {X Y : EllGrpCat.{u}} (f : X ⟶ Y) :
    ofHom f.hom = f := rfl

instance : Inhabited EllGrpCat.{u} := ⟨of PUnit⟩

/-- Build an isomorphism in `EllGrpCat` from an `EllipticGroup.Equiv`. -/
def isoOfEquiv {X Y : EllGrpCat.{u}} (e : X ≃ₑ Y) : X ≅ Y where
  hom := ofHom e.toHom
  inv := ofHom e.symm.toHom
  hom_inv_id := ext fun x ↦ e.symm_apply_apply x
  inv_hom_id := ext fun y ↦ e.apply_symm_apply y

section Limits

variable {J : Type v} [Category.{w} J] (F : J ⥤ EllGrpCat.{u})

instance objEllipticGroup (j : J) : EllipticGroup ((F ⋙ forget EllGrpCat.{u}).obj j) :=
  (F.obj j).str

/-- Componentwise elliptic group structure on the sections of a diagram `F : J ⥤ EllGrpCat`. -/
instance sectionsEllipticGroup :
    EllipticGroup (F ⋙ forget EllGrpCat.{u}).sections where
  op s t :=
    ⟨fun j ↦ s.1 j ⋆ t.1 j, by
      intro i j f
      have hs : (F.map f).hom (s.1 i) = s.1 j := s.2 f
      have ht : (F.map f).hom (t.1 i) = t.1 j := t.2 f
      change (F.map f).hom (s.1 i ⋆ t.1 i) = s.1 j ⋆ t.1 j
      rw [(F.map f).hom.map_op, hs, ht]⟩
  op_comm s t := Subtype.ext <| funext fun j ↦ op_comm (s.1 j) (t.1 j)
  op_op_left s t := Subtype.ext <| funext fun j ↦ op_op_left (s.1 j) (t.1 j)
  op_entropic a b c d := Subtype.ext <| funext fun j ↦ op_entropic (a.1 j) (b.1 j) (c.1 j) (d.1 j)

/-- **Section 3.1**: Every small diagram in `EllGrpCat` has a limit computed componentwise. -/
noncomputable instance instHasLimitsOfShape [Small.{u} J] :
    HasLimitsOfShape J EllGrpCat.{u} where
  has_limit F := by
    let S := (F ⋙ forget EllGrpCat.{u}).sections
    let e : S ≃ Shrink S := equivShrink S
    let _instS : EllipticGroup (Shrink S) :=
      { op x y := e (e.symm x ⋆ e.symm y)
        op_comm x y := congrArg e (op_comm (e.symm x) (e.symm y))
        op_op_left x y := by
          rw [e.symm_apply_apply, op_op_left, e.apply_symm_apply]
        op_entropic a b c d := by
          rw [e.symm_apply_apply, e.symm_apply_apply,
            e.symm_apply_apply, e.symm_apply_apply, op_entropic] }
    let pt : EllGrpCat.{u} := of (Shrink S)
    let c : Cone F :=
      { pt := pt
        π :=
          { app j := ofHom
              { toFun x := (e.symm x).1 j
                map_op' x y := by
                  change (e.symm (e (e.symm x ⋆ e.symm y))).1 j = (e.symm x).1 j ⋆ (e.symm y).1 j
                  rw [e.symm_apply_apply]
                  rfl }
            naturality i j f := by
              ext x
              exact ((e.symm x).2 f).symm } }
    refine ⟨⟨c, IsLimit.mk
      (fun s ↦ ofHom
        { toFun a := e ⟨fun j ↦ s.π.app j a, fun f ↦ congrFun (congrArg DFunLike.coe
            (congrArg Hom.hom (s.π.naturality f))) a |>.symm⟩
          map_op' a b := by
            change e _ = e (e.symm (e _) ⋆ e.symm (e _))
            rw [e.symm_apply_apply, e.symm_apply_apply]
            exact congrArg e <| Subtype.ext <| funext fun j ↦ (s.π.app j).hom.map_op a b })
      (fun s j ↦ by
        ext a
        change (e.symm (e _)).1 j = s.π.app j a
        rw [e.symm_apply_apply])
      (fun s m hm ↦ by
        ext a
        have hsec : e.symm (m a) = ⟨fun j ↦ s.π.app j a, fun f ↦ congrFun (congrArg DFunLike.coe
            (congrArg Hom.hom (s.π.naturality f))) a |>.symm⟩ := by
          apply Subtype.ext
          funext j
          exact congrArg (fun k : _ ⟶ F.obj j ↦ k a) (hm j)
        have h1 : e (e.symm (m a)) = m a := e.apply_symm_apply (m a)
        rw [← h1, hsec]
        rfl)⟩⟩

/-- The singleton `PUnit` is terminal in `EllGrpCat`. -/
def isTerminalPUnit : IsTerminal (of PUnit.{u + 1}) :=
  IsTerminal.ofUniqueHom (fun _ ↦ ofHom ⟨fun _ ↦ PUnit.unit, fun _ _ ↦ rfl⟩)
    (fun _ _ ↦ ext fun _ ↦ rfl)

instance instHasTerminal : HasTerminal EllGrpCat.{u} :=
  isTerminalPUnit.hasTerminal

/-- Binary product `X × Y` is a categorical product in `EllGrpCat`. -/
def prodIsBinaryProduct (X Y : EllGrpCat.{u}) :
    IsLimit (BinaryFan.mk (ofHom (EllipticGroup.Hom.fst X Y))
      (ofHom (EllipticGroup.Hom.snd X Y))) :=
  BinaryFan.IsLimit.mk _
    (fun f g ↦ ofHom (f.hom.prod g.hom))
    (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl)
    (fun f g m hm₁ hm₂ ↦ by
      ext x
      apply Prod.ext
      · exact congrArg (fun k : _ ⟶ X ↦ k x) hm₁
      · exact congrArg (fun k : _ ⟶ Y ↦ k x) hm₂)

instance instHasBinaryProducts : HasBinaryProducts EllGrpCat.{u} :=
  @hasBinaryProducts_of_hasLimit_pair EllGrpCat.{u} _
    (fun {X Y} ↦ ⟨⟨_, prodIsBinaryProduct X Y⟩⟩)

end Limits

end EllGrpCat

/-! ### Flex Points, Torsor Structure, and `Ab ≌ Ell^Flex` (Section 5) -/

section Flex

section FlexElem

variable {S : Type*} [EllipticGroup S]

/-- An element `o : S` is a **flex point** of an elliptic group `S` if `o ⋆ o = o`. -/
def IsFlex (o : S) : Prop := o ⋆ o = o

@[simp, grind =]
theorem isFlex_iff (o : S) : IsFlex o ↔ o ⋆ o = o := Iff.rfl

end FlexElem

/-- An elliptic group `S` **has a flex point** if `∃ o : S, o ⋆ o = o`. -/
def HasFlex (S : Type*) [EllipticGroup S] : Prop := ∃ o : S, IsFlex o

theorem hasFlex_iff (S : Type*) [EllipticGroup S] : HasFlex S ↔ ∃ o : S, o ⋆ o = o := Iff.rfl

section FlexBasic

variable {S T : Type*} [EllipticGroup S] [EllipticGroup T]

theorem Hom.map_isFlex (f : S →ₑ T) {o : S} (ho : IsFlex o) : IsFlex (f o) := by
  rw [isFlex_iff, ← f.map_op, ho]

theorem Equiv.isFlex_map_iff (e : S ≃ₑ T) (o : S) : IsFlex (e o) ↔ IsFlex o :=
  ⟨fun h ↦ e.injective (by rw [e.map_op]; exact h), e.toHom.map_isFlex⟩

theorem HasFlex.of_hom {o : S} (ho : IsFlex o) (f : S →ₑ T) : HasFlex T :=
  ⟨f o, f.map_isFlex ho⟩

theorem Equiv.hasFlex_iff (e : S ≃ₑ T) : HasFlex S ↔ HasFlex T :=
  ⟨fun ⟨o, ho⟩ ↦ ⟨e o, e.toHom.map_isFlex ho⟩,
   fun ⟨o, ho⟩ ↦ ⟨e.symm o, e.symm.toHom.map_isFlex ho⟩⟩

end FlexBasic

/-- **Section 5 (Paragraph 2)**: The unique morphism `S →ₑ PUnit` to the terminal elliptic group
has a section iff `S` has a flex point. -/
theorem terminalFrom_hasSection_iff_hasFlex (S : Type u) [EllipticGroup S] :
    (∃ (f : EllGrpCat.of S ⟶ EllGrpCat.of PUnit) (s : EllGrpCat.of PUnit ⟶ EllGrpCat.of S),
      s ≫ f = 𝟙 _) ↔ HasFlex S := by
  constructor
  · rintro ⟨_, s, _⟩
    exact ⟨s PUnit.unit, s.hom.map_isFlex rfl⟩
  · rintro ⟨o, ho⟩
    refine ⟨EllGrpCat.ofHom ⟨fun _ ↦ PUnit.unit, fun _ _ ↦ rfl⟩,
      EllGrpCat.ofHom ⟨fun _ ↦ o, fun _ _ ↦ ho.symm⟩, ?_⟩
    ext x

/-- **Section 5, Lemma**: `c : S` is a flex point iff the inverse in `(S, +_c)` is `x ↦ x ⋆ c`. -/
theorem isFlex_iff_assocNeg_eq_op {S : Type*} [EllipticGroup S] (c : S) :
    IsFlex c ↔ ∀ x : S, assocNeg c x = x ⋆ c := by
  constructor
  · intro hc x
    rw [assocNeg_def, hc]
  · intro h
    have h0 := h c
    rw [assocNeg_def] at h0
    exact eq_of_leftMul_apply_eq (x := c) (by simpa only [leftMul_apply, op_comm c] using h0)

end Flex

section FlexShift

variable {A : Type*} [AddCommGroup A]

private lemma mem_torsionBy_int_iff {n : ℤ} {x : A} :
    x ∈ AddSubgroup.torsionBy A n ↔ n • x = 0 := Iff.rfl

@[grind =]
theorem Shift.isFlex_iff (c o : A) : IsFlex (⟨o⟩ : Shift c) ↔ 3 • o = c := by
  rw [EllipticGroup.isFlex_iff, Shift.ext_iff, Shift.op_val]
  dsimp only
  rw [show (3 : ℕ) • o = o + o + o by simp [succ_nsmul, add_assoc]]
  constructor
  · intro h
    rw [sub_sub] at h
    have h' : c = o + (o + o) := eq_add_of_sub_eq h
    rw [h']
    abel
  · intro h
    rw [← h]
    abel

/-- **Lemma `\label{62}` (existence)**: `_c A` has a flex point iff `c ∈ 3A`. -/
theorem Shift.hasFlex_iff (c : A) : HasFlex (Shift c) ↔ ∃ o : A, 3 • o = c := by
  simp only [EllipticGroup.hasFlex_iff]
  constructor
  · rintro ⟨⟨o⟩, ho⟩
    exact ⟨o, (Shift.isFlex_iff c o).mp ho⟩
  · rintro ⟨o, ho⟩
    exact ⟨⟨o⟩, (Shift.isFlex_iff c o).mpr ho⟩

/-- Subtype of all flex points in `Shift c`. -/
abbrev Shift.FlexPoints (c : A) : Type _ :=
  {o : Shift c // IsFlex o}

/-- **Lemma `\label{62}` (torsor)**: When `c = 3 • o₀`, the set of all flex points of `_c A` is
an additive torsor over `Ann₃(A) = AddSubgroup.torsionBy A (3 : ℤ)`. -/
@[instance_reducible]
def Shift.addTorsorFlex {c o₀ : A} (hc : 3 • o₀ = c) :
    AddTorsor (AddSubgroup.torsionBy A (3 : ℤ)) (Shift.FlexPoints c) where
  vadd t o :=
    ⟨⟨o.1.val + t.1⟩, by
      have ht : (3 : ℕ) • (t.1 : A) = 0 := by
        rw [← natCast_zsmul]
        exact mem_torsionBy_int_iff.mp t.2
      rw [Shift.isFlex_iff, smul_add, (Shift.isFlex_iff c o.1.val).mp o.2, ht, add_zero]⟩
  zero_vadd o := Subtype.ext (Shift.ext (add_zero o.1.val))
  add_vadd t₁ t₂ o := Subtype.ext (Shift.ext (by
    change o.1.val + (t₁.1 + t₂.1) = (o.1.val + t₂.1) + t₁.1
    abel))
  vsub o₁ o₂ :=
    ⟨o₁.1.val - o₂.1.val, by
      change (3 : ℤ) • (o₁.1.val - o₂.1.val) = 0
      rw [show (3 : ℤ) • (o₁.1.val - o₂.1.val) = (3 : ℕ) • (o₁.1.val - o₂.1.val) from
        natCast_zsmul (o₁.1.val - o₂.1.val) 3, smul_sub, (Shift.isFlex_iff c o₁.1.val).mp o₁.2,
        (Shift.isFlex_iff c o₂.1.val).mp o₂.2, sub_self]⟩
  nonempty := ⟨⟨⟨o₀⟩, (Shift.isFlex_iff c o₀).mpr hc⟩⟩
  vsub_vadd' o₁ o₂ := Subtype.ext (Shift.ext (by
    change o₂.1.val + (o₁.1.val - o₂.1.val) = o₁.1.val
    abel))
  vadd_vsub' t o := Subtype.ext (by
    change (o.1.val + t.1) - o.1.val = (t : A)
    abel)

end FlexShift

section FlexEquivalence

/-- **Section 5, Lemma (i)**: An elliptic group `S` is isomorphic to `_0 A` for some abelian
group `A` iff `S` has a flex point. -/
theorem hasFlex_iff_exists_equiv_shift_zero (S : Type u) [EllipticGroup S] :
    HasFlex S ↔ ∃ A : Type u, ∃ _ : AddCommGroup A, Nonempty (S ≃ₑ Shift (0 : A)) := by
  constructor
  · rintro ⟨o, ho⟩
    refine ⟨AssocAdd S o, inferInstance, ⟨?_⟩⟩
    have ho' : (⟨o ⋆ o⟩ : AssocAdd S o) = 0 := AssocAdd.ext ho
    let e₀ := equivShiftAssocAdd o
    exact e₀.trans
      { toFun x := ⟨x.val⟩
        invFun y := ⟨y.val⟩
        left_inv _ := rfl
        right_inv _ := rfl
        map_op' x y := Shift.ext (by simp [ho']) }
  · rintro ⟨A, _, ⟨e⟩⟩
    exact ⟨e.symm ⟨0⟩, e.symm.toHom.map_isFlex (by simp : IsFlex (⟨0⟩ : Shift (0 : A)))⟩

/-- The category `EllFlexGrpCat` of elliptic groups with a distinguished flex point and
flex-preserving elliptic group morphisms. -/
structure EllFlexGrpCat : Type (u + 1) where
  /-- The underlying elliptic group carrier. -/
  carrier : Type u
  /-- The elliptic group structure on `carrier`. -/
  [str : EllipticGroup carrier]
  /-- The distinguished flex point of `carrier`. -/
  flex : carrier
  /-- Proof that `flex ⋆ flex = flex`. -/
  isFlex : IsFlex flex

instance EllFlexGrpCat.instEllipticGroup (X : EllFlexGrpCat.{u}) : EllipticGroup X.carrier := X.str

namespace EllFlexGrpCat

instance : CoeSort EllFlexGrpCat.{u} (Type u) :=
  ⟨EllFlexGrpCat.carrier⟩

/-- Morphisms in `EllFlexGrpCat` are elliptic group morphisms preserving the chosen flex point. -/
@[ext]
structure Hom (X Y : EllFlexGrpCat.{u}) where
  /-- The underlying elliptic group morphism. -/
  hom : X →ₑ Y
  /-- Preservation of the distinguished flex point. -/
  map_flex : hom X.flex = Y.flex

instance : Category EllFlexGrpCat.{u} where
  Hom X Y := Hom X Y
  id X := ⟨EllipticGroup.Hom.id X, rfl⟩
  comp f g := ⟨g.hom.comp f.hom, by simp [f.map_flex, g.map_flex]⟩

@[simp]
theorem id_hom (X : EllFlexGrpCat.{u}) : (𝟙 X : X ⟶ X).hom = EllipticGroup.Hom.id X := rfl

@[simp]
theorem comp_hom {X Y Z : EllFlexGrpCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).hom = g.hom.comp f.hom := rfl

end EllFlexGrpCat

/-- Functor `Ab ⥤ Ell^Flex` sending an abelian group `A` to `(_0 A, 0)`. -/
def addCommGrpToEllFlex : AddCommGrpCat.{u} ⥤ EllFlexGrpCat.{u} where
  obj A := ⟨Shift (0 : A), ⟨0⟩, by simp⟩
  map f :=
    ⟨{ toFun x := ⟨f.hom x.val⟩
       map_op' x y := Shift.ext (by simp [map_sub]) },
     Shift.ext (map_zero f.hom)⟩
  map_id _ := EllFlexGrpCat.Hom.ext (EllipticGroup.Hom.ext (funext fun _ ↦ rfl))
  map_comp _ _ := EllFlexGrpCat.Hom.ext (EllipticGroup.Hom.ext (funext fun _ ↦ rfl))

/-- Functor `Ell^Flex ⥤ Ab` sending `(S, o)` to `(S, +_o)`. -/
def ellFlexToAddCommGrp : EllFlexGrpCat.{u} ⥤ AddCommGrpCat.{u} where
  obj X := AddCommGrpCat.of (AssocAdd X X.flex)
  map f := AddCommGrpCat.ofHom
    { toFun x := ⟨f.hom x.val⟩
      map_zero' := AssocAdd.ext f.map_flex
      map_add' x y := AssocAdd.ext <| by
        simp only [AssocAdd.val_add, assocAdd_def, f.hom.map_op, f.map_flex] }
  map_id _ := AddCommGrpCat.ext fun _ ↦ rfl
  map_comp _ _ := AddCommGrpCat.ext fun _ ↦ rfl

/-- Counit forward morphism for `addCommGrpEquivEllFlex`. -/
def ellFlexCounitHom (X : EllFlexGrpCat.{u}) :
    addCommGrpToEllFlex.obj (ellFlexToAddCommGrp.obj X) ⟶ X where
  hom :=
    { toFun x := x.val.val
      map_op' x y := by
        let vx : AssocAdd X X.flex := x.val
        let vy : AssocAdd X X.flex := y.val
        have hflex : (X.flex ⋆ X.flex : X) = X.flex := X.isFlex
        have h := op_eq_assocSub_assocSub X.flex vx.val vy.val
        rw [hflex] at h
        change ((0 : AssocAdd X X.flex) - vx - vy).val = vx.val ⋆ vy.val
        rw [AssocAdd.val_sub, AssocAdd.val_sub, AssocAdd.val_zero, ← h] }
  map_flex := rfl

/-- Counit inverse morphism for `addCommGrpEquivEllFlex`. -/
def ellFlexCounitInv (X : EllFlexGrpCat.{u}) :
    X ⟶ addCommGrpToEllFlex.obj (ellFlexToAddCommGrp.obj X) where
  hom :=
    { toFun x := ⟨⟨x⟩⟩
      map_op' x y := Shift.ext <| AssocAdd.ext <| by
        have hflex : (X.flex ⋆ X.flex : X) = X.flex := X.isFlex
        have h := op_eq_assocSub_assocSub X.flex x y
        rw [hflex] at h
        change x ⋆ y = ((0 : AssocAdd X X.flex) - (⟨x⟩ : AssocAdd X X.flex) -
          (⟨y⟩ : AssocAdd X X.flex)).val
        rw [AssocAdd.val_sub, AssocAdd.val_sub, AssocAdd.val_zero]
        exact h }
  map_flex := rfl

/-- **Section 5, Lemma (ii)**: Equivalence of categories `AddCommGrpCat ≌ EllFlexGrpCat`. -/
def addCommGrpEquivEllFlex : AddCommGrpCat.{u} ≌ EllFlexGrpCat.{u} where
  functor := addCommGrpToEllFlex
  inverse := ellFlexToAddCommGrp
  unitIso := NatIso.ofComponents
    (fun A ↦ AddEquiv.toAddCommGrpIso (Shift.assocAddEquiv (0 : A) 0))
    (fun {A B} f ↦ by
      ext (x : A)
      apply AssocAdd.ext
      apply Shift.ext
      change f.hom x + (0 : B) = f.hom (x + (0 : A))
      simp only [add_zero])
  counitIso := NatIso.ofComponents
    (fun X ↦
      { hom := ellFlexCounitHom X
        inv := ellFlexCounitInv X
        hom_inv_id := EllFlexGrpCat.Hom.ext (EllipticGroup.Hom.ext (funext fun _ ↦ rfl))
        inv_hom_id := EllFlexGrpCat.Hom.ext (EllipticGroup.Hom.ext (funext fun _ ↦ rfl)) })
    (fun _ ↦ EllFlexGrpCat.Hom.ext (EllipticGroup.Hom.ext (funext fun _ ↦ rfl)))
  functor_unitIso_comp A := by
    apply EllFlexGrpCat.Hom.ext
    apply EllipticGroup.Hom.ext
    funext x
    apply Shift.ext
    change x.val + (0 : A) = x.val
    exact add_zero x.val

/-- **Section 5, Lemma**: Every elliptic group `S` admits an injective morphism into an elliptic
group `T` having a flex point (constructed via `AddCommGrpCat.enoughInjectives` when nonempty). -/
theorem exists_injective_hom_hasFlex (S : Type u) [EllipticGroup S] :
    ∃ (T : Type u) (_ : EllipticGroup T) (κ : S →ₑ T), Function.Injective κ ∧ HasFlex T := by
  by_cases hS : Nonempty S
  · obtain ⟨o⟩ := hS
    let A := AssocAdd S o
    let c : A := ⟨o ⋆ o⟩
    let pres := (AddCommGrpCat.enoughInjectives.presentation (AddCommGrpCat.of A)).some
    have hinj : Function.Injective pres.f.hom :=
      (AddCommGrpCat.mono_iff_injective pres.f).mp pres.mono
    have hinjPres : Injective pres.J := pres.injective
    let m : AddCommGrpCat.of (ULift.{u} ℤ) ⟶ AddCommGrpCat.of (ULift.{u} ℤ) :=
      AddCommGrpCat.ofHom
        { toFun x := ⟨3 * x.down⟩
          map_zero' := ULift.ext (by simp)
          map_add' x y := ULift.ext (by dsimp; ring) }
    have hmMono : Mono m := by
      rw [AddCommGrpCat.mono_iff_injective]
      intro x y h
      have h' : 3 * x.down = 3 * y.down := congrArg ULift.down h
      exact ULift.ext (by omega)
    let g0 : AddCommGrpCat.of (ULift.{u} ℤ) ⟶ pres.J :=
      AddCommGrpCat.ofHom
        { toFun x := x.down • pres.f.hom c
          map_zero' := by simp
          map_add' x y := by dsimp; rw [add_zsmul] }
    obtain ⟨g, hg⟩ := hinjPres.factors g0 m
    let u1 : ULift.{u} ℤ := ULift.up (1 : ℤ)
    have hu : (3 : ℕ) • g u1 = pres.f.hom c := by
      have hg1 := congrArg (fun k : _ ⟶ pres.J ↦ k u1) hg
      change g (m u1) = g0 u1 at hg1
      have hm1 : m u1 = (3 : ℕ) • u1 := by
        apply ULift.ext
        change (3 : ℤ) * 1 = ((3 : ℕ) • u1).down
        simp [u1]
      rw [hm1, map_nsmul] at hg1
      simpa [g0, u1] using hg1
    let κ : S →ₑ Shift (pres.f.hom c) :=
      (Shift.homOfAddMonoidHom pres.f.hom c).comp (equivShiftAssocAdd o).toHom
    have hκ : Function.Injective κ := by
      intro x y h
      apply (equivShiftAssocAdd o).injective
      apply Shift.ext
      exact hinj (congrArg Shift.val h)
    exact ⟨Shift (pres.f.hom c), inferInstance, κ, hκ, ⟨⟨g u1⟩, (Shift.isFlex_iff _ _).mpr hu⟩⟩
  · refine ⟨PUnit.{u + 1}, inferInstance, ⟨fun x ↦ absurd ⟨x⟩ hS, fun x ↦ absurd ⟨x⟩ hS⟩,
      fun x ↦ absurd ⟨x⟩ hS, ⟨PUnit.unit, rfl⟩⟩

end FlexEquivalence

/-! ### Pointwise Elliptic Group on `Hom` and Examples (Section 6) -/

section HomEllipticGroup

/-- **Section 6, Lemma & Corollary**: The set of morphisms `S →ₑ T` is an elliptic group under
pointwise operation `(f ⋆ g)(s) = f(s) ⋆ g(s)`. -/
instance Hom.instEllipticGroup {S T : Type*} [EllipticGroup S] [EllipticGroup T] :
    EllipticGroup (S →ₑ T) where
  op f g :=
    { toFun s := f s ⋆ g s
      map_op' x y := by
        simp only [Hom.map_op]
        exact op_medial (f x) (f y) (g x) (g y) }
  op_comm f g := Hom.ext (funext fun s ↦ op_comm (f s) (g s))
  op_op_left f g := Hom.ext (funext fun s ↦ op_op_left (f s) (g s))
  op_entropic a b c d := Hom.ext (funext fun s ↦ op_entropic (a s) (b s) (c s) (d s))

@[simp, grind =]
theorem Hom.op_apply {S T : Type*} [EllipticGroup S] [EllipticGroup T]
    (f g : S →ₑ T) (s : S) : (f ⋆ g) s = f s ⋆ g s := rfl

end HomEllipticGroup

namespace Shift

section Mor0b

variable {B : Type*} [AddCommGroup B]

private lemma zmod3_three_nsmul (x : ZMod 3) : 3 • x = 0 := by
  fin_cases x <;> decide

/-- Auxiliary additive homomorphism `ℤ/3ℤ →+ B` determined by a `3`-torsion element `t`. -/
def zmod3AddHom (t : AddSubgroup.torsionBy B (3 : ℤ)) : ZMod 3 →+ B where
  toFun k := k.val • (t : B)
  map_zero' := by simp
  map_add' x y := by
    have ht : (3 : ℕ) • (t : B) = 0 := by
      rw [← natCast_zsmul]
      exact t.2
    rw [ZMod.val_add]
    have hq := Nat.div_add_mod (x.val + y.val) 3
    conv_rhs =>
      rw [← add_nsmul, ← hq, add_nsmul, mul_nsmul, ht, smul_zero, zero_add]

@[simp]
theorem zmod3AddHom_apply (t : AddSubgroup.torsionBy B (3 : ℤ)) (k : ZMod 3) :
    zmod3AddHom t k = k.val • (t : B) := rfl

/-- **Lemma `\label{mor0b}` (empty case)**: If `b ∉ 3B`, then `_0 A →ₑ _b B` is empty. -/
theorem isEmpty_hom_shift_zero_of_not_mem {A : Type*} [AddCommGroup A]
    (b : B) (hb : ¬ ∃ f₀ : B, 3 • f₀ = b) :
    IsEmpty (Shift (0 : A) →ₑ Shift b) := by
  rw [← not_nonempty_iff, nonempty_hom_iff]
  rintro ⟨f₀, _, ⟨f₁, rfl⟩, hc⟩
  rw [map_zero, add_zero] at hc
  exact hb ⟨f₀, hc⟩

/-- Linear-torsion part of a morphism `Shift 0 →ₑ Shift b` used in `homShiftZeroEquiv`. -/
def homShiftZeroTorsion {A : Type*} [AddCommGroup A] {b : B} (f₀ : B) (hb : 3 • f₀ = b)
    (φ : Shift (0 : A) →ₑ Shift b) : AddSubgroup.torsionBy B (3 : ℤ) :=
  ⟨(φ ⟨0⟩).val - f₀, by
    change (3 : ℤ) • ((φ ⟨0⟩).val - f₀) = 0
    rw [show (3 : ℤ) • ((φ ⟨0⟩).val - f₀) = (3 : ℕ) • ((φ ⟨0⟩).val - f₀) from
      natCast_zsmul ((φ ⟨0⟩).val - f₀) 3, smul_sub]
    have hc := Shift.hom_compat φ
    simp only [sub_self, add_zero] at hc
    rw [hc, ← hb, sub_self]⟩

/-- **Lemma `\label{mor0b}` (nonempty case)**: If `b = 3 • f₀`, then
`(Shift 0 →ₑ Shift b) ≃ₑ Shift (0 : (ZMod 3 × A →+ B))`. -/
def homShiftZeroEquiv (A : Type*) [AddCommGroup A] {b : B} (f₀ : B) (hb : 3 • f₀ = b) :
    (Shift (0 : A) →ₑ Shift b) ≃ₑ Shift (0 : (ZMod 3 × A) →+ B) where
  toFun φ :=
    ⟨(zmod3AddHom (homShiftZeroTorsion f₀ hb φ)).coprod
      (AddMonoidHom.mk' (fun x ↦ (φ ⟨x⟩).val - (φ ⟨0⟩).val) (Shift.hom_linear_add φ))⟩
  invFun ψ :=
    { toFun x := ⟨f₀ + ψ.val (1, 0) + ψ.val (0, x.val)⟩
      map_op' x y := Shift.ext <| by
        simp only [Shift.op_val, ← hb]
        have h3 : (3 : ℕ) • ψ.val (1, 0) = 0 := by
          rw [← map_nsmul, show (3 : ℕ) • ((1 : ZMod 3), (0 : A)) = (0, 0) by
            ext
            · exact zmod3_three_nsmul 1
            · simp, show ((0 : ZMod 3), (0 : A)) = 0 from rfl, map_zero]
        have hsub : ψ.val (0, 0 - x.val - y.val) = -ψ.val (0, x.val) - ψ.val (0, y.val) := by
          rw [show (0 - x.val - y.val : A) = -(x.val + y.val) by abel,
            show ((0 : ZMod 3), -(x.val + y.val)) = -((0 : ZMod 3), x.val) - ((0 : ZMod 3), y.val)
              by ext <;> simp; abel,
            map_sub, map_neg]
        rw [hsub, show (3 : ℕ) • f₀ = f₀ + f₀ + f₀ by simp [succ_nsmul, add_assoc]]
        have h3' : ψ.val (1, 0) + ψ.val (1, 0) + ψ.val (1, 0) = 0 := by
          simpa [succ_nsmul, add_assoc] using h3
        calc f₀ + ψ.val (1, 0) + (-ψ.val (0, x.val) - ψ.val (0, y.val))
          _ = f₀ + ψ.val (1, 0) + (-ψ.val (0, x.val) - ψ.val (0, y.val)) +
              (ψ.val (1, 0) + ψ.val (1, 0) + ψ.val (1, 0)) -
              (ψ.val (1, 0) + ψ.val (1, 0) + ψ.val (1, 0)) := by abel
          _ = (f₀ + f₀ + f₀) - (f₀ + ψ.val (1, 0) + ψ.val (0, x.val)) -
              (f₀ + ψ.val (1, 0) + ψ.val (0, y.val)) +
              (ψ.val (1, 0) + ψ.val (1, 0) + ψ.val (1, 0)) := by abel
          _ = (f₀ + f₀ + f₀) - (f₀ + ψ.val (1, 0) + ψ.val (0, x.val)) -
              (f₀ + ψ.val (1, 0) + ψ.val (0, y.val)) := by rw [h3', add_zero] }
  left_inv φ := by
    ext x
    change f₀ + ((1 : ZMod 3).val • ((φ ⟨0⟩).val - f₀) + ((φ ⟨0⟩).val - (φ ⟨0⟩).val)) +
      ((0 : ZMod 3).val • ((φ ⟨0⟩).val - f₀) + ((φ ⟨x.val⟩).val - (φ ⟨0⟩).val)) = (φ x).val
    simp only [ZMod.val_one, one_smul, ZMod.val_zero, zero_smul, sub_self, add_zero, zero_add]
    have hx : x = ⟨x.val⟩ := rfl
    rw [← hx]
    abel
  right_inv ψ := by
    apply Shift.ext
    ext p
    rcases p with ⟨k, a⟩
    have hsplit : ψ.val (k, a) = k.val • ψ.val (1, 0) + ψ.val (0, a) := by
      have hk : (k, a) = k.val • ((1 : ZMod 3), (0 : A)) + ((0 : ZMod 3), a) := by
        ext <;> simp
      conv_lhs => rw [hk, map_add, map_nsmul]
    have h00 : ψ.val (0, 0) = 0 := ψ.val.map_zero
    change k.val • ((f₀ + ψ.val (1, 0) + ψ.val (0, 0)) - f₀) +
      ((f₀ + ψ.val (1, 0) + ψ.val (0, a)) - (f₀ + ψ.val (1, 0) + ψ.val (0, 0))) = ψ.val (k, a)
    rw [h00, hsplit]
    simp only [add_zero, add_sub_cancel_left]
  map_op' φ₁ φ₂ := by
    apply Shift.ext
    ext p
    rcases p with ⟨k, a⟩
    change k.val • (((φ₁ ⋆ φ₂) ⟨0⟩).val - f₀) +
        (((φ₁ ⋆ φ₂) ⟨a⟩).val - ((φ₁ ⋆ φ₂) ⟨0⟩).val) =
      0 - (k.val • ((φ₁ ⟨0⟩).val - f₀) + ((φ₁ ⟨a⟩).val - (φ₁ ⟨0⟩).val)) -
        (k.val • ((φ₂ ⟨0⟩).val - f₀) + ((φ₂ ⟨a⟩).val - (φ₂ ⟨0⟩).val))
    have h0 : ((φ₁ ⋆ φ₂) ⟨0⟩).val - f₀ =
        -(((φ₁ ⟨0⟩).val - f₀) + ((φ₂ ⟨0⟩).val - f₀)) := by
      have hsub : b - (φ₁ ⟨0⟩).val - (φ₂ ⟨0⟩).val - f₀ =
          (f₀ + f₀ + f₀) - (φ₁ ⟨0⟩).val - (φ₂ ⟨0⟩).val - f₀ := by
        have hb3 : b = f₀ + f₀ + f₀ := by
          rw [← hb]
          simp [succ_nsmul, add_assoc]
        exact congrArg (fun t ↦ t - (φ₁ ⟨0⟩).val - (φ₂ ⟨0⟩).val - f₀) hb3
      change b - (φ₁ ⟨0⟩).val - (φ₂ ⟨0⟩).val - f₀ = _
      rw [hsub]
      abel
    have ha : ((φ₁ ⋆ φ₂) ⟨a⟩).val - ((φ₁ ⋆ φ₂) ⟨0⟩).val =
        -(((φ₁ ⟨a⟩).val - (φ₁ ⟨0⟩).val) + ((φ₂ ⟨a⟩).val - (φ₂ ⟨0⟩).val)) := by
      change (b - (φ₁ ⟨a⟩).val - (φ₂ ⟨a⟩).val) - (b - (φ₁ ⟨0⟩).val - (φ₂ ⟨0⟩).val) = _
      abel
    rw [h0, ha, smul_neg, smul_add]
    abel

@[simp]
theorem homShiftZeroEquiv_apply (A : Type*) [AddCommGroup A] {b : B} (f₀ : B)
    (hb : 3 • f₀ = b) (φ : Shift (0 : A) →ₑ Shift b) (p : ZMod 3 × A) :
    (homShiftZeroEquiv A f₀ hb φ).val p =
      p.1.val • ((φ ⟨0⟩).val - f₀) + ((φ ⟨p.2⟩).val - (φ ⟨0⟩).val) := rfl

/-- Canonical elliptic group morphism `_0 A' →ₑ _0 A` induced by `g : A' →+ A`. -/
def homOfAddMonoidHomZero {A A' : Type*} [AddCommGroup A] [AddCommGroup A']
    (g : A' →+ A) : Shift (0 : A') →ₑ Shift (0 : A) where
  toFun x := ⟨g x.val⟩
  map_op' x y := Shift.ext (by simp [map_sub])

@[simp]
theorem homOfAddMonoidHomZero_apply {A A' : Type*} [AddCommGroup A] [AddCommGroup A']
    (g : A' →+ A) (x : Shift (0 : A')) :
    homOfAddMonoidHomZero g x = ⟨g x.val⟩ := rfl

/-- Naturality of `homShiftZeroEquiv` with respect to additive morphisms `g : A' →+ A`. -/
theorem homShiftZeroEquiv_natural {A A' : Type*} [AddCommGroup A] [AddCommGroup A']
    {b : B} (f₀ : B) (hb : 3 • f₀ = b) (g : A' →+ A)
    (φ : Shift (0 : A) →ₑ Shift b) (p : ZMod 3 × A') :
    (homShiftZeroEquiv A' f₀ hb (φ.comp (homOfAddMonoidHomZero g))).val p =
      (homShiftZeroEquiv A f₀ hb φ).val (p.1, g p.2) := by
  simp only [homShiftZeroEquiv_apply, Hom.comp_apply, homOfAddMonoidHomZero_apply]
  rw [map_zero g]

end Mor0b

section Mor1b

variable {B : Type*} [AddCommGroup B]

/-- **Lemma `\label{mor1b}` (i)**: `Hom(_1 ℤ, _b B) ≃ₑ _b B`. -/
def homShiftOneIntEquiv (b : B) : (Shift (1 : ℤ) →ₑ Shift b) ≃ₑ Shift b where
  toFun φ := φ ⟨0⟩
  invFun f₀ :=
    { toFun n := ⟨f₀.val + n.val • (b - 3 • f₀.val)⟩
      map_op' x y := Shift.ext <| by
        simp only [Shift.op_val, zsmul_sub, sub_zsmul, one_zsmul]
        rw [show (3 : ℕ) • f₀.val = f₀.val + f₀.val + f₀.val by simp [succ_nsmul, add_assoc]]
        abel }
  left_inv φ := by
    ext ⟨n⟩
    have hcompat := Shift.hom_compat φ
    have hc : (φ ⟨1⟩).val - (φ ⟨0⟩).val = b - 3 • (φ ⟨0⟩).val :=
      eq_sub_of_add_eq' hcompat
    have hlin : (φ ⟨n⟩).val - (φ ⟨0⟩).val = n • ((φ ⟨1⟩).val - (φ ⟨0⟩).val) := by
      let f₁ : ℤ →+ B := AddMonoidHom.mk' (fun m ↦ (φ ⟨m⟩).val - (φ ⟨0⟩).val)
        (Shift.hom_linear_add φ)
      change f₁ n = n • f₁ (1 : ℤ)
      rw [← map_zsmul f₁ n (1 : ℤ)]
      simp
    change (φ ⟨0⟩).val + n • (b - 3 • (φ ⟨0⟩).val) = (φ ⟨n⟩).val
    rw [← hc, ← hlin]
    abel
  right_inv f₀ := by
    apply Shift.ext
    change f₀.val + (0 : ℤ) • (b - 3 • f₀.val) = f₀.val
    rw [zero_zsmul, add_zero]
  map_op' _ _ := rfl

@[simp, grind =]
theorem homShiftOneIntEquiv_apply (b : B) (φ : Shift (1 : ℤ) →ₑ Shift b) :
    homShiftOneIntEquiv b φ = φ ⟨0⟩ := rfl

theorem zpow3_zsmul_eq {k : ℕ} {b f₀ : B} (h : (3 ^ (k + 1) : ℕ) • f₀ = (3 ^ k : ℕ) • b) :
    ((3 ^ (k + 1) : ℕ) : ℤ) • (b - 3 • f₀) = 0 := by
  rw [natCast_zsmul, smul_sub,
    show (3 ^ (k + 1) : ℕ) • ((3 : ℕ) • f₀) = (3 : ℕ) • ((3 ^ (k + 1) : ℕ) • f₀) by
      rw [smul_comm],
    h, ← mul_nsmul', ← pow_succ', show (3 : ℕ) ^ (k + 1) = (3 ^ k) * 3 from pow_succ 3 k,
    mul_comm (3 ^ k) 3, ← pow_succ', sub_self]

/-- **Lemma `\label{mor1b}` (ii), emptiness criterion**: `Hom(_1(ℤ/3^kℤ), _b B)` is empty iff
`3^k • b ∉ 3^{k+1} B`. -/
theorem isEmpty_hom_shift_one_zmod_pow_iff (k : ℕ) (b : B) :
    IsEmpty (Shift (1 : ZMod (3 ^ k)) →ₑ Shift b) ↔
      ¬ ∃ f₀ : B, (3 ^ (k + 1) : ℕ) • f₀ = (3 ^ k : ℕ) • b := by
  rw [← not_nonempty_iff, not_iff_not, nonempty_hom_iff]
  constructor
  · rintro ⟨f₀, _, ⟨f₁, rfl⟩, hc⟩
    refine ⟨f₀, ?_⟩
    have h0 : (3 ^ k : ℕ) • f₁ 1 = 0 := by
      rw [← map_nsmul, show (3 ^ k : ℕ) • (1 : ZMod (3 ^ k)) = 0 by simp, map_zero]
    have hmul := congrArg (fun x : B ↦ (3 ^ k : ℕ) • x) hc
    simp only [smul_add, h0, add_zero, ← mul_nsmul'] at hmul
    rw [← pow_succ] at hmul
    exact hmul
  · rintro ⟨f₀, hf₀⟩
    have hz : (3 ^ k : ℕ) • (b - 3 • f₀) = 0 := by
      rw [smul_sub, ← mul_nsmul', ← pow_succ, hf₀, sub_self]
    let f₁ : ZMod (3 ^ k) →+ B :=
      { toFun n := n.val • (b - 3 • f₀)
        map_zero' := by simp
        map_add' x y := by
          have _instNe : NeZero (3 ^ k) := ⟨pow_ne_zero k (by decide)⟩
          rw [ZMod.val_add]
          have hq := Nat.div_add_mod (x.val + y.val) (3 ^ k)
          conv_rhs =>
            rw [← add_nsmul, ← hq, add_nsmul, mul_nsmul, hz, smul_zero, zero_add] }
    have h1 : f₁ 1 = b - 3 • f₀ := by
      rcases k with _ | k
      · have h0 : b - 3 • f₀ = 0 := by simpa [sub_eq_zero] using hf₀.symm
        simp [f₁, h0]
      · have hlt : 1 < 3 ^ (k + 1) := one_lt_pow₀ (by decide) (Nat.succ_ne_zero k)
        change ((1 : ZMod (3 ^ (k + 1))).val) • (b - 3 • f₀) = b - 3 • f₀
        have hv : (1 : ZMod (3 ^ (k + 1))).val = 1 :=
          (ZMod.val_one_eq_one_mod _).trans (Nat.mod_eq_of_lt hlt)
        rw [hv, one_smul]
    exact ⟨f₀, f₁ 1, ⟨f₁, rfl⟩, by rw [h1]; abel⟩

/-- Auxiliary additive homomorphism `ℤ/3^kℤ →+ B` determined by a `3^k`-torsion element. -/
def zmodPowAddHom {k : ℕ} (c₀ : B) (hc₀ : (3 ^ k : ℕ) • c₀ = 0) :
    ZMod (3 ^ k) →+ B where
  toFun n := n.val • c₀
  map_zero' := by simp
  map_add' x y := by
    have _instNe : NeZero (3 ^ k) := ⟨pow_ne_zero k (by decide)⟩
    rw [ZMod.val_add]
    have hq := Nat.div_add_mod (x.val + y.val) (3 ^ k)
    conv_rhs =>
      rw [← add_nsmul, ← hq, add_nsmul, mul_nsmul, hc₀, smul_zero, zero_add]

private lemma zmodPowAddHom_apply_one {k : ℕ} (c₀ : B) (hc₀ : (3 ^ k : ℕ) • c₀ = 0) :
    zmodPowAddHom c₀ hc₀ 1 = c₀ := by
  rcases k with _ | k
  · have h0 : c₀ = 0 := by simpa using hc₀
    change (1 : ZMod (3 ^ 0)).val • c₀ = c₀
    exact h0.symm ▸ smul_zero _
  · have hlt : 1 < 3 ^ (k + 1) := one_lt_pow₀ (by decide) (Nat.succ_ne_zero k)
    change (1 : ZMod (3 ^ (k + 1))).val • c₀ = c₀
    have hv : (1 : ZMod (3 ^ (k + 1))).val = 1 :=
      (ZMod.val_one_eq_one_mod _).trans (Nat.mod_eq_of_lt hlt)
    rw [hv, one_smul]

/-- **Lemma `\label{mor1b}` (ii), corrected nonempty isomorphism**: Whenever
`3^{k+1} • f₀ = 3^k • b`, `Hom(_1(ℤ/3^kℤ), _b B)` is isomorphic as an elliptic group to
`_{b - 3 f₀} Ann_{3^{k+1}}(B)`, via `φ ↦ φ(0) - f₀`. -/
def homShiftOneZModPowEquiv (k : ℕ) {b : B} (f₀ : B)
    (hf₀ : (3 ^ (k + 1) : ℕ) • f₀ = (3 ^ k : ℕ) • b) :
    (Shift (1 : ZMod (3 ^ k)) →ₑ Shift b) ≃ₑ
      Shift (⟨b - 3 • f₀, by
          change ((3 : ℤ) ^ (k + 1)) • (b - 3 • f₀) = 0
          rw [show ((3 : ℤ) ^ (k + 1)) = ((3 ^ (k + 1) : ℕ) : ℤ) by push_cast; rfl]
          exact zpow3_zsmul_eq hf₀⟩ :
        AddSubgroup.torsionBy B ((3 : ℤ) ^ (k + 1))) where
  toFun φ :=
    ⟨⟨(φ ⟨0⟩).val - f₀, by
      change ((3 : ℤ) ^ (k + 1)) • ((φ ⟨0⟩).val - f₀) = 0
      rw [show ((3 : ℤ) ^ (k + 1)) = ((3 ^ (k + 1) : ℕ) : ℤ) by push_cast; rfl, natCast_zsmul]
      have hc := Shift.hom_compat φ
      have h0 : (3 ^ k : ℕ) • ((φ ⟨1⟩).val - (φ ⟨0⟩).val) = 0 := by
        let f₁ : ZMod (3 ^ k) →+ B := AddMonoidHom.mk' (fun x ↦ (φ ⟨x⟩).val - (φ ⟨0⟩).val)
          (Shift.hom_linear_add φ)
        change (3 ^ k : ℕ) • f₁ 1 = 0
        rw [← map_nsmul, show (3 ^ k : ℕ) • (1 : ZMod (3 ^ k)) = 0 by simp, map_zero]
      have hmul := congrArg (fun x : B ↦ (3 ^ k : ℕ) • x) hc
      simp only [smul_add, h0, add_zero, ← mul_nsmul'] at hmul
      rw [← pow_succ] at hmul
      rw [smul_sub, hmul, hf₀, sub_self]⟩⟩
  invFun t :=
    let c₀ : B := b - 3 • (f₀ + t.val.1)
    have hc₀ : (3 ^ k : ℕ) • c₀ = 0 := by
      have ht : (3 ^ (k + 1) : ℕ) • (t.val : B) = 0 := by
        rw [← natCast_zsmul]
        rw [show ((3 ^ (k + 1) : ℕ) : ℤ) = (3 : ℤ) ^ (k + 1) by push_cast; rfl]
        exact t.val.2
      simp only [c₀, smul_sub, smul_add, ← mul_nsmul']
      rw [← pow_succ, hf₀, ht, add_zero, sub_self]
    let g := zmodPowAddHom c₀ hc₀
    { toFun n := ⟨f₀ + t.val.1 + g n.val⟩
      map_op' x y := Shift.ext <| by
        simp only [Shift.op_val]
        have h3 : (3 : ℕ) • (f₀ + t.val.1) =
            (f₀ + t.val.1) + (f₀ + t.val.1) + (f₀ + t.val.1) := by
          simp only [succ_nsmul, zero_nsmul, zero_add]
        change (f₀ + t.val.1) + g (1 - x.val - y.val) =
          b - (f₀ + t.val.1 + g x.val) - (f₀ + t.val.1 + g y.val)
        rw [map_sub, map_sub, zmodPowAddHom_apply_one]
        change (f₀ + t.val.1) + ((b - 3 • (f₀ + t.val.1)) - g x.val - g y.val) =
          b - (f₀ + t.val.1 + g x.val) - (f₀ + t.val.1 + g y.val)
        rw [h3]
        abel }
  left_inv φ := by
    ext ⟨n⟩
    have hc := Shift.hom_compat φ
    have h1 : (φ ⟨1⟩).val - (φ ⟨0⟩).val = b - 3 • (f₀ + ((φ ⟨0⟩).val - f₀)) := by
      rw [add_sub_cancel]
      exact eq_sub_of_add_eq' hc
    have hlin : ∀ m : ZMod (3 ^ k), (φ ⟨m⟩).val - (φ ⟨0⟩).val =
        m.val • ((φ ⟨1⟩).val - (φ ⟨0⟩).val) := by
      intro m
      let f₁ : ZMod (3 ^ k) →+ B := AddMonoidHom.mk' (fun x ↦ (φ ⟨x⟩).val - (φ ⟨0⟩).val)
        (Shift.hom_linear_add φ)
      change f₁ m = m.val • f₁ 1
      have hm : (m.val : ZMod (3 ^ k)) = m := ZMod.natCast_zmod_val m
      conv_lhs => rw [← hm, ← nsmul_one m.val, map_nsmul]
    change f₀ + ((φ ⟨0⟩).val - f₀) + n.val • (b - 3 • (f₀ + ((φ ⟨0⟩).val - f₀))) = (φ ⟨n⟩).val
    rw [← h1, ← hlin n]
    abel
  right_inv t := by
    apply Shift.ext
    apply Subtype.ext
    change f₀ + t.val.1 + zmodPowAddHom _ _ 0 - f₀ = t.val.1
    simp
  map_op' φ₁ φ₂ := by
    apply Shift.ext
    apply Subtype.ext
    dsimp only [Shift.op_val, Hom.op_apply]
    change (b - (φ₁ ⟨0⟩).val - (φ₂ ⟨0⟩).val) - f₀ =
      (b - 3 • f₀) - ((φ₁ ⟨0⟩).val - f₀) - ((φ₂ ⟨0⟩).val - f₀)
    rw [show (3 : ℕ) • f₀ = f₀ + f₀ + f₀ by simp [succ_nsmul, add_assoc]]
    abel

/-- Counterexample showing the literal target `_b B` in Lemma `\label{mor1b}` (ii) fails for
`B = ℤ`, `k = 1`, `b = 3`: `3^1 • 3 = 3^2 • 1`, yet `Hom(_1(ℤ/3ℤ), _3 ℤ)` is a subsingleton
while `_3 ℤ` is infinite. -/
theorem not_nonempty_equiv_homShiftOneZMod_three_int :
    IsEmpty ((Shift (1 : ZMod (3 ^ 1)) →ₑ Shift (3 : ℤ)) ≃ₑ Shift (3 : ℤ)) := by
  refine ⟨fun e ↦ ?_⟩
  let eqv := homShiftOneZModPowEquiv (B := ℤ) (b := (3 : ℤ)) 1 (1 : ℤ) (by decide)
  have hsub : Subsingleton (Shift (1 : ZMod (3 ^ 1)) →ₑ Shift (3 : ℤ)) := by
    refine ⟨fun φ₁ φ₂ ↦ eqv.injective ?_⟩
    apply Shift.ext
    apply Subtype.ext
    have h1 := (eqv φ₁).val.2
    have h2 := (eqv φ₂).val.2
    change ((3 : ℤ) ^ 2) • (eqv φ₁).val.1 = 0 at h1
    change ((3 : ℤ) ^ 2) • (eqv φ₂).val.1 = 0 at h2
    rw [zsmul_eq_mul] at h1 h2
    have h1' : (eqv φ₁).val.1 = 0 := (Int.mul_eq_zero.mp h1).resolve_left (by decide)
    have h2' : (eqv φ₂).val.1 = 0 := (Int.mul_eq_zero.mp h2).resolve_left (by decide)
    rw [h1', h2']
  have hne : (⟨0⟩ : Shift (3 : ℤ)) ≠ ⟨1⟩ := by simp [Shift.ext_iff]
  exact hne (by rw [← e.apply_symm_apply ⟨0⟩, ← e.apply_symm_apply ⟨1⟩,
    Subsingleton.elim (e.symm ⟨0⟩) (e.symm ⟨1⟩)])

end Mor1b

end Shift

end EllipticGroup

end Papers.arxiv_2201_05553
