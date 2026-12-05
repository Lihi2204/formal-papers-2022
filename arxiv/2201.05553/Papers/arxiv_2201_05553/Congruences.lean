module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilia Pirashvili, "Elliptic groups and rings",
   arXiv:2201.05553 (source dated 2022-01-14), https://arxiv.org/abs/2201.05553. Original paper
   copyright (c) 2022 Ilia Pirashvili, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md. -/

public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.Order.CompleteLattice.Defs
public import Mathlib.Order.Hom.Basic
public import «Papers».arxiv_2201_05553.Basic

import Mathlib.Tactic.Abel

/-!
# Congruences of Elliptic Groups

Formalization of Section 7 (*Congruences of elliptic groups*, `\label{sec7}`) of Ilia Pirashvili,
*Elliptic groups and rings* (`arXiv:2201.05553`):

1. **Congruences and complete lattice (`EllipticGroup.Congruence`)**: equivalence relations
   preserving `⋆`, their `CompleteLattice` (`sInf`, `⊥`, `⊤`), and `congruenceClosure`.
2. **Quotient elliptic groups (`EllipticGroup.Congruence.Quotient`)**: unique `EllipticGroup`
   structure on `c.Quotient`, canonical morphism `c.mk'`, universal property `Congruence.lift`,
   kernels `Congruence.ker`, and `quotientKerEquivOfSurjective`.
3. **Subgroup correspondence (Lemma `\label{cong_sub}` and Corollary)**:
   `Congruence.toAddSubgroup`, `Congruence.ofAddSubgroup`, and the order isomorphism
   `Congruence.orderIsoAddSubgroup : Congruence S ≃o AddSubgroup (AssocAdd S o)`.
4. **Intended-domain sanity check**: congruence for `3ℤ` on `Shift (0 : ℤ)`, giving a
   nontrivial quotient isomorphic to `Shift (0 : ZMod 3)`.

## Main declarations

- `EllipticGroup.Congruence`, `EllipticGroup.Congruence.toSetoid`,
  `EllipticGroup.Congruence.instCompleteLattice`, `EllipticGroup.Congruence.congruenceClosure`.
- `EllipticGroup.Congruence.Quotient`, `EllipticGroup.Congruence.Quotient.instEllipticGroup`,
  `EllipticGroup.Congruence.mk'`, `EllipticGroup.Congruence.lift`, `EllipticGroup.Congruence.ker`,
  `EllipticGroup.Congruence.quotientKerEquivOfSurjective`.
- `EllipticGroup.Congruence.toAddSubgroup`, `EllipticGroup.Congruence.ofAddSubgroup`,
  `EllipticGroup.Congruence.orderIsoAddSubgroup`, `EllipticGroup.Congruence.equivAddSubgroup`.
- `EllipticGroup.Congruence.shiftZeroIntModThreeCongruence`,
  `EllipticGroup.Congruence.shiftZeroIntModThreeQuotientEquiv`,
  `EllipticGroup.Congruence.shiftZeroIntModThreeQuotient_nontrivial`.

## Source correspondence

- Section 7, opening (`\label{sec7}`): `EllipticGroup.Congruence`, `Quotient.instEllipticGroup`,
  `Quotient.instEllipticGroup_unique`, `Congruence.mk'`, `Congruence.lift`.
- Section 7, Lemma `\label{cong_sub}` (i)–(ii): `Congruence.assocAdd`,
  `Congruence.toAddSubgroup`, `Congruence.ofAddSubgroup`.
- Section 7, Corollary (L494–495): `Congruence.orderIsoAddSubgroup`, `equivAddSubgroup`.
-/

public section

namespace Papers.arxiv_2201_05553

open scoped EllipticGroup

namespace EllipticGroup

/-- A **congruence** on an elliptic group `S` is an equivalence relation `r` compatible with the
binary operation `⋆`: if `r x y` and `r u v`, then `r (x ⋆ u) (y ⋆ v)`. -/
structure Congruence (S : Type*) [EllipticGroup S] where
  /-- The underlying binary relation of a congruence. -/
  r : S → S → Prop
  /-- The underlying relation is an equivalence relation. -/
  iseqv' : Equivalence r
  /-- Compatibility with the elliptic group operation `⋆`. -/
  op' : ∀ {x y u v : S}, r x y → r u v → r (x ⋆ u) (y ⋆ v)

namespace Congruence

section Basic

variable {S : Type*} [EllipticGroup S]

/-- Coercion from a congruence relation to its underlying binary relation. -/
instance instFunLike : FunLike (Congruence S) S (S → Prop) where
  coe c := c.r
  coe_injective c₁ c₂ h := by cases c₁; cases c₂; congr

@[simp] theorem rel_eq_coe (c : Congruence S) : c.r = c := by rfl
@[simp, grind =] theorem coe_mk (r : S → S → Prop) (h₁ : Equivalence r)
    (h₂ : ∀ {x y u v : S}, r x y → r u v → r (x ⋆ u) (y ⋆ v)) (x y : S) :
    (⟨r, h₁, h₂⟩ : Congruence S) x y = r x y := by rfl

/-- Underlying `Setoid` of a congruence relation. -/
@[expose] def toSetoid (c : Congruence S) : Setoid S := ⟨c.r, c.iseqv'⟩

theorem toSetoid_def (c : Congruence S) : c.toSetoid = ⟨c.r, c.iseqv'⟩ := by rfl
theorem toSetoid_injective : Function.Injective (toSetoid (S := S)) := by
  intro c₁ c₂ h; cases c₁; cases c₂
  have hr : ∀ x y : S, _ ↔ _ := fun x y ↦ iff_of_eq (congrArg (fun s : Setoid S ↦ s.r x y) h)
  congr!; funext x y; exact propext (hr x y)
@[simp] theorem toSetoid_inj {c₁ c₂ : Congruence S} : c₁.toSetoid = c₂.toSetoid ↔ c₁ = c₂ :=
  toSetoid_injective.eq_iff
@[simp] theorem toSetoid_r (c : Congruence S) (x y : S) : c.toSetoid.r x y ↔ c x y := Iff.rfl
theorem ext' {c₁ c₂ : Congruence S} (h : ⇑c₁ = ⇑c₂) : c₁ = c₂ := DFunLike.coe_injective h

/-- Two congruences are equal iff they relate the same pairs of elements. -/
@[ext] theorem ext {c₁ c₂ : Congruence S} (h : ∀ x y : S, c₁ x y ↔ c₂ x y) : c₁ = c₂ :=
  ext' (funext fun x ↦ funext fun y ↦ propext (h x y))

protected theorem refl (c : Congruence S) (x : S) : c x x := c.iseqv'.refl x
protected theorem symm (c : Congruence S) {x y : S} (h : c x y) : c y x := c.iseqv'.symm h
protected theorem trans (c : Congruence S) {x y z : S} (h₁ : c x y) (h₂ : c y z) : c x z :=
  c.iseqv'.trans h₁ h₂
protected theorem op (c : Congruence S) {x y u v : S} (h₁ : c x y) (h₂ : c u v) :
    c (x ⋆ u) (y ⋆ v) := c.op' h₁ h₂
protected theorem op_left (c : Congruence S) (x : S) {u v : S} (h : c u v) : c (x ⋆ u) (x ⋆ v) :=
  c.op (c.refl x) h
protected theorem op_right (c : Congruence S) {x y : S} (h : c x y) (u : S) : c (x ⋆ u) (y ⋆ u) :=
  c.op h (c.refl u)

/-- Left cancellation modulo a congruence: `c (x ⋆ u) (x ⋆ v) → c u v`. -/
theorem op_cancel_left (c : Congruence S) (x : S) {u v : S} (h : c (x ⋆ u) (x ⋆ v)) : c u v := by
  simpa only [op_op_left] using c.op_left x h

/-- Right cancellation modulo a congruence: `c (x ⋆ u) (y ⋆ u) → c x y`. -/
theorem op_cancel_right (c : Congruence S) {x y : S} (u : S) (h : c (x ⋆ u) (y ⋆ u)) : c x y := by
  simpa only [op_op_right] using c.op_right h u

end Basic

/-! ### Complete Lattice and Congruence Closure -/

section Lattice

variable {S : Type*} [EllipticGroup S]

instance : LE (Congruence S) where le c₁ c₂ := ∀ x y : S, c₁ x y → c₂ x y
theorem le_def {c₁ c₂ : Congruence S} : c₁ ≤ c₂ ↔ ∀ x y : S, c₁ x y → c₂ x y := Iff.rfl

instance : PartialOrder (Congruence S) where
  le_refl _ _ _ := id
  le_trans _ _ _ h₁ h₂ x y h := h₂ x y (h₁ x y h)
  le_antisymm _ _ h₁ h₂ := ext fun x y ↦ ⟨h₁ x y, h₂ x y⟩

instance : InfSet (Congruence S) where
  sInf C :=
    { r := fun x y ↦ ∀ c ∈ C, c x y
      iseqv' :=
        ⟨fun x _ _ ↦ Congruence.refl _ x, fun h c hc ↦ c.symm (h c hc),
         fun h₁ h₂ c hc ↦ c.trans (h₁ c hc) (h₂ c hc)⟩
      op' := fun h₁ h₂ c hc ↦ c.op (h₁ c hc) (h₂ c hc) }

theorem isGLB_sInf (C : Set (Congruence S)) : IsGLB C (sInf C) :=
  ⟨fun _ hc _ _ h ↦ h _ hc, fun _ hc _ _ h _ hd ↦ hc hd _ _ h⟩

instance instCompleteLattice : CompleteLattice (Congruence S) where
  __ := completeLatticeOfInf (Congruence S) isGLB_sInf
  inf c₁ c₂ :=
    { r := fun x y ↦ c₁ x y ∧ c₂ x y
      iseqv' :=
        ⟨fun x ↦ ⟨c₁.refl x, c₂.refl x⟩, fun h ↦ ⟨c₁.symm h.1, c₂.symm h.2⟩,
         fun h₁ h₂ ↦ ⟨c₁.trans h₁.1 h₂.1, c₂.trans h₁.2 h₂.2⟩⟩
      op' := fun h₁ h₂ ↦ ⟨c₁.op h₁.1 h₂.1, c₂.op h₁.2 h₂.2⟩ }
  inf_le_left _ _ _ _ h := h.1
  inf_le_right _ _ _ _ h := h.2
  le_inf _ _ _ h₁ h₂ x y h := ⟨h₁ x y h, h₂ x y h⟩
  top :=
    { r := fun _ _ ↦ True
      iseqv' := ⟨fun _ ↦ trivial, fun _ ↦ trivial, fun _ _ ↦ trivial⟩
      op' := fun _ _ ↦ trivial }
  le_top _ _ _ _ := trivial
  bot :=
    { r := Eq
      iseqv' := ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩
      op' := fun h₁ h₂ ↦ congrArg₂ (· ⋆ ·) h₁ h₂ }
  bot_le c _ _ h := h ▸ c.refl _

instance : Inhabited (Congruence S) := ⟨⊥⟩

@[simp, grind =] theorem bot_apply (x y : S) : (⊥ : Congruence S) x y ↔ x = y := Iff.rfl
@[simp] theorem top_apply (x y : S) : (⊤ : Congruence S) x y := trivial
@[simp, grind =] theorem inf_apply (c₁ c₂ : Congruence S) (x y : S) :
    (c₁ ⊓ c₂) x y ↔ c₁ x y ∧ c₂ x y := Iff.rfl
@[simp, grind =] theorem sInf_apply (C : Set (Congruence S)) (x y : S) :
    sInf C x y ↔ ∀ c ∈ C, c x y := Iff.rfl
@[simp, grind =] theorem iInf_apply {ι : Sort*} (f : ι → Congruence S) (x y : S) :
    (⨅ i, f i) x y ↔ ∀ i, f i x y := by
  simp only [iInf, sInf_apply, Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff]

/-- Inductive relation defining the smallest congruence containing a binary relation `r`. -/
inductive ClosureRel (r : S → S → Prop) : S → S → Prop
  | of {x y : S} : r x y → ClosureRel r x y
  | refl (x : S) : ClosureRel r x x
  | symm {x y : S} : ClosureRel r x y → ClosureRel r y x
  | trans {x y z : S} : ClosureRel r x y → ClosureRel r y z → ClosureRel r x z
  | op {x y u v : S} : ClosureRel r x y → ClosureRel r u v → ClosureRel r (x ⋆ u) (y ⋆ v)

/-- The smallest congruence on `S` containing a given binary relation `r : S → S → Prop`. -/
def congruenceClosure (r : S → S → Prop) : Congruence S where
  r := ClosureRel r
  iseqv' := ⟨ClosureRel.refl, ClosureRel.symm, ClosureRel.trans⟩
  op' := ClosureRel.op

theorem congruenceClosure_def (r : S → S → Prop) (x y : S) :
    congruenceClosure r x y ↔ ClosureRel r x y := Iff.rfl
theorem rel_congruenceClosure {r : S → S → Prop} {x y : S} (h : r x y) :
    congruenceClosure r x y := ClosureRel.of h
theorem le_congruenceClosure (r : S → S → Prop) : r ≤ congruenceClosure r :=
  fun _ _ h ↦ ClosureRel.of h

/-- Induction principle for `congruenceClosure r`. -/
theorem congruenceClosure_induction {r : S → S → Prop} (P : S → S → Prop)
    (of : ∀ {x y : S}, r x y → P x y) (refl : ∀ x : S, P x x)
    (symm : ∀ {x y : S}, congruenceClosure r x y → P x y → P y x)
    (trans : ∀ {x y z : S}, congruenceClosure r x y → congruenceClosure r y z →
      P x y → P y z → P x z)
    (op : ∀ {x y u v : S}, congruenceClosure r x y → congruenceClosure r u v →
      P x y → P u v → P (x ⋆ u) (y ⋆ v))
    {x y : S} (h : congruenceClosure r x y) : P x y := by
  change ClosureRel r x y at h
  induction h with
  | of hxy => exact of hxy
  | refl a => exact refl a
  | symm hxy ih => exact symm hxy ih
  | trans hxy hyz ih₁ ih₂ => exact trans hxy hyz ih₁ ih₂
  | op hxy huv ih₁ ih₂ => exact op hxy huv ih₁ ih₂

/-- Universal property of `congruenceClosure`: `congruenceClosure r ≤ c` iff `r` implies `c`. -/
theorem congruenceClosure_le {r : S → S → Prop} {c : Congruence S} :
    congruenceClosure r ≤ c ↔ ∀ x y : S, r x y → c x y := by
  refine ⟨fun h x y hxy ↦ h x y (rel_congruenceClosure hxy), fun h x y hxy ↦ ?_⟩
  exact congruenceClosure_induction (fun a b ↦ c a b) (fun hxy ↦ h _ _ hxy) c.refl
    (fun _ ih ↦ c.symm ih) (fun _ _ ih₁ ih₂ ↦ c.trans ih₁ ih₂)
    (fun _ _ ih₁ ih₂ ↦ c.op ih₁ ih₂) hxy

theorem congruenceClosure_eq_sInf (r : S → S → Prop) :
    congruenceClosure r = sInf {c : Congruence S | ∀ x y : S, r x y → c x y} :=
  le_antisymm (le_sInf fun _ hc ↦ congruenceClosure_le.mpr hc)
    (sInf_le fun _ _ h ↦ rel_congruenceClosure h)
theorem congruenceClosure_apply_iff {r : S → S → Prop} {x y : S} :
    congruenceClosure r x y ↔ ∀ c : Congruence S, (∀ a b : S, r a b → c a b) → c x y := by
  rw [congruenceClosure_eq_sInf, sInf_apply]; rfl
theorem congruenceClosure_mono {r₁ r₂ : S → S → Prop} (h : ∀ x y : S, r₁ x y → r₂ x y) :
    congruenceClosure r₁ ≤ congruenceClosure r₂ :=
  congruenceClosure_le.mpr fun x y hxy ↦ rel_congruenceClosure (h x y hxy)
@[simp] theorem congruenceClosure_of_congruence (c : Congruence S) : congruenceClosure c = c :=
  le_antisymm (congruenceClosure_le.mpr fun _ _ ↦ id) (le_congruenceClosure c)
theorem congruenceClosure_idem (r : S → S → Prop) :
    congruenceClosure (congruenceClosure r) = congruenceClosure r :=
  congruenceClosure_of_congruence (congruenceClosure r)
theorem sup_eq_congruenceClosure (c₁ c₂ : Congruence S) :
    c₁ ⊔ c₂ = congruenceClosure fun x y ↦ c₁ x y ∨ c₂ x y := by
  refine le_antisymm (sup_le (fun x y h ↦ rel_congruenceClosure (Or.inl h))
    (fun x y h ↦ rel_congruenceClosure (Or.inr h))) ?_
  exact congruenceClosure_le.mpr fun x y h ↦ h.elim
    (fun hx ↦ (le_sup_left : c₁ ≤ c₁ ⊔ c₂) x y hx)
    (fun hx ↦ (le_sup_right : c₂ ≤ c₁ ⊔ c₂) x y hx)

end Lattice

/-! ### Quotients, Universal Property, and Kernels -/

section Quotient

variable {S T U : Type*} [EllipticGroup S] [EllipticGroup T] [EllipticGroup U]

/-- The quotient set `S / c` of an elliptic group `S` by a congruence `c`. -/
@[expose] protected def Quotient (c : Congruence S) : Type _ := _root_.Quotient c.toSetoid

/-- The unique elliptic group structure on `c.Quotient` induced from `S`. -/
instance Quotient.instEllipticGroup (c : Congruence S) : EllipticGroup c.Quotient where
  op := _root_.Quotient.lift₂ (fun x y : S ↦ _root_.Quotient.mk c.toSetoid (x ⋆ y))
    fun _ _ _ _ hx hy ↦ _root_.Quotient.sound (c.op hx hy)
  op_comm x y := _root_.Quotient.inductionOn₂ x y fun a b ↦
    congrArg (_root_.Quotient.mk c.toSetoid) (op_comm a b)
  op_op_left x y := _root_.Quotient.inductionOn₂ x y fun a b ↦
    congrArg (_root_.Quotient.mk c.toSetoid) (op_op_left a b)
  op_entropic x y z w := by
    refine _root_.Quotient.inductionOn x fun a ↦ _root_.Quotient.inductionOn y fun b ↦ ?_
    refine _root_.Quotient.inductionOn₂ z w fun d e ↦ ?_
    exact congrArg (_root_.Quotient.mk c.toSetoid) (op_entropic a b d e)

/-- The canonical quotient morphism `S →ₑ c.Quotient`. -/
def mk' (c : Congruence S) : S →ₑ c.Quotient where
  toFun x := _root_.Quotient.mk c.toSetoid x
  map_op' _ _ := rfl

theorem mk'_def (c : Congruence S) :
    (c.mk' : S → c.Quotient) = _root_.Quotient.mk c.toSetoid := by rfl
theorem mk'_surjective (c : Congruence S) : Function.Surjective c.mk' :=
  _root_.Quotient.mk_surjective
@[simp, grind =] theorem mk'_eq_iff {c : Congruence S} {x y : S} : c.mk' x = c.mk' y ↔ c x y :=
  _root_.Quotient.eq (r := c.toSetoid)

protected theorem induction_on {c : Congruence S} {P : c.Quotient → Prop}
    (q : c.Quotient) (h : ∀ x : S, P (c.mk' x)) : P q := _root_.Quotient.inductionOn q h

protected theorem induction_on₂ {c₁ : Congruence S} {c₂ : Congruence T}
    {P : c₁.Quotient → c₂.Quotient → Prop} (q₁ : c₁.Quotient) (q₂ : c₂.Quotient)
    (h : ∀ (x : S) (y : T), P (c₁.mk' x) (c₂.mk' y)) : P q₁ q₂ :=
  _root_.Quotient.inductionOn₂ q₁ q₂ h

instance Quotient.instInhabited [Inhabited S] (c : Congruence S) : Inhabited c.Quotient :=
  ⟨c.mk' default⟩
theorem Quotient.nonempty [Nonempty S] (c : Congruence S) : Nonempty c.Quotient :=
  Nonempty.map c.mk' inferInstance

private theorem ellipticGroup_ext {α : Type*} (i₁ i₂ : EllipticGroup α)
    (h : ∀ x y : α, @EllipticGroup.op α i₁ x y = @EllipticGroup.op α i₂ x y) : i₁ = i₂ := by
  cases i₁; cases i₂; congr; funext x y; exact h x y

/-- Uniqueness of the elliptic group structure on `c.Quotient` making `c.mk'` a morphism. -/
theorem Quotient.instEllipticGroup_unique (c : Congruence S) (inst : EllipticGroup c.Quotient)
    (hmk : ∀ x y : S, @EllipticGroup.op c.Quotient inst (c.mk' x) (c.mk' y) = c.mk' (x ⋆ y)) :
    inst = Quotient.instEllipticGroup c := by
  refine ellipticGroup_ext inst (Quotient.instEllipticGroup c) fun q₁ q₂ ↦ ?_
  refine _root_.Quotient.inductionOn₂ q₁ q₂ fun x y ↦ ?_
  change @EllipticGroup.op c.Quotient inst (c.mk' x) (c.mk' y) =
    @EllipticGroup.op c.Quotient (Quotient.instEllipticGroup c) (c.mk' x) (c.mk' y)
  rw [hmk x y]
  exact (@EllipticGroup.Hom.map_op _ _ _ (Quotient.instEllipticGroup c) c.mk' x y).symm

/-- The kernel congruence of an elliptic group morphism `f : S →ₑ T`. -/
def ker (f : S →ₑ T) : Congruence S where
  r x y := f x = f y
  iseqv' := ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩
  op' h₁ h₂ := by rw [f.map_op, f.map_op, h₁, h₂]

@[simp, grind =] theorem ker_apply (f : S →ₑ T) (x y : S) : ker f x y ↔ f x = f y := Iff.rfl
@[simp] theorem ker_mk' (c : Congruence S) : ker c.mk' = c := ext fun _ _ ↦ c.mk'_eq_iff

/-- Pullback of a congruence along an elliptic group morphism `f : S →ₑ T`. -/
def comap (f : S →ₑ T) (c : Congruence T) : Congruence S where
  r x y := c (f x) (f y)
  iseqv' := ⟨fun x ↦ c.refl (f x), fun h ↦ c.symm h, fun h₁ h₂ ↦ c.trans h₁ h₂⟩
  op' h₁ h₂ := by simpa only [f.map_op] using c.op h₁ h₂

@[simp, grind =] theorem comap_apply (f : S →ₑ T) (c : Congruence T) (x y : S) :
    c.comap f x y ↔ c (f x) (f y) := Iff.rfl
@[simp] theorem comap_id (c : Congruence S) : c.comap (Hom.id S) = c := by rfl
theorem comap_comp (g : T →ₑ U) (f : S →ₑ T) (c : Congruence U) :
    c.comap (g.comp f) = (c.comap g).comap f := by rfl
theorem comap_eq_ker (f : S →ₑ T) (c : Congruence T) : c.comap f = ker (c.mk'.comp f) :=
  ext fun _ _ ↦ c.mk'_eq_iff.symm

/-- Universal property of `c.Quotient`: a morphism `f : S →ₑ T` constant on `c`-classes factors
through `c.Quotient →ₑ T`. -/
def lift (c : Congruence S) (f : S →ₑ T) (hf : ∀ x y : S, c x y → f x = f y) :
    c.Quotient →ₑ T where
  toFun := _root_.Quotient.lift f hf
  map_op' x y := _root_.Quotient.inductionOn₂ x y fun a b ↦ f.map_op a b

theorem lift_def (c : Congruence S) (f : S →ₑ T) (hf : ∀ x y : S, c x y → f x = f y) :
    (c.lift f hf : c.Quotient → T) = _root_.Quotient.lift f hf := by rfl
@[simp, grind =] theorem lift_mk' (c : Congruence S) (f : S →ₑ T)
    (hf : ∀ x y : S, c x y → f x = f y) (x : S) : c.lift f hf (c.mk' x) = f x := by rfl
@[simp] theorem lift_comp_mk' (c : Congruence S) (f : S →ₑ T)
    (hf : ∀ x y : S, c x y → f x = f y) : (c.lift f hf).comp c.mk' = f := by ext x; rfl

/-- Morphisms out of `c.Quotient` are determined by precomposition with `c.mk'`. -/
theorem hom_ext {c : Congruence S} {g₁ g₂ : c.Quotient →ₑ T}
    (h : g₁.comp c.mk' = g₂.comp c.mk') : g₁ = g₂ := by
  ext q; exact _root_.Quotient.inductionOn q fun x ↦ DFunLike.congr_fun h x

theorem lift_unique (c : Congruence S) (f : S →ₑ T) (hf : ∀ x y : S, c x y → f x = f y)
    (g : c.Quotient →ₑ T) (hg : g.comp c.mk' = f) : g = c.lift f hf :=
  hom_ext (by rw [hg, lift_comp_mk'])
theorem lift_unique' (c : Congruence S) (f : S →ₑ T) (hf : ∀ x y : S, c x y → f x = f y)
    (g : c.Quotient →ₑ T) (hg : ∀ x : S, g (c.mk' x) = f x) : g = c.lift f hf :=
  c.lift_unique f hf g (DFunLike.ext _ _ hg)

theorem lift_injective_iff (c : Congruence S) (f : S →ₑ T)
    (hf : ∀ x y : S, c x y → f x = f y) : Function.Injective (c.lift f hf) ↔ c = ker f := by
  constructor
  · intro hinj; refine ext fun x y ↦ ⟨hf x y, fun hxy ↦ ?_⟩; rw [← c.mk'_eq_iff]; exact hinj hxy
  · rintro rfl q₁ q₂ hq
    revert hq
    refine _root_.Quotient.inductionOn₂ q₁ q₂ fun x y hq ↦ ?_
    exact mk'_eq_iff.mpr hq

/-- Induced morphism `c₁.Quotient →ₑ c₂.Quotient` whenever `c₁ ≤ c₂`. -/
def map {c₁ c₂ : Congruence S} (h : c₁ ≤ c₂) : c₁.Quotient →ₑ c₂.Quotient :=
  c₁.lift c₂.mk' fun x y hxy ↦ c₂.mk'_eq_iff.mpr (h x y hxy)
@[simp, grind =] theorem map_mk' {c₁ c₂ : Congruence S} (h : c₁ ≤ c₂) (x : S) :
    map h (c₁.mk' x) = c₂.mk' x := by rfl

/-- First isomorphism theorem for surjective morphisms of elliptic groups. -/
noncomputable def quotientKerEquivOfSurjective (f : S →ₑ T) (hf : Function.Surjective f) :
    (ker f).Quotient ≃ₑ T :=
  Equiv.ofBijective ((ker f).lift f fun _ _ h ↦ h)
    ⟨(lift_injective_iff (ker f) f fun _ _ h ↦ h).mpr rfl,
     fun y ↦ let ⟨x, hx⟩ := hf y; ⟨(ker f).mk' x, hx⟩⟩
@[simp, grind =] theorem quotientKerEquivOfSurjective_mk' (f : S →ₑ T)
    (hf : Function.Surjective f) (x : S) :
    quotientKerEquivOfSurjective f hf ((ker f).mk' x) = f x := by rfl

end Quotient

/-! ### Correspondence with Subgroups of `(S, +_o)` (Lemma `\label{cong_sub}` & Corollary) -/

section SubgroupCorrespondence

variable {S : Type*} [EllipticGroup S]

/-- A congruence on `S` is also a congruence for the associated addition `x +_o u`. -/
protected theorem assocAdd (c : Congruence S) (o : S) {x y u v : S}
    (hx : c x y) (hu : c u v) : c (EllipticGroup.assocAdd o x u) (EllipticGroup.assocAdd o y v) :=
  c.op_left o (c.op hx hu)

/-- A congruence on `S` is also a congruence for the associated negation `-_o x`. -/
protected theorem assocNeg (c : Congruence S) (o : S) {x y : S} (hx : c x y) :
    c (EllipticGroup.assocNeg o x) (EllipticGroup.assocNeg o y) := c.op_right hx (o ⋆ o)

/-- A congruence on `S` is also a congruence for the associated subtraction `x -_o u`. -/
protected theorem assocSub (c : Congruence S) (o : S) {x y u v : S}
    (hx : c x y) (hu : c u v) : c (EllipticGroup.assocSub o x u) (EllipticGroup.assocSub o y v) :=
  c.assocAdd o hx (c.assocNeg o hu)

/-- **Lemma `\label{cong_sub}` (i)**: for any congruence `c` on `S` and base point `o : S`, the
class `{x ∈ S | c x o}` forms a subgroup of `(S, +_o)`. -/
def toAddSubgroup (c : Congruence S) (o : S) : AddSubgroup (AssocAdd S o) where
  carrier := {x : AssocAdd S o | c x.val o}
  zero_mem' := c.refl o
  add_mem' {x y} hx hy := by
    change c (x + y).val o
    simpa only [AssocAdd.val_add, assocAdd_zero_left] using c.assocAdd o hx hy
  neg_mem' {x} hx := by
    change c (-x).val o
    have h0 : EllipticGroup.assocNeg o o = o := by
      simpa only [AssocAdd.val_neg, AssocAdd.val_zero] using
        congrArg AssocAdd.val (neg_zero : -(0 : AssocAdd S o) = 0)
    have h := c.assocNeg o hx; rwa [h0] at h

theorem toAddSubgroup_def (c : Congruence S) (o : S) :
    (c.toAddSubgroup o : Set (AssocAdd S o)) = {x : AssocAdd S o | c x.val o} := by rfl
@[simp, grind =] theorem mem_toAddSubgroup (c : Congruence S) (o : S) (x : AssocAdd S o) :
    x ∈ c.toAddSubgroup o ↔ c x.val o := Iff.rfl

theorem rel_iff_sub_mem_toAddSubgroup (c : Congruence S) (o x y : S) :
    c x y ↔ (⟨x⟩ - ⟨y⟩ : AssocAdd S o) ∈ c.toAddSubgroup o := by
  rw [mem_toAddSubgroup, AssocAdd.val_sub]
  constructor
  · intro hxy
    have hyy : EllipticGroup.assocSub o y y = o := by
      simpa only [AssocAdd.val_sub, AssocAdd.val_ofAssoc, AssocAdd.val_zero] using
        congrArg AssocAdd.val (sub_self (⟨y⟩ : AssocAdd S o))
    have h := c.assocSub o hxy (c.refl y); rwa [hyy] at h
  · intro hsub
    have hl : EllipticGroup.assocAdd o (EllipticGroup.assocSub o x y) y = x := by
      simpa only [AssocAdd.val_add, AssocAdd.val_sub, AssocAdd.val_ofAssoc] using
        congrArg AssocAdd.val (sub_add_cancel (⟨x⟩ : AssocAdd S o) ⟨y⟩)
    have h := c.assocAdd o hsub (c.refl y); rwa [hl, assocAdd_zero_left] at h

/-- **Lemma `\label{cong_sub}` (ii)**: any subgroup `K ≤ (S, +_o)` defines a congruence on `S`
by `x ~ y ↔ (⟨x⟩ - ⟨y⟩ : AssocAdd S o) ∈ K`, proved directly using `op_eq_assocSub_assocSub`. -/
def ofAddSubgroup (o : S) (K : AddSubgroup (AssocAdd S o)) : Congruence S where
  r x y := (⟨x⟩ - ⟨y⟩ : AssocAdd S o) ∈ K
  iseqv' :=
    ⟨fun x ↦ by simpa only [sub_self] using K.zero_mem,
     fun h ↦ by simpa only [neg_sub] using K.neg_mem h,
     fun h₁ h₂ ↦ by simpa only [sub_add_sub_cancel] using K.add_mem h₁ h₂⟩
  op' {x y u v} h₁ h₂ := by
    have hx : (⟨x ⋆ u⟩ : AssocAdd S o) = ⟨o ⋆ o⟩ - ⟨x⟩ - ⟨u⟩ :=
      AssocAdd.ext (op_eq_assocSub_assocSub o x u)
    have hy : (⟨y ⋆ v⟩ : AssocAdd S o) = ⟨o ⋆ o⟩ - ⟨y⟩ - ⟨v⟩ :=
      AssocAdd.ext (op_eq_assocSub_assocSub o y v)
    have hdiff : (⟨x ⋆ u⟩ - ⟨y ⋆ v⟩ : AssocAdd S o) = -((⟨x⟩ - ⟨y⟩) + (⟨u⟩ - ⟨v⟩)) := by
      rw [hx, hy]; abel
    rw [hdiff]; exact K.neg_mem (K.add_mem h₁ h₂)

theorem ofAddSubgroup_def (o : S) (K : AddSubgroup (AssocAdd S o)) (x y : S) :
    ofAddSubgroup o K x y ↔ (⟨x⟩ - ⟨y⟩ : AssocAdd S o) ∈ K := Iff.rfl
@[simp, grind =] theorem ofAddSubgroup_apply (o : S) (K : AddSubgroup (AssocAdd S o)) (x y : S) :
    ofAddSubgroup o K x y ↔ (⟨x⟩ - ⟨y⟩ : AssocAdd S o) ∈ K := Iff.rfl

@[simp] theorem toAddSubgroup_ofAddSubgroup (o : S) (K : AddSubgroup (AssocAdd S o)) :
    (ofAddSubgroup o K).toAddSubgroup o = K := by
  ext x; simp only [mem_toAddSubgroup, ofAddSubgroup_apply, AssocAdd.ofAssoc_val]
  have ho : (⟨o⟩ : AssocAdd S o) = 0 := AssocAdd.ext rfl; rw [ho, sub_zero]

@[simp] theorem ofAddSubgroup_toAddSubgroup (o : S) (c : Congruence S) :
    ofAddSubgroup o (c.toAddSubgroup o) = c :=
  ext fun x y ↦ (rel_iff_sub_mem_toAddSubgroup c o x y).symm

theorem le_iff_toAddSubgroup_le (o : S) {c₁ c₂ : Congruence S} :
    c₁ ≤ c₂ ↔ c₁.toAddSubgroup o ≤ c₂.toAddSubgroup o := by
  refine ⟨fun h x hx ↦ h x.val o hx, fun h x y hxy ↦ ?_⟩
  rw [rel_iff_sub_mem_toAddSubgroup c₁ o x y] at hxy
  exact (rel_iff_sub_mem_toAddSubgroup c₂ o x y).mpr (h hxy)

theorem ofAddSubgroup_le_iff (o : S) {K₁ K₂ : AddSubgroup (AssocAdd S o)} :
    ofAddSubgroup o K₁ ≤ ofAddSubgroup o K₂ ↔ K₁ ≤ K₂ := by
  rw [le_iff_toAddSubgroup_le o, toAddSubgroup_ofAddSubgroup, toAddSubgroup_ofAddSubgroup]

/-- **Corollary (Section 7)**: `Congruence.toAddSubgroup` and `Congruence.ofAddSubgroup` give an
order isomorphism `Congruence S ≃o AddSubgroup (AssocAdd S o)` for any `o : S`. -/
def orderIsoAddSubgroup (o : S) : Congruence S ≃o AddSubgroup (AssocAdd S o) where
  toFun c := c.toAddSubgroup o
  invFun K := ofAddSubgroup o K
  left_inv := ofAddSubgroup_toAddSubgroup o
  right_inv := toAddSubgroup_ofAddSubgroup o
  map_rel_iff' := (le_iff_toAddSubgroup_le o).symm

@[simp, grind =] theorem orderIsoAddSubgroup_apply (o : S) (c : Congruence S) :
    orderIsoAddSubgroup o c = c.toAddSubgroup o := by rfl
@[simp, grind =] theorem orderIsoAddSubgroup_symm_apply (o : S)
    (K : AddSubgroup (AssocAdd S o)) :
    (orderIsoAddSubgroup o).symm K = ofAddSubgroup o K := by rfl

/-- Bijection between congruences on `S` and subgroups of `(S, +_o)`. -/
def equivAddSubgroup (o : S) : Congruence S ≃ AddSubgroup (AssocAdd S o) :=
  (orderIsoAddSubgroup o).toEquiv

@[simp, grind =] theorem equivAddSubgroup_apply (o : S) (c : Congruence S) :
    equivAddSubgroup o c = c.toAddSubgroup o := by rfl
@[simp, grind =] theorem equivAddSubgroup_symm_apply (o : S) (K : AddSubgroup (AssocAdd S o)) :
    (equivAddSubgroup o).symm K = ofAddSubgroup o K := by rfl

end SubgroupCorrespondence

/-! ### Intended-Domain Sanity Check on `_0 ℤ` -/

section SanityCheck

/-- Congruence on `_0 ℤ` corresponding to the subgroup `3ℤ` in `(Shift (0 : ℤ), +_0)`. -/
def shiftZeroIntModThreeCongruence : Congruence (Shift (0 : ℤ)) :=
  ofAddSubgroup ⟨0⟩ (AddSubgroup.zmultiples (⟨⟨3⟩⟩ : AssocAdd (Shift (0 : ℤ)) ⟨0⟩))

theorem shiftZeroIntModThreeCongruence_apply_iff (x y : Shift (0 : ℤ)) :
    shiftZeroIntModThreeCongruence x y ↔ (x.val : ZMod 3) = (y.val : ZMod 3) := by
  change (⟨x⟩ - ⟨y⟩ : AssocAdd (Shift (0 : ℤ)) ⟨0⟩) ∈
    AddSubgroup.zmultiples (⟨⟨3⟩⟩ : AssocAdd (Shift (0 : ℤ)) ⟨0⟩) ↔ _
  rw [AddSubgroup.mem_zmultiples_iff]
  let e : ℤ ≃+ AssocAdd (Shift (0 : ℤ)) ⟨0⟩ := equivAssocAddShiftZero ℤ
  have hsub : (⟨x⟩ - ⟨y⟩ : AssocAdd (Shift (0 : ℤ)) ⟨0⟩) = e (x.val - y.val) := by
    apply AssocAdd.ext; apply Shift.ext
    change (⟨x⟩ - ⟨y⟩ : AssocAdd (Shift (0 : ℤ)) ⟨0⟩).val.val = (x.val - y.val) + 0
    simp only [AssocAdd.val_sub, assocSub_eq, Shift.op_val]; abel
  have h3 : (⟨⟨3⟩⟩ : AssocAdd (Shift (0 : ℤ)) ⟨0⟩) = e 3 := AssocAdd.ext (Shift.ext rfl)
  rw [hsub, h3, ZMod.intCast_eq_intCast_iff_dvd_sub]
  constructor
  · rintro ⟨k, hk⟩
    have hke : k • (3 : ℤ) = x.val - y.val := e.injective (by simpa only [map_zsmul] using hk)
    rw [Int.zsmul_eq_mul] at hke; exact ⟨-k, by omega⟩
  · rintro ⟨k, hk⟩
    refine ⟨-k, ?_⟩
    rw [← map_zsmul]; exact congrArg e (by rw [Int.zsmul_eq_mul]; omega)

/-- Explicit isomorphism `(Shift (0 : ℤ)) / 3ℤ ≃ₑ Shift (0 : ZMod 3)`. -/
def shiftZeroIntModThreeQuotientEquiv :
    shiftZeroIntModThreeCongruence.Quotient ≃ₑ Shift (0 : ZMod 3) :=
  let φ : Shift (0 : ℤ) →ₑ Shift (0 : ZMod 3) :=
    Shift.homOfAddMonoidHom (Int.castAddHom (ZMod 3)) 0
  let f : shiftZeroIntModThreeCongruence.Quotient →ₑ Shift (0 : ZMod 3) :=
    shiftZeroIntModThreeCongruence.lift φ fun x y hxy ↦
      Shift.ext ((shiftZeroIntModThreeCongruence_apply_iff x y).mp hxy)
  { toFun := f
    invFun z := shiftZeroIntModThreeCongruence.mk' ⟨(z.val.val : ℤ)⟩
    left_inv q := by
      refine _root_.Quotient.inductionOn q fun x ↦ ?_
      change shiftZeroIntModThreeCongruence.mk' ⟨((x.val : ZMod 3).val : ℤ)⟩ =
        shiftZeroIntModThreeCongruence.mk' x
      rw [mk'_eq_iff, shiftZeroIntModThreeCongruence_apply_iff]
      simp only [Int.cast_natCast, ZMod.natCast_zmod_val]
    right_inv z := by
      apply Shift.ext; change ((z.val.val : ℤ) : ZMod 3) = z.val
      simp only [Int.cast_natCast, ZMod.natCast_zmod_val]
    map_op' := f.map_op' }

theorem shiftZeroIntModThreeQuotient_nontrivial :
    Nontrivial shiftZeroIntModThreeCongruence.Quotient := by
  refine ⟨⟨shiftZeroIntModThreeCongruence.mk' ⟨0⟩,
    shiftZeroIntModThreeCongruence.mk' ⟨1⟩, ?_⟩⟩
  intro h; rw [mk'_eq_iff, shiftZeroIntModThreeCongruence_apply_iff] at h
  have h01 : ((0 : ℤ) : ZMod 3) = ((1 : ℤ) : ZMod 3) := h; exact absurd h01 (by decide)

end SanityCheck

end Congruence

end EllipticGroup

end Papers.arxiv_2201_05553
