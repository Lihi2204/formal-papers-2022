module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilia Pirashvili, "Elliptic groups and rings",
   arXiv:2201.05553 (source dated 2022-01-14), https://arxiv.org/abs/2201.05553. Original paper
   copyright (c) 2022 Ilia Pirashvili, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md. -/

public import Mathlib.Algebra.Group.ULift
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import «Papers».arxiv_2201_05553.CoproductsAut
public import «Papers».arxiv_2201_05553.EllipticRings
public import «Papers».arxiv_2201_05553.FreeElliptic

import Mathlib.Tactic.Abel

/-!
# Elliptic Tensor Product and Monoid-Object Characterization of Elliptic Rings

Formalization of Section 12 (*Elliptic tensor product*, `\label{sec12}`) and the monoid-object
bridge to Section 13 (*Elliptic rings*, `\label{sec13}`) of Ilia Pirashvili, *Elliptic groups and
rings* (`arXiv:2201.05553`), under standard Lean axioms:

1. **Bihomomorphisms and currying**: `Bimor`, pointwise `EllipticGroup`, and `bimorEquivHomHom :
   (R →ₑ (S →ₑ T)) ≃ₑ Bimor R S T`.
2. **Elliptic tensor product (`R ⊛ S`)**: `EllipticTensor`, universal `EllipticTensor.tmul`,
   `EllipticTensor.lift`, `homTensorEquiv`, symmetry, associativity, and `tensorHomAdjunction :
   tensorLeftFunctor R ⊣ homRightFunctor R` implying colimit and binary coproduct preservation.
3. **Monoid objects and `EllipticRing`**: `EllipticRing.mulTensorHom`, `EllipticRing.ofTensorHom`,
   and `EllipticRing.equivTensorHom` characterizing `EllipticRing` via `(A ⊛ A) →ₑ A`.
4. **Shift tensor products**: `tensorOneIntEquiv` / `tensorShiftOneIntEquiv` (`_1 ℤ ⊛ S ≃ₑ S`),
   and repaired `tensorShiftZeroEquiv` (`_0 A ⊛ _0 B ≃ₑ _0 (A/3A × B/3B × (A ⊗[ℤ] B))`) with
   `PUnit` counterexamples to the extra `ℤ/3ℤ` summand.

## Source correspondence and errata

- Section 12 (`\label{sec12}`): `EllipticGroup.Bimor`, `EllipticGroup.bimorEquivHomHom`,
  `EllipticGroup.EllipticTensor`, `EllipticGroup.EllipticTensor.lift`,
  `EllipticGroup.homTensorEquiv`, `EllipticGroup.tensorHomAdjunction`,
  `EllipticGroup.instPreservesColimitsOfSizeTensorLeftFunctor`, `EllipticGroup.tensorCoprodIso`.
- Section 12, Lemma (i): `EllipticGroup.tensorOneIntEquiv`,
  `EllipticGroup.tensorShiftOneIntEquiv`, `EllipticGroup.tensorOneIntShiftEquiv`,
  `EllipticGroup.tensorOneIntShiftZeroEquiv`.
- Section 12, Lemma (ii) [repaired]: `EllipticGroup.tensorShiftZeroEquiv` (omitting the spurious
  `ℤ/3ℤ` summand from `_0 (ℤ/3ℤ ⊕ A/3A ⊕ B/3B ⊕ (A ⊗ B))`, refuted at `A = B = PUnit` by
  `EllipticGroup.isEmpty_tensor_shiftZero_punit_equiv_zmod3` and
  `EllipticGroup.isEmpty_tensor_shiftZero_punit_equiv_literal`; fixes typo `R ⋆ T` → `R ⊛ S`).
- Section 13 (`\label{sec13}`): `EllipticGroup.EllipticRing.mulTensorHom`,
  `EllipticGroup.EllipticRing.mulTensorHom_assoc`, `EllipticGroup.EllipticRing.ofTensorHom`,
  `EllipticGroup.EllipticRing.equivTensorHom`.
-/

public section
namespace Papers.arxiv_2201_05553
open CategoryTheory CategoryTheory.Limits
open scoped EllipticGroup TensorProduct
universe u v w
namespace EllipticGroup

/-! ### Bihomomorphisms and Currying -/

/-- A **bihomomorphism** of elliptic groups `f : Bimor R S T` is a binary map `R → S → T` that is
an elliptic group morphism in each variable separately. -/
structure Bimor (R S T : Type*) [EllipticGroup R] [EllipticGroup S] [EllipticGroup T] where
  /-- The underlying two-argument map `R → S → T`. -/
  toFun : R → S → T
  /-- Preservation of `⋆` in the first argument. -/
  map_op_left' : ∀ (r₁ r₂ : R) (s : S), toFun (r₁ ⋆ r₂) s = toFun r₁ s ⋆ toFun r₂ s
  /-- Preservation of `⋆` in the second argument. -/
  map_op_right' : ∀ (r : R) (s₁ s₂ : S), toFun r (s₁ ⋆ s₂) = toFun r s₁ ⋆ toFun r s₂

namespace Bimor
variable {R R' S S' T U : Type*} [EllipticGroup R] [EllipticGroup R']
  [EllipticGroup S] [EllipticGroup S'] [EllipticGroup T] [EllipticGroup U]

/-- Coercion of a bihomomorphism to its underlying binary function `R → S → T`. -/
instance instFunLike : FunLike (Bimor R S T) R (S → T) where
  coe := Bimor.toFun
  coe_injective f g h := by cases f; cases g; congr
@[simp] theorem coe_mk (f : R → S → T) (hl : ∀ r₁ r₂ s, f (r₁ ⋆ r₂) s = f r₁ s ⋆ f r₂ s)
    (hr : ∀ r s₁ s₂, f r (s₁ ⋆ s₂) = f r s₁ ⋆ f r s₂) :
    ((⟨f, hl, hr⟩ : Bimor R S T) : R → S → T) = f := by rfl

/-- Two bihomomorphisms are equal iff they agree on all pairs `(r, s)`. -/
@[ext] theorem ext {f g : Bimor R S T} (h : ∀ (r : R) (s : S), f r s = g r s) : f = g :=
  DFunLike.ext f g fun r ↦ funext (h r)
@[simp, grind =] theorem map_op_left (f : Bimor R S T) (r₁ r₂ : R) (s : S) :
    f (r₁ ⋆ r₂) s = f r₁ s ⋆ f r₂ s := f.map_op_left' r₁ r₂ s
@[simp, grind =] theorem map_op_right (f : Bimor R S T) (r : R) (s₁ s₂ : S) :
    f r (s₁ ⋆ s₂) = f r s₁ ⋆ f r s₂ := f.map_op_right' r s₁ s₂

/-- Partial evaluation of `f : Bimor R S T` at `r : R` as a morphism `S →ₑ T`. -/
def evalLeft (f : Bimor R S T) (r : R) : S →ₑ T := ⟨fun s ↦ f r s, f.map_op_right r⟩
@[simp, grind =] theorem evalLeft_apply (f : Bimor R S T) (r : R) (s : S) :
    f.evalLeft r s = f r s := by rfl

/-- Partial evaluation of `f : Bimor R S T` at `s : S` as a morphism `R →ₑ T`. -/
def evalRight (f : Bimor R S T) (s : S) : R →ₑ T :=
  ⟨fun r ↦ f r s, fun r₁ r₂ ↦ f.map_op_left r₁ r₂ s⟩
@[simp, grind =] theorem evalRight_apply (f : Bimor R S T) (s : S) (r : R) :
    f.evalRight s r = f r s := by rfl

/-- Argument-swapped bihomomorphism `Bimor S R T` obtained from `f : Bimor R S T`. -/
def flip (f : Bimor R S T) : Bimor S R T :=
  ⟨fun s r ↦ f r s, fun s₁ s₂ r ↦ f.map_op_right r s₁ s₂, fun s r₁ r₂ ↦ f.map_op_left r₁ r₂ s⟩
@[simp, grind =] theorem flip_apply (f : Bimor R S T) (s : S) (r : R) :
    f.flip s r = f r s := by rfl
@[simp] theorem flip_flip (f : Bimor R S T) : f.flip.flip = f := by rfl

/-- Postcomposition of `f : Bimor R S T` with a morphism `g : T →ₑ U`. -/
def comp (g : T →ₑ U) (f : Bimor R S T) : Bimor R S U :=
  ⟨fun r s ↦ g (f r s), fun r₁ r₂ s ↦ by rw [f.map_op_left, g.map_op],
    fun r s₁ s₂ ↦ by rw [f.map_op_right, g.map_op]⟩
@[simp, grind =] theorem comp_apply (g : T →ₑ U) (f : Bimor R S T) (r : R) (s : S) :
    f.comp g r s = g (f r s) := by rfl

/-- Precomposition in the first variable of `f : Bimor R' S T` along `g : R →ₑ R'`. -/
def compLeft (f : Bimor R' S T) (g : R →ₑ R') : Bimor R S T :=
  ⟨fun r s ↦ f (g r) s, fun r₁ r₂ s ↦ by rw [g.map_op, f.map_op_left],
    fun r s₁ s₂ ↦ f.map_op_right (g r) s₁ s₂⟩
@[simp, grind =] theorem compLeft_apply (f : Bimor R' S T) (g : R →ₑ R') (r : R) (s : S) :
    f.compLeft g r s = f (g r) s := by rfl

/-- Precomposition in the second variable of `f : Bimor R S' T` along `g : S →ₑ S'`. -/
def compRight (f : Bimor R S' T) (g : S →ₑ S') : Bimor R S T :=
  ⟨fun r s ↦ f r (g s), fun r₁ r₂ s ↦ f.map_op_left r₁ r₂ (g s),
    fun r s₁ s₂ ↦ by rw [g.map_op, f.map_op_right]⟩
@[simp, grind =] theorem compRight_apply (f : Bimor R S' T) (g : S →ₑ S') (r : R) (s : S) :
    f.compRight g r s = f r (g s) := by rfl

/-- Pointwise elliptic group structure on `Bimor R S T`: `(f ⋆ g) r s = f r s ⋆ g r s`. -/
instance instEllipticGroup : EllipticGroup (Bimor R S T) where
  op f g :=
    { toFun r s := f r s ⋆ g r s
      map_op_left' r₁ r₂ s := by
        rw [f.map_op_left, g.map_op_left]; exact op_medial (f r₁ s) (f r₂ s) (g r₁ s) (g r₂ s)
      map_op_right' r s₁ s₂ := by
        rw [f.map_op_right, g.map_op_right]; exact op_medial (f r s₁) (f r s₂) (g r s₁) (g r s₂) }
  op_comm f g := ext fun r s ↦ op_comm (f r s) (g r s)
  op_op_left f g := ext fun r s ↦ op_op_left (f r s) (g r s)
  op_entropic a b c d := ext fun r s ↦ op_entropic (a r s) (b r s) (c r s) (d r s)
@[simp, grind =] theorem op_apply (f g : Bimor R S T) (r : R) (s : S) :
    (f ⋆ g) r s = f r s ⋆ g r s := by rfl
end Bimor

/-- Currying isomorphism `(R →ₑ (S →ₑ T)) ≃ₑ Bimor R S T` sending `h` to `(r, s) ↦ h r s`. -/
def bimorEquivHomHom (R S T : Type*) [EllipticGroup R] [EllipticGroup S] [EllipticGroup T] :
    (R →ₑ (S →ₑ T)) ≃ₑ Bimor R S T where
  toFun h := ⟨fun r s ↦ h r s, fun r₁ r₂ s ↦ by rw [h.map_op, Hom.op_apply],
    fun r s₁ s₂ ↦ (h r).map_op s₁ s₂⟩
  invFun f := ⟨f.evalLeft, fun r₁ r₂ ↦ Hom.ext (funext fun s ↦ f.map_op_left r₁ r₂ s)⟩
  left_inv _ := Hom.ext (funext fun _ ↦ Hom.ext (funext fun _ ↦ rfl))
  right_inv _ := Bimor.ext fun _ _ ↦ rfl
  map_op' _ _ := Bimor.ext fun _ _ ↦ rfl
@[simp, grind =] theorem bimorEquivHomHom_apply {R S T : Type*} [EllipticGroup R]
    [EllipticGroup S] [EllipticGroup T] (h : R →ₑ (S →ₑ T)) (r : R) (s : S) :
    bimorEquivHomHom R S T h r s = h r s := by rfl
@[simp, grind =] theorem bimorEquivHomHom_symm_apply {R S T : Type*} [EllipticGroup R]
    [EllipticGroup S] [EllipticGroup T] (f : Bimor R S T) (r : R) (s : S) :
    (bimorEquivHomHom R S T).symm f r s = f r s := by rfl

/-! ### Elliptic Tensor Product `R ⊛ S` and Universal Property -/

/-- Generating bilinearity relation on `FreeEllipticGroup (R × S)`. -/
inductive tensorRel (R : Type u) (S : Type v) [EllipticGroup R] [EllipticGroup S] :
    FreeEllipticGroup (R × S) → FreeEllipticGroup (R × S) → Prop
  | op_left (r₁ r₂ : R) (s : S) :
      tensorRel R S (FreeEllipticGroup.of (r₁ ⋆ r₂, s))
        (FreeEllipticGroup.of (r₁, s) ⋆ FreeEllipticGroup.of (r₂, s))
  | op_right (r : R) (s₁ s₂ : S) :
      tensorRel R S (FreeEllipticGroup.of (r, s₁ ⋆ s₂))
        (FreeEllipticGroup.of (r, s₁) ⋆ FreeEllipticGroup.of (r, s₂))

/-- Congruence on `FreeEllipticGroup (R × S)` generated by `tensorRel R S`. -/
def tensorCongruence (R : Type u) (S : Type v) [EllipticGroup R] [EllipticGroup S] :
    Congruence (FreeEllipticGroup (R × S)) :=
  Congruence.congruenceClosure (tensorRel R S)
theorem tensorCongruence_def (R : Type u) (S : Type v) [EllipticGroup R] [EllipticGroup S] :
    tensorCongruence R S = Congruence.congruenceClosure (tensorRel R S) := by rfl

/-- The **elliptic tensor product** `R ⊛ S` as `(tensorCongruence R S).Quotient`. -/
abbrev EllipticTensor (R : Type u) (S : Type v) [EllipticGroup R] [EllipticGroup S] :
    Type (max u v) := (tensorCongruence R S).Quotient

/-- Scoped infix notation `R ⊛ S` for the elliptic tensor product `EllipticTensor R S`. -/
scoped infixl:70 " ⊛ " => EllipticTensor

namespace EllipticTensor
section Universal
variable {R : Type u} {S : Type v} {T : Type w} [EllipticGroup R] [EllipticGroup S]
  [EllipticGroup T]

/-- The universal bihomomorphism `R → S → R ⊛ S` sending `(r, s)` to the class of `of (r, s)`. -/
def tmul : Bimor R S (R ⊛ S) where
  toFun r s := (tensorCongruence R S).mk' (FreeEllipticGroup.of (r, s))
  map_op_left' r₁ r₂ s := by
    rw [← (tensorCongruence R S).mk'.map_op, Congruence.mk'_eq_iff]
    exact Congruence.rel_congruenceClosure (tensorRel.op_left r₁ r₂ s)
  map_op_right' r s₁ s₂ := by
    rw [← (tensorCongruence R S).mk'.map_op, Congruence.mk'_eq_iff]
    exact Congruence.rel_congruenceClosure (tensorRel.op_right r s₁ s₂)
theorem tmul_def (r : R) (s : S) :
    tmul r s = (tensorCongruence R S).mk' (FreeEllipticGroup.of (r, s)) := by rfl

/-- Morphisms out of `R ⊛ S` are determined by their values on pure tensors `tmul r s`. -/
theorem hom_ext {g₁ g₂ : (R ⊛ S) →ₑ T}
    (h : ∀ (r : R) (s : S), g₁ (tmul r s) = g₂ (tmul r s)) : g₁ = g₂ :=
  Congruence.hom_ext (c := tensorCongruence R S) (FreeEllipticGroup.hom_ext fun p ↦ h p.1 p.2)

private noncomputable def liftHom (f : Bimor R S T) : (R ⊛ S) →ₑ T :=
  let g : FreeEllipticGroup (R × S) →ₑ T := FreeEllipticGroup.lift fun p ↦ f p.1 p.2
  (tensorCongruence R S).lift g fun x y hxy ↦
    (Congruence.ker_apply g x y).mp <|
      (Congruence.congruenceClosure_le (c := Congruence.ker g)).mpr
        (fun u v huv ↦ by
          rcases huv with ⟨r₁, r₂, s⟩ | ⟨r, s₁, s₂⟩ <;>
            · rw [Congruence.ker_apply, g.map_op]; simp [g]) x y hxy

private lemma liftHom_tmul (f : Bimor R S T) (r : R) (s : S) : liftHom f (tmul r s) = f r s := by
  change (tensorCongruence R S).lift _ _ ((tensorCongruence R S).mk' _) = f r s
  rw [Congruence.lift_mk', FreeEllipticGroup.lift_of]

/-- Universal property of `R ⊛ S` as an isomorphism `Bimor R S T ≃ₑ ((R ⊛ S) →ₑ T)`. -/
noncomputable def lift : Bimor R S T ≃ₑ ((R ⊛ S) →ₑ T) where
  toFun := liftHom; invFun φ := tmul.comp φ
  left_inv f := Bimor.ext fun r s ↦ liftHom_tmul f r s
  right_inv φ := hom_ext fun r s ↦ liftHom_tmul (tmul.comp φ) r s
  map_op' f₁ f₂ := hom_ext fun r s ↦ by
    rw [liftHom_tmul, Hom.op_apply, liftHom_tmul, liftHom_tmul, Bimor.op_apply]
@[simp, grind =] theorem lift_tmul (f : Bimor R S T) (r : R) (s : S) :
    lift f (tmul r s) = f r s := liftHom_tmul f r s
@[simp] theorem lift_symm_apply (φ : (R ⊛ S) →ₑ T) (r : R) (s : S) :
    lift.symm φ r s = φ (tmul r s) := by rfl

/-- Uniqueness clause of the universal property of `R ⊛ S`. -/
theorem lift_unique (f : Bimor R S T) (g : (R ⊛ S) →ₑ T)
    (hg : ∀ (r : R) (s : S), g (tmul r s) = f r s) : g = lift f :=
  hom_ext fun r s ↦ by rw [hg, lift_tmul]

/-- Existence and uniqueness of a morphism `(R ⊛ S) →ₑ T` extending a bihomomorphism `f`. -/
theorem existsUnique_lift (f : Bimor R S T) :
    ∃! g : (R ⊛ S) →ₑ T, ∀ (r : R) (s : S), g (tmul r s) = f r s :=
  ⟨lift f, lift_tmul f, fun g hg ↦ lift_unique f g hg⟩
end Universal

section StructuralIsos
/-- Symmetry isomorphism `(R ⊛ S) ≃ₑ (S ⊛ R)` swapping tensor factors. -/
noncomputable def comm (R : Type u) (S : Type v) [EllipticGroup R] [EllipticGroup S] :
    (R ⊛ S) ≃ₑ (S ⊛ R) where
  toFun := lift tmul.flip; invFun := lift tmul.flip
  left_inv z := DFunLike.congr_fun
    (hom_ext (g₁ := (lift tmul.flip).comp (lift tmul.flip)) (g₂ := Hom.id (R ⊛ S))
      fun r s ↦ by simp) z
  right_inv z := DFunLike.congr_fun
    (hom_ext (g₁ := (lift tmul.flip).comp (lift tmul.flip)) (g₂ := Hom.id (S ⊛ R))
      fun s r ↦ by simp) z
  map_op' := (lift tmul.flip).map_op
@[simp, grind =] theorem comm_tmul {R : Type u} {S : Type v} [EllipticGroup R] [EllipticGroup S]
    (r : R) (s : S) : comm R S (tmul r s) = tmul s r := lift_tmul tmul.flip r s
@[simp, grind =] theorem comm_symm {R : Type u} {S : Type v} [EllipticGroup R] [EllipticGroup S] :
    (comm R S).symm = comm S R :=
  DFunLike.coe_injective <| funext fun z ↦ DFunLike.congr_fun
    (hom_ext (g₁ := (comm R S).symm.toHom) (g₂ := (comm S R).toHom) fun _ _ ↦ rfl) z

/-- Functoriality of `⊛` on pairs of morphisms `f : R →ₑ R'` and `g : S →ₑ S'`. -/
noncomputable def map {R R' S S' : Type*} [EllipticGroup R] [EllipticGroup R']
    [EllipticGroup S] [EllipticGroup S'] (f : R →ₑ R') (g : S →ₑ S') : (R ⊛ S) →ₑ (R' ⊛ S') :=
  lift ((tmul.compLeft f).compRight g)
@[simp, grind =] theorem map_tmul {R R' S S' : Type*} [EllipticGroup R] [EllipticGroup R']
    [EllipticGroup S] [EllipticGroup S'] (f : R →ₑ R') (g : S →ₑ S') (r : R) (s : S) :
    map f g (tmul r s) = tmul (f r) (g s) := lift_tmul _ r s
@[simp] theorem map_id (R : Type u) (S : Type v) [EllipticGroup R] [EllipticGroup S] :
    map (Hom.id R) (Hom.id S) = Hom.id (R ⊛ S) := hom_ext fun r s ↦ by simp
theorem map_comp {R₁ R₂ R₃ S₁ S₂ S₃ : Type*}
    [EllipticGroup R₁] [EllipticGroup R₂] [EllipticGroup R₃]
    [EllipticGroup S₁] [EllipticGroup S₂] [EllipticGroup S₃]
    (f₂ : R₂ →ₑ R₃) (f₁ : R₁ →ₑ R₂) (g₂ : S₂ →ₑ S₃) (g₁ : S₁ →ₑ S₂) :
    map (f₂.comp f₁) (g₂.comp g₁) = (map f₂ g₂).comp (map f₁ g₁) :=
  hom_ext fun r s ↦ by simp

/-- Congruence of `⊛` along elliptic group isomorphisms `R ≃ₑ R'` and `S ≃ₑ S'`. -/
noncomputable def congr {R R' S S' : Type*} [EllipticGroup R] [EllipticGroup R']
    [EllipticGroup S] [EllipticGroup S'] (e₁ : R ≃ₑ R') (e₂ : S ≃ₑ S') :
    (R ⊛ S) ≃ₑ (R' ⊛ S') where
  toFun := map e₁.toHom e₂.toHom; invFun := map e₁.symm.toHom e₂.symm.toHom
  left_inv z := DFunLike.congr_fun
    (hom_ext (g₁ := (map e₁.symm.toHom e₂.symm.toHom).comp (map e₁.toHom e₂.toHom))
      (g₂ := Hom.id (R ⊛ S)) fun r s ↦ by simp) z
  right_inv z := DFunLike.congr_fun
    (hom_ext (g₁ := (map e₁.toHom e₂.toHom).comp (map e₁.symm.toHom e₂.symm.toHom))
      (g₂ := Hom.id (R' ⊛ S')) fun r' s' ↦ by simp) z
  map_op' := (map e₁.toHom e₂.toHom).map_op
@[simp, grind =] theorem congr_tmul {R R' S S' : Type*} [EllipticGroup R] [EllipticGroup R']
    [EllipticGroup S] [EllipticGroup S'] (e₁ : R ≃ₑ R') (e₂ : S ≃ₑ S') (r : R) (s : S) :
    congr e₁ e₂ (tmul r s) = tmul (e₁ r) (e₂ s) := map_tmul e₁.toHom e₂.toHom r s
@[simp, grind =] theorem congr_symm_tmul {R R' S S' : Type*} [EllipticGroup R] [EllipticGroup R']
    [EllipticGroup S] [EllipticGroup S'] (e₁ : R ≃ₑ R') (e₂ : S ≃ₑ S') (r' : R') (s' : S') :
    (congr e₁ e₂).symm (tmul r' s') = tmul (e₁.symm r') (e₂.symm s') :=
  map_tmul e₁.symm.toHom e₂.symm.toHom r' s'
end StructuralIsos
end EllipticTensor

/-- Tensor-hom isomorphism `(R →ₑ (S →ₑ T)) ≃ₑ ((R ⊛ S) →ₑ T)`. -/
noncomputable def homTensorEquiv (R S T : Type*) [EllipticGroup R] [EllipticGroup S]
    [EllipticGroup T] : (R →ₑ (S →ₑ T)) ≃ₑ ((R ⊛ S) →ₑ T) :=
  (bimorEquivHomHom R S T).trans EllipticTensor.lift
@[simp, grind =] theorem homTensorEquiv_tmul {R S T : Type*} [EllipticGroup R] [EllipticGroup S]
    [EllipticGroup T] (h : R →ₑ (S →ₑ T)) (r : R) (s : S) :
    homTensorEquiv R S T h (EllipticTensor.tmul r s) = h r s := by simp [homTensorEquiv]
@[simp, grind =] theorem homTensorEquiv_symm_apply {R S T : Type*} [EllipticGroup R]
    [EllipticGroup S] [EllipticGroup T] (φ : (R ⊛ S) →ₑ T) (r : R) (s : S) :
    (homTensorEquiv R S T).symm φ r s = φ (EllipticTensor.tmul r s) := by rfl

namespace EllipticTensor
private noncomputable def assocFwd (R : Type u) (S : Type v) (T : Type w)
    [EllipticGroup R] [EllipticGroup S] [EllipticGroup T] : ((R ⊛ S) ⊛ T) →ₑ (R ⊛ (S ⊛ T)) :=
  homTensorEquiv (R ⊛ S) T (R ⊛ (S ⊛ T)) <| lift
    { toFun r s := (tmul.evalLeft r).comp (tmul.evalLeft s)
      map_op_left' r₁ r₂ s := Hom.ext (funext fun t ↦ tmul.map_op_left r₁ r₂ (tmul s t))
      map_op_right' r s₁ s₂ := Hom.ext (funext fun t ↦ by
        change tmul r (tmul (s₁ ⋆ s₂) t) = tmul r (tmul s₁ t) ⋆ tmul r (tmul s₂ t)
        rw [tmul.map_op_left, tmul.map_op_right]) }
private lemma assocFwd_tmul {R : Type u} {S : Type v} {T : Type w}
    [EllipticGroup R] [EllipticGroup S] [EllipticGroup T] (r : R) (s : S) (t : T) :
    assocFwd R S T (tmul (tmul r s) t) = tmul r (tmul s t) := by
  dsimp only [assocFwd]; rw [homTensorEquiv_tmul, lift_tmul]; rfl
private noncomputable def assocInv (R : Type u) (S : Type v) (T : Type w)
    [EllipticGroup R] [EllipticGroup S] [EllipticGroup T] : (R ⊛ (S ⊛ T)) →ₑ ((R ⊛ S) ⊛ T) :=
  let b (r : R) : Bimor S T ((R ⊛ S) ⊛ T) :=
    ⟨fun s t ↦ tmul (tmul r s) t, fun s₁ s₂ t ↦ by rw [tmul.map_op_right, tmul.map_op_left],
      fun s t₁ t₂ ↦ tmul.map_op_right (tmul r s) t₁ t₂⟩
  homTensorEquiv R (S ⊛ T) ((R ⊛ S) ⊛ T)
    { toFun r := lift (b r)
      map_op' r₁ r₂ := hom_ext fun s t ↦ by
        rw [lift_tmul, Hom.op_apply, lift_tmul, lift_tmul]
        change tmul (tmul (r₁ ⋆ r₂) s) t = tmul (tmul r₁ s) t ⋆ tmul (tmul r₂ s) t
        rw [tmul.map_op_left, tmul.map_op_left] }
private lemma assocInv_tmul {R : Type u} {S : Type v} {T : Type w}
    [EllipticGroup R] [EllipticGroup S] [EllipticGroup T] (r : R) (s : S) (t : T) :
    assocInv R S T (tmul r (tmul s t)) = tmul (tmul r s) t := by
  dsimp only [assocInv]; rw [homTensorEquiv_tmul]
  change lift _ (tmul s t) = tmul (tmul r s) t; rw [lift_tmul]; rfl

/-- Associativity isomorphism `((R ⊛ S) ⊛ T) ≃ₑ (R ⊛ (S ⊛ T))`. -/
noncomputable def assoc (R : Type u) (S : Type v) (T : Type w)
    [EllipticGroup R] [EllipticGroup S] [EllipticGroup T] :
    ((R ⊛ S) ⊛ T) ≃ₑ (R ⊛ (S ⊛ T)) where
  toFun := assocFwd R S T; invFun := assocInv R S T
  left_inv z := DFunLike.congr_fun
    (hom_ext (g₁ := (assocInv R S T).comp (assocFwd R S T)) (g₂ := Hom.id ((R ⊛ S) ⊛ T))
      fun uv t ↦ DFunLike.congr_fun
        (hom_ext (T := (R ⊛ S) ⊛ T)
          (g₁ := ((assocInv R S T).comp (assocFwd R S T)).comp (tmul.evalRight t))
          (g₂ := tmul.evalRight t) fun r s ↦ by simp [assocFwd_tmul, assocInv_tmul]) uv) z
  right_inv z := DFunLike.congr_fun
    (hom_ext (g₁ := (assocFwd R S T).comp (assocInv R S T)) (g₂ := Hom.id (R ⊛ (S ⊛ T)))
      fun r st ↦ DFunLike.congr_fun
        (hom_ext (T := R ⊛ (S ⊛ T))
          (g₁ := ((assocFwd R S T).comp (assocInv R S T)).comp (tmul.evalLeft r))
          (g₂ := tmul.evalLeft r) fun s t ↦ by simp [assocFwd_tmul, assocInv_tmul]) st) z
  map_op' := (assocFwd R S T).map_op
@[simp, grind =] theorem assoc_tmul {R : Type u} {S : Type v} {T : Type w}
    [EllipticGroup R] [EllipticGroup S] [EllipticGroup T] (r : R) (s : S) (t : T) :
    assoc R S T (tmul (tmul r s) t) = tmul r (tmul s t) := assocFwd_tmul r s t
@[simp, grind =] theorem assoc_symm_tmul {R : Type u} {S : Type v} {T : Type w}
    [EllipticGroup R] [EllipticGroup S] [EllipticGroup T] (r : R) (s : S) (t : T) :
    (assoc R S T).symm (tmul r (tmul s t)) = tmul (tmul r s) t := assocInv_tmul r s t
end EllipticTensor

/-! ### Categorical Adjunction and Preservation of Colimits -/

section CategoricalAdjunction

/-- Left tensor functor `X ↦ R ⊛ X` on `EllGrpCat`. -/
@[expose] noncomputable def tensorLeftFunctor (R : EllGrpCat.{u}) :
    EllGrpCat.{u} ⥤ EllGrpCat.{u} where
  obj X := EllGrpCat.of (R ⊛ X)
  map f := EllGrpCat.ofHom (EllipticTensor.map (Hom.id R) f.hom)
  map_id X := EllGrpCat.ext fun z ↦ DFunLike.congr_fun (EllipticTensor.map_id R X) z
  map_comp f g := EllGrpCat.ext fun z ↦ DFunLike.congr_fun
    (EllipticTensor.hom_ext (g₁ := EllipticTensor.map (Hom.id R) (f ≫ g).hom)
      (g₂ := (EllipticTensor.map (Hom.id R) g.hom).comp (EllipticTensor.map (Hom.id R) f.hom))
      fun r x ↦ by simp only [EllipticTensor.map_tmul, Hom.id_apply, Hom.comp_apply]; rfl) z
@[simp] theorem tensorLeftFunctor_obj (R X : EllGrpCat.{u}) :
    (tensorLeftFunctor R).obj X = EllGrpCat.of (R ⊛ X) := by rfl
@[simp] theorem tensorLeftFunctor_map_tmul (R : EllGrpCat.{u}) {X Y : EllGrpCat.{u}} (f : X ⟶ Y)
    (r : R) (x : X) :
    (tensorLeftFunctor R).map f (EllipticTensor.tmul r x) = EllipticTensor.tmul r (f x) :=
  EllipticTensor.map_tmul (Hom.id R) f.hom r x

/-- Right internal-hom functor `Y ↦ (R →ₑ Y)` on `EllGrpCat`. -/
@[expose] def homRightFunctor (R : EllGrpCat.{u}) : EllGrpCat.{u} ⥤ EllGrpCat.{u} where
  obj Y := EllGrpCat.of (R →ₑ Y)
  map g := EllGrpCat.ofHom
    { toFun φ := g.hom.comp φ
      map_op' φ₁ φ₂ := Hom.ext (funext fun r ↦ g.hom.map_op (φ₁ r) (φ₂ r)) }
  map_id _ := EllGrpCat.ext fun _ ↦ Hom.ext (funext fun _ ↦ rfl)
  map_comp _ _ := EllGrpCat.ext fun _ ↦ Hom.ext (funext fun _ ↦ rfl)
@[simp] theorem homRightFunctor_obj (R Y : EllGrpCat.{u}) :
    (homRightFunctor R).obj Y = EllGrpCat.of (R →ₑ Y) := by rfl
@[simp] theorem homRightFunctor_map_apply (R : EllGrpCat.{u}) {Y Z : EllGrpCat.{u}} (g : Y ⟶ Z)
    (φ : R →ₑ Y) : ((homRightFunctor R).map g).hom φ = g.hom.comp φ := by rfl

/-- Tensor-hom adjunction `(R ⊛ -) ⊣ (R →ₑ -)` on `EllGrpCat`. -/
noncomputable def tensorHomAdjunction (R : EllGrpCat.{u}) :
    tensorLeftFunctor R ⊣ homRightFunctor R :=
  Adjunction.mkOfHomEquiv
    { homEquiv X Y :=
        { toFun ψ := EllGrpCat.ofHom
            ((bimorEquivHomHom X R Y).symm (EllipticTensor.lift.symm ψ.hom).flip)
          invFun η := EllGrpCat.ofHom (EllipticTensor.lift (bimorEquivHomHom X R Y η.hom).flip)
          left_inv ψ := EllGrpCat.ext fun z ↦ DFunLike.congr_fun
            (EllipticTensor.hom_ext
              (g₁ := EllipticTensor.lift
                (bimorEquivHomHom X R Y
                  ((bimorEquivHomHom X R Y).symm (EllipticTensor.lift.symm ψ.hom).flip)).flip)
              (g₂ := ψ.hom) fun r x ↦ by
                simp only [EllipticTensor.lift_tmul, Bimor.flip_apply,
                  Equiv.apply_symm_apply]; rfl) z
          right_inv η := EllGrpCat.ext fun x ↦ by
            change ((bimorEquivHomHom X R Y).symm
              (EllipticTensor.lift.symm
                (EllipticTensor.lift (bimorEquivHomHom X R Y η.hom).flip)).flip) x = η.hom x
            rw [Equiv.symm_apply_apply, Bimor.flip_flip]; rfl }
      homEquiv_naturality_left_symm f η := EllGrpCat.ext fun z ↦ DFunLike.congr_fun
        (EllipticTensor.hom_ext
          (g₁ := EllipticTensor.lift (bimorEquivHomHom _ R _ (f ≫ η).hom).flip)
          (g₂ := (EllipticTensor.lift (bimorEquivHomHom _ R _ η.hom).flip).comp
            (EllipticTensor.map (Hom.id R) f.hom)) fun r x ↦ by
            simp only [EllipticTensor.lift_tmul, Bimor.flip_apply, Hom.comp_apply,
              EllipticTensor.map_tmul, Hom.id_apply]; rfl) z
      homEquiv_naturality_right _ _ := EllGrpCat.ext fun _ ↦ Hom.ext (funext fun _ ↦ rfl) }

/-- As a left adjoint, `X ↦ R ⊛ X` preserves all colimits of any size. -/
noncomputable instance instPreservesColimitsOfSizeTensorLeftFunctor (R : EllGrpCat.{u}) :
    PreservesColimitsOfSize.{w, v} (tensorLeftFunctor R) :=
  (tensorHomAdjunction R).leftAdjoint_preservesColimits

/-- In particular, `X ↦ R ⊛ X` preserves binary coproducts in `EllGrpCat`. -/
noncomputable instance instPreservesBinaryCoproductsTensorLeftFunctor (R : EllGrpCat.{u}) :
    PreservesColimitsOfShape (Discrete WalkingPair) (tensorLeftFunctor R) :=
  inferInstance

/-- Canonical categorical isomorphism `R ⊛ (X ⨿ Y) ≅ (R ⊛ X) ⨿ (R ⊛ Y)` in `EllGrpCat`. -/
noncomputable def tensorCoprodIso (R X Y : EllGrpCat.{u}) :
    (tensorLeftFunctor R).obj (X ⨿ Y) ≅
      (tensorLeftFunctor R).obj X ⨿ (tensorLeftFunctor R).obj Y :=
  (PreservesColimitPair.iso (tensorLeftFunctor R) X Y).symm

end CategoricalAdjunction

/-! ### Monoid-Object Bridge to `EllipticRing` -/

namespace EllipticRing
section TensorBridge

/-- Multiplication `∨ₑ` of an `EllipticRing` bundled as a bihomomorphism `Bimor A A A`. -/
def emulBimor (A : Type u) [EllipticRing A] : Bimor A A A :=
  ⟨emul, right_distrib_op, left_distrib_op⟩
@[simp, grind =] theorem emulBimor_apply {A : Type u} [EllipticRing A] (x y : A) :
    emulBimor A x y = x ∨ₑ y := by rfl

/-- Induced multiplication morphism `(A ⊛ A) →ₑ A` of an `EllipticRing`. -/
noncomputable def mulTensorHom (A : Type u) [EllipticRing A] : (A ⊛ A) →ₑ A :=
  EllipticTensor.lift (emulBimor A)
@[simp, grind =] theorem mulTensorHom_tmul {A : Type u} [EllipticRing A] (x y : A) :
    mulTensorHom A (EllipticTensor.tmul x y) = x ∨ₑ y :=
  EllipticTensor.lift_tmul (emulBimor A) x y

/-- Categorical associativity of `mulTensorHom A` on `(A ⊛ A) ⊛ A`. -/
theorem mulTensorHom_assoc (A : Type u) [EllipticRing A] :
    (mulTensorHom A).comp (EllipticTensor.map (mulTensorHom A) (EllipticGroup.Hom.id A)) =
      (mulTensorHom A).comp ((EllipticTensor.map (EllipticGroup.Hom.id A) (mulTensorHom A)).comp
        (EllipticTensor.assoc A A A).toHom) :=
  EllipticTensor.hom_ext fun xy z ↦ DFunLike.congr_fun
    (EllipticTensor.hom_ext (T := A)
      (g₁ := ((mulTensorHom A).comp
        (EllipticTensor.map (mulTensorHom A) (EllipticGroup.Hom.id A))).comp
        (EllipticTensor.tmul.evalRight z))
      (g₂ := ((mulTensorHom A).comp
        ((EllipticTensor.map (EllipticGroup.Hom.id A) (mulTensorHom A)).comp
          (EllipticTensor.assoc A A A).toHom)).comp
        (EllipticTensor.tmul.evalRight z)) fun x y ↦ by simp [emul_assoc]) xy

/-- Construct an `EllipticRing` structure extending `[EllipticGroup A]` from a morphism
`μ : (A ⊛ A) →ₑ A` and unit `e : A` whose induced binary operation `(x, y) ↦ μ (tmul x y)` is
associative with two-sided identity `e`. -/
@[expose, instance_reducible]
def ofTensorHom {A : Type u} [EllipticGroup A] (μ : (A ⊛ A) →ₑ A) (e : A)
    (hassoc : ∀ x y z : A,
      μ (EllipticTensor.tmul (μ (EllipticTensor.tmul x y)) z) =
        μ (EllipticTensor.tmul x (μ (EllipticTensor.tmul y z))))
    (hone_left : ∀ x : A, μ (EllipticTensor.tmul e x) = x)
    (hone_right : ∀ x : A, μ (EllipticTensor.tmul x e) = x) : EllipticRing A where
  emul x y := μ (EllipticTensor.tmul x y); eone := e
  left_distrib_op x y z := by rw [EllipticTensor.tmul.map_op_right, μ.map_op]
  right_distrib_op x y z := by rw [EllipticTensor.tmul.map_op_left, μ.map_op]
  emul_assoc := hassoc; eone_emul := hone_left; emul_eone := hone_right
@[simp] theorem mulTensorHom_ofTensorHom {A : Type u} [EllipticGroup A] (μ : (A ⊛ A) →ₑ A) (e : A)
    (hassoc : ∀ x y z : A,
      μ (EllipticTensor.tmul (μ (EllipticTensor.tmul x y)) z) =
        μ (EllipticTensor.tmul x (μ (EllipticTensor.tmul y z))))
    (hone_left : ∀ x : A, μ (EllipticTensor.tmul e x) = x)
    (hone_right : ∀ x : A, μ (EllipticTensor.tmul x e) = x) :
    @mulTensorHom A (ofTensorHom μ e hassoc hone_left hone_right) = μ :=
  EllipticTensor.hom_ext fun x y ↦
    @mulTensorHom_tmul A (ofTensorHom μ e hassoc hone_left hone_right) x y
@[simp] theorem ofTensorHom_mulTensorHom (A : Type u) [inst : EllipticRing A] :
    ofTensorHom (mulTensorHom A) eone (fun x y z ↦ by simp [emul_assoc])
      (fun x ↦ by simp) (fun x ↦ by simp) = inst := by
  cases inst; dsimp only [ofTensorHom]; congr; funext x y; exact EllipticTensor.lift_tmul _ x y

/-- Bijection between `EllipticRing` structures on `A` extending a given `inst : EllipticGroup A`
and pairs `(μ, e)` consisting of `μ : (A ⊛ A) →ₑ A` and `e : A` satisfying associativity and
two-sided identity. -/
noncomputable def equivTensorHom (A : Type u) [inst : EllipticGroup A] :
    {R : EllipticRing A // R.toEllipticGroup = inst} ≃
      {p : ((A ⊛ A) →ₑ A) × A //
        (∀ x y z : A,
          p.1 (EllipticTensor.tmul (p.1 (EllipticTensor.tmul x y)) z) =
            p.1 (EllipticTensor.tmul x (p.1 (EllipticTensor.tmul y z)))) ∧
        (∀ x : A, p.1 (EllipticTensor.tmul p.2 x) = x) ∧
        (∀ x : A, p.1 (EllipticTensor.tmul x p.2) = x)} where
  toFun R := by
    rcases R with ⟨R, hR⟩; subst hR; let _ : EllipticRing A := R
    exact ⟨(mulTensorHom A, eone),
      fun x y z ↦ by simp [emul_assoc], fun x ↦ by simp, fun x ↦ by simp⟩
  invFun p := ⟨ofTensorHom p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2, rfl⟩
  left_inv R := by
    rcases R with ⟨R, hR⟩; subst hR; exact Subtype.ext (@ofTensorHom_mulTensorHom A R)
  right_inv p := by
    rcases p with ⟨⟨μ, e⟩, hassoc, hl, hr⟩
    exact Subtype.ext (Prod.ext (mulTensorHom_ofTensorHom μ e hassoc hl hr) rfl)
end TensorBridge
end EllipticRing

/-! ### Tensor Product with `_1 ℤ` -/

section TensorOneInt
private def shiftOneIntEquivFinOne :
    Shift (1 : ℤ) ≃ₑ Shift (Pi.single 0 (1 : ℤ) : Fin 1 → ℤ) where
  toFun n := ⟨fun _ ↦ n.val⟩; invFun f := ⟨f.val 0⟩; left_inv _ := Shift.ext rfl
  right_inv f := Shift.ext (funext fun i ↦ congrArg f.val (Subsingleton.elim 0 i))
  map_op' x y := Shift.ext (funext fun i ↦ by rw [Subsingleton.elim i 0]; simp)

/-- For any elliptic group `T`, evaluation at `⟨0⟩` gives `(Shift (1 : ℤ) →ₑ T) ≃ₑ T`. -/
def Shift.homShiftOneIntGeneralEquiv (T : Type u) [EllipticGroup T] :
    (Shift (1 : ℤ) →ₑ T) ≃ₑ T where
  toFun φ := φ ⟨0⟩
  invFun t := ((Shift.freeFinEquiv 1 T).symm fun _ ↦ t).comp shiftOneIntEquivFinOne.toHom
  left_inv φ := by
    let ψ : Shift (Pi.single 0 (1 : ℤ) : Fin 1 → ℤ) →ₑ T :=
      φ.comp shiftOneIntEquivFinOne.symm.toHom
    have hψ : (Shift.freeFinEquiv 1 T).symm (fun _ ↦ φ ⟨0⟩) = ψ := by
      have hfun : (fun _ : Fin 1 ↦ φ ⟨0⟩) = Shift.freeFinEquiv 1 T ψ := by
        funext i; rw [Subsingleton.elim i 0, Shift.freeFinEquiv_apply]; rfl
      rw [hfun, Equiv.symm_apply_apply]
    ext n
    change ((Shift.freeFinEquiv 1 T).symm (fun _ ↦ φ ⟨0⟩)) (shiftOneIntEquivFinOne n) = φ n
    rw [hψ]; exact congrArg φ (shiftOneIntEquivFinOne.symm_apply_apply n)
  right_inv t := by
    have h := congrFun ((Shift.freeFinEquiv 1 T).apply_symm_apply (fun _ ↦ t)) 0
    rw [Shift.freeFinEquiv_apply] at h; exact h
  map_op' _ _ := rfl
@[simp, grind =] theorem Shift.homShiftOneIntGeneralEquiv_apply {T : Type u} [EllipticGroup T]
    (φ : Shift (1 : ℤ) →ₑ T) : Shift.homShiftOneIntGeneralEquiv T φ = φ ⟨0⟩ := by rfl

/-- Tensoring any elliptic group `S` on the left with `Shift (1 : ℤ)` yields `S` via
`tmul ⟨0⟩ s ↤ s`. -/
noncomputable def tensorOneIntEquiv (S : Type u) [EllipticGroup S] : (Shift (1 : ℤ) ⊛ S) ≃ₑ S :=
  let α : Shift (1 : ℤ) →ₑ (S →ₑ S) :=
    (Shift.homShiftOneIntGeneralEquiv (S →ₑ S)).symm (Hom.id S)
  have hα0 : α ⟨0⟩ = Hom.id S :=
    (Shift.homShiftOneIntGeneralEquiv (S →ₑ S)).apply_symm_apply (Hom.id S)
  let fwd : (Shift (1 : ℤ) ⊛ S) →ₑ S := homTensorEquiv (Shift (1 : ℤ)) S S α
  let inv : S →ₑ (Shift (1 : ℤ) ⊛ S) := EllipticTensor.tmul.evalLeft ⟨0⟩
  { toFun := fwd, invFun := inv
    left_inv z := by
      have hcomp : inv.comp fwd = Hom.id (Shift (1 : ℤ) ⊛ S) := by
        apply (homTensorEquiv (Shift (1 : ℤ)) S (Shift (1 : ℤ) ⊛ S)).symm.injective
        apply (Shift.homShiftOneIntGeneralEquiv (S →ₑ (Shift (1 : ℤ) ⊛ S))).injective
        exact DFunLike.ext _ _ fun s ↦ by simp [fwd, inv, hα0]
      exact DFunLike.congr_fun hcomp z
    right_inv s := by change fwd (EllipticTensor.tmul ⟨0⟩ s) = s; simp [fwd, hα0]
    map_op' := fwd.map_op }
@[simp, grind =] theorem tensorOneIntEquiv_symm_apply {S : Type u} [EllipticGroup S] (s : S) :
    (tensorOneIntEquiv S).symm s = EllipticTensor.tmul ⟨0⟩ s := by rfl
@[simp, grind =] theorem tensorOneIntEquiv_tmul_zero {S : Type u} [EllipticGroup S] (s : S) :
    tensorOneIntEquiv S (EllipticTensor.tmul ⟨0⟩ s) = s := by
  rw [← tensorOneIntEquiv_symm_apply, Equiv.apply_symm_apply]

private def shiftULiftOneIntEquiv : Shift (1 : ULift.{u} ℤ) ≃ₑ Shift (1 : ℤ) where
  toFun n := ⟨n.val.down⟩; invFun m := ⟨ULift.up m.val⟩
  left_inv _ := rfl; right_inv _ := rfl; map_op' _ _ := Shift.ext rfl

/-- Universe-homogeneous isomorphism `(Shift (1 : ULift.{u} ℤ) ⊛ S) ≃ₑ S` in `Type u`. -/
noncomputable def tensorShiftOneIntEquiv (S : Type u) [EllipticGroup S] :
    (Shift (1 : ULift.{u} ℤ) ⊛ S) ≃ₑ S :=
  (EllipticTensor.congr shiftULiftOneIntEquiv (Equiv.refl S)).trans (tensorOneIntEquiv S)
@[simp, grind =] theorem tensorShiftOneIntEquiv_tmul_zero {S : Type u} [EllipticGroup S] (s : S) :
    tensorShiftOneIntEquiv S (EllipticTensor.tmul ⟨0⟩ s) = s := by
  simp only [tensorShiftOneIntEquiv, Equiv.trans_apply, EllipticTensor.congr_tmul,
    Equiv.refl_apply]
  exact tensorOneIntEquiv_tmul_zero s
@[simp, grind =] theorem tensorShiftOneIntEquiv_symm_apply {S : Type u} [EllipticGroup S]
    (s : S) : (tensorShiftOneIntEquiv S).symm s = EllipticTensor.tmul ⟨0⟩ s := by
  change (EllipticTensor.congr shiftULiftOneIntEquiv (Equiv.refl S)).symm
    ((tensorOneIntEquiv S).symm s) = EllipticTensor.tmul ⟨0⟩ s
  rw [tensorOneIntEquiv_symm_apply, EllipticTensor.congr_symm_tmul]; rfl

/-- Specialization `(Shift (1 : ℤ) ⊛ Shift a) ≃ₑ Shift a` for any abelian shift `_a A`. -/
noncomputable def tensorOneIntShiftEquiv {A : Type u} [AddCommGroup A] (a : A) :
    (Shift (1 : ℤ) ⊛ Shift a) ≃ₑ Shift a := tensorOneIntEquiv (Shift a)

/-- Specialization `(Shift (1 : ℤ) ⊛ Shift (0 : A)) ≃ₑ Shift (0 : A)` for any abelian group. -/
noncomputable def tensorOneIntShiftZeroEquiv (A : Type u) [AddCommGroup A] :
    (Shift (1 : ℤ) ⊛ Shift (0 : A)) ≃ₑ Shift (0 : A) := tensorOneIntEquiv (Shift (0 : A))
end TensorOneInt

/-! ### Tensor Product `_0 A ⊛ _0 B` (Repaired) and Counterexamples -/

section TensorShiftZero
private lemma zero_sub_sub_self_quotient_threeSMulSubgroup {G : Type*} [AddCommGroup G]
    (q : G ⧸ threeSMulSubgroup G) : 0 - q - q = q := by
  have h3n : (3 : ℕ) • q = 0 := QuotientAddGroup.induction_on q fun g ↦ by
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, mem_threeSMulSubgroup]
    exact ⟨g, rfl⟩
  have h3 : q + q + q = 0 := by simpa only [succ_nsmul, zero_nsmul, zero_add, add_assoc] using h3n
  calc 0 - q - q = (q + q + q) - q - q := by rw [h3]
    _ = q := by abel

/-- Universal bihomomorphism from `Shift (0 : A)` and `Shift (0 : B)` to
`Shift (0 : (A ⧸ threeSMulSubgroup A) × (B ⧸ threeSMulSubgroup B) × (A ⊗[ℤ] B))`. -/
def shiftZeroBimor (A : Type u) (B : Type v) [AddCommGroup A] [AddCommGroup B] :
    Bimor (Shift (0 : A)) (Shift (0 : B))
      (Shift (0 : (A ⧸ threeSMulSubgroup A) × (B ⧸ threeSMulSubgroup B) × (A ⊗[ℤ] B))) where
  toFun x y := ⟨(QuotientAddGroup.mk x.val, QuotientAddGroup.mk y.val, x.val ⊗ₜ[ℤ] y.val)⟩
  map_op_left' x₁ x₂ y := Shift.ext <| Prod.ext (by simp [QuotientAddGroup.mk_sub]) <| Prod.ext
    (by simpa using
      (zero_sub_sub_self_quotient_threeSMulSubgroup (QuotientAddGroup.mk y.val)).symm)
    (by simp [TensorProduct.sub_tmul, TensorProduct.neg_tmul])
  map_op_right' x y₁ y₂ := Shift.ext <| Prod.ext
    (by simpa using
      (zero_sub_sub_self_quotient_threeSMulSubgroup (QuotientAddGroup.mk x.val)).symm) <|
    Prod.ext (by simp [QuotientAddGroup.mk_sub])
      (by simp [TensorProduct.tmul_sub, TensorProduct.tmul_neg])
@[simp, grind =] theorem shiftZeroBimor_apply {A : Type u} {B : Type v} [AddCommGroup A]
    [AddCommGroup B] (x : Shift (0 : A)) (y : Shift (0 : B)) :
    shiftZeroBimor A B x y =
      ⟨(QuotientAddGroup.mk x.val, QuotientAddGroup.mk y.val, x.val ⊗ₜ[ℤ] y.val)⟩ := by rfl

section Construction
variable (A : Type u) (B : Type v) [AddCommGroup A] [AddCommGroup B]
private lemma isFlex_tmul_zero_zero :
    IsFlex (EllipticTensor.tmul (⟨0⟩ : Shift (0 : A)) (⟨0⟩ : Shift (0 : B))) := by
  let zA : Shift (0 : A) := ⟨0⟩; let zB : Shift (0 : B) := ⟨0⟩
  change EllipticTensor.tmul zA zB ⋆ EllipticTensor.tmul zA zB = EllipticTensor.tmul zA zB
  rw [← EllipticTensor.tmul.map_op_left, show zA ⋆ zA = zA from Shift.ext (by simp [zA])]

private abbrev TensorZeroAssoc : Type (max u v) :=
  AssocAdd (Shift (0 : A) ⊛ Shift (0 : B))
    (EllipticTensor.tmul (⟨0⟩ : Shift (0 : A)) (⟨0⟩ : Shift (0 : B)))

private def tensorZeroToShiftAssoc :
    (Shift (0 : A) ⊛ Shift (0 : B)) ≃ₑ Shift (0 : TensorZeroAssoc A B) where
  toFun z := ⟨⟨z⟩⟩; invFun c := c.val.val; left_inv _ := rfl; right_inv _ := rfl
  map_op' x y := Shift.ext <| AssocAdd.ext <| by
    let o := EllipticTensor.tmul (⟨0⟩ : Shift (0 : A)) (⟨0⟩ : Shift (0 : B))
    have h := op_eq_assocSub_assocSub o x y
    have hflex : (o ⋆ o : Shift (0 : A) ⊛ Shift (0 : B)) = o := isFlex_tmul_zero_zero A B
    rw [hflex] at h; change x ⋆ y = ((0 : TensorZeroAssoc A B) - ⟨x⟩ - ⟨y⟩).val
    rw [AssocAdd.val_sub, AssocAdd.val_sub, AssocAdd.val_zero]; exact h
private lemma tensorZeroToShiftAssoc_symm_apply (c : Shift (0 : TensorZeroAssoc A B)) :
    (tensorZeroToShiftAssoc A B).symm c = c.val.val := rfl

private def leftSliceLin (b : B) : A →+ TensorZeroAssoc A B :=
  let φ : Shift (0 : A) →ₑ Shift (0 : TensorZeroAssoc A B) :=
    (tensorZeroToShiftAssoc A B).toHom.comp (EllipticTensor.tmul.evalRight ⟨b⟩)
  AddMonoidHom.mk' (fun a ↦ (φ ⟨a⟩).val - (φ ⟨0⟩).val) (Shift.hom_linear_add φ)
private lemma leftSliceLin_apply (b : B) (a : A) :
    leftSliceLin A B b a = (⟨EllipticTensor.tmul ⟨a⟩ ⟨b⟩⟩ : TensorZeroAssoc A B) -
      ⟨EllipticTensor.tmul ⟨0⟩ ⟨b⟩⟩ := rfl

private def rightSliceLin (a : A) : B →+ TensorZeroAssoc A B :=
  let ψ : Shift (0 : B) →ₑ Shift (0 : TensorZeroAssoc A B) :=
    (tensorZeroToShiftAssoc A B).toHom.comp (EllipticTensor.tmul.evalLeft ⟨a⟩)
  AddMonoidHom.mk' (fun b ↦ (ψ ⟨b⟩).val - (ψ ⟨0⟩).val) (Shift.hom_linear_add ψ)
private lemma rightSliceLin_apply (a : A) (b : B) :
    rightSliceLin A B a b = (⟨EllipticTensor.tmul ⟨a⟩ ⟨b⟩⟩ : TensorZeroAssoc A B) -
      ⟨EllipticTensor.tmul ⟨a⟩ ⟨0⟩⟩ := rfl

private def leftAxisAddHom : A →+ TensorZeroAssoc A B where
  toFun a := ⟨EllipticTensor.tmul ⟨a⟩ ⟨0⟩⟩; map_zero' := rfl
  map_add' a₁ a₂ := by
    have h0 : (⟨EllipticTensor.tmul ⟨0⟩ ⟨0⟩⟩ : TensorZeroAssoc A B) = 0 := rfl
    simpa only [leftSliceLin_apply, h0, sub_zero] using (leftSliceLin A B 0).map_add a₁ a₂
private lemma three_nsmul_leftAxisAddHom (a : A) : (3 : ℕ) • leftAxisAddHom A B a = 0 := by
  let ψ := (tensorZeroToShiftAssoc A B).toHom.comp
    (EllipticTensor.tmul.evalLeft (⟨a⟩ : Shift (0 : A)))
  change (3 : ℕ) • (ψ ⟨0⟩).val = 0; simpa only [sub_self, add_zero] using Shift.hom_compat ψ
private def leftQuotAddHom : (A ⧸ threeSMulSubgroup A) →+ TensorZeroAssoc A B :=
  QuotientAddGroup.lift (threeSMulSubgroup A) (leftAxisAddHom A B) fun x hx ↦ by
    rw [mem_threeSMulSubgroup] at hx; rcases hx with ⟨y, rfl⟩
    rw [AddMonoidHom.mem_ker, map_nsmul, three_nsmul_leftAxisAddHom]

private def rightAxisAddHom : B →+ TensorZeroAssoc A B where
  toFun b := ⟨EllipticTensor.tmul ⟨0⟩ ⟨b⟩⟩; map_zero' := rfl
  map_add' b₁ b₂ := by
    have h0 : (⟨EllipticTensor.tmul ⟨0⟩ ⟨0⟩⟩ : TensorZeroAssoc A B) = 0 := rfl
    simpa only [rightSliceLin_apply, h0, sub_zero] using (rightSliceLin A B 0).map_add b₁ b₂
private lemma three_nsmul_rightAxisAddHom (b : B) : (3 : ℕ) • rightAxisAddHom A B b = 0 := by
  let φ := (tensorZeroToShiftAssoc A B).toHom.comp
    (EllipticTensor.tmul.evalRight (⟨b⟩ : Shift (0 : B)))
  change (3 : ℕ) • (φ ⟨0⟩).val = 0; simpa only [sub_self, add_zero] using Shift.hom_compat φ
private def rightQuotAddHom : (B ⧸ threeSMulSubgroup B) →+ TensorZeroAssoc A B :=
  QuotientAddGroup.lift (threeSMulSubgroup B) (rightAxisAddHom A B) fun y hy ↦ by
    rw [mem_threeSMulSubgroup] at hy; rcases hy with ⟨z, rfl⟩
    rw [AddMonoidHom.mem_ker, map_nsmul, three_nsmul_rightAxisAddHom]

private def crossBilinAddHom : A →+ B →+ TensorZeroAssoc A B where
  toFun a := rightSliceLin A B a - rightAxisAddHom A B
  map_zero' := AddMonoidHom.ext fun b ↦ by
    change rightSliceLin A B 0 b - rightAxisAddHom A B b = 0; rw [rightSliceLin_apply]
    change (⟨EllipticTensor.tmul ⟨0⟩ ⟨b⟩⟩ : TensorZeroAssoc A B) - 0 -
      ⟨EllipticTensor.tmul ⟨0⟩ ⟨b⟩⟩ = 0; abel
  map_add' a₁ a₂ := AddMonoidHom.ext fun b ↦ by
    have hlin (a : A) : (rightSliceLin A B a - rightAxisAddHom A B) b =
        (leftSliceLin A B b - leftAxisAddHom A B) a := by
      change (⟨EllipticTensor.tmul ⟨a⟩ ⟨b⟩⟩ : TensorZeroAssoc A B) -
          ⟨EllipticTensor.tmul ⟨a⟩ ⟨0⟩⟩ - ⟨EllipticTensor.tmul ⟨0⟩ ⟨b⟩⟩ =
        (⟨EllipticTensor.tmul ⟨a⟩ ⟨b⟩⟩ : TensorZeroAssoc A B) -
          ⟨EllipticTensor.tmul ⟨0⟩ ⟨b⟩⟩ - ⟨EllipticTensor.tmul ⟨a⟩ ⟨0⟩⟩; abel
    change (rightSliceLin A B (a₁ + a₂) - rightAxisAddHom A B) b =
      (rightSliceLin A B a₁ - rightAxisAddHom A B) b +
        (rightSliceLin A B a₂ - rightAxisAddHom A B) b
    rw [hlin (a₁ + a₂), hlin a₁, hlin a₂, map_add]

private def crossTensorAddHom : (A ⊗[ℤ] B) →+ TensorZeroAssoc A B :=
  TensorProduct.liftAddHom (crossBilinAddHom A B) fun n a b ↦ by
    rw [map_zsmul (crossBilinAddHom A B) n a, AddMonoidHom.smul_apply,
      map_zsmul (crossBilinAddHom A B a) n b]
private lemma crossTensorAddHom_tmul (a : A) (b : B) :
    crossTensorAddHom A B (a ⊗ₜ[ℤ] b) =
      (⟨EllipticTensor.tmul ⟨a⟩ ⟨b⟩⟩ : TensorZeroAssoc A B) -
        leftAxisAddHom A B a - rightAxisAddHom A B b :=
  TensorProduct.liftAddHom_tmul _ _ a b

private abbrev ShiftZeroTarget : Type (max u v) :=
  (A ⧸ threeSMulSubgroup A) × (B ⧸ threeSMulSubgroup B) × (A ⊗[ℤ] B)
private def totalTargetToAssocAddHom : ShiftZeroTarget A B →+ TensorZeroAssoc A B where
  toFun p := leftQuotAddHom A B p.1 + rightQuotAddHom A B p.2.1 + crossTensorAddHom A B p.2.2
  map_zero' := by simp
  map_add' p q := by simp only [Prod.fst_add, Prod.snd_add, map_add]; abel

/-- Repaired isomorphism for the elliptic tensor product of zero shifts:
`_0 A ⊛ _0 B ≃ₑ _0 ((A ⧸ 3A) × (B ⧸ 3B) × (A ⊗[ℤ] B))`. -/
noncomputable def tensorShiftZeroEquiv :
    (Shift (0 : A) ⊛ Shift (0 : B)) ≃ₑ
      Shift (0 : (A ⧸ threeSMulSubgroup A) × (B ⧸ threeSMulSubgroup B) × (A ⊗[ℤ] B)) :=
  let fwd : (Shift (0 : A) ⊛ Shift (0 : B)) →ₑ Shift (0 : ShiftZeroTarget A B) :=
    EllipticTensor.lift (shiftZeroBimor A B)
  let inv : Shift (0 : ShiftZeroTarget A B) →ₑ (Shift (0 : A) ⊛ Shift (0 : B)) :=
    (tensorZeroToShiftAssoc A B).symm.toHom.comp
      (Shift.homOfAddMonoidHomZero (totalTargetToAssocAddHom A B))
  { toFun := fwd, invFun := inv
    left_inv z := by
      refine DFunLike.congr_fun
        (EllipticTensor.hom_ext (g₁ := inv.comp fwd) (g₂ := Hom.id _) fun ⟨a⟩ ⟨b⟩ ↦ ?_) z
      change inv (fwd (EllipticTensor.tmul ⟨a⟩ ⟨b⟩)) = EllipticTensor.tmul ⟨a⟩ ⟨b⟩
      dsimp only [fwd, inv, Hom.comp_apply, Equiv.coe_toHom]
      rw [EllipticTensor.lift_tmul, shiftZeroBimor_apply, Shift.homOfAddMonoidHomZero_apply,
        tensorZeroToShiftAssoc_symm_apply]
      have hsum : totalTargetToAssocAddHom A B
          (QuotientAddGroup.mk a, QuotientAddGroup.mk b, a ⊗ₜ[ℤ] b) =
          (⟨EllipticTensor.tmul ⟨a⟩ ⟨b⟩⟩ : TensorZeroAssoc A B) := by
        change leftAxisAddHom A B a + rightAxisAddHom A B b +
          crossTensorAddHom A B (a ⊗ₜ[ℤ] b) = _
        rw [crossTensorAddHom_tmul]; abel
      rw [hsum]
    right_inv w := by
      let ψ : Shift (0 : TensorZeroAssoc A B) →ₑ Shift (0 : ShiftZeroTarget A B) :=
        fwd.comp (tensorZeroToShiftAssoc A B).symm.toHom
      have hfwd (a : A) (b : B) : (fwd (EllipticTensor.tmul ⟨a⟩ ⟨b⟩)).val =
          (QuotientAddGroup.mk a, QuotientAddGroup.mk b, a ⊗ₜ[ℤ] b) := by
        rw [show fwd (EllipticTensor.tmul ⟨a⟩ ⟨b⟩) = shiftZeroBimor A B ⟨a⟩ ⟨b⟩ from
          EllipticTensor.lift_tmul _ _ _, shiftZeroBimor_apply]
      have hψ0 : (ψ ⟨0⟩).val = 0 := by
        change (fwd (EllipticTensor.tmul ⟨0⟩ ⟨0⟩)).val = 0
        rw [hfwd, QuotientAddGroup.mk_zero, QuotientAddGroup.mk_zero, TensorProduct.zero_tmul]
        rfl
      let fwdAdd : TensorZeroAssoc A B →+ ShiftZeroTarget A B :=
        { toFun c := (ψ ⟨c⟩).val, map_zero' := hψ0
          map_add' c₁ c₂ := by
            have hlin := Shift.hom_linear_add ψ c₁ c₂
            rwa [hψ0, sub_zero, sub_zero, sub_zero] at hlin }
      have h1 (qA : A ⧸ threeSMulSubgroup A) : fwdAdd (leftQuotAddHom A B qA) = (qA, 0, 0) :=
        QuotientAddGroup.induction_on qA fun a ↦ by
          change (fwd (EllipticTensor.tmul ⟨a⟩ ⟨0⟩)).val = (QuotientAddGroup.mk a, 0, 0)
          rw [hfwd, QuotientAddGroup.mk_zero, TensorProduct.tmul_zero]
      have h2 (qB : B ⧸ threeSMulSubgroup B) : fwdAdd (rightQuotAddHom A B qB) = (0, qB, 0) :=
        QuotientAddGroup.induction_on qB fun b ↦ by
          change (fwd (EllipticTensor.tmul ⟨0⟩ ⟨b⟩)).val = (0, QuotientAddGroup.mk b, 0)
          rw [hfwd, QuotientAddGroup.mk_zero, TensorProduct.zero_tmul]
      have h3 (t : A ⊗[ℤ] B) : fwdAdd (crossTensorAddHom A B t) = (0, 0, t) := by
        let lhs : (A ⊗[ℤ] B) →+ ShiftZeroTarget A B := fwdAdd.comp (crossTensorAddHom A B)
        let rhs : (A ⊗[ℤ] B) →+ ShiftZeroTarget A B :=
          { toFun z := (0, 0, z), map_zero' := rfl
            map_add' _ _ := Prod.ext (by simp) (Prod.ext (by simp) (by simp)) }
        change lhs.toIntLinearMap t = rhs.toIntLinearMap t
        refine congrArg (fun f : (A ⊗[ℤ] B) →ₗ[ℤ] ShiftZeroTarget A B ↦ f t)
          (TensorProduct.ext' fun a b ↦ ?_)
        change fwdAdd (crossTensorAddHom A B (a ⊗ₜ[ℤ] b)) = (0, 0, a ⊗ₜ[ℤ] b)
        rw [crossTensorAddHom_tmul, map_sub, map_sub]
        change (fwd (EllipticTensor.tmul ⟨a⟩ ⟨b⟩)).val -
          (fwd (EllipticTensor.tmul ⟨a⟩ ⟨0⟩)).val -
            (fwd (EllipticTensor.tmul ⟨0⟩ ⟨b⟩)).val = (0, 0, a ⊗ₜ[ℤ] b)
        rw [hfwd, hfwd, hfwd, QuotientAddGroup.mk_zero, TensorProduct.tmul_zero,
          TensorProduct.zero_tmul]
        exact Prod.ext (by simp) (Prod.ext (by simp) (by simp))
      rcases w with ⟨⟨qA, qB, t⟩⟩; apply Shift.ext
      change fwdAdd (leftQuotAddHom A B qA + rightQuotAddHom A B qB +
        crossTensorAddHom A B t) = (qA, qB, t)
      rw [map_add, map_add, h1 qA, h2 qB, h3 t]
      exact Prod.ext (by simp) (Prod.ext (by simp) (by simp))
    map_op' := fwd.map_op }
@[simp, grind =] theorem tensorShiftZeroEquiv_tmul (a : A) (b : B) :
    tensorShiftZeroEquiv A B (EllipticTensor.tmul ⟨a⟩ ⟨b⟩) =
      ⟨(QuotientAddGroup.mk a, QuotientAddGroup.mk b, a ⊗ₜ[ℤ] b)⟩ :=
  EllipticTensor.lift_tmul (shiftZeroBimor A B) ⟨a⟩ ⟨b⟩
end Construction

/-- `_0 ℤ ⊛ _0 ℤ` is a nontrivial elliptic group. -/
theorem nontrivial_tensor_shiftZero_int :
    Nontrivial (Shift (0 : ℤ) ⊛ Shift (0 : ℤ)) := by
  refine ⟨EllipticTensor.tmul ⟨0⟩ ⟨0⟩, EllipticTensor.tmul ⟨1⟩ ⟨1⟩, fun h ↦ ?_⟩
  have htp : ((0 : ℤ) ⊗ₜ[ℤ] (0 : ℤ)) = (1 : ℤ) ⊗ₜ[ℤ] 1 := by
    have h' := congrArg (fun z ↦ (tensorShiftZeroEquiv ℤ ℤ z).val.2.2) h
    simpa [tensorShiftZeroEquiv_tmul] using h'
  have h01 := congrArg (TensorProduct.lid ℤ ℤ) htp
  simp at h01

private lemma subsingleton_tensorProduct_punit :
    Subsingleton (PUnit.{u + 1} ⊗[ℤ] PUnit.{v + 1}) := by
  refine ⟨fun x y ↦ ?_⟩
  have hz (z : PUnit.{u + 1} ⊗[ℤ] PUnit.{v + 1}) : z = 0 := by
    induction z using TensorProduct.inductionOn with
    | tmul a _ => rw [Subsingleton.elim a 0, TensorProduct.zero_tmul]
    | add _ _ ih₁ ih₂ => rw [ih₁, ih₂, add_zero]
  rw [hz x, hz y]

/-- The elliptic tensor product `_0 PUnit ⊛ _0 PUnit` of trivial zero-shifts is a subsingleton. -/
theorem subsingleton_tensor_shiftZero_punit :
    Subsingleton (Shift (0 : PUnit.{u + 1}) ⊛ Shift (0 : PUnit.{u + 1})) := by
  have _ : Subsingleton (PUnit.{u + 1} ⧸ threeSMulSubgroup PUnit.{u + 1}) :=
    ⟨fun x y ↦ QuotientAddGroup.induction_on x fun a ↦
      QuotientAddGroup.induction_on y fun b ↦
        congrArg QuotientAddGroup.mk (Subsingleton.elim a b)⟩
  have _ : Subsingleton (PUnit.{u + 1} ⊗[ℤ] PUnit.{u + 1}) := subsingleton_tensorProduct_punit
  exact ⟨fun _ _ ↦ (tensorShiftZeroEquiv PUnit.{u + 1} PUnit.{u + 1}).injective
    (Shift.ext (Subsingleton.elim _ _))⟩

/-- Counterexample to an extra `ℤ/3ℤ` summand: `_0 PUnit ⊛ _0 PUnit` is not isomorphic to
`_0 (ℤ/3ℤ)`. -/
theorem isEmpty_tensor_shiftZero_punit_equiv_zmod3 :
    IsEmpty ((Shift (0 : PUnit.{1}) ⊛ Shift (0 : PUnit.{1})) ≃ₑ Shift (0 : ZMod 3)) := by
  have _ := subsingleton_tensor_shiftZero_punit.{0}
  refine ⟨fun e ↦ absurd (by
    rw [← e.apply_symm_apply ⟨0⟩, ← e.apply_symm_apply ⟨1⟩,
      Subsingleton.elim (e.symm ⟨0⟩) (e.symm ⟨1⟩)] : (⟨0⟩ : Shift (0 : ZMod 3)) = ⟨1⟩)
    (by simp [Shift.ext_iff])⟩

/-- Direct refutation of the literal four-summand formula
`_0 (ℤ/3ℤ × PUnit/3PUnit × PUnit/3PUnit × (PUnit ⊗[ℤ] PUnit))` at `A = B = PUnit`. -/
theorem isEmpty_tensor_shiftZero_punit_equiv_literal :
    IsEmpty
      ((Shift (0 : PUnit.{1}) ⊛ Shift (0 : PUnit.{1})) ≃ₑ
        Shift (0 : ZMod 3 × (PUnit.{1} ⧸ threeSMulSubgroup PUnit.{1}) ×
          (PUnit.{1} ⧸ threeSMulSubgroup PUnit.{1}) × (PUnit.{1} ⊗[ℤ] PUnit.{1}))) := by
  have _ := subsingleton_tensor_shiftZero_punit.{0}
  refine ⟨fun e ↦ ?_⟩
  let z₀ := (⟨(0, 0, 0, 0)⟩ : Shift (0 : ZMod 3 × (PUnit.{1} ⧸ threeSMulSubgroup PUnit.{1}) ×
    (PUnit.{1} ⧸ threeSMulSubgroup PUnit.{1}) × (PUnit.{1} ⊗[ℤ] PUnit.{1})))
  let z₁ := (⟨(1, 0, 0, 0)⟩ : Shift (0 : ZMod 3 × (PUnit.{1} ⧸ threeSMulSubgroup PUnit.{1}) ×
    (PUnit.{1} ⧸ threeSMulSubgroup PUnit.{1}) × (PUnit.{1} ⊗[ℤ] PUnit.{1})))
  have hne : z₀ ≠ z₁ := fun h ↦ absurd (congrArg (fun x ↦ x.val.1) h) (by decide)
  exact hne (by
    rw [← e.apply_symm_apply z₀, ← e.apply_symm_apply z₁,
      Subsingleton.elim (e.symm z₀) (e.symm z₁)])

end TensorShiftZero
end EllipticGroup
end Papers.arxiv_2201_05553
