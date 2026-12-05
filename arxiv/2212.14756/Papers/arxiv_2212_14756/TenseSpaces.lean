module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Almiñana, G. Pelaitay, W. Zuluaga, "On
   Heyting algebras with negative tense operators", arXiv:2212.14756,
   https://arxiv.org/abs/2212.14756. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_14756.Defs
public import PaperLib.Logic.NonClassical.EsakiaCategory

/-!
# Negative Tense Esakia Spaces and the Contravariant Functor to Tense H-Algebras

This module formalizes Section 4.1 of *On Heyting algebras with negative tense operators*
(`arXiv:2212.14756v1`) on top of `Papers.arxiv-2212.14756.Defs` and
`PaperLib.Logic.NonClassical.EsakiaCategory`, using standard Lean axioms.

## Main declarations

- `IsTenseHSpace`: tense H-spaces (compact partially ordered Esakia spaces equipped with a
  binary relation `R` satisfying closedness of fibers, order-convexity, and stability of
  `ClopenUpperSet X` under `relG`, `relH`, `relF`, `relP`), together with compactness and
  convexity helper lemmas and a finite nontrivial witness on `Fin 2`.
- `TenseHHom`, `TenseHIso`, `TenseHCat`: tense H-functions (Esakia morphisms satisfying
  conditions (m1)–(m5)), tense H-isomorphisms, and the concrete category `TenseHCat`
  ($\mathbf{tHS}$).
- `exists_clopenUpperSet_sep_of_not_rel`: clopen upper-set separation for pairs outside `R`
  (`\label{lt}`).
- `TenseHHom.preimage_relG`, `TenseHHom.preimage_relH`, `TenseHHom.preimage_relF`,
  `TenseHHom.preimage_relP`, `tenseHHomOfConditionM`, `isTenseHHom_iff_M`: characterization of
  tense H-morphisms via preimage commutation conditions (M1)–(M5) (`\label{l5}`, `\label{l6}`,
  `\label{p1}`).
- `clopenUpperRelG`, `clopenUpperRelH`, `clopenUpperRelF`, `clopenUpperRelP`,
  `clopenUpperTenseHeytingAlgebra`, `TenseHHom.comapTenseHeytingHom`, `tenseSpaceToAlg`: the
  tense H-algebra structure on `ClopenUpperSet X` (`\label{lemma8}`), contravariant functoriality
  on morphisms (`\label{lemma10}`), and the functor
  `tenseSpaceToAlg : TenseHCat.{u} ⥤ TenseHeytingCat.{u}ᵒᵖ` ($\Psi$).

## Source correspondence

- `25_10_19.tex`, Section 4.1:
  - Tense H-space definition: `IsTenseHSpace`
  - Tense H-function definition: `TenseHHom`, `TenseHIso`, `TenseHCat`
  - `\label{lt}`: `exists_clopenUpperSet_sep_of_not_rel`
  - `\label{l5}`: `TenseHHom.preimage_relG`, `TenseHHom.preimage_relH`,
    `TenseHHom.preimage_relF`, `TenseHHom.preimage_relP`
  - `\label{l6}`: `tenseHHomOfConditionM`
  - `\label{p1}`: `isTenseHHom_iff_M`
  - `\label{lemma8}`: `clopenUpperTenseHeytingAlgebra`
  - `\label{lemma10}` and `\Psi`: `TenseHHom.comapTenseHeytingHom`, `tenseSpaceToAlg`
-/

public section

namespace Papers.arxiv_2212_14756

open CategoryTheory
open scoped EsakiaIso

universe u

/-! ### Tense H-spaces (`25_10_19.tex:616-623`) -/

/-- A tense H-space structure on a compact partially ordered Esakia space `X` consists of a binary
relation `R` whose forward and backward point fibers are closed, whose forward fibers are
order-convex, and such that `relG`, `relH`, `relF`, and `relP` preserve clopen upper sets. -/
class IsTenseHSpace {X : Type*} [PartialOrder X] [TopologicalSpace X] [CompactSpace X]
    [EsakiaSpace X] (R : X → X → Prop) : Prop where
  /-- For every `x`, the forward fiber `{y | R x y}` is closed. -/
  isClosed_rel (x : X) : IsClosed {y : X | R x y}
  /-- For every `x`, the backward fiber `{y | R y x}` is closed. -/
  isClosed_invRel (x : X) : IsClosed {y : X | R y x}
  /-- For every `x`, `{y | R x y}` is order-convex: `R(x) = ↓R(x) ∩ ↑R(x)`. -/
  rel_eq_convex (x : X) :
    {y : X | R x y} =
      (lowerClosure {y : X | R x y} : Set X) ∩ (upperClosure {y : X | R x y} : Set X)
  /-- `relG R` preserves clopen upper sets. -/
  relG_isClopen_upper (U : ClopenUpperSet X) :
    IsClopen (relG R (U : Set X)) ∧ IsUpperSet (relG R (U : Set X))
  /-- `relH R` preserves clopen upper sets. -/
  relH_isClopen_upper (U : ClopenUpperSet X) :
    IsClopen (relH R (U : Set X)) ∧ IsUpperSet (relH R (U : Set X))
  /-- `relF R` preserves clopen upper sets. -/
  relF_isClopen_upper (U : ClopenUpperSet X) :
    IsClopen (relF R (U : Set X)) ∧ IsUpperSet (relF R (U : Set X))
  /-- `relP R` preserves clopen upper sets. -/
  relP_isClopen_upper (U : ClopenUpperSet X) :
    IsClopen (relP R (U : Set X)) ∧ IsUpperSet (relP R (U : Set X))

namespace IsTenseHSpace

section Helpers

variable {X : Type*} [PartialOrder X] [TopologicalSpace X] [CompactSpace X] [EsakiaSpace X]

/-- In a tense H-space, every forward fiber `{y | R x y}` is compact. -/
theorem isCompact_rel (R : X → X → Prop) [IsTenseHSpace R] (x : X) :
    IsCompact {y : X | R x y} :=
  (isClosed_rel (R := R) x).isCompact

/-- In a tense H-space, every backward fiber `{y | R y x}` is compact. -/
theorem isCompact_invRel (R : X → X → Prop) [IsTenseHSpace R] (x : X) :
    IsCompact {y : X | R y x} :=
  (isClosed_invRel (R := R) x).isCompact

/-- Order-convexity of forward fibers in a tense H-space: if `R x z₁`, `R x z₂`, and
`z₁ ≤ y ≤ z₂`, then `R x y`. -/
theorem rel_convex (R : X → X → Prop) [IsTenseHSpace R] {x z₁ y z₂ : X}
    (hz₁ : R x z₁) (hz₂ : R x z₂) (hle₁ : z₁ ≤ y) (hle₂ : y ≤ z₂) : R x y := by
  have hmem : y ∈
      (lowerClosure {z : X | R x z} : Set X) ∩ (upperClosure {z : X | R x z} : Set X) :=
    ⟨mem_lowerClosure.mpr ⟨z₂, hz₂, hle₂⟩, mem_upperClosure.mpr ⟨z₁, hz₁, hle₁⟩⟩
  rw [← rel_eq_convex (R := R) x] at hmem
  exact hmem

end Helpers

section Witness

/-- A nontrivial binary relation on `Fin 2` (omitting `(0, 0)`) that forms a tense H-space. -/
def finTwoRel (x y : Fin 2) : Prop := x = 1 ∨ y = 1

/-- Decidability of `finTwoRel`. -/
instance instDecidableFinTwoRel (x y : Fin 2) : Decidable (finTwoRel x y) :=
  inferInstanceAs (Decidable (x = 1 ∨ y = 1))

private lemma finTwoRel_relG_upper (U : ClopenUpperSet (Fin 2)) :
    IsUpperSet (relG finTwoRel (U : Set (Fin 2))) := by
  intro x₁ x₂ hle hx₁
  obtain ⟨y, hy, hyU⟩ := mem_relG_iff.mp hx₁
  refine mem_relG_iff.mpr ⟨y, ?_, hyU⟩
  fin_cases x₁ <;> fin_cases x₂ <;> fin_cases y <;> simp_all [finTwoRel]

private lemma finTwoRel_relH_upper (U : ClopenUpperSet (Fin 2)) :
    IsUpperSet (relH finTwoRel (U : Set (Fin 2))) := by
  intro x₁ x₂ hle hx₁
  obtain ⟨y, hy, hyU⟩ := mem_relH_iff.mp hx₁
  refine mem_relH_iff.mpr ⟨y, ?_, hyU⟩
  fin_cases x₁ <;> fin_cases x₂ <;> fin_cases y <;> simp_all [finTwoRel]

private lemma finTwoRel_relF_upper (U : ClopenUpperSet (Fin 2)) :
    IsUpperSet (relF finTwoRel (U : Set (Fin 2))) := by
  intro x₁ x₂ hle hx₁
  rw [mem_relF_iff] at hx₁ ⊢
  intro y hy hyU
  have h1 : (1 : Fin 2) ∈ U := U.upper (Fin.le_last y) hyU
  fin_cases x₁ <;> fin_cases x₂ <;> fin_cases y <;> simp_all [finTwoRel]

private lemma finTwoRel_relP_upper (U : ClopenUpperSet (Fin 2)) :
    IsUpperSet (relP finTwoRel (U : Set (Fin 2))) := by
  intro x₁ x₂ hle hx₁
  rw [mem_relP_iff] at hx₁ ⊢
  intro y hy hyU
  have h1 : (1 : Fin 2) ∈ U := U.upper (Fin.le_last y) hyU
  fin_cases x₁ <;> fin_cases x₂ <;> fin_cases y <;> simp_all [finTwoRel]

/-- Discrete `Fin 2` with `finTwoRel` is a tense H-space. -/
theorem finTwoRel_isTenseHSpace : IsTenseHSpace finTwoRel where
  isClosed_rel _ := isClosed_discrete _
  isClosed_invRel _ := isClosed_discrete _
  rel_eq_convex x := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, SetLike.mem_coe, mem_lowerClosure,
      mem_upperClosure]
    refine ⟨fun h ↦ ⟨⟨y, h, le_rfl⟩, ⟨y, h, le_rfl⟩⟩, fun ⟨⟨z₂, hz₂, hyz₂⟩, ⟨z₁, hz₁, hz₁y⟩⟩ ↦ ?_⟩
    fin_cases x <;> fin_cases y <;> fin_cases z₁ <;> fin_cases z₂ <;> simp_all [finTwoRel]
  relG_isClopen_upper U := ⟨isClopen_discrete _, finTwoRel_relG_upper U⟩
  relH_isClopen_upper U := ⟨isClopen_discrete _, finTwoRel_relH_upper U⟩
  relF_isClopen_upper U := ⟨isClopen_discrete _, finTwoRel_relF_upper U⟩
  relP_isClopen_upper U := ⟨isClopen_discrete _, finTwoRel_relP_upper U⟩

/-- Non-vacuity witness: there exists a nontrivial compact finite Esakia space carrying a relation
`R` satisfying `IsTenseHSpace R` with both a related pair and an unrelated pair. -/
theorem exists_nontrivial_finite_tenseHSpace :
    ∃ (X : Type) (_ : PartialOrder X) (_ : TopologicalSpace X) (_ : CompactSpace X)
      (_ : EsakiaSpace X) (_ : Nontrivial X) (R : X → X → Prop),
      IsTenseHSpace R ∧ (∃ x y : X, R x y) ∧ (∃ x y : X, ¬ R x y) :=
  ⟨Fin 2, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    finTwoRel, finTwoRel_isTenseHSpace, ⟨0, 1, Or.inr rfl⟩, ⟨0, 0, by decide⟩⟩

end Witness

end IsTenseHSpace

/-! ### Tense H-functions / morphisms (`25_10_19.tex:625-633`) -/

/-- A tense H-function (morphism of tense H-spaces) from `(X₁, R₁)` to `(X₂, R₂)` is an Esakia
morphism preserving the relation `R` and satisfying the four back-and-forth order-lifting
conditions. -/
structure TenseHHom {X₁ X₂ : Type*} [Preorder X₁] [TopologicalSpace X₁]
    [Preorder X₂] [TopologicalSpace X₂] (R₁ : X₁ → X₁ → Prop) (R₂ : X₂ → X₂ → Prop)
    extends EsakiaHom X₁ X₂ where
  /-- Forward preservation of `R`. -/
  map_rel' ⦃x y : X₁⦄ : R₁ x y → R₂ (toFun x) (toFun y)
  /-- Future lower-lifting condition. -/
  exists_rel_le' ⦃x : X₁⦄ ⦃y : X₂⦄ : R₂ (toFun x) y → ∃ z : X₁, R₁ x z ∧ toFun z ≤ y
  /-- Past lower-lifting condition. -/
  exists_invRel_le' ⦃x : X₁⦄ ⦃y : X₂⦄ : R₂ y (toFun x) → ∃ z : X₁, R₁ z x ∧ toFun z ≤ y
  /-- Future upper-lifting condition. -/
  exists_rel_ge' ⦃x : X₁⦄ ⦃y : X₂⦄ : R₂ (toFun x) y → ∃ z : X₁, R₁ x z ∧ y ≤ toFun z
  /-- Past upper-lifting condition. -/
  exists_invRel_ge' ⦃x : X₁⦄ ⦃y : X₂⦄ : R₂ y (toFun x) → ∃ z : X₁, R₁ z x ∧ y ≤ toFun z

namespace TenseHHom

section Basic

variable {X₁ X₂ X₃ X₄ : Type*} [Preorder X₁] [TopologicalSpace X₁]
  [Preorder X₂] [TopologicalSpace X₂] [Preorder X₃] [TopologicalSpace X₃]
  [Preorder X₄] [TopologicalSpace X₄]
  {R₁ : X₁ → X₁ → Prop} {R₂ : X₂ → X₂ → Prop} {R₃ : X₃ → X₃ → Prop} {R₄ : X₄ → X₄ → Prop}

/-- Function-like coercion for `TenseHHom`. -/
instance instFunLike : FunLike (TenseHHom R₁ R₂) X₁ X₂ where
  coe k := k.toFun
  coe_injective k₁ k₂ h := by
    cases k₁; cases k₂; congr; exact DFunLike.coe_injective h

/-- `EsakiaHomClass` instance for `TenseHHom`. -/
instance instEsakiaHomClass : EsakiaHomClass (TenseHHom R₁ R₂) X₁ X₂ where
  map_monotone k := k.toEsakiaHom.monotone'
  map_continuous k := k.toEsakiaHom.continuous_toFun
  exists_map_eq_of_map_le k := k.toEsakiaHom.exists_map_eq_of_map_le'

/-- Two tense H-functions are equal iff they agree pointwise. -/
@[ext] theorem ext {k₁ k₂ : TenseHHom R₁ R₂} (h : ∀ x, k₁ x = k₂ x) : k₁ = k₂ :=
  DFunLike.ext k₁ k₂ h

@[simp, grind =] lemma coe_toEsakiaHom (k : TenseHHom R₁ R₂) : ⇑k.toEsakiaHom = k := by rfl

/-- Forward preservation of `R` by a `TenseHHom`. -/
lemma map_rel (k : TenseHHom R₁ R₂) ⦃x y : X₁⦄ (h : R₁ x y) : R₂ (k x) (k y) :=
  k.map_rel' h

/-- Future lower-lifting property of a `TenseHHom`. -/
lemma exists_rel_le (k : TenseHHom R₁ R₂) ⦃x : X₁⦄ ⦃y : X₂⦄ (h : R₂ (k x) y) :
    ∃ z : X₁, R₁ x z ∧ k z ≤ y :=
  k.exists_rel_le' h

/-- Past lower-lifting property of a `TenseHHom`. -/
lemma exists_invRel_le (k : TenseHHom R₁ R₂) ⦃x : X₁⦄ ⦃y : X₂⦄ (h : R₂ y (k x)) :
    ∃ z : X₁, R₁ z x ∧ k z ≤ y :=
  k.exists_invRel_le' h

/-- Future upper-lifting property of a `TenseHHom`. -/
lemma exists_rel_ge (k : TenseHHom R₁ R₂) ⦃x : X₁⦄ ⦃y : X₂⦄ (h : R₂ (k x) y) :
    ∃ z : X₁, R₁ x z ∧ y ≤ k z :=
  k.exists_rel_ge' h

/-- Past upper-lifting property of a `TenseHHom`. -/
lemma exists_invRel_ge (k : TenseHHom R₁ R₂) ⦃x : X₁⦄ ⦃y : X₂⦄ (h : R₂ y (k x)) :
    ∃ z : X₁, R₁ z x ∧ y ≤ k z :=
  k.exists_invRel_ge' h

variable (R₁) in
/-- Identity tense H-function on `(X₁, R₁)`. -/
@[expose] def id : TenseHHom R₁ R₁ where
  toEsakiaHom := EsakiaHom.id X₁
  map_rel' _ _ h := h
  exists_rel_le' _ y h := ⟨y, h, le_rfl⟩
  exists_invRel_le' _ y h := ⟨y, h, le_rfl⟩
  exists_rel_ge' _ y h := ⟨y, h, le_rfl⟩
  exists_invRel_ge' _ y h := ⟨y, h, le_rfl⟩

/-- `Inhabited` instance for `TenseHHom R₁ R₁`. -/
instance instInhabited : Inhabited (TenseHHom R₁ R₁) := ⟨id R₁⟩

@[simp, grind =] lemma coe_id : ⇑(id R₁) = _root_.id := rfl
@[simp, grind =] lemma id_apply (x : X₁) : id R₁ x = x := rfl
@[simp, grind =] lemma toEsakiaHom_id : (id R₁).toEsakiaHom = EsakiaHom.id X₁ := rfl

/-- Composition of tense H-functions. -/
@[expose] def comp (g : TenseHHom R₂ R₃) (f : TenseHHom R₁ R₂) : TenseHHom R₁ R₃ where
  toEsakiaHom := g.toEsakiaHom.comp f.toEsakiaHom
  map_rel' x y h := g.map_rel (f.map_rel h)
  exists_rel_le' x y h := by
    obtain ⟨w, hw, hgw⟩ := g.exists_rel_le h
    obtain ⟨z, hz, hfz⟩ := f.exists_rel_le hw
    exact ⟨z, hz, (OrderHomClass.mono g hfz).trans hgw⟩
  exists_invRel_le' x y h := by
    obtain ⟨w, hw, hgw⟩ := g.exists_invRel_le h
    obtain ⟨z, hz, hfz⟩ := f.exists_invRel_le hw
    exact ⟨z, hz, (OrderHomClass.mono g hfz).trans hgw⟩
  exists_rel_ge' x y h := by
    obtain ⟨w, hw, hgw⟩ := g.exists_rel_ge h
    obtain ⟨z, hz, hfz⟩ := f.exists_rel_ge hw
    exact ⟨z, hz, hgw.trans (OrderHomClass.mono g hfz)⟩
  exists_invRel_ge' x y h := by
    obtain ⟨w, hw, hgw⟩ := g.exists_invRel_ge h
    obtain ⟨z, hz, hfz⟩ := f.exists_invRel_ge hw
    exact ⟨z, hz, hgw.trans (OrderHomClass.mono g hfz)⟩

@[simp, grind =] lemma coe_comp (g : TenseHHom R₂ R₃) (f : TenseHHom R₁ R₂) :
    ⇑(g.comp f) = g ∘ f := rfl
@[simp, grind =] lemma comp_apply (g : TenseHHom R₂ R₃) (f : TenseHHom R₁ R₂) (x : X₁) :
    g.comp f x = g (f x) := rfl
@[simp, grind =] lemma toEsakiaHom_comp (g : TenseHHom R₂ R₃) (f : TenseHHom R₁ R₂) :
    (g.comp f).toEsakiaHom = g.toEsakiaHom.comp f.toEsakiaHom := rfl
@[simp] lemma comp_assoc (h : TenseHHom R₃ R₄) (g : TenseHHom R₂ R₃) (f : TenseHHom R₁ R₂) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl
@[simp] lemma comp_id (f : TenseHHom R₁ R₂) : f.comp (id R₁) = f := ext fun _ ↦ rfl
@[simp] lemma id_comp (f : TenseHHom R₁ R₂) : (id R₂).comp f = f := ext fun _ ↦ rfl

end Basic

end TenseHHom

/-! ### Tense H-isomorphisms and concrete category `TenseHCat` -/

/-- Bundled isomorphism of tense H-spaces: an Esakia isomorphism that preserves and reflects the
binary relation `R`. -/
structure TenseHIso {X₁ X₂ : Type*} [Preorder X₁] [TopologicalSpace X₁]
    [Preorder X₂] [TopologicalSpace X₂] (R₁ : X₁ → X₁ → Prop) (R₂ : X₂ → X₂ → Prop)
    extends EsakiaIso X₁ X₂ where
  /-- Preservation and reflection of `R`. -/
  rel_iff' ⦃x y : X₁⦄ : R₁ x y ↔ R₂ (toFun x) (toFun y)

namespace TenseHIso

section Basic

variable {X₁ X₂ X₃ : Type*} [Preorder X₁] [TopologicalSpace X₁]
  [Preorder X₂] [TopologicalSpace X₂] [Preorder X₃] [TopologicalSpace X₃]
  {R₁ : X₁ → X₁ → Prop} {R₂ : X₂ → X₂ → Prop} {R₃ : X₃ → X₃ → Prop}

/-- `EquivLike` instance for `TenseHIso`. -/
instance instEquivLike : EquivLike (TenseHIso R₁ R₂) X₁ X₂ where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by
    cases e₁; cases e₂; congr; exact DFunLike.coe_injective h₁

/-- `OrderIsoClass` instance for `TenseHIso`. -/
instance instOrderIsoClass : OrderIsoClass (TenseHIso R₁ R₂) X₁ X₂ where
  map_le_map_iff e _ _ := e.toEsakiaIso.map_rel_iff'

/-- `EsakiaHomClass` instance for `TenseHIso`. -/
instance instEsakiaHomClass : EsakiaHomClass (TenseHIso R₁ R₂) X₁ X₂ where
  map_monotone e _ _ h := e.toEsakiaIso.map_rel_iff'.mpr h
  map_continuous e := e.continuous_toFun
  exists_map_eq_of_map_le e := exists_map_eq_of_map_le e.toEsakiaIso.toOrderIso

/-- Two tense H-isomorphisms are equal iff they agree pointwise. -/
@[ext] theorem ext {e₁ e₂ : TenseHIso R₁ R₂} (h : ∀ x, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

@[simp, grind =] lemma toEsakiaIso_apply (e : TenseHIso R₁ R₂) (x : X₁) :
    e.toEsakiaIso x = e x := rfl

lemma map_rel_iff (e : TenseHIso R₁ R₂) {x y : X₁} :
    R₂ (e x) (e y) ↔ R₁ x y := (e.rel_iff' (x := x) (y := y)).symm

/-- Underlying `TenseHHom` of a `TenseHIso`. -/
@[expose] def toTenseHHom (e : TenseHIso R₁ R₂) : TenseHHom R₁ R₂ where
  toEsakiaHom := e.toEsakiaIso.toEsakiaHom
  map_rel' x y h := e.rel_iff'.mp h
  exists_rel_le' x y h := by
    change R₂ (e x) y at h
    have hr : e.toFun (e.symm y) = y := e.right_inv y
    exact ⟨e.symm y, e.rel_iff'.mpr (by rw [hr]; exact h), le_of_eq hr⟩
  exists_invRel_le' x y h := by
    change R₂ y (e x) at h
    have hr : e.toFun (e.symm y) = y := e.right_inv y
    exact ⟨e.symm y, e.rel_iff'.mpr (by rw [hr]; exact h), le_of_eq hr⟩
  exists_rel_ge' x y h := by
    change R₂ (e x) y at h
    have hr : e.toFun (e.symm y) = y := e.right_inv y
    exact ⟨e.symm y, e.rel_iff'.mpr (by rw [hr]; exact h), ge_of_eq hr⟩
  exists_invRel_ge' x y h := by
    change R₂ y (e x) at h
    have hr : e.toFun (e.symm y) = y := e.right_inv y
    exact ⟨e.symm y, e.rel_iff'.mpr (by rw [hr]; exact h), ge_of_eq hr⟩

@[simp, grind =] lemma toTenseHHom_apply (e : TenseHIso R₁ R₂) (x : X₁) :
    e.toTenseHHom x = e x := rfl

variable (R₁) in
/-- Identity tense H-isomorphism on `(X₁, R₁)`. -/
@[expose] def refl : TenseHIso R₁ R₁ where
  toEsakiaIso := EsakiaIso.refl X₁
  rel_iff' _ _ := Iff.rfl

@[simp, grind =] lemma refl_apply (x : X₁) : refl R₁ x = x := rfl
@[simp, grind =] lemma toTenseHHom_refl : (refl R₁).toTenseHHom = TenseHHom.id R₁ := rfl

/-- Inverse tense H-isomorphism. -/
@[expose] def symm (e : TenseHIso R₁ R₂) : TenseHIso R₂ R₁ where
  toEsakiaIso := e.toEsakiaIso.symm
  rel_iff' {y₁ y₂} := by
    have h1 : ∀ y : X₂, e.toFun (e.toEsakiaIso.symm y) = y := e.right_inv
    change R₂ y₁ y₂ ↔ R₁ (e.toEsakiaIso.symm y₁) (e.toEsakiaIso.symm y₂)
    rw [e.rel_iff', h1, h1]

@[simp, grind =] lemma symm_apply_apply (e : TenseHIso R₁ R₂) (x : X₁) :
    e.symm (e x) = x := e.left_inv x
@[simp, grind =] lemma apply_symm_apply (e : TenseHIso R₁ R₂) (y : X₂) :
    e (e.symm y) = y := e.right_inv y
@[simp, grind =] lemma symm_comp_toTenseHHom (e : TenseHIso R₁ R₂) :
    e.symm.toTenseHHom.comp e.toTenseHHom = TenseHHom.id R₁ :=
  TenseHHom.ext fun x ↦ e.symm_apply_apply x
@[simp, grind =] lemma toTenseHHom_comp_symm (e : TenseHIso R₁ R₂) :
    e.toTenseHHom.comp e.symm.toTenseHHom = TenseHHom.id R₂ :=
  TenseHHom.ext fun y ↦ e.apply_symm_apply y

/-- Composition of tense H-isomorphisms. -/
@[expose] def trans (e₁ : TenseHIso R₁ R₂) (e₂ : TenseHIso R₂ R₃) : TenseHIso R₁ R₃ where
  toEsakiaIso := e₁.toEsakiaIso.trans e₂.toEsakiaIso
  rel_iff' {x y} :=
    (e₁.rel_iff' (x := x) (y := y)).trans (e₂.rel_iff' (x := e₁.toFun x) (y := e₁.toFun y))

@[simp, grind =] lemma trans_apply (e₁ : TenseHIso R₁ R₂) (e₂ : TenseHIso R₂ R₃) (x : X₁) :
    (e₁.trans e₂) x = e₂ (e₁ x) := rfl

end Basic

end TenseHIso

/-- Bundled concrete category `TenseHCat` ($\mathbf{tHS}$) of tense H-spaces and tense
H-functions. -/
structure TenseHCat : Type (u + 1) where
  /-- Underlying carrier type. -/
  carrier : Type u
  [partialOrder : PartialOrder carrier]
  [topSpace : TopologicalSpace carrier]
  [compactSpace : CompactSpace carrier]
  [esakiaSpace : EsakiaSpace carrier]
  /-- Binary relation on `carrier`. -/
  rel : carrier → carrier → Prop
  [isTenseHSpace : IsTenseHSpace rel]

namespace TenseHCat

/-- Coercion from an object of `TenseHCat` to its carrier type. -/
instance instCoeSort : CoeSort TenseHCat.{u} (Type u) := ⟨TenseHCat.carrier⟩
attribute [coe] TenseHCat.carrier

/-- `PartialOrder` instance on the carrier of an object in `TenseHCat`. -/
instance instPartialOrder (X : TenseHCat.{u}) : PartialOrder X := X.partialOrder

/-- `TopologicalSpace` instance on the carrier of an object in `TenseHCat`. -/
instance instTopologicalSpace (X : TenseHCat.{u}) : TopologicalSpace X := X.topSpace

/-- `CompactSpace` instance on the carrier of an object in `TenseHCat`. -/
instance instCompactSpace (X : TenseHCat.{u}) : CompactSpace X := X.compactSpace

/-- `EsakiaSpace` instance on the carrier of an object in `TenseHCat`. -/
instance instEsakiaSpace (X : TenseHCat.{u}) : EsakiaSpace X := X.esakiaSpace

/-- `IsTenseHSpace` instance on the relation of an object in `TenseHCat`. -/
instance instIsTenseHSpace (X : TenseHCat.{u}) : IsTenseHSpace X.rel := X.isTenseHSpace

/-- Package a tense H-space `(X, R)` as an object of `TenseHCat.{u}`. -/
abbrev of (X : Type u) [PartialOrder X] [TopologicalSpace X] [CompactSpace X] [EsakiaSpace X]
    (R : X → X → Prop) [IsTenseHSpace R] : TenseHCat.{u} := ⟨X, R⟩

lemma coe_of (X : Type u) [PartialOrder X] [TopologicalSpace X] [CompactSpace X] [EsakiaSpace X]
    (R : X → X → Prop) [IsTenseHSpace R] : (of X R : Type u) = X := rfl

/-- Bundled morphisms in `TenseHCat.{u}`. -/
@[ext] structure Hom (X Y : TenseHCat.{u}) : Type u where
  /-- Underlying `TenseHHom`. -/
  hom' : TenseHHom X.rel Y.rel

/-- `Category` instance on `TenseHCat.{u}`. -/
instance instCategory : Category TenseHCat.{u} where
  Hom X Y := Hom X Y
  id X := ⟨TenseHHom.id X.rel⟩
  comp f g := ⟨g.hom'.comp f.hom'⟩

/-- `ConcreteCategory` instance on `TenseHCat.{u}`. -/
instance instConcreteCategory :
    ConcreteCategory TenseHCat.{u} (fun X Y ↦ TenseHHom X.rel Y.rel) where
  hom := Hom.hom'
  ofHom := Hom.mk

/-- Extract the underlying `TenseHHom` from a morphism in `TenseHCat.{u}`. -/
abbrev Hom.hom {X Y : TenseHCat.{u}} (f : Hom X Y) : TenseHHom X.rel Y.rel :=
  ConcreteCategory.hom (C := TenseHCat.{u}) f

/-- Bundle a `TenseHHom` as a morphism in `TenseHCat.{u}`. -/
abbrev ofHom {X Y : Type u} [PartialOrder X] [TopologicalSpace X] [CompactSpace X] [EsakiaSpace X]
    [PartialOrder Y] [TopologicalSpace Y] [CompactSpace Y] [EsakiaSpace Y]
    {R₁ : X → X → Prop} {R₂ : Y → Y → Prop} [IsTenseHSpace R₁] [IsTenseHSpace R₂]
    (f : TenseHHom R₁ R₂) : of X R₁ ⟶ of Y R₂ :=
  ConcreteCategory.ofHom (C := TenseHCat.{u}) f

lemma hom_ofHom {X Y : Type u} [PartialOrder X] [TopologicalSpace X] [CompactSpace X]
    [EsakiaSpace X] [PartialOrder Y] [TopologicalSpace Y] [CompactSpace Y] [EsakiaSpace Y]
    {R₁ : X → X → Prop} {R₂ : Y → Y → Prop} [IsTenseHSpace R₁] [IsTenseHSpace R₂]
    (f : TenseHHom R₁ R₂) : (ofHom f).hom = f := rfl

lemma ofHom_apply {X Y : Type u} [PartialOrder X] [TopologicalSpace X] [CompactSpace X]
    [EsakiaSpace X] [PartialOrder Y] [TopologicalSpace Y] [CompactSpace Y] [EsakiaSpace Y]
    {R₁ : X → X → Prop} {R₂ : Y → Y → Prop} [IsTenseHSpace R₁] [IsTenseHSpace R₂]
    (f : TenseHHom R₁ R₂) (x : X) : (ofHom f) x = f x := rfl

/-- Two morphisms in `TenseHCat.{u}` are equal iff they agree pointwise. -/
@[ext] lemma ext {X Y : TenseHCat.{u}} {f g : X ⟶ Y} (h : ∀ x : X, f x = g x) : f = g :=
  ConcreteCategory.hom_ext _ _ h

lemma hom_ext {X Y : TenseHCat.{u}} {f g : X ⟶ Y} (h : f.hom = g.hom) : f = g := Hom.ext h
lemma hom_id {X : TenseHCat.{u}} : (𝟙 X : X ⟶ X).hom = TenseHHom.id X.rel := rfl
lemma hom_comp {X Y Z : TenseHCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).hom = g.hom.comp f.hom := rfl
lemma ofHom_id {X : Type u} [PartialOrder X] [TopologicalSpace X] [CompactSpace X]
    [EsakiaSpace X] (R : X → X → Prop) [IsTenseHSpace R] :
    ofHom (TenseHHom.id R) = 𝟙 (of X R) := rfl
lemma ofHom_comp {X Y Z : Type u} [PartialOrder X] [TopologicalSpace X] [CompactSpace X]
    [EsakiaSpace X] [PartialOrder Y] [TopologicalSpace Y] [CompactSpace Y] [EsakiaSpace Y]
    [PartialOrder Z] [TopologicalSpace Z] [CompactSpace Z] [EsakiaSpace Z]
    {R₁ : X → X → Prop} {R₂ : Y → Y → Prop} {R₃ : Z → Z → Prop}
    [IsTenseHSpace R₁] [IsTenseHSpace R₂] [IsTenseHSpace R₃]
    (f : TenseHHom R₁ R₂) (g : TenseHHom R₂ R₃) :
    ofHom (g.comp f) = ofHom f ≫ ofHom g := rfl
lemma ofHom_hom {X Y : TenseHCat.{u}} (f : X ⟶ Y) : ofHom (Hom.hom f) = f := rfl

/-- Underlying `EsakiaCat` object forgetting the binary relation. -/
@[expose] def toEsakiaCat (X : TenseHCat.{u}) : EsakiaCat.{u} := EsakiaCat.of X

/-- Construct an isomorphism in `TenseHCat.{u}` from a `TenseHIso`. -/
@[expose] def Iso.mk {X Y : TenseHCat.{u}} (e : TenseHIso X.rel Y.rel) : X ≅ Y where
  hom := ofHom e.toTenseHHom
  inv := ofHom e.symm.toTenseHHom
  hom_inv_id := hom_ext e.symm_comp_toTenseHHom
  inv_hom_id := hom_ext e.toTenseHHom_comp_symm

@[simp] lemma Iso.mk_hom {X Y : TenseHCat.{u}} (e : TenseHIso X.rel Y.rel) :
    (Iso.mk e).hom = ofHom e.toTenseHHom := rfl
@[simp] lemma Iso.mk_inv {X Y : TenseHCat.{u}} (e : TenseHIso X.rel Y.rel) :
    (Iso.mk e).inv = ofHom e.symm.toTenseHHom := rfl

/-- Extract a `TenseHIso` from an isomorphism in `TenseHCat.{u}`. -/
def Iso.toTenseHIso {X Y : TenseHCat.{u}} (e : X ≅ Y) : TenseHIso X.rel Y.rel where
  toFun := e.hom
  invFun := e.inv
  left_inv x := by
    have h : (e.hom ≫ e.inv) x = x := by simp
    exact h
  right_inv y := by
    have h : (e.inv ≫ e.hom) y = y := by simp
    exact h
  map_rel_iff' {x₁ x₂} :=
    ⟨fun h ↦ by
      have h1 : e.inv (e.hom x₁) ≤ e.inv (e.hom x₂) := OrderHomClass.mono e.inv.hom h
      have hl₁ : e.inv (e.hom x₁) = x₁ := by
        have h' : (e.hom ≫ e.inv) x₁ = x₁ := by simp
        exact h'
      have hl₂ : e.inv (e.hom x₂) = x₂ := by
        have h' : (e.hom ≫ e.inv) x₂ = x₂ := by simp
        exact h'
      rwa [hl₁, hl₂] at h1,
     fun h ↦ OrderHomClass.mono e.hom.hom h⟩
  continuous_toFun := e.hom.hom.continuous_toFun
  continuous_invFun := e.inv.hom.continuous_toFun
  rel_iff' {x₁ x₂} :=
    ⟨fun h ↦ e.hom.hom.map_rel h,
     fun h ↦ by
       have h1 : X.rel (e.inv (e.hom x₁)) (e.inv (e.hom x₂)) := e.inv.hom.map_rel h
       have hl₁ : e.inv (e.hom x₁) = x₁ := by
         have h' : (e.hom ≫ e.inv) x₁ = x₁ := by simp
         exact h'
       have hl₂ : e.inv (e.hom x₂) = x₂ := by
         have h' : (e.hom ≫ e.inv) x₂ = x₂ := by simp
         exact h'
       rwa [hl₁, hl₂] at h1⟩

@[simp, grind =] lemma Iso.toTenseHIso_apply {X Y : TenseHCat.{u}} (e : X ≅ Y) (x : X) :
    Iso.toTenseHIso e x = e.hom x := by
  unfold Iso.toTenseHIso; rfl

end TenseHCat

/-! ### Separation outside `R` (`\label{lt}`) -/

section Separation

variable {X : Type*} [PartialOrder X] [TopologicalSpace X] [CompactSpace X] [EsakiaSpace X]

/-- In a tense H-space `(X, R)`, if `¬ R x y`, then either some clopen upper set `U` contains `y`
while `x ∈ relF R U`, or some clopen upper set `V` omits `y` while `x ∉ relG R V`. -/
theorem exists_clopenUpperSet_sep_of_not_rel (R : X → X → Prop) [IsTenseHSpace R] {x y : X}
    (hxy : ¬ R x y) :
    (∃ U : ClopenUpperSet X, x ∈ relF R (U : Set X) ∧ y ∈ U) ∨
      (∃ V : ClopenUpperSet X, y ∉ V ∧ x ∉ relG R (V : Set X)) := by
  have hnot_inter :
      y ∉ (lowerClosure {z : X | R x z} : Set X) ∩ (upperClosure {z : X | R x z} : Set X) := by
    rw [← IsTenseHSpace.rel_eq_convex (R := R) x]
    exact hxy
  rw [Set.mem_inter_iff, not_and_or] at hnot_inter
  rcases hnot_inter with hnot_low | hnot_up
  · left
    have hpt : ∀ z : {z : X // R x z}, ∃ U : ClopenUpperSet X, y ∈ U ∧ z.1 ∉ U := fun z ↦ by
      have hnot_le : ¬ y ≤ z.1 := fun hle ↦ hnot_low (mem_lowerClosure.mpr ⟨z.1, z.2, hle⟩)
      obtain ⟨s, hscl, hsup, hy, hz⟩ := exists_isClopen_upper_of_not_le hnot_le
      exact ⟨ClopenUpperSet.ofIsClopen s hscl hsup, hy, hz⟩
    choose U hyU hzU using hpt
    obtain ⟨t, ht⟩ := (IsTenseHSpace.isCompact_rel R x).elim_finite_subcover
      (fun z : {z : X // R x z} ↦ (U z : Set X)ᶜ)
      (fun z ↦ (U z).isClopen.compl.isOpen)
      (fun w hw ↦ Set.mem_iUnion.mpr ⟨⟨w, hw⟩, hzU ⟨w, hw⟩⟩)
    classical
    refine ⟨t.inf U, mem_relF_iff.mpr fun w hw hmem ↦ ?_,
      ClopenUpperSet.mem_finsetInf_iff.mpr fun z _ ↦ hyU z⟩
    obtain ⟨z, hzt, hwz⟩ := Set.mem_iUnion₂.mp (ht hw)
    exact hwz (ClopenUpperSet.mem_finsetInf_iff.mp hmem z hzt)
  · right
    have hpt : ∀ z : {z : X // R x z}, ∃ V : ClopenUpperSet X, z.1 ∈ V ∧ y ∉ V := fun z ↦ by
      have hnot_le : ¬ z.1 ≤ y := fun hle ↦ hnot_up (mem_upperClosure.mpr ⟨z.1, z.2, hle⟩)
      obtain ⟨s, hscl, hsup, hz, hy⟩ := exists_isClopen_upper_of_not_le hnot_le
      exact ⟨ClopenUpperSet.ofIsClopen s hscl hsup, hz, hy⟩
    choose V hzV hyV using hpt
    obtain ⟨t, ht⟩ := (IsTenseHSpace.isCompact_rel R x).elim_finite_subcover
      (fun z : {z : X // R x z} ↦ (V z : Set X))
      (fun z ↦ (V z).isClopen.isOpen)
      (fun w hw ↦ Set.mem_iUnion.mpr ⟨⟨w, hw⟩, hzV ⟨w, hw⟩⟩)
    classical
    refine ⟨t.sup V, fun hmem ↦ ?_, fun hxG ↦ ?_⟩
    · obtain ⟨z, -, hyz⟩ := ClopenUpperSet.mem_finsetSup_iff.mp hmem
      exact hyV z hyz
    · obtain ⟨w, hw, hwV⟩ := mem_relG_iff.mp hxG
      obtain ⟨z, hzt, hwz⟩ := Set.mem_iUnion₂.mp (ht hw)
      exact hwV (ClopenUpperSet.mem_finsetSup_iff.mpr ⟨z, hzt, hwz⟩)

end Separation

/-! ### Morphism characterization (`\label{l5}`, `\label{l6}`, `\label{p1}`) -/

namespace TenseHHom

section PreimageOperators

variable {X₁ X₂ : Type*} [Preorder X₁] [TopologicalSpace X₁]
  [Preorder X₂] [TopologicalSpace X₂] {R₁ : X₁ → X₁ → Prop} {R₂ : X₂ → X₂ → Prop}

/-- Property (M2): preimage along a `TenseHHom` commutes with `relG` on clopen upper sets. -/
theorem preimage_relG (k : TenseHHom R₁ R₂) (U : ClopenUpperSet X₂) :
    k ⁻¹' relG R₂ (U : Set X₂) = relG R₁ (k ⁻¹' (U : Set X₂)) := by
  ext x
  simp only [Set.mem_preimage, mem_relG_iff]
  refine ⟨fun ⟨y, hky, hyU⟩ ↦ ?_, fun ⟨z, hxz, hkzU⟩ ↦ ⟨k z, k.map_rel hxz, hkzU⟩⟩
  obtain ⟨z, hxz, hkzy⟩ := k.exists_rel_le hky
  exact ⟨z, hxz, fun hkzU ↦ hyU (U.upper hkzy hkzU)⟩

/-- Property (M3): preimage along a `TenseHHom` commutes with `relH` on clopen upper sets. -/
theorem preimage_relH (k : TenseHHom R₁ R₂) (U : ClopenUpperSet X₂) :
    k ⁻¹' relH R₂ (U : Set X₂) = relH R₁ (k ⁻¹' (U : Set X₂)) := by
  ext x
  simp only [Set.mem_preimage, mem_relH_iff]
  refine ⟨fun ⟨y, hyk, hyU⟩ ↦ ?_, fun ⟨z, hzx, hkzU⟩ ↦ ⟨k z, k.map_rel hzx, hkzU⟩⟩
  obtain ⟨z, hzx, hkzy⟩ := k.exists_invRel_le hyk
  exact ⟨z, hzx, fun hkzU ↦ hyU (U.upper hkzy hkzU)⟩

/-- Property (M4): preimage along a `TenseHHom` commutes with `relF` on clopen upper sets. -/
theorem preimage_relF (k : TenseHHom R₁ R₂) (U : ClopenUpperSet X₂) :
    k ⁻¹' relF R₂ (U : Set X₂) = relF R₁ (k ⁻¹' (U : Set X₂)) := by
  ext x
  simp only [Set.mem_preimage, mem_relF_iff]
  refine ⟨fun h z hxz ↦ h (k z) (k.map_rel hxz), fun h y hky hyU ↦ ?_⟩
  obtain ⟨z, hxz, hykz⟩ := k.exists_rel_ge hky
  exact h z hxz (U.upper hykz hyU)

/-- Property (M5): preimage along a `TenseHHom` commutes with `relP` on clopen upper sets. -/
theorem preimage_relP (k : TenseHHom R₁ R₂) (U : ClopenUpperSet X₂) :
    k ⁻¹' relP R₂ (U : Set X₂) = relP R₁ (k ⁻¹' (U : Set X₂)) := by
  ext x
  simp only [Set.mem_preimage, mem_relP_iff]
  refine ⟨fun h z hzx ↦ h (k z) (k.map_rel hzx), fun h y hyk hyU ↦ ?_⟩
  obtain ⟨z, hzx, hykz⟩ := k.exists_invRel_ge hyk
  exact h z hzx (U.upper hykz hyU)

end PreimageOperators

end TenseHHom

section ConditionM

variable {X₁ X₂ : Type*} [PartialOrder X₁] [TopologicalSpace X₁] [CompactSpace X₁]
  [EsakiaSpace X₁] [PartialOrder X₂] [TopologicalSpace X₂] [EsakiaSpace X₂]

/-- Construct a `TenseHHom` from an `EsakiaHom` satisfying conditions (M1)–(M5). -/
def tenseHHomOfConditionM (R₁ : X₁ → X₁ → Prop) (R₂ : X₂ → X₂ → Prop)
    [IsTenseHSpace R₁] (k : EsakiaHom X₁ X₂)
    (hM1 : ∀ ⦃x y : X₁⦄, R₁ x y → R₂ (k x) (k y))
    (hM2 : ∀ U : ClopenUpperSet X₂, k ⁻¹' relG R₂ (U : Set X₂) = relG R₁ (k ⁻¹' (U : Set X₂)))
    (hM3 : ∀ U : ClopenUpperSet X₂, k ⁻¹' relH R₂ (U : Set X₂) = relH R₁ (k ⁻¹' (U : Set X₂)))
    (hM4 : ∀ U : ClopenUpperSet X₂, k ⁻¹' relF R₂ (U : Set X₂) = relF R₁ (k ⁻¹' (U : Set X₂)))
    (hM5 : ∀ U : ClopenUpperSet X₂, k ⁻¹' relP R₂ (U : Set X₂) = relP R₁ (k ⁻¹' (U : Set X₂))) :
    TenseHHom R₁ R₂ where
  toEsakiaHom := k
  map_rel' := hM1
  exists_rel_le' {x y} hky := by
    by_contra hno; push Not at hno
    have hpt : ∀ z : {z : X₁ // R₁ x z}, ∃ U : ClopenUpperSet X₂, k z.1 ∈ U ∧ y ∉ U := fun z ↦ by
      obtain ⟨s, hscl, hsup, hkz, hy⟩ := exists_isClopen_upper_of_not_le (hno z.1 z.2)
      exact ⟨ClopenUpperSet.ofIsClopen s hscl hsup, hkz, hy⟩
    choose U hkzU hyU using hpt
    obtain ⟨t, ht⟩ := (IsTenseHSpace.isCompact_rel R₁ x).elim_finite_subcover
      (fun z : {z : X₁ // R₁ x z} ↦ k ⁻¹' (U z : Set X₂))
      (fun z ↦ (U z).isClopen.isOpen.preimage k.continuous_toFun)
      (fun w hw ↦ Set.mem_iUnion.mpr ⟨⟨w, hw⟩, hkzU ⟨w, hw⟩⟩)
    classical
    let U₀ : ClopenUpperSet X₂ := t.sup U
    have hyU₀ : y ∉ U₀ := fun hmem ↦ by
      obtain ⟨z, -, hyz⟩ := ClopenUpperSet.mem_finsetSup_iff.mp hmem; exact hyU z hyz
    have hx_not : x ∉ relG R₁ (k ⁻¹' (U₀ : Set X₂)) := by
      intro hxG
      obtain ⟨w, hw, hwU₀⟩ := mem_relG_iff.mp hxG
      obtain ⟨z, hzt, hwz⟩ := Set.mem_iUnion₂.mp (ht hw)
      exact hwU₀ (ClopenUpperSet.mem_finsetSup_iff.mpr ⟨z, hzt, hwz⟩)
    rw [← hM2 U₀] at hx_not
    exact hx_not (mem_relG_iff.mpr ⟨y, hky, hyU₀⟩)
  exists_invRel_le' {x y} hyk := by
    by_contra hno; push Not at hno
    have hpt : ∀ z : {z : X₁ // R₁ z x}, ∃ U : ClopenUpperSet X₂, k z.1 ∈ U ∧ y ∉ U := fun z ↦ by
      obtain ⟨s, hscl, hsup, hkz, hy⟩ := exists_isClopen_upper_of_not_le (hno z.1 z.2)
      exact ⟨ClopenUpperSet.ofIsClopen s hscl hsup, hkz, hy⟩
    choose U hkzU hyU using hpt
    obtain ⟨t, ht⟩ := (IsTenseHSpace.isCompact_invRel R₁ x).elim_finite_subcover
      (fun z : {z : X₁ // R₁ z x} ↦ k ⁻¹' (U z : Set X₂))
      (fun z ↦ (U z).isClopen.isOpen.preimage k.continuous_toFun)
      (fun w hw ↦ Set.mem_iUnion.mpr ⟨⟨w, hw⟩, hkzU ⟨w, hw⟩⟩)
    classical
    let U₀ : ClopenUpperSet X₂ := t.sup U
    have hyU₀ : y ∉ U₀ := fun hmem ↦ by
      obtain ⟨z, -, hyz⟩ := ClopenUpperSet.mem_finsetSup_iff.mp hmem; exact hyU z hyz
    have hx_not : x ∉ relH R₁ (k ⁻¹' (U₀ : Set X₂)) := by
      intro hxH
      obtain ⟨w, hw, hwU₀⟩ := mem_relH_iff.mp hxH
      obtain ⟨z, hzt, hwz⟩ := Set.mem_iUnion₂.mp (ht hw)
      exact hwU₀ (ClopenUpperSet.mem_finsetSup_iff.mpr ⟨z, hzt, hwz⟩)
    rw [← hM3 U₀] at hx_not
    exact hx_not (mem_relH_iff.mpr ⟨y, hyk, hyU₀⟩)
  exists_rel_ge' {x y} hky := by
    by_contra hno; push Not at hno
    have hpt : ∀ z : {z : X₁ // R₁ x z}, ∃ U : ClopenUpperSet X₂, y ∈ U ∧ k z.1 ∉ U := fun z ↦ by
      obtain ⟨s, hscl, hsup, hy, hkz⟩ := exists_isClopen_upper_of_not_le (hno z.1 z.2)
      exact ⟨ClopenUpperSet.ofIsClopen s hscl hsup, hy, hkz⟩
    choose U hyU hkzU using hpt
    obtain ⟨t, ht⟩ := (IsTenseHSpace.isCompact_rel R₁ x).elim_finite_subcover
      (fun z : {z : X₁ // R₁ x z} ↦ (k ⁻¹' (U z : Set X₂))ᶜ)
      (fun z ↦ ((U z).isClopen.preimage k.continuous_toFun).compl.isOpen)
      (fun w hw ↦ Set.mem_iUnion.mpr ⟨⟨w, hw⟩, hkzU ⟨w, hw⟩⟩)
    classical
    let U₀ : ClopenUpperSet X₂ := t.inf U
    have hyU₀ : y ∈ U₀ := ClopenUpperSet.mem_finsetInf_iff.mpr fun z _ ↦ hyU z
    have hx_mem : x ∈ relF R₁ (k ⁻¹' (U₀ : Set X₂)) := mem_relF_iff.mpr fun w hw hwU₀ ↦ by
      obtain ⟨z, hzt, hwz⟩ := Set.mem_iUnion₂.mp (ht hw)
      exact hwz (ClopenUpperSet.mem_finsetInf_iff.mp hwU₀ z hzt)
    rw [← hM4 U₀] at hx_mem
    exact mem_relF_iff.mp hx_mem y hky hyU₀
  exists_invRel_ge' {x y} hyk := by
    by_contra hno; push Not at hno
    have hpt : ∀ z : {z : X₁ // R₁ z x}, ∃ U : ClopenUpperSet X₂, y ∈ U ∧ k z.1 ∉ U := fun z ↦ by
      obtain ⟨s, hscl, hsup, hy, hkz⟩ := exists_isClopen_upper_of_not_le (hno z.1 z.2)
      exact ⟨ClopenUpperSet.ofIsClopen s hscl hsup, hy, hkz⟩
    choose U hyU hkzU using hpt
    obtain ⟨t, ht⟩ := (IsTenseHSpace.isCompact_invRel R₁ x).elim_finite_subcover
      (fun z : {z : X₁ // R₁ z x} ↦ (k ⁻¹' (U z : Set X₂))ᶜ)
      (fun z ↦ ((U z).isClopen.preimage k.continuous_toFun).compl.isOpen)
      (fun w hw ↦ Set.mem_iUnion.mpr ⟨⟨w, hw⟩, hkzU ⟨w, hw⟩⟩)
    classical
    let U₀ : ClopenUpperSet X₂ := t.inf U
    have hyU₀ : y ∈ U₀ := ClopenUpperSet.mem_finsetInf_iff.mpr fun z _ ↦ hyU z
    have hx_mem : x ∈ relP R₁ (k ⁻¹' (U₀ : Set X₂)) := mem_relP_iff.mpr fun w hw hwU₀ ↦ by
      obtain ⟨z, hzt, hwz⟩ := Set.mem_iUnion₂.mp (ht hw)
      exact hwz (ClopenUpperSet.mem_finsetInf_iff.mp hwU₀ z hzt)
    rw [← hM5 U₀] at hx_mem
    exact mem_relP_iff.mp hx_mem y hyk hyU₀

@[simp, grind =] lemma tenseHHomOfConditionM_apply (R₁ : X₁ → X₁ → Prop) (R₂ : X₂ → X₂ → Prop)
    [IsTenseHSpace R₁] (k : EsakiaHom X₁ X₂)
    (hM1 : ∀ ⦃x y : X₁⦄, R₁ x y → R₂ (k x) (k y))
    (hM2 : ∀ U : ClopenUpperSet X₂, k ⁻¹' relG R₂ (U : Set X₂) = relG R₁ (k ⁻¹' (U : Set X₂)))
    (hM3 : ∀ U : ClopenUpperSet X₂, k ⁻¹' relH R₂ (U : Set X₂) = relH R₁ (k ⁻¹' (U : Set X₂)))
    (hM4 : ∀ U : ClopenUpperSet X₂, k ⁻¹' relF R₂ (U : Set X₂) = relF R₁ (k ⁻¹' (U : Set X₂)))
    (hM5 : ∀ U : ClopenUpperSet X₂, k ⁻¹' relP R₂ (U : Set X₂) = relP R₁ (k ⁻¹' (U : Set X₂)))
    (x : X₁) :
    tenseHHomOfConditionM R₁ R₂ k hM1 hM2 hM3 hM4 hM5 x = k x := by
  unfold tenseHHomOfConditionM; rfl

@[simp, grind =] lemma tenseHHomOfConditionM_toEsakiaHom (R₁ : X₁ → X₁ → Prop)
    (R₂ : X₂ → X₂ → Prop) [IsTenseHSpace R₁] (k : EsakiaHom X₁ X₂)
    (hM1 : ∀ ⦃x y : X₁⦄, R₁ x y → R₂ (k x) (k y))
    (hM2 : ∀ U : ClopenUpperSet X₂, k ⁻¹' relG R₂ (U : Set X₂) = relG R₁ (k ⁻¹' (U : Set X₂)))
    (hM3 : ∀ U : ClopenUpperSet X₂, k ⁻¹' relH R₂ (U : Set X₂) = relH R₁ (k ⁻¹' (U : Set X₂)))
    (hM4 : ∀ U : ClopenUpperSet X₂, k ⁻¹' relF R₂ (U : Set X₂) = relF R₁ (k ⁻¹' (U : Set X₂)))
    (hM5 : ∀ U : ClopenUpperSet X₂, k ⁻¹' relP R₂ (U : Set X₂) = relP R₁ (k ⁻¹' (U : Set X₂))) :
    (tenseHHomOfConditionM R₁ R₂ k hM1 hM2 hM3 hM4 hM5).toEsakiaHom = k := by
  unfold tenseHHomOfConditionM; rfl

/-- Characterization of tense H-morphisms: an Esakia morphism `k : X₁ → X₂` satisfies (m1)–(m5)
if and only if it satisfies (M1)–(M5). -/
theorem isTenseHHom_iff_M (R₁ : X₁ → X₁ → Prop) (R₂ : X₂ → X₂ → Prop)
    [IsTenseHSpace R₁] (k : EsakiaHom X₁ X₂) :
    ((∀ ⦃x y : X₁⦄, R₁ x y → R₂ (k x) (k y)) ∧
      (∀ ⦃x : X₁⦄ ⦃y : X₂⦄, R₂ (k x) y → ∃ z : X₁, R₁ x z ∧ k z ≤ y) ∧
      (∀ ⦃x : X₁⦄ ⦃y : X₂⦄, R₂ y (k x) → ∃ z : X₁, R₁ z x ∧ k z ≤ y) ∧
      (∀ ⦃x : X₁⦄ ⦃y : X₂⦄, R₂ (k x) y → ∃ z : X₁, R₁ x z ∧ y ≤ k z) ∧
      (∀ ⦃x : X₁⦄ ⦃y : X₂⦄, R₂ y (k x) → ∃ z : X₁, R₁ z x ∧ y ≤ k z)) ↔
      ((∀ ⦃x y : X₁⦄, R₁ x y → R₂ (k x) (k y)) ∧
        (∀ U : ClopenUpperSet X₂, k ⁻¹' relG R₂ (U : Set X₂) = relG R₁ (k ⁻¹' (U : Set X₂))) ∧
        (∀ U : ClopenUpperSet X₂, k ⁻¹' relH R₂ (U : Set X₂) = relH R₁ (k ⁻¹' (U : Set X₂))) ∧
        (∀ U : ClopenUpperSet X₂, k ⁻¹' relF R₂ (U : Set X₂) = relF R₁ (k ⁻¹' (U : Set X₂))) ∧
        (∀ U : ClopenUpperSet X₂,
          k ⁻¹' relP R₂ (U : Set X₂) = relP R₁ (k ⁻¹' (U : Set X₂)))) := by
  refine ⟨fun ⟨hm1, hm2, hm3, hm4, hm5⟩ ↦ ?_, fun ⟨hM1, hM2, hM3, hM4, hM5⟩ ↦ ?_⟩
  · let k' : TenseHHom R₁ R₂ := ⟨k, hm1, hm2, hm3, hm4, hm5⟩
    exact ⟨fun _ _ h ↦ k'.map_rel h, fun U ↦ k'.preimage_relG U, fun U ↦ k'.preimage_relH U,
      fun U ↦ k'.preimage_relF U, fun U ↦ k'.preimage_relP U⟩
  · let k' := tenseHHomOfConditionM R₁ R₂ k hM1 hM2 hM3 hM4 hM5
    exact ⟨fun _ _ h ↦ k'.map_rel h, fun _ _ h ↦ k'.exists_rel_le h,
      fun _ _ h ↦ k'.exists_invRel_le h, fun _ _ h ↦ k'.exists_rel_ge h,
      fun _ _ h ↦ k'.exists_invRel_ge h⟩

end ConditionM

/-! ### Tense H-algebra of clopen upper sets and functor `tenseSpaceToAlg` -/

section ClopenUpperAlgebra

variable {X : Type*} [PartialOrder X] [TopologicalSpace X] [CompactSpace X] [EsakiaSpace X]

/-- Action of `relG R` on `ClopenUpperSet X`. -/
def clopenUpperRelG (R : X → X → Prop) [IsTenseHSpace R] (U : ClopenUpperSet X) :
    ClopenUpperSet X :=
  ClopenUpperSet.ofIsClopen (relG R (U : Set X))
    (IsTenseHSpace.relG_isClopen_upper (R := R) U).1
    (IsTenseHSpace.relG_isClopen_upper (R := R) U).2

/-- Action of `relH R` on `ClopenUpperSet X`. -/
def clopenUpperRelH (R : X → X → Prop) [IsTenseHSpace R] (U : ClopenUpperSet X) :
    ClopenUpperSet X :=
  ClopenUpperSet.ofIsClopen (relH R (U : Set X))
    (IsTenseHSpace.relH_isClopen_upper (R := R) U).1
    (IsTenseHSpace.relH_isClopen_upper (R := R) U).2

/-- Action of `relF R` on `ClopenUpperSet X`. -/
def clopenUpperRelF (R : X → X → Prop) [IsTenseHSpace R] (U : ClopenUpperSet X) :
    ClopenUpperSet X :=
  ClopenUpperSet.ofIsClopen (relF R (U : Set X))
    (IsTenseHSpace.relF_isClopen_upper (R := R) U).1
    (IsTenseHSpace.relF_isClopen_upper (R := R) U).2

/-- Action of `relP R` on `ClopenUpperSet X`. -/
def clopenUpperRelP (R : X → X → Prop) [IsTenseHSpace R] (U : ClopenUpperSet X) :
    ClopenUpperSet X :=
  ClopenUpperSet.ofIsClopen (relP R (U : Set X))
    (IsTenseHSpace.relP_isClopen_upper (R := R) U).1
    (IsTenseHSpace.relP_isClopen_upper (R := R) U).2

@[simp, grind =] lemma coe_clopenUpperRelG (R : X → X → Prop) [IsTenseHSpace R]
    (U : ClopenUpperSet X) : (clopenUpperRelG R U : Set X) = relG R (U : Set X) := by
  unfold clopenUpperRelG; rfl

@[simp, grind =] lemma coe_clopenUpperRelH (R : X → X → Prop) [IsTenseHSpace R]
    (U : ClopenUpperSet X) : (clopenUpperRelH R U : Set X) = relH R (U : Set X) := by
  unfold clopenUpperRelH; rfl

@[simp, grind =] lemma coe_clopenUpperRelF (R : X → X → Prop) [IsTenseHSpace R]
    (U : ClopenUpperSet X) : (clopenUpperRelF R U : Set X) = relF R (U : Set X) := by
  unfold clopenUpperRelF; rfl

@[simp, grind =] lemma coe_clopenUpperRelP (R : X → X → Prop) [IsTenseHSpace R]
    (U : ClopenUpperSet X) : (clopenUpperRelP R U : Set X) = relP R (U : Set X) := by
  unfold clopenUpperRelP; rfl

@[simp, grind =] lemma mem_clopenUpperRelG_iff (R : X → X → Prop) [IsTenseHSpace R]
    {U : ClopenUpperSet X} {x : X} : x ∈ clopenUpperRelG R U ↔ ∃ y : X, R x y ∧ y ∉ U := by
  rw [← SetLike.mem_coe, coe_clopenUpperRelG, mem_relG_iff]; rfl

@[simp, grind =] lemma mem_clopenUpperRelH_iff (R : X → X → Prop) [IsTenseHSpace R]
    {U : ClopenUpperSet X} {x : X} : x ∈ clopenUpperRelH R U ↔ ∃ y : X, R y x ∧ y ∉ U := by
  rw [← SetLike.mem_coe, coe_clopenUpperRelH, mem_relH_iff]; rfl

@[simp, grind =] lemma mem_clopenUpperRelF_iff (R : X → X → Prop) [IsTenseHSpace R]
    {U : ClopenUpperSet X} {x : X} : x ∈ clopenUpperRelF R U ↔ ∀ y : X, R x y → y ∉ U := by
  rw [← SetLike.mem_coe, coe_clopenUpperRelF, mem_relF_iff]; rfl

@[simp, grind =] lemma mem_clopenUpperRelP_iff (R : X → X → Prop) [IsTenseHSpace R]
    {U : ClopenUpperSet X} {x : X} : x ∈ clopenUpperRelP R U ↔ ∀ y : X, R y x → y ∉ U := by
  rw [← SetLike.mem_coe, coe_clopenUpperRelP, mem_relP_iff]; rfl

/-- Tense H-algebra structure on `ClopenUpperSet X` induced by a tense H-space `(X, R)`. -/
@[instance_reducible]
def clopenUpperTenseHeytingAlgebra (R : X → X → Prop) [IsTenseHSpace R] :
    TenseHeytingAlgebra (ClopenUpperSet X) where
  toHeytingAlgebra := ClopenUpperSet.instHeytingAlgebra
  tenseG := clopenUpperRelG R
  tenseH := clopenUpperRelH R
  tenseF := clopenUpperRelF R
  tenseP := clopenUpperRelP R
  tenseG_top := SetLike.ext fun _ ↦ by simp
  tenseH_top := SetLike.ext fun _ ↦ by simp
  tenseF_bot := SetLike.ext fun _ ↦ by simp
  tenseP_bot := SetLike.ext fun _ ↦ by simp
  tenseG_inf U V := SetLike.ext fun x ↦ by
    simp only [mem_clopenUpperRelG_iff, ClopenUpperSet.mem_inf_iff, ClopenUpperSet.mem_sup_iff,
      not_and_or]
    exact ⟨fun ⟨y, hxy, hy⟩ ↦ hy.imp (fun h ↦ ⟨y, hxy, h⟩) (fun h ↦ ⟨y, hxy, h⟩),
      fun h ↦ h.elim (fun ⟨y, hxy, hy⟩ ↦ ⟨y, hxy, Or.inl hy⟩)
        (fun ⟨y, hxy, hy⟩ ↦ ⟨y, hxy, Or.inr hy⟩)⟩
  tenseH_inf U V := SetLike.ext fun x ↦ by
    simp only [mem_clopenUpperRelH_iff, ClopenUpperSet.mem_inf_iff, ClopenUpperSet.mem_sup_iff,
      not_and_or]
    exact ⟨fun ⟨y, hyx, hy⟩ ↦ hy.imp (fun h ↦ ⟨y, hyx, h⟩) (fun h ↦ ⟨y, hyx, h⟩),
      fun h ↦ h.elim (fun ⟨y, hyx, hy⟩ ↦ ⟨y, hyx, Or.inl hy⟩)
        (fun ⟨y, hyx, hy⟩ ↦ ⟨y, hyx, Or.inr hy⟩)⟩
  tenseF_sup U V := SetLike.ext fun x ↦ by
    simp only [mem_clopenUpperRelF_iff, ClopenUpperSet.mem_sup_iff, ClopenUpperSet.mem_inf_iff,
      not_or]
    exact ⟨fun h ↦ ⟨fun y hxy hyU ↦ (h y hxy).1 hyU, fun y hxy hyV ↦ (h y hxy).2 hyV⟩,
      fun h y hxy ↦ ⟨h.1 y hxy, h.2 y hxy⟩⟩
  tenseP_sup U V := SetLike.ext fun x ↦ by
    simp only [mem_clopenUpperRelP_iff, ClopenUpperSet.mem_sup_iff, ClopenUpperSet.mem_inf_iff,
      not_or]
    exact ⟨fun h ↦ ⟨fun y hyx hyU ↦ (h y hyx).1 hyU, fun y hyx hyV ↦ (h y hyx).2 hyV⟩,
      fun h y hyx ↦ ⟨h.1 y hyx, h.2 y hyx⟩⟩
  tenseG_tenseH_le U x hx := by
    obtain ⟨y, hxy, hy⟩ := (mem_clopenUpperRelG_iff R).mp hx
    by_contra hxU
    exact hy ((mem_clopenUpperRelH_iff R).mpr ⟨x, hxy, hxU⟩)
  tenseH_tenseG_le U x hx := by
    obtain ⟨y, hyx, hy⟩ := (mem_clopenUpperRelH_iff R).mp hx
    by_contra hxU
    exact hy ((mem_clopenUpperRelG_iff R).mpr ⟨x, hyx, hxU⟩)
  le_tenseP_tenseF U x hx :=
    (mem_clopenUpperRelP_iff R).mpr fun y hyx hF ↦ (mem_clopenUpperRelF_iff R).mp hF x hyx hx
  le_tenseF_tenseP U x hx :=
    (mem_clopenUpperRelF_iff R).mpr fun y hxy hP ↦ (mem_clopenUpperRelP_iff R).mp hP x hxy hx
  tenseG_inf_tenseF_le_tenseG_sup U V x hx := by
    obtain ⟨y, hxy, hyU⟩ := (mem_clopenUpperRelG_iff R).mp hx.1
    exact (mem_clopenUpperRelG_iff R).mpr ⟨y, hxy, fun hmem ↦
      (ClopenUpperSet.mem_sup_iff.mp hmem).elim hyU ((mem_clopenUpperRelF_iff R).mp hx.2 y hxy)⟩
  tenseH_inf_tenseP_le_tenseH_sup U V x hx := by
    obtain ⟨y, hyx, hyU⟩ := (mem_clopenUpperRelH_iff R).mp hx.1
    exact (mem_clopenUpperRelH_iff R).mpr ⟨y, hyx, fun hmem ↦
      (ClopenUpperSet.mem_sup_iff.mp hmem).elim hyU ((mem_clopenUpperRelP_iff R).mp hx.2 y hyx)⟩
  tenseF_inf_le_tenseF_sup_tenseG U V x hx := by
    by_cases hU : ∀ y, R x y → y ∉ U
    · exact ClopenUpperSet.mem_sup_iff.mpr (Or.inl ((mem_clopenUpperRelF_iff R).mpr hU))
    · push Not at hU
      obtain ⟨y, hxy, hyU⟩ := hU
      exact ClopenUpperSet.mem_sup_iff.mpr (Or.inr ((mem_clopenUpperRelG_iff R).mpr
        ⟨y, hxy, fun hyV ↦ (mem_clopenUpperRelF_iff R).mp hx y hxy
          (ClopenUpperSet.mem_inf_iff.mpr ⟨hyU, hyV⟩)⟩))
  tenseP_inf_le_tenseP_sup_tenseH U V x hx := by
    by_cases hU : ∀ y, R y x → y ∉ U
    · exact ClopenUpperSet.mem_sup_iff.mpr (Or.inl ((mem_clopenUpperRelP_iff R).mpr hU))
    · push Not at hU
      obtain ⟨y, hyx, hyU⟩ := hU
      exact ClopenUpperSet.mem_sup_iff.mpr (Or.inr ((mem_clopenUpperRelH_iff R).mpr
        ⟨y, hyx, fun hyV ↦ (mem_clopenUpperRelP_iff R).mp hx y hyx
          (ClopenUpperSet.mem_inf_iff.mpr ⟨hyU, hyV⟩)⟩))

@[simp] lemma clopenUpperTenseHeytingAlgebra_toHeytingAlgebra (R : X → X → Prop)
    [IsTenseHSpace R] :
    (clopenUpperTenseHeytingAlgebra R).toHeytingAlgebra = ClopenUpperSet.instHeytingAlgebra := by
  unfold clopenUpperTenseHeytingAlgebra; rfl

@[simp] lemma clopenUpperTenseHeytingAlgebra_tenseG (R : X → X → Prop) [IsTenseHSpace R]
    (U : ClopenUpperSet X) :
    @TenseHeytingAlgebra.tenseG (ClopenUpperSet X) (clopenUpperTenseHeytingAlgebra R) U =
      clopenUpperRelG R U := by
  unfold clopenUpperTenseHeytingAlgebra; rfl

@[simp] lemma clopenUpperTenseHeytingAlgebra_tenseH (R : X → X → Prop) [IsTenseHSpace R]
    (U : ClopenUpperSet X) :
    @TenseHeytingAlgebra.tenseH (ClopenUpperSet X) (clopenUpperTenseHeytingAlgebra R) U =
      clopenUpperRelH R U := by
  unfold clopenUpperTenseHeytingAlgebra; rfl

@[simp] lemma clopenUpperTenseHeytingAlgebra_tenseF (R : X → X → Prop) [IsTenseHSpace R]
    (U : ClopenUpperSet X) :
    @TenseHeytingAlgebra.tenseF (ClopenUpperSet X) (clopenUpperTenseHeytingAlgebra R) U =
      clopenUpperRelF R U := by
  unfold clopenUpperTenseHeytingAlgebra; rfl

@[simp] lemma clopenUpperTenseHeytingAlgebra_tenseP (R : X → X → Prop) [IsTenseHSpace R]
    (U : ClopenUpperSet X) :
    @TenseHeytingAlgebra.tenseP (ClopenUpperSet X) (clopenUpperTenseHeytingAlgebra R) U =
      clopenUpperRelP R U := by
  unfold clopenUpperTenseHeytingAlgebra; rfl

end ClopenUpperAlgebra

namespace TenseHHom

section FunctorialPullback

variable {X₁ X₂ X₃ : Type*} [PartialOrder X₁] [TopologicalSpace X₁] [CompactSpace X₁]
  [EsakiaSpace X₁] [PartialOrder X₂] [TopologicalSpace X₂] [CompactSpace X₂] [EsakiaSpace X₂]
  [PartialOrder X₃] [TopologicalSpace X₃] [CompactSpace X₃] [EsakiaSpace X₃]
  {R₁ : X₁ → X₁ → Prop} {R₂ : X₂ → X₂ → Prop} {R₃ : X₃ → X₃ → Prop}
  [IsTenseHSpace R₁] [IsTenseHSpace R₂] [IsTenseHSpace R₃]

/-- Contravariant tense H-algebra homomorphism `ClopenUpperSet X₂ → ClopenUpperSet X₁` induced by
a tense H-function `k : TenseHHom R₁ R₂`. -/
def comapTenseHeytingHom (k : TenseHHom R₁ R₂) :
    @TenseHeytingHom (ClopenUpperSet X₂) (ClopenUpperSet X₁)
      (clopenUpperTenseHeytingAlgebra R₂) (clopenUpperTenseHeytingAlgebra R₁) :=
  @TenseHeytingHom.mk (ClopenUpperSet X₂) (ClopenUpperSet X₁)
    (clopenUpperTenseHeytingAlgebra R₂) (clopenUpperTenseHeytingAlgebra R₁)
    (clopenUpperTenseHeytingAlgebra_toHeytingAlgebra R₂ ▸
      clopenUpperTenseHeytingAlgebra_toHeytingAlgebra R₁ ▸
        k.toEsakiaHom.comapHeytingHom)
    (fun U ↦ SetLike.ext' (k.preimage_relG U))
    (fun U ↦ SetLike.ext' (k.preimage_relH U))
    (fun U ↦ SetLike.ext' (k.preimage_relF U))
    (fun U ↦ SetLike.ext' (k.preimage_relP U))

@[simp, grind =] lemma comapTenseHeytingHom_apply (k : TenseHHom R₁ R₂)
    (U : ClopenUpperSet X₂) :
    @DFunLike.coe (@TenseHeytingHom (ClopenUpperSet X₂) (ClopenUpperSet X₁)
        (clopenUpperTenseHeytingAlgebra R₂) (clopenUpperTenseHeytingAlgebra R₁))
      (ClopenUpperSet X₂) (fun _ ↦ ClopenUpperSet X₁)
      (@TenseHeytingHom.instFunLike _ _
        (clopenUpperTenseHeytingAlgebra R₂) (clopenUpperTenseHeytingAlgebra R₁))
      k.comapTenseHeytingHom U = k.toEsakiaHom.comapHeytingHom U := by
  unfold comapTenseHeytingHom; rfl

@[simp, grind =] lemma comapTenseHeytingHom_toHeytingHom (k : TenseHHom R₁ R₂) :
    @TenseHeytingHom.toHeytingHom (ClopenUpperSet X₂) (ClopenUpperSet X₁)
      (clopenUpperTenseHeytingAlgebra R₂) (clopenUpperTenseHeytingAlgebra R₁)
      k.comapTenseHeytingHom =
      clopenUpperTenseHeytingAlgebra_toHeytingAlgebra R₂ ▸
        clopenUpperTenseHeytingAlgebra_toHeytingAlgebra R₁ ▸
          k.toEsakiaHom.comapHeytingHom := by
  unfold comapTenseHeytingHom; rfl

@[simp, grind =] lemma comapTenseHeytingHom_id :
    (TenseHHom.id R₁).comapTenseHeytingHom =
      @TenseHeytingHom.id (ClopenUpperSet X₁) (clopenUpperTenseHeytingAlgebra R₁) := by
  unfold comapTenseHeytingHom
  exact @TenseHeytingHom.ext _ _ (clopenUpperTenseHeytingAlgebra R₁)
    (clopenUpperTenseHeytingAlgebra R₁) _ _ fun _ ↦ rfl

@[simp, grind =] lemma comapTenseHeytingHom_comp (g : TenseHHom R₂ R₃) (f : TenseHHom R₁ R₂) :
    (g.comp f).comapTenseHeytingHom =
      @TenseHeytingHom.comp _ _ _ (clopenUpperTenseHeytingAlgebra R₃)
        (clopenUpperTenseHeytingAlgebra R₂) (clopenUpperTenseHeytingAlgebra R₁)
        f.comapTenseHeytingHom g.comapTenseHeytingHom := by
  unfold comapTenseHeytingHom
  exact @TenseHeytingHom.ext _ _ (clopenUpperTenseHeytingAlgebra R₃)
    (clopenUpperTenseHeytingAlgebra R₁) _ _ fun _ ↦ rfl

end FunctorialPullback

end TenseHHom

/-- Contravariant clopen-upset functor `TenseHCat.{u} ⥤ TenseHeytingCat.{u}ᵒᵖ` ($\Psi$). -/
def tenseSpaceToAlg : TenseHCat.{u} ⥤ TenseHeytingCat.{u}ᵒᵖ where
  obj X :=
    Opposite.op (@TenseHeytingCat.of (ClopenUpperSet X) (clopenUpperTenseHeytingAlgebra X.rel))
  map {X Y} f :=
    (@TenseHeytingCat.ofHom (ClopenUpperSet Y) (ClopenUpperSet X)
      (clopenUpperTenseHeytingAlgebra Y.rel) (clopenUpperTenseHeytingAlgebra X.rel)
      f.hom.comapTenseHeytingHom).op
  map_id X := Quiver.Hom.unop_inj <|
    TenseHeytingCat.hom_ext (TenseHHom.comapTenseHeytingHom_id (R₁ := X.rel))
  map_comp f g := Quiver.Hom.unop_inj <|
    TenseHeytingCat.hom_ext (TenseHHom.comapTenseHeytingHom_comp g.hom f.hom)

@[simp] lemma tenseSpaceToAlg_obj (X : TenseHCat.{u}) :
    tenseSpaceToAlg.obj X =
      Opposite.op
        (@TenseHeytingCat.of (ClopenUpperSet X) (clopenUpperTenseHeytingAlgebra X.rel)) := by
  unfold tenseSpaceToAlg; rfl

@[simp] lemma tenseSpaceToAlg_map {X Y : TenseHCat.{u}} (f : X ⟶ Y) :
    tenseSpaceToAlg.map f =
      tenseSpaceToAlg_obj X ▸ tenseSpaceToAlg_obj Y ▸
        (@TenseHeytingCat.ofHom (ClopenUpperSet Y) (ClopenUpperSet X)
          (clopenUpperTenseHeytingAlgebra Y.rel) (clopenUpperTenseHeytingAlgebra X.rel)
          f.hom.comapTenseHeytingHom).op := by
  unfold tenseSpaceToAlg; rfl

end Papers.arxiv_2212_14756
