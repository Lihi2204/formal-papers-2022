module

/- Source paper attribution (adapted work):
   Adapted from: Huarong Zhang and Dongsheng Zhao, "The Sheaf Representation of Residuated
   Lattices", arXiv:2211.15922 (v2), https://arxiv.org/abs/2211.15922 (ENTICS Vol. 2, 2023,
   entics:10399, https://doi.org/10.46298/entics.10399). Copyright (c) 2022-2023 H. Zhang,
   D. Zhao, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (CC BY 4.0
   Section 5). Modifications: AI-generated Lean 4 formalization adapted from the source paper;
   no endorsement by the original authors is implied.
-/

public import PaperLib.Topology.Sheaves.EtaleGodement
public import Papers.arxiv_2211_15922.FilterQuotient

/-!
# Sheaf Spaces, Sections, and Sheaf Representations of Residuated Lattices

This module formalizes sheaf spaces of bounded commutative residuated lattices `(E, p, X)`,
continuous local and global sections `Γ(Y, E)` and `Γ(X, E)` with their pointwise bounded
commutative residuated lattice structures, stalk evaluation morphisms `p_x : Γ(X, E) → E_x`,
sheaf representations `L → Γ(X, E)`, and the constant sheaf space benchmark `X × L → X` for a
discrete residuated lattice `L`.

## Main declarations

All declarations live in `namespace Papers.arxiv_2211_15922`:

- `boundedCommResiduatedLatticeOfInjective`, `boundedCommResiduatedLatticeOfEquiv`,
  `residuatedLatticeEquivOfEquiv`: pullback of bounded commutative residuated lattice structures
  along injective maps and equivalences.
- `FiberProd`, `stalkFiberInf`, `stalkFiberSup`, `stalkFiberMul`, `stalkFiberHImp`,
  `stalkZeroSection`, `stalkOneSection`: fiber product `{q : E × E // p q.1 = p q.2}` and
  cast-free fiberwise stalk operations.
- `SheafSpace`, `SheafSpace.mkOfStalk`, `SheafSpace.Stalk`: sheaf spaces of residuated lattices,
  smart constructor deriving surjectivity of `p` from the unit section, and stalk residuated
  lattices.
- `SheafSpace.SectionOver`, `SheafSpace.GlobalSection`,
  `SheafSpace.toIsLocalHomeomorphGlobalSection`, `SheafSpace.restrict`,
  `SheafSpace.globalSectionEquivSectionOverUniv`: sections over subsets `Y ⊆ X` and global
  sections over `X`, their pointwise bounded commutative residuated lattice instances, restriction
  morphisms, and canonical isomorphism `Γ(X, E) ≃ Γ(Set.univ, E)`.
- `SheafSpace.evalStalkHom`, `SheafSpace.evalSectionOverHom`, `SheafSpace.evalStalkPiHom`,
  `SheafSpace.IsSheafRepresentation`, `SheafRepresentation`,
  `SheafRepresentation.instTopologicalSpaceTotalSpace`,
  `SheafRepresentation.instTopologicalSpaceBaseSpace`: stalk evaluation residuated lattice
  morphisms and unbundled/bundled sheaf representations.
- `SheafSpace.constant`, `SheafSpace.constantSectionHom`,
  `SheafSpace.isSheafRepresentation_constantSectionHom`, `SheafRepresentation.constant`,
  `SheafSpace.not_isSheafRepresentation_constantSectionHom`: concrete constant sheaf space
  `X × L → X` over a discrete residuated lattice `L`, its sheaf representation when `X` is
  nonempty, and sharpness when `X` is empty and `L` is nontrivial.

## Source correspondence

Corresponds to
`The_sheaf_representations_of_residuated_lattices.tex`:

- Definition 3.1: `Papers.arxiv_2211_15922.FiberProd`,
  `Papers.arxiv_2211_15922.stalkFiberInf`, `Papers.arxiv_2211_15922.stalkFiberSup`,
  `Papers.arxiv_2211_15922.stalkFiberMul`, `Papers.arxiv_2211_15922.stalkFiberHImp`,
  `Papers.arxiv_2211_15922.stalkZeroSection`, `Papers.arxiv_2211_15922.stalkOneSection`,
  `Papers.arxiv_2211_15922.SheafSpace`, `Papers.arxiv_2211_15922.SheafSpace.mkOfStalk`.
- Remark 3.2: `Papers.arxiv_2211_15922.SheafSpace.Stalk`,
  `Papers.arxiv_2211_15922.SheafSpace.instBoundedCommResiduatedLatticeStalk`.
- Definition 3.3: `Papers.arxiv_2211_15922.SheafSpace.SectionOver`,
  `Papers.arxiv_2211_15922.SheafSpace.GlobalSection`.
- Remark 3.4:
  `Papers.arxiv_2211_15922.SheafSpace.SectionOver.instBoundedCommResiduatedLattice`,
  `Papers.arxiv_2211_15922.SheafSpace.GlobalSection.instBoundedCommResiduatedLattice`,
  `Papers.arxiv_2211_15922.SheafSpace.restrict`,
  `Papers.arxiv_2211_15922.SheafSpace.globalSectionEquivSectionOverUniv`.
- Definition 3.6: `Papers.arxiv_2211_15922.SheafSpace.IsSheafRepresentation`,
  `Papers.arxiv_2211_15922.SheafRepresentation`.
- Lemma 3.7: `Papers.arxiv_2211_15922.SheafSpace.evalStalkHom`,
  `Papers.arxiv_2211_15922.SheafSpace.evalSectionOverHom`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2211_15922

open PaperLib
open BoundedCommResiduatedLattice

/-! ### Section 1: Pullback Constructors, Fiber Products, and Stalk Helpers -/

section PullbackAlgebra

/-- Pull back a `BoundedCommResiduatedLattice` structure along an injective map `f : α → L`
compatible with `⊓`, `⊔`, `*`, `⇨`, `⊥`, `1`, and `1 = ⊤`. -/
@[instance_reducible]
def boundedCommResiduatedLatticeOfInjective {α : Type*} {L : Type*} [Min α] [Max α] [Mul α]
    [HImp α] [Bot α] [One α] [Top α] [BoundedCommResiduatedLattice L] (f : α → L)
    (hf : Function.Injective f)
    (map_inf : ∀ a b, f (a ⊓ b) = f a ⊓ f b) (map_sup : ∀ a b, f (a ⊔ b) = f a ⊔ f b)
    (map_mul : ∀ a b, f (a * b) = f a * f b) (map_himp : ∀ a b, f (a ⇨ b) = f a ⇨ f b)
    (map_bot : f ⊥ = ⊥) (map_one : f 1 = 1) (one_eq_top : (1 : α) = ⊤) :
    BoundedCommResiduatedLattice α where
  __ := PartialOrder.lift f hf
  inf := (· ⊓ ·)
  sup := (· ⊔ ·)
  le_sup_left a b := by change f a ≤ f (a ⊔ b); rw [map_sup]; exact le_sup_left
  le_sup_right a b := by change f b ≤ f (a ⊔ b); rw [map_sup]; exact le_sup_right
  sup_le a b c h₁ h₂ := by change f (a ⊔ b) ≤ f c; rw [map_sup]; exact sup_le h₁ h₂
  inf_le_left a b := by change f (a ⊓ b) ≤ f a; rw [map_inf]; exact inf_le_left
  inf_le_right a b := by change f (a ⊓ b) ≤ f b; rw [map_inf]; exact inf_le_right
  le_inf a b c h₁ h₂ := by change f a ≤ f (b ⊓ c); rw [map_inf]; exact le_inf h₁ h₂
  mul := (· * ·)
  one := 1
  mul_assoc a b c := hf <| by rw [map_mul, map_mul, map_mul, map_mul, mul_assoc]
  one_mul a := hf <| by rw [map_mul, map_one, one_mul]
  mul_one a := hf <| by rw [map_mul, map_one, mul_one]
  mul_comm a b := hf <| by rw [map_mul, map_mul, mul_comm]
  himp := (· ⇨ ·)
  mul_le_iff_le_himp {a b c} := by
    change f (a * b) ≤ f c ↔ f b ≤ f (a ⇨ c)
    rw [map_mul, map_himp, CommResiduatedLattice.mul_le_iff_le_himp]
  top := ⊤
  bot := ⊥
  le_top a := by change f a ≤ f ⊤; rw [← one_eq_top, map_one]; exact le_one (f a)
  bot_le a := by change f ⊥ ≤ f a; rw [map_bot]; exact bot_le
  one_eq_top := one_eq_top

/-- Pull back a `BoundedCommResiduatedLattice` structure along an equivalence `e : α ≃ L`. -/
@[instance_reducible]
def boundedCommResiduatedLatticeOfEquiv {α : Type*} {L : Type*} [BoundedCommResiduatedLattice L]
    (e : α ≃ L) : BoundedCommResiduatedLattice α :=
  let _ : Min α := ⟨fun a b ↦ e.symm (e a ⊓ e b)⟩
  let _ : Max α := ⟨fun a b ↦ e.symm (e a ⊔ e b)⟩
  let _ : Mul α := ⟨fun a b ↦ e.symm (e a * e b)⟩
  let _ : HImp α := ⟨fun a b ↦ e.symm (e a ⇨ e b)⟩
  let _ : Bot α := ⟨e.symm ⊥⟩
  let _ : One α := ⟨e.symm 1⟩
  let _ : Top α := ⟨e.symm 1⟩
  boundedCommResiduatedLatticeOfInjective e e.injective
    (fun a b ↦ e.apply_symm_apply (e a ⊓ e b)) (fun a b ↦ e.apply_symm_apply (e a ⊔ e b))
    (fun a b ↦ e.apply_symm_apply (e a * e b)) (fun a b ↦ e.apply_symm_apply (e a ⇨ e b))
    (e.apply_symm_apply ⊥) (e.apply_symm_apply 1) rfl

/-- Promote `e : α ≃ L` to a bundled `ResiduatedLatticeEquiv α L` when `α` carries
`boundedCommResiduatedLatticeOfEquiv e`. -/
def residuatedLatticeEquivOfEquiv {α : Type*} {L : Type*} [BoundedCommResiduatedLattice L]
    (e : α ≃ L) : @ResiduatedLatticeEquiv α L (boundedCommResiduatedLatticeOfEquiv e) _ :=
  let _ : BoundedCommResiduatedLattice α := boundedCommResiduatedLatticeOfEquiv e
  ⟨e, fun a b ↦ e.apply_symm_apply (e a ⊓ e b), fun a b ↦ e.apply_symm_apply (e a ⊔ e b),
    fun a b ↦ e.apply_symm_apply (e a * e b), fun a b ↦ e.apply_symm_apply (e a ⇨ e b),
    e.apply_symm_apply ⊥, e.apply_symm_apply 1⟩
end PullbackAlgebra

section FiberProdAndSheafSpace
universe u v w

/-- The fiber product `{q : E × E // p q.1 = p q.2}` of a map `p : E → X` with itself, inheriting
the subspace topology from `E × E` when `E` is a topological space. -/
abbrev FiberProd {E : Type u} {X : Type v} (p : E → X) : Type u := {q : E × E // p q.1 = p q.2}

/-- Pair two maps `f, g : α → E` satisfying `∀ a, p (f a) = p (g a)` into a map into
`FiberProd p`. -/
def FiberProd.lift {α : Type w} {E : Type u} {X : Type v} {p : E → X}
    (f g : α → E) (hfg : ∀ a, p (f a) = p (g a)) (a : α) : FiberProd p := ⟨(f a, g a), hfg a⟩
/-- Definitional unfolding of `FiberProd.lift`. -/
theorem FiberProd.lift_def {α : Type w} {E : Type u} {X : Type v} {p : E → X}
    (f g : α → E) (hfg : ∀ a, p (f a) = p (g a)) (a : α) :
    FiberProd.lift f g hfg a = ⟨(f a, g a), hfg a⟩ := rfl
@[simp, grind =] theorem FiberProd.coe_lift {α : Type w} {E : Type u} {X : Type v} {p : E → X}
    (f g : α → E) (hfg : ∀ a, p (f a) = p (g a)) (a : α) :
    (FiberProd.lift f g hfg a).1 = (f a, g a) := rfl

/-- Two continuous maps `f, g : α → E` agreeing after `p` induce a continuous map into
`FiberProd p`. -/
theorem FiberProd.continuous_lift {α : Type w} {E : Type u} {X : Type v}
    [TopologicalSpace α] [TopologicalSpace E] {p : E → X}
    {f g : α → E} (hf : Continuous f) (hg : Continuous g) (hfg : ∀ a, p (f a) = p (g a)) :
    Continuous (FiberProd.lift f g hfg) := (hf.prodMk hg).subtype_mk _

section StalkOps
variable {E : Type u} {X : Type v} {p : E → X}

/-- Fiberwise lattice meet `(a, b) ↦ a ∧_x b` on `FiberProd p`, evaluated in the stalk
`p ⁻¹' {p q.1.1}` without casts. -/
def stalkFiberInf (stalkInst : ∀ x : X, BoundedCommResiduatedLattice (p ⁻¹' ({x} : Set X)))
    (q : FiberProd p) : E :=
  let _ := stalkInst (p q.1.1)
  ((⟨q.1.1, rfl⟩ : p ⁻¹' ({p q.1.1} : Set X)) ⊓ (⟨q.1.2, q.2.symm⟩ : p ⁻¹' ({p q.1.1} : Set X))).1
/-- Definitional unfolding of `stalkFiberInf`. -/
theorem stalkFiberInf_def (stalkInst : ∀ x : X, BoundedCommResiduatedLattice (p ⁻¹' ({x} : Set X)))
    (q : FiberProd p) : stalkFiberInf stalkInst q = (let _ := stalkInst (p q.1.1)
      ((⟨q.1.1, rfl⟩ : p ⁻¹' ({p q.1.1} : Set X)) ⊓
        (⟨q.1.2, q.2.symm⟩ : p ⁻¹' ({p q.1.1} : Set X))).1) := rfl
/-- Fiberwise lattice join `(a, b) ↦ a ∨_x b` on `FiberProd p`, evaluated in the stalk
`p ⁻¹' {p q.1.1}` without casts. -/
def stalkFiberSup (stalkInst : ∀ x : X, BoundedCommResiduatedLattice (p ⁻¹' ({x} : Set X)))
    (q : FiberProd p) : E :=
  let _ := stalkInst (p q.1.1)
  ((⟨q.1.1, rfl⟩ : p ⁻¹' ({p q.1.1} : Set X)) ⊔ (⟨q.1.2, q.2.symm⟩ : p ⁻¹' ({p q.1.1} : Set X))).1
/-- Definitional unfolding of `stalkFiberSup`. -/
theorem stalkFiberSup_def (stalkInst : ∀ x : X, BoundedCommResiduatedLattice (p ⁻¹' ({x} : Set X)))
    (q : FiberProd p) : stalkFiberSup stalkInst q = (let _ := stalkInst (p q.1.1)
      ((⟨q.1.1, rfl⟩ : p ⁻¹' ({p q.1.1} : Set X)) ⊔
        (⟨q.1.2, q.2.symm⟩ : p ⁻¹' ({p q.1.1} : Set X))).1) := rfl
/-- Fiberwise monoidal multiplication `(a, b) ↦ a ⊗_x b` on `FiberProd p`, evaluated in the stalk
`p ⁻¹' {p q.1.1}` without casts. -/
def stalkFiberMul (stalkInst : ∀ x : X, BoundedCommResiduatedLattice (p ⁻¹' ({x} : Set X)))
    (q : FiberProd p) : E :=
  let _ := stalkInst (p q.1.1)
  ((⟨q.1.1, rfl⟩ : p ⁻¹' ({p q.1.1} : Set X)) * (⟨q.1.2, q.2.symm⟩ : p ⁻¹' ({p q.1.1} : Set X))).1
/-- Definitional unfolding of `stalkFiberMul`. -/
theorem stalkFiberMul_def (stalkInst : ∀ x : X, BoundedCommResiduatedLattice (p ⁻¹' ({x} : Set X)))
    (q : FiberProd p) : stalkFiberMul stalkInst q = (let _ := stalkInst (p q.1.1)
      ((⟨q.1.1, rfl⟩ : p ⁻¹' ({p q.1.1} : Set X)) *
        (⟨q.1.2, q.2.symm⟩ : p ⁻¹' ({p q.1.1} : Set X))).1) := rfl
/-- Fiberwise residual implication `(a, b) ↦ a →_x b` on `FiberProd p`, evaluated in the stalk
`p ⁻¹' {p q.1.1}` without casts. -/
def stalkFiberHImp (stalkInst : ∀ x : X, BoundedCommResiduatedLattice (p ⁻¹' ({x} : Set X)))
    (q : FiberProd p) : E :=
  let _ := stalkInst (p q.1.1)
  ((⟨q.1.1, rfl⟩ : p ⁻¹' ({p q.1.1} : Set X)) ⇨ (⟨q.1.2, q.2.symm⟩ : p ⁻¹' ({p q.1.1} : Set X))).1
/-- Definitional unfolding of `stalkFiberHImp`. -/
theorem stalkFiberHImp_def (stalkInst : ∀ x : X, BoundedCommResiduatedLattice (p ⁻¹' ({x} : Set X)))
    (q : FiberProd p) : stalkFiberHImp stalkInst q = (let _ := stalkInst (p q.1.1)
      ((⟨q.1.1, rfl⟩ : p ⁻¹' ({p q.1.1} : Set X)) ⇨
        (⟨q.1.2, q.2.symm⟩ : p ⁻¹' ({p q.1.1} : Set X))).1) := rfl
/-- The zero section `x ↦ 0_x` assigning to each `x : X` the bottom element `⊥` of the stalk
`p ⁻¹' {x}`. -/
def stalkZeroSection (stalkInst : ∀ x : X, BoundedCommResiduatedLattice (p ⁻¹' ({x} : Set X)))
    (x : X) : E := (@Bot.bot _ (stalkInst x).toBot).1
/-- Definitional unfolding of `stalkZeroSection`. -/
theorem stalkZeroSection_def
    (stalkInst : ∀ x : X, BoundedCommResiduatedLattice (p ⁻¹' ({x} : Set X))) (x : X) :
    stalkZeroSection stalkInst x = (@Bot.bot _ (stalkInst x).toBot).1 := rfl
/-- The unit section `x ↦ 1_x` assigning to each `x : X` the multiplicative identity `1` of the
stalk `p ⁻¹' {x}`. -/
def stalkOneSection (stalkInst : ∀ x : X, BoundedCommResiduatedLattice (p ⁻¹' ({x} : Set X)))
    (x : X) : E := (@One.one _ (stalkInst x).toOne).1
/-- Definitional unfolding of `stalkOneSection`. -/
theorem stalkOneSection_def
    (stalkInst : ∀ x : X, BoundedCommResiduatedLattice (p ⁻¹' ({x} : Set X))) (x : X) :
    stalkOneSection stalkInst x = (@One.one _ (stalkInst x).toOne).1 := rfl

/-- `stalkFiberInf` lands in the same fiber `p q.1.1`. -/
theorem proj_stalkFiberInf (stalkInst : ∀ x : X, BoundedCommResiduatedLattice (p ⁻¹' ({x} : Set X)))
    (q : FiberProd p) : p (stalkFiberInf stalkInst q) = p q.1.1 :=
  (let _ := stalkInst (p q.1.1)
  ((⟨q.1.1, rfl⟩ : p ⁻¹' ({p q.1.1} : Set X)) ⊓ (⟨q.1.2, q.2.symm⟩ : p ⁻¹' ({p q.1.1} : Set X)))).2
/-- `stalkFiberSup` lands in the same fiber `p q.1.1`. -/
theorem proj_stalkFiberSup (stalkInst : ∀ x : X, BoundedCommResiduatedLattice (p ⁻¹' ({x} : Set X)))
    (q : FiberProd p) : p (stalkFiberSup stalkInst q) = p q.1.1 :=
  (let _ := stalkInst (p q.1.1)
  ((⟨q.1.1, rfl⟩ : p ⁻¹' ({p q.1.1} : Set X)) ⊔ (⟨q.1.2, q.2.symm⟩ : p ⁻¹' ({p q.1.1} : Set X)))).2
/-- `stalkFiberMul` lands in the same fiber `p q.1.1`. -/
theorem proj_stalkFiberMul (stalkInst : ∀ x : X, BoundedCommResiduatedLattice (p ⁻¹' ({x} : Set X)))
    (q : FiberProd p) : p (stalkFiberMul stalkInst q) = p q.1.1 :=
  (let _ := stalkInst (p q.1.1)
  ((⟨q.1.1, rfl⟩ : p ⁻¹' ({p q.1.1} : Set X)) * (⟨q.1.2, q.2.symm⟩ : p ⁻¹' ({p q.1.1} : Set X)))).2
/-- `stalkFiberHImp` lands in the same fiber `p q.1.1`. -/
theorem proj_stalkFiberHImp
    (stalkInst : ∀ x : X, BoundedCommResiduatedLattice (p ⁻¹' ({x} : Set X))) (q : FiberProd p) :
    p (stalkFiberHImp stalkInst q) = p q.1.1 :=
  (let _ := stalkInst (p q.1.1)
  ((⟨q.1.1, rfl⟩ : p ⁻¹' ({p q.1.1} : Set X)) ⇨ (⟨q.1.2, q.2.symm⟩ : p ⁻¹' ({p q.1.1} : Set X)))).2
/-- `stalkZeroSection` is a section of `p`: `p (stalkZeroSection stalkInst x) = x`. -/
theorem proj_stalkZeroSection
    (stalkInst : ∀ x : X, BoundedCommResiduatedLattice (p ⁻¹' ({x} : Set X))) (x : X) :
    p (stalkZeroSection stalkInst x) = x := (@Bot.bot _ (stalkInst x).toBot).2
/-- `stalkOneSection` is a section of `p`: `p (stalkOneSection stalkInst x) = x`. -/
theorem proj_stalkOneSection
    (stalkInst : ∀ x : X, BoundedCommResiduatedLattice (p ⁻¹' ({x} : Set X))) (x : X) :
    p (stalkOneSection stalkInst x) = x := (@One.one _ (stalkInst x).toOne).2
end StalkOps

/-! ### Section 2: Sheaf Spaces of Bounded Commutative Residuated Lattices -/

/-- A sheaf space `(E, p, X)` of bounded commutative residuated lattices consists of topological
spaces `E` (total space) and `X` (base space) and a surjective local homeomorphism `p : E → X`
whose stalks `E_x = p ⁻¹' {x}` carry bounded commutative residuated lattice structures such that the
fiberwise operations `⊓`, `⊔`, `*`, `⇨` on `{q : E × E // p q.1 = p q.2}` and the zero and unit
sections `X → E` are continuous. -/
structure SheafSpace (E : Type u) (X : Type v) [TopologicalSpace E] [TopologicalSpace X]
    (p : E → X) where
  /-- `p : E → X` is a local homeomorphism. -/
  isLocalHomeomorph_proj : IsLocalHomeomorph p
  /-- `p : E → X` is surjective onto `X`. -/
  surjective_proj : Function.Surjective p
  /-- Each stalk `E_x = p ⁻¹' {x}` carries a bounded commutative residuated lattice structure. -/
  stalkInst : ∀ x : X, BoundedCommResiduatedLattice (p ⁻¹' ({x} : Set X))
  /-- Continuity of fiberwise meet `(a, b) ↦ a ∧_x b` on `{q : E × E | p q.1 = p q.2}`. -/
  continuous_fiberInf : Continuous (stalkFiberInf stalkInst)
  /-- Continuity of fiberwise join `(a, b) ↦ a ∨_x b` on `{q : E × E | p q.1 = p q.2}`. -/
  continuous_fiberSup : Continuous (stalkFiberSup stalkInst)
  /-- Continuity of fiberwise multiplication `(a, b) ↦ a ⊗_x b` on `{q : E × E | p q.1 = p q.2}`. -/
  continuous_fiberMul : Continuous (stalkFiberMul stalkInst)
  /-- Continuity of fiberwise implication `(a, b) ↦ a →_x b` on `{q : E × E | p q.1 = p q.2}`. -/
  continuous_fiberHImp : Continuous (stalkFiberHImp stalkInst)
  /-- Continuity of the zero section `x ↦ 0_x` (`⊥` of `E_x`). -/
  continuous_zeroSection : Continuous (stalkZeroSection stalkInst)
  /-- Continuity of the unit section `x ↦ 1_x` (`1` of `E_x`). -/
  continuous_oneSection : Continuous (stalkOneSection stalkInst)

namespace SheafSpace

section Basic
variable {E : Type u} {X : Type v} [TopologicalSpace E] [TopologicalSpace X] {p : E → X}

/-- Smart constructor for `SheafSpace` deriving `Function.Surjective p` automatically from the
stalk unit section `stalkOneSection stalkInst`. -/
def mkOfStalk (hp : IsLocalHomeomorph p)
    (stalkInst : ∀ x : X, BoundedCommResiduatedLattice (p ⁻¹' ({x} : Set X)))
    (hInf : Continuous (stalkFiberInf stalkInst)) (hSup : Continuous (stalkFiberSup stalkInst))
    (hMul : Continuous (stalkFiberMul stalkInst)) (hHImp : Continuous (stalkFiberHImp stalkInst))
    (hZero : Continuous (stalkZeroSection stalkInst))
    (hOne : Continuous (stalkOneSection stalkInst)) : SheafSpace E X p :=
  ⟨hp, fun x ↦ ⟨stalkOneSection stalkInst x, proj_stalkOneSection stalkInst x⟩,
    stalkInst, hInf, hSup, hMul, hHImp, hZero, hOne⟩
@[simp, grind =] theorem mkOfStalk_stalkInst (hp : IsLocalHomeomorph p)
    (stalkInst : ∀ x : X, BoundedCommResiduatedLattice (p ⁻¹' ({x} : Set X)))
    (hInf : Continuous (stalkFiberInf stalkInst)) (hSup : Continuous (stalkFiberSup stalkInst))
    (hMul : Continuous (stalkFiberMul stalkInst)) (hHImp : Continuous (stalkFiberHImp stalkInst))
    (hZero : Continuous (stalkZeroSection stalkInst))
    (hOne : Continuous (stalkOneSection stalkInst)) :
    (mkOfStalk hp stalkInst hInf hSup hMul hHImp hZero hOne).stalkInst = stalkInst := rfl

/-- The projection `p : E → X` of any sheaf space is continuous. -/
theorem continuous_proj (S : SheafSpace E X p) : Continuous p :=
  S.isLocalHomeomorph_proj.continuous
/-- The projection `p : E → X` of any sheaf space is an open map. -/
theorem isOpenMap_proj (S : SheafSpace E X p) : IsOpenMap p :=
  S.isLocalHomeomorph_proj.isOpenMap

/-- The stalk `E_x = p ⁻¹' {x}` of a sheaf space `S` at a base point `x : X`. -/
abbrev Stalk (_S : SheafSpace E X p) (x : X) : Type u := p ⁻¹' ({x} : Set X)
/-- Canonical `BoundedCommResiduatedLattice` structure on each stalk `S.Stalk x` of a sheaf space
`S`. -/
instance instBoundedCommResiduatedLatticeStalk (S : SheafSpace E X p) (x : X) :
    BoundedCommResiduatedLattice (S.Stalk x) := S.stalkInst x

/-- Fiberwise meet `(a, b) ↦ a ∧_x b` on `FiberProd p` associated with a sheaf space `S`. -/
def fiberInf (S : SheafSpace E X p) : FiberProd p → E := stalkFiberInf S.stalkInst
/-- Definitional unfolding of `SheafSpace.fiberInf`. -/
theorem fiberInf_def (S : SheafSpace E X p) : S.fiberInf = stalkFiberInf S.stalkInst := rfl
/-- Fiberwise join `(a, b) ↦ a ∨_x b` on `FiberProd p` associated with a sheaf space `S`. -/
def fiberSup (S : SheafSpace E X p) : FiberProd p → E := stalkFiberSup S.stalkInst
/-- Definitional unfolding of `SheafSpace.fiberSup`. -/
theorem fiberSup_def (S : SheafSpace E X p) : S.fiberSup = stalkFiberSup S.stalkInst := rfl
/-- Fiberwise multiplication `(a, b) ↦ a ⊗_x b` on `FiberProd p` associated with a sheaf space
`S`. -/
def fiberMul (S : SheafSpace E X p) : FiberProd p → E := stalkFiberMul S.stalkInst
/-- Definitional unfolding of `SheafSpace.fiberMul`. -/
theorem fiberMul_def (S : SheafSpace E X p) : S.fiberMul = stalkFiberMul S.stalkInst := rfl
/-- Fiberwise residual implication `(a, b) ↦ a →_x b` on `FiberProd p` associated with a sheaf
space `S`. -/
def fiberHImp (S : SheafSpace E X p) : FiberProd p → E := stalkFiberHImp S.stalkInst
/-- Definitional unfolding of `SheafSpace.fiberHImp`. -/
theorem fiberHImp_def (S : SheafSpace E X p) : S.fiberHImp = stalkFiberHImp S.stalkInst := rfl
/-- Continuous zero section `x ↦ 0_x` (`⊥` of `S.Stalk x`) of a sheaf space `S`. -/
def zeroSection (S : SheafSpace E X p) : X → E := stalkZeroSection S.stalkInst
/-- Definitional unfolding of `SheafSpace.zeroSection`. -/
theorem zeroSection_def (S : SheafSpace E X p) : S.zeroSection = stalkZeroSection S.stalkInst := rfl
/-- Continuous unit section `x ↦ 1_x` (`1` of `S.Stalk x`) of a sheaf space `S`. -/
def oneSection (S : SheafSpace E X p) : X → E := stalkOneSection S.stalkInst
/-- Definitional unfolding of `SheafSpace.oneSection`. -/
theorem oneSection_def (S : SheafSpace E X p) : S.oneSection = stalkOneSection S.stalkInst := rfl

/-- Projection identity `p (S.fiberInf q) = p q.1.1`. -/
theorem proj_fiberInf (S : SheafSpace E X p) (q : FiberProd p) : p (S.fiberInf q) = p q.1.1 :=
  proj_stalkFiberInf S.stalkInst q
/-- Projection identity `p (S.fiberSup q) = p q.1.1`. -/
theorem proj_fiberSup (S : SheafSpace E X p) (q : FiberProd p) : p (S.fiberSup q) = p q.1.1 :=
  proj_stalkFiberSup S.stalkInst q
/-- Projection identity `p (S.fiberMul q) = p q.1.1`. -/
theorem proj_fiberMul (S : SheafSpace E X p) (q : FiberProd p) : p (S.fiberMul q) = p q.1.1 :=
  proj_stalkFiberMul S.stalkInst q
/-- Projection identity `p (S.fiberHImp q) = p q.1.1`. -/
theorem proj_fiberHImp (S : SheafSpace E X p) (q : FiberProd p) : p (S.fiberHImp q) = p q.1.1 :=
  proj_stalkFiberHImp S.stalkInst q
/-- Projection identity `p (S.zeroSection x) = x`. -/
theorem proj_zeroSection (S : SheafSpace E X p) (x : X) : p (S.zeroSection x) = x :=
  proj_stalkZeroSection S.stalkInst x
/-- Projection identity `p (S.oneSection x) = x`. -/
theorem proj_oneSection (S : SheafSpace E X p) (x : X) : p (S.oneSection x) = x :=
  proj_stalkOneSection S.stalkInst x

/-- Stalk-coercion agreement for fiberwise meet `⊓` on `S.Stalk x`. -/
@[simp, grind =] theorem fiberInf_stalk (S : SheafSpace E X p) {x : X} (a b : S.Stalk x)
    (h : p a.1 = p b.1 := a.2.trans b.2.symm) :
    S.fiberInf ⟨(a.1, b.1), h⟩ = ((a ⊓ b : S.Stalk x) : E) := by
  rcases a with ⟨a, ha⟩; cases ha; rfl
/-- Stalk-coercion agreement for fiberwise join `⊔` on `S.Stalk x`. -/
@[simp, grind =] theorem fiberSup_stalk (S : SheafSpace E X p) {x : X} (a b : S.Stalk x)
    (h : p a.1 = p b.1 := a.2.trans b.2.symm) :
    S.fiberSup ⟨(a.1, b.1), h⟩ = ((a ⊔ b : S.Stalk x) : E) := by
  rcases a with ⟨a, ha⟩; cases ha; rfl
/-- Stalk-coercion agreement for fiberwise multiplication `*` on `S.Stalk x`. -/
@[simp, grind =] theorem fiberMul_stalk (S : SheafSpace E X p) {x : X} (a b : S.Stalk x)
    (h : p a.1 = p b.1 := a.2.trans b.2.symm) :
    S.fiberMul ⟨(a.1, b.1), h⟩ = ((a * b : S.Stalk x) : E) := by
  rcases a with ⟨a, ha⟩; cases ha; rfl
/-- Stalk-coercion agreement for fiberwise residual implication `⇨` on `S.Stalk x`. -/
@[simp, grind =] theorem fiberHImp_stalk (S : SheafSpace E X p) {x : X} (a b : S.Stalk x)
    (h : p a.1 = p b.1 := a.2.trans b.2.symm) :
    S.fiberHImp ⟨(a.1, b.1), h⟩ = ((a ⇨ b : S.Stalk x) : E) := by
  rcases a with ⟨a, ha⟩; cases ha; rfl
/-- Coercing `⊥ : S.Stalk x` to `E` recovers `S.zeroSection x`. -/
@[simp] theorem coe_bot_stalk (S : SheafSpace E X p) (x : X) :
    ((⊥ : S.Stalk x) : E) = S.zeroSection x := rfl
/-- Coercing `1 : S.Stalk x` to `E` recovers `S.oneSection x`. -/
@[simp] theorem coe_one_stalk (S : SheafSpace E X p) (x : X) :
    ((1 : S.Stalk x) : E) = S.oneSection x := rfl
/-- Coercing `⊤ : S.Stalk x` to `E` recovers `S.oneSection x`. -/
@[simp] theorem coe_top_stalk (S : SheafSpace E X p) (x : X) :
    ((⊤ : S.Stalk x) : E) = S.oneSection x := by
  rw [← BoundedCommResiduatedLattice.one_eq_top]; rfl
end Basic

/-! ### Section 3: Continuous Sections Over Subsets `Y ⊆ X` (`Γ(Y, E)`) -/

section SectionOver
variable {E : Type u} {X : Type v} [TopologicalSpace E] [TopologicalSpace X] {p : E → X}

/-- A continuous section `σ : Y → E` of a sheaf space `S` over a subset `Y ⊆ X`, satisfying
`p (σ y) = y.1` for every `y : Y`. The collection of all sections over `Y` forms `Γ(Y, E)`. -/
structure SectionOver (_S : SheafSpace E X p) (Y : Set X) where
  /-- The underlying map `Y → E`. -/
  toFun : Y → E
  /-- Continuity of `toFun` with respect to the subspace topology on `Y`. -/
  continuous_toFun : Continuous toFun
  /-- Section identity `p (toFun y) = y.1` for every `y : Y`. -/
  proj_apply' : ∀ y : Y, p (toFun y) = y.1

namespace SectionOver
section Basic
variable {S : SheafSpace E X p} {Y : Set X}
/-- `FunLike` coercion viewing `S.SectionOver Y` as functions `Y → E`. -/
instance instFunLike : FunLike (S.SectionOver Y) Y E where
  coe := SectionOver.toFun
  coe_injective | ⟨_, _, _⟩, ⟨_, _, _⟩, rfl => rfl
/-- `ContinuousMapClass` instance for `S.SectionOver Y`. -/
instance instContinuousMapClass : ContinuousMapClass (S.SectionOver Y) Y E where
  map_continuous := SectionOver.continuous_toFun
/-- Extensionality for sections over `Y`. -/
@[ext] theorem ext {σ τ : S.SectionOver Y} (h : ∀ y : Y, σ y = τ y) : σ = τ :=
  DFunLike.ext σ τ h
@[simp] theorem toFun_eq_coe (σ : S.SectionOver Y) : σ.toFun = σ := rfl
@[simp, grind =] theorem coe_mk (f : Y → E) (hf : Continuous f) (hp : ∀ y : Y, p (f y) = y.1) :
    ⇑(SectionOver.mk (p := p) (_S := S) f hf hp) = f := rfl
/-- Every bundled section over `Y` is continuous. -/
@[fun_prop] theorem continuous (σ : S.SectionOver Y) : Continuous σ := σ.continuous_toFun
/-- Every section `σ : S.SectionOver Y` satisfies `p (σ y) = y.1`. -/
theorem proj_apply (σ : S.SectionOver Y) (y : Y) : p (σ y) = y.1 := σ.proj_apply' y
/-- Every section `σ : S.SectionOver Y` is an injective map `Y → E`. -/
theorem injective (σ : S.SectionOver Y) : Function.Injective σ := fun y₁ y₂ h ↦
  Subtype.ext ((σ.proj_apply y₁).symm.trans ((congrArg p h).trans (σ.proj_apply y₂)))
/-- Evaluate a section `σ : S.SectionOver Y` at `y : Y` as an element of the stalk `S.Stalk y.1`. -/
def evalStalk (σ : S.SectionOver Y) (y : Y) : S.Stalk y.1 := ⟨σ y, σ.proj_apply y⟩
/-- Definitional unfolding of `SectionOver.evalStalk`. -/
theorem evalStalk_def (σ : S.SectionOver Y) (y : Y) :
    σ.evalStalk y = ⟨σ y, σ.proj_apply y⟩ := rfl
@[simp, grind =] theorem coe_evalStalk (σ : S.SectionOver Y) (y : Y) :
    ((σ.evalStalk y : S.Stalk y.1) : E) = σ y := rfl
/-- Two sections over `Y` are equal if their stalk values agree at every `y : Y`. -/
theorem evalStalk_ext {σ τ : S.SectionOver Y} (h : ∀ y : Y, σ.evalStalk y = τ.evalStalk y) :
    σ = τ := ext fun y ↦ congrArg Subtype.val (h y)
/-- The stalk-evaluation map `SectionOver.evalStalk` into `∀ y : Y, S.Stalk y.1` is injective. -/
theorem evalStalk_injective :
    Function.Injective (SectionOver.evalStalk : S.SectionOver Y → ∀ y : Y, S.Stalk y.1) :=
  fun _ _ h ↦ evalStalk_ext (congrFun h)
end Basic
/-- Lift a continuous fiberwise binary operation `op : FiberProd p → E` preserving `p` to a binary
operation on `S.SectionOver Y`. -/
def liftBinary (S : SheafSpace E X p) {Y : Set X} (op : FiberProd p → E) (hop : Continuous op)
    (hproj : ∀ q : FiberProd p, p (op q) = p q.1.1) (σ τ : S.SectionOver Y) : S.SectionOver Y :=
  ⟨fun y ↦ op (FiberProd.lift σ τ (fun z ↦ (σ.proj_apply z).trans (τ.proj_apply z).symm) y),
    hop.comp (FiberProd.continuous_lift σ.continuous τ.continuous _),
    fun y ↦ (hproj _).trans (σ.proj_apply y)⟩
/-- Pointwise meet `⊓` on `S.SectionOver Y`. -/
instance instMin (S : SheafSpace E X p) (Y : Set X) : Min (S.SectionOver Y) where
  min := liftBinary S S.fiberInf S.continuous_fiberInf S.proj_fiberInf
/-- Pointwise join `⊔` on `S.SectionOver Y`. -/
instance instMax (S : SheafSpace E X p) (Y : Set X) : Max (S.SectionOver Y) where
  max := liftBinary S S.fiberSup S.continuous_fiberSup S.proj_fiberSup
/-- Pointwise monoidal multiplication `*` on `S.SectionOver Y`. -/
instance instMul (S : SheafSpace E X p) (Y : Set X) : Mul (S.SectionOver Y) where
  mul := liftBinary S S.fiberMul S.continuous_fiberMul S.proj_fiberMul
/-- Pointwise residual implication `⇨` on `S.SectionOver Y`. -/
instance instHImp (S : SheafSpace E X p) (Y : Set X) : HImp (S.SectionOver Y) where
  himp := liftBinary S S.fiberHImp S.continuous_fiberHImp S.proj_fiberHImp
/-- Bottom section `⊥` on `S.SectionOver Y`, given by restricting `S.zeroSection` to `Y`. -/
instance instBot (S : SheafSpace E X p) (Y : Set X) : Bot (S.SectionOver Y) where
  bot := ⟨fun y ↦ S.zeroSection y.1, S.continuous_zeroSection.comp continuous_subtype_val,
    fun y ↦ S.proj_zeroSection y.1⟩
/-- Multiplicative unit section `1` on `S.SectionOver Y`, given by restricting `S.oneSection` to
`Y`. -/
instance instOne (S : SheafSpace E X p) (Y : Set X) : One (S.SectionOver Y) where
  one := ⟨fun y ↦ S.oneSection y.1, S.continuous_oneSection.comp continuous_subtype_val,
    fun y ↦ S.proj_oneSection y.1⟩
/-- Top section `⊤` on `S.SectionOver Y`, coinciding with `1`. -/
instance instTop (S : SheafSpace E X p) (Y : Set X) : Top (S.SectionOver Y) where top := 1

section EvalOps
variable {S : SheafSpace E X p} {Y : Set X}

@[simp, grind =] theorem inf_apply (σ τ : S.SectionOver Y) (y : Y) :
    (σ ⊓ τ) y = S.fiberInf ⟨(σ y, τ y), (σ.proj_apply y).trans (τ.proj_apply y).symm⟩ := rfl
@[simp, grind =] theorem sup_apply (σ τ : S.SectionOver Y) (y : Y) :
    (σ ⊔ τ) y = S.fiberSup ⟨(σ y, τ y), (σ.proj_apply y).trans (τ.proj_apply y).symm⟩ := rfl
@[simp, grind =] theorem mul_apply (σ τ : S.SectionOver Y) (y : Y) :
    (σ * τ) y = S.fiberMul ⟨(σ y, τ y), (σ.proj_apply y).trans (τ.proj_apply y).symm⟩ := rfl
@[simp, grind =] theorem himp_apply (σ τ : S.SectionOver Y) (y : Y) :
    (σ ⇨ τ) y = S.fiberHImp ⟨(σ y, τ y), (σ.proj_apply y).trans (τ.proj_apply y).symm⟩ := rfl
@[simp, grind =] theorem bot_apply (y : Y) : (⊥ : S.SectionOver Y) y = S.zeroSection y.1 := rfl
@[simp, grind =] theorem one_apply (y : Y) : (1 : S.SectionOver Y) y = S.oneSection y.1 := rfl
@[simp, grind =] theorem top_apply (y : Y) : (⊤ : S.SectionOver Y) y = S.oneSection y.1 := rfl

@[simp, grind =] theorem evalStalk_inf (σ τ : S.SectionOver Y) (y : Y) :
    (σ ⊓ τ).evalStalk y = σ.evalStalk y ⊓ τ.evalStalk y :=
  Subtype.ext (S.fiberInf_stalk (σ.evalStalk y) (τ.evalStalk y))
@[simp, grind =] theorem evalStalk_sup (σ τ : S.SectionOver Y) (y : Y) :
    (σ ⊔ τ).evalStalk y = σ.evalStalk y ⊔ τ.evalStalk y :=
  Subtype.ext (S.fiberSup_stalk (σ.evalStalk y) (τ.evalStalk y))
@[simp, grind =] theorem evalStalk_mul (σ τ : S.SectionOver Y) (y : Y) :
    (σ * τ).evalStalk y = σ.evalStalk y * τ.evalStalk y :=
  Subtype.ext (S.fiberMul_stalk (σ.evalStalk y) (τ.evalStalk y))
@[simp, grind =] theorem evalStalk_himp (σ τ : S.SectionOver Y) (y : Y) :
    (σ ⇨ τ).evalStalk y = σ.evalStalk y ⇨ τ.evalStalk y :=
  Subtype.ext (S.fiberHImp_stalk (σ.evalStalk y) (τ.evalStalk y))
@[simp, grind =] theorem evalStalk_bot (y : Y) : (⊥ : S.SectionOver Y).evalStalk y = ⊥ := rfl
@[simp, grind =] theorem evalStalk_one (y : Y) : (1 : S.SectionOver Y).evalStalk y = 1 := rfl
@[simp, grind =] theorem evalStalk_top (y : Y) : (⊤ : S.SectionOver Y).evalStalk y = ⊤ :=
  Subtype.ext (S.coe_top_stalk y.1).symm
end EvalOps

/-- Pointwise bounded commutative residuated lattice structure on `S.SectionOver Y` (`Γ(Y, E)`). -/
instance instBoundedCommResiduatedLattice (S : SheafSpace E X p) (Y : Set X) :
    BoundedCommResiduatedLattice (S.SectionOver Y) :=
  boundedCommResiduatedLatticeOfInjective (SectionOver.evalStalk (S := S) (Y := Y))
    evalStalk_injective
    (fun σ τ ↦ funext (evalStalk_inf σ τ)) (fun σ τ ↦ funext (evalStalk_sup σ τ))
    (fun σ τ ↦ funext (evalStalk_mul σ τ)) (fun σ τ ↦ funext (evalStalk_himp σ τ))
    (funext evalStalk_bot) (funext evalStalk_one) rfl

section OrderAndPow
variable {S : SheafSpace E X p} {Y : Set X}
/-- Order comparison on `S.SectionOver Y` is pointwise comparison in every stalk `S.Stalk y.1`. -/
@[grind =] theorem le_iff_forall_evalStalk {σ τ : S.SectionOver Y} :
    σ ≤ τ ↔ ∀ y : Y, σ.evalStalk y ≤ τ.evalStalk y := Iff.rfl
@[simp, grind =] theorem evalStalk_pow (σ : S.SectionOver Y) (n : ℕ) (y : Y) :
    (σ ^ n).evalStalk y = σ.evalStalk y ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ, evalStalk_mul, ih]
end OrderAndPow
end SectionOver
end SectionOver

/-! ### Section 4: Continuous Global Sections (`Γ(X, E)`) and Restriction Morphisms -/

section GlobalSection
variable {E : Type u} {X : Type v} [TopologicalSpace E] [TopologicalSpace X] {p : E → X}

/-- A continuous global section `σ : X → E` of a sheaf space `S`, satisfying `p (σ x) = x` for
every `x : X`. The collection of all global sections forms `Γ(X, E)`. -/
structure GlobalSection (_S : SheafSpace E X p) where
  /-- The underlying map `X → E`. -/
  toFun : X → E
  /-- Continuity of the global section `X → E`. -/
  continuous_toFun : Continuous toFun
  /-- Section identity `p (toFun x) = x` for every `x : X`. -/
  proj_apply' : ∀ x : X, p (toFun x) = x

namespace GlobalSection
section Basic
variable {S : SheafSpace E X p}
/-- `FunLike` coercion viewing `S.GlobalSection` as functions `X → E`. -/
instance instFunLike : FunLike S.GlobalSection X E where
  coe := GlobalSection.toFun
  coe_injective | ⟨_, _, _⟩, ⟨_, _, _⟩, rfl => rfl
/-- `ContinuousMapClass` instance for `S.GlobalSection`. -/
instance instContinuousMapClass : ContinuousMapClass S.GlobalSection X E where
  map_continuous := GlobalSection.continuous_toFun
/-- Extensionality for global sections. -/
@[ext] theorem ext {σ τ : S.GlobalSection} (h : ∀ x : X, σ x = τ x) : σ = τ :=
  DFunLike.ext σ τ h
@[simp] theorem toFun_eq_coe (σ : S.GlobalSection) : σ.toFun = σ := rfl
@[simp, grind =] theorem coe_mk (f : X → E) (hf : Continuous f) (hp : ∀ x : X, p (f x) = x) :
    ⇑(GlobalSection.mk (p := p) (_S := S) f hf hp) = f := rfl
/-- Every bundled global section is continuous. -/
@[fun_prop] theorem continuous (σ : S.GlobalSection) : Continuous σ := σ.continuous_toFun
/-- Every global section `σ : S.GlobalSection` satisfies `p (σ x) = x`. -/
theorem proj_apply (σ : S.GlobalSection) (x : X) : p (σ x) = x := σ.proj_apply' x
/-- Composition identity `p ∘ σ = id` for any global section `σ`. -/
theorem comp_proj (σ : S.GlobalSection) : p ∘ σ = id := funext σ.proj_apply
/-- Every global section `σ : S.GlobalSection` is injective. -/
theorem injective (σ : S.GlobalSection) : Function.Injective σ :=
  Function.LeftInverse.injective σ.proj_apply
/-- Every global section of a sheaf space is an open embedding `X → E`. -/
theorem isOpenEmbedding (σ : S.GlobalSection) : Topology.IsOpenEmbedding σ :=
  S.isLocalHomeomorph_proj.isOpenEmbedding_section σ.continuous σ.proj_apply
/-- Every global section of a sheaf space is an open map `X → E`. -/
theorem isOpenMap (σ : S.GlobalSection) : IsOpenMap σ := σ.isOpenEmbedding.isOpenMap
/-- The range of every global section of a sheaf space is open in `E`. -/
theorem isOpen_range (σ : S.GlobalSection) : IsOpen (Set.range σ) := σ.isOpenEmbedding.isOpen_range
/-- The equalizer `{x : X | σ x = τ x}` of two global sections of a sheaf space is open in `X`. -/
theorem isOpen_eqLocus (σ τ : S.GlobalSection) : IsOpen {x : X | σ x = τ x} :=
  S.isLocalHomeomorph_proj.isOpen_eqLocus σ.continuous τ.continuous
    (σ.comp_proj.trans τ.comp_proj.symm)
/-- Evaluate a global section `σ : S.GlobalSection` at `x : X` in the stalk `S.Stalk x`. -/
def evalStalk (σ : S.GlobalSection) (x : X) : S.Stalk x := ⟨σ x, σ.proj_apply x⟩
/-- Definitional unfolding of `GlobalSection.evalStalk`. -/
theorem evalStalk_def (σ : S.GlobalSection) (x : X) :
    σ.evalStalk x = ⟨σ x, σ.proj_apply x⟩ := rfl
@[simp, grind =] theorem coe_evalStalk (σ : S.GlobalSection) (x : X) :
    ((σ.evalStalk x : S.Stalk x) : E) = σ x := rfl
/-- Two global sections are equal if their stalk values agree at every `x : X`. -/
theorem evalStalk_ext {σ τ : S.GlobalSection} (h : ∀ x : X, σ.evalStalk x = τ.evalStalk x) :
    σ = τ := ext fun x ↦ congrArg Subtype.val (h x)
/-- The stalk-evaluation map `GlobalSection.evalStalk` into `∀ x : X, S.Stalk x` is injective. -/
theorem evalStalk_injective :
    Function.Injective (GlobalSection.evalStalk : S.GlobalSection → ∀ x : X, S.Stalk x) :=
  fun _ _ h ↦ evalStalk_ext (congrFun h)
end Basic

/-- Lift a continuous fiberwise binary operation `op : FiberProd p → E` preserving `p` to a binary
operation on `S.GlobalSection`. -/
def liftBinary (S : SheafSpace E X p) (op : FiberProd p → E) (hop : Continuous op)
    (hproj : ∀ q : FiberProd p, p (op q) = p q.1.1) (σ τ : S.GlobalSection) : S.GlobalSection :=
  ⟨fun x ↦ op (FiberProd.lift σ τ (fun z ↦ (σ.proj_apply z).trans (τ.proj_apply z).symm) x),
    hop.comp (FiberProd.continuous_lift σ.continuous τ.continuous _),
    fun x ↦ (hproj _).trans (σ.proj_apply x)⟩
/-- Pointwise meet `⊓` on `S.GlobalSection`. -/
instance instMin (S : SheafSpace E X p) : Min S.GlobalSection where
  min := liftBinary S S.fiberInf S.continuous_fiberInf S.proj_fiberInf
/-- Pointwise join `⊔` on `S.GlobalSection`. -/
instance instMax (S : SheafSpace E X p) : Max S.GlobalSection where
  max := liftBinary S S.fiberSup S.continuous_fiberSup S.proj_fiberSup
/-- Pointwise monoidal multiplication `*` on `S.GlobalSection`. -/
instance instMul (S : SheafSpace E X p) : Mul S.GlobalSection where
  mul := liftBinary S S.fiberMul S.continuous_fiberMul S.proj_fiberMul
/-- Pointwise residual implication `⇨` on `S.GlobalSection`. -/
instance instHImp (S : SheafSpace E X p) : HImp S.GlobalSection where
  himp := liftBinary S S.fiberHImp S.continuous_fiberHImp S.proj_fiberHImp
/-- Bottom global section `⊥` of `S.GlobalSection`, given by `S.zeroSection`. -/
instance instBot (S : SheafSpace E X p) : Bot S.GlobalSection where
  bot := ⟨S.zeroSection, S.continuous_zeroSection, S.proj_zeroSection⟩
/-- Multiplicative unit global section `1` of `S.GlobalSection`, given by `S.oneSection`. -/
instance instOne (S : SheafSpace E X p) : One S.GlobalSection where
  one := ⟨S.oneSection, S.continuous_oneSection, S.proj_oneSection⟩
/-- Top global section `⊤` of `S.GlobalSection`, coinciding with `1`. -/
instance instTop (S : SheafSpace E X p) : Top S.GlobalSection where top := 1

section EvalOps
variable {S : SheafSpace E X p}
@[simp, grind =] theorem inf_apply (σ τ : S.GlobalSection) (x : X) :
    (σ ⊓ τ) x = S.fiberInf ⟨(σ x, τ x), (σ.proj_apply x).trans (τ.proj_apply x).symm⟩ := rfl
@[simp, grind =] theorem sup_apply (σ τ : S.GlobalSection) (x : X) :
    (σ ⊔ τ) x = S.fiberSup ⟨(σ x, τ x), (σ.proj_apply x).trans (τ.proj_apply x).symm⟩ := rfl
@[simp, grind =] theorem mul_apply (σ τ : S.GlobalSection) (x : X) :
    (σ * τ) x = S.fiberMul ⟨(σ x, τ x), (σ.proj_apply x).trans (τ.proj_apply x).symm⟩ := rfl
@[simp, grind =] theorem himp_apply (σ τ : S.GlobalSection) (x : X) :
    (σ ⇨ τ) x = S.fiberHImp ⟨(σ x, τ x), (σ.proj_apply x).trans (τ.proj_apply x).symm⟩ := rfl
@[simp, grind =] theorem bot_apply (x : X) : (⊥ : S.GlobalSection) x = S.zeroSection x := rfl
@[simp, grind =] theorem one_apply (x : X) : (1 : S.GlobalSection) x = S.oneSection x := rfl
@[simp, grind =] theorem top_apply (x : X) : (⊤ : S.GlobalSection) x = S.oneSection x := rfl
@[simp, grind =] theorem evalStalk_inf (σ τ : S.GlobalSection) (x : X) :
    (σ ⊓ τ).evalStalk x = σ.evalStalk x ⊓ τ.evalStalk x :=
  Subtype.ext (S.fiberInf_stalk (σ.evalStalk x) (τ.evalStalk x))
@[simp, grind =] theorem evalStalk_sup (σ τ : S.GlobalSection) (x : X) :
    (σ ⊔ τ).evalStalk x = σ.evalStalk x ⊔ τ.evalStalk x :=
  Subtype.ext (S.fiberSup_stalk (σ.evalStalk x) (τ.evalStalk x))
@[simp, grind =] theorem evalStalk_mul (σ τ : S.GlobalSection) (x : X) :
    (σ * τ).evalStalk x = σ.evalStalk x * τ.evalStalk x :=
  Subtype.ext (S.fiberMul_stalk (σ.evalStalk x) (τ.evalStalk x))
@[simp, grind =] theorem evalStalk_himp (σ τ : S.GlobalSection) (x : X) :
    (σ ⇨ τ).evalStalk x = σ.evalStalk x ⇨ τ.evalStalk x :=
  Subtype.ext (S.fiberHImp_stalk (σ.evalStalk x) (τ.evalStalk x))
@[simp, grind =] theorem evalStalk_bot (x : X) : (⊥ : S.GlobalSection).evalStalk x = ⊥ := rfl
@[simp, grind =] theorem evalStalk_one (x : X) : (1 : S.GlobalSection).evalStalk x = 1 := rfl
@[simp, grind =] theorem evalStalk_top (x : X) : (⊤ : S.GlobalSection).evalStalk x = ⊤ :=
  Subtype.ext (S.coe_top_stalk x).symm
end EvalOps

/-- Pointwise bounded commutative residuated lattice structure on `S.GlobalSection` (`Γ(X, E)`). -/
instance instBoundedCommResiduatedLattice (S : SheafSpace E X p) :
    BoundedCommResiduatedLattice S.GlobalSection :=
  boundedCommResiduatedLatticeOfInjective (GlobalSection.evalStalk (S := S)) evalStalk_injective
    (fun σ τ ↦ funext (evalStalk_inf σ τ)) (fun σ τ ↦ funext (evalStalk_sup σ τ))
    (fun σ τ ↦ funext (evalStalk_mul σ τ)) (fun σ τ ↦ funext (evalStalk_himp σ τ))
    (funext evalStalk_bot) (funext evalStalk_one) rfl

section OrderAndPow
variable {S : SheafSpace E X p}
/-- Order comparison on `S.GlobalSection` is pointwise comparison in every stalk `S.Stalk x`. -/
@[grind =] theorem le_iff_forall_evalStalk {σ τ : S.GlobalSection} :
    σ ≤ τ ↔ ∀ x : X, σ.evalStalk x ≤ τ.evalStalk x := Iff.rfl
@[simp, grind =] theorem evalStalk_pow (σ : S.GlobalSection) (n : ℕ) (x : X) :
    (σ ^ n).evalStalk x = σ.evalStalk x ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ, evalStalk_mul, ih]
end OrderAndPow
end GlobalSection

/-- Canonical equivalence between `S.GlobalSection` and `IsLocalHomeomorph.GlobalSection p`. -/
def toIsLocalHomeomorphGlobalSection (S : SheafSpace E X p) :
    S.GlobalSection ≃ IsLocalHomeomorph.GlobalSection p :=
  ⟨fun σ ↦ ⟨σ, σ.continuous, σ.proj_apply⟩, fun s ↦ ⟨s, s.continuous, s.proj_apply⟩,
    fun _ ↦ rfl, fun _ ↦ rfl⟩
/-- Definitional unfolding of `SheafSpace.toIsLocalHomeomorphGlobalSection`. -/
theorem toIsLocalHomeomorphGlobalSection_def (S : SheafSpace E X p) :
    S.toIsLocalHomeomorphGlobalSection =
      ⟨fun σ ↦ ⟨σ, σ.continuous, σ.proj_apply⟩, fun s ↦ ⟨s, s.continuous, s.proj_apply⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩ := rfl
@[simp, grind =] theorem toIsLocalHomeomorphGlobalSection_apply (S : SheafSpace E X p)
    (σ : S.GlobalSection) (x : X) : S.toIsLocalHomeomorphGlobalSection σ x = σ x := rfl
@[simp, grind =] theorem toIsLocalHomeomorphGlobalSection_symm_apply (S : SheafSpace E X p)
    (s : IsLocalHomeomorph.GlobalSection p) (x : X) :
    S.toIsLocalHomeomorphGlobalSection.symm s x = s x := rfl

/-- Restriction of global sections `Γ(X, E)` to sections `Γ(Y, E)` over any subset `Y ⊆ X` as a
residuated lattice morphism. -/
def restrict (S : SheafSpace E X p) (Y : Set X) :
    ResiduatedLatticeHom S.GlobalSection (S.SectionOver Y) :=
  ⟨fun σ ↦ ⟨fun y ↦ σ y.1, σ.continuous.comp continuous_subtype_val, fun y ↦ σ.proj_apply y.1⟩,
    fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, rfl, rfl⟩
/-- Definitional unfolding of `SheafSpace.restrict`. -/
theorem restrict_def (S : SheafSpace E X p) (Y : Set X) :
    S.restrict Y = ⟨fun σ ↦ ⟨fun y ↦ σ y.1, σ.continuous.comp continuous_subtype_val,
      fun y ↦ σ.proj_apply y.1⟩, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl,
      rfl, rfl⟩ := rfl
@[simp, grind =] theorem restrict_apply (S : SheafSpace E X p) (Y : Set X) (σ : S.GlobalSection)
    (y : Y) : S.restrict Y σ y = σ y.1 := rfl
@[simp, grind =] theorem evalStalk_restrict (S : SheafSpace E X p) (Y : Set X)
    (σ : S.GlobalSection) (y : Y) : (S.restrict Y σ).evalStalk y = σ.evalStalk y.1 := rfl

/-- Canonical residuated lattice isomorphism `Γ(X, E) ≃ Γ(Set.univ, E)` between global sections and
sections over `Set.univ : Set X`. -/
def globalSectionEquivSectionOverUniv (S : SheafSpace E X p) :
    ResiduatedLatticeEquiv S.GlobalSection (S.SectionOver Set.univ) where
  toEquiv := ⟨S.restrict Set.univ, fun τ ↦ ⟨fun x ↦ τ ⟨x, Set.mem_univ x⟩,
    τ.continuous.comp (continuous_id.subtype_mk fun x ↦ Set.mem_univ x),
    fun x ↦ τ.proj_apply ⟨x, Set.mem_univ x⟩⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  __ := S.restrict Set.univ
@[simp, grind =] theorem globalSectionEquivSectionOverUniv_apply (S : SheafSpace E X p)
    (σ : S.GlobalSection) (y : (Set.univ : Set X)) :
    S.globalSectionEquivSectionOverUniv σ y = σ y.1 := rfl
@[simp, grind =] theorem globalSectionEquivSectionOverUniv_symm_apply (S : SheafSpace E X p)
    (τ : S.SectionOver Set.univ) (x : X) :
    S.globalSectionEquivSectionOverUniv.symm τ x = τ ⟨x, Set.mem_univ x⟩ := rfl
@[simp, grind =] theorem toResiduatedLatticeHom_globalSectionEquivSectionOverUniv
    (S : SheafSpace E X p) :
    S.globalSectionEquivSectionOverUniv.toResiduatedLatticeHom = S.restrict Set.univ := rfl
end GlobalSection

/-! ### Section 5: Stalk Evaluation Morphisms and Sheaf Representations -/

section EvaluationAndRepresentation
variable {E : Type u} {X : Type v} [TopologicalSpace E] [TopologicalSpace X] {p : E → X}

/-- Stalk evaluation morphism `p_x : Γ(X, E) → E_x` sending each global section `σ` to its value
`σ.evalStalk x` in the stalk `S.Stalk x`. -/
def evalStalkHom (S : SheafSpace E X p) (x : X) :
    ResiduatedLatticeHom S.GlobalSection (S.Stalk x) :=
  ⟨fun σ ↦ σ.evalStalk x, fun σ τ ↦ GlobalSection.evalStalk_inf σ τ x,
    fun σ τ ↦ GlobalSection.evalStalk_sup σ τ x, fun σ τ ↦ GlobalSection.evalStalk_mul σ τ x,
    fun σ τ ↦ GlobalSection.evalStalk_himp σ τ x, GlobalSection.evalStalk_bot x,
    GlobalSection.evalStalk_one x⟩
/-- Definitional unfolding of `SheafSpace.evalStalkHom`. -/
theorem evalStalkHom_def (S : SheafSpace E X p) (x : X) :
    S.evalStalkHom x = ⟨fun σ ↦ σ.evalStalk x, fun σ τ ↦ GlobalSection.evalStalk_inf σ τ x,
      fun σ τ ↦ GlobalSection.evalStalk_sup σ τ x, fun σ τ ↦ GlobalSection.evalStalk_mul σ τ x,
      fun σ τ ↦ GlobalSection.evalStalk_himp σ τ x, GlobalSection.evalStalk_bot x,
      GlobalSection.evalStalk_one x⟩ := rfl
@[simp, grind =] theorem evalStalkHom_apply (S : SheafSpace E X p) (x : X) (σ : S.GlobalSection) :
    S.evalStalkHom x σ = σ.evalStalk x := rfl
/-- Coercing `S.evalStalkHom x σ` to the total space `E` recovers `σ x`. -/
@[grind =] theorem coe_evalStalkHom_apply (S : SheafSpace E X p) (x : X) (σ : S.GlobalSection) :
    ((S.evalStalkHom x σ : S.Stalk x) : E) = σ x := rfl

/-- Local section stalk evaluation morphism `Γ(Y, E) → E_{y.1}` sending `σ : S.SectionOver Y` to
`σ.evalStalk y` at `y : Y`. -/
def evalSectionOverHom (S : SheafSpace E X p) (Y : Set X) (y : Y) :
    ResiduatedLatticeHom (S.SectionOver Y) (S.Stalk y.1) :=
  ⟨fun σ ↦ σ.evalStalk y, fun σ τ ↦ SectionOver.evalStalk_inf σ τ y,
    fun σ τ ↦ SectionOver.evalStalk_sup σ τ y, fun σ τ ↦ SectionOver.evalStalk_mul σ τ y,
    fun σ τ ↦ SectionOver.evalStalk_himp σ τ y, SectionOver.evalStalk_bot y,
    SectionOver.evalStalk_one y⟩
/-- Definitional unfolding of `SheafSpace.evalSectionOverHom`. -/
theorem evalSectionOverHom_def (S : SheafSpace E X p) (Y : Set X) (y : Y) :
    S.evalSectionOverHom Y y = ⟨fun σ ↦ σ.evalStalk y,
      fun σ τ ↦ SectionOver.evalStalk_inf σ τ y, fun σ τ ↦ SectionOver.evalStalk_sup σ τ y,
      fun σ τ ↦ SectionOver.evalStalk_mul σ τ y, fun σ τ ↦ SectionOver.evalStalk_himp σ τ y,
      SectionOver.evalStalk_bot y, SectionOver.evalStalk_one y⟩ := rfl
@[simp, grind =] theorem evalSectionOverHom_apply (S : SheafSpace E X p) (Y : Set X) (y : Y)
    (σ : S.SectionOver Y) : S.evalSectionOverHom Y y σ = σ.evalStalk y := rfl
/-- Coercing `S.evalSectionOverHom Y y σ` to `E` recovers `σ y`. -/
@[grind =] theorem coe_evalSectionOverHom_apply (S : SheafSpace E X p) (Y : Set X) (y : Y)
    (σ : S.SectionOver Y) : ((S.evalSectionOverHom Y y σ : S.Stalk y.1) : E) = σ y := rfl
@[simp, grind =] theorem evalSectionOverHom_comp_restrict (S : SheafSpace E X p) (Y : Set X)
    (y : Y) : (S.evalSectionOverHom Y y).comp (S.restrict Y) = S.evalStalkHom y.1 := rfl

/-- Product stalk-evaluation morphism `Γ(X, E) → ∀ x : X, S.Stalk x` embedding global sections into
the direct product of all stalks. -/
def evalStalkPiHom (S : SheafSpace E X p) :
    ResiduatedLatticeHom S.GlobalSection (∀ x : X, S.Stalk x) :=
  ResiduatedLatticeHom.pi S.evalStalkHom
@[simp, grind =] theorem evalStalkPiHom_apply (S : SheafSpace E X p) (σ : S.GlobalSection)
    (x : X) : S.evalStalkPiHom σ x = σ.evalStalk x := rfl
/-- The product stalk-evaluation morphism `Γ(X, E) → ∀ x : X, S.Stalk x` is injective. -/
theorem injective_evalStalkPiHom (S : SheafSpace E X p) :
    Function.Injective S.evalStalkPiHom := GlobalSection.evalStalk_injective

/-- A residuated lattice morphism `φ : L → S.GlobalSection` is a sheaf representation of `L` in the
sheaf space `S` if `φ` is injective. -/
def IsSheafRepresentation {L : Type w} [BoundedCommResiduatedLattice L]
    (S : SheafSpace E X p) (φ : ResiduatedLatticeHom L S.GlobalSection) : Prop :=
  Function.Injective φ
/-- Definitional unfolding of `SheafSpace.IsSheafRepresentation`. -/
theorem isSheafRepresentation_def {L : Type w} [BoundedCommResiduatedLattice L]
    (S : SheafSpace E X p) (φ : ResiduatedLatticeHom L S.GlobalSection) :
    S.IsSheafRepresentation φ = Function.Injective φ := rfl
@[simp, grind =] theorem isSheafRepresentation_iff {L : Type w} [BoundedCommResiduatedLattice L]
    (S : SheafSpace E X p) (φ : ResiduatedLatticeHom L S.GlobalSection) :
    S.IsSheafRepresentation φ ↔ Function.Injective φ := Iff.rfl

/-- Stalkwise separation characterization of `IsSheafRepresentation`: `φ : L → S.GlobalSection` is
a sheaf representation if and only if stalkwise equality at every `x : X` implies equality in
`L`. -/
theorem isSheafRepresentation_iff_forall_evalStalk {L : Type w} [BoundedCommResiduatedLattice L]
    (S : SheafSpace E X p) (φ : ResiduatedLatticeHom L S.GlobalSection) :
    S.IsSheafRepresentation φ ↔
      ∀ ⦃a b : L⦄, (∀ x : X, (φ a).evalStalk x = (φ b).evalStalk x) → a = b := by
  refine ⟨fun hφ a b hab ↦ hφ (GlobalSection.evalStalk_ext hab), fun hsep a b hab ↦ ?_⟩
  exact hsep fun x ↦ congrArg (fun σ ↦ σ.evalStalk x) hab

/-- Kernel-of-stalks characterization of `IsSheafRepresentation`: `φ : L → S.GlobalSection` is a
sheaf representation if and only if every element `a : L` mapped to `1` in every stalk `S.Stalk x`
equals `1`. -/
theorem isSheafRepresentation_iff_eq_one_of_forall_evalStalkHom
    {L : Type w} [BoundedCommResiduatedLattice L]
    (S : SheafSpace E X p) (φ : ResiduatedLatticeHom L S.GlobalSection) :
    S.IsSheafRepresentation φ ↔
      ∀ a : L, (∀ x : X, S.evalStalkHom x (φ a) = 1) → a = 1 := by
  rw [isSheafRepresentation_iff_forall_evalStalk]
  refine ⟨fun h a ha ↦ h (b := 1) fun x ↦ by simpa using ha x, fun h a b hab ↦ ?_⟩
  apply biresid_eq_one_iff.mp (h _ fun x ↦ ?_)
  have hx : (φ a).evalStalk x = (φ b).evalStalk x := hab x
  simp [hx]
end EvaluationAndRepresentation
end SheafSpace
end FiberProdAndSheafSpace

/-- Bundled sheaf representation of a bounded commutative residuated lattice `L`, packaging a total
space `TotalSpace`, a base space `BaseSpace`, a projection `proj : TotalSpace → BaseSpace`, a sheaf
space structure `sheafSpace` on `proj`, and an injective residuated lattice morphism
`toHom : L → sheafSpace.GlobalSection`. -/
structure SheafRepresentation.{u, v, w} (L : Type w) [BoundedCommResiduatedLattice L] where
  /-- Total space `E` of the sheaf representation. -/
  TotalSpace : Type u
  /-- Base space `X` of the sheaf representation. -/
  BaseSpace : Type v
  /-- Topology on `TotalSpace`. -/
  [instTopTotal : TopologicalSpace TotalSpace]
  /-- Topology on `BaseSpace`. -/
  [instTopBase : TopologicalSpace BaseSpace]
  /-- Projection `p : TotalSpace → BaseSpace`. -/
  proj : TotalSpace → BaseSpace
  /-- Sheaf space structure on `(TotalSpace, proj, BaseSpace)`. -/
  sheafSpace : SheafSpace TotalSpace BaseSpace proj
  /-- Representing residuated lattice morphism `L → Γ(BaseSpace, TotalSpace)`. -/
  toHom : ResiduatedLatticeHom L sheafSpace.GlobalSection
  /-- Injectivity of `toHom`. -/
  injective_toHom : Function.Injective toHom

/-- Canonical `TopologicalSpace` instance on `R.TotalSpace`. -/
instance SheafRepresentation.instTopologicalSpaceTotalSpace.{u, v, w} {L : Type w}
    [BoundedCommResiduatedLattice L] (R : SheafRepresentation.{u, v, w} L) :
    TopologicalSpace R.TotalSpace := R.instTopTotal

/-- Canonical `TopologicalSpace` instance on `R.BaseSpace`. -/
instance SheafRepresentation.instTopologicalSpaceBaseSpace.{u, v, w} {L : Type w}
    [BoundedCommResiduatedLattice L] (R : SheafRepresentation.{u, v, w} L) :
    TopologicalSpace R.BaseSpace := R.instTopBase

namespace SheafRepresentation
universe u v w
variable {L : Type w} [BoundedCommResiduatedLattice L]

/-- Every bundled `SheafRepresentation L` satisfies `SheafSpace.IsSheafRepresentation`. -/
theorem isSheafRepresentation (R : SheafRepresentation.{u, v, w} L) :
    R.sheafSpace.IsSheafRepresentation R.toHom := R.injective_toHom

/-- Composite stalk representation morphism `L → R.sheafSpace.Stalk x` at a base point `x`. -/
def stalkHom (R : SheafRepresentation.{u, v, w} L) (x : R.BaseSpace) :
    ResiduatedLatticeHom L (R.sheafSpace.Stalk x) :=
  (R.sheafSpace.evalStalkHom x).comp R.toHom
@[simp, grind =] theorem stalkHom_apply (R : SheafRepresentation.{u, v, w} L) (x : R.BaseSpace)
    (a : L) : R.stalkHom x a = (R.toHom a).evalStalk x := rfl
end SheafRepresentation

/-! ### Section 6: Concrete Constant-Sheaf Benchmark (`X × L → X`) -/

section ConstantSheafBenchmark
universe u v
namespace SheafSpace
/-- For any topological space `X` and discrete space `L`, the first projection
`Prod.fst : X × L → X` is a local homeomorphism. -/
theorem isLocalHomeomorph_prod_fst (X : Type v) (L : Type u)
    [TopologicalSpace X] [TopologicalSpace L] [DiscreteTopology L] :
    IsLocalHomeomorph (Prod.fst : X × L → X) := by
  rw [isLocalHomeomorph_iff_isOpenEmbedding_restrict]
  intro ⟨x, a⟩
  let S : Set (X × L) := Set.univ ×ˢ {a}
  refine ⟨S, (isOpen_univ.prod (isOpen_discrete {a})).mem_nhds ⟨Set.mem_univ x, rfl⟩, ?_⟩
  exact (Homeomorph.mk ⟨fun z : S ↦ z.1.1, fun y ↦ ⟨(y, a), ⟨Set.mem_univ y, rfl⟩⟩,
    fun ⟨⟨_, _⟩, ⟨_, ha'⟩⟩ ↦ Subtype.ext (Prod.ext rfl ha'.symm), fun _ ↦ rfl⟩
    (continuous_fst.comp continuous_subtype_val)
    ((continuous_id.prodMk continuous_const).subtype_mk _)).isOpenEmbedding

/-- Canonical bijection between the stalk `(Prod.fst : X × L → X) ⁻¹' {x}` over `x : X` and `L`. -/
def constantStalkEquiv (X : Type v) (L : Type u) (x : X) :
    ((Prod.fst : X × L → X) ⁻¹' ({x} : Set X)) ≃ L :=
  ⟨fun e ↦ e.1.2, fun a ↦ ⟨(x, a), rfl⟩,
    fun ⟨⟨_, _⟩, hx⟩ ↦ Subtype.ext (Prod.ext hx.symm rfl), fun _ ↦ rfl⟩
@[simp, grind =] theorem constantStalkEquiv_apply (X : Type v) (L : Type u) (x : X)
    (e : (Prod.fst : X × L → X) ⁻¹' ({x} : Set X)) :
    constantStalkEquiv X L x e = e.1.2 := rfl
@[simp, grind =] theorem constantStalkEquiv_symm_apply (X : Type v) (L : Type u) (x : X) (a : L) :
    ((constantStalkEquiv X L x).symm a).1 = (x, a) := rfl

/-- Stalk `BoundedCommResiduatedLattice` structure on `(Prod.fst : X × L → X) ⁻¹' {x}` transported
from `L` via `constantStalkEquiv X L x`. -/
@[instance_reducible]
def constantStalkInst (X : Type v) (L : Type u) [BoundedCommResiduatedLattice L] (x : X) :
    BoundedCommResiduatedLattice ((Prod.fst : X × L → X) ⁻¹' ({x} : Set X)) :=
  boundedCommResiduatedLatticeOfEquiv (constantStalkEquiv X L x)

/-- Constant sheaf space `X × L → X` over a topological space `X` with discrete bounded commutative
residuated lattice fiber `L`. -/
def constant (X : Type v) (L : Type u)
    [TopologicalSpace X] [TopologicalSpace L] [DiscreteTopology L]
    [BoundedCommResiduatedLattice L] : SheafSpace (X × L) X Prod.fst :=
  have hop (op : L → L → L) :
      Continuous (fun q : FiberProd (Prod.fst : X × L → X) ↦ (q.1.1.1, op q.1.1.2 q.1.2.2)) :=
    (continuous_fst.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      ((continuous_of_discreteTopology (f := fun z : L × L ↦ op z.1 z.2)).comp
        ((continuous_snd.comp (continuous_fst.comp continuous_subtype_val)).prodMk
          (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))))
  mkOfStalk (isLocalHomeomorph_prod_fst X L) (constantStalkInst X L)
    (hop (· ⊓ ·)) (hop (· ⊔ ·)) (hop (· * ·)) (hop (· ⇨ ·))
    (continuous_id.prodMk continuous_const) (continuous_id.prodMk continuous_const)

/-- Constant-section morphism `L → (SheafSpace.constant X L).GlobalSection` sending `a : L` to the
constant section `x ↦ (x, a)`. -/
def constantSectionHom (X : Type v) (L : Type u)
    [TopologicalSpace X] [TopologicalSpace L] [DiscreteTopology L]
    [BoundedCommResiduatedLattice L] :
    ResiduatedLatticeHom L (constant X L).GlobalSection :=
  ⟨fun a ↦ ⟨fun x ↦ (x, a), continuous_id.prodMk continuous_const, fun _ ↦ rfl⟩,
    fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, rfl, rfl⟩
@[simp, grind =] theorem constantSectionHom_apply (X : Type v) (L : Type u)
    [TopologicalSpace X] [TopologicalSpace L] [DiscreteTopology L]
    [BoundedCommResiduatedLattice L] (a : L) (x : X) :
    constantSectionHom X L a x = (x, a) := rfl

/-- Over any nonempty topological space `X`, the constant-section morphism
`constantSectionHom X L : L → (SheafSpace.constant X L).GlobalSection` is injective, hence a sheaf
representation of `L`. -/
theorem isSheafRepresentation_constantSectionHom (X : Type v) (L : Type u)
    [TopologicalSpace X] [Nonempty X] [TopologicalSpace L] [DiscreteTopology L]
    [BoundedCommResiduatedLattice L] :
    (constant X L).IsSheafRepresentation (constantSectionHom X L) := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  intro a b hab
  exact (Prod.mk.inj (DFunLike.congr_fun hab x₀ : (x₀, a) = (x₀, b))).2

/-- Negative sharpness benchmark: over an empty base space `X`, `constantSectionHom X L` is not a
sheaf representation for any nontrivial bounded commutative residuated lattice `L`. -/
theorem not_isSheafRepresentation_constantSectionHom (X : Type v) (L : Type u)
    [TopologicalSpace X] [IsEmpty X] [TopologicalSpace L] [DiscreteTopology L]
    [BoundedCommResiduatedLattice L] [Nontrivial L] :
    ¬ (constant X L).IsSheafRepresentation (constantSectionHom X L) := by
  intro hinj
  obtain ⟨a, b, hab⟩ := exists_pair_ne L
  exact hab (hinj (GlobalSection.ext fun x ↦ IsEmpty.elim ‹IsEmpty X› x))
end SheafSpace

/-- Canonical constant `SheafRepresentation L` over any nonempty topological space `X` with fiber
`L` carrying the discrete topology. -/
def SheafRepresentation.constant (X : Type v) (L : Type u)
    [TopologicalSpace X] [Nonempty X] [TopologicalSpace L] [DiscreteTopology L]
    [BoundedCommResiduatedLattice L] : SheafRepresentation.{max v u, v, u} L where
  TotalSpace := X × L
  BaseSpace := X
  proj := Prod.fst
  sheafSpace := SheafSpace.constant X L
  toHom := SheafSpace.constantSectionHom X L
  injective_toHom := SheafSpace.isSheafRepresentation_constantSectionHom X L
end ConstantSheafBenchmark
end Papers.arxiv_2211_15922
