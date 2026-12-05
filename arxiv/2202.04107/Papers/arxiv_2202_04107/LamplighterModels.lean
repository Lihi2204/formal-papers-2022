module

public import PaperLib.GroupTheory.Geometric.WreathProduct.Basic
public import Mathlib.Data.Finsupp.Basic

/-!
# Semidirect Products and Lamplighter Group Models

This module formalizes Sections 9.1–9.5 and 10.1–10.19 of Jānis Buls, *The Lamplighter Group*
(`arXiv:2202.04107v1`, `CC0 1.0` public-domain source). It develops internal and external
semidirect products, the symmetric-difference group on subsets, finite integer-subset shifts and
negations, the lamplighter group models `LamplighterL2` ($L_2$), `LamplighterL2Bar` ($L_{\bar 2}$),
`LamplighterL2Prime` ($L'_2$), their opposite groups `LamplighterL2A` ($L_2^a$),
`LamplighterL2BarA` ($L_{\bar 2}^a$), `LamplighterL2DoublePrime` ($L''_2$), anti-isomorphisms and
mutual group isomorphisms, and the canonical isomorphism between `LamplighterL2A` and the standard
restricted wreath product `StandardRestrictedWreathProduct (Multiplicative (ZMod 2))
(Multiplicative ℤ)`.

## Main declarations

- `Subgroup.IsInternalSemidirectProduct`, `Subgroup.isInternalSemidirectProduct_def`,
  `Subgroup.isInternalSemidirectProduct_iff`,
  `Subgroup.isInternalSemidirectProduct_iff_sup_eq_top`, `Subgroup.conjAutOfNormal`,
  `Subgroup.IsInternalSemidirectProduct.conjHom`,
  `Subgroup.IsInternalSemidirectProduct.semidirectProductMulEquiv`.
- `MulEquiv.conjMulAut`, `SemidirectProduct.congrAction`,
  `SemidirectProduct.congrOfMulEquiv`, `SemidirectProduct.exists_mulEquiv_of_mulEquiv`.
- `SymmDiffSet`, `SymmDiffSet.instAddCommGroup`, `SymmDiffSet.symmDiff_left_cancel`.
- `Finset.intShift`, `Finset.intNeg`, `Finset.inter_intShift`, `Finset.sdiff_intShift`,
  `Finset.symmDiff_intShift`, `Finset.intShift_intShift`, `Finset.intNeg_intShift_neg`.
- `LamplighterL2`, `LamplighterL2.instGroup`, `LamplighterL2.exists_mul_ne_mul`,
  `LamplighterL2Bar`, `LamplighterL2Bar.instGroup`, `lamplighterL2MulEquivBar`.
- `LamplighterL2Prime`, `LamplighterL2Prime.instGroup`, `lamplighterL2PrimeMulEquivL2`,
  `LamplighterL2Prime.lampSubgroup`, `LamplighterL2Prime.posSubgroup`,
  `LamplighterL2Prime.instNormalLampSubgroup`, `LamplighterL2Prime.isInternalSemidirectProduct`.
- `Group.IsMulAntiIso`, `Group.isMulAntiIso_def`, `Group.isMulAntiIso_iff`,
  `Group.isMulAntiIso_op`.
- `LamplighterL2A`, `LamplighterL2A.mk`, `LamplighterL2A.mk_mul_mk`,
  `isMulAntiIso_lamplighterL2_to_L2A`, `LamplighterL2BarA`, `LamplighterL2BarA.mk`,
  `LamplighterL2BarA.mk_mul_mk`, `isMulAntiIso_lamplighterL2Bar_to_L2BarA`,
  `lamplighterL2BarAMulEquivL2A`, `LamplighterL2DoublePrime`, `LamplighterL2DoublePrime.mk`,
  `LamplighterL2DoublePrime.mk_mul_mk`, `isMulAntiIso_lamplighterL2Prime_to_doublePrime`,
  `lamplighterL2DoublePrimeMulEquivL2A`, `lamplighterL2DoublePrimeMulEquivL2BarA`,
  `lamplighterL2AMulEquivStandardWreath`.

## Source correspondence

All anchors refer to `Lakturi_21.tex` (`arXiv:2202.04107v1`):

- Definition 9.1 (`\label{def9.1}`): `Subgroup.IsInternalSemidirectProduct`,
  `Subgroup.isInternalSemidirectProduct_def`, `Subgroup.isInternalSemidirectProduct_iff`,
  `Subgroup.isInternalSemidirectProduct_iff_sup_eq_top`.
- Lemma 9.2: `Subgroup.conjAutOfNormal`, `Subgroup.coe_conjAutOfNormal_apply`.
- Theorem 9.3 (`\label{teor9.3}`): `Subgroup.IsInternalSemidirectProduct.conjHom`,
  `Subgroup.IsInternalSemidirectProduct.coe_conjHom_apply`,
  `Subgroup.IsInternalSemidirectProduct.semidirectProductMulEquiv`,
  `Subgroup.IsInternalSemidirectProduct.semidirectProductMulEquiv_apply`.
- Lemma 9.4: `MulEquiv.conjMulAut`, `MulEquiv.conjMulAut_apply`.
- Proposition 9.5 (`\label{prop9.5}`): `SemidirectProduct.congrAction`,
  `SemidirectProduct.congrOfMulEquiv`, `SemidirectProduct.exists_mulEquiv_of_mulEquiv`.
- Proposition 10.1 (`\label{a5.18.1}`): `SymmDiffSet`, `SymmDiffSet.instAddCommGroup`,
  `SymmDiffSet.multiplicative_mul_carrier`.
- Corollary 10.2: `SymmDiffSet.symmDiff_left_cancel`.
- Lemma 10.3: `Finset.intShift`, `Finset.inter_intShift`, `Finset.sdiff_intShift`.
- Corollary 10.4 (`\label{s5.18.4}`): `Finset.symmDiff_intShift`.
- Lemma 10.5 (`\label{l5.18.5}`): `Finset.intShift_intShift`.
- Proposition 10.6: `LamplighterL2`, `LamplighterL2.instGroup`.
- Proposition 10.7: `LamplighterL2.exists_mul_ne_mul`.
- Proposition 10.8: `LamplighterL2Bar`, `LamplighterL2Bar.instGroup`.
- Lemma 10.9: `Finset.intNeg`, `Finset.intNeg_intShift_neg`.
- Proposition 10.10: `lamplighterL2MulEquivBar`.
- Proposition 10.11: `LamplighterL2Prime`, `LamplighterL2Prime.instGroup`.
- Proposition 10.12: `lamplighterL2PrimeMulEquivL2`.
- Proposition 10.13 (`\label{prop10.10}`): `LamplighterL2Prime.lampSubgroup`,
  `LamplighterL2Prime.posSubgroup`, `LamplighterL2Prime.instNormalLampSubgroup`.
- Proposition 10.14: `LamplighterL2Prime.isInternalSemidirectProduct`.
- Proposition 10.15: `Group.IsMulAntiIso`, `Group.isMulAntiIso_op`.
- Corollary 10.16 & Definition 10.17: `LamplighterL2A`, `LamplighterL2A.mk`,
  `LamplighterL2A.mk_mul_mk`, `isMulAntiIso_lamplighterL2_to_L2A`.
- Corollary 10.18: `LamplighterL2BarA`, `LamplighterL2BarA.mk`, `LamplighterL2BarA.mk_mul_mk`,
  `isMulAntiIso_lamplighterL2Bar_to_L2BarA`, `lamplighterL2BarAMulEquivL2A`.
- Corollary 10.19 (`\label{c10.14}`): `LamplighterL2DoublePrime`, `LamplighterL2DoublePrime.mk`,
  `LamplighterL2DoublePrime.mk_mul_mk`, `isMulAntiIso_lamplighterL2Prime_to_doublePrime`,
  `lamplighterL2DoublePrimeMulEquivL2A`, `lamplighterL2DoublePrimeMulEquivL2BarA`.
- Canonical wreath-product identification: `lamplighterL2AMulEquivStandardWreath`.
-/

@[expose] public section

open scoped Pointwise

namespace Papers.arxiv_2202_04107

/-! ### 1. Internal and External Semidirect Products -/

namespace Subgroup

section InternalSemidirectProduct

variable {G : Type*} [Group G]

/-- Internal semidirect product condition for subgroups `N` and `H` of `G`: trivial
intersection `N ⊓ H = ⊥`, full product `(N : Set G) * (H : Set G) = Set.univ`, and normality of
`N`. -/
def IsInternalSemidirectProduct (N H : Subgroup G) : Prop :=
  N ⊓ H = ⊥ ∧ (N : Set G) * (H : Set G) = Set.univ ∧ N.Normal

/-- Definitional characterization of `Subgroup.IsInternalSemidirectProduct`. -/
theorem isInternalSemidirectProduct_def (N H : Subgroup G) :
    IsInternalSemidirectProduct N H =
      (N ⊓ H = ⊥ ∧ (N : Set G) * (H : Set G) = Set.univ ∧ N.Normal) := rfl

/-- Characterization of `Subgroup.IsInternalSemidirectProduct`. -/
@[simp, grind =]
theorem isInternalSemidirectProduct_iff (N H : Subgroup G) :
    IsInternalSemidirectProduct N H ↔
      N ⊓ H = ⊥ ∧ (N : Set G) * (H : Set G) = Set.univ ∧ N.Normal := Iff.rfl

/-- Equivalent join characterization of `Subgroup.IsInternalSemidirectProduct`: `N ⊓ H = ⊥`,
`N ⊔ H = ⊤`, and `N.Normal`. -/
theorem isInternalSemidirectProduct_iff_sup_eq_top {N H : Subgroup G} :
    IsInternalSemidirectProduct N H ↔ N ⊓ H = ⊥ ∧ N ⊔ H = ⊤ ∧ N.Normal := by
  rw [isInternalSemidirectProduct_iff]
  refine and_congr_right fun _ ↦ ⟨fun ⟨hmul, hN⟩ ↦ ⟨?_, hN⟩, fun ⟨hsup, hN⟩ ↦ ⟨?_, hN⟩⟩
  · rw [← SetLike.coe_set_eq, Subgroup.coe_top, @Subgroup.normal_mul G _ N H hN, hmul]
  · rw [← @Subgroup.normal_mul G _ N H hN, hsup, Subgroup.coe_top]

namespace IsInternalSemidirectProduct

/-- Trivial intersection `N ⊓ H = ⊥` from `IsInternalSemidirectProduct N H`. -/
theorem inf_eq_bot {N H : Subgroup G} (h : IsInternalSemidirectProduct N H) : N ⊓ H = ⊥ :=
  h.1

/-- Full setwise product `(N : Set G) * (H : Set G) = Set.univ` from
`IsInternalSemidirectProduct N H`. -/
theorem mul_eq_univ {N H : Subgroup G} (h : IsInternalSemidirectProduct N H) :
    (N : Set G) * (H : Set G) = Set.univ :=
  h.2.1

/-- Normality of `N` from `IsInternalSemidirectProduct N H`. -/
theorem normal {N H : Subgroup G} (h : IsInternalSemidirectProduct N H) : N.Normal :=
  h.2.2

/-- Join `N ⊔ H = ⊤` from `IsInternalSemidirectProduct N H`. -/
theorem sup_eq_top {N H : Subgroup G} (h : IsInternalSemidirectProduct N H) : N ⊔ H = ⊤ :=
  (isInternalSemidirectProduct_iff_sup_eq_top.1 h).2.1

/-- Disjointness of `N` and `H` from `IsInternalSemidirectProduct N H`. -/
theorem disjoint {N H : Subgroup G} (h : IsInternalSemidirectProduct N H) : Disjoint N H :=
  disjoint_iff.2 h.inf_eq_bot

/-- Complementarity `N.IsComplement' H` from `IsInternalSemidirectProduct N H`. -/
theorem isComplement' {N H : Subgroup G} (h : IsInternalSemidirectProduct N H) :
    N.IsComplement' H :=
  Subgroup.isComplement'_of_disjoint_and_mul_eq_univ h.disjoint h.mul_eq_univ

end IsInternalSemidirectProduct

/-- Conjugation by `h : G` on a normal subgroup `N` as an automorphism `MulAut N`. -/
def conjAutOfNormal (N : Subgroup G) [N.Normal] (h : G) : MulAut N :=
  MulAut.conjNormal h

/-- Definitional formula for `Subgroup.conjAutOfNormal`. -/
theorem conjAutOfNormal_def (N : Subgroup G) [N.Normal] (h : G) :
    conjAutOfNormal N h = MulAut.conjNormal h := rfl

/-- Evaluation of `Subgroup.conjAutOfNormal N h` inside the ambient group `G`. -/
@[simp, grind =]
theorem coe_conjAutOfNormal_apply (N : Subgroup G) [N.Normal] (h : G) (x : N) :
    (conjAutOfNormal N h x : G) = h * x * h⁻¹ := rfl

namespace IsInternalSemidirectProduct

/-- The conjugation action homomorphism `H →* MulAut N` induced by an internal semidirect
product decomposition `IsInternalSemidirectProduct N H`. -/
def conjHom {N H : Subgroup G} (h : IsInternalSemidirectProduct N H) : H →* MulAut N :=
  (@MulAut.conjNormal G _ N h.2.2).comp H.subtype

/-- Definitional formula for `IsInternalSemidirectProduct.conjHom`. -/
theorem conjHom_def {N H : Subgroup G} (h : IsInternalSemidirectProduct N H) (k : H) :
    h.conjHom k = @MulAut.conjNormal G _ N h.2.2 (k : G) := rfl

/-- Evaluation of `IsInternalSemidirectProduct.conjHom` inside the ambient group `G`. -/
@[simp, grind =]
theorem coe_conjHom_apply {N H : Subgroup G} (h : IsInternalSemidirectProduct N H)
    (k : H) (n : N) : (h.conjHom k n : G) = (k : G) * (n : G) * (k : G)⁻¹ := rfl

/-- The canonical group isomorphism `N ⋊[h.conjHom] H ≃* G` from an internal semidirect product
decomposition `IsInternalSemidirectProduct N H`. -/
noncomputable def semidirectProductMulEquiv {N H : Subgroup G}
    (h : IsInternalSemidirectProduct N H) : N ⋊[h.conjHom] H ≃* G :=
  MulEquiv.ofBijective
    (SemidirectProduct.lift N.subtype H.subtype fun k ↦ by ext n; simp [coe_conjHom_apply])
    ((SemidirectProduct.equivProd.bijective_comp _).mpr h.isComplement')

/-- Evaluation of `IsInternalSemidirectProduct.semidirectProductMulEquiv` on `(n, k)`. -/
@[simp, grind =]
theorem semidirectProductMulEquiv_apply {N H : Subgroup G}
    (h : IsInternalSemidirectProduct N H) (x : N ⋊[h.conjHom] H) :
    h.semidirectProductMulEquiv x = (x.left : G) * (x.right : G) := rfl

end IsInternalSemidirectProduct

end InternalSemidirectProduct

end Subgroup

namespace MulEquiv

/-- Conjugation of automorphisms `MulAut N₁ →* MulAut N₂` along a group isomorphism
`f : N₁ ≃* N₂`, sending `ϕ ↦ f ∘ ϕ ∘ f⁻¹`. -/
def conjMulAut {N₁ N₂ : Type*} [Group N₁] [Group N₂] (f : N₁ ≃* N₂) :
    MulAut N₁ →* MulAut N₂ where
  toFun ϕ := f.symm.trans (ϕ.trans f)
  map_one' := by ext y; simp
  map_mul' ϕ₁ ϕ₂ := by ext y; simp

/-- Definitional formula for `MulEquiv.conjMulAut`. -/
theorem conjMulAut_def {N₁ N₂ : Type*} [Group N₁] [Group N₂] (f : N₁ ≃* N₂)
    (ϕ : MulAut N₁) : conjMulAut f ϕ = f.symm.trans (ϕ.trans f) := rfl

/-- Pointwise evaluation of `MulEquiv.conjMulAut`. -/
@[simp, grind =]
theorem conjMulAut_apply {N₁ N₂ : Type*} [Group N₁] [Group N₂] (f : N₁ ≃* N₂)
    (ϕ : MulAut N₁) (y : N₂) : conjMulAut f ϕ y = f (ϕ (f.symm y)) := rfl

end MulEquiv

namespace SemidirectProduct

/-- Transport of a semidirect-product action `φ : H₁ →* MulAut N₁` along group isomorphisms
`f : N₁ ≃* N₂` and `g : H₁ ≃* H₂`. -/
def congrAction {N₁ N₂ H₁ H₂ : Type*} [Group N₁] [Group N₂] [Group H₁] [Group H₂]
    (f : N₁ ≃* N₂) (g : H₁ ≃* H₂) (φ : H₁ →* MulAut N₁) : H₂ →* MulAut N₂ :=
  (MulEquiv.conjMulAut f).comp (φ.comp g.symm.toMonoidHom)

/-- Definitional formula for `SemidirectProduct.congrAction`. -/
theorem congrAction_def {N₁ N₂ H₁ H₂ : Type*} [Group N₁] [Group N₂] [Group H₁] [Group H₂]
    (f : N₁ ≃* N₂) (g : H₁ ≃* H₂) (φ : H₁ →* MulAut N₁) :
    congrAction f g φ = (MulEquiv.conjMulAut f).comp (φ.comp g.symm.toMonoidHom) := rfl

/-- Pointwise evaluation of `SemidirectProduct.congrAction`. -/
@[simp, grind =]
theorem congrAction_apply {N₁ N₂ H₁ H₂ : Type*} [Group N₁] [Group N₂] [Group H₁] [Group H₂]
    (f : N₁ ≃* N₂) (g : H₁ ≃* H₂) (φ : H₁ →* MulAut N₁) (h₂ : H₂) (n₂ : N₂) :
    congrAction f g φ h₂ n₂ = f (φ (g.symm h₂) (f.symm n₂)) := rfl

/-- Constructive isomorphism `N₁ ⋊[φ] H₁ ≃* N₂ ⋊[congrAction f g φ] H₂` induced by `f : N₁ ≃* N₂`
and `g : H₁ ≃* H₂`. -/
def congrOfMulEquiv {N₁ N₂ H₁ H₂ : Type*} [Group N₁] [Group N₂] [Group H₁] [Group H₂]
    (f : N₁ ≃* N₂) (g : H₁ ≃* H₂) (φ : H₁ →* MulAut N₁) :
    N₁ ⋊[φ] H₁ ≃* N₂ ⋊[congrAction f g φ] H₂ :=
  SemidirectProduct.congr f g fun _ ↦ by ext _; simp

/-- Left coordinate of `SemidirectProduct.congrOfMulEquiv`. -/
@[simp, grind =]
theorem congrOfMulEquiv_left {N₁ N₂ H₁ H₂ : Type*} [Group N₁] [Group N₂] [Group H₁] [Group H₂]
    (f : N₁ ≃* N₂) (g : H₁ ≃* H₂) (φ : H₁ →* MulAut N₁) (x : N₁ ⋊[φ] H₁) :
    (congrOfMulEquiv f g φ x).left = f x.left := rfl

/-- Right coordinate of `SemidirectProduct.congrOfMulEquiv`. -/
@[simp, grind =]
theorem congrOfMulEquiv_right {N₁ N₂ H₁ H₂ : Type*} [Group N₁] [Group N₂] [Group H₁] [Group H₂]
    (f : N₁ ≃* N₂) (g : H₁ ≃* H₂) (φ : H₁ →* MulAut N₁) (x : N₁ ⋊[φ] H₁) :
    (congrOfMulEquiv f g φ x).right = g x.right := rfl

/-- Left coordinate of the inverse `(SemidirectProduct.congrOfMulEquiv f g φ).symm`. -/
@[simp, grind =]
theorem congrOfMulEquiv_symm_left {N₁ N₂ H₁ H₂ : Type*} [Group N₁] [Group N₂] [Group H₁]
    [Group H₂] (f : N₁ ≃* N₂) (g : H₁ ≃* H₂) (φ : H₁ →* MulAut N₁)
    (x : N₂ ⋊[congrAction f g φ] H₂) :
    ((congrOfMulEquiv f g φ).symm x).left = f.symm x.left := rfl

/-- Right coordinate of the inverse `(SemidirectProduct.congrOfMulEquiv f g φ).symm`. -/
@[simp, grind =]
theorem congrOfMulEquiv_symm_right {N₁ N₂ H₁ H₂ : Type*} [Group N₁] [Group N₂] [Group H₁]
    [Group H₂] (f : N₁ ≃* N₂) (g : H₁ ≃* H₂) (φ : H₁ →* MulAut N₁)
    (x : N₂ ⋊[congrAction f g φ] H₂) :
    ((congrOfMulEquiv f g φ).symm x).right = g.symm x.right := rfl

/-- If `N₁ ≃* N₂` and `H₁ ≃* H₂`, then any semidirect product `N₁ ⋊[φ] H₁` is isomorphic to some
semidirect product `N₂ ⋊[ψ] H₂`. -/
theorem exists_mulEquiv_of_mulEquiv {N₁ N₂ H₁ H₂ : Type*} [Group N₁] [Group N₂] [Group H₁]
    [Group H₂] (hN : Nonempty (N₁ ≃* N₂)) (hH : Nonempty (H₁ ≃* H₂)) (φ : H₁ →* MulAut N₁) :
    ∃ ψ : H₂ →* MulAut N₂, Nonempty (N₁ ⋊[φ] H₁ ≃* N₂ ⋊[ψ] H₂) := by
  obtain ⟨f⟩ := hN
  obtain ⟨g⟩ := hH
  exact ⟨congrAction f g φ, ⟨congrOfMulEquiv f g φ⟩⟩

end SemidirectProduct

/-! ### 2. Symmetric-Difference Group and Integer Subset Shifts -/

/-- The power set `Set X` equipped with symmetric difference as an additive commutative group. -/
@[ext]
structure SymmDiffSet (X : Type*) where
  /-- Underlying subset of `X`. -/
  carrier : Set X

namespace SymmDiffSet

/-- Symmetric difference addition on `SymmDiffSet X`. -/
instance instAdd {X : Type*} : Add (SymmDiffSet X) :=
  ⟨fun A B ↦ ⟨symmDiff A.carrier B.carrier⟩⟩

/-- Empty set zero element in `SymmDiffSet X`. -/
instance instZero {X : Type*} : Zero (SymmDiffSet X) :=
  ⟨⟨∅⟩⟩

/-- Self-inverse negation on `SymmDiffSet X`. -/
instance instNeg {X : Type*} : Neg (SymmDiffSet X) :=
  ⟨id⟩

/-- Symmetric difference forms an additive commutative group on subsets of `X`, with `∅` as `0`
and every element self-inverse. -/
instance instAddCommGroup {X : Type*} : AddCommGroup (SymmDiffSet X) where
  add_assoc A B C := SymmDiffSet.ext (symmDiff_assoc A.carrier B.carrier C.carrier)
  zero_add A := SymmDiffSet.ext (bot_symmDiff A.carrier)
  add_zero A := SymmDiffSet.ext (symmDiff_bot A.carrier)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel A := SymmDiffSet.ext (symmDiff_self A.carrier)
  add_comm A B := SymmDiffSet.ext (symmDiff_comm A.carrier B.carrier)

/-- Carrier of a sum in `SymmDiffSet X`. -/
@[simp, grind =]
theorem add_carrier {X : Type*} (A B : SymmDiffSet X) :
    (A + B).carrier = symmDiff A.carrier B.carrier := rfl

/-- Carrier of `0` in `SymmDiffSet X`. -/
@[simp, grind =]
theorem zero_carrier {X : Type*} : (0 : SymmDiffSet X).carrier = ∅ := rfl

/-- Every element of `SymmDiffSet X` is its own additive inverse. -/
@[simp, grind =]
theorem neg_eq_self {X : Type*} (A : SymmDiffSet X) : -A = A := rfl

/-- Carrier of a product in the multiplicative group `Multiplicative (SymmDiffSet X)`. -/
theorem multiplicative_mul_carrier {X : Type*} (a b : Multiplicative (SymmDiffSet X)) :
    (a * b).toAdd.carrier = symmDiff a.toAdd.carrier b.toAdd.carrier := rfl

/-- Left cancellation law for symmetric difference of sets. -/
theorem symmDiff_left_cancel {X : Type*} {A B C : Set X}
    (h : symmDiff A B = symmDiff A C) : B = C :=
  congrArg SymmDiffSet.carrier
    (add_left_cancel (a := (⟨A⟩ : SymmDiffSet X)) (SymmDiffSet.ext h))

end SymmDiffSet

namespace Finset

/-- Rightward translate `S + y = {s + y | s ∈ S}` of a finite subset of `ℤ`. -/
def intShift (S : Finset ℤ) (y : ℤ) : Finset ℤ :=
  S.map ⟨(· + y), add_left_injective y⟩

/-- Definitional formula for `Finset.intShift`. -/
theorem intShift_def (S : Finset ℤ) (y : ℤ) :
    intShift S y = S.map ⟨(· + y), add_left_injective y⟩ := rfl

/-- Pointwise negation `-S = {-s | s ∈ S}` of a finite subset of `ℤ`. -/
def intNeg (S : Finset ℤ) : Finset ℤ :=
  S.map ⟨Neg.neg, neg_injective⟩

/-- Definitional formula for `Finset.intNeg`. -/
theorem intNeg_def (S : Finset ℤ) :
    intNeg S = S.map ⟨Neg.neg, neg_injective⟩ := rfl

/-- Membership in a shifted finite subset `Finset.intShift S y`. -/
@[simp, grind =]
theorem mem_intShift_iff {S : Finset ℤ} {y z : ℤ} :
    z ∈ intShift S y ↔ z - y ∈ S := by
  rw [intShift_def, Finset.mem_map]
  refine ⟨fun ⟨s, hs, hsz⟩ ↦ ?_, fun h ↦ ⟨z - y, h, sub_add_cancel z y⟩⟩
  dsimp at hsz
  rwa [← hsz, add_sub_cancel_right]

/-- Membership in a negated finite subset `Finset.intNeg S`. -/
@[simp, grind =]
theorem mem_intNeg_iff {S : Finset ℤ} {z : ℤ} :
    z ∈ intNeg S ↔ -z ∈ S := by
  rw [intNeg_def, Finset.mem_map]
  refine ⟨fun ⟨s, hs, hsz⟩ ↦ ?_, fun h ↦ ⟨-z, h, neg_neg z⟩⟩
  dsimp at hsz
  rwa [← hsz, neg_neg]

/-- Shifting a finite subset of `ℤ` by `0` leaves it unchanged. -/
@[simp, grind =]
theorem intShift_zero (S : Finset ℤ) : intShift S 0 = S := by
  ext z
  simp

/-- Shifting the empty finite subset yields the empty finite subset. -/
@[simp, grind =]
theorem empty_intShift (y : ℤ) : intShift (∅ : Finset ℤ) y = ∅ := by
  ext z
  simp

/-- Negating the empty finite subset yields the empty finite subset. -/
@[simp, grind =]
theorem empty_intNeg : intNeg (∅ : Finset ℤ) = ∅ := by
  ext z
  simp

/-- Double negation on finite subsets of `ℤ` is the identity. -/
@[simp, grind =]
theorem intNeg_intNeg (S : Finset ℤ) : intNeg (intNeg S) = S := by
  ext z
  simp

/-- Pointwise negation distributes over symmetric difference of finite subsets of `ℤ`. -/
@[simp, grind =]
theorem intNeg_symmDiff (S T : Finset ℤ) :
    intNeg (symmDiff S T) = symmDiff (intNeg S) (intNeg T) := by
  ext z
  simp [Finset.mem_symmDiff]

/-- Shifting a singleton `{a}` by `y` yields `{a + y}`. -/
@[simp]
theorem singleton_intShift (a y : ℤ) : intShift ({a} : Finset ℤ) y = {a + y} := by
  ext z
  simp [sub_eq_iff_eq_add]

/-- Negating a singleton `{a}` yields `{-a}`. -/
@[simp]
theorem singleton_intNeg (a : ℤ) : intNeg ({a} : Finset ℤ) = {-a} := by
  ext z
  simp [neg_eq_iff_eq_neg]

/-- Shifting distributes over intersection of finite subsets of `ℤ`. -/
theorem inter_intShift (S T : Finset ℤ) (y : ℤ) :
    intShift (S ∩ T) y = intShift S y ∩ intShift T y := by
  ext z
  simp

/-- Shifting distributes over set difference of finite subsets of `ℤ`. -/
theorem sdiff_intShift (S T : Finset ℤ) (y : ℤ) :
    intShift (S \ T) y = intShift S y \ intShift T y := by
  ext z
  simp

/-- Shifting distributes over symmetric difference of finite subsets of `ℤ`. -/
@[simp, grind =]
theorem symmDiff_intShift (S T : Finset ℤ) (y : ℤ) :
    intShift (symmDiff S T) y = symmDiff (intShift S y) (intShift T y) := by
  ext z
  simp [Finset.mem_symmDiff]

/-- Successive shifts of a finite subset of `ℤ` add their displacements. -/
@[simp, grind =]
theorem intShift_intShift (S : Finset ℤ) (x y : ℤ) :
    intShift (intShift S x) y = intShift S (x + y) := by
  ext z
  simp [sub_sub, add_comm]

/-- Relation between negation and negative shift: `(-S)_{-y} = -(S_y)`. -/
@[simp, grind =]
theorem intNeg_intShift_neg (S : Finset ℤ) (y : ℤ) :
    intShift (intNeg S) (-y) = intNeg (intShift S y) := by
  ext z
  simp [sub_eq_add_neg, neg_add_rev, add_comm]

end Finset

/-! ### 3. Lamplighter Group Models `L₂`, `L_{\bar 2}`, and `L'₂` -/

/-- Elements of the lamplighter model `L₂`, consisting of a finite set of lit lamps `lamps` and
the lamplighter position `pos` on `ℤ`. -/
@[ext]
structure LamplighterL2 where
  /-- Finite set of lit lamp coordinates. -/
  lamps : Finset ℤ
  /-- Current integer coordinate of the lamplighter. -/
  pos : ℤ
  deriving DecidableEq

namespace LamplighterL2

/-- Multiplication in `LamplighterL2`: `(S, x) * (T, y) = (S_y Δ T, x + y)`. -/
instance instMul : Mul LamplighterL2 :=
  ⟨fun l₁ l₂ ↦ ⟨symmDiff (Finset.intShift l₁.lamps l₂.pos) l₂.lamps, l₁.pos + l₂.pos⟩⟩

/-- Identity element `⟨∅, 0⟩` in `LamplighterL2`. -/
instance instOne : One LamplighterL2 :=
  ⟨⟨∅, 0⟩⟩

/-- Inversion in `LamplighterL2`: `(S, x)⁻¹ = (S_{-x}, -x)`. -/
instance instInv : Inv LamplighterL2 :=
  ⟨fun l ↦ ⟨Finset.intShift l.lamps (-l.pos), -l.pos⟩⟩

/-- Definitional formula for multiplication in `LamplighterL2`. -/
theorem mul_def (l₁ l₂ : LamplighterL2) :
    l₁ * l₂ = ⟨symmDiff (Finset.intShift l₁.lamps l₂.pos) l₂.lamps, l₁.pos + l₂.pos⟩ := rfl

/-- Definitional formula for the identity in `LamplighterL2`. -/
theorem one_def : (1 : LamplighterL2) = ⟨∅, 0⟩ := rfl

/-- Definitional formula for inversion in `LamplighterL2`. -/
theorem inv_def (l : LamplighterL2) : l⁻¹ = ⟨Finset.intShift l.lamps (-l.pos), -l.pos⟩ := rfl

/-- Lamp set of a product in `LamplighterL2`. -/
@[simp, grind =]
theorem mul_lamps (l₁ l₂ : LamplighterL2) :
    (l₁ * l₂).lamps = symmDiff (Finset.intShift l₁.lamps l₂.pos) l₂.lamps := rfl

/-- Position of a product in `LamplighterL2`. -/
@[simp, grind =]
theorem mul_pos (l₁ l₂ : LamplighterL2) : (l₁ * l₂).pos = l₁.pos + l₂.pos := rfl

/-- Lamp set of the identity in `LamplighterL2`. -/
@[simp, grind =]
theorem one_lamps : (1 : LamplighterL2).lamps = ∅ := rfl

/-- Position of the identity in `LamplighterL2`. -/
@[simp, grind =]
theorem one_pos : (1 : LamplighterL2).pos = 0 := rfl

/-- Lamp set of an inverse in `LamplighterL2`. -/
@[simp, grind =]
theorem inv_lamps (l : LamplighterL2) : l⁻¹.lamps = Finset.intShift l.lamps (-l.pos) := rfl

/-- Position of an inverse in `LamplighterL2`. -/
@[simp, grind =]
theorem inv_pos (l : LamplighterL2) : l⁻¹.pos = -l.pos := rfl

/-- Group structure on `LamplighterL2` with `(S, x) * (T, y) = (S_y Δ T, x + y)`. -/
instance instGroup : Group LamplighterL2 where
  mul_assoc l₁ l₂ l₃ := LamplighterL2.ext (by simp [symmDiff_assoc]) (by simp [add_assoc])
  one_mul l := LamplighterL2.ext (by simp) (by simp)
  mul_one l := LamplighterL2.ext (by simp) (by simp)
  inv_mul_cancel l := LamplighterL2.ext (by simp) (by simp)

/-- `LamplighterL2` is non-abelian, witnessed by `⟨{0}, 0⟩` and `⟨{1}, 1⟩`. -/
theorem exists_mul_ne_mul : ∃ a b : LamplighterL2, a * b ≠ b * a := by
  refine ⟨⟨{0}, 0⟩, ⟨{1}, 1⟩, fun h ↦ ?_⟩
  have h0 : (0 : ℤ) ∈ (⟨{0}, 0⟩ * ⟨{1}, 1⟩ : LamplighterL2).lamps := by
    rw [h]
    simp [Finset.mem_symmDiff]
  simp at h0

end LamplighterL2

/-- Elements of the reflected lamplighter model `L_{\bar 2}`, consisting of a finite set of lit
lamps `lamps` and position `pos` on `ℤ`. -/
@[ext]
structure LamplighterL2Bar where
  /-- Finite set of lit lamp coordinates. -/
  lamps : Finset ℤ
  /-- Current integer coordinate of the lamplighter. -/
  pos : ℤ
  deriving DecidableEq

namespace LamplighterL2Bar

/-- Multiplication in `LamplighterL2Bar`: `(S, x) * (T, y) = (S_{-y} Δ T, x + y)`. -/
instance instMul : Mul LamplighterL2Bar :=
  ⟨fun l₁ l₂ ↦ ⟨symmDiff (Finset.intShift l₁.lamps (-l₂.pos)) l₂.lamps, l₁.pos + l₂.pos⟩⟩

/-- Identity element `⟨∅, 0⟩` in `LamplighterL2Bar`. -/
instance instOne : One LamplighterL2Bar :=
  ⟨⟨∅, 0⟩⟩

/-- Inversion in `LamplighterL2Bar`: `(S, x)⁻¹ = (S_x, -x)`. -/
instance instInv : Inv LamplighterL2Bar :=
  ⟨fun l ↦ ⟨Finset.intShift l.lamps l.pos, -l.pos⟩⟩

/-- Definitional formula for multiplication in `LamplighterL2Bar`. -/
theorem mul_def (l₁ l₂ : LamplighterL2Bar) :
    l₁ * l₂ = ⟨symmDiff (Finset.intShift l₁.lamps (-l₂.pos)) l₂.lamps, l₁.pos + l₂.pos⟩ := rfl

/-- Definitional formula for the identity in `LamplighterL2Bar`. -/
theorem one_def : (1 : LamplighterL2Bar) = ⟨∅, 0⟩ := rfl

/-- Definitional formula for inversion in `LamplighterL2Bar`. -/
theorem inv_def (l : LamplighterL2Bar) : l⁻¹ = ⟨Finset.intShift l.lamps l.pos, -l.pos⟩ := rfl

/-- Lamp set of a product in `LamplighterL2Bar`. -/
@[simp, grind =]
theorem mul_lamps (l₁ l₂ : LamplighterL2Bar) :
    (l₁ * l₂).lamps = symmDiff (Finset.intShift l₁.lamps (-l₂.pos)) l₂.lamps := rfl

/-- Position of a product in `LamplighterL2Bar`. -/
@[simp, grind =]
theorem mul_pos (l₁ l₂ : LamplighterL2Bar) : (l₁ * l₂).pos = l₁.pos + l₂.pos := rfl

/-- Lamp set of the identity in `LamplighterL2Bar`. -/
@[simp, grind =]
theorem one_lamps : (1 : LamplighterL2Bar).lamps = ∅ := rfl

/-- Position of the identity in `LamplighterL2Bar`. -/
@[simp, grind =]
theorem one_pos : (1 : LamplighterL2Bar).pos = 0 := rfl

/-- Lamp set of an inverse in `LamplighterL2Bar`. -/
@[simp, grind =]
theorem inv_lamps (l : LamplighterL2Bar) : l⁻¹.lamps = Finset.intShift l.lamps l.pos := rfl

/-- Position of an inverse in `LamplighterL2Bar`. -/
@[simp, grind =]
theorem inv_pos (l : LamplighterL2Bar) : l⁻¹.pos = -l.pos := rfl

/-- Group structure on `LamplighterL2Bar` with `(S, x) * (T, y) = (S_{-y} Δ T, x + y)`. -/
instance instGroup : Group LamplighterL2Bar where
  mul_assoc l₁ l₂ l₃ :=
    LamplighterL2Bar.ext
      (by simp [symmDiff_assoc, neg_add_rev, add_comm])
      (by simp [add_assoc])
  one_mul l := LamplighterL2Bar.ext (by simp) (by simp)
  mul_one l := LamplighterL2Bar.ext (by simp) (by simp)
  inv_mul_cancel l := LamplighterL2Bar.ext (by simp) (by simp)

end LamplighterL2Bar

/-- Group isomorphism `LamplighterL2 ≃* LamplighterL2Bar` sending `⟨S, x⟩ ↦ ⟨S.intNeg, x⟩`. -/
def lamplighterL2MulEquivBar : LamplighterL2 ≃* LamplighterL2Bar where
  toFun l := ⟨Finset.intNeg l.lamps, l.pos⟩
  invFun l := ⟨Finset.intNeg l.lamps, l.pos⟩
  left_inv l := by ext <;> simp
  right_inv l := by ext <;> simp
  map_mul' l₁ l₂ := by ext <;> simp

/-- Evaluation of `lamplighterL2MulEquivBar`. -/
@[simp, grind =]
theorem lamplighterL2MulEquivBar_apply (l : LamplighterL2) :
    lamplighterL2MulEquivBar l = ⟨Finset.intNeg l.lamps, l.pos⟩ := rfl

/-- Evaluation of `lamplighterL2MulEquivBar.symm`. -/
@[simp, grind =]
theorem lamplighterL2MulEquivBar_symm_apply (l : LamplighterL2Bar) :
    lamplighterL2MulEquivBar.symm l = ⟨Finset.intNeg l.lamps, l.pos⟩ := rfl

/-- Elements of the direct-sum lamplighter model `L'₂`, consisting of a finitely supported lamp
configuration `cfg : ℤ →₀ ZMod 2` and integer position `pos`. -/
@[ext]
structure LamplighterL2Prime where
  /-- Finitely supported binary lamp configuration on `ℤ`. -/
  cfg : ℤ →₀ ZMod 2
  /-- Current integer coordinate of the lamplighter. -/
  pos : ℤ

namespace LamplighterL2Prime

private lemma zmodTwo_add_self (a : ZMod 2) : a + a = 0 := by
  revert a
  decide

private lemma zmodTwo_ne_zero_iff (a : ZMod 2) : a ≠ 0 ↔ a = 1 := by
  revert a
  decide

private lemma zmodTwo_add_ne_zero_iff (a b : ZMod 2) :
    a + b ≠ 0 ↔ (a ≠ 0 ∧ b = 0) ∨ (b ≠ 0 ∧ a = 0) := by
  revert a b
  decide

/-- Multiplication in `LamplighterL2Prime`. -/
noncomputable instance instMul : Mul LamplighterL2Prime :=
  ⟨fun l₁ l₂ ↦ ⟨l₁.cfg.equivMapDomain (Equiv.addRight l₂.pos) + l₂.cfg, l₁.pos + l₂.pos⟩⟩

/-- Identity element `⟨0, 0⟩` in `LamplighterL2Prime`. -/
instance instOne : One LamplighterL2Prime :=
  ⟨⟨0, 0⟩⟩

/-- Inversion in `LamplighterL2Prime`. -/
instance instInv : Inv LamplighterL2Prime :=
  ⟨fun l ↦ ⟨l.cfg.equivMapDomain (Equiv.addRight (-l.pos)), -l.pos⟩⟩

/-- Definitional formula for multiplication in `LamplighterL2Prime`. -/
theorem mul_def (l₁ l₂ : LamplighterL2Prime) :
    l₁ * l₂ = ⟨l₁.cfg.equivMapDomain (Equiv.addRight l₂.pos) + l₂.cfg, l₁.pos + l₂.pos⟩ :=
  rfl

/-- Definitional formula for the identity in `LamplighterL2Prime`. -/
theorem one_def : (1 : LamplighterL2Prime) = ⟨0, 0⟩ := rfl

/-- Definitional formula for inversion in `LamplighterL2Prime`. -/
theorem inv_def (l : LamplighterL2Prime) :
    l⁻¹ = ⟨l.cfg.equivMapDomain (Equiv.addRight (-l.pos)), -l.pos⟩ := rfl

/-- Lamp configuration of a product in `LamplighterL2Prime`. -/
theorem mul_cfg (l₁ l₂ : LamplighterL2Prime) :
    (l₁ * l₂).cfg = l₁.cfg.equivMapDomain (Equiv.addRight l₂.pos) + l₂.cfg := rfl

/-- Pointwise evaluation of `(l₁ * l₂).cfg` in `LamplighterL2Prime`. -/
@[simp, grind =]
theorem mul_cfg_apply (l₁ l₂ : LamplighterL2Prime) (i : ℤ) :
    (l₁ * l₂).cfg i = l₁.cfg (i - l₂.pos) + l₂.cfg i := rfl

/-- Position of a product in `LamplighterL2Prime`. -/
@[simp, grind =]
theorem mul_pos (l₁ l₂ : LamplighterL2Prime) : (l₁ * l₂).pos = l₁.pos + l₂.pos := rfl

/-- Lamp configuration of the identity in `LamplighterL2Prime`. -/
@[simp, grind =]
theorem one_cfg : (1 : LamplighterL2Prime).cfg = 0 := rfl

/-- Position of the identity in `LamplighterL2Prime`. -/
@[simp, grind =]
theorem one_pos : (1 : LamplighterL2Prime).pos = 0 := rfl

/-- Pointwise evaluation of `l⁻¹.cfg` in `LamplighterL2Prime`. -/
@[simp, grind =]
theorem inv_cfg_apply (l : LamplighterL2Prime) (i : ℤ) :
    l⁻¹.cfg i = l.cfg (i + l.pos) := by
  change l.cfg (i - -l.pos) = l.cfg (i + l.pos)
  rw [sub_neg_eq_add]

/-- Position of an inverse in `LamplighterL2Prime`. -/
@[simp, grind =]
theorem inv_pos (l : LamplighterL2Prime) : l⁻¹.pos = -l.pos := rfl

/-- Group structure on `LamplighterL2Prime` with `((l₁ * l₂).cfg) i = l₁.cfg (i - l₂.pos) +
l₂.cfg i` and `(l₁ * l₂).pos = l₁.pos + l₂.pos`. -/
noncomputable instance instGroup : Group LamplighterL2Prime where
  mul_assoc l₁ l₂ l₃ := by
    apply LamplighterL2Prime.ext
    · ext i
      simp only [mul_cfg_apply, mul_pos, sub_sub, add_comm l₃.pos l₂.pos]
      rw [add_assoc]
    · simp [add_assoc]
  one_mul l := by
    apply LamplighterL2Prime.ext
    · ext i; simp
    · simp
  mul_one l := by
    apply LamplighterL2Prime.ext
    · ext i; simp
    · simp
  inv_mul_cancel l := by
    apply LamplighterL2Prime.ext
    · ext i
      simp only [mul_cfg_apply, inv_cfg_apply, sub_add_cancel, one_cfg,
        Finsupp.coe_zero, Pi.zero_apply]
      exact zmodTwo_add_self (l.cfg i)
    · simp

end LamplighterL2Prime

/-- Group isomorphism `LamplighterL2Prime ≃* LamplighterL2` sending `⟨x, n⟩ ↦ ⟨x.support, n⟩`. -/
noncomputable def lamplighterL2PrimeMulEquivL2 : LamplighterL2Prime ≃* LamplighterL2 where
  toFun l := ⟨l.cfg.support, l.pos⟩
  invFun l := ⟨Finsupp.indicator l.lamps (fun _ _ ↦ (1 : ZMod 2)), l.pos⟩
  left_inv l := by
    ext i
    · by_cases hi : i ∈ l.cfg.support
      · rw [Finsupp.indicator_of_mem hi]
        exact ((LamplighterL2Prime.zmodTwo_ne_zero_iff (l.cfg i)).1
          (Finsupp.mem_support_iff.1 hi)).symm
      · rw [Finsupp.indicator_of_notMem hi]
        exact (Finsupp.notMem_support_iff.1 hi).symm
    · rfl
  right_inv l := by
    ext i
    · simp only [Finsupp.mem_support_iff, Finsupp.indicator_apply]
      split_ifs with hi
      · exact ⟨fun _ ↦ hi, fun _ ↦ one_ne_zero⟩
      · simp [hi]
    · rfl
  map_mul' l₁ l₂ := by
    apply LamplighterL2.ext
    · ext i
      simp only [LamplighterL2.mul_lamps, Finset.mem_symmDiff, Finset.mem_intShift_iff,
        Finsupp.mem_support_iff, LamplighterL2Prime.mul_cfg_apply, not_ne_iff]
      exact LamplighterL2Prime.zmodTwo_add_ne_zero_iff _ _
    · simp

/-- Evaluation of `lamplighterL2PrimeMulEquivL2`. -/
@[simp, grind =]
theorem lamplighterL2PrimeMulEquivL2_apply (l : LamplighterL2Prime) :
    lamplighterL2PrimeMulEquivL2 l = ⟨l.cfg.support, l.pos⟩ := rfl

/-- Evaluation of `lamplighterL2PrimeMulEquivL2.symm`. -/
@[simp, grind =]
theorem lamplighterL2PrimeMulEquivL2_symm_apply (l : LamplighterL2) :
    lamplighterL2PrimeMulEquivL2.symm l =
      ⟨Finsupp.indicator l.lamps (fun _ _ ↦ (1 : ZMod 2)), l.pos⟩ := rfl

namespace LamplighterL2Prime

/-- Subgroup of pure lamp configurations `{⟨cfg, 0⟩}` in `LamplighterL2Prime`. -/
def lampSubgroup : Subgroup LamplighterL2Prime where
  carrier := {l : LamplighterL2Prime | l.pos = 0}
  one_mem' := rfl
  mul_mem' {a b} ha hb := by simp only [Set.mem_ofPred_eq, mul_pos] at ha hb ⊢; simp [ha, hb]
  inv_mem' {a} ha := by simp only [Set.mem_ofPred_eq, inv_pos] at ha ⊢; simp [ha]

/-- Definitional carrier of `LamplighterL2Prime.lampSubgroup`. -/
theorem lampSubgroup_def :
    (lampSubgroup : Set LamplighterL2Prime) = {l : LamplighterL2Prime | l.pos = 0} := rfl

/-- Membership in `LamplighterL2Prime.lampSubgroup` is `l.pos = 0`. -/
@[simp, grind =]
theorem mem_lampSubgroup_iff {l : LamplighterL2Prime} : l ∈ lampSubgroup ↔ l.pos = 0 := Iff.rfl

/-- Subgroup of pure position shifts `{⟨0, pos⟩}` in `LamplighterL2Prime`. -/
def posSubgroup : Subgroup LamplighterL2Prime where
  carrier := {l : LamplighterL2Prime | l.cfg = 0}
  one_mem' := rfl
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    ext i
    simp [ha, hb]
  inv_mem' {a} ha := by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    ext i
    simp [ha]

/-- Definitional carrier of `LamplighterL2Prime.posSubgroup`. -/
theorem posSubgroup_def :
    (posSubgroup : Set LamplighterL2Prime) = {l : LamplighterL2Prime | l.cfg = 0} := rfl

/-- Membership in `LamplighterL2Prime.posSubgroup` is `l.cfg = 0`. -/
@[simp, grind =]
theorem mem_posSubgroup_iff {l : LamplighterL2Prime} : l ∈ posSubgroup ↔ l.cfg = 0 := Iff.rfl

/-- The pure lamp-configuration subgroup `LamplighterL2Prime.lampSubgroup` is normal in
`LamplighterL2Prime`. -/
instance instNormalLampSubgroup : lampSubgroup.Normal where
  conj_mem n hn g := by
    simp only [mem_lampSubgroup_iff, mul_pos, inv_pos] at hn ⊢
    rw [hn, add_zero, add_neg_cancel]

/-- `LamplighterL2Prime` is the internal semidirect product of `lampSubgroup` and
`posSubgroup`. -/
theorem isInternalSemidirectProduct :
    Subgroup.IsInternalSemidirectProduct lampSubgroup posSubgroup := by
  rw [Subgroup.isInternalSemidirectProduct_iff]
  refine ⟨?_, ?_, instNormalLampSubgroup⟩
  · rw [eq_bot_iff]
    intro l hl
    simp only [Subgroup.mem_inf, mem_lampSubgroup_iff, mem_posSubgroup_iff] at hl
    exact LamplighterL2Prime.ext hl.2 hl.1
  · rw [Set.eq_univ_iff_forall]
    intro l
    refine ⟨⟨l.cfg.equivMapDomain (Equiv.addRight (-l.pos)), 0⟩, rfl, ⟨0, l.pos⟩, rfl, ?_⟩
    apply LamplighterL2Prime.ext
    · ext i; simp
    · simp

end LamplighterL2Prime

/-! ### 4. Opposite Groups, Anti-Isomorphisms, `L₂ᵃ`, `L_{\bar 2}ᵃ`, `L''₂`, and Wreath Bridge -/

namespace Group

/-- A map `e : G₁ → G₂` between multiplicative structures is an anti-isomorphism if it is
bijective and reverses multiplication: `e (x * y) = e y * e x`. -/
def IsMulAntiIso {G₁ G₂ : Type*} [Mul G₁] [Mul G₂] (e : G₁ → G₂) : Prop :=
  Function.Bijective e ∧ ∀ x y : G₁, e (x * y) = e y * e x

/-- Definitional characterization of `Group.IsMulAntiIso`. -/
theorem isMulAntiIso_def {G₁ G₂ : Type*} [Mul G₁] [Mul G₂] (e : G₁ → G₂) :
    IsMulAntiIso e = (Function.Bijective e ∧ ∀ x y : G₁, e (x * y) = e y * e x) := rfl

/-- Characterization of `Group.IsMulAntiIso`. -/
@[simp, grind =]
theorem isMulAntiIso_iff {G₁ G₂ : Type*} [Mul G₁] [Mul G₂] (e : G₁ → G₂) :
    IsMulAntiIso e ↔ Function.Bijective e ∧ ∀ x y : G₁, e (x * y) = e y * e x := Iff.rfl

/-- The canonical map `MulOpposite.op : G → Gᵐᵒᵖ` is a multiplicative anti-isomorphism. -/
theorem isMulAntiIso_op {G : Type*} [Group G] :
    IsMulAntiIso (MulOpposite.op : G → Gᵐᵒᵖ) :=
  ⟨MulOpposite.op_bijective, fun x y ↦ MulOpposite.op_mul x y⟩

end Group

/-- The lamplighter group `L₂ᵃ = L₂ᵐᵒᵖ`, with multiplication `(S, x) * (T, y) = (S Δ T_x,
x + y)`. -/
abbrev LamplighterL2A : Type := LamplighterL2ᵐᵒᵖ

namespace LamplighterL2A

/-- Constructor for elements of `LamplighterL2A` from a finite lamp set `S` and position `x`. -/
def mk (S : Finset ℤ) (x : ℤ) : LamplighterL2A :=
  MulOpposite.op ⟨S, x⟩

/-- Definitional formula for `LamplighterL2A.mk`. -/
theorem mk_def (S : Finset ℤ) (x : ℤ) : mk S x = MulOpposite.op ⟨S, x⟩ := rfl

/-- Unwrapping `LamplighterL2A.mk S x` via `MulOpposite.unop`. -/
@[simp, grind =]
theorem unop_mk (S : Finset ℤ) (x : ℤ) : (mk S x).unop = ⟨S, x⟩ := rfl

/-- Every element of `LamplighterL2A` equals `LamplighterL2A.mk g.unop.lamps g.unop.pos`. -/
theorem mk_unop (g : LamplighterL2A) : mk g.unop.lamps g.unop.pos = g := rfl

/-- Injectivity of `LamplighterL2A.mk`. -/
@[simp]
theorem mk_inj {S T : Finset ℤ} {x y : ℤ} :
    mk S x = mk T y ↔ S = T ∧ x = y := by
  simp [mk_def, LamplighterL2.ext_iff]

/-- The identity element of `LamplighterL2A` is `LamplighterL2A.mk ∅ 0`. -/
@[simp]
theorem mk_empty_zero : mk ∅ 0 = 1 := rfl

/-- Multiplication formula in `LamplighterL2A`: `(S, x) * (T, y) = (S Δ T_x, x + y)`. -/
@[simp, grind =]
theorem mk_mul_mk (S T : Finset ℤ) (x y : ℤ) :
    mk S x * mk T y = mk (symmDiff S (Finset.intShift T x)) (x + y) := by
  apply MulOpposite.unop_injective
  apply LamplighterL2.ext
  · simp [symmDiff_comm]
  · simp [add_comm]

/-- Inversion formula in `LamplighterL2A`: `(S, x)⁻¹ = (S_{-x}, -x)`. -/
@[simp, grind =]
theorem mk_inv (S : Finset ℤ) (x : ℤ) :
    (mk S x)⁻¹ = mk (Finset.intShift S (-x)) (-x) := rfl

end LamplighterL2A

/-- `MulOpposite.op : LamplighterL2 → LamplighterL2A` is a multiplicative anti-isomorphism. -/
theorem isMulAntiIso_lamplighterL2_to_L2A :
    Group.IsMulAntiIso (MulOpposite.op : LamplighterL2 → LamplighterL2A) :=
  Group.isMulAntiIso_op

/-- The opposite reflected lamplighter group `L_{\bar 2}ᵃ = L_{\bar 2}ᵐᵒᵖ`. -/
abbrev LamplighterL2BarA : Type := LamplighterL2Barᵐᵒᵖ

namespace LamplighterL2BarA

/-- Constructor for elements of `LamplighterL2BarA` from a finite lamp set `S` and position
`x`. -/
def mk (S : Finset ℤ) (x : ℤ) : LamplighterL2BarA :=
  MulOpposite.op ⟨S, x⟩

/-- Definitional formula for `LamplighterL2BarA.mk`. -/
theorem mk_def (S : Finset ℤ) (x : ℤ) : mk S x = MulOpposite.op ⟨S, x⟩ := rfl

/-- Unwrapping `LamplighterL2BarA.mk S x` via `MulOpposite.unop`. -/
@[simp, grind =]
theorem unop_mk (S : Finset ℤ) (x : ℤ) : (mk S x).unop = ⟨S, x⟩ := rfl

/-- Every element of `LamplighterL2BarA` equals `LamplighterL2BarA.mk g.unop.lamps g.unop.pos`. -/
theorem mk_unop (g : LamplighterL2BarA) : mk g.unop.lamps g.unop.pos = g := rfl

/-- Injectivity of `LamplighterL2BarA.mk`. -/
@[simp]
theorem mk_inj {S T : Finset ℤ} {x y : ℤ} :
    mk S x = mk T y ↔ S = T ∧ x = y := by
  simp [mk_def, LamplighterL2Bar.ext_iff]

/-- The identity element of `LamplighterL2BarA` is `LamplighterL2BarA.mk ∅ 0`. -/
@[simp]
theorem mk_empty_zero : mk ∅ 0 = 1 := rfl

/-- Multiplication formula in `LamplighterL2BarA`: `(S, x) * (T, y) = (S Δ T_{-x}, x + y)`. -/
@[simp, grind =]
theorem mk_mul_mk (S T : Finset ℤ) (x y : ℤ) :
    mk S x * mk T y = mk (symmDiff S (Finset.intShift T (-x))) (x + y) := by
  apply MulOpposite.unop_injective
  apply LamplighterL2Bar.ext
  · simp [symmDiff_comm]
  · simp [add_comm]

/-- Inversion formula in `LamplighterL2BarA`: `(S, x)⁻¹ = (S_x, -x)`. -/
@[simp, grind =]
theorem mk_inv (S : Finset ℤ) (x : ℤ) :
    (mk S x)⁻¹ = mk (Finset.intShift S x) (-x) := rfl

end LamplighterL2BarA

/-- `MulOpposite.op : LamplighterL2Bar → LamplighterL2BarA` is a multiplicative
anti-isomorphism. -/
theorem isMulAntiIso_lamplighterL2Bar_to_L2BarA :
    Group.IsMulAntiIso (MulOpposite.op : LamplighterL2Bar → LamplighterL2BarA) :=
  Group.isMulAntiIso_op

/-- Group isomorphism `LamplighterL2BarA ≃* LamplighterL2A` sending `mk S x ↦ mk S.intNeg x`. -/
def lamplighterL2BarAMulEquivL2A : LamplighterL2BarA ≃* LamplighterL2A :=
  MulEquiv.op lamplighterL2MulEquivBar.symm

/-- Definitional formula for `lamplighterL2BarAMulEquivL2A`. -/
theorem lamplighterL2BarAMulEquivL2A_def :
    lamplighterL2BarAMulEquivL2A = MulEquiv.op lamplighterL2MulEquivBar.symm := rfl

/-- Evaluation of `lamplighterL2BarAMulEquivL2A`. -/
@[simp, grind =]
theorem lamplighterL2BarAMulEquivL2A_apply (g : LamplighterL2BarA) :
    lamplighterL2BarAMulEquivL2A g =
      LamplighterL2A.mk (Finset.intNeg g.unop.lamps) g.unop.pos := rfl

/-- Evaluation of `lamplighterL2BarAMulEquivL2A.symm`. -/
@[simp, grind =]
theorem lamplighterL2BarAMulEquivL2A_symm_apply (g : LamplighterL2A) :
    lamplighterL2BarAMulEquivL2A.symm g =
      LamplighterL2BarA.mk (Finset.intNeg g.unop.lamps) g.unop.pos := rfl

/-- The opposite direct-sum lamplighter group `L''₂ = (L'₂)ᵐᵒᵖ`. -/
abbrev LamplighterL2DoublePrime : Type := LamplighterL2Primeᵐᵒᵖ

namespace LamplighterL2DoublePrime

/-- Constructor for elements of `LamplighterL2DoublePrime`. -/
def mk (cfg : ℤ →₀ ZMod 2) (pos : ℤ) : LamplighterL2DoublePrime :=
  MulOpposite.op ⟨cfg, pos⟩

/-- Definitional formula for `LamplighterL2DoublePrime.mk`. -/
theorem mk_def (cfg : ℤ →₀ ZMod 2) (pos : ℤ) : mk cfg pos = MulOpposite.op ⟨cfg, pos⟩ := rfl

/-- Unwrapping `LamplighterL2DoublePrime.mk` via `MulOpposite.unop`. -/
@[simp, grind =]
theorem unop_mk (cfg : ℤ →₀ ZMod 2) (pos : ℤ) : (mk cfg pos).unop = ⟨cfg, pos⟩ := rfl

/-- Every element of `LamplighterL2DoublePrime` equals
`LamplighterL2DoublePrime.mk g.unop.cfg g.unop.pos`. -/
theorem mk_unop (g : LamplighterL2DoublePrime) : mk g.unop.cfg g.unop.pos = g := rfl

/-- Injectivity of `LamplighterL2DoublePrime.mk`. -/
@[simp]
theorem mk_inj {c₁ c₂ : ℤ →₀ ZMod 2} {x y : ℤ} :
    mk c₁ x = mk c₂ y ↔ c₁ = c₂ ∧ x = y := by
  simp [mk_def, LamplighterL2Prime.ext_iff]

/-- The identity element of `LamplighterL2DoublePrime` is `LamplighterL2DoublePrime.mk 0 0`. -/
@[simp]
theorem mk_zero_zero : mk 0 0 = 1 := rfl

/-- Multiplication formula in `LamplighterL2DoublePrime`. -/
@[simp, grind =]
theorem mk_mul_mk (c₁ c₂ : ℤ →₀ ZMod 2) (x y : ℤ) :
    mk c₁ x * mk c₂ y = mk (c₁ + c₂.equivMapDomain (Equiv.addRight x)) (x + y) := by
  apply MulOpposite.unop_injective
  apply LamplighterL2Prime.ext
  · ext i; simp [add_comm, sub_eq_add_neg]
  · simp [add_comm]

/-- Inversion formula in `LamplighterL2DoublePrime`. -/
@[simp, grind =]
theorem mk_inv (c : ℤ →₀ ZMod 2) (x : ℤ) :
    (mk c x)⁻¹ = mk (c.equivMapDomain (Equiv.addRight (-x))) (-x) := rfl

end LamplighterL2DoublePrime

/-- `MulOpposite.op : LamplighterL2Prime → LamplighterL2DoublePrime` is a multiplicative
anti-isomorphism. -/
theorem isMulAntiIso_lamplighterL2Prime_to_doublePrime :
    Group.IsMulAntiIso (MulOpposite.op : LamplighterL2Prime → LamplighterL2DoublePrime) :=
  Group.isMulAntiIso_op

/-- Group isomorphism `LamplighterL2DoublePrime ≃* LamplighterL2A`. -/
noncomputable def lamplighterL2DoublePrimeMulEquivL2A :
    LamplighterL2DoublePrime ≃* LamplighterL2A :=
  MulEquiv.op lamplighterL2PrimeMulEquivL2

/-- Definitional formula for `lamplighterL2DoublePrimeMulEquivL2A`. -/
theorem lamplighterL2DoublePrimeMulEquivL2A_def :
    lamplighterL2DoublePrimeMulEquivL2A = MulEquiv.op lamplighterL2PrimeMulEquivL2 := rfl

/-- Evaluation of `lamplighterL2DoublePrimeMulEquivL2A`. -/
@[simp, grind =]
theorem lamplighterL2DoublePrimeMulEquivL2A_apply (g : LamplighterL2DoublePrime) :
    lamplighterL2DoublePrimeMulEquivL2A g =
      LamplighterL2A.mk g.unop.cfg.support g.unop.pos := rfl

/-- Evaluation of `lamplighterL2DoublePrimeMulEquivL2A.symm`. -/
@[simp, grind =]
theorem lamplighterL2DoublePrimeMulEquivL2A_symm_apply (g : LamplighterL2A) :
    lamplighterL2DoublePrimeMulEquivL2A.symm g =
      LamplighterL2DoublePrime.mk
        (Finsupp.indicator g.unop.lamps (fun _ _ ↦ (1 : ZMod 2))) g.unop.pos := rfl

/-- Group isomorphism `LamplighterL2DoublePrime ≃* LamplighterL2BarA`. -/
noncomputable def lamplighterL2DoublePrimeMulEquivL2BarA :
    LamplighterL2DoublePrime ≃* LamplighterL2BarA :=
  lamplighterL2DoublePrimeMulEquivL2A.trans lamplighterL2BarAMulEquivL2A.symm

/-- Definitional formula for `lamplighterL2DoublePrimeMulEquivL2BarA`. -/
theorem lamplighterL2DoublePrimeMulEquivL2BarA_def :
    lamplighterL2DoublePrimeMulEquivL2BarA =
      lamplighterL2DoublePrimeMulEquivL2A.trans lamplighterL2BarAMulEquivL2A.symm := rfl

/-- Evaluation of `lamplighterL2DoublePrimeMulEquivL2BarA`. -/
@[simp, grind =]
theorem lamplighterL2DoublePrimeMulEquivL2BarA_apply (g : LamplighterL2DoublePrime) :
    lamplighterL2DoublePrimeMulEquivL2BarA g =
      LamplighterL2BarA.mk (Finset.intNeg g.unop.cfg.support) g.unop.pos := rfl

/-- Evaluation of `lamplighterL2DoublePrimeMulEquivL2BarA.symm`. -/
@[simp, grind =]
theorem lamplighterL2DoublePrimeMulEquivL2BarA_symm_apply (g : LamplighterL2BarA) :
    lamplighterL2DoublePrimeMulEquivL2BarA.symm g =
      LamplighterL2DoublePrime.mk
        (Finsupp.indicator (Finset.intNeg g.unop.lamps) (fun _ _ ↦ (1 : ZMod 2))) g.unop.pos :=
  rfl

private lemma zmodTwo_indicator_eq (x : ZMod 2) :
    (if x ≠ 0 then (1 : ZMod 2) else 0) = x := by
  revert x
  decide

private lemma multiplicative_zmodTwo_indicator_eq (a : Multiplicative (ZMod 2)) :
    Multiplicative.ofAdd (if a ≠ 1 then (1 : ZMod 2) else 0) = a := by
  change Multiplicative.ofAdd (if a.toAdd ≠ 0 then (1 : ZMod 2) else 0) =
    Multiplicative.ofAdd a.toAdd
  rw [zmodTwo_indicator_eq]

/-- Canonical isomorphism between `LamplighterL2A` and the standard restricted wreath product
`StandardRestrictedWreathProduct (Multiplicative (ZMod 2)) (Multiplicative ℤ)`. -/
noncomputable def lamplighterL2AMulEquivStandardWreath :
    LamplighterL2A ≃*
      StandardRestrictedWreathProduct (Multiplicative (ZMod 2)) (Multiplicative ℤ) where
  toFun g :=
    ⟨⟨fun k ↦ Multiplicative.ofAdd (if k.toAdd ∈ g.unop.lamps then (1 : ZMod 2) else 0), by
        rw [Subgroup.mem_restrictedPi]
        refine (g.unop.lamps.finite_toSet.image Multiplicative.ofAdd).subset fun k hk ↦ ?_
        simp only [Function.mem_mulSupport, ne_eq, Set.mem_image, Finset.mem_coe] at hk ⊢
        by_cases hmem : k.toAdd ∈ g.unop.lamps
        · exact ⟨k.toAdd, hmem, by simp⟩
        · exfalso; apply hk; simp [hmem]⟩,
      Multiplicative.ofAdd g.unop.pos⟩
  invFun w :=
    LamplighterL2A.mk
      (w.left.support.map ⟨Multiplicative.toAdd, Multiplicative.toAdd.injective⟩)
      w.right.toAdd
  left_inv g := by
    rw [← LamplighterL2A.mk_unop g, LamplighterL2A.mk_inj]
    refine ⟨?_, rfl⟩
    ext z
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk, RestrictedBase.mem_support_iff,
      ne_eq]
    refine ⟨fun ⟨k, hk, hkz⟩ ↦ ?_, fun hz ↦ ⟨Multiplicative.ofAdd z, ?_, rfl⟩⟩
    · subst hkz
      by_contra hmem
      apply hk
      simp [hmem]
    · simp [hz]
  right_inv w := by
    classical
    refine SemidirectProduct.ext (RestrictedBase.ext fun k ↦ ?_) rfl
    dsimp only
    simp only [LamplighterL2A.unop_mk, Finset.mem_map, Function.Embedding.coeFn_mk,
      RestrictedBase.mem_support_iff, ne_eq]
    have hiff : (∃ a : Multiplicative ℤ,
        (w.left : Multiplicative ℤ → Multiplicative (ZMod 2)) a ≠ 1 ∧ a.toAdd = k.toAdd) ↔
        (w.left : Multiplicative ℤ → Multiplicative (ZMod 2)) k ≠ 1 :=
      ⟨fun ⟨a, ha, hak⟩ ↦ by rwa [show k = a from Multiplicative.toAdd.injective hak.symm],
        fun hk ↦ ⟨k, hk, rfl⟩⟩
    rw [if_congr hiff rfl rfl]
    exact multiplicative_zmodTwo_indicator_eq _
  map_mul' g₁ g₂ := by
    rw [← LamplighterL2A.mk_unop g₁, ← LamplighterL2A.mk_unop g₂]
    refine SemidirectProduct.ext (RestrictedBase.ext fun k ↦ ?_) ?_
    · rw [RestrictedWreathProduct.mul_left_apply]
      dsimp only
      simp only [LamplighterL2A.mk_mul_mk, LamplighterL2A.unop_mk]
      have hsmul : ((Multiplicative.ofAdd g₁.unop.pos)⁻¹ • k).toAdd = k.toAdd - g₁.unop.pos := by
        change ((Multiplicative.ofAdd g₁.unop.pos)⁻¹ * k).toAdd = k.toAdd - g₁.unop.pos
        simp [sub_eq_add_neg, add_comm]
      simp_rw [hsmul]
      rw [← ofAdd_add]
      congr 1
      by_cases h1 : k.toAdd ∈ g₁.unop.lamps <;>
        by_cases h2 : k.toAdd - g₁.unop.pos ∈ g₂.unop.lamps <;>
        simp [Finset.mem_symmDiff, h1, h2]
      rfl
    · simp

/-- Left-coordinate evaluation of `lamplighterL2AMulEquivStandardWreath`. -/
@[simp, grind =]
theorem lamplighterL2AMulEquivStandardWreath_apply_left_coe (g : LamplighterL2A)
    (k : Multiplicative ℤ) :
    ((lamplighterL2AMulEquivStandardWreath g).left :
        Multiplicative ℤ → Multiplicative (ZMod 2)) k =
      Multiplicative.ofAdd (if k.toAdd ∈ g.unop.lamps then (1 : ZMod 2) else 0) := rfl

/-- Right-coordinate evaluation of `lamplighterL2AMulEquivStandardWreath`. -/
@[simp, grind =]
theorem lamplighterL2AMulEquivStandardWreath_apply_right (g : LamplighterL2A) :
    (lamplighterL2AMulEquivStandardWreath g).right = Multiplicative.ofAdd g.unop.pos := rfl

/-- Evaluation of `lamplighterL2AMulEquivStandardWreath.symm`. -/
@[simp, grind =]
theorem lamplighterL2AMulEquivStandardWreath_symm_apply
    (w : StandardRestrictedWreathProduct (Multiplicative (ZMod 2)) (Multiplicative ℤ)) :
    lamplighterL2AMulEquivStandardWreath.symm w =
      LamplighterL2A.mk
        (w.left.support.map ⟨Multiplicative.toAdd, Multiplicative.toAdd.injective⟩)
        w.right.toAdd := rfl

end Papers.arxiv_2202_04107
