module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iosif Petrakis, Max Zeuner, "Pre-measure
   spaces and pre-integration spaces in predicative Bishop-Cheng measure theory",
   arXiv:2207.08684v4, https://arxiv.org/abs/2207.08684, DOI:
   https://doi.org/10.46298/lmcs-20(4:2)2024. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_08684.PreIntegration
public import Papers.arxiv_2207_08684.PreMeasure

import Mathlib.Algebra.BigOperators.Fin

/-!
# Simple Functions and Pre-Measure Preliminaries

This module formalizes the foundation of Section 9 of Petrakis and Zeuner,
*Pre-measure spaces and pre-integration spaces in predicative Bishop-Cheng measure theory*:
the real-valued characteristic partial function `charReal` of a complemented subset,
simple functions `SimpleFun`, the set `simpleSet` of strongly extensional simple partial
functions, finite iterated lattice operations `finAndOp` and `finOrOp` on pre-measure spaces,
and Lemma 9.2 under `(PMS_2^*)`.

## Main declarations

- `Papers.arxiv_2207_08684.BishopMeasure.BishopSubset.emptyIn`,
  `Papers.arxiv_2207_08684.BishopMeasure.ComplementedSubset.InPos`,
  `Papers.arxiv_2207_08684.BishopMeasure.ComplementedSubset.InNeg`,
  `Papers.arxiv_2207_08684.BishopMeasure.ComplementedSubset.InDom`,
  `Papers.arxiv_2207_08684.BishopMeasure.dom_cOr`,
  `Papers.arxiv_2207_08684.BishopMeasure.dom_cAnd`,
  `Papers.arxiv_2207_08684.BishopMeasure.dom_cNeg`,
  `Papers.arxiv_2207_08684.BishopMeasure.dom_cDiff`
- `Papers.arxiv_2207_08684.BishopMeasure.charReal`,
  `Papers.arxiv_2207_08684.BishopMeasure.seCharReal`,
  `Papers.arxiv_2207_08684.BishopMeasure.charReal_isSE`,
  `Papers.arxiv_2207_08684.BishopMeasure.charReal_congr`,
  `Papers.arxiv_2207_08684.BishopMeasure.charReal_eq_one_iff`,
  `Papers.arxiv_2207_08684.BishopMeasure.charReal_eq_zero_iff`,
  `Papers.arxiv_2207_08684.BishopMeasure.charReal_nonneg`,
  `Papers.arxiv_2207_08684.BishopMeasure.charReal_le_one`
- `Papers.arxiv_2207_08684.BishopMeasure.SimpleFun`,
  `Papers.arxiv_2207_08684.BishopMeasure.SimpleFun.equivSigma`,
  `Papers.arxiv_2207_08684.BishopMeasure.SimpleFun.single`,
  `Papers.arxiv_2207_08684.BishopMeasure.SimpleFun.smul`,
  `Papers.arxiv_2207_08684.BishopMeasure.SimpleFun.add`,
  `Papers.arxiv_2207_08684.BishopMeasure.domInterFamily`,
  `Papers.arxiv_2207_08684.BishopMeasure.domInter`,
  `Papers.arxiv_2207_08684.BishopMeasure.simpleDomFamily`,
  `Papers.arxiv_2207_08684.BishopMeasure.simpleDom`,
  `Papers.arxiv_2207_08684.BishopMeasure.simplePartialFun`,
  `Papers.arxiv_2207_08684.BishopMeasure.simplePartialFun_isSE`,
  `Papers.arxiv_2207_08684.BishopMeasure.simpleRawFamily`,
  `Papers.arxiv_2207_08684.BishopMeasure.simpleIndexSetoid`,
  `Papers.arxiv_2207_08684.BishopMeasure.simpleSet`,
  `Papers.arxiv_2207_08684.BishopMeasure.simpleSet_isStronglyExtensional`,
  `Papers.arxiv_2207_08684.BishopMeasure.simpleSet_isPartialFunSet`,
  `Papers.arxiv_2207_08684.BishopMeasure.simpleRawIntegral`
- `Papers.arxiv_2207_08684.BishopMeasure.PreMeasureSpaceStar.finAndOp`,
  `Papers.arxiv_2207_08684.BishopMeasure.PreMeasureSpaceStar.finOrOp`,
  `Papers.arxiv_2207_08684.BishopMeasure.PreMeasureSpaceStar.dom_finAndOp`,
  `Papers.arxiv_2207_08684.BishopMeasure.PreMeasureSpaceStar.dom_finOrOp`
- `Papers.arxiv_2207_08684.BishopMeasure.PreMeasureSpaceStar.pre10_2_i`,
  `Papers.arxiv_2207_08684.BishopMeasure.PreMeasureSpaceStar.pre10_2_ii`,
  `Papers.arxiv_2207_08684.BishopMeasure.PreMeasureSpaceStar.pre10_2_iii`,
  `Papers.arxiv_2207_08684.BishopMeasure.PreMeasureSpaceStar.pre10_2_iv`,
  `Papers.arxiv_2207_08684.BishopMeasure.PreMeasureSpace.pre10_2_i`,
  `Papers.arxiv_2207_08684.BishopMeasure.PreMeasureSpace.pre10_2_ii`,
  `Papers.arxiv_2207_08684.BishopMeasure.PreMeasureSpace.pre10_2_iii`,
  `Papers.arxiv_2207_08684.BishopMeasure.PreMeasureSpace.pre10_2_iv`

## Source correspondence

`PetrakisZeuner.tex` (Section 9, lines 2554–2659):
- Section 9 introduction (lines 2566–2584): `charReal`, `charReal_isSE`.
- Definition 9.1 (lines 2586–2623): `SimpleFun`, `SimpleFun.equivSigma`, `simpleDomFamily`,
  `simpleDom`, `simplePartialFun`, `simplePartialFun_isSE`, `simpleRawFamily`,
  `simpleIndexSetoid`, `simpleSet`, `simpleSet_isStronglyExtensional`,
  `simpleSet_isPartialFunSet`.
- Lemma 9.2 (lines 2641–2653) and Remark 9.3 (lines 2655–2659): `PreMeasureSpaceStar.pre10_2_i`,
  `PreMeasureSpaceStar.pre10_2_ii`, `PreMeasureSpaceStar.pre10_2_iii`,
  `PreMeasureSpaceStar.pre10_2_iv`, `PreMeasureSpace.pre10_2_i`, `PreMeasureSpace.pre10_2_ii`,
  `PreMeasureSpace.pre10_2_iii`, `PreMeasureSpace.pre10_2_iv`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_08684.BishopMeasure

open scoped Papers.arxiv_2207_08684.BishopMeasure

universe uᵢ u v v₁ v₂

/-! ### 1. Empty Subset Lifting and Complemented Subset Membership -/

namespace BishopSubset

/-- Universe-polymorphic empty Bishop subset of `X`, lifting `BishopSubset.empty X`. -/
@[expose] def emptyIn (X : Type u) [Setoid X] : BishopSubset.{u, v} X where
  Carrier := ULift.{v, 0} PEmpty
  setoid := ⟨fun _ _ ↦ True, ⟨fun _ ↦ trivial, fun h ↦ h, fun h _ ↦ h⟩⟩
  toFun a := PEmpty.elim a.down
  map_equiv {a} := PEmpty.elim a.down
  inj_of_equiv {a} := PEmpty.elim a.down

/-- `BishopSubset.emptyIn X` is subset-equivalent to `BishopSubset.empty X`. -/
lemma emptyIn_equiv_empty (X : Type u) [Setoid X] :
    SubsetEquiv (BishopSubset.emptyIn.{u, v} X) (BishopSubset.empty X) :=
  ⟨⟨⟨fun a ↦ PEmpty.elim a.down, fun a ↦ PEmpty.elim a.down⟩⟩,
   ⟨⟨fun a ↦ PEmpty.elim a, fun a ↦ PEmpty.elim a⟩⟩⟩

lemma subsetEquiv_empty_iff {X : Type u} [Setoid X] (A : BishopSubset.{u, v} X) :
    SubsetEquiv A (BishopSubset.empty X) ↔ IsEmpty A.Carrier :=
  ⟨fun ⟨⟨e⟩, _⟩ ↦ ⟨fun a ↦ PEmpty.elim (e a)⟩,
   fun h ↦ ⟨⟨⟨fun a ↦ (h.false a).elim, fun a ↦ (h.false a).elim⟩⟩, empty_subsetLE A⟩⟩

end BishopSubset

private lemma subsetLE_iff_forall_in {X : Type u} [Setoid X]
    {A : BishopSubset.{u, v₁} X} {B : BishopSubset.{u, v₂} X} :
    SubsetLE A B ↔ ∀ x : X, (∃ a : A.Carrier, A.toFun a ≈ x) → ∃ b : B.Carrier, B.toFun b ≈ x := by
  rw [subsetLE_iff_forall_exists]
  exact ⟨fun h x ⟨a, ha⟩ ↦ let ⟨b, hb⟩ := h a; ⟨b, Setoid.trans hb ha⟩,
    fun h a ↦ h (A.toFun a) ⟨a, Setoid.refl _⟩⟩

namespace ComplementedSubset

section Membership
variable {X : Type u} [Setoid X] [Inequality X]

/-- Pointwise membership of `x : X` in `A.pos`. -/
@[expose] def InPos (A : ComplementedSubset.{u, v} X) (x : X) : Prop :=
  ∃ a : A.pos.Carrier, A.pos.toFun a ≈ x

/-- Pointwise membership of `x : X` in `A.neg`. -/
@[expose] def InNeg (A : ComplementedSubset.{u, v} X) (x : X) : Prop :=
  ∃ b : A.neg.Carrier, A.neg.toFun b ≈ x

/-- Pointwise membership of `x : X` in `A.dom = A.pos ∪ A.neg`. -/
@[expose] def InDom (A : ComplementedSubset.{u, v} X) (x : X) : Prop :=
  ∃ z : A.dom.Carrier, A.dom.toFun z ≈ x

lemma inPos_iff (A : ComplementedSubset.{u, v} X) (x : X) :
    A.InPos x ↔ ∃ a : A.pos.Carrier, A.pos.toFun a ≈ x := Iff.rfl
lemma inNeg_iff (A : ComplementedSubset.{u, v} X) (x : X) :
    A.InNeg x ↔ ∃ b : A.neg.Carrier, A.neg.toFun b ≈ x := Iff.rfl
lemma inDom_def (A : ComplementedSubset.{u, v} X) (x : X) :
    A.InDom x ↔ ∃ z : A.dom.Carrier, A.dom.toFun z ≈ x := Iff.rfl
lemma inDom_iff (A : ComplementedSubset.{u, v} X) (x : X) :
    A.InDom x ↔ A.InPos x ∨ A.InNeg x := by
  rw [inDom_def, dom_def, exists_union_equiv_iff, inPos_iff, inNeg_iff]
/-- No element `x : X` belongs simultaneously to `A.pos` and `A.neg`. -/
lemma not_inPos_and_inNeg (A : ComplementedSubset.{u, v} X) (x : X) :
    ¬ (A.InPos x ∧ A.InNeg x) := by
  rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  exact not_equiv_of_neq (A.apart a b) (Setoid.trans ha (Setoid.symm hb))
/-- `InPos` is invariant under `ComplementedSubset.Equiv`. -/
lemma inPos_congr {A : ComplementedSubset.{u, v₁} X} {B : ComplementedSubset.{u, v₂} X}
    (h : A.Equiv B) (x : X) : A.InPos x ↔ B.InPos x :=
  ⟨fun ⟨a, ha⟩ ↦ let ⟨e⟩ := h.1.1; ⟨e a, Setoid.trans (e.comm a) ha⟩,
   fun ⟨b, hb⟩ ↦ let ⟨e⟩ := h.2.1; ⟨e b, Setoid.trans (e.comm b) hb⟩⟩
/-- `InNeg` is invariant under `ComplementedSubset.Equiv`. -/
lemma inNeg_congr {A : ComplementedSubset.{u, v₁} X} {B : ComplementedSubset.{u, v₂} X}
    (h : A.Equiv B) (x : X) : A.InNeg x ↔ B.InNeg x :=
  ⟨fun ⟨a, ha⟩ ↦ let ⟨e⟩ := h.2.2; ⟨e a, Setoid.trans (e.comm a) ha⟩,
   fun ⟨b, hb⟩ ↦ let ⟨e⟩ := h.1.2; ⟨e b, Setoid.trans (e.comm b) hb⟩⟩
/-- `InDom` is invariant under `ComplementedSubset.Equiv`. -/
lemma inDom_congr {A : ComplementedSubset.{u, v₁} X} {B : ComplementedSubset.{u, v₂} X}
    (h : A.Equiv B) (x : X) : A.InDom x ↔ B.InDom x := by
  rw [inDom_iff, inDom_iff, inPos_congr h x, inNeg_congr h x]
/-- Pointwise criterion for `ComplementedSubset.Equiv`. -/
lemma equiv_of_pointwise {A : ComplementedSubset.{u, v₁} X} {B : ComplementedSubset.{u, v₂} X}
    (hpos : ∀ x : X, A.InPos x ↔ B.InPos x) (hneg : ∀ x : X, A.InNeg x ↔ B.InNeg x) :
    A.Equiv B :=
  equiv_iff_subsetEquiv.mpr ⟨subsetEquiv_of_forall_iff hpos, subsetEquiv_of_forall_iff hneg⟩
/-- Equivalent complemented subsets have subset-equivalent domains. -/
lemma dom_congr {A : ComplementedSubset.{u, v₁} X} {B : ComplementedSubset.{u, v₂} X}
    (h : A.Equiv B) : SubsetEquiv A.dom B.dom :=
  subsetEquiv_of_forall_iff (inDom_congr h)
lemma pos_subsetEquiv_empty_iff (A : ComplementedSubset.{u, v} X) :
    SubsetEquiv A.pos (BishopSubset.empty X) ↔ ∀ x : X, ¬ A.InPos x := by
  rw [BishopSubset.subsetEquiv_empty_iff]
  exact ⟨fun h x ⟨a, _⟩ ↦ h.false a, fun h ↦ ⟨fun a ↦ h (A.pos.toFun a) ⟨a, Setoid.refl _⟩⟩⟩

end Membership

end ComplementedSubset

section ComplementedOpsMembership
variable {X : Type u} [Setoid X] [Inequality X]

lemma inPos_cOr (A : ComplementedSubset.{u, v₁} X) (B : ComplementedSubset.{u, v₂} X) (x : X) :
    (cOr A B).InPos x ↔
      ((A.InPos x ∧ B.InPos x) ∨ (A.InPos x ∧ B.InNeg x)) ∨ (A.InNeg x ∧ B.InPos x) := by
  simp only [ComplementedSubset.inPos_iff, ComplementedSubset.inNeg_iff, cOr_pos,
    exists_union_equiv_iff, exists_inter_equiv_iff]
lemma inNeg_cOr (A : ComplementedSubset.{u, v₁} X) (B : ComplementedSubset.{u, v₂} X) (x : X) :
    (cOr A B).InNeg x ↔ A.InNeg x ∧ B.InNeg x := by
  simp only [ComplementedSubset.inNeg_iff, cOr_neg, exists_inter_equiv_iff]
lemma inPos_cOr_iff_inDom (A : ComplementedSubset.{u, v₁} X)
    (B : ComplementedSubset.{u, v₂} X) (x : X) :
    (cOr A B).InPos x ↔ (A.InDom x ∧ B.InDom x) ∧ (A.InPos x ∨ B.InPos x) := by
  rw [inPos_cOr, A.inDom_iff, B.inDom_iff]
  have hA := A.not_inPos_and_inNeg x; have hB := B.not_inPos_and_inNeg x; tauto
lemma inDom_cOr (A : ComplementedSubset.{u, v₁} X) (B : ComplementedSubset.{u, v₂} X) (x : X) :
    (cOr A B).InDom x ↔ A.InDom x ∧ B.InDom x := by
  rw [(cOr A B).inDom_iff, inPos_cOr_iff_inDom, inNeg_cOr, A.inDom_iff, B.inDom_iff]; tauto
lemma inPos_cAnd (A : ComplementedSubset.{u, v₁} X) (B : ComplementedSubset.{u, v₂} X) (x : X) :
    (cAnd A B).InPos x ↔ A.InPos x ∧ B.InPos x := by
  simp only [ComplementedSubset.inPos_iff, cAnd_pos, exists_inter_equiv_iff]
lemma inNeg_cAnd (A : ComplementedSubset.{u, v₁} X) (B : ComplementedSubset.{u, v₂} X) (x : X) :
    (cAnd A B).InNeg x ↔
      ((A.InPos x ∧ B.InNeg x) ∨ (A.InNeg x ∧ B.InPos x)) ∨ (A.InNeg x ∧ B.InNeg x) := by
  simp only [ComplementedSubset.inPos_iff, ComplementedSubset.inNeg_iff, cAnd_neg,
    exists_union_equiv_iff, exists_inter_equiv_iff]
lemma inNeg_cAnd_iff_inDom (A : ComplementedSubset.{u, v₁} X)
    (B : ComplementedSubset.{u, v₂} X) (x : X) :
    (cAnd A B).InNeg x ↔ (A.InDom x ∧ B.InDom x) ∧ (A.InNeg x ∨ B.InNeg x) := by
  rw [inNeg_cAnd, A.inDom_iff, B.inDom_iff]
  have hA := A.not_inPos_and_inNeg x; have hB := B.not_inPos_and_inNeg x; tauto
lemma inDom_cAnd (A : ComplementedSubset.{u, v₁} X) (B : ComplementedSubset.{u, v₂} X) (x : X) :
    (cAnd A B).InDom x ↔ A.InDom x ∧ B.InDom x := by
  rw [(cAnd A B).inDom_iff, inPos_cAnd, inNeg_cAnd_iff_inDom, A.inDom_iff, B.inDom_iff]; tauto
lemma inPos_cNeg (A : ComplementedSubset.{u, v} X) (x : X) : (cNeg A).InPos x ↔ A.InNeg x := by
  simp only [ComplementedSubset.inPos_iff, ComplementedSubset.inNeg_iff, cNeg_pos]
lemma inNeg_cNeg (A : ComplementedSubset.{u, v} X) (x : X) : (cNeg A).InNeg x ↔ A.InPos x := by
  simp only [ComplementedSubset.inPos_iff, ComplementedSubset.inNeg_iff, cNeg_neg]
lemma inDom_cNeg (A : ComplementedSubset.{u, v} X) (x : X) : (cNeg A).InDom x ↔ A.InDom x := by
  rw [(cNeg A).inDom_iff, A.inDom_iff, inPos_cNeg, inNeg_cNeg, or_comm]
lemma inPos_cDiff (A : ComplementedSubset.{u, v₁} X) (B : ComplementedSubset.{u, v₂} X) (x : X) :
    (cDiff A B).InPos x ↔ A.InPos x ∧ B.InNeg x := by
  simp only [ComplementedSubset.inPos_iff, ComplementedSubset.inNeg_iff, cDiff_pos,
    exists_inter_equiv_iff]
lemma inNeg_cDiff (A : ComplementedSubset.{u, v₁} X) (B : ComplementedSubset.{u, v₂} X) (x : X) :
    (cDiff A B).InNeg x ↔
      ((A.InPos x ∧ B.InPos x) ∨ (A.InNeg x ∧ B.InNeg x)) ∨ (A.InNeg x ∧ B.InPos x) := by
  simp only [ComplementedSubset.inPos_iff, ComplementedSubset.inNeg_iff, cDiff_neg,
    exists_union_equiv_iff, exists_inter_equiv_iff]
lemma inDom_cDiff (A : ComplementedSubset.{u, v₁} X) (B : ComplementedSubset.{u, v₂} X) (x : X) :
    (cDiff A B).InDom x ↔ A.InDom x ∧ B.InDom x := by
  rw [cDiff_def, inDom_cAnd, inDom_cNeg]

/-- Domain equivalence `dom (cOr A B) ≈ dom A ∩ dom B`. -/
theorem dom_cOr (A : ComplementedSubset.{u, v₁} X) (B : ComplementedSubset.{u, v₂} X) :
    SubsetEquiv (cOr A B).dom (A.dom.inter B.dom) :=
  subsetEquiv_of_forall_iff fun x ↦ by
    rw [exists_inter_equiv_iff, ← A.inDom_def, ← B.inDom_def, ← (cOr A B).inDom_def]
    exact inDom_cOr A B x

/-- Domain equivalence `dom (cAnd A B) ≈ dom A ∩ dom B`. -/
theorem dom_cAnd (A : ComplementedSubset.{u, v₁} X) (B : ComplementedSubset.{u, v₂} X) :
    SubsetEquiv (cAnd A B).dom (A.dom.inter B.dom) :=
  subsetEquiv_of_forall_iff fun x ↦ by
    rw [exists_inter_equiv_iff, ← A.inDom_def, ← B.inDom_def, ← (cAnd A B).inDom_def]
    exact inDom_cAnd A B x

/-- Domain equivalence `dom (cNeg A) ≈ dom A`. -/
theorem dom_cNeg (A : ComplementedSubset.{u, v} X) : SubsetEquiv (cNeg A).dom A.dom :=
  subsetEquiv_of_forall_iff (inDom_cNeg A)

/-- Domain equivalence `dom (cDiff A B) ≈ dom A ∩ dom B`. -/
theorem dom_cDiff (A : ComplementedSubset.{u, v₁} X) (B : ComplementedSubset.{u, v₂} X) :
    SubsetEquiv (cDiff A B).dom (A.dom.inter B.dom) :=
  subsetEquiv_of_forall_iff fun x ↦ by
    rw [exists_inter_equiv_iff, ← A.inDom_def, ← B.inDom_def, ← (cDiff A B).inDom_def]
    exact inDom_cDiff A B x

end ComplementedOpsMembership

/-! ### 2. Real-Valued Characteristic Partial Function -/

section CharReal
variable {X : Type u} [Setoid X] [Inequality X]

/-- The real-valued characteristic partial function `χ_A : A.dom → ℝ` of a complemented
subset `A`, taking `1` on `A.pos` (`Sum.inl`) and `0` on `A.neg` (`Sum.inr`). -/
@[expose] def charReal (A : ComplementedSubset.{u, v} X) : PartialFun.{u, v, 0} X ℝ where
  dom := A.dom
  toFun | Sum.inl _ => 1 | Sum.inr _ => 0
  map_equiv {z w} hzw := by
    cases z with
    | inl a => cases w with
      | inl _ => exact Setoid.refl 1
      | inr b => exact False.elim (not_equiv_of_neq (A.apart a b) hzw)
    | inr b => cases w with
      | inl a => exact False.elim (not_equiv_of_neq (A.apart a b) (Setoid.symm hzw))
      | inr _ => exact Setoid.refl 0

@[simp] lemma charReal_dom (A : ComplementedSubset.{u, v} X) : (charReal A).dom = A.dom := rfl
@[simp, grind =] lemma charReal_toFun_inl (A : ComplementedSubset.{u, v} X) (a : A.pos.Carrier) :
    (charReal A).toFun (Sum.inl a) = 1 := rfl
@[simp, grind =] lemma charReal_toFun_inr (A : ComplementedSubset.{u, v} X) (b : A.neg.Carrier) :
    (charReal A).toFun (Sum.inr b) = 0 := rfl

/-- Every real-valued characteristic partial function `charReal A` is strongly extensional. -/
theorem charReal_isSE (A : ComplementedSubset.{u, v} X) : (charReal A).IsStronglyExtensional := by
  intro z w hzw; rw [real_neq_iff] at hzw
  cases z with
  | inl a => cases w with
    | inl _ => exact False.elim (hzw rfl)
    | inr b => simpa only [charReal_dom, ComplementedSubset.dom_def, BishopSubset.union_toFun_inl,
        BishopSubset.union_toFun_inr] using A.apart a b
  | inr b => cases w with
    | inl a => simpa only [charReal_dom, ComplementedSubset.dom_def, BishopSubset.union_toFun_inl,
        BishopSubset.union_toFun_inr] using neq_symm (A.apart a b)
    | inr _ => exact False.elim (hzw rfl)

/-- The real-valued characteristic function bundled as a `StronglyExtPartialFun`. -/
@[expose] def seCharReal (A : ComplementedSubset.{u, v} X) : StronglyExtPartialFun.{u, v, 0} X ℝ :=
  ⟨charReal A, charReal_isSE A⟩

@[simp] lemma seCharReal_val (A : ComplementedSubset.{u, v} X) :
    (seCharReal A).1 = charReal A := rfl
/-- `charReal A` takes values `≥ 0` on `A.dom`. -/
lemma charReal_nonneg (A : ComplementedSubset.{u, v} X) (z : A.dom.Carrier) :
    0 ≤ (charReal A).toFun z := by cases z <;> norm_num
/-- `charReal A` is non-negative as a partial function. -/
lemma charReal_isNonneg (A : ComplementedSubset.{u, v} X) : (charReal A).IsNonneg :=
  charReal_nonneg A
/-- `charReal A` takes values `≤ 1` on `A.dom`. -/
lemma charReal_le_one (A : ComplementedSubset.{u, v} X) (z : A.dom.Carrier) :
    (charReal A).toFun z ≤ 1 := by cases z <;> norm_num

lemma charReal_eq_one_iff (A : ComplementedSubset.{u, v} X) (z : A.dom.Carrier) :
    (charReal A).toFun z = 1 ↔ A.InPos (A.dom.toFun z) := by
  cases z with
  | inl a =>
    exact ⟨fun _ ↦ ⟨a, by simp only [ComplementedSubset.dom_def,
      BishopSubset.union_toFun_inl]; exact Setoid.refl _⟩, fun _ ↦ rfl⟩
  | inr b =>
    exact ⟨fun h ↦ False.elim (by norm_num at h), fun h ↦ False.elim (A.not_inPos_and_inNeg _
      ⟨h, ⟨b, by simp only [ComplementedSubset.dom_def, BishopSubset.union_toFun_inr]; rfl⟩⟩)⟩

lemma charReal_eq_zero_iff (A : ComplementedSubset.{u, v} X) (z : A.dom.Carrier) :
    (charReal A).toFun z = 0 ↔ A.InNeg (A.dom.toFun z) := by
  cases z with
  | inl a =>
    exact ⟨fun h ↦ False.elim (by norm_num at h), fun h ↦ False.elim (A.not_inPos_and_inNeg _
      ⟨⟨a, by simp only [ComplementedSubset.dom_def, BishopSubset.union_toFun_inl]; rfl⟩, h⟩)⟩
  | inr b =>
    exact ⟨fun _ ↦ ⟨b, by simp only [ComplementedSubset.dom_def,
      BishopSubset.union_toFun_inr]; exact Setoid.refl _⟩, fun _ ↦ rfl⟩

private lemma charReal_le_of_equiv {A : ComplementedSubset.{u, v₁} X}
    {B : ComplementedSubset.{u, v₂} X} (h : A.Equiv B) :
    PartialFun.LE (charReal A) (charReal B) := by
  refine partialFun_real_le_iff.mpr fun z ↦ ?_
  cases z with
  | inl a =>
    obtain ⟨b, hb⟩ := (ComplementedSubset.inPos_congr h (A.pos.toFun a)).mp ⟨a, Setoid.refl _⟩
    exact ⟨Sum.inl b, by simpa only [charReal_dom, ComplementedSubset.dom_def,
      BishopSubset.union_toFun_inl] using hb, rfl⟩
  | inr a =>
    obtain ⟨b, hb⟩ := (ComplementedSubset.inNeg_congr h (A.neg.toFun a)).mp ⟨a, Setoid.refl _⟩
    exact ⟨Sum.inr b, by simpa only [charReal_dom, ComplementedSubset.dom_def,
      BishopSubset.union_toFun_inr] using hb, rfl⟩

/-- `charReal` respects `ComplementedSubset.Equiv`. -/
theorem charReal_congr {A : ComplementedSubset.{u, v₁} X} {B : ComplementedSubset.{u, v₂} X}
    (h : A.Equiv B) : PartialFun.Equiv (charReal A) (charReal B) :=
  ⟨charReal_le_of_equiv h, charReal_le_of_equiv (ComplementedSubset.equiv_symm h)⟩

end CharReal

/-! ### 3. Simple Functions (Definition 9.1) -/

/-- The index type `S(I, Λ(X)) := ∑_{n ∈ ℕ+} (ℝ × I)^n` of formal simple functions over `I`. -/
@[ext]
structure SimpleFun (I : Type uᵢ) where
  /-- The positive length `n ∈ ℕ+` of the linear combination. -/
  len : ℕ+
  /-- The real coefficients `(a₁, ..., aₙ)`. -/
  coeff : Fin len → ℝ
  /-- The subset indices `(i₁, ..., iₙ)`. -/
  idx : Fin len → I

namespace SimpleFun

/-- Equivalence between `SimpleFun I` and `Σ n : ℕ+, Fin n → ℝ × I`. -/
@[expose] def equivSigma (I : Type uᵢ) : SimpleFun I ≃ Σ n : ℕ+, Fin n → ℝ × I where
  toFun v := ⟨v.len, fun k ↦ (v.coeff k, v.idx k)⟩
  invFun p := ⟨p.1, fun k ↦ (p.2 k).1, fun k ↦ (p.2 k).2⟩
  left_inv v := by cases v; rfl
  right_inv p := by rcases p with ⟨_, _⟩; rfl

@[simp, grind =] lemma equivSigma_apply {I : Type uᵢ} (v : SimpleFun I) :
    equivSigma I v = ⟨v.len, fun k ↦ (v.coeff k, v.idx k)⟩ := rfl
@[simp, grind =] lemma equivSigma_symm_apply {I : Type uᵢ} (p : Σ n : ℕ+, Fin n → ℝ × I) :
    (equivSigma I).symm p = ⟨p.1, fun k ↦ (p.2 k).1, fun k ↦ (p.2 k).2⟩ := rfl

/-- A single-term simple function `a • χ_i` of length `1`. -/
@[expose] def single {I : Type uᵢ} (a : ℝ) (i : I) : SimpleFun I where
  len := 1; coeff _ := a; idx _ := i

@[simp] lemma single_len {I : Type uᵢ} (a : ℝ) (i : I) : (single a i).len = 1 := rfl
@[simp, grind =] lemma single_coeff {I : Type uᵢ} (a : ℝ) (i : I) (k : Fin (single a i).len) :
    (single a i).coeff k = a := rfl
@[simp, grind =] lemma single_idx {I : Type uᵢ} (a : ℝ) (i : I) (k : Fin (single a i).len) :
    (single a i).idx k = i := rfl

/-- Scalar multiplication `c • v` on `SimpleFun I`. -/
@[expose] def smul {I : Type uᵢ} (c : ℝ) (v : SimpleFun I) : SimpleFun I where
  len := v.len; coeff k := c * v.coeff k; idx := v.idx

@[simp] lemma smul_len {I : Type uᵢ} (c : ℝ) (v : SimpleFun I) : (smul c v).len = v.len := rfl
@[simp, grind =] lemma smul_coeff {I : Type uᵢ} (c : ℝ) (v : SimpleFun I) (k : Fin v.len) :
    (smul c v).coeff k = c * v.coeff k := rfl
@[simp, grind =] lemma smul_idx {I : Type uᵢ} (c : ℝ) (v : SimpleFun I) (k : Fin v.len) :
    (smul c v).idx k = v.idx k := rfl

/-- Addition `v + w` on `SimpleFun I` given by concatenating terms. -/
@[expose] def add {I : Type uᵢ} (v w : SimpleFun I) : SimpleFun I where
  len := v.len + w.len; coeff := Fin.addCases v.coeff w.coeff; idx := Fin.addCases v.idx w.idx

@[simp] lemma add_len {I : Type uᵢ} (v w : SimpleFun I) : (v.add w).len = v.len + w.len := rfl
@[simp, grind =] lemma add_coeff_castAdd {I : Type uᵢ} (v w : SimpleFun I) (k : Fin v.len) :
    (v.add w).coeff (Fin.castAdd (w.len : ℕ) k) = v.coeff k := by
  dsimp only [SimpleFun.add]; exact Fin.addCases_left k
@[simp, grind =] lemma add_coeff_natAdd {I : Type uᵢ} (v w : SimpleFun I) (k : Fin w.len) :
    (v.add w).coeff (Fin.natAdd (v.len : ℕ) k) = w.coeff k := by
  dsimp only [SimpleFun.add]; exact Fin.addCases_right k
@[simp, grind =] lemma add_idx_castAdd {I : Type uᵢ} (v w : SimpleFun I) (k : Fin v.len) :
    (v.add w).idx (Fin.castAdd (w.len : ℕ) k) = v.idx k := by
  dsimp only [SimpleFun.add]; exact Fin.addCases_left k
@[simp, grind =] lemma add_idx_natAdd {I : Type uᵢ} (v w : SimpleFun I) (k : Fin w.len) :
    (v.add w).idx (Fin.natAdd (v.len : ℕ) k) = w.idx k := by
  dsimp only [SimpleFun.add]; exact Fin.addCases_right k

end SimpleFun

private lemma sum_pnat_add {m n : ℕ+} (f : Fin (m + n : ℕ+) → ℝ) :
    ∑ k : Fin (m + n : ℕ+), f k =
      (∑ k : Fin m, f (Fin.castAdd (n : ℕ) k)) + (∑ k : Fin n, f (Fin.natAdd (m : ℕ) k)) := by
  let a : ℕ := m; let b : ℕ := n
  have h1 : ∑ k : Fin ↑(m + n), f k = ∑ k : Fin (a + b), f (k.cast rfl) :=
    Fintype.sum_equiv (finCongr rfl) _ _ fun _ ↦ rfl
  exact h1.trans (Fin.sum_univ_add fun k : Fin (a + b) ↦ f (k.cast rfl))

/-- Domain-intersection characterization of `PartialFun.Equiv` for real-valued partial
functions. -/
theorem partialFun_real_equiv_iff_dom_inter {X : Type u} [Setoid X]
    {f : PartialFun.{u, v₁, 0} X ℝ} {g : PartialFun.{u, v₂, 0} X ℝ} :
    PartialFun.Equiv f g ↔
      SubsetEquiv f.dom g.dom ∧
        ∀ p : (f.dom.inter g.dom).Carrier, f.toFun p.1.1 = g.toFun p.1.2 := by
  constructor
  · intro h
    exact ⟨⟨⟨(Classical.choice h.1).emb⟩, ⟨(Classical.choice h.2).emb⟩⟩,
      fun p ↦ toFun_eq_of_equiv h p.2⟩
  · rintro ⟨hdom, heq⟩
    refine partialFun_real_equiv_iff_forall_exists.mpr ⟨fun a ↦ ?_, fun b ↦ ?_⟩
    · obtain ⟨b, hb⟩ := subsetLE_iff_forall_exists.mp hdom.1 a
      exact ⟨b, hb, (heq ⟨(a, b), Setoid.symm hb⟩).symm⟩
    · obtain ⟨a, ha⟩ := subsetLE_iff_forall_exists.mp hdom.2 b
      exact ⟨a, ha, heq ⟨(a, b), ha⟩⟩

section SimpleDomainAndFun
variable {I : Type uᵢ} {X : Type u} [Setoid I] [Setoid X] [Inequality X]

/-- The `Fin n`-indexed family of domain subsets `k ↦ (C.complSubset (f k)).dom`. -/
@[expose] def domInterFamily (C : ComplementedFamily.{uᵢ, u, v} I X) {n : ℕ+} (f : Fin n → I) :
    @SubsetFamily.{0, u, v} (Fin n) X (eqSetoid (Fin n)) _ :=
  @SubsetFamily.mk (Fin n) X (eqSetoid (Fin n)) _ (fun k ↦ (C.complSubset (f k)).dom)
    (fun h ↦ (eqSetoid_r _ _).mp h ▸ SubsetEmbedding.id _) (fun _ a ↦ Setoid.refl a)

@[simp] lemma domInterFamily_subset (C : ComplementedFamily.{uᵢ, u, v} I X) {n : ℕ+}
    (f : Fin n → I) (k : Fin n) :
    (@SubsetFamily.subset (Fin n) X (eqSetoid (Fin n)) _ (domInterFamily C f) k) =
      (C.complSubset (f k)).dom := rfl

/-- The finite interior intersection `⋂_{k : Fin n} dom(C.complSubset (f k))`, anchored at `0`. -/
@[expose] def domInter (C : ComplementedFamily.{uᵢ, u, v} I X) {n : ℕ+} (f : Fin n → I) :
    BishopSubset.{u, v} X :=
  @SubsetFamily.interiorInter (Fin n) X (eqSetoid (Fin n)) _ (domInterFamily C f) ⟨0, n.pos⟩

@[simp, grind =] lemma domInter_toFun (C : ComplementedFamily.{uᵢ, u, v} I X) {n : ℕ+}
    (f : Fin n → I) (Φ : (domInter C f).Carrier) :
    (domInter C f).toFun Φ = (C.complSubset (f ⟨0, n.pos⟩)).dom.toFun (Φ.1 ⟨0, n.pos⟩) := rfl
/-- Every coordinate of `Φ : (domInter C f).Carrier` maps equivalently to `toFun Φ`. -/
lemma domInter_toFun_equiv (C : ComplementedFamily.{uᵢ, u, v} I X) {n : ℕ+}
    (f : Fin n → I) (Φ : (domInter C f).Carrier) (k : Fin n) :
    (C.complSubset (f k)).dom.toFun (Φ.1 k) ≈ (domInter C f).toFun Φ := Φ.2 k ⟨0, n.pos⟩
lemma domInter_equiv_iff (C : ComplementedFamily.{uᵢ, u, v} I X) {n : ℕ+} (f : Fin n → I)
    (Φ Θ : (domInter C f).Carrier) : Φ ≈ Θ ↔ ∀ k : Fin n, Φ.1 k ≈ Θ.1 k :=
  @SubsetFamily.interiorInter_equiv_iff_depOpEquiv (Fin n) X (eqSetoid (Fin n)) _
    (domInterFamily C f) ⟨0, n.pos⟩ Φ Θ
lemma exists_domInter_equiv_iff (C : ComplementedFamily.{uᵢ, u, v} I X) {n : ℕ+}
    (f : Fin n → I) (x : X) :
    (∃ Φ : (domInter C f).Carrier, (domInter C f).toFun Φ ≈ x) ↔
      ∀ k : Fin n, (C.complSubset (f k)).InDom x := by
  constructor
  · rintro ⟨Φ, hΦ⟩ k; exact ⟨Φ.1 k, Setoid.trans (domInter_toFun_equiv C f Φ k) hΦ⟩
  · intro h; classical
    exact ⟨⟨fun k ↦ Classical.choose (h k), fun j k ↦
      Setoid.trans (Classical.choose_spec (h j)) (Setoid.symm (Classical.choose_spec (h k)))⟩,
      Classical.choose_spec (h ⟨0, n.pos⟩)⟩

/-- The domain subset family `k ↦ (C.complSubset (v.idx k)).dom` attached to `v`. -/
@[expose] def simpleDomFamily (C : ComplementedFamily.{uᵢ, u, v} I X) (v : SimpleFun I) :
    @SubsetFamily.{0, u, v} (Fin v.len) X (eqSetoid (Fin v.len)) _ :=
  domInterFamily C v.idx

lemma simpleDomFamily_def (C : ComplementedFamily.{uᵢ, u, v} I X) (v : SimpleFun I) :
    simpleDomFamily C v = domInterFamily C v.idx := rfl
@[simp] lemma simpleDomFamily_subset (C : ComplementedFamily.{uᵢ, u, v} I X) (v : SimpleFun I)
    (k : Fin v.len) :
    (@SubsetFamily.subset (Fin v.len) X (eqSetoid (Fin v.len)) _ (simpleDomFamily C v) k) =
      (C.complSubset (v.idx k)).dom := rfl

/-- The domain subset `dom₀(v) := ⋂_{k=1}^n dom_{i_k}` of a simple function `v`. -/
@[expose] def simpleDom (C : ComplementedFamily.{uᵢ, u, v} I X) (v : SimpleFun I) :
    BishopSubset.{u, v} X :=
  @SubsetFamily.interiorInter (Fin v.len) X (eqSetoid (Fin v.len)) _
    (simpleDomFamily C v) ⟨0, v.len.pos⟩

lemma simpleDom_def (C : ComplementedFamily.{uᵢ, u, v} I X) (v : SimpleFun I) :
    simpleDom C v = domInter C v.idx := rfl
@[simp, grind =] lemma simpleDom_toFun (C : ComplementedFamily.{uᵢ, u, v} I X) (v : SimpleFun I)
    (Φ : (simpleDom C v).Carrier) :
    (simpleDom C v).toFun Φ =
      (C.complSubset (v.idx ⟨0, v.len.pos⟩)).dom.toFun (Φ.1 ⟨0, v.len.pos⟩) := rfl
/-- Every coordinate of `Φ : (simpleDom C v).Carrier` maps equivalently to `toFun Φ`. -/
lemma simpleDom_toFun_equiv (C : ComplementedFamily.{uᵢ, u, v} I X) (v : SimpleFun I)
    (Φ : (simpleDom C v).Carrier) (k : Fin v.len) :
    (C.complSubset (v.idx k)).dom.toFun (Φ.1 k) ≈ (simpleDom C v).toFun Φ :=
  Φ.2 k ⟨0, v.len.pos⟩
lemma simpleDom_equiv_iff (C : ComplementedFamily.{uᵢ, u, v} I X) (v : SimpleFun I)
    (Φ Θ : (simpleDom C v).Carrier) : Φ ≈ Θ ↔ ∀ k : Fin v.len, Φ.1 k ≈ Θ.1 k :=
  domInter_equiv_iff C v.idx Φ Θ
lemma exists_simpleDom_equiv_iff (C : ComplementedFamily.{uᵢ, u, v} I X) (v : SimpleFun I)
    (x : X) :
    (∃ Φ : (simpleDom C v).Carrier, (simpleDom C v).toFun Φ ≈ x) ↔
      ∀ k : Fin v.len, (C.complSubset (v.idx k)).InDom x :=
  exists_domInter_equiv_iff C v.idx x
/-- The domain of `SimpleFun.single a i` is equivalent to `(C.complSubset i).dom`. -/
lemma simpleDom_single (C : ComplementedFamily.{uᵢ, u, v} I X) (a : ℝ) (i : I) :
    SubsetEquiv (simpleDom C (SimpleFun.single a i)) (C.complSubset i).dom :=
  subsetEquiv_of_forall_iff fun x ↦ by
    rw [exists_simpleDom_equiv_iff]; exact ⟨fun h ↦ h 0, fun h _ ↦ h⟩
@[simp] lemma simpleDom_smul (C : ComplementedFamily.{uᵢ, u, v} I X) (c : ℝ) (v : SimpleFun I) :
    simpleDom C (SimpleFun.smul c v) = simpleDom C v := rfl
/-- The domain of `v.add w` is subset-equivalent to `(simpleDom C v).inter (simpleDom C w)`. -/
lemma simpleDom_add (C : ComplementedFamily.{uᵢ, u, v} I X) (v w : SimpleFun I) :
    SubsetEquiv (simpleDom C (v.add w)) ((simpleDom C v).inter (simpleDom C w)) := by
  refine subsetEquiv_of_forall_iff fun x ↦ ?_
  rw [exists_inter_equiv_iff, exists_simpleDom_equiv_iff, exists_simpleDom_equiv_iff,
    exists_simpleDom_equiv_iff]
  constructor
  · intro h
    exact ⟨fun k ↦ (SimpleFun.add_idx_castAdd v w k) ▸ h (Fin.castAdd (w.len : ℕ) k),
      fun k ↦ (SimpleFun.add_idx_natAdd v w k) ▸ h (Fin.natAdd (v.len : ℕ) k)⟩
  · rintro ⟨hv, hw⟩ k; dsimp only [SimpleFun.add]
    refine Fin.addCases (m := (v.len : ℕ)) (n := (w.len : ℕ)) (fun j ↦ ?_) (fun j ↦ ?_) k
    · exact (Fin.addCases_left (m := (v.len : ℕ)) (n := (w.len : ℕ)) j :
        Fin.addCases v.idx w.idx (Fin.castAdd (w.len : ℕ) j) = v.idx j) ▸ hv j
    · exact (Fin.addCases_right (m := (v.len : ℕ)) (n := (w.len : ℕ)) j :
        Fin.addCases v.idx w.idx (Fin.natAdd (v.len : ℕ) j) = w.idx j) ▸ hw j

/-- The real-valued partial function `∑_{k=1}^n a_k χ_{i_k}` represented by `v : SimpleFun I`. -/
@[expose]
noncomputable def simplePartialFun (C : ComplementedFamily.{uᵢ, u, v} I X) (v : SimpleFun I) :
    PartialFun.{u, v, 0} X ℝ where
  dom := simpleDom C v
  toFun Φ := ∑ k : Fin v.len, v.coeff k * (charReal (C.complSubset (v.idx k))).toFun (Φ.1 k)
  map_equiv {Φ Θ} h := by
    have hdep := (simpleDom_equiv_iff C v Φ Θ).mp h
    rw [real_equiv_iff]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [(real_equiv_iff _ _).mp ((charReal (C.complSubset (v.idx k))).map_equiv (hdep k))]

@[simp] lemma simplePartialFun_dom (C : ComplementedFamily.{uᵢ, u, v} I X) (v : SimpleFun I) :
    (simplePartialFun C v).dom = simpleDom C v := rfl
@[simp, grind =] lemma simplePartialFun_toFun (C : ComplementedFamily.{uᵢ, u, v} I X)
    (v : SimpleFun I) (Φ : (simpleDom C v).Carrier) :
    (simplePartialFun C v).toFun Φ =
      ∑ k : Fin v.len, v.coeff k * (charReal (C.complSubset (v.idx k))).toFun (Φ.1 k) := rfl

/-- Every simple partial function `simplePartialFun C v` is strongly extensional. -/
theorem simplePartialFun_isSE (C : ComplementedFamily.{uᵢ, u, v} I X) (v : SimpleFun I) :
    (simplePartialFun C v).IsStronglyExtensional := by
  intro Φ Θ hΦΘ
  let Φ' : (simpleDom C v).Carrier := Φ; let Θ' : (simpleDom C v).Carrier := Θ
  have hne : (simplePartialFun C v).toFun Φ' ≠ (simplePartialFun C v).toFun Θ' :=
    (real_neq_iff _ _).mp hΦΘ
  rw [simplePartialFun_toFun, simplePartialFun_toFun] at hne
  have hex : ∃ k : Fin v.len,
      (charReal (C.complSubset (v.idx k))).toFun (Φ'.1 k) ≠
        (charReal (C.complSubset (v.idx k))).toFun (Θ'.1 k) := by
    by_contra hcon; push Not at hcon
    exact hne (Finset.sum_congr rfl fun k _ ↦ by rw [hcon k])
  obtain ⟨k, hk⟩ := hex
  exact neq_respects (simpleDom_toFun_equiv C v Φ' k) (simpleDom_toFun_equiv C v Θ' k)
    (charReal_isSE (C.complSubset (v.idx k)) ((real_neq_iff _ _).mpr hk))

/-- Evaluation of `simplePartialFun` on `SimpleFun.single a i`. -/
lemma simplePartialFun_single_toFun (C : ComplementedFamily.{uᵢ, u, v} I X) (a : ℝ) (i : I)
    (Φ : (simpleDom C (SimpleFun.single a i)).Carrier) :
    (simplePartialFun C (SimpleFun.single a i)).toFun Φ =
      a * (charReal (C.complSubset i)).toFun (Φ.1 0) := by
  rw [simplePartialFun_toFun]; dsimp only [SimpleFun.single]
  exact Fin.sum_univ_one (f := fun k : Fin 1 ↦ a * (charReal (C.complSubset i)).toFun (Φ.1 k))

/-- Single-term correspondence: `simplePartialFun C (SimpleFun.single a i)` is equivalent to
`pSmul a (charReal (C.complSubset i))`. -/
theorem simplePartialFun_single (C : ComplementedFamily.{uᵢ, u, v} I X) (a : ℝ) (i : I) :
    PartialFun.Equiv (simplePartialFun C (SimpleFun.single a i))
      (pSmul a (charReal (C.complSubset i))) := by
  refine partialFun_real_equiv_iff_forall_exists.mpr ⟨fun Φ ↦ ?_, fun z ↦ ?_⟩
  · let Φ' : (simpleDom C (SimpleFun.single a i)).Carrier := Φ
    exact ⟨Φ'.1 0, Setoid.refl _, (simplePartialFun_single_toFun C a i Φ').symm⟩
  · let z' : (C.complSubset i).dom.Carrier := z
    exact ⟨⟨fun _ ↦ z', fun _ _ ↦ Setoid.refl _⟩, Setoid.refl _,
      simplePartialFun_single_toFun C a i ⟨fun _ ↦ z', fun _ _ ↦ Setoid.refl _⟩⟩

/-- Scalar multiplication compatibility: `simplePartialFun C (SimpleFun.smul c v)` is
equivalent to `pSmul c (simplePartialFun C v)`. -/
theorem simplePartialFun_smul (C : ComplementedFamily.{uᵢ, u, v} I X) (c : ℝ) (v : SimpleFun I) :
    PartialFun.Equiv (simplePartialFun C (SimpleFun.smul c v))
      (pSmul c (simplePartialFun C v)) := by
  refine partialFun_real_equiv_iff_dom_inter.mpr ⟨subsetEquiv_refl _, fun p ↦ ?_⟩
  let Φ₁ : (simpleDom C v).Carrier := p.1.1; let Φ₂ : (simpleDom C v).Carrier := p.1.2
  have heq : (simplePartialFun C v).toFun Φ₁ = (simplePartialFun C v).toFun Φ₂ :=
    toFun_eq_of_dom_equiv (simplePartialFun C v) p.2
  change (simplePartialFun C (SimpleFun.smul c v)).toFun Φ₁ = c * (simplePartialFun C v).toFun Φ₂
  rw [← heq]; dsimp only [simplePartialFun, SimpleFun.smul]; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ mul_assoc _ _ _

private lemma charReal_eq_of_idx_eq {A B : ComplementedSubset.{u, v} X} (h : A = B)
    {z₁ : A.dom.Carrier} {z₂ : B.dom.Carrier} (hz : A.dom.toFun z₁ ≈ B.dom.toFun z₂) :
    (charReal A).toFun z₁ = (charReal B).toFun z₂ := by
  subst h; exact (real_equiv_iff _ _).mp ((charReal A).map_equiv (A.dom.inj_of_equiv hz))

/-- Addition compatibility: `simplePartialFun C (v.add w)` is equivalent to
`pAdd (simplePartialFun C v) (simplePartialFun C w)`. -/
theorem simplePartialFun_add (C : ComplementedFamily.{uᵢ, u, v} I X) (v w : SimpleFun I) :
    PartialFun.Equiv (simplePartialFun C (v.add w))
      (pAdd (simplePartialFun C v) (simplePartialFun C w)) := by
  refine partialFun_real_equiv_iff_dom_inter.mpr ⟨simpleDom_add C v w, fun q ↦ ?_⟩
  let Φ : (simpleDom C (v.add w)).Carrier := q.1.1
  let pv : (simpleDom C v).Carrier := q.1.2.1.1; let pw : (simpleDom C w).Carrier := q.1.2.1.2
  have hq : (simpleDom C (v.add w)).toFun Φ ≈ (simpleDom C v).toFun pv := q.2
  have hp : (simpleDom C v).toFun pv ≈ (simpleDom C w).toFun pw := q.1.2.2
  change (simplePartialFun C (v.add w)).toFun Φ =
    (simplePartialFun C v).toFun pv + (simplePartialFun C w).toFun pw
  rw [simplePartialFun_toFun, simplePartialFun_toFun, simplePartialFun_toFun]
  dsimp only [SimpleFun.add]
  refine (sum_pnat_add (m := v.len) (n := w.len) fun k ↦
    (v.add w).coeff k * (charReal (C.complSubset ((v.add w).idx k))).toFun (Φ.1 k)).trans ?_
  congr 1
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [SimpleFun.add_coeff_castAdd]
    exact congrArg (v.coeff k * ·) (charReal_eq_of_idx_eq
      (congrArg C.complSubset (SimpleFun.add_idx_castAdd v w k))
      (Setoid.trans (simpleDom_toFun_equiv C (v.add w) Φ (Fin.castAdd (w.len : ℕ) k))
        (Setoid.trans hq (Setoid.symm (simpleDom_toFun_equiv C v pv k)))))
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [SimpleFun.add_coeff_natAdd]
    exact congrArg (w.coeff k * ·) (charReal_eq_of_idx_eq
      (congrArg C.complSubset (SimpleFun.add_idx_natAdd v w k))
      (Setoid.trans (simpleDom_toFun_equiv C (v.add w) Φ (Fin.natAdd (v.len : ℕ) k))
        (Setoid.trans hq (Setoid.trans hp (Setoid.symm (simpleDom_toFun_equiv C w pw k))))))

/-- Domain-intersection characterization of equivalence of two simple partial functions. -/
theorem simplePartialFun_equiv_iff (C : ComplementedFamily.{uᵢ, u, v} I X) (v w : SimpleFun I) :
    PartialFun.Equiv (simplePartialFun C v) (simplePartialFun C w) ↔
      SubsetEquiv (simpleDom C v) (simpleDom C w) ∧
        ∀ p : ((simpleDom C v).inter (simpleDom C w)).Carrier,
          (simplePartialFun C v).toFun p.1.1 = (simplePartialFun C w).toFun p.1.2 :=
  partialFun_real_equiv_iff_dom_inter

/-- The raw `SimpleFun I`-indexed partial function family before quotienting by `PartialFun.Equiv`.
-/
@[expose] noncomputable def simpleRawFamily (C : ComplementedFamily.{uᵢ, u, v} I X) :
    @PartialFunFamily.{uᵢ, u, v, 0} (SimpleFun I) X ℝ (eqSetoid (SimpleFun I)) _ _ :=
  @PartialFunFamily.mk (SimpleFun I) X ℝ (eqSetoid (SimpleFun I)) _ _
    (@SubsetFamily.mk (SimpleFun I) X (eqSetoid (SimpleFun I)) _ (simpleDom C)
      (fun h ↦ (eqSetoid_r _ _).mp h ▸ SubsetEmbedding.id _) (fun _ a ↦ Setoid.refl a))
    (fun v Φ ↦ (simplePartialFun C v).toFun Φ)
    (fun v {_ _} h ↦ (simplePartialFun C v).map_equiv h)
    (fun {v w} h _ ↦ by have hvw : v = w := (eqSetoid_r v w).mp h; subst hvw; exact Setoid.refl _)

@[simp] lemma simpleRawFamily_partialFun (C : ComplementedFamily.{uᵢ, u, v} I X)
    (v : SimpleFun I) :
    (@PartialFunFamily.partialFun (SimpleFun I) X ℝ (eqSetoid (SimpleFun I)) _ _
      (simpleRawFamily C) v) = simplePartialFun C v := rfl

/-- `simpleRawFamily C` is strongly extensional. -/
lemma simpleRawFamily_isStronglyExtensional (C : ComplementedFamily.{uᵢ, u, v} I X) :
    @PartialFunFamily.IsStronglyExtensional (SimpleFun I) X ℝ (eqSetoid (SimpleFun I)) _ _ _ _
      (simpleRawFamily C) :=
  @PartialFunFamily.IsStronglyExtensional.mk (SimpleFun I) X ℝ (eqSetoid (SimpleFun I)) _ _ _ _ _
    fun v ↦ by rw [simpleRawFamily_partialFun]; exact simplePartialFun_isSE C v

/-- The setoid on `SimpleFun I` identifying simple functions with equivalent partial functions. -/
@[expose, instance_reducible]
noncomputable def simpleIndexSetoid (C : ComplementedFamily.{uᵢ, u, v} I X) :
    Setoid (SimpleFun I) :=
  @partialFunIndexSetoid (SimpleFun I) X ℝ (eqSetoid (SimpleFun I)) _ _ (simpleRawFamily C)

lemma simpleIndexSetoid_r (C : ComplementedFamily.{uᵢ, u, v} I X) (v w : SimpleFun I) :
    (simpleIndexSetoid C).r v w ↔
      PartialFun.Equiv (simplePartialFun C v) (simplePartialFun C w) := Iff.rfl

/-- The set `Simple(Λ(X))` of simple partial functions over `(SimpleFun I, simpleIndexSetoid C)`. -/
@[expose] noncomputable def simpleSet (C : ComplementedFamily.{uᵢ, u, v} I X) :
    @PartialFunFamily.{uᵢ, u, v, 0} (SimpleFun I) X ℝ (simpleIndexSetoid C) _ _ :=
  @PartialFunFamily.reindexedSet (SimpleFun I) X ℝ (eqSetoid (SimpleFun I)) _ _
    (simpleRawFamily C)

lemma simpleSet_def (C : ComplementedFamily.{uᵢ, u, v} I X) :
    simpleSet C =
      @PartialFunFamily.reindexedSet (SimpleFun I) X ℝ (eqSetoid (SimpleFun I)) _ _
        (simpleRawFamily C) := rfl

@[simp] lemma simpleSet_partialFun (C : ComplementedFamily.{uᵢ, u, v} I X) (v : SimpleFun I) :
    (@PartialFunFamily.partialFun (SimpleFun I) X ℝ (simpleIndexSetoid C) _ _ (simpleSet C) v) =
      simplePartialFun C v := rfl

/-- `simpleSet C` is a strongly extensional family of partial functions. -/
theorem simpleSet_isStronglyExtensional (C : ComplementedFamily.{uᵢ, u, v} I X) :
    @PartialFunFamily.IsStronglyExtensional (SimpleFun I) X ℝ (simpleIndexSetoid C) _ _ _ _
      (simpleSet C) :=
  @PartialFunFamily.reindexedSet_isStronglyExtensional (SimpleFun I) X ℝ
    (eqSetoid (SimpleFun I)) _ _ _ _ (simpleRawFamily C) (simpleRawFamily_isStronglyExtensional C)

/-- `simpleSet C` is a set of partial functions. -/
theorem simpleSet_isPartialFunSet (C : ComplementedFamily.{uᵢ, u, v} I X) :
    @PartialFunFamily.IsPartialFunSet (SimpleFun I) X ℝ (simpleIndexSetoid C) _ _
      (simpleSet C) :=
  @PartialFunFamily.reindexedSet_isPartialFunSet (SimpleFun I) X ℝ (eqSetoid (SimpleFun I)) _ _
    (simpleRawFamily C)

end SimpleDomainAndFun

section SimpleRawIntegral
variable {X : Type u} {I : Type uᵢ} [Setoid X] [Inequality X] [Setoid I] [Nonempty X]

/-- The raw pre-integral `∑_{k=1}^n a_k μ(i_k)` of a simple function `v : SimpleFun I` over `M`. -/
@[expose] noncomputable def simpleRawIntegral (M : PreMeasureSpaceStar.{uᵢ, u, v} X I)
    (v : SimpleFun I) : ℝ :=
  ∑ k : Fin v.len, v.coeff k * M.mu (v.idx k)

lemma simpleRawIntegral_def (M : PreMeasureSpaceStar.{uᵢ, u, v} X I) (v : SimpleFun I) :
    simpleRawIntegral M v = ∑ k : Fin v.len, v.coeff k * M.mu (v.idx k) := rfl

@[simp, grind =] lemma simpleRawIntegral_single (M : PreMeasureSpaceStar.{uᵢ, u, v} X I)
    (a : ℝ) (i : I) : simpleRawIntegral M (SimpleFun.single a i) = a * M.mu i := by
  dsimp only [simpleRawIntegral, SimpleFun.single]
  exact Fin.sum_univ_one (f := fun _ : Fin 1 ↦ a * M.mu i)

@[simp, grind =] lemma simpleRawIntegral_smul (M : PreMeasureSpaceStar.{uᵢ, u, v} X I)
    (c : ℝ) (v : SimpleFun I) :
    simpleRawIntegral M (SimpleFun.smul c v) = c * simpleRawIntegral M v := by
  dsimp only [simpleRawIntegral, SimpleFun.smul]; simp only [Finset.mul_sum, mul_assoc]

@[simp, grind =] lemma simpleRawIntegral_add (M : PreMeasureSpaceStar.{uᵢ, u, v} X I)
    (v w : SimpleFun I) :
    simpleRawIntegral M (v.add w) = simpleRawIntegral M v + simpleRawIntegral M w := by
  rw [simpleRawIntegral_def]
  refine (sum_pnat_add (m := v.len) (n := w.len) fun k ↦
    (v.add w).coeff k * M.mu ((v.add w).idx k)).trans ?_
  congr 1
  · exact Finset.sum_congr rfl fun k _ ↦ by
      rw [SimpleFun.add_coeff_castAdd, SimpleFun.add_idx_castAdd]
  · exact Finset.sum_congr rfl fun k _ ↦ by
      rw [SimpleFun.add_coeff_natAdd, SimpleFun.add_idx_natAdd]

end SimpleRawIntegral

/-! ### 4. Iterated Lattice Operations on Pre-Measure Spaces -/

/-- Left-associated fold of a binary operation `op` over a nonempty `Fin (m + 1)` tuple. -/
@[expose] def finFoldBinOp {α : Type*} (op : α → α → α) : (m : ℕ) → (Fin (m + 1) → α) → α
  | 0, f => f 0
  | m + 1, f => op (finFoldBinOp op m (fun k ↦ f (Fin.castAdd 1 k))) (f (Fin.last (m + 1)))

/-- Left-associated fold of a binary operation `op` over a `PNat`-indexed tuple `Fin n → α`. -/
@[expose] def pnatFoldBinOp {α : Type*} (op : α → α → α) : {n : ℕ+} → (Fin n → α) → α
  | ⟨0, h⟩, _ => False.elim (Nat.lt_irrefl 0 h)
  | ⟨m + 1, _⟩, f => finFoldBinOp op m f

private lemma pnatFoldBinOp_one {α : Type*} (op : α → α → α) (f : Fin (1 : ℕ+) → α) :
    pnatFoldBinOp op f = f 0 := rfl

private lemma pnatFoldBinOp_succ {α : Type*} (op : α → α → α) {n : ℕ+}
    (f : Fin (n + 1 : ℕ+) → α) :
    pnatFoldBinOp op f =
      op (pnatFoldBinOp op (fun k : Fin n ↦ f (Fin.castAdd 1 k))) (f (Fin.last n)) := by
  rcases n with ⟨_ | m, hpos⟩; · exact absurd hpos (Nat.lt_irrefl 0)
  · rfl

private lemma forall_fin_castAdd {n : ℕ} {P : Fin (n + 1) → Prop} :
    (∀ k : Fin (n + 1), P k) ↔ (∀ k : Fin n, P (Fin.castAdd 1 k)) ∧ P (Fin.last n) :=
  ⟨fun h ↦ ⟨fun k ↦ h (Fin.castAdd 1 k), h (Fin.last n)⟩, fun ⟨h1, h2⟩ ↦ Fin.lastCases h2 h1⟩

private lemma exists_fin_castAdd {n : ℕ} {P : Fin (n + 1) → Prop} :
    (∃ k : Fin (n + 1), P k) ↔ (∃ k : Fin n, P (Fin.castAdd 1 k)) ∨ P (Fin.last n) :=
  ⟨fun ⟨k, hk⟩ ↦ Fin.lastCases (fun hl ↦ Or.inr hl) (fun j hj ↦ Or.inl ⟨j, hj⟩) k hk,
   fun h ↦ h.elim (fun ⟨k, hk⟩ ↦ ⟨Fin.castAdd 1 k, hk⟩) fun hl ↦ ⟨Fin.last n, hl⟩⟩

private lemma finFold_forall_prop {α : Type*} (op : α → α → α) (P : α → Prop)
    (hop : ∀ a b, P (op a b) ↔ P a ∧ P b) :
    ∀ (m : ℕ) (f : Fin (m + 1) → α), P (finFoldBinOp op m f) ↔ ∀ k, P (f k)
  | 0, f => by dsimp only [finFoldBinOp]; exact ⟨fun h k ↦ Fin.eq_zero k ▸ h, fun h ↦ h 0⟩
  | m + 1, f => by
    rw [finFoldBinOp, hop, finFold_forall_prop op P hop m]
    exact (forall_fin_castAdd (P := fun k ↦ P (f k))).symm

private lemma finFold_dom_exists_prop {α : Type*} (op : α → α → α) (D P : α → Prop)
    (hsub : ∀ a, P a → D a) (hD : ∀ a b, D (op a b) ↔ D a ∧ D b)
    (hP : ∀ a b, P (op a b) ↔ (D a ∧ D b) ∧ (P a ∨ P b)) :
    ∀ (m : ℕ) (f : Fin (m + 1) → α), P (finFoldBinOp op m f) ↔ (∀ k, D (f k)) ∧ ∃ k, P (f k)
  | 0, f => by
    dsimp only [finFoldBinOp]
    exact ⟨fun h ↦ ⟨fun k ↦ hsub _ (Fin.eq_zero k ▸ h), ⟨0, h⟩⟩,
      fun ⟨_, ⟨k, hk⟩⟩ ↦ Fin.eq_zero k ▸ hk⟩
  | m + 1, f => by
    rw [finFoldBinOp, hP, finFold_forall_prop op D hD m,
      finFold_dom_exists_prop op D P hsub hD hP m,
      forall_fin_castAdd (n := m + 1), exists_fin_castAdd (n := m + 1)]
    tauto

private lemma pnatFold_forall_prop {α : Type*} (op : α → α → α) (P : α → Prop)
    (hop : ∀ a b, P (op a b) ↔ P a ∧ P b) {n : ℕ+} (f : Fin n → α) :
    P (pnatFoldBinOp op f) ↔ ∀ k : Fin n, P (f k) := by
  rcases n with ⟨_ | m, hpos⟩; · exact absurd hpos (Nat.lt_irrefl 0)
  · exact finFold_forall_prop op P hop m f

private lemma pnatFold_dom_exists_prop {α : Type*} (op : α → α → α) (D P : α → Prop)
    (hsub : ∀ a, P a → D a) (hD : ∀ a b, D (op a b) ↔ D a ∧ D b)
    (hP : ∀ a b, P (op a b) ↔ (D a ∧ D b) ∧ (P a ∨ P b)) {n : ℕ+} (f : Fin n → α) :
    P (pnatFoldBinOp op f) ↔ (∀ k : Fin n, D (f k)) ∧ ∃ k : Fin n, P (f k) := by
  rcases n with ⟨_ | m, hpos⟩; · exact absurd hpos (Nat.lt_irrefl 0)
  · exact finFold_dom_exists_prop op D P hsub hD hP m f

private lemma finFold_congr {α : Type*} [Setoid α] (op : α → α → α)
    (hcongr : ∀ {a₁ a₂ b₁ b₂ : α}, a₁ ≈ a₂ → b₁ ≈ b₂ → op a₁ b₁ ≈ op a₂ b₂) :
    ∀ (m : ℕ) (f g : Fin (m + 1) → α), (∀ k, f k ≈ g k) →
      finFoldBinOp op m f ≈ finFoldBinOp op m g
  | 0, _, _, h => h 0
  | m + 1, _, _, h =>
    hcongr (finFold_congr op hcongr m _ _ fun k ↦ h (Fin.castAdd 1 k)) (h (Fin.last (m + 1)))

namespace PreMeasureSpaceStar

section DomainsAndIteratedOps
variable {X : Type u} {I : Type uᵢ} [Setoid X] [Inequality X] [Setoid I] [Nonempty X]

/-- Domain equivalence `dom(i ∨ j) ≈ dom(i) ∩ dom(j)` in a pre-measure space. -/
theorem dom_orOp (M : PreMeasureSpaceStar.{uᵢ, u, v} X I) (i j : I) :
    SubsetEquiv (M.complSubset (M.orOp i j)).dom
      ((M.complSubset i).dom.inter (M.complSubset j).dom) :=
  subsetEquiv_trans (ComplementedSubset.dom_congr (M.complSubset_orOp i j))
    (dom_cOr (M.complSubset i) (M.complSubset j))

/-- Domain equivalence `dom(i ∧ j) ≈ dom(i) ∩ dom(j)` in a pre-measure space. -/
theorem dom_andOp (M : PreMeasureSpaceStar.{uᵢ, u, v} X I) (i j : I) :
    SubsetEquiv (M.complSubset (M.andOp i j)).dom
      ((M.complSubset i).dom.inter (M.complSubset j).dom) :=
  subsetEquiv_trans (ComplementedSubset.dom_congr (M.complSubset_andOp i j))
    (dom_cAnd (M.complSubset i) (M.complSubset j))

/-- Domain equivalence `dom(i ~ j) ≈ dom(i) ∩ dom(j)` in a pre-measure space. -/
theorem dom_diffOp (M : PreMeasureSpaceStar.{uᵢ, u, v} X I) (i j : I) :
    SubsetEquiv (M.complSubset (M.diffOp i j)).dom
      ((M.complSubset i).dom.inter (M.complSubset j).dom) :=
  subsetEquiv_trans (ComplementedSubset.dom_congr (M.complSubset_diffOp i j))
    (dom_cDiff (M.complSubset i) (M.complSubset j))

/-- The finite interior intersection `⋂_{k : Fin n} dom(M.complSubset (f k))`. -/
@[expose] def domInter (M : PreMeasureSpaceStar.{uᵢ, u, v} X I) {n : ℕ+} (f : Fin n → I) :
    BishopSubset.{u, v} X :=
  BishopMeasure.domInter M.family f

lemma domInter_def (M : PreMeasureSpaceStar.{uᵢ, u, v} X I) {n : ℕ+} (f : Fin n → I) :
    M.domInter f = BishopMeasure.domInter M.family f := rfl
lemma exists_domInter_equiv_iff (M : PreMeasureSpaceStar.{uᵢ, u, v} X I) {n : ℕ+}
    (f : Fin n → I) (x : X) :
    (∃ Φ : (M.domInter f).Carrier, (M.domInter f).toFun Φ ≈ x) ↔
      ∀ k : Fin n, (M.complSubset (f k)).InDom x :=
  BishopMeasure.exists_domInter_equiv_iff M.family f x

/-- Finite iterated conjunction `⋀_{k : Fin n} f k` in `M`. -/
@[expose] def finAndOp (M : PreMeasureSpaceStar.{uᵢ, u, v} X I) {n : ℕ+} (f : Fin n → I) : I :=
  pnatFoldBinOp M.andOp f

/-- Finite iterated disjunction `⋁_{k : Fin n} f k` in `M`. -/
@[expose] def finOrOp (M : PreMeasureSpaceStar.{uᵢ, u, v} X I) {n : ℕ+} (f : Fin n → I) : I :=
  pnatFoldBinOp M.orOp f

@[simp] lemma finAndOp_one (M : PreMeasureSpaceStar.{uᵢ, u, v} X I) (f : Fin (1 : ℕ+) → I) :
    M.finAndOp f = f 0 := pnatFoldBinOp_one M.andOp f
/-- Inductive step `n + 1` for `M.finAndOp`. -/
lemma finAndOp_succ (M : PreMeasureSpaceStar.{uᵢ, u, v} X I) {n : ℕ+}
    (f : Fin (n + 1 : ℕ+) → I) :
    M.finAndOp f =
      M.andOp (M.finAndOp (fun k : Fin n ↦ f (Fin.castAdd 1 k))) (f (Fin.last n)) :=
  pnatFoldBinOp_succ M.andOp f
@[simp] lemma finOrOp_one (M : PreMeasureSpaceStar.{uᵢ, u, v} X I) (f : Fin (1 : ℕ+) → I) :
    M.finOrOp f = f 0 := pnatFoldBinOp_one M.orOp f
/-- Inductive step `n + 1` for `M.finOrOp`. -/
lemma finOrOp_succ (M : PreMeasureSpaceStar.{uᵢ, u, v} X I) {n : ℕ+}
    (f : Fin (n + 1 : ℕ+) → I) :
    M.finOrOp f =
      M.orOp (M.finOrOp (fun k : Fin n ↦ f (Fin.castAdd 1 k))) (f (Fin.last n)) :=
  pnatFoldBinOp_succ M.orOp f

/-- `M.finAndOp` respects pointwise index equivalence `≈`. -/
theorem finAndOp_congr (M : PreMeasureSpaceStar.{uᵢ, u, v} X I) {n : ℕ+} {f g : Fin n → I}
    (h : ∀ k : Fin n, f k ≈ g k) : M.finAndOp f ≈ M.finAndOp g := by
  rcases n with ⟨_ | m, hpos⟩; · exact absurd hpos (Nat.lt_irrefl 0)
  · exact finFold_congr M.andOp M.andOp_congr m f g h

/-- `M.finOrOp` respects pointwise index equivalence `≈`. -/
theorem finOrOp_congr (M : PreMeasureSpaceStar.{uᵢ, u, v} X I) {n : ℕ+} {f g : Fin n → I}
    (h : ∀ k : Fin n, f k ≈ g k) : M.finOrOp f ≈ M.finOrOp g := by
  rcases n with ⟨_ | m, hpos⟩; · exact absurd hpos (Nat.lt_irrefl 0)
  · exact finFold_congr M.orOp M.orOp_congr m f g h

/-- Pointwise characterization of `InPos` for `M.complSubset (M.finAndOp f)`. -/
theorem inPos_finAndOp_iff (M : PreMeasureSpaceStar.{uᵢ, u, v} X I) {n : ℕ+} (f : Fin n → I)
    (x : X) :
    (M.complSubset (M.finAndOp f)).InPos x ↔ ∀ k : Fin n, (M.complSubset (f k)).InPos x :=
  pnatFold_forall_prop M.andOp (fun i ↦ (M.complSubset i).InPos x)
    (fun a b ↦ by rw [ComplementedSubset.inPos_congr (M.complSubset_andOp a b) x, inPos_cAnd]) f

/-- Pointwise characterization of `InDom` for `M.complSubset (M.finAndOp f)`. -/
theorem inDom_finAndOp_iff (M : PreMeasureSpaceStar.{uᵢ, u, v} X I) {n : ℕ+} (f : Fin n → I)
    (x : X) :
    (M.complSubset (M.finAndOp f)).InDom x ↔ ∀ k : Fin n, (M.complSubset (f k)).InDom x :=
  pnatFold_forall_prop M.andOp (fun i ↦ (M.complSubset i).InDom x)
    (fun a b ↦ by rw [ComplementedSubset.inDom_congr (M.complSubset_andOp a b) x, inDom_cAnd]) f

/-- Pointwise characterization of `InNeg` for `M.complSubset (M.finAndOp f)`. -/
theorem inNeg_finAndOp_iff (M : PreMeasureSpaceStar.{uᵢ, u, v} X I) {n : ℕ+} (f : Fin n → I)
    (x : X) :
    (M.complSubset (M.finAndOp f)).InNeg x ↔
      (∀ k : Fin n, (M.complSubset (f k)).InDom x) ∧
        ∃ k : Fin n, (M.complSubset (f k)).InNeg x :=
  pnatFold_dom_exists_prop M.andOp (fun i ↦ (M.complSubset i).InDom x)
    (fun i ↦ (M.complSubset i).InNeg x) (fun i h ↦ ((M.complSubset i).inDom_iff x).mpr (Or.inr h))
    (fun a b ↦ by rw [ComplementedSubset.inDom_congr (M.complSubset_andOp a b) x, inDom_cAnd])
    (fun a b ↦ by
      rw [ComplementedSubset.inNeg_congr (M.complSubset_andOp a b) x, inNeg_cAnd_iff_inDom]) f

/-- Pointwise characterization of `InNeg` for `M.complSubset (M.finOrOp f)`. -/
theorem inNeg_finOrOp_iff (M : PreMeasureSpaceStar.{uᵢ, u, v} X I) {n : ℕ+} (f : Fin n → I)
    (x : X) :
    (M.complSubset (M.finOrOp f)).InNeg x ↔ ∀ k : Fin n, (M.complSubset (f k)).InNeg x :=
  pnatFold_forall_prop M.orOp (fun i ↦ (M.complSubset i).InNeg x)
    (fun a b ↦ by rw [ComplementedSubset.inNeg_congr (M.complSubset_orOp a b) x, inNeg_cOr]) f

/-- Pointwise characterization of `InDom` for `M.complSubset (M.finOrOp f)`. -/
theorem inDom_finOrOp_iff (M : PreMeasureSpaceStar.{uᵢ, u, v} X I) {n : ℕ+} (f : Fin n → I)
    (x : X) :
    (M.complSubset (M.finOrOp f)).InDom x ↔ ∀ k : Fin n, (M.complSubset (f k)).InDom x :=
  pnatFold_forall_prop M.orOp (fun i ↦ (M.complSubset i).InDom x)
    (fun a b ↦ by rw [ComplementedSubset.inDom_congr (M.complSubset_orOp a b) x, inDom_cOr]) f

/-- Pointwise characterization of `InPos` for `M.complSubset (M.finOrOp f)`. -/
theorem inPos_finOrOp_iff (M : PreMeasureSpaceStar.{uᵢ, u, v} X I) {n : ℕ+} (f : Fin n → I)
    (x : X) :
    (M.complSubset (M.finOrOp f)).InPos x ↔
      (∀ k : Fin n, (M.complSubset (f k)).InDom x) ∧
        ∃ k : Fin n, (M.complSubset (f k)).InPos x :=
  pnatFold_dom_exists_prop M.orOp (fun i ↦ (M.complSubset i).InDom x)
    (fun i ↦ (M.complSubset i).InPos x) (fun i h ↦ ((M.complSubset i).inDom_iff x).mpr (Or.inl h))
    (fun a b ↦ by rw [ComplementedSubset.inDom_congr (M.complSubset_orOp a b) x, inDom_cOr])
    (fun a b ↦ by
      rw [ComplementedSubset.inPos_congr (M.complSubset_orOp a b) x, inPos_cOr_iff_inDom]) f

/-- Domain of `M.finAndOp f` is subset-equivalent to `M.domInter f`. -/
theorem dom_finAndOp (M : PreMeasureSpaceStar.{uᵢ, u, v} X I) {n : ℕ+} (f : Fin n → I) :
    SubsetEquiv (M.complSubset (M.finAndOp f)).dom (M.domInter f) :=
  subsetEquiv_of_forall_iff fun x ↦ by
    rw [M.exists_domInter_equiv_iff, ← (M.complSubset (M.finAndOp f)).inDom_def]
    exact M.inDom_finAndOp_iff f x

/-- Domain of `M.finOrOp f` is subset-equivalent to `M.domInter f`. -/
theorem dom_finOrOp (M : PreMeasureSpaceStar.{uᵢ, u, v} X I) {n : ℕ+} (f : Fin n → I) :
    SubsetEquiv (M.complSubset (M.finOrOp f)).dom (M.domInter f) :=
  subsetEquiv_of_forall_iff fun x ↦ by
    rw [M.exists_domInter_equiv_iff, ← (M.complSubset (M.finOrOp f)).inDom_def]
    exact M.inDom_finOrOp_iff f x

end DomainsAndIteratedOps

/-! ### 5. Lemma 9.2 -/

section Pre10_2
variable {X : Type u} {I : Type uᵢ} [Setoid X] [Inequality X] [Setoid I] [Nonempty X]
  (M : PreMeasureSpaceStar.{uᵢ, u, v} X I)

/-- Lemma 9.2(i): if `λ₀¹(i) ≈ ∅_X`, then `μ(i) = 0`. -/
theorem pre10_2_i {i : I}
    (h : SubsetEquiv (M.complSubset i).pos (BishopSubset.empty X)) : M.mu i = 0 := by
  have hnot : ∀ x : X, ¬ (M.complSubset i).InPos x :=
    (M.complSubset i).pos_subsetEquiv_empty_iff.mp h
  have hdiff_equiv : (M.complSubset (M.diffOp i i)).Equiv (M.complSubset i) := by
    refine ComplementedSubset.equiv_trans (M.complSubset_diffOp i i)
      (ComplementedSubset.equiv_of_pointwise (fun x ↦ ?_) (fun x ↦ ?_))
    · rw [inPos_cDiff]; exact ⟨fun ⟨hp, _⟩ ↦ hp, fun hp ↦ False.elim (hnot x hp)⟩
    · rw [inNeg_cDiff]; have hnx := hnot x; tauto
  have hidx : M.diffOp i i ≈ i := M.inj_equiv hdiff_equiv
  have hpms2 := M.pms2Star i i
  rw [M.mu_congr (M.andOp_idem i), M.mu_congr hidx] at hpms2
  linarith

/-- Lemma 9.2(ii): for `i : Fin n → I` with domain intersection `F = M.domInter i`, there
exists `j : I` representing `(∅_X, F)` with `dom(j) ≈ F` and `μ(j) = 0`. -/
theorem pre10_2_ii {n : ℕ+} (i : Fin n → I) :
    ∃ j : I,
      (M.complSubset j).Equiv
        ⟨BishopSubset.emptyIn.{u, v} X, M.domInter i, fun a _ ↦ PEmpty.elim a.down⟩ ∧
      SubsetEquiv (M.complSubset j).dom (M.domInter i) ∧
      M.mu j = 0 := by
  let a : I := M.finAndOp i
  refine ⟨M.diffOp a a, ?_, ?_, ?_⟩
  · refine ComplementedSubset.equiv_trans (M.complSubset_diffOp a a)
      (ComplementedSubset.equiv_of_pointwise (fun x ↦ ?_) (fun x ↦ ?_))
    · rw [inPos_cDiff, ComplementedSubset.inPos_iff]
      exact ⟨fun h ↦ False.elim ((M.complSubset a).not_inPos_and_inNeg x h),
        fun ⟨e, _⟩ ↦ PEmpty.elim e.down⟩
    · rw [inNeg_cDiff]; dsimp only [ComplementedSubset.InNeg]
      have hnot := (M.complSubset a).not_inPos_and_inNeg x
      have hdom : (M.complSubset a).InDom x ↔
          ∃ Φ : (M.domInter i).Carrier, (M.domInter i).toFun Φ ≈ x := by
        rw [M.exists_domInter_equiv_iff, M.inDom_finAndOp_iff]
      rw [← hdom, (M.complSubset a).inDom_iff]; tauto
  · have hdom_a : SubsetEquiv (M.complSubset a).dom (M.domInter i) := M.dom_finAndOp i
    refine subsetEquiv_trans (M.dom_diffOp a a) (subsetEquiv_of_forall_iff fun x ↦ ?_)
    rw [exists_inter_equiv_iff, ← (M.complSubset a).inDom_def]
    exact ⟨fun ⟨h1, _⟩ ↦ subsetLE_iff_forall_in.mp hdom_a.1 x h1,
      fun h ↦ let ha := subsetLE_iff_forall_in.mp hdom_a.2 x h; ⟨ha, ha⟩⟩
  · refine M.pre10_2_i ((M.complSubset (M.diffOp a a)).pos_subsetEquiv_empty_iff.mpr fun x ↦ ?_)
    rw [ComplementedSubset.inPos_congr (M.complSubset_diffOp a a) x, inPos_cDiff]
    exact (M.complSubset a).not_inPos_and_inNeg x

/-- Lemma 9.2(iii): restricting `λ₀(j)` to `F = M.domInter i` yields an index `k : I` with
`λ₀(k) ≈ (pos(j) ∩ F, neg(j) ∩ F)` and `μ(k) = μ(j)`. -/
theorem pre10_2_iii {n : ℕ+} (i : Fin n → I) (j : I) :
    ∃ k : I,
      (M.complSubset k).Equiv
        ⟨(M.complSubset j).pos.inter (M.domInter i),
         (M.complSubset j).neg.inter (M.domInter i),
         apart_of_subsetLE inter_subsetLE_left inter_subsetLE_left (M.complSubset j).apart⟩ ∧
      M.mu k = M.mu j := by
  obtain ⟨e, he_equiv, _, hmu_e⟩ := M.pre10_2_ii i
  let F := M.domInter i
  have he_pos : ∀ x : X, ¬ (M.complSubset e).InPos x := fun x hx ↦ by
    obtain ⟨a, _⟩ := (ComplementedSubset.inPos_congr he_equiv x).mp hx; exact PEmpty.elim a.down
  have he_neg : ∀ x : X, (M.complSubset e).InNeg x ↔ ∃ Φ : F.Carrier, F.toFun Φ ≈ x :=
    fun x ↦ ComplementedSubset.inNeg_congr he_equiv x
  refine ⟨M.orOp j e, ?_, ?_⟩
  · refine ComplementedSubset.equiv_trans (M.complSubset_orOp j e)
      (ComplementedSubset.equiv_of_pointwise (fun x ↦ ?_) (fun x ↦ ?_))
    · rw [inPos_cOr]; dsimp only [ComplementedSubset.InPos, ComplementedSubset.InNeg]
      rw [exists_inter_equiv_iff]
      have hep : ¬ (M.complSubset e).InPos x := he_pos x
      have hen := he_neg x
      dsimp only [ComplementedSubset.InPos, ComplementedSubset.InNeg] at hep hen
      rw [hen]; tauto
    · rw [inNeg_cOr]; dsimp only [ComplementedSubset.InNeg]
      rw [exists_inter_equiv_iff]
      have hen := he_neg x
      dsimp only [ComplementedSubset.InNeg] at hen
      rw [hen]
  · have hand_pos : SubsetEquiv (M.complSubset (M.andOp j e)).pos (BishopSubset.empty X) := by
      rw [(M.complSubset (M.andOp j e)).pos_subsetEquiv_empty_iff]
      intro x hx
      rw [ComplementedSubset.inPos_congr (M.complSubset_andOp j e) x, inPos_cAnd] at hx
      exact he_pos x hx.2
    have hmu_and : M.mu (M.andOp j e) = 0 := M.pre10_2_i hand_pos
    have hadd := M.pms1_add j e; linarith

/-- Lemma 9.2(iv): if `χ_{i₀} ≤ χ_{j₀}` everywhere on `dom(i₀) ∩ dom(j₀) ∩ M.domInter i`,
then `μ(i₀) ≤ μ(j₀)`. -/
theorem pre10_2_iv {n : ℕ+} (i : Fin n → I) {i₀ j₀ : I}
    (h : ∀ p : (((M.complSubset i₀).dom.inter (M.complSubset j₀).dom).inter (M.domInter i)).Carrier,
      (charReal (M.complSubset i₀)).toFun p.1.1.1.1 ≤
        (charReal (M.complSubset j₀)).toFun p.1.1.1.2) :
    M.mu i₀ ≤ M.mu j₀ := by
  let F := M.domInter i
  obtain ⟨k₁, hk₁_equiv, hmu₁⟩ := M.pre10_2_iii i i₀
  obtain ⟨k₂, hk₂_equiv, hmu₂⟩ := M.pre10_2_iii i j₀
  have hdiff_pos : SubsetEquiv (M.complSubset (M.diffOp k₁ k₂)).pos (BishopSubset.empty X) := by
    rw [(M.complSubset (M.diffOp k₁ k₂)).pos_subsetEquiv_empty_iff]
    intro x hx
    rw [ComplementedSubset.inPos_congr (M.complSubset_diffOp k₁ k₂) x, inPos_cDiff] at hx
    have hx₁ : (M.complSubset i₀).InPos x ∧ ∃ Φ : F.Carrier, F.toFun Φ ≈ x := by
      simpa only [ComplementedSubset.inPos_iff, exists_inter_equiv_iff] using
        (ComplementedSubset.inPos_congr hk₁_equiv x).mp hx.1
    have hx₂ : (M.complSubset j₀).InNeg x ∧ ∃ Φ : F.Carrier, F.toFun Φ ≈ x := by
      simpa only [ComplementedSubset.inNeg_iff, exists_inter_equiv_iff] using
        (ComplementedSubset.inNeg_congr hk₂_equiv x).mp hx.2
    obtain ⟨⟨a₀, ha₀⟩, ⟨Φ, hΦ⟩⟩ := hx₁; obtain ⟨⟨b₀, hb₀⟩, _⟩ := hx₂
    let z₀ : (M.complSubset i₀).dom.Carrier := Sum.inl a₀
    let z₁ : (M.complSubset j₀).dom.Carrier := Sum.inr b₀
    have hz₀ : (M.complSubset i₀).dom.toFun z₀ ≈ x := by
      simpa only [z₀, ComplementedSubset.dom_def, BishopSubset.union_toFun_inl] using ha₀
    have hz₁ : (M.complSubset j₀).dom.toFun z₁ ≈ x := by
      simpa only [z₁, ComplementedSubset.dom_def, BishopSubset.union_toFun_inr] using hb₀
    let p : (((M.complSubset i₀).dom.inter (M.complSubset j₀).dom).inter F).Carrier :=
      ⟨(⟨(z₀, z₁), Setoid.trans hz₀ (Setoid.symm hz₁)⟩, Φ), Setoid.trans hz₀ (Setoid.symm hΦ)⟩
    have hle := h p
    change (charReal (M.complSubset i₀)).toFun z₀ ≤ (charReal (M.complSubset j₀)).toFun z₁ at hle
    rw [charReal_toFun_inl, charReal_toFun_inr] at hle; linarith
  have hmu_diff : M.mu (M.diffOp k₁ k₂) = 0 := M.pre10_2_i hdiff_pos
  have hpms₁ := M.pms2Star k₁ k₂; have hpms₂ := M.pms2Star k₂ k₁
  have hand_mu : M.mu (M.andOp k₁ k₂) = M.mu (M.andOp k₂ k₁) := M.mu_congr (M.andOp_comm k₁ k₂)
  have hnonneg : 0 ≤ M.mu (M.diffOp k₂ k₁) := M.mu_nonneg (M.diffOp k₂ k₁)
  linarith

end Pre10_2

end PreMeasureSpaceStar

namespace PreMeasureSpace

section Pre10_2
variable {X : Type u} {I : Type uᵢ} [Setoid X] [Inequality X] [Setoid I] [Nonempty X]
  (M : PreMeasureSpace.{uᵢ, u, v} X I)

/-- Convenience wrapper for `PreMeasureSpaceStar.pre10_2_i` on a `PreMeasureSpace`. -/
theorem pre10_2_i {i : I}
    (h : SubsetEquiv (M.family.complSubset i).pos (BishopSubset.empty X)) : M.mu i = 0 :=
  M.toStar.pre10_2_i h

/-- Convenience wrapper for `PreMeasureSpaceStar.pre10_2_ii` on a `PreMeasureSpace`. -/
theorem pre10_2_ii {n : ℕ+} (i : Fin n → I) :
    ∃ j : I,
      (M.family.complSubset j).Equiv
        ⟨BishopSubset.emptyIn.{u, v} X, M.toStar.domInter i, fun a _ ↦ PEmpty.elim a.down⟩ ∧
      SubsetEquiv (M.family.complSubset j).dom (M.toStar.domInter i) ∧
      M.mu j = 0 := M.toStar.pre10_2_ii i

/-- Convenience wrapper for `PreMeasureSpaceStar.pre10_2_iii` on a `PreMeasureSpace`. -/
theorem pre10_2_iii {n : ℕ+} (i : Fin n → I) (j : I) :
    ∃ k : I,
      (M.family.complSubset k).Equiv
        ⟨(M.family.complSubset j).pos.inter (M.toStar.domInter i),
         (M.family.complSubset j).neg.inter (M.toStar.domInter i),
         apart_of_subsetLE inter_subsetLE_left inter_subsetLE_left
           (M.family.complSubset j).apart⟩ ∧
      M.mu k = M.mu j := M.toStar.pre10_2_iii i j

/-- Convenience wrapper for `PreMeasureSpaceStar.pre10_2_iv` on a `PreMeasureSpace`. -/
theorem pre10_2_iv {n : ℕ+} (i : Fin n → I) {i₀ j₀ : I}
    (h : ∀ p : (((M.family.complSubset i₀).dom.inter (M.family.complSubset j₀).dom).inter
        (M.toStar.domInter i)).Carrier,
      (charReal (M.family.complSubset i₀)).toFun p.1.1.1.1 ≤
        (charReal (M.family.complSubset j₀)).toFun p.1.1.1.2) :
    M.mu i₀ ≤ M.mu j₀ := M.toStar.pre10_2_iv i h

end Pre10_2

end PreMeasureSpace

end Papers.arxiv_2207_08684.BishopMeasure
