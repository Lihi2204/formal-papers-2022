module

/- Source paper attribution (adapted work): Szabolcs Mikulás,
"Finite Model Properties for Residuated Semigroups", arXiv:2211.11685v1 (2022-11-21),
https://arxiv.org/abs/2211.11685, Copyright © 2022 Szabolcs Mikulás.
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), without warranties (Section 5).
Modified/adapted as an AI-generated Lean 4 formalization. No endorsement implied. -/

public import Papers.arxiv_2211_11685.CounterexampleAlgebra

import Mathlib.Data.Fintype.Pigeonhole

/-!
# Finite-Base Obstructions, Failure of FRP, and Implication FBP for `RRS`

This module proves the main theorem and Section 3 consequences of Szabolcs Mikulás's paper
*Finite Model Properties for Residuated
Semigroups* (`arXiv:2211.11685v1`, dated 2022-11-21) inside `namespace Papers.arxiv_2211_11685`,
verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Any idempotent (`x ≤ x * x ∧ x * x ≤ x`) element in a finitely representable residuated semigroup
satisfies `x ≤ x * (y \ y) * x` (`x ≤ x * ldiv y y * x`), whence the seven-element representable
algebra `mikulasSubalgebra` cannot be represented on any finite base and `RRS` lacks both the
finite representation property (`frp`) and the finite base property (`fbp`) with respect to
implications. We also formalize the observation that every reflexive-unit and square-representable
algebra validates `(x ≤ x * x ∧ x * x ≤ x) → x ≤ x * (y \ y) * x`, alongside the formal
predicates for open Problems 3.1 and 3.2 (including square finite-base representability
`IsSquareFinitelyRepresentable` for `RRS^□`) and concrete witnesses on `ℕ` and `Bool`.

## Main declarations

- `Papers.arxiv_2211_11685.finiteBase_idempotent_implies_ldiv_self`,
  `Papers.arxiv_2211_11685.subalgebra_finiteBase_idempotent_implies_ldiv_self`,
  `Papers.arxiv_2211_11685.isRepresentedBy_finite_idempotent_implies_ldiv_self`,
  `Papers.arxiv_2211_11685.isFinitelyRepresentable_idempotent_implies_ldiv_self`: path-expansion
  and pigeonhole proof that every finitely representable residuated semigroup satisfies
  `(x ≤ x * x ∧ x * x ≤ x) → x ≤ x * ldiv y y * x`.
- `Papers.arxiv_2211_11685.mikulasSubalgebra_not_isRepresentedBy_finite`,
  `Papers.arxiv_2211_11685.mikulasSubalgebra_not_isFinitelyRepresentable`,
  `Papers.arxiv_2211_11685.closure_elemA_elemB_not_isFinitelyRepresentable`: non-representability
  of `mikulasSubalgebra` (`Subalgebra.closure {elemA, elemB}`) on any finite base in any universe.
- `Papers.arxiv_2211_11685.exists_finite_representable_not_finitely_representable`,
  `Papers.arxiv_2211_11685.exists_finite_representable_not_finitely_representable_ulift`,
  `Papers.arxiv_2211_11685.not_hasFiniteRepresentationProperty_RRS`,
  `Papers.arxiv_2211_11685.not_hasFiniteRepresentationPropertyFor_RRS`,
  `hasFiniteRepresentationProperty_iff_for`: Theorem 2.1, failure of `frp` for `RRS`, and
  universe-invariance of `frp`.
- `Papers.arxiv_2211_11685.Term`, `Papers.arxiv_2211_11685.AtomicFormula`,
  `Papers.arxiv_2211_11685.Implication`,
  `Papers.arxiv_2211_11685.HasFiniteBasePropertyImplications`,
  `Papers.arxiv_2211_11685.HasFiniteBasePropertyAtomic`,
  `Papers.arxiv_2211_11685.hasFiniteBasePropertyAtomic_of_hasFiniteBasePropertyImplications`,
  `Papers.arxiv_2211_11685.HasFiniteBasePropertyImplicationsFor`,
  `Papers.arxiv_2211_11685.HasFiniteBasePropertyAtomicFor`,
  `Papers.arxiv_2211_11685.mikulasImplication`: syntax, semantics, finite base properties, and
  Equation (7).
- `Papers.arxiv_2211_11685.mikulasImplication_not_valid_RRS`,
  `Papers.arxiv_2211_11685.mikulasImplication_validIn_finiteBase`,
  `Papers.arxiv_2211_11685.not_hasFiniteBasePropertyImplications_RRS`,
  `Papers.arxiv_2211_11685.not_hasFiniteBasePropertyImplicationsFor_RRS`: failure of the finite
  base property with respect to implications for `RRS`.
- `Papers.arxiv_2211_11685.RrsHasAtomicFiniteBaseProperty`,
  `Papers.arxiv_2211_11685.RrsSquareHasFiniteRepresentationProperty`,
  `Papers.arxiv_2211_11685.rrsSquareHasFiniteRepresentationProperty_iff_zero`,
  `Papers.arxiv_2211_11685.RrsSquareHasFiniteBasePropertyImplications`,
  `Papers.arxiv_2211_11685.RrsSquareHasFiniteBasePropertyAtomic`,
  `Papers.arxiv_2211_11685.RrsSquareHasWeakFiniteRepresentationProperty`,
  `Papers.arxiv_2211_11685.RrsSquareHasWeakFiniteBasePropertyImplications`,
  `Papers.arxiv_2211_11685.RrsSquareHasWeakFiniteBasePropertyAtomic`: open problem predicates
  (Problems 3.1 and 3.2) and their structural comparisons (`IsSquareFinitelyRepresentable` vs
  `IsFinitelyRepresentable`).
- `Papers.arxiv_2211_11685.reflUnit_dense_implies_ldiv_self`,
  `Papers.arxiv_2211_11685.reflUnit_dense_implies_rdiv_self`,
  `Papers.arxiv_2211_11685.mikulasImplication_validIn_of_isReflRepresentedBy`,
  `Papers.arxiv_2211_11685.mikulasImplication_validIn_reflRepresentable`,
  `Papers.arxiv_2211_11685.mikulasImplication_validIn_squareRepresentable`,
  `Papers.arxiv_2211_11685.exists_infinite_squareRepresentable_validating_mikulasImplication`,
  `Papers.arxiv_2211_11685.exists_finite_squareRepresentable_witness`: validity of Equation (7)
  for all reflexive-unit and square-representable residuated semigroups (`RRS^□`) and concrete
  witnesses on `ℕ` and `Bool`.

## Source correspondence

Corresponds to Section 2 (, lines 274–396) and Section 3 (,
lines 398–420) of `main.tex` (`arXiv:2211.11685v1`, dated
2022-11-21):

-  (lines 274–276, 387–396):
  `finiteBase_idempotent_implies_ldiv_self`, `mikulasSubalgebra_not_isRepresentedBy_finite`,
  `mikulasSubalgebra_not_isFinitelyRepresentable`,
  `closure_elemA_elemB_not_isFinitelyRepresentable`,
  `exists_finite_representable_not_finitely_representable`,
  `not_hasFiniteRepresentationProperty_RRS`, `hasFiniteRepresentationProperty_iff_for`.
- Section 3 (, lines 399–404): `Term`, `AtomicFormula`, `Implication`,
  `HasFiniteBasePropertyImplications`, `mikulasImplication`, `mikulasImplication_not_valid_RRS`,
  `mikulasImplication_validIn_finiteBase`, `not_hasFiniteBasePropertyImplications_RRS`.
- Section 3 Problem 3.1 (lines 408–410): `HasFiniteBasePropertyAtomic`,
  `RrsHasAtomicFiniteBaseProperty`.
- Section 3 `RRS^□` observation and Problem 3.2 (lines 412–419):
  `reflUnit_dense_implies_ldiv_self`, `reflUnit_dense_implies_rdiv_self`,
  `mikulasImplication_validIn_of_isReflRepresentedBy`,
  `mikulasImplication_validIn_reflRepresentable`,
  `mikulasImplication_validIn_squareRepresentable`, `RrsSquareHasFiniteRepresentationProperty`,
  `rrsSquareHasFiniteRepresentationProperty_iff_zero`,
  `RrsSquareHasFiniteBasePropertyImplications`, `RrsSquareHasFiniteBasePropertyAtomic`,
  `RrsSquareHasWeakFiniteRepresentationProperty`,
  `RrsSquareHasWeakFiniteBasePropertyImplications`,
  `RrsSquareHasWeakFiniteBasePropertyAtomic`,
  `exists_infinite_squareRepresentable_validating_mikulasImplication`,
  `exists_finite_squareRepresentable_witness`.

## Formalization notes

None in this module; see `README.md` (`## Formalization Notes`) and `CounterexampleAlgebra.lean`
for the axis-transposition note on Tables 1 and 2 of Section 2.
-/

public section

namespace Papers.arxiv_2211_11685

open scoped SetRel _root_.ResiduatedSemigroup.ULift
open _root_.ResiduatedSemigroup

universe u v

section FiniteBasePigeonhole

/-- Any finite nonempty path along a transitive element `x` (`x * x ≤ x`) collapses to a single
pair in `x`. -/
private lemma rel_mem_of_trans_path {V : Type v} {W : SetRel V V} [W.IsTrans]
    {x : RelPower W} (htrans : x * x ≤ x) (z : ℕ → V)
    (hz : ∀ k : ℕ, (z k, z (k + 1)) ∈ x) :
    ∀ {a b : ℕ}, a < b → (z a, z b) ∈ x := by
  intro a b hab
  induction hab with
  | refl => exact hz a
  | @step m _ ih => exact htrans ((RelPower.mem_mul_iff x x (z a, z (m + 1))).mpr ⟨z m, ih, hz m⟩)

/-- Path-expansion and pigeonhole obstruction: in `RelPower W` over a finite base `relField W`, any
`x` with `x ≤ x * x` (density) and `x * x ≤ x` (transitivity) satisfies `x ≤ x * ldiv y y * x`
for every `y`. -/
public theorem finiteBase_idempotent_implies_ldiv_self {V : Type v} {W : SetRel V V} [W.IsTrans]
    (hfin : (relField W).Finite) (x y : RelPower W)
    (hdense : x ≤ x * x) (htrans : x * x ≤ x) :
    x ≤ x * ldiv y y * x := by
  classical
  rintro ⟨u, v⟩ huv
  let State : Type v := {p : V // p ∈ relField W ∧ (p, v) ∈ x}
  have huField : u ∈ relField W := (RelPower.subset_relField_prod_relField x huv).1
  let p0 : State := ⟨u, huField, huv⟩
  have hstep : ∀ s : State, ∃ w : V, (s.1, w) ∈ x ∧ w ∈ relField W ∧ (w, v) ∈ x := by
    intro s
    obtain ⟨w, hsw, hwv⟩ := (RelPower.mem_mul_iff x x (s.1, v)).mp (hdense s.2.2)
    exact ⟨w, hsw, (RelPower.subset_relField_prod_relField x hwv).1, hwv⟩
  let next : State → State := fun s ↦
    ⟨Classical.choose (hstep s), (Classical.choose_spec (hstep s)).2⟩
  let seq : ℕ → State := Nat.rec p0 (fun _ prev ↦ next prev)
  have hseq_step : ∀ k : ℕ, ((seq k).1, (seq (k + 1)).1) ∈ x := fun k ↦
    (Classical.choose_spec (hstep (seq k))).1
  have : Finite (relField W) := hfin.to_subtype
  obtain ⟨m, n, hne, heq⟩ :=
    Finite.exists_ne_map_eq_of_infinite
      (fun k : ℕ ↦ (⟨(seq k).1, (seq k).2.1⟩ : relField W))
  have hcoord : ∀ a b : ℕ, a < b → (seq a).1 = (seq b).1 → (u, v) ∈ x * ldiv y y * x := by
    intro a b hab heq_ab
    let c : V := (seq a).1
    have hcc_x : (c, c) ∈ x := by
      have hpath := rel_mem_of_trans_path htrans (fun k ↦ (seq k).1) hseq_step hab
      change ((seq a).1, (seq b).1) ∈ x at hpath
      rwa [← heq_ab] at hpath
    have huc : (u, c) ∈ x := by
      rcases Nat.eq_zero_or_pos a with rfl | ha
      · have huc_eq : u = c := rfl
        rwa [huc_eq]
      · exact rel_mem_of_trans_path htrans (fun k ↦ (seq k).1) hseq_step ha
    have hcc_W : (c, c) ∈ W := x.2 hcc_x
    have hcc_ldiv : (c, c) ∈ ldiv y y :=
      (RelPower.mem_ldiv_iff y y (c, c)).mpr ⟨hcc_W, fun _ hw ↦ hw⟩
    have hcv : (c, v) ∈ x := by
      change ((seq a).1, v) ∈ x
      rw [heq_ab]
      exact (seq b).2.2
    have huc_ldiv : (u, c) ∈ x * ldiv y y :=
      (RelPower.mem_mul_iff x (ldiv y y) (u, c)).mpr ⟨c, huc, hcc_ldiv⟩
    exact (RelPower.mem_mul_iff (x * ldiv y y) x (u, v)).mpr ⟨c, huc_ldiv, hcv⟩
  have heq_val : (seq m).1 = (seq n).1 := congrArg (Subtype.val : relField W → V) heq
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hcoord m n hlt heq_val
  · exact hcoord n m hgt heq_val.symm

/-- Subalgebra specialization of `finiteBase_idempotent_implies_ldiv_self`. -/
public theorem subalgebra_finiteBase_idempotent_implies_ldiv_self {V : Type v} {W : SetRel V V}
    [W.IsTrans] (hfin : (relField W).Finite) (B : Subalgebra (RelPower W)) (x y : B)
    (hdense : x ≤ x * x) (htrans : x * x ≤ x) :
    x ≤ x * ldiv y y * x :=
  finiteBase_idempotent_implies_ldiv_self hfin (x : RelPower W) (y : RelPower W) hdense htrans

/-- Any residuated semigroup `A` represented on a finite base `W` (`(relField W).Finite`)
satisfies `(x ≤ x * x ∧ x * x ≤ x) → x ≤ x * ldiv y y * x` for all `x, y : A`. -/
public theorem isRepresentedBy_finite_idempotent_implies_ldiv_self {A : Type u}
    [ResiduatedSemigroup A] {V : Type v} {W : SetRel V V} [W.IsTrans]
    (hfin : (relField W).Finite) (hrep : IsRepresentedBy A W) (x y : A)
    (hdense : x ≤ x * x) (htrans : x * x ≤ x) :
    x ≤ x * ldiv y y * x := by
  rcases (isRepresentedBy_iff W).mp hrep with ⟨f, hle, hmul, hldiv, _⟩
  have hdenseF : f x ≤ f x * f x := by
    rw [← hmul]; exact (hle _ _).mpr hdense
  have htransF : f x * f x ≤ f x := by
    rw [← hmul]; exact (hle _ _).mpr htrans
  have hresF := finiteBase_idempotent_implies_ldiv_self hfin (f x) (f y) hdenseF htransF
  rw [← hldiv, ← hmul, ← hmul] at hresF
  exact (hle _ _).mp hresF

/-- Every finitely representable residuated semigroup satisfies
`(x ≤ x * x ∧ x * x ≤ x) → x ≤ x * ldiv y y * x` for all `x, y`. -/
public theorem isFinitelyRepresentable_idempotent_implies_ldiv_self {A : Type u}
    [ResiduatedSemigroup A] (hfinrep : IsFinitelyRepresentable A) (x y : A)
    (hdense : x ≤ x * x) (htrans : x * x ≤ x) :
    x ≤ x * ldiv y y * x := by
  rcases (isFinitelyRepresentable_iff A).mp hfinrep with ⟨V, _, W, _, hrep⟩
  exact isRepresentedBy_finite_idempotent_implies_ldiv_self (Set.toFinite _) hrep x y hdense htrans

end FiniteBasePigeonhole

section MainTheorem

/-- `mikulasSubalgebra` cannot be represented on any transitive relation with a finite base
(across arbitrary universes `Type v`). -/
public theorem mikulasSubalgebra_not_isRepresentedBy_finite {V : Type v} (W : SetRel V V)
    [W.IsTrans] (hfin : (relField W).Finite) : ¬ IsRepresentedBy mikulasSubalgebra W := by
  intro hrep
  have hdense : genA ≤ genA * genA := by rw [genA_mul_self]
  have htrans : genA * genA ≤ genA := by rw [genA_mul_self]
  exact not_genA_le_mul_ldiv_mul
    (isRepresentedBy_finite_idempotent_implies_ldiv_self hfin hrep genA genB hdense htrans)

/-- `mikulasSubalgebra` is not finitely representable. -/
public theorem mikulasSubalgebra_not_isFinitelyRepresentable :
    ¬ IsFinitelyRepresentable mikulasSubalgebra := by
  intro hfinrep
  rcases (isFinitelyRepresentable_iff mikulasSubalgebra).mp hfinrep with ⟨V, _, W, _, hrep⟩
  exact mikulasSubalgebra_not_isRepresentedBy_finite W (Set.toFinite _) hrep

/-- The subalgebra generated by `{elemA, elemB}` is not finitely representable. -/
public theorem closure_elemA_elemB_not_isFinitelyRepresentable :
    ¬ IsFinitelyRepresentable
        (Subalgebra.closure ({elemA, elemB} : Set (RelPower mikulasUnit))) :=
  mikulasSubalgebra_eq_closure ▸ mikulasSubalgebra_not_isFinitelyRepresentable

/-- Theorem 2.1: there exists a finite representable residuated semigroup
that cannot be represented on a finite base. -/
public theorem exists_finite_representable_not_finitely_representable :
    ∃ (A : Type) (inst : ResiduatedSemigroup A),
      Finite A ∧ @IsRepresentable A inst ∧ ¬ IsFinitelyRepresentable A :=
  ⟨mikulasSubalgebra, inferInstance, inferInstance,
    mikulasSubalgebra_isRepresentable, mikulasSubalgebra_not_isFinitelyRepresentable⟩

/-- Canonical isomorphism `A ≃ ULift.{u} A` for any residuated semigroup `A`. -/
private def uliftIso (A : Type v) [ResiduatedSemigroup A] : Iso A (ULift.{u} A) :=
  Iso.mk Equiv.ulift.symm
    (isIso_iff.mpr
      ⟨fun _ _ ↦ ulift_le_iff,
       fun x y ↦ ULift.ext (ulift_mul_down (ULift.up.{u} x) (ULift.up.{u} y)).symm,
       fun x y ↦ ULift.ext (ulift_ldiv_down (ULift.up.{u} x) (ULift.up.{u} y)).symm,
       fun x y ↦ ULift.ext (ulift_rdiv_down (ULift.up.{u} x) (ULift.up.{u} y)).symm⟩)

/-- Canonical isomorphism `mikulasSubalgebra ≃ ULift.{u} mikulasSubalgebra`. -/
private def mikulasSubalgebraULiftIso : Iso mikulasSubalgebra (ULift.{u} mikulasSubalgebra) :=
  uliftIso mikulasSubalgebra

private lemma mikulasSubalgebra_ulift_isRepresentable :
    IsRepresentable.{u} (ULift.{u} mikulasSubalgebra) := by
  let W' : SetRel (ULift.{u} (ℚ × Fin 2)) (ULift.{u} (ℚ × Fin 2)) :=
    {p | (p.1.down, p.2.down) ∈ mikulasUnit}
  have hT' : W'.IsTrans := ⟨fun _ _ _ h1 h2 ↦ mikulasUnit.trans h1 h2⟩
  let eField : relField mikulasUnit ≃ relField W' :=
    { toFun := fun a ↦ ⟨ULift.up a.1, by
        rcases a.2 with ⟨b, hab⟩ | ⟨b, hba⟩
        · exact Or.inl ⟨ULift.up b, hab⟩
        · exact Or.inr ⟨ULift.up b, hba⟩⟩
      invFun := fun b ↦ ⟨b.1.down, by
        rcases b.2 with ⟨c, hbc⟩ | ⟨c, hcb⟩
        · exact Or.inl ⟨c.down, hbc⟩
        · exact Or.inr ⟨c.down, hcb⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hrep0 : IsRepresentedBy mikulasSubalgebra mikulasUnit :=
    (isRepresentedBy_iff mikulasUnit).mpr
      ⟨Subtype.val, fun _ _ ↦ Iff.rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  have hrepW' : IsRepresentedBy mikulasSubalgebra W' :=
    isRepresentedBy_of_fieldEquiv eField (fun _ _ ↦ Iff.rfl) hrep0
  exact (isRepresentable_iff _).mpr ⟨ULift.{u} (ℚ × Fin 2), W', hT',
    isRepresentedBy_of_iso mikulasSubalgebraULiftIso hrepW'⟩

private lemma mikulasSubalgebra_ulift_not_isFinitelyRepresentable :
    ¬ IsFinitelyRepresentable.{u} (ULift.{u} mikulasSubalgebra) := by
  intro hfinrep
  rcases (isFinitelyRepresentable_iff _).mp hfinrep with ⟨V, _, W, _, hrep⟩
  exact mikulasSubalgebra_not_isRepresentedBy_finite W (Set.toFinite _)
    (isRepresentedBy_of_iso mikulasSubalgebraULiftIso.symm hrep)

/-- In every universe `Type u`, there exists a finite representable residuated semigroup that cannot
be represented on a finite base. -/
public theorem exists_finite_representable_not_finitely_representable_ulift :
    ∃ (A : Type u) (inst : ResiduatedSemigroup A),
      Finite A ∧ @IsRepresentable A inst ∧ ¬ IsFinitelyRepresentable A :=
  ⟨ULift.{u} mikulasSubalgebra, inferInstance, Finite.of_equiv _ Equiv.ulift.symm,
    mikulasSubalgebra_ulift_isRepresentable.{u},
    mikulasSubalgebra_ulift_not_isFinitelyRepresentable.{u}⟩

/-- The class `RRS` of representable residuated semigroups lacks the finite representation
property (`frp`). -/
public theorem not_hasFiniteRepresentationProperty_RRS :
    ¬ HasFiniteRepresentationProperty := fun hfrp ↦
  mikulasSubalgebra_not_isFinitelyRepresentable
    ((hasFiniteRepresentationProperty_iff.mp hfrp)
      mikulasSubalgebra mikulasSubalgebra_isRepresentable)

/-- The class `RRS` of representable residuated semigroups lacks the finite representation
property (`frp`) in every universe `Type u`. -/
public theorem not_hasFiniteRepresentationPropertyFor_RRS :
    ¬ HasFiniteRepresentationPropertyFor.{u}
      (fun A [ResiduatedSemigroup A] ↦ IsRepresentable A)
      (fun A [ResiduatedSemigroup A] ↦ IsFinitelyRepresentable A) := fun hfrp ↦
  mikulasSubalgebra_ulift_not_isFinitelyRepresentable.{u}
    ((hasFiniteRepresentationPropertyFor_iff.mp hfrp) (ULift.{u} mikulasSubalgebra)
      (Finite.of_equiv _ Equiv.ulift.symm) mikulasSubalgebra_ulift_isRepresentable.{u})

/-- Transport a `ResiduatedSemigroup` structure along a bijection `e : A ≃ B`. -/
@[instance_reducible]
private def equivTransportResiduatedSemigroup {A : Type u} {B : Type v}
    [ResiduatedSemigroup A] (e : A ≃ B) : ResiduatedSemigroup B where
  le x y := e.symm x ≤ e.symm y
  lt x y := e.symm x < e.symm y
  le_refl x := le_refl (e.symm x)
  le_trans _ _ _ h1 h2 := le_trans h1 h2
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
  le_antisymm _ _ h1 h2 := e.symm.injective (le_antisymm h1 h2)
  mul x y := e (e.symm x * e.symm y)
  mul_assoc x y z := by
    change e (e.symm (e (e.symm x * e.symm y)) * e.symm z) =
      e (e.symm x * e.symm (e (e.symm y * e.symm z)))
    simp only [Equiv.symm_apply_apply]
    exact congrArg e (mul_assoc _ _ _)
  ldiv x y := e (ldiv (e.symm x) (e.symm y))
  rdiv x y := e (rdiv (e.symm x) (e.symm y))
  mul_le_iff_le_rdiv x y z := by
    change e.symm (e (e.symm x * e.symm y)) ≤ e.symm z ↔
      e.symm x ≤ e.symm (e (rdiv (e.symm z) (e.symm y)))
    simp only [Equiv.symm_apply_apply]
    exact _root_.ResiduatedSemigroup.mul_le_iff_le_rdiv _ _ _
  mul_le_iff_le_ldiv x y z := by
    change e.symm (e (e.symm x * e.symm y)) ≤ e.symm z ↔
      e.symm y ≤ e.symm (e (ldiv (e.symm x) (e.symm z)))
    simp only [Equiv.symm_apply_apply]
    exact _root_.ResiduatedSemigroup.mul_le_iff_le_ldiv _ _ _

/-- Canonical isomorphism `A ≃ B` into the transported `ResiduatedSemigroup` structure. -/
private def equivTransportIso {A : Type u} {B : Type v}
    [ResiduatedSemigroup A] (e : A ≃ B) :
    @Iso A B _ (equivTransportResiduatedSemigroup e) :=
  @Iso.mk A B _ (equivTransportResiduatedSemigroup e) e <|
    (@isIso_iff A B _ (equivTransportResiduatedSemigroup e) e).mpr
      ⟨fun x y ↦ by
        change e.symm (e x) ≤ e.symm (e y) ↔ x ≤ y
        simp only [Equiv.symm_apply_apply],
       fun x y ↦ by
        change e (x * y) = e (e.symm (e x) * e.symm (e y))
        simp only [Equiv.symm_apply_apply],
       fun x y ↦ by
        change e (ldiv x y) = e (ldiv (e.symm (e x)) (e.symm (e y)))
        simp only [Equiv.symm_apply_apply],
       fun x y ↦ by
        change e (rdiv x y) = e (rdiv (e.symm (e x)) (e.symm (e y)))
        simp only [Equiv.symm_apply_apply]⟩

/-- Universe-invariance of `frp`: `HasFiniteRepresentationProperty` (`Type 0`) is equivalent to
`HasFiniteRepresentationPropertyFor.{u}` for `IsRepresentable` and `IsFinitelyRepresentable`
in any universe `Type u`. -/
public theorem hasFiniteRepresentationProperty_iff_for :
    HasFiniteRepresentationProperty ↔
      HasFiniteRepresentationPropertyFor.{u}
        (fun A [ResiduatedSemigroup A] ↦ IsRepresentable A)
        (fun A [ResiduatedSemigroup A] ↦ IsFinitelyRepresentable A) := by
  rw [hasFiniteRepresentationPropertyFor_iff]
  change _root_.ResiduatedSemigroup.HasFiniteRepresentationProperty ↔ _
  rw [_root_.ResiduatedSemigroup.hasFiniteRepresentationProperty_iff]
  constructor
  · intro h A _ hfin hrep
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin A
    let instFin := equivTransportResiduatedSemigroup e
    let iso := equivTransportIso e
    exact @isFinitelyRepresentable_of_iso (Fin n) A instFin _ iso.symm
      (@h (Fin n) instFin inferInstance
        (@isRepresentable_of_iso A (Fin n) _ instFin iso hrep))
  · intro h A _ _ hrep
    let iso : Iso A (ULift.{u} A) := uliftIso.{u, 0} A
    exact isFinitelyRepresentable_of_iso iso.symm
      (h (ULift.{u} A) (Finite.of_equiv _ Equiv.ulift.symm)
        (isRepresentable_of_iso iso hrep))

end MainTheorem

section ImplicationsAndSquareSubclass

/-- First-order algebraic terms in the signature `(·, \, /)` over variables in `α`. -/
public abbrev Term := _root_.ResiduatedSemigroup.Term

/-- An atomic inequality `lhs ≤ rhs` between residuated semigroup terms. -/
public abbrev AtomicFormula := _root_.ResiduatedSemigroup.AtomicFormula

/-- A Horn implication (quasi-inequality) `premises → conclusion` of atomic inequalities. -/
public abbrev Implication := _root_.ResiduatedSemigroup.Implication

/-- The finite base property (`fbp`) for `RRS` with respect to implications. -/
public abbrev HasFiniteBasePropertyImplications :=
  _root_.ResiduatedSemigroup.HasFiniteBasePropertyImplications

/-- The finite base property (`fbp`) for `RRS` with respect to atomic formulas `t ≤ s`. -/
public abbrev HasFiniteBasePropertyAtomic :=
  _root_.ResiduatedSemigroup.HasFiniteBasePropertyAtomic

/-- The finite base property for implications implies the finite base property for atomic
formulas. -/
public theorem hasFiniteBasePropertyAtomic_of_hasFiniteBasePropertyImplications
    (h : HasFiniteBasePropertyImplications) : HasFiniteBasePropertyAtomic :=
  _root_.ResiduatedSemigroup.hasFiniteBasePropertyAtomic_of_hasFiniteBasePropertyImplications h

/-- Parametric finite base property (`fbp`) for a class `K` of representable algebras relative to
a finite-base subclass `Kfin` with respect to implications. -/
public def HasFiniteBasePropertyImplicationsFor
    (K Kfin : ∀ (A : Type u) [ResiduatedSemigroup A], Prop) : Prop :=
  ∀ {α : Type} (ψ : Implication α),
    (∀ (A : Type u) [ResiduatedSemigroup A], K A → Kfin A → ψ.ValidIn A) →
      (∀ (A : Type u) [ResiduatedSemigroup A], K A → ψ.ValidIn A)

/-- Definitional unfolding of `HasFiniteBasePropertyImplicationsFor`. -/
@[simp, grind =]
public lemma hasFiniteBasePropertyImplicationsFor_iff
    {K Kfin : ∀ (A : Type u) [ResiduatedSemigroup A], Prop} :
    HasFiniteBasePropertyImplicationsFor K Kfin ↔
      ∀ {α : Type} (ψ : Implication α),
        (∀ (A : Type u) [ResiduatedSemigroup A], K A → Kfin A → ψ.ValidIn A) →
          (∀ (A : Type u) [ResiduatedSemigroup A], K A → ψ.ValidIn A) :=
  Iff.rfl

/-- Parametric finite base property (`fbp`) for a class `K` of representable algebras relative to
a finite-base subclass `Kfin` with respect to atomic formulas `t ≤ s`. -/
public def HasFiniteBasePropertyAtomicFor
    (K Kfin : ∀ (A : Type u) [ResiduatedSemigroup A], Prop) : Prop :=
  ∀ {α : Type} (φ : AtomicFormula α),
    (∀ (A : Type u) [ResiduatedSemigroup A], K A → Kfin A → φ.ValidIn A) →
      (∀ (A : Type u) [ResiduatedSemigroup A], K A → φ.ValidIn A)

/-- Definitional unfolding of `HasFiniteBasePropertyAtomicFor`. -/
@[simp, grind =]
public lemma hasFiniteBasePropertyAtomicFor_iff
    {K Kfin : ∀ (A : Type u) [ResiduatedSemigroup A], Prop} :
    HasFiniteBasePropertyAtomicFor K Kfin ↔
      ∀ {α : Type} (φ : AtomicFormula α),
        (∀ (A : Type u) [ResiduatedSemigroup A], K A → Kfin A → φ.ValidIn A) →
          (∀ (A : Type u) [ResiduatedSemigroup A], K A → φ.ValidIn A) :=
  Iff.rfl

/-- Every class having the parametric finite base property with respect to implications also has
the parametric finite base property with respect to atomic formulas. -/
public theorem hasFiniteBasePropertyAtomicFor_of_hasFiniteBasePropertyImplicationsFor
    {K Kfin : ∀ (A : Type u) [ResiduatedSemigroup A], Prop}
    (hfbp : HasFiniteBasePropertyImplicationsFor.{u} K Kfin) :
    HasFiniteBasePropertyAtomicFor.{u} K Kfin := by
  intro α φ hfin A _ hK
  rw [AtomicFormula.validIn_iff]
  intro env
  have hvalid : Implication.ValidIn A ⟨[], φ⟩ :=
    (hasFiniteBasePropertyImplicationsFor_iff.mp hfbp) ⟨[], φ⟩
      (fun B _ hKB hfinB ↦ (Implication.validIn_iff B ⟨[], φ⟩).mpr
        fun envB ↦ (Implication.holds_iff envB ⟨[], φ⟩).mpr
          fun _ ↦ (AtomicFormula.validIn_iff B φ).mp (hfin B hKB hfinB) envB)
      A hK
  exact (Implication.holds_iff env ⟨[], φ⟩).mp
    ((Implication.validIn_iff A ⟨[], φ⟩).mp hvalid env)
    fun _ hp ↦ False.elim (List.not_mem_nil hp)

/-- The open question asking whether `RRS` has the finite base property with respect to atomic
formulas `t ≤ s` (Section 3, Problem 3.1). -/
public def RrsHasAtomicFiniteBaseProperty : Prop :=
  HasFiniteBasePropertyAtomic

/-- Definitional unfolding of `RrsHasAtomicFiniteBaseProperty`. -/
@[simp, grind =]
public lemma rrsHasAtomicFiniteBaseProperty_iff :
    RrsHasAtomicFiniteBaseProperty ↔ HasFiniteBasePropertyAtomic :=
  Iff.rfl

/-- The open question asking whether the square subclass `RRS^□` has the finite representation
property on finite square bases (`IsSquareFinitelyRepresentable`, Problem 3.2). -/
public def RrsSquareHasFiniteRepresentationProperty : Prop :=
  HasFiniteRepresentationPropertyFor.{u}
    (fun A [ResiduatedSemigroup A] ↦ IsSquareRepresentable A)
    (fun A [ResiduatedSemigroup A] ↦ IsSquareFinitelyRepresentable A)

/-- Definitional unfolding of `RrsSquareHasFiniteRepresentationProperty`. -/
@[simp, grind =]
public lemma rrsSquareHasFiniteRepresentationProperty_iff :
    RrsSquareHasFiniteRepresentationProperty.{u} ↔
      HasFiniteRepresentationPropertyFor.{u}
        (fun A [ResiduatedSemigroup A] ↦ IsSquareRepresentable A)
        (fun A [ResiduatedSemigroup A] ↦ IsSquareFinitelyRepresentable A) :=
  Iff.rfl

/-- Universe-invariance of `RrsSquareHasFiniteRepresentationProperty` (Problem 3.2):
square `frp` in any universe `Type u` is equivalent to square `frp` in `Type 0`. -/
public theorem rrsSquareHasFiniteRepresentationProperty_iff_zero :
    RrsSquareHasFiniteRepresentationProperty.{u} ↔
      RrsSquareHasFiniteRepresentationProperty.{0} := by
  rw [RrsSquareHasFiniteRepresentationProperty, RrsSquareHasFiniteRepresentationProperty,
    hasFiniteRepresentationPropertyFor_iff, hasFiniteRepresentationPropertyFor_iff]
  constructor
  · intro h A _ _ hsq
    let iso : Iso A (ULift.{u} A) := uliftIso.{u, 0} A
    exact isSquareFinitelyRepresentable_of_iso iso.symm
      (h (ULift.{u} A) (Finite.of_equiv _ Equiv.ulift.symm)
        (isSquareRepresentable_of_iso iso hsq))
  · intro h A _ _ hsq
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin A
    let instFin := equivTransportResiduatedSemigroup e
    let iso := equivTransportIso e
    exact @isSquareFinitelyRepresentable_of_iso (Fin n) A instFin _ iso.symm
      (@h (Fin n) instFin inferInstance
        (@isSquareRepresentable_of_iso A (Fin n) _ instFin iso hsq))

/-- The open question asking whether the square subclass `RRS^□` has the finite base property
with respect to implications over finite square bases (`IsSquareFinitelyRepresentable`,
Problem 3.2). -/
public def RrsSquareHasFiniteBasePropertyImplications : Prop :=
  HasFiniteBasePropertyImplicationsFor.{u}
    (fun A [ResiduatedSemigroup A] ↦ IsSquareRepresentable A)
    (fun A [ResiduatedSemigroup A] ↦ IsSquareFinitelyRepresentable A)

/-- Definitional unfolding of `RrsSquareHasFiniteBasePropertyImplications`. -/
@[simp, grind =]
public lemma rrsSquareHasFiniteBasePropertyImplications_iff :
    RrsSquareHasFiniteBasePropertyImplications.{u} ↔
      HasFiniteBasePropertyImplicationsFor.{u}
        (fun A [ResiduatedSemigroup A] ↦ IsSquareRepresentable A)
        (fun A [ResiduatedSemigroup A] ↦ IsSquareFinitelyRepresentable A) :=
  Iff.rfl

/-- The open question asking whether the square subclass `RRS^□` has the finite base property
with respect to atomic formulas over finite square bases (`IsSquareFinitelyRepresentable`,
Problem 3.2). -/
public def RrsSquareHasFiniteBasePropertyAtomic : Prop :=
  HasFiniteBasePropertyAtomicFor.{u}
    (fun A [ResiduatedSemigroup A] ↦ IsSquareRepresentable A)
    (fun A [ResiduatedSemigroup A] ↦ IsSquareFinitelyRepresentable A)

/-- Definitional unfolding of `RrsSquareHasFiniteBasePropertyAtomic`. -/
@[simp, grind =]
public lemma rrsSquareHasFiniteBasePropertyAtomic_iff :
    RrsSquareHasFiniteBasePropertyAtomic.{u} ↔
      HasFiniteBasePropertyAtomicFor.{u}
        (fun A [ResiduatedSemigroup A] ↦ IsSquareRepresentable A)
        (fun A [ResiduatedSemigroup A] ↦ IsSquareFinitelyRepresentable A) :=
  Iff.rfl

/-- The general finite-base reading of Problem 3.2: whether every finite algebra in `RRS^□`
is representable on some (not necessarily square) finite base. -/
public def RrsSquareHasWeakFiniteRepresentationProperty : Prop :=
  HasFiniteRepresentationPropertyFor.{u}
    (fun A [ResiduatedSemigroup A] ↦ IsSquareRepresentable A)
    (fun A [ResiduatedSemigroup A] ↦ IsFinitelyRepresentable A)

/-- Definitional unfolding of `RrsSquareHasWeakFiniteRepresentationProperty`. -/
@[simp, grind =]
public lemma rrsSquareHasWeakFiniteRepresentationProperty_iff :
    RrsSquareHasWeakFiniteRepresentationProperty.{u} ↔
      HasFiniteRepresentationPropertyFor.{u}
        (fun A [ResiduatedSemigroup A] ↦ IsSquareRepresentable A)
        (fun A [ResiduatedSemigroup A] ↦ IsFinitelyRepresentable A) :=
  Iff.rfl

/-- The general finite-base reading of Problem 3.2 for implications: whether `RRS^□` has the
finite base property with respect to implications relative to arbitrary finite bases. -/
public def RrsSquareHasWeakFiniteBasePropertyImplications : Prop :=
  HasFiniteBasePropertyImplicationsFor.{u}
    (fun A [ResiduatedSemigroup A] ↦ IsSquareRepresentable A)
    (fun A [ResiduatedSemigroup A] ↦ IsFinitelyRepresentable A)

/-- Definitional unfolding of `RrsSquareHasWeakFiniteBasePropertyImplications`. -/
@[simp, grind =]
public lemma rrsSquareHasWeakFiniteBasePropertyImplications_iff :
    RrsSquareHasWeakFiniteBasePropertyImplications.{u} ↔
      HasFiniteBasePropertyImplicationsFor.{u}
        (fun A [ResiduatedSemigroup A] ↦ IsSquareRepresentable A)
        (fun A [ResiduatedSemigroup A] ↦ IsFinitelyRepresentable A) :=
  Iff.rfl

/-- The general finite-base reading of Problem 3.2 for atomic formulas: whether `RRS^□` has the
finite base property with respect to atomic formulas relative to arbitrary finite bases. -/
public def RrsSquareHasWeakFiniteBasePropertyAtomic : Prop :=
  HasFiniteBasePropertyAtomicFor.{u}
    (fun A [ResiduatedSemigroup A] ↦ IsSquareRepresentable A)
    (fun A [ResiduatedSemigroup A] ↦ IsFinitelyRepresentable A)

/-- Definitional unfolding of `RrsSquareHasWeakFiniteBasePropertyAtomic`. -/
@[simp, grind =]
public lemma rrsSquareHasWeakFiniteBasePropertyAtomic_iff :
    RrsSquareHasWeakFiniteBasePropertyAtomic.{u} ↔
      HasFiniteBasePropertyAtomicFor.{u}
        (fun A [ResiduatedSemigroup A] ↦ IsSquareRepresentable A)
        (fun A [ResiduatedSemigroup A] ↦ IsFinitelyRepresentable A) :=
  Iff.rfl

/-- Square-base `frp` for `RRS^□` implies general finite-base `frp` for `RRS^□`. -/
public theorem rrsSquareHasFiniteRepresentationProperty_implies_weak
    (h : RrsSquareHasFiniteRepresentationProperty.{u}) :
    HasFiniteRepresentationPropertyFor.{u}
      (fun A [ResiduatedSemigroup A] ↦ IsSquareRepresentable A)
      (fun A [ResiduatedSemigroup A] ↦ IsFinitelyRepresentable A) :=
  hasFiniteRepresentationPropertyFor_iff.mpr fun A _ hfin hsq ↦
    isFinitelyRepresentable_of_isSquareFinitelyRepresentable
      ((hasFiniteRepresentationPropertyFor_iff.mp h) A hfin hsq)

/-- Square-base implication `fbp` for `RRS^□` implies square-base atomic `fbp` for `RRS^□`. -/
public theorem rrsSquareHasFiniteBasePropertyAtomic_of_implications
    (h : RrsSquareHasFiniteBasePropertyImplications.{u}) :
    RrsSquareHasFiniteBasePropertyAtomic.{u} :=
  hasFiniteBasePropertyAtomicFor_of_hasFiniteBasePropertyImplicationsFor h

/-- Square-base implication `fbp` for `RRS^□` implies the weaker implication `fbp` allowing
arbitrary finite transitive units for finite-base refutation. -/
public theorem rrsSquareHasFiniteBasePropertyImplications_implies_weak
    (h : RrsSquareHasFiniteBasePropertyImplications.{u}) :
    HasFiniteBasePropertyImplicationsFor.{u}
      (fun A [ResiduatedSemigroup A] ↦ IsSquareRepresentable A)
      (fun A [ResiduatedSemigroup A] ↦ IsFinitelyRepresentable A) :=
  hasFiniteBasePropertyImplicationsFor_iff.mpr fun ψ hfin A _ hsq ↦
    (hasFiniteBasePropertyImplicationsFor_iff.mp h) ψ
      (fun B _ hBsq hBfin ↦
        hfin B hBsq (isFinitelyRepresentable_of_isSquareFinitelyRepresentable hBfin))
      A hsq

/-- Square-base atomic `fbp` for `RRS^□` implies the weaker atomic `fbp` allowing arbitrary finite
transitive units for finite-base refutation. -/
public theorem rrsSquareHasFiniteBasePropertyAtomic_implies_weak
    (h : RrsSquareHasFiniteBasePropertyAtomic.{u}) :
    HasFiniteBasePropertyAtomicFor.{u}
      (fun A [ResiduatedSemigroup A] ↦ IsSquareRepresentable A)
      (fun A [ResiduatedSemigroup A] ↦ IsFinitelyRepresentable A) :=
  hasFiniteBasePropertyAtomicFor_iff.mpr fun φ hfin A _ hsq ↦
    (hasFiniteBasePropertyAtomicFor_iff.mp h) φ
      (fun B _ hBsq hBfin ↦
        hfin B hBsq (isFinitelyRepresentable_of_isSquareFinitelyRepresentable hBfin))
      A hsq

/-- The separating implication `(a ≤ a * a ∧ a * a ≤ a) → a ≤ a * (b \ b) * a`
(Section 3, Equation (7), ). -/
public def mikulasImplication : Implication (Fin 2) where
  premises := [⟨.var 0, .mul (.var 0) (.var 0)⟩, ⟨.mul (.var 0) (.var 0), .var 0⟩]
  conclusion := ⟨.var 0, .mul (.mul (.var 0) (.ldiv (.var 1) (.var 1))) (.var 0)⟩

/-- Explicit characterization of `mikulasImplication.ValidIn A`. -/
public lemma mikulasImplication_validIn_iff (A : Type*) [ResiduatedSemigroup A] :
    mikulasImplication.ValidIn A ↔
      ∀ a b : A, a ≤ a * a → a * a ≤ a → a ≤ a * ldiv b b * a := by
  rw [Implication.validIn_iff]
  constructor
  · intro h a b h1 h2
    let env : Fin 2 → A := fun i ↦ if i = 0 then a else b
    have hp : ∀ p ∈ mikulasImplication.premises, p.Holds env := by
      intro p hp_mem
      simp only [mikulasImplication, List.mem_cons, List.not_mem_nil, or_false] at hp_mem
      rcases hp_mem with rfl | rfl
      · exact (AtomicFormula.holds_iff _ _).mpr h1
      · exact (AtomicFormula.holds_iff _ _).mpr h2
    exact (AtomicFormula.holds_iff _ _).mp ((Implication.holds_iff _ _).mp (h env) hp)
  · intro h env
    rw [Implication.holds_iff]
    intro hp
    rw [AtomicFormula.holds_iff]
    exact h (env 0) (env 1)
      ((AtomicFormula.holds_iff _ _).mp
        (hp ⟨.var 0, .mul (.var 0) (.var 0)⟩ List.mem_cons_self))
      ((AtomicFormula.holds_iff _ _).mp
        (hp ⟨.mul (.var 0) (.var 0), .var 0⟩
          (List.mem_cons_of_mem _ List.mem_cons_self)))

/-- `mikulasImplication` fails in `mikulasSubalgebra`. -/
public theorem mikulasImplication_not_validIn_mikulasSubalgebra :
    ¬ mikulasImplication.ValidIn mikulasSubalgebra := by
  rw [mikulasImplication_validIn_iff]
  intro h
  exact not_genA_le_mul_ldiv_mul
    (h genA genB (by rw [genA_mul_self]) (by rw [genA_mul_self]))

/-- The implication `(a ≤ a * a ∧ a * a ≤ a) → a ≤ a * (b \ b) * a` is not valid in `RRS`. -/
public theorem mikulasImplication_not_valid_RRS :
    ¬ ∀ (A : Type) [ResiduatedSemigroup A],
      IsRepresentable A → mikulasImplication.ValidIn A :=
  fun h ↦ mikulasImplication_not_validIn_mikulasSubalgebra
    (h mikulasSubalgebra mikulasSubalgebra_isRepresentable)

/-- The implication `(a ≤ a * a ∧ a * a ≤ a) → a ≤ a * (b \ b) * a` holds in every algebra
represented on a finite base `W` in any universe `Type v`. -/
public theorem mikulasImplication_validIn_of_isRepresentedBy_finite {B : Type u}
    [ResiduatedSemigroup B] {V : Type v} {W : SetRel V V} [W.IsTrans]
    (hfin : (relField W).Finite) (hrep : IsRepresentedBy B W) :
    mikulasImplication.ValidIn B := by
  rw [mikulasImplication_validIn_iff]
  exact isRepresentedBy_finite_idempotent_implies_ldiv_self hfin hrep

/-- The implication `(a ≤ a * a ∧ a * a ≤ a) → a ≤ a * (b \ b) * a` holds in every finitely
representable residuated semigroup. -/
public theorem mikulasImplication_validIn_finiteBase {B : Type u} [ResiduatedSemigroup B]
    (hfinrep : IsFinitelyRepresentable B) : mikulasImplication.ValidIn B := by
  rw [mikulasImplication_validIn_iff]
  exact isFinitelyRepresentable_idempotent_implies_ldiv_self hfinrep

/-- The class `RRS` lacks the finite base property (`fbp`) with respect to implications
(Section 3, line 399). -/
public theorem not_hasFiniteBasePropertyImplications_RRS :
    ¬ HasFiniteBasePropertyImplications := by
  intro hfbp
  have hvalidA : mikulasImplication.ValidIn mikulasSubalgebra :=
    ((hasFiniteBasePropertyImplications_iff.mp hfbp) mikulasImplication).mpr
      (fun B _ hfin ↦ mikulasImplication_validIn_finiteBase hfin)
      mikulasSubalgebra mikulasSubalgebra_isRepresentable
  exact mikulasImplication_not_validIn_mikulasSubalgebra hvalidA

/-- The class `RRS` lacks the parametric finite base property (`fbp`) with respect to
implications in every universe `Type u`. -/
public theorem not_hasFiniteBasePropertyImplicationsFor_RRS :
    ¬ HasFiniteBasePropertyImplicationsFor.{u}
      (fun A [ResiduatedSemigroup A] ↦ IsRepresentable A)
      (fun A [ResiduatedSemigroup A] ↦ IsFinitelyRepresentable A) := by
  intro hfbp
  have hvalidA : mikulasImplication.ValidIn (ULift.{u} mikulasSubalgebra) :=
    (hasFiniteBasePropertyImplicationsFor_iff.mp hfbp) mikulasImplication
      (fun B _ _ hfin ↦ mikulasImplication_validIn_finiteBase hfin)
      (ULift.{u} mikulasSubalgebra) mikulasSubalgebra_ulift_isRepresentable.{u}
  exact mikulasImplication_not_validIn_mikulasSubalgebra
    (Implication.validIn_of_iso mikulasSubalgebraULiftIso.{u}.symm hvalidA)

/-- If the unit `W` is reflexive on its base `relField W`, then density `x ≤ x * x` alone implies
`x ≤ x * ldiv y y * x` for all `x, y : RelPower W` (even on an infinite base). -/
public theorem reflUnit_dense_implies_ldiv_self {V : Type v} {W : SetRel V V} [W.IsTrans]
    (hrefl : ∀ u ∈ relField W, (u, u) ∈ W) (x y : RelPower W) (hdense : x ≤ x * x) :
    x ≤ x * ldiv y y * x := by
  rintro ⟨u, v⟩ huv
  obtain ⟨w, huw, hwv⟩ := (RelPower.mem_mul_iff x x (u, v)).mp (hdense huv)
  have hwField : w ∈ relField W := (RelPower.subset_relField_prod_relField x huw).2
  have hww_ldiv : (w, w) ∈ ldiv y y :=
    RelPower.diag_mem_ldiv_self_of_reflOn hrefl y hwField
  have huw_ldiv : (u, w) ∈ x * ldiv y y :=
    (RelPower.mem_mul_iff x (ldiv y y) (u, w)).mpr ⟨w, huw, hww_ldiv⟩
  exact (RelPower.mem_mul_iff (x * ldiv y y) x (u, v)).mpr ⟨w, huw_ldiv, hwv⟩

/-- Symmetric observation for right divisions: if `W` is reflexive on `relField W`, then `x ≤ x * x`
alone implies `x ≤ x * rdiv y y * x` for all `x, y : RelPower W`. -/
public theorem reflUnit_dense_implies_rdiv_self {V : Type v} {W : SetRel V V} [W.IsTrans]
    (hrefl : ∀ u ∈ relField W, (u, u) ∈ W) (x y : RelPower W) (hdense : x ≤ x * x) :
    x ≤ x * rdiv y y * x := by
  rintro ⟨u, v⟩ huv
  obtain ⟨w, huw, hwv⟩ := (RelPower.mem_mul_iff x x (u, v)).mp (hdense huv)
  have hwField : w ∈ relField W := (RelPower.subset_relField_prod_relField x huw).2
  have hww_rdiv : (w, w) ∈ rdiv y y :=
    RelPower.diag_mem_rdiv_self_of_reflOn hrefl y hwField
  have huw_rdiv : (u, w) ∈ x * rdiv y y :=
    (RelPower.mem_mul_iff x (rdiv y y) (u, w)).mpr ⟨w, huw, hww_rdiv⟩
  exact (RelPower.mem_mul_iff (x * rdiv y y) x (u, v)).mpr ⟨w, huw_rdiv, hwv⟩

/-- Every algebra represented on a transitive relation `W` reflexive on its base `relField W`
(Section 3, lines 414–416) validates `mikulasImplication`. -/
public theorem mikulasImplication_validIn_of_isReflRepresentedBy {B : Type u}
    [ResiduatedSemigroup B] {V : Type v} {W : SetRel V V} [W.IsTrans]
    (hrefl : ∀ u ∈ relField W, (u, u) ∈ W) (hrep : IsRepresentedBy B W) :
    mikulasImplication.ValidIn B := by
  rw [mikulasImplication_validIn_iff]
  intro a b hdense _
  rcases (isRepresentedBy_iff W).mp hrep with ⟨f, hle, hmul, hldiv, _⟩
  have hdenseF : f a ≤ f a * f a := by
    rw [← hmul]; exact (hle _ _).mpr hdense
  have hresF := reflUnit_dense_implies_ldiv_self hrefl (f a) (f b) hdenseF
  rw [← hldiv, ← hmul, ← hmul] at hresF
  exact (hle _ _).mp hresF

/-- Every reflexively representable residuated semigroup `B` validates `mikulasImplication`
(Section 3, lines 414–416). -/
public theorem mikulasImplication_validIn_reflRepresentable {B : Type u}
    [ResiduatedSemigroup B] (hrefl : IsReflRepresentable B) :
    mikulasImplication.ValidIn B := by
  rcases (isReflRepresentable_iff B).mp hrefl with ⟨_, _, _, hWrefl, hrep⟩
  exact mikulasImplication_validIn_of_isReflRepresentedBy hWrefl hrep

/-- Every algebra represented on a square unit `Set.univ : SetRel U U` (across arbitrary
universes) validates `mikulasImplication`. -/
public theorem mikulasImplication_validIn_of_isSquareRepresentedBy {B : Type u}
    [ResiduatedSemigroup B] {U : Type v}
    (hsq : IsRepresentedBy B (Set.univ : SetRel U U)) :
    mikulasImplication.ValidIn B :=
  mikulasImplication_validIn_of_isReflRepresentedBy (fun _ _ ↦ trivial) hsq

/-- Every square-representable residuated semigroup `B` (including infinite-base members of
`RRS^□`) validates `mikulasImplication`. -/
public theorem mikulasImplication_validIn_squareRepresentable {B : Type u}
    [ResiduatedSemigroup B] (hsq : IsSquareRepresentable B) :
    mikulasImplication.ValidIn B :=
  let ⟨_, hrep⟩ := (isSquareRepresentable_iff B).mp hsq
  mikulasImplication_validIn_of_isSquareRepresentedBy hrep

/-- Concrete infinite-base witness for `mikulasImplication_validIn_squareRepresentable`: the full
square relational algebra `RelPower (Set.univ : SetRel ℕ ℕ)` is infinite, square-representable, and
validates `mikulasImplication`. -/
public theorem exists_infinite_squareRepresentable_validating_mikulasImplication :
    ∃ (B : Type) (inst : ResiduatedSemigroup B),
      Infinite B ∧ @IsSquareRepresentable B inst ∧ mikulasImplication.ValidIn B := by
  let B := RelPower (Set.univ : SetRel ℕ ℕ)
  have hinf : Infinite B := by
    refine Infinite.of_injective
      (fun n : ℕ ↦ RelPower.mk {(n, n)} (Set.subset_univ _)) ?_
    intro m n h
    dsimp only at h
    have hmem : (m, m) ∈ RelPower.mk {(n, n)} (Set.subset_univ _ : {(n, n)} ⊆ Set.univ) := by
      rw [← h]
      exact (RelPower.mem_mk _ _ _).mpr rfl
    rw [RelPower.mem_mk, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
    exact hmem.1
  have hsq : IsSquareRepresentable B :=
    (isSquareRepresentable_iff B).mpr
      ⟨ℕ, (isRepresentedBy_iff (Set.univ : SetRel ℕ ℕ)).mpr
        ⟨id, fun _ _ ↦ Iff.rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩⟩
  exact ⟨B, inferInstance, hinf, hsq, mikulasImplication_validIn_squareRepresentable hsq⟩

/-- Concrete finite square-representable witness reusing
`boolSquare_isSquareRepresentable_and_finite` and `boolSquare_isSquareFinitelyRepresentable`:
`RelPower (Set.univ : SetRel Bool Bool)` is finite, square-representable, square finitely
representable, and validates `mikulasImplication`. -/
public theorem exists_finite_squareRepresentable_witness :
    ∃ (B : Type) (inst : ResiduatedSemigroup B),
      Finite B ∧ @IsSquareRepresentable B inst ∧ @IsSquareFinitelyRepresentable B inst ∧
        mikulasImplication.ValidIn B :=
  ⟨RelPower (Set.univ : SetRel Bool Bool), inferInstance,
    boolSquare_isSquareRepresentable_and_finite.2,
    boolSquare_isSquareRepresentable_and_finite.1,
    boolSquare_isSquareFinitelyRepresentable,
    mikulasImplication_validIn_squareRepresentable
      boolSquare_isSquareRepresentable_and_finite.1⟩

end ImplicationsAndSquareSubclass

end Papers.arxiv_2211_11685
