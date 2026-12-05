module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lhouari Nourine, Simon Vilmin,
   "Hierarchical decompositions of implicational bases for the enumeration of meet-irreducible
   elements", arXiv:2202.05536, https://arxiv.org/abs/2202.05536, DOI:
   https://doi.org/10.1016/j.tcs.2023.114030. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.Closure
public import Mathlib.Order.Cover
public import Mathlib.Order.Irreducible

import PaperLib.Order.Lattice.AntichainBirkhoff
import Mathlib.Order.Minimal

/-!
# Finite Closure Systems and Meet-Irreducible Elements

This module formalizes the lattice-theoretic and closure-system preliminaries of Lhouari Nourine
and Simon Vilmin, *"Hierarchical decompositions of implicational bases for the enumeration of
meet-irreducible elements"*, `arXiv:2202.05536` (`arXiv:2202.05536v2`, *Theoretical Computer
Science*, 2023, staged in `arxiv.tex`), together with the
direct-product characterization of meet-irreducible elements, under standard Lean axioms.

## Main declarations

- **Finite closure systems and closure operators** (`ClosureSystem`):
  `ClosureSystem`, subtype lattice `ClosureSystem.Elem`, closure operator `ClosureSystem.closure`,
  and canonical bijection `ClosureSystem.equivClosureOperator`.
- **Traces, covers, ideals, filters, and meet-irreducible elements**:
  `ClosureSystem.trace`, `ClosureSystem.Covers`, `ClosureSystem.covers_iff_covBy`,
  `ClosureSystem.exists_covers_le_of_ssubset`, `ClosureSystem.exists_covers_of_ne_ground`,
  `ClosureSystem.ideal`, `ClosureSystem.filter`, `ClosureSystem.idealFamily`,
  `ClosureSystem.filterFamily`, `ClosureSystem.idealClosureSystem`,
  `ClosureSystem.traceFilterClosureSystem`, `ClosureSystem.IsMeetIrred`,
  `ClosureSystem.isMeetIrred_iff_infIrred`, `ClosureSystem.isMeetIrred_iff_existsUnique_covers`,
  `ClosureSystem.meetIrreds`, `ClosureSystem.meetIrredsAbove`,
  `ClosureSystem.eq_fold_inter_meetIrredsAbove`, `ClosureSystem.meetIrredsAbove_nonempty`,
  `ClosureSystem.IsStandard`, `ClosureSystem.IsStandard.empty_mem`, `ClosureSystem.IsBoolean`,
  `ClosureSystem.powerset`, `ClosureSystem.IsDistributive`, and `ClosureSystem.IsBipartition`.
- **Direct product of closure systems**:
  `ClosureSystem.prod`, `ClosureSystem.mem_prod_iff`, `ClosureSystem.union_mem_prod_iff`,
  `ClosureSystem.meetIrreds_prod`, `ClosureSystem.disjoint_image_meetIrreds_prod`, and
  `ClosureSystem.card_meetIrreds_prod`.

## Source correspondence

Anchored to `arxiv.tex` (`arXiv:2202.05536v2`):

- `sec:trad:prelim` (lines 557–659, 712–715): `ClosureSystem`, `ClosureSystem.Elem`,
  `ClosureSystem.closure`, `ClosureSystem.equivClosureOperator`, `ClosureSystem.trace`,
  `ClosureSystem.Covers`, `ClosureSystem.ideal`, `ClosureSystem.filter`,
  `ClosureSystem.idealFamily`, `ClosureSystem.filterFamily`, `ClosureSystem.IsMeetIrred`,
  `ClosureSystem.meetIrreds`, `ClosureSystem.meetIrredsAbove`,
  `ClosureSystem.eq_fold_inter_meetIrredsAbove`, `ClosureSystem.IsStandard`,
  `ClosureSystem.IsBoolean`, `ClosureSystem.IsDistributive`, `ClosureSystem.prod`, and
  `ClosureSystem.IsBipartition`.
- `prop:trad:meet-direct` (lines 2256–2263): `ClosureSystem.meetIrreds_prod`,
  `ClosureSystem.disjoint_image_meetIrreds_prod`, and `ClosureSystem.card_meetIrreds_prod`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2202_05536

/-- A finite closure system over a finite ground set `V : Finset α`: a finite family `closed` of
subsets of `V` containing `V` and closed under binary intersection. -/
@[ext]
structure ClosureSystem {α : Type*} [DecidableEq α] (V : Finset α) where
  /-- The finite family of closed sets of the closure system. -/
  closed : Finset (Finset α)
  /-- Every closed set is contained in the ground set `V`. -/
  subset_ground : ∀ C ∈ closed, C ⊆ V
  /-- The ground set `V` is closed. -/
  ground_mem : V ∈ closed
  /-- Binary intersections of closed sets are closed. -/
  inter_mem : ∀ C₁ ∈ closed, ∀ C₂ ∈ closed, C₁ ∩ C₂ ∈ closed

namespace ClosureSystem

section Basic

variable {α : Type*} [DecidableEq α] {V : Finset α}

/-- Decidable equality on `ClosureSystem V`. -/
instance instDecidableEq : DecidableEq (ClosureSystem V) :=
  fun C₁ C₂ ↦ decidable_of_iff (C₁.closed = C₂.closed) ClosureSystem.ext_iff.symm

/-- Membership of a finite set `X` in a closure system `C` means `X ∈ C.closed`. -/
instance instMembership : Membership (Finset α) (ClosureSystem V) := ⟨fun C X ↦ X ∈ C.closed⟩
theorem mem_def (C : ClosureSystem V) (X : Finset α) : (X ∈ C) = (X ∈ C.closed) := rfl
@[simp, grind =] lemma mem_closed_iff {C : ClosureSystem V} {X : Finset α} :
    X ∈ C.closed ↔ X ∈ C := Iff.rfl

/-- Decidable membership in a closure system `C`. -/
instance instDecidableMem (C : ClosureSystem V) (X : Finset α) : Decidable (X ∈ C) :=
  inferInstanceAs (Decidable (X ∈ C.closed))
/-- Decidable bounded universal quantification over a closure system `C`. -/
instance instDecidableForallMem (C : ClosureSystem V) (P : Finset α → Prop) [DecidablePred P] :
    Decidable (∀ X ∈ C, P X) := inferInstanceAs (Decidable (∀ X ∈ C.closed, P X))
/-- Decidable bounded existential quantification over a closure system `C`. -/
instance instDecidableExistsMem (C : ClosureSystem V) (P : Finset α → Prop) [DecidablePred P] :
    Decidable (∃ X ∈ C, P X) := inferInstanceAs (Decidable (∃ X ∈ C.closed, P X))

/-- Extensionality of closure systems via closed-set membership. -/
theorem ext_mem {C₁ C₂ : ClosureSystem V} (h : ∀ X, X ∈ C₁ ↔ X ∈ C₂) : C₁ = C₂ := by
  ext X; exact h X
@[simp, grind ←] lemma ground_mem_self (C : ClosureSystem V) : V ∈ C := C.ground_mem
lemma subset_ground_of_mem {C : ClosureSystem V} {X : Finset α} (hX : X ∈ C) : X ⊆ V :=
  C.subset_ground X hX
lemma inter_mem_of_mem {C : ClosureSystem V} {X Y : Finset α} (hX : X ∈ C) (hY : Y ∈ C) :
    X ∩ Y ∈ C := C.inter_mem X hX Y hY

private lemma mem_fold_inter_iff {S : Finset (Finset α)} {U : Finset α} {x : α} :
    x ∈ S.fold (· ∩ ·) U id ↔ x ∈ U ∧ ∀ Y ∈ S, x ∈ Y := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert Y S hYS ih =>
    rw [Finset.fold_insert hYS, Finset.mem_inter, ih]
    simp only [Finset.mem_insert, forall_eq_or_imp]; tauto

private lemma fold_inter_mem (C : ClosureSystem V) {S : Finset (Finset α)}
    (hS : ∀ Y ∈ S, Y ∈ C) : S.fold (· ∩ ·) V id ∈ C := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert Y S hYS ih =>
    rw [Finset.fold_insert hYS]
    exact C.inter_mem_of_mem (hS Y (Finset.mem_insert_self Y S))
      (ih fun Z hZ ↦ hS Z (Finset.mem_insert_of_mem hZ))

/-- The closure `C.closure X` of a finite set `X` in a closure system `C`, defined as the
intersection over `V` of all closed sets of `C` containing `X`. -/
def closure (C : ClosureSystem V) (X : Finset α) : Finset α :=
  (C.closed.filter (X ⊆ ·)).fold (· ∩ ·) V id
theorem closure_def (C : ClosureSystem V) (X : Finset α) :
    C.closure X = (C.closed.filter (X ⊆ ·)).fold (· ∩ ·) V id := rfl
@[simp, grind =] theorem mem_closure_iff {C : ClosureSystem V} {X : Finset α} {x : α} :
    x ∈ C.closure X ↔ x ∈ V ∧ ∀ Y ∈ C, X ⊆ Y → x ∈ Y := by
  rw [closure_def, mem_fold_inter_iff]; simp only [Finset.mem_filter, mem_closed_iff, and_imp]

/-- Every closure `C.closure X` is contained in the ground set `V`. -/
theorem closure_subset_ground (C : ClosureSystem V) (X : Finset α) : C.closure X ⊆ V :=
  fun _ hx ↦ (C.mem_closure_iff.mp hx).1
/-- Every closure `C.closure X` is a closed set of `C`. -/
@[simp, grind ←] theorem closure_mem (C : ClosureSystem V) (X : Finset α) : C.closure X ∈ C :=
  C.fold_inter_mem fun _ hY ↦ (Finset.mem_filter.mp hY).1
/-- `C.closure X` is contained in every closed set `Y ∈ C` with `X ⊆ Y`. -/
theorem closure_subset_of_mem {C : ClosureSystem V} {X Y : Finset α} (hY : Y ∈ C) (hXY : X ⊆ Y) :
    C.closure X ⊆ Y := fun _ hx ↦ (C.mem_closure_iff.mp hx).2 Y hY hXY
/-- Extensivity of `C.closure` on subsets of the ground set `V`. -/
theorem subset_closure {C : ClosureSystem V} {X : Finset α} (hX : X ⊆ V) : X ⊆ C.closure X :=
  fun _ hx ↦ C.mem_closure_iff.mpr ⟨hX hx, fun _ _ hXY ↦ hXY hx⟩
/-- Monotonicity of `C.closure` with respect to inclusion. -/
theorem closure_mono (C : ClosureSystem V) : Monotone C.closure := fun _ _ hXY _ hx ↦
  let ⟨hxV, hxAll⟩ := C.mem_closure_iff.mp hx
  C.mem_closure_iff.mpr ⟨hxV, fun Z hZ hYZ ↦ hxAll Z hZ (hXY.trans hYZ)⟩
/-- Explicit subset form of monotonicity for `C.closure`. -/
@[gcongr] theorem closure_mono_subset {C : ClosureSystem V} {X Y : Finset α} (hXY : X ⊆ Y) :
    C.closure X ⊆ C.closure Y := C.closure_mono hXY
/-- Idempotency of `C.closure`. -/
@[simp, grind =] theorem closure_idem (C : ClosureSystem V) (X : Finset α) :
    C.closure (C.closure X) = C.closure X :=
  Finset.Subset.antisymm (C.closure_subset_of_mem (C.closure_mem X) Finset.Subset.rfl)
    (C.subset_closure (C.closure_subset_ground X))
/-- Every closed set `X ∈ C` is fixed by `C.closure`. -/
theorem closure_eq_self_of_mem {C : ClosureSystem V} {X : Finset α} (hX : X ∈ C) :
    C.closure X = X :=
  Finset.Subset.antisymm (C.closure_subset_of_mem hX Finset.Subset.rfl)
    (C.subset_closure (C.subset_ground_of_mem hX))
@[simp, grind =] lemma closure_ground (C : ClosureSystem V) : C.closure V = V :=
  C.closure_eq_self_of_mem C.ground_mem_self
/-- Characterization of closed sets as subsets of `V` fixed by `C.closure`. -/
theorem mem_iff_subset_ground_and_closure_eq {C : ClosureSystem V} {X : Finset α} :
    X ∈ C ↔ X ⊆ V ∧ C.closure X = X :=
  ⟨fun hX ↦ ⟨C.subset_ground_of_mem hX, C.closure_eq_self_of_mem hX⟩,
    fun ⟨_, hEq⟩ ↦ hEq ▸ C.closure_mem X⟩
/-- `C.closure X = X` holds if and only if `X ∈ C`. -/
theorem closure_eq_self_iff {C : ClosureSystem V} {X : Finset α} :
    C.closure X = X ↔ X ∈ C :=
  ⟨fun hEq ↦ hEq ▸ C.closure_mem X, C.closure_eq_self_of_mem⟩

/-- The subtype `{X : Finset α // X ∈ C}` of closed sets of `C`, ordered by inclusion. -/
abbrev Elem (C : ClosureSystem V) : Type _ := {X : Finset α // X ∈ C}
theorem elem_def (C : ClosureSystem V) : C.Elem = {X : Finset α // X ∈ C} := rfl
/-- Finite enumeration of `C.Elem` from `C.closed`. -/
instance instFintypeElem (C : ClosureSystem V) : Fintype C.Elem :=
  Fintype.ofFinset C.closed fun _ ↦ Iff.rfl

/-- Closure lattice structure on `C.Elem` with meet `X ∩ Y` and join `C.closure (X ∪ Y)`. -/
instance instLatticeElem (C : ClosureSystem V) : Lattice C.Elem where
  sup x y := ⟨C.closure (x.1 ∪ y.1), C.closure_mem (x.1 ∪ y.1)⟩
  le_sup_left x y := Finset.subset_union_left.trans <| C.subset_closure <|
    Finset.union_subset (C.subset_ground_of_mem x.2) (C.subset_ground_of_mem y.2)
  le_sup_right x y := Finset.subset_union_right.trans <| C.subset_closure <|
    Finset.union_subset (C.subset_ground_of_mem x.2) (C.subset_ground_of_mem y.2)
  sup_le _ _ z hxz hyz := C.closure_subset_of_mem z.2 (Finset.union_subset hxz hyz)
  inf x y := ⟨x.1 ∩ y.1, C.inter_mem_of_mem x.2 y.2⟩
  inf_le_left _ _ := Finset.inter_subset_left
  inf_le_right _ _ := Finset.inter_subset_right
  le_inf _ _ _ hzx hzy := Finset.subset_inter hzx hzy

/-- Top and bottom elements of `C.Elem`, given by `V` and `C.closure ∅`. -/
instance instBoundedOrderElem (C : ClosureSystem V) : BoundedOrder C.Elem where
  top := ⟨V, C.ground_mem_self⟩
  le_top x := C.subset_ground_of_mem x.2
  bot := ⟨C.closure ∅, C.closure_mem ∅⟩
  bot_le x := C.closure_subset_of_mem x.2 (Finset.empty_subset x.1)

lemma Elem.coe_top (C : ClosureSystem V) : ((⊤ : C.Elem) : Finset α) = V := rfl
lemma Elem.coe_bot (C : ClosureSystem V) : ((⊥ : C.Elem) : Finset α) = C.closure ∅ := rfl
lemma Elem.coe_inf (C : ClosureSystem V) (x y : C.Elem) :
    ((x ⊓ y : C.Elem) : Finset α) = x.1 ∩ y.1 := rfl
lemma Elem.coe_sup (C : ClosureSystem V) (x y : C.Elem) :
    ((x ⊔ y : C.Elem) : Finset α) = C.closure (x.1 ∪ y.1) := rfl

/-- The bundled `ClosureOperator` on `{X : Finset α // X ⊆ V}` induced by `C`. -/
def toClosureOperator (C : ClosureSystem V) : ClosureOperator {X : Finset α // X ⊆ V} where
  toFun X := ⟨C.closure X.1, C.closure_subset_ground X.1⟩
  monotone' _ _ hXY := C.closure_mono hXY
  le_closure' X := C.subset_closure X.2
  idempotent' X := Subtype.ext (C.closure_idem X.1)
theorem toClosureOperator_def (C : ClosureSystem V) (X : {X : Finset α // X ⊆ V}) :
    C.toClosureOperator X = ⟨C.closure X.1, C.closure_subset_ground X.1⟩ := rfl
@[simp, grind =] lemma coe_toClosureOperator_apply (C : ClosureSystem V)
    (X : {X : Finset α // X ⊆ V}) : (C.toClosureOperator X).1 = C.closure X.1 := rfl
@[simp, grind =] lemma toClosureOperator_isClosed_iff (C : ClosureSystem V)
    (X : {X : Finset α // X ⊆ V}) : C.toClosureOperator.IsClosed X ↔ X.1 ∈ C := by
  rw [ClosureOperator.isClosed_iff, Subtype.ext_iff]; exact C.closure_eq_self_iff

/-- The `ClosureSystem V` of fixed points of a `ClosureOperator` on `{X : Finset α // X ⊆ V}`. -/
def ofClosureOperator (φ : ClosureOperator {X : Finset α // X ⊆ V}) : ClosureSystem V where
  closed :=
    (V.powerset.attach.filter fun X ↦ (φ ⟨X.1, Finset.mem_powerset.mp X.2⟩).1 = X.1).map
      ⟨Subtype.val, Subtype.val_injective⟩
  subset_ground _ hX := by
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
      Function.Embedding.coeFn_mk, Subtype.exists, Finset.mem_powerset] at hX
    rcases hX with ⟨_, hsub, -, rfl⟩; exact hsub
  ground_mem := by
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
      Function.Embedding.coeFn_mk, Subtype.exists, Finset.mem_powerset]
    exact ⟨V, Finset.Subset.rfl, Finset.Subset.antisymm (φ ⟨V, Finset.Subset.rfl⟩).2
      (φ.le_closure ⟨V, Finset.Subset.rfl⟩), rfl⟩
  inter_mem _ h₁ _ h₂ := by
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
      Function.Embedding.coeFn_mk, Subtype.exists, Finset.mem_powerset] at h₁ h₂ ⊢
    rcases h₁ with ⟨A₁, h₁sub, h₁c, rfl⟩; rcases h₂ with ⟨A₂, h₂sub, h₂c, rfl⟩
    have h₁₂sub : A₁ ∩ A₂ ⊆ V := Finset.inter_subset_left.trans h₁sub
    refine ⟨A₁ ∩ A₂, h₁₂sub, Finset.Subset.antisymm ?_ (φ.le_closure ⟨A₁ ∩ A₂, h₁₂sub⟩), rfl⟩
    have hle₁ : (φ ⟨A₁ ∩ A₂, h₁₂sub⟩).1 ⊆ (φ ⟨A₁, h₁sub⟩).1 :=
      φ.monotone (show (⟨A₁ ∩ A₂, h₁₂sub⟩ : {X : Finset α // X ⊆ V}) ≤ ⟨A₁, h₁sub⟩ from
        Finset.inter_subset_left)
    have hle₂ : (φ ⟨A₁ ∩ A₂, h₁₂sub⟩).1 ⊆ (φ ⟨A₂, h₂sub⟩).1 :=
      φ.monotone (show (⟨A₁ ∩ A₂, h₁₂sub⟩ : {X : Finset α // X ⊆ V}) ≤ ⟨A₂, h₂sub⟩ from
        Finset.inter_subset_right)
    exact Finset.subset_inter (hle₁.trans h₁c.subset) (hle₂.trans h₂c.subset)

theorem ofClosureOperator_def (φ : ClosureOperator {X : Finset α // X ⊆ V}) :
    (ofClosureOperator φ).closed =
      (V.powerset.attach.filter fun X ↦ (φ ⟨X.1, Finset.mem_powerset.mp X.2⟩).1 = X.1).map
        ⟨Subtype.val, Subtype.val_injective⟩ := rfl

@[simp, grind =] theorem mem_ofClosureOperator_iff {φ : ClosureOperator {X : Finset α // X ⊆ V}}
    {X : Finset α} : X ∈ ofClosureOperator φ ↔ ∃ hX : X ⊆ V, (φ ⟨X, hX⟩).1 = X := by
  simp only [← mem_closed_iff, ofClosureOperator_def, Finset.mem_map, Finset.mem_filter,
    Finset.mem_attach, true_and, Function.Embedding.coeFn_mk, Subtype.exists, Finset.mem_powerset]
  exact ⟨fun ⟨_, hX, hEq, rfl⟩ ↦ ⟨hX, hEq⟩, fun ⟨hX, hEq⟩ ↦ ⟨X, hX, hEq, rfl⟩⟩

/-- Canonical one-to-one correspondence between closure systems over `V` and closure operators on
subsets of `V`. -/
def equivClosureOperator : ClosureSystem V ≃ ClosureOperator {X : Finset α // X ⊆ V} where
  toFun := toClosureOperator
  invFun := ofClosureOperator
  left_inv C := ext_mem fun X ↦ by
    rw [mem_ofClosureOperator_iff, C.mem_iff_subset_ground_and_closure_eq]
    exact ⟨fun ⟨hX, hEq⟩ ↦ ⟨hX, hEq⟩, fun ⟨hX, hEq⟩ ↦ ⟨hX, hEq⟩⟩
  right_inv φ := by
    apply ClosureOperator.ext; intro X; apply Subtype.ext
    rw [coe_toClosureOperator_apply]
    refine Finset.Subset.antisymm ((ofClosureOperator φ).closure_subset_of_mem
      (mem_ofClosureOperator_iff.mpr ⟨(φ X).2, congrArg Subtype.val (φ.idempotent X)⟩)
      (φ.le_closure X)) ?_
    rcases mem_ofClosureOperator_iff.mp ((ofClosureOperator φ).closure_mem X.1) with ⟨hY, hEq⟩
    have hle : (φ X).1 ⊆ (φ ⟨(ofClosureOperator φ).closure X.1, hY⟩).1 :=
      φ.monotone (show X ≤ ⟨(ofClosureOperator φ).closure X.1, hY⟩ from
        (ofClosureOperator φ).subset_closure X.2)
    exact hle.trans hEq.subset

theorem equivClosureOperator_def :
    (equivClosureOperator (V := V) : ClosureSystem V → ClosureOperator {X : Finset α // X ⊆ V}) =
      toClosureOperator := rfl

@[simp, grind =] lemma equivClosureOperator_apply (C : ClosureSystem V) :
    equivClosureOperator C = C.toClosureOperator := rfl
@[simp, grind =] lemma equivClosureOperator_symm_apply
    (φ : ClosureOperator {X : Finset α // X ⊆ V}) :
    equivClosureOperator.symm φ = ofClosureOperator φ := rfl

end Basic

section OrderAndMeetIrreds

variable {α : Type*} [DecidableEq α] {V : Finset α}

/-- The trace `S : V'` of a finite set family `S` on `V'`, obtained by intersecting every set in
`S` with `V'`. -/
def trace (S : Finset (Finset α)) (V' : Finset α) : Finset (Finset α) := S.image (· ∩ V')

theorem trace_def (S : Finset (Finset α)) (V' : Finset α) : trace S V' = S.image (· ∩ V') := rfl
@[simp, grind =] lemma mem_trace_iff {S : Finset (Finset α)} {V' X : Finset α} :
    X ∈ trace S V' ↔ ∃ Y ∈ S, Y ∩ V' = X := Finset.mem_image
@[simp, grind =] lemma trace_empty (V' : Finset α) : trace (∅ : Finset (Finset α)) V' = ∅ :=
  Finset.image_empty _
@[gcongr] lemma trace_mono {S₁ S₂ : Finset (Finset α)} (V' : Finset α) (h : S₁ ⊆ S₂) :
    trace S₁ V' ⊆ trace S₂ V' := Finset.image_subset_image h

/-- In a closure system `C`, `Y` covers `X` (`X ≺ Y`) if `X, Y ∈ C`, `X ⊂ Y`, and no `Z ∈ C`
satisfies `X ⊂ Z ⊂ Y`. -/
def Covers (C : ClosureSystem V) (X Y : Finset α) : Prop :=
  X ∈ C ∧ Y ∈ C ∧ X ⊂ Y ∧ ∀ Z ∈ C, X ⊂ Z → ¬ Z ⊂ Y

theorem covers_def (C : ClosureSystem V) (X Y : Finset α) :
    C.Covers X Y = (X ∈ C ∧ Y ∈ C ∧ X ⊂ Y ∧ ∀ Z ∈ C, X ⊂ Z → ¬ Z ⊂ Y) := rfl
theorem covers_iff (C : ClosureSystem V) (X Y : Finset α) :
    C.Covers X Y ↔ X ∈ C ∧ Y ∈ C ∧ X ⊂ Y ∧ ∀ Z ∈ C, X ⊂ Z → ¬ Z ⊂ Y := Iff.rfl

/-- Decidability of the covering relation `C.Covers X Y`. -/
instance instDecidableCovers (C : ClosureSystem V) (X Y : Finset α) : Decidable (C.Covers X Y) :=
  inferInstanceAs (Decidable (X ∈ C ∧ Y ∈ C ∧ X ⊂ Y ∧ ∀ Z ∈ C, X ⊂ Z → ¬ Z ⊂ Y))

lemma Covers.left_mem {C : ClosureSystem V} {X Y : Finset α} (h : C.Covers X Y) : X ∈ C := h.1
lemma Covers.right_mem {C : ClosureSystem V} {X Y : Finset α} (h : C.Covers X Y) : Y ∈ C := h.2.1
lemma Covers.ssubset {C : ClosureSystem V} {X Y : Finset α} (h : C.Covers X Y) : X ⊂ Y := h.2.2.1
lemma Covers.subset {C : ClosureSystem V} {X Y : Finset α} (h : C.Covers X Y) : X ⊆ Y :=
  h.ssubset.subset
lemma Covers.ne {C : ClosureSystem V} {X Y : Finset α} (h : C.Covers X Y) : X ≠ Y := h.ssubset.ne
@[simp] lemma not_covers_self (C : ClosureSystem V) (X : Finset α) : ¬ C.Covers X X :=
  fun h ↦ h.ne rfl

/-- Equivalence between `C.Covers` and the order-theoretic covering relation `CovBy` (`⋖`) on the
closure lattice `C.Elem`. -/
theorem covers_iff_covBy {C : ClosureSystem V} {x y : C.Elem} : C.Covers x.1 y.1 ↔ x ⋖ y := by
  rw [covers_def, CovBy]
  exact ⟨fun ⟨_, _, hlt, hno⟩ ↦ ⟨hlt, fun ⦃z⦄ hxz ↦ hno z.1 z.2 hxz⟩,
    fun ⟨hlt, hno⟩ ↦ ⟨x.2, y.2, hlt, fun Z hZ hXZ ↦ @hno ⟨Z, hZ⟩ hXZ⟩⟩

/-- Between any two closed sets `X ⊂ W` in `C`, there exists a closed cover `Y` of `X` with
`Y ⊆ W`. -/
theorem exists_covers_le_of_ssubset {C : ClosureSystem V} {X W : Finset α}
    (hX : X ∈ C) (hW : W ∈ C) (hXW : X ⊂ W) : ∃ Y, C.Covers X Y ∧ Y ⊆ W := by
  obtain ⟨Y, ⟨hYC, hXY, hYW⟩, hmin⟩ := exists_minimal_of_wellFoundedLT
    (fun Z : Finset α ↦ Z ∈ C ∧ X ⊂ Z ∧ Z ⊆ W) ⟨W, hW, hXW, Finset.Subset.rfl⟩
  exact ⟨Y, ⟨hX, hYC, hXY, fun Z hZC hXZ hZY ↦
    hZY.not_ge (hmin ⟨hZC, hXZ, hZY.subset.trans hYW⟩ hZY.subset)⟩, hYW⟩

/-- Every closed set `X ∈ C` strictly smaller than the ground set `V` admits at least one cover in
`C`. -/
theorem exists_covers_of_ne_ground {C : ClosureSystem V} {X : Finset α}
    (hX : X ∈ C) (hne : X ≠ V) : ∃ Y, C.Covers X Y :=
  let ⟨Y, hCov, _⟩ := C.exists_covers_le_of_ssubset hX C.ground_mem_self
    (ssubset_of_subset_of_ne (C.subset_ground_of_mem hX) hne)
  ⟨Y, hCov⟩

/-- The principal order ideal `↓X = {C' ∈ C | C' ⊆ X}` in a closure system `C`. -/
def ideal (C : ClosureSystem V) (X : Finset α) : Finset (Finset α) := C.closed.filter (· ⊆ X)

theorem ideal_def (C : ClosureSystem V) (X : Finset α) : C.ideal X = C.closed.filter (· ⊆ X) := rfl
@[simp, grind =] lemma mem_ideal_iff {C : ClosureSystem V} {X Y : Finset α} :
    Y ∈ C.ideal X ↔ Y ∈ C ∧ Y ⊆ X := by rw [ideal_def, Finset.mem_filter, mem_closed_iff]

/-- The principal order filter `↑X = {C' ∈ C | X ⊆ C'}` in a closure system `C`. -/
def filter (C : ClosureSystem V) (X : Finset α) : Finset (Finset α) := C.closed.filter (X ⊆ ·)

theorem filter_def (C : ClosureSystem V) (X : Finset α) :
    C.filter X = C.closed.filter (X ⊆ ·) := rfl
@[simp, grind =] lemma mem_filter_iff {C : ClosureSystem V} {X Y : Finset α} :
    Y ∈ C.filter X ↔ Y ∈ C ∧ X ⊆ Y := by rw [filter_def, Finset.mem_filter, mem_closed_iff]

/-- The order ideal `↓S = ⋃_{X ∈ S} ↓X` generated by a family `S` in `C`. -/
def idealFamily (C : ClosureSystem V) (S : Finset (Finset α)) : Finset (Finset α) :=
  S.biUnion C.ideal

theorem idealFamily_def (C : ClosureSystem V) (S : Finset (Finset α)) :
    C.idealFamily S = S.biUnion C.ideal := rfl
@[simp, grind =] lemma mem_idealFamily_iff {C : ClosureSystem V} {S : Finset (Finset α)}
    {Y : Finset α} : Y ∈ C.idealFamily S ↔ Y ∈ C ∧ ∃ X ∈ S, Y ⊆ X := by
  rw [idealFamily_def, Finset.mem_biUnion]; simp only [mem_ideal_iff]
  exact ⟨fun ⟨X, h1, h2, h3⟩ ↦ ⟨h2, X, h1, h3⟩, fun ⟨h2, X, h1, h3⟩ ↦ ⟨X, h1, h2, h3⟩⟩

/-- The order filter `↑S = ⋃_{X ∈ S} ↑X` generated by a family `S` in `C`. -/
def filterFamily (C : ClosureSystem V) (S : Finset (Finset α)) : Finset (Finset α) :=
  S.biUnion C.filter

theorem filterFamily_def (C : ClosureSystem V) (S : Finset (Finset α)) :
    C.filterFamily S = S.biUnion C.filter := rfl
@[simp, grind =] lemma mem_filterFamily_iff {C : ClosureSystem V} {S : Finset (Finset α)}
    {Y : Finset α} : Y ∈ C.filterFamily S ↔ Y ∈ C ∧ ∃ X ∈ S, X ⊆ Y := by
  rw [filterFamily_def, Finset.mem_biUnion]; simp only [mem_filter_iff]
  exact ⟨fun ⟨X, h1, h2, h3⟩ ↦ ⟨h2, X, h1, h3⟩, fun ⟨h2, X, h1, h3⟩ ↦ ⟨X, h1, h2, h3⟩⟩

/-- When `U ∈ C`, the principal ideal `C.ideal U` forms a closure system over `U`. -/
def idealClosureSystem (C : ClosureSystem V) {U : Finset α} (hU : U ∈ C) : ClosureSystem U where
  closed := C.ideal U
  subset_ground _ hY := (C.mem_ideal_iff.mp hY).2
  ground_mem := C.mem_ideal_iff.mpr ⟨hU, Finset.Subset.rfl⟩
  inter_mem _ h₁ _ h₂ := C.mem_ideal_iff.mpr
    ⟨C.inter_mem_of_mem (C.mem_ideal_iff.mp h₁).1 (C.mem_ideal_iff.mp h₂).1,
      Finset.inter_subset_left.trans (C.mem_ideal_iff.mp h₁).2⟩

theorem idealClosureSystem_def (C : ClosureSystem V) {U : Finset α} (hU : U ∈ C) :
    (C.idealClosureSystem hU).closed = C.ideal U := rfl
@[simp, grind =] lemma mem_idealClosureSystem_iff (C : ClosureSystem V) {U : Finset α}
    (hU : U ∈ C) {Y : Finset α} : Y ∈ C.idealClosureSystem hU ↔ Y ∈ C ∧ Y ⊆ U := C.mem_ideal_iff

/-- For `V₁ ∪ V₂ ⊆ V`, the trace `(↑V₂) : V₁` of the principal filter of `V₂` on `V₁` forms a
closure system over `V₁`. -/
def traceFilterClosureSystem (C : ClosureSystem V) {V₁ V₂ : Finset α}
    (hsub : V₁ ∪ V₂ ⊆ V) : ClosureSystem V₁ where
  closed := trace (C.filter V₂) V₁
  subset_ground _ hY := by
    rcases mem_trace_iff.mp hY with ⟨_, -, rfl⟩; exact Finset.inter_subset_right
  ground_mem := mem_trace_iff.mpr
    ⟨V, C.mem_filter_iff.mpr ⟨C.ground_mem_self, Finset.subset_union_right.trans hsub⟩,
      Finset.inter_eq_right.mpr (Finset.subset_union_left.trans hsub)⟩
  inter_mem _ h₁ _ h₂ := by
    rcases mem_trace_iff.mp h₁ with ⟨Z₁, hZ₁, rfl⟩; rcases mem_trace_iff.mp h₂ with ⟨Z₂, hZ₂, rfl⟩
    rcases C.mem_filter_iff.mp hZ₁ with ⟨hZ₁C, hV₂Z₁⟩
    rcases C.mem_filter_iff.mp hZ₂ with ⟨hZ₂C, hV₂Z₂⟩
    refine mem_trace_iff.mpr ⟨Z₁ ∩ Z₂,
      C.mem_filter_iff.mpr ⟨C.inter_mem_of_mem hZ₁C hZ₂C, Finset.subset_inter hV₂Z₁ hV₂Z₂⟩, ?_⟩
    ext x; simp only [Finset.mem_inter]; tauto

theorem traceFilterClosureSystem_def (C : ClosureSystem V) {V₁ V₂ : Finset α}
    (hsub : V₁ ∪ V₂ ⊆ V) : (C.traceFilterClosureSystem hsub).closed = trace (C.filter V₂) V₁ := rfl
@[simp, grind =] lemma mem_traceFilterClosureSystem_iff (C : ClosureSystem V) {V₁ V₂ : Finset α}
    (hsub : V₁ ∪ V₂ ⊆ V) {X : Finset α} :
    X ∈ C.traceFilterClosureSystem hsub ↔ ∃ Z ∈ C, V₂ ⊆ Z ∧ Z ∩ V₁ = X := by
  simp only [← mem_closed_iff, traceFilterClosureSystem_def, mem_trace_iff, mem_filter_iff]
  exact ⟨fun ⟨Z, ⟨h1, h2⟩, h3⟩ ↦ ⟨Z, h1, h2, h3⟩, fun ⟨Z, h1, h2, h3⟩ ↦ ⟨Z, ⟨h1, h2⟩, h3⟩⟩

/-- A closed set `M ∈ C` is meet-irreducible if `M ≠ V` and whenever `M = C₁ ∩ C₂` with
`C₁, C₂ ∈ C`, either `M = C₁` or `M = C₂`. -/
def IsMeetIrred (C : ClosureSystem V) (M : Finset α) : Prop :=
  M ∈ C ∧ M ≠ V ∧ ∀ C₁ ∈ C, ∀ C₂ ∈ C, M = C₁ ∩ C₂ → M = C₁ ∨ M = C₂

theorem isMeetIrred_def (C : ClosureSystem V) (M : Finset α) :
    C.IsMeetIrred M = (M ∈ C ∧ M ≠ V ∧ ∀ C₁ ∈ C, ∀ C₂ ∈ C, M = C₁ ∩ C₂ → M = C₁ ∨ M = C₂) := rfl
theorem isMeetIrred_iff (C : ClosureSystem V) (M : Finset α) :
    C.IsMeetIrred M ↔ M ∈ C ∧ M ≠ V ∧ ∀ C₁ ∈ C, ∀ C₂ ∈ C, M = C₁ ∩ C₂ → M = C₁ ∨ M = C₂ := Iff.rfl

/-- Decidability of `C.IsMeetIrred`. -/
instance instDecidablePredIsMeetIrred (C : ClosureSystem V) : DecidablePred C.IsMeetIrred :=
  fun M ↦ inferInstanceAs
    (Decidable (M ∈ C ∧ M ≠ V ∧ ∀ C₁ ∈ C, ∀ C₂ ∈ C, M = C₁ ∩ C₂ → M = C₁ ∨ M = C₂))

lemma IsMeetIrred.mem {C : ClosureSystem V} {M : Finset α} (hM : C.IsMeetIrred M) : M ∈ C := hM.1
lemma IsMeetIrred.ne_ground {C : ClosureSystem V} {M : Finset α} (hM : C.IsMeetIrred M) :
    M ≠ V := hM.2.1
lemma IsMeetIrred.eq_or_eq {C : ClosureSystem V} {M C₁ C₂ : Finset α} (hM : C.IsMeetIrred M)
    (h₁ : C₁ ∈ C) (h₂ : C₂ ∈ C) (hEq : M = C₁ ∩ C₂) : M = C₁ ∨ M = C₂ :=
  hM.2.2 C₁ h₁ C₂ h₂ hEq
@[simp] lemma not_isMeetIrred_ground (C : ClosureSystem V) : ¬ C.IsMeetIrred V :=
  fun h ↦ h.ne_ground rfl

/-- Equivalence between `C.IsMeetIrred` and `InfIrred` on the closure lattice `C.Elem`. -/
theorem isMeetIrred_iff_infIrred {C : ClosureSystem V} {m : C.Elem} :
    C.IsMeetIrred m.1 ↔ InfIrred m := by
  rw [isMeetIrred_def, infIrred_iff_ne_top_and_forall]
  refine ⟨fun ⟨_, hne, hirr⟩ ↦ ⟨fun htop ↦ hne (congrArg Subtype.val htop), fun x y hxy ↦
      (hirr x.1 x.2 y.1 y.2 (congrArg Subtype.val hxy).symm).imp
        (fun h ↦ Subtype.ext h.symm) (fun h ↦ Subtype.ext h.symm)⟩,
    fun ⟨hne, hirr⟩ ↦ ⟨m.2, fun hMV ↦ hne (Subtype.ext hMV), fun C₁ h₁ C₂ h₂ hEq ↦
      (hirr (⟨C₁, h₁⟩ : C.Elem) (⟨C₂, h₂⟩ : C.Elem) (Subtype.ext hEq.symm)).imp
        (fun h ↦ (congrArg Subtype.val h).symm) (fun h ↦ (congrArg Subtype.val h).symm)⟩⟩

/-- A set `M` is meet-irreducible in `C` if and only if `M ∈ C` and `M` has a unique upper cover
in `C`. -/
theorem isMeetIrred_iff_existsUnique_covers {C : ClosureSystem V} {M : Finset α} :
    C.IsMeetIrred M ↔ M ∈ C ∧ ∃! Y, C.Covers M Y := by
  by_cases hM : M ∈ C
  · let m : C.Elem := ⟨M, hM⟩
    rw [show M = m.1 from rfl, isMeetIrred_iff_infIrred, infIrred_iff_existsUnique_covBy]
    simp only [m.2, true_and]
    exact ⟨fun ⟨y, hmy, huniq⟩ ↦ ⟨y.1, covers_iff_covBy.mpr hmy, fun Y hCov ↦
      congrArg Subtype.val (huniq ⟨Y, hCov.right_mem⟩ (covers_iff_covBy.mp hCov))⟩,
      fun ⟨Y, hCov, huniq⟩ ↦ ⟨⟨Y, hCov.right_mem⟩, covers_iff_covBy.mp hCov, fun y hmy ↦
        Subtype.ext (huniq y.1 (covers_iff_covBy.mpr hmy))⟩⟩
  · exact ⟨fun h ↦ False.elim (hM h.mem), fun h ↦ False.elim (hM h.1)⟩

/-- The finite family `M(C)` of all meet-irreducible elements of `C`. -/
def meetIrreds (C : ClosureSystem V) : Finset (Finset α) := C.closed.filter C.IsMeetIrred

theorem meetIrreds_def (C : ClosureSystem V) : C.meetIrreds = C.closed.filter C.IsMeetIrred := rfl
@[simp, grind =] theorem mem_meetIrreds_iff {C : ClosureSystem V} {M : Finset α} :
    M ∈ C.meetIrreds ↔ C.IsMeetIrred M := by
  rw [meetIrreds_def, Finset.mem_filter, mem_closed_iff]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.mem, h⟩⟩
lemma meetIrreds_subset_closed (C : ClosureSystem V) : C.meetIrreds ⊆ C.closed :=
  Finset.filter_subset _ _

/-- The subfamily `M(X) = {M ∈ M(C) | X ⊆ M}` of meet-irreducible elements of `C` containing `X`. -/
def meetIrredsAbove (C : ClosureSystem V) (X : Finset α) : Finset (Finset α) :=
  C.meetIrreds.filter (X ⊆ ·)

theorem meetIrredsAbove_def (C : ClosureSystem V) (X : Finset α) :
    C.meetIrredsAbove X = C.meetIrreds.filter (X ⊆ ·) := rfl
@[simp, grind =] theorem mem_meetIrredsAbove_iff {C : ClosureSystem V} {X M : Finset α} :
    M ∈ C.meetIrredsAbove X ↔ C.IsMeetIrred M ∧ X ⊆ M := by
  rw [meetIrredsAbove_def, Finset.mem_filter, mem_meetIrreds_iff]

private lemma mem_coe_finset_inf_elem {C : ClosureSystem V} {s : Finset C.Elem} {x : α}
    (hxV : x ∈ V) (hAll : ∀ b ∈ s, x ∈ b.1) : x ∈ (s.inf id : C.Elem).1 := by
  induction s using Finset.induction_on with
  | empty => exact hxV
  | insert b s _ ih =>
    rw [Finset.inf_insert, Elem.coe_inf, Finset.mem_inter]
    exact ⟨hAll b (Finset.mem_insert_self b s),
      ih fun d hd ↦ hAll d (Finset.mem_insert_of_mem hd)⟩

/-- Every closed set `X ∈ C` equals the intersection over `V` of the meet-irreducible elements
`C.meetIrredsAbove X` containing `X`. -/
theorem eq_fold_inter_meetIrredsAbove {C : ClosureSystem V} {X : Finset α} (hX : X ∈ C) :
    X = (C.meetIrredsAbove X).fold (· ∩ ·) V id := by
  refine Finset.Subset.antisymm (fun x hx ↦ mem_fold_inter_iff.mpr
    ⟨C.subset_ground_of_mem hX hx, fun M hM ↦ (C.mem_meetIrredsAbove_iff.mp hM).2 hx⟩) ?_
  let a : C.Elem := ⟨X, hX⟩
  obtain ⟨s, hsinf, hsirr⟩ := exists_infIrred_decomposition a
  intro x hx; rcases mem_fold_inter_iff.mp hx with ⟨hxV, hxAll⟩
  have hx_inf : x ∈ (s.inf id : C.Elem).1 := mem_coe_finset_inf_elem hxV fun b hb ↦ hxAll b.1
    (C.mem_meetIrredsAbove_iff.mpr ⟨isMeetIrred_iff_infIrred.mpr (hsirr hb),
      show a ≤ b from hsinf ▸ Finset.inf_le hb⟩)
  rwa [hsinf] at hx_inf

/-- Any proper closed set `X ∈ C` (`X ≠ V`) is contained in at least one meet-irreducible element
of `C`. -/
theorem meetIrredsAbove_nonempty {C : ClosureSystem V} {X : Finset α}
    (hX : X ∈ C) (hne : X ≠ V) : (C.meetIrredsAbove X).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]; intro hemp
  have hfold := C.eq_fold_inter_meetIrredsAbove hX
  rw [hemp, Finset.fold_empty] at hfold; exact hne hfold

/-- A closure system `C` over `V` is standard if `C.closure {u} \ {u} ∈ C` for every `u ∈ V`. -/
def IsStandard (C : ClosureSystem V) : Prop := ∀ u ∈ V, C.closure {u} \ {u} ∈ C

theorem isStandard_def (C : ClosureSystem V) :
    C.IsStandard = (∀ u ∈ V, C.closure {u} \ {u} ∈ C) := rfl
theorem isStandard_iff (C : ClosureSystem V) :
    C.IsStandard ↔ ∀ u ∈ V, C.closure {u} \ {u} ∈ C := Iff.rfl

/-- Decidability of `ClosureSystem.IsStandard`. -/
instance instDecidableIsStandard (C : ClosureSystem V) : Decidable C.IsStandard :=
  inferInstanceAs (Decidable (∀ u ∈ V, C.closure {u} \ {u} ∈ C))

/-- In any standard closure system `C`, the empty set is closed. -/
theorem IsStandard.empty_mem {C : ClosureSystem V} (hC : C.IsStandard) : ∅ ∈ C := by
  suffices hEq : C.closure ∅ = ∅ from hEq ▸ C.closure_mem ∅
  by_contra hne
  obtain ⟨u, hu⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  have hsub : C.closure ∅ ⊆ C.closure {u} \ {u} :=
    C.closure_subset_of_mem (hC u (C.closure_subset_ground ∅ hu)) (Finset.empty_subset _)
  exact (Finset.mem_sdiff.mp (hsub hu)).2 (Finset.mem_singleton_self u)

/-- A closure system `C` over `V` is Boolean if every subset of `V` is closed (`C.closed = 2^V`). -/
def IsBoolean (C : ClosureSystem V) : Prop := C.closed = V.powerset

theorem isBoolean_def (C : ClosureSystem V) : C.IsBoolean = (C.closed = V.powerset) := rfl
theorem isBoolean_iff (C : ClosureSystem V) : C.IsBoolean ↔ C.closed = V.powerset := Iff.rfl

/-- The Boolean closure system `2^V` over `V` in which all subsets of `V` are closed. -/
def powerset (V : Finset α) : ClosureSystem V where
  closed := V.powerset
  subset_ground _ hX := Finset.mem_powerset.mp hX
  ground_mem := Finset.mem_powerset.mpr Finset.Subset.rfl
  inter_mem _ h₁ _ _ :=
    Finset.mem_powerset.mpr (Finset.inter_subset_left.trans (Finset.mem_powerset.mp h₁))

theorem powerset_def (V : Finset α) : (powerset V).closed = V.powerset := rfl
@[simp, grind =] lemma mem_powerset_iff {X : Finset α} : X ∈ powerset V ↔ X ⊆ V :=
  Finset.mem_powerset
lemma isBoolean_powerset (V : Finset α) : (powerset V).IsBoolean := rfl
lemma IsBoolean.mem_iff {C : ClosureSystem V} (hC : C.IsBoolean) {X : Finset α} :
    X ∈ C ↔ X ⊆ V := by rw [← mem_closed_iff, hC, Finset.mem_powerset]
lemma IsBoolean.isStandard {C : ClosureSystem V} (hC : C.IsBoolean) : C.IsStandard :=
  fun u _ ↦ hC.mem_iff.mpr (Finset.sdiff_subset.trans (C.closure_subset_ground {u}))

/-- A closure system `C` over `V` is distributive if it is closed under binary union. -/
def IsDistributive (C : ClosureSystem V) : Prop := ∀ C₁ ∈ C, ∀ C₂ ∈ C, C₁ ∪ C₂ ∈ C

theorem isDistributive_def (C : ClosureSystem V) :
    C.IsDistributive = (∀ C₁ ∈ C, ∀ C₂ ∈ C, C₁ ∪ C₂ ∈ C) := rfl
theorem isDistributive_iff (C : ClosureSystem V) :
    C.IsDistributive ↔ ∀ C₁ ∈ C, ∀ C₂ ∈ C, C₁ ∪ C₂ ∈ C := Iff.rfl

lemma IsBoolean.isDistributive {C : ClosureSystem V} (hC : C.IsBoolean) : C.IsDistributive :=
  fun _ h₁ _ h₂ ↦ hC.mem_iff.mpr (Finset.union_subset (hC.mem_iff.mp h₁) (hC.mem_iff.mp h₂))

/-- `(V₁, V₂)` is a non-trivial bipartition of `V` if `V₁ ∪ V₂ = V`, `V₁` and `V₂` are disjoint,
and both `V₁` and `V₂` are non-empty. -/
def IsBipartition (V V₁ V₂ : Finset α) : Prop :=
  V₁ ∪ V₂ = V ∧ Disjoint V₁ V₂ ∧ V₁.Nonempty ∧ V₂.Nonempty

theorem isBipartition_def (V V₁ V₂ : Finset α) :
    IsBipartition V V₁ V₂ = (V₁ ∪ V₂ = V ∧ Disjoint V₁ V₂ ∧ V₁.Nonempty ∧ V₂.Nonempty) := rfl
theorem isBipartition_iff (V V₁ V₂ : Finset α) :
    IsBipartition V V₁ V₂ ↔ V₁ ∪ V₂ = V ∧ Disjoint V₁ V₂ ∧ V₁.Nonempty ∧ V₂.Nonempty := Iff.rfl

/-- Decidability of `ClosureSystem.IsBipartition`. -/
instance instDecidableIsBipartition (V V₁ V₂ : Finset α) : Decidable (IsBipartition V V₁ V₂) :=
  inferInstanceAs (Decidable (V₁ ∪ V₂ = V ∧ Disjoint V₁ V₂ ∧ V₁.Nonempty ∧ V₂.Nonempty))

lemma IsBipartition.union_eq {V V₁ V₂ : Finset α} (h : IsBipartition V V₁ V₂) : V₁ ∪ V₂ = V := h.1
lemma IsBipartition.disjoint {V V₁ V₂ : Finset α} (h : IsBipartition V V₁ V₂) :
    Disjoint V₁ V₂ := h.2.1
lemma IsBipartition.left_nonempty {V V₁ V₂ : Finset α} (h : IsBipartition V V₁ V₂) :
    V₁.Nonempty := h.2.2.1
lemma IsBipartition.right_nonempty {V V₁ V₂ : Finset α} (h : IsBipartition V V₁ V₂) :
    V₂.Nonempty := h.2.2.2
lemma IsBipartition.subset_left {V V₁ V₂ : Finset α} (h : IsBipartition V V₁ V₂) : V₁ ⊆ V :=
  h.union_eq ▸ Finset.subset_union_left
lemma IsBipartition.subset_right {V V₁ V₂ : Finset α} (h : IsBipartition V V₁ V₂) : V₂ ⊆ V :=
  h.union_eq ▸ Finset.subset_union_right
@[symm] lemma IsBipartition.symm {V V₁ V₂ : Finset α} (h : IsBipartition V V₁ V₂) :
    IsBipartition V V₂ V₁ :=
  ⟨(Finset.union_comm V₂ V₁).trans h.union_eq, h.disjoint.symm, h.right_nonempty, h.left_nonempty⟩

private lemma union_inter_left_of_disjoint {V₁ V₂ A₁ A₂ : Finset α}
    (hdisj : Disjoint V₁ V₂) (hA₁ : A₁ ⊆ V₁) (hA₂ : A₂ ⊆ V₂) : (A₁ ∪ A₂) ∩ V₁ = A₁ := by
  ext x; simp only [Finset.mem_inter, Finset.mem_union]
  exact ⟨fun ⟨hx, hxV₁⟩ ↦ hx.elim id fun hxA₂ ↦
    False.elim (Finset.disjoint_left.mp hdisj hxV₁ (hA₂ hxA₂)),
    fun hxA₁ ↦ ⟨Or.inl hxA₁, hA₁ hxA₁⟩⟩

private lemma union_inter_right_of_disjoint {V₁ V₂ A₁ A₂ : Finset α}
    (hdisj : Disjoint V₁ V₂) (hA₁ : A₁ ⊆ V₁) (hA₂ : A₂ ⊆ V₂) : (A₁ ∪ A₂) ∩ V₂ = A₂ := by
  rw [Finset.union_comm]; exact union_inter_left_of_disjoint hdisj.symm hA₂ hA₁

private lemma union_inter_union_of_disjoint {V₁ V₂ A₁ A₂ B₁ B₂ : Finset α}
    (hdisj : Disjoint V₁ V₂) (hA₁ : A₁ ⊆ V₁) (hA₂ : A₂ ⊆ V₂) (hB₁ : B₁ ⊆ V₁) (hB₂ : B₂ ⊆ V₂) :
    (A₁ ∪ A₂) ∩ (B₁ ∪ B₂) = (A₁ ∩ B₁) ∪ (A₂ ∩ B₂) := by
  ext x; simp only [Finset.mem_inter, Finset.mem_union]
  refine ⟨?_, fun h ↦ h.elim (fun ⟨h₁, h₂⟩ ↦ ⟨Or.inl h₁, Or.inl h₂⟩)
    fun ⟨h₁, h₂⟩ ↦ ⟨Or.inr h₁, Or.inr h₂⟩⟩
  rintro ⟨hA | hA, hB | hB⟩
  · exact Or.inl ⟨hA, hB⟩
  · exact False.elim (Finset.disjoint_left.mp hdisj (hA₁ hA) (hB₂ hB))
  · exact False.elim (Finset.disjoint_left.mp hdisj (hB₁ hB) (hA₂ hA))
  · exact Or.inr ⟨hA, hB⟩

/-- The direct product `C₁ × C₂ = {X₁ ∪ X₂ | X₁ ∈ C₁, X₂ ∈ C₂}` of two closure systems over
disjoint ground sets `V₁` and `V₂`. -/
def prod {V₁ V₂ : Finset α} (hdisj : Disjoint V₁ V₂)
    (C₁ : ClosureSystem V₁) (C₂ : ClosureSystem V₂) : ClosureSystem (V₁ ∪ V₂) where
  closed := (C₁.closed ×ˢ C₂.closed).image fun p ↦ p.1 ∪ p.2
  subset_ground _ hX := by
    rcases Finset.mem_image.mp hX with ⟨⟨A₁, A₂⟩, hp, rfl⟩
    rcases Finset.mem_product.mp hp with ⟨hA₁, hA₂⟩
    exact Finset.union_subset_union (C₁.subset_ground_of_mem hA₁) (C₂.subset_ground_of_mem hA₂)
  ground_mem := Finset.mem_image.mpr
    ⟨(V₁, V₂), Finset.mem_product.mpr ⟨C₁.ground_mem_self, C₂.ground_mem_self⟩, rfl⟩
  inter_mem _ hX _ hY := by
    rcases Finset.mem_image.mp hX with ⟨⟨A₁, A₂⟩, hpA, rfl⟩
    rcases Finset.mem_image.mp hY with ⟨⟨B₁, B₂⟩, hpB, rfl⟩
    rcases Finset.mem_product.mp hpA with ⟨hA₁, hA₂⟩
    rcases Finset.mem_product.mp hpB with ⟨hB₁, hB₂⟩
    rw [union_inter_union_of_disjoint hdisj (C₁.subset_ground_of_mem hA₁)
      (C₂.subset_ground_of_mem hA₂) (C₁.subset_ground_of_mem hB₁) (C₂.subset_ground_of_mem hB₂)]
    exact Finset.mem_image.mpr ⟨(A₁ ∩ B₁, A₂ ∩ B₂),
      Finset.mem_product.mpr ⟨C₁.inter_mem_of_mem hA₁ hB₁, C₂.inter_mem_of_mem hA₂ hB₂⟩, rfl⟩

theorem prod_def {V₁ V₂ : Finset α} (hdisj : Disjoint V₁ V₂)
    (C₁ : ClosureSystem V₁) (C₂ : ClosureSystem V₂) :
    (C₁.prod hdisj C₂).closed = (C₁.closed ×ˢ C₂.closed).image fun p ↦ p.1 ∪ p.2 := rfl

/-- Characterization of closed sets in `C₁.prod hdisj C₂` by trace projections on `V₁` and `V₂`. -/
@[simp, grind =] theorem mem_prod_iff {V₁ V₂ : Finset α} {hdisj : Disjoint V₁ V₂}
    {C₁ : ClosureSystem V₁} {C₂ : ClosureSystem V₂} {X : Finset α} :
    X ∈ C₁.prod hdisj C₂ ↔ X ⊆ V₁ ∪ V₂ ∧ X ∩ V₁ ∈ C₁ ∧ X ∩ V₂ ∈ C₂ := by
  rw [← mem_closed_iff, prod_def, Finset.mem_image]
  refine ⟨?_, fun ⟨hsub, h₁, h₂⟩ ↦ ⟨(X ∩ V₁, X ∩ V₂), Finset.mem_product.mpr ⟨h₁, h₂⟩, by
    rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hsub]⟩⟩
  rintro ⟨⟨A₁, A₂⟩, hp, rfl⟩
  rcases Finset.mem_product.mp hp with ⟨hA₁, hA₂⟩
  have h₁ := C₁.subset_ground_of_mem hA₁; have h₂ := C₂.subset_ground_of_mem hA₂
  rw [union_inter_left_of_disjoint hdisj h₁ h₂, union_inter_right_of_disjoint hdisj h₁ h₂]
  exact ⟨Finset.union_subset_union h₁ h₂, hA₁, hA₂⟩

/-- For `X₁ ⊆ V₁` and `X₂ ⊆ V₂`, `X₁ ∪ X₂ ∈ C₁.prod hdisj C₂` iff `X₁ ∈ C₁` and `X₂ ∈ C₂`. -/
theorem union_mem_prod_iff {V₁ V₂ : Finset α} {hdisj : Disjoint V₁ V₂}
    {C₁ : ClosureSystem V₁} {C₂ : ClosureSystem V₂} {X₁ X₂ : Finset α}
    (hX₁ : X₁ ⊆ V₁) (hX₂ : X₂ ⊆ V₂) :
    X₁ ∪ X₂ ∈ C₁.prod hdisj C₂ ↔ X₁ ∈ C₁ ∧ X₂ ∈ C₂ := by
  rw [mem_prod_iff, union_inter_left_of_disjoint hdisj hX₁ hX₂,
    union_inter_right_of_disjoint hdisj hX₁ hX₂]
  exact ⟨fun ⟨_, h₁, h₂⟩ ↦ ⟨h₁, h₂⟩,
    fun ⟨h₁, h₂⟩ ↦ ⟨Finset.union_subset_union hX₁ hX₂, h₁, h₂⟩⟩

private lemma prod_symm_mem_iff {V₁ V₂ : Finset α} (hdisj : Disjoint V₁ V₂)
    (C₁ : ClosureSystem V₁) (C₂ : ClosureSystem V₂) (X : Finset α) :
    X ∈ C₁.prod hdisj C₂ ↔ X ∈ C₂.prod hdisj.symm C₁ := by
  rw [mem_prod_iff, mem_prod_iff, Finset.union_comm V₁ V₂]; tauto

private lemma prod_symm_isMeetIrred_iff {V₁ V₂ : Finset α} (hdisj : Disjoint V₁ V₂)
    (C₁ : ClosureSystem V₁) (C₂ : ClosureSystem V₂) (M : Finset α) :
    (C₁.prod hdisj C₂).IsMeetIrred M ↔ (C₂.prod hdisj.symm C₁).IsMeetIrred M := by
  simp only [isMeetIrred_def, prod_symm_mem_iff hdisj C₁ C₂, Finset.union_comm V₁ V₂]

private lemma isMeetIrred_union_right_prod {V₁ V₂ : Finset α} (hdisj : Disjoint V₁ V₂)
    {C₁ : ClosureSystem V₁} (C₂ : ClosureSystem V₂) {M₁ : Finset α} (hM₁ : C₁.IsMeetIrred M₁) :
    (C₁.prod hdisj C₂).IsMeetIrred (M₁ ∪ V₂) := by
  have hM₁V₁ : M₁ ⊆ V₁ := C₁.subset_ground_of_mem hM₁.mem
  refine ⟨(union_mem_prod_iff hM₁V₁ Finset.Subset.rfl).mpr ⟨hM₁.mem, C₂.ground_mem_self⟩,
    fun hEq ↦ hM₁.ne_ground ?_, fun A hA B hB hAB ↦ ?_⟩
  · have hcap := congrArg (· ∩ V₁) hEq
    rwa [union_inter_left_of_disjoint hdisj hM₁V₁ Finset.Subset.rfl,
      union_inter_left_of_disjoint hdisj Finset.Subset.rfl Finset.Subset.rfl] at hcap
  · rcases mem_prod_iff.mp hA with ⟨hAsub, hA₁, -⟩; rcases mem_prod_iff.mp hB with ⟨hBsub, hB₁, -⟩
    have hAeq : A = (A ∩ V₁) ∪ (A ∩ V₂) := by
      rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hAsub]
    have hBeq : B = (B ∩ V₁) ∪ (B ∩ V₂) := by
      rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hBsub]
    have hV₂sub : V₂ ⊆ (A ∩ V₂) ∩ (B ∩ V₂) := by
      have hcap := congrArg (· ∩ V₂) hAB
      rw [union_inter_right_of_disjoint hdisj hM₁V₁ Finset.Subset.rfl] at hcap
      intro x hx; rw [hcap] at hx; simp only [Finset.mem_inter] at hx ⊢; tauto
    have hAV₂ : A ∩ V₂ = V₂ :=
      Finset.Subset.antisymm Finset.inter_subset_right (hV₂sub.trans Finset.inter_subset_left)
    have hBV₂ : B ∩ V₂ = V₂ :=
      Finset.Subset.antisymm Finset.inter_subset_right (hV₂sub.trans Finset.inter_subset_right)
    have hM₁eq : M₁ = (A ∩ V₁) ∩ (B ∩ V₁) := by
      have hcap := congrArg (· ∩ V₁) hAB
      rw [union_inter_left_of_disjoint hdisj hM₁V₁ Finset.Subset.rfl] at hcap
      rw [hcap]; ext x; simp only [Finset.mem_inter]; tauto
    exact (hM₁.eq_or_eq hA₁ hB₁ hM₁eq).imp
      (fun hMA ↦ by rw [hAeq, ← hMA, hAV₂]) (fun hMB ↦ by rw [hBeq, ← hMB, hBV₂])

private lemma isMeetIrred_of_prod_union_right {V₁ V₂ : Finset α} (hdisj : Disjoint V₁ V₂)
    {C₁ : ClosureSystem V₁} {C₂ : ClosureSystem V₂} {M₁ : Finset α} (hM₁C : M₁ ∈ C₁)
    (hM : (C₁.prod hdisj C₂).IsMeetIrred (M₁ ∪ V₂)) : C₁.IsMeetIrred M₁ := by
  have hM₁sub := C₁.subset_ground_of_mem hM₁C
  refine ⟨hM₁C, fun hEq ↦ hM.ne_ground (by rw [hEq]), fun A₁ hA₁ B₁ hB₁ hM₁AB ↦ ?_⟩
  have hA₁sub := C₁.subset_ground_of_mem hA₁; have hB₁sub := C₁.subset_ground_of_mem hB₁
  have hAU : A₁ ∪ V₂ ∈ C₁.prod hdisj C₂ :=
    (union_mem_prod_iff hA₁sub Finset.Subset.rfl).mpr ⟨hA₁, C₂.ground_mem_self⟩
  have hBU : B₁ ∪ V₂ ∈ C₁.prod hdisj C₂ :=
    (union_mem_prod_iff hB₁sub Finset.Subset.rfl).mpr ⟨hB₁, C₂.ground_mem_self⟩
  have hMAB : M₁ ∪ V₂ = (A₁ ∪ V₂) ∩ (B₁ ∪ V₂) := by
    rw [union_inter_union_of_disjoint hdisj hA₁sub Finset.Subset.rfl hB₁sub Finset.Subset.rfl,
      Finset.inter_self, ← hM₁AB]
  refine (hM.eq_or_eq hAU hBU hMAB).imp (fun hMA ↦ ?_) (fun hMB ↦ ?_)
  · have hc := congrArg (· ∩ V₁) hMA
    rwa [union_inter_left_of_disjoint hdisj hM₁sub Finset.Subset.rfl,
      union_inter_left_of_disjoint hdisj hA₁sub Finset.Subset.rfl] at hc
  · have hc := congrArg (· ∩ V₁) hMB
    rwa [union_inter_left_of_disjoint hdisj hM₁sub Finset.Subset.rfl,
      union_inter_left_of_disjoint hdisj hB₁sub Finset.Subset.rfl] at hc

/-- The meet-irreducible elements of the direct product `C₁ × C₂` over disjoint ground sets `V₁`
and `V₂` are `{M₁ ∪ V₂ | M₁ ∈ M(C₁)} ∪ {M₂ ∪ V₁ | M₂ ∈ M(C₂)}`. -/
theorem meetIrreds_prod {V₁ V₂ : Finset α} (hdisj : Disjoint V₁ V₂)
    (C₁ : ClosureSystem V₁) (C₂ : ClosureSystem V₂) :
    (C₁.prod hdisj C₂).meetIrreds =
      C₁.meetIrreds.image (· ∪ V₂) ∪ C₂.meetIrreds.image (· ∪ V₁) := by
  ext M; simp only [mem_meetIrreds_iff, Finset.mem_union, Finset.mem_image]
  constructor
  · intro hM
    rcases mem_prod_iff.mp hM.mem with ⟨hMsub, hM₁C, hM₂C⟩
    have hMeq : M = (M ∩ V₁) ∪ (M ∩ V₂) := by
      rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hMsub]
    have hleft : (M ∩ V₁) ∪ V₂ ∈ C₁.prod hdisj C₂ :=
      (union_mem_prod_iff Finset.inter_subset_right Finset.Subset.rfl).mpr
        ⟨hM₁C, C₂.ground_mem_self⟩
    have hright : V₁ ∪ (M ∩ V₂) ∈ C₁.prod hdisj C₂ :=
      (union_mem_prod_iff Finset.Subset.rfl Finset.inter_subset_right).mpr
        ⟨C₁.ground_mem_self, hM₂C⟩
    have hcap : M = ((M ∩ V₁) ∪ V₂) ∩ (V₁ ∪ (M ∩ V₂)) := by
      rw [union_inter_union_of_disjoint hdisj Finset.inter_subset_right Finset.Subset.rfl
        Finset.Subset.rfl Finset.inter_subset_right,
        Finset.inter_eq_left.mpr Finset.inter_subset_right,
        Finset.inter_eq_right.mpr Finset.inter_subset_right]
      exact hMeq
    rcases hM.eq_or_eq hleft hright hcap with hEq₁ | hEq₂
    · exact Or.inl ⟨M ∩ V₁, isMeetIrred_of_prod_union_right hdisj hM₁C (hEq₁ ▸ hM), hEq₁.symm⟩
    · have hM' : (C₂.prod hdisj.symm C₁).IsMeetIrred ((M ∩ V₂) ∪ V₁) :=
        (hEq₂.trans (Finset.union_comm V₁ (M ∩ V₂))) ▸
          (prod_symm_isMeetIrred_iff hdisj C₁ C₂ M).mp hM
      exact Or.inr ⟨M ∩ V₂, isMeetIrred_of_prod_union_right hdisj.symm hM₂C hM',
        (Finset.union_comm _ _).trans hEq₂.symm⟩
  · rintro (⟨M₁, hM₁, rfl⟩ | ⟨M₂, hM₂, rfl⟩)
    · exact isMeetIrred_union_right_prod hdisj C₂ hM₁
    · exact (prod_symm_isMeetIrred_iff hdisj C₁ C₂ _).mpr
        (isMeetIrred_union_right_prod hdisj.symm C₁ hM₂)

/-- The two meet-irreducible classes `{M₁ ∪ V₂ | M₁ ∈ M(C₁)}` and `{M₂ ∪ V₁ | M₂ ∈ M(C₂)}` in
`C₁ × C₂` are disjoint. -/
theorem disjoint_image_meetIrreds_prod {V₁ V₂ : Finset α} (hdisj : Disjoint V₁ V₂)
    (C₁ : ClosureSystem V₁) (C₂ : ClosureSystem V₂) :
    Disjoint (C₁.meetIrreds.image (· ∪ V₂)) (C₂.meetIrreds.image (· ∪ V₁)) := by
  rw [Finset.disjoint_left]; intro X hX₁ hX₂
  rcases Finset.mem_image.mp hX₁ with ⟨M₁, hM₁, rfl⟩
  rcases Finset.mem_image.mp hX₂ with ⟨M₂, hM₂, hEq⟩
  have hM₁' := C₁.mem_meetIrreds_iff.mp hM₁; have hM₂' := C₂.mem_meetIrreds_iff.mp hM₂
  have hc := congrArg (· ∩ V₁) hEq
  rw [Finset.union_comm M₂ V₁,
    union_inter_left_of_disjoint hdisj Finset.Subset.rfl (C₂.subset_ground_of_mem hM₂'.mem),
    union_inter_left_of_disjoint hdisj (C₁.subset_ground_of_mem hM₁'.mem) Finset.Subset.rfl] at hc
  exact hM₁'.ne_ground hc.symm

/-- Additivity of the number of meet-irreducible elements under direct product of closure systems
over disjoint ground sets. -/
theorem card_meetIrreds_prod {V₁ V₂ : Finset α} (hdisj : Disjoint V₁ V₂)
    (C₁ : ClosureSystem V₁) (C₂ : ClosureSystem V₂) :
    (C₁.prod hdisj C₂).meetIrreds.card = C₁.meetIrreds.card + C₂.meetIrreds.card := by
  rw [meetIrreds_prod hdisj C₁ C₂,
    Finset.card_union_of_disjoint (disjoint_image_meetIrreds_prod hdisj C₁ C₂)]
  have hinj₁ : Set.InjOn (· ∪ V₂) (C₁.meetIrreds : Set (Finset α)) := fun A hA B hB hAB ↦ by
    have hc := congrArg (· ∩ V₁) (show A ∪ V₂ = B ∪ V₂ from hAB)
    rwa [union_inter_left_of_disjoint hdisj
        (C₁.subset_ground_of_mem (C₁.mem_meetIrreds_iff.mp hA).mem) Finset.Subset.rfl,
      union_inter_left_of_disjoint hdisj
        (C₁.subset_ground_of_mem (C₁.mem_meetIrreds_iff.mp hB).mem) Finset.Subset.rfl] at hc
  have hinj₂ : Set.InjOn (· ∪ V₁) (C₂.meetIrreds : Set (Finset α)) := fun A hA B hB hAB ↦ by
    have hc := congrArg (· ∩ V₂) (show A ∪ V₁ = B ∪ V₁ from hAB)
    rwa [Finset.union_comm A V₁, Finset.union_comm B V₁,
      union_inter_right_of_disjoint hdisj Finset.Subset.rfl
        (C₂.subset_ground_of_mem (C₂.mem_meetIrreds_iff.mp hA).mem),
      union_inter_right_of_disjoint hdisj Finset.Subset.rfl
        (C₂.subset_ground_of_mem (C₂.mem_meetIrreds_iff.mp hB).mem)] at hc
  rw [Finset.card_image_of_injOn hinj₁, Finset.card_image_of_injOn hinj₂]

end OrderAndMeetIrreds

end ClosureSystem

end Papers.arxiv_2202_05536
