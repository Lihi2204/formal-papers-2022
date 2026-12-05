module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: João Araújo, Choiwah Chow, Mikoláš Janota,
   "Boosting Isomorphic Model Filtering with Invariants", arXiv:2201.10516,
   https://arxiv.org/abs/2201.10516. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Multiset.Sort
public import Mathlib.ModelTheory.Semantics
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FinCases

/-!
# Preliminaries: Relational Algebras, Isomorphisms, and First-Order Invariance

Formalization of Section 2 (`sec:mathbackground`) of Araújo, Chow, and Janota,
*Boosting Isomorphic Model Filtering with Invariants* (`arXiv:2201.10516`).

Relational algebras $(D, \Sigma_F, \Sigma_R)$ and their isomorphisms are modeled directly on
Mathlib's canonical `FirstOrder.Language`, `FirstOrder.Language.Structure`, and
`FirstOrder.Language.Equiv` (`M ≃[L] N`).

## Main definitions

- `Papers.arxiv_2201_10516.indicator`: `{0, 1}`-valued indicator of a proposition.
- `Papers.arxiv_2201_10516.sortedInvariantVector`: sorted list of element-level invariants
  over a finite domain.
- `Papers.arxiv_2201_10516.assocPairFormula` and `Papers.arxiv_2201_10516.assocPairSet`:
  the Section 2 definable-set example $\{(x, y) \mid \exists z,\, (x * z) * y = x * (z * y)\}$.

## Main results

- `Papers.arxiv_2201_10516.order_eq_of_equiv`: isomorphism invariance of algebra order
  (`main.tex:163`).
- `Papers.arxiv_2201_10516.prop_solution_FOLformula`: Proposition 1
  (`prop:solution:FOLformula`), invariance of first-order formula satisfaction under isomorphism.
- `Papers.arxiv_2201_10516.image_realizeSet_eq`: preservation of first-order definable sets
  under isomorphism (Section 2, `main.tex:179-191`).
- `Papers.arxiv_2201_10516.sortedInvariantVector_eq_of_equiv`: sorted invariant vectors agree
  across isomorphic finite models whenever pointwise invariants match.
- `Papers.arxiv_2201_10516.weakRelationalIso_not_preserve_FOL`: counterexample showing that a
  one-way relation-preserving bijection (`FirstOrder.Language.Hom` with `Function.Bijective`,
  literal wording at `main.tex:170-171`) need not preserve first-order formulas, paired with
  `Papers.arxiv_2201_10516.equivOfBijectiveHomAndInv` giving the standard bidirectional repair.
-/

public section

namespace Papers.arxiv_2201_10516

universe u v

open FirstOrder FirstOrder.Language

section GeneralHelpers

/-- Indicator function mapping a proposition to `1` if it holds and `0` otherwise. -/
noncomputable def indicator (P : Prop) : ℕ := by
  classical exact if P then 1 else 0

/-- When `P` holds, `indicator P = 1`. -/
@[simp]
theorem indicator_of_pos {P : Prop} (h : P) : indicator P = 1 := by
  classical
  change (if P then 1 else 0) = 1
  simp [h]

/-- When `P` fails, `indicator P = 0`. -/
@[simp]
theorem indicator_of_neg {P : Prop} (h : ¬ P) : indicator P = 0 := by
  classical
  change (if P then 1 else 0) = 0
  simp [h]

/-- Equivalent propositions have equal `{0, 1}` indicators. -/
theorem indicator_congr {P Q : Prop} (h : P ↔ Q) : indicator P = indicator Q := by
  by_cases hP : P
  · rw [indicator_of_pos hP, indicator_of_pos (h.mp hP)]
  · rw [indicator_of_neg hP, indicator_of_neg (mt h.mpr hP)]

/-- The indicator function always takes values at most `1`. -/
theorem indicator_le_one (P : Prop) : indicator P ≤ 1 := by
  by_cases hP : P
  · simp [hP]
  · simp [hP]

/-- The sorted invariant vector of a finite domain `M` with respect to an element-level
invariant `inv : M → α` valued in a linearly ordered type `α`. -/
def sortedInvariantVector {M : Type*} [Fintype M] {α : Type*} [LinearOrder α]
    (inv : M → α) : List α :=
  (Finset.univ.val.map inv).sort (· ≤ ·)

/-- The length of `sortedInvariantVector inv` equals the order `Fintype.card M` of the domain. -/
@[simp]
theorem sortedInvariantVector_length {M : Type*} [Fintype M] {α : Type*} [LinearOrder α]
    (inv : M → α) : (sortedInvariantVector inv).length = Fintype.card M := by
  simp [sortedInvariantVector, Finset.card_univ]

/-- The list `sortedInvariantVector inv` is sorted in nondecreasing order. -/
theorem sortedInvariantVector_pairwise {M : Type*} [Fintype M] {α : Type*} [LinearOrder α]
    (inv : M → α) : (sortedInvariantVector inv).Pairwise (· ≤ ·) :=
  Multiset.pairwise_sort _ _

/-- The underlying multiset of `sortedInvariantVector inv` is the image of `Finset.univ.val`. -/
theorem sortedInvariantVector_coe {M : Type*} [Fintype M] {α : Type*} [LinearOrder α]
    (inv : M → α) : (sortedInvariantVector inv : Multiset α) = Finset.univ.val.map inv :=
  Multiset.sort_eq _ _

/-- Membership characterization for `sortedInvariantVector`: a value `y` occurs in
`sortedInvariantVector inv` iff `inv x = y` for some domain element `x`. -/
theorem mem_sortedInvariantVector {M : Type*} [Fintype M] {α : Type*} [LinearOrder α]
    (inv : M → α) {y : α} : y ∈ sortedInvariantVector inv ↔ ∃ x : M, inv x = y := by
  unfold sortedInvariantVector
  rw [Multiset.mem_sort, Multiset.mem_map]
  simp only [Finset.mem_val, Finset.mem_univ, true_and]

/-- If a bijection `e : A ≃ B` preserves an element-level invariant `inv`, then the sorted
invariant vectors of `A` and `B` are equal. -/
theorem sortedInvariantVector_eq_of_equiv {A B : Type*} [Fintype A] [Fintype B]
    {α : Type*} [LinearOrder α] (e : A ≃ B) {invA : A → α} {invB : B → α}
    (h : ∀ x : A, invB (e x) = invA x) :
    sortedInvariantVector invA = sortedInvariantVector invB := by
  unfold sortedInvariantVector
  congr 1
  rw [← Multiset.map_univ_val_equiv e, Multiset.map_map]
  refine Multiset.map_congr rfl fun x _ ↦ ?_
  exact (h x).symm

end GeneralHelpers

section FirstOrderInvariance

variable {L : Language.{u, v}} {A B : Type*} [L.Structure A] [L.Structure B]

/-- The order of a relational algebra is preserved by isomorphism (`main.tex:163`). -/
theorem order_eq_of_equiv (f : A ≃[L] B) : Nat.card A = Nat.card B :=
  Nat.card_congr f.toEquiv

/-- **Proposition 1** (`prop:solution:FOLformula`, `main.tex:203-209`): for any isomorphism
`f : A ≃[L] B` of `L`-structures and any first-order formula `φ` over `Fin m`, a tuple
`a : Fin m → A` satisfies `φ` in `A` if and only if `f ∘ a` satisfies `φ` in `B`. -/
theorem prop_solution_FOLformula {m : ℕ} (f : A ≃[L] B) (φ : L.Formula (Fin m))
    (a : Fin m → A) : φ.Realize a ↔ φ.Realize (f ∘ a) :=
  (StrongHomClass.realize_formula f φ).symm

/-- General variable-indexed version of Proposition 1 (`prop:solution:FOLformula`) for an
arbitrary free-variable type `α`. -/
theorem realize_formula_iff_of_equiv {α : Type*} (f : A ≃[L] B) (φ : L.Formula α)
    (a : α → A) : φ.Realize a ↔ φ.Realize (f ∘ a) :=
  (StrongHomClass.realize_formula f φ).symm

/-- Definable-set preservation under isomorphism (`main.tex:179-183`): the image of the set of
tuples in `A` satisfying a first-order formula `φ` under `f : A ≃[L] B` is precisely the set
of tuples in `B` satisfying `φ`. -/
theorem image_realizeSet_eq {α : Type*} (f : A ≃[L] B) (φ : L.Formula α) :
    (fun a : α → A ↦ f ∘ a) '' {a : α → A | φ.Realize a} = {b : α → B | φ.Realize b} := by
  ext b
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact (realize_formula_iff_of_equiv f φ a).mp ha
  · intro hb
    refine ⟨f.symm ∘ b, ?_, ?_⟩
    · have hcomp : f ∘ (f.symm ∘ b) = b := by
        funext i
        exact f.apply_symm_apply (b i)
      exact (realize_formula_iff_of_equiv f φ (f.symm ∘ b)).mpr (hcomp.symm ▸ hb)
    · funext i
      exact f.apply_symm_apply (b i)

/-- The first-order formula $\exists z,\, (x * z) * y = x * (z * y)$ for a binary operation `b`,
formalizing the Section 2 example (`main.tex:185-190`). -/
def assocPairFormula (b : L.Functions 2) : L.Formula (Fin 2) :=
  let vx : L.Term (Fin 2 ⊕ Fin 1) := Term.var (Sum.inl 0)
  let vy : L.Term (Fin 2 ⊕ Fin 1) := Term.var (Sum.inl 1)
  let vz : L.Term (Fin 2 ⊕ Fin 1) := Term.var (Sum.inr 0)
  BoundedFormula.ex
    ((b.apply₂ (b.apply₂ vx vz) vy).bdEqual (b.apply₂ vx (b.apply₂ vz vy)))

/-- Semantics of `assocPairFormula`: a pair `(x, y)` satisfies it iff there exists `z` such that
`(x * z) * y = x * (z * y)`. -/
theorem realize_assocPairFormula (b : L.Functions 2) (x y : A) :
    (assocPairFormula b).Realize ![x, y] ↔
      ∃ z : A,
        Structure.funMap b ![Structure.funMap b ![x, z], y] =
          Structure.funMap b ![x, Structure.funMap b ![z, y] ] := by
  simp only [assocPairFormula, Formula.Realize, BoundedFormula.realize_ex,
    BoundedFormula.realize_bdEqual, Term.realize_functions_apply₂, Term.realize_var]
  simp [Fin.snoc]

/-- The definable subset of pairs `S = {(x, y) ∈ A² | ∃ z ∈ A, (x * z) * y = x * (z * y)}`
from Section 2 (`main.tex:186-190`). -/
def assocPairSet (M : Type*) [L.Structure M] (b : L.Functions 2) : Set (M × M) :=
  {p | ∃ z : M,
    Structure.funMap b ![Structure.funMap b ![p.1, z], p.2] =
      Structure.funMap b ![p.1, Structure.funMap b ![z, p.2] ]}

/-- Preservation of the Section 2 example set `assocPairSet` under isomorphism
(`main.tex:185-190`). -/
theorem image_assocPairSet_eq (f : A ≃[L] B) (b : L.Functions 2) :
    Prod.map f f '' assocPairSet A b = assocPairSet B b := by
  ext ⟨x, y⟩
  constructor
  · rintro ⟨⟨a₁, a₂⟩, ha, hEq⟩
    cases hEq
    have hA : (assocPairFormula b).Realize ![a₁, a₂] :=
      (realize_assocPairFormula b a₁ a₂).mpr ha
    have hB : (assocPairFormula b).Realize (f ∘ ![a₁, a₂]) :=
      (prop_solution_FOLformula f (assocPairFormula b) ![a₁, a₂]).mp hA
    have hcomp : f ∘ ![a₁, a₂] = ![f a₁, f a₂] := by
      ext i
      fin_cases i <;> rfl
    rw [hcomp] at hB
    exact (realize_assocPairFormula b (f a₁) (f a₂)).mp hB
  · intro hB
    refine ⟨(f.symm x, f.symm y), ?_, by simp⟩
    have hB' : (assocPairFormula b).Realize ![x, y] :=
      (realize_assocPairFormula b x y).mpr hB
    have hcomp : f ∘ ![f.symm x, f.symm y] = ![x, y] := by
      ext i
      fin_cases i <;> simp
    have hA : (assocPairFormula b).Realize ![f.symm x, f.symm y] :=
      (prop_solution_FOLformula f (assocPairFormula b) ![f.symm x, f.symm y]).mpr
        (hcomp.symm ▸ hB')
    exact (realize_assocPairFormula b (f.symm x) (f.symm y)).mp hA

end FirstOrderInvariance

section IsomorphismNote

/-- Relational language with a single binary relation symbol `R`, used to test the one-way
relation-preservation condition in `main.tex:170-171`. -/
@[expose]
def singleBinaryRelLang : Language.{0, 0} where
  Functions _ := PEmpty
  Relations
    | 2 => Unit
    | _ => PEmpty

/-- Order-2 domain carrying the empty binary relation. -/
@[expose]
def EmptyRelTwo : Type := Fin 2

/-- Order-2 domain carrying the single-edge binary relation `{(0, 0)}`. -/
@[expose]
def DiagRelTwo : Type := Fin 2

/-- `singleBinaryRelLang`-structure on `EmptyRelTwo` with empty relation `R = ∅`. -/
instance instStructureEmptyRelTwo : singleBinaryRelLang.Structure EmptyRelTwo where
  funMap f := PEmpty.elim f
  RelMap {n} r _ :=
    match n, r with
    | 2, () => False

/-- `singleBinaryRelLang`-structure on `DiagRelTwo` with `R = {(0, 0)}`. -/
instance instStructureDiagRelTwo : singleBinaryRelLang.Structure DiagRelTwo where
  funMap f := PEmpty.elim f
  RelMap {n} r v :=
    match n, r with
    | 2, () => v 0 = (0 : Fin 2) ∧ v 1 = (0 : Fin 2)

/-- Formalization Note (`main.tex:170-171`): a bijective homomorphism (`FirstOrder.Language.Hom`
with `Function.Bijective`, matching the literal one-way relation implication in `main.tex:170`)
need not preserve first-order formula satisfaction (`prop:solution:FOLformula`) and need not have
a homomorphism inverse (invoked in the proof of Proposition 2 at `main.tex:265`). -/
theorem weakRelationalIso_not_preserve_FOL :
    ∃ (f : EmptyRelTwo →[singleBinaryRelLang] DiagRelTwo)
      (φ : singleBinaryRelLang.Formula (Fin 2)) (a : Fin 2 → EmptyRelTwo),
      Function.Bijective f ∧ ¬ (φ.Realize a ↔ φ.Realize (f ∘ a)) := by
  let f : EmptyRelTwo →[singleBinaryRelLang] DiagRelTwo :=
    { toFun := id
      map_fun' := fun g _ ↦ PEmpty.elim g
      map_rel' := by
        intro n r x hx
        cases n with
        | zero => exact PEmpty.elim r
        | succ n =>
          cases n with
          | zero => exact PEmpty.elim r
          | succ n =>
            cases n with
            | zero =>
              cases r
              exact False.elim hx
            | succ _ => exact PEmpty.elim r }
  let φ : singleBinaryRelLang.Formula (Fin 2) :=
    BoundedFormula.rel (L := singleBinaryRelLang) (l := 2) (() : singleBinaryRelLang.Relations 2)
      ![Term.var (Sum.inl 0), Term.var (Sum.inl 1)]
  refine ⟨f, φ, ![(0 : Fin 2), (0 : Fin 2)], Function.bijective_id, ?_⟩
  intro hiff
  have hB : φ.Realize (f ∘ ![(0 : Fin 2), (0 : Fin 2)]) := by
    change ((f ∘ ![(0 : Fin 2), (0 : Fin 2)]) 0 = (0 : Fin 2)) ∧
      ((f ∘ ![(0 : Fin 2), (0 : Fin 2)]) 1 = (0 : Fin 2))
    exact ⟨rfl, rfl⟩
  have hA : φ.Realize (![(0 : Fin 2), (0 : Fin 2)] : Fin 2 → EmptyRelTwo) := hiff.mpr hB
  exact hA

/-- Sharp repair for `main.tex:170-171`: a bijective `FirstOrder.Language.Hom` whose inverse is
also a homomorphism (`main.tex:265`) induces a canonical strong isomorphism `A ≃[L] B`, under
which Proposition 1 holds. -/
def equivOfBijectiveHomAndInv {L : Language.{u, v}} {A B : Type*}
    [L.Structure A] [L.Structure B]
    (f : A →[L] B) (g : B →[L] A)
    (hleft : Function.LeftInverse g f) (hright : Function.RightInverse g f) :
    A ≃[L] B where
  toFun := f
  invFun := g
  left_inv := hleft
  right_inv := hright
  map_fun' := f.map_fun'
  map_rel' := by
    intro n r x
    constructor
    · intro h
      have h' := g.map_rel' r (f ∘ x) h
      have hcomp : g ∘ f ∘ x = x := by
        funext i
        exact hleft (x i)
      simpa [hcomp] using h'
    · exact f.map_rel' r x

end IsomorphismNote

end Papers.arxiv_2201_10516
