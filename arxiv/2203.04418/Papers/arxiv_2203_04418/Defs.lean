module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroki Nishimura, Efe A. Ok, "A Class of
   Dissimilarity Semimetrics for Preference Relations", arXiv:2203.04418,
   https://arxiv.org/abs/2203.04418, DOI: https://doi.org/10.1287/moor.2022.0351. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Logic.Relation
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith

/-!
# Definitions for Top-Difference Dissimilarity Semimetrics

Order-theoretic primitives, acyclic preference space `AcyclicOrder X` ($\mathbb{A}(X)$),
preference subclasses ($\mathbb{P}(X)$, $\mathbb{P}_{\mathrm{total}}(X)$, $\mathbb{P}^*(X)$,
$\mathbb{L}(X)$), single-addition and single-deletion perturbations, one-step and $n$-step
perturbations, the $\mu$-top-difference semimetric $D^\mu$ and top-difference semimetric $D$,
and Axioms 1, 1', 2, 3, and 4 from Sections 2–3 of Nishimura and Ok (`arXiv:2203.04418`).

## Main declarations

- `AcyclicOrder`, `preordersSet`, `totalPreordersSet`, `partialOrdersSet`, `linearOrdersSet`
- `diagOrder`, `totalIndiffOrder`, `asymStrip`, `elemTestOrder`, `elemTestOrderPlus`
- `singleAdd`, `singleDel`, `OneStepPerturb`, `NStepPerturb`, `InBetween`
- `IsSemimetric`, `topDiffSemimetric`, `topDiffDist`, `topDiffPseudoMetricSpace`, `topDiffDiam`
- `notStrictlyAboveCount`, `Axiom1`, `Axiom1'`, `Axiom2`, `Axiom3`, `Axiom4`

## Source correspondence

- Section 2.1–2.3 (`main.tex:523-966`): order-theoretic terminology, perturbations, `InBetween`
- Section 3.1 (`main.tex:1171-1255`): $D^\mu$, $D$,
  and $D^\mu(\Delta_X, X \times X) = 0$
- Section 3.2 (`main.tex:1257-1504`): `Axiom 1`, `Axiom 1'`, `Axiom 2`, `Axiom 3`, `Axiom 4`

## Formalization Notes

- `None.` in the definitions and axioms formalized in this module.
-/

namespace Papers.arxiv_2203_04418

open MeasureTheory

public section

/-! ### Section 2.1: Order-Theoretic Terminology -/

/-- The asymmetric (strict) part `R^>` of a binary relation `R`. -/
def asymPart {X : Type*} (R : X → X → Prop) (x y : X) : Prop :=
  R x y ∧ ¬ R y x

/-- The symmetric part `R \ R^>` of a binary relation `R`. -/
def symPart {X : Type*} (R : X → X → Prop) (x y : X) : Prop :=
  R x y ∧ R y x

/-- The diagonal relation `Δ_X` on `X`. -/
def diagRel (X : Type*) : X → X → Prop := Eq

/-- The principal filter `x^{↓, R} = {a ∈ X : x R a}` of `x` with respect to `R`. -/
def principalFilter {X : Type*} (R : X → X → Prop) (x : X) : Set X :=
  {a | R x a}

/-- The principal ideal `x^{↑, R} = {a ∈ X : a R x}` of `x` with respect to `R`. -/
def principalIdeal {X : Type*} (R : X → X → Prop) (x : X) : Set X :=
  {a | R a x}

/-- Incomparability `(x, y) ∈ Inc(R)`: neither `x R y` nor `y R x`. -/
def Incomp {X : Type*} (R : X → X → Prop) (x y : X) : Prop :=
  ¬ R x y ∧ ¬ R y x

/-- Reflexivity of a binary relation: `Δ_X ⊆ R`. -/
def IsReflRel {X : Type*} (R : X → X → Prop) : Prop :=
  ∀ x, R x x

/-- Transitivity of a binary relation. -/
def IsTransRel {X : Type*} (R : X → X → Prop) : Prop :=
  ∀ ⦃x y z⦄, R x y → R y z → R x z

/-- Totality (completeness) of a binary relation: `Inc(R) = ∅`. -/
def IsTotalRel {X : Type*} (R : X → X → Prop) : Prop :=
  ∀ x y, R x y ∨ R y x

/-- Antisymmetry of a binary relation: `R \ R^> ⊆ Δ_X`. -/
def IsAntisymmRel {X : Type*} (R : X → X → Prop) : Prop :=
  ∀ x y, R x y → R y x → x = y

/-- Acyclicity of a binary relation: `R^>` has no directed cycles. -/
def IsAcyclic {X : Type*} (R : X → X → Prop) : Prop :=
  ∀ x, ¬ Relation.TransGen (asymPart R) x x

/-- Quasitransitivity of a binary relation: `R^>` is transitive. -/
def IsQuasitransitive {X : Type*} (R : X → X → Prop) : Prop :=
  IsTransRel (asymPart R)

/-- The transitive closure `tran(R)` of a binary relation `R`. -/
def tranClosure {X : Type*} (R : X → X → Prop) : X → X → Prop :=
  Relation.TransGen R

/-- The set `m(S, R)` of `R`-maximum elements of `S`. -/
def maxima {X : Type*} (S : Set X) (R : X → X → Prop) : Set X :=
  {x ∈ S | ∀ y ∈ S, R x y}

/-- The set `M(S, R)` of `R`-maximal elements of `S`. -/
def maximals {X : Type*} (S : Set X) (R : X → X → Prop) : Set X :=
  {x ∈ S | ∀ y ∈ S, ¬ asymPart R y x}

/-- Finite set `M(S, R)` of `R`-maximal elements of a `Finset X`. -/
noncomputable def maximalsFinset {X : Type*} (S : Finset X) (R : X → X → Prop) : Finset X :=
  @Finset.filter X (fun x => ∀ y ∈ S, ¬ asymPart R y x) (Classical.decPred _) S

@[simp]
theorem asymPart_iff {X : Type*} {R : X → X → Prop} {x y : X} :
    asymPart R x y ↔ R x y ∧ ¬ R y x := by rfl

@[simp]
theorem symPart_iff {X : Type*} {R : X → X → Prop} {x y : X} :
    symPart R x y ↔ R x y ∧ R y x := by rfl

@[simp]
theorem diagRel_iff {X : Type*} {x y : X} :
    diagRel X x y ↔ x = y := by rfl

@[simp]
theorem mem_principalFilter {X : Type*} {R : X → X → Prop} {x a : X} :
    a ∈ principalFilter R x ↔ R x a := by rfl

@[simp]
theorem mem_principalIdeal {X : Type*} {R : X → X → Prop} {x a : X} :
    a ∈ principalIdeal R x ↔ R a x := by rfl

@[simp]
theorem incomp_iff {X : Type*} {R : X → X → Prop} {x y : X} :
    Incomp R x y ↔ ¬ R x y ∧ ¬ R y x := by rfl

theorem isReflRel_def {X : Type*} {R : X → X → Prop} :
    IsReflRel R ↔ ∀ x, R x x := by rfl

theorem isTransRel_def {X : Type*} {R : X → X → Prop} :
    IsTransRel R ↔ ∀ ⦃x y z⦄, R x y → R y z → R x z := by rfl

theorem isTotalRel_def {X : Type*} {R : X → X → Prop} :
    IsTotalRel R ↔ ∀ x y, R x y ∨ R y x := by rfl

theorem isAntisymmRel_def {X : Type*} {R : X → X → Prop} :
    IsAntisymmRel R ↔ ∀ x y, R x y → R y x → x = y := by rfl

theorem isAcyclic_def {X : Type*} {R : X → X → Prop} :
    IsAcyclic R ↔ ∀ x, ¬ Relation.TransGen (asymPart R) x x := by rfl

theorem isQuasitransitive_def {X : Type*} {R : X → X → Prop} :
    IsQuasitransitive R ↔ IsTransRel (asymPart R) := by rfl

@[simp]
theorem tranClosure_iff {X : Type*} {R : X → X → Prop} {x y : X} :
    tranClosure R x y ↔ Relation.TransGen R x y := by rfl

@[simp]
theorem mem_maxima {X : Type*} {S : Set X} {R : X → X → Prop} {x : X} :
    x ∈ maxima S R ↔ x ∈ S ∧ ∀ y ∈ S, R x y := by rfl

@[simp]
theorem mem_maximals {X : Type*} {S : Set X} {R : X → X → Prop} {x : X} :
    x ∈ maximals S R ↔ x ∈ S ∧ ∀ y ∈ S, ¬ asymPart R y x := by rfl

@[simp]
theorem mem_maximalsFinset {X : Type*} {S : Finset X} {R : X → X → Prop} {x : X} :
    x ∈ maximalsFinset S R ↔ x ∈ S ∧ ∀ y ∈ S, ¬ asymPart R y x := by
  classical
  simp [maximalsFinset]

theorem asymPart_irrefl {X : Type*} {R : X → X → Prop} (x : X) :
    ¬ asymPart R x x := fun h => h.2 h.1

theorem asymPart_ne {X : Type*} {R : X → X → Prop} {x y : X} (h : asymPart R x y) :
    x ≠ y := fun hxy => asymPart_irrefl y (hxy ▸ h)

theorem asymPart_asymm {X : Type*} {R : X → X → Prop} {x y : X}
    (h : asymPart R x y) : ¬ asymPart R y x := fun h' => h.2 h'.1

theorem asymPart_asymPart {X : Type*} {R : X → X → Prop} :
    asymPart (asymPart R) = asymPart R := by
  funext x y
  exact propext ⟨fun h => h.1, fun h => ⟨h, asymPart_asymm h⟩⟩

theorem symPart_symm {X : Type*} {R : X → X → Prop} {x y : X}
    (h : symPart R x y) : symPart R y x := ⟨h.2, h.1⟩

theorem incomp_symm {X : Type*} {R : X → X → Prop} {x y : X}
    (h : Incomp R x y) : Incomp R y x := ⟨h.2, h.1⟩

theorem rel_iff_asym_or_sym {X : Type*} {R : X → X → Prop} {x y : X} :
    R x y ↔ asymPart R x y ∨ symPart R x y := by
  by_cases h : R y x <;> simp [asymPart, symPart, h]

/-- Every `R`-maximum element of `S` is `R`-maximal in `S`. -/
theorem maxima_subset_maximals {X : Type*} (S : Set X) (R : X → X → Prop) :
    maxima S R ⊆ maximals S R := by
  intro x hx
  exact ⟨hx.1, fun y hy hyx => hyx.2 (hx.2 y hy)⟩

/-- On a total relation, `R`-maximum elements and `R`-maximal elements of `S` coincide. -/
theorem maxima_eq_maximals_of_total {X : Type*} (S : Set X) {R : X → X → Prop}
    (htot : IsTotalRel R) : maxima S R = maximals S R := by
  apply Set.Subset.antisymm (maxima_subset_maximals S R)
  intro x hx
  refine ⟨hx.1, fun y hy => ?_⟩
  rcases htot x y with hxy | hyx
  · exact hxy
  · by_contra hnot
    exact hx.2 y hy ⟨hyx, hnot⟩

/-- The `R`-maximal elements of `S` depend only on the asymmetric part `asymPart R`. -/
theorem maximals_eq_maximals_asymPart {X : Type*} (S : Set X) (R : X → X → Prop) :
    maximals S R = maximals S (asymPart R) := by
  ext x
  simp only [mem_maximals, asymPart_asymPart]

/-- `maximalsFinset S R` is a subset of `S`. -/
theorem maximalsFinset_subset {X : Type*} (S : Finset X) (R : X → X → Prop) :
    maximalsFinset S R ⊆ S := fun _ hx => (mem_maximalsFinset.mp hx).1

/-- Coercion of `maximalsFinset S R` to `Set X` agrees with `maximals (S : Set X) R`. -/
theorem coe_maximalsFinset {X : Type*} (S : Finset X) (R : X → X → Prop) :
    (maximalsFinset S R : Set X) = maximals (S : Set X) R := by
  ext x
  simp

/-- Every transitive binary relation is quasitransitive. -/
theorem isQuasitransitive_of_trans {X : Type*} {R : X → X → Prop}
    (htr : IsTransRel R) : IsQuasitransitive R := by
  intro x y z hxy hyz
  exact ⟨htr hxy.1 hyz.1, fun hzx => hyz.2 (htr hzx hxy.1)⟩

/-- Every quasitransitive binary relation is acyclic. -/
theorem isAcyclic_of_quasitransitive {X : Type*} {R : X → X → Prop}
    (hqt : IsQuasitransitive R) : IsAcyclic R := by
  intro x hxx
  have : IsTrans X (asymPart R) := ⟨fun _ _ _ h1 h2 => hqt h1 h2⟩
  have h : asymPart R x x := Relation.transGen_eq_self (r := asymPart R) ▸ hxx
  exact asymPart_irrefl x h

/-- Every transitive binary relation is acyclic. -/
theorem isAcyclic_of_trans {X : Type*} {R : X → X → Prop}
    (htr : IsTransRel R) : IsAcyclic R :=
  isAcyclic_of_quasitransitive (isQuasitransitive_of_trans htr)

/-- Acyclicity passes down to subrelations of the asymmetric part. -/
theorem isAcyclic_of_subrel_asym {X : Type*} {R₁ R₂ : X → X → Prop}
    (hsub : ∀ x y, asymPart R₁ x y → asymPart R₂ x y) (h₂ : IsAcyclic R₂) :
    IsAcyclic R₁ := fun x hx => h₂ x (Relation.TransGen.mono hsub x x hx)

/-- The transitive closure `tranClosure R` is transitive. -/
theorem tranClosure_trans {X : Type*} (R : X → X → Prop) :
    IsTransRel (tranClosure R) := fun _ _ _ => Relation.TransGen.trans

/-- Every relation is contained in its transitive closure `tranClosure R`. -/
theorem rel_subset_tranClosure {X : Type*} {R : X → X → Prop} {x y : X}
    (h : R x y) : tranClosure R x y := Relation.TransGen.single h

/-- Transitive closure preserves reflexivity. -/
theorem tranClosure_refl_of_refl {X : Type*} {R : X → X → Prop}
    (hrefl : IsReflRel R) : IsReflRel (tranClosure R) :=
  fun x => Relation.TransGen.single (hrefl x)

/-- For a reflexive relation `R`, `tranClosure R` coincides with `Relation.ReflTransGen R`. -/
theorem tranClosure_eq_reflTransGen_of_refl {X : Type*} {R : X → X → Prop}
    (hrefl : IsReflRel R) {x y : X} :
    tranClosure R x y ↔ Relation.ReflTransGen R x y := by
  constructor
  · exact Relation.TransGen.to_reflTransGen
  · intro h
    induction h with
    | refl => exact tranClosure_refl_of_refl hrefl _
    | tail _ hstep ih => exact Relation.TransGen.tail ih hstep

/-- `tranClosure R` is contained in any transitive relation extending `R`. -/
theorem tranClosure_minimal {X : Type*} {R T : X → X → Prop}
    (hsub : ∀ x y, R x y → T x y) (htr : IsTransRel T) {x y : X}
    (h : tranClosure R x y) : T x y := by
  induction h with
  | single hxy => exact hsub _ _ hxy
  | tail _ hbc ih => exact htr ih (hsub _ _ hbc)

/-! ### Acyclic Orders `𝔸(X)` and Preference Subclasses -/

/-- An acyclic order (acyclic preference) on `X`: a reflexive, acyclic binary relation. -/
@[ext]
structure AcyclicOrder (X : Type*) where
  /-- Underlying reflexive binary relation `≿`. -/
  rel : X → X → Prop
  /-- Reflexivity (`Δ_X ⊆ ≿`). -/
  refl : IsReflRel rel
  /-- Acyclicity of the asymmetric part `≻`. -/
  acyclic : IsAcyclic rel

namespace AcyclicOrder

/-- The asymmetric (strict) part `≻` of an acyclic order. -/
def asym {X : Type*} (R : AcyclicOrder X) : X → X → Prop :=
  asymPart R.rel

/-- The symmetric (indifference) part `∼` of an acyclic order. -/
def sym {X : Type*} (R : AcyclicOrder X) : X → X → Prop :=
  symPart R.rel

/-- `R` is a preorder (reflexive and transitive). -/
def IsPreorder {X : Type*} (R : AcyclicOrder X) : Prop :=
  IsTransRel R.rel

/-- `R` is total (complete). -/
def IsTotal {X : Type*} (R : AcyclicOrder X) : Prop :=
  IsTotalRel R.rel

/-- `R` is antisymmetric. -/
def IsAntisymm {X : Type*} (R : AcyclicOrder X) : Prop :=
  IsAntisymmRel R.rel

/-- `R` is a total preorder (weak order). -/
def IsTotalPreorder {X : Type*} (R : AcyclicOrder X) : Prop :=
  R.IsPreorder ∧ R.IsTotal

/-- `R` is a partial order. -/
def IsPartialOrder {X : Type*} (R : AcyclicOrder X) : Prop :=
  R.IsPreorder ∧ R.IsAntisymm

/-- `R` is a linear order. -/
def IsLinearOrder {X : Type*} (R : AcyclicOrder X) : Prop :=
  R.IsPartialOrder ∧ R.IsTotal

@[simp]
theorem asym_iff {X : Type*} {R : AcyclicOrder X} {x y : X} :
    R.asym x y ↔ R.rel x y ∧ ¬ R.rel y x := by rfl

@[simp]
theorem sym_iff {X : Type*} {R : AcyclicOrder X} {x y : X} :
    R.sym x y ↔ R.rel x y ∧ R.rel y x := by rfl

theorem isPreorder_def {X : Type*} {R : AcyclicOrder X} :
    R.IsPreorder ↔ IsTransRel R.rel := by rfl

theorem isTotal_def {X : Type*} {R : AcyclicOrder X} :
    R.IsTotal ↔ IsTotalRel R.rel := by rfl

theorem isAntisymm_def {X : Type*} {R : AcyclicOrder X} :
    R.IsAntisymm ↔ IsAntisymmRel R.rel := by rfl

theorem isTotalPreorder_def {X : Type*} {R : AcyclicOrder X} :
    R.IsTotalPreorder ↔ R.IsPreorder ∧ R.IsTotal := by rfl

theorem isPartialOrder_def {X : Type*} {R : AcyclicOrder X} :
    R.IsPartialOrder ↔ R.IsPreorder ∧ R.IsAntisymm := by rfl

theorem isLinearOrder_def {X : Type*} {R : AcyclicOrder X} :
    R.IsLinearOrder ↔ R.IsPartialOrder ∧ R.IsTotal := by rfl

theorem asym_eq_asymPart {X : Type*} (R : AcyclicOrder X) :
    R.asym = asymPart R.rel := by rfl

theorem sym_eq_symPart {X : Type*} (R : AcyclicOrder X) :
    R.sym = symPart R.rel := by rfl

theorem asym_irrefl {X : Type*} (R : AcyclicOrder X) (x : X) :
    ¬ R.asym x x := asymPart_irrefl x

theorem asym_ne {X : Type*} {R : AcyclicOrder X} {x y : X} (h : R.asym x y) :
    x ≠ y := asymPart_ne h

theorem asym_asymm {X : Type*} {R : AcyclicOrder X} {x y : X} (h : R.asym x y) :
    ¬ R.asym y x := asymPart_asymm h

theorem sym_refl {X : Type*} (R : AcyclicOrder X) (x : X) :
    R.sym x x := ⟨R.refl x, R.refl x⟩

theorem eq_of_asym_eq_of_sym_eq {X : Type*} {R₁ R₂ : AcyclicOrder X}
    (hasym : R₁.asym = R₂.asym) (hsym : R₁.sym = R₂.sym) : R₁ = R₂ := by
  ext x y
  rw [rel_iff_asym_or_sym (R := R₁.rel), rel_iff_asym_or_sym (R := R₂.rel),
      ← asym_eq_asymPart R₁, ← sym_eq_symPart R₁,
      ← asym_eq_asymPart R₂, ← sym_eq_symPart R₂, hasym, hsym]

theorem asym_eq_of_antisymm_iff {X : Type*} {R : AcyclicOrder X} (hanti : R.IsAntisymm)
    {x y : X} : R.asym x y ↔ R.rel x y ∧ x ≠ y := by
  constructor
  · intro h
    exact ⟨h.1, asym_ne h⟩
  · rintro ⟨hxy, hne⟩
    exact ⟨hxy, fun hyx => hne (hanti x y hxy hyx)⟩

theorem eq_of_antisymm_of_asym_eq {X : Type*} {R₁ R₂ : AcyclicOrder X}
    (h₁ : R₁.IsAntisymm) (h₂ : R₂.IsAntisymm) (hasym : R₁.asym = R₂.asym) : R₁ = R₂ := by
  apply eq_of_asym_eq_of_sym_eq hasym
  funext x y
  exact propext ⟨fun h => by rw [h₁ x y h.1 h.2]; exact R₂.sym_refl y,
                 fun h => by rw [h₂ x y h.1 h.2]; exact R₁.sym_refl y⟩

end AcyclicOrder

/-- The set `ℙ(X)` of all preorders on `X`. -/
def preordersSet (X : Type*) : Set (AcyclicOrder X) :=
  {R | R.IsPreorder}

/-- The set `ℙ_total(X)` of all total preorders on `X`. -/
def totalPreordersSet (X : Type*) : Set (AcyclicOrder X) :=
  {R | R.IsTotalPreorder}

/-- The set `ℙ*(X)` of all partial orders on `X`. -/
def partialOrdersSet (X : Type*) : Set (AcyclicOrder X) :=
  {R | R.IsPartialOrder}

/-- The set `𝕃(X)` of all linear orders on `X`. -/
def linearOrdersSet (X : Type*) : Set (AcyclicOrder X) :=
  {R | R.IsLinearOrder}

@[simp]
theorem mem_preordersSet {X : Type*} {R : AcyclicOrder X} :
    R ∈ preordersSet X ↔ R.IsPreorder := by rfl

@[simp]
theorem mem_totalPreordersSet {X : Type*} {R : AcyclicOrder X} :
    R ∈ totalPreordersSet X ↔ R.IsTotalPreorder := by rfl

@[simp]
theorem mem_partialOrdersSet {X : Type*} {R : AcyclicOrder X} :
    R ∈ partialOrdersSet X ↔ R.IsPartialOrder := by rfl

@[simp]
theorem mem_linearOrdersSet {X : Type*} {R : AcyclicOrder X} :
    R ∈ linearOrdersSet X ↔ R.IsLinearOrder := by rfl

/-- Every linear order is a partial order. -/
theorem linearOrdersSet_subset_partialOrdersSet (X : Type*) :
    linearOrdersSet X ⊆ partialOrdersSet X := fun _ h => h.1

/-- Every partial order is a preorder. -/
theorem partialOrdersSet_subset_preordersSet (X : Type*) :
    partialOrdersSet X ⊆ preordersSet X := fun _ h => h.1

/-- Every linear order is a total preorder. -/
theorem linearOrdersSet_subset_totalPreordersSet (X : Type*) :
    linearOrdersSet X ⊆ totalPreordersSet X := fun _ h => ⟨h.1.1, h.2⟩

/-- Every total preorder is a preorder. -/
theorem totalPreordersSet_subset_preordersSet (X : Type*) :
    totalPreordersSet X ⊆ preordersSet X := fun _ h => h.1

/-! ### Standard Special Acyclic Orders -/

/-- The diagonal acyclic order `Δ_X` (complete incomparability). -/
def diagOrder (X : Type*) : AcyclicOrder X where
  rel := Eq
  refl := fun _ => rfl
  acyclic := isAcyclic_of_trans fun _ _ _ => Eq.trans

@[simp]
theorem diagOrder_rel {X : Type*} {x y : X} : (diagOrder X).rel x y ↔ x = y := by rfl

theorem diagOrder_asym {X : Type*} {x y : X} : ¬ (diagOrder X).asym x y := by
  rintro ⟨rfl, h⟩
  exact h rfl

/-- The diagonal order `diagOrder X` is a partial order. -/
theorem diagOrder_isPartialOrder (X : Type*) : (diagOrder X).IsPartialOrder :=
  ⟨fun _ _ _ => Eq.trans, fun _ _ h _ => h⟩

/-- The complete indifference preorder `X × X`. -/
def totalIndiffOrder (X : Type*) : AcyclicOrder X where
  rel := fun _ _ => True
  refl := fun _ => trivial
  acyclic := isAcyclic_of_trans fun _ _ _ _ _ => trivial

@[simp]
theorem totalIndiffOrder_rel {X : Type*} {x y : X} : (totalIndiffOrder X).rel x y := trivial

theorem totalIndiffOrder_asym {X : Type*} {x y : X} : ¬ (totalIndiffOrder X).asym x y :=
  fun h => h.2 trivial

/-- The complete indifference order `totalIndiffOrder X` is a total preorder. -/
theorem totalIndiffOrder_isTotalPreorder (X : Type*) : (totalIndiffOrder X).IsTotalPreorder :=
  ⟨fun _ _ _ _ _ => trivial, fun _ _ => Or.inl trivial⟩

/-- The antisymmetric strip `R* = R^> ⊔ Δ_X` of an acyclic order `R`. -/
def asymStrip {X : Type*} (R : AcyclicOrder X) : AcyclicOrder X where
  rel x y := R.asym x y ∨ x = y
  refl _ := Or.inr rfl
  acyclic := by
    apply isAcyclic_of_subrel_asym _ R.acyclic
    intro x y h
    rcases h.1 with hxy | rfl
    · exact hxy
    · exact False.elim (h.2 (Or.inr rfl))

@[simp]
theorem asymStrip_rel {X : Type*} {R : AcyclicOrder X} {x y : X} :
    (asymStrip R).rel x y ↔ R.asym x y ∨ x = y := by rfl

theorem asymStrip_asym {X : Type*} {R : AcyclicOrder X} {x y : X} :
    (asymStrip R).asym x y ↔ R.asym x y := by
  constructor
  · rintro ⟨hxy | rfl, hnot⟩
    · exact hxy
    · exact False.elim (hnot (Or.inr rfl))
  · intro h
    refine ⟨Or.inl h, ?_⟩
    rintro (hyx | rfl)
    · exact R.asym_asymm h hyx
    · exact R.asym_irrefl _ h

/-- The antisymmetric strip `asymStrip R` is antisymmetric. -/
theorem asymStrip_isAntisymm {X : Type*} (R : AcyclicOrder X) : (asymStrip R).IsAntisymm := by
  intro x y hxy hyx
  rcases hxy with hxy | rfl
  · rcases hyx with hyx | rfl
    · exact False.elim (R.asym_asymm hxy hyx)
    · rfl
  · rfl

theorem asymStrip_sym {X : Type*} (R : AcyclicOrder X) {x y : X} :
    (asymStrip R).sym x y ↔ x = y := by
  constructor
  · intro h
    exact asymStrip_isAntisymm R x y h.1 h.2
  · rintro rfl
    exact (asymStrip R).sym_refl x

/-- The partial order `≿_{ab}` with asymmetric part `(X \ {a, b}) × {a, b}`. -/
def elemTestOrder {X : Type*} (a b : X) : AcyclicOrder X where
  rel x y := x = y ∨ ((x ≠ a ∧ x ≠ b) ∧ (y = a ∨ y = b))
  refl _ := Or.inl rfl
  acyclic := by
    apply isAcyclic_of_trans
    intro x y z hxy hyz
    rcases hxy with rfl | ⟨⟨hxa, hxb⟩, hya | hyb⟩
    · exact hyz
    · rcases hyz with rfl | ⟨⟨hya', _⟩, _⟩
      · exact Or.inr ⟨⟨hxa, hxb⟩, Or.inl hya⟩
      · exact False.elim (hya' hya)
    · rcases hyz with rfl | ⟨⟨_, hyb'⟩, _⟩
      · exact Or.inr ⟨⟨hxa, hxb⟩, Or.inr hyb⟩
      · exact False.elim (hyb' hyb)

/-- The partial order `≿_{ab}^+` with asymmetric part `((X \ {a, b}) × {a, b}) ⊔ {(a, b)}`. -/
def elemTestOrderPlus {X : Type*} (a b : X) (hab : a ≠ b) : AcyclicOrder X where
  rel x y := x = y ∨ ((x ≠ a ∧ x ≠ b) ∧ (y = a ∨ y = b)) ∨ (x = a ∧ y = b)
  refl _ := Or.inl rfl
  acyclic := by
    apply isAcyclic_of_trans
    intro x y z hxy hyz
    rcases hxy with rfl | ⟨⟨hxa, hxb⟩, hya | hyb⟩ | ⟨rfl, rfl⟩
    · exact hyz
    · rcases hyz with rfl | ⟨⟨hya', _⟩, _⟩ | ⟨_, rfl⟩
      · exact Or.inr (Or.inl ⟨⟨hxa, hxb⟩, Or.inl hya⟩)
      · exact False.elim (hya' hya)
      · exact Or.inr (Or.inl ⟨⟨hxa, hxb⟩, Or.inr rfl⟩)
    · rcases hyz with rfl | ⟨⟨_, hyb'⟩, _⟩ | ⟨hyb', _⟩
      · exact Or.inr (Or.inl ⟨⟨hxa, hxb⟩, Or.inr hyb⟩)
      · exact False.elim (hyb' hyb)
      · exact False.elim (hab (hyb'.symm.trans hyb))
    · rcases hyz with rfl | ⟨⟨_, hbb⟩, _⟩ | ⟨hba, _⟩
      · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
      · exact False.elim (hbb rfl)
      · exact False.elim (hab hba.symm)

@[simp]
theorem elemTestOrder_rel {X : Type*} {a b x y : X} :
    (elemTestOrder a b).rel x y ↔ x = y ∨ ((x ≠ a ∧ x ≠ b) ∧ (y = a ∨ y = b)) := by rfl

@[simp]
theorem elemTestOrderPlus_rel {X : Type*} {a b x y : X} {hab : a ≠ b} :
    (elemTestOrderPlus a b hab).rel x y ↔
      x = y ∨ ((x ≠ a ∧ x ≠ b) ∧ (y = a ∨ y = b)) ∨ (x = a ∧ y = b) := by rfl

theorem elemTestOrder_asym {X : Type*} {a b x y : X} :
    (elemTestOrder a b).asym x y ↔ (x ≠ a ∧ x ≠ b) ∧ (y = a ∨ y = b) := by
  constructor
  · rintro ⟨rfl | h, hnot⟩
    · exact False.elim (hnot (Or.inl rfl))
    · exact h
  · intro h
    refine ⟨Or.inr h, ?_⟩
    rintro (rfl | ⟨⟨hya, hyb⟩, _⟩)
    · rcases h.2 with rfl | rfl
      · exact h.1.1 rfl
      · exact h.1.2 rfl
    · rcases h.2 with rfl | rfl
      · exact hya rfl
      · exact hyb rfl

theorem elemTestOrderPlus_asym {X : Type*} {a b x y : X} {hab : a ≠ b} :
    (elemTestOrderPlus a b hab).asym x y ↔
      ((x ≠ a ∧ x ≠ b) ∧ (y = a ∨ y = b)) ∨ (x = a ∧ y = b) := by
  constructor
  · rintro ⟨rfl | h, hnot⟩
    · exact False.elim (hnot (Or.inl rfl))
    · exact h
  · intro h
    refine ⟨Or.inr h, ?_⟩
    rintro (rfl | ⟨⟨hya, hyb⟩, _⟩ | ⟨hy1, hy2⟩)
    · rcases h with ⟨⟨hxa, hxb⟩, rfl | rfl⟩ | ⟨rfl, hba⟩
      · exact hxa rfl
      · exact hxb rfl
      · exact hab hba
    · rcases h with ⟨_, rfl | rfl⟩ | ⟨rfl, rfl⟩
      · exact hya rfl
      · exact hyb rfl
      · exact hyb rfl
    · rcases h with ⟨⟨_, hxb⟩, rfl | rfl⟩ | ⟨rfl, rfl⟩
      · exact hxb hy2
      · exact hab hy1.symm
      · exact hab hy1.symm

/-- The elementary test order `elemTestOrder a b` is a partial order on `X`. -/
theorem elemTestOrder_isPartialOrder {X : Type*} (a b : X) :
    (elemTestOrder a b).IsPartialOrder := by
  refine ⟨?_, ?_⟩
  · intro x y z hxy hyz
    rcases hxy with rfl | ⟨⟨hxa, hxb⟩, hya | hyb⟩
    · exact hyz
    · rcases hyz with rfl | ⟨⟨hya', _⟩, _⟩
      · exact Or.inr ⟨⟨hxa, hxb⟩, Or.inl hya⟩
      · exact False.elim (hya' hya)
    · rcases hyz with rfl | ⟨⟨_, hyb'⟩, _⟩
      · exact Or.inr ⟨⟨hxa, hxb⟩, Or.inr hyb⟩
      · exact False.elim (hyb' hyb)
  · intro x y hxy hyx
    rcases hxy with rfl | ⟨⟨_, _⟩, hya | hyb⟩
    · rfl
    · rcases hyx with rfl | ⟨⟨hya', _⟩, _⟩
      · rfl
      · exact False.elim (hya' hya)
    · rcases hyx with rfl | ⟨⟨_, hyb'⟩, _⟩
      · rfl
      · exact False.elim (hyb' hyb)

/-- When `a ≠ b`, `elemTestOrderPlus a b hab` is a partial order on `X`. -/
theorem elemTestOrderPlus_isPartialOrder {X : Type*} (a b : X) (hab : a ≠ b) :
    (elemTestOrderPlus a b hab).IsPartialOrder := by
  refine ⟨?_, ?_⟩
  · intro x y z hxy hyz
    rcases hxy with rfl | ⟨⟨hxa, hxb⟩, hya | hyb⟩ | ⟨rfl, rfl⟩
    · exact hyz
    · rcases hyz with rfl | ⟨⟨hya', _⟩, _⟩ | ⟨_, rfl⟩
      · exact Or.inr (Or.inl ⟨⟨hxa, hxb⟩, Or.inl hya⟩)
      · exact False.elim (hya' hya)
      · exact Or.inr (Or.inl ⟨⟨hxa, hxb⟩, Or.inr rfl⟩)
    · rcases hyz with rfl | ⟨⟨_, hyb'⟩, _⟩ | ⟨hyb', _⟩
      · exact Or.inr (Or.inl ⟨⟨hxa, hxb⟩, Or.inr hyb⟩)
      · exact False.elim (hyb' hyb)
      · exact False.elim (hab (hyb'.symm.trans hyb))
    · rcases hyz with rfl | ⟨⟨_, hbb⟩, _⟩ | ⟨hba, _⟩
      · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
      · exact False.elim (hbb rfl)
      · exact False.elim (hab hba.symm)
  · intro x y hxy hyx
    rcases hxy with rfl | ⟨⟨_, hxb⟩, hya | hyb⟩ | ⟨rfl, rfl⟩
    · rfl
    · rcases hyx with rfl | ⟨⟨hya', _⟩, _⟩ | ⟨_, hxb'⟩
      · rfl
      · exact False.elim (hya' hya)
      · exact False.elim (hxb hxb')
    · rcases hyx with rfl | ⟨⟨_, hyb'⟩, _⟩ | ⟨hyb', _⟩
      · rfl
      · exact False.elim (hyb' hyb)
      · exact False.elim (hab (hyb'.symm.trans hyb))
    · rcases hyx with hba | ⟨⟨_, hbb⟩, _⟩ | ⟨hba, _⟩
      · exact hba.symm
      · exact False.elim (hbb rfl)
      · exact False.elim (hab hba.symm)

/-! ### Section 2.3: Perturbations of Acyclic Preferences -/

/-- Underlying relation of a single addition `R ⊕ (a, b)`. -/
def rawSingleAdd {X : Type*} (R : X → X → Prop) (a b : X) (x y : X) : Prop :=
  Incomp (asymPart R) a b ∧
    ((Incomp R a b ∧ (R x y ∨ (x = a ∧ y = b))) ∨
      (¬ Incomp R a b ∧ R x y ∧ ¬ (x = b ∧ y = a)))

theorem rawSingleAdd_iff {X : Type*} {R : X → X → Prop} {a b x y : X} :
    rawSingleAdd R a b x y ↔
      Incomp (asymPart R) a b ∧
        ((Incomp R a b ∧ (R x y ∨ (x = a ∧ y = b))) ∨
          (¬ Incomp R a b ∧ R x y ∧ ¬ (x = b ∧ y = a))) :=
  Iff.rfl

theorem rawSingleAdd_refl {X : Type*} {R : X → X → Prop} (hrefl : IsReflRel R)
    {a b : X} (hab : a ≠ b) (hinc : Incomp (asymPart R) a b) :
    IsReflRel (rawSingleAdd R a b) := by
  intro x
  refine ⟨hinc, ?_⟩
  by_cases h : Incomp R a b
  · exact Or.inl ⟨h, Or.inl (hrefl x)⟩
  · refine Or.inr ⟨h, hrefl x, ?_⟩
    rintro ⟨rfl, hba⟩
    exact hab hba.symm

/-- Single addition `≿ ⊕ (a, b)` of an acyclic order (requires acyclicity of the result). -/
def singleAdd {X : Type*} (R : AcyclicOrder X) (a b : X) (hab : a ≠ b)
    (hinc : Incomp R.asym a b) (hacyc : IsAcyclic (rawSingleAdd R.rel a b)) :
    AcyclicOrder X where
  rel := rawSingleAdd R.rel a b
  refl := rawSingleAdd_refl R.refl hab hinc
  acyclic := hacyc

/-- Underlying relation of a single deletion `R ⊖ (a, b)`: `R \ {(a, b)}`. -/
def rawSingleDel {X : Type*} (R : X → X → Prop) (a b : X) (x y : X) : Prop :=
  R x y ∧ ¬ (x = a ∧ y = b)

/-- Single deletion `≿ ⊖ (a, b)` of an acyclic order when `a ≻ b` (always acyclic). -/
def singleDel {X : Type*} (R : AcyclicOrder X) (a b : X) (hab : R.asym a b) :
    AcyclicOrder X where
  rel := rawSingleDel R.rel a b
  refl x := ⟨R.refl x, fun ⟨h1, h2⟩ => R.asym_ne hab (h1.symm.trans h2)⟩
  acyclic := by
    apply isAcyclic_of_subrel_asym _ R.acyclic
    intro x y h
    refine ⟨h.1.1, fun hyx => h.2 ⟨hyx, ?_⟩⟩
    rintro ⟨rfl, rfl⟩
    exact hab.2 h.1.1

/-- When `a` and `b` are `R`-incomparable, `(R ⊕ (a, b)).rel` adds `(a, b)` to `R.rel`. -/
theorem singleAdd_rel_of_incomp {X : Type*} {R : AcyclicOrder X} {a b : X}
    (hab : a ≠ b) (hinc : Incomp R.asym a b) (hacyc : IsAcyclic (rawSingleAdd R.rel a b))
    (hrel : Incomp R.rel a b) {x y : X} :
    (singleAdd R a b hab hinc hacyc).rel x y ↔ R.rel x y ∨ (x = a ∧ y = b) := by
  have hinc' : Incomp (asymPart R.rel) a b := hinc
  simp only [singleAdd, rawSingleAdd, hinc', hrel, true_and, not_true_eq_false, false_and,
    or_false]

/-- When `b ∼ a`, `(R ⊕ (a, b)).rel` removes `(b, a)` from `R.rel`. -/
theorem singleAdd_rel_of_sym {X : Type*} {R : AcyclicOrder X} {a b : X}
    (hab : a ≠ b) (hinc : Incomp R.asym a b) (hacyc : IsAcyclic (rawSingleAdd R.rel a b))
    (hsym : R.sym b a) {x y : X} :
    (singleAdd R a b hab hinc hacyc).rel x y ↔ R.rel x y ∧ ¬ (x = b ∧ y = a) := by
  have hinc' : Incomp (asymPart R.rel) a b := hinc
  have hnot : ¬ Incomp R.rel a b := fun h => h.2 hsym.1
  simp only [singleAdd, rawSingleAdd, hinc', hnot, false_and, not_false_eq_true, true_and,
    false_or]

theorem singleAdd_asym_iff {X : Type*} {R : AcyclicOrder X} {a b : X}
    (hab : a ≠ b) (hinc : Incomp R.asym a b) (hacyc : IsAcyclic (rawSingleAdd R.rel a b))
    {x y : X} :
    (singleAdd R a b hab hinc hacyc).asym x y ↔ R.asym x y ∨ (x = a ∧ y = b) := by
  by_cases hrel : Incomp R.rel a b
  · rw [AcyclicOrder.asym_iff, singleAdd_rel_of_incomp hab hinc hacyc hrel,
        singleAdd_rel_of_incomp hab hinc hacyc hrel]
    constructor
    · rintro ⟨hxy | ⟨rfl, rfl⟩, hnot⟩
      · exact Or.inl ⟨hxy, fun hyx => hnot (Or.inl hyx)⟩
      · exact Or.inr ⟨rfl, rfl⟩
    · rintro (⟨hxy, hyx⟩ | ⟨rfl, rfl⟩)
      · refine ⟨Or.inl hxy, ?_⟩
        rintro (h | ⟨rfl, rfl⟩)
        · exact hyx h
        · exact hrel.2 hxy
      · refine ⟨Or.inr ⟨rfl, rfl⟩, ?_⟩
        rintro (h | ⟨hba, _⟩)
        · exact hrel.2 h
        · exact hab hba.symm
  · have hsym : R.sym b a := by
      rw [incomp_iff, not_and_or, not_not, not_not] at hrel
      rcases hrel with h1 | h2
      · by_cases hba : R.rel b a
        · exact ⟨hba, h1⟩
        · exact False.elim (hinc.1 ⟨h1, hba⟩)
      · by_cases hab' : R.rel a b
        · exact ⟨h2, hab'⟩
        · exact False.elim (hinc.2 ⟨h2, hab'⟩)
    rw [AcyclicOrder.asym_iff, singleAdd_rel_of_sym hab hinc hacyc hsym,
        singleAdd_rel_of_sym hab hinc hacyc hsym]
    constructor
    · rintro ⟨⟨hxy, _⟩, hnot⟩
      by_cases hba : y = b ∧ x = a
      · exact Or.inr ⟨hba.2, hba.1⟩
      · exact Or.inl ⟨hxy, fun hyx => hnot ⟨hyx, hba⟩⟩
    · rintro (⟨hxy, hyx⟩ | ⟨rfl, rfl⟩)
      · refine ⟨⟨hxy, ?_⟩, fun h => hyx h.1⟩
        rintro ⟨rfl, rfl⟩
        exact hyx hsym.2
      · exact ⟨⟨hsym.2, fun ⟨h1, _⟩ => hab h1⟩, fun h => h.2 ⟨rfl, rfl⟩⟩

@[simp]
theorem singleDel_rel {X : Type*} {R : AcyclicOrder X} {a b : X} (hab : R.asym a b)
    {x y : X} : (singleDel R a b hab).rel x y ↔ R.rel x y ∧ ¬ (x = a ∧ y = b) := by rfl

theorem singleDel_asym_iff {X : Type*} {R : AcyclicOrder X} {a b : X} (hab : R.asym a b)
    {x y : X} : (singleDel R a b hab).asym x y ↔ R.asym x y ∧ ¬ (x = a ∧ y = b) := by
  rw [AcyclicOrder.asym_iff, singleDel_rel, singleDel_rel]
  constructor
  · rintro ⟨⟨hxy, hne⟩, hnot⟩
    refine ⟨⟨hxy, fun hyx => hnot ⟨hyx, ?_⟩⟩, hne⟩
    rintro ⟨rfl, rfl⟩
    exact hab.2 hxy
  · rintro ⟨⟨hxy, hyx⟩, hne⟩
    exact ⟨⟨hxy, hne⟩, fun h => hyx h.1⟩

/-- Single deletion of a strict comparison preserves the symmetric part `R.sym`. -/
theorem singleDel_sym_eq {X : Type*} {R : AcyclicOrder X} {a b : X} (hab : R.asym a b) :
    (singleDel R a b hab).sym = R.sym := by
  funext x y
  refine propext ⟨fun h => ⟨h.1.1, h.2.1⟩, fun h => ?_⟩
  refine ⟨⟨h.1, ?_⟩, ⟨h.2, ?_⟩⟩
  · rintro ⟨rfl, rfl⟩
    exact hab.2 h.2
  · rintro ⟨rfl, rfl⟩
    exact hab.2 h.1

/-- Single addition at an `R`-incomparable pair preserves the symmetric part `R.sym`. -/
theorem singleAdd_sym_eq_of_incomp {X : Type*} {R : AcyclicOrder X} {a b : X}
    (hab : a ≠ b) (hinc : Incomp R.asym a b) (hacyc : IsAcyclic (rawSingleAdd R.rel a b))
    (hrel : Incomp R.rel a b) :
    (singleAdd R a b hab hinc hacyc).sym = R.sym := by
  funext x y
  rw [AcyclicOrder.sym_iff, singleAdd_rel_of_incomp hab hinc hacyc hrel,
      singleAdd_rel_of_incomp hab hinc hacyc hrel]
  refine propext ⟨?_, fun h => ⟨Or.inl h.1, Or.inl h.2⟩⟩
  rintro ⟨hxy | ⟨rfl, rfl⟩, hyx | ⟨h1, h2⟩⟩
  · exact ⟨hxy, hyx⟩
  · exact False.elim (hrel.2 (h1 ▸ h2 ▸ hxy))
  · exact False.elim (hrel.2 hyx)
  · exact False.elim (hab h1.symm)

/-- Inverse identity `(≿ ⊕ (a, b)) ⊖ (a, b) = ≿` when `(a, b) ∈ Inc(≿)`. -/
theorem singleDel_singleAdd_of_incomp {X : Type*} {R : AcyclicOrder X} {a b : X}
    (hab : a ≠ b) (hinc : Incomp R.asym a b) (hacyc : IsAcyclic (rawSingleAdd R.rel a b))
    (hrel : Incomp R.rel a b) :
    singleDel (singleAdd R a b hab hinc hacyc) a b
      ((singleAdd_asym_iff hab hinc hacyc).mpr (Or.inr ⟨rfl, rfl⟩)) = R := by
  ext x y
  rw [singleDel_rel, singleAdd_rel_of_incomp hab hinc hacyc hrel]
  constructor
  · rintro ⟨hxy | h, hne⟩
    · exact hxy
    · exact False.elim (hne h)
  · intro hxy
    refine ⟨Or.inl hxy, ?_⟩
    rintro ⟨rfl, rfl⟩
    exact hrel.1 hxy

/-- Inverse identity `(≿ ⊖ (a, b)) ⊕ (a, b) = ≿` when `a ≻ b`. -/
theorem singleAdd_singleDel {X : Type*} {R : AcyclicOrder X} {a b : X} (hab : R.asym a b) :
    ∃ (hne : a ≠ b) (hinc : Incomp (singleDel R a b hab).asym a b)
      (hacyc : IsAcyclic (rawSingleAdd (singleDel R a b hab).rel a b)),
      singleAdd (singleDel R a b hab) a b hne hinc hacyc = R := by
  have hne : a ≠ b := R.asym_ne hab
  have hrel : Incomp (singleDel R a b hab).rel a b :=
    ⟨fun h => h.2 ⟨rfl, rfl⟩, fun h => hab.2 h.1⟩
  have hinc : Incomp (singleDel R a b hab).asym a b :=
    ⟨fun h => hrel.1 h.1, fun h => hrel.2 h.1⟩
  have hinc' : Incomp (asymPart (singleDel R a b hab).rel) a b := hinc
  have hraw : rawSingleAdd (singleDel R a b hab).rel a b = R.rel := by
    funext x y
    simp only [rawSingleAdd, hinc', hrel, true_and, not_true_eq_false, false_and, or_false,
      singleDel_rel]
    refine propext ⟨?_, ?_⟩
    · rintro (⟨hxy, _⟩ | ⟨rfl, rfl⟩)
      · exact hxy
      · exact hab.1
    · intro hxy
      by_cases h : x = a ∧ y = b
      · exact Or.inr h
      · exact Or.inl ⟨hxy, h⟩
  have hacyc : IsAcyclic (rawSingleAdd (singleDel R a b hab).rel a b) := by
    rw [hraw]; exact R.acyclic
  refine ⟨hne, hinc, hacyc, ?_⟩
  ext x y
  exact (congrFun (congrFun hraw x) y).to_iff

/-- Perturbation identity `(≿ ⊕ (a, b)) ⊖ (a, b) = ≿ \ {(a, b), (b, a)}` when `a ∼ b`. -/
theorem singleDel_singleAdd_of_sym {X : Type*} {R : AcyclicOrder X} {a b : X}
    (hab : a ≠ b) (hinc : Incomp R.asym a b) (hacyc : IsAcyclic (rawSingleAdd R.rel a b))
    (hsym : R.sym a b) {x y : X} :
    (singleDel (singleAdd R a b hab hinc hacyc) a b
      ((singleAdd_asym_iff hab hinc hacyc).mpr (Or.inr ⟨rfl, rfl⟩))).rel x y ↔
      R.rel x y ∧ ¬ (x = a ∧ y = b) ∧ ¬ (x = b ∧ y = a) := by
  rw [singleDel_rel, singleAdd_rel_of_sym hab hinc hacyc (symPart_symm hsym)]
  tauto

/-- One-step perturbation `≿ → ≿₀ ↠ ⊵` moving `≿` toward `⊵`. -/
inductive OneStepPerturb {X : Type*} (R R₀ T : AcyclicOrder X) : Prop
  | del (a b : X) (hab : R.asym a b) (hnot : ¬ T.asym a b)
      (hproper : ∀ x, T.asym x b → R.asym x b)
      (hR₀ : R₀ = singleDel R a b hab) : OneStepPerturb R R₀ T
  | add (a b : X) (hab : a ≠ b) (hinc : Incomp R.asym a b) (hT : T.asym a b)
      (hacyc : IsAcyclic (rawSingleAdd R.rel a b))
      (hR₀ : R₀ = singleAdd R a b hab hinc hacyc) : OneStepPerturb R R₀ T

/-- `n`-step perturbation of `R` toward `T` (defined for `n ≥ 1`). -/
inductive NStepPerturb {X : Type*} : ℕ → AcyclicOrder X → AcyclicOrder X → AcyclicOrder X → Prop
  | one {R R₀ T : AcyclicOrder X} (h : OneStepPerturb R R₀ T) :
      NStepPerturb 1 R R₀ T
  | step {n : ℕ} {R R₀ R' T : AcyclicOrder X}
      (h1 : OneStepPerturb R R₀ T) (hn : NStepPerturb n R₀ R' T) :
      NStepPerturb (n + 1) R R' T

/-- `R'` is in-between `R` and `T`: an `n`-step perturbation of `R` toward `T` for some `n ≥ 1`. -/
def InBetween {X : Type*} (R R' T : AcyclicOrder X) : Prop :=
  Relation.TransGen (fun A B => OneStepPerturb A B T) R R'

theorem inBetween_iff {X : Type*} {R R' T : AcyclicOrder X} :
    InBetween R R' T ↔ Relation.TransGen (fun A B => OneStepPerturb A B T) R R' :=
  Iff.rfl

private theorem nStepPerturb_append {X : Type*} {n : ℕ} {R R' R'' T : AcyclicOrder X}
    (hnp : NStepPerturb n R R' T) (hstep : OneStepPerturb R' R'' T) :
    NStepPerturb (n + 1) R R'' T := by
  induction hnp with
  | one h1 => exact NStepPerturb.step h1 (NStepPerturb.one hstep)
  | step h1 _ ih => exact NStepPerturb.step h1 (ih hstep)

theorem inBetween_iff_exists_nStepPerturb {X : Type*} {R R' T : AcyclicOrder X} :
    InBetween R R' T ↔ ∃ n, 1 ≤ n ∧ NStepPerturb n R R' T := by
  constructor
  · intro h
    induction h with
    | single h1 => exact ⟨1, le_rfl, NStepPerturb.one h1⟩
    | tail _ hstep ih =>
        rcases ih with ⟨n, hn, hnp⟩
        exact ⟨n + 1, by omega, nStepPerturb_append hnp hstep⟩
  · rintro ⟨n, hn, hnp⟩
    clear hn
    induction hnp with
    | one h1 => exact Relation.TransGen.single h1
    | step h1 _ ih => exact Relation.TransGen.head h1 ih

/-- Every one-step perturbation `R → R₀ ↠ T` places `R₀` in-between `R` and `T`. -/
theorem inBetween_of_oneStepPerturb {X : Type*} {R R₀ T : AcyclicOrder X}
    (h : OneStepPerturb R R₀ T) : InBetween R R₀ T :=
  Relation.TransGen.single h

/-- In-betweenness toward a fixed target `T` is transitive. -/
theorem inBetween_trans {X : Type*} {R R₁ R₂ T : AcyclicOrder X}
    (h₁ : InBetween R R₁ T) (h₂ : InBetween R₁ R₂ T) : InBetween R R₂ T :=
  Relation.TransGen.trans h₁ h₂

/-! ### Section 3.1: Top-Difference Semimetrics -/

/-- A semimetric (pseudometric) on `AcyclicOrder X`. -/
structure IsSemimetric {X : Type*} (d : AcyclicOrder X → AcyclicOrder X → ℝ) : Prop where
  /-- Nonnegativity. -/
  nonneg : ∀ R₁ R₂, 0 ≤ d R₁ R₂
  /-- Zero self-distance. -/
  self : ∀ R, d R R = 0
  /-- Symmetry. -/
  symm : ∀ R₁ R₂, d R₁ R₂ = d R₂ R₁
  /-- Triangle inequality. -/
  triangle : ∀ R₁ R₂ R₃, d R₁ R₃ ≤ d R₁ R₂ + d R₂ R₃

/-- The `μ`-top-difference semimetric `D^μ` on `𝔸(X)`. -/
noncomputable def topDiffSemimetric {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X]
    (μ : Measure X) (R₁ R₂ : AcyclicOrder X) : ℝ :=
  ∑ S : Finset X,
    μ.real ((symmDiff (maximalsFinset S R₁.rel) (maximalsFinset S R₂.rel) : Finset X) : Set X)

/-- The top-difference semimetric `D = D^#` defined using the counting measure. -/
noncomputable def topDiffDist {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X]
    (R₁ R₂ : AcyclicOrder X) : ℝ :=
  topDiffSemimetric Measure.count R₁ R₂

theorem topDiffSemimetric_def {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X]
    (μ : Measure X) (R₁ R₂ : AcyclicOrder X) :
    topDiffSemimetric μ R₁ R₂ =
      ∑ S : Finset X,
        μ.real
          ((symmDiff (maximalsFinset S R₁.rel) (maximalsFinset S R₂.rel) : Finset X) : Set X) :=
  by rfl

theorem topDiffDist_def {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X]
    (R₁ R₂ : AcyclicOrder X) :
    topDiffDist R₁ R₂ = topDiffSemimetric Measure.count R₁ R₂ := by rfl

theorem topDiffDist_eq_sum_card {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] (R₁ R₂ : AcyclicOrder X) :
    topDiffDist R₁ R₂ =
      ∑ S : Finset X,
        ((symmDiff (maximalsFinset S R₁.rel) (maximalsFinset S R₂.rel)).card : ℝ) := by
  rw [topDiffDist_def, topDiffSemimetric_def]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Measure.real, Measure.count_apply_finset, ENNReal.toReal_natCast]

/-- The `μ`-top-difference semimetric `D^μ` on `𝔸(X)` satisfies the semimetric axioms
for every finite measure `μ` on `X`. -/
theorem topDiffSemimetric_isSemimetric {X : Type*} [Fintype X] [DecidableEq X]
    [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ] :
    IsSemimetric (topDiffSemimetric μ) where
  nonneg R₁ R₂ := Finset.sum_nonneg fun _ _ => measureReal_nonneg
  self R := by simp [topDiffSemimetric_def]
  symm R₁ R₂ := by
    simp only [topDiffSemimetric_def]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [symmDiff_comm]
  triangle R₁ R₂ R₃ := by
    simp only [topDiffSemimetric_def, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun S _ => ?_
    have hsub :
        ((symmDiff (maximalsFinset S R₁.rel) (maximalsFinset S R₃.rel) : Finset X) : Set X) ⊆
        ((symmDiff (maximalsFinset S R₁.rel) (maximalsFinset S R₂.rel) : Finset X) : Set X) ∪
        ((symmDiff (maximalsFinset S R₂.rel) (maximalsFinset S R₃.rel) : Finset X) : Set X) := by
      intro x hx
      simp only [Finset.mem_coe, Finset.mem_symmDiff, Set.mem_union] at hx ⊢
      by_cases h2 : x ∈ maximalsFinset S R₂.rel <;> tauto
    calc
      μ.real ((symmDiff (maximalsFinset S R₁.rel) (maximalsFinset S R₃.rel) : Finset X) : Set X)
          ≤ μ.real (((symmDiff (maximalsFinset S R₁.rel)
              (maximalsFinset S R₂.rel) : Finset X) : Set X) ∪
              ((symmDiff (maximalsFinset S R₂.rel)
              (maximalsFinset S R₃.rel) : Finset X) : Set X)) :=
            measureReal_mono hsub
      _ ≤ μ.real ((symmDiff (maximalsFinset S R₁.rel)
              (maximalsFinset S R₂.rel) : Finset X) : Set X) +
          μ.real ((symmDiff (maximalsFinset S R₂.rel)
              (maximalsFinset S R₃.rel) : Finset X) : Set X) :=
            measureReal_union_le _ _

/-- `PseudoMetricSpace` instance induced by a semimetric `d` on `AcyclicOrder X`. -/
@[instance_reducible]
noncomputable def IsSemimetric.toPseudoMetricSpace {X : Type*}
    {d : AcyclicOrder X → AcyclicOrder X → ℝ} (hd : IsSemimetric d) :
    PseudoMetricSpace (AcyclicOrder X) where
  dist := d
  dist_self := hd.self
  dist_comm := hd.symm
  dist_triangle := hd.triangle

/-- `PseudoMetricSpace` structure on `AcyclicOrder X` induced by `D^μ`. -/
@[instance_reducible]
noncomputable def topDiffPseudoMetricSpace {X : Type*} [Fintype X] [DecidableEq X]
    [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ] :
    PseudoMetricSpace (AcyclicOrder X) :=
  (topDiffSemimetric_isSemimetric μ).toPseudoMetricSpace

theorem topDiffPseudoMetricSpace_dist {X : Type*} [Fintype X] [DecidableEq X]
    [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (R₁ R₂ : AcyclicOrder X) :
    @dist _ (topDiffPseudoMetricSpace μ).toDist R₁ R₂ = topDiffSemimetric μ R₁ R₂ := by rfl

/-- Diameter `diam_D(S)` of a set of acyclic orders relative to the top-difference metric `D`. -/
noncomputable def topDiffDiam {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X]
    (S : Set (AcyclicOrder X)) : ℝ :=
  @Metric.diam _ (topDiffPseudoMetricSpace Measure.count) S

theorem topDiffDiam_def {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X]
    (S : Set (AcyclicOrder X)) :
    topDiffDiam S = @Metric.diam _ (topDiffPseudoMetricSpace Measure.count) S := by rfl

/-- `D^μ` vanishes between complete incomparability `Δ_X` and complete indifference `X × X`. -/
theorem topDiffSemimetric_diag_totalIndiff {X : Type*} [Fintype X] [DecidableEq X]
    [MeasurableSpace X] (μ : Measure X) :
    topDiffSemimetric μ (diagOrder X) (totalIndiffOrder X) = 0 := by
  rw [topDiffSemimetric_def]
  apply Finset.sum_eq_zero
  intro S _
  have heq : maximalsFinset S (diagOrder X).rel = maximalsFinset S (totalIndiffOrder X).rel := by
    ext x
    simp only [mem_maximalsFinset, asymPart_iff, diagOrder_rel, totalIndiffOrder_rel,
      not_true_eq_false, and_false, not_false_eq_true, implies_true, and_true]
    constructor
    · intro h; exact h.1
    · intro hx
      refine ⟨hx, fun y _ ⟨hyx, hxy⟩ => hxy hyx.symm⟩
  rw [heq, symmDiff_self, Finset.bot_eq_empty, Finset.coe_empty, measureReal_empty]

/-! ### Section 3.2: Axioms 1, 1', 2, 3, and 4 -/

/-- Finite set `{x ∈ X \ {b} : ¬ (x ≻ b)}`. -/
noncomputable def notStrictlyAboveFinset {X : Type*} [Fintype X]
    (b : X) (R : AcyclicOrder X) : Finset X :=
  @Finset.filter X (fun x => x ≠ b ∧ ¬ R.asym x b) (Classical.decPred _) Finset.univ

@[simp]
theorem mem_notStrictlyAboveFinset {X : Type*} [Fintype X]
    {b x : X} {R : AcyclicOrder X} :
    x ∈ notStrictlyAboveFinset b R ↔ x ≠ b ∧ ¬ R.asym x b := by
  classical
  simp [notStrictlyAboveFinset]

/-- Cardinality `N(b, ≿) := |{x ∈ X \ {b} : ¬ (x ≻ b)}|`. -/
noncomputable def notStrictlyAboveCount {X : Type*} [Fintype X]
    (b : X) (R : AcyclicOrder X) : ℕ :=
  (notStrictlyAboveFinset b R).card

theorem notStrictlyAboveCount_def {X : Type*} [Fintype X] (b : X) (R : AcyclicOrder X) :
    notStrictlyAboveCount b R = (notStrictlyAboveFinset b R).card :=
  by rfl

/-- When `(a, b) ∈ Inc(≿)` and `a ≠ b`, `a` witnesses `1 ≤ N(b, ≿)`. -/
theorem one_le_notStrictlyAboveCount_of_incomp {X : Type*} [Fintype X]
    {R : AcyclicOrder X} {a b : X} (hab : a ≠ b) (hinc : Incomp R.asym a b) :
    1 ≤ notStrictlyAboveCount b R := by
  rw [notStrictlyAboveCount_def]
  exact Finset.card_pos.mpr ⟨a, mem_notStrictlyAboveFinset.mpr ⟨hab, hinc.1⟩⟩

/-- Axiom 1: additivity along in-between acyclic orders (`d(R, T) = d(R, R₀) + d(R₀, T)`). -/
def Axiom1 {X : Type*} (d : AcyclicOrder X → AcyclicOrder X → ℝ) : Prop :=
  ∀ R R₀ T : AcyclicOrder X, InBetween R R₀ T → d R T = d R R₀ + d R₀ T

/-- Axiom 1': additivity along one-step perturbations (`d(R, T) = d(R, R₀) + d(R₀, T)`). -/
def Axiom1' {X : Type*} (d : AcyclicOrder X → AcyclicOrder X → ℝ) : Prop :=
  ∀ R R₀ T : AcyclicOrder X, OneStepPerturb R R₀ T → d R T = d R R₀ + d R₀ T

/-- Axiom 2: neutrality and normalization `d(≿_{ab}, ≿_{ab}^+) = 1`. -/
def Axiom2 {X : Type*} (d : AcyclicOrder X → AcyclicOrder X → ℝ) : Prop :=
  ∀ (a b : X) (hab : a ≠ b), d (elemTestOrder a b) (elemTestOrderPlus a b hab) = 1

/-- Axiom 3: power-of-two scaling of single-addition and single-deletion distances. -/
def Axiom3 {X : Type*} [Fintype X] (d : AcyclicOrder X → AcyclicOrder X → ℝ) : Prop :=
  (∀ (R : AcyclicOrder X) (a b : X) (hab : a ≠ b) (hinc : Incomp R.asym a b)
      (hacyc : IsAcyclic (rawSingleAdd R.rel a b)),
      d R (singleAdd R a b hab hinc hacyc) =
        (2 : ℝ) ^ (notStrictlyAboveCount b R - 1) *
          d (elemTestOrder a b) (elemTestOrderPlus a b hab)) ∧
  (∀ (R : AcyclicOrder X) (a b : X) (hab : R.asym a b),
      d R (singleDel R a b hab) =
        (2 : ℝ) ^ (notStrictlyAboveCount b R) *
          d (elemTestOrder a b) (elemTestOrderPlus a b (R.asym_ne hab)))

/-- Axiom 4: invariance under equality of asymmetric parts (`R^> = T^> → d(R, T) = 0`). -/
def Axiom4 {X : Type*} (d : AcyclicOrder X → AcyclicOrder X → ℝ) : Prop :=
  ∀ R T : AcyclicOrder X, R.asym = T.asym → d R T = 0

theorem axiom1_iff {X : Type*} {d : AcyclicOrder X → AcyclicOrder X → ℝ} :
    Axiom1 d ↔ ∀ R R₀ T : AcyclicOrder X, InBetween R R₀ T → d R T = d R R₀ + d R₀ T :=
  Iff.rfl

theorem axiom1'_iff {X : Type*} {d : AcyclicOrder X → AcyclicOrder X → ℝ} :
    Axiom1' d ↔
      ∀ R R₀ T : AcyclicOrder X, OneStepPerturb R R₀ T → d R T = d R R₀ + d R₀ T :=
  Iff.rfl

theorem axiom2_iff {X : Type*} {d : AcyclicOrder X → AcyclicOrder X → ℝ} :
    Axiom2 d ↔
      ∀ (a b : X) (hab : a ≠ b), d (elemTestOrder a b) (elemTestOrderPlus a b hab) = 1 :=
  Iff.rfl

theorem axiom3_iff {X : Type*} [Fintype X] {d : AcyclicOrder X → AcyclicOrder X → ℝ} :
    Axiom3 d ↔
      (∀ (R : AcyclicOrder X) (a b : X) (hab : a ≠ b) (hinc : Incomp R.asym a b)
          (hacyc : IsAcyclic (rawSingleAdd R.rel a b)),
          d R (singleAdd R a b hab hinc hacyc) =
            (2 : ℝ) ^ (notStrictlyAboveCount b R - 1) *
              d (elemTestOrder a b) (elemTestOrderPlus a b hab)) ∧
      (∀ (R : AcyclicOrder X) (a b : X) (hab : R.asym a b),
          d R (singleDel R a b hab) =
            (2 : ℝ) ^ (notStrictlyAboveCount b R) *
              d (elemTestOrder a b) (elemTestOrderPlus a b (R.asym_ne hab))) :=
  Iff.rfl

theorem axiom4_iff {X : Type*} {d : AcyclicOrder X → AcyclicOrder X → ℝ} :
    Axiom4 d ↔ ∀ R T : AcyclicOrder X, R.asym = T.asym → d R T = 0 :=
  Iff.rfl

end

end Papers.arxiv_2203_04418
