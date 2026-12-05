module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ori Roth, "Python Type Hints are Turing
   Complete", arXiv:2208.14755, https://arxiv.org/abs/2208.14755. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_14755.NominalSubtyping

import Mathlib.Data.Set.Finite.Basic

/-!
# Introductory Examples and Infinite Subtyping Cycle (Sections 1.1 & 2)

This module formalizes the introductory subtyping examples from Section 1.1 and the
contravariant expansively recursive Python program in Listing 1 (`lst:infinite:subtyping`,
Section 2, lines 297–304) of Ori Roth, *Python Type Hints are Turing Complete*
(`arXiv:2208.14755`, adapted from Kennedy–Pierce 2007):

```python
Z = TypeVar("Z", contravariant=True)
class N(Generic[Z]): ...
X = TypeVar("X")
class C(Generic[X], N[N["C[C[X]]"]]): ...
_: N[C[Any]] = C[Any]() # infinite subtyping
```

## Main definitions

* `IntroClass`, `introTable`: introductory nominal subtyping and contravariance examples
  (`str <: object`, `¬ (object <: str)`, `t[object] <: t[int]`; Section 1.1).
* `Listing1Class`, `infiniteSubtypingTable`: the exact class table of Listing 1 (Section 2).
* `AlgSubStep`: single backward algorithmic subtyping step (`Super` or `Var`).

## Main results

* `infiniteSubtypingTable_isPythonValid`: Listing 1 satisfies PEP 484 validity (unique names,
  no multiple instantiation inheritance, variance validity).
* `infiniteSubtypingTable_isExpansive`: Listing 1 exhibits expansively recursive inheritance.
* `listing1_four_step_cycle` and `listing1_infinite_loop`: the query `C[T] <: N[C[T]]`
  reduces in 4 algorithmic steps to `C[C[T]] <: N[C[C[T]]]`, producing an unbounded strictly
  growing sequence of queries (including for `T = Any`).
* `not_algSubAny_listing1` and `not_declSub_listing1`: `C[T] <: N[C[T]]` has no finite
  derivation under either gradual algorithmic subtyping (`AlgSubAny`) or declarative nominal
  subtyping with transitivity (`DeclSub`).
-/

public section

namespace Papers.arxiv_2208_14755

/-! ## Section 1.1: Nominal Inheritance and Contravariance Examples -/

/-- Class identifiers for the Section 1.1 nominal subtyping and contravariance examples. -/
inductive IntroClass : Type
  /-- Python `object`. -/
  | obj
  /-- Python `str`, inheriting from `object`. -/
  | str
  /-- Python `int`, inheriting from `object`. -/
  | int
  /-- Contravariant generic class `t(Generic[X])` (lines 178–180). -/
  | box
  deriving DecidableEq, Repr

/-- Class table for the Section 1.1 introductory examples. -/
@[expose] def introTable : ClassTable IntroClass where
  decls :=
    [ { name := .obj, variance := .invariant, parents := [] }
    , { name := .str, variance := .invariant, parents := [.base .obj] }
    , { name := .int, variance := .invariant, parents := [.base .obj] }
    , { name := .box, variance := .contravariant, parents := [] } ]

/-- The introductory class table satisfies PEP 484 validity. -/
theorem introTable_isPythonValid : introTable.IsPythonValid where
  noDupNames := (ClassTable.noDupNames_iff _).mpr (by decide)
  allClassHeaded := (ClassTable.allClassHeaded_iff _).mpr <| by
    intro d hd P hP
    simp only [introTable, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · cases hP
    · simp only [List.mem_singleton] at hP
      subst hP
      exact (TypeExpr.isClassHead_iff _).mpr rfl
    · simp only [List.mem_singleton] at hP
      subst hP
      exact (TypeExpr.isClassHead_iff _).mpr rfl
    · cases hP
  noMultipleInstantiation := (ClassTable.noMultipleInstantiation_iff _).mpr <| by
    intro d hd
    simp only [introTable, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> decide
  varianceValid := (ClassTable.varianceValid_iff _).mpr <| by
    intro d hd P hP
    simp only [introTable, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · cases hP
    · exact ClassTable.respectsVariance_invariant _ _
    · exact ClassTable.respectsVariance_invariant _ _
    · cases hP

/-- `str <: object` holds in the introductory class table (Section 1.1, line 154). -/
theorem str_subtype_object : AlgSubPure introTable (.base .str) (.base .obj) := by
  rw [algSubPure_iff]
  refine ⟨1, .superBase (P := .base .obj) ?_ rfl (.refl _)⟩
  exact (ClassTable.hasParent_iff ..).mpr
    ⟨{ name := .str, variance := .invariant, parents := [.base .obj] },
      by simp [introTable], rfl, by simp⟩

/-- `object <: str` does not hold in the introductory class table (Section 1.1, line 154). -/
theorem not_object_subtype_str : ¬ AlgSubPure introTable (.base .obj) (.base .str) := by
  intro h
  rcases (algSubPure_iff ..).mp h with ⟨n, hn⟩
  cases hn with
  | superBase hp _ _ =>
    rcases (ClassTable.hasParent_iff ..).mp hp with ⟨d, hd, hname, hP⟩
    simp only [introTable, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> simp at hname hP

/-- Contravariant assignment `x: t[int] = t[object]()` type-checks because `int <: object`
(Section 1.1, lines 178–181). -/
theorem box_object_subtype_box_int :
    AlgSubPure introTable (.app .box (.base .obj)) (.app .box (.base .int)) := by
  rw [algSubPure_iff]
  refine ⟨2, .varContra ?_ (.superBase (P := .base .obj) ?_ rfl (.refl _))⟩
  · exact (ClassTable.hasVariance_iff ..).mpr
      ⟨{ name := .box, variance := .contravariant, parents := [] },
        by simp [introTable], rfl, rfl⟩
  · exact (ClassTable.hasParent_iff ..).mpr
      ⟨{ name := .int, variance := .invariant, parents := [.base .obj] },
        by simp [introTable], rfl, by simp⟩

/-! ## Section 2, Listing 1: Contravariance, Expansive Inheritance & Infinite Subtyping -/

/-- Class identifiers of Listing 1 (`lst:infinite:subtyping`, Section 2, lines 297–304). -/
inductive Listing1Class : Type
  /-- Contravariant class `N(Generic[Z])`. -/
  | N
  /-- Invariant class `C(Generic[X], N[N[C[C[X]]]])`. -/
  | C
  deriving DecidableEq, Repr

/-- The class table of Listing 1 (`lst:infinite:subtyping`, Section 2, lines 297–304). -/
@[expose] def infiniteSubtypingTable : ClassTable Listing1Class where
  decls :=
    [ { name := .N, variance := .contravariant, parents := [] }
    , { name := .C, variance := .invariant,
        parents := [.app .N (.app .N (.app .C (.app .C .var)))] } ]

/-- Listing 1 satisfies Python PEP 484 validity (no multiple instantiation inheritance and
valid variance). -/
theorem infiniteSubtypingTable_isPythonValid : infiniteSubtypingTable.IsPythonValid where
  noDupNames := (ClassTable.noDupNames_iff _).mpr (by decide)
  allClassHeaded := (ClassTable.allClassHeaded_iff _).mpr <| by
    intro d hd P hP
    simp only [infiniteSubtypingTable, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · cases hP
    · simp only [List.mem_singleton] at hP
      subst hP
      exact (TypeExpr.isClassHead_iff _).mpr rfl
  noMultipleInstantiation := (ClassTable.noMultipleInstantiation_iff _).mpr <| by
    intro d hd
    simp only [infiniteSubtypingTable, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;> decide
  varianceValid := (ClassTable.varianceValid_iff _).mpr <| by
    intro d hd P hP
    simp only [infiniteSubtypingTable, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · cases hP
    · exact ClassTable.respectsVariance_invariant _ _

/-- Iterated application `C^k[T]` of class `C`. -/
@[expose] def iterC : ℕ → Ty Listing1Class → Ty Listing1Class
  | 0, T => T
  | k + 1, T => .app .C (iterC k T)

@[simp]
theorem iterC_size (k : ℕ) (T : Ty Listing1Class) : (iterC k T).size = T.size + k := by
  induction k with
  | zero => simp [iterC]
  | succ k ih => simp only [iterC, Ty.size_app, ih]; omega

private theorem hasParent_C_listing1 :
    infiniteSubtypingTable.HasParent .C (.app .N (.app .N (.app .C (.app .C .var)))) :=
  (ClassTable.hasParent_iff ..).mpr
    ⟨{ name := .C, variance := .invariant,
        parents := [.app .N (.app .N (.app .C (.app .C .var)))] },
      by simp [infiniteSubtypingTable], rfl, by simp⟩

private theorem hasVariance_N_listing1 :
    infiniteSubtypingTable.HasVariance .N .contravariant :=
  (ClassTable.hasVariance_iff ..).mpr
    ⟨{ name := .N, variance := .contravariant, parents := [] },
      by simp [infiniteSubtypingTable], rfl, rfl⟩

/-- Listing 1 has expansively recursive inheritance (Section 1.1 & Section 2, line 292):
starting from `C[Any]`, inheritance and type decomposition generate `C^{k+1}[Any]` for all `k`. -/
theorem infiniteSubtypingTable_isExpansive : infiniteSubtypingTable.IsExpansive := by
  rw [ClassTable.isExpansive_iff]
  refine ⟨.app .C .any, ?_⟩
  have hreach : ∀ k : ℕ,
      Relation.ReflTransGen (ClassTable.ExpStep infiniteSubtypingTable)
        (.app .C .any) (iterC (k + 1) .any) := by
    intro k
    induction k with
    | zero => exact .refl
    | succ k ih =>
      exact ((ih.tail (ClassTable.ExpStep.inherit hasParent_C_listing1)).tail
        ClassTable.ExpStep.decomp).tail ClassTable.ExpStep.decomp
  have hinj : Function.Injective (fun k : ℕ => iterC (k + 1) .any) := by
    intro k₁ k₂ h
    have hs := congrArg Ty.size h
    simp only [iterC_size] at hs
    omega
  exact (Set.infinite_range_of_injective hinj).mono (by
    rintro _ ⟨k, rfl⟩
    exact hreach k)

/-- A single backward algorithmic subtyping step (`Super` or `Var`) on a query `(S, T)`. -/
inductive AlgSubStep {C : Type*} (Δ : ClassTable C) :
    Ty C × Ty C → Ty C × Ty C → Prop
  /-- Backward `Super` on a generic application `c[X] <: T`. -/
  | super {c : C} {P : TypeExpr C} {X T : Ty C} (hp : Δ.HasParent c P) :
      AlgSubStep Δ (.app c X, T) (P.subst X, T)
  /-- Backward covariant `Var` on `c[S] <: c[T]`. -/
  | varCov {c : C} {S T : Ty C} (hv : Δ.HasVariance c .covariant) :
      AlgSubStep Δ (.app c S, .app c T) (S, T)
  /-- Backward contravariant `Var` on `c[S] <: c[T]`. -/
  | varContra {c : C} {S T : Ty C} (hv : Δ.HasVariance c .contravariant) :
      AlgSubStep Δ (.app c S, .app c T) (T, S)

/-- In Listing 1, the query `C[T] <: N[C[T]]` reduces in four algorithmic steps
(`Super`, `Var`, `Super`, `Var`) to `C[C[T]] <: N[C[C[T]]]` (Section 2, lines 295–304). -/
theorem listing1_four_step_cycle (T : Ty Listing1Class) :
    ∃ q₁ q₂ q₃,
      AlgSubStep infiniteSubtypingTable (.app .C T, .app .N (.app .C T)) q₁ ∧
      AlgSubStep infiniteSubtypingTable q₁ q₂ ∧
      AlgSubStep infiniteSubtypingTable q₂ q₃ ∧
      AlgSubStep infiniteSubtypingTable q₃
        (.app .C (.app .C T), .app .N (.app .C (.app .C T))) := by
  refine ⟨(.app .N (.app .N (.app .C (.app .C T))), .app .N (.app .C T)),
          (.app .C T, .app .N (.app .C (.app .C T))),
          (.app .N (.app .N (.app .C (.app .C T))), .app .N (.app .C (.app .C T))),
          ?_, ?_, ?_, ?_⟩
  · exact .super hasParent_C_listing1
  · exact .varContra hasVariance_N_listing1
  · exact .super hasParent_C_listing1
  · exact .varContra hasVariance_N_listing1

/-- Iterating the 4-step cycle from `C[T] <: N[C[T]]` produces an unbounded strictly growing
sequence of subtyping queries `C^{k+1}[T] <: N[C^{k+1}[T]]` (in particular for `T = Any`,
matching `_: N[C[Any]] = C[Any]()` in Listing 1). -/
theorem listing1_infinite_loop (T : Ty Listing1Class) (k : ℕ) :
    Relation.ReflTransGen (AlgSubStep infiniteSubtypingTable)
      (.app .C T, .app .N (.app .C T))
      (iterC (k + 1) T, .app .N (iterC (k + 1) T)) := by
  induction k with
  | zero => exact .refl
  | succ k ih =>
    obtain ⟨q₁, q₂, q₃, h₁, h₂, h₃, h₄⟩ := listing1_four_step_cycle (iterC k T)
    exact (((ih.tail h₁).tail h₂).tail h₃).tail h₄

private theorem hasParent_listing1_iff {c : Listing1Class} {P : TypeExpr Listing1Class} :
    infiniteSubtypingTable.HasParent c P ↔
      c = .C ∧ P = .app .N (.app .N (.app .C (.app .C .var))) := by
  rw [ClassTable.hasParent_iff]
  constructor
  · rintro ⟨d, hd, rfl, hP⟩
    simp only [infiniteSubtypingTable, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · cases hP
    · simp only [List.mem_singleton] at hP
      exact ⟨rfl, hP⟩
  · rintro ⟨rfl, rfl⟩
    exact (ClassTable.hasParent_iff ..).mp hasParent_C_listing1

private theorem hasVariance_listing1_iff {c : Listing1Class} {v : Variance} :
    infiniteSubtypingTable.HasVariance c v ↔
      (c = .N ∧ v = .contravariant) ∨ (c = .C ∧ v = .invariant) := by
  rw [ClassTable.hasVariance_iff]
  constructor
  · rintro ⟨d, hd, rfl, rfl⟩
    simp only [infiniteSubtypingTable, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact (ClassTable.hasVariance_iff ..).mp hasVariance_N_listing1
    · exact ⟨ClassDecl.mk .C .invariant [.app .N (.app .N (.app .C (.app .C .var)))],
        by simp [infiniteSubtypingTable], rfl, rfl⟩

private theorem not_algSubAnySteps_listing1_aux :
    ∀ n : ℕ,
      (∀ T₁ T₂ : Ty Listing1Class,
        ¬ AlgSubAnySteps infiniteSubtypingTable n (.app .C T₁) (.app .N (.app .C T₂))) ∧
      (∀ T₁ T₂ : Ty Listing1Class,
        ¬ AlgSubAnySteps infiniteSubtypingTable n
          (.app .N (.app .N (.app .C T₁))) (.app .N (.app .C T₂))) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    constructor
    · intro T₁ T₂ h
      cases h with
      | super hp h' =>
        rcases hasParent_listing1_iff.mp hp with ⟨_, rfl⟩
        exact (ih _ (Nat.lt_succ_self _)).2 (.app .C T₁) T₂ h'
    · intro T₁ T₂ h
      cases h with
      | varCov hv _ =>
        rcases hasVariance_listing1_iff.mp hv with ⟨_, hcontra⟩ | ⟨hNC, _⟩
        · cases hcontra
        · cases hNC
      | varInv hv _ _ =>
        rcases hasVariance_listing1_iff.mp hv with ⟨_, hcontra⟩ | ⟨hNC, _⟩
        · cases hcontra
        · cases hNC
      | super hp _ =>
        rcases hasParent_listing1_iff.mp hp with ⟨hNC, _⟩
        cases hNC
      | varContra _ h' =>
        exact (ih _ (Nat.lt_succ_self _)).1 T₂ T₁ h'

/-- Under gradual algorithmic subtyping (`AlgSubAny`), the query `C[T] <: N[C[T]]` of Listing 1
has no finite derivation for any type `T` (including `T = Any`). -/
theorem not_algSubAny_listing1 (T : Ty Listing1Class) :
    ¬ AlgSubAny infiniteSubtypingTable (.app .C T) (.app .N (.app .C T)) := fun h =>
  let ⟨n, hn⟩ := (algSubAny_iff ..).mp h
  (not_algSubAnySteps_listing1_aux n).1 T T hn

/-- Four-element parity lattice separating `C[T]` (`evenC`) from `N[C[T]]` (`oddC`) under
declarative nominal subtyping with transitivity and bottom type `any`. -/
private inductive ParityClass : Type
  | evenAny
  | evenC
  | oddC
  | oddAny
  deriving DecidableEq

private def ParityClass.flip : ParityClass → ParityClass
  | .evenAny => .oddAny
  | .oddAny => .evenAny
  | .evenC => .oddC
  | .oddC => .evenC

private def ParityClass.le : ParityClass → ParityClass → Prop
  | .evenAny, _ => True
  | _, .oddAny => True
  | .evenC, .evenC => True
  | .oddC, .oddC => True
  | _, _ => False

private def classifyListing1 : Ty Listing1Class → ParityClass
  | .any => .evenAny
  | .base _ => .evenC
  | .app .C _ => .evenC
  | .app .N t => (classifyListing1 t).flip

private theorem parityClass_le_refl (x : ParityClass) : x.le x := by
  cases x <;> trivial

private theorem parityClass_le_trans {x y z : ParityClass}
    (h₁ : x.le y) (h₂ : y.le z) : x.le z := by
  cases x <;> cases y <;> cases z <;> simp [ParityClass.le] at h₁ h₂ ⊢

private theorem parityClass_le_flip {x y : ParityClass} (h : x.le y) : y.flip.le x.flip := by
  cases x <;> cases y <;> simp [ParityClass.le, ParityClass.flip] at h ⊢

private theorem declSub_listing1_classify {S T : Ty Listing1Class}
    (h : DeclSub infiniteSubtypingTable S T) :
    (classifyListing1 S).le (classifyListing1 T) := by
  induction h with
  | bot _ => trivial
  | refl _ => exact parityClass_le_refl _
  | trans _ _ ih₁ ih₂ => exact parityClass_le_trans ih₁ ih₂
  | varCov hv _ _ =>
    rcases hasVariance_listing1_iff.mp hv with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  | varContra hv _ ih =>
    rcases hasVariance_listing1_iff.mp hv with ⟨rfl, _⟩ | ⟨_, h⟩
    · exact parityClass_le_flip ih
    · cases h
  | varInv hv _ _ _ _ =>
    rcases hasVariance_listing1_iff.mp hv with ⟨_, h⟩ | ⟨rfl, _⟩
    · cases h
    · exact parityClass_le_refl .evenC
  | super X hp =>
    rcases hasParent_listing1_iff.mp hp with ⟨rfl, rfl⟩
    exact parityClass_le_refl .evenC
  | superBase hp hnv =>
    rcases hasParent_listing1_iff.mp hp with ⟨rfl, rfl⟩
    cases hnv

/-- Even under full declarative nominal subtyping with explicit transitivity and bottom type
(`DeclSub`), the query `C[T] <: N[C[T]]` of Listing 1 is underivable for any `T`
(including `T = Any`). -/
theorem not_declSub_listing1 (T : Ty Listing1Class) :
    ¬ DeclSub infiniteSubtypingTable (.app .C T) (.app .N (.app .C T)) := fun h =>
  declSub_listing1_classify h

end Papers.arxiv_2208_14755
