module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ulrich Schöpp, Chuangjie Xu, "Inferring
   Region Types via an Abstract Notion of Environment Transformation", arXiv:2209.02147,
   https://arxiv.org/abs/2209.02147. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.FixedPoints
public import Papers.arxiv_2209_02147.AbstractTransformOps
public import Papers.arxiv_2209_02147.RegionTypeSystem

import CslibFrontier.Foundations.Order.FiniteFixedPoint
import Mathlib.Basic.Finite.Prod
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.Data.Set.Lattice.Order
import Mathlib.Order.Iterate

/-!
# Region Type Inference via Abstract Transformations

This module formalizes Section 4.2 (`sec:infer:regions`, `main.tex:771-833`) of Ulrich Schöpp and
Chuangjie Xu, *Inferring Region Types via an Abstract Notion of Environment Transformation*
(`arXiv:2209.02147`).

We provide both:
1. The **literal** expression analysis `analyzeExprRaw` (`main.tex:786-797`) and fixed-point
   iteration `iterMethodTableRaw` / `classTableFromMethodTable` (used in `Examples.lean` to
   construct compiling counterexamples showing variable leakage in `let` and method calls,
   uninitialized `Null` fields, and class-filtered downcast fields).
2. The **scope-safe repaired** expression analysis `analyzeExpr` (dropping local variable
   assignments via `AbstractTransform.dropVars` at `letIn` and `call` boundaries while preserving
   all field constraints and term substitutions), fixed-point method table `inferMethodTable`
   (Steps 1–4, `main.tex:800-806`), and fixed-point class table `inferClassTable` (Steps (a)–(d),
   `main.tex:808-814`), together with finite-step convergence and the complete proof of Theorem 3
   (`main.tex:822-825`).

## Main definitions

- `Papers.arxiv_2209_02147.pairComp`, `Papers.arxiv_2209_02147.pairJoin`:
  composition and join on `ATrans × Tm` (`main.tex:778-782`).
- `Papers.arxiv_2209_02147.analyzeExprRaw`, `Papers.arxiv_2209_02147.iterMethodTableRaw`:
  literal expression translation (`main.tex:786-797`) and method-table iteration.
- `Papers.arxiv_2209_02147.analyzeExpr`, `Papers.arxiv_2209_02147.inferMethodTable`,
  `Papers.arxiv_2209_02147.inferClassTableWithInit`, `Papers.arxiv_2209_02147.inferClassTable`:
  scope-safe region type inference algorithm.

## Main results

- `Papers.arxiv_2209_02147.typeInference_wellTyped`,
  `Papers.arxiv_2209_02147.typeInference_wellTyped_zeroInit`:
  Theorem 3, Part 1 (`main.tex:823`): every well-formed FJ program `P` is region-well-typed
  with respect to the inferred class table `(F, M)`.
- `Papers.arxiv_2209_02147.typeInference_sound`:
  Theorem 3, Part 2 (`main.tex:823-824`): operational soundness of the inferred method typing `M`,
  proved unconditionally under standard Lean axioms.
- `Papers.arxiv_2209_02147.iterMethodTable_eq_inferMethodTable`,
  `Papers.arxiv_2209_02147.iterClassTableField_eq_inferClassTableField`:
  finite-step convergence of Steps 1–4 and Steps (a)–(d) via
  `CslibFrontier.Foundations.Order.FiniteFixedPoint`.
-/

public section

namespace Papers.arxiv_2209_02147

/-! ### Operations on `ATrans × Tm` and Call-Site Bindings (`main.tex:778-798`) -/

/-- Pair of an abstract transformation and a region-type term (`main.tex:778`). -/
abbrev TransformPair (Var Fld Pos : Type*) :=
  AbstractTransform Var (Region Pos) Fld × Term Var (Region Pos) Fld

/-- An abstract method table `T : Cls × Mtd → ATrans × Tm` (`main.tex:784`). -/
abbrev AbstractMethodTable (Var Cls Fld Mtd Pos : Type*) :=
  Cls → Mtd → TransformPair Var Fld Pos

/-- Composition `(σ, s) θ := (σθ, sθ)` (`main.tex:780`). -/
noncomputable def pairComp {Var Fld Pos : Type*}
    [DecidableEq Var] [DecidableEq Fld] [DecidableEq Pos]
    (p : TransformPair Var Fld Pos) (θ : AbstractTransform Var (Region Pos) Fld) :
    TransformPair Var Fld Pos :=
  (p.1.comp θ, substTerm θ p.2)

@[simp]
lemma pairComp_fst {Var Fld Pos : Type*}
    [DecidableEq Var] [DecidableEq Fld] [DecidableEq Pos]
    (p : TransformPair Var Fld Pos) (θ : AbstractTransform Var (Region Pos) Fld) :
    (pairComp p θ).1 = p.1.comp θ := by rfl

@[simp]
lemma pairComp_snd {Var Fld Pos : Type*}
    [DecidableEq Var] [DecidableEq Fld] [DecidableEq Pos]
    (p : TransformPair Var Fld Pos) (θ : AbstractTransform Var (Region Pos) Fld) :
    (pairComp p θ).2 = substTerm θ p.2 := by rfl

/-- Join `(σ, s) ∨ (θ, t) := (σ ∨ θ, s ∨ t)` (`main.tex:781`). -/
def pairJoin {Var Fld Pos : Type*}
    [DecidableEq Var] [DecidableEq Fld] [DecidableEq Pos]
    (p₁ p₂ : TransformPair Var Fld Pos) : TransformPair Var Fld Pos :=
  (p₁.1.join p₂.1, p₁.2 ∪ p₂.2)

@[simp]
lemma pairJoin_fst {Var Fld Pos : Type*}
    [DecidableEq Var] [DecidableEq Fld] [DecidableEq Pos]
    (p₁ p₂ : TransformPair Var Fld Pos) :
    (pairJoin p₁ p₂).1 = p₁.1.join p₂.1 := by rfl

@[simp]
lemma pairJoin_snd {Var Fld Pos : Type*}
    [DecidableEq Var] [DecidableEq Fld] [DecidableEq Pos]
    (p₁ p₂ : TransformPair Var Fld Pos) :
    (pairJoin p₁ p₂).2 = p₁.2 ∪ p₂.2 := by rfl

private lemma pairJoin_comm {Var Fld Pos : Type*}
    [DecidableEq Var] [DecidableEq Fld] [DecidableEq Pos]
    (p₁ p₂ : TransformPair Var Fld Pos) : pairJoin p₁ p₂ = pairJoin p₂ p₁ :=
  Prod.ext (AbstractTransform.join_comm p₁.1 p₂.1) (Finset.union_comm p₁.2 p₂.2)

private lemma pairJoin_assoc {Var Fld Pos : Type*}
    [DecidableEq Var] [DecidableEq Fld] [DecidableEq Pos]
    (p₁ p₂ p₃ : TransformPair Var Fld Pos) :
    pairJoin (pairJoin p₁ p₂) p₃ = pairJoin p₁ (pairJoin p₂ p₃) := by
  apply Prod.ext
  · ext x a <;> simp [pairJoin, Finset.union_assoc]
  · exact Finset.union_assoc p₁.2 p₂.2 p₃.2

local instance instCommPairJoin {Var Fld Pos : Type*}
    [DecidableEq Var] [DecidableEq Fld] [DecidableEq Pos] :
    Std.Commutative (pairJoin (Var := Var) (Fld := Fld) (Pos := Pos)) :=
  ⟨pairJoin_comm⟩

local instance instAssocPairJoin {Var Fld Pos : Type*}
    [DecidableEq Var] [DecidableEq Fld] [DecidableEq Pos] :
    Std.Associative (pairJoin (Var := Var) (Fld := Fld) (Pos := Pos)) :=
  ⟨pairJoin_assoc⟩

lemma pairComp_mono {Var Fld Pos : Type*}
    [DecidableEq Var] [DecidableEq Fld] [DecidableEq Pos]
    {p₁ p₂ : TransformPair Var Fld Pos} {θ₁ θ₂ : AbstractTransform Var (Region Pos) Fld}
    (hp : p₁ ≤ p₂) (hθ : θ₁ ≤ θ₂) :
    pairComp p₁ θ₁ ≤ pairComp p₂ θ₂ :=
  ⟨AbstractTransform.comp_mono hp.1 hθ, substTerm_mono hθ hp.2⟩

lemma pairJoin_mono {Var Fld Pos : Type*}
    [DecidableEq Var] [DecidableEq Fld] [DecidableEq Pos]
    {p₁ p₂ q₁ q₂ : TransformPair Var Fld Pos} (hp : p₁ ≤ p₂) (hq : q₁ ≤ q₂) :
    pairJoin p₁ q₁ ≤ pairJoin p₂ q₂ := by
  refine ⟨?_, Finset.union_subset_union hp.2 hq.2⟩
  change p₁.1.join q₁.1 ≤ p₂.1.join q₂.1
  rw [← AbstractTransform.sup_eq_join, ← AbstractTransform.sup_eq_join]
  exact sup_le_sup hp.1 hq.1

lemma le_pairJoin_left {Var Fld Pos : Type*}
    [DecidableEq Var] [DecidableEq Fld] [DecidableEq Pos]
    (p₁ p₂ : TransformPair Var Fld Pos) : p₁ ≤ pairJoin p₁ p₂ :=
  ⟨le_sup_left, Finset.subset_union_left⟩

lemma le_pairJoin_right {Var Fld Pos : Type*}
    [DecidableEq Var] [DecidableEq Fld] [DecidableEq Pos]
    (p₁ p₂ : TransformPair Var Fld Pos) : p₂ ≤ pairJoin p₁ p₂ :=
  ⟨le_sup_right, Finset.subset_union_right⟩

/-- Parameter-binding transformation `[this :↦ x, args :↦ ȳ]` for a method call
(`main.tex:795`). -/
def callBindTransform {Var Fld Pos : Type*} [DecidableEq Var]
    (thisVar x : Var) (xs ys : List Var) : AbstractTransform Var (Region Pos) Fld :=
  AbstractTransform.ofAssignList
    ((thisVar, {Atom.ofVar x}) :: xs.zip (ys.map fun y ↦ {Atom.ofVar y}))

private lemma list_lookup_zip_getElem {α β : Type*} [DecidableEq α] :
    ∀ (xs : List α) (bs : List β) (_hnodup : xs.Nodup) (_hlen : bs.length = xs.length)
      (i : ℕ) (hi : i < xs.length),
      (xs.zip bs).lookup xs[i] = some (bs[i]'(by omega))
  | [], _, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | _ :: _, [], _, hlen, _, _ => absurd hlen (by simp)
  | x :: xs, b :: bs, hnodup, hlen, 0, _ => by
    simp
  | x :: xs, b :: bs, hnodup, hlen, i + 1, hi => by
    rw [List.nodup_cons] at hnodup
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    have hne : (xs[i]'(Nat.lt_of_succ_lt_succ hi) == x) = false := by
      simp only [beq_eq_false_iff_ne]
      intro hEq
      exact hnodup.1 (hEq ▸ List.getElem_mem _)
    simp only [List.zip_cons_cons, List.getElem_cons_succ, List.lookup, hne]
    exact list_lookup_zip_getElem xs bs hnodup.2 hlen i (Nat.lt_of_succ_lt_succ hi)

lemma callBindTransform_assign_this {Var Fld Pos : Type*} [DecidableEq Var]
    (thisVar x : Var) (xs ys : List Var) :
    (callBindTransform (Fld := Fld) (Pos := Pos) thisVar x xs ys).assign thisVar =
      {Atom.ofVar x} := by
  simp [callBindTransform, List.lookup]

lemma callBindTransform_assign_arg {Var Fld Pos : Type*} [DecidableEq Var]
    {thisVar x : Var} {xs ys : List Var}
    (hnodup : xs.Nodup) (hthis : thisVar ∉ xs) (hlen : ys.length = xs.length)
    (i : ℕ) (hi : i < xs.length) :
    (callBindTransform (Fld := Fld) (Pos := Pos) thisVar x xs ys).assign xs[i] =
      {Atom.ofVar (ys[i]'(by omega))} := by
  have hne : (xs[i] == thisVar) = false := by
    simp only [beq_eq_false_iff_ne]
    intro hEq
    exact hthis (hEq ▸ List.getElem_mem hi)
  simp only [callBindTransform, AbstractTransform.ofAssignList_assign, List.lookup, hne]
  rw [list_lookup_zip_getElem xs (ys.map fun y ↦ {Atom.ofVar y}) hnodup (by simp [hlen]) i hi,
    List.getElem_map]
  rfl

lemma callBindTransform_constr {Var Fld Pos : Type*} [DecidableEq Var]
    (thisVar x : Var) (xs ys : List Var) (κ : NonemptyAtom Var (Region Pos) Fld) :
    (callBindTransform (Fld := Fld) (Pos := Pos) thisVar x xs ys).constr κ = ∅ := by
  simp [callBindTransform]

lemma callBindTransform_assign_nil_ne {Var Fld Pos : Type*} [DecidableEq Var]
    {thisVar x z : Var} (hne : z ≠ thisVar) :
    (callBindTransform (Fld := Fld) (Pos := Pos) thisVar x [] []).assign z =
      {Atom.ofVar z} := by
  have hbeq : (z == thisVar) = false := beq_eq_false_iff_ne.mpr hne
  simp [callBindTransform, List.lookup, hbeq]

/-! ### Literal Expression Analysis (`main.tex:786-814`, for Counterexample Verification) -/

/-- Literal expression translation `⟦e⟧` from `main.tex:786-797`, without scoping variable
assignments in `let` and method calls. Used to verify the exact counterexamples in
`Counterexamples.lean`. -/
noncomputable def analyzeExprRaw {Var Cls Fld Mtd Pos : Type*}
    [DecidableEq Var] [DecidableEq Fld] [DecidableEq Pos]
    (P : FJProgram Var Cls Fld Mtd Pos) (T : AbstractMethodTable Var Cls Fld Mtd Pos) :
    Expr Var Cls Fld Mtd Pos → TransformPair Var Fld Pos
  | .var x => (.empty, {Atom.ofVar x})
  | .ifEq _ _ e₁ e₂ => pairJoin (analyzeExprRaw P T e₁) (analyzeExprRaw P T e₂)
  | .letIn x e₁ e₂ =>
    let p₁ := analyzeExprRaw P T e₁
    let θ := (AbstractTransform.singleAssign x p₁.2).comp p₁.1
    pairComp (analyzeExprRaw P T e₂) θ
  | .null => (.empty, {Atom.ofTyp .null})
  | .new ℓ _ => (.empty, {Atom.ofTyp (.createdAt ℓ)})
  | .cast _ e => analyzeExprRaw P T e
  | .getField x _ f => (.empty, {Atom.varField x f})
  | .setField x _ f y =>
    (AbstractTransform.singleConstr (NonemptyAtom.varField x f) {Atom.ofVar y}, {Atom.ofVar y})
  | .call x C m ys =>
    pairComp (T C m) (callBindTransform P.thisVar x (P.args C m) ys)

section AnalyzeExprRawEq

variable {Var Cls Fld Mtd Pos : Type*} [DecidableEq Var] [DecidableEq Fld] [DecidableEq Pos]
  (P : FJProgram Var Cls Fld Mtd Pos) (T : AbstractMethodTable Var Cls Fld Mtd Pos)

@[simp] lemma analyzeExprRaw_var (x : Var) :
    analyzeExprRaw P T (.var x) = (.empty, {Atom.ofVar x}) := by rfl

@[simp] lemma analyzeExprRaw_ifEq (x y : Var) (e₁ e₂ : Expr Var Cls Fld Mtd Pos) :
    analyzeExprRaw P T (.ifEq x y e₁ e₂) =
      pairJoin (analyzeExprRaw P T e₁) (analyzeExprRaw P T e₂) := by rfl

@[simp] lemma analyzeExprRaw_letIn (x : Var) (e₁ e₂ : Expr Var Cls Fld Mtd Pos) :
    analyzeExprRaw P T (.letIn x e₁ e₂) =
      pairComp (analyzeExprRaw P T e₂)
        ((AbstractTransform.singleAssign x (analyzeExprRaw P T e₁).2).comp
          (analyzeExprRaw P T e₁).1) := by rfl

@[simp] lemma analyzeExprRaw_null :
    analyzeExprRaw P T .null = (.empty, {Atom.ofTyp .null}) := by rfl

@[simp] lemma analyzeExprRaw_new (ℓ : Pos) (C : Cls) :
    analyzeExprRaw P T (.new ℓ C) = (.empty, {Atom.ofTyp (.createdAt ℓ)}) := by rfl

@[simp] lemma analyzeExprRaw_cast (D : Cls) (e : Expr Var Cls Fld Mtd Pos) :
    analyzeExprRaw P T (.cast D e) = analyzeExprRaw P T e := by rfl

@[simp] lemma analyzeExprRaw_getField (x : Var) (C : Cls) (f : Fld) :
    analyzeExprRaw P T (.getField x C f) = (.empty, {Atom.varField x f}) := by rfl

@[simp] lemma analyzeExprRaw_setField (x : Var) (C : Cls) (f : Fld) (y : Var) :
    analyzeExprRaw P T (.setField x C f y) =
      (AbstractTransform.singleConstr (NonemptyAtom.varField x f) {Atom.ofVar y},
        {Atom.ofVar y}) := by rfl

@[simp] lemma analyzeExprRaw_call (x : Var) (C : Cls) (m : Mtd) (ys : List Var) :
    analyzeExprRaw P T (.call x C m ys) =
      pairComp (T C m) (callBindTransform P.thisVar x (P.args C m) ys) := by rfl

end AnalyzeExprRawEq

/-- Initial abstract method table `T₀(C, m) = ([], ⊥)` (Step 1, `main.tex:802`). -/
def initMethodTable {Var Cls Fld Mtd Pos : Type*} :
    AbstractMethodTable Var Cls Fld Mtd Pos :=
  fun _ _ ↦ (.empty, ∅)

@[simp]
lemma initMethodTable_apply {Var Cls Fld Mtd Pos : Type*} (C : Cls) (m : Mtd) :
    initMethodTable (Var := Var) (Cls := Cls) (Fld := Fld) (Mtd := Mtd) (Pos := Pos) C m =
      (.empty, ∅) := by rfl

/-- Step 2 of computing `T` for the literal analysis (`main.tex:803`). -/
noncomputable def methodTableBodyStepRaw {Var Cls Fld Mtd Pos : Type*}
    [DecidableEq Var] [DecidableEq Fld] [DecidableEq Pos]
    (P : FJProgram Var Cls Fld Mtd Pos) (T : AbstractMethodTable Var Cls Fld Mtd Pos) :
    AbstractMethodTable Var Cls Fld Mtd Pos :=
  fun C m ↦
    match P.mtable C m with
    | none => T C m
    | some (_, e) => pairJoin (T C m) (analyzeExprRaw P T e)

/-- Step 3 of computing `T`: subclass closure `T(C, m) = ⋁_{D ⪯ C} T(D, m)` (`main.tex:804`). -/
noncomputable def methodTableSubStep {Var Cls Fld Mtd Pos : Type*}
    [Fintype Cls] [DecidableEq Var] [DecidableEq Fld] [DecidableEq Pos]
    (P : FJProgram Var Cls Fld Mtd Pos) (T : AbstractMethodTable Var Cls Fld Mtd Pos) :
    AbstractMethodTable Var Cls Fld Mtd Pos := by
  classical
  exact fun C m ↦
    if m ∈ P.methods C then
      (Finset.univ.filter fun D ↦ P.Sub D C).fold pairJoin (T C m) (fun D ↦ T D m)
    else
      T C m

/-- One combined Step 2 + Step 3 iteration of the literal `T` computation (`main.tex:802-805`). -/
noncomputable def methodTableStepRaw {Var Cls Fld Mtd Pos : Type*}
    [Fintype Cls] [DecidableEq Var] [DecidableEq Fld] [DecidableEq Pos]
    (P : FJProgram Var Cls Fld Mtd Pos) (T : AbstractMethodTable Var Cls Fld Mtd Pos) :
    AbstractMethodTable Var Cls Fld Mtd Pos :=
  methodTableSubStep P (methodTableBodyStepRaw P T)

/-- Exact `n`-step iteration of the literal `T` computation from `initMethodTable`. -/
noncomputable def iterMethodTableRaw {Var Cls Fld Mtd Pos : Type*}
    [Fintype Cls] [DecidableEq Var] [DecidableEq Fld] [DecidableEq Pos]
    (P : FJProgram Var Cls Fld Mtd Pos) : ℕ → AbstractMethodTable Var Cls Fld Mtd Pos
  | 0 => initMethodTable
  | n + 1 => methodTableStepRaw P (iterMethodTableRaw P n)

lemma methodTableBodyStepRaw_apply {Var Cls Fld Mtd Pos : Type*}
    [DecidableEq Var] [DecidableEq Fld] [DecidableEq Pos]
    (P : FJProgram Var Cls Fld Mtd Pos) (T : AbstractMethodTable Var Cls Fld Mtd Pos)
    (C : Cls) (m : Mtd) :
    methodTableBodyStepRaw P T C m =
      match P.mtable C m with
      | none => T C m
      | some (_, e) => pairJoin (T C m) (analyzeExprRaw P T e) := by rfl

section MethodTableSubStepEq

variable {Var Cls Fld Mtd Pos : Type*}
  [Fintype Cls] [DecidableEq Var] [DecidableEq Fld] [DecidableEq Pos]

lemma methodTableSubStep_of_not_mem (P : FJProgram Var Cls Fld Mtd Pos)
    (T : AbstractMethodTable Var Cls Fld Mtd Pos) {C : Cls} {m : Mtd} (hm : m ∉ P.methods C) :
    methodTableSubStep P T C m = T C m := by
  classical
  simp [methodTableSubStep, hm]

lemma methodTableSubStep_of_sub_eq_self (P : FJProgram Var Cls Fld Mtd Pos)
    (T : AbstractMethodTable Var Cls Fld Mtd Pos) {C : Cls} (m : Mtd)
    (huniq : ∀ D, P.Sub D C → D = C) :
    methodTableSubStep P T C m = T C m := by
  classical
  simp only [methodTableSubStep]
  split_ifs with hm
  · have hEq : (Finset.univ.filter fun D ↦ P.Sub D C) = {C} := by
      ext D
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨huniq D, fun h ↦ h ▸ P.sub_refl C⟩
    rw [hEq, Finset.fold_singleton]
    exact Prod.ext (by ext x a <;> simp [pairJoin]) (Finset.union_idempotent _)
  · rfl

lemma methodTableSubStep_eq_pairJoin_of_sub_pair (P : FJProgram Var Cls Fld Mtd Pos)
    (T : AbstractMethodTable Var Cls Fld Mtd Pos) {C D₀ : Cls} {m : Mtd}
    (hm : m ∈ P.methods C) (hne : C ≠ D₀) (hpair : ∀ D, P.Sub D C ↔ D = C ∨ D = D₀) :
    methodTableSubStep P T C m = pairJoin (T C m) (T D₀ m) := by
  classical
  have hEq : (Finset.univ.filter fun D ↦ P.Sub D C) = {C, D₀} := by
    ext D
    simp [hpair]
  simp only [methodTableSubStep, hm, ite_true, hEq]
  rw [Finset.fold_insert (by simp [hne]), Finset.fold_singleton]
  exact Prod.ext (by ext x a <;> simp [pairJoin, or_comm]) (by ext a; simp [pairJoin, or_comm])

end MethodTableSubStepEq

lemma methodTableStepRaw_eq {Var Cls Fld Mtd Pos : Type*}
    [Fintype Cls] [DecidableEq Var] [DecidableEq Fld] [DecidableEq Pos]
    (P : FJProgram Var Cls Fld Mtd Pos) (T : AbstractMethodTable Var Cls Fld Mtd Pos) :
    methodTableStepRaw P T = methodTableSubStep P (methodTableBodyStepRaw P T) := by rfl

@[simp]
lemma iterMethodTableRaw_zero {Var Cls Fld Mtd Pos : Type*}
    [Fintype Cls] [DecidableEq Var] [DecidableEq Fld] [DecidableEq Pos]
    (P : FJProgram Var Cls Fld Mtd Pos) :
    iterMethodTableRaw P 0 = initMethodTable := by rfl

@[simp]
lemma iterMethodTableRaw_succ {Var Cls Fld Mtd Pos : Type*}
    [Fintype Cls] [DecidableEq Var] [DecidableEq Fld] [DecidableEq Pos]
    (P : FJProgram Var Cls Fld Mtd Pos) (n : ℕ) :
    iterMethodTableRaw P (n + 1) = methodTableStepRaw P (iterMethodTableRaw P n) := by rfl

private def classTableFieldStepFor {Var Cls Fld Mtd Pos : Type*} [DecidableEq Var]
    (P : FJProgram Var Cls Fld Mtd Pos) (flds : Region Pos → Set Fld)
    (T : AbstractMethodTable Var Cls Fld Mtd Pos)
    (initF : FieldEnv (Region Pos) Fld flds) :
    FieldEnv (Region Pos) Fld flds →o FieldEnv (Region Pos) Fld flds where
  toFun F :=
    initF ⊔ F ⊔
      ⨆ (C : Cls) (m : Mtd) (r : Region Pos)
        (ss : { ss : List (Region Pos) // ss.length = (P.args C m).length }),
        (evalTransform flds (T C m).1
          ⟨methodRegionEnv P.thisVar r (P.args C m) ss.1, F⟩).fpart
  monotone' F₁ F₂ hF := by
    refine sup_le_sup (sup_le_sup_left hF initF) ?_
    refine iSup_mono fun C ↦ iSup_mono fun m ↦ iSup_mono fun r ↦ iSup_mono fun ss ↦ ?_
    exact (evalTransform_mono flds le_rfl
      (env₁ := ⟨methodRegionEnv P.thisVar r (P.args C m) ss.1, F₁⟩)
      (env₂ := ⟨methodRegionEnv P.thisVar r (P.args C m) ss.1, F₂⟩) ⟨fun _ ↦ Set.Subset.rfl, hF⟩).2

/-- Class-table computation (Steps (a)–(d), `main.tex:808-814`) parameterized by a field
specification `flds : Region Pos → Set Fld`, an abstract method table `T`, and an initial field
typing `initF`, for arbitrary (possibly literal) `T`. -/
def classTableFromMethodTable {Var Cls Fld Mtd Pos : Type*}
    [DecidableEq Var] (P : FJProgram Var Cls Fld Mtd Pos)
    (flds : Region Pos → Set Fld)
    (T : AbstractMethodTable Var Cls Fld Mtd Pos)
    (initF : FieldEnv (Region Pos) Fld flds) : ClassTable Cls Fld Mtd Pos :=
  let Fstar := (classTableFieldStepFor P flds T initF).lfp
  { F := fun _ r f ↦ Fstar.lookup r f
    M := fun C r m ss ↦
      ⨆ (D : Cls) (_ : P.Sub D C) (_ : m ∈ P.methods C),
        evalTerm flds
          (evalTransform flds (T D m).1 ⟨methodRegionEnv P.thisVar r (P.args D m) ss, Fstar⟩)
          (T D m).2 }

lemma classTableFromMethodTable_F_eq_empty_of_not_mem {Var Cls Fld Mtd Pos : Type*}
    [DecidableEq Var] (P : FJProgram Var Cls Fld Mtd Pos)
    (flds : Region Pos → Set Fld) (T : AbstractMethodTable Var Cls Fld Mtd Pos)
    (initF : FieldEnv (Region Pos) Fld flds)
    (C : Cls) (r : Region Pos) (f : Fld) (hf : f ∉ flds r) :
    (classTableFromMethodTable P flds T initF).F C r f = ∅ := by
  simp [classTableFromMethodTable, FieldEnv.lookup_of_not_mem _ hf]

lemma classTableFromMethodTable_M_eq_of_constr_empty {Var Cls Fld Mtd Pos : Type*}
    [DecidableEq Var] (P : FJProgram Var Cls Fld Mtd Pos)
    (flds : Region Pos → Set Fld) (T : AbstractMethodTable Var Cls Fld Mtd Pos)
    (hconstr : ∀ C m κ, (T C m).1.constr κ = ∅) (C : Cls) (r : Region Pos) (m : Mtd)
    (ss : List (Region Pos)) :
    (classTableFromMethodTable P flds T ⊥).M C r m ss =
      ⨆ (D : Cls) (_ : P.Sub D C) (_ : m ∈ P.methods C),
        evalTerm flds
          (evalTransform flds (T D m).1 ⟨methodRegionEnv P.thisVar r (P.args D m) ss, ⊥⟩)
          (T D m).2 := by
  have hlfp : (classTableFieldStepFor P flds T ⊥).lfp = ⊥ := by
    refine le_antisymm (OrderHom.lfp_le _ ?_) bot_le
    refine sup_le (sup_le le_rfl le_rfl) ?_
    refine iSup_le fun C' ↦ iSup_le fun m' ↦ iSup_le fun r' ↦ iSup_le fun ss' ↦ ?_
    rw [evalTransform_fpart_eq_of_constr_empty flds (hconstr C' m')]
  simp only [classTableFromMethodTable, hlfp]

/-! ### Scope-Safe Repaired Expression Analysis and Type Inference (`main.tex:771-825`) -/

/-- Universal field specification `allFlds r = Set.univ` used in the region-only abstraction so
that Figure 2's `[cast]` and `[set]` rules remain sound even under infeasible downcasts. -/
def allFlds (Fld Pos : Type*) : Region Pos → Set Fld :=
  fun _ ↦ Set.univ

@[simp]
lemma mem_allFlds {Fld Pos : Type*} (r : Region Pos) (f : Fld) :
    f ∈ allFlds Fld Pos r := by
  trivial

/-- Initial field typing placing `Null` in every field (`main.tex:321, 1065`) so that freshly
allocated objects `new^ℓ C` satisfy heap region well-typedness. -/
def nullInitFieldEnv (Fld Pos : Type*) : FieldEnv (Region Pos) Fld (allFlds Fld Pos) where
  val _ _ _ := {.null}

@[simp]
lemma nullInitFieldEnv_val {Fld Pos : Type*} (r : Region Pos) (f : Fld)
    (hf : f ∈ allFlds Fld Pos r) :
    (nullInitFieldEnv Fld Pos).val r f hf = {.null} := by
  rfl

/-- Scope-safe expression analysis `⟦e⟧` repairing `main.tex:786-797`: applies `dropVars` to the
transformation component of `letIn` and `call` so that local `let`-bindings and callee parameters
never leak out of their lexical/call scope, while preserving all field constraints and term
substitutions. -/
noncomputable def analyzeExpr {Var Cls Fld Mtd Pos : Type*}
    [DecidableEq Var] [DecidableEq Fld] [DecidableEq Pos]
    (P : FJProgram Var Cls Fld Mtd Pos) (T : AbstractMethodTable Var Cls Fld Mtd Pos) :
    Expr Var Cls Fld Mtd Pos → TransformPair Var Fld Pos
  | .var x => (.empty, {Atom.ofVar x})
  | .ifEq _ _ e₁ e₂ => pairJoin (analyzeExpr P T e₁) (analyzeExpr P T e₂)
  | .letIn x e₁ e₂ =>
    let p₁ := analyzeExpr P T e₁
    let θ := (AbstractTransform.singleAssign x p₁.2).comp p₁.1
    let p := pairComp (analyzeExpr P T e₂) θ
    (p.1.dropVars, p.2)
  | .null => (.empty, {Atom.ofTyp .null})
  | .new ℓ _ => (.empty, {Atom.ofTyp (.createdAt ℓ)})
  | .cast _ e => analyzeExpr P T e
  | .getField x _ f => (.empty, {Atom.varField x f})
  | .setField x _ f y =>
    (AbstractTransform.singleConstr (NonemptyAtom.varField x f) {Atom.ofVar y}, {Atom.ofVar y})
  | .call x C m ys =>
    let p := pairComp (T C m) (callBindTransform P.thisVar x (P.args C m) ys)
    (p.1.dropVars, p.2)

section AnalyzeExprEq

variable {Var Cls Fld Mtd Pos : Type*} [DecidableEq Var] [DecidableEq Fld] [DecidableEq Pos]
  (P : FJProgram Var Cls Fld Mtd Pos) (T : AbstractMethodTable Var Cls Fld Mtd Pos)

@[simp] lemma analyzeExpr_var (x : Var) :
    analyzeExpr P T (.var x) = (.empty, {Atom.ofVar x}) := by rfl

@[simp] lemma analyzeExpr_ifEq (x y : Var) (e₁ e₂ : Expr Var Cls Fld Mtd Pos) :
    analyzeExpr P T (.ifEq x y e₁ e₂) =
      pairJoin (analyzeExpr P T e₁) (analyzeExpr P T e₂) := by rfl

@[simp] lemma analyzeExpr_letIn (x : Var) (e₁ e₂ : Expr Var Cls Fld Mtd Pos) :
    analyzeExpr P T (.letIn x e₁ e₂) =
      let p₁ := analyzeExpr P T e₁
      let p := pairComp (analyzeExpr P T e₂) ((AbstractTransform.singleAssign x p₁.2).comp p₁.1)
      (p.1.dropVars, p.2) := by rfl

@[simp] lemma analyzeExpr_null :
    analyzeExpr P T .null = (.empty, {Atom.ofTyp .null}) := by rfl

@[simp] lemma analyzeExpr_new (ℓ : Pos) (C : Cls) :
    analyzeExpr P T (.new ℓ C) = (.empty, {Atom.ofTyp (.createdAt ℓ)}) := by rfl

@[simp] lemma analyzeExpr_cast (D : Cls) (e : Expr Var Cls Fld Mtd Pos) :
    analyzeExpr P T (.cast D e) = analyzeExpr P T e := by rfl

@[simp] lemma analyzeExpr_getField (x : Var) (C : Cls) (f : Fld) :
    analyzeExpr P T (.getField x C f) = (.empty, {Atom.varField x f}) := by rfl

@[simp] lemma analyzeExpr_setField (x : Var) (C : Cls) (f : Fld) (y : Var) :
    analyzeExpr P T (.setField x C f y) =
      (AbstractTransform.singleConstr (NonemptyAtom.varField x f) {Atom.ofVar y},
        {Atom.ofVar y}) := by rfl

@[simp] lemma analyzeExpr_call (x : Var) (C : Cls) (m : Mtd) (ys : List Var) :
    analyzeExpr P T (.call x C m ys) =
      let p := pairComp (T C m) (callBindTransform P.thisVar x (P.args C m) ys)
      (p.1.dropVars, p.2) := by rfl

end AnalyzeExprEq

/-- Every analyzed expression has purely identity variable assignments (no variable leakage). -/
theorem analyzeExpr_assign {Var Cls Fld Mtd Pos : Type*}
    [DecidableEq Var] [DecidableEq Fld] [DecidableEq Pos]
    (P : FJProgram Var Cls Fld Mtd Pos) (T : AbstractMethodTable Var Cls Fld Mtd Pos)
    (e : Expr Var Cls Fld Mtd Pos) (x : Var) :
    (analyzeExpr P T e).1.assign x = {Atom.ofVar x} := by
  induction e with
  | var _ | null | new _ _ | getField _ _ _ | setField _ _ _ _ | call _ _ _ _ | letIn _ _ _ =>
    simp [analyzeExpr]
  | cast _ e ih => exact ih
  | ifEq _ _ e₁ e₂ ih₁ ih₂ =>
    simp [analyzeExpr, pairJoin, ih₁, ih₂]

/-- Monotonicity of `analyzeExpr` in the abstract method table `T`. -/
theorem analyzeExpr_mono {Var Cls Fld Mtd Pos : Type*}
    [DecidableEq Var] [DecidableEq Fld] [DecidableEq Pos]
    (P : FJProgram Var Cls Fld Mtd Pos) {T₁ T₂ : AbstractMethodTable Var Cls Fld Mtd Pos}
    (hT : T₁ ≤ T₂) (e : Expr Var Cls Fld Mtd Pos) :
    analyzeExpr P T₁ e ≤ analyzeExpr P T₂ e := by
  induction e with
  | var _ | null | new _ _ | getField _ _ _ | setField _ _ _ _ => exact le_rfl
  | cast _ e ih => exact ih
  | ifEq _ _ e₁ e₂ ih₁ ih₂ => exact pairJoin_mono ih₁ ih₂
  | letIn x e₁ e₂ ih₁ ih₂ =>
    have hθ : ((AbstractTransform.singleAssign x (analyzeExpr P T₁ e₁).2).comp
        (analyzeExpr P T₁ e₁).1) ≤
        ((AbstractTransform.singleAssign x (analyzeExpr P T₂ e₁).2).comp
        (analyzeExpr P T₂ e₁).1) := by
      refine AbstractTransform.comp_mono ?_ ih₁.1
      rw [AbstractTransform.le_iff]
      refine ⟨fun y ↦ ?_, fun _ ↦ by simp⟩
      by_cases hyx : y = x
      · subst hyx
        simpa using ih₁.2
      · simp [hyx]
    have hcomp := pairComp_mono ih₂ hθ
    exact ⟨AbstractTransform.dropVars_mono hcomp.1, hcomp.2⟩
  | call x C m ys =>
    have hcomp := pairComp_mono (hT C m)
      (le_rfl : callBindTransform (Fld := Fld) (Pos := Pos) P.thisVar x (P.args C m) ys ≤ _)
    exact ⟨AbstractTransform.dropVars_mono hcomp.1, hcomp.2⟩

/-- Constraint-only table bit: represents a constraint entry `(κ, α)` or return-term atom `α`
for method `(C, m)`. -/
abbrev MethodTableBit (Var Cls Fld Mtd Pos : Type*) :=
  (Cls × Mtd) ×
    (NonemptyAtom Var (Region Pos) Fld × Atom Var (Region Pos) Fld ⊕ Atom Var (Region Pos) Fld)

section MethodTableEncoding

/-- Encode a constraint-only abstract method table as a set of `MethodTableBit`s. -/
def methodTableToSet {Var Cls Fld Mtd Pos : Type*}
    (T : AbstractMethodTable Var Cls Fld Mtd Pos) :
    Set (MethodTableBit Var Cls Fld Mtd Pos) :=
  { b | match b.2 with
        | .inl (κ, α) => α ∈ (T b.1.1 b.1.2).1.constr κ
        | .inr α => α ∈ (T b.1.1 b.1.2).2 }

/-- Decode a set of `MethodTableBit`s back into a constraint-only abstract method table
(with identity variable assignments on every entry). -/
noncomputable def setToMethodTable {Var Cls Fld Mtd Pos : Type*}
    [Finite Var] [Finite Fld] [Finite Pos]
    (S : Set (MethodTableBit Var Cls Fld Mtd Pos)) :
    AbstractMethodTable Var Cls Fld Mtd Pos := by
  classical
  have : Fintype (Atom Var (Region Pos) Fld) := Fintype.ofFinite _
  exact fun C m ↦
    (⟨fun x ↦ {Atom.ofVar x},
      fun κ ↦ Finset.univ.filter (fun α ↦ ((C, m), Sum.inl (κ, α)) ∈ S),
      by simp,
      Set.toFinite _⟩,
     Finset.univ.filter (fun α ↦ ((C, m), Sum.inr α) ∈ S))

lemma setToMethodTable_assign {Var Cls Fld Mtd Pos : Type*}
    [Finite Var] [Finite Fld] [Finite Pos]
    (S : Set (MethodTableBit Var Cls Fld Mtd Pos))
    (C : Cls) (m : Mtd) (x : Var) :
    (setToMethodTable S C m).1.assign x = {Atom.ofVar x} := by
  simp [setToMethodTable]

lemma setToMethodTable_constr_mem {Var Cls Fld Mtd Pos : Type*}
    [Finite Var] [Finite Fld] [Finite Pos]
    (S : Set (MethodTableBit Var Cls Fld Mtd Pos))
    (C : Cls) (m : Mtd) (κ : NonemptyAtom Var (Region Pos) Fld)
    (α : Atom Var (Region Pos) Fld) :
    α ∈ (setToMethodTable S C m).1.constr κ ↔ ((C, m), Sum.inl (κ, α)) ∈ S := by
  simp [setToMethodTable]

lemma setToMethodTable_term_mem {Var Cls Fld Mtd Pos : Type*}
    [Finite Var] [Finite Fld] [Finite Pos]
    (S : Set (MethodTableBit Var Cls Fld Mtd Pos))
    (C : Cls) (m : Mtd) (α : Atom Var (Region Pos) Fld) :
    α ∈ (setToMethodTable S C m).2 ↔ ((C, m), Sum.inr α) ∈ S := by
  simp [setToMethodTable]

lemma methodTableToSet_setToMethodTable {Var Cls Fld Mtd Pos : Type*}
    [Finite Var] [Finite Fld] [Finite Pos]
    (S : Set (MethodTableBit Var Cls Fld Mtd Pos)) :
    methodTableToSet (setToMethodTable S) = S := by
  ext ⟨⟨C, m⟩, b⟩
  cases b with
  | inl p =>
    cases p with
    | mk κ α =>
      simp [methodTableToSet, setToMethodTable_constr_mem]
  | inr α =>
    simp [methodTableToSet, setToMethodTable_term_mem]

lemma setToMethodTable_methodTableToSet {Var Cls Fld Mtd Pos : Type*}
    [Finite Var] [Finite Fld] [Finite Pos]
    {T : AbstractMethodTable Var Cls Fld Mtd Pos}
    (hvars : ∀ C m x, (T C m).1.assign x = {Atom.ofVar x}) :
    setToMethodTable (methodTableToSet T) = T := by
  funext C m
  apply Prod.ext
  · ext x α
    · simp [setToMethodTable_assign, hvars]
    · simp [setToMethodTable_constr_mem, methodTableToSet]
  · ext α
    simp [setToMethodTable_term_mem, methodTableToSet]

lemma setToMethodTable_mono {Var Cls Fld Mtd Pos : Type*}
    [Finite Var] [Finite Fld] [Finite Pos]
    {S₁ S₂ : Set (MethodTableBit Var Cls Fld Mtd Pos)} (h : S₁ ⊆ S₂) :
    setToMethodTable S₁ ≤ setToMethodTable S₂ := by
  intro C m
  refine ⟨?_, fun α hα ↦ ?_⟩
  · rw [AbstractTransform.le_iff]
    refine ⟨fun x ↦ by simp [setToMethodTable_assign], fun κ α hα ↦ ?_⟩
    rw [setToMethodTable_constr_mem] at hα ⊢
    exact h hα
  · rw [setToMethodTable_term_mem] at hα ⊢
    exact h hα

lemma methodTableToSet_mono {Var Cls Fld Mtd Pos : Type*}
    {T₁ T₂ : AbstractMethodTable Var Cls Fld Mtd Pos} (h : T₁ ≤ T₂) :
    methodTableToSet T₁ ⊆ methodTableToSet T₂ := by
  rintro ⟨⟨C, m⟩, b⟩ hb
  cases b with
  | inl p =>
    cases p with
    | mk κ α =>
      have hle := (h C m).1
      rw [AbstractTransform.le_iff] at hle
      exact hle.2 κ hb
  | inr α =>
    exact (h C m).2 hb

end MethodTableEncoding

section FixedPointConstruction

variable {Var Cls Fld Mtd Pos : Type*}
  [DecidableEq Var] [DecidableEq Fld] [DecidableEq Pos]

/-- Step 2 of computing `T` for the scope-safe analysis (`main.tex:803`). -/
noncomputable def methodTableBodyStep (P : FJProgram Var Cls Fld Mtd Pos)
    (T : AbstractMethodTable Var Cls Fld Mtd Pos) :
    AbstractMethodTable Var Cls Fld Mtd Pos :=
  fun C m ↦
    match P.mtable C m with
    | none => T C m
    | some (_, e) => pairJoin (T C m) (analyzeExpr P T e)

private lemma fold_pairJoin_le {ι : Type*} (s : Finset ι)
    (init : TransformPair Var Fld Pos) (f : ι → TransformPair Var Fld Pos)
    {u : TransformPair Var Fld Pos} (hinit : init ≤ u) (hf : ∀ i ∈ s, f i ≤ u) :
    s.fold pairJoin init f ≤ u := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hinit
  | @insert a s hnot ih =>
    rw [Finset.fold_insert hnot]
    have hfa := hf a (Finset.mem_insert_self a s)
    have hrest := ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    refine ⟨?_, Finset.union_subset hfa.2 hrest.2⟩
    change (f a).1.join (s.fold pairJoin init f).1 ≤ u.1
    rw [← AbstractTransform.sup_eq_join]
    exact sup_le hfa.1 hrest.1

lemma methodTableSubStep_le [Fintype Cls] (P : FJProgram Var Cls Fld Mtd Pos)
    {T : AbstractMethodTable Var Cls Fld Mtd Pos} {C : Cls} {m : Mtd}
    {u : TransformPair Var Fld Pos} (hC : T C m ≤ u)
    (hsub : ∀ D, P.Sub D C → T D m ≤ u) :
    methodTableSubStep P T C m ≤ u := by
  classical
  simp only [methodTableSubStep]
  split_ifs
  · exact fold_pairJoin_le _ _ _ hC (fun D hD ↦ hsub D (Finset.mem_filter.mp hD).2)
  · exact hC

private lemma init_le_fold_pairJoin {ι : Type*} (s : Finset ι)
    (init : TransformPair Var Fld Pos) (f : ι → TransformPair Var Fld Pos) :
    init ≤ s.fold pairJoin init f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s hnot ih =>
    rw [Finset.fold_insert hnot]
    exact le_trans ih (le_pairJoin_right _ _)

private lemma mem_le_fold_pairJoin {ι : Type*} (s : Finset ι)
    (init : TransformPair Var Fld Pos) (f : ι → TransformPair Var Fld Pos)
    {i : ι} (hi : i ∈ s) :
    f i ≤ s.fold pairJoin init f := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hi (Finset.notMem_empty _)
  | @insert a s hnot ih =>
    rw [Finset.fold_insert hnot]
    rcases Finset.mem_insert.mp hi with rfl | his
    · exact le_pairJoin_left _ _
    · exact le_trans (ih his) (le_pairJoin_right _ _)

private lemma fold_pairJoin_mono {ι : Type*} (s : Finset ι)
    {init₁ init₂ : TransformPair Var Fld Pos} {f₁ f₂ : ι → TransformPair Var Fld Pos}
    (hinit : init₁ ≤ init₂) (hf : ∀ i ∈ s, f₁ i ≤ f₂ i) :
    s.fold pairJoin init₁ f₁ ≤ s.fold pairJoin init₂ f₂ :=
  fold_pairJoin_le s init₁ f₁
    (le_trans hinit (init_le_fold_pairJoin s init₂ f₂))
    (fun i hi ↦ le_trans (hf i hi) (mem_le_fold_pairJoin s init₂ f₂ hi))

private lemma fold_pairJoin_assign {ι : Type*} (s : Finset ι)
    (init : TransformPair Var Fld Pos) (f : ι → TransformPair Var Fld Pos) (x : Var)
    (hinit : init.1.assign x = {Atom.ofVar x})
    (hf : ∀ i ∈ s, (f i).1.assign x = {Atom.ofVar x}) :
    (s.fold pairJoin init f).1.assign x = {Atom.ofVar x} := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hinit
  | @insert a s hnot ih =>
    rw [Finset.fold_insert hnot]
    simp [pairJoin, hf a (Finset.mem_insert_self _ _),
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

/-- Combined Step 2 + Step 3 operator for the scope-safe abstract method table `T`
(`main.tex:802-805`). -/
noncomputable def methodTableStep [Fintype Cls] (P : FJProgram Var Cls Fld Mtd Pos)
    (T : AbstractMethodTable Var Cls Fld Mtd Pos) :
    AbstractMethodTable Var Cls Fld Mtd Pos :=
  methodTableSubStep P (methodTableBodyStep P T)

lemma methodTableStep_mono [Fintype Cls] (P : FJProgram Var Cls Fld Mtd Pos)
    {T₁ T₂ : AbstractMethodTable Var Cls Fld Mtd Pos} (hT : T₁ ≤ T₂) :
    methodTableStep P T₁ ≤ methodTableStep P T₂ := by
  have hbody : methodTableBodyStep P T₁ ≤ methodTableBodyStep P T₂ := by
    intro C m
    simp only [methodTableBodyStep]
    cases P.mtable C m with
    | none => exact hT C m
    | some p => exact pairJoin_mono (hT C m) (analyzeExpr_mono P hT p.2)
  intro C m
  classical
  simp only [methodTableStep, methodTableSubStep]
  split_ifs
  · exact fold_pairJoin_mono _ (hbody C m) (fun D _ ↦ hbody D m)
  · exact hbody C m

lemma methodTableStep_assign [Fintype Cls] (P : FJProgram Var Cls Fld Mtd Pos)
    {T : AbstractMethodTable Var Cls Fld Mtd Pos}
    (hvars : ∀ C m x, (T C m).1.assign x = {Atom.ofVar x}) (C : Cls) (m : Mtd) (x : Var) :
    (methodTableStep P T C m).1.assign x = {Atom.ofVar x} := by
  have hbody : ∀ D m', (methodTableBodyStep P T D m').1.assign x = {Atom.ofVar x} := by
    intro D m'
    simp only [methodTableBodyStep]
    cases P.mtable D m' with
    | none => exact hvars D m' x
    | some p =>
      simp [pairJoin, hvars D m' x, analyzeExpr_assign]
  classical
  simp only [methodTableStep, methodTableSubStep]
  split_ifs
  · exact fold_pairJoin_assign _ _ _ x (hbody C m) (fun D _ ↦ hbody D m)
  · exact hbody C m

/-- Exact `n`-step iteration of Steps 1–4 (`main.tex:800-806`) for the scope-safe method table. -/
noncomputable def iterMethodTable [Fintype Cls] (P : FJProgram Var Cls Fld Mtd Pos) :
    ℕ → AbstractMethodTable Var Cls Fld Mtd Pos
  | 0 => initMethodTable
  | n + 1 => methodTableStep P (iterMethodTable P n)

/-- Monotone set-level operator isomorphic to `methodTableStep`. -/
noncomputable def methodTableSetHom [Finite Var] [Finite Fld] [Finite Pos] [Fintype Cls]
    (P : FJProgram Var Cls Fld Mtd Pos) :
    Set (MethodTableBit Var Cls Fld Mtd Pos) →o Set (MethodTableBit Var Cls Fld Mtd Pos) where
  toFun S := methodTableToSet (methodTableStep P (setToMethodTable S))
  monotone' _ _ h := methodTableToSet_mono (methodTableStep_mono P (setToMethodTable_mono h))

/-- Fixed-point abstract method table `T*` computed by Steps 1–4 (`main.tex:800-806`). -/
noncomputable def inferMethodTable [Finite Var] [Finite Fld] [Finite Pos] [Fintype Cls]
    (P : FJProgram Var Cls Fld Mtd Pos) :
    AbstractMethodTable Var Cls Fld Mtd Pos :=
  setToMethodTable (methodTableSetHom P).lfp

private lemma iterMethodTable_eq_setToMethodTable_iterate
    [Finite Var] [Finite Fld] [Finite Pos] [Fintype Cls]
    (P : FJProgram Var Cls Fld Mtd Pos) :
    ∀ n : ℕ, iterMethodTable P n = setToMethodTable (((methodTableSetHom P)^[n]) ∅)
  | 0 => by
    funext C m
    apply Prod.ext
    · ext x α
      · simp [iterMethodTable, initMethodTable, setToMethodTable_assign]
      · simp [iterMethodTable, initMethodTable, setToMethodTable_constr_mem]
    · ext α
      simp [iterMethodTable, initMethodTable, setToMethodTable_term_mem]
  | n + 1 => by
    rw [iterMethodTable, iterMethodTable_eq_setToMethodTable_iterate P n,
      Function.iterate_succ_apply']
    have hvars : ∀ C m x,
        (methodTableStep P (setToMethodTable (((methodTableSetHom P)^[n]) ∅)) C m).1.assign x =
          {Atom.ofVar x} :=
      methodTableStep_assign P (setToMethodTable_assign _)
    exact (setToMethodTable_methodTableToSet hvars).symm

/-- Finite-step convergence of Steps 1–4 (`main.tex:800-806`): over finite program alphabets,
`iterMethodTable P` reaches the fixed-point method table `inferMethodTable P` in finitely many
steps (via `CslibFrontier.Foundations.Order.FiniteFixedPoint`). -/
theorem iterMethodTable_eq_inferMethodTable
    [Finite Var] [Finite Fld] [Finite Mtd] [Finite Pos] [Fintype Cls]
    (P : FJProgram Var Cls Fld Mtd Pos) :
    ∃ N : ℕ, iterMethodTable P N = inferMethodTable P ∧
      methodTableStep P (inferMethodTable P) = inferMethodTable P := by
  classical
  have : Fintype (MethodTableBit Var Cls Fld Mtd Pos) := Fintype.ofFinite _
  refine ⟨Fintype.card (MethodTableBit Var Cls Fld Mtd Pos), ?_, ?_⟩
  · rw [iterMethodTable_eq_setToMethodTable_iterate]
    have hcard := OrderHom.iterate_card_bot_eq_lfp (methodTableSetHom P)
    change setToMethodTable (((methodTableSetHom P)^[Fintype.card _]) ⊥) = inferMethodTable P
    rw [hcard]
    rfl
  · have hfix : methodTableSetHom P (methodTableSetHom P).lfp = (methodTableSetHom P).lfp :=
      OrderHom.map_lfp _
    have hvars : ∀ C m x, (methodTableStep P (inferMethodTable P) C m).1.assign x =
        {Atom.ofVar x} :=
      methodTableStep_assign P (setToMethodTable_assign _)
    rw [← setToMethodTable_methodTableToSet hvars]
    exact congrArg setToMethodTable hfix

/-- Every entry of `inferMethodTable P` has purely identity variable assignments. -/
theorem inferMethodTable_assign [Finite Var] [Finite Fld] [Finite Pos] [Fintype Cls]
    (P : FJProgram Var Cls Fld Mtd Pos) (C : Cls) (m : Mtd) (x : Var) :
    (inferMethodTable P C m).1.assign x = {Atom.ofVar x} :=
  setToMethodTable_assign _ C m x

private lemma inferMethodTable_fixed [Finite Var] [Finite Fld] [Finite Pos] [Fintype Cls]
    (P : FJProgram Var Cls Fld Mtd Pos) :
    methodTableStep P (inferMethodTable P) = inferMethodTable P := by
  have hfix : methodTableSetHom P (methodTableSetHom P).lfp = (methodTableSetHom P).lfp :=
    OrderHom.map_lfp _
  have hvars : ∀ C m x, (methodTableStep P (inferMethodTable P) C m).1.assign x =
      {Atom.ofVar x} :=
    methodTableStep_assign P (setToMethodTable_assign _)
  rw [← setToMethodTable_methodTableToSet hvars]
  exact congrArg setToMethodTable hfix

/-- Fixed-point property (Step 2): for every method `mtable(C, m) = (xs, e)`,
`analyzeExpr P (inferMethodTable P) e ≤ inferMethodTable P C m`. -/
theorem analyzeExpr_le_inferMethodTable [Finite Var] [Finite Fld] [Finite Pos] [Fintype Cls]
    (P : FJProgram Var Cls Fld Mtd Pos) (hP : P.WellFormed)
    {C : Cls} {m : Mtd} {xs : List Var} {e : Expr Var Cls Fld Mtd Pos}
    (hmt : P.mtable C m = some (xs, e)) :
    analyzeExpr P (inferMethodTable P) e ≤ inferMethodTable P C m := by
  have hfix := inferMethodTable_fixed P
  have hm : m ∈ P.methods C := (hP.mtable_isSome_iff C m).mp (by simp [hmt])
  have h1 : analyzeExpr P (inferMethodTable P) e ≤
      methodTableBodyStep P (inferMethodTable P) C m := by
    simp only [methodTableBodyStep, hmt]
    exact le_pairJoin_right _ _
  have h2 : methodTableBodyStep P (inferMethodTable P) C m ≤
      methodTableStep P (inferMethodTable P) C m := by
    classical
    simp only [methodTableStep, methodTableSubStep, hm, ite_true]
    exact init_le_fold_pairJoin _ _ _
  rw [hfix] at h2
  exact le_trans h1 h2

/-- Fixed-point property (Step 3): `inferMethodTable P` is closed under the subclass relation. -/
theorem inferMethodTable_sub_le [Finite Var] [Finite Fld] [Finite Pos] [Fintype Cls]
    (P : FJProgram Var Cls Fld Mtd Pos)
    {C D : Cls} {m : Mtd} (hsub : P.Sub D C) (hm : m ∈ P.methods C) :
    inferMethodTable P D m ≤ inferMethodTable P C m := by
  have hfix := inferMethodTable_fixed P
  have h1 : inferMethodTable P D m ≤ methodTableBodyStep P (inferMethodTable P) D m := by
    simp only [methodTableBodyStep]
    cases P.mtable D m with
    | none => exact le_rfl
    | some p => exact le_pairJoin_left _ _
  have h2 : methodTableBodyStep P (inferMethodTable P) D m ≤
      methodTableStep P (inferMethodTable P) C m := by
    classical
    simp only [methodTableStep, methodTableSubStep, hm, ite_true]
    exact mem_le_fold_pairJoin (Var := Var) (Fld := Fld) (Pos := Pos)
      (Finset.univ.filter fun D' ↦ P.Sub D' C)
      (methodTableBodyStep P (inferMethodTable P) C m)
      (fun D' ↦ methodTableBodyStep P (inferMethodTable P) D' m)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ D, hsub⟩)
  rw [hfix] at h2
  exact le_trans h1 h2

/-- Leastness principle for `inferMethodTable P`: any constraint-only method table `T` closed
under `methodTableStep P` bounds `inferMethodTable P`. -/
theorem inferMethodTable_le [Finite Var] [Finite Fld] [Finite Pos] [Fintype Cls]
    (P : FJProgram Var Cls Fld Mtd Pos) {T : AbstractMethodTable Var Cls Fld Mtd Pos}
    (hvars : ∀ C m x, (T C m).1.assign x = {Atom.ofVar x})
    (hstep : methodTableStep P T ≤ T) :
    inferMethodTable P ≤ T := by
  have hsub : (methodTableSetHom P).lfp ⊆ methodTableToSet T := by
    refine OrderHom.lfp_le (methodTableSetHom P) ?_
    change methodTableToSet (methodTableStep P (setToMethodTable (methodTableToSet T))) ⊆
      methodTableToSet T
    rw [setToMethodTable_methodTableToSet hvars]
    exact methodTableToSet_mono hstep
  have hle := setToMethodTable_mono hsub
  rwa [setToMethodTable_methodTableToSet hvars] at hle

lemma methodTableBodyStep_apply (P : FJProgram Var Cls Fld Mtd Pos)
    (T : AbstractMethodTable Var Cls Fld Mtd Pos) (C : Cls) (m : Mtd) :
    methodTableBodyStep P T C m =
      match P.mtable C m with
      | none => T C m
      | some (_, e) => pairJoin (T C m) (analyzeExpr P T e) := by rfl

lemma methodTableStep_eq [Fintype Cls] (P : FJProgram Var Cls Fld Mtd Pos)
    (T : AbstractMethodTable Var Cls Fld Mtd Pos) :
    methodTableStep P T = methodTableSubStep P (methodTableBodyStep P T) := by rfl

@[simp]
lemma iterMethodTable_zero [Fintype Cls] (P : FJProgram Var Cls Fld Mtd Pos) :
    iterMethodTable P 0 = initMethodTable := by rfl

@[simp]
lemma iterMethodTable_succ [Fintype Cls] (P : FJProgram Var Cls Fld Mtd Pos) (n : ℕ) :
    iterMethodTable P (n + 1) = methodTableStep P (iterMethodTable P n) := by rfl

/-! ### Phase 2: Class Table Fixed-Point Computation (Steps (a)–(d), `main.tex:808-814`) -/

/-- Monotone field-typing update operator for Steps (b)–(c) (`main.tex:811-812`) with initial
field typing `initF`. -/
noncomputable def classTableFieldStepHom [Finite Var] [Finite Fld] [Finite Pos] [Fintype Cls]
    (P : FJProgram Var Cls Fld Mtd Pos)
    (initF : FieldEnv (Region Pos) Fld (allFlds Fld Pos)) :
    FieldEnv (Region Pos) Fld (allFlds Fld Pos) →o
      FieldEnv (Region Pos) Fld (allFlds Fld Pos) where
  toFun F :=
    initF ⊔ F ⊔
      ⨆ (C : Cls) (m : Mtd) (r : Region Pos)
        (ss : { ss : List (Region Pos) // ss.length = (P.args C m).length }),
        (evalTransform (allFlds Fld Pos) (inferMethodTable P C m).1
          ⟨methodRegionEnv P.thisVar r (P.args C m) ss.1, F⟩).fpart
  monotone' F₁ F₂ hF := by
    refine sup_le_sup (sup_le_sup_left hF initF) ?_
    refine iSup_mono fun C ↦ iSup_mono fun m ↦ iSup_mono fun r ↦ iSup_mono fun ss ↦ ?_
    have henv : (⟨methodRegionEnv P.thisVar r (P.args C m) ss.1, F₁⟩ :
        Env Var (Region Pos) Fld (allFlds Fld Pos)) ≤
        ⟨methodRegionEnv P.thisVar r (P.args C m) ss.1, F₂⟩ :=
      ⟨fun _ ↦ Set.Subset.rfl, hF⟩
    exact (evalTransform_mono (allFlds Fld Pos) le_rfl henv).2

/-- Least fixed-point field typing `F*` computed from `inferMethodTable P` and `initF`. -/
noncomputable def inferClassTableField [Finite Var] [Finite Fld] [Finite Pos] [Fintype Cls]
    (P : FJProgram Var Cls Fld Mtd Pos)
    (initF : FieldEnv (Region Pos) Fld (allFlds Fld Pos)) :
    FieldEnv (Region Pos) Fld (allFlds Fld Pos) :=
  (classTableFieldStepHom P initF).lfp

/-- Exact `n`-step iteration of Steps (a)–(d) (`main.tex:810-813`) on the field typing. -/
noncomputable def iterClassTableField [Finite Var] [Finite Fld] [Finite Pos] [Fintype Cls]
    (P : FJProgram Var Cls Fld Mtd Pos)
    (initF : FieldEnv (Region Pos) Fld (allFlds Fld Pos)) (n : ℕ) :
    FieldEnv (Region Pos) Fld (allFlds Fld Pos) :=
  ((classTableFieldStepHom P initF)^[n]) ⊥

private def allFieldToSet {Fld Pos : Type*}
    (F : FieldEnv (Region Pos) Fld (allFlds Fld Pos)) :
    Set (Region Pos × Fld × Region Pos) :=
  { t | t.2.2 ∈ F.val t.1 t.2.1 trivial }

private def setToAllField {Fld Pos : Type*}
    (S : Set (Region Pos × Fld × Region Pos)) :
    FieldEnv (Region Pos) Fld (allFlds Fld Pos) where
  val r f _ := { s | (r, f, s) ∈ S }

private lemma setToAllField_allFieldToSet {Fld Pos : Type*}
    (F : FieldEnv (Region Pos) Fld (allFlds Fld Pos)) :
    setToAllField (allFieldToSet F) = F := by
  ext r f hf s
  rfl

private noncomputable def setClassTableFieldHom [Finite Var] [Finite Fld] [Finite Pos] [Fintype Cls]
    (P : FJProgram Var Cls Fld Mtd Pos)
    (initF : FieldEnv (Region Pos) Fld (allFlds Fld Pos)) :
    Set (Region Pos × Fld × Region Pos) →o Set (Region Pos × Fld × Region Pos) where
  toFun S := allFieldToSet (classTableFieldStepHom P initF (setToAllField S))
  monotone' _ _ h := by
    rintro ⟨r, f, s⟩ hs
    exact (classTableFieldStepHom P initF).monotone (fun _ _ _ _ hm ↦ h hm) r f trivial hs

private lemma setToAllField_iterate [Finite Var] [Finite Fld] [Finite Pos] [Fintype Cls]
    (P : FJProgram Var Cls Fld Mtd Pos)
    (initF : FieldEnv (Region Pos) Fld (allFlds Fld Pos)) :
    ∀ n : ℕ, setToAllField (((setClassTableFieldHom P initF)^[n]) ∅) =
      iterClassTableField P initF n
  | 0 => by
    ext r f hf s
    simp [setToAllField, iterClassTableField]
  | n + 1 => by
    rw [Function.iterate_succ_apply', iterClassTableField, Function.iterate_succ_apply']
    change setToAllField
      (allFieldToSet (classTableFieldStepHom P initF
        (setToAllField (((setClassTableFieldHom P initF)^[n]) ∅)))) = _
    rw [setToAllField_allFieldToSet, setToAllField_iterate P initF n]
    rfl

/-- Finite-step convergence of Steps (a)–(d) (`main.tex:808-814`): over finite `Fld` and `Pos`,
iterating the field-typing update reaches `inferClassTableField P initF` in finitely many steps
(via `CslibFrontier.Foundations.Order.FiniteFixedPoint`). -/
theorem iterClassTableField_eq_inferClassTableField
    [Finite Var] [Finite Fld] [Finite Pos] [Fintype Cls]
    (P : FJProgram Var Cls Fld Mtd Pos)
    (initF : FieldEnv (Region Pos) Fld (allFlds Fld Pos)) :
    ∃ N : ℕ, iterClassTableField P initF N = inferClassTableField P initF := by
  classical
  have : Fintype (Region Pos × Fld × Region Pos) := Fintype.ofFinite _
  refine ⟨Fintype.card (Region Pos × Fld × Region Pos), ?_⟩
  apply le_antisymm
  · exact OrderHom.iterate_bot_le_lfp (classTableFieldStepHom P initF) _
  · have hcard :
        ((setClassTableFieldHom P initF)^[Fintype.card (Region Pos × Fld × Region Pos)]) ∅ =
          (setClassTableFieldHom P initF).lfp :=
      OrderHom.iterate_card_bot_eq_lfp (setClassTableFieldHom P initF)
    have hfixS := OrderHom.map_lfp (setClassTableFieldHom P initF)
    rw [← hcard] at hfixS
    have hcongr := congrArg setToAllField hfixS
    rw [setToAllField_iterate] at hcongr
    change setToAllField
      (allFieldToSet (classTableFieldStepHom P initF
        (setToAllField (((setClassTableFieldHom P initF)^[_]) ∅)))) = _ at hcongr
    rw [setToAllField_allFieldToSet, setToAllField_iterate] at hcongr
    exact OrderHom.lfp_le _ hcongr.le

/-- Inferred region class table `(F, M)` parameterized by the initial field typing `initF`. -/
noncomputable def inferClassTableWithInit [Finite Var] [Finite Fld] [Finite Pos] [Fintype Cls]
    (P : FJProgram Var Cls Fld Mtd Pos)
    (initF : FieldEnv (Region Pos) Fld (allFlds Fld Pos)) : ClassTable Cls Fld Mtd Pos :=
  let Fstar := inferClassTableField P initF
  { F := fun _ r f ↦ Fstar.val r f trivial
    M := fun C r m ss ↦
      evalTerm (allFlds Fld Pos) ⟨methodRegionEnv P.thisVar r (P.args C m) ss, Fstar⟩
        (inferMethodTable P C m).2 }

lemma inferClassTableWithInit_F [Finite Var] [Finite Fld] [Finite Pos] [Fintype Cls]
    (P : FJProgram Var Cls Fld Mtd Pos)
    (initF : FieldEnv (Region Pos) Fld (allFlds Fld Pos)) (C : Cls) (r : Region Pos) (f : Fld) :
    (inferClassTableWithInit P initF).F C r f =
      (inferClassTableField P initF).val r f (mem_allFlds r f) := by
  rfl

lemma inferClassTableWithInit_M [Finite Var] [Finite Fld] [Finite Pos] [Fintype Cls]
    (P : FJProgram Var Cls Fld Mtd Pos)
    (initF : FieldEnv (Region Pos) Fld (allFlds Fld Pos)) (C : Cls) (r : Region Pos) (m : Mtd)
    (ss : List (Region Pos)) :
    (inferClassTableWithInit P initF).M C r m ss =
      evalTerm (allFlds Fld Pos)
        ⟨methodRegionEnv P.thisVar r (P.args C m) ss, inferClassTableField P initF⟩
        (inferMethodTable P C m).2 := by
  rfl

lemma inferClassTableField_le [Finite Var] [Finite Fld] [Finite Pos] [Fintype Cls]
    (P : FJProgram Var Cls Fld Mtd Pos)
    (initF F : FieldEnv (Region Pos) Fld (allFlds Fld Pos))
    (hinit : initF ≤ F)
    (hstep : ∀ C m r (ss : List (Region Pos)), ss.length = (P.args C m).length →
      (evalTransform (allFlds Fld Pos) (inferMethodTable P C m).1
        ⟨methodRegionEnv P.thisVar r (P.args C m) ss, F⟩).fpart ≤ F) :
    inferClassTableField P initF ≤ F := by
  refine OrderHom.lfp_le (classTableFieldStepHom P initF) ?_
  refine sup_le (sup_le hinit le_rfl) ?_
  refine iSup_le fun C ↦ iSup_le fun m ↦ iSup_le fun r ↦ iSup_le fun ss ↦ ?_
  exact hstep C m r ss.1 ss.2

/-- Inferred class table with empty initial field typing `F₀ = ⊥` (exact Step (a) of
`main.tex:810`, sufficient for Part 1 Figure 2 well-typedness). -/
noncomputable def inferClassTableZero [Finite Var] [Finite Fld] [Finite Pos] [Fintype Cls]
    (P : FJProgram Var Cls Fld Mtd Pos) :
    ClassTable Cls Fld Mtd Pos :=
  inferClassTableWithInit P ⊥

lemma inferClassTableZero_eq [Finite Var] [Finite Fld] [Finite Pos] [Fintype Cls]
    (P : FJProgram Var Cls Fld Mtd Pos) :
    inferClassTableZero P = inferClassTableWithInit P ⊥ := by
  rfl

/-- Inferred class table with null-initialized field typing `F₀(r, f) = {Null}`
(giving both Figure 2 well-typedness and operational soundness in Theorem 3). -/
noncomputable def inferClassTable [Finite Var] [Finite Fld] [Finite Pos] [Fintype Cls]
    (P : FJProgram Var Cls Fld Mtd Pos) :
    ClassTable Cls Fld Mtd Pos :=
  inferClassTableWithInit P (nullInitFieldEnv Fld Pos)

lemma inferClassTable_eq [Finite Var] [Finite Fld] [Finite Pos] [Fintype Cls]
    (P : FJProgram Var Cls Fld Mtd Pos) :
    inferClassTable P = inferClassTableWithInit P (nullInitFieldEnv Fld Pos) := by
  rfl

lemma initF_le_inferClassTableField [Finite Var] [Finite Fld] [Finite Pos] [Fintype Cls]
    (P : FJProgram Var Cls Fld Mtd Pos)
    (initF : FieldEnv (Region Pos) Fld (allFlds Fld Pos)) :
    initF ≤ inferClassTableField P initF := by
  have hfix : classTableFieldStepHom P initF (inferClassTableField P initF) =
      inferClassTableField P initF := OrderHom.map_lfp _
  rw [← hfix]
  exact le_trans le_sup_left le_sup_left

lemma evalTransform_method_fpart_le [Finite Var] [Finite Fld] [Finite Pos] [Fintype Cls]
    (P : FJProgram Var Cls Fld Mtd Pos)
    (initF : FieldEnv (Region Pos) Fld (allFlds Fld Pos))
    (C : Cls) (m : Mtd) (r : Region Pos) (ss : List (Region Pos))
    (hlen : ss.length = (P.args C m).length) :
    (evalTransform (allFlds Fld Pos) (inferMethodTable P C m).1
      ⟨methodRegionEnv P.thisVar r (P.args C m) ss, inferClassTableField P initF⟩).fpart ≤
      inferClassTableField P initF := by
  have hfix : classTableFieldStepHom P initF (inferClassTableField P initF) =
      inferClassTableField P initF := OrderHom.map_lfp _
  calc
    (evalTransform (allFlds Fld Pos) (inferMethodTable P C m).1
        ⟨methodRegionEnv P.thisVar r (P.args C m) ss, inferClassTableField P initF⟩).fpart
        ≤ ⨆ (C' : Cls) (m' : Mtd) (r' : Region Pos)
            (ss' : { ss : List (Region Pos) // ss.length = (P.args C' m').length }),
            (evalTransform (allFlds Fld Pos) (inferMethodTable P C' m').1
              ⟨methodRegionEnv P.thisVar r' (P.args C' m') ss'.1,
                inferClassTableField P initF⟩).fpart := by
      refine le_trans ?_ (le_iSup _ C)
      refine le_trans ?_ (le_iSup _ m)
      refine le_trans ?_ (le_iSup _ r)
      exact le_iSup (fun ss' : { ss : List (Region Pos) // ss.length = (P.args C m).length } ↦
        (evalTransform (allFlds Fld Pos) (inferMethodTable P C m).1
          ⟨methodRegionEnv P.thisVar r (P.args C m) ss'.1,
            inferClassTableField P initF⟩).fpart) ⟨ss, hlen⟩
    _ ≤ classTableFieldStepHom P initF (inferClassTableField P initF) := le_sup_right
    _ = inferClassTableField P initF := hfix

/-- The inferred class table is subtyping-well-formed for any `initF`. -/
theorem inferClassTableWithInit_subWellFormed [Finite Var] [Finite Fld] [Finite Pos] [Fintype Cls]
    (P : FJProgram Var Cls Fld Mtd Pos) (hP : P.WellFormed)
    (initF : FieldEnv (Region Pos) Fld (allFlds Fld Pos)) :
    (inferClassTableWithInit P initF).SubWellFormed P where
  field_sub_eq _ _ _ _ := rfl
  method_sub_le {C D} r m ss hsub hm := by
    simp only [inferClassTableWithInit]
    rw [hP.args_override hsub hm]
    exact evalTerm_mono (allFlds Fld Pos) le_rfl (inferMethodTable_sub_le P hsub hm).2

/-- The null-initialized inferred class table is fully well-formed (`SubWellFormed` and
`NullClosed`). -/
theorem inferClassTable_wellFormed [Finite Var] [Finite Fld] [Finite Pos] [Fintype Cls]
    (P : FJProgram Var Cls Fld Mtd Pos) (hP : P.WellFormed) :
    (inferClassTable P).WellFormed P := by
  rw [ClassTable.wellFormed_iff, ClassTable.nullClosed_iff]
  refine ⟨inferClassTableWithInit_subWellFormed P hP _, fun C r f _ ↦ ?_⟩
  exact initF_le_inferClassTableField P (nullInitFieldEnv Fld Pos) r f trivial (Set.mem_singleton _)

/-! ### Main Soundness Proof: Expression Analysis Implies Figure 2 Derivability -/

/-- Soundness of `analyzeExpr` with respect to Figure 2 (`fig:typing`): if `e` has valid call
arities and the field component of `σ(Γ, F*)` is bounded by `F*` where
`(σ, u) = analyzeExpr P T* e`, then `Γ ⊢_{F*, M*} e : u[(Γ, F*)]` is derivable. -/
theorem analyzeExpr_sound [Finite Var] [Finite Fld] [Finite Pos] [Fintype Cls]
    (P : FJProgram Var Cls Fld Mtd Pos) (hP : P.WellFormed)
    (initF : FieldEnv (Region Pos) Fld (allFlds Fld Pos))
    (e : Expr Var Cls Fld Mtd Pos) (harity : P.CallArityValid e) :
    ∀ (Γ : Var → Set (Region Pos)),
      (evalTransform (allFlds Fld Pos) (analyzeExpr P (inferMethodTable P) e).1
        ⟨Γ, inferClassTableField P initF⟩).fpart ≤ inferClassTableField P initF →
      RegionHasType (inferClassTableWithInit P initF) Γ e
        (evalTerm (allFlds Fld Pos) ⟨Γ, inferClassTableField P initF⟩
          (analyzeExpr P (inferMethodTable P) e).2) := by
  set Tstar := inferMethodTable P
  set Fstar := inferClassTableField P initF
  set ct := inferClassTableWithInit P initF
  induction e with
  | var x =>
    intro Γ _
    simpa [analyzeExpr] using RegionHasType.var (ct := ct) (Γ := Γ) (x := x)
  | null =>
    intro Γ _
    simpa [analyzeExpr] using RegionHasType.null (ct := ct) (Γ := Γ)
  | new ℓ C =>
    intro Γ _
    simpa [analyzeExpr] using RegionHasType.new (ct := ct) (Γ := Γ) (ℓ := ℓ) (C := C)
  | cast D e ih =>
    intro Γ hF
    exact RegionHasType.cast (ih (FJProgram.callArityValid_cast harity) Γ hF)
  | getField x C f =>
    intro Γ _
    have hEq : evalTerm (allFlds Fld Pos) ⟨Γ, Fstar⟩ {Atom.varField x f} =
        ⋃ r ∈ Γ x, ct.F C r f := by
      ext s
      simp only [evalTerm_singleton, evalAtom_varField, Env.lookupField_eq, Set.mem_iUnion,
        exists_prop, ct, inferClassTableWithInit]
      exact exists_congr fun r ↦ and_congr_right fun _ ↦ by
        rw [FieldEnv.lookup_of_mem Fstar (show f ∈ allFlds Fld Pos r from trivial)]
    rw [show (analyzeExpr P Tstar (.getField x C f)).2 = {Atom.varField x f} from rfl, hEq]
    exact RegionHasType.getField
  | setField x C f y =>
    intro Γ hF
    have hset : ∀ r ∈ Γ x, Γ y ⊆ ct.F C r f := by
      intro r hr s hs
      have hsub := evalTransform_fpart_constr_subset (allFlds Fld Pos)
        (AbstractTransform.singleConstr (NonemptyAtom.varField x f) {Atom.ofVar y})
        ⟨Γ, Fstar⟩ (NonemptyAtom.varField x f) (f := f) (show f ∈ allFlds Fld Pos r from trivial)
        (by simp) (by simpa using hr)
        (by simpa using mem_reachableFields_self (allFlds Fld Pos) r f ∅ _)
      have hmem : s ∈ (evalTransform (allFlds Fld Pos)
          (AbstractTransform.singleConstr (NonemptyAtom.varField x f) {Atom.ofVar y})
          ⟨Γ, Fstar⟩).fpart.val r f trivial :=
        hsub (by simpa using hs)
      exact hF r f trivial hmem
    simpa [analyzeExpr] using RegionHasType.setField (ct := ct) (C := C) (f := f) hset
  | ifEq x y e₁ e₂ ih₁ ih₂ =>
    intro Γ hF
    have h12 := FJProgram.callArityValid_ifEq harity
    have hF1 : (evalTransform (allFlds Fld Pos) (analyzeExpr P Tstar e₁).1 ⟨Γ, Fstar⟩).fpart ≤
        Fstar := by
      refine le_trans ?_ hF
      exact (evalTransform_mono (allFlds Fld Pos) (le_pairJoin_left _ _).1 le_rfl).2
    have hF2 : (evalTransform (allFlds Fld Pos) (analyzeExpr P Tstar e₂).1 ⟨Γ, Fstar⟩).fpart ≤
        Fstar := by
      refine le_trans ?_ hF
      exact (evalTransform_mono (allFlds Fld Pos) (le_pairJoin_right _ _).1 le_rfl).2
    have h1 := ih₁ h12.1 Γ hF1
    have h2 := ih₂ h12.2 Γ hF2
    have h1' : RegionHasType ct
        (updateVar (updateVar Γ x (Γ x ∩ Γ y)) y (Γ x ∩ Γ y)) e₁
        (evalTerm (allFlds Fld Pos) ⟨Γ, Fstar⟩ (analyzeExpr P Tstar e₁).2) := by
      refine RegionHasType.mono_env h1 (fun z ↦ ?_)
      by_cases hzy : z = y
      · subst hzy
        simp
      · simp only [updateVar_ne _ hzy]
        by_cases hzx : z = x
        · subst hzx
          simp
        · simp only [updateVar_ne _ hzx]
          exact Set.Subset.rfl
    have hEq : evalTerm (allFlds Fld Pos) ⟨Γ, Fstar⟩ (analyzeExpr P Tstar (.ifEq x y e₁ e₂)).2 =
        evalTerm (allFlds Fld Pos) ⟨Γ, Fstar⟩ (analyzeExpr P Tstar e₁).2 ∪
          evalTerm (allFlds Fld Pos) ⟨Γ, Fstar⟩ (analyzeExpr P Tstar e₂).2 :=
      evalTerm_union (allFlds Fld Pos) ⟨Γ, Fstar⟩ _ _
    rw [hEq]
    exact RegionHasType.ifEq h1' h2
  | letIn x e₁ e₂ ih₁ ih₂ =>
    intro Γ hF
    have h12 := FJProgram.callArityValid_letIn harity
    set p₁ := analyzeExpr P Tstar e₁
    set p₂ := analyzeExpr P Tstar e₂
    set θ := (AbstractTransform.singleAssign x p₁.2).comp p₁.1
    have hFcomp : (evalTransform (allFlds Fld Pos) (p₂.1.comp θ) ⟨Γ, Fstar⟩).fpart ≤ Fstar := by
      simpa [analyzeExpr, pairComp, evalTransform_dropVars_fpart] using hF
    have hchain : evalTransform (allFlds Fld Pos) p₂.1
        (evalTransform (allFlds Fld Pos) (AbstractTransform.singleAssign x p₁.2)
          (evalTransform (allFlds Fld Pos) p₁.1 ⟨Γ, Fstar⟩)) ≤
        evalTransform (allFlds Fld Pos) (p₂.1.comp θ) ⟨Γ, Fstar⟩ := by
      calc
        evalTransform (allFlds Fld Pos) p₂.1
            (evalTransform (allFlds Fld Pos) (AbstractTransform.singleAssign x p₁.2)
              (evalTransform (allFlds Fld Pos) p₁.1 ⟨Γ, Fstar⟩))
            ≤ evalTransform (allFlds Fld Pos) p₂.1
                (evalTransform (allFlds Fld Pos) θ ⟨Γ, Fstar⟩) :=
          evalTransform_mono (allFlds Fld Pos) le_rfl
            (evalTransform_comp_le (allFlds Fld Pos) _ _ _)
        _ ≤ evalTransform (allFlds Fld Pos) (p₂.1.comp θ) ⟨Γ, Fstar⟩ :=
          evalTransform_comp_le (allFlds Fld Pos) _ _ _
    have hp1_fpart_le : (evalTransform (allFlds Fld Pos) p₁.1 ⟨Γ, Fstar⟩).fpart ≤ Fstar := by
      calc
        (evalTransform (allFlds Fld Pos) p₁.1 ⟨Γ, Fstar⟩).fpart
            ≤ (evalTransform (allFlds Fld Pos) (AbstractTransform.singleAssign x p₁.2)
                (evalTransform (allFlds Fld Pos) p₁.1 ⟨Γ, Fstar⟩)).fpart :=
          env_fpart_le_evalTransform_fpart (allFlds Fld Pos) _ _
        _ ≤ (evalTransform (allFlds Fld Pos) p₂.1
                (evalTransform (allFlds Fld Pos) (AbstractTransform.singleAssign x p₁.2)
                  (evalTransform (allFlds Fld Pos) p₁.1 ⟨Γ, Fstar⟩))).fpart :=
          env_fpart_le_evalTransform_fpart (allFlds Fld Pos) _ _
        _ ≤ (evalTransform (allFlds Fld Pos) (p₂.1.comp θ) ⟨Γ, Fstar⟩).fpart := hchain.2
        _ ≤ Fstar := hFcomp
    have hp1_env : evalTransform (allFlds Fld Pos) p₁.1 ⟨Γ, Fstar⟩ = ⟨Γ, Fstar⟩ := by
      have hfEq : (evalTransform (allFlds Fld Pos) p₁.1 ⟨Γ, Fstar⟩).fpart = Fstar :=
        le_antisymm hp1_fpart_le
          (env_fpart_le_evalTransform_fpart (allFlds Fld Pos) p₁.1 ⟨Γ, Fstar⟩)
      ext z r
      · rw [evalTransform_vpart, hfEq, analyzeExpr_assign]
        simp
      · rw [hfEq]
    have h1 := ih₁ h12.1 Γ hp1_fpart_le
    set Γ' := updateVar Γ x (evalTerm (allFlds Fld Pos) ⟨Γ, Fstar⟩ p₁.2)
    have hsing_env :
        evalTransform (allFlds Fld Pos) (AbstractTransform.singleAssign x p₁.2) ⟨Γ, Fstar⟩ =
          ⟨Γ', Fstar⟩ := by
      have hfEq : (evalTransform (allFlds Fld Pos)
          (AbstractTransform.singleAssign x p₁.2) ⟨Γ, Fstar⟩).fpart = Fstar :=
        evalTransform_fpart_eq_of_constr_empty (allFlds Fld Pos) (fun _ ↦ by simp) ⟨Γ, Fstar⟩
      ext z r
      · rw [evalTransform_vpart, hfEq]
        by_cases hzx : z = x
        · subst hzx
          simp [Γ']
        · simp [Γ', hzx]
      · rw [hfEq]
    have hp2_fpart_le : (evalTransform (allFlds Fld Pos) p₂.1 ⟨Γ', Fstar⟩).fpart ≤ Fstar := by
      rw [hp1_env, hsing_env] at hchain
      exact le_trans hchain.2 hFcomp
    have h2 := ih₂ h12.2 Γ' hp2_fpart_le
    have hlet := RegionHasType.letIn h1 h2
    have hθ_assign : ∀ z, Γ' z ⊆ evalTerm (allFlds Fld Pos) ⟨Γ, Fstar⟩ (θ.assign z) := by
      have hsubst_id : ∀ u : Term Var (Region Pos) Fld, substTerm p₁.1 u = u :=
        substTerm_eq_self_of_assign_id (analyzeExpr_assign P Tstar e₁)
      intro z
      simp only [θ, AbstractTransform.comp_assign, AbstractTransform.singleAssign_assign, hsubst_id]
      by_cases hzx : z = x
      · subst hzx
        simp [Γ']
      · simp [Γ', hzx]
    refine RegionHasType.sub hlet ?_
    exact evalTerm_le_evalTerm_substTerm (allFlds Fld Pos) hθ_assign p₂.2
  | call x C m ys =>
    intro Γ _
    rcases FJProgram.callArityValid_call harity with ⟨hm, hyslen⟩
    have hmtSome : (P.mtable C m).isSome := (hP.mtable_isSome_iff C m).mpr hm
    rcases Option.isSome_iff_exists.mp hmtSome with ⟨⟨xs, body⟩, hmt⟩
    have hargsEq : P.args C m = xs := FJProgram.args_eq_of_mtable hmt
    have hnodup := hP.args_nodup C m xs body hmt
    refine RegionHasType.sub RegionHasType.call ?_
    intro r' hr'
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop] at hr'
    rcases hr' with ⟨r, hr, ss, hss, hmem⟩
    have hsslen : ss.length = xs.length := (List.Forall₂.length_eq hss).trans (hargsEq ▸ hyslen)
    set θc : AbstractTransform Var (Region Pos) Fld :=
      callBindTransform P.thisVar x (P.args C m) ys
    have hV : ∀ z, methodRegionEnv P.thisVar r (P.args C m) ss z ⊆
        evalTerm (allFlds Fld Pos) ⟨Γ, Fstar⟩ (θc.assign z) := by
      intro z
      by_cases hzthis : z = P.thisVar
      · subst hzthis
        simp only [methodRegionEnv_this, θc, callBindTransform_assign_this,
          evalTerm_singleton, evalAtom_ofVar]
        exact Set.singleton_subset_iff.mpr hr
      · rw [hargsEq]
        rw [methodRegionEnv_ne hzthis]
        by_cases hzx : z ∈ xs
        · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hzx
          rw [bindVars_getElem (fun _ ↦ (∅ : Set (Region Pos))) xs
            (ss.map fun s ↦ ({s} : Set (Region Pos))) hnodup.1 (by simp [hsslen]) i hi,
            List.getElem_map]
          have harg := callBindTransform_assign_arg (Fld := Fld) (Pos := Pos) (x := x)
            hnodup.1 hnodup.2 (hargsEq ▸ hyslen) i hi
          simp only [θc, hargsEq, harg, evalTerm_singleton, evalAtom_ofVar]
          have hpair := (List.forall₂_iff_get.mp hss).2 i (by rw [hsslen]; exact hi)
            (by rw [hargsEq] at hyslen; omega)
          exact Set.singleton_subset_iff.mpr hpair
        · rw [bindVars_not_mem _ xs _ hzx]
          exact Set.empty_subset _
    exact evalTerm_le_evalTerm_substTerm (allFlds Fld Pos) hV (Tstar C m).2 hmem

/-- **Theorem 3, Part 1 (Correctness of type inference, `main.tex:822-825`)** for arbitrary initial
field typing `initF`: every well-formed FJ program `P` is well-typed with respect to the class
table `inferClassTableWithInit P initF`. -/
theorem typeInference_wellTyped_withInit [Finite Var] [Finite Fld] [Finite Pos] [Fintype Cls]
    (P : FJProgram Var Cls Fld Mtd Pos) (hP : P.WellFormed)
    (initF : FieldEnv (Region Pos) Fld (allFlds Fld Pos)) :
    P.RegionWellTyped (inferClassTableWithInit P initF) := by
  rw [FJProgram.regionWellTyped_iff]
  intro C r m ss xs e hmt hlen
  have hargsEq : P.args C m = xs := FJProgram.args_eq_of_mtable hmt
  have hle := analyzeExpr_le_inferMethodTable P hP hmt
  have hF : (evalTransform (allFlds Fld Pos) (analyzeExpr P (inferMethodTable P) e).1
      ⟨methodRegionEnv P.thisVar r xs ss, inferClassTableField P initF⟩).fpart ≤
      inferClassTableField P initF := by
    calc
      (evalTransform (allFlds Fld Pos) (analyzeExpr P (inferMethodTable P) e).1
          ⟨methodRegionEnv P.thisVar r xs ss, inferClassTableField P initF⟩).fpart
          ≤ (evalTransform (allFlds Fld Pos) (inferMethodTable P C m).1
              ⟨methodRegionEnv P.thisVar r xs ss, inferClassTableField P initF⟩).fpart :=
        (evalTransform_mono (allFlds Fld Pos) hle.1 le_rfl).2
      _ ≤ inferClassTableField P initF := by
        rw [← hargsEq]
        exact evalTransform_method_fpart_le P initF C m r ss (hargsEq.symm ▸ hlen)
  have hreg := analyzeExpr_sound P hP initF e (hP.body_call_arity C m xs e hmt)
    (methodRegionEnv P.thisVar r xs ss) hF
  refine RegionHasType.sub hreg ?_
  simp only [inferClassTableWithInit, hargsEq]
  exact evalTerm_mono (allFlds Fld Pos) le_rfl hle.2

/-- **Theorem 3, Part 1 (Zero-initialized variant, `main.tex:810, 823`)**: `P` is well-typed
with respect to `inferClassTableZero P` (starting from empty field typing `F₀ = ⊥`). -/
theorem typeInference_wellTyped_zeroInit [Finite Var] [Finite Fld] [Finite Pos] [Fintype Cls]
    (P : FJProgram Var Cls Fld Mtd Pos) (hP : P.WellFormed) :
    P.RegionWellTyped (inferClassTableZero P) :=
  typeInference_wellTyped_withInit P hP ⊥

/-- **Theorem 3, Part 1 (Null-initialized variant, `main.tex:823`)**: `P` is well-typed with
respect to the well-formed class table `inferClassTable P`. -/
theorem typeInference_wellTyped [Finite Var] [Finite Fld] [Finite Pos] [Fintype Cls]
    (P : FJProgram Var Cls Fld Mtd Pos) (hP : P.WellFormed) :
    P.RegionWellTyped (inferClassTable P) :=
  typeInference_wellTyped_withInit P hP (nullInitFieldEnv Fld Pos)

/-- **Theorem 3, Part 2 (Operational correctness of type inference, `main.tex:822-825`)**:
let `P` be a well-formed, class-well-typed FJ program and `(F, M) = inferClassTable P`.
For any `C, r, m, s̄` and any well-typed heap and stack with `x : r` and `ȳ : s̄`, if
`x^C.m(ȳ)` evaluates to a value `v`, then `v` resides in some region in `M(C, r, m, s̄)`.
Proved unconditionally under standard Lean axioms. -/
theorem typeInference_sound [Finite Var] [Finite Fld] [Finite Pos] [Fintype Cls]
    {P : FJProgram Var Cls Fld Mtd Pos} {ft : FJClassTypes Cls Fld Mtd}
    (hP : P.WellFormed) (hCT : P.ClassWellTyped ft)
    {H H' : Heap Cls Fld Pos} {ρ : Stack Var} {Δ : Var → Cls}
    {x : Var} {C : Cls} {m : Mtd} {ys : List Var}
    {r : Region Pos} {ss : List (Region Pos)} {v : Val}
    (hfj : FJExprHasType P ft Δ (.call x C m ys) (ft.retType C m))
    (hHC : HeapClassWellTyped P ft H)
    (hρC : StackClassWellTyped P H Δ ρ (Expr.call x C m ys : Expr Var Cls Fld Mtd Pos).freeVars)
    (hHR : HeapRegionWellTyped P (inferClassTable P) H)
    (hr : InRegion H (ρ x) r)
    (hss : List.Forall₂ (fun s y ↦ InRegion H (ρ y) s) ss ys)
    (heval : Eval P H ρ (.call x C m ys) H' v) :
    ∃ r' ∈ (inferClassTable P).M C r m ss, InRegion H' v r' :=
  region_type_soundness_call hP hCT (inferClassTable_wellFormed P hP)
    (typeInference_wellTyped P hP) hfj hHC hρC hHR hr hss heval

end FixedPointConstruction

end Papers.arxiv_2209_02147

end
