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

public import Mathlib.Data.Fintype.Basic
public import Papers.arxiv_2209_02147.TypeInference

import Mathlib.Data.Finset.Basic
import Mathlib.Data.Set.Lattice.Indexed

/-!
# Compiling Counterexamples to Literal Section 4.2 Variable Scoping

This module provides `sorry`-free disproofs under standard Lean axioms (with full
`FJProgram.WellFormed` and `FJProgram.ClassWellTyped` proofs) showing why variable-assignment
scoping (`AbstractTransform.dropVars` at `let` and method-call boundaries in `TypeInference.lean`)
is mathematically necessary for Theorem 3 (`main.tex:822-825`) of Ulrich Schöpp and Chuangjie Xu,
*Inferring Region Types via an Abstract Notion of Environment Transformation* (`arXiv:2209.02147`):

1. **Method-call variable leakage (`main.tex:795`)**: on the shadowing-free, cast-free, field-free,
   null-free, recursion-free FJ program `Node.id() { this }; Node.f(a) { let u = a^Node.id() in
   this }`, the literal fixed point `iterMethodTableRaw` stabilizes at iteration 2 and yields
   `M(Node, r₁, f, [r₂]) = {r₂}`, failing both Figure 2 well-typedness and operational soundness.
2. **Nested `let`-shadowing leakage (`main.tex:789`)**: on `let y = new^{p₁} Node in let x =
   (let y = new^{p₂} Node in y) in y`, the literal analysis infers `{CreatedAt p₂}`, failing both
   Figure 2 well-typedness and operational soundness.
3. **Proof-sketch reverse inclusion (`main.tex:829`)**: `Γ ⊢ e : R → R ⊆ Type(⟦e⟧(Γ))` fails by
   subsumption `[sub]`.

## Main results

- `Papers.arxiv_2209_02147.callLeak_iterRaw_stabilizes`,
  `Papers.arxiv_2209_02147.callLeak_literal_M_eq`
- `Papers.arxiv_2209_02147.literal_inference_not_wellTyped_methodCall`,
  `Papers.arxiv_2209_02147.literal_inference_not_sound_methodCall`
- `Papers.arxiv_2209_02147.letLeak_literal_M_eq`,
  `Papers.arxiv_2209_02147.literal_inference_not_wellTyped_letShadow`,
  `Papers.arxiv_2209_02147.literal_inference_not_sound_letShadow`
- `Papers.arxiv_2209_02147.proofSketch_reverseInclusion_false`
-/

public section

namespace Papers.arxiv_2209_02147

/-! ### Counterexample 1: Method-Call Variable Leakage (`main.tex:795`) -/

/-- Variables `{this, a, u}` for Counterexample 1. -/
inductive CallLeakVar
  | vThis | va | vu
  deriving DecidableEq

/-- Classes `{Object, NullType, Node}` for Counterexample 1. -/
inductive CallLeakCls
  | cObj | cNull | cNode
  deriving DecidableEq

/-- Methods `{id, f}` for Counterexample 1. -/
inductive CallLeakMtd
  | mId | mf
  deriving DecidableEq

/-- Allocation labels `{p₁, p₂}` for Counterexample 1. -/
inductive CallLeakPos
  | p1 | p2
  deriving DecidableEq

instance : Fintype CallLeakVar where
  elems := {.vThis, .va, .vu}
  complete x := by cases x <;> decide

instance : Fintype CallLeakCls where
  elems := {.cObj, .cNull, .cNode}
  complete c := by cases c <;> decide

instance : Fintype CallLeakPos where
  elems := {.p1, .p2}
  complete p := by cases p <;> decide

/-- Body of `Node.f(a)`: `let u = a^Node.id() in this`. -/
def callLeakFBody : Expr CallLeakVar CallLeakCls Empty CallLeakMtd CallLeakPos :=
  .letIn .vu (.call .va .cNode .mId []) (.var .vThis)

/-- Shadowing-free, cast-free, field-free, null-free, recursion-free FJ program
`Node.id() { this }; Node.f(a) { let u = a^Node.id() in this }`. -/
def callLeakProg : FJProgram CallLeakVar CallLeakCls Empty CallLeakMtd CallLeakPos where
  object := .cObj
  nullType := .cNull
  thisVar := .vThis
  immSub C D := (C = .cNode ∧ D = .cObj) ∨ (C = .cNull ∧ D = .cNode)
  fields _ := ∅
  methods
    | .cObj => ∅
    | .cNode => {.mId, .mf}
    | .cNull => {.mId, .mf}
  mtable
    | .cNode, .mId | .cNull, .mId => some ([], .var .vThis)
    | .cNode, .mf | .cNull, .mf => some ([.va], callLeakFBody)
    | _, _ => none

/-- Standard FJ class signatures for `callLeakProg`. -/
def callLeakClassTypes : FJClassTypes CallLeakCls Empty CallLeakMtd where
  fieldType _ f := f.elim
  paramTypes
    | _, .mId => []
    | _, .mf => [.cNode]
  retType _ _ := .cNode

private lemma callLeak_sub_iff {C D : CallLeakCls} :
    callLeakProg.Sub C D ↔ C = D ∨ D = .cObj ∨ C = .cNull := by
  rw [FJProgram.sub_iff]
  constructor
  · intro h
    induction h with
    | refl => exact Or.inl rfl
    | @tail B E _ hstep ih =>
      rcases hstep with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl rfl)
      · rcases ih with rfl | h1 | rfl
        · exact Or.inr (Or.inr rfl)
        · cases h1
        · exact Or.inr (Or.inr rfl)
  · rintro (rfl | rfl | rfl)
    · exact Relation.ReflTransGen.refl
    · cases C with
      | cObj => exact Relation.ReflTransGen.refl
      | cNode => exact Relation.ReflTransGen.single (Or.inl ⟨rfl, rfl⟩)
      | cNull =>
        exact Relation.ReflTransGen.trans
          (Relation.ReflTransGen.single (Or.inr ⟨rfl, rfl⟩))
          (Relation.ReflTransGen.single (Or.inl ⟨rfl, rfl⟩))
    · cases D with
      | cNull => exact Relation.ReflTransGen.refl
      | cNode => exact Relation.ReflTransGen.single (Or.inr ⟨rfl, rfl⟩)
      | cObj =>
        exact Relation.ReflTransGen.trans
          (Relation.ReflTransGen.single (Or.inr ⟨rfl, rfl⟩))
          (Relation.ReflTransGen.single (Or.inl ⟨rfl, rfl⟩))

/-- `callLeakProg` is a well-formed FJ program. -/
theorem callLeakProg_wellFormed : callLeakProg.WellFormed where
  sub_object C := callLeak_sub_iff.mpr (Or.inr (Or.inl rfl))
  nullType_sub C := callLeak_sub_iff.mpr (Or.inr (Or.inr rfl))
  fields_mono _ := Finset.empty_subset _
  methods_mono {C D} hsub := by
    rw [callLeak_sub_iff] at hsub
    rcases hsub with rfl | rfl | rfl
    · exact Finset.Subset.refl _
    · exact Finset.empty_subset _
    · cases C <;> decide
  mtable_isSome_iff C m := by cases C <;> cases m <;> decide
  args_override {C D m} hsub hm := by
    rw [callLeak_sub_iff] at hsub
    cases C <;> cases D <;> cases m
    all_goals
      first
      | rfl
      | (rw [FJProgram.args_eq_of_mtable rfl, FJProgram.args_eq_of_mtable rfl])
      | (exfalso; simp [callLeakProg] at hsub hm)
  args_nodup C m xs e hmt := by
    cases C <;> cases m <;> cases hmt
    all_goals simp [callLeakProg]
  body_closed C m xs e hmt := by
    cases C <;> cases m <;> cases hmt
    all_goals
      intro v hv
      simp [callLeakFBody, callLeakProg] at hv ⊢
      tauto
  body_noNullType C m xs e hmt := by
    cases C <;> cases m <;> cases hmt
    all_goals simp [callLeakFBody, Expr.noNullType_letIn]
  body_call_arity C m xs e hmt := by
    have hargsId : callLeakProg.args .cNode .mId = [] := FJProgram.args_eq_of_mtable rfl
    cases C <;> cases m <;> cases hmt
    case cNode.mId | cNull.mId => exact FJProgram.callArityValid_var _ _
    case cNode.mf | cNull.mf =>
      rw [callLeakFBody, FJProgram.callArityValid_letIn_iff, FJProgram.callArityValid_call_iff,
        hargsId]
      exact ⟨⟨by decide, rfl⟩, FJProgram.callArityValid_var _ _⟩

/-- `callLeakProg` is standard FJ class-well-typed. -/
theorem callLeakProg_classWellTyped : callLeakProg.ClassWellTyped callLeakClassTypes where
  fieldType_sub _ hf := by simp [callLeakProg] at hf
  paramTypes_sub {C D m} _ _ := by cases m <;> rfl
  retType_sub _ _ := callLeakProg.sub_refl _
  paramTypes_length C m xs e hmt := by
    cases C <;> cases m <;> cases hmt
    all_goals rfl
  method_body_typed C m xs e hmt := by
    have hbindVa : bindVars (fun _ ↦ CallLeakCls.cObj) [CallLeakVar.va] [CallLeakCls.cNode]
        CallLeakVar.va = CallLeakCls.cNode :=
      bindVars_getElem _ [CallLeakVar.va] [CallLeakCls.cNode] (by simp) rfl 0 (by simp)
    cases C <;> cases m <;> cases hmt
    case cNode.mId =>
      refine ⟨.cNode, ?_, callLeakProg.sub_refl _⟩
      have hvar := FJExprHasType.var (P := callLeakProg) (ft := callLeakClassTypes)
        (Δ := updateVar (bindVars (fun _ ↦ .cObj) [] (callLeakClassTypes.paramTypes .cNode .mId))
          callLeakProg.thisVar .cNode) (x := .vThis)
      simpa [callLeakProg] using hvar
    case cNull.mId =>
      refine ⟨.cNull, ?_, callLeak_sub_iff.mpr (Or.inr (Or.inr rfl))⟩
      have hvar := FJExprHasType.var (P := callLeakProg) (ft := callLeakClassTypes)
        (Δ := updateVar (bindVars (fun _ ↦ .cObj) [] (callLeakClassTypes.paramTypes .cNull .mId))
          callLeakProg.thisVar .cNull) (x := .vThis)
      simpa [callLeakProg] using hvar
    case cNode.mf =>
      refine ⟨.cNode, ?_, callLeakProg.sub_refl _⟩
      have hva : updateVar (bindVars (fun _ ↦ callLeakProg.object) [.va]
          (callLeakClassTypes.paramTypes .cNode .mf)) callLeakProg.thisVar .cNode .va = .cNode := by
        rw [show callLeakProg.thisVar = .vThis from rfl,
          updateVar_ne _ (by decide : CallLeakVar.va ≠ .vThis)]
        exact hbindVa
      refine FJExprHasType.letIn
        (FJExprHasType.call (by rw [hva]; exact callLeakProg.sub_refl _)
          (by decide) List.Forall₂.nil) ?_
      have hvar := FJExprHasType.var (P := callLeakProg) (ft := callLeakClassTypes)
        (Δ := updateVar (updateVar (bindVars (fun _ ↦ .cObj) [.va]
          (callLeakClassTypes.paramTypes .cNode .mf)) callLeakProg.thisVar .cNode)
          .vu (callLeakClassTypes.retType .cNode .mId)) (x := .vThis)
      simpa [callLeakProg, updateVar_ne _ (by decide : CallLeakVar.vThis ≠ .vu)] using hvar
    case cNull.mf =>
      refine ⟨.cNull, ?_, callLeak_sub_iff.mpr (Or.inr (Or.inr rfl))⟩
      have hva : updateVar (bindVars (fun _ ↦ callLeakProg.object) [.va]
          (callLeakClassTypes.paramTypes .cNull .mf)) callLeakProg.thisVar .cNull .va = .cNode := by
        rw [show callLeakProg.thisVar = .vThis from rfl,
          updateVar_ne _ (by decide : CallLeakVar.va ≠ .vThis)]
        exact hbindVa
      refine FJExprHasType.letIn
        (FJExprHasType.call (by rw [hva]; exact callLeakProg.sub_refl _)
          (by decide) List.Forall₂.nil) ?_
      have hvar := FJExprHasType.var (P := callLeakProg) (ft := callLeakClassTypes)
        (Δ := updateVar (updateVar (bindVars (fun _ ↦ .cObj) [.va]
          (callLeakClassTypes.paramTypes .cNull .mf)) callLeakProg.thisVar .cNull)
          .vu (callLeakClassTypes.retType .cNode .mId)) (x := .vThis)
      simpa [callLeakProg, updateVar_ne _ (by decide : CallLeakVar.vThis ≠ .vu)] using hvar

private lemma callLeak_sub_node_iff (D : CallLeakCls) :
    callLeakProg.Sub D .cNode ↔ D = .cNode ∨ D = .cNull := by
  rw [callLeak_sub_iff]
  cases D <;> decide

private lemma callLeak_iter1_id :
    iterMethodTableRaw callLeakProg 1 .cNode .mId = (.empty, {Atom.ofVar .vThis}) ∧
    iterMethodTableRaw callLeakProg 1 .cNull .mId = (.empty, {Atom.ofVar .vThis}) := by
  have hmtNode : callLeakProg.mtable .cNode .mId = some ([], .var .vThis) := rfl
  have hmtNull : callLeakProg.mtable .cNull .mId = some ([], .var .vThis) := rfl
  refine ⟨?_, ?_⟩
  · rw [iterMethodTableRaw_succ, iterMethodTableRaw_zero, methodTableStepRaw_eq,
      methodTableSubStep_eq_pairJoin_of_sub_pair callLeakProg _ (by decide) (by decide)
        callLeak_sub_node_iff]
    simp only [methodTableBodyStepRaw_apply, hmtNode, hmtNull, initMethodTable_apply,
      analyzeExprRaw_var]
    exact Prod.ext (by ext x a <;> simp) (by simp)
  · rw [iterMethodTableRaw_succ, iterMethodTableRaw_zero, methodTableStepRaw_eq,
      methodTableSubStep_of_sub_eq_self callLeakProg _ _ (fun D hD ↦ by
        rw [callLeak_sub_iff] at hD; cases D <;> simp_all)]
    simp only [methodTableBodyStepRaw_apply, hmtNull, initMethodTable_apply, analyzeExprRaw_var]
    exact Prod.ext (by ext x a <;> simp) (by simp)

private lemma callLeak_analyzeF_of_id
    (T : AbstractMethodTable CallLeakVar CallLeakCls Empty CallLeakMtd CallLeakPos)
    (hTid : T .cNode .mId = (.empty, {Atom.ofVar .vThis})) :
    (analyzeExprRaw callLeakProg T callLeakFBody).1.assign .vThis = {Atom.ofVar .va} ∧
    (analyzeExprRaw callLeakProg T callLeakFBody).1.assign .va = {Atom.ofVar .va} ∧
    (analyzeExprRaw callLeakProg T callLeakFBody).1.assign .vu = {Atom.ofVar .va} ∧
    (analyzeExprRaw callLeakProg T callLeakFBody).2 = {Atom.ofVar .va} := by
  have hargsId : callLeakProg.args .cNode .mId = [] := FJProgram.args_eq_of_mtable rfl
  have hthis : callLeakProg.thisVar = .vThis := rfl
  have hθa : (callBindTransform (Fld := Empty) (Pos := CallLeakPos)
      CallLeakVar.vThis CallLeakVar.va [] []).assign CallLeakVar.vThis =
      {Atom.ofVar CallLeakVar.va} := callBindTransform_assign_this _ _ _ _
  have hθva : (callBindTransform (Fld := Empty) (Pos := CallLeakPos)
      CallLeakVar.vThis CallLeakVar.va [] []).assign CallLeakVar.va =
      {Atom.ofVar CallLeakVar.va} := callBindTransform_assign_nil_ne (by decide)
  simp only [callLeakFBody, analyzeExprRaw_letIn, analyzeExprRaw_call, analyzeExprRaw_var,
    hTid, hargsId, hthis, pairComp_fst, pairComp_snd, AbstractTransform.comp_empty_left,
    substTerm_singleton, substAtom_ofVar, hθa]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [AbstractTransform.comp_assign, hθa]
  · simp [AbstractTransform.comp_assign, hθva]
  · simp [AbstractTransform.comp_assign, hθva]
  · simp [AbstractTransform.comp_assign, hθa]

private lemma callLeak_analyzeF_init :
    (analyzeExprRaw callLeakProg initMethodTable callLeakFBody).1.assign .vThis =
      {Atom.ofVar .va} ∧
    (analyzeExprRaw callLeakProg initMethodTable callLeakFBody).1.assign .va =
      {Atom.ofVar .va} ∧
    (analyzeExprRaw callLeakProg initMethodTable callLeakFBody).1.assign .vu = ∅ ∧
    (analyzeExprRaw callLeakProg initMethodTable callLeakFBody).2 = {Atom.ofVar .va} := by
  have hargsId : callLeakProg.args .cNode .mId = [] := FJProgram.args_eq_of_mtable rfl
  have hthis : callLeakProg.thisVar = .vThis := rfl
  have hθa : (callBindTransform (Fld := Empty) (Pos := CallLeakPos)
      CallLeakVar.vThis CallLeakVar.va [] []).assign CallLeakVar.vThis =
      {Atom.ofVar CallLeakVar.va} := callBindTransform_assign_this _ _ _ _
  have hθva : (callBindTransform (Fld := Empty) (Pos := CallLeakPos)
      CallLeakVar.vThis CallLeakVar.va [] []).assign CallLeakVar.va =
      {Atom.ofVar CallLeakVar.va} := callBindTransform_assign_nil_ne (by decide)
  simp only [callLeakFBody, analyzeExprRaw_letIn, analyzeExprRaw_call, analyzeExprRaw_var,
    initMethodTable_apply, hargsId, hthis, pairComp_fst, pairComp_snd,
    AbstractTransform.comp_empty_left, substTerm_empty_term]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [AbstractTransform.comp_assign, hθa]
  · simp [AbstractTransform.comp_assign, hθva]
  · simp [AbstractTransform.comp_assign]
  · simp [AbstractTransform.comp_assign, hθa]

private lemma callLeak_iter2_eq (C : CallLeakCls) (m : CallLeakMtd) :
    iterMethodTableRaw callLeakProg 2 C m =
      match C, m with
      | .cObj, _ => (.empty, ∅)
      | .cNode, .mId | .cNull, .mId => (.empty, {Atom.ofVar .vThis})
      | .cNode, .mf | .cNull, .mf =>
        ((AbstractTransform.empty.join
            (analyzeExprRaw callLeakProg initMethodTable callLeakFBody).1).join
          (analyzeExprRaw callLeakProg (iterMethodTableRaw callLeakProg 1) callLeakFBody).1,
         {Atom.ofVar .va}) := by
  have hanF0 := callLeak_analyzeF_init
  have hanF1 := callLeak_analyzeF_of_id (iterMethodTableRaw callLeakProg 1) callLeak_iter1_id.1
  have hmtNodeId : callLeakProg.mtable .cNode .mId = some ([], .var .vThis) := rfl
  have hmtNullId : callLeakProg.mtable .cNull .mId = some ([], .var .vThis) := rfl
  have hmtNodeF : callLeakProg.mtable .cNode .mf = some ([.va], callLeakFBody) := rfl
  have hmtNullF : callLeakProg.mtable .cNull .mf = some ([.va], callLeakFBody) := rfl
  have h1_all : ∀ C' m', iterMethodTableRaw callLeakProg 1 C' m' =
      match C', m' with
      | .cObj, _ => (.empty, ∅)
      | .cNode, .mId | .cNull, .mId => (.empty, {Atom.ofVar .vThis})
      | .cNode, .mf | .cNull, .mf =>
        (AbstractTransform.empty.join
          (analyzeExprRaw callLeakProg initMethodTable callLeakFBody).1, {Atom.ofVar .va}) := by
    intro C' m'
    cases C' with
    | cObj =>
      rw [iterMethodTableRaw_succ, iterMethodTableRaw_zero, methodTableStepRaw_eq,
        methodTableSubStep_of_not_mem callLeakProg _ (by simp [callLeakProg]),
        methodTableBodyStepRaw_apply]
      have hmtObj : callLeakProg.mtable .cObj m' = none := by cases m' <;> rfl
      rw [hmtObj, initMethodTable_apply]
    | cNull =>
      cases m' with
      | mId => exact callLeak_iter1_id.2
      | mf =>
        rw [iterMethodTableRaw_succ, iterMethodTableRaw_zero, methodTableStepRaw_eq,
          methodTableSubStep_of_sub_eq_self callLeakProg _ _ (fun D hD ↦ by
            rw [callLeak_sub_iff] at hD; cases D <;> simp_all)]
        simp only [methodTableBodyStepRaw_apply, hmtNullF, initMethodTable_apply]
        exact Prod.ext (by simp) (by simp [hanF0.2.2.2])
    | cNode =>
      cases m' with
      | mId => exact callLeak_iter1_id.1
      | mf =>
        rw [iterMethodTableRaw_succ, iterMethodTableRaw_zero, methodTableStepRaw_eq,
          methodTableSubStep_eq_pairJoin_of_sub_pair callLeakProg _ (by decide) (by decide)
            callLeak_sub_node_iff]
        simp only [methodTableBodyStepRaw_apply, hmtNodeF, hmtNullF, initMethodTable_apply]
        exact Prod.ext (by ext x a <;> simp) (by simp [hanF0.2.2.2])
  cases C with
  | cObj =>
    rw [iterMethodTableRaw_succ, methodTableStepRaw_eq,
      methodTableSubStep_of_not_mem callLeakProg _ (by simp [callLeakProg]),
      methodTableBodyStepRaw_apply]
    have hmtObj : callLeakProg.mtable .cObj m = none := by cases m <;> rfl
    rw [hmtObj]
    exact h1_all .cObj m
  | cNull =>
    cases m with
    | mId =>
      rw [iterMethodTableRaw_succ, methodTableStepRaw_eq,
        methodTableSubStep_of_sub_eq_self callLeakProg _ _ (fun D hD ↦ by
          rw [callLeak_sub_iff] at hD; cases D <;> simp_all)]
      simp only [methodTableBodyStepRaw_apply, hmtNullId, h1_all, analyzeExprRaw_var]
      exact Prod.ext (by ext x a <;> simp) (by simp)
    | mf =>
      rw [iterMethodTableRaw_succ, methodTableStepRaw_eq,
        methodTableSubStep_of_sub_eq_self callLeakProg _ _ (fun D hD ↦ by
          rw [callLeak_sub_iff] at hD; cases D <;> simp_all)]
      simp only [methodTableBodyStepRaw_apply, hmtNullF, h1_all]
      exact Prod.ext (by simp only [pairJoin_fst])
        (by rw [pairJoin_snd, hanF1.2.2.2, Finset.union_idempotent])
  | cNode =>
    cases m with
    | mId =>
      rw [iterMethodTableRaw_succ, methodTableStepRaw_eq,
        methodTableSubStep_eq_pairJoin_of_sub_pair callLeakProg _ (by decide) (by decide)
          callLeak_sub_node_iff]
      simp only [methodTableBodyStepRaw_apply, hmtNodeId, hmtNullId, h1_all, analyzeExprRaw_var]
      exact Prod.ext (by ext x a <;> simp) (by simp)
    | mf =>
      rw [iterMethodTableRaw_succ, methodTableStepRaw_eq,
        methodTableSubStep_eq_pairJoin_of_sub_pair callLeakProg _ (by decide) (by decide)
          callLeak_sub_node_iff]
      simp only [methodTableBodyStepRaw_apply, hmtNodeF, hmtNullF, h1_all]
      exact Prod.ext
        (by
          simp only [pairJoin_fst]
          ext x a
          · simp only [AbstractTransform.join_assign, Finset.union_idempotent]
          · simp only [AbstractTransform.join_constr, Finset.union_idempotent])
        (by rw [pairJoin_snd, pairJoin_snd, hanF1.2.2.2, Finset.union_idempotent,
          Finset.union_idempotent])

private lemma callLeak_methodTableRaw2_fixed :
    methodTableStepRaw callLeakProg (iterMethodTableRaw callLeakProg 2) =
      iterMethodTableRaw callLeakProg 2 := by
  have hanF1 := callLeak_analyzeF_of_id (iterMethodTableRaw callLeakProg 1) callLeak_iter1_id.1
  have hanF2 := callLeak_analyzeF_of_id (iterMethodTableRaw callLeakProg 2)
    (callLeak_iter2_eq .cNode .mId)
  have hmtNodeId : callLeakProg.mtable .cNode .mId = some ([], .var .vThis) := rfl
  have hmtNullId : callLeakProg.mtable .cNull .mId = some ([], .var .vThis) := rfl
  have hmtNodeF : callLeakProg.mtable .cNode .mf = some ([.va], callLeakFBody) := rfl
  have hmtNullF : callLeakProg.mtable .cNull .mf = some ([.va], callLeakFBody) := rfl
  have hEqAn : (analyzeExprRaw callLeakProg (iterMethodTableRaw callLeakProg 2) callLeakFBody).1 =
      (analyzeExprRaw callLeakProg (iterMethodTableRaw callLeakProg 1) callLeakFBody).1 := by
    ext x α
    · cases x
      · rw [hanF2.1, hanF1.1]
      · rw [hanF2.2.1, hanF1.2.1]
      · rw [hanF2.2.2.1, hanF1.2.2.1]
    · exact x.graph.head.elim
  funext C m
  cases C with
  | cObj =>
    rw [methodTableStepRaw_eq,
      methodTableSubStep_of_not_mem callLeakProg _ (by simp [callLeakProg]),
      methodTableBodyStepRaw_apply]
    have hmtObj : callLeakProg.mtable .cObj m = none := by cases m <;> rfl
    rw [hmtObj]
  | cNull =>
    cases m with
    | mId =>
      rw [methodTableStepRaw_eq, methodTableSubStep_of_sub_eq_self callLeakProg _ _ (fun D hD ↦ by
        rw [callLeak_sub_iff] at hD; cases D <;> simp_all)]
      simp only [methodTableBodyStepRaw_apply, hmtNullId, callLeak_iter2_eq, analyzeExprRaw_var]
      exact Prod.ext (by ext x a <;> simp) (by simp)
    | mf =>
      rw [methodTableStepRaw_eq, methodTableSubStep_of_sub_eq_self callLeakProg _ _ (fun D hD ↦ by
        rw [callLeak_sub_iff] at hD; cases D <;> simp_all)]
      simp only [methodTableBodyStepRaw_apply, hmtNullF]
      refine Prod.ext ?_ ?_
      · rw [pairJoin_fst, hEqAn, callLeak_iter2_eq]
        ext x a
        · simp only [AbstractTransform.join_assign, Finset.mem_union]; tauto
        · simp only [AbstractTransform.join_constr, Finset.mem_union]; tauto
      · rw [pairJoin_snd, hanF2.2.2.2, callLeak_iter2_eq, Finset.union_idempotent]
  | cNode =>
    cases m with
    | mId =>
      rw [methodTableStepRaw_eq, methodTableSubStep_eq_pairJoin_of_sub_pair callLeakProg _
        (by decide) (by decide) callLeak_sub_node_iff]
      simp only [methodTableBodyStepRaw_apply, hmtNodeId, hmtNullId, callLeak_iter2_eq,
        analyzeExprRaw_var]
      exact Prod.ext (by ext x a <;> simp) (by simp)
    | mf =>
      rw [methodTableStepRaw_eq, methodTableSubStep_eq_pairJoin_of_sub_pair callLeakProg _
        (by decide) (by decide) callLeak_sub_node_iff]
      simp only [methodTableBodyStepRaw_apply, hmtNodeF, hmtNullF]
      refine Prod.ext ?_ ?_
      · rw [pairJoin_fst, pairJoin_fst, pairJoin_fst, hEqAn, callLeak_iter2_eq, callLeak_iter2_eq]
        ext x a
        · simp only [AbstractTransform.join_assign, Finset.mem_union]; tauto
        · simp only [AbstractTransform.join_constr, Finset.mem_union]; tauto
      · rw [pairJoin_snd, pairJoin_snd, pairJoin_snd, hanF2.2.2.2, callLeak_iter2_eq,
          callLeak_iter2_eq, Finset.union_idempotent, Finset.union_idempotent]

/-- Exact literal method-table fixed point for `callLeakProg`: `iterMethodTableRaw` stabilizes
at iteration 2. -/
theorem callLeak_iterRaw_stabilizes (n : ℕ) (hn : 2 ≤ n) :
    iterMethodTableRaw callLeakProg n = iterMethodTableRaw callLeakProg 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 2 + (k + 1) = (2 + k) + 1 by omega, iterMethodTableRaw_succ, ih]
    exact callLeak_methodTableRaw2_fixed

/-- The literal Section 4.2 algorithm computes `M(Node, r₁, f, [r₂]) = {r₂}` on `callLeakProg`. -/
theorem callLeak_literal_M_eq :
    (classTableFromMethodTable callLeakProg (allFlds Empty CallLeakPos)
      (iterMethodTableRaw callLeakProg 2) ⊥).M
      .cNode (.createdAt .p1) .mf [.createdAt .p2] = {.createdAt .p2} := by
  have hconstr : ∀ C m κ, (iterMethodTableRaw callLeakProg 2 C m).1.constr κ = ∅ :=
    fun _ _ κ ↦ κ.graph.head.elim
  rw [classTableFromMethodTable_M_eq_of_constr_empty callLeakProg _ _ hconstr]
  have hanF0 := callLeak_analyzeF_init
  have hanF1 := callLeak_analyzeF_of_id (iterMethodTableRaw callLeakProg 1) callLeak_iter1_id.1
  have hT2f : ∀ D : CallLeakCls, D = .cNode ∨ D = .cNull →
      (iterMethodTableRaw callLeakProg 2 D .mf).1.assign .va = {Atom.ofVar .va} ∧
      (iterMethodTableRaw callLeakProg 2 D .mf).2 = {Atom.ofVar .va} := by
    intro D hD
    rcases hD with rfl | rfl <;>
      exact ⟨by
        rw [callLeak_iter2_eq]
        simp only [AbstractTransform.join_assign, AbstractTransform.empty_assign, hanF0.2.1,
          hanF1.2.1, Finset.union_idempotent],
        by rw [callLeak_iter2_eq]⟩
  have hbindVa : bindVars (fun _ ↦ (∅ : Set (Region CallLeakPos))) [CallLeakVar.va]
      [{Region.createdAt CallLeakPos.p2}] CallLeakVar.va = {Region.createdAt CallLeakPos.p2} :=
    bindVars_getElem (fun _ ↦ (∅ : Set (Region CallLeakPos))) [CallLeakVar.va]
      [{Region.createdAt CallLeakPos.p2}] (by simp) rfl 0 (by simp)
  ext r
  simp only [Set.iSup_eq_iUnion, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨D, hsub, _, hmem⟩
    have hD : D = .cNode ∨ D = .cNull := by
      rw [callLeak_sub_iff] at hsub
      cases D <;> simp_all
    obtain ⟨hva, ht⟩ := hT2f D hD
    rw [ht, evalTerm_singleton, evalAtom_ofVar, evalTransform_vpart, hva, evalTerm_singleton,
      evalAtom_ofVar] at hmem
    have hargs : callLeakProg.args D .mf = [.va] := by
      rcases hD with rfl | rfl <;> exact FJProgram.args_eq_of_mtable rfl
    dsimp only at hmem
    rw [hargs, methodRegionEnv_ne (by decide : CallLeakVar.va ≠ callLeakProg.thisVar)] at hmem
    simpa [hbindVa] using hmem
  · rintro rfl
    refine ⟨.cNode, callLeakProg.sub_refl _, by decide, ?_⟩
    obtain ⟨hva, ht⟩ := hT2f .cNode (Or.inl rfl)
    rw [ht, evalTerm_singleton, evalAtom_ofVar, evalTransform_vpart, hva, evalTerm_singleton,
      evalAtom_ofVar]
    have hargs : callLeakProg.args .cNode .mf = [.va] := FJProgram.args_eq_of_mtable rfl
    dsimp only
    rw [hargs, methodRegionEnv_ne (by decide : CallLeakVar.va ≠ callLeakProg.thisVar)]
    simp [hbindVa]

/-- **Counterexample 1 (Part 1 disproof, `main.tex:795, 823`)**: the literal Section 4.2 algorithm
fails Figure 2 well-typedness (`FJProgram.RegionWellTyped`) on the well-formed, class-well-typed
FJ program `callLeakProg`. -/
theorem literal_inference_not_wellTyped_methodCall :
    ¬ callLeakProg.RegionWellTyped
      (classTableFromMethodTable callLeakProg (allFlds Empty CallLeakPos)
        (iterMethodTableRaw callLeakProg 2) ⊥) := by
  intro hRWT
  rw [FJProgram.regionWellTyped_iff] at hRWT
  have hreg := hRWT .cNode (.createdAt .p1) .mf [.createdAt .p2] [.va] callLeakFBody rfl rfl
  rw [callLeak_literal_M_eq] at hreg
  have hvar : ∀ {Γ : CallLeakVar → Set (Region CallLeakPos)} {R}, RegionHasType
      (classTableFromMethodTable callLeakProg (allFlds Empty CallLeakPos)
        (iterMethodTableRaw callLeakProg 2) ⊥) Γ (.var .vThis) R → Γ .vThis ⊆ R := by
    intro Γ R h
    generalize heq : Expr.var CallLeakVar.vThis = e' at h
    induction h with
    | var => cases heq; exact Set.Subset.rfl
    | sub _ hsub ih => exact Set.Subset.trans (ih heq) hsub
    | _ => cases heq
  have hlet : ∀ {Γ : CallLeakVar → Set (Region CallLeakPos)} {R}, RegionHasType
      (classTableFromMethodTable callLeakProg (allFlds Empty CallLeakPos)
        (iterMethodTableRaw callLeakProg 2) ⊥) Γ callLeakFBody R → Γ .vThis ⊆ R := by
    intro Γ R h
    generalize heq : callLeakFBody = e' at h
    induction h with
    | @letIn Γ₀ x e₁ e₂ R₁ T _ h2 =>
      cases heq
      have hsub := hvar h2
      simpa [updateVar_ne _ (by decide : CallLeakVar.vThis ≠ .vu)] using hsub
    | sub _ hsub ih => exact Set.Subset.trans (ih heq) hsub
    | _ => cases heq
  have hmem : Region.createdAt .p1 ∈ ({Region.createdAt .p2} : Set (Region CallLeakPos)) := by
    apply hlet hreg
    simp [callLeakProg]
  cases hmem

/-- **Counterexample 1 (Part 2 disproof, `main.tex:795, 823-824`)**: on `callLeakProg`, evaluating
`this^Node.f(a)` with `this : CreatedAt p₁` and `a : CreatedAt p₂` produces a value in
`CreatedAt p₁`, which is absent from the literal inferred method type `{CreatedAt p₂}`. -/
theorem literal_inference_not_sound_methodCall :
    let ctRaw := classTableFromMethodTable callLeakProg (allFlds Empty CallLeakPos)
      (iterMethodTableRaw callLeakProg 2) ⊥
    let H : Heap CallLeakCls Empty CallLeakPos :=
      updateHeap (updateHeap (fun _ ↦ none) 0 ⟨.cNode, .p1, fun f ↦ f.elim⟩)
        1 ⟨.cNode, .p2, fun f ↦ f.elim⟩
    let ρ : Stack CallLeakVar :=
      updateVar (fun _ ↦ .loc 0) .va (.loc 1)
    HeapClassWellTyped callLeakProg callLeakClassTypes H ∧
    HeapRegionWellTyped callLeakProg ctRaw H ∧
    InRegion H (ρ .vThis) (.createdAt .p1) ∧
    InRegion H (ρ .va) (.createdAt .p2) ∧
    Eval callLeakProg H ρ (.call .vThis .cNode .mf [.va]) H (.loc 0) ∧
    ∀ r' ∈ ctRaw.M .cNode (.createdAt .p1) .mf [.createdAt .p2], ¬ InRegion H (.loc 0) r' := by
  intro ctRaw H ρ
  have hbindVa : bindVars (fun _ ↦ Val.null) [CallLeakVar.va] [ρ CallLeakVar.va]
      CallLeakVar.va = .loc 1 := by
    have h0 := bindVars_getElem (fun _ ↦ Val.null) [CallLeakVar.va] [ρ CallLeakVar.va]
      (by simp) rfl 0 (by simp)
    simpa [ρ] using h0
  have heval : Eval callLeakProg H ρ (.call .vThis .cNode .mf [.va]) H (.loc 0) := by
    refine Eval.call (l := 0) (o := ⟨.cNode, .p1, fun f ↦ f.elim⟩)
      (by simp [ρ]) (by simp [H]) rfl rfl ?_
    refine Eval.letIn (H₁ := H) (v₁ := .loc 1) ?_ ?_
    · refine Eval.call (l := 1) (o := ⟨.cNode, .p2, fun f ↦ f.elim⟩)
        (by
          rw [show callLeakProg.thisVar = .vThis from rfl,
            updateVar_ne _ (by decide : CallLeakVar.va ≠ .vThis)]
          exact hbindVa)
        (by simp [H]) rfl rfl ?_
      convert Eval.var (P := callLeakProg) (H := H) (x := CallLeakVar.vThis) using 1
      rw [show callLeakProg.thisVar = .vThis from rfl, updateVar_self]
    · convert Eval.var (P := callLeakProg) (H := H) (x := CallLeakVar.vThis) using 1
      rw [updateVar_ne _ (by decide : CallLeakVar.vThis ≠ .vu),
        show callLeakProg.thisVar = .vThis from rfl, updateVar_self]
  refine ⟨?_, ?_, ?_, ?_, heval, ?_⟩
  · rw [heapClassWellTyped_iff]
    intro l o _ f; exact f.elim
  · rw [heapRegionWellTyped_iff]
    intro l o _ f; exact f.elim
  · rw [show ρ .vThis = .loc 0 by simp [ρ]]
    exact inRegion_loc.mpr ⟨⟨.cNode, .p1, fun f ↦ f.elim⟩, by simp [H], rfl⟩
  · rw [show ρ .va = .loc 1 by simp [ρ]]
    exact inRegion_loc.mpr ⟨⟨.cNode, .p2, fun f ↦ f.elim⟩, by simp [H], rfl⟩
  · intro r' hr' hin
    rw [callLeak_literal_M_eq] at hr'
    rcases hr' with rfl
    rcases inRegion_loc.mp hin with ⟨o, ho, heq⟩
    simp only [H, updateHeap_ne _ (by decide : (0 : ℕ) ≠ 1), updateHeap_self,
      Option.some.injEq] at ho
    subst ho
    cases heq

/-! ### Counterexample 2: Nested `let`-Shadowing Leakage (`main.tex:789`) -/

/-- Variables `{this, x, y}` for Counterexample 2. -/
inductive LetLeakVar
  | vThis | vx | vy
  deriving DecidableEq

/-- Classes `{Object, NullType, Node}` for Counterexample 2. -/
inductive LetLeakCls
  | cObj | cNull | cNode
  deriving DecidableEq

/-- Single method `shadow` for Counterexample 2. -/
inductive LetLeakMtd
  | mShadow
  deriving DecidableEq

/-- Allocation labels `{p₁, p₂}` for Counterexample 2. -/
inductive LetLeakPos
  | p1 | p2
  deriving DecidableEq

instance : Fintype LetLeakVar where
  elems := {.vThis, .vx, .vy}
  complete x := by cases x <;> decide

instance : Fintype LetLeakCls where
  elems := {.cObj, .cNull, .cNode}
  complete c := by cases c <;> decide

instance : Fintype LetLeakPos where
  elems := {.p1, .p2}
  complete p := by cases p <;> decide

/-- Body `let y = new^{p₁} Node in let x = (let y = new^{p₂} Node in y) in y`. -/
def letLeakBody : Expr LetLeakVar LetLeakCls Empty LetLeakMtd LetLeakPos :=
  .letIn .vy (.new .p1 .cNode)
    (.letIn .vx (.letIn .vy (.new .p2 .cNode) (.var .vy)) (.var .vy))

/-- FJ program with nested `let`-shadowing (`main.tex:789`). -/
def letLeakProg : FJProgram LetLeakVar LetLeakCls Empty LetLeakMtd LetLeakPos where
  object := .cObj
  nullType := .cNull
  thisVar := .vThis
  immSub C D := (C = .cNode ∧ D = .cObj) ∨ (C = .cNull ∧ D = .cNode)
  fields _ := ∅
  methods
    | .cObj => ∅
    | .cNode => {.mShadow}
    | .cNull => {.mShadow}
  mtable
    | .cNode, .mShadow | .cNull, .mShadow => some ([], letLeakBody)
    | _, _ => none

/-- Standard FJ class signatures for `letLeakProg`. -/
def letLeakClassTypes : FJClassTypes LetLeakCls Empty LetLeakMtd where
  fieldType _ f := f.elim
  paramTypes _ _ := []
  retType _ _ := .cNode

private lemma letLeak_sub_iff {C D : LetLeakCls} :
    letLeakProg.Sub C D ↔ C = D ∨ D = .cObj ∨ C = .cNull := by
  rw [FJProgram.sub_iff]
  constructor
  · intro h
    induction h with
    | refl => exact Or.inl rfl
    | @tail B E _ hstep ih =>
      rcases hstep with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl rfl)
      · rcases ih with rfl | h1 | rfl
        · exact Or.inr (Or.inr rfl)
        · cases h1
        · exact Or.inr (Or.inr rfl)
  · rintro (rfl | rfl | rfl)
    · exact Relation.ReflTransGen.refl
    · cases C with
      | cObj => exact Relation.ReflTransGen.refl
      | cNode => exact Relation.ReflTransGen.single (Or.inl ⟨rfl, rfl⟩)
      | cNull =>
        exact Relation.ReflTransGen.trans
          (Relation.ReflTransGen.single (Or.inr ⟨rfl, rfl⟩))
          (Relation.ReflTransGen.single (Or.inl ⟨rfl, rfl⟩))
    · cases D with
      | cNull => exact Relation.ReflTransGen.refl
      | cNode => exact Relation.ReflTransGen.single (Or.inr ⟨rfl, rfl⟩)
      | cObj =>
        exact Relation.ReflTransGen.trans
          (Relation.ReflTransGen.single (Or.inr ⟨rfl, rfl⟩))
          (Relation.ReflTransGen.single (Or.inl ⟨rfl, rfl⟩))

/-- `letLeakProg` is a well-formed FJ program. -/
theorem letLeakProg_wellFormed : letLeakProg.WellFormed where
  sub_object C := letLeak_sub_iff.mpr (Or.inr (Or.inl rfl))
  nullType_sub C := letLeak_sub_iff.mpr (Or.inr (Or.inr rfl))
  fields_mono _ := Finset.empty_subset _
  methods_mono {C D} hsub := by
    rw [letLeak_sub_iff] at hsub
    rcases hsub with rfl | rfl | rfl
    · exact Finset.Subset.refl _
    · exact Finset.empty_subset _
    · cases C <;> decide
  mtable_isSome_iff C m := by cases C <;> cases m <;> decide
  args_override {C D m} hsub hm := by
    rw [letLeak_sub_iff] at hsub
    cases C <;> cases D <;> cases m
    all_goals
      first
      | rfl
      | (rw [FJProgram.args_eq_of_mtable rfl, FJProgram.args_eq_of_mtable rfl])
      | (exfalso; simp [letLeakProg] at hsub hm)
  args_nodup C m xs e hmt := by
    cases C <;> cases m <;> cases hmt
    all_goals simp
  body_closed C m xs e hmt := by
    cases C <;> cases m <;> cases hmt
    all_goals
      intro v hv
      simp [letLeakBody] at hv
  body_noNullType C m xs e hmt := by
    cases C <;> cases m <;> cases hmt
    all_goals simp [letLeakBody, Expr.noNullType_letIn, letLeakProg]
  body_call_arity C m xs e hmt := by
    cases C <;> cases m <;> cases hmt
    all_goals
      rw [letLeakBody, FJProgram.callArityValid_letIn_iff, FJProgram.callArityValid_letIn_iff,
        FJProgram.callArityValid_letIn_iff]
      exact ⟨FJProgram.callArityValid_new _ _ _,
        ⟨FJProgram.callArityValid_new _ _ _, FJProgram.callArityValid_var _ _⟩,
        FJProgram.callArityValid_var _ _⟩

/-- `letLeakProg` is standard FJ class-well-typed. -/
theorem letLeakProg_classWellTyped : letLeakProg.ClassWellTyped letLeakClassTypes where
  fieldType_sub _ hf := by simp [letLeakProg] at hf
  paramTypes_sub _ _ := rfl
  retType_sub _ _ := letLeakProg.sub_refl _
  paramTypes_length C m xs e hmt := by
    cases C <;> cases m <;> cases hmt
    all_goals rfl
  method_body_typed C m xs e hmt := by
    cases C <;> cases m <;> cases hmt
    all_goals
      refine ⟨.cNode, ?_, letLeakProg.sub_refl _⟩
      refine FJExprHasType.letIn (C₁ := .cNode) (FJExprHasType.new (by decide)) ?_
      refine FJExprHasType.letIn (C₁ := .cNode)
        (FJExprHasType.letIn (C₁ := .cNode) (FJExprHasType.new (by decide)) ?_) ?_
      · simpa using (FJExprHasType.var (P := letLeakProg) (ft := letLeakClassTypes)
          (Δ := updateVar _ .vy .cNode) (x := .vy))
      · simpa [updateVar_ne _ (by decide : LetLeakVar.vy ≠ .vx)] using
          (FJExprHasType.var (P := letLeakProg) (ft := letLeakClassTypes)
            (Δ := updateVar (updateVar _ .vy .cNode) .vx .cNode) (x := .vy))

private lemma letLeak_analyzeRaw
    (T : AbstractMethodTable LetLeakVar LetLeakCls Empty LetLeakMtd LetLeakPos) :
    (analyzeExprRaw letLeakProg T letLeakBody).2 = {Atom.ofTyp (.createdAt .p2)} := by
  simp only [letLeakBody, analyzeExprRaw_letIn, analyzeExprRaw_new, analyzeExprRaw_var,
    pairComp_fst, pairComp_snd, AbstractTransform.comp_empty_right,
    AbstractTransform.comp_empty_left, substTerm_singleton, substAtom_ofVar,
    AbstractTransform.singleAssign_assign_self, AbstractTransform.comp_assign,
    AbstractTransform.singleAssign_assign_ne (by decide : LetLeakVar.vy ≠ .vx),
    substAtom_ofTyp]

private lemma letLeak_sub_node_iff (D : LetLeakCls) :
    letLeakProg.Sub D .cNode ↔ D = .cNode ∨ D = .cNull := by
  rw [letLeak_sub_iff]
  cases D <;> decide

/-- Literal Section 4.2 inference computes `M(Node, r, shadow, []) = {CreatedAt p₂}` on
`letLeakProg`, even though the outer `y` was allocated at `p₁`. -/
theorem letLeak_literal_M_eq (r : Region LetLeakPos) :
    (classTableFromMethodTable letLeakProg (allFlds Empty LetLeakPos)
      (iterMethodTableRaw letLeakProg 1) ⊥).M .cNode r .mShadow [] = {.createdAt .p2} := by
  have hconstr : ∀ C m κ, (iterMethodTableRaw letLeakProg 1 C m).1.constr κ = ∅ :=
    fun _ _ κ ↦ κ.graph.head.elim
  rw [classTableFromMethodTable_M_eq_of_constr_empty letLeakProg _ _ hconstr]
  have hmtNode : letLeakProg.mtable .cNode .mShadow = some ([], letLeakBody) := rfl
  have hmtNull : letLeakProg.mtable .cNull .mShadow = some ([], letLeakBody) := rfl
  have hT1_t : ∀ D : LetLeakCls, D = .cNode ∨ D = .cNull →
      (iterMethodTableRaw letLeakProg 1 D .mShadow).2 = {Atom.ofTyp (.createdAt .p2)} := by
    intro D hD
    rcases hD with rfl | rfl
    · rw [iterMethodTableRaw_succ, iterMethodTableRaw_zero, methodTableStepRaw_eq,
        methodTableSubStep_eq_pairJoin_of_sub_pair letLeakProg _ (by decide) (by decide)
          letLeak_sub_node_iff]
      simp [methodTableBodyStepRaw_apply, hmtNode, hmtNull, letLeak_analyzeRaw]
    · rw [iterMethodTableRaw_succ, iterMethodTableRaw_zero, methodTableStepRaw_eq,
        methodTableSubStep_of_sub_eq_self letLeakProg _ _ (fun D hD ↦ by
          rw [letLeak_sub_iff] at hD; cases D <;> simp_all)]
      simp [methodTableBodyStepRaw_apply, hmtNull, letLeak_analyzeRaw]
  ext s
  simp only [Set.iSup_eq_iUnion, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨D, hsub, _, hmem⟩
    have hD : D = .cNode ∨ D = .cNull := by
      rw [letLeak_sub_iff] at hsub; cases D <;> simp_all
    rw [hT1_t D hD, evalTerm_singleton, evalAtom_ofTyp] at hmem
    exact hmem
  · rintro rfl
    refine ⟨.cNode, letLeakProg.sub_refl _, by decide, ?_⟩
    rw [hT1_t .cNode (Or.inl rfl), evalTerm_singleton, evalAtom_ofTyp]
    rfl

/-- **Counterexample 2 (Part 1 disproof, `main.tex:789, 823`)**: the literal `let`-binding rule
fails Figure 2 well-typedness on `letLeakProg`. -/
theorem literal_inference_not_wellTyped_letShadow :
    ¬ letLeakProg.RegionWellTyped
      (classTableFromMethodTable letLeakProg (allFlds Empty LetLeakPos)
        (iterMethodTableRaw letLeakProg 1) ⊥) := by
  intro hRWT
  rw [FJProgram.regionWellTyped_iff] at hRWT
  have hreg := hRWT .cNode .null .mShadow [] [] letLeakBody rfl rfl
  rw [letLeak_literal_M_eq] at hreg
  have hnew1 : ∀ {Γ : LetLeakVar → Set (Region LetLeakPos)} {R}, RegionHasType
      (classTableFromMethodTable letLeakProg (allFlds Empty LetLeakPos)
        (iterMethodTableRaw letLeakProg 1) ⊥) Γ (.new .p1 .cNode) R →
      Region.createdAt .p1 ∈ R := by
    intro Γ R h
    generalize heq : Expr.new LetLeakPos.p1 LetLeakCls.cNode = e' at h
    induction h with
    | new => cases heq; exact Set.mem_singleton _
    | sub _ hsub ih => exact hsub (ih heq)
    | _ => cases heq
  have hvar : ∀ {Γ : LetLeakVar → Set (Region LetLeakPos)} {R}, RegionHasType
      (classTableFromMethodTable letLeakProg (allFlds Empty LetLeakPos)
        (iterMethodTableRaw letLeakProg 1) ⊥) Γ (.var .vy) R → Γ .vy ⊆ R := by
    intro Γ R h
    generalize heq : Expr.var LetLeakVar.vy = e' at h
    induction h with
    | var => cases heq; exact Set.Subset.rfl
    | sub _ hsub ih => exact Set.Subset.trans (ih heq) hsub
    | _ => cases heq
  have hmid : ∀ {Γ : LetLeakVar → Set (Region LetLeakPos)} {R}, RegionHasType
      (classTableFromMethodTable letLeakProg (allFlds Empty LetLeakPos)
        (iterMethodTableRaw letLeakProg 1) ⊥) Γ
        (.letIn .vx (.letIn .vy (.new .p2 .cNode) (.var .vy)) (.var .vy)) R →
      Γ .vy ⊆ R := by
    intro Γ R h
    generalize heq : (Expr.letIn LetLeakVar.vx
      (.letIn .vy (.new LetLeakPos.p2 LetLeakCls.cNode) (.var .vy)) (.var .vy) :
      Expr LetLeakVar LetLeakCls Empty LetLeakMtd LetLeakPos) = e' at h
    induction h with
    | @letIn _ _ _ _ _ _ _ h2 =>
      cases heq
      have hsub := hvar h2
      simpa [updateVar_ne _ (by decide : LetLeakVar.vy ≠ .vx)] using hsub
    | sub _ hsub ih => exact Set.Subset.trans (ih heq) hsub
    | _ => cases heq
  have houter : ∀ {Γ : LetLeakVar → Set (Region LetLeakPos)} {R}, RegionHasType
      (classTableFromMethodTable letLeakProg (allFlds Empty LetLeakPos)
        (iterMethodTableRaw letLeakProg 1) ⊥) Γ letLeakBody R →
      Region.createdAt .p1 ∈ R := by
    intro Γ R h
    generalize heq : letLeakBody = e' at h
    induction h with
    | @letIn _ _ _ _ _ _ h1 h2 =>
      cases heq
      have hmem1 := hnew1 h1
      have hsub2 := hmid h2
      apply hsub2
      simpa using hmem1
    | sub _ hsub ih => exact hsub (ih heq)
    | _ => cases heq
  have hmem := houter hreg
  cases hmem

/-- **Counterexample 2 (Part 2 disproof, `main.tex:789, 823-824`)**: evaluating `this.shadow()`
allocates and returns an object in `CreatedAt p₁`, which is absent from the literal inferred type
`{CreatedAt p₂}`. -/
theorem literal_inference_not_sound_letShadow :
    let ctRaw := classTableFromMethodTable letLeakProg (allFlds Empty LetLeakPos)
      (iterMethodTableRaw letLeakProg 1) ⊥
    let H0 : Heap LetLeakCls Empty LetLeakPos :=
      updateHeap (fun _ ↦ none) 0 ⟨.cNode, .p1, fun _ ↦ .null⟩
    ∃ H' v,
      Eval letLeakProg H0 (fun _ ↦ .loc 0) (.call .vThis .cNode .mShadow []) H' v ∧
      InRegion H' v (.createdAt .p1) ∧
      ∀ r' ∈ ctRaw.M .cNode (.createdAt .p1) .mShadow [], ¬ InRegion H' v r' := by
  intro ctRaw H0
  let H1 := updateHeap H0 1 ⟨.cNode, .p1, fun _ ↦ .null⟩
  let H2 := updateHeap H1 2 ⟨.cNode, .p2, fun _ ↦ .null⟩
  refine ⟨H2, .loc 1, ?_, ?_, ?_⟩
  · refine Eval.call (l := 0) (o := ⟨.cNode, .p1, fun _ ↦ .null⟩) rfl (by simp [H0]) rfl rfl ?_
    refine Eval.letIn (H₁ := H1) (v₁ := .loc 1)
      (Eval.new (l := 1) (by simp only [H0, updateHeap_ne _ (by decide : (1 : ℕ) ≠ 0)])) ?_
    refine Eval.letIn (H₁ := H2) (v₁ := .loc 2)
      (Eval.letIn (H₁ := H2) (v₁ := .loc 2)
        (Eval.new (l := 2) (by
          simp only [H1, updateHeap_ne _ (by decide : (2 : ℕ) ≠ 1),
            H0, updateHeap_ne _ (by decide : (2 : ℕ) ≠ 0)])) ?_) ?_
    · convert Eval.var (P := letLeakProg) (H := H2) (x := LetLeakVar.vy) using 1
      exact (updateVar_self _ _ _).symm
    · convert Eval.var (P := letLeakProg) (H := H2) (x := LetLeakVar.vy) using 1
      rw [updateVar_ne _ (by decide : LetLeakVar.vy ≠ .vx), updateVar_self]
  · exact inRegion_loc.mpr ⟨⟨.cNode, .p1, fun _ ↦ .null⟩, by simp [H2, H1], rfl⟩
  · intro r' hr' hin
    rw [letLeak_literal_M_eq] at hr'
    rcases hr' with rfl
    rcases inRegion_loc.mp hin with ⟨o, ho, heq⟩
    simp only [H2, updateHeap_ne _ (by decide : (1 : ℕ) ≠ 2), H1, updateHeap_self,
      Option.some.injEq] at ho
    subst ho
    cases heq

/-! ### Disproof of the Proof-Sketch Reverse Inclusion (`main.tex:829`) -/

/-- The proof sketch at `main.tex:829` states `Γ ⊢ e : R → R ⊆ Type(⟦e⟧(Γ))`, which fails by
subsumption `[sub]` (e.g., `Γ ⊢ null : {Null, CreatedAt p₁}` while `Type(⟦null⟧(Γ)) = {Null}`). -/
theorem proofSketch_reverseInclusion_false :
    ∃ (Γ : CallLeakVar → Set (Region CallLeakPos)) (R : Set (Region CallLeakPos)),
      RegionHasType (inferClassTable callLeakProg) Γ .null R ∧
      ¬ (R ⊆ evalTerm (allFlds Empty CallLeakPos)
          (evalTransform (allFlds Empty CallLeakPos)
            (analyzeExpr callLeakProg (inferMethodTable callLeakProg) .null).1
            ⟨Γ, inferClassTableField callLeakProg (nullInitFieldEnv Empty CallLeakPos)⟩)
          (analyzeExpr callLeakProg (inferMethodTable callLeakProg) .null).2) := by
  refine ⟨fun _ ↦ ∅, {.null, .createdAt .p1},
    RegionHasType.sub RegionHasType.null (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)), ?_⟩
  intro hsub
  have hmem : Region.createdAt .p1 ∈ evalTerm (allFlds Empty CallLeakPos)
      (evalTransform (allFlds Empty CallLeakPos)
        (analyzeExpr callLeakProg (inferMethodTable callLeakProg) .null).1
        ⟨fun _ ↦ ∅, inferClassTableField callLeakProg (nullInitFieldEnv Empty CallLeakPos)⟩)
      (analyzeExpr callLeakProg (inferMethodTable callLeakProg) .null).2 :=
    hsub (Or.inr rfl)
  simp only [analyzeExpr_null, evalTerm_singleton, evalAtom_ofTyp, Set.mem_singleton_iff] at hmem
  cases hmem

end Papers.arxiv_2209_02147

end
