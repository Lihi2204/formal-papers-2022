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
# Appendix B Linked-List Example and Joint Non-Vacuity Witness for Theorem 3

This module formalizes Appendix B (`sec:infer:example`, `main.tex:979-1072`) of Ulrich Schöpp and
Chuangjie Xu, *Inferring Region Types via an Abstract Notion of Environment Transformation*
(`arXiv:2209.02147`): `Node.last()`, `Test.linear()`, and `Test.cyclic()`.

We prove `WellFormed` and `ClassWellTyped` for `appendixBProg`, compute its exact fixed-point
abstract method table `inferMethodTable appendixBProg` (`main.tex:1050-1053`), verify the inferred
return region sets under both empty (`inferClassTableZero`, matching `main.tex:1069, 1071`) and
null-initialized (`inferClassTable`, reflecting `r₁.next : Null` at `main.tex:1065`) field typings,
and exhibit an unconditional non-degenerate joint-hypothesis witness for Theorem 3
(`theorem3_joint_witness`).

## Main results

- `Papers.arxiv_2209_02147.appendixBProg_wellFormed`,
  `Papers.arxiv_2209_02147.appendixBProg_classWellTyped`
- `Papers.arxiv_2209_02147.appendixB_inferMethodTable`,
  `Papers.arxiv_2209_02147.appendixB_last_methodTable`
- `Papers.arxiv_2209_02147.appendixB_linear_zeroInit`,
  `Papers.arxiv_2209_02147.appendixB_cyclic_zeroInit`
- `Papers.arxiv_2209_02147.appendixB_linear_nullInit`,
  `Papers.arxiv_2209_02147.appendixB_cyclic_nullInit`
- `Papers.arxiv_2209_02147.theorem3_joint_witness`
-/

public section

namespace Papers.arxiv_2209_02147

/-! ### Part 3: Appendix B (`sec:infer:example`, `main.tex:979-1072`) & Joint Theorem 3 Witness -/

/-- Variables for the Appendix B linked-list example (`main.tex:988-1015`). -/
inductive AppBVar
  | vThis | vx | vy | vz | vn | vu
  deriving DecidableEq

/-- Classes for the Appendix B example (`Object`, `NullType`, `Node`, `Test`). -/
inductive AppBCls
  | cObj | cNull | cNode | cTest
  deriving DecidableEq

/-- Field `next` of `Node`. -/
inductive AppBFld
  | fNext
  deriving DecidableEq

/-- Methods `last`, `linear`, `cyclic` of Appendix B. -/
inductive AppBMtd
  | mLast | mLinear | mCyclic
  deriving DecidableEq

/-- Allocation labels `ℓ₁`, `ℓ₂`, `ℓ₃` of Appendix B (`main.tex:1005-1011`). -/
inductive AppBPos
  | p1 | p2 | p3
  deriving DecidableEq

instance : Fintype AppBVar where
  elems := {.vThis, .vx, .vy, .vz, .vn, .vu}
  complete x := by cases x <;> decide

instance : Fintype AppBCls where
  elems := {.cObj, .cNull, .cNode, .cTest}
  complete c := by cases c <;> decide

instance : Fintype AppBFld where
  elems := {.fNext}
  complete f := by cases f; decide

instance : Fintype AppBPos where
  elems := {.p1, .p2, .p3}
  complete p := by cases p <;> decide

/-- Body of `Node.last()` (`main.tex:990-996`):
`let u = null in let n = this.next in if n == u then this else n.last()`. -/
def appBLastBody : Expr AppBVar AppBCls AppBFld AppBMtd AppBPos :=
  .letIn .vu .null
    (.letIn .vn (.getField .vThis .cNode .fNext)
      (.ifEq .vn .vu (.var .vThis) (.call .vn .cNode .mLast [])))

/-- Body of `Test.linear()` (`main.tex:1004-1009`):
`let x = new^{ℓ₁} Node in let y = new^{ℓ₂} Node in let u = (y.next := x) in y.last()`. -/
def appBLinearBody : Expr AppBVar AppBCls AppBFld AppBMtd AppBPos :=
  .letIn .vx (.new .p1 .cNode)
    (.letIn .vy (.new .p2 .cNode)
      (.letIn .vu (.setField .vy .cNode .fNext .vx)
        (.call .vy .cNode .mLast [])))

/-- Body of `Test.cyclic()` (`main.tex:1010-1014`):
`let z = new^{ℓ₃} Node in let u = (z.next := z) in z.last()`. -/
def appBCyclicBody : Expr AppBVar AppBCls AppBFld AppBMtd AppBPos :=
  .letIn .vz (.new .p3 .cNode)
    (.letIn .vu (.setField .vz .cNode .fNext .vz)
      (.call .vz .cNode .mLast []))

/-- Featherweight Java program of Appendix B (`main.tex:988-1015`). -/
def appendixBProg : FJProgram AppBVar AppBCls AppBFld AppBMtd AppBPos where
  object := .cObj
  nullType := .cNull
  thisVar := .vThis
  immSub C D :=
    (C = .cNode ∧ D = .cObj) ∨
    (C = .cTest ∧ D = .cObj) ∨
    (C = .cNull ∧ D = .cNode) ∨
    (C = .cNull ∧ D = .cTest)
  fields
    | .cObj => ∅
    | .cNode => {.fNext}
    | .cTest => ∅
    | .cNull => {.fNext}
  methods
    | .cObj => ∅
    | .cNode => {.mLast}
    | .cTest => {.mLinear, .mCyclic}
    | .cNull => {.mLast, .mLinear, .mCyclic}
  mtable
    | .cNode, .mLast => some ([], appBLastBody)
    | .cTest, .mLinear => some ([], appBLinearBody)
    | .cTest, .mCyclic => some ([], appBCyclicBody)
    | .cNull, .mLast => some ([], appBLastBody)
    | .cNull, .mLinear => some ([], appBLinearBody)
    | .cNull, .mCyclic => some ([], appBCyclicBody)
    | _, _ => none

/-- Standard FJ class signatures for `appendixBProg`. -/
def appendixBClassTypes : FJClassTypes AppBCls AppBFld AppBMtd where
  fieldType _ _ := .cNode
  paramTypes _ _ := []
  retType _ _ := .cNode

private lemma appB_sub_iff {C D : AppBCls} :
    appendixBProg.Sub C D ↔
      C = D ∨ D = .cObj ∨ C = .cNull := by
  rw [FJProgram.sub_iff]
  constructor
  · intro h
    induction h with
    | refl => exact Or.inl rfl
    | @tail B E _ hstep ih =>
      rcases hstep with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inl rfl)
      · rcases ih with rfl | h1 | rfl
        · exact Or.inr (Or.inr rfl)
        · cases h1
        · exact Or.inr (Or.inr rfl)
      · rcases ih with rfl | h1 | rfl
        · exact Or.inr (Or.inr rfl)
        · cases h1
        · exact Or.inr (Or.inr rfl)
  · rintro (rfl | rfl | rfl)
    · exact Relation.ReflTransGen.refl
    · cases C with
      | cObj => exact Relation.ReflTransGen.refl
      | cNode => exact Relation.ReflTransGen.single (Or.inl ⟨rfl, rfl⟩)
      | cTest => exact Relation.ReflTransGen.single (Or.inr (Or.inl ⟨rfl, rfl⟩))
      | cNull =>
        exact Relation.ReflTransGen.trans
          (Relation.ReflTransGen.single (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
          (Relation.ReflTransGen.single (Or.inl ⟨rfl, rfl⟩))
    · cases D with
      | cNull => exact Relation.ReflTransGen.refl
      | cNode => exact Relation.ReflTransGen.single (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      | cTest => exact Relation.ReflTransGen.single (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
      | cObj =>
        exact Relation.ReflTransGen.trans
          (Relation.ReflTransGen.single (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
          (Relation.ReflTransGen.single (Or.inl ⟨rfl, rfl⟩))

/-- `appendixBProg` satisfies all structural FJ well-formedness axioms. -/
theorem appendixBProg_wellFormed : appendixBProg.WellFormed where
  sub_object C := appB_sub_iff.mpr (Or.inr (Or.inl rfl))
  nullType_sub C := appB_sub_iff.mpr (Or.inr (Or.inr rfl))
  fields_mono {C D} hsub := by
    rw [appB_sub_iff] at hsub
    rcases hsub with rfl | rfl | rfl
    · exact Finset.Subset.refl _
    · exact Finset.empty_subset _
    · cases C <;> decide
  methods_mono {C D} hsub := by
    rw [appB_sub_iff] at hsub
    rcases hsub with rfl | rfl | rfl
    · exact Finset.Subset.refl _
    · exact Finset.empty_subset _
    · cases C <;> decide
  mtable_isSome_iff C m := by cases C <;> cases m <;> decide
  args_override {C D m} hsub hm := by
    rw [appB_sub_iff] at hsub
    cases C <;> cases D <;> cases m
    all_goals
      first
      | rfl
      | (rw [FJProgram.args_eq_of_mtable rfl, FJProgram.args_eq_of_mtable rfl])
      | (exfalso; simp [appendixBProg] at hsub hm)
  args_nodup C m xs e hmt := by
    cases C <;> cases m <;> cases hmt
    all_goals simp [appendixBProg]
  body_closed C m xs e hmt := by
    cases C <;> cases m <;> cases hmt
    case cNode.mLast | cNull.mLast =>
      intro v hv
      simp [appBLastBody, appendixBProg] at hv ⊢
      tauto
    case cTest.mLinear | cNull.mLinear | cTest.mCyclic | cNull.mCyclic =>
      intro v hv
      simp [appBLinearBody, appBCyclicBody] at hv
  body_noNullType C m xs e hmt := by
    cases C <;> cases m <;> cases hmt
    all_goals
      simp [appBLastBody, appBLinearBody, appBCyclicBody, Expr.noNullType_letIn,
        Expr.noNullType_ifEq, appendixBProg]
  body_call_arity C m xs e hmt := by
    have hargsLast : appendixBProg.args .cNode .mLast = [] := FJProgram.args_eq_of_mtable rfl
    cases C <;> cases m <;> cases hmt
    case cNode.mLast | cNull.mLast =>
      simp only [appBLastBody, FJProgram.callArityValid_letIn_iff,
        FJProgram.callArityValid_ifEq_iff, FJProgram.callArityValid_call_iff, hargsLast]
      exact ⟨FJProgram.callArityValid_null _, FJProgram.callArityValid_getField _ _ _ _,
        FJProgram.callArityValid_var _ _, by decide, trivial⟩
    case cTest.mLinear | cNull.mLinear =>
      simp only [appBLinearBody, FJProgram.callArityValid_letIn_iff,
        FJProgram.callArityValid_call_iff, hargsLast]
      exact ⟨FJProgram.callArityValid_new _ _ _, FJProgram.callArityValid_new _ _ _,
        FJProgram.callArityValid_setField _ _ _ _ _, by decide, trivial⟩
    case cTest.mCyclic | cNull.mCyclic =>
      simp only [appBCyclicBody, FJProgram.callArityValid_letIn_iff,
        FJProgram.callArityValid_call_iff, hargsLast]
      exact ⟨FJProgram.callArityValid_new _ _ _,
        FJProgram.callArityValid_setField _ _ _ _ _, by decide, trivial⟩

/-- `appendixBProg` is standard FJ class-well-typed under `appendixBClassTypes`. -/
theorem appendixBProg_classWellTyped : appendixBProg.ClassWellTyped appendixBClassTypes where
  fieldType_sub _ _ := rfl
  paramTypes_sub _ _ := rfl
  retType_sub _ _ := appendixBProg.sub_refl _
  paramTypes_length C m xs e hmt := by
    cases C <;> cases m <;> cases hmt
    all_goals rfl
  method_body_typed C m xs e hmt := by
    have hthis : appendixBProg.thisVar = .vThis := rfl
    cases C <;> cases m <;> cases hmt
    case cNode.mLast | cNull.mLast =>
      refine ⟨.cNode, ?_, appendixBProg.sub_refl _⟩
      refine FJExprHasType.letIn FJExprHasType.null ?_
      refine FJExprHasType.letIn
        (FJExprHasType.getField (by simp [hthis, appB_sub_iff]) (by decide)) ?_
      refine FJExprHasType.ifEq
        FJExprHasType.var
        (FJExprHasType.call (by simp [appB_sub_iff, appendixBClassTypes]) (by decide)
          List.Forall₂.nil)
        (by simp [hthis, appB_sub_iff]) (appendixBProg.sub_refl _)
    case cTest.mLinear | cNull.mLinear =>
      refine ⟨.cNode, ?_, appendixBProg.sub_refl _⟩
      refine FJExprHasType.letIn (FJExprHasType.new (by decide)) ?_
      refine FJExprHasType.letIn (FJExprHasType.new (by decide)) ?_
      refine FJExprHasType.letIn
        (FJExprHasType.setField (by simp [appB_sub_iff]) (by decide)
          (by simp [appB_sub_iff, appendixBClassTypes])) ?_
      exact FJExprHasType.call (by simp [appB_sub_iff]) (by decide) List.Forall₂.nil
    case cTest.mCyclic | cNull.mCyclic =>
      refine ⟨.cNode, ?_, appendixBProg.sub_refl _⟩
      refine FJExprHasType.letIn (FJExprHasType.new (by decide)) ?_
      refine FJExprHasType.letIn
        (FJExprHasType.setField (by simp [appB_sub_iff]) (by decide)
          (by simp [appB_sub_iff, appendixBClassTypes])) ?_
      exact FJExprHasType.call (by simp [appB_sub_iff]) (by decide) List.Forall₂.nil

/-- The loop field graph `next̄ = ⟨next, {(next, next)}, next⟩` of Appendix B (`main.tex:1044`). -/
def appBNextBar : NonemptyFieldGraph AppBFld :=
  (NonemptyFieldGraph.single .fNext).concat (NonemptyFieldGraph.single .fNext)

/-- Atom `b.next̄` (`main.tex:1044, 1061`). -/
def appBAtomNextBar (b : Base AppBVar (Region AppBPos)) :
    Atom AppBVar (Region AppBPos) AppBFld :=
  ⟨b, .nonempty appBNextBar⟩

private lemma appBNextBar_concat_single :
    appBNextBar.concat (NonemptyFieldGraph.single .fNext) = appBNextBar := by
  ext <;> simp [appBNextBar]

private lemma single_concat_appBNextBar :
    (NonemptyFieldGraph.single .fNext).concat appBNextBar = appBNextBar := by
  ext <;> simp [appBNextBar]

/-- Expected fixed-point abstract method table `T*` for Appendix B (`main.tex:1050-1071`). -/
def appBExpectedT : AbstractMethodTable AppBVar AppBCls AppBFld AppBMtd AppBPos
  | .cNode, .mLast | .cNull, .mLast =>
    (.empty, {Atom.ofVar .vThis, Atom.varField .vThis .fNext, appBAtomNextBar (.var .vThis)})
  | .cTest, .mLinear | .cNull, .mLinear =>
    (AbstractTransform.singleConstr (NonemptyAtom.typField (.createdAt .p2) .fNext)
      {Atom.ofTyp (.createdAt .p1)},
     {Atom.ofTyp (.createdAt .p2), Atom.typField (.createdAt .p2) .fNext,
      appBAtomNextBar (.typ (.createdAt .p2))})
  | .cTest, .mCyclic | .cNull, .mCyclic =>
    (AbstractTransform.singleConstr (NonemptyAtom.typField (.createdAt .p3) .fNext)
      {Atom.ofTyp (.createdAt .p3)},
     {Atom.ofTyp (.createdAt .p3), Atom.typField (.createdAt .p3) .fNext,
      appBAtomNextBar (.typ (.createdAt .p3))})
  | _, _ => (.empty, ∅)

private lemma appB_substTerm_last_var (v : AppBVar)
    (θ : AbstractTransform AppBVar (Region AppBPos) AppBFld)
    (h1 : θ.assign .vThis = {Atom.ofVar v}) :
    substTerm θ {Atom.ofVar .vThis, Atom.varField .vThis .fNext, appBAtomNextBar (.var .vThis)} =
      {Atom.ofVar v, Atom.varField v .fNext, appBAtomNextBar (.var v)} := by
  rw [substTerm_insert, substTerm_insert, substTerm_singleton]
  have ha1 : substAtom θ (Atom.ofVar .vThis) = {Atom.ofVar v} := by
    rw [substAtom_ofVar, h1]
  have ha2 : substAtom θ (Atom.varField .vThis .fNext) = {Atom.varField v .fNext} := by
    have hvf : Atom.varField (Typ := Region AppBPos) AppBVar.vThis AppBFld.fNext =
        ⟨.var .vThis, .nonempty (NonemptyFieldGraph.single .fNext)⟩ := by
      ext <;> simp [FieldGraph.single_eq]
    rw [hvf, substAtom_var, h1, Term.singleton_concat]
    ext α
    simp only [Finset.mem_singleton]
    constructor <;> intro h <;> subst h <;> ext <;> simp [FieldGraph.single_eq]
  have ha3 : substAtom θ (appBAtomNextBar (.var .vThis)) = {appBAtomNextBar (.var v)} := by
    rw [appBAtomNextBar, substAtom_var, h1, Term.singleton_concat]
    ext α
    simp only [Finset.mem_singleton]
    constructor <;> intro h <;> subst h <;> ext <;> simp [appBAtomNextBar]
  rw [ha1, ha2, ha3]
  ext α
  simp [or_left_comm]

private lemma appB_analyze_last_expected :
    analyzeExpr appendixBProg appBExpectedT appBLastBody =
      (.empty,
        {Atom.ofVar .vThis, Atom.varField .vThis .fNext, appBAtomNextBar (.var .vThis)}) := by
  have hargsLast : appendixBProg.args .cNode .mLast = [] := FJProgram.args_eq_of_mtable rfl
  have hthis : appendixBProg.thisVar = .vThis := rfl
  simp only [appBLastBody, analyzeExpr_letIn, analyzeExpr_null, analyzeExpr_getField,
    analyzeExpr_ifEq, analyzeExpr_var, analyzeExpr_call, hargsLast, hthis]
  have hdropEmpty : ∀ σ : AbstractTransform AppBVar (Region AppBPos) AppBFld,
      (∀ κ, σ.constr κ = ∅) → σ.dropVars = .empty := by
    intro σ hσ
    ext x α
    · simp
    · simp [hσ]
  have hc1 : ∀ κ, ((appBExpectedT .cNode .mLast).1.comp
      (callBindTransform .vThis .vn [] [])).constr κ = ∅ := by
    intro κ
    ext α
    rw [AbstractTransform.mem_comp_constr_iff]
    simp [appBExpectedT, callBindTransform_constr]
  have hcall_t : substTerm (callBindTransform .vThis .vn [] [])
      (appBExpectedT .cNode .mLast).2 =
      {Atom.ofVar .vn, Atom.varField .vn .fNext, appBAtomNextBar (.var .vn)} :=
    appB_substTerm_last_var .vn (callBindTransform .vThis .vn [] [])
      (callBindTransform_assign_this _ _ _ _)
  simp only [pairComp_fst, pairComp_snd, pairJoin_fst, pairJoin_snd, hdropEmpty _ hc1, hcall_t]
  have hθn_assign :
      (AbstractTransform.singleAssign (Typ := Region AppBPos) (Fld := AppBFld)
        AppBVar.vn {Atom.varField AppBVar.vThis AppBFld.fNext}).comp .empty =
      AbstractTransform.singleAssign AppBVar.vn {Atom.varField AppBVar.vThis AppBFld.fNext} :=
    AbstractTransform.comp_empty_right _
  rw [hθn_assign]
  have hsub_if : substTerm
      (AbstractTransform.singleAssign .vn {Atom.varField .vThis .fNext})
      ({Atom.ofVar .vThis} ∪
        {Atom.ofVar .vn, Atom.varField .vn .fNext, appBAtomNextBar (.var .vn)}) =
      {Atom.ofVar .vThis, Atom.varField .vThis .fNext, appBAtomNextBar (.var .vThis)} := by
    rw [substTerm_union, substTerm_singleton, substAtom_ofVar,
      AbstractTransform.singleAssign_assign_ne (by decide : AppBVar.vThis ≠ .vn)]
    rw [substTerm_insert, substTerm_insert, substTerm_singleton, substAtom_ofVar,
      AbstractTransform.singleAssign_assign_self]
    have hs2 : substAtom
        (AbstractTransform.singleAssign .vn {Atom.varField .vThis .fNext})
        (Atom.varField .vn .fNext) = {appBAtomNextBar (.var .vThis)} := by
      have hvf : Atom.varField (Typ := Region AppBPos) AppBVar.vn AppBFld.fNext =
          ⟨.var .vn, .nonempty (NonemptyFieldGraph.single .fNext)⟩ := by
        ext <;> simp [FieldGraph.single_eq]
      rw [hvf, substAtom_var, AbstractTransform.singleAssign_assign_self, Term.singleton_concat]
      ext α
      simp only [Finset.mem_singleton]
      constructor <;> intro h <;> subst h <;> ext <;>
        simp [appBAtomNextBar, appBNextBar, FieldGraph.single_eq]
    have hs3 : substAtom
        (AbstractTransform.singleAssign .vn {Atom.varField .vThis .fNext})
        (appBAtomNextBar (.var .vn)) = {appBAtomNextBar (.var .vThis)} := by
      rw [appBAtomNextBar, substAtom_var, AbstractTransform.singleAssign_assign_self,
        Term.singleton_concat]
      ext α
      simp only [Finset.mem_singleton]
      constructor <;> intro h <;> subst h <;> ext <;>
        simp [appBAtomNextBar, FieldGraph.single_eq, single_concat_appBNextBar]
    rw [hs2, hs3]
    ext α
    simp [or_left_comm]
  have hc2 : ∀ κ, ((AbstractTransform.empty.join .empty).comp
      (AbstractTransform.singleAssign (Typ := Region AppBPos) AppBVar.vn
        {Atom.varField AppBVar.vThis AppBFld.fNext})).constr κ = ∅ := by
    intro κ
    ext α
    rw [AbstractTransform.mem_comp_constr_iff]
    simp
  rw [hsub_if, hdropEmpty _ hc2]
  have hθu : (AbstractTransform.singleAssign (Typ := Region AppBPos) (Fld := AppBFld)
      AppBVar.vu {Atom.ofTyp .null}).comp .empty =
      AbstractTransform.singleAssign AppBVar.vu {Atom.ofTyp .null} :=
    AbstractTransform.comp_empty_right _
  rw [hθu]
  refine Prod.ext ?_ ?_
  · apply hdropEmpty
    intro κ
    ext α
    rw [AbstractTransform.mem_comp_constr_iff]
    simp
  · rw [substTerm_insert, substTerm_insert, substTerm_singleton]
    have ha1 : substAtom (AbstractTransform.singleAssign (Typ := Region AppBPos) (Fld := AppBFld)
        AppBVar.vu {Atom.ofTyp Region.null})
        (Atom.ofVar AppBVar.vThis) = {Atom.ofVar AppBVar.vThis} := by
      rw [substAtom_ofVar, AbstractTransform.singleAssign_assign_ne (by decide)]
    have ha2 : substAtom (AbstractTransform.singleAssign (Typ := Region AppBPos) (Fld := AppBFld)
        AppBVar.vu {Atom.ofTyp Region.null})
        (Atom.varField AppBVar.vThis AppBFld.fNext) =
        {Atom.varField AppBVar.vThis AppBFld.fNext} := by
      have hvf : Atom.varField (Typ := Region AppBPos) AppBVar.vThis AppBFld.fNext =
          ⟨.var .vThis, .nonempty (NonemptyFieldGraph.single .fNext)⟩ := by
        ext <;> simp [FieldGraph.single_eq]
      rw [hvf, substAtom_var, AbstractTransform.singleAssign_assign_ne (by decide),
        Term.singleton_concat]
      ext α
      simp only [Finset.mem_singleton]
      constructor <;> intro h <;> subst h <;> ext <;> simp
    have ha3 : substAtom (AbstractTransform.singleAssign (Typ := Region AppBPos) (Fld := AppBFld)
        AppBVar.vu {Atom.ofTyp Region.null})
        (appBAtomNextBar (.var .vThis)) = {appBAtomNextBar (.var .vThis)} := by
      rw [appBAtomNextBar, substAtom_var, AbstractTransform.singleAssign_assign_ne (by decide),
        Term.singleton_concat]
      ext α
      simp only [Finset.mem_singleton]
      constructor <;> intro h <;> subst h <;> ext <;> simp
    rw [ha1, ha2, ha3]
    ext α
    simp [or_left_comm]

private lemma appB_analyze_linear_expected :
    analyzeExpr appendixBProg appBExpectedT appBLinearBody =
      appBExpectedT .cTest .mLinear := by
  have hargsLast : appendixBProg.args .cNode .mLast = [] := FJProgram.args_eq_of_mtable rfl
  have hthis : appendixBProg.thisVar = .vThis := rfl
  simp only [appBLinearBody, analyzeExpr_letIn, analyzeExpr_new, analyzeExpr_setField,
    analyzeExpr_call, hargsLast, hthis, pairComp_fst, pairComp_snd]
  have hcCall : ((appBExpectedT .cNode .mLast).1.comp
      (callBindTransform .vThis .vy [] [])).dropVars = .empty := by
    ext x α
    · simp
    · simp only [AbstractTransform.dropVars_constr, AbstractTransform.empty_constr,
        Finset.notMem_empty, iff_false]
      rw [AbstractTransform.mem_comp_constr_iff]
      simp [appBExpectedT, callBindTransform_constr]
  have htCall : substTerm (callBindTransform .vThis .vy [] [])
      (appBExpectedT .cNode .mLast).2 =
      {Atom.ofVar .vy, Atom.varField .vy .fNext, appBAtomNextBar (.var .vy)} :=
    appB_substTerm_last_var .vy (callBindTransform .vThis .vy [] [])
      (callBindTransform_assign_this _ _ _ _)
  rw [hcCall, htCall]
  have hstepU_c : (AbstractTransform.empty.comp
      ((AbstractTransform.singleAssign (Typ := Region AppBPos) AppBVar.vu
          {Atom.ofVar AppBVar.vx}).comp
        (AbstractTransform.singleConstr (NonemptyAtom.varField AppBVar.vy AppBFld.fNext)
          {Atom.ofVar AppBVar.vx}))).dropVars =
      AbstractTransform.singleConstr (NonemptyAtom.varField AppBVar.vy AppBFld.fNext)
        {Atom.ofVar AppBVar.vx} := by
    ext x α
    · simp
    · rw [AbstractTransform.dropVars_constr, AbstractTransform.comp_empty_left,
        AbstractTransform.mem_comp_constr_iff]
      simp
  have hstepU_t : substTerm
      ((AbstractTransform.singleAssign .vu {Atom.ofVar .vx}).comp
        (AbstractTransform.singleConstr (NonemptyAtom.varField .vy .fNext) {Atom.ofVar .vx}))
      {Atom.ofVar .vy, Atom.varField .vy .fNext, appBAtomNextBar (.var .vy)} =
      {Atom.ofVar .vy, Atom.varField .vy .fNext, appBAtomNextBar (.var .vy)} := by
    let θu : AbstractTransform AppBVar (Region AppBPos) AppBFld :=
      (AbstractTransform.singleAssign AppBVar.vu {Atom.ofVar AppBVar.vx}).comp
        (AbstractTransform.singleConstr (NonemptyAtom.varField AppBVar.vy AppBFld.fNext)
          {Atom.ofVar AppBVar.vx})
    change substTerm θu _ = _
    rw [substTerm_insert, substTerm_insert, substTerm_singleton]
    have hvy : θu.assign AppBVar.vy = {Atom.ofVar AppBVar.vy} := by
      simp [θu]
    have ha1 : substAtom θu (Atom.ofVar AppBVar.vy) = {Atom.ofVar AppBVar.vy} := by
      rw [substAtom_ofVar, hvy]
    have ha2 : substAtom θu (Atom.varField .vy .fNext) = {Atom.varField .vy .fNext} := by
      have hvf : Atom.varField (Typ := Region AppBPos) AppBVar.vy AppBFld.fNext =
          ⟨.var .vy, .nonempty (NonemptyFieldGraph.single .fNext)⟩ := by
        ext <;> simp [FieldGraph.single_eq]
      rw [hvf, substAtom_var, hvy, Term.singleton_concat]
      ext α; simp only [Finset.mem_singleton]
      constructor <;> intro h <;> subst h <;> ext <;> simp
    have ha3 : substAtom θu (appBAtomNextBar (.var .vy)) = {appBAtomNextBar (.var .vy)} := by
      rw [appBAtomNextBar, substAtom_var, hvy, Term.singleton_concat]
      ext α; simp only [Finset.mem_singleton]
      constructor <;> intro h <;> subst h <;> ext <;> simp
    rw [ha1, ha2, ha3]; ext α; simp [or_left_comm]
  rw [hstepU_c, hstepU_t]
  have hθy : (AbstractTransform.singleAssign (Typ := Region AppBPos) (Fld := AppBFld)
      AppBVar.vy {Atom.ofTyp (.createdAt .p2)}).comp .empty =
      AbstractTransform.singleAssign AppBVar.vy {Atom.ofTyp (.createdAt .p2)} :=
    AbstractTransform.comp_empty_right _
  rw [hθy]
  have hstepY_c :
      ((AbstractTransform.singleConstr (NonemptyAtom.varField AppBVar.vy AppBFld.fNext)
          {Atom.ofVar AppBVar.vx}).comp
        (AbstractTransform.singleAssign AppBVar.vy
          {Atom.ofTyp (Region.createdAt AppBPos.p2)})).dropVars =
      AbstractTransform.singleConstr
        (NonemptyAtom.typField (Region.createdAt AppBPos.p2) AppBFld.fNext)
        {Atom.ofVar AppBVar.vx} := by
    have hkeys : substConstrKeys
        (AbstractTransform.singleAssign (Typ := Region AppBPos) (Fld := AppBFld)
          AppBVar.vy {Atom.ofTyp (.createdAt .p2)})
        (NonemptyAtom.varField AppBVar.vy AppBFld.fNext) =
        {NonemptyAtom.typField (.createdAt .p2) AppBFld.fNext} := by
      rw [substConstrKeys_varField, AbstractTransform.singleAssign_assign_self,
        Term.singleton_concatNonempty]
      ext κ; simp only [Finset.mem_singleton]
      constructor <;> intro h <;> subst h <;> ext <;> simp
    ext x α
    · simp
    · rw [AbstractTransform.dropVars_constr, AbstractTransform.mem_comp_constr_iff]
      simp only [AbstractTransform.singleAssign_constr, Finset.notMem_empty, false_or]
      constructor
      · rintro ⟨κ', hκ', hα⟩
        by_cases hEq : κ' = NonemptyAtom.varField .vy .fNext
        · subst hEq
          rw [hkeys, Finset.mem_singleton] at hκ'
          subst hκ'
          simpa [AbstractTransform.singleAssign_assign_ne (by decide : AppBVar.vx ≠ .vy)] using hα
        · simp [hEq] at hα
      · intro hα
        by_cases hEq : x = NonemptyAtom.typField (.createdAt .p2) .fNext
        · subst hEq
          refine ⟨NonemptyAtom.varField .vy .fNext,
            by rw [hkeys]; exact Finset.mem_singleton_self _, ?_⟩
          simpa [AbstractTransform.singleAssign_assign_ne (by decide : AppBVar.vx ≠ .vy)] using hα
        · simp [hEq] at hα
  have hstepY_t : substTerm
      (AbstractTransform.singleAssign AppBVar.vy {Atom.ofTyp (Region.createdAt AppBPos.p2)})
      {Atom.ofVar .vy, Atom.varField .vy .fNext, appBAtomNextBar (.var .vy)} =
      {Atom.ofTyp (.createdAt .p2), Atom.typField (.createdAt .p2) .fNext,
        appBAtomNextBar (.typ (.createdAt .p2))} := by
    let θy : AbstractTransform AppBVar (Region AppBPos) AppBFld :=
      AbstractTransform.singleAssign AppBVar.vy {Atom.ofTyp (Region.createdAt AppBPos.p2)}
    change substTerm θy _ = _
    rw [substTerm_insert, substTerm_insert, substTerm_singleton]
    have ha1 : substAtom θy (Atom.ofVar AppBVar.vy) =
        {Atom.ofTyp (Region.createdAt AppBPos.p2)} := by
      rw [substAtom_ofVar, AbstractTransform.singleAssign_assign_self]
    have ha2 : substAtom θy (Atom.varField .vy .fNext) =
        {Atom.typField (.createdAt .p2) .fNext} := by
      have hvf : Atom.varField (Typ := Region AppBPos) AppBVar.vy AppBFld.fNext =
          ⟨.var .vy, .nonempty (NonemptyFieldGraph.single .fNext)⟩ := by
        ext <;> simp [FieldGraph.single_eq]
      rw [hvf, substAtom_var, AbstractTransform.singleAssign_assign_self, Term.singleton_concat]
      ext α; simp only [Finset.mem_singleton]
      constructor <;> intro h <;> subst h <;> ext <;> simp
    have ha3 : substAtom θy (appBAtomNextBar (.var .vy)) =
        {appBAtomNextBar (.typ (.createdAt .p2))} := by
      rw [appBAtomNextBar, substAtom_var, AbstractTransform.singleAssign_assign_self,
        Term.singleton_concat]
      ext α; simp only [Finset.mem_singleton]
      constructor <;> intro h <;> subst h <;> ext <;> simp [appBAtomNextBar]
    rw [ha1, ha2, ha3]; ext α; simp [or_left_comm]
  rw [hstepY_c, hstepY_t]
  have hθx : (AbstractTransform.singleAssign (Typ := Region AppBPos) (Fld := AppBFld)
      AppBVar.vx {Atom.ofTyp (.createdAt .p1)}).comp .empty =
      AbstractTransform.singleAssign AppBVar.vx {Atom.ofTyp (.createdAt .p1)} :=
    AbstractTransform.comp_empty_right _
  rw [hθx]
  refine Prod.ext ?_ ?_
  · ext x α
    · simp [appBExpectedT]
    · rw [AbstractTransform.dropVars_constr, AbstractTransform.mem_comp_constr_iff]
      simp only [AbstractTransform.singleAssign_constr, Finset.notMem_empty, false_or]
      constructor
      · rintro ⟨κ', hκ', hα⟩
        by_cases hEq : κ' = NonemptyAtom.typField (.createdAt .p2) .fNext
        · subst hEq
          rw [substConstrKeys_typField, Finset.mem_singleton] at hκ'
          subst hκ'
          simpa [appBExpectedT] using hα
        · simp [hEq] at hα
      · intro hα
        by_cases hEq : x = NonemptyAtom.typField (.createdAt .p2) .fNext
        · subst hEq
          refine ⟨NonemptyAtom.typField (.createdAt .p2) .fNext,
            by rw [substConstrKeys_typField]; exact Finset.mem_singleton_self _, ?_⟩
          simpa [appBExpectedT] using hα
        · simp [appBExpectedT, hEq] at hα
  · rw [substTerm_insert, substTerm_insert, substTerm_singleton]
    have h1 : substAtom (AbstractTransform.singleAssign (Fld := AppBFld) AppBVar.vx
        {Atom.ofTyp (Region.createdAt AppBPos.p1)})
        (Atom.ofTyp (Region.createdAt AppBPos.p2)) =
        {Atom.ofTyp (Region.createdAt AppBPos.p2)} := substAtom_ofTyp _ _
    have h2 : substAtom (AbstractTransform.singleAssign (Fld := AppBFld) AppBVar.vx
        {Atom.ofTyp (Region.createdAt AppBPos.p1)})
        (Atom.typField (Region.createdAt AppBPos.p2) AppBFld.fNext) =
        {Atom.typField (Region.createdAt AppBPos.p2) AppBFld.fNext} := by
      have htf : Atom.typField (Var := AppBVar) (Region.createdAt AppBPos.p2) AppBFld.fNext =
          ⟨.typ (.createdAt .p2), .nonempty (NonemptyFieldGraph.single .fNext)⟩ := by
        ext <;> simp [FieldGraph.single_eq]
      rw [htf, substAtom_typ]
    have h3 : substAtom (AbstractTransform.singleAssign (Fld := AppBFld) AppBVar.vx
        {Atom.ofTyp (Region.createdAt AppBPos.p1)})
        (appBAtomNextBar (.typ (.createdAt .p2))) = {appBAtomNextBar (.typ (.createdAt .p2))} := by
      rw [appBAtomNextBar, substAtom_typ]
    rw [h1, h2, h3]
    ext α
    simp [appBExpectedT, or_left_comm]

private lemma appB_analyze_cyclic_expected :
    analyzeExpr appendixBProg appBExpectedT appBCyclicBody =
      appBExpectedT .cTest .mCyclic := by
  have hargsLast : appendixBProg.args .cNode .mLast = [] := FJProgram.args_eq_of_mtable rfl
  have hthis : appendixBProg.thisVar = .vThis := rfl
  simp only [appBCyclicBody, analyzeExpr_letIn, analyzeExpr_new, analyzeExpr_setField,
    analyzeExpr_call, hargsLast, hthis, pairComp_fst, pairComp_snd]
  have hcCall : ((appBExpectedT .cNode .mLast).1.comp
      (callBindTransform .vThis .vz [] [])).dropVars = .empty := by
    ext x α
    · simp
    · simp only [AbstractTransform.dropVars_constr, AbstractTransform.empty_constr,
        Finset.notMem_empty, iff_false]
      rw [AbstractTransform.mem_comp_constr_iff]
      simp [appBExpectedT, callBindTransform_constr]
  have htCall : substTerm (callBindTransform .vThis .vz [] [])
      (appBExpectedT .cNode .mLast).2 =
      {Atom.ofVar .vz, Atom.varField .vz .fNext, appBAtomNextBar (.var .vz)} :=
    appB_substTerm_last_var .vz (callBindTransform .vThis .vz [] [])
      (callBindTransform_assign_this _ _ _ _)
  rw [hcCall, htCall]
  have hstepU_c : (AbstractTransform.empty.comp
      ((AbstractTransform.singleAssign (Typ := Region AppBPos) AppBVar.vu
          {Atom.ofVar AppBVar.vz}).comp
        (AbstractTransform.singleConstr (NonemptyAtom.varField AppBVar.vz AppBFld.fNext)
          {Atom.ofVar AppBVar.vz}))).dropVars =
      AbstractTransform.singleConstr (NonemptyAtom.varField AppBVar.vz AppBFld.fNext)
        {Atom.ofVar AppBVar.vz} := by
    ext x α
    · simp
    · rw [AbstractTransform.dropVars_constr, AbstractTransform.comp_empty_left,
        AbstractTransform.mem_comp_constr_iff]
      simp
  have hstepU_t : substTerm
      ((AbstractTransform.singleAssign .vu {Atom.ofVar .vz}).comp
        (AbstractTransform.singleConstr (NonemptyAtom.varField .vz .fNext) {Atom.ofVar .vz}))
      {Atom.ofVar .vz, Atom.varField .vz .fNext, appBAtomNextBar (.var .vz)} =
      {Atom.ofVar .vz, Atom.varField .vz .fNext, appBAtomNextBar (.var .vz)} := by
    let θu : AbstractTransform AppBVar (Region AppBPos) AppBFld :=
      (AbstractTransform.singleAssign AppBVar.vu {Atom.ofVar AppBVar.vz}).comp
        (AbstractTransform.singleConstr (NonemptyAtom.varField AppBVar.vz AppBFld.fNext)
          {Atom.ofVar AppBVar.vz})
    change substTerm θu _ = _
    rw [substTerm_insert, substTerm_insert, substTerm_singleton]
    have hvz : θu.assign AppBVar.vz = {Atom.ofVar AppBVar.vz} := by
      simp [θu]
    have ha1 : substAtom θu (Atom.ofVar AppBVar.vz) = {Atom.ofVar AppBVar.vz} := by
      rw [substAtom_ofVar, hvz]
    have ha2 : substAtom θu (Atom.varField .vz .fNext) = {Atom.varField .vz .fNext} := by
      have hvf : Atom.varField (Typ := Region AppBPos) AppBVar.vz AppBFld.fNext =
          ⟨.var .vz, .nonempty (NonemptyFieldGraph.single .fNext)⟩ := by
        ext <;> simp [FieldGraph.single_eq]
      rw [hvf, substAtom_var, hvz, Term.singleton_concat]
      ext α; simp only [Finset.mem_singleton]
      constructor <;> intro h <;> subst h <;> ext <;> simp
    have ha3 : substAtom θu (appBAtomNextBar (.var .vz)) = {appBAtomNextBar (.var .vz)} := by
      rw [appBAtomNextBar, substAtom_var, hvz, Term.singleton_concat]
      ext α; simp only [Finset.mem_singleton]
      constructor <;> intro h <;> subst h <;> ext <;> simp
    rw [ha1, ha2, ha3]; ext α; simp [or_left_comm]
  rw [hstepU_c, hstepU_t]
  have hθz : (AbstractTransform.singleAssign (Typ := Region AppBPos) (Fld := AppBFld)
      AppBVar.vz {Atom.ofTyp (.createdAt .p3)}).comp .empty =
      AbstractTransform.singleAssign AppBVar.vz {Atom.ofTyp (.createdAt .p3)} :=
    AbstractTransform.comp_empty_right _
  rw [hθz]
  refine Prod.ext ?_ ?_
  · have hkeys : substConstrKeys
        (AbstractTransform.singleAssign (Typ := Region AppBPos) (Fld := AppBFld)
          AppBVar.vz {Atom.ofTyp (.createdAt .p3)})
        (NonemptyAtom.varField AppBVar.vz AppBFld.fNext) =
        {NonemptyAtom.typField (.createdAt .p3) AppBFld.fNext} := by
      rw [substConstrKeys_varField, AbstractTransform.singleAssign_assign_self,
        Term.singleton_concatNonempty]
      ext κ; simp only [Finset.mem_singleton]
      constructor <;> intro h <;> subst h <;> ext <;> simp
    ext x α
    · simp [appBExpectedT]
    · rw [AbstractTransform.dropVars_constr, AbstractTransform.mem_comp_constr_iff]
      simp only [AbstractTransform.singleAssign_constr, Finset.notMem_empty, false_or]
      constructor
      · rintro ⟨κ', hκ', hα⟩
        by_cases hEq : κ' = NonemptyAtom.varField .vz .fNext
        · subst hEq
          rw [hkeys, Finset.mem_singleton] at hκ'
          subst hκ'
          simpa [appBExpectedT] using hα
        · simp [hEq] at hα
      · intro hα
        by_cases hEq : x = NonemptyAtom.typField (.createdAt .p3) .fNext
        · subst hEq
          refine ⟨NonemptyAtom.varField .vz .fNext,
            by rw [hkeys]; exact Finset.mem_singleton_self _, ?_⟩
          simpa [appBExpectedT] using hα
        · simp [appBExpectedT, hEq] at hα
  · let θz : AbstractTransform AppBVar (Region AppBPos) AppBFld :=
      AbstractTransform.singleAssign AppBVar.vz {Atom.ofTyp (Region.createdAt AppBPos.p3)}
    change substTerm θz _ = _
    rw [substTerm_insert, substTerm_insert, substTerm_singleton]
    have ha1 : substAtom θz (Atom.ofVar AppBVar.vz) =
        {Atom.ofTyp (Region.createdAt AppBPos.p3)} := by
      rw [substAtom_ofVar, AbstractTransform.singleAssign_assign_self]
    have ha2 : substAtom θz (Atom.varField .vz .fNext) =
        {Atom.typField (.createdAt .p3) .fNext} := by
      have hvf : Atom.varField (Typ := Region AppBPos) AppBVar.vz AppBFld.fNext =
          ⟨.var .vz, .nonempty (NonemptyFieldGraph.single .fNext)⟩ := by
        ext <;> simp [FieldGraph.single_eq]
      rw [hvf, substAtom_var, AbstractTransform.singleAssign_assign_self, Term.singleton_concat]
      ext α; simp only [Finset.mem_singleton]
      constructor <;> intro h <;> subst h <;> ext <;> simp
    have ha3 : substAtom θz (appBAtomNextBar (.var .vz)) =
        {appBAtomNextBar (.typ (.createdAt .p3))} := by
      rw [appBAtomNextBar, substAtom_var, AbstractTransform.singleAssign_assign_self,
        Term.singleton_concat]
      ext α; simp only [Finset.mem_singleton]
      constructor <;> intro h <;> subst h <;> ext <;> simp [appBAtomNextBar]
    rw [ha1, ha2, ha3]; ext α; simp [appBExpectedT, or_left_comm]

/-- Exact fixed-point abstract method table for Appendix B (`main.tex:1050-1071`). -/
theorem appendixB_inferMethodTable :
    inferMethodTable appendixBProg = appBExpectedT := by
  have hle : inferMethodTable appendixBProg ≤ appBExpectedT := by
    refine inferMethodTable_le appendixBProg ?_ ?_
    · intro C m x
      cases C <;> cases m <;> simp [appBExpectedT]
    · have hbody : methodTableBodyStep appendixBProg appBExpectedT = appBExpectedT := by
        funext C m
        rw [methodTableBodyStep_apply]
        cases C <;> cases m
        · rfl
        · rfl
        · rfl
        · change pairJoin (appBExpectedT .cNull .mLast)
            (analyzeExpr appendixBProg appBExpectedT appBLastBody) = appBExpectedT .cNull .mLast
          rw [appB_analyze_last_expected]
          exact Prod.ext (by ext x a <;> simp [appBExpectedT]) (by simp [appBExpectedT])
        · change pairJoin (appBExpectedT .cNull .mLinear)
            (analyzeExpr appendixBProg appBExpectedT appBLinearBody) = appBExpectedT .cNull .mLinear
          rw [appB_analyze_linear_expected]
          exact Prod.ext (by ext x a <;> simp [appBExpectedT]) (by simp [appBExpectedT])
        · change pairJoin (appBExpectedT .cNull .mCyclic)
            (analyzeExpr appendixBProg appBExpectedT appBCyclicBody) = appBExpectedT .cNull .mCyclic
          rw [appB_analyze_cyclic_expected]
          exact Prod.ext (by ext x a <;> simp [appBExpectedT]) (by simp [appBExpectedT])
        · change pairJoin (appBExpectedT .cNode .mLast)
            (analyzeExpr appendixBProg appBExpectedT appBLastBody) = appBExpectedT .cNode .mLast
          rw [appB_analyze_last_expected]
          exact Prod.ext (by ext x a <;> simp [appBExpectedT]) (by simp [appBExpectedT])
        · rfl
        · rfl
        · rfl
        · change pairJoin (appBExpectedT .cTest .mLinear)
            (analyzeExpr appendixBProg appBExpectedT appBLinearBody) = appBExpectedT .cTest .mLinear
          rw [appB_analyze_linear_expected]
          exact Prod.ext (by ext x a <;> simp [appBExpectedT]) (by simp [appBExpectedT])
        · change pairJoin (appBExpectedT .cTest .mCyclic)
            (analyzeExpr appendixBProg appBExpectedT appBCyclicBody) = appBExpectedT .cTest .mCyclic
          rw [appB_analyze_cyclic_expected]
          exact Prod.ext (by ext x a <;> simp [appBExpectedT]) (by simp [appBExpectedT])
      rw [methodTableStep_eq, hbody]
      have hsubNode : ∀ D : AppBCls, appendixBProg.Sub D .cNode ↔ D = .cNode ∨ D = .cNull := by
        intro D; rw [appB_sub_iff]; cases D <;> decide
      have hsubTest : ∀ D : AppBCls, appendixBProg.Sub D .cTest ↔ D = .cTest ∨ D = .cNull := by
        intro D; rw [appB_sub_iff]; cases D <;> decide
      intro C m
      cases C with
      | cObj =>
        rw [methodTableSubStep_of_not_mem appendixBProg _ (by simp [appendixBProg])]
      | cNull =>
        rw [methodTableSubStep_of_sub_eq_self appendixBProg _ _ (fun D hD ↦ by
          rw [appB_sub_iff] at hD; cases D <;> simp_all)]
      | cNode =>
        cases m with
        | mLast =>
          rw [methodTableSubStep_eq_pairJoin_of_sub_pair appendixBProg _ (by decide) (by decide)
            hsubNode]
          exact ⟨by
            rw [pairJoin_fst, ← AbstractTransform.sup_eq_join]
            exact sup_le le_rfl (by simp [appBExpectedT]),
            by simp [appBExpectedT]⟩
        | mLinear | mCyclic =>
          rw [methodTableSubStep_of_not_mem appendixBProg _ (by decide)]
      | cTest =>
        cases m with
        | mLast =>
          rw [methodTableSubStep_of_not_mem appendixBProg _ (by decide)]
        | mLinear =>
          rw [methodTableSubStep_eq_pairJoin_of_sub_pair appendixBProg _ (by decide) (by decide)
            hsubTest]
          exact ⟨by
            rw [pairJoin_fst, ← AbstractTransform.sup_eq_join]
            exact sup_le le_rfl (by simp [appBExpectedT]),
            by simp [appBExpectedT]⟩
        | mCyclic =>
          rw [methodTableSubStep_eq_pairJoin_of_sub_pair appendixBProg _ (by decide) (by decide)
            hsubTest]
          exact ⟨by
            rw [pairJoin_fst, ← AbstractTransform.sup_eq_join]
            exact sup_le le_rfl (by simp [appBExpectedT]),
            by simp [appBExpectedT]⟩
  have hge : appBExpectedT ≤ inferMethodTable appendixBProg := by
    set T := inferMethodTable appendixBProg
    have hargsLast : appendixBProg.args .cNode .mLast = [] := FJProgram.args_eq_of_mtable rfl
    have hthis : appendixBProg.thisVar = .vThis := rfl
    have hlast_le := analyzeExpr_le_inferMethodTable appendixBProg appendixBProg_wellFormed
      (C := .cNode) (m := .mLast) (xs := []) (e := appBLastBody) rfl
    have hT_this : Atom.ofVar .vThis ∈ (T .cNode .mLast).2 := by
      have h1 : Atom.ofVar .vThis ∈ (analyzeExpr appendixBProg T appBLastBody).2 := by
        simp only [appBLastBody, analyzeExpr_letIn, analyzeExpr_null, analyzeExpr_getField,
          analyzeExpr_ifEq, analyzeExpr_var, analyzeExpr_call, pairComp_snd, pairJoin_snd,
          substTerm_union, substTerm_singleton, substAtom_ofVar,
          AbstractTransform.comp_empty_right,
          AbstractTransform.singleAssign_assign_ne (by decide : AppBVar.vThis ≠ .vn),
          AbstractTransform.singleAssign_assign_ne (by decide : AppBVar.vThis ≠ .vu),
          Finset.mem_union, Finset.mem_singleton]
        exact Or.inl trivial
      exact hlast_le.2 h1
    have hT_next : Atom.varField .vThis .fNext ∈ (T .cNode .mLast).2 := by
      have hcall1 : Atom.ofVar .vn ∈
          substTerm (callBindTransform .vThis .vn [] []) (T .cNode .mLast).2 := by
        have hm := substTerm_mono (le_rfl : callBindTransform .vThis .vn [] [] ≤ _)
          (Finset.singleton_subset_iff.mpr hT_this)
        apply hm
        simp [callBindTransform_assign_this]
      have h1 : Atom.varField .vThis .fNext ∈ (analyzeExpr appendixBProg T appBLastBody).2 := by
        simp only [appBLastBody, analyzeExpr_letIn, analyzeExpr_null, analyzeExpr_getField,
          analyzeExpr_ifEq, analyzeExpr_var, analyzeExpr_call, hargsLast, hthis, pairComp_snd,
          pairJoin_snd, AbstractTransform.comp_empty_right]
        have hm1 : Atom.varField .vThis .fNext ∈
            substTerm (AbstractTransform.singleAssign .vn {Atom.varField .vThis .fNext})
              ({Atom.ofVar .vThis} ∪
                substTerm (callBindTransform .vThis .vn [] []) (T .cNode .mLast).2) := by
          rw [substTerm_union]
          apply Finset.mem_union_right
          have hsub := substTerm_mono
            (le_rfl : AbstractTransform.singleAssign .vn {Atom.varField .vThis .fNext} ≤ _)
            (Finset.singleton_subset_iff.mpr hcall1)
          apply hsub
          simp
        have hsub2 := substTerm_mono
          (le_rfl : AbstractTransform.singleAssign .vu {Atom.ofTyp .null} ≤ _)
          (Finset.singleton_subset_iff.mpr hm1)
        apply hsub2
        have hvf : Atom.varField (Typ := Region AppBPos) AppBVar.vThis AppBFld.fNext =
            ⟨.var .vThis, .nonempty (NonemptyFieldGraph.single .fNext)⟩ := by
          ext <;> simp [FieldGraph.single_eq]
        rw [substTerm_singleton, hvf, substAtom_var,
          AbstractTransform.singleAssign_assign_ne (by decide), Term.singleton_concat]
        simp only [Finset.mem_singleton]
        ext <;> simp
      exact hlast_le.2 h1
    have hT_bar : appBAtomNextBar (.var .vThis) ∈ (T .cNode .mLast).2 := by
      have hcall2 : Atom.varField .vn .fNext ∈
          substTerm (callBindTransform .vThis .vn [] []) (T .cNode .mLast).2 := by
        have hm := substTerm_mono (le_rfl : callBindTransform .vThis .vn [] [] ≤ _)
          (Finset.singleton_subset_iff.mpr hT_next)
        apply hm
        have hvf : Atom.varField (Typ := Region AppBPos) AppBVar.vThis AppBFld.fNext =
            ⟨.var .vThis, .nonempty (NonemptyFieldGraph.single .fNext)⟩ := by
          ext <;> simp [FieldGraph.single_eq]
        rw [substTerm_singleton, hvf, substAtom_var, callBindTransform_assign_this,
          Term.singleton_concat]
        simp only [Finset.mem_singleton]
        ext <;> simp [FieldGraph.single_eq]
      have h1 : appBAtomNextBar (.var .vThis) ∈ (analyzeExpr appendixBProg T appBLastBody).2 := by
        simp only [appBLastBody, analyzeExpr_letIn, analyzeExpr_null, analyzeExpr_getField,
          analyzeExpr_ifEq, analyzeExpr_var, analyzeExpr_call, hargsLast, hthis, pairComp_snd,
          pairJoin_snd, AbstractTransform.comp_empty_right]
        have hm1 : appBAtomNextBar (.var .vThis) ∈
            substTerm (AbstractTransform.singleAssign .vn {Atom.varField .vThis .fNext})
              ({Atom.ofVar .vThis} ∪
                substTerm (callBindTransform .vThis .vn [] []) (T .cNode .mLast).2) := by
          rw [substTerm_union]
          apply Finset.mem_union_right
          have hsub := substTerm_mono
            (le_rfl : AbstractTransform.singleAssign .vn {Atom.varField .vThis .fNext} ≤ _)
            (Finset.singleton_subset_iff.mpr hcall2)
          apply hsub
          have hvf : Atom.varField (Typ := Region AppBPos) AppBVar.vn AppBFld.fNext =
              ⟨.var .vn, .nonempty (NonemptyFieldGraph.single .fNext)⟩ := by
            ext <;> simp [FieldGraph.single_eq]
          rw [substTerm_singleton, hvf, substAtom_var,
            AbstractTransform.singleAssign_assign_self, Term.singleton_concat]
          simp only [Finset.mem_singleton]
          ext <;> simp [appBAtomNextBar, appBNextBar, FieldGraph.single_eq]
        have hsub2 := substTerm_mono
          (le_rfl : AbstractTransform.singleAssign .vu {Atom.ofTyp .null} ≤ _)
          (Finset.singleton_subset_iff.mpr hm1)
        apply hsub2
        rw [substTerm_singleton, appBAtomNextBar, substAtom_var,
          AbstractTransform.singleAssign_assign_ne (by decide), Term.singleton_concat]
        simp only [Finset.mem_singleton]
        ext <;> simp
      exact hlast_le.2 h1
    have hLastEq : appBExpectedT .cNode .mLast ≤ T .cNode .mLast := by
      refine ⟨?_, ?_⟩
      · rw [AbstractTransform.le_iff]
        refine ⟨fun x ↦ by rw [inferMethodTable_assign]; simp [appBExpectedT],
          fun _ ↦ by simp [appBExpectedT]⟩
      · intro α hα
        simp only [appBExpectedT, Finset.mem_insert, Finset.mem_singleton] at hα
        rcases hα with rfl | rfl | rfl
        · exact hT_this
        · exact hT_next
        · exact hT_bar
    have hLastEq' : T .cNode .mLast = appBExpectedT .cNode .mLast :=
      le_antisymm (hle .cNode .mLast) hLastEq
    have hLinEq : appBExpectedT .cTest .mLinear ≤ T .cTest .mLinear := by
      have hlin := analyzeExpr_le_inferMethodTable appendixBProg appendixBProg_wellFormed
        (C := .cTest) (m := .mLinear) (xs := []) (e := appBLinearBody) rfl
      have hsame : analyzeExpr appendixBProg T appBLinearBody =
          analyzeExpr appendixBProg appBExpectedT appBLinearBody := by
        simp [appBLinearBody, hLastEq']
      rw [hsame, appB_analyze_linear_expected] at hlin
      exact hlin
    have hCycEq : appBExpectedT .cTest .mCyclic ≤ T .cTest .mCyclic := by
      have hcyc := analyzeExpr_le_inferMethodTable appendixBProg appendixBProg_wellFormed
        (C := .cTest) (m := .mCyclic) (xs := []) (e := appBCyclicBody) rfl
      have hsame : analyzeExpr appendixBProg T appBCyclicBody =
          analyzeExpr appendixBProg appBExpectedT appBCyclicBody := by
        simp [appBCyclicBody, hLastEq']
      rw [hsame, appB_analyze_cyclic_expected] at hcyc
      exact hcyc
    have hNullLast : appBExpectedT .cNull .mLast ≤ T .cNull .mLast := by
      have h1 := analyzeExpr_le_inferMethodTable appendixBProg appendixBProg_wellFormed
        (C := .cNull) (m := .mLast) (xs := []) (e := appBLastBody) rfl
      have hsame : analyzeExpr appendixBProg T appBLastBody =
          analyzeExpr appendixBProg appBExpectedT appBLastBody := by
        simp [appBLastBody, hLastEq']
      rw [hsame, appB_analyze_last_expected] at h1
      exact h1
    have hNullLin : appBExpectedT .cNull .mLinear ≤ T .cNull .mLinear := by
      have h1 := analyzeExpr_le_inferMethodTable appendixBProg appendixBProg_wellFormed
        (C := .cNull) (m := .mLinear) (xs := []) (e := appBLinearBody) rfl
      have hsame : analyzeExpr appendixBProg T appBLinearBody =
          analyzeExpr appendixBProg appBExpectedT appBLinearBody := by
        simp [appBLinearBody, hLastEq']
      rw [hsame, appB_analyze_linear_expected] at h1
      exact h1
    have hNullCyc : appBExpectedT .cNull .mCyclic ≤ T .cNull .mCyclic := by
      have h1 := analyzeExpr_le_inferMethodTable appendixBProg appendixBProg_wellFormed
        (C := .cNull) (m := .mCyclic) (xs := []) (e := appBCyclicBody) rfl
      have hsame : analyzeExpr appendixBProg T appBCyclicBody =
          analyzeExpr appendixBProg appBExpectedT appBCyclicBody := by
        simp [appBCyclicBody, hLastEq']
      rw [hsame, appB_analyze_cyclic_expected] at h1
      exact h1
    have hEmptyLe : ∀ C m, appBExpectedT C m = (.empty, ∅) → appBExpectedT C m ≤ T C m := by
      intro C m hEq
      rw [hEq]
      refine ⟨?_, Finset.empty_subset _⟩
      rw [AbstractTransform.le_iff]
      exact ⟨fun x ↦ by rw [inferMethodTable_assign]; simp, fun _ ↦ by simp⟩
    intro C m
    cases C <;> cases m
    · exact hEmptyLe _ _ rfl
    · exact hEmptyLe _ _ rfl
    · exact hEmptyLe _ _ rfl
    · exact hNullLast
    · exact hNullLin
    · exact hNullCyc
    · exact hLastEq
    · exact hEmptyLe _ _ rfl
    · exact hEmptyLe _ _ rfl
    · exact hEmptyLe _ _ rfl
    · exact hLinEq
    · exact hCycEq
  exact le_antisymm hle hge

/-- Appendix B (`main.tex:1051`): `inferMethodTable` computes
`T(Node, last).2 = {this, this.next, this.next̄}`. -/
theorem appendixB_last_methodTable :
    (inferMethodTable appendixBProg .cNode .mLast).2 =
      {Atom.ofVar .vThis, Atom.varField .vThis .fNext, appBAtomNextBar (.var .vThis)} := by
  rw [appendixB_inferMethodTable]
  rfl

private def appBFieldEnv (extra : Set (Region AppBPos)) :
    FieldEnv (Region AppBPos) AppBFld (allFlds AppBFld AppBPos) where
  val
    | .createdAt .p2, .fNext, _ => {.createdAt .p1} ∪ extra
    | .createdAt .p3, .fNext, _ => {.createdAt .p3} ∪ extra
    | _, .fNext, _ => extra

private lemma appB_inferField_eq
    (initF : FieldEnv (Region AppBPos) AppBFld (allFlds AppBFld AppBPos))
    (extra : Set (Region AppBPos))
    (hinit : ∀ r f hf, initF.val r f hf = extra) :
    inferClassTableField appendixBProg initF = appBFieldEnv extra := by
  apply le_antisymm
  · refine inferClassTableField_le appendixBProg initF (appBFieldEnv extra) ?_ ?_
    · intro r f hf x hx
      rw [hinit] at hx
      cases r with
      | null => exact hx
      | createdAt p => cases p <;> cases f <;> simp [appBFieldEnv, hx]
    · intro C m r ss _
      refine evalTransform_fpart_le (allFlds AppBFld AppBPos) le_rfl ?_
      intro A f hf s hs
      rw [mem_phiStepField_iff] at hs
      rcases hs with hs | ⟨κ, htail, ⟨B, hB, hreach⟩, hmem⟩
      · exact hs
      · rw [appendixB_inferMethodTable] at hmem
        cases f
        cases C <;> cases m <;> simp only [appBExpectedT, AbstractTransform.empty_constr,
          evalTerm_empty, Set.mem_empty_iff_false] at hmem
        · by_cases hκ : κ = NonemptyAtom.typField (.createdAt .p2) .fNext
          · subst hκ
            simp only [NonemptyAtom.typField_base, NonemptyAtom.typField_graph,
              NonemptyFieldGraph.single_head, NonemptyFieldGraph.single_edges,
              evalAtom_mk_typ_empty, Set.mem_singleton_iff, reachableFields_empty_edges,
              Prod.mk.injEq] at hB hreach
            subst hB
            rcases hreach with ⟨rfl, _⟩
            simp only [AbstractTransform.singleConstr_constr_self, evalTerm_singleton,
              evalAtom_ofTyp, Set.mem_singleton_iff] at hmem
            subst hmem
            exact Or.inl rfl
          · simp [hκ] at hmem
        · by_cases hκ : κ = NonemptyAtom.typField (.createdAt .p3) .fNext
          · subst hκ
            simp only [NonemptyAtom.typField_base, NonemptyAtom.typField_graph,
              NonemptyFieldGraph.single_head, NonemptyFieldGraph.single_edges,
              evalAtom_mk_typ_empty, Set.mem_singleton_iff, reachableFields_empty_edges,
              Prod.mk.injEq] at hB hreach
            subst hB
            rcases hreach with ⟨rfl, _⟩
            simp only [AbstractTransform.singleConstr_constr_self, evalTerm_singleton,
              evalAtom_ofTyp, Set.mem_singleton_iff] at hmem
            subst hmem
            exact Or.inl rfl
          · simp [hκ] at hmem
        · by_cases hκ : κ = NonemptyAtom.typField (.createdAt .p2) .fNext
          · subst hκ
            simp only [NonemptyAtom.typField_base, NonemptyAtom.typField_graph,
              NonemptyFieldGraph.single_head, NonemptyFieldGraph.single_edges,
              evalAtom_mk_typ_empty, Set.mem_singleton_iff, reachableFields_empty_edges,
              Prod.mk.injEq] at hB hreach
            subst hB
            rcases hreach with ⟨rfl, _⟩
            simp only [AbstractTransform.singleConstr_constr_self, evalTerm_singleton,
              evalAtom_ofTyp, Set.mem_singleton_iff] at hmem
            subst hmem
            exact Or.inl rfl
          · simp [hκ] at hmem
        · by_cases hκ : κ = NonemptyAtom.typField (.createdAt .p3) .fNext
          · subst hκ
            simp only [NonemptyAtom.typField_base, NonemptyAtom.typField_graph,
              NonemptyFieldGraph.single_head, NonemptyFieldGraph.single_edges,
              evalAtom_mk_typ_empty, Set.mem_singleton_iff, reachableFields_empty_edges,
              Prod.mk.injEq] at hB hreach
            subst hB
            rcases hreach with ⟨rfl, _⟩
            simp only [AbstractTransform.singleConstr_constr_self, evalTerm_singleton,
              evalAtom_ofTyp, Set.mem_singleton_iff] at hmem
            subst hmem
            exact Or.inl rfl
          · simp [hκ] at hmem
  · intro r f hf s hs
    cases f
    have hinitLe := initF_le_inferClassTableField appendixBProg initF r .fNext hf
    rw [hinit] at hinitLe
    cases r with
    | null => exact hinitLe hs
    | createdAt p =>
      cases p with
      | p1 => exact hinitLe hs
      | p2 =>
        rcases hs with rfl | hs
        · have hstep := evalTransform_method_fpart_le appendixBProg initF .cTest .mLinear .null []
            (by rw [FJProgram.args_eq_of_mtable (P := appendixBProg) (C := .cTest)
              (m := .mLinear) rfl]; rfl)
          apply hstep (.createdAt .p2) .fNext hf
          have hsub := evalTransform_fpart_constr_subset (allFlds AppBFld AppBPos)
            (inferMethodTable appendixBProg .cTest .mLinear).1
            ⟨methodRegionEnv appendixBProg.thisVar .null (appendixBProg.args .cTest .mLinear) [],
              inferClassTableField appendixBProg initF⟩
            (NonemptyAtom.typField (.createdAt .p2) .fNext)
            (A := .createdAt .p2) (B := .createdAt .p2) (f := .fNext) hf
            (by simp) (by simp) (by simp [reachableFields_empty_edges])
          apply hsub
          rw [appendixB_inferMethodTable]
          simp [appBExpectedT]
        · exact hinitLe hs
      | p3 =>
        rcases hs with rfl | hs
        · have hstep := evalTransform_method_fpart_le appendixBProg initF .cTest .mCyclic .null []
            (by rw [FJProgram.args_eq_of_mtable (P := appendixBProg) (C := .cTest)
              (m := .mCyclic) rfl]; rfl)
          apply hstep (.createdAt .p3) .fNext hf
          have hsub := evalTransform_fpart_constr_subset (allFlds AppBFld AppBPos)
            (inferMethodTable appendixBProg .cTest .mCyclic).1
            ⟨methodRegionEnv appendixBProg.thisVar .null (appendixBProg.args .cTest .mCyclic) [],
              inferClassTableField appendixBProg initF⟩
            (NonemptyAtom.typField (.createdAt .p3) .fNext)
            (A := .createdAt .p3) (B := .createdAt .p3) (f := .fNext) hf
            (by simp) (by simp) (by simp [reachableFields_empty_edges])
          apply hsub
          rw [appendixB_inferMethodTable]
          simp [appBExpectedT]
        · exact hinitLe hs

private lemma appB_evalAtom_nextBar
    (env : Env AppBVar (Region AppBPos) AppBFld (allFlds AppBFld AppBPos))
    (r : Region AppBPos) :
    evalAtom (allFlds AppBFld AppBPos) env (appBAtomNextBar (.typ r)) =
      ⋃ B ∈ { B | (B, AppBFld.fNext) ∈
        reachableFields (allFlds AppBFld AppBPos) r .fNext {(.fNext, .fNext)} env.fpart },
        env.fpart.lookup B .fNext := by
  rw [appBAtomNextBar, evalAtom_typ, evalTypAtom_nonempty]
  simp only [appBNextBar, NonemptyFieldGraph.concat_head, NonemptyFieldGraph.concat_tail,
    NonemptyFieldGraph.concat_edges, NonemptyFieldGraph.single_head,
    NonemptyFieldGraph.single_tail, NonemptyFieldGraph.single_edges, Finset.union_empty]
  rw [show (insert (AppBFld.fNext, AppBFld.fNext) ∅ : Finset (AppBFld × AppBFld)) =
    {(.fNext, .fNext)} from rfl]

/-- Appendix B (`main.tex:1069`) with zero initial field typing (`F₀ = ⊥`):
`Test.linear()` returns `{CreatedAt ℓ₁, CreatedAt ℓ₂}`. -/
theorem appendixB_linear_zeroInit (r : Region AppBPos) :
    (inferClassTableZero appendixBProg).M .cTest r .mLinear [] =
      {.createdAt .p1, .createdAt .p2} := by
  rw [inferClassTableZero_eq, inferClassTableWithInit_M, appendixB_inferMethodTable,
    appB_inferField_eq ⊥ ∅ (fun _ _ _ ↦ rfl)]
  simp only [appBExpectedT, evalTerm_insert, evalTerm_singleton, evalAtom_ofTyp, evalAtom_typField]
  have hreach : reachableFields (allFlds AppBFld AppBPos) (.createdAt .p2) .fNext
      {(.fNext, .fNext)} (appBFieldEnv ∅) =
      {(.createdAt .p2, .fNext), (.createdAt .p1, .fNext)} := by
    apply Set.Subset.antisymm
    · refine reachableFields_subset_of_closed _ (by simp) ?_
      intro B f C g hB hC _ _
      cases f; cases g
      rcases hB with hB | hB
      · cases hB
        rw [FieldEnv.lookup_of_mem _ (mem_allFlds _ _)] at hC
        rcases hC with rfl | hC
        · exact Or.inr rfl
        · exact False.elim hC
      · cases hB
        rw [FieldEnv.lookup_of_mem _ (mem_allFlds _ _)] at hC
        exact False.elim hC
    · intro p hp
      rcases hp with rfl | rfl
      · exact mem_reachableFields_self _ _ _ _ _
      · exact reachableFields_step_mem _ (mem_reachableFields_self _ _ _ _ _)
          (by rw [FieldEnv.lookup_of_mem _ (mem_allFlds _ _)]; exact Or.inl rfl)
          (Finset.mem_singleton_self _) (mem_allFlds _ _)
  have hbar : evalAtom (allFlds AppBFld AppBPos)
      ⟨methodRegionEnv appendixBProg.thisVar r (appendixBProg.args .cTest .mLinear) [],
        appBFieldEnv ∅⟩
      (appBAtomNextBar (.typ (.createdAt .p2))) = {.createdAt .p1} := by
    rw [appB_evalAtom_nextBar, hreach]
    ext s
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
      Prod.mk.injEq, and_true, exists_prop]
    constructor
    · rintro ⟨B, rfl | rfl, hmem⟩
      · rw [FieldEnv.lookup_of_mem _ (mem_allFlds _ _)] at hmem
        rcases hmem with rfl | hmem
        · rfl
        · exact False.elim hmem
      · rw [FieldEnv.lookup_of_mem _ (mem_allFlds _ _)] at hmem
        exact False.elim hmem
    · rintro rfl
      exact ⟨.createdAt .p2, Or.inl rfl,
        by rw [FieldEnv.lookup_of_mem _ (mem_allFlds _ _)]; exact Or.inl rfl⟩
  rw [hbar, Env.lookupField_eq, FieldEnv.lookup_of_mem _ (mem_allFlds _ _)]
  ext s
  simp [appBFieldEnv]

/-- Appendix B (`main.tex:1071`) with zero initial field typing (`F₀ = ⊥`):
`Test.cyclic()` returns `{CreatedAt ℓ₃}`. -/
theorem appendixB_cyclic_zeroInit (r : Region AppBPos) :
    (inferClassTableZero appendixBProg).M .cTest r .mCyclic [] = {.createdAt .p3} := by
  rw [inferClassTableZero_eq, inferClassTableWithInit_M, appendixB_inferMethodTable,
    appB_inferField_eq ⊥ ∅ (fun _ _ _ ↦ rfl)]
  simp only [appBExpectedT, evalTerm_insert, evalTerm_singleton, evalAtom_ofTyp, evalAtom_typField]
  have hreach : reachableFields (allFlds AppBFld AppBPos) (.createdAt .p3) .fNext
      {(.fNext, .fNext)} (appBFieldEnv ∅) = {(.createdAt .p3, .fNext)} := by
    apply Set.Subset.antisymm
    · refine reachableFields_subset_of_closed _ (by simp) ?_
      intro B f C g hB hC _ _
      cases f; cases g
      cases hB
      rw [FieldEnv.lookup_of_mem _ (mem_allFlds _ _)] at hC
      rcases hC with rfl | hC
      · rfl
      · exact False.elim hC
    · intro p hp
      rcases hp with rfl
      exact mem_reachableFields_self _ _ _ _ _
  have hbar : evalAtom (allFlds AppBFld AppBPos)
      ⟨methodRegionEnv appendixBProg.thisVar r (appendixBProg.args .cTest .mCyclic) [],
        appBFieldEnv ∅⟩
      (appBAtomNextBar (.typ (.createdAt .p3))) = {.createdAt .p3} := by
    rw [appB_evalAtom_nextBar, hreach]
    ext s
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq, and_true,
      exists_prop]
    constructor
    · rintro ⟨B, rfl, hmem⟩
      rw [FieldEnv.lookup_of_mem _ (mem_allFlds _ _)] at hmem
      rcases hmem with rfl | hmem
      · rfl
      · exact False.elim hmem
    · rintro rfl
      exact ⟨.createdAt .p3, rfl,
        by rw [FieldEnv.lookup_of_mem _ (mem_allFlds _ _)]; exact Or.inl rfl⟩
  rw [hbar, Env.lookupField_eq, FieldEnv.lookup_of_mem _ (mem_allFlds _ _)]
  ext s
  simp [appBFieldEnv]

/-- Appendix B (`main.tex:1065-1069`) with null-initialized field typing (`F₀(r, f) = {Null}`):
because `r₁.next` holds `Null` and `(r₁, next)` is reachable from `(r₂, next)` via `next̄`,
`Test.linear()` returns `{CreatedAt ℓ₁, CreatedAt ℓ₂, Null}`. -/
theorem appendixB_linear_nullInit (r : Region AppBPos) :
    (inferClassTable appendixBProg).M .cTest r .mLinear [] =
      {.createdAt .p1, .createdAt .p2, .null} := by
  rw [inferClassTable_eq, inferClassTableWithInit_M, appendixB_inferMethodTable,
    appB_inferField_eq (nullInitFieldEnv AppBFld AppBPos) {.null}
      (fun r f hf ↦ nullInitFieldEnv_val r f hf)]
  simp only [appBExpectedT, evalTerm_insert, evalTerm_singleton, evalAtom_ofTyp, evalAtom_typField]
  have hreach : reachableFields (allFlds AppBFld AppBPos) (.createdAt .p2) .fNext
      {(.fNext, .fNext)} (appBFieldEnv {.null}) =
      {(.createdAt .p2, .fNext), (.createdAt .p1, .fNext), (.null, .fNext)} := by
    apply Set.Subset.antisymm
    · refine reachableFields_subset_of_closed _ (by simp) ?_
      intro B f C g hB hC _ _
      cases f; cases g
      rcases hB with hB | hB | hB
      · cases hB
        rw [FieldEnv.lookup_of_mem _ (mem_allFlds _ _)] at hC
        rcases hC with rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      · cases hB
        rw [FieldEnv.lookup_of_mem _ (mem_allFlds _ _)] at hC
        rcases hC with rfl
        exact Or.inr (Or.inr rfl)
      · cases hB
        rw [FieldEnv.lookup_of_mem _ (mem_allFlds _ _)] at hC
        rcases hC with rfl
        exact Or.inr (Or.inr rfl)
    · intro p hp
      rcases hp with rfl | rfl | rfl
      · exact mem_reachableFields_self _ _ _ _ _
      · exact reachableFields_step_mem _ (mem_reachableFields_self _ _ _ _ _)
          (by rw [FieldEnv.lookup_of_mem _ (mem_allFlds _ _)]; exact Or.inl rfl)
          (Finset.mem_singleton_self _) (mem_allFlds _ _)
      · exact reachableFields_step_mem _ (mem_reachableFields_self _ _ _ _ _)
          (by rw [FieldEnv.lookup_of_mem _ (mem_allFlds _ _)]; exact Or.inr rfl)
          (Finset.mem_singleton_self _) (mem_allFlds _ _)
  have hbar : evalAtom (allFlds AppBFld AppBPos)
      ⟨methodRegionEnv appendixBProg.thisVar r (appendixBProg.args .cTest .mLinear) [],
        appBFieldEnv {.null}⟩
      (appBAtomNextBar (.typ (.createdAt .p2))) = {.createdAt .p1, .null} := by
    rw [appB_evalAtom_nextBar, hreach]
    ext s
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
      Prod.mk.injEq, and_true, exists_prop]
    constructor
    · rintro ⟨B, rfl | rfl | rfl, hmem⟩
      · rw [FieldEnv.lookup_of_mem _ (mem_allFlds _ _)] at hmem
        exact hmem
      · rw [FieldEnv.lookup_of_mem _ (mem_allFlds _ _)] at hmem
        exact Or.inr hmem
      · rw [FieldEnv.lookup_of_mem _ (mem_allFlds _ _)] at hmem
        exact Or.inr hmem
    · rintro (rfl | rfl)
      · exact ⟨.createdAt .p2, Or.inl rfl,
          by rw [FieldEnv.lookup_of_mem _ (mem_allFlds _ _)]; exact Or.inl rfl⟩
      · exact ⟨.createdAt .p1, Or.inr (Or.inl rfl),
          by rw [FieldEnv.lookup_of_mem _ (mem_allFlds _ _)]; rfl⟩
  rw [hbar, Env.lookupField_eq, FieldEnv.lookup_of_mem _ (mem_allFlds _ _)]
  ext s
  simp [appBFieldEnv, or_comm, or_assoc]

/-- Appendix B (`main.tex:1071`) with null-initialized field typing (`F₀(r, f) = {Null}`):
`Test.cyclic()` returns `{CreatedAt ℓ₃, Null}`. -/
theorem appendixB_cyclic_nullInit (r : Region AppBPos) :
    (inferClassTable appendixBProg).M .cTest r .mCyclic [] =
      {.createdAt .p3, .null} := by
  rw [inferClassTable_eq, inferClassTableWithInit_M, appendixB_inferMethodTable,
    appB_inferField_eq (nullInitFieldEnv AppBFld AppBPos) {.null}
      (fun r f hf ↦ nullInitFieldEnv_val r f hf)]
  simp only [appBExpectedT, evalTerm_insert, evalTerm_singleton, evalAtom_ofTyp, evalAtom_typField]
  have hreach : reachableFields (allFlds AppBFld AppBPos) (.createdAt .p3) .fNext
      {(.fNext, .fNext)} (appBFieldEnv {.null}) =
      {(.createdAt .p3, .fNext), (.null, .fNext)} := by
    apply Set.Subset.antisymm
    · refine reachableFields_subset_of_closed _ (by simp) ?_
      intro B f C g hB hC _ _
      cases f; cases g
      rcases hB with hB | hB
      · cases hB
        rw [FieldEnv.lookup_of_mem _ (mem_allFlds _ _)] at hC
        rcases hC with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
      · cases hB
        rw [FieldEnv.lookup_of_mem _ (mem_allFlds _ _)] at hC
        rcases hC with rfl
        exact Or.inr rfl
    · intro p hp
      rcases hp with rfl | rfl
      · exact mem_reachableFields_self _ _ _ _ _
      · exact reachableFields_step_mem _ (mem_reachableFields_self _ _ _ _ _)
          (by rw [FieldEnv.lookup_of_mem _ (mem_allFlds _ _)]; exact Or.inr rfl)
          (Finset.mem_singleton_self _) (mem_allFlds _ _)
  have hbar : evalAtom (allFlds AppBFld AppBPos)
      ⟨methodRegionEnv appendixBProg.thisVar r (appendixBProg.args .cTest .mCyclic) [],
        appBFieldEnv {.null}⟩
      (appBAtomNextBar (.typ (.createdAt .p3))) = {.createdAt .p3, .null} := by
    rw [appB_evalAtom_nextBar, hreach]
    ext s
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
      Prod.mk.injEq, and_true, exists_prop]
    constructor
    · rintro ⟨B, rfl | rfl, hmem⟩
      · rw [FieldEnv.lookup_of_mem _ (mem_allFlds _ _)] at hmem
        exact hmem
      · rw [FieldEnv.lookup_of_mem _ (mem_allFlds _ _)] at hmem
        exact Or.inr hmem
    · rintro (rfl | rfl)
      · exact ⟨.createdAt .p3, Or.inl rfl,
          by rw [FieldEnv.lookup_of_mem _ (mem_allFlds _ _)]; exact Or.inl rfl⟩
      · exact ⟨.null, Or.inr rfl,
          by rw [FieldEnv.lookup_of_mem _ (mem_allFlds _ _)]; rfl⟩
  rw [hbar, Env.lookupField_eq, FieldEnv.lookup_of_mem _ (mem_allFlds _ _)]
  ext s
  simp [appBFieldEnv, or_comm]

/-- Unconditional non-degenerate joint-hypothesis witness for **Theorem 3**
(`typeInference_wellTyped` and `typeInference_sound`): on the Appendix B multi-class recursive FJ
program `appendixBProg`, all standing hypotheses (`WellFormed`, `ClassWellTyped`, `FJExprHasType`,
`HeapClassWellTyped`, `StackClassWellTyped`, `HeapRegionWellTyped`, `InRegion`, and big-step `Eval`
of `Test.linear()`) are simultaneously satisfied and yield a runtime return value in region
`CreatedAt ℓ₁` belonging to `(inferClassTable appendixBProg).M Test (CreatedAt ℓ₁) linear []`. -/
theorem theorem3_joint_witness :
    appendixBProg.WellFormed ∧
    appendixBProg.ClassWellTyped appendixBClassTypes ∧
    appendixBProg.RegionWellTyped (inferClassTable appendixBProg) ∧
    ∃ H' v,
      Eval appendixBProg
        (updateHeap (fun _ ↦ none) 0 ⟨.cTest, .p1, fun _ ↦ .null⟩)
        (fun _ ↦ .loc 0)
        (.call .vThis .cTest .mLinear []) H' v ∧
      ∃ r' ∈ (inferClassTable appendixBProg).M .cTest (.createdAt .p1) .mLinear [],
        InRegion H' v r' := by
  let H0 : Heap AppBCls AppBFld AppBPos :=
    updateHeap (fun _ ↦ none) 0 ⟨.cTest, .p1, fun _ ↦ .null⟩
  let H1 : Heap AppBCls AppBFld AppBPos :=
    updateHeap H0 1 ⟨.cNode, .p1, fun _ ↦ .null⟩
  let H2 : Heap AppBCls AppBFld AppBPos :=
    updateHeap H1 2 ⟨.cNode, .p2, fun _ ↦ .null⟩
  let H3 : Heap AppBCls AppBFld AppBPos :=
    updateHeap H2 2 ⟨.cNode, .p2, updateVar (fun _ ↦ .null) .fNext (.loc 1)⟩
  have hevalLast1 : Eval appendixBProg H3
      (updateVar (bindVars (fun _ ↦ .null) [] ([] : List Val)) .vThis (.loc 1))
      appBLastBody H3 (.loc 1) := by
    refine Eval.letIn Eval.null ?_
    refine Eval.letIn
      (Eval.getField (l := 1) (o := ⟨.cNode, .p1, fun _ ↦ .null⟩)
        (by simp) (by simp [H3, H2, H1])) ?_
    refine Eval.ifEqTrue (by simp) ?_
    convert Eval.var (P := appendixBProg) (H := H3) (x := AppBVar.vThis) using 1
    simp
  have hevalLast2 : Eval appendixBProg H3
      (updateVar (bindVars (fun _ ↦ .null) [] ([] : List Val)) .vThis (.loc 2))
      appBLastBody H3 (.loc 1) := by
    refine Eval.letIn Eval.null ?_
    refine Eval.letIn
      (Eval.getField (l := 2) (o := ⟨.cNode, .p2, updateVar (fun _ ↦ .null) .fNext (.loc 1)⟩)
        (by simp) (by simp [H3])) ?_
    refine Eval.ifEqFalse (by simp) ?_
    exact Eval.call (l := 1) (o := ⟨.cNode, .p1, fun _ ↦ .null⟩)
      (by simp) (by simp [H3, H2, H1]) rfl rfl hevalLast1
  have hevalLin : Eval appendixBProg H0 (fun _ ↦ .loc 0)
      (.call .vThis .cTest .mLinear []) H3 (.loc 1) := by
    refine Eval.call (l := 0) (o := ⟨.cTest, .p1, fun _ ↦ .null⟩)
      rfl (by simp [H0]) rfl rfl ?_
    refine Eval.letIn (H₁ := H1) (v₁ := .loc 1) (Eval.new (l := 1) (by simp [H0])) ?_
    refine Eval.letIn (H₁ := H2) (v₁ := .loc 2) (Eval.new (l := 2) (by simp [H1, H0])) ?_
    refine Eval.letIn (H₁ := H3) (v₁ := .loc 1) ?_ ?_
    · have hvx : updateVar
          (updateVar
            (updateVar (bindVars (fun _ ↦ Val.null) ([] : List AppBVar)
              (List.map (fun _ ↦ Val.loc 0) ([] : List AppBVar)))
              appendixBProg.thisVar (.loc 0))
            .vx (.loc 1)) .vy (.loc 2) .vx = .loc 1 := by
        simp
      have hset := Eval.setField (P := appendixBProg) (H := H2)
        (ρ := updateVar (updateVar
          (updateVar (bindVars (fun _ ↦ Val.null) ([] : List AppBVar)
            (List.map (fun _ : AppBVar ↦ Val.loc 0) ([] : List AppBVar)))
            appendixBProg.thisVar (.loc 0))
          .vx (.loc 1)) .vy (.loc 2))
        (x := .vy) (C := .cNode) (f := .fNext) (y := .vx)
        (l := 2) (o := ⟨.cNode, .p2, fun _ ↦ .null⟩) (by simp) (by simp [H2])
      simpa [hvx, H3] using hset
    · exact Eval.call (l := 2)
        (o := ⟨.cNode, .p2, updateVar (fun _ ↦ .null) .fNext (.loc 1)⟩)
        (by simp) (by simp [H3]) rfl rfl hevalLast2
  have hfj : FJExprHasType appendixBProg appendixBClassTypes (fun _ ↦ .cTest)
      (.call .vThis .cTest .mLinear []) (appendixBClassTypes.retType .cTest .mLinear) :=
    FJExprHasType.call (appendixBProg.sub_refl _) (by decide) List.Forall₂.nil
  have hHC : HeapClassWellTyped appendixBProg appendixBClassTypes H0 := by
    rw [heapClassWellTyped_iff]
    intro l o hl f hf
    by_cases h0 : l = 0
    · subst h0
      simp only [H0, updateHeap_self, Option.some.injEq] at hl
      subst hl
      simp [appendixBProg] at hf
    · simp [H0, h0] at hl
  have hρC : StackClassWellTyped appendixBProg H0 (fun _ ↦ .cTest) (fun _ ↦ .loc 0)
      (Expr.call .vThis .cTest .mLinear [] :
        Expr AppBVar AppBCls AppBFld AppBMtd AppBPos).freeVars := by
    rw [stackClassWellTyped_iff]
    intro z _
    exact valHasClass_loc.mpr ⟨⟨.cTest, .p1, fun _ ↦ .null⟩, by simp [H0],
      appendixBProg.sub_refl _⟩
  have hHR : HeapRegionWellTyped appendixBProg (inferClassTable appendixBProg) H0 := by
    rw [heapRegionWellTyped_iff]
    intro l o hl f hf
    by_cases h0 : l = 0
    · subst h0
      simp only [H0, updateHeap_self, Option.some.injEq] at hl
      subst hl
      simp [appendixBProg] at hf
    · simp [H0, h0] at hl
  have hr : InRegion H0 (.loc 0) (.createdAt .p1) :=
    inRegion_loc.mpr ⟨⟨.cTest, .p1, fun _ ↦ .null⟩, by simp [H0], rfl⟩
  refine ⟨appendixBProg_wellFormed, appendixBProg_classWellTyped,
    typeInference_wellTyped appendixBProg appendixBProg_wellFormed,
    H3, .loc 1, hevalLin, ?_⟩
  exact typeInference_sound appendixBProg_wellFormed appendixBProg_classWellTyped
    hfj hHC hρC hHR hr List.Forall₂.nil hevalLin

end Papers.arxiv_2209_02147

end
