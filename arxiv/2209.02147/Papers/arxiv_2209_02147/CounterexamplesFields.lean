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
# Compiling Counterexamples to Empty Field Initialization and Class-Filtered `Fld(r)`

This module provides `sorry`-free disproofs under standard Lean axioms (with full
`FJProgram.WellFormed` and `FJProgram.ClassWellTyped` proofs) showing why the field-typing
refinements in `TypeInference.lean` are mathematically necessary for Theorem 3 (`main.tex:822-825`)
of Ulrich Schöpp and Chuangjie Xu, *Inferring Region Types via an Abstract Notion of Environment
Transformation* (`arXiv:2209.02147`):

1. **Uninitialized fields under `F₀ = ⊥` (`main.tex:321, 810, 823`)**: with empty initial field
   typing `F₀ = ⊥` (`inferClassTableZero`), reading an uninitialized field of a freshly allocated
   object (`let b = new^{p₁} Box in b^Box.val`) is Figure 2 well-typed with return type `∅`, yet
   evaluates to `null` (`Region.null ∉ ∅`), violating Theorem 3, Part 2.
2. **Class-filtered `Fld(r)` under downcasts (`main.tex:559, 736-738, 761-764`)**: because
   Figure 2's `[cast]` rule passes `R` unchanged without filtering by target class, restricting
   `Fld(r)` to fields of the allocation class causes Figure 2 `[set]` to fail on a well-typed
   downcast program for any method table `T` and any initial field typing `initF`.

## Main results

- `Papers.arxiv_2209_02147.uninitProg_wellFormed`,
  `Papers.arxiv_2209_02147.uninitProg_classWellTyped`,
  `Papers.arxiv_2209_02147.literal_inference_not_sound_uninitField`
- `Papers.arxiv_2209_02147.castProg_wellFormed`,
  `Papers.arxiv_2209_02147.castProg_classWellTyped`,
  `Papers.arxiv_2209_02147.classFiltered_inference_not_wellTyped_downcast`
-/

public section

namespace Papers.arxiv_2209_02147

/-! ### Counterexample 3: Uninitialized Fields under `F₀ = ⊥` (`main.tex:321, 810, 823`) -/

/-- Variables `{this, b}` for Counterexample 3. -/
inductive UninitVar
  | vThis | vb
  deriving DecidableEq

/-- Classes `{Object, NullType, Box}` for Counterexample 3. -/
inductive UninitCls
  | cObj | cNull | cBox
  deriving DecidableEq

/-- Single field `val` of `Box`. -/
inductive UninitFld
  | fVal
  deriving DecidableEq

/-- Single method `getVal` of `Box`. -/
inductive UninitMtd
  | mGetVal
  deriving DecidableEq

/-- Single allocation label `p₁` for Counterexample 3. -/
inductive UninitPos
  | p1
  deriving DecidableEq

instance : Fintype UninitVar where
  elems := {.vThis, .vb}
  complete x := by cases x <;> decide

instance : Fintype UninitCls where
  elems := {.cObj, .cNull, .cBox}
  complete c := by cases c <;> decide

instance : Fintype UninitFld where
  elems := {.fVal}
  complete f := by cases f; decide

instance : Fintype UninitPos where
  elems := {.p1}
  complete p := by cases p; decide

/-- Body of `Box.getVal()`: `let b = new^{p₁} Box in b^Box.val`. -/
def uninitBody : Expr UninitVar UninitCls UninitFld UninitMtd UninitPos :=
  .letIn .vb (.new .p1 .cBox) (.getField .vb .cBox .fVal)

/-- FJ program reading an uninitialized field of a freshly allocated object
(`main.tex:321, 810`). -/
def uninitProg : FJProgram UninitVar UninitCls UninitFld UninitMtd UninitPos where
  object := .cObj
  nullType := .cNull
  thisVar := .vThis
  immSub C D := (C = .cBox ∧ D = .cObj) ∨ (C = .cNull ∧ D = .cBox)
  fields
    | .cObj => ∅
    | .cBox => {.fVal}
    | .cNull => {.fVal}
  methods
    | .cObj => ∅
    | .cBox => {.mGetVal}
    | .cNull => {.mGetVal}
  mtable
    | .cBox, .mGetVal | .cNull, .mGetVal => some ([], uninitBody)
    | _, _ => none

/-- Standard FJ class signatures for `uninitProg`. -/
def uninitClassTypes : FJClassTypes UninitCls UninitFld UninitMtd where
  fieldType _ _ := .cBox
  paramTypes _ _ := []
  retType _ _ := .cBox

private lemma uninit_sub_iff {C D : UninitCls} :
    uninitProg.Sub C D ↔ C = D ∨ D = .cObj ∨ C = .cNull := by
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
      | cBox => exact Relation.ReflTransGen.single (Or.inl ⟨rfl, rfl⟩)
      | cNull =>
        exact Relation.ReflTransGen.trans
          (Relation.ReflTransGen.single (Or.inr ⟨rfl, rfl⟩))
          (Relation.ReflTransGen.single (Or.inl ⟨rfl, rfl⟩))
    · cases D with
      | cNull => exact Relation.ReflTransGen.refl
      | cBox => exact Relation.ReflTransGen.single (Or.inr ⟨rfl, rfl⟩)
      | cObj =>
        exact Relation.ReflTransGen.trans
          (Relation.ReflTransGen.single (Or.inr ⟨rfl, rfl⟩))
          (Relation.ReflTransGen.single (Or.inl ⟨rfl, rfl⟩))

/-- `uninitProg` is well-formed. -/
theorem uninitProg_wellFormed : uninitProg.WellFormed where
  sub_object C := uninit_sub_iff.mpr (Or.inr (Or.inl rfl))
  nullType_sub C := uninit_sub_iff.mpr (Or.inr (Or.inr rfl))
  fields_mono {C D} hsub := by
    rw [uninit_sub_iff] at hsub
    rcases hsub with rfl | rfl | rfl
    · exact Finset.Subset.refl _
    · exact Finset.empty_subset _
    · cases C <;> decide
  methods_mono {C D} hsub := by
    rw [uninit_sub_iff] at hsub
    rcases hsub with rfl | rfl | rfl
    · exact Finset.Subset.refl _
    · exact Finset.empty_subset _
    · cases C <;> decide
  mtable_isSome_iff C m := by cases C <;> cases m <;> decide
  args_override {C D m} hsub hm := by
    rw [uninit_sub_iff] at hsub
    cases C <;> cases D <;> cases m
    all_goals
      first
      | rfl
      | (rw [FJProgram.args_eq_of_mtable rfl, FJProgram.args_eq_of_mtable rfl])
      | (exfalso; simp [uninitProg] at hsub hm)
  args_nodup C m xs e hmt := by
    cases C <;> cases m <;> cases hmt
    all_goals simp
  body_closed C m xs e hmt := by
    cases C <;> cases m <;> cases hmt
    all_goals
      intro v hv
      simp [uninitBody] at hv
  body_noNullType C m xs e hmt := by
    cases C <;> cases m <;> cases hmt
    all_goals
      simp [uninitBody, Expr.noNullType_letIn, uninitProg]
  body_call_arity C m xs e hmt := by
    cases C <;> cases m <;> cases hmt
    all_goals
      rw [uninitBody, FJProgram.callArityValid_letIn_iff]
      exact ⟨FJProgram.callArityValid_new _ _ _, FJProgram.callArityValid_getField _ _ _ _⟩

/-- `uninitProg` is standard FJ class-well-typed. -/
theorem uninitProg_classWellTyped : uninitProg.ClassWellTyped uninitClassTypes where
  fieldType_sub _ _ := rfl
  paramTypes_sub _ _ := rfl
  retType_sub _ _ := uninitProg.sub_refl _
  paramTypes_length C m xs e hmt := by
    cases C <;> cases m <;> cases hmt
    all_goals rfl
  method_body_typed C m xs e hmt := by
    cases C <;> cases m <;> cases hmt
    all_goals
      refine ⟨.cBox, ?_, uninitProg.sub_refl _⟩
      refine FJExprHasType.letIn (FJExprHasType.new (by decide)) ?_
      exact FJExprHasType.getField (by simp [uninit_sub_iff]) (by decide)

private lemma uninit_inferMethodTable_le :
    inferMethodTable uninitProg ≤
      (fun _ _ ↦ (.empty, {Atom.typField (.createdAt .p1) .fVal}) :
        AbstractMethodTable UninitVar UninitCls UninitFld UninitMtd UninitPos) := by
  let T0 : AbstractMethodTable UninitVar UninitCls UninitFld UninitMtd UninitPos :=
    fun _ _ ↦ (.empty, {Atom.typField (.createdAt .p1) .fVal})
  refine inferMethodTable_le uninitProg (fun _ _ _ ↦ by simp) ?_
  have han : analyzeExpr uninitProg T0 uninitBody =
      (.empty, {Atom.typField (.createdAt .p1) .fVal}) := by
    simp only [uninitBody, analyzeExpr_letIn, analyzeExpr_new, analyzeExpr_getField,
      pairComp_fst, pairComp_snd, AbstractTransform.comp_empty_right,
      AbstractTransform.comp_empty_left]
    refine Prod.ext (by ext x a <;> simp) ?_
    have hvf : Atom.varField (Typ := Region UninitPos) UninitVar.vb UninitFld.fVal =
        ⟨.var .vb, .nonempty (NonemptyFieldGraph.single .fVal)⟩ := by
      ext <;> simp [FieldGraph.single_eq]
    rw [substTerm_singleton, hvf, substAtom_var,
      AbstractTransform.singleAssign_assign_self, Term.singleton_concat]
    ext α; simp only [Finset.mem_singleton]
    constructor <;> intro h <;> subst h <;> ext <;> simp [FieldGraph.single_eq]
  have hbody : methodTableBodyStep uninitProg T0 ≤ T0 := by
    intro C m
    rw [methodTableBodyStep_apply]
    cases C <;> cases m
    · exact le_rfl
    · change pairJoin (T0 .cNull .mGetVal) (analyzeExpr uninitProg T0 uninitBody) ≤ _
      rw [han]
      exact ⟨by rw [AbstractTransform.le_iff]; exact ⟨fun _ ↦ by simp [T0], fun _ ↦ by simp [T0]⟩,
        by simp [T0]⟩
    · change pairJoin (T0 .cBox .mGetVal) (analyzeExpr uninitProg T0 uninitBody) ≤ _
      rw [han]
      exact ⟨by rw [AbstractTransform.le_iff]; exact ⟨fun _ ↦ by simp [T0], fun _ ↦ by simp [T0]⟩,
        by simp [T0]⟩
  rw [methodTableStep_eq]
  intro C m
  exact methodTableSubStep_le uninitProg (hbody C m) (fun D _ ↦ hbody D m)

/-- **Counterexample 3 (Part 2 disproof under `F₀ = ⊥`, `main.tex:321, 810, 823`)**:
with empty initial field typing `F₀ = ⊥`, `inferClassTableZero uninitProg` makes `uninitProg`
Figure 2 well-typed with `M(Box, r, getVal, []) = ∅`, yet evaluating `this^Box.getVal()` returns
`Val.null` (`Region.null ∉ ∅`). -/
theorem literal_inference_not_sound_uninitField :
    let ct0 := inferClassTableZero uninitProg
    let H0 : Heap UninitCls UninitFld UninitPos :=
      updateHeap (fun _ ↦ none) 0 ⟨.cBox, .p1, fun _ ↦ .loc 0⟩
    uninitProg.RegionWellTyped ct0 ∧
    ct0.M .cBox (.createdAt .p1) .mGetVal [] = ∅ ∧
    ∃ H' v,
      Eval uninitProg H0 (fun _ ↦ .loc 0) (.call .vThis .cBox .mGetVal []) H' v ∧
      InRegion H' v .null ∧
      ∀ r' ∈ ct0.M .cBox (.createdAt .p1) .mGetVal [], ¬ InRegion H' v r' := by
  intro ct0 H0
  have hT_constr : ∀ C m κ, (inferMethodTable uninitProg C m).1.constr κ = ∅ := by
    intro C m κ
    have hsub := (uninit_inferMethodTable_le C m).1.2 κ
    simpa using hsub
  have hF0 : inferClassTableField uninitProg ⊥ = ⊥ := by
    refine le_antisymm (inferClassTableField_le uninitProg ⊥ ⊥ le_rfl ?_) bot_le
    intro C m r ss _
    rw [evalTransform_fpart_eq_of_constr_empty _ (hT_constr C m)]
  have hM0 : ct0.M .cBox (.createdAt .p1) .mGetVal [] = ∅ := by
    dsimp only [ct0]
    rw [inferClassTableZero_eq, inferClassTableWithInit_M, hF0]
    refine Set.Subset.antisymm ?_ (Set.empty_subset _)
    calc
      evalTerm (allFlds UninitFld UninitPos)
          ⟨methodRegionEnv uninitProg.thisVar (.createdAt .p1)
            (uninitProg.args .cBox .mGetVal) [], ⊥⟩
          (inferMethodTable uninitProg .cBox .mGetVal).2
          ⊆ evalTerm (allFlds UninitFld UninitPos)
              ⟨methodRegionEnv uninitProg.thisVar (.createdAt .p1)
                (uninitProg.args .cBox .mGetVal) [], ⊥⟩
              {Atom.typField (.createdAt .p1) .fVal} :=
        evalTerm_mono _ le_rfl (uninit_inferMethodTable_le .cBox .mGetVal).2
      _ = ∅ := by simp [Env.lookupField_eq]
  let H1 := updateHeap H0 1 ⟨.cBox, .p1, fun _ ↦ .null⟩
  refine ⟨typeInference_wellTyped_zeroInit uninitProg uninitProg_wellFormed, hM0,
    H1, .null, ?_, inRegion_null.mpr rfl, ?_⟩
  · refine Eval.call (l := 0) (o := ⟨.cBox, .p1, fun _ ↦ .loc 0⟩) rfl (by simp [H0]) rfl rfl ?_
    refine Eval.letIn (Eval.new (l := 1) (by simp [H0])) ?_
    exact Eval.getField (l := 1) (o := ⟨.cBox, .p1, fun _ ↦ .null⟩) (by simp) (by simp)
  · intro r' hr'
    rw [hM0] at hr'
    exact False.elim hr'

/-! ### Counterexample 4: Downcast + Class-Filtered `Fld(r)` (`main.tex:559, 736-738, 761-764`) -/

/-- Variables for Counterexample 4. -/
inductive CastVar
  | vThis | vw | vx | vu | vt | vy | vz
  deriving DecidableEq

/-- Classes `{Object, NullType, A, B}` with `B ≺ A ≺ Object`. -/
inductive CastCls
  | cObj | cNull | cA | cB
  deriving DecidableEq

/-- Fields `{f, g}` declared on subclass `B` only. -/
inductive CastFld
  | ff | fg
  deriving DecidableEq

/-- Single method `bad` for Counterexample 4. -/
inductive CastMtd
  | mBad
  deriving DecidableEq

/-- Allocation labels `{p₀, p₁, p₂}`: `p₀` allocates `B`, while `p₁, p₂` allocate `A`. -/
inductive CastPos
  | p0 | p1 | p2
  deriving DecidableEq

instance : Fintype CastVar where
  elems := {.vThis, .vw, .vx, .vu, .vt, .vy, .vz}
  complete x := by cases x <;> decide

instance : Fintype CastCls where
  elems := {.cObj, .cNull, .cA, .cB}
  complete c := by cases c <;> decide

instance : Fintype CastFld where
  elems := {.ff, .fg}
  complete f := by cases f <;> decide

instance : Fintype CastPos where
  elems := {.p0, .p1, .p2}
  complete p := by cases p <;> decide

/-- Body of `A.bad()` exercising a downcast `(B) t` followed by field write `y^B.f := z`. -/
def castBadBody : Expr CastVar CastCls CastFld CastMtd CastPos :=
  .letIn .vw (.new .p0 .cB)
    (.letIn .vx (.new .p1 .cA)
      (.letIn .vu (.setField .vw .cB .fg .vx)
        (.letIn .vt (.getField .vw .cB .fg)
          (.letIn .vy (.cast .cB (.var .vt))
            (.letIn .vz (.new .p2 .cA)
              (.setField .vy .cB .ff .vz))))))

/-- Well-formed, class-well-typed FJ program with an infeasible downcast (`main.tex:736, 761`). -/
def castProg : FJProgram CastVar CastCls CastFld CastMtd CastPos where
  object := .cObj
  nullType := .cNull
  thisVar := .vThis
  immSub C D :=
    (C = .cA ∧ D = .cObj) ∨ (C = .cB ∧ D = .cA) ∨ (C = .cNull ∧ D = .cB)
  fields
    | .cObj => ∅
    | .cA => ∅
    | .cB => {.ff, .fg}
    | .cNull => {.ff, .fg}
  methods
    | .cObj => ∅
    | .cA | .cB | .cNull => {.mBad}
  mtable
    | .cA, .mBad | .cB, .mBad | .cNull, .mBad => some ([], castBadBody)
    | _, _ => none

/-- Standard FJ class signatures for `castProg`. -/
def castClassTypes : FJClassTypes CastCls CastFld CastMtd where
  fieldType _ _ := .cA
  paramTypes _ _ := []
  retType _ _ := .cA

/-- Class-filtered field sets `Fld(r)` matching each allocation site's class:
`CreatedAt p₀` has class `B` (`{f, g}`), while `CreatedAt p₁` and `CreatedAt p₂` have
class `A` (`∅`). -/
def castClassFlds : Region CastPos → Set CastFld
  | .createdAt .p0 => {.ff, .fg}
  | .createdAt .p1 => ∅
  | .createdAt .p2 => ∅
  | .null => ∅

private lemma cast_sub_iff {C D : CastCls} :
    castProg.Sub C D ↔
      C = D ∨ D = .cObj ∨ C = .cNull ∨ (C = .cB ∧ D = .cA) := by
  rw [FJProgram.sub_iff]
  constructor
  · intro h
    induction h with
    | refl => exact Or.inl rfl
    | @tail B E _ hstep ih =>
      rcases hstep with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl rfl)
      · rcases ih with rfl | h1 | rfl | ⟨rfl, h2⟩
        · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
        · cases h1
        · exact Or.inr (Or.inr (Or.inl rfl))
        · cases h2
      · rcases ih with rfl | h1 | rfl | ⟨rfl, h2⟩
        · exact Or.inr (Or.inr (Or.inl rfl))
        · cases h1
        · exact Or.inr (Or.inr (Or.inl rfl))
        · cases h2
  · rintro (rfl | rfl | rfl | ⟨rfl, rfl⟩)
    · exact Relation.ReflTransGen.refl
    · cases C with
      | cObj => exact Relation.ReflTransGen.refl
      | cA => exact Relation.ReflTransGen.single (Or.inl ⟨rfl, rfl⟩)
      | cB =>
        exact Relation.ReflTransGen.trans
          (Relation.ReflTransGen.single (Or.inr (Or.inl ⟨rfl, rfl⟩)))
          (Relation.ReflTransGen.single (Or.inl ⟨rfl, rfl⟩))
      | cNull =>
        exact Relation.ReflTransGen.trans
          (Relation.ReflTransGen.single (Or.inr (Or.inr ⟨rfl, rfl⟩)))
          (Relation.ReflTransGen.trans
            (Relation.ReflTransGen.single (Or.inr (Or.inl ⟨rfl, rfl⟩)))
            (Relation.ReflTransGen.single (Or.inl ⟨rfl, rfl⟩)))
    · cases D with
      | cNull => exact Relation.ReflTransGen.refl
      | cB => exact Relation.ReflTransGen.single (Or.inr (Or.inr ⟨rfl, rfl⟩))
      | cA =>
        exact Relation.ReflTransGen.trans
          (Relation.ReflTransGen.single (Or.inr (Or.inr ⟨rfl, rfl⟩)))
          (Relation.ReflTransGen.single (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      | cObj =>
        exact Relation.ReflTransGen.trans
          (Relation.ReflTransGen.single (Or.inr (Or.inr ⟨rfl, rfl⟩)))
          (Relation.ReflTransGen.trans
            (Relation.ReflTransGen.single (Or.inr (Or.inl ⟨rfl, rfl⟩)))
            (Relation.ReflTransGen.single (Or.inl ⟨rfl, rfl⟩)))
    · exact Relation.ReflTransGen.single (Or.inr (Or.inl ⟨rfl, rfl⟩))

/-- `castProg` is a well-formed FJ program. -/
theorem castProg_wellFormed : castProg.WellFormed where
  sub_object C := cast_sub_iff.mpr (Or.inr (Or.inl rfl))
  nullType_sub C := cast_sub_iff.mpr (Or.inr (Or.inr (Or.inl rfl)))
  fields_mono {C D} hsub := by
    rw [cast_sub_iff] at hsub
    rcases hsub with rfl | rfl | rfl | ⟨rfl, rfl⟩
    · exact Finset.Subset.refl _
    · exact Finset.empty_subset _
    · cases C <;> decide
    · exact Finset.empty_subset _
  methods_mono {C D} hsub := by
    rw [cast_sub_iff] at hsub
    rcases hsub with rfl | rfl | rfl | ⟨rfl, rfl⟩
    · exact Finset.Subset.refl _
    · exact Finset.empty_subset _
    · cases C <;> decide
    · exact Finset.Subset.refl _
  mtable_isSome_iff C m := by cases C <;> cases m <;> decide
  args_override {C D m} hsub hm := by
    rw [cast_sub_iff] at hsub
    cases C <;> cases D <;> cases m
    all_goals
      first
      | rfl
      | (rw [FJProgram.args_eq_of_mtable rfl, FJProgram.args_eq_of_mtable rfl])
      | (exfalso; simp [castProg] at hsub hm)
  args_nodup C m xs e hmt := by
    cases C <;> cases m <;> cases hmt
    all_goals simp
  body_closed C m xs e hmt := by
    cases C <;> cases m <;> cases hmt
    all_goals
      intro v hv
      simp [castBadBody] at hv
  body_noNullType C m xs e hmt := by
    cases C <;> cases m <;> cases hmt
    all_goals
      simp [castBadBody, Expr.noNullType_letIn, Expr.noNullType_cast, castProg]
  body_call_arity C m xs e hmt := by
    cases C <;> cases m <;> cases hmt
    all_goals
      simp only [castBadBody, FJProgram.callArityValid_letIn_iff, FJProgram.callArityValid_cast_iff]
      exact ⟨FJProgram.callArityValid_new _ _ _, FJProgram.callArityValid_new _ _ _,
        FJProgram.callArityValid_setField _ _ _ _ _, FJProgram.callArityValid_getField _ _ _ _,
        FJProgram.callArityValid_var _ _, FJProgram.callArityValid_new _ _ _,
        FJProgram.callArityValid_setField _ _ _ _ _⟩

/-- `castProg` is standard FJ class-well-typed. -/
theorem castProg_classWellTyped : castProg.ClassWellTyped castClassTypes where
  fieldType_sub _ _ := rfl
  paramTypes_sub _ _ := rfl
  retType_sub _ _ := castProg.sub_refl _
  paramTypes_length C m xs e hmt := by
    cases C <;> cases m <;> cases hmt
    all_goals rfl
  method_body_typed C m xs e hmt := by
    cases C <;> cases m <;> cases hmt
    all_goals
      refine ⟨.cA, ?_, castProg.sub_refl _⟩
      refine FJExprHasType.letIn (FJExprHasType.new (by decide)) ?_
      refine FJExprHasType.letIn (FJExprHasType.new (by decide)) ?_
      refine FJExprHasType.letIn
        (FJExprHasType.setField (by simp [cast_sub_iff]) (by decide)
          (by simp [cast_sub_iff, castClassTypes])) ?_
      refine FJExprHasType.letIn
        (FJExprHasType.getField (by simp [cast_sub_iff]) (by decide)) ?_
      refine FJExprHasType.letIn (FJExprHasType.cast (by decide) FJExprHasType.var) ?_
      refine FJExprHasType.letIn (FJExprHasType.new (by decide)) ?_
      exact FJExprHasType.setField (by simp [cast_sub_iff]) (by decide)
        (by simp [cast_sub_iff, castClassTypes])

/-- **Counterexample 4 (Downcast + class-filtered `Fld(r)`, `main.tex:559, 736, 761`)**:
for any abstract method table `T` and any initial field typing `initF` over the class-filtered
field sets `castClassFlds`, the resulting class table fails Figure 2 well-typedness on
`castProg`. -/
theorem classFiltered_inference_not_wellTyped_downcast
    (T : AbstractMethodTable CastVar CastCls CastFld CastMtd CastPos)
    (initF : FieldEnv (Region CastPos) CastFld castClassFlds) :
    ¬ castProg.RegionWellTyped (classTableFromMethodTable castProg castClassFlds T initF) := by
  set ct := classTableFromMethodTable castProg castClassFlds T initF
  intro hRWT
  rw [FJProgram.regionWellTyped_iff] at hRWT
  have hreg := hRWT .cA .null .mBad [] [] castBadBody rfl rfl
  have hinv_new : ∀ {ℓ C} {Γ : CastVar → Set (Region CastPos)} {R},
      RegionHasType ct Γ (.new ℓ C) R → Region.createdAt ℓ ∈ R := by
    intro ℓ C Γ R h
    generalize heq : Expr.new ℓ C = e' at h
    induction h with
    | new => cases heq; exact Set.mem_singleton _
    | sub _ hsub ih => exact hsub (ih heq)
    | _ => cases heq
  have hinv_set : ∀ {x C f y} {Γ : CastVar → Set (Region CastPos)} {R},
      RegionHasType ct Γ (.setField x C f y) R →
      ∀ r ∈ Γ x, Γ y ⊆ ct.F C r f := by
    intro x C f y Γ R h
    generalize heq : Expr.setField x C f y = e' at h
    induction h with
    | setField hset => cases heq; exact hset
    | sub _ _ ih => exact ih heq
    | _ => cases heq
  have hinv_get : ∀ {x C f} {Γ : CastVar → Set (Region CastPos)} {R},
      RegionHasType ct Γ (.getField x C f) R →
      ∀ r ∈ Γ x, ct.F C r f ⊆ R := by
    intro x C f Γ R h
    generalize heq : Expr.getField x C f = e' at h
    induction h with
    | getField =>
      cases heq
      intro r hr s hs
      simp only [Set.mem_iUnion, exists_prop]
      exact ⟨r, hr, hs⟩
    | sub _ hsub ih =>
      intro r hr
      exact Set.Subset.trans (ih heq r hr) hsub
    | _ => cases heq
  have hinv_cast_var : ∀ {D x} {Γ : CastVar → Set (Region CastPos)} {R},
      RegionHasType ct Γ (.cast D (.var x)) R → Γ x ⊆ R := by
    intro D x Γ R h
    generalize heq : Expr.cast D (.var x) = e' at h
    induction h with
    | cast h1 =>
      cases heq
      have hvar : ∀ {Γ' R'}, RegionHasType ct Γ' (.var x) R' → Γ' x ⊆ R' := by
        intro Γ' R' hv
        generalize heq2 : Expr.var x = e'' at hv
        induction hv with
        | var => cases heq2; exact Set.Subset.rfl
        | sub _ hsub ihv => exact Set.Subset.trans (ihv heq2) hsub
        | _ => cases heq2
      exact hvar h1
    | sub _ hsub ih => exact Set.Subset.trans (ih heq) hsub
    | _ => cases heq
  have hinv_let : ∀ {x e₁ e₂} {Γ : CastVar → Set (Region CastPos)} {R},
      RegionHasType ct Γ (.letIn x e₁ e₂) R →
      ∃ R₁, RegionHasType ct Γ e₁ R₁ ∧ RegionHasType ct (updateVar Γ x R₁) e₂ R := by
    intro x e₁ e₂ Γ R h
    generalize heq : Expr.letIn x e₁ e₂ = e' at h
    induction h with
    | letIn h1 h2 => cases heq; exact ⟨_, h1, h2⟩
    | sub _ hsub ih =>
      obtain ⟨R₁, h1, h2⟩ := ih heq
      exact ⟨R₁, h1, RegionHasType.sub h2 hsub⟩
    | _ => cases heq
  obtain ⟨Rw, hw, h1⟩ := hinv_let hreg
  have hp0 : Region.createdAt .p0 ∈ Rw := hinv_new hw
  obtain ⟨Rx, hx, h2⟩ := hinv_let h1
  have hp1 : Region.createdAt .p1 ∈ Rx := hinv_new hx
  obtain ⟨Ru, hu, h3⟩ := hinv_let h2
  have hp1_g : Region.createdAt .p1 ∈ ct.F .cB (.createdAt .p0) .fg := by
    apply hinv_set hu (.createdAt .p0)
      (by simpa [updateVar_ne _ (by decide : CastVar.vw ≠ .vx)] using hp0)
    simpa using hp1
  obtain ⟨Rt, ht, h4⟩ := hinv_let h3
  have hp1_t : Region.createdAt .p1 ∈ Rt := by
    apply hinv_get ht (.createdAt .p0)
      (by simpa [updateVar_ne _ (by decide : CastVar.vw ≠ .vu),
        updateVar_ne _ (by decide : CastVar.vw ≠ .vx)] using hp0)
    exact hp1_g
  obtain ⟨Ry, hy, h5⟩ := hinv_let h4
  have hp1_y : Region.createdAt .p1 ∈ Ry := by
    apply hinv_cast_var hy
    simpa using hp1_t
  obtain ⟨Rz, hz, h6⟩ := hinv_let h5
  have hp2 : Region.createdAt .p2 ∈ Rz := hinv_new hz
  have hp2_f : Region.createdAt .p2 ∈ ct.F .cB (.createdAt .p1) .ff := by
    apply hinv_set h6 (.createdAt .p1)
      (by simpa [updateVar_ne _ (by decide : CastVar.vy ≠ .vz)] using hp1_y)
    simpa using hp2
  have hempty : ct.F .cB (.createdAt .p1) .ff = ∅ :=
    classTableFromMethodTable_F_eq_empty_of_not_mem castProg castClassFlds T initF .cB
      (.createdAt .p1) .ff (by simp [castClassFlds])
  rw [hempty] at hp2_f
  exact hp2_f

end Papers.arxiv_2209_02147

end
