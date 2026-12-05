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

public import Papers.arxiv_2209_02147.AbstractTransformOps

import Mathlib.Data.Finset.Basic
import Mathlib.Data.Set.Lattice.Indexed

/-!
# Worked Examples and Sharpness Witnesses for Abstract Transformations

This module formalizes the worked examples and sharpness remarks from Section 3 and Appendix A of
Ulrich Schöpp and Chuangjie Xu, *Inferring Region Types via an Abstract Notion of Environment
Transformation* (`arXiv:2209.02147`):

- Section 3.3 Examples `ex:inst:reachable` (`main.tex:567-579`), `ex:inst:term`
  (`main.tex:602-620`), and `ex:inst:trans` (`main.tex:649-666`).
- Figure 1 (`main.tex:389-432, 529-540`) and Appendix A composition (`main.tex:932-963`).
- Sharpness of Theorems 1 and 2 (`main.tex:677, 684`): strict over-approximation under
  composition and join.

## Main results

- `Papers.arxiv_2209_02147.example_reachableFields_empty`,
  `Papers.arxiv_2209_02147.example_reachableFields_edge`: Example `ex:inst:reachable`.
- `Papers.arxiv_2209_02147.example_inst_term_single`,
  `Papers.arxiv_2209_02147.example_inst_term_path`: Example `ex:inst:term`.
- `Papers.arxiv_2209_02147.example_fig1_comp`,
  `Papers.arxiv_2209_02147.example_inst_trans`: Fig. 1, Appendix A, and `ex:inst:trans`.
- `Papers.arxiv_2209_02147.evalTransform_comp_strict_witness`,
  `Papers.arxiv_2209_02147.evalTransform_join_strict_witness`: sharpness of Theorems 1 and 2.
-/

public section

namespace Papers.arxiv_2209_02147

/-! ### Part 1: Section 3.3 & Appendix A Worked Examples (`main.tex:529-685, 932-963`) -/

/-- Atomic types `{A, B, C}` for the Section 3.3 and Appendix A worked examples. -/
inductive ExTyp
  | tA | tB | tC
  deriving DecidableEq

/-- Variables `{x, y}` for the Section 3.3 and Appendix A worked examples. -/
inductive ExVar
  | vx | vy
  deriving DecidableEq

/-- Fields `{f, g}` for the Section 3.3 and Appendix A worked examples. -/
inductive ExFld
  | ff | fg
  deriving DecidableEq

/-- Field sets for Examples `ex:inst:reachable` and `ex:inst:term` (`main.tex:569, 604`):
`Fld(A) = {f, g}`, `Fld(B) = {g}`, `Fld(C) = {f}`. -/
def exFlds : ExTyp → Set ExFld
  | .tA => {.ff, .fg}
  | .tB => {.fg}
  | .tC => {.ff}

/-- Field typing `env = (A.f : A ∨ B, B.g : C)` (`main.tex:569, 604`). -/
def exFieldEnvReach : FieldEnv ExTyp ExFld exFlds where
  val
    | .tA, .ff, _ => {.tA, .tB}
    | .tA, .fg, _ => ∅
    | .tB, .fg, _ => {.tC}
    | .tB, .ff, h => False.elim (by simp [exFlds] at h)
    | .tC, .ff, _ => ∅
    | .tC, .fg, h => False.elim (by simp [exFlds] at h)

/-- Example `ex:inst:reachable` (`main.tex:571`): `R(A.f, ∅, env) = {A.f}`. -/
theorem example_reachableFields_empty :
    reachableFields exFlds .tA .ff ∅ exFieldEnvReach = {(.tA, .ff)} :=
  reachableFields_empty_edges exFlds .tA .ff exFieldEnvReach

/-- Example `ex:inst:reachable` (`main.tex:575`):
`R(A.f, {(f, g)}, env) = {A.f, A.g, B.g}`. -/
theorem example_reachableFields_edge :
    reachableFields exFlds .tA .ff {(.ff, .fg)} exFieldEnvReach =
      {(.tA, .ff), (.tA, .fg), (.tB, .fg)} := by
  apply Set.Subset.antisymm
  · refine reachableFields_subset_of_closed exFlds (by simp) ?_
    intro B f C g hB hC hedge hg
    simp only [Finset.mem_singleton, Prod.mk.injEq] at hedge
    rcases hedge with ⟨rfl, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hB
    rcases hB with ⟨rfl, _⟩ | ⟨_, hne⟩ | ⟨_, hne⟩
    · have hlk : C ∈ exFieldEnvReach.val .tA .ff (by simp [exFlds]) := by
        rwa [FieldEnv.lookup_of_mem _ (by simp [exFlds])] at hC
      rcases hlk with rfl | rfl <;> simp
    · exact absurd hne (by decide)
    · exact absurd hne (by decide)
  · intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl
    · exact mem_reachableFields_self exFlds .tA .ff {(.ff, .fg)} exFieldEnvReach
    · exact reachableFields_step_mem exFlds
        (mem_reachableFields_self exFlds .tA .ff {(.ff, .fg)} exFieldEnvReach)
        (by rw [FieldEnv.lookup_of_mem _ (by simp [exFlds])]; exact Or.inl rfl)
        (Finset.mem_singleton_self _) (by simp [exFlds])
    · exact reachableFields_step_mem exFlds
        (mem_reachableFields_self exFlds .tA .ff {(.ff, .fg)} exFieldEnvReach)
        (by rw [FieldEnv.lookup_of_mem _ (by simp [exFlds])]; exact Or.inr rfl)
        (Finset.mem_singleton_self _) (by simp [exFlds])

/-- Example `ex:inst:term` (`main.tex:606`): `(A.f)[env] = {A, B}`. -/
theorem example_inst_term_single :
    evalAtom exFlds (⟨fun _ ↦ ∅, exFieldEnvReach⟩ : Env ExVar ExTyp ExFld exFlds)
      (Atom.typField .tA .ff) = {.tA, .tB} := by
  rw [evalAtom_typField, Env.lookupField_eq, FieldEnv.lookup_of_mem _ (by simp [exFlds])]
  rfl

/-- Example `ex:inst:term` (`main.tex:611-616`): `(A.f.g)[env] = {C}`. -/
theorem example_inst_term_path :
    evalAtom exFlds (⟨fun _ ↦ ∅, exFieldEnvReach⟩ : Env ExVar ExTyp ExFld exFlds)
      ⟨.typ .tA, (FieldGraph.single .ff).concat (.single .fg)⟩ = {.tC} := by
  rw [FieldGraph.single_eq, FieldGraph.single_eq, FieldGraph.nonempty_concat_nonempty,
    evalAtom_typ, evalTypAtom_nonempty]
  simp only [NonemptyFieldGraph.concat_head, NonemptyFieldGraph.concat_tail,
    NonemptyFieldGraph.concat_edges, NonemptyFieldGraph.single_head,
    NonemptyFieldGraph.single_tail, NonemptyFieldGraph.single_edges, Finset.union_empty]
  rw [show (insert (ExFld.ff, ExFld.fg) ∅ : Finset (ExFld × ExFld)) = {(.ff, .fg)} from rfl,
    example_reachableFields_edge]
  ext T
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
    Prod.mk.injEq, exists_prop]
  constructor
  · rintro ⟨B, ⟨_, hne⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩, hmem⟩
    · exact absurd hne (by decide)
    · rw [FieldEnv.lookup_of_mem _ (by simp [exFlds])] at hmem
      exact False.elim hmem
    · rw [FieldEnv.lookup_of_mem _ (by simp [exFlds])] at hmem
      exact hmem
  · rintro rfl
    exact ⟨.tB, by simp, by
      rw [FieldEnv.lookup_of_mem _ (by simp [exFlds])]; rfl⟩

/-- Statement 1 of Fig. 1 (`main.tex:936`): `[x :↦ y.f]`. -/
def fig1Sigma1 : AbstractTransform ExVar ExTyp ExFld :=
  AbstractTransform.singleAssign .vx {Atom.varField .vy .ff}

/-- Statement 2 of Fig. 1 (`main.tex:938`): `[y :↦ C]`. -/
def fig1Sigma2 : AbstractTransform ExVar ExTyp ExFld :=
  AbstractTransform.singleAssign .vy {Atom.ofTyp .tC}

/-- Statement 3 of Fig. 1 (`main.tex:940`): `[y.f :≥ x]`. -/
def fig1Sigma3 : AbstractTransform ExVar ExTyp ExFld :=
  AbstractTransform.singleConstr (NonemptyAtom.varField .vy .ff) {Atom.ofVar .vx}

/-- Composed transformation of Fig. 1 (`main.tex:536, 958-959`):
`[y.f :≥ x]([y :↦ C][x :↦ y.f])`. -/
noncomputable def fig1Sigma : AbstractTransform ExVar ExTyp ExFld :=
  fig1Sigma3.comp (fig1Sigma2.comp fig1Sigma1)

/-- Appendix A worked composition (`main.tex:932-963`):
`[y.f :≥ x]([y :↦ C][x :↦ y.f]) = [x :↦ y.f, y :↦ C, C.f :≥ y.f]`. -/
theorem example_fig1_comp :
    fig1Sigma.assign .vx = {Atom.varField .vy .ff} ∧
    fig1Sigma.assign .vy = {Atom.ofTyp .tC} ∧
    fig1Sigma.constr (NonemptyAtom.typField .tC .ff) = {Atom.varField .vy .ff} ∧
    ∀ κ ≠ NonemptyAtom.typField .tC .ff, fig1Sigma.constr κ = ∅ := by
  have h12_x : (fig1Sigma2.comp fig1Sigma1).assign .vx = {Atom.varField .vy .ff} := by
    simp [fig1Sigma1, fig1Sigma2]
  have h12_y : (fig1Sigma2.comp fig1Sigma1).assign .vy = {Atom.ofTyp .tC} := by
    simp [fig1Sigma1, fig1Sigma2]
  have h12_c : ∀ κ, (fig1Sigma2.comp fig1Sigma1).constr κ = ∅ := by
    intro κ
    ext α
    rw [AbstractTransform.mem_comp_constr_iff]
    simp [fig1Sigma1, fig1Sigma2]
  have hkeys : substConstrKeys (fig1Sigma2.comp fig1Sigma1) (NonemptyAtom.varField .vy .ff) =
      {NonemptyAtom.typField .tC .ff} := by
    rw [substConstrKeys_varField, h12_y, Term.singleton_concatNonempty]
    ext κ
    simp only [Finset.mem_singleton]
    constructor <;> intro h <;> subst h <;> ext <;> simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [fig1Sigma, AbstractTransform.comp_assign, fig1Sigma3,
      AbstractTransform.singleConstr_assign, substTerm_singleton, substAtom_ofVar, h12_x]
  · rw [fig1Sigma, AbstractTransform.comp_assign, fig1Sigma3,
      AbstractTransform.singleConstr_assign, substTerm_singleton, substAtom_ofVar, h12_y]
  · ext α
    rw [fig1Sigma, AbstractTransform.mem_comp_constr_iff, h12_c]
    simp only [Finset.notMem_empty, false_or]
    constructor
    · rintro ⟨κ', hκ', hα⟩
      by_cases hEq : κ' = NonemptyAtom.varField .vy .ff
      · subst hEq
        simp only [fig1Sigma3, AbstractTransform.singleConstr_constr, ite_true,
          substTerm_singleton, substAtom_ofVar, h12_x] at hα
        exact hα
      · simp [fig1Sigma3, hEq] at hα
    · intro hα
      refine ⟨NonemptyAtom.varField .vy .ff, by rw [hkeys]; exact Finset.mem_singleton_self _, ?_⟩
      simp only [fig1Sigma3, AbstractTransform.singleConstr_constr, ite_true,
        substTerm_singleton, substAtom_ofVar, h12_x]
      exact hα
  · intro κ hne
    ext α
    rw [fig1Sigma, AbstractTransform.mem_comp_constr_iff, h12_c]
    simp only [Finset.notMem_empty, false_or, iff_false, not_exists, not_and]
    intro κ' hκ' hα
    by_cases hEq : κ' = NonemptyAtom.varField .vy .ff
    · subst hEq
      rw [hkeys, Finset.mem_singleton] at hκ'
      exact hne hκ'
    · simp [fig1Sigma3, hEq] at hα

/-- Input environment `env = (y : A, A.f : B)` of Example `ex:inst:trans` (`main.tex:655`). -/
def fig1InputEnv : Env ExVar ExTyp ExFld exFlds where
  vpart
    | .vx => ∅
    | .vy => {.tA}
  fpart :=
    { val
        | .tA, .ff, _ => {.tB}
        | .tA, .fg, _ => ∅
        | .tB, .fg, _ => ∅
        | .tB, .ff, h => False.elim (by simp [exFlds] at h)
        | .tC, .ff, _ => ∅
        | .tC, .fg, h => False.elim (by simp [exFlds] at h) }

/-- Example `ex:inst:trans` (`main.tex:649-666`):
`fig1Sigma (y : A, A.f : B) = (x : B, y : C, A.f : B, C.f : B)`. -/
theorem example_inst_trans :
    let out := evalTransform exFlds fig1Sigma fig1InputEnv
    out.vpart .vx = {.tB} ∧
    out.vpart .vy = {.tC} ∧
    out.lookupField .tA .ff = {.tB} ∧
    out.lookupField .tC .ff = {.tB} := by
  obtain ⟨hx, hy, hcCf, hcOther⟩ := example_fig1_comp
  let Fout : FieldEnv ExTyp ExFld exFlds :=
    { val
        | .tA, .ff, _ => {.tB}
        | .tA, .fg, _ => ∅
        | .tB, .fg, _ => ∅
        | .tB, .ff, h => False.elim (by simp [exFlds] at h)
        | .tC, .ff, _ => {.tB}
        | .tC, .fg, h => False.elim (by simp [exFlds] at h) }
  have hF_le : (evalTransform exFlds fig1Sigma fig1InputEnv).fpart ≤ Fout := by
    refine evalTransform_fpart_le exFlds ?_ ?_
    · intro A f hf C hC
      cases A <;> cases f <;> first | exact hC | exact False.elim hC
    · intro A f hf C hC
      rw [mem_phiStepField_iff] at hC
      rcases hC with hC | ⟨κ, htail, ⟨B, hB, hreach⟩, hmem⟩
      · exact hC
      · by_cases hκ : κ = NonemptyAtom.typField .tC .ff
        · subst hκ
          rw [hcCf, evalTerm_singleton, evalAtom_varField] at hmem
          simp only [Set.mem_iUnion, exists_prop] at hmem
          rcases hmem with ⟨A', hA', hCmem⟩
          change A' ∈ ({ExTyp.tA} : Set ExTyp) at hA'
          rw [Set.mem_singleton_iff] at hA'
          subst hA'
          rw [Env.lookupField_eq, FieldEnv.lookup_of_mem _ (by simp [exFlds])] at hCmem
          simp only [NonemptyAtom.typField_base, NonemptyAtom.typField_graph,
            NonemptyFieldGraph.single_head, NonemptyFieldGraph.single_edges,
            NonemptyFieldGraph.single_tail, evalAtom_mk_typ_empty, Set.mem_singleton_iff,
            reachableFields_empty_edges, Prod.mk.injEq] at htail hB hreach
          subst hB
          rcases hreach with ⟨rfl, rfl⟩
          exact hCmem
        · rw [hcOther κ hκ, evalTerm_empty] at hmem
          exact False.elim hmem
  have hF_ge : Fout ≤ (evalTransform exFlds fig1Sigma fig1InputEnv).fpart := by
    intro A f hf C hC
    cases A with
    | tA =>
      cases f with
      | ff => exact env_fpart_le_evalTransform_fpart exFlds fig1Sigma fig1InputEnv .tA .ff hf hC
      | fg => exact False.elim hC
    | tB =>
      cases f with
      | ff => exact False.elim (by simp [exFlds] at hf)
      | fg => exact False.elim hC
    | tC =>
      cases f with
      | fg => exact False.elim (by simp [exFlds] at hf)
      | ff =>
        have hsub := evalTransform_fpart_constr_subset exFlds fig1Sigma fig1InputEnv
          (NonemptyAtom.typField .tC .ff) (A := .tC) (B := .tC) (f := .ff) hf
          (by simp) (by simp) (by simp [reachableFields_empty_edges])
        apply hsub
        rw [hcCf, evalTerm_singleton, evalAtom_varField]
        simp only [Set.mem_iUnion, exists_prop]
        refine ⟨.tA, Set.mem_singleton _, ?_⟩
        rw [Env.lookupField_eq, FieldEnv.lookup_of_mem _ (by simp [exFlds])]
        exact env_fpart_le_evalTransform_fpart exFlds fig1Sigma fig1InputEnv .tA .ff
          (by simp [exFlds]) hC
  have hFeq : (evalTransform exFlds fig1Sigma fig1InputEnv).fpart = Fout := le_antisymm hF_le hF_ge
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [evalTransform_vpart, hFeq, hx, evalTerm_singleton, evalAtom_varField]
    ext T
    simp only [Set.mem_iUnion, exists_prop, Env.lookupField_eq]
    constructor
    · rintro ⟨A', hA', hmem⟩
      change A' ∈ ({ExTyp.tA} : Set ExTyp) at hA'
      rw [Set.mem_singleton_iff] at hA'
      subst hA'
      rwa [FieldEnv.lookup_of_mem _ (by simp [exFlds])] at hmem
    · intro hT
      exact ⟨.tA, Set.mem_singleton _, by
        rwa [FieldEnv.lookup_of_mem _ (by simp [exFlds])]⟩
  · rw [evalTransform_vpart, hFeq, hy, evalTerm_singleton, evalAtom_ofTyp]
  · rw [Env.lookupField_eq, hFeq, FieldEnv.lookup_of_mem _ (by simp [exFlds])]
  · rw [Env.lookupField_eq, hFeq, FieldEnv.lookup_of_mem _ (by simp [exFlds])]

/-! ### Part 2: Sharpness Witnesses for Theorems 1 and 2 (`main.tex:677, 684`) -/

/-- Universal field sets on `ExTyp` for Theorem 1 and 2 sharpness witnesses. -/
def exAllFlds : ExTyp → Set ExFld :=
  fun _ ↦ Set.univ

/-- Sharpness of Theorem 1 (`main.tex:677`): composing `[x :↦ x.f]` with itself strictly
over-approximates semantic composition because concatenating `f` with `f` yields
`⟨f, {(f, f)}, f⟩` (all paths of length `≥ 2` of `f`). -/
theorem evalTransform_comp_strict_witness :
    ∃ (σ θ : AbstractTransform ExVar ExTyp ExFld) (env : Env ExVar ExTyp ExFld exAllFlds),
      evalTransform exAllFlds σ (evalTransform exAllFlds θ env) <
        evalTransform exAllFlds (σ.comp θ) env := by
  let σ : AbstractTransform ExVar ExTyp ExFld :=
    AbstractTransform.singleAssign .vx {Atom.varField .vx .ff}
  let F : FieldEnv ExTyp ExFld exAllFlds :=
    { val
        | .tA, .ff, _ => {.tB}
        | .tB, .ff, _ => {.tA}
        | _, _, _ => ∅ }
  let env : Env ExVar ExTyp ExFld exAllFlds :=
    ⟨fun v ↦ match v with | .vx => {.tA} | .vy => ∅, F⟩
  refine ⟨σ, σ, env, lt_of_le_of_ne (evalTransform_comp_le exAllFlds σ σ env) ?_⟩
  intro hEq
  have hvEq : (evalTransform exAllFlds σ (evalTransform exAllFlds σ env)).vpart .vx =
      (evalTransform exAllFlds (σ.comp σ) env).vpart .vx :=
    congrArg (fun e ↦ e.vpart .vx) hEq
  have hF1 : (evalTransform exAllFlds σ env).fpart = F :=
    evalTransform_fpart_eq_of_constr_empty exAllFlds (fun _ ↦ by simp [σ]) env
  have hF2 : (evalTransform exAllFlds σ (evalTransform exAllFlds σ env)).fpart = F := by
    rw [evalTransform_fpart_eq_of_constr_empty exAllFlds (fun _ ↦ by simp [σ]), hF1]
  have hFcomp : (evalTransform exAllFlds (σ.comp σ) env).fpart = F := by
    refine evalTransform_fpart_eq_of_constr_empty exAllFlds (fun κ ↦ ?_) env
    ext α
    rw [AbstractTransform.mem_comp_constr_iff]
    simp [σ]
  have hstep1 : (evalTransform exAllFlds σ env).vpart .vx = {.tB} := by
    rw [evalTransform_vpart, hF1]
    simp only [σ, AbstractTransform.singleAssign_assign, ite_true, evalTerm_singleton,
      evalAtom_varField]
    ext T
    simp only [Set.mem_iUnion, exists_prop, Env.lookupField_eq]
    constructor
    · rintro ⟨A', hA', hmem⟩
      change A' ∈ ({ExTyp.tA} : Set ExTyp) at hA'
      rw [Set.mem_singleton_iff] at hA'
      subst hA'
      rwa [FieldEnv.lookup_of_mem _ trivial] at hmem
    · intro hT
      exact ⟨.tA, Set.mem_singleton _, by rwa [FieldEnv.lookup_of_mem _ trivial]⟩
  have hstep2 : (evalTransform exAllFlds σ (evalTransform exAllFlds σ env)).vpart .vx = {.tA} := by
    rw [evalTransform_vpart, hF2]
    simp only [σ, AbstractTransform.singleAssign_assign, ite_true, evalTerm_singleton,
      evalAtom_varField, hstep1]
    ext T
    simp only [Set.mem_iUnion, exists_prop, Env.lookupField_eq]
    constructor
    · rintro ⟨A', hA', hmem⟩
      rw [Set.mem_singleton_iff] at hA'
      subst hA'
      rwa [FieldEnv.lookup_of_mem _ trivial] at hmem
    · intro hT
      exact ⟨.tB, Set.mem_singleton _, by rwa [FieldEnv.lookup_of_mem _ trivial]⟩
  have hBmem : ExTyp.tB ∈ (evalTransform exAllFlds (σ.comp σ) env).vpart .vx := by
    rw [evalTransform_vpart, hFcomp, AbstractTransform.comp_assign]
    simp only [σ, AbstractTransform.singleAssign_assign, ite_true, substTerm_singleton]
    have hff : (Atom.varField (Typ := ExTyp) ExVar.vx ExFld.ff) =
        ⟨.var .vx, .nonempty (NonemptyFieldGraph.single .ff)⟩ := by
      ext <;> simp [FieldGraph.single_eq]
    rw [hff, substAtom_var, AbstractTransform.singleAssign_assign]
    simp only [ite_true, Term.singleton_concat, evalTerm_singleton]
    have hcat : (Atom.varField (Typ := ExTyp) ExVar.vx ExFld.ff).concat
        (.nonempty (NonemptyFieldGraph.single .ff)) =
        ⟨.var .vx, .nonempty ((NonemptyFieldGraph.single .ff).concat
          (NonemptyFieldGraph.single .ff))⟩ := by
      ext <;> simp [FieldGraph.single_eq]
    rw [← hff, hcat, evalAtom_var]
    simp only [Set.mem_iUnion, exists_prop]
    refine ⟨.tA, Set.mem_singleton _, ?_⟩
    rw [evalTypAtom_nonempty]
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop, NonemptyFieldGraph.concat_head,
      NonemptyFieldGraph.concat_tail, NonemptyFieldGraph.concat_edges,
      NonemptyFieldGraph.single_head, NonemptyFieldGraph.single_tail,
      NonemptyFieldGraph.single_edges, Finset.union_empty]
    refine ⟨.tA, mem_reachableFields_self exAllFlds .tA .ff _ F, ?_⟩
    rw [FieldEnv.lookup_of_mem _ trivial]
    exact Set.mem_singleton _
  rw [← hvEq, hstep2] at hBmem
  exact absurd hBmem (by decide)

/-- Sharpness of Theorem 2 (`main.tex:684`): join does not preserve fixed points, so
`σ(env) ⊔ θ(env) < (σ ∨ θ)(env)` can be strict. -/
theorem evalTransform_join_strict_witness :
    ∃ (σ θ : AbstractTransform ExVar ExTyp ExFld) (env : Env ExVar ExTyp ExFld exAllFlds),
      evalTransform exAllFlds σ env ⊔ evalTransform exAllFlds θ env <
        evalTransform exAllFlds (σ.join θ) env := by
  let σ : AbstractTransform ExVar ExTyp ExFld :=
    AbstractTransform.singleConstr (NonemptyAtom.typField .tA .ff) {Atom.ofTyp .tB}
  let θ : AbstractTransform ExVar ExTyp ExFld :=
    AbstractTransform.singleAssign .vx {Atom.typField .tA .ff}
  let env : Env ExVar ExTyp ExFld exAllFlds := ⊥
  refine ⟨σ, θ, env, lt_of_le_of_ne (evalTransform_join_le exAllFlds σ θ env) ?_⟩
  intro hEq
  have hvEq : (evalTransform exAllFlds σ env ⊔ evalTransform exAllFlds θ env).vpart .vx =
      (evalTransform exAllFlds (σ.join θ) env).vpart .vx :=
    congrArg (fun e ↦ e.vpart .vx) hEq
  have hσv : (evalTransform exAllFlds σ env).vpart .vx = ∅ := by
    rw [evalTransform_vpart]
    simp [σ, env]
  have hθf : (evalTransform exAllFlds θ env).fpart = ⊥ :=
    evalTransform_fpart_eq_of_constr_empty exAllFlds (fun _ ↦ by simp [θ]) env
  have hθv : (evalTransform exAllFlds θ env).vpart .vx = ∅ := by
    rw [evalTransform_vpart, hθf]
    simp [θ, Env.lookupField_eq]
  have hBmem : ExTyp.tB ∈ (evalTransform exAllFlds (σ.join θ) env).vpart .vx := by
    rw [evalTransform_vpart]
    have hassign : (σ.join θ).assign .vx = {Atom.ofVar .vx, Atom.typField .tA .ff} := by
      ext α; simp [σ, θ]
    rw [hassign, evalTerm_insert, evalTerm_singleton]
    right
    rw [evalAtom_typField, Env.lookupField_eq, FieldEnv.lookup_of_mem _ trivial]
    have hsub := evalTransform_fpart_constr_subset exAllFlds (σ.join θ) env
      (NonemptyAtom.typField .tA .ff) (A := .tA) (B := .tA) (f := .ff) trivial
      (by simp) (by simp) (by simp [reachableFields_empty_edges])
    apply hsub
    simp [σ, θ]
  rw [← hvEq, Env.sup_vpart, hσv, hθv, Set.empty_union] at hBmem
  exact hBmem

end Papers.arxiv_2209_02147

end
