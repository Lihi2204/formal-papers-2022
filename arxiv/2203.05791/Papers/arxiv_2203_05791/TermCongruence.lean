module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yukihiro Oda, Daisuke Kimura, "A study for
   recovering the cut-elimination property in cyclic proof systems by restricting the arity of
   inductive predicates", arXiv:2203.05791 (v2), https://arxiv.org/abs/2203.05791. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Logic.Relation
public import Papers.arxiv_2203_05791.ProofSystem

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Term Congruence, Indices, Root-Like Sequents, and Cut-Free Shape

This file formalizes unary term decomposition for the counterexample signature `{s, e, n; TeF,
FsT}`, the syntactic shape of cut-free derivations of `TeF(s) ⊢ FsT(e)`, the term congruence
`≅_Γ` and dependence `~_Γ`, indices, root-like sequents, and the congruence preservation lemmas
used to establish the root-like invariant and index transitions.

## Main declarations

- `Papers.«arxiv-2203.05791».TermRoot`, `Papers.«arxiv-2203.05791».termRoot`,
  `Papers.«arxiv-2203.05791».termDepth`, `Papers.«arxiv-2203.05791».term_eq_nPow_root`:
  decomposition of terms in `counterexSig` into `n^k r` for a constant or variable root `r`.
- `Papers.«arxiv-2203.05791».IsCutFreeShaped`, `Papers.«arxiv-2203.05791».IsAllowedCutFreeRule`,
  `Papers.«arxiv-2203.05791».rem_cut_freeness`: syntactic shape of sequents and rules in cut-free
  derivations of `TeF(s) ⊢ FsT(e)`.
- `Papers.«arxiv-2203.05791».TermEquiv`, `Papers.«arxiv-2203.05791».TermDep`,
  `Papers.«arxiv-2203.05791».HasIndex`, `Papers.«arxiv-2203.05791».IsRootLike`,
  `Papers.«arxiv-2203.05791».rootLikeIndex`: term congruence, dependence, indices, and root-like
  sequents.
- `Papers.«arxiv-2203.05791».lemma_subst_rel_equiv`, `Papers.«arxiv-2203.05791».lemma_eq_rel_equiv`,
  `Papers.«arxiv-2203.05791».lemma_strcl`, `Papers.«arxiv-2203.05791».lemma_right_asp`,
  `Papers.«arxiv-2203.05791».lemma_left_asp`: substitution, equality-swap, step-chain, fresh-root,
  and non-dependence lemmas for `≅_Γ` and `~_Γ`.

## Source correspondence

- `unary_counter_example.tex` (`rem:cut-freeness`, `def:equivrel`,
  `def:deprel`, `def:index`, `def:invariant`, index-definedness lemma), `arXiv:2203.05791v2`.
- `appendix.tex` (`lemma:subst_rel`, `lemma:eq_rel`, `lemma:strcl`,
  `lemma:right_asp`, `lemma:left_asp`), `arXiv:2203.05791v2`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2203_05791

open FirstOrder

/-! ### Unary Term Decomposition (`counterexSig`) -/

/-- The underlying constant or variable root of a term in the unary signature `counterexSig`. -/
inductive TermRoot : Type
  | constS
  | constE
  | var (x : ℕ)
  deriving DecidableEq

/-- The constant or variable root `Var(t)` of a term `t` in `counterexSig`. -/
def termRoot : counterexSig.toLanguage.Term ℕ → TermRoot
  | .var x => .var x
  | .func (l := 0) .s _ => .constS
  | .func (l := 0) .e _ => .constE
  | .func (l := 1) () ts => termRoot (ts 0)
  | .func (l := _ + 2) f _ => f.elim

/-- The number of leading `n` applications of a term `t` in `counterexSig`. -/
def termDepth : counterexSig.toLanguage.Term ℕ → ℕ
  | .var _ => 0
  | .func (l := 0) _ _ => 0
  | .func (l := 1) () ts => termDepth (ts 0) + 1
  | .func (l := _ + 2) f _ => f.elim

/-- Convert a `TermRoot` back to a depth-zero term in `counterexSig`. -/
def rootToTerm : TermRoot → counterexSig.toLanguage.Term ℕ
  | .constS => sTerm
  | .constE => eTerm
  | .var x => .var x

@[simp]
theorem termRoot_var (x : ℕ) : termRoot (.var x) = .var x := by
  rfl

@[simp]
theorem termRoot_sTerm : termRoot sTerm = .constS := by
  rfl

@[simp]
theorem termRoot_eTerm : termRoot eTerm = .constE := by
  rfl

@[simp]
theorem termRoot_nTerm (t : counterexSig.toLanguage.Term ℕ) :
    termRoot (nTerm t) = termRoot t := by
  rfl

@[simp]
theorem termRoot_nPow (k : ℕ) (t : counterexSig.toLanguage.Term ℕ) :
    termRoot (nPow k t) = termRoot t := by
  induction k with
  | zero => rw [nPow_zero]
  | succ k ih => rw [nPow_succ, termRoot_nTerm, ih]

@[simp]
theorem termDepth_var (x : ℕ) : termDepth (.var x) = 0 := by
  rfl

@[simp]
theorem termDepth_sTerm : termDepth sTerm = 0 := by
  rfl

@[simp]
theorem termDepth_eTerm : termDepth eTerm = 0 := by
  rfl

@[simp]
theorem termDepth_nTerm (t : counterexSig.toLanguage.Term ℕ) :
    termDepth (nTerm t) = termDepth t + 1 := by
  rfl

@[simp]
theorem termDepth_nPow (k : ℕ) (t : counterexSig.toLanguage.Term ℕ) :
    termDepth (nPow k t) = termDepth t + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [nPow_succ, termDepth_nTerm, ih]
    omega

@[simp]
theorem rootToTerm_constS : rootToTerm .constS = sTerm := by
  rfl

@[simp]
theorem rootToTerm_constE : rootToTerm .constE = eTerm := by
  rfl

@[simp]
theorem rootToTerm_var (x : ℕ) : rootToTerm (.var x) = .var x := by
  rfl

@[simp]
theorem termRoot_rootToTerm (r : TermRoot) : termRoot (rootToTerm r) = r := by
  cases r <;> rfl

@[simp]
theorem termDepth_rootToTerm (r : TermRoot) : termDepth (rootToTerm r) = 0 := by
  cases r <;> rfl

/-- Every term in `counterexSig` uniquely decomposes as `n^(termDepth t) (rootToTerm (termRoot t))`.
-/
theorem term_eq_nPow_root (t : counterexSig.toLanguage.Term ℕ) :
    t = nPow (termDepth t) (rootToTerm (termRoot t)) := by
  induction t with
  | var x => simp only [termDepth_var, termRoot_var, rootToTerm_var, nPow_zero]
  | func f ts ih =>
    rename_i l
    match l, f with
    | 0, .s =>
      simp only [termDepth, termRoot, rootToTerm_constS, nPow_zero]
      rw [sTerm_def]
      congr 1
      funext i
      exact i.elim0
    | 0, .e =>
      simp only [termDepth, termRoot, rootToTerm_constE, nPow_zero]
      rw [eTerm_def]
      congr 1
      funext i
      exact i.elim0
    | 1, () =>
      simp only [termDepth, termRoot, nPow_succ]
      rw [nTerm_def, ← ih 0]
      congr 1
      funext i
      fin_cases i
      rfl
    | _ + 2, f => exact f.elim

theorem nTerm_injective {α : Type*} : Function.Injective (nTerm (α := α)) := by
  intro t₁ t₂ h
  rw [nTerm_def, nTerm_def] at h
  injection h with _ _ hts
  have h0 := congr_fun hts 0
  simpa using h0

theorem nPow_injective_right {α : Type*} (k : ℕ) : Function.Injective (nPow (α := α) k) := by
  induction k with
  | zero =>
    intro t₁ t₂ h
    simpa only [nPow_zero] using h
  | succ k ih =>
    intro t₁ t₂ h
    rw [nPow_succ, nPow_succ] at h
    exact ih (nTerm_injective h)

theorem nPow_eq_nPow_of_same_base {k l : ℕ} {t : counterexSig.toLanguage.Term ℕ}
    (h : nPow k t = nPow l t) : k = l := by
  have hd := congr_arg termDepth h
  simp only [termDepth_nPow] at hd
  omega

theorem termRoot_eq_var_iff (t : counterexSig.toLanguage.Term ℕ) (x : ℕ) :
    termRoot t = .var x ↔ x ∈ termVars t := by
  induction t with
  | var y =>
    simp only [termRoot_var, TermRoot.var.injEq, termVars_var, Set.mem_singleton_iff, eq_comm]
  | func f ts ih =>
    rw [termVars_func]
    rename_i l
    match l, f with
    | 0, .s => simp [termRoot]
    | 0, .e => simp [termRoot]
    | 1, () =>
      simp only [termRoot, Set.mem_iUnion]
      constructor
      · intro h
        exact ⟨0, (ih 0).mp h⟩
      · rintro ⟨i, hi⟩
        fin_cases i
        exact (ih 0).mpr hi
    | _ + 2, f => exact f.elim

theorem termRoot_eq_of_nPow_eq {k l : ℕ} {t₁ t₂ : counterexSig.toLanguage.Term ℕ}
    (h : nPow k t₁ = nPow l t₂) : termRoot t₁ = termRoot t₂ := by
  have hr := congr_arg termRoot h
  simpa only [termRoot_nPow] using hr

theorem tefFormula_injective {α : Type*} : Function.Injective (tefFormula (α := α)) := by
  intro t₁ t₂ h
  rw [tefFormula_def, tefFormula_def] at h
  simp only [BaseFormula.indPred.injEq, heq_eq_eq, true_and] at h
  have h0 := congr_fun h 0
  simpa using h0

theorem fstFormula_injective {α : Type*} : Function.Injective (fstFormula (α := α)) := by
  intro t₁ t₂ h
  rw [fstFormula_def, fstFormula_def] at h
  simp only [BaseFormula.indPred.injEq, heq_eq_eq, true_and] at h
  have h0 := congr_fun h 0
  simpa using h0

/-! ### Cut-Free Sequent and Rule Shape (`rem:cut-freeness`) -/

/-- A sequent `Γ ⊢ Δ` in `counterexSig` has cut-free shape if `Γ` contains only equations and `TeF`
formulas and `Δ` contains only `FsT` formulas. -/
def IsCutFreeShaped (S : Sequent (BaseFormula counterexSig ℕ)) : Prop :=
  (∀ φ ∈ S.ant, (∃ t₁ t₂, φ = .eq t₁ t₂) ∨ (∃ t, φ = tefFormula t)) ∧
  (∀ φ ∈ S.suc, ∃ t, φ = fstFormula t)

theorem isCutFreeShaped_def (S : Sequent (BaseFormula counterexSig ℕ)) :
    IsCutFreeShaped S ↔
      (∀ φ ∈ S.ant, (∃ t₁ t₂, φ = .eq t₁ t₂) ∨ (∃ t, φ = tefFormula t)) ∧
      (∀ φ ∈ S.suc, ∃ t, φ = fstFormula t) := by
  rfl

/-- The inference rules that can occur in a cut-free derivation of `TeF(s) ⊢ FsT(e)`. -/
def IsAllowedCutFreeRule (r : RuleApp counterexSig counterexIndDefs) : Prop :=
  r = .weak ∨
  (∃ θ, r = .subst θ) ∨
  (∃ x y t u, r = .eqLa x y t u) ∨
  (∃ a, r = .indR (n := 1) CounterexIndPred.fst ⟨0, by decide⟩ a) ∨
  (∃ a, r = .indR (n := 1) CounterexIndPred.fst ⟨1, by decide⟩ a) ∨
  (∃ args fresh, r = .caseRule (n := 1) CounterexIndPred.tef args fresh)

theorem isAllowedCutFreeRule_def (r : RuleApp counterexSig counterexIndDefs) :
    IsAllowedCutFreeRule r ↔
      r = .weak ∨
      (∃ θ, r = .subst θ) ∨
      (∃ x y t u, r = .eqLa x y t u) ∨
      (∃ a, r = .indR (n := 1) CounterexIndPred.fst ⟨0, by decide⟩ a) ∨
      (∃ a, r = .indR (n := 1) CounterexIndPred.fst ⟨1, by decide⟩ a) ∨
      (∃ args fresh, r = .caseRule (n := 1) CounterexIndPred.tef args fresh) := by
  rfl

theorem rootSequent_isCutFreeShaped : IsCutFreeShaped rootSequent := by
  refine ⟨?_, ?_⟩
  · intro φ hφ
    simp only [rootSequent_ant, Set.mem_singleton_iff] at hφ
    exact Or.inr ⟨sTerm, hφ⟩
  · intro φ hφ
    simp only [rootSequent_suc, Set.mem_singleton_iff] at hφ
    exact ⟨eTerm, hφ⟩

private theorem baseFormula_ant_shape_of_subst {θ : ℕ → counterexSig.toLanguage.Term ℕ}
    {φ : BaseFormula counterexSig ℕ}
    (h : (∃ t₁ t₂, φ.subst θ = .eq t₁ t₂) ∨ (∃ t, φ.subst θ = tefFormula t)) :
    (∃ t₁ t₂, φ = .eq t₁ t₂) ∨ (∃ t, φ = tefFormula t) := by
  cases φ with
  | eq t₁ t₂ => exact Or.inl ⟨t₁, t₂, rfl⟩
  | ordPred Q _ => exact Q.elim
  | indPred P ts =>
    rename_i n
    match n, P with
    | 1, .tef =>
      refine Or.inr ⟨ts 0, ?_⟩
      rw [tefFormula_def]
      congr 1
      funext i
      fin_cases i
      rfl
    | 1, .fst =>
      rcases h with ⟨t₁, t₂, heq⟩ | ⟨t, heq⟩
      · simp [BaseFormula.subst_indPred] at heq
      · rw [tefFormula_def, BaseFormula.subst_indPred] at heq
        simp at heq
    | 0, P => exact P.elim
    | _ + 2, P => exact P.elim

private theorem baseFormula_suc_shape_of_subst {θ : ℕ → counterexSig.toLanguage.Term ℕ}
    {φ : BaseFormula counterexSig ℕ}
    (h : ∃ t, φ.subst θ = fstFormula t) :
    ∃ t, φ = fstFormula t := by
  cases φ with
  | eq t₁ t₂ =>
    rcases h with ⟨t, heq⟩
    rw [fstFormula_def, BaseFormula.subst_eq] at heq
    simp at heq
  | ordPred Q _ => exact Q.elim
  | indPred P ts =>
    rename_i n
    match n, P with
    | 1, .fst =>
      refine ⟨ts 0, ?_⟩
      rw [fstFormula_def]
      congr 1
      funext i
      fin_cases i
      rfl
    | 1, .tef =>
      rcases h with ⟨t, heq⟩
      rw [fstFormula_def, BaseFormula.subst_indPred] at heq
      simp at heq
    | 0, P => exact P.elim
    | _ + 2, P => exact P.elim

private theorem cutFree_rule_step
    {r : RuleApp counterexSig counterexIndDefs}
    {prems : List (Sequent (BaseFormula counterexSig ℕ))}
    {concl : Sequent (BaseFormula counterexSig ℕ)}
    (hS : IsCutFreeShaped concl) (hncut : ¬r.isCut)
    (hinst : RuleInstance counterexSig counterexIndDefs r prems concl) :
    IsAllowedCutFreeRule r ∧ ∀ prem ∈ prems, IsCutFreeShaped prem := by
  cases r with
  | axiomRule =>
    rw [ruleInstance_axiom] at hinst
    rcases hinst with ⟨_, ⟨φ, hφ_ant, hφ_suc⟩⟩
    rcases hS.2 φ hφ_suc with ⟨t, rfl⟩
    rcases hS.1 (fstFormula t) hφ_ant with ⟨t₁, t₂, heq⟩ | ⟨t', heq⟩
    · rw [fstFormula_def] at heq
      simp at heq
    · rw [fstFormula_def, tefFormula_def] at heq
      simp at heq
  | weak =>
    rw [ruleInstance_weak] at hinst
    rcases hinst with ⟨prem, rfl, hant, hsuc⟩
    refine ⟨Or.inl rfl, ?_⟩
    intro p hp
    simp only [List.mem_singleton] at hp
    subst hp
    exact ⟨fun φ hφ ↦ hS.1 φ (hant hφ), fun φ hφ ↦ hS.2 φ (hsuc hφ)⟩
  | cut φ =>
    exact (hncut (RuleApp.isCut_cut φ)).elim
  | subst θ =>
    rw [ruleInstance_subst] at hinst
    rcases hinst with ⟨prem, rfl, hconcl⟩
    refine ⟨Or.inr (Or.inl ⟨θ, rfl⟩), ?_⟩
    intro p hp
    simp only [List.mem_singleton] at hp
    subst hp
    refine ⟨fun φ hφ ↦ baseFormula_ant_shape_of_subst (θ := θ) ?_,
      fun φ hφ ↦ baseFormula_suc_shape_of_subst (θ := θ) ?_⟩
    · exact hS.1 (φ.subst θ) (by rw [hconcl, Sequent.subst_ant]; exact ⟨φ, hφ, rfl⟩)
    · exact hS.2 (φ.subst θ) (by rw [hconcl, Sequent.subst_suc]; exact ⟨φ, hφ, rfl⟩)
  | eqLa x y t u =>
    rw [ruleInstance_eqLa] at hinst
    rcases hinst with ⟨prem, rfl, base, hcant, hcsuc, hpant, hpsuc⟩
    refine ⟨Or.inr (Or.inr (Or.inl ⟨x, y, t, u, rfl⟩)), ?_⟩
    intro p hp
    simp only [List.mem_singleton] at hp
    subst hp
    refine ⟨?_, ?_⟩
    · intro φ hφ
      rw [hpant] at hφ
      rcases hφ with rfl | ⟨ψ, hψ, rfl⟩
      · exact Or.inl ⟨t, u, rfl⟩
      · have hψ_shape := baseFormula_ant_shape_of_subst
          (hS.1 (ψ.subst (swapSubst x y t u)) (by rw [hcant]; exact Or.inr ⟨ψ, hψ, rfl⟩))
        rcases hψ_shape with ⟨t₁, t₂, rfl⟩ | ⟨t₀, rfl⟩
        · exact Or.inl ⟨_, _, BaseFormula.subst_eq _ _ _⟩
        · exact Or.inr ⟨_, tefFormula_subst _ _⟩
    · intro φ hφ
      rw [hpsuc] at hφ
      rcases hφ with ⟨ψ, hψ, rfl⟩
      have hψ_shape := baseFormula_suc_shape_of_subst
        (hS.2 (ψ.subst (swapSubst x y t u)) (by rw [hcsuc]; exact ⟨ψ, hψ, rfl⟩))
      rcases hψ_shape with ⟨t₀, rfl⟩
      exact ⟨_, fstFormula_subst _ _⟩
  | eqR t =>
    rw [ruleInstance_eqR] at hinst
    rcases hinst with ⟨_, hmem⟩
    rcases hS.2 (.eq t t) hmem with ⟨u, heq⟩
    rw [fstFormula_def] at heq
    simp at heq
  | indR P idx args =>
    rw [ruleInstance_indR] at hinst
    rename_i n
    match n, P with
    | 0, P => exact P.elim
    | _ + 2, P => exact P.elim
    | 1, .tef =>
      rcases hinst with ⟨Δ', hcsuc, _⟩
      rcases hS.2 _ (by rw [hcsuc]; exact Set.mem_insert _ _) with ⟨t, heq⟩
      rw [fstFormula_def] at heq
      simp at heq
    | 1, .fst =>
      rcases hinst with ⟨Δ', hcsuc, hlen, hprems⟩
      have hΔ' : ∀ φ ∈ Δ', ∃ t, φ = fstFormula t := fun φ hφ ↦
        hS.2 φ (by rw [hcsuc]; exact Set.mem_insert_of_mem _ hφ)
      fin_cases idx
      · refine ⟨Or.inr (Or.inr (Or.inr (Or.inl ⟨args, rfl⟩))), ?_⟩
        intro p hp
        have hnil : prems.length = 0 := by
          rw [ProductionFor.instAssumptions_eq, ProductionFor.instOrdAssumptions_def,
            ProductionFor.instIndAssumptions_def] at hlen
          exact hlen
        rw [List.length_eq_zero_iff] at hnil
        rw [hnil] at hp
        simp at hp
      · refine ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨args, rfl⟩)))), ?_⟩
        intro p hp
        rcases List.getElem_of_mem hp with ⟨i, hi, rfl⟩
        have hpi := hprems ⟨i, hi⟩
        refine ⟨fun φ hφ ↦ hS.1 φ (hpi.1 ▸ hφ), ?_⟩
        intro φ hφ
        have hφ' : φ ∈ insert
            (((counterexIndDefs.prods (n := 1) CounterexIndPred.fst).get
              ⟨1, by decide⟩).instAssumptions args)[i] Δ' := hpi.2 ▸ hφ
        rcases hφ' with rfl | hφΔ
        · have hinst1 :
              ((counterexIndDefs.prods (n := 1) CounterexIndPred.fst).get
                ⟨1, by decide⟩).instAssumptions args = [fstFormula (args ⟨0, by decide⟩)] := by
            rw [ProductionFor.instAssumptions_eq, ProductionFor.instOrdAssumptions_def,
              ProductionFor.instIndAssumptions_def, fstFormula_def]
            change ([] : List (BaseFormula counterexSig ℕ)) ++
              [BaseFormula.indPred (S := counterexSig) (n := 1) CounterexIndPred.fst
                (fun j ↦ (![Language.Term.var (⟨0, by decide⟩ : Fin 1)] j).subst args)] = _
            simp only [List.nil_append, List.cons.injEq, and_true]
            congr 1
            funext j
            fin_cases j
            rfl
          set φ0 := (((counterexIndDefs.prods (n := 1) CounterexIndPred.fst).get
            ⟨1, by decide⟩).instAssumptions args)[i]'(hlen ▸ hi)
          have hmem :
              φ0 ∈ ((counterexIndDefs.prods (n := 1) CounterexIndPred.fst).get
                ⟨1, by decide⟩).instAssumptions args := List.getElem_mem _
          rw [hinst1, List.mem_singleton] at hmem
          exact ⟨args ⟨0, by decide⟩, hmem⟩
        · exact hΔ' φ hφΔ
  | caseRule P args fresh =>
    rw [ruleInstance_caseRule] at hinst
    rename_i n
    match n, P with
    | 0, P => exact P.elim
    | _ + 2, P => exact P.elim
    | 1, .fst =>
      rcases hinst with ⟨Γ', hcant, _⟩
      rcases hS.1 _ (by rw [hcant]; exact Set.mem_insert _ _) with ⟨t₁, t₂, heq⟩ | ⟨t, heq⟩
      · simp at heq
      · rw [tefFormula_def] at heq
        simp at heq
    | 1, .tef =>
      rcases hinst with ⟨Γ', hcant, hlen, hprems⟩
      have hΓ' : ∀ φ ∈ Γ', (∃ t₁ t₂, φ = .eq t₁ t₂) ∨ (∃ t, φ = tefFormula t) :=
        fun φ hφ ↦ hS.1 φ (by rw [hcant]; exact Set.mem_insert_of_mem _ hφ)
      refine ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨args, fresh, rfl⟩)))), ?_⟩
      intro p hp
      rcases List.getElem_of_mem hp with ⟨i, hi, rfl⟩
      have hi2 : i < (counterexIndDefs.prods (n := 1) CounterexIndPred.tef).length := hlen ▸ hi
      have hpi := hprems ⟨i, hi2⟩
      refine ⟨?_, fun φ hφ ↦ hS.2 φ (hpi.2.2.2 ▸ hφ)⟩
      intro φ hφ
      rw [hpi.2.2.1] at hφ
      rcases hφ with ((hφΓ' | hφeq) | hφord) | hφdesc
      · exact hΓ' φ hφΓ'
      · simp only [Set.mem_ofPred_eq, ProductionFor.caseEqualities_def, List.mem_ofFn] at hφeq
        rcases hφeq with ⟨j, rfl⟩
        exact Or.inl ⟨_, _, rfl⟩
      · simp only [Set.mem_ofPred_eq, ProductionFor.instOrdAssumptions_def] at hφord
        have hi2' : i < 2 := hi2
        have hcases : i = 0 ∨ i = 1 := by omega
        rcases hcases with rfl | rfl
        · change φ ∈ [] at hφord
          simp at hφord
        · change φ ∈ [] at hφord
          simp at hφord
      · simp only [Set.mem_ofPred_eq, ProductionFor.caseDescendants_eq,
          ProductionFor.instIndAssumptions_def] at hφdesc
        have hi2' : i < 2 := hi2
        have hcases : i = 0 ∨ i = 1 := by omega
        rcases hcases with rfl | rfl
        · change φ ∈ [] at hφdesc
          simp at hφdesc
        · change φ ∈ [BaseFormula.indPred (S := counterexSig) (n := 1) CounterexIndPred.tef
            (fun j ↦ (![nTerm (Language.Term.var (⟨0, by decide⟩ : Fin 1))] j).subst
              (Language.Term.var ∘ fresh ⟨1, by decide⟩))] at hφdesc
          simp only [List.mem_singleton] at hφdesc
          refine Or.inr ⟨nTerm (.var (fresh ⟨1, by decide⟩ ⟨0, by decide⟩)), ?_⟩
          rw [hφdesc, tefFormula_def]
          congr 1
          funext j
          fin_cases j
          simp [nTerm_subst]
          rfl

/-- Remark `rem:cut-freeness`: in any cut-free derivation tree with root `TeF(s) ⊢ FsT(e)`, every
node carries a cut-free-shaped sequent and every inner node applies one of the six allowed rules.
-/
theorem rem_cut_freeness (D : DerivationTree counterexSig counterexIndDefs)
    (hcf : D.IsCutFree) (hroot : D.rootSeq = rootSequent) :
    (∀ σ (h : σ ∈ D.dom), IsCutFreeShaped (D.seqOf h)) ∧
    (∀ σ seq r, D.tree σ = some (seq, .rule r) → IsAllowedCutFreeRule r) := by
  have hshape : ∀ σ (h : σ ∈ D.dom), IsCutFreeShaped (D.seqOf h) := by
    intro σ
    induction σ using List.reverseRecOn with
    | nil =>
      intro h
      rw [D.seqOf_nil h, hroot]
      exact rootSequent_isCutFreeShaped
    | append_singleton τ n ih =>
      intro hdom
      have hτ_dom : τ ∈ D.dom := D.mem_dom.mpr (D.prefix_closed τ [n] (D.mem_dom.mp hdom))
      have hτ_shape := ih hτ_dom
      cases hτ : D.tree τ with
      | none =>
        rw [DerivationTree.mem_dom, hτ] at hτ_dom
        simp at hτ_dom
      | some pair =>
        rcases pair with ⟨seq, lbl⟩
        cases lbl with
        | bud =>
          have hnone := D.bud_no_child_any (D.mem_buds.mpr ⟨seq, hτ⟩) n
          rw [DerivationTree.mem_dom, hnone] at hdom
          simp at hdom
        | rule r =>
          have hseq_eq : seq = D.seqOf hτ_dom := (D.seqOf_eq_of_tree_eq hτ).symm
          rw [hseq_eq] at hτ
          rcases D.rule_valid τ (D.seqOf hτ_dom) r hτ with ⟨prems, hprems, hnone, hinst⟩
          have hn_lt : n < prems.length := by
            by_contra hge
            have hle : prems.length ≤ n := Nat.le_of_not_lt hge
            have hsome : (D.tree (τ ++ [prems.length])).isSome :=
              D.child_closed τ n _ hle (D.mem_dom.mp hdom)
            rw [hnone] at hsome
            simp at hsome
          rcases hprems ⟨n, hn_lt⟩ with ⟨lbl', hchild⟩
          have hstep :=
            cutFree_rule_step hτ_shape (D.isCutFree_def.mp hcf τ (D.seqOf hτ_dom) r hτ) hinst
          rw [D.seqOf_eq_of_tree_eq hchild]
          exact hstep.2 prems[n] (List.getElem_mem hn_lt)
  refine ⟨hshape, ?_⟩
  intro σ seq r htree
  have hdom : σ ∈ D.dom := by simp [DerivationTree.mem_dom, htree]
  have hseq_shape : IsCutFreeShaped seq := by
    rw [← D.seqOf_eq_of_tree_eq (h := hdom) htree]
    exact hshape σ hdom
  rcases D.rule_valid σ seq r htree with ⟨prems, _, _, hinst⟩
  exact (cutFree_rule_step hseq_shape (D.isCutFree_def.mp hcf σ seq r htree) hinst).1

/-! ### Term Congruence `≅_Γ`, Dependence `~_Γ`, Index, and Root-Like Sequents -/

/-- The smallest congruence relation `≅_Γ` on `counterexSig`-terms containing every equation
`t₁ = t₂ ∈ Γ`. -/
inductive TermEquiv (Γ : Set (BaseFormula counterexSig ℕ)) :
    counterexSig.toLanguage.Term ℕ → counterexSig.toLanguage.Term ℕ → Prop
  | mem {t₁ t₂} : BaseFormula.eq t₁ t₂ ∈ Γ → TermEquiv Γ t₁ t₂
  | refl (t) : TermEquiv Γ t t
  | symm {t₁ t₂} : TermEquiv Γ t₁ t₂ → TermEquiv Γ t₂ t₁
  | trans {t₁ t₂ t₃} : TermEquiv Γ t₁ t₂ → TermEquiv Γ t₂ t₃ → TermEquiv Γ t₁ t₃
  | congN {t₁ t₂} : TermEquiv Γ t₁ t₂ → TermEquiv Γ (nTerm t₁) (nTerm t₂)

namespace TermEquiv

theorem congNPow {Γ : Set (BaseFormula counterexSig ℕ)} {t₁ t₂ : counterexSig.toLanguage.Term ℕ}
    (k : ℕ) (h : TermEquiv Γ t₁ t₂) : TermEquiv Γ (nPow k t₁) (nPow k t₂) := by
  induction k with
  | zero => simpa only [nPow_zero] using h
  | succ k ih =>
    rw [nPow_succ, nPow_succ]
    exact ih.congN

theorem mono {Γ₁ Γ₂ : Set (BaseFormula counterexSig ℕ)} (hsub : Γ₁ ⊆ Γ₂)
    {t₁ t₂ : counterexSig.toLanguage.Term ℕ} (h : TermEquiv Γ₁ t₁ t₂) :
    TermEquiv Γ₂ t₁ t₂ := by
  induction h with
  | mem hmem => exact .mem (hsub hmem)
  | refl t => exact .refl t
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | congN _ ih => exact ih.congN

private theorem of_imp_eqs {Γ₁ Γ₂ : Set (BaseFormula counterexSig ℕ)}
    (himp : ∀ a b, BaseFormula.eq a b ∈ Γ₁ → BaseFormula.eq a b ∈ Γ₂)
    {t₁ t₂ : counterexSig.toLanguage.Term ℕ} (h : TermEquiv Γ₁ t₁ t₂) :
    TermEquiv Γ₂ t₁ t₂ := by
  induction h with
  | mem hmem => exact .mem (himp _ _ hmem)
  | refl t => exact .refl t
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | congN _ ih => exact ih.congN

theorem eq_of_same_eqs {Γ₁ Γ₂ : Set (BaseFormula counterexSig ℕ)}
    (heq : ∀ a b, BaseFormula.eq a b ∈ Γ₁ ↔ BaseFormula.eq a b ∈ Γ₂)
    {t₁ t₂ : counterexSig.toLanguage.Term ℕ} :
    TermEquiv Γ₁ t₁ t₂ ↔ TermEquiv Γ₂ t₁ t₂ :=
  ⟨of_imp_eqs fun a b ↦ (heq a b).mp, of_imp_eqs fun a b ↦ (heq a b).mpr⟩

theorem eq_of_no_eqs {Γ : Set (BaseFormula counterexSig ℕ)}
    (hno : ∀ a b, BaseFormula.eq a b ∉ Γ)
    {t₁ t₂ : counterexSig.toLanguage.Term ℕ} (h : TermEquiv Γ t₁ t₂) :
    t₁ = t₂ := by
  induction h with
  | mem hmem => exact (hno _ _ hmem).elim
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | congN _ ih => exact congr_arg nTerm ih

end TermEquiv

/-- The dependence relation `t₁ ~_Γ t₂` (`def:deprel`): `n^n t₁ ≅_Γ n^m t₂` for some `n, m ∈ ℕ`.
-/
def TermDep (Γ : Set (BaseFormula counterexSig ℕ))
    (t₁ t₂ : counterexSig.toLanguage.Term ℕ) : Prop :=
  ∃ n m : ℕ, TermEquiv Γ (nPow n t₁) (nPow m t₂)

theorem termDep_def (Γ : Set (BaseFormula counterexSig ℕ))
    (t₁ t₂ : counterexSig.toLanguage.Term ℕ) :
    TermDep Γ t₁ t₂ ↔ ∃ n m : ℕ, TermEquiv Γ (nPow n t₁) (nPow m t₂) := by
  rfl

namespace TermDep

theorem refl (Γ : Set (BaseFormula counterexSig ℕ)) (t : counterexSig.toLanguage.Term ℕ) :
    TermDep Γ t t :=
  ⟨0, 0, by rw [nPow_zero]; exact .refl t⟩

theorem symm {Γ : Set (BaseFormula counterexSig ℕ)} {t₁ t₂ : counterexSig.toLanguage.Term ℕ}
    (h : TermDep Γ t₁ t₂) : TermDep Γ t₂ t₁ := by
  rcases h with ⟨n, m, heq⟩
  exact ⟨m, n, heq.symm⟩

theorem trans {Γ : Set (BaseFormula counterexSig ℕ)} {t₁ t₂ t₃ : counterexSig.toLanguage.Term ℕ}
    (h₁ : TermDep Γ t₁ t₂) (h₂ : TermDep Γ t₂ t₃) : TermDep Γ t₁ t₃ := by
  rcases h₁ with ⟨n₁, m₁, heq₁⟩
  rcases h₂ with ⟨n₂, m₂, heq₂⟩
  have h₁' : TermEquiv Γ (nPow (n₂ + n₁) t₁) (nPow (n₂ + m₁) t₂) := by
    rw [nPow_add, nPow_add]
    exact heq₁.congNPow n₂
  have h₂' : TermEquiv Γ (nPow (m₁ + n₂) t₂) (nPow (m₁ + m₂) t₃) := by
    rw [nPow_add, nPow_add]
    exact heq₂.congNPow m₁
  rw [Nat.add_comm m₁ n₂] at h₂'
  exact ⟨n₂ + n₁, m₁ + m₂, h₁'.trans h₂'⟩

theorem congN {Γ : Set (BaseFormula counterexSig ℕ)} {t₁ t₂ : counterexSig.toLanguage.Term ℕ}
    (h : TermDep Γ t₁ t₂) : TermDep Γ (nTerm t₁) (nTerm t₂) := by
  rcases h with ⟨n, m, heq⟩
  refine ⟨n, m, ?_⟩
  rw [nPow_succ_right, nPow_succ_right]
  exact heq.congN

theorem nPow_left {Γ : Set (BaseFormula counterexSig ℕ)} (k : ℕ)
    (t₁ t₂ : counterexSig.toLanguage.Term ℕ) :
    TermDep Γ (nPow k t₁) t₂ ↔ TermDep Γ t₁ t₂ := by
  constructor
  · rintro ⟨n, m, h⟩
    rw [← nPow_add] at h
    exact ⟨n + k, m, h⟩
  · rintro ⟨n, m, h⟩
    refine ⟨n, k + m, ?_⟩
    have h' := h.congNPow k
    rw [← nPow_add, ← nPow_add, Nat.add_comm k n, nPow_add] at h'
    exact h'

theorem nPow_right {Γ : Set (BaseFormula counterexSig ℕ)} (k : ℕ)
    (t₁ t₂ : counterexSig.toLanguage.Term ℕ) :
    TermDep Γ t₁ (nPow k t₂) ↔ TermDep Γ t₁ t₂ :=
  ⟨fun h ↦ ((nPow_left k t₂ t₁).mp h.symm).symm, fun h ↦ ((nPow_left k t₂ t₁).mpr h.symm).symm⟩

theorem mono {Γ₁ Γ₂ : Set (BaseFormula counterexSig ℕ)} (hsub : Γ₁ ⊆ Γ₂)
    {t₁ t₂ : counterexSig.toLanguage.Term ℕ} (h : TermDep Γ₁ t₁ t₂) :
    TermDep Γ₂ t₁ t₂ := by
  rcases h with ⟨n, m, heq⟩
  exact ⟨n, m, heq.mono hsub⟩

theorem of_termEquiv {Γ : Set (BaseFormula counterexSig ℕ)}
    {t₁ t₂ : counterexSig.toLanguage.Term ℕ} (h : TermEquiv Γ t₁ t₂) :
    TermDep Γ t₁ t₂ :=
  ⟨0, 0, by rw [nPow_zero, nPow_zero]; exact h⟩

theorem eq_of_same_eqs {Γ₁ Γ₂ : Set (BaseFormula counterexSig ℕ)}
    (heq : ∀ a b, BaseFormula.eq a b ∈ Γ₁ ↔ BaseFormula.eq a b ∈ Γ₂)
    {t₁ t₂ : counterexSig.toLanguage.Term ℕ} :
    TermDep Γ₁ t₁ t₂ ↔ TermDep Γ₂ t₁ t₂ := by
  simp only [TermDep, TermEquiv.eq_of_same_eqs heq]

end TermDep

/-- `HasIndex Γ t d` states that `d ∈ Option ℤ` (`none` for `⊥`, `some z` for `z ∈ ℤ`) is the
index of `TeF(t)` in `Γ` (`def:index`). -/
def HasIndex (Γ : Set (BaseFormula counterexSig ℕ))
    (t : counterexSig.toLanguage.Term ℕ) : Option ℤ → Prop
  | none => ¬TermDep Γ t sTerm
  | some z =>
      (∃ n m : ℕ, TermEquiv Γ (nPow n t) (nPow m sTerm) ∧ (m : ℤ) - n = z) ∧
      ∀ n' m' : ℕ, TermEquiv Γ (nPow n' t) (nPow m' sTerm) → (m' : ℤ) - n' = z

@[simp]
theorem hasIndex_none (Γ : Set (BaseFormula counterexSig ℕ))
    (t : counterexSig.toLanguage.Term ℕ) :
    HasIndex Γ t none ↔ ¬TermDep Γ t sTerm := by
  rfl

@[simp]
theorem hasIndex_some (Γ : Set (BaseFormula counterexSig ℕ))
    (t : counterexSig.toLanguage.Term ℕ) (z : ℤ) :
    HasIndex Γ t (some z) ↔
      (∃ n m : ℕ, TermEquiv Γ (nPow n t) (nPow m sTerm) ∧ (m : ℤ) - n = z) ∧
      ∀ n' m' : ℕ, TermEquiv Γ (nPow n' t) (nPow m' sTerm) → (m' : ℤ) - n' = z := by
  rfl

/-- A sequent `Γ ⊢ Δ` is root-like (`def:invariant`) if `s ≁_Γ e`, `t ≁_Γ s` for every
`FsT(t) ∈ Δ`, and `n^n s ≅_Γ n^m s` implies `n = m`. -/
def IsRootLike (S : Sequent (BaseFormula counterexSig ℕ)) : Prop :=
  ¬TermDep S.ant sTerm eTerm ∧
  (∀ t, fstFormula t ∈ S.suc → ¬TermDep S.ant t sTerm) ∧
  (∀ n m : ℕ, TermEquiv S.ant (nPow n sTerm) (nPow m sTerm) → n = m)

theorem isRootLike_def (S : Sequent (BaseFormula counterexSig ℕ)) :
    IsRootLike S ↔
      ¬TermDep S.ant sTerm eTerm ∧
      (∀ t, fstFormula t ∈ S.suc → ¬TermDep S.ant t sTerm) ∧
      (∀ n m : ℕ, TermEquiv S.ant (nPow n sTerm) (nPow m sTerm) → n = m) := by
  rfl

theorem rootSequent_isRootLike : IsRootLike rootSequent := by
  have hno : ∀ a b, BaseFormula.eq a b ∉ rootSequent.ant := by
    intro a b hmem
    simp only [rootSequent_ant, Set.mem_singleton_iff] at hmem
    rw [tefFormula_def] at hmem
    simp at hmem
  have hse : ¬TermDep rootSequent.ant sTerm eTerm := by
    rintro ⟨n, m, heq⟩
    have hEq := TermEquiv.eq_of_no_eqs hno heq
    have hroot := termRoot_eq_of_nPow_eq hEq
    simp at hroot
  refine ⟨hse, ?_, ?_⟩
  · intro t ht
    simp only [rootSequent_suc, Set.mem_singleton_iff] at ht
    rw [fstFormula_injective ht]
    exact fun h ↦ hse h.symm
  · intro n m heq
    exact nPow_eq_nPow_of_same_base (TermEquiv.eq_of_no_eqs hno heq)

/-- If `Γ ⊢ Δ` is a root-like sequent, then every term `t` has a uniquely defined index in `Γ`. -/
theorem existsUnique_hasIndex_of_isRootLike {S : Sequent (BaseFormula counterexSig ℕ)}
    (hS : IsRootLike S) (t : counterexSig.toLanguage.Term ℕ) :
    ∃! d : Option ℤ, HasIndex S.ant t d := by
  classical
  by_cases hdep : TermDep S.ant t sTerm
  · rcases hdep with ⟨n₀, m₀, h₀⟩
    have huniq : ∀ n₁ m₁ : ℕ, TermEquiv S.ant (nPow n₁ t) (nPow m₁ sTerm) →
        (m₁ : ℤ) - n₁ = (m₀ : ℤ) - n₀ := by
      intro n₁ m₁ h₁
      have h₀' : TermEquiv S.ant (nPow (n₁ + n₀) t) (nPow (n₁ + m₀) sTerm) := by
        rw [nPow_add, nPow_add]
        exact h₀.congNPow n₁
      have h₁' : TermEquiv S.ant (nPow (n₀ + n₁) t) (nPow (n₀ + m₁) sTerm) := by
        rw [nPow_add, nPow_add]
        exact h₁.congNPow n₀
      rw [Nat.add_comm n₀ n₁] at h₁'
      have hs := hS.2.2 (n₁ + m₀) (n₀ + m₁) (h₀'.symm.trans h₁')
      omega
    refine ⟨some ((m₀ : ℤ) - n₀), ⟨⟨n₀, m₀, h₀, rfl⟩, huniq⟩, ?_⟩
    intro d hd
    cases d with
    | none => exact (hd ⟨n₀, m₀, h₀⟩).elim
    | some z =>
      congr 1
      exact (hd.2 n₀ m₀ h₀).symm
  · refine ⟨none, hdep, ?_⟩
    intro d hd
    cases d with
    | none => rfl
    | some z =>
      rcases hd.1 with ⟨n, m, hnm, _⟩
      exact (hdep ⟨n, m, hnm⟩).elim

/-- The index of `TeF(t)` in a root-like sequent `S`, taking values in `Option ℤ` (`none` for `⊥`
and `some z` for `z ∈ ℤ`). -/
noncomputable def rootLikeIndex (S : Sequent (BaseFormula counterexSig ℕ))
    (t : counterexSig.toLanguage.Term ℕ) : Option ℤ := by
  classical
  exact if h : ∃ d : Option ℤ, HasIndex S.ant t d then Classical.choose h else none

theorem hasIndex_rootLikeIndex {S : Sequent (BaseFormula counterexSig ℕ)}
    (hS : IsRootLike S) (t : counterexSig.toLanguage.Term ℕ) :
    HasIndex S.ant t (rootLikeIndex S t) := by
  classical
  have hex : ∃ d : Option ℤ, HasIndex S.ant t d :=
    (existsUnique_hasIndex_of_isRootLike hS t).exists
  simp only [rootLikeIndex, hex, ↓reduceDIte]
  exact Classical.choose_spec hex

theorem rootLikeIndex_eq_of_hasIndex {S : Sequent (BaseFormula counterexSig ℕ)}
    (hS : IsRootLike S) {t : counterexSig.toLanguage.Term ℕ} {d : Option ℤ}
    (hd : HasIndex S.ant t d) : rootLikeIndex S t = d := by
  rcases existsUnique_hasIndex_of_isRootLike hS t with ⟨d₀, _, huniq⟩
  exact (huniq _ (hasIndex_rootLikeIndex hS t)).trans (huniq _ hd).symm

theorem rootLikeIndex_eq_none_iff {S : Sequent (BaseFormula counterexSig ℕ)}
    (hS : IsRootLike S) {t : counterexSig.toLanguage.Term ℕ} :
    rootLikeIndex S t = none ↔ ¬TermDep S.ant t sTerm := by
  constructor
  · intro h
    have hi := hasIndex_rootLikeIndex hS t
    rw [h] at hi
    exact hi
  · intro hndep
    exact rootLikeIndex_eq_of_hasIndex hS hndep

theorem rootLikeIndex_eq_some_of_equiv {S : Sequent (BaseFormula counterexSig ℕ)}
    (hS : IsRootLike S) {t : counterexSig.toLanguage.Term ℕ} {n m : ℕ}
    (h : TermEquiv S.ant (nPow n t) (nPow m sTerm)) :
    rootLikeIndex S t = some ((m : ℤ) - n) := by
  refine rootLikeIndex_eq_of_hasIndex hS ⟨⟨n, m, h, rfl⟩, ?_⟩
  intro n' m' h'
  have h₁ : TermEquiv S.ant (nPow (n' + n) t) (nPow (n' + m) sTerm) := by
    rw [nPow_add, nPow_add]
    exact h.congNPow n'
  have h₂ : TermEquiv S.ant (nPow (n + n') t) (nPow (n + m') sTerm) := by
    rw [nPow_add, nPow_add]
    exact h'.congNPow n
  rw [Nat.add_comm n n'] at h₂
  have hs := hS.2.2 (n' + m) (n + m') (h₁.symm.trans h₂)
  omega

theorem rootLikeIndex_eq_some_iff {S : Sequent (BaseFormula counterexSig ℕ)}
    (hS : IsRootLike S) {t : counterexSig.toLanguage.Term ℕ} {z : ℤ} :
    rootLikeIndex S t = some z ↔
      ∃ n m : ℕ, TermEquiv S.ant (nPow n t) (nPow m sTerm) ∧ (m : ℤ) - n = z := by
  constructor
  · intro h
    have hi := hasIndex_rootLikeIndex hS t
    rw [h] at hi
    exact hi.1
  · rintro ⟨n, m, hnm, rfl⟩
    exact rootLikeIndex_eq_some_of_equiv hS hnm

theorem rootLikeIndex_sTerm {S : Sequent (BaseFormula counterexSig ℕ)}
    (hS : IsRootLike S) : rootLikeIndex S sTerm = some 0 := by
  have h := rootLikeIndex_eq_some_of_equiv hS (t := sTerm) (n := 0) (m := 0)
    (by rw [nPow_zero]; exact TermEquiv.refl sTerm)
  simpa using h

/-! ### Appendix B.1 Congruence and Dependence Lemmas -/

/-- Lemma `lemma:subst_rel` (1): substitutions preserve `≅_Γ`. -/
theorem lemma_subst_rel_equiv {Γ : Set (BaseFormula counterexSig ℕ)}
    (θ : ℕ → counterexSig.toLanguage.Term ℕ) {t₁ t₂ : counterexSig.toLanguage.Term ℕ}
    (h : TermEquiv Γ t₁ t₂) :
    TermEquiv (BaseFormula.subst θ '' Γ) (t₁.subst θ) (t₂.subst θ) := by
  induction h with
  | mem hmem => exact .mem ⟨.eq _ _, hmem, BaseFormula.subst_eq _ _ _⟩
  | refl t => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | congN _ ih =>
    rw [nTerm_subst, nTerm_subst]
    exact ih.congN

/-- Lemma `lemma:subst_rel` (2): non-dependence reflects back across substitutions. -/
theorem lemma_subst_rel_deprel {Γ : Set (BaseFormula counterexSig ℕ)}
    (θ : ℕ → counterexSig.toLanguage.Term ℕ) {t₁ t₂ : counterexSig.toLanguage.Term ℕ}
    (h : ¬TermDep (BaseFormula.subst θ '' Γ) (t₁.subst θ) (t₂.subst θ)) :
    ¬TermDep Γ t₁ t₂ := by
  rintro ⟨n, m, heq⟩
  apply h
  refine ⟨n, m, ?_⟩
  rw [← nPow_subst, ← nPow_subst]
  exact lemma_subst_rel_equiv θ heq

/-- If two substitutions are pointwise congruent modulo `Γ`, then they send every term to
`≅_Γ`-congruent terms. -/
theorem termEquiv_subst_congr {Γ : Set (BaseFormula counterexSig ℕ)}
    {θ₁ θ₂ : ℕ → counterexSig.toLanguage.Term ℕ}
    (hθ : ∀ x, TermEquiv Γ (θ₁ x) (θ₂ x)) (t : counterexSig.toLanguage.Term ℕ) :
    TermEquiv Γ (t.subst θ₁) (t.subst θ₂) := by
  rw [term_eq_nPow_root t, nPow_subst, nPow_subst]
  apply TermEquiv.congNPow
  cases termRoot t with
  | constS => simp [TermEquiv.refl]
  | constE => simp [TermEquiv.refl]
  | var x => exact hθ x

/-- Whenever `u₁ = u₂ ∈ Γ`, swapping `u₁` and `u₂` in `swapSubst v₁ v₂` preserves terms up to
`≅_Γ`. -/
theorem termEquiv_swapSubst {Γ : Set (BaseFormula counterexSig ℕ)} {v₁ v₂ : ℕ}
    {u₁ u₂ : counterexSig.toLanguage.Term ℕ} (hu : BaseFormula.eq u₁ u₂ ∈ Γ)
    (t : counterexSig.toLanguage.Term ℕ) :
    TermEquiv Γ (t.subst (swapSubst v₁ v₂ u₁ u₂)) (t.subst (swapSubst v₁ v₂ u₂ u₁)) := by
  apply termEquiv_subst_congr
  intro z
  simp only [swapSubst_apply]
  split_ifs
  · exact .mem hu
  · exact (TermEquiv.mem hu).symm
  · exact .refl _

/-- The congruence relations of the conclusion and premise of `(EqL_a)` coincide. -/
theorem termEquiv_eqLa_iff (Γ : Set (BaseFormula counterexSig ℕ)) (v₁ v₂ : ℕ)
    (u₁ u₂ a b : counterexSig.toLanguage.Term ℕ) :
    TermEquiv (insert (.eq u₁ u₂) (BaseFormula.subst (swapSubst v₁ v₂ u₁ u₂) '' Γ)) a b ↔
    TermEquiv (insert (.eq u₁ u₂) (BaseFormula.subst (swapSubst v₁ v₂ u₂ u₁) '' Γ)) a b := by
  let θ₁ := swapSubst v₁ v₂ u₁ u₂
  let θ₂ := swapSubst v₁ v₂ u₂ u₁
  let Γ₁ := insert (BaseFormula.eq u₁ u₂) (BaseFormula.subst θ₁ '' Γ)
  let Γ₂ := insert (BaseFormula.eq u₁ u₂) (BaseFormula.subst θ₂ '' Γ)
  have h12 : ∀ s₁ s₂, TermEquiv Γ₁ s₁ s₂ → TermEquiv Γ₂ s₁ s₂ := by
    intro s₁ s₂ h
    induction h with
    | mem hmem =>
      rcases hmem with hEq | ⟨φ, hφ, hφeq⟩
      · injection hEq with h1 h2
        rw [h1, h2]
        exact .mem (Set.mem_insert _ _)
      · cases φ with
        | eq r₁ r₂ =>
          simp only [BaseFormula.subst_eq, BaseFormula.eq.injEq] at hφeq
          rcases hφeq with ⟨rfl, rfl⟩
          have hu₂ : BaseFormula.eq u₁ u₂ ∈ Γ₂ := Set.mem_insert _ _
          have hr : TermEquiv Γ₂ (r₁.subst θ₂) (r₂.subst θ₂) :=
            .mem (Set.mem_insert_of_mem _ ⟨.eq r₁ r₂, hφ, BaseFormula.subst_eq _ _ _⟩)
          exact ((termEquiv_swapSubst hu₂ r₁).trans hr).trans (termEquiv_swapSubst hu₂ r₂).symm
        | ordPred _ _ => simp [BaseFormula.subst_ordPred] at hφeq
        | indPred _ _ => simp [BaseFormula.subst_indPred] at hφeq
    | refl t => exact .refl t
    | symm _ ih => exact ih.symm
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    | congN _ ih => exact ih.congN
  have h21 : ∀ s₁ s₂, TermEquiv Γ₂ s₁ s₂ → TermEquiv Γ₁ s₁ s₂ := by
    intro s₁ s₂ h
    induction h with
    | mem hmem =>
      rcases hmem with hEq | ⟨φ, hφ, hφeq⟩
      · injection hEq with h1 h2
        rw [h1, h2]
        exact .mem (Set.mem_insert _ _)
      · cases φ with
        | eq r₁ r₂ =>
          simp only [BaseFormula.subst_eq, BaseFormula.eq.injEq] at hφeq
          rcases hφeq with ⟨rfl, rfl⟩
          have hu₁ : BaseFormula.eq u₁ u₂ ∈ Γ₁ := Set.mem_insert _ _
          have hr : TermEquiv Γ₁ (r₁.subst θ₁) (r₂.subst θ₁) :=
            .mem (Set.mem_insert_of_mem _ ⟨.eq r₁ r₂, hφ, BaseFormula.subst_eq _ _ _⟩)
          exact ((termEquiv_swapSubst hu₁ r₁).symm.trans hr).trans (termEquiv_swapSubst hu₁ r₂)
        | ordPred _ _ => simp [BaseFormula.subst_ordPred] at hφeq
        | indPred _ _ => simp [BaseFormula.subst_indPred] at hφeq
    | refl t => exact .refl t
    | symm _ ih => exact ih.symm
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    | congN _ ih => exact ih.congN
  exact ⟨h12 a b, h21 a b⟩

/-- Equivalence version of `lemma:eq_rel` (1): `t₁[θ₁] ≅_{Γ₁} t₂[θ₁] ↔ t₁[θ₂] ≅_{Γ₂} t₂[θ₂]`. -/
theorem lemma_eq_rel_equiv_iff (Γ : Set (BaseFormula counterexSig ℕ)) (v₁ v₂ : ℕ)
    (u₁ u₂ t₁ t₂ : counterexSig.toLanguage.Term ℕ) :
    TermEquiv (insert (.eq u₁ u₂) (BaseFormula.subst (swapSubst v₁ v₂ u₁ u₂) '' Γ))
      (t₁.subst (swapSubst v₁ v₂ u₁ u₂)) (t₂.subst (swapSubst v₁ v₂ u₁ u₂)) ↔
    TermEquiv (insert (.eq u₁ u₂) (BaseFormula.subst (swapSubst v₁ v₂ u₂ u₁) '' Γ))
      (t₁.subst (swapSubst v₁ v₂ u₂ u₁)) (t₂.subst (swapSubst v₁ v₂ u₂ u₁)) := by
  let Γ₁ := insert (BaseFormula.eq u₁ u₂) (BaseFormula.subst (swapSubst v₁ v₂ u₁ u₂) '' Γ)
  have hu₁ : BaseFormula.eq u₁ u₂ ∈ Γ₁ := Set.mem_insert _ _
  rw [← termEquiv_eqLa_iff Γ v₁ v₂ u₁ u₂]
  constructor
  · intro h
    exact ((termEquiv_swapSubst hu₁ t₁).symm.trans h).trans (termEquiv_swapSubst hu₁ t₂)
  · intro h
    exact ((termEquiv_swapSubst hu₁ t₁).trans h).trans (termEquiv_swapSubst hu₁ t₂).symm

/-- Lemma `lemma:eq_rel` (1). -/
theorem lemma_eq_rel_equiv {Γ : Set (BaseFormula counterexSig ℕ)} {v₁ v₂ : ℕ}
    {u₁ u₂ t₁ t₂ : counterexSig.toLanguage.Term ℕ}
    (h : TermEquiv (insert (.eq u₁ u₂) (BaseFormula.subst (swapSubst v₁ v₂ u₂ u₁) '' Γ))
      (t₁.subst (swapSubst v₁ v₂ u₂ u₁)) (t₂.subst (swapSubst v₁ v₂ u₂ u₁))) :
    TermEquiv (insert (.eq u₁ u₂) (BaseFormula.subst (swapSubst v₁ v₂ u₁ u₂) '' Γ))
      (t₁.subst (swapSubst v₁ v₂ u₁ u₂)) (t₂.subst (swapSubst v₁ v₂ u₁ u₂)) :=
  (lemma_eq_rel_equiv_iff Γ v₁ v₂ u₁ u₂ t₁ t₂).mpr h

/-- Equivalence version of `lemma:eq_rel` (2) for term dependence. -/
theorem lemma_eq_rel_deprel_iff (Γ : Set (BaseFormula counterexSig ℕ)) (v₁ v₂ : ℕ)
    (u₁ u₂ t₁ t₂ : counterexSig.toLanguage.Term ℕ) :
    TermDep (insert (.eq u₁ u₂) (BaseFormula.subst (swapSubst v₁ v₂ u₁ u₂) '' Γ))
      (t₁.subst (swapSubst v₁ v₂ u₁ u₂)) (t₂.subst (swapSubst v₁ v₂ u₁ u₂)) ↔
    TermDep (insert (.eq u₁ u₂) (BaseFormula.subst (swapSubst v₁ v₂ u₂ u₁) '' Γ))
      (t₁.subst (swapSubst v₁ v₂ u₂ u₁)) (t₂.subst (swapSubst v₁ v₂ u₂ u₁)) := by
  constructor
  · rintro ⟨n, m, h⟩
    refine ⟨n, m, ?_⟩
    rw [← nPow_subst, ← nPow_subst] at h ⊢
    exact (lemma_eq_rel_equiv_iff Γ v₁ v₂ u₁ u₂ (nPow n t₁) (nPow m t₂)).mp h
  · rintro ⟨n, m, h⟩
    refine ⟨n, m, ?_⟩
    rw [← nPow_subst, ← nPow_subst] at h ⊢
    exact lemma_eq_rel_equiv h

/-- Lemma `lemma:eq_rel` (2). -/
theorem lemma_eq_rel_deprel {Γ : Set (BaseFormula counterexSig ℕ)} {v₁ v₂ : ℕ}
    {u₁ u₂ t₁ t₂ : counterexSig.toLanguage.Term ℕ}
    (h : ¬TermDep (insert (.eq u₁ u₂) (BaseFormula.subst (swapSubst v₁ v₂ u₁ u₂) '' Γ))
      (t₁.subst (swapSubst v₁ v₂ u₁ u₂)) (t₂.subst (swapSubst v₁ v₂ u₁ u₂))) :
    ¬TermDep (insert (.eq u₁ u₂) (BaseFormula.subst (swapSubst v₁ v₂ u₂ u₁) '' Γ))
      (t₁.subst (swapSubst v₁ v₂ u₂ u₁)) (t₂.subst (swapSubst v₁ v₂ u₂ u₁)) := by
  rwa [← lemma_eq_rel_deprel_iff]

/-- Single congruence step `a = b ∈ [Γ]`: `a = n^k t₁` and `b = n^k t₂` for some `k ∈ ℕ` and
`t₁ = t₂ ∈ Γ` or `t₂ = t₁ ∈ Γ`. -/
def CongStep (Γ : Set (BaseFormula counterexSig ℕ))
    (a b : counterexSig.toLanguage.Term ℕ) : Prop :=
  ∃ k t₁ t₂, (BaseFormula.eq t₁ t₂ ∈ Γ ∨ BaseFormula.eq t₂ t₁ ∈ Γ) ∧
    a = nPow k t₁ ∧ b = nPow k t₂

theorem congStep_def (Γ : Set (BaseFormula counterexSig ℕ))
    (a b : counterexSig.toLanguage.Term ℕ) :
    CongStep Γ a b ↔
      ∃ k t₁ t₂, (BaseFormula.eq t₁ t₂ ∈ Γ ∨ BaseFormula.eq t₂ t₁ ∈ Γ) ∧
        a = nPow k t₁ ∧ b = nPow k t₂ := by
  rfl

theorem CongStep.symm {Γ : Set (BaseFormula counterexSig ℕ)}
    {a b : counterexSig.toLanguage.Term ℕ} (h : CongStep Γ a b) : CongStep Γ b a := by
  rcases h with ⟨k, t₁, t₂, hmem, ha, hb⟩
  exact ⟨k, t₂, t₁, hmem.symm, hb, ha⟩

theorem CongStep.congN {Γ : Set (BaseFormula counterexSig ℕ)}
    {a b : counterexSig.toLanguage.Term ℕ} (h : CongStep Γ a b) :
    CongStep Γ (nTerm a) (nTerm b) := by
  rcases h with ⟨k, t₁, t₂, hmem, rfl, rfl⟩
  exact ⟨k + 1, t₁, t₂, hmem, (nPow_succ k t₁).symm, (nPow_succ k t₂).symm⟩

/-- Lemma `lemma:strcl`: `u₁ ≅_Γ u₂` holds iff `u₁` and `u₂` are connected by a finite chain of
single `[Γ]`-steps. -/
theorem lemma_strcl {Γ : Set (BaseFormula counterexSig ℕ)}
    {u₁ u₂ : counterexSig.toLanguage.Term ℕ} :
    TermEquiv Γ u₁ u₂ ↔ Relation.ReflTransGen (CongStep Γ) u₁ u₂ := by
  constructor
  · intro h
    induction h with
    | mem hmem =>
      exact .single ⟨0, _, _, Or.inl hmem, (nPow_zero _).symm, (nPow_zero _).symm⟩
    | refl _ => exact .refl
    | symm h' ih =>
      clear h'
      induction ih with
      | refl => exact .refl
      | tail _ hstep ih' => exact (Relation.ReflTransGen.single hstep.symm).trans ih'
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    | congN h' ih =>
      clear h'
      induction ih with
      | refl => exact .refl
      | tail _ hstep ih' => exact ih'.tail hstep.congN
  · intro h
    induction h with
    | refl => exact .refl _
    | tail _ hstep ih =>
      rcases hstep with ⟨k, t₁, t₂, hmem | hmem, rfl, rfl⟩
      · exact ih.trans ((TermEquiv.mem hmem).congNPow k)
      · exact ih.trans ((TermEquiv.mem hmem).symm.congNPow k)

/-- Predicate stating that a term root `r` occurs in a base formula `φ`. -/
def FormulaContainsRoot (r : TermRoot) : BaseFormula counterexSig ℕ → Prop
  | .eq t₁ t₂ => termRoot t₁ = r ∨ termRoot t₂ = r
  | .ordPred _ ts => ∃ i, termRoot (ts i) = r
  | .indPred _ ts => ∃ i, termRoot (ts i) = r

@[simp]
theorem formulaContainsRoot_eq (r : TermRoot) (t₁ t₂ : counterexSig.toLanguage.Term ℕ) :
    FormulaContainsRoot r (.eq t₁ t₂) ↔ termRoot t₁ = r ∨ termRoot t₂ = r := by
  rfl

@[simp]
theorem formulaContainsRoot_ordPred (r : TermRoot) {n : ℕ}
    (Q : counterexSig.OrdPred n) (ts : Fin n → counterexSig.toLanguage.Term ℕ) :
    FormulaContainsRoot r (.ordPred Q ts) ↔ ∃ i, termRoot (ts i) = r := by
  rfl

@[simp]
theorem formulaContainsRoot_indPred (r : TermRoot) {n : ℕ}
    (P : counterexSig.IndPred n) (ts : Fin n → counterexSig.toLanguage.Term ℕ) :
    FormulaContainsRoot r (.indPred P ts) ↔ ∃ i, termRoot (ts i) = r := by
  rfl

theorem formulaContainsRoot_var_iff (x : ℕ) (φ : BaseFormula counterexSig ℕ) :
    FormulaContainsRoot (.var x) φ ↔ x ∈ φ.freeVars := by
  cases φ with
  | eq t₁ t₂ =>
    simp only [formulaContainsRoot_eq, BaseFormula.freeVars_eq, Set.mem_union, termRoot_eq_var_iff]
  | ordPred _ ts =>
    simp only [formulaContainsRoot_ordPred, BaseFormula.freeVars_ordPred, Set.mem_iUnion,
      termRoot_eq_var_iff]
  | indPred _ ts =>
    simp only [formulaContainsRoot_indPred, BaseFormula.freeVars_indPred, Set.mem_iUnion,
      termRoot_eq_var_iff]

private inductive CongPath (Γ : Set (BaseFormula counterexSig ℕ)) :
    ℕ → counterexSig.toLanguage.Term ℕ → counterexSig.toLanguage.Term ℕ → Prop
  | nil (a) : CongPath Γ 0 a a
  | cons {n a b c} : CongStep Γ a b → CongPath Γ n b c → CongPath Γ (n + 1) a c

private theorem congPath_of_reflTransGen {Γ : Set (BaseFormula counterexSig ℕ)}
    {a b : counterexSig.toLanguage.Term ℕ}
    (h : Relation.ReflTransGen (CongStep Γ) a b) : ∃ n, CongPath Γ n a b := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, .nil _⟩
  | head hab _ ih =>
    rcases ih with ⟨n, hp⟩
    exact ⟨n + 1, .cons hab hp⟩

/-- Lemma `lemma:right_asp`: adding an equation `u = u'` whose right-hand root `Var(u')` does not
occur in `Γ₁`, `u`, `t`, or `t'` is conservative for congruence between `t` and `t'`. -/
theorem lemma_right_asp {Γ₁ : Set (BaseFormula counterexSig ℕ)}
    {u u' t t' : counterexSig.toLanguage.Term ℕ}
    (hΓ₁ : ∀ φ ∈ Γ₁, ¬FormulaContainsRoot (termRoot u') φ)
    (hu : termRoot u ≠ termRoot u')
    (ht : termRoot t ≠ termRoot u')
    (ht' : termRoot t' ≠ termRoot u')
    (heq : TermEquiv (insert (.eq u u') Γ₁) t t') :
    TermEquiv Γ₁ t t' := by
  have hstep_of_root_right : ∀ {a b}, CongStep (insert (.eq u u') Γ₁) a b →
      termRoot b = termRoot u' → ∃ k, a = nPow k u ∧ b = nPow k u' := by
    rintro a b ⟨k, s₁, s₂, hmem | hmem, rfl, rfl⟩ hrb
    · rcases hmem with hEq | hIn
      · injection hEq with h1 h2
        rw [h1, h2]
        exact ⟨k, rfl, rfl⟩
      · exact (hΓ₁ _ hIn (Or.inr (by simpa using hrb))).elim
    · rcases hmem with hEq | hIn
      · injection hEq with h1 h2
        rw [h1] at hrb
        exact (hu (by simpa using hrb)).elim
      · exact (hΓ₁ _ hIn (Or.inl (by simpa using hrb))).elim
  have hstep_of_root_left : ∀ {a b}, CongStep (insert (.eq u u') Γ₁) a b →
      termRoot a = termRoot u' → ∃ k, a = nPow k u' ∧ b = nPow k u := by
    intro a b hab hra
    rcases hstep_of_root_right hab.symm hra with ⟨k, hb, ha⟩
    exact ⟨k, ha, hb⟩
  have hstep_mem_Γ₁ : ∀ {a b}, CongStep (insert (.eq u u') Γ₁) a b →
      termRoot a ≠ termRoot u' → termRoot b ≠ termRoot u' → CongStep Γ₁ a b := by
    rintro a b ⟨k, s₁, s₂, hmem | hmem, rfl, rfl⟩ hra hrb
    · rcases hmem with hEq | hIn
      · injection hEq with _ h2
        rw [h2] at hrb
        exact (hrb (termRoot_nPow k u')).elim
      · exact ⟨k, s₁, s₂, Or.inl hIn, rfl, rfl⟩
    · rcases hmem with hEq | hIn
      · injection hEq with _ h2
        rw [h2] at hra
        exact (hra (termRoot_nPow k u')).elim
      · exact ⟨k, s₁, s₂, Or.inr hIn, rfl, rfl⟩
  have hmain : ∀ n, ∀ a b, termRoot a ≠ termRoot u' → termRoot b ≠ termRoot u' →
      CongPath (insert (.eq u u') Γ₁) n a b → TermEquiv Γ₁ a b := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro a b ha hb hpath
      cases hpath with
      | nil _ => exact .refl _
      | cons hab hbc =>
        rename_i m mid
        by_cases hmid : termRoot mid = termRoot u'
        · cases hbc with
          | nil _ => exact (hb hmid).elim
          | cons hmd hdc =>
            rename_i m' nxt
            rcases hstep_of_root_right hab hmid with ⟨k₁, rfl, hmid₁⟩
            rcases hstep_of_root_left hmd hmid with ⟨k₂, hmid₂, rfl⟩
            have hk : k₁ = k₂ := nPow_eq_nPow_of_same_base (hmid₁.symm.trans hmid₂)
            subst hk
            exact ih m' (by omega) _ _ ha hb hdc
        · have hab₁ : TermEquiv Γ₁ a mid :=
            lemma_strcl.mpr (.single (hstep_mem_Γ₁ hab ha hmid))
          exact hab₁.trans (ih m (by omega) _ _ hmid hb hbc)
  rcases congPath_of_reflTransGen (lemma_strcl.mp heq) with ⟨n, hpath⟩
  exact hmain n t t' ht ht' hpath

/-- Specialization of `lemma:right_asp` to a fresh variable `x` not occurring in `Γ₁`, `u`, `t`,
or `t'`. -/
theorem lemma_right_asp_fresh_var {Γ₁ : Set (BaseFormula counterexSig ℕ)}
    {u t t' : counterexSig.toLanguage.Term ℕ} {x : ℕ}
    (hxΓ : x ∉ Sequent.setFreeVars Γ₁)
    (hxu : x ∉ termVars u)
    (hxt : x ∉ termVars t)
    (hxt' : x ∉ termVars t')
    (heq : TermEquiv (insert (.eq u (.var x)) Γ₁) t t') :
    TermEquiv Γ₁ t t' := by
  refine lemma_right_asp ?_ ?_ ?_ ?_ heq
  · intro φ hφ hcont
    rw [termRoot_var, formulaContainsRoot_var_iff] at hcont
    exact hxΓ (Sequent.mem_setFreeVars.mpr ⟨φ, hφ, hcont⟩)
  · intro h
    exact hxu ((termRoot_eq_var_iff u x).mp h)
  · intro h
    exact hxt ((termRoot_eq_var_iff t x).mp h)
  · intro h
    exact hxt' ((termRoot_eq_var_iff t' x).mp h)

/-- Lemma `lemma:left_asp`: adding an equation `u = u'` whose sides are both `~_{Γ₁}`-independent
of `t` does not enlarge the congruence class of `t`. -/
theorem lemma_left_asp {Γ₁ : Set (BaseFormula counterexSig ℕ)}
    {u u' t t' : counterexSig.toLanguage.Term ℕ}
    (hnu : ¬TermDep Γ₁ t u) (hnu' : ¬TermDep Γ₁ t u')
    (heq : TermEquiv (insert (.eq u u') Γ₁) t t') :
    TermEquiv Γ₁ t t' := by
  have hrtg := lemma_strcl.mp heq
  clear heq
  induction hrtg with
  | refl => exact .refl t
  | tail _ hstep ih =>
    rcases hstep with ⟨k, s₁, s₂, hmem | hmem, rfl, rfl⟩
    · rcases hmem with hEq | hIn
      · injection hEq with h1 _
        rw [h1] at ih
        exact (hnu ⟨0, k, by rw [nPow_zero]; exact ih⟩).elim
      · exact ih.trans ((TermEquiv.mem hIn).congNPow k)
    · rcases hmem with hEq | hIn
      · injection hEq with _ h2
        rw [h2] at ih
        exact (hnu' ⟨0, k, by rw [nPow_zero]; exact ih⟩).elim
      · exact ih.trans ((TermEquiv.mem hIn).symm.congNPow k)

end Papers.arxiv_2203_05791
