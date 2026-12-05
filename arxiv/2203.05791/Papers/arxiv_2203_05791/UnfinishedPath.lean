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

public import Papers.arxiv_2203_05791.TermCongruence

import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.FinCases

/-!
# Unfinished Paths, Index Transitions, Key Lemma, and Rightmost Paths

This file formalizes switching points, left/right `Case TeF` steps, unfinished finite and infinite
paths, the root-like invariant along unfinished paths, index transitions along traces, the key
switching-point lemma for cut-free cyclic proofs of `TeF(s) ⊢ FsT(e)`, and rightmost infinite
paths. All results are proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2203.05791».IsSwitchingPoint`,
  `Papers.«arxiv-2203.05791».IsLeftCaseTeFStep`,
  `Papers.«arxiv-2203.05791».IsRightCaseTeFStep`: switching points and left/right assumptions of
  `(Case TeF)`.
- `Papers.«arxiv-2203.05791».IsUnfinishedFinPath`,
  `Papers.«arxiv-2203.05791».IsUnfinishedInfPath`: finite and infinite unfinished paths.
- `Papers.«arxiv-2203.05791».not_indR_fstBase_of_isRootLike`,
  `Papers.«arxiv-2203.05791».rootLike_step_of_unfinished`,
  `Papers.«arxiv-2203.05791».lemma_invariant_fin`,
  `Papers.«arxiv-2203.05791».lemma_invariant_inf`: preservation of the root-like invariant along
  unfinished paths.
- `Papers.«arxiv-2203.05791».exists_trace_terms_of_isInfTrace`,
  `Papers.«arxiv-2203.05791».lemma_index`,
  `Papers.«arxiv-2203.05791».range_rootLikeIndex_finite_of_treeUnfolding`: index evolution and
  finiteness along traces following unfinished paths.
- `Papers.«arxiv-2203.05791».IsRightmostStep`,
  `Papers.«arxiv-2203.05791».rightmostStep_exists`,
  `Papers.«arxiv-2203.05791».IsRightmostInfPath`,
  `Papers.«arxiv-2203.05791».isUnfinishedInfPath_of_isRightmostInfPath`,
  `Papers.«arxiv-2203.05791».lemma_rightmost`: existence of infinite unfinished rightmost paths
  from any root-like node of a cut-free `Cℬ^ω` pre-proof tree-unfolding.

## Source correspondence

- `unary_counter_example.tex` (`def:switching_point`,
  `def:bad-path`, `lemma:invariant`, `lemma:index`, rightmost path definition,
  `lemma:rightmost`), `arXiv:2203.05791v2`.
- `appendix.tex` (`appendix:lemma-invariant`,
  `appendix:lemma-index`), `arXiv:2203.05791v2`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2203_05791

open FirstOrder

/-! ### Private Helpers for Counterexample Productions and Derivation Steps -/

private theorem append_singleton_inj {σ : Node} {a b : ℕ} (h : σ ++ [a] = σ ++ [b]) : a = b :=
  (List.cons.inj (List.append_cancel_left h)).1

private theorem indPred_tef_eq_tefFormula (args : Fin 1 → counterexSig.toLanguage.Term ℕ) :
    BaseFormula.indPred (S := counterexSig) (n := 1) CounterexIndPred.tef args =
      tefFormula (args 0) := by
  rw [tefFormula_def]; congr 1; funext j; fin_cases j; rfl

private theorem indPred_fst_eq_fstFormula (args : Fin 1 → counterexSig.toLanguage.Term ℕ) :
    BaseFormula.indPred (S := counterexSig) (n := 1) CounterexIndPred.fst args =
      fstFormula (args 0) := by
  rw [fstFormula_def]; congr 1; funext j; fin_cases j; rfl

private theorem tefFormula_of_subst_eq {θ : ℕ → counterexSig.toLanguage.Term ℕ}
    {φ : BaseFormula counterexSig ℕ} {t : counterexSig.toLanguage.Term ℕ}
    (h : φ.subst θ = tefFormula t) :
    ∃ t₀, φ = tefFormula t₀ ∧ t₀.subst θ = t := by
  cases φ with
  | eq t₁ t₂ => rw [BaseFormula.subst_eq, tefFormula_def] at h; simp at h
  | ordPred Q _ => exact Q.elim
  | indPred P ts =>
    rename_i n
    match n, P with
    | 0, P => exact P.elim
    | _ + 2, P => exact P.elim
    | 1, .fst => rw [BaseFormula.subst_indPred, tefFormula_def] at h; simp at h
    | 1, .tef =>
      refine ⟨ts 0, indPred_tef_eq_tefFormula ts, ?_⟩
      rw [indPred_tef_eq_tefFormula ts, tefFormula_subst] at h
      exact tefFormula_injective h

private theorem fstFormula_of_subst_eq {θ : ℕ → counterexSig.toLanguage.Term ℕ}
    {φ : BaseFormula counterexSig ℕ} {t : counterexSig.toLanguage.Term ℕ}
    (h : φ.subst θ = fstFormula t) :
    ∃ t₀, φ = fstFormula t₀ ∧ t₀.subst θ = t := by
  cases φ with
  | eq t₁ t₂ => rw [BaseFormula.subst_eq, fstFormula_def] at h; simp at h
  | ordPred Q _ => exact Q.elim
  | indPred P ts =>
    rename_i n
    match n, P with
    | 0, P => exact P.elim
    | _ + 2, P => exact P.elim
    | 1, .tef => rw [BaseFormula.subst_indPred, fstFormula_def] at h; simp at h
    | 1, .fst =>
      refine ⟨ts 0, indPred_fst_eq_fstFormula ts, ?_⟩
      rw [indPred_fst_eq_fstFormula ts, fstFormula_subst] at h
      exact fstFormula_injective h

private theorem prodFsTBase_instHeadArgs
    (a : Fin ((counterexIndDefs.prods (n := 1) CounterexIndPred.fst).get ⟨0, by decide⟩).numVars →
      counterexSig.toLanguage.Term ℕ) :
    ((counterexIndDefs.prods (n := 1) CounterexIndPred.fst).get ⟨0, by decide⟩).instHeadArgs a =
      ![sTerm] := by
  funext j; fin_cases j; rw [ProductionFor.instHeadArgs_apply]; exact sTerm_subst a

private theorem prodFsTStep_instHeadArgs
    (a : Fin ((counterexIndDefs.prods (n := 1) CounterexIndPred.fst).get ⟨1, by decide⟩).numVars →
      counterexSig.toLanguage.Term ℕ) :
    ((counterexIndDefs.prods (n := 1) CounterexIndPred.fst).get ⟨1, by decide⟩).instHeadArgs a =
      ![nTerm (a ⟨0, by decide⟩)] := by
  funext j; fin_cases j
  rw [ProductionFor.instHeadArgs_apply]
  change (nTerm (Language.Term.var (⟨0, by decide⟩ : Fin _))).subst a = nTerm (a ⟨0, by decide⟩)
  rw [nTerm_subst]; rfl

private theorem prodFsTStep_instAssumptions
    (a : Fin ((counterexIndDefs.prods (n := 1) CounterexIndPred.fst).get ⟨1, by decide⟩).numVars →
      counterexSig.toLanguage.Term ℕ) :
    ((counterexIndDefs.prods (n := 1) CounterexIndPred.fst).get ⟨1, by decide⟩).instAssumptions a =
      [fstFormula (a ⟨0, by decide⟩)] := by
  rw [ProductionFor.instAssumptions_eq, ProductionFor.instOrdAssumptions_def,
    ProductionFor.instIndAssumptions_def, fstFormula_def]
  change ([] : List (BaseFormula counterexSig ℕ)) ++
    [BaseFormula.indPred (S := counterexSig) (n := 1) CounterexIndPred.fst
      (fun j ↦ (![Language.Term.var (⟨0, by decide⟩ : Fin _)] j).subst a)] = _
  simp only [List.nil_append, List.cons.injEq, and_true]
  congr 1; funext j; fin_cases j; rfl

private theorem prodTeFBase_caseEqualities (args : Fin 1 → counterexSig.toLanguage.Term ℕ)
    (y : Fin ((counterexIndDefs.prods (n := 1) CounterexIndPred.tef).get ⟨0, by decide⟩).numVars →
      ℕ) :
    ((counterexIndDefs.prods (n := 1) CounterexIndPred.tef).get ⟨0, by decide⟩).caseEqualities
      args y = [.eq (args 0) eTerm] := by
  rw [ProductionFor.caseEqualities_def]
  change List.ofFn (fun j : Fin 1 ↦
    BaseFormula.eq (args j) ((![eTerm] j).subst (Language.Term.var ∘ y))) = _
  simp only [List.ofFn_succ, Fin.isValue, Matrix.cons_val_zero, eTerm_subst, List.ofFn_zero]

private theorem prodTeFBase_caseDescendants
    (y : Fin ((counterexIndDefs.prods (n := 1) CounterexIndPred.tef).get ⟨0, by decide⟩).numVars →
      ℕ) :
    ((counterexIndDefs.prods (n := 1) CounterexIndPred.tef).get ⟨0, by decide⟩).caseDescendants y =
      [] := by
  rw [ProductionFor.caseDescendants_eq, ProductionFor.instIndAssumptions_def]; rfl

private theorem prodTeFStep_caseEqualities (args : Fin 1 → counterexSig.toLanguage.Term ℕ)
    (y : Fin ((counterexIndDefs.prods (n := 1) CounterexIndPred.tef).get ⟨1, by decide⟩).numVars →
      ℕ) :
    ((counterexIndDefs.prods (n := 1) CounterexIndPred.tef).get ⟨1, by decide⟩).caseEqualities
      args y = [.eq (args 0) (.var (y ⟨0, by decide⟩))] := by
  rw [ProductionFor.caseEqualities_def]
  change List.ofFn (fun j : Fin 1 ↦
    BaseFormula.eq (args j)
      ((![Language.Term.var (⟨0, by decide⟩ : Fin _)] j).subst (Language.Term.var ∘ y))) = _
  simp only [List.ofFn_succ, Fin.isValue, Matrix.cons_val_zero, List.ofFn_zero]; rfl

private theorem prodTeFStep_caseDescendants
    (y : Fin ((counterexIndDefs.prods (n := 1) CounterexIndPred.tef).get ⟨1, by decide⟩).numVars →
      ℕ) :
    ((counterexIndDefs.prods (n := 1) CounterexIndPred.tef).get ⟨1, by decide⟩).caseDescendants y =
      [tefFormula (nTerm (.var (y ⟨0, by decide⟩)))] := by
  rw [ProductionFor.caseDescendants_eq, ProductionFor.instIndAssumptions_def, tefFormula_def]
  change [BaseFormula.indPred (S := counterexSig) (n := 1) CounterexIndPred.tef
    (fun j ↦ (![nTerm (Language.Term.var (⟨0, by decide⟩ : Fin _))] j).subst
      (Language.Term.var ∘ y))] = _
  simp only [List.cons.injEq, and_true]
  congr 1; funext j; fin_cases j
  change (nTerm (Language.Term.var (⟨0, by decide⟩ : Fin _))).subst (Language.Term.var ∘ y) = _
  rw [nTerm_subst]; rfl

private theorem caseTeF_ruleInstance_unpack
    {args : Fin 1 → counterexSig.toLanguage.Term ℕ}
    {fresh : ∀ idx : Fin (counterexIndDefs.prods (n := 1) CounterexIndPred.tef).length,
      Fin ((counterexIndDefs.prods (n := 1) CounterexIndPred.tef).get idx).numVars → ℕ}
    {prems : List (Sequent (BaseFormula counterexSig ℕ))}
    {concl : Sequent (BaseFormula counterexSig ℕ)}
    (hinst : RuleInstance counterexSig counterexIndDefs
      (.caseRule (n := 1) CounterexIndPred.tef args fresh) prems concl) :
    ∃ Γ' p₀ p₁,
      prems = [p₀, p₁] ∧
      concl.ant = insert (tefFormula (args 0)) Γ' ∧
      p₀.ant = insert (.eq (args 0) eTerm) Γ' ∧
      p₀.suc = concl.suc ∧
      fresh ⟨1, by decide⟩ ⟨0, by decide⟩ ∉ concl.freeVars ∧
      p₁.ant = insert (tefFormula (nTerm (.var (fresh ⟨1, by decide⟩ ⟨0, by decide⟩))))
        (insert (.eq (args 0) (.var (fresh ⟨1, by decide⟩ ⟨0, by decide⟩))) Γ') ∧
      p₁.suc = concl.suc := by
  rw [ruleInstance_caseRule] at hinst
  rcases hinst with ⟨Γ', hcant, hlen, hprems⟩
  have hlen2 : prems.length = 2 := hlen
  match prems with
  | [p₀, p₁] =>
    have hp₀ := hprems ⟨0, by decide⟩
    have hp₁ := hprems ⟨1, by decide⟩
    have hcant' : concl.ant = insert (tefFormula (args 0)) Γ' := by
      rw [← indPred_tef_eq_tefFormula args]; exact hcant
    have hp₀ant : p₀.ant = insert (.eq (args 0) eTerm) Γ' := by
      have hraw := hp₀.2.2.1
      change p₀.ant = Γ' ∪
        {φ | φ ∈ ((counterexIndDefs.prods (n := 1) CounterexIndPred.tef).get
          ⟨0, by decide⟩).caseEqualities args (fresh ⟨0, by decide⟩)} ∪
        {φ | φ ∈ ((counterexIndDefs.prods (n := 1) CounterexIndPred.tef).get
          ⟨0, by decide⟩).instOrdAssumptions (Language.Term.var ∘ fresh ⟨0, by decide⟩)} ∪
        {φ | φ ∈ ((counterexIndDefs.prods (n := 1) CounterexIndPred.tef).get
          ⟨0, by decide⟩).caseDescendants (fresh ⟨0, by decide⟩)} at hraw
      rw [prodTeFBase_caseEqualities, prodTeFBase_caseDescendants] at hraw
      have hord : ((counterexIndDefs.prods (n := 1) CounterexIndPred.tef).get
          ⟨0, by decide⟩).instOrdAssumptions (Language.Term.var ∘ fresh ⟨0, by decide⟩) = [] := by
        rw [ProductionFor.instOrdAssumptions_def]; rfl
      rw [hord] at hraw
      ext φ
      simp only [hraw, Set.mem_union, Set.mem_ofPred_eq, List.mem_singleton, List.not_mem_nil,
        Set.mem_insert_iff]
      tauto
    have hp₁ant : p₁.ant =
        insert (tefFormula (nTerm (.var (fresh ⟨1, by decide⟩ ⟨0, by decide⟩))))
          (insert (.eq (args 0) (.var (fresh ⟨1, by decide⟩ ⟨0, by decide⟩))) Γ') := by
      have hraw := hp₁.2.2.1
      change p₁.ant = Γ' ∪
        {φ | φ ∈ ((counterexIndDefs.prods (n := 1) CounterexIndPred.tef).get
          ⟨1, by decide⟩).caseEqualities args (fresh ⟨1, by decide⟩)} ∪
        {φ | φ ∈ ((counterexIndDefs.prods (n := 1) CounterexIndPred.tef).get
          ⟨1, by decide⟩).instOrdAssumptions (Language.Term.var ∘ fresh ⟨1, by decide⟩)} ∪
        {φ | φ ∈ ((counterexIndDefs.prods (n := 1) CounterexIndPred.tef).get
          ⟨1, by decide⟩).caseDescendants (fresh ⟨1, by decide⟩)} at hraw
      rw [prodTeFStep_caseEqualities, prodTeFStep_caseDescendants] at hraw
      have hord : ((counterexIndDefs.prods (n := 1) CounterexIndPred.tef).get
          ⟨1, by decide⟩).instOrdAssumptions (Language.Term.var ∘ fresh ⟨1, by decide⟩) = [] := by
        rw [ProductionFor.instOrdAssumptions_def]; rfl
      rw [hord] at hraw
      ext φ
      simp only [hraw, Set.mem_union, Set.mem_ofPred_eq, List.mem_singleton, List.not_mem_nil,
        Set.mem_insert_iff]
      tauto
    exact ⟨Γ', p₀, p₁, rfl, hcant', hp₀ant, hp₀.2.2.2, hp₁.2.1 ⟨0, by decide⟩, hp₁ant, hp₁.2.2.2⟩

private theorem indR_fstStep_ruleInstance_unpack
    {a : Fin ((counterexIndDefs.prods (n := 1) CounterexIndPred.fst).get ⟨1, by decide⟩).numVars →
      counterexSig.toLanguage.Term ℕ}
    {prems : List (Sequent (BaseFormula counterexSig ℕ))}
    {concl : Sequent (BaseFormula counterexSig ℕ)}
    (hinst : RuleInstance counterexSig counterexIndDefs
      (.indR (n := 1) CounterexIndPred.fst ⟨1, by decide⟩ a) prems concl) :
    ∃ Δ' prem,
      prems = [prem] ∧
      concl.suc = insert (fstFormula (nTerm (a ⟨0, by decide⟩))) Δ' ∧
      prem.ant = concl.ant ∧
      prem.suc = insert (fstFormula (a ⟨0, by decide⟩)) Δ' := by
  rw [ruleInstance_indR] at hinst
  rcases hinst with ⟨Δ', hcsuc, hlen, hprems⟩
  rw [prodFsTStep_instHeadArgs, indPred_fst_eq_fstFormula] at hcsuc
  simp only [Matrix.cons_val_zero] at hcsuc
  have hlen1 : prems.length = 1 := by rw [prodFsTStep_instAssumptions] at hlen; exact hlen
  rcases List.length_eq_one_iff.mp hlen1 with ⟨prem, rfl⟩
  have h0 : 0 < [prem].length := Nat.zero_lt_one
  have hp := hprems ⟨0, h0⟩
  set φ0 := (((counterexIndDefs.prods (n := 1) CounterexIndPred.fst).get
    ⟨1, by decide⟩).instAssumptions a)[0]'(hlen ▸ h0)
  have hass : φ0 = fstFormula (a ⟨0, by decide⟩) := by
    have hmem : φ0 ∈ ((counterexIndDefs.prods (n := 1) CounterexIndPred.fst).get
        ⟨1, by decide⟩).instAssumptions a := List.getElem_mem _
    rw [prodFsTStep_instAssumptions, List.mem_singleton] at hmem
    exact hmem
  have hp2 := hp.2
  change prem.suc = insert φ0 Δ' at hp2
  rw [hass] at hp2
  exact ⟨Δ', prem, rfl, hcsuc, hp.1, hp2⟩

private theorem eq_ne_tefFormula (a b t : counterexSig.toLanguage.Term ℕ) :
    BaseFormula.eq (S := counterexSig) a b ≠ tefFormula t := by
  rw [tefFormula_def]; simp

private theorem termEquiv_insert_tefFormula_iff {Γ : Set (BaseFormula counterexSig ℕ)}
    {t a b : counterexSig.toLanguage.Term ℕ} :
    TermEquiv (insert (tefFormula t) Γ) a b ↔ TermEquiv Γ a b := by
  apply TermEquiv.eq_of_same_eqs
  intro u v; simp only [Set.mem_insert_iff, eq_ne_tefFormula, false_or]

private theorem termDep_insert_tefFormula_iff {Γ : Set (BaseFormula counterexSig ℕ)}
    {t a b : counterexSig.toLanguage.Term ℕ} :
    TermDep (insert (tefFormula t) Γ) a b ↔ TermDep Γ a b := by
  apply TermDep.eq_of_same_eqs
  intro u v; simp only [Set.mem_insert_iff, eq_ne_tefFormula, false_or]

private theorem fresh_not_mem_ant_and_arg {concl : Sequent (BaseFormula counterexSig ℕ)}
    {Γ' : Set (BaseFormula counterexSig ℕ)} {t : counterexSig.toLanguage.Term ℕ} {x : ℕ}
    (hcant : concl.ant = insert (tefFormula t) Γ') (hfresh : x ∉ concl.freeVars) :
    x ∉ Sequent.setFreeVars Γ' ∧ x ∉ termVars t := by
  refine ⟨fun hx ↦ hfresh ?_, fun hx ↦ hfresh ?_⟩
  · rw [Sequent.mem_freeVars]
    rcases Sequent.mem_setFreeVars.mp hx with ⟨φ, hφ, hφx⟩
    exact Or.inl ⟨φ, by rw [hcant]; exact Set.mem_insert_of_mem _ hφ, hφx⟩
  · rw [Sequent.mem_freeVars]
    exact Or.inl ⟨tefFormula t, by rw [hcant]; exact Set.mem_insert _ _,
      by rw [tefFormula_freeVars]; exact hx⟩

private theorem child_step_rule_valid {D : DerivationTree counterexSig counterexIndDefs}
    {σ : Node} {c : ℕ} (hσ : σ ∈ D.dom) (hchild : σ ++ [c] ∈ D.dom) :
    ∃ (r : RuleApp counterexSig counterexIndDefs)
      (prems : List (Sequent (BaseFormula counterexSig ℕ)))
      (hc : c < prems.length),
      D.tree σ = some (D.seqOf hσ, .rule r) ∧
      D.seqOf hchild = prems[c] ∧
      RuleInstance counterexSig counterexIndDefs r prems (D.seqOf hσ) := by
  cases hlbl : D.ruleOf hσ with
  | bud =>
    have htree : D.tree σ = some (D.seqOf hσ, .bud) := by
      rw [D.tree_eq_some_seqOf_ruleOf hσ, hlbl]
    have hnone := D.bud_no_child_any (D.mem_buds.mpr ⟨D.seqOf hσ, htree⟩) c
    rw [DerivationTree.mem_dom, hnone] at hchild; simp at hchild
  | rule r =>
    have htree : D.tree σ = some (D.seqOf hσ, .rule r) := by
      rw [D.tree_eq_some_seqOf_ruleOf hσ, hlbl]
    rcases D.rule_valid σ (D.seqOf hσ) r htree with ⟨prems, hprems, hnone, hinst⟩
    have hc : c < prems.length := by
      by_contra hge
      have hsome := D.child_closed σ c prems.length (Nat.le_of_not_lt hge) (D.mem_dom.mp hchild)
      rw [hnone] at hsome; simp at hsome
    rcases hprems ⟨c, hc⟩ with ⟨_, hct⟩
    exact ⟨r, prems, hc, htree, D.seqOf_eq_of_tree_eq hct, hinst⟩

/-! ### Switching Points, Left/Right `Case TeF` Steps, and Unfinished Paths -/

/-- A node `σ` in a derivation tree `D` is a switching point (`def:switching_point`) if it is the
conclusion of `(Case TeF)` whose principal formula `TeF(t)` has index `⊥` (`none`). -/
def IsSwitchingPoint (D : DerivationTree counterexSig counterexIndDefs) (σ : Node) : Prop :=
  ∃ seq args fresh,
    D.tree σ = some (seq, .rule (.caseRule (n := 1) CounterexIndPred.tef args fresh)) ∧
    HasIndex seq.ant (args 0) none

theorem isSwitchingPoint_def (D : DerivationTree counterexSig counterexIndDefs) (σ : Node) :
    IsSwitchingPoint D σ ↔
      ∃ seq args fresh,
        D.tree σ = some (seq, .rule (.caseRule (n := 1) CounterexIndPred.tef args fresh)) ∧
        HasIndex seq.ant (args 0) none := by
  rfl

/-- `σ'` is the left assumption (`Γ, t = e ⊢ Δ`, child index `0`) of `(Case TeF)` at `σ`. -/
def IsLeftCaseTeFStep (D : DerivationTree counterexSig counterexIndDefs) (σ σ' : Node) : Prop :=
  ∃ seq args fresh,
    D.tree σ = some (seq, .rule (.caseRule (n := 1) CounterexIndPred.tef args fresh)) ∧
    σ' = σ ++ [0]

theorem isLeftCaseTeFStep_def (D : DerivationTree counterexSig counterexIndDefs) (σ σ' : Node) :
    IsLeftCaseTeFStep D σ σ' ↔
      ∃ seq args fresh,
        D.tree σ = some (seq, .rule (.caseRule (n := 1) CounterexIndPred.tef args fresh)) ∧
        σ' = σ ++ [0] := by
  rfl

/-- `σ'` is the right assumption (`Γ, t = x, TeF(n x) ⊢ Δ`, child index `1`) of `(Case TeF)` at
`σ`. -/
def IsRightCaseTeFStep (D : DerivationTree counterexSig counterexIndDefs) (σ σ' : Node) : Prop :=
  ∃ seq args fresh,
    D.tree σ = some (seq, .rule (.caseRule (n := 1) CounterexIndPred.tef args fresh)) ∧
    σ' = σ ++ [1]

theorem isRightCaseTeFStep_def (D : DerivationTree counterexSig counterexIndDefs) (σ σ' : Node) :
    IsRightCaseTeFStep D σ σ' ↔
      ∃ seq args fresh,
        D.tree σ = some (seq, .rule (.caseRule (n := 1) CounterexIndPred.tef args fresh)) ∧
        σ' = σ ++ [1] := by
  rfl

/-- A finite path `π` is unfinished (`def:bad-path`) if its starting sequent is root-like and
every left `(Case TeF)` step along `π` starts from a switching point. -/
def IsUnfinishedFinPath {D : DerivationTree counterexSig counterexIndDefs}
    (π : FinPath D) : Prop :=
  IsRootLike (D.seqOf (π.mem ⟨0, π.len_pos⟩)) ∧
  ∀ (i : ℕ) (hi : i + 1 < π.len),
    IsLeftCaseTeFStep D (π.nodes ⟨i, Nat.lt_of_succ_lt hi⟩) (π.nodes ⟨i + 1, hi⟩) →
    IsSwitchingPoint D (π.nodes ⟨i, Nat.lt_of_succ_lt hi⟩)

theorem isUnfinishedFinPath_def {D : DerivationTree counterexSig counterexIndDefs}
    (π : FinPath D) :
    IsUnfinishedFinPath π ↔
      IsRootLike (D.seqOf (π.mem ⟨0, π.len_pos⟩)) ∧
      ∀ (i : ℕ) (hi : i + 1 < π.len),
        IsLeftCaseTeFStep D (π.nodes ⟨i, Nat.lt_of_succ_lt hi⟩) (π.nodes ⟨i + 1, hi⟩) →
        IsSwitchingPoint D (π.nodes ⟨i, Nat.lt_of_succ_lt hi⟩) := by
  rfl

/-- An infinite path `π` is unfinished (`def:bad-path`) if its starting sequent is root-like and
every left `(Case TeF)` step along `π` starts from a switching point. -/
def IsUnfinishedInfPath {D : DerivationTree counterexSig counterexIndDefs}
    (π : InfPath D) : Prop :=
  IsRootLike (D.seqOf (π.mem 0)) ∧
  ∀ i : ℕ, IsLeftCaseTeFStep D (π.nodes i) (π.nodes (i + 1)) → IsSwitchingPoint D (π.nodes i)

theorem isUnfinishedInfPath_def {D : DerivationTree counterexSig counterexIndDefs}
    (π : InfPath D) :
    IsUnfinishedInfPath π ↔
      IsRootLike (D.seqOf (π.mem 0)) ∧
      ∀ i : ℕ,
        IsLeftCaseTeFStep D (π.nodes i) (π.nodes (i + 1)) → IsSwitchingPoint D (π.nodes i) := by
  rfl

private theorem hasIndex_none_of_isSwitchingPoint
    {D : DerivationTree counterexSig counterexIndDefs} {σ : Node}
    {seq : Sequent (BaseFormula counterexSig ℕ)} {args fresh}
    (htree : D.tree σ = some (seq, .rule (.caseRule (n := 1) CounterexIndPred.tef args fresh)))
    (hsw : IsSwitchingPoint D σ) : HasIndex seq.ant (args 0) none := by
  rcases hsw with ⟨seq', args', fresh', htree', hidx⟩
  rcases Prod.mk.inj (Option.some.inj (htree.symm.trans htree')) with ⟨rfl, hrule⟩
  injection hrule with hrc
  injection hrc with _ _ hargs _
  subst hargs
  exact hidx

/-! ### Root-Like Invariant Along Unfinished Paths (`lemma:invariant`) -/

/-- A root-like sequent cannot be the conclusion of the base rule `(FsT R₁)`. -/
theorem not_indR_fstBase_of_isRootLike
    {a : Fin ((counterexIndDefs.prods (n := 1) CounterexIndPred.fst).get ⟨0, by decide⟩).numVars →
      counterexSig.toLanguage.Term ℕ}
    {prems : List (Sequent (BaseFormula counterexSig ℕ))}
    {concl : Sequent (BaseFormula counterexSig ℕ)}
    (hroot : IsRootLike concl)
    (hinst : RuleInstance counterexSig counterexIndDefs
      (.indR (n := 1) CounterexIndPred.fst ⟨0, by decide⟩ a) prems concl) : False := by
  rw [ruleInstance_indR] at hinst
  rcases hinst with ⟨Δ', hcsuc, _, _⟩
  rw [prodFsTBase_instHeadArgs, indPred_fst_eq_fstFormula] at hcsuc
  simp only [Matrix.cons_val_zero] at hcsuc
  rw [isRootLike_def] at hroot
  exact hroot.2.1 sTerm (by rw [hcsuc]; exact Set.mem_insert _ _) (TermDep.refl concl.ant sTerm)

/-- Single-step preservation of `IsRootLike` along an unfinished step in a cut-free derivation tree
with root `TeF(s) ⊢ FsT(e)`. -/
theorem rootLike_step_of_unfinished {D : DerivationTree counterexSig counterexIndDefs}
    (hcf : D.IsCutFree) (hroot : D.rootSeq = rootSequent)
    {σ σ' : Node} (hσ : σ ∈ D.dom) (hσ' : σ' ∈ D.dom) {c : ℕ}
    (hstep : σ' = σ ++ [c])
    (hrl : IsRootLike (D.seqOf hσ))
    (hsw : IsLeftCaseTeFStep D σ σ' → IsSwitchingPoint D σ) :
    IsRootLike (D.seqOf hσ') := by
  subst hstep
  rcases child_step_rule_valid hσ hσ' with ⟨r, prems, hc, htree, hseq', hinst⟩
  have hrl' := (isRootLike_def _).mp hrl
  have hallow := (rem_cut_freeness D hcf hroot).2 σ (D.seqOf hσ) r htree
  rw [isAllowedCutFreeRule_def] at hallow
  rcases hallow with rfl | ⟨θ, rfl⟩ | ⟨x, y, u₁, u₂, rfl⟩ | ⟨a, rfl⟩ | ⟨a, rfl⟩ |
    ⟨args, fresh, rfl⟩
  · -- Case 1: Weak
    rw [ruleInstance_weak] at hinst
    rcases hinst with ⟨prem, rfl, hant, hsuc⟩
    have hc0 : c = 0 := by simp only [List.length_cons, List.length_nil] at hc; omega
    subst hc0; rw [hseq', isRootLike_def]; simp only [List.getElem_cons_zero]
    exact ⟨fun h ↦ hrl'.1 (h.mono hant), fun t ht hdep ↦ hrl'.2.1 t (hsuc ht) (hdep.mono hant),
      fun n m heq ↦ hrl'.2.2 n m (heq.mono hant)⟩
  · -- Case 2: Subst
    rw [ruleInstance_subst] at hinst
    rcases hinst with ⟨prem, rfl, hconcl⟩
    have hc0 : c = 0 := by simp only [List.length_cons, List.length_nil] at hc; omega
    subst hc0; rw [hseq', isRootLike_def]; simp only [List.getElem_cons_zero]
    have hant : (D.seqOf hσ).ant = BaseFormula.subst θ '' prem.ant := by
      rw [hconcl, Sequent.subst_ant]
    have hsuc : (D.seqOf hσ).suc = BaseFormula.subst θ '' prem.suc := by
      rw [hconcl, Sequent.subst_suc]
    refine ⟨?_, ?_, ?_⟩
    · apply lemma_subst_rel_deprel θ
      rw [sTerm_subst, eTerm_subst, ← hant]; exact hrl'.1
    · intro t ht
      apply lemma_subst_rel_deprel θ
      rw [sTerm_subst, ← hant]
      exact hrl'.2.1 (t.subst θ) (by rw [hsuc]; exact ⟨fstFormula t, ht, fstFormula_subst t θ⟩)
    · intro n m heq
      have heq' := lemma_subst_rel_equiv θ heq
      rw [nPow_subst, nPow_subst, sTerm_subst, ← hant] at heq'
      exact hrl'.2.2 n m heq'
  · -- Case 3: =L'
    rw [ruleInstance_eqLa] at hinst
    rcases hinst with ⟨prem, rfl, base, hcant, hcsuc, hpant, hpsuc⟩
    have hc0 : c = 0 := by simp only [List.length_cons, List.length_nil] at hc; omega
    subst hc0; rw [hseq', isRootLike_def]; simp only [List.getElem_cons_zero]
    refine ⟨?_, ?_, ?_⟩
    · rw [hpant]
      have h2 := lemma_eq_rel_deprel (Γ := base.ant) (v₁ := x) (v₂ := y) (u₁ := u₁) (u₂ := u₂)
        (t₁ := sTerm) (t₂ := eTerm) (by rw [sTerm_subst, eTerm_subst, ← hcant]; exact hrl'.1)
      rwa [sTerm_subst, eTerm_subst] at h2
    · intro t ht
      rw [hpsuc] at ht
      rcases ht with ⟨ψ, hψ, hψeq⟩
      rcases fstFormula_of_subst_eq hψeq with ⟨t₀, rfl, rfl⟩
      rw [hpant]
      have h2 := lemma_eq_rel_deprel (Γ := base.ant) (v₁ := x) (v₂ := y) (u₁ := u₁) (u₂ := u₂)
        (t₁ := t₀) (t₂ := sTerm) (by
          rw [sTerm_subst, ← hcant]
          exact hrl'.2.1 (t₀.subst (swapSubst x y u₁ u₂))
            (by rw [hcsuc]; exact ⟨fstFormula t₀, hψ, fstFormula_subst _ _⟩))
      rwa [sTerm_subst] at h2
    · intro n m heq
      rw [hpant] at heq
      have heq2 := lemma_eq_rel_equiv (Γ := base.ant) (v₁ := x) (v₂ := y) (u₁ := u₁) (u₂ := u₂)
        (t₁ := nPow n sTerm) (t₂ := nPow m sTerm)
        (by simpa only [nPow_subst, sTerm_subst] using heq)
      rw [nPow_subst, nPow_subst, sTerm_subst, ← hcant] at heq2
      exact hrl'.2.2 n m heq2
  · -- Case 4: FsT R₁ (impossible)
    exact (not_indR_fstBase_of_isRootLike hrl hinst).elim
  · -- Case 5: FsT R₂
    rcases indR_fstStep_ruleInstance_unpack hinst with ⟨Δ', prem, rfl, hcsuc, hpant, hpsuc⟩
    have hc0 : c = 0 := by simp only [List.length_cons, List.length_nil] at hc; omega
    subst hc0; rw [hseq', isRootLike_def]; simp only [List.getElem_cons_zero]
    refine ⟨by rw [hpant]; exact hrl'.1, ?_, by rw [hpant]; exact hrl'.2.2⟩
    intro t' ht'
    rw [hpant]; rw [hpsuc] at ht'
    rcases ht' with hEq | hmem
    · have ht'eq : t' = a ⟨0, by decide⟩ := fstFormula_injective hEq
      subst ht'eq
      have hnd := hrl'.2.1 (nTerm (a ⟨0, by decide⟩)) (by rw [hcsuc]; exact Set.mem_insert _ _)
      have h1 : nTerm (a ⟨0, by decide⟩) = nPow 1 (a ⟨0, by decide⟩) := by
        rw [nPow_succ, nPow_zero]
      rw [h1, TermDep.nPow_left] at hnd
      exact hnd
    · exact hrl'.2.1 t' (by rw [hcsuc]; exact Set.mem_insert_of_mem _ hmem)
  · -- Case 6: Case TeF
    rcases caseTeF_ruleInstance_unpack hinst with
      ⟨Γ', p₀, p₁, rfl, hcant, hp₀ant, hp₀suc, hfresh, hp₁ant, hp₁suc⟩
    have hc_cases : c = 0 ∨ c = 1 := by simp at hc; omega
    rcases hc_cases with rfl | rfl
    · -- Subcase 6a: Left assumption (c = 0)
      have hidx := hasIndex_none_of_isSwitchingPoint htree
        (hsw ⟨D.seqOf hσ, args, fresh, htree, rfl⟩)
      rw [hasIndex_none, hcant, termDep_insert_tefFormula_iff] at hidx
      have hrlΓ' : ¬TermDep Γ' sTerm eTerm := by
        simpa only [hcant, termDep_insert_tefFormula_iff] using hrl'.1
      have hleft_step : ∀ {n : ℕ} {b : counterexSig.toLanguage.Term ℕ},
          TermEquiv (insert (.eq (args 0) eTerm) Γ') (nPow n sTerm) b →
          TermEquiv Γ' (nPow n sTerm) b := fun heq ↦
        lemma_left_asp
          (by rw [TermDep.nPow_left]; exact fun h ↦ hidx h.symm)
          (by rw [TermDep.nPow_left]; exact hrlΓ') heq
      rw [hseq', isRootLike_def]; simp only [List.getElem_cons_zero]
      refine ⟨?_, ?_, ?_⟩
      · rw [hp₀ant, termDep_def]
        rintro ⟨n, m, heq⟩; exact hrlΓ' ((termDep_def _ _ _).mpr ⟨n, m, hleft_step heq⟩)
      · intro t' ht'
        rw [hp₀suc] at ht'; rw [hp₀ant]
        intro hdep
        rcases (termDep_def _ _ _).mp hdep.symm with ⟨n, m, heq⟩
        have hΓ' : TermDep Γ' t' sTerm :=
          TermDep.symm ((termDep_def _ _ _).mpr ⟨n, m, hleft_step heq⟩)
        rw [← termDep_insert_tefFormula_iff (t := args 0), ← hcant] at hΓ'
        exact hrl'.2.1 t' ht' hΓ'
      · intro n m heq
        rw [hp₀ant] at heq
        exact hrl'.2.2 n m (by rw [hcant, termEquiv_insert_tefFormula_iff]; exact hleft_step heq)
    · -- Subcase 6b: Right assumption (c = 1)
      rcases fresh_not_mem_ant_and_arg hcant hfresh with ⟨hxΓ', hxt⟩
      rw [hseq', isRootLike_def]; simp only [List.getElem_cons_succ, List.getElem_cons_zero]
      have hright_step : ∀ {a b : counterexSig.toLanguage.Term ℕ},
          fresh ⟨1, by decide⟩ ⟨0, by decide⟩ ∉ termVars a →
          fresh ⟨1, by decide⟩ ⟨0, by decide⟩ ∉ termVars b →
          TermEquiv p₁.ant a b → TermEquiv (D.seqOf hσ).ant a b := by
        intro a b hxa hxb heq
        rw [hp₁ant, termEquiv_insert_tefFormula_iff] at heq
        rw [hcant, termEquiv_insert_tefFormula_iff]
        exact lemma_right_asp_fresh_var hxΓ' hxt hxa hxb heq
      refine ⟨?_, ?_, ?_⟩
      · rw [termDep_def]
        rintro ⟨n, m, heq⟩
        exact hrl'.1 ((termDep_def _ _ _).mpr ⟨n, m, hright_step (by simp) (by simp) heq⟩)
      · intro t' ht'
        rw [hp₁suc] at ht'
        have hxt' : fresh ⟨1, by decide⟩ ⟨0, by decide⟩ ∉ termVars t' := fun hx ↦ hfresh <| by
          rw [Sequent.mem_freeVars]
          exact Or.inr ⟨fstFormula t', ht', by rw [fstFormula_freeVars]; exact hx⟩
        rw [termDep_def]
        rintro ⟨n, m, heq⟩
        exact hrl'.2.1 t' ht'
          ((termDep_def _ _ _).mpr ⟨n, m, hright_step (by simp [hxt']) (by simp) heq⟩)
      · intro n m heq; exact hrl'.2.2 n m (hright_step (by simp) (by simp) heq)

/-- Lemma `lemma:invariant` (finite paths): every sequent on an unfinished finite path in a
cut-free derivation tree with root `TeF(s) ⊢ FsT(e)` is root-like. -/
theorem lemma_invariant_fin {D : DerivationTree counterexSig counterexIndDefs}
    (hcf : D.IsCutFree) (hroot : D.rootSeq = rootSequent)
    {π : FinPath D} (hunf : IsUnfinishedFinPath π) (i : Fin π.len) :
    IsRootLike (D.seqOf (π.mem i)) := by
  rcases i with ⟨n, hn⟩
  induction n with
  | zero => exact hunf.1
  | succ k ih =>
    have hk : k < π.len := Nat.lt_of_succ_lt hn
    rcases π.step k hn with ⟨c, hstep⟩
    exact rootLike_step_of_unfinished hcf hroot (π.mem ⟨k, hk⟩) (π.mem ⟨k + 1, hn⟩)
      hstep (ih hk) (hunf.2 k hn)

/-- Lemma `lemma:invariant` (infinite paths): every sequent on an unfinished infinite path in a
cut-free derivation tree with root `TeF(s) ⊢ FsT(e)` is root-like. -/
theorem lemma_invariant_inf {D : DerivationTree counterexSig counterexIndDefs}
    (hcf : D.IsCutFree) (hroot : D.rootSeq = rootSequent)
    {π : InfPath D} (hunf : IsUnfinishedInfPath π) (i : ℕ) :
    IsRootLike (D.seqOf (π.mem i)) := by
  induction i with
  | zero => exact hunf.1
  | succ k ih =>
    rcases π.step k with ⟨c, hstep⟩
    exact rootLike_step_of_unfinished hcf hroot (π.mem k) (π.mem (k + 1)) hstep ih (hunf.2 k)

/-! ### Index Transitions Along Traces (`lemma:index`) -/

/-- Along any infinite trace in a cut-free derivation tree with root `TeF(s) ⊢ FsT(e)`, every
trace formula has the form `TeF(t_k)`. -/
theorem exists_trace_terms_of_isInfTrace {D : DerivationTree counterexSig counterexIndDefs}
    (hcf : D.IsCutFree) (hroot : D.rootSeq = rootSequent)
    {π : InfPath D} {p : ℕ} {τ : ℕ → BaseFormula counterexSig ℕ}
    (hτ : IsInfTrace π p τ) :
    ∃ t : ℕ → counterexSig.toLanguage.Term ℕ, ∀ k, τ k = tefFormula (t k) := by
  rw [isInfTrace_def] at hτ
  have hex : ∀ k, ∃ tk, τ k = tefFormula tk := by
    intro k
    have hshape := (isCutFreeShaped_def _).mp
      ((rem_cut_freeness D hcf hroot).1 (π.nodes (p + k)) (π.mem (p + k)))
    rcases hshape.1 (τ k) (hτ.1 k).1 with ⟨t₁, t₂, heq⟩ | ⟨tk, heq⟩
    · have hind := (hτ.1 k).2; rw [heq] at hind
      exact (BaseFormula.isIndPred_eq t₁ t₂ hind).elim
    · exact ⟨tk, heq⟩
  exact ⟨fun k ↦ Classical.choose (hex k), fun k ↦ Classical.choose_spec (hex k)⟩

private theorem isProgressStep_caseTeF_right
    {args : Fin 1 → counterexSig.toLanguage.Term ℕ}
    {fresh : ∀ idx : Fin (counterexIndDefs.prods (n := 1) CounterexIndPred.tef).length,
      Fin ((counterexIndDefs.prods (n := 1) CounterexIndPred.tef).get idx).numVars → ℕ}
    {c : ℕ} {τ₀ τ₁ : BaseFormula counterexSig ℕ}
    (hprog : IsProgressStep (.caseRule (n := 1) CounterexIndPred.tef args fresh) c τ₀ τ₁) :
    c = 1 ∧
      τ₀ = tefFormula (args 0) ∧
      τ₁ = tefFormula (nTerm (.var (fresh ⟨1, by decide⟩ ⟨0, by decide⟩))) := by
  rw [isProgressStep_caseRule] at hprog
  rcases hprog with ⟨hτ₀, hc, hdesc⟩
  have hc_cases : c = 0 ∨ c = 1 := by have hc2 : c < 2 := hc; omega
  rcases hc_cases with rfl | rfl
  · rw [prodTeFBase_caseDescendants] at hdesc; simp at hdesc
  · rw [prodTeFStep_caseDescendants, List.mem_singleton] at hdesc
    rw [indPred_tef_eq_tefFormula] at hτ₀
    exact ⟨rfl, hτ₀, hdesc⟩

/-- Lemma `lemma:index` (Appendix B.3): evolution of the index `d_k` of a trace `(τ_k)` following
tail `p` of an unfinished infinite path `π` in a cut-free derivation tree with root
`TeF(s) ⊢ FsT(e)`. -/
theorem lemma_index {D : DerivationTree counterexSig counterexIndDefs}
    (hcf : D.IsCutFree) (hroot : D.rootSeq = rootSequent)
    {π : InfPath D} (hunf : IsUnfinishedInfPath π)
    {p : ℕ} {τ : ℕ → BaseFormula counterexSig ℕ} (hτ : IsInfTrace π p τ)
    {t : ℕ → counterexSig.toLanguage.Term ℕ} (hτt : ∀ k, τ k = tefFormula (t k))
    (k : ℕ) :
    let d : ℕ → Option ℤ := fun j ↦ rootLikeIndex (D.seqOf (π.mem (p + j))) (t j)
    (d k = none → d (k + 1) = none) ∧
    ((D.ruleOf (π.mem (p + k)) = .rule .weak ∨
      ∃ θ, D.ruleOf (π.mem (p + k)) = .rule (.subst θ)) →
      d (k + 1) = d k ∨ d (k + 1) = none) ∧
    (((∃ x y u₁ u₂, D.ruleOf (π.mem (p + k)) = .rule (.eqLa x y u₁ u₂)) ∨
      ∃ a, D.ruleOf (π.mem (p + k)) =
        .rule (.indR (n := 1) CounterexIndPred.fst ⟨1, by decide⟩ a)) →
      d (k + 1) = d k) ∧
    (IsLeftCaseTeFStep D (π.nodes (p + k)) (π.nodes (p + k + 1)) → d (k + 1) = d k) ∧
    (IsRightCaseTeFStep D (π.nodes (p + k)) (π.nodes (p + k + 1)) →
      ¬IsProgressPoint π p τ k → d (k + 1) = d k) ∧
    (IsRightCaseTeFStep D (π.nodes (p + k)) (π.nodes (p + k + 1)) →
      IsProgressPoint π p τ k →
      (∀ z, d k = some z → d (k + 1) = some (z + 1)) ∧ (d k = none → d (k + 1) = none)) := by
  dsimp only
  have hrl_k := lemma_invariant_inf hcf hroot hunf (p + k)
  have hrl_k1 := lemma_invariant_inf hcf hroot hunf (p + (k + 1))
  have hτ' := (isInfTrace_def π p τ).mp hτ
  rcases hτ'.2 k with ⟨r, c, hrule, hnode_step, htr⟩
  have hmem_k1 : π.nodes (p + k) ++ [c] ∈ D.dom := hnode_step ▸ π.mem (p + (k + 1))
  rcases child_step_rule_valid (π.mem (p + k)) hmem_k1 with
    ⟨r', prems, hc, htree, hseq_c, hinst⟩
  have hr_eq : r' = r := by
    have hro := D.ruleOf_eq_of_tree_eq (h := π.mem (p + k)) htree
    rw [hrule] at hro; exact NodeRule.rule.inj hro.symm
  cases hr_eq
  have hseq_k1 : D.seqOf (π.mem (p + (k + 1))) = prems[c] := by
    have hcongr : D.seqOf (π.mem (p + (k + 1))) = D.seqOf hmem_k1 := by congr 1
    exact hcongr.trans hseq_c
  have hallow := (rem_cut_freeness D hcf hroot).2 (π.nodes (p + k))
    (D.seqOf (π.mem (p + k))) r htree
  -- Item (1): d k = none → d (k + 1) = none
  have hitem1 : rootLikeIndex (D.seqOf (π.mem (p + k))) (t k) = none →
      rootLikeIndex (D.seqOf (π.mem (p + (k + 1)))) (t (k + 1)) = none := by
    intro hnone
    rw [rootLikeIndex_eq_none_iff hrl_k] at hnone
    rw [rootLikeIndex_eq_none_iff hrl_k1]
    intro hdep1; apply hnone
    rw [isAllowedCutFreeRule_def] at hallow
    rcases hallow with rfl | ⟨θ, rfl⟩ | ⟨x, y, u₁, u₂, rfl⟩ | ⟨a, rfl⟩ | ⟨a, rfl⟩ |
      ⟨args, fresh, rfl⟩
    · rw [traceStep_weak, hτt, hτt] at htr
      have ht_eq := tefFormula_injective htr
      rw [ruleInstance_weak] at hinst
      rcases hinst with ⟨prem, rfl, hant, _⟩
      have hc0 : c = 0 := by simp only [List.length_cons, List.length_nil] at hc; omega
      subst hc0; rw [hseq_k1, List.getElem_cons_zero, ht_eq] at hdep1
      exact hdep1.mono hant
    · rw [traceStep_subst, hτt, hτt, tefFormula_subst] at htr
      have ht_eq := tefFormula_injective htr
      rw [ruleInstance_subst] at hinst
      rcases hinst with ⟨prem, rfl, hconcl⟩
      have hc0 : c = 0 := by simp only [List.length_cons, List.length_nil] at hc; omega
      subst hc0; rw [hseq_k1, List.getElem_cons_zero] at hdep1
      by_contra hndep
      apply lemma_subst_rel_deprel θ (Γ := prem.ant) (t₁ := t (k + 1)) (t₂ := sTerm) _ hdep1
      rw [← ht_eq, sTerm_subst, ← Sequent.subst_ant, ← hconcl]; exact hndep
    · rw [traceStep_eqLa, hτt, hτt] at htr
      rcases htr with ⟨φ, hφ₀, hφ₁⟩
      rcases tefFormula_of_subst_eq hφ₀.symm with ⟨t₀, rfl, ht₀⟩
      rw [tefFormula_subst] at hφ₁
      have ht₁ := tefFormula_injective hφ₁
      rw [ruleInstance_eqLa] at hinst
      rcases hinst with ⟨prem, rfl, base, hcant, _, hpant, _⟩
      have hc0 : c = 0 := by simp only [List.length_cons, List.length_nil] at hc; omega
      subst hc0; rw [hseq_k1, List.getElem_cons_zero, hpant, ht₁] at hdep1
      rw [hcant, ← ht₀, ← sTerm_subst (swapSubst x y u₁ u₂)]
      rw [← sTerm_subst (swapSubst x y u₂ u₁)] at hdep1
      exact (lemma_eq_rel_deprel_iff base.ant x y u₁ u₂ t₀ sTerm).mpr hdep1
    · exact (not_indR_fstBase_of_isRootLike hrl_k hinst).elim
    · rw [traceStep_indR, hτt, hτt] at htr
      have ht_eq := tefFormula_injective htr
      rcases indR_fstStep_ruleInstance_unpack hinst with ⟨_, prem, rfl, _, hpant, _⟩
      have hc0 : c = 0 := by simp only [List.length_cons, List.length_nil] at hc; omega
      subst hc0; rwa [hseq_k1, List.getElem_cons_zero, hpant, ht_eq] at hdep1
    · rcases caseTeF_ruleInstance_unpack hinst with
        ⟨Γ', p₀, p₁, rfl, hcant, hp₀ant, _, hfresh, hp₁ant, _⟩
      have hc_cases : c = 0 ∨ c = 1 := by simp only [List.length_cons, List.length_nil] at hc; omega
      rcases hc_cases with rfl | rfl
      · rw [traceStep_caseRule] at htr
        have ht_eq : t (k + 1) = t k := by
          rcases htr with hprog | heq
          · exact (by have := (isProgressStep_caseTeF_right hprog).1; omega)
          · rw [hτt, hτt] at heq; exact tefFormula_injective heq
        have hidx := hasIndex_none_of_isSwitchingPoint htree
          (hunf.2 (p + k) ⟨D.seqOf (π.mem (p + k)), args, fresh, htree, hnode_step⟩)
        rw [hasIndex_none, hcant, termDep_insert_tefFormula_iff] at hidx
        have hrlΓ' : ¬TermDep Γ' sTerm eTerm := by
          simpa only [hcant, termDep_insert_tefFormula_iff] using ((isRootLike_def _).mp hrl_k).1
        rw [hseq_k1, List.getElem_cons_zero, hp₀ant, ht_eq] at hdep1
        rcases (termDep_def _ _ _).mp hdep1.symm with ⟨n, m, heq⟩
        rw [hcant, termDep_insert_tefFormula_iff]
        exact TermDep.symm ((termDep_def _ _ _).mpr ⟨n, m, lemma_left_asp
          (by rw [TermDep.nPow_left]; exact fun h ↦ hidx h.symm)
          (by rw [TermDep.nPow_left]; exact hrlΓ') heq⟩)
      · rcases fresh_not_mem_ant_and_arg hcant hfresh with ⟨hxΓ', hxt⟩
        let x := fresh ⟨1, by decide⟩ ⟨0, by decide⟩
        have hxtk : x ∉ termVars (t k) := fun hx ↦ hfresh <| by
          rw [Sequent.mem_freeVars]
          exact Or.inl ⟨τ k, (hτ'.1 k).1, by rw [hτt k, tefFormula_freeVars]; exact hx⟩
        rw [hseq_k1, List.getElem_cons_succ, List.getElem_cons_zero, hp₁ant,
          termDep_insert_tefFormula_iff] at hdep1
        have hdep_tk : TermDep (insert (.eq (args 0) (.var x)) Γ') (t k) sTerm := by
          rw [traceStep_caseRule] at htr
          rcases htr with hprog | heq
          · rcases isProgressStep_caseTeF_right hprog with ⟨_, hτ₀, hτ₁⟩
            rw [hτt k] at hτ₀; rw [hτt (k + 1)] at hτ₁
            rw [tefFormula_injective hτ₀]
            rw [tefFormula_injective hτ₁] at hdep1
            have hdep_x : TermDep (insert (.eq (args 0) (.var x)) Γ') (.var x) sTerm := by
              have h1 : nTerm (.var x) = nPow 1 (.var x) := by rw [nPow_succ, nPow_zero]
              rw [h1, TermDep.nPow_left] at hdep1
              exact hdep1
            exact (TermDep.of_termEquiv (.mem (Set.mem_insert _ _))).trans hdep_x
          · rw [hτt, hτt] at heq; rwa [← tefFormula_injective heq]
        rcases (termDep_def _ _ _).mp hdep_tk with ⟨n, m, heq⟩
        rw [hcant, termDep_insert_tefFormula_iff, termDep_def]
        exact ⟨n, m, lemma_right_asp_fresh_var hxΓ' hxt
          (by simp only [termVars_nPow]; exact hxtk) (by simp) heq⟩
  refine ⟨hitem1, ?_, ?_, ?_, ?_, ?_⟩
  · -- Item (2): Weak or Subst
    intro hws
    cases hd1 : rootLikeIndex (D.seqOf (π.mem (p + (k + 1)))) (t (k + 1)) with
    | none => exact Or.inr rfl
    | some z =>
      refine Or.inl ?_
      rw [rootLikeIndex_eq_some_iff hrl_k1] at hd1
      rcases hd1 with ⟨m₀, m₁, heq1, rfl⟩
      symm; apply rootLikeIndex_eq_some_of_equiv hrl_k
      rcases hws with hweak | ⟨θ, hsubst⟩
      · have hrw : r = .weak := NodeRule.rule.inj (hrule.symm.trans hweak)
        subst hrw; rw [traceStep_weak, hτt, hτt] at htr
        have ht_eq := tefFormula_injective htr
        rw [ruleInstance_weak] at hinst
        rcases hinst with ⟨prem, rfl, hant, _⟩
        have hc0 : c = 0 := by simp only [List.length_cons, List.length_nil] at hc; omega
        subst hc0; rw [hseq_k1, List.getElem_cons_zero, ht_eq] at heq1
        exact heq1.mono hant
      · have hrs : r = .subst θ := NodeRule.rule.inj (hrule.symm.trans hsubst)
        subst hrs; rw [traceStep_subst, hτt, hτt, tefFormula_subst] at htr
        have ht_eq := tefFormula_injective htr
        rw [ruleInstance_subst] at hinst
        rcases hinst with ⟨prem, rfl, hconcl⟩
        have hc0 : c = 0 := by simp only [List.length_cons, List.length_nil] at hc; omega
        subst hc0; rw [hseq_k1, List.getElem_cons_zero] at heq1
        have heq0 := lemma_subst_rel_equiv θ heq1
        rwa [nPow_subst, nPow_subst, ← ht_eq, sTerm_subst, ← Sequent.subst_ant, ← hconcl] at heq0
  · -- Item (3): =L' or FsT R₂
    intro hrules
    cases hdk : rootLikeIndex (D.seqOf (π.mem (p + k))) (t k) with
    | none => exact hitem1 hdk
    | some z =>
      rw [rootLikeIndex_eq_some_iff hrl_k] at hdk
      rcases hdk with ⟨m₀, m₁, heq0, rfl⟩
      apply rootLikeIndex_eq_some_of_equiv hrl_k1
      rcases hrules with ⟨x, y, u₁, u₂, heqLa⟩ | ⟨a, hindR⟩
      · have hre : r = .eqLa x y u₁ u₂ := NodeRule.rule.inj (hrule.symm.trans heqLa)
        subst hre; rw [traceStep_eqLa, hτt, hτt] at htr
        rcases htr with ⟨φ, hφ₀, hφ₁⟩
        rcases tefFormula_of_subst_eq hφ₀.symm with ⟨t₀, rfl, ht₀⟩
        rw [tefFormula_subst] at hφ₁
        have ht₁ := tefFormula_injective hφ₁
        rw [ruleInstance_eqLa] at hinst
        rcases hinst with ⟨prem, rfl, base, hcant, _, hpant, _⟩
        have hc0 : c = 0 := by simp only [List.length_cons, List.length_nil] at hc; omega
        subst hc0; rw [hseq_k1, List.getElem_cons_zero, hpant, ht₁]
        rw [hcant, ← ht₀] at heq0
        have heq1 := (lemma_eq_rel_equiv_iff base.ant x y u₁ u₂ (nPow m₀ t₀) (nPow m₁ sTerm)).mp
          (by simpa only [nPow_subst, sTerm_subst] using heq0)
        simpa only [nPow_subst, sTerm_subst] using heq1
      · have hri : r = .indR (n := 1) CounterexIndPred.fst ⟨1, by decide⟩ a :=
          NodeRule.rule.inj (hrule.symm.trans hindR)
        subst hri; rw [traceStep_indR, hτt, hτt] at htr
        have ht_eq := tefFormula_injective htr
        rcases indR_fstStep_ruleInstance_unpack hinst with ⟨_, prem, rfl, _, hpant, _⟩
        have hc0 : c = 0 := by simp only [List.length_cons, List.length_nil] at hc; omega
        subst hc0; rwa [hseq_k1, List.getElem_cons_zero, hpant, ht_eq]
  · -- Item (4a): Case TeF left assumption (c = 0)
    intro hleft
    cases hdk : rootLikeIndex (D.seqOf (π.mem (p + k))) (t k) with
    | none => exact hitem1 hdk
    | some z =>
      rcases hleft with ⟨_, args, fresh, htree', hstep0⟩
      have hr_eq : r = .caseRule (n := 1) CounterexIndPred.tef args fresh :=
        NodeRule.rule.inj (Prod.mk.inj (Option.some.inj (htree.symm.trans htree'))).2
      subst hr_eq
      have hc0 : c = 0 := append_singleton_inj (hnode_step.symm.trans hstep0)
      subst hc0
      rcases caseTeF_ruleInstance_unpack hinst with
        ⟨Γ', p₀, p₁, rfl, hcant, hp₀ant, _, _, _, _⟩
      rw [traceStep_caseRule] at htr
      have ht_eq : t (k + 1) = t k := by
        rcases htr with hprog | heq
        · exact (by have := (isProgressStep_caseTeF_right hprog).1; omega)
        · rw [hτt, hτt] at heq; exact tefFormula_injective heq
      rw [rootLikeIndex_eq_some_iff hrl_k] at hdk
      rcases hdk with ⟨m₀, m₁, heq0, rfl⟩
      apply rootLikeIndex_eq_some_of_equiv hrl_k1
      rw [hseq_k1, List.getElem_cons_zero, hp₀ant, ht_eq]
      rw [hcant, termEquiv_insert_tefFormula_iff] at heq0
      exact heq0.mono (Set.subset_insert _ _)
  · -- Item (4b): Case TeF right assumption (c = 1), not a progress point
    intro hright hnotprog
    cases hdk : rootLikeIndex (D.seqOf (π.mem (p + k))) (t k) with
    | none => exact hitem1 hdk
    | some z =>
      rcases hright with ⟨_, args, fresh, htree', hstep1⟩
      have hr_eq : r = .caseRule (n := 1) CounterexIndPred.tef args fresh :=
        NodeRule.rule.inj (Prod.mk.inj (Option.some.inj (htree.symm.trans htree'))).2
      subst hr_eq
      have hc1 : c = 1 := append_singleton_inj (hnode_step.symm.trans hstep1)
      subst hc1
      rcases caseTeF_ruleInstance_unpack hinst with
        ⟨Γ', p₀, p₁, rfl, hcant, _, _, _, hp₁ant, _⟩
      rw [traceStep_caseRule] at htr
      have ht_eq : t (k + 1) = t k := by
        rcases htr with hprog | heq
        · exact (hnotprog ((isProgressPoint_def π p τ k).mpr
            ⟨_, 1, hrule, hnode_step, hprog⟩)).elim
        · rw [hτt, hτt] at heq; exact tefFormula_injective heq
      rw [rootLikeIndex_eq_some_iff hrl_k] at hdk
      rcases hdk with ⟨m₀, m₁, heq0, rfl⟩
      apply rootLikeIndex_eq_some_of_equiv hrl_k1
      rw [hseq_k1, List.getElem_cons_succ, List.getElem_cons_zero, hp₁ant, ht_eq,
        termEquiv_insert_tefFormula_iff]
      rw [hcant, termEquiv_insert_tefFormula_iff] at heq0
      exact heq0.mono (Set.subset_insert _ _)
  · -- Item (4c): Case TeF right assumption (c = 1), progress point
    intro hright hprog
    refine ⟨?_, hitem1⟩
    intro z hdk
    rcases hright with ⟨_, args, fresh, htree', hstep1⟩
    have hr_eq : r = .caseRule (n := 1) CounterexIndPred.tef args fresh :=
      NodeRule.rule.inj (Prod.mk.inj (Option.some.inj (htree.symm.trans htree'))).2
    subst hr_eq
    have hc1 : c = 1 := append_singleton_inj (hnode_step.symm.trans hstep1)
    subst hc1
    rcases caseTeF_ruleInstance_unpack hinst with
      ⟨Γ', p₀, p₁, rfl, hcant, _, _, _, hp₁ant, _⟩
    rw [isProgressPoint_def] at hprog
    rcases hprog with ⟨r₂, c₂, hrule₂, hstep₂, hprogstep⟩
    have hr₂ : r₂ = .caseRule (n := 1) CounterexIndPred.tef args fresh :=
      NodeRule.rule.inj (hrule₂.symm.trans hrule)
    subst hr₂
    have hc₂ : c₂ = 1 := append_singleton_inj (hstep₂.symm.trans hnode_step)
    subst hc₂
    rcases isProgressStep_caseTeF_right hprogstep with ⟨_, hτ₀, hτ₁⟩
    rw [hτt k] at hτ₀; rw [hτt (k + 1)] at hτ₁
    have htk := tefFormula_injective hτ₀
    have htk1 := tefFormula_injective hτ₁
    rw [rootLikeIndex_eq_some_iff hrl_k] at hdk
    rcases hdk with ⟨m₀, m₁, heq0, hz⟩
    rw [htk, hcant, termEquiv_insert_tefFormula_iff] at heq0
    let x := fresh ⟨1, by decide⟩ ⟨0, by decide⟩
    have hstep_eq : TermEquiv p₁.ant (nPow m₀ (nTerm (.var x))) (nPow (m₁ + 1) sTerm) := by
      rw [hp₁ant, termEquiv_insert_tefFormula_iff]
      have hx_t : TermEquiv (insert (.eq (args 0) (.var x)) Γ') (.var x) (args 0) :=
        (TermEquiv.mem (Set.mem_insert _ _)).symm
      rw [nPow_succ_right, nPow_succ]
      exact ((hx_t.congNPow m₀).trans (heq0.mono (Set.subset_insert _ _))).congN
    have hidx1 := rootLikeIndex_eq_some_of_equiv hrl_k1
      (t := t (k + 1)) (n := m₀) (m := m₁ + 1)
      (by rw [hseq_k1, List.getElem_cons_succ, List.getElem_cons_zero, htk1]; exact hstep_eq)
    rw [hidx1]; congr 1; omega

/-! ### Key Switching-Point Lemma (`lemma:key_lemma`) -/

/-- Along any trace in the tree-unfolding of a `Cℬ^ω` pre-proof, the set of indices attained is
finite (because `P.D.dom` and each antecedent are finite). -/
theorem range_rootLikeIndex_finite_of_treeUnfolding
    (P : CBaseOmPreProof counterexSig counterexIndDefs)
    {π : InfPath P.treeUnfolding} {p : ℕ}
    {τ : ℕ → BaseFormula counterexSig ℕ} (hτ : IsInfTrace π p τ)
    {t : ℕ → counterexSig.toLanguage.Term ℕ} (hτt : ∀ k, τ k = tefFormula (t k)) :
    (Set.range fun k ↦ rootLikeIndex (P.treeUnfolding.seqOf (π.mem (p + k))) (t k)).Finite := by
  let extract (seq : Sequent (BaseFormula counterexSig ℕ)) :
      BaseFormula counterexSig ℕ → Option ℤ
    | .indPred (n := 1) CounterexIndPred.tef ts => rootLikeIndex seq (ts 0)
    | _ => none
  let cell (u : Node) : Set (Option ℤ) :=
    match P.D.tree u with
    | none => ∅
    | some (seq, _) => extract seq '' seq.ant
  have hcell_fin : ∀ u ∈ P.D.dom, (cell u).Finite := by
    intro u _; dsimp only [cell]
    cases h : P.D.tree u with
    | none => exact Set.finite_empty
    | some pair => exact pair.1.ant_finite.image (extract pair.1)
  refine (P.dom_finite.biUnion hcell_fin).subset ?_
  rintro d ⟨k, rfl⟩
  have hu_some := (P.unfoldNode_isSome_iff_mem_treeUnfolding_dom _).mpr (π.mem (p + k))
  rcases Option.isSome_iff_exists.mp hu_some with ⟨u, hu⟩
  refine Set.mem_iUnion₂.mpr ⟨u, P.D.innerNodes_subset_dom (P.unfoldNode_inner hu), ?_⟩
  have hDu : P.D.tree u = some (P.treeUnfolding.seqOf (π.mem (p + k)),
      P.treeUnfolding.ruleOf (π.mem (p + k))) := by
    rw [← Option.bind_some (f := P.D.tree), ← hu, ← P.treeUnfolding_tree,
      P.treeUnfolding.tree_eq_some_seqOf_ruleOf (π.mem (p + k))]
  dsimp only [cell]; rw [hDu]
  refine ⟨τ k, ((isInfTrace_def π p τ).mp hτ).1 k |>.1, ?_⟩
  rw [hτt k, tefFormula_def]; rfl

private theorem progressPoint_caseTeF_right
    {D : DerivationTree counterexSig counterexIndDefs}
    (hcf : D.IsCutFree) (hroot : D.rootSeq = rootSequent)
    {π : InfPath D} {p : ℕ} {τ : ℕ → BaseFormula counterexSig ℕ}
    {t : ℕ → counterexSig.toLanguage.Term ℕ} (hτt : ∀ k, τ k = tefFormula (t k))
    {k : ℕ} (hprog : IsProgressPoint π p τ k) :
    ∃ (seq : Sequent (BaseFormula counterexSig ℕ))
      (args : Fin 1 → counterexSig.toLanguage.Term ℕ)
      (fresh : ∀ idx : Fin (counterexIndDefs.prods (n := 1) CounterexIndPred.tef).length,
        Fin ((counterexIndDefs.prods (n := 1) CounterexIndPred.tef).get idx).numVars → ℕ),
      D.tree (π.nodes (p + k)) =
        some (seq, .rule (.caseRule (n := 1) CounterexIndPred.tef args fresh)) ∧
      π.nodes (p + (k + 1)) = π.nodes (p + k) ++ [1] ∧
      args 0 = t k := by
  rw [isProgressPoint_def] at hprog
  rcases hprog with ⟨r, c, hrule, hstep, hpstep⟩
  have htree : D.tree (π.nodes (p + k)) = some (D.seqOf (π.mem (p + k)), .rule r) := by
    rw [← hrule]; exact D.tree_eq_some_seqOf_ruleOf (π.mem (p + k))
  have hallow := (rem_cut_freeness D hcf hroot).2 _ _ r htree
  rw [isAllowedCutFreeRule_def] at hallow
  rcases hallow with rfl | ⟨θ, rfl⟩ | ⟨x, y, u₁, u₂, rfl⟩ | ⟨a, rfl⟩ | ⟨a, rfl⟩ |
    ⟨args, fresh, rfl⟩
  · exact (isProgressStep_weak c _ _ hpstep).elim
  · exact (isProgressStep_subst θ c _ _ hpstep).elim
  · exact (isProgressStep_eqLa x y u₁ u₂ c _ _ hpstep).elim
  · exact (isProgressStep_indR _ _ a c _ _ hpstep).elim
  · exact (isProgressStep_indR _ _ a c _ _ hpstep).elim
  · rcases isProgressStep_caseTeF_right hpstep with ⟨hc1, hτ₀, _⟩
    subst hc1
    rw [hτt k] at hτ₀
    exact ⟨D.seqOf (π.mem (p + k)), args, fresh, htree, hstep, (tefFormula_injective hτ₀).symm⟩

/-- Lemma `lemma:key_lemma`: along any infinite unfinished path `π` in the tree-unfolding of a
cut-free `Cℬ^ω` proof `P` of `TeF(s) ⊢ FsT(e)`, there exists `l : ℕ` such that `π.nodes l` is a
switching point and `π.nodes (l + 1)` is the right assumption of `(Case TeF)` at `π.nodes l`. -/
theorem lemma_key_lemma (P : CBaseOmProof counterexSig counterexIndDefs)
    (hcf : P.D.IsCutFree) (hroot : P.D.rootSeq = rootSequent)
    {π : InfPath P.treeUnfolding} (hunf : IsUnfinishedInfPath π) :
    ∃ l : ℕ,
      IsSwitchingPoint P.treeUnfolding (π.nodes l) ∧
      IsRightCaseTeFStep P.treeUnfolding (π.nodes l) (π.nodes (l + 1)) := by
  have hcfT : P.treeUnfolding.IsCutFree := P.treeUnfolding_isCutFree_iff.mpr hcf
  have hrootT : P.treeUnfolding.rootSeq = rootSequent := P.treeUnfolding_rootSeq.trans hroot
  rcases (satisfiesGTC_def P.treeUnfolding).mp P.gtc π with ⟨p, τ, hinfp⟩
  rcases (isInfProgressing_def π p τ).mp hinfp with ⟨hτ, hprog⟩
  rcases exists_trace_terms_of_isInfTrace hcfT hrootT hτ with ⟨t, hτt⟩
  let d : ℕ → Option ℤ := fun k ↦
    rootLikeIndex (P.treeUnfolding.seqOf (π.mem (p + k))) (t k)
  have hnone_mono : ∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ → d k₁ = none → d k₂ = none := by
    intro k₁ k₂ hle hk₁
    induction hle with
    | refl => exact hk₁
    | @step m _ ih =>
      exact (lemma_index hcfT hrootT hunf hτ hτt m).1 ih
  have hex_none : ∃ k' : ℕ, d k' = none := by
    by_contra hno
    have hno' : ∀ k, d k ≠ none := fun k hk ↦ hno ⟨k, hk⟩
    let f : ℕ → ℤ := fun k ↦ (d k).getD 0
    have hdf : ∀ k, d k = some (f k) := by
      intro k
      cases hdk : d k with
      | none => exact (hno' k hdk).elim
      | some z => simp only [f, hdk, Option.getD_some]
    have hstep_le : ∀ k, f k ≤ f (k + 1) := by
      intro k
      have hidx := lemma_index hcfT hrootT hunf hτ hτt k
      have hrl_k := lemma_invariant_inf hcfT hrootT hunf (p + k)
      rcases π.step (p + k) with ⟨c, hstep⟩
      have hstep' : π.nodes (p + (k + 1)) = π.nodes (p + k) ++ [c] := by
        simpa only [Nat.add_assoc] using hstep
      have hdom_c : π.nodes (p + k) ++ [c] ∈ P.treeUnfolding.dom := hstep' ▸ π.mem (p + (k + 1))
      rcases child_step_rule_valid (π.mem (p + k)) hdom_c with
        ⟨r, prems, hc, htree, _, hinst⟩
      have hrule : P.treeUnfolding.ruleOf (π.mem (p + k)) = .rule r :=
        P.treeUnfolding.ruleOf_eq_of_tree_eq htree
      have hallow := (rem_cut_freeness P.treeUnfolding hcfT hrootT).2 _ _ r htree
      rw [isAllowedCutFreeRule_def] at hallow
      rcases hallow with rfl | ⟨θ, rfl⟩ | ⟨x, y, u₁, u₂, rfl⟩ | ⟨a, rfl⟩ | ⟨a, rfl⟩ |
        ⟨args, fresh, rfl⟩
      · rcases hidx.2.1 (Or.inl hrule) with heq | hbot
        · have hf : f (k + 1) = f k :=
            Option.some.inj ((hdf (k + 1)).symm.trans (heq.trans (hdf k)))
          omega
        · exact (hno' (k + 1) hbot).elim
      · rcases hidx.2.1 (Or.inr ⟨θ, hrule⟩) with heq | hbot
        · have hf : f (k + 1) = f k :=
            Option.some.inj ((hdf (k + 1)).symm.trans (heq.trans (hdf k)))
          omega
        · exact (hno' (k + 1) hbot).elim
      · have heq := hidx.2.2.1 (Or.inl ⟨x, y, u₁, u₂, hrule⟩)
        have hf : f (k + 1) = f k := Option.some.inj ((hdf (k + 1)).symm.trans (heq.trans (hdf k)))
        omega
      · exact (not_indR_fstBase_of_isRootLike hrl_k hinst).elim
      · have heq := hidx.2.2.1 (Or.inr ⟨a, hrule⟩)
        have hf : f (k + 1) = f k := Option.some.inj ((hdf (k + 1)).symm.trans (heq.trans (hdf k)))
        omega
      · rcases caseTeF_ruleInstance_unpack hinst with ⟨_, p₀, p₁, rfl, _⟩
        have hc_cases : c = 0 ∨ c = 1 := by
          simp only [List.length_cons, List.length_nil] at hc; omega
        rcases hc_cases with rfl | rfl
        · have heq := hidx.2.2.2.1 ⟨_, args, fresh, htree, hstep'⟩
          have hf : f (k + 1) = f k :=
            Option.some.inj ((hdf (k + 1)).symm.trans (heq.trans (hdf k)))
          omega
        · by_cases hp : IsProgressPoint π p τ k
          · have heq := (hidx.2.2.2.2.2 ⟨_, args, fresh, htree, hstep'⟩ hp).1 (f k) (hdf k)
            have hf : f (k + 1) = f k + 1 := Option.some.inj ((hdf (k + 1)).symm.trans heq)
            omega
          · have heq := hidx.2.2.2.2.1 ⟨_, args, fresh, htree, hstep'⟩ hp
            have hf : f (k + 1) = f k :=
              Option.some.inj ((hdf (k + 1)).symm.trans (heq.trans (hdf k)))
            omega
    have hf_mono : ∀ {a b : ℕ}, a ≤ b → f a ≤ f b := by
      intro a b hle
      induction hle with
      | refl => exact le_refl _
      | @step m _ ih => exact le_trans ih (hstep_le m)
    have hprog_inc : ∀ k, IsProgressPoint π p τ k → f (k + 1) = f k + 1 := by
      intro k hpk
      rcases progressPoint_caseTeF_right hcfT hrootT hτt hpk with
        ⟨seq, args, fresh, htree, hstep1, _⟩
      have hidx := lemma_index hcfT hrootT hunf hτ hτt k
      have heq := (hidx.2.2.2.2.2 ⟨seq, args, fresh, htree, hstep1⟩ hpk).1 (f k) (hdf k)
      exact Option.some.inj ((hdf (k + 1)).symm.trans heq)
    have hfin_f : (Set.range f).Finite := by
      have hfin_d := range_rootLikeIndex_finite_of_treeUnfolding P.toCBaseOmPreProof hτ hτt
      refine (hfin_d.image (fun o ↦ o.getD 0)).subset ?_
      rintro z ⟨k, rfl⟩
      exact ⟨d k, ⟨k, rfl⟩, rfl⟩
    rcases hfin_f.bddAbove with ⟨M, hM⟩
    have hunb : ∀ n : ℕ, ∃ k : ℕ, f 0 + (n : ℤ) ≤ f k := by
      intro n
      induction n with
      | zero => exact ⟨0, by simp⟩
      | succ n ih =>
        rcases ih with ⟨k₀, hk₀⟩
        rcases hprog k₀ with ⟨k₁, hk₁_ge, hpk₁⟩
        refine ⟨k₁ + 1, ?_⟩
        have hle1 : f k₀ ≤ f k₁ := hf_mono hk₁_ge
        have hinc := hprog_inc k₁ hpk₁
        omega
    let n0 : ℕ := Int.toNat (M - f 0 + 1)
    rcases hunb n0 with ⟨k, hk⟩
    have hleM : f k ≤ M := hM ⟨k, rfl⟩
    omega
  rcases hex_none with ⟨k', hk'⟩
  rcases hprog k' with ⟨k, hk_ge, hpk⟩
  have hdk_none : d k = none := hnone_mono hk_ge hk'
  rcases progressPoint_caseTeF_right hcfT hrootT hτt hpk with
    ⟨seq, args, fresh, htree, hstep1, harg⟩
  have hrl_k := lemma_invariant_inf hcfT hrootT hunf (p + k)
  have hseq_eq : seq = P.treeUnfolding.seqOf (π.mem (p + k)) :=
    (P.treeUnfolding.seqOf_eq_of_tree_eq htree).symm
  refine ⟨p + k, ?_, ?_⟩
  · refine ⟨seq, args, fresh, htree, ?_⟩
    rw [hseq_eq, harg, hasIndex_none]
    exact (rootLikeIndex_eq_none_iff hrl_k).mp hdk_none
  · exact ⟨seq, args, fresh, htree, by simpa only [Nat.add_assoc] using hstep1⟩

/-! ### Rightmost Steps and Infinite Rightmost Paths (`lemma:rightmost`) -/

/-- A step `σ → σ'` is a rightmost step if `σ` applies `(Case TeF)` and `σ' = σ ++ [1]` (the right
assumption), or `σ` applies one of `(Weak)`, `(Subst)`, `(=L')`, `(FsT R₂)` and `σ' = σ ++ [0]`.
-/
def IsRightmostStep (D : DerivationTree counterexSig counterexIndDefs) (σ σ' : Node) : Prop :=
  IsRightCaseTeFStep D σ σ' ∨
  ∃ seq r,
    D.tree σ = some (seq, .rule r) ∧
    (r = .weak ∨
      (∃ θ, r = .subst θ) ∨
      (∃ x y t u, r = .eqLa x y t u) ∨
      (∃ a, r = .indR (n := 1) CounterexIndPred.fst ⟨1, by decide⟩ a)) ∧
    σ' = σ ++ [0]

theorem isRightmostStep_def (D : DerivationTree counterexSig counterexIndDefs) (σ σ' : Node) :
    IsRightmostStep D σ σ' ↔
      IsRightCaseTeFStep D σ σ' ∨
      ∃ seq r,
        D.tree σ = some (seq, .rule r) ∧
        (r = .weak ∨
          (∃ θ, r = .subst θ) ∨
          (∃ x y t u, r = .eqLa x y t u) ∨
          (∃ a, r = .indR (n := 1) CounterexIndPred.fst ⟨1, by decide⟩ a)) ∧
        σ' = σ ++ [0] := by
  rfl

private theorem not_isLeftCaseTeFStep_of_isRightmostStep
    {D : DerivationTree counterexSig counterexIndDefs} {σ σ' : Node}
    (hr : IsRightmostStep D σ σ') : ¬IsLeftCaseTeFStep D σ σ' := by
  rintro ⟨_, args₁, fresh₁, ht₁, hs₁⟩
  rcases hr with ⟨_, _, _, _, hs₂⟩ | ⟨_, r₂, ht₂, hr₂, _⟩
  · have h := append_singleton_inj (hs₁.symm.trans hs₂); omega
  · have hrule : RuleApp.caseRule (n := 1) CounterexIndPred.tef args₁ fresh₁ = r₂ :=
      NodeRule.rule.inj (Prod.mk.inj (Option.some.inj (ht₁.symm.trans ht₂))).2
    rcases hr₂ with rfl | ⟨_, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, rfl⟩ <;> simp at hrule

private theorem isRightmostStep_unique_child
    {D : DerivationTree counterexSig counterexIndDefs} {σ : Node} {c₁ c₂ : ℕ}
    (h₁ : IsRightmostStep D σ (σ ++ [c₁])) (h₂ : IsRightmostStep D σ (σ ++ [c₂])) :
    c₁ = c₂ := by
  rcases h₁ with ⟨_, _, _, ht₁, hs₁⟩ | ⟨_, r₁, ht₁, hr₁, hs₁⟩ <;>
  rcases h₂ with ⟨_, _, _, ht₂, hs₂⟩ | ⟨_, r₂, ht₂, hr₂, hs₂⟩
  · exact (append_singleton_inj hs₁).trans (append_singleton_inj hs₂).symm
  · have hrule := NodeRule.rule.inj (Prod.mk.inj (Option.some.inj (ht₁.symm.trans ht₂))).2
    rcases hr₂ with rfl | ⟨_, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, rfl⟩ <;> simp at hrule
  · have hrule := NodeRule.rule.inj (Prod.mk.inj (Option.some.inj (ht₂.symm.trans ht₁))).2
    rcases hr₁ with rfl | ⟨_, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, rfl⟩ <;> simp at hrule
  · exact (append_singleton_inj hs₁).trans (append_singleton_inj hs₂).symm

/-- At every root-like inner node `σ` of a cut-free derivation tree with root `TeF(s) ⊢ FsT(e)`,
there exists a unique child index `c` (`1` for `Case TeF`, `0` for `Weak`/`Subst`/`=L'`/`FsT R₂`)
giving a rightmost non-left-case step to a root-like child `σ ++ [c] ∈ D.dom`. -/
theorem rightmostStep_exists {D : DerivationTree counterexSig counterexIndDefs}
    (hcf : D.IsCutFree) (hroot : D.rootSeq = rootSequent)
    {σ : Node} (hinner : σ ∈ D.innerNodes)
    (hrl : IsRootLike (D.seqOf (D.innerNodes_subset_dom hinner))) :
    ∃! c : ℕ, ∃ (hdom : σ ++ [c] ∈ D.dom),
      IsRightmostStep D σ (σ ++ [c]) ∧
      ¬IsLeftCaseTeFStep D σ (σ ++ [c]) ∧
      IsRootLike (D.seqOf hdom) := by
  have hσ : σ ∈ D.dom := D.innerNodes_subset_dom hinner
  rw [D.mem_innerNodes] at hinner
  rcases hinner with ⟨seq, r, htree⟩
  have hseq : seq = D.seqOf hσ := (D.seqOf_eq_of_tree_eq htree).symm
  subst hseq
  rcases D.rule_valid σ (D.seqOf hσ) r htree with ⟨prems, hprems, _, hinst⟩
  have hallow := (rem_cut_freeness D hcf hroot).2 σ (D.seqOf hσ) r htree
  have finish : ∀ (c : ℕ) (hc : c < prems.length), IsRightmostStep D σ (σ ++ [c]) →
      ∃! c' : ℕ, ∃ (hdom : σ ++ [c'] ∈ D.dom),
        IsRightmostStep D σ (σ ++ [c']) ∧
        ¬IsLeftCaseTeFStep D σ (σ ++ [c']) ∧
        IsRootLike (D.seqOf hdom) := by
    intro c hc hrm
    rcases hprems ⟨c, hc⟩ with ⟨_, hct⟩
    have hdom : σ ++ [c] ∈ D.dom := by simp [DerivationTree.mem_dom, hct]
    have hnleft := not_isLeftCaseTeFStep_of_isRightmostStep hrm
    have hrl' := rootLike_step_of_unfinished hcf hroot hσ hdom rfl hrl (fun h ↦ (hnleft h).elim)
    exact ⟨c, ⟨hdom, hrm, hnleft, hrl'⟩, fun _ ⟨_, hrm', _, _⟩ ↦
      isRightmostStep_unique_child hrm' hrm⟩
  rw [isAllowedCutFreeRule_def] at hallow
  rcases hallow with rfl | ⟨θ, rfl⟩ | ⟨x, y, u₁, u₂, rfl⟩ | ⟨a, rfl⟩ | ⟨a, rfl⟩ |
    ⟨args, fresh, rfl⟩
  · rw [ruleInstance_weak] at hinst
    rcases hinst with ⟨prem, rfl, _, _⟩
    exact finish 0 (by simp) (Or.inr ⟨_, _, htree, Or.inl rfl, rfl⟩)
  · rw [ruleInstance_subst] at hinst
    rcases hinst with ⟨prem, rfl, _⟩
    exact finish 0 (by simp) (Or.inr ⟨_, _, htree, Or.inr (Or.inl ⟨θ, rfl⟩), rfl⟩)
  · rw [ruleInstance_eqLa] at hinst
    rcases hinst with ⟨prem, rfl, _⟩
    exact finish 0 (by simp) (Or.inr ⟨_, _, htree, Or.inr (Or.inr (Or.inl ⟨x, y, u₁, u₂, rfl⟩)),
      rfl⟩)
  · exact (not_indR_fstBase_of_isRootLike hrl hinst).elim
  · rcases indR_fstStep_ruleInstance_unpack hinst with ⟨_, prem, rfl, _, _, _⟩
    exact finish 0 (by simp) (Or.inr ⟨_, _, htree, Or.inr (Or.inr (Or.inr ⟨a, rfl⟩)), rfl⟩)
  · rcases caseTeF_ruleInstance_unpack hinst with ⟨_, p₀, p₁, rfl, _⟩
    exact finish 1 (by simp) (Or.inl ⟨_, args, fresh, htree, rfl⟩)

/-- An infinite path `π` is the rightmost path from `σ` if it starts at `σ` and takes a rightmost
step at every position. -/
def IsRightmostInfPath {D : DerivationTree counterexSig counterexIndDefs}
    (π : InfPath D) (σ : Node) : Prop :=
  π.nodes 0 = σ ∧ ∀ i : ℕ, IsRightmostStep D (π.nodes i) (π.nodes (i + 1))

theorem isRightmostInfPath_def {D : DerivationTree counterexSig counterexIndDefs}
    (π : InfPath D) (σ : Node) :
    IsRightmostInfPath π σ ↔
      π.nodes 0 = σ ∧ ∀ i : ℕ, IsRightmostStep D (π.nodes i) (π.nodes (i + 1)) := by
  rfl

/-- Every infinite rightmost path starting from a root-like node is unfinished. -/
theorem isUnfinishedInfPath_of_isRightmostInfPath
    {D : DerivationTree counterexSig counterexIndDefs} {π : InfPath D} {σ : Node}
    (hrm : IsRightmostInfPath π σ) (hrl : IsRootLike (D.seqOf (π.mem 0))) :
    IsUnfinishedInfPath π :=
  ⟨hrl, fun i hleft ↦ (not_isLeftCaseTeFStep_of_isRightmostStep (hrm.2 i) hleft).elim⟩

/-- Lemma `lemma:rightmost`: from any root-like node `σ ∈ dom(T(P))` of a cut-free `Cℬ^ω`
pre-proof `P` with root `TeF(s) ⊢ FsT(e)`, there exists an infinite rightmost path starting at
`σ`, and this path is unfinished. -/
theorem lemma_rightmost (P : CBaseOmPreProof counterexSig counterexIndDefs)
    (hcf : P.D.IsCutFree) (hroot : P.D.rootSeq = rootSequent)
    {σ : Node} (hσ : σ ∈ P.treeUnfolding.dom)
    (hrl : IsRootLike (P.treeUnfolding.seqOf hσ)) :
    ∃ π : InfPath P.treeUnfolding, IsRightmostInfPath π σ ∧ IsUnfinishedInfPath π := by
  have hcfT : P.treeUnfolding.IsCutFree := P.treeUnfolding_isCutFree_iff.mpr hcf
  have hrootT : P.treeUnfolding.rootSeq = rootSequent := P.treeUnfolding_rootSeq.trans hroot
  have hnoBuds : P.treeUnfolding.buds = ∅ :=
    (P.treeUnfolding.isBaseOmPreProof_def).mp P.treeUnfolding_isBaseOmPreProof
  let State := { τ : Node // ∃ h : τ ∈ P.treeUnfolding.dom, IsRootLike (P.treeUnfolding.seqOf h) }
  have hnext : ∀ st : State, ∃ c : ℕ, ∃ hdom : st.1 ++ [c] ∈ P.treeUnfolding.dom,
      IsRightmostStep P.treeUnfolding st.1 (st.1 ++ [c]) ∧
      IsRootLike (P.treeUnfolding.seqOf hdom) := by
    rintro ⟨τ, hτ, hτrl⟩
    have hinner : τ ∈ P.treeUnfolding.innerNodes := by
      rw [P.treeUnfolding.innerNodes_eq_dom_diff_buds, hnoBuds]
      exact ⟨hτ, Set.notMem_empty τ⟩
    rcases (rightmostStep_exists hcfT hrootT hinner hτrl).exists with
      ⟨c, hdom, hrm, _, hrl'⟩
    exact ⟨c, hdom, hrm, hrl'⟩
  let nextState (st : State) : State :=
    let c := Classical.choose (hnext st)
    let hspec := Classical.choose_spec (hnext st)
    ⟨st.1 ++ [c], Classical.choose hspec, (Classical.choose_spec hspec).2⟩
  let seqState : ℕ → State := Nat.rec ⟨σ, hσ, hrl⟩ fun _ st ↦ nextState st
  let π : InfPath P.treeUnfolding :=
    { nodes := fun i ↦ (seqState i).1
      mem := fun i ↦ (seqState i).2.1
      step := fun i ↦ ⟨Classical.choose (hnext (seqState i)), rfl⟩ }
  have hrm : IsRightmostInfPath π σ :=
    ⟨rfl, fun i ↦ (Classical.choose_spec (Classical.choose_spec (hnext (seqState i)))).1⟩
  exact ⟨π, hrm, isUnfinishedInfPath_of_isRightmostInfPath hrm hrl⟩

end Papers.arxiv_2203_05791
