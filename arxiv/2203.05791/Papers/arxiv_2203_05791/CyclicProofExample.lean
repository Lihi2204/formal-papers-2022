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

public import Papers.arxiv_2203_05791.ProofSystem

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Concrete Cyclic Proof of `TeF(s) ⊢ FsT(e)`

This file formalizes the cyclic `Cℬ^ω` proof of the sequent `TeF(s) ⊢ FsT(e)` using cuts on the
unary inductive predicates `TeF` and `FsT`, establishing the first half of the main counterexample
theorem (provability in `Cℬ^ω`).

## Main declarations

- `Papers.«arxiv-2203.05791».counterexProof`: the explicit `Cℬ^ω` proof of `TeF(s) ⊢ FsT(e)`.
- `Papers.«arxiv-2203.05791».counterexProof_rootSeq`: the conclusion of `counterexProof` is
  `rootSequent`.
- `Papers.«arxiv-2203.05791».provable_tef_s_fst_e`: `TeF(s) ⊢ FsT(e)` is provable in `Cℬ^ω`.

## Source correspondence

- `unary_counter_example.tex` (`thm:main` item 1, Figure 2
  `fig:counter-ex`), `arXiv:2203.05791v2`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2203_05791

open FirstOrder

/-! ### Abbreviations and Helper Lemmas for Rule Instances -/

private abbrev v0 : counterexSig.toLanguage.Term ℕ := .var 0
private abbrev v1 : counterexSig.toLanguage.Term ℕ := .var 1
private abbrev v2 : counterexSig.toLanguage.Term ℕ := .var 2
private abbrev v3 : counterexSig.toLanguage.Term ℕ := .var 3

private def listToSet {α : Type*} : List α → Set α
  | [] => ∅
  | a :: l => insert a (listToSet l)

private theorem listToSet_finite {α : Type*} (l : List α) : (listToSet l).Finite := by
  induction l with
  | nil => exact Set.finite_empty
  | cons a l ih => exact ih.insert a

private def mkSeq (ant suc : List (BaseFormula counterexSig ℕ)) :
    Sequent (BaseFormula counterexSig ℕ) where
  ant := listToSet ant
  suc := listToSet suc
  ant_finite := listToSet_finite ant
  suc_finite := listToSet_finite suc

private def freshTeF (v : ℕ) :
    ∀ idx : Fin (counterexIndDefs.prods (n := 1) CounterexIndPred.tef).length,
      Fin (((counterexIndDefs.prods (n := 1) CounterexIndPred.tef).get idx).numVars) → ℕ
  | ⟨0, _⟩ => Fin.elim0
  | ⟨1, _⟩ => ![v]

private def stepSubst : ℕ → counterexSig.toLanguage.Term ℕ :=
  fun z ↦ if z = 0 then nTerm v0 else .var z

private theorem prodTeFBase_caseEqualities (t : counterexSig.toLanguage.Term ℕ) :
    prodTeFBase.caseEqualities ![t] Fin.elim0 = [BaseFormula.eq t eTerm] := by
  refine (ProductionFor.caseEqualities_def prodTeFBase ![t] Fin.elim0).trans ?_
  change List.ofFn (fun j : Fin 1 ↦
    BaseFormula.eq (![t] j) ((![eTerm] j).subst (Language.Term.var ∘ Fin.elim0))) = _
  simp [List.ofFn_succ]

private theorem prodTeFStep_caseEqualities (t : counterexSig.toLanguage.Term ℕ) (v : ℕ) :
    prodTeFStep.caseEqualities ![t] ![v] = [BaseFormula.eq t (.var v)] := by
  refine (ProductionFor.caseEqualities_def prodTeFStep ![t] ![v]).trans ?_
  change List.ofFn (fun j : Fin 1 ↦
    BaseFormula.eq (![t] j) ((![Language.Term.var 0] j).subst (Language.Term.var ∘ ![v]))) = _
  simp [List.ofFn_succ]

private theorem prodTeFBase_instOrdAssumptions
    (u : Fin prodTeFBase.numVars → counterexSig.toLanguage.Term ℕ) :
    prodTeFBase.instOrdAssumptions u = [] := by
  rw [ProductionFor.instOrdAssumptions_def]
  rfl

private theorem prodTeFBase_caseDescendants :
    prodTeFBase.caseDescendants Fin.elim0 = [] := by
  refine (ProductionFor.caseDescendants_eq prodTeFBase Fin.elim0).trans ?_
  refine (ProductionFor.instIndAssumptions_def prodTeFBase _).trans ?_
  rfl

private theorem prodTeFStep_instOrdAssumptions
    (u : Fin prodTeFStep.numVars → counterexSig.toLanguage.Term ℕ) :
    prodTeFStep.instOrdAssumptions u = [] := by
  rw [ProductionFor.instOrdAssumptions_def]
  rfl

private theorem prodTeFStep_caseDescendants (v : ℕ) :
    prodTeFStep.caseDescendants ![v] = [tefFormula (nTerm (.var v))] := by
  refine (ProductionFor.caseDescendants_eq prodTeFStep ![v]).trans ?_
  refine (ProductionFor.instIndAssumptions_def prodTeFStep _).trans ?_
  change [BaseFormula.indPred (n := 1) CounterexIndPred.tef
    (fun j ↦ (![nTerm (.var 0)] j).subst (Language.Term.var ∘ ![v]))] = _
  simp only [List.cons.injEq, and_true]
  rw [tefFormula_def]
  congr 1
  funext j
  fin_cases j
  simp

private theorem indHead_fstBase :
    BaseFormula.indPred (n := 1) CounterexIndPred.fst (prodFsTBase.instHeadArgs Fin.elim0) =
      fstFormula sTerm := by
  rw [fstFormula_def]
  congr 1
  funext j
  fin_cases j
  refine (ProductionFor.instHeadArgs_apply prodFsTBase Fin.elim0 0).trans ?_
  change sTerm.subst Fin.elim0 = sTerm
  simp

private theorem indHead_fstStep (t : counterexSig.toLanguage.Term ℕ) :
    BaseFormula.indPred (n := 1) CounterexIndPred.fst (prodFsTStep.instHeadArgs ![t]) =
      fstFormula (nTerm t) := by
  rw [fstFormula_def]
  congr 1
  funext j
  fin_cases j
  refine (ProductionFor.instHeadArgs_apply prodFsTStep ![t] 0).trans ?_
  change (nTerm (.var 0)).subst ![t] = nTerm t
  simp

private theorem indAssump_fstBase :
    prodFsTBase.instAssumptions Fin.elim0 = [] := by
  refine (ProductionFor.instAssumptions_eq prodFsTBase Fin.elim0).trans ?_
  refine (congrArg₂ (· ++ ·) (ProductionFor.instOrdAssumptions_def prodFsTBase Fin.elim0)
    (ProductionFor.instIndAssumptions_def prodFsTBase Fin.elim0)).trans ?_
  rfl

private theorem indAssump_fstStep (t : counterexSig.toLanguage.Term ℕ) :
    prodFsTStep.instAssumptions ![t] = [fstFormula t] := by
  refine (ProductionFor.instAssumptions_eq prodFsTStep ![t]).trans ?_
  refine (congrArg₂ (· ++ ·) (ProductionFor.instOrdAssumptions_def prodFsTStep ![t])
    (ProductionFor.instIndAssumptions_def prodFsTStep ![t])).trans ?_
  change ([] ++ [BaseFormula.indPred (n := 1) CounterexIndPred.fst
    (fun j ↦ (![Language.Term.var 0] j).subst ![t])]) = _
  simp only [List.nil_append, List.cons.injEq, and_true]
  rw [fstFormula_def]
  congr 1
  funext j
  fin_cases j
  rfl

private theorem rule_indR_fstBase (ant : Set (BaseFormula counterexSig ℕ))
    (hfin : ant.Finite) :
    RuleInstance counterexSig counterexIndDefs
      (.indR (n := 1) CounterexIndPred.fst ⟨0, by decide⟩ Fin.elim0)
      [] ⟨ant, insert (fstFormula sTerm) ∅, hfin, Set.finite_empty.insert _⟩ := by
  refine ruleInstance_indR.mpr ⟨∅, ?_, ?_, fun i ↦ Fin.elim0 i⟩
  · exact congrArg (fun φ ↦ insert φ ∅) indHead_fstBase.symm
  · exact (congrArg List.length indAssump_fstBase).symm

private theorem rule_indR_fstStep (ant Δ' : Set (BaseFormula counterexSig ℕ))
    (hfin : ant.Finite) (hΔ : Δ'.Finite) (t : counterexSig.toLanguage.Term ℕ) :
    RuleInstance counterexSig counterexIndDefs
      (.indR (n := 1) CounterexIndPred.fst ⟨1, by decide⟩ ![t])
      [⟨ant, insert (fstFormula t) Δ', hfin, hΔ.insert _⟩]
      ⟨ant, insert (fstFormula (nTerm t)) Δ', hfin, hΔ.insert _⟩ := by
  refine ruleInstance_indR.mpr ⟨Δ', ?_, ?_, ?_⟩
  · exact congrArg (fun φ ↦ insert φ Δ') (indHead_fstStep t).symm
  · exact (congrArg List.length (indAssump_fstStep t)).symm
  · intro i
    fin_cases i
    refine ⟨rfl, ?_⟩
    have h0 : ∀ (l : List (BaseFormula counterexSig ℕ)) (hl : 0 < l.length),
        l = [fstFormula t] → insert (fstFormula t) Δ' = insert l[0] Δ' := by
      rintro _ _ rfl
      rfl
    exact h0 _ _ (indAssump_fstStep t)

/-! ### Explicit 20-Node Derivation Tree for Figure 2 -/

private def seqRoot : Sequent (BaseFormula counterexSig ℕ) :=
  mkSeq [tefFormula sTerm] [fstFormula eTerm]

private def seq0 : Sequent (BaseFormula counterexSig ℕ) :=
  mkSeq [.eq sTerm eTerm] [fstFormula eTerm]

private def seq00 : Sequent (BaseFormula counterexSig ℕ) :=
  mkSeq [.eq sTerm eTerm] [fstFormula sTerm]

private def seq1 : Sequent (BaseFormula counterexSig ℕ) :=
  mkSeq [.eq sTerm v0, tefFormula (nTerm v0)] [fstFormula eTerm]

private def seq10 : Sequent (BaseFormula counterexSig ℕ) :=
  mkSeq [.eq sTerm v0, tefFormula (nTerm v0)] [fstFormula (nTerm v0), fstFormula eTerm]

private def seq100 : Sequent (BaseFormula counterexSig ℕ) :=
  mkSeq [.eq sTerm v0] [fstFormula (nTerm v0)]

private def seq1000 : Sequent (BaseFormula counterexSig ℕ) :=
  mkSeq [.eq sTerm v0] [fstFormula (nTerm sTerm)]

private def seq10000 : Sequent (BaseFormula counterexSig ℕ) :=
  mkSeq [.eq sTerm v0] [fstFormula sTerm]

private def seq11 : Sequent (BaseFormula counterexSig ℕ) :=
  mkSeq [fstFormula (nTerm v0), .eq sTerm v0, tefFormula (nTerm v0)] [fstFormula eTerm]

private def seqComp : Sequent (BaseFormula counterexSig ℕ) :=
  mkSeq [tefFormula (nTerm v0), fstFormula (nTerm v0)] [fstFormula eTerm]

private def seq1100 : Sequent (BaseFormula counterexSig ℕ) :=
  mkSeq [.eq (nTerm v0) eTerm, fstFormula (nTerm v0)] [fstFormula eTerm]

private def seq11000 : Sequent (BaseFormula counterexSig ℕ) :=
  mkSeq [.eq (nTerm v0) eTerm, fstFormula eTerm] [fstFormula eTerm]

private def seq1101 : Sequent (BaseFormula counterexSig ℕ) :=
  mkSeq [.eq (nTerm v0) v1, tefFormula (nTerm v1), fstFormula (nTerm v0)] [fstFormula eTerm]

private def seq11010 : Sequent (BaseFormula counterexSig ℕ) :=
  mkSeq [.eq (nTerm v0) v1, tefFormula (nTerm (nTerm v0)), fstFormula (nTerm v0)]
    [fstFormula eTerm]

private def seq110100 : Sequent (BaseFormula counterexSig ℕ) :=
  mkSeq [tefFormula (nTerm (nTerm v0)), fstFormula (nTerm v0)] [fstFormula eTerm]

private def seq1101000 : Sequent (BaseFormula counterexSig ℕ) :=
  mkSeq [tefFormula (nTerm (nTerm v0)), fstFormula (nTerm v0)]
    [fstFormula (nTerm (nTerm v0)), fstFormula eTerm]

private def seq11010000 : Sequent (BaseFormula counterexSig ℕ) :=
  mkSeq [tefFormula (nTerm (nTerm v0)), fstFormula (nTerm v0)]
    [fstFormula (nTerm v0), fstFormula eTerm]

private def seq1101001 : Sequent (BaseFormula counterexSig ℕ) :=
  mkSeq [fstFormula (nTerm (nTerm v0)), tefFormula (nTerm (nTerm v0)), fstFormula (nTerm v0)]
    [fstFormula eTerm]

private def seq11010010 : Sequent (BaseFormula counterexSig ℕ) :=
  mkSeq [tefFormula (nTerm (nTerm v0)), fstFormula (nTerm (nTerm v0))] [fstFormula eTerm]

private def compNode : Node := [1, 1, 0]
private def budNode : Node := [1, 1, 0, 1, 0, 0, 1, 0, 0]

private def allNodes : List Node :=
  [ [], [0], [0, 0], [1], [1, 0], [1, 0, 0], [1, 0, 0, 0], [1, 0, 0, 0, 0],
    [1, 1], [1, 1, 0], [1, 1, 0, 0], [1, 1, 0, 0, 0], [1, 1, 0, 1], [1, 1, 0, 1, 0],
    [1, 1, 0, 1, 0, 0], [1, 1, 0, 1, 0, 0, 0], [1, 1, 0, 1, 0, 0, 0, 0],
    [1, 1, 0, 1, 0, 0, 1], [1, 1, 0, 1, 0, 0, 1, 0], [1, 1, 0, 1, 0, 0, 1, 0, 0] ]

private def counterexTree :
    Node → Option (Sequent (BaseFormula counterexSig ℕ) ×
      NodeRule counterexSig counterexIndDefs)
  | [] => some (seqRoot, .rule (.caseRule (n := 1) CounterexIndPred.tef ![sTerm] (freshTeF 0)))
  | [0] => some (seq0, .rule (.eqLa 2 3 sTerm eTerm))
  | [0, 0] => some (seq00, .rule (.indR (n := 1) CounterexIndPred.fst ⟨0, by decide⟩ Fin.elim0))
  | [1] => some (seq1, .rule (.cut (fstFormula (nTerm v0))))
  | [1, 0] => some (seq10, .rule .weak)
  | [1, 0, 0] => some (seq100, .rule (.eqLa 2 3 sTerm v0))
  | [1, 0, 0, 0] =>
      some (seq1000, .rule (.indR (n := 1) CounterexIndPred.fst ⟨1, by decide⟩ ![sTerm]))
  | [1, 0, 0, 0, 0] =>
      some (seq10000, .rule (.indR (n := 1) CounterexIndPred.fst ⟨0, by decide⟩ Fin.elim0))
  | [1, 1] => some (seq11, .rule .weak)
  | [1, 1, 0] =>
      some (seqComp, .rule (.caseRule (n := 1) CounterexIndPred.tef ![nTerm v0] (freshTeF 1)))
  | [1, 1, 0, 0] => some (seq1100, .rule (.eqLa 2 3 (nTerm v0) eTerm))
  | [1, 1, 0, 0, 0] => some (seq11000, .rule .axiomRule)
  | [1, 1, 0, 1] => some (seq1101, .rule (.eqLa 2 3 (nTerm v0) v1))
  | [1, 1, 0, 1, 0] => some (seq11010, .rule .weak)
  | [1, 1, 0, 1, 0, 0] => some (seq110100, .rule (.cut (fstFormula (nTerm (nTerm v0)))))
  | [1, 1, 0, 1, 0, 0, 0] =>
      some (seq1101000, .rule (.indR (n := 1) CounterexIndPred.fst ⟨1, by decide⟩ ![nTerm v0]))
  | [1, 1, 0, 1, 0, 0, 0, 0] => some (seq11010000, .rule .axiomRule)
  | [1, 1, 0, 1, 0, 0, 1] => some (seq1101001, .rule .weak)
  | [1, 1, 0, 1, 0, 0, 1, 0] => some (seq11010010, .rule (.subst stepSubst))
  | [1, 1, 0, 1, 0, 0, 1, 0, 0] => some (seqComp, .bud)
  | _ => none

private theorem isSome_counterexTree_iff (σ : Node) :
    (counterexTree σ).isSome ↔ σ ∈ allNodes := by
  constructor
  · intro h
    by_contra hnot
    have hnone : counterexTree σ = none := by
      unfold counterexTree
      split <;> simp_all [allNodes]
    simp [hnone] at h
  · intro h
    simp only [allNodes, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem allNodes_take_mem :
    ∀ l ∈ allNodes, ∀ k : Fin (l.length + 1), l.take k.1 ∈ allNodes := by
  decide

private theorem allNodes_child_closed :
    ∀ l ∈ allNodes, (match l.reverse with
      | [] => true
      | n :: r =>
          (List.range (n + 1)).all fun m ↦ decide (r.reverse ++ [m] ∈ allNodes)) = true := by
  decide

private theorem allNodes_entries_le_one : ∀ l ∈ allNodes, ∀ x ∈ l, x ≤ 1 := by
  decide

private theorem counterexTree_rule_valid :
    ∀ σ seq r, counterexTree σ = some (seq, .rule r) →
      ∃ prems : List (Sequent (BaseFormula counterexSig ℕ)),
        (∀ i : Fin prems.length, ∃ lbl, counterexTree (σ ++ [i.1]) = some (prems[i], lbl)) ∧
        counterexTree (σ ++ [prems.length]) = none ∧
        RuleInstance counterexSig counterexIndDefs r prems seq := by
  intro σ seq r htree
  have hmem : σ ∈ allNodes := (isSome_counterexTree_iff σ).mp (by simp [htree])
  simp only [allNodes, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- `[]`: Case TeF on `TeF(s) ⊢ FsT(e)`
    simp only [counterexTree, Option.some.injEq, Prod.mk.injEq, NodeRule.rule.injEq] at htree
    rcases htree with ⟨rfl, rfl⟩
    refine ⟨[seq0, seq1], ?_, rfl, ?_⟩
    · intro i; fin_cases i <;> exact ⟨_, rfl⟩
    · rw [ruleInstance_caseRule]
      refine ⟨∅, ?_, rfl, ?_⟩
      · simp [seqRoot, mkSeq, listToSet, tefFormula_def]
      · intro idx
        fin_cases idx
        · refine ⟨fun a ↦ Fin.elim0 a, fun k ↦ Fin.elim0 k, ?_, rfl⟩
          ext φ
          simp only [List.getElem_cons_zero, seq0, mkSeq, listToSet, Set.mem_insert_iff,
            Set.mem_empty_iff_false, or_false, Set.mem_union, Set.mem_ofPred_eq, false_or,
            freshTeF]
          change _ ↔ ((φ ∈ prodTeFBase.caseEqualities ![sTerm] Fin.elim0 ∨
            φ ∈ prodTeFBase.instOrdAssumptions (Language.Term.var ∘ Fin.elim0)) ∨
            φ ∈ prodTeFBase.caseDescendants Fin.elim0)
          rw [prodTeFBase_caseEqualities, prodTeFBase_instOrdAssumptions,
            prodTeFBase_caseDescendants]
          simp
        · refine ⟨fun (a b : Fin 1) _ ↦ Subsingleton.elim a b, ?_, ?_, rfl⟩
          · intro k
            fin_cases k
            simp [seqRoot, mkSeq, listToSet, Sequent.mem_freeVars, freshTeF]
          · ext φ
            simp only [List.getElem_cons_succ, List.getElem_cons_zero, seq1, mkSeq, listToSet,
              Set.mem_insert_iff, Set.mem_empty_iff_false, or_false, Set.mem_union,
              Set.mem_ofPred_eq, false_or]
            change _ ↔ ((φ ∈ prodTeFStep.caseEqualities ![sTerm] ![0] ∨
              φ ∈ prodTeFStep.instOrdAssumptions (Language.Term.var ∘ ![0])) ∨
              φ ∈ prodTeFStep.caseDescendants ![0])
            rw [prodTeFStep_caseEqualities, prodTeFStep_instOrdAssumptions,
              prodTeFStep_caseDescendants]
            simp
  · -- `[0]`: `eqLa 2 3 s e`
    simp only [counterexTree, Option.some.injEq, Prod.mk.injEq, NodeRule.rule.injEq] at htree
    rcases htree with ⟨rfl, rfl⟩
    refine ⟨[seq00], fun i ↦ by fin_cases i; exact ⟨_, rfl⟩, rfl, ?_⟩
    rw [ruleInstance_eqLa]
    refine ⟨seq00, rfl, mkSeq [] [fstFormula v3], ?_, ?_, ?_, ?_⟩ <;>
      · ext φ; simp [seq0, seq00, mkSeq, listToSet]
  · -- `[0, 0]`: `indR FsT 0`
    simp only [counterexTree, Option.some.injEq, Prod.mk.injEq, NodeRule.rule.injEq] at htree
    rcases htree with ⟨rfl, rfl⟩
    refine ⟨[], fun i ↦ Fin.elim0 i, rfl, ?_⟩
    exact rule_indR_fstBase _ (listToSet_finite _)
  · -- `[1]`: `cut (FsT (n v0))`
    simp only [counterexTree, Option.some.injEq, Prod.mk.injEq, NodeRule.rule.injEq] at htree
    rcases htree with ⟨rfl, rfl⟩
    refine ⟨[seq10, seq11], fun i ↦ by fin_cases i <;> exact ⟨_, rfl⟩, rfl, ?_⟩
    rw [ruleInstance_cut]
    exact ⟨seq10, seq11, rfl, rfl, rfl, rfl, rfl⟩
  · -- `[1, 0]`: `weak`
    simp only [counterexTree, Option.some.injEq, Prod.mk.injEq, NodeRule.rule.injEq] at htree
    rcases htree with ⟨rfl, rfl⟩
    refine ⟨[seq100], fun i ↦ by fin_cases i; exact ⟨_, rfl⟩, rfl, ?_⟩
    rw [ruleInstance_weak]
    refine ⟨seq100, rfl, ?_, ?_⟩ <;>
      · intro φ hφ; simp_all [seq10, seq100, mkSeq, listToSet]
  · -- `[1, 0, 0]`: `eqLa 2 3 s v0`
    simp only [counterexTree, Option.some.injEq, Prod.mk.injEq, NodeRule.rule.injEq] at htree
    rcases htree with ⟨rfl, rfl⟩
    refine ⟨[seq1000], fun i ↦ by fin_cases i; exact ⟨_, rfl⟩, rfl, ?_⟩
    rw [ruleInstance_eqLa]
    refine ⟨seq1000, rfl, mkSeq [] [fstFormula (nTerm v3)], ?_, ?_, ?_, ?_⟩ <;>
      · ext φ; simp [seq100, seq1000, mkSeq, listToSet]
  · -- `[1, 0, 0, 0]`: `indR FsT 1 ![s]`
    simp only [counterexTree, Option.some.injEq, Prod.mk.injEq, NodeRule.rule.injEq] at htree
    rcases htree with ⟨rfl, rfl⟩
    refine ⟨[seq10000], fun i ↦ by fin_cases i; exact ⟨_, rfl⟩, rfl, ?_⟩
    exact rule_indR_fstStep _ ∅ (listToSet_finite _) Set.finite_empty sTerm
  · -- `[1, 0, 0, 0, 0]`: `indR FsT 0`
    simp only [counterexTree, Option.some.injEq, Prod.mk.injEq, NodeRule.rule.injEq] at htree
    rcases htree with ⟨rfl, rfl⟩
    refine ⟨[], fun i ↦ Fin.elim0 i, rfl, ?_⟩
    exact rule_indR_fstBase _ (listToSet_finite _)
  · -- `[1, 1]`: `weak`
    simp only [counterexTree, Option.some.injEq, Prod.mk.injEq, NodeRule.rule.injEq] at htree
    rcases htree with ⟨rfl, rfl⟩
    refine ⟨[seqComp], fun i ↦ by fin_cases i; exact ⟨_, rfl⟩, rfl, ?_⟩
    rw [ruleInstance_weak]
    refine ⟨seqComp, rfl, ?_, Set.Subset.rfl⟩
    intro φ hφ
    simp only [seqComp, seq11, mkSeq, listToSet, Set.mem_insert_iff, Set.mem_empty_iff_false,
      or_false] at hφ ⊢
    tauto
  · -- `[1, 1, 0]`: Case TeF on `TeF(n v0), FsT(n v0) ⊢ FsT(e)`
    simp only [counterexTree, Option.some.injEq, Prod.mk.injEq, NodeRule.rule.injEq] at htree
    rcases htree with ⟨rfl, rfl⟩
    refine ⟨[seq1100, seq1101], fun i ↦ by fin_cases i <;> exact ⟨_, rfl⟩, rfl, ?_⟩
    rw [ruleInstance_caseRule]
    refine ⟨{fstFormula (nTerm v0)}, ?_, rfl, ?_⟩
    · simp [seqComp, mkSeq, listToSet, tefFormula_def]
    · intro idx
      fin_cases idx
      · refine ⟨fun a ↦ Fin.elim0 a, fun k ↦ Fin.elim0 k, ?_, rfl⟩
        ext φ
        simp only [List.getElem_cons_zero, seq1100, mkSeq, listToSet, Set.mem_insert_iff,
          Set.mem_empty_iff_false, or_false, Set.mem_union, Set.mem_singleton_iff,
          Set.mem_ofPred_eq]
        change _ ↔ (((φ = fstFormula (nTerm v0) ∨
          φ ∈ prodTeFBase.caseEqualities ![nTerm v0] Fin.elim0) ∨
          φ ∈ prodTeFBase.instOrdAssumptions (Language.Term.var ∘ Fin.elim0)) ∨
          φ ∈ prodTeFBase.caseDescendants Fin.elim0)
        rw [prodTeFBase_caseEqualities, prodTeFBase_instOrdAssumptions,
          prodTeFBase_caseDescendants]
        simp only [List.mem_singleton, List.not_mem_nil, or_false]
        tauto
      · refine ⟨fun (a b : Fin 1) _ ↦ Subsingleton.elim a b, ?_, ?_, rfl⟩
        · intro k
          fin_cases k
          change 1 ∉ seqComp.freeVars
          simp [seqComp, mkSeq, listToSet, Sequent.mem_freeVars]
        · ext φ
          simp only [List.getElem_cons_succ, List.getElem_cons_zero, seq1101, mkSeq, listToSet,
            Set.mem_insert_iff, Set.mem_empty_iff_false, or_false, Set.mem_union,
            Set.mem_singleton_iff, Set.mem_ofPred_eq]
          change _ ↔ (((φ = fstFormula (nTerm v0) ∨
            φ ∈ prodTeFStep.caseEqualities ![nTerm v0] ![1]) ∨
            φ ∈ prodTeFStep.instOrdAssumptions (Language.Term.var ∘ ![1])) ∨
            φ ∈ prodTeFStep.caseDescendants ![1])
          rw [prodTeFStep_caseEqualities, prodTeFStep_instOrdAssumptions,
            prodTeFStep_caseDescendants]
          simp only [List.mem_singleton, List.not_mem_nil, or_false]
          tauto
  · -- `[1, 1, 0, 0]`: `eqLa 2 3 (n v0) e`
    simp only [counterexTree, Option.some.injEq, Prod.mk.injEq, NodeRule.rule.injEq] at htree
    rcases htree with ⟨rfl, rfl⟩
    refine ⟨[seq11000], fun i ↦ by fin_cases i; exact ⟨_, rfl⟩, rfl, ?_⟩
    rw [ruleInstance_eqLa]
    refine ⟨seq11000, rfl, mkSeq [fstFormula v2] [fstFormula eTerm], ?_, ?_, ?_, ?_⟩ <;>
      · ext φ; simp [seq1100, seq11000, mkSeq, listToSet]
  · -- `[1, 1, 0, 0, 0]`: `axiomRule`
    simp only [counterexTree, Option.some.injEq, Prod.mk.injEq, NodeRule.rule.injEq] at htree
    rcases htree with ⟨rfl, rfl⟩
    refine ⟨[], fun i ↦ Fin.elim0 i, rfl, ?_⟩
    rw [ruleInstance_axiom]
    exact ⟨rfl, ⟨fstFormula eTerm, by simp [seq11000, mkSeq, listToSet]⟩⟩
  · -- `[1, 1, 0, 1]`: `eqLa 2 3 (n v0) v1`
    simp only [counterexTree, Option.some.injEq, Prod.mk.injEq, NodeRule.rule.injEq] at htree
    rcases htree with ⟨rfl, rfl⟩
    refine ⟨[seq11010], fun i ↦ by fin_cases i; exact ⟨_, rfl⟩, rfl, ?_⟩
    rw [ruleInstance_eqLa]
    refine ⟨seq11010, rfl,
      mkSeq [tefFormula (nTerm v3), fstFormula (nTerm v0)] [fstFormula eTerm], ?_, ?_, ?_, ?_⟩ <;>
      · ext φ; simp [seq1101, seq11010, mkSeq, listToSet]
  · -- `[1, 1, 0, 1, 0]`: `weak`
    simp only [counterexTree, Option.some.injEq, Prod.mk.injEq, NodeRule.rule.injEq] at htree
    rcases htree with ⟨rfl, rfl⟩
    refine ⟨[seq110100], fun i ↦ by fin_cases i; exact ⟨_, rfl⟩, rfl, ?_⟩
    rw [ruleInstance_weak]
    refine ⟨seq110100, rfl, ?_, Set.Subset.rfl⟩
    intro φ hφ
    simp only [seq110100, seq11010, mkSeq, listToSet, Set.mem_insert_iff, Set.mem_empty_iff_false,
      or_false] at hφ ⊢
    tauto
  · -- `[1, 1, 0, 1, 0, 0]`: `cut (FsT (n (n v0)))`
    simp only [counterexTree, Option.some.injEq, Prod.mk.injEq, NodeRule.rule.injEq] at htree
    rcases htree with ⟨rfl, rfl⟩
    refine ⟨[seq1101000, seq1101001], fun i ↦ by fin_cases i <;> exact ⟨_, rfl⟩, rfl, ?_⟩
    rw [ruleInstance_cut]
    exact ⟨seq1101000, seq1101001, rfl, rfl, rfl, rfl, rfl⟩
  · -- `[1, 1, 0, 1, 0, 0, 0]`: `indR FsT 1 ![n v0]`
    simp only [counterexTree, Option.some.injEq, Prod.mk.injEq, NodeRule.rule.injEq] at htree
    rcases htree with ⟨rfl, rfl⟩
    refine ⟨[seq11010000], fun i ↦ by fin_cases i; exact ⟨_, rfl⟩, rfl, ?_⟩
    exact rule_indR_fstStep _ (listToSet [fstFormula eTerm]) (listToSet_finite _)
      (listToSet_finite _) (nTerm v0)
  · -- `[1, 1, 0, 1, 0, 0, 0, 0]`: `axiomRule`
    simp only [counterexTree, Option.some.injEq, Prod.mk.injEq, NodeRule.rule.injEq] at htree
    rcases htree with ⟨rfl, rfl⟩
    refine ⟨[], fun i ↦ Fin.elim0 i, rfl, ?_⟩
    rw [ruleInstance_axiom]
    exact ⟨rfl, ⟨fstFormula (nTerm v0), by simp [seq11010000, mkSeq, listToSet]⟩⟩
  · -- `[1, 1, 0, 1, 0, 0, 1]`: `weak`
    simp only [counterexTree, Option.some.injEq, Prod.mk.injEq, NodeRule.rule.injEq] at htree
    rcases htree with ⟨rfl, rfl⟩
    refine ⟨[seq11010010], fun i ↦ by fin_cases i; exact ⟨_, rfl⟩, rfl, ?_⟩
    rw [ruleInstance_weak]
    refine ⟨seq11010010, rfl, ?_, Set.Subset.rfl⟩
    intro φ hφ
    simp only [seq11010010, seq1101001, mkSeq, listToSet, Set.mem_insert_iff,
      Set.mem_empty_iff_false, or_false] at hφ ⊢
    tauto
  · -- `[1, 1, 0, 1, 0, 0, 1, 0]`: `subst stepSubst`
    simp only [counterexTree, Option.some.injEq, Prod.mk.injEq, NodeRule.rule.injEq] at htree
    rcases htree with ⟨rfl, rfl⟩
    refine ⟨[seqComp], fun i ↦ by fin_cases i; exact ⟨_, rfl⟩, rfl, ?_⟩
    rw [ruleInstance_subst]
    refine ⟨seqComp, rfl, ?_⟩
    ext φ
    · simp [seq11010010, seqComp, mkSeq, listToSet, stepSubst]
    · simp [seq11010010, seqComp, mkSeq, listToSet]
  · -- `[1, 1, 0, 1, 0, 0, 1, 0, 0]`: bud (impossible)
    simp [counterexTree] at htree

private def counterexD : DerivationTree counterexSig counterexIndDefs where
  tree := counterexTree
  root_mem := rfl
  prefix_closed σ₁ σ₂ h := by
    rw [isSome_counterexTree_iff] at h ⊢
    have hlen : σ₁.length < (σ₁ ++ σ₂).length + 1 := by
      simp only [List.length_append]
      omega
    have htake := allNodes_take_mem (σ₁ ++ σ₂) h ⟨σ₁.length, hlen⟩
    simpa [List.take_left] using htake
  child_closed σ n m hmn h := by
    rw [isSome_counterexTree_iff] at h ⊢
    have hcc := allNodes_child_closed (σ ++ [n]) h
    simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.cons_append, List.reverse_reverse, List.all_eq_true, List.mem_range,
      decide_eq_true_eq] at hcc
    exact hcc m (Nat.lt_succ_of_le hmn)
  bud_no_child σ seq h := by
    have hmem : σ ∈ allNodes := (isSome_counterexTree_iff σ).mp (by simp [h])
    simp only [allNodes, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [counterexTree] at h ⊢
  rule_valid := counterexTree_rule_valid

private theorem counterexD_buds_iff (σ : Node) : σ ∈ counterexD.buds ↔ σ = budNode := by
  rw [DerivationTree.mem_buds]
  constructor
  · rintro ⟨seq, h⟩
    change counterexTree σ = some (seq, .bud) at h
    have hmem : σ ∈ allNodes := (isSome_counterexTree_iff σ).mp (by simp [h])
    simp only [allNodes, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [counterexTree] at h
    rfl
  · rintro rfl
    exact ⟨seqComp, rfl⟩

private def counterexPreProof : CBaseOmPreProof counterexSig counterexIndDefs where
  D := counterexD
  dom_finite := by
    have hdom : counterexD.dom = {σ | σ ∈ allNodes} := by
      ext σ
      rw [DerivationTree.mem_dom]
      exact isSome_counterexTree_iff σ
    rw [hdom]
    exact allNodes.finite_toSet
  companion _ _ := compNode
  companion_inner _ _ := (counterexD.mem_innerNodes).mpr ⟨seqComp, _, rfl⟩
  companion_seq σ h := by
    have hσ : σ = budNode := (counterexD_buds_iff σ).mp h
    subst hσ
    rw [counterexD.seqOf_eq_of_tree_eq (seq := seqComp) (lbl := _) rfl,
      counterexD.seqOf_eq_of_tree_eq (seq := seqComp) (lbl := .bud) rfl]

/-! ### Global Trace Condition for `counterexPreProof` -/

private def stepOf (cur : Node) (c : ℕ) : Option Node :=
  if cur ++ [c] = budNode then some compNode
  else if cur ++ [c] ∈ allNodes then some (cur ++ [c])
  else none

private theorem counterexPreProof_unfoldStep (cur : Node) (c : ℕ) :
    counterexPreProof.unfoldStep cur c = stepOf cur c := by
  simp only [stepOf]
  split_ifs with hbud hmem
  · rw [counterexPreProof.unfoldStep_of_mem_buds ((counterexD_buds_iff _).mpr hbud)]
    rfl
  · have hnbud : cur ++ [c] ∉ counterexPreProof.D.buds := fun h ↦
      hbud ((counterexD_buds_iff _).mp h)
    exact counterexPreProof.unfoldStep_of_not_mem_buds_of_mem_dom hnbud
      (counterexD.mem_dom.mpr ((isSome_counterexTree_iff _).mpr hmem))
  · exact counterexPreProof.unfoldStep_of_not_mem_dom
      (fun h ↦ hmem ((isSome_counterexTree_iff _).mp (counterexD.mem_dom.mp h)))

private def deadRank : Node → Option ℕ
  | [0, 0] => some 0
  | [1, 0, 0, 0, 0] => some 0
  | [1, 1, 0, 0, 0] => some 0
  | [1, 1, 0, 1, 0, 0, 0, 0] => some 0
  | [0] => some 1
  | [1, 0, 0, 0] => some 1
  | [1, 1, 0, 0] => some 1
  | [1, 1, 0, 1, 0, 0, 0] => some 1
  | [1, 0, 0] => some 2
  | [1, 0] => some 3
  | _ => none

private def cycleNode : Fin 6 → Node
  | ⟨0, _⟩ => [1, 1, 0]
  | ⟨1, _⟩ => [1, 1, 0, 1]
  | ⟨2, _⟩ => [1, 1, 0, 1, 0]
  | ⟨3, _⟩ => [1, 1, 0, 1, 0, 0]
  | ⟨4, _⟩ => [1, 1, 0, 1, 0, 0, 1]
  | ⟨5, _⟩ => [1, 1, 0, 1, 0, 0, 1, 0]

private def cycleChild : Fin 6 → ℕ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 0
  | ⟨3, _⟩ => 1
  | ⟨4, _⟩ => 0
  | ⟨5, _⟩ => 0

private def liveNext : Node → ℕ × Node
  | [] => (1, [1])
  | [1] => (1, [1, 1])
  | [1, 1] => (0, [1, 1, 0])
  | [1, 1, 0] => (1, [1, 1, 0, 1])
  | [1, 1, 0, 1] => (0, [1, 1, 0, 1, 0])
  | [1, 1, 0, 1, 0] => (0, [1, 1, 0, 1, 0, 0])
  | [1, 1, 0, 1, 0, 0] => (1, [1, 1, 0, 1, 0, 0, 1])
  | [1, 1, 0, 1, 0, 0, 1] => (0, [1, 1, 0, 1, 0, 0, 1, 0])
  | _ => (0, [1, 1, 0])

private theorem stepOf_c_le_one {cur nxt : Node} {c : ℕ} (h : stepOf cur c = some nxt) :
    c ≤ 1 := by
  simp only [stepOf] at h
  split_ifs at h with h1 h2
  · exact allNodes_entries_le_one budNode (by decide) c (by rw [← h1]; simp)
  · exact allNodes_entries_le_one (cur ++ [c]) h2 c (by simp)

private theorem deadRank_step_lt :
    ∀ cur ∈ allNodes, ∀ c : Fin 2, ∀ r, deadRank cur = some r →
      ∀ nxt, stepOf cur c.1 = some nxt → ∃ r' < r, deadRank nxt = some r' := by
  decide

private theorem liveNext_unique :
    ∀ cur ∈ allNodes, deadRank cur = none → cur ≠ budNode →
      ∀ c : Fin 2, ∀ nxt, stepOf cur c.1 = some nxt → deadRank nxt = none →
        (c.1, nxt) = liveNext cur := by
  decide

private theorem liveNext_iter3_on_cycle :
    ∀ cur ∈ allNodes, deadRank cur = none → cur ≠ budNode →
      ∃ j : Fin 6, (liveNext (liveNext (liveNext cur).2).2).2 = cycleNode j := by
  decide

private theorem liveNext_cycleNode (j : Fin 6) :
    liveNext (cycleNode j) = (cycleChild j, cycleNode (j + 1)) := by
  fin_cases j <;> rfl

private def cycleFormula : Fin 6 → BaseFormula counterexSig ℕ
  | ⟨0, _⟩ => tefFormula (nTerm v0)
  | ⟨1, _⟩ => tefFormula (nTerm v1)
  | ⟨2, _⟩ => tefFormula (nTerm (nTerm v0))
  | ⟨3, _⟩ => tefFormula (nTerm (nTerm v0))
  | ⟨4, _⟩ => tefFormula (nTerm (nTerm v0))
  | ⟨5, _⟩ => tefFormula (nTerm (nTerm v0))

private theorem cycleFormula_mem_and_indPred (j : Fin 6) :
    ∃ seq r, counterexD.tree (cycleNode j) = some (seq, .rule r) ∧
      cycleFormula j ∈ seq.ant ∧ (cycleFormula j).isIndPred := by
  fin_cases j
  · exact ⟨seqComp, _, rfl, by simp [cycleFormula, seqComp, mkSeq, listToSet],
      by simp [cycleFormula, tefFormula_def]⟩
  · exact ⟨seq1101, _, rfl, by simp [cycleFormula, seq1101, mkSeq, listToSet],
      by simp [cycleFormula, tefFormula_def]⟩
  · exact ⟨seq11010, _, rfl, by simp [cycleFormula, seq11010, mkSeq, listToSet],
      by simp [cycleFormula, tefFormula_def]⟩
  · exact ⟨seq110100, _, rfl, by simp [cycleFormula, seq110100, mkSeq, listToSet],
      by simp [cycleFormula, tefFormula_def]⟩
  · exact ⟨seq1101001, _, rfl, by simp [cycleFormula, seq1101001, mkSeq, listToSet],
      by simp [cycleFormula, tefFormula_def]⟩
  · exact ⟨seq11010010, _, rfl, by simp [cycleFormula, seq11010010, mkSeq, listToSet],
      by simp [cycleFormula, tefFormula_def]⟩

private theorem cycle_progress_zero_step :
    IsProgressStep (S := counterexSig) (Φ := counterexIndDefs)
      (.caseRule (n := 1) CounterexIndPred.tef ![nTerm v0] (freshTeF 1))
      (cycleChild 0) (cycleFormula 0) (cycleFormula 1) := by
  rw [isProgressStep_caseRule]
  refine ⟨tefFormula_def (nTerm v0), by decide, ?_⟩
  change tefFormula (nTerm v1) ∈ prodTeFStep.caseDescendants ![1]
  rw [prodTeFStep_caseDescendants]
  simp

private theorem cycle_progress_zero :
    ∃ seq r, counterexD.tree (cycleNode 0) = some (seq, .rule r) ∧
      IsProgressStep r (cycleChild 0) (cycleFormula 0) (cycleFormula 1) :=
  ⟨seqComp, .caseRule (n := 1) CounterexIndPred.tef ![nTerm v0] (freshTeF 1), rfl,
    cycle_progress_zero_step⟩

private theorem cycleFormula_traceStep (j : Fin 6) :
    ∃ seq r, counterexD.tree (cycleNode j) = some (seq, .rule r) ∧
      TraceStep r (cycleChild j) (cycleFormula j) (cycleFormula (j + 1)) := by
  fin_cases j
  · refine ⟨seqComp, .caseRule (n := 1) CounterexIndPred.tef ![nTerm v0] (freshTeF 1), rfl, ?_⟩
    rw [traceStep_caseRule]
    exact Or.inl cycle_progress_zero_step
  · refine ⟨seq1101, .eqLa 2 3 (nTerm v0) v1, rfl, ?_⟩
    rw [traceStep_eqLa]
    exact ⟨tefFormula (nTerm v3), by simp [cycleFormula], by simp [cycleFormula]⟩
  · exact ⟨seq11010, .weak, rfl, (traceStep_weak _ _ _).mpr rfl⟩
  · exact ⟨seq110100, .cut (fstFormula (nTerm (nTerm v0))), rfl, (traceStep_cut _ _ _ _).mpr rfl⟩
  · exact ⟨seq1101001, .weak, rfl, (traceStep_weak _ _ _).mpr rfl⟩
  · refine ⟨seq11010010, .subst stepSubst, rfl, ?_⟩
    rw [traceStep_subst]
    simp [cycleFormula, stepSubst]

private theorem counterexPreProof_gtc :
    SatisfiesGTC counterexPreProof.treeUnfolding := by
  rw [satisfiesGTC_def]
  intro π
  have hunf : ∀ i, ∃ cur, counterexPreProof.unfoldNode (π.nodes i) = some cur := fun i ↦
    Option.isSome_iff_exists.mp
      ((counterexPreProof.unfoldNode_isSome_iff_mem_treeUnfolding_dom (π.nodes i)).mpr (π.mem i))
  choose u hu using hunf
  have hu_inner : ∀ i, u i ∈ counterexD.innerNodes := fun i ↦
    counterexPreProof.unfoldNode_inner (hu i)
  have hu_mem : ∀ i, u i ∈ allNodes := fun i ↦
    (isSome_counterexTree_iff (u i)).mp
      (counterexD.mem_dom.mp (counterexD.innerNodes_subset_dom (hu_inner i)))
  have hu_ne_bud : ∀ i, u i ≠ budNode := by
    intro i hbud
    have hinner := hu_inner i
    rw [counterexD.innerNodes_eq_dom_diff_buds] at hinner
    exact hinner.2 ((counterexD_buds_iff (u i)).mpr hbud)
  have hstep : ∀ i, ∃ c, π.nodes (i + 1) = π.nodes i ++ [c] ∧
      stepOf (u i) c = some (u (i + 1)) := by
    intro i
    rcases π.step i with ⟨c, hc⟩
    refine ⟨c, hc, ?_⟩
    have hnext := hu (i + 1)
    rw [hc, counterexPreProof.unfoldNode_append, hu i, Option.bind_some,
      CBaseOmPreProof.unfoldNodeFrom_cons, counterexPreProof_unfoldStep] at hnext
    cases hs : stepOf (u i) c with
    | none => simp [hs] at hnext
    | some nxt =>
      simp only [hs, Option.bind_some, CBaseOmPreProof.unfoldNodeFrom_nil,
        Option.some.injEq] at hnext
      rw [hnext]
  have hnot_dead : ∀ i, deadRank (u i) = none := by
    have haux : ∀ r i, deadRank (u i) ≠ some r := by
      intro r
      induction r using Nat.strong_induction_on with
      | _ r ih =>
        intro i hr
        rcases hstep i with ⟨c, _, hs⟩
        have hc : c < 2 := Nat.lt_succ_of_le (stepOf_c_le_one hs)
        rcases deadRank_step_lt (u i) (hu_mem i) ⟨c, hc⟩ r hr (u (i + 1)) hs with
          ⟨r', hr', hnext⟩
        exact ih r' hr' (i + 1) hnext
    intro i
    cases hr : deadRank (u i) with
    | none => rfl
    | some r => exact (haux r i hr).elim
  have hlive_step : ∀ i, π.nodes (i + 1) = π.nodes i ++ [(liveNext (u i)).1] ∧
      u (i + 1) = (liveNext (u i)).2 := by
    intro i
    rcases hstep i with ⟨c, hc, hs⟩
    have hlt : c < 2 := Nat.lt_succ_of_le (stepOf_c_le_one hs)
    have heq := liveNext_unique (u i) (hu_mem i) (hnot_dead i) (hu_ne_bud i)
      ⟨c, hlt⟩ (u (i + 1)) hs (hnot_dead (i + 1))
    have hc_eq : c = (liveNext (u i)).1 := congr_arg Prod.fst heq
    have hu_eq : u (i + 1) = (liveNext (u i)).2 := congr_arg Prod.snd heq
    exact ⟨hc_eq ▸ hc, hu_eq⟩
  rcases liveNext_iter3_on_cycle (u 0) (hu_mem 0) (hnot_dead 0) (hu_ne_bud 0) with ⟨j₀, hj₀⟩
  have hu3 : u 3 = cycleNode j₀ := by
    rw [(hlive_step 2).2, (hlive_step 1).2, (hlive_step 0).2, hj₀]
  have hfin_succ : ∀ k : ℕ, j₀ + Fin.ofNat 6 (k + 1) = j₀ + Fin.ofNat 6 k + 1 := by
    intro k
    ext
    change (j₀.1 + (k + 1) % 6) % 6 = ((j₀.1 + k % 6) % 6 + 1) % 6
    omega
  have hu_cycle : ∀ k : ℕ, u (3 + k) = cycleNode (j₀ + Fin.ofNat 6 k) := by
    intro k
    induction k with
    | zero =>
      have h0 : j₀ + Fin.ofNat 6 0 = j₀ := by
        ext
        change (j₀.1 + 0) % 6 = j₀.1
        omega
      simpa [h0] using hu3
    | succ k ih =>
      have hsucc : 3 + (k + 1) = (3 + k) + 1 := by omega
      rw [hsucc, (hlive_step (3 + k)).2, ih, liveNext_cycleNode, hfin_succ]
  refine ⟨3, fun k ↦ cycleFormula (j₀ + Fin.ofNat 6 k), ?_⟩
  rw [isInfProgressing_def, isInfTrace_def]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro k
    rcases cycleFormula_mem_and_indPred (j₀ + Fin.ofNat 6 k) with ⟨seq, r, ht, hmem, hind⟩
    have htree : counterexPreProof.treeUnfolding.tree (π.nodes (3 + k)) = some (seq, .rule r) := by
      rw [CBaseOmPreProof.treeUnfolding_tree, hu (3 + k), hu_cycle k, Option.bind_some]
      exact ht
    rw [counterexPreProof.treeUnfolding.seqOf_eq_of_tree_eq htree]
    exact ⟨hmem, hind⟩
  · intro k
    rcases cycleFormula_traceStep (j₀ + Fin.ofNat 6 k) with ⟨seq, r, ht, hts⟩
    have htree : counterexPreProof.treeUnfolding.tree (π.nodes (3 + k)) = some (seq, .rule r) := by
      rw [CBaseOmPreProof.treeUnfolding_tree, hu (3 + k), hu_cycle k, Option.bind_some]
      exact ht
    refine ⟨r, cycleChild (j₀ + Fin.ofNat 6 k),
      counterexPreProof.treeUnfolding.ruleOf_eq_of_tree_eq htree, ?_, ?_⟩
    · have hst := (hlive_step (3 + k)).1
      rw [hu_cycle k, liveNext_cycleNode] at hst
      exact hst
    · rw [hfin_succ]
      exact hts
  · intro N
    let k : ℕ := 6 * (N + 1) - j₀.1
    have hk_ge : k ≥ N := by omega
    have hk_zero : j₀ + Fin.ofNat 6 k = 0 := by
      ext
      change (j₀.1 + k % 6) % 6 = 0
      omega
    refine ⟨k, hk_ge, ?_⟩
    rw [isProgressPoint_def]
    rcases cycle_progress_zero with ⟨seq, r, ht, hprog⟩
    have htree : counterexPreProof.treeUnfolding.tree (π.nodes (3 + k)) = some (seq, .rule r) := by
      rw [CBaseOmPreProof.treeUnfolding_tree, hu (3 + k), hu_cycle k, hk_zero, Option.bind_some]
      exact ht
    refine ⟨r, cycleChild 0,
      counterexPreProof.treeUnfolding.ruleOf_eq_of_tree_eq htree, ?_, ?_⟩
    · have hst := (hlive_step (3 + k)).1
      rw [hu_cycle k, hk_zero, liveNext_cycleNode] at hst
      exact hst
    · have hnext_one : j₀ + Fin.ofNat 6 (k + 1) = 1 := by
        rw [hfin_succ, hk_zero]
        rfl
      rw [hk_zero, hnext_one]
      exact hprog

/-! ### Main Public Results -/

/-- The explicit `Cℬ^ω` cyclic proof of `TeF(s) ⊢ FsT(e)` (with cuts). -/
noncomputable def counterexProof : CBaseOmProof counterexSig counterexIndDefs where
  toCBaseOmPreProof := counterexPreProof
  gtc := counterexPreProof_gtc

/-- The conclusion (root sequent) of `counterexProof` is `TeF(s) ⊢ FsT(e)`. -/
theorem counterexProof_rootSeq : counterexProof.D.rootSeq = rootSequent := by
  rw [← counterexProof.D.seqOf_nil (counterexProof.D.mem_dom.mpr counterexProof.D.root_mem),
    counterexProof.D.seqOf_eq_of_tree_eq (seq := seqRoot) (lbl := _) rfl]
  ext φ <;> simp [seqRoot, mkSeq, listToSet]

/-- `TeF(s) ⊢ FsT(e)` is provable in `Cℬ^ω` (`thm:main` item 1). -/
theorem provable_tef_s_fst_e :
    ProvableCBaseOm counterexSig counterexIndDefs rootSequent :=
  (provableCBaseOm_def _ _ _).mpr ⟨counterexProof, counterexProof_rootSeq⟩

end Papers.arxiv_2203_05791
